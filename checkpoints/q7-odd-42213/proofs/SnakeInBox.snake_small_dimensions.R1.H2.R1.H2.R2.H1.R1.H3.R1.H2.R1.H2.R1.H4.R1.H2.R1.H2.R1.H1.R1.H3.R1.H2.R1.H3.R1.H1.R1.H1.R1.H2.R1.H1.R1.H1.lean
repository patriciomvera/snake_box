import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1538428 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 103915996995749) (lf 62129453998121) (lf 2080894)) (node (lf 46730922074131) (lf 1144019320927797406) (lf 8523800663) (lf 46730922074131)) (node (lf 33537319477269) (lf 16040714439) (lf 3293467) (lf 33537319477269)) (node (lf 1384489) (lf 16846119067) (lf 3359091) (lf 1384489))) (node (node (lf 13221798021) (lf 100617260679318) (lf 1135039063399170220) (lf 139654889193596)) (node (lf 99516339626117) (lf 1026932878649892996) (lf 14020088513050675347548) (lf 99516339626117)) (node (lf 105014032031895) (lf 8855446076609906966728) (lf 3227973) (lf 105014032031895)) (node (lf 12483674284) (lf 9298167940976811344076) (lf 3441023) (lf 12483674284))) (node (node (lf 92918464454791) (lf 9224227824150620029082) (lf 13577312605488510992464) (lf 92918464454791)) (node (lf 100615582834835) (lf 12101424440460528091144) (lf 17114816751) (lf 100615582834835)) (node (lf 88521357598865) (lf 12544308438262509764628) (lf 3539285) (lf 88521357598865)) (node (lf 16040468655) (lf 9371954918371161194702) (lf 123155772080156) (lf 16040468655))) (node (node (lf 114908697059469) (lf 1564735) (lf 1007699) (lf 114908697059469)) (node (lf 2214797333) (lf 15906513101) (lf 3227907) (lf 2214797333)) (node (lf 125906229436549) (lf 999917328870719638) (lf 3539297) (lf 125906229436549)) (node (lf 1080961229026328744) (lf 107598678076773038304034852) (lf 1490998) (lf 1080961229026328744)))) (node (node (node (lf 9798992004) (lf 99517749035156) (lf 62129722662957) (lf 139651399532616)) (node (lf 46730922074117) (lf 55531042054213) (lf 8523849851) (lf 46730922074117)) (node (lf 6936696433977169445004) (lf 1712209) (lf 3326245) (lf 6936696433977169445004)) (node (lf 92919941079177) (lf 53332555816989) (lf 3449251) (lf 92919941079177))) (node (node (lf 13355786375) (lf 3691421721) (lf 69826572574767) (lf 13355786375)) (node (lf 1237015) (lf 47833655336967) (lf 14020088509751603462204) (lf 1237015)) (node (lf 8191210140627843072142) (lf 5839151123) (lf 3424585) (lf 8191210140627843072142)) (node (lf 12685025453) (lf 53332690034775) (lf 1179664) (lf 12685025453))) (node (node (lf 92918464454789) (lf 68723570810925) (lf 16175194349) (lf 92918464454789)) (node (lf 118209782161559) (lf 13490512069) (lf 17114718399) (lf 118209782161559)) (node (lf 1351717) (lf 990909030104334484) (lf 3473751) (lf 1351717)) (node (lf 16040583343) (lf 1585320401457348640) (lf 123155906297886) (lf 16040583343))) (node (node (lf 7674638247921714299016) (lf 69823216672799) (lf 2056419) (lf 7674638247921714299016)) (node (lf 10268893321) (lf 15906480269) (lf 3350935) (lf 10268893321)) (node (lf 1026919682362613892) (lf 1761433) (lf 3391845) (lf 1026919682362613892)) (node (lf 3691405331) (lf 125909249589412) (lf 123157516910646) (lf 3691405331)))) (node (node (node (lf 9463472261) (lf 4228309015) (lf 68726792429613) (lf 138552827412566)) (node (lf 83417800140907063963435012) (lf 55531042021381) (lf 8523833403) (lf 83417800140907063963435012)) (node (lf 8117414157133615890572) (lf 53331750395977) (lf 3309867) (lf 8117414157133615890572)) (node (lf 792726454291169416) (lf 53332555767837) (lf 3391869) (lf 792726454291169416))) (node (node (lf 13356032135) (lf 4228358203) (lf 16175194319) (lf 13356032135)) (node (lf 47830433718279) (lf 13490512007) (lf 16980484285) (lf 47830433718279)) (node (lf 18144022437905) (lf 14430134419) (lf 3293515) (lf 18144022437905)) (node (lf 15906218149) (lf 53332690001951) (lf 109961363914776) (lf 15906218149))) (node (node (lf 110512261177481) (lf 103916399665309) (lf 974965) (lf 110512261177481)) (node (lf 100615985488007) (lf 936859236700815496) (lf 2089201) (lf 100615985488007)) (node (lf 95119098552453) (lf 12617996332616565440534) (lf 3490139) (lf 95119098552453)) (node (lf 62125695688745) (lf 1859683) (lf 131952670539816) (lf 62125695688745))) (node (node (lf 10134659219) (lf 140200551866527) (lf 1859763) (lf 10134659219)) (node (lf 87421711769747) (lf 6375989319) (lf 3547567) (lf 87421711769747)) (node (lf 96218610196615) (lf 1843401) (lf 3178861) (lf 96218610196615)) (node (lf 12550856883) (lf 16040648871) (lf 139650191573046) (lf 12550856883)))) (node (node (node (lf 11074117765) (lf 100617327796375) (lf 139104127590605) (lf 131956697071716)) (node (lf 117110136283283) (lf 125908377247941) (lf 17114816699) (lf 117110136283283)) (node (lf 88521357582479) (lf 62127843385361) (lf 3522871) (lf 88521357582479)) (node (lf 163831125229612) (lf 68725718556701) (lf 3506557) (lf 163831125229612))) (node (node (lf 40134925950981) (lf 12819325083) (lf 16040714415) (lf 40134925950981)) (node (lf 47830836371463) (lf 1646665) (lf 14093884496544902529086) (lf 47830836371463)) (node (lf 53328528777241) (lf 12544308438262509879364) (lf 3391829) (lf 53328528777241)) (node (lf 4228259887) (lf 69825364418639) (lf 139648178307096) (lf 4228259887))) (node (node (lf 86321394720901) (lf 139100905971885) (lf 974947) (lf 86321394720901)) (node (lf 7895918115861830975622) (lf 1794255) (lf 1974497) (lf 7895918115861830975622)) (node (lf 125905424130181) (lf 14430134471) (lf 3440993) (lf 125905424130181)) (node (lf 132503030849705) (lf 57731139018789) (lf 123157382692916) (lf 132503030849705))) (node (node (lf 12013756563) (lf 140200551768223) (lf 8389566549) (lf 12013756563)) (node (lf 981886983818403986) (lf 100949364644900102929432590) (lf 3375385) (lf 981886983818403986)) (node (lf 11342766215) (lf 104576584825608357357961242) (lf 3408241) (lf 11342766215)) (node (lf 1482805) (lf 15973531814) (lf 1835104) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 103915996881045) (lf 1941613) (lf 123158724870216)) (node (lf 46732801122323) (lf 1613893) (lf 8523800631) (lf 46732801122323)) (node (lf 121506572230805) (lf 13893165199) (lf 3522847) (lf 121506572230805)) (node (lf 3288670245) (lf 1810525) (lf 3391859) (lf 3288670245))) (node (node (lf 4764803079) (lf 104465886920854) (lf 1135037413527748780) (lf 4764803079)) (node (lf 117110136348821) (lf 1026937276964839556) (lf 14020088513050675347516) (lf 117110136348821)) (node (lf 7010483411371519295630) (lf 1728595) (lf 3227975) (lf 7010483411371519295630)) (node (lf 4094009381) (lf 8265136760400524181660) (lf 3506559) (lf 4094009381))) (node (node (lf 92919001325703) (lf 1548349) (lf 13577312605488510992432) (lf 92919001325703)) (node (lf 87421443301511) (lf 12101532526851584983048) (lf 17114816735) (lf 87421443301511)) (node (lf 88521223381137) (lf 117112149942421) (lf 3359063) (lf 88521223381137)) (node (lf 12819226791) (lf 1843297) (lf 138548935098396) (lf 12819226791))) (node (node (lf 97317584773261) (lf 69823216705591) (lf 1007667) (lf 97317584773261)) (node (lf 10330320810210796666888) (lf 15906480325) (lf 3252619) (lf 10330320810210796666888)) (node (lf 810742502202318980) (lf 1761493) (lf 3228003) (lf 810742502202318980)) (node (lf 1080961229026328720) (lf 130307497435301) (lf 109963377180726) (lf 1080961229026328720)))) (node (node (node (lf 1089541) (lf 846776247694688404) (lf 68727060930637) (lf 125358553464916)) (node (lf 46732801155093) (lf 46734143692805) (lf 8389615707) (lf 46732801155093)) (node (lf 8117288054694580748428) (lf 53331750412361) (lf 3375401) (lf 8117288054694580748428)) (node (lf 97318121824393) (lf 68725718605909) (lf 3187075) (lf 97318121824393))) (node (node (lf 10134610055) (lf 3691323417) (lf 1648379043718479918) (lf 10134610055)) (node (lf 47830433718291) (lf 1468216364308684806) (lf 16980599005) (lf 47830433718291)) (node (lf 8191210140077751713934) (lf 14698586323) (lf 3457353) (lf 8191210140077751713934)) (node (lf 15906250925) (lf 69825498701915) (lf 86871619387416) (lf 15906250925))) (node (node (lf 92919001325701) (lf 68723570810909) (lf 16175194289) (lf 92919001325701)) (node (lf 100615985488019) (lf 110514274869385) (lf 140204578824383) (lf 100615985488019)) (node (lf 55528894308389) (lf 1761367) (lf 3490135) (lf 55528894308389)) (node (lf 16040452239) (lf 1585320401457250336) (lf 1376296) (lf 16040452239))) (node (node (lf 7674638256168252850316) (lf 69823216607263) (lf 2056403) (lf 7674638256168252850316)) (node (lf 720660063086346376) (lf 1695823) (lf 3416479) (lf 720660063086346376)) (node (lf 1026919682631049348) (lf 1843413) (lf 3424613) (lf 1026919682631049348)) (node (lf 12282405043) (lf 129757741613220) (lf 125356540198966) (lf 12282405043)))) (node (node (node (lf 10000343173) (lf 34638307680279) (lf 13429734148748914294828) (lf 125359358771296)) (node (lf 86321931657363) (lf 11953940561512800755716) (lf 17114833147) (lf 86321931657363)) (node (lf 1302559) (lf 62128917192781) (lf 3326251) (lf 1302559)) (node (lf 92919873962120) (lf 68725987057741) (lf 3416479) (lf 92919873962120))) (node (node (lf 1122313) (lf 12819341499) (lf 16175194287) (lf 1122313)) (node (lf 47832447000599) (lf 14430101703) (lf 1139548160517701820) (lf 47832447000599)) (node (lf 53328528793625) (lf 981902380739747986) (lf 3342667) (lf 53328528793625)) (node (lf 15906349229) (lf 69825498701903) (lf 117657945423896) (lf 15906349229))) (node (node (lf 110512261243017) (lf 139100906021045) (lf 1007733) (lf 110512261243017)) (node (lf 118208171532423) (lf 181425459019852) (lf 2089185) (lf 118208171532423)) (node (lf 125905692598437) (lf 12618104422856248672278) (lf 3318163) (lf 125905692598437)) (node (lf 62125695672361) (lf 23757357155) (lf 138549740404776) (lf 62125695672361))) (node (node (lf 14161191059) (lf 105015642808479) (lf 1728691) (lf 14161191059)) (node (lf 102815008792731) (lf 7449731143) (lf 3383707) (lf 102815008792731)) (node (lf 11745435815) (lf 1843353) (lf 3211631) (lf 11745435815)) (node (lf 12282388627) (lf 15973761222) (lf 1638472) (lf 12282388627)))) (node (node (node (lf 13221601413) (lf 105015642742935) (lf 139104127590573) (lf 138553766936676)) (node (lf 86321931657349) (lf 125907840311429) (lf 16846119099) (lf 86321931657349)) (node (lf 105014166282391) (lf 62128917192721) (lf 3178813) (lf 105014166282391)) (node (lf 1433773) (lf 139103053766813) (lf 3359103) (lf 1433773))) (node (node (lf 22541666230281) (lf 16845889723) (lf 1144046262788145326) (lf 22541666230281)) (node (lf 47832447049751) (lf 57729259987013) (lf 14093884496544902398014) (lf 47832447049751)) (node (lf 53328528744465) (lf 12544200348022960848916) (lf 3424597) (lf 53328528744465)) (node (lf 7449600047) (lf 69825364418591) (lf 86871887822876) (lf 7449600047))) (node (node (lf 918828892453707908) (lf 139100905971869) (lf 974931) (lf 918828892453707908)) (node (lf 7896026205551489900690) (lf 14631420108) (lf 139654890127584) (lf 7896026205551489900690)) (node (lf 99517413499013) (lf 14967038151) (lf 3473761) (lf 99517413499013)) (node (lf 97318390276241) (lf 107598678076773038304280644) (lf 125356405981236) (lf 97318390276241))) (node (node (lf 14161240211) (lf 1144019321196298414) (lf 8389566517) (lf 14161240211)) (node (lf 981886983952621714) (lf 14027448519) (lf 3408153) (lf 981886983952621714)) (node (lf 12282355879) (lf 16846151899) (lf 3441009) (lf 12282355879)) (node (lf 33538661834773) (lf 62129454227529) (lf 1867876) (lf 33538661834773))))) (node (node (node (node (lf 1204357) (lf 103366241173668) (lf 68727060930661) (lf 125357748158536)) (node (lf 29139004497941) (lf 46734412161093) (lf 7986667575) (lf 29139004497941)) (node (lf 103914386137229) (lf 16040845519) (lf 3326241) (lf 103914386137229)) (node (lf 89464347790445215167578120) (lf 53332555817045) (lf 3506547) (lf 89464347790445215167578120))) (node (node (lf 10134560903) (lf 855784546461073558) (lf 1957999) (lf 10134560903)) (node (lf 117110136283269) (lf 1630279) (lf 14020088513050675216444) (lf 117110136283269)) (node (lf 8191075032088930599054) (lf 5839167571) (lf 3375433) (lf 8191075032088930599054)) (node (lf 7315365933) (lf 9298167940976811278492) (lf 3539327) (lf 7315365933))) (node (node (lf 110512261111943) (lf 68723570860085) (lf 13577312605488242360368) (lf 110512261111943)) (node (lf 100615985504407) (lf 12101532530700077023240) (lf 17114816703) (lf 100615985504407)) (node (lf 123705863938201) (lf 14832803989) (lf 3408215) (lf 123705863938201)) (node (lf 11745419407) (lf 53332555735073) (lf 1294366) (lf 11745419407))) (node (node (lf 6493974569610265067656) (lf 69823216705567) (lf 811091) (lf 6493974569610265067656)) (node (lf 10268893333) (lf 13758931085) (lf 3293443) (lf 10268893333)) (node (lf 1026919682631073957) (lf 1843415) (lf 3342691) (lf 1026919682631073957)) (node (lf 1466419) (lf 129757741859012) (lf 116560447045686) (lf 1466419)))) (node (node (node (lf 2483101701) (lf 103366241058964) (lf 68727060930605) (lf 138552693194836)) (node (lf 46732801187861) (lf 55530236715013) (lf 8389615675) (lf 46732801187861)) (node (lf 8117414157133615939732) (lf 62127843434569) (lf 3162411) (lf 8117414157133615939732)) (node (lf 792726454291169416) (lf 53332555767885) (lf 3219847) (lf 792726454291169416))) (node (node (lf 11208417415) (lf 3557105689) (lf 1648386740299874350) (lf 11208417415)) (node (lf 30238650343447) (lf 13893181639) (lf 16980598973) (lf 30238650343447)) (node (lf 1318945) (lf 14295916691) (lf 3195211) (lf 1318945)) (node (lf 12684992677) (lf 53332690001999) (lf 100065759117336) (lf 12684992677))) (node (node (lf 110512261111941) (lf 68723570745373) (lf 16175177905) (lf 110512261111941)) (node (lf 118208171532435) (lf 13490512009) (lf 1148555359906676926) (lf 118208171532435)) (node (lf 10773132750418941878276) (lf 52232641372183) (lf 3539287) (lf 10773132750418941878276)) (node (lf 8781505959783715618958) (lf 1585320401323032608) (lf 117659019165736) (lf 8781505959783715618958))) (node (node (lf 7674638256168252850312) (lf 105015911309471) (lf 2056371) (lf 7674638256168252850312)) (node (lf 1269787) (lf 5436465223) (lf 3449251) (lf 1269787)) (node (lf 1368103) (lf 1745097) (lf 3457381) (lf 1368103)) (node (lf 12550840499) (lf 16040878279) (lf 131953610063926) (lf 12550840499)))) (node (node (node (lf 11074084997) (lf 93696104730988573316399126) (lf 132507057823949) (lf 131956428636256)) (node (lf 99516071190675) (lf 125908377215173) (lf 16980598971) (lf 99516071190675)) (node (lf 86441664369572614550798358) (lf 62128917192777) (lf 3522869) (lf 86441664369572614550798358)) (node (lf 96768366002312) (lf 68725987057693) (lf 3441021) (lf 96768366002312))) (node (node (lf 40134925950983) (lf 12685107379) (lf 17114718415) (lf 40134925950983)) (node (lf 47830836371475) (lf 14430036103) (lf 2089087) (lf 47830836371475)) (node (lf 53328528793617) (lf 1744981) (lf 3359055) (lf 53328528793617)) (node (lf 15906218125) (lf 69825498701855) (lf 125354526933016) (lf 15906218125))) (node (node (lf 7379382255801213173892) (lf 139100906021021) (lf 958547) (lf 7379382255801213173892)) (node (lf 118209782210711) (lf 1695949) (lf 2072817) (lf 118209782210711)) (node (lf 99517145063557) (lf 12618104419007622332438) (lf 3375457) (lf 99517145063557)) (node (lf 62125695639569) (lf 1876195) (lf 139649252048936) (lf 62125695639569))) (node (node (lf 10403111059) (lf 140200551833775) (lf 137454121795762) (lf 10403111059)) (node (lf 120407194837147) (lf 5302181903) (lf 3178773) (lf 120407194837147)) (node (lf 100616656707719) (lf 1646745) (lf 3342703) (lf 100616656707719)) (node (lf 12550824083) (lf 15973761190) (lf 1736788) (lf 12550824083)))) (node (node (node (lf 11074183301) (lf 104465887019174) (lf 130307497500845) (lf 139653278580836)) (node (lf 99516339658901) (lf 125908377182341) (lf 1144052860663316666) (lf 99516339658901)) (node (lf 105014166282383) (lf 114912858284177) (lf 3350935) (lf 105014166282383)) (node (lf 1532077) (lf 139103053717661) (lf 3383707) (lf 1532077))) (node (node (lf 40134926016521) (lf 12550824091) (lf 1974385) (lf 40134926016521)) (node (lf 47832446984199) (lf 40136939708425) (lf 14093884496544365527102) (lf 47832446984199)) (node (lf 10625473221738958618640) (lf 12544308438262509879316) (lf 3473749) (lf 10625473221738958618640)) (node (lf 11879702695) (lf 140202699612319) (lf 92369446043676) (lf 11879702695))) (node (node (lf 96217938927759) (lf 139100905906333) (lf 974899) (lf 96217938927759)) (node (lf 7896026202252887867526) (lf 7315497029) (lf 3162371) (lf 7896026202252887867526)) (node (lf 125906229502117) (lf 14430036119) (lf 3490145) (lf 125906229502117)) (node (lf 132503030833321) (lf 107598678076773038304280612) (lf 138550545711156) (lf 132503030833321))) (node (node (lf 7748434236364146507923) (lf 1144019321196298398) (lf 7852564565) (lf 7748434236364146507923)) (node (lf 1286173) (lf 16040730831) (lf 3473689) (lf 1286173)) (node (lf 12282290311) (lf 14967070875) (lf 3457393) (lf 12282290311)) (node (lf 4094074901) (lf 62129454227497) (lf 1966192) (lf 4094074901))))) (node (node (node (node (lf 1204359) (lf 103366241173652) (lf 62129722662989) (lf 131954818023496)) (node (lf 46731190542357) (lf 55530505183301) (lf 2056315) (lf 46731190542357)) (node (lf 121508719730829) (lf 16040714383) (lf 3227941) (lf 121508719730829)) (node (lf 97318121824421) (lf 68725987057755) (lf 3252619) (lf 97318121824421))) (node (node (lf 11208302727) (lf 3691421737) (lf 69826572574799) (lf 11208302727)) (node (lf 7822122132367603810436) (lf 47834058006599) (lf 14020088513050138345532) (lf 7822122132367603810436)) (node (lf 8191210140627843104918) (lf 6107619411) (lf 3408201) (lf 8191210140627843104918)) (node (lf 11879686309) (lf 1826911) (lf 85771570872336) (lf 11879686309))) (node (node (lf 84122371432581) (lf 68723570860061) (lf 13577312604388730732592) (lf 84122371432581)) (node (lf 100615582834823) (lf 12101532530700077006856) (lf 17114718431) (lf 100615582834823)) (node (lf 1008894837821505688) (lf 14295802005) (lf 3424599) (lf 1008894837821505688)) (node (lf 16040452263) (lf 1585320401457348688) (lf 109961766567966) (lf 16040452263))) (node (node (lf 7674566190327676371080) (lf 69823216672815) (lf 111830139851395718072385586) (lf 7674566190327676371080)) (node (lf 10805780631) (lf 15906611405) (lf 3326211) (lf 10805780631)) (node (lf 1026915284316102788) (lf 1761481) (lf 3375461) (lf 1026915284316102788)) (node (lf 3691421747) (lf 129757741858980) (lf 117659958689846) (lf 3691421747)))) (node (node (node (lf 4630585349) (lf 1499191) (lf 68726792429645) (lf 131955757547606)) (node (lf 46732801122309) (lf 55531042086981) (lf 8523833435) (lf 46732801122309)) (node (lf 8117414155484147122316) (lf 62128917192783) (lf 3244331) (lf 8117414155484147122316)) (node (lf 96768366002340) (lf 68725987057749) (lf 3375485) (lf 96768366002340))) (node (node (lf 13355901063) (lf 1531963) (lf 17114734831) (lf 13355901063)) (node (lf 47830836387863) (lf 14430052551) (lf 139105067180221) (lf 47830836387863)) (node (lf 53328528793629) (lf 14698602707) (lf 3244363) (lf 53328528793629)) (node (lf 11611185293) (lf 69825498701911) (lf 1245208) (lf 11611185293))) (node (node (lf 92919001391241) (lf 11658617006051033448476) (lf 1085498367919390896) (lf 92919001391241)) (node (lf 118209782145171) (lf 13490495625) (lf 2089213) (lf 118209782145171)) (node (lf 99517413531813) (lf 12618104422856248672326) (lf 3440987) (lf 99517413531813)) (node (lf 1450033) (lf 1843361) (lf 125355600674856) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 140200551866551) (lf 1859795) (lf 7674638256168252833928)) (node (lf 10404224882845128286226) (lf 7449747535) (lf 3482023) (lf 10404224882845128286226)) (node (lf 100617059377319) (lf 1745049) (lf 3506533) (lf 100617059377319)) (node (lf 12148170899) (lf 15235342503) (lf 138550679928886) (lf 12148170899)))) (node (node (node (lf 13221568645) (lf 105015642841239) (lf 132507057823917) (lf 139653010145376)) (node (lf 99516339626131) (lf 125907571875973) (lf 17114816731) (lf 99516339626131)) (node (lf 88521357615255) (lf 53331750363153) (lf 3506487) (lf 88521357615255)) (node (lf 96768365985928) (lf 68725718556749) (lf 3473789) (lf 96768365985928))) (node (node (lf 40133315338245) (lf 16845873339) (lf 17114718383) (lf 40133315338245)) (node (lf 47832446984211) (lf 963883583378350214) (lf 14093884496544902529118) (lf 47832446984211)) (node (lf 18143888220177) (lf 51132995510293) (lf 3375445) (lf 18143888220177)) (node (lf 1433647) (lf 69825364451415) (lf 131951596797976) (lf 1433647))) (node (node (lf 7379454317793297612932) (lf 103915996946589) (lf 1007735) (lf 7379454317793297612932)) (node (lf 118209782145159) (lf 1794253) (lf 2072801) (lf 118209782145159)) (node (lf 125906229469349) (lf 12618104422856248573974) (lf 3408225) (lf 125906229469349)) (node (lf 97318524493969) (lf 1876069) (lf 1474612) (lf 97318524493969))) (node (node (lf 14161207443) (lf 140200551833759) (lf 8389566565) (lf 14161207443)) (node (lf 102814874558611) (lf 7449731087) (lf 3227925) (lf 102814874558611)) (node (lf 12282306727) (lf 1008923978503880856) (lf 3375473) (lf 12282306727)) (node (lf 837769598330101906) (lf 15168225446) (lf 1753174) (lf 837769598330101906)))) (node (node (node (lf 13221666949) (lf 104465887019158) (lf 1080994217999302828) (lf 139654083887216)) (node (lf 99516071190661) (lf 954875284611965060) (lf 2072701) (lf 99516071190661)) (node (lf 87421577519247) (lf 123709085524113) (lf 3547567) (lf 87421577519247)) (node (lf 1532079) (lf 139103053652125) (lf 3408255) (lf 1532079))) (node (node (lf 40134926082057) (lf 16845856923) (lf 62129856946257) (lf 40134926082057)) (node (lf 87421443301523) (lf 12101532530700077023300) (lf 14093884494345342271550) (lf 87421443301523)) (node (lf 88521357631641) (lf 12544308434414017740820) (lf 3490133) (lf 88521357631641)) (node (lf 12819243183) (lf 140202699579551) (lf 1277980) (lf 12819243183))) (node (node (lf 927837191354310790) (lf 1135011022429847708) (lf 1007715) (lf 927837191354310790)) (node (lf 1253401) (lf 14027432133) (lf 3187075) (lf 1253401)) (node (lf 125905692565637) (lf 122609976533143) (lf 3514795) (lf 125905692565637)) (node (lf 132503030800529) (lf 107598678058756990325784612) (lf 139650057355316) (lf 132503030800529))) (node (node (lf 1220629) (lf 1144019321196232862) (lf 7852433461) (lf 1220629)) (node (lf 33537051025429) (lf 14966972615) (lf 3522841) (lf 33537051025429)) (node (lf 819750800968704134) (lf 14698569883) (lf 3482023) (lf 819750800968704134)) (node (lf 93091568025196665124454420) (lf 57731139051561) (lf 2064508) (lf 93091568025196665124454420))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2840ad82570419 0x18960f5821e8c47 0x189e05081550419 0x9a4314c4890975) (w 0xc941a9462b8906 0x6b40d781088c5b 0x128423083388c5f 0x13bc2ca853d0c63)) (q (w 0xf842b5856d09da 0x18ce202828907f6 0x18d622d84610975 0x15e431bc5930ad1) (w 0xd5c22d83508c73 0x150a1abc3b106a3 0x18f6292863b8b3a 0x164231fc3b50c55))) (q (q (w 0x190e2ab86418b26 0xe4c322c3c90942 0x11c41fa4393881e 0x1926192833c8c8f) (w 0x192e04a809f0011 0x422326c59d0b35 0x22327c0f1012e 0xd52328c0bf0186)) (q (w 0x194e19284850176 0xd5a2bcc6410af1 0x135c2fc4357815e 0x17d232bc5ff0cab) (w 0x196e2f9865986da 0x150c32ec59d0a6d 0x198626785fe8cbf 0x163429646638c02)))) (q (q (q (w 0x199e2ce85548ccb 0x160423346698b36 0x15fc2a4458189e6 0x19b613b82228cd7) (w 0x155c337c5930a71 0x199e33385428ce3 0x1572339c17707ed 0x162429d46758abe)) (q (w 0x19e623084b68cef 0x53c0d0467b869e 0x19fe09f81248cfb 0x14c2340c59d0aed) (w 0x66416985110aa6 0x1a160ba82208d07 0x264343c1ef040d 0x1a2e04c80088d13))) (q (q (w 0xbd617a82f70cf5 0xbde19d84550681 0xcee0cc84e90a25 0x682289c1eb040d) (w 0x9d40d0467b834e 0x15b42bf853c8d1b 0x1a461ef833f0d1f 0x22349c6710799)) (q (w 0x5dc1fc469583e6 0x1a6612d82068d2f 0xd0234dc26f0341 0x157c29f469d8d26) (w 0x51409f85c88a7f 0x1a7e24784ba828b 0x662350c4730441 0x1a042cd45118a22))))) (q (q (q (q (w 0x1a8e0bc81948d03 0x5dc15886950441 0x1a660f586988d2b 0x1a9606380c10011) (w 0x1a2a353c5890b29 0x130c24e468b814a 0x12921bdc19f06f6 0xe3c2fa44c388ae)) (q (w 0x24c00446a9894a 0xb8c21046ab8136 0xbfc1be83c08d5b 0x11d2091c1290246) (w 0x19942b9437d8936 0x151a1e0c42b05a6 0x19962d0849b8b12 0x1abe2ac85890a51))) (q (q (w 0x1ace1e586b1858a 0xf941f481b10841 0x6ac0d881968d6b 0x3dc08746b78842) (w 0x94c12c81a08d73 0x127235ec2070d77 0x7cc23a821f0476 0x11d4262821e8d7f)) (q (w 0x190c25246c183e6 0x822362c3cd0d87 0x56c10446c78cfa 0x1b2e2c3852e8d93) (w 0xd3a366c1eb0411 0x1b4624086cf875e 0x1b4e29c85930a4d 0x7b40d046d5857e)))) (q (q (q (w 0x106620c83e68daf 0x68236cc49508e9 0x12ea12ac25504ba 0x8e413d425d8cd2) (w 0x139a13dc129024a 0x7bc03e44e789d2 0x6ac22686ac89d3 0x55c1f3819707d2)) (q (w 0x11d424c84da889b 0x564004835903ea 0x107417181a107d2 0x1b6e01883c30d6e) (w 0x7b423a82370409 0x1b760cb81dd0342 0x81c13681ad0341 0x1b7e0f586250412))) (q (q (w 0x11d2370c0970011 0x157c2a546e383e2 0x1a1a28bc5170dcb 0x1b9e0048687812e) (w 0x25c34c46e98c4e 0x1bb60f881a08dd7 0xcf2377c0a10d31 0x1bc623f8391011a)) (q (w 0x17ca321c6430799 0xf22379c5fb0512 0x165425046f58ce2 0x1bde19e853b09da) (w 0x16a237cc485069d 0x10142f646fb80da 0xc9437c46fd8bd6 0x1bfe18a83cc8df3)))))) (q (q (q (q (q (w 0x100c20283e50bf5 0x1b0c1e447018942 0x1c0e33383c88d87 0x6821abc13306ae) (w 0x13c427f47058932 0x1c1e18d83ca89ff 0x1652384c2890671 0x1384000470b8cee)) (q (w 0x1b4c16044e189c6 0x197c36744e385ee 0x1b3e1928481067a 0xb0a386c13b0799) (w 0x3cc093470f87fe 0x181420286068e23 0xdf6197837c8e27 0x15d2387c03f0e1d))) (q (q (w 0x100c22747158676 0x16541e684a10612 0x14ec27584ed0aae 0x1c5e1c784790a72) (w 0x87a38cc2dd0941 0x1afa38dc17b0dda 0x84004829f05ae 0x68238ec3e507ce)) (q (w 0x7ac23a86250476 0x7ac102416582ca 0x7c411d84748e3f 0x1c860bd81a10e36) (w 0x1b7228cc4f10a31 0xb020c3c1870316 0x220c5c3cd0d5e 0x81c31386dd83de)))) (q (q (q (w 0x1c960b981a08e47 0x1c761ae83590e39 0x175c393c22d0b95 0xb12395c1770e53) (w 0x175a396c3150802 0x1452397c5e10452 0xc5427144f189e2 0x16bc395872e8a2b)) (q (w 0x1cc6171829e8e57 0x11341f383e9002e 0x5fa39ac1570e67 0x11d424e819f0e3a) (w 0xa7c19881ef05ae 0xf941f380210012 0x6f4034471d8062 0x1b340bf85a9038a))) (q (q (w 0xc5c03f80170036 0xb0417b829f0612 0xa9414183e305c6 0xfc0c083350062) (w 0x14ec2c884eb0a4e 0x100c250859509da 0xb062448479071e 0x18fc2e280cd0255)) (q (w 0xdec24e83810bc2 0x5fc0cf81c50386 0x1c82095c4b5093e 0x7bc23a812b019e) (w 0x5740b080090662 0xb042e5412b87d2 0x13cc2cd812b0be6 0x100c39a84a10b1e))))) (q (q (q (q (w 0xcd42d783ef0062 0xe3c23c849f055e 0x1c72095c72b0912 0x1cac09583e702ae) (w 0xabc19a83ef096a 0x1abc1e6412b893e 0xc5409d818a8583 0x172c2fe85a9007e)) (q (w 0x7140de80690be6 0x1c7424c84d10342 0x7bc16f82e508ea 0x2414f80570662) (w 0xa0c010815702ba 0xc415283e507ce 0x16a418a870c8317 0x6f403485f30bfa))) (q (q (w 0x68417482e1038a 0x180426884990842 0x12842c884eb0aae 0xcc40f78475090e) (w 0x5740b0800900ae 0x716201849f0062 0x1084172c4d10c01 0x7c366817f0336)) (q (w 0x7141f482e3053e 0x127c018818b0e6a 0x138c01986da8317 0xa941f383e90506) (w 0x12640fa8474838b 0x54c00481a10662 0x17f418a81c502b2 0xb9401883c309b6)))) (q (q (q (w 0xe3c24f808b0be6 0x2412186b8838b 0xb9c17484a90342 0x1ad420181b102b2) (w 0x7d624f83e507d2 0x5cc39481c50bad 0xfbc095818b0e52 0x11e415783350b5e)) (q (w 0xc5415f412b871e 0x13bc29585f307f6 0x1bcc2fe83410a7a 0x1caa0c5c2e50bf6) (w 0x143c0cc41c583f2 0xba6385833c85cf 0x11e422b845b0ded 0xcf423084a086f7))) (q (q (w 0xe0623c85370b1e 0x62a22dc45f07b5 0xe3c23c82af054a 0x189c32780088317) (w 0x9ec2df85a900c2 0x1c5c09681390276 0xd642e28187089e 0x178431f835b06ba)) (q (w 0xfc4018817702e6 0x13cc2cd84b507de 0x165425084030a6e 0x11e41c7853b09da) (w 0x1c3c2e540618912 0x1654354824300c2 0x14ec27584ed0a4e 0x1bcc2f983410a72))))))) (q (q (q (q (q (q (w 0xabc19a82a50bf6 0x186244838f08f2 0xb4a0c3c3ff0c31 0x18426d43418a5e) (w 0xf0c0c584b50e56 0x186095849f0b5e 0x62e1ef81490419 0xce435484650486)) (q (w 0x13ac29c85690b22 0xffc01f82c30a4e 0x11e419a82a50b96 0x1bcc2fd807f071e) (w 0x9440d044e38be6 0x143e39184ef84ae 0x1cac2df84e302e6 0x4ac15780310912))) (q (q (w 0x16bc030808700fe 0x81c0aa86dc8c33 0x13bc2df464f841a 0x11b411b86c68d53) (w 0x5cc354864e8d73 0xd640b246c78062 0x5fc36681ad06ba 0x121c27141658062)) (q (w 0x1292100c20108ea 0x14e42c8833908c2 0xb0c29384e389d6 0x175414483ff007e) (w 0x1b6e23c86090c3a 0x8221adc35b0999 0xd6c235846d0402 0x90c0b281c30db6)))) (q (q (q (w 0x59603f838f054a 0x156c100c57f0af9 0x17f21adc3cd088e 0xb04396446b89a2) (w 0x15f601f846b062a 0x5fc23681c30999 0x524366820b0db7 0x17f42e28633077e)) (q (w 0xe3c23c81330bf6 0xf3435782be877f 0x1b7618a828907f6 0xefc2be85d10b9e) (w 0xefe1c784d10be6 0xce40c5c4650315 0x149c27585390ad2 0xa241ff803f0586))) (q (q (w 0xefc304861d0baa 0xc415286c702ca 0x11e415783ef07e2 0x175c043807f071e) (w 0x4ac0e280610c32 0xfec15f40618b5e 0x10741f3412b8512 0x71631b852682cb)) (q (w 0x15a1dfc01d040d 0x21c28a4057802a 0x6b4103441d8722 0x16fc379841c8a2b) (w 0x175c39086eb02ba 0x8ac01f822d0bc2 0xc415280090b96 0x56c390441d87de))))) (q (q (q (q (w 0x8ac11685e10bae 0xfbc2f9841d0b96 0xd641ae85af055e 0x68220ec4d50bfa) (w 0x1cbc0a781ef0db2 0x5dc1f780310012 0x554397456982e6 0xd6420e81770ad2)) (q (w 0x11f434e441d8b5e 0x15f626a85fc8ad3 0x173e10284ad08e9 0xe441f486dd0bf5) (w 0x188c32785bf003e 0xa942f981a104b2 0x188c0d045d18062 0x242e881390b7e))) (q (q (w 0xc42e781ef03da 0x18662bf852a8ba3 0x1e40fb44fd89fa 0xd642e8872e80f3) (w 0x5cc0bb82af07de 0x1746369833e83ef 0x16bc2be841d03ed 0x15f611585e083ef)) (q (w 0xd642e746238b96 0x188c39385d703d6 0x7dc20e85af07de 0x107620d83e683ef) (w 0x12ea2e7c1390b7d 0x19bc27d446388c6 0x137c26e800089f7 0x1840fb85fe89bb)))) (q (q (q (w 0x81c00e86e080c3 0x7de0f584ef0e3e 0xe4426fc1390791 0x1b6605483508d8f) (w 0x2403980710d81 0x7ac38f8207003a 0x2a413086248d83 0xd5e1d883568dbb)) (q (w 0x115c370c2830e01 0x14e42c8834f0672 0x155c27984eb0a86 0xe3c23c83c90aaa) (w 0x1b8419c44eb864a 0x164623c85390b22 0x7da27dc4fb0679 0x143c0bf46e182f6))) (q (q (w 0x1c0603085f68a1f 0x1b3c36880e10e05 0x16fa386c325075e 0xcf403f80870a1e) (w 0xd542a184f30a6e 0xa942f084850166 0x5cc39783250062 0x8ac2e5470f88f2)) (q (w 0x1c3e38786228e2f 0x150c2ca84c306a9 0x14dc29d84f309da 0x2a41218087067a) (w 0x1b8431286c10b7e 0x18042e285d704ee 0xfbc01882a5045a 0x5dc2e5832508f2)))))) (q (q (q (q (q (w 0x1c041ab870d0e1e 0xa942ff8479071e 0x7dc2df43578b5e 0x11fc1e481390bae) (w 0x13cc2aa83af0e1a 0xa9419286d10a86 0x8b437085d68987 0x13b60bb85cb0b7e)) (q (w 0x13b41c884c30bed 0x1ba2261c03102f6 0x155436385bf0d52 0xebc368854309e6) (w 0x188c0b985f7064a 0xa9433184c30e5e 0x1b42261c49f0062 0x1b4229dc3af0e06))) (q (q (w 0x130c1ab46c7864a 0x18d2030c5af00c2 0x166c36883510dba 0x17d21abc3af0a86) (w 0x1ca42d744c380c2 0x5cc35d864e8dbb 0x1c0624f86628dd3 0x1af2381c17b0c45)) (q (w 0x1c0c35ec17f03d6 0x130c39580310d16 0x172a386c1810b5e 0x1cac345870d0dd2) (w 0x22261c0310986 0x11cc0f78349002e 0x53c0d48209032e 0x22386c68b0c9e)))) (q (q (q (w 0x82423a8155065a 0xe9438686d70d16 0xadc16a82d90a1e 0x193c35c836306da) (w 0x1a2c1f7817702e6 0x14ec2ea450f8062 0x8cc23a84cd0646 0x4e41ca81a1046e)) (q (w 0x1b3410385bd035a 0xa940bf81eb0dc2 0x1c0c1f783f10062 0xd8c2e682b705fe) (w 0xdb4018868b0b5e 0x130c1e1850f0ba6 0xa7614e83e88647 0x130c28786230b5d))) (q (q (w 0x17ea29dc17b0786 0x196c01f818507fe 0x18041ab84f30a16 0x108c22781cf0bee) (w 0x136c196800902c2 0x8dc11984cd08ea 0xb5417d82ff0342 0x6b41b1836d056e)) (q (w 0x7ac36682070292 0x143c191853b02fe 0x5b41e182a50d16 0x16bc1f783f10062) (w 0x1842fa84c300c2 0x616164837680c3 0xd44164c6670795 0xcb613884cc8647))))) (q (q (q (q (w 0x172a030c0610bad 0x8a41abc5e102ee 0x1862d78061045a 0xcc01e812d0df5) (w 0x14942aa872d0796 0xebc18a85430b3a 0x130e2f985fd0d8e 0x13ce363863d0e59)) (q (w 0xb2636383150591 0x17d433184c30b95 0xc0c17d836f054a 0xadc35e81bd09aa) (w 0xc4325837506d2 0x192c1b486e90bee 0x17fc03080310bae 0x142e1c886ce8987))) (q (q (w 0x43423f85c3011a 0x183430883a10c42 0x125411b8499047e 0x198424e423f8786) (w 0xc5409783228743 0x17142fe85bf075e 0x4be33185f70be6 0x12ac09784ad0219)) (q (w 0x8fc07d83a109aa 0x314060833308ea 0x4be054821901ce 0x17dc2f984f30bf9) (w 0x13542fa86630b96 0xebc16442198066 0x198c2fb85f30bfa 0x864075812d0bea)))) (q (q (q (w 0x4be09785ff09aa 0x17d42df847f0a15 0x1fc35586630bee 0xadc16a82d9025e) (w 0x4be1b48031054a 0x11d2023c04700cd 0x5dc09742198666 0x4be1f780610986)) (q (w 0x4bc11fc37500c1 0x182097c06106de 0x89c2f042c986d2 0x8f407b82188743) (w 0x121c259841b0342 0x161c2b183d308ce 0x1aac08682d30a5e 0xe141c6812d04aa))) (q (q (w 0xf2c2fd85bf0706 0x161409586f1078e 0x157c29285370aaa 0x1b1c2a1854b0b3a) (w 0xc540f3847f064a 0x17d41d7848102e6 0x172c2f985e10bfa 0xe841b784d50bee)) (q (w 0x130c03083ef054a 0xadc17582d9025e 0xdd433180310592 0x1a4c37840f780c2) (w 0x11d2095c3250722 0x17fa07cc0f900f6 0x1c5421540f781ee 0x86620284a0825f)))))))) (q (q (q (q (q (q (q (w 0xebc175c3690bed 0x6ec09743a180c2 0x10fc12282ef0957 0xf1c25b8629034a) (w 0x15542d084a1094a 0x151c2ce85890b1e 0x11ec24086c70a86 0xe84175838f0912)) (q (w 0xe8607b8061054a 0x10fe030836f0be9 0x92425143a18742 0x199c1e344ad881a) (w 0x3aa261c3b10ca6 0x1cb403f80a90066 0x150c294864906a2 0x164c2ce85890a72))) (q (q (w 0xf1c2ab85550ab2 0xe8430044f3862a 0x130c27983568743 0x17ca279c3b1062a) (w 0x4b4279850b86ea 0xa941d885fd09d6 0x134423d806107de 0x17dc07b838f0742)) (q (w 0x13ce02c804689d7 0x12640bf826f0999 0x1264196450f833e 0x14be0258008865b) (w 0x1bca29dc0eb01e2 0xdd419c828303ea 0x164c35585990a72 0x15742ab85bf0abe)))) (q (q (q (w 0xe3c23d83cd0256 0x8fc2f9412b864a 0x9dc0bf812b062a 0x1841f780310386) (w 0x4ae2fe85c501ee 0xf340fac3150a15 0x121c2c885930aae 0xfc41f7812b099a)) (q (w 0xc9407b838f00c2 0x89c2e5412b8bfa 0x5ec29cc5e1044f 0x15141aa454782e6) (w 0x16442f08593090a 0x4a424380a9018a 0xd52243c325099a 0x145e24282150a2e))) (q (q (w 0x1e407c86ab0a75 0x79c28b80a9024a 0x131413b85e102fe 0xc0c2a3848704c2) (w 0x4b411f82b705b2 0xa940b6832d0256 0xe3c0fc83f10062 0x18407b85f7064a)) (q (w 0x17f427585c507de 0xada07cc3a109a2 0xc407c82ff047e 0x3e60308369087e) (w 0x175a092c5990431 0xf9437940f981f2 0x128419c84030506 0x150c2ce858f0a6e))))) (q (q (q (q (w 0xc9430084890da2 0x11e41c78375054a 0xb2403083ef0bee 0x6b412f412b81ee) (w 0x1b34360850f047f 0xfbc01886e102ee 0x18cc2fd43a187e2 0x194410481610292)) (q (w 0x4fc266812908da 0x127c0d0825f0386 0x14ba094c32d08f2 0x8240cb832d83de) (w 0x66c0d681a902fe 0x81a094c64b0252 0x1714094864f0db6 0xc541d085e10986))) (q (q (w 0x13442fb85fd0be6 0xfc4152838f0256 0xbfc32580f7093e 0x3e41ba82b70606) (w 0x17d401882c900c2 0xce2030c06106de 0xa2407bc4a90e16 0x134c03085f881f3)) (q (w 0xab41bb41298c02 0x1fc071412b8566 0xe8602e806c8593 0x1a221fc3990679) (w 0x1a04222431f863e 0x4c403285a8890f 0x7ac2eb4131825a 0x17cc18f85a88987)))) (q (q (q (w 0x13e4071803f0076 0x17d431685430b3a 0x1204054813106d6 0xac012807f0776) (w 0x44c1a5807101b2 0x6740f0402b81be 0x9fa01dc1bf04fe 0xfda098c19b033a)) (q (w 0xdac05341e187aa 0x4c40b3871f020a 0x175c26c803b0056 0x36400184c3043a) (w 0x37c0c0807101b6 0xae25a81130696 0xee2eb86cd0c45 0x416002800301b1))) (q (q (w 0x81c0f781eb01b5 0x4140b48167035a 0x5a4116803a82d3 0x78411681810056) (w 0xae06f834b0226 0x36c18fc4c30439 0x1a3430044c380e2 0x36c2eb871f0466)) (q (w 0x59c01d80710986 0x4c206dc0df020a 0xd2c08984c309a6 0x5a401d44c381be) (w 0x44c01580db0986 0x78411680df0302 0xc7c311402b8696 0xb1a06dc22d0302)))))) (q (q (q (q (q (w 0x122437b41138da6 0xc9423e8399080a 0x1a2c12c85f50bfe 0x16fc364871f00fe) (w 0x240fb81a102b6 0x175c2fd85fd0c02 0x34410b826d04e6 0x36c2be82770196)) (q (w 0xac2e281e109b2 0x11c41fb402b845a 0x60401586230442 0x36e353856a8057) (w 0x97a0adc3e10946 0xd942fb41f78466 0x1c7a015c02b063f 0xcf21dfc1eb077e))) (q (q (w 0x38a261c62d0cbe 0x11f419f44c589f6 0x1c82275c5fb0de6 0x10142fd83d502ba) (w 0xe6403880730dee 0x11e40be84ed0012 0x1fc38f83bf064a 0x13642fe81eb040e)) (q (w 0x17fc26986010912 0xf0c11685d70caa 0x1a2a27dc02b063e 0x13ec2fa450f82fa) (w 0x175c0f582070a1e 0x68227dc22d0056 0x966129825902f6 0xe6404382e90949)))) (q (q (q (w 0x11e4244817d09da 0x8b42eb82590bfe 0x180212cc3250486 0x96612c82e989a6) (w 0x13ec12c836b0be9 0x604311802b063e 0xb1427e80e28057 0x14ac335835489db)) (q (w 0xbc018822089f7 0x13f6180843a8063 0xb0a27dc4fb0585 0x1bcc27d450f8c7a) (w 0x68227dc2b9064a 0x5a411981ad04e6 0x17d4345803b040e 0x2a410e80df09f6))) (q (q (w 0x188c2eb81eb0442 0xf541fa403b8696 0xadc180803b02d3 0xa9415c803f0802) (w 0x8b42eb81eb0062 0xee1a581810c46 0x17f401d848105d1 0xc7c1b885f309b2)) (q (w 0x1c403986be8077 0xb6410383bf0012 0x17dc15b85f504b2 0x12d432a836506d6) (w 0xdc401d812907de 0x175c0f580310786 0xac0c08623045a 0xee2c4857a8057))))) (q (q (q (q (w 0x15aa0d6c3bb0c55 0x36c1ee42598b12 0xc7e34783da81b7 0x128a1f7c65d0b35) (w 0x10140ad44a3880a 0x15fc2b6415b8512 0x81c119823e89f7 0xec294423f8412)) (q (w 0xf418c82c7088e 0x145e0bd821c8077 0xac294c3730b5d 0x3ce07982408057) (w 0x1892295c6650c59 0x6fc33d453b80e2 0xeec29581ac8a87 0xfda0d6c4850176))) (q (q (w 0x15e4223452b8052 0x11c410245478942 0x156618c82c68a97 0x22aec4710411) (w 0xf416344e789ce 0x15b60be82208ad7 0x1a6a2bcc23304fd 0x584104457b84ea)) (q (w 0x15fe0e3821c8afb 0x7ac31281c30441 0x15e631285790387 0x87228ac5150411) (w 0x15ec312458984c2 0x166e33283528b23 0x81c0e186df0af1 0x9d428b457983d6)))) (q (q (q (w 0xb6016821c84eb 0x56a28bc2730a2d 0x23421f415b88f2 0xc9426145bd88fe) (w 0x170e0ea85fc8987 0x1482281c51f0a05 0xa4e14982d30d96 0x59a28fc3bb0c51)) (q (w 0x1e20d7c019035e 0x1143514079847a 0x13ce0a184f2847b 0x147a21fc479087d) (w 0x11dc1c9451f8902 0x148623b86328727 0x1bda17ac3b905e9 0x75401d45cd88f2))) (q (q (w 0x56e1fd815a8077 0x20eac1c30dbd 0x14340cc400189ca 0x139629682d28333) (w 0xb4a286c53105a5 0x14d417c42d38a66 0x14b62a8837885f3 0xf4a1bcc54f06f1)) (q (w 0x15941e945318ac6 0x14ce2c1846687a7 0xbe2233c58508cd 0x164c29942f98b3a) (w 0x14b62af852c8a67 0x13920ccc58b0331 0x161c27b44e58b1a 0x141e2c3850689ef))))))) (q (q (q (q (q (q (w 0x14c2291c5870a45 0x154c28045318b0e 0x62a980008a03 0x1422286c5530a19) (w 0x147428245098a3a 0x147638d82228a0b 0xea17ac48105e9 0x11dc251403b8802)) (q (w 0x14d611f821c8947 0x5aa2a7c1bf03c5 0x5e411e8193034e 0x145412f82068aa3) (w 0x87a2a9c46d0932 0xaa4270455f8af6 0xca61a983510652 0x158e30e82890c11))) (q (q (w 0x12e22b2c4fb07b9 0x6bc0884583884a 0x117c2504585841a 0x11dc31b864107ba) (w 0x162e04382f68b0f 0xb1a2c6c315058d 0x1fc0c542c18582 0x18dc23e82f70672)) (q (w 0xeac34f418b8cde 0x16760f680f28b27 0x7bc19880cd00f9 0xf2203ec09701e2) (w 0x18d419e40cd8756 0x155c2aa866f0c9a 0x109422243ab8792 0x3361c480cc8ba7)))) (q (q (q (w 0x175613483b5097d 0x183601f8289058d 0xf32308c4030881 0x99425d43138626) (w 0x188606a85c484cb 0x161a127c51b049d 0x129228dc405071e 0x1aea315c247091a)) (q (w 0xbbc25b4633838e 0x22177c3b30796 0x5ec1fa43b38042 0x1abc16346538866) (w 0x1ac41e6465d8796 0x12fc22b84bc8cbf 0x12fe1338510897b 0x59a288c425096d))) (q (q (w 0xfe2332c71f077e 0x19ee1ae866b8866 0xfd2340c4890d85 0x21c1d5468b88d2) (w 0x10040c3468d8722 0x62c12184e2830f 0xfcc0e3817e8d1f 0x19a425b417f87ee)) (q (w 0x122425b46698792 0x28c27782068d27 0x1a7e17e843a8d37 0x18c2351c38f0a41) (w 0x19bc23b840f051e 0x12400446318c82 0x11dc34740418082 0x1a9e0b7821c8d1f))))) (q (q (q (q (w 0x12d41f9812907e9 0xbfc1af82b68253 0x1d407d42ff805e 0xd7e03b833281f7) (w 0x1aae09d83170795 0x1ac036801100b5 0x9f40cf828080b7 0x9f613f821e80db)) (q (w 0xd4a013c0270a55 0x12ea140c3c90cce 0x18ec32683530422 0x7f419e4211890a) (w 0x8442c78537094a 0xc9423f838f0912 0x84615283f283fb 0x59a295c6430951))) (q (q (w 0xf9a321c2090a2a 0xfd2357c41702ba 0x1c22358c3f300c2 0xf541f246b988fa) (w 0x1afe24086288d7b 0x7822bfc1c90afd 0x1b1e01886c182fa 0xb60f5802d0c49)) (q (w 0x162a364c0d10ad9 0x9741e4458b8512 0x1b2e1ea86b084bb 0x2c427346cf884a) (w 0xd0416983290156 0xa9c17a82f88157 0xbd6326863b084e 0xd0217cc6cf096d)))) (q (q (q (w 0x130a367c14d0a0e 0x149416246d78902 0x1b6e18f833e858b 0xa0236fc28905ed) (w 0xe1c1d486e1864e 0x1bde05983548dd3 0x45237dc3d508e9 0xed42d2850304d2)) (q (w 0x7bc1d941158c7e 0x9a61a4820d040e 0x140e043839105ed 0x3aa2d2c1570419) (w 0xf22027c141009e 0xccc37d463f8266 0xf6c31c84408e07 0x1c2621283f88c73))) (q (q (w 0x1082386c3d507d1 0x7c106470f8366 0xf9c20c829f0962 0x1c560ab836307d2) (w 0xf2238dc3470411 0x5e40c9471d8762 0x1c8e0bb82208e43 0x5dc0c9472b83e6)) (q (w 0xf540ac83e88e6b 0x55c04a82088e6f 0x1cee0ab86cc8e73 0x64a1a3c34707d1) (w 0x9c42ce473d809a 0x16760e0843a84e3 0x1cfe0ab81ed0409 0x1d060b981d90329)))))) (q (q (q (q (q (w 0x1d0e13182670d05 0x16fa3a2c02102c5 0xf54339474784b6 0x196c19285f68e93) (w 0x139a3a5c2b906ce 0x138a3a6c083011e 0x4c0c644e3871e 0x924252474f803a)) (q (w 0xc5c09a83ca8493 0x5440ed8190826b 0x5dc10e41918092 0x1d4e04f857c8ea3) (w 0x197a3a7c1a90e9d 0x35c342465f862a 0x55400981928d0b 0x5a60bd81688eab))) (q (q (w 0xd8233cc67906a5 0x8321f6c47507da 0x1064258829f013e 0xf540ab83e707d2) (w 0x12241d784b68833 0x19261c786488eaf 0x1ada335c1730cd5 0x1d661f383e905c6)) (q (w 0x1d6e1fa8301056d 0x136a38ec1330e39 0x10bc094475d896a 0x1d7e1528748885f) (w 0xc4a3b0c13d0795 0x75c1d04313871a 0xbb423086d08743 0x120c2ea42ef85de)))) (q (q (q (w 0x124e24985528bab 0x1bda2a9c3970c61 0xc2a84631890a 0x18361ff860c8aa3) (w 0xbd20fec3af03f9 0x120433c42f58772 0x19e609c868c8773 0x1d5a346c1ef0e71)) (q (w 0x1142a846f78902 0xbd618682f48aa3 0x1ce61c2838d05a5 0xb9a310c6210bc1) (w 0x6940dd82310a62 0x168c25086bf096e 0x151437286410a66 0x120c0f480b70c5a))) (q (q (w 0xb9a0f4c32508f2 0x12dc0d281bb0462 0x19042d184a10d7e 0x2f41aa85450dca) (w 0x13d427b84dd0552 0x8c425f44f78906 0x168c25086bf034a 0x12fe2a286e50c82)) (q (w 0x163c25081a505cd 0x84c11882670b02 0x3fc29642e78906 0x14cc0fd82d30122) (w 0xb9c25d859f0b46 0x12fc1a782a707a6 0x2cc270800109ce 0x627b8483017a))))) (q (q (q (q (w 0x14341bc80ff01dd 0x6642b88413084e 0x12dc0d2823104ce 0x168c28084a10d7e) (w 0x1b9424d84bf0c82 0x7a4000862d0a8a 0x6b419284790906 0x6142828b0512)) (q (w 0x84c27383d30b01 0xd4c35f82a9016e 0x120c31d864d069e 0x1294000833c81df) (w 0xa2c077858f0a6e 0x619284790512 0x15d41e984050855 0x99c0d284670676))) (q (q (w 0x129415382130462 0xd4c35f84b70942 0x18ec3268599069e 0x419c85370a7e) (w 0x619284790906 0xb22077c1130671 0x1d3439c40ff89fe 0x44e23f86b9067e)) (q (w 0x14aa0f4c09f0d49 0x64a0fdc315080a 0x155a109c04302ea 0xb2620286ff0b0e) (w 0x1154143840707b5 0x1c6419c42e788ca 0xcee320866f072e 0x24626e84f50121)))) (q (q (q (w 0x11d21bcc43707f1 0x10dc26644078982 0xf1c333862c8857 0x2f40484455871e) (w 0x12f2048c0b3016e 0x10243414465890e 0xb761ef83dd05ba 0xede24783b7096d)) (q (w 0x118a204c46f0691 0x4c40b5445d88ba 0x119e323822088c7 0xfd2243c3690bcd) (w 0x178a25fc3d502ee 0xc5423244dd86ea 0x13d618a844488cb 0xafa27bc4e705a5))) (q (q (w 0x1a0a280c30b054e 0x540c7450d881e 0x11dc07c4015832a 0x14b639283f881f3) (w 0xf4a298c15f07d5 0xfda1e9c2a90e9a 0xd02299c179056a 0x164a2bac3ad0752)) (q (w 0x5bc37645938902 0x13322f1c223043e 0xa1427b45e78af6 0x1c660a586a28ddb) (w 0xaaa014c029056d 0x2155c3410a46 0xce2000c489075e 0xa9436c45238cde))))))))) (q (q (q (q (q (q (q (q (w 0x1d141f246d9844a 0xac2e5474587ce 0x68c0d283dc8057 0x35435083608eaf) (w 0xc541d783c681ab 0xf6c0e282be8d43 0x1d8e38586b8838b 0x6642b847658942)) (q (w 0x137e1ca84de8ae3 0xcea3b3c38d0799 0xb2c1f5433b864a 0xa2c15384f68597) (w 0x1da60be83f689ef 0xbb617682f30881 0x1602132c49104c9 0xa1427b83d3091e))) (q (q (w 0xbce04183250512 0xf4e1cb838b0681 0x123e14282a909ed 0xb4c1aa80b90e99) (w 0x20c1928285091e 0x10b40e88446850b 0x664127442d8882 0x93e04a80088333)) (q (w 0x105e0a9841707cd 0xb42223c2a906a9 0x10aa18ec31d055a 0x2f4223427984f2) (w 0xc240e785d28857 0x5dc168801507f2 0x174e0ef81948b03 0x1c323b5c40507c1)))) (q (q (q (w 0x15ec353476d82ae 0x1aa60f582570d52 0x47c12a81d700c9 0x16602c810b0222) (w 0x1960ec81dd0341 0x111a085c13f0b89 0x55c38f40b98172 0x9cc13681a0823f)) (q (w 0xe6e1cd82da8edf 0x50c1e5831b0b51 0x53c38f4771825a 0x1adc17082d08ee7) (w 0x25c05080088eeb 0x636012818c8eef 0x19ca3bcc1eb0e45 0x16fa3bdc72308e2))) (q (q (w 0x1df62f085ff0d32 0x652120c2410341 0x30c075477f80ca 0xa2c37647818086) (w 0x13bc3b786a68517 0x20404484e68d4f 0x1d2427e84be8103 0xb340f8877e8113)) (q (w 0x1bb60bb877b0e46 0x1c463b787110341 0x20c04784e107a5 0x13aa3bfc33f0672) (w 0x1a543bd47838e92 0x14d60f585348d2b 0x7ac10385150d4d 0x1d6e3ad83f68d4f))))) (q (q (q (q (w 0x191c11181c909f9 0x1e160bb877b0e46 0x22353c6a70b89 0x1e2606887878196) (w 0x16ee2dd80870b55 0xdcc2dd878903a9 0x1b340aa86a70bf2 0x75603f83af0776)) (q (w 0x98437285a30975 0x1224054821d0c5a 0x13bc2ff857902de 0x81c24084b50d32) (w 0x55435245bb83d6 0x21c2df46998d9a 0x16ec2bc86990b5e 0x75625a807f03aa))) (q (q (w 0x8c40dd81a50331 0x18a434984a50942 0x175a0d2c489071e 0x1aa430041d583aa) (w 0x1a942d7469981fa 0x18042df8591010e 0x81c28a81550d32 0x175c03f81eb0d9a)) (q (w 0x13bc3b941d583aa 0x3622c8c2730ede 0x8742c881bf031a 0x6360f584ef02de) (w 0x167416a82a30639 0xfe426b83770a9e 0x6322c8c4d5032a 0x22101c0970406)))) (q (q (q (w 0xdc42b146a981a2 0x112c1e884db0d22 0x18740ca83f907ee 0xc4012857b0b22) (w 0x1aa406c802d02ea 0x1c7c08f8149029e 0xc941a583350406 0x80e050809703d6)) (q (w 0x135c09582cd056d 0x1dba095c19507f2 0x4143a8821b0e9e 0x4aa10dc0a7077e) (w 0x8cc35d85430afe 0xd2c19a821d0a6a 0x55435281eb040e 0x652095c1770d9a))) (q (q (w 0x5d401282330a86 0x1b34103812b005a 0x1aec11f412b83d6 0xeec2dd423f840e) (w 0x7ac10386a70d32 0x168c38484bc8a6b 0x17141dd862d0dca 0x5d4068802f04c2)) (q (w 0x12040548009005a 0x28404b809d0406 0x8840ba80088407 0x14d404b80a10406) (w 0x86a0bac1eb03aa 0xcd409581e900e2 0x5d43bc81eb0696 0x5d60ec80148257)))))) (q (q (q (q (q (w 0x1bb40eac0290329 0x13f418081a103ba 0x88c32386730392 0x7a611081f108e2) (w 0x175a101c4c90c8d 0x63408f412b8256 0x1aec2ff418d82ae 0x634053875502de)) (q (w 0x1cec08f807101ca 0x1de41a583350bf6 0x1072053c47908fa 0x1d7c1a7411f82a6) (w 0xebc17c85a10936 0x135c26785d90bbe 0x11f405385dd0bb6 0x4ac228845308f2))) (q (q (w 0x4040d240a7864a 0x1b9432085a3094a 0x130c31682810a8a 0x122419283af071e) (w 0x4ae21983f48203 0x5be15285450c61 0x6360d0870504e1 0x5cc13c84370d15)) (q (w 0x86e0ec8196834b 0x5c60ec81710329 0x9c617a82a70589 0x1cfc2a5841d0341) (w 0x64c0cb81bd0d76 0xd3e3b184a4858b 0x122c24684110a19 0x13bc1a780f9036e)))) (q (q (q (w 0x114604e820d0486 0x178222dc45b0431 0x86c26d450d814e 0x17243c080090096) (w 0xc941a7838f028a 0x7bc10684ef0486 0x12d42f9809d0412 0x4aa29ac1ad0912)) (q (w 0x13a4277818908de 0x2fc078868701d6 0x5142e487810012 0x20c4c155013a) (w 0x62430a4001871e 0x24343824302b6 0x40a285c90f02 0x5240d68489013a))) (q (q (w 0xdcc29a85f302aa 0x10dc094415b8a1a 0x140229ac6170313 0xe3c27184510a4e) (w 0x157419282890a6a 0x27410684ef0486 0x11440c4860888a3 0x274106855d09de)) (q (w 0x187c21986b088a3 0x81c0f681a10312 0x117c1e8834f0486 0x1ae429e84fb07be) (w 0xa242fc838f0d46 0x171a271c09d064a 0x18b4277818d0762 0xa441e880910312))))) (q (q (q (q (w 0x19dc12c833907ba 0xc9410c85cd0b2a 0x15141c780fd090a 0x4fc3c045358a36) (w 0x7bc1d880090b8e 0x90c04882070c5a 0xcf419c84a90522 0x15bc27d853f0b2e)) (q (w 0x151429a845f07ba 0xe3c30387130a36 0x138c304860309a2 0x11440a4814f02aa) (w 0xc9407e809d02b6 0x1434242837307ae 0x56e00085f88123 0x8243c0832d01d5))) (q (q (w 0x56e0ad85f2865b 0x14fc27d859908b5 0x185435c84050a7a 0x185c2e084d10732) (w 0x10c00444518512 0x2c28dc19709c7 0x14240d0814d0352 0xf7c34182d3036e)) (q (w 0x122c2468411081e 0x7bc1a780f908be 0x834104824303da 0x1ae429e84fb0302) (w 0x1a3c2938501064a 0x146a005c289071e 0x10c39040f980ca 0x5e400441b78012)))) (q (q (q (w 0x27c0db43df8326 0x2e0058095812a 0x52429082e50bf9 0xc94228838f0016) (w 0xdcc048815b0be6 0x12c271400b8a1a 0x15740c484ee8123 0x2c2ff415b841a)) (q (w 0xa0c20180f68017 0x17a41f483e7071e 0x16941b9855d0486 0x27419285eb02ae) (w 0x24025844c81ef 0x55c34687810aba 0x27430981450b92 0x55c09f832c828b))) (q (q (w 0x40430285c70152 0x2740d681450002 0x1ab41f34145890a 0x12c10d41ad87d2) (w 0x56c30e40f981f2 0x7bc07c81ad013a 0x824277825104ae 0x3e604e820d0aba)) (q (w 0x3e40d6c1570bf5 0x29c07b8373028a 0x6cc12f40f78016 0x157410483e703da) (w 0x17ec07cc1570b4a 0x6de39883e6828b 0x5120f7c0010be5 0x6b400580f7012a))))))) (q (q (q (q (q (q (w 0x13bc10640f78016 0x27c1ef4145813a 0x64c0de814501f2 0x55c3468091032e) (w 0x2c07b80918c36 0x11e423e80908017 0x1d6a005c3750016 0x10e0b981930086)) (q (w 0xd2c106855d0d76 0xdcc2fc4091812a 0x27e33886b8812b 0x1a8207bc3910e8d) (w 0x51635c80f98ce2 0x3de19285fd01ee 0x70421c81d507ed 0x7b435881a10e4a))) (q (q (w 0x198c07b820708e2 0x13540a7849f012a 0x2c04885f30696 0x1ac41d7851081ef) (w 0x14dc32685f90cc6 0x1a4419f845f07a2 0x11f424f83250512 0xdcc2f085f3090a)) (q (w 0x2440a480f700fe 0x1b42048c0a70016 0x17ea07bc6a10cce 0x12c41f340918122) (w 0xb120d6c20d0aba 0x106404841bd82ae 0x2e1ba800b066a 0x2460b981d7031d)))) (q (q (q (w 0xb4c19f80810b5d 0x18ec17a86770856 0x163c2ca83970716 0xc9424484a3069e) (w 0x195c144847d0902 0x83412185f30bfa 0x109410882c28413 0x1d0c0a684b9001a)) (q (w 0xe2c28381a307a2 0xf4c25183db072e 0x1224202876b0432 0xbd432b828908fa) (w 0x186427d85990bfa 0x14dc29e853f0c9a 0x6041928289067e 0x1fc2f9847d0902))) (q (q (w 0x2c05385e10412 0x362fd84d90786 0x1b6a0a6c4d30be1 0x3417441a388fa) (w 0xc5420281c4801b 0xcd40068376838b 0x111a006c00b0696 0xb4c19f80810162)) (q (w 0x15bc31d82f50a7e 0xf841cb838b0ace 0x1bf42f685210902 0xc942f785ad029a) (w 0xb4a058c28908fa 0x18ec17a842b0102 0x14842b383970716 0x11f419285fd0ed6))))) (q (q (q (q (w 0x2062d784850512 0x14f427d876b0bf9 0x2c1928081067e 0x195c174828908fa) (w 0x52400580a70162 0x17ec2f983c3001a 0xcd41a5837709b2 0x135c1bb400d8016)) (q (w 0x34005834b066a 0x55c1ea8732801b 0xf9c00f87308103 0xcd404040b187d2) (w 0xcd4006837709ae 0xdc4006c00b0696 0x53600585ae8103 0x63a104c0450e41))) (q (q (w 0x1ac435d86330382 0xb42108c55d041a 0x167434f82d50546 0x8f415883f90382) (w 0x19f210dc04502f2 0x946103820d03da 0x11e4080425789de 0x2cc2fc85ff0902)) (q (w 0x53404080a70bc2 0x161c0b783788203 0x56c20281730292 0x13442df85fd04ae) (w 0x4cc140416f8c02 0x1fc192816e84bf 0x17fc2fd838f010e 0xb0e080860082df)))) (q (q (q (w 0xf7414782910d9d 0x12a422f875707b6 0x17ec2fe84050432 0x13ec2cc82c309a2) (w 0xeb41d4853d0a7e 0x11e41c784c3067a 0x2cc2428181064a 0x2042fc850d02de)) (q (w 0x2062ff814d0202 0x55432784d50435 0x1fc0438747041a 0x22080c4cf066a) (w 0x16fc31386870436 0xcd41c8874709aa 0x11f42fd416f899e 0x15143378325067a))) (q (q (w 0x1784059816f0c5a 0x180424083af0202 0x53404084cf0caa 0x1132040c00d014e) (w 0xf543b68101859e 0x16fa0a6c081001a 0x86e1c887470dce 0x4ec3a386e70b4d)) (q (w 0xebc30042918272 0x121405982910502 0x16bc2fc821b0bc2 0x114026805109ae) (w 0x2040a681bd099e 0x2c0538325001a 0x361e183768017 0xce2005c00b0bad)))))) (q (q (q (q (q (w 0x117c0924045863e 0x11e419c80450a7e 0xec412f4081880a 0xbd42928500814f) (w 0x1af42128610824b 0xaa4287414d8d96 0x1ad212fc4850856 0xa240224291853e)) (q (w 0x684392812a808b 0xc0403281d48587 0x1c8c3bd81f10c8e 0x5dc0f4406582ee) (w 0xfaa162c0a903ab 0x1d6a169c159052e 0xba61ea82e582ee 0x1dbc2f1431f805e))) (q (q (w 0xd3e1a581d4865b 0x5dc39182030445 0xdce01880088407 0x15d4280863d0c59) (w 0x23c3a684e10e72 0x1c0a047c38d0106 0x49c03c80f501e2 0x131c26084c9027e)) (q (w 0x4fe291859e81eb 0xf4e0ac83d50eb1 0x97c2ac86d30efd 0x1a0a12fc47f064a) (w 0x12dc132826b084e 0x19042d184ad0a3e 0x151437283970716 0x11fc1dd862d0986)))) (q (q (q (w 0x68a132c4890116 0x17ec37983d1080a 0x3441ab82e90eb6 0x604192834b041e) (w 0x22c0fc872f0572 0x180424082650b8a 0x16bc26c85fd09a6 0x17ca0d1c00b0152)) (q (w 0x68e04a81a306e2 0xd2c19a82b906ed 0x68e0d185f884cb 0x16bc39784d3069d) (w 0x68c2fc800b03f2 0x2020d1c657012a 0x15c4209426b8512 0x17cc14482450376))) (q (q (w 0x128412486f70c52 0x168c1ba8339094a 0x1b9433786410676 0x11fc192862d0a8a) (w 0x9161d78489071e 0x1782124c0a9069d 0x16bc122824903fa 0x113a0fec6010016)) (q (w 0xcb4212830903ba 0x17842e286f7078e 0x2cc057864d0aae 0x14dc33784030152) (w 0x22c19e85cd0986 0x10f424483af03fa 0x11fc19284db0c02 0x17fc1c783c30016))))) (q (q (q (q (w 0x7d422a41dd8346 0x17ec379808083eb 0x17fc19282b907a6 0x24025850b0bfa) (w 0xec42e280c3017e 0x17fc1c780a903ea 0x1b2a05fc5af0bfa 0xcc12f86f301ea)) (q (w 0x16a41ba80eb0be6 0x23402785bf0216 0x7e41a5833500fe 0x171426885fd0016) (w 0x18ac34141fd8bc2 0x854205840d0372 0x5b422084450b7e 0x1b2c0f0842501ea))) (q (q (w 0xcd418a826b0bf6 0x13442fe81f90696 0x150428c85e103ce 0x14fc2cc853d0402) (w 0x14dc31d8355054a 0xc9423f838f067a 0x171410181fd0a16 0x7d41d883ad0752)) (q (w 0x5b626885fd0016 0xd3414586d50efd 0x11fc19283ad0752 0x3d42de85be8373) (w 0xf1c2ab86cb0cde 0xc5413585fb0372 0x7e4192834b066a 0x2dc26885fd071e)))) (q (q (q (w 0x178405d85c5017a 0x2fc0b682030a16 0x17fc0d1800b0b5e 0x17ea05fc1dd09a2) (w 0xd2c15c826b05d2 0xa0c2c040f5864a 0x1dd2040c04d0102 0x2042fd82d3052e)) (q (w 0x2407a85f3009a 0x13442fe80d10196 0xe3c19e853d0402 0x11fc19281a30bfe) (w 0x7e4397404d8016 0xd54152804d0103 0x14dc31d81dd0152 0x19bc2ab871d0b8a))) (q (q (w 0x11fc192808b067a 0x68c2ff838f0016 0x80c0ee404d817e 0x2c05f8081009a) (w 0xf2c01b813c809b 0x19bc30c85570b1a 0x1d34273833f0a7a 0xe1439c84f70a0a)) (q (w 0x11fc1928391071a 0xf3201bc2a7062a 0x1bd2040c13b0636 0x2fe37883910272) (w 0x17ec20280db0431 0x12c39a814902b2 0x61435e404b8d4a 0x100c20285fb03c2)))))))) (q (q (q (q (q (q (q (w 0x12c2d7808b06f6 0xd5c26885fd0406 0x60419a86010bc2 0x198c22c845708fe) (w 0x12042428663071e 0xd2c0d183c3009a 0xb340ca404b8016 0x1632026c1770ce6)) (q (w 0x72411140db8ba2 0x3d60bb84bf0112 0x3c18a830f0525 0xafa007c0e30796) (w 0x23e04782c70046 0x12c24f83af0cc5 0xaa415f413d8346 0x1a8419b808e82db))) (q (q (w 0x17f41ba85f3062a 0x18ec30c85550b5e 0x12c26a862d0a92 0x2c240813d0346) (w 0x2a40ea85e0811f 0x133c1a5808f030b 0xc540a641b98096 0x1e0c18f81d4829b)) (q (w 0x16bc2f0837509d6 0xd2c31685450cde 0x4f402584cf064a 0xd2c0c281b90902) (w 0x12c380804b099e 0x17cc0a684ea830b 0x23c19f828306ea 0x19bc10085af0bfa)))) (q (q (q (w 0xc9431685450a92 0x68c02584d508fe 0x2c0c28485027a 0x3bc1798554811f) (w 0x9c439c86a101ee 0xc6c07585f30066 0x16fc2d4810b06ea 0x1fc046874d009e)) (q (w 0x12140d1847f064a 0x2f4054800b03ce 0x171426a85fd0b5e 0x12c0c2808f0176) (w 0x1be401b86a0809f 0x14dc337863b0aae 0xbd42bb8440806f 0x1af414584250806))) (q (q (w 0x13ac14183850d96 0xc5401b833f067a 0x142c23f83250572 0x2dc2d785fd009e) (w 0x2c04780bb017a 0x4f40d1804b09aa 0x12c24f8663030a 0x13e06f8264806f)) (q (w 0xd2c31d82c50c59 0x7402c408f8902 0x34406587350012 0x16a42e280510f0a) (w 0xf2c096813b0266 0x13c2f980bf0b7e 0xcf41c1855509ae 0x13542f0808f0a6e))))) (q (q (q (q (w 0xc9401b808b099e 0x4f40d1800b08fe 0x166025849f0cc6 0x41424a826d01e5) (w 0x5ac12a81a10c8e 0x6540ed81d70b3a 0x18415687850e6a 0x16a401983d705a2)) (q (w 0xf1418d80e3001e 0x7e41a580590612 0x17cc05f85bf01be 0x155427c84d7009e) (w 0xe141c6833f0506 0x17840478537067a 0x127c33184d50bfa 0x22c02584cf027a))) (q (q (w 0x2c23f8325006e 0xd2c2f082c50346 0xdc114804b099e 0x5b4089400b8016) (w 0x15142a4866f0c32 0xe6a007c289064a 0x166c2ea4037873e 0x12e1d784850176)) (q (w 0x10e4182830704f5 0x72c09181e0809f 0x16621d81c70392 0x1a82030c09f078d) (w 0x1d3433787390aae 0x3c36882a90226 0xa241928315024a 0x27e18b856a811f)))) (q (q (q (w 0x2de19280f90679 0x16205dc3250289 0xdd42d7404f809e 0x155c05a876080b3) (w 0x19bc28284e706a6 0xd401c8739001e 0x4942758391007a 0x1bcc04780bb01b6)) (q (w 0x12041d783250bf6 0x3e2f9831508fe 0x106c20e83b307c9 0xc1433f871101e2) (w 0x3141ea8439060e 0xadc0e381e0806b 0xe4405b40398876 0xe2046c47f011a))) (q (q (w 0x9cc27e4035806a 0xd40be86c10446 0x125413e4035818a 0xedc247408f88da) (w 0x18642d1872d0b1a 0x2d624085490dca 0x1554142864d076d 0x1d3439c86a101de)) (q (w 0xc9404180b50172 0xc54138847f0902 0x6d400881628107 0xa0c08884b307d2) (w 0x20c05b80db0706 0xe421c8255011e 0xc940758033004e 0xd421283d508fe)))))) (q (q (q (q (q (w 0x16a2013c34b0d96 0xbf42aa84f3026a 0x18b401c863b060e 0xd2c05486a5018e) (w 0x1b02041c6cb0be6 0x58c004819b09fa 0xf54058809b0126 0x17140418026811f)) (q (w 0x23c240834b006a 0x1b2c29c808d0b7e 0xebc2f985cb001e 0x1642fe86630caa) (w 0x127c33085af0bae 0x9e19a800b09aa 0x156c2e1820109e9 0x50c3b880358b52))) (q (q (w 0x109404685bf004e 0x1642f9800f0d96 0x16bc26a85fd0bae 0x19541d7800b0b96) (w 0x16a2007c49f0cc6 0x4b40a1865d007a 0x1d1c2df809d0b0a 0x1bcc05d83830722)) (q (w 0xc541d785cb0bf6 0x5840d640278be6 0x171402780e50ca2 0x13541a585e10096) (w 0x127c330866309ae 0xf632a86cb084a 0x13f42bc86c1049d 0x7ac3a9857f0d4a)))) (q (q (q (w 0xf2c0a080348107 0xf4025812d0b8a 0x1b2c21280830bc2 0xdd42f98315004e) (w 0x13542fe8661064a 0x198c32a83af0b96 0x2c2d7800f093e 0x9e0058727001f)) (q (w 0x18b437285a305f1 0x11f42fd8481075e 0x1bac004403588a6 0x11f433c85bf02fa) (w 0x1c7c1df815d0bf6 0xf6130876f0d76 0x20e03f80870ef9 0x124436082dd0bf5))) (q (q (w 0x12ec213842908be 0xc40168261097a 0x1bbc38f80090292 0xe142df87470dd6) (w 0x13542fe84c30722 0x8ac041862303d6 0x9c2eb800b0b96 0x168c2a28637001e)) (q (w 0xebc240862d0dca 0xd432a849f0cc6 0xd624f86630caa 0x1894110803d0b89) (w 0xd405480af0386 0x198c1d7862303d6 0x127c01385d70caa 0x142a007c00f0016))))) (q (q (q (q (w 0x17f400785cb0802 0x13cc0f1402789aa 0x65c02182fd060e 0x194406181590072) (w 0x1714085804f01d2 0xf0c1a5820f0096 0x10941ea85bf096a 0x31c17240358d96)) (q (w 0x47c01a85e103aa 0x2341fd85fb07aa 0xd2c01383750be6 0x17f425a800f064a) (w 0x842013c5af09aa 0x17ec0ab83d50162 0x17cc20083fb0b96 0xd626a85fd06ea))) (q (q (w 0xd42eb80270cc5 0x3c24f83350b5e 0x2240e0804c804f 0x44408b810e806b) (w 0x2439e801d0032 0x18c0ca40398196 0x43408785a90066 0x1c403a870701c6)) (q (w 0xe42e280d90266 0x117201cc0a901be 0xe201ec1e50b12 0xf642a881ff0486) (w 0x1b2a01cc1f907ae 0xe42fd83d5006a 0x15542d1833f007a 0xe0c27f84f10cde)))) (q (q (q (w 0x15342a2863b0dca 0xddc054862d0dae 0x8a4397835703aa 0x17f42df87270302) (w 0xd2c19a84d5017e 0x37c1e1800f064a 0x7e41d78481096a 0xd6013808b08fe)) (q (w 0x16a412b80510741 0x1fc09685cf0612 0x1b5c14083c70102 0xc941eb847d02de) (w 0x18ec2aa84d50bfa 0xe61d784810c5a 0x17ec3b682cf0379 0x12541af86e2807b))) (q (q (w 0x1dbc0d082d90c4a 0xf54365815d0876 0x7ac28b86bb0e3e 0x5bc05385c48087) (w 0x120419283d70072 0x188c059803d0073 0xd2c19a83770bc2 0xe201ec0df0786)) (q (w 0xff42e587790152 0x3e26a85fd001e 0x2bc05383bf0435 0x13f42e286bb0d82) (w 0x17ec36580430afe 0xddc01e81eb001e 0xf0c192834b066a 0x120425a802701be))))))) (q (q (q (w 0x198c01a85d709aa 0xfa2007c655093e 0xfd2013c29702c2 0xa5c39b4035886e) (w 0xf620f84b28073 0xd60d087250069 0xcca021c43702d1 0xb9a025c07b06fe)) (q (w 0x14418e404f87f6 0x18e277818c80a3 0x9c203ac4770431 0xfec164407b861a) (w 0x20e12d86868103 0xa841678171083d 0x59c0f681a105c6 0xf8c13480030362))) (q (w 0x11b425984730692 0x28c106839d040e 0x2bc053408d84b6 0x24e23b81fa811f) (w 0x1a5204dc3fb0015 0x9d8072 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,38388006895679902000422967),(5,92915712581717),(6,963886881912848481),(7,16979255381),(10,96768366002309),(19,1031448572972146821),(20,963883583378350217),(21,1843368),(22,104465887043719),(24,109413689344135),(26,1148542162277073065),(27,139103053660317),(28,125907571646597),(29,4169450589554852831249),(30,626473226597592430477972045996),(32,92918531629193),(33,140203101970607),(34,2353026940507877405003853953908809),(35,62870046267194771252543621),(37,117661972979867),(38,1017924028986687657),(39,13134590742770001485897),(40,932355636939006097),(43,7379454324941129851014),(44,1646616),(45,515044718053547161499015979150),(48,250093207855174734044971270217),(49,9408654724793481027741),(50,8892294523811706249366),(54,139650796011678),(58,14020088513050473963612),(60,100067639189659),(61,38387564205347329960124424),(62,968373436358566035),(64,309519165702428384634584989728),(65,139100368904339),(68,9372026979261384868009),(70,139102516584605),(71,35666890761360860283920409),(72,96218610172049),(73,309519165702428384634585186336),(74,1253472),(77,6235508459202897682505),(78,1031434827868741782),(79,99135754568056224505733137),(85,56826890376898315890425389822840610820),(88,8449626715836416032917),(102,12987079838376621506589),(106,8191322751510859006111),(122,9372026979261384827030),(125,981886983952621719),(127,15975551421770813849608),(128,76170776262431426907381929),(130,963857191877664901),(133,88521223381022),(138,314474552489265612859512143894),(148,17114710242),(149,132506319184038),(151,4132570614954423861292),(152,139650795937950),(159,14130728428601531318340),(173,1148517421788930196),(178,1031448573240516772),(180,130857253134511),(186,1085463728806477957),(191,1017922379652071558),(195,1080989261941514281),(196,17114611887),(197,1032498818955718821412696924228),(200,779215655408902277),(204,2250764014361342476316),(210,1148539962515595423),(215,125355601207437),(219,69219342056131922356371588),(226,20771540473459218784380794667799199812),(234,1144031965378584726),(244,9371909860381366206614),(247,60450977016729466535845943),(251,1135012122142802076),(256,3481969),(257,140200014848150),(260,110512261333127),(265,824251651548455047),(275,11274739765),(286,110512731136135),(287,7047471485557815869588),(288,75564874335436931207626906),(296,846776247426293908),(299,815247201408360596),(300,3449189),(302,314473646569853338256736239648),(314,140200014921903),(316,1148555358832550047),(320,292183169190877664491052728342),(328,623994323798635252136325742724),(334,1031448573777313925),(341,3320765255824928464902),(352,257520848017045989605989679112),(353,1085491767493886121),(357,8707894637619850805385),(370,8338892201600419700870),(373,1253462),(374,13577312604388730724423),(375,63477777053699592938987387461638414368),(378,15237582624165011775561),(379,1531274456545656852),(383,122608969900183),(393,12987016787981436035104),(401,29319919505397767626555414),(404,983027758704023976658423955460),(416,217709342736460),(419,1031448573777313941),(424,1540282755446259734),(427,11207622696),(429,279807093712985204193264795680),(441,896316943107244164),(444,140201021530278),(446,1017933926738911410),(448,15200680126069894455316),(457,37783433323428041827393568),(469,2576153251072795879983591515750420),(473,108312969494662),(476,115465033918161135642271766),(479,103366375415941),(480,4132570621552836050990),(502,75566682269498885455364246),(503,3137877),(515,1148549311787319474),(516,1022438075987951764),(523,1085493419445690537),(534,7464832944337904382841231724101673),(535,17114734818),(543,12544348966810663755796),(550,9298190461721243885704),(557,63145550647122476797166260155119796292),(561,76775202121113060097900676),(562,2576145827361938038853907807453232),(563,130854165987478),(565,2089072),(579,100065826488374),(585,1148555905836744852),(589,3449175),(597,4132570614954759503916),(606,1720444884026638398),(607,130857253134505),(609,292188911588520833979833827348),(610,2352987320683521356116354364768264),(622,100065826373686),(623,12987070831177568067609),(626,216060075294796),(628,7748447747163028619411),(630,2109568691251538281200733216997384),(631,103915996954781),(638,1144046262788087982),(641,12544222866020157857817),(649,103366375415956),(650,99517749108884),(651,100617260753055),(654,104465886970006),(660,1843224),(661,309520072655047512638869700640),(662,1071965575448985769),(663,761192459464155270),(664,1062975419295572101),(665,124259243729031),(669,855784546662260883),(671,3514709),(673,105015844151461),(675,2535603292889062655211326757535792),(677,124807187701924),(679,1080968925809049744),(681,1878069770868924493),(686,124806717800596),(687,1148518522240204950),(690,128452648465125391567962148),(692,250093207781356229803022483476),(694,100617260548231),(700,1144014922813980820),(701,140200551833772),(702,1031423832416747653),(703,131403921899695),(705,14094388902452215595070),(707,126035128867289459990429732),(709,102762421323924269040902169),(713,14093884482799195054142),(718,1144046262788145329),(742,37783433354950489835978772),(743,85768416796697),(745,1085460430070096008),(755,9408965508355497320620),(774,99135643833552435346219033),(784,118207633866782),(785,12215189529),(786,104465887043734),(789,14020088509750529450013),(790,12618104422856248696854),(791,6383316631413488566420),(792,12617964804669589348377),(794,1720444882952806462),(795,3416421),(796,2353039321721917269672125079879748),(797,3383639),(799,12986944728738600050713),(800,3416445),(801,8412530547011919970436),(802,309521886338974382107604516896),(803,15973376166),(804,102763306875732796166021140),(805,99516071190662),(806,3383679),(807,846776247090577542),(808,87421443301508),(809,132506319249583),(810,2072672),(812,1646676),(813,688200),(814,257520848090832965900827885576),(815,279805884528888644087987830792),(817,1032316),(818,8412562074958963245224),(820,314473646569911886701293961248),(821,132504440135849),(822,1148518521434792086),(823,3416405),(825,124258102993065),(826,3514721),(827,3449173),(829,1085485719441686679),(832,314474553190431072933779046432),(833,3320765255823988736044),(834,968374537145360519),(835,103366241001619),(836,117110606307475),(841,14093884498194169970782),(843,130855172759721),(845,959366238379032733),(846,287231408959917638049996210196),(847,1144046262788169902),(849,37783101282034714451451940),(850,100615582834820),(853,12986944728737324933137),(855,1085493419445756077),(856,15973761121),(857,257520848090832965900962103304),(859,9298240007366002417800),(860,12544240884268099321929),(861,139100905971886),(863,14093884498192559169598),(864,125907370434695),(865,309521886338924840862301519904),(866,309521886338924839761984585760),(867,125906363760775),(868,100617260621959),(869,15973785697),(870,100617461989524),(872,12618144956902162448454),(875,314471832295657678928018063380),(876,846811137941312940441556729943),(878,12080971928),(879,12544240884268099248148),(880,292183169190877666690411528214),(881,1126024165750956215),(884,37783285731457754636484630),(888,12544222866021097578525),(889,125357748035653),(891,14093884498193632993367),(892,12617996332616766767159),(893,137454323122354),(895,12987016787981905764384),(898,140204578291884),(901,3121493),(902,15369535652),(903,1135039063399170237),(906,76473007717342780983779497),(907,11274739737),(908,309519165702428380786294431785),(909,959375034673414308),(911,103366375415972),(913,100617260703894),(915,11274723353),(916,12080971801),(917,100616656568467),(919,12215287833),(922,100616656683144),(926,905316444975431813),(928,132502896582792),(929,38386715538020300621275180),(930,8707894651362471149736),(931,139100905971740),(932,125907370434729),(933,1646675),(936,104465887019177),(938,815244452427899013),(942,138554573062271),(946,2535603292888878156238794730913865),(947,12986944723789992796192),(948,124258102993031),(950,125907236200617),(951,105015642783903),(955,99516339626118),(963,824246153117745284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1538428,get4 s1538428 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1538428 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4a2053c3a704f1 0x412057c3d5086a 0x1aec12840b58a2e 0x89413084bc816f) (w 0xfdc1fc8471084a 0x1b441a982a50152 0x2e61d7863b0c9a 0x10cc3a080290a59)) (q (w 0x7c401a40bb833e 0x5dc2bd821d08e2 0x2260e48088817b 0x2fe0bb820303d1) (w 0x30e172802f0ce5 0xee206dc1bf0341 0xfe431d864d084a 0xc8c1e582a50aaa))) (q (q (w 0x64400440e3875e 0x16a406880cb0ede 0x38c099813b0b8a 0xc540548471043a) (w 0x196c05f86630186 0x17d426a836d0bfa 0x5dc007849f0696 0x135c39786dd0bf2)) (q (w 0xfe432386d881d7 0x18d425b8261084a 0x18ec1d780b908c2 0x54439a40b98c9a) (w 0x34406580090ede 0x22604484be81df 0xca4193804f0681 0x18ec1d782f506a6)))) (q (q (q (w 0x3ae07585ae809f 0x2e2079c29905b5 0x88a05cc48102ee 0xff430240f7805e) (w 0x1caa07cc1870c0e 0x4c42a7410d8182 0x44639385ae821f 0x1a0a089c7470bad)) (q (w 0xf9208bc1d103a6 0x47e19082e105be 0x2cc13086250bc1 0x2ac02785930152) (w 0xa3431b863b0c9a 0x19742ab8555050e 0x173c01f83cb00f6 0xdbc07585af011a))) (q (q (w 0x12041d780f9062a 0x172c2f985fb0bfa 0x135432a849f0cc6 0x10141fe8442809f) (w 0xd7401882b680f7 0xfd41fb82210862 0x5402a81948063 0x129c22984a88247)) (q (w 0x3942b6864a824b 0x14740e4846681cb 0x1ada094c19b02f6 0x84c2974135802e) (w 0x4f608681770326 0x15920a1c423089d 0xcf42e6853d08be 0x53623c8764828b))))) (q (q (q (q (w 0x58e22b846106a9 0x118422f84530089 0x136a0b3c4a1008b 0x10541f2416d816e) (w 0xeb4185832282df 0x61617882aa82e3 0x61e16a82d90749 0x17a0c6c3af0d01)) (q (w 0x1140a6405f8396 0x4a427e84668323 0xb8c09a412986ba 0x4d60ac83e707d2) (w 0x1a8c02281830a8d 0x11dc18a8401071e 0x11e436b4045880a 0x3841404183875e))) (q (q (w 0x98c133819881c3 0x17e183805e8327 0x8820cbc1a70179 0x23a0ccc1f3019e) (w 0x18fa047c38f064a 0x72421d419f876a 0x18ec24082ee8347 0x6b61d783cb0c9a)) (q (w 0x36e11981a901b5 0x5540bb87550d99 0xb5417d814282ab 0x1a6c0ec866b0176) (w 0xdb41b186b108e2 0x50e15887688177 0x5741f381b30e3d 0x5a40e482248353)))) (q (q (q (w 0x8cc289416982f6 0x6c403b86248363 0x14ec289407380e6 0x1cc23a82370476) (w 0x682039c1eb07aa 0x1cc1ea817b0352 0x7ac038822080ef 0x6cc10541a980ee)) (q (w 0x6820d8c15d07ce 0xfd40d481b10afe 0x7ac1ea807300ee 0x9c058857c80e7) (w 0x50c004402782c2 0x6c41f4801f0162 0x1cc0f583d502ba 0x6a60f586c680ef))) (q (q (w 0x220d9c44907c9 0xf5401380730352 0x11241f3402783d6 0x3cc0b782da8353) (w 0x89411d84750656 0x7ac1f882b7005e 0xf5432986af0342 0x22079c431004e)) (q (w 0xecc0d9416f853a 0x3cc1fb817d02de 0x3ce013807307aa 0x5be004816102dd) (w 0x1cc1ea83f502fa 0x58400441b5804e 0x6c41a183e88373 0x132c2bd847502ba)))))) (q (q (q (q (q (w 0xbc0b4822509fa 0xf540b7817d07ee 0x6d4013807303d6 0x3cc14a81b282d3) (w 0xf5401381b502d2 0xf54039816e804f 0x5a615a876881e7 0xb6c12984310841)) (q (w 0xecc14d820b07ce 0x7e1ea8009003e 0xdf400f81b907d1 0xfcc0bd80770342) (w 0x3cc03981eb07ee 0x7e1ea802702d2 0x5ec09584af0841 0xdf419781a108ea))) (q (q (w 0x2c414d820b05b6 0x240b083e907ce 0x3cc03981eb00ee 0xacc15783d502d2) (w 0x15b200fc027003e 0x157c2bc402781ae 0x150a039c1eb0a2a 0x1c8c111819503e2)) (q (w 0x14e0bb813d00a6 0xd623484990069 0x1de35f81bb0d25 0x59a058c2a702e1) (w 0x11e40a240f388fa 0x14c03280f48257 0x54c0ac80bd0d4a 0xe40044053827a)))) (q (q (q (w 0x55c0db403983e6 0x1d9a032c3d50eda 0x160c22740f58622 0x18c40c28352828b) (w 0x6820acc0b3090a 0x58623881f1082e 0x1d42097c231025d 0x1408280dd01de)) (q (w 0x59e16b833281bb 0xc60bb804d0061 0x5fa0b7c51709dd 0x53c1044171856e) (w 0x5ee12b80630eee 0x1da0bfc1810e4d 0xaec37c4185875e 0x1554337863b0672))) (q (q (w 0x6c619283c70aae 0x12e025807908e9 0x1d2203cc55701e9 0x1aca07ac20306ba) (w 0x1e20d9c30b054e 0x11dc0e240798aa6 0x6de0a8873c836b 0x14c20dcc1530279)) (q (w 0x6ac1658055002e 0x6e40c7873503b6 0x1d2401780bd02a6 0x1c14371415382ee) (w 0xfc426641b98342 0xe1c1e041bb86c2 0x70e1ea86ae837b 0x7162a583470419))))) (q (q (q (q (w 0x71e1a4836d0541 0x87439181530111 0x1184362408982ee 0x19bc23c824b0de2) (w 0x72e1c783cd0aae 0x74e1d780e10dad 0xeaa0ebc3670c1d 0x118412e41dd876a)) (q (w 0x220f0c3af0502 0x1922067c0d7019e 0xac2f440d788f2 0x1db4080806483cb) (w 0x188c2d6410187aa 0x112c0b0803083cf 0x1b02018c3d50ca6 0x136a07bc17d01ee))) (q (q (w 0xf0c060821f0992 0x3060f983d50d62 0x1d12061c0c3017d 0xcbc0dd41618842) (w 0x50408c83770cda 0x9dc1de806f092e 0x17c08f82db0876 0xf5435883c3060e)) (q (w 0xbf4190405f8006 0x46402f80688233 0x17e1e183d50d62 0x1d2406180f50251) (w 0x1bea07ac3d502ee 0x5a41d981f30662 0x4fc37b411987aa 0x127408c85f7064a)))) (q (q (q (w 0x8414f819d05ae 0xf941f387450506 0x180435884250892 0x175c23f83d5085e) (w 0x13542ff838f003e 0xdbc08840218bea 0xc400f85d70042 0x862f083d50d62)) (q (w 0x44623d808b0c91 0x1bdc2cf866f0cb2 0x16bc2ff83670bee 0x1804010837509aa) (w 0x178400f85d7085e 0x861ea86b1084a 0x7c1b680f50e51 0x30c0a9809c8233))) (q (q (w 0x1bdc300872707aa 0x17d408885370c9a 0x37c07585ff0232 0x1ac4212801f0bae) (w 0x16a204ec34b07aa 0x100c0d5803b00be 0xa0c00b801b0536 0x17f40af870d07ce)) (q (w 0x14c2e583750be6 0x30400480430696 0x3c26d84c901ee 0x1ac41e1836f0bea) (w 0x6e04e85af07aa 0x6c0b081670371 0x3c26d80c10086 0x16bc1b785f500a6))))))) (q (q (q (q (q (q (w 0x7c1ea834b013a 0x7c394401b8786 0xda42d7836701ea 0x1784010801b0bee) (w 0x178400f86dc8037 0xe200dc01b012a 0xc407a80890286 0xf542f0801b097e)) (q (w 0x16740cb87348037 0xfd40268301059a 0x1e1a00fc1770ce6 0x6dc0d381310412) (w 0x86238875102ee 0x78c08282a300a1 0x10ec16a80210ede 0x11c42bf87510992))) (q (q (w 0xc60b6816a8043 0x2406580710262 0x8400a818f047a 0xdb40bb857f0992) (w 0xd9c05f837106ea 0x8600f84710ea2 0x69c0df80bd0061 0x2439a819500e2)) (q (w 0x1a5c15882cd01ba 0x7c23887510042 0xdd41b88367017e 0xd74061401f82ee) (w 0x874010c4710ce6 0xc60bb82030992 0x5dc10e80210445 0x18040ee86208043)))) (q (q (q (w 0x119201cc47f0116 0x16e42d583fb076a 0xee2da85b70b62 0x17e401d80390be9) (w 0x6400e8109025a 0x12cc39a83830746 0x136c0248239083e 0x36c087827f0262)) (q (w 0x55400a85d7039e 0xd8c1b280d5019e 0x1094130817706d2 0x68c18282d905aa) (w 0x19cc238872308d2 0xc401081c909fa 0x17da00ec01b003e 0xf201cc4db01d6))) (q (q (w 0x2dc1028345034e 0xe61bb84db0072 0x17cc2fb809b0bf5 0xf62fa803b8bfa) (w 0x7406d803906d6 0x13f4339846908e2 0xc40e481a305aa 0x7600d801f0042)) (q (w 0x6840b5823304a1 0x2406580710262 0x540c78195004a 0x11c43918177003a) (w 0x840e484fd0ce6 0x7600d801f0062 0x240878019008d 0x39c07480c7032a))))) (q (q (q (q (w 0x7409e810d018a 0xc1c33984710e46 0x7240d184fd0d3e 0x7c01081770062) (w 0x19c087401d8036 0x3a41b981950032 0x4f408680c501ce 0xdac26d401982ee)) (q (w 0xec2fb85f501d6 0x36c06c80710a26 0x13b2012c01f0042 0xfec0428319026e) (w 0x17cc2fd85bf0b52 0x4242eb85af0bfa 0x4c02480110a2a 0x3bc3b783730066))) (q (q (w 0x9406581210236 0x6405482a501b6 0xd7415b82fb0606 0x4600f8021005e) (w 0x1ac08381c70079 0x20c26d401380b6 0x81c00983cf028e 0x32c038813102d6)) (q (w 0x540c781230012 0x840bb80190022 0xc0c17d82d508de 0xbc00f835d056e) (w 0x63c0ed80548023 0x197a009c1770e6a 0x17cc2fd85f907f6 0x65409680330bfa)))) (q (q (q (w 0x61c00981a70c5e 0x4341bb83490706 0xa940bb80090542 0x4e00f82b705aa) (w 0x6608281510279 0x6400480710025 0x134c137827701f6 0xb6400885e7099e)) (q (w 0xd74234846f056e 0x119c32382ff005e 0x8400e869707ea 0x4600d8177003e) (w 0x3ca009c17306f1 0xfec0c840198e16 0x442f0401d880a 0x122c1d486448023))) (q (q (w 0x961c7801c803f 0x1372017c0110c45 0x17fc192838f003a 0x79400d85eb001e) (w 0xbc2d685ed0022 0xae008802a8063 0xbc2d68031090d 0xbc1b785e4805f)) (q (w 0x91c0e88682805f 0xd6c14382a7049a 0xb0432f852b003e 0xc541fe83950272) (w 0x7e23b8405007e 0x15cc05584810859 0x156c272863b0402 0x1acc1e582a70aaa)))))) (q (q (q (q (q (w 0x79a018c03f062a 0x392017c011005e 0x642c5403383d6 0x199200cc4050732) (w 0x15b4068813103ee 0x22016c1eb005a 0x13bc1df86870d92 0x172a01cc1eb0a2e)) (q (w 0xda42d7403d8022 0x32401980728087 0xda436e40338b5e 0xce01780110066) (w 0x15b43bb85030b7d 0x149c0f580730cde 0x5fc144860d0bae 0x17f401785f3062a))) (q (q (w 0x17ec01e83670066 0x11e1b185f50036 0x44a024c3630be9 0x149c2ff866f0a06) (w 0x17ec379860d008a 0xc5439385d7077e 0x17f400880490be6 0xbc02380cf0066)) (q (w 0xce01e801b06ce 0x16ba01ec0110e4d 0xf4022c5f506de 0x17fc00785f6807b) (w 0xf42fd8719008f 0x6c2fe80330be6 0xdd439385b4807b 0x17fc1ba80ea8093)))) (q (q (q (w 0xdd439385b2809b 0x146019803d0022 0xe3c095808b00b1 0x1440a583fd064a) (w 0x17f401e8049080a 0xdb42fa801b0022 0xf4028804d007a 0xf600885cb03f2)) (q (w 0xe4c14683870061 0xebc244865d0c8a 0xc5401f840508ee 0x17cc2fd86010bfe) (w 0x16bc1b6804f01f2 0x26401680088063 0xb60f586430146 0x36401c85cf0b5d))) (q (q (w 0x1400180a500e6 0x13c1b78031005a 0x162fb836d0b96 0x17dc26d800f0be9) (w 0x4aa002c5d7000a 0x1c7c103814900fe 0x45c03d402d83d6 0xe9c1d484cd084a)) (q (w 0x11641aa862d05da 0x68405483dd045e 0x1cc11f84930292 0x1fc14786cd0a2a) (w 0x96410086490672 0x16542cb863b0cee 0x90c27781250b1e 0x7ac1fe8405005a))))) (q (q (q (q (w 0x17ec1c78479064a 0xb62ff81eb04ea 0x16bc2f9801f0b7d 0xdb434d836f0bf6) (w 0xb40f582750bea 0x133c2ff85cb099e 0xf42eb80050bee 0xbc008801b0066)) (q (w 0x17e2002c5fd0056 0x1364002c0050056 0x11e423b860a8023 0x4600885f8803f) (w 0xae19283af00c1 0x6b41e483930379 0xebc24086f7030a 0x19d42c7864d0912))) (q (q (w 0x10cc05d402d8b32 0x18040c185f6805f 0x190a018c38f0116 0x28c34d8073016a) (w 0x1884039403383d6 0x19d436f819f00fe 0xe62ca85990cee 0x1a4037811d0c49)) (q (w 0xc242d485c50c42 0x183404f819f00ae 0x69c2938557004e 0x1c7c332818b035e) (w 0xa2401c84a50486 0xf0c2fa8377071e 0x13542ff848908ee 0x60400882b901be)))) (q (q (q (w 0x7ac00d85fb07fe 0x1411685d70bc2 0x18ac12684aa804f 0x1b0c0d9866904ba) (w 0x16fc2e78395005a 0x17dc01983af0902 0x8b42eb802706c6 0x10f40c0803f07fe)) (q (w 0x6c2fd84770bc2 0x1426a85ff0912 0x118a013c01101be 0x10433580cb0d36) (w 0x174c152818f002a 0x16a42df835103be 0x168435584df0936 0x2e41d786bf0aaa))) (q (q (w 0x17dc13082170152 0x6c1b1802103aa 0xae426a85ff09a2 0x9c2e583570022) (w 0x42010c5e1000a 0x54004400d801a 0x1435881690896 0xb62f081990022)) (q (w 0x2434b844b0029 0x11c4391868506ba 0x840068199005a 0xae401385cb06ae) (w 0x3606f80050bc2 0x50c06884710ad9 0x120404785c50bc2 0x17dc26a85ff0022)))))))) (q (q (q (q (q (q (w 0x1400685f306ce 0x1afc1f786488043 0x1894039826100fe 0x9e1d787270bae) (w 0x173c1df81eb02dd 0xc414080090bae 0x13442f080a90196 0x23c2e28325071e)) (q (w 0x17dc26a85ff0022 0x754013402d800a 0x17842fa8021005a 0x6c2fd847709a2) (w 0x441d784d50bfe 0x17cc1b385f70902 0x17cc1b68005001a 0x8602c800d801a))) (q (q (w 0x1bdc03b812f0949 0x14fc32685990d7e 0x53435c84110a6e 0x120401583250616) (w 0xe3c2448477075e 0x17d401085f305d6 0x17fc00685af06de 0x4421e801b0bf6)) (q (w 0x1344300800509aa 0x35c2ff4005800a 0x5c226400d801e 0xf54032876d0e2a) (w 0x18dc320845a8023 0x83200bc40508ee 0x1bfc121856101fe 0x15740c4401b8126)))) (q (q (q (w 0x712010c0a304ae 0xf9c38682990e1e 0xaf40b1402787aa 0xfec00d801700ea) (w 0x190431d80270bf6 0xe5437f85570aaa 0xae41bb80210b7e 0x2cc06f834b0786)) (q (w 0x175c2ff84d10bfa 0x5e26780050452 0x18c4189802302b1 0x6e337863b0aae) (w 0x21c00684c50a6e 0xe9c0d2817b0b7e 0xc9423c85c50502 0x196c2f9808f071e))) (q (q (w 0x2cc24286e9002e 0x175c2ff84d10bfa 0x3626780050452 0x16a41bb809102f5) (w 0x173c09d85c50042 0xd2c1e1800d0266 0x1411485d701be 0x5e07084c2801b)) (q (w 0x10fc262801b0701 0x5ec2df85cf010e 0x5c1d383a9034a 0x196c047838f0b8a) (w 0x2cc24282b90e96 0x5e2fe82290bae 0x102415282830369 0x95c0c4801307a2))))) (q (q (q (q (w 0xe0c1ca85bf0146 0x17f41fd84cf0bfe 0x29c031401389a2 0x173c2ab85c5078e) (w 0x4c04085870266 0x17cc1bb831507f6 0xd42028477002e 0x5240ab814f0bf6)) (q (w 0x175c2fe85ff001a 0x1411484d1099e 0x3606f834b0786 0x4d408040138c02) (w 0x55c0e2401787aa 0x8629485f88037 0x4b408581cb0b7d 0xec42e28651024e))) (q (q (w 0x5c0d885d70096 0x132426384c10016 0x17ec1ea86cb026a 0x13442358315003a) (w 0xc942f980010c02 0xdd419a8005041e 0x1141c78479093e 0x11402385f70042)) (q (w 0x175a005c0430b5e 0x5740b2401d844e 0x101c00e81ed0342 0xc14882d70666) (w 0x2bc0b88437000e 0x17ec30083d50d96 0xc942ff80250002 0x17dc2f985f5001e)))) (q (q (q (w 0x17f41b4837506de 0x840058005041e 0x17dc0f786008003 0xda426883750bfe) (w 0x141b785f509aa 0x62d780010042 0x4cc2e780f10b89 0x1e15a83f88007)) (q (w 0x2e00087170009 0x406f84d906ed 0x135c00b8622803b 0x141078377003a) (w 0x762eb800101be 0x7600e83710bf1 0x741b380110c45 0x175c0008005041e))) (q (q (w 0x861b285f8803b 0x188c1b884d90075 0x17e40008005041e 0x762fa8021003a) (w 0x55c16182350e35 0xf540e1801b0eda 0x741b585f88037 0x661fd8018803b)) (q (w 0x66c26d801b005d 0x28c0098257096a 0x37c1a58377011a 0xae400e83c30002) (w 0x83c311801b8bae 0x12e2010c001000a 0x129421284110326 0x19342cc83f90942)))))) (q (q (q (q (q (w 0x14dc29f8179056a 0x28404b82f70012 0x120c07e85d700fe 0x2b408a40238912) (w 0x13a42e280ed0006 0x73402a800900ba 0x5d433d8359056a 0x19ac0ec84330e82)) (q (w 0xe3c011825702e6 0x17d437985fb003e 0x17dc2ff83630022 0xae400080df000a) (w 0x18042eb84d50042 0xe00e800b09a2 0x1e0048179000d 0xf540ab81a90d95))) (q (q (w 0xdda00fc5d7003a 0x9605187770a66 0x834015c25b09b5 0x741e185d702b6) (w 0xad40418008805b 0xfdc0ca802909b6 0x70421c8437002a 0x56012825702e6)) (q (w 0x95c10384370055 0x25c00383768053 0x406f80a30142 0xae00e83c30bae) (w 0x193c10384710a65 0x52435185ff04b6 0x2c2eb801d005a 0xd8c2fa80030bfa)))) (q (q (q (w 0x1b2a017c0210bee 0x406f83d5002a 0x175c15c801d0786 0x902018c0030016) (w 0xdc081814f0872 0x17fc12d84b3040a 0x109431c8403080a 0x11f4234847107a2)) (q (w 0x17d4012802b0de6 0xd8c18a83fb005e 0xc42fb85fd0bf6 0x37c010800b0006) (w 0x741e185d70002 0x34c1f640038572 0x10ec3bb806d060a 0x11a40e480290992))) (q (q (w 0x17fa010c46f08e2 0x81c0a481130d46 0x11c4010802b005a 0x741e18005041e) (w 0x17ec2fa800301fa 0xae42eb83630022 0x862fe801b0bee 0x37c01080150d61)) (q (w 0xae400e83c30002 0x5d400340158bae 0x8c12b81730392 0x1b42ff807d071e) (w 0x5426884d50c02 0x4437985fb08fa 0x83c2fb83630bea 0xc15c801d000a))))) (q (q (q (q (w 0x83c31185d70036 0x1b82001c001000a 0x5a003c3a90712 0x562eb8157004e) (w 0x17ec1b180190be9 0x136c00a800d0bee 0x16fc00e83c3093e 0x83c00086230006)) (q (w 0x22006c43d000a 0x1aec1288689014a 0x2cc071817902e6 0xc2e783630bee) (w 0x198c2ff801d062a 0x431185d7001a 0x17ea004c005041e 0xe4404386f30ad2))) (q (q (w 0x241bb85f50022 0xae41e180df062a 0xc2df801d0b9e 0x83c00086230bae) (w 0x1d0c0a24009800a 0x12840ef824d0806 0x16642d480cd094a 0xc5c185864d0aae)) (q (w 0x14dc337853f0612 0x1bcc03c858b0d3a 0x17ec23b82b9010e 0x361ca84890906) (w 0x7841c9824d0e85 0x2c41d7818d000e 0x17d41b185f70166 0x120c2448395001a)))) (q (q (q (w 0x17ec30085ff08ee 0x17f400f84d109aa 0x173c31185bf0012 0x4002820f0006) (w 0x1e32d8003803a 0x3c26a81d70c0d 0x4a004c0070006 0x17fc1c7847903a6)) (q (w 0x1d2c00e80070012 0xd9c2fb80b3090a 0x1400080030be6 0x4002820f0c46) (w 0x2c3ae8012800f 0x127c21e83c30002 0x17ca003c01d000e 0xd9c2fb40098006))) (q (w 0x1e00380098012 0x1c2ff800f0011 0x1411480030cb6 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h96 h115 h116 h122 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s1538428 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1319,Z2666,(R (R Z4078 u32 32) u96 96)⟩,⟨Z463,(R Z1604 u96 96),(R u57 Z3011 57),Z463⟩,⟨Z683,(R u101 Z1996 101),Z3447,Z683⟩,⟨Z989,(R u101 Z2322 101),Z3833,Z989⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1391 u92 92) u123 123),(R Z2803 u117 117),Z4167⟩,⟨Z502,(R Z1761 u97 97),(R Z3179 u64 64),Z502⟩,⟨Z762,Z2058,Z3635,Z762⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2376,Z3883,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z173,Z1496,(R Z2880 u64 64),Z173⟩,⟨Z541,(R Z1840 u44 44),(R u128 Z3239 128),Z541⟩,⟨Z808,(R Z2143 u44 44),Z3715,Z808⟩,⟨(R u85 Z1159 85),Z2429,Z3952,(R u85 Z1159 85)⟩⟩,⟨⟨Z383,Z1553,(R u57 Z2924 57),Z383⟩,⟨(R u28 Z577 28),(R u101 Z1934 101),Z3321,(R u28 Z577 28)⟩,⟨Z929,(R Z2222 u123 123),Z3764,Z929⟩,⟨(R Z1230 u96 96),Z2567,(R (R Z4050 u32 32) u96 96),(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1338 u92 92) u122 122),Z2766,Z4113⟩,⟨Z474,Z1726,(R u57 Z3106 57),Z474⟩,⟨Z718,Z2011,Z3496,Z718⟩,⟨Z1018,Z2333,Z3861,Z1018⟩⟩,⟨⟨(R u65 Z118 65),(R u28 Z1397 28),Z2815,(R u65 Z118 65)⟩,⟨Z512,Z1774,(R Z3184 u64 64),Z512⟩,⟨Z775,(R u57 Z2080 57),Z3654,Z775⟩,⟨(R u85 Z1104 85),Z2383,(R (R Z3903 u32 32) u96 96),(R u85 Z1104 85)⟩⟩,⟨⟨Z179,Z1518,(R u128 Z2887 128),Z179⟩,⟨Z548,(R u108 Z1846 108),(R u128 Z3246 128),Z548⟩,⟨Z883,(R Z2168 u122 122),Z3721,Z883⟩,⟨(R u85 Z1170 85),(R (R Z2458 u44 44) u64 64),Z3972,(R u85 Z1170 85)⟩⟩,⟨⟨Z402,Z1572,(R u121 Z2939 121),Z402⟩,⟨(R u108 Z600 108),(R u101 Z1941 101),Z3328,(R u108 Z600 108)⟩,⟨(R Z933 u81 81),(R u124 (R u108 Z2259 108) 124),Z3776,(R Z933 u81 81)⟩,⟨(R u57 Z1251 57),(R (R Z2591 u116 116) u122 122),Z4056,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u28 Z1347 28),Z2771,Z4131⟩,⟨Z480,Z1732,(R u57 Z3118 57),Z480⟩,⟨Z723,Z2022,Z3524,Z723⟩,⟨(R Z1038 u116 116),Z2342,Z3874,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1449 21),(R u115 Z2838 115),(R u65 Z130 65)⟩,⟨Z521,(R u115 Z1801 115),(R u128 Z3199 128),Z521⟩,⟨Z782,(R u121 Z2106 121),Z3668,Z782⟩,⟨(R u85 Z1109 85),Z2389,Z3928,(R u85 Z1109 85)⟩⟩,⟨⟨Z186,Z1532,(R u57 Z2914 57),Z186⟩,⟨Z555,(R Z1867 u116 116),(R u128 (R u124 Z3295 124) 128),Z555⟩,⟨Z921,(R Z2192 u44 44),Z3739,Z921⟩,⟨Z1189,Z2488,Z4030,Z1189⟩⟩,⟨⟨(R u65 Z434 65),Z1595,(R u121 Z2943 121),(R u65 Z434 65)⟩,⟨Z645,(R u37 Z1969 37),Z3339,Z645⟩,⟨Z968,(R u124 (R u108 Z2266 108) 124),Z3810,Z968⟩,⟨(R u121 Z1274 121),(R u115 Z2639 115),Z4064,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1381,Z2796,Z4144⟩,⟨Z495,Z1755,(R u121 Z3144 121),Z495⟩,⟨Z755,Z2030,Z3579,Z755⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2348,Z3878,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z157,(R u85 Z1487 85),(R u115 Z2851 115),Z157⟩,⟨Z530,Z1818,(R Z3233 u64 64),Z530⟩,⟨Z790,(R Z2138 u44 44),Z3708,Z790⟩,⟨(R u21 Z1131 21),Z2399,Z3939,(R u21 Z1131 21)⟩⟩,⟨⟨Z284,Z1544,(R u57 Z2920 57),Z284⟩,⟨Z560,(R u101 Z1895 101),(R u128 (R u124 Z3307 124) 128),Z560⟩,⟨Z925,(R u108 Z2198 108),Z3760,Z925⟩,⟨Z1215,Z2557,Z4041,Z1215⟩⟩,⟨⟨(R u65 Z449 65),Z1599,(R u57 Z2952 57),(R u65 Z449 65)⟩,⟨(R Z669 u69 69),Z1983,Z3432,(R Z669 u69 69)⟩,⟨(R u115 Z972 115),Z2299,Z3827,(R u115 Z972 115)⟩,⟨Z1288,(R (R (R u115 Z2645 115) u116 116) u123 123),(R (R Z4070 u32 32) u96 96),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1331,Z2753,Z4105⟩,⟨Z469,Z1712,(R u57 Z3012 57),Z469⟩,⟨Z704,(R u101 Z1997 101),Z3467,Z704⟩,⟨(R u28 Z1000 28),Z2329,Z3835,(R u28 Z1000 28)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1392 u92 92) u123 123),(R Z2804 u117 117),(R u1 Z92 1)⟩,⟨Z504,(R Z1763 u97 97),(R Z3180 u64 64),Z504⟩,⟨Z771,Z2064,Z3645,Z771⟩,⟨(R u21 Z1081 21),Z2377,Z3885,(R u21 Z1081 21)⟩⟩,⟨⟨Z175,Z1500,(R Z2881 u64 64),Z175⟩,⟨Z543,(R Z1842 u44 44),(R u128 Z3240 128),Z543⟩,⟨Z814,Z2152,Z3716,Z814⟩,⟨(R u85 Z1166 85),Z2435,Z3959,(R u85 Z1166 85)⟩⟩,⟨⟨Z393,Z1566,(R u57 Z2925 57),Z393⟩,⟨(R Z587 u44 44),(R u101 Z1937 101),Z3322,(R Z587 u44 44)⟩,⟨(R Z930 u81 81),(R u124 (R u108 Z2252 108) 124),Z3769,(R Z930 u81 81)⟩,⟨(R Z1232 u96 96),Z2586,Z4053,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨Z35,(R Z1339 u122 122),Z2767,Z4116⟩,⟨Z475,Z1727,(R u57 Z3111 57),Z475⟩,⟨Z719,Z2016,Z3508,Z719⟩,⟨Z1021,Z2335,Z3866,Z1021⟩⟩,⟨⟨(R u65 Z125 65),(R u28 Z1402 28),(R (R Z2829 u51 51) u53 53),(R u65 Z125 65)⟩,⟨Z516,(R (R Z1788 u33 33) u51 51),(R u128 Z3187 128),Z516⟩,⟨Z776,(R u121 Z2096 121),Z3656,Z776⟩,⟨(R u85 Z1106 85),Z2385,Z3919,(R u85 Z1106 85)⟩⟩,⟨⟨Z181,Z1519,(R u128 Z2894 128),Z181⟩,⟨Z550,Z1848,Z3252,Z550⟩,⟨Z898,Z2170,Z3722,Z898⟩,⟨(R u85 Z1171 85),(R (R Z2460 u44 44) u64 64),(R (R Z4019 u32 32) u96 96),(R u85 Z1171 85)⟩⟩,⟨⟨Z403,Z1573,(R u121 Z2940 121),Z403⟩,⟨(R Z612 u92 92),Z1958,Z3331,(R Z612 u92 92)⟩,⟨(R Z934 u81 81),(R u124 (R u108 Z2261 108) 124),Z3778,(R Z934 u81 81)⟩,⟨(R u121 Z1265 121),(R (R Z2593 u116 116) u122 122),Z4057,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1353,(R Z2776 u53 53),Z4133⟩,⟨Z486,(R Z1735 u33 33),(R u121 Z3132 121),Z486⟩,⟨Z724,Z2025,Z3525,Z724⟩,⟨(R (R Z1039 u92 92) u116 116),Z2343,Z3875,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨Z141,(R u85 Z1475 85),(R u115 Z2839 115),Z141⟩,⟨Z522,(R u115 Z1808 115),(R Z3209 u122 122),Z522⟩,⟨Z784,(R Z2112 u97 97),Z3670,Z784⟩,⟨(R u85 Z1111 85),Z2390,Z3930,(R u85 Z1111 85)⟩⟩,⟨⟨Z187,Z1533,(R u57 Z2915 57),Z187⟩,⟨Z556,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u128 (R u124 Z3296 124) 128),Z556⟩,⟨Z922,(R Z2193 u44 44),Z3756,Z922⟩,⟨Z1195,(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z4032,Z1195⟩⟩,⟨⟨(R u65 Z441 65),Z1596,(R u121 Z2944 121),(R u65 Z441 65)⟩,⟨Z647,(R u37 Z1970 37),Z3341,Z647⟩,⟨(R u115 Z969 115),(R u124 (R u108 Z2268 108) 124),Z3820,(R u115 Z969 115)⟩,⟨(R u121 Z1277 121),(R (R (R u115 Z2641 115) u116 116) u123 123),(R (R Z4067 u32 32) u96 96),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1384,Z2797,Z4146⟩,⟨Z496,Z1757,(R u121 Z3150 121),Z496⟩,⟨Z756,Z2031,Z3598,Z756⟩,⟨(R u85 Z1060 85),Z2365,Z3880,(R u85 Z1060 85)⟩⟩,⟨⟨Z158,(R u85 Z1488 85),(R Z2856 u117 117),Z158⟩,⟨Z531,Z1821,(R Z3234 u64 64),Z531⟩,⟨Z795,(R Z2139 u44 44),Z3710,Z795⟩,⟨(R u21 Z1144 21),Z2401,Z3940,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1545,(R u57 Z2921 57),(R Z298 u69 69)⟩,⟨Z561,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u128 (R Z3314 u96 96) 128),Z561⟩,⟨Z926,(R u108 Z2201 108),Z3761,Z926⟩,⟨Z1220,Z2562,Z4042,Z1220⟩⟩,⟨⟨(R u65 Z450 65),(R Z1601 u96 96),(R u57 Z2953 57),(R u65 Z450 65)⟩,⟨(R Z670 u69 69),(R u101 Z1985 101),Z3433,(R Z670 u69 69)⟩,⟨(R u115 Z980 115),(R u101 Z2316 101),Z3828,(R u115 Z980 115)⟩,⟨Z1294,Z2659,(R (R Z4071 u32 32) u96 96),Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1336 u92 92) u122 122),Z2764,Z4106⟩,⟨Z471,Z1723,(R u57 Z3015 57),Z471⟩,⟨Z714,(R u101 Z1998 101),Z3475,Z714⟩,⟨Z1012,Z2330,Z3840,Z1012⟩⟩,⟨⟨(R u65 Z116 65),(R Z1393 u123 123),Z2806,(R u65 Z116 65)⟩,⟨Z505,Z1765,(R Z3181 u64 64),Z505⟩,⟨Z772,(R u57 Z2067 57),Z3652,Z772⟩,⟨(R u21 Z1085 21),Z2379,Z3886,(R u21 Z1085 21)⟩⟩,⟨⟨Z177,Z1507,(R Z2884 u64 64),Z177⟩,⟨Z544,(R Z1843 u44 44),(R u128 Z3241 128),Z544⟩,⟨Z816,(R u108 Z2156 108),Z3718,Z816⟩,⟨(R u85 Z1167 85),Z2450,(R (R Z3966 u32 32) u96 96),(R u85 Z1167 85)⟩⟩,⟨⟨Z400,Z1569,(R u57 Z2926 57),Z400⟩,⟨(R u108 Z595 108),(R u101 Z1938 101),Z3325,(R u108 Z595 108)⟩,⟨(R Z931 u81 81),(R u124 (R u108 Z2255 108) 124),Z3774,(R Z931 u81 81)⟩,⟨Z1235,(R (R Z2588 u116 116) u122 122),Z4054,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1340 u92 92) u122 122),Z2768,Z4122⟩,⟨Z478,Z1728,(R u57 Z3112 57),Z478⟩,⟨Z720,Z2017,Z3517,Z720⟩,⟨(R Z1036 u92 92),Z2340,Z3868,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u28 Z1408 28),(R (R Z2832 u51 51) u53 53),(R u65 Z128 65)⟩,⟨Z518,(R u115 Z1797 115),(R u128 Z3188 128),Z518⟩,⟨Z777,(R u121 Z2100 121),Z3663,Z777⟩,⟨(R u85 Z1107 85),Z2387,Z3924,(R u85 Z1107 85)⟩⟩,⟨⟨Z183,Z1520,(R u128 Z2900 128),Z183⟩,⟨Z551,(R u108 Z1853 108),(R Z3263 u123 123),Z551⟩,⟨(R Z904 u17 17),Z2188,Z3724,(R Z904 u17 17)⟩,⟨Z1180,(R (R Z2461 u44 44) u64 64),Z4024,Z1180⟩⟩,⟨⟨Z404,Z1591,(R u121 Z2941 121),Z404⟩,⟨Z618,(R u37 Z1959 37),Z3333,Z618⟩,⟨Z936,(R u124 (R u108 Z2263 108) 124),Z3780,Z936⟩,⟨(R u121 Z1268 121),(R u115 Z2632 115),Z4061,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1367,Z2791,Z4137⟩,⟨Z488,Z1752,(R u121 Z3138 121),Z488⟩,⟨Z747,Z2028,Z3570,Z747⟩,⟨(R (R Z1040 u92 92) u116 116),Z2345,Z3876,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨Z151,(R u85 Z1478 85),(R u115 Z2849 115),Z151⟩,⟨Z525,(R u115 Z1811 115),Z3211,Z525⟩,⟨Z786,Z2117,Z3680,Z786⟩,⟨(R u85 Z1112 85),Z2392,Z3932,(R u85 Z1112 85)⟩⟩,⟨⟨Z189,Z1536,(R u57 Z2917 57),Z189⟩,⟨Z557,(R u101 Z1889 101),(R u128 (R u124 Z3301 124) 128),Z557⟩,⟨Z923,(R Z2194 u44 44),Z3758,Z923⟩,⟨Z1201,(R u121 (R u115 Z2516 115) 121),Z4033,Z1201⟩⟩,⟨⟨(R u65 Z443 65),Z1597,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z443 65)⟩,⟨Z648,(R u37 Z1971 37),Z3412,Z648⟩,⟨Z970,(R u124 (R u108 Z2269 108) 124),Z3825,Z970⟩,⟨(R u121 Z1280 121),(R (R (R u115 Z2642 115) u116 116) u123 123),(R (R Z4068 u32 32) u96 96),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1389 u92 92) u123 123),Z2798,Z4147⟩,⟨Z497,Z1758,(R Z3155 u117 117),Z497⟩,⟨Z758,Z2044,Z3613,Z758⟩,⟨(R u85 Z1062 85),Z2374,Z3881,(R u85 Z1062 85)⟩⟩,⟨⟨Z160,(R u85 Z1490 85),Z2859,Z160⟩,⟨Z532,Z1822,(R Z3235 u64 64),Z532⟩,⟨(R Z798 u32 32),(R Z2140 u44 44),Z3712,(R Z798 u32 32)⟩,⟨(R u85 Z1156 85),Z2424,Z3943,(R u85 Z1156 85)⟩⟩,⟨⟨Z334,Z1546,(R u57 Z2922 57),Z334⟩,⟨Z562,(R u37 Z1911 37),Z3317,Z562⟩,⟨Z927,(R u108 Z2205 108),Z3762,Z927⟩,⟨Z1221,Z2563,Z4048,Z1221⟩⟩,⟨⟨Z455,(R Z1602 u96 96),(R u57 Z2954 57),Z455⟩,⟨Z671,(R u101 Z1987 101),Z3436,Z671⟩,⟨(R u115 Z982 115),(R u101 Z2317 101),Z3829,(R u115 Z982 115)⟩,⟨(R u28 Z1300 28),Z2660,(R (R Z4075 u32 32) u96 96),(R u28 Z1300 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1337 u92 92) u122 122),Z2765,Z4110⟩,⟨Z472,Z1724,Z3105,Z472⟩,⟨Z717,(R u101 Z2000 101),Z3491,Z717⟩,⟨Z1016,Z2332,Z3854,Z1016⟩⟩,⟨⟨(R u65 Z117 65),(R u28 Z1396 28),Z2814,(R u65 Z117 65)⟩,⟨Z507,Z1770,(R Z3182 u64 64),Z507⟩,⟨Z773,(R u57 Z2076 57),Z3653,Z773⟩,⟨(R u85 Z1103 85),Z2382,Z3896,(R u85 Z1103 85)⟩⟩,⟨⟨Z178,Z1510,(R Z2885 u64 64),Z178⟩,⟨Z546,(R Z1844 u44 44),(R u128 Z3245 128),Z546⟩,⟨(R Z826 u96 96),(R u108 Z2158 108),Z3719,(R Z826 u96 96)⟩,⟨(R u85 Z1168 85),(R (R Z2456 u44 44) u64 64),Z3969,(R u85 Z1168 85)⟩⟩,⟨⟨Z401,Z1571,(R u57 Z2929 57),Z401⟩,⟨(R u108 Z598 108),(R u101 Z1939 101),Z3327,(R u108 Z598 108)⟩,⟨(R Z932 u81 81),(R u124 (R u108 Z2257 108) 124),Z3775,(R Z932 u81 81)⟩,⟨(R u57 Z1239 57),(R (R Z2589 u116 116) u122 122),Z4055,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1341,Z2770,Z4129⟩,⟨Z479,Z1729,(R u57 Z3117 57),Z479⟩,⟨Z722,Z2019,Z3521,Z722⟩,⟨(R (R Z1037 u92 92) u116 116),Z2341,Z3873,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z129 65),Z1447,(R u115 Z2837 115),(R u65 Z129 65)⟩,⟨Z519,(R u115 Z1799 115),Z3193,Z519⟩,⟨Z781,(R u121 Z2102 121),Z3665,Z781⟩,⟨(R u85 Z1108 85),Z2388,(R (R Z3925 u32 32) u96 96),(R u85 Z1108 85)⟩⟩,⟨⟨Z184,(R Z1521 u32 32),(R Z2908 u116 116),Z184⟩,⟨Z554,(R u108 Z1859 108),(R u128 (R u124 Z3291 124) 128),Z554⟩,⟨Z920,(R Z2191 u44 44),Z3737,Z920⟩,⟨Z1182,(R u128 (R u108 Z2480 108) 128),Z4026,Z1182⟩⟩,⟨⟨Z405,Z1592,(R u121 Z2942 121),Z405⟩,⟨(R Z639 u5 5),(R u37 Z1961 37),Z3335,(R Z639 u5 5)⟩,⟨Z967,(R u124 (R u108 Z2265 108) 124),Z3782,Z967⟩,⟨(R u121 Z1271 121),(R u115 Z2636 115),Z4063,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1379,Z2792,Z4140⟩,⟨Z491,Z1754,(R u121 Z3143 121),Z491⟩,⟨Z751,Z2029,Z3578,Z751⟩,⟨(R (R Z1041 u92 92) u116 116),Z2346,Z3877,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z154,(R u85 Z1482 85),(R u115 Z2850 115),Z154⟩,⟨Z528,(R Z1813 u97 97),(R Z3232 u64 64),Z528⟩,⟨Z788,Z2135,Z3707,Z788⟩,⟨Z1129,Z2394,Z3936,Z1129⟩⟩,⟨⟨Z191,Z1543,(R u57 Z2919 57),Z191⟩,⟨Z558,(R u101 Z1891 101),(R u128 (R u124 Z3302 124) 128),Z558⟩,⟨Z924,(R Z2195 u44 44),Z3759,Z924⟩,⟨Z1214,Z2541,(R (R Z4035 u32 32) u96 96),Z1214⟩⟩,⟨⟨(R u65 Z447 65),Z1598,(R u57 Z2951 57),(R u65 Z447 65)⟩,⟨Z650,(R u37 Z1974 37),Z3415,Z650⟩,⟨(R u115 Z971 115),(R u108 Z2271 108),Z3826,(R u115 Z971 115)⟩,⟨(R Z1282 u81 81),(R (R (R u115 Z2644 115) u116 116) u123 123),(R (R Z4069 u32 32) u96 96),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1390 u92 92) u123 123),(R Z2802 u117 117),Z4164⟩,⟨Z499,(R Z1760 u97 97),Z3158,Z499⟩,⟨Z761,Z2055,Z3620,Z761⟩,⟨(R u85 Z1066 85),Z2375,Z3882,(R u85 Z1066 85)⟩⟩,⟨⟨Z161,(R u85 Z1493 85),Z2862,Z161⟩,⟨Z539,(R Z1839 u44 44),(R Z3236 u64 64),Z539⟩,⟨Z804,(R Z2141 u44 44),Z3713,Z804⟩,⟨(R u85 Z1157 85),Z2427,(R (R Z3946 u32 32) u96 96),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1550 u96 96),(R u57 Z2923 57),(R Z352 u69 69)⟩,⟨Z565,(R u101 Z1932 101),Z3318,Z565⟩,⟨Z928,Z2214,Z3763,Z928⟩,⟨Z1227,Z2565,Z4049,Z1227⟩⟩,⟨⟨Z459,(R Z1603 u96 96),(R u57 Z2956 57),Z459⟩,⟨Z677,(R u101 Z1995 101),Z3439,Z677⟩,⟨(R Z983 u81 81),(R u101 Z2320 101),Z3830,(R Z983 u81 81)⟩,⟨Z1313,Z2663,(R (R Z4077 u32 32) u96 96),Z1313⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
