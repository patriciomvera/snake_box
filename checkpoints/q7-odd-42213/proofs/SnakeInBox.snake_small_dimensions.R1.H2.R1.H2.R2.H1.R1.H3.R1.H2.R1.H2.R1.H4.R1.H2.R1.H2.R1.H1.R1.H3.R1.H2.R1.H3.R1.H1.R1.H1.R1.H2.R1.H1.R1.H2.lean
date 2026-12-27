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
private def s1524031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (lf 123705863954589) (lf 55531042021381) (lf 62129722662989)) (node (node (lf 84122371432581) (lf 109961363914776) (lf 84122371432581) (lf 84122371432581)) (lf 96768365985928) (lf 15906480325) (lf 811091)) (node (node (lf 29139004465157) (lf 1925155) (lf 29139004465157) (lf 29139004465157)) (lf 132503030800529) (lf 990909030104334484) (lf 2072817)) (node (node (lf 720660063086346376) (lf 16913031292) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570860085) (lf 69825498701855) (lf 3424565))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (lf 1466531) (lf 12027664488512300269574) (lf 8855504637150434525356)) (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 14966972615) (lf 8523800663)) (node (node (lf 117110136348821) (lf 123156577386536) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 1761433) (lf 3514795)) (node (node (lf 1286173) (lf 131955623329876) (lf 1286173) (lf 1286173)) (lf 1135011022429847708) (lf 12986944728738600452128) (lf 3342663))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 12101532530700077023300) (lf 1974385)) (node (node (lf 97317584773263) (lf 10603749406) (lf 97317584773263) (lf 97317584773263)) (lf 1433647) (lf 62128917192721) (lf 2072701)) (node (node (lf 84023517438318590189256710) (lf 15772057652) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015642841239) (lf 9224371956933029675162) (lf 3408153)) (node (node (lf 8117414157133615939724) (lf 15301697636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200551866527) (lf 107598678076771388835266596) (lf 3375445))) (node (node (node (lf 1122313) (lf 116557896908816) (lf 1122313) (lf 1122313)) (lf 12282355879) (lf 1794255) (lf 132507192107185)) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 14698602707) (lf 14093884496544902529118)) (node (node (lf 118209782145159) (lf 13422362691) (lf 118209782145159) (lf 118209782145159)) (lf 1531963) (lf 105181121531399715726917660) (lf 3227943)) (node (lf 8191210140077751713934) (lf 565315) (lf 15973531814) (lf 3277149)))) (node (node (node (node (lf 548883) (lf 3211631) (lf 548883) (lf 548883)) (lf 123705863938201) (lf 125907571875973) (lf 68726792429645)) (node (node (lf 92919001391241) (lf 125354526933016) (lf 92919001391241) (lf 92919001391241)) (lf 483375) (lf 15906480269) (lf 2056403)) (node (node (lf 83417800140907063963435012) (lf 16107462768) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1466419) (lf 12617996332616565440534) (lf 3162371)) (node (node (lf 10404224882845128286226) (lf 117661166649416) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8389107757) (lf 122610245099679) (lf 3522871))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (lf 55528894308389) (lf 14430101703) (lf 69826572574799)) (node (node (lf 918828892453707908) (lf 117658213859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315365933) (lf 16040714383) (lf 8523849851)) (node (node (lf 7822230220957885309060) (lf 131952670539816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996995749) (lf 1843401) (lf 3178765)) (node (node (lf 33537319477269) (lf 125358687682646) (lf 33537319477269) (lf 33537319477269)) (lf 4228309023) (lf 1843421) (lf 3457353))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (lf 8412526040113757855906) (lf 12101532530700077006856) (lf 62129856913457)) (node (node (lf 7674566190327676371080) (lf 117658348077086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449600047) (lf 132505178579089) (lf 14020088513050138345532)) (node (node (lf 87421443301511) (lf 12214362166) (lf 87421443301511) (lf 87421443301511)) (lf 104465887019158) (lf 53332555816989) (lf 3244315)) (node (node (lf 86441664369572614550798350) (lf 139653278580836) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 140200551768223) (lf 129757741859012) (lf 3490133))) (node (node (node (lf 40133315338245) (lf 131951059927056) (lf 40133315338245) (lf 40133315338245)) (lf 1384489) (lf 1679437) (lf 16175177905)) (node (node (lf 12013756563) (lf 1597603) (lf 12013756563) (lf 12013756563)) (lf 62125695672361) (lf 1744981) (lf 14093884494345342271550)) (node (node (lf 7896026205551489900678) (lf 14362001475) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685107355) (lf 139103053717661) (lf 3424553)) (node (lf 2214846489) (lf 1614019) (lf 57731139051561) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (lf 1008894837687255184) (lf 7822338331541218279556) (lf 110016824868412175078228012)) (node (node (lf 7379454317793297612932) (lf 138548666662936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1433773) (lf 7449747535) (lf 1728691)) (node (node (lf 99516339626131) (lf 17046986878) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 14430134471) (lf 3227907)) (node (node (lf 102815008792731) (lf 131954818023496) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665309) (lf 9371954918371161129118) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (lf 88253503491431971867082756) (lf 1646665) (lf 17114734831)) (node (node (lf 96217938911367) (lf 131951865233436) (lf 96217938911367) (lf 96217938911367)) (lf 15906250925) (lf 62128917192783) (lf 8523833403)) (node (node (lf 47830433718279) (lf 12080144436) (lf 47830433718279) (lf 47830433718279)) (lf 99517749035156) (lf 8255152219) (lf 3457297)) (node (node (lf 88521223397525) (lf 138552827412566) (lf 88521223397525) (lf 88521223397525)) (lf 8523341855) (lf 1876195) (lf 3195211))) (node (node (node (lf 13355786375) (lf 9663963152) (lf 13355786375) (lf 13355786375)) (lf 1368103) (lf 13490495625) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 131951999451166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702671) (lf 5839167571) (lf 16980598973)) (node (node (lf 118207768879239) (lf 117659958689846) (lf 118207768879239) (lf 118207768879239)) (lf 450613) (lf 68725987057749) (lf 3391773)) (node (node (lf 105014032031895) (lf 17047576702) (lf 105014032031895) (lf 105014032031895)) (lf 4228358177) (lf 129757741613220) (lf 3424599))) (node (node (node (lf 40134926016521) (lf 86871619387416) (lf 40134926016521) (lf 40134926016521)) (lf 89464347790445215167578120) (lf 7315497029) (lf 958547)) (node (node (lf 15944596496403) (lf 14228414548) (lf 15944596496403) (lf 15944596496403)) (lf 7583703057) (lf 12544200348022960848916) (lf 17114718399)) (node (node (lf 1677893641) (lf 15301640259) (lf 1677893641) (lf 1677893641)) (lf 16845889723) (lf 1826911) (lf 3244331)) (node (lf 53328528777241) (lf 1613893) (lf 876643) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (lf 417827) (lf 1630279) (lf 139104127590605)) (node (node (lf 9887797121271134789636) (lf 10940022812) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1532079) (lf 7449731087) (lf 8389566517)) (node (node (lf 117108525703317) (lf 13087604776) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 999917328870719638) (lf 3350935)) (node (node (lf 120407194820755) (lf 123159530176596) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971885) (lf 53332689952801) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 57729796874311) (lf 17114718383)) (node (node (lf 44531361898505) (lf 10940039198) (lf 44531361898505) (lf 44531361898505)) (lf 12684992653) (lf 62128917192781) (lf 17114816731)) (node (node (lf 47830836371463) (lf 117659824472116) (lf 47830836371463) (lf 47830836371463)) (lf 4228309015) (lf 14967087323) (lf 3211543)) (node (node (lf 121508719730829) (lf 15772418144) (lf 121508719730829) (lf 121508719730829)) (lf 69823216672799) (lf 59930430971973) (lf 3342667))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (lf 11745435815) (lf 1679555) (lf 13577312605488510795824)) (node (node (lf 1812127763) (lf 11275624488) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 5839151123) (lf 16980353213)) (node (node (lf 118209782145171) (lf 15772074038) (lf 118209782145171) (lf 118209782145171)) (lf 3691323417) (lf 68725987057693) (lf 3440927)) (node (lf 8191075032088930599054) (lf 499745) (lf 16040648871) (lf 3359067))) (node (node (node (lf 92918464454791) (lf 98966247473176) (lf 92918464454791) (lf 92918464454791)) (lf 792726454291169416) (lf 14832771277) (lf 974899)) (node (node (lf 46732801122323) (lf 15033720928) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849681) (lf 14295916741) (lf 1148555359906676926)) (node (node (lf 10805780631) (lf 1597547) (lf 10805780631) (lf 10805780631)) (lf 1548349) (lf 69825498701911) (lf 3211569)) (node (lf 6509830169) (lf 55531042054213) (lf 1925347) (lf 3391845))))) (node (node (node (node (node (lf 286727) (lf 3195245) (lf 286727) (lf 286727)) (lf 88521357598865) (lf 97926681079912863791333380) (lf 62129722662957)) (node (node (lf 92918464454789) (lf 116558433779736) (lf 92918464454789) (lf 92918464454789)) (lf 385069) (lf 13758931085) (lf 679987)) (node (node (lf 46731190509573) (lf 1335403) (lf 46731190509573) (lf 46731190509573)) (lf 1080961229026328744) (lf 1761367) (lf 2072801)) (node (node (lf 1269787) (lf 17046683715) (lf 1269787) (lf 1269787)) (lf 4094074925) (lf 69825364451415) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3424627) (lf 1409359877) (lf 1409359877)) (lf 1859747) (lf 13893181639) (lf 9298240007368015970476)) (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (lf 7315267629) (lf 16040714439) (lf 8523800631)) (node (node (lf 117110136283269) (lf 125355600674856) (lf 117110136283269) (lf 117110136283269)) (lf 4094074901) (lf 1843413) (lf 3547567)) (node (node (lf 33537051025429) (lf 138552693194836) (lf 33537051025429) (lf 33537051025429)) (lf 1564735) (lf 1585320401457250336) (lf 3375433))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 125905692565637) (lf 12101424440460528091144) (lf 62129856946257)) (node (node (lf 114910844559503) (lf 13087522846) (lf 114910844559503) (lf 114910844559503)) (lf 4228259887) (lf 101553901283135817486237712) (lf 14020088513050675347548)) (node (node (lf 87421443301523) (lf 131953475846196) (lf 87421443301523) (lf 87421443301523)) (lf 100617327796375) (lf 1810525) (lf 3522841)) (node (node (lf 8117414157133615890572) (lf 15772450916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015642808479) (lf 107598678076773038304034852) (lf 3391829))) (node (node (node (lf 40133315338247) (lf 117657408552976) (lf 40133315338247) (lf 40133315338247)) (lf 11745419399) (lf 1925327) (lf 16175194321)) (node (node (lf 10403111059) (lf 548899) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 14430134419) (lf 14093884496544902529086)) (node (node (lf 7895918115861830975622) (lf 13423370312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228358203) (lf 105181121517887267174711324) (lf 3326247)) (node (lf 1318945) (lf 581699) (lf 130857051930790) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244399) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938193) (lf 125908377247941) (lf 68726792429613)) (node (node (lf 110512261177481) (lf 10201423896) (lf 110512261177481) (lf 110512261177481)) (lf 876591) (lf 8707854109071898083468) (lf 2056371)) (node (node (lf 83418980840616371454885892) (lf 16912449571) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3691421747) (lf 12618104422856248672278) (lf 3187075)) (node (node (lf 10404369013426366930962) (lf 123158724870216) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8389107741) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 13893165191) (lf 69826572574767)) (node (node (lf 9961593105863934074886) (lf 123155772080156) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686309) (lf 1712209) (lf 8389615707)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 1843353) (lf 3244303)) (node (node (lf 51131384602653) (lf 14362173526) (lf 51131384602653) (lf 51131384602653)) (lf 8523341879) (lf 1843361) (lf 3490121))) (node (node (node (lf 4764917767) (lf 83572547584016) (lf 4764917767) (lf 4764917767)) (lf 8412490009117514285188) (lf 13490512069) (lf 62129856716849)) (node (node (lf 7674638247921714299016) (lf 123155906297886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449468943) (lf 8855446076609906966728) (lf 114852565098911132447113276)) (node (node (lf 100615985504407) (lf 13087719478) (lf 100615985504407) (lf 100615985504407)) (lf 100617260679318) (lf 68725718605909) (lf 3277083)) (node (node (lf 86441664369572614550765582) (lf 16107044971) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1144019321196298414) (lf 129757741858980) (lf 3539285))) (node (node (node (lf 40133852209157) (lf 138548129792016) (lf 40133852209157) (lf 40133852209157)) (lf 3288670245) (lf 6241787981) (lf 1085498367919390896)) (node (node (lf 14161240211) (lf 13422362659) (lf 14161240211) (lf 14161240211)) (lf 3288702993) (lf 51132995625029) (lf 17114816751)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 16845873339) (lf 139103053652125) (lf 3506473)) (node (lf 53328528793625) (lf 1630403) (lf 62129453998121) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 8412634141899923931268) (lf 139104396091621)) (node (node (lf 1155085) (lf 139648178307096) (lf 1155085) (lf 1155085)) (lf 1417379) (lf 5436465167) (lf 137454121795762)) (node (node (lf 117110136283283) (lf 98967321215016) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 14967038151) (lf 3252619)) (node (node (lf 120407194837147) (lf 138551887888456) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021045) (lf 9371954918370892693662) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (lf 99517413531813) (lf 44535120453701) (lf 16175194319)) (node (node (lf 927837190414786694) (lf 138548935098396) (lf 927837190414786694) (lf 927837190414786694)) (lf 12684992677) (lf 53331750412305) (lf 17114833147)) (node (node (lf 47832447000599) (lf 13087703092) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 6241869851) (lf 3178773)) (node (node (lf 88521223397517) (lf 139652339056726) (lf 88521223397517) (lf 88521223397517)) (lf 69823216705591) (lf 1876069) (lf 3244363))) (node (node (node (lf 10134610055) (lf 10939924496) (lf 10134610055) (lf 10134610055)) (lf 10846892702916925472774) (lf 936859236700815496) (lf 62129454063665)) (node (node (lf 1204243) (lf 138549069316126) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 6107603027) (lf 139105067180221)) (node (node (lf 118209782161559) (lf 123157516910646) (lf 118209782161559) (lf 118209782161559)) (lf 3691421721) (lf 53332555767837) (lf 3440925)) (node (node (lf 122606218076303) (lf 138554572243056) (lf 122606218076303) (lf 122606218076303)) (lf 516129) (lf 16040878279) (lf 3473751))) (node (node (node (lf 40134926082057) (lf 10200834072) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824421) (lf 7315628109) (lf 1007735)) (node (node (lf 46730922074131) (lf 14362001443) (lf 46730922074131) (lf 46730922074131)) (lf 91882494582086001678942224) (lf 12544308438262509879316) (lf 17114587327)) (node (node (lf 10330320810210796666888) (lf 15302418532) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824091) (lf 53332690034775) (lf 3260715)) (node (lf 2214830097) (lf 46734412161093) (lf 1007723) (lf 3228003)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (lf 811043) (lf 47834058006599) (lf 139104127590573)) (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 1532067) (lf 100949364644900102929432590) (lf 7852564565)) (node (node (lf 99516071190661) (lf 109962437656616) (lf 99516071190661) (lf 99516071190661)) (lf 6863008549520194945170) (lf 1761493) (lf 3416479)) (node (node (lf 981886983952629915) (lf 125358553464916) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905971869) (lf 1585320401457348688) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 44535120453641) (lf 16040714415)) (node (node (lf 44533509398543) (lf 92369580261406) (lf 44533509398543) (lf 44533509398543)) (lf 15906349229) (lf 62128917192777) (lf 17114816699)) (node (node (lf 47832447049751) (lf 123157382692916) (lf 47832447049751) (lf 47832447049751)) (lf 34638307680279) (lf 14967070931) (lf 3227927)) (node (node (lf 6936696433977169445004) (lf 131956428636256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216607263) (lf 107598678076773038304280644) (lf 3359055))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (lf 100616656707719) (lf 1794253) (lf 13577312605488242360368)) (node (node (lf 5570224147) (lf 12080021539) (lf 5570224147) (lf 5570224147)) (lf 12819226767) (lf 14430150867) (lf 1139548160517701820)) (node (node (lf 100615985488007) (lf 131953610063926) (lf 100615985488007) (lf 100615985488007)) (lf 434217) (lf 68725718556749) (lf 3522847)) (node (lf 8191210140627843104918) (lf 401441) (lf 15973761222) (lf 3440987))) (node (node (node (lf 110510650499207) (lf 100065759117336) (lf 110510650499207) (lf 110510650499207)) (lf 96768366002340) (lf 15906513101) (lf 1007715)) (node (node (lf 46731190542357) (lf 15301640227) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 117112149942421) (lf 2089213)) (node (node (lf 10268893321) (lf 16107044931) (lf 10268893321) (lf 10268893321)) (lf 4094124085) (lf 53332690001951) (lf 3326257)) (node (lf 6509830161) (lf 46734143692805) (lf 2056427) (lf 3424613))))) (node (node (node (node (node (lf 548871) (lf 3309933) (lf 548871) (lf 548871)) (lf 123705863954585) (lf 125907840344261) (lf 68727060930637)) (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 483373) (lf 15906611405) (lf 111830139851395718072385586)) (node (node (lf 46732801187861) (lf 1925283) (lf 46732801187861) (lf 46732801187861)) (lf 1080961229026328720) (lf 52232641470487) (lf 1974497)) (node (node (lf 32437673631771) (lf 17047249022) (lf 32437673631771) (lf 32437673631771)) (lf 8389107765) (lf 69825364418639) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3506547) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 14430052551) (lf 9298226494919463764140)) (node (node (lf 112711552835717) (lf 109961632350236) (lf 112711552835717) (lf 112711552835717)) (lf 4094009381) (lf 13893165199) (lf 7986667575)) (node (node (lf 7822122132367603810436) (lf 11275165736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557072917) (lf 1745097) (lf 3383707)) (node (node (lf 51129237069845) (lf 139652204838996) (lf 51129237069845) (lf 51129237069845)) (lf 8523341883) (lf 1585320401323032608) (lf 3408201))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (lf 125906229436549) (lf 12101532526851584983048) (lf 62129856946225)) (node (node (lf 97316510998665) (lf 109961766567966) (lf 97316510998665) (lf 97316510998665)) (lf 3288719375) (lf 114912858284177) (lf 14020088513050675347516)) (node (node (lf 100615582834835) (lf 138550545711156) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 53332555817045) (lf 3162395)) (node (node (lf 1302559) (lf 131956697071716) (lf 1302559) (lf 1302559)) (lf 140200551833775) (lf 125909316706469) (lf 3424597))) (node (node (node (lf 40133852209159) (lf 123154966773776) (lf 40133852209159) (lf 40133852209159)) (lf 12282290311) (lf 1794243) (lf 16175194289)) (node (node (lf 12013723795) (lf 1597475) (lf 12013723795) (lf 12013723795)) (lf 3288719377) (lf 14698569875) (lf 14093884496544902398014)) (node (node (lf 7896026205551489900690) (lf 14227767363) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 8254873627) (lf 139103053766813) (lf 3375401)) (node (lf 2214846493) (lf 680003) (lf 62129454227529) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 1008894837821505688) (lf 125907840311429) (lf 110016382146554406048989228)) (node (node (lf 110512261243017) (lf 15771828248) (lf 110512261243017) (lf 110512261243017)) (lf 483363) (lf 1695823) (lf 1859795)) (node (node (lf 86321931657363) (lf 16912769148) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 12618104419007622332438) (lf 3195139)) (node (node (lf 10404369013426501148690) (lf 125357748158536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723570810925) (lf 140202699514015) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (lf 55528357404677) (lf 14430036103) (lf 13503521126143666798638)) (node (node (lf 87420906365063) (lf 125354795368476) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 53331750412361) (lf 8389615675)) (node (node (lf 47830433718291) (lf 139649252048936) (lf 47830433718291) (lf 47830433718291)) (lf 103366241173668) (lf 1646745) (lf 3326223)) (node (node (lf 85837127663781805736280084) (lf 15772336214) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228243487) (lf 1859683) (lf 3539273))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (lf 8412526037914533249156) (lf 110514274869385) (lf 62129722695761)) (node (node (lf 7674638256168252850316) (lf 125354929586206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702695) (lf 8855446076609906933904) (lf 14020088509751603462204)) (node (node (lf 118208171548823) (lf 109963377180726) (lf 118208171548823) (lf 118208171548823)) (lf 104465886920854) (lf 51133398294557) (lf 3293467)) (node (node (lf 105014166282391) (lf 16912449643) (lf 105014166282391) (lf 105014166282391)) (lf 1144019321196232862) (lf 125909249589412) (lf 3359063))) (node (node (node (lf 40134925950981) (lf 139647641436176) (lf 40134925950981) (lf 40134925950981)) (lf 2751766537) (lf 7315529805) (lf 974965)) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7583703085) (lf 51132995510293) (lf 17114816703)) (node (node (lf 1677910037) (lf 15033172035) (lf 1677910037) (lf 1677910037)) (lf 12819325107) (lf 9298167940976811344076) (lf 3162411)) (node (lf 53328528793617) (lf 1728707) (lf 893035) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (lf 303139) (lf 8412670170696942895236) (lf 132507057823949)) (node (node (lf 15944059559941) (lf 86871887822876) (lf 15944059559941) (lf 15944059559941)) (lf 1532077) (lf 7449731143) (lf 8389566565)) (node (node (lf 86321931657349) (lf 100066832859176) (lf 86321931657349) (lf 86321931657349)) (lf 12550856883) (lf 14430036119) (lf 3293443)) (node (node (lf 102814874558611) (lf 139651399532616) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021021) (lf 1843297) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 57729259987013) (lf 16175194287)) (node (node (lf 927837191354310790) (lf 139648446742556) (lf 927837191354310790) (lf 927837191354310790)) (lf 11611185293) (lf 53331750395977) (lf 16980599003)) (node (node (lf 47830836371475) (lf 109963242962996) (lf 47830836371475) (lf 47830836371475)) (lf 103366241058964) (lf 8255135771) (lf 3227925)) (node (node (lf 103914654638235) (lf 125359358771296) (lf 103914654638235) (lf 103914654638235)) (lf 69823216705567) (lf 59930162520133) (lf 3260747))) (node (node (node (lf 11208351879) (lf 92368640737296) (lf 11208351879) (lf 11208351879)) (lf 100617059377319) (lf 12175328519692063703106) (lf 13577312605488510992464)) (node (node (lf 1543675923) (lf 139648580960286) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 5704933395) (lf 16980484317)) (node (node (lf 100615985488019) (lf 125356540198966) (lf 100615985488019) (lf 100615985488019)) (lf 450601) (lf 68725987057741) (lf 3522845)) (node (node (lf 105014031999119) (lf 139654083887216) (lf 105014031999119) (lf 105014031999119)) (lf 4228259873) (lf 16040878247) (lf 3490135))) (node (node (node (lf 79790579942186610048679940) (lf 10939990040) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 92919941079177) (lf 7315496973) (lf 974947)) (node (node (lf 29139004465171) (lf 14362632278) (lf 29139004465171) (lf 29139004465171)) (lf 97318524493969) (lf 12544308434414017740820) (lf 140204578824415)) (node (node (lf 84122774184073) (lf 876611) (lf 84122774184073) (lf 84122774184073)) (lf 16845856923) (lf 69825498701915) (lf 3309867)) (node (lf 6509830173) (lf 55530505183301) (lf 1941739) (lf 3342691)))) (node (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (lf 1351843) (lf 47833655336967) (lf 130307497500845)) (node (node (lf 95117487743109) (lf 98966515908636) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064430754) (lf 14027448519) (lf 7852564533)) (node (node (lf 117110136316053) (lf 116559507521576) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 1843415) (lf 3449251)) (node (node (lf 981886983818403986) (lf 14227955796) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905906333) (lf 12986944728738600452128) (lf 3211591))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 57729796874309) (lf 140203773255855)) (node (node (lf 26939175837705) (lf 98966650126366) (lf 26939175837705) (lf 26939175837705)) (lf 15906218125) (lf 53331750363153) (lf 16846119099)) (node (node (lf 47832446984199) (lf 125356405981236) (lf 47832446984199) (lf 47832446984199)) (lf 93696104730988573316399126) (lf 14967070875) (lf 3326231)) (node (node (lf 8117288054694580748428) (lf 138553498501216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015911309471) (lf 107598678076773038304280612) (lf 3178833))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (lf 12282306727) (lf 1925325) (lf 13577312604388730732592)) (node (node (lf 10134659219) (lf 12080930868) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 14698586323) (lf 2089087)) (node (node (lf 118208171532423) (lf 138550679928886) (lf 118208171532423) (lf 118208171532423)) (lf 434201) (lf 51132995575837) (lf 3227941)) (node (lf 8191210140627843104910) (lf 1441185969645944864) (lf 15973761190) (lf 3490139))) (node (node (node (lf 92919001325703) (lf 10201096216) (lf 92919001325703) (lf 92919001325703)) (lf 92919873962120) (lf 14027432077) (lf 1007699)) (node (node (lf 46730922074117) (lf 15302156388) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833321) (lf 14832803989) (lf 2089201)) (node (node (lf 10805780629) (lf 16107724912) (lf 10805780629) (lf 10805780629)) (lf 4094124061) (lf 69825498701903) (lf 3375413)) (node (lf 88521357631641) (lf 55530236715013) (lf 1941613) (lf 3457381))))) (node (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (lf 88521223381137) (lf 125908377215173) (lf 68727060930605)) (node (node (lf 110512261111941) (lf 123155503644696) (lf 110512261111941) (lf 110512261111941)) (lf 385059) (lf 14832738445) (lf 2056419)) (node (node (lf 46732801122309) (lf 16107044899) (lf 46732801122309) (lf 46732801122309)) (lf 1080961229026295952) (lf 12618104422856248672326) (lf 139654890127584)) (node (node (lf 50029859676187) (lf 116561655005256) (lf 50029859676187) (lf 50029859676187)) (lf 4094009373) (lf 69825364418591) (lf 3506487))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 55528357437477) (lf 13490512007) (lf 1957999)) (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 3020201997) (lf 16040845519) (lf 2056315)) (node (node (lf 7822230218758660702340) (lf 15771959336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 93091568025196665124454420) (lf 1745049) (lf 3178761)) (node (node (lf 51131384569883) (lf 123159664394326) (lf 51131384569883) (lf 51131384569883)) (lf 4228309039) (lf 1843423) (lf 3424585))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (lf 6641602578041397330052) (lf 12101532530700077023240) (lf 62129856913489)) (node (node (lf 6493974569610265067656) (lf 116558836432926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449485359) (lf 114912724066449) (lf 14020088513050675216444)) (node (node (lf 118207768879251) (lf 139650057355316) (lf 118207768879251) (lf 118207768879251)) (lf 104465887019174) (lf 68725987057755) (lf 3195163)) (node (node (lf 86441664369572614550798358) (lf 138553766936676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551833759) (lf 130307497435301) (lf 3473749))) (node (node (node (lf 40134925950983) (lf 125353990062096) (lf 40134925950983) (lf 40134925950983)) (lf 6715398561535624495238) (lf 1053962173398220994) (lf 16175177937)) (node (node (lf 14161207443) (lf 1335363) (lf 14161207443) (lf 14161207443)) (lf 7583703087) (lf 8043744303020015894674) (lf 14093884496544365527102)) (node (node (lf 7896026202252887867526) (lf 14228676692) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819341499) (lf 121510330736797) (lf 3408169)) (node (lf 53328528793629) (lf 811075) (lf 62129454227497) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 1008894837821472912) (lf 125908377182341) (lf 110016824881924623630434348)) (node (node (lf 7379382255801213173892) (lf 131951596797976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994736881380318609442) (lf 5436465223) (lf 1859763)) (node (node (lf 99516071190675) (lf 17046683683) (lf 99516071190675) (lf 99516071190675)) (lf 12282405043) (lf 12618104422856248573974) (lf 3219847)) (node (node (lf 87421711769747) (lf 13422649416) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810909) (lf 9371954918371161194702) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 7896134315035445444742) (lf 13503584176538449985582)) (node (node (lf 96217938927759) (lf 10469859356) (lf 96217938927759) (lf 96217938927759)) (lf 11879686285) (lf 62127843434569) (lf 8523833435)) (node (node (lf 47830836387863) (lf 100067638165556) (lf 47830836387863) (lf 47830836387863)) (lf 103366241173652) (lf 1008923978503880856) (lf 3440913)) (node (node (lf 85837127663781805736230924) (lf 131955757547606) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8523341871) (lf 13060772240729089523746) (lf 3162443))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (lf 8412526040113556504708) (lf 13490512009) (lf 62129722695729)) (node (node (lf 7674638256168252850312) (lf 15771877406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819243183) (lf 1728595) (lf 16980599005)) (node (node (lf 100615582834823) (lf 116560447045686) (lf 100615582834823) (lf 100615582834823)) (lf 855784546461073558) (lf 53332555767885) (lf 3326235)) (node (node (lf 87421577519247) (lf 17046683755) (lf 87421577519247) (lf 87421577519247)) (lf 516157) (lf 1062975421309026468) (lf 3408215))) (node (node (node (lf 40133852274697) (lf 85772107743256) (lf 40133852274697) (lf 40133852274697)) (lf 7046766601) (lf 6241755205) (lf 1007733)) (node (node (lf 1220629) (lf 14227767331) (lf 1220629) (lf 1220629)) (lf 7583703081) (lf 12544308438262509879364) (lf 17114718431)) (node (node (lf 2214797333) (lf 15033983072) (lf 2214797333) (lf 2214797333)) (lf 12819325083) (lf 9298167940976811278492) (lf 3195179)) (node (lf 6509830175) (lf 1859779) (lf 909419) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (lf 319523) (lf 8412670172895966150788) (lf 132507057823917)) (node (node (lf 42333143965709) (lf 10469269532) (lf 42333143965709) (lf 42333143965709)) (lf 1433763) (lf 5302181903) (lf 8389566549)) (node (node (lf 99516339658901) (lf 11274838056) (lf 99516339658901) (lf 99516339658901)) (lf 12282388627) (lf 122609976533143) (lf 3326211)) (node (node (lf 120407060603027) (lf 117661971955796) (lf 120407060603027) (lf 120407060603027)) (lf 103915996946589) (lf 53332690051105) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 40136939708425) (lf 17114718415)) (node (node (lf 26939175854089) (lf 10603487262) (lf 26939175854089) (lf 26939175854089)) (lf 15906218149) (lf 62127843418185) (lf 16980598971)) (node (node (lf 47832446984211) (lf 116560312827956) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 104576584825608357357961242) (lf 3277077)) (node (node (lf 86322065875085) (lf 15033262176) (lf 86322065875085) (lf 86322065875085)) (lf 69823216672815) (lf 55531981545509) (lf 3293515))) (node (node (node (lf 13355835527) (lf 98965710602256) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 1695949) (lf 13577312605488510992432)) (node (node (lf 1812111379) (lf 11274616867) (lf 1812111379) (lf 1812111379)) (lf 11745419407) (lf 6107619411) (lf 16980484285)) (node (node (lf 118208171532435) (lf 12214689846) (lf 118208171532435) (lf 118208171532435)) (lf 450585) (lf 53332555702301) (lf 3359007)) (node (node (lf 7010483411371519295630) (lf 139654889193596) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 499761) (lf 15235342503) (lf 3539287))) (node (node (node (lf 84122371432583) (lf 92369177608216) (lf 84122371432583) (lf 84122371432583)) (lf 97318121824393) (lf 14027432133) (lf 974931)) (node (node (lf 46731190509587) (lf 15033172003) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849705) (lf 12544308438262509764628) (lf 140204578824383)) (node (node (lf 10268893333) (lf 1925187) (lf 10268893333) (lf 10268893333)) (lf 9224227824150620029082) (lf 53332690001999) (lf 3326251)) (node (lf 53328528744465) (lf 42336097181701) (lf 1958123) (lf 3375461)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368227) (lf 12027628456416746422278) (lf 139104127393965)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 16040730831) (lf 7852433461)) (node (node (lf 99516339626117) (lf 117659019165736) (lf 99516339626117) (lf 99516339626117)) (lf 3557187621) (lf 1761481) (lf 3482023)) (node (node (lf 981886983952621714) (lf 15772319828) (lf 981886983952621714) (lf 981886983952621714)) (lf 1135011022429913260) (lf 1585320401457348640) (lf 3227975))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 44535120437257) (lf 9372026984762365821102)) (node (node (lf 82209907429036952849055752) (lf 100066161770526) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488437388) (lf 62127843385361) (lf 9372081034554964132026)) (node (node (lf 84022336846697872777953286) (lf 12080472116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642841255) (lf 14698569883) (lf 3375385)) (node (node (lf 8117414157133615939732) (lf 139653010145376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866551) (lf 107598678058756990325784612) (lf 3293521))) (node (node (node (lf 7305658333200028598407) (lf 109960827043856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766215) (lf 1695939) (lf 16175194349)) (node (node (lf 10403094675) (lf 12214255651) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 14295916691) (lf 69826438225983)) (node (node (lf 118209782210711) (lf 139650191573046) (lf 118209782210711) (lf 118209782210711)) (lf 335897) (lf 68725718556701) (lf 3326245)) (node (lf 8191210140627843072142) (lf 1597507) (lf 15168225446) (lf 3178845))) (node (node (node (lf 110512261111943) (lf 13087473688) (lf 110512261111943) (lf 110512261111943)) (lf 96768366002312) (lf 14832738501) (lf 1007667)) (node (node (lf 46732801155093) (lf 876579) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833297) (lf 14295802005) (lf 2089185)) (node (node (lf 10268876937) (lf 16912449603) (lf 10268876937) (lf 10268876937)) (lf 8389107771) (lf 53332689936415) (lf 3391797)) (node (lf 88521357631633) (lf 55531042086981) (lf 68727060930661) (lf 3506533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276609b813d0015 0x47c11f83970669 0x2776187834893b7 0x277e08f82390669) (w 0xee44f0c6a90dc9 0x134428549e38d46 0xacc15a81ba93cb 0x1b0c33e84ee93cf)) (q (w 0x1c7c41a87c713d3 0x170c3fd87fd0e3a 0x27ae2ff83f90bca 0x27b633b867d0dc9) (w 0x20544f7c8330ff1 0x143c33b850893e3 0x29a287c7cd0a13 0x15ec28449f38906))) (q (q (w 0x27de41f87cc93eb 0x27ee28489f98f46 0x278a4fec83f0f09 0x20cc41849ff8b02) (w 0x1b0c501c7e71403 0x1554503c59f140b 0xb7c0594a098c12 0x121c29c84669417)) (q (w 0x1772243c1bb037e 0x134427945398d1e 0x43c08d801e941b 0x284641f883c941f) (w 0x1b1c3728a13905e 0x285635486a10b0e 0x285e0a18149003d 0x4ec2864a198136)))) (q (q (q (w 0x205250dc4d10d4a 0x19543618a1d9402 0xc5c18a819c943f 0x27d609789f49443) (w 0x24da511c23b04f9 0x261a512c9350a4a 0x220a513c5270a5a 0x28a651388810a4a)) (q (w 0x28ae296852b1315 0x28ac4408529110d 0x1d464198750945b 0x28be3e6883f0f81) (w 0x1ec2518c8330f1d 0x20fc3f24a33905a 0x168c51bc83d146b 0x1c9440f86849473))) (q (q (w 0x28ee1e3834c903f 0x1a042df4a3d84ba 0x29061e38348947f 0x1f9c521c8330f85) (w 0x13442ce84f1148b 0x29265208892948f 0x1674525ca350f99 0x293e5258506949b)) (q (w 0x1fb2528c25d0bbd 0x29563c98a538fde 0x63252bc3dd0b46 0x21ea0c6c53506ca) (w 0x20a43e243659492 0x292633e86e08a6b 0x8ec2e64a598a0e 0x29761d586e494b7))))) (q (q (q (q (w 0x4fa52fc25f00bd 0x8cc14e4a618e72 0x227408e88a694c7 0x299e39c814094cb) (w 0x762534c52d1269 0x122436d4a6b83fa 0x29be41f881294db 0xa02538c67b0b7d)) (q (w 0x1f942d14a738476 0x1dd43f187b694eb 0xcba53bc28f08aa 0x29ee0898a798626) (w 0x296253ec113003d 0x13da24bc4970932 0x1dda278c4f10ce2 0x1cea3bbc28f0e32))) (q (q (w 0x46449b473b904e 0xcba08cca65022e 0x1c6439e4a59861e 0x2996155829c8e7b) (w 0x26223bfc8330efd 0x1f1a53fc52d0a42 0x13d4540c7fd1036 0x29142d24a838b7e)) (q (w 0x2a1e12e85e0950b 0x484544c39b065d 0x2a3612a834c9517 0x2222547c3bf0539) (w 0x2a1427b4a918bfe 0x2a563f787c89527 0x82610481fd1195 0x2a5e10e821f04f9)))) (q (q (q (w 0xd2a54cc6af0dc9 0x15942334a9b8d22 0x2a7e3ba828e953b 0x9fa537ca6f1079) (w 0x65c2a04aa184be 0x27b4285419789ca 0x22e4461801e9547 0x5340a881471187)) (q (w 0x25ac50b88c882a3 0x2a220a8c15111ea 0x51400f4aa5861e 0x26144af8aa7829e) (w 0x2aae41488349553 0x1b3253ec12314f9 0x1bf44d94aad8bfe 0x1b3435485ff135e))) (q (q (w 0x19cc3634aaf8d8e 0x1a8c5098a5c9563 0x284c3624ab38d52 0x2ade312866a956b) (w 0x2ae644986fd111d 0x2aee08a810d003d 0x17f42ff85cb1111 0x28c65188830957b)) (q (w 0x188a55fc6fd1349 0x14f42c74ac18902 0x2b0e0ef81d70942 0x1a4a562c4070b99) (w 0x7bc4384ac78d7a 0x115451988089593 0x20a43e84a338c5a 0x1e9a566c8431597)))))) (q (q (q (q (q (w 0x2b463f48acf9052 0x2b562d18ad3888e 0x1c4256bc1fb00e2 0x2c3b88ad9904e) (w 0x2a462e48a9095b7 0x188a56ec5c91111 0x2b7e2e485cd056e 0x188c15882b70501)) (q (w 0x2b8e35f869295c3 0x173436b84ff0669 0xa72572c23b0b96 0xcd41888ae78732) (w 0x13fc20982390662 0x1a4436c850095d3 0x1a4a575c331066a 0x7c18886b709be))) (q (q (w 0x2bb61198239053a 0x2ba45768a7d15d5 0x21ec1a8887915ca 0x87c1f5825d04b2) (w 0x2b9644685d700ba 0x29f4574c35b10f1 0x2b9a575c87707d6 0x2bb61978ae78726)) (q (w 0x21e443d830f04c2 0x87c575835b06aa 0x1b74383888d00ba 0x2bae43b85950c82) (w 0x2baa577cac310e1 0x1654320870715ca 0x14941f5842f08ae 0x2b9628d86dd00ba)))) (q (q (q (w 0xe8c1d881e315dd 0x14244f085a30256 0x1c743e6883d0fd2 0x11043d187a70e4a) (w 0x1a8436e85950832 0x772575c8850af2 0x14dc2cf818303c6 0x1ec422a854709ae)) (q (w 0x18b443888090e1e 0x1b841d183b1075e 0x1f6c3f4884313c2 0x15e4350887d1116) (w 0x2b643d94aef8d52 0x2bc622a800b15b3 0x19c03684d701b6 0x1f4422285070a12))) (q (q (w 0x12d4577871d0f4e 0x222c439841915d6 0x22142bc86a110fa 0x1b841d7862c95d7) (w 0x2882579c6a913c2 0xd240ef81e103fe 0xcfc1de8ae29443 0x21ec09c88711442)) (q (w 0x21cc44689d90016 0x1b12510c12b10fa 0x9c42e483d70bfa 0x28841fe802f1112) (w 0x2bcc41e8725105e 0x1c3c38988090e22 0x36c22a87b10f66 0x1424267867109ae))))) (q (q (q (q (w 0x1c743b487d10a0e 0x12f421f8aef1096 0x21f44458251096a 0x1aa42bc86a10dba) (w 0x2bba21fc3f11122 0x9c1fb8447159e 0x1c9441786c2804f 0x115441e846f08e2)) (q (w 0x1c4c40487b315e6 0x288438687110e1e 0x133c33884d701b6 0x1a8436e887d1116) (w 0x166a06dc8910d52 0x1c743f28aef08de 0x15e43e687d10e4a 0x142406d884a87ef))) (q (q (w 0x9c1fb850715ae 0x1a8420c8aeb087e 0x9e44888850af2 0x20c44f083cf0d89) (w 0x1f9c392871b107a 0x1aa40fd85a30fca 0x2a40d980ec887f 0x33c06581130626)) (q (w 0x8400f8091048e 0x4ac21f884b01b6 0x185c33484cf0ce2 0x173428385090bfa) (w 0xfac1f883f70b92 0x1a8402e821f0832 0x2224448888f0af2 0x36e44088770bd2)))) (q (q (q (w 0x1fa457785550b35 0x294c2d141b38af2 0x1e9c137844287ef 0x106406d81b30e3a) (w 0x36e43b88911102 0x1a4c1a483710d7d 0xd5443d41b3862e 0x8400f81b3087f)) (q (w 0x1ecc38987111442 0x135c26c812b08aa 0x1f442838509099e 0x12f4577884b0e3a) (w 0x21dc01380db096a 0x222c446821f0832 0x118422b888110fa 0x128424e84a5091a))) (q (q (w 0x1b7402e83eb085e 0x224444285790d42 0x3b41ba86be804f 0x115206dc3130d26) (w 0x1c4c36387b30aaa 0x276419a871106f2 0x36c00f80210472 0x133c33884d70256)) (q (w 0x20bc3e885070a12 0x210c53e87250e3a 0xd4452e8879107a 0x1aa4013825d10f6) (w 0x2b9444787011122 0x87c36e86a10af2 0x21f44458873111a 0xfac217848d08c2))))))) (q (q (q (q (q (q (w 0x175c292851b110a 0x166a013c41900ba 0x18142aa8769940a 0x1be2502c67d0ce2) (w 0x21c41b283c70d16 0x2c43d813906cb 0x224c43e887313b2 0x1bb41a44a218256)) (q (w 0x1b1a572c3170d26 0x15641c5871b1062 0x63c2d1886f0fce 0x19c40ef81e103c6) (w 0xd4443c4aeb8cfa 0x2bd6349831315df 0x4ec4388aeb0dda 0x8400f8ae510f6))) (q (q (w 0x1ecc38987111442 0x4ac2828a0508aa 0x133c449887d1116 0x21ea282c4d909ae) (w 0x280c3634a0595ea 0xe2c57ac5a515d7 0x78c0c7886f0ab2 0x19f433881df03c2)) (q (w 0x168c51a878495ef 0x7bc1d4857b067a 0x1bb457b88710753 0x944572887b140a) (w 0x28163418677099e 0x6c40da832f15dd 0x21c40ef81e1033a 0x1bb41a4887b0752)))) (q (q (q (w 0x1b120d8c68b0d76 0x1e141bc8725105e 0xcf453e8abd066a 0x99c43d831b0472) (w 0xe8c16a833f06da 0x7c0d886f90d26 0x133c128821f140a 0x1a0c33e86770ce2)) (q (w 0x6d653183308363 0xd4443b887904b2 0x39434986bb06aa 0x87c19b816701ba) (w 0x103c56f43a9911a 0xde41968878940b 0x16f436282250452 0x205438d87f91062))) (q (q (w 0x143a51ac5ff0cba 0x1e8c43887250af6 0xfc400f844102aa 0x28d44448adf140a) (w 0xd0c43b85eb05de 0x6c41d4887b04ba 0x19c433e86810a0a 0x87c20c83eb099e)) (q (w 0x22342eb85d900ba 0x12ec4488893110a 0x27ec22041b1911e 0x4ac43885eb0af6) (w 0x974572815510ee 0x8ec57743a98976 0x143e19a8aee8a0b 0x14142e586230576))))) (q (q (q (q (w 0xd5443b4505911a 0xea443d850513f7 0xfc427f84f9003e 0x10641f58adf140a) (w 0x22342eb805d043e 0x27ec43d43a9911e 0x288456c845489f3 0x141c2868573026e)) (q (w 0x1416352887d1116 0x197433d83d70d89 0x1fe441888170b76 0x1e943d3871b0e3a) (w 0x1a542f285ff0882 0x288633d85bc940b 0xf5c14086c5044a 0x111c32e806105c2))) (q (q (w 0x1e8c3fb8813105e 0xff428287cd0e4a 0x21ec27c8a0507ea 0x1a542f285ff0976) (w 0xcbc1bc86c48a0b 0x16f453e830f0cf6 0x1a541ad826d10f2 0x2816187833084db)) (q (w 0x20c43d3826d088d 0x205c38d871d0ff2 0x21dc177865d102a 0x17fc2f2850504ba) (w 0x12ec0d883a91112 0x1bec37e8891111e 0x129425080271126 0x10bc22b8461091a)))) (q (q (q (w 0x1494440851b110a 0x17410f841907d6 0x17fc55c40278bb2 0x6c636386cd0d52) (w 0x1a84136c5790a0d 0xfe42fe8adc8753 0x7ec2d2450587e2 0x1f0c41987a4946b)) (q (w 0x1654281852e94c7 0x13ba55cc431004e 0xfe434d85a5148a 0x172c36d88890a86) (w 0x7ec13982ad0562 0x12ec4258307060a 0x2bba183c2cd111e 0xbec43d829d0622))) (q (q (w 0x1a4c446821f04ba 0xb342eb84e10d6a 0x2b761878ae895b3 0xc1c56c887704ce) (w 0x220c02e821f059a 0x1ad43498701004e 0x175c55c888509c2 0x2b7656e843e95ef)) (q (w 0xa7411a80830501 0x21e41898311003e 0x97412c887b06a2 0x87c1f58add10ee) (w 0xcd256ec88d00ba 0x8d41cc82810066 0xc4c188801f053a 0x2be6446835110f2)))))) (q (q (q (q (q (w 0x87c12e825910f6 0x15040c9886e95f7 0x1fa42d285430aa6 0x16043d388710e3a) (w 0x21dc0388ad7088e 0x2b7442581fb15f6 0x220c02e841915ee 0x12ec37d8893004e)) (q (w 0x1ad43498701111e 0x2234214846709c2 0x175c55c888507d6 0x2be456c83068a83) (w 0x21dc12e825910f6 0x1ad434985410bd6 0x87c1f5846709c2 0x220c44685d700ba))) (q (q (w 0x2ae44428429004e 0xa72183c701111e 0x141432e45418622 0x14162f582ef0882) (w 0xfe444486190b91 0xde41ee4ad987e2 0x196c2fe86df0db6 0x1c743c888170cba)) (q (w 0x17ac17784410f4e 0x2b7630c85ca8dbf 0xc6457bc6b70d25 0x103411b801f053a) (w 0x186630c85c90b96 0xf7443c8379065d 0x165c322835115f2 0x170c33d8a5d0dc6)))) (q (q (q (w 0x87c11282730b7e 0xcd22cbc3ab0d46 0x165c1a888790736 0x13bc077855310de) (w 0x1f0c3fc879109ea 0x1c9438d871d107a 0x11043d187a50f4e 0x1864444869b0bca)) (q (w 0xfac12e825910f6 0x223402e821f0832 0x223c25d86fb1126 0x9c4418ad90e02) (w 0x105424545978bae 0xcb415a803d0482 0x1b44367829d065e 0xc3c1a4869306e2))) (q (q (w 0xfac1ad88790a2a 0x27ec43d8261111a 0x1c7440b865d0bfa 0x17ac17784410f4e) (w 0x2b64288859710ee 0x175c10f8419060e 0x221421880271106 0x1c0444784bb1572)) (q (w 0x165e0ff81de860f 0xec443d887102be 0x21c230cc3a30756 0x78c0ff85a30b02) (w 0x27ee1a8887a8f23 0xe7443c829d04c2 0x1e440e1839b072a 0x13bc077855310de))))) (q (q (q (q (w 0x1c743e187e909ea 0x11043d287a70e36 0x1724444869b0bca 0x11e423d847d15b2) (w 0xc1c26684cb08ee 0x175c10f85950832 0x10c40138883111a 0x224c55c88850852)) (q (w 0x1c0444784bb0df6 0xe541ce829c860f 0x11e62b58a9c872b 0x7c30f803f0915) (w 0x64406f8467053a 0xe540e181c10326 0x1ad40cb448b88f2 0x28404d8467003e))) (q (q (w 0xafa0cbc4790916 0x37c14e801f007a 0x1b6c0e181c10d6e 0x132c23d847d0186) (w 0x2cc05a8395032e 0x30e23c821f05ae 0x1fe443b82290b7d 0xafc43c871b05f6)) (q (w 0x110401e811f0f4a 0x37c2f2829d003e 0x70c0e088890d6e 0x11f456c85c90db6) (w 0x1334265847708f6 0x11e444784310832 0xafe446839507d6 0x168c23eca370dc9)))) (q (q (q (w 0x21c40f784cd8b02 0x18664468619032e 0xcf2266c3b10999 0x21ec38783ab14ce) (w 0x21dc005825d0e1a 0x2fc038806900c6 0x1c9438f87850e62 0x21cc12887e50fd6)) (q (w 0xdbc1e5461f90fa 0x4ac1e5c1df03b2 0x7a398c87b067a 0x63c14e8467014a) (w 0x77c0ec83bd0326 0x18c00540a582be 0x27f43d1406380d2 0x18c1d584430e62))) (q (q (w 0x1c4c38880a510f6 0x13ac2be84550f66 0x187c2d285a30a9e 0x1334438848b0126) (w 0x186442582f103f6 0x94410f8419057e 0x21f444588730bae 0x19c444784bb1126)) (q (w 0x1a0c340867d0cee 0x10a406184d509a6 0x1744468431110a 0x13e2052c3eb0b2a) (w 0x29412c80c384c2 0xafe38c8716814b 0x115422187b900c6 0x168c2a784eb0afa)))))))) (q (q (q (q (q (q (q (w 0x134c3d187e50b4a 0xc4c076406389aa 0x7c0c781110917 0x4ac1cd887713be) (w 0xd4419e887906aa 0x1ca441587ae89d7 0xa9c23a809908aa 0x2fc32e82710052)) (q (w 0x1c8439788170ed6 0x111c3d387ab0e3a 0x97443b85eb00e2 0x1b8c31484eb10f6) (w 0x94410f841907d6 0x68443e888b00ba 0x2b6436f402985e2 0x2b5c1a484670d16))) (q (q (w 0x2cc0f085eb0326 0x974130815f10ee 0xa41d183ab10f6 0x18c3928785107a) (w 0x133443881ff1096 0xfac23c80a503c6 0x22342eb805d0832 0x10a443e888b10e6)) (q (w 0x1bec4498ab9110a 0x133c380888f0976 0x134c341867d0cee 0xa60138883060e) (w 0xfc41fc8a5b1111 0x8ec1bc833480c7 0x1924077888907ba 0x18c2208a930bca)))) (q (q (q (w 0xeac1a886e310f2 0x141443b825d10f6 0x20f43d388190f26 0x1c9438e871f0e42) (w 0x1f943f487eb0fda 0x21bc2a981f50b4a 0x19c433b867d0052 0x224c44784bb060e)) (q (w 0x175c20c86fb0e02 0x2b02014c0271106 0xa042e682b10cd2 0x1c1a04cc23b0b96) (w 0x144418c86930d76 0x8dc11e829d003e 0x223404c8aee814b 0x7ec54940bf90f6))) (q (q (w 0x36c26480ef1096 0x19ac14e86bd08ce 0x223410f82730466 0x1a4c44885510d2e) (w 0xdac19642a78626 0xbf414e83110d26 0x1f1427b43078502 0x36c41a80ef0e3a)) (q (w 0x1a4c2fe86bd0d86 0x7c14e8313054e 0x145418382390466 0x224c43c86a90a22) (w 0x179444786fd06a2 0x87c1f580bf1112 0x154434b888d00ba 0x36e43d88831122))))) (q (q (q (q (w 0x3bc36383790a1d 0x20c427784f10cfa 0x110c3d2871b0f86 0x106406d806104ea) (w 0x220c44885510d2e 0x18c57740db90f6 0x36e43d888301b6 0xfe444480a50b99)) (q (w 0x87c2ca83eb07e2 0x2222052c88d00ba 0x2af42ff8275017e 0x20c4277867d0d86) (w 0x11043d2871b0f86 0x1a5c20c888f014a 0x29644188910aa2 0x1fa436383d90b49))) (q (q (w 0x1e9c38d871d1062 0x1aa403184410f4a 0x1bf41a8889310f2 0x154434b8419014a) (w 0x29643d88831122 0x13bc05fc6810b75 0xa9e38d87c30ff2 0xf72052c0db0149)) (q (w 0xb1c08480db8716 0x20240a0862d0002 0x1c2c38787330e72 0x115419e87af0f62) (w 0x15d42cc868309aa 0x278437184ef09e2 0x20f43c787c513fe 0x1c9438d871d0f0a)))) (q (q (q (w 0x1b0c4178831106a 0x1aa435180630bfa 0x224c43c866b0756 0x212c37e83510602) (w 0x12b425d84bd111e 0x21ec05284ab096a 0x1764128825d04b2 0x10a443e888b0bae)) (q (w 0x22442a88697110a 0xa72031c0271106 0xcc419783bd0566 0x2ba4052c30f13ba) (w 0x2bcc2c0887102be 0x11543d8870f1012 0x13c433b84d301de 0x21f4445888d09de))) (q (q (w 0x224c32085510d2e 0x7a23ac8410dfa 0xcbc08f84798222 0xe2c43c886f061e) (w 0x1a4a264c379070a 0x138435e84eb862a 0x185430b8467053a 0xfc41fc88890b92)) (q (w 0x12b423a450f911a 0x1f14418871b096a 0x132436388350e3a 0x1bf444986a90d2e) (w 0x9bc22044758aa2 0x1e9428784750886 0x132436388310e36 0x87c20c83eb04ce)))))) (q (q (q (q (q (w 0x221421485d700ba 0x9c44185510d2e 0x1aa455c806310ee 0xa444886fd1126) (w 0x9bc130843e84df 0x2ae4014806310ee 0xa403180c284df 0x205428240c39572)) (q (w 0xfc42e4443f8f4a 0x22242fe847589de 0x1b1c0d886cd0cfa 0x10fc38d87c31062) (w 0x12ec06182670992 0x10641f5826f111e 0x1a5c2eb805d043e 0x9c44188910aa2))) (q (q (w 0x2ae4014806310ee 0x30e4fb882e8053 0x1f520d8c5fd1521 0xf64366426f8fde) (w 0x13bc2cf83f10362 0x13443e087e5105e 0xd9221fc5510d2e 0x1c6c3f3859f03de)) (q (w 0x21ec26486c71062 0x142433986a50256 0x10fc39287cd0a0e 0x1a5c20c84d107d6) (w 0xf721b2c6dd0aa2 0x197431785990592 0x202420185e70cae 0x1ec4385870f0f32)))) (q (q (q (w 0x119c23484550f5e 0x21dc37c82ef0d72 0x87c12e84c9078e 0x1b7443e888b111a) (w 0xffc56f88888a0b 0x1c4c3d9845508d2 0x1a9428689d90e22 0xb40d8850510f6)) (q (w 0x1f1427784f307e2 0x1c743e6878f102a 0x20c441a87250e36 0x17420c83eb105e) (w 0x21cc44685d70bb2 0x1344211887d1116 0x22442a88697111e 0x15cc2bb80271106))) (q (q (w 0x1094442857b10e2 0x11e419a45059102 0x99c14e823313b6 0x21e443782d50782) (w 0xe141c584c90df2 0x1b0c36686a706f2 0x6c22ccc88d043e 0x21c428285990896)) (q (w 0x1a5c2a883650af6 0x16541f588910e0e 0x17642eb805d043e 0x22042128885111e) (w 0x6c601388830052 0x2b0c0ee80e302cd 0x65c16b82d504c2 0x7bc425886f10e2))))) (q (q (q (q (w 0x12ac26081e303ea 0x16541f5859b0b3e 0x15e4446805d043e 0x29e20cbc8851126) (w 0x277c00f83658222 0x21dc43c839b0897 0x14161f5835506a2 0x2ba42ccc1111549)) (q (w 0xc5414e461990f6 0x1af608f8aa48c3f 0x21dc30c801f15d2 0x21bc282887b04ba) (w 0x1c943f281970aa6 0x1a842bc85070f9a 0x223c0d886fb1126 0x108c02e821f07d6))) (q (q (w 0x2204212888509a2 0x106401388830052 0x1b1c1e889e0832f 0x1f9441788430b3e) (w 0x1f343e887250e3a 0x1a5c2a881b18a0e 0x224435085790d52 0x65c37e87011126)) (q (w 0x2204212888509a2 0x9c44184190052 0x134435081b08053 0x65e2a886970d52) (w 0x19ac16684c904cd 0x1b1c36184ab0bfa 0x87c3f2882f0b36 0x13cc06b81888363)))) (q (q (q (w 0x1f1422a84d30a6e 0x1c3c38e87470f62 0x2bcc3638809106a 0x167c25681f507a2) (w 0x154434b86a90b36 0xf464f083b1074a 0x20c430cc4c90d8d 0x11a41e887e70e36)) (q (w 0x21ec438858908ce 0x22344f08a5d0762 0x1aa42b8887d1116 0x18621e8c5510d2e) (w 0x13bc3e2871d106a 0x1a8c43d82610a1e 0x1f6441e83d10cee 0x220403181b10e4a))) (q (q (w 0x15440cb8885084a 0x224c44886a90d2e 0xfac32086fd0e02 0x176402e821f0832) (w 0x15c401388830bae 0x27aa031c0290942 0x144c21741b18452 0x128402e83eb0862)) (q (w 0x9841ca43d18052 0x21bc282848710f6 0x167c07781e303ea 0x1c943e087e509e6) (w 0x1a8429e85070f9a 0xfac37d88930b1e 0x223402e821f0b2a 0x134401484a10ae2))))))) (q (q (q (q (q (q (w 0xf444408425110a 0x11a620c80271106 0x121e43d89dd10f1 0x974287c87706b6) (w 0x1424352812b10f6 0x1bcc39287cd0a0e 0x11a44488707087e 0xa42b885d70b2a)) (q (w 0x2204212888509a2 0x220c031888f07a2 0x21ea031c419004e 0x1a4c421830f14ba) (w 0x1f4429d86b50e3a 0x15c428185070b1e 0x144c44243d19126 0x21e444886fb07a2))) (q (q (w 0x19bc338869f0d2e 0xf4625084190cda 0x143a21fc5130051 0x1a4c12e833f0686) (w 0x141429d86b510f6 0x224437d843f0b1e 0x18c2a9855110de 0x165401484a107a2)) (q (w 0x220c2eb805d043e 0x4142794027804e 0x1b1a014c69f0aa6 0x12ec2d140638d52) (w 0x10fe50185a487a3 0x8a611485e90b7d 0x167a234ca4f0b3d 0x20d43614505948a)))) (q (q (q (w 0x143e27987c50e3a 0x256a29dc6a50a0d 0x14ea2c4c9550bfe 0x12ec2d2453b89a2) (w 0x17241c2893c8b1f 0x1b0c36385fd0bfe 0x1ad6575859e8c33 0x27d436fca4b0b3d)) (q (w 0x1aec14e470f83d6 0x1c663f787aa8e2f 0x168a38fc7230e85 0xfe427747298982) (w 0x1cc607d889c8e5f 0x20d239cc4ab0b49 0x19f427947438a6a 0x1c8441a87c90d8e))) (q (q (w 0x1d1e3c087830e3a 0x1c4e38987110015 0x13ca3a3c6970e8d 0x9b23b5c71d0f8a) (w 0x134435084f3145e 0x1e061bc86c684db 0x1e164c685ff1321 0x19ac02084770821)) (q (w 0x138456347918b96 0x185414e84670f57 0x17223ecc5f50c2e 0xfe449e49d98f22) (w 0x1ddc40849f5926a 0x12ac2fe866a93fb 0x1f9c41a85a50d86 0x1f0c3e2871b0e3a))))) (q (q (q (q (w 0x2532501c5510d2e 0x1b0a52dc95507f2 0x12ac3354a6788e2 0x98430f83489523) (w 0xfe44914a9d843e 0x2ae652d825d1236 0x98454e833f0fb1 0x2af62fa8617043e)) (q (w 0x2af4497823b1229 0x2ae42e485cd0a2a 0xfc41af835d06ae 0x10a421285d707d6) (w 0x165436e86c10e0e 0xc4407f892e9583 0x1f64501829d09e2 0x25642a886690c2e))) (q (q (w 0x172c13987908fb3 0x87c12c87d90b92 0x165c45f479189d2 0x167c25e858110b2) (w 0x1c6c3d287e70886 0x27642fe86c31062 0x280c27880fb113e 0xb5c16a82cd00e6)) (q (w 0x25343c88267122a 0x17410f841907d6 0x109435485d70bb2 0x154434b84e90852) (w 0x1b0438381f906ae 0x6ca2cbc5950dba 0x7c208845b08ba 0x1e462e485cb0082)))) (q (q (q (w 0x14542888597157a 0x17410f83eb0a26 0x13a421484250bae 0x165436e86c10e0e) (w 0x10420a45979582 0x244c2f484408fb3 0xde452c8935127a 0x1c7441887a70d8e)) (q (w 0x16943f387e90e36 0x19ac27884ab01fe 0x27662a886971406 0x27742fd83710539) (w 0x926124830f0d26 0x280c4ec80ef09e1 0xaac12449d98aa2 0x2b1e187832c957b))) (q (q (w 0x24d456bc4bd10ad 0x1c7441a86c7070a 0x1a5c54984f70f8a 0xd7c48944f78aa2) (w 0x2b1c27b80ff15b3 0xbfe0fc82ff055a 0xc5427bc3710d25 0x98410f829d153a)) (q (w 0x2ba41af892695d3 0x14444ec8abd05fe 0x176410f84190a2a 0x9740fc84250bae) (w 0x1c8c3c442ff84c2 0x244c12e892e8e47 0xd743c4c35f06ae 0x9cc13b830693b3)))))) (q (q (q (q (q (w 0x2b442214277843e 0x12ac0b883078b4a 0x9dc501866b09e2 0x24544a6895904b2) (w 0x7e42a8835f06ae 0x9de189801e82e3 0x5c255ec32f13be 0x10644ec851105fe)) (q (w 0x109435485d70bb2 0x165436e86c10e0e 0xa720b8c5971582 0xe5c1c882ff84b2) (w 0x8942f48335122a 0x255444f85c10b76 0xf32575c21f129a 0x2774052869306e2))) (q (q (w 0x14545758261061e 0x2bae21285d7043e 0x9742dd85e91225 0x2bac4978935127a) (w 0x3bc07d87fb06ae 0x13c438e84cf0d02 0x1b0c501883509de 0x5c42fa85fd0cd2)) (q (w 0x1c1c560859706ba 0x9c2ec859503f2 0x109435486dd0d82 0x1e420b8c5510d2e) (w 0x165e1f585150a22 0x111a3c8c5ff1251 0x1cc501c4bb0bd6 0x2b6e56d828e9583)))) (q (q (q (w 0x1042575c5fd0d85 0x172c2e680370902 0x99a579c23b0132 0x1a4c35f82990b2e) (w 0x1044271831308b6 0x17242e58041003e 0x165e02e821f07d6 0xc1a57ccad10b49)) (q (w 0x24a442a84bb00de 0x32c0fc835f1236 0x1bf414e82d7059a 0x120c34985970d76) (w 0x138c189845d08ee 0x90400f84110122 0x172c1f880410476 0x87c20c83eb0b92))) (q (q (w 0x12ec494409180ba 0x7e41af85a51236 0x24b22cbc6fd08bb 0x1f9c2cb8afb86be) (w 0x1a9c36188310e36 0x7c27183130d26 0x17410f83eb048a 0x12f418345978bfa)) (q (w 0x32c0fc807310da 0x1bf43338995125a 0xa4416b82cd0c46 0xfc01d8a0504ce) (w 0xfc42408411006e 0x17d457985970b9a 0x87c20c83eb0122 0x244a048c6c100ba))))) (q (q (q (q (w 0x165e1af830786ba 0x199e1ae8357125d 0x175c0b8809113b1 0x1a5c21284e9004e) (w 0x12ec22040918aa2 0x2bf61ae802693b3 0x2ae23b8c771051d 0x2bfe0398ab986ae)) (q (w 0x1e9c57f8a031571 0x2a4c2d287e90e3a 0x7e42a886970976 0x24a412e895a9573) (w 0x2ae457fc35f06ae 0x2c063a184f29573 0x1a5c33986770a1d 0x246c12e894c9607))) (q (q (w 0x2ae41af8357160b 0x257a55cc4250832 0xd7c1ab892d04ba 0x2c2633d85ba960f) (w 0x2ae655c86fd160d 0x1152585c5e91389 0x5c455c4b0d8f66 0xcd255cc091004e)) (q (w 0xa72587c5bf044a 0x2af4588c3970722 0xcbc11c8276957b 0x28c43664277866a) (w 0x2c4e1ab89589463 0x2c4c5888357113d 0x1a2c1b581b4962b 0x2c5413b41b58bf6)))) (q (q (q (w 0x87c1f5825d04b2 0x14441244b1580ba 0x99c50282b30a2a 0x21b2124c05d043e) (w 0x117437e8995097a 0x7e42d284ab0196 0x1b1c418871b0fce 0x1a4c01a80390d4e)) (q (w 0x1a5c10f83290496 0xb5c14883790aa2 0x11760778249059a 0x13bc58bc67d0d8d) (w 0x2c6638d87c31062 0x17a403984450f4a 0x26544e4892d07f2 0x144c37c4b1b8d2e))) (q (q (w 0x1a2c22e83308a27 0xb5458d85130d12 0x154420c83790492 0x206c40c424981de) (w 0x1974289c7eb08bb 0xd7c48d48198b4a 0x2c7637e8afe9637 0x2c7425d8af91405)) (q (w 0x2b442204b1d80e6 0xfe458fc5e50b4a 0x2c8e4918b218976 0x2c6c0fc8b1d1252) (w 0x2c3a58ec5510dfa 0x1fe42778b0f8d02 0x11143d2871b0f86 0x24b41fc85e900e6))))))))) (q (q (q (q (q (q (q (q (w 0x92458e89951392 0x175c2ec8419162a 0x3bc2a88697084a 0x12ec58f424981f6) (w 0x27d437e894303f2 0x92449a8947127a 0x24457e8ab902e2 0x109401384190aa2)) (q (w 0xfe42f284408123 0x92637d89c882e3 0x1bf44e947f9938e 0x275257ec6fb1573) (w 0x2c5657e89d70e02 0x97458ec35712b9 0x2c961af892b163f 0x1e92593c5531525))) (q (q (w 0x2c8c48d4b2993de 0x2cae07d88b09647 0x2c8a596c03d065d 0x4a444d82410aa6) (w 0xacc197412989d2 0xc3c5748129165f 0xd5c48989150b32 0xd7c49381f906ba)) (q (w 0x87c20c83eb003e 0x2ba2094c5d700ba 0xd5c4898915047e 0x4a41af892706ba) (w 0x145401384250bae 0x1c040138aff0a22 0xc4c57b829c8253 0x17ec34945998466)))) (q (q (q (w 0x7c33383130b32 0x175c02e821f07d6 0x199a2ccc25904ba 0x4a412e85990472) (w 0x2bfa094c0270a22 0x2bde01385998e02 0x2bfe19686d10d25 0x227c4aa85531641)) (q (w 0xfc2e64b31929a 0xe644ed82771662 0x10641f58959053a 0x7e402e821f06ae) (w 0x2bfc1898311003e 0x2bfe02e821f07d6 0x76a3d4c81b0f51 0x1cc2060c1e10182))) (q (q (w 0x3a418d473181fe 0x144457f86669663 0x96412e84250bae 0x12ec260885e95ff) (w 0x2bdc0948afe9667 0xd7c48a4af7804e 0x1c6c3e184f095ff 0x16942e687e707e2)) (q (w 0x226c2a980fb1646 0x2c8e25d81f906be 0x9841ca8ac7060d 0x249c2eb84251646) (w 0x2c8e20c835f043e 0x2c8c59ac35715fd 0x4a657b8129004e 0x2c6a591c61b0b95))))) (q (q (q (q (w 0x2bdc01384250252 0x2bde33f86e48253 0x4a601381290b31 0x13ba2ccca430e81) (w 0x1c240054b378a9e 0xd7c49547098e16 0x2440948b248e17 0xf423c4091804e)) (q (w 0xc3c5888ac7065e 0x11e607386928253 0x65a592cb25004d 0x4ac28441978af2) (w 0x38406e8ae49673 0x2b1c197803d003e 0xe8c4ee4ae5861e 0x15ec3874b3b8256))) (q (q (w 0x1c5e2fd87168e1f 0x19cc30cc3f10c31 0x1f0c418850709de 0x1f9c392871b0f9a) (w 0x154434b859f0fca 0x1864277471b89a2 0x186634b87c31062 0x4a22ccc59909e5)) (q (w 0x99a094c21f04c2 0x11d255ec21f157a 0x1b1c4d485fd0cfa 0x1f0c34b8aaf0d9a) (w 0xd5c4a84aaf9062 0x2cfe1af891e967b 0x9c0488b3d04ba 0xea40b786de967b)))) (q (q (q (w 0x5be268857904da 0x3bc07d8abd113d 0x112c44f4b4192b2 0x20d436683790716) (w 0x2d0427987c50e3a 0x256437e80990b12 0x14bc2278357160e 0x87c1f582590cce)) (q (w 0x1a5c27485d700ba 0x14325a0cb3509a2 0x1c743e688351562 0x13cc3e087c50e4a) (w 0x226c095837901f6 0x4a41e38ae50692 0x24b449388bb061e 0x2d0412e835f060e))) (q (q (w 0x2cf4268870f02de 0xfac59286970aa2 0x17410f85950832 0x5be04880270bae) (w 0x1f942bc81f90b3d 0x13441d487cd0e4a 0x4a444d43078832 0xd741af89271226)) (q (w 0xc1c59f470f84ba 0xfac12e870f0aa6 0xe54225430780ba 0x1f942cf8553113e) (w 0x15e41d487cd0e4a 0xd5c4a8895909a2 0x96420c83eb03f2 0x2c1c1838667166a)))))) (q (q (q (q (q (w 0xc1e02e821f0df6 0x1c3e2bc86df0751 0x22fa38ec4d10751 0xc1c0b74725825e) (w 0x27f2048c0270122 0x1b94164862d074a 0xd5c013416f8dc2 0x142459d89ec860f)) (q (w 0x15e43e6883d0752 0x9741af891c92b3 0x244183c307129e 0x9742cb4ab1804e) (w 0x165e0138667004e 0x87c12c8ae704ed 0x1bec4e88afb164b 0xfac10f805d14fa))) (q (q (w 0xfac28d842e9677 0x2d061308b34967b 0x87c133830f15d9 0x2d0e1af802695db) (w 0x2bfc3f2883f12b1 0x2cfc2bc83570b46 0x246c59e84bb0852 0x106449481f90a4a)) (q (w 0x2c4c592495980ba 0x2cec5a1895904ba 0x1c04558859714fa 0x9c02e821f07d6) (w 0x140401b801e8b2f 0xcc414086910626 0x29f413b8233055a 0x8e426f801e92b3)))) (q (q (q (w 0x150453e83310d26 0x118c55e856f12b2 0x1494217845708c2 0x96413b81b50a36) (w 0x17453e85d704ba 0x24b24acc3eb043e 0x1a4c37c84cf0e1e 0x156414e836b06ce)) (q (w 0xcbc44d82b303e2 0x99c1878129140a 0x17410f841907d6 0x2d0449385d70bb2) (w 0x146c48f842f0942 0x87c02e8a7d004e 0x2564495852507d6 0x17322cbc5970b2a))) (q (q (w 0x91455b4959881e 0xc4c37c801f0e0e 0x2ac619783350d16 0x165e013835f0b2d) (w 0xc1a390c7211071 0x24601380910b2e 0x87c12c8b110895 0x112e4158744860f)) (q (w 0x14242cbca4b0b45 0x1afa55bc57b0e8b 0x2ba41a482950dda 0x1a2634586890bf6) (w 0x19ac35f82950c49 0x24b2376c5fb0dfa 0x1a4a55ec91f0af2 0x5ba26fc4df062e))))) (q (q (q (q (w 0x1ad43f78389108e 0x1c3c2cf86710fda 0x2bfe35085790d52 0xa74589c3c10df1) (w 0x1e240134b3b8e2e 0x9e013835d0122 0x139a048ca550b49 0xdac4ee8693028a)) (q (w 0xcbc159829d06ce 0x1e261878261140a 0x244c09582590795 0x9444978355067a) (w 0x76407584e694ab 0xa7c52a814b15d2 0x1ac43f18775051e 0x1b943db862b0cfe))) (q (q (w 0xf4c22a88bd0dd2 0x15142a781e303de 0x210c3c3859b0b46 0x20fc41487ef0fca) (w 0x1c743e687d10faa 0x251c25d85790d42 0x24e438086fb1286 0x251446d8931127e)) (q (w 0x175c20c8a69126e 0x123423084630a4e 0x148421784a50942 0x174013852d07d6) (w 0x22fc1aa88ba94ab 0x78c0f78ac3167b 0x12ec3a24b418b2a 0xd5409d891b1252)))) (q (q (q (w 0x1c744fc8a029687 0x253c4a6895b122a 0x6040308b3d1686 0x15e42ca84191586) (w 0x12ec2cb49f99682 0x25344ad85978e3a 0x226a501c579129e 0x7f43878b458aa6)) (q (w 0x2d0c48e88bb09a2 0x2d044fc8a0306aa 0x21624fcc5790832 0x167c0fd83d3067a) (w 0xe418481c30a86 0x6741cd8335065e 0x9440ee8a170286 0x280a5a0c12b043e))) (q (q (w 0x2d0459e81ef1686 0x20fc3f787e50f0e 0x142406787cd0faa 0x27e4095817902f6) (w 0x118420c85790d42 0xa64252849d0942 0x118c57682d5059a 0xfac10f8a0f085e)) (q (w 0xd54496478780ba 0x1e1c59ec95f13f3 0x148437d87010a4e 0xd544a847878a5a) (w 0x9843c38b41923e 0x10bc2318b2515da 0x2954507852d0a42 0xfac013805d043e))))))) (q (q (q (q (q (q (w 0x2c843878b148f0f 0x22cc4e3855303ea 0xd54495830715e6 0x10bc23185d70832) (w 0x264c52a805d07d6 0x149c4d184d10a5a 0x9c29087871362 0x283c3c4878712ba)) (q (w 0x10bc231846114aa 0x87c29085270a5a 0x9c2eb805d07d6 0x1e262a9826c8f0f) (w 0x6fc34f88b3020a 0x268c4d8856d13ae 0x1adc1b586bb06ea 0xd6c4954a558b2a))) (q (q (w 0x7bc2a9870e964b 0x22ec496889b09a2 0x2d0e1ad891d123e 0x1b3c5a186d1037d) (w 0x29540cf8b250df6 0x52c0a284e70d26 0x91a367c34302f2 0x17242e6861b006a)) (q (w 0x5c4221892307e2 0x1c743e6883f0f46 0x246c494892d0976 0x1841ad891d123e) (w 0x186e37d8701063a 0x2af449485971259 0xd6c48e891f1236 0x1bec30d818103c6)))) (q (q (q (w 0x87c3678b250e02 0x186e1ad892c8b2f 0x1e22367c35b123d 0xd6c48e47898d3e) (w 0x2d0e1ad889a94ab 0x186c3678a550f12 0x3bc55d8b250df6 0x115c230821f0b2e)) (q (w 0x1741f58419085e 0x1e262a988b28b2f 0x3222cbc5210b2d 0x139c3494b478102) (w 0x63c0ca83cc9693 0x1e1c12e8596832b 0x9a2cbc5d7004e 0x149c2cb8b4b8a5a))) (q (q (w 0x14840134597804e 0x2d3e1a88914969b 0xf2c0448a190191 0x2240674a1990b2) (w 0x22fc50c889e96a3 0x78c0f781f503f6 0x87c1a889511406 0x129424e84a10832)) (q (w 0x1b7402e83eb085e 0x9c12c87010a4e 0x280e5a685970f0e 0x2d3a50cc3b114ad) (w 0x165c3c38a0306b6 0x2d4e1a8895e9407 0x280c2cb87870df6 0x2572501c0270a5a))))) (q (q (q (q (w 0x2a140144b5586a2 0x1e1a5abc4d10aa6 0x165e2cb8a0316aa 0x1a641c281ef0d69) (w 0x280e3a383268f0f 0x86c47783f90451 0x1efc147860d0986 0x20b43f1876f1006)) (q (w 0x190c3168809101e 0xe040f683bb0922 0x1b842f6846d0552 0x1b1c2cf859b0dca) (w 0x1f943fb88430d86 0x1f4441f8829105e 0x1a6435085090f9a 0x1ad2236c5810d52))) (q (q (w 0x1efe34c838f03ce 0x2d22401c5ff0d85 0x29ac561818f067e 0x1b3a5a4c3eb03fa) (w 0x1b3e013825d0a42 0x1b3c290835112a1 0x2d6601385790d9f 0x12845adc52d085d)) (q (w 0x18b410d89fc96bb 0xc8424882c90d0a 0x17b415486430702 0x1b1c2cd86e113c2) (w 0x1f9442188250d86 0x20fc41487ef105e 0x9b43e687d10faa 0x1a6435084d10e3a)))) (q (q (q (w 0x2d6a136c5510d52 0x1b3a1c0c4a10a42 0x9c20c8b5904da 0x7d435a46438b2e) (w 0x2d244538559071e 0x118425084a50d12 0x231c290852d085e 0x175c02e83eb0a4e)) (q (w 0x1a6436080270b2a 0xd444a746898b2e 0x1aa401386890a4e 0x9a344c6430b2e) (w 0x14844cb46cf8a4e 0x1a242bc86cf0fab 0x2b8a321c0270c86 0x210c52e431b8636))) (q (q (w 0x15e428487d11052 0x5344a789970d46 0x1aa420c88c70296 0xdcc34946898256) (w 0xdb427b437586ea 0x139c18d837503ba 0x15e4136431b8286 0x23240a5831a86db)) (q (w 0x10bc23084a506da 0x1a24290852d02f2 0xfac20c821f0d9e 0x1b0401385d700ba) (w 0xc6e321831d0b2e 0x1741f5851716b9 0x233c0a68b5a86db 0x190c1b6831b08c6)))))) (q (q (q (q (q (w 0x536013805d07d6 0xc6e1f5846316b5 0xd444a8826d129d 0x165c01384190a4e) (w 0x1b121b6c14d0b02 0xa3c3168607071a 0xeec1da88090eea 0x1b844f0882d0fc6)) (q (w 0x20bc42187b10f6e 0x151c41f882908aa 0x11b43e687d10aaa 0x1a8435486990a12) (w 0x9b44778965133a 0x12d42cd438d8b02 0x209c3d984550aaa 0x7c010800b0e22))) (q (q (w 0xea426784d70366 0x1b9442188290fa2 0x160435486c10762 0x23bc4b2899d0d42) (w 0x6ce09c81350256 0x1fbc42383b113c1 0x261c1c681b30fda 0x87c350826d123a)) (q (w 0x16042cb85d70832 0x149c12e831b029a 0x14b4217848d08c2 0x1741f5802706da) (w 0x265c2a887868367 0x1aa401385270366 0x14840a685810b2e 0x97430d414d804e)))) (q (q (q (w 0x167c3398a4e8367 0x15ec0f7878704db 0x5340d98b528637 0x1064268831a829b) (w 0x29fa0d9c5970aa2 0x1f9c18dc5a50976 0xe140f78aaf1066 0x9c2eb81b3135e)) (q (w 0x165c2a8814d0dfa 0xc6e2a8831a8367 0x2d1a1b6c2d7018d 0x2b7c208838d8136) (w 0x115c24e84a51352 0x10c425d842f02e2 0x7ec454886314fe 0x1f9c18d81e303ea))) (q (q (w 0xe1455788330f4a 0xfac20c89ad135e 0x154427486c100ba 0xeee1b4839e8637) (w 0x3340e181bd055a 0x60418c847888db 0xb34062829d0e2e 0xefc37c4319843e)) (q (w 0x87c14c86bb04ce 0x23340d888ba88f3 0x11e41cf81bf031e 0x172418c80cf0112) (w 0x1044236809f0c46 0x87c55d838d003e 0x1bf434c831d0d82 0x2d0a0d8c43109d2))))) (q (q (q (q (w 0xabc59d43198112 0xc6406780c9059a 0x87c0d882af912a 0xc660fa81e30aa2) (w 0x7a236c6bb1625 0x6040c7861b810a 0x1a261a888588c87 0x52c34446cf878e)) (q (w 0xc6442786cf03be 0x128424e84a50ada 0x10bc231845708c2 0x165402e83eb0862) (w 0x7ec0f184e90d82 0x2ce16b80b28633 0x7ec013852d10bd 0x285c0c781d88d13))) (q (q (w 0x1274252838d003e 0x231445286cf8942 0xc643448b4b085e 0x176402e83eb043e) (w 0x175c013814d0366 0xc660fa81e30b2e 0x2d6c344c3eb0d9d 0x22c446888690d9f)) (q (w 0x78c0fa81fb0632 0x9c02e83eb043e 0xc660d9814d0dfa 0x231444a84bb16ad) (w 0x1c46101820711a2 0x32425d80891251 0xd441ad8093160a 0x1f144148753035e)))) (q (q (q (w 0x1544014810516ae 0x23423a9c38509a2 0x23123bac8b10d12 0xfac10f86890362) (w 0x128422b846300ba 0x1dd415784a5093a 0x12942b687110ea6 0x115c23084a1093a)) (q (w 0x87c5a5842f08c6 0x16542ec805d07d6 0xc6c2a884e90d82 0x9c0a686fd0366) (w 0x6c618c85970bae 0xe8c43382f107b9 0x1a9c1f886f90b92 0x1b3436384ef0bfa))) (q (q (w 0x20cc3c988390f86 0x16943f687e70fde 0x6ce2a884bb1642 0x6cc1a8835b1609) (w 0x1a642ec85d70832 0x27120d9c597070a 0x17f41f883f90b92 0x20e43e186cd09de)) (q (w 0x1fb43f387ef1066 0x21a44c884bd0b4a 0xfac21784a10366 0x154434c85d700ba) (w 0x256a0d9c597070a 0x14b40d942af86a2 0xc6c26883190362 0x9c2cb814d0dfa)))))))) (q (q (q (q (q (w 0x2aec321414d8bae 0xfac2528b5a8363 0x97452a41b380ba 0xd440138527129e) (w 0x12ec468414d829a 0x14840a64319918a 0x1a9c30c414d804e 0x1f9c2b888330df2)) (q (w 0x13040fd85a50e36 0x24ba18dc4d10aa2 0x964130891306aa 0x1b3c42b456d829a) (w 0x7d40fd88bd113a 0xfac10f81e303de 0x87c367461980ba 0x672321c05d07d6))) (q (q (w 0x11b40ef81dd0286 0x2d6c23084a1094a 0x77602e83eb0c86 0x772321c8391005) (w 0xc6c42b41dd8406 0x22f40cb894703ba 0x24dc30c871b0af6 0x77649c84190a4e)) (q (w 0x227453581fd0361 0xf74286838b0256 0x1fbc41f87930f9a 0x13042d287ed0fca) (w 0xad406341b185e2 0x80c17d80890502 0x6cc35281b110ae 0xf1c14e892f04ce)))) (q (q (q (w 0x22f40ee846d0746 0x186438d85710af6 0x251c37e89430ada 0xfac20c821f032e) (w 0x25042ec85d700ba 0x24dc26885970aa2 0x2d3449c80270a4e 0x1904383414d829a)) (q (w 0xe820d8c6c10b2a 0x2b9423c81b38566 0x87c094825d140a 0x17642eb805d07d6) (w 0xa04189861a83bb 0xd544a7431b8662 0x11b612c8261123a 0x20e44cd86951559))) (q (q (w 0x1fb413387ef15e6 0x12ec38385a503ba 0x283c2ca85d70c82 0x7d42ac83790942) (w 0x261c2368b11114e 0x10bc23185970d82 0x1745a683eb0a5a 0x9c293821f029a)) (q (w 0x268457f8abe88f3 0x229c2ac81f508f2 0x106410f846d1622 0x10bc24684630b2e) (w 0x2d344cb805d07d6 0x14b429388ef133a 0x2ac2236c027029a 0x99c11f82cd05aa))))) (q (q (q (q (w 0xcbc189830f003e 0x8fe10f8277066a 0x1f1427784d11681 0x173441a83f11052) (w 0x19ac2fe86250d9a 0x1a2c19486f90e0e 0xca634b83790d82 0x29fc4d789eb1351)) (q (w 0xc642d244798d2e 0x4ac0c081e303fa 0x1a9429d850d0af6 0x11e426884ef14b6) (w 0x20a43e787e70f8a 0x1b1c41888351066 0xd412286a70dda 0x1b0400f84e70d26))) (q (q (w 0x1a5c2a8852d0a4e 0xc665078331044a 0x65c4af8a1b11a9 0x25444ff88c888f3) (w 0x1f3c42084791366 0x3ac073883303c2 0x1afc36686931062 0x2b7c2e486fd0bfa)) (q (w 0xc6400784110496 0x9841d083290662 0xa6416682d504b2 0x149c2eb84190522) (w 0x15441bc84a508c2 0x127411f846d0d2e 0x10bc23184570942 0x87c5078b4d0a5a)))) (w 0x1654360814d004e 0x165c1f5805d0bb2 0x633 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(19,109412615389281),(20,12544222866021097578525),(49,14020097521899197399100),(72,1445708812874547232),(76,76170960743396705706516616),(82,579411253420310408026666483860),(89,927833342124089478),(95,107598678076773038304157764),(96,67102393548584484380786833),(97,3121495),(109,11806479191215616294941),(140,689132662241525788),(148,70729318608414654845919366),(166,109413487927393),(168,689133764974657566),(183,63473212966842433723160152819062112290),(184,99136086627470547662479430),(198,1270082716897075218),(202,9371806272641328963731),(203,4686035998007800537158),(216,139646366261345),(217,1135011022429790364),(218,75867068865325044331724948),(238,5172638441441327487906575306514580),(260,725165861937872926),(276,881448370546643275763792912425),(287,23021304895181864430952235041304378002005038366854),(292,139103522766948),(310,304562569583731467240044281888),(311,3514711),(315,58639839042325681924112518),(339,1032477055597741123325957677124),(343,131953610063925),(351,3350787),(383,8633913990596103823522),(387,70729318599400858521411718),(396,109413152383073),(397,3935235650601617171125287347454086),(434,103366241001619),(438,53199193175658590463164552),(442,124258908332187),(448,1004412131330957446),(454,62870046285213568009879685),(458,9335106447525364908189),(468,12618144956902162448454),(477,1135011022027194523),(485,628940642055360348704992313486),(488,12987016787982039982112),(507,1932097572764778528),(543,1715924790516776992),(549,3186971),(558,3481969),(564,292183169190877664491053039648),(566,896320240903528532),(570,841870561787042513105321631826),(574,13023973340269748404286),(579,7010447377619986317336),(581,7748447747163028619411),(587,945889557857612051978509737999),(612,480376049576404616646526214168),(614,38387896309796549140152351),(623,1126024165952250003),(629,1126024165750956215),(632,1531274456545656852),(635,1017928977325973682),(636,100066833661976),(642,1535780805556273184),(644,1540282755446259734),(647,309521886338974379358221385748),(649,3023201),(666,3449173),(668,15973376166),(669,12617996332616766767159),(672,8633891476446593253538),(708,8855464076159572877366),(711,12987016787981905764384),(715,109412615159905),(716,10367592637564782788628),(783,8633900483645847994530),(801,129359674934286682879205468),(819,12215287833),(858,309521886338924840862301519904),(862,1139511323186667653),(879,1544788004811014176),(900,14351864145614343290884),(901,138549740404761),(903,38386973855493775927328800),(905,14647012050793696116740),(907,1148555905367113890),(908,3514697),(910,12618144956902162473030),(911,3547417),(912,3498365),(913,3547447),(914,6715326459403781218327),(916,12987016787982039646225),(919,102762974766782726070222921),(920,810733700538114069),(924,1585381974309830688),(925,3252503),(926,3350807),(929,3121493),(930,29319919505397767626555414),(931,11400650838089163833364),(936,3416349),(948,309521886338974382107604516944),(949,15532680978203457241108),(952,14610298719827390726178),(955,15089914065743839068194),(959,3416373),(960,14020376745076497219676),(962,8855464086055177527368),(964,9297861642867715055701),(968,8855193828844775448616),(980,3481929),(981,1017933926738911410),(991,309521885637935054160327335965),(1002,116558500905044),(1004,8412670170696942895269),(1020,125352782299236),(1025,114852565098911132782731356),(1036,279807093712985204193264795680),(1039,124826092412252981700476978),(1121,711649014467035166),(1196,1031448573777313925),(1260,99136086640987943144570948),(1261,99517413433477),(1262,104465887043734),(1263,846776247090651269),(1264,14093884498194169839678),(1265,14093884498192558907423),(1266,12618104422856248696854),(1267,6383316631413488566420),(1268,940937193163764747767149928516),(1269,309520072839532967774810349604),(1270,1720444882952806462),(1271,3416421),(1272,3023205),(1273,887303694256808068),(1274,8412616116498780954676),(1275,3383639),(1276,139649252048951),(1277,100065759109144),(1279,14093884498192760234015),(1280,3416445),(1281,2535588430354003079091302705692692),(1282,100617461989524),(1283,309521886338974382107604516896),(1284,309521886338942856910212800544),(1285,1076473570304057478),(1286,12544308438262644121620),(1287,7158151941202570813574),(1288,3383679),(1289,3137917),(1290,314474553190408551085338230815),(1292,314466089897960451398019842079),(1294,3121521),(1295,2535603292889062664220725840937040),(1296,107598936367221066481573924),(1297,1031423831812915336),(1298,98961684234292),(1299,10268344392),(1300,5637734424),(1301,10268442696),(1302,6443040792),(1303,2810197),(1304,11843372709053876371516),(1305,277332120402534598015944507438),(1306,1585320401323032593),(1307,3137889),(1308,1724931989905735712),(1309,1148518521434792086),(1310,1148518521636118678),(1311,107598678058756989319151652),(1312,1148518522240098454),(1313,3416405),(1314,2892117),(1315,1967626492090101650069814245589012),(1316,14093884494345342271571),(1317,2892119),(1318,12654903335411828523040),(1320,124258102993065),(1321,3514721),(1322,116559507521589),(1323,29319919473862673959354400),(1324,103366375415956),(1325,8412616117598292582454),(1326,14093884496544902398007),(1327,7305671843998910709895),(1328,118476722705714804257079302),(1329,2793801),(1330,8633913993345218420898),(1331,114852565098911131373248581),(1332,98966314745908),(1333,67101249760377172994998414),(1334,9335178522163913654413),(1335,3137905),(1336,107598936367218867256721444),(1337,1031423832282701960),(1338,1855536379099480096),(1339,2150158270771006118241827568320546),(1340,103366240927891),(1341,117110606307475),(1342,7859186773244654035078),(1343,10268360776),(1344,2924885),(1345,2353017036080758018233946767392788),(1346,1535780805421957152),(1347,130855172759721),(1348,1139510223473713300),(1349,1139527815861256349),(1350,855784546259771542),(1351,77077654936947251777732770),(1352,1085498367919128657),(1353,287231408959917638049996210196),(1354,3514709),(1355,11342733448),(1356,14093884494344268505150),(1357,116010759012502),(1358,8633932011042128584854),(1359,14905446625006743552034),(1360,96768365756551),(1361,945889557857612051978509598742),(1362,1139511323186667668),(1363,7158160948401825570948),(1364,76772766979742599463551030),(1365,3432829),(1367,1025082664732872558249262096444),(1369,1715941285405900855),(1370,14130768977492932657212),(1371,29319661219450038192955414),(1372,140204644991088),(1374,9371909852130196578344),(1376,99136086609449551411879961),(1377,5152286701149998147341654684778638),(1378,1031448573777617060),(1379,103366375415972),(1380,711652310518079512),(1381,3449175),(1382,3137879),(1383,3449161),(1384,2892105),(1385,13023869734385554604040),(1386,257520848090832965900962103304),(1387,6641476438213530296372),(1388,98967321215001),(1389,2150098843603384418178676142686212),(1390,1139536614974398628),(1391,76171182126845240645615812),(1392,76171182140358786830114952),(1395,9335106447525834768546),(1396,70730499321633662043480214),(1397,14020592917858611003484),(1398,626468388717354948293882445958),(1399,98966247497752),(1400,2150158270771006118228631549427716),(1401,5111746645277948560935282269397161),(1402,309521886338924839761984585760),(1403,14093884494344268267571),(1404,1481737609893511200),(1405,139649252048921),(1406,17113776240),(1408,14056941452306693111828),(1409,4612222006162847604756),(1411,139649184940057),(1412,107598936367221066481573956),(1413,8855464037675323433001),(1414,14610298737421724516418),(1415,7221003339064120070191109869559876),(1416,8633927506343123763357),(1418,8456732784),(1419,14020088509750529646652),(1420,126035128903311658865688636),(1421,109962437656601),(1422,138550679928857),(1423,1135000026038108185),(1424,279804977834523939713378205728),(1425,1139536614974136484),(1426,138549740404789),(1427,287231408701640696420439924756),(1428,2924873),(1429,8855139778500810186773),(1430,846776247694696581),(1431,815249400700117140),(1432,6863008549520194945179),(1433,900799097895395409),(1434,12215189529),(1435,102762974748764479068676164),(1436,1540314091997552710),(1438,139650191917182),(1439,117659019165721),(1442,6198808623640834908200),(1443,62870046267194771252543621),(1446,118210856018017),(1447,100066832850984),(1448,62870636635070971071570062),(1449,139650191573045),(1450,138550679928885),(1451,29319661241973535297241117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1524031,get4 s1524031 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1524031 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292194c30116a1 0x80c19482670296 0x160425e88c910c6 0x7d43f3859f0b4a) (w 0x29fc55788a91066 0x1bf42a8821f1366 0x2a7407384e68653 0xa741b583670d26)) (q (w 0x87c1878a050566 0x21b223cc5d707d6 0x4ac25e83cb0406 0x1f3c3f3850d0b4a) (w 0x13bc46a87c31066 0x272423483f90af6 0x22d40fa895f0d4a 0xca42688197132a))) (q (q (w 0x1a5c2a8852d0dfa 0xacc156831a8653 0x1c1c37c8367053a 0x99c57981b50652) (w 0x11b418c8b1108f2 0x1274252823f06f2 0x118c22b84610942 0x534507852d085e)) (q (w 0x106410f8b4d0a4e 0x17642eb805d07d6 0x165c36080270b2a 0x173424085ca804f) (w 0x2c1c2958892829b 0x13ba0dac027137e 0xfe411fc6cd0e86 0x13444da85ff0633)))) (q (q (q (w 0xde44d38af30abe 0x14b451588ab0d2e 0xc1c4cc82770a42 0x221c49d8527141e) (w 0x9744a9835706a2 0x175c02e83eb043e 0x26f44dc86fd1376 0x6d437f80270df6)) (q (w 0x283c1c081dc84ef 0xd54443893b12a6 0x9dc490835f06b6 0x1bec02e83eb043e) (w 0x6d437f80271372 0x161c1d886e4836b 0x9de0a5834883bb 0x2834183c7430d8d))) (q (q (w 0x1a641c781050abe 0xca616b80b48637 0xe0621484230a5d 0x11b600d801702c5) (w 0x13ca23cc0fb113d 0x61c53b456d8abe 0x29bc32d4185830a 0xf3414a8302830f)) (q (w 0xa541e64597859e 0x16c42ef45d78522 0x3c00681628c33 0xc4c18781648c37) (w 0x93412582b3065e 0x1122126c61b08da 0x9a459a468994c6 0x1bb655587fa8d9f))))) (q (q (q (q (w 0xe82388c5c30d8a 0x47c563871b86ce 0x2cb45634753807a 0x28bc2794775861e) (w 0x16640b9478793ca 0x1ece34d84f48b33 0x1f0e2d8824115d1 0xe4c1cc82610539)) (q (w 0x1f1658086c68733 0x1a5c35487ed8abe 0xcb2467c0fb1063 0xa5614a83110496) (w 0x250602d805d0695 0x11124fec4a30c7d 0x16c42ee4a0f9652 0x205e4148816942f))) (q (q (w 0x278a50dc8130cb5 0x20a43fd49e38b0e 0x28ae54085ba8ff7 0x10c426889f509e9) (w 0x298e2ff86c4949f 0x1c42540c0ef1061 0x234a388c3f90bfe 0x2aae4d889d70b0e)) (q (w 0x1b2e2e186ed0d95 0x142c128812b0695 0x20a43b287d104e2 0x1d9641e8843107e) (w 0x6ca3fec81b0ff9 0x6ce198832f06ce 0x1e9a40dc1170669 0x9841a347a7902e)))) (q (q (q (w 0x2ab60c88376902f 0x176a557cacd13c9 0x3744ee4ab18c4e 0x29961678a649577) (w 0x4ec2c38aaf13c5 0x1442ef49e38d4a 0x54c4b58aa6955f 0x1b0c50e865c954f)) (q (w 0x2ad61bc8ab4943b 0xcc255fc68f0659 0xafc0054ae38d1e 0x2b96132834a857f) (w 0xf32574c6a103b9 0xec450a4af386ce 0x2a3e1e28a8e942b 0xc1a57fc2450661))) (q (q (w 0x6940e343078d52 0x1f043ac84f509de 0x1f343e8883f1052 0x1a6c26883f90a16) (w 0x1f3616c83468eb3 0xc3c4ee82d50695 0x2bce4ee8af31603 0x1a4a582cb2f0661)) (q (w 0x1a5c50a4b0786d6 0x1e52589c38b0abe 0xe8c1a347958f2e 0xd3416b81de965b) (w 0x12fc32e42d78786 0x2cee54789dc965f 0x7745a0cacd0a15 0x1a843548b438b0e)))))) (q (q (q (q (q (w 0xc0e15583029693 0xcbc58080a515e5 0x13444674b4b861e 0x13c02a80c6919f) (w 0x5a400a8164969b 0x5a6382888e82cb 0x2d461af852b05de 0xd1a5acc3c5102d)) (q (w 0xf0c40b4b5b80b2 0x1c4634b871096bb 0x22444378a811609 0xf0c5738b11053a) (w 0xde4187888d06ce 0x5540ad801e9503 0x2d86294888096bf 0x27945b1c5231105))) (q (q (w 0x161c3508af30256 0x13d25b2c89310e2 0x1a5c2838765086e 0x20f441f87c109a2) (w 0x1d9642188290fa2 0x48443781e501b5 0x89407787651106 0x1f445b28ac7065e)) (q (w 0x210c41f88290f1a 0xec42c381dd107a 0x1aa4350830f10e2 0x1c4444440db9126) (w 0x3bc5028aff044a 0x2d7c094886f1062 0x2a04243834702b6 0x223443f831d09a2)))) (q (q (q (w 0xde4354887b061e 0x121e1128a048253 0x4a6449812916c5 0x29f426487111105) (w 0xa74120888904ca 0x2c044ee834b077a 0x2b1c1978b5f044a 0x17ac06d81290eea)) (q (w 0x224444786a916c2 0x1bfc38187051126 0x21ec187888d10fe 0x2d441af852b06aa) (w 0x4a60f283dc81b7 0xd7c06d851d1109 0x14ac43a40db8a56 0x2ac206dc0db06be))) (q (q (w 0x13443c347658832 0x17fc51883dc8f0f 0x1f2439086cc8fa3 0x1f2635487108e43) (w 0x250a3adc7970eb5 0xd7c43c483d8e0a 0xd6c06d852b1463 0x77635481dc81b7)) (q (w 0x29f64ae838b113d 0x2a064c9838b1149 0xc3c558c14b1481 0x234c09d895c96a3) (w 0x264c1fc89c696bf 0x2d8e2c389e096c3 0xad601c82b50495 0x27ca505c4a91415))))) (q (q (q (q (w 0x15419449f38076 0x2ce02a80b28653 0x1afa15ac21d0569 0xfac21745fb8bf6) (w 0x139e1f684e6885f 0x104220bc3e9082d 0xfa4209441187d2 0x10561f484148827)) (q (w 0x18fa133c21f04cd 0x17d4310463f8bee 0x188e2fa86228c43 0x92a312c5f50c49) (w 0x874123424b843a 0x93e10e824e848f 0x2cc235fc3e90fb1 0x87453247d986e6))) (q (q (w 0x27f62fb89fc94cb 0x183a308c5ed0c21 0x17b4306460f8bda 0x85e10b82528c1b) (w 0x1082129c3e10805 0xf8c20f440387c6 0x8c610a8230883f 0x18b2210c5ef0c5d)) (q (w 0x17c42d7462d8bde 0x18be03f8aa08b5f 0xe32554c9111551 0x1a8c52e438d840e) (w 0x8a634e822894bb 0x7722b6c6970ad9 0x1a845b141dd8d42 0x17d62fa8ae08d3b)))) (q (q (q (w 0x1f2214ac29b0529 0x1a5450447c98bca 0x27ae34a89ea9413 0x1efa24bc585092d) (w 0x1a5c28747bf8ab2 0x1b2e34a86ca8a1f 0x1f42388c5e50e21 0x2c0405247d18d2a)) (q (w 0x132643f84c8814b 0x2a38ac7150015 0x1db4147400b8e1a 0x1db63b7828e8e1b) (w 0x1152147c773051d 0x1ec422a476f8f5e 0x1ebe3da84548ee7 0x11523d8c7b708a9))) (q (q (w 0x1eec24d44558f72 0x1ed63ee85368937 0x16ba29bc7db0a6d 0x1fd42d747b78fe6) (w 0x1ee641086848b5f 0x1a123ddc8230d09 0x20fc3ab4685904a 0x126e41f849a8eaf)) (q (w 0x1eea3dcc8330f71 0x1fbc3da47bb9052 0x1d563cb87548f6b 0x1dba386c82b0e19) (w 0x20b4005476f9056 0x1db6416876c8017 0x1cd23b9c82d0ee5 0x209c3ae4735904e))))))) (q (q (q (q (q (q (w 0x1d8641387608ebb 0x1e7a3cbc8270f35 0x209c3db479b904e 0xa3e406828e8f3f) (w 0x1d323d7c80d0f5d 0x1f8c38a474d8fc6 0x1ec63f187b08e2b 0x1d7a396c78b0e59)) (q (w 0x1e2c3a7475f8f16 0x1d8e3c587628e9f 0x7a3bdc78b0ef5 0xfb400f445f88be) (w 0xfa61f4801e87db 0x7a3c5c8e5003d 0xf7c00f47b792f2 0xfae1f5801e87bf))) (q (q (w 0x7a1f7c3ef003d 0x119400f445988b2 0x1f6e48c801e88cb 0x7a3eec973003d) (w 0x259c00f47e392c6 0x1fce4c0801e8fdf 0x7a3fac985003d 0x25ac00f480d92fa)) (q (w 0x208e4a5801e9043 0x7a412c87f003d 0x24cc00f482792de 0x20ae42e801e9053) (w 0x119a00fc8a3003d 0x23a4233401d803a 0x4e0098466905b 0x20b200cc01908cd)))) (q (q (q (w 0x8843ec4467920a 0x1e2e109878a8fb3 0xf7a3dbc9030f6d 0x88c1f743df91ce) (w 0x16be10d85ae87df 0x1f6a3cfc21b0f3d 0x23f43ee47db91b2 0x1f8e47687e28fbb)) (q (w 0x1fca3f7c8f10fdd 0x24443fa47f3921a 0x2036484880c8feb 0x208a410c8f51041) (w 0x21d4412482391c2 0x209e47c8826904b 0x20aa414c8dd1051 0x226400f482b90a6))) (q (q (w 0x20b654e834c803f 0x133224bc6a1092d 0x21d426444cd83de 0x2c1401a824a8993) (w 0x5141f448338662 0x1a54531483f829e 0x21760d9834690a7 0x172c18886170741)) (q (w 0x8ec57183350662 0x2266167830490ff 0x18bc13e82ab049d 0xe8419748a384be) (w 0x239634586bb160a 0x23a611d83130661 0x2cba482ca8f0691 0x29da48cc2f10bfe))))) (q (q (q (q (w 0x16fc2f682a308e2 0x107438949338b7a 0x252e285850909b2 0x258e4e483f91329) (w 0xc3c4b3c2390661 0xe141c5889c92d7 0x2a6c12d83ec92df 0x53c0a2882892e7)) (q (w 0x2644178885e92f3 0x26063fe85bc92fb 0x31a4c2c1f90b1d 0xcb2531c2cf05b6) (w 0xa541888a9d807a 0xcd415a81c2852b 0x16f433d86c295c3 0x2cbe34a89ef1402))) (q (q (w 0x2bc626a84d315e1 0x2a4a598c4bb0891 0x11225b1c55301f6 0x8942df4af995f2) (w 0x13bc0778b0e96cb 0x290c4f7869b09e2 0x2d9e2b88518961f 0xa561888295065d)) (q (w 0x115254cc5751531 0x1fba5b4c4b10972 0xc445564b6b8222 0x138c0ab80ec955b) (w 0x55e088818f0626 0x18463d888050c21 0x15d454c8a370b3d 0x15d42cf48058a8a)))) (q (q (q (w 0x27b42794b6d8a8a 0x1f9c3f28a431422 0x189c32d4b6f8b3e 0x2dce24180a896e3) (w 0x2dd61dc85810dd1 0x3423d3c7a70891 0x153c53b4b778136 0x1b942cd86290d62)) (q (w 0x19525bcca990dd2 0x27c0634b7b8bfa 0x12e42d24b7d815a 0xed61da86e48973) (w 0x85410d85bd11f5 0x25fc2ff85ba96ff 0x2e061f083e712e2 0x27325c1c5510b49))) (q (q (w 0x2e162f685f30d8a 0x268c4cd86a910a5 0x17fc2a88b2e970f 0x2e2e2f986c29713) (w 0x1b8a5c6c6ad0d8d 0x13ba161c2c3058e 0x183a5c7c3e507c2 0x183e2f6876f1002)) (q (w 0x130e261876f0f79 0x16f239ec73d08a9 0x27441cc47bd8be2 0xb645734399843e) (w 0x2e2a4e8c21f0bee 0xdfc5c64b8b8bda 0x2e460c581c8971b 0x1f8407980f10ac5)))))) (q (q (q (q (q (w 0x3c658687af0e26 0x17ce2f985ef0dc1 0x71a239c4730b75 0x12443704b938316) (w 0x1ef25cac57d0b46 0x1041f447bd8bda 0x7400c87dc972f 0x18c42f04b998026)) (q (w 0x2e5e10e8b969737 0x18b25cec15f069d 0x17c42dd4b9f9016 0x1ac43714ba18bda) (w 0x2e96408862c9747 0x2e9e201879b1619 0x177256dc38915b5 0x20825d4c63504c2))) (q (q (w 0x26b400e80130032 0x168c5688448935b 0x2eae31686e695a3 0x2eaa569cad30b49) (w 0x29dc40483a50d62 0x134c2774bab8ee6 0x1ba433986e6975b 0x1ba61fe84448dcf)) (q (w 0x2a7a5d7c6ed0b75 0x189c3704bb1876e 0x2ed61b582949767 0x280427785b90d85) (w 0x92c56345b99486 0x92a5dbc6bd0736 0x17825dccac70eea 0x2ef628a8bbb8c6a)))) (q (q (q (w 0x89c1c4860b0d95 0x1b2e35486b4844f 0x175c5dc4bbf8b02 0x1772579c9dd15e6) (w 0x15d45864bc18d0e 0x290c27a45758afa 0x2f1635186e29787 0x2c2a5e3c15f1481)) (q (w 0x17fc32e4b0b8bd6 0x2f2e25186f89793 0x2dba5e6c5510b3d 0x15642cf4bcf8aa2) (w 0x88410e832c97a3 0x2f563ce840297a7 0x2f5e28c868d0bbd 0x2c3e58783791631))) (q (q (w 0x1a6c2a885ff054d 0x484091801e854f 0xb641334bd98226 0x13ca5edc5df0bb6) (w 0x2f7e2cf8bdd948a 0x2814563839b0249 0x2a7654e832e97c3 0x28de2cf8a370dc1)) (q (w 0x2f1a5f1c6a90dc1 0x2c441974bc7861e 0x127c31f4be58242 0x2fa62a889ea97cf) (w 0x1a541fa86090b75 0x2fb63ae823097d7 0x1d863b88761042d 0x13ba201c4030881))))) (q (q (q (q (w 0x27a25f7c7ff152a 0x290c34a860907fe 0x106422049e99402 0xf84220896097e3) (w 0x1a545874bf387c6 0x2fd612a8346961f 0x13c25fbc5fd0d99 0x17725fcc40101fa)) (q (w 0x1b742ed81b5836a 0x2ff61c286c497f7 0x16c2508517085d 0x2ffe071819e8a2f) (w 0x168a600c57b1175 0x2a2601c1f7097a 0xc606680cf0062 0x2d3a602c117065d))) (q (q (w 0xf5c32b4b4f8786 0x248a1ebc5ff10a6 0x173e2fe85ff0b9e 0x12fe25f87a71231) (w 0x2aba3d3c5fd0ba1 0x292c285404f809e 0x12f43a24aaf8b3e 0x30260778326980f)) (q (w 0x1f6a600cc01123d 0x1bf43c84c0b80ee 0x28043c8c92d0d9a 0x167c35a87e70d52) (w 0x142c19c86e4981b 0x303e35289f71422 0x2062608c4c10cb9 0x24a2609c2f10982)))) (q (q (q (w 0x12ec2664c158dfa 0x306608787da982f 0x306e32d85130b49 0xcd42e5837917ed) (w 0x46c57f82450d1e 0x50c0a38c0097ef 0x1a4c2e2824a828f 0x2aba2e2c331160a)) (q (w 0x10642ed4c018cfa 0x307e57185cc983b 0x94a610c4ab08a5 0x1b323ccc7090f32) (w 0x2c14125443f887e 0x2d4445d4c238662 0x309648f8abd0af6 0x125431586b114ed))) (q (q (w 0x284428386e70dca 0x19bc3724c2793ee 0x30ae293891c9853 0x172a26fc5b109bd) (w 0x247a616c6170482 0x30c63528c2f8a42 0x30625b3c4cf16cd 0x7d45ab4c198eea)) (q (w 0x43408a87da96af 0x30644898b571136 0x22ec0f785a29833 0x12a44238a6b14a6) (w 0x176c313863f0dce 0x24b40ca80ed0d1a 0x20442a40ed8746 0x6560f181fb0302)))))))) (q (q (q (q (q (q (q (w 0x30ce27a83250b7d 0x16c449183f90bca 0x1b9c33d86270bb6 0x290c4f78a110dca) (w 0x6542d187e70fca 0x2d5c44d80ed0fb6 0x306419789130d3e 0xe8c16a802704ca)) (q (w 0x134455e83490696 0x24b43508527123a 0x24a425d8521123e 0x14ac490852d1236) (w 0x27dc0f78a7481db 0x4ac0a5850b1176 0x22ec0fe81de986b 0x1b9c31f83b10952))) (q (q (w 0x177c313833f05b2 0x284438e84190bb6 0x226c347892d13ee 0x12ec187891316ae) (w 0x9c2ee433f9252 0x19643138c378bb6 0xf6c2a186db0bfa 0x1f9440985a30b36)) (q (w 0x3b4345868f067e 0x24742688abd186a 0x1bec49686a10a4e 0x24a425d8521123e) (w 0x2484296891b0e02 0x302c0c040ed8a56 0x226c42a8117032a 0x6560f181f503f6)))) (q (q (q (w 0x284429d87650dcd 0x6542d187e513ee 0xcfe1d5868f0626 0x1d963f2866f181d) (w 0x6542a985a316de 0x3bc08b810f1136 0x14ac490833f065e 0xd4448983ab09a2)) (q (w 0x302e31385dc867f 0x211c19e86e704a2 0x9bc184868f0e46 0x5dc285832f0fae) (w 0xeac489833f0256 0x12ec35084d106a2 0x14ac490852d1236 0xa441e1882c867f))) (q (q (w 0x30dc253863f0b26 0x290c4f78c328b27 0x78c0c04c338d36 0x1f9c22485a300c2) (w 0xcbc4898c330f4a 0x9941fc85e51832 0x16b42d8834b1246 0x30d407685930d1e)) (q (w 0x1a8425d833f122a 0x24b455e892909a2 0x1bec380891f123a 0x248449385210a4e) (w 0x3b6296891b0a56 0xcfe0f7857b0b45 0x30ca2c9c3c304ed 0x16c449183f90bca))))) (q (q (q (q (w 0x164c45d833f0fce 0x2d5c48a889b072a 0x3b446c892706a2 0x2484296891b0976) (w 0x164e2d6868f0a56 0x248a397c69b0e5d 0x1f9c521872f0b62 0x226c2a981f50b4a)) (q (w 0x3b42c989130736 0x2484296891b0976 0x1bec55e45938a56 0x106438e4c198a06) (w 0x18e416c85df125a 0x2b9c3f289f7186e 0xa40fa89130b4a 0x30e646c89270aa6))) (q (q (w 0x30d441682dd186d 0x246c25d89270d42 0x30d629589210a5a 0x30d461dc6fb1259) (w 0x244c60c8351122a 0x226c1cd8395073a 0x3b446c89271872 0x2484296891b0976)) (q (w 0x164e52185930a56 0xd4448a814b1059 0xe541ce8913169e 0x166c2a9889b0736) (w 0x22ec07688d9124e 0x12ec2c987e7067e 0x14ac490852d1236 0x3b629589211832)))) (q (q (q (w 0x3b42c9c7011251 0x134461540ed9856 0x172a076cc2f01da 0x27dc2854b4f8b62) (w 0x76c1e48b109833 0x43c189818f065e 0x78c0fa81951136 0x6020cac8d9124e)) (q (w 0x1f6c040c1150102 0x77c13286f91416 0x7f41a6868b062e 0x226c1e3814b1482) (w 0x22ec1a88b57122a 0x1bf449484bb0af6 0x149c48e8571157a 0x14b448d8521123e))) (q (q (w 0x17220efc52b1242 0x30be2fe8c2b8b62 0x1cbc36683f11246 0x1a5c5218a011632) (w 0x2bc16680c6986b 0x17945e440af84ce 0x2bc20c86191246 0x52428687db0136)) (q (w 0x2154095817b028e 0x7ec1ed81951136 0x20542d281e303ea 0x154426887cf0fce) (w 0x24a425d857b1176 0x24742b88abd0dfa 0x3b4495891f0a4e 0x2454618852d1236)))))) (q (q (q (q (q (w 0x14840ef8913184a 0xa72057c52b1242 0x29dc18882410582 0xfcc077832f066a) (w 0x2e341bc83891246 0x30d439784ef09e6 0x244c0578a431402 0x249c2bb857303be)) (q (w 0x2364492891711ae 0x134434b852d1236 0x24742a88521123e 0x24ac29589210a4e) (w 0x18e449640af81da 0x9044f08c37053a 0x1cbc48a89231862 0x2844347830f0622))) (q (q (w 0x1f9419783351486 0x226c2cf81170fce 0xde41e7838b07b2 0x154426888d9124e) (w 0x148448f8527123a 0x14b448d80ed1256 0x51e057852b1242 0x24b40cac6a113c1)) (q (w 0x12ec1e989290dfa 0x1f9c420859b0b3e 0x13440a381df986a 0x247c293891d0aa2) (w 0x246c076892b0a42 0x2bc29589210a5a 0x244c1c281de828f 0x13442a880af028e)))) (q (q (q (w 0x1484293891f123a 0x14b448d80ed1256 0x2f92057c52b1242 0x247444d80ed96b2) (w 0x249c2cf85510ab2 0x2cd418781f911b2 0x2bc43b835d1226 0x2e5c28041478fce)) (q (w 0x22ec267815502b6 0x1a843548ae90a16 0x4ac0a381df925a 0x281428d8b01123e) (w 0x156444d812117ca 0x2f3448e859f0a86 0x249c3e787e71082 0x2cd418781f911b2))) (q (q (w 0x2bc43b835d1226 0x99e16e87cc828f 0x9140aa815b0fb5 0x1a545a489231176) (w 0x19aa1edc12b0ce2 0x300c383885505f2 0x17f42ca85251236 0x24b435483db0d8a)) (q (w 0x28140a38a010d82 0x99c580832f06f2 0xc3c49388d917ca 0x247c2d184ab166a) (w 0x156444d81210a36 0x21dc0fc835d1226 0x12ec60a42f9815e 0x168c17c85251236))))) (q (q (q (q (w 0xbe6057887703f2 0xc3c49388d901d9 0x21dc59a835d1226 0x27dc50881df015e) (w 0x247c09582f90fca 0x2f94502851b1602 0x150c2ac889b0242 0x2cd418788d9124e)) (q (w 0x2bc43b835d1226 0x146c1ed891e81db 0x18c4968b01140a 0x2cd4187832f06f2) (w 0x2bc43b835d1226 0xf6c03141df925a 0x5841c58ac7123e 0x4843ed889b0742))) (q (q (w 0x24b40ef80dd0246 0x2c0414c82910d82 0x21dc1ae8913166a 0x48c3ed41df815e) (w 0x2d640ef42f981ba 0xd744898b35061e 0x51c50080af10ee 0x18c3c841df81da)) (q (w 0x48c57f89230d2a 0x23645f2889b0716 0x137a1edc927061e 0x2c14125829d06d6) (w 0xbe43ed8a05065e 0xf6c493830f11b2 0x51c50080ed03be 0x21dc59a835d1226)))) (q (q (q (w 0x31c42a42f9815e 0x5cc17080bd817a 0x1e5438f809307ba 0x167c07787f1035e) (w 0xd1c10683a30366 0x164029815b009a 0x7e42ca812b05f2 0x3b40a387510d82)) (q (w 0x77c5f2889b0716 0x249c59a830f11b2 0x2bc43b835d1226 0x5cc05b885485f3) (w 0x83409781cb169a 0xb844968a411176 0x1d6c50883dd032a 0x1fc43f287950e3e))) (q (q (w 0xe8c1a585950b3e 0x28041ed81130fb6 0x6cc07781af0126 0x7e436082f913ba) (w 0x77c5f2889b0716 0x249c59a830f11b2 0x2bc43b835d1226 0x2de0a3875101da)) (q (w 0x2de05b851b123d 0x244c076c30f15c9 0x2bc43b8b3506ba 0x3bc5828a8e83bf) (w 0xe8c34e84f3125a 0x247c1a388bb09a2 0x77c0b0805902b6 0x2cd418788d9124e))))))) (q (q (q (q (q (q (w 0x51c521835d1226 0x1f9450885510d2e 0x7e405b891d179a 0x248a0efc0af10ee) (w 0x5643ed8aff181a 0x1b1c33989e5123e 0x2cd4187832f06f2 0x51c500835d1226)) (q (w 0x1f944fb85510d2e 0x7e405b891d179a 0x4ac0ef80af10ee 0x19f43c0877485f3) (w 0x3bc06e84f30fb6 0xd744898b3505f2 0x21dc0a38a011486 0x24742a88697015e))) (q (q (w 0x1f6a17cc1df016e 0x1dd41edc89b0222 0x19f436383790716 0x137e34b80ef09e6) (w 0x137c1978b110365 0x77c17c89dd1602 0x280405b891d0aa2 0x249c36081471486)) (q (w 0x244c59a830f11b2 0x2de057887706ba 0xb3c1ee820d0179 0x1841d183c305b6) (w 0x5cc0d788170126 0x1fc43ca871f0eaa 0x165407d859f0127 0xde4552889b03f2)))) (q (q (q (w 0xcbc5738b010256 0x2dc4958927061e 0xd744898b3511b2 0x171205ec0af10ee) (w 0x2abc26785010082 0x1b4437d892d0d42 0xcbc28d891f0db2 0x2b9c580812b140a)) (q (w 0xc3c19788d9124e 0x24ac0fc80bd123a 0xd744898b35016e 0x93205ec0af10ee) (w 0x10645ae82610c32 0x149448d84bb0e8a 0x146c48f87011252 0x4ac05e8553123a))) (q (q (w 0xcbc44d8ae71602 0x23644938aa5140a 0x244c59a830f03f2 0x24ac057887706ba) (w 0x44c3ed4147816e 0x4ac04941df8246 0x2b9c2a98b010b3e 0x1af43ba889b06f2)) (q (w 0x7e42ca88d9124e 0x2dc4958b35061e 0x51c0ef891d01de 0x2bc43b835d1226) (w 0x2dbc3508c288127 0x147c37d891f125a 0x9362cf87e51422 0x246c1fc87c31245))))) (q (q (q (q (w 0x1f9c52184f1049a 0x2b9c2a98ac70b3e 0x2c041a5889b0746 0x37408880e113ba) (w 0x77c48e80930fb6 0x2364493814701de 0x244c59a830f03f2 0x24ac057887706ba)) (q (w 0x99430c4093816e 0x2772126c941028f 0x2b9217cc30f16b6 0x1bec2eb85c582b6) (w 0x51c17c830f1772 0x2f8418789410656 0x2cd41ae891309d2 0x2bc43b80b71256))) (q (q (w 0x1a760498015001a 0x1a745528b450179 0x21dc1ae8913166a 0x2f605b892b015e) (w 0x12ac26080cf10a9 0x1f9433e8c188d3b 0x1b4635085a3099a 0x164c32085970d39)) (q (w 0x247c45d820d0da2 0x584029815b009a 0xbe40fc85950256 0x2f448e8a8b0126) (w 0x2cd418780b71256 0x2bc43b835d1226 0xc3c37d8ae5125a 0x244c04980b71256)))) (q (q (q (w 0x2bc43b8b3506ba 0x37402c87da80a7 0x167a049c349068e 0x16c461b40b788fa) (w 0x11f628d891c817b 0xafa2c9c6270179 0x11544a5812d0262 0x125c24d4597961a)) (q (w 0x28444fb86290836 0x126e2c986e0892f 0x1e1a34eca6f0ca9 0x10c57847518d42) (w 0x290c50084f309be 0x2a4c3f383f307f6 0x235c2a886970b1e 0x12ec0fc8925122e))) (q (q (w 0x1ce422944df81de 0x13cc48d8a430fce 0x1564268869709be 0xcc44d8027123a) (w 0x276c07781df007e 0x1bf449481f9160a 0x15dc1a386fb1256 0x1f6c0298bc7123e)) (q (w 0xbe41878a4102aa 0x2cd41ae8913078e 0x13ca39cc0af10ee 0x24742e786970e42) (w 0x3bc0ef803d007e 0x1694610891a8b9f 0x1b3441c8a53130a 0x248c02086950bfe)))))) (q (q (q (q (q (w 0x173c57f83311066 0x17542ac8693099e 0x2c4437c80271136 0x15c446c89270e2e) (w 0x1bf449481f900a6 0xde41a386fb1256 0x29040aa87db0eea 0x2cd41e382f9061e)) (q (w 0x2bc43b835d1226 0xf1c1a382610e72 0x2cd41ae8913061e 0x30d22e7c0af10ee) (w 0x1f9c1bc8a01162e 0x1a5c26f858f065e 0x24a418781f90aa2 0x15fc37d892b0dfa))) (q (q (w 0x15ec48f851f1236 0x2cd402985cf1176 0x2bc43b835d1226 0x22ec2bd891f08fa) (w 0xc1a26fc0530b9e 0x24ac2ac856d0d2e 0x276c1bc8ae71136 0x133c07087db0eea)) (q (w 0x77c48e80270a32 0x3bc1de829d01da 0x2d2c58089dd0696 0x2af42c088bb02be) (w 0x244c18784df125a 0x23644938b3506ba 0x14c2b880af10ee 0x3b6013851880a7)))) (q (q (q (w 0xc3c54e809314b1 0xc1e3d184468127 0x13d2267c1a7038d 0x3bc58244df9456) (w 0xd7404989128aff 0x24e0578877166a 0x233c2e7c5231239 0x1c0c49586ff125a)) (q (w 0x2bc43b80531242 0x24822eac09306f2 0x175448f80530a3a 0x23644938b111136) (w 0x21dc1ae89130126 0x233c48f4093815e 0x2bfa2eac51d123a 0x9840494721823e))) (q (q (w 0xd74489830f068e 0x24e0578877166a 0x22ec5a484d10b9d 0x4ac0ac8155123e) (w 0x1c843ed81111696 0x24b418788d9124e 0x2cd4381892b0dfe 0x2bc43b835d1226)) (q (w 0x17522e7c0531242 0x226c0d9838b03be 0x244c59a830f0b9e 0x24ac37f892d06ba) (w 0x248405788770e06 0xc3c126809300a6 0x21dc59a835d1226 0x99459a45cf815e))))) (q (q (q (q (w 0x2ee22eac0af10ee 0x22ec2eb81dd156a 0x247c2ea834b02b6 0xd74489830f0a3a) (w 0x1bfc49686a9166a 0x248c2ff86950126 0x24ac38289290b9e 0x248405788770e06)) (q (w 0xab406345d580a6 0x2c1404e87750066 0x7540e6829d0fb6 0x249c1de8b5d02aa) (w 0x175459a830f11b2 0x20dc22e891910aa 0x24c294891b0bca 0x173c491835d1226))) (q (q (w 0x1c1449487031256 0x2bc43b80531242 0x26c4198a62813b 0xe843ed820b023e) (w 0x247c1b38159079a 0x22ec2eb81dd1772 0x179448c8855013a 0x284422e85291236)) (q (w 0x2cd4187882f106e 0x1c14494835d1226 0x1c0c49586ff125a 0x14c49080af10ee) (w 0x17542e789230126 0x1dd41ed832e8127 0x2cd418783790716 0x1c0c495835d1226)))) (q (q (q (w 0x14c49080af10ee 0x2fc27a409d8baa 0x247448d83f90bca 0x2d2c07781df0a52) (w 0x20d404985350ff6 0x17fc2ea809d0d8a 0x1aa42e789230d2a 0x1c0c49689291256)) (q (w 0xd7448986ff0e0a 0x21dc0298921166a 0x14e46c8927015e 0x2aba049c3f909e1) (w 0x2762a3857309ae 0x1a4a057c1330a19 0xee40e340bf8b62 0x27fc2c088490eb6))) (q (q (w 0xd64290887c83ab 0xd661ab887c8417 0x2e3a1edc9490a42 0x2e5a2e7c5510d2e) (w 0x140419a832f0626 0x17ac382897a8bab 0xf841f18073088a 0x24c45fb897080e7)) (q (w 0x6b436681050bfe 0x22841ef81f50716 0x1bf40c9819912f6 0xea409d89831182) (w 0x1d544fb88390a1a 0x1a5c3e587c1152a 0xf941f185cf0aa2 0x25c20ccc6a50306))))))))) (q (q (q (q (q (q (q (q (w 0x5c437387218b26 0x9bc39cc7a9108e 0xea42bc83ab0fa6 0x1bec4bd89830976) (w 0x25840cc897f0e02 0xf8c295852d12da 0x149c4b2896907ca 0x25241ed835710fa)) (q (w 0xf941f180ae8333 0x7d42cf43db8d4a 0x2e3a3c0c5790aa6 0x2aba3c8c6970abe) (w 0x25a23e1c57b03ce 0x8ec19a47cd815e 0x21de0c788a090ab 0xcbc122831307bd))) (q (q (w 0x21dc46048bb866a 0x233e1a8893090ef 0xda41a88a9d1261 0xe6c54e491b833a) (w 0x1f044fb871c924f 0xf8c29084ef12d2 0x233a4edc3e107ca 0x6641ef891b124e)) (q (w 0x1a6c4ed491b9292 0x25941ac88bb12e2 0x47c1cd85430ad2 0x1bec4c1870312da) (w 0x22ec4ef8ae0924f 0x249c1ab887d03fa 0x67c0ce839b023e 0x252448d87d906e6)))) (q (q (q (w 0x14320cec3df0332 0x67e1f283e30d4a 0x3a406f832f119d 0xdce0f181c281d3) (w 0x21de0f781f510ed 0x21f445dc52712c9 0x80c04481809237 0xf941f1870e924f)) (q (w 0x298e37d89829483 0x259443b85531482 0x2284295852712da 0xe6c4674877831e) (w 0x66e1b488770336 0x66c1b4c52112d1 0x25240ce835901d2 0x149c43e40e98332))) (q (q (w 0x25240cec3570337 0x1bf42c7897a90ef 0x147c4b04a4183f2 0x2a2e1bc8a9c94df) (w 0x258452187e71481 0x148428f85cf10fa 0x37c1974a418aa2 0xde44988a8b07be)) (q (w 0x207c36383090616 0xf9c1f286a30d52 0x2a5441c87c112fe 0x2ad625d8a6e9517) (w 0x25ea520ca4112fd 0x29044b64b178dfa 0x1544545898312ca 0x25b42e789690d2e))))) (q (q (q (q (w 0x167a520c96512fe 0x7ac2cf4a8b83de 0x21dc5208948968b 0x139c05f4a4181d2) (w 0x1bac06f87d9169b 0x16c405e81810132 0x25c448b81e300c2 0x17942f585a50886)) (q (w 0x25dc37e897b0976 0x140c2a8819907c2 0x290c3f387c70f52 0x1c744c1819f0256) (w 0x21f4296896107c6 0x173c3e089f707b6 0x2594074897f12da 0x37e4a48a4110ee))) (q (q (w 0x37c5f984bb162d 0x21f44c1852d12c2 0x27dc3d483db0e3a 0x29042e787c10f8e) (w 0xf8c4b6887712ca 0x37e074897f1292 0x37a0ccc6a914b9 0x14743e648778a56)) (q (w 0x1a123e6c3e507c6 0xf9c1f2830b0d32 0x662185c6a90d46 0x245a520c26f108e) (w 0xcc41ef80730472 0x230445080ef031e 0x25842c3879109ea 0x148c294896912ca)))) (q (q (q (w 0xf943dc83090a3a 0x1aa435183e707c2 0x1f4c3d487cf1486 0x2904137830b1262) (w 0x1a5c291896480e7 0x3a44bf87cd00e6 0x37c43b887d0d46 0x1bfc4c140739292)) (q (w 0x2762039c0df00e6 0x29ba06fc3e107c6 0x3a62d889710bca 0x245c28f85eb12c1) (w 0x3a42ef879184be 0x1f36216870112f6 0x177a43bc25f0bbd 0x1e444bd842d01d2))) (q (q (w 0x136c1ba40e992f6 0x172c1208965053a 0x290c1a889310b9e 0x189c32f86e31082) (w 0x25b41d586a9017a 0x239c37e87051306 0x17a44b885b112ee 0x97c48b851f12c2)) (q (w 0x3a43e6897f04c6 0x15c40ae851884c7 0x21044ff86e11182 0x1a541f285510b72) (w 0x25b428d89650d52 0x25c431389830a3a 0x18642f08b9b0d1a 0x25fc07482630bbe)))))) (q (q (q (q (q (w 0x25fa131c42d0f9a 0x23040f581d50e02 0x2b420eac12b02ba 0x1e442d81f7097a) (w 0x16440e9805f00c2 0x75428c85710a7a 0x17845cd86331306 0x2584105891704be)) (q (w 0xf84290851f10fa 0x25b4346842d0306 0x894571893083a7 0x13d42df80ef01fe) (w 0x37c3d28a4313de 0x259443e89610d36 0xf9428d85210a3e 0x7564b883e707c2))) (q (q (w 0x16c44b681d312f6 0x10442e641d38a3a 0x97c105891683ef 0x98c0e985df0417) (w 0x98e0398949085a 0x177c5cd80e903a5 0x1a8c4c1842d0416 0x3a6039894904c6)) (q (w 0x25920e9c9f10ca9 0x189c2f0420b8b9e 0x11045948b8084c7 0xf841f189710bca) (w 0x14fc0ce84e68a7b 0x14f405e86eb017e 0x25ec4bf84bb0d32 0x164600a86fd0df6)))) (q (q (q (w 0x110437385e50e41 0x1c044bd84bb0756 0x1ea4423830b12fe 0x15e41d487d304de) (w 0xc743ec85911306 0x25a41f083e507c6 0xc2e4a4807301d2 0x1646380819912fd)) (q (w 0x25c448b825f1445 0x110c2f285eb00c2 0x25ec25d85b98882 0x9bc3d488470b22) (w 0xf8c2bc83a90fa6 0x66a2c8c3e107ca 0x173c2d1896503f2 0x1f3c4fb8a430fca))) (q (q (w 0x66e1f283e30a0e 0x16e61f083e30b71 0x27dc2e780af1235 0x16e43d287a31486) (w 0x1bec4bd897f0976 0x24c42c889830dfa 0x1a941f283e30616 0x252403980e912d2)) (q (w 0x2584296835880e7 0xd62039c94900e6 0x2524039896d0a56 0x2be2bc819880e7) (w 0xea456686fd1306 0x1bf4380898312fe 0x9fa074c3e507c6 0xaf4311430b80fa))))) (q (q (q (q (w 0x16462d885cc86b3 0x238c17682ef0ec1 0x207a2dcc00512ea 0xaec31147218d52) (w 0x21f41ab89488ec3 0x196a3e6c52b0f23 0x12ec39c485b85de 0x25844b287d304de)) (q (w 0xf8c29685270a0e 0x21f439cc57907ca 0x1f344b683ab06ae 0x82a48dc9490d4a) (w 0x1f3c4b08a430a4a 0xf8c0cd85070976 0x25b44a486a507ca 0x260c37d897f0f9a))) (q (q (w 0x28bc1ed419b9236 0x14b44b2887d0b9e 0x1f344b689490a4a 0x246c4c186fb12fe) (w 0x76c37880bc8417 0x290c3f385a503c6 0x1a5c2a885cf0a7a 0x260c37d897f00e6)) (q (w 0x15ec46085711236 0x82c4b084bb0336 0x4ac45d87cd12da 0x25241ed819f10fa) (w 0x173c0ce896480e7 0x25fc03987cf1486 0x252448d89830df6 0x245a039c7cd12da)))) (q (q (q (w 0x2b042d880610132 0xd4c3d489310886 0x173c43e853d0f8e 0x146c4b285210d2e) (w 0xf844bb83e312c2 0x25a43e6896d1292 0x25a428f86c100e6 0x1f344b68ab500e6)) (q (w 0x25a20cdc07312d2 0x5020cec0730a3e 0x1dc41ab833d0e76 0x19fc17682e70b72) (w 0x1b8c5d18b750cb6 0x24002897511c6 0xeac35187cd12da 0x75461b40059292))) (q (q (w 0x1431380bd12d2 0x1e8c5088719103a 0x1cc5f987ad0e46 0x260c0ce89610976) (w 0x25b40cd897f0df6 0xfc19a40058f9a 0x172c56e84110dae 0x2611d851b0b9a)) (q (w 0x233a0a0ca390dcd 0x245c4b885b10012 0x258400285eb0bca 0x25240cd897f033a) (w 0x25a2002c07312d2 0x144bd852101d2 0x1e444a487cd12da 0x1ce2bd859e800b))))))) (q (q (q (q (q (q (w 0x9f2074c23b169d 0x9741a5419b84be 0x9f20cfc317033b 0x8f42e641d584ba) (w 0x245c1a9c5b10417 0x1c044bd80df0bd6 0x25844b285cf12fe 0x14ac296852712da)) (q (w 0x1f3c3e98a430f52 0x4ac1f283e30a1a 0x5141ef815312d2 0x1d121efc005029e) (w 0x25ec2bd84bb03de 0x14b437e896d12c2 0xf7c35089830a56 0x54c0a589691182))) (q (q (w 0xf7e00283e30256 0x173437882b71059 0x260c2d88c2b017a 0x14844b689690d42) (w 0xf7c00289770a56 0x239c547882c8887 0x17322dcc00512ee 0xf7c61585b9056e)) (q (w 0xe8c39c45b98b62 0xadc32f882d12f6 0x17344b68969186e 0x25dc29585211856) (w 0x16c4002844307be 0x25fa1efc5b91306 0x1bf43808983032e 0xea4531444392f6)))) (q (q (q (w 0x12ec3d1853d13ee 0xf941f185e501be 0x258229ec9710d36 0xf7c45d853d0a5a) (w 0x276c37e89828a7b 0x1a6c380897f0aa2 0x14f44bd852712ca 0xf7e1b483df12e2)) (q (w 0xf7c29ec52b12d9 0x2944347834a87bf 0x25fc380897a8b73 0x14ac4b685cf01be) (w 0x173c37d897e8e73 0x25ec06f87a51486 0xf8c1d489830dfa 0x2584293896507ca))) (q (q (w 0x1ce44b240df8a7a 0x1ea43e78a430a4e 0xda44b080df0fa6 0x75448b40df8a5a) (w 0x1afc2f4803706d3 0xf7c0028971082a 0x149c06f852d12c2 0x25ec2f58368882b)) (q (w 0xdc02085cb0cbe 0xa721b4c5b1000a 0xd2c1a6831505ba 0x25dc473825d046e) (w 0x17ac221453d800a 0x12042e5853d122e 0x16c41b4883f0822 0x25b44b08415017a))))) (q (q (q (q (w 0x1484295852d12d2 0x1447383e301be 0x37e293896507be 0xda611d810f0661) (w 0x17321efc23b1409 0x21c13e441589fe 0x4c00e87ee8887 0x2ab229ec99f0032)) (q (w 0x46c3f746bf8782 0x2b452f4739821e 0xb4c31f473b885a 0x8ec188832c8f23) (w 0x96417b827e8f5b 0xa40f385048f9b 0xedc53b45058aa6 0x1aa4503483f8766))) (q (q (w 0x294245dc6970aa2 0x48419848c18b62 0x1aa451b48cf861e 0xd744fd48e78aa2) (w 0x246e0fc8ac8922f 0x252607c8107057d 0x20924b0c5511631 0x22340098019003a)) (q (w 0x25a61b3829c911b 0x25d601e803304f1 0x25de25e81ed0b45 0x27924bdc11b1609) (w 0x1a842bc868504de 0x260e10d821909a2 0x151409f86290e79 0x166c52e86e10a9e)))) (q (q (q (w 0x1eec4c187e51086 0x1c0018219103e 0x15e447f88e30436 0x1eee35084cd09a2) (w 0xbbc428808911ad 0x12ec368499f85e2 0x14b429088eb11e6 0x1ad24ecc1ef0b02)) (q (w 0x27c62ac89db8716 0x225a4ffc25d068d 0x156444b4a2397ca 0x294c563859f072e) (w 0x278414e88470466 0x2c0445b83a3077a 0x84c095812f13ba 0x7e42bc86a11202))) (q (q (w 0x1422517c35f00a6 0x210c56585e10832 0x9541a383a313c2 0x23bc44b8be504ce) (w 0x84c2cf8bcd0ab2 0x15e4350830f1202 0x28bc1af805303f2 0x156412a8a229473)) (q (w 0xe8c1e78063068e 0x142c4f088ef0ce2 0x28044fb8a1113ca 0x28bc51c87e70fca) (w 0x1a8418789010426 0xf3e1af80530af2 0x9543c58ae70ee9 0x277417c834702aa)))))) (q (q (q (q (q (w 0x27b457483a3116e 0x27dc508850b0cfa 0x1a8418789010426 0xcbc06e878a9447) (w 0xd1c12a8ae70eea 0x240410989dd05f2 0x191c5bf4a2f861e 0x1c0411d85fd120e)) (q (w 0x84c573832d0db6 0x2ec1ee4a399202 0x2ee055818b034e 0xf0c45b81cb038e) (w 0x1d2c396875b1472 0x142c3d784550fae 0x2a64353866f0922 0xc37286e713da))) (q (q (w 0x238c1468287000e 0xe8c350830f11fe 0x11ac3fb878d145e 0x1f942cf85430b46) (w 0x2ea0d3c5791446 0x1ebc22a874b0e5a 0x167c23584930a66 0xa1c00380030b46)) (q (w 0x71c47f88e3051a 0x1e543ad8a530396 0x16040f78849108e 0xa1e4ba896a8177) (w 0x69a146c04d04fd 0x2ee38188f70176 0x514479887303d2 0xa1c146878b02b2)))) (q (q (q (w 0x46c57f41a78256 0x53c0a2878b050f 0xd7c4394a23861e 0x23aa52fca231473) (w 0x214425e8a638a5a 0x281441980390196 0x1e2c368811b0956 0x54c0a7814511e6)) (q (w 0x23dc2c0835f10e6 0x2edc44b81e50e06 0x243c0d388d714be 0xb3c1e2812b116e) (w 0x2c041e182d505b6 0x69e1d1830f0522 0x7a41e680bb0529 0x53c439812b0746))) (q (q (w 0x584479815b116e 0xc3c19780dd0f16 0x24040d38ae70eea 0x28e205dc6dd0426) (w 0x97446b878b021e 0x1bec48780bb0696 0x69c5738775065e 0x99418782131202)) (q (w 0xc3c48780bb0696 0x2b943c540bb8df6 0x235c51c810f1446 0xcbc19680bb0476) (w 0x84c0d38ae70eea 0x22da05dc30f1202 0xd7c439814b13b2 0x1c0c38088f7120e))))) (q (q (q (q (w 0x243c46b89dd0256 0x2ee05d8a2f0df6 0x8cc0d3c35f11ad 0x243c5478397065a) (w 0x22dc47984d11692 0x1e2c0ad82f902c2 0x84c090811f11de 0x2ec485830f1202)) (q (w 0x9e216ac0dd0256 0x2a3c1198ac7055a 0xf3c487835f00a6 0x494479852311ee) (w 0xbe4026816100b2 0x5ac4808213001a 0x2ec48582d501ba 0xb56156897480b3))) (q (q (w 0xc3c4ff83450ea6 0x37402c878b0eea 0x69a02cc1a70176 0x1bb45bf475387be) (w 0x1a542f285ff10a6 0x14a4475875311f6 0x1c1448789070d52 0xde405d890b0dfe)) (q (w 0x1e2a376c30f065e 0xf3c02688f302b2 0x2a3c532890f04fe 0x8e412e834706ce) (w 0x2404109835f00a6 0xcbc37688f7160a 0x2ec4858a05061e 0x12ec569405980b2)))) (q (q (q (w 0x1bb6390890e879f 0x69c18780590339 0x2cec2bf84f280b3 0x23ec3f38a231486) (w 0x13442bd89eb1516 0x23cc47586970aa2 0x149c290852d11de 0xc3c10a89010426)) (q (w 0x2d4445b80bb1216 0x1bf4483805910e6 0x69c29588f6834f 0x21ca0d3c05910e6) (w 0x28322bfc0590a56 0x207c5a587c101de 0x260c35084d10256 0x23bc47986970aa2))) (q (q (w 0x84c10c85270a42 0x164439821b1202 0x242c0d3890f0d52 0x1662bf88f70176) (w 0x16fa05dc12312cd 0x86c10a81a787f2 0x1c8608d896a8aff 0x1d4e0a781450f15)) (q (w 0x20ce087811b0f15 0x8e44b3c03304f9 0x27661308a169307 0x154c2c081e716dd) (w 0x285e524850a83cf 0x1692511c2411645 0x8cc2a04a2f83c6 0x24041098335065e)))))))) (q (q (q (q (q (q (w 0x150603c873a8427 0x21cc2bc852111e5 0xeac42283570dce 0xb844cf8a728e77) (w 0x12ec2bf865b11f6 0x14b429388eb11de 0xd5c1aa887311ae 0x1c0c47b805911be)) (q (w 0x1ff422e8701120e 0x237c38188f70e76 0x15fc477473b80b2 0x21cc29688eb0a4e) (w 0x23ec02c88df06ae 0x23dc39d8627017a 0x45c544457f8e06 0x23bc4798781112e))) (q (q (w 0x30dc29385210d1e 0x1ffc529835710e6 0x237c39d86270afe 0x15fe38188f700b2) (w 0x96412f88330425 0x1bec2bf890e8427 0x186416989fc8aff 0x23bc34d88fb017a)) (q (w 0x21cc46b82130a4e 0x16446f835706aa 0x15fc37d870311ee 0x1a6c47d473b8c82) (w 0x149c13d88ef0476 0xd5443988d70426 0x1cec02c88df06ae 0x303c3f242138afe)))) (q (q (q (w 0x23bc47985790f02 0xd5c43985270a42 0xe6c44b86fb121e 0x23dc02c88df0426) (w 0x15fc338866f0e06 0x84c38089068427 0x104408d83348427 0x172c2e68add0dae)) (q (w 0x23ec2bfc5b10476 0x14b429388eb0bca 0x21cc46b8701120e 0x16446f835706aa) (w 0xd5446b42138426 0x280457585ca8e77 0x23ec3f385b10476 0x21cc2a889eb130a))) (q (q (w 0x146c475852111de 0x84c48582150a3e 0x1a9447986730cda 0x1bf448386ff11ee) (w 0x16446f86a3121e 0x1cee02c88df0e76 0xdc419c4810821 0x26162908872908b)) (q (w 0x267e02c88df06ae 0x14ac51cc35710e5 0x1ee2524c05911be 0x86c10c869709a2) (w 0x23bc2938a3894bf 0x23dc02c88df17d2 0x84c48582151492 0x23ac2968a3894df))))) (q (q (q (q (w 0x29be02c88df14de 0x13bc07783f1183d 0x22404c4a7389e6 0x16940fd85b110a2) (w 0x21cc29688eb0976 0x29cc52187e706ae 0x240434b855109a2 0x267c479805911be)) (q (w 0x292447b82131216 0x240653788fb0476 0x21cc02c835711bd 0x240648088ef0a4e) (w 0x235c02c835511bd 0x15e437049019202 0x2972539c6a914df 0x1aa42bc8a5f1082))) (q (q (w 0x16446f86fd121e 0x241c4cf88f30e76 0x242c52488f71202 0x149c47742138426) (w 0x237c51c82130e77 0x15642d2405980b2 0x23be2a88a0c8427 0x2eea480c4bd0b49)) (q (w 0x12042fa499f84b2 0x2dfa51cc5cb0b9a 0x10ba524c8fb0bfe 0x60252fc5dd0946) (w 0x1e2a544c14f00fa 0x6041a58085062e 0x301a556c25d1512 0x22dc42881ed0af6)))) (q (q (q (w 0x4ac3a9814b071a 0x10bc252849d155a 0x2a2421885030832 0x1641ae88da83db) (w 0x236c34c8a488ea7 0x1d4c439485180b2 0x1ca39dc73b1493 0xd6c46d407383d6)) (q (w 0x1b743834ab580b2 0x1641a888da9583 0x2b363188bfa9593 0xe3c082855f1405) (w 0x236c34c82150432 0x864501438f80b2 0x16446d8699042a 0x1f0437e86ec9407))) (q (q (w 0x15445f4872f120e 0x1a6410d82150432 0x241a10dc05911b6 0x1bfc382890f0f92) (w 0x134410a821b11ee 0x16446d83850e76 0x1064460421b94c6 0x22dc2bd84690ddb)) (q (w 0x23ec26881e303fa 0x235c1c788970436 0x14ac47b855106b6 0x236c39d8ac911be) (w 0x7b44604add80b2 0x3bc1ad88d715ba 0x23dc44b85511406 0x236c1c2852b071e)))))) (q (q (q (q (q (w 0x14b4475873b00b2 0x2b2446f821b11f6 0x153c25c41ed9492 0xe3e1ad88d68437) (w 0x166c09f854f0e79 0x125c52989e5067e 0xc3be878313ee 0x15e447f88e3000e)) (q (w 0x23ac25d87bb0d5e 0x29240b583510a5a 0x236c34f8701120e 0x243c38188f700b2) (w 0xe0f6890b0df6 0x279420c812b0b71 0x1e12e85790e3a 0xf640a58c091559))) (q (q (w 0xcfc2d188b703c6 0xc00389f70fca 0x237c29688eb0976 0x2ad446b8a4906a2) (w 0x23dc48789070af2 0x86438186fb0e02 0x16446d869f042a 0xe39d81ed1216)) (q (w 0xea2003c46b0ac5 0x4fe5ca848f0cfa 0x214443985e514c5 0x214c41a87fb0ea6) (w 0x1bf4483867311f6 0x243c37d890b070a 0x16446d80030d42 0x10bc11e844283db)))) (q (q (q (w 0xd3418b805b0f16 0x140c12e88c1068e 0x1bc431b86a511be 0x1bfc47b81ed017a) (w 0xe3c00186a1121e 0x30aa001c05911b6 0x1d4c4c2405987e2 0x2a42001c00311e6)) (q (w 0x37c43e41ed8c4e 0x8561f3879e81bf 0xd6210cc3e70b5d 0xf6c06f43598912) (w 0xf6e08e8738871f 0x2dd21f3c15d0a81 0x179448c44898d46 0x150635988e48973))) (q (q (w 0x228a2d7c55b13d1 0x17b430845b9801a 0x7c60f88b628c23 0x125a25fc5e5097d) (w 0x1a8450b44978b0a 0x1b462bc86d08e73 0x29ca1b4c31306d1 0x1fc2dc473b8d42)) (q (w 0x125e25784968b73 0x1cf62a2854f08a9 0xb241b182150ee1 0x1b0c0ca86e10552) (w 0x28043dc88471716 0x4dc4f287cf04de 0x134434b86a3061a 0xd8c3b842158006))))) (q (q (w 0x65437082a90592 0x28044238b8b0d86 0x4f428687cf04de 0x1ccc39a8709083a) (w 0xc3518337000a 0xaa41b18bb0861b 0x211c5c586c3032a 0xc3e7826f1402)) (w 0x1b0c15487708e6b 0x207c420882f0be6 0xcec1b183b70f72 0x3a9c0030d46))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,35),(2,1491011),(3,105181121517887267174752284),(4,76473007717342780983779497),(5,14499438098204019703812),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(19,13356032097),(20,12544222866021097578525),(24,515044718053547161499015979150),(39,15167725703),(41,1376296),(44,15839567941),(49,14020097521899197399100),(57,12986944727638752878617),(64,5903665252851260727429),(72,1445708812874547232),(73,12544240884268099248148),(76,76170960743396705706516616),(78,37783285731457754636484630),(82,70728912771027388083650708),(87,14093884498192760496183),(89,113260906021007),(91,314473646569853338256736239648),(93,959366238378991749),(94,15973785697),(95,137454323122354),(96,67102393548584484380786833),(97,3121495),(109,1843241),(111,548888),(116,129757741490345),(118,8191322758106854899809),(120,1382790497486574173689316830798016512346079236),(140,689132662241525788),(148,11806195463339580317725),(159,63477777053699592938987387461638414368),(160,38387453493361538668937248),(163,125907370434695),(166,125909249663140),(168,689133764974657566),(171,968373436358566035),(178,963870386419859607),(180,123705259589656),(183,63473212966842433723160152819062112290),(184,99136086627470547662479430),(194,17613853160286055090968586459025743899),(195,14130714927699528908848),(198,1270082716897075218),(202,14093884498192559169598),(203,4686035998007800537158),(204,1720444885033271351),(205,92919739515015),(206,100617260703894),(207,100616656568467),(211,881448370657337264749968695332),(216,139646366261345),(217,9298019300196190748820),(218,130857051938942),(233,13171484235866900856912),(234,100616656683144),(238,1720444885033213983),(239,7859128219301800099880),(243,314471832406306604425364611092),(246,1085497264380436561),(248,35062427820024499074736153),(251,69219342056134121580953732),(260,725165861937872926),(261,1031448572636504197),(265,12987070831176628568093),(266,172884214057972466816420644050448696139795),(267,1324083581899038726),(268,27381235811),(269,12987016787981436035104),(275,309521885896220996390659399721),(276,107598124629397786098835497),(280,10773132750418941878276),(287,309520072655024990792576434236),(291,810742502202318980),(292,139103522766948),(293,1026915284316102788),(294,125906363760775),(295,1026919682631049348),(297,11953940561512800755716),(305,13288915055),(307,131403921899695),(310,304562569583731467240044281888),(311,3514711),(315,855784546461016217),(323,1031423832416788613),(326,792726454291062919),(327,14794766160564486242338),(330,1026924081684324520),(339,1032479775865302696979031826500),(343,131953610063925),(346,125355601207437),(351,15089733908562725355524),(353,14093884496544902029359),(362,6973648475517619445893),(363,8191178623676855869590),(380,104465887043719),(383,8633913990596103823522),(385,1080961229026295973),(387,15200585535083281694728),(389,792726454291079303),(390,207287610276026941492166716970954132131567374585446404),(396,2535588435190296797492960519856188),(397,4612235505416387600413),(404,113260906135695),(415,1585320400987488287),(425,125907236102277),(428,138554573168781),(434,103366241001619),(436,1031423831812808851),(438,53199193175658590463164552),(441,8117414155483744403489),(442,124258908332187),(448,1008922878656700568),(454,7674552683927042113669),(455,188022327369783),(458,9335106447525364908189),(460,76776124449311196661997694),(468,12618144956902162448454),(474,115457101795695840444506143),(477,1135011022027194523),(485,628940642055360348704992313486),(487,279805884528888644087987830792),(488,12987016787982039982112),(491,940945655644529074519124279397),(493,815235655193903188),(495,1031424932129874068),(499,968366839288701063),(500,887298196832829572),(501,896305396087570564),(502,950348591616016516),(503,124804368744580),(507,1932097572764778528),(513,6653437518338606477285825278672902),(520,954875284611965060),(521,1026932878649892996),(522,1031448573777313941),(523,1026937276964839556),(527,1468216364308684806),(528,1648386740299874350),(535,963883583378350214),(543,309520072655047512638869700640),(545,905316444975431813),(549,3186971),(554,15053020595190753755202),(556,923326993851793540),(558,3481969),(559,932334193106534532),(562,986377388634980484),(563,119860593524899),(564,292183169190877664491053039648),(566,963859941059395735),(569,881448370657337264750505599044),(570,841870561787042513105321631826),(572,6715317451105014849557),(574,118208774963240),(579,100617461858341),(580,14093884489946423025695),(581,7748447747163028619411),(587,15237582624165011775561),(589,115460864954007075964067934),(604,13577366650332836864017),(607,37783101282021519170609160),(609,2271892346101135253292025345753104),(612,6752192951796724375576),(614,4686022498754461564959),(615,5801001907481576369783034735730710),(623,2353026940507877405000005461770260),(627,981902380739747986),(629,1126024165750956215),(632,1531274456545656852),(635,1017928977325973682),(636,100066833661976),(642,29319919496391666742583325),(644,1540282755446259734),(647,37783433354950489835978772),(649,3023201),(651,122608969900183),(666,3449173),(667,126941712488478997090025498),(668,15973376166),(669,12617996332616766767159),(670,981901280825409620),(672,1148555905836744852),(694,12544348966810663755796),(698,119688342092277903713206338),(703,76473007654284138588217497),(708,8855464076159572877366),(711,12987016787981905764384),(712,15369535652),(713,15368839265),(715,31240913386210107012429784649009799789119212298244),(716,2352987320683521356116354364768264),(727,1878069770868924493),(732,1026931228040044679),(738,100617260621959),(743,1531292599292960835),(746,66498779337639292866560134),(747,139650795937950),(761,1720444884563615838),(762,9298240007366002417800),(765,1144052860663316666),(774,13429734148748914294828),(775,307042983687519092713074475052),(776,307042076661112988414421516332),(780,15369552038),(781,963857191877664901),(783,8633900483645847994530),(784,1080994217999302828),(785,1135039063399170220),(786,1135037413527748780),(790,1648379043718479918),(791,110512731136135),(799,1144046262788145326),(801,129359674934286682879205468),(819,12215287833),(834,129359564235807841105625138),(836,12581147876616525348872),(846,14130714927699797540944),(858,309521886338924840862301519904),(862,1139511323186667653),(863,77078245219249011094184093),(869,314474553190431072933779046432),(871,12214149145),(872,38386973832971926144016406),(879,1544788004811014176),(883,1720444884026638398),(884,99135754586070623149162501),(886,125906363686983),(900,14351864145614343290884),(901,138549740404761),(902,14352044302795457003554),(903,38386973855493775927328800),(904,309521886228262385869476298788),(905,14647012050793696116740),(906,14942159955973048942596),(907,1148555905367113890),(908,3514697),(909,1135012122142802076),(910,12618144956902162473030),(911,3547417),(912,824258248953766021),(913,3547447),(914,6715326459403781218327),(916,12987016787982039646225),(918,3350799),(919,12544240884268099321929),(920,810733700538114069),(922,549953298170731376774965171507711435055159),(924,115465033918161135642271766),(925,14093884498193632993367),(926,123314344747336099095494722),(929,3121493),(930,29319919505397767626555414),(931,11400650838089163833364),(934,3318043),(935,3350811),(936,314471832295657678928018063380),(937,36173581791421410460517817511032439575911036542999),(938,3547421),(939,3383583),(940,160630060596891669320068071977207424327702),(941,3547423),(942,3252517),(943,3350821),(944,1135039063399170237),(945,3350823),(946,106692389580958586181926967),(948,309521886338974382107604516944),(949,15532680978203457241108),(950,14499618255385133416482),(951,14352044320389790793794),(952,14610298719827390726178),(953,14499618272979467206722),(954,103366375415941),(955,15089914065743839068194),(957,3350833),(959,3416373),(960,12987079838376353505309),(962,8855464086055177527368),(963,292188911588520833979833827348),(964,9297861642867715055701),(968,1144046262788145329),(970,3547457),(971,3252549),(972,2028429149014349121198275170451460),(973,3252551),(979,125907236061293),(980,3481929),(981,1017933926738911410),(982,1031427681311695017),(983,14794766178158820032578),(984,14942340130748496445506),(985,12544240880419607183380),(986,129661795582611912733114394),(987,80273342496875),(988,126035018231867610875183154),(990,13134604256868827963428),(991,37783433305411991298629661),(993,292183169117068167445876023318),(994,309521886338902317915691253780),(996,314474553079768617940953825316),(998,132502896582792),(1000,309519165702405850142901403680),(1002,116558500905044),(1004,100067639189659),(1005,756685010740740136),(1006,1026900988382969956),(1009,900800198816596040),(1014,309521886338870791067555569684),(1015,954843394345042004),(1017,1134987379439861884),(1018,1143994578694602878),(1020,125352782299236),(1021,3449189),(1022,3481957),(1025,114852565098911132782731356),(1026,38387748641265069089865760),(1030,1080944183911415920),(1035,104465887019183),(1036,279807093712985204193264795680),(1037,846776246755106969),(1039,124826092412252981700476978),(1040,963850593599782998),(1041,819735405523927094),(1042,684627416702812184),(1043,1008886589873487968),(1044,810728206269186100),(1045,657604719426961424),(1046,1053946778691666070),(1048,38388006841633956014825492),(1049,1067469673342738564),(1054,123707138637876),(1055,21103644591356310488466181658901839906),(1058,1067469673342738569),(1065,14020088513050473963580),(1066,1031427680908943508),(1069,13577312605488242360361),(1070,76169078959302015932661908),(1083,124258102878343),(1087,76171218997788997823201428),(1094,981897982155882520),(1100,1080968925809049744),(1117,38388006945224996063715360),(1120,125907370434729),(1121,711649014467035166),(1127,959367338091905181),(1139,314474553264276597673174933536),(1140,1031423831812767891),(1143,102763306875732796166021140),(1152,12986944727637813362705),(1154,77077654900915705845399702),(1163,12215058485),(1165,86871619936289),(1171,6235715653377287422097),(1177,32519705015408352836630375904680141983094006906914),(1184,109413689344135),(1188,123615801299355078483943430),(1189,65969876167093161302309371872576454660),(1196,1031448573777313925),(1200,126035128903314407644758076),(1201,9371972920119111884869),(1203,761199607497793669),(1204,8633936517940425097378),(1205,824258248953725061),(1207,98966516506685),(1209,63777589254200074196631684),(1210,792726454291046533),(1211,12986944728737324982289),(1212,6752319063033396625460),(1213,815249400700018821),(1214,1080973871395962929),(1216,128452648465125391567962148),(1217,815244452427899013),(1231,132504440135849),(1238,981902380337037398),(1256,1139542110049312935),(1260,130857253134511),(1261,309521886338924840862301290525),(1262,104465887043734),(1263,846776247090651269),(1264,14093884498194169839678),(1265,4686035992510107934751),(1266,12618104422856248696854),(1267,6383316631413488566420),(1269,37783101282031965672382500),(1270,1720444882952806462),(1271,3416421),(1272,37783433390982036237582365),(1273,108313439240333),(1274,8412616116498780954676),(1275,3383639),(1276,139649252048951),(1277,100065759109144),(1278,1144046262788087982),(1279,104465887019177),(1280,3416445),(1282,100617461989524),(1283,309521886338974382107604516896),(1284,37783433323428041827393568),(1285,131401304367238),(1286,12544308438262644121620),(1287,13171443683126738976776),(1288,3383679),(1289,3137917),(1290,38388006981251043833643039),(1292,314466089897960451398019842079),(1293,15200626083974682902576),(1294,2535603292889062655211326757535792),(1295,2535603292889062664220725840937040),(1296,107598936367221066481573924),(1297,1139536614974202029),(1298,98961684234292),(1299,10268344392),(1300,5637734424),(1301,103065206253218178899132484),(1302,6443040792),(1303,1585355586030764112),(1304,98966247473193),(1305,277332120402534598015944507438),(1306,1585320401323032593),(1307,314473646569911886701293961248),(1308,76171182104325589415788680),(1309,1148518521434792086),(1310,1148518521636118678),(1311,107598678058756989319151652),(1312,1544804499565822007),(1313,3416405),(1314,2892117),(1315,1967626492090101650069814245589012),(1317,2892119),(1318,12654903335411828523040),(1319,6896583820305423996690734640431124),(1320,124258102993065),(1321,3514721),(1322,116559507521589),(1323,29319919473862673959354400),(1324,103366375415956),(1325,8412616117598292582454),(1326,1720444884831944759),(1327,8338892201601493418118),(1328,118476722705714804257079302),(1330,1053947328648847525),(1331,114852565098911131373248581),(1332,98966314745908),(1333,67101249760377172994998414),(1334,9335178522163913654413),(1335,115457101795695841518559319),(1336,107598936367218867256721444),(1338,1855536379099480096),(1339,2150158270771006118241827568320546),(1340,103366240927891),(1341,117110606307475),(1342,1135007172124975158),(1343,10268360776),(1344,1135017067729715261),(1345,2353017036080758018233946767392788),(1346,1535780805421957152),(1347,130855172759721),(1348,6752269527285920596103),(1349,1585320401457348639),(1350,855784546259771542),(1351,9408893424920318804130),(1353,287231408959917638049996210196),(1354,3514709),(1355,11342733448),(1356,14093884494344469831742),(1357,116010759012502),(1358,103366241173637),(1359,14905446625006743552034),(1360,96768365756551),(1361,945889557857612051978509598742),(1362,1139511323186667668),(1363,6752237998240103956566),(1364,9371635123209427206198),(1365,9372081014208897974367),(1367,292183169190877664491052728342),(1368,1148518522240098457),(1369,1715941285405900855),(1371,29319661219450038192955414),(1372,140204644991088),(1373,855784546662260883),(1374,9371909852130196578344),(1375,124807187701924),(1376,138554573062271),(1377,5152286701149998147341654684778638),(1378,1031448573777617060),(1379,103366375415972),(1381,3449175),(1382,17114734818),(1383,3449161),(1384,257520848090832965900827885576),(1385,257520848017045989606123896840),(1386,257520848090832965900962103304),(1387,6641476438213530296372),(1388,98967321215001),(1389,20771337532983821035635739933188079620),(1391,76171182126845240645615812),(1392,564567155771003225575670390932),(1393,124806717800596),(1394,100617260548231),(1395,9335106447525834768546),(1396,1720444884831887391),(1398,626468388717354948293882445958),(1399,98966247497752),(1400,2150145892881844370974053398265860),(1401,76775202085084813036077206),(1402,309521886338924839761984585760),(1403,14093884494344268267571),(1404,257520848017045989605989679112),(1405,139649252048921),(1406,17113776240),(1407,1031423832416747653),(1408,100617462079638),(1409,4612222006162847604756),(1410,99517749108884),(1411,1017928977191755954),(1412,107598936367221066481573956),(1413,1080989261941514281),(1414,14610298737421724516418),(1415,1032496701269499159556171407428),(1416,8633927506343123763357),(1417,4686035992510107738141),(1418,8456732784),(1421,109962437656601),(1422,138550679928857),(1423,1135000026038108185),(1424,279804977834523939713378205728),(1425,1139536614974136484),(1426,138549740404789),(1427,287231408701640696420439924756),(1428,2924873),(1429,8855139778500810186773),(1430,100617260679231),(1431,126035128867289459990429732),(1432,99136086640987943144554504),(1433,900799097895395409),(1434,12215189529),(1435,102762974748764479068676164),(1436,1540314091997552710),(1437,77077654900917355112841366),(1438,139650191917182),(1439,117659019165721),(1440,14130737436900431904790),(1441,38387896309791051716222998),(1442,12986944728738600050713),(1443,62870046267194771252543621),(1444,4686035992509906411542),(1445,76775423446013697147977876),(1446,75566313316602463133253778),(1448,1148518522441425049),(1449,139650191573045),(1450,138550679928885),(1451,3579060210201847570461),(1452,140200014921903),(1454,100617260753055),(1455,9297978755151536250903),(1456,9298185943824139460677),(1458,107600485893721058859302980),(1459,968382781602914387),(1460,123314603042287727034376258),(1461,64079746868077093224218708),(1462,12987079838376621940768),(1463,2576153251072795879983591515750420),(1464,13577880060690558484528),(1465,887303695062114436),(1467,62870636594536924620849285),(1468,2341916595716149644325083905222888454008374322930188124194),(1469,13577871053491706593360),(1470,435807185773826451725500874887),(1473,12987070831176964505632),(1474,1711506404651393084),(1475,940910600596194861120471334972),(1476,1032479775865302696979031826468),(1477,1711436585663029340),(1478,1711436585662906427),(1480,389329884951174371177438968872876080513038),(1481,389329884951174371177438968872876080545810),(1482,945892580172179116144766607392),(1483,108312969494662),(1484,8634103167071704154212),(1485,140203907399846),(1486,7932955736241568268447),(1487,1783487032539594798),(1488,13134604256868827963460),(1489,14093884494345342009403),(1490,1837530228068040750),(1491,262470492332633250670230126598),(1492,132506319249583),(1493,4259615214973086965939501976721855833262358562),(1494,12544308438262912557124),(1495,115154464449364470646194244),(1497,14094388902452215595102),(1498,1130528863346401448),(1500,8412562074958963245224),(1502,1085485719441686679),(1503,314474553190431071832119705631),(1504,16846274726),(1505,15385107021765288689684),(1506,14093884496544365264951),(1509,9408965499558397796542),(1510,12987070831177568526368),(1511,2576175539736011349469669791891476),(1512,12987070831177568092189),(1513,12617949347),(1514,1765458338164301830),(1515,999917328065151126),(1516,959366236432547868),(1517,1017922379652071558),(1518,13023923784178958221332),(1519,287231409033736142291944603668),(1521,14093884498194169970782),(1522,70730019575680607756501149),(1523,1144046262788169902),(1524,37783101282034714451451940),(1525,107599010100150317097787465),(1526,14646949005897947717636),(1527,13171497736768634634308),(1528,12101960385859286540356),(1530,855784546461147305),(1532,12544240884268098854917),(1533,17114710242),(1534,14020088513050675347509),(1535,981886983952621719),(1536,304568916554973918433837842454),(1537,12986944728737324933137),(1538,846776247694631065),(1541,15167963247),(1544,111225344855152483302244369),(1545,34156139369260889183354897),(1547,38387896309805346374361119),(1549,279807698175895011507852148768),(1550,15973761095),(1551,1031432078955413652),(1553,8412530547011919970436),(1555,309054892208587513470924364779689657658346083675635746),(1556,14093884494345812033598),(1557,15839568068),(1558,1085493419445756077),(1559,15369535597),(1561,1032473428562000832011971362869),(1563,15973761121),(1565,139099496235048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1524031 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115408481a30f69 0x28043dc8b8b0642 0x1d4c3728841108e 0x1cd4283841b0432) (w 0x4cc3898715057e 0x1a8c19b8005027a 0x622186c003061a 0x18a43d885370346)) (q (w 0xedc38688010c1a 0x65437082a906c6 0x211c3a68b8b0d86 0x9bc56587351402) (w 0x85418689e50f9e 0x1a5c3518337000a 0xfec1fc89e309a2 0x207a0c4c00307e6))) (q (q (w 0x4dc19d82bf0432 0x141c2858195083a 0xcdc00289f71422 0x13ca0d1c0030d46) (w 0x20bc3e086c70312 0x1a5c1fc83fb0346 0x17fc316418989a2 0x1a143bb88110432)) (q (w 0xcec1b183b70552 0x17cc36186c70836 0x141c28581950dc2 0x2a544fb8a111072) (w 0x1a8c0c484ef0f82 0x62600184d10d2e 0xfe40d1c68909dd 0xc3cc421589a2)))) (q (q (q (w 0x12ec2ff843e861b 0xede4e18b988677 0x234a29bc6b30d25 0x22444ae89d716a2) (w 0x4b42854685928a 0x1f412d827c8d13 0xfd430085ba8e1b 0x13ba39ac6810ce2)) (q (w 0x2804521855b14ce 0x1b1c0168ada8ea7 0x280452184f309de 0x1ccc084477d8006) (w 0x26ca084c0030e12 0x2352399c5810af6 0x1cce39988c90af2 0x1a4a3c5c6390bc1))) (q (q (w 0x18e437c47998dd6 0x1ed652585088f3f 0x4ec2c383b91545 0x1eee51088528773) (w 0x2642400c2750301 0x2792428c4c1097a 0x4f408448739496 0x184243ec133026e)) (q (w 0x225e32a865b0546 0x265c4d38551177d 0x269a451c5270a56 0x232429588a303de) (w 0x25a2451c9b30296 0x6f40df82db0572 0x1b9a15cc1db14d6 0x180c53b4187830e))))) (q (q (q (q (w 0xc2df85bd08e2 0x1abc2c186e085b7 0x4bc2c38738916f 0x236e3d0841e91af) (w 0xc2c1858514ed 0x238e346850091bf 0x23962d1846b0b3d 0x6120b7c00302dd)) (q (w 0xc5bc41858006 0x23ce001893291d7 0x2a384c0030e11 0xc578400b8006) (w 0xafe00182be91ef 0x1c52389c0030e25 0xc54f47158006 0x1dde001877691f7))) (q (q (w 0x1db23b8c0030ee1 0xc147476d8006 0x23fe001894a851f 0x29da483c0031755) (w 0xc078490b8006 0x243e0018c2681e3 0x20fa2cbc0030b2d 0xc4a4483f8006)) (q (w 0x19e633c8af68007 0x246628d85271109 0x2244499c5211361 0x192c2488a329293) (w 0x37c2f785a311ca 0x1cf42d0494b858e 0xbb432586290eee 0xf722d0c2c70bde)))) (q (q (q (w 0x1dfc529878f1296 0x2a6437381ef0f06 0x16ea3bfc3b10b02 0x22442c478387ea) (w 0xd44178825d122e 0x220a4a5c35b00a6 0xa44b4c9970a42 0xea406c89190316)) (q (w 0x290c4fb81cb0392 0x1fc43f387e50eb6 0x12cc24a84990b46 0x2a6437389ed0c5a) (w 0xa62c086e50d62 0x3664d187011341 0x9ec4a5802905e5 0x14c1ae81ef0502))) (q (q (w 0x20243bc82e106b6 0xb1c147874b0eda 0x1b9435886e70bde 0x89415083b10b02) (w 0x19e41ae877f064e 0xec42c086e50cde 0x28a425d8a568053 0x223c29389a0851f)) (q (w 0x1db638088908543 0xa8406cc0d90a4e 0x16041ae89e1051e 0xa3e01483b103de) (w 0x2524219c4330e39 0x13d4448852d1326 0x264421989ae8ef3 0x1c04447852d0a42)))))) (q (q (q (q (q (w 0xd7452b84f50ef2 0x1e3c521878d13ee 0x19bc4f089ed07ba 0x8ac12944338dca) (w 0x2c34485802f0f2e 0x295c47284f50976 0x27b4219862b0c52 0x1ac454c86e70bde)) (q (w 0x1b94337835d01be 0x1e4c529878f1486 0xc9c014828f07ba 0x19e40f7835d0efe) (w 0xec42c086e50cde 0x72402482be8053 0x4040d280f5038e 0x71c02481c8805f))) (q (q (w 0x3d600180498316 0x1f7c017800701f2 0x124422a876f0e9e 0x17bc2cf85a311ca) (w 0x1e4c529878d0eae 0x4061ad8052800f 0x35e06a80d7038d 0x1154115c4990391)) (q (w 0x17bc2ab81a5005e 0x11543a780f4805f 0x1dbc0c5822a81eb 0x17bc2b187df0896) (w 0xea420c8a86834b 0x239424880f48457 0x27dc3ad87e50b46 0x3e408285ef0fae)))) (q (q (q (w 0x148411589ae81eb 0x202a115c95b111e 0x125420e862d0e26 0x1c044a442538752) (w 0x3e416389ed04a6 0x1b9c06f80f5020e 0xbac48542538b02 0x168c472828f8986)) (q (w 0x8ac53f876c8867 0x1b9435880df01ea 0x1b9c31381ef1532 0xec42c089e113da) (w 0xbac05581c88897 0x1d243b8875b0316 0x10cc38987f10e56 0xea428584950096))) (q (q (w 0x27b411582530896 0xb1c4f085ef0c4e 0x3d408380f9020a 0x2a6437286b101be) (w 0xec42c081ef0dce 0x1d34024871481eb 0xbb43f888fb0eb6 0x3e408380f50b42)) (q (w 0x2a642f781ef020a 0xb1c06f86e50d62 0x1262c083b10dce 0x25a207ac1390a15) (w 0xb4568418b9232 0x62c07a87130046 0x1d6c4fb80d71452 0x168c3b887f10fca))))) (q (q (q (q (w 0x7bc325864905da 0x1b9435885ef13da 0xec437382c701be 0x36411541c98b02) (w 0x239401781a481b3 0x1d6c3f280d70b3e 0x72406c87d713ee 0x40400383dd0092)) (q (w 0x7bc1ae80df06a2 0x2784373862713da 0x160437286b11532 0x62a003c0290762) (w 0xa600386a106ba 0x2262017c5390695 0x1c0424e84a5071a 0x2a9c4d8842f04fe))) (q (q (w 0x1454451852d02f6 0x3661ae88848093 0x175c28a88a90092 0x88c1a583471282) (w 0x97461b85e10a72 0x1b9c31381c50dba 0xa44f685050d42 0xec42c080070cda)) (q (w 0x12629089508053 0x1a8c350802910f6 0x1e080800706ba 0xa62d8825d0bb9) (w 0x15440d2c70112b9 0x12ec4ad8527129e 0x8ae296894c8393 0x16042cf85a30392)))) (q (q (q (w 0xd444238a53122e 0x2e420e4c1ef000e 0x209414482c501a6 0x1d3c3bd807905e6) (w 0x12b425e84551096 0x194415185251102 0x15442a386c51106 0x160434c86a90f7e)) (q (w 0x212a129c88b01be 0x12ec17888810116 0x2394129876d111e 0x9fc13d80350b46) (w 0x167c1ad875b04ba 0xb841ae81010392 0xec4424879507ba 0x2104500884714a6))) (q (q (w 0x94e2c081ef000e 0x234144c25d04fd 0x40414481c88547 0x21243ca83dd05c2) (w 0xa260f783b1000e 0xb164c984bd10d5 0x21444be84bb10d1 0xa2404482c50e02)) (q (w 0x211c52985a30546 0x4040e482530b02 0x21243ca83dd05c2 0xa260f783b1000e) (w 0x9fc06784a90651 0x21843358089040e 0x17f432884bd1342 0x154436288a7130e))))))) (q (q (q (q (q (q (w 0xa2434c86a90f7e 0x167c2d184ab0546 0x294c1ee82e10202 0x16044208a01108e) (w 0x1e541298527038a 0x7bc1d880071092 0x1c2439340078392 0x61e25d8186819f)) (q (w 0x2dba0e4c4bb0cb5 0x15145ef42538af2 0x15e437342898ae6 0x4c00c88268547) (w 0x422163c9b9003a 0x35402587b90642 0x279401681a90b6a 0x13bc36386c30a0e))) (q (q (w 0x290c5008acb09e6 0x239c39d88411086 0x1a6c26880df0d52 0x11520d4c6a10af2) (w 0x12c24782eb857e 0x166c01683ff01aa 0x13cc277850713ca 0x211c5218acb14a6)) (q (w 0x1a6c26888411086 0x2232179c6a10af2 0x1102190c56b0aca 0x2f42194c4ad0836) (w 0x1824485438d83ea 0x112e04388248867 0x9ea282c62f04fe 0xc6201ac27f006a)))) (q (q (q (w 0xaec0e143198d2a 0x87c17f42bd857a 0x16ea2b1c5e105ff 0x90c2e84565941e) (w 0x16860058a608487 0x16d612f842d0bbd 0x2c32084c0d50211 0x2a62324c5770ae6)) (q (w 0x95430f46518d42 0xd261a683490c3f 0x187e1a6861f1209 0xbaa384ca8f0df1) (w 0x1544545471587e6 0x146028842e8e4f 0x17dc2ee805d0bb5 0x1e6c20f405d8bf2))) (q (q (w 0x15e40c4472b961a 0x290c27747498d52 0x181e303890a8e9b 0x2ce23abc2bf11b5) (w 0x6023b7c34f0832 0x4dc2854115822a 0x1de606d80528ee3 0x1dee2fc85f7186d)) (q (w 0x1dfe28e8529085d 0xd1a3c9c14b0699 0xaa42de4797861e 0x52c1e642a9854a) (w 0x21411c827c8f73 0xcc408b83a08f7f 0x50c49347df865a 0x1bcc535480b821a))))) (q (q (q (q (w 0x3240c081b703ae 0x14620dbc0ad0292 0x17420ebc15f1536 0x290c23a427384e6) (w 0x1743bf85da88eb 0x26e42fc84630bee 0x15e42cd405d8ef6 0x2ca422044638976)) (q (w 0x242a2fbc5bb0a33 0x1cba2fcc6030c02 0x1dee36186f38e86 0x2eb2428c5130391) (w 0x16fa430c3f90a96 0xe945d148a38056 0x4b409882be91b7 0x25262a785a4922f))) (q (q (w 0x23ea4a5c2e71215 0x1d4a1d2c3af074a 0x11342e8475389a2 0x4560428114889b) (w 0x1c4a47dc5731215 0xfe451f4969827a 0x47c08887dc92fb 0xffc23984ee930b)) (q (w 0x141c24a8be288e7 0x1f842b045858b0a 0x218420f45618f5e 0x1e8615f87a108aa) (w 0x1b161c4860b0d89 0xc3c1a5821f1675 0x43c41347e180ba 0x25ec582886184ca)))) (q (q (q (w 0x26fc18787e10696 0x25345a888c48fc3 0x270e08b8aa49373 0x27861fd841b05d5) (w 0x27a645a89c312bd 0xbaa501c2650bbd 0x283e081854d0aba 0x19524f4c9e91125)) (q (w 0x115250bc48f092a 0x1ac41da4a2187e6 0x28fe3578454876b 0x292637386e5092a) (w 0x86615f87a10431 0x29862ad854b1619 0x2782510ca2109dd 0x22524f0c3f3083a))) (q (q (w 0x87c1a34205840a 0x53c4134a638442 0x29ae0a787f294cf 0xa72539c0f7141d) (w 0x174416429d80ba 0x29602e80a4905b 0xe5204cc05d0131 0x174588439580ba)) (q (w 0x2a4602e8ade94ef 0x299254dc05d15d9 0x1745474a6580ba 0x2a7e02e8ae6951f) (w 0x2cea551c05d1695 0x1744824aa780ba 0x4e02e8012920b 0x7200cc05d0031)))))) (q (q (q (q (q (w 0x1745f2401d80ba 0xae602e82b8955b 0x1c221a4c05d0691 0x1742b1470980ba) (w 0xbfe02e82fe8ac7 0x299a02ec05d0c3d 0x3542d0461f828a 0x56c1a640d581be)) (q (w 0x37c09c81088b43 0x2ad6177865c94cf 0x22fa564c2670e11 0x208a56dc9c303fa) (w 0x172a56ec013003a 0xa7256fc2370c2e 0x3fc43d4ae78792 0x3fc45e4aeb925e))) (q (q (w 0xe143664aed90e2 0xbb4301865c95e3 0x2c46044885e95ef 0x2c5e44380ff1275) (w 0xcc258cc41d0a19 0x2b22594c221043a 0x41443c4ac98d66 0x2222398c73110de)) (q (w 0x188259cc93d01fe 0x70c36d809f0142 0x13142118452813f 0x1e7e1e4879e898b) (w 0x2cee00d80111045 0x63c14e80a31045 0x2cec0e181bf0322 0x2d2e09e8b189677)))) (q (q (q (w 0x81610482051155 0x21360fe82031099 0x213444a8207109d 0x12ac1708b70909b) (w 0x97422980350bc2 0x2c145648a9e969f 0x2b261878a591652 0x170a5adc30104fd)) (q (w 0x8ec2c84b638bfe 0xe5417a80c696e3 0x26c0de81c3039e 0xbdc17e829c818f) (w 0x23841ca8b3a839f 0x6460c8829c9677 0x2b1a5bac00309e9 0xef414e4b798476))) (q (q (w 0xb3c53b4b7f8786 0x21411c89df04f2 0x9740ce83471552 0x2e064af830f1222) (w 0xcd4345823b013d 0x35204fc39b065e 0x2a3c02e40d5820e 0x2e3e1198ac680bb)) (q (w 0x17e12b80b100bd 0x3440e182f50729 0x21ea050c4c70142 0x8942de40b188f2) (w 0xae60c782b888f3 0x2092263c23b183d 0x2e464378111023e 0x21443383691055))))) (q (q (q (q (w 0x23325ccc07d0112 0x25725d1c8c50e5e 0x13413c4a6b94d6 0x16de2db881e9757) (w 0x22d240fc01915b9 0x2b7607780fb154a 0x106421888c112c5 0x2ec6187819c975b)) (q (w 0x2ede0ce868f14a1 0x8cc053868b14d9 0xcd40e1832f013e 0x1a3c1a3409f93be) (w 0x168612d85a0814f 0x2a321bbc3770539 0x9fa536ca9f16fe 0xafc5104bbb839e))) (q (q (w 0x5240c04a2194e6 0x50c15c4a7380fa 0x40c07b8a208573 0x2efe35b829c9443) (w 0x1c523c9c25d0f25 0x1d8c10b43fb87f6 0x29dc5bf8bf48e2b 0x5540ad8826978f)) (q (w 0x29645828a6d1793 0x29b618788f912d6 0x2f4607980fd057d 0x20925f0c3ef14a1) (w 0x2dfc2d08a8d02aa 0x25ac52c8b05153e 0x2a3618788751122 0x2f964e38aa51159)))) (q (q (q (w 0x1f8a5f9ca8d10e1 0x6c15c4bf5810a 0x2fde53987e28573 0x301e46089fd0051) (w 0x2cea604c6ed13e9 0x2eea59dc25904be 0x2edc0ce844f062a 0x1bb42864bbb84ba)) (q (w 0x303e3158656981b 0x209420c8087169d 0x305609581550a1a 0x1f8a60cc2210339) (w 0xc3c42e4c1f80fa 0x87450288dc90bb 0x232c0a580a49843 0x3096610852b1276))) (q (q (w 0xc3c1978b05178d 0x309e156827a978f 0x7444f380a30376 0x554414834716fe) (w 0x308412e8c3182b6 0x2f1c0ce8c358402 0x177a61cc0ef1842 0x140c2188a5f94be)) (q (w 0x177261fc15b187b 0x31062ef870513fa 0x1b742b88c3f05ae 0x1a3c12e8529126a) (w 0x30841008bc71872 0x1c14468420181de 0x23341bc88c50f92 0xf7c1978529044a)))))))) (q (q (q (q (q (q (q (w 0x30e645e8a05061e 0x1cc461fc25d10b9 0x30943608c390402 0x80607785790b0e) (w 0x221c5e380fb1155 0x3094100893b1196 0x161c2bc80ef1842 0x309638189448403)) (q (w 0x234a621cc21178e 0x26f2622c8bd154a 0x310c49d8a6d94da 0x3ec00f4c43988a) (w 0x9dc4ee8a8d02aa 0xcc45bf82390b42 0x2a36077830f160a 0x2fca623c52b0e61))) (q (q (w 0x2a3444a852b01f6 0x2a360778c21188e 0x2a3449d8a6d1195 0x15e42c382011886) (w 0x17fc2b2420181de 0x27542d6841900c2 0x1c142ee856304fe 0xb3c4b189c9132a)) (q (w 0x9541338347078a 0x2c142948a770722 0x159618783df065e 0x1594536c6ff128d) (w 0x1bfc4eb4a8d9842 0x1bec4a24c43954a 0x2a3462189471893 0xf1439989be951b)))) (q (q (q (w 0xcbc53b8255068e 0x27fa621c30f178e 0x312e4a388bd078e 0x9f416982ab0539) (w 0x30f449a8087006a 0x20a418a868f0686 0x144c32d4c3d862e 0x1be461e8a3c8a27)) (q (w 0xf1c2d08c4b0d16 0x251c49d857b117a 0x30842818a8d1886 0xab4547465b8ae2) (w 0x224a51ec34704f2 0x2aa4546c8b501f6 0x310e07783371546 0x8e46218ac9187d))) (q (q (w 0x2b262b880ef140a 0x15ec45e83c70f25 0x251c3988c471276 0x3084100865b1592) (w 0x1cc4de420181de 0x2d8429685291122 0x271c33d85bf09da 0xe8c0ca86e5188a)) (q (w 0x2f1c53b8255068e 0xf7c3508c21154a 0x2814112830f065e 0x55400f407381de) (w 0x6cc61c855f05f2 0x13443608b4900c6 0xcbc1bc8a050472 0x1b74551812b061e))))) (q (q (q (q (w 0x2d842df47939842 0x19ec3818ac9938e 0x7c0aa8894987f 0x2fcc1d180fb05f2) (w 0x14ac61f8ae90dca 0x8941ef85290f26 0x1cc5008a050472 0x27dc3f2826f108e)) (q (w 0x4ac4f287cf13de 0x3bc61086dd1546 0x154445547938d42 0x26f25f9c0630abe) (w 0x232a61fc8b30f02 0x7a625c8950f02 0x53c0a288270f02 0x22ac07d8886989b))) (q (q (w 0x22c432583dc989f 0x313c3c0891b067e 0xf0c3738c4b189a 0x2a7c12a83470746) (w 0x1e4c5f98c3f0e02 0x28043f2884700e6 0x27dc137879513de 0x4ac4f287d70f9e)) (q (w 0xcbc551823906f2 0x3bc610830f140a 0x1ce35086dd0402 0x1a3c1a1852914bd) (w 0x2d2461c815b186a 0x192e26885030256 0x1e4e1d1825d0699 0x1bb420d87a11279)))) (q (q (q (w 0x2b2c4f285070262 0x21044218a430ea6 0x14a449a8793032a 0x14ac43c80f301fa) (w 0x3bc26886a90c96 0x1cc49886a10402 0x21e2325c073184a 0x2abc45e81f90296)) (q (w 0x2edc350812b1692 0x13442a881970832 0x22f425d833e8ea7 0x1e4e296814b126a) (w 0x5540ff80c71051 0xec41da8b9297e7 0x22c0218bf3117a 0x215c07889350e9e))) (q (q (w 0x150c25d84b116d2 0x23942d1872916da 0x3cc07e81f9155e 0x1f94423879310f2) (w 0x1f5c4fb826f0eb6 0x3bc268812b13ca 0x250c0d089310d42 0x2b42078c9450e02)) (q (w 0x1840fd8ad51812 0x7f4493818110ae 0xb744fe40f3926a 0x2edc0ce8539069a) (w 0x1c0407880fd84ba 0x192c49d8753128a 0x1b7410080ef1842 0x302427740f180e6)))))) (q (q (q (q (q (w 0x1f9c3878a430a5a 0x24ec3c0855303ea 0x3c444e8731188e 0x2aba039c4d100e6) (w 0x7e42a886b50ce6 0x2aa42b28893137e 0xd1c09583c513ae 0xde453b82551602)) (q (w 0x2a94502832f0472 0x3c6187833709a2 0x8e46218a8f13fd 0xc3c0788a05160a) (w 0x3024284456581de 0x1f9452189f709de 0x13442a887270fce 0x52c45e8c490c97))) (q (q (w 0x3ca3a7c52d0256 0x3ce49a892715ae 0x299c3f3802d0e99 0x13442a8864b0e4e) (w 0x1d3c07988bd1892 0x251c077816b0a5a 0x3ce536893b0342 0x192e284841914a1)) (q (w 0x200c32585b11279 0x15442688aaf0ce6 0x1f944fb87e71402 0x25140b6864b979a) (w 0x7e437e86fb1286 0x29b449d80f310f2 0x8040398565128e 0x250a079c0ef1842)))) (q (q (q (w 0x1440cd416d8bfe 0x230411b8637085e 0x290c27789f5017a 0x14b43a787e700ba) (w 0x24ec2a981f50b3e 0x3cc44e8731188e 0x8040398565128e 0x3bc61084d10a06)) (q (w 0x9bc42386e480bb 0x24ea039c9e50746 0x4bc5a440f38a56 0x2dfc53b8b8e8403) (w 0x154c5ee45658786 0x23ca3a9c4d10f02 0x1fb23c9c4990cf6 0x12fa3f6c6a90716))) (q (q (w 0x1fd225fc3f900de 0xf1453588c31692 0xd1c0958145029e 0x2f1c11c82551602) (w 0x30146108a0514ee 0xc3c19b81171386 0x7e42a88252878b 0x30e443888cb11cb)) (q (w 0x1e4a479c4d11692 0x2ba41da86e70a66 0x211c1ee81c70396 0x9bc3ca875b13de) (w 0x27940f487d70f9e 0x25fc5558c450f0e 0xe8c4798891138e 0x29dc1608255068e))))) (q (q (q (q (w 0xcbc5e3822506f2 0x30841ef8aa5140a 0x13441e2830f0a06 0x58a3c9c6a10dba) (w 0xd1c2b282cf1756 0x23ce1878a7704aa 0x1b744728c41104d 0xa5c111821f002e)) (q (w 0x21d453183a3121a 0x140c1cd832b11e6 0x21c2536c11f0222 0x27fa555cb9102b6) (w 0x16b42ef4b6d96fe 0x14a446283f91506 0x25041d188e51196 0x58c46682f904b6))) (q (q (w 0x140c5a48aab16da 0x894095830f09a2 0x9545df48e58466 0x1fcc1f683470d26) (w 0x2aae0ad8b7f07de 0x1abc315862905b5 0x2ba41da86e70cf6 0x1f3c13789ef108e)) (q (w 0x1c042c3888f13ca 0x37c448888910e2 0x2e40554b6d8d42 0x11542b0872d0da2) (w 0xb2c24c83e108de 0x72c27a86e70a66 0x290c4238173038e 0x1f3c137871f0eb6)))) (q (q (q (w 0x7a43c389e50fae 0x2ae35084d10b0e 0x1e4422b84170989 0x1784381852f1132) (w 0x234c05cc70104fe 0x1341d18b6d0156 0x10c17c825b1282 0x8cc4728aab02c6)) (q (w 0x2b1c5bc8bd3044a 0x1e4c088811f14da 0x17428184e90256 0x13441e281a1061e) (w 0xfbc27b43e18dba 0x44408f83cd12e6 0x87c12d8aa30aca 0xf844ee8b010696))) (q (q (w 0x3c21f0c30f0dba 0x23ca078cc210cb6 0x1c5a27bc1110656 0xfb41a3869304aa) (w 0x56c5bf87f507de 0x1cb629489628a67 0x19942d687071506 0x272413f85e10bbe)) (q (w 0x25040268a8f0172 0x14cc0b182f904b6 0x2b1c5bc82250466 0x134428184e909ee) (w 0x2e608f8111061e 0x244423683c714c5 0x2a9a05cc5030172 0x29dc3fa8ac70466))))))) (q (q (q (q (q (q (w 0x2c041a5821f04b6 0x3c4088811f0172 0x17426883c507c2 0xec40f340b9861e) (w 0x14ac461801f104e 0x8e40a58145029e 0x113c217401f940a 0x9fc2f087030702)) (q (w 0xa3428184e901e3 0xd9c54f8a6504ce 0xc3c19783450366 0x17405c801f140a) (w 0x2dfa00fc30f13fe 0xa361a281e785aa 0x4943ba861b13fe 0x13a400f80dd02ee))) (q (q (w 0x7e05c830f0a06 0x2ca453187b90249 0x6c00882970536 0x1b7405c84e9003e) (w 0xfb4349401f9762 0x5140a7854107de 0xb5618783371552 0x2a7c532826701e1)) (q (w 0x13a41a3885d06ce 0xb54187832f0a06 0x3c612e8a050472 0x1341b38a6504fd) (w 0xcbc07882f904b6 0x3c61878c21140a 0x46c0ba8a3d0fe9 0xb5619580dd061e)))) (q (q (q (w 0xb54092828d02c5 0x8cc54742d581ba 0xb543ba8ac70fea 0x97406e830f068e) (w 0x7c078850309d2 0x53c09242d58172 0x492195c0dd001a 0xcac16a801102ee)) (q (w 0x2e427480f101ba 0x2a7c0d9401f803e 0x114429740b9865e 0x3c637f85d10502) (w 0x309a00fc01f1761 0x1140e542d58566 0x1f5c38f875b02e6 0x7a42c380ab13ca))) (q (q (w 0xe7c5bf86c1117a 0x1a841b383a311ba 0xcae0e68c30808b 0xd041a288dd0bae) (w 0x12ec36843818dba 0x24d449d83e183de 0x21e44a1852d0a56 0x2dfc0228701117a)) (q (w 0x68446e8381073e 0x2a3a1c0c3670256 0xd141c0894705aa 0xe0602e801f11ba) (w 0x140c296814f14bd 0x22f41d880aa88db 0x2ae095804302b6 0x13de29c82d30069))))) (q (q (q (q (w 0x11b443c80ab1052 0x1741cf829d0d82 0x1a3c0d0801f11ba 0xb54299c315062e) (w 0x1d423c9c381068e 0x30d449d85790aa2 0xe544a28b49117a 0x13443c982550686)) (q (w 0x4ac00f88dd00ba 0xb5437d839e8687 0x97416ac347062a 0x7c1c08343128e) (w 0x52c14681268687 0x25e443c428d81ba 0x175c167804512ea 0x13a41b3828d079a))) (q (q (w 0x11636e812b11ba 0x5d64ba8175024d 0x14cc15982ad04f2 0x6842748045068e) (w 0x17400f834301ba 0xa363348706808b 0x28f2022c25d0089 0x2a3c15982ad02ea)) (q (w 0x237427482d50682 0x1144a3825d01ba 0x22f2022c01f0686 0x23742688b490656) (w 0xf720bac3410256 0x24f40f782a905da 0x14c401485611216 0x189c314862b0cf6)))) (q (q (q (w 0x1b9c37283b508de 0x290c4f7884709ea 0x1f5c3e7826f0f2a 0x13442c3875113ca) (w 0x1c044a186a11262 0x28c0dd42a9928a 0x2dfc0e881cd1052 0xaa445e815b02aa)) (q (w 0x237402e83a302ea 0x11409581a1003e 0x28e17b8034808b 0xa7411a844314bd) (w 0x56c0bac82909ee 0x13442818b49117a 0xc5c347812b11ba 0x2ac0ba41cd862a))) (q (q (w 0xc540e6846d10f2 0x1141a3868f062e 0x7c46e805d0a06 0x7e443c40458342) (w 0x24ec4a2874f0c96 0x1bf437f89430df6 0x7c022865b128e 0x259a022c25d0256)) (q (w 0x52c5bf8127046a 0x2d240e688bd068e 0x134406e812b11ba 0xf422140ab89d2) (w 0x1c0c0bac1270a5e 0x13a4055894502ee 0x11406e801f0a06 0x1bfc0bb81748157)))))) (q (q (q (q (q (w 0x13a4055894701ba 0x974022801f0a06 0x2ae028827e808b 0x128c14e82fd1776) (w 0x14e452882dd13fa 0xd2c18a868f069a 0x237428186dd02eb 0x14e20e6c045003e)) (q (w 0x7344a382a98de2 0x11400f834b069a 0x309449d404584ba 0x73626887530fda) (w 0x2f41a385a11879 0x22f449e83c71476 0xe34366857b0bfe 0x290c54a87e71072))) (q (q (w 0x25142a9896f0ada 0x1bfc4a186fb1276 0x7344a386fd04ba 0x1742688045113a) (w 0x2f9200fc01f11ba 0xe6c486404587be 0x17611d8b7911e6 0x23344da8c171389)) (q (w 0x1f740ad87030e02 0x444281805d138e 0x7360d08045023e 0x96c53b8b791309) (w 0xace580834b043e 0x6841e28045039a 0x1c0c4e341cd861e 0x49412e898285ab)))) (q (q (q (w 0xf7c29580dd0657 0x2aba16ac4e905aa 0x26d42bc855303ea 0x1a6c33684d1115a) (w 0xf7c0bb852e8683 0x140c09582d50682 0x2ec427486970d36 0x19bc34b869b039a)) (q (w 0xfba0e6c4d10cda 0x172c39083690e1a 0x2de438186d70a5e 0x7344c689930476) (w 0x13a434b869b0a06 0x15e403982f8839b 0x4ac02e89b5130a 0x68402281110a06))) (q (q (w 0xc3c0d080450566 0x9cc54f828c808b 0x21c01f82550502 0x37409280111306) (w 0xd041ef823b16f2 0x2ec436e84e90256 0x734294852d008a 0x19b433786970d36)) (q (w 0x5dc02e832a808b 0x1763fc83df01ba 0xaec140817f01e1 0x29dc1d089d7055a) (w 0x8ec5bc8367153e 0xd2c10f87f907be 0xc3c02e89dd1602 0x140c274804500bb))))) (q (q (q (q (w 0x141a022c69b0d2e 0x126c4218acb0dda 0x1bec49d89470af2 0x1144a2893d0e06) (w 0x19b433786970d36 0x18a00fc4d1003e 0x1161c5855f0de6 0x2792039c08b16b5)) (q (w 0x1772078c5791482 0x1c5c35f41cd8c6a 0x18e45e04273853a 0x2402146c2590f3e) (w 0xbdc14042b383f6 0x15ec0f78aae85ab 0xbdc12b827e8657 0xd0e09d832a8683))) (q (q (w 0x290c5a58a2109e9 0x1e343c789f7092e 0xe061d583dd09a2 0xe7e39784bb1509) (w 0x290c4f784731491 0x40c3f3867b057e 0x15e4179870f0dca 0xeac3a98781100a)) (q (w 0xbce0fa855309a2 0x1b9c17684990309 0x211c1ee81cb038e 0x1f5c13787950eb6) (w 0x6160f2858713ca 0xe6c08b8207013d 0xcf438a873c813f 0x1b9c33c86290c56)))) (q (q (q (w 0xf7e5a58a20878b 0xc1a236c07916f9 0x206a183c4970836 0x2c8c14e446f8736) (w 0x126623f841088e7 0x2a7c3d68abf08e5 0x11ce13e8281059a 0x1b1a27bc1431045)) (q (w 0xc4c5fa45318de6 0x1ab430584328a67 0x14c418c82c10d56 0x45c19a837914ee) (w 0x158626880448867 0x1624325cb091005 0x5ba32dc5b312b6 0x182c37e8b810af2))) (q (q (w 0x16fc2e186750cf6 0x23840028433044a 0x2c3c3d283291082 0x2a5441c865b0c82) (w 0x134439787c70ffa 0x257a33cc01f0aa2 0x227c2b086bf8dfa 0x1ff441c865b0cf2)) (q (w 0x154439787c7152a 0x25744a68a5b12a6 0x14ac2d9801f09a2 0x196e16a87068ac3) (w 0x232c5398827010a 0x134429885510412 0x2ca419a8a7706f2 0x19e608b83310626))))))))) (q (q (q (q (q (q (q (q (w 0x15442bc8ab30d8d 0xcd41bc86791316 0x278c35486dd022e 0x9d434681cc8cf3) (w 0xd940c0848b14ee 0x29cc4138143031e 0x8e408b82091196 0x1bb62a887488917)) (q (w 0xde4388848b1375 0x232c539882706ca 0x1aa408b86ed0412 0x122e11c822513c6) (w 0xde442f81fb0d69 0x4ac3f18365124e 0x15442bc80f114e6 0x122c462898b03fa))) (q (q (w 0x1aa44f186790472 0x2ca42b086a50a56 0x18e45fd448b822e 0xca2379c9bf0cf3) (w 0x15444b084330f4a 0x2b8c26883f90de6 0x2ca419a8a7706f2 0x19e44ca4433822e)) (q (w 0xcd45718a770866 0x45c594801f000a 0x22417a827e8867 0x29dc25c886504b2) (w 0x1bf44dd81171652 0x1bcc14e4715937e 0x1c54197868f0622 0x26ec5b189ef102a)))) (q (q (q (w 0x45c59489bf0dfa 0x18d461b46f387f2 0xc4414e867913aa 0x16b42988379065e) (w 0x1f1c3fe85bf0cf6 0x1bcc2a88be90e5e 0x45c59484d107f2 0x9cc2bd88c48de7)) (q (w 0x21f433c89e514ee 0x13bc2de84010b5a 0x143c41a85350ff6 0x68435284d11006) (w 0x1c565c487cf0aa2 0x1f8c46281fd14e5 0xcbc4f283130af6 0x1b34200837910fa))) (q (q (w 0x2a5441b84f309de 0x19ec2de87ff0ffa 0x1e145c487cf0e2a 0x262c37e85511322) (w 0x8cc11c86f3132a 0x2ca42458433044a 0x1426881a1022e 0x1a9429585b3003e)) (q (w 0x11445544338ac2 0x602245c4d10dda 0x14ce1988a730a66 0x4dc379c13d05e5) (w 0x122c452898b01e2 0x122e352801f000a 0x2a543fe88390c95 0x26ec39785ff0f8e))))) (q (q (q (q (w 0x26fc45586fd0abe 0x224415464b87f2 0x85425e828100fa 0x8c41568021004a) (w 0x1154160875f053a 0x182c30485bf1216 0xc6433d86ab0d5a 0xde418883130a62)) (q (w 0x9a459483350662 0x1f1c3fe801f000a 0x1e9419484d10e5e 0x1c561fc8551161e) (w 0x73c140807d0fe9 0x1f40cd47498dfa 0xc443a4880d0e9f 0x200c1bc8bd3065a))) (q (q (w 0x1cbc54a88390a62 0x1bf4180886c8f1b 0x1e3c12f880c8f1f 0x12f40bf828104fa) (w 0x1d7c1188025042a 0x16fc22a85ff0c16 0x19ec35585bb17d6 0x1c54087811b0f1a)) (q (w 0x1ff400f800504d2 0xca4268872f0f8e 0xfe42a88b0f0f4a 0x1bf41c588b48e2b) (w 0x1e341c588b08f1b 0x27ac2df867b0a62 0x1f1c3fe8715044a 0xfe432585510e5e)))) (q (q (q (w 0x2c44140464b89a2 0xa7450f82ad0982 0x1c5661b86790c4e 0x195c14f84b11295) (w 0x19e4313829d0caa 0x1c5435586ad186e 0x14d422e84ef07fe 0xc443668835106e)) (q (w 0xcd4571833106f2 0x26442a984d11652 0x1c562d986fd0f0a 0x20e43c6ca810d99) (w 0x2294077856d152a 0xbb417388fa8f1f 0x1e4e1b0838d0962 0x189c14e8a1f0cae))) (q (q (w 0xffc2d68c370cf2 0x14d43fd84ef0b7a 0x154c2688803106a 0x1ee65c488150fce) (w 0x16f43fe88370f19 0x89411987b90cf6 0x1e143c78b290e2a 0x262c37e85531322)) (q (w 0x122c3258995114a 0x7c00284d10866 0x10ce2b0852b0b66 0x122e042807d0fe5) (w 0xcc453b83130cb6 0x1b7408b890d066a 0x177c0fe88008c97 0x16b420c812b16be)))))) (q (q (q (q (q (w 0x2b2c2df83a913ca 0x2974420884313de 0x8942bc86a509a2 0x7f440085e08cb7) (w 0x234c20c812b0c4e 0xee41d489e50dce 0xeac3fb89f71422 0x134432d867b1592)) (q (w 0x15e42d98b610d4a 0x45c4de864b044a 0x2b8c33c8a768773 0xc44602464b866a) (w 0x146232dca77053a 0x16b43c58ac90832 0x8cc32d867904b2 0x274c25d864b044a))) (q (q (w 0x45c1dc89d70dfa 0x16cc5b08993121a 0x7d41cf43b9937a 0x275c37e89d3073f) (w 0x1cbc52187e70f02 0x26f41dc88b30aa6 0x14ac2b084331326 0x8fa1dcc01f09a2)) (q (w 0x172c2a883f10bfa 0x2b8c1bc89530b9a 0x255411d88550a56 0x26211fc11709a2) (w 0x29cc5718827010a 0x824465823b06d2 0x14ca104c117136a 0x2314095823b03fa)))) (q (q (q (w 0x82437680f1131a 0x826352811713c6 0x17342e584810c45 0x1d2404282d48867) (w 0x15c40fd846885ab 0xb3c17a86f910ce 0x192c4e4451985a6 0xb5421981171652)) (q (w 0x29dc1c883970626 0x2ca419a8ae30662 0x7ec56942d5822e 0x146413f80611732) (w 0x9643c586870832 0x1bf44e284bb0cf2 0x196c4e489b50aa2 0x134416a82330476))) (q (q (w 0x10ca16ac1171652 0x215437e8ae3072e 0xb544c689950476 0x8fc352852b0412) (w 0x8261dc801f022e 0x172c18882bb0741 0x8ec42a8ae30662 0x46c3a78822847f)) (q (w 0x255411d8369047e 0x27dc1ef856c85ab 0x1f942b985771486 0x13442d284690fce) (w 0x28821c8c55f0d4a 0x28042b686c70d56 0x1f9c20d841d1486 0x12ec0fa85a50722))))) (q (q (q (q (w 0x1bb44e486fd138a 0x22b42af852b136a 0xcd411f8379131a 0x20cc2e5439789a2) (w 0x7d42c789c48743 0x290c4e487e70dfa 0x26d42af856d0dda 0xf7e268898d115a)) (q (w 0x2292219c7ed1155 0x134421986ed0fda 0x14663a788268867 0x322299c74f0fe9) (w 0x17442088b7308ee 0xab436683050bfa 0xfbc12b805506f2 0x264140827d157e))) (q (q (w 0x43c37e817f02fa 0x2a5441c85330236 0x10cc28c855109e6 0x43c08d852b07be) (w 0x1344274839701de 0xee410482d5000a 0x1aac4ed4055803e 0x10745218a210ae6)) (q (w 0x16941c887e70836 0x1bf40fa89c50976 0xf7c4da86ed1392 0x2634456855f0a56) (w 0x82416a80550476 0xee400f800509a2 0x45c53b833480ab 0x46c0cd87f282fb)))) (q (q (q (w 0x9f4166817d047e 0x8ec1b4848b0502 0x154104c90d138e 0x1a6c10440558772) (w 0x15629680550d2e 0x256c104c553073d 0x8fe4a6889f12a6 0x96413e807d14bd)) (q (w 0x2ca419a8ae3153e 0x1e442ed42578a06 0x97c1f5845f07de 0x5fc54b828104fa) (w 0x1b7408d810f0e02 0x9f412f87f4859b 0x46c087817f0df6 0xc2a12bc257059a))) (q (q (w 0x177452f82cd85a6 0x196c60282590d1e 0x140c11f82d58736 0xc2e380852b09a2) (w 0xe4634d8bef0b7d 0xb56119821d05a9 0x27dc24b8b4b141d 0x34c54185bf0fee)) (q (w 0x140c52f88270b5a 0xfe4352869b09a2 0xe040f98864872f 0x1f413f82e105ea) (w 0x1a9434d854d072e 0x302c37141f387f2 0x19ec2d68a110703 0x7cc39783910f82))))))) (q (q (q (q (q (q (w 0xde41c98a9f05fe 0x8cc112821d09a2 0x26ec1fc86a50472 0x140c16a88ab0e02) (w 0x14ac37d89bf0756 0xe46169827e83e7 0xbfc41382cd0a71 0xcbc1888313053a)) (q (w 0x8e4119821d03e6 0x291439741f38a56 0x22c42a98781059b 0x205457b439789a2) (w 0xe7e3fb89ef121e 0x243c2ef87a317e1 0x170c2df86030b5a 0x153c2a283ab073e))) (q (q (w 0xfe4352869b09a2 0x118a1dcc4bb0af2 0xee41efc72f148a 0x22d21dcc4d1072e) (w 0xee2219cb150412 0x8cc112839305fe 0x18ec05585de8773 0x30dc14e82ff05a6)) (q (w 0xee4197868f0622 0x1b0426881f30866 0x1bec3808233043a 0x1bca0f9c50305aa) (w 0x1d4c2bc8aaf01ee 0x262c4ca855303ea 0x1bec16a81f3114a 0x140c295830b0d4a)))) (q (q (q (w 0x8cc10e800509a2 0x1a6c00f805504ae 0xeac12f838083e7 0x2eca1c0c9bf104e) (w 0xe042198c370af2 0x19ec2d687c11422 0x13441fc8a8309ea 0xe06352869b0d82)) (q (w 0x265445287531315 0x1a6c18586fb0702 0x3bc08b810f0a56 0x8cc112821d03e6) (w 0x7c02a82570472 0xc2e28182d483e7 0xe062318a4b0751 0x2882124c9c50492))) (q (q (w 0x28441fd84f11852 0x1f9440281371486 0xeac0fa8aaf0fce 0x10743fc857908c6) (w 0x13442a982490836 0x1c044e286a50d82 0x92418588ac8493 0x9264c6852b136a)) (q (w 0x1412b81f312aa 0x172a0f9c055003e 0x95e19a8ae30dae 0xc2e11d8a9708e5) (w 0x154274857f03e5 0x21460f40558a5a 0x96417a827a83e7 0x310412f88228773))))) (q (q (q (q (w 0xcd455f89df0222 0x216444f83b914ee 0x256c43d84bf008a 0x1b74470895d129a) (w 0x223a022c69b0e0a 0x85c19e443386ae 0x8c443e82830756 0x13d43af87630056)) (q (w 0x125c29a8b4b08aa 0x156c2a5872313ee 0x20ec41788350abe 0x1aa43e488530a62) (w 0xfe434d86a109a2 0x85e1ab88908057 0x2202015c4330056 0xc24015833d86ae))) (q (q (w 0xae19a833106f2 0x943138c1d0889 0x16b441f82310dc6 0x156c2a5875d054a) (w 0x200c53088530b76 0x1a6c35485ff16c6 0x10cc24b821707f2 0x28443d487fd1072)) (q (w 0x13d43e087c7152a 0x1413484d107f2 0x1a6c3508055003e 0x11401580ef067a) (w 0x7c002826909a2 0x2222012c70500aa 0x94015c95506ae 0x257a012c055003e)))) (q (q (q (w 0x1a6c26f40458dfe 0xa961ab88928463 0x9402283098dfe 0x17da012c055003e) (w 0x14ba222c4bb0bfe 0x15428184e9004a 0x2f440988b18804b 0x125c54a845509ea)) (q (w 0x152c3fb87ff13ee 0x27ac35085c30ab6 0x21ec022858912b6 0x1a6c00284d112ba) (w 0xb0c607404587f2 0x243c46f8a11102a 0x1fdc4f7855b0a96 0x27ac1d5837f0712))) (q (q (w 0x223c2ff87c916c6 0x1a941fc869b09a2 0x2f4422a42c38d52 0x152c4fb84971696) (w 0x2d8c4f587f70ab6 0xfe434d84d10866 0x10ca161c2c30d4a 0x13d43e387fd16c6)) (q (w 0x7c00284d10586 0xc241fc869b00aa 0x7c022821700aa 0x96012822500aa) (w 0x7c012833d1299 0x7c382802b00aa 0x13a4281852f00aa 0x1c0c297402580aa)))))) (q (q (q (q (q (w 0x11628184e90057 0x172a012c02500aa 0x16c45b88099108a 0xfc41942c38476) (w 0xb0a184c5cd0b96 0x94297870309d2 0x9602a850309d2 0x100458742c38a52)) (q (w 0x66424a88410eae 0x4dc2bc8551032e 0x3c42a881a9027a 0x1a940128431000a) (w 0x2244444801f10f6 0x3c61618055110e 0x287c32b879310dd 0x19e43138a77053a))) (q (q (w 0xffc33d85ad186e 0x14d43fd84ef0b7a 0x1b343f38815106a 0x2c1411283791712) (w 0x21d42688331065e 0x223c2ff85510d36 0x112c14041998dfa 0x8cc19a82ad0c5e)) (q (w 0xc441898679053a 0x66643a81990d1e 0x2e440d4c07f0335 0x16f436682250716) (w 0x1f1c54a87fd1072 0x3bc28784f30cf6 0x154434d84d10332 0x224c37e888f0bfe)))) (q (q (q (w 0x94002889101e2 0x222400f82c3110e 0xb4c13d40f180aa 0xcd461b8a9f13a2) (w 0x4f4557419995c6 0x154c07b81f505e6 0x15e434d86a509a2 0x112e169850485e7)) (q (w 0xc4c61b829d05fe 0xe6c197868f0622 0x66411982f310de 0x114a179c87501de) (w 0x1e445f38457082e 0x18bc21385e105a6 0x29e2169c07f04be 0x277c16988251722))) (q (q (w 0x11ce3a9886f0736 0x1a6c274870105e6 0x224a179c6dd1112 0x3c417984bf8df6) (w 0x7c002887b110e 0x3c6161802500aa 0x28443be83af0329 0x1f94098812d06fe)) (q (w 0x2f3455786b50fce 0x1a5c35084d103f2 0x254c2bc86a90aa2 0xa72179c00512ba) (w 0xcbc19a83110466 0x209a28cca7709bf 0xd5c179453385a6 0xbce07882c3003e))))) (q (q (q (q (w 0x254a236c2fb08d9 0x96413f454b86ae 0x3bc058851905ea 0xe245f6454d91c2) (w 0x86c36684010c92 0x20e411885bd179a 0x2a5433d87fd0fce 0x13cc28787c71486)) (q (w 0x304c42c808b0a9a 0x1bf44ad858903f2 0x25544af86970aa2 0x1413484d112ba) (w 0xb0c07882f30a96 0x86e00f8055004a 0xbce08f81110fe5 0x86e07883570435))) (q (q (w 0xb4a2a6c1eb155d 0xd9441185618e02 0x2c42b6c39b13be 0x15fe1ab86dd09d2) (w 0xe6c4ef83650a65 0x1d4c2b6889e8a67 0x1b7427489550d36 0x15b62bf854b06ae)) (q (w 0x1bec2b6835712bd 0x7c16180f10436 0x262078c02500aa 0x16c45b8821b88a2) (w 0x15b630286068587 0xb0e07882c30049 0x15e43c087650ea5 0x23a40778b91110e)))) (q (q (q (w 0x134443d8893104a 0x131c47483e88aff 0x44444f44c79652 0x17de1ab85c39046) (w 0x13c404b80950619 0x4c43aa8a43035e 0x1e0455787f10fce 0x257c42c86a10af2)) (q (w 0x154c0fc800509a2 0xc4c196837906ae 0x17dc0d0812501a6 0x152c26380ef09d2) (w 0x21c04587030afe 0xb0c18586fb00fe 0x10c407885b30476 0x9602a801f004a))) (q (q (w 0x250a02ac1431051 0x30dc56686270392 0x250a04ac28105c2 0x85204bcbe9159a) (w 0x496030808915ae 0x251c04b82250129 0x1cbc3e3845d0dda 0x49400f892f09a2)) (q (w 0x9434b88790aa2 0x1bf40b685ba812b 0x1f1c3fe80950b5a 0x1544376872f128e) (w 0x24bc268887901e6 0x24f449a8697003e 0x7c333802513ea 0x14ba04ac025128a)))))))) (q (q (q (q (q (w 0xb9c2b640978b2a 0x2f431381c90caa 0xca42cd8b8d0ae6 0x1ea422e87e71072) (w 0x13bc3e38a43152a 0x12ec2a8869709a2 0xde41b9896e81e7 0x283436685a501de)) (q (w 0x20745218a0114a6 0xd642428655102a 0x30ac3138a910bfa 0x3cc1f880bd0b62) (w 0x251c37e89430976 0x14ac49d85510dda 0x7c497800510f2 0x25449a89450d2e))) (q (q (w 0x7c4978357004a 0x28ac2774095804a 0x2a5433d864281e7 0x17fc34b84ef01e6) (w 0x2562968094824b 0x2540b6c66710f1 0x153204ac01f004a 0x1c0c04a41af8af6)) (q (w 0x5c420e83c4842b 0x1c044a184bb0756 0x290c3d488470e5e 0x1f3c3e9826f0e46) (w 0x9a426889e50fae 0x7c49786a5000a 0x15e449a893d012a 0xb0e01282151276)))) (q (q (q (w 0x249c56881fb10ad 0xb6a186c0ef0046 0xa14141822d0cf6 0x1f04508890f14ba) (w 0x1cf415f830d149e 0x4dc09589f50d36 0xb0c09d88bd027a 0x24d425d8545073e)) (q (w 0x24ec2a783ab0af2 0x24f449786a5042a 0x134400f8005004a 0x125c3d18328845b) (w 0xa1411683de850b 0x25426887011286 0x24f443c82151276 0x8b601289f5126a))) (q (q (w 0x8b4161c6fb128d 0x21e42968025012a 0x1c044a1422d804a 0x2f4313889685b7) (w 0x1f94231854f0a8a 0x16cc3e989f708ba 0xa1649a82850976 0x61c10182f110ad)) (q (w 0x129c25483ab0796 0x22f412c86270c7e 0x4ac09d8619017a 0x1a9438e89e50832) (w 0xb6c3208935125e 0x2dea186c9470af2 0xca605e8c2b0c4e 0x1f4c142845d07e2))))) (q (q (q (q (w 0x1b040028947061a 0x14b449a82db0976 0x7c43c822d0df6 0x9410a893b012a) (w 0x7e00f80250cce 0x2a42012c63d0df1 0xfe407940958822 0x60e0c181c681e7)) (q (w 0x14e425181cf0155 0x9740ce8bb7062a 0x73e0e78034838f 0x285c20e80f90431) (w 0x117428684f50b76 0x20dc4fb85350ff6 0x214c117882f106a 0x156c1fc869f0e22))) (q (q (w 0x85626885ff0632 0x143450b841d0f41 0x27bc4fb8a95102a 0x3e408387f70ffe) (w 0x85433d82310b76 0x13441fc83190ab6 0x303a07cc5ff0d3e 0xd74447410785ce)) (q (w 0x305210ac01f0e0a 0x22041f880fd0b72 0x27dc268871116c6 0x117441a87fb105e) (w 0x224c3548853106e 0xc7c2db84f48433 0x7744388219064a 0x20bc41a8a110a6a)))) (q (q (q (w 0x224c43d86a910a6 0xc74268835d06a2 0x14ac10a83850d3e 0x85600f87050dfe) (w 0x20d43fd872d0b75 0x1a844ea85ff10a6 0x1a7c10a86730cea 0x7c1c287050dfe)) (q (w 0x86612e8174842b 0x14ac116c35d1121 0x85610a801f045f 0x14ac142c35d1111) (w 0x4ac10c430d803e 0xc7e1a889548633 0x1e9a10ac2150619 0x1074175430d87e2))) (q (q (w 0xc9612e8a5e85d7 0x21c40ad83738b62 0xf160958b490a06 0x14ac1e2835d003d) (w 0xd7443d43c589a2 0x152e1a8852b098f 0xdca1e2c01f078a 0x140c2a6c8c100b6)) (w 0x14a400f83c516a6 0x140c43a8218878b 0xb6f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,572010483016966175),(4,76473007717342780983779497),(5,1769950938648330244),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,6235476935654773530676),(18,9408965499558397722799),(19,13356032097),(20,130857253134505),(21,1139528367697625240),(23,130854165987478),(24,515044718053547161499015979150),(26,96768366002309),(34,1139520667088773205),(36,100065826488374),(39,15167725703),(40,963883583378350217),(41,1376296),(42,54407528636407517608443956),(44,15839567941),(46,529902416634905908430523826276),(47,59848285192545700758487175),(49,14020097521899197399100),(57,1085478022457639057),(64,5903665252851260727429),(72,1445708812874547232),(73,12544240884268099248148),(74,623994323798635252136325742724),(75,963886881912848481),(76,9298190461721243885704),(78,37783285731457754636484630),(79,626470203544961933733465890961),(80,344402313252265481938918461655029602459784),(81,1085463728806477957),(82,6752323571581363339412),(83,124807321936038),(85,64685132308770367875653798),(87,14093884498192760496183),(88,6715317487940734992405),(89,113260906021007),(91,314473646569853338256736239648),(92,57732886409689628006383764),(93,959366238378991749),(94,15973785697),(95,137454323122354),(96,67102393548584484380786833),(97,3121495),(99,2821343744180241810753128682455294829202047109),(103,1193490186344906756),(106,210466129132569437224426446854),(107,86441664369572614550757395),(108,117657945423925),(109,1843241),(111,548888),(116,129757741490345),(118,8191322758106854899809),(120,564555368042947902978929631284),(121,2353026940507877405003853953908809),(122,103367511432038389123375111),(124,11419297439439636584060662948717568162918411182102),(126,1144046259029745814),(128,1376309),(131,13577375657532561621039),(132,163423802254450953630540414980),(138,6235720159176139391109),(140,689132662241525788),(146,309519165813126863476157464644),(148,11806195463339580317725),(159,63477777053699592938987387461638414368),(160,38387453493361538668937248),(163,125907370434695),(166,125909249663140),(168,689133764974657566),(171,968373436358566035),(178,963870386419859607),(180,123705259589656),(182,100067638968372),(183,7748194942241508022846698342170668),(184,99136086627470547662479430),(186,76774685576244151964680342),(190,6678505071188846551193),(193,86443915016481287933517846),(194,95043462300516344659931487307567467778447686418800662),(195,2576145827361938038853907807453232),(196,2576175541549289389421073097367607),(197,5772050456),(198,1270082716897075218),(200,6420241645857945133211),(202,14093884498192559169598),(203,4686035998007800537158),(204,76471236573178486009790561),(205,92919739515015),(206,100617260703894),(207,100616656568467),(209,2353017033360195295243216618029064),(210,132503365976118),(211,881448370657337264749968695332),(212,110512261333127),(215,292183169117068167445875990550),(216,139646366261345),(217,9298019300196190748820),(218,130857051938942),(219,5172529480350418232650777607864455),(227,72845676739065497594904726),(228,111225344864159682557190192),(230,132506319184038),(231,8892168405978568736901),(233,13171484235866900856912),(234,100616656683144),(235,8191322751510859006111),(238,1720444885033213983),(239,7859128219301800099880),(243,3874408230946910919270644692721797),(246,1085497264380436561),(248,35062427820024499074736153),(249,7379458821943284801608),(251,69219342056134121580953732),(256,4686035992509906411545),(258,725163659088871452),(260,34155881083312062117519389),(261,1031448572636504197),(265,12987070831176628568093),(266,623990696873345692199537008725),(267,138548666662967),(268,9371909860381366173846),(269,76170776262431426907381929),(275,309521885896220996390659399721),(276,107598124629397786098835497),(277,100065826373686),(278,138548666662965),(279,138553565610037),(280,267426484283635822124312592404),(287,4868332962467007050301857040318518),(289,1062975419295572101),(291,810742502202318980),(292,23112537197503505633425095456953679290466260500535),(293,1026915284316102788),(294,125906363760775),(295,1026919682631049348),(297,2576153251072722070489298540691476),(299,1139536611954163860),(305,13288915055),(307,131403921899695),(310,304562569583731467240044281888),(311,3514711),(313,631406246227570903356657623197),(315,855784546461016217),(322,125354526933045),(323,1031423832416788613),(324,287231408923033159851550441492),(326,1148539962515595423),(327,152464114477142015958780081212700852887598),(330,1026924081684324520),(334,102266259734690),(336,131948912214040),(337,14093884489946423287870),(338,139648178307127),(339,1032479775865302696979031826500),(340,140200551800998),(343,131953610063925),(345,1585320401322975249),(346,125355601207437),(348,549711874266461908909560070291),(350,8744747577974843482260),(351,1842008532686258180),(353,139100301541428),(354,9298059812248247607377),(355,1008926177124515936),(358,13023856230184547663945),(361,628946083918820228644056653956),(362,626462344789264675695985139865),(363,8191178623676855869590),(365,139100301426740),(373,17614096576439607659686152916426702852),(377,9297974251003831173244),(380,104465887043719),(383,102266125492391),(385,1080961229026295973),(387,314470925970205327583498280968),(388,8449626715836416032917),(389,1139536611954204808),(390,125905088127045),(396,9371909860381366173719),(397,4612235505416387600413),(399,125356540198965),(400,9335047910074916995096),(402,8338892201600419700870),(404,111229624896099299399311440),(405,35666890761360860283920406),(413,2535588436701454094533092811702304),(414,109961363914807),(415,1585320400987488287),(416,1085463728806232199),(417,35666890761360860284117023),(420,7010587001310781128854),(425,125907236102277),(428,138554573168781),(434,103366241001619),(436,1031423831812808851),(438,53199193175658590463164552),(441,8449572666042677010566),(442,124258908332187),(443,619027450555899340452879679642),(448,314470925711973432398193434694),(454,1585335794821480477),(455,188022327369783),(456,1076456529551736968),(458,1139514621251829917),(459,4868164580556185238746990589419593),(460,76776124449311196661997694),(463,2188498675818789806083204420312118782223612966567133331518),(464,69219342056131922356371588),(466,1819524075560099884),(468,12618144956902162448454),(474,14093884494344268242975),(475,1026940575633997924),(476,96218610172049),(477,1135011022027194523),(482,42207634095094415563002518366484881493),(485,628940642055360348704992313486),(487,279805884528888644087987830792),(488,12987016787982039982112),(491,940945655644529074519124279397),(493,815235655193903188),(495,2576145824641596667782114608562249),(496,38387564173822132165533718),(499,968366839288701063),(500,887298196832829572),(501,896305396087570564),(502,950348591616016516),(503,124804368744580),(507,1932097572764778528),(509,2150158272886700121074969509773318),(513,6653437518338606477285825278672902),(520,954875284611965060),(521,1026932878649892996),(522,1031448573777313941),(523,1026937276964839556),(527,1468216364308684806),(528,1648386740299874350),(535,963883583378350214),(537,131951596798007),(543,309520072655047512638869700640),(545,905316444975431813),(546,20771540473459218784380794667799199812),(549,591796093757969031922845892632),(550,8707894637619850805385),(554,15053020595190753755202),(556,923326993851793540),(558,3481969),(559,932334193106534532),(561,106390158108042179981795401),(562,986377388634980484),(563,119860593524899),(564,292183169190877664491053039648),(566,52292277418492987725455495),(567,1139510222534189209),(569,12756621791403241549344906855064644779765937360767086003159060),(570,1032513327836991075439786762322),(572,107600485893723258083909730),(574,118208774963240),(579,100617461858341),(580,14093884489946423025695),(581,9297920205609078169724),(587,15237582624165011775561),(588,995412079304810628),(589,115460864954007075964067934),(604,13577366650332836864017),(607,139098422493208),(609,2271892346101135253292025345753104),(610,932355636938809480),(611,100065759117365),(612,6752192951796724375576),(614,4686022498754461564959),(615,5801001907481576369783034735730710),(623,6936791018916199809172),(627,981902380739747986),(629,1126024165750956215),(632,1531274456545656852),(635,55011991546214832195797046),(636,100066833661976),(642,60755016450748668483616792),(644,1540282755446259734),(647,37783433354950489835978772),(649,13023910283276955811888),(651,122608969900183),(652,6678505073937625620628),(664,2535603292888619861285517658759228),(665,345768926495383050085252442431181057925216),(666,3449173),(667,1148557008368713906),(668,15973376166),(669,12617996332616766767159),(670,981901280825409620),(672,1148555905836744852),(677,15100985397),(678,8449572666042677010583),(688,628950012927733976188874449028),(689,1071965575448985769),(690,57732960210173972947656861),(694,2535581007852476998544656895000622),(698,119688342092277903713206338),(703,2832506376083564447318454662690636426017153048),(706,945889557857643590370040889423),(708,8855464076159572877366),(711,12987016787981905764384),(712,15369535652),(713,15368839265),(715,3813588059840100953665745196412329075820142596),(716,2352987320683521356116354364768264),(720,855784545857036423),(727,1878069770868924493),(730,124259243729031),(731,76773541815051840266100760),(732,1026931228040044679),(737,55012803184930330922893340),(738,100617260621959),(743,1531292599292960835),(746,66498779337639292866560134),(747,139650795937950),(761,1720444884563615838),(762,9298240007366002417800),(764,2292182188181463838263381710028846),(765,1144052860663316666),(774,13429734148748914294828),(775,307042983687519092713074475052),(776,307042076661112988414421516332),(780,15369552038),(781,963857191877664901),(783,8264965587876461969504),(784,1080994217999302828),(785,1135039063399170220),(786,1135037413527748780),(790,1648379043718479918),(791,110512731136135),(799,1144046262788145326),(804,119687567288493311217205314),(808,14093884482799195054142),(819,12215287833),(828,17114611887),(834,76166975773704256911294488),(836,103367511432038389123325971),(846,14130714927699797540944),(858,309521886338924840862301519904),(862,1139511323186667653),(863,132503365992502),(866,14020088513050675290157),(869,314474553190431072933779046432),(871,12214149145),(872,38386973832971926144016406),(879,1544788004811014176),(883,1720444884026638398),(884,99135754586070623149162501),(886,38388006895679902000422967),(900,77078245444448234050519202),(901,138549740404761),(902,824251651548455047),(903,38386973855493775927328800),(905,1787965337157812228),(907,1148555905367113890),(908,3514697),(909,1135012122142802076),(910,12618144956902162473030),(911,3547417),(912,824258248953766021),(914,6715326459403781218327),(915,12987070831177568526367),(916,12987016787982039646225),(917,262470492037476336092599304198),(919,12544240884268099321929),(920,810733705034899477),(921,1144031963700273247),(922,107598567378292547061915721),(924,115465033918161135642271766),(925,14093884498193632993367),(926,123314344747336099095494722),(929,3121493),(930,29319919505397767626555414),(931,11400650838089163833364),(934,15385107025613780828228),(936,314471832295657678928018063380),(937,38387674854286575228133396),(938,3547421),(939,23576710133423741717233668),(940,160630060596891669320068071977207424327702),(941,3547423),(944,1135039063399170237),(948,309521886338974382107604516944),(949,15532680978203457241108),(950,132501352710168),(951,846811137941312940441556729943),(952,103367511432038389123571731),(953,14499618272979467206722),(954,103366375415941),(955,1842030525603495980),(956,1843368),(957,2535603292888878156238794730913865),(959,123708884181126),(960,12987079838376353505309),(961,881448370804924729788667109449),(962,8855464086055177527368),(963,292188911588520833979833827348),(964,9297861642867715055701),(965,140201021530278),(968,1144046262788145329),(970,3547457),(971,104465887043750),(972,1148549311787319474),(973,3252551),(975,1148555358832550047),(980,3481929),(981,1017933926738911410),(982,1031427681311695017),(983,14794766178158820032578),(984,14942340130748496445506),(985,12544240880419607183380),(986,1589822351347335190),(987,80273342496875),(989,63145550647122476797166260155119534116),(990,13134604256868827963428),(991,815244452427931781),(993,292183169117068167445876023318),(994,309521886338902317915691253780),(996,314474553079768617940953825316),(998,132502896582792),(1000,309519165702405850142901403680),(1002,116558500905044),(1004,100067639189659),(1005,756685010740740136),(1006,1026900988382969956),(1007,76169189639766458592690329),(1008,67706598221985866740383840),(1009,900800198816596040),(1015,954843394345042004),(1017,1134987379439861884),(1018,1143994578694602878),(1021,3449189),(1022,3481957),(1025,114852565098911132782731356),(1026,38387748641265069089865760),(1029,6235715655576511996049),(1030,1080944183911415920),(1035,104465887019183),(1036,279807093712985204193264795680),(1039,981897982156128310),(1040,963850593599782998),(1041,819735405523927094),(1042,684627416702812184),(1043,1008886589873487968),(1044,810728206269186100),(1046,104465886970006),(1048,38388006841633956014825492),(1054,123707138637876),(1062,725163654659670032),(1064,106691873040604823152042032),(1065,14020088513050473963580),(1066,1031427680908943508),(1069,13577312605488242360361),(1072,554652452634571272382818844768),(1081,13023932792477858832406),(1083,124258102878343),(1086,215421516141055859897210675204),(1087,76171218997788997823201428),(1094,981897982155882520),(1100,1080968925809049744),(1105,881448370657337264748827418629),(1115,14093884494345342246999),(1117,38388006945224996063715360),(1120,125907370434729),(1121,711649014467035166),(1127,959367338091905181),(1131,115465033918161135172050969),(1133,1720444884563640379),(1135,2576128491667288936085707345477676),(1137,1022438075987951764),(1139,314474553264276597673174933536),(1141,285878490688006548379526843899278375733444131217063980),(1143,102763306875732796166021140),(1147,262468981064678267941168398340),(1151,8052963399303364416785811996065796),(1154,9408663734191759048854),(1155,519972560421519405021911862392804667146284),(1157,262470492037476332793191841836),(1159,37726427271556092952993696872520710163372324667436),(1163,15089828501747556081668),(1164,14294892568),(1165,86871619936289),(1171,6235715653377287422097),(1177,138548733771862),(1184,109413689344135),(1188,12986944723789992796192),(1196,1031448573777313925),(1200,126035128903314407644758076),(1201,9371972920119111884869),(1204,119989097627488584571437060),(1205,824258248953725061),(1211,12986944728737324982289),(1213,815249400700018821),(1214,881448370657337257603008897060),(1216,128452648465125391567962148),(1217,815244452427899013),(1218,8412530535465772695652),(1231,132504440135849),(1238,981902380337037398),(1244,77076400513297743734030366),(1249,1139511323186667673),(1256,1139542110049312935),(1260,130857253134511),(1262,104465887043734),(1263,846776247090651269),(1264,2150158273491421285300415744196626),(1265,4686035992510107934751),(1266,12618104422856248696854),(1267,6383316631413488566420),(1268,76776124413251055037677592),(1269,37783101282031965672382500),(1270,1720444882952806462),(1271,3416421),(1272,37783433390982036237582365),(1273,108313439240333),(1274,8412616116498780954676),(1275,3383639),(1276,139649252048951),(1277,100065759109144),(1278,1144046262788087982),(1279,104465887019177),(1280,3416445),(1281,124258102993031),(1282,100617461989524),(1283,309521886338974382107604516896),(1284,37783433323428041827393568),(1285,131401304367238),(1286,12544308438262644121620),(1288,3383679),(1289,3137917),(1290,38388006981251043833643039),(1291,13577312604388730724423),(1292,314466089897960451398019842079),(1293,15200626083974682902576),(1294,2535603292889062655211326757535792),(1295,2535603292889062664220725840937040),(1297,1139536614974202029),(1298,98961684234292),(1299,10268344392),(1300,5637734424),(1302,6443040792),(1303,1585355586030764112),(1304,98966247473193),(1305,277332120402534598015944507438),(1306,1585320401323032593),(1307,314473646569911886701293961248),(1308,76171182104325589415788680),(1311,123315119627687931564097602),(1313,3416405),(1315,1967626492090101650069814245589012),(1318,12654903335411828523040),(1319,6896583820305423996690734640431124),(1320,124258102993065),(1321,3514721),(1322,116559507521589),(1323,29319919473862673959354400),(1324,103366375415956),(1325,8412616117598292582454),(1326,1720444884831944759),(1327,1017931176953036934),(1329,12752183459),(1330,105015844151461),(1331,215417284015135404566960578564),(1332,98966314745908),(1333,76167972019532010070442038),(1335,115457101795695841518559319),(1336,107598936367218867256721444),(1337,6235720160275651002503),(1338,1855536379099480096),(1339,851279847053607069),(1341,117110606307475),(1342,1135007172124975158),(1343,10268360776),(1344,1135017067729715261),(1345,2353017036080758018233946767392788),(1347,130855172759721),(1348,6752269527285920596103),(1349,1585320401457348639),(1350,9371648634557662142485),(1351,1148522920622260386),(1352,9298240002969432588484),(1353,287231408959917638049996210196),(1354,3514709),(1355,11342733448),(1356,14093884494344469831742),(1357,76471236595698683505442950),(1358,103366241173637),(1359,1139514621721690274),(1360,96768365756551),(1361,9371770247692936200340),(1362,1139511323186667668),(1363,9408663735841026490518),(1364,9371635123209427206198),(1366,7859128224801036189853),(1367,292183169190877664491052728342),(1368,1148518522240098457),(1369,1715941285405900855),(1370,13577312604388730732585),(1371,29319661219450038192955414),(1372,140204644991088),(1373,855784546662260883),(1374,9371909852130196578344),(1375,124807187701924),(1376,138554573062271),(1377,5152286701149998147341654684778638),(1378,1031448573777617060),(1379,103366375415972),(1381,3449175),(1382,17114734818),(1383,3449161),(1384,257520848090832965900827885576),(1386,257520848090832965900962103304),(1388,98967321215001),(1389,76471236537145840095379486),(1390,628950011267387356729242230805),(1391,1085493419445690537),(1392,564567155771003225575670390932),(1393,124806717800596),(1394,100617260548231),(1395,9408699767386824523935),(1396,1720444884831887391),(1397,6715425574331791884309),(1398,6641539518845151330325),(1399,98966247497752),(1400,14020088509751603462197),(1401,76775202085084813036077206),(1402,309521886338924839761984585760),(1404,257520848017045989605989679112),(1405,139649252048921),(1406,17113776240),(1407,1031423832416747653),(1409,4612222006162847604756),(1410,99517749108884),(1411,1017928977191755954),(1413,1080989261941514281),(1414,14610298737421724516418),(1417,4686035992510107738141),(1418,8456732784),(1419,8264952076524132671509),(1421,109962437656601),(1422,138550679928857),(1423,1135000026038108185),(1424,279804977834523939713378205728),(1426,138549740404789),(1427,287231408701640696420439924756),(1428,12148039828),(1429,8855139778500810186773),(1430,100617260679231),(1431,126035128867289459990429732),(1432,99136086640987943144554504),(1433,900799097895395409),(1434,12215189529),(1435,102762974748764479068676164),(1436,8412526029114077519893),(1437,42041297947472025425766488803642605622),(1438,139650191917182),(1439,117659019165721),(1440,14130737436900431904790),(1441,38387896309791051716222998),(1442,12986944728738600050713),(1443,62870046267194771252543621),(1444,4686035992509906411542),(1446,75566313316602463133253778),(1447,61148565060719963813771557950456733800),(1448,1148518522441425049),(1449,139650191573045),(1450,138550679928885),(1451,3579060210201847570461),(1452,140200014921903),(1453,1085460430070096008),(1454,100617260753055),(1456,9298185943824139460677),(1458,107600485893721058859302980),(1459,968382781602914387),(1460,123314603042287727034376258),(1461,64079746868077093224218708),(1463,2576153251072795879983591515750420),(1464,125907236200617),(1466,8296347362182232346630691140050950),(1467,62870636594536924620849285),(1468,1031427681043259561),(1471,860288145685758111),(1473,12987070831176964505632),(1474,1711506404651393084),(1475,940910600596194861120471334972),(1477,1711436585663029340),(1480,6678405983748827086872),(1482,945892580172179116144766607392),(1483,108312969494662),(1485,140203907399846),(1486,7932955736241568268447),(1487,1783487032539594798),(1488,13134604256868827963460),(1489,841868142865185869602547712030),(1490,1837530228068040750),(1491,262470492332633250670230126598),(1492,132506319249583),(1494,628928854548787546134518751301),(1495,115154464449364470646194244),(1496,100617462030486),(1498,1130528863346401448),(1500,8412562074958963245224),(1502,1085485719441686679),(1505,15385107021765288689684),(1506,14093884496544365264951),(1508,8264965591174996852832),(1509,9408965499558397796542),(1510,12987070831177568526368),(1511,2576175539736011349469669791891476),(1513,12617949347),(1514,1765458338164301830),(1515,999917328065151126),(1516,959366236432547868),(1517,1017922379652071558),(1519,287231409033736142291944603668),(1520,7305734904839322779780),(1521,14093884498194169970782),(1523,1144046262788169902),(1524,37783101282034714451451940),(1531,4056900392826512081655089433968712),(1532,12544240884268098854917),(1533,17114710242),(1534,14020088513050675347509),(1535,981886983952621719),(1536,304568916554973918433837842454),(1537,12986944728737324933137),(1538,846776247694631065),(1539,9372026979261384868009),(1542,846820204626642549742999584790),(1544,111225344855152483302244369),(1545,34156139369260889183354897),(1546,18481884113302254641494225926662408430840141581496068864622616),(1548,100616656674966),(1549,279807698175895011507852148768),(1552,100616253898804),(1553,8412530547011919970436),(1557,15839568068),(1558,1085493419445756077),(1559,15369535597),(1561,1032473428562000832011971362869),(1563,15973761121),(1565,139099496235048),(1569,5152185180091773522139185049935893),(1572,140199813152820),(1573,871577493332679891421682638878),(1575,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1524031 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2216bc2d7180d 0x22e410c45f796fe 0x16dc10082d70c0b 0x86216bc4d10a06) (w 0x14ac16b85b79222 0x1bfc28185ab0b4e 0x152c00f42d78e0a 0x1bfc10a83c505ae)) (q (w 0x13da10ac01f045e 0x50c3fa422f8292 0x14b44ca42d78292 0x2d2446543c59126) (w 0x1ad22a5c9bf09ef 0x169e19581ef0ce6 0x30e03180c313c9 0x1ccc2d388d50d42))) (q (q (w 0x1344281854b0aa2 0x181e1a889528a97 0x30e2a885790185 0x18f61c2869f16a6) (w 0x190e35086a512bd 0x152c0a586070c7a 0x7c1c2869f0dfa 0x14b44c5463d8256)) (q (w 0x5ac06f838501f2 0x1fec23c464b803e 0x19d4429883503aa 0x2142ff864b0ce6) (w 0x1a7c4da88271376 0x2312325c01f070a 0x233446880f90a5a 0x7c1c284d10656)))) (q (q (q (w 0x196e2a8816b01be 0x7522d3c57b0b4d 0x20d43fd85ff08f2 0x21446684798d8e) (w 0x19d42d388d11186 0x192c2a8865b0ce6 0x13440a5814f028a 0x4ac00f83850d3e)) (q (w 0xabc00f464b8c7a 0x3e41a8822a855f 0xe140b580df055e 0x4ac18f865b803e) (w 0x14c411546e3803e 0x1bce33986a512aa 0x192c30385510dc6 0x85434f84d10c7a))) (q (q (w 0x86231ec01f070a 0x16da325c50311f2 0xe14281864b0186 0x1a842db46e38d3e) (w 0x3543b547118a06 0x1c031804b106a 0xe1434f84d1032e 0x140c2db47158aa2)) (q (w 0x1c44371864b0e2a 0x16de0b5801f066e 0x30c0318ab30e29 0xe1434f8b530af2) (w 0x190c2a8816b003e 0x85400f85b70c0e 0xaa41a645b78c7a 0x190e12e819d0553))))) (q (q (q (q (w 0x5c2371c57b1515 0x181c00f47238f4a 0xfe409282ae8e5b 0x304a3a4c55109a2) (w 0x249c42f474f83f6 0x3bc3a7852d1746 0x2bc441a853509e6 0x1a7c26882af0bfe)) (q (w 0xabe3a48551003e 0x16243f38a0115e1 0x196c157813b0dc6 0xc7c2a8801f0d3e) (w 0x1cb42a886f3003e 0x18f42db86fd0c86 0xe1410a869f09a2 0xd7444342af803e))) (q (q (w 0xabc00f8215063f 0x27dc22e8c148b13 0xfc4440882f106e 0x17fc09280f915e2) (w 0x21c437e815b111e 0x4ac061832b1126 0xd7406f83850d3e 0x3e62688551003e)) (q (w 0xe1434f87150185 0x16de3218892824b 0xd7419b80f9024a 0x7c1ae89fb003e) (w 0x22c3a7884a81f3 0x1bf444784790bfe 0x14c4449887b1102 0x19cc33a86a10d4a)))) (q (q (q (w 0x15441ae888901f2 0x13441c282af0b12 0x242a07cc01f0d3e 0x1b9c24882af8596) (w 0x153c2a286d10396 0x1d6c423838306f6 0x1c19581ef0762 0x279446987d704de)) (q (w 0x25fc268812b0296 0x25041f544798af2 0x1a7c08287528b13 0x275c23c82188c7b) (w 0x8544de801f0a06 0x264a23cc0f9121a 0x168c25d865b8a5a 0x7bc4f289f70fca))) (q (q (w 0x4ac0a588d30af6 0x26f423c8afd0c86 0x3e45aa80f9042a 0x14b452f4479803e) (w 0x8d454783470d1e 0x5142458a6b03aa 0x257412e8643029e 0x11e435086a513ae)) (q (w 0x8b407c890d0a06 0xdca07cc01f01f2 0x1bce2968479829e 0x7c18f87158a06) (w 0x2bc2396c21501f2 0x190c325430d861a 0x2582325c2150e5a 0x1f3c11e8a01061a)))))) (q (q (q (q (q (w 0x53c0a28c0d1186 0x154409585a70296 0xc36268869f070a 0x209411e808703a9) (w 0x14bc438815502b6 0xd7428184e9061a 0xe142a8812b0b4e 0x2092186c4d10d3e)) (q (w 0x5540ad85b10416 0x13bc1f886f310e2 0x19cc36388350a6a 0x140c09585a7061a) (w 0x15441c2869f09a2 0x24440e3420b86ba 0x452186c5030e0e 0x190c186411583fa))) (q (q (w 0x85407c820b0a5a 0x192c1ae8337024a 0xcdc09285b7003e 0x3e4325820b06ba) (w 0x1c42186c01f042a 0x192c105830d0c86 0x82e00f80f9042a 0x82c00f82150c0d)) (q (w 0xa0433280bc861b 0x50c3fa8085047a 0x4ac383854b0292 0x2e5c22c8a908a97) (w 0x22fa2dbc1490286 0x28e411e85b706a2 0x1bf40bd8a970b62 0x82c07c82150a96)))) (q (q (q (w 0x30c26885510b4e 0x1a7c095830d070a 0xd7410589fb003e 0x8f451c40c3803e) (w 0x8bc37e85b1010a 0x1a944af887b117e 0x4ac2d380c30d42 0xe1407c869f09a2)) (q (w 0xc341ae85510416 0x4944af40c3803e 0x2d32092c35d06a2 0x76c3ec8193031e) (w 0x27844b0418f83fa 0x11a43f381350d56 0x7bc393832b0d6a 0x1bc40c788bf0af6))) (q (q (w 0x227c05e86ef0dd6 0x256c4a684bb16ae 0xc74268850309d2 0x154400283850d3e) (w 0x7c092852d0dfa 0x22fa092c01f06a2 0x1bc444f86e3031e 0xc6c52986ef0dd6)) (q (w 0x1b1c4af8839017a 0x49433986a10d4a 0x1a7c18e850309d2 0x27ec2a8801f070a) (w 0x82c186835d0186 0x862061c0f9003e 0x140c38a81258c86 0x3e6061890d01f2))))) (q (q (q (q (w 0x63e0aa815b0fe5 0x30c00f80f90459 0xfc43a6884081f3 0x30c07c8b548417) (w 0x10c429740c3803e 0x85660c821881f3 0xfc4617422d8a06 0x18c50980ae861b)) (q (w 0xc6e20c8452815f 0x152e0a2814f0fc5 0x9ea2d3c3bf14c9 0x9fa2dbc21d043e) (w 0x192e12e8a51089e 0x2ba2388c8730e51 0x27bc42385bf0cf6 0x7543e7826f044a))) (q (q (w 0xfe4095817b13ca 0x106413147158b0e 0x301c16e834c84c7 0x241a396c25d0052) (w 0x72c37384930596 0x1f5c137875b108e 0x1b4419589e508d6 0x7bc402857909a2)) (q (w 0xa72165c6a10762 0xb2a235c2fb05ea 0x1cf2165c0070706 0xbc460840038006) (w 0x2862b580a08927 0x1c420d5c1ab099d 0x52c10c44cf8d42 0x1c4647c85030ad7)))) (q (q (q (w 0x1c540a783731369 0x14b4465898b0432 0x23e434f85030e22 0x7c18f89bf0d42) (w 0x181c06187030df6 0x181e0618703003e 0x140c399856b1125 0x15e437d895f1222)) (q (w 0x30c303801f06ba 0x2342388c01f06a2 0x223c484895b0ad6 0x52c10a47158a06) (w 0x1bec3a4c503042b 0x13a4297874d8186 0x1d7606187030a06 0xd1c21187910a71))) (q (q (w 0x8d40208b7f169e 0x141441280870886 0x86412e85b902aa 0x16cc3ae852d10ea) (w 0x1bec00f831d0a06 0x1f4c22e80c30e02 0x108e350871113ca 0x112a282c1fb0e51)) (q (w 0x9740148c0702aa 0x2ce429788750432 0x140c2748423042a 0x1bec381801f063a) (w 0x30ca211c0c30e02 0x13b419288cd0b5a 0x60454484630de6 0x14b40448207118a))))))) (q (q (q (q (q (q (w 0x108c4388895109e 0x1f943e784d10a06 0x1c444f2871513ee 0x3bc00f81050d42) (w 0x30c37d87010c0e 0x118c2a180c68847 0x80c493822b045e 0x21ec44f88bf0112)) (q (w 0x1414211885911c2 0x1bec19180070e2a 0x3bc30380c30e02 0x27dc3f2801f020a) (w 0x108e350871113ca 0x1c0437d82cb0e29 0x7c06f86070186 0x242410c895a8897))) (q (q (w 0x140c30244ed8a06 0xc8e19180068b73 0x181609587490b71 0x181445f892710b1) (w 0x1f94282812b01de 0x354025850713ee 0x2baa302c4d10d42 0xc8c30288750432)) (q (w 0x1bec18e850309da 0x1c4430380c30e02 0x108e211812b003e 0x23141fc86f31199) (w 0xaba302c14b0a06 0xe0c0e586e70962 0x1c1d886d1076a 0x16e20e5c6a103de)))) (q (q (q (w 0x140c2968605042a 0x31c01e81d4842b 0x56c0aa88250106 0x212c07e81ff10ea) (w 0x31e10a886f10e2 0x253452d84bb0651 0x72c063887b0a5a 0x1c0437d844b0a0a)) (q (w 0x154c2a180df0186 0x181c3c385450a9e 0x1f4c22e87d70eb6 0x9bc42389f70fca) (w 0x1f3c52184f507e2 0x1344350871113ca 0x31e211801f0d3e 0x72e06186fb0459))) (q (q (w 0x1ddc2008611020d 0x168c5b484b1057e 0x1f043f2881309ea 0xe0c1bd854f121e) (w 0x4e409a828916de 0x13440f780070762 0x30c360801f0d3e 0x41e35087110c0e)) (q (w 0x34c144804b07f5 0x7ec1838ad115aa 0x29cc42c80611046 0x1a7c26889270302) (w 0x253425d81150e22 0x18f444f81fd0a5a 0x4ac08388bf003e 0x10ac3c842158c0e))))) (q (q (q (q (w 0xaac12780bd0c32 0x208c12f827f04fa 0x45410a810d02fe 0x72c43d889f117e) (w 0xc7431e84ed020e 0x30c38086fb003e 0x4ac21180df0c0e 0xc27740c7818e)) (q (w 0x2eb420e841b1486 0x7bc19f87450fce 0x2352001c69f09a2 0x1c4428180030ad6) (w 0x14b44ca84bb1222 0x7c30386c1162a 0x2f0a001c0c30df6 0xcfc3a287e7175a))) (q (q (w 0x2352083c4d103de 0x1a7c00181070e9a 0x265425d80df0e22 0x2c54449895f0a5a) (w 0x31c00f86070d82 0x257c18c80c30df6 0x1bec28180c71222 0xe00f83510186)) (q (w 0x26c615824f0771 0x6f436b839d072a 0x2844468193037e 0x131419081ff10ea) (w 0xe8c5b740a18116 0x7c1ae80028187 0x26ec29489908007 0x163440f40c78e02)))) (q (q (q (w 0x2d0424441078b16 0x4562bc86a50276 0x229209dc6fb1169 0x12a41e541938a5a) (w 0x18620e5c63b094e 0xb6416e82df1586 0xb342cd42158c7e 0xabe26883de845b)) (q (w 0x13ba10ac1cb0429 0x1662a186d500b2 0x2532118c3f90461 0x173216fc9530a52) (w 0x2a5a183c409048a 0x18e42ee4319811a 0xca620483528643 0x1b6a1a9c7e70b35))) (q (q (w 0x643f1437b8c42 0xc821cac01d0026 0x2b9a17fc29d05fe 0x2ea414e43218782) (w 0x24ea1cec6870d6e 0x2dfc41643c18ef2 0xf7e160890a8797 0x8bc10ac2150179)) (q (w 0x2f7c3378a3687f7 0xd7c29688788813 0x108e08089351226 0x286a225c14b0795) (w 0x122625784970c52 0x12be2d9869b149d 0x23aa161c1010585 0x2ad43158603074a)))))) (q (q (q (q (q (w 0x284422e87e70392 0x1f043e38a430f62 0xabc257854f0a8a 0x12243508931127e) (w 0x12ec2bc82ef0bd6 0x2374225892e895f 0x243c3d1444b90f2 0xa7c03083a51662)) (q (w 0x24bc225814b0302 0x15e43508931127e 0xf4c1fb43a590f2 0x12ec0e48187103a) (w 0x21e40fe83a487a7 0x2b440368a66874b 0xe9445e81ef0da2 0x1514077889d0f62))) (q (q (w 0xabc25785530a9e 0x189c05e893d13ea 0x12ec1aa835f07a6 0x24fc21884d10af2) (w 0xbbc2f584891262 0x40448983c11286 0xb0e38084230586 0x139a1d2c63913b1)) (q (w 0x2ad2075c0eb0a7e 0xc3c14343c188ba 0x8be0a5822e850f 0x1cd21fbc6a1116d) (w 0x22c26244238bca 0x12be1f288f68897 0x1d5a084c0df0211 0x29dc13944c587c6)))) (q (q (q (w 0x13b634c8bfc84e7 0x35229fc6951005 0x2ca428c40d581fe 0x137e5e984de8a33) (w 0x1b42052cb290149 0x1a5c4b0458b83de 0x18161f1872a8b73 0x15b20e5c6370395)) (q (w 0x17b42fc456d8bda 0x181e5948aa28bf3 0x2a0a0c4c6a90311 0x135c14446d18d36) (w 0x2e659480b88513 0x6da1a1c6a50685 0x97459d41b783fe 0x5be2f9816e8dab))) (q (q (w 0xd92379c6a1121d 0xd0431047118736 0xa74240841308a2 0xadc1258bd30622) (w 0x14042e385d5001a 0xcbc34586db0d22 0xe6c09083350ad2 0x11b60ff846c856f)) (q (w 0x6ba15cc10d0571 0x1a5419d41af825e 0x6de03b81b68677 0xbe41a5815b0799) (w 0x2ee43fa829104ca 0x1af418782950df6 0x1fd214ac39b0e22 0x1c4414a86fb049a))))) (q (q (q (q (w 0x224a14ac30f0d7a 0x2654296856986be 0x1bec48845c78df6 0x171e2e38c3a8bab) (w 0x14ac55482090fc1 0x275445a835f1126 0xcdc54e86fb1392 0x1bec4ea4621861e)) (q (w 0x23543ca81288d17 0x13d45ae83a30f96 0x258c34d8a9f068e 0x272448888b50732) (w 0xbbc37d8379061e 0xa5438086210d16 0x21442d241298862 0x2f42a984bb0c4e))) (q (q (w 0x26fc2f582ef03ea 0x1bec3818b15116a 0x30ec14a86c10252 0x4a616184d10b8e) (w 0x14c37d835512bd 0xe661fc87b2852b 0x175a094c1290529 0x99417c834b02b6)) (q (w 0xe6c5528bb91722 0x222434d875310de 0x1d4a14ac30f0dba 0x26340c985c78d36) (w 0x64e14a852d1386 0x1adc27580e108bd 0x2a6c4e8829d0eea 0x18fc0a38619043e)))) (q (q (q (w 0x2f4511826713fa 0x1b741af81930b62 0x28b20c9c701061e 0xb0c094819306be) (w 0x26342e388a48327 0x18661af887a8b8f 0x64c1aa894d0a5a 0xe5c4dd419380a6)) (q (w 0xd2c4bd8860872f 0xc3c0a583cb0c0e 0xa54443462191f2 0x154c3138408852b) (w 0x22c42bc80bd03ea 0x1a2e35084d11376 0x25545708543055d 0x1a4412283fa8d23))) (q (q (w 0xe6c56d811708de 0x1b744ad89530a06 0xe5c4e243fb917e 0x1abc2fc8230872f) (w 0x1b9c372862b0cf6 0x1a461cc87c11422 0x184214ac29510f5 0x201452b8819070e)) (q (w 0x12ec24481f50aa6 0x270c4da89c5115a 0x1b0452d83f907e6 0xe5a1c3c4310d42) (w 0x1b44348822508de 0x1b9420d867b0d62 0x1f044fb8a110a0e 0x184635084d10732)))))))) (q (q (q (q (q (q (q (w 0x22b40fa8553148d 0x26d44e289c30976 0xe1e1c3861112aa 0x161c4a986211195) (w 0x8fa308c6dd0af2 0x142c09589dd07f6 0x13441cc87c113ee 0xd5438084310d42)) (q (w 0x18861d883a30ef2 0x2334348c30f04ed 0xe8c1d8862112aa 0x1de41af82950c22) (w 0x270c1cb462186aa 0x18841c382ef12b6 0xd7c06f82950c22 0xd543bc87011616))) (q (q (w 0x256c4e1868a852b 0x5dc5728826870f 0x2a8a310c30f021e 0x23e414386210c3e) (w 0x164c1e9461f92a6 0xe1c2f582ef0c3e 0x140c274852f0c22 0x1de438084310dba)) (q (w 0x64c029829506aa 0x224a094c2c30252 0x2654296819386ba 0x251a14ac6fb128e) (w 0x1bec1e2438786ba 0x1bec1a889468c23 0xa7431d87908c3f 0x2dfc1a383150a72)))) (q (q (q (w 0x2f242218035046a 0x188647c825d01fa 0xa7437383151659 0x168c17d82f50c8e) (w 0x22c3f2884704fe 0x279442b89f704de 0x97407e812b099e 0x15e446e86a10dba)) (q (w 0x133e4a1893f003e 0x24d449781f90e02 0x1a2e381835d1276 0xf428280a11095) (w 0x27dc22180410fca 0x5540ad89e5104a 0x1b7412e80fd0256 0x14b444785790d42))) (q (q (w 0x2b2c38e40418e02 0x114c37384191086 0x212c25586470116 0x13d4282833f07e2) (w 0x153c37987c10fca 0xec41448bdf0706 0x104438891b000e 0x222c437888f0006)) (q (w 0x1a7c06f84d10a5a 0x286380863d0af2 0x107a2b5c8ed0ad5 0x210c56583a901ea) (w 0x191c3b986e70f3a 0x1bcc3f2833f0962 0xe0c1448bdf0a9e 0x231400381ef0762))))) (q (q (q (q (w 0x22044c880030ad6 0x140c38080a1131e 0x37c35086dd09a2 0x2862bc869f0d16) (w 0x2844a6852d10f5 0x29a443c40a18d16 0x1a2c51680a101eb 0xd44050c2950252)) (q (w 0x286050835701ea 0x1c442b282d302c5 0x75207ac0fd0d7a 0x1ccc0308b7f0466) (w 0x4ec2a98bdf0b32 0x3f41a3812b01ea 0x7e42d9869b04ba 0x257c4df805d061e))) (q (q (w 0x1b0448889950e02 0x1bec268850309d2 0x3d202ec16b0e06 0x154c458839b16f2) (w 0x3f41a3812b155e 0x256c484830f04ba 0x134428184e90e02 0x4ee2bc86a10df6)) (q (w 0x17cc3738647003d 0x9bc3f288470b46 0x4ac1d189e513ee 0xc3c12e80fd068e) (w 0x3f62bc86a1063a 0x208c03f830b05a5 0xa261cd871113be 0x1a6c204859312a9)))) (q (q (q (w 0xa2444f87530aa6 0x1bec26884e901fa 0xa5638085790d42 0x8ec36b84510ba1) (w 0x4ea1c1cb790616 0x4ee0fc816b052a 0x2e40d582c10309 0x1f5c2ae80dd0eb6)) (q (w 0xb4c4f2875102c6 0x4ac1a385870762 0x974465861b1156 0x1a6c31085330432) (w 0xc3c0638383136a 0x25b44db88f90e02 0x1a84297813b12a6 0x140c274816b00ba))) (q (q (w 0xd1a02ec7030df6 0x1d4c437825d01ea 0xc3c1c188890d36 0x1b0443d876d10ea) (w 0x14b437d850309d2 0xc2a063c6fb078a 0x152c2e38aa302fe 0x253444087211386)) (q (w 0x28b41e280c711da 0x4a405086fb00ba 0x31e308835700bb 0x3d6380852d111d) (w 0x4ee03f80870afd 0x13a4444869b08e5 0x61637d852d0c82 0x614185808d0275)))))) (q (q (q (q (q (w 0x3d62ca86fb01ea 0x171c09dc2d508dd 0xda40f941858a06 0x3d444081850616) (w 0xcdc0638357145a 0x17609480a100ba 0x1160b584310089 0xa050cba10005)) (q (w 0x273c4ea80c78bca 0x8620c2c6fb01eb 0x272444981ab88f2 0x10c4281891112be) (w 0x1c040c286fb03e7 0x4a402e80450c3e 0x15e409589e4830b 0x24244ad89bb0432))) (q (q (w 0x1f044fb87010e06 0x134428183990bca 0x233214ac6a10dba 0x864095814b0b16) (w 0x26d438089c50976 0x1b7428188fd12aa 0xdcc00b81aa8707 0x140c29783830357)) (q (w 0x1b742748431052a 0x213410a88be86e7 0x2794282833f0256 0x1f0452189f70fce) (w 0x15e436e86a10a06 0xf164ad89530976 0x19642d183d50dcd 0x9bc22e87e5108e)))) (q (q (q (w 0x1c742fe87d313ee 0x13d41f884351856 0x164c2bc84bb078a 0x256c4a9869f0c7a) (w 0xe0c3808373125e 0x134428184e90a5e 0xdce38182950862 0x255c11881ab1381)) (q (w 0xc2f685f11116 0x10c4268850306e6 0xb6a022c0450dba 0x1142f2823186a2) (w 0xe643e387fd0142 0xdce26883f90d36 0x1f72118c2310089 0xd4449e419b8336))) (q (q (w 0x4ac426821487ab 0x294c4f285050f02 0x22f442188471596 0x2f431381150dce) (w 0x15e41ea8351022b 0x1a8436e84d10a06 0x85632083ab066e 0x8c410a83511275)) (q (w 0x11428184e901f2 0x4a402e818506e6 0x1c0407a40458e06 0x95c0bf802a830b) (w 0x2722015c30b0476 0x1c044584215830a 0x183c2e0822508de 0x1dcc404862d0506))))) (q (q (q (q (w 0x10e433d859b0a9e 0x17cc52e86e70836 0x15e43a983a90ca2 0x1a6c1fc86a10d82) (w 0x1f9c3e387fd1422 0xe3c1d585e51486 0x13441cc87c113ee 0x8c438089ba8463)) (q (w 0x85414a85e501f2 0x13a428184310056 0x1f1c3fe80a10df6 0x13441fc869b0732) (w 0x140c1c1852e8143 0x5fc0cd42318862 0x9240cc811b021e 0x66e4b888fd1382))) (q (q (w 0x2844da823101f2 0x140c218802b042a 0x11438186fb09d2 0x1312022c12900ba) (w 0xd7c44d405d8c52 0x2860778aa501f6 0x1a842bc8553155d 0x1344050889310de)) (q (w 0x21ba050c0ef154a 0x284094c1f503f2 0x13e2050c12b189e 0x2843034249966a) (w 0xb0c12480ef154a 0x95e29680a1808a 0x310c10482871391 0x5ac4ca89d513d2)))) (q (q (q (w 0x3bc59489c3066e 0x229425d88b08507 0x1f943c08c4b067e 0xa0c350850b13ee) (w 0x134428187330e02 0x181c0a5812b1386 0x1d644da428381de 0x79414385870762)) (q (w 0x22ac41388cb0d42 0x52c141898b137e 0x181c0958145029e 0x11407782c31386) (w 0x29c20f2c0a104ae 0x8941d884cd073e 0x11bc1fd85450a9e 0x1a6c11f82af0976))) (q (q (w 0x255452d895b1616 0x37c268894d12ae 0xd542bc86a102d6 0xf4a11fc0530e02) (w 0x256c2c985eb05de 0x14c1aa8579129a 0x8fe59e8701047e 0x8fc490835512a5)) (q (w 0x28412b82c303ca 0xf2401240a18df6 0x18dc5fd40258b1a 0x2d7430d41e58b62) (w 0x2863bc80a0847f 0x95e4978105113d 0x224a143c12f1685 0x133a14ac6fb070e))))))) (q (q (q (q (q (q (w 0x2bac02080ff03f2 0x11438087310142 0xcdc3338aee8083 0x11458b82950082) (w 0x220407f89348083 0x140c07c80450082 0x133c333404189d2 0xa5637d8701128e)) (q (w 0x21e437d83231125 0x11458b804115da 0x10448d8294855f 0xabc07f80a1162e) (w 0x13a4281852f008a 0x3fe29680418e06 0x1bec4ca818503e5 0x1bec4ca418582d6))) (q (q (w 0x1041a8818483e7 0x23120c2c0ff0142 0x262c4a6856b0646 0x3fc02080a10a06) (w 0xa560c286dd008a 0x4ac0a582cb11a1 0x256c4dd89090432 0x1b740b580df0a06)) (q (w 0x1b545398a5e855f 0xf1445f805903fa 0x140c0d585b104ae 0x28402080ef09a2) (w 0x1a7c022810501fe 0xa5438081850dba 0xc8c0d5895280b3 0xabc2f2823100b2)))) (q (q (q (w 0x10405084e90a06 0x61436e804501fe 0xe0a02cc2950e02 0x255c4e581ab0bca) (w 0x104050850300b2 0x1c040c286dd01fe 0x1a742f94059852a 0x26dc4e585790976)) (q (w 0x1a8400185ed0bde 0x28414a8059020b 0x1661a88701030a 0x250c2f281ab1279) (w 0x61637d89350e02 0x24f20d5c64105b5 0x6ac4a185e5022a 0x15e40c2892f0756))) (q (q (w 0x24d437d89470d42 0x16449d893f003e 0x104268850301fe 0x106020852b0142) (w 0x1664498add12bd 0x256c4478aa51655 0x246c07e40ff81de 0x313c12a83470786)) (q (w 0x29641878aa5153e 0x1bec02280ef1652 0x2c207ec0a10082 0x1c0407f80fd0512) (w 0x13a4281852f00b2 0x28402086fb008a 0x1fd411d82d280b3 0xe6c38889df066a))))) (q (q (q (q (w 0x11407784e9151a 0x3f605080410df6 0x284409e805d0dcd 0x154c3f28aaf0e1e) (w 0x40c02ec78103ea 0x1344069871110de 0xd5c2bc83ab0d4a 0x8ec2b0882481a7)) (q (w 0xd5c0cc823901a6 0x1140778b2909d2 0x34e05080410df6 0x313c1cd88550a65) (w 0x11407784e901a6 0x10437d80fd0866 0xcf402c87010142 0x13a428180f900b2))) (q (q (w 0x40c07b805c80b3 0x26440cc82d5114a 0x15e44a683ab0e02 0x262c0f982830d42) (w 0x134428186fb0a5a 0x11407780a11652 0x26ea02ec0590082 0x4142f2895b0506)) (q (w 0x16402283830e02 0x140c218802b042a 0x10437d805d09d2 0x4ec1cb40d38142) (w 0x10c401582150e02 0x3de37d84e90a06 0x3c445782d50331 0x66c07b85e50412)))) (q (q (q (w 0x3bc594831d09a2 0x10c401580d3008a 0x16402e84e90a06 0x7a022c0a10082) (w 0x26dc4dd89b50bca 0x140c0158701008a 0x284020831d09d2 0xae381805d0862)) (q (w 0x10ba020ca9f09bd 0xe8c37340458c76 0x17843478627069e 0x142c20c812b0bbe) (w 0x15e44fb8a110752 0x1760ad87f480b3 0x2a92050c1170a31 0x1772069c86f1722))) (q (q (w 0x87c11189110c62 0x1f34028856281e3 0xbfa028c2990c6a 0x2a3c1a3868f062a) (w 0xb7460340f784ba 0x1560a4805481fb 0x14a07fcb9502dd 0x168a082c1011462)) (q (w 0x1c0c49d41158a26 0x88410f834a8277 0x61624a84c4827b 0x5d20ccc13d0795) (w 0x5d612e86431832 0x66e192805b14a1 0x1ce20d5c2cf0539 0x17844fb8a110c4e)))))) (q (q (q (q (q (w 0x1d142d184190fca 0x12ec09581f38af2 0x1bec5128175128e 0x140c0fc835d05b6) (w 0x24ea10ac25d0056 0x199c082821506ba 0x8c625b8654842b 0x1dba10ac7030429)) (q (w 0xe8c31385e10a72 0x16433e89ed0dc2 0x16650889f70af2 0x9561f783eb14a1) (w 0x2dfc12bc23503a9 0xa0e0ad815504aa 0x8c207ec0fd0051 0x8c61fb84550c02))) (q (q (w 0x189c1d180a70bc5 0x142439c89ed0832 0x29e4fb8a110a16 0x212c144c0831049) (w 0x7ec141815b02aa 0x162c0f9834710e2 0x224c09584bb0d1e 0x28a40ba88870336)) (q (w 0x1c0c29286fb111e 0x21d4441825d0e02 0x140c082821510f6 0x85610a8aef0056) (w 0x119c00c801d07d1 0x16214ac40f0816 0x238a157c6a104ba 0xfd417542c387e2)))) (q (q (q (w 0x2e7a165c449088e 0x142439c88ff092a 0x1142ef42d38d42 0x142c16489ec808b) (w 0xb4e35082d30e72 0x2c2c4c885e71319 0x27dc50882d285ab 0xb6e099872485a7)) (q (w 0xbae389813911fd 0x67a191c4d90ee1 0x175c44c419f828a 0xdce3bb8ba4867b) (w 0x2b321c1c4bd10b1 0x15c428443878446 0x12d42ab85a4871f 0xf8c1f28506872f))) (q (q (w 0xf0e1328346873f 0xbaa1e2cbd311b9 0x60209ac8ff026a 0xba4485407780ee) (w 0xb2431642e385c6 0x4dc4b442e98dc2 0xf2e25d89d485d7 0x172202ec15500b9)) (q (w 0xf56265847b08ee 0x1ba21f1c1231049 0x136434443e580d6 0xfee12e879687ef) (w 0x1026029835f097d 0x24841af8527110d 0x77c1af8824881f 0x2a7c54d87750226))))) (q (q (q (q (w 0xbe4531834704c2 0xe8c1248215061e 0x2a642fc8ab483bf 0x1f943f58a1108ba) (w 0x295c2d1862b06fa 0xbbc25d83d30912 0x222443786a10af2 0xb5406f8881111e)) (q (w 0x77c029835f0812 0x149c10a82b70252 0x37e3818701081e 0x77e35883b30dc9) (w 0xa9e2f283f9054d 0x5f417a836d04f1 0x81c008809b0472 0x5843db409b8112))) (q (q (w 0x260c571427982b2 0x9e428a85df0472 0x9e6187819d04ba 0x26ac13c835f1249) (w 0xd7449f42799116 0x26ac290888b04f2 0x1c144e9427992ae 0x17ac0e4436d937a)) (q (w 0xece238860c8393 0x2e1a1e9c5590675 0x102636081dd1426 0x103e2ff85e70cad) (w 0x18cc28a8941085d 0x107e2ee85df0696 0x10ce11082230d25 0x119e49b802b1271)))) (q (q (q (w 0x11c601a808f04fd 0x11ce4d6802b0a79 0x11de364866f0d99 0x11e61c4837f11bd) (w 0x256223dc5b10bb5 0x130a244c24515c6 0x253a172c2e505ce 0xcba24ac9510056)) (q (w 0xc741bc838b0232 0x12de0b5818a8963 0xd2c54781771609 0x266a25fc30f068e) (w 0x2ad431385ff017a 0x97448e85eb10b6 0x12ec2d187eb08ba 0x1bec4d089a303de))) (q (q (w 0x231c25f857b0dfa 0x266418788f11562 0x5ac51484b70a56 0x29413283da897f) (w 0x296187814b0696 0x53c0a280210fdd 0x4645868aa3026a 0x294c2cf838d0a8e)) (q (w 0x211c25684b51596 0x7bc0ee84cd1086 0x259438089a30d52 0x5ac514831d133a) (w 0x1a8429589990af2 0x23c425f84b7134a 0x162a09ac0a5118e 0x12dc4788aa30256))))))))) (q (q (q (q (q (q (q (q (w 0x29446384bf134a 0x266409a89a10976 0x2960b58a290a56 0x2940bb8ae507b5) (w 0x295449b40a5861e 0x14840ba8135814a 0x5ec12b87ee896f 0x5d40cf80f7029e)) (q (w 0x4d429089a511e2 0x14b41f08986826b 0x54c4cb812b026a 0xba12bc14b118e) (w 0xa44130882d05ba 0x140c10c8a5487c3 0x1b74052893711e2 0x95e3ea8257026a))) (q (q (w 0x95e12b852b1331 0x231c003c385000d 0x14ac4cc84b70296 0x95c4d087011346) (w 0x2960528937026a 0x4d635686ab0ad9 0x3e212bc0dd02c5 0x3e637f80a50a06)) (q (w 0x2942818431012d 0x12fe1b287ee896f 0x130e25b80db1331 0x281412e81e7068d) (w 0xc3c47887750472 0x56c0aa87ee83cf 0xf5a0f3c1e71762 0x20bc40986270d52)))) (q (q (q (w 0x1c0c05385e11346 0x220c09785e50d42 0x250412d88c70b0e 0x1c144d081e702c6) (w 0x29e18780a50a06 0xde420487031345 0x26840f388c714b2 0x247425b89990e0a)) (q (w 0x79e07c89a50986 0x79c5d880dd014d 0x266407c89a51336 0x29e261891d096e) (w 0x3e601a82fd16fd 0x79e052835d1105 0x17d2053c0a7126e 0x21412a43d7806e))) (q (q (w 0x67c12e827d0e1a 0x12de312866a8813 0x1b641b38a650e0e 0x142449c832f0662) (w 0x1ccc2cf87e513ee 0x2ada261c5430bae 0x22f449a89390976 0x1bf45478b051286)) (q (w 0x130e05e83470986 0x130a262cb3f1109 0x1274291812b0832 0x140401380e50036) (w 0x3c25180bd0826 0x149402d842f08ae 0x149c48d80e701ba 0x1bf44eb44c382aa))))) (q (q (q (q (w 0x87c11185de8997 0x133e47a8425099b 0x87411082930fbd 0xd4441144d98536) (w 0x13e61ad87da89eb 0x298c09e822f0799 0x5c008801b1046 0xf6a14dc29b052e)) (q (w 0x88419884d90056 0x148447a821d002e 0xe1c1a8829a87b7 0x4400b83db1052) (w 0xc6452f429b8036 0x13e4111821f002e 0x21d429083db1052 0xc6600b80110036))) (q (q (w 0x88c10f801714bd 0x88c10e85ca87b7 0x88c10e8ac489b3 0xde41c283c489f3) (w 0x88c10e814c878b 0x14162e58623029b 0x1f6a283c5790ba9 0x87c2ee451386be)) (q (w 0x144421945338446 0x13344fe84338d66 0x190428388210a66 0xa5c00b80110036) (w 0x133421989108a0f 0x14cc31386e707b6 0x168c3f28a110862 0xc640fc84bb0a0e)))) (q (q (q (w 0x14c170827a8867 0x1e541e283dd06be 0x7e410f821d0fe2 0xf16219890d0632) (w 0x133426d879913f9 0x15443f7853307b6 0x10cc48683c50b1e 0x44110801b0c82)) (q (w 0x10c414b8223002e 0x30da1e2c31903f2 0x136c11182210f32 0x88c61b84cd13fa) (w 0x22e2219c641052e 0xeac1d88823173a 0x5c00882210036 0x23f2110c3a3043e))) (q (q (w 0x133420c8b210a0a 0x244437d890d0aa2 0x190421988f10442 0x7e4111821d0526) (w 0x5c52f83c50632 0x8862188223043e 0x88c10e82930a09 0x154415383528447)) (q (w 0x22c18243c58976 0x2602219c27d0b6e 0x14943f744db8cf6 0x5c00d80110056) (w 0x10ca282c22111da 0xa5c10f821d0526 0x23b428284ce8527 0x14b443a42978442)))))) (q (q (q (q (q (w 0xd7c00188d88867 0x149447a88f11206 0x88447684330a3e 0x88414988ec8867) (w 0xa5c11142218c82 0x8843ed85e711fa 0x190400b80110036 0x147447c40178866)) (q (w 0x14a41ed4221802e 0x5e110801711f2 0x952110c5211119 0x208a111c513002e) (w 0x884111829386ae 0x5c232845f08b2 0x176c16c863e8443 0x136c3e342238bbe))) (q (q (w 0x209214bc4f30a1e 0x11941ca852d06ba 0x10ce00b845f08b2 0x14b44128be10525) (w 0x117c232839507d6 0x2f6a149c01708b2 0xcdc1f7829307d6 0x1e642ed44cf802e)) (q (w 0xc3c3498bb50bf6 0x190454884cf1046 0xfb41f583e907de 0x20a400b845908ca) (w 0xa4e36082930866 0xa4c3f9852508e5 0x117c23283950442 0x1f6a149c01708b2)))) (q (q (q (w 0x17942f583b716e2 0x116422f83e908ca 0x20921cac293002e 0x954411852706ae) (w 0x8844d6801f0fde 0x5c232845908be 0x10ce1ca831d0f6e 0x133e21980db0fb5)) (q (w 0x149c41284330a25 0x17fc61583b689b7 0x2f412543b78bfa 0x3bc3138a05160a) (w 0x154425d850f143e 0xb1a125c30f0d2e 0x1a9c1db824b099e 0xfa41f7830f0d26))) (q (q (w 0x1344219839507da 0x1fcc14989ad0fde 0x119411084db08e6 0x92e00b845f08b2) (w 0x2f6a149c6970ef5 0x5c21983eb07de 0xa9c391424b8496 0x95427a42c78976)) (q (w 0xe5600b824b1052 0x20a21dbc5270429 0xe543ed824b06b6 0x19ec33780f28497) (w 0xe5636180f38cfa 0x2cc450b8047174d 0x153c2a284bb02e2 0x46c410417187f2))))) (q (q (q (q (w 0x53c41043ed821e 0x2144104433828a 0x1a0c3e2407d80fa 0x1a5c3a383270cfe) (w 0xac2a889d6810b 0x27bc4be84ee864f 0x269222cc69b1486 0x1742fb44658a4e)) (q (w 0x2ab405c44739222 0x17840b9826701de 0x1d143f884190e3e 0x7ac18784bd12ee) (w 0x13426187f4899f 0x11ac133827f0bc2 0x49429189bf053a 0x251c12e830f0a36))) (q (q (w 0x168a26dc95f1222 0x1e43f88b5b0796 0x44c0b987f50e3e 0xa641b384df01de) (w 0x2654267886d09b6 0x4ac12e89b30a4a 0x24444a383fb024a 0x23540f5851b0e66)) (q (w 0x148c4df895f08e6 0x1d1413181148797 0xc044ea85e50976 0x1bc13f886d05c2) (w 0x1ccc0f583cb00c2 0x11cc12e812b11aa 0x2654488895f024a 0x26cc29189bf0a4a)))) (q (q (q (w 0x104383406f8a36 0x1e603c8aa083d7 0x8cc4e482a500dd 0x251c4d2823b0472) (w 0x224a037c4651126 0x1741a5426395f6 0x1194037826280bb 0x98e30a85c880df)) (q (w 0xf2e2bb84ad0e89 0x269403785270325 0x37407181ba80df 0x109c03d845281c7) (w 0x64e0fe82b880f7 0x6ee0de83bb0385 0x6d62d881b508f5 0x70e22b84610add))) (q (q (w 0x1c1a15cc5790d95 0x3cc14943bb8dde 0x13a428f846688cb 0x11ce5128945126a) (w 0x251428183b708cd 0x11ee290887888cf 0x27f401744cf83f2 0x5021f0c51507c2)) (q (w 0x57c1d188bd0b02 0x1a3c313819d13fe 0x9741f08a510bc2 0x133c6248667128e) (w 0x119c49c852110f2 0x1c0423989430976 0x24e423d8ad9128a 0x147449c446788ce))))))) (q (q (q (q (q (q (w 0x2514233813a88e7 0x119e33b84ee8277 0x172c2e6848107ad 0x119c24d43d7847a) (w 0x30ac5218a1107e2 0x24f42fe87e70fca 0x1a5c1e287690b36 0x12ec09d86a90aa2)) (q (w 0x14fc24d893c88cf 0x1f9c3f28a011422 0x1a8409d86a908c6 0x1ac2f2844888c7) (w 0x126c2cb893d07fa 0x27dc5088497159e 0x24fc49887e50fd2 0x155435084bb0d52))) (q (q (w 0x112609d84630a8e 0x2fa4079826b1439 0x1a5425d85eb0aa2 0x19dc16640f38bfe) (w 0xb3628d893684d7 0x118e2bc86970ea1 0x154434b84d117bd 0xdd6075837488f7)) (q (w 0x2eba233c467126d 0x194389449b8d02 0xeac5e2406580d6 0x136e15580f6899f) (w 0x1b6a03ac0cf00e9 0xec437340cf8cbe 0xfcc59b44f58b02 0xba617486e487e7)))) (q (q (q (w 0x14162be84ad0b35 0xd2a283c08316ed 0x60a287c31702b2 0x16045a241838eb6) (w 0x17c0c881d88a23 0x7fc0ae80ad08da 0x2b60328b0c80bf 0x10420c8c2dd0c7d)) (q (w 0x220201dc03b0906 0x76649a88a5022e 0x28444fb86a1027d 0x6aa09fc5790b46) (w 0x28120d5c367055a 0xab611c825d1306 0x23c456381ab04f5 0x105a236c25d07f6))) (q (q (w 0x18fc5f3807b08ae 0x29c3328987067a 0x5844a089970bc2 0xc3c26f80dd0fde) (w 0x8ec11c8bb104ba 0x11b41198b7f151e 0x23c41fd81ab059e 0x11b60fa89f080f7)) (q (w 0x14422b849d096d 0x2ab417bc2f7133e 0x149428d8c370d1e 0x12de0448b5a8907) (w 0x2f2a289c15f0339 0x280a299c42f0942 0xaec563453d884e 0xd3a29fc2410b96))))) (q (q (q (q (w 0x152e13089d905ba 0x27722aac36714b1 0x386070855501ce 0xdac1b88abb14b1) (w 0xc3c2d880e10d26 0x98429f829c81c3 0xdae070801b0b62 0xdac18780dd0695)) (q (w 0x172c15d83328a7f 0x99c14e45558482 0xdac2ee853f0aaa 0xc3c2d8801b01c2) (w 0xc1c1848afe8037 0x139c58340e1848a 0x185c2308333053a 0xc1c2e5842f0612))) (q (q (w 0x17221b5c00d048a 0x184c1ce80cf0932 0x10ac2a5863f153e 0x9942ef85dd00b6) (w 0x16c4511830f0a7a 0x1fbc0158820819f 0x2292067c01b019e 0xe764ca88c51626)) (q (w 0x2a7c130804513b1 0x91418383090666 0xc3c2d880cf001a 0x188c1c9829c808b) (w 0xc2420685550666 0xc1c1b585cd0b96 0x87c13283eb048a 0x16c42ee85db13b2)))) (q (q (q (w 0xdda067c01b061e 0x18e454780eb153e 0x288c02285370d66 0x116067830f0b62) (w 0x9145cb853d0821 0x116c3118a910b96 0x16c438b869309ce 0x18c4022801b061e)) (q (w 0x14f41f44045819e 0x15542e6803f0612 0x6c18785b10482 0x936187824c86d7) (w 0x88c1bbc65f0b91 0x9341f5845f07d2 0x114067801b0b62 0xc3c2d880e106d6))) (q (q (w 0xfac183842e808b 0x18ec2a585df00b6 0xc3c2d8804504c2 0x172a022c0cf0036) (w 0x87400b89090cbe 0x1162d880cf008a 0x62067c4f907b5 0x1a4c26e829504c6)) (q (w 0x10bc02d834f06e2 0x30b414e830f0bb2 0x11406785b11752 0x25641f440198c66) (w 0x2e5c1bb40e18b9a 0x642ef826501c2 0x114067801b0b62 0xfac12280e08033)))))) (q (q (q (q (q (w 0x16c42ee85db04ca 0x93602280cf0036 0x914131c24b1019 0x13ec2e6429581c2) (w 0x2a3c34982410aaa 0x152c1a789fd0dee 0xa5413285df00b6 0x33c00d830f0b62)) (q (w 0xdda067c24d008a 0x9340678019080e 0x176a00cc5b1008a 0x2e5c1f585c90cbe) (w 0x6c0708295048a 0x197c2ee40458b62 0x87c00b890909b2 0x280a022c5b1008a))) (q (q (w 0x18cc31140cf885a 0xccc2e580130726 0xfa401f8b97081a 0x197c406403f8b62) (w 0x17342e482450442 0xdac14e87ab007e 0x177c2ed84cd04c2 0x33c022801b061e)) (q (w 0x188a01fc5b10032 0x1a4c13081cd0da6 0x4c3d584e1053a 0x172c184840d0666) (w 0xdac1f582450b9a 0x33c022801b061e 0xfc21484250b62 0x5340fb40138032)))) (q (q (q (w 0x10940098011043a 0x640678045007e 0x5c48440118b62 0x23140ee89948027) (w 0x2b9200bc9931312 0x5845724019829e 0x2c1448286068037 0x47c131403f861e)) (q (w 0xac44240458222 0x1bdc1a740e19106 0x201c1d9414d8d26 0x51e0a3826283ef) (w 0x16c13282a91281 0xf8a0a3c263028e 0x96453b421d8226 0xc2442a887f0bba))) (q (q (w 0x12fa10fc5b10476 0x7f408b89df14e6 0x1a1c35d82fe848b 0x1de0a48076849b) (w 0x5260ca82c917c5 0x4a132c3870025 0xa6c00940f181e2 0xa6e0a98432852b)) (q (w 0x7a08ec11d0439 0x1a94191421d863a 0xb2609184888553 0x69a0efc6a303bd) (w 0x17bc1b941a78d36 0xc1e20d83ca85ff 0xfa191c3f908b1 0xe7c47f403f9652))))) (q (q (q (q (w 0xa1e35082868667 0xb92028c29100a1 0x1a8402c428b8516 0xb9634d839480b3) (w 0xa5a145c28b051d 0x1794118428f8d2e 0x32416880b48463 0x3941a340b581a2)) (q (w 0x97407e853d07d6 0x4c2d888c10e5a 0xd6415e81ba81cb 0xc5c1948262852f) (w 0xb464cf8518857b 0xc9400a800d028d 0x8ec1d041478b62 0xba2192c5b116e2))) (q (q (w 0xba640884550b06 0x172c01b86610501 0x2dc411d8325043e 0x28fc174421f8b62) (w 0xd3e25a894885d3 0x13bc016835110f9 0x2f7c55787e71486 0xd662a884d1179a)) (q (w 0x1a3c18a8adf0539 0xbfe1b182fe862b 0x186c0b3828313fd 0x13441cc4363801e) (w 0x24ac0ba8b1c86d7 0x199a1b8c52b1122 0xf5c0cd8373864a 0xc2f289c70b62)))) (q (q (q (w 0x24ac4e685231346 0x1c142ca836d06e2 0x22421b8c9931362 0x147429483710a56) (w 0xc5c13b437181b6 0xec413b88d286ef 0x3dc4eb42778746 0xe1e48689e50d42)) (q (w 0xe4e12e864b083d 0x271c00881011289 0x14b4448439592ba 0x264c1d0c35f073f) (w 0xe5649583950bd2 0xe541d9c3551255 0x26f42bc84ca872b 0x189c15143cb86e2))) (q (q (w 0x10645cd85e113ae 0x26f44fb8a110a76 0x8b2151c3cb06e2 0x9040be43cb8976) (w 0x19bc05b424184e6 0x22cc3a981f507c7 0xdc44de80ef022e 0x101e08b878907d3)) (q (w 0x6f43eb81ef0305 0x5e401c89e511a6 0x4ac0a5814514d6 0x22cc08b803f140a) (w 0xdc44de85430aa6 0x234a0c1c3b312ba 0xfc095814b0656 0x14bc13b818307d2)))))))) (q (q (q (q (q (q (w 0xc3c26884e90a06 0x1a841d9895d0276 0x26f43208b150af2 0xd7c448418386e2) (w 0x24ac1d08182837b 0x2f7a0c1c92b06b6 0x224407781170f12 0x1344095812f007e)) (q (w 0x15ec1d9895d0276 0x4be1b889bd03de 0x203c06b83ad0841 0x290c3d882bf0732) (w 0x1cf4033806d0eb6 0x1fc43f385450a9e 0xf2c5688115060e 0x15ec0f7812f067e))) (q (q (w 0xe54268897f139a 0x271c34d892b05de 0x4ec1d9895d0022 0x274c1b889bd0976) (w 0xdc4560406d8306 0x1c2c44840d78306 0x445b0806c825f 0x5ac592813b0d0a)) (q (w 0xecc4ae8431025e 0x14b4097406d81ae 0xa036c06d1326 0x6ea06bc06d139a) (w 0x30ac2e5803b046e 0x2d5201dc5b1052e 0x264c2f289c7028e 0xdc432087070a06)))) (q (q (q (w 0x224429680d700da 0x4343a988b2825f 0x4361b889bd01de 0x4340c0814516a9) (w 0x29d2086c8910d3e 0x34409584ab05a6 0x8401e80390302 0x26f458a857912fe)) (q (w 0x224180828106e2 0x274c1cf89931122 0x97c3f9402180da 0x22425b810d0042) (w 0x2c544e9889100da 0x2dd41744021825e 0xfcc38e841b086a 0x1f9452189f71422))) (q (q (w 0x134425e85a30fce 0x3462bc86a10d3e 0x1b4281890d0249 0x162c29682c4821b) (w 0x434095814b11a6 0x2c54010835112ba 0x4bc4488371137a 0x1c7421c859c8043)) (q (w 0x1f0452189f70fce 0x293438e410d8af2 0x4342778435087a 0x2ae2086c57909a2) (w 0x4e40684147825e 0x21ac16288d30b16 0x154c459820703fa 0x25fc4e68993021a))))) (q (q (q (q (w 0x14b434f8371137a 0x840a389d701ae 0x7d4010c891025e 0x6da068c371137a) (w 0x16c41eb87f307aa 0x1c1c4e3880b03ca 0x7bc2f2886b11a6 0x27344e9800303f6)) (q (w 0x1b4448852d1326 0x2d5206bc371137a 0x21ac25b806d04ba 0x26f4036889103f6) (w 0x34445980d706e2 0xc92010c35d0042 0x271c068c5b107ae 0x35e4e989930bca))) (q (q (w 0x4be0368b1f04fd 0x9cc02282330351 0x14b410b40458a32 0x13a44e6801f01ae) (w 0x4e603680210276 0x25741fd85a703a9 0x14b4448812f0272 0x13a44e6801f01ae)) (q (w 0x84036813b0e0e 0x1bc4543412f86e2 0x4bc2278b1d07f6 0x35c29688910e0e) (w 0x4ec27489cd003e 0x35e1b8806d0042 0x168c13a82a30fc9 0x21ac162833103f6)))) (q (q (q (w 0x122c044810f0626 0xd5c1d58891011a 0x35c37e89d70af2 0x26f4010806d0276) (w 0x5fc01f408d86e2 0xa2c1ee412f82f6 0xa1c3ca84b30d62 0x15142a7858b0762)) (q (w 0xe1c55788d30fae 0x2c14095818f06f2 0x13444bf860714b2 0x275c2bc86a10c82) (w 0x7e418780d70dfa 0x21c21889bd1122 0x4bc297808b10d6 0x13a428183710276))) (q (q (w 0x844e6808d12ba 0xe8c1f1413980da 0x22cc4ee85530ea6 0x4e4077811101ba) (w 0x7e4043807f0fe6 0x257409788910a5e 0x1a842748503011a 0x35c37e89d70af2)) (q (w 0x26f4010806d0276 0xf8c129407f86e2 0x22ca043c5790d42 0x96c043855305e6) (w 0x26f44ee834b0746 0x35c37e89d706e2 0x8409d830f00da 0x83c0e0408781de)))))) (q (q (w 0x1cc53b836f13e6 0xd042eb83cd08a6 0x162425582f904b6 0x47c2d187f3031e) (w 0x154c4fb88b30fca 0x37455789e50a86 0x134448680870256 0x1bf44eb85790d42)) (w 0x4ec187807f01ae 0x5ac29789bd03f2 0x84274850306e2 0x7380da)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,761166618121920597),(2,1491011),(3,572025878662783007),(4,76473007717342780983779497),(5,1769950938648330244),(8,15369429173),(9,1966243),(11,115461787854211297901264968),(12,100617260572807),(13,118209782366343),(14,119860593524883),(15,6235476935654773530676),(16,1134975281657454645),(18,1148555357825917087),(19,13356032097),(20,130857253134505),(21,16979255381),(23,130854165987478),(24,515044718053547161499015979150),(26,96768366002309),(29,343044507341396075581234760853589404655764),(31,100617461874836),(32,9334867748498441519252),(34,5172608720905233881347554312183965),(36,100065826488374),(39,15167725703),(40,8892294527111382032553),(41,1376296),(42,6641544022998964535348),(44,15237834854883887161431),(46,76773541855591934098178174),(47,36890438091371539232572340068531896455),(49,14020097521899197399100),(50,14647043593583743614985),(54,1134999473396310101),(55,139649050722388),(57,76169078815157135740674073),(58,163420175329391131706479656964),(59,5903674260050381250695),(60,96768365830279),(61,7822243745502340653140),(62,7895967656007152246870),(63,1134982430966079573),(64,5903665252851260727429),(66,37782326446705681499455508),(72,1445708812874547232),(73,12544240884268099248148),(74,623994323798635252136325742724),(75,963886881912848481),(76,9298190461721243885704),(77,6678482549341814923397),(78,37783285731457754636484630),(79,626470203544961933733465890961),(80,815247201408360601),(81,1085463728806477957),(82,116560514719828),(83,8412670161343711182921),(85,64685132308770367875653798),(86,2150158270771006149771421596925961),(87,314474553190431071833931874359),(88,6715317487940734992405),(89,113260906021007),(90,515045321926098099812703469702),(91,314473646569853338256736239648),(92,7047471485557815869588),(93,959366238378991749),(94,15973785697),(95,137454323122354),(96,67102393548584484380786833),(97,3874254706129875398127243304894484),(99,51081285320315832667643977),(103,124259243843719),(104,76171182104317894914908329),(105,76471310414191377426645016),(106,25691666153878105062809606),(107,1135039055814910037),(108,117657945423925),(109,1843241),(111,9335079439123485098071),(112,1139528367697231896),(113,6936696433976968110220),(114,76775645014119161047359620),(116,129757741490345),(117,117661972979867),(118,8191322758106854899809),(120,1335422),(121,37783101282034714451451945),(122,628946081741717063397290975305),(123,1148518521837527202),(124,596744831895709421629529645189),(126,9372026979261921812649),(127,63477776521383864889066910461387440160),(128,1376309),(130,12080971928),(131,9408843892471176093750),(132,15717068780757343856017412),(134,2576153253490758199678393177940000),(138,279807698175895012607363776544),(140,689132662241525788),(142,959366236432547864),(146,963870936913952918),(148,85772108308513),(151,100617461899401),(154,37783470270965980770877486),(157,12080611380),(158,12282257558),(159,124834577955048838641868832),(160,38387453493361538668937248),(164,115457101809206639326847023),(166,631421661692140092147467862166),(168,689133764974657566),(171,968373436358566035),(178,963870386419859607),(180,123705259589656),(182,100067638968372),(183,945824577910340334819348168748),(184,33618195134648902717280184904205204275170464309314),(186,117660026478742),(190,6678505071188846551193),(194,4095501482570561929220),(195,2576145827361938038853907807453232),(196,314474552378751811843661570103),(197,5772050456),(198,1270082716897075218),(199,9297983259302731743356),(200,1144046262788145343),(201,8191345248066774179987),(202,14093884498192559169598),(203,4686035998007800537158),(204,100616857968790),(205,8338892201600419700887),(206,100617260703894),(207,100616656593043),(209,2353017033360195295243216618029064),(210,132503365976118),(211,107598235323386772274618404),(212,110512261333127),(213,105016045478050),(215,35666890761360860283920409),(216,139646366261345),(217,9298019300196190748820),(218,15973785726),(219,77076695562125935744524423),(222,138548666662953),(225,1135030266232430748),(227,72845676739065497594904726),(228,111225344864155832655675433),(229,8818476012422328213654),(230,132506319184038),(231,8892168405978568736901),(233,13171484235866900856912),(234,100616656683144),(235,8191322751510859006111),(236,7379368705414207340568),(238,1720444885033213983),(239,1720444882952609847),(242,17114636495),(243,116560514154549),(245,628946083771106649622525001876),(246,1085497264380436561),(248,35062427820024499074736153),(249,50175107423898830956134422),(251,15053047627235354779692),(256,4686035992509906411545),(258,725163659088871452),(260,34155881083312062117519389),(261,14131093233365957648466),(265,12987070831176628568093),(266,139100301754455),(268,9371909860381366173846),(269,76170776262431426907381929),(270,6678482521300979605589),(271,623994626030027098800222707874),(272,968354193227153521),(273,1144046261915730118),(275,309521885896220996390659399721),(276,107598124629397786098835497),(277,100065826373686),(278,250093207855174734044971270217),(279,716156463525953590),(280,4549872033103966266778950729439387015143039042),(287,64684283659450589683835013),(288,631418637717221947807938879641),(289,1062975419295572101),(290,524943402849005674570034913364),(291,810742502202318980),(292,12215189656),(293,80273342496881),(294,1148555905232871586),(295,1026919682631049348),(298,6752269528384962347140),(299,7895918115861831000198),(305,131951194325124),(306,2089123),(307,131403921899695),(309,13023937299926112444489),(310,304562569583731467240044281888),(311,3514711),(315,76169078945777470537695295),(316,7181353014),(321,57732960156126928927121544),(322,125354526933045),(324,51082724346521759719145496),(325,18611342099260499994968271632409772081),(326,1148539962515595423),(327,2535568626940742411793932958859284),(329,309521886043794948981476966473),(330,1335449),(333,824242854582845526),(334,102266259734690),(336,131948912214040),(338,139648178307127),(339,126035128889805808591347785),(340,1540282755446136851),(342,100617462030469),(343,15237834856533154603095),(345,1585320401322975249),(346,125355601207437),(347,139102516584605),(348,314474553190431071833931874336),(350,72543998690987651886293126),(353,1022438075987558469),(355,37783101282034714451451974),(356,125908377051269),(357,29961965646353279914391515904291907012083186728964),(358,118209580269620),(360,8892222455771368235156),(362,1080989268317118505),(363,9371662145907978174590),(365,819741999438700567),(367,100062001168438),(369,2292174755704676234238832587186217),(370,940872212773717115899065573449),(373,14647106643980540108804),(379,5111763979158655446375539318030505),(380,104465887043719),(383,33854018477709390057422892),(385,1080961229026295973),(387,3579060206902842753046),(388,8449626715836416032917),(389,1139536611954204808),(390,15368822853),(394,72846230064824316528500898),(396,1335320),(397,936859236566106183),(399,123155503644725),(400,1148522919883980959),(401,126034354072506568654004260),(402,8449563658843288051844),(403,9371513496330056687701),(404,125907571646597),(409,983027758704023976658423955460),(413,309519165702428384634585186336),(414,9372026958370261155984),(415,1585320400987488287),(417,3579082729299630284831),(420,7010587001310781128854),(423,12986944723789791436832),(425,1873550777609060432),(428,170160791926406762044994645076101789122588),(433,4340876412918536374530706005606533),(434,103366241001619),(436,1031423831812808851),(437,12544240881519320178708),(438,138546787516512),(440,16913277052),(441,69218825493244765476519961),(442,1017931177758515355),(443,855784545185898643),(445,626473226597592430477972045996),(448,314470925711973432398193434694),(449,6715263414508368502838),(451,56829608440163318211835191152408698902),(454,1585335794821480477),(455,1540353673946251286),(456,1076456529551736968),(457,8892348557661050372265),(459,12986944719391476154397),(462,628933992077827668666894426184),(466,140203101970607),(468,12618144956902162448454),(474,14093884494344268242975),(475,139102516576343),(476,96218610172049),(477,1135039063533551839),(480,15680241428791619616809),(481,104465887019143),(482,37783101282034715055530057),(485,279804977834532950761729048649),(487,279805884528888644087987830792),(488,12987016787982039982112),(489,309519165702428374188352077853),(490,72543998803600184572494024),(491,9298240002969432301701),(493,14362935459),(495,433311053604868139712348897324),(496,9372026971565877289126),(498,99135754586070623149301765),(499,968366839288701063),(501,896305396087570564),(502,7896021699202881994838),(503,124804368744580),(507,12618104422856248205331),(509,104465887043753),(513,6653437518338606477285825278672902),(515,2810140284873017088172759186511097889230069822),(516,824251651548528793),(519,111225787599531549271654441),(520,954875284611965060),(521,1026932878649892996),(522,1031448573777313941),(523,1026937276964839556),(529,13134590742770001485897),(535,963883583378350214),(543,309520072655047512638869700640),(545,905316444975431813),(546,20771540473459218784380794667799199812),(548,58655836462208995904539236636945711129),(549,932355636939006097),(550,8707894637619850805385),(554,15053020595190753755202),(558,3481969),(559,932334193106534532),(561,314474552489432276285918461972),(562,309517654655852345189689081929),(563,524940983004865849682832203828),(564,292183169190877664491053039648),(565,837766848812695697),(566,4612235521360111845405),(567,1139510222534189209),(568,60452784995845011189923974),(569,123707138424884),(570,1032513327836991075439786762322),(571,1711436585126035516),(572,2576175536713622981926657091674158),(573,37782510954693660795731988),(574,118208774963240),(577,343044673677457042470742916329455033229409),(579,100617461858341),(585,13577312604388730871825),(586,1139528367697477686),(587,15237582624165011775561),(589,115154464449364470646071364),(599,32039670540121858879045636),(600,6678523079537558454333),(603,1085460430070161553),(604,13577366650332836864017),(609,529902719456665619751582310452),(610,117659019706454),(611,100065759117365),(612,6752192951796724375576),(615,1720444884832075831),(621,9408663733641801932962),(623,846776247426293908),(629,1126024165750956215),(630,1711436586065690677),(632,1531274456545656852),(634,1720444884026662943),(635,554644894855761138465253244950),(642,12987079838376689000521),(643,62870636635070971340005509),(644,1540282755446259734),(647,118209782268051),(648,12987079838376688607257),(649,968374537145360543),(651,122608969900183),(652,815247201408360596),(664,2535603292888619861285517658759228),(665,77078245336349749439611014),(666,3449173),(668,15973376166),(669,12617996332616766767159),(670,124258304319623),(672,1148555905836744852),(677,1031424931928596630),(678,8449572666042677010583),(692,139648178307113),(698,119688342092277903713206338),(706,945889557857643590370040889423),(708,7342628397935618048132),(709,4685909891720205819926),(711,12987016787981905764384),(712,15369535652),(720,855784545857036423),(727,1878069770868924493),(730,124259243729031),(731,11812544675),(732,15385147560759206117436),(737,55012803184930330922893340),(738,100617260621959),(743,1531292599292960835),(747,139650795937950),(762,9298240007366002417800),(763,6752283043033209102486),(764,279807395833728110513388732462),(770,32039854985043498058178566),(771,1144014922813980820),(780,100065759117353),(781,963857191877664901),(785,1135039063399170220),(791,110512731136135),(799,1144046262788145326),(801,140200014848150),(804,119687567288493311217205314),(805,1017924028986687657),(808,14093884482799195054142),(813,138548733771848),(819,12215287833),(828,17114611887),(840,855784546662342809),(858,309521886338924840862301519904),(863,132503365992502),(866,14020088513050675290157),(871,12214149145),(872,257522057164249056065618214932),(879,1544788004811014176),(881,1585320401323089951),(883,1720444884026638398),(886,38388006895679902000422967),(889,4605276765716465124106420426129301742576713772),(900,77078245444448234050519202),(901,138549740404761),(903,38386973855493775927328800),(904,139100368904339),(907,1148555905367113890),(908,3514697),(909,1135012122142802076),(911,3547417),(915,12987070831177568526367),(919,12544240884268099321929),(920,810733705034899477),(921,1144031963700273247),(924,115465033918161135642271766),(925,14093884498193632993367),(929,3121493),(930,29319919505397767626555414),(935,4169450606599229636625),(938,3547421),(944,1135039063399170237),(954,103366375415941),(955,1842030525603495980),(956,1843368),(959,123708884181126),(961,881448370804924729788667109449),(962,8855464086055177527368),(965,140201021530278),(968,1144046262788145329),(970,3547457),(973,3252551),(975,1148555358832550047),(980,3481929),(982,1031427681311695017),(983,14794766178158820032578),(986,1589822351347335190),(989,63145550647122476797166260155119534116),(990,13134604256868827963428),(991,815244452427931781),(993,292183169117068167445876023318),(996,314474553079768617940953825316),(998,132502896582792),(1000,309519165702405850142901403680),(1004,100067639189659),(1008,67706598221985866740383840),(1017,1134987379439861884),(1018,1143994578694602878),(1021,3449189),(1026,38387748641265069089865760),(1029,6235715655576511996049),(1035,104465887019183),(1036,279807093712985204193264795680),(1040,963850593599782998),(1041,819735405523927094),(1042,684627416702812184),(1043,1008886589873487968),(1044,810728206269186100),(1048,38388006841633956014825492),(1054,123707138637876),(1062,725163654659670032),(1083,124258102878343),(1087,76171218997788997823201428),(1105,881448370657337264748827418629),(1117,38388006945224996063715360),(1120,125907370434729),(1127,959367338091905181),(1131,115465033918161135172050969),(1133,1720444884563640379),(1137,1022438075987951764),(1139,314474553264276597673174933536),(1143,102763306875732796166021140),(1163,15089828501747556081668),(1164,14294892568),(1165,86871619936289),(1171,6235715653377287422097),(1177,138548733771862),(1184,109413689344135),(1205,824258248953725061),(1213,815249400700018821),(1218,8412530535465772695652),(1231,132504440135849),(1244,77076400513297743734030366),(1256,1139542110049312935),(1262,104465887043734),(1263,846776247090651269),(1265,4686035992510107934751),(1266,12618104422856248696854),(1267,6383316631413488566420),(1269,37783101282031965672382500),(1270,1720444882952806462),(1271,3416421),(1275,3383639),(1276,139649252048951),(1278,1144046262788087982),(1279,104465887019177),(1280,3416445),(1282,100617461989524),(1283,309521886338974382107604516896),(1284,37783433323428041827393568),(1285,131401304367238),(1286,12544308438262644121620),(1288,3383679),(1290,38388006981251043833643039),(1291,13577312604388730724423),(1292,314466089897960451398019842079),(1294,2535603292889062655211326757535792),(1297,1139536614974202029),(1298,98961684234292),(1299,10268344392),(1300,5637734424),(1302,6443040792),(1303,1585355586030764112),(1305,277332120402534598015944507438),(1306,1585320401323032593),(1313,3416405),(1320,124258102993065),(1321,3514721),(1323,29319919473862673959354400),(1324,103366375415956),(1326,1720444884831944759),(1332,98966314745908),(1333,76167972019532010070442038),(1335,115457101795695841518559319),(1337,6235720160275651002503),(1339,851279847053607069),(1341,117110606307475),(1342,1135007172124975158),(1343,10268360776),(1344,1135017067729715261),(1347,130855172759721),(1350,9371648634557662142485),(1351,1148522920622260386),(1352,9298240002969432588484),(1353,287231408959917638049996210196),(1354,3514709),(1363,9408663735841026490518),(1366,7859128224801036189853),(1367,292183169190877664491052728342),(1370,13577312604388730732585),(1374,9371909852130196578344),(1375,124807187701924),(1379,103366375415972),(1381,3449175),(1382,17114734818),(1383,3449161),(1393,124806717800596),(1394,100617260548231),(1397,6715425574331791884309),(1399,98966247497752),(1401,76775202085084813036077206),(1402,309521886338924839761984585760),(1404,257520848017045989605989679112),(1409,4612222006162847604756),(1410,99517749108884),(1414,14610298737421724516418),(1418,8456732784),(1421,109962437656601),(1424,279804977834523939713378205728),(1427,287231408701640696420439924756),(1431,126035128867289459990429732),(1433,900799097895395409),(1434,12215189529),(1443,62870046267194771252543621),(1444,4686035992509906411542),(1448,1148518522441425049),(1451,3579060210201847570461),(1452,140200014921903),(1453,1085460430070096008),(1454,100617260753055),(1458,107600485893721058859302980),(1459,968382781602914387),(1461,64079746868077093224218708),(1464,125907236200617),(1471,860288145685758111),(1473,12987070831176964505632),(1474,1711506404651393084),(1477,1711436585663029340),(1480,6678405983748827086872),(1483,108312969494662),(1492,132506319249583),(1496,100617462030486),(1500,8412562074958963245224),(1502,1085485719441686679),(1508,8264965591174996852832),(1510,12987070831177568526368),(1511,2576175539736011349469669791891476),(1514,1765458338164301830),(1515,999917328065151126),(1516,959366236432547868),(1521,14093884498194169970782),(1523,1144046262788169902),(1524,37783101282034714451451940),(1531,4056900392826512081655089433968712),(1532,12544240884268098854917),(1533,17114710242),(1535,981886983952621719),(1536,304568916554973918433837842454),(1537,12986944728737324933137),(1538,846776247694631065),(1549,279807698175895011507852148768),(1552,100616253898804),(1553,8412530547011919970436),(1557,15839568068),(1563,15973761121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1524031 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed41ee84910515 0x211c2c583b109ea 0x234c2a2854f0f2a 0x63c55787d704de) (w 0x25ac0958379070e 0x1cc3038a59160a 0x5ac0fc852f0862 0x1344274850312fe)) (q (w 0x275c2bc86a10c82 0xdc44de80d70dfa 0x844e6813b061e 0x514535407380da) (w 0x101c19b860712d6 0xc3c039889104ee 0x1bf44eb85790d42 0x84036813b01ae))) (q (q (w 0x101a039c371137a 0x22441d585790d42 0x275c039895d06ae 0x8409d80d70dfa) (w 0x196a043c371137a 0x7d44e3869b021a 0x1464459887f0aa6 0xd5c44880870f9a)) (q (w 0x275c03f807312ba 0x4ec00f80d70dfa 0xdc44de806d0042 0xdc44de4021939a) (w 0x268c010893280db 0x17a457c40738a4e 0x29fc25e83f900e2 0x7ec4d4835f110a)))) (q (q (q (w 0x1fe2bc814880e3 0x24ec0798527126d 0x4ec1348779020a 0x21e134810514d2) (w 0xb32046c1f91705 0x156c14940d78aa2 0x14a42a640f38c12 0x17942948934821b)) (q (w 0x2374092810d127a 0x24dc06d8913003e 0x21e449f86670a46 0x11cc41e85030a56) (w 0x7bc2c080b681b7 0x24ec06b813a821b 0xa9c3f340d781b6 0xec408641118b1e))) (q (q (w 0x7d41c583d28273 0x15ec3da86e2828b 0xddc0408828828f 0x22f444e81b70296) (w 0x7ec0f781f510ae 0x189c3788c1b03c6 0x7942d880bd07aa 0x4ec29389370aa2)) (q (w 0x36c49d89430976 0xbbc2f5893d126a 0x24bc37e8943010e 0x422040c93506aa) (w 0x2834277850b005a 0x21044218a431596 0x52c0cc829f02de 0x24bc20e841b117a))))) (q (q (q (q (w 0x65c236813908ce 0x1aa435085790dda 0x154434b816b126a 0x134406d893b0276) (w 0x148449c8527126e 0x24bc0cd8642805b 0x10d429d4109928e 0x1f9452189f709de)) (q (w 0x5fe268859b0fce 0x3ae07587d90d25 0x282c05980570bbd 0x3ac0ed81e10406) (w 0xcdc1a188bd00aa 0xeec37886eb0212 0x7942d880bd07ae 0x1bf44a185e5127a))) (q (q (w 0x251c0408913003e 0x24dc2a884d1005a 0x24fc29085271272 0x4ec06d893b0d82) (w 0x11241e8401f926a 0x36c49d857903f2 0x244c0cd8124805b 0x23741ab892f06be)) (q (w 0x1ddc0fb405590f2 0x19dc1d7872f09de 0x30dc3138be30dce 0xdfc1c48a431422) (w 0x22ec35a87e70fca 0x7e449f8467179a 0x24dc34b80db1276 0xd3a02bc13b0d52)))) (q (q (q (w 0xc3449e40818fce 0x280439784ef0d86 0x24dc34b80d71486 0x20a2059c13b0a36) (w 0x17dc28782fd006a 0x41446e815f04ba 0x199c0678581117a 0x35c02b80db1276)) (q (w 0x251c38388790a36 0x24d409d80db0d82 0x1454460405780aa 0x41433380eb8c86) (w 0x2b344a18111127a 0x146c06b893700ae 0x7e449a813b00aa 0x15606d893b10f2))) (q (q (w 0x146c06b8111126d 0x36c49d81f90276 0x2504261882880af 0x1bc41e38a870c36) (w 0xd5c497864313fe 0x24e4297802d128e 0x24ec043891300ae 0x1a3c43c893501b6)) (q (w 0x7c02a85b1127a 0x9ec21c8b64805b 0xccc180850907fa 0x210c58688571596) (w 0x27450487f7097a 0x15e415781f3032a 0xe8c18386a90d42 0x1bf44ff812b128e)))))) (q (q (q (q (q (w 0x24fc46e825d024a 0x1a5406d893b1262 0x7e408289390276 0x24f406d893b10f2) (w 0x15e43c86671286 0x2dc3f386770165 0x36c49d81f9179a 0x1aa428d893701ae)) (q (w 0xe8c45e85810276 0x199c08289ff0a26 0x250c02b86fd128e 0x1a3c2d685b1005a) (w 0x24d406d893b00aa 0x20200fc01f10f2 0x135c234402d8b5e 0x1a5422240558ae6))) (q (q (w 0x4cc092892e80af 0x244c49c88dd0256 0x147c296887906be 0x14b40b64081803e) (w 0x8d42214087803e 0x16840aa88290167 0xf1c12e812501ee 0x251c1af891311ba)) (q (w 0x21e40fc84d10e1e 0x2040a388bd0a5a 0x24e42188a250aa2 0x24ec09d801f0a3e) (w 0x239a040c08701b6 0x1bc44a385790d42 0x2a1c3478627068e 0x1064043825d14a2)))) (q (q (q (w 0xd7c0fc89130102 0x14b4512893910f2 0x24ec00f84310a3e 0x5ba00fc13b01b6) (w 0x8dc20440818d8a 0x23c01b8242810f 0x75417d82b1089a 0x3dc11b808704f6)) (q (w 0x21e12e88c100b6 0x35e14e871709d5 0x1cba06dc5471465 0x44c1f74109895e) (w 0x2afc20a83348267 0x140429284128277 0x2abc09589dc82db 0x67404380fc8303))) (q (q (w 0x98a043c25d068e 0x268a07ecc23021e 0x6d20c1c9b10042 0x564131418f8c62) (w 0x1cc44841b582c2 0x4940a58880836f 0x5c1a8894d06ba 0x1aa4276882f1422)) (q (w 0x13a40c186ff132a 0x13a40c185ff0bca 0x17d20ddc6410026 0x125422882810cd2) (w 0x172c27f84810612 0x253a0e0c5b10b22 0x21041f884ff0b72 0x189c32f8a6f0b92))))) (q (q (q (q (w 0x254c35486a1186e 0x76e2d887050d7e 0xd744a9852b10f5 0x13fc4a780850aa2) (w 0x1dfa0f0c38501de 0x14ac1118127002a 0x2142a889530dfe 0x7c2d880ef129e)) (q (w 0x5429384c6802b 0x76c0f08a9108ae 0x25442d8895d070a 0x8ec00f803d044a) (w 0xedc24a40158382 0x25440e0823b002a 0x172c2058622802b 0x254201ec5b10b22))) (q (q (w 0x30dc4a940858e76 0x49e2d887050cbe 0xc0c411804f0195 0x29ec05482110f5a) (w 0x12a40e5829d0276 0xb644e88457093e 0xea420c85df0446 0x1ce4537812b0cfa)) (q (w 0x1f9445f89f71422 0x15e40a085a30762 0xadc164895f0d42 0x165447081f90df6) (w 0x12ec43d8c370c4e 0x854511870112b6 0x16c4293851b12a2 0x2a6333887a809f)))) (q (q (q (w 0x253402784950a42 0x16c400482488197 0x253402784950a42 0x147c24a404f8196) (w 0x147424a40cb8a4a 0x32c02789530a46 0x7063bc8952809f 0x13c2d883d706e5)) (q (w 0x14ac43d85230a52 0x254c38281c112a6 0x148442080848397 0xd741c2887b0b72) (w 0x172c1f8823b003e 0x2b344af865f0b92 0x30dc313804f12ba 0xea042c5b10396))) (q (q (w 0x16e423f87e7145e 0xc942a883f10822 0x10fc0f1803a83b7 0x30ac54885fd090a) (w 0x2d5c1c2889f03b6 0x253419284bb003e 0x14842968951002a 0x72c4ae85510d2e)) (q (w 0x256c2d8804f07ae 0xc9201dc94f010a 0x76e2d88b710436 0x131a0f0c52d098d) (w 0xf5c0ed801f0076 0x13c4a785b1010a 0x172c11d86668077 0x165402787070cbe))))))) (q (q (q (q (q (q (w 0x21ec2d881cb186e 0x2a2042c03b0a4e 0x81e01d81f78a4e 0x137c2e582bb0079) (w 0x1bf433c82070476 0x13c2d88015010a 0x245200ac03b0a36 0xee00f801506b6)) (q (w 0x21ea01ec551129d 0x542908085966a 0x1cec10585c8840f 0x30dc31386bf024e) (w 0x257434b85b10396 0x2052093c4d1009e 0x28740e485fd08ea 0x256c17784bb0bd6))) (q (q (w 0x30dc313894d024e 0x5448a85b10396 0x1344027895d0d2e 0x49e1038951129e) (w 0x14b40e4c0150491 0x922093c1270417 0x54093820f8a4e 0x227c12088be824f)) (q (w 0x17ac60d81f503de 0x82c4a6852f0976 0xbbc31c859511c2 0x1aa44af818f12b6) (w 0x81c00a8915024e 0x16c461b86270076 0x83c027895d0396 0x149c0e44015802a)))) (q (q (q (w 0x257400a8551129e 0x7a00ac1cb009e 0x13e008803b8202 0x19942db83150725) (w 0x7a093c5b11752 0x294441418f86ba 0x30dc09381008393 0x72e008801f0b62)) (q (w 0x4040cdc19b02e9 0x16c40088207803e 0x1ae427280be8417 0x91c0738348817f) (w 0x164430e8a8f01ae 0x2fc00e84051856 0x442d881e5074a 0x72c383401d862e))) (q (q (w 0x14f4131801d0b2a 0x72c00985b10416 0x53437a80ec803b 0x1a4c04a84570c7e) (w 0x98c18b84e30a96 0x147c28d80cf036a 0x72c2d88c37003a 0x164411e8100803b)) (q (w 0x4400f801d081a 0xdc0ea8100812b 0x16c404a8a91172e 0x74006800f0396) (w 0x39200ec011003e 0x7402783290df6 0x66c07583e0809f 0x2562d8825d1182))))) (q (q (q (q (w 0x4400f804f0202 0x5400e8701002a 0x540088104803b 0x2fe1ad8920809f) (w 0x4400f804f0a56 0xaf2008c015003a 0x4c04a80870a7a 0x540088029024e)) (q (w 0x136c0ea40118b62 0x192c251844f0f22 0x9740098a510bba 0x6a40aa83ee802b) (w 0x97405982ab0bae 0x112a00ec68f13fe 0x2dfc182861b082e 0x18fc22b8013003a))) (q (q (w 0x1a3c13389ff0de2 0x4c0f5824e803b 0x55406e85d70053 0xd413d862f07de) (w 0x97413386f1003a 0x5d4294852d0a4a 0x5434789ff0a3e 0xb3c07b8028803b)) (q (w 0x75413f80dd0556 0x109c227836304aa 0x1a3c4ff801d150e 0x14a428f8175002a) (w 0x5612e80130a5a 0x1a3c52885150335 0x190c3788347003b 0x741a6402984ba)))) (q (q (q (w 0x7a00ec25d068e 0x16040c3404f863e 0x220444988710bca 0x13c1ae8889111e) (w 0xab401a801f05c2 0x148428e81d7036a 0x129c31383a304ba 0x2944347819d0322)) (q (w 0xa400e82dd13fa 0x362027c011002a 0x1c1c00f8087842a 0x13f4155837a812b) (w 0x1c1c04a8041065a 0x26ba04ac0130a5e 0x2ce0d3836b0bca 0x26a44e488d71199))) (q (q (w 0x27dc50880170166 0x1d0439f8a4313de 0x2ce2688200802f 0x35e4d489c9119a) (w 0x28444ea88d711a1 0x1b443e085e513ee 0x3961fc84d106d6 0x17942ad84af0da1)) (q (w 0x39413c89af13d6 0x2652035c06b07f2 0x1ac4c488c50166 0x5e00b817301ae) (w 0x7a446480e51189 0x221200bc0d7002e 0x2224447888b018e 0x2dfc0218017145a)))))) (q (q (q (q (q (w 0x37411282ab07de 0x1ec26f832d01de 0x4ac2d6848d055a 0xdc42918595033a) (w 0x4c0d580950e06 0x2944343868f009e 0xb740c8845713fa 0x5400e86270052)) (q (w 0x6ec44740178022 0x20e45c2835d0006 0x1cc41ce836b152a 0x134062825501c6) (w 0xcf42eb824f03aa 0x7400981ab0c36 0x7c1c286990b56 0x1ae00a870306e2))) (q (q (w 0xd74449883110dd 0xfbc01981bf0e62 0x56c0aa81d10506 0x1a3c0ce84d100d6) (w 0x16ac00e80130356 0xdc400f83850b52 0x261a035c0150e06 0x148c035807b814e)) (q (w 0xa1400f80d9002a 0x25400b806b803e 0x64422b80130356 0x27f4528868f0d0e) (w 0x54014801d05ba 0x137a00bc04f0022 0x175c14e824f06ce 0x13412a815501ba)))) (q (q (q (w 0x5c01a827b04fe 0x1a3c0ce825d0026 0x7416e89fd14a2 0x5e00880150052) (w 0x95419e8039168d 0x5e40bd814f04fe 0x5c204819f0296 0x12a4528868f033a)) (q (w 0xb740c889fd17ce 0x7412e80130052 0xcf200bc011002a 0x162413f80390192) (w 0x67c0a5817902f6 0xa612e80130812 0x7c03580870e0d 0x58c06e8a590073))) (q (q (w 0x5400e80130356 0xcc5828038809f 0x5541418b7f0b12 0x12940148013009e) (w 0x16c28a842f093a 0x265a019c015003a 0x26a44d789b30f92 0x23143e488c68073)) (q (w 0x13e46888cd11aa 0x29c2688b4901e9 0x13445a4406b8072 0x21e4c38989132a) (w 0x1ac05380d71111 0x5b402780870072 0x1c440dc870706e2 0xc61bc8031019a))))) (q (q (q (q (w 0x16ac10687110e0d 0x175c127832f0062 0xfac112815501ba 0xcc01a827b08e2) (w 0x7412e80130052 0x127422b812b0d1a 0x5428a842f094a 0xbec047402980b6)) (q (w 0xc612e81d504f6 0x2342019c5e5079d 0x231201cc9af028e 0x2332035c989028e) (w 0x1ac01989a9028e 0x78c030831f0072 0xc415589e704fe 0x14bc28085430386))) (q (q (w 0x4c1f58413033e 0x10bc22b841904ba 0x8d42044031802a 0xc400f40398c36) (w 0xe41f580dd160a 0x1bfc1df83c717fe 0x118401487090df6 0x1a1c346812b085e)) (q (w 0x14e428b805b0a2a 0x5c54385dd005e 0x4412e8015003a 0x149c01e40158026) (w 0x254445f8165028e 0xa63df822e802f 0x253c2b887b51799 0x14cc2e985250df2)))) (q (q (q (w 0x2c1412683210d26 0x7e418980e701ba 0x5c014887b02ce 0x106402d851512a2) (w 0x1b7c2844017804e 0xc141ba80c08053 0x1be414685d3053a 0x93419080290ae2)) (q (w 0x113c13f827d0556 0x4c4a7852f0aa2 0x21ec0fc89510832 0x9343cf402992a6) (w 0x15c409085190522 0x12ec0a28745113e 0x7e40148525129a 0x1064008895510f6))) (q (q (w 0x25744ad8017004e 0x544a8801312a6 0xa6163894e802f 0x2554293852d1372) (w 0xa44a6402f8022 0x5a014c51f0a36 0x106401481c5005e 0x25544ad895312ba)) (q (w 0x253200bc0150022 0x1d144a784bb0a4a 0x51c2bd81ef0aa2 0xa44a88017117e) (w 0x256c4a9895d0832 0x1c1c00a801112aa 0xbe12c878a802f 0x11458181af117d)))))))) (q (q (q (q (q (q (q (w 0x3bc43d84d10aa2 0x1464602894f0a5e 0x254c0098a77155a 0x1a3c43b403192a2) (w 0x146401889df0b86 0xbc00981a114ee 0x21ec07d88ee8073 0x14942968535129e)) (q (w 0x51423b894d106a 0xe453e889f0ab2 0x255434a85ff0a06 0x256c4a9895d0022) (w 0x7e40884039802a 0x25344a7887b0aa2 0x254428f851b0a42 0x256c00889550072))) (q (q (w 0xe600a895d12a6 0xb9200bc0170e0e 0x2bac2f280930e86 0x17fc28f8521129a) (w 0x17fc2f28464807b 0x16c0f0894c80b7 0x7c01e895109a2 0xe140fc833a807b)) (q (w 0x149c292887b129a 0x444aa803d129e 0x7dc4a7403d803e 0x257400b803d0aa2) (w 0x5e00a895b12a6 0x14844a7800312a1 0x238a01ec9570a4e 0x15c08383f10ace)))) (q (q (q (w 0xf2412685ad0df2 0x146414886790c72 0x254429782db0242 0x199c01c84190052) (w 0x51444f803d10f6 0x255400984310bca 0x25744a9895b0022 0x281a014c015002e)) (q (w 0x1d0c477406b84da 0xc453e80b108ee 0xc4c0358571051a 0x113c13e823907d6) (w 0xe420c8027084e 0x134416d81f9003e 0x254443d855106ba 0x149428f852d129e))) (q (q (w 0x17fc0098029129a 0x257400889550d2a 0x5400b895b12a6 0x10645b340178e0e) (w 0x154416383c500b6 0x2ec0998040804f 0x1784347802984b2 0x189c17080790bb6)) (q (w 0x124c32a865d10b2 0x8c446d87768063 0x180c35082e70c8a 0x1a3c12f80288073) (w 0x45431385db0bc2 0x255c00280310072 0x284428184950bca 0x1fac22e87e5092e))))) (q (q (q (q (w 0xa625d85790b46 0xcc02a84230159 0x125c3f389ef0702 0x168c3f289f707ee) (w 0xc635085790976 0x152422a89170a11 0xf94220803107ea 0x125c56780290832)) (q (w 0x168c3f287e913ee 0xadc4af889f0af2 0x140c10a84950df6 0x17944ab80050026) (w 0x256c25d801112aa 0xa600a887b03f2 0x1c441cd89df0441 0x1b6c2fe81708063))) (q (q (w 0x27bc2a18719102a 0x3bc0d38a930ffe 0x16b455f832f044a 0xc42da86870d1e) (w 0x7c444f80a90736 0x146c4a7869b07f2 0x21ec0fc802912a2 0x25342f284bb007a)) (q (w 0x144a980170196 0x256c008895512ae 0x31c4a84017802a 0x148c28e82df129e) (w 0x25544ab80170b2a 0x5600a895b0022 0x2cd200bc55100b5 0x16c1154029802a)))) (q (q (q (w 0xac01084d10aa2 0x540e0801112aa 0xce014887b12b6 0x12201cc0150ef1) (w 0xa6014887b0066 0x2140148527129d 0x2b941254029802a 0xc3c08d810f0536)) (q (w 0x52c5a488cc8067 0x1c6c5dc40418256 0xbe4572815b0bae 0xac4544049861e) (w 0x17141314055914e 0x2d7453b877506ca 0x181a042c30f0026 0x15441914095954e))) (q (q (w 0xac4f281b70f9e 0x27144ea82a10d42 0x2814112892905aa 0x15ec29689910256) (w 0x23444dd8153135e 0x46c4bd80950296 0x4c187801901fa 0x19cc60040a9911e)) (q (w 0x29dc458855908da 0x2a3c34a881703de 0x15ec05486fb00e6 0x54c0a589af11a2) (w 0x46c4bd80950256 0x223c00c80fd0eea 0xc3c4dd89c50026 0x25653b832e80e7)))))) (q (q (q (q (q (w 0x1ca054c52501bd 0xe401d892906be 0xee00880150052 0x412039c01500a5) (w 0x440e2801515e6 0x2b637d85210052 0x220405680271121 0x147c290818b1112)) (q (w 0x9e281803b0022 0xb9400b83f90935 0x17fc2a8851f1102 0x140c0c588890d2a) (w 0x2462056c8890bce 0x5408040b38a06 0x19dc33e81388177 0x224c2a98581045a))) (q (q (w 0x2ec00f86fb01a6 0x220425d80b30392 0x222405688910a3e 0x44013815302c2) (w 0x9e039803b0052 0x72434d83f9164d 0x21bc09480ef023a 0x21425d803f15ca)) (q (w 0x2224438888102be 0xfa056c51f061e 0x2b4059c1530066 0x148408240ad8a06) (w 0x540088027015a 0x1cc1af803b0052 0xac06f81c8804f 0x2b6191835280e7)))) (q (q (q (w 0x15e42d183c10fd5 0x6dc44984bb0bfe 0xb541af88811112 0x92a060c52501be) (w 0x308c09081130092 0x2140944049861e 0x34091803f02c6 0x149c0608049001e)) (q (w 0x126292805301be 0x14c024835f1231 0x1ccc0f78a188093 0xde40a584bb1192) (w 0x14b4197803f1312 0xd7c17788850066 0x2722042c30f1366 0x13c0438a1500b6))) (q (q (w 0xfc112812b0296 0x1a5c2a88379140a 0x134401087750236 0x64052807301fa) (w 0x214187816b0a5a 0x1c1a027c0530092 0x124027835f01c2 0x722024c01f00a6)) (q (w 0x3bc147404f86be 0xc3c563832f044a 0x189c171840e80e7 0x285c2b885730df2) (w 0x19d43de850d13ca 0xa7409585bd06c2 0xfc05c8541044a 0x3bc1ff8a05160a))))) (q (q (q (q (w 0x11742e788ef09de 0x20dc4fb85350ff6 0x29dc23b882f106a 0x179c2ff807306f2) (w 0x154434b84d1061e 0x1f0c3398af480e7 0x2d444c688cd0976 0xd7c44440858a5a)) (q (w 0x22b40fa8085010f 0xcbc01f8a770256 0x1cc2a8869709a2 0x21a042c30f16b2) (w 0x1f9c37188cd16a2 0x154434b88ef1486 0xcbc1bc80848173 0x4c03980b901de))) (q (q (w 0x1ce010830f16b2 0xd7c440814510dd 0x14945568527010e 0x1cc1878b59009e) (w 0x13e02980130df6 0x14c027835f036d 0x2cbc40a404f8df6 0x12ec4548ab50ab2)) (q (w 0xcbc4c4822514ee 0x2214019852d140a 0x26c41af85e70bfe 0x1bec5ac804f1352) (w 0x7c18780530092 0x4c00880270176 0xec01c8029002a 0x27bc50087ba804f)))) (q (q (q (w 0x1be2019c5ff0d2a 0x2ad4313843b071e 0x1f3c40a8271081e 0x89412880330ece) (w 0x2a3c38b8a05068e 0x1dd44bd811b06f2 0x643f080fd0256 0x26d42ff85e70026)) (q (w 0xbbc1878b590dba 0xd7c44340499242 0x1264908049009f 0x1244c5852d009d) (w 0x1c1a024c9a71242 0x2662024c0490d82 0x1244de802b0152 0x2cc4434049934e))) (q (q (w 0x2484024850306be 0x12405f801e8093 0x4400a80290076 0xc7a00ac0270072) (w 0x134427b40278a42 0x4ac29380a50296 0x9c09289a7063e 0x26fc380806d11f2)) (q (w 0x254c1ad89210dfa 0x19941c94027802a 0x1622014c25d0bba 0x6ac5438a5901ba) (w 0x2ec41fd830f0cca 0x210c56585088073 0xb440ee85870832 0x3740ac81b3134e))))))) (q (q (q (q (q (q (w 0xe413f804d07de 0x2f2409588cb0052 0x9741fd82ad1762 0x19041b6830f11f2) (w 0xee37e89bf0e02 0x446118177009d 0x7c01d8921061e 0x12600a8953004e)) (q (w 0x232a039c11b009d 0x1a442af89a7142a 0x221c29380a50a42 0x26fc45581b306be) (w 0x19041b686950dfa 0xde401d89210e02 0x13440524085861e 0x269c0b18b490a4e))) (q (q (w 0x9845ae8bbd1196 0x1dd4039808514ee 0x4ac024800f001a 0x444da830f11f2) (w 0x19041b686fd137e 0x7c01d89210e02 0x3600a8953004e 0x1cc413810f009d)) (q (w 0x34187803f15ca 0x9c00f803b1242 0x52006c01512a6 0x1ec4cb400f8e0a) (w 0x1a5c34a899a804f 0x36007800c8077 0x3e41a87fb0451 0x12626885790459)))) (q (q (q (w 0x19c3d4879b0805 0x68c3e3857d0aea 0x1a5407984ef045a 0x12435483f90bd2) (w 0x148430c404f8aa2 0x1ce268806792a2 0x19c350857902dd 0x13c3e084ad1422)) (q (w 0x1aa4113807309de 0x255c00280150c82 0x342a885e90d2a 0x444aa894f07f2) (w 0x21ea027c0150d7e 0x13e02786cf0a4e 0xf40248439032d 0x253c2a8852112a2))) (q (q (w 0x5443d86bf0a4e 0x24540088955001a 0x282406d403d809e 0x1cec03f813f0b3e) (w 0x284435485790d42 0x19e41c8a53105e 0xc040ff85071045 0x216445f81570086)) (q (w 0x141405884ab095e 0x1cbc5fc82b30a22 0xfe401684f1011a 0x254428d894f0aa2) (w 0x20e429a8a5300ce 0x5ac4ab8005106a 0x1afc1ae801f03f2 0xe0c54940438c82))))) (q (q (q (q (w 0xcbc33280ef00f2 0x16d4216868f0bc2 0x277c1b2882304be 0xfe4363837914fa) (w 0x1b0428d894f0aa2 0x7c35481f90d2a 0xf402186bf06ba 0x444aa804f122a)) (q (w 0x120a021c015001a 0x146414880738c6a 0x11b444f807b8242 0x10c4a8852f0af2) (w 0x1afc354835d003e 0x1b044708595002a 0x10c400889550d2a 0xf40b5804f122a))) (q (q (w 0x147c4a8403d801a 0x202021c03d129a 0x27dc50888390b0a 0x134427787c1152a) (w 0x15e435486950aa2 0x4c40c2404f8d42 0x2abc20088e7025a 0x13440cb804f03f2)) (q (w 0x14b44a7887b0aa2 0x1a842bc894d0a4a 0x444aa86fd12be 0x3400a8641007a) (w 0xf600a81a50086 0x3fa007c00f0d8d 0x308a021c7e71082 0x484556803f047e)))) (q (q (q (w 0x25c006404f861e 0x199401a83ea80ff 0x5461b8a51019e 0xd601e850f001a) (w 0x1cec0a482ff0d8d 0x2a545088839032a 0xa4c397860b0f82 0x1a8402484d1095a)) (q (w 0x154435486950af2 0x43413587268093 0x52c1d187331192 0x1544354834b068e) (w 0x1a3c18782068103 0xad405a4085807a 0xfc50281790296 0x4bc038886307da))) (q (q (w 0x18cc3318101003e 0x247c00685510022 0x5401e852104ba 0x1ccc23688a880e3) (w 0xfc197814b14ee 0xe14007408d87da 0x30dc2d6808d003e 0x1a5c2a886fd00e2)) (q (w 0x640068015052a 0x97448f826107f2 0x1bf40408521007a 0x3401e86a9002a) (w 0x26a44c48521010a 0x1fa007c0110a42 0x121c2df407189d2 0x1cbc049868101de)))))) (q (q (q (q (q (w 0x1b1c41a85350ff6 0x414187801b0992 0x154401e85e906be 0x14c1fc8697001a) (w 0xfbc014407f8d52 0x5418782ad0036 0x6e01e825d0a1e 0xa6289868f0069)) (q (w 0x1c1ae88710632 0x3412e801b003e 0x21c4914035807a 0x3c038803500fe) (w 0x2c6c440407f8022 0x3c038803500fe 0x3c1af847c801f 0xd428d81c8806b))) (q (q (w 0xd6262800f007a 0x1c626182d10365 0x9fc02682550226 0x6c47a80270072) (w 0xc3c15683fb1762 0x1c040068011003e 0x9e01e825d002a 0x56c00e80f904a9)) (q (w 0x23d410c88c902aa 0xf412e80150dfa 0x23c401488c680ff 0x9c003807f0a36) (w 0x3c01e800d04ba 0xd429380a4804f 0x3e01e800f004e 0x1c044d885210379)))) (q (q (q (w 0x6c0c74027802a 0x148444880271256 0x54380800f1362 0x3bc038801e801f) (w 0x20c0b9835d0fe6 0x2d6c180807900c2 0x4ac3478c0310d6 0x66c00e873f0fca)) (q (w 0x1bf412e82af0432 0x7e44c983db0af2 0x3c2818183036e 0x3400a8701007a) (w 0x5438081b70e16 0xef40e78824804f 0x149c438815502b6 0x18c2a8801d014e))) (q (q (w 0x9741578219105e 0xf6c37e803d0022 0x1a6400380150a06 0x340078027070a) (w 0x402014c10106ba 0xf4440814b0432 0x3c28183db0dfa 0x1c01488c5002a)) (q (w 0xa61ae800d004e 0x233c556823300e5 0x1654008852f009e 0xc3c1ed8701001a) (w 0x231201ac015007a 0x154401f81390296 0x229401a8a27022e 0x444c6869508da))))) (q (q (q (q (w 0x1a8400685790a06 0xf401386a9001e 0xfa027c029003e 0x11b44568041130a) (w 0x72434b84d10092 0x440b585270032 0x3400785790c82 0xf418780270d52)) (q (w 0x13c00a8029003e 0xfc5728bd88083 0x228c0b94049861e 0x19434083fd0872) (w 0x142c28483330b46 0x1c7c5658a5307ee 0x5bc4248843108e 0x4ac183809d161a))) (q (q (w 0x1b1402189ef0092 0x22bc34a8a0900ce 0x15e443788a1115a 0x10e09486a90d42) (w 0x2dc33883a30301 0x4a4021855908da 0x13c020852f006a 0x9c3548029003e)) (q (w 0x3c28185790d42 0x342ca86410022 0x265a007c015007a 0x19b43388697155e) (w 0x9e2ac81f508da 0xd7c41082ad123d 0x1ccc442815502b6 0x3409580270af2)))) (q (q (q (w 0x14940c186a90dfa 0x54380800f007a 0x2af41af8884804f 0x19b405b40298af2) (w 0x27741d1802908da 0x1564013813d024a 0x1aa437e800d03ea 0x3c01e85250306)) (q (w 0x2daa013c0150e02 0x2f3c01ac8a7023e 0xe8c0778b9103f2 0x277401f8ae50052) (w 0x1bf4006813d024a 0xec2968027061e 0x54380851f0306 0x44007803d0a4a))) (q (q (w 0x208408f88a88053 0x4ac07780dd08c6 0x246c5e640418aa2 0x20e45298b5d0e66) (w 0x4a415c88a88087 0xde4031804314ee 0xc3c18e832f1842 0x246c06140438aa2)) (q (w 0x1040ad83c30e66 0xc3c2a8804301de 0x205c01a80948083 0x229c478830f05f2) (w 0x11c0858172806b 0x1ebc30287370002 0x2b2c1fb8509091e 0x1640f988430e7e))))))))) (q (q (q (q (q (q (q (w 0xd41d18345032a 0x1a840fc8a09013a 0x26744b2899b0af2 0x4ac02089970392) (w 0x1aa4013803b0052 0x147c292852d0306 0xf40068011063a 0x10c400a86fd0e02)) (q (w 0x12c06a4001801e 0x13440cb84f30a16 0x1e2a880070d42 0x1a013ca7f1109) (w 0x27dc29a80270af2 0xd74363882f106a 0xec1c281e70aa2 0x3a003c1830d52))) (q (q (w 0x3400880070a3e 0x10c400a8701007a 0x1494000801f001e 0x6c4964001801e) (w 0x41ae835f003e 0x1fd2003c0150dfa 0xfc4bd8019021e 0x664080801f061e)) (q (w 0x1b8c46a814b024a 0x13443978a430fce 0x2944d98995064e 0xf429385210a5a) (w 0x444e4800d01e2 0x3e00a86fd0002 0x5437e80010ad2 0x2dfc30d808e8023)))) (q (q (q (w 0x7417e8301009a 0x146c13d81d5038e 0x3c44d2806f0a4a 0x44496825d001e) (w 0xf400a86fd0002 0x113c1688a8c8033 0x18bc13f847b04ae 0xab402e80390e66)) (q (w 0x7c4d98219061e 0x13a41ae80070a5e 0x44496825d0032 0x2c54007889303f2) (w 0xf437e800101e2 0x54320800d0b2a 0x429682a48003 0x3606889c8800f))) (q (q (w 0x8427489d5002e 0x3e4ca84d10056 0xb5c3fa810f124d 0x22403c82810472) (w 0x1f9c159886d0602 0xd0c39788d51486 0x14bc007821f1392 0x24440008595064e)) (q (w 0x2654268802b09d2 0x32007c9b3000e 0x26fc38289d50bca 0x13a44e7821d001e) (w 0x26cc00389950056 0x361a8801e800f 0x44fc8001000e 0x3e1a88000800f))))) (q (q (q (q (w 0x1a008c3570001 0x4444940078a42 0xdc04c4007800e 0x16c41928b710012) (w 0x429382a48013 0x7a003c007134a 0x2b8c33c4015801e 0x2aa00bc1210a32)) (q (w 0x964017802505ea 0x4841198519049a 0x19e200cc265002e 0x1464197801b8d1e) (w 0xf5c0ed401d8242 0x29cc13140218b62 0x213404d81171016 0x9643488d11162))) (q (q (w 0xbac0c681030359 0x1ebc286874b026e 0x15dc2b986490872 0xe342d283970d8e) (w 0xacc01281f50716 0x1d5441c89f70fd2 0x1f2c3e08a950a6a 0x7c01089c50e5e)) (q (w 0xc2968991001e 0x1bf44e5888f0686 0x13a426886970aa2 0x43528337000a) (w 0x1bf415040258d82 0x4a41094025804a 0x29dc00e402790de 0x2dc4444814510de)))) (q (q (q (w 0xb0a014c6410026 0x106423b80570a86 0x48400e802f06f2 0x5142f2886f155a) (w 0x222434785ad0bfe 0x190400980bd17f6 0x22242fe80e88027 0xde42ac814508ee)) (q (w 0x13fc28c84df10de 0x4e00986390052 0x6444484b91095 0xcfc00b88710476) (w 0x20e422e8a53004e 0x3c00f8013106e 0x220c28188810976 0x4ea009c8830a4a))) (q (q (w 0x4c0d840178476 0x148c443851b110a 0x1e0c37940139106 0x19444f685ad0cde) (w 0x27bc5088c3714ba 0x1f9417686270c8a 0x168c52b81410fce 0x4a400385790756)) (q (w 0x4c0db82b70df6 0xcdc00284bb0bca 0x146c442888b0002 0x148c44385251102) (w 0x1ec43740199106 0x15e4354869508da 0x1bf43808007036e 0x21d42d98019111e)))))) (q (q (q (q (q (w 0x148c443851b110a 0x1b5c3b040199106 0x5c20585cb0cbe 0x16c405e8b710476) (w 0x148c44380191112 0x660008aef1106 0x197403082e104fd 0xcc3d28815088e)) (q (w 0x2b8c20c84b1044a 0x19e412c802f0d1e 0x1c1c08c88a70a32 0x12ec2ff85e5028a) (w 0x14ac4cc86c10c82 0x18d417b401d803e 0x46445385190522 0x1c354857908da))) (q (q (w 0xec00e82a1004a 0x62c28186c11336 0x14ac4cc8a290862 0x76007801f1106) (w 0xc6400e821f0041 0x7c51484310d82 0x1a3c0e6401d801e 0x48428c832f04b2)) (q (w 0xde41c5888f10de 0x7429380190026 0x16f2009c00f003e 0x297411285f90cde) (w 0x28442d68abf0ca2 0x1f9c3f28c3713de 0x168c313862b0c52 0x21bc094837d0282)))) (q (q (q (w 0x15e444484bb0bca 0x5c44782b70756 0x1c0410a8007110e 0x220437d852306f2) (w 0x149400c8891110a 0xcdc00285270a36 0xb2a00bc0130002 0xea42dd843707fa)) (q (w 0x27b42f285f90cde 0xaa43288a5d03be 0x2844567899b0b5a 0x2f461b89ef13ee) (w 0x18a43f387e50fd2 0x5042d186270c56 0x12ec4ce8337000a 0x662bc80010756))) (q (q (w 0x154006839b0489 0x640f781f5118e 0xa8400389990316 0x1bec2958521130e) (w 0x220c4d1852d0e02 0x4e0008013002e 0x5a200bc52b134d 0x1a5c29840198a56)) (q (w 0x12840c9845e803b 0x964028899f0146 0x81408b80a114e6 0x14b42a1855f1156) (w 0xb0405040299196 0x741c584791156 0x26d407980290312 0x14b4516821f13c6))))) (q (q (q (q (w 0x1c354800f003e 0x26ec4d384d10dfa 0x1400c89b7110e 0x4c2748001066e) (w 0x28b200cc6c10632 0x26dc00980030bca 0x26d4010800c803b 0x4c2748001003a)) (q (w 0x6432086c1134e 0x22140638888803b 0x14ac0108a2d1116 0x1b0400984e9002a) (w 0x6600e80190c82 0x1b4015801701c1 0x5e00984e90032 0xcc4140831108d5))) (q (q (w 0x1dc0a182630472 0x660448203124e 0x645998a3510bd 0x64433401d918a) (w 0x7402d82b3119a 0x14d452988ef01de 0x154434b88351072 0x2441ee401d89a2)) (q (w 0x2841d388ad03ea 0x15c42bb879f026a 0x19343c2817f119a 0xc35385ff0c9e) (w 0x745c586c708ee 0x1c37e80250042 0x13a419b8005015e 0xd0c34b86c10632)))) (q (q (q (w 0x4c2a8800109a2 0x5c296800f003e 0x28400d8c04803b 0x94010805b115a) (w 0x437680070dfa 0x13442a886c109d2 0xd945fb401b8026 0x231454081fd13be)) (q (w 0xde41c5801b03b2 0xd0c007801f003a 0x1544360852d0002 0x3e00984d1002e) (w 0x22a443183b902f9 0x2fa40a2874f044a 0x844d485ff0bca 0x154436084e9135e))) (q (q (w 0x544493401b94fe 0x97c14083ed0472 0x232404484b70602 0x15f41ef84de803b) (w 0xde41c4837f01de 0xb45498805016e 0x218c0fd84bd15ea 0xeac09c83f9003a)) (q (w 0x1c4d486a30d52 0x5400d86fd043e 0x154400789ab14fe 0xcdc00286c10d2e) (w 0xc6400984e90002 0x1f2007c52d002e 0x15200ac30b06d2 0x1f457c87110aa6))))))) (q (q (q (q (q (w 0x6e01584e900c2 0x1a40238a430211 0x2be43f386010c52 0xacc59088191836) (w 0x7ec1fc85e50976 0xe4429c401d85e2 0xe6c0508c0504b2 0x6c00e855300aa)) (q (w 0x12ec4d584e903f6 0x544d483f90bca 0x27c02a401b8056 0xa627485430aa6) (w 0x89400c87330159 0x179425d846f022e 0xac4d780151352 0x11c03a40198052))) (q (q (w 0x2be454984d50046 0x1540fa82091642 0x6c43180290032 0x26a434d85e507f2) (w 0x12ec2748269002a 0x1c006802b135e 0xac37d870114fe 0xcdc002800f0306)) (q (w 0xc6400984e90002 0xf641ac400f802e 0xcdc0028579015e 0x562a886970d4a) (w 0x9fc0fd846b1095 0x15c420c844f00d6 0x964146802f0bfe 0x8402288890532)))) (q (q (q (w 0x21c434b83190a5e 0x190426885510686 0x68400a8007004a 0x38444880010b2a) (w 0x221400b801309d2 0x56000800d001e 0xce41f8831b0a19 0x212c3e884ef0116)) (q (w 0x130432989f70a6a 0x10fc41788350956 0x8444485ff08ee 0x19041a8801f0a5e) (w 0xe2c0578007004a 0x154400a886f0252 0xc35284d10d2e 0x222c07088851122))) (q (q (w 0x400b8595001e 0x7b2001c01309d2 0x133c18085a50bfa 0x1aa442583d90526) (w 0x20e400382b300c6 0x2a5437e8a110fce 0x1cbc44787c11486 0x1a6c440800100b6)) (q (w 0x13a428f80091112 0x147444380130aa2 0x2f5a007c0030a42 0x2094216815d04be) (w 0x2dc0ab89df0ae2 0xde41c583d910de 0x9a00ac13910e2 0x19ac16084ab0a32))))) (q (q (q (q (w 0x189c51980ef0602 0xacc26780931096 0x1f9c42085350a0a 0x5403185b9106a) (w 0x223c37e80070756 0x142fe85ff0c12 0x1a6c4458001066e 0x13a4004888907f2)) (q (w 0x221c2a8851f1102 0x19dc00185210a3a 0x4c00784d30cfa 0x16d41448280802b) (w 0xcc457183010626 0x1794112884b111e 0x16ec2e082b301de 0x14d43fd8a530126))) (q (q (w 0x5436188351072 0x1a6c007867d0d02 0x13a4004888907f2 0x4c2a8851f1102) (w 0xc290851d110e 0x11c0058bd4801f 0x2a4c26a857d0046 0x82459080b715f2)) (q (w 0xf9c018886f0252 0xcdc002813910e2 0x12ec1fc869b0a06 0x41d586a30bca) (w 0x1bec003801d1096 0x3c4488701111e 0x220427480091112 0x1474443888b0a3e)))) (q (q (q (w 0x1600185210026 0xc4438842d00bd 0x21bc2b8858100c2 0x19f410483cb0346) (w 0xc6400e884b000a 0x1c1fc869b1116 0x147444384bb0df6 0x2244380888f0bca)) (q (w 0x13a40048889001e 0x148428f88810026 0x74c0d340058006 0x189c36d82250bfa) (w 0x178434385ad157e 0xc4216825f0b6a 0x150c2a9886f0736 0x223c25d85e5000a))) (q (q (w 0x222400788910e02 0x14744408009110e 0x4c27485210a3e 0xe000800d0006) (w 0x4001835500a5 0x22 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h96 h115 h116 h122 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s1524031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,Z807,Z1732,Z2765⟩,⟨⟨Z178,Z3928,Z178,Z178⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨Z476,Z4006,Z476,Z476⟩,Z1227,(R Z2168 u122 122),(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R Z612 u92 92),Z4100,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1507,Z2392,Z3566⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,(R u85 (R u65 Z873 65) 85),(R Z1791 u51 51),Z2802⟩,⟨⟨Z288,Z3947,Z288,Z288⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R u57 Z3011 57)⟩,⟨⟨Z504,Z4025,Z504,Z504⟩,Z1294,(R u124 (R u108 Z2259 108) 124),Z3337⟩,⟨⟨Z671,Z4120,Z671,Z671⟩,(R Z1550 u96 96),(R Z2459 u64 64),Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,Z927,(R Z1839 u44 44),Z2859⟩,⟨⟨Z387,Z3967,Z387,Z387⟩,Z1129,Z2031,Z3158⟩,⟨⟨Z534,Z4045,Z534,Z534⟩,Z1379,Z2325,Z3433⟩,⟨⟨Z721,Z4142,Z721,Z721⟩,Z1595,Z2566,Z3707⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R u115 Z980 115),(R u101 Z1895 101),Z2889⟩,⟨⟨(R u65 Z441 65),Z3986,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,(R u121 Z2102 121),(R Z3232 u64 64)⟩,⟨⟨Z558,Z4079,Z558,Z558⟩,Z1447,Z2353,Z3501⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3820,(R u1 Z16 1),(R u1 Z16 1)⟩,Z816,Z1754,Z2770⟩,⟨⟨Z184,Z3932,Z184,Z184⟩,(R u21 Z1050 21),(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨Z480,Z4010,Z480,Z480⟩,Z1235,(R Z2192 u44 44),Z3317⟩,⟨⟨(R Z639 u5 5),Z4104,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u32 Z1515 32),Z2421,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,Z898,(R u115 Z1808 115),Z2814⟩,⟨⟨(R Z298 u69 69),Z3951,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1085 21),(R u101 Z2000 101),(R u57 Z3106 57)⟩,⟨⟨Z511,Z4030,Z511,Z511⟩,Z1319,(R u124 (R u108 Z2266 108) 124),Z3372⟩,⟨⟨Z683,Z4125,Z683,Z683⟩,(R u32 Z1559 32),(R u128 (R u108 Z2473 108) 128),Z3656⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,Z931,(R Z1844 u44 44),Z2866⟩,⟨⟨Z401,Z3971,Z401,Z401⟩,(R u21 Z1144 21),Z2053,(R Z3182 u64 64)⟩,⟨⟨Z543,Z4051,Z543,Z543⟩,(R (R Z1390 u92 92) u123 123),Z2333,Z3445⟩,⟨⟨Z748,Z4147,Z748,Z748⟩,Z1599,(R (R Z2588 u116 116) u122 122),Z3713⟩⟩,⟨⟨⟨Z154,Z3914,Z154,Z154⟩,Z989,Z1905,(R u128 Z2900 128)⟩,⟨⟨(R u65 Z449 65),Z3992,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1195,Z2117,(R Z3236 u64 64)⟩,⟨⟨Z563,Z4083,Z563,Z563⟩,(R u85 Z1481 85),Z2374,Z3510⟩,⟨(R u32 Z783 32),(R u101 (R u65 Z1692 65) 101),Z2663,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z829 u96 96),Z1760,Z2778⟩,⟨⟨Z191,Z3938,Z191,Z191⟩,(R u85 Z1060 85),(R u37 Z1961 37),(R u121 Z2944 121)⟩,⟨⟨Z491,Z4016,Z491,Z491⟩,(R u121 Z1268 121),(R u108 Z2198 108),Z3321⟩,⟨⟨Z647,Z4110,Z647,Z647⟩,Z1532,Z2432,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,Z904,Z1818,(R u115 Z2837 115)⟩,⟨⟨Z343,Z3957,Z343,Z343⟩,(R u85 Z1106 85),Z2019,(R u57 Z3118 57)⟩,⟨⟨Z521,Z4036,Z521,Z521⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2284 37),Z3395⟩,⟨⟨Z698,Z4131,Z698,Z698⟩,(R u32 Z1563 32),(R u121 (R u115 Z2516 115) 121),Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3898,(R u65 Z118 65),(R u65 Z118 65)⟩,Z936,(R u108 Z1859 108),Z2875⟩,⟨⟨Z405,Z3977,Z405,Z405⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R u128 Z3188 128)⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,(R u32 (R u28 Z1395 28) 32),Z2341,Z3452⟩,⟨⟨Z762,Z4161,Z762,Z762⟩,(R u32 Z1609 32),(R (R Z2593 u116 116) u122 122),Z3719⟩⟩,⟨⟨⟨Z160,Z3919,Z160,Z160⟩,Z1012,(R u37 Z1911 37),(R u57 Z2917 57)⟩,⟨⟨Z460,Z3996,Z460,Z460⟩,(R u32 Z1202 32),(R Z2139 u44 44),(R u128 Z3246 128)⟩,⟨⟨(R u28 Z579 28),Z4087,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u85 Z1488 85),Z2382,Z3521⟩,⟨Z790,Z1712,(R u37 (R u21 Z2719 21) 37),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z847 1) 21),Z1765,Z2796⟩,⟨⟨(R Z272 u5 5),Z3942,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R u57 Z2953 57)⟩,⟨⟨Z498,Z4021,Z498,Z498⟩,(R u121 Z1280 121),(R Z2222 u123 123),Z3328⟩,⟨⟨Z657,Z4115,Z657,Z657⟩,Z1544,Z2444,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,Z923,Z1824,(R u115 Z2850 115)⟩,⟨⟨Z360,Z3962,Z360,Z360⟩,(R u85 Z1110 85),Z2025,(R u121 Z3143 121)⟩,⟨⟨Z530,Z4040,Z530,Z530⟩,(R u28 Z1347 28),(R u101 Z2304 101),Z3424⟩,⟨⟨Z717,Z4136,Z717,Z717⟩,Z1572,Z2553,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3902,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u115 Z969 115),(R u101 Z1890 101),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z417 1),Z3982,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u128 Z3200 128)⟩,⟨⟨Z554,Z4060,Z554,Z554⟩,(R u28 Z1402 28),Z2345,Z3463⟩,⟨Z772,(R u32 (R u28 Z1618 28) 32),(R u115 Z2639 115),Z3733⟩⟩,⟨⟨⟨Z173,Z3923,Z173,Z173⟩,(R Z1036 u92 92),(R u101 Z1933 101),(R u57 Z2922 57)⟩,⟨⟨Z469,Z4000,Z469,Z469⟩,Z1218,(R u108 Z2145 108),(R Z3263 u123 123)⟩,⟨⟨(R u108 Z598 108),Z4093,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1500,Z2388,Z3546⟩,⟨(R u32 Z796 32),Z1726,(R u101 (R u85 Z2745 85) 101),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3811,(R u1 Z10 1),(R u1 Z10 1)⟩,Z808,Z1735,Z2766⟩,⟨⟨Z179,Z3929,Z179,Z179⟩,(R u21 Z1044 21),(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨Z477,Z4007,Z477,Z477⟩,(R Z1230 u96 96),Z2170,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,(R u32 Z1511 32),Z2394,Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z875 65) 85),(R u115 Z1797 115),Z2803⟩,⟨⟨Z290,Z3948,Z290,Z290⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R u57 Z3012 57)⟩,⟨⟨Z505,Z4026,Z505,Z505⟩,(R u28 Z1300 28),(R u124 (R u108 Z2261 108) 124),Z3339⟩,⟨⟨Z677,Z4122,Z677,Z677⟩,Z1553,(R (R Z2460 u44 44) u64 64),Z3652⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,Z928,(R Z1840 u44 44),Z2862⟩,⟨⟨Z389,Z3968,Z389,Z389⟩,(R u21 Z1131 21),Z2034,(R Z3179 u64 64)⟩,⟨⟨Z539,Z4046,Z539,Z539⟩,Z1381,Z2329,Z3439⟩,⟨⟨Z723,Z4143,Z723,Z723⟩,Z1596,Z2567,Z3708⟩⟩,⟨⟨⟨Z148,Z3908,Z148,Z148⟩,(R u115 Z981 115),(R u101 Z1896 101),(R u128 Z2893 128)⟩,⟨⟨(R u65 Z443 65),Z3989,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1189,(R u121 Z2106 121),(R Z3233 u64 64)⟩,⟨⟨Z560,Z4080,Z560,Z560⟩,(R u21 Z1449 21),Z2354,Z3506⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R (R u115 Z2646 115) u123 123),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3821,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z818,Z1755,Z2771⟩,⟨⟨Z186,Z3934,Z186,Z186⟩,(R u21 Z1052 21),Z1957,(R u121 Z2941 121)⟩,⟨⟨Z484,Z4013,Z484,Z484⟩,(R u57 Z1239 57),(R Z2193 u44 44),Z3318⟩,⟨⟨(R Z643 u5 5),Z4105,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1516 32),Z2424,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,(R u115 Z1810 115),Z2815⟩,⟨⟨(R Z323 u5 5),Z3952,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1103 85),Z2011,(R u57 Z3111 57)⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,Z1331,(R u124 (R u108 Z2268 108) 124),Z3385⟩,⟨⟨Z687,Z4127,Z687,Z687⟩,(R u32 Z1560 32),(R u128 (R u108 Z2480 108) 128),Z3658⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3895,(R u1 Z103 1),(R u1 Z103 1)⟩,Z932,(R u108 Z1846 108),Z2869⟩,⟨⟨Z402,Z3972,Z402,Z402⟩,(R u21 Z1145 21),Z2058,Z3183⟩,⟨⟨Z544,Z4052,Z544,Z544⟩,(R (R Z1391 u92 92) u123 123),Z2335,Z3446⟩,⟨⟨Z749,Z4154,Z749,Z749⟩,(R Z1601 u96 96),(R (R Z2589 u116 116) u122 122),Z3715⟩⟩,⟨⟨⟨Z156,Z3916,Z156,Z156⟩,(R u28 Z1000 28),(R u37 Z1907 37),(R Z2908 u116 116)⟩,⟨⟨(R u65 Z450 65),Z3993,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1196 32),Z2122,(R u128 Z3239 128)⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,(R u85 Z1482 85),Z2375,Z3514⟩,⟨Z784,(R u101 (R u65 Z1698 65) 101),Z2666,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,Z830,Z1761,Z2790⟩,⟨⟨Z247,Z3939,Z247,Z247⟩,(R u85 Z1061 85),(R u37 Z1962 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z495,Z4017,Z495,Z495⟩,(R u121 Z1271 121),(R u108 Z2201 108),Z3322⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,Z1533,Z2433,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,Z920,Z1819,(R u115 Z2838 115)⟩,⟨⟨(R Z349 u69 69),Z3959,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1107 85),Z2020,(R u121 Z3132 121)⟩,⟨⟨Z522,Z4037,Z522,Z522⟩,(R Z1339 u122 122),(R u37 Z2285 37),Z3412⟩,⟨⟨Z699,Z4132,Z699,Z699⟩,Z1566,Z2541,Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3899,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z959 u51 51),(R Z1867 u116 116),Z2878⟩,⟨⟨Z406,Z3979,Z406,Z406⟩,(R u85 Z1159 85),(R u57 Z2070 57),Z3193⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,(R u28 Z1397 28),Z2342,Z3454⟩,⟨⟨Z765,Z4163,Z765,Z765⟩,(R u32 (R u28 Z1612 28) 32),(R u115 Z2632 115),Z3721⟩⟩,⟨⟨⟨Z161,Z3920,Z161,Z161⟩,Z1016,(R u37 Z1913 37),(R u57 Z2919 57)⟩,⟨⟨Z463,Z3997,Z463,Z463⟩,Z1205,(R Z2140 u44 44),(R u128 Z3247 128)⟩,⟨⟨(R Z587 u44 44),Z4088,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1490 85),Z2383,Z3522⟩,⟨(R u32 Z791 32),Z1723,(R u37 (R u21 Z2720 21) 37),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z849 1) 21),Z1770,Z2797⟩,⟨⟨Z284,Z3943,Z284,Z284⟩,(R u85 Z1069 85),Z1983,(R u57 Z2954 57)⟩,⟨⟨Z499,Z4022,Z499,Z499⟩,Z1282,(R u124 (R u108 Z2252 108) 124),Z3331⟩,⟨⟨(R Z668 u69 69),Z4116,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1545,(R (R Z2456 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,Z1825,(R u115 Z2851 115)⟩,⟨⟨Z363,Z3963,Z363,Z363⟩,(R u85 Z1111 85),Z2028,(R u121 Z3144 121)⟩,⟨⟨Z531,Z4041,Z531,Z531⟩,Z1353,(R u101 Z2313 101),Z3425⟩,⟨⟨Z718,Z4137,Z718,Z718⟩,Z1573,Z2562,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3904,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,(R u101 Z1891 101),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z421 1),Z3983,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1169 85),(R u121 Z2093 121),(R Z3209 u122 122)⟩,⟨⟨Z555,Z4061,Z555,Z555⟩,(R u32 (R u28 Z1405 28) 32),Z2346,Z3467⟩,⟨Z773,(R u32 (R u28 Z1623 28) 32),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3737⟩⟩,⟨⟨⟨Z174,Z3924,Z174,Z174⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1934 101),(R u57 Z2923 57)⟩,⟨⟨Z472,Z4001,Z472,Z472⟩,Z1220,Z2152,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u108 Z600 108),Z4095,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u32 Z1501 32),Z2389,Z3551⟩,⟨(R u32 Z797 32),Z1727,(R u101 (R u85 Z2746 85) 101),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3816,(R u1 Z11 1),(R u1 Z11 1)⟩,Z810,Z1750,Z2767⟩,⟨⟨Z181,Z3930,Z181,Z181⟩,(R u21 Z1046 21),(R u101 Z1939 101),(R u57 Z2929 57)⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,(R Z1232 u96 96),Z2183,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z621,Z4102,Z621,Z621⟩,(R u32 Z1513 32),Z2399,Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3840,(R u1 Z38 1),(R u1 Z38 1)⟩,Z883,(R u115 Z1799 115),Z2804⟩,⟨⟨Z292,Z3949,Z292,Z292⟩,(R u21 Z1081 21),(R u101 Z1997 101),(R u57 Z3015 57)⟩,⟨⟨Z507,Z4028,Z507,Z507⟩,(R u28 Z1302 28),(R u124 (R u108 Z2263 108) 124),Z3341⟩,⟨⟨Z678,Z4123,Z678,Z678⟩,(R u32 Z1557 32),(R (R Z2461 u44 44) u64 64),Z3653⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,Z929,(R Z1842 u44 44),Z2863⟩,⟨⟨Z391,Z3969,Z391,Z391⟩,(R u21 Z1132 21),Z2044,(R Z3180 u64 64)⟩,⟨⟨Z541,Z4048,Z541,Z541⟩,Z1384,Z2330,Z3441⟩,⟨⟨Z724,Z4144,Z724,Z724⟩,Z1597,Z2577,Z3710⟩⟩,⟨⟨⟨Z150,Z3909,Z150,Z150⟩,(R u115 Z982 115),(R u101 Z1898 101),(R u128 Z2894 128)⟩,⟨⟨(R u65 Z446 65),Z3990,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1190 32),(R u121 Z2109 121),(R Z3234 u64 64)⟩,⟨⟨Z561,Z4081,Z561,Z561⟩,(R u21 Z1467 21),Z2365,Z3508⟩,⟨(R u32 Z780 32),(R u37 (R u1 Z1677 1) 37),Z2659,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z826 u96 96),Z1757,Z2776⟩,⟨⟨Z187,Z3935,Z187,Z187⟩,(R u21 Z1053 21),Z1958,(R u121 Z2942 121)⟩,⟨⟨Z486,Z4014,Z486,Z486⟩,(R u57 Z1251 57),(R Z2194 u44 44),Z3319⟩,⟨⟨(R Z644 u5 5),Z4106,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1518,Z2428,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,(R u115 Z1811 115),(R Z2829 u51 51)⟩,⟨⟨Z331,Z3953,Z331,Z331⟩,(R u85 Z1104 85),Z2016,(R u57 Z3112 57)⟩,⟨⟨Z516,Z4033,Z516,Z516⟩,(R (R Z1336 u92 92) u122 122),(R u124 (R u108 Z2269 108) 124),Z3390⟩,⟨⟨Z694,Z4128,Z694,Z694⟩,(R u32 Z1561 32),Z2488,Z3660⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3896,(R u65 Z116 65),(R u65 Z116 65)⟩,Z933,Z1848,Z2871⟩,⟨⟨Z403,Z3973,Z403,Z403⟩,(R u85 Z1156 85),Z2062,(R Z3184 u64 64)⟩,⟨⟨Z545,Z4053,Z545,Z545⟩,(R (R Z1392 u92 92) u123 123),Z2336,Z3447⟩,⟨⟨Z756,Z4158,Z756,Z756⟩,(R Z1603 u96 96),(R (R Z2591 u116 116) u122 122),Z3716⟩⟩,⟨⟨⟨Z157,Z3917,Z157,Z157⟩,(R u28 Z1003 28),(R u37 Z1908 37),(R u57 Z2914 57)⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,(R u32 Z1197 32),Z2135,(R u128 Z3241 128)⟩,⟨⟨(R u28 Z568 28),Z4085,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u85 Z1484 85),Z2376,Z3517⟩,⟨Z786,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z836 1) 21),Z1762,Z2791⟩,⟨⟨Z258,Z3940,Z258,Z258⟩,(R u85 Z1062 85),(R u37 Z1970 37),(R u57 Z2951 57)⟩,⟨⟨Z496,Z4018,Z496,Z496⟩,(R u121 Z1274 121),(R u108 Z2205 108),Z3325⟩,⟨⟨Z650,Z4113,Z650,Z650⟩,Z1536,Z2435,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,Z1821,(R u115 Z2839 115)⟩,⟨⟨(R Z352 u69 69),Z3960,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1108 85),Z2022,(R u121 Z3137 121)⟩,⟨⟨Z525,Z4038,Z525,Z525⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2296 37),Z3415⟩,⟨⟨Z700,Z4133,Z700,Z700⟩,Z1569,Z2547,Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3900,(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,(R u37 (R Z1888 u5 5) 37),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z408 1),Z3980,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u128 Z3198 128)⟩,⟨⟨Z550,Z4057,Z550,Z550⟩,(R u32 (R u28 Z1399 28) 32),Z2343,Z3458⟩,⟨⟨Z767,Z4164,Z767,Z767⟩,(R u32 Z1614 32),(R u115 Z2633 115),Z3722⟩⟩,⟨⟨⟨Z162,Z3921,Z162,Z162⟩,Z1018,(R u37 Z1915 37),(R u57 Z2920 57)⟩,⟨⟨Z465,Z3998,Z465,Z465⟩,Z1214,(R Z2141 u44 44),Z3251⟩,⟨⟨Z593,Z4091,Z593,Z593⟩,(R u85 Z1493 85),Z2385,Z3524⟩,⟨(R u32 Z793 32),Z1724,(R u101 (R u85 Z2736 85) 101),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z862 65) 85),Z1774,Z2798⟩,⟨⟨Z285,Z3944,Z285,Z285⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u57 Z2955 57)⟩,⟨⟨Z501,Z4023,Z501,Z501⟩,Z1288,(R u124 (R u108 Z2255 108) 124),Z3333⟩,⟨⟨(R Z669 u69 69),Z4118,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1546,(R Z2457 u44 44),Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,Z925,Z1830,Z2852⟩,⟨⟨Z365,Z3964,Z365,Z365⟩,(R u85 Z1112 85),Z2029,(R u121 Z3150 121)⟩,⟨⟨Z532,Z4042,Z532,Z532⟩,Z1367,(R u101 Z2317 101),Z3430⟩,⟨⟨Z719,Z4139,Z719,Z719⟩,Z1591,Z2563,Z3689⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3905,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u115 Z971 115),(R u101 Z1892 101),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z434 65),Z3984,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),(R u121 Z2096 121),Z3211⟩,⟨⟨Z556,Z4063,Z556,Z556⟩,(R u32 (R u28 Z1406 28) 32),Z2347,Z3491⟩,⟨Z774,(R (R u32 Z1630 32) u64 64),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3739⟩⟩,⟨⟨⟨Z175,Z3926,Z175,Z175⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1935 101),(R u57 Z2924 57)⟩,⟨⟨Z474,Z4002,Z474,Z474⟩,Z1221,(R u108 Z2156 108),(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u108 Z604 108),Z4096,(R u108 Z604 108),(R u108 Z604 108)⟩,(R u32 Z1503 32),Z2390,Z3563⟩,⟨Z804,Z1728,Z2753,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,Z814,Z1752,Z2768⟩,⟨⟨Z183,Z3931,Z183,Z183⟩,(R u21 Z1049 21),(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨⟨Z479,Z4009,Z479,Z479⟩,(R Z1233 u96 96),(R Z2191 u44 44),(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨Z622,Z4103,Z622,Z622⟩,(R u32 Z1514 32),Z2401,Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z896,(R u115 Z1801 115),Z2806⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1082 21),(R u101 Z1998 101),Z3105⟩,⟨⟨Z509,Z4029,Z509,Z509⟩,Z1313,(R u124 (R u108 Z2265 108) 124),Z3351⟩,⟨⟨Z681,Z4124,Z681,Z681⟩,(R u32 Z1558 32),(R u128 (R u108 Z2467 108) 128),Z3654⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,Z930,(R Z1843 u44 44),Z2865⟩,⟨⟨Z400,Z3970,Z400,Z400⟩,(R u21 Z1133 21),Z2050,(R Z3181 u64 64)⟩,⟨⟨Z542,Z4049,Z542,Z542⟩,(R (R Z1389 u92 92) u123 123),Z2332,Z3443⟩,⟨⟨Z747,Z4146,Z747,Z747⟩,Z1598,Z2586,Z3712⟩⟩,⟨⟨⟨Z151,Z3910,Z151,Z151⟩,Z983,(R u101 (R Z1904 u69 69) 101),(R u128 Z2899 128)⟩,⟨⟨(R u65 Z447 65),Z3991,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1191 32),Z2112,(R Z3235 u64 64)⟩,⟨⟨Z562,Z4082,Z562,Z562⟩,(R u85 Z1475 85),Z2373,Z3509⟩,⟨Z781,(R u37 (R u1 Z1678 1) 37),Z2660,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z828 u96 96),Z1758,Z2777⟩,⟨⟨Z189,Z3936,Z189,Z189⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨⟨Z488,Z4015,Z488,Z488⟩,(R u121 Z1265 121),(R Z2195 u44 44),Z3320⟩,⟨⟨Z645,Z4108,Z645,Z645⟩,Z1519,Z2429,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1813,(R Z2832 u51 51)⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,(R u85 Z1105 85),Z2017,(R u57 Z3117 57)⟩,⟨⟨Z519,Z4034,Z519,Z519⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2271 108),Z3394⟩,⟨⟨Z697,Z4129,Z697,Z697⟩,(R u32 Z1562 32),(R Z2511 u51 51),Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3897,(R u65 Z117 65),(R u65 Z117 65)⟩,Z934,(R u108 Z1853 108),Z2872⟩,⟨⟨Z404,Z3976,Z404,Z404⟩,(R u85 Z1157 85),Z2064,(R u128 Z3187 128)⟩,⟨⟨Z546,Z4054,Z546,Z546⟩,(R Z1393 u123 123),Z2340,Z3449⟩,⟨⟨Z761,Z4160,Z761,Z761⟩,(R u32 (R u28 Z1607 28) 32),(R Z2592 u122 122),Z3718⟩⟩,⟨⟨⟨Z159,Z3918,Z159,Z159⟩,(R u28 Z1009 28),(R u37 Z1910 37),(R u57 Z2915 57)⟩,⟨⟨Z459,Z3995,Z459,Z459⟩,(R u32 Z1200 32),(R Z2138 u44 44),(R u128 Z3245 128)⟩,⟨⟨(R u28 Z577 28),Z4086,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u85 Z1487 85),Z2379,Z3519⟩,⟨(R u32 Z787 32),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z842 1) 21),Z1763,Z2792⟩,⟨⟨Z262,Z3941,Z262,Z262⟩,(R u85 Z1065 85),(R u37 Z1971 37),(R u57 Z2952 57)⟩,⟨⟨Z497,Z4020,Z497,Z497⟩,(R u121 Z1277 121),Z2214,Z3327⟩,⟨⟨Z651,Z4114,Z651,Z651⟩,Z1543,Z2439,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,Z1822,(R u115 Z2849 115)⟩,⟨⟨Z359,Z3961,Z359,Z359⟩,(R u85 Z1109 85),Z2023,(R u121 Z3138 121)⟩,⟨⟨Z528,Z4039,Z528,Z528⟩,Z1341,Z2299,Z3417⟩,⟨⟨Z702,Z4135,Z702,Z702⟩,Z1571,Z2551,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3901,(R u65 Z127 65),(R u65 Z127 65)⟩,Z968,(R u101 Z1889 101),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z411 1),Z3981,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u128 Z3199 128)⟩,⟨⟨Z551,Z4059,Z551,Z551⟩,(R u32 (R u28 Z1400 28) 32),Z2344,Z3460⟩,⟨⟨Z771,Z4167,Z771,Z771⟩,(R u32 (R u28 Z1617 28) 32),(R u115 Z2636 115),Z3724⟩⟩,⟨⟨⟨Z172,Z3922,Z172,Z172⟩,Z1021,(R u101 Z1932 101),(R u57 Z2921 57)⟩,⟨⟨Z466,Z3999,Z466,Z466⟩,Z1215,(R Z2143 u44 44),Z3252⟩,⟨⟨(R u108 Z595 108),Z4092,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1496,Z2387,Z3525⟩,⟨Z795,Z1725,(R u101 (R u85 Z2742 85) 101),Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z868 65) 85),(R Z1788 u51 51),Z2799⟩,⟨⟨Z287,Z3945,Z287,Z287⟩,Z1076,(R u101 Z1987 101),(R u57 Z2956 57)⟩,⟨⟨Z502,Z4024,Z502,Z502⟩,(R u28 Z1290 28),(R u124 (R u108 Z2257 108) 124),Z3335⟩,⟨⟨(R Z670 u69 69),Z4119,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1548 u96 96),(R (R Z2458 u44 44) u64 64),Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,Z1831,Z2856⟩,⟨⟨Z379,Z3965,Z379,Z379⟩,Z1128,Z2030,Z3155⟩,⟨⟨Z533,Z4044,Z533,Z533⟩,Z1378,(R u101 Z2320 101),Z3432⟩,⟨⟨Z720,Z4140,Z720,Z720⟩,Z1592,Z2565,Z3694⟩⟩,⟨⟨⟨Z139,Z3906,Z139,Z139⟩,(R u115 Z972 115),(R u101 Z1894 101),(R u128 Z2887 128)⟩,⟨⟨(R u65 Z437 65),Z3985,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R u121 Z2100 121),Z3231⟩,⟨⟨Z557,Z4064,Z557,Z557⟩,(R u32 (R u28 Z1411 28) 32),Z2348,Z3496⟩,⟨Z775,Z1659,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3742⟩⟩,⟨⟨⟨Z177,Z3927,Z177,Z177⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1936 101),(R u57 Z2925 57)⟩,⟨⟨Z475,Z4005,Z475,Z475⟩,Z1224,(R u108 Z2158 108),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u108 Z606 108),Z4099,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u32 Z1504 32),Z2391,Z3564⟩,⟨Z805,Z1729,Z2764,Z3782⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
