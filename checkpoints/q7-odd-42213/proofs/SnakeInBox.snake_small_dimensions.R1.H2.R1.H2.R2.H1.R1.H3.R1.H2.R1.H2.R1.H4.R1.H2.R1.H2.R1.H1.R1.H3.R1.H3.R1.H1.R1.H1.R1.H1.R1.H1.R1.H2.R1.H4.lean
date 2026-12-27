import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 286727) (lf 31339772698647) (lf 13208337187768711561254) (lf 3309933)) (node (lf 3422724115) (lf 55530505183301) (lf 139104396091565) (lf 15301640220)) (node (lf 55528357437477) (lf 15906480325) (lf 8523833403) (lf 109962437656616)) (node (lf 1053944579064430754) (lf 6376104027) (lf 3244331) (lf 116561655005256))) (node (node (lf 4630683653) (lf 12819325083) (lf 66527500738601) (lf 3449251)) (node (lf 14295670933) (lf 56630151028807) (lf 140203907735783) (lf 14227767326)) (node (lf 1368103) (lf 14966972559) (lf 1153060608667254972) (lf 116560312827956)) (node (lf 1433647) (lf 139103053717709) (lf 3473719) (lf 15772319828))) (node (node (lf 11208302727) (lf 16980091053) (lf 136904835899593) (lf 3441023)) (node (lf 1237141) (lf 40136939708425) (lf 141303419347121) (lf 548899)) (node (lf 127004935774343) (lf 5839167571) (lf 17249018097) (lf 12214599734)) (node (lf 62125695672337) (lf 69825364353055) (lf 3244363) (lf 876640))) (node (node (lf 11342520453) (lf 1144019321196298414) (lf 1958123) (lf 1925136)) (node (lf 10478164998020038606860) (lf 1695939) (lf 2040023) (lf 876579)) (node (lf 128104447385737) (lf 6376054855) (lf 3440925) (lf 1597536)) (node (lf 33538930286643) (lf 13134568226422340206628) (lf 3490145) (lf 138553901154406)))) (node (node (node (lf 1335429) (lf 11437260579666835849238) (lf 62129454243941) (lf 3342703)) (node (lf 10403094675) (lf 97926090784102505085681668) (lf 9298240007368015970476) (lf 16107044892)) (node (lf 55528894341157) (lf 5436465223) (lf 1711436586065690716) (lf 125355600674856)) (node (lf 7315267629) (lf 14832853147) (lf 3522861) (lf 126457259802696))) (node (node (lf 13221568645) (lf 68723570860085) (lf 66527500509225) (lf 3187075)) (node (lf 30238650327059) (lf 98530627489893313900199942) (lf 132507191861423) (lf 15435874334)) (node (lf 56628540153895) (lf 62127843434513) (lf 1720444884831944766) (lf 126455917625396)) (node (lf 4228243495) (lf 69825498701915) (lf 3391803) (lf 139652204838996))) (node (node (lf 13355901063) (lf 34638576148511) (lf 136905372803241) (lf 245776)) (node (lf 1269787) (lf 128106595131529) (lf 8892402629997261095088) (lf 13422362659)) (node (lf 8486285992611741450374) (lf 6107586579) (lf 3252619) (lf 15772074038)) (node (lf 132503030849705) (lf 122610177982670) (lf 3178833) (lf 16912449632))) (node (node (lf 900812293645844612) (lf 1548465) (lf 62129722662957) (lf 245788)) (node (lf 10551960982613777399830) (lf 1925339) (lf 2089143) (lf 16107044899)) (node (lf 1044931881915957384) (lf 122060220711062) (lf 3490079) (lf 15436636262)) (node (lf 31339638464533) (lf 130307766132933) (lf 3391845) (lf 16643981419)))) (node (node (node (lf 1597575) (lf 66524279136309) (lf 66528037642343) (lf 3457393)) (node (lf 29139004465171) (lf 117111478853765) (lf 62129856897103) (lf 286750)) (node (lf 99517145063557) (lf 6375989319) (lf 141304224653533) (lf 131952670539816)) (node (lf 90673421238059478307602444) (lf 53332555816989) (lf 3391797) (lf 136352864600136))) (node (node (lf 7231862348606289805445) (lf 68723570810909) (lf 132506789404873) (lf 3416479)) (node (lf 47832446984199) (lf 127008023060679) (lf 1974385) (lf 16912449566)) (node (lf 88858040197222780681601030) (lf 53331750363153) (lf 1153061708313116862) (lf 136351522422836)) (node (lf 7449600047) (lf 69825498701903) (lf 3227973) (lf 14362173526))) (node (node (lf 22541129293831) (lf 69823216672815) (lf 8855486620552901755048) (lf 12080021520)) (node (lf 12483518610) (lf 1044949476249747592) (lf 1007715) (lf 14362001443)) (node (lf 89464347826477860678582308) (lf 14765695172) (lf 3350935) (lf 139650191573046)) (node (lf 16174686377) (lf 53332690051153) (lf 3473751) (lf 131956697071716))) (node (node (lf 13691363460) (lf 1597507) (lf 68726792429613) (lf 12080021532)) (node (lf 303139) (lf 7315529805) (lf 2039929) (lf 16912449571)) (node (lf 1433773) (lf 6510272585) (lf 3211559) (lf 16107044931)) (node (lf 11363464594523139899412) (lf 129757943210180) (lf 3539301) (lf 17046683755)))) (node (node (node (lf 1089541) (lf 4228358203) (lf 66527500754985) (lf 3252619)) (node (lf 14295408787) (lf 125908377182341) (lf 69826438291535) (lf 12214255646)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 140754468831452) (lf 100067638165556)) (node (lf 15906218149) (lf 53332555702301) (lf 3522869) (lf 14227865684))) (node (node (lf 2617434119) (lf 16980091067) (lf 128108608430249) (lf 3539325)) (node (lf 12282159239) (lf 8486430125394151096454) (lf 13577312605488242360368) (lf 12080021539)) (node (lf 96218610196615) (lf 132505178595529) (lf 17249067249) (lf 13087719478)) (node (lf 16040452263) (lf 52232909938719) (lf 3227975) (lf 138552827412566))) (node (node (lf 40134926016521) (lf 17114325179) (lf 909419) (lf 14227767312)) (node (lf 33537051025429) (lf 1695949) (lf 679987) (lf 15301640227)) (node (lf 97318121824421) (lf 120960574849172) (lf 3547567) (lf 14228676692)) (node (lf 3557187603) (lf 1876069) (lf 3318163) (lf 15435915366))) (node (node (lf 43432789811215) (lf 811075) (lf 139104396091621) (lf 13422362652)) (node (lf 1351843) (lf 14027432133) (lf 8523849851) (lf 98967321215016)) (node (lf 1433763) (lf 8120967253) (lf 3457321) (lf 16912449603)) (node (lf 12617949332) (lf 1892455) (lf 3457383) (lf 139654083887216))))) (node (node (node (node (lf 9518817198302440767492) (lf 11437260579666835947558) (lf 13208364209916567142438) (lf 3342701)) (node (lf 5570207763) (lf 55531042054213) (lf 139104127590605) (lf 15435874332)) (node (lf 29139809902597) (lf 15906611405) (lf 8255135803) (lf 116559507521576)) (node (lf 1417261) (lf 6376087635) (lf 3260715) (lf 117661166649416))) (node (node (lf 4630814725) (lf 104466222637210) (lf 57731139051561) (lf 3473785)) (node (lf 117110136283269) (lf 56630687899719) (lf 132507192058063) (lf 14362001438)) (node (lf 30239724216359) (lf 1712209) (lf 2089087) (lf 117659824472116)) (node (lf 3288719399) (lf 121510666338508) (lf 3506487) (lf 131955623329876))) (node (node (lf 13355786375) (lf 139100905971885) (lf 136904835899561) (lf 3473791)) (node (lf 1237129) (lf 114912455614661) (lf 132507057660081) (lf 1597475)) (node (lf 100617059360903) (lf 6107603027) (lf 3162371) (lf 125356540198966)) (node (lf 62125695639569) (lf 105785658228184424664121374) (lf 3260747) (lf 1925216))) (node (node (lf 13490004101) (lf 1564861) (lf 1941613) (lf 16107044880)) (node (lf 10478164998020038557708) (lf 1794255) (lf 2039991) (lf 1925155)) (node (lf 792726454291169416) (lf 5839052823) (lf 3490077) (lf 15301640259)) (node (lf 31339638579237) (lf 13134550210374361710628) (lf 3514795) (lf 139653412798566)))) (node (node (node (lf 1597573) (lf 11437260579116744491030) (lf 66527500755045) (lf 3375473)) (node (lf 10403111059) (lf 117111747322053) (lf 9298226494919463764140) (lf 16643981340)) (node (lf 55528894275589) (lf 6376005711) (lf 1711436586065690684) (lf 126455112319016)) (node (lf 4094009381) (lf 14967070875) (lf 3457327) (lf 13422649416))) (node (node (lf 11074183301) (lf 68723570860061) (lf 136904835916005) (lf 3219847)) (node (lf 47832446984211) (lf 118211393167559) (lf 140203773452463) (lf 1925150)) (node (lf 56627600613383) (lf 62128917192781) (lf 1720444884026638398) (lf 12080472116)) (node (lf 3154436111) (lf 53332690034719) (lf 3277117) (lf 14362083414))) (node (node (lf 13356032135) (lf 69823216705591) (lf 132506789159081) (lf 286736)) (node (lf 17044376608787) (lf 1044949476249747652) (lf 9445818464107209818288) (lf 13423108168)) (node (lf 8486322024707295297670) (lf 102157552558725185994768402) (lf 3260675) (lf 131953610063926)) (node (lf 16174686383) (lf 139652943790294) (lf 3277139) (lf 17046683744))) (node (node (lf 15944059559941) (lf 2105533) (lf 68727060930637) (lf 286748)) (node (lf 10551960982613777399822) (lf 1053962173398220994) (lf 1892567) (lf 16107462768)) (node (lf 1044931881915941000) (lf 6510272597) (lf 3522847) (lf 876611)) (node (lf 11363464596172608782372) (lf 130307766132901) (lf 3424613) (lf 16644923512)))) (node (node (node (lf 1335443) (lf 66524279136297) (lf 62129454243913) (lf 3482023)) (node (lf 29139004465157) (lf 125907571875973) (lf 62129856897071) (lf 1335326)) (node (lf 125906229469349) (lf 7449731143) (lf 141304224653501) (lf 136350717116456)) (node (lf 11879686309) (lf 68725987057749) (lf 3424565) (lf 138551887888456))) (node (node (lf 1105927) (lf 68723570745373) (lf 132506789404841) (lf 3441021)) (node (lf 10256777031044682629126) (lf 118210990497927) (lf 62129856946225) (lf 17046683678)) (node (lf 88859811084653856798556166) (lf 62127843385361) (lf 141304359002353) (lf 138550545711156)) (node (lf 91277957943850287122137102) (lf 53332689936415) (lf 3293509) (lf 15772336214))) (node (node (lf 40134925950983) (lf 69823216672799) (lf 9150634525732254580904) (lf 12214255632)) (node (lf 14631002258) (lf 1044949476249731208) (lf 1007699) (lf 14362632278)) (node (lf 89464347826474012186542088) (lf 14765695124) (lf 3416479) (lf 13422362691)) (node (lf 1080961229026328744) (lf 6510321745) (lf 3359067) (lf 136354743648356))) (node (node (lf 13691617421) (lf 565315) (lf 110016382146554406048989228) (lf 12214255644)) (node (lf 319523) (lf 5436448781) (lf 206716307046456) (lf 16912769148)) (node (lf 1417379) (lf 8120967255) (lf 3227943) (lf 16107724912)) (node (lf 11363464596172608667668) (lf 129757943210148) (lf 3359079) (lf 17047576702)))) (node (node (node (lf 1409359877) (lf 4094124059) (lf 66528037642341) (lf 3375481)) (node (lf 117110136283283) (lf 8412634141899923931268) (lf 69826438291503) (lf 548894)) (node (lf 8412490009117514285188) (lf 14027448463) (lf 140754468831420) (lf 12080144436)) (node (lf 15906349229) (lf 68725987057693) (lf 3359031) (lf 125358553464916))) (node (node (lf 4764917767) (lf 139100906021045) (lf 136905372803301) (lf 3359103)) (node (lf 14429642887) (lf 8486466157489704943750) (lf 13577312604388730732592) (lf 12080930868)) (node (lf 127005338443943) (lf 132505178579145) (lf 141304224751857) (lf 109963377180726)) (node (lf 8781505959783715618958) (lf 69825364451359) (lf 3342663) (lf 139652339056726))) (node (node (lf 11342520455) (lf 12819292335) (lf 876643) (lf 14362001424)) (node (lf 51131384569883) (lf 1679555) (lf 1666398938913718322) (lf 15302156388)) (node (lf 92919941079177) (lf 1761367) (lf 3383707) (lf 14362001475)) (node (lf 3959873587) (lf 59930162520101) (lf 3375457) (lf 15772467302))) (node (node (lf 13825597574) (lf 1614019) (lf 132507057823949) (lf 14227767324)) (node (lf 1368227) (lf 14832771277) (lf 8389615707) (lf 100066832859176)) (node (lf 1532079) (lf 8120868937) (lf 3522857) (lf 16913031292)) (node (lf 12148048020) (lf 56631493189671) (lf 3506535) (lf 138555109113976))))) (node (node (node (node (lf 1106053) (lf 11437260579666835947542) (lf 1071984270166769830) (lf 3211631)) (node (lf 3422740499) (lf 55530236715013) (lf 139104127590573) (lf 876572)) (node (lf 55528894308389) (lf 15906480269) (lf 2072701) (lf 117659019165736)) (node (lf 3288703013) (lf 104576584825608357357961242) (lf 3309867) (lf 13422559304))) (node (node (lf 10000343173) (lf 1548349) (lf 66528037642313) (lf 3506553)) (node (lf 954862087049461892) (lf 56630687948871) (lf 140203907735759) (lf 786462)) (node (lf 56628003282983) (lf 62128917192783) (lf 1720444884832075870) (lf 12080382004)) (node (lf 4228259887) (lf 138553297944780) (lf 3522871) (lf 136353669906516))) (node (node (lf 10134610055) (lf 1135011022429913260) (lf 128108474212521) (lf 3506559)) (node (lf 1220745) (lf 128107132035269) (lf 9445818464107210014928) (lf 1335363)) (node (lf 127005875298439) (lf 5704933395) (lf 3187075) (lf 126456051843126)) (node (lf 11216124826914795126800) (lf 140202699612375) (lf 3293515) (lf 16107044960))) (node (node (lf 110512261111941) (lf 1564849) (lf 68727060930661) (lf 16643981328)) (node (lf 34636696870935) (lf 1925327) (lf 2089191) (lf 1335403)) (node (lf 1044931881915957412) (lf 12617996332616565440534) (lf 3522845) (lf 15302418532)) (node (lf 33538661834773) (lf 13134568224772871192612) (lf 3539297) (lf 16107044971)))) (node (node (node (lf 1204359) (lf 104465886920854) (lf 57731273498697) (lf 3408241)) (node (lf 84672462880915) (lf 125907840344261) (lf 1957999) (lf 16912449564)) (node (lf 88255274378863047984037892) (lf 7449747535) (lf 1711436586065559612) (lf 11275165736)) (node (lf 7315234853) (lf 122060556427418) (lf 3178801) (lf 15772221512))) (node (node (lf 13221666949) (lf 33538661785629) (lf 128108608659657) (lf 3375485)) (node (lf 30238650327047) (lf 127007486189767) (lf 140203773255855) (lf 16107044894)) (node (lf 56628540203047) (lf 53331750395921) (lf 14093884496544365527102) (lf 15772057652)) (node (lf 7449468967) (lf 69825498701911) (lf 3547567) (lf 125358687682646))) (node (node (lf 7305658333200028598407) (lf 69823216705567) (lf 136904835670185) (lf 1335312)) (node (lf 32437673631771) (lf 936859236700815496) (lf 9445818464106941382832) (lf 14227767331)) (node (lf 1384489) (lf 1744981) (lf 3293443) (lf 136351656640566)) (node (lf 11879686313) (lf 139652943790286) (lf 3359063) (lf 126459138850916))) (node (node (lf 24740957921293) (lf 2105521) (lf 68727060930605) (lf 1335324)) (node (lf 10551960982613777367054) (lf 5436448837) (lf 1892535) (lf 16643981347)) (node (lf 385059) (lf 5839167561) (lf 3178789) (lf 1925187)) (node (lf 11363464596172608782356) (lf 128108474179749) (lf 3457381) (lf 16912449643)))) (node (node (node (lf 1597587) (lf 66524279119913) (lf 62129454243881) (lf 3391859)) (node (lf 46732801187861) (lf 125908377247941) (lf 69826572574799) (lf 11274616862)) (node (lf 125905424130181) (lf 14027448519) (lf 141304224522429) (lf 138549740404776)) (node (lf 15906250925) (lf 53332555767837) (lf 3473717) (lf 139651399532616))) (node (node (lf 2617319431) (lf 11658900734477227884572) (lf 136904835915977) (lf 3473789)) (node (lf 12282159251) (lf 127007083520135) (lf 13577312605488510992464) (lf 11274616867)) (node (lf 88859811120685952352403462) (lf 62128917192721) (lf 17249067261) (lf 139650057355316)) (node (lf 11879702695) (lf 69825498701855) (lf 3342661) (lf 131955757547606))) (node (node (lf 22541129293829) (lf 69823216607263) (lf 1925227) (lf 1597456)) (node (lf 14631256219) (lf 647235) (lf 1007667) (lf 786467)) (node (lf 89464347826477860678582280) (lf 14295793812) (lf 3482023) (lf 13423370312)) (node (lf 3691421747) (lf 1585320401457348688) (lf 3490139) (lf 138553766936676))) (node (node (lf 17043571204103) (lf 581699) (lf 110016824881924623630434348) (lf 548892)) (node (lf 417827) (lf 7315497029) (lf 17249018089) (lf 17046683683)) (node (lf 1532077) (lf 8120885321) (lf 3375401) (lf 16643981379)) (node (lf 103366241058964) (lf 127558718357668) (lf 3408231) (lf 136355548954736)))) (node (node (node (lf 4630585349) (lf 94905178124558541550665754) (lf 62129454227497) (lf 3408249)) (node (lf 12147925125) (lf 8412670172895966150788) (lf 110620845065368920025317422) (lf 1597470)) (node (lf 8412526037914533249156) (lf 16040714439) (lf 140754468700348) (lf 13087703092)) (node (lf 15906218125) (lf 68725718556701) (lf 3408183) (lf 126458065109076))) (node (node (lf 4765048839) (lf 12685058221) (lf 132506789388489) (lf 3383707)) (node (lf 14429905047) (lf 1646665) (lf 132507192107217) (lf 12214255651)) (node (lf 100616656707719) (lf 114912791199944) (lf 17249050873) (lf 116560447045686)) (node (lf 1450033) (lf 69825364418639) (lf 3162443) (lf 15301640288))) (node (node (lf 13490004103) (lf 17114325175) (lf 1007723) (lf 786448)) (node (lf 51131384569877) (lf 1794253) (lf 2089209) (lf 15435874339)) (node (lf 128104447402149) (lf 5839151175) (lf 3277079) (lf 14362894422)) (node (lf 3691405331) (lf 59930162274341) (lf 3408225) (lf 131956831289446))) (node (node (lf 13825851535) (lf 1630403) (lf 132507057823917) (lf 14362001436)) (node (lf 1351717) (lf 15906513101) (lf 8389615675) (lf 11274838056)) (node (lf 1925295) (lf 8120967241) (lf 3162411) (lf 17046683715)) (node (lf 1499191) (lf 13208364209916567371846) (lf 3539303) (lf 139654620758136))))) (node (node (node (node (lf 1204357) (lf 11437233557518980268054) (lf 1908841) (lf 3285391)) (node (lf 10134659219) (lf 55531042021381) (lf 8855504637150434525356) (lf 1925148)) (node (lf 55528088969221) (lf 1695823) (lf 68726792364093) (lf 11275075624)) (node (lf 4094042157) (lf 14967087323) (lf 3326251) (lf 125357748158536))) (node (node (lf 11074084997) (lf 33539064504349) (lf 66528037642281) (lf 3539321)) (node (lf 1237015) (lf 56630687883271) (lf 140203907735727) (lf 15301640222)) (node (lf 30239321546759) (lf 53331750412305) (lf 1720444884832075838) (lf 125356405981236)) (node (lf 7449485359) (lf 1826911) (lf 3359035) (lf 138552693194836))) (node (node (lf 11208417415) (lf 1564735) (lf 136905372803273) (lf 3539327)) (node (lf 10067542152) (lf 114912455598217) (lf 9445818464107210014896) (lf 1597603)) (node (lf 8486322024707362447522) (lf 6107619411) (lf 3227907) (lf 12214689846)) (node (lf 11879702697) (lf 140202699579599) (lf 3342667) (lf 16643981408))) (node (node (lf 13490266249) (lf 2105535) (lf 62129722662989) (lf 17046683664)) (node (lf 52231030431767) (lf 1794243) (lf 2089175) (lf 1925283)) (node (lf 1044928033423917192) (lf 14967038151) (lf 3359007) (lf 15435874371)) (node (lf 33538930286629) (lf 13134568226422339960868) (lf 3375461) (lf 16108052592)))) (node (node (node (lf 1335431) (lf 31339772813353) (lf 57731273498665) (lf 3441009)) (node (lf 1220629) (lf 125908377215173) (lf 69826572574823) (lf 17046683676)) (node (lf 99517413531813) (lf 5436465167) (lf 1711436585126035516) (lf 15771959336)) (node (lf 7315365933) (lf 1810525) (lf 3375413) (lf 131954818023496))) (node (node (lf 13221798021) (lf 68723570810925) (lf 136905372803303) (lf 3391869)) (node (lf 47832447049751) (lf 113812943986823) (lf 9372022478413690945710) (lf 16643981342)) (node (lf 56628540137479) (lf 62128917192777) (lf 140203773386943) (lf 131953475846196)) (node (lf 4228243471) (lf 53332690001951) (lf 3178821) (lf 126458199326806))) (node (node (lf 1122313) (lf 34638307647519) (lf 9150666052579048063144) (lf 11274616848)) (node (lf 50029859676187) (lf 1044945627757707400) (lf 9445818463007429755056) (lf 14228414548)) (node (lf 26940786663461) (lf 121510330671253) (lf 3326211) (lf 138550679928886)) (node (lf 16174686381) (lf 139652943757518) (lf 3424599) (lf 15772450916))) (node (node (lf 42333143965709) (lf 140750240579760) (lf 68726792429645) (lf 11274616860)) (node (lf 1335331) (lf 6241787981) (lf 1761463) (lf 16644333688)) (node (lf 10994736881380318609442) (lf 8120885333) (lf 3227941) (lf 1925315)) (node (lf 11363446580124630417428) (lf 130307497435301) (lf 3506533) (lf 16913358972)))) (node (node (node (lf 873787397950718084) (lf 1531963) (lf 66527500755017) (lf 3539315)) (node (lf 12147925139) (lf 125907840311429) (lf 69826572574767) (lf 12080021534)) (node (lf 125906229436549) (lf 14966989007) (lf 139104127525053) (lf 139649252048936)) (node (lf 12684992677) (lf 68725987057741) (lf 3506485) (lf 117661971955796))) (node (node (lf 4764803079) (lf 12685107381) (lf 136904835915945) (lf 3506557)) (node (lf 14429642899) (lf 118211393151111) (lf 13577312605488510992432) (lf 11275624488)) (node (lf 100617059377319) (lf 101553901283135817486237712) (lf 17249067257) (lf 12214362166)) (node (lf 12819226791) (lf 69825364451415) (lf 3211591) (lf 136353804124246))) (node (node (lf 40134925950981) (lf 12819325111) (lf 893035) (lf 13422362640)) (node (lf 15944730714125) (lf 12175328519692063703106) (lf 811059) (lf 1335392)) (node (lf 89464347826477860678565896) (lf 120960574849172) (lf 3514795) (lf 14227767363)) (node (lf 3959857203) (lf 6913040483) (lf 3211615) (lf 139653278580836))) (node (node (lf 25840603766799) (lf 680003) (lf 110016824868412175078228012) (lf 1597468)) (node (lf 811043) (lf 7315628109) (lf 17181909224) (lf 17046986878)) (node (lf 1925293) (lf 6510256201) (lf 3408169) (lf 16644595832)) (node (lf 12617949348) (lf 129757741613220) (lf 3424615) (lf 138554572243056)))) (node (node (node (lf 2483200005) (lf 12685107355) (lf 66527500738633) (lf 3424633)) (node (lf 14295408773) (lf 1630279) (lf 110621361578709332567638062) (lf 13422362654)) (node (lf 8412526040113556504708) (lf 16040845519) (lf 139104060407996) (lf 109963242962996)) (node (lf 8707709976289488437388) (lf 139103053766869) (lf 3424567) (lf 14227955796))) (node (node (lf 10134560903) (lf 16980091061) (lf 132506789388457) (lf 3408255)) (node (lf 963870385950048390) (lf 4899528773) (lf 141303419363537) (lf 12215148598)) (node (lf 127005875314855) (lf 131955422773452) (lf 17249050865) (lf 117659958689846)) (node (lf 62125695688745) (lf 69825364418591) (lf 3195211) (lf 15435874400))) (node (node (lf 110512261111943) (lf 17114325167) (lf 1941739) (lf 15435874320)) (node (lf 10478164998020038606868) (lf 1925325) (lf 2040039) (lf 15436374118)) (node (lf 128104984289445) (lf 5839151127) (lf 3375389) (lf 786499)) (node (lf 1482805) (lf 13134568226422340206660) (lf 3473761) (lf 136354877866086))) (node (node (lf 1543675923) (lf 1613893) (lf 139104396091597) (lf 786460)) (node (lf 29140078370853) (lf 14832738501) (lf 8523833435) (lf 13087604776)) (node (lf 1532067) (lf 1794139) (lf 3195179) (lf 17047249022)) (node (lf 34638441930791) (lf 13208364209916567371814) (lf 3178861) (lf 139654889193596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20061be83790f01 0x200e39f83730e81 0x1e5c402c3730f31 0xde41b787aa900f) (w 0x14a2405c8071013 0x203e129880d89f2 0x96612c825f0301 0x17a2269c4d30a51)) (q (w 0x204630685e98c62 0x81a2e6c63d0b99 0x166a409c40109ae 0xed440748158c7a) (w 0x2066318862e902f 0x48c101481b8bba 0x1604086816f04a2 0x151c2a285490ada))) (q (q (w 0x149a2b6c0030a86 0xb414d481d891e 0x14641a8835308f2 0x208604480d0903f) (w 0x208e29484d50409 0x2bc412c1d50409 0x20a631e863a904f 0x1434294882b8c5a)) (q (w 0x20be27c83bf105b 0x28c418c29106a9 0x142440c860c9067 0x14f43e44835896a) (w 0xff241cc4f7106f 0x18f430d483b87ae 0x14d428e483d8c76 0x21060508352907f)))) (q (q (q (w 0x15862c986210ac1 0x13743ca84470ff1 0x14f43ff484389ee 0x18ac2df48458a6e) (w 0x212611f883e908f 0x212e31d863d0bb5 0x12e22c9c6210b25 0xacc026484d8822)) (q (w 0x1fec29a87fc909f 0x20542c74845908a 0x13da429c20310a3 0x8440f74855889a) (w 0x38c2b081f090af 0x17862f185e08ac3 0x216e322885987aa 0xd4242ec5dd07a9))) (q (q (w 0xacc1b4485f8516 0x218e20587bc90c3 0x19ea432c44709ed 0x602433c6710142) (w 0x6ac1014869839a 0x166c10141ab835e 0x215e0ea8856835f 0x1eea435c4630a3d)) (q (w 0x21be26e886d89c2 0x21c638180a10df1 0x21ce3c080a10e3d 0x17cc43ac63d0c15) (w 0x1c64050873c90ef 0x1cc405087a490f3 0x155e2ab856290f7 0x158e39a80a10f51))))) (q (q (q (q (w 0x21f639780a10f45 0xb5c2c285d90b89 0x13843c1487f82de 0x74413748818f22) (w 0x221615980169107 0x161a443c23f0a39 0x215a2c3c16f0aa2 0x1872429c21110a6)) (q (w 0x214a444c5910c62 0x4f4106485383aa 0x223626b83e29117 0x212e1ea884b101d) (w 0xbe616782f905a1 0x5a447c6310b21 0x22123bbc6ef0eee 0x7440b5488584fa))) (q (q (w 0x3e407d81669123 0x225623185209127 0x17ca44bc6210c3d 0x226e2f388998c7a) (w 0x100244ec4ff0a51 0x484026489b9136 0x16140b7489f8566 0x21d643a863a8b0b)) (q (w 0x2136247852b109a 0x5a2450c8750a4d 0x188a451c4390282 0x155630884f30aaa) (w 0x5a452c31d095d 0x1afa34ec6930d3a 0x7440b448a789de 0x164c31948a98896)))) (q (q (q (w 0x22ae31086328b27 0x1432456c5930a19 0x205c35148af8736 0x22ce1c7850c9163) (w 0x22d62ad863b1019 0x1ea2416c4f91059 0x205c34f48b78a6e 0x122231dc55b0c76)) (q (w 0xa3c1fa48b98602 0xe6c45681ea9177 0x211c30248bd8462 0x127624e860585ae) (w 0x167a2e7c6210b9d 0x80c2cfc6410c42 0x18642a348478a52 0x23060018581117f))) (q (q (w 0xfc41fa81990911 0x8ec12181809187 0xc45f85c08477 0x18bc286424385ae) (w 0x7540f548bf8aa6 0x231e26883e0918b 0xf8a464c1d50405 0x15442a748cb820a)) (q (w 0x65426088b88a9f 0x44c1f9816b07ea 0x154608281508983 0x13e428448b9883a) (w 0x233e27c850c919b 0x13e41da8253108d 0x15242a38002908f 0x6be2ad81ae8a8f)))))) (q (q (q (q (q (w 0x15260db81b504dd 0x122a262c33d0989 0x234626384cd05fa 0x15ea469c5870c11) (w 0x15642d2457b8ab2 0x235e09d818091ab 0x5ba2acc5590b31 0x16040b745999182)) (q (w 0x230626b82028b03 0xb5a46cc4d107bd 0x8dc0c045c18b82 0x1846309861091b7) (w 0x17a42bb48dd8bbe 0x238601581f891bf 0x195a471c19703f1 0x14a232bc32f066a))) (q (q (w 0x150c00148e589aa 0x184c2bc45438a8a 0x15e60ea82068a8b 0xd4a473c3b50d41) (w 0x23ae04788e9871e 0xfd2476c32305a5 0x94c35648ef8532 0x23ce129882e91e3)) (q (w 0x108e082842302a5 0x156e2ad859b040d 0x7b42cdc4d50a19 0x154e2a985910c5e) (w 0x164638283ad0e2d 0x15d2317c4d503d9 0x2bc35948f58c7a 0xe4c1cd867a91ef)))) (q (q (q (w 0x23ee232850891f3 0x236a47ec1d5108d 0x21d425b48db847a 0x9fc1ac48ff8a4a) (w 0x240e26b83e09203 0xbf4263490583de 0x228425b42fd899a 0x146c1f581f69143)) (q (w 0x123c292490789ee 0x334067887e9213 0x243643a84b89217 0x1884320490f8a4a) (w 0x244e45585ea9223 0x23840fb49158a16 0x8fc3f788da91c3 0x5d408d81f6922f))) (q (q (w 0x126424d887e9233 0x183e310860e9237 0x11941ff85f7096e 0x203a48ec3d7091e) (w 0x13641b2491f877e 0x13662d085d10416 0x168429684d50415 0x17e431086130c82)) (q (w 0x204425b452d8bee 0x248626883fc9023 0x94c05783bf09b1 0x135c2d2820a89b3) (w 0x14b432383ff0b5a 0x94c05783bf123e 0x169606783848a5b 0x1f9a2f5c6210bd5))))) (q (q (q (q (w 0x146a491c78d088e 0x18f42af492588c6 0x33c2d280df0ba6 0x24442fb455f868e) (w 0x174e27c890e8b4b 0x17ca2fcc6130bf1 0x83c39a45f391ea 0x1dc48548f58ea2)) (q (w 0x8c41ce882e921f 0x1d403b85989223 0x3a407680cd0196 0x32e232850a80eb) (w 0xd622f6c6130bd9 0x22ac30f4927871e 0x24a613f82cc9157 0x96012802703e9))) (q (q (w 0x24ae21484190f11 0x1e72496c4790a35 0xd52497c7a3091e 0x153c00149318142) (w 0x38c036890a8a9f 0x10843e8493381be 0x183425a4935884e 0x1fe40e18666926f)) (q (w 0x14b6247852c9273 0x24ee3a580af0d59 0x7ea49ec39d0a19 0xf5c1ff493f822e) (w 0x238e47181fa9283 0x2fa307c60f0c3d 0x83230fc007000a 0x12da4a1c121048e)))) (q (q (q (w 0xf5c2004945891e 0x14824a4c2a3128f 0xa3c08d494b8332 0x1e8a4a6c1fb06aa) (w 0x14aa4a7c6590386 0x18842fb49518b4a 0x18860fe88a68bef 0x229e12082390301)) (q (w 0x9160b8817b0489 0x15aa4a9c02906a9 0x84c38c456b8b5a 0x83c3a649558e62) (w 0x25564aa8957842a 0x12ba0a3c0fb028d 0x9f415d44af88c2 0xae613e82b88577))) (q (q (w 0xa6a14ec27b0539 0x3ec0a5429b84f6 0x52607d81488297 0x1222243c45f090d) (w 0x117c245448988be 0x46e07c811a8917 0x47208cc0f90231 0x3e408f411d81f2)) (q (w 0x229623088a4823f 0x11d223bc45708ed 0x115c239447588ae 0x4c6079813088e7) (w 0x4ca09ac0f30269 0x9dc1a5413381e6 0xaa613a82a88697 0xa2224fc459093d))))))) (q (q (q (q (q (q (w 0x3c4086428984e6 0x228e02f88a2821b 0x24624a4c40d1291 0x102448e491982fe) (w 0x207e173881e923b 0x246a1dcc3b90abd 0x3c42b6455f88b2 0x15362a680028adb)) (q (w 0x5ba001c54b0005 0x15fc0b7454b8afa 0x5be2c1816e8afb 0x6ca0c8c5890321) (w 0x169c10e41b38b16 0x8762d4821c8aff 0xb5a2c1c5bd05ad 0x170c16b45898b7e))) (q (q (w 0x169e2e282d68b17 0xd2a16bc5c705ad 0x17541c2434b8b96 0x16a630a84da870b) (w 0x159a26dc61709b5 0x18f42bf45678c7a 0x876318821c8aff 0x6ca2d4c6310b51)) (q (w 0x178c2b441b38c26 0xe162f183848ad3 0x6422b2c5ad0ac9 0x18a42a541918b5a) (w 0x160e31485828a97 0x16222bec62b0af9 0x18642b745898c56 0x15ce30c85728adf)))) (q (q (q (w 0x16e22d6c6190b61 0x181c00145b18c32 0x5be303816e8007 0x16ca2c5c6070b15) (w 0x17642a645b38bb2 0x169e2ec85a68a9b 0x5a2dcc76f002d 0x9ec00b42e185c2)) (q (w 0x16f6361801684f7 0x5a138c271002d 0xb6c00b427d84fa 0xb9e173801685b7) (w 0x5a2dfc6ff002d 0x1d5400b45c38eca 0x171e3ac80168b8b 0x5a2e5c77b002d))) (q (q (w 0x1dcc00b45d58efe 0x178e3ae80168bb3 0x5a303c739002d 0x1d8400b46138ed2) (w 0x185e38e80168c2b 0x5a30cc655002d 0x5417540178cee 0x18a636382ea802b)) (q (w 0xbaa005c00b05d5 0x1b9c31440118022 0x16e637385b885d7 0x9c22dec0ef0b79) (w 0x1adc2df42718d8a 0x170e36d85c28b7f 0x171a2e2c6cb0b89 0x1bcc2e545c78d9e))))) (q (q (q (q (w 0x175637b85d48b97 0x178a2ecc6eb0bb1 0x1afc30345e38da6 0x184e36f86128c0f) (w 0x185a30ac6d70c29 0x193430c46178d76 0x5e33680168c33 0x1302314c2dd103d)) (q (w 0x41448244c18886 0x18c608283e68c57 0x18f6082888d03d5 0x193621484210f0d) (w 0x19560ec81d70b31 0x19de0f981ed0206 0x7ec47180270235 0x223c2f4863c8d7f))) (q (q (w 0x4400a87768c7b 0x9ea361c7eb0016 0x1dda363c0b9016a 0x7aa373c0b9016a) (w 0x18cc2ac85eb1206 0x1074232850b0c72 0x235410246ff820a 0x94c48f82110c8e)) (q (w 0x31a38ec0af03aa 0x147239cc0290c3e 0x14223aac4870336 0x206407480cb01b6) (w 0x247c323863f0ad6 0x119427c83bf04a6 0x59c0c9811e8eb3 0x50421c88a30ebb)))) (q (q (q (w 0x94c10888268ec3 0x13cc44481ec8ecb 0x21fa3b4c21103aa 0xf8c22b818905ea) (w 0xa8c394476f87c2 0x123c39447738e3e 0x9f4167477b8e5e 0x1dfe05a80b90d8e)) (q (w 0x1f7240fc11103f5 0x1462444c40b0836 0xd4418087558eaa 0x3a448780ec911b) (w 0x16fa482c0ed00f2 0x12ea487c0b9016a 0x17b41f0460f8c1e 0x1bfc0f584d10b2a))) (q (q (w 0x246e2328105083a 0x246a48fc38f07a9 0x7da37fc6ff09aa 0xa2248cc9190056) (w 0x134428445af8b5e 0x246e2f4881907c2 0x90e1a283430485 0x25661818199090d)) (q (w 0x256e28d851d03ee 0x2576092812b0b31 0xffa48cc91903f1 0x257e1eb848f0252) (w 0x12d24b0c3a91139 0x4a44a0496388ce 0x3cc078815092cb 0x169c300847692cf)))))) (q (q (q (q (q (w 0x109c20e87d288ef 0x18061c788948b4f 0x10024b4c303090d 0xed4295496b8252) (w 0xabc166496d84a6 0x217e1d0885e92df 0x80a4b8c0a306a5 0x49c103497389aa)) (q (w 0x2c00885d492eb 0x118c25a49778fe6 0xf5c24783fc92f3 0x25f6126852892f7) (w 0x3c407b83e10db1 0x2354414882292ff 0xf7a4c0c5e50bb6 0x13e4065498388ca))) (q (q (w 0x8ac27e850c930b 0x6940d385268457 0x262629a851a930f 0x115c2c185ff08e9) (w 0x68c4b989869317 0x152c2c64973834a 0x160c2e441c5838a 0x62423a4337866e)) (q (w 0xa242a785b488eb 0xf822c6c2730042 0x694101445b88b6 0x3cc07881528b6b) (w 0xee01d84008b93 0x26360d381a31281 0x7e24c7c5ed0c45 0xe401d4991847e)))) (q (q (q (w 0x264e1eb83de8077 0x1d2a4cac23f0a35 0x1dc24cbc74f0a7e 0x180a4ccc7790a7e) (w 0x180e22b84750b0e 0x117622e84590a49 0x116a4cdc3d70075 0x2364285445b88ae)) (q (w 0x2676017827a91b3 0x54a4cfc4810235 0x442e1401f803e 0x245a4d0c00b002a) (w 0x267248bc23f0de6 0xe9c1b4499d81f2 0x149a4d1c0a7053e 0xbfc1d249a58a02))) (q (q (w 0x120428d49a786aa 0x26ae00a827c9353 0x5400580110bc5 0x238c4a649ad8f66) (w 0x26c6419809b135f 0x3b24d9c95112c9 0x237c0a949b58ad2 0x237e1eb812907c6)) (q (w 0xbb4284891307bd 0xc4c20049b788de 0x4a41eb840f12ca 0x10c415882d09373) (w 0xd5417f829a9377 0x1c04d89bd86a6 0x1ac41da87fe8137 0x270646a85fc937f))))) (q (q (q (q (w 0xea61d883a90b81 0x25da0d7c1af0ae9 0x6024bbc7f3002a 0x7da4e1c1cf0396) (w 0x270c13749c581f2 0x9642558530938f 0x26aa4e4c23d11b6 0x17624d5c2ab0566)) (q (w 0x272e3f380150022 0x12ec46ec8dd07a9 0x23b613f88ec939b 0x273e17c829d059d) (w 0xbe616882f9067d 0x274616880290595 0x24924e9c29d0595 0x53c25b49d5844a))) (q (q (w 0x275e30883e11282 0x14924ecc32307a9 0x24644e349db89f2 0x23844cf81f69233) (w 0x234c24f48e18a36 0x11bc1ef48d3825a 0xc0414d42818502 0x271e01e82a8933f)) (q (w 0xff24eec12f040d 0x1c5a184c30d0612 0xed4382830d89ce 0x178431249df875e) (w 0x278e20584f293c3 0x11ca4f2c0a103f1 0x102c208854b0bfe 0x23f411484f3025a)))) (q (q (q (w 0x63c4f286f90422 0x14341ea82f1044a 0x206444b85e10a12 0x205c31f86410c8a) (w 0x1c5c37d870b09f2 0x1c1427384ef09d6 0x1ad41bc83730e06 0xd92239c9df0e1a)) (q (w 0x21fc1a385a907f6 0x63c10d82f1025a 0x75441785090416 0x2064057825309f2) (w 0x21c441989ae8437 0xf54187821b0df2 0x173c2f080e901da 0x190432288d50ad6))) (q (q (w 0x1c0c38086470c7e 0xdac1b880af102e 0x1c1438586fb04a6 0x138426f84e30e2e) (w 0x1ad4239871309ba 0x277c35b870d0dfa 0x86e147811a81db 0x111c187c54109ed)) (q (w 0x123c27c883487f7 0x123c27c88fe88e7 0x1d660578758905f 0x228623284f91141) (w 0x12d247fc4790a31 0x11ec26749af8c22 0x277e26e871688f7 0x2341c4853d0749)))))))) (q (q (q (q (q (q (q (w 0x17416485bf09ee 0xd541a982ff0186 0x14f4076871493cf 0x216c29540ed89ee) (w 0x1c444f4c48f066a 0x3b421a84470e16 0x1c5c327869504a6 0x31c48786fb09ba)) (q (w 0xe3c1b8870113ce 0xf52076c70706a6 0xcd4286890f9036 0x1c4427c823113cf) (w 0x1c5c337864f0e2a 0x27ae26e853d0a82 0x27b6337839b0e29 0xd6c38384dd0b21))) (q (q (w 0x27c6270870493df 0x2dc2df40ed81da 0x27be4f789f093e7 0x138c39c40ed81da) (w 0x27c41ad80ed06aa 0xcd442d896c81db 0xdc43804739891e 0x1ce4388844710b7)) (q (w 0x1c2c38b864f0d2a 0x138c26f84dd0df6 0x1c1c27084f70e0a 0xa6a39cc70713d6) (w 0xfa41808487088e 0x147428c83510482 0xe6c38a853d09ee 0x27c3838739071e)))) (q (q (q (w 0x3b64f780ed0cde 0x13bc39cc3730e09 0x27be0a1820c93d7 0x20b245fc8bf0c7d) (w 0x1bea416c39b0462 0x3b4389821113d6 0xde438340ed8e0e 0x3b44fac70313d7)) (q (w 0x27e61b5870493ef 0x27de4fb84e30e25 0x3b438189f90e0d 0x27e619a84ba81db) (w 0x84438984e101d9 0xff2076c9f70df6 0x14aa150c4910542 0x26bc2ef49f7891e))) (q (q (w 0x1c0420b870a935f 0x27f61bc870293f7 0x27c6381836b13e1 0x241c470c8e112b5) (w 0x27c438949ff847e 0x1c4a4f8c70713ea 0xdf43894a0186e6 0xbc1f6811a9407)) (q (w 0x281e1b88706940b 0x143a504c0bb018d 0x9ac0fc49139226 0xbc13581f49417) (w 0x27c40508a0a941b 0x280a505c0ed0df2 0x2534502870109ee 0x24c40fd88e3005e))))) (q (q (q (q (w 0x27c405087070d6e 0x3b650580ed0df2 0x46a10dc2910435 0x1404294494d91c6) (w 0x260e1eb898293e3 0x123c48488750969 0x280e4718a0490eb 0x522502c28f06a1)) (q (w 0xf82505c20d036a 0x80a507c3d70812 0x186a508c0f301ea 0xb41a94a13902a) (w 0x2241384a1586a2 0x2866057869a942f 0x285a50dc3710ea5 0xe2450ec353142a))) (q (q (w 0x288629e8778943f 0x287c3ab836b0eb5 0x14c250fc75f09c2 0x27c50b4a23894e) (w 0xde450e8756942f 0x28961bc8756943b 0x1dd43af83891439 0x263c1ef4a1d943e)) (q (w 0x9cc20d898f89e6 0xf8a50fc46504f2 0x2c1384a278842 0x2540f64a29802a) (w 0x28b61bc875e9457 0x87c06a4a2f8eae 0x28ce50b81f91463 0x41421088df0ecd)))) (q (q (q (w 0xd54147876309d6 0x1d4c3ad80670dfa 0x13c3af837d06e6 0x8440458273018e) (w 0x28cc50b80d30e36 0x237e39b8a1d145e 0x9e41398105144d 0x28be30e84f2944f)) (q (w 0x462519c4f90b52 0x22c0694a358332 0xdf43af4a37818e 0x28ee03380c69473) (w 0x19c51b4a3d8dfa 0x9e413a896a946f 0x29061b9875e947f 0x274a521c28f06a9))) (q (q (w 0x90428d49d393a2 0x110c2434a45890a 0x291e13784f703a2 0x34a524c5590be1) (w 0xb240344a4b943a 0x13dc0638a4706aa 0x8841d183030a7a 0x22c044800702ea)) (q (w 0x147428d80d50606 0x28745258a310a7a 0xd52044c8df0eea 0xd4a045c35305fe) (w 0x287450b8221934e 0x13843ad40898112 0x1d5c1b588df0eea 0x34a044c75f0112)))))) (q (q (q (q (q (w 0xadc1b4438b8716 0x269e2b485a291bf 0xfc250bc40709ed 0x285c51f4a1d851e) (w 0xebc1b285d10bf2 0x1746057827504ee 0x1a6c2e888550df9 0x1d9c39b84e10eb6)) (q (w 0x1d6c50d875f09be 0x28822e8c75f09c2 0x1a6e1d6890909f2 0x19042e78a1906c9) (w 0xeb413b82750d36 0x173c2a087708b9f 0x1d7c2e884dd0efa 0x13843ad84df0ece))) (q (q (w 0x16c0b445cf8e6e 0x1a6e1b987748ba3 0xe2c1b44a178b9e 0xe2e05d800d0566) (w 0x1d4a50cc23103d9 0x1d6c3ba837d0716 0x2262e78089142e 0xd4a1c5c1d10ba1)) (q (w 0x1d6a50bca370712 0xad41674a1b86e6 0x3a44d382049443 0x28c60ea81ec934f) (w 0x28de0ea82111431 0x133a044c0890ebd 0xa3c1ac4a4783a2 0x25c0464a4b8142)))) (q (q (q (w 0x19c1694a4d816e 0x445144a4f8896 0x2ec46f4a298eda 0xc5c18c853091bf) (w 0x9e413b8a3294a3 0x66e0cd84889467 0x294e37e8a3f0ecd 0x1afa52ac23f11c1)) (q (w 0xce426646bf80ce 0x133c18c84c694af 0x10f414782ca94b3 0x294a52dc2ab0672) (w 0x294e203844b0862 0x1c6c52ec0a11321 0x173c3ba87370422 0x25ec275876694bf))) (q (q (w 0x186c44c8a530ee2 0x9d452184f30ec6 0x1d6c39b85cf0eea 0xc5c1664a53880e) (w 0x298605d836900ba 0x27c04c834f05c2 0x1741704a638556 0xda418b82d1011a)) (q (w 0x2dc1384a658556 0xa445328a678176 0x297c531835514a6 0x1d4c3ad84e70efa) (w 0xe84514837d06e6 0x1d7c04486c5073e 0x28f2514c5cf0eea 0x13cc30d8899147e))))) (q (q (q (q (w 0x299c27587670816 0x290c1aa87630522 0x1d6c1be87530e6e 0x173c3ba875f06e6) (w 0x1da420382ce947b 0x19d4118805d0566 0x2641a7871b04e2 0x1cdc04780a1013e)) (q (w 0xdf43a98a290ef2 0x1dd43af83730eb6 0x42446946758b9e 0xf8c27e894707fa) (w 0x186c2f485a91132 0x102c2798a330c3a 0x1b0413b82d504ea 0x287c13c82730ed6))) (q (q (w 0x1cdc0ea85cf0eea 0x19d633a8a3c85ab 0x9c602d806104e1 0x1d7c0448a4d1435) (w 0x286a044c5cf0eea 0x1d7c0fd811114ce 0x1dd23b5c5cf0eea 0x1daa469c5cf1482)) (q (w 0x1bf4108871b0142 0x173c3ba86750426 0x22413880c70e6e 0x84437e871b0142) (w 0x173c3ba86750426 0x294426540898e6e 0x1d7c0448a2484e3 0x1dd2044c5cf0eea)))) (q (q (q (w 0x1d5a33ac5cf145a 0x19d604486751082 0x1dae2e78a390ee9 0x1d9c14782d50ec5) (w 0x1d5c04484eb06a2 0x19d438d821106f2 0x1dd43af87790e6e 0x286c3b587530b9e)) (q (w 0xb562e787750ebe 0x9e4139840b07bd 0x26ec261816a8ceb 0x107c3b8875300ce) (w 0x1d9c07e84070836 0x19d41f283df0dfa 0x9e413985e9144e 0x173c3ba88d30eb6))) (q (q (w 0x13ac3ad427388c6 0x278c3b3427991a6 0x844139861d04f2 0x9ce2e787750e6e) (w 0x22425889990a31 0x9e613982d50a0a 0x23c1bc83530ead 0x2243af82250ed2)) (q (w 0x147c39b85cf0eea 0x1dc420d82d50112 0x173c3ba827304f2 0x1c6c4208a2484e7) (w 0x1dd43af876304e6 0x1d5a139c0890b9e 0xdf41bc8753140a 0x2242e787750ebe))))))) (q (q (q (q (q (q (w 0x264521408984e6 0x9e6133820c84e7 0xb5623c85330a31 0xf9634d84e30111) (w 0xc3a261c0671151 0x9741064533885e 0xf94277875a8b9f 0x2840fd43e58112)) (q (w 0xf961f2875e8ceb 0x1a6e014802d018d 0x7ea39bc2dd0799 0x31a3a9c113012e) (w 0x15cc09a46bf8d7e 0x2c00a85c68ec7 0x171a3b3c7a10022 0x7da3b5c097013a))) (q (q (w 0x71c43447718226 0xb41a7829c8ef3 0x92c128887e90d3 0x2666017811891a7) (w 0x1f72150c4130541 0x272a4ddc417084a 0x7b24e5c7e70016 0x2641aa46558caa)) (q (w 0x13e411888ae9437 0x7ac0c6850e915f 0x63640c888f045e 0x100249fc09d127d) (w 0x287e07b80f30546 0x1b32512c46507c1 0x123c1ff4a279262 0x28e051881e9453)))) (q (q (q (w 0x13ca40fc1c312cd 0x16f2516c5450c46 0x1b52519c097013a 0x28f63688a3986e6) (w 0x28fe36683790da9 0xdf436a4a418142 0x13bc51e4a538d92 0xfca51ec4e30dda)) (q (w 0x107c36c811308f2 0x111c3744a5f880e 0xffc50f848f0d92 0x298e20380f701e6) (w 0x7e2532ca1309e5 0x4ec0a0823b1466 0x297c3744a3382ce 0x44c45d4a5f884a))) (q (q (w 0x297c21486b494cf 0x11341b886c894bf 0x13dc27086d10daa 0x29ae26e86f494d3) (w 0x28f435e869104a6 0x238622088e094db 0x287c537c4df0db9 0x16842fc88e10d92)) (q (w 0x1a440578a6d0416 0x1af407a80f3047e 0x13dc2038a69147a 0x29a627086d091c3) (w 0x74448c48e191c2 0x3bc11f826f125a 0x139c36849198dc6 0x29c636a837314db))))) (q (q (q (q (w 0x20cc05d80b70b79 0x29ce27586d08b7b 0x23843768a7586e6 0x28451d4a778daa) (w 0xde41be86cd0d92 0x28f435e82130d6a 0x1b342de86c894f3 0xde41be8a790da2)) (q (w 0x1bb436a85bd86e6 0x102c1f14a7b91c2 0x24c4521827f0db2 0xdf436686c90142) (w 0x28442ce85e906f2 0x3c448c824714f6 0x1b5451e86bd01ee 0x29dc36e88e10dda))) (q (q (w 0x104453a86dc9233 0x1b5448c86e909e6 0x28ca53bc8e10dda 0x1b7436c80670226) (w 0x104420d86c90d6a 0x3bc2038a5f084e 0x1ba447086ed0dc6 0x8fc13740ef9232)) (q (w 0x91c2bd8967037a 0x29dc31388d51422 0x1b8e0778a3d0d7a 0x26524b3c2530d21) (w 0x3dc07883e108c6 0x29dc077861d0bd2 0x265611f877081df 0x1b8c35a80ef0db2)))) (q (q (q (w 0x1b74247896c81df 0x191c5388a750dea 0x1b5448c86e911aa 0x1af447086ed0d22) (w 0x94c10546e3947a 0x29c453c86f5014e 0x1a4436a80f501e6 0x1af447086ed01de)) (q (w 0x147a077c6e3147a 0x1bb2371c463044a 0x162c1a548e18a7a 0x162e4b38a108697) (w 0x1b343648a670db1 0x28428a81f89233 0x3bc1bc86cd1082 0x25441ff4a118daa))) (q (q (w 0x3bc50888e092a3 0x3d41a085a881df 0x298c535434181ee 0x11941f085e71132) (w 0x110436e86e90db2 0x3dc0788435088e 0x138436880ef0de2 0x2bc34848e1880e)) (q (w 0xdc43684a11840e 0x238436486d509c2 0x13e41d6890891c3 0x137426f86f50dba) (w 0x3dc0798a289467 0x14dc514c6f514de 0x238432085f709ee 0x13e41d6852494bf)))))) (q (q (q (q (q (w 0x1b4452f8a3294cf 0x1b5407786f109c2 0xd0448c86b494bf 0x18fc20a84130812) (w 0x13e426f8a330dba 0x138436880ef0de2 0x29ac52f88e10daa 0x1ba4470830e9233)) (q (w 0x29d436a48e19232 0x13ca48cc8e10dda 0x23545084a5f8426 0x14e425088d094df) (w 0x29d611b877094e3 0x294a53bc06702d5 0x28fc47086ed1486 0x1bb452088e10dda))) (q (q (w 0x278c36c4a3f91c2 0x1bb448c86dd147e 0x16f43764a4191c2 0x16f636a8a4111c2) (w 0x162427d83430b51 0x1b3414182a90b6e 0x407a835b1262 0x25fc23786e10d82)) (q (w 0x18742f483e304fe 0xc4c07786f101e2 0x186c44c840107fe 0x1b6420580f70b7a) (w 0x1bb448c86dd147e 0x127a000c0f311c2 0x5b427c84fb0c0a 0x119423786e10d82)))) (q (q (q (w 0x1bc430e85e912fe 0x10041ff831301de 0x3dc2de861b1132 0x1b7451f86d90816) (w 0x3cc47086ed1232 0x3bc1a08a2681df 0xf8c13f80010da2 0x102c2de861d0bd2)) (q (w 0x246436e8a3f0db2 0x3dc07888e10dda 0x3be118866a8003 0x3c407a808f03e2) (w 0x1ae20b6c0010d72 0xd4a141c00101de 0x223c0b688191166 0x7aa0b6c6cd0506))) (q (q (w 0x28cc37440ef81de 0x295a141c5410daa 0x13e45354313894a 0x3d407880ee8683) (w 0x3be44780010d72 0x3bc10884e90d79 0x13e437a80010d72 0x3be0b683410dda)) (q (w 0x1af20b6c42709e5 0x13745144341840e 0x1bb407785f50b7b 0x298c18746059472) (w 0x137437a84df0dba 0x3bc2fa86050dd2 0x13da302ca390dda 0x1bb430284070506))))) (q (q (q (q (w 0x3be077863f1472 0x3bc141c36b0da9 0x181611281f081df 0x13da360c2251129) (w 0x1b8607786f10a7a 0x181244ac08f1201 0x118c1aa851b011e 0x17a41f183e104fe)) (q (w 0x16f42fe85f50ab2 0x110c22486d90dd2 0x3d410786b50a7a 0x435c80f701e2) (w 0x9fc1aa45bd880e 0x17a40f783e3011e 0x25242fe85f50ab2 0x10dc36486d90dba))) (q (q (w 0x3d4079844d0886 0x435c80f701e2 0x138c35e85bd080e 0x1bc414186cd0dc2) (w 0x3cc537460581de 0x138c35e85bd01ea 0x1b3407786f10dc2 0x205450848b38506)) (q (w 0xd5404781ef0b1e 0x22cc2f883e304fe 0x3dc07880f501e6 0x1af414186cd0b7a) (w 0x101c07786f109c6 0x3de00086b90dc2 0x17f42bd881f0c95 0x1ba436e86c9143e)))) (q (q (q (w 0x1b6421d842b0882 0x16f430286b501ee 0x1b8420384e30d7a 0xa0c36680ef0de2) (w 0x3bc1b986ec81df 0x112427b40ef8daa 0x3bc53440f78a82 0x29c05e83408507)) (q (w 0x16f603182ce8683 0xd02302c0ef14e5 0x3bc36880f501e6 0x181630286dc8683) (w 0x131c2678319095d 0x1b3653288c88c97 0x3be37a80ef14d9 0x2422244c3030911))) (q (q (w 0x259c42945a58b4a 0x28f435e80f101e6 0x435c82830dda 0x84440a858a81e7) (w 0xa0c3768a3d0d7a 0x269a2c5c0010d72 0x29c06c83b504a6 0x19c063866b0d22)) (q (w 0x163c0f5837d0d92 0x1b54079808f0b16 0x3d451e86bd0422 0x1bb400086b901e2) (w 0x163a077c0ef0506 0x106430240f38ab6 0x3bc35a82830dda 0x23541a080c68ab7))))))))) (q (q (q (q (q (q (q (q (w 0x23c2bd85c9009e 0x13cc313855903de 0x1bb407786b5042a 0x435c80f50506) (w 0x21a2000c55b01e2 0x14d452240ef85fe 0x3d6050876a81e3 0x2502141c40b128d)) (q (w 0x102c4cd43418816 0x162e1cf86288ab7 0x25ea2e4c41512bd 0x4c4d846058812) (w 0x19ae00287608c53 0x26da23bc45708ed 0xb4506469185de 0x1ae620789b28d6b))) (q (q (w 0xf2e1e582e3079d 0x19aa1e7c40f12c9 0xb44e7466b80be 0x10843e6402d859e) (w 0xf5c46546bd8832 0x1b4649589fa8d93 0x86403f803b0b31 0x5440f781eb034a)) (q (w 0x15ec2ac88c9040e 0x409481d511aa 0x5440c381ea8b33 0x7542bd85590b32) (w 0x6bc0a845998252 0x4a4207898d0362 0x1fc2a641af879e 0xf8c10380210076)))) (q (q (q (w 0x223c2f4881503de 0x2240ea85770aea 0x103c08283d703fa 0x7ba010c0010252) (w 0x7542ac85990036 0x136a03fc1fd0112 0x153414484fb068a 0xb0417a84b308ea)) (q (w 0xf8c1f0876f003a 0x54401b807f0be2 0x16cc2ff802102a6 0x7f404485850a96) (w 0x4a420784011372 0x4140ea81af07ae 0x8600083cf08b2 0x6be281834909b5))) (q (q (w 0x13f4144824309b5 0xbd42e0898b0b5a 0xd0c2d742438002 0x140c0d784db0a86) (w 0x12cc0c480210486 0xf8c1f082c105ea 0x7f4044807f0be2 0x5441e784591372)) (q (w 0x103c2008153006e 0x6be00083d70252 0x19d2085c10b03dd 0x90e05089311406) (w 0xa260f78a4907c5 0x694160c8c107fd 0xfb414d41a5834e 0x24c4045c08b005e))))) (q (q (q (q (w 0x1f3c4d041a78142 0xd161bc87a88687 0xd2605d80b70ba9 0x29600680050149) (w 0xf0e2c485d70785 0x11d64a489c1040d 0x77605581dd040d 0x8f446d82591445)) (q (w 0x13f64a6867489b7 0xe941ab45038142 0xd5e16d82e704f6 0x150e1da83af0f75) (w 0x150c35183ad0d65 0x152e1cd88f28a87 0x166607c80a106ad 0x32a2d6c39b0d15))) (q (q (w 0x1d4c04d45b3918e 0x119448983e68baf 0x136c4e487c51112 0x1eac3a088f30f96) (w 0x1f1c52680b5070e 0x285c35f87c90442 0x8fc135827f10aa 0x26c1c780fd044a)) (q (w 0x19d40fc83550f7a 0x1f0c05087531082 0x24121f3c6a50dae 0xd8417781c103fe) (w 0x12d425b84f30a1e 0x187431a83fd1282 0x17b42b588990c1a 0x283c2f885e70bd2)))) (q (q (q (w 0x1efc3de846507ae 0x12ac07e81130f8a 0x58c203848d094e 0x9a43e481690376) (w 0x89411f88db04c6 0x436b87c10f86 0x197433f83e503f2 0x11c02280a70d4a)) (q (w 0x2ec3d580b90e82 0x1854050805b018e 0x1f120ffc0a307ce 0xdd43ac87851152) (w 0x1f240b181130f7a 0x1f2c4f2823f04d2 0x11c352867f03fe 0x2e43a080bb0f56))) (q (q (w 0x1854050805b018e 0x69a0ffc0a307ce 0x9ac0b4816310aa 0x1f1c0fc84ab84d2) (w 0x16c063804703fe 0x28c05083e70c2a 0xf9e4898a0e83ff 0x10e43fa87df08ca)) (q (w 0x1a2c1cd81a70896 0x58425587d30ff6 0x3f411f822502ba 0x69e08981ff13ca) (w 0x8fc05185d10b31 0x12ac033809a8957 0x12ae134811302d2 0xb8c17cc2bb05f1)))))) (q (q (q (q (q (w 0x6e409d822111a2 0x1ddc0c0809b016e 0x9ac02384f70fd6 0x9a4255815b018e) (w 0x28407c8113034e 0x279411b823f047a 0x69e05081fb0146 0x6e409d88d105f1)) (q (w 0x88417482e30302 0x9ac1ab809b016e 0x3e4051823f046e 0x5740ac810f0226) (w 0x19d40ad80c7008e 0x4ee05081f90142 0xcd4232891b126d 0x5661b987b50cb6))) (q (q (w 0x6040ac848d0375 0xdcc3d687b30f72 0x19f41cd87b882b3 0x1e0a0adc15906e6) (w 0x22a40aec37306fa 0x7fc05d804502b6 0x8dc08780fd01f2 0x44c0d3823f04d2)) (q (w 0x5840638263080e 0x19d409d89e50956 0x1ec0ac40458142 0x2dc11088a905c6) (w 0x21041ab838f0136 0x5840638263008a 0x8dc13484ab080e 0x43c09d89e5047e)))) (q (q (q (w 0x19d407c80fd0226 0x28405181ff034e 0xcd4198878e808b 0x2c00a861880f7) (w 0x12e204dc6610022 0x18aa051c1a3035a 0x12c1b4410f8bd2 0x10c1b4413b808e)) (q (w 0x20f4279403f807e 0x8440adc80f02b3 0x68e486852a82c3 0xf8417a846910fd) (w 0x14920d3c00107c6 0x21fa0d6c4ff076e 0x7fe00083b7077a 0x242a03ac00100e9))) (q (q (w 0x449942f98002 0xede000855e86af 0x2572255c0010ced 0x400144db8002) (w 0x153e000854e8007 0x15322a3c0010a8d 0x42c2454d8002 0x161600089048abf)) (q (w 0x16022c3c0010b0d 0x42be45818002 0x5be000816e8afb 0x7122ccc00110fd) (w 0x42c641c58002 0x17fe00086028b1b 0x1952301c00111a5 0xe1c1e440018002))))) (q (q (q (q (w 0x1d0c20587448c33 0x19861c383cc8cab 0x1c1233bc54d0abd 0x29da36ac7ad020a) (w 0x10244a846d9889a 0x4c236ec3d7091e 0x14aa098c5810ae6 0x4430a46e1875a)) (q (w 0x1ba63e180150016 0x1662376c10503dd 0x592378c4fb08de 0x235a37ac169004e) (w 0xfc427475381f6 0xda23acc0bb0276 0x12d215cc4eb0572 0x20a424a85250616))) (q (q (w 0xc2e31186110c36 0xd620cec19d00e5 0x1c3a3b0c291013e 0x146a3b5c7e703a2) (w 0x10b450e476f88be 0x4a4464481f88be 0xb7c23084c4907b 0x1daa262c45f05ca)) (q (w 0x20723b5c4110832 0x117c50e481d89f2 0x21fe24788a090d3 0x1504450c43b09ed) (w 0x23061bc86e89167 0x1e8417482df05ca 0x1fac2628869118f 0xdf43f544c59166)))) (q (q (q (w 0xba417282df0dd2 0x22cc262843d0f1a 0x28b40ab44c584da 0x1d240b0872c9167) (w 0x5f40bb81d29197 0x16e20e9c7cf098a 0xdcc3e144c58132 0x1fac27387b311a7)) (q (w 0x210446548d789ba 0x1fbc1d283b509de 0x9b4134876f0d56 0x1e843f982e905be) (w 0x4a40aa48cb86f2 0x103c46548e18426 0x26b438788d703a6 0x1f0c16f82e505d2))) (q (q (w 0x92c0c780209203 0x223c0ea883d03d6 0xf842ba8899102a 0xf5c08285770bd2) (w 0x24743f74575881e 0x15de2a0853d0fce 0x26b448084e10fd5 0x240617482e505be)) (q (w 0x1fbc48e836d1245 0xba416f83a30a32 0x240412187a108be 0x1d24094857709ee) (w 0x235c3f9870f09c6 0x1dba2bbc1bd03a6 0x24160be87ef122e 0x1fac480c8d31201))))))) (q (q (q (q (q (q (w 0x20cc28145778aee 0x11941d6882e9217 0xb7c2a087e70dd2 0x1faa486c2e905ca) (w 0x542480c90109c6 0x4a410789138aea 0x1cb408289010e92 0x74c20781bd0aee)) (q (w 0x74e46b87f30e1e 0x14d42bbc2690a35 0xcd43e148d788be 0x13cc31186110976) (w 0x6f446b87ef08ca 0xb7c17482e50136 0x1dac0e981d10fce 0x1d2246bc4dd0fd6))) (q (q (w 0x1fac46b821109d2 0x11446348d789ba 0x1cb426e87eb03a6 0x111443448c791ae) (w 0xdd43d0878d11af 0x1f3c27387b306de 0x231c0e984dd0fd6 0x1fbc22f8576918f)) (q (w 0x8642c3457784da 0x32c15082d70316 0x22641c0828107c2 0x11cc0d485e91032) (w 0x21fc232860d0c16 0x174c25c83d7123a 0x101c22183330686 0xb7c42a84f70f1a)))) (q (q (q (w 0x1db422a82e905ca 0x1eca150c4f9091e 0x1dac37488cb06e6 0x231c3f982a10fd6) (w 0xb9404d81d10fce 0x6f40e982df05d2 0xfc204dc26d0aee 0x1faa0e9c3f31332)) (q (w 0x1f6c3e1837309be 0x1f0a150c7b30136 0x13ac150447386d6 0x1f0a04dc09b0fb6) (w 0x1faa150c78d06e2 0x13e449e457791a6 0x31a2e9c225122e 0x80a306c0b70132))) (q (q (w 0x186c46a882911ca 0x27c262476b8c4e 0x62c0c783e0898b 0x28450485b8831f) (w 0x21a43c6476d8c1a 0x21a620584170f9e 0x103c09481051225 0x75c0ec84da90ff)) (q (w 0xaa42a785ba89b7 0x1db6419876c8b77 0x1822463c4ef028d 0x166224fc49f0b0e) (w 0x13e428545878926 0x232e05082208c13 0x232c39688af0d0d 0x11cc31f87a11032))))) (q (q (q (q (w 0xba427087b314ce 0x1f6c247853d0fde 0x15043f387c309be 0x11ce27b85370fe6) (w 0xb3a465c05d0b71 0xdc43c648d380ce 0x248a489c8551203 0x163c44c83710b92)) (q (w 0x244c387810503d6 0x1f6c3e181d508e6 0x13743f9822509be 0x138c3a484e10f66) (w 0x14f43b7823f0e5a 0x11cc22082a08edf 0xa843b787ce8543 0x1a1a150c4e10f66))) (q (q (w 0x53c1ff46878736 0x1c3c2f485f7141e 0x299c226863f0c82 0x11cc203890d1202) (w 0x1f9c247846507ae 0x1dbe29b87f30a82 0x18d444c85eb13ad 0x24361eb862d0c66)) (q (w 0x1a1e48686870a11 0x1dbc489c4e10f65 0x1134387476f8fb6 0x132c223833c9233) (w 0xb9416f84610fce 0x11cc27a809b08be 0x1e341e78918888f 0x21d4320832f0bee)))) (q (q (q (w 0x111c232848f1212 0x1f6c2398407075a 0x1ecc271874909be 0x13743f984f909c2) (w 0x13d63e182a10fde 0x1ecc094852d0d55 0x138c27087f30e92 0xa843f7840709ba)) (q (w 0x10ec3f384430e1e 0x13d43e7842b0fb6 0x240448942a188e6 0x1f0c239844d0857) (w 0x83c271874889eb 0x13d438789050e5a 0x13743f942a18542 0x1a1e23286868d57))) (q (q (w 0x10ae3e784410855 0x1aac24784f90d0e 0x137c3ed8473080e 0x13d43e1870f088e) (w 0x1dbc21542a18542 0x14f43f787c308e6 0x1662150c4df0542 0x7aa215c46908ce)) (q (w 0x4145124447820a 0x1264292447387ae 0xa1c1f143b18762 0xa9c1414499820e) (w 0x207c3e744f58256 0x160409385468d0f 0x13ec1c085088d57 0x1dbe0c385988703)))))) (q (q (q (q (q (w 0x20323f7c4f91211 0x117c1fb47f382b2 0x15c62be8570903f 0x11ac28482ef0969) (w 0x188c308861d1032 0x15f6343878c85df 0x2424343c4d107fd 0xa842bb4901891e)) (q (w 0x6a40d883fe8aef 0x244e04f80c6920b 0x20cc3b686291195 0xdf41bc878d0f42) (w 0x1ecc3e182a10fd6 0xde43d0476d8aee 0xdf43c648cb808a 0x1fac465876c9233))) (q (q (w 0x1f6a3b6c7c30542 0x1faa465c12909d6 0x248e3e182a106f2 0x4141eb807f02a5) (w 0x24ce52187cf00ff 0x4143e7828f103d 0x23c04f88570232 0x1cb415087eb02ee)) (q (w 0x156444c89330e1e 0x189c30d88cb0af6 0x1f6c27784f30e92 0x11541be878d09d6) (w 0x1db439682150f86 0x248c3d082a10fd6 0x11562bb87b30e1e 0x1f43ac84e70799)))) (q (q (q (w 0xb940be8a3b098a 0x248c3d0891905d2 0x1fac2bb87b30f86 0x1e320bec4550542) (w 0x13141aa837d0522 0x2dc2dc89230f42 0xa843f5817d0176 0x5f62bb87b30f86)) (q (w 0x1f9a174c1211191 0x1e3419e84250992 0x1084214857c88ab 0x248c3d088690fb6) (w 0x5f420382a10fd6 0x1c05f80c68993 0x228c0b5811f098a 0x26c0bb806711ae))) (q (q (w 0x1fac43487db09da 0x1140be84070542 0x248c3d084c90e1e 0xb9416f846108aa) (w 0xa843f5809b08be 0x1f6c275817d080e 0x101c49187a110d2 0x26e15087eb02fa)) (q (w 0x16aa05fc4b50fc9 0x25020b7c23502de 0x1742e54177829e 0xa94092859882fb) (w 0xa863b18580846b 0xb7e480894313ed 0x7a172c0c50599 0x14044be401f8036))))) (q (q (q (q (w 0x117e12589f088ab 0x4140ea80ff0ad9 0x131604a867e88c3 0x7d20c3c18702a1) (w 0x14d43e544c9922e 0xefc1d686a48adb 0x3fc11681f28aef 0x16ae09484028afb)) (q (w 0x4622dcc3bf0d49 0x26c12c470f890a 0x60604d818084b3 0x2342260c09b0981) (w 0x26c461472d8136 0x1d6604d88da8e93 0x8ea3b1c09b114d 0x26c005423b8136))) (q (q (w 0x4604d80108017 0x270a00ac09b0029 0x26c4d5476d8136 0x1de604d87788f1b) (w 0x1d4a3d0c09b14e1 0x2c30b409b8136 0x1ece27486068ea7 0x180c2cc82490785)) (q (w 0x5400886128787 0x4844a047c38016 0x5400887528f9f 0x1f6e26287248ea7) (w 0x4c004800f0f65 0x2c00a85be8f67 0x1fae1eb83e08fcf 0x7aa40fc06702c5)))) (q (q (q (w 0xf8a434c50d09aa 0x2e444548a387ae 0xb34225833e9117 0x443f348a7859e) (w 0x60612b81808fcf 0x185a461c4930971 0x1de40b54087810e 0x232e0898a75088a)) (q (w 0x58a0c0c25b0301 0x1de4468c13900b6 0x236e123888a91af 0x12ba48bc497096d) (w 0xebc35749198672 0x138c1b787c69247 0x1ca249bc36b1267 0x5aa4a1c90909be))) (q (q (w 0x5a24a3c44b0392 0x132a0e4c1c90272 0xe54345494d8952 0x2486247892092bb) (w 0xdbc4afc36b0f8d 0x6d411d877092cb 0x172a11dc16702d6 0xb4a3b8c06100b6)) (q (w 0x12c0a54967853a 0x59c0fd81b5005a 0x137c033844d0db2 0xb6418a8966805b) (w 0x9b40b44967939e 0x259c15d804b12f7 0x13040168111139e 0x8ea260c4df09ee)))))))) (q (q (q (q (q (q (q (w 0x1e1211dc1131126 0x13024bec36d06d6 0xd344be844d00ce 0x8fc4ad44c186b6) (w 0xf8c47684b892ff 0x5a42f4860b037a 0x181402585f51132 0x273c4b3829f0576)) (q (w 0x3f408883d7091e 0x1ef43e587bf0f8a 0x215411d853b005a 0x1e14226806709be) (w 0xdac1b684c109ba 0x259449b835b069a 0x112429d84f6805b 0x23b60c284b68983))) (q (q (w 0x24de249812d07fd 0x69a3aec75d02d1 0xdac392496789a2 0xcd4332402d805a) (w 0x1a6e30f869a9317 0xaea4c6c3870745 0x266616782d3062a 0x16624cdc48d0809)) (q (w 0x244433f49a1892a 0x24463a086a504a6 0x10de22484370fb9 0x23ea4d5c44309ed) (w 0xa7c4cd49b19056 0x226441482de9337 0x26de27487fc9367 0x270e10c818b02dd)))) (q (q (q (w 0x6ba4e4c60b0969 0x163c14389d79132 0xf5c2ba81ef0512 0xa1e10781d5020a) (w 0x1f32230c10308c1 0x275a4f8c42f0876 0xf842f885e70af6 0x275e0ea83d7020a)) (q (w 0x13da078c0f104b1 0x4242b849fb8882 0x123c35641338266 0x280e2be84aa8ae3) (w 0x28260f986c10c55 0x1332506c48104b1 0x12544b344a38946 0x11542958529092e))) (q (q (w 0xfc438783f4892b 0x1c1c21087bc8e1f 0x284610a80ec92cf 0x28763e284270e0d) (w 0x287e449877902d1 0x28963e2841b0f79 0x224e36580671125 0x289e38584270fb9)) (q (w 0x26e033809b143d 0x15142fc8499035d 0xf5c2ce85a10bd2 0x240224cc1d5020a) (w 0x214a514c8991052 0xd5a519c12101fa 0x1ef251cc0e300de 0x171251ec7c5125a))))) (q (q (q (q (w 0x28fe00a800b0022 0x29063e884110f99 0x128a522c2111461 0x10c43c844a38672) (w 0x6d4263442f885e 0x126624c883c836b 0x6d23f5c40f0fd5 0x103c14341b58372)) (q (w 0x20464088a0e8373 0x27da4d0c4971341 0x1d022cfc83d0b3e 0x12442c34a53815e) (w 0x295e07f81ea8b0f 0x672029c05302a9 0x103c3644155860a 0xc160c485fe833b))) (q (q (w 0x23822ffc4111289 0x83c43f46c98832 0x11ce204847290ff 0x8204dc4390135) (w 0x83c2ba4021841e 0x10ae22b842a8aeb 0x6922c3c4590b0d 0x103c4eb41a5825a)) (q (w 0x2046204881091c3 0x24320d7c105035d 0x9d411a490d882a 0x9d61078460846b) (w 0x20f20d3c45b034d 0x83c0d74461841e 0x167e107859e835f 0x133241ec53b10c9)))) (q (q (q (w 0x1d424a2c3390952 0x11043eb49d789c6 0x21442304a638f2a 0x101c14387bc94d3) (w 0x13dc4fd87410f96 0x137c27184dd0f7e 0xa1e38387850e4a 0x29ae44c8545035d)) (q (w 0x17d410383630b55 0xa1a536c1290b3a 0xa1e1b5836d0a7a 0x25fa537c3630801) (w 0x20f441c853d0882 0xdac1b685050f0a 0x2152143c2871073 0xa1c3c2883d8a7a))) (q (q (w 0xb42143c36b06da 0xa1c4af497f80ba 0x29c60e68486850f 0xa1c1b588390fb5) (w 0x1934380428792be 0x1c24205870a8fb7 0x10643df46bd8d7a 0x106438848398e0e)) (q (w 0x107c3844a738822 0x1f8a326c64d0fb6 0xa1a3edc7170832 0xad413e428786de) (w 0x1f5c20587e294eb 0x1c9c205872894ef 0x218e43187be94f3 0x29ee36d840b0dbd)))))) (q (q (q (q (q (w 0x29f620f840b0f11 0x29f43c384170f99 0x22264448a4094fb 0x290639784110e51) (w 0x29fe3c784110f11 0x41444785e91411 0x43e447810e9413 0x1f9a09ac0350269)) (q (w 0x43a540c39f0742 0x10b445d4a838842 0x1bd40cc811e950b 0xe84361416582ca) (w 0x45447746f5873e 0x89c116855e822b 0x4400a827a91df 0xbae14c829505d6))) (q (q (w 0x2a1e16c82dd0791 0x2a261cf83a10ea5 0x2a2e12881231191 0x2a3604c809f0c29) (w 0x25d2547c1c30cb9 0x1d9435240b18162 0x1f1c108874092eb 0x41448184469523)) (q (w 0x282444a863c9207 0x18f444a81f29413 0x1ef44b38105112b 0x24c2a64a938e0e) (w 0x25d43a04a958122 0x23be54a88ee92eb 0x1bb254ac1d5088d 0x269c2ce80d9111e)))) (q (q (q (w 0x7540ef8955104e 0x10e40b54a97815e 0xd4a54cc71300ce 0x98c4f74a9b8132) (w 0x9a44a649ef8ec6 0x25ba54ec7630a2e 0x90c27b4a9f80ba 0x42e049810a8487)) (q (w 0x1632550c39f0ea9 0xd42551c1f303b2 0x2642ec4aa5873e 0x1bb404981ae954f) (w 0x168444785450bf2 0x2aa610781d50b3a 0x9ba555c3170995 0x2912506c989141a))) (q (q (w 0xf22556c225011e 0x14c41cf851704e2 0x47c062894684e3 0xd4450a8353133e) (w 0x129c13882d50a32 0x283413182410ec6 0x20841a9427183a2 0x5d413042d5871a)) (q (w 0x83c07643c982e2 0x29265248a0e928f 0x1bb2557caa908c1 0x17c42bd8559003e) (w 0x103c08288e10fd6 0x151a470c12903aa 0x92c2c081c500aa 0x7740588a8b0312))))) (q (q (q (q (w 0x2aa447088c902a6 0x4a42ba887f081e 0x4140fe808903aa 0x2ac6112851a83bb) (w 0x75447089d5088d 0x25242f9842293ab 0x17ce27487408847 0x18c2504ca090c39)) (q (w 0x89428e4ab384fe 0x2c44774a099412 0x2a2e0ea8a8b10ae 0x1d9255ac3750f09) (w 0x21460ea81eb10a2 0x2a7455bc3391569 0x2a5c4284a9d8dae 0x4143e3874104a6))) (q (q (w 0x13b43df4851877e 0x41423187eb152f 0x214430e85e90a36 0x1ef43e38a110d4a) (w 0x132a428c7250e0e 0xe8437484a9156e 0x1d8c3b688ff073e 0x28f423c86d70472)) (q (w 0x12a61ec84b10f8e 0x8e43b1876d1299 0x28f60948948929b 0x9c636b835b04e1) (w 0x1ba44a2c44b1289 0x146416a878508fe 0x5ec13883cb06ea 0x1472138c1d106b6)))) (q (q (q (w 0x1b5c13882d58ec6 0x1e12138c0450f8e 0x1ba40e88375128a 0x133223fc3a1073e) (w 0xce425182d1114a 0xdd43c2844b00ce 0x1b5c23f8763141a 0x7441d0839f0dd2)) (q (w 0x19c19c82d088ff 0x107c4318785055a 0x1ba2251c7bd080e 0x1f1a452c39f0742) (w 0x25163aa885f156a 0x9ba264c0a10991 0x1e12506c98914e2 0x1ba41ba8aa5051e))) (q (q (w 0x120e45285190906 0xa3c5218a9f1519 0x120c52883750f0a 0x3c63e586d701e2) (w 0x6ea241ca8d06a5 0x9a425685310642 0x26ec53f41bb8ec6 0x17f42ac89d4895b)) (q (w 0x15ec094807e9377 0x29a653489d480ff 0x2042c6c3750b19 0x2624112844703e6) (w 0x6741f082f508c6 0xa1c1eb810509ea 0x18742f486270ab2 0x206279861b1132))))))) (q (q (q (q (q (q (w 0x2ad252aca550e49 0x116c03f4a7186e6 0x2844040407f820a 0x139452a80818f7e) (w 0x29564b387bd0e0e 0x284453fca5d0e49 0x1fac0a78340953f 0x19fc54e8850829f)) (q (w 0x29743928a09114a 0x259c38384f109e6 0xdcc52a87cb0f7a 0x12a2428c373153e) (w 0x12a61b9885109e2 0x53a09ac13502a1 0x18742f485ff091e 0x188c308861b1132))) (q (q (w 0x214623183f0829f 0x1aea504c1291451 0x48451449c5938a 0x1394040872494ab) (w 0x28743de8707047e 0x1f2c07884a906e6 0x242454b408186e6 0x75c234874103fe)) (q (w 0x240c17a84d503aa 0x1f043af863d088e 0x14620ffc5e90342 0x2a1254bc5ff08c6) (w 0x2a7653887610232 0x2a743df8a8f152d 0x1ef43118611152f 0x156430d882903fe)))) (q (q (q (w 0x2844279861d0c4e 0x1b5c3b1823f0e4a 0x1f1411280810482 0xdcc38384a9143a) (w 0x24c095854e953b 0x3fc2be81510122 0x12e417882d708ee 0x15ec24785ff035a)) (q (w 0x186c41486270ab2 0x4ae27986230c22 0xb5e0e9842d14e1 0xbc63df8a8f0255) (w 0x229428b830705ae 0x20a40ff87bd153a 0x189c30e861b0ab2 0x19fc3928a1109e6))) (q (q (w 0x1414120823f0ec6 0x1c1c36b87c10ebe 0x12a41b987c5143a 0x1efa040c081044a) (w 0x1ef408287eb09ca 0x18742f480f108c6 0x12a450e870709e6 0xdcc04087cb0a36)) (q (w 0x1c9428284c883ff 0x12a424381710332 0x20428e851b0606 0xdcc0ff80f106e6) (w 0x3c410985f281e3 0x3c61b987070f96 0x7cc23381d90b19 0xa1c48184470c7a))))) (q (q (q (q (w 0xd430e85e90ab2 0x189c2bd81571172 0x23ba0ecc10509e6 0x764492862b122e) (w 0x1d7c45c8157006a 0x189c2ac857b0f82 0x188c308861d0bd2 0xd6547810509e6)) (q (w 0xd40abc9e50e49 0x1f1450e87070f7a 0xdcc07880810952 0x14842428a96806b) (w 0x12a41b987c50e0e 0x1c3a0ecc0f10102 0xa3c21682ad0b7a 0x229418382f114e2))) (q (q (w 0x13cc311861103b2 0x1f043af850503be 0xdcc3e28a1d0e0e 0x55c1ec80f10952) (w 0x19fc1b98081006a 0xd61b98a9f06e6 0x2a8c31e40818a7e 0x20ea078c105088e)) (q (w 0x1fc20ecc491054a 0x1d8438741ff88ba 0x1c42152c28f1496 0x130c36542ad8a7e) (w 0x4dc26142d781f6 0xbc604f8aa6826f 0xc0e1ac86c7018d 0xb4a22ec53f148d)))) (q (q (q (w 0x11de1478067088a 0x2fe22b8459017d 0x8ea242c0910ed1 0x29d4167423b888a) (w 0x4540338273051e 0x4208aca8501f2 0xb3c18a82bb10be 0xa3c0338477154a)) (q (w 0x1a0c20886888923 0x23fc1d0833c8953 0x14fc22e84c70632 0x1e52264c47903a2) (w 0x1c7a2a7c7e3082e 0x1c7a2c6c729082e 0x1c643948727147a 0x1dac27945bd8df2))) (q (q (w 0x24c4471821a8bff 0x1c1a10dc0a10cea 0x86c392463d86e6 0x864078421b9422) (w 0x297411a8725134a 0x25040d6846908ce 0x15b4247814f0c0a 0x1f143e082bd050e)) (q (w 0x20a431385590c3a 0x13cc30d889909ea 0xdcc53880350436 0x1ef431e808114e6) (w 0x1344484414f86e6 0x4ac25c83bd0612 0x184430d88291132 0x2a3c24784f30c46)))))) (q (q (q (q (q (w 0x1f043af85050257 0x1c942b6867f07b2 0x1c92363c3731496 0x14142b689e50256) (w 0x19fc1b987c10ebe 0x53c1ec86c70a2a 0x18f45398a710436 0xdcc04087c5006a)) (q (w 0xb4c02182ca8103 0xdcc04087be8257 0x14fc23f82708103 0x25120a7c37309e2) (w 0x86e1b9814f09e2 0x9c636b830312e9 0xefc3a088db13ed 0x9c454686a50eca))) (q (q (w 0x2354414821b0ada 0x11439286270c36 0x86e1b9814f0f8a 0x98c133894b02c5) (w 0x4f4445818104ca 0x8443a08303151a 0x1b5c3b0821b09e6 0x19c1b980450e4a)) (q (w 0x4840dd8a0c8437 0x7541028207048e 0x6ee36b84e90e82 0x6a40988109034d) (w 0x6b44fb8455054e 0xefc3b286051282 0x189c46a83d7091e 0x20a444c861d0bd2)))) (q (q (q (w 0x294c0dd41a98c36 0x23540d487cb09d2 0x1f040a684f30c4e 0x6ee18387c50f7a) (w 0x2e405a88310c29 0xb32138c067018e 0x4f4157804d0636 0x9c41a78a8d0182)) (q (w 0x1a940dd82110e82 0xe8403380450e4a 0x222a0ddc373114a 0x1d041388a8d04ce) (w 0x1a940d484f30422 0x229418381bb0ada 0x53c3e28a710436 0x218c3de80450e4a))) (q (q (w 0x2040a683730f82 0xd844fb414f87ca 0x6a644c88290c0a 0x1a920ddc4450921) (w 0x6ec538421b84a6 0x2060a7808106b6 0x20604083730f7d 0x120c0a280b904f1)) (q (w 0x15645498a8b0e82 0x13cc313861d11aa 0x1d7c0408a11020a 0x19fc38387bd0f82) (w 0xdcc53f8373006a 0x1d942768740828b 0x189c46a83730102 0xdcc50886a509e6))))) (q (q (q (q (w 0xdcc0a2851502ae 0xdcc01a856d006a 0x20427287ca828b 0x95c111414f86e6) (w 0x4fc50f823902af 0x2a4453287648377 0x2a3450b81bb0e82 0x10e403386a50cd6)) (q (w 0x114392814f14e2 0x5141b9808109e2 0x12fc25e8518828b 0xad40a082d1080a) (w 0x128c03388a50906 0x1e145128967080e 0xdcc0a287bd083e 0x144401a41418102))) (q (q (w 0x45414783f1054a 0x29c40a08081085a 0x2064dd8a3c806b 0x5063e383710f21) (w 0x23bc22341458a7a 0x13dc0a0414f8dda 0x1f5a0ddc035028a 0x1ef2133c7e311c2)) (q (w 0x281c1b887bf0102 0x6ec22984510a76 0x1e540ee86788103 0x1e243c3878b0e02) (w 0x114426e84b10102 0x1a5a040c1bb08a6 0x1cd409485f909b2 0x1ca437c87730b7a)))) (q (w 0x114c27184dd0102 0xdc439d40818376 0x9c627181dd8e82 0x251c39283710e3d) (w 0x6ec22982710102 0x6ee01a81408103 0xd40a280810486 0x51644e84948103))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,419245489656327940694835022079388746301444),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496796),(15,89464347826474012186419205),(16,886396201694690895436865437737),(18,103366240837765),(22,761165517469425716),(26,139102516093015),(29,13208337187768711176199),(31,122060220211335),(34,14295670953),(41,732891938021731965830582026247),(58,389300641935207681905832873525591345864708),(61,1080973868241920017),(63,71951727255941422761915239876901904425),(64,76473044619837028145889367),(67,6641507992001781465140),(68,1491011),(69,8597142115033665544340),(77,1040442027324833961),(81,13577312602188096593959),(82,116560313360519),(88,93694961005834405560000519),(95,1657456611449176144),(101,14020088513050473963580),(118,11274756136),(119,125359158239381),(120,4650124619051694197767958150943807287530430470),(121,11400340069371561164822),(122,99515802632276),(123,16712081577),(133,93091014604860055328366597),(134,10773348923201055662084),(135,1032474637598514405937420509204),(138,8560329707623531749545),(140,810742502202318980),(141,1026915284316102788),(142,1026919682362613892),(143,1026919682631049348),(149,1044949476249731207),(152,262460819745340580137078677510),(153,17614340000011127101951973209923690502),(154,402943173672859391873706630938115130556425),(155,1085478023397236905),(157,122060220457095),(160,136352864600151),(162,4259926916113631044250770283098939186424872991),(163,1035927981531660455),(164,1035923583082487942),(165,1035927981531652230),(167,419245490366227132103114929496340761387014),(170,1941645),(171,103366643867802),(172,210564597743672),(173,314474553374930038865850195999),(174,117661166936161),(176,314474553374930038865783070751),(178,71637415128336662732808358),(182,1693419987928547369),(183,37480611392548597035008028),(187,886398317425758372751909134373),(190,9298064316948259307644),(192,105015642783906),(195,732891937579010106412285345828),(198,126035128795205474451865645),(199,13134550210374361653293),(200,130870204740245898366582796),(205,1135039063399170237),(206,13134545706772720951337),(209,314470926191642825358326612016),(210,886458763716739079472035536943),(211,484580867950477526198262923972349360717860),(212,124826276857168574034927678),(213,11437233557518980341775),(214,1720444884026613847),(215,7261835529744121302002566739337220),(217,128452426897000134244352014),(218,9445818463007429484711),(220,314467903544966805623409025044),(221,1139547059462406231),(226,33853833920188962826453008),(228,8892375574860163776647),(233,8707908163810620702888),(236,108203030288100962368938063),(238,109963377303606),(255,210023767433310),(269,69825431330871),(270,126035017979635242799349786),(272,138553096577172),(277,1711436584052023325),(282,17614360255194815450199064448174727207),(285,9335083936124767641736),(289,1153058408100176040),(290,138551150149807),(300,140200551743650),(307,5152301560659016346569042962063401),(313,125908377215123),(314,421971238626495623837783361260723659489286),(316,141299526451350),(317,887298196832829572),(318,896305396087570564),(320,107599010100150317097787465),(321,13208413748962578186278),(323,16979255381),(324,2109620692288900960889202582781972),(333,1026932878649892996),(334,1026937276964839556),(336,262474118076966323544475885574),(340,12027664488512367419398),(342,1157564203730337832),(348,8191322755910046236806),(349,1035945575865442438),(352,7261870194180952373618037546737702),(362,1153060607593136290),(363,132502493880392),(365,923326993851793540),(367,7748766888976957276835357435682910),(368,932334193106534532),(370,936859236700815509),(371,986377388634980484),(372,11437733460926311882805),(373,1031444175731146949),(375,113945870734198511432958029),(376,1080981018557595760),(380,2150128559605231334346751075393563),(382,9445818464106941358256),(385,66498779216027807061704836),(386,37480832969660160073408558),(388,13208337187768711651407),(389,113945944521174806136946767),(390,118208775307304),(391,16712081640),(393,77380661380308926490812592),(411,2271892346101135253292025345753104),(416,13208413752811003355174),(417,1026940575633997924),(418,1144030862041358433),(420,1144032512986611838),(421,2150158273189152981948456065581074),(427,3166850113202627131669033295454382120826470417),(448,1711436585126060123),(450,129661795582611912733114394),(453,1085495064887869575),(468,119688342092277903713206338),(472,14093884496543895789647),(475,314470321470415540720478142508),(476,302085178237183191116553625620),(481,144295676237479092629783422816950273032236),(484,139650796011693),(485,17047478486),(487,13208364209366676987945),(498,67),(499,309519165960709828213360525348),(509,16712081609),(529,2089338279360887753965761592606728),(533,279807395833728110513388732462),(535,1085495618804056136),(539,1121524411662205030),(547,93091014622876103306788905),(554,1720444882952609823),(557,1603340298196131876),(558,9335137998565172445353),(559,1720444882952609847),(560,11437445230550093045801),(569,107599010140683813456879657),(570,2089338279360887753966861708214294),(571,1031441426616492201),(573,77380144830940816776732848),(578,36573843236356081890598931),(579,1080994217999302828),(580,1135039063399309484),(581,1135037413527748780),(584,626467786062473783474191409321),(588,2109625644956379683443027552411689),(590,2271904730338006202848682145497134),(591,311994743918519647700338982956),(596,1080990362527146012),(597,419245489656327940694835022079390155702278),(598,1080990367828877417),(599,1144045712428351662),(608,139104932995241),(609,132504641413286),(610,52782262820885),(612,76473450466229845231206569),(617,1720444882952806462),(621,2150190453584401461496005454520324),(634,108203325431501441642864647),(638,8412674663849263267972),(641,1026937825176912004),(662,2576175538829575279709225532833823),(665,16712081639),(673,139652338819167),(674,3481897),(675,1787965337157812228),(676,140750106255527),(677,314474552489409743442361442333),(678,1823994134176776196),(679,9371981927318366920809),(680,732891939054749636707565772838),(681,126035128795207673676472340),(682,202868016349240),(683,3514653),(684,3547445),(685,13208413748962577801223),(687,1819512527466643500),(688,227799103071384261606796066828),(689,1143996227424780340),(690,3547421),(691,3383583),(692,3514655),(693,3547423),(695,3252517),(696,1080933737007210526),(697,3252519),(698,89767428043307229095829545),(699,8523604055),(700,11437233557519181594646),(701,3547433),(702,93089354384378223936118804),(703,124826092160020613624643610),(704,1783483730447679532),(705,14352044320389790793794),(706,389300641935232441916208542080267184160785),(707,279808000370424893023302664236),(708,14499618272979467206722),(709,9445872508950864896200),(710,8486403092796035375156),(712,9371909852130196578344),(713,3121461),(716,262470492037476332793191841836),(717,1711436584052031539),(719,314470925933343354736255344681),(722,13245334269153927553118),(723,1117018059497611305),(724,1878068121400131634),(725,108202919607636518030991401),(726,1116961435118477405),(727,14315051745353585434628),(728,3252551),(729,7708197100478707265419444872511524),(730,93693817303195487094300710),(732,69825431593047),(733,212949263467218831024366600196),(735,756685010740740136),(736,14610298737421724516418),(737,1026900988382969956),(738,900800198816596040),(739,954843394345042004),(740,108203546837467422882455593),(741,1134987379439861884),(742,3383639),(743,140200014823574),(744,1044931881915957383),(745,114854926547896832396795933),(746,1143994578694602878),(747,959376683940782227),(748,1080944183911415920),(752,3514721),(753,963850593599782998),(756,3416421),(757,3449189),(758,3481957),(761,17113546806),(763,3449191),(764,3481959),(767,314473343821876072142090985510),(768,1153060605445120093),(769,2576128490155799620174094440783916),(770,13208440776058035019846),(771,819735405523927094),(772,1711437685778645052),(774,118211795378312),(775,13909353997715502661680),(776,3481969),(777,1035908187637710950),(778,80273342496864),(779,810728206269186100),(780,122610379309262),(783,117659959222405),(784,14429905059),(788,959377233696587923),(789,7221300422609028972431230869250068),(791,11363748325148357730324),(792,107598382910851808959569961),(797,124828970144865824771997751),(805,633902075796053850299794063534),(806,1026930677478531177),(810,8486529194685113376822),(811,109958746873937),(816,139652943814862),(826,14295670948),(827,262463237744553761983627837444),(835,13208422760010325221414),(840,37783433336941040001228877),(845,117660966109317),(846,80273342496798),(853,17613609726801645310645872814238875652),(858,141300466098309),(860,314470019239010186554421731369),(862,1035953269896061033),(863,1026931228106997908),(864,1153060607592603709),(865,1117012568181407864),(868,89464975227449398050234376),(870,36573843245363831035568166),(872,1035937876733272169),(874,8412679160296561352741),(876,1121506819946389668),(878,38387564200851427920691238),(880,14093884489946423287870),(881,139102985756733),(883,1116993323036344440),(884,119860593524832),(886,93091014604860055328464916),(888,20771682440423528494610438377968091180),(890,9335169515514951745656),(895,37783101282014371540017193),(903,76473118411307575420452996),(910,38388007003766291043885087),(918,633901471333153050184327233708),(923,139652943691981),(924,963862687354986536),(932,9298240004618901356740),(937,981897982156111924),(938,9445872508401713119436),(940,103915996954786),(942,70126110063686956488917124),(944,120960574890117),(945,139100905914530),(947,981901280825409620),(948,4464580473187998277652),(949,113945944395045975534002214),(950,132503634845858),(951,2150158270771006118243477641109550),(952,1135000024628928636),(955,1116972980930379896),(956,102266461036706),(957,8855473082259450224692),(959,70125113953013925757911172),(966,65894390187793823386845316),(976,631425591254555267487008948396),(985,17114095670),(993,1035947774888738918),(999,13208620918393929523301),(1005,9371981909726180876393),(1011,981897982156013608),(1013,13134568225872583925796),(1015,14093884498193834369118),(1017,38388007003775639510040632),(1024,116561655308385),(1025,117659958976566),(1026,116556353429588),(1027,117661972242516),(1028,14362288213),(1029,14363033721),(1030,1720444885033271358),(1031,14093884498192558907423),(1032,34156213174254881670037540),(1033,7261870192367526602085860060217366),(1034,3383607),(1035,14093884498192760234015),(1036,3416445),(1037,3121505),(1038,14093884498193834369086),(1039,905320293467472036),(1040,12483518613),(1041,945879886450947030959788580886),(1042,11437260579666835972118),(1043,93694961032856553415680031),(1044,3383679),(1045,3137917),(1046,38388006895683748747452445),(1047,314474553079800153585719427120),(1048,117111478452357),(1049,117111478722693),(1050,309521886228302930912586989648),(1051,141303955292256),(1052,1035920281392980064),(1053,13208364209916567396422),(1054,139104932667561),(1055,140204712886460),(1056,14765695157),(1057,1153058402261139528),(1058,141295700902008),(1059,314474552489270129104798400543),(1060,140204712886453),(1061,314474552489441286233616998431),(1062,314473344153958015459305963568),(1063,64987179143083960426365063),(1064,127558718357613),(1065,36572293687334791633207316),(1066,140754200109225),(1067,11363739315200122454036),(1068,1932097572764876880),(1069,900812290961104936),(1070,1873550777609060432),(1071,139102516781257),(1072,999917328266346631),(1073,1035953266741813344),(1074,140754200436937),(1075,81919253839900),(1076,940927521757099717952000139300),(1077,139102986403949),(1078,139654687866966),(1079,16711139414),(1080,756686656652083240),(1081,900801844728102964),(1082,314473646385435442613838397520),(1083,3023207),(1084,819737051435286580),(1085,1116974629257904180),(1086,1080945831702069300),(1087,38387195256937462955900969),(1088,109959216545864),(1089,1153054008510218409),(1090,7933005284632488460420),(1091,140754468700341),(1092,1080990369707925609),(1094,77380587588831782213746901),(1095,3416373),(1096,1085495064887853192),(1097,127554691555400),(1098,567642167764620583013916529563527876517924),(1099,3449209),(1100,3383655),(1101,13171443699621292458022),(1103,64987179071021967939264551),(1104,140754200436965),(1105,13134550211474074664996),(1107,62267206887067865901768840),(1108,1085478022457639048),(1109,3121529),(1110,1391681012522254396),(1111,14020097521897922011165),(1112,115460311551686512535584823),(1113,36573843218337834285170696),(1114,1860056473481756734),(1115,1157562007659987028),(1117,1044961021927170212),(1118,309521885637763895933809229853),(1119,1724947384947671100),(1120,981897982155628629),(1121,111225344837137533896097839),(1122,11363464596172743024676),(1123,1035946123473518759),(1124,11437260579666835972134),(1125,8449514108801221148808),(1126,1711437685778645084),(1127,1711437685778513980),(1128,792729753027379335),(1129,1044945627757707433),(1130,3547447),(1131,6862977018274482765959),(1132,940942028867007175288410374204),(1134,1661881595122647120),(1135,122060220784775),(1136,32644797613768524266119209),(1138,1720444882952634419),(1139,954832946501247060),(1140,14295400541),(1141,14294949909),(1142,111225344864161882049978405),(1143,262463237855265752723526688774),(1144,1080933737073991735),(1145,38388006873161902185701407),(1146,9371765743541136334889),(1147,1143983580423577623),(1148,116556621946973),(1149,14020088513050473963612),(1150,314474552489270129104999727135),(1151,1153060609002873052),(1152,945894393560867997995703713830),(1154,13208337187768711503919),(1155,9445872513349582291125),(1156,14093884496544566927454),(1157,1026937826519195816),(1158,115154353777909426801123369),(1159,1715924790651093072),(1160,55010810828463085493854261),(1161,117108055801989),(1162,1607853794636169276),(1164,76775681952659249403863214),(1165,126035128867289459990429732),(1166,38388006967746293204910118),(1167,1585388571379613776),(1168,108203546882508916916019270),(1169,1116958684795887703),(1171,117111142907997),(1172,936859236700323909),(1173,1035937873579024425),(1174,1153060609002873020),(1175,8855473099851636269140),(1176,14295793845),(1177,100611757105237),(1178,1080989263015518249),(1179,108203030288100962167349295),(1180,1144046255203557417),(1181,1080963973643952151),(1182,14020088513048594579485),(1183,15369412741),(1184,13208364209916567396390),(1185,945861452287701431454964367412),(1187,92362802389045),(1188,13208332683068834390054),(1190,633901773564598933446817456290),(1191,1080980464439009321),(1192,314470019275912684102266372134),(1193,117107921592453),(1194,1116992775226073129),(1195,1116992766971650089),(1196,1080994217999442085),(1197,9445872508401712857269),(1198,1116958684795871317),(1199,136347495620693),(1200,1720444883154198590),(1201,111225344864159682825683021),(1202,16643711061),(1203,1026913082138239072),(1204,1080994217999442092),(1205,108202698242201285109932073),(1206,14093884489946423025695),(1207,7674777890300112208007),(1208,120960574726277),(1209,115463853326510728799461423),(1211,1144034165945630846),(1212,13577871053491706593360),(1213,1157552658925797512),(1214,13422485589),(1215,1044949476249747591),(1216,106692389477358200485765142),(1217,107599010140684363347304516),(1218,14020097521898996146236),(1219,1720444884831576111),(1220,140204713017532),(1221,1116958685869645905),(1222,122610379292876),(1223,36573991008492346958970936),(1224,16980025492),(1225,13134568226422474448964),(1226,139103590326441),(1227,1157525168114761782),(1228,70126184003803232857030790),(1229,1044962118283944007),(1230,108312969494662),(1231,1067478469435760772),(1232,2576145827664243249198766473297964),(1233,118203875909655),(1235,232751467802138580158089740310),(1236,1153060609002537133),(1237,140754200338601),(1238,981902380337037398),(1239,13023910283277224443984),(1240,14130768977492731273308),(1241,1022593786340566717746348089438),(1242,15827729787694709129230),(1243,136351723798648),(1244,13208332683068297371689),(1246,1026937826451816580),(1247,1144052852139499615),(1248,2941239),(1249,37480611401557445557133340),(1250,12617801780),(1251,12027664488512367419431),(1252,15200626083974951534672),(1253,1080983771162443888),(1254,279807093712985205293581991984),(1255,70126110207819738898301060),(1256,1044949476249747589),(1257,70126110207823587592184006),(1258,6247616059693187180075333596913705),(1259,139654687866934),(1260,1585381974309847132),(1261,1720444885033402462),(1262,93695551301644764265496583),(1263,136900472979496),(1264,3088737),(1265,1693419987257827384),(1266,14295728309),(1267,309521886228244376420044210193),(1268,314470925933356883129806602257),(1269,92367097602088),(1270,1134999471584419880),(1271,9334903782242792947847),(1272,1121528814003601508),(1273,7932856639454627004456),(1274,116559507824680),(1275,14093884491596093440062),(1276,111225344855152483302244369),(1277,140754200338633),(1278,954855488100245544),(1279,1153060609539350696),(1280,1116985073074888744),(1281,419245489656327940694835022077740082954246),(1282,125908847075529),(1284,1022576860013929463193736241193),(1285,69520245214845237038596230),(1287,13134590746619634556964),(1288,92367097372725),(1289,3088695),(1290,14765695109),(1292,93091900048575593386844180),(1293,14295793811),(1294,1080956277666685024),(1296,8560329692229227577479),(1297,9445881516150320775343),(1298,1080989263015518304),(1299,8855473075661977755750),(1300,124826276857169123925016614),(1301,93090424327065744601137181),(1302,163285597749304),(1303,228706539601976),(1304,11363464596172743024660),(1305,50478740939424735659728916),(1306,1067452079008948356),(1307,93091900341310668878880788),(1308,386578382959305066761281567924922548912145),(1309,110512261218452),(1310,108202661339699891323461673),(1311,981897982156275784),(1312,8855473082259047522356),(1313,125908377215124),(1314,11363739317949035880468),(1316,11400596803690936705060),(1318,118209647952019),(1319,1085481872896065705),(1320,1153061706366836926),(1322,124827752659750363341840478),(1323,93089501971846011145265193),(1324,9445818463007429746864),(1325,8892362086054467592393),(1326,16980287669),(1327,1693419987324559401),(1328,7933032307332180639879),(1329,9372067513853228646472),(1331,14093884498193632993367),(1332,5192923287328272407583152778158121),(1333,8621046651157975999391358970568708),(1334,8437754773363609411126034650513449),(1335,108202698242201286250643479),(1336,13422764119),(1337,1080956277666685031),(1339,9371981942711529709673),(1340,8486529193585601749044),(1341,1035953269560516713),(1342,1035953272043544681),(1344,9335047913926496157736),(1345,1032478566755002106071914717204),(1347,14967029965),(1348,9335047913926496256052),(1350,117107988676704),(1354,93091014622876103441031209),(1356,74961924117189355776180264),(1357,14765695123),(1360,77380587588826833807384780),(1362,139102919499972),(1364,93997782959210404992327709),(1365,77380144857966263838302384),(1366,11364045611656393711669),(1367,31133566376633007601950749),(1368,140754468831293),(1369,107601666449312979251273769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20604084df0375 0x6ee3f2832f017d 0x1ec2138c0631225 0x13ca152c74709de) (w 0x88c3b642a79156 0xecc1ea422384de 0xc6e09186aa856b 0x148210ec0cd0439)) (q (w 0x1c8a1b0c4810482 0x171a1d9c721050e 0x132a202c035050e 0x10843d64451863a) (w 0x1d9a229c7050f6e 0x1b3223fc9ad050e 0xc8403e44838252 0x17dc0bb83e0892b))) (q (q (w 0x20bc31f86410bd2 0x11941eb87ef091e 0x128e1178a5682ef 0x12f639f82870e79) (w 0x1e0225fc32b12c5 0x13843cb44d986e2 0x2064457867a8a2b 0x1e62290ca670c7e)) (q (w 0x281229dc287006a 0x1b4a2b6c50d071e 0xd41d945bd89d6 0x28d41f8463d8e46) (w 0x16021f8c43b07ea 0x542154c2a90b62 0x15ec08087eb0312 0x19ae30e85e90c4e)))) (q (q (q (w 0x80c01b80850b75 0x69448286c90412 0x15ec46a81290426 0x1bac2478612806f) (w 0x4c0b982d70136 0xaf40bf800f0012 0x13e40ac8526810b 0xd641c7850e82ff)) (q (w 0x1aae07c86748b77 0xf7613f83dd0b75 0x101c20b88bb0d95 0xc442cc45bb81f2) (w 0x4bc2ad82068623 0x16042b78547021a 0x29ea086c6e50d8a 0x22ea2adc3f90b76))) (q (q (w 0x5a2b7c0f9087a 0x24408645bb9432 0x2914462818d0456 0x75408582310736) (w 0x8c400b410d9032 0x4c04785ba831b 0x224a2ddc00f0012 0x5a362c2bd089a)) (q (w 0x1bac49b86d7021a 0xf5c03f86b705ae 0x4c3658a430b86 0x156c108800f0012) (w 0x16ec2f4855911aa 0x1adc042896c821b 0x94c1da876b0252 0x13cc349861b1052))))) (q (q (q (q (w 0x1b2c2ad84e70dee 0x1b5c1bc837d0b8e 0x2400984050bc6 0x432042c211001e) (w 0x187430d85591132 0x171c2ad84f30c4e 0x24009837906fa 0x1bcc10881d5001e)) (q (w 0x1b5a042c6d7010a 0x178a086c6d306e6 0x4c1b885bb89c2 0x1a4a363c00f0012) (w 0x4a44a381d5108e 0x3c00486c50b7e 0x1b5c36386cb0026 0x223c4ea46e58dee))) (q (q (w 0x27ec36985c314da 0x1b94379853d09c2 0xfec375848f082a 0x1b2c36285bf128e) (w 0x4c37b86d70d8e 0x13740ea800f0012 0x5da042c0850dde 0x138c30346c5881e)) (q (w 0x4c00780090d8f 0x1adc0de881e8dcb 0x3e42328177105e 0x63407840fb81f6) (w 0x6741f084f505ea 0x186c2ac85e91132 0x41427986270c3a 0x101437985bf1422)))) (q (q (q (w 0x4c00485c70ab6 0x1a4a078c3d7001e 0xb5c37580fb077e 0xaf420286f301e2) (w 0x1b4c1b785c70ab6 0x1b943bb86070c42 0x1bdc00780130012 0x12241fb40f18f66)) (q (w 0x1b6c2b7828f140a 0x101407c817301e2 0x1884369836f0b8e 0x2437287770c0e) (w 0x1712078c00f0026 0x1b943bb80f106ea 0x21430386210da6 0x21600780090026))) (q (q (w 0x1aec33a83790d9d 0x3c636b80f9010a 0x3ee35d823f1389 0x1aec33a83770d9d) (w 0x5ce36b80f9010a 0x18b44148a670b75 0x1bac37b848f0ba6 0x5cc36583fb09ba)) (q (w 0x1bbc33689c50dae 0x1b3c07d86f301e2 0x4c04286bb0cea 0x5e407c800f0012) (w 0x101431085e2810b 0x4c042861281e3 0x209207cc00f0012 0x137c36f40fb8422)))))) (q (q (q (q (q (w 0x13ac36f4173810a 0x1ddc1b980850bc6 0x3c004801302e6 0xffc4e383fc82e7) (w 0x163c535859482ef 0x94c2cf417983aa 0x5ce0b986d6831b 0x1a7216bc4eb0c25)) (q (w 0x1226277860704a6 0x240227ac4151411 0x168446a85f90c8e 0x106c3a483428ab7) (w 0x171a2b7c4b1080e 0x1ba41bc85bb9262 0xb8416d84e10eee 0x174e0b982e704f6))) (q (q (w 0x13843bb841105ad 0x81405383688c43 0x13bc303852709aa 0xe9c13e862711aa) (w 0x13cc30d882913ee 0x184c0b98621091e 0x13843bb848909d6 0x188627786068913)) (q (w 0x12242e986170422 0x2302244c4e10eee 0x5cc17382db05c2 0x19b642c86248ba7) (w 0x175233ac33f0595 0x15b2244c48909ce 0x23c00b82310c5e 0x249a00bc5c71486)))) (q (q (q (w 0x414541891b011e 0x206400b85c308ca 0x189c30e85c70ab2 0x9ec213816d06de) (w 0xb6c1708489135a 0x1d2200bc17305ce 0xdac2e3456d8882 0xb843748489135a)) (q (w 0x18be0b982e705b6 0xb6c17385050749 0x18bc0b9827b06a2 0x1b2e10786c68d27) (w 0x1b2c37681d50d8d 0x184c2e486068d97 0x137426f84e30baa 0x1b2e365858f1132))) (q (q (w 0x1b2c1a184410e1d 0xd5404786930b96 0x5340ef827b0c5e 0x5cc17382db05c2) (w 0x172c10a80168687 0x26b41a18777080a 0xb9c16d82e10912 0xb841738a3f02e6)) (q (w 0xd4200bc17305b6 0xe921a1c17304f6 0x19d42268777080a 0x26b413e827b0962) (w 0xb841738a3f0912 0x5c2df817305b6 0x174c2e343438686 0x113446943438686))))) (q (q (q (q (w 0x5c2df83430d86 0xb9c51f827d04f6 0x5e0b982db05c2 0x113413e827b11a5) (w 0xb6c17082e7147e 0xb42dd434382e6 0xd0c3bb84050ade 0xb9c24489ad04f6)) (q (w 0x185c0b982db05c2 0x9ec4984343802e 0xdbc2e380170c2e 0xb6c1708489135a) (w 0x1b0a202c17305ce 0xb84173840509ba 0x184a2b7c17305b6 0x18b444c85c909be))) (q (q (w 0x15bc2ea84f911f6 0x15b42e183430b7e 0x28fc28284050d86 0x9ec16d82e105ce) (w 0x1b0c36384b102e6 0xb6c17082e7080a 0xe4c374434382e6 0xb9c13d83510b8e)) (q (w 0xe3c0b982db05c2 0x24c423f43438686 0x122413d83430b96 0x5cc16d82e105ce) (w 0x26b200bc0170c2e 0xb6c170848906e2 0x1ba400b817305ce 0x5cc16d82e105ce)))) (q (q (q (w 0xd0e04f8354802f 0x178a202c82913ed 0xa2223fc0b50172 0x111a244c75103aa) (w 0x15b644788190b36 0x15be447881910d1 0x166e4f2826b0485 0x16ee39a87a9008a)) (q (w 0x5c40c981990c95 0x22e04583548327 0x4722ddc5bb0ff9 0x15e22dfc02f07da) (w 0x65c28d45798252 0x27c08e811907d6 0x14f427b85bf06aa 0x21bc1b88a628b7f))) (q (q (w 0x1eea2e9c3d909ee 0x4a411a875109de 0x11ac2c383fd07fe 0x143c11584d109f6) (w 0x17d42ac86390a1a 0xe6c118856f03e6 0x27c08c868f0306 0x3f43be87f1011e)) (q (w 0x46638b841503be 0x1eec52183710f29 0x15043fc811909c2 0x1ffc26f87e30ba6) (w 0x23d208cc1df0b7e 0x1c5c08e811909c6 0xd5208cc1df0f96 0x4640c1c09f005e))))))) (q (q (q (q (q (q (w 0x8d617d833e8233 0x1a3a08cc1190ff9 0x15be04781f10462 0x22e22680c10115) (w 0x47c1b882730f29 0x11c2ea814b02e2 0x1384437861f12f6 0x138c26f808b09ee)) (q (w 0x21642cb408b8f96 0x21142a1856f0736 0x161e3fe84f709c2 0x21142b784651491) (w 0x5d40cb826104de 0x57c3eb811f02e2 0x199c19a85870886 0x22c063868f013e))) (q (q (w 0x3f4271875103aa 0x1f2c26f87e303be 0x3dc3fc87fd0232 0x21ba045c1190ffa) (w 0x22c033879506e2 0x22e3fe81190f96 0x16ea065c4d50195 0x13ca045c7a90116)) (q (w 0x17415982cf080e 0xac14782730baa 0xdf43e5402b9486 0x1ea401587950233) (w 0x13bc3a8402b8116 0x158c130c85702bf 0x290c047808b01fa 0x23c130456f8f52)))) (q (q (q (w 0x189c2ac856e84c3 0x8440af402b8056 0x1ea452185630adf 0x1322015c08b0056) (w 0x46404544c9887e 0x1e52015c02b0f2a 0xc7c1b4411986fa 0x140c08e431d863a)) (q (w 0x1ea40c187a90056 0xbc51d89bc8307 0x158c2c3c02f0692 0x16ee3d4802b0306) (w 0x1f8c27783d70911 0x23c13f87d701fa 0x1ea401581830b0e 0xac2758a770b76))) (q (q (w 0x15bc2dd41838116 0xa220c1c1830116 0x13ac53b448987ae 0x156413085628adf) (w 0x3f41aa84f30c4e 0x22c01581830ade 0x24c439a402b8f52 0x60c015815f0422)) (q (w 0x1f2a015c08b0f52 0xac3dd808b06e6 0x22e08284888057 0x156431a80cb03e1) (w 0x119450785f10bda 0x1e541fd87fc8197 0x210a0c1c37706f2 0x21b2130c4b10a82))))) (q (q (q (q (w 0xd0a130c26106e2 0x19c44843438522 0xcec4bb44898896 0xd4416683870672) (w 0xa3c04587d68adf 0x7541b4856f04fe 0x175404785630566 0x13bc3a8860d018e)) (q (w 0x1ea41a484eb0fc6 0x41451681528693 0x18a413987350fae 0xd24027805d0baa) (w 0x13ac3f187db0252 0x122438b82130686 0x1e543dd84ef0ea2 0x9843fe837d06e6))) (q (q (w 0x60e0c187a90056 0xf5c0ce81291135 0xa140bc4261881e 0x9860ea844704c2) (w 0xa1616c82e30749 0xd263c682ab0015 0x1d4a244c4eb1481 0x158e1c3831705f6)) (q (w 0xe3c1cd886706a5 0x26c4407456f869a 0x2dc30b458789f2 0x26041ea45bb8176) (w 0xea427f89088b7f 0xea62db85b10b12 0xeca0d3c101034d 0xece399834d09c2)))) (q (q (q (w 0x190c0d681a70c05 0x9441258307097e 0x2a242f3860b0bf2 0x28241eb85c90dba) (w 0x4a41d687270eaa 0x1104397877b10be 0x219438c8723080e 0x14f427184e109ee)) (q (w 0x137439a872b0e36 0x1ca439987250df2 0x1c7c1d9872109be 0x69c41e8732834f) (w 0x1a5a0d3c3710e3e 0x1384391424b876a 0xb020d3c1a70767 0x1c92160c8d50bee))) (q (q (w 0xccc15441a7834e 0x194410b832908d2 0x6f43bc84b9096e 0x1c92154c72b0d76) (w 0x20a44a143298496 0xdc41d943338bb6 0x1cd21d9c7310e4a 0x1d8439044ff89ba)) (q (w 0xed42c3838f0726 0x16ec05e86970e32 0xcd419983d48b13 0x13e433886510736) (w 0x138439183ad034e 0xcce38f83fb0e5e 0x1c922d8c4091325 0x13fc39883b30666)))))) (q (q (q (q (q (w 0xb0432043338e62 0x5da160c5270c8e 0x226441481778752 0xece1bc87248753) (w 0x24b223dc33b08f5 0x163227fc1cb0ec6 0x21c1b4458d89d6 0xb3c2b1806500be)) (q (w 0x27c17340658596 0xcec3a98273010f 0x1941598a5b0d76 0x11dc1478a43140a) (w 0x1ca452084190df2 0x196203858d09d6 0x29e22c6c7610b75 0x1c92032c06509d6))) (q (q (w 0x14fc2c545b786fa 0x17c61a185ba8ba7 0x1c941bc83690e42 0x18be18a863d0ac6) (w 0x16de31785b70e3d 0x2a24317c3790e41 0xe922dbc5b70e4a 0x12c453463585f6)) (q (w 0x199e1da884a8c97 0xb0c1aa8099010d 0x16dc31a86bb0566 0x21c2f88368810f) (w 0xde4391871f0e42 0x1c942b1837306fa 0xb42161c333010f 0x19c3bd85638872)))) (q (q (q (w 0x70c30886f9096a 0xcd41ea89cd0bbe 0x21c03286510962 0xcd41ea45b78496) (w 0x6f40b486f88be3 0x1b7442686b90242 0x1ca4191872f0ef6 0x179c45a87328ca3)) (q (w 0x66426383e30a7e 0x5ac25780fd023e 0x1c9c39483d70392 0x4a42ff41c98e6a) (w 0x7440e444af92aa 0x94c32884af0df2 0xb1403286170d2e 0x1c6404c827f058e))) (q (q (w 0xd4c1a887350e62 0xc5c27384e109de 0x13ac1b48729074e 0x28143b0858d0e4e) (w 0xaa40b141c98586 0x18441f1860501fa 0x4b409785e90bee 0x18fc32086430242)) (q (w 0x1cbc3bd89f70dba 0xb34168827f0896 0x1941ad80670392 0x4be393872907ae) (w 0xd9c097837d0e3d 0x12bc37c42a984a6 0x2772163c44b0e52 0x13ac31e403b8076))))) (q (q (q (q (w 0x163628281a70e62 0x29e22ffc53f11fd 0x14140d387310b1a 0x133c16188fe8b1b) (w 0x101c35d853f09fe 0x18f4244858d08f2 0x122628281a70e62 0x146227fc53f09fd)) (q (w 0x1c822c6c51f04d6 0x1cc41618a050766 0xe8a161c505034e 0xe8e17182d9069a) (w 0x1c84521828f05c9 0x18f416182ab0746 0xb0e28281a70e62 0x1c941618a050c5d))) (q (q (w 0xb0e28281a70e62 0x1cc2172c85f0c5d 0xe8e28281a70c5e 0xb0c1d18a891409) (w 0xa7c1fe42c38e4a 0x76e0ed857e8747 0x10ac3aa838f0b6d 0x117c4b68961092e)) (q (w 0x12c416187270e36 0x69c398863d0e4a 0x4ba1d9c2530a0a 0x84c37c80670ac6) (w 0xecc320889709e6 0x1c840e4869704a6 0xb0c244824b06f2 0xc1c35d83490e4a)))) (q (q (q (w 0x18f43a984e70e6a 0xd2628281a70e62 0xd241d9c4ef0e31 0x14140d387310c7a) (w 0xde455087208693 0x1c9416184b10692 0xb9428281a70e62 0x14140d387310e4a)) (q (w 0xaa435c86f885cb 0xda4277871904a6 0x13ac2dd87290ef6 0x12c416187270c7a) (w 0xb9429a8735076a 0x69c39883790e42 0xb32154c7250a0a 0x72415480630522))) (q (q (w 0x1cc41bc87210c7a 0xaa63928505034e 0x1d841a980990c2d 0xaac1598a8905cb) (w 0x18f41bc87210552 0x1c9428281a70e62 0xb6439b42a98d2e 0xde417287208693)) (q (w 0xb9628281a70e62 0xde41728a890e41 0x1cc431e82b30556 0xff63928505034e) (w 0x1cc439a84e70c79 0x1be2215c505034e 0x12ba2b1c4af025e 0x112c38c86f904a6)))))))) (q (q (q (q (q (q (q (w 0x1a5c4bf872909de 0x92c0e484eb05ca 0x18f41bc87211512 0xff4154872f0912) (w 0x14140d387310856 0xca439a424b8e4a 0x69c398863d09ce 0xb1c4e842e58a0a)) (q (w 0x94c1b485bb09d6 0xce41fe848903fa 0x1cbc12584e70e6a 0x69c398863d0552) (w 0xecc34b82e50a0a 0x14140d387310c7a 0x1cc4277863c858f 0x274a172c505034e))) (q (q (w 0x12bc37c844b025e 0xb641fe84890e52 0xe9c154872f0672 0xb0c172871904a6) (w 0xb1c34b83c70e6a 0x69c398863d0496 0x1cc431e84eb0a0a 0xd2a097c505034e)) (q (w 0x158a041c3830106 0x1cd4398869704a6 0x13841d3828f080e 0xda4166897f09ce) (w 0x13ac05d81c90e52 0x13bc159871900ba 0x162439741a78e3e 0x290c0638a4f0e4e)))) (q (q (q (w 0x27c1488725010e 0x1be430686170ec2 0x7f403284f1095e 0x13ac394812f0e66) (w 0x4be1da8724810f 0x12ba043c253010e 0x21c03386f9025e 0x19427884eb0e52)) (q (w 0x254a032c25303fa 0x139c39a4087813e 0xdf438f81a700ca 0x1c9427787190d2e) (w 0x194270873080cb 0x4be43b84b480cb 0x69e2f4881911b1 0x19c1588439139d))) (q (q (w 0x92e00b85d88393 0xa5e08b829707ed 0xaa638182870e09 0xac63d282870f6d) (w 0xb0e04c809f05c1 0x9ec1258431059d 0xcec16942c784fa 0x284c104428b8516)) (q (w 0x432104c25309e6 0x276a086c25909ce 0x289a0d8c80d0362 0x29c40a042e194e6) (w 0xb9605e847e8283 0x452194c20f11c1 0x10f423d4115888a 0xe0e29f892c8697))))) (q (q (q (q (w 0x6ba16ac53f05a9 0x14fc4a641af83aa 0xf1e00789ee8767 0x99a08ac1150921) (w 0x103c3354267841e 0x986107826087ef 0x2752045c40f0115 0x83c53443fd841e)) (q (w 0x1fe207807e8857 0x512218c419095d 0x105c3f0414588b6 0x102c353445b8f26) (w 0x1044356447b8d52 0x105c51f447f8d52 0x105c34144898f86 0x2c12544918cf2))) (q (q (w 0x1e7420c87028017 0x1c5c0ce87d6895f 0xa1c3cd45638fc6 0x6160c283e08aff) (w 0x5422c4c4f911f5 0x2ec30a41518b6a 0x2740fa45b5816e 0x7400d82888b6f)) (q (w 0x15d4462815302f2 0x4141eb81d50252 0xa1c01a879c8037 0xe841cf8488803b) (w 0x14fc263831911fe 0x29f4203847908ba 0x54e25686d103a2 0x5e638a80350e05)))) (q (q (q (w 0x6ba083c1070635 0x226440941af8bf2 0xc66313861b11aa 0xdf43d388330f25) (w 0xdac3e4445d86f2 0xe561ca868c8913 0x1e9a0bec06302f9 0x1f222ddc489008a)) (q (w 0x166c3fd45d986e6 0x16ec24487a70bb2 0x231447788568b37 0xde43d345bb8422) (w 0x2ec05b85ca8bb3 0x28ec314817c8b97 0xfa0bec0a1018e 0xa41108069070e))) (q (q (w 0x166c3dc88411262 0xa60be80a1018e 0x2842eb8771018d 0x1fea014c17d0052) (w 0x172c35a824308ba 0x1f242cd87b91262 0x1764014c0450052 0x12243dc84e10ff6)) (q (w 0xa63e480290f4e 0x263a034c2531045 0xf9a0bec40b07ae 0x7e40fd822501fa) (w 0x19439143e788ca 0x1961bc83730e42 0x16ba199c4f10665 0x4941ff445d8b06)))))) (q (q (q (q (q (w 0x17844ec43ff8926 0x1cc403287248927 0x25c0fc40658666 0xde44ff87b68667) (w 0x1e5a2c1c7ab0a7e 0x160e11f858313ca 0x1e5c26083790f6d 0x160e3d58583008a)) (q (w 0x1143cb83790f55 0x21bc19886668b37 0x138c1fd873f0f06 0x196c1cd859b0f6e) (w 0xa43d586a30cfa 0x290c0ae459b8b06 0x1eac40580a11016 0x23542bd81508b5f))) (q (q (w 0xecc28d41518246 0x172e04a8a368767 0x1922ebc75900c9 0x8fc03245838b06) (w 0x15fe01a857e8bb3 0x1e5230bc9211211 0x1a7a314c7f907f6 0x19e2317c6ad07f6)) (q (w 0x9bc12388c91552 0x251c0de801b044a 0x18f6380812910fe 0x90c3c0897d1101) (w 0x1e24278863d00ca 0x1e1c22484070a66 0x210c2a084f70876 0x1e3c2a084e30e76)))) (q (q (q (w 0x1a2455488c88893 0x8940de826f048e 0x1f74094801b10fe 0x10d43e88711128e) (w 0x13dc4fd8855080e 0x94c416443587f6 0x18bc299c689076a 0x10d429e87f70f8a)) (q (w 0x11241fd84dd0c52 0x10d622483fb0e96 0x8fc29e890712b5 0x1614119850c8c7b) (w 0x94c1da84f907ca 0x15ac1cd8667065a 0x205c31f88190c8e 0x24ec27087b48ca3))) (q (q (w 0x198c31786890ca2 0x19431e87f70f8a 0xfec3f2874b086a 0x138c26e86290892) (w 0x1ee424487a6886b 0x18a613f819c8893 0x131a0dbc1b70295 0x1da2267c4cf1232)) (q (w 0x6940d9462f8462 0x9440d5849b025a 0x4b44b981b2834b 0x6ae12881ab0936) (w 0x6ce01a82870f45 0x9463fb85330d59 0x1ed2299ca3b0e21 0x1fe4273865186e6))))) (q (q (q (q (w 0x94621a87f504a2 0xe3c2838ab306b1 0xbc4418824a86b3 0x14ca283c0bb016e) (w 0x13cc30e85e9033a 0xd543e8888904fe 0x141c27587dd1486 0x5f437187688a67)) (q (w 0xa3c1a787d11112 0x23c3ee821104fe 0xb3418b89ca82fb 0xacc1b4817d154a) (w 0x13ac29982f100ba 0xde43d1885f0a0e 0x9440d987b50422 0x5f63c784350fea))) (q (q (w 0x172c118839d1159 0x5f60be87c48367 0x1f12128c2af0595 0x1fd43da82f186e6) (w 0x2dc51d4507886a 0xde43d14533812e 0x1f143fa80450b97 0x19ae0be843500ca)) (q (w 0x172a338c37910f9 0x1f143fa86711486 0x21244ac81f48b97 0x1f7211fc23f1312) (w 0x2394101812909d6 0x139c3fc8253076a 0x189c30d88d51052 0x84c2e5893509e6)))) (q (q (q (w 0x141c356866b0e22 0x10d43fa817d0f8a 0x13bc328417d8f1e 0x19c46545078fea) (w 0x1d2c21a85068b97 0xb320bec7c502fa 0x1822020c04b0082 0xa9c4664507854e)) (q (w 0x194611885068c13 0x572132c2651415 0x13f2335c78509de 0x166c05082710b5e) (w 0x19427783731016 0x1dfa2d7c17d0cd6 0x5cc033816b0222 0x202a338c1d10896))) (q (q (w 0xdcc2f1893f1216 0x19c405a80b909de 0x194335817d0b5e 0x28413884fc8b5f) (w 0x290a27ec36f0f32 0x13f41b787990142 0x1141b7879889fb 0x13bc3d544fd89fa)) (q (w 0x242c3cc44fd89fa 0x1eac30a893f06de 0x2f405c80b50ce2 0x19ac0be85af09fa) (w 0x26a40c040b980ca 0x3c227ec17d0a7e 0x260098009001e 0x96c004876309f9))))))) (q (q (q (q (q (q (w 0x7600e87ae8027 0x992078c53b0f55 0xe24069800d016a 0x9bc3b6815705aa) (w 0x5f429f80131106 0x72c13740b589da 0x5f429f80b502af 0x1b543f540138026)) (q (w 0x17a41b987050f5a 0x7407884f30c3a 0x13b427786bd1422 0x202c55289ac816b) (w 0xce419d82c506e6 0x96e07884c70996 0x111a132c57f0f59 0x1eec382852509aa))) (q (q (w 0x96c246826506e6 0x189c30d85591052 0x13bc078854309e6 0x13b435e80b508c6) (w 0x72c112853f0cd6 0x28440be80130ec6 0x11e40e940b58172 0x77c33580b5087a)) (q (w 0x5f400982410172 0x19ac0098763026e 0xd62004c00902fa 0x17a448d810f011e) (w 0xebc34c4013820a 0x4144478894816b 0x4dc1c7856c826f 0x72e1b88704826f)))) (q (q (q (w 0x11942f488190b65 0x754082828884b7 0xb161b684348513 0x19fa1acc0bb0495) (w 0x2c40a744478462 0x22446a855902a2 0x2c608281d503fa 0x19a20a7c1f900c9)) (q (w 0xe543d341f98462 0x13f61b88792872b 0x96a29dc9470161 0x206423281a707ba) (w 0x54008800a834f 0x5623289f88017 0x2a03dc07b0cc5 0x12ea12dc39f0742))) (q (q (w 0x26121eec63105da 0x66a2b6c7ef1056 0x7dc146851307f6 0x113408983f507e6) (w 0xdac488411390aa 0x199a0cdc06509c6 0x1a8c32d828d866a 0x66c3d5873f0726)) (q (w 0x66e21a84e109c6 0x24bc3cb85210f31 0x14f42a084490336 0x2154270811300ca) (w 0xcac1d4411389be 0x102447d88350c5a 0x13e41eb848f08ca 0xf4409781768337))))) (q (q (q (q (w 0x1fbc1d8819b072e 0x119427c840907ae 0x20644578680825f 0x13843d641778c7e) (w 0x123c097419b86d6 0x13843d887af025f 0x18b441483e509be 0x13e421a84650a12)) (q (w 0x1122195c39306d6 0x44c0cd832b09c2 0x16c20cdc8550a7a 0xc8c2f482d304fe) (w 0x10243f788750c7e 0x2472195c46509f2 0x1b640b381bd0242 0x5a21cbc067089a))) (q (q (w 0x179c0de88990f9e 0xe5c07e8a0f1022 0x123c204846500ce 0x137c3df88370f7a) (w 0xeb41954397889a 0x1e6c3d380670a2a 0x14f41cb819b0f3a 0x137c089843510aa)) (q (w 0xa444cc4113889a 0xe5e14f89288337 0x10ec0e9819307e5 0x72c21a41d389be) (w 0x72e38384e10962 0x1921d4c2dd0ea9 0x10244c142438486 0x4bc415858887a3)))) (q (q (q (w 0xf4c40c8588825f 0x13e453388750c7e 0x137438b8591091e 0x102423284e10e0a) (w 0x1c1c26f870b0e12 0x19ba1e9c1cb0e22 0x290c40c8871115e 0x299c38087030c7e)) (q (w 0x1384382837106d6 0x1c2c26e8717091e 0x72c388870709be 0xe7c1d443d387a6) (w 0xea4147885a87eb 0x217c38043a9954a 0x96c1d487e706e2 0x1c1429e87070396))) (q (q (w 0xf4c38a84e10552 0x1c5450287548753 0x17c2284c3710e02 0x1a5432782531302) (w 0xd3c16480c7014e 0xdc438083ad01da 0xb64284838f09ee 0x72c38882a90752)) (q (w 0x138c37d84e10e0a 0xf4c38a853d0e0e 0x6b425f86028a27 0x18440f6818f0dc2) (w 0x177c2ac85e91052 0x17c42f285dd0bb6 0x3b437e808f0c9e 0xeb418381d50e1a)))))) (q (q (q (q (q (w 0x101c38483d706aa 0xe3c27b851313f6 0x123c1b887010a12 0x19438381cb0e22) (w 0x138c37d853d13fe 0x1c1415484df0e16 0xb641e9871509c2 0x1c020c7c9df0752)) (q (w 0xc3439c41cb86fa 0x1c0a154c18f0e26 0xde436886bd140a 0x1bea16cc0ed09e6) (w 0x63c500430d89de 0xaa438343a98e0a 0x1c4c39c87068553 0x27444f943d3831e))) (q (q (w 0xf4c15588df06d2 0x27f21e9c4070672 0x1c1c27586bd14b6 0xf4c1e5818f0e26) (w 0x1c4a1e5c2a90a46 0x1921e9c18f13d6 0x1bec28e8353155a 0x1c541568009110e)) (q (w 0x12c415e8523101a 0x1c0c154818f0e26 0x186c41486270ab2 0x1bec00489ec8a13) (w 0x1c4c1c7850904a6 0x12c415e8523031e 0x144e1548707076a 0xf7c01182ed08b9)))) (q (q (q (w 0xecc23183d507c2 0x258438a84d1055a 0x1c3437e880d0a52 0xc1c25882bd0d6e) (w 0x18742f483b50672 0x18942f0861b1052 0x1c1c07683cb09e6 0x8e0c787130552)) (q (w 0x8c156c2530619 0x296c38484f30a26 0x1c1c07683730e0a 0xf2c154818f0e26) (w 0x8e34a83d30e06 0xe3c28984eb05b1 0xbb60c787130e0e 0x13ac16c82ad0a11))) (q (q (w 0x1c4c1548707076a 0x214446642ad831e 0x101c35e8819051e 0x94c40b87f30c7e) (w 0x1c5427784eb0df6 0x3b417682ad1502 0xed4011818f0e26 0xea438182a90e0e)) (q (w 0x1c4c38383790e0e 0x290a011c695031e 0x161c416870910e2 0xea427786fb04a6) (w 0x19bc1cd8695076a 0xd3415480230e22 0x101438542ad8e0e 0x94c27984eb0c36))))) (q (q (q (q (w 0x13bc37d8695076a 0xaa4011871101da 0x63c38981790e0a 0x3b61568707069a) (w 0xb82154c2ab14c1 0x5e438280ed09d6 0x63c389834d055a 0x23b41f040238046)) (q (w 0x63c38940ed88d2 0xaae1f3806482f3 0xab63f7882b115d 0x1e7a16cc9710a05) (w 0xd82176c7ed006a 0xd6c405430d8a7e 0xea6277874086c3 0x1920fdc1fb00c9))) (q (q (w 0x8f40324237846e 0x2860508064847b 0x1920fac1f500c9 0x2740324097812e) (w 0x4460888064813b 0x47208bc11700c9 0x77c08f411d83be 0xf2e4208064823f)) (q (w 0x192012c02500c9 0x77c12243d39262 0xf7e4ad8064848b 0x1921f3c99100c9) (w 0x29340324405910e 0x140e52e806488bb 0x19207ac0f500c9 0x20cc03245098d7e)))) (q (q (q (w 0x11602280648a27 0x192052c1df0149 0x232c03241f783ee 0x14a60ef870e8a43) (w 0x1922bfc9e500c9 0x77c0b24587932a 0x1646485806482cb 0xfc211dc23b00c9)) (q (w 0x1aac03243f183be 0x10c60ef84308b5f 0x1d7214bc29700c9 0xa403245b383be) (w 0x16de2db80648053 0x1922cdc59b00c9 0x14cc03243338666 0x172e2e580648a67))) (q (q (w 0x19211fc23f00c9 0x77c0e946038c7a 0x19616c806483a7 0x77e3d284df0f39) (w 0x1eba16cc1d51455 0x94c07d463189ca 0x924127855e8c7b 0xc2a6855d0166)) (q (w 0x8644c3876e8007 0x141c18584b70702 0x188c308861d1032 0x186c41489db02fe) (w 0x2ce27c84f305de 0x28a210cc38901a9 0x14c2a642ef875a 0xbec36140538636))))))))) (q (q (q (q (q (q (q (q (w 0x243c457430b870e 0x7e43b4431b8736 0x154c30e41f982c2 0x5644fb438189e6) (w 0xf44033839682b3 0x22642f587031076 0x18b4319890d0646 0xfe44978589106a)) (q (w 0x1e8c23284f90812 0x80c26b896a872f 0x189c30d88d51132 0x6160c48184896f) (w 0x176429e858707bd 0xf7e40387a48313 0x10d41ef41898312 0x62615e81890962))) (q (q (w 0xd842aec6030f49 0xd84275879686c3 0x1b7410084f286c3 0x172c17b879b0b0a) (w 0x178438184b50be2 0x70c2b588970c22 0x190432186450382 0x10444fb884d0c8e)) (q (w 0xcd41b0879d125e 0x94c1da867b0cb2 0x1b3c2ae86a10f32 0x7063d187570f3e) (w 0x4bc100c4e70f51 0x1e7c3d1879911f2 0x1e6c1ad82bd0eae 0x171c15989ce825f)))) (q (q (q (w 0x744225816b0222 0x4be0338533025e 0x186c414880f0401 0xda435083a709e6) (w 0x1e6c20580bb0566 0x1cf409787030426 0x1e9425882bd0172 0x2dc284420187f6)) (q (w 0xf3c01b849e85ef 0x206444c822b1372 0x189c30e861b07ee 0x29c27982090632) (w 0x1e6406388f90cf6 0xbdc2e3801900c6 0x4a410080f50d42 0xf5c20587030426))) (q (q (w 0x1d5c3cf879b025e 0x12c415e80b90e7a 0xde1fd87a506b6 0x8f40aa829700e5) (w 0x18c14981f50062 0x8441034031822e 0xa1c244407383aa 0x806118893c82ab)) (q (w 0xa1e1da82530db9 0x1f1a14bc129096d 0x2b410342f786ee 0x136c1504127824e) (w 0x1544376885703ae 0x154028857b0ab2 0x108427988b30c4e 0x14e40ab4051820a))))) (q (q (q (q (w 0x1e0c1be87aa80ab 0x1edc135824282af 0x290c2bf804502ae 0x17e434341d78142) (w 0x1462150c5a10582 0x178425a8463123e 0x27dc32186450c22 0x1ebc209848f065e)) (q (w 0x150c42a878309be 0x1a8c12987ab09ba 0x21bc271873f0a7a 0xcd43da42c18f6e) (w 0xe6c41686670b36 0x13043da436184a6 0x150c1b087b90582 0x1cfc33e865b0d46))) (q (q (w 0x1edc271886f09ba 0x11e40e942c18f56 0x160c2308aa90f5a 0xb0438284df0f5e) (w 0x68a0e9c7b70a7a 0x105424783350386 0x1ed40e9867c86c3 0x1c1429187ab06c2)) (q (w 0x1edc26f87af0582 0x1eac1da82530cb6 0x74c271873e83a7 0x21bc3db41d38f6e) (w 0x1eda0e9c7b903a6 0xcc421a42c189ba 0x122627187b6879f 0xe6c2f883cf07a9)))) (q (q (q (w 0x150c3db867d0cb6 0x1cfc40b86450bc2 0xb043dd81d30912 0x205a0e9c6a30f56) (w 0xa8423042c1917e 0x106431842a18252 0x75c40543cf8e0a 0x15fc40541d783a6)) (q (w 0x684378448983a6 0x8942eb850d0a1e 0x226411589b90912 0xfdc30e861b1032) (w 0x1ee43d6839b09e6 0x1b4c3d8858303ae 0x4a40e982130eb6 0x40c001422b8e0a))) (q (q (w 0x93c05485bb01fe 0x15642308073024e 0x754279862711aa 0x13943d781290456) (w 0x1eac351875b0f62 0x1cfc38282130cfa 0x8ae0e983cf03a6 0x1cc1e7c0a90005)) (q (w 0xf8409081091192 0x844263846302ca 0x594225815c82cb 0x17a444c810b0076) (w 0x187430d88d50ab2 0x102c1eb84f30c4e 0x14e43ad87b10f5a 0x8440ea81d10d46)))))) (q (q (q (q (q (w 0x13943d781d30b36 0x28120b2c7ab0cfa 0x2944405815d0c32 0x133423e810d0a62) (w 0x14e40b2843f098e 0x4360e981d10f56 0x130c033864b1331 0x202c0ae828f0696)) (q (w 0x74c0e88539087e 0x130c0ae416589ca 0x186c44c83410242 0x5943d6840b09e6) (w 0x1ebc086848d094a 0x8ac2cd821109ca 0x74c274873f0f56 0x8c43a7410d8f6a))) (q (q (w 0x135c1ff41658ce6 0x22642be81ed0956 0x8c4313861b0ab2 0x1f1433f87c102da) (w 0x8ae50887070f7e 0x40c26b83ff0001 0x60f981ed01fe 0x154a0dfc1bf1185)) (q (w 0x12e20f9c2310736 0x70c24783ad11ba 0x1fd43ef86650683 0xd2e0e987130f8e) (w 0x196c27981c30c1d 0xd450887050f6a 0x262424787ba87ef 0x40e182250972)))) (q (q (q (w 0x1c143da865b08c6 0xa1401a801d07ee 0xc8c17d80bf067e 0x186c44c86270ab2) (w 0x284427986230c22 0x19f40f987b88003 0x8ac3e440bf8f56 0xabc12d80bf06e6)) (q (w 0x18740198001059a 0x23c1f28a1109e6 0x10b4510400180ba 0x96c1c386348457) (w 0xacc1548369059a 0x21fbc05d0176 0x8d2000c3f705c2 0x111408a8477050a))) (q (q (w 0x290c1e98001022b 0x92c1fb805d0456 0xa3c502834304e6 0x92c1fb81148003) (w 0xa3c502834304e6 0x7cc1d7885c822b 0x1f1c34587fb0d5e 0xbec18a833e83e7)) (q (w 0x8944c442e1940a 0x159430881bf1472 0x27342f285df08c6 0x70c3f483af07aa) (w 0x19941a587fd0d5e 0x1c4c11a8307050a 0x1f1c3fa87df0d16 0xb8416784070882))))) (q (q (q (q (w 0x290c04783e50646 0x74c02e822b071e 0x9cc12583f70002 0x4541478a050686) (w 0x255c2e787fc837f 0x1a2c3fd81f30636 0x262c3e386af075e 0x1f1c3fa871304b6)) (q (w 0x10422082af0092 0x4540df82d3059a 0x1741fb800103a6 0xa3c1e982730496) (w 0xe3c521808f0686 0x17413e4001940a 0xfc2020c2d30596 0x9f43bb82cf00ce))) (q (q (w 0xa3c1e9827302e6 0x456000843d0686 0x28c20dfc3fb0001 0x75409480af01e6) (w 0x1ff42e7874d12ae 0x1f1c35783af0636 0x23c389868b0462 0x130c3fd81d30fbe)) (q (w 0xacc024804b037e 0x4411582cf073e 0x290c1e9811500ba 0xce450282fb0646) (w 0x9cc1a1843d0082 0x1260008173051e 0x10f4167804b0985 0x3ce147805d0002)))) (q (q (q (w 0x1ebc05f8419145d 0x2fe50883730e0a 0x1f2433f82310701 0x3cc50880bf1072) (w 0x8ac167839f0566 0x290c047805d0022 0xce450282fb071e 0x9cc1a1843d0082)) (q (w 0xf4c024800102e6 0x19c2944049851e 0x9f417382cf074a 0x10f402082fb0092) (w 0xf4c50283430002 0x6147817304e6 0x106008833904a1 0x106020833b0255))) (q (q (w 0x12635e80010da1 0x1c1a05fc3b508a9 0x8e0bc80230396 0x16da01ec03d0261) (w 0xe407d40f3822e 0x8c4fa40399192 0x352011c18f0e26 0x9ba08ac08d0472)) (q (w 0x4440fa41178792 0x224029855e8257 0x1694302405383fa 0xcd44d785f08113) (w 0x2ec43087908263 0x146c4b4851c82f3 0x10dc18787dc831f 0x23ac28641bf89be))))))) (q (q (q (q (q (q (w 0x7ce47c83948397 0x1a8a0fac44307e5 0x13a439f422b824e 0x946000815c846b) (w 0x8ac2dd42738f56 0x1ec413986d502a2 0x75433e814d0eb6 0x189c2ac88d50e7e)) (q (w 0x109c10a84e909e6 0x3aa115c80b021a 0x7203cc3c100f2 0x15544fc401d93c6) (w 0x1ee40e1821308ca 0x284022823f0046 0x75c3d6841b0962 0x13a439f880b03a6))) (q (q (w 0x1eec08687ab0cb6 0x13b43d740eb83a6 0x1943dc838f0556 0x2840eb87ad0a06) (w 0x2a4080810680cb 0x2fc3b58069028a 0x20a407583b504a6 0x187430d88d50bd2)) (q (w 0x1cfc10984f30c4e 0x1d6c3d886a300ca 0x11422980230f5a 0x74c27881d71016) (w 0x186c41488b080cb 0x1eec3dc821309e6 0x2e408685830e7e 0x8c22980650f6a)))) (q (q (q (w 0x13c4405837d008a 0x1963d581d303ae 0x114075c0010b21 0x26f401781fa8203) (w 0x40608083d30142 0x9ec11b821908b9 0xf4c1e585af029e 0x17641d241078142)) (q (w 0x31c01f8387029e 0xf4c17f80a10176 0xa64080403f8796 0x1941e9803f020e) (w 0xf041dd849c8203 0x7ea0ebc46508de 0x48c0eb423f813a 0x18240ad817f0252))) (q (q (w 0x1f044b382130412 0x48e01182530f7a 0xe7409184e10f8d 0xf9c014412387ca) (w 0x8fc088812302ff 0x1d04053867f0d4a 0x1e6404e80c7017a 0x75e1bd87848247)) (q (w 0x48c104c4e70f95 0x5ae0b580228247 0x1e14270837b0f8d 0x1e6404e81230062) (w 0x48c01381fa8247 0x9e0808065013a 0x1bc03681db0b31 0x15ac2b2807901c2))))) (q (q (q (q (w 0x94c28686390c5a 0x1d0427387cb09f2 0x3540d084ef06fe 0x1b5c11282370bae) (w 0xe740a780c90f82 0xf94352867f0cba 0xf9c014845d0f32 0x1940808615012e)) (q (w 0x84c1d44027804e 0x13cc3de85cb0046 0x190440c88970b12 0xda41d387ef0c7e) (w 0x10441bd87850566 0x19fc1ce80bb001e 0x1efa03cc4e10f8e 0x1e603c80c989d6))) (q (q (w 0xaa416883ed0539 0x2ec1b48005062e 0x84c0ad40d580ba 0x273a070c0231072) (w 0x17407085210896 0x13bc3a0837b0f0a 0x140078369074e 0x1e43e284eb0d4a)) (q (w 0x2ec3cc84e10f8e 0x1e415981d680f3 0x1e63cc84e10f8e 0xda41a4898d0809) (w 0x1f1c0eb879881c3 0xe9c4fb80c88247 0x56e05d82b306d2 0x8ec14e82a9114d)))) (q (q (q (w 0x75e02e82b3000a 0x75c0118a1d14bd 0x94c0ad8641112e 0x14fc3e284ef0e82) (w 0xacc1b480e10692 0x148c03c80290246 0x1a9427087c70176 0x40403280270412)) (q (w 0x1e60438106804f 0x1e2070c37d0d3d 0x1e72080c801007e 0x70c324412386f2) (w 0xaf449c817d102e 0x20a440b818282b7 0x1a820edc4f30c36 0x56c0ed823b86f2))) (q (q (w 0x84c279861b1052 0x40402e807909ce 0x406013802300ca 0x1f8c0adc8170d51) (w 0x20a436484e709d6 0x13cc313857b0c36 0x13e011804f0426 0x13a0edc03f1001)) (q (w 0x13e01380650202 0x12ba080c4eb1255 0x17403c84eb06f2 0x9c032804f0202) (w 0xdf439d404f8046 0x1cf211fc4ef00f3 0x18c083827386f2 0x13c11f84ef00ba)))))) (q (q (q (q (q (w 0x192027c02700ca 0xde443c428f89de 0x144c13942a9818e 0xaa405b80bb0c42) (w 0x48c1bc80368553 0xb2e289809d0062 0x19644a780150f35 0x1844011817d06f2)) (q (w 0x1af416584f30c46 0x84c04e85130062 0x13c14782a90046 0x5601382bd00ca) (w 0x41c018c3790b8d 0x2ec05b8027002a 0x16f4163401580ca 0x1942758014858f))) (q (q (w 0x5b44f085f0802b 0xe9c24982d08597 0x13cc1b4843d0c4a 0x1e7425782b3006e) (w 0x31c05088f901ea 0xdc165817c806f 0xda41d383790cb2 0x23e427580f9110a)) (q (w 0x31c04e80a1012e 0xa3c1548213002a 0x8c0138065057a 0x2844008015809e) (w 0x20644674037804e 0x13cc273861d0232 0x15bc14c82250c9a 0xf4c01f814f020e)))) (q (q (q (w 0x8fc40080230426 0x1ee32b807a809f 0x19400a8037009d 0xde40134015804e) (w 0x13e04b83e6806f 0x76e03281db004d 0x17640ed80f5029d 0x3d601b80150052)) (q (w 0x1dac09484eb0f39 0xed4129821309e6 0x8c27786a10e7a 0x76e2ec857f0f52) (w 0x10840e083830f35 0x8c27781db0e7a 0x3d42ec857f0f52 0x54014802700ca))) (q (q (w 0x5603284e7006e 0xde1bc812f0f39 0x5cc02285210392 0x273a07ac067013a) (w 0x22442908111110a 0x14cc033844b02e6 0x192097c8010223 0x4bc03241c189ce)) (q (w 0x4be0138015008a 0x4ae09583591475 0x22140eb834906d1 0x4ac04e80c10496) (w 0x13c2ec8173008a 0x3060228800809f 0x26c01b41c9809e 0x3d4095823d046e))))) (q (q (q (q (w 0x30429980670a42 0x4bc0b981c90052 0x19400a80450382 0x206c2f84015804e) (w 0x19941da8589006f 0x1abc3e9802903e6 0x1484027817d0ffa 0x11415e84e100ce)) (q (w 0xddc3c8404f82e6 0x26e02284e10f4a 0x1940138015009e 0x13c088809a809f) (w 0x9c022801500ca 0x26e4e0896a809f 0x94c1b084eb0fbd 0xed427786650e9a))) (q (q (w 0x1ff41c187f50d5e 0x1f4c0278023004e 0x1992060c01500ca 0x1ff43fa86af051a) (w 0xa41c984ef0e9a 0xb4207ac57f0f4a 0x1e44191843d110a 0x31435783770cce)) (q (w 0xe4c37784ef0e9a 0xccc2bf87a501e6 0x1e4402e80c68223 0x1ddc05d811106ee) (w 0x30401480f50666 0x1942bf80f30f4a 0x543e987fd004e 0x13e416086ae8183)))) (q (q (q (w 0xfe01f810681e7 0xa4345839b01e5 0x1d3406082250bb2 0x1ff4013806509de) (w 0x205c3a640c1802a 0x18c06386af017a 0x3d6277874c81e7 0x18b441486af102e)) (q (w 0x894345839b0a1a 0x18fc40b410789f2 0x94c11985848223 0x19943a6850d065a) (w 0x15ac40c85e107aa 0x191434580a7017a 0x3cc06386470c7e 0x1abc1da83770f22))) (q (q (w 0x15fc01287a50726 0x1941f284f9020e 0x27400a87e9004e 0x231a012c09d02fe) (w 0x35403e884f09d6 0x1e440bc88850692 0x25c3bb80bb06ee 0xfc3d286ef004e)) (q (w 0x9408d817100ca 0x3041ec80150ffa 0x2ec3bb407d809e 0x1f40634097816e) (w 0x940fb8065012e 0x53a03ec0150ffa 0x1743bb845d1042 0x5d403e83770f22)))))))) (q (q (q (q (q (q (w 0xfc3d281f70236 0xf6403287fd004a 0x54013804f0182 0x20a440b86ae809f) (w 0x14343a6807d8c5a 0x176401484ef09f2 0x1e944ae804f044a 0x1943fe8025007e)) (q (w 0x1942708027002a 0x234200ac06509ce 0xdac3d24025838e 0x199201fc001004f) (w 0x40a0404f8be2 0x2761b8801480cb 0x5205bc1290a59 0xf7a060c4dd12ca))) (q (q (w 0x1334528833d0002 0x964253872d05fa 0x8f400a835b0bae 0x1374060814f0bb2) (w 0x53c11b81730eda 0x18641e583de81ab 0xfac0fd40f394a2 0x2a1c07984cb0916)) (q (w 0x9642538a2309ba 0x8f400a835b0bae 0x354060814f0bb2 0x3ce2d786ce81ab) (w 0x53c11b876d01a9 0x1e9206ac0c101e6 0x541ad880b09ba 0x69c00087bc81e7)))) (q (q (q (w 0x84c0b6861d0282 0xbc421383730e82 0x8c2ec8029044a 0x35407980450486) (w 0x41e00a814f0182 0x119408dc0650fa5 0x17c42ee88190a1e 0x19943fa839b075e)) (q (w 0x41c3e3868b0d5e 0x5407980450486 0x3542ec8029044a 0x279a060c14f0182) (w 0x196447c84f9075a 0x199c35740d58f52 0xcd41b9874d0ffa 0x1764014839b002a))) (q (q (w 0x3cc1b9866481e7 0xdcc34540f3802a 0x354022824301e6 0x17640148225002a) (w 0x119403287bc81ab 0x1f1c21382130a0e 0x1e6402282430046 0x5406a87cb0e82)) (q (w 0x1962ec8029044a 0x19fc1ce88f30d49 0x89400a87cb0e82 0x176401480c100ca) (w 0x54032836b029e 0x2da032c14f0182 0x43c240b7882a 0xdbc00a40d58f32))))) (q (q (q (q (w 0x41e1b9801481e7 0x1e6435288e911e5 0x3cc08387cb0e82 0x3042ec8029044a) (w 0x1f4a079c015029e 0x152c3fe412b8002 0x1abc3e3874d0d16 0xa4112801501e6)) (q (w 0x306060814f0bb2 0x1e62079c0450485 0x10d4079837106da 0x9ac00a80650182) (w 0x11943de4065829e 0x5449987988183 0xdac00a412f80ca 0x138c3d24179825e))) (q (q (w 0x4bc1b9806502f2 0xe3c155412f802a 0x50400083530f7a 0x5408387bf0f8a) (w 0x13c4032812f09da 0x41e0a785d90052 0x41c25883750171 0x3ca032c065002a)) (q (w 0x2e60a7812f04d6 0x4bc02280eb0f21 0x1f1c04e80b900ca 0x21e2022c0650172) (w 0x19605b874106d6 0x194352836b0d41 0xdac3d440658142 0xa427180650f96)))) (q (q (q (w 0x28400a84dd0c06 0x21ea032c0450962 0x2844b2809d900a 0x11403280b7802a) (w 0x202c43d40658046 0x28404e80148173 0xaf421a895e813b 0x54075c36f002a)) (q (w 0x19421a80b900ca 0x114050801506b6 0x10d404e4065857a 0x5407582bd008a) (w 0xb60168014813b 0x1f4c26e81130fad 0x541b7802d0812 0x172c15e80450142))) (q (q (w 0xb604e808500ca 0x12c426e83970f51 0x1e6c3cc81f3013a 0x62401480850b96) (w 0x28400a835b005a 0xb405c8065008a 0x5402280a106b6 0xa41b888728053)) (q (w 0x5402280a10f32 0xb4014897c805b 0x16c0114029802a 0x19605b8044805b) (w 0x1e7400a836b0f7d 0x114050806509be 0xdac33f40158052 0x20a42dc87ee8053)))))) (q (q (q (q (w 0x5427c82010c5a 0x1f2c26f87bf0052 0xa61b582c509ba 0x13c4022c4e103a5) (w 0xed418d40298052 0x21629b87ca80cb 0x13c401481550089 0x8c0c686b08053)) (q (w 0xa1c358409d802a 0x19c1a185b30242 0xeb400a809d089a 0xdc43c980010faa) (w 0x13c40e985410fee 0x1ffc3e484df0fc2 0x286270844909ba 0x28605084e30e9d))) (q (q (w 0xaf442a809d0869 0x1ffc1d684df0fc2 0x1f2427881d309ba 0x138405084e30e9e) (w 0x13840e987c909fa 0xdc43e2409d89e2 0x28627881d3086a 0xa8412983710d3d)) (q (w 0x94c3528015091e 0x10ec050848f0542 0x251c27881d30102 0x13dc2038023002a) (w 0x206270809d0a7a 0x1e54050c3710f95 0x74c26e8081016f 0x1e22040c4f109c2)))) (q (q (w 0x137c04087bf06e2 0x20627884e103a6 0xa6a05cc88d0a31 0x73408b40eb8d36) (w 0x235a079c517090e 0x90411c8763023e 0x27c16180f30a36 0x96c1d080eb06aa)) (q (w 0x5426089ab0172 0x138c27084df01f2 0x3ae04e84dd0a7a 0x74c075808103b9) (w 0x20627184f109c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15369674953),(1,17614015394803177156301048845757890564),(4,9372085500763611988040),(5,131956026753228),(8,119860593524871),(9,69290329743051972336763571926949339177),(10,52),(11,80273342496881),(13,2576123542325499870564838168502313),(14,113648362132222009615884344),(15,89464347826474012186419205),(16,886396201694690895436865437737),(17,1376296),(18,96218610172039),(19,1117009263874285655),(20,2039893),(21,139649050722388),(22,9195020328),(24,7822077086474584399969),(26,139102516093015),(27,14056927944257194131473),(28,93696215411453565665189895),(29,7261870192367526728186649626689543),(30,262464748901864310168371920935),(31,9150616495383577894999),(32,8892375598501811748999),(34,16711090262),(36,1035945023558852713),(39,106394622251642011513503836),(40,1349339381017519402455127770154427071707906065),(41,27038962371686821130885031877121731659566615248900),(42,1148550408882847919),(50,38388006895676051561898013),(52,945879886450947027661186392086),(57,11437526291494960676886),(58,389300641935207681905832873525591345864708),(60,900819989153194038),(61,131954817900625),(62,115159334475379869035012151),(63,8783169831047500055721520677691433),(64,136903493484668),(65,2150170652589545835751205056823317),(66,141303955308640),(67,14295310469),(68,38387896287281850947977286),(69,255046175978743030759926603796),(75,1117010915222388856),(77,93997819861729392307134505),(78,16913473660),(80,139646433157193),(81,13577312602188096593959),(82,116558232870965),(88,71946615464798615456273562756710735901),(89,21104030033901641661387213545088237624),(90,819708464871432246),(91,139651399532631),(92,9445872508401713119445),(95,1720444883153936415),(96,1026889442101403744),(100,14429241440),(101,309519165776233357734404456468),(106,125900524519496),(112,109959283744798),(118,911231467481445198121057140781),(119,125359158239381),(120,139102583201888),(122,136353871233078),(123,16712081577),(124,1884323),(125,11437526295343385714710),(128,968383879168466985),(133,93091014604860055328366597),(134,140202094755926),(135,1032474637598514405937420509204),(136,15348263095205009743903),(137,9187433422340620279880),(138,9335034389929716252819),(139,9445876983410950799533),(140,1144024264971591777),(141,1117009813630124119),(142,1026913085091250229),(143,1026915284114505781),(145,1035944470648766561),(147,93693817303195486557298695),(149,1117009819066105956),(152,279807698323500492044639109137),(153,17614340000011127101951973209923690502),(154,402943173672859391873706630938115130556425),(155,8458292204962251379404155581276201),(157,122060220457095),(160,16644636759),(162,520010609877152226476819235011253307211807),(163,1035927981531660455),(164,1035923583082487942),(165,1035927981531652230),(168,1072087508158732360147104243748),(169,9335088446322739454057),(170,8322211925),(171,117661166936150),(172,314473344153962524007675183160),(173,115460901847496871576870967),(174,117661166936161),(175,139652406165558),(176,314474553374930038865783070751),(178,1135007165749575733),(181,1044931881580167208),(182,1693419987928547369),(183,37480611392548597035008028),(185,163),(187,115763059515424233898123317),(190,16107044936),(192,105015642783906),(193,139654150996065),(194,13134550210374361554989),(195,732891937579010106412285345828),(198,314470925933343350887830331423),(199,9445872508401712857260),(200,130870204740245898366582796),(201,77380624486820780614983845),(205,574473699359210129509103747205),(206,13134545706772720951337),(209,314470926191642825358326612016),(210,70622499146272974635121726990330511407),(211,1032506373524700886170258415676),(212,124826276857168574034927678),(213,8620969961438410917737639629439023),(214,1720444884026613847),(215,1052338497703708889209842769924),(216,1720444885033271343),(217,37783433413493434687594525),(218,9445818463007429484711),(219,1035932929870848134),(220,314467903544966805623409025044),(221,13577884560991651110985),(223,136900539973734),(226,33853833920188962826453008),(229,14020484831467553652757),(233,14362280022),(236,108203030288100962368938063),(239,116556286443604),(250,1121526064956645540),(252,314474553374930038865783070740),(255,210023767433310),(260,14429438048),(268,14832582811),(269,69825431330871),(270,1032478867289171909012273487901),(272,138553096577172),(273,9445818437715709149338),(277,9408803314438353887273),(282,140202094542902),(285,116556353511454),(290,138551150108725),(293,131951194325124),(296,1031441976707194977),(304,255046176163273525740431646761),(306,1139536064412590180),(307,628943061603883831368224251945),(312,117111478468741),(313,954863184681639990),(314,421971238626495623837783361260723659489286),(316,141299526451350),(317,887298196832829572),(318,896305396087570564),(320,107599010100150317097787465),(321,13208413748962578186278),(322,16913244367),(323,314470925933374899175100301343),(324,2109620692288900960890302295777300),(325,8892375595753301155976),(331,933438225492831272879184601129),(333,1026932878649892996),(334,1026937276964839556),(336,2576138397908276546015288344617001),(338,7181353014),(339,209465086115896),(342,314474553079777631738687561757),(344,1139547059529613432),(346,12986944727638283509791),(348,8191322755910046236806),(349,1035945575865442438),(353,959380530956247174),(355,69822882331462787459481686),(362,1139543211641258146),(363,968354193227153510),(364,93090424327065744735379485),(365,923326993851793540),(367,7748766888976957276835357435682910),(370,100615448461398),(371,986377388634980484),(372,11437733460926311882805),(373,1031444175731146949),(374,558512881428783188),(375,1022576860013929463193937829926),(379,136347495604297),(380,2150128559605231334346751075393563),(385,66498779216027807061704836),(386,37480832969660160073408558),(388,13208337187768711651407),(389,9150589484786903531640),(390,139104395952301),(392,2150170653798176453410861072367660),(393,77380661380308926490812592),(396,933438225492831269580582469654),(397,38388006895683749955411997),(398,131406069620886),(404,3984960646211910934569),(405,4706016721051144164130468653736030),(411,2271892346101135253292025345753104),(416,21103786602893413711402746301108264977),(417,14295834757),(418,1144030862041358433),(420,17047478477),(427,3166850113202627131669033295454382120826470417),(432,314470925933356883127793164305),(448,309521583664725542743728103444),(449,139104396026044),(450,129661795582611912733114394),(453,1085495064887869575),(465,13208765033582005379170),(468,14429192246),(472,14093884496543895789647),(473,77380587593334830743019682),(475,314470321470415540720478142508),(476,302085178237183191116553625620),(481,144295676237479092629783422816950273032236),(483,1139514621855711367),(487,17614015394803177156301053244139945988),(488,13134644792563942072388),(494,61151708623732123861249260337978802217),(498,67),(506,9445872508401713111253),(507,72543703606149361467687047),(509,16712081609),(510,762648444786766013192722620457),(529,2089338279360887753965761592606728),(533,633901768472689502878735704105),(535,1085495618804056136),(536,41209759582353600449017761263029493801),(538,16711024712),(547,68725919686709),(552,77380144848943670346965168),(554,1720444882952609823),(557,9298194951023394496617),(559,1720444882952609847),(560,11437445230550093045801),(569,107599010140683813456879657),(570,2089338279360887753966861708214294),(573,1035953266741813278),(575,1080990362527146014),(577,299612925378680540035212025897),(578,36573843236356081890598931),(584,1035937873579024412),(586,14966702223),(588,2109625644956379683443027552411689),(590,2271904730338006202848682145497134),(593,93091900048575593386975273),(596,1080990362527146012),(598,1080990367828877417),(606,1139528367697477686),(607,111225344864159682825822285),(610,52782262820885),(612,9335137994715606614185),(615,5192925804921273141655914646208686),(617,1720444882952806462),(620,954873078675595348),(634,124826276857168573564903465),(639,1139543212245262498),(650,136903425441876),(669,71947872979146709227994525210083926045),(673,139652338819167),(674,3481897),(675,1787965337157812228),(676,140750106255527),(678,1823994134176776196),(679,9371981927318366920809),(680,732891939054749636707565772838),(683,3514653),(684,3547445),(685,93998668456996079970009126),(687,1819512527466643500),(688,227799103071384261606796066828),(689,881490083247265471669637513269),(690,3547421),(691,3383583),(692,3514655),(693,3547423),(694,38388006967746293205286972),(696,1080933737007210526),(697,3252519),(698,89767428043307229095829545),(699,8523604055),(700,93695551301644764466978838),(701,3547433),(702,93089354384378223936118804),(704,1783483730447679532),(706,389300641935232441916208542080267184160785),(709,9445872508950864896200),(710,16980476124),(713,3121461),(716,262470492037476332793191841836),(719,314470925933343354736255344681),(723,1117018059497611305),(724,1878068121400131634),(725,108202919607636518030991401),(726,1116961435118477405),(728,13134590746619634556996),(729,70126110014145709307101237),(730,118207634505824),(733,51177732271744540592822693277680771078),(734,15503482966),(735,2576106208444534829790038315163670),(736,14610298737421724516418),(737,1026900988382969956),(738,900800198816596040),(740,108203546837467422882455593),(742,3383639),(744,1044931881915957383),(745,1139543211574468808),(746,1143994578694602878),(752,3514721),(753,963850593599782998),(756,3416421),(758,3481957),(760,12987016787982040137745),(761,17113546806),(763,3449191),(764,3481959),(767,139104396026076),(768,1153060605445120093),(771,819735405523927094),(774,118211795378312),(776,3481969),(777,1035908187637710950),(778,80273342496864),(779,945894393560867997995703713862),(783,117659959222405),(784,968354193227153462),(788,13134969046239419998249),(789,7221300422609028972431230869250068),(791,37783396443427600794361876),(797,124828970144865824771997751),(798,93696437038094278304456726),(808,314474553374948058761917800477),(810,8486529194685113376822),(816,139652943814862),(822,1697910392141611088),(827,262463237744553761983627837444),(835,13208422760010325221414),(840,37783433336941040001228877),(846,80273342496798),(864,1153060607592603709),(865,1117012568181407864),(866,38388006967746293205286953),(870,36573843245363831035568166),(876,1121506819946389668),(878,38387564200851427920691238),(883,1116993323036344440),(886,93091014604860055328464916),(890,9335169515514951745656),(895,37783101282014371540017193),(910,38388007003766291043885087),(944,120960574890117),(945,139100905914530),(948,4464580473187998277652),(949,113945944395045975534002214),(955,1116972980930379896),(956,102266461036706),(959,70125113953013925757911172),(976,631425591254555267487008948396),(1013,13134568225872583925796),(1015,14093884498193834369118),(1024,116561655308385),(1025,117659958976566),(1028,14362288213),(1029,14363033721),(1030,1720444885033271358),(1034,3383607),(1035,14093884498192760234015),(1036,3416445),(1038,14093884498193834369086),(1040,12483518613),(1043,93694961032856553415680031),(1044,3383679),(1046,38388006895683748747452445),(1053,13208364209916567396422),(1055,140204712886460),(1058,141295700902008),(1059,314474552489270129104798400543),(1063,64987179143083960426365063),(1065,36572293687334791633207316),(1066,140754200109225),(1067,11363739315200122454036),(1071,139102516781257),(1073,1035953266741813344),(1077,139102986403949),(1079,16711139414),(1082,314473646385435442613838397520),(1090,7933005284632488460420),(1092,1080990369707925609),(1095,3416373),(1096,1085495064887853192),(1100,3383655),(1103,64987179071021967939264551),(1104,140754200436965),(1105,13134550211474074664996),(1108,1085478022457639048),(1111,14020097521897922011165),(1113,36573843218337834285170696),(1115,1157562007659987028),(1118,309521885637763895933809229853),(1122,11363464596172743024676),(1124,11437260579666835972134),(1130,3547447),(1135,122060220784775),(1139,954832946501247060),(1141,14294949909),(1144,1080933737073991735),(1147,1143983580423577623),(1150,314474552489270129104999727135),(1151,1153060609002873052),(1152,945894393560867997995703713830),(1154,13208337187768711503919),(1156,14093884496544566927454),(1161,117108055801989),(1162,1607853794636169276),(1169,1116958684795887703),(1174,1153060609002873020),(1179,108203030288100962167349295),(1184,13208364209916567396390),(1187,92362802389045),(1188,13208332683068834390054),(1192,314470019275912684102266372134),(1195,1116992766971650089),(1198,1116958684795871317),(1200,1720444883154198590),(1205,108202698242201285109932073),(1206,14093884489946423025695),(1207,7674777890300112208007),(1212,13577871053491706593360),(1220,140204713017532),(1221,1116958685869645905),(1225,13134568226422474448964),(1227,1157525168114761782),(1229,1044962118283944007),(1230,108312969494662),(1231,1067478469435760772),(1232,2576145827664243249198766473297964),(1233,118203875909655),(1235,232751467802138580158089740310),(1237,140754200338601),(1241,1022593786340566717746348089438),(1242,15827729787694709129230),(1243,136351723798648),(1246,1026937826451816580),(1247,1144052852139499615),(1248,2941239),(1249,37480611401557445557133340),(1252,15200626083974951534672),(1255,70126110207819738898301060),(1259,139654687866934),(1261,1720444885033402462),(1268,314470925933356883129806602257),(1272,1121528814003601508),(1275,14093884491596093440062),(1277,140754200338633),(1281,419245489656327940694835022077740082954246),(1288,92367097372725),(1290,14765695109),(1293,14295793811),(1298,1080989263015518304),(1300,124826276857169123925016614),(1304,11363464596172743024660),(1305,50478740939424735659728916),(1307,93091900341310668878880788),(1308,386578382959305066761281567924922548912145),(1310,108202661339699891323461673),(1322,124827752659750363341840478),(1324,9445818463007429746864),(1329,9372067513853228646472),(1331,14093884498193632993367),(1335,108202698242201286250643479),(1336,13422764119),(1339,9371981942711529709673),(1350,117107988676704),(1354,93091014622876103441031209),(1356,74961924117189355776180264),(1357,14765695123),(1362,139102919499972),(1364,93997782959210404992327709),(1365,77380144857966263838302384),(1367,31133566376633007601950749),(1368,140754468831293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3432983230681 0x286c303805d055e 0x137c3a284dd0ea2 0x17842f8865281d7) (w 0x5413f819d0bde 0x2d40758743071e 0x74c26f87410e8a 0xd0c27b840709c6)) (q (w 0x215401182bd086a 0xe3c1fa885f0016 0x2041fd80010172 0x27427084f10a7a) (w 0x28a41fe8a62816b 0xf542f285db0ab2 0xabc2a182cd0646 0x5450d824b00ba))) (q (q (w 0xd0c27b840709ba 0x217c00582bd086a 0x405c838f07ea 0x2d409484e107f6) (w 0x14f404088550046 0x17a42b1400b813a 0x81c2a1859d0ab6 0x3bc16480c7014e)) (q (w 0x137426f800b04fe 0xaf421a84f7080e 0x13841fd80010172 0x4a400a894703aa) (w 0x20442a8023016a 0x17f2005c09d0a7a 0x1f0433f85c90a76 0x5400587cb0f7a)))) (q (q (q (w 0x137427884e103a6 0x10d400084f7080e 0x20442a8023057a 0x2e05a809d0a7a) (w 0x14ec2f285f10cbd 0x1efc3e68683075a 0x2d400587d90fc6 0x10d405c8023071e)) (q (w 0xaf41fd800110aa 0x13dc26e84070102 0x13840e984df002a 0x2e04e853d09e2) (w 0x8c1fe84f50b1d 0x1e044fd81130f36 0x74c00a83ad06e2 0x13c40ef853d09c2))) (q (q (w 0x274271873d0f32 0x1ea2040c0290016 0xa4005808109ba 0x2041b884348103) (w 0x13840e9800b0f32 0x1e8a005c02909e2 0x14a040c02901ee 0x8a42bd8151038a)) (q (w 0x17f4055805700b2 0x28f423a842304c2 0x4a420681d50546 0x14e1948471020a) (w 0x14a02bc0290a29 0x2040118059928e 0x77c3cf800b002a 0x10d4271873d09e2))))) (q (q (q (q (w 0x1e6a02bc02900ae 0x1e8c2a080571142 0x27ec26c40578052 0x13c427081d30103) (w 0x1e0204ec0290f32 0x27445b83710226 0xa427081d30f32 0x23f4350409d89e2)) (q (w 0x251c00588b70f32 0x2740118129002a 0x138c39e84f103be 0xa4040409d8052) (w 0x13c404e84e103a6 0x1e62040c0290f32 0x21543c083710052 0x15c23283290046))) (q (q (w 0x54271873d0016 0x13c40ef80810f36 0x27627880450052 0x1e0419788e710e9) (w 0x1e6c02b84650812 0x1e6427881df0102 0xa404e88b709f2 0xaf408940ab8016)) (q (w 0x8c04e88b70156 0x2043cd84650652 0x77c271873d00ae 0x2c01484f1002a) (w 0x2c2bb832a80af 0x113427884e103a6 0x5dc533408180ce 0x2c00a80810f7a)))) (q (q (q (w 0x13840e98001091e 0x19e2040c4f100ae 0x299c31f8819115e 0x204247801506e2) (w 0x27627880450016 0xf0a055c0c10015 0x1fbc0d6812d077a 0x22644148403103a)) (q (w 0x23ac0f840b5891e 0x18b42c784470a1a 0xa8c0ea80fd016a 0x1e143a081f50826) (w 0x13840e980ab09c6 0x118c235846d013a 0x13c400a83e508ae 0x20400584f900ae))) (q (q (w 0x12d4197867e813b 0x142c11886790826 0x54005862d0c16 0x1a941d680448157) (w 0x2ac41487ef09e2 0x13e42478081013a 0xea40e940458016 0x1141da83bf04a6)) (q (w 0x2ac414881d0fde 0x13e42788081013a 0x1d02022c48f0016 0x72c518408189c6) (w 0xa8204ec88f1032 0x5404089470436 0x1140118415091e 0x1d0c000873a8103)))))) (q (q (q (q (q (w 0x2d600086808157 0x2064457867900ae 0xeb41b8863f0d8a 0x20427081d314ce) (w 0x5424780450046 0x74a022c00b09e2 0x56a040c3ad09de 0x54457862d1052)) (q (w 0x137c27187450016 0x11426f8683008a 0x11626f80450f7e 0x4143df88bd0d05) (w 0x1d1410789f103aa 0x1504271802309ee 0x137c00a87dd037e 0x306022800b09f2))) (q (q (w 0x13c4270837103a5 0x1ef2075c045086a 0x3ac00a874104c2 0x10ec07b802309c6) (w 0x13840e982a309ee 0x10d406084f10a82 0x1a1402c40f3808a 0x3cc11881650d02)) (q (w 0x13dc01181d30876 0x150427180f709c2 0x2c28284f1002a 0x1f140608045086a) (w 0x1f5a022c04501d6 0x8c4a3843b00a6 0x138c07b84f70ea2 0x5421a87f90a82)))) (q (q (q (w 0x1143f187f10016 0x81a029c4dd09be 0x7544a3812911ee 0x137c02287e3002a) (w 0x16601185a109ba 0x275a042c3710109 0x282060c04509ba 0x143a050c4dd008a)) (q (w 0x2152075c2310736 0x3ce3ca86d904da 0x1374022802b0142 0x1644eb40a18052) (w 0x16602284dd0142 0x11cc3eb8001016d 0x1f8c00a800b0046 0x15c26e84df008a))) (q (q (w 0x28602c85ed00a6 0x85c2cc84fb0771 0x8c402d81630ef2 0x27c1c7868f0baa) (w 0x286c1aa8351011e 0xf8413f81210212 0x25240ec8281126e 0x1f5c1eb846507a2)) (q (w 0x2c07c83e51356 0x1fc4014802b002a 0x28402c85f90bda 0x1143f180530826) (w 0x21402b84dd09be 0x3cc02284dd0d66 0xa426e80450056 0x11443780c10142))))) (q (q (q (q (w 0xa603c87408017 0x19e2015c37d0f25 0x2424182404586fa 0x15f417a84d500a2) (w 0x28440ce810f0dda 0x68408f80250046 0x17a400a83e502e2 0xe7c077804080a3)) (q (w 0x5f4020c2d50896 0x213c09081471202 0x11543a78051092a 0x206444c8829115e) (w 0x189c30e861b0ab2 0x31c047835b054a 0xaf405586730e8a 0x22141b480010caa))) (q (q (w 0x194c00a83b500f2 0x2c3a687410d32 0x183407c86210176 0x182c4bc851e80a7) (w 0x17c42478a29071e 0x1d8c020874b066a 0xcb42b2835680af 0xe6c12a8639064e)) (q (w 0x59441688af0636 0x1661da86730e9e 0x194c24a889f00ad 0x9202bc699076a) (w 0x9600a8171023e 0x213c3a58a550bb5 0x9424a804100ae 0x14c2798a1100b2)))) (q (q (q (w 0x4442865506d2 0x1a6432983b500f2 0x13bc3a687450e82 0x31c04784e702be) (w 0xf9407c86210176 0xa94306800b002a 0x462029c4eb06b6 0xae015805783f2)) (q (w 0x1663e4862f0cfd 0x6f40b183ed0ba1 0x123c20980230346 0x94c2e987f50b3e) (w 0xb741e2829b0ffa 0x1e4419886af002a 0xe9c00586650f8e 0x13419083cd154a))) (q (q (w 0x139c3fe831b0ff6 0x1f1c3c883310d16 0x2ec00a83a70cca 0x1d8c435405b8016) (w 0x8c3058139096a 0x167c24784131452 0xf3433085d30fea 0xe9c3c8800f002a)) (q (w 0x2c35787fd04a6 0x28a44e440798242 0x11e43fa848f0826 0xd4414d858d08c6) (w 0x4c2042c7fd0f22 0x1ff43fa848f0826 0x28e40f383e08143 0x23542b285e91192))))))) (q (q (q (q (q (q (w 0x25442f285dd0936 0x10341eb825307aa 0x51c05084c90fa6 0x118c28885170a92) (w 0x1f7c3f481fd07ca 0x1ff418d87fb0d5e 0x2c00a87910662 0xeca050c38f0242)) (q (w 0x27a43fa40ab8a7e 0x2141c780a10156 0x48403c8307062e 0x94c18d87fb00b6) (w 0xd9c27383490ffa 0x3c0298015074e 0x1f7c34580c7011e 0x1e4419886af09d6))) (q (q (w 0x2ec00586650f8e 0x4a40b3802280b7 0x267c04283e907de 0x1bd41a8858d0602) (w 0x94c1da882d0ff6 0x139c09d88df0ffa 0x1f1c3c8833100b6 0x1a2c3ef86af0cca)) (q (w 0x13ac029800b002a 0xdf41db879480b7 0x17842d583d50732 0x8b430d86251132) (w 0xb5403d876909e6 0x1240bd82170056 0xe340b388210046 0x441f483ef06fe)))) (q (q (q (w 0x3c1f28301133e 0x1e600a8211011e 0x101c024838b0959 0x163403c8044810b) (w 0x21400a808f0056 0x16ac2b886b280f3 0xa5c18c889901ce 0x8c27981290c36)) (q (w 0xfa41f7847902ce 0x19a2050c58d133e 0x1da408c8231076a 0x1e405080b7937e) (w 0x21400a8211011e 0x28631787c880f3 0x1f14011848f0541 0xfa41f7847902ce))) (q (q (w 0x94c050858d133e 0x1e4352867f0f96 0x21400a8211011e 0x3061be878880f3) (w 0xda414f80790f7e 0x13ac273813b11be 0x14c02d80bb018e 0x1ec1ea407986a2)) (q (w 0xedc01183990992 0x94c4b6846112c2 0x5bc22f801507ca 0x540ea81a508be) (w 0x7fc0c580e10232 0x226441485e110ae 0x189431188d50ab2 0x1da427986270c36))))) (q (q (q (q (w 0xa6c06080150422 0x13ac1a4802b00ae 0x28da02bc3a7002a 0x153c24888af0b26) (w 0x139c02b815308b6 0x23c2758053002a 0xd4402d80bb018e 0x23c050405780f2)) (q (w 0x105c33f8015018e 0x13ac05d87bf0f0a 0x100415f89928183 0x16841eb85e90bf2) (w 0x11e446487bd0b3a 0x1341d9812108c6 0xf3415b8321062e 0x5643e2853f0b16))) (q (q (w 0x30427387cb04a6 0x1efc3c286a5082e 0x84405d84eb001e 0x1b32060c3a7002a) (w 0xecc28b8223048e 0x13ca070c2110a7e 0x484070807b0cda 0xc8418b8153009a)) (q (w 0xd2433083a5056e 0x5410884eb001e 0x34c1c780c1074e 0x139c30680bb070e) (w 0x14c02d80c100ae 0xae05b802a80af 0x461d0839f0021 0x214008802b00b1)))) (q (q (q (w 0x139c09d88df00f2 0x14c00a805b00ae 0x2ec063808f09d6 0x8c01280408057) (w 0x5643e2853f0856 0x1ef443180a104a6 0x1efc352867f0f96 0x844000808f001e)) (q (w 0x9424a4057802a 0x48413a804d0046 0x94c034876b0152 0xe9c019801507ca) (w 0x186c414862711aa 0x213c52a817c809b 0x14401184950082 0x1aa432486a70042))) (q (q (w 0x20a442b81ff009a 0x187430d85591132 0x13cc11682270c4e 0x415e808f0ed2) (w 0xda41d380150422 0x3c306888509ce 0x8628280bb018e 0x2324039810b079d)) (q (w 0x8b431388d50ab2 0x213c3b484f30242 0xd6c1f28025092a 0x31c047803303aa) (w 0x183444283690002 0x5410880bb001e 0x60c1fb858c80a3 0x99c045846304fe)))))) (q (q (q (q (q (w 0x1acc3eb80510046 0x75401087f10fc6 0x541088001011e 0x139c1b483a700ae) (w 0x31c007860d110a 0x22a401140218176 0x10c4090868900a3 0x94c279876b02b2)) (q (w 0x2c34786830cd2 0x15e00a821103fa 0x1ffc026855910ad 0x89c31386b10fda) (w 0x843b484f30462 0x844000808f00ae 0x139c1b483a7002a 0x31c007860d110a))) (q (q (w 0x94c51940218176 0x29dc44485b31122 0x84203804908f6 0x4063808f002a) (w 0xa1a010c0bb09ce 0x12543fa884f0242 0x1f4c06380250082 0x94c41687fb0002)) (q (w 0x5434587c70d5e 0x139c3fe8369074e 0x2ec007860d110a 0x2abc011400f8016) (w 0x1f4c3fe8253001e 0x8434587df0d5e 0x13ac015800109ce 0x3e029800b002a)))) (q (q (q (w 0x93c2a283050aa1 0x141417a85950492 0xe9404586ed10a6 0x7541aa8351011e) (w 0xca4082840b0422 0xb3c22580230252 0x9ec13e82db05ce 0x1a7416380f90c26)) (q (w 0x3c2e180170496 0xd6c00a80010c1a 0x8620880c8802f 0x209c05789b50b45) (w 0x73c0cf4025875e 0x10637a851c8057 0x1f7a024c1351165 0x12f2026c413084a))) (q (q (w 0x3e202bc73f006a 0x185202cc27b0b7a 0x2c3bb805b86e6 0x112c011405980b2) (w 0x1e60aa82ec80e7 0x52042c3170615 0x10240ec408b898a 0x2de1078a948143)) (q (w 0x126202ac25f00a9 0x137c54c40c1841e 0x20e13b80828193 0xa22069c4590939) (w 0x103c00d40e1841e 0x39e23383dc8037 0x4da001c3e50005 0x74401140138026))))) (q (q (q (q (w 0x3de21f802281e7 0x8a07cc4330045 0x19c01141078872 0x186030802280cf) (w 0x8a02fc05f0045 0x4f4011410f827e 0x4be0b180228227 0x522011c1690045)) (q (w 0x53408e4131829a 0x4d60a6844e823b 0x171409cc37d0c29 0x4f607980228277) (w 0x4fe0338073059d 0x92c0b9827d0276 0x1fc16b405980b2 0x187430d85e91132))) (q (q (w 0x42e184f30c4e 0x16410a81390b8a 0x171209cc5e30c42 0x108421485c30002) (w 0x5402d80590272 0x1dda018c6150062 0x185a018c0310016 0xad202cc6450bf6)) (q (w 0x140cd405b864a 0x19c03982d08273 0x4e23280128277 0xe9c26883a306d1) (w 0x3ec0ac8527014e 0x226431388d504a6 0x123c279861b1052 0xb6016800e81f7)))) (q (q (q (w 0xc20a3ca7102ad 0x18f43a041498132 0x10c205ec0a7017a 0x3c14e414d89e2) (w 0x13ac3df814d027e 0x13bc3a08253074e 0x3e02e85230692 0x1f2427c81b30cfd)) (q (w 0x16d41b486610bfe 0x4ec09f83390526 0x53e00087990a46 0x94c0a784190905) (w 0xea427587bf0422 0x4c30e816c829f 0x13ca009c421042a 0x2c3e34155852e))) (q (q (w 0x81c1b1896a82af 0x56609488151132 0x137427381410f55 0x5642c7415b857a) (w 0x103c1eb81d5016e 0x1ef410a85f302b3 0x13943df87ab0002 0x1f24118815b0f0a)) (q (w 0x2c3e380f10cfe 0x202a0adc01509ce 0x55e0ab815b09ce 0x1872030c0611225) (w 0x1da4279808f034e 0x1f1451285f30422 0x1f1c07887c90462 0x1ef400a867f0016)))))))) (q (q (q (q (q (q (q (w 0x2704464415b8002 0x12343a089410422 0x9bc263824704ba 0x47c09081970332) (w 0x218c09c802302d6 0x14e407980730f7e 0x19c3de815b09ca 0x1eac40581410002)) (q (w 0x2c3e38157002a 0x784065415789ce 0xa641aa40cb83c6 0x18fc1ae85a882b7) (w 0xf5c27c87ef0112 0x1efc07d86a48113 0x1f2c00a821109d6 0x2c3e387c50042))) (q (q (w 0xe02010c3a902ae 0x19841a9415f873a 0x2a340ab85b50572 0x1e141bd8799010e) (w 0x1e620b1c00b0f8e 0x2c3e3837b010e 0x24b410f821882cb 0x8844de808d0a7e)) (q (w 0x5942da861506a6 0x2a34010816305c6 0x1f1c3c2837b0f32 0x107c27941638016) (w 0x5410882990f7a 0x1834018800b0f8e 0x186c277874106aa 0x5406380bd102a)))) (q (q (q (w 0xdec3cc8a8d0d4a 0x55c3e5800b0f8e 0x146205ec78502c6 0x2aaa008c8df0022) (w 0x13fc00883cd063e 0x14016401188f2 0x1a941298483005b 0x2f427587bf082e)) (q (w 0x1f2c3c2837b0f32 0x13bc3a0821102ae 0x2f600587c7002a 0x55c3e5800f0d49) (w 0x8400587c7002a 0x2f41598369000a 0x53c352400f8176 0x1f1c00a81570f96))) (q (q (w 0x2f415980210016 0x3cc0b5400f801e 0x1a9412980c102c7 0x26743cc87bd10c6) (w 0x18c16782910526 0x540ab87cb000e 0x1d04010800b0f8e 0x1efc00780bd09de)) (q (w 0x5c4e7400789d6 0x94c0a7814d00ce 0x1d0401081570f96 0x2c3e3801509de) (w 0xe9c27587bf017a 0x1a9400385b506d2 0x168400f81ae800f 0x1a94129846110a6))))) (q (q (q (q (w 0x4a43de81050aea 0x1f2c2038073087a 0x1d04108802102ae 0x2c3e3801509de) (w 0x3e27587bf017a 0xa0a04dc09b08c1 0x8c09082031382 0x102c1eb809b01e6)) (q (w 0x26e00a81d50422 0x48407e808b10a5 0x54079802302d6 0x552045c00b0f8e) (w 0x35404580c18832 0x844010809b0f7a 0x1f1c00a84ef0e82 0x1efc05e82bd0016))) (q (q (w 0x3c003829f09d6 0x8406080668043 0x5427787410422 0x1efc05e800b0f8e) (w 0x3c003829f09d6 0x1f2c27787410436 0x111c09b400782ae 0x1084007c4f30c3a)) (q (w 0x1f2400a8067042a 0x202c00087bd01e2 0x1f1c00387ab14e2 0x1c7435240218016) (w 0x1f2400a81570f96 0x1f1c00387ab01e2 0x43c09e408b8016 0x101c2108a2510c6)))) (q (q (q (w 0x32c059409b8f7a 0x11942b6848f03ca 0x2a3406340898112 0x4e409e877f0226) (w 0x1efc04487c500e6 0x1f0436b875f09da 0x1ef407887c9002a 0x55c3e586a5077e)) (q (w 0x8404587410136 0x1eac538880b0002 0x22600587c7000e 0x26c0448215001d) (w 0x1ef4010808b0e82 0x3c453880010f92 0x1f1c00387ab1016 0x4f2003c0150016))) (q (q (w 0x3e4011400f8226 0x24141884021821e 0xedc293883b13b6 0xf82044c4f907ae) (w 0x11c448a84710212 0xc54228408b845e 0x17c039800e8137 0x1561228054801f)) (q (w 0x5a02fc241022d 0x118200bc0670686 0x1d3c35880b384a6 0x5aa05ec7ff0fc2) (w 0x1e2a060c1950332 0xec33b40cb8376 0x89c242854681ab 0x3aa078c5990b82)))))) (q (q (q (q (q (w 0x5442dd40f988ca 0x13cc313855903aa 0x7c42b410f8426 0x4a405480030206) (w 0x15642bd84610af2 0x23540ea8213024e 0x7e0ea84a28007 0xa2a081c09f0061)) (q (w 0x19a208bc07300ce 0x7ba09bc8af102e 0xf20a6c1ed1386 0x4ac3c8403d8146) (w 0x1363ef804d0812 0x28e2fa863f05bd 0x4ae19486c10035 0x1d443eb83d701c1))) (q (q (w 0x3b401e414f8fc6 0xf5c5148059017e 0x102441483b5091e 0x44c021813c807b) (w 0x285401681488087 0x257402cc7a506a6 0x5263e3813d871e 0x1ff20a8c3b50319)) (q (w 0x1abc0a8815589ce 0x13ac3ef84ef0e9a 0x5263e381490fea 0x54629f838f11fd) (w 0xf5c20780e10e99 0x13ac13f87df09de 0x1e941a98351011e 0x5443e9895d071e)))) (q (q (q (w 0x1f1c3fd8149027a 0x38600587c70b5a 0x3dc23c8a590de9 0x3de29f80f30bfe) (w 0x33c1798a39066d 0x95406f80e30762 0xc6c41685651052 0x13e41da86390c5a)) (q (w 0x1dfa067c231115e 0x5cc0c040e382e6 0x5260b982d4827b 0x13fa0a8c1730605) (w 0x5cc161415782e6 0x2ae0b980aa82cb 0x56a008c1730021 0xd0c018409f813e))) (q (q (w 0x19c3d2802d0c1a 0x123c4b680f482b7 0x20a435784eb0fbe 0xed407083d50bb6) (w 0x1fd44c581550d5e 0x42403a40f58f8e 0x168c2f485691146 0x484332820b0b3a)) (q (w 0x9fc01780a7025e 0xd5400c808700c2 0x94c0b2840d137a 0x1abc37a87d3076a) (w 0x3cc016805901ee 0x3d434587750fd2 0x663d281d50f22 0x4ac1a882950fa5))))) (q (q (q (q (w 0x214265402f8742 0x26c28c831d06d2 0x27c0ab8479012e 0x94c2308aa90fa6) (w 0x255c01786c30d5e 0x1a2c29f85d30032 0x1f7c3a687c701ea 0x1f445740198f4a)) (q (w 0x1f1c34580190ff6 0x5543c882f70e9a 0x1bd4186401989d6 0x662778018805f) (w 0x2942af81a10295 0x2a406680c70a9a 0x161406f80a7015a 0x1bc03585670aae))) (q (q (w 0x15842c7859700da 0x6da02cc1d503e2 0xe0c137811f000a 0x2543328059044a) (w 0x14fc0ad805f069a 0x1d34129882d0ff6 0x8c3f4877501c2 0x1cc079816b01fa)) (q (w 0x1ff41da868b01ea 0x13bc00c80670d5e 0x94c357405989ce 0x2aa4037c46100d7) (w 0x6434580010fa6 0x2054037407d8e9a 0xe0c11282d90b1e 0x1e9404a81b90fa6)))) (q (q (q (w 0x1ff407a868b00fa 0x1644ab874d0fbe 0xb643d2406f8f8e 0x18e43e985590002) (w 0x1fec11888af0036 0x1a2c3a6895700de 0x1f1c02c87df0032 0x13ac27384ef0ffa)) (q (w 0x2b405485468033 0x1661da85be8037 0x23542f486470289 0x162037c2050b3a) (w 0x2c00c405984a6 0x6449187b68033 0x20604089b680fb 0x64042c1410f6d))) (q (q (w 0x28417c868a810f 0x17dc25f80ed01d2 0x4b42f3860b0ad6 0x1b740d486470c82) (w 0x1341eb89f7091e 0x94c3f487750fbe 0x4844cd8364812f 0x20a410584d30a56)) (q (w 0x147204dc8150b9a 0x1632056c26d04d2 0x2b4064811f0332 0x19942f8838f0ec2) (w 0x1fec49182b10002 0x26c2ed80190f6e 0x248c3fa80ad820e 0x1abc12981d50f6e))))))) (q (q (q (q (q (q (w 0x1fd404b8019010e 0x1edc49180010fa6 0x1fec15880870d5e 0x11a40c840c98032) (w 0x35c0f48185019b 0x159c074882700ea 0x35203ac093102a 0x16c41f1846903d2)) (q (w 0x1d4124835504fe 0x28e404780910126 0x17942ee85650bd2 0xcd405c838f07aa) (w 0x1abc3f487750cca 0x1fec158868b03aa 0x643db80a1102a 0x1f4c1eb8899126e))) (q (q (w 0x176c2f840758fea 0x2e403a8665071e 0x211427287df009a 0x43fa80c90ffa) (w 0xac404387b71246 0x1b9a03ac0190ff6 0x226441482df0686 0xe3c231858c8123)) (q (w 0x199419a85f1096a 0x244049c60b0bb6 0x2463a68923091e 0x13b43ef804d136e) (w 0x1fd43db80750e9a 0x643fd82b1010e 0x1ac27287fc80eb 0x20542bc82050fbe)))) (q (q (q (w 0x75410780b70b1e 0xac404380010fa6 0x1ae03a80190ff6 0x182c106812105dd) (w 0x70c1b084b9048e 0x4e43738665066a 0x43e9841d0f6e 0x1f7c24782b10102)) (q (w 0x17a431483548143 0x1b9c12580a30132 0x4d4050806300ba 0x43e9841d0fbe) (w 0x6415880810fea 0x26dc040c4ed0ff6 0x21c03a806b0e9a 0x47c30f806080d7))) (q (q (w 0x64c08f405f80be 0x5ac02f80210272 0x148c0a0806700e6 0x3dc079853f0f6e) (w 0x47a010c0190562 0xc4c0b58139005e 0x1394042806700e6 0x3cc07b80210ffa)) (q (w 0x8629f80190562 0x205441480690d5d 0x1f4c10780b70b1e 0xbe00c82b10002) (w 0x104077833912dd 0x26401883c70a3a 0x41a186e7018e 0x83203ac0190562))))) (q (q (q (q (w 0x8640bd82570262 0x30c3bb808d06a6 0x1d4031805d018a 0x1d3427680190562) (w 0xeb4043802f00c7 0x46a017c0190f6e 0x1d344ab85791552 0x139434587df09d2)) (q (w 0x14fc010802f0ffa 0x1edc3fd82b100d6 0xdc075402f8032 0xebc34586650736) (w 0x43e986af08ca 0x1eda01bc0190f6e 0xdc3d2801906d6 0xbc3fa8087006f))) (q (q (w 0xa140b2815080d7 0x13b402182bb0522 0x94c09d82d30e9a 0x19441687a50646) (w 0x19c282868b06d6 0x1edc3fe83af00e6 0x21c35780438032 0x1e8406084c680eb)) (q (w 0x21629c80f30942 0x31c09f834f0719 0x34023804b01a2 0x9bc12e852f0296) (w 0x5d40608197098e 0x1b0c0428139023e 0x8c00c8001022e 0x3cc189806702d6)))) (q (q (q (w 0x9c02a853900e6 0x1edc035808700ea 0x3601785050032 0xe12013c20f02b1) (w 0xc2404482f9068e 0x95412688991052 0x20b4348862d0c6e 0xebc1cd8065115e)) (q (w 0x1a2c27c83d70116 0x1f4c3f48775081e 0xdac3d286af0002 0x11e00c87b70ffa) (w 0x2dc129809b0b1d 0x13b43ef404b83aa 0x10bc025874d00ab 0xaf43fe80470fbe))) (q (q (w 0x1abc1d780010fa6 0x1edc043836b0f4a 0x13a43a6404b8032 0x1edc3ef802700cb) (w 0x1e9400087d30032 0x21c1b5804b09ca 0x1edc017800d00d6 0x2bc032400d8032)) (q (w 0x20a404940278d5e 0x134123848f13ee 0x13b410687f50fbe 0x1ddc3a68113001e) (w 0x31c3578099015e 0xac449187fd04e2 0x643db87fb004e 0xdc007c067014e)))))) (q (q (q (q (q (w 0x1d342748042805f 0xbc3fa86af015e 0x643db8087001e 0x2a6c3bb402f801a) (w 0x2bc040874c806f 0x643db87fd0d5e 0x1bfc01f87d28087 0x1edc043802f041e)) (q (w 0x242402a403f8032 0x16b4286862d1052 0x10c27c803f0e9a 0x21c017800d0fea) (w 0x643db87fd075a 0x8340a18036807f 0xde1868149027a 0x17a43f584630155))) (q (q (w 0x120401540438bea 0x29ba015c13d04c6 0x1541eb840f0086 0x1c4015820d0242) (w 0xdc37a83a10672 0x1abc08280af0e9a 0x413887d3023a 0x1edc05387fb0562)) (q (w 0xe14069402b8032 0xd7c0238327065a 0x199435783d501ca 0x203431b85e10eea) (w 0x18b441481b113b6 0xeb427c85ad0a1a 0xac00c87b70ffa 0xbc006803f0962)))) (q (q (q (w 0x9c3db402b810e 0x36015800d0032 0x2682013c2310d15 0x17c407384b90722) (w 0xae20e81c3066a 0x75412980ad012d 0x1f4c357807d0fea 0x1ff43fd82b10002)) (q (w 0x21c00780190f6e 0x1f7c0268090801f 0xac43db874d09da 0x3c04380190ff6) (w 0x269a007c7f50ffa 0x2bc129805901b6 0x21a017c1d5041e 0xde00787fd0102))) (q (q (w 0x754057825300dd 0x41401b874d12ae 0x1dd43fe800f0b4e 0x1abc03e87b70fea) (w 0x1fec15880010fa6 0x17c2007c0870032 0x82c33285a30bc2 0x4bc1378121048e)) (q (w 0x20fc1c787f500ce 0x40c781950332 0x14d4274874d1312 0x13a01bc7fb0562) (w 0x169c4ab80b10bca 0x1d340ea80af006e 0x20fc345838f09d2 0xac400087d3001e))))) (q (q (q (q (w 0x3411287e90ff6 0x643db87f5010e 0x3401386af00fa 0x863fd8021001f) (w 0x94196807705f1 0x94c116802f134e 0x1abc3458665015e 0x10418387e90eea)) (q (w 0x34112800f0a7e 0x1ff41d687fb0562 0x83c0ea80190f6e 0x21c01080630042) (w 0x663fd800f0a7e 0x118c3ef83290e99 0x644c484e509d2 0x1fec1c187d30042))) (q (q (w 0x9c007800d044a 0x264081400d801a 0x2c00687c6801f 0x3600087cc8017) (w 0x2a00cc37d000d 0x53423040219002 0x96005821503aa 0x9e34680350cf9)) (q (w 0x1d42017c10d0f75 0x1eba01bc73f09ce 0x1aca01fc7e309ce 0x1eaa020c6a309ce) (w 0x15c3a740438412 0x7ac1ed85a8808f 0x12e31385590c3a 0x1363eb84e70f59)))) (q (q (q (w 0x1d0a027c0090e7d 0x1e43d840098012 0x494343852480ab 0x139c33e40578936) (w 0x106c32840598d1e 0x1602031c00b08ca 0x268c2d5401b8036 0x2a032c4f50af2)) (q (w 0x13943dd406b8032 0xdcc003406f89d6 0x1bc03ac00b00e3 0x1de1b9800a80df) (w 0x1c022c0450015 0x18b41be863a80f3 0x2c0038079115e 0x58c0be407980de))) (q (q (w 0x19f445e806301fa 0x13ac03381070f5a 0x13e403c82bd0002 0x84403a806f000e) (w 0x2a031c1d50016 0x1f62758079828e 0x3cc29f805f02d5 0x1dac24b813280bf)) (q (w 0x25b405f81450072 0x20a4351854304a6 0x187430d88d50bd2 0x5f420d84f30c4e) (w 0x1eb43d887b900be 0x42758067020e 0x844031807d057a 0xfe400383e503fa))))))))) (q (q (q (q (q (q (q (w 0x1d4005806f0a46 0x13ac276873e8073 0x4da01cc0750072 0x186c414861d1032) (w 0x2c01c880a80bf 0x18e405800a8073 0x4ba01cc4eb0071 0x14c40de824705d2)) (q (w 0x12fc233848d0976 0x16c1d383ab01e2 0x14d405c838f07aa 0x42419a80f90f72) (w 0x42c2dd865b01fa 0x12c449b86a30f56 0x184401d802f0cfa 0x156440c88990bc2))) (q (q (w 0x186c312862311aa 0xf5c27986270c3a 0x1ec401f804d0816 0x403380750f76) (w 0xf9410881d500f2 0x2a01fc00b0072 0x8d43dd405b9006 0x12a01fc03f00ea)) (q (w 0xf043b4846f0106 0x8c432884f302c2 0x1eb433e840b0d46 0x8440ea80790002) (w 0x1ebc3d8834d0016 0x1d401f84f90072 0x4e407180c68097 0x1ed40678073011e)))) (q (q (q (w 0x1a8c2a182ad0736 0x1e415e80670cfa 0xf94025873f0f56 0x1ebc3d8803f0a46) (w 0x6a025c03900ea 0x42c05f80690212 0x19f435185430b76 0x20a40d5803b0f56)) (q (w 0x188c46a85591132 0xf5c00e86270c36 0x1e400087ad0816 0x2c1f2821103aa) (w 0x1ebc3d8803f0a46 0x1d402587b90072 0x12d413c86008037 0x182c08983c70be2))) (q (q (w 0x31c4d9800f0bb6 0xf200ec335091e 0x177c2f085e90c22 0xe3c1ea85dd0bb6) (w 0xcd400e82e50ec2 0x13c35185430cb6 0x19c3d6840b0f56 0x11c03c82bd0002)) (q (w 0x1ebc02587b90036 0xfc29180750f62 0x6e03180390016 0x2c20580b50cf5) (w 0xe4248800a803b 0x484028401d803a 0x94c07d88c902fa 0x844279862711aa))))) (q (q (q (q (w 0x19c00d82bd0016 0x6c00b800a8077 0x2c01d823b002f 0xf600b81228077) (w 0xee00580390076 0x1ec49685110155 0x87c11082eb0646 0xe3c10c838907aa)) (q (w 0xd4c4de8355011a 0x81405380610062 0x7541088253076a 0x6c400802d001e) (w 0x6434f402d8016 0x23542f0803b005a 0x84427986270c4a 0x36400e40198016))) (q (q (w 0x31c46280a7134e 0x1674047888f06f2 0x48407e88c910a6 0x5f4079802302d6) (w 0x75400582110822 0x94c03382bd080e 0x2c01c803d076a 0x133c0da8022803b)) (q (w 0x11fc23c80f30a7e 0x19c00e86b108f6 0x2c00d84e70072 0x54c22d401d880e) (w 0x2c00c801d1002 0x3cc25440198072 0xed4090882d0046 0x101c0ea8253108e)))) (q (q (q (w 0xe4108805f09e6 0x4350401d8016 0x13cc033801d08f6 0xe4108805f06f2) (w 0x274088401d8016 0x200402282310d3e 0x6427c837d003a 0xd1200cc00b0422)) (q (w 0x5c005801b09ce 0x6c27381190032 0x5e00380190016 0xde439e834300a5) (w 0x2c00d801700ce 0x1d0400580170052 0x5e00d84ef002e 0x9d428082270439))) (q (q (w 0x49c102810f0152 0x18741f281d504a6 0x854279862711aa 0x31a00cc00b002e) (w 0x174000801b814a 0x2cc352401d8176 0x5c02187bf0e82 0xa600c86828047)) (q (w 0x1aa43f1802d8e8a 0x1a9c00c86808073 0x9fc1d2819d0012 0x5c1a98355070e) (w 0x2c2738349057a 0x205c00c80248013 0x189c2ac88d5002e 0x2ac2012c61b1052)))))) (q (q (q (q (q (w 0x280c23180bd132e 0x19cc08287eb115e 0x5c10a83e50e86 0x1a9a01dc00b09ce) (w 0x23c01d807f004a 0x20642f485590012 0x189c46a80230c3a 0x740ff803306b6)) (q (w 0x186c44c882900ae 0x139c00b821509e6 0xacc05d8369074e 0x2ec02e801b0016) (w 0x1fc01b40098962 0x189c1ad8009009a 0x186c44c861d0bd2 0x2c00b821509e6))) (q (q (w 0xe9c0ff8039003a 0x20a415980bb06d2 0x5c10a84f30c36 0x1d0a004c00b09ce) (w 0x6e00b819d09ea 0x53c00d802d0d51 0x9fc3308353011e 0xb4416789cf062e)) (q (w 0x74004817d026a 0xacc1b483a703fe 0x13c400280bb00ba 0x20a430e85e9057a) (w 0x85427384f30c36 0x8ea002c00b002e 0x189c46a846104a6 0x2c00b821509e6)))) (q (q (q (w 0x26005800104e6 0x118403f82530d4d 0x23540058017042a 0x226430e85e90c4e) (w 0x3c1aa401b8c36 0x67413f83790e7a 0x17a4004801b0e86 0x5c10a84f30c3a)) (q (w 0x235403240098016 0x13cc30d88990c4e 0x123c0058017042a 0x3fc0c388c4803b) (w 0x10401b80030252 0x15ec1ad80090fe2 0x139c27986270ab2 0x260058017042a))) (q (q (w 0x1d14012c7d90051 0x1400486a90fc6 0x189c46a835b0046 0x5c10a84e709e6) (w 0x1efa002c4eb0016 0x13bc00240098246 0x10840068008800b 0x2c00b80050832)) (q (w 0x454496400589d6 0x4404f800f0062 0x8542bc801b014e 0x235400584e7002e) (w 0x1429f858b0c4e 0x2401286a88013 0x2c00b821509e6 0x2400280208013))))) (q (q (q (q (w 0x23541ad80bd0046 0x85427384f30c4e 0x16ea004c00b002e 0x49c001824f01fe) (w 0x1f8c23080590082 0xd6c1f280090fe2 0x13cc313855911aa 0x2c00b821509ce)) (q (w 0x17c279400983aa 0x8c0058017042a 0x13cc31388d506b6 0x240058017042a) (w 0x1f8c0018040801b 0x2400f800d0fe2 0x13cc313855906b6 0x2c00b821509ce))) (q (q (w 0x118400e88f08007 0x854279862711aa 0x1aa2004c00b002e 0x8c06580090052) (w 0x189c46a800506b6 0x85427986230c22 0xe001800b002e 0x1e541ad837d0085)) (q (w 0xc002800b09ce 0x14035873a8007 0x40427784eb0006 0xe00280170016) (w 0x2c35180350d61 0x6401340058006 0x26005800300aa 0x1dc006c22b0f75)))) (q (q (q (w 0x2c00b80030012 0xc0058047000a 0x9443d64009800e 0x46001800b001f) (w 0x440058013002d 0x20a40018817005e 0x5c10a84f30c36 0x1dc00186a30016)) (q (w 0xc02d8009000e 0x24001880a8013 0xdf402740098016 0xc3dc800903fa) (w 0xbc003800b0a46 0x12cc02440118006 0x160448485250ae6 0x1bb42be862b09aa))) (q (q (w 0x15642bd800903fa 0x20a430e85e90c4e 0x2c10a84f30c36 0x332004c017020a) (w 0xac0e1806d01ba 0x954004865b0be2 0xf9405f83b5028a 0x18742f486270f62)) (q (w 0x18942f0861b1052 0x85427986230c22 0xc0058017020a 0x4132867d000a) (w 0xc00387b902ba 0x5c008800d0016 0x202400187970016 0x19f2002c00b0006))))))) (q (q (w 0xa9c45740098006 0x2c00b8215005e 0xc3d58009000a 0x3437f800e801b) (w 0x2c00b82150f56 0x1400482310006 0x1e5c04a815e801b 0x140048231001a)) (q (w 0xc0058017042a 0x1eb2002c00b00e2 0x10a400187830002 0x5c00580050842) (w 0x202c003800b06e6 0xa800b0006 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h44 h58 h59 h64 h76 h80 h92 h96 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1349,(R Z2618 u59 59),Z3816⟩,⟨(R u1 Z414 1),Z1724,Z2794,(R Z3953 u78 78)⟩,⟨Z896,(R u101 Z1937 101),(R u57 Z3118 57),Z4022⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2278 37),Z3521,Z4103⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1487 85),Z2662,Z3861⟩,⟨(R u76 Z501 76),Z1771,Z2837,(R Z3970 u79 79)⟩,⟨Z936,(R u101 Z1999 101),(R Z3210 u122 122),Z4039⟩,⟨Z1129,Z2372,Z3577,Z4119⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1541 96),Z2687,Z3883⟩,⟨(R u80 (R u76 Z592 76) 80),Z1822,Z2900,Z3989⟩,⟨Z972,(R u57 Z2067 57),(R u96 Z3308 96),(R Z4056 u112 112)⟩,⟨Z1198,Z2402,Z3665,(R Z4135 u112 112)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1605 u79 79),(R u101 (R u85 Z2742 85) 101),(R Z3913 u72 72)⟩,⟨(R Z695 u16 16),(R u101 Z1894 101),(R u123 (R u121 Z3028 121) 123),Z4005⟩,⟨Z1031,(R u44 Z2175 44),Z3454,(R Z4086 u112 112)⟩,⟨Z1289,(R Z2563 u58 58),Z3762,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1366 u59 59),Z2648,Z3825⟩,⟨(R u65 Z437 65),Z1734,Z2803,(R Z3957 u78 78)⟩,⟨Z901,(R u37 Z1959 37),(R (R Z3179 u58 58) u64 64),Z4026⟩,⟨(R u21 Z1080 21),(R u101 Z2311 101),Z3534,Z4107⟩⟩,⟨⟨(R u65 Z65 65),Z1507,Z2667,Z3866⟩,⟨Z524,Z1787,Z2842,(R Z3974 u79 79)⟩,⟨Z945,Z2021,(R (R Z3234 u59 59) u64 64),Z4043⟩,⟨(R u21 Z1140 21),Z2385,Z3591,Z4123⟩⟩,⟨⟨(R u65 Z129 65),Z1565,Z2691,(R (R Z3897 u72 72) u79 79)⟩,⟨Z618,Z1860,Z2908,Z3993⟩,⟨Z985,(R u57 Z2083 57),Z3322,Z4060⟩,⟨Z1215,(R (R Z2430 u79 79) u112 112),Z3689,(R Z4139 u112 112)⟩⟩,⟨⟨(R Z190 u72 72),(R u96 (R u80 Z1646 80) 96),Z2766,(R (R Z3940 u78 78) u79 79)⟩,⟨(R Z747 u16 16),(R u101 Z1901 101),(R u123 (R u121 Z3038 121) 123),Z4009⟩,⟨(R Z1040 u92 92),(R (R Z2218 u105 105) u108 108),Z3465,Z4090⟩,⟨Z1302,Z2579,Z3776,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1398,Z2652,Z3829⟩,⟨Z465,Z1753,Z2812,(R Z3961 u79 79)⟩,⟨Z923,(R u37 Z1969 37),Z3198,Z4030⟩,⟨Z1102,Z2333,Z3564,Z4111⟩⟩,⟨⟨Z87,Z1519,Z2679,Z3875⟩,⟨Z532,Z1799,Z2859,(R Z3979 u79 79)⟩,⟨Z957,Z2029,(R Z3261 u125 125),Z4047⟩,⟨(R u21 Z1144 21),Z2390,Z3635,Z4127⟩⟩,⟨⟨Z147,Z1571,Z2696,(R Z3901 u72 72)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R Z1869 u108 108),(R u57 Z2923 57),Z3997⟩,⟨Z1011,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3328,Z4064⟩,⟨(R u96 Z1226 96),Z2437,Z3721,Z4144⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z1659,Z2771,(R Z3944 u78 78)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),Z3052,Z4013⟩,⟨(R u85 Z1060 85),(R u44 Z2228 44),Z3500,Z4095⟩,⟨(R Z1313 u58 58),(R (R Z2588 u113 113) u122 122),Z3783,Z4160⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1449 21),Z2656,Z3854⟩,⟨(R u76 Z489 76),Z1758,Z2823,(R Z3965 u79 79)⟩,⟨Z930,(R u101 Z1987 101),(R (R Z3205 u122 122) u125 125),Z4034⟩,⟨(R u85 Z1109 85),Z2344,Z3570,(R Z4115 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1530 96),Z2683,Z3879⟩,⟨(R u76 Z546 76),Z1814,(R Z2884 u64 64),Z3983⟩,⟨Z968,Z2043,(R u96 Z3299 96),Z4052⟩,⟨(R u85 Z1168 85),Z2395,Z3645,Z4131⟩⟩,⟨⟨Z160,(R u96 Z1583 96),(R u37 (R u21 Z2716 21) 37),(R Z3907 u72 72)⟩,⟨Z677,(R u101 Z1889 101),(R u57 Z2928 57),Z4001⟩,⟨Z1016,(R (R Z2169 u108 108) u122 122),Z3339,Z4082⟩,⟨(R u57 Z1245 57),Z2541,Z3756,Z4148⟩⟩,⟨⟨Z309,(R u37 (R u1 Z1678 1) 37),Z2790,(R Z3949 u78 78)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),(R u57 Z3106 57),Z4017⟩,⟨(R u85 Z1065 85),(R u44 Z2235 44),Z3512,Z4099⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2594,Z3789,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1363 u59 59),(R Z2619 u59 59),Z3817⟩,⟨(R u1 Z415 1),Z1726,Z2796,(R Z3954 u78 78)⟩,⟨Z897,(R u101 Z1939 101),(R u57 Z3124 57),Z4023⟩,⟨Z1076,(R u37 Z2287 37),Z3522,Z4104⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1496 u89 89) u125 125),Z2663,Z3862⟩,⟨Z505,Z1773,Z2838,(R Z3971 u79 79)⟩,⟨Z941,Z2011,Z3211,Z4040⟩,⟨(R u21 Z1130 21),(R (R Z2377 u78 78) u112 112),Z3578,Z4120⟩⟩,⟨⟨(R u65 Z118 65),Z1544,Z2688,Z3884⟩,⟨(R u80 (R u76 Z596 76) 80),Z1845,Z2901,Z3990⟩,⟨Z979,(R u57 Z2070 57),Z3317,Z4057⟩,⟨Z1201,Z2406,Z3666,(R Z4136 u112 112)⟩⟩,⟨⟨(R u76 Z182 76),(R u96 (R u80 Z1635 80) 96),Z2753,(R Z3914 u72 72)⟩,⟨(R Z697 u16 16),(R u101 Z1895 101),(R u123 (R u121 Z3029 121) 123),Z4006⟩,⟨(R Z1036 u92 92),(R u44 Z2179 44),Z3456,Z4087⟩,⟨Z1290,(R Z2565 u58 58),Z3763,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1367 u59 59),Z2649,Z3826⟩,⟨(R u65 Z443 65),Z1749,Z2804,(R Z3958 u78 78)⟩,⟨Z903,(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64),Z4027⟩,⟨(R u21 Z1081 21),(R u101 Z2317 101),Z3540,Z4108⟩⟩,⟨⟨(R u65 Z69 65),Z1510,Z2675,Z3868⟩,⟨Z528,Z1796,Z2850,(R Z3976 u79 79)⟩,⟨Z946,Z2025,(R (R Z3236 u59 59) u64 64),Z4044⟩,⟨(R u21 Z1141 21),Z2386,Z3602,(R Z4124 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1566,Z2692,(R Z3898 u72 72)⟩,⟨Z619,(R Z1865 u108 108),Z2909,Z3994⟩,⟨Z988,Z2086,Z3323,Z4061⟩,⟨(R u96 Z1217 96),(R (R Z2431 u79 79) u112 112),Z3703,(R Z4140 u112 112)⟩⟩,⟨⟨Z258,(R u96 (R u80 Z1648 80) 96),Z2767,(R Z3941 u78 78)⟩,⟨(R Z748 u16 16),(R u101 (R Z1904 u69 69) 101),(R u123 (R u121 Z3039 121) 123),Z4010⟩,⟨(R Z1041 u92 92),(R u44 Z2224 44),Z3467,Z4091⟩,⟨(R Z1310 u58 58),Z2580,Z3778,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1403,Z2653,Z3830⟩,⟨Z476,Z1754,Z2813,(R Z3962 u79 79)⟩,⟨Z924,(R u37 Z1970 37),Z3199,Z4031⟩,⟨(R u85 Z1103 85),Z2341,Z3566,Z4112⟩⟩,⟨⟨Z88,Z1520,Z2680,Z3876⟩,⟨(R Z534 u12 12),Z1800,Z2863,(R Z3980 u79 79)⟩,⟨Z959,Z2030,Z3292,Z4048⟩,⟨Z1154,Z2391,Z3639,Z4128⟩⟩,⟨⟨Z151,Z1572,Z2697,(R Z3902 u72 72)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R Z1870 u108 108),(R u57 Z2924 57),Z3998⟩,⟨Z1013,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3331,Z4079⟩,⟨(R Z1231 u72 72),(R u44 Z2446 44),Z3733,Z4145⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R u37 (R u1 Z1666 1) 37),Z2776,(R Z3945 u78 78)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1909 37),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4014⟩,⟨(R u85 Z1061 85),(R u44 Z2229 44),Z3501,Z4096⟩,⟨(R Z1314 u58 58),(R (R Z2589 u113 113) u122 122),Z3784,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1455 21),Z2658,Z3858⟩,⟨Z495,Z1761,Z2824,(R Z3967 u79 79)⟩,⟨Z932,(R u101 Z1988 101),(R (R Z3206 u122 122) u125 125),Z4036⟩,⟨(R u85 Z1111 85),Z2345,Z3572,Z4116⟩⟩,⟨⟨(R u1 Z103 1),Z1533,Z2684,Z3880⟩,⟨(R u76 Z547 76),Z1817,(R Z2885 u64 64),Z3984⟩,⟨Z969,Z2049,Z3301,Z4053⟩,⟨Z1180,Z2398,Z3651,Z4132⟩⟩,⟨⟨(R u76 Z175 76),(R u96 Z1584 96),(R u37 (R u21 Z2719 21) 37),(R Z3908 u72 72)⟩,⟨Z681,(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4002⟩,⟨Z1018,Z2170,Z3341,Z4083⟩,⟨(R u57 Z1248 57),Z2548,Z3758,Z4149⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),(R u101 (R u65 Z1692 65) 101),Z2791,(R Z3950 u78 78)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),(R u57 Z3111 57),Z4018⟩,⟨(R u85 Z1066 85),(R u44 Z2237 44),Z3515,Z4100⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2610,Z3791,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1364 u59 59),(R Z2643 u113 113),Z3820⟩,⟨(R u1 Z420 1),Z1728,Z2797,(R Z3955 u78 78)⟩,⟨Z898,(R u101 Z1941 101),Z3158,Z4024⟩,⟨(R u21 Z1077 21),Z2299,Z3524,(R Z4105 u112 112)⟩⟩,⟨⟨(R u65 Z63 65),Z1500,Z2664,Z3863⟩,⟨(R Z510 u78 78),Z1782,Z2840,(R (R Z3972 u79 79) u112 112)⟩,⟨Z943,Z2019,(R (R Z3232 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨(R u21 Z1131 21),(R (R Z2379 u78 78) u112 112),Z3579,Z4121⟩⟩,⟨⟨(R u65 Z125 65),(R Z1551 u78 78),Z2689,Z3885⟩,⟨(R u80 (R u76 Z602 76) 80),Z1856,Z2906,Z3991⟩,⟨Z982,(R u57 Z2074 57),Z3318,Z4058⟩,⟨(R Z1206 u32 32),Z2420,Z3668,(R Z4137 u112 112)⟩⟩,⟨⟨Z183,(R u96 (R u80 Z1640 80) 96),Z2764,(R Z3915 u72 72)⟩,⟨Z736,(R u101 Z1896 101),(R u123 (R u121 Z3036 121) 123),Z4007⟩,⟨(R Z1037 u92 92),(R Z2196 u59 59),Z3458,Z4088⟩,⟨Z1294,(R Z2566 u58 58),Z3764,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1388 u89 89) u92 92),Z2650,Z3827⟩,⟨(R (R Z455 u89 89) u105 105),Z1750,Z2806,(R Z3959 u78 78)⟩,⟨Z906,(R u37 Z1961 37),(R (R Z3181 u58 58) u64 64),Z4028⟩,⟨(R u21 Z1083 21),(R (R Z2325 u105 105) u125 125),Z3545,Z4109⟩⟩,⟨⟨(R u65 Z70 65),Z1517,Z2676,Z3873⟩,⟨Z529,Z1797,Z2852,(R Z3977 u79 79)⟩,⟨Z954,Z2026,(R Z3237 u59 59),Z4045⟩,⟨(R u21 Z1142 21),Z2388,Z3620,Z4125⟩⟩,⟨⟨Z139,Z1569,Z2693,(R Z3899 u72 72)⟩,⟨Z621,(R Z1866 u108 108),Z2910,Z3995⟩,⟨Z989,Z2117,Z3325,Z4062⟩,⟨(R u96 Z1219 96),(R (R Z2432 u79 79) u112 112),Z3716,Z4141⟩⟩,⟨⟨Z261,(R u96 (R u80 Z1652 80) 96),Z2768,(R Z3942 u78 78)⟩,⟨(R Z749 u16 16),(R u37 Z1906 37),(R u123 (R u121 Z3040 121) 123),Z4011⟩,⟨(R u21 Z1049 21),(R u44 Z2225 44),Z3488,Z4092⟩,⟨(R Z1311 u58 58),Z2583,Z3780,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1409,Z2654,Z3835⟩,⟨Z478,Z1755,Z2814,(R Z3963 u79 79)⟩,⟨Z925,(R u101 Z1985 101),Z3200,Z4032⟩,⟨(R u85 Z1106 85),Z2342,Z3568,Z4113⟩⟩,⟨⟨(R u1 Z91 1),(R Z1524 u32 32),Z2681,Z3877⟩,⟨(R u76 Z541 76),Z1801,(R Z2880 u64 64),Z3981⟩,⟨Z962,Z2031,(R u96 Z3294 96),Z4049⟩,⟨(R u85 Z1156 85),Z2392,Z3641,Z4129⟩⟩,⟨⟨Z153,Z1573,Z2700,(R Z3905 u72 72)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u37 Z1878 37),(R u57 Z2925 57),(R Z3999 u112 112)⟩,⟨Z1014,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3335,Z4080⟩,⟨(R u57 Z1239 57),(R (R Z2459 u16 16) u64 64),Z3739,Z4146⟩⟩,⟨⟨Z305,(R u37 (R u1 Z1672 1) 37),Z2777,(R Z3947 u78 78)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),(R u123 Z3083 123),Z4015⟩,⟨(R u85 Z1062 85),(R u44 Z2231 44),Z3508,Z4097⟩,⟨(R (R Z1335 u89 89) u92 92),(R (R Z2591 u113 113) u122 122),Z3786,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1470,Z2660,Z3859⟩,⟨(R u76 Z499 76),Z1763,Z2829,(R Z3968 u79 79)⟩,⟨Z933,(R u101 Z1996 101),(R (R Z3207 u122 122) u125 125),Z4037⟩,⟨(R u85 Z1112 85),Z2348,Z3574,Z4117⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1537 96),Z2685,Z3881⟩,⟨(R u76 Z548 76),Z1818,Z2888,Z3985⟩,⟨Z970,(R (R Z2059 u72 72) u112 112),(R u96 Z3303 96),Z4054⟩,⟨Z1182,Z2399,Z3661,(R Z4133 u112 112)⟩⟩,⟨⟨(R u76 Z176 76),(R u96 Z1586 96),(R u37 (R u21 Z2720 21) 37),(R (R Z3909 u72 72) u112 112)⟩,⟨Z690,(R u101 Z1891 101),(R u123 (R u121 Z3026 121) 123),Z4003⟩,⟨Z1019,(R u44 Z2172 44),Z3427,Z4084⟩,⟨(R u57 Z1251 57),Z2560,Z3759,Z4150⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),(R u101 (R u65 Z1698 65) 101),Z2792,(R Z3951 u78 78)⟩,⟨Z883,(R u101 Z1934 101),(R u57 Z3112 57),Z4020⟩,⟨(R u85 Z1068 85),(R u44 Z2240 44),Z3517,Z4101⟩,⟨Z1341,(R Z2615 u59 59),Z3792,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1365 u59 59),Z2647,Z3823⟩,⟨(R u65 Z434 65),Z1732,Z2802,(R Z3956 u78 78)⟩,⟨Z899,Z1958,Z3178,(R Z4025 u112 112)⟩,⟨(R u21 Z1078 21),(R u101 Z2304 101),Z3525,Z4106⟩⟩,⟨⟨(R u65 Z64 65),Z1506,Z2665,Z3864⟩,⟨Z512,Z1785,Z2841,(R Z3973 u79 79)⟩,⟨Z944,Z2020,(R (R Z3233 u59 59) u64 64),Z4042⟩,⟨(R u21 Z1133 21),Z2382,Z3589,Z4122⟩⟩,⟨⟨(R u65 Z128 65),Z1553,Z2690,Z3886⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1857,Z2907,Z3992⟩,⟨Z984,(R u57 Z2076 57),Z3321,Z4059⟩,⟨(R u96 Z1213 96),Z2425,Z3670,(R Z4138 u112 112)⟩⟩,⟨⟨(R u76 Z187 76),(R u96 (R u80 Z1642 80) 96),Z2765,(R Z3917 u72 72)⟩,⟨Z743,(R u101 Z1898 101),(R u123 (R u121 Z3037 121) 123),Z4008⟩,⟨(R Z1039 u92 92),(R u123 Z2213 123),Z3460,Z4089⟩,⟨Z1299,(R Z2567 u58 58),Z3775,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1396,Z2651,Z3828⟩,⟨Z459,Z1752,Z2811,(R Z3960 u78 78)⟩,⟨Z920,(R u37 Z1962 37),(R (R Z3184 u58 58) u64 64),Z4029⟩,⟨(R u21 Z1085 21),Z2329,Z3563,Z4110⟩⟩,⟨⟨(R u65 Z71 65),Z1518,Z2678,Z3874⟩,⟨Z531,Z1798,Z2858,(R Z3978 u79 79)⟩,⟨Z956,Z2028,Z3257,Z4046⟩,⟨(R u21 Z1143 21),Z2389,Z3632,Z4126⟩⟩,⟨⟨Z141,Z1570,Z2695,(R Z3900 u72 72)⟩,⟨Z622,(R Z1868 u108 108),Z2911,Z3996⟩,⟨Z990,Z2161,Z3327,Z4063⟩,⟨(R u96 Z1223 96),(R (R Z2433 u79 79) u112 112),Z3719,Z4143⟩⟩,⟨⟨Z262,(R u96 (R Z1654 u92 92) 96),Z2770,(R Z3943 u78 78)⟩,⟨Z830,(R u37 Z1907 37),(R u123 (R u121 Z3041 121) 123),Z4012⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2226 44),Z3491,Z4094⟩,⟨(R Z1312 u58 58),Z2586,Z3782,Z4159⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1447,Z2655,Z3841⟩,⟨(R u76 Z488 76),Z1757,Z2815,(R Z3964 u79 79)⟩,⟨Z929,(R u101 Z1986 101),Z3204,Z4033⟩,⟨(R u85 Z1107 85),Z2343,Z3569,Z4114⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1527 96),Z2682,Z3878⟩,⟨(R u76 Z542 76),Z1809,(R Z2881 u64 64),Z3982⟩,⟨Z967,Z2034,(R u96 Z3297 96),Z4051⟩,⟨(R u85 Z1166 85),Z2394,Z3644,Z4130⟩⟩,⟨⟨Z157,(R u96 Z1580 96),(R u37 (R u21 Z2710 21) 37),(R Z3906 u72 72)⟩,⟨Z676,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),(R Z4000 u112 112)⟩,⟨Z1015,(R (R Z2168 u105 105) u122 122),Z3337,Z4081⟩,⟨(R u57 Z1242 57),(R u57 Z2490 57),Z3752,Z4147⟩⟩,⟨⟨Z308,(R u37 (R u1 Z1677 1) 37),Z2778,(R Z3948 u78 78)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4016⟩,⟨(R u85 Z1064 85),(R u44 Z2234 44),Z3509,Z4098⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2592 u113 113) u122 122),Z3787,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1481 85),Z2661,Z3860⟩,⟨(R u76 Z500 76),Z1765,Z2830,(R Z3969 u79 79)⟩,⟨Z934,(R u101 Z1998 101),(R (R Z3209 u122 122) u125 125),Z4038⟩,⟨Z1128,Z2361,Z3575,Z4118⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1539 96),Z2686,Z3882⟩,⟨(R Z564 u79 79),(R u44 Z1820 44),Z2893,Z3986⟩,⟨Z971,(R (R Z2061 u72 72) u112 112),(R u96 Z3305 96),Z4055⟩,⟨Z1189,Z2401,Z3663,(R Z4134 u112 112)⟩⟩,⟨⟨Z177,(R u96 Z1588 96),(R u101 (R u85 Z2736 85) 101),(R Z3911 u72 72)⟩,⟨(R Z694 u16 16),(R u101 Z1892 101),(R u123 (R u121 Z3027 121) 123),Z4004⟩,⟨Z1028,(R u44 Z2174 44),Z3451,(R Z4085 u112 112)⟩,⟨Z1288,(R Z2562 u58 58),Z3761,Z4151⟩⟩,⟨⟨(R u1 Z408 1),Z1712,Z2793,(R (R Z3952 u78 78) u112 112)⟩,⟨Z894,(R u101 Z1936 101),(R u57 Z3117 57),Z4021⟩,⟨(R u85 Z1069 85),Z2276,Z3519,Z4102⟩,⟨Z1346,(R Z2616 u59 59),Z3810,Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
