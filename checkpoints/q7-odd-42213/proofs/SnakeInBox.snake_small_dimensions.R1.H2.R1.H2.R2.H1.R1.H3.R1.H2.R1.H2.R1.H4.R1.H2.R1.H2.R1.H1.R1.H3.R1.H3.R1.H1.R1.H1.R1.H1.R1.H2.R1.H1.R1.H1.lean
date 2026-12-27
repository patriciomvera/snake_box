import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532079) (lf 123709085573321) (lf 132507192107185)) (node (node (lf 918828892453707908) (lf 15033172035) (lf 918828892453707908) (lf 918828892453707908)) (lf 103366241173652) (lf 14967070875) (lf 2089087)) (node (node (lf 100615985488007) (lf 16108052592) (lf 100615985488007) (lf 100615985488007)) (lf 12819325087) (lf 12986944728738600452128) (lf 3375433)) (node (lf 1351717) (lf 99135164195684672269221896) (lf 136905372803301) (lf 9664225296))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 8855446076609906966672) (lf 1859795)) (node (node (lf 936845489248256136) (lf 116561655005256) (lf 936845489248256136) (lf 936845489248256136)) (lf 1107989974220161190) (lf 121510733455517) (lf 3252619)) (node (lf 10404369013426501156891) (lf 12752224432) (lf 1062977070778040484) (lf 3473751)) (node (lf 8412490009117514285188) (lf 1679555) (lf 893035) (lf 98966515908636))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 1761367) (lf 16712130775)) (node (node (lf 12147925139) (lf 15772319828) (lf 12147925139) (lf 12147925139)) (lf 16845889723) (lf 69825498701915) (lf 3522847)) (node (lf 103914386186389) (lf 97926681115943859833552900) (lf 9076870068535266164902) (lf 3342701)) (node (lf 100617059360903) (lf 14027432077) (lf 139104127590605) (lf 92369580261406))) (node (node (node (lf 13490004101) (lf 116560447045686) (lf 13490004101) (lf 13490004101)) (lf 132503030800529) (lf 53332287348821) (lf 16980599003)) (node (node (lf 47830836371475) (lf 131956428636256) (lf 47830836371475) (lf 47830836371475)) (lf 12685058221) (lf 140202833862815) (lf 3391797)) (node (lf 999886538786652302) (lf 47833655336967) (lf 66527500738601) (lf 3219847)) (node (lf 89464347826477860678565896) (lf 14966972615) (lf 140203907735727) (lf 11275624488)))) (node (node (node (node (lf 1597573) (lf 1925155) (lf 1597573) (lf 1597573)) (lf 1053944579064430754) (lf 123709085573265) (lf 1085498367919587504)) (node (node (lf 113809185431687) (lf 15435874371) (lf 113809185431687) (lf 113809185431687)) (lf 1499191) (lf 1810525) (lf 1720444884026638398)) (node (node (lf 7896026205551422750854) (lf 17047576702) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 17114325175) (lf 123709958095056) (lf 3490121)) (node (lf 55528894275589) (lf 99135754527527676485861384) (lf 136904835899561) (lf 117657408552976))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 14698602707) (lf 1024121)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (lf 9076653868811560468630) (lf 123709890928797) (lf 3449251)) (node (lf 102815008776339) (lf 1540272) (lf 1892455) (lf 3375457)) (node (lf 30239724216359) (lf 1794255) (lf 1925347) (lf 109961632350236))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 62125695639569) (lf 1540282755513507862) (lf 17114783927)) (node (node (lf 10537312389) (lf 139652204838996) (lf 10537312389) (lf 10537312389)) (lf 1548349) (lf 69825498701903) (lf 3375401)) (node (lf 846763051944411276) (lf 125908377215173) (lf 66527500755045) (lf 3375473)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 9298226494919463764140) (lf 13087522846))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 12550840499) (lf 66526963769431) (lf 16846119099)) (node (node (lf 47832446984199) (lf 126459138850916) (lf 47832446984199) (lf 47832446984199)) (lf 16980091053) (lf 140202699579599) (lf 3424567)) (node (lf 8191210140077751713934) (lf 127008023060679) (lf 62129453998121) (lf 3383707)) (node (lf 128104447385737) (lf 14966972559) (lf 131407143362735) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16643981347) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 132506252353741) (lf 1085497268139327664)) (node (node (lf 113810124955783) (lf 16107044931) (lf 113810124955783) (lf 113810124955783)) (lf 1396149973103861782) (lf 53332555767837) (lf 1148555360443678910)) (node (node (lf 1228948) (lf 138555109113976) (lf 1228948) (lf 1228948)) (lf 140200551866551) (lf 15101296848) (lf 3293515)) (node (lf 125905692598437) (lf 128107132035209) (lf 132506789159081) (lf 15771762704))) (node (node (node (lf 1105927) (lf 11275165736) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 121510330785941) (lf 1024101)) (node (node (lf 12013723795) (lf 136352864600136) (lf 12013723795) (lf 12013723795)) (lf 66524279119913) (lf 121510330736797) (lf 3383707)) (node (lf 981886983952621714) (lf 1614019) (lf 13208364209916567142438) (lf 3490145)) (node (lf 56628540137479) (lf 1053962173398220994) (lf 62129722662957) (lf 126454307012636))) (node (node (node (lf 9731907719) (lf 15772057652) (lf 9731907719) (lf 9731907719)) (lf 11879702673) (lf 135804653068487) (lf 2039929)) (node (node (lf 14295408773) (lf 15772336214) (lf 14295408773) (lf 14295408773)) (lf 68723570810925) (lf 69825364418591) (lf 3506473)) (node (lf 1302559) (lf 125907840311429) (lf 62129454243881) (lf 3506545)) (node (lf 1384489) (lf 1695823) (lf 69826572574799) (lf 123155906297886))) (node (node (node (lf 24740957921293) (lf 138550679928886) (lf 24740957921293) (lf 24740957921293)) (lf 12550824083) (lf 66526426865737) (lf 1711436585126035516)) (node (node (lf 10671546503) (lf 138553766936676) (lf 10671546503) (lf 10671546503)) (lf 139100905906333) (lf 9371954918371161194702) (lf 3391803)) (node (lf 53328528777233) (lf 118211393151111) (lf 128108608659657) (lf 3539327)) (node (lf 1044928033423917192) (lf 62127843434569) (lf 9372022478413690945710) (lf 13422362659)))) (node (node (node (node (lf 4630618117) (lf 17046683683) (lf 4630618117) (lf 4630618117)) (lf 15906250925) (lf 123709085524113) (lf 2023603)) (node (node (lf 82209907429036952849072136) (lf 16912449603) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 105015642742935) (lf 68725718556701) (lf 9408965512754617893054)) (node (lf 1269787) (lf 140200551768223) (lf 130307766132901) (lf 3391829)) (node (lf 99517413499013) (lf 1044949476249747592) (lf 8855486620552901755048) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 138549740404776) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 120960574963860) (lf 827445)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819341499) (lf 9298167940976811278492) (lf 3522835)) (node (lf 51131384602653) (lf 1613893) (lf 9076870068535266394310) (lf 3424615)) (node (lf 127005338443943) (lf 7315628109) (lf 132507057823949) (lf 138548935098396))) (node (node (node (lf 13490004103) (lf 139650057355316) (lf 13490004103) (lf 13490004103)) (lf 11879686289) (lf 1108007568553951382) (lf 2040054)) (node (node (lf 117110136348821) (lf 139652339056726) (lf 117110136348821) (lf 117110136348821)) (lf 12685107357) (lf 123710025162959) (lf 3260715)) (node (lf 122606218076311) (lf 8412670172895966150788) (lf 66528037642341) (lf 3449251)) (node (lf 89464347826477860678582308) (lf 14027448519) (lf 140203907735783) (lf 136350046027806))) (node (node (node (lf 95118293082253) (lf 14227767363) (lf 95118293082253) (lf 95118293082253)) (lf 103915996995749) (lf 16846135515) (lf 139105000063164)) (node (node (lf 14429642887) (lf 131956831289446) (lf 14429642887) (lf 14429642887)) (lf 69823216672815) (lf 1843297) (lf 3547567)) (node (lf 1351843) (lf 8486430125394151096454) (lf 132506789404841) (lf 10939924496)) (node (lf 1433773) (lf 62128917192777) (lf 111225344864161882050265136) (lf 14362001443))))) (node (node (node (node (node (lf 1106053) (lf 15302156388) (lf 1106053) (lf 1106053)) (lf 1925295) (lf 132505178595529) (lf 132507057856721)) (node (node (lf 9961593105864873598982) (lf 15033983072) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 99517749035156) (lf 14698569883) (lf 210015244632158)) (node (node (lf 118208171532423) (lf 16643981419) (lf 118208171532423) (lf 118208171532423)) (lf 17114325179) (lf 12986944728738332016672) (lf 3408201)) (node (lf 29140078370853) (lf 99135754491495030974873608) (lf 132506789388489) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 14430150867) (lf 1859763)) (node (node (lf 936845489248239752) (lf 117661166649416) (lf 936845489248239752) (lf 936845489248239752)) (lf 1107989974220161174) (lf 139103053766813) (lf 3293443)) (node (lf 87421711769747) (lf 1556668) (lf 1044961022799544484) (lf 3490135)) (node (lf 8412526037914533249156) (lf 1794253) (lf 909419) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 52232775721031) (lf 16712130743)) (node (node (lf 14295408787) (lf 131955623329876) (lf 14295408787) (lf 14295408787)) (lf 12550824091) (lf 53332690001999) (lf 3178789)) (node (lf 121506572230805) (lf 117111747322053) (lf 9076870067985174806694) (lf 3211631)) (node (lf 127005875364007) (lf 14832738501) (lf 139104127590573) (lf 98966650126366))) (node (node (node (lf 110512261111941) (lf 117659958689846) (lf 110512261111941) (lf 110512261111941)) (lf 16174686353) (lf 48934106603593) (lf 16980598971)) (node (node (lf 47832446984211) (lf 136354475212896) (lf 47832446984211) (lf 47832446984211)) (lf 12685058205) (lf 140202699612375) (lf 3473717)) (node (lf 999903581552459926) (lf 98531217821735768159698950) (lf 57731139051561) (lf 3391869)) (node (lf 92919941079177) (lf 16040714439) (lf 132507191861423) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 123709085556937) (lf 8892402629997261095088)) (node (node (lf 96217938927759) (lf 15436636262) (lf 96217938927759) (lf 96217938927759)) (lf 34638441930775) (lf 68725987057755) (lf 1720444884026638398)) (node (node (lf 10134659209) (lf 136355548954736) (lf 10134659209) (lf 10134659209)) (lf 12819226783) (lf 123709958095056) (lf 3539273)) (node (lf 88255274378863047984037892) (lf 110514274869385) (lf 128108474212521) (lf 123154966773776))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 3154436111) (lf 14430134419) (lf 991333)) (node (node (lf 12013707411) (lf 13422649416) (lf 12013707411) (lf 12013707411)) (lf 31339772813353) (lf 139103322218701) (lf 3482023)) (node (lf 981871590655615122) (lf 1597507) (lf 1612349146718330950) (lf 3408225)) (node (lf 30239321546759) (lf 1925327) (lf 2056427) (lf 116558702215196))) (node (node (node (lf 40133315338245) (lf 125356405981236) (lf 40133315338245) (lf 40133315338245)) (lf 11879702697) (lf 1540279456911376406) (lf 16577781975)) (node (node (lf 12147990677) (lf 123159664394326) (lf 12147990677) (lf 12147990677)) (lf 33539064504349) (lf 69825498701855) (lf 3408169)) (node (lf 990878240020267148) (lf 117111478853765) (lf 57731273498697) (lf 3441009)) (node (lf 8486322024707362447522) (lf 14832738445) (lf 1957999) (lf 109961766567966))) (node (node (node (lf 13490266249) (lf 15772074038) (lf 13490266249) (lf 13490266249)) (lf 12148170899) (lf 66526426882121) (lf 9372081034554964132026)) (node (node (lf 10671546515) (lf 15772450916) (lf 10671546515) (lf 10671546515)) (lf 16980091037) (lf 122609976598687) (lf 3473719)) (node (lf 18144022470673) (lf 118210990497927) (lf 66527500509225) (lf 3441023)) (node (lf 128104984289417) (lf 16040714383) (lf 140203773255855) (lf 1597475)))) (node (node (node (node (lf 1597587) (lf 16644333688) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 123709085556881) (lf 2056439)) (node (node (lf 927837190414786694) (lf 16107724912) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396146674501730326) (lf 68725987057741) (lf 1148555360443547838)) (node (node (lf 10067542152) (lf 139654620758136) (lf 10067542152) (lf 10067542152)) (lf 140200551866527) (lf 15504023779) (lf 3342667)) (node (lf 99517145063557) (lf 1044949476249747652) (lf 136904835670185) (lf 131951059927056))) (node (node (node (lf 9597689991) (lf 15771959336) (lf 9597689991) (lf 9597689991)) (lf 11879702671) (lf 117112149942421) (lf 1024085)) (node (node (lf 14161207443) (lf 138551887888456) (lf 14161207443) (lf 14161207443)) (lf 1531963) (lf 139103053717661) (lf 3326223)) (node (lf 1286173) (lf 1630403) (lf 1612349146650951718) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 68727060930605) (lf 15771861020))) (node (node (node (lf 92918464454791) (lf 131953475846196) (lf 92918464454791) (lf 92918464454791)) (lf 16174686383) (lf 122609976533143) (lf 1693419987324829752)) (node (node (lf 14295670933) (lf 131955757547606) (lf 14295670933) (lf 14295670933)) (lf 68723570810909) (lf 123710025195735) (lf 3522857)) (node (lf 86441664369572614550798358) (lf 125908377182341) (lf 66527500755017) (lf 3539313)) (node (lf 31339370061863) (lf 6376005711) (lf 69826572574767) (lf 125354929586206))) (node (node (node (lf 42333143965709) (lf 139650191573046) (lf 42333143965709) (lf 42333143965709)) (lf 6863008549520194945170) (lf 66526963769417) (lf 139105067180221)) (node (node (lf 12282224791) (lf 139653278580836) (lf 12282224791) (lf 12282224791)) (lf 1564735) (lf 8265145767599913156766) (lf 3277117)) (node (lf 1335331) (lf 127007486173319) (lf 128108608659625) (lf 85771570872336)) (node (lf 1044931881915957384) (lf 62128917192783) (lf 1974385) (lf 13423108168)))) (node (node (node (node (lf 78582687194285503361908741) (lf 17046986878) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12684992677) (lf 132506252353681) (lf 2056419)) (node (node (lf 792713258540826760) (lf 16913031292) (lf 792713258540826760) (lf 792713258540826760)) (lf 135802505322647) (lf 123709890978005) (lf 3162371)) (node (lf 17044376608787) (lf 9371806279240076607646) (lf 128108474179749) (lf 3359063)) (node (lf 125906229502117) (lf 1044949476249731208) (lf 9150634525732254580904) (lf 86871887822876))) (node (node (node (lf 10134610055) (lf 139649252048936) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 117112082825364) (lf 696373)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (lf 12685107355) (lf 9298154428528259072156) (lf 3277083)) (node (lf 85837127537679366701088780) (lf 42336097181701) (lf 9076870068535266394278) (lf 3457383)) (node (lf 100616656707719) (lf 14027432133) (lf 132507057823917) (lf 139648446742556))) (node (node (node (lf 110512261111943) (lf 12214362166) (lf 110512261111943) (lf 110512261111943)) (lf 16174686381) (lf 1108003719927611542) (lf 16712122600)) (node (node (lf 117110136283269) (lf 125359358771296) (lf 117110136283269) (lf 117110136283269)) (lf 16980091067) (lf 123710025162911) (lf 3309867)) (node (lf 122606218043535) (lf 1630279) (lf 62129454227529) (lf 3473785)) (node (lf 89464347790445215167578120) (lf 14966989007) (lf 132507192058063) (lf 138549069316126))) (node (node (node (lf 112710479126669) (lf 14228676692) (lf 112710479126669) (lf 112710479126669)) (lf 103915996995733) (lf 14832853147) (lf 139104999932092)) (node (node (lf 14429905047) (lf 136354877866086) (lf 14429905047) (lf 14429905047)) (lf 69823216672799) (lf 12986944728738600517712) (lf 3178821)) (node (lf 1368227) (lf 8486466157489704943750) (lf 136904835915977) (lf 92368640737296)) (node (lf 1417379) (lf 53331750363153) (lf 13577312605488242360368) (lf 14362632278))))) (node (node (node (node (node (lf 1204357) (lf 15435874339) (lf 1204357) (lf 1204357)) (lf 1532067) (lf 114912858284177) (lf 132507057856689)) (node (node (lf 87420906365063) (lf 15301640259) (lf 87420906365063) (lf 87420906365063)) (lf 846776247694688404) (lf 16846119067) (lf 210015244632126)) (node (node (lf 118209782210711) (lf 16644923512) (lf 118209782210711) (lf 118209782210711)) (lf 12819292335) (lf 12986944727638820388896) (lf 3424585)) (node (lf 29139809902597) (lf 99135754527523827993837576) (lf 132506789388457) (lf 109960827043856))) (node (node (node (lf 10000375941) (lf 109962437656616) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 14698586323) (lf 1728691)) (node (node (lf 1234000593027235859) (lf 123158724870216) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1107986125593821334) (lf 123709890928845) (lf 3350935)) (node (lf 102815008792731) (lf 12752224432) (lf 1062975421309026468) (lf 3539287)) (node (lf 8412526040113556504708) (lf 1925325) (lf 1941739) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 52232641372183) (lf 17114783975)) (node (node (lf 117108525670547) (lf 136353669906516) (lf 117108525670547) (lf 117108525670547)) (lf 16845856923) (lf 69825498701911) (lf 3227941)) (node (lf 121506572181645) (lf 125907840344261) (lf 1908841) (lf 3285391)) (node (lf 127005338427527) (lf 15906480325) (lf 8855504637150434525356) (lf 100066161770526))) (node (node (node (lf 11342585993) (lf 123157516910646) (lf 11342585993) (lf 11342585993)) (lf 8855234388183685070992) (lf 66526426882133) (lf 17114816731)) (node (node (lf 47830836371463) (lf 138553498501216) (lf 47830836371463) (lf 47830836371463)) (lf 16980091061) (lf 122610245099679) (lf 3522869)) (node (lf 999903581552459918) (lf 118211393167559) (lf 66528037642313) (lf 3416479)) (node (lf 97318121824393) (lf 13893165199) (lf 140203773452495) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 16107044899) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 132505178579145) (lf 1085498367919390896)) (node (node (lf 113810124972175) (lf 1925187) (lf 113810124972175) (lf 113810124972175)) (lf 34638307581975) (lf 53332555816989) (lf 140204578824383)) (node (node (lf 10067542152) (lf 138554572243056) (lf 10067542152) (lf 10067542152)) (lf 17114325167) (lf 15101313244) (lf 3195211)) (node (lf 99517413531813) (lf 128106595147913) (lf 136905372803273) (lf 125353990062096))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 1744981) (lf 991317)) (node (node (lf 14161191059) (lf 15772221512) (lf 14161191059) (lf 14161191059)) (lf 66524279136309) (lf 139103322218653) (lf 3514795)) (node (lf 981886983952629915) (lf 565315) (lf 1612349146718330918) (lf 3440993)) (node (lf 56628540153895) (lf 1794243) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 40134925950981) (lf 126455917625396) (lf 40134925950981) (lf 40134925950981)) (lf 97318524493969) (lf 12617996333166656798742) (lf 16577781943)) (node (node (lf 14295474325) (lf 125358687682646) (lf 14295474325) (lf 14295474325)) (lf 68723570860085) (lf 69825364451415) (lf 3424553)) (node (lf 990895282651873428) (lf 125907571875973) (lf 66528037642343) (lf 3457393)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 69826572574823) (lf 116558836432926))) (node (node (node (lf 7379454313395251101828) (lf 131953610063926) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550856883) (lf 53332287332425) (lf 2072701)) (node (node (lf 12282159251) (lf 131956697071716) (lf 12282159251) (lf 12282159251)) (lf 139100905971885) (lf 140202699579551) (lf 3506487)) (node (lf 53328528793629) (lf 127007083520135) (lf 132506789404901) (lf 3473791)) (node (lf 792726454291169416) (lf 1712209) (lf 8855513644349823500462) (lf 1335363)))) (node (node (node (node (lf 873787397950718084) (lf 16912449571) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 132505178579089) (lf 2023651)) (node (node (lf 927837191354310790) (lf 16643981379) (lf 927837191354310790) (lf 927837191354310790)) (lf 11437260579666835849238) (lf 53332555702301) (lf 1148555359906676926)) (node (node (lf 1228936) (lf 139654889193596) (lf 1228936) (lf 1228936)) (lf 140200551833775) (lf 1876069) (lf 3359055)) (node (lf 125906229469349) (lf 936859236700815496) (lf 9150666052579048063176) (lf 136349106503696))) (node (node (node (lf 10134560903) (lf 131952670539816) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 121510330671253) (lf 1024053)) (node (node (lf 12013756563) (lf 139651399532616) (lf 12013756563) (lf 12013756563)) (lf 4228358203) (lf 139103053652125) (lf 3522833)) (node (lf 51129505521691) (lf 1728707) (lf 128108608413863) (lf 3539297)) (node (lf 100617059377319) (lf 7315529805) (lf 110016824868412175078228012) (lf 131951865233436))) (node (node (node (lf 110510650499207) (lf 136351522422836) (lf 110510650499207) (lf 110510650499207)) (lf 11879686313) (lf 1108007568553951430) (lf 16712122600)) (node (node (lf 99516339626117) (lf 136353804124246) (lf 99516339626117) (lf 99516339626117)) (lf 11658900734477227884572) (lf 140202833862875) (lf 3195179)) (node (lf 86441664369572614550765582) (lf 7822338331541218279556) (lf 66527500754985) (lf 3252619)) (node (lf 31339370061833) (lf 5302181903) (lf 110621361578709332567638062) (lf 126454441230366))) (node (node (node (lf 86321394720901) (lf 13422362691) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 6241869851) (lf 139104127525053)) (node (node (lf 14429708439) (lf 15435915366) (lf 14429708439) (lf 14429708439)) (lf 69823216705591) (lf 9371954918371161129118) (lf 3326271)) (node (lf 303139) (lf 127008023044231) (lf 136905372803303) (lf 86871082516496)) (node (lf 1044931881915941000) (lf 53331750395977) (lf 13577312605488510992464) (lf 14227767331)))) (node (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 8855446076609906966728) (lf 2056403)) (node (node (lf 936828446616682632) (lf 17046683715) (lf 936828446616682632) (lf 936828446616682632)) (lf 135801968320663) (lf 139103322218715) (lf 3187075)) (node (lf 32437673631771) (lf 12819341489) (lf 130307497435301) (lf 3408215)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 9150666052579047833768) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 990909030104334484) (lf 17114800375)) (node (node (lf 29139004465171) (lf 126458065109076) (lf 29139004465171) (lf 29139004465171)) (lf 16845873339) (lf 1826911) (lf 3391773)) (node (lf 85837127663781805736280084) (lf 55531042054213) (lf 8781695141208057757862) (lf 3506535)) (node (lf 127005875314855) (lf 14832771277) (lf 139104396091597) (lf 10603487262))) (node (node (node (lf 9731907717) (lf 13087719478) (lf 9731907717) (lf 9731907717)) (lf 11879653521) (lf 1108007568553853078) (lf 2040040)) (node (node (lf 7822230220957683957892) (lf 126458870415456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100906021045) (lf 140202833862863) (lf 3326251)) (node (lf 122608365592727) (lf 47834058006599) (lf 62129454227497) (lf 3506553)) (node (lf 89464347826474012186542088) (lf 16040730831) (lf 132507192058031) (lf 139648580960286))) (node (node (node (lf 95118293049477) (lf 14362001475) (lf 95118293049477) (lf 95118293049477)) (lf 103915996881045) (lf 14967070931) (lf 1139548160517701820)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 11732696719070832476190) (lf 106389051217826615441096736) (lf 3227975)) (node (lf 1466531) (lf 1646665) (lf 136904835915945) (lf 98965710602256)) (node (lf 1532077) (lf 62127843385361) (lf 13577312604388730732592) (lf 15033172003))))) (node (node (node (node (node (lf 1335429) (lf 15436374118) (lf 1335429) (lf 1335429)) (lf 1925307) (lf 132506252353743) (lf 1085498367919587536)) (node (node (lf 96216999387271) (lf 15302418532) (lf 96216999387271) (lf 96216999387271)) (lf 103366241058964) (lf 9224371956933029675162) (lf 210015244501054)) (node (node (lf 118209782145159) (lf 16913358972) (lf 118209782145159) (lf 118209782145159)) (lf 12819292319) (lf 123710025212113) (lf 3457353)) (node (lf 55528894308389) (lf 99135754527527676485877768) (lf 136904835899593) (lf 116557896908816))) (node (node (node (lf 11074117765) (lf 116559507521576) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 14295916691) (lf 1126035161941164210)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (lf 1107989974220062870) (lf 139103322218709) (lf 3391749)) (node (lf 120407194837147) (lf 1556656) (lf 1062977070777794724) (lf 3318163)) (node (lf 1368103) (lf 1695939) (lf 1958123) (lf 13087506460))) (node (node (node (lf 7305658333200028598407) (lf 117659824472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688745) (lf 1540282755513507910) (lf 17114783959)) (node (node (lf 117110136283283) (lf 138552693194836) (lf 117110136283283) (lf 117110136283283)) (lf 9224227824150620029082) (lf 53332690001951) (lf 3211559)) (node (lf 121508719730837) (lf 112713432342661) (lf 62129454243941) (lf 3342703)) (node (lf 127005875298439) (lf 13758931085) (lf 9298240007368015970476) (lf 10603749406))) (node (node (node (lf 13490069641) (lf 125356540198966) (lf 13490069641) (lf 13490069641)) (lf 12282405043) (lf 53332287348809) (lf 17114816699)) (node (node (lf 47832447049751) (lf 139653010145376) (lf 47832447049751) (lf 47832447049751)) (lf 12684992669) (lf 140202699612319) (lf 3359031)) (node (lf 999903581552427150) (lf 113812943986823) (lf 66528037642281) (lf 3359103)) (node (lf 97318121808009) (lf 16040845519) (lf 140203773452463) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 16107462768) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 114912724066449) (lf 1085498367650955440)) (node (node (lf 113811198713999) (lf 1925315) (lf 113811198713999) (lf 113811198713999)) (lf 1396149973103861798) (lf 68725987057749) (lf 1148555360443678942)) (node (node (lf 10067542152) (lf 139654083887216) (lf 10067542152) (lf 10067542152)) (lf 17114325151) (lf 15101313232) (lf 3244363)) (node (lf 95119098552453) (lf 128106595131529) (lf 136905372803241) (lf 126453501706256))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 12544200349672429617172) (lf 991285)) (node (node (lf 10403111059) (lf 131954818023496) (lf 10403111059) (lf 10403111059)) (lf 66524279136297) (lf 139103053717709) (lf 3547567)) (node (lf 981886983818403986) (lf 581699) (lf 1612345848116068390) (lf 3473761)) (node (lf 56628540203047) (lf 1925339) (lf 68727060930661) (lf 123155772080156))) (node (node (node (lf 40134926016521) (lf 12080472116) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849705) (lf 1540282755446259734) (lf 16577650871)) (node (node (lf 12147925125) (lf 126458199326806) (lf 12147925125) (lf 12147925125)) (lf 33538661785629) (lf 69825364418639) (lf 3457321)) (node (lf 990895282651824268) (lf 125908377247941) (lf 62129454243913) (lf 3482023)) (node (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 62129856897071) (lf 117658348077086))) (node (node (node (lf 15944059559941) (lf 136351656640566) (lf 15944059559941) (lf 15944059559941)) (lf 12282388627) (lf 66526963769429) (lf 68726792364093)) (node (node (lf 14429642899) (lf 136354743648356) (lf 14429642899) (lf 14429642899)) (lf 139100905971869) (lf 140202699514015) (lf 3522871)) (node (lf 53328528793617) (lf 127008023109831) (lf 136904835916005) (lf 3506559)) (node (lf 1044931881915957412) (lf 53331750412361) (lf 9372026984762365821102) (lf 1597603)))) (node (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 11879686285) (lf 132506252353737) (lf 2023635)) (node (node (lf 1187857) (lf 16644595832) (lf 1187857) (lf 1187857)) (lf 1396149973036613654) (lf 68725987057693) (lf 1148553160883421374)) (node (lf 1212552) (lf 140200551833759) (lf 130307766132933) (lf 3375445)) (node (lf 125905424130181) (lf 1044945627757707400) (lf 9150666052579048063144) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 136350717116456) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 120960574963908) (lf 827477)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (lf 1414164371881811994) (lf 8265136760400524181660) (lf 3391763)) (node (lf 51129505521685) (lf 1859779) (lf 131407143297191) (lf 3359079)) (node (lf 96218610196615) (lf 6241755205) (lf 139104396091621) (lf 136349911810076))) (node (node (node (lf 11342520455) (lf 138550545711156) (lf 11342520455) (lf 11342520455)) (lf 132503030833321) (lf 999917328870719638) (lf 16712122600)) (node (node (lf 117108525670533) (lf 138552827412566) (lf 117108525670533) (lf 117108525670533)) (lf 12685107381) (lf 123710025195679) (lf 3244331)) (node (lf 105014032031895) (lf 8412634141899923931268) (lf 57731273269289) (lf 3375481)) (node (lf 57728186064937) (lf 100949364644900102929432590) (lf 110621361574202983892762670) (lf 131951999451166))) (node (node (node (lf 95117487743109) (lf 13423370312) (lf 95117487743109) (lf 95117487743109)) (lf 11363464596172608667668) (lf 14967087323) (lf 139105000063196)) (node (node (lf 12282159239) (lf 15772467302) (lf 12282159239) (lf 12282159239)) (lf 69823216705567) (lf 9371950412022486253726) (lf 3350935)) (node (lf 319523) (lf 7896134315035445444742) (lf 132506789404873) (lf 9663963152)) (node (lf 10994736881380318609442) (lf 62128917192781) (lf 13577312605488510992432) (lf 14228414548)))) (node (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 8855378520966094717072) (lf 2056371)) (node (node (lf 936845489248256140) (lf 17047249022) (lf 936845489248256140) (lf 936845489248256140)) (lf 855784546461073558) (lf 139103053766869) (lf 3227907)) (node (lf 50029859676187) (lf 12752224432) (lf 1062977070778040516) (lf 3424599)) (node (lf 6641602578041397330052) (lf 1695949) (lf 1925227) (lf 92369446043676))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 120960574849172) (lf 16712130791)) (node (node (lf 29139004465157) (lf 14227955796) (lf 29139004465157) (lf 29139004465157)) (lf 12819325083) (lf 53332690034775) (lf 3522845)) (node (lf 85837127663781805736230924) (lf 55530236715013) (lf 9076843046387410583718) (lf 3539303)) (node (lf 127004935774343) (lf 15906513101) (lf 139104396091565) (lf 10940039198))) (node (node (node (lf 11342520453) (lf 109963377180726) (lf 11342520453) (lf 11342520453)) (lf 16174686377) (lf 9076798001593970114710) (lf 17114833147)) (node (node (lf 1237015) (lf 15772418144) (lf 1237015) (lf 1237015)) (lf 139100906021021) (lf 123710025097375) (lf 3375413)) (node (lf 855771350710796430) (lf 56630687899719) (lf 66527500738633) (lf 3539321)) (node (lf 89464347826477860678582280) (lf 14027448463) (lf 140203907735759) (lf 11274616867))) (node (node (node (lf 918828891648401540) (lf 14362894422) (lf 918828891648401540) (lf 918828891648401540)) (lf 103366241173668) (lf 16846151899) (lf 139104060407996)) (node (node (lf 118209782145171) (lf 139653412798566) (lf 118209782145171) (lf 118209782145171)) (lf 12819325111) (lf 12986944728738600517664) (lf 3342663)) (node (lf 1859747) (lf 99135754527527676485877828) (lf 128108608430249) (lf 100065222246416)) (node (lf 1433763) (lf 62128917192721) (lf 132507192107217) (lf 15033720928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245e239846f1141 0x24661af8467088d 0x246e45b84691171 0x246c23784651195) (w 0x14402e80149237 0xa7c30c82a6923b 0xa9e13382a2853f 0x247e06a8193050d)) (q (w 0x822490c2fb0d0d 0x52181c303061a 0x1fa491c05900c2 0xb8c1404925878e) (w 0x191c2748454924f 0x24ae3b4871a9253 0x155c1c2844d0e02 0x1cec297492d86be))) (q (q (w 0x24be39086ab8d56 0xd7c2ab81ad089a 0x24ce3b486e69263 0x1d8a49ac4cb1241) (w 0x6a414747638eca 0x62c0fb893785f2 0x1a7435086c30dae 0x1b0e000869b0d3e)) (q (w 0x1a3a49cc5cd0d09 0xd5a49dc6170c3a 0x10e42db893d805a 0x10943308677086e) (w 0x53c15d8130927f 0x1dac34349418296 0xec2354c71f0d52 0x10e24a1c4df09ae)))) (q (q (q (w 0xa424a2c6770c3a 0x197c33b494781ce 0x252e32384589293 0x253606080cf0029) (w 0x524a7c7690ecd 0x112a4a8c0eb01e2 0x2556231895381ce 0x13444abc6a90891)) (q (w 0x11724acc46301ce 0xd9422bc4570c2e 0xd2c21d445d89b2 0x4ba4aec0db12b7) (w 0x212a4afc26f04da 0x258642988570b6e 0x19e24b1c67710ad 0x19da4b2c8c705ca))) (q (q (w 0x25a632c89678c26 0x25ae180830b0411 0x25b61a481950a4d 0x1af639587650d79) (w 0x10e24b7c65f0cf5 0x164c32e497181a6 0x2154421881d12e7 0x1c6c3b4871692eb)) (q (w 0x25ba38bc447085e 0x1da4394497785ca 0x140c4bdc76712f3 0x25fe18c820892fb) (w 0x216421184ed1295 0x260642387c3108a 0x260e39d874f0e41 0x26161a485b70a3d))))) (q (q (q (q (w 0x1c6a4c3c58b0a3d 0x2626223897992f2 0x1404398c7330e61 0xda422d498b8ede) (w 0x1ab6356876e931b 0x19e24c7c343086d 0x163432e49918cbe 0x1e8406987aa9327)) (q (w 0x265e12a8208932b 0x1fdc46083031191 0x266e1a1843e9333 0x19f24cec25f0651) (w 0x105c288499f879a 0x4ec35e85049343 0x18f432088d88277 0x209c069881c8d7b))) (q (q (w 0x228406988429347 0x269e3b48748934b 0x34c43049a98e6e 0x190c32d49ab907a) (w 0x215406988c4935b 0x26c62db867e935f 0x215a4d9c0d30225 0x23224dac8c701a6)) (q (w 0x230a4dbc85901a6 0x1c424dcc85301a6 0x7dc1ce86db0e4e 0x26f632086589377) (w 0xa924dfc8b11146 0x190c32c49c18376 0x31c13582809387 0x271e0638014938b)))) (q (q (q (w 0x196a1eac3d5088d 0x97c19049c98b26 0x2736172867a9397 0x1b724e7c30f064d) (w 0x196a352c1f70d4a 0x108c21c46dd8c82 0x274e32482a293a3 0xc1c4eac1bb053d)) (q (w 0x2766177867a93af 0x24824edc6630411 0x21124eec50112f6 0x26564ca80cb019a) (w 0xa024efc4b30871 0xeec1cc49e184ce 0x84c10449e3872e 0x204c44b801493cb))) (q (q (w 0x27a6177828093cf 0x7c2188c3110411 0xec24f5c17902f6 0x115a4f6c4a50936) (w 0x1da439b49ef89b6 0x185c31282a493e3 0x27d62db860893e7 0x196236dc6db03ed)) (q (w 0x269c3b349f78c7a 0x7ca4fcc685134f 0x27624fdc57f037e 0xf0c1d849d9895a) (w 0x143c28883e108ee 0x9540c681f493fb 0x1ac438d844893ff 0x140c501c7291403)))))) (q (q (q (q (q (w 0x3e40778014940b 0x28260658116940f 0x1f263df87c90029 0x282e07a80f901de) (w 0x1fec43f89510f9d 0x25443e64a0b9416 0xa92506c87b0fee 0x5ec0be87e90c9e)) (q (w 0x27a613389e8941f 0x284607b80ed0029 0x284e2c8825f03e5 0x271a50ac2eb0651) (w 0x12c44cd49c781b6 0x266e0b885008963 0xc7a50bc0670229 0x1b2a50cc237045e))) (q (q (w 0x45a365c6e10eca 0x120427846e18192 0x59c0af83e109e3 0x28761a485229437) (w 0x1c7a334c6690c4d 0x287e3b5871f8eb2 0x1d643824a21888e 0xe1c512c72d1447)) (q (w 0x1a3a514c503144f 0x1d643744a2b8cbe 0x1a1c14786e98ed6 0x148c10f85c6945b) (w 0x19ac3134a2f8a3e 0x28ce17682089463 0x28ca366c7590d99 0x13142234a3385ba)))) (q (q (q (w 0x1c643b28702946b 0x28de2e0851e8e33 0x82251cc5c10a41 0x1a1a16fc2df05e2) (w 0x9b431342f192f6 0x28f639884fa9477 0x1bb451fc7330e45 0x290e17986869483)) (q (w 0x28b2522c26d0411 0xc8a523c4cb05f6 0x262427f4a4985fe 0x29364bc84fe9497) (w 0x822527ca410899 0x290414946678cce 0x1c26399870894a3 0xb9c4b546d18da2))) (q (q (w 0x140a399c329064e 0x1a7c0004a5387fe 0x1c641c0469f8d42 0xefc2e4442f885e) (w 0x10ba350c6090c1e 0x10a4334442f87da 0x70c52282a28cd3 0x99c13f471982f6)) (q (w 0x1b4e35786d2948b 0x1abc3774a5583be 0x5252bc28f0ddf 0x6e41044a5984d6) (w 0xfe42b4838694b7 0x1abe35786e494bb 0x1412372c19b1489 0xfe41bf4a5f944a))))) (q (q (q (q (w 0x1b5e36b81f694c3 0x822387c70f0739 0x1d3c3a64a6385ae 0x17f4532c72f0e9b) (w 0x156c1bf4a678a0a 0x86c1404a69867a 0x1c1e3a7870694d7 0x1e12536c0b504e5)) (q (w 0x53a537c3f907fe 0x170c2904a7180ea 0x1a7434d800094e7 0x1a763a786ce8d37) (w 0x1ab639186ad0d05 0x199a391ca510895 0x291c3e746678b56 0x13145268a3494eb))) (q (q (w 0x29de32f8690949b 0x148a53cc0230029 0xbc00a4a7b86a6 0x29fe18b869894fb) (w 0x2a060c3856303b9 0x1ac635886e70525 0x140a541c1230299 0x10fa4bcc44d12f2)) (q (w 0x131441d4a8586a6 0x18fc32d4a879052 0x1072545c5351513 0x2a3604d80a100f6) (w 0x1072547c0df0219 0x2a46050809b0782 0x1b9c549c7690d91 0x256617d8958952b)))) (q (q (q (w 0x231a093c1270299 0x108c22c4a978c76 0x24e11c80929533 0x112a54dc06b022d) (w 0x4ba520c2971482 0x5960b3816501d6 0x298a54ec6331089 0x269c2fb4a6385c2)) (q (w 0x174c1238a9f8d06 0x148c1e285209543 0x2a96211843a9547 0xca406a82130341) (w 0x2a9e171828104fe 0x684554c2130651 0x17da555c2810056 0x18dc42549f993f2))) (q (q (w 0xc8c1288a62955b 0x185c21b4aaf864e 0x2ace25386591563 0x186433c851904fd) (w 0x2ad632e86590c26 0x19e419185c30605 0xc0a55bc65f05ca 0x2ae6191832904b2)) (q (w 0x19e430f821304fd 0x66c4b54abb8432 0x2af613f83231556 0x1a0a55fc08b0141) (w 0x47c4dd4ac18b9a 0x269c2fd411f823a 0x1daa562c6831587 0x15d432b4ac78eb2))))))) (q (q (q (q (q (q (w 0x144c29f4ac98c7e 0x53a565c63f0ade 0x179c1044acd80f2 0x8d410a8264959f) (w 0x1152568c3270646 0x26f44234ad389b2 0x10a4269845495ab 0x3fc215845a95af)) (q (w 0x84c14340ff8c9e 0x109c4f34ad98652 0x1c6e549871a95b7 0x2b76172890714c5) (w 0x2b7e16c82e70411 0x112a570c5870cb5 0x9fa571c5311306 0x2b960fe82690342))) (q (q (w 0xa92573caab04fd 0x279a574c043008a 0xa0452280a70056 0xf8c2f74aeb84ce) (w 0x10ec0ce8ada95db 0x204c4e383490506 0x2b6e01781a0938f 0x196a577c5130a75)) (q (w 0x1d643a54af18af6 0x2bce39c85f70e97 0x26ea57ac2370399 0x16cc17a82f9099a) (w 0x1a1434183d3076a 0x1d243b585fb0bee 0x1cdc39c87690eb2 0xed62e681ad0a62)))) (q (q (q (w 0x4521e9caf30a59 0x2ba457a44cd806e 0x3ec22d82a50546 0x8dc26681cc8b67) (w 0xf4a579c2a50546 0xa0a1e9c5cd0b5e 0x2bd606781170042 0x2542490c4d11241)) (q (w 0x1bac14b4af795ea 0x1d643b5868a95f3 0xcc4a6468b8e72 0x2bf6129832695f7) (w 0x2af41708a6312d6 0xca41828ade95ff 0x2b7c5244b01864e 0x2c0412d82530412))) (q (q (w 0x25ac1708abc9493 0xbec0738af89607 0xbec268868a95f3 0x45457b87db160b) (w 0xa0c4a6852d00b2 0x22cc44d85870342 0x2c1e30c8af50a8a 0xa0c06986331175)) (q (w 0x2c2630c8af50342 0x1344585c68b0a59 0x135c0974b0d85f6 0x8cc0b3815f161f) (w 0x444588c3270182 0x2c343e58af71606 0x161c43b88ad0412 0x151458383d31612))))) (q (q (q (q (w 0x200a584c5cd0c32 0x205c3f983d30b0e 0xb8c16b82e11612 0x1442584c54505ca) (w 0x2c562558b138816 0xc9c119894302c9 0x1f0a58bc20912d6 0x258c24e8b17160a)) (q (w 0xbac16d8b150b8a 0x18c4296885705d2 0x214442185871096 0x151458487e51082) (w 0x2c162e685f30c26 0x19e458a82190b89 0x161c42583d310ae 0x184c2a288511086))) (q (q (w 0x2c343e54b098be6 0x2aac2c388ad157a 0xca4584827f02f2 0x18642a285cd160a) (w 0x160431888a69557 0x2432582c8af1166 0x161c2c688ed0c62 0x16344804b05960a)) (q (w 0x5e45734b09915a 0x2c661728ab504fe 0x2c1630c81d1160a 0x2c14421858d10a5) (w 0x7441af8aab160b 0x18c446b4b1b835a 0x2b9c46682e5163b 0x19043fd81d10b02)))) (q (q (q (w 0x146c1414b1f8c32 0x22dc0698b218876 0x15141e988cd0c66 0x2c8e32086190c2e) (w 0x2c961728ab515cd 0x2c7c4698b2311ae 0x74458d87fb108e 0x2c6e0d686410c32)) (q (w 0x2b9c17286311229 0xd7c45a858711e6 0x2c6c46c88591036 0x186432e81d10556) (w 0x2b9a58dc6410c7a 0x18e441e4b1f85ca 0x2c7e3188871163e 0xd7c42f858710ce))) (q (q (w 0x74458d88630fd2 0x190c32086190cba 0x14543f48b1e9637 0x10e4208893c963f) (w 0x24f630b8511086e 0x2c7a563cac70e71 0x2c7e321861903a2 0x2c8e1f684bd0a1d)) (q (w 0x20f4593c2e51569 0x2ca625388610c76 0x18cc43089ab1641 0x2cae30c8617107a) (w 0x2c8e2fd8b230d05 0x2ca443886351655 0xfb45624b298c86 0x2ca42868511097a)))))) (q (q (q (q (q (w 0x219c2c0886d0b9a 0x19742a28873163e 0x111a58fc6430c7a 0x2594594caab08c6) (w 0x258c4b4897111ae 0x1c8432086170c26 0x1734298873b0e9e 0x2bec0b349638a8a)) (q (w 0x2bdc58181150222 0x241c44d8af90fb6 0x259646b8857102e 0xb9456a8b291089) (w 0x141c4b284a70cf2 0x190430c861312c6 0x16b439d874f0e42 0x1da43a483ed0bf2))) (q (q (w 0x15142e685310e6e 0x258e57c87c28a0f 0x21044288ad5162e 0xb9417482db0fca) (w 0xef4256849d0cf2 0x141c25e850d12ca 0x184c1f685f90b5a 0x1cec3a786410c32)) (q (w 0x14c439b87690e92 0x1f0a283c5450b9a 0x2c9c42088511286 0x2aac57c837d0b32) (w 0x14c439d874f0be6 0x211a4b2c5450b9a 0x12ac4b287fb164a 0x14924b2c6410c32)))) (q (q (q (w 0x4441e483c304fa 0x166457b8abd1286 0x2aac57c837d0fb6 0x215c40b89071136) (w 0x143c288896511ae 0x14c439d874f0a0e 0x186430a85450b9a 0x2452283c5f30c82)) (q (w 0x259642c881b164a 0x25aa555c6191631 0x2bee191832904b6 0xb6c4b58afd0411) (w 0x2be43e18afb05d2 0x214c297873b0e9e 0x2aac3f2885115aa 0x1d3c39d4b178a8a))) (q (q (w 0x1aae3558af89633 0x205c4838aff0fb6 0x2c5c46b8857121a 0x18642a289650a0e) (w 0x1aaa283c6410c7a 0x22da4b2c1ad0a8a 0x34c32089650c66 0x2b9c17081a10506)) (q (w 0x186457a858103a2 0x2c9631888f2962f 0x2c5e31e8581162e 0x2c5c46986ab121d) (w 0x6b4320863d0a8a 0xb5c5888a628d57 0x2af4581811105c6 0x224c3eb8abd95ee))))) (q (q (q (q (w 0x18cc3e64b039202 0x143425e87169623 0x12ec24c8463067a 0x22b446087b311d6) (w 0x2bfc1d283af11a2 0xa0c05d80d31622 0x2b9c55382e10342 0x1aac581858d0b02)) (q (w 0x2bd4336864103a2 0xed448446ab8c32 0x167c404888d11a2 0x1d243b58b228e2f) (w 0x1cdc39c87690eb2 0x2322553c5cd0a62 0x22d421d872112aa 0x1b3c2c3851b0e9e))) (q (q (w 0x60410d81db0342 0x45c14182810092 0x1b3e57a854503a2 0x1f743678633136d) (w 0x2a9c44f88d9157a 0x15140e886ab0e2e 0x190431e86190c2e 0x18cc3fb46ab835a)) (q (w 0x5e414180d30d9f 0x143a355c6190d56 0x126c1d88943080e 0x212a38bc93d094a) (w 0x250e2c0893d8c62 0x2b5442c83b510a6 0x1aac3f1883f109e 0x2c7c0d682ab0a0e)))) (q (q (q (w 0x15140e8863d1636 0x136c28745078cba 0x255607d8a0e8d57 0x136428745b38b66) (w 0x2a4c39b4a0f880e 0x22842c688c28e6f 0xe54229837a9527 0xe7c1d083470006)) (q (w 0x29c0a384bb01ba 0x144408a811708ee 0x51e20c80670a1e 0x212a1a3c0610dc1) (w 0x1962370c8670556 0xe3c1ab45078a0e 0xa0c21d84a50a36 0x2bd40698971022e))) (q (q (w 0x190c43482ab109a 0x222c32c86170c32 0x18cc45e4aa78cba 0xaac4344aa7954e) (w 0x19643218aab109a 0x7442838aa711fa 0x172c1ad85428a0f 0x245426887da957b)) (q (w 0x7c0364ae791ae 0x45408882a5006e 0x2c0e31f865895ff 0x2c5e08a801f0221) (w 0x2c6e31f856f0cb5 0x247258fc0cb050d 0x2c8e08a81110182 0x1c12283cb030a0d)))))))) (q (q (q (q (q (q (q (w 0xe242fe87058e96 0xc9a3a5c04f07fa 0x298c4b58b27845e 0x9644b54b2985c2) (w 0x90a595c3230652 0x2ca44b582510116 0x90e59582e114c6 0xc0c53182590651)) (q (w 0xa02594caaf061a 0x822596c67b0c3e 0xca417f830504b6 0x24ac3ab4b2f8646) (w 0x10fc0598a7c9663 0x2cc42244a7d8872 0x2cce17f82089663 0xa8250fca1f0891))) (q (q (w 0xa1a59ac6490612 0x279a59bc01f0042 0x18cc4d74b398c52 0x21c259ec9111677) (w 0x7044a64b3f8c52 0x18a444d8add10e2 0x9d459e82e5055e 0x18a448241c185ca)) (q (w 0x7060e083229683 0xcd419b83ad1461 0x15ac2aa88a89463 0x2d1631688c69687) (w 0x28c45a3caf51421 0x28c614e82670406 0x28c4531888f168d 0x28c613382d705ca)))) (q (q (q (w 0x298c33385a70d21 0xa745188327045e 0x10ea14ec11105c2 0x28c6312826b14f2) (w 0xb94157829d167d 0x29e631988c4853b 0xa744828b2714c5 0x7220e0c3230382)) (q (w 0xa040868267006e 0x2d263198910853b 0x74414e84cd1299 0x8dc4828a63112e) (w 0xa6402081c89697 0x16dc33c41c9846e 0xa7431689aa8533 0x8dc13a886b14c6))) (q (q (w 0x241a14ec1d10392 0x16ac2d28b4d8cf2 0x291419482130412 0x2d463148b4f95ba) (w 0x2d4e46185cd1179 0x2d56469835f115d 0xabc14e82ff16a1 0x70411b81c91696)) (q (w 0x2aa452241c183a2 0x235a14ec20914c6 0x241414e4aa98c52 0x21aa14ec30505fe) (w 0x27925a5c905055e 0x287c49049e58462 0x14fa50fc0e709a2 0xb8456c4b518072))))) (q (q (q (q (w 0xa1c13489e495b3 0x2cfa5abc3290502 0x19b45a74b3f85ca 0x2d3a5acc30505fe) (w 0x2d3e314830505fe 0x10ea5adc62d10f5 0xcc45ad8b5d81a6 0xa7c1508a110c2e)) (q (w 0x2d3e1338af5169e 0x16dc13284090139 0x6841d880810076 0x8c410c810b129a) (w 0x2d5c13f84ab093a 0x19ec33c83290646 0x9924ecc2e513b2 0x276433c85b71646))) (q (q (w 0x82413482c115ca 0xca406782311576 0x2766172832316ae 0x24425adc85d10e2) (w 0x2d6c157889713b2 0x27662838b4b03a2 0x29625adc2751675 0xd452cc281166e)) (q (w 0x2d7e17180cb1412 0x4425b0c63111dd 0x188c13f4b639676 0x9d459d811696cb) (w 0x188c1414b3b8a0e 0x2da6325854296cf 0x17225b5c42316b9 0x2db630685110792)))) (q (q (q (w 0x2db420d841700d9 0x2dbe1298327047e 0x143c28884770975 0x14425b8c5b90c06) (w 0x171c1e48b73877e 0x14942918a3116e2 0x840118af516ce 0x160c20b860e96e3)) (q (w 0x18341e6808096eb 0x2dd4036841b013e 0x94c193823d047e 0x4fc038811e96eb) (w 0x14ea038c16b027a 0x271c53c413d8c8a 0xf6404f49c7912e 0x126c040853d0762))) (q (q (w 0x2d7421c834f0a36 0x23ec2898959118a 0x1da436481db035a 0x8fc26886870ece) (w 0x94448982f3047a 0x1b42b48b29155e 0x2dd448589c71162 0x9ac05982830302)) (q (w 0x281c00a87d911aa 0x2b645318b7112a2 0x2d840e08b5f14b2 0x2d2c0e8810b006a) (w 0x141c43788970cda 0x115a0edcb3b0092 0x8fc306476789a6 0x2d8a4e3c253064e)))))) (q (q (q (q (q (w 0x76e283827503b6 0x298a503c04f0711 0x18a40ed4a5984a6 0x2d1c08841db93b2) (w 0xa7414f49d984ce 0x25345088115006e 0x225c4ec8897019e 0x2d3a14ec1db0a0e)) (q (w 0x7060ed85070382 0xc8a14ec6290539 0x24444a6c2e516b2 0x141c0ed829d0382) (w 0x76e0e382a48383 0xc1410489c31209 0xca419382d705c2 0xc14531429d848a))) (q (q (w 0x7024ecc329064e 0x18a4483429d853a 0x2b6619489d905ca 0x2cee48782490f31) (w 0x2b625a3c89f123a 0xa7614e81c1048a 0xd6c3b487010705 0xcf414b85430dce)) (q (w 0x23bc2cd83ed118a 0x2d9c5b588b10c32 0x2bd45b886a116da 0x8fc010802300c2) (w 0x279c482889710de 0x3d407789bd0636 0xd40e480df05e6 0x2dd45b741c9822e)))) (q (q (q (w 0x298c4b58109000a 0xd417082e305ca 0x196430c8af68d43 0x80c44789050636) (w 0xb9419381c90d42 0xca417082d705c6 0x27dc48241c9822e 0xc9c0e486a18606)) (q (w 0x1e520e4c32905c2 0x242c02e86e78492 0xd407789bd13ce 0x2c362e68b0c95b3) (w 0x218445b88c30f9a 0xd7c5204b4b8c66 0x236445a84631483 0x28325a7c8731192))) (q (q (w 0x2d3c3198b4b02a2 0xa0c55381a10b0e 0x196430c863f15ea 0x37c1798a790cba) (w 0xc9c19482e115b2 0x75c0e9829d0392 0x45c0e8824503aa 0x102404f4ad98382)) (q (w 0x129424d80810762 0x2bd4141879514fa 0x298c5188249047a 0xc9c48288971216) (w 0x91419482e105c6 0x682518c117006a 0x10ec57a82830a36 0x197432c86170c32))))) (q (q (q (q (w 0xca417081d11462 0x1a8456c4a31848a 0x7540e881c91462 0xc9c14e81d303ae) (w 0x704122832905c2 0x1a861af89648393 0x218445b8a0d1526 0x223c57b831a92cb)) (q (w 0x18cc4b24a318406 0xbcc2f9858d169e 0x197406f8245064e 0x106405049658c7a) (w 0x25945a58b3b169e 0x298c4b58aa7047a 0x196431e8a310c7e 0x42c13d8a79137a))) (q (q (w 0x37c0e480cf01a6 0xb5c14e81d303ae 0xc9c179832905c2 0x4420e4c1c1048a) (w 0x1a843e6427b96b6 0x18cc43088b71526 0xc9c4b58b250be6 0x16044de80d305c2)) (q (w 0xca432c863d0cba 0xcf42174965848a 0x183424c846306be 0x23444608b0911d6) (w 0x25942d385a50f66 0x26f45648581154e 0x7542f9827b0cba 0x34c05d82e3053a)))) (q (q (q (w 0x91419481c90222 0x2c8c373427b8382 0x1e0a217c8971216 0x248c0338b050492) (w 0x39c3eb449986fa 0x34c5a546e790da 0x223c1aa85248f67 0x1ecc4b583a50b4a)) (q (w 0x2d1c55384990b32 0x196430a863d0c7e 0x9ec217865d137a 0x2c5c06080d304fa) (w 0x7440e48111022a 0xa740e981d704ea 0x914193832905c2 0x1a8458241c98382))) (q (q (w 0x14c213dc2750be6 0x1734583868b06be 0x2b9c47e827b121a 0x235c31f89150fb6) (w 0x26f432c830312d6 0x21c448889070cba 0xb9417082f30392 0x9140e88329064e)) (q (w 0xa740e081d303ae 0x9ee4ac87d88393 0xabc1228b3f0651 0x7060e0829d0392) (w 0xa0a0e4c3150621 0x8ec150429d833a 0xa9c11b82a48623 0x1c141c3431584ce))))))) (q (q (q (q (q (q (w 0x10be1fe85cd0bf6 0xa0a24cc64d054d 0xc08446a194d6 0x12ac2e24705800a) (w 0x19e433d8ab5043e 0x196430c827f0c26 0x2596117829e8f67 0x2b12518c35f0a5d)) (q (w 0x19241534a6b89a2 0xd7c5714a7d8612 0xd240d04a938b9a 0x2432553c2830876) (w 0x230a56cc7970492 0x26a571c7870492 0x1e3257bc037007a 0xc9a3c6c8ed0492))) (q (q (w 0x1d6439c4b0592d6 0x25561448954960f 0x34c584c62d0fed 0x2c8e0bc817d0506) (w 0xb9406986cf102d 0x5e40be827f0506 0x129c21c41c18382 0x18b442280d10d9f)) (q (w 0x2cee1508625164b 0x284459d86171649 0xc14193822f053e 0x210417482db0412) (w 0x2c960e082b110a2 0x2c9459dc62910ad 0x822592c2b10382 0x2cea59fc2e905b6)))) (q (q (q (w 0x45c011843f094e 0x19e459d4b4781a2 0x30c4918aff0c3e 0x2d1c5088111022a) (w 0x96410c862d108a 0xc8c17f83050412 0x214442081d10652 0x248e59281c10562)) (q (w 0x82442b82190cf1 0xc8c17f83050c52 0x248c30988510652 0x248e59281c10562) (w 0x2bfe59f823514ed 0x704592c63b10a9 0x144c29c4b479246 0x2d3e31a89109697))) (q (q (w 0x10fc25381c110aa 0x231406881170046 0x248c44b8a11168e 0xc144b28326912f) (w 0x241459f8b4e92cb 0x225c4b281c110aa 0x18ec4624a119246 0x86433f84a7168f)) (q (w 0x259419182ff0412 0x21545088329120a 0x2d3c44b89230382 0x225e49181c110aa) (w 0x10ea491c5cb0a85 0x2d6608b8a118046 0x111a5adc61701a2 0xc1c14f4b5f86be))))) (q (q (q (q (w 0x1b0637c86c096c7 0x247244bc9c3112d 0x247608881150186 0x2d9e42a82af1079) (w 0x2db615882ab10dd 0x258c42c4b6796ce 0x1d3c32c863d0e2e 0x2ab451888450e76)) (q (w 0x16342c0884d1086 0x197442888411592 0x1c5e0e0883d16ce 0x51c050823d167d) (w 0xc9c2bd80670832 0x2a4a0a3c65d0652 0x1f0c42c884d01ce 0x196458283030c7e))) (q (q (w 0x215a4b1c85105d2 0x210c23189630c66 0xc9c428842d028e 0x9243be82450652) (w 0x75c0e9871710a6 0x225c5b3883d0a0e 0xfa44f641478382 0x1064288850f0142)) (q (w 0x254448e496380ce 0x1cec3a78af90f86 0x258c421835f0a62 0x2d6c42c884d0b9a) (w 0x211432c863d0c7e 0x214c124877d028e 0x91442888410e2e 0x20f428381d303ae)))) (q (q (q (w 0x2b540e0889716ce 0x51e0e0889716ce 0x19742c086390dc1 0x218a370c1c116ce) (w 0x18ec0a34717937a 0x1d3e28b86768e77 0x1ce43ac876b0d09 0x17341af85310e73)) (q (w 0x18f431f887310d2 0x21844b1865910be 0x75c435885d0e76 0x91419382f303a6) (w 0x1b8443682490efe 0x225c0e08b670a0e 0xaac38b81470556 0x70444b8b67028e))) (q (q (w 0x74e4e187e8828f 0x1f9415882ab1026 0x199a0a3c1c1028e 0x70634b86930bc2) (w 0x16fc2db8adb0505 0x25c421f89450c4a 0x17120ebc0d3094e 0xf1414186a10a3a)) (q (w 0x25c421f89450c4a 0x2512283c0d3094e 0x34c25385070b4a 0x159c45741d783ae) (w 0x25fc0e045078ad6 0x1f6c07388708383 0x276452c8b2e8dc3 0xb8412d83288e2f)))))) (q (q (q (q (q (w 0x1d6630d85248e77 0xc4c34948978cee 0x19e248ec6670412 0xa045ab861f0b4a) (w 0x1a5a4a8c2e50646 0x19ea34ac6950c26 0x42234bcabb13b6 0x6824b1c26704d6)) (q (w 0x24924bfc027043a 0x5e44bf49258052 0x72e0bd81ca92ff 0x19aa139c17d04e5) (w 0x169c2f8466b8b56 0xdee199837a8be3 0xde22f6c5a70bd9 0xccc1bb43798666))) (q (q (w 0xd66198835886ef 0xd5a1aac33106a9 0x5ec0e743578662 0x7360bd81cc839f) (w 0x17122f7c5a70bdd 0x16942e345c58b4a 0x17262d285c88b8f 0x67a0d0c1790341)) (q (w 0x5e40d1419f82f2 0x6960bc81a48347 0x27924f6c2c314d9 0x169c57649e582f2) (w 0x249e065892694b3 0xa022dac5a10b69 0x5dc0d94a6d8c32 0xd0619683408367)))) (q (q (q (w 0x17521b1c32f06c5 0x168c2eb45d58b46 0x62e0ba818a8baf 0x27ea080c10113ad) (w 0x18fc57849d780b6 0x2b6e2a58a3093f7 0x27f255dc2ed1575 0x193438c49fd8662)) (q (w 0x2b961028ae48e33 0x24fa1e9c54707a5 0x133c1ea493f875a 0x1d2e124874a87ab) (w 0x10ba549c54f1525 0xa242d9442f8a9e 0xed62a883b48b67 0x2361c1750d85))) (q (q (w 0x1a9c00d40018d46 0x1a8e35b80a48037 0x7da052c6b90149 0x1b640fb46a78daa) (w 0xade37882b683ef 0xe7235bc70d0739 0x1c4c1ce46b98e22 0x1da438a83d6873b)) (q (w 0x6e3b2801a87af 0xada351c7650d45 0x1be435f42b78eca 0x1ad637c86b48d7f) (w 0x1a9a052c6f90149 0x1d8435b46a78ec2 0x1b163aa86c48d6f 0x7da36ac7550df9))))) (q (q (q (q (w 0x1c9c00041f78e8a 0x1ae639386b88003 0x1aca36cc6f70de9 0x223c00a46b38dee) (w 0xe9e1d380148de3 0x5219ac3350029 0x1fac00a43318662 0xcae19580148deb)) (q (w 0x52199c3330029 0xe8400a4337866e 0xeb61d680148743 0x5237bc8230029) (w 0x21dc00a46f9910e 0x1c3643d80148dfb 0x52388c89b0029 0x224c00a4713913e))) (q (q (w 0x1c9e43f80148e2b 0x523a2c85d0029 0x220c00a47559116 0x1d9642080148ec3) (w 0x523b4c7830029 0x4c1d840158f4e 0x1e0e3f783b08027 0xec2004c0090761)) (q (w 0x202c3c1400f801e 0x1bc640586f08763 0x1bd23c1c17d13d9 0x1fb419546f582e6) (w 0xcde0bf83368657 0x1be237bc7e10ded 0x1fcc37e46f99006 0x1c363fb870c8dfb)))) (q (q (q (w 0x1c4a388c8170e21 0x203c38a47139036 0x1c9e3fd87268e2b 0x1d523a2c7e90e89) (w 0x1ffc3b04755900e 0x1d963f287648ec3 0x523b4c7790ed1 0x1c6414f40158f3a)) (q (w 0x1de61d1893e8e33 0x2bfa3a5c5690e95 0x193c2d947a7863a 0x15ac2b088a68b67) (w 0x1a8401081a08fd7 0x4c4f347ef8506 0x202e4828009001e 0x208e07b80ed0661))) (q (q (w 0x210607b80ed13cd 0x6f442ec64d0a7d 0x21ee377829090ef 0x21fe26a84dd001d) (w 0x1714441c2230cf5 0x10fc1e2861d110f 0x222e25389450872 0x275c0f882130349)) (q (w 0x274a447c1bf0afe 0x34437b48938392 0x16441cc489b8186 0x11ac450489f882e) (w 0x18ac45d493f88ca 0xd7c42649d78c5a 0x173442649ed9086 0x64c1414aed90a6))))))))) (q (q (q (q (q (q (q (q (w 0x214c2ac884a95e3 0x219c2ac886c95ff 0x22d42af88f296af 0x1f4c2af87ca96df) (w 0x15642b288a696e3 0x219c2af885e96eb 0x22ec2af88a096ef 0x22ec2ac88c296f3)) (q (w 0x15242ac88f896f7 0x27cc0dd833496fb 0x221e443867696ff 0x10fc4b884270661) (w 0x18ac317884a9703 0x10dc1e288869707 0x210c2af884a970b 0x3dc07686f6970f))) (q (q (w 0x3dc07687649713 0x1e9c18683269717 0x96459947a7967e 0x2cce194832304a2) (w 0x9445c6c305064d 0x14025c7cb33167e 0x1e9c1914b918912 0x41c57b82a48f4f)) (q (w 0x1acc0414af78c9e 0x8c411e809a8107 0x2e4e015827e8d67 0x824572cae504d2) (w 0xca41918abb0462 0x25fc0a74b9592a2 0xfe41c44b97850e 0x297e52f83889733)))) (q (q (q (w 0x9fc1e4821f0b89 0x184c30c86790cf6 0x19ec10c89da9737 0x197c34949db8cfe) (w 0x2e561728b94973b 0xa04015821f0341 0x19fc33d861f04fe 0x9a45728280973f)) (q (w 0x964128820895cb 0x2e8e17d87cc9743 0x2e962e681ad0a59 0xe761f983f70739) (w 0x1a3a1f9c61f0cf9 0x7621fbc5cb097a 0x1e525d3c17702ea 0x2ea640989051742))) (q (q (w 0x1dfc43587e91741 0x2eb64bd84fe9757 0x99c08283070545 0x130427f41058c9e) (w 0x2ec63238b9c975f 0xf9c5d9c4e31015 0x2ed63238a771762 0x2ec25dbc04903c1)) (q (w 0x2eba276c4ed061e 0x9640404baf891a 0x2eee1e380809773 0x1a22297c1ad0a5d) (w 0xe525dec2fb0996 0xf2433d4bbf86ce 0x197c4c88bb51783 0xf2424f880a976b))))) (q (q (q (q (w 0x2f0e32f89910cf6 0x202a5e2c4af131d 0xa4a5e3c4eb09ca 0x3c3894bc98356) (w 0x14aa5e5c9090012 0xbdc3434bcd8b9a 0x2f3e4a7868685ef 0x279a5e8c4eb08ad)) (q (w 0x115207ec0fd0206 0x2e725e9c64b06d2 0xb944f04bd5862e 0x2f661f7870e97af) (w 0xe1a5edc2e51489 0xbc1984bdd86c6 0x2f862df81a097bf 0x24009800f0df1))) (q (q (w 0x2f96211898c97c7 0x1d725f3c64f054d 0x205c56e4be98e12 0x5e45ef4add85ca) (w 0x10ec1e184b897bf 0xbb42df899097d7 0x2fb6009833285db 0x2fbe2ee81c30a75)) (q (w 0x4c004800f0e4d 0xc141904bf191a2 0x2896512838897e7 0x1a845534bf58a06) (w 0x2fde4ae826b018e 0x115a513ca270a09 0x77a07ec0fd178e 0x108c5e94bc78e6e)))) (q (q (q (w 0x15dc1b4839897a7 0x100c206880a97f3 0x10ec1e1835697f7 0x140638bfd8872) (w 0x3006331867897ff 0x2f7a5d6cbad0d0d 0x1bbc39f4c03801e 0x1324260870e980b)) (q (w 0x24240098bca8983 0x1a661f186989797 0x90c557823f14c5 0x94c10442439656) (w 0xfec5fa425b84b6 0x5f40bc827e980f 0xbb617683029813 0xc82605c61f0505))) (q (q (w 0x289427d4c0d84b6 0x1f341218786944b 0x2fb2607c7f71182 0x1c525f6c36506d6) (w 0x30464808013001e 0x17f4609ca650a01 0x305e211895c982b 0x278e4f18359072d)) (q (w 0x10ea60cc3db0731 0x2e4c14040c7818e 0x306e11f85ec9727 0x19aa14acc050529) (w 0x10ac19a466b88f2 0x13fc4bd8682980b 0x30762f0869092f7 0x307e2de84af1291)))))) (q (q (q (q (q (w 0x3032610c4350509 0x2f8413f4c0d95ca 0x184c30c86791726 0x308e1e2835697c3) (w 0x21d22eac7430ba9 0x1d0e197832d06fe 0x3096050801d013d 0x14ea613c1b50541)) (q (w 0x18f4545c5391516 0x30ae05781309853 0x1d72616c3f909f5 0x34c1404c2f8e62) (w 0x30ce07384489863 0x20261ac2e50501 0x7604f80a1003a 0x137c61bc4010a1d))) (q (q (w 0x30ee31d881c9873 0x3440678c3d904e 0x3c437b8061022e 0x30461e4c3f81d6) (w 0x45402c86f71136 0x30f661f8b170222 0x19742c386391059 0x2a7e2e68a9e987f)) (q (w 0x310631e85ed0d21 0x16bc54f8245064d 0x2e5441c4a9f89a2 0x20a4416883b153e) (w 0x26f42a285870c7a 0x1f84419865d0cb2 0x30f43e08993106a 0x30fc40e89fb105e)))) (q (q (q (w 0x20b431c881c953f 0x20e2621c65d0b0e 0x310c1728c458c62 0x9141948587105a) (w 0xec04a4c478cba 0x312e1f4823d1893 0x202624c3e91891 0x85c01283cb028a)) (q (w 0x312c012c09d0142 0x143c2888117022a 0xca20a2c41900ce 0xf2e0fe82b904ca) (w 0x270c625c9f70635 0xf2e4c981450796 0x3724fcc5af13f1 0x2e546214c4d8e0a))) (q (q (w 0x20ec2e689f91072 0x20b462383cb061a 0x15142bd8587105e 0x30f454f82f30cba) (w 0x1f844198993106a 0x27e6315882c8797 0x1bda54fc3cb106e 0x44408a80c100b2)) (q (w 0x16dc1608678987b 0x8c455d82650412 0x1f8441982e50652 0xd345c48af29887) (w 0x187c29085250ae2 0x84c33c86130c36 0x2cfc10483290b86 0xab440f830505fe))))) (q (q (q (q (w 0x2a7c0a28c43103a 0xf2c41b87e11066 0x1840678116828b 0x20e2579cc3d153f) (w 0x20dc0a28c3d8c52 0x18b441341458796 0xab440e8bf7188f 0x2e2437b881f0166)) (q (w 0x44408b806100b2 0x313e1e588370fc2 0xf2c628c629106d 0x2e240688c4698a7) (w 0x2074156881f12ca 0x20e41918b3f05ca 0x20cc0a28c4f18a6 0x5161e588370fc2))) (q (q (w 0xa7c0b183e90125 0x1bdc054830702be 0x44408a805900ce 0x1bda049c0f3162e) (w 0x2bcc627c0eb01e2 0x207c156881d153e 0xf2c41b81450126 0x2ccc55d82648127)) (q (w 0xb9438b89d912ca 0x2f5a0a2c7e11066 0x5160a28b89019e 0x19da1e5c4a7087d) (w 0x2c03649d98b6e 0x44408a8af381ba 0x19243d34c53962e 0xe444d47a78612)))) (q (q (q (w 0x108c088811508b6 0x2e3262ac64f01f6 0x2cbc16d8b3f04b6 0x270c3178836965f) (w 0x920a2c145103a 0x3c02880890812 0x33c19186f71886 0x25441728b950182)) (q (w 0x12ac24e87e11066 0x2c642954c3b9876 0x20d422385cd0e42 0x180c25e846306be) (w 0x20ec2a28829105e 0x25a431f85110a1a 0x19644fb865d137a 0x8c434b4c43904a))) (q (q (w 0x207417283230652 0x30ec6218837055a 0x207c04987e11066 0x145c4434093828a) (w 0x2acc3098603077e 0x20dc32c865d12d2 0x14440eb881d055a 0x1f840498827094e)) (q (w 0x682049c145103e 0x1fbc08b4145805e 0x76a4b4c81d1346 0x1c7c22741db8c9a) (w 0x2484417876b06be 0x1fbc41484d11636 0x3ac05880ef0f82 0x248601a80df0dee))))))) (q (q (q (q (q (q (w 0x14aa61dc6311059 0x20e2621c76b160e 0x20da62bc0930c66 0x18d44d14c598c5a) (w 0x10be1af842e98b7 0xde262ec2bb025d 0x116422d84d90072 0x2d4601b8b5098bf)) (q (w 0x31860498c511071 0x25a2631c0230ded 0x209c40e89a31642 0x196430b86190c6a) (w 0x20e462b8c610cba 0x24ac22340938126 0x5b41f6898a92d3 0x10d43e08395177a))) (q (q (w 0x3c402185cd0912 0x161c08a8835110e 0x226c5e280590b1a 0x20bc30980cd0f3e) (w 0x20d24c5c6590c7e 0x1c842c08b19179a 0x151431c8447105a 0x262c412846706be)) (q (w 0x20a4543863f105e 0x18d441c89bd0cb2 0xab441b89f71076 0x28a24c5c0931056) (w 0xfec543882f06be 0x119c324864d02e2 0x14441282a50ef6 0x4540248059006e)))) (q (q (q (w 0x34462a8b891052 0x2c86066879f1136 0x262c41b86170cb1 0x248c344498b855a) (w 0x1ca41af894f105e 0x131423385031452 0x248c184883a9247 0xbcc0b883fb1247)) (q (w 0xe4412829f0ef6 0x12402c803700a2 0x20a408a86190c46 0x207c62a8b891642) (w 0x344049882b1316 0x1514066879f1136 0xab432e88369317 0x188c4914a299316))) (q (q (w 0x31544148b210c32 0xa7c17980390092 0x3343cf8171006e 0x2094028877b07f6) (w 0x207c5c4811500b2 0x20ac44d80d11452 0x19345a849238126 0x157c417882d0a26)) (q (w 0x26b441b4b218aa6 0x16441289231642 0x28a440f8b89022a 0x248e068889b1316) (w 0x122427eca0309f9 0x10fc26383fb02de 0x1f0423488250ef6 0x20a4030805d0046))))) (q (q (q (q (w 0x207c62a8b8901e6 0x45c049882b055a 0x262e491811101be 0x1962514c9f71075) (w 0xfe45124b2196b6 0xd5c2338581106a 0xe3c24483c3104a 0x2a1c21d84390672)) (q (w 0x1bdc07784271052 0x19742a289f71642 0x12401a898b106e 0x20ac49181170222) (w 0x280c27f49238126 0x280e61785029317 0x2cfc19086011321 0x45a300ca770bc2))) (q (q (w 0x24ac48c4b2180ba 0x3ec4f9845a96a3 0x2e2602c833493e7 0x248e491863b104d) (w 0xde2617c38d08b5 0x116c22c8c5587c2 0x45262bc6410856 0x31960288c6181e2)) (q (w 0x1412633c5cd0d11 0xc8a634c5fb14ca 0x452635c73b0606 0x31be0288c6d81f2) (w 0x31c64128553105d 0x2e6a639c633104d 0x2aac32c4be197c2 0x20dc63988391557)))) (q (q (q (w 0x311e491881d188e 0x207261ac6191869 0x512639c92305ca 0x19e45ae821f0a3a) (w 0xa04143861f0c4a 0x207462380d318e6 0x146c0d041459246 0x3c40884c73805e)) (q (w 0x1c044b484c70f82 0x20ac233835f06fe 0x2d7419c80d30126 0x31d6491881d188e) (w 0x3e422d80390225 0xfe437b8c751052 0xa0c417883504d6 0x146c58d8581104a))) (q (q (w 0x24c415834906a6 0x2d7432d854501a6 0x31d66238923103a 0x1bda63bc0f90225) (w 0x44457a8117006a 0x31e60698625084e 0x45a63dc1451879 0x45a63ec111006a)) (q (w 0x31d461d4c7f8046 0x311c63c8c7b106e 0x51441c8923103a 0x444490811698eb) (w 0x190c31e881f1076 0xbc3508aa7104a 0x34c3f08b5d0506 0x31d462886170c32)))))) (q (q (q (q (q (w 0x20e4491881d188e 0xfdc2954145828a 0x6821fbc35f1232 0x248e14189218d42) (w 0x19f2553c5c30cf9 0x18bc40e4c478432 0x16ec0cd852098eb 0x31e60b6898a8b77)) (q (w 0xc8a63dc5651069 0x144c2904c819486 0x32162c086569907 0x321e064805d0219) (w 0x116a188c23f0621 0xbb43004c898846 0x322e1af844c8c03 0x1cca646c0410399))) (q (q (w 0x25ba647c2d91742 0x17da648c2eb0966 0x2a2a649c5cb048a 0x2a2e31f856f0a26) (w 0xf5a64ac2190641 0x24ac2e8835d07aa 0x16dc4b38c8487ab 0x269e4d385f487af)) (q (w 0x10da64bc5cd1582 0x323c5954c998846 0x1a5411a8ade9657 0x323e399830f0646) (w 0x31ca64dc63d1739 0xd2421b4c738d42 0x327e495844a993b 0x328652282ff13c9)))) (q (q (q (w 0x19fa651c701070d 0x41c6444ca5894e 0x32a620b850e994f 0x2792655c177051d) (w 0x32b61948323057e 0x32be21b802d0871 0xa1c140826b17bd 0x1344354844e9963)) (q (w 0x32d6054832a9967 0x163c444852f1041 0xdfc1fc88910aea 0x1c1c196832f0a8a) (w 0x18cc43c4cb79632 0x10e46578cb49973 0x2a2a241c47b0906 0x18ec41f4cbb8b96))) (q (q (w 0x21e43198899139a 0x120e23d84850906 0x59a242c5e10d29 0x32d265ec6950482) (w 0x5bc5294cb581a2 0x39c2638c78997f 0x3306057811098f3 0x2252661c6291131)) (q (w 0x18b443c4cc58c5e 0xcbc2b28a60998f 0xcbc4a94a61865a 0x33260ca828692a7) (w 0xcbc51a84c50d51 0xa44a04ccb88d2 0x142a4a0c32b0256 0x32ca285c4d90802))))) (q (q (q (q (w 0xcaa666c0e7065e 0x101c667c0130012 0x334e44683bd19a3 0x335628783df02cd) (w 0x335e15d82e3025d 0x67466cc62b1109 0x32d41958cd7050e 0xa041728cc299af)) (q (w 0x2d665a8cd7016a 0x116a52fc3fb14bd 0x87c0cf4cd78c96 0x3376175867e99b7) (w 0x14ba4c6c64b1319 0xbac33d452f865e 0x338612f889099bf 0xa1a668c41119a1))) (q (q (w 0x2d441f4cad995a 0x120c316862f10f2 0x2fa65f48652816b 0x10ea671c51d0879) (w 0x13bc34a4ce58692 0x12cc33e4ce78bbe 0x197c174867899d3 0x35c1954ceb8b86)) (q (w 0x21ec3924ced8152 0x1e0c06a8cac90f7 0x18ec43c40d585d6 0x276a656c4b30f07) (w 0x4c439983230462 0x1fb4656867b0cc6 0x2e4c41f82eb111a 0x120c44682eb01aa)))) (q (q (q (w 0x102428740d58656 0xaec15f8322995b 0x35624180d5025e 0x33be22c83e108b5) (w 0x1162678c32f0895 0x1940864cf38c82 0x2bc054811099eb 0x10ea06ac0d519ef)) (q (w 0x2fac4e84cf98786 0x33e421c4cfb8846 0x2fae5f5843899f3 0x297a305c5dd0c15) (w 0x21d43c0846702e2 0x45c024806100ba 0xcd4196865b0a8a 0x2fac43e8617016e))) (q (q (w 0x1e9424b8cb519f6 0x297e44088990fda 0x18944938635107d 0x33b45ac80d51132) (w 0x225406a8a5f0656 0x33b46608483016a 0x2d444a848314be 0x155c2974a5f81aa)) (q (w 0x22343f681c09983 0x226452f8cb88383 0x22346684a5f81aa 0xb1415f869299a3) (w 0x10fc05b894099db 0x21e465a84a90872 0x33dc09540b78c66 0x2c5c19540b7816e)))))))) (q (q (q (q (q (q (q (w 0x2dc0ac81110152 0x2de06f81148153 0x28fc3a18cf10722 0x1734295873d0e12) (w 0x19741f68cd31122 0x2a4197850d0a1e 0x18fc44e887d1112 0x226432c863d0c82)) (q (w 0x5662a2865c8153 0x18c444240a98152 0x33de17983269283 0x17ec3428cfb848a) (w 0x27c458c87490eda 0x18fc44485cd0a56 0xfb466988910cb2 0x1514197850d0a1e))) (q (q (w 0x310c5604cd38cba 0xd5a621c32f0b9a 0x32d4252843b16b6 0x144443a846310f2) (w 0x224466889930b02 0x185c31f88891886 0x15144de865910fa 0x227466984bd0cba)) (q (w 0x225424180a913ee 0x2a652f80d5016a 0x2d622a804308b1 0x171206accb91131) (w 0xdc422b4483878a 0x2d2081c10314bf 0x148265ac6410846 0xd542914cd38b6e)))) (q (q (q (w 0x143251cca3919fb 0x18dc4424cff88f6 0x1ece17287b29a03 0x160432e4d03911a) (w 0x3404681cd031a0b 0x329406c8c5c9a03 0x144262ec4a7128a 0x2c3bc8c5d0c06)) (q (w 0x34c4454603894e 0x340443c865d0c06 0x180e440837d1a06 0x184c1ab83c50ced) (w 0xdf425386591566 0x170415d8ca49567 0x137c240800f025e 0x39c3e3850d019a))) (q (q (w 0x51c39f86ef0526 0x162441081ad0a5e 0xc005888d1566 0x22442a78881094e) (w 0x12042864c5d9112 0x19ec15d8141025e 0x2c62e86550c26 0x195262ec881094e)) (q (w 0x25141e586170a2e 0x129c62e86cf1116 0x16f41ab4c5d9102 0x129c4a283cb0b6e) (w 0xaec0a0812e994b 0x1de46528ab31362 0xc00584a718ba 0x3a0a0c88106fa))))) (q (q (q (q (w 0x144424083db0822 0x5043c14ab38a1a 0x59a0a0c603107e 0x137c04882bf01e2) (w 0x12a4007812b025e 0x11ec3198879094a 0x180e440800b111a 0x224444e854f1885)) (q (w 0x143455984bd09c2 0xafc6204783911a 0x4c427b8201058a 0x1444559848107b6) (w 0x1e0c162c00b0a1a 0x22340a088990c06 0x50643e88891102 0x180e3478c1b0d25))) (q (q (w 0x223416247838c7a 0xa0441f42c59102 0x12b40a188990c6a 0x4c409582c30576) (w 0x220400582c508f6 0x9241e988848257 0x1e042c38891035a 0x90c32e89931042)) (q (w 0x1fb431a883f12e6 0x120467f4143911a 0x226461c8b15001e 0x21d4095888d0286) (w 0x2c0c44488810282 0x50e42d80a9137a 0x19542c68c390f05 0xb0e270863d0cbe)))) (q (q (q (w 0xb1644c85871281 0x227431e82c30caa 0x50443a812b0286 0x216c4de80a91102) (w 0xd2428f412b9606 0x50e02c8c608283 0x56429742c38152 0x131c22787211632)) (q (w 0x20821e9c0e7065e 0xb0c3e383d312e6 0x222442d89bd10fa 0x702161c12b1606) (w 0x2740508ced042e 0x1e04448863d010a 0x12425e87c7113a 0x28d41f683fb07f2))) (q (q (w 0xdfc1c2891912a6 0x330439e8709147e 0x119c196832f0aae 0x28d44fb889c8383) (w 0x183a10bc467065e 0x172c3c0889104c2 0x14ac1f683fb07f2 0xf4e196832f06fe)) (q (w 0x172c29981a703e5 0x1e0413080530c1e 0x224419783ed07f6 0x2c6465b83d30a9e) (w 0x119c10b87210e0e 0x13862a78ce080a7 0x82415d82bf0641 0x7cc0fa81b70322)))))) (q (q (q (q (q (w 0x152c442888d0fda 0x14c1c0804909c2 0x1c1c58c8cb707a6 0x70441082170e42) (w 0xcbc161887508ce 0x26f443e80a9065a 0x4ac581888910b6 0x2a602b81f280a7)) (q (w 0x21e4095c3491549 0x706315862d110a 0x85e530856517d1 0x277a15dc4231789) (w 0xe0621182c3819a 0x20fa1e9c96b063d 0x187433d44e18c5e 0x195631688948a67))) (q (q (w 0x25424efc0570219 0x226441f8a6181a6 0x2ace3f686290c5e 0x14c44a865510f2) (w 0x22141728cc880a7 0x2fa6314862b1132 0x19fa60dc36d072d 0x34c6634c4196e6)) (q (w 0x317612f86109887 0x10fa652c00f19a1 0x33460698cb78692 0x304135842b0171) (w 0x109c21c40b981de 0x33b6331825a99c3 0xc9a667c00f199d 0x300267fc1ef046e)))) (q (q (q (w 0x22346524c018b6e 0x34061de8ca5880e 0x21f43e380e7089d 0x12f41978a0f09be) (w 0x333e4468cce9a07 0x34046678d030a1d 0x297e07c8a5e9a03 0x148a681c42719c9)) (q (w 0x18744e64d078a26 0x331c66184a70d9e 0x342e12e83289a13 0x333a621cc431a11) (w 0x1a52684c4d309b2 0x1382686c3db07ba 0x187433b4c439886 0x343e1dd83bf086e))) (q (q (w 0x24e0a389730125 0x144425284ab01a9 0x21d4660888881ab 0x2252688c58d0aea) (w 0x2252689cc430cb2 0x225268acc430cba 0x345e44e8c4313ee 0x333c07384df0f8d)) (q (w 0x144425e8477089e 0x28fc4de887d0a1e 0x345c2e6852b0e7a 0x310c44a885b065e) (w 0x345668a854501aa 0x345468bcb031111 0x340268acc43112a 0x1f1c287851109ae))))) (q (q (q (q (w 0x27dc43e889d15f2 0x1cf458c8a3f137a 0x21d44108cc1035a 0x222432e89930b1e) (w 0x216c68a88911592 0x35606a8c43112a 0x2502195c0c30655 0x33040d388891596)) (q (w 0x1c0436989f103be 0x92402783830e16 0x224443a87810ad2 0x3294200840907b2) (w 0xfb4196832f199e 0x126c65c470b828e 0x14c3098617090e 0x225442d870b1a26))) (q (q (w 0x17e2385c0d51886 0x9242e68cc11352 0x224443a87810ad2 0x333c65284010812) (w 0x216c33b84870b5a 0x2f1a243c3ed00a6 0x15a41248cc1009e 0x102444888750f02)) (q (w 0x12746678ca50802 0x227444481ad090e 0x184c30b863d0c7e 0x216c38588991a26) (w 0x51c06a8c43112a 0x1f1c17d8ccc890f 0x333c26a84d7113a 0x121c68483db10fa)))) (q (q (q (w 0x1972243c0d510b6 0x18e441f470b8b1e 0x45c2c480d3110a 0x118c02488790cba) (w 0x1cf438487430706 0xcbc1be854f0a56 0x1734320887d065a 0x18fc444863d113a)) (q (w 0x26a44b988749353 0x121c41080d507da 0x2f1e62188951a26 0x20845e3870b1121) (w 0x121e6218895090e 0x310c44a89a90cb1 0x2244205887507da 0x26a606a84870822))) (q (q (w 0x345a44cc9411131 0xe0c38089f11982 0x26a44108569009e 0x225442d832d065e) (w 0x102c43a83ed1886 0x104c3c084111122 0x21f206ac0d5090e 0xe0e3a18467137a)) (q (w 0x354440837d07f2 0x2222243c7070a8a 0x164c2bd88210a5e 0x216c58c848710ea) (w 0xb945f044878a8a 0x18e441f86590af7 0x164c2c38885058a 0x17cc5818598858b))))))) (q (q (q (q (q (q (w 0xe0a4a0c1d1058a 0x2224660873d0e12 0x151442d89410ade 0x2204162887507f2) (w 0x197c1fb438381aa 0x1c0431e89f11132 0x119c51a8743113a 0x162444489bd10fa)) (q (w 0xfe41c188210afa 0x121c39082c510ea 0x354440832f0a8a 0x10ac4c642c58cba) (w 0xfde4be86888707 0x121e16289931121 0x21f444e84c51231 0x1cf451f89bd13ee))) (q (q (w 0x15d441088891a22 0x220442d865d0b1e 0x21d4162889101aa 0x1ec05142c5890e) (w 0x100c3074415882a 0x18441ee8608890f 0xb1431588948aeb 0x22665b584e08e87)) (q (w 0x21d43a188850692 0x225406a8881042e 0xd241c94941858a 0x26a61b284030b06) (w 0x226616288991129 0x20825e3c5e30c11 0xbec0ca8a2d035a 0x192c3e385211112)))) (q (q (q (w 0x116c25e84eb0c2a 0x2e41d380f908ae 0x216c3f6862f107e 0x16dc162889500a6) (w 0x28b6494889d1122 0x22243ab89f10a5d 0x16142b686531042 0xb1444a885b0a8a)) (q (w 0xf8c1ec86068a5f 0x22641a9852f145a 0x250444884230b6e 0x3364257849f199e) (w 0x336244cc2c5112a 0x14be16288950a5e 0x22741f685df0c0d 0x24ac3848a3506fe))) (q (q (w 0xcbc32987570eba 0x225406a8881065a 0x1d0c44285b7058a 0x14840ca84e0865b) (w 0x154c41088890a26 0x22142db832d0ad6 0x14bc16288950e86 0xcac672432d9122)) (q (w 0x18841b3802109c3 0x147c29383930736 0x100c2db86078692 0x14bc196887519b2) (w 0xcb616288951122 0xc3c0b483eb0d29 0x227425e80df00a6 0x28d42238cf10f8e))))) (q (q (q (q (w 0x14e3ab892b12a6 0x339401080590655 0x149c1ec8621072e 0x5a61a486070a3e) (w 0x164030893b09c1 0xe4c1cb83db07ba 0x67c50e432b8692 0x2d7430a806b00c2)) (q (w 0xf6449d868f0736 0x197c19583e107c6 0x5a60b485c30692 0x1e0403384050735) (w 0x5a444e8a4d02e2 0xcbc3a188850692 0xcb410b88750912 0x12cc3d2889910fa))) (q (q (w 0x2204257849f199e 0x5a6162889501aa 0x5a42a280530ca5 0x2204197889910fa) (w 0x216c162889501aa 0x14e257849f199e 0x208441f80d317d1 0x225402982af055a)) (q (w 0x2252029c85b058a 0x5a643e82c50382 0x115c02c83db0729 0x10d41d381c181f2) (w 0x5a41b280d10186 0x11cc234887510fa 0x127c2578ccf00a6 0x225406a88810fda)))) (q (q (q (w 0xb1444a8cc3058a 0x5a61bc845480a7 0x331a10bcd0d0c19 0x14e162889500a6) (w 0xcae1628cc31129 0x25da196c2c51989 0xcb441f832b00a6 0x14be172832289c3)) (q (w 0x138444e8ccb05e6 0x2204195832d107e 0x356162889501aa 0x2742195c0df0525) (w 0xd2464c432d81a6 0x21e4196883e89c3 0xb1444a862d0c5e 0x14e06a887d00a6))) (q (q (w 0x147a06ac42908b1 0x1884162c52319b6 0x1a3e20b839a8c0f 0x340a3a1c1bd03e1) (w 0x16408a47818186 0x14a3e3c0f70f4b 0x197c4ec47ed9386 0x21d60358a1290b7)) (q (w 0x10da43ec309053d 0x129c4a44881894e 0x22260de82a4910b 0x44a448c0d30505) (w 0x27ca44cc023005a 0x227632780370072 0x225249dc3a309e9 0x193c54c49419386)))))) (q (q (q (q (w 0x27ce0698bd692a7 0x2502516cc951321 0xa0a4a0c0531566 0x45251ac1950182) (w 0x1fb432a4a4d80d6 0x67a32ac94110f2 0x192453f421d843a 0x4a609482c68fdb)) (q (w 0x22cc46b8463118d 0x24009870c858f 0x1c3243cc8c1001e 0x30124a0c0c1019e) (w 0x192c22b845906ea 0x654134827e94ff 0x265e12589969533 0x2ace0dc824f03e5))) (q (q (w 0xd625f4c64d0541 0x2f92602c02d086a 0x193451d4be58c96 0x310e017819e9477) (w 0x4ba43bc51310ed 0x102c0074c99857e 0x159447c4ca58802 0xae41044cb98aa6)) (q (w 0x330633d86770446 0x304648080091821 0x330e015801f03d9 0x10ea0b0cc9902c1) (w 0x140a64cc6170186 0x21da662c3fb02de 0x12944c748778ae6 0x3a45e4818a931f)))) (q (q (w 0x1b6c36b80010d8a 0x9041f585ec8317 0x2b6c4c1844c8483 0x1fc440283eb86be) (w 0x1b160bb85930afa 0x309a14ec0cf0539 0x132c27f4c27860a 0x332e3188800998f)) (q (w 0x332a518c1771461 0x333651888050ade 0x16046654ccf93e2 0x336e07d845a99b3) (w 0x270c678c6291021 0x36e06d8af09a03 0x20424e0c1071381 0x578c9c30c5a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(13,126033025614159698469126149),(14,62871669684270893469147278),(18,8154397711225463095432),(41,1491011),(56,25942836127355921462632720756362311845709443399697),(65,15089787958356128948230),(73,136904298799161),(82,1950072933779144723),(84,1044931881915957383),(90,1108007568553951367),(91,1114135),(92,118209647952019),(99,959382182505652371),(106,1108007568822427798),(109,959366238378991749),(126,74961333834901890245099640),(127,118210789040275),(128,100616656642183),(129,999917328669073543),(130,118209782390943),(143,17613853160286055090968586459025743899),(147,8117553784115361456276),(148,75564874335441879278280851),(149,1031442526463664276),(157,1967621539120760195798232924848140),(158,9408911461862038323366),(160,8707908163813708046537),(161,13490184327),(162,11274756136),(163,15099961385),(172,2039913),(176,549711270947250233615007760526),(178,67103426624814251014062222),(180,609136020754357694537387278470),(197,231979223440663917566649083371292929872521800282423300),(207,810742502202318980),(208,1026915284316102788),(209,1026919682362613892),(210,1026919682631049348),(217,10847144907794660253702),(224,7933032307332180639879),(228,9408893424920318804130),(229,1035927981531660455),(230,1035923583082487942),(231,1035927981531652230),(233,16711442486),(235,9335065928323327918242),(237,1040432131183132807),(251,14794766160564486242338),(267,77077913403062605470744752),(270,810740302977540228),(288,131957436235919),(289,1053941829479948433),(301,1085496165540438178),(313,837769598330101906),(317,614066016741436868714337738807),(330,13245041498890371907606),(332,1139548160853319868),(334,125906229543045),(335,104465886920854),(339,1107989974220185750),(347,1878035133500973082),(349,1139528917520589001),(353,139102516822173),(354,70126147164355531113824388),(355,9298122900031526633561),(367,9335106447525364908189),(374,77078356138430072796651682),(376,194072325898302),(379,1720444882952609823),(385,1148546560659128482),(392,1108016912255041711),(394,1107986125795221654),(405,1396198901371297830),(406,120960709206197),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(416,11953940565911115702276),(419,13490167941),(426,954875284611965060),(427,1026932878649892996),(428,1026937276964839556),(433,12027736550504854511622),(443,963883583378350214),(444,1035941177416278150),(445,1035945575865442438),(448,139102651064477),(449,1040449724912681107),(462,123314603042287727034376258),(464,923326993851793540),(467,932334193106534532),(470,986377388634980484),(472,119860593524899),(474,1416267480067650669641118391654492923136122914),(485,1139534415078654100),(489,8633922999994583105695),(490,8376949637233741160043772073599049),(491,1139547611097506012),(501,255046176938117856474140295190),(505,1139540462862303411),(507,314470019017617729175188652064),(522,8892253978219175354504),(535,2576145825245727513670405222178824),(555,122060220711062),(558,1013428127551529110),(577,1080994217999245484),(578,1148550411030347951),(579,8892402627796560060592),(588,1040435979809628310),(600,959379434061930644),(608,119688342092277903713206338),(614,11208409223),(624,1031445275377049801),(630,140204712845471),(632,9371954918370892693659),(638,240188780772721991279926575126),(643,1080973869852729385),(645,1013430876867518665),(663,16980099253),(665,139102986592444),(698,1085497268139319472),(701,1139546510713069736),(729,8486470663287281696936),(730,13429788191944442740780),(733,8892375604550803300525),(738,1080994217999302828),(739,1135039063399170220),(740,1135037413527748780),(746,14462814868921438027822),(747,13503584176538181550126),(758,1080995317645164718),(759,1144046262788145326),(760,1144045712428351662),(768,77078356160951922109882530),(769,77078245480486929828659406),(771,70126147096801536703266948),(773,72846488539946319787458735),(810,67),(819,1148555905367113890),(820,9076816018191838306482),(821,1144052860663341242),(837,1616862092597116990),(839,8892375602350102446216),(842,140203706269886),(843,626468390156264043585507541154),(844,77078245480477032680317118),(845,14351864145614343290884),(846,3481897),(847,14647012050793696116740),(848,99517749108884),(849,1878015339741216787),(850,15089914065743839068194),(851,14499618255385133416482),(852,188574767759422),(853,123709488234655),(854,188574767890526),(855,3547445),(856,1860017436120891414),(857,860283745827127432),(858,3547409),(859,14499618272979467206722),(860,14942340130748496445506),(862,136905774579798),(863,3547421),(864,3547423),(865,28318010464902690997973752921428594540161706016772),(866,5050896922448415467178689846075414),(869,2531625),(870,3449129),(871,1139534415078768788),(872,2695465),(873,3547433),(874,3252551),(875,14610298719827390726178),(876,3350847),(877,14905446625006743552034),(878,16712007895),(880,9297978755151536250903),(882,1031427681043259565),(883,8855256897381701705751),(884,3137847),(887,3547447),(888,129202415255684),(890,80273342496803),(891,756685010740740136),(892,1026900988382969956),(894,900800198816596040),(898,963870386419851397),(899,3481929),(900,3514697),(901,16712081577),(902,954843394345042004),(903,14610298737421724516418),(904,1134987379439861884),(905,1143994578694602878),(906,1080944183911415920),(907,1085496165339144354),(908,8634116662475879710870),(909,2810153),(911,3449175),(913,26599578080273431238328342),(915,963850593599782998),(920,3514721),(921,1053939080700879005),(923,2941225),(924,197370860912702),(925,16174719149),(929,8560329682331811217544),(930,819735405523927094),(933,34156139297190099395354641),(934,3481969),(935,9335178529312350109893),(938,1035908187637710950),(940,1130533264211607716),(944,1008886589873487968),(945,3416445),(946,810728206269186100),(947,1013430327111630998),(948,657604719426961424),(956,9335137989768207048904),(960,125908377215123),(961,77078245493997728710770894),(966,8855464055267173736489),(978,13490110599),(979,1148557008905363618),(985,9335174029561349021877),(995,13490380935),(996,711649014467035166),(1013,1026930674324283433),(1014,9408965508355497320607),(1015,8412530547011919970441),(1029,1117012568181407864),(1041,887309742778802308),(1056,1116993323036344440),(1069,1148557009375502556),(1070,8560329705973257527462),(1082,132504641413286),(1083,1040457421293019305),(1084,981901280825409620),(1085,1544768760807088150),(1086,140200014823574),(1087,9408893443614701092999),(1088,1139534415078768836),(1089,1139548160584810669),(1090,1148557009039925461),(1091,9335178533160573698252),(1092,9076838516396282683542),(1093,9335133490567028842644),(1095,571997214337965579348380541060),(1096,117110136520868),(1097,77077654900915705845399702),(1099,9335115476717939490980),(1100,13221675141),(1101,959359089606967336),(1102,118209782030471),(1103,8892344063958369771656),(1163,954873080286290009),(1164,12618036870511575359561),(1165,1008923978503233625),(1166,631423777607526361175199858847),(1167,846776247090651269),(1168,68915450241121649538793604),(1169,8412530547011919970436),(1170,108313439240333),(1171,12148162717),(1172,1148536116574019782),(1173,3383639),(1174,2089320948503085798949074168365064),(1175,1544791853705510950),(1176,255044061096568090691153240086),(1177,3383607),(1178,1720444883153903647),(1179,11437553313642615005225),(1180,1720444884228038718),(1181,9371954918370355814558),(1182,125356406186036),(1183,954873080286224471),(1184,954862636805177428),(1185,9187564044322738249780),(1186,1139540462862508180),(1187,11437373172956122243103),(1188,140204713017564),(1189,1148539965200285846),(1190,139100503318690),(1191,3383679),(1192,139100368945300),(1193,999917329071923350),(1194,14429905059),(1195,4685896381471549538326),(1196,4685864854623950921759),(1197,959382182840926341),(1198,959382182841196677),(1199,981885336094474395),(1200,8744567407048492089396),(1201,7896021713497137275014),(1202,12282355862),(1203,139104798736604),(1204,1860038329056813126),(1205,1053947327709200543),(1206,71335183677954748686180521),(1207,140204712886460),(1208,120960574963893),(1209,16711753897),(1210,810713908456620072),(1211,140204712886453),(1212,240188780625143531241661005846),(1213,38387453493361539474456608),(1214,14130642861308324216864),(1215,125355601207437),(1216,54407196473381263413510174),(1217,2941271),(1218,76473450466229846103728329),(1219,8707894651363880632489),(1220,1589822351414583366),(1221,29319919527920164950769686),(1222,1040449725517078678),(1223,1013427028241260745),(1224,140204713017532),(1225,16712081609),(1226,81919253839900),(1227,1053944579265732770),(1228,954868135906754644),(1229,106389051217826614903808017),(1230,16174776489),(1231,9335178522163913654413),(1232,132506252443849),(1233,756686656652083240),(1234,900801844728102964),(1235,14130714927699797540944),(1236,8892362086054467592393),(1237,819737051435286580),(1238,16712007863),(1239,1116974629257904180),(1240,1139543212245614780),(1241,117110136291464),(1242,1134989028035821620),(1243,1143996227424780340),(1244,1080945831702069300),(1245,2150158270771006118241827568320546),(1246,2040023),(1247,109959216545864),(1248,9076766458802244755591),(1249,2039991),(1250,117110606307475),(1251,132506990543023),(1252,136905708085417),(1253,132503903371433),(1254,139104999932085),(1255,17114202271),(1256,120960709206164),(1257,1148522370866495638),(1258,855784545856962695),(1259,15302557817),(1260,1139548160853319900),(1261,76473192157747075364536482),(1262,314466089898014505589134327839),(1263,92918800089223),(1264,103366375415956),(1265,70126110207819738898301060),(1266,1053947328648847525),(1267,1116972980930379896),(1268,1139511323186667668),(1269,127554691555464),(1270,8486403092793753395252),(1271,1013428126947205270),(1272,3383655),(1273,139102516601013),(1274,9335137999664684245168),(1275,2089209),(1276,125355600846888),(1277,16711999689),(1278,1053966021823094981),(1279,1044934630963486856),(1280,1860038329056813078),(1281,13909281932423809597472),(1282,29319919509905216215711766),(1283,812120101089506725772176728081),(1284,12147990664),(1285,83021986971678),(1286,954846142989500446),(1287,132506252402895),(1288,959382179284066437),(1289,1085478022457639048),(1290,16979984541),(1291,13490110609),(1292,12617900199),(1293,628941247698974383220349649038),(1294,8560320698775009566884),(1295,572005537026596895),(1296,1724930340235698246),(1297,3449161),(1298,2109610787560546446077945300156424),(1299,2109610786955935926285395525107720),(1300,136900472979496),(1301,1148557009711120606),(1302,1148557005952614573),(1303,623994323983129723818510745796),(1304,13208337187767973388323),(1305,9335106447525834768546),(1306,1031423832416919699),(1307,9335097462319832735940),(1308,626467786025566783427505848452),(1309,9224412492627606724791),(1310,15827743316089871466576),(1311,3514711),(1312,255042247670882124157874913302),(1313,210019539738718),(1314,103366375415972),(1315,4685909874676097925151),(1316,1085496165338988701),(1317,29319919527920164951080992),(1318,13490266262),(1319,11474298200596664598550),(1320,1544765462204956694),(1321,106389641527148872540094481),(1322,130870057148278909912268808),(1323,1950092727270432806),(1324,1144046262788087982),(1325,70730683680981960566825122),(1326,812122821504678280811744927752),(1327,122060220784775),(1328,139102516584610),(1329,1053946228801650850),(1330,3023201),(1331,2292179711696774792755625400336416),(1332,812122821652252239999162458182),(1333,314470926191642821510035800095),(1334,135802303979668),(1335,900799097895395409),(1336,8117414155483744444549),(1337,9335097462319832473764),(1338,529886094069927426678065651750),(1339,1148557009711120574),(1340,136353669947512),(1341,8560320698775009263749),(1342,140200014946454),(1343,8523395679379461947524),(1344,732891031327367257607480066056),(1345,8117414156583860076691),(1346,1031445275242299525),(1347,9371909852130196578344),(1348,16712007911),(1349,136905171460325),(1350,4868332964281059952613237246247048),(1351,9933226007),(1352,594278926303840326245927731336),(1353,314470925933316346883594305558),(1354,2548009),(1355,138552693194805),(1356,1031427681311695017),(1357,13490266260),(1358,116560313163828),(1359,13490364549),(1360,38387564223371075324862505),(1361,1044961022799618212),(1362,118211795779732),(1363,9335178527112722612397),(1364,138552827387990),(1365,139104932503720),(1366,125356405858356),(1367,1053946778557366417),(1368,135804451725508),(1369,8892375605646892277896),(1370,1139547610291863733),(1371,9408979016955825922210),(1372,1148546560457719953),(1373,139100369068205),(1374,9076838540034976899143),(1375,7674638264415529607304),(1376,1720444884228038750),(1377,14130714927699528908848),(1378,38387564232378274579873840),(1379,3137895),(1380,16712081639),(1381,1121523316177813670),(1382,8117414164280441471121),(1383,77077839598069161934553250),(1384,1080995314960498832),(1385,9076811512392852299974),(1386,136901277958196),(1387,1108009218089869510),(1388,9298239956233342033961),(1389,13208332683068834390054),(1390,103915996954748),(1391,1053946228331790493),(1392,136905708314825),(1393,8855391997672062066729),(1394,1026924081684324520),(1395,9372081014208897974367),(1396,1107994922022486151),(1397,74960337616136971368841336),(1398,8855473082259450224692),(1399,9076870068535266418854),(1400,12281618467),(1401,4300366066397728973297321344311428),(1402,12148162693),(1403,64986515114354796263473287),(1404,15643410979490822930463),(1405,1085496165674533023),(1406,16174792879),(1407,8855464075059792781364),(1408,1053942929931124893),(1409,2040039),(1410,1053939081371992223),(1411,3449191),(1412,14228414585),(1413,38387453524891684802379814),(1414,314470925970277389024216006687),(1415,68010305438936717872816274),(1416,116558836768798),(1417,123709823754441),(1418,139103322087625),(1419,1228933),(1420,3481959),(1421,16711999717),(1422,138552827224150),(1423,103366241058973),(1424,9933299845),(1425,12148039801),(1426,136351522422869),(1427,12752117927),(1428,1148546559987957905),(1429,1053931383918141585),(1430,1139531664621740180),(1431,1139543212580855970),(1432,1697908742471475222),(1433,1053945679179956369),(1434,140200014921894),(1435,103366240837765),(1436,1116972980930379901),(1437,138550545686580),(1438,1135043455539413044),(1439,1139539361270186146),(1440,16644923517),(1441,1035937873579024425),(1442,138552693194873),(1443,136353669906485),(1444,138555109081173),(1445,9076870068535266418886),(1446,1126029664986824828),(1447,138555109081141),(1448,15237474528978331689033),(1449,8855473099851636269140),(1450,8855401035659521876039),(1451,8855464076159304409142),(1452,117112082432133),(1453,16577634437),(1454,117112082825397),(1455,12618036868861905264713),(1456,136354743689336),(1457,100616455315606),(1458,124807187701924),(1459,1116992775226073129),(1460,8781690634858913120422),(1461,118211795779765),(1462,1116992766971650089),(1463,9371972920119112179817),(1464,8412616104406569263134),(1465,130307229188301),(1466,1026930674324349033),(1467,8412616117600708796470),(1468,8412670170691841892436),(1469,8855464092651978825812),(1470,1080990362527146085),(1471,63777589254200074196631684),(1472,66498779207020607806947460),(1473,15302295673),(1474,626473226597632967273738838226),(1475,8412616116501197168692),(1476,7785431311700773118084),(1477,824257697989820468),(1478,12282364079),(1479,1139539360867434641),(1480,12987503176741796053024),(1481,103366241173637),(1482,9335106468966311461026),(1483,68916889132202542184505492),(1484,812122821762973238486863740936),(1485,9335165022361691324597),(1486,1148557009710989502),(1487,9335079442970970595496),(1488,1053944579265675409),(1489,7822131125818600448055),(1490,108203546837467972772487209),(1491,10920940896786848227363),(1492,1116994974048518160),(1493,837769598127751184),(1494,38386973864503724363726880),(1495,106390158035981287140098077),(1496,1148557008100319422),(1497,77078171589914098054824056),(1498,77078356169944824760729720),(1499,89465565527763906139070500),(1500,7527068804979180544132),(1501,887303695062114436),(1502,14093884489946423025695),(1503,7674777890300112208007),(1504,1139548160584687804),(1505,77078356169943726322843768),(1506,1139527817807634633),(1507,8892393620597305114799),(1508,11437233557518376157191),(1509,1144034165945630846),(1510,13208440776058102145094),(1511,227057674731582),(1512,968387732626989206),(1513,1040453574143418569),(1514,9408979023552425943199),(1515,139100503318676),(1516,980480551227314684194674253890),(1517,139100503318692),(1518,446504633550722664533097488588155801108486),(1519,108312969494662),(1520,9335165015761937146024),(1521,8634103167071704154212),(1522,1040449725718405270),(1523,968378385771700374),(1524,1040435979809603750),(1525,76170591758968490734878868),(1526,579421832775745762476176982148),(1527,74357830281905344559374511),(1528,981902380337037398),(1529,103366375375023),(1530,2109610787560398836092709978243080),(1531,64383048432313003744182419),(1532,8892371093253386739848),(1533,9150670547930928717944),(1534,8412674679794329354372),(1535,8412674679794329624723),(1536,1139543212245352635),(1537,70730204155725630730969234),(1538,1026942224767164565),(1539,2109610787560398804564761391538184),(1540,12617949347),(1541,138000857333908),(1542,596757829508571833215095210146),(1543,954862632442249232),(1544,1080983771162443888),(1545,13614134027244725207072),(1546,2292179711696774801765023678332960),(1547,968391031363379333),(1548,8560293666731079549064),(1549,8560329692229227577479),(1550,9408965512754818957487),(1551,1148557009375371469),(1552,66801010733996155004666020),(1553,1067478469435760772),(1554,936845489248256133),(1555,1107986125593895081),(1556,9408961004756541432034),(1557,981886983952621719),(1558,106389641527148872808988745),(1559,74357535057427424991166601),(1560,117110606307506),(1561,12617996333166656675871),(1562,139104798285972),(1563,123709957988553),(1564,123708951306399),(1565,125355600879656),(1566,138549740380200),(1567,1121506819408568360),(1568,1139534415548489916),(1569,887308094182588581),(1570,138549740216360),(1571,9335178522162772713645),(1572,1004398385019674767),(1573,9187338838502981091486),(1574,4340960596770880803947945057755282),(1575,756692158707171368),(1576,136350717157416),(1577,64080447947945132453707920),(1578,1035950523265114246),(1579,75264118741668453634171014),(1580,136350716829736),(1581,756686659403808808),(1582,1085497268139327657),(1583,609136020865038158979241525385),(1584,10671423623),(1585,7268773850052505419816),(1586,10671497351),(1587,14093884491596093440062),(1588,2292184663456931934276724996833312),(1589,9408924973757546012834),(1590,14429520007),(1591,14429593735),(1592,8486403086198965608488),(1593,70427197824966591354544276),(1594,98967321780264),(1595,118207433212039),(1596,29319845722928919699775517),(1597,8855193826645483528232),(1598,1212551),(1599,13221658757),(1600,210019338412126),(1601,1062977070912282788),(1602,136905708413157),(1603,86321730297989),(1604,1108003720128938134),(1605,103366958029716727928528918),(1606,1035923583082487959),(1607,9408893441961339642013),(1608,140204712829085),(1609,13577880095875534782568),(1610,130304880115885),(1611,38387564223371075929227344),(1612,135803981824147),(1613,1148557009912316094),(1614,1031445275242807497),(1615,1860035030454681622),(1616,8633936517391273337009),(1617,124523196739434889154707464),(1618,8634089656273023344775),(1619,9076766475296261464199),(1620,132506252460233),(1621,1396149973103861795),(1622,123709957988497),(1623,120960574963845),(1624,887312492832915590),(1625,4685864846376875319318),(1626,1121518367436087431),(1627,1031445275242733716),(1628,1080990362527146057),(1629,136904701681775),(1630,9408839381174497566870),(1631,106389641527148872540086289),(1632,76473782516625421978943650),(1633,792726454291046533),(1634,106389051217824415410806801),(1635,106390158035981836895911967),(1636,1031427680908943508),(1637,15301845027),(1638,886440332357349032976414482467),(1639,1022613736678740863215318147107),(1640,1031445275242733749),(1641,9335137996365948010660),(1642,8302034746098779938966),(1643,1040449725517054102),(1644,1121528814003789859),(1645,1108003719927611575),(1646,139104060407965),(1647,139104999932061),(1648,120960574455955),(1649,71637304411861567680061588),(1650,1031441426750709908),(1651,1148550410023714975),(1652,9335178530960543547549),(1653,140204712960173),(1654,9335183037310359183522),(1655,1108003719927685270),(1656,16644022307),(1657,1121518367436062870),(1658,92918800089233),(1659,1441855),(1660,117112082899092),(1661,516145),(1662,574473397570472581674774593668),(1663,1044931882318635172),(1664,12281946147),(1666,16712081637),(1667,1044962122512498852),(1669,12617851025),(1670,140201759989950),(1671,1139531666299691213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2002681c9f30fe9 0x2bc46814d098c56 0x2e9a578cd01102a 0x70c5774d018492) (w 0x70c18282a095df 0xd6c0234d038c9a 0x20544c287f49a23 0x1fd24c2c6290c5a)) (q (w 0x16dc4004d138c5a 0x3456314862b102a 0x320a68bc4a70659 0x200440281950b6e) (w 0x34662a2855f0aa6 0x346e3758b190a59 0x75c40086370fe9 0x1ecc0b9858f0b02))) (q (q (w 0x344a3d9c8090cba 0x1ecc408817303ae 0x12ac2e2867883af 0x1a5c1608a990f67) (w 0x267455d824b132e 0x75c17283290646 0x20320ebc80902e6 0x1f7a34bc5651a32)) (q (w 0xfaa34bc6970ad6 0x18fc40c8805098a 0xa5a68cc1770c7a 0x1cfc64d86ef05e6) (w 0x12f42628adb1032 0x195c2be86c5100a 0x26ca362c1771a32 0x29a41c387f50092)))) (q (q (q (w 0xfe406f873d0e12 0x119c3628adb06be 0x1fc44008805101a 0x164c2c4857d0b1e) (w 0x75c3fe81770a8a 0x2bc43f389bd0ff2 0x66c53946c58cba 0xc8c55d896a9367)) (q (w 0xb9440481730652 0xbec4fb881894d3 0x2bc43f38a690f7a 0x161c5f086589937) (w 0x28c458188049a33 0x1bac58c8d190fe2 0x1ef40738c9b052e 0x1f9c0bb82e514d2))) (q (q (w 0x19742a286c515e2 0x326e4de87f88d8b 0x144c4c246c58d8a 0x1fc440289859002) (w 0x151434b85550ac2 0x159c4064d198ca6 0x29da68cc6531a32 0x347e2ec8d1d8c8a)) (q (w 0xc8414c825f1819 0x3036404817305ca 0x1fc4400896d0fe9 0x15243168d150fbe) (w 0x194c68c85450d2e 0x5cc1768c0c92db 0x1fc268ac65f1012 0x151434b862b130a))))) (q (q (q (q (w 0x345440c49858ca6 0x3e407786f49a2b 0x1fd43f88be5182e 0x11a423784730ff2) (w 0x1f7c172899c8deb 0x2bc43f38985055e 0x1ff436288110dea 0x24d43de46f583ae)) (q (w 0x345457887e714d2 0x1d5c4a781d70ffa 0x30346768320926b 0x2616172880902e6) (w 0x332237ac9350de9 0x18ac3fa880101a6 0x1f9c15787df0c5a 0x1b14408893595e2))) (q (q (w 0x33946844a6985ca 0x1fd43f880d30846 0x11a423784730ff2 0x24cc3ab896d08df) (w 0x26141798a691956 0x75c3fe8af10fce 0x1bd440286c51022 0x11be23786528deb)) (q (w 0x6542898a1d1a25 0x1fc43ef88051002 0x1a5c2b3854d0ab2 0x203423786978a8a) (w 0x20440eb87fd0dea 0x1a5c40841d78d8a 0x11be37a880d0d8a 0x2e9c12282e50641)))) (q (q (q (w 0x1bbc65582f30da6 0x2bc43f381d70ebe 0x18ac408446f88de 0x2a644cb46978d8a) (w 0x1a5c40082e50642 0x32ac179846f0fbe 0x5cc0eb875f0dde 0x75e57887e71012)) (q (w 0x20440eb82e51269 0x5c452941d78d8a 0x1a5e583852c88df 0x2b02362c3c506a9) (w 0x161c66546f5897a 0x1ddc12187bc8feb 0x1b4c1498d0101ce 0x51c518873f0dde))) (q (q (w 0x161c3ef88050fe2 0x5cc0bb85890ade 0x1fe432e85451012 0x332c57887e7137a) (w 0x2e9a3dec1d7102a 0x1bbc3698cab19f6 0x1f7c39f8147126b 0x19742a2858f1462)) (q (w 0x264c56487f1100a 0x2bc43f387bd101a 0x20523dec9bd0ff2 0x33323fac1d70fea) (w 0x25b62a286eb1632 0x1f9c0bb80b70525 0x333c364498595e2 0x25b44c2804903ba)))))) (q (q (q (q (q (w 0x75c40a817502ee 0x1fc42a289bd0ff2 0x336440a41758fea 0x1c2452e417783ae) (w 0x119c518835f0e7a 0x2616069811692db 0x29760eb86311029 0x17ec2e68b291031)) (q (w 0x13c0ea87490eee 0x2014518896d13e2 0xfe452e88010ade 0x5cc0ba8177101a) (w 0x1ff44de87f91012 0x1fd43f885450f7a 0x1f7c2c48cca82e7 0x19740eb881502e6))) (q (q (w 0x5d6262868282e7 0x2a6a0bbc6450d25 0x109c5fb41d581a6 0x1ef616b8a988eef) (w 0x2bf23fac06b03e9 0x31ac39d8a630606 0x20540b98cf08ff3 0xf8c1bb417383ae)) (q (w 0x177c24341d78a76 0xf3411285c4890f 0x1ff630e843c879b 0x20262c486391001) (w 0x5cc3f182ab0fbe 0x5cc40487e2901b 0x18e43f148098cba 0x24d439f481582e6)))) (q (q (q (w 0x161c40287f11462 0x1f7c40a88010ade 0x270c3f3880d1012 0x2cfa3efc65d0a8a) (w 0x93455f47e78bc2 0x1b3a3f8c065049b 0x1442299c4a70a66 0x1934577480187b6)) (q (w 0x19241848a76900b 0x203606f84489013 0x20562628469053e 0x1f7c408c62f1021) (w 0x17123efc1730fc6 0x1f7c64d48198432 0x24d602f81168fbf 0x5cc3f187df1021))) (q (q (w 0xe0e077838282e7 0x182430883dd0be1 0x1f7e02481dc8be3 0x18423f1c02f06a9) (w 0x31022dec5bd0822 0x106c28748118956 0x25b618489d28837 0x30120adc15b1891)) (q (w 0x108c67949d38786 0x250606989409463 0x1a4a52ec3bd1a1d 0x193c6534a698c7a) (w 0x270632789c0957f 0x1de2559c5791565 0x15445d24779893e 0x2bc62a38bcc95df))))) (q (q (q (q (w 0x315a3bbc0110eed 0xc4474afd8016 0x2c1e0698b80911f 0x33fa594c02d18fd) (w 0x133c1ea4b818496 0x14f430a854087ab 0x14f61358a34899f 0x223a2a0c42717fd)) (q (w 0xfc41ea488f80b6 0xe5c01689e287ab 0x2e960098c02946b 0x53a5a1cb4318e1) (w 0x6b414943cd879a 0x2d746398890974f 0x34c32c86170c32 0xf0e1e187e297ef))) (q (q (w 0x16dc1eb851f0a42 0x2f563248bd48fc7 0x2ffe017851b06ad 0x843f780570669) (w 0x14aa601c1790c4a 0x25a43ab4c0586be 0x5de32f8176981b 0x1c4a5f1c8eb17c5)) (q (w 0x37260bc0f901de 0x112a620c00b0006 0x38c149444b86be 0x2c860678b209893) (w 0x315e07780c10221 0x248606989211121 0x1e52635c0d31269 0x12e421e4c718c52)))) (q (q (q (w 0x31ce1d083ad0662 0x236264dc631120d 0x1f72653c4cb098e 0x329e65387cf098a) (w 0x2dd4476855f115d 0x34c6018c7296eb 0x18ac46d4c0382f2 0x39c26884489957)) (q (w 0x33360db81ec9997 0x238a667c53d0a81 0x2a6c1ab4cd98c52 0xa043128cf90876) (w 0x45a676c0d31992 0x33c606981e983d2 0x31ac0f980a91805 0x2a60ca82e305ca))) (q (q (w 0x1502601c1e7022d 0x6540f980a900d6 0x45a054c0d31806 0x34c67880a903c6) (w 0x822054cc6b19da 0xebc02b8997199a 0x18941358beb18e6 0xb8c054828302fa)) (q (w 0x33b417082e505ae 0x1e6a054cc6b01a6 0x1dca2a0c77502e2 0x15062a0816d02de) (w 0x19142a185a7159d 0x11a423988a2959f 0xffc1fd88ae9807 0x24009876898d7))))))) (q (q (q (q (q (q (w 0x14323c8c791001e 0x8b42fd48019002 0x25f456042298452 0xd401c845692fb) (w 0x2b0e561868898e7 0x2b5e325836915ad 0x333620984090011 0x33b644385c30ced)) (q (w 0x13fa678c5650ca5 0x47a1d9c5030766 0x5cc038411f82e6 0xed60b983b480e3) (w 0x1a7a34dc1730d35 0x5cc000469f82e6 0x1b6e0b986da8003 0x1b5a352c1730d49))) (q (q (w 0x5cc35346d782e6 0x7de0b981f68d4f 0x62a4ddc1731375 0x11dc279417382e6) (w 0x33ce31f88688317 0x33ee433854910d1 0x14ea67fc0010db5 0x340628981bd0ae6)) (q (w 0x342646681871051 0x7b23fac5930fe9 0xfe45614d0f80ca 0x34561fc85fa9a27) (w 0x346631e863f11fd 0x4c004800f0ec1 0x1f9c53b4d2191be 0x7cc01081ee8fcf)))) (q (q (q (w 0x349623584469a47 0x8961128223029d 0x133c52dc17b14b5 0x254e07d89529a4f) (w 0x1745d080770135 0x32561118c949a53 0x192c0df83750a7d 0x228c23888b69a57)) (q (w 0x2ca41aa4471927e 0x22263268888927f 0x2ca61a580d1087d 0x1a140ec86cd0ed5) (w 0x1a162e68551035a 0x241c366c63117c5 0xe942d586791636 0xc742d283af0756))) (q (q (w 0x34be31789049a5b 0x19e2698c07f0291 0x442699c5a50b56 0x18a45a64d3581be) (w 0x2d3618e85a50b56 0x3402696cd2d120a 0xe41bb4d378c9a 0x34ee2b6853a9a73)) (q (w 0x32c469ec62516b9 0x34fe0698c7d0502 0x23026a0ca570ebd 0x34cc4838d3f0c66) (w 0x29c08b431d863a 0x2a540ef4d43822a 0xaac0d6828f152b 0x91402481eb1066))))) (q (q (q (q (w 0x2a541484d458a8a 0x312a6a3c2ab035a 0x4546a186f101e2 0x81c10182891a8a) (w 0x214469688f705e6 0x2d34482865d063a 0x1bc64e1886a840f 0x81e5a68905040e)) (q (w 0x23025a6c6591a5d 0x45c0688c4b8c76 0x2d326a4c05f1a5f 0x2c5c18e88510536) (w 0x3524103429b840e 0x34ba5a6c31d10a2 0xb42934d2f9a8a 0x6040c3811711d6))) (q (q (w 0x15546a381d90092 0x1a74697865d120a 0xaac0d682910dd6 0xa6c4358b4d1066) (w 0x9141038b1701be 0x34b447b82f30b4a 0xa3a0ecc31d10a2 0x16940a04207835a)) (q (w 0x2b7433c41418b52 0x18bc4288629120e 0xa3e2d282030b56 0xc76682829b920a) (w 0x5a22d4c64115c1 0x5a63208cb50846 0x2fc20a0c5870281 0x161c32e4ae1937a)))) (q (q (q (w 0xd7c1da86f0969b 0x26f44688b4d115a 0x20cc446859f048a 0x23ac18e89010536) (w 0x19dc2538c4a8b3f 0x1d42378c5ab0b4a 0x34541fc8467147a 0x1d440a088ac8ea3)) (q (w 0xe9469084b7098a 0x50624483af0756 0x19dc2e685510de2 0x214457085ab0b4a) (w 0x241c69982eb05ca 0xeac1d282450b3e 0xc744808833075e 0x1a4218ec8eb0536))) (q (q (w 0xc74484859f8c7a 0x7642d385ab0536 0xabc0d681de863b 0xa8464682a28ea3) (w 0x2b8607d829e911b 0x2b72625c63910a1 0x80c0ec83230c62 0x2b746994c8d863a)) (q (w 0x2482101c203120e 0x3234625492192ba 0x167c14d431d863a 0x7660ec85a70b56) (w 0x230447584a70281 0x1734122863b0c72 0x97c48081d91212 0xbac2d585a50cee)))))) (q (q (q (q (q (w 0x234410188511a66 0x241c1478905137a 0xa3c4828159063a 0x19742c486cc8283) (w 0x2d041d783ab074a 0x9920a0c31d0282 0x24120ecc57f0aee 0x50447b828f1606)) (q (w 0x1484621851e8283 0xa3e064810c8407 0x51218ec0e30891 0x30c08843a5828e) (w 0xebe02084cc8757 0x133607780c30225 0xa7a2cfc4231101 0x10c1bd45a781e6))) (q (q (w 0x230607a810c8d9b 0x732482c61904fd 0x1d1a0f2c03703ca 0xfe44be47478d4a) (w 0x1ac1cb4907898a 0x34cc1728c4a92fb 0xfe42338a3c9683 0x14c446f873d098a)) (q (w 0x6b42e6835f0de2 0x161c4198901115a 0x19742a285890b02 0x16ac2d286770912) (w 0x16945a088ea8b4b 0x1904484886b11a2 0x23dc32c863d0c86 0x34cc17288511606)))) (q (q (q (w 0x33dc49c45a59936 0x14c42d5cb190eda 0x23442e681ad06be 0x190c320890910d6) (w 0x15140a086590c7a 0x160448085891066 0x161c456856f11ee 0x50632e85a511d6)) (q (w 0x5d43b5871f1231 0x131427d4175898a 0x1bc61fc84670b4b 0x241a419c0cd0971) (w 0x334088485188ce 0xd7c5108ac090d7 0x234601f8378915b 0x141246fc02b033d))) (q (q (w 0x23ae1fa8389076e 0x6ae36b81ab0d3d 0x1b1a47bc5d30dad 0x10fa0d9c1b30d4e) (w 0x12b466e46a78046 0x5060a0829a8d8f 0x1a7a147c05f051d 0x344089429b81d2)) (q (w 0x84610885fc9203 0x1bca0bbc30f02ed 0xe4a16ac2d503ee 0x1c422bbc577082e) (w 0x2e5a379c0c100b2 0x27a2483c0cb05c6 0xb9419449098196 0x27a60e3853e9273))))) (q (q (q (q (w 0x28f63098a430545 0xbfc182817b0411 0x290e0a082a3054a 0x2d060428051008d) (w 0x1a1a5cbc3070645 0x60c3614c4385ea 0xad434346c3830e 0x323617587a29897)) (q (w 0x239264dc6750a49 0x3376473884912ee 0x34b642c8bd710e5 0x2452697cadd050d) (w 0x9c10e4d2d9a5a 0xc245ce421d8a4a 0x1240ef4d338c92 0x144c2ec8d3a9a8b))) (q (q (w 0xc243494d3b8c8a 0x6b42984d478c92 0x2164699883c8a63 0x352e30d851e9a93) (w 0x1e826a6c56d0a3d 0x206c4a84d4f85d6 0x354e2e1819e9aa3 0x35326a8cd5110b1)) (q (w 0x5041814d4d8a26 0x8260a082088607 0x25aa4fec14113f9 0x50438c496b8282) (w 0x1cce0a087328e33 0x28ba16fc14105bd 0x5045314a2f8282 0x2b7e0a08ade94c7)))) (q (q (q (w 0x2c0255bc141156d 0x50457d4b018282 0x1c5e0a0871695f7 0x7224f2c14113c9) (w 0x50458241c98282 0x2cfe0a08b3e960b 0x2472519c1411465 0x504557491d8282)) (q (w 0x224e0a08892955f 0x2e52004c1410011 0x5045994b958282 0x2ae60a08ab89667) (w 0x2e824edc14113b5 0x5040074ba18282 0x4e0a08012801f 0x180243fc14110fd))) (q (q (w 0x50412146018282 0x96e0a0825a8487 0xbb23fcc1410ff1 0x50459742ed8282) (w 0x1e9e0a087a6965f 0x2fb2524c1411491 0x5045954bed8282 0x323e0a08c8e9657)) (q (w 0x32825c7c141171d 0x5046604ca18282 0x265e0a089969983 0x3332652c1411949) (w 0x5041e94ccd8282 0x2e960a08ba487a7 0x34a2693c1411a4d 0x50452d4d298282)))))))) (q (q (q (q (q (q (q (w 0x5060a087e694b7 0x1f0c42c81771099 0x1f9e075871082ef 0x1d126aac0090ec9) (w 0x30245ca4d57966a 0x215a6adc2e51ab3 0x4c3a24d499a92 0x4c3884d5d8012)) (q (w 0x100465280091abf 0x3c3aa4d618816 0x2926b1c0090026 0xb8418140a58236) (w 0x359619383290237 0x95453183030645 0xc0a6b2cd650496 0x359e193832905ce))) (q (q (w 0x1a3e03585910d1d 0x3556009800f1aa9 0xc8c19482550605 0x35ae18583269ad3) (w 0x1c006817b1aad 0xc7a6abc01102fa 0x265a6b6c96b132e 0x273c6b48d6f85b6)) (q (w 0x272a6b8c7e50f86 0x4c37b42ed85da 0x265c1934d738012 0x35a417482db0606) (w 0xb9460482ec9ad3 0xf4c0c881f485db 0x1ef433187b29aeb 0x92c55d899713b6)))) (q (q (q (w 0x1ece1728939133a 0xca419182ff132d 0x2cfc4cb8b8c933b 0x12124cec99d05b6) (w 0x5840b34d778632 0x341a048c0f10122 0x3c6af41618ae6 0x1ac44f4d078012)) (q (w 0x357e1208166913f 0x82432283130d2a 0xc6465e491d923a 0x35e62e18678997b) (w 0x19f403c807b0b89 0x1c3a2407b829e 0x1f43a24d7b8022 0x53409281230412))) (q (q (w 0x1a526bdcd7b029e 0x32f448e4d7d8b96 0x4400387c8923b 0xd6c43b89ec997b) (w 0x275607b89d49aff 0x93e12782570411 0x95e3f482df1af5 0x8226bdcd570f4d)) (q (w 0x53c0a68079024a 0x21dc47f4d8185be 0x187c0ca807a9b07 0x1ee1778281050e) (w 0x2e7453b83e709e5 0x4c00780149b0b 0x3c6b94d878012 0x35760078d5c9ae7))))) (q (q (q (q (w 0x17ea6c4c2ff0411 0x187c4cf4d8b8b9e 0xa0403d818d00fe 0x1ee48f8287029e) (w 0x534092c1251ad9 0x1d9248fc31f04aa 0x2f6c40b499f814e 0xb945964d6d82f2)) (q (w 0x162c4cb81f4965b 0x4326c6c1950f7a 0x7926c7c05701e2 0xc7c08681b5037a) (w 0x79618380f30b4e 0xc8c194825512d5 0x36464cb8b048b4f 0x364e2d382e905b6))) (q (q (w 0x1eca6c4c3051b11 0x15c0f64d959812 0x6920dbc997036e 0x365e0f681f30b0a) (w 0x193443b8a591a01 0x135c26f8d549a03 0x6e40df82569b33 0x16142db8d4a84af)) (q (w 0x2d8c65e4d4b93b2 0x140a5b1c00d02f6 0x75c29f4cbd87da 0x366e53285fa83af) (w 0x290a4c1c98315e1 0x5b43ec4a439082 0x99c6138a629b3b 0x34e669c81f2984f)))) (q (q (q (w 0x2444477819517b5 0x36862be8a889b3f 0x2c2a6d1c5890cb5 0x270c6cf4b0b8b9a) (w 0x367e31686330c6e 0x2b043418cbb1099 0x36960c88a729977 0x215442586431b45)) (q (w 0x367e31686371b3e 0x369e07580f113cd 0x14b26d4c5dd0a75 0x1241c24ac7958e) (w 0x36ae63c87d8870b 0x18326d6c4df1015 0x15c4f34daf8bc6 0x36ce273880a9b63))) (q (q (w 0x36d61ea835d1945 0x148258fc2ef163d 0x8226dbc5b70b0a 0x204c3d94db994e6) (w 0x2a645b28db89b77 0x7c40fa822f1466 0x654035858b1533 0x369c02b81149b73)) (q (w 0x33c49a4dbd93ce 0x36ac29e8dbd1b7f 0x1edc6dd88e30922 0x23bc0ca886f163e) (w 0x18b431b86331222 0x118c6dc88b09b77 0x18dc48888ef1b76 0x367c31688130c66)))))) (q (q (q (q (q (w 0x1d1607587449b73 0x1c42630c05718c1 0x1f4a6ddc05f00ae 0x19726dec6f901d6) (w 0x18dc4788dc18b12 0xe6a6e1cdb90c66 0x1140e7435986b2 0xa0c1178a35008b)) (q (w 0x1ac2c987f503e2 0x73e4e4863f0c32 0x278c1cf83d906b1 0x1fd650f87d486b3) (w 0xd641bd80430229 0x73e0e7819313c6 0xd664438b730ced 0x278e32c82e51209))) (q (q (w 0x30d413e870b1735 0x370c6dc89e30cb2 0x6544f58a9884fb 0x15c19b8a3893c7) (w 0x65429e89e300be 0x36e4216827d0b12 0x278c0e7427d9b86 0x9f42c9806b13f6)) (q (w 0x367c220842d1b86 0xb945cd41cf9b72 0x28d62e6817484fb 0x28e6432886d10d2) (w 0x148c290802d0d89 0x185430c82830d8b 0x173c0d7852c9533 0x2dce07587648b9f)))) (q (q (q (w 0x21546e081cf1559 0x195a0e7c1cf0c5a 0x2a662c481951532 0x1a3c44f841713f9) (w 0x17c02b83368d1f 0x14f42c289e31b6e 0x1c1444c489f832a 0x27f62778db29133)) (q (w 0x1b1261ac477096d 0x23ba6cfccc916ca 0x6544824db38c6e 0x82452d8da89b73) (w 0x112a6e1c61b0cc6 0x170c4b5444b90f6 0x1c526e2c6790646 0x3c43f34dc781d6))) (q (q (w 0xe6c1ec837a8fcf 0xd7c5784dc9872e 0x110e2218ac095e3 0x65c1a687431b91) (w 0x1ac2c5884101ee 0x372e30a85228e87 0x14b23a2c0f10e89 0x2ba4199452d8e72)) (q (w 0x55e0ab814c8e73 0x327c651491f923e 0x18ec0e74c9f86be 0x373626288ac9947) (w 0x14426e7c23d064d 0x13544054dd18822 0x375607682a49ba7 0x375e07680f70df9))))) (q (q (q (q (w 0x37660bc817b03dd 0x202a43dc87b0891 0x202a6edc49d0956 0xfb41bf4ddd87ba) (w 0x30e424e880a86ff 0x377e4588b150a1a 0x37864718b151161 0x378e61c84d71015)) (q (w 0x238a6f2c5e51455 0x37846f14ddf9bbe 0x377e47188b11bbe 0x2854175824b13b5) (w 0x379e69989129bc7 0x1c4a107c20f05a9 0x29645454de981e2 0x17d453285029517))) (q (q (w 0x5e46db880e94cb 0x37b64b583229bd7 0x1122361c1850d85 0x2e845794a5194a2) (w 0xba416d82eb160a 0x37be11889da95e7 0x2b026f8c03f06ed 0x2eac1944df3929e)) (q (w 0x37d667583029757 0xf9c5ce4df78d26 0x2ab26fcc65f0d22 0x2ad44214dfb97c2) (w 0x37f632c8dfb169a 0xb944218b4d1559 0x37f631d8ca31bfa 0x37fe4298dcd1099)))) (q (q (q (w 0x2584700cd351525 0x20f40d68aad0a2a 0x19e440e8859109a 0x18fc309866d14da) (w 0x214a701c6590c86 0x2ab432e85811c02 0x2164426883d035a 0x190c70182e5103a)) (q (w 0x25aa700c6590c7e 0x380e49c83231576 0x2a4c6e280e70f85 0x213441e8961035a) (w 0x19b440e88590fca 0x37ec55a85150cf2 0x1964321863f0c26 0x45457987c29bf7))) (q (q (w 0x2a4c06f80e7162e 0x2ab432e858110a6 0x1f94426883d035a 0x37ec172881d10b2) (w 0x380432c863f0c86 0x328c2168dfd06fa 0x35ca549c9f70c76 0xbec43d4aad893a)) (q (w 0x28644464af389a2 0x86418142a18542 0xbac50a89910646 0x286611d85ec911b) (w 0xb943d98ab51ab1 0x37ee2df83029ab3 0x67a6fec63b1095 0x37ec4c84e018436))))))) (q (q (q (q (q (q (w 0x176c3074d1f9a3e 0xf2423b880a9bf7 0x179c59f899112de 0xc0c5ce8d1d1bf2) (w 0x2bca702c81319d6 0x19147024af381ce 0x381e06589509c0b 0xca455d896b1b55)) (q (w 0x36ae17288130646 0x13f607383fb09f9 0x381c3db84911b55 0x66c5214dab9026) (w 0x99c5ed864d053a 0x18ec42a8dab10de 0x18b447d863711de 0x2bcc3ec4a439526))) (q (q (w 0x32846f6886f15e7 0xb9449c83231576 0x238c0a3863b10aa 0x23bc70289131486) (w 0x20dc47d88130c6e 0x290e549862d1946 0x148a702c5d31375 0x1f626a9c51f1aa6)) (q (w 0x12b46f14e0781ce 0x23bc2ad890a9c13 0xd340ce85228ab7 0x2e9420186109c17) (w 0x147c330825b068a 0xac40a24e0d8a42 0x158466988028563 0x15140bc817f0fc2)))) (q (q (q (w 0x383e283882499a7 0x38464f5899703e5 0xa64600861b1c19 0x179c68e4e0d8b6e) (w 0x21ee073887a9a3b 0x25bc5ce84771b09 0x27aa709c6451bea 0x207270ac7f300d6)) (q (w 0x20722b0c84b0ac2 0x7ba70bc8530ace 0x6546d2899714b6 0x34e270cc5130f7a) (w 0x17743078d2707b2 0x296c12f8dd9167e 0x582693c2db05d2 0x384269cc34d032e))) (q (q (w 0x18ec4214e1194b6 0x204c7068db29c37 0x160c6d94e1d9162 0x2bca70ec8b11c3a) (w 0x36ac4718ddf074a 0x2bce31d88551946 0x2e7c57489d3072d 0x99c5eb85971736)) (q (w 0x36241914b9f80b2 0x279c5cf8dab8336 0x2f5c5ed80cf0182 0x2adc6d94b9f9026) (w 0x2e7c4378af31226 0x328c70e863b10aa 0x290c45888130a52 0x38343e94af39526))))) (q (q (q (q (w 0x18b45794b9f8f96 0x2f5e079896495e7 0x2bcc1728a931649 0x1cc0384af38c5a) (w 0x96c49c4071827e 0x112a039c8131802 0x25ac43787d901ce 0xc8c55d8ca105e6)) (q (w 0x37344718939074a 0x74440980731216 0x244a039c63711de 0x18dc4778073156e) (w 0x73c41b40739026 0x290c31d885500e6 0x2c92039ca9315e6 0x18b4549807305ca))) (q (q (w 0xba41818d1c80e7 0x160c706444b967e 0x2a4e68d82929487 0x159c0e88cd3101d) (w 0x2400786fc95e7 0x290c45a4ca18026 0x15344744cd391e6 0x137c66a4d1b91da)) (q (w 0x3476600825a99ab 0x28da6cfc1951b3d 0x100c6fd4345868a 0x37ee2df8208946f) (w 0x8be11d822f0c11 0xa64101821b0a41 0x16042db86130c2a 0x2ab658a8aac9c1b)))) (q (q (q (w 0x29da641c56d1905 0x13bc60845ed8bda 0x32825eacbd509ce 0x80a70ec4e709de) (w 0x319a70fc6770c36 0x221a374c2070dd2 0x37e42f64e21877e 0x388671086768bdb)) (q (w 0x2e62711c21b0a49 0x357c3f646d18da2 0x14326afc31701e6 0x3245384dd39ba6) (w 0x120624081308193 0xa72538c0291775 0x3cc3a2429d84ce 0x2eee0bf8dea8e8b))) (q (q (w 0x1d425f7c64d17dd 0xa246bd47518aaa 0x29605e80a49af7 0x34a205ec4cb197d) (w 0x2c0484cbf800e 0x2462c087e28017 0x28f23f1c5731c31 0xbbc03d4a3d8c3e)) (q (w 0xfc61f88db480f7 0x1b0a12bc1bd04ad 0x189421c46c38556 0xbbc06c84b30502) (w 0x88c4c985c481b3 0x145c65783570cf6 0x185c21b83c50cba 0x196430984a70cee)))))) (q (q (q (q (q (w 0x145e2a58c04878b 0x3652103c2ab040d 0xea4005454b85ca 0x1ba615586e88017) (w 0x301617780cb14d9 0x24664286150121 0x19ec33f86631bf5 0x22d42c388f29a53)) (q (w 0x198424e83589b2b 0x37ae4fb88729b6b 0x206633c88190651 0x386c32e85871bf9) (w 0x37ee03984630c6e 0x19742c3827d0cb1 0x118423188a51326 0x19645a6857a84fb))) (q (q (w 0x15ec3f98d588af7 0x1cc2318dfb04fa 0x118c31d897484fb 0x15ee13e81d100e6) (w 0x9f42bd8275039d 0x184c30f82a884fb 0x25d626b8dac8af7 0x59a5e0cbc11321)) (q (w 0x19146f243198632 0x175e3a385d69b5b 0x1d1e08b89d30729 0xe3c1a688230229) (w 0x19e430d8a730a4a 0xbfc6c489e50b86 0x143a17fc3290646 0x1064012811502b6)))) (q (q (q (w 0x279c13289db00b2 0xc8c0608a430462 0x254454f8abb172a 0x18ec42a893905ca) (w 0x22c423088e31026 0xd3613e807308c6 0x30da411c8011ba5 0x208c6ed84dd89ba)) (q (w 0x208e47188b11bc2 0x17126e9c8131339 0x3743638a1504aa 0x45c6a18a4d0e0a) (w 0x11043478de11ba6 0xd3403588e3085a 0x11846ef85151162 0x1a3e13e807308c6))) (q (q (w 0x2932363c7431499 0x382408b8d43189a 0x10b422086c71b26 0x1ac23088e31026) (w 0x1cc23188b1069a 0x1ecc13e868f11de 0x204c039846111c6 0x2bba13ec27d069a)) (q (w 0x236a14ac1ad052a 0xb74572434d8c72 0x1b1e36881e08d1f 0x144c2b785e51851) (w 0x1b460d68a408bcb 0x1baa3a1ca570e49 0x1fac41246eb8e9a 0x15342aa883491b7))))) (q (q (q (q (w 0x236c2af882c9483 0x31ec70747eb8fd6 0x2bcc3f045078a0e 0x127426b850c91b7) (w 0x9f42328072949b 0x320c10d820280e7 0xdb4199427d8a26 0x212c2a4884c88cb)) (q (w 0x200c2a4880694af 0x157c2a488a895e7 0x229c2a988e89853 0x176409e4c299852) (w 0x4f60bd817f1036 0x34022eccb7d1a35 0x15344264b7d847e 0x3c45b94c4d90a6))) (q (q (w 0x22bc2a688a896e7 0x221e330888698f7 0x28746a9802b0795 0x346e28985710692) (w 0x374e24f84af1ae5 0x37e26cdcd9b0a05 0x131c0bb4ddf8612 0x25ba0bbc4bd098a)) (q (w 0x9444ed4de18896 0x131451e49db864a 0x197c44189489bcb 0x1e74259870c9107) (w 0x37ee0088007001a 0x8221a0c3b70681 0x35c0a743b78386 0x12ac43c40d780ea)))) (q (q (q (w 0x15c450e4dfd893a 0xf6c0504e098a26 0x1492707c08d02ce 0xca270cc5c1069e) (w 0x6926f7c3231bde 0x348e0f78d23043e 0x386e24f84af1015 0x2812712c2310411)) (q (w 0x12bc6ae4e27898a 0x12bc6c34d5d893e 0x65c53d4e29893e 0x2df469b4e2b8a26) (w 0xb2c16786da96fb 0x38be26284489c5b 0x3145414e319256 0xf8c00783769507))) (q (q (w 0x296c1a7853f0a76 0x18743318661087a 0x38ce2b985130c26 0x13dc1f383e10a85) (w 0x38d6309861b0cc2 0x349643b835b1a49 0xec400780130661 0x280a71bc353069e)) (q (w 0x32f2501ccf107f2 0x60c0b94cbd8e52 0xbac6f74173830e 0x210c65b8b82830f) (w 0x14c0b94e3999e2 0xbcc4a341738512 0xe7c1d184f28513 0x127c2578d549c77))))))))) (q (q (q (q (q (q (q (q (w 0x1a7c07284489c7b 0x140c5d78bd88d3f 0x2af422343b38766 0x259459f8dee957b) (w 0x129c3178813175f 0x2f64317884097b3 0x12f42864bd981a2 0x18bc63f88409c7f)) (q (w 0x2f665ec83cb0222 0x238a55ecabd0d11 0x2f665ec8c7f8c5e 0x212425387e5175d) (w 0x13445984baf97b2 0x3cc06887c31c72 0x129c5d780df1716 0x2164424885510a6))) (q (q (w 0x2df41ac4b3197b2 0x129c444829f0c3e 0x7fc6804889837a 0x14444ce8e351c42) (w 0x3cc0de84a70a1a 0x2cc422083a51112 0xd4c5c14baf98fe 0x2e2c06883cb17b3)) (q (w 0x212442a83a51112 0x36c2444cb31175e 0x21c04d4b3180be 0xbec0738956975f) (w 0x12f44ba87d91a03 0x21bc286851114ba 0x129c444862f1226 0x222c4008e3692eb)))) (q (q (q (w 0x1b3c21283cb094e 0x7140288d109b63 0x107c354844d010e 0x327417d80e7167e) (w 0x10946da87c30cf6 0x12f46aa8d990cc2 0x1434288880114ba 0x129c06180d10eca)) (q (w 0x25d441e88590fca 0x279a688cdb11112 0x9441934db18c5e 0x42c20f86b31c6b) (w 0xb0c64e8b3f0102 0x1c1433d8ced0d9e 0x366433084251b6a 0x14444008a5d1aaa))) (q (q (w 0x34444ba87e50a1a 0x22264448441094e 0x21224bac0e91791 0x22264448bc998fe) (w 0xec419a83311101 0x104400780090026 0x268428888010ef2 0x36664448d11894e)) (q (w 0x31fa71ccd890e31 0x34444244c7f9b32 0x2202444c88918fe 0x1b2c13b4c7f86ae) (w 0x44402480bb03c2 0x2c0c44446cb822a 0x366631788c49113 0x1cc4448e41908a))))) (q (q (q (q (w 0x8dc59f4e439606 0x377a722c3270652 0x18644904ddf8c92 0x2fdc32e49218c2e) (w 0x391e212843697ef 0x17044a44e49893e 0x392e27789fd1c36 0x1ac2726c0c30e29)) (q (w 0x112c68f4e4f835a 0x39461ed860c9a3f 0x25bc14c849f17c5 0x200a729cc1f0cbe) (w 0x27d467d4e558c56 0x85c27949f58a8a 0x1a5424f8675042f 0x396631c88ee9caf))) (q (q (w 0x131417d82ab10f5 0x16dc2b6827c90f7 0x393e0738e4e9cb7 0x296c30485b71a45) (w 0x293c4a34d238af2 0x59a4a3c2fb01ce 0x22c707815f09e2 0x395c42d8b8289e3)) (q (w 0xc0c12d82090bc2 0xb9417482db0fca 0x19b4315896090b7 0x110427c885b1322) (w 0x25841768be092c3 0x197c14c83031b0a 0x26442df896f093e 0x395422084f910b6)))) (q (q (q (w 0x110427c885b0532 0x6b4528485b8cbe 0x24c46694961855e 0x293e073881b0c56) (w 0xb9452780a91075 0x294627c80a8949f 0x18244d985dd0411 0x144c2b68d1d1802)) (q (w 0x23fc31588f30b6e 0xb9440d84f9149e 0x139c6bb49b390b2 0xb6c3f28d550412) (w 0xc3c67382e505d2 0x139c3158e5289cf 0x139e1878c1f19ce 0x293e17285151735))) (q (q (w 0x2a4c669c0df1239 0x20d452082af035a 0x23b467582090f7a 0x172c2f588f9149e) (w 0x37e443686950c8a 0x12bc6088bd509de 0x214c4078977093e 0x9fa273c30f09ce)) (q (w 0x30842924a4f831a 0x187c190896b0336 0x26c414c8d1d0c36 0x206c31588f30b6e) (w 0x2f56273885905ca 0xc6a610c81314c1 0x5026bbc1f903fa 0x5120a0c2e90606)))))) (q (q (q (q (q (w 0xc5c1394d858556 0x308c21b43138626 0x251a18bc677195e 0x21ec417494786be) (w 0x229a43dcd190faa 0x18e447987d3128e 0x11046538d8510f6 0x21ec31c886690f7)) (q (w 0x264c32c89c31592 0x251e31c880290f7 0x251c4b54d1984b6 0xba416d8d19064e) (w 0x19e43028328928f 0x184c706887b128e 0x33ca302c6590cba 0x1cdc540487b8c86))) (q (q (w 0x12cc66f494795b6 0x352c3308e369503 0x11ac4524cdf93b2 0x149446f843c99e7) (w 0x2cfc12d8dae91bf 0x6b456d4d1985b6 0xa6430f8c309a97 0x2cfc6944daf85ca)) (q (w 0x339e1878ce69a53 0x383e24f84af1a41 0x2f1c1044e5399be 0x186c3318da5049e) (w 0x2cfa127c5850b6e 0x9fa5e3c25f178e 0x39560bc817d05ca 0x31fe2538caf18fd)))) (q (q (q (w 0x2122697c0d31a5d 0x18bc66e4e578152 0x30c266ec66d1c1e 0x1864317884905ca) (w 0x1ffc6fa8cdd1bf2 0xb946dc4cdd91ce 0x4c19a88809b73 0x21fc71b83b10012)) (q (w 0x1704253850d09aa 0xcc421b487f910a 0x29741d8800f1c1f 0x36d430e80d10186) (w 0x129c1ac888b0a22 0x2ebe0288bae9117 0x30c5d08db5875a 0x29c416d8b3f083e))) (q (q (w 0x33b464e8caf0872 0x1094724867b1502 0x29744078c110cc2 0x200272ec4a70a22) (w 0xdcc2a14e5f894e 0x38821b9c5e9038a 0x197c253851110fe 0x31ee65c8c7a8bd3)) (q (w 0x222e25388011115 0x30c1288baf0661 0x10e46578b3f14e2 0x392433d8ced1502) (w 0x107c4058661084a 0x129c400851114ba 0x9146a24a819026 0x31fe30e8c7e975f))))) (q (q (q (q (w 0x31fa65cc6391085 0x31fe2538e2114ba 0x1d3e330874f1c91 0xa52676c3b10669) (w 0x94c59f429585f6 0x216e273885a9a8b 0x1f72679c46919e5 0x11045ea8ca71366)) (q (w 0x109c5c449b38be6 0x216a5eac439021e 0x2ca45ea485b8be6 0x35766ae8d2897ab) (w 0x3986131808d0039 0x2e52731c62f10b5 0x18ac317884b1006 0x39961728c74972b))) (q (q (w 0x399e3f08a6118e9 0xb94734c62f10b1 0x18bc42d88589cd7 0x216e13a885a9cdb) (w 0x2f6c5f9819b0411 0xb944398c011a3a 0x9d442d881b1366 0xdfa42dce6d08d2)) (q (w 0xce4306884313da 0x387c46f825b0b06 0xb941748e5b0fca 0x187430d89b10b6e) (w 0x172c31789d90cc6 0x253c42d84c50d06 0x194c3ae87090eae 0x271c59f437f88d2)))) (q (q (q (w 0x1da473087be9367 0x1e741d8817102da 0x26cc0088007001a 0x12bc24f84b305d2) (w 0x1e740b887689367 0x34740088007001a 0x1a0c2e5860d04c6 0x12cc26285b71366)) (q (w 0x27c110801c9367 0x1f9468c8d54938f 0xfb44d94bf385ca 0xdfc24484ff09f6) (w 0x1d5c3ae894f0e62 0x216c26284690ca6 0xba4172820286ff 0x16dc4ec89b10c36))) (q (q (w 0xb9413e884c90b7 0x176c304427d8b6e 0x290c68e8b431942 0x127c257862f04fa) (w 0x15542b588db10b6 0x16dc733837f0a8a 0x1f94597427d972a 0x1944172837f96ce)) (q (w 0xbc246dc1450562 0x5124d9c4ff05e6 0xa6430f8c3106fe 0xdfe32882b111b6) (w 0x9f246dc4691495 0x2f2213ecb9506fe 0x9f45ca86511b5e 0x13fc0b687c084fb))))))) (q (q (q (q (q (q (w 0x1a5425e84ef06ff 0x72186c30d0bd6 0x1a52521cba1011e 0xba459f83030bd6) (w 0xb6c5218b3e8bd7 0xc3c3e04a4385d2 0xc92525c16d064a 0x32542e24bc9861e)) (q (w 0x325631788529803 0x111a68cc27d05ca 0x2ac453b432f865e 0x111c12089c6888f) (w 0xd246fa844b1742 0x210c3f2877d05b6 0xfb450181330c5e 0x1d74398850307fe))) (q (q (w 0x170423485670ca6 0x18bc6a742419292 0x90673582e50482 0x2a4a223cba1138d) (w 0x1a542e58531088a 0x35246fa8445835a 0x19b431787e502ee 0x11a4329875713e2)) (q (w 0x39ac17284bd0ace 0x29de1728d4e82ef 0x2e2a0bbc1770481 0x355414f8e4906a6) (w 0x37d44048ddf0476 0xb946ab820916ce 0x25242e0888305b6 0x2ac64db8d2c8483)))) (q (q (q (w 0x5dc15882af0482 0x346432880730cda 0x5de13e8b951cca 0xb943f285eb1aa9) (w 0x13fc25e862f0483 0x159c329875d0e62 0x23422345eb88d2 0x329c5e5879905b6)) (q (w 0xfb41ff85eb1036 0x1d7439884ff0a0a 0x159c23484410ca6 0x35541f38808888f) (w 0x2ac4172824116ce 0x12bc22382b1055e 0x5dc24484b3093e 0x1cc3368e651a32))) (q (q (w 0xd2472341778ca2 0x74686841d1aaa 0x37d459f8ba10116 0xb943f2877d0f86) (w 0x25242e0888305b6 0x29dc099817102da 0x2e84582401d8c5e 0x5c40b687990fba)) (q (w 0xbac16d82e90f76 0x1f0a00ec01d1036 0xb941208d5509de 0x127c3178a7702da) (w 0xf6c0b24241895e 0x1f740458a430616 0x2cfc0b8816d0f32 0x206c3dd8bcb05b6))))) (q (q (q (q (w 0x12cc24f84af0482 0x5dc5ca827d003a 0x17dc2778d7c803b 0x292c0b682450f82) (w 0xbf4669829082ef 0xe743e085cf0db2 0x141425e84bf098e 0x824159817709fe)) (q (w 0x27c4398874d061a 0x1d5c3ae875b0dde 0x20bc52086530ebe 0x377c6fc881f0c8a) (w 0x1e7c2d684891ba6 0x3244675899112de 0x20c441a883b1bea 0x11a441081450fc2))) (q (q (w 0x17dc1228bc882ef 0x90618786950b96 0xf841a480670729 0x11040c587750f96) (w 0x13ec1f6816d02e2 0xe5217ec489097a 0x4c3c880670666 0xec400780091c6e)) (q (w 0xfe417e84ef1c3a 0x122425e84fb07da 0x324c34a42fd82e2 0x9043df8df5064a) (w 0x17042d6816d05fa 0x197c33d849f1322 0x393c277879a85fb 0x17dc3d885cb0d2a)))) (q (q (q (w 0xc946fc82450c8a 0x37ec6ef8df50f46 0x16b403982fd1c52 0x197c33d84b31322) (w 0x131c4b088f885fb 0x1f5c3738e1310da 0x203c60884e71bbe 0x9f40bb84690882)) (q (w 0x127c5ca89910b82 0x18bc00e865f0cf6 0x37d422287d48617 0x11043e287bf1c26) (w 0x12f4329875713e2 0x12f42638d470482 0x1d6c398874d09fe 0x16b423486530eba))) (q (q (w 0x197c33d84891322 0x740bb830b0ace 0xc8a120c27d172a 0xc361578d571bea) (w 0x2e5400e81770482 0x1d3417e424184fa 0x1d5c3ae875b0e62 0xc2c2b384690ca6)) (q (w 0x9f45ca801d02ee 0x740bb830d0482 0x298200ec27d172a 0x7431788591036) (w 0x17040cf8896803b 0x22e04589c7184a 0x1f220bbc2511ad5 0x1f2c3c08b290f8e)))))) (q (q (q (q (q (w 0x2e3441e42418f8a 0x1f0a17ec2511a02 0x1df412882fd0116 0x140c529848907da) (w 0x1d741a4873109fe 0x280c59f86531086 0x18bc42987e51c2e 0xba417584c508d2)) (q (w 0x70c40a408b85ca 0x1ca46cd892b15da 0x1df452983ff0492 0x385c6c48b3f1c6a) (w 0xac45b388530fca 0x131423486510116 0x22e17282e91cca 0x323417ecd891c69))) (q (q (w 0xbac0a8816d0a82 0x1f0a185cb3f05d2 0x5b459f877d02ee 0x18bc53b87e502e2) (w 0x2e5400e808b05ca 0x34f4618408b84fa 0xd24317881d02ef 0x11a441a8a03104a)) (q (w 0x3274635430d898a 0x1a1c17989db0f26 0x140c244867b0c3a 0x1d744a7873109fe) (w 0x5da192c80f0eae 0x194c42985070692 0x131423483250c5e 0x9f45ca801d0116)))) (q (q (q (w 0x1fcc4ed878482ef 0xbcc33d861d193a 0x13fc52984890d0e 0x1d5c3ae894f0e62) (w 0x5dc2b38a030ca6 0x2e54234827d061a 0x5de045801d098a 0xc3642989f310d9)) (q (w 0xbcc6f28d790e31 0x253c224868701be 0x140c42687291256 0x131423483f910a2) (w 0xc9417f8842864b 0xc343288b670fca 0x92460a4325855e 0x19e45d585ad07fe))) (q (q (w 0x2cb430f82690912 0xc9406989f31862 0xabc1868567098a 0xc960e38be8861b) (w 0x5dc158830d0289 0x22c00e8b9504fa 0x2e5c259854082ef 0x214a186cdef1666)) (q (w 0xe76407862f14c2 0x11163ab894f1901 0x1f8440e89a312a1 0x159c2228652888f) (w 0x11a4039862f088e 0x7413e839d098a 0x30243f2401d8116 0x2d9c4d58950873b))))) (q (q (q (q (w 0x514157839d061a 0x1cc0bb801d0562 0x212200ec08b0ca2 0x10f2045c2e50c5e) (w 0x74045417781a6 0xa261448df88117 0x2d72158c01d1955 0x187c31286790a3a)) (q (w 0x21240698c31050e 0x7404582b10c5e 0x1124070869e803b 0xac64068bd48117) (w 0x1d92186c62b11d9 0x144086444598ca 0x13419f8b98888f 0x12cc1e68ce889cf))) (q (q (w 0x13be3178842879b 0x722e7c0cd087d 0x36463a45eb89f2 0x1a7e54784488bef) (w 0x149429385130b39 0x78419c85ad0302 0x9240278a070bfa 0x334158452786fa)) (q (w 0x1676317884c8563 0x1eec1a484b30b9d 0x17437e45cf916a 0x183c2ee8d288db3) (w 0x140c27f83ed0912 0x1eec0b687dc8bbb 0x273a307cd931ad2 0x5c43df876904ba)))) (q (q (q (w 0x3440d879d02da 0x183e3078011000e 0x2a42348a031929 0x7b238cc5eb09f2) (w 0xffc035876904ba 0x5e40bd880f0fe6 0x1e460088007001a 0x1f0a3cec0d11bd1)) (q (w 0x3c400a480d9b26 0x20860548b82902b 0xc7a418c5eb09f2 0x8f459f4851967e) (w 0x1940508329064e 0x26743e2489784ba 0x1502185c30b1b26 0xc2e6c9830b1a16))) (q (q (w 0x21424b0c0d11c99 0x13c612e806509e2 0x1d12428c0f3060e 0x2a6c3e2811501a2) (w 0x1e8c42f816d00d6 0x3343f88d8093b7 0x1efc158879a8fe3 0x1fc43d442b18f96)) (q (w 0x1a7a3cdc7f30f0a 0x1a7a3f8c7b5019a 0x33d43c2469f80d6 0x1f2c0798cf493e7) (w 0x1a7e34f885f0f0a 0x281e2c285b718b9 0x1cc4234850307da 0x20c42f587190eba)))))))) (q (q (q (q (q (q (q (w 0x203238cc4690ca6 0x17cc5dd889f0c5e 0x20360b685eb1062 0x6e459f4a438e32) (w 0x15cc525cd7503e6 0x19442c88ad109a 0x1f943be8d7104ba 0x2a431788530f86)) (q (w 0x20c42f5846909f2 0x290c38c817102da 0x290e4958c328e33 0x247c541828f0ec9) (w 0x1e843e18d8f0966 0x265453b8cc9073a 0x1c6452180730c5e 0x17ac32987571062))) (q (q (w 0xfb462e428f88d2 0x194c3ae87310a06 0x247e2db858508d2 0xc2e12f8a150615) (w 0xa3c48f85f31776 0x1d5a48fc5eb1062 0x1943f84a4396a2 0x140c50183fb0f26)) (q (w 0x290c47c47f188d2 0x24ac2f5886d1a4a 0x20c423486530eae 0x1ec2521c91f051e) (w 0x35ec3dd88ad1a4a 0x360c43947a38f46 0x6fc057810894a7 0x15cc267810d14c3)))) (q (q (q (w 0x1dfe3bf886900ca 0x1e418f88071b11 0x1dfc43b878f04ba 0x1f523bfc15102de) (w 0x133a0f2c87703ca 0x1f14434857304ae 0x1a0c2e5877f03ca 0xbac0a7814d14a6)) (q (w 0x30341ad835f1922 0x13ec24487a3019a 0x253c2208a4307f2 0x1c6448f87f11062) (w 0x24ac3ae8731051e 0x17ac23486530eae 0x95e2c5839a83cb 0x13e4147c0a909dd))) (q (q (w 0x95a38cc5eb03ca 0x1c6412bc34900d6 0x1d74398850307da 0x17ac41884690ca6) (w 0x11123bfc80d0e33 0x1f0c3be87811652 0x1116244862f1086 0x2cfc18f82f3179d)) (q (w 0x22d4032825d049a 0x95c6b487cb0f0a 0x111427d83ed0f22 0x5b40b8877f0152) (w 0x1d5c2f584f90e32 0x11a4329875d0e62 0x17aa126c1e51062 0x30cc3e54445940e))))) (q (q (q (q (w 0x95c2228c6b0f36 0x140c27f83ed0912 0x183a222c5eb08d2 0x13fe68085cf1922) (w 0x1ac59488150229 0x1bf22e7c7a90f02 0x2a0c3f9812500fa 0x32dc6c7814f029a)) (q (w 0xac42e780cd05d6 0x1ea41f68256824b 0xac624484b309f6 0x103c72484051b0d) (w 0x1ea43b9834904ae 0x13fc1588124881f 0x24ac2f5824d088a 0x194c3ae87310eae))) (q (q (w 0x9360f2883108d2 0x30c5b184f10ed1 0xc1c079810101a2 0x35ec22082410d3e) (w 0x1f2c42887848203 0x13ec1f682570fe6 0x276c6bd81010912 0x1104099816d02e2)) (q (w 0x1d46eb410189f2 0x27cc0a7885f0f0a 0x103c06682eb196e 0x404158812502de) (w 0x20c40f2824d0e32 0x1d5c3ae892b0e62 0x1d62f584690ca6 0x364a080c4691865)))) (q (q (q (w 0x49605487c30fca 0x5e40bd8d0f0ed1 0x7960088007001a 0x4044958cbd18b9) (w 0x17ac23485850b6e 0x11a41fc8a048203 0x90405488528483 0x17ac27c80e70202)) (q (w 0x40603a82ad1062 0xab42f584f90249 0x3552080c0750202 0x337c24f84af0c5e) (w 0x97c62e860907ba 0x17ac44f85b70b0a 0x35fc4b442419062 0x18bc281883d0e52))) (q (q (w 0x13e40548c9507f2 0x20c41be85eb08d2 0x2d7a080c2410202 0xea4546424d9256) (w 0x1e842598de28563 0x265453b8cc9073a 0x974525440f82da 0x492222c57300ca)) (q (w 0x18bc27c8073081e 0x40641881010bd6 0x140a207c0a91085 0xe5c1f6835b1312) (w 0xd24035858b04ae 0x13e41568821081e 0x40403a85eb08d2 0x2f145948b7e89e3)))))) (q (q (q (q (q (w 0x25e46aa848901be 0xd6c1ec883d11b6 0x39241cb89e31c2a 0xd243c0858b07da) (w 0x103c035883104ae 0x4042f5846909f2 0x1f0a278c62f09e2 0x26543b2816d01e2)) (q (w 0x4546a180d301a2 0xab4207806b1536 0x5b43e4440f89f2 0x1d144ed87c7002a) (w 0x4546a180d1019a 0x103c147806b1536 0x1cc03a810109e2 0xa6a00ac5eb09f2))) (q (q (w 0x35c442c407581c6 0x145c47a41018152 0x8b42ea429b8b46 0xa6c28b8adb0d6e) (w 0x13e43178100845b 0x5426384c50bd6 0x4063108344802b 0x4546a1879d1535)) (q (w 0x162c50e429b80d6 0x15347318c94881f 0x11a468044f1802a 0xe5c11d804489ff) (w 0x27d41a4806b1426 0x14a42a28cfb10be 0x284a022c25f0aa6 0x16dc59f806b045e)))) (q (q (q (w 0x13fc3e98b9f0f96 0x15142f58d93008a 0x385400a85530a92 0x17ac00a85530a8a) (w 0x3252022c4f11cd2 0x11600a80450a9a 0x11426284f11cd1 0x8be6b485ea808b)) (q (w 0x325411785651c29 0x398c00a85450bd6 0x1f5468088fe845f 0x18bc09244f190d2) (w 0x17ac23484f91996 0x93c2578ba4824b 0x26c46db851f0ef2 0x349c28985b70532))) (q (q (w 0x93e2a2837d16ee 0x1ac51b8ab31ab9 0x39a4092824f10be 0x13c42ee87291256) (w 0x97c6ec8d93194e 0x542a284690882 0x8bc64a81258bd6 0x3c41bd424f808a)) (q (w 0x95c1cb811507b2 0x31ec278834900d6 0xa662a284410bb2 0x45454d80d11b79) (w 0x2dd4447806b1a02 0xd24232839689ff 0x1196715806b0f02 0x11a427c84ff051e))))) (q (q (q (q (w 0x15942ac85eb0a8a 0x119442f428f802a 0x39a414c828f16ae 0x11a412785651c2a) (w 0x49400a85450bd6 0x22d2127c045045e 0x329c487829b0aca 0x8bc092824f098a)) (q (w 0x11400a85eb0882 0xefc1dd851e808b 0x38240bc8464824b 0x11452885ea845f) (w 0x97c7228874808b 0x17ac6148af3049f 0x154c277428f802a 0x2eec1274299802a))) (q (q (w 0xa3c2ce82990be6 0x17ac27c80a90bd6 0x329c6808b70851f 0x398c6ec8d9316de) (w 0x17ac234844104be 0x93a14cc0150a8a 0x17ac14c837d1c2a 0xca2127c0150a8a)) (q (w 0x93c117825f1a4e 0x17ac00a85450882 0x1fa4185424f851e 0x93e02285eb049e) (w 0xdec00781011789 0x95c724839707b2 0x31ec080c34900d6 0x15142f584410bb2)))) (q (q (q (w 0xa66127828f802a 0x203c3c984450fad 0x1e1422287ca8537 0x5c414d85650fe6) (w 0x15943da429b82da 0x29840f9430b8f52 0x9744f5810d1aea 0x33a42e0807f00ca)) (q (w 0xbac719814f029a 0xa6c18584b3019a 0x144c7158da5045e 0x17ac22082991062) (w 0x93c02280150a8a 0x93e0048334808b 0xa6642685531085 0x2df2147c241051d))) (q (q (w 0xddc00689d50392 0x144c1f18da5045e 0xa3c4188d3710ee 0x542a280450482) (w 0x9f200ac4410bd6 0x352c42140459a22 0x207441e884d1096 0x9f671188de8483)) (q (w 0xa3e00e80451115 0x129c28684bd16bd 0xc2e72f887e8537 0x194c3ab892b0535) (w 0x141c27783a508d6 0x29345c784f08537 0x12f452e841f1ac6 0x129c400850d0a22))))))) (q (q (q (q (q (q (w 0xeee454846b100e 0x114147829b0616 0x18744b8429b803a 0xa6c00e84a7139a) (w 0x111606886068537 0x27c44a784430a55 0x33421c44438b9a 0x11a600a8caa88cb)) (q (w 0x2f2a278ce5f1cb9 0x1bd428444ff9002 0x253c3a685f507da 0x173432987570eb6) (w 0x17d41f685108a13 0x173428484430e92 0x16b42e0830b09fe 0x39241d28a410cee))) (q (q (w 0x129c64e861d0692 0x380433e444389e2 0xd9c00785c11c32 0x1d9402c8ca5072a) (w 0xd247248b2919a2 0x327421386210c3a 0x110c14744f1894e 0x11614d8045003a)) (q (w 0x358a221c62b11d1 0x392433b85c11002 0xa3c64e861d0692 0x5402288dd094e) (w 0x344423440458536 0xa3c4458468851f 0xa6e72a87e4851f 0x129c4d88bc719bd)))) (q (q (q (w 0x17cc5dd85b70b0a 0x394c5e3899088d3 0x16dc2c2846911ce 0x337227fc5f31776) (w 0x397c2f44509802a 0x37bc6b783268a2f 0x142425385171036 0x239a284c01509fe)) (q (w 0x19da295c7ff1bea 0x1d3c7248b810a3a 0x37bc27b8b3f0cc2 0x206c6c988010a1a) (w 0x142429584a70a2e 0x13fe00a84ff0882 0x395a284c58b0201 0x14ae00a80450c5e))) (q (q (w 0x1cc28b89b71aa1 0x1ecc429451788d2 0x1fcc3d94549901e 0x38fc45645599086) (w 0x145c2a4855908d6 0x14ac23484a70c5e 0x1104022828f0a12 0x35a428483ba8a2f)) (q (w 0x1142208d111116 0x145c403801511ba 0xeee688888a808b 0x187c3128ce30cf9) (w 0x14261728c31050e 0x145e33e851d0509 0x1f8c444868109fd 0x543ff828f008a))))) (q (q (q (q (w 0x222227fccf3003a 0xa3c02280150616 0x129c0698508802b 0x5614784ff002a) (w 0xc2e19883731465 0xdce00a846b09dd 0x38dc1a9830b0a2d 0x189421384250796)) (q (w 0x25c406986170c3a 0x5423587f306e6 0x129c022828f0a26 0x194708401589fe) (w 0x37bc52e841f05b6 0x346c00e430b8a22 0xa3c0228571045e 0x13c400e4373802a))) (q (q (w 0xa3c0228571045e 0x561b98275002a 0x54477863910a9 0x22c2022c65d003b) (w 0x229a147c8e308ce 0x119c30243739972 0x1142cc859b13ee 0x2fca1b9c373069a)) (q (w 0x2bec27d867507da 0xc5c3e18489095e 0x184c30b873115f2 0x196439e8b19098a) (w 0x90442c81ad08ce 0x21243f28843103a 0x1de44fb8373109a 0x1142cd85991386)))) (q (q (q (w 0x119c34086048483 0x219441e885f1bd6 0x166c2cc82411386 0x3082022c3bb008a) (w 0x2fdc0228241802a 0x90400e4045808a 0x44402e8dc6803b 0x9066328961022e)) (q (w 0xc5e08b8c7d18c5 0x760228b030039 0x2fc037804b0035 0x115200dc189067e) (w 0x176c5a540458846 0x1be0d481aa8097 0x62621f8445086d 0x96a0d4c5691a29))) (q (q (w 0x2bec58281ab85ae 0x9ec437433f8e76 0x8de11b8b2684f7 0x107a1b9c615145d) (w 0xeee1d183a90ef2 0xeec20b8c9d1c41 0x2314212849d0cc2 0xf2e24e850c8777)) (q (w 0x19fa222c62f1089 0xf2a277c5bf05d2 0x1cc42344f189a6 0x1cc38644ff908a) (w 0x18bc4234509802a 0x13c4330849d139a 0x14ae4e188d48a2f 0x2cfa28bc4f10a2e)))))) (w 0x144440983bb05fa 0x1cc33d82e91386 0xbf6330849d0a2e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(5,999912927401312391),(7,119860593524871),(9,119860593524883),(10,139102516093015),(13,126034243265919892595023877),(14,9335079439123485098071),(18,8154397711225463095432),(34,1108007568553976006),(37,74357830281905344760897734),(41,1491011),(55,2150098843603716459575852614696964),(56,3166850113202627106908418604445470220431294481),(57,16979255381),(58,14647106643980540108804),(61,76473413518672111051448468),(65,15089787958356128948230),(69,983027757818553239522131566596),(72,9335174030110769184968),(73,136904298799161),(82,15975119075657098903571),(84,123159597981865),(90,1108007568553951367),(91,1114135),(92,118209647952019),(94,106390158108042179712901137),(99,959382182505652371),(100,990895282651799685),(106,1108007568822427798),(107,8117526762517462917253),(108,139102516584605),(109,959366238378991749),(126,74961333834901890245099640),(127,118210789040275),(128,626467786062473783474191409321),(129,999917328669073543),(130,118209782390943),(141,1148522921024987298),(143,2150128559605231334346751075393563),(146,1044961022799651021),(147,8117553784115361456276),(148,75564874335441879278280851),(149,1031442526463664276),(157,1967621539120760195798232924848140),(158,1085495069048594558),(160,9408979023553701060770),(161,13490184327),(162,11274756136),(163,15099961385),(171,66497967581804913314947220),(172,2039913),(173,122607224676495),(176,1040457421158686884),(178,67103426624814251014062222),(180,75264118773201901591314632),(185,3456759799952352037430425803351889702669139972),(186,4685968447312595968073),(187,990909030104334517),(195,139102986191005),(196,70126147137343280272277672),(197,8265145769249180598430),(207,810742502202318980),(208,1026915284316102788),(209,1026919682362613892),(210,1026919682631049348),(212,111225344864155832655675433),(213,1085471426193268898),(217,262474118076930293647676858374),(219,6862977018274482765959),(224,7933032307332180639879),(228,1148522920622260386),(229,1035927981531660455),(230,1035923583082487942),(231,92914571714612),(233,16711442486),(234,117111478722729),(235,609136625549358436973267959942),(236,70428452293635046798360720),(237,1040432131183132807),(242,96768365977616),(244,128104447385748),(251,1806001728584532012),(257,71335183677961894102401192),(259,11437445230550093045801),(260,102266259734690),(263,37480611392548597034950684),(264,111225344837124888237309997),(267,347128062080528114399027715335780220403870),(270,71335072983970160288530573),(274,1067474069576982676),(276,13577312602188096593959),(278,3992146471252161624255490651304732565120294978),(279,8560329707623531749545),(283,1433767),(288,1080981019228774512),(289,99516675252369),(294,15237474527328661594185),(295,65894242622850079749456006),(299,1031441426616492201),(301,132503634845858),(313,837769598330101906),(317,614073271440084232398845943881),(318,39216871107069651019518920144669016232),(324,6288178403025688196366362231627807),(327,9150593976835685163095),(330,314470925933172214101184864278),(332,8486403092796035375156),(333,16979877940),(334,125906363785349),(335,104465886920854),(336,74357424264360896213958824),(339,1107989974220185750),(344,4868332968210068866360782064042120),(347,1878035133500973082),(349,1139528917520589001),(353,139102516822173),(354,70126147164355531113824388),(355,9298122900031526633561),(362,37480611392548597035008028),(367,1139514621251829917),(374,1148557009375109289),(376,194072325898302),(379,1720444882952609823),(382,1139534415481200760),(383,9335083936125237518498),(385,140200551743650),(389,2821370977238665599849713508932243986595520674),(390,131956697145456),(392,1108016912255041711),(393,9408699764088759378066),(394,1107986125795221654),(395,887301495502028840),(396,9408839372927086542990),(398,12617996333166656675859),(402,1040435979809603719),(405,1396198901371297830),(406,120960709206197),(407,1540282755513507907),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(415,132503299178655),(416,11953940570859454898180),(418,9335097462319832735945),(419,13490167941),(422,125359358738485),(426,954875284611965060),(427,1026932878649892996),(428,9335178533160573739228),(433,12027736550504854511622),(441,76171440408285519812329668),(443,963883583378350214),(444,1035941177416278150),(445,1035945575865442438),(447,7139824176094736843518899025936413),(448,139102651064477),(449,127008023060627),(450,99136972084698533400723524),(462,12617801780),(464,923326993851793540),(466,15100870713),(467,932334193106534532),(469,14295416979),(470,986377388634980484),(471,1368199),(472,119860593524899),(473,539065757810709554696403300039671404560413),(474,172884213875445638383925584918761343156265),(475,8523233532201361793186),(481,995412079304810661),(482,139104932864213),(485,139103322226907),(486,626473226597592426628607352980),(489,846773498512949407),(490,124826276857160326758129737),(491,1139547611097506012),(501,255046176938117856474140295190),(504,314470925970209835031416348680),(505,1139540462862303411),(507,314470019017617729175188652064),(519,8449626716386238996644),(522,8892253978219175354504),(525,132506252460177),(535,2576145825245727513670405222178824),(545,126459139006566),(546,116560313131092),(547,82473305383047),(549,1148557008704086178),(555,122060220711062),(558,1013428127551529110),(562,120960574963869),(564,9335137994716412027049),(567,106389641527148872540069905),(568,963886881912594521),(576,1004404982089474194),(577,1080994217999245484),(578,1148550411030347951),(579,9408924972659309617328),(588,1040435979809628310),(600,959379434061930644),(608,119688342092277903713206338),(614,118211795378312),(615,1071984270166769830),(622,140202833731785),(624,1031445275377049801),(627,6652910155882424384177620761518085),(630,140204712845471),(631,139104395952301),(632,139103322202327),(638,16118796223202415022582265907779985425),(639,1139528367697461300),(643,1080973873006977129),(644,9334710100518767632471),(645,1013430876867518665),(651,1139534415481200726),(659,2256078901934101111751404865223929433687936229304265154577),(661,117660026077270),(662,4685968447862754230310),(663,16980099253),(664,108202919607636518030991401),(665,1139534415078588564),(670,125906229469331),(672,711654512695975969),(677,139103321890985),(685,9150666049822886010953),(688,8412526037911579992116),(698,1085497268139319472),(699,8892371098750475092164),(701,1130507972356915350),(719,1139534415213011140),(722,106390158035981836896362576),(723,103365435736223),(724,136904567349449),(725,1616889031773003879),(729,8486470663287281696936),(730,13429788191944442740780),(733,8892375604550803300525),(734,9335137996365679403184),(738,1080994217999302828),(739,1135039063399170220),(740,1135037413527748780),(747,311994441502579288907440308268),(754,1148554809681158351),(758,77078356160951372085706926),(759,1144046262788145326),(760,76775681939149551442460846),(763,9335011860387176849448),(768,9408979023553700995234),(769,77078245480486929828659406),(771,70126147096801536703266948),(773,72846488539946319787458735),(810,67),(819,1148555905367113890),(820,9076816018191838306482),(821,1144052860663341242),(834,2576145825244768143357088272556068),(837,1616862092597116990),(839,1139536062601142440),(842,140203706269886),(843,1896075923242672166),(844,77078245480477032680317118),(845,1751936540138848260),(846,3481897),(848,99517749108884),(849,1878015339741216787),(850,1842030525603495980),(851,990909025943101573),(852,188574767759422),(853,123709488234655),(854,188574767890526),(855,3547445),(856,1860017436120891414),(857,860283745827127432),(858,3547409),(860,14942340130748496445506),(862,136905774579798),(863,3547421),(864,3547423),(865,421971238626495623837783361260723659489286),(866,70126147164364328548991125),(867,153824911779821020458324547491185597644808),(869,371413446070785582392838266916),(870,1035945575865442455),(871,1139534415078768788),(872,255042247670882124157874937878),(873,3547433),(874,3252551),(875,1783483730447679532),(876,7379355234753204764744),(877,1819512527466643500),(878,16712007895),(880,9297978755151536250903),(882,1031427681043259565),(883,8855256897381701705751),(884,314470925933343354736255344681),(885,3023159),(887,3547447),(888,106390158108042179981795401),(889,76169743042072724611563644),(891,756685010740740136),(892,1026900988382969956),(894,900800198816596040),(898,963870386419851397),(899,3481929),(900,3514697),(901,16712081577),(902,954843394345042004),(903,14610298737421724516418),(904,1134987379439861884),(905,1143994578694602878),(906,1080944183911415920),(907,132503433552034),(909,2810153),(911,3449175),(913,26599578080273431238328342),(915,963850593599782998),(920,3514721),(921,96767896182941),(923,2941225),(924,74356280534697629862477956),(929,1544768760807088166),(931,8412710707491904209032),(933,34156139297190099395354641),(934,3481969),(935,9335101965919057567957),(936,89464975227449398050234376),(938,1035908187637710950),(940,1130533264211607716),(944,1008886589873487968),(945,3416445),(946,810728206269186100),(947,1013430327111630998),(948,657604719426961424),(955,959377233696587923),(956,1139543211574468808),(960,125908377215123),(961,77078245493997728710770894),(966,8855464055267173736489),(978,13490110599),(979,140204712583330),(990,125906632220841),(995,13490380935),(1007,89465565527763905669283876),(1009,9335092958717185171618),(1011,1134994527406293116),(1013,1026930677478531177),(1014,9408965508355497320607),(1015,8412530547011919970441),(1018,69519064370981703439278135),(1020,140203907260578),(1022,1130524467044843668),(1024,15101296847),(1026,8781695141208258961583),(1028,140204713033911),(1029,1117012568181407864),(1032,139103322087612),(1036,9335178533160573567164),(1041,9408979024645091754056),(1049,76170591772482038597779605),(1056,1116993323036344440),(1069,9335137996365947961512),(1070,8560329705973257527462),(1077,14295474326),(1084,981901280825409620),(1085,136905774383158),(1086,140200014823574),(1088,1139534415078768836),(1089,140204712886445),(1090,1148557009039925461),(1091,9335133490566693347532),(1094,140204712411293),(1096,117110136520868),(1097,9408663734191759048854),(1099,1139525066276749457),(1100,963878634367729797),(1101,959359089606967336),(1102,118209782030471),(1103,1139543212245295273),(1110,38387564200847579227545673),(1120,118208171507848),(1128,1035941177416278159),(1141,7140220300586809573379527779024904),(1147,119688342123810798424244268),(1152,117108055801989),(1154,135802303979684),(1155,1026941673467609245),(1156,139100503318685),(1163,954873080286290009),(1164,12618036870511575359561),(1165,1008923978503233625),(1166,77077876437481676621471894),(1168,9113718510239037694120),(1169,8412530547011919970436),(1170,108313439240333),(1171,12148162717),(1172,1148536116574019782),(1173,3383639),(1174,2089320948503085798949074168365064),(1175,1544791853705510950),(1176,255044061096568090691153240086),(1177,3383607),(1178,11342610565),(1179,11437553313642615005225),(1180,16980025520),(1181,9371954918370355814558),(1182,125356406186036),(1183,116561924391109),(1184,99515802632276),(1185,9187564044322738249780),(1186,1139540462862508180),(1187,2089338279360887753965761592606728),(1188,140204713017564),(1189,1148539965200285846),(1190,139100503318690),(1191,3383679),(1192,139100368945300),(1193,122060220833975),(1194,14429905059),(1195,4685896381471549538326),(1196,4685864854623950921759),(1197,959382182840926341),(1198,959382182841196677),(1199,981885336094474395),(1201,7896021713497137275014),(1202,12282355862),(1203,139104798736604),(1205,105014904504479),(1206,140200014921878),(1207,140204712886460),(1208,120960574963893),(1209,16711753897),(1210,11437373169657520136199),(1211,140204712886453),(1212,240188780625143531241661005846),(1213,38387453493361539474456608),(1214,1044945627757707433),(1215,125355601207437),(1216,54407196473381263413510174),(1217,12655038453846748471366),(1218,14295670920),(1219,8707894651363880632489),(1221,29319919527920164950769686),(1222,1040449725517078678),(1223,1013427028241260745),(1224,140204713017532),(1225,16712081609),(1226,81919253839900),(1227,102266461036706),(1228,954868135906754644),(1229,106389051217826614903808017),(1230,139100503220386),(1231,6641507992001781465140),(1232,132506252443849),(1233,756686656652083240),(1234,900801844728102964),(1235,14130714927699797540944),(1236,8892362086054467592393),(1237,819737051435286580),(1238,16712007863),(1239,1116974629257904180),(1240,1139543212245614780),(1241,57730893796494112394510368),(1242,1134989028035821620),(1243,1143996227424780340),(1244,1080945831702069300),(1245,262470492037476332793191841836),(1246,2040023),(1247,109959216545864),(1248,968374537145360519),(1249,2039991),(1250,117110606307475),(1251,62871669742819887648219278),(1252,136905708085417),(1253,132503903371433),(1254,139104999932085),(1255,17114202271),(1256,120960709206164),(1257,125359158239381),(1259,15302557817),(1260,1139548160853319900),(1262,314466089898014505589134327839),(1263,92918800089223),(1264,103366375415956),(1266,105015844151461),(1267,1116972980930379896),(1268,74357498236005667501957255),(1270,8486403092793753395252),(1271,1013428126947205270),(1272,3383655),(1275,2089209),(1276,125355600846888),(1277,16711999689),(1278,9408956492908697215096),(1279,1044934630963486856),(1280,1860038329056813078),(1281,299615645240557876847810379808),(1282,29319919509905216215711766),(1284,12147990664),(1285,83021986971678),(1286,954846142989500446),(1287,132506252402895),(1288,959382179284066437),(1290,16979984541),(1291,13490110609),(1292,1080995317645164711),(1293,628941247698974383220349649038),(1294,8560320698775009566884),(1295,572005537026596895),(1296,1724930340235698246),(1297,3449161),(1298,2109610787560546446077945300156424),(1299,2109610786955935926285395525107720),(1300,136900472979496),(1301,1148557009711120606),(1302,1148557005952614573),(1303,76171182117838041390874820),(1304,1121518367436087446),(1306,4685981958111478079561),(1308,594280740356571443108013219894),(1309,9224412492627606724791),(1310,14094442976435948740702),(1311,3514711),(1314,103366375415972),(1315,4685909874676097925151),(1316,132503433396381),(1318,139103322202271),(1319,846776247694762153),(1322,130870057148278909912268808),(1323,8486529193585601749044),(1324,1144046262788087982),(1325,1040433780048076967),(1326,139102516814029),(1327,122060220784775),(1329,103915996954786),(1330,2292184664666116030829683314130976),(1331,2292179711696774792755625400336416),(1332,1148555360644874430),(1333,314470926191642821510035800095),(1334,135802303979668),(1335,900799097895395409),(1336,108313439338637),(1337,9335097462319832473764),(1338,529886094069927426678065651750),(1340,136353669947512),(1341,8560320698775009263749),(1342,140200014946454),(1343,8523395679379461947524),(1344,76473708756673475160637560),(1345,8117526762517597233299),(1346,1031445275242299525),(1347,9371909852130196578344),(1348,16712007911),(1349,76775977105068579482034350),(1352,594278926303840326245927731336),(1353,33249297426071185527193622),(1354,93997819650032720083730440),(1355,138552693194805),(1356,9187509989583680348329),(1357,13490266260),(1358,116560313163828),(1359,13490364549),(1360,38387564223371075324862505),(1361,1044961022799618212),(1362,118211795779732),(1363,9335178527112722612397),(1364,138552827387990),(1365,139104932503720),(1366,76472860120867245435191336),(1367,104465752670353),(1370,1139547610291863733),(1371,1148557008569802914),(1372,140200350335121),(1373,139100369068205),(1374,520008286142058536432497507153451594473534),(1375,968391031162069127),(1376,1720444884228038750),(1377,314470926191642825358326612016),(1378,38387564232378274579873840),(1379,1724939137402593318),(1380,16712081639),(1381,1121523316177813670),(1382,8117414164280441471121),(1383,631419243840446821342454792354),(1384,1080995314960498832),(1385,9076811512392852299974),(1386,136901277958196),(1387,1040455223679312073),(1388,9298239956233342033961),(1390,103915996954748),(1391,103915527094429),(1392,118210252169382),(1393,8855391997672062066729),(1394,1026924081684324520),(1395,9372081014208897974367),(1396,1107994922022486151),(1397,74960337616136971368841336),(1398,8855473082259450224692),(1399,13208440776058034642985),(1400,108203546837467422882717769),(1402,12148162693),(1403,64986515114354796263473287),(1405,132503768940703),(1406,9187514494832574906515),(1407,8855464075059792781364),(1408,100617126428829),(1409,2040039),(1410,96768567296159),(1411,8117526758669507674244),(1412,14228414585),(1413,38387564205356127059689510),(1414,314470925970277389024216006687),(1415,68010305438936717872816274),(1416,116558836768798),(1417,123709823754441),(1418,139103322087625),(1419,1228933),(1420,3481959),(1421,16711999717),(1422,138552827224150),(1423,139100368961693),(1424,12147892357),(1425,12148039801),(1426,136351522422869),(1428,120960574890117),(1429,89071113445521),(1431,139104395649186),(1432,1116985626119446648),(1433,103366375260305),(1434,140200014921894),(1435,103366240837765),(1436,1116972980930379901),(1437,138550545686580),(1438,1135043455539413044),(1439,139100905914530),(1440,7305658338148367868039),(1441,1035937876733272169),(1442,138552693194873),(1443,136353669906485),(1444,138555109081173),(1446,16711983305),(1447,138555109081141),(1448,15237474528978331689033),(1449,8855473099851636269140),(1450,8855401035659521876039),(1452,117112082432133),(1453,16577634437),(1454,117112082825397),(1455,12618036868861905264713),(1456,136354743689336),(1458,124807187701924),(1460,8781690634858913120422),(1461,118211795779765),(1462,1116992766971650089),(1465,810735354235617332),(1466,1080989268317249641),(1468,8412670170691841892436),(1469,8855464092651978825812),(1472,127555094257828),(1473,15302295673),(1474,626473226597632967273738838226),(1475,8412616116501197168692),(1476,7785431311700773118084),(1479,139100503163025),(1480,12987503176741796053024),(1481,103366241173637),(1483,12617965727),(1484,812122821762973238486863740936),(1485,9335165022361691324597),(1486,1148557009710989502),(1488,102266460979345),(1489,7822131125818600448055),(1491,11437445227251558064150),(1492,1116994974048518160),(1494,38386973864503724363726880),(1495,89467041415934979422363686),(1496,1148557008100319422),(1497,77078171589914098054824056),(1498,77078356169944824760729720),(1499,89465565527763906139070500),(1500,7527068804979180544132),(1502,14093884489946423025695),(1503,7674777890300112208007),(1504,1148557009979285692),(1505,77078356169943726322843768),(1506,1139527817807634633),(1509,1144034165945630846),(1510,13208440776058102145094),(1512,968387732626989206),(1513,1040453574143418569),(1515,12282355871),(1516,959375034605936761),(1517,139100503318692),(1518,446504633550722664533097488588155801108486),(1519,108312969494662),(1520,9335165015761937146024),(1521,1026940575633997924),(1522,1040449725718405270),(1523,968378385771700374),(1525,76170591758968490734878868),(1526,65894390187793823386845316),(1527,8892375605650314944687),(1528,981902380337037398),(1530,2109610787560398836092709978243080),(1531,136903493329064),(1532,8892371093253386739848),(1533,9150670547930928717944),(1534,8412674679794329354372),(1535,1049450876786745509),(1536,1080994217999302846),(1537,963880279541031001),(1538,139104798285981),(1539,2109610787560398804564761391538184),(1541,138000857333908),(1543,954862632442249232),(1544,1080983771162443888),(1545,13614134027244725207072),(1546,2292179711696774801765023678332960),(1547,1144032512986611838),(1548,8560293666731079549064),(1549,8560329692229227577479),(1550,9408965512754818957487),(1551,1148557009375371469),(1553,1067478469435760772),(1555,9076649365212134449314),(1557,981886983952621719),(1558,106389641527148872808988745),(1559,74357535057427424991166601),(1562,8265145769249046364316),(1563,123709957988553),(1564,123708951306399),(1565,125355600879656),(1566,138549740380200),(1567,1121506819408568360),(1568,954862087519248519),(1569,1720444882952609847),(1570,138549740216360),(1571,9335178522162772713645),(1572,11437373169657520111635),(1573,1720444882952626235),(1574,8855473082259047522356),(1575,756692158707171368),(1576,136350717157416),(1577,64080447947945132453707920),(1578,1035950523265114246),(1579,14429888659),(1580,136350716829736),(1581,756686659403808808),(1583,609136020865038158979241525385),(1584,11342700679),(1586,10671497351),(1587,14093884491596093440062),(1588,2292184663456931934276724996833312),(1589,1080973868241920017),(1590,14429520007),(1591,14429593735),(1592,136349106544656),(1593,122060220211335),(1595,118207433212039),(1596,29319845722928919699775517),(1598,1212551),(1599,76473413554725100279439560),(1601,1085497268072390820),(1602,136905708413157),(1603,86321730297989),(1604,1108003720128938134),(1605,103366958029716727928528918),(1607,1148539961643098269),(1608,140204712829085),(1611,38387564223371075929227344),(1612,135803981824147),(1613,76473007717346079250292900),(1614,1031445275242807497),(1615,257522661258232988006093078536),(1616,981897982156275784),(1617,11342110805),(1618,1013429776953188487),(1619,1144031963700273247),(1620,132506252460233),(1622,123709957988497),(1623,120960574963845),(1624,887312492832915590),(1625,4685864846376875319318),(1626,1121518367436087431),(1627,1031445275242733716),(1629,945861454095721044207530131508),(1631,837764648178663557),(1632,9335178522162974015650),(1633,792726454291046533),(1634,106389051217824415410806801),(1635,106390158035981836895911967),(1637,12618144951954359902239),(1638,1013429776952729733),(1639,959376683940782227),(1640,1031445275242733749),(1642,1013423728363823254),(1643,1040449725517054102),(1644,136354475253856),(1645,1108003719927611575),(1647,76473450452714098546819241),(1648,120960574455955),(1650,1031441426750709908),(1651,140203907473567),(1652,9335178530960543547549),(1653,140204712960173),(1654,65894242622850078675615876),(1655,1108003719927685270),(1656,13872496541112807792696),(1657,1008916275814670423),(1659,1441855),(1660,117112082899092),(1662,574473397570472581674774593668),(1663,262463237744553761983627837444),(1665,127005875388591),(1666,16712081637),(1667,1135026966690889852),(1668,8412679160296561352741),(1670,140201759989950),(1672,139104395993301),(1673,2576145827361938038853907807453232),(1674,111225344864159682557190192),(1675,1139534415213011125),(1678,9335137994713928704162),(1679,1148557009375518882),(1680,1008926177124515936),(1681,5132046388762417671152144211083433),(1684,1139543211641258146),(1685,8560329705974398263431),(1687,959366238110515324),(1688,505136361888344150899965427844),(1689,140204712902839),(1690,1212439),(1692,1040457421494231173),(1693,1148550411634647206),(1695,14295728309),(1696,1697891148137685030),(1697,1204360),(1698,1139543209560907938),(1701,108202661339699891323461673),(1702,1085497268072390852),(1705,626467786025566774630070681732),(1706,981897982156111924),(1708,1139547610023370914),(1709,139103523217576),(1711,77078245453459833969107103),(1712,9298172442926567202940),(1713,1035947774888738918),(1714,140199880630434),(1715,140199545028765),(1716,140204712468642),(1718,100617461981308),(1721,981897982156013608),(1723,1144019320927789214),(1725,17114833079),(1726,140202632265839),(1728,626464157218677831915835392145),(1730,92362802389045),(1732,105015642783906),(1733,111225344837137533896097839),(1734,8449514108801221148808),(1736,837764100033626271),(1737,139099563638943),(1738,9372067513853228646472),(1739,596741507091464576815783280772),(1740,136353669611573),(1741,2292184663456931943283924251574304),(1742,9150296695278269636637),(1743,70126147101307335890870441),(1744,16711999657),(1745,136905708314793),(1746,9335097462319832473769),(1747,1116980128896811128),(1748,74357830281905344559308966),(1749,8449455563106382291106),(1750,1148557008704356559),(1752,1116972980930379829),(1753,136354743648341),(1754,542270936400149693301561327748),(1756,1139546510780178601),(1757,1135000024628928636),(1759,12148088965),(1760,16711983273),(1761,5132071149981424160061994871103650),(1762,9335178527110574915743),(1764,70126184003803232857030790),(1765,1112516666678870180),(1766,38387564200849228494987337),(1767,11812593807),(1768,132506252443853),(1769,9335047913926496157736),(1770,1107986125593821331),(1772,127555161366691),(1773,9335169517714511872120),(1774,9150661540731674001528),(1775,140204712779959),(1776,1148557008704340130),(1779,9335169516062693638264),(1782,103365637062815),(1783,139102986404002),(1784,963883583378350223),(1785,1860056472676524126),(1786,1148557008569884834),(1787,77078356178969069063225506),(1788,1148557009710866622),(1790,9335065932723455115348),(1791,4868347811700819969224377199304756),(1792,851279296895164548),(1793,1139514071965778079),(1794,21103786620225480697445307646606786604),(1795,9150296695277598728215),(1797,8560320698774204096645),(1798,76473745681695617137934504),(1799,66498779337624996866474116),(1802,127554691555400),(1804,9335083949870810767524),(1805,9335169515514951745656),(1810,860289795288826018),(1811,38386973837479377283317782),(1813,8560329707623531487365),(1814,14905446626656480772125),(1815,12618144956902229598230),(1816,15237582615368985927702),(1819,1031444175731146949),(1820,1040432130780577942),(1821,1008928926440464542),(1822,9335047913926496256052),(1824,136353670398036),(1825,76776124638460726039216215),(1826,139100033441954),(1829,631425893744251072978300952696),(1832,8892402629996657107120),(1834,16980025507),(1836,136354743648309),(1839,139103322153167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeee4628d111501 0xbf400a862f09fd 0x13c424e89cd0a2e 0x1cc3fb42fd8cc2) (w 0x36aa2a4c7fb0a2f 0x1a5a2accbdb05ca 0x19fa2cdc76b034e 0x167643c8dfd0b82)) (q (w 0xeda2dfc3e30c19 0xede289854302f6 0x15da2e7c4d9186d 0x30446b1833117da) (w 0x15de00780130012 0x39022eac9550ff5 0x23522ecc4a71386 0x259407d85dd8c5a))) (q (q (w 0x1cc4e182ff167e 0xbfe2ec80730baa 0x19b417f8d6d0ab1 0x156600980dc85ff) (w 0x3ec2e78111162e 0x177603985dc8bb3 0x270c2ee89d71189 0xbf458a84ad0bb2)) (q (w 0xbfe17f8d5b094e 0x152c6a1800701b9 0xbfc0358a9b133a 0x336a17fc4a7095a) (w 0x21e40398bf10c9e 0xcc419983351102 0x20041d880130012 0xbf43e38b1505fe)))) (q (q (q (w 0x259407d84f685ff 0x107c4088b3f17ae 0xbf428688010a22 0x2e3c59782ff1af6) (w 0x2fc4039887885fb 0x17a64aa85488bb3 0x542ea45eb85fa 0x17ac21683bb05fa)) (q (w 0x177217ec2ff1386 0x17a44a643bb9386 0x22f22eac2fd094e 0x11c40278e43085e) (w 0x230c4138ae30f0e 0x1cc46288c91142 0xeec45b442f8882 0x26745c785d5085e))) (q (q (w 0xbf425385e9165e 0x13e44e18d7b05fe 0xeec07d8c528777 0x17a44ce8b8f0baa) (w 0xbfc17e84a7095a 0x1154310854285fb 0x18b459242ff8c96 0x372c31084548777)) (q (w 0x191c515442f8a46 0x22ec31c884488ab 0x18ec3b243bb8776 0x21144de8d988bab) (w 0x21522f4c63b0bbb 0x17742f485eb8c5a 0x181621685e9937a 0x167a2f4c4a70bd1))))) (q (q (q (q (w 0x3c00983b10662 0x167e2098ccd10f2 0x17746888a5d083d 0x143440084d30b3e) (w 0x167e30285e90a22 0x1440448371008d 0x167438680f9075e 0xdc626c8cac8113)) (q (w 0x2241b8862d1bb5 0x8c424e80cf04ca 0x34741918def12a2 0xb9462b839d1576) (w 0x9d468b89391ab6 0x202044c9bd0b3e 0x391435984131986 0x45c1748b3f112e))) (q (q (w 0xca419381e5142a 0x79604b825d00ca 0x42c1bc87670025 0x365c6918c4101ba) (w 0x8040fc854b1a22 0xc9c11f8a15046e 0x15621b8c0890496 0x107c28884a7093a)) (q (w 0x28540f2854b06e2 0xeea1b8c0890496 0x152c30d853b0ae6 0x92c193823f046e) (w 0x10ac4b38c5f0cee 0xefc06e80ef1a86 0xdc4255851114ba 0x92c50a854b137a)))) (q (q (q (w 0x18bc3b243718112 0x31f407789e7073b 0x152c4de83710222 0x330c49a43718112) (w 0x224125823706e2 0x1f94317881286e3 0x26f44088b3f075f 0x18bc40543bb8a96)) (q (w 0x26f41b883bb1aaa 0xdc6044854b09e2 0x1c471680a50001 0x16b42fc87530d7e) (w 0x17340d781b10cf2 0x37c0d382ff11f6 0x5ac485890308ae 0x16b42e685f8814b))) (q (q (w 0x5860b0867911f6 0x2940b086eb052d 0x1f6448987b71216 0x14c317886f0f2a) (w 0x1514179845701be 0x18b44224053885e 0xbf40298855014b 0xf440f2854b137a)) (q (w 0x129c49f84ad0912 0xf7422a83ed1002 0x914191845701ea 0xe7c04488190652) (w 0x136428783d9141e 0x265c05d82c106e2 0xc8c00b89350056 0x22459f83a70652)))))) (q (q (q (q (q (w 0xf6422b80ef01f2 0x14e1b884d90a1e 0xac125823703d9 0xe9c029805f126a) (w 0x115c07c80ef075e 0xdc426c850f07b2 0x14e4de80890a96 0xcc4440862d10f1)) (q (w 0x3c00983b1066a 0x13c458a880b0012 0x14e4de80530b9e 0x442044c62d0889) (w 0x19c421416181ea 0x3ac3b441af8efa 0x6c603380610eea 0x1f2c3c280eb0db1))) (q (q (w 0x45c0888c7d0362 0x796174896a8363 0x4a633182db0251 0xbfe0fe820104c9) (w 0x328471b84a5086d 0xebe2bc8dc286e3 0xeee431807310c1 0x16d2217c3fd0a4d)) (q (w 0x22ea222c6a50e82 0x9b412d45278c72 0x17ec1fe878a8ab3 0x309c5278d8887fb) (w 0x16522cecbe704ce 0x7c412f89970f7a 0x5fc29f41f183da 0x138c6aa459f82f6)))) (q (q (q (w 0x5427f45b589d2 0x160416245cf908e 0xf144de8548858b 0x177612f8dd88a93) (w 0x17a60bf817b16d1 0x18a43178d2f0fc9 0x2b2a2fcc1ff02f2 0x18160ff817b1516)) (q (w 0x25e22f6c63d0bd9 0x183e1af83f908ce 0xd5a331c5b71905 0x340eb467f9c6e) (w 0x17a20ebc17f02f6 0x5f444845e986d2 0x315422d469782f2 0x108c32780fb12a6))) (q (q (w 0x1a9667c83568d3f 0x116c275838d06f1 0x190432d8a31022a 0x160c50e438d8846) (w 0x36c235bc17f02f2 0x282c31d870d071a 0x3400380110e4e 0x203a1c6c7bf0a52)) (q (w 0x1ffc2c086fd1b9a 0x152432e8b4d1036 0x204c401881713ee 0x4431786390c6a) (w 0xe361c6800d000e 0x1b661be85931c29 0x1bb43fd8a3f1995 0x4437b8207137a))))) (q (q (q (q (w 0x206c17d800d000e 0x18d440b46f593ee 0x203c4c1844c8e33 0x39c268835f0df2) (w 0x19743fd85890b1e 0x1bd436c86fd137a 0x1c00889f71036 0x1c6d8838d001a)) (q (w 0x2c4a1c6c00d0022 0x152438c46d9894a 0x1bd631c86f88a93 0x4423389bd0e4d) (w 0x1bd237ec00d000e 0x1ffc37e87f3169a 0x3400380110a92 0xe361c6862f1026))) (q (q (w 0x205a2a4c6370fed 0x74c6d846fd8c52 0x340038011071a 0xe3659187e483a7) (w 0x1fdc14d8633102d 0x5f40e987e51122 0x18b44f341d382f2 0x1cee317838c8e33)) (q (w 0x2a8a39ec6310df1 0x145a0bfc17f02f2 0x74c3aa4517803a 0x2b2c2f283768e83) (w 0x17960bd800d0c0a 0x14244098da10a2e 0x110400680070022 0x181631a87648a2f)))) (q (q (q (w 0x1c0bc817d1122 0x1be42a48011001a 0x3400380110bca 0x201c28b88170882) (w 0x2ce42f9837d03a6 0x74c4038517102e 0x3400380110be6 0x26f4409417d86fa)) (q (w 0x440be87270e76 0x1d020bec00d000e 0x145e00680070022 0x201a148c2ad0521) (w 0x2f4a156c1d313f6 0x1fcc3a085e907ce 0x1c284872702fa 0xe722a4c00d0022))) (q (q (w 0x13842e2867d15ba 0x15241d8849f0cc2 0x7fc0fd85f30576 0x1c9c336817d0fe6) (w 0x4400389e70a12 0x1c4f38b09001a 0x279c37e800d0022 0xab400680070022)) (q (w 0x1ba20bec17d0fe6 0xef428641fb85f6 0xab624d850c83ff 0x3d44f742bb89a6) (w 0x1796316870c8a93 0x17a627d8df30e51 0x14fc29c823b0bdd 0x1bbc3b88ac08477))))))) (q (q (q (q (q (q (w 0x1be65b5870c8bdf 0x279c37ec6290e21 0x279c31686f88e77 0xe740be8331137a) (w 0x28ba1cec9bd13ce 0x22042ec46f98b0e 0xcd419886350e22 0xeb41d083a7073a)) (q (w 0x18ec386474182fa 0xeb433688328e8b 0x10dc21d87410742 0x1d140be8331066a) (w 0x2f8c2c38d528e83 0xcdc3a087110c72 0xe9c0e882750662 0x1d060be83ad0742))) (q (q (w 0x1bf64f385090df9 0xe9c1ce8bf10e82 0x32840be83ad0742 0x5f41d083a7075a) (w 0x5f419a8e0e8e83 0xe5c03484208e8b 0x142441940698726 0x17cc034859313ce)) (q (w 0xe745f883330662 0xe841d383ad1942 0x1d143a086f702fa 0x220431a871080d3) (w 0xcc421d80690a13 0x1a62f2817d066a 0x1a4405859312f9 0xccc19887410dee)))) (q (q (q (w 0xe841d383ad1942 0xcc45ae406982fa 0x1a43b285e5866a 0x1d060be862d0e1a) (w 0x1d0440586f90e79 0x328419883370be6 0x5f41d083a7075a 0x2d742ec473d8cda)) (q (w 0xcd4198873d0e22 0xe841d383ad073a 0x1a6034876502fa 0x1c422f2c17d0bc9) (w 0x179438685d90c66 0xeb41d083a7073a 0x17562ea85e582fa 0x3482302c5e50c09))) (q (q (w 0x18f43898dcd1102 0x1c446d087550cb2 0x2fc419a83310c0a 0xeb41d083a7073a) (w 0x1754386806902fa 0x119c2848d208e7b 0x2fc419a83310e7a 0xeb41d083a7073a)) (q (w 0x17943b2806902fa 0x142239ec5d50e1a 0x1d940be83350662 0x14262ea870d0bca) (w 0x18fc11d856f0de9 0x17cc3898dcd0eaa 0x17943b28333066e 0x34841ce8bf108ce))))) (q (q (q (q (w 0xeb41d083a70a12 0x9ca11dc06902fa 0xc4c2f682010f4e 0x189c2b7878309e6) (w 0x1c4400e865f1aa6 0x142411d863d0c0a 0x17942ea870d0e7a 0xcd419883370be6)) (q (w 0xe841d3839d17e2 0x1a41be817d075a 0xe841ce8bf10dfa 0x8ee0be83ad074e) (w 0x2d22139c4df0015 0x15a4485431380e6 0xe76068843a866b 0x99c53e80411669))) (q (q (w 0x30406787268083 0x3b407b87268743 0x17402887268a13 0x15c02f87268adf) (w 0x33e45ff843a8bab 0xd5a2f6c2870bcb 0x185c5ae8cf903aa 0x1a945ae46058cb6)) (q (w 0x64c0f486048d4b 0x23244db8bf7032a 0xdbc025460590b2 0x84c10f85f08097) (w 0x1814489421383f2 0xbc28d81a28be3 0x28c1ef809a8a37 0x1bd62dc851e8c0b)))) (q (q (q (w 0x19e237ec25115bd 0x68c0cf85190436 0x197428d843b01a2 0x67e32c86130c2e) (w 0x9d40cf86351229 0x86e27280d4833f 0x146e0d6835f0e45 0x183a0cfc19f1225)) (q (w 0x19744894713898e 0x162431c88f28e7b 0x67e489819f0e7a 0xfbe26183ef12f1) (w 0x67e464819f0be1 0x26da261c6291229 0x4422f8c19f0c5e 0x108c21d802f182e))) (q (q (w 0x38da017c8c90be2 0x29fc22d847707c2 0x115a2f8c64b0846 0x2b4a39ec3e307ce) (w 0x16723a0c64b06de 0x12946e8459d8c9e 0x4c623d81308e8b 0x130a063c427018d)) (q (w 0x232401788d9002a 0x139471b402f833e 0x130e1a5839c833f 0x24523b4c9f71191) (w 0x1da44fb88e7078a 0x6b43a1844e8ee7 0x39c26883a51072 0x1cdc298444f86be)))))) (q (q (q (q (q (w 0x2b642e6873783be 0x251c4788d05121a 0x18fc47e835f035a 0x22cc32e86590a8a) (w 0x16402883a51072 0x30c4da87111b76 0x4540888b170092 0x13e42168773078a)) (q (w 0x18e45a688f08e87 0x113e17d844f1166 0x243457885cd0d15 0x370438588b311e2) (w 0x2b9c17d844f12e6 0x1d0c47e80f10fb6 0x26f432c88d70c7e 0x26d427c877313ee))) (q (q (w 0x3440618711085a 0x113c42b468b878a 0x3ac2c482830fb6 0xe3c1988bfd0bca) (w 0x10ec47e811718fa 0x186431f868b0e86 0x235c4388b5b0c2e 0x26f44e1865d0cb2)) (q (w 0x10b41e28773102e 0x173c59d444f89f2 0x1d92345c8550882 0x1d0e00f80c300b2) (w 0x1dce1cf83a90971 0x1dd65f683650011 0x11dc1ed83bd1aa9 0x14c412285aa8eff)))) (q (q (q (w 0x211c57689ed076a 0x20fc4fb89bd10b2 0x20f458d884d109e 0x15146e0881d1386) (w 0xed62c088530b0e 0x215c4de844f09fd 0x24f432e83b50b57 0x2b4434843b58b56)) (q (w 0x3e407787648b57 0xbc617885008f07 0x1f0a3c2cdf51bf1 0x26f427f479181ea) (w 0x21223cdc857085a 0x1db4560479d876a 0x214c2628aef1632 0x26f44c9883d108e))) (q (q (w 0x20744fb88591386 0x213442b83c51092 0x210c3cd884513f6 0x21323cdc84312e6) (w 0x32144298dcd1636 0x1e6c23389f710b2 0x1e9e38588528f47 0x119c6d0884d1b9a)) (q (w 0x1ea64fb88590f36 0x1e8c58d8e0d1bfd 0x27dc42c87a9003a 0x13fc3cd846706fa) (w 0x1e7456a88570882 0x1a2e1da868a89ff 0xed43cdc62910a9 0x1e8c02988568f47))))) (q (q (q (q (w 0x24f2345c68b108e 0x131442386dd0b12 0x21541da884909fe 0x373436e88468f47) (w 0x18c465d884a8f53 0x21323d9c729129e 0x325a3d4c7a91512 0x1624426884b0b5e)) (q (w 0x1e8c3d485450afa 0x1c2c42983f909fe 0x15f642a83b51092 0x21242be846715a9) (w 0x21622bec855076a 0x21542be87a393ee 0x1ea631884fe8afb 0x2c64145876d0d0d))) (q (q (w 0x16044258d4b07d6 0x190c41e81ad0cba 0x2074564884d0cb2 0xed44248467098a) (w 0x27dc42c89bd108e 0x3734581884c8517 0x211c233828b10a6 0x21244fb8859137a)) (q (w 0x2c6c49e428b876a 0x21542be828a876b 0x13fc2d4893c8517 0x30c54e43eb9086) (w 0x2c5c088805900d2 0x13fa2bec843022a 0xd1c5b947b38f66 0x5bc0b887c30f42)))) (q (q (q (w 0x1f0a1a3c3ff0a02 0x2654068816d16e6 0xd0c5dc47b5908a 0xec1ca80a1013a) (w 0x140403483ed0086 0x21143da80cd01a2 0x6bc6a181170c66 0x15f43d983470efa)) (q (w 0x214c1f58847098a 0x1a627f88431326 0x21144ca8cb71279 0x1a4244848f092e) (w 0x2124034c4ff1086 0x215414588430126 0x2152049c8550f46 0x156419041af93ee))) (q (q (w 0x77414686868517 0x37c518884483bb 0x12f427f8a930c66 0xd0c56386828687) (w 0x5d40344343835a 0x21540498343108e 0x1972034c1af10b2 0x14a40348aed1286)) (q (w 0x6bc42c885509fe 0x1a41da884c80d3 0x212a034c85509fe 0x270c41e40938f52) (w 0x21540ac885500d2 0x24e049885480d3 0x261c1b983c9086d 0x73c42188450692)))))))) (q (q (q (q (q (q (q (w 0x185c320884702ea 0x196c4268aed0c2a 0x17cc04985891636 0x216442a84ff0cda) (w 0x1e9c034881d035e 0x1a642a8069103a 0x24e57d825315bd 0x5d658086fd1665)) (q (w 0x1a642a80690f39 0x2cfc68e41af8c52 0x11fc313434384a6 0x2ae05380ab08b2) (w 0x11e42f880b10c4d 0x108c05584390876 0x12a055c5130c96 0x16e46a6404b8c96))) (q (q (w 0x12c6aa80b19c6e 0x34ac71587650156 0x1594289881d10a6 0x1f9442182990ad6) (w 0x1dfc1c942998a8a 0x115a1a3cbd306d2 0x1dfc031805b133e 0xeb202dc393072e)) (q (w 0x10346aa878101a2 0x16c1b589a90fca 0x95c1a4812b09c2 0x21346268555103a) (w 0xa641a484e1068e 0x1ac5fc405b8a8a 0x1dfc594878280c7 0x15845e9898d00c6)))) (q (q (q (w 0x16c5c38aff14ae 0x14055405b8846 0x2ae2da894a80c7 0xa661a984230739) (w 0x115c3c18b830112 0xd1e1ec85cf0efe 0xd1e1a38e3d0111 0x2cea1b9c4cb13b9)) (q (w 0x3d406a4347868e 0x190402240d58c82 0xd2431086f8808b 0xd1c034439d99ca) (w 0x132c3c88456868f 0xffc4cd43ad897a 0xd1c2708088876b 0x19b427f88550b9e))) (q (q (w 0xfae3238784868f 0x17aa206c6471bed 0xe5223cc66d09fe 0x211409583490e86) (w 0x21542e7836508f2 0xd1e1a3866d09fe 0x21542e78e3d09c1 0xd1c044866d09fe)) (q (w 0xd1e33684ff10aa 0x24ea23cc0611711 0x13a422a447f873e 0xd1c5c144558bbe) (w 0xd1e33684ff10aa 0x202025c56d0095 0xd1c59d42218442 0x15661ba8cd68aab))))) (q (q (q (q (w 0x3e422d86410f35 0x108c1a3885706d6 0x34450843479086 0x15f606886a68ac3) (w 0x1e0c08580231549 0x132c17d8bac8047 0x1e84055816d10b2 0x18a442b8381095e)) (q (w 0x1d92055c4890846 0x15842758c730756 0x8c3e184231c7a 0x1554421410b9676) (w 0x8c08580ab08e6 0x9bc2d940ab907a 0x1d9406189d10156 0xd1c0358061131a))) (q (q (w 0x13d21a3c4231086 0x3fc1b7847712da 0x2ac34f895304de 0xd1c1be84f902a2) (w 0x108c3b280c30872 0x10dc19c8bf481ff 0xfec0b780ab0757 0x31cc3be8abf097a)) (q (w 0x12421180510072 0x2ae1a3847300b6 0x108c055856101fd 0x2ac34588488157) (w 0xfec0b883aa8157 0x319401c877d075a 0x27444ca80c30eca 0xd1c239810b0afa)))) (q (q (q (w 0x1f0c4c0868b1092 0x10b4220805b0156 0x19fa02dc0490846 0x2a9467c84770716) (w 0xe43b280c313a2 0x28c42b0845b19de 0x108c02d88550c82 0x2f6421d40238046)) (q (w 0x1a43c180d10846 0x16c011811480b7 0x28c405383328047 0xeca022c045196a) (w 0x1994301405b8982 0x330411f8a2a80d3 0x2742055c65f0d26 0x1162118caf008a))) (q (q (w 0x3fe28985731b49 0x42e01483c706a9 0xd1e15c82151c49 0x19042158c2f15f9) (w 0xe2e2b5865286ab 0x8b210ec21d079d 0xf8434c422d8a52 0xdb44f443ab86ee)) (q (w 0x88c522436d8c9a 0xaa21d6c19b0a42 0x19340e18805047e 0xae615c89e0847f) (w 0x2b415c80b30931 0x27840538498815b 0x2b431382bd0582 0x2b613385130c9a)))))) (q (q (q (q (q (w 0x144c0e183ad0411 0xa9215cc0ad0022 0x193415c8267014e 0x14841118284857b) (w 0xc4410442238336 0xae429d82bd0446 0x144c3268011015a 0x198c40740ad84ce)) (q (w 0xcc215cc17902fa 0x148c01686c506da 0x99c289819b0446 0x2ba442e42bd815a) (w 0x99c289864d038e 0x1c344d68718875b 0xa7405683ad0767 0x203c35b81d6875b))) (q (q (w 0x1bd400741d782fa 0xb0431384251c6e 0x14dc1bb80430552 0x2fbc2dd820904ce) (w 0x19341d681d70a26 0x29ec19842c18bb6 0x26b439d43778a46 0x71c1bb819d0b6e)) (q (w 0x144c05682c10a7e 0x147c32683ad03ae 0x14fc0e3837717be 0x75c05685130582) (w 0xdda160c64d075a 0x14e40e38333033a 0x75c05685130a76 0x1c521e3c64d075a)))) (q (q (q (w 0xddc0ce83cf8476 0x88c21985228857 0x1a340e486270336 0x10c11f82a914b2) (w 0x144c21581c710ba 0xeb40eb80ad04ce 0xe4a111c3c70c9a 0xd24199851f0bfe)) (q (w 0x88c160836d1c16 0x19341d681d7078e 0x2daa0ebc0ad0a26 0x75c056837717be) (w 0x19ac19642238a26 0x5f440782b91a76 0x189c111817b040a 0x144c13381d70846))) (q (q (w 0xdd44f442058c9a 0x176c2e342238c9a 0xa14290800905ba 0xcc40168bdf06a2) (w 0x6741d9402d8a26 0x824334802d0a46 0x14e42cf81c3057a 0x2b4133864d0a7e)) (q (w 0x144c0eb8223040a 0x36a433985c6805b 0x10a410486270386 0xd4414280090cd2) (w 0x67429185210d8a 0x99c32682bd0666 0x144c1118205015a 0x75c016836f06d2))))) (q (q (q (q (w 0x5e40bf8cfc815b 0xb41b480ad000e 0x144c0eb8223040a 0x2b60be880e805b) (w 0x99c14e8dd50e71 0xb42b680ad0a6a 0xc441db417d8c9a 0x1a8416b8a6302ff)) (q (w 0x2b4133864d13c2 0x75e0be802d0ada 0x1b92102c4af0cf9 0x76a111cd8914c6) (w 0xc44111423f81ee 0x15b40568267064a 0x19340e38543005a 0x88a0e3c17d0a26))) (q (q (w 0x2b43268499062a 0x5fa142c02d0ada 0x2e4c16b8a6305c2 0x71c14280a7079e) (w 0x2b4133864d03ae 0xb60be802d0ada 0x1492053c10703b5 0x1cc41441078216)) (q (w 0x18d446b410b904e 0x20dc19a88b082fb 0x1cc46a417f8a0e 0x3441d341c7918a) (w 0x12946b941d78186 0x3444f341db8936 0xb9470142858186 0x99411981648553)))) (q (q (q (w 0xf0c331416585fe 0x111a15ec5b71a9a 0x9ac11d42c181e2 0xb76143819d0502) (w 0xc0c34085f91331 0x129440543118c5a 0x4f405643158936 0xc9635b80ac827b)) (q (w 0x37f2189c62d0625 0x33cc1474335894e 0xd462ee80ac851f 0xf2a1b4c0fb0a11) (w 0x139406a436d89aa 0xdbe72a895081ab 0x35621bac1fd197d 0xae43f143779caa))) (q (q (w 0x8be2c5822e8573 0x88a094c3010251 0x5ec7224223860a 0xc06155893682f7) (w 0x1d3a0c3c4ad030d 0x16842224305893e 0xebe30983ae875b 0x4021d9c0ad1239)) (q (w 0x158c2734101845e 0xec61d88576845f 0xfba1dbc0d30d49 0x153c64f43c386ba) (w 0x22e197808a878f 0x5ca038c16b00e1 0x74421741738556 0x32a423b89a0865f))))))) (q (q (q (q (q (q (w 0xfbe1cf84ba8797 0x20e2214c009079d 0x1faa215c8b30ad6 0x2722217cb7504be) (w 0x163c32b44338c82 0x132c17d83f6888b 0x126603988ba888f 0x12b607780f90ec1)) (q (w 0x2282260c0cf050d 0x36c1db44d58c6e 0x26fc0e78dc11142 0x196430c86170ca2) (w 0x6b458640db9086 0x1cc31988b2876f 0x26fc06d8bf71142 0x338206dc8430ca2))) (q (q (w 0x7fc35540c5818a 0xb7c67441ff89b6 0x1396033898485bf 0x139e41c8015104d) (w 0x1b72156c4d70559 0x18dc47845098b1a 0x147c22788c68a3f 0x148e41c865d0b12)) (q (w 0x23f229ac46312ad 0xf6468345379636 0x152406a81ff0d56 0x2d7c38d81de81ab) (w 0x2c0c47e41ff835a 0x12f44e1887103fe 0x1e5c2868569009e 0x104c1de890d15b2)))) (q (q (q (w 0xb1c29181470822 0x35446b88b3089e 0x17341af87368823 0x270c47e8871035a) (w 0x13c31b88f11636 0x10244868ad90f2e 0x10442a28d07080e 0x22cc227865d118e)) (q (w 0x245429181471ac2 0x101e06a88d713ee 0x104620f8d050a3d 0x90c209c63b10ad) (w 0xe8c1d488170822 0x101e20382ad118e 0x3c427f8a9f0e21 0x23c46a181150c72))) (q (q (w 0x101c32e8b4d0722 0x101e4e188708723 0x341c2528413118d 0x144428784d709be) (w 0x3043f744118722 0x14e60368711169a 0xb1c0ff833f15b1 0x12429c80591166)) (q (w 0x148c0a381d1102e 0x137c68384a5097a 0xe44288850f09ae 0x19742a280d511ae) (w 0x186457a89c310e2 0x104432c863f11fa 0x454078871081ab 0x186457a80d51a86))))) (q (q (q (q (w 0x2a5a06ac4110cb2 0x135c26f8d07094a 0x7fe1c885110a1e 0x205c0ff824309fd) (w 0xf8436640d581aa 0x144408a874708a6 0x2d3420c80670a1e 0xa5420341ff93f6)) (q (w 0x1f6c0a3811501be 0x27dc48a890d01aa 0x148c4c989fb11fa 0x39c1aa88d6858f) (w 0xa5647e829501be 0x144423b83ef09ed 0xa5420343558a1e 0xb1c03080590e22))) (q (q (w 0x51c4fd8993121a 0x1f6c4fb89150a46 0x14d20a3c65d01aa 0x1f6c43886e105f6) (w 0x26f446b8ae71386 0x231c06a89f7122a 0x3560a388b3089e 0x51e212849b1939)) (q (w 0x6543de899703dd 0xa564c988b283df 0x354163c62d1221 0x20e42b182948723) (w 0x2c6c47843e1858e 0xa521f0c2c707c2 0xb1c1f088fd0aae 0x23c214ac90d1072)))) (q (q (q (w 0xa542ae85510a6e 0x147a14ac839058e 0xf8616388fd1636 0x382c08a86f30221) (w 0xb1c2c3865b0c2a 0xfbe06f851f0826 0x22cc1af892f1231 0xa541c888e507de)) (q (w 0xa5641c83e1035a 0xa5441c89311165 0xe44472846107c2 0xa5628f82c7169a) (w 0xc8c332821502c9 0x90c4e78c8f0ff2 0x1f6c48a830f14d2 0xa5425e84c7098a))) (q (q (w 0xe4447288170826 0x270c1634165858e 0x344a0b2c16510e2 0x328c0b242158b96) (w 0x333c6dd811682cb 0x231c0ea8165118e 0x12240bb429582ca 0x1cc41c484fb0672)) (q (w 0x5de329875d0e12 0x280c1f6860b1219 0x5de128816d02ee 0x38dc204808f013d) (w 0x24b447e408f8936 0x23c47284c702ee 0xce4538851d055e 0x31c12885e510e2)))))) (q (q (q (q (q (w 0x1b4583842701da 0x1fbc1418af50e22 0x110440b815112c6 0x44406f88390f72) (w 0x22cc23582950856 0x34fc1708add18fa 0x45c0248165118e 0x15843128af4811f)) (q (w 0x23c3ed87e7013f 0x4440b288c7022e 0x2a7c63e8710811f 0x2fdc48840c78eee) (w 0x59446380c7011e 0x3bc388408f852a 0x126c4b840c781f2 0x249c04740ed884a))) (q (q (w 0x31c3f388d712c6 0x44463e8117013e 0x31e5a2808f81a6 0x24420bbc0f90f49) (w 0x59446b80c7137a 0xe62063c08f118e 0xba4516429586ce 0x173c01180a4858f)) (q (w 0x6bc27f885510ae 0x8243338a3a8047 0x1a61d48068814b 0x22da0d7c3e511a1) (w 0x18ac46643898c5a 0x10741ed800a8723 0x144050809b0782 0x1fec121400b810a)))) (q (q (q (w 0x2841e08080810b 0xd1c11e80818d66 0x20204dca6305c2 0x2eb2040c1f904a2) (w 0xbcc55c88d9194e 0x1fec060856f0136 0x5b406988b70922 0x232c06780850f9e)) (q (w 0xe521a3c0cb0f5a 0x14041f6809d14e2 0x233c633876f0e62 0x264c4fd8d7711a6) (w 0x329c07b803b0086 0x27dc08a88a311b2 0x1f3c0b6834708da 0x1eb446580850922))) (q (q (w 0x1c9c06988b70196 0xbcc060856f019e 0x233c0c08684810b 0x24144698829074a) (w 0x914131825d0c7e 0xca432c88d910c6 0x26c04289f71386 0x33c06587fb05e6)) (q (w 0x1fec55780c10ade 0xc8c0d58326810b 0xd0c572825a8137 0xb9449c854b013b) (w 0x97c172809c8357 0xb943fd809d8652 0xe6631480c6868f 0xa9e14e8369054d))))) (q (q (q (q (w 0x2c541b684dd0bb1 0xefc1b68bf086d3 0x129c44285111002 0xf063fc802286db) (w 0x8a1f0ca630045 0x1ef40114347868e 0x101e172802287df 0x1c2439888eb00b5)) (q (w 0xada02dc6530eba 0x124446342b785ea 0x104e00a84988823 0x2eca093c4a1024d) (w 0x3e42ac441989d2 0x1cc31981648857 0x24e049873288a7 0x18e40118bf709a9))) (q (q (w 0x19742c088a70b1e 0x18e44764499915e 0x128624c8993169a 0x50c075c0eb079d) (w 0x31f43c0810889ab 0x230c4dc88ed0256 0x2a7c26a86330c62 0x2e6a26bc9930046)) (q (w 0x137632c82e5156a 0x243402c84d70229 0x264c250802309ba 0x135c08844ff8932) (w 0x2a7c27f83cf0182 0x128401184dd121a 0x12664e184991326 0x128649180c1079d)))) (q (q (q (w 0x135e46b8165118d 0x1a204ec2e50139 0x13144c5406989c6 0x5403988c289ff) (w 0x1264317890a8a3f 0x315c0bb83ce8a47 0x31f41e74177953e 0x147c314890c8a6b)) (q (w 0x147e24c890b11a6 0x26e229bccb11549 0x18b446145398c5a 0x14e4485453f8256) (w 0x147c186890b0a7e 0x22bc24c890b0a46 0x147e0358d8c861b 0x57a291c62f0045))) (q (q (w 0xa820b1c16307d2 0x18b4464428b8516 0x6660cc84c08543 0xfa624784970f55) (w 0x2721ccc3990045 0xc3401183990536 0x14fe00f83a68a73 0x23322a4c62f0a71)) (q (w 0xaf44ec44138826 0x59a15ec0ff075e 0x35447243af8086 0x35c541823a8a97) (w 0x157655089ba8aab 0x10fa163c309058d 0x31606680c5062e 0x52218bc6390045))))))))) (q (q (q (q (q (q (q (q (w 0x18c445d41318262 0x12d443c41498c66 0x3ac08844a38946 0x3a41b0844c81d7) (w 0x15de07c83ce896b 0x16262538c7f0a21 0x29fa2c6cc6f079d 0x14dc011458f8aee)) (q (w 0x163c0778a7e8a6f 0x167e07a8bd08b1f 0xb8c62b8b370a69 0x2eb229aca090196) (w 0x168626582fb02da 0xc5e063831711e1 0x46e55c811b155d 0x3aa140c2810045))) (q (q (w 0x22ea075cc651642 0x93a2d9c073003a 0x93e2058401194a 0x10822dac00919d9) (w 0xe4c1cb83bd00aa 0x4c00784288b73 0x16ee2e883f68853 0x16d22e7cc6b0f25)) (q (w 0x12344c545b5801e 0x12bc21444bf897e 0x102c21445d9893e 0x25cc31a80da8817) (w 0x1cc45145db81aa 0x176c1e289bd1142 0x329414a45db92e6 0x185c32d42958852)))) (q (q (q (w 0x17761a485870876 0x13e403986330a95 0x17961a58dc88bbf 0x8a2f5cdd30cf5) (w 0x84c29042e385c6 0x32142c086150406 0x26f441442039606 0x18c4682882c8be3)) (q (w 0xdf400e85f08bf3 0x17cc24c85151072 0x17fc4de810a8bff 0x374c04845ff9072) (w 0xd0c308860907ba 0x20b42c083d70b6e 0xdf43f088390bfe 0xf5e2fc85f30932))) (q (q (w 0x9cc11d806d1a85 0x143428781db0812 0x17e671b843684e7 0x12a413945ff83b6) (w 0x2d6c2ff880109be 0xab430b865d0b32 0x2c0c2ef88270cb2 0x17c41be83d7106a)) (q (w 0x18c45a6882c84e7 0x2ab426fc8390953 0x9cc4128c390a1a 0x136c08584de8bbf) (w 0x136e13988250bbe 0xab42efc6d91ae5 0x9cc4128c3909b6 0x144425384de84e7))))) (q (q (q (q (w 0xe8c44342ad8802 0x51c4168c450747 0xf5c15681db0bbe 0xd7c0738cb283b7) (w 0x17c417d8b03105e 0x207c13987c11076 0x27dc0ed88251386 0x20e4029810a83b7)) (q (w 0x12a4412410b83b6 0x1f044e1881f12b2 0x20ec0ed882704e6 0x26f4414810b13ee) (w 0x66c170827e8217 0x17a44de8a8683b7 0x20d4581882f07fe 0x20ec085882b07ae))) (q (q (w 0x226c0d8427393ee 0x26f44148a3518ca 0x20ac581882f02a2 0x209c1eb88350216) (w 0x1dec4fb883b0c66 0x17c20d8c48904e6 0x9ce4e1881f143e 0x1f0213fcbf70045)) (q (w 0x27dc41d82730362 0x12c41ce8c3a8363 0x27444148a35104a 0x20d4581882f0cda) (w 0x18cc062882684e7 0x15f462740c58362 0x319444d8111022e 0x5b40b887c10ef6)))) (q (q (q (w 0x20ac0d880c50f3e 0x31631988270216 0x132c51880f50f81 0x125c4bd84bd150e) (w 0x20bc2e6882b0f3e 0x9ca156c83b1606 0x31415681b1019a 0x18cc41389f71076)) (q (w 0xf5c41a810b1056 0x209c62d85dc818b 0x20a42338461104a 0x3bc2b086f68363) (w 0x334435811718fa 0x11dc0b442738846 0x268c1968beb0ee6 0x209c2118b030046))) (q (q (w 0x11b441382730c6a 0x19b40d885a9104a 0x30ec062810b1056 0x5a624f83a2818b) (w 0x20920d8c5cd088d 0xf5c41a8a35187e 0x2aac011810b1056 0x26f44148b03105e)) (q (w 0x31651480c51072 0x13a449483e31455 0x38dc241410b8c8e 0x220c21b814109c6) (w 0x374c2f589490156 0x20a432384230216 0x20dc3f0865f002a 0x20ec61e8273818a)))))) (q (q (q (q (q (w 0x3142156c0c5106e 0x31462c439d818a 0xab41ebc8270747 0xe8c31484e6855b) (w 0xf8e31684e68747 0x20a2241cb930045 0x8a40d944a98746 0x46e08d80228453)) (q (w 0xdf40628549106d 0x13844fc44b18be6 0xe0c07c86f689b7 0x3514191438397ca) (w 0x254401144df864e 0x139c26d882889d3 0x31441b842d073a 0x297c2cb8c1889b7))) (q (q (w 0x12c41b2838300b2 0x20dc1ce84e71052 0x27e21c1c42d018a 0x139c414889b0256) (w 0xe7421680c5106e 0x7061b281c08257 0x4ac00183830692 0x20a441c84db1ba6)) (q (w 0x31441b839d09ce 0x2f34417412b885a 0x116422b864b06b6 0x12f426587c101ea) (w 0x11cc329875713e2 0x5142f98507104a 0xe0e0628837055a 0x13ec244832d0a45)))) (q (q (q (w 0x1d7439883f90706 0x141c41284730ca6 0x20dc0a285f30256 0x1faa1c1c423018a) (w 0x622025cb430096 0x31441b41898692 0x32e0658022818b 0x390a135c26b0045)) (q (w 0xabc430439d8552 0x275c15c802d07c6 0x18b423586530112 0xc7a016c0150cda) (w 0xa341798115175e 0x1314717868701be 0xb9415787f7073a 0x332c3e686810112))) (q (q (w 0x1b4c235862d002a 0x1d5c4a7892b0ebe 0xcd461a402d805a 0x37e45ce85c10946) (w 0x37d44bb89910c8a 0x275c172802d1192 0x18b400a87f70112 0x148c15c89d6805b)) (q (w 0x54336802d07c6 0x1fdc04e8522805b 0x227c4eb408980e6 0x147c4eb42e58046) (w 0x5429180730fee 0x6360c68022873b 0x8a1f1c9270045 0xb5c01142838506))))) (q (q (q (q (w 0xb86170802285af 0x8a069c0d30045 0x9d406e4287850e 0x306060802281bb) (w 0x8a067c0cf0045 0x99c01141938326 0x9e613c802284cf 0x8a134c2690045)) (q (w 0x66c0114195832a 0x6760ce80228337 0x6920d1c2750345 0xbbc01141a584ea) (w 0x128e4b8802285df 0x8a258c9ff0045 0x2adc01144db948a 0x13ee59b802289cf))) (q (q (w 0x8a291cb5d0045 0x2aec011454996d6 0x15f657580228ac3 0x8a2cbcaf50045) (w 0x2d9401145a9955e 0x17a65cd80228bbf 0x8a2f5c9630045 0x2f9c01145f18fde)) (q (w 0x182e4f080228bff 0x8a313c7770045 0x25740114105820a 0x198e4bb80228c7f) (w 0x8a333cc0f0045 0x90c01146018c02 0x19a65f080228487 0x8a335ca9f0045)))) (q (q (q (w 0x32c4011466d99a2 0x2e605c80228ce7 0x8a1b7c36f0045 0x2504011467b9a2e) (w 0x1a1644880228cff 0x8a303c2750c0d 0x14f4011432d865a 0x2a605480228a7b)) (q (w 0x8a345cb210045 0x754011468d999e 0x1a4e482802283ab 0x8a14ec29d0045) (w 0x242401146999272 0x1a9648380228d43 0x8a353cc270045 0x359401146ab9b1a))) (q (q (w 0x1b1638b80228d6f 0x8a03dc07b0045 0xbb401146cd94da 0x1b6658f802285db) (w 0x8a36eca990045 0xddc01140d981b2 0xae615c802286ef 0x8a370cd9f0045)) (q (w 0x1a3c01146e5980a 0x1bce6dc80228d1f 0x9f237ac9210045 0x7c4011427d84ea) (w 0x16762ce802283e3 0xb1219fc33f0045 0x1a5c01142c584ea 0x17b62f680228d2f))))))) (q (q (q (q (q (q (w 0x8a37bc2751c01 0x10401146f9938a 0x88e11180228083 0x872154c2a90045) (w 0xb74011421d84ea 0x3b6076802285bb 0x8a272c4e50045 0x7bc01146fd9b7e)) (q (w 0x31e063802283df 0x8a047c08f0045 0x130401147119816 0x27e04f80228983) (w 0x8a153c2a70045 0x274011417782ee 0x6ae0d58022813b 0x8a04dc09b0045))) (q (q (w 0x21401143a18742 0x14be2978022810b 0x8a0ccc1990045 0x147c01144a18942) (w 0x137626e80228a3f 0x8a29ac5350045 0x9d410140eb81d6 0x8e0ed80228407)) (q (w 0x22f20c4c2750311 0x26620edc8c51606 0x9d645b87cd143e 0x2354489827b1161) (w 0x1c5631d88b684f7 0x2aa2195c32b19a9 0xbd4361471785fa 0xfb44d38c668d87)))) (q (q (q (w 0x17342868511097a 0x14ac38b88ca8a1b 0x1f3403987ce8e2f 0x102e200840a8e37) (w 0xa4a096c47b0259 0x13146f9447b952a 0x11dc1de880a8e6f 0x34437b85248e73)) (q (w 0x10fe21b843f0c42 0x10a239dc0d11509 0x110a1d8c3b10be6 0x201c02288fb09c2) (w 0x142c1d88ad709a6 0x263a022c423131e 0x1d9c00743b18846 0xcc407c836b08ba))) (q (q (w 0x2ca406181d3086e 0x10e41d880450846 0x3bc22e40458846 0x114252849b0026) (w 0xe54639853e8763 0xd2c2bb4435886a 0x117426c84350876 0x2b4214840b0eea)) (q (w 0x114252849b0846 0x3e43aa44438762 0x201c21a843b0696 0x110c20b83b1008a) (w 0xd9426c874108ba 0x256c1d3434b8846 0x74c1b28423086a 0x11426c834b14be))))) (q (q (q (q (w 0xd2e22184170762 0xd2c18a86291a0d 0x126c25284430a12 0x16ca022c045094e) (w 0x1c2c4c98d050c72 0x14c45b4315918a 0x6ae3fb81ab062a 0x37218ac08903b5)) (q (w 0x1ac54d81871a86 0x159c4138d390572 0x1fdc18a88c316f6 0x209a06ec8bd03b6) (w 0x15942b588c3057a 0x1fdc06e88a116f2 0x9206ec8bd03b6 0xa540ec850f02b6))) (q (q (w 0x8c46528059022a 0xc8c2b0867f093a 0x101c34c84e91bde 0xc543178b150fee) (w 0x22dc06e802d1142 0x14c012c1db117a 0x56e50f886081bb 0x164c32b86f30bd1)) (q (w 0xe744624187880e 0x1fdc04e88b7030e 0x7663fb809c830f 0x2b0414ac62903b5) (w 0x135433f8110857b 0xc563e6866b0286 0x2c2a1a5c4dd1189 0x287c48d80dd035a)))) (q (q (q (w 0x159c22082fb09a2 0x11040c38827062a 0x22da06ec34b1186 0x231206ec0dd02ee) (w 0x1cc0b243158c52 0xa0e30c828282cb 0x35021a5c4631159 0x35f42984365835a)) (q (w 0x1d5c1b289f105e6 0x204c11182a686cb 0x21bc22988d50c9e 0x27042be859c854f) (w 0x193c40986a704ce 0xe9e0b68cc6873b 0x2002153c2a71b65 0xec61cf83a90976))) (q (q (w 0x45a20bc0d911ad 0x10d6069853d0baa 0x232a128c251063d 0x235c67885331806) (w 0x78434e86290eb6 0x228c02782af0ace 0x23542f6865a83c3 0x782221c0d30d9a)) (q (w 0xd1c55441e18492 0xa1c0c081e111a6 0x18a420b41e181a6 0x15bc04382510102) (w 0x339422181e10f12 0x9a439388630412 0x182c0ce819b0c4a 0x1fec14382810df2)))))) (q (q (q (q (q (w 0x78621a882901a6 0x10d4314827f11a9 0x31f220bc40711ae 0x105c0f0443581a6) (w 0x105e32c88d483c3 0x79626f81e515f5 0x11ea221c2830cb1 0x37c0d688d30492)) (q (w 0x1c5c08888631a0a 0xe9445187890aae 0x17c030856f1052 0x233c4658049003e) (w 0xe82002c0051606 0xc08b80d10e2a 0x7c31c844280c3 0x18400288cd0042))) (q (q (w 0xddc58e400589f2 0x23544668639119a 0x17ec1f6850e803f 0x1b4c6f98753097a) (w 0x45402481df0d92 0xbec1938a0b048a 0xe94002852d05e6 0x218c0d6865d0a8a)) (q (w 0x173441484f90e2e 0x23644698b03119e 0x235400f89f71a0a 0x1646a801f1b82) (w 0x16b40b68b910ced 0x1cc450a85f50f5a 0x1db43b782450e9a 0x17341fc8c671586)))) (q (q (q (w 0x184c58188cf0a9e 0x18f465389731146 0x1f3c17d80051196 0x190c43187fb1b26) (w 0x7e46a84170d7a 0x235400f870b11a5 0x18c46e088cc803f 0x7e46a801f11ae)) (q (w 0x18e446685b70405 0x18646a801f068e 0x17341ff82491585 0x32c14042038aa2) (w 0xbfc10442ef85de 0x21419485610462 0xdbc2978347080e 0x21646a801f0ff6))) (q (q (w 0x17c4010858700d9 0x197408b8c7d0886 0x2332118c6590c32 0x18cc31888b703c2) (w 0x18d4042c08511ae 0x235c4fb806085ff 0x14b2030c8d505fe 0xc140974347835a)) (q (w 0x8cc0618d0902be 0x2cfc16d81110d96 0x1f3c50582450592 0xbcc17d83270646) (w 0x18446985cd068e 0x2d6c43185451b0a 0x235c32c89c30cba 0x22dc4fb88d905fe))))) (q (q (q (q (w 0x20a458188cf0ff6 0x21409988d5003e 0xca2030c0850c76 0xf8c171826904b6) (w 0x1b2449982068467 0x13c19181df05e6 0x98c12d878905b2 0x6b42ab87fb048a)) (q (w 0x359c52388d883bf 0x6b41198d8503be 0x292404988630f9e 0x233c3fd88d30932) (w 0x20a400288cb1606 0x1843d688d5003e 0x1ccc53a88d88127 0x1446587fb1ace))) (q (q (w 0x20a40d680610f5a 0x361446a8b03119e 0x13c52a41df803e 0x2cac68a87890ea6) (w 0xbec5a687cf1146 0x173431c8347119a 0x1eb400288cb0ff6 0x6b4049855100c2)) (q (w 0x235458188cf1052 0x77c122801f1b0a 0x2364446817c803f 0x1843d687fb003e) (w 0x7e2958863010a 0x18638882830b55 0x21600f81e10711 0x3392049c9cb0515)))) (q (q (q (w 0x75c08b417d819a 0x1e0423c839506ce 0x44a0efc3250692 0x77c1bd804301a6) (w 0xe541cd85710846 0x1e0419284790692 0x10c2188112840f 0xe6c2b8842306f6)) (q (w 0xc9423c8349072a 0x2d3a089c78103be 0x44c10e85c10c5e 0x161c0ef85b5040e) (w 0x18841a482570736 0x1e041928479084a 0x77e1de84b88227 0x77c0c48587169d))) (q (q (w 0x1e042128113049e 0xefc2e34189864a 0x27244c3819117f6 0x188430b8349081e) (w 0x45a103c113084a 0xc9423c8189019a 0x220c4c2070f02 0x91c6c5420787b2)) (q (w 0x6263178188843b 0xe5c1df83d90b69 0x18841a4858b130e 0x1e041928479084a) (w 0xd1410342338226 0x81e31083970c0e 0x17641df843f0409 0x816212861d0b6a)))))))) (q (q (q (q (q (q (q (w 0x17ea145c43f0cf9 0x9242e684c51826 0x23ec3ca87b702e2 0x7c41b88e31216) (w 0x28ac017862f05b3 0x149414584890966 0x188430e8617085a 0x28ac489428b8846)) (q (w 0x17f43a4873705ff 0x242c47d87950492 0x18bc00f883711c6 0x10141ed828b0b5a) (w 0x160c2b8820507ba 0x62410385450b0e 0x11e421186170692 0xc94089824f07da))) (q (q (w 0x6261198781084a 0x122425982d905fd 0x81e1f181de840b 0x81a102c3ed040a) (w 0x15c410281e1002a 0xf641ed83970a8a 0x16d420183dd080a 0x19b406983bd0bba)) (q (w 0x44c12782330312 0x1894212842308f2 0x1e041a483250c2e 0x32945df84288227) (w 0x32741a48147094a 0x130c3c083cf00b2 0x10145df41478226 0x7862b88c1a8313)))) (q (q (q (w 0xe542ec847703bd 0x3e41b581c108ae 0x285c21041c180b2 0x1dcc1de80438086) (w 0x162c0808257072e 0x44c31785228203 0x16408041df8692 0x1e041e781470382)) (q (w 0x44c0be8c9d0986 0xf6402141018692 0x130c3c083cf028e 0x10e0898c9d077a) (w 0x72a102c5d9169d 0x26420e5c7ed0632 0x1d3410e80710592 0x1cd439785ad0d7e))) (q (q (w 0x240c2638501182a 0x11a038c1710492 0x1c43ec8da70396 0x1e5416c89130cbe) (w 0xf6c3b983dd07be 0x20dc10283d1080a 0x238c48588fb0f6e 0x10c1cb85450b0e)) (q (w 0x2ec291865507da 0x1640f0848919ca 0x51c0e081df003e 0x32742618781079e) (w 0x4041a4811302fa 0x161c1b382048087 0x77c021839b072a 0x148c3c083cf00b2))))) (q (q (q (q (w 0x44c64e84c30692 0xe4c02c83328087 0x1ac16240478736 0xccc4f38337072e) (w 0xd242918781064a 0x10c2c181130986 0x2d3c4c9804280e3 0x148c038800f093e)) (q (w 0x11c2018c9d077a 0x1e0408984c30b06 0x18bc02183250692 0x10e1a481130a46) (w 0x11e21384250b69 0xa7a02ac0550311 0x2c46b940718446 0x12e5a187eb0096))) (q (q (w 0x18bc314867b011d 0x12c283408f8952 0x35a025c3a31052 0x20e2058c4b305d6) (w 0x12a06bc6290bee 0x18a441c85070ef2 0xfc4b5815e8097 0x2d422d8cef09ea)) (q (w 0x2764611403f81f2 0x4bc01f861312ce 0x32bc100889b0186 0x13bc6948439086e) (w 0x9cc06b84230fc2 0x20ac1c188350ef2 0x20e41d18829011e 0x13ac1bf403f8c52)))) (q (q (q (w 0xd6c1c24101897a 0x1f0407a859f021e 0x75c5528339074e 0x12246e9810114be) (w 0x1c2439882ad007e 0x1e7c02586530eba 0x1f84412847301ae 0x20a4047882b028a)) (q (w 0x4ac31488390746 0x31da01fc3d7018a 0x674260404b80a2 0x10b40398388811f) (w 0xda400a836c818b 0x35c4fb882281af 0x35e1be84f900a6 0x200468881691795))) (q (q (w 0x1cc46484a70086 0x35c02988d9162a 0x34440b4842881af 0x2c5425380431002) (w 0x153432e88c48203 0x43e012850d0a8a 0x44e03980c50009 0x1c6c2d682fb021d)) (q (w 0x102c3308a4d0cee 0xdf44d08511061a 0x43e080811301ae 0x1bbc2ed8291038d) (w 0x319c3748771007e 0x22604481aa8257 0x224186812b01b9 0x1c6c25e82fb01ce)))))) (q (q (q (q (q (w 0xcd42008c390a1e 0x40445b8025021e 0x14c08980d706fa 0x35e6bb83208113) (w 0x4064588c8b11a9 0xbec377832b0f99 0x14c41a3873f05e6 0x370401f83a5035a)) (q (w 0x23242e686391176 0x6ac4fb85451186 0x2284012865d06be 0x14c089801f038e) (w 0x43e72f80890c5e 0x32845ba842f0b79 0x228c21184f106e2 0x22c2095c545002a))) (q (q (w 0x228a095c12b078a 0x4ac450807300a6 0x92095c10f0112 0x4ac2a98053018a) (w 0x104c23488d2818b 0xfc0628053002a 0x4ac2b5855f0aca 0x202c5818d62802b)) (q (w 0x151432e855a818b 0xc2a0a2c0150256 0x5fc2a788fb01fe 0x5640e38ddb1216) (w 0x43c04480ad028a 0x54029812b0a8a 0x376c66f885a81ff 0x12740624145838e)))) (q (q (q (w 0xfc42d85570956 0x11a404840c58a8a 0x3162a28145018a 0x5640e387791015) (w 0x3fc2a2825f0b7a 0x224087801500a6 0x158c2d988cc828b 0x3fc0628145007e)) (q (w 0x224095801500a6 0x1cc0d54015821e 0x198471b827c818b 0x26c44ec861b0c3a) (w 0xcd4062801d0b6e 0x43c044800500e6 0x1c2c68881c6800b 0x163178053000a))) (q (q (w 0xcd400280ad1bdd 0x1ce08780530226 0x107c2868ba119ed 0x27dc1ac88c90b82) (w 0x144430988c3015a 0xcd432c89670b5a 0x18bc0e380530226 0x540878089004a)) (q (w 0xb6c0298113000a 0x30c6da401580e6 0x10a40238ba10d9e 0x1cec52e841f0442) (w 0x2cfc00a85890a22 0xcd403982db05d6 0x1405680530226 0x9d2002c089021e))))) (q (q (q (q (w 0x15844d780d308e2 0x1a6415484e90646 0x14c089829b06ee 0x1600284070112) (w 0xfc2a286e116f1 0xa1a00ac8a10ad6 0x170421440258326 0x165c5068110808f)) (q (w 0x22617e886e80e7 0x31603280670039 0x15cc1f78a5b03dd 0x1ee207fc5730962) (w 0x12da087c3e90822 0xc9a089c39f0752 0x2141c8412b9742 0xdac6444085803e))) (q (q (w 0x18fc0228331095a 0x75402186f50c4e 0x11621185490d2e 0x108c0698b5917f9) (w 0x2e2022c085008a 0xcc417182d7025a 0x152419686970ce6 0x11205cc0d302c2)) (q (w 0x152421a80b906a6 0x7d401f4045810a 0x101c31980c6825b 0x51e31688e2828b) (w 0x56606386330629 0xa020bec2e3050d 0xf244c84189880e 0x51a0c9c4070cc6)))) (q (q (q (w 0x11445c8085137a 0x6ae3888690828f 0x29e20e0c4070731 0x18a402980c7137a) (w 0x1140a38053018e 0x32c0be4045810a 0x5f61708198828f 0xb720ccca6f0b9d)) (q (w 0x9ac0c441cb8096 0x23c2c641898182 0xa6c04e8189080e 0x77e11185fe83ab) (w 0x120c4bf8af70941 0x2020f0c26709b6 0x144005831b010e 0x230409840518006))) (q (q (w 0xb7427d80270d4a 0x2eda043c0cb0e1a 0x3e4025810d15c6 0xe2c3af86d3010e) (w 0x21841348181055e 0x1b6448b88a11186 0x36435080cb05de 0x12e0c48407007e)) (q (w 0x1b4c384875117b9 0x1d7c3ae86d50992 0xabc1c5805b1406 0x132c101405b87f2) (w 0x29c3e682f3117a 0x218413381050bfe 0x2b8c0b8804f00b6 0x230c45f80310f0e))))))) (q (w 0x14411181e080b7 0x1a3a028cba1063e 0x1eac02d805103aa 0x10d448b88a11192) (w 0xfc27c865501f2 0x18b4025829b080e 0x2140228629018e 0x97)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1823994134176776196),(2,16980385847),(4,119860593524869),(5,594278926082371301625245606023),(7,119860593524871),(9,119860593524883),(10,64080447983948087526326324),(13,126034243265919892595023877),(14,9335079439123485098071),(15,14362280022),(17,125906028175412),(18,846769648611401780),(22,76473081031380084468555831),(23,139649050722388),(31,1376296),(32,140200014569524),(33,15369674953),(34,6443155508),(35,9335133495515099644110),(37,5152326310998870965007255679451188),(41,16980386007),(42,932355636938809479),(48,631421962595240260865950351412),(49,69823915677937124003561619),(52,9408947495057036632279),(55,2150098843603716459575852614696964),(56,8449433035761121411124),(57,7822221209356019859486),(58,14647106643980540108804),(61,76473413518665513176301620),(64,57732664949665607428669572),(65,15089787958356128948230),(66,14362001460),(68,1139547060267057206),(69,119998505593085112246067204),(71,125906698936372),(72,9335174030110769184968),(73,74357830272875602766127266),(77,132503903158324),(78,139104395477044),(79,117107183362100),(82,631419243840500862888850063522),(84,123159597883444),(85,9408979023552426246306),(86,1966243),(88,1139527814250373253),(90,1108007568553951367),(91,1114135),(92,968391026866683956),(94,106390158108042179712901137),(96,10000425012),(98,9335079439119793856599),(99,16912449588),(100,990895282651799685),(101,10537312308),(103,10000310324),(105,14295408692),(106,138555177050236),(107,9371792766241768579230),(109,136902620020788),(110,626470203249904077452016541748),(117,1080951331676626996),(118,123709756710964),(126,74961333834901890245099640),(127,8523427179288085987380),(128,6937198167393267421107041015103510),(129,999917328669073543),(131,71335072983978957723697293),(133,1148557007630516431),(135,1135023664799686749),(137,1008927826794635420),(141,140198605365300),(143,2150128559605231334346751075393563),(146,1044961022799651021),(147,8080633274370178130068),(148,1139513522008613011),(149,104466088214673),(150,1044931881580167208),(157,1967621539120760195798232924848140),(158,127558852305022),(160,9408979023553701060770),(161,13490184327),(162,12684271668),(163,11007139892),(164,15302557821),(171,66497967581804913314947220),(172,138555109834804),(173,64079783626423713563050015),(176,14429708436),(177,932349587141902486),(178,8322211925),(180,1139542662422683861),(185,421967749017621098016838501415330152333316),(186,100616186863761),(187,131955825385524),(189,16979984551),(190,11610923060),(191,1117024662406365289),(195,76472454251962476251480116),(196,16979746868),(197,8265145769249180598430),(198,95119098552372),(201,140204712763444),(202,125905424130100),(204,1080973871396167761),(205,125905692565556),(206,125905155432500),(207,69219231389185426411004063),(208,1026915284316102788),(209,1026913085091250229),(210,1026915284114505781),(212,111225344864155832655675433),(213,77078097870478050912796724),(215,126457260597391),(216,2576145825246059559571180382060575),(217,262474118076930293647676858374),(219,6862977018274482765959),(224,12684566580),(227,1139547059529613432),(228,1148522920622260386),(229,69218936119647318896943156),(230,1035923583082487942),(231,92914571714612),(233,1335399),(235,959380530956247174),(236,1139543211103649844),(237,116556286443604),(238,520000640667161553663090387956015116247048),(239,8449577160295046103092),(242,139104395477151),(244,128104447385748),(248,5030607094576212267981453449560116),(251,1806001728584532012),(253,314470925933343350887830331423),(255,136904298799249),(260,102266259734690),(263,37480611392548597034950684),(264,111225344837124888237309997),(265,9372031484513433788581),(266,4847810366198719481694669007994928),(267,347128062080528114399027715335780220403870),(269,1108005919286091926),(274,1067474069576982676),(276,500914421603254820500600752907684732526598),(278,487305287043602413890328299680920874065986),(279,812122821652292774044606210053),(280,1121488676125278260),(283,1433767),(285,80273342496881),(287,127005875388551),(288,1080981019228774512),(289,89071113347124),(294,15237474527328661594185),(296,104466222538897),(301,132503634845858),(307,12282388532),(308,12550823988),(316,103915862663220),(317,628948501253896570196911390805),(319,136903493222452),(320,103366039601204),(321,135800693096500),(322,1117009815576559736),(323,103365100077108),(324,6288178403025688196366362231627807),(327,1117015866312695895),(330,116556621987924),(332,125908511531141),(333,16979877940),(334,125906363392052),(335,104465886920854),(336,139652204839033),(339,1116958683990245428),(344,4868332968210068866360782064042120),(347,15385156547615750807578),(348,1139537714687057972),(349,123709756727509),(350,115460237764710218771185748),(352,87421107708039),(353,139102516822173),(355,140204712583341),(362,37480611392548597035008028),(363,12685107252),(367,76473782525628771802038429),(368,12684992564),(369,12684861492),(370,9335137985366804340788),(374,1148557009375010868),(375,139100167577652),(376,38386973864503723826855968),(379,1720444882952609823),(382,16980385975),(384,11437553313092724973609),(385,140200551743650),(386,1139538814199095509),(392,140200551743609),(393,16643711061),(394,136353669947476),(395,16913301628),(398,12617996333166656675859),(407,33618195383758859511485751713352106152208703496209),(415,132502024085556),(416,11953940570859454898180),(417,1139543212245262498),(419,38387453524891682654838825),(421,38387564200847579160420425),(422,125359358738485),(424,15570641059),(426,628949710585607621338509590684),(427,1026932878649892996),(433,12027736550504854511622),(434,7647099837095935669056811355791401),(441,38386973855489925824380959),(442,95117487751301),(443,139104932864052),(444,1035941177416278150),(448,139102651064477),(454,10939736116),(460,16912425012),(462,9150553435096478580788),(469,631424986976031819071848169606),(470,37480722248663321169739820),(471,8191250689517163757703),(472,1135030815384264860),(473,9408920463559774953622),(474,106389641527148872808505361),(475,314470925970277389024216031263),(477,1139528367697477686),(480,140203907104820),(481,29319698144468333557448726),(483,279805581965369832954277314568),(485,132506252435657),(486,626473226597592426628607352980),(487,131951194325124),(489,846773498512949407),(490,124826276857160326758129737),(496,103915527094324),(500,954848891298914397),(501,9408979014206107541666),(503,125906632122420),(504,314470925970209835031416348680),(505,1139540462862303411),(507,314470019017617729175188652064),(510,7464481374806913532116191987441712),(515,16980090932),(518,77078356178959722744570018),(522,8892253978219175354504),(524,9408956492909435781240),(525,132506252460177),(532,131956026753228),(533,127008023134343),(537,136903627710633),(538,14295294004),(545,136900204724276),(546,136905708413097),(547,314470019017590703177699950623),(549,1148557008704086178),(551,136904298897532),(553,712789),(554,1148557009375387855),(555,122060220711062),(562,120960574963869),(567,106389641527148872540069905),(575,1144037465621373086),(576,1004404982089474194),(578,1148550411030347951),(579,9408924972659309617328),(588,16711024712),(593,120960574963764),(600,1044930232648269876),(602,103366625961301252696891399),(607,29319808829440770737152022),(608,103365099954228),(609,117112082866309),(614,118211795378312),(615,1071984270166769830),(619,138552828133500),(622,139104932986932),(623,139104395706530),(626,117111478427700),(627,1148557008569647156),(628,139099093762100),(630,140204712845471),(631,139104395952301),(637,103363288014900),(638,16118796223202415022582265907779985425),(639,38386973855494326018375702),(651,1884323),(653,255042247670882120859340054550),(655,1031434826929160244),(659,125358553333813),(664,108202919607636518030991401),(666,131955825025076),(667,7933059321779763331124),(668,66527970263092),(670,125905423982644),(672,711654512695975969),(676,118211795779636),(677,138555176222816),(682,544757999522153730336105742449),(684,1040449725516660871),(685,9150666049822886010953),(686,11601929385437355783842170190130058251726380957737),(698,1085497268139319472),(701,1130507972356915350),(711,8855477608954727776388),(717,1724970473886646375),(718,7932924203346521407540),(719,118211393142943),(720,38386973855494323870883869),(722,106390158035981836896362576),(723,103365435736223),(724,104464477462580),(725,77078245480486927143862416),(732,4868352776762629605346744353718407),(733,2576145823432560149684795973550112),(735,8892393607403165769904),(738,1080994217999302828),(740,1135037413527748780),(747,311994441502579288907440308268),(748,1139542661952872654),(751,124807187562548),(754,574473699359210129509103747205),(757,7896012694752540540980),(759,1400689310684733534),(764,8449599697538059485390),(768,9408979023553700839476),(769,77078245480486929828659406),(770,932341889620869256),(775,279805582297442755326731616278),(787,959377232824000564),(810,67),(817,140204712886324),(819,954809303980818448),(820,9335165015761937039412),(821,13489971252),(825,887312490618208308),(831,81922609545268),(834,117109935079476),(837,9731874868),(838,959376683135295540),(839,1139536062601035828),(841,135802303840308),(842,140203706269886),(843,14295523380),(845,1751936540138848260),(846,3481897),(847,8486470664937690030214),(849,1878015339741216787),(852,188574767759422),(853,8449514102203681407028),(854,188574767890526),(855,3547445),(856,1860017436120891414),(857,860283745827127432),(858,3547409),(859,140199075266612),(860,14942340130748496445506),(863,3547421),(864,3547423),(865,421971238626495625348940635779010127872006),(866,132503433396276),(867,153824911779821020458324547491185597644808),(872,255042247670882124157874937878),(873,3547433),(875,1783483730447679532),(877,1819512527466643500),(878,9187509989583680249908),(882,139104798089268),(883,8855256897381701705751),(885,3023159),(887,3547447),(888,106390158108042179981795401),(891,851272699623800885),(894,11342487604),(898,963870386419851397),(899,3481929),(901,16712081577),(902,954843394345042004),(903,14610298737421724516418),(904,137999716352052),(905,279805582297411222430007156758),(908,1116972980930379861),(911,3449175),(913,26599578080273431238328342),(920,3514721),(923,15237582624166085664855),(924,9150589484786903531640),(925,125908847075461),(926,131406069620886),(930,132506252386509),(933,34156139297190099395354641),(934,3481969),(940,1130533264211607716),(945,3416445),(948,136903425769556),(956,1139543211574468808),(966,8855464055267173736489),(995,13490380935),(1007,89465565527763905669283876),(1018,69519064370981703439278135),(1022,1130524467044843668),(1028,140204713033911),(1029,1117012568181407864),(1036,9335178533160573567164),(1056,1116993323036344440),(1085,136905774383158),(1086,140200014823574),(1094,140204712411293),(1097,9408663734191759048854),(1100,963878634367729797),(1102,118209782030471),(1120,118208171507848),(1147,119688342123810798424244268),(1152,117108055801989),(1163,954873080286290009),(1165,1008923978503233625),(1170,108313439240333),(1173,3383639),(1176,255044061096568090691153240086),(1186,1139540462862508180),(1188,140204713017564),(1191,3383679),(1193,122060220833975),(1196,4685864854623950921759),(1199,981885336094474395),(1203,139104798736604),(1205,105014904504479),(1207,140204712886460),(1209,16711753897),(1210,11437373169657520136199),(1212,240188780625143531241661005846),(1215,125355601207437),(1221,29319919527920164950769686),(1224,140204713017532),(1225,16712081609),(1226,81919253839900),(1227,102266461036706),(1228,954868135906754644),(1234,900801844728102964),(1237,819737051435286580),(1239,1116974629257904180),(1240,1139543212245614780),(1241,57730893796494112394510368),(1244,1080945831702069300),(1246,2040023),(1249,2039991),(1251,62871669742819887648219278),(1255,17114202271),(1257,125359158239381),(1259,15302557817),(1260,1139548160853319900),(1263,92918800089223),(1266,105015844151461),(1267,1116972980930379896),(1272,3383655),(1275,2089209),(1278,9408956492908697215096),(1280,1860038329056813078),(1282,29319919509905216215711766),(1286,954846142989500446),(1287,132506252402895),(1290,16979984541),(1292,1080995317645164711),(1293,628941247698974383220349649038),(1295,572005537026596895),(1296,1724930340235698246),(1297,3449161),(1298,2109610787560546446077945300156424),(1299,2109610786955935926285395525107720),(1306,4685981958111478079561),(1308,594280740356571443108013219894),(1310,14094442976435948740702),(1311,3514711),(1326,139102516814029),(1327,122060220784775),(1330,2292184664666116030829683314130976),(1331,2292179711696774792755625400336416),(1333,314470926191642821510035800095),(1337,9335097462319832473764),(1340,136353669947512),(1341,8560320698775009263749),(1345,8117526762517597233299),(1352,594278926303840326245927731336),(1357,13490266260),(1362,118211795779732),(1363,9335178527112722612397),(1374,520008286142058536432497507153451594473534),(1376,1720444884228038750),(1378,38387564232378274579873840),(1382,8117414164280441471121),(1383,631419243840446821342454792354),(1392,118210252169382),(1408,100617126428829),(1409,2040039),(1410,96768567296159),(1415,68010305438936717872816274),(1416,116558836768798),(1420,3481959),(1431,139104395649186),(1432,1116985626119446648),(1434,140200014921894),(1438,1135043455539413044),(1439,139100905914530),(1440,7305658338148367868039),(1443,136353669906485),(1446,16711983305),(1447,138555109081141),(1448,15237474528978331689033),(1449,8855473099851636269140),(1450,8855401035659521876039),(1453,16577634437),(1456,136354743689336),(1462,1116992766971650089),(1472,127555094257828),(1474,626473226597632967273738838226),(1483,12617965727),(1484,812122821762973238486863740936),(1486,1148557009710989502),(1488,102266460979345),(1489,7822131125818600448055),(1491,11437445227251558064150),(1492,1116994974048518160),(1494,38386973864503724363726880),(1496,1148557008100319422),(1498,77078356169944824760729720),(1502,14093884489946423025695),(1504,1148557009979285692),(1505,77078356169943726322843768),(1506,1139527817807634633),(1509,1144034165945630846),(1530,2109610787560398836092709978243080),(1536,1080994217999302846),(1539,2109610787560398804564761391538184),(1550,9408965512754818957487),(1551,1148557009375371469),(1557,981886983952621719),(1558,106389641527148872808988745),(1562,8265145769249046364316),(1569,1720444882952609847),(1571,9335178522162772713645),(1572,11437373169657520111635),(1573,1720444882952626235),(1584,11342700679),(1588,2292184663456931934276724996833312),(1590,14429520007),(1592,136349106544656),(1596,29319845722928919699775517),(1598,1212551),(1602,136905708413157),(1603,86321730297989),(1608,140204712829085),(1612,135803981824147),(1613,76473007717346079250292900),(1619,1144031963700273247),(1620,132506252460233),(1623,120960574963845),(1634,106389051217824415410806801),(1637,12618144951954359902239),(1644,136354475253856),(1651,140203907473567),(1652,9335178530960543547549),(1653,140204712960173),(1655,1108003719927685270),(1660,117112082899092),(1663,262463237744553761983627837444),(1665,127005875388591),(1666,16712081637),(1670,140201759989950),(1679,1148557009375518882),(1684,1139543211641258146),(1688,505136361888344150899965427844),(1689,140204712902839),(1690,1212439),(1711,77078245453459833969107103),(1716,140204712468642),(1725,17114833079),(1728,626464157218677831915835392145),(1730,92362802389045),(1732,105015642783906),(1736,837764100033626271),(1737,139099563638943),(1738,9372067513853228646472),(1741,2292184663456931943283924251574304),(1742,9150296695278269636637),(1745,136905708314793),(1747,1116980128896811128),(1750,1148557008704356559),(1752,1116972980930379829),(1753,136354743648341),(1760,16711983273),(1762,9335178527110574915743),(1767,11812593807),(1774,9150661540731674001528),(1775,140204712779959),(1776,1148557008704340130),(1779,9335169516062693638264),(1782,103365637062815),(1784,963883583378350223),(1785,1860056472676524126),(1786,1148557008569884834),(1788,1148557009710866622),(1794,21103786620225480697445307646606786604),(1795,9150296695277598728215),(1804,9335083949870810767524),(1805,9335169515514951745656),(1811,38386973837479377283317782),(1814,14905446626656480772125),(1815,12618144956902229598230),(1816,15237582615368985927702),(1819,1031444175731146949),(1820,1040432130780577942),(1821,1008928926440464542),(1829,631425893744251072978300952696),(1832,8892402629996657107120),(1836,136354743648309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c0ce854913ad 0x12c33f83cf0ce6 0x31c0c48407010a 0x14da025c62d0c52) (w 0x12a028c0d3086a 0x14414d8015013a 0x21431480c7080e 0xa6c04e8176802b)) (q (w 0x31c04280150097 0x163a00ac62d0c52 0x1a45d8831102fa 0x22340898429186a) (w 0x191c30086630326 0x101c14d8051002a 0x13e40428629018e 0x2b46b44015808a))) (q (q (w 0xbb41cc405b8732 0xb9202dc01500b6 0x18a406384f90152 0x1ea034c015008a) (w 0x3e44ef407b8196 0x6242038025079e 0x275c15c8b52804b 0x1f341fc816d088e)) (q (w 0x21e46488c30f56 0x12c40f681bf0b29 0x15c05683d3031a 0x269404389aa814f) (w 0x13e405489170c5a 0xfbc4eb40878196 0x177c083822681b3 0xf4c053818d0b86)))) (q (q (q (w 0x265a053c407015a 0x167404380a701b2 0x9406783cf01f2 0x13e405481890096) (w 0x1a41cc8651015a 0x114042801500b6 0x9631880c6802b 0x1ac355804b11de)) (q (w 0x52202dc0ad0866 0x1a602284f90152 0xf82043c6411b45 0x16843ec85a7046e) (w 0x11b443780ff03e2 0x22c41ce8b310f6e 0x51c04388c51226 0x2a4034853d032a))) (q (q (w 0x5402d80ad09f2 0x6c2034c085008a 0x1edc05387d902da 0x23ec4cb8147079e) (w 0xae41f78195011e 0x11b40c48407015a 0xfe427c80a9118a 0x21bc6d9890b1162)) (q (w 0x26f44628913073a 0x13e40548069018e 0x214022801500b6 0x124403d87b680b7) (w 0x13e405489bd118a 0x14d408740698912 0x54042805b00d2 0x16e02284f90152))))) (q (q (q (q (w 0xa9a034c6410889 0x1ee248846d0b42 0x6542c28b3103e9 0x1a44628db30a7a) (w 0x54042805b04be 0x16e02284f90152 0x34c2034c8130139 0xe422f847f0902)) (q (w 0x4340cd862504d2 0x51c37282ef0396 0x22c403d87b70196 0x279c07c84f902ee) (w 0x1a4485808f0312 0x1f644898051118a 0x26404186fe80f7 0x17342e986b506c6))) (q (q (w 0x31a451387350ba2 0x9240b8804f0a0a 0x1edc24882430f2a 0xfe40a880311026) (w 0x5dc458846d1216 0xc60228015010a 0x5fc01880cb09d1 0x279c034807b02ee)) (q (w 0x16c01f80450312 0x23bc04789131026 0x540428051118a 0xc8c13489e48063) (w 0x14453c40698652 0x20e07d81de80f7 0x214018807b018d 0x10d405c4031802a)))) (q (q (q (w 0x101c0638a79010f 0xfec3458794811f 0x5843ec816d06e6 0x22c204cc0cf092e) (w 0x1edc04780990cd6 0xc420382e3018e 0x214477808310de 0x544898813008a)) (q (w 0x20e35982508063 0x1e540b7804f180d 0x158c236833d0106 0x1f64265804b1162) (w 0x824462897f1182 0x1a3c02884c109f6 0x5f431880c7080e 0xfc0228085019e))) (q (q (w 0x11628a80151026 0x12e07780f913cd 0x11404386371189 0x16c01880851226) (w 0xc604289bd002a 0x16aa022c9bd011d 0x8402e87110782 0x33c170830300be)) (q (w 0x191c02280cf022e 0x21401889bd1026 0x26f403d4045802a 0x16e0228015010a) (w 0x16c0638df51769 0x14446288131b66 0x540188045137a 0x16a43ca4015810a)))))) (q (q (q (q (q (w 0x262a018c81312d6 0x131427c828f1a6a 0x1163db8171092e 0x189c0a1866b13cd) (w 0x23144d780a9008a 0x2444171801509f2 0x24444898633080e 0xc61708031080e)) (q (w 0x52022cda70221 0x118463c405188a6 0x1ee0218b6080b7 0x1104314827b1189) (w 0x1f4450f88648107 0xa1c0348280810b 0x1edc24b85a080d3 0x18a4043c86f0fb2))) (q (q (w 0x266316827a811f 0x1f7407386d111fd 0x43c5d640a790e6 0x21447340b9994e) (w 0x56c3e64085802a 0x3be314891281b3 0xf0407cc3b109ed 0x110408480110c4e)) (q (w 0x32a41718407002a 0xe346d340ff8796 0x19ac4c980ff067e 0x18a418988c481ff) (w 0x189c2038158820b 0x1a408880ff079e 0x8c454d8c7d0cd6 0x3fe54d811700ce)))) (q (q (q (w 0x2c0c1e387f510f5 0x1b4447c410788c6 0x118c053810710da 0xedc01740a79606) (w 0x230c3e68861117a 0xd5417983ed014e 0x68412185a90b02 0x110c11880490042)) (q (w 0x151408b80df0cb2 0x36c4fb827f0a2e 0x1104581865d0222 0x101c17082e3002a) (w 0x8601f80ff00d2 0x29e01786851331 0x2284462846b01b1 0x38dc20489c681b3))) (q (q (w 0x1a140d0843b19f2 0x29a076c68b01da 0x264170801501b2 0x2e842d4823d01da) (w 0x4405983e10236 0x5422081090bd6 0x1a416b82e105c6 0x44463e802101fe)) (q (w 0x98c0ae8326814f 0x44405380eb0836 0x27c63e806c814f 0x31c0538105022e) (w 0x8407f8069080e 0x110404c4021802a 0x2644098d908133 0x5431682d705c2))))) (q (q (q (q (w 0x19740f48442813f 0x4243468314814f 0x11040bc81e7160a 0x2e041f040b385c2) (w 0x1a3404140d986a2 0x31c00a84410212 0x1a5c5064083880e 0xc9c041815112d6)) (q (w 0x1bf405980d903d6 0x5463e81170222 0x27c20380c705c2 0x1a407f8021014e) (w 0x1a5c0e7870c8107 0x1adc0088007001a 0x8600a80210106 0x38ec33285c9042d))) (q (q (w 0x321424285e1183a 0x51403440838c7a 0x74c09e8806813f 0xc52053c6810782) (w 0x62c279847d0946 0xa0c0d540b39a1a 0x2cc30685c90a32 0x178424280831c76)) (q (w 0x5422083e10606 0x1a420380c705c2 0x273c053809f0042 0x29e34b87f68107) (w 0x1a416b825b0105 0x2312041c09f014e 0x101c063862913ee 0x3660e080688167)))) (q (q (q (w 0x29c1708303064d 0x31e2075c069013e 0x125c5b08043051e 0x238c43787b70fb2) (w 0x5420380c705c6 0x1ebc0b5878a81db 0x3b207fc5410fa2 0x31c059827f0c52)) (q (w 0xb5c4cb8021080e 0x1a404f80a701d6 0x23bc0ce80448167 0x1cac3b186710b5e) (w 0x1e544858497076a 0x9fc06c88e30f6e 0x101c06382e30592 0x2e8404180610042))) (q (q (w 0x1a5425e82d7132e 0xc0c1f080eb046a 0x1a4170809f014e 0x2cc0a880730166) (w 0x265c5d0806104f2 0x29c181808301d6 0x1a416b82e1013e 0x1ca44a782bc808b)) (q (w 0x1e1c1f484c5076a 0x1f62030c7ab1192 0x21bc489803106e6 0x125c1ff81710c52) (w 0x31c6388407018e 0x18a43db4073880e 0x184054827f00e6 0x101c06382e3002a))))))) (q (q (q (q (q (q (w 0x2a413f8cd880c3 0x101c06380611172 0x8420380c70c66 0x212030c069008a) (w 0x2a413f84e5051e 0x2282039c0151172 0x19c032828f04fe 0xeda033c467022e)) (q (w 0x232433380838aa2 0x2c0c13f88bd10c2 0x3ba042c03f002a 0xb8c042808f811e) (w 0x90c04b8407018e 0x2e2059c5f3015a 0x1eac464866702da 0x19c05980a901d7))) (q (q (w 0x16a4179863300e6 0x2b403080970486 0xb8c00a84410be6 0x840348407018e) (w 0x19408b4061808a 0x2ce22080ea815b 0x2b4059827f011d 0x16a403982f300ce)) (q (w 0xb8c00a80a70486 0x840348407018e 0x19e04f8097008a 0x9fc314803111c5) (w 0xc9c4cb82531186 0x14405383e112d6 0x101c06382d705c2 0x184022802100d2)))) (q (q (q (w 0x1ce02188ee8063 0x18cc147807b1189 0x3644718913010e 0x101c06382e3002a) (w 0xc4022802100d2 0x21e054827e80f7 0x18cc05c8ba310c1 0x13f43ee408f8882)) (q (w 0xfa404788730f32 0x23e2208ca708ce 0x21c04784531171 0xc407f807b0932) (w 0x54022806100ce 0x1a420380c705c6 0x210408840218042 0x2d8401089c3053a))) (q (q (w 0x270c0348407018e 0x101c06386290042 0xbf41cc402180d2 0x32a41e580f88063) (w 0x21840028398808b 0x84069862d0062 0x34c3b489ae8063 0x54010803108a6)) (q (w 0x19e31988c280c3 0x3540338d050291 0x19e01080d306ee 0xcfc36280450131) (w 0x19c0e389af1216 0x34c06580150882 0x1a0401881d30042 0x71c59e404580c2))))) (q (q (q (q (w 0x84069803100cf 0x2c3a018c0150882 0x37b40b3815f05ae 0x1664019802312d6) (w 0x3c46308143022a 0x17cc0e985290196 0x33c06080450476 0x196430c865d0042)) (q (w 0x92404240238062 0x270c2e6834b158a 0xfb4022865d0a8a 0x54220802306aa) (w 0x32c030868106ee 0xfc018802101a6 0xcc2688b108067 0xddc06a802101a6))) (q (q (w 0x5401180610062 0x219c4ac88ba8067 0x36c01986dd0fa6 0x270c01080d3002a) (w 0xc41bb80d50c62 0x1f4a019c02300c2 0x2d3401f878d14d6 0xfb4019897303fe)) (q (w 0x18c42a2802306aa 0xc41bb865d01aa 0x1a0402285f30b9a 0x34c065844100c2) (w 0x26aa011c0150042 0x34c58880830c66 0x1f741f4805a8063 0x239c46487bb10e6)))) (q (q (q (w 0x31c3e381430062 0x32c00a89f709ba 0x8ec2f9802301a6 0xc601080cf0182) (w 0x244a019c629135d 0x18cc01940458542 0x16e2019c0210062 0xd9428e851906b6)) (q (w 0x180c32986690d26 0x44c61a891b055e 0x26440c981c70776 0x31c20386630cbe) (w 0x5422080410066 0x8c29480d30196 0x33c060823b0be6 0xfc01885510042))) (q (q (w 0x218406e83988067 0x17cc01080d3135e 0x2b042cd80708083 0x10426280f713ae) (w 0x173422989af1172 0x15440188033008a 0x30406980cf0476 0x8c00a81d30042)) (q (w 0x14e40334031807e 0xe62019c0150882 0x1264019404183b2 0xdf401080d30062) (w 0xc40e780148063 0x61c01288ba8067 0x1104018851f0066 0x540e9802101a6)))))) (q (q (q (q (q (w 0x8431589ae804b 0x74c27380c68063 0x18a401080d31176 0xc601089af0062) (w 0x26e4314809d018d 0x26bc01888c9146a 0x22e401289a503a6 0x54011802101a6)) (q (w 0xce0e9809c8063 0x199c0b889b30135 0x26e4019810f0b42 0x74c0658a35098a) (w 0x944d28467132a 0x218400a80231172 0x8406980311386 0x8406980310ed2))) (q (q (w 0xfa011c01508a6 0x99c11f402580ae 0x34c01182948063 0x2062019c02100a2) (w 0x232432f819309ce 0xcc063840701ba 0x22f40188861014e 0x34c028867f0046)) (q (w 0xe62019c5f30042 0xc44308565005a 0x76c01989a5117a 0x34c028867f0046) (w 0x26e200ac0150042 0x1440ed80150082 0x56011802101a6 0x8601f8d850a35)))) (q (q (q (w 0xdd405183df0129 0x8e02e81f904b2 0xc5a016c63b0029 0xc64de84d70086) (w 0x24342c0863911e1 0x197401888b3146a 0x23f42a589f7122a 0x26f400f8b03002a)) (q (w 0x6641c340318ca2 0x45412087010092 0x131406f86e716a2 0x238448784670a36) (w 0x2c0c24c88f916aa 0x452019c651003e 0xa4c36180df0fbe 0x17bc45589751892))) (q (q (w 0x1cdc2628a350d92 0x17341a381ad0caa 0x1d241fe4041802a 0x91416d89f11742) (w 0xd7c19383230a62 0xd1c1798041114a 0xcc58185170b9a 0x194400f801d0b02)) (q (w 0x151401f80151b0a 0x270c32c863d0cba 0x1064de844f0062 0x30c4b5812f02c5) (w 0x371408882e905b6 0x8406f80e70fba 0x239c70c84671796 0x54020802f116a))))) (q (q (q (q (w 0x113c0168b030a2e 0xb0c31e86150c26 0x7418286590c2e 0x197432889bd003e) (w 0x326c21b40218062 0x5c40278bf50672 0x1bdc4b5812b0f1e 0x37145ad82e905b6)) (q (w 0x119c1fc8a1f0faa 0x237445487b1098a 0x1604019802111fe 0x5401f8d85003a) (w 0x26f400f8b030a2e 0x184c4e1844f0ca2 0x185c161863d0c2a 0xc432e85450cb2))) (q (q (w 0xbe5c286768043 0x35a019c89906ad 0x10633a85c504aa 0xb6c59f81a5036d) (w 0x75c020867905d2 0x12bc019843b01a2 0x364c6e0802f0bb2 0x2c0c28b80150e16)) (q (w 0x185c30989c3137a 0xce01886590c7a 0x160442f8a3910e5 0x2c0c019801d0042) (w 0x113c32889bd003e 0x196431e865d1386 0x18e46ca401d8062 0xfb428087291be6)))) (q (q (q (w 0x15465383950a82 0xf3c02c814306ce 0xb0c31e80151932 0xdf424c84c30cba) (w 0x12240b48bc50852 0x185c4c98043005e 0x744de86590c26 0xe3c08b40218062)) (q (w 0xbc32e802113a6 0x184c30b89930086 0xd34018801d0cb2 0x74021844f002a) (w 0x8431c88e88043 0x2c0c00a801d0086 0x22845a68526803b 0x26f400f8015146a))) (q (q (w 0x1445c865103b6 0x7401889c310c2 0x740168769005a 0xdf404885268043) (w 0x7401084991186 0x7601680150062 0x7600e86350029 0x12f42628953003d)) (q (w 0x12bc24f800e803f 0x153c2b288fa8043 0xc632f8bc0805b 0x36c2019c7590cf9) (w 0x1fdc34b8041803a 0x11400e8718808b 0x1060208014808b 0x112024c591007d)))))))) (q (q (q (q (q (q (q (w 0x9c409440118022 0x1462758102808b 0xf0a02ac3db0e71 0x197c206405788ce) (w 0x16e2d185d680b3 0x202011c0030045 0x6140b9405d847a 0x19e2b486c680c3)) (q (w 0xfa034c255007d 0x92c01f4071831e 0x20612e803e80f7 0xfa041c25f007d) (w 0x15cc01f40858b0a 0x23e2bc803e810f 0xfa048c57f007d 0x19401f409584c2))) (q (q (w 0x1ae035803e80cb 0xfa02fc05f007d 0x6e401f4097836a 0x26e0df803e8133) (w 0xfa04ec1bd007d 0x65c01f409f8322 0x2a60f1803e814f 0xfa056c1bb007d)) (q (w 0x7cc01f40b383da 0x2e60e881cc807f 0x992060c1d10345 0x74403640c783a2) (w 0x32e2f9832e80db 0xa7a049c3090125 0xc2f240cf813a 0x34e04e8b348007)))) (q (q (q (w 0xa9417986231579 0x27450080df053e 0x3564a7892b0c9a 0x31b2038c0710165) (w 0x30c02040d7804a 0x36e02f890081b3 0x2b607b80ad10f9 0x21c28980a714f5)) (q (w 0x37600c813e814f 0x31b2075c3531549 0x6bc0b340ed913a 0x297c010896681df) (w 0x3942010c423016a 0xd0c01084f507ce 0x25c10440218b6e 0x224c0e4826d053e))) (q (q (w 0xfe047803e812f 0x1dc011408f813a 0x1a402f80708047 0x189413780a50082) (w 0x34c056809d0c46 0x14ec04883aa80e3 0x179c30f8623159e 0x2b404e81f90402)) (q (w 0xc24322807101a6 0x1de1ec85be80e3 0x42048c0831429 0xca2003c007001a) (w 0x11c4a4400d85d2 0xfac02c85d909c6 0x3c00980408023 0xaec3a280098012))))) (q (q (q (q (w 0x27c290400f941e 0x17c02040138b86 0x8341084025804a 0x1660468008808f) (w 0x107202fc081063d 0x28c3028227077e 0x2b84038408d80f2 0x1c60038309013a)) (q (w 0x27e4048a1910f9 0x15ec01e82390171 0xf607981671abe 0x2a42051c309064d) (w 0xde201ac03b006a 0x10201dc1af075e 0x194266811701a2 0x16405040a58a82))) (q (q (w 0x1660328095082a 0x311a04ac00703c9 0x2cba056c31f0c3e 0x91c0d440b5800e) (w 0x13242dd40b98ba6 0x1e52068c3f71c0a 0x1661f683fb00b2 0x186c2f181250011)) (q (w 0x1062004c6110c12 0x1c32380ab183e 0x151c03988b08157 0x102016c8fb005a) (w 0x1ce21180c30856 0x22069c4eb033d 0xd1a004c9d90b6e 0x22078c5cd05e6)))) (q (q (q (w 0x20c4ec80850cc2 0x6ca004c0071a52 0x1404440f78456 0x2c040348d88800b) (w 0x35c06c4089800e 0x23142118439195e 0x3e6244863b01b3 0x3f448980f10075)) (q (w 0x23ec276805101a6 0x3b4437890b005a 0x7ea016c34f0086 0x44489403b8996) (w 0x23bc01687d90076 0x23ec076886f0c72 0x10dc06180730082 0x23142118439195e))) (q (q (w 0x1c48589110912 0xb647180f90c76 0x10dc71b804b19dd 0x1edc24888c5195e) (w 0xbac4b3861d0cc2 0x12244d885b713b2 0x238c488802d1cb2 0x1edc2118464805b)) (q (w 0xb42478497118a 0x2d3a016c48911c6 0x74016803b80a6 0x16dc2ba8e1a805b) (w 0x260418009010a 0x14622a8e1b0155 0x822029c0070605 0x1c4b54073800e)))))) (q (q (q (q (q (w 0x2ae0038b3e810b 0x347a078c0071b11 0x1c22540f9800e 0x3fe0038df481fb) (w 0x502081c0071bc1 0x1c6944105800e 0x4260038d80820f 0x5d2087c0071c71)) (q (w 0x1c0314111800e 0x44e003834280c7 0xfaa08ac00703ad 0x1c16f4117800e) (w 0x49600384de8237 0x42049c0070125 0x1c0104011800e 0x1e00380968043))) (q (q (w 0x21bc4a785cd1779 0x192c327872911f6 0x12c2658cef0a02 0x242c08b80eb1226) (w 0x1f640528e590846 0x35c2ec811502c2 0xfe401688c501b2 0x238c31d890b1162)) (q (w 0x86c2ec85f8812f 0x10da052c42319de 0x167c22b85d901a6 0x3ba069c0f50846) (w 0xd1c17980d308a2 0x29432588fb0b9a 0x22c4485856901ea 0x18c02040d3918a)))) (q (q (q (w 0x11642ec84f50e76 0x192c211855919de 0xbec0b682f080c7 0xb406987d90996) (w 0x242c47188b107f2 0x294031869e805b 0x21bc32780fb01da 0x39644628681005a)) (q (w 0xc0437580b8805b 0xb631d802c80c7 0x44017810b0bb1 0x244c5a3865f0846) (w 0x2d3c3db8097005a 0xb60218e588023 0x44017c63b118a 0xd3c47740118076))) (q (q (w 0xee2578639086e 0x183204bc0950021 0x251439e845700aa 0x16dc08a804b00ee) (w 0x23bc01082990226 0xec40580970c72 0x108c34080110ef2 0x172010cb4f118a)) (q (w 0x43405980ab0056 0x1940bd81250652 0x18ec010402b8106 0x440288b4e8043) (w 0x865a380211226 0x2d1a01dce1b09dd 0xb40108011001e 0xe045a3400f968e))))) (q (q (q (q (w 0x279a007cb4f001e 0x3a008c2c1190e 0x124c2ae400f803a 0x3772010c4c50916) (w 0x1de4304861114ba 0xa3c71389128097 0x13e400788d500a3 0xc8a02ac8b107f2)) (q (w 0x273c187807b0156 0x386c144886e80bb 0x40c03886450dde 0x1c4c28188fb0e6a) (w 0x15402e87d9098e 0x23541478911038e 0x22c41fc84f9001e 0x146c32288fa80ef))) (q (q (w 0x1f64437830f173a 0x22c425e84c71a66 0x13e400788d5051e 0x18e407f88ee812f) (w 0x40c3228e1b1bf2 0x15404b860f11f6 0x235448881c700ee 0xf3a02ac8b1001e)) (q (w 0x26404d8073008a 0x29c28984cf14e6 0x2a40864045810e 0x29c02284cf1b4e) (w 0x13e40284045810e 0x3c46a890b07f2 0x47411440519162 0x54c14b855b0416)))) (q (q (q (w 0x37e417980ff00a6 0x1b043a68e1b10de 0x40c03886450dde 0x23ec1b087350e5e) (w 0x131c38989790a06 0x324402e87b70fb2 0x24440e3890300a2 0x13e400788d5051e)) (q (w 0x14648588b107f2 0x7e25e801f1bcd 0x1540288b6d140a 0x23541478911038e) (w 0x22c41fc84f9001e 0x1743ec40519216 0x14e26284c71226 0x1eda02ac8410219))) (q (q (w 0x1c6648805d1b3a 0x133c061809b0081 0x1060538087008a 0x1042e586ad1c5d) (w 0x23ec4888053038e 0x242c00788d5146a 0x4d423a81208083 0x1b6c35d80010d46)) (q (w 0xf946f8404583ee 0x21402080779436 0x29c2898da70026 0x23ec27c828f010e) (w 0x71c0388913146a 0x242c00788d51222 0x1060288e591162 0x30ac4f383a90069))))))) (q (q (q (q (q (q (w 0x17c08682bf015e 0x53403280c90102 0x1e5406682eb0966 0x1f640b6816f0f6e) (w 0x24440e384f90082 0x1ba01ac051001e 0x253c358831d1886 0xbd402240419256)) (q (w 0x1bc4717871d0d52 0x60c0c280410e52 0x1b7a020c063098a 0xd8402082771402) (w 0x10413b4045898a 0x1c9437786af12ea 0x1062628045089a 0x4246d381c51681))) (q (q (w 0x1edc17580c90aaa 0x1bc43ca8489026e 0x1c0439487490196 0x11605d85690d92) (w 0x23ec0e3835b1c62 0x54415580410a36 0x240c00788d51222 0x2c43db406f912a)) (q (w 0x1dc3ca81371b4e 0x11417980cb0de2 0x1b4c383874d0e52 0x1c94390892b0d52) (w 0x15a40e3806f089a 0x1314340851b11f6 0xa3c0a882ab0082 0x235448888b109f2)))) (q (q (q (w 0x396444a8903001e 0x3f419140419216 0x23ec0208913061e 0x22c448882ab0a36) (w 0x13e400788d5051e 0x1eda01ac03500a2 0x8645d4811b02e2 0x7f4174861f063e)) (q (w 0x193408781c30546 0x244c14f8a3511f6 0x21bc6bd80f3060e 0x24440e388d5006a) (w 0x144458890b001e 0x21bc420810e806b 0x28d403c88fb143e 0x12cc0648913029e))) (q (q (w 0x1e540668c9105d6 0x1f640b6816f0f6e 0x22c41478051006a 0x24440e388d509f2) (w 0x71c016890b001e 0x71a01ac00f1222 0x2444016c00f005a 0x1946e780a08083)) (q (w 0x140c083879507da 0x13fc3948489198a 0x5b402980831402 0x2543ec80910f6e) (w 0x11627c828f1162 0x340d2870501b5 0xc10981a4801b 0x124096800d011e))))) (q (q (q (q (w 0x2354340804500d6 0x71c00480950106 0xfd4116400d801e 0x12fc39089791632) (w 0xa3c080805706be 0x13e446a88951162 0xc01d81a4808b 0x1ac0248487025a)) (q (w 0x244c07c88fb008a 0x23bc3db816d001a 0x2404880530fb2 0x71c46a8083012a) (w 0x12a001c5f3001e 0x396408985b70ada 0x23540e3893111f6 0x21ba004c8b1001e))) (q (q (w 0x13e41478009016a 0xb400788d5098a 0xaac0d687228013 0x19240828092801b) (w 0xa3c04b8100805b 0x18e451f88ef0086 0x21bc5b68ba70dda 0x244c07c88fb005a)) (q (w 0x71c01a80030012 0x13e400788d51222 0x52c17389248013 0x48c2138a83087a) (w 0xd7c006886e805b 0x3c46a88fb007a 0x1e5413180a2806b 0x24ac4378729198a)))) (q (q (q (w 0x22c41af8101001a 0x235426384f9051e 0x18d4004400d801e 0x21bc16380068013) (w 0x37c02e87d901ce 0x1ec05540079222 0x4c0428323064e 0x1b6a009c513010e)) (q (w 0x174c00085fd0b62 0x1cbc6cd801b0e9a 0x11bc0b882b30e56 0x1ec034879500e6) (w 0x240c44a82450102 0x13e400788d5051e 0x43201dc8b107f2 0x2e032800b050a))) (q (q (w 0x39c3ec80131cb1 0x242c4898a3511f6 0x3c48888d5000e 0x94086403d9162) (w 0x1edc10f808c8087 0x5b433e80250f2a 0x187c137848902de 0x1a461685030fb2)) (q (w 0x1ca418382a505d2 0x274067864d021e 0x23ec01e886f01aa 0x37c48583f9146a) (w 0x14c27c828f1162 0x235400389131222 0x93447d403d801e 0x21bc662872901aa)))))) (q (q (q (q (q (w 0x1f6401580e70f2a 0x244c01e80950122 0x37c4888053000e 0x235414788b10012) (w 0xb2015c4f9001e 0x334086802500ca 0x123c24b88c50f6e 0x18d401540258912)) (q (w 0xac03580b68057 0xd043a5402b8012 0x1a6c01986fb0b5a 0x5e00b802706a6) (w 0x9e2e085c300fd 0x1c0c1dc82b70759 0x24945cc874b0416 0x9c67487fd0672))) (q (q (w 0x13c31c88ef002e 0x3a407188950f2a 0x15a427c828f02ca 0x53c458802b00c6) (w 0x24066814d0232 0x71c25982eb11aa 0xeca016c911001e 0x772019cceb1c96)) (q (w 0x1b7c371894f0d3a 0x1340c280bf04ee 0x1254246870f00ea 0x1a0a01ec4c50556) (w 0x1162e8835d1442 0x3340168a830021 0x24440e380df05d6 0x235400480e70fb2)))) (q (q (q (w 0xf2016c489001e 0x1edc2628569008a 0x244818895005a 0x3c46a84f9051e) (w 0x1f7a016c8b10056 0x2ec343810d051a 0x253c621806104ee 0x1ca437786d30d5e)) (q (w 0x18c0168c2d0e6a 0xa3c06f8903098a 0xaac458856909f2 0x235400480e30056) (w 0xcc72c402d801e 0x39c3ec802d1226 0x242c00480df11aa 0xb60078911038e))) (q (q (w 0x5b43db80cd1599 0x1f6466285030f2a 0xa8c3b783070e62 0x170c55383f3147a) (w 0xa8a01ec2e9003e 0xba43268307015a 0x3040464045821e 0x5b401180c50f6e)) (q (w 0x331428187951752 0xfe446a84f9051e 0x3c0e388b11216 0x1263ec82e903fa) (w 0xbdc11780b919fd 0x1cbc4a78a230e9a 0x39402487290e5a 0x23bc02287d901c2))))) (q (q (q (q (w 0xa3c4818895007a 0x71c00f83f909f2 0x23ec087820b0c9a 0x3c46a8913146a) (w 0xf606f88b11216 0xc1c151895f02c5 0x2fc06e8a24808b 0xbdc36d8001009a)) (q (w 0x1f6407080e502da 0x253c3a680b9008a 0x1cd4394872f0d7e 0x127c2598c2d0f6e) (w 0x82c01e84891c36 0x28d447d864d021e 0x37c48188951226 0xfe446a84f9051e))) (q (q (w 0x7c458890b0ad2 0x27a00fc00f038e 0x7c1638ddf021e 0x37c488802d10de) (w 0x7e31a802b0012 0x1f64015c095169d 0xb600788d501ce 0x18d4024c0b51221)) (q (w 0x7c016886f0097 0xb52004c02f0012 0x1aa43a682f5008e 0x38c4394401f8e42) (w 0x863378020805b 0x140c35c83d50e51 0x4e47168495091a 0x1e52017c3f9098a)))) (q (q (q (w 0x231444a80c9002e 0x1ff200bc8ef0912 0x92467480670672 0x1463ca8027009e) (w 0xa3c4588639002d 0x53c27c800f11aa 0x2416488c5019a 0x1340ee40178912)) (q (w 0x11c36d80610002 0x1b4c4a7874d1886 0x1cd4394872f0dde 0x15a41fc84c50de2) (w 0x607480e300c6 0x125424682f901a1 0xb2c167802f0272 0xf32017c3f9098a))) (q (q (w 0x53c05380290ffa 0x2a0c6d3804280af 0x8f41584043819a 0x43415f80731856) (w 0x194040805f00f2 0x1e5439480bc80bf 0x1f6402f80e71402 0x53c0a680570086)) (q (w 0x122401787b7019a 0x241648903112a 0x231426284f9051e 0x242c51a88fb08a6) (w 0x22c4489800f11aa 0x13e41478e3080bf 0x23da030c00f11aa 0xbcc00d868900ea))))))))) (q (q (q (q (q (q (w 0xec005831f0f2a 0xb2448188950f6e 0x12d418e8453118a 0x11c47784c51886) (w 0x18406f80130ab6 0x253c66587d90e56 0x23ec394892b051e 0x241fc84f9146a)) (q (w 0x17c378872f0e9a 0x235448988b11216 0x15c021400b801e 0x1f6400584b3019a) (w 0x1bc4394892b1996 0xa3c00482c900be 0x23ec22988c509f2 0x3c46a890b146a))) (q (q (w 0x2e5a788b11226 0x235404a8e070005 0x55c0124003801e 0x49c02c85a50912) (w 0x231416987b7019a 0xbcc343876f0e62 0x20c27c828f063e 0x244426280090592)) (q (w 0x22c4229800b0006 0x4e00788d51226 0x69c47d8065007d 0x331414b81010f2a) (w 0x1cc400987d901ce 0x1dac3b786ef0e3e 0xc7c17986870ee2 0x24164800b0106)))) (q (q (q (w 0x131427c828f1162 0x2e00788d51226 0x4e43db80890645 0x35439486f10a06) (w 0x242c1fc8a3511f6 0x13e414788b10592 0x4e46a8913098a 0x1e54032802300a9)) (q (w 0x1cc44628cc5019a 0x1a1c3ec876f0c76 0xc7c179830701e2 0x20c02482d30f6e) (w 0xb24005886f0026 0x13e414788b10012 0x3c46a8913098a 0x131400f84488017))) (q (q (w 0xbc031856907f2 0xa3c00588951206 0x2354458800909f2 0x150a009c913001e) (w 0x83c30982b5042a 0x144c013805119d2 0xdc124863911de 0x5c3ca806d0072)) (q (w 0x38c0748011021a 0x2a0c0a7801301be 0x122401787b7019a 0x241648903112a) (w 0x114c46282ab098a 0x13e41478a1f0fb2 0x23ec00580630ad2 0x244c00788d5146a))))) (q (q (q (q (w 0xb2008c9111162 0x225400886f10002 0x13e414780091206 0x244c155800f11aa) (w 0x242c31a88b10016 0xa3c50f87d90056 0x3c46a891309f2 0x131409c8a048003)) (q (w 0xfcc11f401187f2 0x89403e807900da 0x4e0a7810f021a 0xc7c3128d03018d) (w 0x1f401480f1087a 0x53c00988410192 0xf400887b7019a 0xa3c00482c90912))) (q (q (w 0x4437800b09f2 0x244c4858a3511f6 0x235448881c71162 0x47c09d4011801e) (w 0x2fc512833b0032 0x1f640b6808b009a 0xf470d849f008a 0xb540998a0101be)) (q (w 0x312c05c80470dae 0x24ac4a783d50e9a 0x4437887290e5e 0x240c44a8911038e) (w 0x131427c828f0012 0x1934005856907f2 0x23544858a3511f6 0x21bc4588913001e)))) (q (q (q (w 0x845d640118002 0x13c0b782f307e2 0x2e5c3ca87d90646 0xb3416887b70222) (w 0x242c2b4801105a6 0x241648903112a 0x131427c828f1162 0x2c00788d51226)) (q (w 0x21bc025800110de 0x37c01a40018002 0x27f46008dad0066 0x2e00781c7061e) (w 0x299c532824700b5 0x131c073816d1262 0x2e2b4800b0fb2 0xbcc14b80f702a9))) (q (q (w 0x191437786c11bf2 0x14041b088fb0e6a 0x14c3ec89790c1e 0x240c02e800700e2) (w 0xfe44888ddf10de 0x22c448583f90016 0x122401884f9051e 0x23544c885ad12de)) (q (w 0x1edc16782cb07a2 0x2f0c6ef886f1922 0x71c00482c90d02 0x1e0008911001e) (w 0x1f6447d80e70019 0x1c67380f90006 0x71c5e18ddf10de 0xb2400788d51222)))))) (q (w 0x10431a80010012 0x145a740018c6a 0x18bc00e800111c6 0x2a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h76 h80 h92 h96 h108 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1066 85),Z2042,Z2889⟩,⟨⟨(R Z298 u69 69),Z4085,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2317 101),Z3211⟩,⟨⟨Z555,Z4155,Z555,Z555⟩,(R u96 Z1582 96),(R Z2459 u64 64),Z3652⟩,⟨Z883,Z1840,Z2684,Z3904⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),Z2061,(R u121 Z2942 121)⟩,⟨⟨(R Z404 u80 80),Z4103,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1389 u92 92),Z2362,Z3322⟩,⟨(R Z642 u5 5),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z2589 u122 122),Z3721⟩,⟨Z932,(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37),Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),Z2170,(R u121 Z3028 121)⟩,⟨⟨(R u76 Z488 76),Z4119,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u85 Z1488 85),Z2385,Z3467⟩,⟨Z703,Z1737,Z2645,Z3817⟩,⟨Z979,(R u101 Z1935 101),Z2796,Z3963⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4054,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1227,Z2224,(R u121 Z3137 121)⟩,⟨⟨Z525,Z4137,Z525,Z525⟩,(R u96 Z1537 96),Z2418,Z3564⟩,⟨(R Z772 u80 80),Z1774,Z2662,Z3868⟩,⟨Z1015,(R u101 Z1995 101),Z2841,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2046,(R Z2907 u128 128)⟩,⟨⟨Z333,Z4089,Z333,Z333⟩,Z1341,Z2329,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z564,Z4161,Z564,Z564⟩,(R u96 Z1586 96),(R (R Z2482 u108 108) u128 128),Z3658⟩,⟨Z903,Z1844,Z2688,Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R u121 Z2102 121),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u65 Z437 65),Z4107,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1393,Z2368,Z3333⟩,⟨Z656,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2594,Z3758⟩,⟨Z941,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),Z3949⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,Z1201,(R (R Z2193 u41 41) u59 59),(R u121 Z3038 121)⟩,⟨⟨(R u76 Z496 76),Z4123,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1500,Z2390,Z3508⟩,⟨(R Z718 u80 80),Z1752,Z2649,Z3826⟩,⟨Z983,(R u101 Z1939 101),Z2804,Z3968⟩⟩,⟨⟨⟨Z186,Z4058,Z186,Z186⟩,(R u121 Z1268 121),Z2229,(R u121 Z3150 121)⟩,⟨⟨Z532,Z4141,Z532,Z532⟩,(R u96 Z1541 96),Z2425,Z3575⟩,⟨Z776,Z1799,Z2666,Z3881⟩,⟨Z1031,(R u101 Z1999 101),Z2851,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1085 21),Z2051,(R Z2911 u128 128)⟩,⟨⟨Z344,Z4095,Z344,Z344⟩,(R (R Z1364 u25 25) u59 59),Z2342,(R Z3259 u128 128)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4165,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1592,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3668⟩,⟨Z922,Z1863,Z2692,Z3913⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,(R u85 Z1157 85),Z2150,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u65 Z446 65),Z4111,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1409,Z2373,Z3341⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1692 65) 101),(R Z2619 u59 59),Z3762⟩,⟨Z956,(R u101 (R Z1904 u69 69) 101),Z2766,Z3954⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4045,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u96 Z1216 96),Z2213,Z3052⟩,⟨⟨(R u76 Z500 76),Z4128,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1518,Z2401,Z3514⟩,⟨Z724,Z1757,Z2654,Z3831⟩,⟨Z989,Z1958,Z2814,Z3972⟩⟩,⟨⟨⟨Z261,Z4063,Z261,Z261⟩,(R u121 Z1280 121),Z2237,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u76 Z543 76),Z4146,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1546,Z2429,Z3591⟩,⟨Z792,Z1809,Z2676,Z3886⟩,⟨(R Z1039 u92 92),Z2017,Z2858,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4015,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1106 85),Z2055,(R u121 Z2938 121)⟩,⟨⟨Z378,Z4099,Z378,Z378⟩,Z1384,Z2348,Z3263⟩,⟨Z618,Z1599,Z2580,Z3708⟩,⟨Z926,(R Z1869 u108 108),Z2696,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R (R Z2166 u108 108) u122 122),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z455,Z4115,Z455,Z455⟩,(R u85 Z1475 85),Z2379,Z3410⟩,⟨Z687,Z1712,Z2641,Z3787⟩,⟨Z969,(R u37 Z1913 37),Z2791,Z3959⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4049,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u96 Z1222 96),(R Z2219 u108 108),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,(R u96 Z1529 96),Z2413,Z3522⟩,⟨Z763,Z1763,Z2658,Z3861⟩,⟨Z1011,(R u101 Z1985 101),Z2837,Z3978⟩⟩,⟨⟨⟨Z287,Z4081,Z287,Z287⟩,Z1319,(R u101 Z2310 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u76 Z547 76),Z4150,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1571,Z2435,Z3620⟩,⟨(R u85 (R u65 Z862 65) 85),Z1814,Z2680,Z3899⟩,⟨(R u85 Z1060 85),Z2028,Z2882,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1068 85),Z2043,Z2897⟩,⟨⟨(R Z326 u5 5),Z4086,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2320 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z556,Z4156,Z556,Z556⟩,(R u96 Z1583 96),(R Z2460 u64 64),Z3653⟩,⟨Z894,Z1841,Z2685,Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4021,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨(R Z405 u80 80),Z4104,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1390 u92 92),Z2365,Z3325⟩,⟨Z645,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R Z2591 u122 122),Z3722⟩,⟨Z933,(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37),Z3945⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,Z2175,(R u121 Z3029 121)⟩,⟨⟨(R u76 Z489 76),Z4120,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u85 Z1490 85),Z2387,Z3488⟩,⟨Z704,Z1749,Z2646,Z3820⟩,⟨Z980,(R u101 Z1936 101),Z2797,Z3964⟩⟩,⟨⟨⟨Z183,Z4055,Z183,Z183⟩,(R u96 Z1228 96),Z2225,(R u121 Z3138 121)⟩,⟨⟨Z528,Z4138,Z528,Z528⟩,(R u96 Z1538 96),Z2420,Z3568⟩,⟨(R Z773 u80 80),Z1791,Z2663,Z3874⟩,⟨Z1018,(R u101 Z1996 101),Z2842,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2048,Z2908⟩,⟨⟨Z334,Z4090,Z334,Z334⟩,Z1347,Z2332,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u76 Z593 76),Z4162,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u96 Z1587 96),(R (R Z2483 u80 80) u108 108),Z3660⟩,⟨Z906,Z1848,Z2689,Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1141 21),(R u121 Z2106 121),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u65 Z440 65),Z4108,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1396,Z2369,Z3335⟩,⟨(R Z666 u69 69),Z1659,(R (R Z2615 u49 49) u59 59),Z3759⟩,⟨Z944,(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101),Z3950⟩⟩,⟨⟨⟨Z154,Z4042,Z154,Z154⟩,(R u96 Z1213 96),(R (R Z2194 u41 41) u59 59),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z497 76),Z4124,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1506,Z2392,Z3509⟩,⟨(R Z719 u80 80),Z1753,Z2650,Z3828⟩,⟨Z984,(R u101 Z1940 101),Z2806,Z3969⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4060,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1271 121),Z2231,Z3155⟩,⟨⟨(R u76 Z539 76),Z4143,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u96 Z1542 96),Z2426,Z3577⟩,⟨Z779,Z1800,Z2667,Z3883⟩,⟨Z1034,(R u101 Z2000 101),Z2852,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),Z2052,(R u121 Z2935 121)⟩,⟨⟨(R Z349 u69 69),Z4096,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1365 u25 25) u59 59),Z2343,(R Z3260 u128 128)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4166,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1595,(R u121 Z2516 121),Z3670⟩,⟨Z923,(R Z1865 u108 108),Z2693,Z3914⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4029,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1158 85),Z2152,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u65 Z447 65),Z4112,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1447,Z2374,Z3390⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),(R (R Z2620 u49 49) u59 59),Z3763⟩,⟨Z959,(R u37 Z1907 37),Z2768,Z3956⟩⟩,⟨⟨⟨Z173,Z4046,Z173,Z173⟩,(R u96 Z1217 96),Z2214,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u76 Z501 76),Z4129,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1519,Z2409,Z3515⟩,⟨Z747,Z1758,Z2655,Z3832⟩,⟨Z994,(R u37 Z1960 37),Z2815,Z3973⟩⟩,⟨⟨⟨Z262,Z4064,Z262,Z262⟩,Z1282,Z2240,Z3193⟩,⟨⟨(R u76 Z544 76),Z4147,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1553,Z2430,Z3602⟩,⟨Z830,Z1810,Z2677,Z3896⟩,⟨(R Z1040 u92 92),Z2019,Z2859,Z3994⟩⟩⟩,⟨⟨⟨⟨Z61,Z4016,Z61,Z61⟩,(R u85 Z1107 85),Z2057,(R u121 Z2939 121)⟩,⟨⟨(R Z400 u80 80),Z4100,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1386,Z2356,Z3317⟩,⟨Z619,Z1605,Z2583,Z3716⟩,⟨Z927,(R Z1870 u108 108),Z2697,Z3940⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4033,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),(R (R Z2167 u108 108) u122 122),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,(R u85 Z1481 85),Z2380,Z3446⟩,⟨Z693,Z1725,Z2642,Z3789⟩,⟨Z970,(R u101 Z1932 101),Z2792,Z3960⟩⟩,⟨⟨⟨Z177,Z4051,Z177,Z177⟩,(R u96 Z1223 96),(R Z2220 u108 108),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z505,Z4133,Z505,Z505⟩,(R u96 Z1530 96),Z2415,Z3524⟩,⟨Z768,Z1765,Z2659,Z3862⟩,⟨Z1012,(R u101 Z1986 101),Z2838,Z3979⟩⟩,⟨⟨⟨Z288,Z4082,Z288,Z288⟩,Z1320,(R u101 Z2311 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u76 Z548 76),Z4151,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1572,(R Z2456 u64 64),Z3632⟩,⟨(R u85 (R u65 Z868 65) 85),Z1817,Z2681,Z3900⟩,⟨(R u85 Z1061 85),Z2029,(R Z2884 u64 64),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1069 85),Z2044,Z2898⟩,⟨⟨Z331,Z4087,Z331,Z331⟩,(R Z1339 u122 122),(R u101 Z2322 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z557,Z4157,Z557,Z557⟩,(R u96 Z1584 96),(R Z2461 u64 64),Z3654⟩,⟨Z897,Z1842,Z2686,Z3906⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4022,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4105,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R Z1391 u92 92),Z2366,Z3328⟩,⟨Z647,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z2592 u122 122),Z3724⟩,⟨Z934,(R u101 Z1892 101),(R u101 (R u85 Z2736 85) 101),Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2188,(R u121 Z3036 121)⟩,⟨⟨Z492,Z4121,Z492,Z492⟩,(R u85 Z1493 85),Z2388,Z3491⟩,⟨Z715,Z1750,Z2647,Z3823⟩,⟨Z981,(R u101 Z1937 101),Z2802,Z3965⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4056,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1231,Z2226,(R u121 Z3143 121)⟩,⟨⟨Z530,Z4139,Z530,Z530⟩,(R u96 Z1539 96),Z2421,Z3570⟩,⟨(R Z774 u80 80),Z1796,Z2664,Z3875⟩,⟨Z1021,(R u101 Z1997 101),Z2849,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),Z2049,(R Z2909 u128 128)⟩,⟨⟨Z335,Z4092,Z335,Z335⟩,Z1358,Z2333,Z3252⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4163,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u96 Z1588 96),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3663⟩,⟨Z920,Z1854,Z2690,Z3910⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),Z2117,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u65 Z441 65),Z4109,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1398,Z2371,Z3337⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u49 49) u59 59),Z3760⟩,⟨Z945,(R u101 Z1898 101),Z2753,Z3951⟩⟩,⟨⟨⟨Z157,Z4043,Z157,Z157⟩,Z1214,(R Z2195 u59 59),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z498 76),Z4125,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1507,Z2394,Z3510⟩,⟨(R Z720 u80 80),Z1754,Z2652,Z3829⟩,⟨Z985,(R u101 Z1941 101),Z2811,Z3970⟩⟩,⟨⟨⟨Z190,Z4061,Z190,Z190⟩,(R u121 Z1274 121),Z2234,Z3158⟩,⟨⟨(R u76 Z541 76),Z4144,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1544,Z2427,Z3578⟩,⟨Z781,Z1801,Z2674,Z3884⟩,⟨(R Z1036 u92 92),Z2011,Z2855,Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1104 85),Z2053,(R u121 Z2936 121)⟩,⟨⟨(R Z352 u69 69),Z4097,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1366 u59 59),Z2344,(R Z3261 u128 128)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4167,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,Z1597,Z2541,Z3680⟩,⟨Z924,(R Z1866 u108 108),Z2694,Z3915⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4030,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),Z2161,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u65 Z449 65),Z4113,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1449 21),Z2375,Z3399⟩,⟨Z675,(R u101 (R u65 Z1703 65) 101),Z2630,Z3764⟩,⟨Z967,(R u37 Z1908 37),Z2778,Z3957⟩⟩,⟨⟨⟨Z174,Z4047,Z174,Z174⟩,(R u96 Z1219 96),(R Z2217 u108 108),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,(R Z1524 u32 32),Z2411,Z3519⟩,⟨Z749,Z1760,Z2656,Z3854⟩,⟨Z1006,(R u37 Z1971 37),Z2830,Z3974⟩⟩,⟨⟨⟨Z284,Z4079,Z284,Z284⟩,Z1288,(R u37 Z2285 37),Z3204⟩,⟨⟨(R u76 Z545 76),Z4148,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1566,Z2432,Z3612⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,Z2678,Z3897⟩,⟨(R Z1041 u92 92),Z2022,(R Z2880 u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),Z2058,(R u121 Z2940 121)⟩,⟨⟨(R Z401 u80 80),Z4101,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1387,Z2358,Z3318⟩,⟨Z621,(R u96 Z1634 96),Z2586,Z3718⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),Z2698,Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),(R Z2168 u122 122),(R u121 Z3026 121)⟩,⟨⟨Z465,Z4117,Z465,Z465⟩,(R u85 Z1482 85),Z2382,Z3452⟩,⟨Z694,Z1726,Z2643,Z3791⟩,⟨Z971,(R u101 Z1933 101),Z2793,Z3961⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4052,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u96 Z1225 96),(R Z2221 u108 108),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z510,Z4134,Z510,Z510⟩,Z1533,Z2416,Z3525⟩,⟨Z769,Z1770,Z2660,Z3863⟩,⟨Z1013,(R u101 Z1987 101),Z2839,Z3980⟩⟩,⟨⟨⟨Z290,Z4083,Z290,Z290⟩,Z1331,(R u101 Z2313 101),(R Z3209 u122 122)⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,(R Z1577 u32 32),Z2457,Z3645⟩,⟨(R u85 (R u65 Z873 65) 85),Z1818,Z2682,Z3901⟩,⟨(R u85 Z1062 85),Z2030,(R Z2885 u64 64),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1073 85),Z2045,(R Z2906 u128 128)⟩,⟨⟨Z332,Z4088,Z332,Z332⟩,(R (R Z1340 u92 92) u122 122),Z2325,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,(R u96 Z1585 96),Z2463,Z3656⟩,⟨Z898,Z1843,Z2687,Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4106,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1392 u92 92),Z2367,Z3330⟩,⟨Z648,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R Z2593 u122 122),Z3756⟩,⟨Z936,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101),Z3948⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,Z1189,(R (R Z2191 u41 41) u59 59),(R u121 Z3037 121)⟩,⟨⟨Z495,Z4122,Z495,Z495⟩,Z1496,Z2389,Z3500⟩,⟨Z716,Z1751,Z2648,Z3825⟩,⟨Z982,(R u101 Z1938 101),Z2803,Z3967⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4057,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 Z1265 121),Z2228,(R u121 Z3144 121)⟩,⟨⟨Z531,Z4140,Z531,Z531⟩,(R u96 Z1540 96),Z2424,Z3572⟩,⟨(R Z775 u80 80),Z1798,Z2665,Z3880⟩,⟨Z1027,(R u101 Z1998 101),Z2850,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),Z2050,(R Z2910 u128 128)⟩,⟨⟨Z336,Z4094,Z336,Z336⟩,(R (R Z1363 u25 25) u59 59),Z2341,(R Z3258 u128 128)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4164,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R u96 Z1589 96),(R (R (R Z2486 u80 80) u108 108) u128 128),Z3665⟩,⟨Z921,Z1860,Z2691,Z3911⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R Z2139 u41 41),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u65 Z443 65),Z4110,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1403,Z2372,Z3339⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u49 49) u59 59),Z3761⟩,⟨Z954,(R u101 Z1901 101),Z2764,Z3952⟩⟩,⟨⟨⟨Z160,Z4044,Z160,Z160⟩,Z1215,(R (R Z2196 u41 41) u59 59),(R u121 Z3041 121)⟩,⟨⟨(R u76 Z499 76),Z4126,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1517,Z2399,Z3512⟩,⟨(R Z723 u80 80),Z1755,Z2653,Z3830⟩,⟨Z988,Z1957,Z2813,Z3971⟩⟩,⟨⟨⟨Z258,Z4062,Z258,Z258⟩,(R u121 Z1277 121),Z2235,Z3178⟩,⟨⟨(R u76 Z542 76),Z4145,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1545,Z2428,Z3579⟩,⟨Z786,Z1808,Z2675,Z3885⟩,⟨(R Z1037 u92 92),Z2016,Z2856,Z3992⟩⟩⟩,⟨⟨⟨⟨Z35,Z4014,Z35,Z35⟩,(R u85 Z1105 85),Z2054,(R u121 Z2937 121)⟩,⟨⟨Z353,Z4098,Z353,Z353⟩,(R (R Z1367 u25 25) u59 59),Z2345,(R Z3262 u128 128)⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z1598,Z2579,Z3707⟩,⟨Z925,(R Z1868 u108 108),Z2695,Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R (R Z2164 u108 108) u122 122),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u65 Z450 65),Z4114,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1470 u25 25) u61 61),Z2377,Z3403⟩,⟨Z684,(R u101 (R u65 Z1704 65) 101),Z2639,Z3784⟩,⟨Z968,(R u37 Z1910 37),Z2790,Z3958⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4048,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1221,(R Z2218 u108 108),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,(R u96 Z1527 96),Z2412,Z3521⟩,⟨Z762,Z1761,Z2657,Z3858⟩,⟨Z1007,Z1983,Z2832,Z3977⟩⟩,⟨⟨⟨Z285,Z4080,Z285,Z285⟩,(R Z1309 u25 25),(R u101 Z2304 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u76 Z546 76),Z4149,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1569,Z2434,Z3613⟩,⟨(R u21 (R u1 Z842 1) 21),Z1813,Z2679,Z3898⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2025,(R Z2881 u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),Z2060,(R u121 Z2941 121)⟩,⟨⟨(R Z403 u80 80),Z4102,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1388 u92 92),Z2361,Z3321⟩,⟨Z622,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2588 u122 122),Z3719⟩,⟨Z930,(R u101 Z1889 101),Z2700,Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),(R (R Z2169 u108 108) u122 122),(R u121 Z3027 121)⟩,⟨⟨Z476,Z4118,Z476,Z476⟩,(R u85 Z1487 85),Z2383,Z3458⟩,⟨Z697,Z1728,Z2644,Z3792⟩,⟨Z972,(R u101 Z1934 101),Z2794,Z3962⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4053,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u96 Z1226 96),Z2222,(R u121 Z3132 121)⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,Z1536,Z2417,Z3563⟩,⟨(R Z771 u80 80),Z1773,Z2661,Z3864⟩,⟨Z1014,(R u101 Z1988 101),Z2840,Z3981⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4084,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2316 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,(R u96 Z1580 96),(R Z2458 u64 64),Z3651⟩,⟨(R u85 (R u65 Z875 65) 85),Z1839,Z2683,Z3902⟩,⟨(R u85 Z1065 85),Z2031,Z2888,Z4000⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
