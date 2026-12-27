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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107044899) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 62127843418185) (lf 1024121)) (node (node (lf 95117487743109) (lf 1925315) (lf 95117487743109) (lf 95117487743109)) (lf 99517749035156) (lf 14832853203) (lf 1974497)) (node (node (lf 12282159251) (lf 139654620758136) (lf 12282159251) (lf 12282159251)) (lf 17114325175) (lf 15101321425) (lf 3342667)) (node (lf 1351843) (lf 128106595147973) (lf 136905372803241) (lf 117657408552976))) (node (node (node (lf 78582687194285503361908741) (lf 125355600674856) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906250925) (lf 123709085524113) (lf 17114783927)) (node (node (lf 927837190414786694) (lf 136352864600136) (lf 927837190414786694) (lf 927837190414786694)) (lf 1107989974220161174) (lf 139103053766869) (lf 3326223)) (node (lf 10067542152) (lf 581699) (lf 1612349146718330950) (lf 3473761)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 62129722662989) (lf 116558702215196))) (node (node (node (lf 10134560903) (lf 126455917625396) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 117112082825364) (lf 139105067180221)) (node (node (lf 14161191059) (lf 131955757547606) (lf 14161191059) (lf 14161191059)) (lf 12550824091) (lf 53332690034775) (lf 3522857)) (node (lf 837756402579759250) (lf 125908377247941) (lf 66528037642343) (lf 3482023)) (node (lf 127005875314855) (lf 14027432133) (lf 110621361574202983892762670) (lf 117658348077086))) (node (node (node (lf 110510650499207) (lf 136351656640566) (lf 110510650499207) (lf 110510650499207)) (lf 16174686377) (lf 1108007568553853078) (lf 9408965512754617893054)) (node (node (lf 14295474325) (lf 139653278580836) (lf 14295474325) (lf 14295474325)) (lf 16980091053) (lf 122609976598687) (lf 3350935)) (node (lf 990895282651824268) (lf 127008023060679) (lf 132506789404901) (lf 3383707)) (node (lf 89464347826477860678582308) (lf 14027448519) (lf 132507192107217) (lf 1335363)))) (node (node (node (node (lf 1335429) (lf 16912449571) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 62127843385361) (lf 1024101)) (node (node (lf 918828891648401540) (lf 16644595832) (lf 918828891648401540) (lf 918828891648401540)) (lf 34638441930775) (lf 14967070875) (lf 3195139)) (node (lf 14429708439) (lf 105015911309471) (lf 8634112179769926238370) (lf 3359063)) (node (lf 1351717) (lf 128107132035269) (lf 8855486620552901755048) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 131952670539816) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 14698586323) (lf 2039929)) (node (node (lf 82209907429036952849055752) (lf 123159530176596) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 31339772813353) (lf 139103322218709) (lf 3211543)) (node (lf 1228936) (lf 1859779) (lf 128108608413863) (lf 3359079)) (node (lf 8412490009117514285188) (lf 1925325) (lf 139104396091621) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 138550545711156) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 52232641372183) (lf 139104127525053)) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (lf 33539064504349) (lf 53332690001951) (lf 3309867)) (node (lf 981886983952621714) (lf 8412634141899923931268) (lf 66527500754985) (lf 3424633)) (node (lf 127005338427527) (lf 14832738501) (lf 140203773452463) (lf 15771877406))) (node (node (node (lf 9731907717) (lf 13423370312) (lf 9731907717) (lf 9731907717)) (lf 12282405043) (lf 66526426882133) (lf 17114800353)) (node (node (lf 99516339626117) (lf 138553901154406) (lf 99516339626117) (lf 99516339626117)) (lf 139100905971869) (lf 8265145767599913156766) (lf 3227975)) (node (lf 855771350710796430) (lf 118211393151111) (lf 136905372803303) (lf 3506559)) (node (lf 89464347826477860678565896) (lf 14966972615) (lf 8892402629997261095088) (lf 14227767331)))) (node (node (node (node (lf 1597575) (lf 98967321215016) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 114912858284177) (lf 827445)) (node (node (lf 96216999387271) (lf 17047249022) (lf 96216999387271) (lf 96216999387271)) (lf 1396146674501730326) (lf 1810525) (lf 3326211)) (node (lf 118208171532435) (lf 140200551768223) (lf 128108474179749) (lf 3490135)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 893035) (lf 86871887822876))) (node (node (node (lf 11074183301) (lf 100067638165556) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 8043744303020015894674) (lf 17114833147)) (node (node (lf 936845489248256140) (lf 15772319828) (lf 936845489248256140) (lf 936845489248256140)) (lf 1531963) (lf 139103053652125) (lf 3522845)) (node (lf 50029859676187) (lf 55530236715013) (lf 8781695141208057757862) (lf 3309933)) (node (lf 30239724216359) (lf 1794243) (lf 139104127590573) (lf 10940039198))) (node (node (node (lf 13356032135) (lf 109963377180726) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 12617996333166656798742) (lf 210015244632126)) (node (node (lf 29139004465157) (lf 136354475212896) (lf 29139004465157) (lf 29139004465157)) (lf 12685107381) (lf 69825364418639) (lf 3522869)) (node (lf 51131384602653) (lf 47834058006599) (lf 62129454227497) (lf 3539321)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 9372026984762365821102) (lf 139648580960286))) (node (node (node (lf 11342585993) (lf 14362894422) (lf 11342585993) (lf 11342585993)) (lf 12282388627) (lf 53332287332425) (lf 16980582641)) (node (node (lf 1237015) (lf 16644923512) (lf 1237015) (lf 1237015)) (lf 69823216705567) (lf 1843297) (lf 3424585)) (node (lf 999903581552427150) (lf 8486430125394151096454) (lf 136904835915945) (lf 10939924496)) (node (lf 97318121808009) (lf 14966972559) (lf 2023603) (lf 15033172003)))) (node (node (node (node (lf 1089541) (lf 109962437656616) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 132505178579145) (lf 16712130775)) (node (node (lf 96217938911367) (lf 125357748158536) (lf 96217938911367) (lf 96217938911367)) (lf 135802505322647) (lf 53332555702301) (lf 3482023)) (node (lf 118209782210711) (lf 1548465) (lf 1044961022799544484) (lf 3318163)) (node (lf 99517145063557) (lf 647245) (lf 1925347) (lf 100066027552796))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 117112149942421) (lf 9372081034554964132026)) (node (node (lf 1234000593027235859) (lf 139652204838996) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12685107355) (lf 9298167940976811278492) (lf 3309863)) (node (lf 120407194837147) (lf 125907840344261) (lf 1908841) (lf 3342703)) (node (lf 100617059377319) (lf 6241787981) (lf 1957999) (lf 10603749406))) (node (node (node (lf 40133315338245) (lf 125356540198966) (lf 40133315338245) (lf 40133315338245)) (lf 11879686313) (lf 1108007568553951430) (lf 17114816735)) (node (node (lf 117108525670547) (lf 15772450916) (lf 117108525670547) (lf 117108525670547)) (lf 12685058221) (lf 140202699612375) (lf 3506487)) (node (lf 121506572181645) (lf 98531217785703672605851654) (lf 66528037642313) (lf 3391869)) (node (lf 26940786663433) (lf 5436465223) (lf 13577312605488510992432) (lf 12080930868))) (node (node (node (lf 7379454313395251101828) (lf 15302418532) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11363464596172608667668) (lf 1794139) (lf 2072801)) (node (node (lf 47832447049751) (lf 136355548954736) (lf 47832447049751) (lf 47832447049751)) (lf 12819325087) (lf 12986944728738600517664) (lf 3195211)) (node (lf 1297054836638056464) (lf 99135754527527676485877828) (lf 132506789388457) (lf 9664225296)) (node (lf 1044928033423917192) (lf 53331750412361) (lf 1859795) (lf 15435874339))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107462768) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 62128917192781) (lf 991333)) (node (node (lf 95118293082253) (lf 16107044931) (lf 95118293082253) (lf 95118293082253)) (lf 846776247694688404) (lf 16846135515) (lf 1144052860462170336)) (node (node (lf 14429642899) (lf 139654889193596) (lf 14429642899) (lf 14429642899)) (lf 12819226783) (lf 15101305041) (lf 3359055)) (node (lf 1368227) (lf 110514274869385) (lf 136904835670185) (lf 123154966773776))) (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 8855446076609906966728) (lf 16577781975)) (node (node (lf 927837191354310790) (lf 138551887888456) (lf 927837191354310790) (lf 927837191354310790)) (lf 1107986125593821334) (lf 121510733455517) (lf 3522833)) (node (lf 10067542152) (lf 1614019) (lf 1612349146718330918) (lf 3490145)) (node (lf 125905692565637) (lf 1695949) (lf 62129722662957) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 15772057652) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 990909030104334484) (lf 16980484317)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 16845856923) (lf 69825498701915) (lf 3195179)) (node (lf 981871590655615122) (lf 125907840311429) (lf 62129454243913) (lf 3539313)) (node (lf 127004935774343) (lf 14832771277) (lf 140203907735783) (lf 123155906297886))) (node (node (node (lf 11342520455) (lf 138550679928886) (lf 11342520455) (lf 11342520455)) (lf 132503030800529) (lf 9076798001593970114710) (lf 17114833145)) (node (node (lf 12147925125) (lf 15772467302) (lf 12147925125) (lf 12147925125)) (lf 16980091037) (lf 140202699579551) (lf 3547567)) (node (lf 1302559) (lf 118210990497927) (lf 136904835916005) (lf 3408255)) (node (lf 89464347790445215167578120) (lf 14966989007) (lf 16175177905) (lf 1597603)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 62128917192721) (lf 1024085)) (node (node (lf 918828892453707908) (lf 16912449603) (lf 918828892453707908) (lf 918828892453707908)) (lf 34638307581975) (lf 14698569883) (lf 3227907)) (node (lf 12282159239) (lf 140200551866551) (lf 1876069) (lf 3408215)) (node (lf 29140078370853) (lf 128106595131529) (lf 9150666052579047833768) (lf 136349106503696))) (node (node (node (lf 10000375941) (lf 136350717116456) (lf 10000375941) (lf 10000375941)) (lf 15906349229) (lf 14295916691) (lf 1693419987324829752)) (node (node (lf 97316511015049) (lf 125358553464916) (lf 97316511015049) (lf 97316511015049)) (lf 66524279136309) (lf 139103053717709) (lf 3277079)) (node (lf 1212552) (lf 1613893) (lf 131407143297191) (lf 3424615)) (node (lf 8412526037914533249156) (lf 1695939) (lf 132507057823949) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 139650057355316) (lf 13355835527) (lf 13355835527)) (lf 62125695672361) (lf 1540282755513507910) (lf 1139548160517701820)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 33538661785629) (lf 69825498701903) (lf 3326251)) (node (lf 1286173) (lf 8412670170696942895236) (lf 57731273269289) (lf 3449251)) (node (lf 127005875298439) (lf 15906480325) (lf 131407143362735) (lf 131951999451166))) (node (node (node (lf 11342520453) (lf 14227767363) (lf 11342520453) (lf 11342520453)) (lf 12550840499) (lf 53332287348809) (lf 2089209)) (node (node (lf 117108525670533) (lf 139653412798566) (lf 117108525670533) (lf 117108525670533)) (lf 139100905906333) (lf 9371954918371161194654) (lf 3342663)) (node (lf 999886538786652302) (lf 127007486173319) (lf 132506789404873) (lf 3539327)) (node (lf 92919941079177) (lf 16040714439) (lf 2056439) (lf 14228414548)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 123709085573265) (lf 696373)) (node (node (lf 96217938927759) (lf 116561655005256) (lf 96217938927759) (lf 96217938927759)) (lf 1396149973036613654) (lf 53332555816989) (lf 3350935)) (node (lf 118209782145171) (lf 9371806279240076607646) (lf 130307497435301) (lf 3539287)) (node (lf 88255274378863047984037892) (lf 1044945627757707400) (lf 909419) (lf 10940022812))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 1744981) (lf 16980598971)) (node (node (lf 936845489248256136) (lf 131955623329876) (lf 936845489248256136) (lf 936845489248256136)) (lf 4228358203) (lf 9298167940976811344076) (lf 3178785)) (node (lf 10404369013426501156891) (lf 97926681079912863791333380) (lf 9076843046387410583718) (lf 3342701)) (node (lf 30239321546759) (lf 1925339) (lf 9298240007368016167084) (lf 92369580261406))) (node (node (node (lf 7305658333200028598407) (lf 116560447045686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702673) (lf 1540282755446259734) (lf 210015244501054)) (node (node (lf 12147925139) (lf 138553498501216) (lf 12147925139) (lf 12147925139)) (lf 16980091067) (lf 69825364418591) (lf 3359031)) (node (lf 85837127537679366701088780) (lf 56630687899719) (lf 66527500738633) (lf 3187075)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 1974385) (lf 11274616867))) (node (node (node (lf 13490069641) (lf 15033172035) (lf 13490069641) (lf 13490069641)) (lf 12550824083) (lf 66526963769429) (lf 16980582625)) (node (node (lf 47830836371475) (lf 16913358972) (lf 47830836371475) (lf 47830836371475)) (lf 69823216672815) (lf 53332689952801) (lf 3457353)) (node (lf 53328528793629) (lf 8486466157489704943750) (lf 128108608430249) (lf 92368640737296)) (node (lf 128104447385737) (lf 16040714383) (lf 2056419) (lf 15033720928)))) (node (node (node (node (lf 4630585349) (lf 116559507521576) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 114912724066449) (lf 16712130743)) (node (node (lf 113810124955783) (lf 126457259802696) (lf 113810124955783) (lf 113810124955783)) (lf 135801968320663) (lf 68725987057693) (lf 3514795)) (node (lf 118209782145159) (lf 12752224432) (lf 1062975421309026468) (lf 3375457)) (node (lf 125906229469349) (lf 630851) (lf 2056427) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 117659824472116) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 121510330671253) (lf 2072701)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 16845873339) (lf 9298154428528259072156) (lf 3375401)) (node (lf 102815008776339) (lf 125908377215173) (lf 62129454243941) (lf 3375473)) (node (lf 96218610196615) (lf 6241755205) (lf 69826572574823) (lf 13087522846))) (node (node (node (lf 40134925950981) (lf 126456051843126) (lf 40134925950981) (lf 40134925950981)) (lf 11879686289) (lf 999917328870719638) (lf 17114718431)) (node (node (lf 117110136283283) (lf 131956697071716) (lf 117110136283283) (lf 117110136283283)) (lf 12685058205) (lf 122610245099679) (lf 3522871)) (node (lf 846763051944411276) (lf 98531217821735768159698950) (lf 66528037642281) (lf 3416479)) (node (lf 26940786647049) (lf 7449747535) (lf 13577312605488242360368) (lf 12214255651))) (node (node (node (lf 15944059559941) (lf 15435874371) (lf 15944059559941) (lf 15944059559941)) (lf 103915996995749) (lf 6241869851) (lf 16712081633)) (node (node (lf 47832446984199) (lf 138554572243056) (lf 47832446984199) (lf 47832446984199)) (lf 17114325179) (lf 12986944728738600452128) (lf 3244363)) (node (lf 1335331) (lf 99135754527523827993837576) (lf 136904835899593) (lf 13087408144)) (node (lf 1044931881915957384) (lf 62127843434569) (lf 1859763) (lf 15436374118))))) (node (node (node (node (node (lf 1106053) (lf 16643981347) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 62128917192777) (lf 991317)) (node (node (lf 112710479126669) (lf 16107724912) (lf 112710479126669) (lf 112710479126669)) (lf 103366241058964) (lf 14832853147) (lf 3162371)) (node (lf 10671546503) (lf 17114325167) (lf 123709958095056) (lf 3375445)) (node (lf 1466531) (lf 128107132035271) (lf 9150666052579048063176) (lf 126453501706256))) (node (node (node (lf 10000343173) (lf 11275165736) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 8855446076609906966672) (lf 16577781943)) (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 1107989974220062870) (lf 139103053766813) (lf 3391763)) (node (lf 1228948) (lf 1630403) (lf 1612345848116068390) (lf 3514795)) (node (lf 125906229436549) (lf 1679555) (lf 62129722466349) (lf 126454307012636))) (node (node (node (lf 13355786375) (lf 131953475846196) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 120960574849172) (lf 16980484285)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 9224227824150620029082) (lf 53332690001999) (lf 3244331)) (node (lf 981886983952629915) (lf 125908377182341) (lf 62129454243881) (lf 3252619)) (node (lf 100617059360903) (lf 15906513101) (lf 132507192058063) (lf 125354929586206))) (node (node (node (lf 13490004103) (lf 139650191573046) (lf 13490004103) (lf 13490004103)) (lf 16174686353) (lf 53332287348821) (lf 17114833137)) (node (node (lf 14295408773) (lf 131956831289446) (lf 14295408773) (lf 14295408773)) (lf 103915996946589) (lf 140202699514015) (lf 3178821)) (node (lf 34636831121431) (lf 127007083520135) (lf 128108608659657) (lf 3441023)) (node (lf 89464347826474012186542088) (lf 16040730831) (lf 16175145169) (lf 13422362659)))) (node (node (node (node (lf 1204359) (lf 17046683683) (lf 1204359) (lf 1204359)) (lf 1532067) (lf 123709085573321) (lf 1024053)) (node (node (lf 9961593105864873598982) (lf 16913031292) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1396149973103861798) (lf 16846119067) (lf 3252619)) (node (lf 14429642887) (lf 105015642808479) (lf 125909316706469) (lf 3424599)) (node (lf 29139809902597) (lf 1044949476249747652) (lf 9150666052578913616040) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 14698602707) (lf 16712130793)) (node (node (lf 792713258540826760) (lf 126458065109076) (lf 792713258540826760) (lf 792713258540826760)) (lf 66524279136297) (lf 121510330736797) (lf 3277083)) (node (lf 1269787) (lf 42336097181701) (lf 9076870068535266394310) (lf 3457383)) (node (lf 8412526040113556504708) (lf 1794255) (lf 132507057823917) (lf 139648446742556))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 62125695639569) (lf 1540282755513507862) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 15772418144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570810909) (lf 69825498701855) (lf 3375413)) (node (lf 51129505521691) (lf 8412670172895966150788) (lf 66528037642341) (lf 3473785)) (node (lf 6715398561535624495238) (lf 13758931085) (lf 140203773255855) (lf 136350046027806))) (node (node (node (lf 13490004101) (lf 14228676692) (lf 13490004101) (lf 13490004101)) (lf 12148170899) (lf 66526963769431) (lf 2089201)) (node (node (lf 117110136348821) (lf 16108052592) (lf 117110136348821) (lf 117110136348821)) (lf 1564735) (lf 9371954918371161129118) (lf 3375433)) (node (lf 999903581552459926) (lf 127008023044231) (lf 132506789404841) (lf 85771570872336)) (node (lf 97318121824393) (lf 13893165199) (lf 2023651) (lf 14362001443)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 132505178595473) (lf 17114800375)) (node (node (lf 113810124972175) (lf 117661166649416) (lf 113810124972175) (lf 113810124972175)) (lf 105015642742935) (lf 68725987057749) (lf 3391749)) (node (lf 100615985488007) (lf 1564861) (lf 1062977070778040516) (lf 3440987)) (node (lf 99517413531813) (lf 1044949476249747592) (lf 1941739) (lf 92369446043676))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 12544200349672429617172) (lf 17114816699)) (node (node (lf 936845489248239752) (lf 136353669906516) (lf 936845489248239752) (lf 936845489248239752)) (lf 1414164371881811994) (lf 8265136760400524181660) (lf 3211553)) (node (lf 87421711769747) (lf 97926681115943859833552900) (lf 9076870068535266164902) (lf 3211631)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 8855504637150434525356) (lf 98966650126366))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 16174686383) (lf 135804653068487) (lf 1720444884026638398)) (node (node (lf 14295408787) (lf 139653010145376) (lf 14295408787) (lf 14295408787)) (lf 139100906021045) (lf 123710025195735) (lf 3424567)) (node (lf 85837127663781805736230924) (lf 47833655336967) (lf 66527500738601) (lf 3219847)) (node (lf 1384489) (lf 8707854109071898083468) (lf 62129856913489) (lf 11275624488))) (node (node (node (lf 110512261177481) (lf 15033983072) (lf 110512261177481) (lf 110512261177481)) (lf 6863008549520194945170) (lf 66526426865737) (lf 2072825)) (node (node (lf 47832446984211) (lf 17046683755) (lf 47832446984211) (lf 47832446984211)) (lf 69823216672799) (lf 12986944728738600517712) (lf 3490121)) (node (lf 53328528793617) (lf 1646665) (lf 136905372803301) (lf 98965710602256)) (node (lf 792726454291169416) (lf 8781650092566125265038) (lf 2056403) (lf 15301640227)))) (node (node (node (node (lf 4630618117) (lf 117659019165736) (lf 4630618117) (lf 4630618117)) (lf 11879686309) (lf 132505178579089) (lf 17114783975)) (node (node (lf 113811198828687) (lf 15772221512) (lf 113811198828687) (lf 113811198828687)) (lf 855784546461073558) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 7896026205551422750854) (lf 1597507) (lf 1062977070777794724) (lf 3408225)) (node (lf 125905424130181) (lf 745549) (lf 1941613) (lf 13087506460))) (node (node (node (lf 4765048839) (lf 123157382692916) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 120960574963908) (lf 1711436585126035516)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 12819325083) (lf 9298167940976408625308) (lf 3457321)) (node (lf 120407194820755) (lf 117111478853765) (lf 66527500755045) (lf 3441009)) (node (lf 127005338443943) (lf 7315497029) (lf 69826572574799) (lf 109961766567966))) (node (node (node (lf 40134926016521) (lf 15772074038) (lf 40134926016521) (lf 40134926016521)) (lf 132503030833297) (lf 1108007568553951382) (lf 17114587327)) (node (node (lf 10537312389) (lf 136354743648356) (lf 10537312389) (lf 10537312389)) (lf 16980091061) (lf 140202699612319) (lf 3391803)) (node (lf 990878240020267148) (lf 118211393167559) (lf 62129453998121) (lf 3506557)) (node (lf 31339370061833) (lf 5302181903) (lf 13577312604388730732592) (lf 12215148598))) (node (node (node (lf 24740957921293) (lf 15436636262) (lf 24740957921293) (lf 24740957921293)) (lf 103366241173668) (lf 1558297154291458074) (lf 2040049)) (node (node (lf 10256632915856606773254) (lf 139654083887216) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819292335) (lf 12986944728738332016672) (lf 3260747)) (node (lf 303139) (lf 99135754527527676485877768) (lf 136904835899561) (lf 109960827043856)) (node (lf 1044931881915941000) (lf 62128917192783) (lf 1728691) (lf 1925155))))) (node (node (node (node (node (lf 1204357) (lf 16644333688) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 53331750363153) (lf 991285)) (node (node (lf 95118293049477) (lf 16643981379) (lf 95118293049477) (lf 95118293049477)) (lf 1499191) (lf 16846151899) (lf 3187075)) (node (lf 12282224791) (lf 17114325151) (lf 15504023779) (lf 3391829)) (node (lf 1859747) (lf 128106595147913) (lf 9150666052579048063144) (lf 15771762704))) (node (node (node (lf 11074084997) (lf 15771959336) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 14430150867) (lf 16577650871)) (node (node (lf 82209907429036952849072136) (lf 117661971955796) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 9076653868811560468630) (lf 123709890928845) (lf 3162391)) (node (lf 10067542152) (lf 1728707) (lf 13208364209916567142438) (lf 3539297)) (node (lf 6641602578041397330052) (lf 1794253) (lf 110016824868412175078228012) (lf 131951865233436))) (node (node (node (lf 10134610055) (lf 136351522422836) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 1761367) (lf 16980353213)) (node (node (lf 14161207443) (lf 139652339056726) (lf 14161207443) (lf 14161207443)) (lf 1548349) (lf 69825498701911) (lf 3260715)) (node (lf 981886983818403986) (lf 7822338331541218279556) (lf 66527500755017) (lf 3375481)) (node (lf 127005875364007) (lf 14027432077) (lf 132507192058031) (lf 126454441230366))) (node (node (node (lf 110512261111943) (lf 13422362691) (lf 110512261111943) (lf 110512261111943)) (lf 8855234388183685070992) (lf 48934106603593) (lf 2089213)) (node (node (lf 14295670933) (lf 136354877866086) (lf 14295670933) (lf 14295670933)) (lf 139100905971885) (lf 9371954918371161194702) (lf 3195205)) (node (lf 105014032031895) (lf 127008023109831) (lf 128108608659625) (lf 3473791)) (node (lf 89464347826477860678582280) (lf 14027448463) (lf 16175145137) (lf 13423108168)))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 1335431) (lf 1335431)) (lf 1925307) (lf 132505178595529) (lf 827477)) (node (node (lf 87420906365063) (lf 17046683715) (lf 87420906365063) (lf 87420906365063)) (lf 1396149973103861782) (lf 9224371956933029675162) (lf 3293443)) (node (lf 14429905047) (lf 140200551833775) (lf 130307766132901) (lf 3473751)) (node (lf 55528894308389) (lf 936859236700815496) (lf 1925227) (lf 139647641436176))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 14430134419) (lf 16712122600)) (node (node (lf 936828446616682632) (lf 14227955796) (lf 936828446616682632) (lf 936828446616682632)) (lf 66524279119913) (lf 139103053717661) (lf 3391773)) (node (lf 32437673631771) (lf 55531042054213) (lf 9076870068535266394278) (lf 3506535)) (node (lf 1368103) (lf 1925327) (lf 139104127590605) (lf 10603487262))) (node (node (node (lf 13355901063) (lf 13087719478) (lf 13355901063) (lf 13355901063)) (lf 11879702697) (lf 1540279456911376406) (lf 210015244632158)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 11658900734477227884572) (lf 69825364451415) (lf 3473717)) (node (lf 51129505521685) (lf 1630279) (lf 62129454227529) (lf 3506553)) (node (lf 8486322024707362447522) (lf 15906611405) (lf 9372026984762366017710) (lf 138549069316126))) (node (node (node (lf 110512261111941) (lf 14362001475) (lf 110512261111941) (lf 110512261111941)) (lf 12550856883) (lf 66526426882121) (lf 2089185)) (node (node (lf 117110136283269) (lf 16643981419) (lf 117110136283269) (lf 117110136283269)) (lf 69823216705591) (lf 9371954918370892693662) (lf 3408201)) (node (lf 999903581552459918) (lf 7896134315035445444742) (lf 136904835915977) (lf 86871082516496)) (node (lf 128104984289447) (lf 16040845519) (lf 2023635) (lf 14362632278)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 123709085556937) (lf 16712130791)) (node (node (lf 113811198713999) (lf 123158724870216) (lf 113811198713999) (lf 113811198713999)) (lf 135802505322663) (lf 53332555767837) (lf 3449251)) (node (lf 118208171532423) (lf 1564849) (lf 1062977070778040484) (lf 3277149)) (node (lf 125905692598437) (lf 1044949476249731208) (lf 1958123) (lf 98966515908636))) (node (node (node (lf 7231862348606289805445) (lf 109963242962996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 121510330785941) (lf 16846119099)) (node (node (lf 1543675923) (lf 138552693194836) (lf 1543675923) (lf 1543675923)) (lf 12819341499) (lf 9298167940976811344028) (lf 3227941)) (node (lf 102815008792731) (lf 117111747322053) (lf 9076870067985174806694) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 9298240007368015970476) (lf 100066161770526))) (node (node (node (lf 40134925950983) (lf 123157516910646) (lf 40134925950983) (lf 40134925950983)) (lf 132503030849681) (lf 122609976533143) (lf 1720444884026638398)) (node (node (lf 99516339626131) (lf 126459138850916) (lf 99516339626131) (lf 99516339626131)) (lf 139100906021021) (lf 123710025162959) (lf 3473719)) (node (lf 121506572230797) (lf 56630687883271) (lf 57731139051561) (lf 3375485)) (node (lf 31339370061863) (lf 1695823) (lf 13577312605488510992464) (lf 12080021539))) (node (node (node (lf 13490266249) (lf 15301640259) (lf 13490266249) (lf 13490266249)) (lf 1482805) (lf 66526963769417) (lf 2072817)) (node (node (lf 47830836371463) (lf 17047576702) (lf 47830836371463) (lf 47830836371463)) (lf 12819325111) (lf 106389051217826615441096736) (lf 3162443)) (node (lf 53328528777233) (lf 40136939708425) (lf 132506789388489) (lf 100065222246416)) (node (lf 1044931881915957412) (lf 1712209) (lf 2056371) (lf 15302156388)))) (node (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 132506252353737) (lf 17114783959)) (node (node (lf 927828394321764486) (lf 131954818023496) (lf 927828394321764486) (lf 927828394321764486)) (lf 1107989974220161190) (lf 123709890978005) (lf 3383707)) (node (lf 10134659209) (lf 565315) (lf 1892455) (lf 3440993)) (node (lf 99517413499013) (lf 876621) (lf 68727060930661) (lf 109961632350236))) (node (node (node (lf 9597689991) (lf 125356405981236) (lf 9597689991) (lf 9597689991)) (lf 12819226767) (lf 120960574963860) (lf 16980598973)) (node (node (lf 12013707411) (lf 15772336214) (lf 12013707411) (lf 12013707411)) (lf 16845889723) (lf 1826911) (lf 3506473)) (node (lf 120409073901723) (lf 125907571875973) (lf 57731273498697) (lf 3457393)) (node (lf 100616656707719) (lf 7315628109) (lf 69826572574767) (lf 116558836432926))) (node (node (node (lf 9731907719) (lf 131953610063926) (lf 9731907719) (lf 9731907719)) (lf 11879653521) (lf 1108003719927611542) (lf 140204578824383)) (node (node (lf 12147990677) (lf 138553766936676) (lf 12147990677) (lf 12147990677)) (lf 12684992669) (lf 140202699579599) (lf 3277117)) (node (lf 990895282651873428) (lf 113812943986823) (lf 66527500509225) (lf 3359103)) (node (lf 89462576903014139050622984) (lf 100949364644900102929432590) (lf 16175194349) (lf 1597475))) (node (node (node (lf 86321394720901) (lf 1925187) (lf 86321394720901) (lf 86321394720901)) (lf 103366241173652) (lf 14967087323) (lf 2040033)) (node (node (lf 10671546515) (lf 138555109113976) (lf 10671546515) (lf 10671546515)) (lf 12819292319) (lf 12986944727638820388896) (lf 3293515)) (node (lf 319523) (lf 99135754527527676485861384) (lf 128108474212521) (lf 116557896908816)) (node (lf 385069) (lf 53331750395977) (lf 1126035161941164210) (lf 1925283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241623b84731125 0x241e1a9846b0895 0x2426453846d1151 0x242423984691175) (w 0x17c03480169213 0xa742f882a49217 0x67c1728284853b 0x9a415040e981d2)) (q (w 0xb9617a8652854b 0xbee17d83050421 0xc16032806d002d 0x9fa486c3cd0111) (w 0x1d84384490f85b6 0x1144489c6ed1223 0x24561a9854b06f6 0x1c3c34c872d0a49))) (q (q (w 0x245e26682e48d33 0xa323acc75b0eb1 0x14ba48cc2f30362 0x194a48dc5f10bf6) (w 0x1a5e38686970eca 0x5a48ec61f08b9 0x1d7a48fc0d301c6 0x41400b49218ec2)) (q (w 0x3e4227492381fe 0x1a5c226492588ce 0x119c07c84d3124f 0x116c2f784609253) (w 0x118626b835d08b7 0x3bc495c33d0881 0x9c41378146925b 0x24c633f88d2925f)))) (q (q (q (w 0xc0c10849338cea 0x66c0fc493585f2 0x1c743ad86ae926f 0x24e6073843e8d5f) (w 0x24ee33586751205 0x1d7c49ec7610e35 0x24724a0c4fd127f 0x20e4425842709c6)) (q (w 0x176a4a1c83b0f6a 0x199c48049458a82 0x24ee49d88ff128f 0x1c74383c75b0e0d) (w 0x15fc28a4949886a 0x24f649e87089297 0x1c94391494d8896 0x253e1b0845e8e47))) (q (q (w 0x10f234dc69b0ed1 0x119421a4951866e 0x1aa635480fc886b 0x254e3cb80e70f41) (w 0x11124aac2590421 0x1abc27f4957866e 0x1864463415382a6 0x39c40846af8c2a)) (q (w 0x39c41b49599036 0x1d8439d495b9126 0x20c4073885292bb 0x258630d862e92bf) (w 0x258e42380e71169 0x22e24b2c0e7024d 0x22ca4b3c84b01ce 0x1bfa4b4c84501ce))))) (q (q (q (q (w 0x8041d086c90e32 0x25b60df82a292d7 0x36c4b7c26d04fd 0x25ce06d801692e3) (w 0x18ba1eec3dd0895 0x1a4c36549758b06 0x186431746cb8402 0x25e6213843e92ef)) (q (w 0xa724bdc6210541 0x25fe17f897d837e 0xb924c0c2710541 0x20e24c1c4fb127e) (w 0x254e4a980df01c2 0x9fa4c2c4af087d 0xf041ca498784d2 0x222400b43c18726))) (q (q (w 0xba413f4989900e 0xc2e18582109317 0x26360c0818303f1 0xed23a4c74b0e91) (w 0x1d84394498f893e 0x17bc2fe82a28e53 0x1b2636482009323 0x25144aec95d0ebd)) (q (w 0x19424c9c5bb0caa 0x70c0fd499592ba 0x6540fe49978ae6 0x1c24226499984b2) (w 0x266e38d87098d3e 0x40c00b499d89fa 0x37c095499f821a 0x1ec43dd80169343)))) (q (q (q (w 0x42408681030f77 0x21c449187c09347 0xa8a4d1c9a30fde 0x60c0c287dd0c4e) (w 0x262e134898a934b 0x269e0858101002d 0x25ca4d4c46d08a1 0x12b44ab497381de)) (q (w 0x26ae0bb84fa92af 0x22da4d6c0730251 0x20e24d7c8a308e2 0xc6a4d8c83708e2) (w 0x4aa4d9c2390466 0xf2c2db49b581ba 0x26e624484e6936f 0x26ee0b8816907d2))) (q (q (w 0x17fa4dec33b0a31 0x1d2c38646378c6e 0x112c4dfc7650e1b 0x270e3a586f09383) (w 0x271e1be89c58e3e 0x1d2c36a49c989fa 0x89c2db46d58eca 0x17fa4e5c5150a32)) (q (w 0xb9c10846398c72 0x131c22549cd85aa 0x27462d78514939f 0xb5e16b82eb0421) (w 0x1a42175c93f0ca5 0x9b406646918d26 0x8842f189b68d27 0x66c28b81fd0a32)))))) (q (q (q (q (q (w 0x1da439184f48bc7 0x1c4248bc917099a 0x1b6636c89b78e4a 0x194a06bc0d712dd) (w 0x9bc108496f85da 0x27564a684f893a7 0x8424ebc93d09f1 0x1b6414846358c6a)) (q (w 0x276639286f48db3 0x102c27e46bf8d7e 0x1a34345800293b7 0x18de21686368d17) (w 0x60c0e389d30541 0x274e134827c8d1b 0x1b6a360c69d0d81 0x277614686db8d3a))) (q (q (w 0x8424efc26d002d 0x19f442249e1837a 0x279641f859f13c7 0x279e202855d06f9) (w 0x274a34ec69d0da1 0x271427f46d18342 0x27ae202837893d3 0xe82362c6c50401)) (q (w 0xb4410846fb8df6 0x1cfe3a0873e93db 0x13fc2ee89ef8e42 0x27ce111827e93e3) (w 0x1df2379c7410de5 0x5824fac4050816 0x16c428b49f780fe 0x1a1c342800293f3)))) (q (q (q (w 0x1a1e3a086bc8d0b 0x1a6e388869b0c9d 0x18d235ec6d9089d 0x275c4e746358b36) (w 0xa400b46d9898e 0x275e1a285188e23 0xa424fdc035002d 0x57a34fc69f0da6)) (q (w 0x24f427e46d3826a 0xd14222493d88a2 0x2074263882e93fb 0x10ac13885fe93ff) (w 0x280e30b862e9403 0x2142114a058a52 0x482503c0ad0166 0xf1c2114a0981e2))) (q (q (w 0x24a2505c0b3015a 0x4e40af492985ea 0x2836213845c8273 0xb0616182c10bfd) (w 0x4aa161c0550241 0x182c41c4a0f80ee 0x27b616c89ec9423 0x284e28c83cb0a2d)) (q (w 0xa8250ac4270881 0x26542ec4a17820e 0x286604980b2932b 0x25aa50dc5bb0c9d) (w 0x176a097c12f0262 0x2876327813192ba 0x174250fc74b0ec9 0x582510c40d083e))))) (q (q (q (q (w 0x10bc22f4a238106 0x2622089c6270226 0x23cc4f64a258856 0x1c943974a2785ba) (w 0x1b9e3aa86e68e4b 0x1bd2514c57b0c5d 0x6a413e46f58e4a 0xa8a392c20504d6)) (q (w 0x2622515c04f00a2 0x9fc4e980bb0062 0xfac2e84a2d84d2 0x167c2dd8994945f) (w 0x265634088f90aa2 0xa0422081a51449 0x25ce40389730676 0x18ba512c5070a5d))) (q (q (w 0x1d2c39e4a318ade 0x176639585d91467 0xa8451ac23903a1 0x148a51bc5fd1322) (w 0x10c09445d98bb2 0xa845158a349473 0x28d6087845f0546 0x17662dd859f0bb1)) (q (w 0x38c09580270501 0x28f626982e49477 0x195a51fca3b1245 0x195e395874b0eca) (w 0xbd42698a418a46 0x291630488c49487 0x39c22085110501 0x287e50f872a948f)))) (q (q (q (w 0x1cb2524c70f0895 0x1824470472d8e82 0x238630587be8e83 0x20fa525c60b0fd5) (w 0x43c4d24a4d8c12 0x1b44da49a5946a 0x16e41a78536936b 0x240c26987ce946b)) (q (w 0x9403c4a4f918a 0x4a409282a30086 0x4a4012812494a3 0x185c2b1862e94a7) (w 0x295e06f828494ab 0x4a409280d31215 0x177451986f094b3 0x1bc602e840906fe))) (q (q (w 0x10fc22280c713f5 0x28ce4df844c93f7 0x296e3108301053d 0x297601280270509) (w 0x744008810b14b1 0x18044c44a5f84ce 0x72c48f888d14c3 0x87407180d314be)) (q (w 0x75413489d304fe 0x298e305896294bf 0x18044314a6591fe 0x48453282ad14cf) (w 0x297c0e6804d0086 0x26cc18d86790d02 0x247a52fc27703aa 0x22345138863038a))))))) (q (q (q (q (q (q (w 0x299416e82ad0c02 0x23c2534c2dd04ee 0x29a452f4a6b8c02 0xca41d8863894d3) (w 0x181445b4639864e 0x29be51d89a694db 0xa6c134820b0c72 0x27b44408a6e8537)) (q (w 0x9a416882dd0536 0x110214dc1250cde 0x1c462fe826d0e22 0xb74156829b14cd) (w 0x22c05880788537 0x6a4253850312e6 0x1c441408a3b13f6 0x230a388c12b1112))) (q (q (w 0x28fc4cf87cd147a 0x27ee444827b004e 0x1c4451fc60b1169 0xb7447f82d903aa) (w 0x8cc0268a7185b6 0x49447889ed0476 0xa6e52f8a690536 0x48413480430399)) (q (w 0x182c47f4a5f84fe 0x19e44ca88fe94d3 0x265647381a111ba 0x297c539ca39123d) (w 0x23c44f6888903aa 0x1340e64a758472 0x299a14ac239052a 0x18144af4a678cf2)))) (q (q (q (w 0x9dc42e89ed14be 0x29de0ea82950472 0x22b253cc88114e5 0x264a53dc8b30b76) (w 0x1e3452788a30812 0x264e48188fb11d2 0x297c53c863914e5 0xbdc14b8679062a)) (q (w 0xab453b82690602 0xa6c11c829514ea 0x19e4522429583aa 0x27b44e981a1117a) (w 0x22fc17b82fd0422 0xa6e30088c4852f 0x8444f6899513a5 0xbf417b82ed11e2))) (q (q (w 0x23c4156885c932b 0x134c5198a3c948b 0x1142994a4f81f2 0x43c43889a694bf) (w 0xa8c313829694e7 0xa5e1348a73053a 0xbfc17686811325 0x296418286010cf2)) (q (w 0x4940698129088e 0x29ce302886c9327 0x189409280e71326 0x28ec14b8a5b0546) (w 0x220431c429784d2 0x19e414b89a70532 0x9a451d8a5b05ee 0xa660738440852f))))) (q (q (q (q (w 0x269c2f7832314e6 0x28ec14b829d053e 0xab447f429784d2 0x18e633f867910c6) (w 0x29c24c9c27714c5 0x29c609580410632 0x277e13f8a5d13bd 0xfc420684bb0a09)) (q (w 0x27c4b983a3075a 0xc1403980c501fe 0x146225dc0411112 0x14dc4c4858b0052) (w 0xa042f885fb04da 0x144414c88b48a0b 0x239c28385310c16 0x1d8435d81e3036a))) (q (q (w 0x27ec00b875f018e 0x12ec2828189034a 0x277c4f68a710486 0x264c09580550082) (w 0x2224340863b03aa 0x78e337890110c2 0x37c4d0804113bd 0x1a404f450585b6)) (q (w 0xfb41b7899f0212 0x4ac4ef8a710976 0x14140f1804f123e 0x222431d8a45052a) (w 0x182446e41e38cfe 0x78e33f81e30ebf 0x9dc0f18a630249 0x50424741e38cfe)))) (q (q (q (w 0x103451083b50412 0x17ac2f785010a06 0x14cc29883950782 0x34c48f8923009e) (w 0x4a44d0812b01c6 0x12ec53843c18cde 0x9b409289df121e 0xf040328305123e)) (q (w 0x239c46e8507052a 0x15742a285511142 0x222447c81e30a72 0x1a0431d867f148a) (w 0x17ec13e41e38c02 0xa0225dc5170783 0x109c14c45018bf6 0x1a4634880029247))) (q (q (w 0xdfa26ac4d508b5 0x78c31c497380ba 0x9a4537812483c7 0x18944ca89008c73) (w 0x10c5288a5b053a 0x269c0948a59060a 0x75407180d3123e 0x222431c888904d2)) (q (w 0xa5a182c1e30cfe 0x78e0f1867f052a 0x23fa14ac6010609 0x19fc14a81e30cf2) (w 0xa560e582a283c7 0xa5e48f890b0255 0xc1652c810b0202 0x222447c824d0f16)))))) (q (q (q (q (q (w 0x18e60f1867f0d02 0x1e3a48fc60111e5 0x18e24c9c8fd049a 0xc143c646398c02) (w 0x18e444688fb049a 0xc160f186790d02 0x1e2a31cc6051161 0x16ec5214995849a)) (q (w 0x23e452c8994933f 0x24a43e649959112 0x4340818296934f 0x25c1e4898e852f) (w 0x22d43888441087e 0xb644f687cd1252 0x277c07f80c71142 0x4ac020890b00e6))) (q (q (w 0x19bc480850511e2 0x19fc44482971186 0x2654126878b14ca 0x19e4340886111f2) (w 0x91c13b81d50cfe 0x299a0f1c30503c6 0x78e18281e3055a 0xa0214bc30f0615)) (q (w 0x8f414f4305834a 0xa9411c82a28617 0x18cc108823984d2 0x1894152430f8bd6) (w 0x1c464f982808a0b 0x222600380050239 0xa92485c2bb0bfd 0xd4c2924929852e)))) (q (q (q (w 0x24a63108928931f 0xa04220833b0351 0x1dfc12688b2932b 0x107c2b5839493bf) (w 0x10c02480ac93e7 0x27ee026829e8093 0xd4c2dd86570a4d 0x290e3a5872a9443)) (q (w 0xb740738a4b1015 0x6040c2827d0502 0x180442441e383c6 0xabc0f186791497) (w 0xb84169821094a3 0x296e309884694b3 0x23fa531c5070a59 0x184c45a4a678c1a))) (q (q (w 0x29c62dc853694df 0x211c539c67914cd 0x11020f1ca5103c6 0x29d60958a518052) (w 0x29de12684091439 0x78a53cc2ff0539 0xab441841e38cfe 0xaa44304a7d908e)) (q (w 0x212253eca7d055e 0x1d943284a7f8c16 0x27ca395c72b0e96 0x156c44f474b86ca) (w 0x17cc28d49f38abe 0x228c19788de9503 0x9a4136811c9507 0xb411281a8950b))))) (q (q (q (q (w 0x2436017890c950f 0x74a543c181150d 0x60c0e741d38306 0x9d60c28274839f) (w 0x173a1b9c32506e5 0xc941b845cf8b2e 0x1426194850886e3 0x10c21b7c32506dd)) (q (w 0xc8c1a64431864e 0xd1e1918346869b 0xd2a1a4c3230691 0x60c0e6434b8646) (w 0x7460c181d0839b 0x16d22e8c5970ba1 0x16542db45b58b2a 0x16ce2ca85b28b6f))) (q (q (w 0x69a0d4c1810351 0x6040d541a78302 0x6b60c081ac8357 0x28ba544c61b0549) (w 0x37c4874a2f8b2e 0x169e2c885a6921f 0x6da545c5f104fd 0xc7c19a41b782fe)) (q (w 0xcce18f8332866b 0xd621adc32106b5 0x164c2e043598642 0x64e0be81928b83) (w 0x265a08ac11512fd 0x186c50b497f80ce 0x285e30b8a30932f 0x1a3229fc53f131d)))) (q (q (q (w 0x834392468d8c4a 0x176629d85d8841b 0xf72392c5ef146d 0x93437843dd89a2) (w 0x28862a18a208de3 0xa4d2c2871349 0x1a24001468f8d1e 0x8634a80208007)) (q (w 0x80205cc6a50171 0x1b1c10046898d86 0xad636e82b48403 0xe8234ac6f70741) (w 0x1bf41d046a58df2 0x1b1e37f83a08d87 0xf7a1d0c7010741 0x1c5423e43df8e06))) (q (q (w 0xf7e3b083de88fb 0x2e2010c75b0041 0x1d6c15a40b98eb6 0x1ac637186b0856b) (w 0x1a9a351c6e30d45 0x1d4c34a46a78ea6 0xe3aa80028d2b 0x1a92344c7550d11)) (q (w 0x1d1435b46a58eaa 0x1b763a286e88d6f 0x1b0a100c7370401 0x1c6434746c38e6e) (w 0x1b1e38c86c68d1f 0x5a350c6e10d41 0xeac00b46e19102 0xc9e19380168757)))))))) (q (q (q (q (q (q (q (w 0x5a191c323002d 0xc7400b46e38fbe 0xc961928016863b 0x5a194c329002d) (w 0xec400b43a5874a 0x1ba640b80168763 0x5a37bc879002d 0x21b400b46f990d2)) (q (w 0x1bfe44680168dfb 0x5a380c891002d 0x21c400b4703910a 0x1c6642780168e2b) (w 0x5a39bc87d002d 0x20d400b474590ea 0x1d563bd80168ea7 0xed200bc79d002d))) (q (q (w 0x1f8c1da4015802a 0x2e00583b48eb7 0x1d6a008c0110769 0x1ffc37043b58ffe) (w 0x14260c385088dc3 0xc72371c17b0dc5 0x61c194431d8fc2 0x1ba63ea86e88653)) (q (w 0x1be237bc7f70ded 0x1fac37e46f98fce 0x1bfe40586fe8dfb 0x1c0a380c80f0e01) (w 0x1fbc38a47039006 0x1c663ee87188e2b 0x1d1239bc7fb0e6d 0x1f643a947458fe6)))) (q (q (q (w 0x1d563b887548ea7 0xa7200bc793002d 0x1574378468d8d1a 0x178e2be85e28de3) (w 0x6a23adc6271349 0x1d861408711004e 0x2c00880151311 0x404191477191e2)) (q (w 0x4044c4477b8216 0x1894299479d8216 0xa3a3f1c1c10fbf 0x8740d647f78db6) (w 0x70c2b9897f03f2 0x35407286e8835b 0x181430188aa843b 0x20dc1a98840902f))) (q (q (w 0x21142dd8840906b 0x21142a6883e909f 0x21642a6885e90d3 0x15342ac889890db) (w 0x22ac2a9889290e3 0x14f42a688e490eb 0x26440df832690f3 0x24e42158322837f)) (q (w 0x181c41f487d888a 0x154c41f48818c06 0x4043744885906e 0x4043a9488d8216) (w 0x12415148918216 0x117a024c6270236 0x1a84046489981e2 0x8d411f80ac811b))))) (q (q (q (q (w 0x1a86018827c846b 0x582106c20d04d6 0xdfa4bfc285150e 0x27a41bf49a5880a) (w 0x9ac106827e93d3 0x96c1298210841b 0x28de26186529463 0x79a546c5f70c95)) (q (w 0x5f40f04a8f8516 0x28c43c54a9182fe 0x28c2549c80711e2 0x2a563bb885d0fba) (w 0x1cc636387310b4d 0xa8254bc93f09f1 0x9a408c8a9985fe 0x21843e68a9b8c4e))) (q (q (w 0x156c2a888dc953b 0x2a8626184f8953f 0x2a8e43283070f6d 0x2a8c17f83010fa1) (w 0x2a9626c87709547 0x2a82553c05503d1 0x96c0454aa18926 0x2aae1e6808a9553)) (q (w 0x1492556c0350691 0x133432a4aaf836a 0xd7c1c74ab185ea 0x12bc076843e9567) (w 0x2ade2558950956b 0x1dc255cc0ef087d 0x193a55dc4e109b6 0x6cc1484abd8b7a)))) (q (q (q (w 0x2c0088700957f 0x16ec2904ac191ee 0xbc617886529587 0x116a562c9210ca5) (w 0x45c4c44ac789c2 0xd8422c41118222 0xb6c3d54ac98c46 0xb744c34acb85ba)) (q (w 0xfe61fc86fa959b 0x217a567c2dd13a5 0x220a568c8630cee 0x2b564458ad38cee) (w 0x193a56bc35b06f9 0x19dc47e4ad98b26 0x19b44814adb8cce 0x14b256dcadb11f6))) (q (q (w 0xf6c3274add86c2 0xc8a1edc4cb09fa 0x4437b4adf806a 0x253a570c00b002a) (w 0x189c1524ae3884e 0x2b9e4ec874e95cb 0x289e16e880b144d 0x12e256fc18115bd)) (q (w 0x1d32574c4410792 0x55c0584aeb8e5a 0x25420a80b082af 0x1db4257878c95db) (w 0x2bc600a832495df 0x14ba579c6dd0df5 0x1c5257ac5c7038e 0x22fc00a800b0022)))))) (q (q (q (q (q (w 0x27164e2837e95ef 0x1c444ca4af989fa 0x2bee496826d01b6 0x189c1b1811b08bd) (w 0x271e4e384fe95fb 0x129625884a50ee1 0x4460888abb08b5 0xe52258c4271591)) (q (w 0x1dc2564c56b06c2 0xd2257fc40f0832 0x2c0621f84410792 0x194a581c00701b6) (w 0x13344814a97952e 0x130c37d4b058f9e 0x5456044c38996 0xd3c44c4ac191ee))) (q (q (w 0x223c27187b89133 0x2c262038af8960f 0x2c2e0c2818104f9 0x13d2586c5f70501) (w 0xb6c58549c5938a 0xd8c57847938f26 0x443814af186ba 0x13ea587c8ed002a)) (q (w 0x109c4964b1193de 0x14b411e81cc9627 0xf8c1ca4b158a66 0x14262cc8508872b) (w 0x110232cc6590bfd 0x1a8413f40db81b6 0x2c5e21783268d43 0x24fe27c893f0c9d)))) (q (q (q (w 0x273258cc34d071d 0xde44334b1b8472 0x2c258ec321063e 0xa7a58fc0b30046) (w 0x28142974b218372 0xfac1b84a058a5a 0x2c9606181489647 0x12da593c40509e9)) (q (w 0x1d3a25bc4bd074e 0x39c13f44bd8e46 0x2cae19d81a89653 0x2062596c0f90899) (w 0xb7413f4b2f80e6 0x2cc011808a9663 0x1cc0954b338162 0xf440ac808a966b))) (q (q (w 0x2bc059821f0056 0x56630188208057 0x1b410fc0e30255 0x2ce6300882c966f) (w 0x20aa59dc6051035 0x4143744b3d8c02 0x11410e4b3f81fe 0x109c092812908be)) (q (w 0x4aa5a0c627021e 0x189414a4b438ec2 0xd4c3868452968b 0x295451e88230eca) (w 0x1ecc3b0881d09a6 0x1ba407f80c50206 0x49251ec04101e2 0x18244104b47821e))))) (q (q (q (q (w 0x1d9452185209693 0x2d36302882a9697 0xdc25a7c60d12b1 0x10c52f4b51808a) (w 0x19e459e882c94bf 0x2d5601486e896a7 0x112a5a9c67f16a5 0x19d44164b579222)) (q (w 0x2d6e415860d16b3 0xd4c4e44b5d8556 0x5dc20389ff1046 0x1dcc23586210c4a) (w 0x10c02f88190546 0x2074094805500ca 0x8740728b41111a 0x19525afc0e10f2a))) (q (q (w 0xd4c490882314e2 0x11ac27e89c90e36 0xc0441749c9898e 0xbb40bb84071392) (w 0x11440c829d0ee6 0x154032804300be 0x207409485f10bf6 0x204c5a0888d16be)) (q (w 0x3945a9881f16ba 0x27260708795043a 0x189452f4a718a72 0x154c41188210a0e) (w 0x25844154a5f8a8e 0x19440c89c914be 0x2d74409888d0252 0x2726072821d14e2)))) (q (q (q (w 0x5d4248899b09ed 0x1dcc22284c9080e 0xa43d9846d1032 0x41c40e806d00d2) (w 0xaac4098b41111a 0x3c40958b53103e 0x13de5ad89c9024a 0xa8c446c043024d)) (q (w 0x266e4cd84f89393 0x4aa25ec4bd09f9 0x24444834a5f80d2 0x43c4c8845e94e3) (w 0x2d6e02286e89683 0x248422682890ca5 0x102c2ee4b5d9222 0x2d86032832696bf))) (q (q (w 0x13de27b86131035 0x11745b1c3e906e1 0x2d9630c842f08be 0x3fc08280690dd1) (w 0x4a25b3c1250256 0x2dae02f8b69820a 0x1ba25b6c5bb0ca9 0x2dac5b380e301a6)) (q (w 0x176c4f784fe96df 0x1ecc5b7877296e3 0x4a25b7c17302ee 0x2dd602f8b73821a) (w 0x20ac5ac860b1035 0x17c45984b3b9676 0x13dc4088b3b01ce 0xd24032812a9663))))))) (q (q (q (q (q (q (w 0x27fc5ae4b77806a 0x154093810d103a 0x156427f89e90e36 0x19dc4178829080a) (w 0x18bc41584770cce 0x2ddc19d85111032 0x1244255879516de 0x2ad4409832b15be)) (q (w 0x9b413482991272 0x207c13f82850bfa 0x204459d80e716a6 0x204416e8b3109ee) (w 0x14440d44ab589ee 0x4140924b31806a 0x1bb45ab84c90f66 0x207c235835306f2))) (q (q (w 0xa6419580e716a6 0x2dbe27b88111676 0x43422f8045024d 0x1ba45b7881d16ef) (w 0x208c414826d080a 0x29542ba88190502 0x207c19d83450a22 0x18bc29c80e716a6)) (q (w 0x2cec27b88110532 0x2dbe086812696a7 0x28ec09580410dd1 0x39c2fe842b024a) (w 0x2dee55a8b3896f3 0x2df609280410255 0x2d225bfc0290255 0x2de45bd882b16a6)))) (q (q (q (w 0x20b427b88111676 0x28f40954b53956a 0x1854409882f024a 0x1c444ca88190c36) (w 0x1f5414c8281006a 0x2cf42f785f101ce 0x13dc4088b3b16a6 0x2caa27bcab5105a)) (q (w 0xfdc1c84995867a 0xcca51ec32b0723 0x6a2199c6850dca 0x2d4e1408b2b8e22) (w 0x192a5bcc5b10c95 0x181c4084b7b8442 0x16b40d085169703 0x2e165ae871a9707))) (q (q (w 0x20a25c3c1731335 0x1a40904b898ab2 0x9041854b8b81ba 0x2e36213845e8617) (w 0x9a430d89fb1511 0x2e3e1a9845093f7 0x28125c8c04d03a1 0x2e4e30b85630a0e)) (q (w 0x16f41a883dd07bd 0x25742eb43dd9222 0x10f21efc5bb1436 0x28c418d495d884e) (w 0x2e5e19d843c972b 0xa325ccc11b1719 0xcc21f4b9b82fe 0x182c4454b9d887a))))) (q (q (q (q (w 0x9fc1368ade973f 0x2e8e2218ba1850a 0x20525d2c0bd0639 0x15a42c0887b155e) (w 0x14e41bc84051106 0x1cb4379831f0642 0x2e9e305886a8b03 0x2e925d4c66b111d)) (q (w 0x1214245843f173a 0x2eb62dc8b929757 0x182c5d7c6751115 0x2e925d5cbab10d6) (w 0x5d44ed4ba581ca 0xc740d285b49763 0x9fc142826d044e 0x34c071831c9767))) (q (q (w 0xb7432586771766 0x12341d386071066 0x1236300888b090a 0x3e45c3c4c9170d) (w 0x2ed606181249767 0x221a5dbc6011115 0x18144354bb98c0e 0x2eac24688869777)) (q (w 0xc842ac89ea891b 0x66c1424bab863e 0x2b763118adc977b 0x2efe00a800b0639) (w 0x2f0615c82db028d 0x6945e1c60310ed 0x2e9418e8bc1050a 0x9fc16e8bb6978b)))) (q (q (q (w 0x3265d28bc50192 0x117a4f4c40713d1 0x89c0d34bc58c46 0x253e311894e978f) (w 0x20ca5e4c321155d 0x1814303886b0192 0x2b9c31540c9891a 0x2f2e289844295cf)) (q (w 0x192a5e6c33b0881 0x3ac18e4bcf895e 0x16bc3254bd1817a 0x2f56309886a97a7) (w 0x3245ebc675110d 0x11741f4845e97b3 0x2f76190844e97b7 0x4825efc61908b9))) (q (q (w 0xf242204be180e2 0x109c574897897c7 0x2f8e5f1843e97cb 0x17a2574cae9087d) (w 0x5dc4f445e98b8e 0x1a4433877908d6 0x14e4095805500da 0x32c193831f0c5e)) (q (w 0x2f94574886f0bde 0x1f843cd849b174a 0x20ca3bcc8731116 0x222c2fe890f0c1a) (w 0xc745e88a7517b2 0x3244438bd90ef2 0x1de45e88bb5091a 0x2f640648887091a)))))) (q (q (q (q (q (w 0x1de62a58bc8891b 0x2f64445848d174d 0x1e6e0788128891b 0x286a4f4c60910ed) (w 0x2d2e19085bb1696 0x3245d2c67f110d 0x129c22240c9891a 0x1164027845c891b)) (q (w 0x2e9e5d3888a976b 0x2c1c2ba8b4b1105 0x50c16081630a12 0x445f180e1028e) (w 0x12241b6836910f6 0x109c5da845f097e 0x3443f810d174e 0xb0629c86190192))) (q (q (w 0xc7c190847113d5 0xda61b4845a863f 0x19d41604117822e 0x18642138bb48583) (w 0x195e32b85208a13 0x1462160c2c112ed 0x160452449eb868e 0xc842b7886708d6)) (q (w 0x185c263862f0b03 0x2c1e33f88729493 0x2134335888f1492 0x2d2a524c2c110de) (w 0x15ec4f44ba789a6 0xcec28a4bb59116 0x2f660328b6897a3 0x26fc5f2c4c71435)))) (q (q (q (w 0x220c335888f139e 0x114a4dfc3210cfa 0x2f943b2870d0f36 0x220a229c4c70642) (w 0x223c2298be78cfa 0x1942c1862f0c2a 0x18564df846b10ce 0x15145f28a1f1791)) (q (w 0x20545d4867d1106 0x292443d8b070c2a 0x32442682c110de 0x1804333888a8583) (w 0x26fe03181fa8c2b 0x1bcc5d5860115a9 0x185444789cf0e1e 0x2926236832110ce))) (q (q (w 0x19c5b482e50f71 0x1da426382ad09ee 0x11b419089cf136e 0x70c033893696d3) (w 0x16ec2ad887b102a 0x193c56a88771066 0x180430186070a72 0x1d1c3b48b690c56)) (q (w 0x131c4e78911136e 0x223a49bc46d0642 0x185652489370c2a 0x11142fe864704fd) (w 0x185406449378532 0x185642682c1110e 0x21ac524c33b1429 0x2da6301860510ee))))) (q (q (q (q (w 0x2b9e5d5855915cd 0x2ada5d4c4e10021 0x3844c24bab884e 0x2ea40a14985884e) (w 0xd8c5d5845b0912 0x18c4b24143801a 0xab41558ab51066 0x26140a1886715ce)) (q (w 0x18ec56a860510d6 0x4920a1c10d10fe 0x24d418d4ab581ce 0x221c0a18bb69753) (w 0x43455a414390de 0x2f9630388329757 0x50c239886b1756 0x32430a886f110e))) (q (q (w 0x221a064c84d0582 0x18c09041438c0a 0x21dc16e8bbc8c2b 0x2eae30086031116) (w 0x21ca5f4c3650725 0x2eea064c0c90cf2 0x3245db4beb81ce 0x1112064c2c1110e)) (q (w 0x2fb607382c18676 0x34c136842f0199 0x10ac21f40cd8206 0x21fc0088bbe97df) (w 0xda60868368977f 0x2eda5f8c42b1799 0x1de443d4bf38cf2 0x2fd611585b68ef3)))) (q (q (q (w 0x18ba5fbc0d50639 0x18444194bf98ae2 0x2ff64f4888a97f7 0x21aa5d2cbf31749) (w 0x2d2c43d4bf38c1e 0x131c42685390b02 0x2e94439866b111e 0x205403b84528b03)) (q (w 0x2d2c2a1854510ce 0x1604317861710f6 0x21cc335888f098e 0x244c58e4453974a) (w 0x11ac48385430b03 0x2052489c867080a 0x2ff42be85630ef2 0x14e458e86ed0e52))) (q (q (w 0x1864426862f10ce 0x1de631d845310de 0x2ed4229897710dd 0x1de631d877917ff) (w 0x1de42028bff10cd 0x1de65d288730c76 0x14825ffc42f129d 0x16ec2a18b1d0dea)) (q (w 0x1952290c8670642 0x1de45d746f59282 0x25060728bf68ef3 0x19d458ec60d1115) (w 0x18bc33a8bb4975f 0x114c4378619176b 0x2e843238bfc9803 0x39c1e48349000a))))))))) (q (q (q (q (q (q (q (q (w 0x21ac21389390532 0x21cc600886708e2 0x1de4229886f174a 0xc725fecbaf1066) (w 0x39c066834516ee 0x11c443584270532 0x18645d288730192 0x20cc3bc845310de)) (q (w 0x219a064cbfd175e 0x21bc30c80c9176a 0x2d2064cbe708a6 0x221a229c41d010a) (w 0x2dde06487798c06 0x21dc19d892317c9 0x21cc573886716ee 0x2ebe0648887174a))) (q (q (w 0x15dc5dac33b0719 0x2f225f3c35d081e 0x205443d87470e52 0x14e42bc85610c56) (w 0x2f260648887109a 0x2f0a569cbaf15a5 0x2ebe06488871792 0x24444e78665111d)) (q (w 0x21cc190862b0e8e 0x19960648887174a 0x141c28b819b17c9 0x157c2a3881510f6) (w 0x2ddc43b85a90cca 0x220c5d780c9110e 0x9c5fb8bcc8ccb 0xe341cb85f906be)))) (q (q (q (w 0x2f2619d85150a3a 0x219c5e1840f0b52 0x221c4418baf0cca 0x199c44746658192) (w 0x2ebe3a38911139e 0x2f34013806517ed 0x14741f085f90726 0x190c19d8bc90a2a)) (q (w 0x2b9c4338b7710ee 0x2efc569886f0cca 0x2e9443984ab0942 0x18aa332c0c9110e) (w 0x21bc3328539175e 0x2e94439832115a6 0x2eaa332c0c9110e 0xaac40a883301ce))) (q (q (w 0x3244438665055a 0x2da44434665909a 0xe3a569c86f0192 0x43422d806507c6) (w 0x35421d83ab16d3 0x21bc569835d01ca 0x199423b846d10ce 0x1f8425084ab177e)) (q (w 0x3244438ba510e6 0x19960648887176e 0x2eea569c37108b1 0x199606488870cca) (w 0x221a5bbc0df02bd 0x2ee25d7c0c9176e 0x2b9c4334bb78192 0x21dc4358ad517da))))) (q (q (q (q (w 0x2edc41986030c0a 0x11b45d7863b0cca 0x3244438ba510e6 0xaac5f5883295ab) (w 0x2eac0648887109a 0xab415588151066 0x324443884d15aa 0x21360738978902b)) (q (w 0x20ca56ac33b12b9 0x1814303886b109a 0x21bc33280c9110e 0x10b422e40c9902a) (w 0x20562fc85148ccb 0x2b9e28c8bc70a29 0x3545f84ba58bf2 0x2ebe03281289757))) (q (q (w 0x192440a4bb78216 0x39c13f8299088a 0x222c435883304d2 0x32430086050c0e) (w 0x19244b088868c93 0x131c48946498192 0x19cc3318873111e 0x272608589c8902b)) (q (w 0x19a443984c91225 0x41c3dc8ba7111e 0x109c43789c90e4a 0x186c3f084410bfa) (w 0xa8a334c87b0192 0x11409447b99472 0x42c30d8b991227 0x21bc40a8b1c974f)))) (q (q (q (w 0x39c18e8833174e 0x14e433480d501ca 0x2e7a334c87b0192 0x244c1b84815902a) (w 0x43c22f845d07d2 0x16ec32b4b1d8192 0xbb432e84bf111e 0x17f451582a108b6)) (q (w 0x21bc0878b1d0e4a 0x21ec334886b102a 0x15f452a857b1106 0x1f84190861b0aea) (w 0x195e32485390192 0xa6409380650e49 0x1f84303883301ce 0xc145f2465d8192))) (q (q (w 0xc740728bcd0bfa 0x3245d5865d0216 0x221c32485650afe 0x195c4438bbb0cae) (w 0x10ac03581be8cbb 0x3243f08441024e 0x19a40738be48cd3 0x9fa334c60510d6)) (q (w 0x20cc13480e71636 0x189430086071116 0x181443586690b16 0x32443f87e10ba6) (w 0x10c3924669910e 0x39c14c81271322 0x21ac5f280c90fc2 0x220c2bc85610c0a)))))) (q (q (q (q (q (w 0x221c32e86490cd2 0x9a418246498cae 0x181c435883301ca 0x40418e80c90c0a) (w 0x221c06486490216 0x14e431746498cae 0x131c29c8b4a8caf 0x186c317866b111e)) (q (w 0x1604225465d8192 0x15bc433846b080a 0x223c263865d10f6 0x186c31785390cd6) (w 0x21dc3bc80c90642 0x182444545818c92 0x220c30188870ce2 0x160632488770b02))) (q (q (w 0x19762c08a1510dd 0x117c32e89131281 0x3240878627084e 0x21da2c0c58110de) (w 0x19a6324865d97e6 0x19a2290c4050a41 0xa822c0cb070b02 0x12a421e46698bfa)) (q (w 0x2c1e07382809227 0x192443b85810ef1 0xd43bd81248b03 0x16043f080e7160e) (w 0x49a324c0c904d2 0x49a3bcc0290066 0xc7408980d30706 0x219c0878bb70ef2)))) (q (q (q (w 0x21ac234847510de 0x19262c080c90c92 0x2f5258dcb470191 0x19244198b1b1282) (w 0x20ce08781288c93 0x1145a04b1b8192 0x2c6c5a0c6270086 0x322324c0c90c92)) (q (w 0x25040924b1b976e 0x21ac19e877b1636 0x21bc237846910ce 0x160406487e10c92) (w 0x2c6e1d384ec8c93 0x186c08983810c5d 0x2d2c5db831c9697 0x221c2c0810f0ef2))) (q (q (w 0x2fea18ec0c90c92 0x21dc3bd812701ce 0x18bc19d833d0716 0xc74437846510d6) (w 0x221c30d85810fc2 0xc7643980c90c92 0x21ac4a08b410251 0x21bc064810f08e2)) (q (w 0x21cc18e886708d6 0x2f8c23f8bbe8ef7 0x117c1f4877b12f2 0x21ac087842708ba) (w 0x219c235847110de 0x221c30d8873063a 0x221c33f80c90c92 0x1484439431d8c92))))) (q (q (q (q (w 0x19ac43d867f111e 0xcec433831d14aa 0x180444345218b02 0x14864f485210c93) (w 0x18ba3bdc6271419 0x21dc324861b0aea 0x32429088830c12 0x19260738acc8a43)) (q (w 0x324290888b17ca 0x1486290888b17ae 0x220a18ec31d17b9 0x18bc43d8575102a) (w 0x16043bc834b14aa 0x32430d852110d6 0x222c3388882902b 0x205218fc60b063e))) (q (q (w 0x21aa18ec31d01e2 0x2e7a18fc521063e 0x1bcc18f88730ce6 0x1484435831d0e1e) (w 0x28e4392431d90ce 0x18bc2be8b1d1322 0x43c3bc834b14aa 0x16043f0831d10de)) (q (w 0xc76064861b0a42 0x28a218fc5210cb9 0x32418f834b8c36 0x32430d8657063a) (w 0x66c0698280863b 0x21ac18e8142863f 0x8940d341438a42 0x4ee09d82c4863b)))) (q (q (q (w 0x4400580150df9 0x38c37e45219162 0xdb458b458181a6 0x195e311845b08ba) (w 0x9f211bc2370ba1 0x255232ec19b04d6 0x189414f4779849e 0x14c4311836e8fc3)) (q (w 0x188c57148158a5e 0x1f8e28387e290cf 0x42435c2bd028d 0x2392437c40d082e) (w 0x2c3a439c5470ab2 0x5aa43bc8ed0016 0x5d427e416b90d6 0x159c3f1486b880e))) (q (q (w 0x21ee25389508fc7 0x1adc07d8abf0325 0x64e36486c50d1e 0xc121ecc3d906b1) (w 0xbf459046b781c6 0x222e30487f49107 0x222a447c17f131d 0x223c3fc89418ac6)) (q (w 0x265a4aac72912a3 0x194426687af05da 0x148c39687671436 0x222a328c17f0b76) (w 0x194440087af8aea 0x19d440482690a72 0x20343fc867f0fe2 0x194630d862f0cd6))))))) (q (q (q (q (q (q (w 0x2024328894112c1 0x16ec29146518cea 0x258630088049283 0x46c4b6498f8ca2) (w 0x1944302880492db 0x27a632487e88ca3 0x27a2506c6030fe9 0x19464c788090ca2)) (q (w 0xa7a4c7c1c71449 0x27a631281c705fa 0x148a512c4a91099 0xa02571c6d70e5a) (w 0x66c4de4b0f8bfa 0x1de40de81f6962f 0x1fe40cd865d0422 0x20042ad85410fa6))) (q (q (w 0x1ff40bd85a90b62 0x27e20bdc53905ba 0x39c5de47fd8342 0x180c3f487f5163b) (w 0x1f6c15687d30c0a 0x2f345064b218ca2 0x1fa43f280e7084e 0x11b423984770fda)) (q (w 0x66c2bf84ba941b 0x2d2e0bb89da8977 0x2a4654882470635 0xbb45488b1d0fa5) (w 0x1d4436d86c11736 0x2c843f487f50c56 0x19d440286050c06 0x2a4632887db05ba)))) (q (q (q (w 0x12ea58eca430a45 0x1f4c3f287f502f6 0x20142ad85590a9a 0xb7433b86751002) (w 0x2c5c3fa417b9522 0x201225dc7e90fca 0x19e43f88675141a 0xf2c1a3417b82f6)) (q (w 0x5ec30588088797 0x142425f8a1a941b 0x9b439686e30ece 0xa64523852316fe) (w 0x158c3fc85bb01ce 0x28343f484271116 0x2024335880d02fe 0x2004317853902f6))) (q (q (w 0x222a371c6190cfa 0x1d9e0bd88090af6 0x14e436b872d12a1 0x5fc3cd82908fd3) (w 0x1aea328c6510fb6 0x194402a81e512aa 0x20240be817f0fd2 0x14e437187ed02f6)) (q (w 0x20220bec7670fca 0x279a328c17b0f5e 0x223c1a9872f13b2 0x39c09547af88d6) (w 0x5ec30488088fb7 0x2546335880c8fd3 0x1cec2ed89558b76 0x223c3d7872903ba))))) (q (q (q (q (w 0x1fa43fa85630ff2 0x5f43288801080a 0x19fc3f886e30fda 0x5f63b387e50a72) (w 0x5f43e9857d1115 0x25020bec17b1012 0x280c3fc417f82fe 0x290c335880d02fe)) (q (w 0x193a0bfc17d0eca 0x5fc4a881dd898e 0x1b8c3f6867f0fe2 0x222a328c95502ff) (w 0x16e432887f91726 0x5fe0bd880902fe 0x1f4a328c17d0c5d 0x150c29d860b0976))) (q (q (w 0x17b430b87f90a8a 0x5f40bd88090ca2 0x19f4400417d82fe 0x39c507417d82fa) (w 0x12ee2158afa82ff 0x2582328c2d10cb9 0x5ee0bd880902fa 0x5f60bd860d0fad)) (q (w 0xf4e1e9822d0b69 0x5f60be86751011 0x28622dac5f50885 0xee424e425184a2) (w 0x1d9e312898e8dc7 0xa743d7c0f10899 0x20123e9c4c708da 0x5ec3eb817d0c0e)))) (q (q (q (w 0x5f6035812a82f7 0x7923ebc10317fd 0xc044bd47e580aa 0x1fb62138bde8fd3) (w 0x28122c0c0e70b01 0x189c5cc47f18c2e 0x1fe6313896c8feb 0x12ea400c2db16ed)) (q (w 0x345b244bb8026 0x6b600281ac900b 0x1cc2404c0e710f9 0xcc5bf47318b22) (w 0xf7626883dc901b 0x134627583ad09dd 0x13ae29885ed0a69 0x2c0a18fc26d063d))) (q (q (w 0x19c0d644ef8856 0xf761fd83dc835b 0xcca1e9c3d302c1 0x14441a4433382f6) (w 0x18c19343fb806a 0x6042fe80270ec2 0x14d65ab87468a63 0x17fa43ec8d915c1)) (q (w 0x1c02445c6310c42 0x113a447c10d0206 0x3d4148444f86a6 0x25460718a5e9283) (w 0x255608180d30249 0x25860738b2b160d 0x23624b6c0e702f9 0x12e4221498f8c12)))))) (q (q (q (q (q (w 0x28161d283b10646 0x231a506c60911e5 0x1f4250cc4cd0992 0x1f0650c87c1098e) (w 0x21c446d8553113d 0x21c65358a268aa7 0x60407385311409 0x28662e486608a63)) (q (w 0x2322523c60311e1 0x134c2264a5f8c06 0x6ec0fa4a9181f2 0x2b8618f84ee8377) (w 0xd2257dc60111a1 0x17f45f18441141e 0x2c0e0738bbd04fe 0x39c0f9c1f30255))) (q (q (w 0x7ec4df8530962f 0x66c16d82dd12da 0x7c60f8812a8a63 0x7ec298807709dd) (w 0x7c607381f10336 0x2c5c0f881eb0255 0x7c64b68b0301ce 0x18c3bc81bb0421)) (q (w 0x9b45748a050766 0x7c414081850bfa 0xb6416e82d105b6 0x6ee4b680e71606) (w 0x7c63b781770f21 0x7c40b981750ed9 0x2274518877c83e3 0x2252298c4050816)))) (q (q (q (w 0x227a4b6c46d08ee 0x1d524dfc40b080e 0x1e1c008800b002a 0x176c10b8730940b) (w 0x11422d42178bae 0x4c432a4b038082 0x140308b188263 0x2c5e267864e80c3)) (q (w 0x18aa58cc6eb06b1 0xee427c4b218ab2 0x5ec09743b989fa 0x1a160bd8684825f) (w 0x1a42001c17b0005 0x5ec345469182f6 0x1a3e0bd868e8d17 0x1b2a364c17b0d91))) (q (q (w 0x5ec36246cb82f6 0x1a260bd86888d8b 0x25aa100c17b0401 0x5ec0c9496b82f6) (w 0x64e3ce82a282f7 0x1b8c38bc6c30e2d 0x2cae34786c88dc7 0x141c0e085670a5d)) (q (w 0x228c203878c96cb 0x2dfe202813096ef 0x1d125ccc4050bb5 0x233400a800b0022) (w 0x2e7e23689ce9737 0x112a5d3c3c3071d 0x8ac0b04bb988de 0x60c4f04bbb845a))))) (q (q (q (q (w 0x32c245814693c3 0x1dee087877a977f 0x1a451880810159 0x1aa600186a89787) (w 0x188c0e1836d0a65 0x2f2614b8660978f 0x11125eac80d068d 0x23c25ebc33d01ca)) (q (w 0x9844134bdd8c0e 0x2240ad4bdf91da 0x2bdc2b28adc97cb 0x165c23a8469113a) (w 0x16641d983af0752 0x2fae078812495bb 0x2f7a5f8c60511e1 0x2d925f9c55f0ab2))) (q (q (w 0x15945e84bf78c4a 0x23b25fdc5990b2a 0x261a132c78704ca 0xa625feca4501ce) (w 0x9fc5d08bff8bfa 0x22c2600c0e716fa 0x1b741ac4c0397e2 0x27743a843598df6)) (q (w 0x87e52e821e93bb 0x210a602c60b1161 0x2ec0954c078c0e 0x42c3704c098252) (w 0x6d41464c0b8202 0x15042a48bde851b 0x16642ca8bd097bf 0x11cc60088b097a3)))) (q (q (q (w 0x23c433b891e981b 0x434370491f8cfa 0x18e2607cc090252 0x147c314858b0676) (w 0x302c13a85fe9823 0x2f5407380e50872 0x18b40958c090252 0x146c60888f10af6)) (q (w 0x79c0c480550a2e 0xea4107859b03c2 0x23b42a285990b2a 0x39460541e1904e) (w 0x1541d4812b17aa 0x15ec19d8c0284eb 0xd4605427584ea 0x16642ca82750a2e))) (q (q (w 0x209c0da885d053a 0xc46054275835e 0x15413a851b0256 0x217414e85990b2a) (w 0x9d60d78827036a 0x131c3e4811915ed 0x14c42dd8a1d099a 0x19fc3358b9b11ee)) (q (w 0x83c3ff82470b16 0x147c1d983af0752 0x2f5641388ed0a8a 0x146c5ea833f1815) (w 0x9d40f481890a2e 0x6bc0da885d053a 0x16642ca824703c2 0x247c4768545062e)))))))) (q (q (q (q (q (q (q (w 0x2e6a0f0c82711b2 0x23cc4218679181a 0xea431586010c0e 0x28a213ac3b3075e) (w 0x2bdc2988a298c32 0x23dc2dd85db03ba 0x23c433f866b1736 0x24843a6874304ea)) (q (w 0x78435d86870d82 0xea410787ff048e 0x23b42a283b3075e 0xc6441388d9123e) (w 0x14242138ad283c3 0x2bdc60287438c32 0x14c450e84bf098e 0xea410787ff048e))) (q (q (w 0x151428f83b3075e 0x23dc2dd867511e6 0x2f446024ad38cd6 0x19d44798ad30af6) (w 0x25ec325868295a7 0x9a44878c0b096a 0x210c4e981a517fa 0x2b4c4788a45055e)) (q (w 0xc640f081e31736 0xecc1d783a90b36 0x23b441383170b2a 0x291a0f0c8d9123e) (w 0xa7a0f1c1e10cd6 0x394607497b83a2 0x6d40f34a478256 0x180c0f04ad3855a)))) (q (q (q (w 0x23b42ec88f297ab 0x210a2ecc67d0cea 0x9a44bd4c038c22 0x23ca4bdc61b13f6) (w 0x6d42ec49fb8c16 0xc5c28f897b10ba 0x78c47b88270416 0x23c20f1c24703c2)) (q (w 0xa7a0f1c1e317aa 0x176613482a51722 0x4aa4bdc92d12c1 0x2f560368b9181ca) (w 0x7860f081e31805 0x29aa0f1c66711e5 0x210a0f1c1e30cd6 0x181430388b10c92))) (q (q (w 0x30160dd86389807 0x300c42e82ab1086 0x251439e874904ea 0xc6433c8b9b0816) (w 0x97c502824717be 0x16ec1d483b3075e 0x98447681e311ee 0x23c213ac8f303c2)) (q (w 0x9d647982750cea 0x210c458867f0375 0x1804306860b11e2 0x99a0f0c1e104ea) (w 0x2c6213ac5730ad6 0x101c132456b8d22 0x227410787ff0a62 0x9965fd8638841f))))) (q (q (q (q (w 0x2e6c2cf820f0bb9 0x91c33a867f11e6 0x83e1d983af0752 0x19e40dd8bfd104d) (w 0x23cc42183191162 0x18ac30086070c0a 0x99444e45318c52 0x180c46c853117e6)) (q (w 0x23ca132c1e111c6 0x1fc42b1898f0cea 0x16642cb826511e2 0x2832132c1e111c6) (w 0x158c43e85318cea 0xecc2cc85970fe2 0x238c2b9c3a9075e 0x1fc45ee473d83c2))) (q (q (w 0x78447185970b32 0x15bc107887c928b 0xecc1d783a90ac6 0x1d3439f81e111c6) (w 0x23da107c53904ca 0x114425f84d30cc2 0x283606e8120940b 0x26063708c0b1301)) (q (w 0x238c2b4820f11d9 0x25145ee820f83c2 0x251607a844c8ad3 0x302c35b85e70b19) (w 0x7041078625054a 0x15a442182690fc2 0x2c660f088e3062e 0x81c58c8b3504e9)))) (q (q (q (w 0xa9460580e30416 0xc5c0f088e30c4a 0x281258cc5691086 0x1f2458c852d069e) (w 0x3c40878107117e 0x165c2cd8625054a 0x78447183170b32 0x210c13287471222)) (q (w 0x19bc2744a058ad2 0x2a4447b861d0cc2 0xebc2cb859b02c6 0x112a274c4470766) (w 0x38c3704b19869e 0x12c0b84bdf81a6 0x3fc0924bf3809e 0x2ff659b832501a6))) (q (q (w 0x42452989550649 0x2ff41b74c038ffe 0x2ff61d787ff1806 0xc9423480e51161) (w 0x15bc0958c0911e2 0xdbc45f87ff070e 0x354092456f875e 0x2f5419280ff1807)) (q (w 0x1fc447884691162 0x165c45f836f0ade 0x15be2cc83af0ffe 0x2f40b480ab0141) (w 0x294c0928129064a 0x82c3ff856f0212 0x7844718317075e 0x2865fe88430ad2)))))) (q (q (q (q (q (w 0x1dc039868104cd 0x81c5ea83251812 0xebc1b7820b0ffe 0x15be50b88f08157) (w 0x238c05588cd08da 0xebc1b788bf03c2 0x22c4234856e8157 0x22fc0f088e30156)) (q (w 0x13a2055c3af06de 0x28143a3885d1222 0xc5c45f80ab04ca 0x2843e481e111c6) (w 0xc9418c821e8143 0x210c05087ff12aa 0x179c40a40ab8ad2 0x1a408781cd04ce))) (q (q (w 0x81c095812500d6 0x16641d7820b0b2e 0xc9210fc1e111c6 0x1ffc092821f0206) (w 0x78447180a106c2 0x9406a8324843f 0x2843ff821f148e 0x23c433f88cc843f)) (q (w 0x22c423a847109d3 0xd8444e80ab043e 0x2860f088e30142 0x249425f8bf30f91) (w 0x1d1c42e89110896 0xc5c2338265140a 0x22741b688bf069e 0x78447180a106ca)))) (q (q (q (w 0x15a44b288428157 0x22c4050804f008a 0x11ac27440ab8156 0x2274055821f88de) (w 0x2841b68365117e 0x4a2050c1e111c6 0x16642cb8537009a 0x19405081e111c6)) (q (w 0x99c21080ae8157 0x38402381ad0116 0x4ac3a5812901ce 0x185c478846d119a) (w 0x81c00280650156 0x22745fd83a90416 0x2ae0f088e3043e 0x1cc0e6827509d5))) (q (q (w 0x2f543708c0900ee 0x82c2cb82070c4a 0x238c10f889d0142 0x2602132c0ab03c2) (w 0x9d40e680731722 0x99429b852d03de 0x81c10f889d0156 0xc5c2cc820b0b2e)) (q (w 0x2ae05081e111c6 0x7bc087804d0399 0x109c29b852d08be 0x165c05588bf0c46) (w 0x78447185990416 0x13444640ab8142 0x14dc29681ef039a 0x238c2cc820b0b2e))))) (q (q (q (q (w 0x39c50280a103c2 0x87e05585691086 0x17c430b887104fd 0x15a442180e7043e) (w 0x784471820b0156 0x87e30b8bf08157 0x23cc33c84b50c95 0x16541d983a90b36)) (q (w 0x14b41078bf084cb 0x238c0508597043e 0x2ac458859903c2 0x87e0268a38841f) (w 0x188c4788469117d 0xcc5a344b58c2e 0xe3c030834d039a 0x233413a842100e6))) (q (q (w 0x11cc56e88bf113a 0x1cf4478846908ea 0x12d429b852d03de 0x28405588b1041e) (w 0x165c10381e111c6 0x1862cc83a90416 0x28608180d5024d 0x2ba055c99108b9)) (q (w 0x41c14e41cd8116 0x7be084812083c3 0x2840738b6f0dc1 0x23645e8889c840f) (w 0xa72107c53d0a8e 0x17c37042758232 0xea62f8827c869b 0x81e213892d040d)))) (q (q (q (w 0x7b602181ed03a1 0x7440e780510fe9 0x7460288370839f 0x2ba2210c60d1085) (w 0x39c2f785f1121e 0x19d44fd44758c5e 0x22c423a8420896b 0x19d447983b3096a)) (q (w 0x19437044218cfe 0x12d603b839288eb 0x7743b2870d120d 0x226414841dd898e) (w 0x9d2274c1b50a4e 0x290c274885d05fe 0x286c3b587650db6 0x73c3a184bf09da))) (q (q (w 0xecc1d7820b084e 0x22fc316857d104e 0x15d447685bb03ba 0x19ac47b867f119a) (w 0x158c471857b113a 0x108429c853111b2 0x12fc1268a1c839f 0x1b8402f8b030f0e)) (q (w 0x424094880514a6 0x22fc202857d104e 0x15d447685bb03ba 0x19ac47b867f119a) (w 0x158c471857b113a 0x108429c853111b2 0x11c448b87c904eb 0x22c433588f7092a))))))) (q (q (q (q (q (q (w 0x19fc4668405039e 0x19d4479857b113a 0x14c446c857511da 0x74405541cf8842) (w 0x43c13a84ed08b6 0x22fc31683b3075e 0x15d447685bb03ba 0x19ac47b867f119a)) (q (w 0x158c471857b113a 0x2174210853111b2 0x19f447641cf839e 0x10842be898e83a3) (w 0x1e1a13ac67511e6 0x294c0948805069a 0x13b450e8109049a 0x209c1d983af097e))) (q (q (w 0x77445f840504ea 0x182446c857b113a 0x23dc2dd867f119a 0x15cc47181d10cd6) (w 0x108429c867511e6 0x4a45818bde869b 0x210c3e48109024a 0x1c921d9c2a9122e)) (q (w 0x2ac22e845b00a2 0x11c41d9885d021e 0xd343a188b1092a 0x227420281dd117e) (w 0x1ffc30488d90af6 0x108431681cf075e 0x19d4479867f119a 0x238c33588f70b76)))) (q (q (q (w 0x15cc0e88275104e 0x2ae26384f480a3 0x12e20e7c40508d6 0x38409241d181c2) (w 0xd4c4e08a1a84eb 0xebe0258370869b 0x13fa1d9c05114d5 0xffe1ff837f0776)) (q (w 0x1a2a210cbfb11b1 0x1b12274c6c50366 0x19e447945318b7e 0x1086210889c8ad3) (w 0x14447886010ad1 0x15be0288bdc8ad3 0x23322b9c0290889 0x243c13245698ad2))) (q (q (w 0x9a431d82dd0c92 0x165e1d988f284cb 0x2bcc1ec426584ca 0x100c1fe81b3139e) (w 0x13d44ee8b6d146e 0x192c18d849105da 0x16542c7859b05ba 0x1c8c263806110fe)) (q (w 0x15a423689110e9e 0x1d1c490805111e2 0x6cc24881ce8367 0x21742cb82dd0c96) (w 0x1c8c2ca859b04ca 0x23dc236862b0e9e 0x6ce02888f10ad2 0x209c0d9891f11d9))))) (q (q (q (q (w 0x23c42b484f1180a 0x1444788c0700a2 0x291460288268367 0x15bc132884287b3) (w 0x13c42b7884307b2 0x6cc2b4805111e2 0xf660358a0c8367 0x1a2a0d9c1e30365)) (q (w 0x39409341e381f6 0xc6c1d98a268adf 0x11d2030c0610416 0x22c458982070976) (w 0x81e23b8473113a 0x1444788061180d 0x2ad431c406185da 0x1fda105c05111e2))) (q (q (w 0x18ac105875101e2 0x2914478885d00c2 0x209c103805104ca 0x22fc2b4805111e2) (w 0x1444788c050366 0x23c4603856909e2 0x86c2ee406180a2 0x81e0288bf08367)) (q (w 0x238c2aa855f0841 0x23c410388b1041e 0x186030853900a2 0x15a427881bb180d) (w 0x81c4588061104e 0x237a028c05111e2 0xcca030c859159a 0x1b7a103c01b06ee)))) (q (q (q (w 0x1bfa105c2cf0402 0x86e069820f80ca 0x99606f82db12fd 0x792167c0df1315) (w 0xd4c0da8333003e 0x1441874207840e 0xcce0e58532861f 0xdde2f5896f0541)) (q (w 0xbdc17e81830421 0xece02882a10546 0x1086047805f00a5 0x194a239c2ef0ca5) (w 0x92436244758566 0x2b3443245698496 0x1656481858f9096 0xc7628d802d0639))) (q (q (w 0x165e333867911a9 0xdea2ccc05503cd 0x149a1bdc35500ae 0x158428a459b836a) (w 0x7c00d81e48bcf 0x1e5a00fc9410d22 0x16c40d3462d85c6 0x179e28385e68c73)) (q (w 0x84217dc05105f5 0x14449a421180a2 0x1a36028868c8dbf 0xb5a2f1c0510bc5) (w 0x1444e542d780a2 0x1c9602889ec8dc3 0x296214bc051052d 0x1444e6473d80a2)))))) (q (q (q (q (q (w 0x1e1e02889288e97 0x28c2005c0510015 0x14400847c980a2 0x5602880148023) (w 0x2e523f8c05115e1 0x1443bc47f780a2 0x1ffe028886e8ef3 0x2f2240ac0511751)) (q (w 0x1445e1482780a2 0x14602889e09087 0x1aa242cc17709fd 0x177205bc143016e) (w 0x1aa62eb85c10492 0x205242ec0ff0dfd 0xb411280890f92 0x20040b08285026e))) (q (q (w 0x1d4a112cacb0f26 0x261c42b47938016 0x21be00a86fe9003 0x1e4e00a80110f25) (w 0x21c60c281810501 0x21fe36f87790635 0x223600580150dd1 0x226640a819703f9)) (q (w 0x41404d816b02e1 0x2c008886e8137 0x18741888a1882d7 0x4c004871890df) (w 0x8440438718913b 0x5840af8137026a 0x243dd489d913a 0x1f8c41a48b18026)))) (q (q (q (w 0x42c4be4835869e 0x1f7416b889c917f 0x20c09b82108fbb 0x227616b816102be) (w 0xc2618683090421 0x14a186c7e311d5 0x4400b40538132 0x2232466c00b002a)) (q (w 0xbdc108488d8022 0x21fe09b887e85ef 0xc6c12c88d982be 0x23b605d875291c7) (w 0xc6c1e8825f0111 0x21fc36f88d902b6 0x1eac566879887a3 0x23c6162821091b3))) (q (q (w 0x7f2479c1af0525 0x66c328857f0ef2 0x18c082812091ef 0x6e40e081ec922f) (w 0x41c0f0831b0242 0xbf417b41b985fe 0x1f8c5178b6483c3 0x70c3ee42f78c4a)) (q (w 0x29e445847dd837a 0x14ba458c00f0306 0x27bc2ed491f945e 0x1e1e3ce8786924b) (w 0xece13487110765 0x149a441c8830e49 0x9a44414527943e 0x26dc3b48a1a9107))))) (q (q (q (q (w 0x23740cd8ace9253 0x15f4317493591fe 0x259433a88de92cb 0x182c30789350c36) (w 0x2eb442049358c0a 0x27e24b7ca1b0c9e 0x186c4b2497d832e 0x183c49a8847107e)) (q (w 0x4144c449358c0a 0x171c297497f81fe 0x260650f85228b8f 0x26224c5cbb30f99) (w 0x13743b8498f80c6 0x26461748a5689bb 0x272e2d485790a2d 0xd1a4e6c9f90421))) (q (q (w 0xf044e643c98792 0x7f4119874b0cba 0x1dc2bf81f983f2 0x18c094465d8336) (w 0x5f24e6c98912fe 0xc7c4e6817d81c6 0x19e446884971316 0x66c43089910f52)) (q (w 0x183c30588ff11ba 0x1974450498b8c0a 0x23fc46e898b08ce 0x1814403860b0c1e) (w 0x3fc38c4467926a 0x1ac03186fe926b 0x1bdc07f87c49317 0x18bc2f685e28f8b)))) (q (q (q (w 0x237c18f898b0afa 0x178e233860b0c1e 0x119e2f1867508cd 0x7e60cd898d03f1) (w 0x2fe22f1c5bb03b9 0xcc1e549cd8c2e 0x1d4a1e5c5190a2e 0x119c53f49e181fe)) (q (w 0x181433a884693db 0x119e23389ed13df 0x1b822e6c5cd0cc1 0x18c19449ed868e) (w 0x15e40fc89cb00d6 0x13724e5c19b063e 0xf041e544dd89ca 0x183c46e49fb977a))) (q (q (w 0x2176082885c940b 0x1c0249ac1051269 0x148a506c10501fe 0x28ac19245238e56) (w 0x59e0b3815e8e57 0x184c23348e391c6 0x287e263834c9433 0x1be2518c1010545)) (q (w 0x234251cc1010216 0x18ec49d8679098e 0x29161b785369487 0x1c0210cc2190415) (w 0x28cc5584a47820a 0xdba519c4c701f2 0x248450d404b8096 0x2966170868c94af)))))))))) (q (q (w 0x5820d3c223034d 0x146428a802d0c86 0x25ae2df896a94d7 0x29ae19f80dd14d5) (w 0x26244bf80650241 0x3a606f80d701d2 0xd9403281c900a5 0x9ac4c4821112fe)) (q (w 0x243c06b80e914d6 0x159428382dd100e 0x99c11984ea80a7 0x145c2ed81a10b72) (w 0x1c841a7859d0e7e 0x5dc27a86d913e2 0x91c28380a50816 0x1d3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,4560924392418039826201839283701726798888091654),(16,126033025614159698469126149),(21,8154397711225463095432),(36,64986515114354796263473287),(37,963883583378350223),(40,1040433780048076967),(41,5132063717807273762728639930278008),(48,8412530530516292370486),(70,15089787958356128948230),(77,67103426701360601070977159),(80,118211795378312),(85,106390158035981836896362576),(91,1992383480595245744132),(92,1878015339741216787),(100,1491011),(102,118209647952019),(107,103366241001619),(109,959382182505652371),(116,98741925156290494648062025953840282254734071094733379189988368401),(136,74961333834901890245099640),(137,118210789040275),(138,100616656642183),(139,999917328669073543),(151,2150128559605231334346751075393563),(152,314470926191642825358326612016),(156,8117553784115361456276),(157,75564874335441879278280851),(161,67),(169,1967621539120760195798232924848140),(171,66800826171962781559038094),(172,125355600846888),(179,66497967581804913314947220),(181,1135026966690889852),(189,28317776298909169624835093184972281478579321192452),(190,12148088965),(191,117111478722729),(201,74962477438447873416003704),(211,851279296895164548),(212,1026915284316102788),(213,1026919682362613892),(214,8523422693281852891271),(217,111225344837124888237309997),(219,10847144907794660253702),(220,846777346602295444),(221,123159597981865),(223,63777589254200074196631684),(230,515044717905901143068024832132),(231,106390158108042179981795401),(232,76170591772482038597779605),(233,1035927981128999046),(238,4685968447312595968073),(240,105015642783906),(241,119989097627488584571437060),(246,1035925232752582793),(247,118208171507848),(248,711654512695975969),(249,128104447385748),(252,9335097462316812542088),(256,1806001728584532012),(259,221502997050040155056564727992885249834809685857943558),(261,37480611392548597035008028),(262,1026924081684324520),(263,9298064316948259307644),(264,102266259734690),(267,500916249433740747871160036878566971506754),(268,37480611392548597034950684),(269,76169743042072724611563644),(270,959359089606967336),(271,1368199),(274,544755279180805180388730175516),(282,860283745827127432),(283,1144046262788145329),(284,1107986125795221654),(296,7674633757517367353480),(306,1026941673467609245),(314,14295474326),(326,11437445230550160171049),(330,9076838516396282527879),(331,1148522920622260386),(332,117112082825397),(333,138552827387990),(334,104465886920854),(338,1107989974220185750),(346,1878035133500973082),(352,1031445275242733716),(353,10067542025),(359,139100503318685),(363,1139514621251829917),(370,1720444882952577055),(373,194072325898302),(376,1720444882952609823),(379,76775645023141753464930473),(381,140200551743650),(386,1031423832416747653),(388,860288145685758111),(389,1108016912255041711),(390,76775239046128054444212326),(391,76473819180408546650243222),(398,71335072983970160288530573),(399,125906229469331),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(409,74357498236005667501957255),(410,11953940565911115702276),(419,954875284611965060),(420,1026932878649892996),(421,136904567234743),(422,38387564200847579227545673),(428,2150187984958800258232302042628102),(429,12027736550504854511622),(436,122060220784775),(439,963883583378350214),(440,1035941177416278150),(441,1035945575865442438),(443,115461676862978686790393950),(445,812120101089538250969568321543),(456,8560194582591139020881),(458,8560293666731079549064),(464,15053020595190753755202),(466,923326993851793540),(468,135802303979684),(469,932334193106534532),(471,1035941177416278159),(472,986377388634980484),(473,1107986125795016852),(474,119860593524899),(476,12986944728738331992096),(480,124807187701924),(484,995412079304810628),(485,70126147164364328548991125),(488,465517444817275579891757252740),(489,72544293960510362747117716),(492,92919269867653),(493,115465402853035462605004832),(494,124826276857160326758129737),(495,38387564223371075929227344),(508,980480551227314684194674253890),(509,1049450876786745509),(511,7140220300586809573379527779024904),(528,7305658338148367868039),(536,981902380739747986),(538,102762273749972779681742868),(551,12618036865563303157782),(553,8892253978219175354504),(557,122060220711062),(560,1013428127551529110),(563,92914571714612),(569,1720444882952609847),(570,1720444882952626235),(574,1891563526716874778),(582,1013427027905642644),(594,9335169515514481582200),(600,1040453574143418569),(602,1044945627757707433),(603,1135030266232471708),(605,959377233696587923),(606,13909281932423809597472),(609,119688342092277903713206338),(616,1144037465621446814),(618,1013430327111630998),(622,9408956492908697215096),(628,17613609726801645310645872814238875652),(629,1071984270166769830),(631,1026937826452086931),(635,11274756136),(640,124806717800596),(642,1040435979809628310),(644,1121518367436087431),(656,981901280825409620),(657,4685968447862754230310),(659,14130701413602044723238),(664,119688342123810798424244268),(666,1697908742471475270),(671,13208332683068834390054),(681,1080989268317249641),(692,14610330271413866733609),(693,252563344724350999821138575364),(695,117108055801989),(697,990909025943101573),(704,99515802632276),(711,9372085481522493571124),(714,9371612591466857545780),(715,16979574880),(716,89465565527763906139070502),(717,108202919607636518030991401),(723,13429788191944442740780),(729,1135039063399366828),(730,1130524467044843668),(731,1135039063399170220),(736,13503584176538181550126),(739,74357830281905344559308966),(742,77078245480477032680243375),(743,1144046262788341934),(744,1144046262788145326),(748,74357424264358147300638888),(753,4685981958111478079561),(755,1085497268072390852),(756,72846488539946319787458735),(778,92918800089223),(790,1139514621653581852),(794,1148555905367113890),(795,9076816018191838306482),(796,76473302878739515617616004),(804,139102516601013),(808,125906632220841),(811,8523395679379461947524),(812,9408947487359985402034),(814,9335083936124767641762),(818,1108007568822427798),(820,1108001519562055830),(834,1751936540138848260),(835,3481897),(836,1769972931565568044),(837,1787965337157812228),(838,1040435979809554582),(839,1823994134176776196),(840,1842008532686258180),(841,7748447747163028619411),(842,14352044320389790793794),(843,188574767759422),(844,1544791853705510950),(845,188574767890526),(846,3547445),(847,1860017436120891414),(848,103366241173637),(849,3547409),(850,14499618272979467206722),(851,3186967),(852,61151911480016112704235382378603331625),(855,136905774579798),(856,3547421),(859,125906229543045),(862,26599578080273431238328342),(863,2695465),(864,3547433),(865,14794766178158820032578),(866,1783483730447679532),(867,14942340130748496445506),(868,1819512527466643500),(869,1842030525603495980),(872,1031427681043259565),(873,8117414156583860076691),(874,3137847),(877,3547447),(878,3252551),(879,105014904504479),(880,76171182117838041390874820),(881,20605184100368234344513846969725632540),(883,3219781),(884,756685010740740136),(888,34156139297190099395354641),(889,3481929),(890,314470019017617729175188652064),(891,1026900988382969956),(892,900800198816596040),(893,14610298737421724516418),(894,954843394345042004),(895,1134987379439861884),(896,1143994578694602878),(897,1080944183911415920),(899,3416405),(900,1860038329056813078),(902,3449175),(904,99517749108884),(906,963850593599782998),(907,12876304794493026664514),(908,819735405523927094),(913,3514721),(914,103915996954786),(916,3383655),(917,74356280534697629862477956),(918,3481959),(920,307042076661112988414421516332),(923,1035908187637710950),(926,139100905914530),(927,3481969),(928,139653278580861),(929,75264118773201901591314632),(930,1008886589873487968),(932,3449209),(933,1139514621721690274),(937,810728206269186100),(938,657604719426961424),(940,3416445),(941,8486470663287281696936),(943,136354743689336),(944,8412530547011919970441),(947,8781695141208258961583),(952,1117012568181407864),(956,102266461036706),(957,122060220833975),(963,631424380188683624286507794552),(969,981897982156111924),(973,1114135),(974,1116993323036344440),(983,1540314091997560919),(988,1107986125593690247),(989,711649014467035166),(992,1144031963700273247),(994,8412395414831426732062),(996,102266460979345),(1001,846808417599887801259748237399),(1003,127008023060627),(1005,14295670920),(1006,42041521148065037662562302152787787830),(1007,8560329705973257527462),(1008,1040435979809603750),(1009,1040457421293019305),(1010,89465565527763905669283876),(1012,140200014921878),(1014,1121518367436087446),(1016,65894390187793823386845316),(1018,968391031162069127),(1019,855787295776981137),(1020,968374537145360519),(1022,9335097462319832539309),(1023,1013429776953188487),(1024,8264988121267559989302),(1026,9187514494832574906515),(1028,8117526758669507674244),(1030,1613957),(1034,846773498512949407),(1035,15302557817),(1043,631424986976139917556459077794),(1049,14429905032),(1050,567036991036003969187728384052),(1057,6862968007225662095493),(1062,120960709206197),(1063,8855473082259450224692),(1068,106389051208817216625811473),(1070,1134994527406293116),(1075,1040449725718405270),(1076,8855464075059792781364),(1077,106389051217824415410806801),(1078,8855464076159304409142),(1079,9408965504507206557855),(1080,12148039828),(1081,1080990362527146057),(1082,8412670170691841892436),(1083,1080983771162443888),(1084,1080990362527146085),(1085,1013427028241260745),(1086,1026940575633997924),(1087,56825859963046335436005531),(1088,15302295673),(1089,9076649365212134449314),(1090,8412616116501197168692),(1092,963870386419851397),(1093,9408979012556504359090),(1094,981897982156013608),(1095,1144032512986611838),(1096,824257697989820468),(1100,574473396168357883242259669128),(1102,626464157218677831915835392145),(1112,100616253915166),(1119,104465886945415),(1126,981897982155915292),(1132,6678423997596909879324),(1136,116558836768798),(1137,544750443034818376002000052372),(1142,6641507992001781465140),(1144,619027450555899340452879679642),(1145,1396207697866973206),(1147,8449514108801221148808),(1154,954873080286290009),(1155,12618036870511575359561),(1156,1008923978503233625),(1157,9076816013242291151026),(1158,108313439240333),(1159,12148162717),(1160,3383639),(1161,1139534415078768836),(1162,2089320948503085798949074168365064),(1163,92919404068999),(1164,11437553313642615005225),(1165,1071984270166614182),(1166,1148539965200285846),(1167,5152341178370962201361576002699430),(1168,3383679),(1169,118211795779765),(1170,13023910283276955811888),(1171,4685896381471549538326),(1172,1544804498760589406),(1173,959382182840926341),(1174,959382182841196677),(1175,981885336094474395),(1176,138555176222816),(1177,16711123040),(1178,819742553490358326),(1179,1139527816867913876),(1180,120960574963893),(1181,8456732792),(1182,240188780625143531241661005846),(1183,38387453493361539474456608),(1184,11437373169657520111635),(1185,54407196473381263413510174),(1186,12617996333166656675859),(1187,139104864944248),(1188,13023815695588877959188),(1189,8707894651363880632489),(1190,1589822351414583366),(1191,1040449725517078678),(1192,12147892357),(1193,81919253839900),(1194,14429888659),(1195,959379434061930644),(1196,756686656652083240),(1197,900801844728102964),(1198,120960709206212),(1199,819737051435286580),(1200,8412674663849934520452),(1201,1116974629257904180),(1202,136905708314793),(1203,1143996227424780340),(1204,1080945831702069300),(1205,21103786620225480697445307646606786604),(1206,963880279541031001),(1207,945861454095721044207530131508),(1208,117110606307475),(1209,812120101089506725772176728081),(1210,136905708085417),(1211,16712007895),(1212,120960709206164),(1213,68916630976875698041798824),(1214,9335097462319832473769),(1215,1116980128896811128),(1216,1724939137402593318),(1217,314466089898014505589134327839),(1218,139102651064477),(1219,103366375415956),(1220,1116972980930379896),(1221,1135000024628928636),(1222,127554691555464),(1223,9150346249170507038840),(1224,139100368961693),(1225,9372026932528314458153),(1226,7859218307238809895077),(1227,1121500773102272671),(1228,1044934630963486856),(1229,29319919527920164950769686),(1230,29319919509905216215711766),(1231,314470925970277389024216006687),(1232,12147990664),(1233,83021986971678),(1234,812122821762973238486863740936),(1235,614066016741436868714337738807),(1236,103367622126017478889357334),(1237,106389051217826614903808017),(1238,13490110609),(1239,9298113886230101631065),(1240,7822320306140880773172),(1241,12617900199),(1242,13490167941),(1243,3514711),(1244,9371954918370892693659),(1245,628941247698974383220349649038),(1246,8560320698775009566884),(1247,1080973868241920017),(1248,1724930340235698246),(1249,3449161),(1250,2109610787560546446077945300156424),(1251,2109610786955935926285395525107720),(1252,1107986125593673863),(1253,1139543212245295273),(1254,16711999657),(1255,12618144956902229598278),(1256,9335097462319832735940),(1257,103366375415972),(1258,29319919527920164951080992),(1259,8560320698775009263749),(1260,3514697),(1261,106389641527148872540094481),(1262,1697891148137685030),(1263,8855391997672062066729),(1264,6641544021898312056884),(1265,136901278171188),(1266,9187505468386833178676),(1267,812122821504678280811744927752),(1268,127005875388591),(1269,574473397570472581674774593668),(1270,5111761501465225093730987721425028),(1271,139100301205556),(1273,1080973869852729385),(1274,900799097895395409),(1275,8117414155483744444549),(1276,9335097462319832473764),(1277,574473397053909695618010652836),(1278,1031445275242299525),(1279,9371909852130196578344),(1280,9224480046622218576019),(1281,16712007911),(1282,136354743648341),(1283,4868332964281059952613237246247048),(1284,9933226007),(1285,594278926303840326245927731336),(1286,1144001726661034110),(1287,13490266260),(1288,116560313163828),(1289,1044961022799618212),(1290,118211795779732),(1291,16711999689),(1292,11342110805),(1293,1720444884228038750),(1294,38387564232378274579873840),(1295,38387564200849228494987337),(1296,314470925933343368481358725158),(1297,8117414164280441471121),(1298,1139534415213011125),(1299,103915996954748),(1300,136904567349449),(1301,1107994922022486151),(1302,74960337616136971368841336),(1303,1144046262788087982),(1304,1107986125593821331),(1305,38387453493358240603758623),(1306,9076838540034976899143),(1307,1720444883154198590),(1308,900820540922560584),(1309,12148162693),(1310,8560194582587112038469),(1311,136353669947512),(1312,38387453524891684802379814),(1313,1139547053220421719),(1314,4990062091780815740251610734182534),(1315,9371662144808131002494),(1316,1031442526463664276),(1317,138550545686580),(1318,125356406186036),(1319,572005537026596895),(1320,959382179284066437),(1321,1228933),(1322,16711999717),(1323,1860056472676524126),(1324,9335092937277245415574),(1325,136351522422869),(1326,103366240837765),(1327,125359358943328),(1328,1116972980930379901),(1329,9076870068535266418886),(1330,1135043455539413044),(1331,138555109081141),(1332,138555109081173),(1333,626467786025566777379386531973),(1334,138552693194873),(1335,136353669906485),(1336,15237474528978331689033),(1337,136354542321717),(1338,117112082432133),(1339,314470926191642825357856677905),(1341,8855473099851636269140),(1342,1116992775226073129),(1344,1130533264211607716),(1345,9298185943824139460677),(1346,7896021713497137275014),(1347,125355601207437),(1348,1121500773102297238),(1349,135802303979668),(1350,1139540462862303411),(1351,6003850753251713746576600905998344),(1352,12618144951954359902239),(1353,1116994974048518160),(1354,837769598127751184),(1355,38386973864503724363726880),(1356,1107986125593763990),(1357,118209782390943),(1358,9150553433993678077982),(1359,1117018059497611305),(1360,106390158035981287140098077),(1361,105011816611870),(1362,77078171589914098054824056),(1363,89465565527763906139070500),(1364,7527068804979180544132),(1365,887303695062114436),(1366,1026932878649893029),(1367,13208337187766832390185),(1368,14093884489946423025695),(1369,7674777890300112208007),(1371,1139527817807634633),(1372,990909030104211589),(1373,9150589481488032718968),(1374,1720444884227965007),(1375,11437233557518376157191),(1376,1144034165945630846),(1377,13208440776058102145094),(1378,227057674731582),(1379,968387732626989206),(1380,8892371093253386739848),(1382,139100503318676),(1383,139100503318692),(1384,100063880544310),(1385,732897077100375133605813624840),(1386,1031445275377049801),(1387,446504633550722664533097488588155801108486),(1388,210015244607582),(1389,8456732784),(1391,108312969494662),(1392,959376683940782227),(1393,1400679964231917606),(1394,968378385771700374),(1395,70126147164355531113824388),(1396,76170591758968490734878868),(1397,3088743),(1398,8892262985418564313228),(1399,8154420226473410658320),(1402,74357830281905344559374511),(1403,981902380337037398),(1404,2109610787560398836092709978243080),(1405,136354475253856),(1406,968389382095954055),(1407,9150670547930928717944),(1408,8412674679794329354372),(1409,122060220211335),(1410,9372080983420290474079),(1411,117110136520868),(1412,2109610787560398804564761391538184),(1413,12617949347),(1414,138000857333908),(1415,116010624778388),(1416,13614134027244725207072),(1418,609136625549358428175966994566),(1419,1720444884026613847),(1420,1540340480276627543),(1421,9371954918370355814558),(1422,1896075923242672166),(1423,936845489248256133),(1424,13872496541112807792696),(1425,1076486768202145926),(1426,981886983952621719),(1427,106389641527148872808988745),(1428,117110606307506),(1429,262463237744553761983627837444),(1430,12617996333166656675871),(1431,756684461185761320),(1432,1049447026616762533),(1433,62871669684270893469147278),(1434,13490094225),(1435,13490364549),(1436,138549740380200),(1437,14228455464),(1438,136350717157416),(1439,756692158707171368),(1440,118209782030471),(1441,1026920232789541012),(1442,1040432131183132807),(1444,125355600879656),(1445,106389641527148872540069905),(1446,136350716829736),(1447,756686659403808808),(1448,1035941177416278153),(1449,8412530547011919970436),(1450,7268773850052505419816),(1451,1860038329056813126),(1452,136900472963112),(1453,7342560826347343609896),(1454,124826276771591933837910071),(1455,111225344855152483302244369),(1456,7785431311700773118084),(1457,1035950523265114246),(1459,756692158505951272),(1460,7933032307332180639879),(1461,10671497351),(1462,14093884491596093440062),(1463,118207433212039),(1464,2292184663456931934276724996833312),(1465,14429520007),(1466,14429593735),(1467,9298059812248247607377),(1468,9335178527112722612397),(1469,9335178522162772713645),(1470,1212551),(1471,2576145827361938038853907807453232),(1472,98967321780264),(1473,8892375604550803300525),(1474,106692389477372496217317431),(1475,29319845722928918089146390),(1476,8855193826645483528232),(1477,86321730297989),(1478,1108003720128938134),(1479,103366958029716727928528918),(1480,14295302277),(1481,136905171460325),(1483,1031445275242807497),(1484,111225344864159682557190192),(1485,1008926177124515936),(1486,120960574963845),(1487,12618144970096973111366),(1488,887312492832915590),(1489,66498779337639292866560134),(1490,70126147096801536703266948),(1491,8154384229017440518280),(1493,125908377215123),(1495,13490110599),(1496,106389641527148872540086289),(1497,29319845722928919699775517),(1498,8560320691627848442054),(1499,13490380935),(1500,12618117933655130710086),(1501,1067474069576982676),(1502,1031427680908943508),(1503,116010960257179),(1504,981888634763567250),(1506,1040449725517054102),(1507,8560329705974398263431),(1509,71637304411861567680061588),(1510,1031441426750709908),(1511,9335178530960543547549),(1513,9335178527112722751676),(1514,14295834757),(1515,120960574890117),(1516,13490184327),(1517,1108003719927685270),(1520,92918800089233),(1521,117112082899092),(1522,505136361888344150899965427844),(1523,8892362086054467592393),(1524,8560329692229227577479),(1525,1212439),(1526,1031445275242733749),(1527,120960574455955),(1530,1135039063399170237),(1531,1071983720276615337),(1535,117111143178419),(1536,14295728309),(1537,14295416979),(1540,1204360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c1f183a30399 0x25fc4c4808f02e2 0x4fc350827f017a 0x96c319826b058a) (w 0x3a43c58a9300e6 0x199c22380530f52 0x19e4468867711f2 0x2f618b856505ba)) (q (w 0x2a4c07c81751335 0x243c167826b10c2 0x2184078850481d3 0x3a43d48bb3170e) (w 0x234418b80bd0f9a 0x23cc48d40bd8cf2 0x1ea4389890f0db6 0x28cc5d9844d0b72))) (q (q (w 0x1b7c43087cd01f2 0x4fe40382ed03c2 0x4fc16e80bd0635 0x1ff4302867911a2) (w 0x14ca05ec5070aca 0x262410883650392 0x35c53585f104d6 0x2f424b87a9121e)) (q (w 0x237428385650ffa 0x184c42382dd0c1e 0x239c4038a191142 0x2344521863b1276) (w 0x2f630286750cf2 0x1541238b5d151d 0x1414094831b10c2 0x113432980f105da)))) (q (q (q (w 0x1c6c36089111242 0x73630281cf0e4e 0x35c5be81a51311 0x125c3d480df1322) (w 0x237416e8605039a 0x2f430988470c1e 0x24ec52188f911a2 0x239c41586770cf2)) (q (w 0x19d431d86051432 0x145431c8518817b 0x23742a788f8839b 0x14c07487cc8467) (w 0x2622029c67911a2 0x4840d2826d00ca 0x1462074c28504fe 0x193a162c33f034a))) (q (q (w 0x1c6c3b484f50baa 0x10d219fc911136e 0x1b0438381df0036 0xea4393871d0312) (w 0xa2429684f50ad6 0x16e42ea85bd0516 0x273c29c864f0ca6 0x6e19f844d01ea)) (q (w 0x1c8c21a8a3d09e9 0x6c3b187690e0e 0x262401c836500ca 0x25fc07480cf01a6) (w 0xb144688bb30f9a 0x228454f88e70a0e 0x1e74282401b8a72 0x14c3d4801b10c2))))) (q (q (q (q (w 0xb7409f831b048e 0xb143fe867911a2 0x23e454f88e70a0e 0x6e29c88a10cee) (w 0x26241b2804d0a65 0x37c06b85f101d2 0x6c24b87a9121e 0xb1433c88d105ba)) (q (w 0x23e454f88e70a0e 0x6e29c88a10cee 0x6c415865d1409 0x18ec450893b1486) (w 0x211c40380bd0286 0xf2a00dc6750c26 0x23742838bbd0336 0x14e42ae854f1056))) (q (q (w 0x19dc47c404d86ea 0x211c16e801b009a 0x19d421988e70c26 0xabc27b401b817a) (w 0x14e4f98818809b 0x263200dc6050035 0x204205ec7e700ee 0x9fa06bc83f0aaa)) (q (w 0x1440fb413f81a6 0x19440cd897d0ef2 0x156c47240518a0e 0x197452d41df9046) (w 0xe442ed41f791ba 0x273c12381ed069e 0xa74494831b1366 0x16ec28f810705fe)))) (q (q (q (w 0x81a0f6ca570e76 0x13d42018a410512 0x1aec382871b086a 0x37c3d4849714ae) (w 0x3c407a80e9019e 0x24a44e7844d06ae 0x16ec0da860f11ba 0x192a074ca191056)) (q (w 0x23c187850f0056 0x1f343c581a103da 0x5cc0bb83f711ba 0x13d4032860f0656) (w 0x262424b843509f2 0x1ea4382871b0f3a 0x295c06780e301a6 0x21845668acf059e))) (q (q (w 0x50c309884701d2 0x19dc47c88a1100e 0x20aa074c67911a2 0x3a42a2853b03ee) (w 0x19dc49d8a4311f2 0x19d431d88071142 0x296a074c6050036 0x181407482dd0cea)) (q (w 0x23e450f88d081d3 0x18ec33b86791276 0x1814074801b0cea 0x3a648f85328037) (w 0x1be20f6cae30521 0x7de00a800b0022 0x81e46d854111ad 0x2742144c19b13f5)))))) (q (q (q (q (q (w 0x2bd410842af8672 0x1a32187c5f30c66 0x1b545b643098612 0x1afc4d2428d851a) (w 0x37606e89f68673 0x10c219fc4890291 0x2912065c0cb0916 0x26604e80990486)) (q (w 0x1ada04ec02f1555 0x41c49a435784d2 0xea63128af48723 0x209a21ac54915a5) (w 0x13345d8448b8c42 0x153e00488428a1f 0x26a1acc32106b1 0x159c028400d801a))) (q (q (w 0x26611d809880a3 0x1f7204dc5f706ed 0x17f421f423b8382 0xba407684af04fe) (w 0x361d6800c81db 0x892146c2a90519 0x37c545422581be 0x152c472437785d2)) (q (w 0x18ec49945558aba 0x23422b5c01b08ca 0x15ac00d84650cf2 0x83616a820c8ad7) (w 0x173219cc33903d1 0x1e1a188c4e50622 0x201c13483570e22 0x173639f86d689cb)))) (q (q (q (w 0x17562a085491051 0x14e4f98b8900a5 0x6e2b584690035 0x2102234c3650649) (w 0x81a29ec83f0a7a 0x90417b420790f2 0x21142a0884085ef 0x17ce08289e08ad7)) (q (w 0x188644f85411135 0x18e625084ab1119 0x111232ec92509f9 0x131c04d40318062) (w 0x1afe1dd83348d6f 0x58236ac1c70421 0x26f236bc07f01d6 0x2ca36cc5070aca))) (q (q (w 0x1c1604a817107c6 0x1c1e25084ab0ee1 0x175a3b1c4c71339 0x12ac46647878802) (w 0x6744eb47dd8942 0xbdc5fb48278a0e 0x11f6267847c85ef 0x2c5c1d085a10f0d)) (q (w 0xb2416586c8899f 0x1e1e263844c8b43 0x36436948439222 0xa4401e89a88da7) (w 0xd3c5dc403d81f6 0x5419142918fc6 0xd141a083b50022 0x2c8420284bc90f3))))) (q (q (q (q (w 0x63c0c5817a897b 0x1e4a064c2870192 0x14c20bdc4a10956 0x10042ee85db0b4a) (w 0x11320c7c6fb0ad2 0xfe2200c68b01ee 0xfe61dc84fd1542 0x193c2b4ca350895)) (q (w 0x15a62b486548b4b 0x1a2e126805d03cd 0x235e33c860711a1 0x235e46b86791079) (w 0x263a479c3451101 0x3e4493491b80d6 0x181c4c4491f85ea 0x249e07d8abe924b))) (q (q (w 0x235a494c1e10d19 0x17c44bd48d78cea 0x10a421e49358bde 0xfc4273497b8942) (w 0x23724c6c16d02d2 0x26e40b8498f8c22 0x1c16049870502d2 0x9f24d4c4f10375)) (q (w 0x11bc44b49b3832a 0x14fe0da853e9373 0x274625084ab1735 0x6040c282dd04f9) (w 0x27c60dd883c93c3 0x14da4f9c3230879 0x27de2e581c906d6 0x1662310c8730c41)))) (q (q (q (w 0xed41934599848e 0x227c2a2889a876b 0x11b44dc45558aaa 0x26e624c84fe90e7) (w 0x10fc091842b16c1 0x3fc191412397ae 0x2f5c0918445020a 0x181c42549fb81c2)) (q (w 0x2c41148b32946b 0x275623689d48453 0x18212bc2570421 0x1f2a030c60301ce) (w 0xe3a51ec85f1522 0x29160398a419632 0xb7452dc6071089 0xc86190844a94d7))) (q (q (w 0x1652316c2dd0c59 0x1cc1c7459592ce 0x264c5af878e94f3 0x2edc3dd499391fa) (w 0x1edc3de8bab17ae 0x1f4e0e387d294ff 0x217a547cbff1651 0x1f8254fc8450c92)) (q (w 0xd3c5cf47e18396 0x2c2c3ec4aa1871e 0x291619d8a449557 0x12f427e881907ee) (w 0x181c41e4ab588da 0x2b2e0738442957f 0x2002567ca570e8d 0x24443e9480181ce))))))) (q (q (q (q (q (q (w 0x4aa3e9c3150e7a 0x100c4dc4ad38056 0x113407984009373 0x127638b849c8803) (w 0x300238bc7af0245 0x180c46d47af85ba 0xa8413787f695bb 0x9be31282ff0fa6)) (q (w 0x1dd43da88411062 0x192c11388148fa7 0x2dac3a94ae38f92 0x2bce3d7884a95e3) (w 0x20fa57ac2050fed 0x1ebe30186070f5e 0x2bce263866715e5 0x2692585c05f0241))) (q (q (w 0x2f3a589c05b0662 0x1a421e9c4af07a6 0xc843a886db007a 0x1d1c488846d128a) (w 0x100c24c84f4807b 0x248423683da9633 0xf6e3a787230e8e 0x1dca5a3cad911e9)) (q (w 0x244439189db156a 0x1ebc31587470e9e 0x11b4223866713fe 0x7324edc6771052) (w 0x190c19d8bed17ae 0x77c321c5070a2a 0xcec4ed85390baa 0x199c4ff84bd1032)))) (q (q (q (w 0x19dc414846d088e 0x2b8c51e49db8f5e 0x19242fb826b050a 0x21144b482dd1652) (w 0x6c20387890c0e 0x11b431587471222 0x2ad6401863b15b6 0x2eac38180651481)) (q (w 0x2ad444f833b17ae 0x13e424887471222 0x1d3c39184fd07ee 0x1e3a520c46d0c56) (w 0x18aa522c8a5148a 0xd6255ac46d159e 0xee225844d0076 0x199c5a38a45156a))) (q (q (w 0x290425e840b07fa 0x13e427e849307ee 0x1c8c3a389211222 0xd66236862b0e9e) (w 0x279c1bc805b0669 0x7fc3984a41880a 0x29041a986a90b82 0x1a5435286e50e6a)) (q (w 0x7fe20282170b26 0xd642c9c60715e5 0x2dac5c8870086b3 0x22943c78bab00e6) (w 0x102c2e0c6670f82 0x1cc633388f48d4b 0x1d3c4ec814303fd 0x11b4315874d0e7e))))) (q (q (q (q (w 0x102c3338a4483ff 0x11b431d8adb097a 0x89442248f587ee 0x24441438607147a) (w 0x1e9c236862b0e8e 0x8943468ad0844b 0x3840b080850106 0x1e2447282e30f4e)) (q (w 0x101420389070f4e 0x3c451b82ed0922 0x2b641ed86e3089a 0x13f449084f911ea) (w 0x19dc1ac874f0e46 0x18ec00d83210f5e 0x11b431587471222 0x227c0708122810b))) (q (q (w 0x48e07887a71006 0x3b4112c607106d 0x3843d243db8f3e 0xe3422286e38aca) (w 0x48c50d83db0676 0x112c226834f010a 0x13f424883f711ea 0x1d1c490891109f2)) (q (w 0x11b4315874f0e46 0x2163d7867706b2 0x50c24e86a509fd 0x1304262801b088e) (w 0x131c398863b15b6 0x13142608adb03fe 0x19dc1ac8085098e 0x1ebc285801b0c76)))) (q (q (q (w 0x18ac3a7872313b6 0xb8c3fb408588da 0x1eb440789931546 0xc15889410cce) (w 0xd4c35487350d12 0xde41bd805b03b2 0xe6c1cf839907fe 0xeec4dc85d30992)) (q (w 0xefc2ee824b0492 0x131c56d840309fe 0x27ea091c63b0772 0x1eb43e088a5101e) (w 0xdee070844486b3 0x131c223866706b1 0x26e427f84910246 0xee42638adb0806))) (q (q (w 0x2764391873f010a 0x1d443a7874d0db6 0x276c236863b0c56 0x77c19d8642810b) (w 0x19dc091c53900a6 0x1ebc4ed80850a92 0x77e13587f6810b 0xbb440882dd1652)) (q (w 0x11b4315860713ba 0x2140bb87730faa 0xd64137881286b3 0x11341aa80f1036e) (w 0x1ecc2df86b91772 0x5cc10b86c70ee6 0x18ec58c849302ee 0x244404287af0a16)))))) (q (q (q (q (q (w 0x1f540a1874d0e7e 0x10143a383dd104a 0x18ac3a78723039e 0x11b4417834d1046) (w 0x199c4ff86771052 0x3b45c041b7888e 0x9be504844c842f 0x6de0db82170f29)) (q (w 0x2e8a10bc67714d5 0x2ca409085fd00be 0x85c303884512d2 0x244400d844d01e2) (w 0x1e24236862b0e8e 0x1a3210bc67702ee 0x77a1acc2ff15ea 0x21143298b2905da))) (q (q (w 0x1e2410b86470c0e 0x18ac3a3892102ee 0x200c31d8adb08da 0x3b452d41df8cee) (w 0x77e33b81df0f4e 0x124c0ff83510895 0x13d43a389111632 0x18ac3a78723080a)) (q (w 0x3b451a421788da 0x6c31d82170f5a 0xa2c56242178a16 0xf402d89a5003e) (w 0xf7422683a10db6 0x1d44360874f13b2 0x11b431587471222 0x39c3ec87d2807b)))) (q (q (q (w 0x269402a86070242 0xf407e8001066a 0x29041aa844d01e2 0x1a5436186e50d56) (w 0x2c640bb81730926 0x50c4ec89110036 0x13d44908667168e 0xf743a78723080a)) (q (w 0x11b41a6862b0e8e 0x16c12581e6807b 0x5e2001c0030d12 0xbbc00186b50d16) (w 0x5940a189450516 0x26944a982c28007 0x3f400083350c0e 0x1ad435986e70d4e))) (q (q (w 0x3c4236801b02f2 0x141c2c5400182ca 0x16740c4851b0a3a 0x25cc2ee81e90656) (w 0x3f61ba824d00ba 0x1d44360800313b9 0x63a0b2c7471222 0x4820c7c2f10802)) (q (w 0x1a2423a827912a6 0x63c0bc80b70d6a 0x76402a805b02ca 0x26942df824b03b6) (w 0xefc1dd85d70bba 0x50c3a8869d093a 0x11340788bb906aa 0x1c8c20284f507ba))))) (q (q (q (q (w 0x1d3439f8667168e 0x6c490874f13b2 0x18ac3a389110c76 0xc00040b788da) (w 0xe7451b8b170462 0x11341aa80fd016e 0x101410b803d1772 0x142c3148b4703be)) (q (w 0x1d4436080850f5e 0x27643a389211222 0x18ac3a6873f0e9e 0x19dc33381b708da) (w 0xa3c17687f68003 0x212c16e8b2904d6 0x18ac3a886db0c0e 0xd62001c80f08da))) (q (q (w 0x2194551810714b2 0x244422788eb0006 0x203c236862b0e8e 0x1ce429286a88007) (w 0x165200fc143003e 0x17740ec801f0c0e 0x279c1bc8057077a 0x1b0436d80030892)) (q (w 0x111c3e084c90ea2 0x131c26284c103fe 0x1cfc31d801b0a16 0x1ca43a789d90e9a) (w 0x1e3c236862b0e8e 0x131c2798adb01fa 0x18ec33386770002 0x1b0404287af0c52)))) (q (q (q (w 0x1cfc3a789d90ea2 0x6dc236862b0e9a 0xe33b88288003 0x2f5c5cb8b6b064d) (w 0x2b4a00fcbab1006 0x13d443b83f7012a 0x1cc00f84910956 0x5dc0b987890f96)) (q (w 0x11b4315874f0e46 0x19dc31d8adb098e 0x1c5a00fc33b12f6 0x15e257803d81c2) (w 0x227c401801f0f4e 0x18ac3a389110cee 0x18ec56d84c708da 0x7e00080850f5e))) (q (q (w 0x2a8420d84111119 0xcec0bb877300e6 0x2dc02b8794816f 0xcec41789ff12f6) (w 0x111c3ea88190cce 0x1044560405788da 0x39450440b78836 0x2dac1a7832508a2)) (q (w 0x1cc4bd80b7071e 0x1e3c3e8833b1756 0x2de33388a5101e 0x24442498abd0075) (w 0x1c8c58c87471242 0x596236862b0e9e 0x11f4176812d1319 0xff401d8479146e)))))))) (q (q (q (q (q (q (q (w 0x2d1c278844709ea 0x59401dc44d01e2 0x24443a487bd14ae 0x24843338b4702e6) (w 0x1d3c3918b190e8e 0x21020b2c46d0c56 0x2fb45d285650c0e 0x5e619d8bd7172e)) (q (w 0xec1fb8a790edd 0x295c0bc849109ea 0x59419d844b069e 0x24843a48b19016e) (w 0x400f874f0e46 0x11b431587471222 0x5cc0bb86670f5e 0x131c2e0403b810a))) (q (q (w 0x1ebc22381770076 0xdea01dc001010a 0x22943d6833b095e 0x1db407889ac816f) (w 0x11b422280e1089a 0x104455041658676 0x12bc57787dd00e6 0xcec488863b02ca)) (q (w 0x11143718ba482cb 0x16ec5eb8b9717da 0x93427a85db0922 0xf6c19d81650816) (w 0x1d3439f874f0e46 0x1d1c4888057003e 0x2dc042846d0c56 0x1ebc00086670076)))) (q (q (q (w 0x199c01d80b7098e 0x48a000c0010f5e 0x1ebc00086770baa 0x7e03486f88003) (w 0xee420864910b5 0xab431d80611101 0x165202bc00109ee 0x6c31d84c70cce)) (q (w 0xd140d1851a80c3 0x28042d881cb0ea6 0xbb435b868d053a 0x2484226865301e2) (w 0x11b427e871b1222 0x211420282ad00c2 0x18942838677009a 0x431484f714fa))) (q (q (w 0xc241708358810b 0x5cc3ba87b5020e 0x1dd2091c7d902ee 0x22443da807f02ea) (w 0x17dc14a4165820e 0x16c40418bcf00f2 0x59409080231252 0x1e5c4a984af02c2)) (q (w 0x189404281230c5a 0x11b41ba834d0076 0x21143148a7d00c2 0x199c2ca87d90cee) (w 0x427b82ad009a 0x1d4a011c63b0036 0x20dc5d58bb717aa 0x15c3148a7d0046))))) (q (q (q (q (w 0x8e000804d09ee 0x1c6c48889210b49 0x216202846d09fa 0x5cc54a88150f6d) (w 0x1c640e4808502ee 0x6840d282110076 0x17ec135826d069a 0x23642c782851516)) (q (w 0x2a7c16e8b290c92 0x19dc236863b0cce 0x13427b82ad00c2 0x407680e710e2) (w 0x17f45e688508077 0xb7459486490076 0xab402b802301ce 0x296a000c00109ee))) (q (q (w 0x13c40dd846d097a 0x97c0fa40238002 0x1f9c20580770eaa 0x3c0c081831006) (w 0x291a01dc0130012 0x41400b404d81ca 0x1860dd888080af 0xc6a042c00109e2)) (q (w 0x97c03887050e7a 0x59608382ff0247 0x1edc09480e50721 0x21440b98077141e) (w 0xf43c841798f32 0x9ba01ec7bd0f62 0x9ba0c7c7a701c2 0x2f843be41b780ee)))) (q (q (q (w 0x1ef40838be083b3 0x6de0db88510efa 0x1cf2011c6770045 0x76e44c81fb037a) (w 0x212c1a688410ace 0x1dd4333825f00e2 0x181c42287b50fb2 0x423684f10376)) (q (w 0x8c0bb8173010a 0x244459640238cee 0x1b4c1ec875283bf 0x1ed448b84af11c6) (w 0x18b45de8aab0f2e 0x77c00d860712a6 0x18ac3a380850046 0x1d1a0efc46d0002))) (q (q (w 0x1c40c741e794e2 0x13f425e84070f12 0x79c472418f88da 0x2444000885f0522) (w 0x214236862b0e8e 0x1e920f3c67703be 0x199c3d6834d0522 0xc3443241ff8f32)) (q (w 0x70c061811c842f 0x1c42b384eb0242 0x782118c77710b6 0x97c041831b0ff6) (w 0x5d411887e30f0a 0x6e43e3423182c6 0x8ec27541b98fc6 0x6e43db885b0ace)))))) (q (q (q (q (q (w 0x85c32785b90462 0x199c171816102be 0x38429a834f06a6 0x101427a849103fe) (w 0x214490844703ce 0x77c0118677031e 0x1d1c488874f0e46 0x8e000846d0c56)) (q (w 0x8920c7c57f072d 0x8c27881b98376 0x1dc0c741df8002 0xfdc0ef818f8676) (w 0x18ac3a7872309fa 0x77e000808508da 0x1dd45d58bd715e1 0x124430388370f6a))) (q (q (w 0x7fe1768ac483cf 0x97c128873d0636 0x1ef43be88a500e2 0xfdc01d818f0cce) (w 0x19dc0dd81e709ea 0x13c40ef817302ee 0x1d3c39187470002 0x8c042846d0c56)) (q (w 0x247c33380b68077 0x2f5c02b8128816f 0x15e3cf8bab00ee 0x1f9c43f80870df1) (w 0x245c0b0815f0da6 0x15c07082e30582 0xfdc0c7403d807a 0x124425784f50f3e)))) (q (q (q (w 0x25ec20888cc80af 0x1db419d818f0836 0x15c01e41e78f3e 0x2444000803b016e) (w 0x18ac3a787230e8e 0xee011808508da 0x35445881230ea9 0xbfc083811501ca)) (q (w 0x199c2238a7f036e 0x1ef40b2877c816f 0x13d41fb818f0fce 0x5e433380b70922) (w 0x111c0a5817302ee 0x1fc51c40b789e2 0x7640b088510efa 0x79c07082e30582))) (q (q (w 0x2dc02b803d02ea 0x214011803b03be 0x1d1c3a789110e46 0x8e000846d0c56) (w 0xee0dd86771089 0x10144258b8509f9 0x13c40dd803b0cce 0x8c155800108da)) (q (w 0x1c6c41a8b56807b 0x101430384fd1062 0x11b427881bb14b6 0xf404283750002) (w 0xeb4503403d8cee 0x1d4c0a4804700af 0x48418d80c3057a 0x1b5c038825f0cee))))) (q (q (q (q (w 0x1e5c3ba84af02be 0x5d44a9862d177a 0x1fe278816302e6 0x159c038825f03b5) (w 0x18b41e88796816f 0x2dc3ba817712a6 0x141c2b3882712fa 0x199c425834d1082)) (q (w 0x1fc01d87b50fb2 0x6ec278801b06ea 0x423684f10c0e 0x20da01dc085007a) (w 0x253427e403d8376 0x63c1c983f7069e 0xf419d80770afe 0x11b427882ab00c2))) (q (q (w 0x18601d80230002 0x3c455b8bd7037d 0x275449e87930922 0x2f41a783e11062) (w 0xfdc4bd839303f2 0x63c19d8bab0afe 0x13c401e8077010a 0x18401d800108da)) (q (w 0x4143da40618c0e 0x3944a9875302e6 0x283c0948c0901ce 0x13c4155803d00ee) (w 0x5c0b987ba807b 0x3841c88179176e 0x283c0948c0901ca 0x18401e81b900ee)))) (q (q (q (w 0x13c400d80230076 0x3d40f140178002 0x5e2c980168047 0x283a01dc5f9055d) (w 0x1dc0948c09009a 0x1362bf89bc807b 0x5c33b854114b5 0x1f1c48f88ea80c3)) (q (w 0x19dc52d407f90b6 0xf840828372816f 0x1dc0c783930252 0x81c310807f0676) (w 0x1f1203fc539088e 0x247c0948a0f01ca 0x4562a981ad00ee 0x2eac19d84690725))) (q (q (w 0x6e4091c82700ee 0x14e423684f1022a 0x5c2ac854d0002 0x21b40918850822b) (w 0x2f451a807f022a 0x423680b70ab2 0x199c33b80170a72 0x1564452406180c2)) (q (w 0x131c3e088fd007a 0x111c333867700c2 0x48a01ec0170002 0x2030c6d90302) (w 0x2ada01ec03d1352 0xf841b980110076 0x1dc0c7897b0726 0x81c310803b8676))))))) (q (q (q (q (q (q (w 0x5c29c8001088e 0x2de005832680ff 0x2f64208547106d 0xbda03fc67700fd) (w 0xdbc00788bf052e 0x141c1f5897d00c2 0x1fc0428bf70fc6 0x5c29c803d0cee)) (q (w 0x2afc000c4470002 0x166c575862a801f 0x3c16e8801055a 0x21cc40f85970b76) (w 0x233c000889706a6 0x19dc02980011196 0x3945d2400f8cf2 0xf6070843e802f))) (q (q (w 0x2afa03fc00114bd 0x2afa042c00117da 0x2143238001151e 0x19e4007807f0676) (w 0x1fe33c807e801f 0x27c2042c9e10fb1 0x19e4000800f0c0e 0xfa41f6816e801f)) (q (w 0x140cf8b150dbe 0x48e00088d6822b 0x17dc2fe8bcb0c95 0x59616e8b29050a) (w 0x69410889f70e89 0xa14136826b0342 0x1fcc2838b291516 0x1fc007816513a2)))) (q (q (q (w 0x39c000812305ba 0x39c0b240018246 0x1fc00081230952 0x237430888468003) (w 0x290c1a6400f8002 0x24ec45088e711f2 0x1fe33a86770c76 0x48e468846b1141)) (q (w 0x10fa03fc07f0cea 0x18bc2f78a8b0c8e 0x403f416581ce 0x18ec49d407f8cf2) (w 0x1a4426741798002 0x1cfc2dc89451626 0x14b448889211386 0xdac38d871f0e42))) (q (q (w 0x124438381cf07ae 0x6a401c82270c96 0x155c47788871312 0x131c000882b11ba) (w 0x1f340a381148353 0x2e8c48f84a10e0e 0x17f413681a9000a 0x2a2c14285f70bf6)) (q (w 0x258c5948861041a 0x4403801b0c92 0x3b416e84c704ee 0x446888f902f2) (w 0x48c03f858d001e 0x3e33b80011142 0x17f414c8be31559 0x1fe073828504fe))))) (q (q (q (q (w 0x11142fe8b31160d 0x1fc17386471272 0x2d5208ac16501ce 0x3a0a3c12b16fa) (w 0x82007c6790cea 0xcc4068807b00b2 0x1b42b740218322 0x1ee077830480b3)) (q (w 0x11720bcc42708b1 0x171453141918cd2 0x6b60d884e88353 0x5e22280170879) (w 0x21820d8c55d1731 0x17b437041b7934e 0x6fe30388388373 0x76641c801b1075))) (q (q (w 0x76e000801b0df9 0x77e3b281af1639 0x141c29b81830da9 0x2bdc00d852083c7) (w 0x7e603c812a83cf 0x1d4a103c6130ea5 0x181441c42178c0e 0x6fe30281be844b)) (q (w 0x12e2118c1090249 0x8ee22284410902 0x92e3ba8073106d 0x1b43b780ff0ea9) (w 0x3fc00f425180e6 0x2df412887bd0efa 0x4ea00fc12b024a 0x99a09dc63305a6)))) (q (q (q (w 0x2f8a104c2050412 0x14044eb42518bfa 0x17f422c426f834a 0xc9c22c428f8be2) (w 0x102407e4291864a 0x1b2c39985a681fb 0x40451d86fc852b 0x186c13489c90766)) (q (w 0x160408587b88557 0xaae134861b0556 0x22da161c0790241 0xaac41c86750c1a) (w 0x6c00088a88557 0x220c4d981e085a7 0x14ca17bcae504d2 0x1e4a184c183030e))) (q (q (w 0x762186c4df09b2 0x2b9a0ecc83b0002 0x21e41a443318aea 0x6040c28b06866b) (w 0x1dec5b1845e86b3 0xdee2138627021e 0x202a1c8cbe30691 0x181c30688070cea)) (q (w 0xe6e30886f68733 0x1fac042860b1015 0x6141cc87d9160e 0x182437b41858302) (w 0x61c0c08a128733 0xe763068752830f 0xa321cfc94909e9 0x181437e428d85ea)))))) (q (q (q (q (q (w 0x13d452b871a8743 0x14b411e85d08767 0x268c22f423d8a66 0x18642238327064a) (w 0x19342768163030a 0x6141d883ab0cfe 0xa460c286190522 0x1bfa1dcc9230df9)) (q (w 0x18141dc43bb8c02 0xc8c14889890773 0xa444c48217030a 0x181c1dc8752842f) (w 0x1dc2148c1850646 0xec41d582910cd6 0x85c3808185074a 0xa462bd86e0842f))) (q (q (w 0x183437f891303cd 0xeac10b83270646 0xee60c283b1074a 0x7421dec6130df9) (w 0xee41d283b10c76 0xc8c193843d0882 0x7321dcc3bd030a 0x1bfc308887d0af6)) (q (w 0x9dc19183290772 0xec41d283ab03aa 0x76c1dd41cd830a 0x2bdc0e683b99312) (w 0xec41d283ab042e 0xeac1d881f7030a 0x27ca0e6c185074a 0x10921ddc185064e)))) (q (q (q (w 0x1d61c6839300ea 0x160c4c481db03a1 0xc9419185d300ea 0xec40fb821715ee) (w 0x1ba40c283a50756 0x1bfa03ac3bb039a 0x1d40e8c9130c1a 0x61419383230882)) (q (w 0x160c25a40758742 0x73437480750ee2 0xec40fb83250646 0x1d60c283a50756) (w 0x73619383230531 0x181437e80750ea6 0xa441cc41db830a 0xca42e981db0ee2))) (q (q (w 0xeac1d881f70646 0x76e31d8185074a 0x76c37f829903cd 0xec410b83270646) (w 0x1d4c0c283a50756 0x6140e6407580ea 0x79c30586fe839b 0xeac10b81cd0dfa)) (q (w 0x7360c283b1074a 0x7341ce41db840e 0xc9c19181d083cf 0x1bf40e68753030a) (w 0x158c1cd41d183b6 0x287c39b8617047a 0xc9419485d30e02 0x2bdc23581cd0ea6))))) (q (q (q (q (w 0xeac0e88b9b042e 0x1d40c283b1074a 0x79c33186fe83a3 0x85c57b83b903a2) (w 0x6141d883ab074a 0x76e00d8a6883a3 0x11020f3c55d11f1 0x42c38a41f781ca)) (q (w 0x17c38a42078202 0x1ac38a439980d2 0xfec220439b80c6 0xe86142839d97c6) (w 0xee62fb863f04fd 0x1fa1ddc58302c9 0x1fe0cd83bb05ba 0x283402384d107e9))) (q (q (w 0x442e78127111e 0xe241c0838b0942 0x192c5d08251142e 0xb9c1138711022a) (w 0x2cc401a85110406 0xee43388165126e 0x1d0203fc67300fe 0x17f431782990a22)) (q (w 0x1fc4818b291516 0x1fc13d8b4280ff 0x10ac5be8700822b 0x28343e08a7082cb) (w 0x11ac1bc81250dda 0x23f41a988d5080a 0x18bc357854b0cfe 0x2cc445289770cfa)))) (q (q (q (w 0x59414c8bcd0656 0x45452a81a511d6 0x1fe03f8223105e 0xa645f1817f0691) (w 0xa6208ac62f0bde 0x7cc08a41658722 0x259c03f819b0332 0x6a203fc84b1172)) (q (w 0x1fc480411586ce 0xc601a803080ff 0x6a605a83e70159 0x240a0f9c5ab0a29) (w 0x1992111c6750c1a 0xd4c35e425189b6 0x88c48042e7836a 0x1804481407f80fe))) (q (q (w 0x1fc30389668447 0xd4447812486f3 0x22e41bc84270882 0x11fc1f4887886f3) (w 0x188c213865708be 0xbde31382f68703 0x36a0a4c4850291 0x411140db8856)) (q (w 0x1fc45c8379118e 0x88e26d887880ff 0x2fd21bcc33d03ed 0x13c4499438985ba) (w 0x35403287528717 0xeb425c4391804a 0x15ec5da43bb8746 0xf461f18424877b))))))))) (q (q (q (q (q (q (q (q (w 0xf5e3f8835d0015 0x11fc1f183c30f25 0x126c4a9843e87b3 0x12321edc4330922) (w 0x15ec52643e98682 0x40c3a943f5906e 0xbac27d43fb821a 0xff633a884885d7)) (q (w 0x158c201c83f0c12 0xdcc5d344099406 0x112608487b48837 0x1fb2225c67f1079) (w 0x116625f84cd0892 0x19fc234c601108d 0x11b433c884888db 0x25dc2be8a4c88db))) (q (q (w 0x20f41fe84c71076 0x20ea23cc8470cfe 0xff223eca1f12ee 0x25bc41f44818c16) (w 0x123638d89210c12 0x11f623e8a031081 0x210441f859f07bd 0x11f429c85710afa)) (q (w 0x211420283fd08f2 0x211c33f883d0cfa 0xf7c2be89e488f3 0x21044bb84590a86) (w 0x11ac4d889cd1076 0x19f4422840508f2 0x19fc41e837507fa 0x19ac42543df908e)))) (q (q (q (w 0xf7e42383df08b3 0x293223cc4811071 0x75c58e447d94aa 0x213c50d8a1d0eca) (w 0x10142ae84091082 0x19ac4258811108a 0x75e33f883d0cfa 0x20145298b03064d)) (q (w 0x424094845d14aa 0x1ed430c8609107e 0x12fc26384cd1076 0xf7c335884b03ae) (w 0x1f641ba867f107a 0x29320ebc84707fa 0xc9e41b83fd1452 0x19403a80d51421))) (q (q (w 0x20dc0948a53024a 0x120624683fc87bf 0x1ed43cb89b50be5 0x102c27d817502ee) (w 0x5cc2f987b4891b 0x127641c895301ca 0x2cc05783371551 0xfdc0278047071e)) (q (w 0x38407284fb00ea 0x4ac3058839093a 0x12343ba824b1812 0x20ec26383df0902) (w 0x20dc33e8845064e 0xb04526407587fa 0x125424d883912a6 0xff441b80750922))))) (q (q (q (q (w 0x75c33f883d00eb 0x2be4238459108e 0x194a0ebc66b108d 0x20e20f2c1e50516) (w 0x7b430580f10fda 0x193a0f6c4bf07fa 0x7b60da81ed1302 0x7b441d81dd00e9)) (q (w 0x75c4258847015e 0x2bc33e884e815f 0x75c42588470a3e 0x2bc23e8840815f) (w 0x642057c84707fa 0x13343da82ff0232 0x1d44234119897e 0x13ea03ac1d71096))) (q (q (w 0x212c21383db0902 0x5cc3cb419187fa 0x101423c82750322 0x186c08c810f00ea) (w 0x20c40eb884b108e 0x149c50d4075815e 0xd3c2948841109e 0x17f40d7862f08be)) (q (w 0x1ed417f8a99053a 0x212c08c810f00ea 0x2bc418861b03ae 0xfd203ac5d3108e) (w 0xff4420884f03ba 0x20ec31784090ba6 0x186c0eb884b00ea 0x278c42380af1062)))) (q (q (q (w 0x295441f4075908e 0x21142a285511082 0x1d642380750cfa 0x10f2057c403108d) (w 0xcec4a581b9079e 0x77423388371072 0x17b42f786191076 0x29543178841109e)) (q (w 0x18ec2e980af0afa 0x75c425884707fa 0x211c4f180751022 0x180403ac8470896) (w 0x117424385fe815f 0x17fa05fc0bb017e 0x11042418381018a 0x188c21380bf087e))) (q (q (w 0x188c08a40bf8a0e 0x21e42d585e6818b 0x1d4c05f80c50f26 0x20444228bc7104e) (w 0x2f42af85590a0e 0x2f629c87d9106e 0x12c41b083d90719 0x19c476845a818b)) (q (w 0xe341c983d900de 0x2eac07283b080cf 0x2f9c3ec84190f26 0x292456a806706c6) (w 0x1524408818f0676 0x2b5406288410ad6 0x19e29c80bd0676 0xfea037c0771591)))))) (q (q (q (q (q (w 0x253c03783d917ae 0x21a429e80d70962 0x19e2138067110a 0x2472037c007017d) (w 0x109c0fb40bd861a 0xfec44081bf068a 0xf840ec83d908b6 0x2fc0bd81be817f)) (q (w 0x3162668982817f 0x5e205fc0bf1495 0x17e414840d78c32 0x12ca08acbcd0676) (w 0xf0c1d683e101ae 0x2fe05f80748233 0x12fc266844908b5 0x64620589aa82f3))) (q (q (w 0x6fa0dcc5df0c95 0x211c0ec80bf15aa 0x8a205fc63b07fa 0x4a20ebc2530126) (w 0xe441c741dd8212 0x27bc41c8a490676 0xff442381d906ba 0x2b5205fc0bf0c76)) (q (w 0xff442381d902f6 0x211c05f81bf0c76 0x2d8205fc63b07fa 0xe8c58d41ed80da) (w 0x211c05f888083ef 0x292c05fc63b07fa 0x92e1b68bc48453 0x43422f861908d1)))) (q (q (q (w 0x109c05f884906c6 0x39452840bf906e 0xb0607285728523 0xfec08f80291429) (w 0x133417a8a968053 0x1e5c05e81731096 0x180442489850956 0x1d4a05ec491084e)) (q (w 0xa442708b031806 0xa43da842702f6 0x8a441b411f9496 0xa408f80bd08ee) (w 0x9c43ad40bd9062 0x1d4c06a8979017a 0x2fc03b806d129e 0x13b205fc427106e))) (q (q (w 0x44c1b3847f0fd2 0x2f41bd877b04e2 0x2fc1ba84f102c6 0x109c3a980d5087e) (w 0x10f41958af88227 0x101c0ba80bd02f7 0x2c0c3ba87f5097e 0x154213805f008a)) (q (w 0x2f605f847700ce 0x109c05e82910225 0x2f4236883c817b 0x101c0bb817a817b) (w 0x2dac022877502f2 0x25e44a980d50ea6 0x2fc23b811f0582 0x1ed44a1846d107a))))) (q (q (q (q (w 0x10cc2238067017a 0xcd2033c055084e 0x28545f1847f0706 0x1143a980d512f2) (w 0x1fb4148845f17b6 0x109c03388470c32 0x23cc22040298052 0x1d41fd80e5084e)) (q (w 0x19c014812880cf 0x1fb405d83248053 0xd22033c0d70a12 0x130c1fc407583ee) (w 0x2e740338978817b 0xf341a34067884e 0xe1c5a840bf805e 0x18aa06bcbdb08be))) (q (q (w 0xc741ea41138abe 0x18941b28332823f 0x145c11589d282f3 0x904153417b8342) (w 0x8a631281c70ece 0x141215bc2b7130d 0x30606082b7018e 0xafc4c380bb0a09)) (q (w 0x189406085ff0576 0x842060c2690a0e 0x4c28381c702f6 0x2ec15140c78182) (w 0x5ee31280c704d2 0x68428b822b0505 0x8ac18582108457 0x304063852f02f6)))) (q (q (q (w 0x9a428386250026 0xb141e583048027 0x72c1d540c1834a 0x3043958533047a) (w 0x4c13485070c4a 0x844218890a818f 0xf2c2d683ad0506 0x694162851706de)) (q (w 0xf2428a417b800a 0x1d2c2d4830f0372 0x13c1b582290ba2 0x5e40e587df0a5e) (w 0x141c3fe82690c4a 0x16a419185148373 0x61406080c70372 0x30600982690a0e))) (q (q (w 0xa0c2db82d50421 0x145c1e583430456 0x694162817b0a32 0x1d9c0c181cb064a) (w 0x141c312852f0a5a 0x23c2063c01304d2 0x172414b80cb0e96 0x1ff4060888b0c62)) (q (w 0x30606382690a0e 0x69456f8179068d 0xe9c2db86e10a2e 0x189431a85ff0862) (w 0x30400982690a0e 0xc8a060c0c70b86 0x146401983cb02f2 0x9a428381a10456))))))) (q (q (q (q (q (q (w 0x28ac3ef40cb8026 0x9a428386250396 0x60e2ef851482f7 0xc941d58323047a) (w 0x4c283862502f6 0xd5c06580c1018e 0xc94162836e8183 0x172c11487df009e)) (q (w 0x9a428380c1038e 0x3060c280c70026 0x10a443c81f30021 0x13c15382bf0bfe) (w 0x844134852b06de 0x61428383a91706 0x31e2e286250182 0x5ee28c89d70645))) (q (q (w 0x72c0bd8adf0305 0x4c28380c70a66 0x31e31280c1030a 0x72c19281a502f5) (w 0x4c283852f0a5a 0x60e31280c1030a 0x6940dcc1d10e05 0x10e428c41f382f6)) (q (w 0xa5c2ff81a10456 0x8a41538a2f0cbe 0x7cc0e587df009e 0x61400982690a0e) (w 0x7ce0c186250182 0xc9428a85e10719 0x31c0bc82c50676 0x3040c2818303e6)))) (q (q (q (w 0x248a060c0130a0e 0x304009817b15be 0xcca063c1850a0e 0x16da0bcc62506da) (w 0x145c00582d50b8a 0xcc56f83430506 0x85a019c5070646 0x18dc0198519034a)) (q (w 0xc240e380cb0422 0x9a431285330a5a 0x3040bc80c70026 0x19042db40338a0e) (w 0x8442ff81c70b8e 0xa0c0058637085a 0x146428b83cb0686 0x18940658325034a))) (q (q (w 0x5e4063801304d2 0xcc1b383610a0e 0x61c4f540138182 0xd8400980090302) (w 0x3040bc80c70066 0x28c439540098a0e 0x614294826906ae 0x78a009c6250012)) (q (w 0xb4439280338616 0x9a431289870e22 0x192a060c013030a 0x1c9436840c78956) (w 0x42c5a240cb83c2 0x1f8418580ca82f3 0x72c29b818504d2 0x5ee00985070c4a))))) (q (q (q (q (w 0x189428282390195 0xb640194181830a 0x6e435082d10e4a 0x3040bd81810176) (w 0x15840c282690c4a 0x2d12004c0130012 0x2fc28d40138236 0x2ee43c85148067)) (q (w 0x14c41581e71141 0x22d400d88c2817f 0x35407283aa8183 0x35407289888237) (w 0xe8c1d384e682f7 0x4160828b0a8303 0x69413f826d03a1 0x129c3b84183850a))) (q (q (w 0x4dc0b74187893e 0x72e30281da826f 0x81a091c8730245 0x8142a741db821e) (w 0x1460c2805083c7 0x9ba030c57f00c1 0xbe409d41e781de 0x32e17e80ca8277)) (q (w 0xa520f9c2a91231 0xf8c08c42078b22 0xee030803a8233 0x592030c5571625) (w 0xc84200416581ce 0x32615480c8842f 0x6e207ec1d501f9 0x157c41642298016)))) (q (q (q (w 0x18644ba422b9146 0x133417a86f48473 0xa0e0f0829e84df 0xa56081810d0e89) (w 0x267a14bc0e30509 0x3645f7429f836a 0xade16b8bce854f 0x206a15dc0730fb5)) (q (w 0x237a15fc82d0002 0x295447442d58c1e 0xbe6309884885af 0xbf6214849f172d) (w 0xe2c184c60511fd 0x38c06986fe8617 0xc3e33e8308861b 0xb5c46f431d91f6))) (q (q (w 0xc2418e85510a8a 0x13c4dd431d905a 0xfac04c824106de 0x144f64241945e) (w 0x141c11e8b150746 0xc861b78b14847b 0x28cc11e82410f9d 0x111c50b893b0cd6)) (q (w 0x18a414384650866 0x141c2b1830f0c2e 0xc2416a8b930b72 0x8f618588d311d2) (w 0x492036c06d041d 0x17b416281290436 0xbe4184857b0c5e 0x241a107c0f105aa)))))) (q (q (q (q (q (w 0x83c45183530d32 0x6d418e830b11a6 0x23ea107c82d047a 0x19f410dc93b1436) (w 0x26dc3b483090c52 0x119411e820f089a 0x24ea107c30b11a6 0xc2c469820f098e)) (q (w 0xc22107c3090c52 0xbfc4cb423d8cd6 0x1c6c0ff8a888483 0x5cc5c384f901e2) (w 0x1eac24b82410f9e 0x11941fe8269121e 0x234c48184c70612 0x218c11e86130616))) (q (q (w 0x16e45bf41ff841e 0x7fe50c81fe841f 0x22dc570898b0255 0x7fc45b817f03fe) (w 0xcac2488aca847b 0x2764391837f09ea 0x23ea120c62b0e9e 0x90425e83f70bd2)) (q (w 0x2c2120c25302e6 0x127c43c8413012e 0x90448a88e88163 0xab405888d30992) (w 0x218c195809d0a26 0x40406d8253073a 0x1bfc03c88090856 0x2a143b082811476)))) (q (q (q (w 0x1eac223880b02c6 0x8ac09280f1105a 0x2df4451846f047a 0x22dc60082d9144e) (w 0x276095805503fe 0x2c614885fd1475 0x4ac04e87cf10ba 0x27609281ff116e)) (q (w 0x12ec59b8b7d0dfd 0x17f414886fe8457 0x23a452a876109de 0x11ac47d84c7069a) (w 0x4ac5be867d1276 0x228c04e88ff1266 0x8f40ff88b70456 0x43408186fe813b))) (q (q (w 0x5942fe89608457 0x24e20b2ca1714aa 0x27211ec429093e 0x21744628a85121e) (w 0x2df409580b10456 0x29b404ec0e7024a 0xa1e0868bae8483 0x15d4490821b11d1)) (q (w 0x13f4541871b14aa 0x125c25f8177073e 0x2c0c3c68b77135e 0xc3402f806d0f56) (w 0x49409480cf01be 0x25dc4aa838b11a6 0x7fc462824111fe 0x2a0a036c09d116e))))) (q (q (q (q (w 0x23ec57c85bb05ae 0x24ec33e84cd04de 0x228c47f838b11a6 0x1e345bb805502ea) (w 0x2cdc4a8812b135e 0x8ac3e78863061a 0x1b4084810f021a 0xe2c4bb88d30a72)) (q (w 0x7fc462824111fe 0x892036c09d116e 0x211c42481d90052 0x95a014c0af07fa) (w 0xfb41d740af84ba 0x86e30288a683b3 0x32112c6031179 0x2b41e3842307c6))) (q (q (w 0x36047805f0166 0x2152056c26d027d 0x22a09fc173018a 0x94c11a80b3078e) (w 0x180403642418406 0xd5c0ed82a484af 0xa96392802884bb 0xa2162c6510051)) (q (w 0x68414242d585ba 0xb5e18186df0e4a 0x276439183ff0179 0xad205ec62b0e9e) (w 0x125c45b42b585de 0x4e6251813885f3 0x1f2412d86df026d 0xc0e26f8aa4826f)))) (q (q (q (w 0x2c1a184c10d0495 0x182c0ff430b84d2 0x19f444f430d8036 0x19d430688fa861f) (w 0x3fc0dc431d8cfa 0x472193cbd901ff 0x236c5248b7d1756 0x182c30488b312d2)) (q (w 0x19f40148b37064e 0x23ec0328129023b 0xc3c33e831d0cea 0x34c08e81248667) (w 0x23ec59b83330372 0x19f418e80290cea 0x182446d411d861e 0x47433a88fb0696))) (q (q (w 0x6e208ec30f0cfa 0x22da187cb5301a6 0x22ca18ec8c503fe 0x23e2199c0010036) (w 0x6e219ac11d0c0e 0xcde59b8955050e 0x23ea1a1cb7d0371 0x23e446083330c02)) (q (w 0x2e8450a4333823a 0xd263028968868f 0xd2e52486051165 0x23e41a5834911f1) (w 0x23e419a833315ba 0x23da199c89f023a 0x9c40dc433580ee 0x219c02c875b15fa)))))))) (q (q (q (q (q (q (w 0xa202cc10f084e 0xfc40b443498c0e 0x181445c416d82da 0xd3630680288697) (w 0x1e820cfc19f052d 0xa21b0c4950936 0xd9633b825784ae 0x941d543678666)) (q (w 0xb4e16988ba804b 0x5c21b5c60706cd 0x1b4c0e8436d809e 0x51c222437f8dae) (w 0xa20a3c0e1054e 0x5240ad42a78c22 0x182c30488aa8293 0xe0607f812482b7))) (q (q (w 0xe0e07d835508a1 0x6e21c3c10d0371 0xe1c32b439196ea 0xd1e1a38028873b) (w 0xe761ce81030cad 0x2f040dc803f02d1 0x42452981dd12aa 0xe9e0848ac6873f)) (q (w 0xb6c4aa8a5d0685 0x2a5a1a1c9a101be 0xea626682f502e6 0x38409582910455) (w 0x237a1d7c42704ea 0x2954153c06d054e 0xf1e30483b18cea 0x59407380b10255)))) (q (q (q (w 0x27341e388ab069a 0x5961d8860b14aa 0x25740338b9d00e9 0x1d613f802880cf) (w 0x9fe5b589510701 0x105c20687ff016d 0xd3600583b4816f 0xe0658085fd16a5)) (q (w 0x2ae40778031161d 0x5400882288063 0x8a62de86f481df 0xd321d8c9bf0f11) (w 0x12ac077434d8022 0x105c07743b58942 0x11042f7862e878f 0x2c7a1e4c33b0af6))) (q (q (w 0xb6c01440af815e 0xf2e43c843c85b7 0x9f60d082d904f9 0x4de0b7813702ad) (w 0x55e3068c010051 0xecc4ff810904e9 0x20a40b288230816 0x206c33f881f0cfa)) (q (w 0x5be335882f0c16 0x182c40d831502ad 0x3ac5ad802a82af 0x208408a83bd01b2) (w 0xecc40c83f70c12 0x18ec40e89ff0bc6 0x20bc41481651046 0x4da015c4ad0922))))) (q (q (q (q (w 0x254015811909c2 0x128c0b7888d0ee6 0x207c33e87d5095a 0x182c40d863b0cfe) (w 0xae0ab84910cd6 0x1dcc5b5821d16cd 0x207c015879502ee 0xae305881b0cfe)) (q (w 0x3842028b2f0255 0x13343ca87730766 0xac3d9817302ea 0x20a40b288230922) (w 0x206c33f881f0cfa 0xae335882f0c16 0x20644ab81151691 0x18ec4bc881d0bc6))) (q (q (w 0x36641481651046 0xac30581471035 0x4ac1608b3e81d7 0x1dcc5b5821d024a) (w 0x1e540b981770f66 0x19fc40f802b01d6 0x1eca015c60b1036 0x27fc26687ed0212)) (q (w 0x126c075c93f097e 0x208c2dd881f0f2a 0x3aa08ac82f02ca 0x208c2dd881f0922) (w 0x19ac015882f02ca 0x20a433f860b1036 0x38406c40eb8cfa 0x20bc015811501d6)))) (q (q (q (w 0x207c305881b0cd6 0xae33e88290cfe 0x206440d8b4f0791 0x36640e846b08ca) (w 0x2df408182910dd1 0x109c07082750256 0xeec23f874281d7 0xa44ac884d15d2)) (q (w 0x183440d842702ca 0x2064238881b01d6 0x207c31d80d91452 0xae5a4802b0cfe) (w 0x2d6206cc5bb04dd 0x199c59c402b8056 0x3ae015882b105e 0x2d3208ac02b1679))) (q (q (w 0x180415f41198056 0x181415f41198232 0x51e3508028826f 0x20aa0abc1191039) (w 0x174c1ba802b06d6 0x9d656a815882df 0x219c3eb810d0dd1 0xafc13a881c8583)) (q (w 0xac4158433022a 0xda42c3839484eb 0x5bc1ae82c100ca 0x20ac08a82bf103a) (w 0x5620b7c4330056 0xafc40e821d1492 0x454219802b1056 0x8761ae8b6882b3)))))) (q (q (q (q (q (w 0x564002816f0676 0x207441682750c72 0xac4158115057e 0x2b0c41141158866) (w 0x117422d8623069e 0x12fc26687b30212 0x11dc31587470e52 0x13dc2e980531032)) (q (w 0x3ae015882b01d6 0x13d4248884d0691 0x1d3c391840501d6 0x14c40c84770c56) (w 0x20ac27b85d3022a 0x5a029c4270056 0xac41540178676 0x37e06f80288057))) (q (q (w 0xa2075ca890051 0x14445a9411584da 0x11140188b0f0c5e 0xc621f85fd0bde) (w 0x566223867905a5 0x2409b82ad10a5 0x18ac0df881700a2 0x431d860508de)) (q (w 0x4a42cc831a8013 0x194c078828b05da 0xab40ac84c70f0e 0x11bc00081bf05ba) (w 0x248448887510d82 0x22e2004c0090e8e 0x400481598cce 0x14440b40098c0a)))) (q (q (q (w 0x18ec00481370692 0x272c40b40098002 0xcd440b41378052 0x41a4801b0fd6) (w 0x6560ca802882df 0xa20dfc90f0051 0xb44014426d8502 0xa0616c802884eb)) (q (w 0xa2073c0e70051 0x34c0144285850a 0x38e071802881a7 0xa20ccc1990051) (w 0x9ec014426984d2 0x9ae135802884f7 0xa20cdc19b0051 0x69401441a18342))) (q (q (w 0x6ae13b81aa834b 0xa215fc2e90051 0x266401442c19272 0xb4e4e9802885a3) (w 0xa216cca5d0051 0x248c01442998532 0xba6388802885bb 0xa21a4ca2d0051)) (q (w 0xc14014436b9476 0xe561e08028860b 0xa21d9c5010051 0x202401443bd953a) (w 0xf3654280288783 0xa21ecc7610051 0x2b3401443db95ca 0xfae4c3802887bf))))) (q (q (q (q (w 0xa21f8c4bb0051 0x24b401443f59536 0xfee59b802887f3 0xa21fecbed0051) (w 0x33401443ff9742 0x10065128028819b 0xa2201c5810051 0x1a4c0144409960e)) (q (w 0x105e13b8ba48827 0xa220cc84d0051 0x6ec014431f863e 0x10c64aa80288377) (w 0xa221cc9510051 0x5fc014444995c2 0x112e2ec802882ff 0xa21abc3570051))) (q (q (w 0x99401442cf859e 0x1166441802884cb 0xa222fc8f70051 0x264401444699516) (w 0x3b6076802888db 0xa2028c0510051 0xddc01442898512 0x11de272802886ef)) (q (w 0xa2106c20d0051 0x79c0144479926a 0xbde17b802883cf 0xa2198c2770661) (w 0x734014435986b2 0xe861d08028839b 0x69a1c4c3890051 0x2d4c01441a784ee)))) (q (q (w 0xee61dc802888fb 0xa206dc0db0051 0x32c014448192e2 0x47e13b811e8197) (w 0xa20c1c1830051 0x8f4014407b80f6 0xaee15d8028847b 0xa20bec17d0051)) (w 0x274014406d80da 0x120e5868028813b 0x243cb0f0051 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(1,139099496120360),(4,76473081031380084468555831),(5,119860593524869),(6,594278926082371301625245606023),(7,9335079439123485098071),(8,119860593524871),(9,1040449723704950919),(10,119860593524883),(11,70126147137343280607821992),(13,16979255381),(15,81368692539408),(16,126034243265919892595023877),(17,14647106643980540108804),(18,7637681711578803675270),(20,1474612),(21,11275272232),(24,9187469457735514652820),(25,71335072983978957723697293),(29,76473118411317473239965865),(30,120960574963869),(36,64986515114354796263473287),(37,963883583378350223),(38,8449626716386238996644),(40,1139537714687057972),(41,7933059310782297940008),(43,4868332968210068866360782064042120),(44,8855405546411948171432),(48,812122821652292774044606210053),(51,345768261637986337654366577307038319394974),(54,16912449588),(55,69823915677937124003561619),(58,103366039601204),(61,1031441424602669108),(63,139649050722388),(66,16979877940),(70,15089787958356128948230),(76,609136323133382041685091147919),(77,14094442976435948740702),(78,138552760303668),(80,118211795378312),(85,106390158035981836896362576),(86,12617949331),(87,72845455315074671814230149),(88,117110136184965),(91,68010121084113462272213138),(92,1878015339741216787),(93,71335183677961896652873934),(94,36173581785974233890399839325884244636776370774024),(95,1117024662406365289),(96,1139547059529613432),(98,38386973855489925824380959),(99,9335178530960543686844),(100,421967749017621098016838501415330152333316),(101,1031429330310545460),(102,118207835955252),(105,10000425012),(107,74357535124984168784773257),(108,2576145825246059559571180382060575),(109,117111142899764),(110,990895282651799685),(111,10537312308),(113,10000310324),(115,14295408692),(116,628947897750361596845895303334),(117,1121500773102043188),(118,139102516387892),(119,131956026753228),(126,33618195383758859511485751713352106152208703496209),(127,1080951331877863556),(130,87421107708039),(136,74961333834901890245099640),(137,13872496527367905673257),(138,12013690932),(139,999917328669073543),(140,92367097618472),(141,959380530956247174),(142,16711024712),(143,4787215711312213236697871265628213),(145,1117015866312695895),(151,2150128559605231334346751075393563),(152,314470926191642825358326612016),(155,9335137985366804340788),(156,8080633274370178130068),(157,1139513522008613011),(159,4340886303742731204638001093402653),(161,67),(163,103366039478324),(164,547226323740560419559297925260),(169,1967621539120760195798232924848140),(171,117659019452456),(172,139102449025108),(173,15302557821),(178,2040039),(179,66497967581804913314947220),(181,1135026966690889852),(182,932349587141902486),(183,1139521217985716311),(188,127005875388551),(189,1117009815576559736),(190,11342487604),(191,117111478624308),(192,1144037465621446861),(193,8449455543861774262324),(194,163),(195,9150598491986426708088),(199,1031441426616492201),(200,106389641527148872808505361),(201,74962477438447873416003704),(202,95119098552372),(204,92919806599220),(205,125905424130100),(207,103366241132677),(208,125905692565556),(210,125905155432500),(211,851272699623800885),(212,932341889620869256),(213,1026913085091250229),(214,2150098843603716459575852614696964),(216,111225344864155832655675433),(217,111225344837124888237309997),(219,614073271440084232398845943881),(220,131951194325124),(221,123159597883444),(223,11946663988),(229,16643711061),(230,80273342496820),(231,106390158108042179981795401),(232,80273342496881),(233,1035927981128999046),(235,62871669742819338093822097),(236,126457260597391),(237,100615448461398),(238,14429708424),(239,1724970473886646375),(240,105015642783906),(241,95117487751301),(242,520000640667161553663090387956015116247048),(243,1044961021926613044),(246,950370033166598281),(247,118208171507848),(248,711654512695975969),(249,11437553313092724973609),(251,1144037465621373086),(252,7379454315594744119428),(255,138546787311701),(256,1806001728584532012),(259,37480722248663321169739820),(260,1080966726785761424),(261,37480611392548597035008028),(262,1139536062601035828),(263,4847810366198719481694669007994928),(264,102266259734690),(267,119998505593085112246067204),(268,37480611392548597034950684),(269,117661972242518),(270,968387732828618887),(271,1368199),(273,69219231389185426411004063),(274,125358687854678),(276,2576145823432560149684795973550112),(277,1135025313731870844),(280,14429708436),(281,9150666049822886010953),(282,860283745827127432),(283,1144046262788145329),(284,136903627710633),(285,76170591736445543856177300),(286,123709756710964),(288,57732664949665607428669572),(293,1040449725516660871),(296,1108005919286091926),(299,16912425012),(302,9076829513045654282326),(306,1026941672595103796),(308,12282388532),(309,12550823988),(310,97867541938228),(311,314470019017590703177699950623),(314,12685107252),(317,103915862663220),(318,125906229543085),(319,1080963427042754705),(320,12684992564),(321,9076622340864987152546),(322,103365100077108),(323,14430052487),(324,70126147101307335890772020),(326,314470925933343350887830331423),(327,122060220711091),(328,117112082342021),(330,1008924524165496928),(331,103366241058949),(332,117112082825268),(333,138552827387990),(334,104465886920854),(335,314470925970277389024216031263),(338,103915527094324),(339,16913301628),(341,136903426236500),(343,9335097462319832735945),(346,15385156547615750807578),(347,76473782525628771802038429),(349,117111478427700),(351,139100905775156),(352,120960574963764),(353,60452489762361542775455876),(354,125906632122420),(359,139100503121972),(360,1044930232648269876),(361,103366375276596),(362,16980090932),(363,8449469072804477657236),(364,103363288014900),(365,12684861492),(366,118211795779636),(370,1720444882952577055),(371,255042247670882120859340054550),(372,97868145918004),(373,38386973864503723826855968),(376,1720444882952609823),(379,7932924203346521407540),(380,9298113844446847803421),(381,140200551743650),(382,1031448024424554697),(385,9408956492909435781240),(386,1031422181135917108),(388,127008023134343),(389,117110270763172),(390,712789),(391,72543961707424762402226308),(392,9408965512752537133215),(398,138552828133500),(399,125905423982644),(400,40878466961410820634118651451989622918),(401,887298196832829572),(402,896305396087570564),(403,1080974422159057028),(404,124804368744580),(408,616566985794377865345715175477),(409,16107044936),(410,1031434827734524066),(411,131955825385653),(412,153824911779821020458324547491185597644808),(415,1004404982089474194),(417,131955825221789),(419,7933059321779763331124),(420,74960337616120477553459252),(421,139652204839033),(422,981900731069595794),(427,125906363392052),(428,14295523380),(429,12027736550504854511622),(432,954848891298914397),(434,16174227508),(435,66527970263092),(436,122060220784775),(437,11946467380),(438,8191250689517163757703),(439,963883583378350214),(440,1035941177416278150),(441,1035945575865442438),(443,139104798089268),(444,117112082866309),(445,8486470664937690030214),(447,544757999522153730336105742449),(448,68916630931828705779155076),(449,103366625961301252696891399),(451,1080982118203539588),(452,1080994216388567092),(453,16711950460),(456,1080982117867987076),(458,124807187562548),(460,963850594338021462),(461,963863238788849750),(462,8855477608954727776388),(463,72543592925672274021228703),(464,70427788251393435223883828),(466,923326993851793540),(467,118211393142943),(468,38386973855494323870883869),(469,932334193106534532),(471,1135025317892825212),(472,8855337954478413062225),(473,124805576818740),(474,1139542661952872654),(476,139105066450996),(477,1135030266232430748),(478,9150553400454144229406),(480,8117526748222268145716),(483,8855450585157538005193),(484,1121522215592468628),(485,8449599697538059485390),(486,7896012694752540540980),(488,8855446084306689687696),(489,626473226597592426628607352980),(491,8043748802220925706402),(492,8412517030714137452596),(493,968378385771446324),(494,124826276857160326758129737),(495,139100503048244),(500,1031448024021835924),(501,103366375145524),(504,959377232824000564),(506,118209782210612),(508,959382182840803380),(509,13489971252),(510,1031445275242733620),(511,887312490618208308),(512,1139534415213010996),(513,81922609545268),(516,117109935079476),(521,7748326147773932134452),(523,70126147096801535897665589),(524,120960709206068),(525,4665501443022380666878840074731654),(528,7305658338148367868039),(536,14429610036),(538,89464975227449398050234376),(540,9731874868),(548,959376683135295540),(549,74357424264358146830827572),(551,12618036865563303157782),(553,8892253978219175354504),(556,9076649365211329085492),(557,122060220711062),(559,8449514102203681407028),(560,1013428127551529110),(563,92914571714612),(564,135802303709236),(566,139099228053556),(569,1720444882952609847),(570,1720444882952626235),(571,77078171616918099740000308),(572,9113718510239037587508),(574,8412517030714137411636),(576,117110606028852),(577,137999716352052),(579,116009483796532),(581,77078245444448234050519202),(594,9335169515514481582200),(603,1135030266232471708),(606,299615645240557876847810379808),(618,1013430327111630998),(622,9408956492908697215096),(629,1071984270166769830),(647,106390158108042179712901137),(657,4685968447862754230310),(664,119688342123810798424244268),(671,108202661339699891323461673),(682,1080990367828746281),(692,520008286142058536432497507153451594473534),(720,14905446626656480772125),(729,1135039063399366828),(730,1130524467044843668),(731,1135039063399170220),(742,3023159),(753,4685981958111478079561),(778,92918800089223),(812,9408947487359985402034),(814,2292184663456931943283924251574304),(834,1751936540138848260),(835,3481897),(838,1040435979809554582),(839,1823994134176776196),(843,188574767759422),(845,188574767890526),(846,3547445),(847,1860017436120891414),(849,3547409),(856,3547421),(863,11953940570859454898180),(864,3547433),(866,1783483730447679532),(867,14942340130748496445506),(868,1819512527466643500),(873,8117526762517597233299),(875,8117526762517462917253),(877,3547447),(878,3252551),(879,105014904504479),(888,34156139297190099395354641),(889,3481929),(890,314470019017617729175188652064),(893,14610298737421724516418),(894,954843394345042004),(899,9335169515514951745656),(900,1860038329056813078),(902,3449175),(906,963850593599782998),(913,3514721),(916,3383655),(918,3481959),(926,139100905914530),(927,3481969),(930,1008886589873487968),(940,3416445),(943,136354743689336),(945,38386973837479377283317782),(952,1117012568181407864),(956,102266461036706),(957,122060220833975),(963,12618144956902229598230),(973,1114135),(974,1116993323036344440),(992,1144031963700273247),(996,102266460979345),(1010,89465565527763905669283876),(1020,968374537145360519),(1023,1013429776953188487),(1030,1613957),(1034,846773498512949407),(1035,15302557817),(1049,14429905032),(1057,15237582615368985927702),(1068,106389051208817216625811473),(1077,106389051217824415410806801),(1079,9408965504507206557855),(1082,8412670170691841892436),(1085,1013427028241260745),(1092,963870386419851397),(1102,626464157218677831915835392145),(1136,116558836768798),(1154,954873080286290009),(1156,1008923978503233625),(1158,108313439240333),(1160,3383639),(1163,92919404068999),(1165,1116985626119446648),(1166,1148539965200285846),(1168,3383679),(1170,1116972980930379829),(1171,11437373169657520136199),(1172,1040432130780577942),(1173,959382182840926341),(1175,981885336094474395),(1176,138555176222816),(1181,8456732792),(1186,12617996333166656675859),(1187,139104864944248),(1189,8707894651363880632489),(1197,900801844728102964),(1199,819737051435286580),(1201,1116974629257904180),(1202,136905708314793),(1204,1080945831702069300),(1205,21103786620225480697445307646606786604),(1206,963880279541031001),(1210,136905708085417),(1211,16712007895),(1215,1116980128896811128),(1218,139102651064477),(1220,1116972980930379896),(1223,136354743648309),(1226,7859218307238809895077),(1229,29319919527920164950769686),(1230,29319919509905216215711766),(1233,83021986971678),(1234,812122821762973238486863740936),(1238,13490110609),(1243,3514711),(1245,628941247698974383220349649038),(1248,1724930340235698246),(1249,3449161),(1250,2109610787560546446077945300156424),(1251,2109610786955935926285395525107720),(1255,12618144956902229598278),(1259,8560320698775009263749),(1260,3514697),(1263,8855391997672062066729),(1268,127005875388591),(1274,900799097895395409),(1276,9335097462319832473764),(1278,1031445275242299525),(1282,136354743648341),(1284,9933226007),(1285,594278926303840326245927731336),(1287,13490266260),(1290,118211795779732),(1293,1720444884228038750),(1296,314470925933343368481358725158),(1297,8117414164280441471121),(1311,136353669947512),(1319,572005537026596895),(1321,1228933),(1323,1860056472676524126),(1328,1116972980930379901),(1330,1135043455539413044),(1331,138555109081141),(1335,136353669906485),(1337,136354542321717),(1338,117112082432133),(1339,314470926191642825357856677905),(1341,8855473099851636269140),(1344,1130533264211607716),(1347,125355601207437),(1350,1139540462862303411),(1352,12618144951954359902239),(1353,1116994974048518160),(1363,89465565527763906139070500),(1367,13208337187766832390185),(1368,14093884489946423025695),(1369,7674777890300112208007),(1373,9150589481488032718968),(1387,446504633550722664533097488588155801108486),(1398,8892262985418564313228),(1405,136354475253856),(1407,9150670547930928717944),(1408,8412674679794329354372),(1409,122060220211335),(1410,9372080983420290474079),(1412,2109610787560398804564761391538184),(1416,13614134027244725207072),(1424,13872496541112807792696),(1425,1076486768202145926),(1426,981886983952621719),(1427,106389641527148872808988745),(1429,262463237744553761983627837444),(1433,62871669684270893469147278),(1434,13490094225),(1437,14228455464),(1440,118209782030471),(1445,106389641527148872540069905),(1455,111225344855152483302244369),(1463,118207433212039),(1464,2292184663456931934276724996833312),(1465,14429520007),(1468,9335178527112722612397),(1469,9335178522162772713645),(1470,1212551),(1475,29319845722928918089146390),(1477,86321730297989),(1478,1108003720128938134),(1479,103366958029716727928528918),(1483,1031445275242807497),(1486,120960574963845),(1493,125908377215123),(1497,29319845722928919699775517),(1499,13490380935),(1501,1067474069576982676),(1503,116010960257179),(1510,1031441426750709908),(1511,9335178530960543547549),(1513,9335178527112722751676),(1515,120960574890117),(1516,13490184327),(1517,1108003719927685270),(1522,505136361888344150899965427844),(1524,8560329692229227577479),(1525,1212439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa214bc2970051 0x97401440b18162 0xc2e185802884bb 0xa219bc3370051) (w 0x67c01442d785ae 0xc3e1878028833f 0xa2056c0ad0051 0xe7c0144335866a)) (q (w 0xd0e1a18028873f 0xa213fc27f0051 0x9f401443818702 0x5e13b801684fb) (w 0x22b2014c0310051 0x2282018c8b502ca 0x6de4618901036e 0x51213bc40d078d))) (q (q (w 0x75c15243c7890a 0x113c02a8a0883af 0x1cbc4ec89b706fa 0xd4c2a18405155e) (w 0x240423b886086fb 0x237430685e306fa 0xf3c28d437d8c12 0xd042fe827b0886)) (q (w 0x95457682c2879f 0x4f4108808b0ee2 0x25fc20982b9026a 0x1e72045c989100e) (w 0x182414e88dd06ae 0xf7c17488ff03c2 0x149443081af04d2 0x6ec415854b155e)))) (q (q (q (w 0x1c3c3968353100e 0x9562638a56827b 0x17e407281a70a35 0x27f20d3c43d088a) (w 0x109c43d42b981ca 0x118426a80108587 0x10f4191810d06c6 0x109c5eb80d5030a)) (q (w 0xb0e213843f0586 0x127c00a810308c1 0x92174c2c3094e 0x9621d838f1606) (w 0x94220833d070d 0x9dc1eb846109ae 0x127c213818501de 0x9de17482c3094e))) (q (q (w 0x109c012892b0755 0x135c1b4818506ba 0x9dc20f82e90586 0x61c300816a804b) (w 0x129c13b867b004a 0x9616184a9093e 0x22d20b5ca4f10a5 0x5be453867502de)) (q (w 0x286c0c3c6010061 0xc9c201812484ef 0x1efc161c3fb17b2 0xcf633a88b485d3) (w 0x111c52786791211 0x229a174c33d05d2 0x22d2174c2e9066e 0x6c0ff433d8c02))))) (q (q (q (q (w 0x7fe2f8826c8037 0x189c40380cb04b9 0x976430830d1186 0x9a43fc834905ed) (w 0x9b6313880708b2 0x231212ec25d1409 0xe6c095434981da 0xc6a1aec0e7063e)) (q (w 0xa6c461425384a6 0x22ea1b4c66b0cce 0x2314590867912da 0x7a434386010e9a) (w 0x225402e82ad0ab6 0x230c1d0862e83d3 0x7a21c3c0e708d2 0x19dc14d41e9849a))) (q (q (w 0xa140c481e91182 0x18041a441e981ce 0xe6404882530482 0x2f341c381e90f02) (w 0x9ac38a88550422 0xfac0d281a10bfa 0x1fbc14280750902 0x7a61ae881d01ce)) (q (w 0x268a14dc4910581 0x49421c81db027e 0xd145be81f8827f 0x22ec4608405027e) (w 0x230c14c867f0cfa 0xd74073829b0c02 0xb6c3d18369118e 0x4fe44a82d5118a)))) (q (q (q (w 0x1c540edc0e716f9 0x4fc2fe842b00f6 0x7b4095407b83d2 0x39c03d8bab179a) (w 0x19d4462407b8fde 0x7a633a88c2827f 0x4c20fcc88914a5 0x15142dd840b049a)) (q (w 0xafc06f80748263 0x229c03d88bc8537 0x7a4462860b0c12 0x6d429141e98c1a) (w 0x230c0f4813e857f 0x4fc03d821a827f 0x86e0708bcc83d3 0xb0609383071111))) (q (q (w 0x68c28d822d006d 0x198424582c0806f 0xd7c08d812a8347 0xcec5d581ed071e) (w 0x39c093422d830a 0x109c1168373009e 0xcec1c783970aca 0xb065d5818503da)) (q (w 0xdcc0278437024d 0xe3c1cb8565084e 0x8b40c281ed0676 0x181c53343079756) (w 0xb04183811f0b5e 0xe5c2bd822d069a 0x10a42fc833b031e 0x47e5d5818503da)))))) (q (q (q (q (q (w 0x299a116c3c30971 0x2dc11680170af6 0x6145d58429023e 0x2bfc1e285b6802f) (w 0x1344ba894b032e 0x10a42fc85ef0676 0x384095404d823e 0x2eac0c281ed002e)) (q (w 0xf840054017809a 0x5e3038016809b 0xe4c1e283e10699 0x17e419d857f1296) (w 0x2eac0c281ed0852 0xabc02642c1823e 0x1362fc8393082e 0xed41e281a7018d))) (q (q (w 0x31e21485f5069a 0xafa0d3c1a70c95 0x16ec3e6886105ea 0x49c49d897f0f3a) (w 0x176a157c8f90c76 0xc1e2dd84c71622 0xdc18381a31201 0x1ea40bb824d055e)) (q (w 0x234447c88e70f16 0x17bc303813f1056 0x10dc24885f9084e 0xde2fa81a7095e) (w 0x1ea40bb824d060d 0x234447c88e70f16 0x24ea0d1c13f1056 0x9342ee873b04aa)))) (q (q (q (w 0x234447c88e70f16 0x1674303813f1056 0xf9420883e3006e 0x15ec2bb8565018e) (w 0x5c31d804d0a72 0xfdc0f684270676 0x10a40c2811f016e 0x24ea00bc2c11756)) (q (w 0x124431d84af0346 0x1360df822c806f 0x13201bc3f7006e 0x159401b807b0002) (w 0x10441f083930a72 0xf0c1e4834d081e 0xb0400b83fd01ce 0x109c0f6811f016e))) (q (q (w 0xcec0c285fd0852 0x2acc07740019756 0xcec17e84a70ffe 0x2eac0dc8065172e) (w 0x2fa200bc00106f2 0x11fc11640378aca 0x87422d838f076a 0x136032810d06c6)) (q (w 0x1ee02789ad0849 0x63c1c983bb0786 0xa6201dc57f0076 0x2de19d80010c0e) (w 0x5c02680650075 0x2e5c1bc8bab0372 0xee19d80010436 0x6e400b83e100f5))))) (q (q (q (q (w 0x2e5c1e183791756 0xed4533407b8002 0xeec0d18946818f 0x14e42bd80c70822) (w 0xa641fb807b0726 0x2dc03280370922 0x2eac0dc8017009a 0x410d8b9706f2)) (q (w 0x31a00bc03b0676 0xe5c1c7857b06be 0x6e403280b7002e 0xde419d82991756) (w 0xc9200bc001172e 0xde1cb838d00ca 0xca41c980770661 0x2eac0c283251312))) (q (q (w 0x41bc833b0532 0x5a01dc0170aee 0x442508a670cfa 0x2e5c1e182990076) (w 0xde42bb8037081e 0x61419d8bab0002 0x414c8607002e 0x10a41a640018676)) (q (w 0x71414140178856 0xa7201bc2690896 0x100404e403b8196 0x1360ab86070c02) (w 0x19625782e30dad 0x13440f80530005 0x18044168119103a 0x2dba001cb3b0056)))) (q (q (q (w 0x69414b402b80be 0xe141ea83d6809b 0x22845c788c280a7 0x14e4144887480f7) (w 0x276449855f0006 0x84205bc1990509 0x25e1d18b33012e 0x3e0388073001d)) (q (w 0x1ce1b082f90f55 0x22e2063c40b10b1 0x46642987bf05ca 0x47e09f81e90449) (w 0xc8c14a83631719 0x11e41f883f9004a 0xb741ac817f0002 0x29d45804025884e))) (q (q (w 0x47c012842701ce 0x9d41e380cc804b 0xd641ff832305b6 0x39c11882dd0832) (w 0x55c1a2802482af 0x9608f82dd03b6 0x1b20bfc0e30255 0xb640c7c2d50c16)) (q (w 0x23420ccc8a902fe 0x940cc41a38c0a 0x1b4305833c8333 0x6fe33f8679034f) (w 0x1b20ccc0250332 0x19fc33c843114c2 0x7a616d8284838b 0x1d120f6c2d500e9))))))) (q (q (q (q (q (q (w 0x47c0cc81c50862 0xc25f8a768333 0x17c0318b030f06 0x4341438129112e) (w 0x14e446a88cf0b76 0x25dc33588cb0cfa 0x47c0cc81a302ca 0x95a0ccc0251152)) (q (w 0x6fc0cc41a385aa 0x2c40ab4025804a 0x6fe06f81e88333 0xf6a0cfc281033d) (w 0x5c20e2c10f0602 0x23e047800d062e 0x23f20f4c9f50761 0x217c3d387cb0752))) (q (q (w 0x87601581828437 0x7b6069811503d9 0x7b416a804d0721 0x32c1ed42258cee) (w 0x2a1c024830e845b 0x12613482d3028e 0x3418980910481 0x522048c00500be)) (q (w 0xb64016826503de 0x52606f86fd0306 0xac09089df154d 0x1d443608149021a) (w 0x9ac0c482ad0226 0x241444988b310a6 0xb3c06f829b08da 0x7b416a800301da)))) (q (q (q (w 0x276421a8ad68057 0x1d3c36e84cb0d82 0x44c05e84bd0ea2 0x4c205ec405055a) (w 0x1efc17688ad099a 0x9a41fa83db0026 0x5dc02e80bd10a6 0x22bc01c877f13be)) (q (w 0x32c02440139166 0x1263e4831b0122 0x4c02482250419 0x241444988b90f42) (w 0x13c40a1810d03b6 0xac04282d50006 0x94300806d0c0a 0xb7440b4013823e))) (q (q (w 0x6e41ff8285034a 0xb5408f80130806 0x1814300806d03da 0x39c0ed83468027) (w 0x27433b80128057 0x180403682d50056 0x19dc19b4013823e 0x1b408f80130093)) (q (w 0x1b433386050c02 0x199c12b40138c02 0x13c40dd8136810b 0x4c012860100da) (w 0x6e408686148123 0x2760f682d5016e 0x9bc40b805114f5 0x1e843df840502e6))))) (q (q (q (q (w 0x161205bc8b91166 0x65416881f50386 0x2f60318185102a 0x18144ad80b712bd) (w 0x37c27881bb120a 0x32e1628816816f 0x16c41ca8033045d 0x61440a80bd032a)) (q (w 0x32c3bc403385aa 0x43417b80b70066 0x12404e80e30372 0x61427881bb03da) (w 0x21404882570c52 0x4e012811f0026 0x2374048c60900d9 0x8e403b845f0092))) (q (q (w 0x6ec0ad409d830a 0x6e205bc02509e2 0x18644b240bd80c6 0x18ec05b86830197) (w 0x2de08f802509e2 0xcc3e6817301b1 0x1de40df81b90f52 0xb140cd804d11ce)) (q (w 0x7b416a818500a2 0x13c40dd88b508e2 0x281447c88a1080a 0x22d4480826d10c2) (w 0x6ec05b806d0cea 0x94009809d09e2 0xea412e4033823e 0x7f2028c49708e2)))) (q (q (q (w 0xc7c0cd85791236 0x19f445a8a05013b 0x6ec009803304c2 0x2f92019c02509e2) (w 0x11423181f7067e 0x4840d085fd04d6 0x6fc1bb829b043a 0x228402887a901be)) (q (w 0x262408684f1066e 0x19dc47c804d03da 0x1f34480802b116a 0x16fc03e820680a3) (w 0x1745af865d0152 0x1f6202824d02ee 0x11cc03e82250f15 0x1c8435189210e7e))) (q (q (w 0x13d41db87270e36 0x18ec46e84bf1576 0x22842028163077a 0x234375407d8f52) (w 0x16fc351835b014e 0x271c39385bd0b76 0x5dc02e84ff16e2 0x1f4047878b049a)) (q (w 0xe427887a9092e 0x23e42028163021a 0x47c19b88a108e2 0x2f4a01cc0250026) (w 0x5c42708abb094a 0xb5c0f783b9007e 0xcdc05f803901be 0x2624086867700a2)))))) (q (q (q (q (q (w 0xcc001802503da 0x23740268901100e 0x4c08f802b116a 0x1460158a3e8073) (w 0x1b203ec10f0459 0x4c08f803900a2 0x2360ed81568073 0x23e16a806d147e)) (q (w 0x31420384390f15 0x126c11887cd02e6 0xfec45040a781c6 0x1b43d4808f014e) (w 0x218401c82d505b6 0x9408f88dd00fa 0xe60098901100e 0x2c22053c23504a5))) (q (q (w 0x29c3c5817500ba 0x22842ab8471065e 0x7bc3e684cd0092 0xb6410888b5150e) (w 0xb54106802b052e 0x38c0cf860900da 0x201c0018025023e 0x2622015c50b0026)) (q (w 0x22d2024c103021a 0x2404015808d0c1e 0x4c0198039023e 0x10c421c83908057) (w 0x182c08c40398cfa 0x7c427d871b1242 0x2efa039c1e900e6 0xe7c0b488150412)))) (q (q (q (w 0x12fc13e80730dbe 0x35c58185fd085a 0x1f40868129007e 0xcdc21885890372) (w 0x2341a1806d030a 0x49c2fe80d680e7 0x25dc30c816500ea 0x19d430c807280fb)) (q (w 0xe433e816512ee 0x7dc1e8838e80e7 0x123c029408d88ae 0x2a1c0a0808d051e) (w 0x17f413585890b66 0xa5c16c807d0bee 0x6144bb8147009a 0x67c003803902ca))) (q (q (w 0xb7425b80e30462 0x19f41a18675101a 0x7dc1b8828e800f 0x9ec28d85b70746) (w 0xcdc1b585890bf6 0x67c4068231000e 0x19f4039800501c6 0xac0b2867512ee)) (q (w 0x94278811f0066 0xa3c5918660800f 0x187c1fd83050bee 0x1b43af80e3000a) (w 0xa0440382fb05aa 0x2c0c09440258cd6 0x247422d842f064a 0x19ac40380250092))))) (q (q (q (q (w 0x87c01f8244804b 0xae18c865b0252 0x912019c66b011d 0x74c04f83190cb6) (w 0xbec152806b00d2 0x38c09580050502 0x9427184df0066 0x963358807038a)) (q (w 0x1b40bf8199147d 0xce002866b05aa 0xcc024802b0749 0x13641818145019a) (w 0xbec13a82db09c6 0x19ac40382a50502 0x19842fb836a8057 0x1724015866d073a))) (q (q (w 0xbec152861f004a 0x1c33588070502 0x142012c013023e 0x4c003811f0cd6) (w 0x1c326893b004a 0x25fc0b840078026 0x111c0eb80af0302 0x24c13a82db000e)) (q (w 0xb544038683054a 0x5c0f3808a8027 0x4c20a841d0bca 0x22d44b18001020a) (w 0x2a4c341809d0c16 0x9d436f84f10f16 0x4e16a88ff100e 0x13c40918beb1335)))) (q (q (q (w 0x1ea40bb849b098e 0x2f641fd8988802f 0x258c0dd801707e2 0xb6c00384f1116a) (w 0x240430582d511fe 0x1d7a00bc2d511fe 0xa0447f80170026 0xc34003401385aa)) (q (w 0x962328bb2802f 0x21843d487cd092a 0x86a015c01b11a2 0xccc3d3846b0936) (w 0x43af4033919e 0x4ac01381b88073 0x1d408a803f96fa 0x2b4530404d850a))) (q (q (w 0x13433b806d16fa 0x19f40958285004e 0x126c1d44027809a 0x13643087cd0f52) (w 0x1efa028c605036d 0x72c45a405382d6 0xb540d340738c02 0x9c34081b907e2)) (q (w 0x19fc5078b7d07f6 0x22d4237805280eb 0x2df403c40539126 0x1cc03ec12b0162) (w 0x9c16a806d000e 0x9fa039c0750cfe 0x111c028408b8d02 0x14e02988b880a3)))))))) (q (q (q (q (q (q (q (w 0xfa4281809701dd 0x1a402f83810782 0x144029812b047a 0x1a040c280730116) (w 0x1c33f866f0632 0x9c13a828105b6 0x2c405e405180ea 0xcf2029c12b0892)) (q (w 0x1a0433f805308ce 0x9c16a806d000e 0x9a028c05100ea 0x26542434053831e) (w 0x9a02fc445087e 0x248413b40738346 0xd8426381910e36 0x1d63d088b90efe))) (q (q (w 0x2342045c545053d 0x446e40138026 0x48c01c88b4811b 0xe6480804d0c16) (w 0x225c00181b51441 0x232445480010376 0x232c01986090c16 0x1b416d81650cfa)) (q (w 0x215c17a864d05aa 0x2bec00387c309a6 0x14401382d500da 0x23543358afa809b) (w 0xb540368051009a 0xaec091404d804e 0x1c0c884f90f16 0x40918b86811f)))) (q (q (q (w 0x1d6431e859f11ba 0x5cc45a808f0e3a 0x132407c802b0936 0x1f3447c88610f52) (w 0x1c336866b00e6 0xb5403682db058e 0xae026802700a2 0x7c44d829f10a1)) (q (w 0x2712047c5d30aaa 0x294047840508d6 0x155403c832b00fe 0x12441f880db0812) (w 0xa40e683cd00aa 0x2df4095812503f2 0x1f0421981bb0006 0x5940038447009a))) (q (q (w 0xac02885d30d06 0x224a014c02705aa 0x1d401885e3166a 0xb6c014860b1172) (w 0xac01382d500da 0xe2014c007009a 0x1c01480330cfa 0x9c16a806d05b6)) (q (w 0x1804015804d00a2 0xa601382d500da 0x10cc161827f00f9 0x22ca015c67d0052) (w 0x1c13f860b00ea 0xb6c16a806d0cfa 0xa403980130056 0xce01380510c9a))))) (q (q (q (q (w 0x245c092817d01fd 0x19f401980398052 0x14432680730026 0x22e2019c029004e) (w 0x6ec01c866d08ce 0xcf201cc051000e 0x9c16a806d00a6 0xd4286847c809b)) (q (w 0x17e414c83b30bf6 0xd602680330072 0x5a40b88bbf0cb1 0x239a02ac61d0132) (w 0x22844bf805506fa 0x1d7c2238001060a 0x239a02ac00304f6 0x3429f858d0642))) (q (q (w 0x31c3c5801f0576 0x1d5c3ae87290e46 0x111c46e859f0c7a 0x21840018163058e) (w 0x120c18887a90936 0x23e401a805503fe 0xc5401980390cda 0x9d416a806d0632)) (q (w 0xd64152800705b6 0x1440398013009a 0x162a00fc029004e 0xe2426e851710de) (w 0x102400f8001079e 0x1c01a80550906 0xb54036827505b6 0xa940198039062a)))) (q (q (q (w 0x19b447c804d06b2 0x9c02880290026 0xfec193401f80e6 0x19b400f8123024a) (w 0x14400380730026 0x22e2009c029004e 0x4c335802b0c16 0xb5403680330072)) (q (w 0x6ec0154013804e 0xb54036860b1152 0x7e02880270026 0x4c00f807311a1) (w 0xaac45a401380a2 0x7e039801300a6 0x3ac33e8101007d 0x7c1ac81e10616))) (q (q (w 0xa600980270502 0xf6401b83bb0835 0x11e402f89950476 0x1c22388a10002) (w 0xc2c0dd82db05aa 0xa944f4828103c2 0x9a4013801f06b2 0xae01480730026)) (q (w 0x11dc03f813d139d 0xb54036860911ba 0x239c1a9830b0866 0xd6415289e90052) (w 0x4c1348027003e 0x1c015846b00e6 0x7e039802911a2 0x19fc1ab879d0249)))))) (q (q (q (q (q (w 0x1b43af8013003e 0x7c33f802705aa 0x9c16a806d0c02 0x7e33c82568027) (w 0x7c013c0c114c9 0x1c223801301ce 0x182c4af401f8cfe 0xa607388e10116)) (q (w 0x21943e883610049 0xa446a88b90f5a 0x19d40368bb717b2 0x39c06f80070cd6) (w 0x38c06981d1003e 0x18044b140258026 0xae1a589008053 0x4c012860b0051))) (q (q (w 0xa4333806c8053 0xba412b40298006 0x4c073896310a6 0x77c01d40338ba6) (w 0x131c08588171436 0xc344b188a90066 0x94014802b0b76 0x39c07181d10a8a)) (q (w 0x1c0c2801301a6 0x9a012c003003e 0x474003844706ce 0xdd400980e7004a) (w 0x942338006804b 0x5bc04888aa804f 0x111c0128335004e 0x1c0c2801301ce)))) (q (q (q (w 0x4c0428962804b 0xa61b28968804f 0x258c01388b90bc6 0x39c454802512b6) (w 0x9e003801f0026 0x256c2f1867d12d1 0x1c00f88a9004a 0x7e00980e7004e)) (q (w 0x9c00f866b1171 0x1c186801301ce 0x960318002803f 0x61a013c26902f1) (w 0x4c00b80e7003e 0x1b417481588057 0x22b401388530056 0x39c00b8403003e))) (q (q (w 0x95a015c5d30026 0x9c42985590012 0xc4015895b115a 0x39c00b8403003e) (w 0xc401480070026 0x7c00980e7002e 0x2d41f380a2800f 0x1a4101825b03c6)) (q (w 0x4e30980068013 0x59408480d703b9 0x8ac06b40178c32 0x19a00fc4270522) (w 0x1c8c06584fb0922 0x2ac414687690006 0x228c202883310c6 0x16ec1c58185000e))))) (q (q (q (q (w 0x23a4481867d11f6 0x1f3c0b9866b160a 0xebc3d58427002e 0x22dc4bb801f1262) (w 0x59430c86750026 0x1641468862803f 0x2c1400f89750006 0x19f447d80170f9e)) (q (w 0x109c33589771206 0x19d445b88e91262 0x4c0b280070c32 0x228c00082a68027) (w 0x4fc33e88fb0bc6 0x24c40b288e90c52 0x4c18e866b1206 0x183400340138cea))) (q (q (w 0x1dec09f40138026 0x239a00bc4bf098e 0x192a00fc5430ab2 0x4c49240279502) (w 0x9cc09d4029800e 0xc627081168057 0x322002c0050011 0x157419c4009831a)) (q (w 0xd612c80028067 0xa01bc24f0005 0x984001403984be 0xfe2b380028077) (w 0xa026c56d0005 0x1c4001405184c6 0x15603b800280a7 0xa02cc06b0005)))) (q (q (q (w 0x70c001405f837a 0x19e0e0800280c7 0xa034c1970005 0x7ac001406b833a) (w 0xe0fd800280db 0x99a038c1d50355 0x75403c407383aa 0x1de2e980fc80eb)) (q (w 0x1e631280670a65 0x1a3203ec0670539 0x1e40f0836f009e 0xbb42fd8568809f) (w 0x1c24078829d0546 0x2484488862500ce 0x1fe0128b7280f3 0x275a042c0d50051))) (q (q (w 0x1ae01f850700d6 0x2852045c01d02a9 0x2d045b9408f868a 0x24e0ec81708123) (w 0x12001c04d0005 0x5401440058102 0x145a005c00b0022 0xa2008c5b100d2)) (q (w 0x6ca00ac02500b2 0x2540054025842a 0x13601c831a8017 0x6a411783c50845) (w 0x282a02cc083016a 0xdc2020c0470082 0xa2023c1d906da 0x14c050812b01ca))))))) (q (q (q (q (q (q (w 0x2c059406983e2 0x2e029805108a6 0x14618d85f716f5 0x2062df82490361) (w 0x1bd44b584cb0451 0x101c005878a812b 0x234450400b87ee 0x7e473801f0a76)) (q (w 0x109c06a83090051 0x25e2708222811b 0x2662dd82ed057d 0x10fc5ce807f0109) (w 0x184c042c8b5084e 0x264023409d8922 0xc404b81111202 0x23e400f88e70cce))) (q (q (w 0xd04000809110c2 0x24ec266828c803f 0x184446e801f0f9a 0xa4473809110c2) (w 0x2e7421e80d5011a 0x124445a8427087e 0x27430988f911fe 0x7e47f867711a2)) (q (w 0x22d43d484270079 0x234400f84950936 0x7e0098a730922 0x1b7a018c1850421) (w 0x61439e403d830a 0x2360c281e0808f 0x24a204cc1851139 0x614037409d830a)))) (q (q (q (w 0x27e0c2811a80df 0x13a050c185056d 0x16ec558404f830a 0x1c6c47388611242) (w 0x2f6c27d86230c4e 0x23c4808049099a 0x263c21388f90cce 0x27c11887cd00d2)) (q (w 0x22d4042807f076a 0x23e44508405003e 0xf2a024c8d10c26 0x109c5ed8251076a) (w 0xed404b843c80d3 0x42421383a708b6 0x1fc22a809280ff 0x239c2dd82bf05da))) (q (q (w 0x157408480690c46 0x1fe45a88a111f2 0x13b415c806f0051 0x92c5ed845d076a) (w 0xbaa037c623084e 0x1f3426682f502e6 0x2284202801f00fe 0xdea00fc8f911a2)) (q (w 0x43c048806900de 0x193400f88610c4e 0x20200fc98f116a 0x7a034c1f30b9a) (w 0x18ec024893b0c26 0x263a00fca670f52 0x184c45a80018002 0x19dc539801f0093))))) (q (q (q (q (w 0x2614537401f94ce 0x262200fca67003e 0x7a037c1051716 0x172c027401f8026) (w 0x19c074852f0406 0x13e283803f0c4a 0x1fe09187631201 0x18c018802b0371)) (q (w 0x141c27589f900be 0x482015c03f00d6 0xac275897f00da 0x1fa015c03f00d6) (w 0x230c47c840509e2 0x23fc33388a1003e 0x5e00b894680bf 0x482036c4c7128d))) (q (q (w 0x18c014407f8f3a 0xfc01584eb01aa 0x1a6c3c3402980d6 0x1b406080290b72) (w 0x230c2f188e711fe 0x4ca015c8f9003e 0x1a3c05c814d08f6 0x18e10086c90d5a)) (q (w 0x12e4dd83ed0095 0x25fc008803d0056 0x48c01f806b0a0e 0x24042f188e709e2) (w 0x230c47f80c10cce 0x263c45088f9003e 0x26241d680408057 0x48415e80c3164a)))) (q (q (q (w 0x14c06e8039009a 0x38417184af02be 0x5cc0ba87a90f16 0x304278802b0f9a) (w 0xae02f801f11fe 0x1a7c4a284730359 0x18a020c9111242 0x1e1c385869705de)) (q (w 0x634020871b039e 0x10603484c70316 0x10413c87090d99 0x9e2031c4c706aa) (w 0x1b6c34e89270082 0x131c03184510e26 0x25fc0e484208083 0xb8c06e837f0132))) (q (q (w 0x1e2c248814f0f52 0x1c6c39d8077039e 0x33c2ae86bb0dda 0x3041a7884300c7) (w 0xaa402082e711ce 0x7c46188ff02c6 0x1ea2042c88711de 0x1e2c0a7897f00ca)) (q (w 0xbb403b81cf0096 0x1bcc39f871b00c6 0x1c3c48886970d82 0x30404284510e26) (w 0x193417388e70aba 0x58c1548041098e 0x23fc45084f10246 0x221c477801f1186)))))) (q (q (q (q (q (w 0x17c49d88f9131e 0x5dc3d4402b8056 0xc6c1108a930142 0xa8410282e10bee) (w 0x239c312809d038e 0xbfc480829d0bc6 0xac4308667020e 0x7c47f80c11186)) (q (w 0xae02f88a111f2 0x293c430879d0139 0x5842f1808311ce 0xb8c25780dd1202) (w 0x1ea43c580e10cce 0xac3e6817302ea 0x13c4450812300be 0x7c47f80c11186))) (q (q (w 0x23fc060800111f2 0x4060402b803e 0xaa000c8ff003e 0x2432015c8ff0cee) (w 0x1b4c221815d05be 0xaa020c1350856 0x199c47f402b8c1a 0x5a424480ba80bf)) (q (w 0x191412185cb02e2 0x5c2023c507008e 0xc6c11b83f307de 0xf40258029008e) (w 0x304283803f0022 0x17742d186c88023 0x8439f85bf0d1e 0xac438e87210cba)))) (q (q (q (w 0x1e2c0188b4b02ee 0x91c01c8037006a 0x230c09188ef110e 0x228420284f1003e) (w 0x340bd81208053 0x444c7400d80a6 0x178c47380f90f9a 0x230c02f88f91202)) (q (w 0x7c27880f111fe 0x5409040379142 0x1ea41138058807b 0x5cc32580150f16) (w 0x17dc138849102ea 0xd459384fd0f9a 0x1c6c17f82a305c2 0x19c03e8625013a))) (q (q (w 0x239c01b886100f2 0x3c447c84050bc6 0x1b427881231142 0x230c02f890111fe) (w 0xac47f8677003e 0x540298040806b 0x22d43d480e10242 0x5624884950936)) (q (w 0x1e6a01ac60d0069 0xd6015803500aa 0x1b942ce86bf0de1 0xb41a28685004e) (w 0x16c404440198032 0xad410340278b5e 0x1bc410986ef077e 0x16d4195890d134a))))) (q (q (q (q (w 0x237400c8027179e 0x221c3c5805d0c22 0x48c00d80fb01ea 0xd4034855d09e2) (w 0x57c09681611142 0xb8c461802b01c2 0x23fc00f80c1095e 0x248434381e48037)) (q (w 0x34413c86cd0d9e 0x1bec011805b031a 0x131c15484990926 0xd444e0864e805b) (w 0x1b4c03740378b7a 0x3c417180e10036 0x3e43e688ff0182 0x124400f88c30056))) (q (q (w 0x157401b802c8037 0x221c00d87a9098e 0x13c4091802b11de 0x228401a801f1186) (w 0x48414587e48037 0x2413c80cf0ca6 0x1b0434e892108e6 0x2c9c393871b0db6)) (q (w 0x23bc26380690036 0x1574278812301e2 0x3d401a82a91142 0x251c00f88c30056) (w 0x288a00dc8ff11f2 0x1e2c0b987a901c2 0x1c8c3e6886b09fa 0x26c150876905fe)))) (q (q (q (w 0x5c2d88b79151a 0x144150402d85c2 0x274170862505fe 0x1ea40388058806f) (w 0x2a4c0b98005001e 0x48c43584fd0f16 0x23e420288c309e2 0x81400f80c11142)) (q (w 0x2caa007c7cd05c2 0x1cfc17880610102 0x1c7c39089211386 0x3cc07b800f0e36) (w 0xb446e80370f9a 0x13c409188ef110e 0x18940608017080a 0x178c473809d0426))) (q (q (w 0x23e400f88c31202 0x5b2007c0f11142 0xb617f82a1125e 0x16c068808b1389) (w 0x5cc17886c90d1e 0xb43e680f301ee 0x1ac4490873f0102 0x1ea4393871b0e42)) (q (w 0x1c1c25084af164e 0x274109800f0922 0x24042f188e70c4a 0x48c07888ef110e) (w 0x157420288c309e2 0x30400b88a111f2 0x6c4308667003e 0x183401a802b11fe))))))))) (q (q (q (q (q (q (w 0x6e33b8a66802f 0x5a015c67711fd 0x82a00bc0490036 0x1a5c39f82ef004a) (w 0x210c38d40358e1e 0x1b1c1ee871a806f 0x168424c849309fa 0xfe20284c702a2)) (q (w 0x221c06e80190f15 0x6646e8491116a 0x2f3c019832b0b69 0x1e2c013805d049a) (w 0x228430880188067 0x13c400f88c30246 0xb1c45a80e102c2 0x79200cc491002e))) (q (q (w 0x1b24004868f00b6 0x248439f8473004a 0x1c6c39086db0d82 0x101426381cf0e4e) (w 0x3ec07a80690aba 0x124c17980948013 0xb2c01f81510932 0xfe20284c70592)) (q (w 0x1ac01785b507a5 0x25fc01e404182c2 0x15a01ec0e10da6 0xaf40188b25047e) (w 0xe402680830242 0x1c6c287403180a6 0xc407c87090f16 0x57c020803d0f9a)))) (q (q (q (w 0xfc3d480e102c2 0xb1c47788870922 0x131c2788123002e 0x178c473830d116a) (w 0x240400f88c311f2 0x48c42140319142 0xe600f88c309e2 0x8432a80230a61)) (q (w 0x3418d878b05da 0x23bc44387a90052 0x251418688b5058e 0x237426384730706) (w 0x3c40088233004a 0x2a443e6871d0072 0x1c6c48881231242 0x101427885e311ce))) (q (q (w 0x73c390873f002e 0x240445088f90062 0xf2006c01f1186 0x3425780e10082) (w 0x1c6c4888a910f9a 0x5c1638031039e 0xc3445a84f10246 0x230c47c85e311ce)) (q (w 0x299c4508901003e 0x12440b38014801b 0x38409c800b0156 0x1c8c45a82cd0f52) (w 0xc6c17686530ed2 0xb1c01d84f10246 0x19dc47f84c7002e 0x2404450830d001a))))) (q (q (q (q (w 0xa005c01f1186 0x1e2c0d788e700a6 0x3e4435829300f6 0x1c34391800b0f9a) (w 0x1dac3b287690db6 0xec18d82ed0ca6 0x228400b82c7001a 0x240426384f10246)) (q (w 0x64a001c01f1186 0x3841e980410bee 0x1a0c31280670182 0x13f424881510f52) (w 0x13c03c871b039e 0x23e420285e311ce 0x13c409188a1058e 0x2e4618901098e))) (q (q (w 0x1e2c029800500fd 0x1c8c45a886b01c2 0x194c3e687690c26 0xc6c17682ff011a) (w 0xec01582cd0f52 0xb1c00188610016 0x13c409188a1002e 0x7c4618901098e)) (q (w 0x131c01a844c8007 0xfc034855d080a 0x48c001888711de 0x230c450801709e2) (w 0x14da002c901003e 0x8642f582b3041e 0x141c0138033179e 0x10c126861111ba)))) (q (q (q (w 0x643c58075008a 0x3d407d806f0242 0x1b4c0b0800501e2 0x124401f87a901c2) (w 0x5c16388ef110e 0xc3445a82a9098e 0x13c40918a4f0f9a 0x239c00180690aba)) (q (w 0x240400f88c30bc6 0xda002c8ff1142 0x221c00281cf0012 0x13c4091801711de) (w 0x2404154801f1186 0x23e430688a10006 0x5444ce40058036 0x5e2004c405098e))) (q (q (w 0x21c0418075151a 0x58404e81211776 0x17f44f480728017 0xbc04684430636) (w 0x2c3ce80dd010e 0x243d480e102c2 0x5c1638491001e 0x218400184f10246)) (q (w 0x23e42f188e7000a 0x23fc06088a11202 0x54a004c01f1186 0x2714196801d025e) (w 0x5cc10b805b01a2 0x1c1c250802d0f9a 0x52c38480f1001e 0x20401286c50416)))))) (q (q (w 0x24841ee873f08ea 0x73c38d87211222 0x221c47f80c10012 0x13c4091801711de) (w 0xc2ae8405098e 0x23e42f188e70c4a 0x2284480801f1186 0x1a0a001c00510c2)) (q (w 0x6c27880030c76 0xc326893a8007 0x630680010c1a 0x4c0008a7311a1) (w 0x70c0e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4009,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2023,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z285,Z4094,Z285,Z285⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2307 101),(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u76 Z541 76),Z4166,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u96 Z1586 96),(R u128 Z2469 128),Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),Z1847,Z2691,Z3908⟩⟩,⟨⟨⟨Z61,Z4026,Z61,Z61⟩,(R u85 Z1106 85),Z2055,(R u121 Z3038 121)⟩,⟨⟨(R Z349 u69 69),Z4111,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1390 u92 92),Z2361,Z3390⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u49 49) u59 59),Z3761⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),Z2765,Z3950⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R (R Z2167 u108 108) u122 122),Z3193⟩,⟨⟨(R u65 Z441 65),Z4129,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1490 85),Z2383,Z3515⟩,⟨(R Z665 u69 69),Z1755,Z2652,Z3830⟩,⟨Z971,(R u101 Z1932 101),Z2832,Z3971⟩⟩,⟨⟨⟨Z174,Z4062,Z174,Z174⟩,(R u96 Z1226 96),(R Z2221 u108 108),Z3263⟩,⟨⟨(R u76 Z498 76),Z4147,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u96 Z1541 96),Z2426,Z3613⟩,⟨(R Z723 u80 80),Z1799,Z2674,Z3881⟩,⟨Z1011,(R u101 Z1985 101),Z2888,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),Z2030,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z296 u69 69),Z4098,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1347,(R u101 Z2317 101),Z3319⟩,⟨(R u76 Z545 76),Z1591,Z2537,Z3716⟩,⟨Z883,Z1856,Z2696,Z3914⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),(R u121 Z2096 121),Z3052⟩,⟨⟨Z379,Z4115,Z379,Z379⟩,Z1396,Z2367,Z3424⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R u101 (R u65 Z1704 65) 101),Z2630,Z3784⟩,⟨Z932,(R u101 Z1892 101),Z2790,Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,Z2188,Z3204⟩,⟨⟨(R u65 Z449 65),Z4133,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1506,Z2389,Z3524⟩,⟨(R Z670 u69 69),Z1761,Z2656,Z3860⟩,⟨Z981,(R u101 Z1936 101),Z2850,Z3976⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4080,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u121 Z1265 121),Z2226,(R u128 Z3296 128)⟩,⟨⟨Z502,Z4152,Z502,Z502⟩,Z1545,Z2430,Z3645⟩,⟨(R Z771 u80 80),Z1809,Z2678,Z3885⟩,⟨Z1015,(R u101 Z1995 101),Z2908,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2044,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z332,Z4102,Z332,Z332⟩,(R (R Z1365 u25 25) u59 59),Z2329,Z3327⟩,⟨Z551,Z1599,Z2583,Z3722⟩,⟨Z903,Z1867,(R u37 (R u21 Z2710 21) 37),Z3940⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4034,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),Z2112,(R u121 Z3132 121)⟩,⟨⟨(R Z403 u80 80),Z4119,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1447,Z2375,Z3458⟩,⟨Z622,Z1728,Z2643,Z3816⟩,⟨Z941,(R u101 Z1898 101),Z2797,Z3962⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4053,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,(R Z2195 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z476,Z4138,Z476,Z476⟩,(R u96 Z1527 96),Z2399,Z3570⟩,⟨Z687,Z1770,Z2660,Z3864⟩,⟨Z985,(R u101 Z1940 101),Z2856,Z3980⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4084,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1277 121),Z2234,(R u128 Z3301 128)⟩,⟨⟨Z512,Z4157,Z512,Z512⟩,Z1569,Z2435,Z3654⟩,⟨(R Z775 u80 80),Z1814,Z2682,Z3899⟩,⟨Z1027,(R u101 Z1999 101),(R u121 Z2938 121),Z3999⟩⟩⟩,⟨⟨⟨⟨Z35,Z4022,Z35,Z35⟩,(R u21 Z1081 21),Z2049,(R u121 Z3028 121)⟩,⟨⟨Z343,Z4106,Z343,Z343⟩,Z1386,Z2344,Z3335⟩,⟨Z557,(R u128 (R u96 Z1647 96) 128),(R Z2591 u122 122),Z3756⟩,⟨Z923,(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101),Z3945⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R u85 Z1166 85),Z2152,Z3155⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4123,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1481 85),Z2379,Z3505⟩,⟨Z648,Z1750,Z2647,Z3825⟩,⟨Z967,(R u37 Z1907 37),Z2806,Z3967⟩⟩,⟨⟨⟨Z154,Z4057,Z154,Z154⟩,(R u96 Z1219 96),(R Z2217 u108 108),(R u128 Z3240 128)⟩,⟨⟨Z492,Z4143,Z492,Z492⟩,(R u96 Z1537 96),Z2420,Z3578⟩,⟨Z715,Z1788,Z2664,Z3874⟩,⟨Z995,(R u37 Z1959 37),(R Z2881 u64 64),Z3984⟩⟩,⟨⟨⟨Z190,Z4088,Z190,Z190⟩,(R Z1309 u25 25),Z2276,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z531,Z4162,Z531,Z531⟩,(R u96 Z1582 96),(R Z2458 u64 64),Z3663⟩,⟨(R (R Z798 u12 12) u32 32),Z1839,Z2686,Z3904⟩,⟨(R Z1039 u92 92),Z2016,(R u121 Z2942 121),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),Z2025,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z287,Z4095,Z287,Z287⟩,(R Z1339 u122 122),(R u101 Z2310 101),(R u128 Z3311 128)⟩,⟨⟨(R u76 Z542 76),Z4167,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 Z1587 96),(R u128 Z2475 128),Z3680⟩,⟨(R u85 (R u65 Z868 65) 85),Z1848,Z2693,Z3909⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),Z2058,(R u121 Z3039 121)⟩,⟨⟨(R Z352 u69 69),Z4112,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1391 u92 92),Z2362,Z3399⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u49 49) u59 59),Z3762⟩,⟨Z928,(R u101 Z1889 101),Z2766,Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),(R Z2168 u122 122),(R u128 Z3198 128)⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1493 85),Z2385,Z3519⟩,⟨(R Z666 u69 69),Z1757,Z2653,Z3832⟩,⟨Z972,(R u101 Z1933 101),Z2837,Z3972⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4063,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1227,Z2222,(R u128 Z3291 128)⟩,⟨⟨(R u76 Z499 76),Z4149,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u96 Z1542 96),Z2427,Z3620⟩,⟨Z724,Z1800,Z2675,Z3882⟩,⟨Z1012,(R u101 Z1986 101),(R u128 Z2900 128),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),Z2031,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R Z298 u69 69),Z4099,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1358,(R u101 Z2320 101),Z3321⟩,⟨(R u76 Z546 76),Z1592,Z2541,Z3718⟩,⟨Z894,Z1860,Z2698,Z3915⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4031,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1111 85),(R u121 Z2100 121),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z385,Z4116,Z385,Z385⟩,Z1398,Z2372,Z3427⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z1712,Z2639,Z3787⟩,⟨Z933,(R u101 Z1894 101),Z2791,Z3959⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1195,(R (R Z2191 u41 41) u59 59),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4134,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1517,Z2390,Z3525⟩,⟨Z671,Z1762,Z2657,Z3861⟩,⟨Z982,(R u101 Z1937 101),Z2851,Z3977⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4081,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1268 121),Z2228,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z503,Z4153,Z503,Z503⟩,Z1546,Z2431,Z3651⟩,⟨(R Z772 u80 80),Z1810,Z2679,Z3886⟩,⟨Z1018,(R u101 Z1996 101),(R u121 Z2935 121),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2046,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,(R (R Z1367 u25 25) u59 59),Z2333,Z3328⟩,⟨Z554,Z1605,Z2586,Z3724⟩,⟨Z906,(R Z1868 u108 108),(R u37 (R u21 Z2716 21) 37),Z3942⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2117,(R u121 Z3138 121)⟩,⟨⟨(R Z404 u80 80),Z4120,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u21 Z1449 21),Z2376,Z3469⟩,⟨(R Z642 u5 5),Z1735,Z2644,Z3817⟩,⟨Z944,(R u101 Z1901 101),Z2801,Z3963⟩⟩,⟨⟨⟨Z139,Z4054,Z139,Z139⟩,(R u96 Z1216 96),(R (R Z2196 u41 41) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u76 Z488 76),Z4139,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u96 Z1530 96),Z2401,Z3572⟩,⟨Z693,Z1773,Z2661,Z3866⟩,⟨Z986,(R u101 Z1941 101),Z2859,Z3981⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4085,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 Z1280 121),Z2235,(R u128 Z3302 128)⟩,⟨⟨Z525,Z4159,Z525,Z525⟩,Z1571,Z2444,Z3656⟩,⟨Z781,Z1817,Z2683,Z3900⟩,⟨Z1031,(R u101 Z2000 101),(R u121 Z2939 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4023,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),Z2050,(R u121 Z3029 121)⟩,⟨⟨Z344,Z4107,Z344,Z344⟩,Z1387,Z2345,Z3337⟩,⟨Z558,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2592 u122 122),Z3758⟩,⟨Z924,(R u37 Z1874 37),(R u101 (R u85 Z2746 85) 101),Z3947⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),Z2161,Z3158⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1482 85),Z2380,Z3508⟩,⟨Z656,Z1752,Z2648,Z3826⟩,⟨Z968,(R u37 Z1910 37),Z2811,Z3968⟩⟩,⟨⟨⟨Z157,Z4058,Z157,Z157⟩,(R u96 Z1222 96),(R Z2218 u108 108),(R u128 Z3245 128)⟩,⟨⟨Z495,Z4144,Z495,Z495⟩,(R u96 Z1538 96),Z2421,Z3579⟩,⟨(R Z718 u80 80),Z1791,Z2665,Z3875⟩,⟨Z1001,(R u37 Z1961 37),(R Z2884 u64 64),Z3985⟩⟩,⟨⟨⟨Z258,Z4089,Z258,Z258⟩,Z1319,(R u37 Z2285 37),(R u128 Z3307 128)⟩,⟨⟨Z532,Z4163,Z532,Z532⟩,(R u96 Z1583 96),(R Z2459 u64 64),Z3665⟩,⟨Z830,Z1842,Z2687,Z3905⟩,⟨(R Z1040 u92 92),Z2017,(R u121 Z2943 121),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),Z2028,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z288,Z4096,Z288,Z288⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2311 101),Z3317⟩,⟨(R u76 Z543 76),(R u96 Z1588 96),(R (R Z2483 u80 80) u108 108),Z3707⟩,⟨(R u85 (R u65 Z873 65) 85),Z1850,Z2694,Z3911⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),Z2061,(R u121 Z3040 121)⟩,⟨⟨Z353,Z4113,Z353,Z353⟩,(R Z1392 u92 92),Z2365,Z3403⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u49 49) u59 59),Z3763⟩,⟨Z929,(R u101 Z1890 101),Z2769,Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,(R (R Z2169 u108 108) u122 122),(R u128 Z3199 128)⟩,⟨⟨(R u65 Z446 65),Z4131,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1496,Z2387,Z3521⟩,⟨(R Z668 u69 69),Z1758,Z2654,Z3854⟩,⟨Z979,(R u101 Z1934 101),Z2838,Z3973⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4064,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u96 Z1228 96),Z2224,(R u128 Z3292 128)⟩,⟨⟨(R u76 Z500 76),Z4150,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1543,Z2428,Z3632⟩,⟨Z730,Z1801,Z2676,Z3883⟩,⟨Z1013,(R u101 Z1987 101),(R u128 Z2902 128),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1069 85),Z2042,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R Z326 u5 5),Z4100,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1363 u25 25) u59 59),(R u101 Z2322 101),Z3322⟩,⟨(R u76 Z547 76),Z1596,Z2577,Z3719⟩,⟨Z897,(R Z1865 u108 108),Z2699,Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R u121 Z2102 121),(R u128 Z3083 128)⟩,⟨⟨(R Z400 u80 80),Z4117,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1403,Z2373,Z3446⟩,⟨Z618,Z1725,Z2641,Z3789⟩,⟨Z934,(R u101 Z1895 101),Z2792,Z3960⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1201,(R (R Z2193 u41 41) u59 59),Z3211⟩,⟨⟨Z455,Z4136,Z455,Z455⟩,Z1519,Z2392,Z3563⟩,⟨Z675,Z1763,Z2658,Z3862⟩,⟨Z983,(R u101 Z1938 101),Z2852,Z3978⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4082,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u121 Z1271 121),Z2229,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨Z504,Z4155,Z504,Z504⟩,Z1553,Z2432,Z3652⟩,⟨(R Z773 u80 80),Z1811,Z2680,Z3896⟩,⟨Z1021,(R u101 Z1997 101),(R u121 Z2936 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),Z2047,(R u121 Z3026 121)⟩,⟨⟨Z335,Z4104,Z335,Z335⟩,Z1384,Z2341,Z3330⟩,⟨Z555,(R u128 (R u96 Z1636 96) 128),(R Z2588 u122 122),Z3737⟩,⟨Z920,(R Z1869 u108 108),(R u101 (R u85 Z2736 85) 101),Z3943⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R Z2139 u41 41),(R u121 Z3144 121)⟩,⟨⟨(R Z405 u80 80),Z4121,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1470 u25 25) u61 61),Z2377,Z3470⟩,⟨Z645,Z1737,Z2645,Z3820⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),Z2802,Z3964⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R u96 Z1217 96),Z2213,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z489 76),Z4140,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1533,Z2409,Z3575⟩,⟨Z697,Z1774,Z2662,Z3868⟩,⟨Z989,Z1957,Z2865,Z3982⟩⟩,⟨⟨⟨Z186,Z4086,Z186,Z186⟩,Z1282,Z2237,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z528,Z4160,Z528,Z528⟩,Z1572,(R Z2456 u64 64),Z3658⟩,⟨Z786,Z1818,Z2684,Z3901⟩,⟨(R Z1036 u92 92),Z2009,(R u121 Z2940 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4024,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1103 85),Z2053,(R u121 Z3036 121)⟩,⟨⟨Z346,Z4109,Z346,Z346⟩,(R Z1388 u92 92),Z2354,Z3339⟩,⟨Z564,Z1659,(R Z2593 u122 122),Z3759⟩,⟨Z925,(R u37 Z1875 37),Z2753,Z3948⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R (R Z2164 u108 108) u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4125,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1487 85),Z2381,Z3512⟩,⟨Z657,Z1753,Z2649,Z3828⟩,⟨Z969,(R u37 Z1911 37),Z2814,Z3969⟩⟩,⟨⟨⟨Z160,Z4060,Z160,Z160⟩,Z1224,(R Z2219 u108 108),(R u128 Z3247 128)⟩,⟨⟨(R u76 Z496 76),Z4145,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u96 Z1539 96),Z2424,Z3591⟩,⟨(R Z719 u80 80),Z1796,Z2666,Z3878⟩,⟨Z1006,(R u37 Z1971 37),(R Z2885 u64 64),Z3986⟩⟩,⟨⟨⟨Z261,Z4090,Z261,Z261⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2299 u41 41) u61 61),(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R Z533 u12 12),Z4164,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u96 Z1584 96),(R Z2460 u64 64),Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),Z1843,Z2688,Z3906⟩,⟨(R Z1041 u92 92),Z2019,(R u121 Z2944 121),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),Z2029,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z290,Z4097,Z290,Z290⟩,Z1341,(R u101 Z2316 101),Z3318⟩,⟨(R u76 Z544 76),(R u96 Z1589 96),(R u121 Z2516 121),Z3708⟩,⟨(R u85 (R u65 Z875 65) 85),Z1854,Z2695,Z3913⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨⟨Z378,Z4114,Z378,Z378⟩,Z1393,Z2366,Z3422⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u101 (R u65 Z1703 65) 101),(R Z2619 u59 59),Z3764⟩,⟨Z930,(R u101 Z1891 101),Z2778,Z3957⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,Z2170,(R u128 Z3200 128)⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1500,Z2388,Z3522⟩,⟨(R Z669 u69 69),Z1760,Z2655,Z3858⟩,⟨Z980,(R u101 Z1935 101),Z2839,Z3974⟩⟩,⟨⟨⟨Z177,Z4079,Z177,Z177⟩,Z1231,Z2225,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u76 Z501 76),Z4151,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1544,Z2429,Z3633⟩,⟨Z762,Z1808,Z2677,Z3884⟩,⟨Z1014,(R u101 Z1988 101),(R u128 Z2903 128),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1073 85),Z2043,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z331,Z4101,Z331,Z331⟩,(R (R Z1364 u25 25) u59 59),Z2325,Z3325⟩,⟨(R u76 Z548 76),Z1597,Z2580,Z3721⟩,⟨Z898,(R Z1866 u108 108),Z2700,Z3917⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4033,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R u121 Z2106 121),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R Z401 u80 80),Z4118,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1409,Z2374,Z3452⟩,⟨Z621,Z1726,Z2642,Z3791⟩,⟨Z936,(R u101 Z1896 101),Z2796,Z3961⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1213 96),(R (R Z2194 u41 41) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z459,Z4137,Z459,Z459⟩,(R Z1524 u32 32),Z2394,Z3568⟩,⟨Z684,Z1765,Z2659,Z3863⟩,⟨Z984,(R u101 Z1939 101),Z2854,Z3979⟩⟩,⟨⟨⟨Z183,Z4083,Z183,Z183⟩,(R u121 Z1274 121),Z2231,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z505,Z4156,Z505,Z505⟩,Z1566,Z2433,Z3653⟩,⟨(R Z774 u80 80),Z1813,Z2681,Z3897⟩,⟨Z1022,(R u101 Z1998 101),(R u121 Z2937 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1080 21),Z2048,(R u121 Z3027 121)⟩,⟨⟨Z336,Z4105,Z336,Z336⟩,Z1385,Z2342,Z3333⟩,⟨Z556,(R u128 (R u96 Z1641 96) 128),(R Z2589 u122 122),Z3746⟩,⟨Z922,(R Z1870 u108 108),(R u101 (R u85 Z2742 85) 101),Z3944⟩⟩,⟨⟨⟨Z87,Z4038,Z87,Z87⟩,(R u85 Z1159 85),Z2150,(R u121 Z3150 121)⟩,⟨⟨(R u1 Z408 1),Z4122,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1475 85),Z2378,Z3491⟩,⟨Z647,Z1749,Z2646,Z3823⟩,⟨Z959,Z1905,Z2803,Z3965⟩⟩,⟨⟨⟨Z151,Z4056,Z151,Z151⟩,Z1218,Z2214,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z491,Z4141,Z491,Z491⟩,Z1536,Z2413,Z3577⟩,⟨Z706,Z1785,Z2663,Z3873⟩,⟨Z994,Z1958,(R Z2880 u64 64),Z3983⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4087,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1288,Z2240,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z530,Z4161,Z530,Z530⟩,(R u96 Z1580 96),Z2457,Z3661⟩,⟨Z792,Z1822,Z2685,Z3902⟩,⟨(R Z1037 u92 92),Z2011,(R u121 Z2941 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4025,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),Z2054,(R u121 Z3037 121)⟩,⟨⟨(R Z348 u69 69),Z4110,(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1389 u92 92),Z2356,Z3341⟩,⟨(R u76 Z593 76),(R u37 (R u1 Z1666 1) 37),Z2594,Z3760⟩,⟨Z926,(R u37 Z1876 37),Z2764,Z3949⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4042,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1169 85),(R (R Z2166 u108 108) u122 122),(R u128 Z3188 128)⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1488 85),Z2382,Z3514⟩,⟨Z660,Z1754,Z2650,Z3829⟩,⟨Z970,(R u37 Z1913 37),Z2815,Z3970⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4061,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u96 Z1225 96),(R Z2220 u108 108),Z3252⟩,⟨⟨(R u76 Z497 76),Z4146,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u96 Z1540 96),Z2425,Z3602⟩,⟨(R Z720 u80 80),Z1798,Z2667,Z3880⟩,⟨Z1010,Z1983,(R u128 Z2887 128),Z3990⟩⟩,⟨⟨⟨Z284,Z4092,Z284,Z284⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2304 101),(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u76 Z539 76),Z4165,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u96 Z1585 96),(R Z2461 u64 64),Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),Z1844,Z2689,Z3907⟩,⟨(R u21 Z1044 21),Z2022,(R (R u121 Z2945 121) u122 122),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
