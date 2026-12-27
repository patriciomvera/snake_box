import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (lf 1026919682631049348) (lf 113812943986823) (lf 16712016103)) (node (node (lf 110512261243017) (lf 15771861020) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 8707854109071898083468) (lf 811091)) (node (node (lf 117108525670533) (lf 125356540198966) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 122060287959250) (lf 3178773)) (node (node (lf 4228112411) (lf 16644923512) (lf 4228112411) (lf 4228112411)) (lf 106115691307167) (lf 14967038159) (lf 3375433))) (node (node (node (lf 4630814725) (lf 3342721) (lf 4630814725) (lf 4630814725)) (lf 127004935774343) (lf 12101532526851584983048) (lf 909419)) (node (node (lf 96217938911367) (lf 136350046027806) (lf 96217938911367) (lf 96217938911367)) (lf 7449468943) (lf 16040714383) (lf 16712007896)) (node (node (lf 3691241491) (lf 138551351017536) (lf 3691241491) (lf 3691241491)) (lf 104465887019174) (lf 1117012018962530456) (lf 3522847)) (node (lf 4362346527) (lf 12953575585) (lf 15504023779) (lf 3473749))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 97318121824421) (lf 745549) (lf 16980484269)) (node (node (lf 172051) (lf 100066832859176) (lf 172051) (lf 172051)) (lf 26941055115281) (lf 6107603027) (lf 139105000063196)) (node (node (lf 119307817394325) (lf 16913031292) (lf 119307817394325) (lf 119307817394325)) (lf 12953542813) (lf 14967070875) (lf 3195179)) (node (lf 88521223381137) (lf 46734143692805) (lf 1892455) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 136349643374616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433773) (lf 5436448837) (lf 16040960233)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 12953460881) (lf 1531270608053633044) (lf 3227907)) (node (node (lf 87421711769747) (lf 125358687682646) (lf 87421711769747) (lf 87421711769747)) (lf 1135012671697354908) (lf 121510733455517) (lf 3408183)) (node (lf 55528088969221) (lf 7822338331541218279556) (lf 1071983720075411622) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 30239321546759) (lf 127008023109831) (lf 16712016101)) (node (node (lf 15944059559941) (lf 92369580261406) (lf 15944059559941) (lf 15944059559941)) (lf 1417357) (lf 6375989319) (lf 2056419)) (node (node (lf 7822230220957885309074) (lf 136351656640566) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 169328347856916) (lf 119311441764553) (lf 3408153)) (node (lf 86441664369572614550798350) (lf 12819325111) (lf 1004422578034032798) (lf 3490121))) (node (node (node (lf 11074117765) (lf 9663963152) (lf 11074117765) (lf 11074117765)) (lf 819750800968704134) (lf 128106595147913) (lf 1958123)) (node (node (lf 927837191354310790) (lf 12214255651) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226791) (lf 5436448841) (lf 8389615675)) (node (node (lf 5838725127) (lf 14228676692) (lf 5838725127) (lf 5838725127)) (lf 104465887019174) (lf 6376104027) (lf 3309861)) (node (lf 2214830097) (lf 565315) (lf 13134568226422340206660) (lf 3408215))) (node (node (node (lf 13356032135) (lf 98966247473176) (lf 13356032135) (lf 13356032135)) (lf 128104447385737) (lf 12175328519692063703106) (lf 130307497500845)) (node (node (lf 945853788618653843) (lf 109962437656616) (lf 945853788618653843) (lf 945853788618653843)) (lf 106114751783081) (lf 14430150867) (lf 16779165918)) (node (node (lf 118757994471572) (lf 126457259802696) (lf 118757994471572) (lf 118757994471572)) (lf 16980074653) (lf 8389369947) (lf 3326251)) (node (lf 725166411895472272) (lf 97926090784102505085681668) (lf 13208364209916567371814) (lf 3375461))) (node (node (node (lf 110510650499207) (lf 92369446043676) (lf 110510650499207) (lf 110510650499207)) (lf 1925295) (lf 7315497029) (lf 16040927409)) (node (node (lf 83417800140907063963435012) (lf 125356405981236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959857203) (lf 990910679573217476) (lf 3326211)) (node (node (lf 120407060603027) (lf 136353804124246) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 139103053717661) (lf 3359035)) (node (lf 99517413531813) (lf 47834058006599) (lf 57731273498665) (lf 3244399)))) (node (node (node (node (lf 106662426886276) (lf 3391869) (lf 106662426886276) (lf 106662426886276)) (lf 56628540137479) (lf 7896134315035445444742) (lf 136904835899561)) (node (node (lf 86321394720901) (lf 10603749406) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 14027448519) (lf 1859763)) (node (node (lf 3691192339) (lf 109964048269376) (lf 3691192339) (lf 3691192339)) (lf 99517816152213) (lf 119311441666201) (lf 3522841)) (node (lf 999903581619609754) (lf 12819292319) (lf 778321) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 105562780467216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 119311039013001) (lf 68726792429645)) (node (node (lf 26940249612297) (lf 14227767331) (lf 26940249612297) (lf 26940249612297)) (lf 16040583343) (lf 14027448465) (lf 16980599003)) (node (node (lf 10256777031044749737990) (lf 15302418532) (lf 10256777031044749737990) (lf 10256777031044749737990)) (lf 11585104751532957909018) (lf 6376087579) (lf 3326247)) (node (lf 4362346521) (lf 1614019) (lf 130307766132901) (lf 3359067))) (node (node (node (lf 40134925950983) (lf 13087473688) (lf 40134925950983) (lf 40134925950983)) (lf 1044928033423917192) (lf 1925325) (lf 1958119)) (node (node (lf 29139004465171) (lf 126455112319016) (lf 29139004465171) (lf 29139004465171)) (lf 11879702673) (lf 14430134419) (lf 137454927200446)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (lf 12953428125) (lf 8389369941) (lf 3309875)) (node (lf 319523) (lf 125907840344261) (lf 131407277777095) (lf 3506533))) (node (node (node (lf 92918464454789) (lf 10469531676) (lf 92918464454789) (lf 92918464454789)) (lf 3288703013) (lf 14027432133) (lf 130857723297968)) (node (node (lf 117108525670547) (lf 136351522422836) (lf 117108525670547) (lf 117108525670547)) (lf 92484965266054652776169490) (lf 990910679573102740) (lf 3514795)) (node (node (lf 1286173) (lf 15772450916) (lf 1286173) (lf 1286173)) (lf 34638576148511) (lf 1826911) (lf 3440961)) (node (lf 125906229469349) (lf 47833655336967) (lf 66527500738633) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 96218610196615) (lf 44535120453701) (lf 15638012073)) (node (node (lf 43432789811215) (lf 117658348077086) (lf 43432789811215) (lf 43432789811215)) (lf 4228243495) (lf 16040714439) (lf 25233924200)) (node (node (lf 5838725145) (lf 126456722931776) (lf 5838725145) (lf 5838725145)) (lf 3691405351) (lf 136903762026649) (lf 3391773)) (node (lf 18144022470673) (lf 4362592305) (lf 1585318752055590944) (lf 3342673))) (node (node (node (lf 319495) (lf 125353990062096) (lf 319495) (lf 319495)) (lf 89464347790445215167578120) (lf 8560262138234951729288) (lf 16980484325)) (node (node (lf 7674638247921714299016) (lf 1925155) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 14027399313) (lf 2072701)) (node (node (lf 2214797333) (lf 1597547) (lf 2214797333) (lf 2214797333)) (lf 2056379) (lf 16846135515) (lf 3457321)) (node (lf 106113677910173) (lf 1613893) (lf 1062977070778040484) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 125354526933016) (lf 22541666230281) (lf 22541666230281)) (lf 483373) (lf 1794243) (lf 1958063)) (node (node (lf 46731190542357) (lf 138549740404776) (lf 46731190542357) (lf 46731190542357)) (lf 12953460909) (lf 51132995510293) (lf 211114555015232)) (node (node (lf 50029725442067) (lf 14227955796) (lf 50029725442067) (lf 50029725442067)) (lf 16980025517) (lf 68725718556749) (lf 3473717)) (node (lf 29140078370853) (lf 125907571875973) (lf 1071984270166999238) (lf 3457383))) (node (node (node (lf 110512261111941) (lf 117658213859356) (lf 110512261111941) (lf 110512261111941)) (lf 7315234853) (lf 15906480325) (lf 129757943038128)) (node (node (lf 117108525703317) (lf 13087719478) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 1540282755446358086) (lf 3178765)) (node (node (lf 10478164982626875768844) (lf 15772467302) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12953575611) (lf 6376054815) (lf 3227973)) (node (lf 125905692565637) (lf 98531217785703672605851654) (lf 15638257893) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 127008023060679) (lf 15638257865)) (node (node (lf 6198790635083801870468) (lf 136349911810076) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417381) (lf 5436465223) (lf 811059)) (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 118761685926086) (lf 3211543)) (node (node (lf 6375596059) (lf 16912449643) (lf 6375596059) (lf 6375596059)) (lf 12953575599) (lf 122609976598687) (lf 3408201))) (node (node (node (lf 10000343173) (lf 83572547584016) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 12101532530700077023240) (lf 876643)) (node (node (lf 113811198697607) (lf 138549069316126) (lf 113811198697607) (lf 113811198697607)) (lf 11879702695) (lf 1712209) (lf 16712007896)) (node (node (lf 5838725139) (lf 13422362691) (lf 5838725139) (lf 5838725139)) (lf 12752183474) (lf 1117012018962432152) (lf 3211553)) (node (lf 18143888220177) (lf 12953460897) (lf 1053968771944571074) (lf 3490133))) (node (node (node (lf 13355786375) (lf 86871619387416) (lf 13355786375) (lf 13355786375)) (lf 92919941079177) (lf 745551) (lf 15906480301)) (node (node (lf 221203) (lf 105564391079976) (lf 221203) (lf 221203)) (lf 35737416572945) (lf 5704933395) (lf 16846282975)) (node (node (lf 119307817394313) (lf 116561655005256) (lf 119307817394313) (lf 119307817394313)) (lf 16980123835) (lf 9224371956933029675162) (lf 3244331)) (node (lf 106113677893785) (lf 55530236715013) (lf 61029808365607) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 138548666662936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532077) (lf 7315529805) (lf 16040960209)) (node (node (lf 46731190509573) (lf 109963242962996) (lf 46731190509573) (lf 46731190509573)) (lf 7084346957107568115856) (lf 12544200348022960848916) (lf 3252619)) (node (node (lf 102815008792731) (lf 126458199326806) (lf 102815008792731) (lf 102815008792731)) (lf 1135012671697289372) (lf 139103053766813) (lf 3473719)) (node (lf 55528894341157) (lf 8412634141899923931268) (lf 1908841) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3277179) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 127007486173319) (lf 15638241481)) (node (node (lf 24740957921293) (lf 98966650126366) (lf 24740957921293) (lf 24740957921293)) (lf 1941677) (lf 7449731143) (lf 2056403)) (node (node (lf 7822230220957683957892) (lf 138550679928886) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387137825643986964) (lf 136903762043093) (lf 3424537)) (node (lf 122606352326799) (lf 12819325087) (lf 6376104017) (lf 3539273))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (lf 1035923583082487942) (lf 119311039013061) (lf 1925347)) (node (node (lf 1187857) (lf 12885426211) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 5436416017) (lf 8255135803)) (node (node (lf 5838921759) (lf 14362001475) (lf 5838921759) (lf 5838921759)) (lf 8254906427) (lf 8255152219) (lf 3162407)) (node (lf 4362346525) (lf 581699) (lf 13134568226422340206628) (lf 3473751))) (node (node (node (lf 891803995215036551) (lf 100065759117336) (lf 891803995215036551) (lf 891803995215036551)) (lf 792726454291169416) (lf 1695949) (lf 9298226494919463764140)) (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 11879702697) (lf 14698586323) (lf 16779165886)) (node (node (lf 118757524668552) (lf 13422649416) (lf 118757524668552) (lf 118757524668552)) (lf 12953493677) (lf 68725718605909) (lf 3211569)) (node (lf 864779649745649816) (lf 97926681079912863791333380) (lf 108202919607636519910162470) (lf 3391845))) (node (node (node (lf 92919001325703) (lf 98966515908636) (lf 92919001325703) (lf 92919001325703)) (lf 1925307) (lf 5167947789) (lf 15906709713)) (node (node (lf 86321931657363) (lf 126455917625396) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 990910679573217428) (lf 3350935)) (node (node (lf 981886983952629915) (lf 138552827412566) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356244535) (lf 139103053652125) (lf 3350935)) (node (lf 95119098552453) (lf 56630151028807) (lf 66527500755017) (lf 3285391)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (lf 88858040197222780681601030) (lf 8486430125394151096454) (lf 128108474212521)) (node (node (lf 112710479126669) (lf 13087522846) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 14966989007) (lf 1728691)) (node (node (lf 5838675987) (lf 116561118134336) (lf 5838675987) (lf 5838675987)) (lf 12148056213) (lf 136903762043033) (lf 3162395)) (node (lf 999903581619609742) (lf 12819226783) (lf 761937) (lf 3293515))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 8560262142083443769540) (lf 68726792429613)) (node (node (lf 44533509398537) (lf 14362001443) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 14027432137) (lf 16980598971)) (node (node (lf 10256777044238889271302) (lf 15435874371) (lf 10256777044238889271302) (lf 10256777044238889271302)) (lf 1564859) (lf 8255135771) (lf 3375401)) (node (lf 87045020344130017658339344) (lf 1630403) (lf 128108474179749) (lf 3211615))) (node (node (node (lf 22541666164741) (lf 109961363914776) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915957384) (lf 1695939) (lf 16040911055)) (node (node (lf 46732801122323) (lf 11275165736) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 14698569875) (lf 1024121)) (node (node (lf 17044376608787) (lf 117661971955796) (lf 17044376608787) (lf 17044376608787)) (lf 16980123821) (lf 6241820701) (lf 3375413)) (node (lf 417827) (lf 112713432342661) (lf 131407277777063) (lf 3539301))) (node (node (node (lf 110510650499205) (lf 13087506460) (lf 110510650499205) (lf 110510650499205)) (lf 3288702989) (lf 14832771277) (lf 1071986469257216176)) (node (node (lf 117110136283283) (lf 138550545711156) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 1761367) (lf 3547567)) (node (node (lf 85837127537679366701088780) (lf 136354743648356) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 34638307647519) (lf 6376087639) (lf 3522881)) (node (lf 125905424130181) (lf 56629748359175) (lf 66527500738601) (lf 3359091)))) (node (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (lf 127005338443943) (lf 40136939708425) (lf 136904835670185)) (node (node (lf 87420906365063) (lf 125354929586206) (lf 87420906365063) (lf 87420906365063)) (lf 3154436111) (lf 13893165199) (lf 16712007896)) (node (node (lf 3691192327) (lf 12885778496) (lf 3691192327) (lf 3691192327)) (lf 4228309031) (lf 136903761928345) (lf 3440925)) (node (lf 2214846493) (lf 4362477601) (lf 1859683) (lf 3375445))) (node (node (node (lf 581639) (lf 126453501706256) (lf 581639) (lf 581639)) (lf 10920940888539839889416) (lf 8560262142083443769480) (lf 15906676941)) (node (node (lf 7674638256168252850316) (lf 16643981347) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189333009) (lf 941365585509941392) (lf 8389501021)) (node (node (lf 1677893641) (lf 16643981379) (lf 1677893641) (lf 1677893641)) (lf 12819325107) (lf 14832853147) (lf 3506473)) (node (lf 88521357598865) (lf 46734412161093) (lf 1044961022799544484) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 483375) (lf 1925339) (lf 16040714415)) (node (node (lf 29138736029701) (lf 100067638165556) (lf 29138736029701) (lf 29138736029701)) (lf 11879686289) (lf 1531274456545771588) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 15772319828) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980025501) (lf 51132995575837) (lf 3506485)) (node (lf 55528357437477) (lf 125908377247941) (lf 1071984270166999206) (lf 3506535))) (node (node (node (lf 92919001391241) (lf 125354795368476) (lf 92919001391241) (lf 92919001391241)) (lf 7315234829) (lf 15906611405) (lf 1007715)) (node (node (lf 99516071190661) (lf 109963377180726) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 122610110882003) (lf 3244301)) (node (node (lf 14832345237) (lf 136354877866086) (lf 14832345237) (lf 14832345237)) (lf 106115691372719) (lf 12913148743045081579550) (lf 3293509)) (node (lf 125906229436549) (lf 98531217821735768159698950) (lf 136904835916005) (lf 3375481))))) (node (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 118210990497927) (lf 15638257833)) (node (node (lf 7379454313395251101828) (lf 138548935098396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611185293) (lf 6376005711) (lf 679987)) (node (node (lf 117110136283269) (lf 12214689846) (lf 117110136283269) (lf 117110136283269)) (lf 1387137825643986964) (lf 122060287959238) (lf 3277079)) (node (node (lf 6375596047) (lf 16913358972) (lf 6375596047) (lf 6375596047)) (lf 12953575583) (lf 14967038111) (lf 3424585))) (node (node (node (lf 11074084997) (lf 85771570872336) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 12101532530700077006856) (lf 1007723)) (node (node (lf 113811198828687) (lf 11274616867) (lf 113811198828687) (lf 113811198828687)) (lf 12819243183) (lf 5436465225) (lf 2056315)) (node (node (lf 5838921747) (lf 13423370312) (lf 5838921747) (lf 5838921747)) (lf 12282380454) (lf 1117012018828214424) (lf 3244321)) (node (lf 35736342732825) (lf 106115624206496) (lf 1876069) (lf 3539285))) (node (node (node (lf 11208351879) (lf 10200834072) (lf 11208351879) (lf 11208351879)) (lf 128104447402149) (lf 876623) (lf 139104127590605)) (node (node (lf 679955) (lf 11274838056) (lf 679955) (lf 679955)) (lf 11215841098488869093392) (lf 6107619411) (lf 16846151871)) (node (node (lf 87971199090824) (lf 117661166649416) (lf 87971199090824) (lf 87971199090824)) (lf 12550840477) (lf 1810525) (lf 3260715)) (node (lf 106113677893777) (lf 55531042086981) (lf 61029808136231) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 86871887822876) (lf 84122371432583) (lf 84122371432583)) (lf 1925293) (lf 5436448781) (lf 16040960177)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 1531274456545656852) (lf 3260675)) (node (node (lf 120407194837147) (lf 14362173526) (lf 120407194837147) (lf 120407194837147)) (lf 1135009372759752860) (lf 139103053717709) (lf 3506487)) (node (lf 55528894275589) (lf 8412670172895966150788) (lf 66527500755045) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3309947) (lf 1597575) (lf 1597575)) (lf 56627600613383) (lf 127008023044231) (lf 15638241449)) (node (node (lf 42333143965709) (lf 100066161770526) (lf 42333143965709) (lf 42333143965709)) (lf 15906218125) (lf 5302181903) (lf 2056371)) (node (node (lf 7822230220957885309060) (lf 12885450816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1387137825643986964) (lf 119311441764505) (lf 3473689)) (node (lf 855771900802187406) (lf 105015642808479) (lf 778333) (lf 3162443))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 1035927981128999046) (lf 114912455598217) (lf 2056427)) (node (node (lf 26939175837705) (lf 1597475) (lf 26939175837705) (lf 26939175837705)) (lf 16040452263) (lf 12396576851988690042896) (lf 13946297033705294348346)) (node (node (lf 5838921735) (lf 14362894422) (lf 5838921735) (lf 5838921735)) (lf 3959840795) (lf 6241869851) (lf 3211559)) (node (lf 35736342700049) (lf 680003) (lf 13134550210374361710628) (lf 3490135))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (lf 1044931881915957412) (lf 1679555) (lf 1957999)) (node (node (lf 29138736029715) (lf 117659019165736) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783057) (lf 14295916691) (lf 16779034814)) (node (node (lf 118757994471560) (lf 15772221512) (lf 118757994471560) (lf 118757994471560)) (lf 12953493661) (lf 51133398294557) (lf 3244337)) (node (lf 864779649745649808) (lf 97926681115943859833552900) (lf 13208337187768711561254) (lf 3424613))) (node (node (node (lf 110511187370119) (lf 100066027552796) (lf 110511187370119) (lf 110511187370119)) (lf 128655344124076) (lf 7315628109) (lf 15906709681)) (node (node (lf 99516071190675) (lf 12080472116) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 972894631594852500) (lf 3416479)) (node (node (lf 981886983818403986) (lf 126459138850916) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738356211759) (lf 995415378645057692) (lf 3375425)) (node (lf 125905692598437) (lf 43435608825863) (lf 66527500754985) (lf 3309935)))) (node (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 16712016073)) (node (node (lf 112711552868493) (lf 109961766567966) (lf 112711552868493) (lf 112711552868493)) (lf 3288719375) (lf 16040730831) (lf 137454121795762)) (node (node (lf 2080579591) (lf 117660629778496) (lf 2080579591) (lf 2080579591)) (lf 99517749035156) (lf 136903762026697) (lf 3244315)) (node (lf 999903581552459918) (lf 7084410014100092207262) (lf 761889) (lf 3342667))) (node (node (node (lf 73735) (lf 116557896908816) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 7969930299079227113608) (lf 13429720636300764741676)) (node (node (lf 82209907429036952849072136) (lf 15301640227) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8781505959783715618958) (lf 114912724066449) (lf 2056411)) (node (node (lf 10256777044239291924486) (lf 15436636262) (lf 10256777044239291924486) (lf 10256777044239291924486)) (lf 1532083) (lf 104576584825608357357961242) (lf 3408169)) (node (lf 88521357631641) (lf 1728707) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 116558433779736) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915941000) (lf 1794255) (lf 16040911023)) (node (node (lf 15944596496389) (lf 15771959336) (lf 15944596496389) (lf 15944596496389)) (lf 97318390276241) (lf 1744981) (lf 1024065)) (node (node (lf 32437673631771) (lf 125358553464916) (lf 32437673631771) (lf 32437673631771)) (lf 16980123805) (lf 8389369933) (lf 3391797)) (node (lf 811043) (lf 125908377215173) (lf 128108608413863) (lf 3359079))) (node (node (node (lf 92919001325701) (lf 109961632350236) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 15906513101) (lf 130857723101360)) (node (node (lf 86321931657349) (lf 105565330604086) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 6376054867) (lf 3383707)) (node (node (lf 10478164982626875818004) (lf 138553766936676) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115691405495) (lf 6376087583) (lf 3547567)) (node (lf 99517413499013) (lf 56630687948871) (lf 57731139051561) (lf 3391859)))) (node (node (node (node (lf 2483200005) (lf 3211649) (lf 2483200005) (lf 2483200005)) (lf 100616656707719) (lf 44535120453641) (lf 9150634525732254580904)) (node (node (lf 96216999387271) (lf 126454441230366) (lf 96216999387271) (lf 96216999387271)) (lf 7449468967) (lf 16040845519) (lf 2040040)) (node (node (lf 5838675975) (lf 15772155968) (lf 5838675975) (lf 5838675975)) (lf 1396149973036711974) (lf 1117012018962530504) (lf 3490077)) (node (lf 2214846489) (lf 1441187619047604256) (lf 6913040483) (lf 3391829))) (node (node (node (lf 4765048839) (lf 136349106503696) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331929608) (lf 8560262142083443753096) (lf 15906676909)) (node (node (lf 7674638256168252850312) (lf 16912449571) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 1728595) (lf 1711436586065690716)) (node (node (lf 1261025489527668744) (lf 16644595832) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12819325083) (lf 14967070931) (lf 3522857)) (node (lf 106113677910169) (lf 55530505183301) (lf 1062975421309026468) (lf 3473761))) (node (node (node (lf 40134926016521) (lf 10201423896) (lf 40134926016521) (lf 40134926016521)) (lf 876603) (lf 1053962173398220994) (lf 16040911055)) (node (node (lf 46730922074117) (lf 105565196386356) (lf 46730922074117) (lf 46730922074117)) (lf 12953460905) (lf 12544200348022960848916) (lf 3187075)) (node (node (lf 10404369013426366930962) (lf 136353669906516) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16979959965) (lf 68725718556701) (lf 3522869)) (node (lf 29139809902597) (lf 117111747289221) (lf 1044962122311188646) (lf 3539303))) (node (node (node (lf 110511187435657) (lf 126454307012636) (lf 110511187435657) (lf 110511187435657)) (lf 11879686309) (lf 14832738445) (lf 1007699)) (node (node (lf 117108257235077) (lf 116560447045686) (lf 117108257235077) (lf 117108257235077)) (lf 12550824083) (lf 122610110881991) (lf 3326221)) (node (node (lf 8117288054694580748428) (lf 138553901154406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691372703) (lf 14967070935) (lf 3342661)) (node (lf 810742502202318980) (lf 118211393167559) (lf 128108608659657) (lf 3408249))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 127007083520135) (lf 136904835915945)) (node (node (lf 7379454317793297612932) (lf 10603487262) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906218149) (lf 7449747535) (lf 1666398938913718322)) (node (node (lf 6641530511650192507012) (lf 15772074038) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 169328347856932) (lf 122060220809414) (lf 3375385)) (node (node (lf 6375858207) (lf 138555109113976) (lf 6375858207) (lf 6375858207)) (lf 105015911309471) (lf 14966972575) (lf 3457353))) (node (node (node (lf 13221568645) (lf 86871082516496) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 114912455614661) (lf 1941739)) (node (node (lf 927837190414786694) (lf 12080021539) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 5436465169) (lf 8389615707)) (node (node (lf 3691241479) (lf 14227767363) (lf 3691241479) (lf 3691241479)) (lf 12752183462) (lf 1794139) (lf 3178789)) (node (lf 2214830105) (lf 1597507) (lf 55531981545509) (lf 3359063))) (node (node (node (lf 13355835527) (lf 92369177608216) (lf 13355835527) (lf 13355835527)) (lf 97318121808009) (lf 876635) (lf 139104127590573)) (node (node (lf 12013707411) (lf 13087604776) (lf 12013707411) (lf 12013707411)) (lf 11215908654132681342992) (lf 6107586579) (lf 16040845503)) (node (node (lf 972865490711117960) (lf 125357748158536) (lf 972865490711117960) (lf 972865490711117960)) (lf 16980074677) (lf 6241869909) (lf 3309867)) (node (lf 106113677861009) (lf 55531042021381) (lf 13208364209916567371846) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 10469269532) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 6241755205) (lf 16040927441)) (node (node (lf 46732801122309) (lf 117659824472116) (lf 46732801122309) (lf 46732801122309)) (lf 3691421747) (lf 119311307530389) (lf 3293443)) (node (node (lf 102814874558611) (lf 15772336214) (lf 102814874558611) (lf 102814874558611)) (lf 1135012671294636188) (lf 121510330736797) (lf 3522871)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 57731273498697) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3342715) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 8486466157489772093634) (lf 136904835899593)) (node (node (lf 9887797121270329483268) (lf 105563719991326) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 7449862223) (lf 1859795)) (node (node (lf 2080579603) (lf 13087801408) (lf 2080579603) (lf 2080579603)) (lf 169328347742228) (lf 136903762043081) (lf 3490073)) (node (lf 999887088878043278) (lf 12819292335) (lf 6376103969) (lf 3195211))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (lf 1035927981531652230) (lf 128107668971721) (lf 1941613)) (node (node (lf 44531361882121) (lf 13422362659) (lf 44531361882121) (lf 44531361882121)) (lf 12819226767) (lf 14027448521) (lf 2072827)) (node (node (lf 10256632915856673882118) (lf 15301640259) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 8254873627) (lf 6376087635) (lf 3227943)) (node (lf 2214797329) (lf 811075) (lf 13134568226422339960868) (lf 3539287))) (node (node (node (lf 22541666164743) (lf 10201096216) (lf 22541666164743) (lf 22541666164743)) (lf 8560081976655523119240) (lf 1794253) (lf 1648378493627121710)) (node (node (lf 46730922074131) (lf 125355600674856) (lf 46730922074131) (lf 46730922074131)) (lf 12953460911) (lf 14698602707) (lf 15973728446)) (node (node (lf 972865490711117960) (lf 136352864600136) (lf 972865490711117960) (lf 972865490711117960)) (lf 16980123829) (lf 6241820749) (lf 3277107)) (node (lf 303139) (lf 117111747322053) (lf 13208364209916567142438) (lf 3457381))) (node (node (node (lf 110512261111943) (lf 105563585773596) (lf 110512261111943) (lf 110512261111943)) (lf 1417261) (lf 7315496973) (lf 130857723298000)) (node (node (lf 117108257235091) (lf 15772057652) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 990909030104334484) (lf 3449251)) (node (node (lf 981886983952621714) (lf 15301697636) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356211743) (lf 1135028616763637916) (lf 3408193)) (node (lf 99517145063557) (lf 56630687899719) (lf 57731273269289) (lf 3342703)))) (node (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 1646665) (lf 16712016041)) (node (node (lf 112711552966797) (lf 116558836432926) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 14966972615) (lf 2039929)) (node (node (lf 3691241497) (lf 125357211287616) (lf 3691241497) (lf 3691241497)) (lf 1499191) (lf 119311307448473) (lf 3277083)) (node (lf 1318945) (lf 1581121) (lf 663585) (lf 3293521))) (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929636) (lf 8560226109437932765320) (lf 13429788191944845393964)) (node (node (lf 7674566190327676371080) (lf 15435874339) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 14027432081) (lf 2056379)) (node (node (lf 1253401) (lf 1925187) (lf 1253401) (lf 1253401)) (lf 1532059) (lf 14967087323) (lf 3424553)) (node (lf 88521357631633) (lf 1859779) (lf 1062977070778040516) (lf 3375457))) (node (node (node (lf 40134925950981) (lf 117657945423896) (lf 40134925950981) (lf 40134925950981)) (lf 385069) (lf 1925327) (lf 1958095)) (node (node (lf 29139004497941) (lf 136350717116456) (lf 29139004497941) (lf 29139004497941)) (lf 11879686313) (lf 51132995624981) (lf 991297)) (node (node (lf 50029859676187) (lf 126458065109076) (lf 50029859676187) (lf 50029859676187)) (lf 12148121757) (lf 8389369885) (lf 3424565)) (node (lf 1351717) (lf 117111478853765) (lf 131407143297191) (lf 3408231))) (node (node (node (lf 110511187370117) (lf 116558702215196) (lf 110511187370117) (lf 110511187370117)) (lf 3020201997) (lf 14832738501) (lf 130857454665904)) (node (node (lf 99516339658901) (lf 12214362166) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 6376054855) (lf 3178761)) (node (node (lf 10478164982626875817996) (lf 15435915366) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 106115691405471) (lf 6376054863) (lf 3178821)) (node (lf 125906229502117) (lf 56630687883271) (lf 66527500509225) (lf 3539315)))) (node (node (node (node (lf 4630683653) (lf 3244417) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 12101532530700077023300) (lf 893035)) (node (node (lf 96217938927759) (lf 10604077086) (lf 96217938927759) (lf 96217938927759)) (lf 7449600047) (lf 14966972559) (lf 2040024)) (node (node (lf 5838921753) (lf 136352327729216) (lf 5838921753) (lf 5838921753)) (lf 105015642841255) (lf 977398781112287384) (lf 3522845)) (node (lf 2214846481) (lf 12953575601) (lf 106993846205060452603936802) (lf 3424597))) (node (node (node (lf 9597689991) (lf 138548129792016) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331913224) (lf 647245) (lf 16980484301)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 5839167571) (lf 16980484317)) (node (node (lf 88520954912905) (lf 16912449603) (lf 88520954912905) (lf 88520954912905)) (lf 12953542837) (lf 16846151899) (lf 3162411)) (node (lf 106113677910161) (lf 55531042054213) (lf 1062977070777794724) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 15771828248) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609442) (lf 1679437) (lf 16040911023)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (lf 11879653521) (lf 1531274456545771540) (lf 3195139)) (node (node (lf 10404369013426501148690) (lf 138552693194836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 864793395117523100) (lf 139103053766869) (lf 3359031)) (node (lf 55528894308389) (lf 125908377182341) (lf 1071984270166769830) (lf 3178861))) (node (node (node (lf 110512261177481) (lf 10469859356) (lf 110512261177481) (lf 110512261177481)) (lf 1450157) (lf 15906480269) (lf 1007667)) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (lf 837769598330101906) (lf 999917878962176198) (lf 3490065)) (node (node (lf 1302559) (lf 16643981419) (lf 1302559) (lf 1302559)) (lf 12953575607) (lf 14967070879) (lf 3342663)) (node (lf 1026915284316102788) (lf 127007486189767) (lf 128108608659625) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13e2356c6250d59 0x15dc27c498987de 0xbcc191498b87ea 0xde41c1826c931b) (w 0x264640987ca931f 0xb9c4c9c0df0611 0x265e2c084fe932b 0x1d7a4ccc81b0f4d)) (q (w 0x204c408499b9036 0x267615980a69023 0x1b224cfc6910bb5 0xb41f149a18d16) (w 0x1b0427484eb0c72 0x1b024d1c4cb0d62 0x12fc26f49a58d5e 0x4141eb84ec934f))) (q (q (w 0x26ae06b83089353 0x23a24d6c9a511e5 0x9b24d7c8f30c72 0x5321bbc3770702) (w 0x16742e349b1837a 0x238c28a88e49367 0x145448949b591e2 0x250a4dbc91f1222)) (q (w 0x25724dcc5190a36 0x26ee4dc894f0a2e 0x2184429851510a9 0x204c38c49bd9376) (w 0x26fe07f84ea8e33 0x1e9e3d3881b0f35 0x270625f84f909ba 0x5e43ab87ff0e35)))) (q (q (q (w 0x204c3b74305860a 0x263c32c82b49387 0x18e44d249c584da 0x27264908917138f) (w 0x13824e5c3850319 0x1fcc34349cd8f4e 0x1ffc3ab47f38dea 0x273e2c285008eaf)) (q (w 0x16144e8c3850d99 0x1f643f887aa93a7 0x275e4cd875293ab 0x194436549d9863a) (w 0x2776357837f13b7 0x277e446889d1146 0x1a8a4f0c391064d 0x1a042d649e38c36))) (q (q (w 0x279e1c8832293cb 0x1ee44f4c8130f39 0x12fc2cc84dd13d7 0x2164307886089bb) (w 0x18e42db49ed90a6 0x244428b891293df 0x27ce30985b693e3 0x1d523dfc7c10f7d)) (q (w 0x57a4e1c39d1386 0x23d20afc533065e 0x100c281453393ce 0x27de3ff879e93eb) (w 0x5e427189f98e36 0x272e0de89ca93f7 0x13944f5c9eb0b31 0x27fe1e784e893fb))))) (q (q (q (q (w 0x28062c284050a09 0x4ba501c1c310c9 0x1854351412f8e06 0x14c42968598940b) (w 0x14c6169826c8a5b 0x13c2503c63f1349 0x6d40c74a09879e 0x1d7e3af831c9417)) (q (w 0x2572506c2e70615 0x1c72507c8f101fe 0x1ed43c946f18de2 0x1c7612f84490e8e) (w 0x18a4508c65904d9 0x28561a183531427 0x4250bc69f129d 0x19643384a19880a))) (q (q (w 0x139250ec6391437 0x5cc38d86ef0f3e 0xe141d241738aa6 0x1bac3a446ef837a) (w 0x2764506474984be 0x276620285028f3f 0x287e3aa88130ff9 0x1e7a510c4c909d5)) (q (w 0x874193479f85ce 0x16b2512c37d1447 0x4ac4444a278d06 0x28ae2b484ea9453) (w 0x28b621c84710875 0x1d52517c27d04d9 0x24f40084a319026 0x1e8c3e0875a927b)))) (q (q (q (w 0x138451ac30b1467 0x25a251cc2e7146f 0x251251dc5110a36 0x28ee51d894f0a26) (w 0x28f63e787f10f41 0xc9a51fc5ad09c2 0xe241364a41842e 0xc3434284e29487)) (q (w 0x291e3e087a2948b 0x2862524c55110c5 0xb7412a4a198766 0x29364f487fc9497) (w 0x1f24527c81b0fa9 0x294e31c866e94a3 0x173252ac6930649 0x1a142704a5794a2))) (q (q (w 0x1d1e3a3825e94b3 0x5a626981690a85 0x952269c2d704a9 0xe92169c2d303d2) (w 0xb5c33c4a5b85ba 0x224c0084a5d8c82 0x297e2ab81789127 0x298630c82dd04a5)) (q (w 0x2822531c7ff1029 0x204c39a4a098ace 0x1dc2532c2370eaa 0x16ea533c7370ffe) (w 0x12cc21e4a6987aa 0x1a82536c3cf14d7 0x1a141844a6f8a2a 0x1e163ff878494e3)))))) (q (q (q (q (q (w 0x1abc3644a738f76 0x29de095884294eb 0x208a53cc2a30ced 0x1fe43704a7b80ba) (w 0x29fe001874314fb 0x1cda540c35904d9 0xd1c54047378ffe 0xc53e87909503)) (q (w 0xb9c1834a7d8892 0x2a163fc87909507 0x1a72543c2f30629 0x204c3c145d58baa) (w 0xb9c18e4a898f3a 0xd241ae826c9517 0x2a3e0ef85ac951b 0x322374c6eb0dd1))) (q (q (w 0x201c3c646eb85ee 0x16a2548c4490df2 0x1e743e584db0d02 0x1f2e3c186ed8dda) (w 0xc541c3828304d9 0x1a52549c2f3131a 0x1f043d64a9585f2 0x2a5e0ef82368f5b)) (q (w 0x1a5254cc2f904d9 0x39426f4a9b8d62 0x17d42d64a9d8aa6 0xefc4884a9f83be) (w 0x18ec2db4aa1922e 0x2a9625f84f89547 0x19c4248864308b9 0x19ba553c3b30cee)))) (q (q (q (w 0x1a6a140c6770502 0x1b544894aa98a16 0x2ab635b826c9557 0x1e22557c4910ced) (w 0x2ace39d8ab18f82 0xdda388c6f30e21 0x2ad60dc83a506a2 0x21aa55bc3bf09b5)) (q (w 0x27dc40a4ab981b2 0x1b8c3708002902b 0x1b8e37a875e8dc3 0x137a37ac7090279) (w 0x27de185875f8d0a 0x19c433b84750c95 0x17c2fa84209577 0x238c1df88e8957b))) (q (q (w 0x24041df88fa957f 0x88c54c83229583 0x2b16255882c9587 0x8f439ec6f30e79) (w 0x1bcc3b34ac78f16 0x2b2610d826c8ecf 0x97a379c6f30eb9 0x1d0c12f475d94fe)) (q (w 0x29fe341831c8e87 0x1122565c05f0841 0xcfc13647918f22 0xd5c1a2826c959b) (w 0x2b3e31c85b8868b 0x1d563aa88130e11 0x1e0a568c28303f9 0x11cc3374ad39322))))) (q (q (q (q (w 0x2b5e4c8873495ab 0x1e1a56cc0df0615 0x37c55c47878fe2 0x17c02d882a9573) (w 0x6c40d3886e95b7 0x2b7e4f4870895bb 0x1b6e36e86db0005 0x137a36ec2e11569)) (q (w 0x2b8e4428ae18aa6 0x1c3439cc7f10e71 0x2b9e2b886ce95cb 0x1b2a574c3911145) (w 0x1bcc56c4aeb86fe 0x2ab63168aac95db 0x2bbe0e781d315b1 0x1b2a385c7ff0e15))) (q (q (w 0x46444647ff8d5e 0x4f43aa830a95e3 0x2bd61ef85ba95e7 0x4f257bc3910da1) (w 0x17d411d4af981b6 0x201c3894afb83be 0x2bf608c88948e27 0x13c257fc2e50645)) (q (w 0x17c4444b0187be 0x17c57d4b03912a 0x133417d8694960b 0x3c40b080c8960f) (w 0x2c2e1c586d09613 0x2c3647a821f1185 0x1a6a587c81b0e65 0xdbc5454b118a26)))) (q (q (q (w 0x2c5626485009627 0x2c2a58bc04d0289 0xaac0534b0b8d6e 0x2c6e3c0841e9633) (w 0xd9a566c34b1599 0x10821b0c36104c6 0x17c1df823d1566 0x2ace26484ec86cf)) (q (w 0x2c7618586830b55 0x2c7e33b84750ce1 0x2b32590c2ab0151 0x21b2591c3a5059a) (w 0x15744d34b2581b2 0x2ca6304869c964f 0xe92595c6910b79 0x27c05e4b2d859e))) (q (q (w 0x2cc62ae84de965f 0x2cce0aa81570e39 0x9b259ac6010d39 0x9fc1d24b378cbe) (w 0x2a2654484249673 0x20ca3e6ca630f99 0x2b32531c05f00b2 0x1f6a59dc34f130a)) (q (w 0xd441364b3d8f82 0x14cc4474b3f8682 0x183e30786a08a67 0x14ca350cb3d0f11) (w 0x204c3eb45338232 0x2cf602483248f13 0x176a5a0c6810b99 0x80c2e44b438b42))))))) (q (q (q (q (q (q (w 0x3942ae8a44968b 0xe941bd8b3e948b 0x2d1c1678b3e968f 0x2d2e1678acc9693) (w 0x138c40ac8150d79 0x2d3e30a894c969b 0x16a25a8c7c10fa1 0x18244804a3d947a)) (q (w 0x1f663f887d896a7 0x17343c4c7890f39 0x13823cec4df0b3a 0x2d5620b84bf157e) (w 0x250a3eacb0f0fa9 0x1d645224b0f8c2a 0x80c1924a458f42 0x2d663f887ce96af))) (q (q (w 0x2b341bb82a30749 0x27c15a4b5b8696 0x2b345ad8377059a 0x1d6c1864b5b8696) (w 0x1e8c54f87c10d06 0x3943f884db0f9e 0x77c1df8a450aba 0x1f3e1bf83208f47)) (q (w 0x25223f8c3b90b59 0x258a5aec5f70bda 0x28ba5afc957097e 0x10c2ee4a2f854a) (w 0x2d8e07f84ec96c3 0x17845b2c6890d95 0x2cb64c78b2c96cf 0x2da62d086510bc1)))) (q (q (q (w 0xc525b5c6510d91 0x13245b14b6d8d22 0x1ba6374800296df 0x5d40bc808b1665) (w 0x1742124b718332 0xe941bd8acc96e7 0x2dde1f785ce96eb 0x290a5bcc09b0179)) (q (w 0x7ec18a4a43871e 0x2df632686ca96f7 0xe3c36582ad0641 0xaa41924b7f8d5e) (w 0x17225c0c2f3131a 0xa0c18a4b838b3a 0x1dce3ba8772970b 0x26325c3c2a3064d))) (q (q (w 0x16742e64b899486 0x26325c6c3ef1717 0x2dfc5404b8f86fe 0x2ab43654b7f85e6) (w 0x13b41ea81fe9723 0x2d443874b93862a 0xdde1bb83a496a3 0x9b25cac2a71559)) (q (w 0x2cc25cbc3530686 0x99c1b24b9981ca 0x1a34365436584c2 0x2e762d085d89737) (w 0x2e1e1bd8b870749 0x13b25cfc2cf172d 0xdf41934ba1804e 0x1c863ba87209747))))) (q (q (q (q (w 0x1b3c36686591559 0x11245428778974b 0xbcc4f34a858796 0x228c095890a974f) (w 0x2d2e5a58b749753 0x1b325bac6890b79 0x2eae556826d0716 0x2eb644e812b1205)) (q (w 0x2ebe4a883bf12e9 0x2c82250c4a11339 0x11458c499d808a 0x10561d984149633) (w 0x104a207c3b3081d 0xedc2d144138766 0x10461d984108b47 0xf821f2c3b107c9))) (q (q (w 0xec41f143e18762 0x192e313864a87c7 0x18da590c50d16dd 0x187c31a46378c3e) (w 0x84e0e882128c6b 0xbc210ac1d10429 0xea41e642f183a6 0xf2e1d483ca879b)) (q (w 0xfe21fdc3ab07f5 0x188432743f98756 0xf261d483c88c9f 0x79a2cfc6230b3d) (w 0x179c5c641e7839e 0x9961328aa696df 0x268a299c11f0a65 0x17d41b349a388b2)))) (q (q (q (w 0x2a9e0df8b5a86cf 0xa549cb811525 0x1b7c00146e78dce 0xe37280028dbf) (w 0x97a372c73f04bd 0x1d1412f473f8e82 0x1d063a782f084bf 0xcc2178c75105e1)) (q (w 0x1e3422443318ed2 0x1d3e3c784488e8b 0x11223a8c7930891 0x1ec429a44498f2a) (w 0x1da63e3859e8a6b 0x1a1a2cfc7c50b3d 0x1fdc343478d8fea 0x1e3e40586ac8d0f))) (q (q (w 0x1ab23c9c80f0d59 0x206c19846ad901a 0x14d640d85348663 0x1bfa3c6c8130f19) (w 0x1f0438746ff8f82 0x1c7e3ba871e8e1f 0x1b92395c8070e55 0x201c3a246e5900e)) (q (w 0x1b7e40486de8e8b 0x1d3a39fc8090e7d 0x1fe4397474f9012 0x1dd63fc87788e5f) (w 0x97a001c7eb0005 0x1ed43bd425f8fd6 0x1dee3da87968ef3 0x1d42373c7b50dcd)))))) (q (q (q (q (q (w 0x1dac39847518f6a 0x1bf63b586fc8e63 0x42229c4530021 0xec400843b5876a) (w 0x1dae45680108763 0x423cac9390021 0xecc00843a7874e 0xede1db80108767)) (q (w 0x42226c44d0021 0x231c008445988b2 0x1ec649880108f2f 0x423dac9250021) (w 0x243c00847c19252 0x1f1e4a080108f8b 0x423f5c92d0021 0x24d400847f591f2))) (q (q (w 0x1fe642880108fef 0x42403c8e10021 0x3c22e401190e6 0x26004845c801f) (w 0x1da2006c00d08b9 0x7542cf445d83aa 0x1da656183268b3f 0x2c72404c44f1345)) (q (w 0x77c2d7480b83be 0x77c5138306901b 0xbac174875c901f 0x182c1ea843c9027) (w 0x2e1401281fe9037 0x26444074851862a 0x3c49e480f9462 0x21ce4c08009001a)))) (q (q (q (w 0xd7a456c21f0bb9 0x1b0433c86b305ae 0xd8a463c60d0c72 0xc542dc82f50c7a) (w 0x238630681f116da 0x1a3435b8b8506c5 0x243e50f830891f3 0x24960f882f70629)) (q (w 0x13b2494ca430645 0x11a438e492d8772 0x16ac2d6861f04ea 0x238c1f788ea9263) (w 0x18143288670926b 0x1b3415883949273 0xc524a0c6af14ea 0x17c44a849a383de))) (q (q (w 0xe245174a2792ea 0x267c12982510642 0x2b0e10f86510c0a 0x1b3c58ec27f1729) (w 0xe145adc3a50d9a 0x2d642d54b6d8b0a 0xe0c1d24b818eb2 0xe925c6cb97173e)) (q (w 0x1ddc1e44b9586f6 0x130c2608a7c9763 0x2ed606c84e49767 0x2b7e09e8adf09c9) (w 0xc225dbc55301b2 0x296651889e914b2 0x1d725dcc50b0d3d 0x1b325ddc207041a))))) (q (q (q (q (w 0x4443704bbd8d5e 0x56e061815a977f 0x4f25e0c68b0a05 0x82c5c140d581aa) (w 0x2f1618d823c9787 0x2f1e32685710d91 0xc740f082ed0eb9 0x73c11b4bc98476)) (q (w 0x13440644bcb83a2 0x1cf45e24bcd85ee 0x4d40018704978b 0x33c08d86e8826b) (w 0xc8a5e7c13d01ba 0x2f4e1798bd186fa 0x2ef25eac54709b5 0xe144464bd78b0a))) (q (q (w 0xe144504bd986fe 0x2f762be887297b7 0x2f7e3ff8bbd093a 0x2f862c283851779) (w 0x2f8e41881b710dd 0x265a5f2c20b0b99 0x15944ff4be787fa 0x3400787c493ff)) (q (w 0xefc2124be98012 0x1cc05f4beb80be 0x1a45bc4bed8122 0x7542d588b496f3) (w 0x46c5df4bef839e 0x160e2c18504977f 0x2de65f68b791279 0x136a5f6c5370add)))) (q (q (q (w 0x4f25f8c3ad0752 0x19044c74bf38196 0x2fde1c88bbc97eb 0x187c3a287df0c6d) (w 0x2fee00f85ae97f3 0x225a5fec2750c6d 0x1ba43be4bff822e 0x30061d4801f0792)) (q (w 0x300e26485090a01 0x240c602c65114e9 0xeac1d48abc980f 0x302e31185aa9813) (w 0x303631482ad1501 0x19343288bc31231 0xd2c5d24c0f94ea 0x1a0c2e64c1186fe))) (q (q (w 0x3056149831c9827 0x305e0e881cf0475 0x223a60cc6510ce9 0xec2e64c1b8b0a) (w 0x307e5fb888e983b 0x308614b82911705 0x4f2607cc0f1241 0x2002611c05301ba)) (q (w 0x1a642d58c2596b2 0x123c2e34c278b3a 0x30a61a68884891f 0xe460e4c2b869e) (w 0x30b63fe8698983b 0x1a62617c8050d31 0x1b32618c70f1006 0x30ce35783910b0a)))))))) (q (q (q (q (q (q (q (w 0x228a61ac6510ffd 0x118c5fe4c378b0a 0x2fd63138bf49873 0x16a261dc6510ced) (w 0x17c11d4c3d8b3a 0x2fee0f08bfa987f 0x2cec490891d1501 0x310e1a788f49883)) (q (w 0xe3c3ff4c459216 0x31045c789210cb2 0x1ce440086989883 0x31066208c44988f) (w 0x312608d81110dbd 0x187c5fe87490fc9 0x312e1a7891a8e93 0x31243a54c4d9306))) (q (q (w 0x11b42d44c49858e 0x314632886ce989f 0x303a629c97d186e 0x19345e14c0f9836) (w 0x30dc1c28c530d9e 0x45c607834f1146 0x310434c87fb149e 0x31065ec8322981f)) (q (w 0x194430184030bb1 0x315626484ee98a7 0x16ba62bc5851119 0x18bc3604c5997fa) (w 0x303e36b8c0e98b7 0x302a62ec05f0845 0x12942114c0b8c3e 0x318602f813c98bf)))) (q (q (q (w 0x303a631c4ab0849 0x7411d4c0f8da6 0x33c06284de98cb 0x3c00687b0818b) (w 0xd3c4ba40cf8012 0x1b5c48b8c678da6 0x19443684c0f981e 0x784029823e98d3)) (q (w 0x31b608287c698d7 0x2484637c35b10dd 0x4f4572823e98e3 0x31ce6158c7095cb) (w 0x177a63acab11005 0xb3c1364c778ca2 0x2fa648e8be898f3 0x2482618cc310279))) (q (q (w 0x30aa63dc6d70da6 0x30dc4e84c7d81b2 0xb844174c7f9146 0x12b437e87989903) (w 0x16a2641c465011e 0x2fa2642c61f0c46 0x321e2af8a750cae 0x322627684770add)) (q (w 0x29d2645c60318ed 0x323e2c08c8d8cae 0x1a64400c7d91001 0x324e32c8a809923) (w 0x245a64ac00f0765 0x1f8c31a4c978dae 0x17cc64b4c998ea2 0x303c2f98c67181e))))) (q (q (q (q (w 0x319e6498a74981f 0x324e15c82bf0e8d 0x325e32a82230bb5 0x303c64dc6d71229) (w 0x2400687ea993b 0x2e9264fc967001e 0xd3c4b54ca1931e 0x303c64e86d31947)) (q (w 0x2de60db8b78981f 0x247a64ec6890da1 0x329e6078ca58daa 0xbdc0798b851725) (w 0x13242814b939352 0x1b32655c4051953 0x32b635783591486 0x8ea657c4c90a0d))) (q (q (w 0x11cc3604cb18406 0xa94439863f0cea 0x29d4365857d0b02 0x26043578a810cb2) (w 0x158c4394cb3930e 0x329c6594cb58ad6 0x2282653cc0f12d2 0xd2c6504cb3822e)) (q (w 0x45c4508585196f 0x32e65c789091302 0xb64167898f1721 0x303c65c89689723) (w 0x2b5c11d4c0f994e 0x329e2ce820b0b5a 0x17a45e1848b0b99 0x2c7a65cc20b0b3a)))) (q (q (q (w 0x16aa65dc6030ca2 0x2e4465d4cbd84ea 0x128c2cc4cbb8ca2 0x180c201843a997f) (w 0x12bc25988729983 0xd5c1c78ba49987 0x32b44a84cc5868a 0x331e4a689110daa)) (q (w 0x244436a8b7f12a1 0xf8a664c05f129a 0x3cc27584ed08ee 0x45c5814ccb800e) (w 0x2c0e02f88fb0462 0x2ef453a82b11755 0x1b544a88ccd86b2 0x17c4a68b03199f))) (q (q (w 0x33442c28b0299a3 0x2c0e02f89111992 0x1a52664c6d512a1 0x13ec2d18cd18d5e) (w 0x254434e869f0c02 0x23ec1798cc70daa 0x257a663c911129a 0x33566568cd38daa)) (q (w 0x33125a8cb510279 0x32b2662c885130a 0x33166628a750c52 0x33565dc895b19a9) (w 0x331266bc6550bbd 0x33541df8bb70daa 0x32b436a8974998b 0x1402662ccc512e2)))))) (q (q (q (q (q (w 0x242a66ac4c90a16 0x331448386d518ce 0x308c3704c67981e 0x331a662c115021e) (w 0x319e6078b0318ce 0x2b7c0658b851485 0x331e179891d0aa2 0x24746638cad1241)) (q (w 0x2ee44898aa1131a 0x303c5818c6711ea 0x2634362869498cf 0x1a7c30084fb0b46) (w 0x1a52362c2f30d3a 0x1a7c316862b09f6 0x242a27dc2f30d8a 0x2edc43686d506b6))) (q (q (w 0x23d45dc88fd1582 0x2c0c6078c6709f6 0x1b2434485da8d8b 0x1762633c6010ca2) (w 0x19442ea86c90d12 0x2e92633c60118ce 0xd5c1a28cc78726 0x256c6668cd286af)) (q (w 0x303c66a8117112e 0x334c66a891299a7 0x2252669c6c5181e 0x333e4a68117199e) (w 0x1d4466cc4c117a9 0x2fac64984a50952 0x27a439c8787047a 0xefc2fa87090e1a)))) (q (q (q (w 0xfec2528bea99b7 0xd9c5e28ca70f16 0x1dfc3a1839903b6 0x46c6118bcf177e) (w 0xefc2fa8cdb99b6 0x2f1266ec36d06d6 0x2f1664287d30732 0x73c6538c67116d)) (q (w 0x24cc32685ca99bf 0x1e0463386cf149e 0x33741d583af1812 0x17d41b48bc519be) (w 0x333444e45cb877e 0x2faa5e2c97d12f2 0x26443c385a91872 0xbb418e87610ec6))) (q (q (w 0x7845df87e10e86 0xefc2fa859d194e 0x2f166338bc49873 0xbb4371c6e30e65) (w 0x76c61c8743047a 0x17d465381e1177e 0x299c1ce4c39877e 0x17d461c82b9047a)) (q (w 0x45c36a8bc514cf 0xd6c49f45cb8b96 0x1e0c4f48bf10aa2 0xefc5db8c0910e2) (w 0x1dfc5c183fa9813 0x293c5588bcf0842 0x1f4c3e487d10e22 0x172c2228621190a))))) (q (q (q (q (w 0x302408d83bf0bea 0x305c56b85ac8b97 0x2f1256bc1cf03aa 0x172c10586d5022e) (w 0x333c2fa83bf15ae 0x333408b889a8b97 0x172c4b886d512ea 0xd5c44745cb981e)) (q (w 0x2edc437891d022e 0x2c0c66985cb1542 0x161444b43578d8a 0x2f1608b8bb90b97) (w 0x3026264850b09d5 0x303a60bc5851129 0x161444d4bc5978a 0x2f143624c39822e))) (q (q (w 0x1f2c55e4bc586ae 0x11241fd8bfd0a8e 0x17d41df877f0fca 0x32162c2889e8f97) (w 0x336a667c5851121 0x17d456b836b06da 0xafc5e44cd3877e 0x1e2c3b3873d047a)) (q (w 0x17d456b84a517d6 0x1ef42cc4bc9877e 0x1f2c3c3854f0952 0xefc1fd8367157a) (w 0xae456343678efe 0xd9c2528bc917d6 0xd9e08d81110bea 0x1c340f087390475)))) (q (q (q (w 0x46c1b38bcf0dd2 0x1b546698a670222 0xd9e1df85f515ae 0x26441ce823318b1) (w 0x2fac3c587830ee6 0xefc36a843f094a 0x12a42cc47cb8bea 0x2ecc5ea4a678a9e)) (q (w 0x27a43de8a670892 0xfec55e87830f0e 0x2f3c3bf87e50f96 0xefc2fa8ad71846) (w 0xd9c18d82090416 0x136c06e8bb28f97 0x299c2c984a515be 0x27a43c387bb084a))) (q (q (w 0x1f2c384870d0e16 0x17d456b83670412 0x305c6428ccf077e 0xd9e61c81170ae2) (w 0x2f141b381171835 0xd5e58186c506ae 0x2a9c59182b11599 0xd344364367837e)) (q (w 0x241c56646c5931a 0x1b16362837f0706 0x1c2e02f83bf176e 0x1b223e5c2d918f1) (w 0x32dc533c6290c5a 0x45c47d4aa786ae 0x23f2563cc1709f6 0x13ec4804b0389f6))))))) (q (q (q (q (q (q (w 0x1c2e5dc8b030e16 0x263a581c1170b95 0x1a3418a4b2386b2 0x1b2c0eb80cb178b) (w 0x263c653865915be 0x21f4440826d0aa2 0xd3419f834b1856 0x30e402f83bf176e)) (q (w 0x2ee4563870b1606 0xd5c34e86010bc6 0x242a1abcaa7181e 0x1ee42cc470b8aa2) (w 0x2f0c14b8c48954f 0x1e0439e8a4f047a 0x76c2cb8beb0f16 0x6c4653820b03c2))) (q (q (w 0x17c1df85f5035e 0x2b1c5d388f4958f 0x22ac60d8c671232 0x6740d8888f121a) (w 0x6c448b89111226 0xd344324ac79772 0x6740d3819716da 0xd5e6078357158e)) (q (w 0x2b1e1fe84051929 0x10f2581c0f30765 0xf9421c4b6d87a6 0x18ac2d14bc9945a) (w 0x10ec01384328b47 0x2f3e07984ec8877 0x2f562a9835b10d9 0xd5c61cc50f1409)))) (q (q (q (w 0x13441da4357981e 0x9b41c586ca9893 0x316616d82d1155a 0x25aa63cc6590d95) (w 0x15944d24c858daa 0x1a746074c958c7e 0xb4404f80ba994f 0x19641c986ca996f)) (q (w 0xd5c642891499a7 0x33766698a8099b7 0x2dfc47f81171132 0xd5c4b38cdb0d5e) (w 0x337e36a891499b7 0x19da537c61514dd 0x2e3c66d4c5998b2 0x338e1a6887899c3))) (q (q (w 0x45c44c4ce58aae 0x338a674c38519cf 0x2fcc18a4ce3834e 0x143e181ff0e22) (w 0x2714255822d0b32 0x33941b3818b106e 0x15c419f87cb074a 0x1b2c346834b1942)) (q (w 0x259c1188acd0cb2 0x251402f860119d2 0x338447f8ce30c2a 0xd5c6078cdb194e) (w 0xd5c67088ff19ce 0xd9e30a851e845b 0x336c1ab822d1945 0xd5e02d8c62845b))))) (q (q (q (q (w 0x27161de86310b51 0x171a5f9c47907c5 0x291c26d4c0f8c9e 0x83c18e4c638fa2) (w 0x120c2e3420f86da 0x1f9c3274487890e 0xea420f89228fcf 0x19443394ca38756)) (q (w 0x329e2ce887c8ce7 0x176266dc57d09fd 0x176a670c6510c06 0x1a7a2eac5d90baa) (w 0x1efc4014ce38a26 0x339e101832699cb 0x1b02674c4970829 0x1a045a64ceb8c72))) (q (q (w 0x19f435e4b4d8cf6 0x138e52384e299db 0x1af42d4867d0fa2 0x19445c84b4d969a) (w 0x33c6021841299df 0x19e25b0c04116c1 0x1bcc1864cf38c76 0x2e5a67bc1d719eb)) (q (w 0x33ee3ff8cf98cb2 0x12415685d70455 0x295652a850299fb 0x104a67fc06d0769) (w 0x340e2808d01892e 0x341646485eb11a1 0xfbc4c48bc70b8d 0x341e32885d8978f)))) (q (q (q (w 0x1dde36d87770795 0x7fa250c4a10da1 0x13ba0ffc315170a 0x1a342504d098996) (w 0x2d065a089888943 0x342e31e81f70b71 0x2ada686c3930d99 0x16e23d3c9890f4e)) (q (w 0xdfc67d4d0f8b42 0x2c8e5918cfa9a23 0x1f3a5dac3bf1769 0x88c32f8d139736) (w 0x17ec2d085d49a2b 0x345e13c8bf88bf7 0x1124089811d0dd1 0x346e30a869c9a33))) (q (q (w 0xe1436782a7167d 0xefc51f4d1d956a 0x34862ce85e71a3f 0x1382691c7810845) (w 0xefc2724d25947a 0x14a429784de9a4f 0x7440e9831c8a53 0x34a62d086948a5f)) (q (w 0x13aa695c2e70611 0x2eda696c4e9005a 0x15445f84bb7834e 0x34c628f869e9a5f) (w 0x34ce06c855309c9 0x231269ac51b1409 0x180430b893317ca 0x1f641d783ab0bc6)))))) (q (q (q (q (q (w 0x34e651983089a6f 0x34f60728d3b953a 0x64a69fc6590d9d 0x13826a0c6cf0566) (w 0x1fec34c4d439a72 0x4041eb84f09a8b 0x19741ff85d89a8f 0x132428689ce9a93)) (q (w 0x353607283089a97 0x24fa6a7c511028d 0x31d434c4d518da6 0x354e4c88c2c98eb) (w 0x1bba6aac28703f9 0x2040a54d5785ba 0x356e32e85e09ab3 0x35761d783ab17c9))) (q (q (w 0x5aa510c50d1441 0xf542764d5f866e 0x195c2c386ce9ac3 0x320e0578c829ac7) (w 0x334a487c90f0d31 0x1bcc3e94d658d5e 0x140424b85029acf 0x6ec03d81449ad3)) (q (w 0x13ac23b84ec9ad7 0x322664484ea9adb 0x265a6b7c5190d3d 0x17bc6ae4d718812) (w 0x35d632b86ce9ae7 0x24ca6bbc5e30d39 0x18044994d7998ce 0x10843c08a4f1aba)))) (q (q (q (w 0x341e2d08d069abb 0xea41d680df09c1 0x35f632885d49af7 0x1a722fdc6510bf5) (w 0x1ac1294d7f8c2e 0x132428489fe9b03 0x28ae07c8a2a93ff 0x10f26c1c4c90a1a)) (q (w 0xb746c04d85895e 0x36262fb86989b0f 0x13c26c5c4070871 0x2f326c6c0ff07aa) (w 0x17cc34c4bcd81da 0x364626684ea9b1f 0x19d26c9c98f0749 0x13346b04d95854a))) (q (q (w 0x36662d085ba9b2f 0x1b3a526ca4d0d31 0x177a6cdc493092a 0x35cc4994d9d8806) (w 0x367e30a86011246 0x27d26d0c4cf0a01 0x2044284da389a2 0x2ac42c58ca29b4b)) (q (w 0x1eac3ed8989156e 0x367c499892f0f42 0x178c30086091a6e 0x346c49183ad0d3a) (w 0x144c4958519124e 0x23122c5c8f70d3e 0x162e2c58ca39afe 0x162c427811f11ed))))) (q (q (q (q (w 0x367e04980be9a6f 0x293c6b985fb1265 0xd6c49f8d2f0f36 0x2edc4388d37045a) (w 0x213c02f88f70752 0x17ee68d89230b16 0x293c6678d731af1 0x237c6bd879b022e)) (q (w 0x24ac55489270bf6 0x213c68d89231a6e 0x35722fdc8f70b16 0xeac02f85fb0bc6) (w 0x162c42788f70752 0x162e6518d1b1246 0x19da2fdc6570ffd 0xf5421948f7895e))) (q (q (w 0x328e1fe84af0c16 0x1872667c65b0ce1 0x366c33a461d8462 0x357628b8d8c9a6f) (w 0x35462c58d511275 0x2e5c6b9c38318f1 0x24dc36b890d0d5e 0x162e6a8858b1276)) (q (w 0x28826a8c6af18f1 0x1a3c2db4a2181fe 0x2434688893e9af3 0x162c49b86d70da6) (w 0x363617d8324926f 0x35562dd8d550b6d 0x3bc6cb4da78d1e 0x36a6036814c9b2f)))) (q (q (q (w 0x193a6d5c63d0b7d 0x2ca449d4dad853a 0x27844484daf926e 0x316a6d8c5790406) (w 0x2fc462dc5a90a8a 0x249c697893f0d5e 0x1e6c1d783a91ade 0x36c42e64bf18f92)) (q (w 0x2fc44cc8a4f09f2 0x162c1d783ad0756 0x231428d89e297e3 0x2fc42f385e91246) (w 0x2fc459a893297e3 0x36bc49789371276 0x34be1bf832697e3 0x24ac49b8ce31275))) (q (q (w 0x87c192492b97e2 0x1040218a54926f 0x7c4076831494ab 0x36966d2814a97e3) (w 0xca26d7c63d0b71 0x7c45434db18722 0x21c61a688709b67 0x10cc21d847907c9)) (q (w 0x18e45cf86709b6b 0x2400787c0973f 0x31226dbc95b001a 0x31262828501081a) (w 0x83c1b580c10eb9 0x1824588475d863a 0x14c616485309b73 0x2a3432a82cb0ce1))))))))) (q (q (q (q (q (q (q (q (w 0x86c16582529b77 0x126402184149b7b 0x10826dfc433087a 0x8d65b783ef046a) (w 0x84a6e0c02f03f9 0x84e2e385cd053a 0x370e06980e70dd1 0x24006800f0ff1)) (q (w 0x3cc3754dc590be 0x290c3ff4dc7899a 0x372e199826c9b93 0xc226e6c6c10516) (w 0x133c66d48139026 0x52403e851c99b7 0x19242de4dcf828a 0x1d1c09686e68c93))) (q (q (w 0x374e24183f89ba3 0x221c06581bb0289 0x20a4523812b09c2 0x16b4026805d0fa2) (w 0x182445a83bf15ae 0x12fc0ea81cf0bc6 0x146445988b10d3a 0xe3c54048298a26)) (q (w 0x22aa56bc98d1172 0x2b5c45e86d5171e 0x7441f785cc95af 0x74461f4dd583aa) (w 0x4144d14c3f839e 0x375e5c28b889347 0x16b26ecc6d31175 0x7540e78ddb877e)))) (q (q (q (w 0x377e36b88aa9bbb 0x29025f7c62f17dd 0x88c5a14de186f6 0x378e36988bc9687) (w 0x4f26f2ca4d09bd 0x1b5c45d4de780b2 0x35164cd8d449bd3 0x22a26f5c6930629)) (q (w 0x22ba6f6cad7023e 0x229434f86151052 0x2b5c454869d1afe 0x8b2414cded108a) (w 0x229467188450c12 0x20a4459869d1afe 0x13242848d609053 0x37b61b48bd695af))) (q (q (w 0x221e08b852f110e 0x20a445d834f1bbd 0x37c63268ae69bdf 0x269a6f9c47907c1) (w 0x37bc6f14df58aa2 0x32414c8291176 0x194455d4de3893a 0x2e4e2668b929bdf)) (q (w 0x2b320d1c1a30279 0x296a596c34b165a 0x1ac0a24df786fe 0x28c40e783069bf3) (w 0x37ee0e98829114e 0x23da6fec3d509dd 0x7ac12a48f78cae 0x2cd445b4dff80ea))))) (q (q (q (q (w 0x1f5c53788af1baa 0x22c436988bb1bf6 0x1b4c34e88ba9bab 0x37726eacdd50bc6) (w 0x22d445b8b6f14a2 0x18543048601115e 0x37ee34e85e303a2 0xc826eacdd91baa)) (q (w 0x27744554e0185f2 0x1bcc18349dd8dae 0x381634c88051c07 0x229c54e835510cd) (w 0x37546ef88bd1052 0x20428e4ddf897e 0x22ea703c149028a 0x74c1834ddf9bbe))) (q (q (w 0x382641488a7039e 0x377c3d28e0b8de6 0x1a2c2774ddf9bf6 0x377c6b788b09bf7) (w 0x30fc3ea8b6e9bbf 0x185430088af116e 0x178c0e88b29116a 0x30fe6ef88450d3a)) (q (w 0x22dc5b78e030fb9 0x184430388af116a 0x73c0e981d10c36 0x181e34e8829114e) (w 0x181e3038c3f1149 0x30b2308c1bd0749 0x181c45d861b9462 0x20a445381cf060e)))) (q (q (q (w 0x181c6f44c2d83a6 0x22e467c8b9e987f 0x22ac61685e3173f 0x30b66ea88bd187e) (w 0x1a642f28c35116d 0x30b445a8e0b100a 0x181c45d8dd5117a 0xc1a297c52f06d2)) (q (w 0x74c29787611462 0x74e41488a7039e 0x22e436b8d111155 0x22a46ea88bd0a5f) (w 0x74e30388bb03a6 0x35f2303ca3309bd 0x17d46ee4c2d8c02 0x33e66718844987f))) (q (q (w 0x229a688cbb91161 0x1bcc67c882915de 0x22d44578c3f0fa6 0x22cc34e86090c2a) (w 0x34446bf88a503a6 0x24b2577c1d31166 0x2bbc6f4492d8196 0x22ec2f88ddc987f)) (q (w 0x1dc21c4cf995de 0x133c6f14d1187b2 0x2d844fa8505145a 0x17646888da30ed6) (w 0x22cc45c85a10806 0x17dc45a88af03a6 0x27d657788bb0be6 0x14be577852f1175)))))) (q (q (q (q (q (w 0x8ea516c3691869 0x1d8c0a58739009a 0x28b43cf8a8b0196 0x20a445381cf03a2) (w 0x27d629788a913ea 0x31242818497001d 0x13ac6b6855f0ed6 0x22c403580750992)) (q (w 0x1e7c06580e50296 0x22941aa8867145a 0x73c45c81d113ea 0x74c4598829114e) (w 0xf8a3b5c52f1152 0x13242768d6d173e 0x52c458808100ea 0x20a445380cb01ca))) (q (q (w 0xd5443381d31166 0x1e7c1b48cfa90cf 0x73c45c81d110ce 0x14bc4548829114e) (w 0xda445c8cfa839f 0x2e7c5f786708f3f 0x2f2c2e482b70c9a 0x1d8c4c887390fb2)) (q (w 0x17b43cf8a8b0ec2 0x1dac45b81cf114a 0x7540e8852f1152 0x20a44538aef1176) (w 0x73c61f88aa839f 0x33e470587d2839f 0x1b5c4558b9f116a 0x14344588aef1176)))) (q (q (q (w 0x22cc0e78511115e 0xbc1f041cf83a6 0x22d42f2869883a3 0x277445588b7173e) (w 0x382451887fd0dae 0x38220eacaef1176 0x754454888713ae 0x73c42281d31166)) (q (w 0x22ec30d8e08839f 0x22f40e785e315de 0x73c5778dd8839f 0x74e495884e839f) (w 0x11720eac3af0b3d 0x35ec0e9445d875e 0x167e28b8d968a5f 0x2e2a3b5c5111b45))) (q (q (w 0x17945c1479f8bca 0x21163028dbc9053 0x2022427c5091945 0x1abc47c48098abe) (w 0x221e2f28c2690cf 0x32aa452c5f517d5 0x70c5a448a78a12 0x22ae3028dba9153)) (q (w 0x42608480070219 0x2f0a086c2f717e1 0x133466548af8bd2 0x22ce2288cba9163) (w 0x2f2245ac38f1a29 0x25b245bc439005a 0x24f245cc5ed0be6 0x112245dc8d700de))))) (q (q (q (q (w 0x2a3a45ec5470a9e 0x2d7468248f98b3a 0x298c53d88529257 0x17946a988f893bb) (w 0x1a6440787fc93eb 0x29643fe4a2d8be2 0xb9c7014a638d32 0xa7c371823694f7)) (q (w 0x22bc10585e91842 0x307406086e68dc7 0x264418585ad003e 0x162c17387351462) (w 0x17a40ef859d062e 0x130c3434a8f839e 0x2ff437383c90d4e 0x24c400c841b08d2))) (q (q (w 0x29ec3e985ad0b56 0x2a3c11d8237006e 0x1d1c37287790fbe 0x173465c83170b16) (w 0x1b8c2ce820b0bd2 0x22bc31081df05ce 0x131c34346e3839e 0x2ecc34344c78d56)) (q (w 0x2fe43ba86a90792 0x1aa60e784690f22 0x1a1c36d84c11761 0x1b8c35486ab098e) (w 0x16ac20d846904ea 0x162c53d87d30b5a 0x22bc3108cb9062e 0x173411d8037046e)))) (q (q (q (w 0x73c2ce820b0bd2 0x1a1e0f2830a898f 0x12fc1df8a8909b5 0x834027823a8d53) (w 0x1dde0e787768eeb 0x24c632082db0cf1 0x151426f8a33061d 0x1dec3f14a8f8d82)) (q (w 0x1e263c48b6e8ef7 0x1e1c5ac82350b59 0x2adc3cd87a1149e 0x5ca11ac59d097e) (w 0x56456e8357011e 0x1f7c3f286db0dfa 0x7840ed8bf90c6e 0x16a4231848307e6))) (q (q (w 0x2d644528abd0b5a 0x2ed406c87a10f0e 0x8d448a8ce3109a 0x21bc35c890d0a8a) (w 0x185c46185e306b6 0x180448c859d1222 0x245c48986151542 0x26920acc1cf0c12)) (q (w 0x1e845ac85a90c5e 0x2454671884d176a 0x5642a9859d046a 0xd6c43789131542) (w 0x246430b88c30bc6 0x244430489170c02 0x2ee448a41598c2a 0x47c5bf88f482e7))))))) (q (q (q (q (q (q (w 0x21340ac8173123a 0x7420acc1591ade 0x56434e417388ee 0x13846e188bc82b3) (w 0x16b20e8c1cf156e 0x172237ec30b1ace 0xa5e14b829314fe 0x94428806b0769)) (q (w 0xfbc2e347e38d26 0x31a255ec59d14ff 0x25c40674add8d5e 0x242c5d388a2819f) (w 0x3046004aef91e6 0x9425aec1cf027a 0x29f25b0c06b043a 0x73c27c811307ea))) (q (q (w 0x2c0e0828b0294fb 0x136a5c5c4cf0a0d 0x1ba43bb84490a96 0x1c040744b9f839e) (w 0x79a5d8c1cf0db6 0xab4365427184e2 0x2b3431486ca9787 0xe841d1824b1786)) (q (w 0x268c0f7868d00ea 0x14c4156824a9347 0x5125e1c629159a 0x268e07f80751346) (w 0x11641d8856f09dd 0xb741254bcb889a 0x2fbe1f184ee97d7 0x2cb25f8c6d31301)))) (q (q (q (w 0x2fc459d4c27930a 0xe8c1258219159a 0x1a4c5e5806b028a 0x3fc08681f1062a) (w 0xd341a785191346 0x189c25d8674987f 0x864566845108ae 0x2f0c0e383a30496)) (q (w 0xbdc5e5806b028a 0x268c07f83150d26 0xd3419f834f0a2e 0x5141d086ca9787) (w 0x15bc27784cd0fc6 0x18a4228845b07c6 0xd3c28b80ff0c5a 0x126420743e3869a))) (q (q (w 0x1b2c159804b0ba2 0x1a2c1da82191b02 0x196c207804a8ba3 0x14dc5f7440f8566) (w 0x28c3678589089e 0x211410c840f056a 0x143428b85d11796 0x14c4566834d069e)) (q (w 0x2f0c19f89a307c6 0x5141d081bd187e 0x14ec5f740a381fe 0x13346e3816b089e) (w 0x5140de80a30ba3 0xcfc28b89a301fe 0x2f2a051cc3f069a 0x17423f1c0ff0fc6))))) (q (q (q (q (w 0x50c03587e306ee 0x2f0c1f185310146 0xd3c19f834d187e 0x145c4d180ff0696) (w 0xdde10c824a8147 0x268c1298d810fc5 0xf8e0f8834d069e 0x53e1d18247029d)) (q (w 0x94c1f180811161 0x3fc051814f03e2 0x14c41bb826c829f 0x32245e5845b00d6) (w 0xcfc1a6869305ee 0x3fc18a834b069e 0x52a1bbc0a31346 0xddc05180ff0486))) (q (q (w 0x53c124814a87c7 0x28c07f837707c6 0x209c0d488648147 0x66c0cf8824829f) (w 0x18a459b414f829e 0x4b45d842498bc2 0x372a1bbc11f024a 0x282c0be82af0512)) (q (w 0x249445843e38322 0x12428245d181e6 0x209e02185048fc7 0x264a422c77f07f1) (w 0x1a3c27748b185d2 0x264e0e78b32924b 0x2eea4d1c1cf16e1 0x73c36d4a0b839e)))) (q (q (q (w 0xe0e780028db7 0x2eca36fc1cf0dbd 0x73c3744b33839e 0x1b860e786e08dd3) (w 0x1d1a373c1cf0dcd 0x73c3a14747839e 0x1b960e786e48e87 0x97a39fc1cf0e7d)) (q (w 0x73c09a425f839e 0x1c760e7871c826b 0x331259bc1cf1925 0x73c6004b71839e) (w 0x1d260e787489767 0x34625ddc1cf177d 0x73c3ae4bbf839e 0x204e0e788128ebb))) (q (q (w 0x37425e1c1cf1b85 0x14dc2c441cf839e 0x2fbe25186789797 0x3006430850d12d1) (w 0x3004285851910ad 0x1ac10e82529803 0x254c2898854987f 0x3ac07a893c98d3)) (q (w 0x328e37087e89927 0x31a634b8c0118d1 0x32ae4b081df1199 0x32e64a884ab107d) (w 0x18da65dcbc30891 0x167447c85ab08d2 0x1b6c37b4cc583be 0x347a031c0630def)))))) (q (q (q (q (q (w 0x12cc3374ccb8b3a 0x1ba42244cf98c7e 0x12941f4841e9a0b 0x345631c86789a23) (w 0x93268cc1df0615 0x1b0268fc253004a 0x35c43b4d538d1a 0x1a4c1914d7b81be)) (q (w 0xfc45e1845c9afb 0x1b7c0974d9787de 0x984133835e825f 0x36ee0608bb09b47) (w 0x36f62bb85730f21 0xc9c19182171531 0x370e52186d09533 0x13c26e5c3bb1a09))) (q (q (w 0x37461eb80fd0a2e 0x18ac31486010ba9 0x1bcc4f489f69bab 0x27de34c88050ffa) (w 0x176a6ecc0430821 0x77c11f4ddd8bf2 0x299c1c285889bbf 0x2a2a533c45b08ae)) (q (w 0x18b43654de38416 0x8f21cfc39f0c52 0x27544c44de98416 0x253425f8b6f1c07) (w 0x1a7c6b7851b12b6 0x382e1df82349c13 0x220648780d71101 0x107a706c2691675)))) (q (q (q (w 0x1ba44224e0f87de 0x189c31686c0908b 0x16e46e085b69c23 0x385607a81449c27) (w 0x52a70bc0ef0291 0x18a42ea4e1981de 0x1b5c4c0462b8c56 0xe7c48e862b1c37)) (q (w 0x387636b891c8c57 0x18044c08e1f873e 0x156c3c8462b8c56 0x38863708bb10a9a) (w 0x13ba70ece1d1301 0x13dc3cf47f18fe2 0x387c34e89809c47 0x384670889849c4b))) (q (q (w 0x389e17482eb1415 0x8fa714c3bf11f1 0xfbc5a04e2b83ba 0x18637b80609683) (w 0x1bde2a285511c21 0x82c2c28b4112cd 0x9ac1348907072a 0x25e42f78571073e)) (q (w 0x384652789990c56 0x115c1c88ce30b11 0x18b436486cb08b6 0x38244b34e2d8c52) (w 0x241c1ca820b0b0a 0x18ac4bc826b1c5a 0x389430489710d96 0x1b242b88269073e))))) (q (q (q (q (w 0x23ba134c6290c5a 0x8fc2c481df09f6 0x1dc470887370722 0xadc22d84570eda) (w 0x6c41ce805f12e2 0xda41cf891d056e 0x9ac134885e84d7 0x18b430486cb0d92)) (q (w 0x386c71285e30c52 0x386a134c39f123a 0xe7c48e8269169e 0x185c4c042699c4a) (w 0x389413488d51c3e 0x18b41b486ca84d3 0x304c18e426b8c52 0x23bc06f8ade873f))) (q (q (w 0xefc0d8822d00be 0x17c11f462b92e2 0x140c67881468e6f 0x304e02485028ee3) (w 0x38264cc8a4f1681 0x8d2708c0490825 0x1f545c14e1b8bde 0x18a43384e1f952e)) (q (w 0x2f1a712c2690c4e 0x2adc3cd8999149e 0x256c4a686f7097e 0x338c6b7851b12ce) (w 0x167471285e30c5a 0x299c3654bc78d3e 0x299e27986290c5a 0x1e0c47789911c51)))) (q (q (q (w 0x235425188a5045a 0x25344ad86170cea 0x299c4b38c390a16 0x18a434f8bc710be) (w 0x38942f182690c4e 0x22966ea89790b4a 0x3894452860912e1 0x253625f84da914b)) (q (w 0x16a62d48ad3083d 0x299e712861711a9 0x1eb418e86851311 0x2dbc3ee87db0ece) (w 0x16241c889070416 0x1b2c36483690ae2 0x116c22b86290c5a 0x18244b88b4f14ce))) (q (q (w 0x3894300897912ce 0x18ac671885e88b7 0x299c2798b4f0dee 0x2ee44ad88a5123a) (w 0x116e712860908b6 0x532315c0f90291 0x77c183406580ca 0x229602384128def)) (q (w 0x116c4c083551101 0x256e1bf83229103 0x220417282e7120e 0x220670688ef130a) (w 0x2fc24b3c3bf09c1 0x19c42f1888108b6 0x220613486270c52 0x18b6314862d15d5)))))))) (q (q (q (q (q (q (q (w 0x217e42f88811239 0xc1a440c0cd1a09 0xbb418e491d85d2 0x299e3be83cc930b) (w 0x2bae06f83bf14b1 0x2cda5a7ca0b0b99 0xafc11f4bc78dce 0xbec5844bf183b6)) (q (w 0xf1c2d64b09899a 0xfdc3cf4dd583c2 0x1b5c42f4e2d841a 0x298a42fc45b1302) (w 0x8243704a6381be 0x4743744e2f8e86 0xef420f4e318226 0x38d61be83a49c67))) (q (q (w 0x3892580c1011601 0x1d470a4e258bc6 0x387622d8e1c9c2b 0x1b82706c6d31c19) (w 0x8cc1834e37825a 0x38344c04e399516 0x14446ac4e0d88b6 0x38367068e1c9c77)) (q (w 0x25e40ef85f912e1 0x1d9c3798de3060e 0x241c3388c2f05ce 0x9a431386290c5a) (w 0x3834477826b1c3a 0x235646a845b1302 0xc1c10181d70495 0x20143b386f31516)))) (q (q (q (w 0x186425d807b0d32 0x241c33a867105ce 0x383447788d50c5a 0x11443148e1d04d6) (w 0x2604134862708ae 0x18da134c85f08b6 0x1146370826b8fc2 0x29ea22bc60d0401)) (q (w 0x70c315445b83be 0x18a61df89e48c4f 0x1a1454e462b956e 0x18b637989e91a9a) (w 0x9a242fc0e70dc1 0xec6dd42699c4a 0x1fec4cc84bf09f2 0x8fa46ac1d30d32))) (q (q (w 0x14d2477c01503c2 0x313c26d4907865a 0x1d043f94971878a 0x193a12ec62504ba) (w 0x8cc5c1879f0916 0x1f943f78bfd110e 0xfd424747419842 0xc12e844914fa)) (q (w 0x293c4cc84bf1c62 0x25e61c88c34891f 0x248212ec62304b9 0x151c26f49819856) (w 0x12fc34c87fd13d2 0x29ee1a78c6e93cb 0x241e33f890705e1 0x30be4368b8f10dd))))) (q (q (q (q (w 0x1fca627ccb11b61 0x26042a586a7120e 0x123c4f280d914f6 0x16746ea89710dce) (w 0x1fec36b8301097e 0x1a643fe899113d2 0x29ea247c11d0226 0x27a426f86d70aa6)) (q (w 0x152e34c84bf0ffa 0x228a353c5511241 0x1544485892117a6 0x27a436b84df0a96) (w 0x46434c84bf0ffa 0x8fc14882148a97 0x88c1a249818476 0x223c48c82f31b62))) (q (q (w 0xd341348c2f11ea 0x123c2a580d9185e 0x22f2247c6d70232 0x12fc26f85771c62) (w 0x152e34c87fd13d2 0xf1c1a789e59236 0x1ff44f484bf09c2 0xd3443f4c6f8d32)) (q (w 0x1ff44f48983164e 0x31bc4f2854b0d32 0x27a425f84e1078e 0x31ea4f2c6990ffa) (w 0x1b5c4f280d914f6 0x1b4c6154c6f891e 0x123c4f280d918de 0x364438448f8dae)))) (q (q (q (w 0x27a41d4890d09c2 0x21c408f848e90e3 0x1b5c25f86990ffa 0x21c65e98888891f) (w 0x230436b88c30232 0xe1456e448f891e 0x123e08f848e93cb 0x1fcc0f3825905e1)) (q (w 0x1cb4394852b1302 0x117402f83e9177e 0x38c43bb86df0dce 0xeac08e8113023e) (w 0xbc6233899909f2 0x8ec2fe82030bb9 0xf0400c80211222 0xf9c48c85a105e2))) (q (q (w 0x245c4cc84bf09f2 0x84627452b9236 0x14ac1f787770032 0xc0447a888f05e6) (w 0x44c08f88050e7a 0x13e41d58119023a 0x138423387fb1332 0x1ff44f484bf09be)) (q (w 0xe6c11f452b8d32 0x177600c80211846 0x2b761d583ef0eee 0x47c001825d05e1) (w 0x13e41d5811d0226 0xbcc6d842f19332 0x2b762338adc97a7 0x14ac56e85dd05e1)))))) (q (q (q (q (q (w 0x1c4418084df09c2 0x1ff44f488050e7a 0x1fec4cc84bf09f2 0x14ae08e81130d32) (w 0x136c2eec4610b31 0xfbc1fa8b9f0ab2 0x200c3df87fd13d2 0x266425f84f90756)) (q (w 0x95c10a45598ff6 0x260413881e7047a 0x29ec2ac892084af 0x1ca412b800304ba) (w 0xeac36f872d0dce 0x1fec4cc84bf09f2 0xc0434c88050e7a 0x37409c813b0dae))) (q (q (w 0x47c247852b01b2 0x240206ec11d0226 0xfbc3bb413b8c72 0xeac08e811305e2) (w 0xbc6233899909f2 0x228a295c34d185d 0x1b122acc90b1746 0x8ec1018559164e)) (q (w 0xd3c17880190042 0x1cf418084df09c2 0x47c3fe89e9100a 0x1a643fd84bf0232) (w 0xbc406c852a85e3 0x123c08f80dd072e 0x3174242844881bb 0x38c4001877704ba)))) (q (q (q (w 0x13dc089811f0752 0x56e0ad833085e3 0xe6c47a8bd3111d 0x80c6118119023e) (w 0x1cf4010823f0476 0x137c23382f10032 0x14a44028711023a 0x1fec4018ab101ba)) (q (w 0x12fc2708301091e 0xcc634c87fd13d2 0x1b14598834f0ab1 0x8411d82030662) (w 0x47c08c82f10032 0x1cf43fd848f0602 0x37429488031562 0x13842338805023a))) (q (q (w 0x1ff44f484bf09be 0x1b846de42f18d32 0xe6e60f88f48663 0x3742b886d718f6) (w 0x1b1206ec119023e 0xbc406c80dd023e 0xbc635687f281bb 0x1b9c396872904ad)) (q (w 0x9c411d42578dbe 0x2114394820b1bd2 0x9c411e45298dce 0x106c3bb42718476) (w 0x6c409e452b8032 0x13e4089811d0a56 0x201438888c5091e 0x138423387fb1332))))) (q (q (q (q (w 0x1ff44f484bf09be 0x4f2247c0dd0d32 0x1c442a5858f0032 0x12fc27084df100a) (w 0x152e34c87fd13d2 0x37446988c5091e 0x46443888c0891f 0x37424788c3023e)) (q (w 0x156636988d8891f 0x123c06c886906b6 0x77c18740dd81ba 0x163e3f28636891f) (w 0x2374356c37d1869 0x47453e86d711d6 0x1fec4cc84f90756 0x222c08f88db11da))) (q (q (w 0x23cc2a785470232 0x27a425f84df0aa2 0x2372362c6990ffa 0x1b1461181b106aa) (w 0x15442a988f310d6 0x27a4402871109be 0x1b1634c84bf0ffa 0x2ae4369835511e5)) (q (w 0x1b14438c6d711ba 0x2014379848e8d8b 0x112256ec69901be 0x44c718877707d2) (w 0x4f2593c3ab023a 0x2b745cfc52b0b2a 0x37c26f84e10a9e 0x44c08e83ab0d8a)))) (q (q (q (w 0x201438884bf09f2 0x1fec4cc87fd13d2 0x21c42a546c58d32 0x37436288df11da) (w 0x241417289e690e3 0x188c44f811f0fe6 0x14bc06f854b0c4a 0x12fc362857910e2)) (q (w 0x1a643fe89e90ff6 0x78c18746c581ba 0x1b5c35688c290e3 0x119c1e38a7d11a2) (w 0x1fec4cc854709c2 0x12fc26f855111b2 0x47434c87fd13d2 0x464444811f1182))) (q (q (w 0x234c45f80df0a96 0x2e7c36280dd118a 0x152c27c8113023a 0x37c26f84e108ce) (w 0x1b1445f88c511a6 0x1fec38889e91332 0x37434c88050ffa 0x9a45c440dd897e)) (q (w 0x2b7659b839c8d5b 0x2e2613486af19b9 0x23a25cfc06d0f8d 0x31da5d1c8f3138e) (w 0xbcc6eb4bd38bfa 0xf041f48d04983f 0xfd4103871c985f 0x31be3488328989f))))))) (q (q (q (q (q (q (w 0x154c2a886d718e1 0x32c436b88dc9963 0x25445e9897c9963 0x21241a7886297a7) (w 0x36c61aa886a99bb 0x30ae6158dbb91e6 0x137c65885530aa2 0x12fc34c87fd13d2)) (q (w 0x375e5c7890a9963 0xc8c1ba837b04d9 0x156c6824e0d84d2 0x3192071c0e30a9a) (w 0x188c3f9454d802a 0x1cb44c0455b8c4a 0xaee15d874298cb 0x95a70ec1d9061d))) (q (q (w 0x24d212bc01f077e 0x16f42df85a10c16 0x2e361348b8c926b 0x2372516c3bf1459) (w 0x1cbc4c04c7198e2 0x313e11d8743189e 0xc22683c5f91a0d 0x1d440ea4e2585d6)) (q (w 0xbc271ec3e907de 0xbc61f48e3d0ea2 0x23d25b4cb6912f9 0x372271ec86d06aa) (w 0x9a45214dc984d2 0xaea71fc3291487 0x2a3443e42bb8582 0x9a431c85bd0b42)))) (q (q (q (w 0x18e430585be9c83 0x391603089809c87 0x95e1f7841b04ad 0xa6614c829b0311) (w 0x8dc14a82930311 0xa4e390873d0532 0xa7c15081990311 0x282c11e8b8300c2)) (q (w 0x1d0c2218157108a 0x8520ccc1d30dc2 0xfa41f784490e62 0xa6635f85bc852b) (w 0xa6e07381dd1419 0x16845408d651139 0x9a431c89350532 0x38a14cc3e716d2))) (q (q (w 0x106c18c84db0ab6 0x22ba071c23f046e 0x1ba43f788450c9e 0xc7419587f28543) (w 0xbb411985a70e63 0x24d662688ec8467 0xa54175825b05e1 0xa561dd84bf185e)) (q (w 0x246c48282e512b5 0x74c25f82950ab6 0x4942ad8c2e852b 0x74c25f829505ce) (w 0x216214ac3bb0076 0xa3c0a488631c82 0x1fcc355874305e3 0x365c18181970dc2))))) (q (q (q (q (w 0x137c2cc80cb0182 0x76414a84470a8e 0x106411e823f03ae 0x74c1dc83c10836) (w 0x200c3df88050e7a 0xec3fe89e9153a 0x1fec4cc898909f2 0x105c28e84bf0d32)) (q (w 0x1b5c26a869709e6 0x246c1aa8982852b 0x2f0c45e844790fe 0x1b5c14a84db09c2) (w 0x1ff44f48a9d03a6 0x266427c83e90076 0xa5625f86990ff6 0x24125b4ce25185d))) (q (q (w 0x246c17282e712b6 0x2da42704c4d8ab6 0x151c2a788bd1786 0xb1a5b4c3e9097e) (w 0x75c0ec819f05e2 0x1cb40658981025e 0x74c06086df0e96 0x1aac15d42f1832e)) (q (w 0xb9c09587f30366 0x1b842cc872305e2 0x10641dd8c2f0dbe 0x39c6cb83b90836) (w 0x2da426f84db0182 0x74c14a86d7189a 0x1efc40286f30e7a 0x1ff44f48a9d1006)))) (q (q (q (w 0x26644c484f90076 0x147425f86990ff6 0x135434b84f3082e 0x14ac71542958da6) (w 0x1f3c48242f18eee 0x80c1488c4f1236 0xc2c11d82e505d2 0xbc40ee829b1c3a)) (q (w 0x1b5c71287770a56 0x1bcc39e81d309b2 0x266427c803b100a 0xa5425f86990ff6) (w 0x852178c54f0a8e 0xc0c0ae82370526 0x6220aec73d05d2 0x1fcc3c9832f0656))) (q (q (w 0x4bc2ca872102ba 0x1b7c39686e10e2a 0x25b20aec1d30182 0x2f4a149c9471916) (w 0x2a2c101829319d6 0x1fcc35287930656 0x12340ea815d05ce 0x15141f387671316)) (q (w 0x13e401d80c10dce 0x39120aec1d31332 0x1b8417483030576 0xa4e0e986df0e5a) (w 0x96c0c4819f058d 0x1e4c197832b04b2 0x1d3409782930fe6 0x30437381d50dc2)))))) (q (q (q (q (q (w 0xcac71c425b83a6 0x96c17387f30f26 0x262c246815d03aa 0x1b9c36b8447117a) (w 0x138406080e71786 0x1d9c0e9854705e2 0x201437987210e7a 0xec3fe89e9153a)) (q (w 0x1a643fd899909f2 0x245a0aec295097e 0x390c48841d5971a 0xa4e1aa887484b7) (w 0x754178c25b1c86 0x218c6e7883e83ab 0x754195c4f30d2e 0x67c030823f03ae))) (q (q (w 0x1cf40e984d5025e 0x1ff44f48a9d100a 0x32c01d84bf0d32 0x65c36b80e70182) (w 0x21ec1aa8916888f 0x343e342f185e2 0x1b3c2bf8009001e 0x16fc21b8663095e)) (q (w 0x2ea44a889750c16 0x8dc1b481d705e2 0x37a41058de3009a 0x1cf43b38447062e) (w 0xee41f38a9d100a 0x1b5c21f884508be 0x39c3bb84610b32 0x1fec4cc84f90076)))) (q (q (q (w 0x74c26f80c1052a 0x12fc3fe89e909b6 0x57434c88030f7e 0x38f2223c26901ba) (w 0xc1c172848d9c7e 0x80c14882c704de 0xcac0ea81d70476 0x1354097819f00c2)) (q (w 0x2a7440286f30e7a 0x12fc34c87fd13d2 0x1b5c0e986e10e9a 0x182c2dd41d5832e) (w 0x75c178895112ea 0x2c42e4823b0b36 0x82c14b81b30c9e 0x1b5c22381d50256))) (q (q (w 0x10fc23088450b32 0x1b843bb87ef0e4a 0x3040738bc30772 0x57426f84db0196) (w 0x201439e876703a6 0x2a7440187bf149e 0x13e401d87fd13d2 0x12fc34c87fb1332)) (q (w 0x2c636980dd052a 0x1b5c0588c731745 0x5762a985510a8a 0x4bc3bb819b0bb9) (w 0x7c06081d304ae 0xd3c4e441b38076 0xa6448b41d59746 0xa560a48cdc84af))))) (q (q (q (q (w 0x306448c425784ae 0x75c07182b7052a 0x32c0e984bf04ae 0xfa4095803b0182) (w 0x7542b6847b08e6 0x218a071c17109aa 0x30bc29380e30292 0x80c18c81970ab6)) (q (w 0xeec28e82710b32 0x105c4c4841b0832 0x32c27984d50d2e 0x1b9c39483b90dae) (w 0x6cc01d81d30182 0x266427c801f11aa 0x1ff44f484db0ff6 0x1cf440187bf097e))) (q (q (w 0x32c40ae8699100a 0x182071c0dd0162 0x118429485990352 0x7560e98777087e) (w 0x6cc0ea86d301c5 0x13e400f803b11aa 0x27a44cc87bf09b6 0x1fec40180c10e7a)) (q (w 0x12fc34c88050ffa 0x5740588cb101ba 0x123c26c880e8163 0x1a643fe88050de6) (w 0x8fc3a0898081c7 0x38fc246890a82bb 0x9bc101830705ca 0x374c0598cc5152e)))) (q (q (q (w 0x574030819f0b32 0x77c379873d025e 0x1b7c39687e50efe 0x30d2059c1d30076) (w 0x2a0c059415d870a 0x2a7440187bf149e 0x34c36b81d31786 0x13e401d848f01ce)) (q (w 0x201437987fb1332 0xf1455b81df1322 0x27a406e80e309b6 0x2c425f86990ffa) (w 0xc6c0ad40b38da6 0x1c4c39582150256 0xec5fe87490fbe 0x19ec2ce82750522))) (q (q (w 0x37545fd823b0d06 0x235400a801d11de 0x3742a3854f0aa6 0x1cf40598cb10162) (w 0x13e43fe8991100a 0x12fc34c87fb1332 0x664045817681c7 0x241c0ab87f30d56)) (q (w 0x1124256859d0e82 0x66c2cc84831ba6 0x1b9c527812f04ba 0x1ba43cc877f0006) (w 0x24820adc1d30076 0x66613488dd1502 0xd3c475815d1115 0xa3c0cc832b02bb)))))))))) (q (q (q (w 0x6ce09582ed0e86 0x7565508c8b1231 0x5744be8c8b12a1 0x8cc11e820303aa) (w 0x169c0d987f30f26 0x169425f84d503b6 0x201439e87670ff6 0x364a0aec12b0d32)) (q (w 0xb1c0ea826f04d2 0x8ec15b82910406 0x6a4030815d047e 0x110c2228599032e) (w 0x32c2d283f91ba6 0x1d34374877f07ce 0x1b5c0e9803b0dc2 0xf1c1e288d502b6))) (q (w 0x38c4f48ab709b6 0x200c3df899909f2 0x1cf4390871f0ffa 0x1fec65880c1100a) (w 0x37405880b30d32 0x15d897e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(48,178283313818643190094904737796),(49,178283314408939000453610389508),(50,972865490711093383),(81,959372835650085017),(88,415984427043304293875850059817),(89,415984427043277268429660659753),(98,1531274456545304595),(103,1026940575633997924),(106,10330320812410021150725),(110,6198651001501764984857),(113,3407751859117066795030675423141929),(132,954862087519273109),(134,1031423831812808851),(151,19949268407122526182883332),(154,25994340335143130677428228),(157,1139541010067259446),(167,86871888756769),(172,1139547607808778304),(173,6268794805568861665474479146744373904417608590824659251870342877803947163031974330372),(174,3407751859117066831060022197919785),(175,1270082716897075218),(180,9224371956933029240979),(185,995412079304810661),(204,864786794288775220),(209,10330307299411780313096),(231,2150150839503328814783444000325636),(232,462801633332154305006859991991716107689990),(233,548888),(243,10773348927599370608644),(255,8412530547011919970436),(263,11437445232199360462895),(265,7261830578286269596025549368918022),(278,1026920226614485017),(282,2109625644956638050465994297081897),(292,8523413684433733386406),(301,76473007582222145362133056),(303,1806001728584532012),(306,8781695134059420057773),(308,235),(309,1783493629475127340),(312,6004316231099598000573751083728900),(320,130857454665901),(329,1139520669840113692),(333,11363577185613537157125),(336,3991970877574651069675960339124778832918265860),(349,14610298719827592028177),(361,8560158544446727987336),(376,76471789952947508746911772),(386,227796987340456418969676578828),(408,262472003526792244403747471364),(418,128655008579741),(427,12101532526851450413073),(432,138551351476380),(434,138550546129052),(435,9187528006731908677784),(443,26296571794562482897592324),(461,9335052405971721043998),(463,886458763716739087169086742566),(467,80273342496835),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(484,11953868503918762827780),(485,11953940561512800755716),(486,11953940565911115702276),(496,954875284611965060),(497,4746633559128757341112566428147860),(498,1026937276964839556),(509,12027736550504854511622),(519,591804859909146892270897791111),(520,963883583378350214),(521,1035941177416278150),(522,1035945575865442438),(541,8560262142083443769477),(548,15053020595190753755202),(550,112709740839044),(552,307042075775561167789715668996),(553,113809252466820),(555,8596993480850920480900),(556,120406322233476),(557,1950114167680049193),(558,224307217989731),(579,13208337187768711651407),(583,1387164214124421140),(592,8191210151072196845702),(611,59488956659663841706005026728650768388),(617,1044930232648499336),(622,232760535889618946930870845460),(625,15827720793143261036564),(637,9187505492032373579957),(662,1585317101982449691),(663,186922681524277),(664,1053948428160475305),(665,864788990829002777),(666,124826092304153396034289690),(677,2454434036765757205130160631914516),(678,10920940888539839766533),(684,138549740380200),(685,227056332455986),(705,972895730905170079),(709,1491011),(711,1837536825003573292),(719,1031441426146336915),(721,15436906723),(724,267426484283635819374929559620),(741,1004420928631373854),(744,7969952816526467080339),(746,1121527164670107874),(765,16980238526),(771,1391662868097286164),(775,136904567357641),(776,869299193499607193),(781,20737630312),(782,9150634525732254580777),(787,972894630453682329),(788,107598235323379625314820132),(789,881516070503235680685217357860),(790,1950287892530503709),(794,1639370194458083372),(795,1639378441399271468),(804,8449626711987856973988),(805,1135037413527748780),(807,201218077605934),(825,1062977070912110768),(835,11363649242107861958661),(848,2941257),(851,1135012665455452224),(852,257522056942897136030431387656),(854,12282405036),(866,50779349004302458756079641),(877,1751936540138848260),(878,1053948426348372113),(879,1769950938648330244),(880,1787965337157812228),(881,886396201694690895436865437737),(882,1751958533056086060),(883,1823994134176776196),(884,1842008532686258180),(885,945855437886095507),(886,126034501659974905484714052),(887,106114684543129),(888,3514653),(889,3547445),(890,1873515038850056200),(891,1387164214124494889),(894,257522057164172478927826354196),(895,3514641),(901,1135007167897313334),(903,3514649),(904,3547417),(908,3416349),(910,262470492037476332793191841836),(911,3547421),(912,3547423),(919,3252519),(920,1022632167816675406883517251622),(923,89464347903039054343864345),(924,3481897),(926,3547433),(927,1769972931565568044),(929,1783483730447679532),(930,14352044320389790793794),(931,1819512527466643500),(932,37480722140567033904218156),(935,14499618272979467206722),(936,14942340130748496445506),(938,2531609),(939,3449141),(942,3456759802610970310560007358970267057571020804),(943,1531274456545517588),(947,3547447),(948,1053969319149887660),(949,1040449724912705683),(952,4665489063924366846435385509355668),(953,3547457),(954,89464348038143194538647559),(955,247610980104290664207699984388),(956,3318085),(957,2990417),(962,3449161),(963,3481929),(964,12581143384562709635110),(966,1878068121400131634),(967,1801508028924248122),(968,14610298737421724516418),(969,1837536825943212090),(970,80273342496875),(971,756685010740740136),(974,2109625644956638041457145573326868),(975,13208413748962578186278),(977,309515538334606165947242061853),(979,255046176938135870873455444041),(982,3514711),(984,1026900988382969956),(986,900800198816596040),(991,3514721),(992,954843394345042004),(994,864771401797632064),(995,1134987379439861884),(997,128655813984433),(998,3121509),(999,106115154460838),(1002,2941225),(1004,3481959),(1009,999917878961823879),(1011,215511728767022),(1013,963850593599782998),(1016,7221082576900328431826064871538724),(1017,1860053722890649650),(1018,819735405523927094),(1019,1035908187637710950),(1020,684627416702812184),(1023,16980492478),(1024,3088743),(1027,810728206269186100),(1028,1139531116745236680),(1029,881506399244266231986032812052),(1030,107598382910851808959569961),(1031,15385052987364913618985),(1032,3416445),(1033,6247244621162274576897000062631940),(1034,1535796200598241372),(1037,8449581680390435315848),(1043,999917878961578119),(1044,13208413752811003355174),(1063,1031442526463713481),(1064,8412530547011919970441),(1071,119989023840511190087385094),(1075,1130509071734243476),(1080,1387164214124453908),(1081,1117012568181407864),(1088,17614096554156082120614521895129235460),(1091,544994935452770340),(1097,711649014467035166),(1106,1035941177416278159),(1107,118211795820679),(1108,1053948427958984857),(1109,9335115479467456536733),(1110,8560329705973257527465),(1111,13208364209366676987945),(1112,1387155418434150425),(1113,127007351972033),(1114,127006546518191),(1115,574473094970082794893888102536),(1116,1035953266741813289),(1117,74960817064825511073480744),(1118,15053020596840490975298),(1123,626466878999079603339101806748),(1130,20106683039604657009802977272479784964),(1136,76170776109298042581254292),(1147,127557242003632),(1148,107598235332395619655786537),(1159,544992733073653780),(1166,169328750534692),(1170,1022438075987951764),(1172,128655142830252),(1173,1035937876733272169),(1174,972894631593811989),(1176,1139538263033618577),(1178,68176902094900),(1179,127005875388585),(1180,129757875667113),(1182,1116972980930379896),(1184,9335052405979909374110),(1190,1531274456680013892),(1197,12953510066),(1203,12544240880419607224340),(1208,881516070503235683983752314957),(1212,139103724560543),(1218,1396149973305188390),(1220,12618036868861838114889),(1221,1540287703248683087),(1222,12752183477),(1223,128655814025388),(1224,3416421),(1225,2150128559605231334346751075393563),(1226,1387155418165714969),(1227,972895731106570438),(1228,3383639),(1229,3383607),(1230,113260906135695),(1231,1071984270166614182),(1232,15973728467),(1233,386578382959305069783817477890380000296977),(1234,16980476124),(1235,1531274456680013844),(1236,7969952822025367494789),(1237,1387137825643929625),(1238,1062970470419103796),(1239,1067452076055625780),(1240,972883633055670408),(1241,13208364209916567396422),(1242,8006697641899207491636),(1243,8006751685094735937600),(1244,1121515614495211592),(1245,977365239832674376),(1246,977347095474798616),(1247,8117540287063797440665),(1248,28413151353713249686683668),(1249,1391648023146528800),(1250,107599010100150317097787465),(1251,16980418780),(1252,990897479460094016),(1253,869282149592932494),(1254,1544781406935744532),(1255,118761685926047),(1256,137453853221023),(1257,137453383458975),(1258,2941271),(1259,2548021),(1260,972895731106521223),(1261,16779108542),(1262,900803498021822473),(1263,7121154849369577930782),(1264,12282282143),(1265,136903694819497),(1266,1139537714217492639),(1267,12282380447),(1268,3416405),(1269,1535779156154515488),(1270,8596867351469420511256),(1271,1139538264443338948),(1272,8006751703236677795904),(1273,8707894651363880632489),(1274,4464575992129231691817),(1275,36573843380487762640928788),(1276,2793757),(1277,227806659927749071908561387532),(1278,28413151344703301518360596),(1279,1139528917520589001),(1280,972895730502197383),(1281,7121168378863580069916),(1282,16711876809),(1283,16980345037),(1284,7969952819276588228756),(1285,2150190453584585897409895756611588),(1286,1387138925356941332),(1287,9150274193224595308596),(1288,131407344517292),(1289,16040542380),(1290,16980500673),(1291,118760678555720),(1292,968384434159108228),(1293,129757942775983),(1294,1139538264442929327),(1295,3088693),(1296,990910129817165977),(1297,104465886945415),(1298,869295344739147911),(1299,9298185943824139755625),(1300,756691604655759400),(1301,9335025395928627650713),(1302,4464566976134219472937),(1303,1053947328648847525),(1304,3416373),(1305,2793781),(1306,1535756613347213332),(1307,25692699239112873404039188),(1308,25692699239113973116993556),(1309,977365239832690760),(1310,12581165904211053658180),(1311,257522057164249056065618214932),(1312,104465886994601),(1313,12819292332),(1314,128150748948012475185659933),(1315,3514709),(1316,1134990675222896664),(1317,1044941227764777096),(1318,22885113960),(1319,3383655),(1320,2941285),(1321,1139541563179573456),(1322,972895729294057607),(1323,13171443699621292458022),(1324,1878047778421514260),(1325,106115624149152),(1326,1139538263033618601),(1327,10478313601414578995212),(1328,905329639316308104),(1329,4464580486932766040089),(1330,11400556238304780271652),(1331,15052993570294320373764),(1332,8560320698775009566884),(1333,8560262140434176311432),(1334,8560262144832491298952),(1335,16711852233),(1336,169330361147412),(1337,2892105),(1338,16980492510),(1339,711652309847171096),(1340,1071984268623077543),(1341,139100368142364),(1342,3813571725788028250200155649666193441974960132),(1343,108202919607636519910301769),(1344,139103925870766),(1345,169328482099236),(1346,2150183033198643116711202311913476),(1347,100617461989524),(1348,12581147876616525348872),(1349,1396149973036736550),(1350,139103925813405),(1351,626473226449374387265144651796),(1352,9924825742699498405954),(1353,1053942930266644628),(1354,1126024165750956215),(1355,89464348029142593159110694),(1356,1053946778691666089),(1357,1139534965237235890),(1358,1531270608053510173),(1359,107598124629397786098835497),(1360,8412616123095850721344),(1361,1044961022799618244),(1362,1540282755446382662),(1363,1873549128207302688),(1364,136904768676053),(1365,116561118470228),(1366,16845750444),(1367,1071984268556165296),(1368,3514697),(1369,972895731307806868),(1370,1053948427489239197),(1371,12544240884268099321929),(1372,810733700538114069),(1373,76171108339870595208839340),(1374,108202919607636520111628361),(1375,8412616116498780954676),(1376,8412616117598292582454),(1377,1053969318680010888),(1378,810727103200305204),(1379,70730204196258027646017668),(1380,8634116660276118233255),(1381,99135754459968184181399577),(1382,128655813943470),(1383,1139538264443338916),(1384,98967322140804),(1385,2924873),(1386,1071986469257322701),(1387,1031442526463664276),(1388,11363577184513824161817),(1389,756683907134595081),(1390,1000352269719158944143426002976),(1391,27808430103891370167140360),(1392,1531270608053313556),(1393,102767992528886346759684116),(1394,257506036793989633953746812936),(1395,15973466207),(1396,1135012121739755550),(1397,15385039467770274029593),(1398,15975263202941212065817),(1399,1134975279442591774),(1400,819741999438938137),(1401,16020111946448387969286152),(1402,8560320698775009263749),(1403,1126030763625996447),(1404,10330415389651463372805),(1405,89464237222577360865640456),(1406,900806792731754521),(1407,12752183347),(1408,8449599696438547423365),(1409,959376134184804486),(1410,89464237222577360865640473),(1411,1126024165952250003),(1412,959367336615452819),(1413,130856783405215),(1414,8523260544995784310824),(1415,1121524414547656776),(1416,136904768675993),(1417,11437274089915827929119),(1418,122060287959253),(1419,87971199090697),(1420,113260906021007),(1421,15200585535083281694788),(1422,16846282929),(1423,130857454641328),(1424,968391031027835033),(1425,139103925969077),(1426,6715317451105014849557),(1427,2150183033198975158103979327692804),(1428,2040037),(1429,1062975419295621284),(1430,128655813943456),(1431,62870636662092569238446216),(1432,12544348966810663755796),(1433,262468981064678267941168398340),(1434,2040039),(1435,14905446628855839596585),(1436,106115624181920),(1437,106115020210300),(1438,109413689344135),(1439,128655813886109),(1440,886468435123296017398301794342),(1441,8781695141208258961583),(1442,13208620918393929523298),(1443,8633945521841279074461),(1444,1053948427959009437),(1445,1053948427959181472),(1446,7707625167042290613445145177653268),(1447,3991977687542609296293890848450006720660520964),(1448,1607802660835196936),(1449,1121524412534521910),(1450,841868142126996347231526092820),(1451,12282380327),(1452,3481957),(1453,122058744250528),(1454,5679282685921314877181950060199942),(1455,1035945576267300947),(1456,8560113501852780404871),(1457,7969952822025031950489),(1458,15973769406),(1459,1071983718196297894),(1460,462835196440479730702953260261090498355206),(1461,16779108574),(1462,70125667467949770584162437),(1463,13208332683068834390054),(1464,983009019136208714960300400665),(1465,99135754491495030840434705),(1466,1130533264211607716),(1467,108202919607636519171989542),(1468,5030552625516973389041000359534712),(1469,1031423832416747653),(1470,16778772591),(1471,139103925887157),(1472,11400574283493642354724),(1473,13208364209916567396390),(1474,99517749108884),(1475,106115154436256),(1476,16980025503),(1477,122060489285830),(1478,16980123808),(1479,12953510069),(1480,130857588760753),(1481,7969952817076222886035),(1482,869295345209041056),(1483,139103925969070),(1484,12544348966810663952413),(1485,15973466291),(1486,1071984270167023814),(1487,76169742915970285777748092),(1488,7969952822021810364549),(1490,14899724460),(1491,12282405023),(1492,1135007172259709015),(1493,1053964370273730719),(1494,1035927980457377879),(1495,9298185943824139460677),(1496,163423802254450952530827460612),(1497,25390246441303524251942918),(1498,102762421323924269040902169),(1499,382843353668198408),(1500,16711868629),(1501,1787965339640995844),(1502,16980361406),(1503,262470492369526738817313349636),(1504,138003206561990),(1505,15089819494550180372486),(1506,138000857333908),(1507,2150098845719447346883892655210500),(1508,574473094970082794893887996036),(1509,1004424227301474462),(1510,968373436022988947),(1511,7969952822025031950483),(1512,106115154460831),(1514,9334872255941258682422),(1515,139102650876063),(1516,106115690315806),(1517,1116998823278739486),(1518,9150589481488167305336),(1519,9335169512215812751480),(1520,139102650900639),(1521,7084274891259944075280),(1522,108202698242201285109932073),(1523,972895731106570441),(1524,981897982156210240),(1525,869287647956467848),(1526,1135029716476592284),(1527,129757942775889),(1528,89464348029149190027550728),(1529,1067478469435760772),(1530,139104127295679),(1531,139103120580767),(1532,37480722203628425615786028),(1534,1639378441399271473),(1535,954849988058734617),(1536,977398225181523992),(1537,122060220833993),(1538,16980435166),(1539,1139532763730067510),(1540,1121517267924459668),(1541,1603340298196131876),(1542,139104261415079),(1543,906280311455140562511805857838),(1544,122058744193205),(1545,972895731106242695),(1546,11437229051170506792998),(1547,1004420927825969182),(1549,1004420927289032734),(1550,1612345848116297735),(1551,128655142854804),(1552,13208337187768912715823),(1553,10330559509787811454981),(1554,3088741),(1555,1135013221117460604),(1556,1135013221117165596),(1557,106111194005532),(1558,16711999714),(1560,4464580457792821952520),(1561,139102650818719),(1562,16980435134),(1563,1135029716073283614),(1564,16711868617),(1565,127558852673712),(1566,13134568226422474448964),(1567,8560113505701406646407),(1568,869295345342267422),(1569,1139510773430091830),(1570,819754646305767478),(1571,19932323944),(1572,1040453574210543748),(1573,139100368494656),(1576,15503966398),(1577,127008761372873),(1578,990910129817288852),(1579,1004420926617862174),(1580,8781704148955860033681),(1581,881489781753121847771413585988),(1582,99135754491495030974652441),(1583,12101532530150321209352),(1584,10330505466592283009044),(1585,1607835650211070020),(1586,7951437456570546440298380358909958),(1587,16711999710),(1588,1121515609998917656),(1589,89464348029139843910148101),(1590,76170185763930494244798588),(1591,124807321936038),(1592,864759302471450652),(1593,99514124337180),(1594,22079807592),(1595,127558852591782),(1596,16778772655),(1597,16913006713),(1598,7121258432159866363925),(1599,9298285031266909650974),(1600,869294795519344656),(1601,24483625863555102776827908),(1602,138552827101249),(1603,76472749440406651670102080),(1604,76170370389032406965518484),(1605,127007083511974),(1606,16980361423),(1607,16980304079),(1608,24093073512),(1609,9150292209824074612856),(1610,16980287693),(1611,1044962122311065775),(1612,269902968788186869195566759980),(1613,117660630065238),(1614,130857119236286),(1615,981902380337037398),(1616,128657760198828),(1617,1652857348336697348),(1618,136352327770232),(1619,1035913682980986908),(1620,118761685950662),(1621,8412679160296561352741),(1622,1139539363484852405),(1623,122060220833990),(1624,4464580488033418510356),(1625,1116979577059991577),(1626,9335169515514481582200),(1627,7674633752569565028492),(1628,1135017066924834897),(1629,2150158272886700134584118252052486),(1630,107598235323386769858469924),(1631,1585381974108504096),(1632,8523368657784785150088),(1633,1117012568382709880),(1635,122057536143519),(1636,138551887462465),(1637,257522661737839327822798422036),(1638,1139539363484835999),(1639,1062977069301235887),(1640,139103389237426),(1641,16778649759),(1642,136904097587413),(1643,1044962120431952038),(1644,186923084324932),(1645,120411020517574),(1646,869278299288141848),(1647,117660630098006),(1648,127008761258182),(1649,16711868569),(1650,3088737),(1651,12752183335),(1652,1035950524204638342),(1653,139105000005852),(1654,1711436585126035539),(1655,128658364178609),(1656,1035941177416278153),(1657,1044961021591658672),(1658,1950087779065298964),(1659,1950149351917895700),(1660,1139541563179376841),(1661,139103925969086),(1662,131404995559591),(1663,7785431306752970793092),(1664,1035950523265114246),(1665,69521204589670402100879494),(1666,262470492037476332790507159556),(1667,15504023750),(1668,990912328840544404),(1669,1044961022799421613),(1670,137453853073567),(1671,1062977070912282788),(1672,12101532534548770398276),(1673,1071962826938441894),(1674,1139538264443191472),(1675,37480722203628425615786021),(1676,11363649242107862130708),(1677,2040009),(1678,1053964371548692637),(1679,1044931881915957381),(1680,31133566480230643780583444),(1681,15200585535083281694728),(1682,267426484283635822124312592404),(1683,12544240884268099248148),(1684,1126026915805282482),(1685,169328482099220),(1686,990910679573217413),(1687,12953510054),(1688,1121513969188143256),(1689,1531270607113789465),(1690,16711753881),(1691,1071986467579347120),(1692,187470289715220),(1693,3136315816840481972244),(1694,382851051860410397),(1695,14899724463),(1696,999903582626250911),(1697,3136315825087020679188),(1698,20871848040),(1699,8117540287063193264261),(1700,1044962122311262409),(1701,118211795476633),(1702,1387155418031472669),(1703,7933005263191407755400),(1704,16980099247),(1705,139104060407987),(1706,70126147164355531113824388),(1707,106114214781081),(1708,972888031773270164),(1709,1040455772629680294),(1710,8449599694788474871961),(1711,119857371906203),(1712,8449581680390569533588),(1713,13893091487),(1714,16979976351),(1715,2924853),(1716,118761685926095),(1717,761195758468890769),(1718,972894631594926228),(1719,16711852185),(1720,1040450275608510671),(1721,16778797231),(1722,14899863742),(1723,2039913),(1724,1062977070777917636),(1725,954848886466486293),(1726,14161526967),(1727,2039977),(1728,8560081976655523029127),(1729,1139528917520195737),(1730,8560262141533687939208),(1731,8560158537849188327559),(1732,206716306792489),(1733,70126220906298579530875015),(1734,12282282131),(1735,206716307021865),(1736,990910679572709523),(1738,1071986467646464175),(1740,1044962122512498852),(1741,14027448510),(1742,8781695141207319584934),(1743,62871706577752443885592712),(1744,122060489294039),(1745,105565197295772),(1746,68916741616796748334964884),(1747,70126147096801536703266948),(1748,972888031169290375),(1749,1044961020786090148),(1750,201218077605927),(1751,1044961022799356068),(1752,1139516820676837404),(1753,1031424932129874068),(1754,586853704731496090487578239174),(1755,981901280825409620),(1756,136904567349401),(1757,869293692450930716),(1758,14610298740171107565634),(1759,591805464962424588981524570308),(1760,887308094182588581),(1761,9224444022223850102956),(1762,981897982155882520),(1763,117110136324243),(1764,139104194322604),(1765,17614096571487847391846150224063021060),(1766,9335178529861501706414),(1768,990909029500002437),(1770,107598235323386772274356229),(1771,1135013221117165622),(1772,963883583378350217),(1773,107598235323386772274618404),(1774,1071983720276967590),(1775,89464348029142593159110664),(1776,106115154436265),(1777,11437445230550093045801),(1778,4464580490782197825556),(1779,10330361346455935025169),(1780,89464348038150891925479432),(1781,116010624778388),(1782,139102650622015),(1783,76170960756910256521871532),(1784,12751593567),(1785,1067469673342738564),(1786,1531292598621872148),(1787,106115154387104),(1788,761196308224704647),(1789,1130524467044843668),(1790,8449599694789079015572),(1791,8560081978854747611269),(1792,104466155495590),(1793,13245226167367962869833),(1794,544992733073653796),(1795,74961296977426596993638548),(1796,124825428261900238379884582),(1797,257522661737870855769774694441),(1798,106115154460844),(1799,99135754595085519656919108),(1800,1035941177416278183),(1801,71335183677961894102401192),(1802,761196308493181061),(1803,972894628239057043),(1804,972894627769245832),(1805,255046176864326375480163336233),(1806,1387137825308483604),(1807,272378244514577812723161440294),(1808,144295177574126863061208438789530416365572),(1809,108203325431501442180112422),(1811,2150190453584401461496005454520324),(1812,881444743842984925567394422825),(1814,108203325431501441642864647),(1815,17613609726801645310645872814238875652),(1816,1842020080779730948),(1817,99135754586074471910154310),(1818,869295345208918175),(1819,14647106643980540067844),(1821,968384432145899668),(1822,1139510765578272796),(1823,100617260728486),(1824,76473007582212249757728796),(1825,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23cc44583850ffd 0x193414781991676 0x5744c588af0542 0x1c8439e815b0256) (w 0x1efc52788050e3e 0xf1436b8ab71006 0x38c26d83c711aa 0xec05887fd13d2)) (q (w 0x1a643fd899909f2 0x30406e81d3097e 0xee36980b31962 0x2c64808bf71135) (w 0x11411540b3938e 0x1a3432c86510652 0x2842022c6cd0d9e 0xa0c5d28a750666))) (q (q (w 0x3902071c2691c86 0x166c32686590b8e 0x75c25185bd0cea 0x8f411d8423056e) (w 0x13dc0978039006a 0x23ea097c63903a6 0x38c097889517ee 0x64a097c3b90ae2)) (q (w 0x2272022c391008a 0x2fdc603415b980a 0x36f43708e2d02b6 0x293c2b8880f078a) (w 0x26440ef8c0b0ff6 0x74c2bc86990ffa 0x1120adc0d301ce 0x218c48588a3037a)))) (q (q (q (w 0x15142bc80b31242 0x5762b884bf09be 0x2c42a2812f09b5 0x2c62b884bf0166) (w 0x221445181c30089 0x2c449088631216 0x39407380d30af2 0x2c6527857102ba)) (q (w 0x70c02285791145 0x2484431890b110a 0x123c072857102b6 0x200c55886d70162) (w 0x27a401d87fb0e7a 0x1a6440286f30ffa 0xdfc5de404581ba 0x2ce48089170163))) (q (q (w 0xbac1748a0b0b91 0x56e026823c825f 0x1a6440286f31a55 0x173c14f864e82bb) (w 0x245a0ccc20b1bc6 0xe144ed41b384b6 0xbc44908ba912fa 0x1fcc352830703ae)) (q (w 0x664173831708ba 0xee41dd86d709ee 0x15dc6de88bd09b6 0x34c5e186e10fde) (w 0x3740e9815d01ca 0x1ff44f487670076 0x2014379829b149e 0xb9c09687fb0ab6))))) (q (q (q (q (w 0x1bdc02284bf0d32 0x2014379804505ce 0x154426f40458d32 0x16843288ddc82bb) (w 0x7561bf86cc8333 0x1082022c6d30089 0x173a10ac3f100a2 0xcb40ba42338416)) (q (w 0xf2c3bc872884af 0xd401c842304e2 0x96e0008489090a 0x1ca4028803904e1) (w 0x412d8751150a 0x236c05888dc8003 0x23cc60f890a8163 0x32b4482425b84d2))) (q (q (w 0x2fdc445425d84d2 0xa462bc857111b6 0x310c1a78ba7111d 0x15e414886d7052b) (w 0x11401d857915de 0xa5e2fc85b68523 0x1ba401080190475 0x4b436f4299824a)) (q (w 0xa8632381fc8537 0x263a14bc5a1052d 0x9a413642f184d2 0xc6e134876884db) (w 0x2ad2195c2691525 0x9a455d432d84d2 0xfc61348a8c8797 0x2b321a2c2690689)))) (q (q (q (w 0x9a459f43f984d2 0x106e1348b468833 0x28ba221c2691695 0x9a45cb444584d2) (w 0x12361348a80888f 0x2dfa294c2691755 0x9a4494452b84d2 0x17761348ac28b4f)) (q (w 0x32004c2690011 0x9a4007400d84d2 0x191e1348ccc801f 0x3282355c2691721) (w 0x9a4591471384d2 0x1c8e1348cfa8e2b 0x3162392c2690f95 0x9a4596472984d2))) (q (q (w 0x1cb61348cee8e57 0x2b1a3a0c2691691 0x9a436e476984d2 0x1de61348d1c8dbb) (w 0x37323ccc2691151 0x9a429847cb84d2 0x211613488aa8a63 0x37ba1f1c26907c5)) (q (w 0x9a454c48a984d2 0x23561348dc29157 0x6ca134c2691591 0xc6411b81d7069e) (w 0x1cc617687308367 0x1e4c15d81b30fe5 0x1ae413880610e62 0x1b6c39386e10dd2)))))) (q (q (q (q (q (w 0xb1c11f41b383a6 0x79c0bb81a900c2 0x1fcc3c9815f04b2 0x1ae40d982050632) (w 0x1c9c00187170dd2 0xeec23581d30db6 0x2ec4374845d0892 0x15dc2bc871f0ece)) (q (w 0x13641dc803b0ae6 0x1fec00f829b0e96 0xa4434c88050e7a 0x1b140e980450d72) (w 0xa4409684bf0462 0x7e62582310d72 0x222c46e89e511d5 0x57c092801e82bf))) (q (q (w 0x1ae41488571008a 0x7e118803b0af2 0x193c341829f0639 0x13dc10582330b9a) (w 0xa643f7803b0aee 0x1d9c3fd8a4f025a 0x1cf410586c503a6 0x1ae41488699100a)) (q (w 0x3a200fc01f0462 0x57a074c1250a9a 0x3a40bbc20b14f6 0x153c49a87450e02) (w 0x12fc00f84db0aa6 0x15c436281d3008a 0x1ff44f488050e7a 0x15e435c82910d32)))) (q (q (q (w 0x8c401d85730aee 0x22f40bb8298803f 0x154c2a789350002 0x12fc00f84df09c2) (w 0x15c436281d3008a 0x1ff44f488050e7a 0xa4434c88031562 0x15cc2bb85790d72)) (q (w 0x25da000c2310076 0x1b5c000401f980a 0x3a60de872a8003 0x23cc43189211146) (w 0x436280450da6 0x5de118803b0af2 0x31420d9c6d31305 0xadc11b41e7870a))) (q (q (w 0x24403423f83ae 0xa461b6874684e3 0x40bb839718f5 0x2f645de8aee8003) (w 0xa54058417798e2 0xec2b8857915de 0x2c63698231008a 0x36f414dc1251c6d)) (q (w 0x57e0af88f2858f 0xc66527820b1c45 0xf140e983c7058d 0x12fc3fe89e909b6) (w 0xec05880011b1e 0x5da058c2310d8a 0x2c42b885790aa6 0x8c401d80450da6))))) (q (q (q (q (w 0xc64639815e82ef 0x15c402285790aa6 0x8c401d80b10da6 0x40bb8d8f0ff6) (w 0x3c3fa40b18dae 0x3c3e3415f8012 0x3c00687f682ef 0x22bc12e42c78012)) (q (w 0x1a643fd8a4f003e 0x1884000803b0ae2 0x260c118804511da 0x211a000c6d30162) (w 0x218a00fc00101ba 0x6e4412403b8da6 0x228a022cbe3037e 0x19641fc40b18da6))) (q (q (w 0x97619f853081bb 0x37c55c87791115 0xdb606f8de48633 0x106222ec8dd109a) (w 0xb261bf83a50592 0x107a074c0e91111 0x2f0a242c489090a 0x3741e54489825a)) (q (w 0xb74040861905a6 0xe941a582f081bb 0xd44178425d84ba 0x1b1616e82d3874a) (w 0x1c063698c7d10c5 0x1b4c49f854b10c5 0x85c1fc47018e02 0x3943bc88408e2f)))) (q (q (q (w 0xc6442487279086 0x9c218cc5710af2 0xc62138c00f001a 0x7b46d743198e02) (w 0xc646f247018c1a 0x15e40744319897e 0x15e444440e98002 0x39443485710ef2)) (q (w 0x137c0748731917e 0x12fc34c87fd13d2 0x2c2074c3190002 0x8ba058c6ef0af2) (w 0xb74058474580d6 0x36aa058c31901d2 0x22aa074c60d03da 0x2c463d43198722))) (q (q (w 0x1e4e5218ba48163 0x279c6b584a10325 0x3372250cdf90722 0x15e42b886b90e4e) (w 0x37c1a78db08e4f 0x12fc6f2872701b2 0xd0c29847278162 0x209644588078dde)) (q (w 0x23be004800f0f2d 0xd0c17885310749 0xd3c398490786a6 0x1a643fe89e909be) (w 0x280a398c001097e 0x24d64838929837a 0x209449a8a4d1539 0x15e43988935869e))))))) (q (q (q (q (q (q (w 0x1c9e0588727097e 0xd0c22385311729 0x213406c8a7a8e63 0x152a4c0c4bf08ba) (w 0x1c9c4268981121a 0x334c294454b8162 0x263e1c98d3e9303 0xeec48880810289)) (q (w 0x27a45e184db0892 0x23d434c87fd025a 0x39443781b50942 0x12fc065864711ba) (w 0x128600088c3121a 0x37924f2c59d0b55 0x15cc44784bf0942 0x2c42b885790aee))) (q (q (w 0x2502058c54b0e4e 0x284c36844a185ea 0x84a2a5c68d05ea 0x1b5c0584213983a) (w 0x17fe2ff8d988163 0x5de004800d02ed 0x1232393c38b04d9 0x36b43cf4a038cb2)) (q (w 0x18e42df4a119366 0xb943c64a2f8c1a 0x2a161348cd69503 0x3502546c59d0b59) (w 0x3944244a938726 0x1b3a54ccab91082 0x16340584ab58c9a 0x1e5e03b87968163)))) (q (q (q (w 0x9b22ffc1f10bfd 0x93c55cc2cb05ae 0x6d44474abb8c32 0x241c4854ac39252) (w 0xe1c1364ac791ea 0x375c4904ac9871a 0x2c8e66e884c959b 0x2cb636982951599)) (q (w 0x23cc59fc37f0e45 0x12fc59688db08ba 0x1b4c59181190da6 0x241c4794b2d8dae) (w 0x154453d8acc968f 0x36ec46e4acd8aa6 0x2cb42a88553159a 0xd4c4554acd8dae))) (q (q (w 0x212c4318b2d86fe 0x12fc22e86d306da 0x21021b6c301003e 0x1176426886306aa) (w 0x6e443685dd10f9 0x177448c49df93be 0x6453e89df11ea 0x4640cb813d009a)) (q (w 0x22124efc4bf023a 0x2f6448388ab06a2 0x24640108a7c9693 0x2784172821f15b2) (w 0x2b1c5a4888f0a66 0x47429784e113be 0x1bcc4f489990232 0x20143fe87fb0e22))))) (q (q (q (q (w 0x12fc22e80df0d32 0x154c2a88547003e 0x2c4566836d0a9e 0xdb630c8438803f) (w 0x2c8a00fc6d7003d 0xd54431445d8da6 0x12fc54e88410da6 0x1a643fe89e9109a)) (q (w 0x7c36b811f08ba 0x23045c788c2803f 0x36ea22ec001117e 0x2372297cc7118e6) (w 0xa565778295104a 0x242c65c8db301b9 0x2cb446d40dd91e6 0x3760e380dd069e))) (q (q (w 0x248447a852b11b9 0x37412e8b46904b 0x1a6440187bf0b32 0x32c29788250336) (w 0xa546f286d308ba 0x37622e84bf0da6 0x3742a885530a5d 0x21b4596888481bb)) (q (w 0x70c3a08ac6852b 0x147214ac6d3052a 0x5140a480410f2e 0x2a7406588690386) (w 0xc9c17d89e909be 0x1a641bf895b0ffa 0x13cc26a88c11186 0x11760008697097e)))) (q (q (q (w 0x20412a82831155 0x32e416e861906fe 0xf92297c6d31216 0x19e423c802f0b6a) (w 0x20430c843704aa 0x20bc16e84ab11f6 0x16642978b3f0946 0x2b1a297c197038e)) (q (w 0x13e41f3852f1bee 0x1e6c4f489990f72 0x12fc26a8295153a 0x12742c4452f8da6) (w 0x22aa3cbcbbd0ffe 0x1e9c48848259486 0x12fc3068619122e 0x29f62b18be893bf))) (q (q (w 0x21bc48889a50966 0x27a44cc8a9d1312 0x2b1e25f87b90f6e 0x20c42bf84b717d1) (w 0x66c0d4888f0736 0x2b1c2cc835d10de 0x297433884a3092a 0x190449c891913be)) (q (w 0x248447a882505ae 0x117622e86d30a5e 0x236443481c31719 0x414a852f9186) (w 0x24e632089a4852b 0x248447a89df904a 0x15442a9852f052a 0x406e845d0a8a)))))) (q (q (q (q (q (w 0x2a741aa886881bb 0x1b4c46c834f117e 0x1ff44f488c3097e 0x2ea214ac0010d32) (w 0x4ac49a86d31aae 0x7c06e8317097e 0x123222ec2950162 0x12cc67c8679054e)) (q (w 0x161c5f442a78c7e 0x24d6323852f8afe 0x3740958c7b111e 0x2b1e00f845d0162) (w 0x123455c86590ce9 0x18fc3608473068e 0x31ec5638acd8d5e 0x381a563c45d052a))) (q (q (w 0x2a74065886f1586 0x1a643fe89e909be 0x13cc26a8ac711ba 0x11740958697097e) (w 0x2c400f80dd052a 0x158c0b283e2958f 0x12bc2598be90a5e 0x5960408619086e)) (q (w 0xd241f88a851231 0x22f4215898b14ba 0x32c244814702ca 0x244404086190612) (w 0x223c56183e716d2 0x27a44cc812b09f2 0x20143fe87fb0de6 0x237434c812d05ce)))) (q (q (q (w 0x154c490886f14f6 0xa5422e8ac70aa2 0x74c05884bf01ba 0x4200fc01f026e) (w 0x46004800f001a 0x2c616b828304a9 0x1b5c00f40dd8c32 0x596592884a803f)) (q (w 0xa5617987170f9d 0xc1a06ec08101b9 0x310429943e383c6 0xbec49b445d8232) (w 0x194416b86708913 0x3447745338c0a 0x57e006815e8f9f 0x22b21bac37504d9))) (q (q (w 0x23be49b86910c0a 0x92a1bac37b06e9 0x94a53dc21900d6 0x372a22bc24b08ae) (w 0x16744b84a858782 0x9324b8c99113d2 0x2542561cd1f0402 0x1112149c9110526)) (q (w 0x288c5b08c3f070e 0x87c2e48976958f 0xc9431186210406 0x312a577c7fb149e) (w 0x23b436989830dae 0x70c1644b25803e 0x1a642ad87fa8593 0x2a04577455b85ce))))) (q (q (q (q (w 0x188c31286990ffa 0x156c482800111a6 0x600f84bf164a 0x7e5cc855d1029) (w 0x156e44180d910c1 0x94a312cb3511d5 0x1e245aa48159bb2 0x19542ed4a8191d2)) (q (w 0x2c96035893c95df 0x220a5a3c57f10e5 0x2d2e2a98b4986b6 0x2d5631c860d0b71) (w 0x94412a82a30919 0x2dfe0928a8496d3 0x262c224812d0dd1 0x1d403587c69723))) (q (q (w 0x2e5e00e8376972b 0x2dfa5d1cdf30b71 0x26244c5841f0ae6 0x2dfe25f812d07de) (w 0x2adc24280151c41 0x2ac45238aa50842 0x4b43e487d11332 0xfbc66585ad024a)) (q (w 0x12161df84bf0b3a 0x2da25d2cc630b59 0x275455e4b6983e2 0x1146231845093ab) (w 0x16ec2dc802d1be5 0x2e464cc8b90805b 0x136a51eca3d09b5 0x195c4394ba798b6)))) (q (q (q (w 0x29d415887ca9757 0x1e1c2114bd3977a 0x14a6663852897c7 0x261a5fdcd6507e1) (w 0xa5448f4c058a56 0x24240008c050daa 0x2ada14acd7f0002 0x1ac1db4c05948e)) (q (w 0x18345b48b5500ea 0x16fa5b4c1f1021a 0x2282603c63b07a2 0x9740de8c198256) (w 0x97408f886084bb 0x97600086d5123e 0x2ae25a3c587168d 0x2d1c3234c1f8716))) (q (q (w 0x310609588a1185f 0xa5412e8987159a 0x14dc2b6425d8002 0x9766bf825c852b) (w 0xf2a51ec3bf1479 0x310e20c83510cb2 0x974625cd7f11e1 0xc0c2d6425d8002)) (q (w 0x27a44c8878d09c2 0x126455c88148607 0x24dc47782f9133e 0x79451c4815843e) (w 0x24de4ea898891df 0x1e9a4cfcb3d0765 0xb9c69e47a7897e 0xefc4e6898893ab)))))))) (q (q (q (q (q (q (q (w 0xa8c11749cd897e 0x26643c38b7e989b 0x261a5bfc79b0f42 0x247c0008c4f8daa) (w 0xe341944c598002 0x2a7425589ea871b 0x70c0e38883107a 0x4ac48449eb832e)) (q (w 0x15e44f58df718b7 0x12fc2a886ef1142 0x318e16e800110c2 0x2092638c1bd1c69) (w 0x1bbc4508c5b0506 0x253c040861904aa 0x443082dd18c6 0x3164000898704ba))) (q (q (w 0x38d44ca890898c7 0x2c9c2114c7385ba 0x234044852d0d52 0x5d402d84ab06ae) (w 0x6fc441883d02f2 0x1bcc63981970372 0x1e843c387a50e3e 0x37c26f89e90f72)) (q (w 0x412e8551097e 0x2c9e08c88a08d53 0x19e2354c0010d52 0xa2c5a38c7d8966) (w 0xd940538825032a 0x24240ba8a2502a2 0x6e40df811f1106 0xc041c28c73032e)))) (q (q (q (w 0x23dc3d2871f0de6 0x154425f80df09be 0x2c9c30c82dd130e 0x44c386a9129e) (w 0x35fc12e8c6318b2 0x316659a897c8d53 0x36f25f7c62f17dd 0x2cd442d472f8e5e)) (q (w 0x1b160e186c498c7 0xfd61fb83f51a09 0x38540758ac71279 0xc22075c1b51c0e) (w 0xfde12e82e71462 0x1ba4477c3c711dd 0x181440a4ac79786 0x28fc341830c902b))) (q (q (w 0x247a519c4e11466 0x193a639c861100e 0x2dac4bd89b3041e 0x1e6c3b38a4f1943) (w 0x11241e284db0f4a 0xb9c49d87ef117a 0x13dc0968125158e 0x1abc5fb890918e6)) (q (w 0x15e42bb85731142 0x1aa412e84bf0ae2 0x1782563c0011276 0x316c4504cad8822) (w 0x331667c8b469963 0x331e3578b6b0ca2 0x1ffa148c36b0521 0x381a665c65f0726))))) (q (q (q (q (w 0x333606584f309aa 0x242466bc35d1049 0x33340da88a10256 0x1aa412e80e51106) (w 0xefc6a14ccd8002 0x3744a74cef897e 0x1904299897b139a 0x3760008909104a)) (q (w 0x262c45e8d3909bd 0x331c4bd83f70f52 0x1ba4677894f0c32 0x4b409288ef1142) (w 0x12fc06e82e70256 0x449d86a904ba 0x201c45040dd999a 0x2b1c06e43f78256))) (q (q (w 0xfc206ec00110c2 0x220c563c6af1a1a 0x22845fb890913aa 0x97425f85710af2) (w 0x2d52666c0010d52 0xc644f381ed0d22 0x158c521879699df 0x128c52e882499f7)) (q (w 0x1ee42cc860d14bb 0x220c54e855313d2 0x33bc45081a119ae 0x1aa412e84bf1212) (w 0x333400080dd12e6 0xfc455c8cce999b 0x183431c8ccf8692 0x335e2b5856310e6)))) (q (q (q (w 0x2b1c3608645168d 0x228466b8ac78d5e 0x33344ea812b1106 0x25cc354825d097e) (w 0x3452666c00101ba 0x128c3068cef85ba 0x27a42bc87b90b32 0x6f454e85531142)) (q (w 0xb243988883032e 0xfdc4844d05897e 0x25cc666891f1a0a 0x1aa412e886101ba) (w 0x15ac50340dd8002 0x24243548bf7168e 0x107464143f78002 0x4c27c85990906))) (q (q (w 0x4f443881790ae2 0x1c7c4cc87b917ee 0x1e6c4f487110de6 0x220c54e85530f4a) (w 0x37c35484bf07ee 0x448481b104ba 0x406e8b2701ba 0x320e2b88bf687ef)) (q (w 0x25cc66b8ac712e5 0x75c23b85be999b 0x2d1c3068639138e 0x1e943798bf7061e) (w 0x22846668883153a 0x24241fb89730232 0x37c3548001097e 0x37408f825d01ba)))))) (q (q (q (q (q (w 0x15e464188a087ef 0x196c32a84149907 0x19dc31c84471b6a 0x253c16e86190cf2) (w 0x1ee42cc84a30956 0x220c54e855313d2 0x28940df81b9107a 0x65c25f84f309aa)) (q (w 0x14845938c830e62 0x1cc626a813709e6 0x1cc4512c11f1211 0x406e83f7123e) (w 0x2e9a06ec6a904ba 0x27a44c883030d4a 0x15fc2c3815e84bb 0xc0e66983f082bf))) (q (q (w 0x9762ce83bf04b9 0x262410984a90e5d 0x1e0c3d487d7083e 0x15ac53e421384ba) (w 0x1aa652784c684bb 0x2a72397ca3509bd 0x2dca398c75b148e 0x18244b64a358956)) (q (w 0x1cf43544a7d8c02 0x77c2d587d30f92 0x214a354c2e70b3a 0x105c6984ba79a36) (w 0x341633486aa999b 0x34361a982f10e45 0x34561df81df1465 0x23d468ec12b111d)))) (q (q (q (w 0x354452183931a7b 0x394437835d07e2 0xcee19d86949a83 0x2ca44888d15122d) (w 0x21344618d411a6a 0x35066bf84bf1a1a 0x105c4748abf0469 0x15c47018232846b)) (q (w 0x1abc3658bbd0c9a 0x56446e4d5187de 0x379a0accd411a1a 0x1b7443d4d41835e) (w 0x1a7236ec8391136 0x13541b3c69f06ce 0x56409b8d5789e6 0x2a161d48a8482b3))) (q (q (w 0x202a6b5c11f11b5 0x1e943d086f316b2 0x2a7465385aa9017 0x18bc3ac880b16b2) (w 0x329e0ef8a8f061e 0x37226c9c2ad064d 0xfc41ae8d978cb2 0x36ae379830e9b33)) (q (w 0xc3a6d6c3bf1a49 0x35dc0ac47318e62 0x211c28d88c882b3 0x36be32986769aef) (w 0x1ffc6d8c65f088d 0x37026d9c35305e2 0x17e42db85b906a6 0x220a6dac5a10c72))))) (q (q (q (q (w 0x154c4414dbb86aa 0x27ae4f581c31b83 0x5640008db312f5 0x372e03681449b87) (w 0x16ea151c2a30bbd 0x19c2150c5b70542 0x1cb43288c3517ea 0x370c6e6c5e317eb)) (q (w 0x16ea6e7c15912f6 0x216a0fdc3d903f6 0xf666e185e317ea 0x286a6e9c53104a5) (w 0x18e41a184470e4a 0x166250dc5e31172 0x1ee45d68a5d94ba 0x154c54e857913d2))) (q (q (w 0x201c43e8197113a 0x286c46886c5120e 0x178c25f83d91b9a 0x23421eccdcf1b86) (w 0x23aa50dcdcd1436 0x370c1ec8dcd069e 0x233c1a78db487b3 0x37542634db59256)) (q (w 0x1d8c4c887390fb2 0xb9c0ef859d0ec2 0x2e1e0de8b869b87 0x39425f82e71a75) (w 0x24246c98dc89a77 0x111c1a982f11a76 0xd3c47883551106 0xab43384d3b82b2)))) (q (q (q (w 0x111c31c8dcd9ba6 0xa4c43d85310102 0xd541a186b910d2 0x111c2988a1c8527) (w 0x373e1a1884710b2 0x4ea6ecca1d119d 0x85c0eb8671141a 0x4ee6e98255055a)) (q (w 0x22540bc808d1345 0x2040a788331296 0x26644c5813b00f6 0x1e943cd86f30e3e) (w 0x178c25f8553153a 0xa3c07280010bca 0x178c3928dd9100e 0x111c00085e50bda))) (q (q (w 0x373c14983550686 0x17942f685e303a6 0x4ee1ec8d3b0002 0x20422385311b99) (w 0x238c42488bf135e 0xd3c1a186b90276 0x42f285ed0bc6 0x27aa09dc3d91a76)) (q (w 0x12fc0de88a10af2 0x4ec1a788f1171a 0x2149c15910c2 0xf6409d82930bd6) (w 0x1e943888d408277 0xf663018bf48527 0x42f682311435 0x2400687b49347))))))) (q (q (q (q (q (q (w 0xf6448149af801e 0x36ac40243d991f6 0x2b0e10b8ac293d7 0xdd45204bf59202) (w 0x37363aa830e9b57 0x14c4561811f07b1 0x178c2d285e51436 0x365c46043d98002)) (q (w 0x14c450e8bf49437 0x111c1ec811f1436 0xd4c4d180010bc6 0x4ec69d834f0686) (w 0x14c62fa8d1487b3 0x268e31c8db10ce1 0x36ac16e89011206 0x4ec1a98447023e))) (q (q (w 0x17c46da85eb0bc6 0x41ec84170bee 0xa0c709413b9a76 0x18e41ecc5a10b72) (w 0x17cc2f689171232 0x231a50dc5e30462 0xf842388477108a 0x16845aa85b703e6)) (q (w 0x17ac48b89190c72 0x230c2f184170be2 0x177447a41f39436 0x33e4297888f0256) (w 0x1abc2f18b6b0ca2 0x286c461884d0102 0x247c00081f31222 0x177609d84d502b2)))) (q (q (q (w 0x2092422cccf04b9 0x1bcc69588f50162 0x21bc07284df0f4a 0x272431c8545108a) (w 0x177448c85e5122e 0x1ae425f884d0102 0x286c46188dd0bc6 0x247c00081f31222)) (q (w 0x2c609d84d502b2 0x3724299c6410a65 0x2464328811f11ea 0x450d88c30bca) (w 0x2c409d8159123e 0x223c297839a8bbb 0x75c08f8c070232 0x177448b8639151e))) (q (q (w 0x178c25f80b101be 0x7cc357891111ba 0x13540ac891f0002 0x12bc6d740b18276) (w 0x12cc31f867883e7 0x1acc55c81f317d2 0x4ac47a41f38d62 0x14bc6e48d3c8737)) (q (w 0xa9c1ac8b6b0ca2 0x230c488891903e6 0x178c2f985f10bca 0x56409d891f0002) (w 0x109c15141f38162 0x123432a866f0ce2 0x244448c85a10b6e 0x18e42f185f70bda))))) (q (q (q (q (w 0x30342168aba8547 0xb2c48886710cf2 0x246424683470bd6 0x7c451785b90b42) (w 0x245c31c82a31186 0x247c00085e303e6 0x2c605881590276 0x253a09dcdc918b5)) (q (w 0x180c4a741598d3a 0xa8e34e81f38c02 0x10b6320827f0ce1 0x194466388a10276) (w 0xb461688b2e8277 0x5640f982a30275 0x346c471415983e6 0xca41568a788547))) (q (q (w 0x378a2eec26d1592 0xd7467d46b39b86 0x1afc5478a9917f6 0x211636084bf09e6) (w 0x366443a80e5194d 0x178c30a89470d5e 0x2792463c4bf0d3a 0x28765ac89e58bd2)) (q (w 0x19ba463c159118d 0x2fec44a465b8cb6 0x23ec4ea812b10ea 0x231c25f869d0c2a) (w 0x2d1c5fb42a38546 0x29e63308dc8918f 0x366444180e50e61 0x23c44b981df097e)))) (q (q (q (w 0x151c5c847318546 0xc2c39783c50ea6 0xb9c25f88ef1472 0xafc53283e2878b) (w 0x4941e280e70eba 0xb9c1058dc3025a 0x77c2f487311212 0x24ec478897312f6)) (q (w 0x2c40ac82a312fe 0xa8e13e867882b3 0x83c092836b039d 0xdae5948158839f) (w 0x149c175846507e9 0x350c4fd89c109ba 0x16fc60383b90ada 0x75c0ee897b0356))) (q (q (w 0x2a3c2a2813b1106 0x135435789c71b32 0x24ec4bf8639097e 0x23c4641860b0162) (w 0xf8e6cc8882878b 0x253c47883c501ca 0x21ca1e2c15906d6 0x15ac2b18cc30cb6)) (q (w 0xfc4709868919d6 0x15b6305863906ba 0x24242b689d51105 0x253c0ac84bf078a) (w 0x23220acc36b11e2 0x5660ac88d71a36 0x2d3a1b5c64114f1 0xc2434182eb05d2)))))) (q (q (q (q (q (w 0x1e943cd86f3149e 0x15140ec81dd134e 0x1abc1b586c1151e 0x25bc4978a7d07de) (w 0xf162f184bf0a62 0x366443e8e0b10f5 0x1abc1b586c10a8a 0x18042f183c501ca)) (q (w 0xdac4d643c58d3a 0xf1447582350a8a 0x1ae434e85e30c02 0xc0c44d43c582b2) (w 0x1abc4ea812b10f6 0xc0e25f85311202 0xc1c0e882e71209 0x1bcc5238d11042a))) (q (q (w 0x203c3e987d10f06 0x17d40ef83bf0b5e 0x226a298c58b097e 0x21ec09583f11aca) (w 0x1a0c183456d9202 0x22f43798ba50cb7 0x8540e886e90f4a 0x203c30f87831a22)) (q (w 0x17d40ef83bf0a62 0x34c073858b097e 0xc0e18180e50ada 0x128c31783e70b51) (w 0x19dc3388c770a63 0xccc13682a50552 0x194461a859b085a 0x2a022b6c601185a)))) (q (q (q (w 0x82c2428553172e 0x162c4758d6b046a 0x23a42fa88db11da 0x23a455f85f50ada) (w 0x56420b83c50606 0x167410942359652 0x178c30088d107de 0x231446984bf0d3a)) (q (w 0x21a2109c317077e 0x222425f89d517f6 0x22fc10988c10256 0xc0e59488ce8427) (w 0x84e0ac82350426 0x291c688821503a1 0xefc2fa84bf1562 0x85632d8a9e83a3))) (q (q (w 0x7443ad83bf0fa2 0x7460ef897f1276 0xf6211acccb1141 0xf8a1e2c6390bf2) (w 0x26243d489e9153a 0xf144bd84bf1906 0x23c446b81d112e6 0x5221ecc1590426)) (q (w 0x220c0da8ac702f6 0x4ac4ea88611142 0x12fc1ec8909023e 0x23c446b81d112e6) (w 0x13cc10984d50a3a 0x343a0acc159082e 0x6b457241d18bf2 0x1c246a041ad80b2))))) (q (q (q (q (w 0x15fc2c389ae8427 0xf8e199835e87b3 0x35321c6c2230719 0xbe4191451d85ce) (w 0x2d0a2b6cac904da 0x24c240465b8cbe 0x1cc60ec83068e5f 0x5ba3aec2070479)) (q (w 0x4ac11a416f8a82 0xacc656423587e2 0x2e2a050c0a50142 0x143458a40a58afa) (w 0x15063058c068567 0x3862477c5e911f1 0x180c6a448f98a1a 0x27061d68b32934f))) (q (q (w 0x1d2251cc5850c8d 0x74c5d8427584ea 0x1dde1d487768e93 0x38a2532c5ed1bd1) (w 0x74c0304a798bea 0x128617984a080c3 0x2821fac3ab07e9 0x195420740a18556)) (q (w 0x103e2f48e1e8557 0x1aa222ec31708b9 0x77c26346a98bd2 0x29f62f38abc898f) (w 0xaaa540c3bf1c35 0xd5462142ab855a 0x2aee2958158951f 0xa9c0afc15f1301)))) (q (q (q (w 0x2234357861506b2 0xe4c2464abd8232 0x210c32687ff1587 0x1e6c527812b115e) (w 0x154c1ad8840915f 0x12fc45784de958f 0x15fc6e248af958e 0x2af44254ac78b0e)) (q (w 0x22bc4f64abd91f6 0x1a7455e811f10b6 0x230408f8846915f 0x56459a8abb115e) (w 0x27b6669848c915f 0x23ec357812b112a 0x2aec457869f0a36 0x2a045a948af82b2))) (q (q (w 0x2af6481869d17aa 0x1abc09589ed1139 0x2b0e561889a9593 0x1e2625f878912cd) (w 0x35440958b291585 0x82c3c485ef097e 0x2fe23c4cabd1592 0x9e42bb85730952)) (q (w 0x34844e68b7f1b5a 0xc0c25f89670b3a 0x2344460869d0bc6 0x162c457878911a6) (w 0x56435c8b351576 0xc0e1018e0884f3 0x1d6213ccd7f04f1 0x275c6f14789943a))))))))) (q (q (q (q (q (q (q (q (w 0x293c39c84c6915f 0x36fc23b86c0939b 0x231c3ff84b30c7e 0x4ec08c88a10722) (w 0x47c48484f30d5e 0x25fc1fb85e304f2 0x135429080b104f2 0x56413c886109e6)) (q (w 0x148634683288277 0x231c0eb8477145d 0x25cc31c89c7108a 0x1abc4bc897b0bce) (w 0x25fc05883f711e2 0x9e409d894f02b2 0x218408f8909164e 0x1d4269413b84f2))) (q (q (w 0xbec186893d03ae 0x279c3798a2305ca 0x2a743d283910632 0x13cc26a80eb1106) (w 0xfdc2f188f1097e 0x56413c897f0162 0x307c36740eb8276 0x220a09dc65711ee)) (q (w 0x3ac48489d517f6 0x3ae13c84bf11e2 0x297218cccd7138d 0x154c54e89e90f72) (w 0x23c425f8d991106 0x15e44bf83f70bc6 0x3ac45080b10342 0x4ac0ac82791212)))) (q (q (q (w 0x3ae13c80eb1142 0x37221fbc60b13dd 0x2d1c4c048459406 0x1abc2f182a706b2) (w 0x27562958c5a92f3 0x22844ebc27901d6 0x3ac4a789791407 0x6ac5a4497984f2)) (q (w 0x28be3018cc6943b 0x1fbc327828f0919 0x76c2284a5d8532 0x114651f8d251baa) (w 0x11444b9860b14a5 0x1a0c2e4864d14ba 0x82c4bc893b0d72 0x14ac484812d024a))) (q (q (w 0x2d6452787a50e7a 0x1e6c4cc898b0f42 0x253c517897b097e 0x27a43dc85990946) (w 0x275c4508a1d1696 0x114613c80b101d6 0x18405781791691 0xe6411b823d002e)) (q (w 0x1ee42cc8451063a 0x27a43b3873d0e3e 0x25e425f84df0f4a 0x25ec105811f1696) (w 0x4b4092894f145e 0x228450e852b1212 0x9e405880eb13ae 0x182c1538c2e80c3))))) (q (q (q (q (w 0xa9c3ce8972854f 0x4ac27b88a11696 0x3ac2958909097e 0x15c45b5897b129e) (w 0x25ec10582790d5e 0x25e4030857116d6 0x3ac29589090d5e 0x332c246406184f2)) (q (w 0x137c2a289c6854f 0x1f645b789e912e6 0x82c4c487a90f56 0x242425f82a712f6) (w 0x280c13c80eb0a56 0x191c450445184f2 0x18422885710256 0x9e4075852b1212))) (q (q (w 0x14ac620890880c3 0x18446b8451959a 0x25ca030c27901d6 0xa9c5b4897b0bce) (w 0x4ac08f88a110c2 0xc2a075c52b1212 0x10421b427983ba 0x24045ea8a80854f)) (q (w 0x34c23cec8fb1206 0x74242497989e6 0x21ec43a887d06ee 0x225200ec1d310fe) (w 0x154c54044859712 0x745d684851136 0x12346b283010256 0x4dc59a879d06b6)))) (q (q (q (w 0x1a7c28d869d0bc6 0x1846ab8b290a56 0x3594444401d82b2 0x14ac460848d0256) (w 0x228200ec159003a 0x2424246812b1aca 0x2e1435644858a56 0x7424246ad85e6)) (q (w 0x364434401d82b2 0x1f641cf4159908e 0xe7e3d787ab0ece 0x4ea242cd7f0039) (w 0x3314367413b968e 0xfc43cec6590726 0x3664484812b1142 0x25fc00e80dd0bc6))) (q (q (w 0x121403080e51106 0x1eae24288f1129e 0x743d5848508a1 0x105c279881488a3) (w 0xc644b985e712f6 0x37403080e51106 0x1214228897f003a 0x1eac11a89088f57)) (q (w 0xc644b985e712f6 0x37403080e51106 0x1144242897f003a 0x18407588f080c3) (w 0x12144bf801d01ba 0x1794468401d88a2 0x2c2030c8b9119e 0xc8a00ec01d0dae)))))) (q (q (q (q (q (w 0x14cc52140b18d22 0x20426940eb986a 0x17c42f28948846b 0x251c2f5896c8633) (w 0x241db43198632 0x20f2228c00d001e 0x1a744ae448580b2 0x22fc2fa88e889a7)) (q (w 0x17c0ef8af28a67 0x77c518830e8be3 0xc3c0f288128f57 0x71420d481590e2) (w 0x275e01584f090ff 0x29a2501c3df15ea 0x148250ec5a10bfa 0x15944394a2f8446))) (q (q (w 0xa941364a538abe 0x2aee5f1870c94bb 0x462af85650021 0xecc4564abd8ad2) (w 0xa0c13648ad876e 0x2b26078893c9587 0xf6c006800f0761 0xee44074acd87be)) (q (w 0x2bce36f8c6495cb 0x29d257ac11f15e1 0x113c2c44b2f8b0e 0x4a43704b338896) (w 0x2d0e34283068253 0x2c9205bc09b016d 0xdd418d4b2580ea 0x2d2617386f68637)))) (q (q (q (w 0x18fc19b8b470321 0x24e44d287cb04da 0x4ec5294b4b8d5e 0x1e745a5813b8aca) (w 0x9523ceccb10c32 0x271c6e889390402 0x20430c88f714a6 0x19945a386ce9697)) (q (w 0x4ec4d24b4f8c7e 0xfc40e6838b169e 0x2d2c16f82cb1572 0x2040a6413b8c32) (w 0xc0409d879c9697 0x1e2437b479d872e 0x26944b9862f03be 0x4ec5a54789938e))) (q (q (w 0x182c6bc8d608277 0x1a1a5a5c63907aa 0xbac5d94b4f81c2 0x11a41838b53861e) (w 0x27d40ef88871c5a 0x293c40286f3003a 0x2d562f686990ff6 0x2da62af84cb09d1)) (q (w 0x2d1c52986451349 0x37c470446458b0e 0x3842634b7f8466 0x28c439c87d91a32) (w 0x2e2617387610ec6 0x1bf43ac87390531 0x49436f80e10d0e 0x77c2f4859d025a))))) (q (q (q (q (w 0x294a14cc20b05ce 0x25cc4e386451aea 0x31cc1c288d70532 0x4dc59f89091832) (w 0x220c1cb897b1276 0x2cfc512429986aa 0x2074410829910c2 0x36cc35c83970db2)) (q (w 0x24244638b268533 0x107a322cc95023e 0x1bcc3c28309125a 0x128c2cc87c30f76) (w 0x190433886750bc6 0x1f2c55c826d0a8a 0x1b3c4d083930716 0x253c43983ef0cae))) (q (q (w 0xc5c357879d1012 0x4ac4508b4705ce 0x307c338479d992a 0x183452986570d9e) (w 0x32545a389c70c72 0xcbc12f878e903b 0xe7427a82730fe6 0x5e40ba8bbd06d2)) (q (w 0x266c378876f041e 0xc243a9875b1462 0xb9c4bd897f0d72 0x4b46518ca084bf) (w 0x1e2c3c08767149e 0x253c1dc83ef083e 0x19c466184ed0bc6 0x190432b86751342)))) (q (q (q (w 0x2ae4136855f14a6 0x2ef41c9838b0f96 0x97c06580d101c2 0x163440e89730b3a) (w 0x1e742c885770ae6 0x2d1c173893b0d5e 0x1914430812b1142 0x247c0d58c9512f6)) (q (w 0x12c441e40d18532 0xe7413f82c30cea 0x9b44cd86410eda 0xda41c9838b1bc6) (w 0x1e2452986570d9e 0xb9c0d580d111ae 0x25ec09588a1168e 0x34664a8299123e))) (q (q (w 0x28ac1f886591341 0x22845a380d11106 0x19144308c950256 0x386249867481a3) (w 0x290c53a82d70c82 0x202443987970cae 0x4ee64a88c70276 0x1e5c2af8aff0f11)) (q (w 0x97e64a88c712f6 0x294c32b80e114e9 0x290c3e5864104fe 0x235c12f83938d5e) (w 0x24246cc8da30276 0x13cc322886101a2 0x3062068c2990602 0x32543578b6b168e))))))) (q (q (q (q (q (q (w 0x24241c783928277 0x34461a813b04bf 0x4ee18b8af481a3 0x29da14cc1191139) (w 0x2b1c367413b8276 0x4ec1c2811f142a 0xe8439144f5992a 0x2b9c7044591920e)) (q (w 0x2d2c22388950cb2 0x1bdc695889b0196 0x1d9c3798de306d2 0x82c34c88050ff6) (w 0x4ac2c888890bda 0x164618b8bad05ce 0x19162bf8a150d9d 0xe146b18c950f9e))) (q (q (w 0xf645a580ce8edb 0x34ac54980cb0afe 0x358c64a8b55088e 0x1a6440286f3070a) (w 0xfbc5bf43d98bda 0x1a643fd8a4f07b2 0xf661c285ed0416 0x1db41ec8645058d)) (q (w 0x358c0de8c95100e 0xf6627a8591070a 0x1abc64a852f0d99 0x12bc707891089eb) (w 0x9fc33a83b90946 0x2ac469580cb09da 0x1a6440288030de6 0x195c4d0842d0bc6)))) (q (q (q (w 0x157c1368be90c82 0x263c27a87cb0716 0x2464095888f0a5e 0xf6664a86af07b2) (w 0x221a216cd370b11 0x1c8a2c8c62f03be 0x157c4ef4645870a 0x1afc13f80e08e47)) (q (w 0x195c3e58a4314ea 0x3863578be90f2e 0x27241dc89f51185 0x1ae42af8b690e46) (w 0x1e5c1c780e08d7f 0x246464a84f30d7e 0x1afe1ec8d0d11ea 0x23d435f839109e9))) (q (q (w 0x34721ecc3d91a1a 0x2dac6d98c950a5e 0x38235fc3d90d5e 0xe3c49c87238abe) (w 0x14bc35f88f51486 0xf6461a8b6b1b66 0x1abc64a80d10dae 0x20453040d189e6)) (q (w 0x84e109883c87b3 0xe9235fcc2104e9 0x12ac4a4476d838e 0x82c70447899076) (w 0x1e762548e328f1f 0x1fc625e86810fe1 0x1bdc6d187231391 0x262447a86851b32))))) (q (q (q (q (w 0xc0427986b90256 0x230c4478579192a 0x9bc13547239332 0xf0c52185ab0252) (w 0x23d434182eb077a 0x4ac37b81df101e 0x246461a83c5122e 0x7435c89f10e46)) (q (w 0x2014379888f121a 0x1a643fd87fd1322 0x4a618088c31436 0x223c09481191099) (w 0x9ae19a8cd08253 0x271c49c85a306be 0x3841e2c55f0996 0x4ac47a8d991b46))) (q (q (w 0x223c64a830109e6 0x384075839a81c3 0x1f2a070c129111e 0x14bc27a898f190e) (w 0x34436b8c9501c2 0x9b2068cd0d0d5e 0x271c49c85a304d6 0xe4c3cb855f0996)) (q (w 0x4ac4848d991b46 0x386450830109e6 0x38461a8c1904bd 0x3ae704875281c3) (w 0x4a635787cb1779 0x263c0948c8d14a5 0x3440708c95168e 0x211447a40d19a1a)))) (q (q (q (w 0x343446e83591a3a 0x263a070c6d701a2 0xd0c138826d0afe 0xe146b1834f06a6) (w 0x4a607080d1192a 0x4a446e8c951269 0x38606886d701c2 0x4a647889d51141)) (q (w 0x97e41e805b129d 0x4a607080d10251 0x3844788c95185d 0xcea068c12901a2) (w 0x240068941076a 0x1e5c3578589001e 0x3c45f984ee81c3 0xcd417f835f000e))) (q (q (w 0x132c49c89a50d2a 0x2ca42d180e10abe 0x32543578b351a36 0x30d41e2879681c3) (w 0x371408c88928253 0x157c0078009001a 0x36646d181290f96 0x32546b784f301c2)) (q (w 0xcd434a40e18d5e 0x190413f86748253 0x1bdc5a0894684d7 0x1d9451887d90f5a) (w 0x82c6f187610ec6 0x227219dc2e71452 0x185c2f1833b0256 0x212a19dc6150c02)))))) (q (q (q (q (q (w 0x19dc19d888d0232 0x36641b48395054a 0x9ac1af8569138e 0x15c42fd8d6f0666) (w 0x38432b8a750926 0x9aa070c0d11a1a 0x212219dca750926 0x35bc070888b0232)) (q (w 0xed409440e181a2 0x3c004800d04da 0x30d46b1857f0b46 0x1f2c6b286af177a) (w 0x325435789c71272 0x18546df41299aca 0x16643da84a30a2a 0x1d6c52787bf14fe))) (q (q (w 0x16742f486f70ea6 0xa821a7c64d09e6 0xb941a780cf0c12 0xec41db81ab0d2a) (w 0x4416387cf076a 0x15c40078009001a 0x30d46b187ff09ea 0x151464a86af177a)) (q (w 0x46094855f0ad2 0xbfa067c657165d 0x42163c38b0722 0xed434a82c71afe) (w 0x1abc004800d076e 0x4a42af80cf001e 0x157c0678271192a 0x34464a86450252)))) (q (q (q (w 0x153468c401181c2 0x27943e9873d0de6 0xb9c2f481df0d52 0x2aec09e40e18416) (w 0xd3e37986f6858f 0xd4e5b787d515f5 0x35c1c5cdcd0279 0x33c2af8dc48727)) (q (w 0x4ac64a88430252 0x14ac42541299ade 0x47c094cd6f0252 0x14ac0af8af0872b) (w 0x32541ca83590d5e 0x4606880110252 0x3722068cd67061d 0x3812094c6570676))) (q (q (w 0x3514545415f85ce 0xe566cc89088677 0x263a1cdc20b16dd 0xf0c2d643c58b0e) (w 0x358a277c5f503c2 0x27402544f5870a 0x6940ef83928097 0x56e15b815a813b)) (q (w 0x4436b8d0d1225 0x27b44724393803a 0x1f74095845b112e 0x255435788cb0736) (w 0x1f72297c01d0022 0x24dc53e8685069e 0x15e45e58a750c9a 0x17d400e84f3112e))))) (q (q (q (q (w 0x1bdc10180ea8b0f 0x17d44f382e513c2 0x4a42c38bf70ae2 0x14ac1b588e50d82) (w 0x255c29788fd09a6 0x232c4a189550726 0x2cd4008801d0d5e 0x74008839312ba)) (q (w 0x4a66bf895c81d7 0x3ac00e80110726 0x441c9895d1652 0x2c3c34e40eb803a) (w 0x244c36b895d06d7 0x7407584171a1a 0xd3c40240118022 0xd3e4578b4881d7))) (q (q (w 0xe4e6b183c50e4d 0xf1643e81a710b5 0xeae1d583ad09f1 0xeb61ea851709d1) (w 0x203a269c5171ac1 0x14be0ef86f716a6 0x3522c3c0531c61 0x14c57c40d580a6)) (q (w 0x191634286f68bf7 0x3562354c20f1029 0x29f44bb47238a2e 0xa743f347278c42) (w 0x1c9c53e8b6f0e9e 0x36c06686e88e4f 0x184c1ea84368e9f 0x1f563268a7e8f2f)))) (q (q (q (w 0x1f9e48c85e5122d 0x369a3f9c3ef1595 0x10c219480781fa 0x12cc0044815887a) (w 0x1334064481d895e 0x20ee11383289043 0x325c2ec826504d9 0x1b2c34486b50d6e)) (q (w 0x21161bf86510e5a 0xefc37e8685147d 0x171a457c1df0bea 0x4145bd48c79922) (w 0x1b5c59f891a920f 0x24d648281b3125b 0x22bc49ccb2912dd 0x143c4a58d7f11a6))) (q (q (w 0x2ee44ac80df0d3e 0x2e3c48d46238c46 0x23b429589830daa 0x241449a897f0c46) (w 0x2412311c85d12ca 0x234e671897f125a 0x6ce0d9869f12fd 0x6cc28986d312fd)) (q (w 0x259431188d31306 0x188e3298b9c8367 0x137a21dc43b0761 0x294460548d394e2) (w 0x18842f481df1366 0x23b61028e2e8c43 0x201e278880709d1 0x2e62496c46f011d)))))))) (q (q (q (q (q (q (q (w 0xca249ac0e51a72 0x74473494b8092 0xefc61e496591ca 0x272602d8c3092df) (w 0x36da4eacb811a31 0x1b024efcc9f003a 0x184c2df49ed9782 0x10242ec49f187aa)) (q (w 0x1240cc465d8cba 0x644e04a159a0e 0x4f427284df006a 0x28a667189529437) (w 0x1b2a515c37f1225 0xc7e346831f0ba6 0xc8c1d282f90e49 0x4463445d386fe))) (q (q (w 0x28fe09b895f0d3e 0x2ce42b64a718daa 0x244c5c381bd06fa 0x12ac691456d94e2) (w 0x80c41a8e0900ba 0xdfc2e98327038e 0x2cd44ab85ef07de 0x2aac2b688970af2)) (q (w 0x37fc3e0456d947e 0xc8c45582fb05ae 0x28aa455c6171446 0x15b446588ab14e2) (w 0x26f458786a28adb 0x28a409b86970ada 0x22ae70487b68adb 0x255a511c68d0645)))) (q (q (q (w 0x15b46984a29966a 0x4f4065832a9457 0x2d8403a88ac8657 0x22b6244821f04a2) (w 0x233251fc6171495 0x1a044b34a71845a 0x15f41384a77915e 0x304c21d4a938b02)) (q (w 0x100c3b585110866 0x1dae3048d548877 0x140a0e8c63903a1 0x143426482b31a02) (w 0x2aae1f5841e8567 0x34c42f4487890e 0x8441f985ce90bf 0x2ae62f686988b9f))) (q (q (w 0x1a2c32b84130a0d 0x29da55dc6cd0d9e 0x1df41e44a7781be 0x1d4c4e68758958f) (w 0xbcc66849cd85ce 0x2b9e28584ec9597 0x752578c50f13c5 0x261a587c37f1446)) (q (w 0xe0c1b14b278022 0x28f2597c33304c2 0x13b233dc67d0cf6 0x1a405b467d81fa) (w 0x264431484da80d3 0x102431140b793d2 0x18a63048aa88c47 0x2a8a4ebc02f13ad))))) (q (q (q (q (w 0xb3420c4a3d8c12 0x2a8e40e843c859b 0x1324017802b15cd 0x2d0617c826c95cf) (w 0x186c5064b479c1a 0x14dc24b8acc8c37 0x2d4e2648c490a06 0x2d562b385610011)) (q (w 0x19d25bfc05f1861 0x167437e4b8188e2 0x2e4606b830e9717 0x1cda5cbc4cd179d) (w 0x11841e647378bee 0x2e2e0ef8b8a879b 0x19f25cec2dd0499 0x158427543d787ae))) (q (q (w 0x23bc1058a568cfb 0x273252bc5e90b3a 0xb9c37b8a570786 0x19fc342801e8787) (w 0x1f0c31687b8803f 0xac06383b28c5b 0x2e963218c7c94af 0x2eb631d860d0cf1)) (q (w 0x2ec622584550add 0x1da63b483fd0011 0x2f3e4748a8111d5 0x23ca07ac0f5028d) (w 0x2f565dc88e70022 0x9b25dbc05f176d 0x32341384be38562 0x9c62b585631526)))) (q (q (q (w 0x2fd65db8ce31091 0x9c44718abf10d6 0x239435787cb1872 0x2ca44798bd512ca) (w 0x26b2138cd7f117e 0x2a4c6d1856b0c7e 0x99c6b2838f1282 0x23cc5ea896504e2)) (q (w 0x23ca138c8f31a1a 0x345c6ed47cb9a1a 0x1894252859d12de 0x1ee40ba859902ae) (w 0x1e844f4871f16b2 0x2a642a98bb50f4a 0x178c32c83f110d6 0x338c34e88e31092))) (q (q (w 0x2ca447488df1872 0x117c2b887ff11ca 0x23740d08bbd1526 0x9c45eb888b0f96) (w 0x9c64798bd512ca 0x222a312c005020d 0xa2c5f147cb822e 0x237e19986790cee)) (q (w 0x8ac4ce80410171 0x12743338289064e 0x1b34365869d04da 0x6fc191868d05f2) (w 0xb8443f83a506ca 0x3832474c37f166a 0x259632c86cb0d1a 0x26b61bf841906a2)))))) (q (q (q (q (q (w 0x239c19383030f6d 0x1b342b885850b32 0x7242ab83230d1a 0x14cc1d289ad10d6) (w 0xdfc59a88eb1652 0x1ae4474882d035e 0x2dca299c84904e2 0x222a416c59914e6)) (q (w 0x222e682832d0232 0x1a72475cd050749 0x23aa445c8f11116 0x1a7444588490386) (w 0x239c20c838311e2 0x17565b285d49117 0x238a475c5850ef1 0x23ac3e54a739872))) (q (q (w 0xdfc51147cb9116 0x1f2c4d688da9527 0x1a8c68282d28f97 0x1f2c42485130386) (w 0xb4a351c88b11e2 0x2afc5fa42d38386 0x22fc351886b1652 0x2ee447284171896)) (q (w 0x1f2e4788a7311e2 0x22fc5948b35179d 0x9c42ae88e31afe 0x2394351886b11e2) (w 0x23c468d87cb11ce 0x14cc4748ac48d47 0x35fc682811f11b6 0x35bc4da88490d3a)))) (q (q (q (w 0x9c435c86a309aa 0x1a7c3e588e711e2 0xb3c20c453391e2 0x106a196c32d0d47) (w 0x1ad436547cb859a 0x292435c3831093 0x12cc679488b87ce 0x236e1678446917f)) (q (w 0x1a52471c2fd0191 0x14fe06385010a7e 0x14fc2758b5309d9 0xa5a29fc5a10992) (w 0x239e56688e58c76 0x237229fc0070a7d 0x14024dac6d71a1a 0x28542084a738a22))) (q (q (w 0x26844cb44119a0e 0x9c224ac4950922 0x18f414b49978daa 0x2afe3b485049343) (w 0x345a562c07719fd 0x26446ed896f12e2 0x188e2fc862292e3 0x23c25a9c6af17a5)) (q (w 0x26d635c8271136a 0x107c212803707f5 0x2ed6206850296cb 0x1e5e03784010f2d) (w 0x18925d0c0fd1741 0x26c05d46258016 0x2b3431d8480979f 0x2f5627e86d097a7))))) (q (q (q (q (w 0x381a275cc0109d5 0x9fc52e4be3837a 0x10a46784a5d8666 0x1a2214cd690a06) (w 0x2c640c64069896a 0x12d617c81630652 0x2c6642b80d710f1 0xf22393c5c10e4d)) (q (w 0x45437043c98032 0x119c3bb4bf5821e 0x2a6a233c4e109be 0x1adc1244777899e) (w 0x19260fb86488493 0x24d254dcacd0b6d 0x744b44c07897e 0x102c6ad4c0b92ba))) (q (q (w 0x1584312440b844e 0x303626584ed09d2 0x2682222c2f90889 0x35c0d149a187aa) (w 0x35408e86e08347 0xa5c0b981d081ab 0x86c1a241738c72 0x7c401688e10bb6)) (q (w 0x140a0e8c6050b42 0x9ec49648e18826 0x22fe30588be925b 0x125260fc4d10a05) (w 0xdec1fc44958b02 0x1fce2f787f286f7 0x92246fca5d11bd 0xb9c26342498d12)))) (q (q (q (w 0x2de1df80b6898f 0x6b25c5c5e91715 0x35a43b841ad8586 0x14be518852e8587) (w 0x1dc64a885eb12f9 0x30b64be85e512e9 0x30be43180df11e5 0x7c419f82691739)) (q (w 0x2392134c5a11a16 0x7c49a48e587a2 0x2e760f88b9c803f 0x2362620ca431c01) (w 0x2832621c9750be6 0x7c45d146078c0e 0x23625d1c5a10bfe 0x952624c9510bee))) (q (q (w 0x7442dc80270cca 0x16842ff81f11746 0xed428141d184d2 0x190c24042698766) (w 0xdd41904097812e 0x199660a82368bff 0x26c0ba81a91065 0x26e0c8819302a2)) (q (w 0x3642034c09300d1 0x1bcc6a640f181e2 0x6a6380826c8327 0x6a2380c0b11482) (w 0x1c020d4c69105f2 0x1082380c32305f2 0x5da1e6c423079a 0x259a520c6b511ca))))))) (q (q (q (q (w 0x17d46ef4ba3897e 0xfbc1cf8988982b 0xe7e25f820b0bde 0x3d2271c68109c5) (w 0x36c26340f580ee 0x1ce43b08a311a32 0x2bb23ecc7630fb2 0x29dc45787a50d06)) (q (w 0x20fa53bc0df03be 0x82c2074aed835e 0x17b438088d8881f 0x2f64422897d185a) (w 0x31ec08f81191216 0x312e4c380010bc6 0x242a632c2d318f5 0x7c46164c739a56))) (q (q (w 0x2e543e382550442 0x31cc47980fb01da 0x23ca639c0cb0bc6 0x1f1c0eb80ed0c0e) (w 0x31cc6c08d1f049a 0x154c57087a50de6 0x178c25f8c65110a 0x312c43189870002)) (q (w 0x31ea303c90b0196 0xb744904ae185ba 0x181e4c386070dae 0x319607d80ed0f8d) (w 0x2d8461f827d1049 0xb5c4124b618f8e 0x2e545b0802b04aa 0x256c63d4c3f8bc6)))) (w 0x43038c3f05f6 0x181e6258863130e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,2072663),(14,16979255381),(15,4612172453921891459101),(22,70126147164364328548991125),(29,138548666638360),(34,725166955476254736),(37,7305698874392969281671),(48,1035953269896061033),(49,178283314408939000453610389508),(50,972865490711093383),(52,61964864567030738534408327),(75,8117504253867792375965),(77,386597658956021512218028621219462079815700),(78,30527775260712291088408584),(80,69823804974946434722029711),(81,959372835650085017),(82,14698602694),(88,15235268791),(89,9335079444064575684662),(91,126034354072506568654004260),(98,1531274456545304595),(103,16980238495),(104,196266382622740),(106,8052809885368284702762095335383058),(110,9150346227178059522133),(112,3984960646211910934569),(113,1139536614705930436),(116,125907236135081),(117,1697912588413059113),(120,990910679572783251),(122,7969898751339095335045),(132,954862087519273109),(134,1031423831812808851),(148,116559574925396),(151,3991983132392807325053001755908692344842821636),(154,25994340335143130677428228),(157,86871619854391),(167,86871888756769),(172,6198808653876867432469),(173,10921269704093625294886),(174,1531292598487629844),(175,544992733207896100),(178,6715317487940734992405),(180,9224371956933029240979),(183,1004404982089474194),(185,9335092958719869878472),(187,1135026966690889852),(201,1950105371452784669),(204,15504023718),(209,10330415388002196004872),(212,1031424931995697321),(214,31434469571377318393446417),(217,7181353014),(231,421967749342211455522532582621320701116420),(232,623991906020796509971428057257),(233,548888),(234,137453853221047),(243,127008492757151),(249,128108607766600),(253,8560320698774204096645),(255,8412530547011919970436),(263,11437445232199360462895),(265,125737435473566313897730068),(266,881506398985872185223708745764),(278,1026920226614485017),(281,108202919607636518030991401),(282,8560194568845431963801),(287,10921269719486788083750),(292,1130530513351966886),(299,85837127659288651670724628),(301,1134988478279761972),(302,9335047910077265846336),(303,9150485859658302169097),(306,8781695134059420057773),(308,972895726811005060),(309,139104194527405),(310,12483674284),(312,136901278269492),(314,4575283464424686755886),(316,11363433067675876753413),(320,130857454665901),(328,14905446628856175190060),(329,1535750014599594001),(330,1004424227167240348),(331,129757876101316),(332,1035914782559625241),(333,1787976885251530756),(336,626467786025566774630070681732),(337,1062977069368320165),(339,70125372288515545213755527),(341,8818507547516330901639),(345,8486470664937689784454),(349,14610298719827592028177),(353,569517707998579934007787724948),(355,257515709381291294091886362632),(356,869295344739131545),(358,106114751635601),(360,7674633752569565028488),(361,106114684526745),(376,12953575596),(385,124827752556162073682960457),(386,227796987340456418969676578828),(396,1035953272043544681),(397,127006546518188),(399,1049465719052722343),(405,84631559696593965801480200),(406,12953313437),(408,262472003526792244403747471364),(413,4464580474287509905446),(418,12148129949),(423,3800484176835083935785),(425,255046176679795866753950859272),(427,12101532526851450413073),(432,138551351476380),(434,138550546129052),(435,136903560691864),(437,136903425425480),(438,7969898772232433639560),(442,106115691372716),(443,26296571794562482897592324),(445,106115691372725),(453,1955517018993661739016),(454,1040432131183337631),(457,13892944031),(458,1139547055703654454),(461,108202661339699891323461673),(463,255044061059665595344949272617),(467,80273342496835),(469,188022797295683),(470,8449599694789079015577),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(481,31133566426180849974550569),(482,1035913686403563553),(484,11953868503918762827785),(485,9298230997419579277484),(486,6653432566578965862610439078215684),(491,7969952822025367265413),(492,905329639316308121),(496,954875284611965060),(497,864796143896592540),(498,1026937276964839556),(504,16979968157),(506,262474421489161483201370275844),(507,1139536614974365892),(508,12953493678),(509,12027736550504854511622),(517,1040455772629557383),(519,33249260523575288963399721),(520,1040457422366949576),(521,1035941177416278150),(522,1035945575865442438),(524,12953436317),(525,869295345208918173),(532,8597218685024632193161),(534,589330793551428033227013882014),(541,574474001627545014367587459225),(545,106115154485408),(546,860288146155643045),(547,16980123822),(548,15053020595190753755202),(550,112709740839044),(552,124809201172684),(553,113809252466820),(555,54408155911284314405404804),(556,120406322233476),(557,1950114167680049193),(558,824256594182668313),(563,6896266878942124277306173086023684),(578,9150233644879728287753),(579,886464203882927368394676707396),(580,127005875314835),(582,16980025518),(583,1387164214124421140),(586,118761685917903),(592,9335052405979573805214),(602,510088727061914898415020646544),(611,886454532439467932373360123908),(617,8449568167941815607444),(622,232760535889618946930870845460),(625,15827752322189144653844),(629,66498779337617298539855896),(631,13134536697924534214661),(634,13893116063),(637,9187505492032373579957),(654,1387155418165714973),(656,138001461469350),(660,14899576991),(661,16980041909),(662,1585317101982449691),(663,8458022326779394266470110325972998),(664,586846752337617685906125824068),(665,106114952658996),(666,124826092304153396034289690),(671,69823915677937673894011027),(672,125907840344228),(677,999903583029059756),(678,10920940888539839766533),(684,138549740380200),(685,9150287705672744869909),(694,1121512867729973332),(705,972895730905170079),(707,15089828501748629839881),(709,1491011),(711,1837536825003573292),(712,8744301683124866555945),(719,1031441426146336915),(721,15436906723),(723,12282380460),(724,267426484283635819374929559620),(741,1004420928631373854),(743,108202919607636518232317959),(744,7969952816526467080339),(745,12953510048),(746,1121527164670107838),(750,70125372220953303258071199),(760,250085952787434856848778534932),(765,10330415394599735599109),(767,869295345343234214),(771,76171476981972456908185685),(775,136904567357641),(776,869299193499607193),(781,4464580470439084851220),(782,9150634525732254580777),(784,3948067158065498464297),(785,127008962699471),(786,810733705035423879),(787,972894630453682329),(788,136904567349461),(789,881516070503235680685217357860),(790,194069506990109),(794,1639370194458083372),(795,1639378441399271468),(802,1387164216137785385),(803,139103120564383),(804,8449626711987857039533),(805,1135037413527748780),(807,201218077605934),(813,1044962122512392367),(814,1044962122311327951),(818,6288279869069375453580677416796196),(825,1062977070912110768),(829,37178453918299661143810121),(830,8080646798916378140820),(835,11363649242107861958661),(848,2941257),(849,12953460893),(851,1135012665455452224),(852,3457034751262653465548172257800875700627079174),(853,15973490865),(854,12282405012),(857,257522661737839316826474324009),(863,7261409680184106757273559597793329),(866,106114214764697),(877,1751936540138848260),(878,8412584547317232926736),(879,1769950938648330244),(880,1787965337157812228),(881,886396201694690895436865437737),(882,1751958533056086060),(883,1823994134176776196),(884,1842008532686258180),(885,945855437886095507),(886,126034501659974905484714052),(887,106114684543129),(888,3514653),(889,3547445),(890,1873515038850056200),(891,1387164214124494889),(894,257522057164172478927826354196),(895,3514641),(896,125906833563817),(901,1135007167897313334),(903,3514649),(904,3547417),(905,14899749036),(906,16980123829),(907,869295345544536231),(908,3416349),(910,262470492037476332793191841836),(911,3547421),(912,3547423),(913,959377232891158676),(914,12953534641),(915,7261357684284088551168453196193858),(916,1071984268622946449),(917,12953493664),(918,15503728817),(919,71334740861516989099909265),(920,1387137825644060713),(923,89464975092337560468619289),(924,3481897),(926,3547433),(927,1769972931565568044),(928,106115154313373),(929,1783483730447679532),(930,69519950026403262925840521),(931,1819512527466643500),(932,15717068780756244143063044),(935,15089733919008555704326),(936,14942340130748496445506),(938,2531609),(939,3449141),(942,89464348038147043567673352),(943,1531274456545517588),(947,3547447),(948,981902929958609095),(949,75264081897717705106325636),(950,869299193499558033),(952,9298194951023394496617),(953,3547457),(954,89464348038143194538647559),(955,1139534965237276850),(956,122058743996573),(957,2990417),(962,3449161),(963,3481929),(964,1035937875122503761),(966,1878068121400131634),(967,1022569908321486752808014635049),(968,14610298737421724516418),(969,14899667116),(970,80273342496875),(971,69218862422775455957721223),(972,106115154288793),(974,12101532542245217574982),(975,13208413748962578186278),(977,309515538334606165947242061853),(979,31133566520768538924982345),(981,1878056573507805204),(982,3514711),(984,1026900988382969956),(986,900800198816596040),(991,3514721),(992,954843394345042004),(994,864771401797632064),(995,1134987379439861884),(997,869295344135151761),(998,3121509),(999,981897982156013608),(1002,108207678867607536974618697),(1004,770029838001851637697752670233),(1009,999917878961823879),(1011,8486529200182671515712),(1013,963850593599782998),(1016,881479806750249125659288428580),(1017,99135717629532080812924953),(1018,819735405523927094),(1019,1035908187637710950),(1020,684627416702812184),(1023,16980492478),(1024,3088743),(1027,4706086071084070274140598082797721),(1028,1139531116745236680),(1029,103064911087296948547690516),(1030,107598382910851808959569961),(1031,15385052987364913618985),(1032,3416445),(1033,6247244621162274576897000062631940),(1034,8560262142083443753095),(1037,8449581680390435315848),(1038,119860794826885),(1040,959364587500765331),(1042,12282331305),(1043,999917878961578119),(1044,13208413752811003355174),(1046,2109603359315405034570618660716561),(1053,1040435979809603719),(1058,127558852550839),(1060,15973703870),(1063,1031442526463713481),(1064,8412530547011919970441),(1071,14647097636781151133702),(1075,1130509071734243476),(1077,130856582127791),(1080,1387164214124453908),(1081,1117012568181407864),(1087,869295345208893585),(1088,17614096554156082120614521895129235460),(1091,544994935452770340),(1093,14698602567),(1097,711649014467035166),(1106,1035941177416278159),(1107,118211795820679),(1108,9298203975272059240620),(1109,106691540967680800759291942),(1110,8560329682331811217561),(1111,30528992889953937791459348),(1112,1387155418434150425),(1113,127007351972033),(1114,127006546518191),(1115,574473094970082794893888102536),(1116,1035953266741813289),(1117,74960817064825511073480744),(1118,15053020596840490975298),(1119,125907840344240),(1123,4464607518978239905862),(1129,12545173129390964776980),(1130,1126030763625996460),(1133,16980123825),(1135,15570960575),(1136,69521204589670402503540870),(1137,945858736420978835),(1138,127008962617545),(1139,8523427206229543993549),(1140,76171513983565690840613009),(1141,118210453299357),(1142,2150098843603716459575852614696964),(1143,13134545706772720951337),(1147,127557242003632),(1148,968391028141875336),(1155,1031441424804364421),(1159,544992733073653780),(1166,169328750534692),(1170,1022438075987951764),(1172,869283249036443676),(1173,1035937876733272169),(1174,1207024624592855044),(1176,1139538263033618577),(1178,4612068869479248314397),(1179,272378244514577835265767391305),(1180,16710983780),(1182,1116972980930379896),(1184,9335052405979909374110),(1189,896320791733747847),(1190,1531274456680013892),(1197,12953510066),(1202,869299193969500332),(1203,12544240880419607224340),(1207,107598382910852910686052425),(1208,4649874171229680993974667502479786147217743938),(1212,1121512868870815831),(1216,137453853048991),(1218,1396149973305188390),(1220,12618036868861838114889),(1221,1540287703248683087),(1222,12752183477),(1223,14899601567),(1224,3416421),(1225,2150128559605231334346751075393563),(1226,1387155418165714969),(1227,136901277786164),(1228,3383639),(1229,3383607),(1230,113260906135695),(1231,896316943107244164),(1232,1040457422299799725),(1233,9335097463419545591984),(1234,16980476124),(1235,127008761307337),(1236,7969952822025367494789),(1237,1387137825643929625),(1238,12953510045),(1239,981897982156275784),(1240,972883633055670408),(1241,13208364209916567396422),(1242,16980017204),(1243,8006751685094735937600),(1244,1121515614495211592),(1245,977365239832674376),(1246,977347095474798616),(1247,8117540287063797440665),(1248,32039670540121858879045636),(1249,1391648023146528800),(1250,107599010100150317097787465),(1251,16980418780),(1252,36573843294890230783574033),(1253,869282149592932494),(1254,93393320049403090404974596),(1255,118761685926047),(1256,137453853221023),(1257,137453383458975),(1258,2190757759251544510709586683265044),(1259,990910679572848773),(1260,972895731106521223),(1261,16779108542),(1262,900803498021822473),(1263,9335034403677772824780),(1264,12282282143),(1265,136903694819497),(1266,13134568225872583925796),(1267,12282380447),(1268,3416405),(1269,207261498900500),(1270,9335115471769868886214),(1271,1139538264443338948),(1272,8707894644217054830756),(1273,8707894651363880632489),(1274,4464575992129231691817),(1275,36573843380487762640928788),(1276,2793757),(1277,227806659927749071908561387532),(1278,28413151344703301518360596),(1279,1139528917520589001),(1280,972895730502197383),(1281,70126147164368727669645445),(1282,16711876809),(1283,16980345037),(1284,7969952819276588228756),(1285,2150190453584585897409895756611588),(1286,1387138925356941332),(1287,9150274193224595308596),(1288,906280312082334367367880622150),(1289,16040542380),(1290,15504023687),(1291,118760678555720),(1292,968384434159108228),(1293,56497869158019043824780075127055523860),(1294,1040457422299799716),(1295,3088693),(1296,990910129817165977),(1297,16845881527),(1298,1116992771199787033),(1299,9298185943824139755625),(1300,136903425572948),(1301,9187442435589269807188),(1302,4464566976134219472937),(1303,1130530512815186095),(1304,3416373),(1305,257522056684620191652699734036),(1306,12101532526851450544145),(1307,25692699239112873404039188),(1308,139102650802335),(1309,977365239832690760),(1310,1121522216464916676),(1311,1121502421430075528),(1312,76171587941704062031437948),(1313,12819292332),(1314,128150748948012475185659933),(1315,3514709),(1316,1134990675222896664),(1317,1044941227764777096),(1318,22885113960),(1319,3383655),(1320,2941285),(1321,9335169515514951745656),(1322,972895729294057607),(1323,896314743211597958),(1324,1878047778421514260),(1325,106115624149152),(1326,1564849),(1327,10478313601414578995212),(1328,905329639316308104),(1329,4464580486932766040089),(1330,89464975227449398050234376),(1331,15052993570294320373764),(1332,8560320698775009566884),(1333,8560262140434176311432),(1334,8560262144832491298952),(1335,16711852233),(1336,8412679167448890130457),(1337,999917328870744217),(1338,16980492510),(1339,3726625148993387438105),(1340,107598198429891477224464425),(1341,6494042136800291659911),(1342,13208364209366677250121),(1343,108202919607636519910301769),(1344,31133566511758590756855849),(1345,169328482099236),(1346,262470492295739760873408970758),(1347,100617461989524),(1348,12581147876616525348872),(1349,1396149973036736550),(1350,13134550211474074664996),(1351,1044960470828974237),(1352,9924825742699498405954),(1353,16845906103),(1354,1126024165750956215),(1355,89464348029142593159110694),(1356,810733705034899477),(1357,71335183677961896652873934),(1358,1531270608053510173),(1359,107598124629397786098835497),(1360,8412616123095850721344),(1361,70125741290952663082532997),(1362,1540282755446382662),(1363,1873549128207302688),(1364,136904768676053),(1365,99135754595081671299113028),(1366,16845750444),(1367,1071984268556165296),(1368,3514697),(1369,972895731307806868),(1370,14899724399),(1371,12544240884268099321929),(1372,206716307038249),(1373,8486502191234593308806),(1374,1139532216055480348),(1375,8191336272207493562569),(1376,8412616117598292582454),(1377,12483674277),(1378,950370032562618505),(1379,15052921508301967499268),(1380,74961259836229473207877752),(1381,1139534964633034933),(1382,1031444175731146949),(1383,1139538264443338916),(1384,98967322140804),(1385,2924873),(1386,1071986469257322701),(1387,1031442526463664276),(1388,11363577184513824161817),(1389,756683907134595081),(1390,1000352269719158944143426002976),(1391,27808430103891370167140360),(1392,138550344753273),(1393,102767992528886346759684116),(1394,15385471823781741109289),(1395,1121514519010779269),(1396,1135012121739755550),(1397,15385039467770274029593),(1398,1134986279256334361),(1399,1044962122311000230),(1400,136903627710633),(1401,402911604467305548626650698080924291088388),(1402,100066162040857),(1403,1126030763625996447),(1404,10330415389651463372805),(1405,89464237222577360865640456),(1406,900806792731754521),(1407,12752183347),(1408,8449599696438547423365),(1409,959376134184804486),(1410,89464237222577360865640473),(1411,1126024165952250003),(1412,959367336615452819),(1413,130856783405215),(1414,8523260544995784310824),(1415,14899749047),(1416,136904768675993),(1417,11437274089915827929119),(1418,122060287959253),(1419,87971199090697),(1420,7895909108658213396501),(1421,15200585535083281694788),(1422,16846282929),(1423,130857454641328),(1424,968391031027835033),(1425,684615317376630808),(1426,9150346253019401756792),(1427,136347764326487),(1428,2040037),(1429,1062975419295621284),(1430,139101174423721),(1431,138551284326556),(1432,12544348966810663755796),(1433,122609909473438),(1434,2040039),(1435,14905446628855839596585),(1436,106115624181920),(1437,106115020210300),(1438,109413689344135),(1439,16980123831),(1440,100617327853740),(1441,169330361147428),(1442,13208620918393929523298),(1443,106115154428076),(1444,1387164214258737193),(1445,9335083944373252595860),(1446,7707625167042290613445145177653268),(1447,11363649242107862032389),(1448,1607802660835196936),(1449,16980361436),(1450,995412629462950021),(1451,12282380327),(1452,3481957),(1453,122058744250528),(1454,5679282685921314877181950060199942),(1455,1035945576267300947),(1456,623991904249638830478451572860),(1457,7969952822025031950489),(1458,6653437518339196800118881595760708),(1459,1071983718196297894),(1460,1139531116745236676),(1461,16779108574),(1462,70125667467949770584162437),(1463,13208332683068834390054),(1464,983009019136208714960300400665),(1465,99135754491495030840434705),(1466,1130533264211607716),(1467,108202919607636519171989542),(1468,5030552625516973389041000359534712),(1469,1031423832416747653),(1470,16778772591),(1471,36573843294895179055702036),(1472,1071986467445186736),(1473,13208364209916567396390),(1474,99517749108884),(1475,869295345141801113),(1476,93997782959210404992327709),(1477,31133566403653505653219348),(1478,16980123808),(1479,12953510069),(1480,1387137824704405529),(1481,7969952817076222886035),(1482,9297920205609078169724),(1483,972894630655205523),(1484,12544348966810663952413),(1485,15973466291),(1486,8560320680630919962790),(1487,76169742915970285777748092),(1488,7969952822022145908869),(1489,12544240881519320178708),(1490,1044947826982125741),(1491,136899398795288),(1492,1135007172259709015),(1493,1117024113858805880),(1494,1031438677635891369),(1495,9298185943824139460677),(1496,138553297854620),(1497,25390246441303524251942918),(1498,1040450275608510599),(1499,3136275292689568866329),(1500,16711868629),(1501,1787965339640995844),(1502,16980361406),(1503,262470492369526738817313349636),(1504,138003206561990),(1505,15089819494550180372486),(1506,138000857333908),(1507,2150098845719447346883892655210500),(1508,574473094970082794893887996036),(1509,1004424227301474462),(1510,968373436022988947),(1511,62870636594538024132509831),(1512,106115154460831),(1513,567043036956522767729437548684),(1514,9224444012877531635902),(1515,139102650876063),(1516,106115690315806),(1517,1116998823278739486),(1518,9150589481488167305336),(1519,9335169512215812751480),(1520,139102650900639),(1521,614082944839186773911148896404),(1522,108202698242201285109932073),(1523,972895731106570441),(1524,981897982156210240),(1525,869287647956467848),(1526,1135029716476592284),(1527,127555160875089),(1528,89464348029149190027550728),(1529,1067478469435760772),(1530,1787965338030383108),(1531,139103120580767),(1532,37480722203628425615786028),(1533,16979845277),(1534,1639378441399271473),(1535,954849988058734617),(1536,977398225181523992),(1537,122060220833993),(1538,15827761329388399509577),(1539,4612077878327770497053),(1540,1121517267924459668),(1541,1139547059529613432),(1542,66196658576715274691739783),(1543,906280311455140562511805857838),(1544,122058744193205),(1545,972895731106242695),(1546,89464237222577361335427080),(1547,1004420927825969182),(1548,1116979577060253751),(1549,1004420927289032734),(1550,1612345848116297735),(1551,118761685827731),(1552,13208337187768912715823),(1553,10330559509787811454981),(1554,3088741),(1555,1135013221117460604),(1556,1135013221117165596),(1557,106111194005532),(1558,9298194966416557285481),(1559,9297969744653746610197),(1560,4464580457792821952520),(1561,139102650818719),(1562,16980435134),(1563,1135029716073283614),(1564,16711868617),(1565,127558852673712),(1566,13134568226422474448964),(1568,102816619528358),(1569,9298185926231953711209),(1570,819754646305767478),(1571,19932323944),(1572,9298059825442387337321),(1573,9298275974032761987097),(1574,1035927981732978822),(1575,138555109081153),(1576,15503966398),(1577,127008761372873),(1578,990910129817288852),(1579,1004420926617862174),(1580,138555176222822),(1581,1116992771199787039),(1582,99135754491495030974652441),(1583,12101532530150321209352),(1584,10330505466592283009044),(1585,136899399041048),(1586,9297974248804807917692),(1587,16711999710),(1588,1121515609998917656),(1589,89464348029139843910148101),(1590,76170185763930494244798588),(1591,124807321936038),(1592,869295345208909977),(1594,22079807592),(1595,127558852591782),(1596,16778772655),(1597,16913006713),(1598,1062977069167222960),(1599,9298285031266909650974),(1600,869294795519344656),(1602,138552827101249),(1604,76170370389032406965518484),(1605,127007083511974),(1607,16980304079),(1608,24093073512),(1609,9150292209824074612856),(1610,16980287693),(1612,269902968788186869195566759980),(1613,117660630065238),(1614,130857119236286),(1618,136352327770232),(1620,118761685950662),(1621,8412679160296561352741),(1623,122060220833990),(1624,1116992773750194263),(1625,1116979577059991577),(1626,9335169515514481582200),(1627,7674633752569565028492),(1628,1135017066924834897),(1629,2150158272886700134584118252052486),(1630,107598235323386769858469924),(1631,1585381974108504096),(1632,8523368657784785150088),(1633,1117012568382709880),(1636,138551887462465),(1638,1121513969187749961),(1641,16778649759),(1642,136904097587413),(1644,186923084324932),(1645,120411020517574),(1646,869278299288141848),(1647,117660630098006),(1648,127008761258182),(1649,16711868569),(1650,3088737),(1651,12752183335),(1652,1035950524204638342),(1653,139105000005852),(1654,1711436585126035539),(1655,9335097462318624678057),(1657,1044961021591658672),(1658,1950087779065298964),(1659,1950149351917895700),(1662,131404995559591),(1665,69521204589670402100879494),(1666,15637946545),(1667,15504023750),(1668,990912328840544404),(1669,1044961022799421613),(1670,2072769),(1673,1071962826938441894),(1675,37480722203628425615786021),(1676,11363649242107862130708),(1677,2040009),(1681,15200585535083281694728),(1683,12544240884268099248148),(1684,1126026915805282482),(1685,169328482099220),(1686,990910679573217413),(1687,12953510054),(1688,1121513969188143256),(1689,1531270607113789465),(1690,16711753881),(1695,14899724463),(1696,1261030437329993745),(1699,8117540287063193264261),(1700,1044962122311262409),(1701,118211795476633),(1702,1387155418031472669),(1703,7933005263191407755400),(1705,139104060407987),(1710,8449599694788474871961),(1711,119857371906203),(1712,8449581680390569533588),(1713,13893091487),(1714,16979976351),(1716,118761685926095),(1718,972894631594926228),(1719,16711852185),(1720,1040450275608510671),(1721,16778797231),(1722,14899863742),(1723,9187455922190305001496),(1725,954848886466486293),(1726,14161526967),(1727,2039977),(1729,1139528917520195737),(1730,8560262141533687939208),(1731,8560158537849188327559),(1732,206716306792489),(1733,70126220906298579530875015),(1734,12282282131),(1735,206716307021865),(1737,131404391702703),(1738,1071986467646464175),(1740,16980041885),(1741,14027448510),(1742,8781695141207319584934),(1743,62871706577752443885592712),(1744,122060489294039),(1745,105565197295772),(1746,68916741616796748334964884),(1747,70126147096801536703266948),(1748,972888031169290375),(1756,136904567349401),(1757,1139547058119573532),(1758,14610298740171107565634),(1760,1116978477548675157),(1763,117110136324243),(1765,905311496300560519),(1768,990909029500002437),(1770,107598235323386772274356229),(1771,1135013221117165622),(1773,107598235323386772274618404),(1776,106115154436265),(1777,11437445230550093045801),(1781,116010624778388),(1782,139102650622015),(1784,12751593567),(1786,1531292598621872148),(1787,106115154387104),(1789,1130524467044843668),(1790,8449599694789079015572),(1796,124825428261900238379884582),(1800,1035941177416278183),(1803,972894628239057043),(1806,1387137825308483604),(1811,2150190453584401461496005454520324),(1814,108203325431501441642864647),(1816,1842020080779730948),(1821,968384432145899668),(1822,1139510765578272796),(1823,100617260728486),(1825,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c45682350ee1 0x2d842448c2c846b 0x178c11a81eb03da 0x122663d8986846b) (w 0x2ea211ac2351049 0x181c244823517c6 0x261c00084d509e6 0x5da11acc4b10c6)) (q (w 0x2114459822910d6 0x6646a48c7b0ca2 0x17b44be85a1142a 0x8d446c8c431892) (w 0x8d64c380010bc6 0x1a7411a4607966a 0x22b6594897490d7 0x8d4303897d0bd2))) (q (q (w 0x34d44314b6191b2 0x30fe1e389cc97c7 0x49411d801908cd 0x1d643ad8739148e) (w 0x4b41058a370616 0x22b2233c4bf05ce 0x23cc46c823503be 0x1ce458b823a915b)) (q (w 0x22140da8a830eb2 0x38220dac0cb01ca 0xcc61e083bb0662 0x8ec2338019098d) (w 0x1d6452787390662 0x6d451b830b0ea6 0x260c08f8ba910c6 0x82c18b8b61127e)))) (q (q (q (w 0x23cc173812d11b2 0x6d609288ad097e 0x6d4198c60712f9 0x119e2a98c28836b) (w 0x2482263c1db1979 0xadc26382910c22 0x2542263c3691306 0x119c4d88a810a36)) (q (w 0x1340ed82911242 0x260c263823d046e 0x218c46c820b16c2 0x16740da8235023e) (w 0x1f24399833112ea 0x32c07b8ae2847b 0x131e03b8b9e88cf 0x181e6d2814b05ee))) (q (q (w 0x8f41cf89510a36 0x24fc0928ba90dce 0x1f246ea8235062e 0xcc42ce8b6111b2) (w 0x218c4ba879b08ce 0x8f625f81b5023e 0x1f1c0368615116d 0x146c26a80fb01da)) (q (w 0x25441f3851b0c0e 0x8f44cc8e09154a 0x6d411a811f10c6 0xcc446c820b025a) (w 0x2ca411a41b596c2 0x47c5f141b5836a 0x25c43eb423d846a 0x2ca44ba859d16de))))) (q (q (q (q (w 0x12fc49f823d12a2 0x2364198820b16c2 0x6d42b98577046a 0x154c5408c58836b) (w 0x34d43cc8951110a 0x242c594897511b2 0x8f64908235036a 0xd9a198cd1b12a1)) (q (w 0x8d426a84f3047a 0x221407b86ac847b 0x254428f8a810aa6 0x2cd44ba861512fa) (w 0x13cc594869d0d3e 0x242c13888d909aa 0x1752138c235036a 0xa042ee43678ca2))) (q (q (w 0x1a3435b81770966 0x358c36786cb0afe 0x15fc36642818722 0xa9c115439f8d6a) (w 0xb6c5d242a799fa 0xa9c19482f904da 0x28cc0d683b9107e 0x6b625988d903be)) (q (w 0xf442db82a718dd 0x12cc0d689750c76 0xa0432c839f02ee 0x18541c88d6306ce) (w 0x218c61781191146 0x6d44858b61097e 0x8d411e82710602 0x1c9a0d6c2351a6a)))) (q (q (q (w 0x153c4cc8a4f1316 0x29e454087c90a8e 0x1804304897d12ea 0x9c40d6895110d6) (w 0x236411a84bf127e 0x6b46bf8234835b 0x28c6bf8488835b 0x2ea2051c1ad12be)) (q (w 0x2120dac041064e 0xe840da87c70b3e 0x6b44af8851120e 0x5240de81c70296) (w 0x312465c882c836b 0xee42a2806d12a2 0x2e845b189bf0f8e 0x15e40da869305ee))) (q (q (w 0x71c0de883f1146 0x257c0a4814b032e 0x2ea20dac8d9035a 0x11c15a423585e6) (w 0x8f62fc82250bbe 0x1e04704820b04b5 0x8f212dc3ef0846 0xe8412d897d0556)) (q (w 0x8d40ff8b3b0746 0x312418084f30f8e 0x20fc02e8cb90286 0x145c4a888d9038e) (w 0x15e40d6895f036a 0x2ea211ac1bd1146 0x2e6a0fac1f50636 0x2cec18a83a10caa)))))) (q (q (q (q (q (w 0x19e20fac1bd03ea 0x12ec68485b30b6a 0xe8c22a844f0a76 0xc540ff833702d6) (w 0x8d426682f70dd6 0x15e412d897d03ea 0x20fc65c88a300ba 0x236418081c7037a)) (q (w 0x6d428b8c4912a2 0x309c05181ad12be 0x6d66b789868147 0x28e0d6895f0146) (w 0x1f1c29c82f71a51 0x16840fd8b031a12 0x25aa0fac4cb07aa 0xac6b0423598a6))) (q (q (w 0x101c0bb87c70996 0x131c21e8439095e 0xf5450e85170b3e 0x2bdc17f423d91ca) (w 0x228c003857f1616 0x132c08c81fd1a52 0x1944520817703ea 0x16846a48a151a0e)) (q (w 0x218c47289a1143a 0x25f40d6895f047a 0x310c62488d90bda 0x25f42d082350bc6) (w 0x23646218c490bda 0x8d608f890a83eb 0x10d20a4c0ff0291 0x2e4c263423d903a)))) (q (q (q (w 0x96e07f814b0e46 0x32240428537104d 0x288459084c9004e 0x71c0e180a312d6) (w 0x9e07f814b0292 0x96c0138c7b0369 0x17445ca814a804f 0x9e12d802701fe)) (q (w 0x9c28c86d7130d 0x28c0e18c26810b 0x25ac07f80851242 0x1dc2013c0270a1a) (w 0x9c2f18a2703a2 0x7c430c88b6810b 0x3b43e384050102 0x257c0d6896b0a22))) (q (q (w 0x25aa051c0fb004e 0x9c4af81ad1c76 0x186457082548293 0x25ac57889870102) (w 0x28c013895f035a 0x309c63d40a38292 0x2cec1d08c788293 0x6d65e2814918f6)) (q (w 0x70c389857d1abd 0x1bac0f48c7b037a 0x6d40f787c709a2 0x9c4af81ad12d6) (w 0x2dc55341b58292 0x7c438989750ae2 0x2cea0e8c1d703d2 0x22142a981d114f6))))) (q (q (q (q (w 0x71c0e182dd1972 0x1ac0a2819718f6 0x9c4af8085036a 0x2c420dac0a312a2) (w 0x6d44c381e98c2e 0x9c4af81ad12d6 0x6b40f4896a836b 0x27f20f4c02712be)) (q (w 0x1f8c5d7825b8ae2 0x74412a824b0c1a 0x31ec0e382dd1972 0x32c0d6896b0aa6) (w 0x1f1c5ca80f7110a 0x6d40a080fb01da 0x65c0f48987010a 0x9c4af80a312a2))) (q (q (w 0x13042618a84810b 0x144c0a489868147 0x3b45ca8085029a 0x257c0d6896b036a) (w 0x28c26f4085804e 0x14446d440a389ca 0x6d601287c681ef 0x5240e8cce3130d)) (q (w 0x9c4af81ad12d6 0x13440da8dea8293 0x25aa0dac501104e 0x9c4af81ad03a2) (w 0x29920f4cc7b03a3 0x181c4be88bf056e 0x16640bb8cb91166 0x6d42b8857d0b02)))) (q (q (q (w 0x71c0cb814b009a 0x25ac0e188850aa6 0x1efc402873d035a 0x375c0fa86991006) (w 0x5240f4808511b2 0x6d60e8802712be 0x15c42028cb90b31 0x119c25e85010a06)) (q (w 0x154c0e3819718ca 0x6b44b581c3110a 0x200c3df87fd13d2 0x7a404281f50d32) (w 0x744013895f0292 0x1a4c5c241b5836a 0xf9c2b885070e26 0x2ac43df84230b32))) (q (q (w 0x32e402e86991006 0x6d4288814112a2 0x65c46c81ad12d6 0x71c41f808503ea) (w 0x70c442855303a2 0x5240f4802712be 0x14941ed8648804f 0x1a2c389850102ee)) (q (w 0x30dc27a839f0d12 0x2f520a4c8a318fe 0x1b540d641b599fa 0x7a62c3813c83a3) (w 0x9c6146847f0c95 0x2d740f4877d0791 0x317a140c11d1766 0xf74278428d87d2))))))) (q (q (q (q (q (q (w 0x14cc4cb88dc8557 0x9453442f78d2e 0x253217fc68f1b4e 0x148436843678aa2) (w 0xfa62fc884487bb 0x10d61368aad1529 0x113e28385d70da1 0x1734326820307b9)) (q (w 0x1a340da43dd8b8e 0x256c69785070a02 0xc8a0dac37f1afa 0x23ca0d4cde10352) (w 0xbdc47886d3136a 0x119e020822e85ef 0x25a223fc49b1149 0x1cf433244899afe))) (q (q (w 0xbda102c2050ece 0x8fc45f449b8e56 0xfe417b423f8a82 0x130e38a82f68983) (w 0x131e68686d312d5 0x39417389c30611 0x1a64612896e8a27 0x14ce2638c9a8a33)) (q (w 0x161e00886d312bd 0x2142d9c11f10c5 0xd2c2ff40858022 0x44042890b05e6) (w 0x4401385b2810b 0x16d438b890a8b6b 0x31b2042c011010a 0x69c5bf45b581e6)))) (q (q (q (w 0x175608f896a8ba3 0x228a1c0c38107f1 0x218c1c083f9822e 0x45c4314381804e) (w 0xe061c08dd68baf 0xa022eec4730add 0xa062d685ab08d2 0x9c61b8c030291)) (q (w 0x13cc11681170d2e 0x375c46c802710c6 0x9c43185d50702 0x17e468541499bae) (w 0x154c4af43818b42 0x17562c08bdc8b5b 0x2252300c86705ed 0xb9449a46079a6a))) (q (q (w 0x21d45c782f712b6 0x6b428d84bf0f32 0x26e434b8a3b003a 0x1aac326840e8c23) (w 0x2cd41698949056e 0x24d443a8b29128e 0x740d681371aee 0x26e434b8a3b097e)) (q (w 0x181a332c2e70a36 0xb7437786078256 0x1a5c51d82f70cca 0x28ec0de86068ccb) (w 0x181e332872b0d2e 0x146c303861111f5 0x8b4464451b8d3e 0x147c2798d7f1652))))) (q (q (q (q (w 0x6b44af460790a6 0x30fc5c5461192d6 0x2b0a332c2e71a32 0x10c45308a3f0552) (w 0x278c1d2833311be 0x23fa199c61505ba 0xdfc57a8899022e 0x281428783a5070a)) (q (w 0x193420788fc8863 0x1b2c4aa832312ae 0x103e4658b29166a 0x2d7c466866512c1) (w 0x1d6c52384df1bea 0x1bae2a880df1a56 0x320446082931be9 0x2cd419186eb11fe))) (q (q (w 0x184420780df1652 0xde41a18339066a 0xccc21882b70e4a 0xa4e502850f14de) (w 0xce617387d91bc5 0x126a0aec68502b9 0x1d540d142938526 0x305c3bc43439356)) (q (w 0x45c08f8895128a 0x26c6338aba86f3 0x251444a8c17070a 0x1d6c08f81170de2) (w 0x21d406b85571356 0x174c47d82e706f2 0x254204dc49b0526 0xa4c04d83799a1a)))) (q (q (q (w 0x26c59488588137 0x26f450242938a36 0x1bda207c8530d2e 0xb9c33280e7139a) (w 0x212c199884718c6 0x214c149840f0ba6 0x26e24d851b0136 0xa4e46481df1721)) (q (w 0x2bf2154c2a9045d 0x1c3c14043338372 0xa4c3ac875b16b2 0x77c089833310ea) (w 0x1a744a385e30b3a 0x2cd44a289491652 0x248c0cb84d51772 0x20ca140cd7f1192))) (q (q (w 0x35043328ac111d2 0x2d64387894911de 0xa4c3ac875b166a 0x23241808b29128e) (w 0x250c06f86b91afe 0x57468c42938502 0x1c244a38a3113d2 0x7144198d411652)) (q (w 0x250c06f829310ea 0x26c6bf88c90502 0x218a04dcd1b06f2 0x26c5d3415d8022) (w 0x47c47d409b8a36 0x146c68d8ba7171e 0x3042140c09b05ee 0x181a149cb2909f6)))))) (q (q (q (q (q (w 0x1a5c4a28a171772 0x26c17b82811a36 0x5a450c409b8a36 0x36820b4c6b50afa) (w 0x100421942818afa 0xde638b8b9c8667 0x10060c8849f0319 0x2e92207c47b0c95)) (q (w 0x110c17b443185b2 0x11ee02083268887 0xbda24fc37f0749 0xb4422345d3891a) (w 0x12b43bd863485a3 0x2140a4446388c6 0x218a042c96b0c22 0x155c43b4149804e))) (q (q (w 0x2e3c17b44ad8aa2 0x1bae3b485068c0f 0x220238ac4691765 0x196c21a471781b6) (w 0x196e06f8df4886b 0x15c42bc89d11119 0x1cae5ac8a448e47 0x245c4898a771221)) (q (w 0x1dee602875a8ed3 0x1d645ac85510c55 0x21ea315c75b148e 0x25d23e4c87514ee) (w 0x8b417b47d994ee 0x22bc3408a32845b 0x1da63b4884c8fc7 0x226c44a8a771085)))) (q (q (q (w 0x1d6c2718a9e904f 0x394522830f16b2 0x26da271c55d03be 0x77c3f1482d8daa) (w 0x177a3f1c3bf0bea 0x6b2204c6530812 0x1d0a329c01d1bea 0x24743d28731040a)) (q (w 0x17d40ef8ab70c56 0x740e8420585ce 0x20ce20b809a83a3 0x1bf617381df0df9) (w 0x2146264850b09d1 0xaaa433c6f31355 0x812155c00916aa 0x162c3f1812d10be))) (q (q (w 0x8162a884bf062e 0x21ae51a80b70f05 0x232a33ec4cb0cf9 0x254a43ac8c9077e) (w 0x2a5a43bc9450fc6 0x241da48818e72 0x22b636a88d8914b 0x2542452c00d1149)) (q (w 0x2542287c6110a1e 0x1a1a287c50f0a2a 0x36c02a8af90eaa 0x28c409c8d1880ab) (w 0x17c1738afb0e6a 0x1a1e04d89108273 0x2d1a3aac4d10a01 0x45c44448af9672))))) (q (q (q (q (w 0x22de4ca82f71472 0x22241c281bf0749 0x1b544618d05022e 0xd5c41588b711b2) (w 0x1e943d086f30f0e 0x233c1df85e309ca 0x20ae30a88c90c12 0xdfc45bca230d95)) (q (w 0xbdc433886891bb 0xb9417984190fba 0x1934191865914fe 0x23442ce809b11ba) (w 0x2b7a433cb3506fe 0x23a42a880df15b6 0xa4c465887505ee 0x65c43388cd1772))) (q (q (w 0xdfc68683a511b2 0x233c04d86150bc6 0xbda149cd050c12 0x37c0ac834d869a) (w 0x236409b85511056 0x1a745dc88cb1a1a 0x20ae08f88cc82b3 0x2ca446785e710cd)) (q (w 0x2cd4468882b1182 0x1c9a415c8cd0136 0x2d642bb8573138a 0x1e6c3d087a7149e) (w 0x179c43a83670aa2 0x236446588cf0b3a 0x211c6868d6f1652 0x234446288cd1056)))) (q (q (q (w 0xd9e04d8417166a 0x211c14981591181 0x5661b38ce30d3a 0x1562149cb1d0ddd) (w 0xd9e0ac88d71a1a 0x367a2acccbb0145 0x30c2415c1c505c2 0xff42c1484781be)) (q (w 0x160e3018d9c87fb 0x201a05fc4b7017d 0xbda403c51707aa 0xd9c46141038206) (w 0x365436543678dae 0x9ac1f148678cb2 0x1afa135c6af0d96 0xe746a6896f04ae))) (q (q (w 0x1bcc38f8a4f16b2 0x1e943cd87a10ee6 0x178c30488cf1a4e 0x2cd4468836911be) (w 0x117c61c88c90d72 0xbdc07281ab0a8a 0x1abc2398867091a 0x32544658011119a)) (q (w 0x18fc4d2856b10d2 0xd9c46b81591186 0x25bc0ab8bf884af 0x1c7c5ac887102ea) (w 0x349c3d287a10de6 0x233c2f380e50356 0x22242cc84a51652 0x95c5de8bd70ae2)))))))) (q (q (q (q (q (q (q (w 0x219c24682f70c5a 0x15ac23988690356 0x18fc46589a50a8a 0x2344462845f192a) (w 0x232435786b9166a 0x235c0ac88c31872 0x95e00888cd06ce 0x1ddc3d282e50325)) (q (w 0x232446785a31a4e 0x335446580e50a8a 0x158c4348b351872 0x44466857d16a6) (w 0xbdc594836711ae 0x29d45de82b1091a 0x233464787cf0afa 0x95c1b388d70022))) (q (q (w 0x235c0ac88c3115a 0x1614294415986ce 0x95e4c682f68327 0xbda158c391073d) (w 0xcfc17b4315862a 0xd2e1a582f6867f 0x41a07fc0ff05ed 0xc0408541078602)) (q (w 0x3b607682f68217 0xbda079c0f305ed 0x41417b40fb81f6 0x7be0f782f6820b) (w 0xd7a179c2f305ed 0xc4417b435f8602 0xbd617a82f68623 0xbda0f8c1f105ed)))) (q (q (q (w 0xc040fe41f783ee 0x806180820083fb 0xbda1b0c30106c1 0xd6c17b43138626) (w 0xd9e4df82f686b7 0xbda1a2c34505ed 0x2d8c17b448d950e 0x14ae29582f68a53)) (q (w 0xd922b5cb7b05ed 0x311417b43658602 0xd661ac82f68d7f 0xbda3e7ca3905ed) (w 0x13ec17b48699676 0x21c64d482f689f7 0xbda43acd5d05ed 0x371c17b4889979a))) (q (q (w 0x23061808da6915b 0x422086c10d05ed 0xc046d141098602 0x128625082f69187) (w 0xbda2a5c54b05ed 0xc0454c46478c8e 0x115e1808456918b 0xbda150c3010541)) (q (w 0xd1c17b46ad8d5a 0x7ee0fd82f6868f 0xbda1f1c30107c5 0xc043b5432b8656) (w 0x23261808ad08ed7 0xbda0ffc1ff05ed 0x2b2c17b48cb972e 0xdee1bd82f6919f))))) (q (q (q (q (w 0xbda468c301185d 0xc0460646498c92 0x1896180862491b3 0xbda013c02705ed) (w 0xc0417f48e9978a 0x23c66f582f685ff 0xbda1bcc37905ed 0x21417b41498292)) (q (w 0x16d62da82f6810b 0xbda1c0c38105ed 0xc0440342f794e2 0x9ae180826a900f) (w 0xc06270868515b1 0x512270ca2912b9 0x1d1a0adc3a502b6 0x1c14098837106e6))) (q (q (w 0x68a001c0030dce 0x11c42df413180b6 0x9e20d1c63b0cf2 0x2ca44b0427981b6) (w 0x22641968b191a32 0xdce1738137022e 0x176e2ed8b1f08a1 0x1c1635b82f50d29)) (q (w 0xd8c59783a30569 0x31844a7426784ce 0xe8e261891e86c7 0x23ce29b847310e5) (w 0x2d32483cd471591 0x2f9a3e6cc3d0f9a 0x313a49ac4c90a12 0x1a0c5f2494d8022)))) (q (q (q (w 0x1fec3b38a4f063a 0x10145e44971900a 0x265e0e3849a931b 0x1b224d0ca1f1691) (w 0x21524d4c6b50afa 0x25524dac11719c6 0x172c3bc49b79652 0x740d645cb912e)) (q (w 0x25c61058970835b 0x293c1b48ab50465 0xc524b8c7fb12e2 0x1b4c0d649b98196) (w 0x178c422897a937f 0x220a4e1c97f01ba 0x196c5cc88610592 0x1ea44b989e906f2))) (q (q (w 0x154425f89890f4e 0x25fc06e85e3035a 0xfa44bd40dd9386 0x22d43d184c08593) (w 0xb844bd887f1106 0x1e843c38a35107a 0x6b42a884bf156e 0x37446b85f5077e)) (q (w 0x3762bc82c912e6 0x21842ad865b0699 0x1e6444142c9835a 0x32c16486ad01ca) (w 0x26243d489e91bea 0x6b425f857901ba 0x256a06ec9bf1212 0xde649e82c985f6)))))) (q (q (q (q (q (w 0x1e1421183eb0145 0x1ee43dd85ef13d2 0x15c4113859912f6 0x235c02e81b51a5e) (w 0x20f425581970066 0x220c2a980e5038e 0x87469741b58386 0x10469741b5836a)) (q (w 0x13540b8810b028a 0x17d405b41458016 0x5143a088828d5b 0xd920a2c379036a) (w 0x127a0dacb47171a 0x6d63a081b504fe 0x6a44f48d2712e5 0x19442cc822b0f72))) (q (q (w 0x1a340ea86cb0ae2 0x9841d08323064e 0x20f42558197000a 0x220c2a980e5038e) (w 0x25945a3427f8386 0x5140da827f06ea 0x28c44f488d2828b 0x24240a28968836b)) (q (w 0x2a2a06ec97f01ba 0x1b8437d41458302 0x1d14126427f811e 0x33b426f437984aa) (w 0x1d6c3798a471032 0x18ec30585b68e8b 0x1b46a7481987a2 0x22d63058aa290ff)))) (q (q (q (w 0x2a32271c3bf09c5 0x2ca44b448d396b2 0x251451d8a0492cb 0x1a7c4b449c392d2) (w 0x26941ad829493c7 0xc5401480b8942f 0x28d4172883703fe 0x1f443b38ab1063a)) (q (w 0x18bc335896f0fa6 0x1ffc15282af142e 0x25042e98b330cb2 0x82c1b7834f068e) (w 0x23342f7817f11fe 0x1a7448a8b3512c6 0x7fe5948961077e 0x2ac40e08a35106d))) (q (q (w 0x29e407287d110f2 0xefc0ff852b10ee 0x5040a18b2912c2 0x4dc4f18c691802) (w 0x25ac4e185ef082e 0x2cd44b18489119a 0x50e4b58d0d12d2 0x15c41a583a10a95)) (q (w 0x75c2cc80cb062a 0x2dc3de8d2714f2 0x1e0c3c389e91322 0x17bc25583bf16e6) (w 0x258c594809b12c2 0x254c2568197166a 0x70c0e38d6f106e 0x337c4b48489119a))))) (q (q (q (q (w 0x174a0a1c1430383 0x28d43c1899114f2 0x178c4b08c69077e 0x2ca46b289c30d3e) (w 0x2cd44b181370d3a 0x20dc24488cd12d2 0x25ac0a188990376 0x366443c41438382)) (q (w 0x25843f180e50377 0x297433841c19652 0x22043ac41ff8ffe 0x82c1a78b490732) (w 0x1a7c0e08c68854b 0x25944b082a511fe 0x2cd44b181371386 0x321424488cd12d2))) (q (q (w 0x7042f789c28383 0x23344b48b3512c6 0x75c4dc41c18912 0xa964f480b71a4e) (w 0x259c2a9854d0e91 0x1a141778127156e 0x1d9c39e8a47063a 0x18bc4b787d30fa2)) (q (w 0x22641b48b33142e 0x334c10587ff14ea 0x14ac2e988ff0cb2 0x2ca42f789610d5e) (w 0x35bc69a8953128a 0x2cd44b1813712d6 0x25a40e08489119a 0x50c24d41c18daa)))) (q (q (q (w 0x1a7a0a1c1c1122a 0xabe4b4813718d2 0x32ac53c83bf0e55 0x3434594896b12c2) (w 0x26c4668b3512c6 0x24542448143055e 0xb4a0a1c9690382 0x21e40e089150d46)) (q (w 0x70629981438286 0xa7614e829f0675 0x283454680cd0e29 0x16742f28ad90b56) (w 0x2c642f8429f85ce 0xc8c260841905ca 0xdfc46688570cb2 0xdfc1d28197116e))) (q (q (w 0x35fc34e8d0512c2 0x1544e642af9652 0x82c17383730272 0x233415788ff05ee) (w 0x2ca44b189611afe 0x14cc4b48b350136 0x15648a81c110ae 0x206a09cc0f909a5)) (q (w 0xabe2cf8ac50a2e 0x2292177c60b100d 0xabc17bc473095e 0xbbe177859f0996) (w 0x10e423a84911149 0x145c1ea861313e6 0x167c56284cb0d1e 0x21d2177c2ef055e))))))) (q (q (q (q (q (q (w 0x132c15782ef05ee 0x17f46c542af8b3e 0x10cc03683b285df 0x2043b542f7887a) (w 0xecc49e83b70872 0xf5c1ea85290b3e 0xd1e3058517055e 0xdce30585170d35)) (q (w 0x22840e68d2f18b5 0xe644d88ca48733 0xdcc4c38143029a 0x10e42af84050092) (w 0x4e41a3806d001a 0x12bc25c83ad08e6 0xabc1eb860b05ee 0xd1e1ea859f0a2e))) (q (q (w 0x342af83d918f5 0xf5c17b84af08e6 0x12415783ad0b3e 0x145c036860b0872) (w 0x242a1b9c34707aa 0x7d455c89711a5e 0x5643698c7b12fa 0x157c024837307ce)) (q (w 0x3417784390a6e 0x12bc1d6847300da 0x167c1eb860b05ee 0xf5428b82af068e) (w 0x15bc04082a083eb 0xecc22c83b70872 0x182c17b847303ea 0x14a409c83ad07ae)))) (q (q (q (w 0xf542cf8517055e 0x114431c8a9a8273 0x198c36441f58ade 0xabe51288608543) (w 0x27c4121860f064a 0x25a2121c1390542 0x182c12182a18d36 0xbbe3898c7a8487)) (q (w 0x141412183d501d2 0x8c0838083018e 0x14dc2af85391ac2 0x12e425781f50996) (w 0xf5421c843308e6 0x34a2041c60b0272 0x132c29c8d6114ae 0x2874472856f018f))) (q (q (w 0x13cc0088bb1082a 0xdd40d442438106 0x7d20d4c3d501d2 0x182c1ea89ff16d2) (w 0xb740fe42f7909e 0x150445f84310056 0xa042b743478c16 0x2b5c17b8c7b068e)) (q (w 0x3582121c2430a66 0xf5403c802305fe 0x28141a38ca485ff 0xbdc29b856f15ae) (w 0xbdc58a860f130e 0x239420a42f78486 0x2ec420a43478896 0xdd617b808306e7))))) (q (q (q (q (w 0xdd41ff80c703e9 0xbdc04183470c16 0xbdc12189690022 0x28747218372818f) (w 0xbdc04183d5018e 0x20642b7408394de 0x23646b08b4b0d1e 0x4e41ea80830c4a)) (q (w 0x133450181068107 0x20c27484f10d1e 0x20e305813907aa 0x20640378d850019) (w 0x1a3c26588c1076a 0xf542748b0101e2 0x1e5a063c0830c16 0x229446083b5095e))) (q (q (w 0x3c630583d5099a 0x90e00684af0665 0x1584078817b1ac1 0x5ee04180c70ace) (w 0x15840bd82ff1169 0x182c1ea8083018e 0x90c0fd84528107 0x358433e868f114a)) (q (w 0x232c30581031412 0x13a2063c3d50106 0x113422983b503ea 0xf5404188cb0c16) (w 0x12cc40a4103818e 0x1a3c438417b8486 0x5ec08141fb83f6 0x182c04181fb07aa)))) (q (q (q (w 0x4e415782a08207 0x90e369890a82f7 0x5ec299803b023e 0x1a445b48139133e) (w 0x232c30581fb0a02 0xf5404184e90a6e 0x182c34d81030996 0x65c0c7814e8077)) (q (w 0x16fc0fb82ee82f7 0x247a0c7c6c90cc6 0x1b542bc86cd17b6 0x350438887c30b32) (w 0x21844c3883d02f6 0xfc0c782a11176 0x140434d803b0872 0x32c5b480c70272))) (q (q (w 0x14ec29b85451ac2 0x128c26584e90a72 0x40c22c88150972 0x182c04188cb03f6) (w 0xc4434a403b87aa 0x13a429c803b14d2 0x20c08184cb1ac2 0xe7a01dc60b07aa)) (q (w 0x46408f88a317b2 0x1b4c63d886302ee 0x12bc28481390a66 0x14ca041c03b0966) (w 0x142404180c78022 0x2bb443140838076 0x15a42af81f48207 0x133426588a482f7)))))) (q (q (q (q (q (w 0x7d616e88be831f 0x16ca0fbca430d95 0x4e609c80110da6 0x271c337849d02f5) (w 0xf5431c8c9501c6 0x4e4299417b8c16 0x3c209cc03b0a12 0x1c4c1b040f18996)) (q (w 0x5dc0fdc5610a6e 0x182c0fa88f70da6 0x33bc16e83d501d2 0x31a150c0830c16) (w 0x31e63d803b0a12 0x195c22842a18542 0x1a2452181fb0d96 0x29a42df863d0486))) (q (q (w 0x182c1ea85411c86 0x125c3c942ef8272 0x10dc1a381fb0012 0xf540fe8005004a) (w 0xec04185090c16 0xa8a150c2a105de 0x20c30582a10c7a 0xa86041817b05de)) (q (w 0xa8447f80110485 0xa8601d81390a12 0x5ec150860718f5 0x5ec12142a18106) (w 0x4e4150817b8106 0x4e609c817a8487 0x32720bdc4f50019 0x16fa150cce90cae)))) (q (q (q (w 0x182c1ea863d0546 0x1c040fe42a38106 0xbbe09c82a31486 0x29a2150c2a10829) (w 0x290c30582ef0162 0x10da177c1390546 0xac0118a690542 0x182c1ea82ef000a)) (q (w 0x290c041803b0a12 0x10d2011c1390546 0x182c15180230b42 0x8e01d84e70272) (w 0x10dc674849911a9 0x18f44d38005004a 0x2064345818f01e2 0x24946fe8a690b6e))) (q (q (w 0x142430583d50046 0x4e412180830076 0x8c30380c68047 0x47c4de40238272) (w 0x135420b882c8107 0xc8a063c03b0046 0x1b54078c91f06f6 0xec28a802305e6)) (q (w 0x90e08f89688273 0x25a409c80831211 0xec28a80230a12 0x25a4593841709aa) (w 0xec28485150046 0x4e600889688107 0xec28485150046 0x1b2c29b8baa8543))))) (q (q (q (q (w 0x1b5448f82f10e26 0x29a42df86890c7a 0x261c30583d50a82 0xec28a80230542) (w 0x23cc0ea8a248547 0x16dc33c88f70d12 0xa8c1ea863d04fa 0x105c4de850912d2)) (q (w 0xec28a802309aa 0x12141c5427d8c16 0x7d445f88d705c2 0x220c2b781a701ae) (w 0x195c35588f683eb 0x7ec0fa856710e6 0x105c4de860b04fa 0x8c150808309aa))) (q (q (w 0xa8c0eb803b0a2a 0x105c1508987105a 0xec28a802309aa 0x249440c818e83eb) (w 0x63e0fa83d51bfa 0x8c4b480c7164d 0x31e01d85090a2a 0x105c4de88251449)) (q (w 0x8c284896909aa 0xf54074803b0a2a 0x1c4a041c0831192 0x12bc4d3843719d2) (w 0x7e40128925031e 0x31c04180050056 0xec284860b07aa 0x1964153402b83ea)))) (q (q (q (w 0x242417886cb1c7e 0x1b2a041c969023e 0x26f4041866305e2 0x287428484d5082e) (w 0x16fc31e86910d12 0xf54305802b14d2 0x20b4011803b0a2a 0x390c4c384d5082e)) (q (w 0xac01d85150046 0x31c51281a907aa 0x25a426a8417137a 0xec28a80230a12) (w 0x7a408e874e8057 0x184011892a8077 0xde01b86e88047 0x16e41dc81d70601))) (q (q (w 0x107a030c0df0b6e 0x2a2a041c3bb0952 0x118450d40398072 0x219c1f840c789ca) (w 0x24b2074c4b30c7e 0x231442a41a98df6 0x1ba456341f59af6 0x179c46987a083f3)) (q (w 0x25ba0fdcd27077e 0x5401b427d8bce 0x23f200ac425083e 0x16b444240378e16) (w 0x2740dd42a1895a 0x18544a2805f12c2 0x50c42b8609045a 0x273454141bb8d2e))))))))) (q (q (q (q (q (q (q (q (w 0xa8c0dd88fe8547 0x17c0d8838b01b6 0x8c46558615128a 0x215c3048961045a) (w 0x2cd44b186970286 0x36c029838a8377 0x6ee0dd869c80a7 0x6ec151cd7f02b1)) (q (w 0xf421041bb80aa 0xa9e0da87fc807b 0x32a2177c4c70285 0x9540ac42f78086) (w 0xc0647486ca85ff 0x562188c2dd02b1 0x50424d433383e2 0x1b4c2618026868f))) (q (q (w 0x1834592825486c3 0x21aa086c10d03e2 0x1c4a12ac5f5077e 0x99c0a643738696) (w 0x304c50c847f0086 0x1964365868b1782 0xbc426184c1089a 0x222467185d50696)) (q (w 0xcfc1a6858502d6 0x23821bac3730afa 0x52c012807711e2 0x16041ba80fb000a) (w 0x94180437586e6 0xd2c17880fb0296 0xdee26083750cbe 0x11345da868b0d95)))) (q (q (q (w 0x17540b5888906f6 0xcfc1a685850afa 0xdd432f834b05e2 0xd2c3898ce30982) (w 0x32644c9853486eb 0xb041e083eb1382 0x17411c8b730846 0x28540ac897b0416)) (q (w 0x1e1435e8973021a 0x1eec39e8811054a 0x16643e187b90f6e 0x178c47484ab03ae) (w 0x265c58f8141107a 0x1a9436187250936 0x25fc09b81d30d1a 0x66c22f85710aae))) (q (q (w 0x5061478c790066 0x7bc4b9825502b1 0x1a34474856b03ae 0x3ec4cb8c79107a) (w 0x5ac4448141127a 0x16142be85d51142 0x143451d895d06e6 0x220c178855706ea)) (q (w 0xd2c19f84c1004e 0x181c48484c3069a 0x5061b082ef19c6 0x29d2032c1c700c9) (w 0x1b4c4ae42398baa 0x19dc6cd84ba854b 0x265c3928659163e 0x1bbc60c42c18bc6))))) (q (q (q (q (w 0x1304167814105df 0xb0426043619212 0x5041b0800105e2 0x1302160c33f0696) (w 0x192c2164375859e 0x196463c8b330d6a 0x1bbc1bdcb291a7e 0x130c0a084f306ea)) (q (w 0xd2c16082f10982 0xd8669a83608583 0x196469f88490b11 0x1bbc0a084f30982) (w 0xd2c17885e311ee 0xb041b080010e4a 0xa92160c33f0282 0x19dc6cd84bb031e))) (q (q (w 0x265c32c83cb163e 0x9c1a584c105e2 0x1c9434e82c10986 0xd9c152418f867e) (w 0x162425d853d085e 0xa965998d9b1796 0x19d432585b10601 0x34fc1bd8b33054a)) (q (w 0x130417889970cb2 0x9c1a5814109e6 0x1bbc0c782c10986 0x9e303833f0e4a) (w 0x126a0c7c1bd1b51 0x4ac152c8a1037a 0x181c28d82c19212 0x2180c141082e)))) (q (q (q (w 0x5640a083010bda 0xd862c38a0e8603 0x3fc0a0851b0602 0x292a180c417004e) (w 0x20401386190626 0x3fc1b043018602 0x1a7a07fc141004e 0x9c07f8313868e)) (q (w 0xd1e189802681ff 0x24ac03581f11495 0x1ed400085e30632 0x3b407d8141129e) (w 0x3fc18085c1004e 0xb7408640ed868e 0x17ac2f3815912e6 0x3ee07683470bde))) (q (q (w 0x15e407d80010549 0x194c3cd89991312 0x3fc25f80270196 0x3b607683470282) (w 0x56207dc9bf0281 0xbbc484406b80d6 0x3ec4bd88450e5a 0x3b60a080ed0bc6)) (q (w 0x3b400086070581 0x9c18980ff0282 0x37dc0e387888003 0x15e40cd890309ba) (w 0xb74377889d0256 0x25b41df87a302b2 0x157420b8b351652 0x9e00080e5097e)))))) (q (q (q (q (q (w 0x240a076c61702b1 0x2ca43a0896d040a 0x21f40e186c502b2 0x2cd44bb8001004e) (w 0xa4c36740278a36 0x3ee391888d17b2 0x39430b8cf706f1 0x2adc43281590f4a)) (q (w 0xb6444d82d31502 0xe0c17883851652 0x146c01384bf166a 0x417383170aa2) (w 0x41738c0681ff 0x17bc105815a821b 0x194c0658a5b02b2 0x1ebc3d4873d13d2))) (q (q (w 0x24a45ad85711312 0x9c25f80ff021a 0x21ea07fc12b0a36 0x21b2086c9010f32) (w 0x5642b886c5161e 0x2ca40868a810f4e 0x15e458780fa821b 0x1e6c4cc89890ae2)) (q (w 0x3fc08680e51662 0x9c25f80010aa2 0x5140ba40278a36 0x77c12a40fb8de2) (w 0x436671814281ff 0x432013c697004e 0x9e34b8027035a 0xf0a094c6970252)))) (q (q (q (w 0x1a5c086414187de 0x4a40a08158821b 0x23f434b84e10002 0x9c086851b0ada) (w 0x9e6b78027136e 0x24243698c951215 0x304c6b4800d1a5e 0x23e413480270502)) (q (w 0x77c5f58158821b 0x1b4c4ba861b03ae 0xa0c12541298002 0xf0c0ac82dd08ae) (w 0x253c4bd800112e6 0xb745d64141804e 0x1d6c4cd80fa82b7 0x5641058d2b0ea6))) (q (q (w 0x2b3427488f302b6 0x155c14085d50282 0x52c06581970002 0x26c445086271106) (w 0x5340868bb512f6 0x12424b83e7004e 0x3423c89a481f7 0x261c52984e91012)) (q (w 0x32a4013849701f6 0x506128815881f7 0x8a07dc0fb0a01 0x4a2011c5e31b0e) (w 0x345668479134a 0x43401182810b02 0x3ec0a580cb176a 0x436609850109d2))))) (q (q (q (q (w 0x32e434c8ce50b31 0x3401185650da6 0x151429b85811826 0x1945da8571021a) (w 0x8e07d814d032e 0x1962b2855f0019 0x32a2011c0230a01 0x8e47c80231432)) (q (w 0x3ee1d883b306d9 0x1944208872d155d 0x2daa086c5f91a0e 0x4a62c0865d0d12) (w 0x324a0adca2d02b1 0x3de01381c301ee 0x2ca40ac80110459 0x1b5c45041f19afe))) (q (q (w 0x27ba0f8c8a303e2 0x144407d42058c1a 0x56c3da40fb8102 0x1ec400887eb0a22) (w 0x56e00887eb04d2 0x56c3e0850d04d1 0x1f120adc0110fd6 0x24f40ad80010dae)) (q (w 0x37c5d9415b9872 0x186c088811b08d2 0x8b40ef80e113ea 0x443f541118be6) (w 0x9a668687c684a3 0x24f2149c22d02b1 0x1f1467182a58dae 0x9463e3825104d2)))) (q (q (q (w 0x41a160c0110f8d 0xa4c27684e90ad2 0x2aa428586090c2e 0xed412887f9054a) (w 0x1f1c1d882690f8a 0x56a083c2c10fd6 0x116408389df01f6 0x1f1c1fb8453089a)) (q (w 0x56207dc3b70762 0x45c3fa415b8c32 0x1f145f08b2d1126 0x1f1c22c89df0dae) (w 0x5640838453089a 0x179434c87fd0f56 0x1fe406f8c530fee 0x30e43d8893d01f6))) (q (q (w 0xec41db89af07ee 0x11343e3845913be 0x3ee08387c108a6 0x1f1c36b8d0d0f89) (w 0x816102876a84a3 0x338c3fc8a770545 0x94443982050f62 0x1f041d883b701f6)) (q (w 0x1f1c22c810713be 0x8b207dc453089a 0x338c3fc87c1035a 0x41c4ef8d7f02b2) (w 0x3ec229844d08b2 0x440dd42058f8e 0xa4e0008cdc84d3 0x23ca152c51107f9))))))) (q (q (q (q (q (q (w 0x6dc03442c18926 0x6de32d81ac80d3 0x239a155c1010555 0x12dc41542dd8896) (w 0xc060e287ca85df 0x24da189c2f30bfd 0x17bc3c743478bce 0xd9e30f8c9886c3)) (q (w 0x28421b6c3870969 0x98413343758bca 0xe0e9800284cf 0x56216ac2d502b1) (w 0x7ac0ac42d785ae 0xde6306815883d7 0x5621bdc60502b1 0x9040ac42df85be))) (q (q (w 0xb2e16581588483 0x562123c24702b1 0x1fc0ac407b80f6 0x206040815880ff) (w 0x56203ac07502b1 0x19c0ac407180e2 0x1be037815880cf 0x5620f7c1ef02b1)) (q (w 0x8640ac4217842e 0x86e10d81588433 0x562110c22102b1 0x7b40ac421f843e) (w 0x1e603c815883db 0x562122c24502b1 0x9340ac421d843a 0x92e1258158849b)))) (q (q (q (w 0x562129c25302b1 0x8c41144159849e 0x8ae118822a8453 0xb8a0fec23103f9) (w 0x8c4043424f8462 0x814128893c810f 0x8c646787f4840b 0xecc00085250a05)) (q (w 0x114c22c89df076a 0x18241fb844d020e 0xedc1d886390b6e 0x2f1a128c0fb0f8e) (w 0xdbc18e812105da 0xb8c3e7889285c7 0x8dc11d805700a2 0x277c1d387950416))) (q (q (w 0x1ed4226845308b2 0x1d9c2de81d707ee 0x1f1434c88050e7a 0xa5c3fb837904a2) (w 0x178c304893d020e 0xedc1d886390b6e 0x8c410280fb0f8e 0x1f1c1da80fb076e)) (q (w 0x7f2083c6d301f7 0x8162db85bb050e 0x24f2118c31104a5 0x3ec36982519652) (w 0x23d410e87c485c7 0x4fe09f82fe85db 0x16745b78a511bb5 0xe661bf8d12870f))))) (q (q (q (q (w 0xb4a1d0cb9b0641 0x1445e343a78622 0xece0418726875b 0x1f141dac6d501f5) (w 0xf2e083893d004e 0x3ec04d86d50f89 0xf5434c893c87ab 0x29dc1878a310ffa)) (q (w 0x1fe406f85e903be 0x182410243d58796 0xf6617187b087af 0x314c3da43d587aa) (w 0xf543fb83b714ee 0xf561ec83cb0ff2 0x13413e8bef0849 0x75c3d082ff16b2))) (q (q (w 0x2bac0fd8d270f06 0xc4404d85e7077e 0x3ec36a85510f8a 0x3b41e587f901be) (w 0xb8c3d88b350fee 0x3b6083893d07aa 0x3b60768bb90f81 0x24f2171c21f064d)) (q (w 0x16f2076c0ed020e 0xb6410281fd0cda 0x339c1a942058622 0x1ec43fa8bd907ab) (w 0x4641eb805f023e 0x2cd404d87f70546 0xec43e28107127a 0x1fac1e587f9076e)))) (q (q (q (w 0x3b607d86d501da 0x41e1e5811f0ff1 0x3b41da86070f89 0x24f2083c1070fea) (w 0x8b43fc43b18546 0xec408380ed0796 0x314455d410784a2 0x1b4c0834251870a)) (q (w 0x38c43f740fb81f6 0xdd61f78a4f06ea 0xcae19581970885 0x25d434c88011051) (w 0x25d401589508763 0xede10e80fa876b 0xdea05fc2df017d 0x1a242ec85e10452))) (q (q (w 0xe521e5cb6b0ca2 0xd6e379835b132a 0x1ee42cc81830af5 0x1b7c69987b313d2) (w 0x4c232846b0186 0x11042a7817902ea 0x1f3a1cac035003a 0x744508135132a)) (q (w 0x4c37984d51816 0x1c7c0ba80c302f2 0x4f401a88830aa6 0x1c4409b835b0ab6) (w 0x4d621f8394803b 0x2b4223839d123d 0x25fc3a3808f051e 0xc3c1d1408f8026)))))) (q (q (q (q (q (w 0x23c1398277073a 0x740c08155026a 0x30c36d86e70df2 0x154c0bc81750026) (w 0x220c2ad813d006a 0x1c44379871f06b6 0x1d3200ec1370ee6 0x83c00982c51776)) (q (w 0xb9c6f1813d015a 0x25ec3b087090a26 0x6d4484836904de 0x2fdc5eb898116d6) (w 0x247c3e785850d5e 0x36426a8c0b1276 0x27ea047c8a10aa6 0x6400983050d0a))) (q (q (w 0x26c48d4013802e 0x1a044ea401792fe 0x77c40584df0d0a 0x216c01389188033) (w 0xb2c13640ad966a 0xeb454b413585ae 0x8ea13bc5f515f6 0x1e0c39a8051007a)) (q (w 0x22f43bd8306807b 0x12a424182e91382 0x30542128421166e 0x2f0c2fa81df077e) (w 0x1f8c06980e70dce 0xfec21f863680a3 0x18ac5ac8a79101a 0x96417483070eb2)))) (q (q (q (w 0x9662fa81df077e 0x166c2f0865507e1 0x18ac5ac8987153e 0x17d40ef83bf0eb2) (w 0xc145a48132860b 0x39444183eb12f6 0x80c1f386df0e06 0x2f0c3bf825904ee)) (q (w 0x17d401e885f0fc2 0x39c39a83bf03be 0x74c4bf87e301a6 0x2d0c55b4133826e) (w 0x23bc5ac87a10eb2 0x107409988bd16ca 0x1443f18bc30efe 0xefc0ef85f5007a))) (q (q (w 0x74c4bf87350f06 0x2d6410a4051826e 0x136c3d287a10de6 0x20c25289c1117a) (w 0xf45e18051083e 0x25fc09b81d30f06 0x39c2fa81df077e 0x28ec55f40518fc6)) (q (w 0x115422584f3129e 0x18ec1ed85be8107 0x8561668bce8267 0x1204142802903f9) (w 0x2bf442940298b7a 0x9de035802284b3 0x3ea142c21d064d 0x31ac0fc42cd81de))))) (q (q (q (q (w 0xc2a0fcc5f30e6e 0x351a182c0cd05d6 0x15840b4430796aa 0x5a649a830719b6) (w 0x3634191838f0455 0x59e0b388e2860f 0xc2e2e185c507b9 0xc3e2b383db09e1)) (q (w 0x80c3468b7d1051 0xd6e1bf8d2f12b6 0xe5620382210bbd 0xb5404a84b70171) (w 0x8746974095839a 0xb56609822e839b 0x2aca1d1cd031951 0x295401143ad87be))) (q (q (w 0x9da1ebc4c9000a 0x4d213bc0050992 0xf66192825305f2 0xf761e8860b14d5) (w 0xf7e0ef80d114f1 0x12321fbc99f1951 0x4ca1fdc10515ce 0x13241d143fd8c12)) (q (w 0xc1e17d83068747 0x50617f8c4d0281 0xc9c192844504a5 0xc9c10b826c87ff) (w 0x10162d38a4305f2 0x101e10f837b04a5 0x2612208c3110ddd 0xa4615f8b370522)))) (q (q (q (w 0x7fa15fc8ad01f5 0x10ac27f441d8c7e 0x13f421b4425884e 0x19e2217c43d085b) (w 0x7b431e85bf084a 0x1096267857d0e26 0xc4a219c63d0e25 0xc4e1a584c1042e)) (q (w 0x1b042e9847310cd 0x2d4a21ac6af0c7e 0x26a221cc57d0ac6 0x10d42e98be90cb2) (w 0x23d221fcd0d191e 0x293c69585c916ae 0x13943d2879b0de6 0x16fc348859b0772))) (q (q (w 0x2ae2220c3790b72 0xa0c2208443854e 0x244c1f1891901ca 0x157c5de8b6b0c9a) (w 0x18e4357857d1352 0x271c12e886f0a8a 0x111621f8d0d191e 0x4d430d8c4111e9)) (q (w 0x19e40eb81ed0482 0x193422183790882 0xa5c13580e51232 0x325423b84731226) (w 0x151431c844517d2 0x323c4e3825d10de 0xf72120c43f1a1a 0x22fc2a08247085a)))))))) (q (q (q (q (q (q (w 0xac14a847708e6 0x10ac66d8be8848f 0x38c46f83d1084e 0x17ac4888247177a) (w 0x7fc32889190bda 0x343412e82410bc6 0x38e31c89c7191e 0x11dc5f4855f07c9)) (q (w 0x91e20980a48483 0x193405283e7118d 0x20421e42959352 0x141a14bcc1f0826) (w 0x104c55084ab04b6 0x134414b85111222 0x293c5a2832884b7 0x3243fd88f5067a))) (q (q (w 0x21340848699022e 0x20c4447814f04b6 0xb7c326819305fa 0x19e433782d7026a) (w 0x16742f285c109a2 0x244c43780e5122e 0x24445268d268193 0x244c07280c902b6)) (q (w 0x325431f843508e6 0x17942ce829517d2 0x21bc2a280e3122e 0x2b52064cc8f04ba) (w 0xdec4d48be90c7e 0x90406489190ca2 0x32607d80e3191e 0xdec4d4841d17d1)))) (q (q (q (w 0x27f2084cc8f0ca2 0x2d4a0a7c0e50aa6 0x3245038be90afa 0x154c4fb40c9991e) (w 0x167414a424181ca 0x1abc2be8b6b1232 0x96e07189170be6 0x9060ef85f30481)) (q (w 0x38f45a48a1f1b1d 0x244c120886f1b32 0x96c5f48c95086a 0x38c64789170192) (w 0x78c2438bf88193 0x1bb45278ab119b2 0x1fec40189e9016e 0x96e1df859d0ffa))) (q (q (w 0xbfa064cd0d0191 0xa56389831103d6 0xa5e0ad8079085d 0x343444781171099) (w 0x7ac0ac42fd8b0a 0xc4403c871307cb 0x178c45c83190fce 0x1c4c18883e4883b)) (q (w 0x5021f2c07902b6 0x2464426829f03ae 0x264401c83e5122e 0x20143fe87670de6) (w 0x105c0ad80790d32 0x14942824039883a 0x34620a0c413195e 0x216c4b686f301be))))) (q (q (q (q (w 0x1a64105880512ae 0x50460180390676 0x2ef41b482a9083a 0x38c647869705fa) (w 0xd3c48c403985ce 0x2ef41b48d0d122e 0x244c12d89108283 0x34342a289171232)) (q (w 0x2434c845f16a6 0x323c2098caf014a 0x2440e8b6c84b7 0x96c288815b1b42) (w 0xaa420e814100ea 0x5062c58c8f177a 0x245c48c86b31225 0xda436386751a0a))) (q (q (w 0xd54120887c84b7 0x8cc48c895712da 0x96c3ff864d1922 0x8f421e88b907ce) (w 0x144440e83d3052e 0x2431f8c9500ee 0x345a11ecc8f0afa 0x167413e8a8d090e)) (q (w 0x2a8466c891904b7 0x343448b89131222 0x27a44c88a4f1562 0x1a643fe87fb1006) (w 0x117c64a823d0632 0xe40a0857d0012 0x14cc06480e3191e 0x162c36b86d30022)))) (q (q (q (w 0xe468688f48073 0x222c4d940398dae 0x50634c87fb149e 0x15f42678a73048d) (w 0x24643f38140847b 0x26a40ea80b30c9a 0x2ce18b86af0afa 0x50607282a70d31)) (q (w 0x244c6cc886f0aa6 0x2cc00487e7192a 0x38c01c8b3f191e 0x1b5c00885330192) (w 0x1ddc38984a08073 0xd6421a80090afa 0x323c2d180390f9e 0x4429980c901c6))) (q (q (w 0x4d42ed40398dae 0x21bc120837b161a 0x194418b83891b32 0x32544898435186a) (w 0x4240758d8e8167 0x245c05988f505ce 0x10d432889a9191e 0x26a400480b39a1a)) (q (w 0x323c06480390ca2 0x1b5c008853301c6 0x26a4059800c8073 0x2692059cc8f0ca2) (w 0x9744d240c980ca 0x324489824110de 0x3260ef88870c5e 0x2c47a82ed0649)))))) (q (q (q (q (q (w 0x2a8461e40eb800a 0x219c22f84b30c6e 0x1f8421c83f1001a 0x14740f1885f10de) (w 0x1bcc4c88a831a56 0x3ac34c88050ffa 0x243401986af1aa6 0x2cc48c87e70192)) (q (w 0x150a064cc8f122e 0x2ef43c98941067a 0x64c00684cf0afa 0x1abc06486410c7e) (w 0x50443740c9991e 0x1f9c064854504ba 0x2ce64780e30166 0x1945a9857d0019))) (q (q (w 0x10fa032cc8f192a 0x343403289130166 0x1b5c00885330072 0x45c48540398da6) (w 0x32064c6070167 0x1450c80e3814a 0x44403740eb8016 0x11e431d843712ea)) (q (w 0x6b4330866301d6 0x18440028a19082e 0x56a075c00b09aa 0x18ec58f89750222) (w 0x6b407589a9001a 0x3ae20b84d50c22 0x194445989a90019 0x89420682488213)))) (q (q (q (w 0x25d42c886748223 0x22fc259815b12fa 0x26a40068b1f0212 0x18ec5c085bc83c7) (w 0x2c7c0fe861d044b 0x2ebc5318862848f 0x444123837905a6 0x3458f85e303c6)) (q (w 0x34fc4d486890b02 0xb3c1c186591ae6 0x5c420c8c2b06a2 0x18440028c7b0d2e) (w 0x446369803909aa 0x2f0429281410001 0x35cc10c82b508fe 0x184434b83830cb2))) (q (q (w 0x5c63b8831109aa 0x1dc40b881410981 0x5c626a88850542 0x8844d484090bb5) (w 0xc440b8865106f6 0x5220b8c4d50c22 0x6b44ba8241045a 0x17dc06c85d08483)) (q (w 0x91e072844281b3 0x28544be80d90526 0xa844a881710482 0x5ea0b8c88509aa) (w 0x82c05288a3047e 0x181c4858c47022e 0x25f42f682470292 0x1450c8241142a))))) (w 0x5ee00584d50c22 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12953264180),(1,2150148362716445149295787789828100),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,2072663),(9,227806658857675784396950544389),(10,8296317647994327530687072294838290),(11,65977878904896),(12,267426484283608800524601991188),(14,1072132547729355482606837432345),(15,4612172453921891459101),(17,4381532852988701921359624315920516),(19,16711688345),(20,4787215711312213236697871264686121),(21,15369674953),(22,70126147164364328548991125),(27,1135023666544484406),(28,2072697),(29,1012719580152844824450391343129),(30,125732122491488924701327367),(34,725166955476254736),(37,7305698874392969281671),(40,566271067727816741091799599011405798744105),(41,1955539539191291650053),(42,14362001472),(48,6896781907640951416353291023851545),(49,178283314408939000453610389508),(50,139102651064455),(51,79723788034088),(52,7564070381167729320071),(53,84121834545192),(55,110510113611816),(56,79723788017704),(58,84121834528808),(60,110510113595432),(61,84122371432488),(63,110510650499112),(64,110511187370024),(65,74961592138863465479471176),(66,9298122889581065871412),(67,7379382251952721133609),(71,42041865879684916091113125849510125581),(74,4158369390015660284513706621075496),(75,8117504253867792375965),(77,16711688264),(78,30527775260712291088408584),(80,69823804974946434722029711),(81,841831266642862133021270769670),(82,14698602694),(86,136896043286552),(88,15235268791),(89,1135007169977245721),(91,126034354072506568654004260),(95,7563885725885284810792),(98,1531274456545304595),(99,56497869158019043824793587025449263124),(100,9298028276050907357209),(103,16980238495),(104,196266382622740),(106,8052809885368284702762095335383058),(108,4464494911940964098073),(110,5030515472806618623608389731000351),(112,3984960646211910934569),(113,968387183274147975),(116,1139548158437171357),(117,2810216516930397657084481144713157030317580313),(118,80273342496821),(120,9150409317156334862388),(121,117107988783156),(122,7969898751339095335045),(123,64987179264684999394369656),(125,9798992004),(127,30528771529025053276839953),(129,1134990678645768225),(130,117107988668468),(131,80273342496888),(132,8523364149236885627015),(133,7822122130718134927413),(134,1040457422366900417),(136,86320723468373),(148,127558852731087),(151,3991983132392807325053001755908692344842821636),(152,10330505473189151449105),(153,1044961021927202980),(154,12483698728),(156,139104865665144),(157,86871619854391),(159,70124191530241297738801192),(160,4464580490782197587997),(161,117658012811350),(162,11437229052819035906075),(164,138546787024920),(167,28412893067761673371385885),(172,8560081975006121230376),(173,15638011944),(174,83571205922840),(175,544992733207896100),(178,6715317487940734992405),(179,945858736622305427),(180,8080646800016091455645),(183,1004404982089474194),(184,623982233211958238227008004181),(185,9335092958719869878472),(187,1135026966690889852),(189,41874759109440844968131432060167725085),(199,7969898769481171411079),(201,14429814943),(204,15504023718),(209,1044961021390094500),(212,1783485376896278532),(214,8322211925),(217,7181353014),(218,1878051627853062164),(219,1531271707766464537),(221,139104932773974),(224,14362550358),(230,106115154108456),(231,421967749342211455522532582621320701116420),(232,5839167553),(233,548888),(234,137453853221047),(241,343044174750408729255238881928510853554229),(243,127008492757151),(244,1012719580152844817852717539348),(245,95118829854760),(246,125905692565544),(247,90718635196456),(248,5829729609383630061593),(249,128108607766600),(250,954848893110493205),(251,137454926880940),(252,27039129623194249761117098724070992903835450753030),(253,31133566511757490439618580),(254,774709854475821097),(255,139104194756840),(256,1026915284114505781),(258,69219341984070478685306933),(263,11437445232199360462895),(265,125737435473566313897730068),(266,515041392917188862464918388871),(267,100617059360808),(268,96218475716648),(269,127005338427432),(270,100616522227752),(271,127005875298344),(272,127004801294376),(274,8781681627658987110564),(276,819750800901324841),(277,1035923583015108649),(278,1026867997530464281),(280,1044941227563221032),(281,108202919607636518030991401),(282,1135007169977704473),(284,9335169524860934783096),(286,8486488680436113547398),(289,1117010363385569305),(290,128104313167912),(293,792724804889280552),(294,1044931881714614312),(295,7084346957107567919145),(296,8191322752611041665158),(297,1044931881714384936),(298,30528771529025052471492625),(299,12752183348),(300,900806797093953608),(301,32705069114395361789558216706421112410616195743810),(303,9150485859658302169097),(306,8781695134059420057773),(307,76171108074121928813805710),(308,16980582614),(309,9335124472370442764341),(310,12483674284),(312,138554371768461),(314,4575283464424686755886),(315,65289927318514504312086568),(316,11363433067675876794373),(318,13134568225872584286281),(319,188186834870795995242748231684),(320,14698610903),(322,104465886666792),(326,12101532534548770398216),(328,1000349247404609903721594560550),(329,106111194005528),(330,8560289155430508175400),(332,1035914782559625241),(333,1787976885251530756),(334,4464612022574645682223),(336,138552693456989),(337,2039848),(338,968387732828315801),(340,1035932929870848134),(341,8043753310768690602117),(343,1116992773347541079),(344,14698340511),(345,8486470664937689784454),(349,14610298719827592028177),(351,959351392018923572),(352,1117015317967151224),(353,569517707998579934007787724948),(355,257515709381291294091886362632),(356,12953510035),(357,11879702568),(358,959350843269759108),(360,76472232805442658157863048),(361,106114684526745),(362,69521204589670400892715175),(363,11879686184),(366,1040457422635442381),(367,11879456808),(369,127006345191464),(375,923344037020311688),(376,12953575596),(377,12282388532),(378,12550823988),(379,972895731307323527),(383,1044931881580167208),(384,106115154288785),(385,124827752556162073682960457),(386,1387137824704372755),(387,1035928529475256361),(389,886432170521907856518283059239),(391,8449581680390233628820),(392,12953460776),(393,106115153428520),(394,97867541938228),(397,127006546518188),(399,1049465719052722343),(405,84631928640482640589430792),(406,12953313437),(408,138555176222792),(409,125905154768936),(412,31133566376633007601950745),(413,4464580474287509905446),(415,12953542708),(417,1955580067739177459720),(418,11678228532),(419,33249260523596731722121289),(421,12953428020),(422,12953296948),(425,255046176679795866753950859272),(427,12101532526851450413073),(428,16979959860),(429,13208738052117556420709),(431,864793394580521013),(432,124825391327875845084078121),(433,693321382779867144933582512148),(434,138550210428981),(435,32946918338680239438708780),(437,136903425425480),(438,62266579616683673280290960),(441,14899748916),(442,68623849709004500470598732853260001284),(443,26296571794562482897592324),(444,15638241320),(445,15638257704),(448,127008962355252),(451,257522661737848336671320621092),(453,1955517018993661739016),(454,1040432131183337631),(457,13892944031),(458,8781695141206379520040),(460,130854837215398),(461,108202661339699891323461673),(463,14698397855),(464,130854635888806),(465,8486475169637701582982),(467,106113409425448),(469,188022797295683),(470,8449581681490282053765),(472,623990693146887218727117185062),(473,3992279858284435097083131964796627905686323266),(474,1135024212408041544),(475,824250550828695592),(481,31133566426180849974550569),(482,1035913686403563553),(484,11953868503918762827785),(485,8523395670034955485318),(486,6653432566578965862610439078215684),(490,3854110941881762318963484714672136),(491,65289927318514506325500039),(492,1044935730005082152),(494,1031443075682607240),(495,31133566480225694636122132),(496,954875284611965060),(497,864796143359590453),(500,127008962519223),(504,16979968157),(506,262474421489161483201370275844),(507,65289927318509008431759492),(508,1134993975837909017),(509,9187446939737511731252),(510,1121522215592501412),(511,8560113500203579932712),(512,932349587209052314),(514,12282331176),(515,1040432131048800296),(517,1040455772629557383),(519,1135037413527888044),(520,106113543643176),(521,1035941177416278150),(522,1035945575865442438),(524,12953436317),(525,869295345208918173),(530,574473397312231673791985877032),(532,8597218685024632193161),(536,1044947826982265005),(537,130307497640129),(538,16980222004),(540,139102919516317),(541,574474001627545014367587459225),(548,15053020595190753755202),(551,75566387121593706102636711),(552,124809201172684),(557,1950114167680049193),(558,824256594182668313),(561,32946918298147842523758608),(563,1035927981531652233),(573,104465886683271),(575,126457260597391),(579,886464203882927368394676707396),(583,1387164214124421140),(586,118761685917903),(589,12953321524),(591,106115154444448),(592,9335052405979439415348),(608,12953436212),(609,16980123700),(624,116556286443604),(625,37782658488106155097006109),(629,66498779337617298539855896),(631,13134536697924534214661),(634,13893116063),(637,9187505492032373579828),(647,1135044009858662472),(649,210469454010727376716709494813),(652,36573991008493446672064585),(654,1387155418165714973),(656,138001461469350),(661,16980041780),(662,1585317101982449691),(663,8458022326779394266470110325972998),(664,586846752337617685906125824068),(665,14362288214),(671,69823915677937673894011027),(672,125907840344228),(684,462801633149624998881082190203459379568646),(685,9150287705672744869909),(694,1121512867729973332),(705,1071983719337238694),(709,1491011),(711,1837536825003573292),(721,15436906723),(723,12282380460),(724,267426484283635819374929559620),(730,9298118361792853803060),(741,7933054820929518600222),(743,108202919607636518232317959),(745,16979968052),(746,1117015317564457080),(747,1134990677303025695),(750,1135028616763678876),(760,250085952787434856848778534932),(765,10330415394599735599109),(768,1130509070056456244),(771,12953509940),(776,138552828133500),(781,4464580470439084851220),(782,9150634525732254580777),(784,3948067158065498464297),(785,127008962699471),(786,702645114753835061),(787,972894630453682329),(788,136904567349461),(790,194069506990109),(794,1639370194458083372),(795,1639378441399271468),(802,1387164216137785385),(803,139103120384052),(804,8449626711987856973876),(807,201218077605934),(818,31133566480215799031472148),(825,1062977070912110768),(829,37178453918299661143810121),(835,136902620020800),(848,2941257),(849,12953460893),(851,1135012665455452224),(852,3457034751262653465548172257800875700627079174),(853,15973490865),(854,126034243351505880654094372),(863,819723306197762100),(877,1751936540138848260),(878,8412584547317232926736),(880,1787965337157812228),(881,886396201694690895436865437737),(882,1751958533056086060),(883,1823994134176776196),(884,1842008532686258180),(885,8191336271657402204361),(887,106114684543129),(888,3514653),(889,3547445),(890,1873515038850056200),(891,1387164214124494889),(894,257522057164172480027539349524),(895,3514641),(898,124258908332084),(903,3514649),(904,3547417),(905,14899749036),(907,2150158270771006118239077379776518),(908,3416349),(910,262470492037476332793191841836),(911,3547421),(912,3547423),(914,12953534641),(916,1071984268622946449),(918,15503728817),(919,71334740861516989099909265),(920,1387137825644060713),(924,3481897),(926,3547433),(927,1769972931565568044),(928,106115154313373),(929,1783483730447679532),(930,11400650846885726822420),(936,14942340130748496445506),(938,122060287959187),(939,3449141),(942,89464348038147043567673352),(943,1531274456545517588),(947,3547447),(948,564564738362135384879714967593),(950,869299193499558033),(952,9298194951023394496617),(953,3547457),(954,89464348038143194538647559),(955,1139534965237276850),(956,122058743996573),(962,3449161),(963,3481929),(966,1878068121400131634),(968,14610298737421724516418),(969,14899667116),(974,12101532542245217574982),(975,13208413748962578186278),(979,31133566520768538924982345),(982,3514711),(991,3514721),(996,564561109960881122918252380185),(998,2535568626940816239306472935686164),(999,139102650622004),(1002,108207678867607536974618697),(1004,623990693146725068796143673369),(1009,3726625148993387438100),(1016,881479806750249125659288428580),(1017,99135717629532080812924953),(1031,15385052987364913618985),(1032,3416445),(1033,6247244621162274576897000062631940),(1040,959364587500765331),(1043,564561110034969857981115867166),(1049,16711753921),(1053,1040435979809603719),(1058,127558852550839),(1059,36573843348944971653914632),(1064,1121517267924459716),(1071,14647097636781151133702),(1075,137454792868015),(1076,106114550038580),(1081,1117012568181407864),(1087,7933005263191407755399),(1091,544994935452770340),(1107,118211795820679),(1108,9298203975272059240620),(1109,106691540967680800759291942),(1111,869299193969492128),(1112,1387155418434150425),(1113,127007351972033),(1118,15053020596840490975298),(1119,125907840344240),(1121,105564861595701),(1122,702645110458195989),(1128,9297843628468399939605),(1130,1126030763625996460),(1133,16980123825),(1134,15973490871),(1140,137999716352052),(1141,118210453299357),(1142,2150098843603716459575852614696964),(1143,13134545706772720951337),(1147,127557242003632),(1155,5030582340612753309935096401281144),(1159,544992733073653780),(1166,169328750534692),(1170,1022438075987951764),(1174,1207024624592855044),(1176,1139538263033618577),(1178,118211795869897),(1180,16710983780),(1182,1116972980930379896),(1184,9335052405979909374110),(1189,896320791733747847),(1190,136347495620673),(1197,12953510066),(1208,113949449321478517550407721),(1212,1121512868870815831),(1220,12618036868861838114889),(1221,1540287703248683087),(1222,4706083593995028985776417889378436),(1223,14899601567),(1224,3416421),(1228,3383639),(1229,3383607),(1230,113260906135695),(1232,1697912588547301417),(1233,9335097463419545591984),(1234,16980476124),(1236,15973703895),(1237,1387137825643929625),(1238,12953510045),(1240,972883633055670408),(1242,9187446939181111500831),(1245,977365239832674376),(1246,977347095474798616),(1248,32039670540121858879045636),(1250,107599010100150317097787465),(1251,16980418780),(1252,36573843294890230783574033),(1253,869282149592932494),(1255,118761685926047),(1256,137453853221023),(1257,137453383458975),(1259,990910679572848773),(1260,972895731106521223),(1261,16779108542),(1262,900803498021822473),(1264,12282282143),(1266,13134568225872583925796),(1267,12282380447),(1268,3416405),(1269,207261498900500),(1270,9335115471769868886214),(1274,4464575992129231691817),(1276,2793757),(1280,972895730502197383),(1284,7969952819276588228756),(1285,2150190453584585897409895756611588),(1289,16040542380),(1290,15504023687),(1292,968384434159108228),(1298,1116992771199787033),(1299,9298185943824139755625),(1301,9187442435589269807188),(1303,1130530512815186095),(1304,3416373),(1305,257522056684620191652699734036),(1306,12101532526851450544145),(1310,1121522216464916676),(1313,12819292332),(1315,3514709),(1316,1134990675222896664),(1319,3383655),(1321,9335169515514951745656),(1324,1878047778421514260),(1326,1564849),(1327,10478313601414578995212),(1329,4464580486932766040089),(1331,15052993570294320373764),(1334,8560262144832491298952),(1335,16711852233),(1337,999917328870744217),(1339,3726625148993387438105),(1340,107598198429891477224464425),(1342,13208364209366677250121),(1344,31133566511758590756855849),(1345,169328482099236),(1348,12581147876616525348872),(1351,1044960470828974237),(1352,9924825742699498405954),(1353,16845906103),(1355,89464348029142593159110694),(1357,71335183677961896652873934),(1358,1531270608053510173),(1365,99135754595081671299113028),(1366,16845750444),(1368,3514697),(1371,12544240884268099321929),(1372,206716307038249),(1373,8486502191234593308806),(1374,1139532216055480348),(1376,8412616117598292582454),(1378,950370032562618505),(1382,1031444175731146949),(1383,1139538264443338916),(1385,2924873),(1388,11363577184513824161817),(1390,1000352269719158944143426002976),(1394,15385471823781741109289),(1396,1135012121739755550),(1399,1044962122311000230),(1401,402911604467305548626650698080924291088388),(1402,100066162040857),(1405,89464237222577360865640456),(1407,12752183347),(1410,89464237222577360865640473),(1411,1126024165952250003),(1412,959367336615452819),(1415,14899749047),(1417,11437274089915827929119),(1421,15200585535083281694788),(1423,130857454641328),(1425,684615317376630808),(1427,136347764326487),(1428,2040037),(1429,1062975419295621284),(1431,138551284326556),(1432,12544348966810663755796),(1433,122609909473438),(1434,2040039),(1435,14905446628855839596585),(1438,109413689344135),(1439,16980123831),(1440,100617327853740),(1443,106115154428076),(1444,1387164214258737193),(1447,11363649242107862032389),(1448,1607802660835196936),(1449,16980361436),(1452,3481957),(1459,1071983718196297894),(1461,16779108574),(1462,70125667467949770584162437),(1464,983009019136208714960300400665),(1466,1130533264211607716),(1467,108202919607636519171989542),(1468,5030552625516973389041000359534712),(1471,36573843294895179055702036),(1473,13208364209916567396390),(1475,869295345141801113),(1476,93997782959210404992327709),(1477,31133566403653505653219348),(1480,1387137824704405529),(1489,12544240881519320178708),(1490,1044947826982125741),(1492,1135007172259709015),(1495,9298185943824139460677),(1497,25390246441303524251942918),(1498,1040450275608510599),(1499,3136275292689568866329),(1500,16711868629),(1502,16980361406),(1503,262470492369526738817313349636),(1505,15089819494550180372486),(1509,1004424227301474462),(1512,106115154460831),(1513,567043036956522767729437548684),(1515,139102650876063),(1516,106115690315806),(1519,9335169512215812751480),(1522,108202698242201285109932073),(1523,972895731106570441),(1526,1135029716476592284),(1528,89464348029149190027550728),(1529,1067478469435760772),(1530,1787965338030383108),(1532,37480722203628425615786028),(1533,16979845277),(1534,1639378441399271473),(1535,954849988058734617),(1536,977398225181523992),(1537,122060220833993),(1540,1121517267924459668),(1541,1139547059529613432),(1543,906280311455140562511805857838),(1545,972895731106242695),(1546,89464237222577361335427080),(1549,1004420927289032734),(1550,1612345848116297735),(1552,13208337187768912715823),(1553,10330559509787811454981),(1558,9298194966416557285481),(1560,4464580457792821952520),(1561,139102650818719),(1562,16980435134),(1563,1135029716073283614),(1564,16711868617),(1565,127558852673712),(1566,13134568226422474448964),(1568,102816619528358),(1575,138555109081153),(1576,15503966398),(1577,127008761372873),(1578,990910129817288852),(1579,1004420926617862174),(1582,99135754491495030974652441),(1588,1121515609998917656),(1592,869295345208909977),(1594,22079807592),(1595,127558852591782),(1597,16913006713),(1598,1062977069167222960),(1599,9298285031266909650974),(1604,76170370389032406965518484),(1605,127007083511974),(1607,16980304079),(1608,24093073512),(1610,16980287693),(1620,118761685950662),(1623,122060220833990),(1624,1116992773750194263),(1625,1116979577059991577),(1626,9335169515514481582200),(1627,7674633752569565028492),(1628,1135017066924834897),(1631,1585381974108504096),(1632,8523368657784785150088),(1633,1117012568382709880),(1636,138551887462465),(1638,1121513969187749961),(1642,136904097587413),(1644,186923084324932),(1645,120411020517574),(1648,127008761258182),(1649,16711868569),(1653,139105000005852),(1657,1044961021591658672),(1658,1950087779065298964),(1666,15637946545),(1670,2072769),(1676,11363649242107862130708),(1677,2040009),(1681,15200585535083281694728),(1683,12544240884268099248148),(1685,169328482099220),(1686,990910679573217413),(1687,12953510054),(1688,1121513969188143256),(1690,16711753881),(1695,14899724463),(1696,1261030437329993745),(1701,118211795476633),(1713,13893091487),(1714,16979976351),(1716,118761685926095),(1718,972894631594926228),(1719,16711852185),(1720,1040450275608510671),(1721,16778797231),(1722,14899863742),(1725,954848886466486293),(1726,14161526967),(1729,1139528917520195737),(1732,206716306792489),(1734,12282282131),(1735,206716307021865),(1737,131404391702703),(1740,16980041885),(1748,972888031169290375),(1756,136904567349401),(1757,1139547058119573532),(1758,14610298740171107565634),(1760,1116978477548675157),(1765,905311496300560519),(1768,990909029500002437),(1770,107598235323386772274356229),(1777,11437445230550093045801),(1782,139102650622015),(1784,12751593567),(1789,1130524467044843668),(1796,124825428261900238379884582),(1800,1035941177416278183),(1803,972894628239057043),(1806,1387137825308483604),(1811,2150190453584401461496005454520324),(1814,108203325431501441642864647),(1816,1842020080779730948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c3268c2d0761 0xbfc12986710666 0x242c037814901d6 0x23dc084897d039a) (w 0x1354308815b0622 0x30b445f80e281d7 0x23dc08480eb0282 0x28640bd831102b6)) (q (w 0x444150888502e2 0x31ec36984d50c22 0x38e002800b0072 0x193c02a829b0fd1) (w 0x193414e848b03c6 0x94c10183b10f3e 0x1fec3798a4f169e 0x24fc1738699100a))) (q (q (w 0xc440ad88f700de 0x8c2075c9750bca 0x1be037815b043a 0xc440758a8f1109) (w 0x1be037890b02b6 0x3ae0ad86510729 0x21450c85091951 0xac075897d00de)) (q (w 0x30da037c0050016 0x42665780eb822e 0x32bc28685d7186d 0x132410c804905aa) (w 0x42443141119216 0x444129806b0086 0x4262e081cd1216 0x574377812b1145)))) (q (q (q (w 0x11ec1294111823e 0x444485837f043a 0xc444af810900aa 0x42636986d718f6) (w 0x32bc0b680470329 0xe14475839f0d6e 0x2c4518c7f186e 0x218c2868276808f)) (q (w 0x257c0e6890b022e 0x92c14182008223 0x242c1bf821d08f6 0x44402a80850256) (w 0x20fa088c311000a 0x65c0df80d71392 0x2141d28863110a 0x11c1c286ef065a))) (q (q (w 0x4241bc81111146 0x1bc4a883110bd6 0x1b4c36b8c7b12be 0xa1c021815880df) (w 0x884454867118ee 0x25f43288a1506f6 0x31ec369831100de 0x1be1bf8ba88087)) (q (w 0x1ad42c4840b1751 0x1bc3658c510d12 0x1be0bf865100aa 0x242c084c50d0bad) (w 0x44626482271826 0x11cc238810909d1 0x160422886430cea 0xdfc1788b6b1216))))) (q (q (q (q (w 0x4442f08b670d12 0x1bc264840d1352 0xa4a037c72d0ca2 0x1bcc08f81099692) (w 0x20ec4858d8f100a 0xe1402a86cb0d1a 0x25d403788a3008e 0x1be4af8651142a)) (q (w 0x363c4d0811f0291 0x1fec527835a8223 0x44448581419572 0xec2fd8a6682b3) (w 0xfbc62e87f30b2e 0x6f45c388ae8077 0x1c44558803b02ba 0x34402880308be))) (q (q (w 0x1b4c30382b11b12 0x5c61c284f50bda 0x5ee4b8857106c1 0x5c448586990ff6) (w 0x25d4015895107de 0x228c023805502b2 0x257c49f8c7b0dae 0x11e02185ed0da6)) (q (w 0x1fec0acc3031a5d 0x17b40958d891216 0x31520b8c0550af2 0x340f1cacd0ace) (w 0xf9c0528caf0b02 0x1ba4442877d079a 0x30406d80d71562 0x36245bf88030196)))) (q (q (q (w 0x25d44af8033127e 0x17b40ce80c900be 0x81433a40c192a2 0x166c32680f90bba) (w 0x8cc31d8d6d09d2 0x3456683e717ca 0x35a42818a4f1216 0x14343fd83d70502)) (q (w 0x30414988631b12 0xac4a881710992 0x17b44af800512ea 0x2ae2060c06f12fa) (w 0x14341eb890b1342 0x2ff2064c29310c6 0xc1437481f90fca 0x1cf437984690bf6))) (q (q (w 0x77c40288870e22 0x8b40ce89f51572 0xcc49f84f30192 0xd6a019c5a512be) (w 0x154088890b1922 0x17b402380c10066 0x38c021806f12fa 0xe463d86d30dae)) (q (w 0xac0ac89508067 0x4ac485814112ea 0x2ae43fd85ed0af2 0x2e1c1158d2e8087) (w 0x1fec1f7817a808f 0x1bc08883b480df 0x10c45180471216 0x10e2e085ed1572)))))) (q (q (q (q (q (w 0x180c454828b0ce1 0x11e39686510056 0xc8a037c6f30211 0xdfc4228399063e) (w 0x25d4402806f1216 0x11c4a8810d1b12 0x574021897d0ca2 0x2c14260404392be)) (q (w 0x8d419482030446 0x25d432886cb0d1a 0xdfc1c28ba8808f 0x1a64402873d008e) (w 0x11e20b85f7021a 0x2ac4277828d06e9 0x1ff43fd88031322 0x24fc4ba86990b3a))) (q (q (w 0xcaa037c05f0bee 0x200c3888ab10076 0x16946c4805f100a 0xe7c0bb845f00de) (w 0x242c4518bd909ea 0x11c4be811f0232 0x154021893f0bee 0xe463d80330dae)) (q (w 0xba468c403b8da6 0x7e45d98c2104ea 0x27d422f8887060a 0xac4303817703be) (w 0x38b4451890b09ea 0x1cf449f81190222 0x1fec52788050de6 0xac4ba85f30d32)))) (q (q (q (w 0x8d2023c95f12a2 0x11c4be8603108a 0x154021803b12a2 0xe40198c7b0dae) (w 0x26a40bb403b8da6 0x14ba021c6511166 0x1ff4234873d0eea 0x2ae44fa8887100a)) (q (w 0x17cc279822d03be 0xd6c485404792ea 0x2ae43fd89a1149e 0x10c4be80470526) (w 0x2544015893512ea 0xacc431404792be 0x30dc128406f882e 0x32608b80c19146))) (q (q (w 0x25d2071c06f082e 0x31541dc83db13ea 0x15f444281770ace 0x181c55d80d70b02) (w 0x228c0ce813d0196 0x302084c37f12fa 0x2014388810902fe 0x17c071890b1572)) (q (w 0x1be20b897d00de 0x79a071c65111b9 0x25d2084c8a3186e 0x35a40bb82dd08b6) (w 0x218c34c850d100a 0x42408b84c90526 0x19444d480e31216 0x257c02385f700de))))) (q (q (q (q (w 0xe463d86d30076 0x1944115403b8066 0x256c3468d730d96 0x203a023c37f064e) (w 0x17e43fe8975175e 0x254458f85f71b12 0x1a242c08c5302ee 0x26a439686cb18a2)) (q (w 0x1be26a86110ca2 0x1ba42d7846d0b1d 0x34c10489910d5a 0x1f8c19d87fd01ce) (w 0x289c4a881df1b1e 0x6642c18975175e 0xbc41c1826f0452 0x24fc328806f06d2))) (q (q (w 0x1844023890b0526 0x17441f406f89aa 0x19d40eb84b70476 0x22fc31d822512a2) (w 0x1b3c344858102ee 0x38e35589a90d96 0x1a0454e84191109 0x38c32686590b92)) (q (w 0x27a4527897506d2 0x1fec4d0833b0e7a 0x2ae410588050ffa 0x242c037897d0bda) (w 0x13543088293008e 0x1bac305843080df 0x3040c9839f0d16 0x45c4518c7f186e)))) (q (q (q (w 0x25f42f6820b0762 0x1b3a071c64d0ca2 0x135430880e301d6 0x38c1c283f881c7) (w 0x18f42be871281c7 0x22fc47b867902ee 0x350441f82e10972 0x25f455c88050e22)) (q (w 0x2ae2073c3e90c16 0x180c42240eb93d6 0x25d40ef80eb12fa 0x184430380df01ce) (w 0x23ac45140e789aa 0x30c406c819d110a 0x17c26a861101be 0x36607389510c0e))) (q (q (w 0x178c2f6884512f9 0x1bc071890b01b2 0xe463d86d30076 0x149424a403b8066) (w 0x26a458f817711ee 0xc44328837b1876 0x125433b406f8c22 0x14644ba40d98cae)) (q (w 0x38e4a8862f0c76 0x40c02d88470981 0x38c33c84b7107e 0x3640bb8b1f0cb2) (w 0x25443b885250502 0x1bc4be86110622 0x16e34b813709aa 0x228c08b8b471215))))))) (q (q (q (q (q (q (w 0x3661888ba50326 0x1ad40ea80b318fd 0x2ce26a86110afa 0x5dc58f865901b1) (w 0x23dc26a86110166 0xdca02dc05b0622 0x196426040b38b02 0xd5c41f84b70cea)) (q (w 0x2cc0bb80e318ea 0xa044a8897d0622 0x149453184d50c22 0x178c1bc815b175e) (w 0x1a5c26a806f00b6 0x324299405b826e 0x1be3698c7b023e 0x2ce06b8aff121d))) (q (q (w 0x32632c82170741 0x32420c80b31109 0x56c037890b06fe 0x1be63d86d30bc6) (w 0x366616802b0ee1 0x32420c88850166 0x302059c37f108a 0x45c2998c371806)) (q (w 0x242c63d86d3023e 0x16c4af806f0166 0xe463d80330076 0x7bc15f406f8da6) (w 0x35cc2be88e902d6 0xd2c43481930e26 0x16d4042833f069a 0x1b4c02d895f00de)))) (q (q (q (w 0xe463d803b0066 0xfbc159853280b7 0x1a644018ab10846 0x25f4026807b1972) (w 0x2c6a037c6d312a2 0x15e41f783b91c12 0x32e402a80fd0062 0xb243b682b301f6)) (q (w 0x92c101822f06fe 0x56c4be895100de 0x228c36b85e306f6 0xc4416983650dde) (w 0x1ba018cc7b0da6 0x19c4040865101b2 0xa2c144803105fe 0xc663d83110da6))) (q (q (w 0x4fc03a882101f5 0x1014117408585fe 0xdec0ad806f0496 0xcdc19a80850bc6) (w 0xc4178826d074a 0x31ec18882d306ca 0x31040af890a8063 0x2160eb85e3048a)) (q (w 0x1014037822f04a5 0x276c06c826d010a 0xc441698365155a 0x218c018828305e2) (w 0xcc01d805b0526 0x1be369803918f6 0x275c5368bed0529 0xac28b80810402))))) (q (q (q (q (w 0xa0c136808500de 0xb4c1b280330062 0xa4c01d831110c6 0xe463d86d300b6) (w 0x20428883dc8063 0x166434c8cb9185a 0x5dc0da862d0ffa 0x15c42be8581038e)) (q (w 0x2ab438983a513b6 0x1bbc451819b05e2 0xb4c44280e506ca 0x8f40bb406f8622) (w 0x56c47b8043174a 0x75c30d40438622 0xdfc154890b0496 0x2aec2b8814e810b))) (q (q (w 0xbfc65c8379175e 0x2141d28283038e 0x39437788a30336 0xb4c0218771110a) (w 0x349c4ba40858622 0x1ff412689e906f2 0x8bc30d869903ae 0x1d407d82c91216)) (q (w 0x22140728771010a 0xb4c1b2804312a2 0x16041e540438622 0x2c7c4d4826502ee) (w 0x10c328837b108a 0x257c30882a100de 0x218c16983650062 0xec188805b0526)))) (q (q (q (w 0x1b4c01c8c7b0066 0x236c2fc89a28063 0xdec10d8aee8067 0xee0ad8c7c8073) (w 0x166c33885310ced 0x195401c82cb0bbe 0x4d2021c37b0436 0x16e33786750c3a)) (q (w 0x7f2037c2110145 0xb5c33c402f805e 0x24b2042c3790c7a 0x5e40ab801b1522) (w 0x1f64431401b82ea 0x2407d40a392be 0x2efa004c00f001a 0x262434284c504f2))) (q (q (w 0x1ac03a80ec801b 0xffc0f583b6801f 0x34c26c801480eb 0x2ce66c825a802b) (w 0xbfa060c63f0011 0x1062069c40500ea 0x22064c37f0192 0x1abc647843901d2)) (q (w 0xa94140800881b3 0x15f400440e38a22 0x22fc212800881cf 0x3a60ad831111ee) (w 0x64c1cf8ba50011 0x34a075c8f7070a 0x19e2069c0810592 0x12e403f80b904e2)))))) (q (q (q (q (q (w 0x3ac07480a90392 0x1fe0ad831111ee 0x2425c857f0391 0x196469f8b1f0cee) (w 0x23dc24d84c1165e 0x3b61a684c30002 0x22081c173138d 0x42632889a90252)) (q (w 0x10d4088c9a90011 0xbd418a4129991e 0xccc01c802d04da 0xb61bd85a10702) (w 0x19441bd8b1f0211 0x364c46a40398622 0x156209ac261071e 0xab4115413f8aea))) (q (q (w 0x1a4c4a586d10652 0x2784349844e8283 0x21320a7c9e70d1a 0x14120accc1b033a) (w 0x1db20a0ca730282 0x4425415d86fe 0x1de4436415f91ea 0x5ae47a888d18ae)) (q (w 0x2ef4647843501cd 0x5c6574890a81cf 0x21620b9c2e70e61 0x19642e941778002) (w 0x5dc48b417b8252 0x17c146800c82ef 0x11c6be89d8801b 0x3844283419986fe)))) (q (q (q (w 0x654005816c83cf 0x2e20b6c47f0826 0x23ac0b6407180e2 0x1ad438982630a0e) (w 0x1b3c32b8c5103aa 0x53c115419586fe 0x27843468049026a 0x1261c8850713ce)) (q (w 0x19ca09acacd18a9 0x6c40ac414f86f6 0x7e61bc8cf282b3 0x3a100c37d0509) (w 0x87c1ec82059b1a 0x29dc41c420986f6 0x77c05b421b9046 0x1f5c5ac825a816f))) (q (q (w 0xc2452c87590f06 0x1a842e74221877e 0x1fb43278bc3002a 0x153c2a388bd0ea2) (w 0x6241978274802b 0x1dcc390878d073a 0x107c2d4878b0f06 0x135c00a83eb0132)) (q (w 0x16741b7883d0442 0x219c4bd88a1096e 0xfc414780431aca 0x253c17383bf0c7e) (w 0x10e4484897310e6 0x36644e38c8f01b2 0xa8c4bf893b0d5e 0x15142c685950b26))))) (q (q (q (q (w 0x562a785470d72 0xfc40ff865512f5 0x253c021c63f0bce 0x36421c897310e6) (w 0x2662f189c7191e 0x10e44b9804310e5 0x10e2f189c7191e 0xa8c00a85450131)) (q (w 0x2d4c64a85d4802b 0x25740ffc5450313 0x257200ac2a3002a 0x2ed408342218312) (w 0x882112c4c901de 0x542a288830aa6 0x2d4c2be80c0802b 0x52060cc8f134a))) (q (q (w 0x21ca00acc4f0546 0x2f9c0b489071412 0x8862648509114e 0x52113c3eb0f21) (w 0x161402440158546 0x188c16e88728093 0x77c06888ee8453 0x1a2c0f3852081a3)) (q (w 0x2cd41c88d630d9a 0x1b540ff89868463 0x17e431c80608467 0x25cc51889e90b42) (w 0x253c1b18a770e12 0x25ec06c80df0362 0x220c36a8987002a 0x186119895d0aa6)))) (q (q (q (w 0x271c484866512e5 0x37c44180611b32 0x1514119895d0aa6 0x18636a8987002a) (w 0x34b4077806501f5 0x25742648c0109d6 0x1b544c3854509e6 0x142032c06110c2)) (q (w 0x25cc4a783bf101e 0x13cc04c89c701b2 0x1b544c380150a8a 0x154c441806110c2) (w 0x3044be406180ca 0x18459a86d50a8a 0x2ee4060895e80cb 0xbc2db40998a8a))) (q (q (w 0xbe6758689159e 0x26636a809900c1 0xbe3048639005d 0x8c2060c5450181) (w 0x2cdc3ae42318b0a 0x108c1f587510e3a 0x1e1c4588e1d0b26 0x1c243868a310e72)) (q (w 0x143c2f7805f027a 0x218c30481b10d36 0x24fc4c188d112ea 0x8ce2a785470182) (w 0x77c5c586851465 0x28c198423f8bd2 0x135411985a50182 0x89a120cdb90467)))))))) (q (q (q (q (q (q (q (w 0xf42c9841f10be 0x8fc3e889911562 0x74c5d7895111de 0x17a40ef8983026e) (w 0x34d42a3854f12ea 0x26411980c10482 0x5436a806100ca 0x2cd40058306802b)) (q (w 0x18653b8972807b 0x23f2032c2b70a25 0x31a427089550672 0x89e35389128133) (w 0x2d42119ca4910a9 0x244415188ef00be 0x2b340048917079e 0x15f42c083b90196))) (q (q (w 0x33544288c0902b2 0x2cd42a28919044e 0x89e4d682a082b3 0xfe211fc9b50b95) (w 0xdc475823f0aa2 0x1c5a113c2a1044e 0x89a11fc3eb07e6 0x8ca0acc1591772)) (q (w 0x5406081591772 0x36ea0acc1ff0183 0x5644ae81ff8aa6 0x5660608015123e) (w 0x6e425b80930429 0xd040b7817c842b 0x40400381c50122 0x24608b8908800f)))) (q (q (q (w 0xd4408b84051211 0x220c47588a110c2 0x247c0ac89870aae 0x21820b7c0c1002a) (w 0xd4438940918122 0xc24326812e82fb 0x28c452786cb0b36 0x1c1c1bf85bd16ea)) (q (w 0x75c0ec81dd0e12 0x45c1c5813d1212 0x8a409a897b0196 0x24ec4bf83db0c76) (w 0x2574110894f00be 0x22840ce85450aa2 0x220c00a891f11d6 0x2b946fd41358aae))) (q (q (w 0x25ec57989db0e6a 0x31720ecc1df1276 0x76411f89e515a6 0x3341bf86bb022a) (w 0xe2c48480cb01b6 0x4d44b981df022e 0x15242aa893b12fe 0x2574110894f00be)) (q (w 0x22840ce85450aa2 0x220c00a891f11d6 0xfc04341358aae 0x1c17780930176) (w 0x12ac41e81c505c2 0x15f42c081350946 0x247c475817d0baa 0x5bc110894f002a))))) (q (q (q (q (w 0x25742ab888310c2 0x15140ac89870aa2 0x1cb458f40078182 0x25ec01fc6510212) (w 0x253c00385e30bde 0x2574441816f0442 0x5644c385510aae 0x542a280c1123e)) (q (w 0x21e397883c800f 0x13ac69682770599 0x13cc4ae84c91802 0x15141aa8dc1026e) (w 0x13a46b48acc8177 0x220c2a9895d1802 0x33ac1aa868b0d62 0x247c09b854509e6))) (q (q (w 0x17a437e89088183 0xee44bd83d70b3a 0x32c0778225020e 0x30042758d2d09d2) (w 0x1514279895d0992 0x5448f8007026e 0x2ec060897303fe 0x5448f8007130e)) (q (w 0x132407c84ea802b 0x15442ab895d1106 0x4dc2a284f3002a 0x1e0038ce3000e) (w 0x97a00ac07905fd 0x64432181bf0076 0x64c1cf815110e6 0x5d42c2838509ea)))) (q (q (q (w 0x1c3c37888a1027a 0x1c4d5875b022e 0x220c06b81a70622 0x16140ca403b85ce) (w 0x1e40ad801480f3 0x85c083826d03d6 0xc9c34982fb05f2 0xc44100837d17a2)) (q (w 0x12dc0548070802b 0xa242ea8581020e 0xc8c2028abb05f6 0xdfc1b2807f0392) (w 0xc4400a849f039a 0x218401d8909167e 0x874192403b8072 0x159c2b0800880e3))) (q (q (w 0x2a6475803a80ff 0x24d40b485670011 0x32ca05dc5090442 0x2422054c8610152) (w 0xee01d80a90192 0x2a66478a530311 0x247c060c6d5130e 0x1bc404781788193)) (q (w 0x261c047c1170eb6 0x3244ae86d50a3a 0x35c48f81b1000e 0x27b2077c8611106) (w 0x53c05e847d08fe 0x21cc31f84b7017e 0x30cc64782810396 0x4f441e804d05be)))))) (q (q (q (q (q (w 0x6d44c387090262 0x3244ae85250daa 0x220c06b80ef1212 0xec48f81b1000e) (w 0x62205ec94f10c2 0x1e9469340bf8ad2 0x271c06f8973003a 0x323c05f8cb512ba)) (q (w 0x24ec00386d5130e 0x2f44a7891f0362 0x147200ec03b10c2 0x247c0d880d7011e) (w 0x1c6c3ab8812811f 0xe740ba826f057a 0x15c40c381830f26 0x2f606b813d006a))) (q (q (w 0x2bc06389f902f1 0x18c05e8599094e 0x242461988a1021e 0x4f401a8013011e) (w 0x18b40da876f0e12 0x1b544c380a912ba 0x24ec4bf800701ae 0xd620b891f0362)) (q (w 0x18e36a80d9130d 0x218400e80351106 0x346200ec03b123e 0xd651889e90ebe) (w 0x1c05481b512b9 0x69c02f813d0e12 0xfb436d403b81ae 0x389c3ef83670b9a)))) (q (q (q (w 0x25ec31a81570bde 0x1e41f4846f1142 0x242435e89730992 0xbac0ef81dd12ba) (w 0x5d40bc867f0d06 0x26ac5c881b51a56 0x293c70e803b130e 0x1c1c38c8a311022)) (q (w 0x253c02f813d0e12 0x69c49d897f000e 0x12e4109403b81ae 0x18e446d8679036a) (w 0x6fc16840798c16 0x2dc440f86d8815f 0x13425c80af1142 0x1c246a0813d107a))) (q (q (w 0x257403c8973006a 0x24ec00386b90152 0x247c01d80d7034e 0x1e6430801d1106) (w 0x1df4477845f0791 0x300c374897b0baa 0x5d425c80c31982 0x13c5ac86f1107a)) (q (w 0x1d643ad804d00b2 0x77c5c8838b00a6 0x1354015850912e6 0x105c06b893b000e) (w 0x2f62ea8432815f 0x30e30588bf0cf2 0x18c40bc80c504fd 0x1d143788a470c66))))) (q (q (q (q (w 0x25cc0ef8b910eb6 0x13c25c82e10186 0x308c6a0813d107a 0x2bc4ae81b50e12) (w 0x247c01d8079130e 0x69c00e893b000e 0xee430888301ae 0x24c41af82f90b4d)) (q (w 0x2b7203cc4b90c16 0x1bc40ba81550302 0x1e44b9848f0eb6 0x30cc450810f0dce) (w 0x23c41e804f1212 0xd8c6118d41027a 0x25740da876f0e12 0xe5c36a89870152))) (q (q (w 0x24ec4bf80070076 0x220c06b81a7003a 0x159c014403b90c2 0x2b3454d80090cce) (w 0x1b3c34486b50cae 0x18f4048837f03aa 0x23ac450801d0e26 0x12ac04340298076)) (q (w 0x159c31d83db0946 0xa42b885d50b32 0x22840ce894f000e 0x1f0c430803b11d6) (w 0x77c1c540298e22 0x4f40148973009f 0x67400e894f00be 0x218401d88eb1142)))) (q (q (q (w 0x1e62c08d748053 0x32bc0ea8e110a41 0x15f40f1408786fe 0xfa403c80870baa) (w 0x228408b890906fe 0x21e430803b11d6 0x1efc05a81850b31 0x12ac60a873b0dfe)) (q (w 0xef42ba823e811f 0x2bcc1ab84230b32 0x1d6c39c87870f7e 0x23c15d891d0eb2) (w 0x3340ce805f0956 0x45408b85f503be 0x1872047c0db17ea 0x10645478d73145e))) (q (q (w 0xdfc047883d05c2 0x21c4b981171212 0x23ac45080290196 0x7449d897f000e) (w 0x247c430894f0076 0xd8c0da87088053 0x37c47588a1033a 0x1c48f802912ba)) (q (w 0xa6430801d0076 0x32d44ae89c700c1 0x1b544c38c8f0152 0x74430894f0052) (w 0x2f42df40298076 0xee456c81d70a82 0x27a426f84e50d0a 0x182c06f80071462))))))) (q (q (q (q (q (q (w 0x12e417080c280c3 0x1843848d41107a 0x175469f406181be 0x13420c837f05de) (w 0x350409e8909107a 0x25cc01a8709022e 0x23ac450819d00c2 0x247c05d895d01be)) (q (w 0xec00e8861000e 0xec01480630052 0xa61968882803b 0xe8a01ac53f020d) (w 0xee27981371802 0x20a026c0fd0759 0x1a2c0a040618b02 0x14442c28391139e))) (q (q (w 0x291c037831c8107 0x16643ad8761094a 0xb9c316851d036a 0xfac4e0406f81ca) (w 0xeec3408c1d0b9a 0x291c2728a9d0782 0x6d428e87d70eb6 0x9dc01d408781ca)) (q (w 0x13cc09b8c01123e 0xbdc0114091803a 0x3004264804d0076 0x8e00e84f3026e) (w 0x25cc1e183e71951 0x13cc60080910046 0x247c4a7801d026e 0x8ba011c90912f6)))) (q (q (q (w 0xee12682ff00d6 0x17543df8cbf03f1 0xc34389875b0ae2 0xde401d81d703da) (w 0x2424173801d000e 0x49c374403b8622 0x121c0ab81530892 0x293c3c3863102ea)) (q (w 0x1e6c3d087cd0e3e 0xefc2f381e50f4a 0x25cc0fd859d1a4e 0x34344c383650076) (w 0xc4437788a10336 0x7449d897f000e 0x39448f890912f6 0x17bc043403b9106))) (q (q (w 0x257401d806b8416 0x25fc003897b0046 0x8e484894f1106 0x257201dc039123d) (w 0x1f8c4b940878152 0x21c07280330123 0xce48f894f1106 0x2ed4114804d0069)) (q (w 0x132427981371802 0x22c04488ec806b 0xbc2026c05d15f6 0x12dc1d286750516) (w 0x554026883d038e 0x25fc52f817502a6 0x1bc43ac87391276 0x1360cd8b490eb6))))) (q (q (q (q (w 0x2402680cb1911 0x352c6b889a91142 0xd44b986510e5a 0x1c27984c91802) (w 0x261c441801d026e 0x25cc2fc803e806b 0x261c01a895d09c6 0x2424011803b0066)) (q (w 0x8e48f894f1106 0x13cc60083d70565 0x544504033826e 0x12400e831701ba) (w 0x374450837d1afa 0xc5c4a7803312ba 0xf5c0234015803a 0x82409b84f31802))) (q (q (w 0x2282019c01d002a 0xcc4ae80dd18e2 0xc5c00a831b05b2 0x247c4a7801d0046) (w 0xdbc2b8806e802b 0x64c1f188a1177a 0x25fc31c85bf03da 0x13941dc81ab072e)) (q (w 0x291c693897306f2 0x1c4a7851d0eb6 0x54060895d01ca 0x2574627806b1106) (w 0x253c4bf80070182 0x8e4bd80151106 0xce0a680950809 0x12ea01ac0c10029)))) (q (q (q (w 0x7b417f847300f6 0xb5c1bc89c7010a 0x2fe42528aaa8077 0x5e461e815708de) (w 0x1c7c3c38b5902ea 0xefc2f387a50f42 0x228401d89731a4e 0x24ec35c8c8f1866)) (q (w 0x313c202826f129e 0x257407281ab12f6 0x540118909006a 0xee003801d1106) (w 0x7f405c86690b7d 0x8ac41e80050082 0x166419484ab133a 0xb0417c847708fa))) (q (q (w 0x7dc1368bdf0ae2 0x1abc0038a430f26 0x271c31c8c33191e 0x2cf41f08b2a807f) (w 0x21cc11e80a5000a 0xc9436381e6808f 0x9ac348868f0162 0x11c23b84730b7a)) (q (w 0x271c461803f0506 0x6ac1cb8c8f0c72 0x18b400e80231212 0xec4bd83df12e6) (w 0x25740728015129e 0x546278883006a 0xda40328b1e8047 0x194461a895d0472)))))) (q (q (q (q (q (w 0x220c0d580230152 0xd600a8c4f002a 0xdec01a82091211 0x24201ac023003a) (w 0x2a44ae810301ca 0xd4011894f1106 0x263200ac015189e 0xd941178005114e)) (q (w 0x94c07480d31a1a 0x14440ad83110102 0x8e48f801d002a 0x14bc1b887d70dc5) (w 0x18c43198de3024e 0x261c0708b890bd2 0x352c05489731142 0x220c00e84d50056))) (q (q (w 0x7f201ac015082e 0x10c42a083dd004a 0xda403c828110e6 0x14743a9899b1bc6) (w 0x39433289730c16 0x664484803512ba 0x1444441891f0046 0x8e4bd801d002a)) (q (w 0x1d2c37080890589 0xe74139873f0e86 0xdbc0aa81530422 0x96173820f028a) (w 0x1d542598b6d1279 0x14442c28a0101c6 0x5e201ac08102b6 0x1bc43b78175004a)))) (q (q (q (w 0x1d4c3ad8a311336 0x3044ae80e50a3a 0x6ac4bf893b000e 0xcc43940259106) (w 0xf640308281133a 0xd445080251212 0x144420b815b0102 0xe5c4bd801d002a)) (q (w 0x2b141ee40258046 0x16144e780e30eaa 0x25cc4cd8b131142 0x39428e86650ea6) (w 0x220c10580c112ba 0xce00e80150a22 0x22fc03e8283049d 0x2a5a01ac3dd0a82))) (q (q (w 0x1f7c50586e50572 0x9ec31b815502a6 0x1bc44f2817502f2 0x1d6c1e3873916b2) (w 0x17a424780d10eb2 0x219c01a897303be 0x24ec35c86af0c7e 0x39422f839712fe)) (q (w 0x21cc060895d189e 0x18414088a11986 0x9401989090106 0x1c4bd80230356) (w 0x5428884171106 0x330c21d4023803a 0x33846458cdb0d1e 0x8c3018403004b))))) (q (q (q (q (w 0x5600e80150a22 0x247c00a83a70039 0xfcc1f5813e8047 0x28d421185990776) (w 0x1d944f487870f7e 0x1742f787610ec6 0xa019c19f0956 0x1bcc11d817303ba)) (q (w 0x4842cc87c30e7a 0xcc6f18127030e 0x17bc02e84ab033e 0xb8416940038416) (w 0xe4ae8003107a 0x24ec00384f30a1a 0x23ac450813712fe 0x740e187411212))) (q (q (w 0x13241614033802a 0xcc00181c301f2 0x23ac45087411212 0x13cc48f81c30046) (w 0x4dc4bf893b000e 0x253c4bd8015003a 0xce5fd8c4e8007 0x264452787850165)) (q (w 0x1ee43db87bb13d2 0x250425185710b32 0xefc1f8834910ce 0x21cc4b9845f0c7e) (w 0x32d421c8043138e 0x261c3578c8f1b32 0x5201ac6d51276 0x2fc62740338066)))) (q (q (q (w 0xd4001801512ba 0x1c01988a10342 0xe5c4a7897b002a 0x3dc00a40038006) (w 0x10c45094033803a 0x59c2148725163e 0x21fc0a3893d09a2 0xa0407a88730066)) (q (w 0x70c288841700c2 0xc00a891f003a 0xc03180148067 0x297458f40038066) (w 0x313c3288c350472 0x8e001802306f6 0x13cc2fa80b700a1 0x253c011801d000e))) (q (q (w 0xc39682d28047 0xce48f801d002a 0x5400e8d83189d 0x40c4c340158066) (w 0x257401189730daa 0x560198003002a 0x180c20185110049 0xe00e8003002a)) (q (w 0x1bd200aca8909c9 0x7606f81a5036a 0x21ea011c56d11f9 0x225a012c89b065a) (w 0x119c17f4033936a 0xa8c0014035849a 0x21f406b85f08077 0x2ee4001403f878a))))))))) (q (q (q (q (q (q (q (q (w 0x11e02f804e8087 0x1da2024ca771201 0x674023404d9772 0x1ad40b68506809f) (w 0x274c1c282630d16 0x23ac0c9858509ea 0x209c0194051966a 0x2402019c11700a2)) (q (w 0x8c40b588fd09c6 0x12447e405182fe 0x255402788968093 0x1c240ce813c809f) (w 0x13c53b81b51136 0x23c41a406180be 0x249c4aa88970602 0x12403080df1af6))) (q (q (w 0x28c01981b300a2 0x343404d84f31652 0x71420d884a8067 0x86c462845b05c2) (w 0x29e407f81fb0fa6 0x2154594885903be 0x1c021803310b6 0xc04d803b166a)) (q (w 0xcc594804c8067 0x25f2019c0030076 0x2fec43e403b8daa 0x45c379889d0a3a) (w 0x255c06f8d270f4a 0x10e4a4896d1206 0x1aa2026cbff11f9 0x349c3d287670de6)))) (q (q (q (w 0x225444d889f0236 0x14606f82e7022e 0x132030c92d02f1 0xc27980991bda) (w 0x1d846f188fa809b 0xda400e81b500be 0x37c5fd8bd70f92 0x14402488fa80c7)) (q (w 0x1a7c021804d00c6 0xa8c5dc8b350b16 0xc00380331652 0x12602789428087) (w 0x1d6c37d86f100c1 0x17a400c848f16e2 0x248c4a48947112a 0x6d402c805f0e12))) (q (q (w 0x1243e4801d0026 0x10c1188d9903ea 0xa8c5dc81b1166a 0x1c00180331652) (w 0x332436a80a28027 0x2ee41518b290026 0x218a009c0030066 0x191455b40198daa)) (q (w 0x1f4c3e886f3148e 0xa8c594885914f2 0x21544298b3510b6 0xc00380131772) (w 0xc67180031872 0x1e59389688007 0x2341fa40138006 0xc1578968803b))))) (q (q (q (q (w 0x20f412f83428067 0x127c22e81bf05ca 0xc9c10b84191106 0x47c484837d0622) (w 0xc4b4891f10c2 0x1e1c6de800c8087 0x1c343708a311332 0x77425487090e0e)) (q (w 0x69c1c582c7027a 0x1262f7805f07de 0x13625581af058d 0x21cc49e8215107a) (w 0x2c2427a839f0556 0x25fc49d80491106 0x25a41f7852306fa 0x17bc430805f0006))) (q (q (w 0x18745474049929e 0xe7c43986a3061e 0x32c06b888309ea 0x148c1be88610092) (w 0x474021897b0006 0x218408f89090226 0x10e001891f12d2 0x77c024c10d12e5)) (q (w 0xc06b81a70716 0x13e430894f00be 0xe3415a86910141 0xdf420c86550446) (w 0x58c200836c80a3 0x6e41be82e10e4a 0xb8c027888300a2 0x47c484837d0086)))) (q (q (q (w 0x247c001896910c2 0x1b34346845c8087 0x1e6c4cc89890ae2 0x218408f8909036e) (w 0x25ec0018969097e 0x47c484837d129e 0x257448f896910c2 0x122027c0030086)) (q (w 0x257402782e314ee 0x47c484837d0086 0x21840018969129e 0x10c42024043923e) (w 0xdf427a839f10e6 0xcc021891f02b6 0x3540d48a5e8093 0x1c3c378805913ca))) (q (q (w 0x1d6c1c5805316b2 0x44c06b8b910eb2 0x4c027c1df034e 0x218400189691276) (w 0x25cc014804912f6 0xa6021891f0056 0x11bc0ba852d0891 0x13c0f4817908c6)) (q (w 0x1c7c2a881a7003e 0x1c446a089e90f72 0x6b43d286f31c3a 0x1e6c4cc898b01be) (w 0x106200fc4bf036e 0x2de40b0818d013e 0xb840df801f1106 0x1c446a0883d0972)))))) (q (q (q (q (q (w 0x257406f81b70f4a 0x24ec4bd80490052 0xdf4021841712fe 0x25a4430891f0066) (w 0x7cc42240298006 0x10c20b891f0052 0x46443040298066 0xc4b480291142)) (q (w 0xa436a80068053 0xa620880078006 0x25744dd86271105 0x10e170815c8067) (w 0xfbc2f78e091a45 0x32c67a87dc8093 0xb94101814b1706 0x24f44ad8d2f00da))) (q (q (w 0x193432b8bcb1ba2 0x77c2f486cb0d9a 0x26ec01589731526 0xc4bd841712ba) (w 0xae00382c906fe 0x63c03b8e171279 0x247a028c1bd1362 0x178c45540598052)) (q (w 0x155c25582ff0b32 0x3c101883d0506 0x10140ae8883032e 0xe9c24f82c91a5e) (w 0x24242bc800712f6 0xc4400189690256 0x101c10f8204801f 0x4ac4848311001e)))) (q (q (q (w 0x253c00980591142 0x1c48f800312d2 0xb2403a8404801f 0xa4450812b1212) (w 0x204188815b05fe 0x1c0018969001e 0xd84691400f923e 0x12ac02e83ef0bde)) (q (w 0xcdc4bd81910ae2 0xb84392872d107a 0x22840de86ef070a 0x25a44a780070256) (w 0x12ac02440138006 0x1262f78e088053 0x15c44bd805d0051 0x80c36689db107a))) (q (q (w 0x34bc1bf80430d1a 0x253c009890912b6 0x247c003800312d2 0x155c0194013801e) (w 0x14465840298aa2 0x6b460589bb167e 0xce20b8969130e 0x36a46e585170215)) (q (w 0x272c053800b000a 0xb8439282cf066e 0x6f437784f5065a 0x13e40ee801c800b) (w 0x1c7c4cc830d02f2 0x3943d2879b0de6 0xac29384bf153a 0x67c16988731106))))) (q (q (q (q (w 0x1c94599865712f6 0x1b3436589db107a 0x10c172868d05f2 0x4ac484895b06fe) (w 0x1445085790246 0x4c20b80330052 0xc4b4897f001e 0x25a44a6891f000e)) (q (w 0x47c48140058006 0x14a003cb35015a 0x9c48d400b83ba 0x9c490400f90ba) (w 0x9c48b401390c6 0x9c489401d90b2 0x50c42b402990aa 0xce0dd896a8057))) (q (q (w 0x3172021c0271a61 0x9c48840518f02 0x9c447405390a6 0x210a02cc12b0276) (w 0x2152013c88f004e 0xc02a40238046 0x2b344928a3c80bb 0xac41c88d630012)) (q (w 0xcc36a805c80c3 0x1202ec0050006 0xc13440638546 0x29bc4894065800a) (w 0x12035c09b1222 0x10a003c05d000e 0x10e20b8235192a 0x162c6de800b0dc1)))) (q (q (q (w 0x1eb4006406d920a 0x1f743ed86f31562 0x1f54365400d8bde 0x28f2037c6890b36) (w 0x21b203ac009159a 0x1d4480804f065a 0x474036800d00de 0x24142f7858b0226)) (q (w 0xe7c004804308be 0x46444684f517b2 0x1402e8063023e 0x32dc20c40438006) (w 0x20bc4368093096e 0x13e0cb81af034e 0x2402780431a61 0x22345ec84f5073e))) (q (q (w 0x1c08f811911ea 0x17409b80050006 0x1b5411a4007882e 0x2744368bfb0087) (w 0x4644468b291202 0x17c02e8005023e 0x23d2003c063000e 0x346c47d404f823e)) (q (w 0x14003805d023e 0x2f44172803e800f 0x4dc08c889d065a 0x2ca44b6806300ba) (w 0xfe0028b35000e 0x142b4835d005d 0x2cd401f8918805f 0x38c43be403f800a))))))) (q (q (q (q (q (q (w 0x4f43868787079a 0x35c0d380470016 0x2e1f785ef00be 0x1341ea8b290db9) (w 0x141f785ef00be 0x174031811917b2 0x22036c007062e 0x25c5a0406f97a6)) (q (w 0x34410183b90652 0x32dc037891706a6 0x2403f84b70126 0xac41c88d63008a) (w 0x1b4447883110de 0x17bc02f8007009a 0x174031811907de 0x965948024808b))) (q (q (w 0xe446b1807f00c1 0x94447886f122e 0xc5c5ec8326804b 0x29f432683a0809b) (w 0x2422f8dbd001a 0x223c15883911ac6 0x80c10686e1009a 0x36c066802506a6)) (q (w 0x17c00580450196 0x1400384171456 0x18c01f81190006 0x188449c400d80ba) (w 0x1401f83ef001a 0x24ba006c06300ba 0x17bc5948783101e 0x2cd41d489330fe6)))) (q (q (q (w 0x34002806300ba 0x3332006c00500d6 0x135409b80050006 0x10da01fc00d004b) (w 0xb6c20a81fd00e6 0x22fc034854107a2 0xe446b182b10012 0x1c0318b350006)) (q (w 0x11625c80050c2a 0x167468c8dd5025d 0x11432689170bd2 0x12e408c888f0e52) (w 0x2d646a08e1d1062 0x1e8438886f3149e 0x6dc43787a50f36 0x3406f8063003e))) (q (q (w 0x244430a890d002e 0x2cd401f809b1232 0xea006c05d000a 0x358c1588009192a) (w 0x2cd400680070722 0x2cd402e8299000a 0x1459a8957000a 0x174031800b002f)) (q (w 0x271c0678abc8017 0x25a00fc865110a 0x40416381fd0946 0x2403081330196) (w 0xac46b18acd00fe 0x7c01788a302e2 0x17c00383170c12 0x21ea00fc00500c6))))) (q (q (q (q (w 0x1c00f89751b32 0x1b5408c81b10016 0x3400b85ef07de 0xc515805d00c6) (w 0x2e20b8007000a 0x1bcc5f88e270ded 0xa34607401f8e7a 0x1fbc00f878b0fba)) (q (w 0x81c10680db0dd2 0xd4c31080470226 0x6c402f800b0b3a 0xfbc03185ef001a) (w 0xc2a005c05d002e 0xeac2e385cd0ae2 0xe443c08999149e 0xea41d788910fe6))) (q (q (w 0x17bc1f781190016 0x1c031805d002e 0x3254664400b804a 0xe441588d630012) (w 0x140038a6f001a 0x4dc53782590016 0x1e002805d0016 0x194005c6d50c21)) (q (w 0x1e0068003000e 0x15c03a83530039 0x36f44e8829b0d12 0xc01581d30ae2) (w 0x1c056820b001e 0xe141cf800908be 0xff2006c4f5000a 0xf0c541801d03ae)))) (q (q (q (w 0x2400683610ea6 0x16427a8385073e 0xac00280ad07de 0x36003884d0006) (w 0x1ef453e8df10b31 0x108c3c08787149e 0x277441185570956 0x105c19681bf1082)) (q (w 0x3e0cb83ef0bde 0x264411586250fe1 0xd1c5e587d7064e 0x1064326865714fa) (w 0x1a340ea8d730d96 0x3c01385790646 0x341400981df074a 0x2ca434e8d0d003a))) (q (q (w 0x2134006884b06fe 0x17bc001802b166a 0x35bc0038005015a 0x18c00280070052) (w 0x1c0328018801b 0x4e002800d1ade 0x3400982690015 0x12005c003000a)) (q (w 0x1c00589bd0d3e 0x366b7884c8017 0x15dc52787870765 0x1e9c3cd87a10ae6) (w 0x741f785e7156e 0x154425f81d3015a 0x1459486d5035a 0xc003802b035a)))))) (q (q (q (q (q (w 0x74442640138016 0x2c00280130136 0x5e00180070056 0x1c0098d3500a5) (w 0x6b436a8017000a 0xc003802b0016 0x1610b83208007 0x122001c0310005)) (q (w 0x1e5278b771be2 0x2e6de84f70f39 0x261a009c00302f5 0xfda00bc0310c52) (w 0x4c00b4019807a 0x2ca401889870272 0x760e08856802f 0x247a00fc03110c1))) (q (q (w 0x1b5400b40258062 0xc000891f004f 0x32ca014c01f0062 0x1a24324402f91d6) (w 0x64c1cf8009159a 0xc1c284f513a6 0x5c36a891f1966 0xc44b480310052)) (q (w 0x3c200bc029023e 0xc448482f3004e 0x108200bc003002e 0x1ccc02b823b0042) (w 0x2ca400b40218f02 0xbcc2858018802f 0x1b540a440198006 0x76001801d0026)))) (q (q (q (w 0xc44308001123d 0x2534001801d004f 0x7600180270062 0x6b44c3817b12d1) (w 0x5c4ae86d5004f 0x90a014c0030062 0x74014891f005e 0x2572017c0311212)) (q (w 0x1b540018017004e 0x64c16c80ea804f 0x17544b4403b9142 0xd4154811f1a7e) (w 0xbfc1268041005a 0xccc1bc83110346 0xb600180171212 0x90c30581170075))) (q (q (w 0x744848027123e 0x273c45040358062 0x27a459884bd022e 0xd8c08f870912d2) (w 0x14946868987005a 0x69c013891f006a 0x4dc01788830ab6 0x242400b895d003a)) (q (w 0xca00bcb290062 0xc44ae401d835a 0xb60018314804f 0x3ca017c0030695) (w 0xc08240338006 0xee00182f2806b 0x181a01ec0030981 0xc295403f8006))))) (q (q (q (q (w 0x11600186008083 0xd62023c0030d7d 0xc3e740498006 0x14e00184fa809b) (w 0xd1202bc0030459 0xc12b40598006 0x186001849a80bb 0xa4a031c00306ed)) (q (w 0xc25040658006 0x1ae001864680d3 0x23a2036c0031645 0xc0a4406f8006) (w 0x1d6001834c80e7 0x203bc0030e09 0xc0f840018006 0x1ee00181ee80f3))) (q (q (w 0x3b203ec0030869 0xc189407f8006 0x20e00183fa8103 0x5da042c00301cd) (w 0xc09440878006 0xe001815e8113 0x1b540188013130d 0xa659480288027)) (q (w 0x22e489800110a9 0x5a046c001003d 0x2ca40148025007e 0xcc01a80fa802f) (w 0xd403d802c8053 0xce36a8072805b 0x25ca01acd6f10a5 0x4447407b8062)))) (q (q (q (w 0x18c5d1408f9086 0x1f5c2ae81e113d2 0x18e1cd8a81070e 0x24648f800110c1) (w 0xaa03dc01700f5 0x4401880938152 0x1a43bb409580e6 0x323c03e86c70012)) (q (w 0x1aa034c089010a 0x1241c980090afe 0x1340344009992a 0x3ec0228b068093) (w 0xec1c78004808b 0x1c40148044800b 0x1401d802d00b2 0xc40098968800b))) (q (q (w 0x4e1518031129a 0x116188815b00fd 0x4c018891f129e 0x1660178192809b) (w 0x13f403382190095 0x103c62a84e90052 0xb425b805b17e6 0x35cc389868d0baa)) (q (w 0x72401e802f0cb2 0x168c03b807500b2 0x4dc26480a90072 0x4c48f80610122) (w 0x2444848243002e 0x13420b80130062 0x87c1924029804e 0xfc002402d8076)))))))) (q (q (q (q (w 0x9c014802d0b46 0x11448f4005802e 0x6a014c0130062 0x2d642438c3d138a) (w 0x1e8438f8a4f0f0e 0x7ec05587a50f36 0x156c44181c91a4e 0x15442ce85e700ea)) (q (w 0x261c0cb897b1142 0x3434030803900b2 0x247c09b893b12fe 0x25cc1df80130122) (w 0x253c00b80050062 0x24412180310052 0x20401889090026 0xa8c0098031123e))) (q (q (w 0x4e0eb806e800b 0x6e04a8a6f0069 0x9c42a8d351285 0x6c36a80248053) (w 0x1a7a00dc08d0052 0x6e00d8697137a 0x96002801700ad 0x242400d8029823e)) (q (w 0x261a016c03114de 0xc436a8a6f0082 0xfc48f402f805a 0xb4018802f14de) (w 0x140088056805b 0x1a1c6648011802e 0xb4018894f0036 0x6c1b580268037)))) (q (q (q (w 0x253404980328037 0x124019402d9ade 0x2cd42d1812b0056 0xb4425884310c2) (w 0xca015c017072e 0xae018802b0012 0xae01580410065 0x1400b804300ad)) (q (w 0x1e2008c02b0022 0x1402b86d50232 0xe4402e402d802e 0x460158011005a) (w 0x4ac0478385001d 0x2134030869f18d2 0x2446b780ad00da 0x6c00180870062))) (w 0x3e00b80050022 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581209),(1,100059853537304),(2,40),(3,1022595900263542487879336140838),(4,16980287647),(5,8032646323752204294814245057011778),(6,1121513418089037848),(7,117110202859544),(8,1744961),(9,16845537317),(10,257519336601517054287587475464),(11,229),(12,9187446939737511723049),(13,688200),(14,136903559970901),(15,16644243480),(16,124523196671875395038265349),(17,1121512861085384728),(18,704537),(19,16644735060),(20,450585),(24,121),(25,16911966232),(27,1135023666544484406),(29,1499315),(30,1581230),(31,1581239),(35,100063880151094),(36,139103389278400),(39,864791189852258329),(40,124523196703402243643482137),(41,1121521666507858103),(42,14362001472),(43,125350097264665),(48,1581216),(49,170158465513752714999365605599539802480678),(50,12953026584),(57,16912449560),(58,1581213),(61,2031716),(65,1121514519010926725),(67,125351036977176),(68,16980492503),(69,116553870213144),(72,136347495432216),(77,16711688264),(86,136896043286552),(136,130856313798860),(178,6715317487940734992405),(231,421967749342211455522532582621320701116420),(281,1135023664531218456),(298,30528771529025052471492625),(307,76171108074121928813805710),(318,13134568225872584286281),(328,1000349247404609903721594560550),(333,1787976885251530756),(461,108202661339699891323461673),(558,824256594182668313),(624,116556286443604),(709,1491011),(721,15436906723),(829,37178453918299661143810121),(851,1135012665455452224),(883,1823994134176776196),(926,3547433),(947,3547447),(982,3514711),(1049,16711753921),(1190,136347495620673),(1197,12953510066),(1212,1121512868870815831),(1220,12618036868861838114889),(1223,14899601567),(1257,137453383458975),(1262,900803498021822473),(1298,1116992771199787033),(1301,9187442435589269807188),(1319,3383655),(1344,31133566511758590756855849),(1368,3514697),(1376,8412616117598292582454),(1402,100066162040857),(1415,14899749047),(1434,2040039),(1452,3481957),(1499,3136275292689568866329),(1588,1121515609998917656),(1649,16711868569),(1666,15637946545),(1670,2072769),(1677,2040009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755963 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x142015ca250049 0x20bc1f780070956 0x99c101811f1206 0xf432c898f0316) (w 0xe1403a81bf0bc6 0x2cd402780610d3a 0x9457a80090056 0x6c00780050062)) (q (w 0x256c00640078022 0xec00880310122 0x20c00c4009800e 0x3601f891f000a) (w 0x3402a803b08b9 0x4400380090062 0x76c0e7831c800f 0xa444c482370d0a))) (q (q (w 0x8414d86e70016 0x1d9c39e8ab10f5a 0x4b43ee87db149e 0x31a41cd83ef024a) (w 0x249c4ac80270d3e 0x138410589550bce 0x22c00b80050062 0x13cc02b40098052)) (q (w 0x23f40118a2b0017 0x105c00380270012 0x1e00280170036 0x26488800110a5) (w 0x168a006c4d5000d 0x1cc02480890ca2 0x247c4b480250daa 0x247c4a680170062)))) (q (q (q (w 0x15c019400f8062 0x12400b800509e6 0x5c0078b350b46 0x15c671884c8023) (w 0x5c008800f09e6 0x1b5400e4011800a 0x66003800f0022 0x1a9c5408d1b1221)) (q (w 0x246448b801d0d72 0x4448a800f166a 0x5c00280070032 0xc5c2c58062801f) (w 0x1400385e90416 0x661cb800e8023 0x7a000c001001d 0x3c20b809b004a))) (q (q (w 0x26c00f811f0002 0x6e000800f082e 0x12dc25886670221 0x8632c803c803b) (w 0x205c35e4023801e 0x17d413e867b16b2 0x4a012c005000e 0x5412a89d30196)) (q (w 0x744ee88230392 0x9431786750946 0x15403a8d050046 0xefc2fa801100c2) (w 0x24119869d015a 0x21c0328d0d003e 0x14003800f0036 0x5c00c800d0002))))) (q (q (q (w 0x2edc03a88828013 0x6c03d894f077e 0x1c00780310012 0x2c28f4011800a) (w 0x6c00480110d3e 0x3400280170002 0x3c01f80028013 0x2422001c0190012)) (q (w 0x240078031007e 0x3a008cb350017 0x14c587401380ea 0x6e007800b002e) (w 0x18bc25180210ce9 0xdc0b28025002a 0x240c48080471582 0x341468680130036))) (q (w 0x105c02f869d0bc6 0xc007809b00aa 0x40038009000a 0x4400c8017001a) (w 0x2c00089790016 0x3c0058833001a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h28 h44 h48 h58 h59 h64 h81 h92 h94 h112 h120 h122 h123 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z934 u81 81),Z1798,(R u120 Z2678 120)⟩,⟨⟨Z187,Z3956,Z187,Z187⟩,(R u85 Z1106 85),Z1957,(R u57 Z2926 57)⟩,⟨⟨Z503,Z4057,Z503,Z503⟩,Z1288,(R (R Z2219 u75 75) u123 123),Z3412⟩,⟨⟨(R u11 Z736 11),Z4157,(R u11 Z736 11),(R u11 Z736 11)⟩,Z1587,(R u127 Z2425 127),Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3892,(R u1 Z45 1),(R u1 Z45 1)⟩,Z972,(R Z1842 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z343,Z3978,Z343,Z343⟩,(R u21 Z1145 21),(R u101 Z2000 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u11 Z524 11),Z4077,(R u11 Z524 11),(R u11 Z524 11)⟩,(R (R Z1389 u92 92) u123 123),(R Z2272 u112 112),Z3467⟩,⟨(R u48 Z787 48),(R u94 Z1635 94),(R u121 Z2516 121),Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1016,(R u37 Z1875 37),(R u120 Z2794 120)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4018,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,Z1194,(R u57 Z2070 57),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z604,Z4100,Z604,Z604⟩,(R u94 Z1529 94),(R u101 Z2317 101),Z3519⟩,⟨Z814,Z1727,Z2594,Z3763⟩⟩,⟨⟨⟨Z163,Z3937,Z163,Z163⟩,(R u85 Z1060 85),(R u37 Z1906 37),(R u120 Z2886 120)⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,(R u120 Z1228 120),(R (R Z2141 u44 44) u58 58),Z3321⟩,⟨⟨Z645,Z4125,Z645,Z645⟩,(R u94 Z1549 94),Z2362,Z3574⟩,⟨Z899,Z1760,(R Z2646 u123 123),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,Z1808,(R u120 Z2684 120)⟩,⟨⟨Z258,Z3963,Z258,Z258⟩,(R u94 (R u85 Z1110 85) 94),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨Z508,Z4062,Z508,Z508⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2251,Z3433⟩,⟨Z748,(R u127 Z1592 127),(R Z2430 u112 112),Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3898,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z983 u81 81),Z1854,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3985,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1166 85),(R u48 Z2022 48),(R u57 Z3112 57)⟩,⟨⟨(R u11 Z530 11),Z4082,(R u11 Z530 11),(R u11 Z530 11)⟩,(R (R Z1393 u75 75) u123 123),(R u37 Z2278 37),Z3495⟩,⟨(R u48 Z792 48),(R u37 (R u1 Z1666 1) 37),(R Z2562 u58 58),Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3923,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1031,(R u37 (R Z1888 u5 5) 37),Z2798⟩,⟨⟨(R Z455 u75 75),Z4022,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1213,(R u121 Z2093 121),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4107,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,(R u94 Z1536 94),(R u48 Z2332 48),Z3525⟩,⟨(R Z825 u112 112),Z1734,(R Z2616 u59 59),Z3775⟩⟩,⟨⟨⟨Z174,Z3943,Z174,Z174⟩,(R u85 Z1068 85),(R u37 Z1911 37),(R u120 Z2892 120)⟩,⟨⟨Z480,Z4042,Z480,Z480⟩,(R u57 Z1242 57),(R Z2164 u122 122),Z3327⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,Z1553,Z2374,Z3589⟩,⟨Z920,Z1770,Z2651,Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3874,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z956,Z1813,Z2688⟩,⟨⟨Z284,Z3967,Z284,Z284⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨⟨(R u11 Z515 11),Z4067,(R u11 Z515 11),(R u11 Z515 11)⟩,Z1322,Z2258,Z3439⟩,⟨(R Z773 u75 75),(R u127 Z1598 127),(R u64 (R u48 Z2443 48) 64),Z3665⟩⟩,⟨⟨⟨Z87,Z3903,Z87,Z87⟩,Z989,Z1862,Z2770⟩,⟨⟨Z370,Z3995,Z370,Z370⟩,(R u85 Z1170 85),(R u120 Z2047 120),(R u121 Z3137 121)⟩,⟨⟨(R u11 Z534 11),Z4088,(R u11 Z534 11),(R u11 Z534 11)⟩,(R Z1470 u30 30),(R u37 Z2291 37),Z3506⟩,⟨(R u48 Z796 48),(R u101 (R u65 Z1692 65) 101),Z2580,Z3733⟩⟩,⟨⟨⟨Z151,Z3927,Z151,Z151⟩,(R Z1039 u92 92),(R u101 Z1892 101),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z465,Z4027,Z465,Z465⟩,(R u120 Z1218 120),(R u121 Z2106 121),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,(R u94 Z1540 94),(R u48 Z2341 48),Z3560⟩,⟨(R u21 (R u1 Z842 1) 21),Z1750,Z2626,Z3782⟩⟩,⟨⟨⟨Z179,Z3947,Z179,Z179⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z492,Z4047,Z492,Z492⟩,Z1256,(R Z2169 u122 122),Z3337⟩,⟨⟨Z671,Z4143,Z671,Z671⟩,Z1565,Z2382,Z3616⟩,⟨Z924,Z1774,Z2661,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,Z1819,(R u120 Z2692 120)⟩,⟨⟨Z309,Z3971,Z309,Z309⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u11 Z519 11),Z4072,(R u11 Z519 11),(R u11 Z519 11)⟩,(R u11 Z1355 11),Z2265,Z3452⟩,⟨Z779,(R u64 Z1615 64),(R u48 (R Z2457 u44 44) 48),Z3696⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3910,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1012,Z1868,(R u120 Z2790 120)⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,Z1187,(R u120 Z2056 120),Z3158⟩,⟨⟨(R u11 Z566 11),Z4093,(R u11 Z566 11),(R u11 Z566 11)⟩,(R u94 (R u85 Z1482 85) 94),(R u101 Z2310 101),Z3512⟩,⟨Z806,Z1712,(R Z2589 u122 122),Z3759⟩⟩,⟨⟨⟨Z158,Z3932,Z158,Z158⟩,(R u21 Z1046 21),(R u101 Z1898 101),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,(R u120 Z1223 120),Z2135,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨Z625,Z4118,Z625,Z625⟩,(R u94 Z1544 94),Z2346,Z3568⟩,⟨Z894,Z1754,(R Z2641 u123 123),Z3789⟩⟩,⟨⟨⟨Z183,Z3951,Z183,Z183⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z498,Z4052,Z498,Z498⟩,(R u121 Z1274 121),(R (R Z2191 u44 44) u59 59),Z3372⟩,⟨⟨(R Z697 u30 30),Z4149,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u127 Z1583 127),(R u48 Z2389 48),Z3635⟩,⟨Z928,Z1788,(R u120 Z2674 120),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3863,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,Z1799,(R u120 Z2679 120)⟩,⟨⟨Z188,Z3958,Z188,Z188⟩,(R u94 (R u85 Z1107 85) 94),(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨Z504,Z4058,Z504,Z504⟩,Z1296,(R (R Z2220 u75 75) u123 123),Z3424⟩,⟨⟨(R u11 Z737 11),Z4158,(R u11 Z737 11),(R u11 Z737 11)⟩,(R u127 Z1588 127),Z2426,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3895,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,(R Z1843 u44 44),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z345,Z3979,Z345,Z345⟩,(R u85 Z1156 85),Z2011,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u11 Z525 11),Z4079,(R u11 Z525 11),(R u11 Z525 11)⟩,(R (R (R Z1390 u75 75) u92 92) u123 123),(R Z2274 u112 112),Z3470⟩,⟨Z788,(R u94 Z1646 94),(R Z2537 u81 81),Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3919,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1018,(R u37 Z1879 37),(R u120 Z2795 120)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4019,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,Z1199,(R u57 Z2074 57),(R u127 Z3251 127)⟩,⟨⟨Z609,Z4103,Z609,Z609⟩,(R u94 Z1530 94),Z2325,Z3521⟩,⟨Z815,Z1728,Z2607,Z3764⟩⟩,⟨⟨⟨Z164,Z3938,Z164,Z164⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R u120 Z2888 120)⟩,⟨⟨Z477,Z4038,Z477,Z477⟩,Z1229,(R Z2142 u58 58),Z3322⟩,⟨⟨Z647,Z4126,Z647,Z647⟩,(R u94 Z1550 94),Z2365,Z3577⟩,⟨Z901,Z1761,Z2647,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3870,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,Z1810,(R u120 Z2685 120)⟩,⟨⟨Z261,Z3964,Z261,Z261⟩,(R u94 (R u85 Z1111 85) 94),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨Z510,Z4063,Z510,Z510⟩,(R (R Z1312 u28 28) u58 58),Z2252,Z3434⟩,⟨Z759,(R u127 Z1595 127),(R u48 Z2437 48),Z3660⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z985 u81 81),Z1855,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z353,Z3987,Z353,Z353⟩,(R u85 Z1167 85),(R u48 Z2029 48),(R u57 Z3124 57)⟩,⟨⟨(R u11 Z531 11),Z4083,(R u11 Z531 11),(R u11 Z531 11)⟩,(R u21 Z1462 21),(R u37 Z2284 37),Z3498⟩,⟨(R u48 Z793 48),(R u37 (R u1 Z1672 1) 37),(R Z2563 u58 58),Z3721⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3924,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1036 u92 92),(R u101 Z1889 101),Z2804⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,(R u120 Z1215 120),(R u121 Z2096 121),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4108,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,(R u94 Z1537 94),Z2335,Z3546⟩,⟨(R Z826 u112 112),Z1735,Z2617,Z3776⟩⟩,⟨⟨⟨Z175,Z3944,Z175,Z175⟩,(R u85 Z1073 85),(R u37 Z1912 37),(R u120 Z2897 120)⟩,⟨⟨Z486,Z4043,Z486,Z486⟩,(R u57 Z1245 57),(R Z2166 u122 122),Z3328⟩,⟨⟨(R Z668 u69 69),Z4131,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1554,Z2375,Z3613⟩,⟨Z921,Z1771,Z2655,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,Z957,Z1814,Z2689⟩,⟨⟨Z288,Z3968,Z288,Z288⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨⟨(R u11 Z516 11),Z4068,(R u11 Z516 11),(R u11 Z516 11)⟩,(R u94 Z1331 94),Z2259,Z3441⟩,⟨(R Z775 u75 75),(R u127 Z1599 127),(R u64 (R u48 Z2449 48) 64),Z3668⟩⟩,⟨⟨⟨Z88,Z3906,Z88,Z88⟩,Z990,Z1865,Z2771⟩,⟨⟨Z372,Z3997,Z372,Z372⟩,(R u85 Z1171 85),(R u120 Z2049 120),(R u121 Z3138 121)⟩,⟨⟨(R u11 Z536 11),Z4089,(R u11 Z536 11),(R u11 Z536 11)⟩,(R u94 (R u85 Z1475 85) 94),(R u37 Z2296 37),Z3508⟩,⟨Z798,(R u101 (R u65 Z1698 65) 101),Z2583,Z3752⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,(R Z1040 u92 92),(R u101 Z1894 101),(R u120 Z2838 120)⟩,⟨⟨Z469,Z4028,Z469,Z469⟩,Z1219,(R u121 Z2109 121),(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨Z619,Z4114,Z619,Z619⟩,(R u94 Z1541 94),(R u48 Z2342 48),Z3563⟩,⟨(R u21 (R u1 Z847 1) 21),Z1751,Z2627,Z3783⟩⟩,⟨⟨⟨Z180,Z3948,Z180,Z180⟩,(R u21 Z1079 21),(R u101 Z1933 101),(R u120 Z2908 120)⟩,⟨⟨Z495,Z4048,Z495,Z495⟩,(R u121 Z1265 121),Z2170,Z3339⟩,⟨⟨Z693,Z4145,Z693,Z693⟩,Z1570,(R u48 Z2383 48),Z3619⟩,⟨Z925,Z1775,Z2662,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,Z969,Z1822,Z2693⟩,⟨⟨Z331,Z3973,Z331,Z331⟩,(R u21 Z1141 21),(R u101 Z1997 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u11 Z520 11),Z4073,(R u11 Z520 11),(R u11 Z520 11)⟩,(R u11 Z1358 11),Z2269,Z3454⟩,⟨(R u48 Z781 48),(R u64 Z1626 64),Z2488,Z3707⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3911,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R Z1013 u28 28),Z1869,(R u120 Z2791 120)⟩,⟨⟨Z403,Z4011,Z403,Z403⟩,Z1188,(R Z2059 u112 112),(R u64 Z3172 64)⟩,⟨⟨(R u11 Z567 11),Z4097,(R u11 Z567 11),(R u11 Z567 11)⟩,(R u85 Z1484 85),(R u101 Z2311 101),Z3514⟩,⟨Z808,Z1723,(R Z2591 u122 122),Z3760⟩⟩,⟨⟨⟨Z159,Z3933,Z159,Z159⟩,(R u21 Z1050 21),(R u101 Z1901 101),(R u120 Z2842 120)⟩,⟨⟨Z473,Z4034,Z473,Z473⟩,(R u120 Z1224 120),(R (R Z2138 u44 44) u58 58),Z3317⟩,⟨⟨(R Z640 u5 5),Z4119,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u94 Z1545 94),Z2347,Z3569⟩,⟨Z896,Z1755,(R Z2642 u123 123),Z3791⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,(R u21 Z1086 21),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨Z499,Z4053,Z499,Z499⟩,(R u121 Z1277 121),Z2197,Z3375⟩,⟨⟨(R u94 Z716 94),Z4151,(R u94 Z716 94),(R u94 Z716 94)⟩,Z1584,(R Z2408 u63 63),Z3639⟩,⟨Z929,Z1791,Z2675,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,Z941,Z1800,(R u120 Z2680 120)⟩,⟨⟨Z190,Z3959,Z190,Z190⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R u57 Z2928 57)⟩,⟨⟨Z505,Z4059,Z505,Z505⟩,(R (R Z1309 u28 28) u30 30),(R (R Z2221 u75 75) u123 123),Z3427⟩,⟨⟨(R u11 Z742 11),Z4159,(R u11 Z742 11),(R u11 Z742 11)⟩,(R u127 Z1589 127),(R u127 Z2427 127),Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3896,(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,(R Z1844 u44 44),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z346,Z3981,Z346,Z346⟩,(R u85 Z1157 85),(R u48 Z2016 48),Z3105⟩,⟨⟨(R u11 Z528 11),Z4080,(R u11 Z528 11),(R u11 Z528 11)⟩,(R (R (R Z1391 u75 75) u92 92) u123 123),(R Z2275 u112 112),Z3471⟩,⟨Z789,(R (R Z1657 u92 92) u128 128),Z2541,Z3715⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3920,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1019,(R u37 Z1880 37),Z2796⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4020,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,(R Z1205 u56 56),(R u57 Z2076 57),(R u127 Z3253 127)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4104,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u94 Z1532 94),Z2329,Z3522⟩,⟨Z817,Z1729,Z2613,Z3773⟩⟩,⟨⟨⟨Z172,Z3940,Z172,Z172⟩,(R u85 Z1064 85),(R u37 Z1909 37),(R u120 Z2889 120)⟩,⟨⟨Z478,Z4039,Z478,Z478⟩,Z1235,(R (R Z2143 u44 44) u58 58),Z3323⟩,⟨⟨Z648,Z4127,Z648,Z648⟩,(R u94 Z1551 94),Z2372,Z3578⟩,⟨Z903,Z1763,Z2649,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3871,(R u65 Z27 65),(R u65 Z27 65)⟩,Z946,Z1811,(R u120 Z2686 120)⟩,⟨⟨Z262,Z3965,Z262,Z262⟩,(R u85 Z1112 85),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨Z511,Z4065,Z511,Z511⟩,(R (R Z1313 u30 30) u58 58),Z2253,Z3436⟩,⟨(R Z771 u75 75),Z1596,(R u64 (R u48 Z2438 48) 64),Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z986 u81 81),Z1857,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z365,Z3990,Z365,Z365⟩,(R u85 Z1168 85),(R Z2034 u56 56),(R Z3129 u63 63)⟩,⟨⟨(R u11 Z532 11),Z4084,(R u11 Z532 11),(R u11 Z532 11)⟩,(R u21 Z1464 21),(R u37 Z2285 37),Z3500⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),(R Z2565 u58 58),Z3722⟩⟩,⟨⟨⟨Z141,Z3925,Z141,Z141⟩,(R Z1037 u92 92),(R u101 Z1890 101),Z2806⟩,⟨⟨Z462,Z4024,Z462,Z462⟩,Z1216,(R u121 Z2100 121),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4109,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,(R u94 Z1538 94),Z2336,Z3547⟩,⟨(R Z827 u112 112),Z1737,(R Z2618 u59 59),Z3778⟩⟩,⟨⟨⟨Z176,Z3945,Z176,Z176⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1913 37),(R u120 Z2898 120)⟩,⟨⟨Z488,Z4044,Z488,Z488⟩,(R u57 Z1248 57),(R Z2167 u122 122),Z3331⟩,⟨⟨(R Z669 u69 69),Z4141,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1558,(R Z2377 u112 112),Z3614⟩,⟨Z922,Z1772,Z2656,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,Z962,Z1817,(R u120 Z2690 120)⟩,⟨⟨Z289,Z3969,Z289,Z289⟩,(R u21 Z1132 21),(R u101 Z1987 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u11 Z517 11),Z4069,(R u11 Z517 11),(R u11 Z517 11)⟩,(R (R Z1338 u92 92) u122 122),Z2263,Z3445⟩,⟨(R Z776 u75 75),Z1600,(R u64 (R u48 Z2451 48) 64),Z3670⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3907,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z992,Z1866,(R Z2776 u56 56)⟩,⟨⟨Z378,Z4001,Z378,Z378⟩,Z1180,Z2050,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u11 Z538 11),Z4090,(R u11 Z538 11),(R u11 Z538 11)⟩,(R u94 (R u85 Z1478 85) 94),Z2299,Z3509⟩,⟨Z804,(R u101 (R u65 Z1703 65) 101),Z2586,Z3756⟩⟩,⟨⟨⟨Z156,Z3929,Z156,Z156⟩,(R Z1041 u92 92),(R u101 Z1895 101),(R u120 Z2839 120)⟩,⟨⟨Z470,Z4029,Z470,Z470⟩,Z1220,Z2117,(R u64 (R u48 Z3280 48) 64)⟩,⟨⟨Z621,Z4116,Z621,Z621⟩,(R u94 Z1542 94),(R u48 Z2343 48),Z3564⟩,⟨(R u21 (R u1 Z849 1) 21),Z1752,Z2630,Z3784⟩⟩,⟨⟨⟨Z181,Z3949,Z181,Z181⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z496,Z4050,Z496,Z496⟩,(R u121 Z1268 121),(R u11 Z2183 11),Z3341⟩,⟨⟨(R Z694 u30 30),Z4146,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1580,(R u48 Z2386 48),Z3620⟩,⟨Z926,Z1782,Z2663,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3888,(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,Z1825,Z2697⟩,⟨⟨Z332,Z3974,Z332,Z332⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u11 Z521 11),Z4074,(R u11 Z521 11),(R u11 Z521 11)⟩,(R (R Z1363 u28 28) u59 59),(R Z2270 u112 112),Z3456⟩,⟨(R u48 Z784 48),(R (R Z1627 u28 28) u30 30),(R u57 Z2490 57),Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1014 u28 28),Z1870,(R u120 Z2792 120)⟩,⟨⟨Z404,Z4013,Z404,Z404⟩,Z1190,Z2064,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4098,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u85 Z1487 85),(R u101 Z2313 101),Z3515⟩,⟨Z809,Z1724,(R Z2592 u122 122),Z3761⟩⟩,⟨⟨⟨Z160,Z3934,Z160,Z160⟩,(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),(R u127 Z2849 127)⟩,⟨⟨Z474,Z4035,Z474,Z474⟩,(R u120 Z1226 120),(R Z2139 u44 44),Z3318⟩,⟨⟨(R Z643 u5 5),Z4121,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u94 Z1546 94),Z2348,Z3570⟩,⟨Z897,Z1756,(R Z2644 u123 123),Z3792⟩⟩,⟨⟨⟨Z185,Z3954,Z185,Z185⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨Z500,Z4054,Z500,Z500⟩,(R u121 Z1280 121),Z2201,Z3380⟩,⟨⟨Z719,Z4152,Z719,Z719⟩,Z1585,(R u127 Z2420 127),Z3641⟩,⟨(R Z930 u81 81),Z1796,Z2676,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,Z1801,Z2682⟩,⟨⟨Z191,Z3961,Z191,Z191⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z506,Z4060,Z506,Z506⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2222 u75 75) u123 123),Z3432⟩,⟨⟨(R u11 Z743 11),Z4165,(R u11 Z743 11),(R u11 Z743 11)⟩,Z1591,(R u127 Z2428 127),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3897,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,Z1845,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3983,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R u48 Z2020 48),(R u57 Z3111 57)⟩,⟨⟨(R u11 Z529 11),Z4081,(R u11 Z529 11),(R u11 Z529 11)⟩,(R (R (R Z1392 u75 75) u92 92) u123 123),Z2276,Z3488⟩,⟨(R u48 Z790 48),Z1659,Z2551,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3922,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1027,(R u37 Z1885 37),Z2797⟩,⟨⟨(R u65 Z440 65),Z4021,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1206 u56 56),(R u57 Z2083 57),(R u127 Z3257 127)⟩,⟨⟨(R Z613 u75 75),Z4106,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u94 Z1533 94),(R u48 Z2330 48),Z3524⟩,⟨Z820,Z1732,(R Z2615 u59 59),Z3774⟩⟩,⟨⟨⟨Z173,Z3941,Z173,Z173⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R u120 Z2891 120)⟩,⟨⟨Z479,Z4040,Z479,Z479⟩,(R u57 Z1239 57),Z2147,Z3325⟩,⟨⟨Z650,Z4128,Z650,Z650⟩,(R u94 Z1552 94),Z2373,Z3579⟩,⟨Z908,Z1765,Z2650,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3872,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,Z1812,Z2687⟩,⟨⟨(R Z270 u5 5),Z3966,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨⟨(R u11 Z513 11),Z4066,(R u11 Z513 11),(R u11 Z513 11)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2257,Z3437⟩,⟨(R Z772 u75 75),(R u127 Z1597 127),(R u48 Z2439 48),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z988 u81 81),Z1861,Z2753⟩,⟨⟨Z366,Z3993,Z366,Z366⟩,(R u85 Z1169 85),(R u120 Z2043 120),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u11 Z533 11),Z4087,(R u11 Z533 11),(R u11 Z533 11)⟩,(R u21 Z1467 21),(R u37 Z2287 37),Z3501⟩,⟨(R u48 Z795 48),(R u37 (R u1 Z1678 1) 37),(R Z2567 u58 58),Z3724⟩⟩,⟨⟨⟨Z149,Z3926,Z149,Z149⟩,Z1038,(R u101 Z1891 101),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z463,Z4026,Z463,Z463⟩,(R u120 Z1217 120),(R u121 Z2102 121),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨(R Z617 u92 92),Z4111,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u94 Z1539 94),(R u48 Z2340 48),Z3559⟩,⟨(R u21 (R u1 Z836 1) 21),Z1749,(R Z2619 u59 59),Z3780⟩⟩,⟨⟨⟨Z177,Z3946,Z177,Z177⟩,Z1076,(R u37 Z1915 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z489,Z4045,Z489,Z489⟩,(R u57 Z1251 57),(R Z2168 u122 122),Z3333⟩,⟨⟨(R Z670 u69 69),Z4142,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1559,(R Z2379 u112 112),Z3615⟩,⟨Z923,Z1773,Z2657,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,Z1818,(R u120 Z2691 120)⟩,⟨⟨Z293,Z3970,Z293,Z293⟩,(R u21 Z1133 21),(R u101 Z1995 101),Z3052⟩,⟨⟨(R u11 Z518 11),Z4071,(R u11 Z518 11),(R u11 Z518 11)⟩,Z1341,Z2264,Z3446⟩,⟨Z777,Z1606,(R u64 (R u48 Z2455 48) 64),Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3908,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1011 u28 28),Z1867,(R Z2777 u56 56)⟩,⟨⟨Z401,Z4003,Z401,Z401⟩,Z1182,(R u120 Z2053 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z565,Z4092,Z565,Z565⟩,(R u94 (R u85 Z1481 85) 94),(R u101 Z2304 101),Z3510⟩,⟨Z805,(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z3758⟩⟩,⟨⟨⟨Z157,Z3930,Z157,Z157⟩,(R u21 Z1044 21),(R u101 Z1896 101),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z471,Z4031,Z471,Z471⟩,(R u120 Z1221 120),Z2124,(R u64 (R u48 Z3283 48) 64)⟩,⟨⟨Z622,Z4117,Z622,Z622⟩,(R u94 Z1543 94),(R u48 Z2345 48),Z3566⟩,⟨Z883,Z1753,Z2639,Z3786⟩⟩,⟨⟨⟨Z182,Z3950,Z182,Z182⟩,(R u21 Z1082 21),(R u101 Z1936 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z497,Z4051,Z497,Z497⟩,(R u121 Z1271 121),(R u11 Z2188 11),Z3351⟩,⟨⟨(R Z695 u30 30),Z4148,(R Z695 u30 30),(R Z695 u30 30)⟩,Z1582,(R u48 Z2387 48),Z3632⟩,⟨Z927,Z1785,Z2667,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3889,(R u1 Z44 1),(R u1 Z44 1)⟩,Z971,(R Z1839 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u11 Z522 11),Z4076,(R u11 Z522 11),(R u11 Z522 11)⟩,Z1378,(R Z2271 u112 112),Z3458⟩,⟨(R u48 Z786 48),(R u94 Z1634 94),Z2511,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1015 u28 28),(R u37 Z1873 37),(R u120 Z2793 120)⟩,⟨⟨Z405,Z4017,Z405,Z405⟩,Z1193,(R u57 Z2067 57),(R u94 Z3204 94)⟩,⟨⟨Z602,Z4099,Z602,Z602⟩,(R u94 Z1527 94),(R u101 Z2316 101),Z3517⟩,⟨Z811,Z1726,(R Z2593 u122 122),Z3762⟩⟩,⟨⟨⟨Z161,Z3935,Z161,Z161⟩,(R u21 (R Z1059 u5 5) 21),Z1905,(R u127 Z2850 127)⟩,⟨⟨Z475,Z4036,Z475,Z475⟩,(R u120 Z1227 120),(R (R Z2140 u44 44) u58 58),Z3319⟩,⟨⟨(R Z644 u5 5),Z4122,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u94 Z1547 94),Z2361,Z3572⟩,⟨Z898,Z1758,(R Z2645 u123 123),Z3810⟩⟩,⟨⟨⟨Z186,Z3955,Z186,Z186⟩,(R u94 (R u85 Z1104 85) 94),(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨⟨Z501,Z4055,Z501,Z501⟩,(R Z1282 u81 81),(R Z2217 u123 123),Z3397⟩,⟨⟨Z724,Z4156,Z724,Z724⟩,(R u127 Z1586 127),(R u127 Z2424 127),Z3651⟩,⟨(R Z932 u81 81),Z1797,Z2677,Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
