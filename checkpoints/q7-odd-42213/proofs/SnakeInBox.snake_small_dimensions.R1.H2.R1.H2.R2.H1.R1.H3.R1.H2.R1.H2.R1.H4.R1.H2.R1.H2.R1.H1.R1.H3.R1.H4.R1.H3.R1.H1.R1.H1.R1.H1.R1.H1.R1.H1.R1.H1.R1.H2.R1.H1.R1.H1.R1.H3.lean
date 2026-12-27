import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2713683 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 125907840311429) (lf 125909249589412)) (node (node (lf 79791760605864921497911300) (lf 2031651) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053944579064430754) (lf 5436448837) (lf 1859763)) (node (node (lf 29139004465157) (lf 16913301604) (lf 29139004465157) (lf 29139004465157)) (lf 1387137825643986964) (lf 8043744303020015894674) (lf 3293455)) (node (lf 101715631349911) (lf 11658617006051033448476) (lf 53332555816989) (lf 3293511))) (node (node (node (lf 4630683653) (lf 10939990040) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 127007486189767) (lf 909419)) (node (node (lf 7379382255801213173892) (lf 109963242962996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 5436465223) (lf 16980599021)) (node (lf 117108257235077) (lf 34638307581975) (lf 1761367) (lf 3490079)) (node (lf 1269787) (lf 4228309023) (lf 139103053717661) (lf 3375445))) (node (node (node (lf 4764803079) (lf 10469531676) (lf 4764803079) (lf 4764803079)) (lf 26940786663461) (lf 44535120437257) (lf 139104127590573)) (node (node (lf 114908697059465) (lf 15033983072) (lf 114908697059465) (lf 114908697059465)) (lf 1450033) (lf 14966972559) (lf 17114718431)) (node (lf 47830433718279) (lf 101717107974297) (lf 136904298930391) (lf 3309867)) (node (lf 8117414157133615939732) (lf 175926021685296) (lf 69825364418591) (lf 3318163))) (node (node (node (lf 1122313) (lf 15301640222) (lf 1122313) (lf 1122313)) (lf 828755251310133384) (lf 647245) (lf 16040730801)) (node (node (lf 14161207443) (lf 15772319828) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 14027432081) (lf 3252619)) (node (lf 118209782161559) (lf 8254890043) (lf 9150593986187843141784) (lf 3178813)) (node (lf 1466531) (lf 55530505183301) (lf 15101272225) (lf 3539303)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 8412526037914533249156) (lf 8412670172895966150788) (lf 1612349146651181126)) (node (node (lf 92919001325703) (lf 17046986878) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 7315497029) (lf 16711876792)) (node (node (lf 83418980732527781374738436) (lf 139653412798566) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101716973740181) (lf 1531274456545771540) (lf 3211543)) (node (lf 101715094446217) (lf 103915996946589) (lf 53332555702301) (lf 3424585))) (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 127007083520135) (lf 1958123)) (node (node (lf 112710479126669) (lf 15772057652) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 6375989319) (lf 16980484285)) (node (lf 117110136348821) (lf 1396149973036613654) (lf 1540282755446259734) (lf 3309863)) (node (lf 120407060603027) (lf 8523341855) (lf 1826911) (lf 3539285))) (node (node (node (lf 4764917767) (lf 16912711708) (lf 4764917767) (lf 4764917767)) (lf 1333091880732508196) (lf 1477224663142137864) (lf 69826438291535)) (node (node (lf 7674638256168252850316) (lf 2064451) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288703017) (lf 53331750412361) (lf 17114833121)) (node (lf 47832446984211) (lf 136901614297241) (lf 123709622493385) (lf 3326257)) (node (lf 10551960982613777399830) (lf 21475344432) (lf 140202699612375) (lf 3473761))) (node (node (node (lf 40133852209159) (lf 2064414) (lf 40133852209159) (lf 40133852209159)) (lf 483373) (lf 12175328519692063703106) (lf 130857723101360)) (node (node (lf 15944596496403) (lf 123159664394326) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 5839167571) (lf 3350935)) (node (lf 963853893275631750) (lf 16845873339) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 55528357437477) (lf 55531042086981) (lf 15504023779) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 56630687899719) (lf 127008828350631)) (node (node (lf 92919001325701) (lf 117659019165736) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 14832771277) (lf 8255135803)) (node (node (lf 117108257235091) (lf 2064619) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 121510330785989) (lf 3424537)) (node (lf 119309428072601) (lf 1135011022429913244) (lf 123709890978005) (lf 3162443))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 127008023044231) (lf 1639370194860933164)) (node (node (lf 9961593105863934074886) (lf 123157516910646) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449468943) (lf 7449731087) (lf 69826438225983)) (node (lf 1237015) (lf 105015642841255) (lf 999917878962176150) (lf 3424553)) (node (lf 33537051025429) (lf 69823216672799) (lf 53332690001999) (lf 3473751))) (node (node (node (lf 11208302727) (lf 12080021534) (lf 11208302727) (lf 11208302727)) (lf 101716168335525) (lf 119310502125705) (lf 17114718439)) (node (node (lf 1812111379) (lf 117661166649416) (lf 1812111379) (lf 1812111379)) (lf 11215841098488869093392) (lf 53331750363153) (lf 2072825)) (node (lf 47832446984199) (lf 136901614182553) (lf 136903762026649) (lf 3506485)) (node (lf 123705863938201) (lf 680003) (lf 1144037465621446862) (lf 3375461))) (node (node (node (lf 22541666164741) (lf 1597603) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318609442) (lf 1925325) (lf 811091)) (node (node (lf 46731190509587) (lf 139652339056726) (lf 46731190509587) (lf 46731190509587)) (lf 12550856883) (lf 5839151123) (lf 3482023)) (node (lf 13745439023113) (lf 16845856923) (lf 14832853147) (lf 3506497)) (node (lf 55528894341157) (lf 117111747322053) (lf 1603340847750594628) (lf 3309935)))) (node (node (node (node (lf 1409359877) (lf 16644177936) (lf 1409359877) (lf 1409359877)) (lf 30239724199943) (lf 56630687883271) (lf 127008761233574)) (node (node (lf 110511187435657) (lf 16644374568) (lf 110511187435657) (lf 110511187435657)) (lf 15906218149) (lf 13758931085) (lf 17114816731)) (node (node (lf 86321931657349) (lf 17047715966) (lf 86321931657349) (lf 86321931657349)) (lf 846776247694688404) (lf 990910679573217428) (lf 3244315)) (node (lf 7969822190145161576596) (lf 4228341815) (lf 123709890928845) (lf 3293515))) (node (node (node (lf 1105927) (lf 139648178307096) (lf 1105927) (lf 1105927)) (lf 8486322024707362447522) (lf 1646665) (lf 15906676909)) (node (node (lf 95667176464518) (lf 13422362691) (lf 95667176464518) (lf 95667176464518)) (lf 16040452263) (lf 14966972615) (lf 14093884496544365527102)) (node (lf 17044108140551) (lf 828762948696850582) (lf 119311441764553) (lf 3162411)) (node (lf 51131384569877) (lf 139650796044470) (lf 53332689936415) (lf 3178845))) (node (node (node (lf 11208417415) (lf 13422362654) (lf 11208417415) (lf 11208417415)) (lf 101716168319113) (lf 936859236700815496) (lf 9372022478413690945710)) (node (node (lf 10403094675) (lf 139651399532616) (lf 10403094675) (lf 10403094675)) (lf 11879686313) (lf 14027448465) (lf 3162371)) (node (lf 100615582834835) (lf 1116994424494424216) (lf 136903761928345) (lf 3424567)) (node (lf 319523) (lf 1728707) (lf 193520556818524) (lf 3539301))) (node (node (node (lf 40133852274697) (lf 15033720928) (lf 40133852274697) (lf 40133852274697)) (lf 1433763) (lf 1794243) (lf 2056419)) (node (node (lf 46731190542357) (lf 16913268832) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 14295916691) (lf 3178761)) (node (lf 153933305790472) (lf 4094124061) (lf 14698569883) (lf 3227973)) (node (lf 125905692598437) (lf 117111478853765) (lf 1603340847750348836) (lf 3391859))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 125908377182341) (lf 129757741613220)) (node (node (lf 84122371432583) (lf 2031779) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 6241787981) (lf 1728691)) (node (node (lf 46731190509573) (lf 139653278580836) (lf 46731190509573) (lf 46731190509573)) (lf 1387141674136010772) (lf 1744981) (lf 3326223)) (node (lf 119307817394327) (lf 103916399665309) (lf 51133398294557) (lf 3342663))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 113812943986823) (lf 876643)) (node (node (lf 9887797121271134814221) (lf 117659824472116) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4228259887) (lf 6376005711) (lf 16980599005)) (node (lf 117110136316053) (lf 1396149973036711974) (lf 1540282755446358086) (lf 3522847)) (node (lf 17044376608787) (lf 8523341879) (lf 139103053652125) (lf 3391829))) (node (node (node (lf 1543626759) (lf 13087506460) (lf 1543626759) (lf 1543626759)) (lf 26940786663433) (lf 1477224663142154308) (lf 130307497500845)) (node (node (lf 6493974569610265067656) (lf 15301640259) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719401) (lf 16040714383) (lf 1148555359906676926)) (node (lf 47832447000599) (lf 136901614297269) (lf 136903762043081) (lf 3326251)) (node (lf 8117414155484147122316) (lf 175926021685296) (lf 123710025195735) (lf 3375457))) (node (node (node (lf 13745036271623) (lf 15435874334) (lf 13745036271623) (lf 13745036271623)) (lf 828759099802173576) (lf 745549) (lf 1941713)) (node (node (lf 14161240211) (lf 16644735060) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 15101206729) (lf 3260675)) (node (lf 118209782145171) (lf 12819341499) (lf 9150593986187708924056) (lf 3244349)) (node (lf 1859747) (lf 55531042054213) (lf 15101206689) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 1630279) (lf 1612349146651181094)) (node (node (lf 110511187370119) (lf 98967321215016) (lf 110511187370119) (lf 110511187370119)) (lf 4094009381) (lf 7315628109) (lf 2056315)) (node (node (lf 83418980840616371454885892) (lf 2031723) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103915996995749) (lf 1531270608053633044) (lf 3277079)) (node (lf 119309428007061) (lf 139100905971885) (lf 51132995575837) (lf 3457353))) (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 127008023109831) (lf 1925347)) (node (node (lf 918820095555379332) (lf 16644472884) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468967) (lf 7449731143) (lf 16980353213)) (node (lf 117110136283269) (lf 101717107957927) (lf 119311441748167) (lf 3326247)) (node (lf 120409073885339) (lf 69823216705591) (lf 53332690034775) (lf 3359063))) (node (node (node (lf 4765048839) (lf 139648446742556) (lf 4765048839) (lf 4765048839)) (lf 1333088032240467976) (lf 114912455614661) (lf 69826438291503)) (node (node (lf 7674638256168252850312) (lf 2064579) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941055115281) (lf 53331750412305) (lf 2089209)) (node (lf 30238650327047) (lf 101716973658265) (lf 123709622493337) (lf 3375413)) (node (lf 10551960982613777399822) (lf 21475328048) (lf 140202699579599) (lf 3490145))) (node (node (node (lf 40134925950983) (lf 17046683678) (lf 40134925950983) (lf 40134925950983)) (lf 483375) (lf 1695949) (lf 1007715)) (node (node (lf 29138736029715) (lf 15772336214) (lf 29138736029715) (lf 29138736029715)) (lf 12282405043) (lf 6107603027) (lf 3416479)) (node (lf 963870386017198226) (lf 12819325083) (lf 14967087323) (lf 3375425)) (node (lf 29139809902597) (lf 55531042021381) (lf 8634112179769926238370) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 30239321546759) (lf 47833655336967) (lf 131407143297191)) (node (node (lf 110511187370117) (lf 123156577386536) (lf 110511187370117) (lf 110511187370117)) (lf 12685025453) (lf 15906513101) (lf 17114833147)) (node (node (lf 99516339626131) (lf 17046683755) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571364) (lf 119311307415701) (lf 3473689)) (node (lf 119309428007049) (lf 1135011022429847708) (lf 139103053766869) (lf 3195211))) (node (node (node (lf 11074183301) (lf 10201423896) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 7896134315035445444742) (lf 1639370194860736556)) (node (node (lf 96216999387271) (lf 16644489270) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 14027448519) (lf 1720444884832075870)) (node (lf 17044108140563) (lf 105015642742935) (lf 972895731106496662) (lf 3457321)) (node (lf 51129237069845) (lf 69823216607263) (lf 69825498701911) (lf 3490135))) (node (node (node (lf 13355786375) (lf 12214255646) (lf 13355786375) (lf 13355786375)) (lf 101716705222823) (lf 119310502109321) (lf 16040911055)) (node (node (lf 1812127763) (lf 123158724870216) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 12396576851988690042896) (lf 16980582625)) (node (lf 84022336846697872777953286) (lf 833265998702641304) (lf 136904298930377) (lf 3522869)) (node (lf 123156108116120) (lf 811075) (lf 1843297) (lf 3391845))) (node (node (node (lf 40133852209157) (lf 14227767331) (lf 40133852209157) (lf 40133852209157)) (lf 1433773) (lf 1695939) (lf 811059)) (node (node (lf 46732801122323) (lf 126458870415456) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 6107586579) (lf 3514795)) (node (lf 1261021641035644936) (lf 9224227824150620029082) (lf 14967070931) (lf 3522881)) (node (lf 55528894275589) (lf 125907840344261) (lf 1603340847750594596) (lf 3342703)))) (node (node (node (node (lf 2483101701) (lf 16912613392) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 98531217785703672605851654) (lf 130857387475110)) (node (node (lf 110512261177481) (lf 16912810024) (lf 110512261177481) (lf 110512261177481)) (lf 15906349229) (lf 15906611405) (lf 17114816699)) (node (lf 99516339658901) (lf 846777897163456660) (lf 972894631594852500) (lf 3277083)) (node (lf 7969822186296669536392) (lf 4228341791) (lf 139103322218709) (lf 3342667))) (node (node (node (lf 1006706695) (lf 10469228572) (lf 1006706695) (lf 1006706695)) (lf 8486285992611741450374) (lf 44535120453701) (lf 16980484301)) (node (node (lf 1187857) (lf 14227767363) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 16040714439) (lf 1720444884026638398)) (node (lf 30238650343447) (lf 855785096552431766) (lf 136903762043093) (lf 3195179)) (node (lf 88521223397525) (lf 139650796044462) (lf 69825498701855) (lf 3277149))) (node (node (node (lf 13355901063) (lf 14227767326) (lf 13355901063) (lf 13355901063)) (lf 6789194545579406164104) (lf 972888033719779464) (lf 1958125)) (node (node (lf 12013707411) (lf 117661971955796) (lf 12013707411) (lf 12013707411)) (lf 11879686289) (lf 123709085556937) (lf 3187075)) (node (lf 118207768879251) (lf 4228358203) (lf 9150593986187843240136) (lf 3473719)) (node (lf 811043) (lf 1859779) (lf 1585320401457348688) (lf 3359079))) (node (node (node (lf 40134926016521) (lf 15301640227) (lf 40134926016521) (lf 40134926016521)) (lf 1532079) (lf 1925339) (lf 2056403)) (node (node (lf 29138736029701) (lf 139653010145376) (lf 29138736029701) (lf 29138736029701)) (lf 33538661720085) (lf 14698602707) (lf 3326221)) (node (lf 153933305774088) (lf 4094074925) (lf 9224371956933029675162) (lf 3342661)) (node (lf 99517145063557) (lf 125907571875973) (lf 130307497435301) (lf 3539315))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 6641602578041397330052) (lf 7822338331541218279556) (lf 1892455)) (node (node (lf 92918464454791) (lf 2064419) (lf 92918464454791) (lf 92918464454791)) (lf 3288703013) (lf 7315529805) (lf 137454121795762)) (node (node (lf 46732801187861) (lf 16644882534) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447603) (lf 51132995510293) (lf 3178773)) (node (lf 101715094462601) (lf 139100906021045) (lf 53332555767885) (lf 3375433))) (node (node (node (lf 78582687194285503361908741) (lf 100065759117336) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88859811120685952352403462) (lf 127008023060679) (lf 1007723)) (node (node (lf 86321394720901) (lf 123157382692916) (lf 86321394720901) (lf 86321394720901)) (lf 3288719375) (lf 7449747535) (lf 16980598973)) (node (lf 99516339626117) (lf 1396149973036711958) (lf 1540282755446358038) (lf 3178789)) (node (lf 10404369013426366930962) (lf 4228243487) (lf 9298167940976811344076) (lf 3473749))) (node (node (node (lf 2617368583) (lf 123155772080156) (lf 2617368583) (lf 2617368583)) (lf 26940786647049) (lf 1477220814650114056) (lf 9298226494919463764140)) (node (node (lf 7674566190327676371080) (lf 2031683) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189333009) (lf 8781650092566125265038) (lf 17114833145)) (node (lf 30238650327059) (lf 101717107875993) (lf 119311441666201) (lf 3178801)) (node (lf 8117414157133615890572) (lf 21475344444) (lf 123710025162959) (lf 3408225))) (node (node (node (lf 22541129293831) (lf 876574) (lf 22541129293831) (lf 22541129293831)) (lf 828759099802157192) (lf 745551) (lf 1941681)) (node (node (lf 7748434236364146507923) (lf 16913170516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 14027399313) (lf 3293443)) (node (lf 118209782145159) (lf 12685107379) (lf 1794139) (lf 3277117)) (node (lf 1351717) (lf 46734143692805) (lf 1859683) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 47834058006599) (lf 1612345298024710182)) (node (node (lf 110512261111943) (lf 100066832859176) (lf 110512261111943) (lf 110512261111943)) (lf 7315234853) (lf 100344827939109294114897932) (lf 8523833435)) (node (node (lf 86321931657363) (lf 2031851) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447589) (lf 12544200348022960848916) (lf 3375385)) (node (lf 101715631349897) (lf 139100905971869) (lf 12839366271999406604316) (lf 3490121))) (node (node (node (lf 13221568645) (lf 117657945423896) (lf 13221568645) (lf 13221568645)) (lf 100616656707719) (lf 118211393151111) (lf 2056427)) (node (node (lf 918828891648401540) (lf 16912908340) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243471) (lf 5302181903) (lf 1139548160517701820)) (node (lf 6641530511650192507012) (lf 105015777091751) (lf 119311441649815) (lf 3375401)) (node (lf 119859250954395) (lf 69823216705567) (lf 69825498701915) (lf 3408215))) (node (node (node (lf 9597689991) (lf 1335326) (lf 9597689991) (lf 9597689991)) (lf 1333091880732508168) (lf 119310502125765) (lf 69826438094895)) (node (node (lf 7674638256168252833928) (lf 17047249022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288702993) (lf 53331750395977) (lf 17114800353)) (node (lf 47830836371463) (lf 136901614280873) (lf 136903762026697) (lf 3391797)) (node (lf 10551960982613777367054) (lf 565315) (lf 1144037465621479638) (lf 3514795))) (node (node (node (lf 13745036271621) (lf 11275624488) (lf 13745036271621) (lf 13745036271621)) (lf 876591) (lf 1679555) (lf 1007699)) (node (node (lf 46730922074131) (lf 16644751446) (lf 46730922074131) (lf 46730922074131)) (lf 12550840499) (lf 5704933395) (lf 3449251)) (node (lf 963870386017198214) (lf 16845889723) (lf 14832853203) (lf 3408193)) (node (lf 55528894308389) (lf 97926090784102505085681668) (lf 1876069) (lf 3244399)))) (node (node (node (node (lf 873787397950718084) (lf 92368640737296) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540153895) (lf 56629748359175) (lf 130857387704518)) (node (node (lf 110512261111941) (lf 125355600674856) (lf 110512261111941) (lf 110512261111941)) (lf 12684992677) (lf 14832738501) (lf 16980599003)) (node (node (lf 117108525670547) (lf 2064632) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571348) (lf 121510330671253) (lf 3490073)) (node (lf 6789122479188201341064) (lf 1135011022027194524) (lf 121510733455517) (lf 3244363))) (node (node (node (lf 13221666949) (lf 16644243480) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 8486430125394151096454) (lf 16980484325)) (node (node (lf 113809185431687) (lf 16912924726) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 14966989007) (lf 1720444884832075838)) (node (lf 30238247673875) (lf 855785096552530086) (lf 999917878962077846) (lf 3506473)) (node (lf 51131384569883) (lf 140200551866551) (lf 53332690001951) (lf 3539287))) (node (node (node (lf 10134610055) (lf 548894) (lf 10134610055) (lf 10134610055)) (lf 101716168335497) (lf 972891882211819716) (lf 16040911023)) (node (node (lf 5570224147) (lf 16644636744) (lf 5570224147) (lf 5570224147)) (lf 11879702673) (lf 123709085573321) (lf 2072801)) (node (lf 84023517438318590189256710) (lf 1116994424628740264) (lf 123709622395033) (lf 3359031)) (node (lf 123156108116112) (lf 1614019) (lf 53332690051153) (lf 3457381))) (node (node (node (lf 40134925950981) (lf 14228414548) (lf 40134925950981) (lf 40134925950981)) (lf 1417379) (lf 1794255) (lf 679987)) (node (node (lf 15944596496389) (lf 15772418144) (lf 15944596496389) (lf 15944596496389)) (lf 12550824083) (lf 14430150867) (lf 3547567)) (node (lf 153933305790484) (lf 1548349) (lf 16846151899) (lf 3547567)) (node (lf 88255274414894044026257412) (lf 112713432342661) (lf 1603336999258325028) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 56628003266567) (lf 98531217821735768159698950) (lf 1071983720075411622)) (node (node (lf 110512261243017) (lf 139649252048936) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 16846119099)) (node (lf 117108525703317) (lf 1499191) (lf 990909030104334484) (lf 3326235)) (node (lf 7969822190145161576584) (lf 8523341883) (lf 139103053717709) (lf 3391821))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (lf 8486322024707295297670) (lf 40136939708425) (lf 16980484269)) (node (node (lf 44531361898505) (lf 14228676692) (lf 44531361898505) (lf 44531361898505)) (lf 16040583343) (lf 13893165199) (lf 14093884496544365527102)) (node (lf 47830836387863) (lf 855784546461073558) (lf 119311441764505) (lf 3244331)) (node (lf 88521223348365) (lf 139650796011694) (lf 69825364451415) (lf 3293533))) (node (node (node (lf 13356032135) (lf 14362001438) (lf 13356032135) (lf 13356032135)) (lf 828759099802173604) (lf 972891882211819656) (lf 1958097)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (lf 11879653521) (lf 14027432137) (lf 3195139)) (node (lf 100615582834823) (lf 4094124083) (lf 8265118743802991411352) (lf 3506487)) (node (lf 1351843) (lf 1613893) (lf 193520556818512) (lf 3424615))) (node (node (node (lf 40134926082057) (lf 15436374118) (lf 40134926082057) (lf 40134926082057)) (lf 1925295) (lf 1053962173398220994) (lf 2056371)) (node (node (lf 46730922074117) (lf 15301697636) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136125476) (lf 14430134419) (lf 3211535)) (node (lf 84122774184073) (lf 4094074909) (lf 1810525) (lf 3211591)) (node (lf 125906229469349) (lf 125908377247941) (lf 129757741859012) (lf 3252619))))) (node (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 8412634141899923931268) (lf 61029808136231)) (node (node (lf 110510650499207) (lf 2064547) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 6241755205) (lf 16711884985)) (node (node (lf 46732801122309) (lf 16913317990) (lf 46732801122309) (lf 46732801122309)) (lf 101716973740197) (lf 1531274456545771588) (lf 3277077)) (node (lf 119307817394325) (lf 139100906021021) (lf 53332555767837) (lf 3408201))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 118210990497927) (lf 1941739)) (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 5436465167) (lf 16980484317)) (node (lf 117108525670533) (lf 1396146124410372118) (lf 1540278906820018198) (lf 3211559)) (node (lf 102814874558611) (lf 8523341871) (lf 9298167940976811278492) (lf 3490133))) (node (node (node (lf 2617434119) (lf 16644276252) (lf 2617434119) (lf 2617434119)) (lf 10920688686960707141640) (lf 1477224663142154248) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 2031811) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719377) (lf 1712209) (lf 2089213)) (node (lf 47830836371475) (lf 136901614297257) (lf 136903762043033) (lf 3211569)) (node (lf 10551960965571011592206) (lf 175926021685296) (lf 140202833862871) (lf 3440993))) (node (node (node (lf 22541666164743) (lf 2031646) (lf 22541666164743) (lf 22541666164743)) (lf 385069) (lf 876623) (lf 1712305)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 1728595) (lf 3326211)) (node (lf 819738705199775878) (lf 12685107355) (lf 6241869851) (lf 3309885)) (node (lf 29140078370853) (lf 55530236715013) (lf 6913040483) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 56630151028807) (lf 1612349146650951718)) (node (node (lf 84122371432581) (lf 13087604776) (lf 84122371432581) (lf 84122371432581)) (lf 7315365933) (lf 14027432133) (lf 8523833403)) (node (node (lf 99516071190675) (lf 2064491) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 1531274456545656852) (lf 3408153)) (node (lf 119307817394313) (lf 139100905906333) (lf 12839352759550854397980) (lf 3539273))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 127007486173319) (lf 1941613)) (node (node (lf 918828892453707908) (lf 139650057355316) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 7449862223) (lf 2089087)) (node (lf 7822122132367603810436) (lf 101717107859607) (lf 999917878962176198) (lf 3408169)) (node (lf 1286173) (lf 69823216672815) (lf 53332690034719) (lf 3424599))) (node (node (node (lf 10134560903) (lf 11274616862) (lf 10134560903) (lf 10134560903)) (lf 1333091880732491784) (lf 110514274869385) (lf 13503516619794991923246)) (node (node (lf 1543675923) (lf 116561655005256) (lf 1543675923) (lf 1543675923)) (lf 3288670225) (lf 53331750395921) (lf 2089185)) (node (lf 47832447049751) (lf 136901614280857) (lf 119311307448473) (lf 3473717)) (node (lf 88521223381137) (lf 581699) (lf 1144037465621479630) (lf 3539297))) (node (node (node (lf 22541129293829) (lf 12080930868) (lf 22541129293829) (lf 22541129293829)) (lf 876603) (lf 1794253) (lf 1007667)) (node (node (lf 29139004465171) (lf 16913186902) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 6107619411) (lf 3457285)) (node (lf 1253401) (lf 12550824091) (lf 16846135515) (lf 3440961)) (node (lf 55528088969221) (lf 97926681079912863791333380) (lf 55531981545509) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (lf 56627600613383) (lf 56630687948871) (lf 130857387704486)) (node (node (lf 92919001391241) (lf 11275165736) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 15906480325) (lf 16980598971)) (node (node (lf 117110136283283) (lf 17047683198) (lf 117110136283283) (lf 117110136283283)) (lf 828761849185206420) (lf 990910679573217476) (lf 3522841)) (node (lf 7969714099905612644488) (lf 1564735) (lf 139103053766813) (lf 3260747))) (node (node (node (lf 13221798021) (lf 16912678936) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 15906676941)) (node (node (lf 113811198713999) (lf 139650191573046) (lf 113811198713999) (lf 113811198713999)) (lf 12819226791) (lf 16040730831) (lf 1720444884831944766)) (node (lf 47830433718291) (lf 855785096552530070) (lf 999917328870719638) (lf 3522857)) (node (lf 33537050976269) (lf 140200551833775) (lf 69825498701903) (lf 3359067))) (node (node (node (lf 11208351879) (lf 1597470) (lf 11208351879) (lf 11208351879)) (lf 97318121808009) (lf 7969930299079227113608) (lf 16040714415)) (node (node (lf 10134659219) (lf 16913072200) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 14027448521) (lf 2040033)) (node (lf 84023517546408279781031942) (lf 1116994424628641944) (lf 136904298930329) (lf 3408183)) (node (lf 303139) (lf 1630403) (lf 1585320401457348688) (lf 3506533))) (node (node (node (lf 22541666230281) (lf 14362632278) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 1925327) (lf 1666398938913718322)) (node (node (lf 29139004497941) (lf 16644833376) (lf 29139004497941) (lf 29139004497941)) (lf 6863008549520194945170) (lf 14698586323) (lf 3383707)) (node (lf 1261021641035644936) (lf 4094124085) (lf 14967070875) (lf 3178821)) (node (lf 99517413531813) (lf 125908377215173) (lf 13134568224772871192612) (lf 3359091)))) (node (node (node (node (lf 2483200005) (lf 10200793112) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 118211393167559) (lf 893035)) (node (node (lf 6198790635083801870468) (lf 100067638165556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 1695823) (lf 9372081034554964132026)) (node (lf 99516071190661) (lf 30239992635415) (lf 990910679573102740) (lf 3359007)) (node (lf 7969822190145161560200) (lf 4228309039) (lf 121510330736797) (lf 3178833))) (node (node (node (lf 2617319431) (lf 92369446043676) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 44535120453641) (lf 139104127590605)) (node (node (lf 44533509398537) (lf 14362894422) (lf 44533509398537) (lf 44533509398537)) (lf 8781505959783715618958) (lf 16040845519) (lf 17114816703)) (node (lf 30238247673863) (lf 101717107974313) (lf 123709622509769) (lf 3260715)) (node (lf 8117288054694580748428) (lf 4228358193) (lf 69825364418639) (lf 3342685))) (node (node (node (lf 7305658333200028598407) (lf 15033171998) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792726454291169416) (lf 972891882211803272) (lf 1958065)) (node (node (lf 12013723795) (lf 14227955796) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 114912724066449) (lf 3227907)) (node (lf 118207768879239) (lf 4094124059) (lf 9150593986187843240088) (lf 3522871)) (node (lf 1368227) (lf 46734412161093) (lf 193520556802128) (lf 3457383))) (node (node (node (lf 79791760533807327459983364) (lf 1925283) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1532067) (lf 1679437) (lf 1859795)) (node (node (lf 46732801155093) (lf 16644866148) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674136125460) (lf 14698569875) (lf 3244303)) (node (lf 101715094462613) (lf 4094009373) (lf 53332555817045) (lf 3227975)) (node (lf 125905424130181) (lf 117111747289221) (lf 129757741858980) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x148a48dc3a10789 0x16c4291491d8822 0x1684423491f882e 0x24861ba837d0d5a) (w 0x1c44491c7ff0f8d 0xcda493c5d9124b 0x7ec18d492985d6 0x13a4292492b824a)) (q (w 0x24be33686b6925b 0x14a2498c8050fa5 0x24ce38686f70f56 0x24de2da893582f2) (w 0x14a249cc4990159 0x3fc17f493b8b6a 0x172e2e5852e927b 0x1e1449fc8090f55))) (q (q (w 0x250e40487549283 0x5d419289458e1a 0x252607f894785c2 0x252e24c84950385) (w 0x253603380710001 0x5d24a7c6810c2d 0x2d406349518286 0x1c3205ac47d015e)) (q (w 0x25562928953927e 0x255e35b866f0649 0x1bb4379880d0eba 0x14924acc7af0f66) (w 0x45400a495b8cea 0x257628b8519006a 0xc924afc67b0a31 0x258e0a7896185c2)))) (q (q (q (w 0x524b2c4e90a11 0x201a4b3c10f023e 0x256429249699012 0x25ae274814f0b82) (w 0x25b62e2841f0a69 0x4ac4b7c3f90a35 0xdf407b82fe92e3 0x4f449d49738cea)) (q (w 0x15442ac88ce9277 0x23542a788e292eb 0x1534415497592ea 0x25de4ba88351052) (w 0x1e824bcc1230a31 0x1db24bdc7ab1012 0x200c3c9497d900a 0x25fe40487c28f27))) (q (q (w 0x260e2ee8981900e 0x148c4c2c97b0a15 0x1bdc3fb8676930f 0xd2c1a788988fef) (w 0x262e213805e9313 0x26363ef87f50f61 0x17d24c7c9430e95 0x20143d149918ce2)) (q (w 0x17f24cac7c51327 0x25fc3d549978c6a 0x2666212861892ff 0x1dc43e5c7cd0f95) (w 0x26761e385dd1337 0x14ca4bec97d0e99 0x19b4359499f884a 0x268e1f885169343))))) (q (q (q (q (w 0x262444583511155 0x269621385349313 0x1daa4d3c3a30d6d 0x138c22e49a99012) (w 0x54e38481529357 0xc8c4d6c9430ed5 0x7dc14049af8792 0x1c2638481549363)) (q (w 0xc8a4d9c3f10a3d 0x48c47149b58eaa 0x1f043cc49b79156 0x26e613884690e82) (w 0xc524ddc22d0671 0x26fe08b89bd85de 0x524e0c1170029 0x1ba43a149c3884e))) (q (q (w 0x24bc286474384e2 0x271627a85188a1b 0xcea4e3c92f0a45 0x19cc2fa49c9845a) (w 0x27362d085189397 0x273e2ca859f08f9 0x274622d848f08b9 0x1d324e9c2910501)) (q (w 0x231c00a49d5900a 0xd4445948c79106 0x1f343a849d7868a 0x276e18087a713b3) (w 0x156447649dd8a16 0x151c46849df8a8a 0x1e924efc9df11aa 0x17d428587d50fea)))) (q (q (q (w 0x278e4ca85de93c3 0x4a44f2c38d0629 0xed61da828093cf 0x143a4f4c9a9100d) (w 0x1f343d349e393c6 0x270e1eb89c28f4f 0x1ada4f5c8090fb5 0x1a0c19c49ed8d1a)) (q (w 0x27c633a850a93df 0x11f23a0c74104e1 0x15ea4f9c56b092a 0x14922bdc4ff0352) (w 0x215c00a49f5925e 0xbac4f2484d909a 0x5740ac801490af 0xf124f2c8cd116e))) (q (q (w 0x273c4ae49f7935a 0x270609589c092bb 0xe4c22f802b0631 0xfc428f859d0922) (w 0x13dc27c847d002a 0x15bc34249cf8d06 0x5423e82ef13f3 0x146c28c83f907e2)) (q (w 0x147a4e7c9c1139e 0x542cf83f1024e 0x257427b84f908fa 0x27f62cf89b293f7) (w 0x19a24ffc4f708fa 0x44400a4a018c8a 0x2640cb4a038242 0x146c4f98518940b)))))) (q (q (q (q (q (w 0x13d42988a0313e7 0x208c1a188249407 0xd241a7889e904b 0x1a8c3424825904a) (w 0x5fc0ad851905ee 0xc8a351c4f51406 0x1dac1e24a038746 0xe8c4fb8322940f)) (q (w 0x2826073819a93ef 0x1dba505c119033d 0x1802506c7310ffe 0x1a743424a0f87ee) (w 0x284e26e845e9423 0x4a44ff4a1587e2 0x9cc13d89cf12ba 0x1b4441b49cf846e))) (q (q (w 0xd341a189ce93ff 0x273e2a6868903be 0x14c401a80d70029 0x15bc2ba85170a32) (w 0x1e4c3f54a1789ea 0x1e4e1d3864f08d2 0xf5c21984f512b9 0x271a50cc05d03be)) (q (w 0x1bb4379880d0f66 0x16cc19187590eba 0x1ffc3d749c78746 0x148c50dc80d0f5f) (w 0x271c3378675134e 0xea41e449c78b66 0x1e263ff8788943b 0x28862238a1f8f8e)))) (q (q (q (w 0x1ffc3ac4a238bba 0x1adc1918a25901a 0x28a63fe86de944f 0xa02515c0010e7a) (w 0x1ffc3984a2d8716 0x28b61c28a2c945f 0x11a40008a290f29 0xcdc1b6869e9453)) (q (w 0xc5a518c2f30d0a 0x1ff43ca49b19362 0x28d617583169467 0x1e1a51bc5b30a45) (w 0x26ba51cc7a3100a 0x1bdc4da49af8746 0x28ee1768280936b 0xc8a51ec3a30791))) (q (q (w 0xe3c1404a3f85c2 0x7b42fa4387870e 0x290e4c086b69483 0x29161d485bb0bba) (w 0x392373c6e90dcd 0x199413246e985de 0x291e1a681fd0bfe 0x1f4c28386710be1)) (q (w 0x1f4e3c386eb0f46 0x1a12524c1130029 0x1f343d94a4b85e2 0x1762527c75d149b) (w 0x44c4de4a518f86 0x294e4958015137b 0xa0252ac1ed0491 0x49442b4a5785e2))))) (q (q (q (q (w 0x1eac37b8a5094b3 0x28fa52ec52314b7 0x4142844a5f8746 0x7941804a618b0e) (w 0x29964cd83c494c7 0x26542ec4a678bb2 0x25f64be83c494d3 0x94c11b4a6b85fe)) (q (w 0x293c19342538566 0x50c1708529149f 0x4f449b4a6d8b66 0x29be3e6878c926f) (w 0x1bd438b4a718e6a 0x5e2539c17b0e2f 0xf8c2834a758262 0x1b8436f800094ef))) (q (q (w 0x14244bd8a3694f3 0x249c0bd4a7b89d2 0x29f603e817a924f 0x29fe2d98a5b146d) (w 0x2842540c07702f1 0xa0423e8a8389f6 0x2a1631386390c6e 0x1fca543c07d0889)) (q (w 0x4c40ba4a898e86 0x2a3626386689517 0x77c1198a57066d 0x2a3c1988a84951f) (w 0x189c31c81df0466 0x11bc2388a308663 0x17fc01b8015080a 0xc4a198c3310bfa)))) (q (q (q (w 0x248c398447185d6 0x134412685df0e63 0x28c61b686849247 0x77c1408a8f05e2) (w 0x1bd439b4a918466 0x1d7e37a875e8e6f 0x24ac549c2ef0029 0x8ac140492b862a)) (q (w 0x1bd637a8752952b 0x10123a9ca2b04e1 0x17fc300802d092e 0x28d2515c1fd148e) (w 0x287c2ef4a978686 0x2a6e36588ae9533 0x11a239ec73d04e1 0xe0c1404a9d8f2a))) (q (q (w 0xd3449583838712 0xc540fd8a929257 0xda44d84a938636 0x240a4d8c62d0cfa) (w 0x246254fc9010d8a 0x226a550c6cb0da2 0x3fc03e88ad069a 0x5ea551c17502f2)) (q (w 0x4ec4344aa580c2 0x2aa61a68a92954f 0x17fa555c58713c5 0x20143874aad8c6a) (w 0x27c41804aaf8e9a 0x2ac6375874d0f46 0xc52559c9310e5d 0xa5418a4ab58066))))))) (q (q (q (q (q (q (w 0x2ae607f8300956f 0x2aee09d83b11291 0x1e2a55ec6870a61 0x2b063898abf8fea) (w 0x269a561c0a70539 0x1d544038a030cde 0x17743e18ac58dee 0x2b2605281c4958f)) (q (w 0x1e8e37587a30a1d 0xf22565c34308e1 0x1e440a4acd8ede 0x24942ef481580fa) (w 0xd0c4944acf82f6 0x2b4e32085fe95a3 0x5ea56ac13b0651 0x2b5e07f8a3f128a))) (q (q (w 0x280c56cc66f0d6d 0x2b764a2817895b7 0x264c3874adf8652 0x1cc0bd850b15c3) (w 0x16142834ae381fa 0x1d5456a886895cb 0x2b9e45a83a3041a 0x1b6636d86d90001)) (q (w 0xe045518761027e 0x221407380f9062a 0xb9c16f83751192 0x1b6e17088ad05d2) (w 0xf8c44d8a2b1201 0x1b6c0bd850b00fa 0x140c33a82e1115a 0x1f412546db91ae)))) (q (q (q (w 0x2ae44568a2b1136 0xf8c480860103ca 0x28ae46b850307ba 0x39c5438aa91135) (w 0x1740ef840b07ae 0xd345294aa391ae 0x1f42c3889b1092 0xf5c551817b0a1e)) (q (w 0x294e46b805d03be 0x226c2d48abd04c9 0x4c40f284e7125e 0x2ae4285806100fa) (w 0x22b407f8ad71292 0x1bb44068a2b14a6 0x8341eb8a030eb2 0x1bb645a83a311ae))) (q (q (w 0x19d436d83e515c5 0xb0414383750dda 0x1e143d083c9078a 0x1c34396874b0ed6) (w 0x18441eb8ae70dee 0x22d41d1842511ae 0x102c54346db9542 0x240454285fc8ddb)) (q (w 0x1e2c37683dd07c6 0x3fc0bd87130de2 0xf5c1a1832b115a 0xcc2376c07d03be) (w 0x2a5c456433183be 0x92c07380ff03ca 0x1bcc389873502f6 0x2a1c3c5878d0de2))))) (q (q (q (q (w 0x14ac198890107c6 0x1f437686890a5a 0x1b6c11782331136 0x174106840b07ae) (w 0x1abc21585030c22 0xcc621288d71542 0xcc236dc3b115a9 0x5e2198c9ff0da2)) (q (w 0xe8443446ed8e1a 0x1ecc379875d0652 0x102c45a81430a4e 0x2122379c4e9041a) (w 0x39c07c83150706 0xcc524478d9222 0xd0c1c18acb062a 0x29ec55047b385d6))) (q (q (w 0x1e343d988490b0e 0xf5c119834305d6 0x27fc02e81df0816 0x1bcc488833111de) (w 0x1bce19888ef13fe 0x1c4c3c6c7f50e65 0x102c51b8aa08f67 0x5d409e88689293)) (q (w 0x1eac37b870d1457 0x22b407f84e91292 0x27fc19888ef0de6 0x7b430089008663) (w 0x161c2ec46f383ca 0x292652785269293 0x2142527c1310a51 0x1bd455c4a538b6a)))) (q (q (q (w 0x4c41cb8ad0950b 0x142457081749547 0x77c49582369553 0x2af609f81789257) (w 0x1b8436f894d0002 0x1c463ff87108dc3 0x2b5e0ba894d8ede 0x7941234ae38792)) (q (w 0xcc6368833095cf 0x29a62c38a6914c1 0x28da129c1df04a5 0xe745444ae989d2) (w 0x1acc35b82af0c9e 0x5ec55783009513 0x2bb6039817a95d7 0x2bbe37b876b0795))) (q (q (w 0x24ba4d4c9a90f55 0x201c51b85291546 0x273a403c5b30f56 0x184402e83d70842) (w 0x2a8e2a68688939f 0xbbc28e802d0029 0xa4c18b82650d06 0x2bc64e08a9303ee)) (q (w 0x1a140fd84f90029 0x2bc451d89c1062e 0x11d423b892b0b4e 0x14ec2a6843308d6) (w 0xd3454986891362 0x2704308822f0456 0x24ae1eb81df00ba 0x28ee2e986d11136)))))) (q (q (q (q (q (w 0x1b44549c6cb0d3d 0x1741eb843308ea 0x2bce201860095e3 0x13e457ac0151402) (w 0xc141868af10d0a 0x1b440ef86110c26 0x11ac159827b04e6 0x273c1eb84330966)) (q (w 0x2bd2182c05d04fa 0x270418b8af185de 0xf5c21984b308d6 0x28061018a0095eb) (w 0x1a1427c8af7802a 0xf5c21984b308d6 0x273c1828af50616 0x1b44139827d0566))) (q (q (w 0x77c02e86130c22 0x11d413d86d11526 0x9f44e783d70866 0x25741c9430580ba) (w 0xc14215853b09ea 0x1b4402e81df07ae 0xc1613e827b04e6 0x15bc34282ef02cd)) (q (w 0x146c298849508fa 0x14ec27a89f30a32 0x1744e086110856 0x9f411983d703be) (w 0xc6c1778af693e7 0xc1c5784a93862a 0x146c2fd866895e3 0x280400a820709f2)))) (q (q (q (w 0x2a4c3438af10632 0x77c4e086110c26 0x9cc2e986d11256 0x12cc23583050566) (w 0x273c1eb89f30866 0x5e213ec05d04fa 0x1f41e58305929a 0x283412348d191a2)) (q (w 0x273e46c83cb00fa 0x23444e78aef100d 0x80c32286690582 0x2b4427c8131002a) (w 0xda41b186c30d0a 0x11dc25984b90502 0x15341ba843308d6 0xc540f282950a76))) (q (q (w 0xd0c1758a970d12 0x24ac51d827d046e 0x174c20583d71382 0x184c02e820d03be) (w 0x239436889ff0c22 0x239213ec6d10662 0xcc619888078da2 0x92a468c0fb02f5)) (q (w 0x2574424492b83da 0xb844fb891106fa 0x8340ef83d7116a 0x10ac27a853b00ba) (w 0x22d24aec3310da2 0x27ea4e0c8ef14da 0x77c1eb84330a9a 0x25744e049cf80ba))))) (q (q (q (q (w 0x1b444ff820d0816 0x27063b683c492bb 0x273c212853b1431 0x1c544ec82fe939f) (w 0x16d443449d982ea 0x25764ae8aa093e7 0x14a44fdc97f0bb9 0x286656081789403)) (q (w 0x21a251dc4030a3d 0x235c03e8a6d926e 0x226c4ff840b0842 0x1b44477895d045e) (w 0x1d344b98a369527 0x1c3c37b86eb0f56 0x264451b4ac18e1a 0x1bdc37887ab0faa))) (q (q (w 0x7b4181874b0e9e 0x117c1ee83f71202 0x18403b881b09ca 0x15345508ac102f6) (w 0x10cc42480f706fa 0xf5c4778a93139e 0x27fc198805d0816 0x2574117889b1222)) (q (w 0xff448046f78da2 0x1ccc181892b0de6 0x11f437586f10e9a 0x5ec50b870f0e26) (w 0xcac1be80f70d0a 0x273c344807d1092 0x10ac29d84f511ae 0x244444d86f7084a)))) (q (q (q (w 0x17410681df07ae 0x8bc19886d10c22 0x1f3a198c9ff12ba 0x1bae2ec80e714e6) (w 0x1b4413e83311159 0x228c21586a284fb 0x1b1413d88af138e 0xd4445688a9046e)) (q (w 0x1a241a48825069e 0x102c0ef820d0aa2 0x5bc308805d07ae 0x1b44456433184fa) (w 0x9f4378c34f0d47 0x22d44e38aa08def 0x1402399c40b041a 0xda4494868502b2))) (q (q (w 0xc5414a828106c6 0x1ccc1758233152e 0x1a8c4b386d111de 0x1564219847708ea) (w 0x77c37b86890a8e 0x9f4308805d07ae 0x161c53d43318662 0x24640e08849020a)) (q (w 0xdc447288ef0b4a 0x174c34b83690d36 0x1bde2c388488b4b 0xd24399c5470d11) (w 0x2a82412c27d0e9b 0x1e2c3fa87b115d2 0x228e1f1878b8886 0x1a1454881830b49)))))))) (q (q (q (q (q (q (q (w 0xbc400280330a02 0x180431c8281040a 0x24043c583dd0bfa 0xf5c20581df1146) (w 0x8cc19882f90c22 0x23bc13e83490d12 0x1bcc12545a5845e 0x812379c3dd0882)) (q (w 0x199431c80cb011e 0x3123c5c5fd0c02 0x1e2c2028031011e 0x4035892b1202) (w 0x11a43ca87fd0dbe 0x142c2bf80f3020e 0x21240e786f30a0e 0x202439687a114c2))) (q (q (w 0x206c5508ae90f56 0x13a42d284d1099a 0x243c47788d71136 0xbe40ef88851192) (w 0x12f4259847508d6 0x1741eb8433093e 0x9f41178611104a 0x1b44198820d0816)) (q (w 0x154434445a5900e 0xd242ac86888c23 0x10ca379c27d0dbf 0x1bcc2d284770e66) (w 0x1741eb83490c22 0x2024396447784fa 0x1774252864e8b4b 0x1fac43485bb0d76)))) (q (q (q (w 0xddc138873b1006 0x22141e489f70592 0x1dac1d182e1121e 0x20343aa88090f86) (w 0x83452f87590ffe 0xd4411b889b053e 0x271c47785470d12 0x17420581df041a)) (q (w 0x9f43028aa1116a 0x9f623b86d10662 0x14a2198c97d05f9 0x1ada23bc5b514b6) (w 0xd4430846f38752 0xdc41b786848e67 0xdc61a4868886df 0xe4a3acc34f0d11))) (q (q (w 0x9dc1ca478b852a 0x26b419443918722 0x25140ba43958792 0x1b5c47d47958652) (w 0x125c2ff482584fa 0x155c3ac48a38c02 0x93453884448aaf 0x2092454c07d07c6)) (q (w 0x13d428d48258d96 0x259e40487d092bb 0x170437947558eaa 0xc0433985f28de7) (w 0x273e29d868892fb 0x296e09d8add15a9 0x10842ae4a618746 0x19ac35e4a718856))))) (q (q (q (q (w 0x340b44a738c12 0x17042944a918022 0x1ffc4064a938822 0x9cc13b83ba9583) (w 0x2bbe2f4861895bb 0x2bc6002800302d1 0xe4a51cca390891 0x2ad45654af586c6)) (q (w 0x170c2974ab585d6 0x13f42994af789f6 0x58c4634af982c6 0x24b44bd850895f7) (w 0x154e2a9868895fb 0x9dc17682070625 0x16c02e833895ff 0x192432589b89603))) (q (q (w 0x2c164a084449607 0xc5a583c5e90c2d 0x2c2608f819f0056 0x1f72585c7cd0fad) (w 0x1fd43ef4ac19582 0x16962d287da8fbf 0x18723edc0931415 0x21a2586c6470816)) (q (w 0x2c3e47789190b82 0x2c4610681310671 0x1e2a3eac7f50fa9 0x1e2e18b831506c6) (w 0xcd2589c11b0635 0xf7422b4b158466 0x2c6650d892c962f 0x1eaa58dc3dd0be9)))) (q (q (q (w 0xf8c29385f512ce 0x274a3d5c5e70822 0x14c30c4967856a 0x2c76091851a93a7) (w 0xc5a58fc6810625 0x13d458e4b218d02 0x1b9e37380009647 0xce2592c5c30a69)) (q (w 0xd8c1dd4b27846a 0xed61db83b49653 0xcd2595c203062d 0xadc19c4b2d8572) (w 0x1aea597c2eb1252 0x2cbc1404b3193d2 0x179c3054b338d2e 0x24a45978b28966b))) (q (q (w 0x2ce6214845c966f 0x235255bcab7062d 0xda43424b17962e 0x1dce3ba87729677) (w 0x183259ec3b51251 0x149259fc4110bce 0x2d062e086f31436 0x2d0e1758b370629)) (q (w 0x81a5a2c2cf1031 0x2d1e18b851b07ee 0x1a12585cb0b0e29 0x2c0b54b4981ba) (w 0x16419a416b82da 0x2b0656086ba82db 0x17f23eec7ff0fb9 0x18523ffc63707e6)))))) (q (q (q (q (q (w 0x13a457e4b4b8bd2 0x2d36016851a95fb 0x26aa391c7750e45 0x28cc3bc47758852) (w 0xf223bcc3ef08d2 0x53c45a49ab8ee6 0xf8c4804a3390d2 0xa5c1034b4f91ae)) (q (w 0xc449c4b51805e 0x2d460ee8b509273 0xbda11cc1df0471 0x18b434f42f783c2) (w 0x196631486588c5b 0x10d221bc3d7086d 0xf6c2f5443587ae 0x10ce1eb84328bd7))) (q (q (w 0x1022280c3d90a01 0xf54202440987aa 0x101e1ea8406880b 0x8da34fc53f12d9) (w 0x77c11e423783be 0x8ee0ef823a847b 0x81a313c6270c89 0x774102420783ba)) (q (w 0x8260ee8208840b 0x2c8a105c1dd0415 0x7744b346458a7a 0x18ce30f863292cf) (w 0x882318c61f0c61 0x764112422183b2 0x88e0ec8222844b 0x10721f7c3cd07dd)))) (q (q (q (w 0xf3c20d441d879e 0xfb61e683ec8837 0x7d2327c6210c9d 0x22244f241f583ae) (w 0x27961a18ab492db 0x1a2255ac3470d11 0x4f45494b238a86 0x2bfe13f8afe9527)) (q (w 0x2c0a50bc479142d 0x3c05a4b038c42 0x1b963728000816b 0x236ec6dd0001) (w 0x1bbc01240018dc6 0x1b8e39c8270804b 0x9c2377c73b04e1 0x1e4423442718e7e))) (q (q (w 0x1cee3cb84688e73 0x11a239fc79908d1 0x1e7424644698f36 0x15a63db8568891b) (w 0x19da3c8c7f90ced 0x202438f46778ff6 0x15a640485688e3f 0x1e42246c8050919)) (q (w 0x1fd40124791900a 0x1c563e68714804b 0x1b8a390c7cd0e41 0x200439c46e39002) (w 0x1b7640186dc8e73 0x1dfa377c8030ddd 0x1fbc000477f8ffa 0x9c63f782708003))))) (q (q (q (q (w 0x1c0239dc7ef0e75 0x1f043c047018f82 0x1e5e3e087bc8f03 0x1cfa372c7c10dc9) (w 0x1da4381473f8f82 0x1c763b4871c8e07 0x1bea395c7690e55 0x1da43a446fb8ed2)) (q (w 0x11ce23980148e93 0x521ecc3d90029 0xf5c00a43d587aa 0xf6e1ed801487af) (w 0x52236c46d0029 0x223c00a447988f2 0x1e6645e80148ed3 0x523cdc8cb0029))) (q (q (w 0x22fc00a479d919a 0x1ef641380148f6f 0x523e0c8c10029 0x4c23e40159086) (w 0x1f36438847c8027 0x11f2004c00908f9 0x21fc3e6400f801e 0x17ae0f185ea88fb)) (q (w 0x1da21edc1e307b5 0x21d43cc476990da 0x1e6e443879a8f33 0x1eda3cec8890f39) (w 0x20843de47b790ee 0x1f0643c87c08f7b 0xcea00ac83d0029 0xc05a47cd951e)))) (q (q (q (w 0x1fbe0f6897c816b 0xbf23fac1ed0bf1 0x1dd23fcc1ed1396 0xdf442447758116) (w 0xb9417187528ff7 0x20061fb845e8ffb 0x24c43fc480389c6 0x4c46347f993aa)) (q (w 0x20164868009001e 0x20260ae815907a9 0x20860ae8159118d 0x209e1d0814f0649) (w 0xc9241ec22f0c31 0x21b640988438ebe 0xe4a438c78b0669 0xc5c2ff82ed0c72))) (q (q (w 0x2adc1c9831490eb 0xc5a34dc67d0d36 0xcda43fc1fd05de 0x12244dc488f876a) (w 0x17cc2fa861f0512 0x13c42098a78917b 0x22da45fc5250a52 0xc5a45bc3a90742)) (q (w 0xf62460c2eb03f6 0xf52465c9ef045a 0x233628f897909f2 0x25f6192813b10cd) (w 0x269a4e5c57d0bb1 0xdd41e54a8f8d1e 0xad415d80c296a7 0xbb401983128187))))))) (q (q (q (q (q (q (w 0x1ddc1f64aff95fe 0x13b42758a2896ab 0x2b86570850e9453 0x161c07c8b5782f6) (w 0x2a6654c844896b3 0x19c418d81e50be9 0x24c4287850701ce 0x27c417f4b5b9326)) (q (w 0x1d4a5aec9d51326 0x29e25afc211042e 0x16b44f64b61826a 0x2d8e33e86ac93db) (w 0x5ea5b2c2430651 0x85459a4b6781ea 0x16be2d785d896d3 0x2dae0bc83210499))) (q (q (w 0xc8c0f782e70ea5 0x1c5c5b54b6d8496 0x43854b6b8e6e 0x4fc373415782ae) (w 0x5ec0bc80fd01da 0x4d4076817496df 0x1c403386e696e3 0x2dd65b88b6f16e7)) (q (w 0x16b44f689810bb1 0x4d41924b778afe 0x83c3a186e705ce 0x9340f781e90426) (w 0xba41924b79849e 0x2dcc5bc4b7b826a 0x15fc2834b7396f6 0x2df62d685d896f3)))) (q (q (q (w 0x17bc3c84b7f8afe 0x5e4127824d063e 0x16be2bf85ae863f 0x1e46076813302e9) (w 0x264c4b4892f0a11 0x2e062ec87c50f86 0x2e0e07381e50631 0x219a5c2c3a110cd)) (q (w 0x16ec4334b878752 0xe0413887649713 0x5ec5c1824e84e3 0x1c1a3b2ca2f0e22) (w 0x42c09f87078002 0x5e41278b7b003e 0x1c5c3af8b6b02f6 0x16045be4b6b8e6e))) (q (q (w 0x2e2e24c80ae96fb 0x18325c6c037080d 0x1aea5c7c5e7042a 0x11a25c8c3b10b76) (w 0x1cdc5b94b9396e6 0x4c44ab4b738ebe 0x2e5629785330b52 0x14625cbc4951009)) (q (w 0x172a5ccc5a10252 0x16744d145cb883e 0x2e765c383c89737 0x28725cfc12b0a31) (w 0x16ec2ee87cf0ee6 0x2e8e07486e49743 0x26e25d2c66f0645 0xf8c2244ba78b0a))))) (q (q (q (q (w 0xeb435b4ba980fa 0x3f41f58024875b 0x5e2012c1ef00e2 0x2d825d5c0670272) (w 0x1f40bc4b61827e 0x2d965b28178975b 0x7225d7c13b0649 0x255a5d8c8130e46)) (q (w 0x1f0c3af8bb392d2 0xc42034bb58f9e 0x4a40e2851d0932 0x2ee629c8518976f) (w 0x59457d4bbb8252 0xa8c15386b495f7 0xf441e68506977b 0xa8c15386ba977f))) (q (q (w 0x2f0e073817a9783 0xc6c18c82eb06ad 0x5e4023824a978b 0x2f1e39b871700ce) (w 0x2f2639c87e30c65 0x2f2e30f8289090a 0x2f225e6c4eb14ed 0x2f3e1448bc98c3e)) (q (w 0xa8c1508ba51779 0x134c39c879e974b 0x2f4e212852e97a3 0x1dea5eac2890c65) (w 0xf3401083ed0dce 0xf3c1e68a8687db 0x2f5e31185f28ef7 0x77c31482b91459)))) (q (q (q (w 0x5940b1879a8c53 0x1d263a4846897b3 0x92a5edc2a30645 0x42a5eec1d903ae) (w 0x7945e2410b8e0e 0x2f7e024860c8e0f 0x2f8615382a11669 0x2f8e03880fd02f5)) (q (w 0x142428783e91451 0x12bc3044bbf977e 0x33c37344af8952 0x9140f7817b02f2) (w 0x2f7e0238bde848b 0x17c2242c48517a9 0x6940e54be58bce 0x2fa62648a9c97cf))) (q (q (w 0x2eac0bc81330db9 0x119423184d297d7 0x3b4074858e88c7 0x2a7439d8a790f76) (w 0x2ee627a8bb889a7 0x1fa25e7c48b179d 0x2fb630f8bd50e86 0x2fbe31286210d65)) (q (w 0x2fc61ce868f0d6d 0x17c25f9c6730be1 0x109430a448b8916 0x2fde2f38bde97eb) (w 0x72a5fcc4f50a39 0x1cf41cd83c506be 0xf121cdcbab14f2 0xe6c0ab4bfb86ea)))))) (q (q (q (q (q (w 0x177425286b297fb 0x187c5eb4bff8b6e 0x22e427a8bba97af 0x21063bd88bb1082) (w 0xf5245cc4a70bb9 0xa945f348bb806e 0x2f9e09d88609777 0x19c5e38b8302f5)) (q (w 0x19c55e4b838e2e 0x7e00f824a957b 0x35607680d50a11 0x30060f78071049d) (w 0x300e27a8539133d 0x1e6a602c71502e9 0x1ecc1274c078256 0x194430d47b382f6))) (q (q (w 0x302e3358bfe9813 0x5ec12780e70e0d 0x13d4094851c8e0f 0x22ee0ee88ba981b) (w 0x5bc38b87370e0d 0x1fb43274707847e 0x30461d283c8981f 0x188e30f86230be1)) (q (w 0xf5a609c68f0d69 0x1fcc3274c158026 0x30664928178982f 0x306e16182c90e81) (w 0x307632a82330c2d 0x4c004800f0f6d 0x287c22448eb91d6 0x25a435b4a1f8bba)))) (q (q (q (w 0x28341264c1f8ed6 0x83c1cf8c218792 0x30965c489169847 0x2d1a613cafb0a61) (w 0x25c41778117156e 0x109c0b28532968f 0x15dc20f8b969853 0x39457c85190a36)) (q (w 0x30a44638163022e 0x13d44b882eb184e 0x13741f88456972f 0x14cc2e4804f100a) (w 0x109c27a85cb0a5e 0x30ae3b983c4984f 0x1c1e3b98b530e0d 0x1d02510ca210bbd))) (q (q (w 0xf2c1ce83a706fe 0x1b1c6124b538792 0x1b1c48a4c25922a 0x307e60f83c4985b) (w 0x1a3c2c78c2f86f2 0x1ce44dc87b9073a 0xcf4106824a9863 0x81c3c78add0e6e)) (q (w 0xf740f28037088a 0xe340948c0d0632 0x13246188581108e 0x14dc2058a230906) (w 0x23144858881047e 0x30b448b82eb122a 0x140c16482c30afa 0xd7c1384c3389ea))))) (q (q (q (q (w 0x1dbc0e483c5036a 0x1c3438883a90e3e 0x2204098817910ce 0x2f0c5fc4c359216) (w 0x287c3e783dd0e2e 0x11ac5c64bc38bba 0x4a460685cf0632 0x15942c08847071a)) (q (w 0x2f0c24184c91862 0x22042e985031866 0xbac48a88c51216 0xb0c1648c350afa) (w 0x235403e8c2d122e 0x2f8c2694b8d85f2 0x30ce38b8b8302f6 0x30cc61ac8130d6d))) (q (q (w 0x13244dc839d0d1e 0xf8c4238a1f071a 0x238c2c285870afe 0x220416182c9171a) (w 0x23fc48a88c51216 0x245c17588d500fa 0x11c2694b8d985a 0x5e40bd8c01049a)) (q (w 0x2d4c3b78711145e 0x1ce439f87b90b1e 0xea45664b5380fa 0x211c1c688670eca) (w 0x22042818b530b02 0x23fc48a88c51216 0xa3c2fc4b5380fa 0xf2c1ce838103d2)))) (q (q (q (w 0x1d843b2876f0792 0xf8c4238739071a 0x2d4c47185870afe 0x1f642ee84830992) (w 0xbe45c687070f9e 0x23fc48a88c51216 0x245c17588d500fa 0x12b40584761985a)) (q (w 0x12436e8bfd0dfa 0x1dcc54c8a2107ce 0x5e40bd80cf0e46 0x1f42ec87cf0e2e) (w 0x1d965f889b8895b 0x24bc0e181a10ad1 0x219c18c83a916a2 0x1a344b4838d0b42))) (q (q (w 0x17bc306890496a7 0x12451684450466 0x55c1068bc71706 0x220c1cb83a9067a) (w 0xbac462890d1102 0x5ec06781311166 0x17be03e871702f2 0x24bc1e281b10ad1)) (q (w 0x27ac3b980f50bde 0x1f438b817b12d2 0x13ac28341b18d1a 0x2d4c5e688e28ad3) (w 0x13343b281b1108e 0xb2407384ad0992 0x1e240bd82cf0586 0x1c5c383899312d2))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c3e287c30f8e 0x30b448b87610bb2 0x8fc45982eb184a 0x23b4462890b1102) (w 0x235403e88ff122a 0x1c443b783c48363 0x2a745bd86e0895b 0xf9c1f0875f0e2e)) (q (w 0x1f42ef8a990f9e 0x2f0c1f188e28bdf 0x1c5c5ba46e1943e 0x1d942348c311026) (w 0x25f23b0c2c90586 0x204c4f3875f05be 0x16044f688e3108e 0x242c44087610afe))) (q (q (w 0x245c1d18915118a 0x28bc5c94789985a 0x1dbc4f6897d9286 0x1c1c1e488130ed6) (w 0x1b8424184c90f12 0x231448588810afa 0x2e241d1807d11fe 0xc741ab8c2d122e)) (q (w 0x1b92370c23f02de 0x1a3c1388c1b01ea 0x5ec16182c9134e 0x25a41e28b7b157a) (w 0x1dcc3af87170e0e 0x1b842ec87cf0f86 0x30b448b83a31712 0xbe446a807d0362)))) (q (q (q (w 0x23b4462890b1102 0xc640238ae68363 0x5ec5f180e709a6 0x1b863888a2f02f2) (w 0x2e5a383c94d02f5 0x1a3c35c49e78a72 0xe6c1e284b104e2 0x1c5c3b983a90f22)) (q (w 0x1f0c4b487cf0e46 0xbe443382c90586 0x2b9e462890b1102 0x238c3e78773173a) (w 0xe6a5a9c07113ce 0x1ae440987730e46 0x1e4453c873d0d1e 0xb24161806700e2))) (q (q (w 0x25a435d46b98752 0xea435c870d1707 0x2314485888110ce 0x2cc659883c88d73) (w 0x177425284a70d72 0x238c2c38b8716a6 0xb243b246b993ce 0x1dcc4b483c90586)) (q (w 0x2f442ee87cf0f86 0x15fc2c28b870d72 0x10e4462890b1102 0x1ae603b89e711c6) (w 0x5d41d484ed02ad 0x1f3c38b8b810a12 0x55e2ec87c51326 0x13b62d185971009))))) (q (q (q (q (w 0xb24058839b10cd 0x29e437f890b0586 0x2d4c5ce8881118a 0x1c8c0ab80ed01f2) (w 0x17643e787730e2e 0x1c403380770d72 0x245c5c488c51102 0x22cc4f388e3185a)) (q (w 0x2f8a0abc8ed0362 0x1ae63e78ae70e2e 0x1c8c5f187910735 0x1aec40987730e2e) (w 0x129425388670752 0xb0c16486b90bba 0x1ae6462890b1102 0x9c410681e9048d))) (q (q (w 0xe741d38131067a 0xf241e58179072e 0x1bfe3b987170e6e 0x2cc2573c6970d59) (w 0x1f3c2ee84a5170e 0xbe42c386b90dfe 0x238c175890b1102 0x1ae437f4b5393ce)) (q (w 0x1f3c38b817b01f2 0x220417c8b530bb2 0x279c47182eb1216 0x2f444c1876496a7) (w 0x2e3616782c30592 0x2e34370876f1739 0x16142c38847071a 0x231448588810afe)))) (q (q (q (w 0x2c2370c2eb122a 0x2eac5f5839b0dfa 0xb3c16182c910ce 0x2f8c06a80f90dfe) (w 0x1c8c4c9817902f6 0x1f3c3e287730e2e 0x55c5a986e10bb2 0xbac5c489e711c6)) (q (w 0x242c44082f91166 0x30b448b88ff118a 0x3560d8843911da 0x1dbc0e481b50789) (w 0x5d438687110e3e 0x146407388670276 0x55e29c84f50afa 0x1f0c3af89691729))) (q (q (w 0x109c0ab85d90f9e 0x25c45cc88c7108e 0x8fc27a8539168e 0x1e220abc3a31106) (w 0x238c2c385850d72 0x11a21cdc91502ae 0x1f2c5ba85dd094a 0x2cc43b787710e22)) (q (w 0x22042c2839b0792 0x238c5bb88c51216 0xe6e1d1891502ae 0xb0c164868f04e1) (w 0x25a41e483c5134e 0x1f3c3e180f90ee6 0x238c1cd85d91702 0xe8c1ab8b8902ae)))))) (q (q (q (q (q (w 0xbe40d880d5063a 0x245c48a890b1102 0x5bc11f88ed185a 0x55e4a18bb281ab) (w 0x9320d8c3c90ed6 0x2acc125439b8b4a 0x1ae62f382150bea 0x2da43bf8abd0839)) (q (w 0x1ac454e871713d6 0x17bc1f087cf0f86 0x1f45108a990bbe 0x193a2f7c5ad0b6e) (w 0x2c435e87010fe2 0x11410a820f0cde 0x25a40e686db064a 0x5e4386871f1286))) (q (q (w 0x1832022c3b10276 0x8542f38b690956 0x14e427a8bd28d63 0x1b8632386b28d7b) (w 0x1bfe0e687030161 0x2012380c42508b9 0x235a3c4c4d709ba 0x288603e89e78da2)) (q (w 0x146428d8495080d 0x2e36002811716a7 0x14c4297805b02ce 0x1b6a5c9c4f50a76) (w 0x1dcc3af83c90486 0x128e25185d88487 0x2dd436dc94516f5 0x2dd654e846914f2)))) (q (q (q (w 0x273a510ca2101a9 0x16ec48c4b958686 0x1b443658b9790d2 0x27943b78bfa973b) (w 0x58c0bc87990e22 0xeea5d9c13102ca 0x2cbc5a18b3715fe 0x239c1d48bb315a2)) (q (w 0xd0c3658b9510b6 0x1d945504aff847e 0x176416182c90afe 0x188c5ee824d0ef6) (w 0x25a43c68abf0f8e 0x1c3438987111262 0x4c410681790e1e 0xd0c1758929066a))) (q (q (w 0xf8c50f84cd0992 0x11c44f28206972b 0x195430d4bb38686 0xf140988304978f) (w 0x2b745d98375166e 0x8fc3658b95072e 0xc165ce8aff0686 0xf2257fc6d11201)) (q (w 0xc1457f4b378e0e 0x2e5636888b4860b 0x2eac3c88be314f1 0x279c1828b94973b) (w 0x1baa182c0d51442 0x1bae28b851b0afa 0x146c24a8009080d 0xc745c94bab8a32))))) (q (q (q (q (w 0x16ec4ab4b9382de 0x250c4b486cb11ce 0xe8409d81790e1a 0x255e3af87e091cf) (w 0x1cfa473c8e710b5 0x92a5e6c5b70b5a 0x1cdc5b98abd048a 0xb0c61142458e2e)) (q (w 0x16dc2d68a9c97a7 0x1cdc60d831e97d7 0x202c33a82e70e2e 0x1a344f68a271026) (w 0x2fac56384c9153a 0xf9c1f08b610dca 0xe8c56f813f026a 0x193c40986b4863f))) (q (q (w 0x2f3423487f1048a 0x2db25f8c5ad0b6e 0x2dac3af87370592 0x17bc22485890f1e) (w 0x4fc09a8bd3099a 0x2dae18f83a315be 0x1e3c22286b90839 0x1dfc5b0824503de)) (q (w 0x16b45b58beb08d2 0xe8c56f813f0b6e 0x7a45b64245863e 0x1d7c39b89310bea) (w 0x289c409880b0ce6 0xa1c4dc4b6b8d6e 0x1a3c34689f7135e 0x13242668b6b0cde)))) (q (q (q (w 0x4fc18f8245158e 0x2f4c1d18adf026a 0x29e436d8178848b 0x304c60d431f96c2) (w 0x1e3c3c28b7312d2 0x1dfc327841d150e 0x2f345f584690fe2 0x1b6e2d685b70746)) (q (w 0x288406a8b9311cd 0xb9c51348e7860a 0x9c44fb49af8d1e 0x16ec42c4ac78d1e) (w 0x1f1c45c81cc96db 0x5e438687110e3e 0x3e45c048b98276 0xb3c5664b738b0e))) (q (q (w 0x22e40bc80450e22 0x2db442c80458276 0x2b3636588d90746 0x2a825b6cb6102f1) (w 0x13ac5bc4b938746 0x1324266873f16f3 0x2afc1268ba91836 0x1c3c38989930f1a)) (q (w 0x1b2c4894bfb87c6 0x12145d44bfd8746 0x1d6c4988abf0be2 0x1cf417383230eae) (w 0x1ae40f7831f0fca 0x2b7c09f83e30bce 0x308e365886a9803 0x1cb2612cadf0276))))))) (q (q (q (q (q (q (w 0x93417389b5936a 0xc7c0f48c010e7a 0x4fc1f186b903de 0x28341e04c0195be) (w 0x9ac1618381049a 0x7a418f87631802 0x4fc1f186b903de 0x13342f7431f95be)) (q (w 0xf8c5b58bf10b0a 0x17be56f813f026a 0xb242f7866f158d 0x30945e98c21063e) (w 0x2e4c1f18b5905f2 0x1d8e36888c88bdf 0x11143c18b350839 0x1c5c4f58a6f16de))) (q (q (w 0x188c3ec87d10fae 0xf8c2f784670c42 0x1d8c5c98adf027e 0x2f7455985f488cf) (w 0x93a0ebc1d703b6 0x1e043778c1b03d2 0x1114264841d0efa 0x1c4c3c68abf1752)) (q (w 0x75c1cc832102f2 0x84c107821507c6 0x287c264876083b7 0xf8c0eb85850db6) (w 0x133407e8b748643 0x2ddc54c8b570992 0x1dbc264897c8bdf 0x1b6c1e48a1f0ed6)))) (q (q (q (w 0x2ddc2f785850642 0x2a1a190c3e303ae 0xc8455045ef957e 0x76c109820f042a) (w 0xc861f181d708ce 0x24c41e482410be9 0x1dec3c787870ee6 0x119c0ed832107a6)) (q (w 0x244a190c3e303ae 0x1f4436589690d6a 0x1894310862317fa 0xc8656683e30642) (w 0x1f0a1e9cbe715bd 0x2bfc06a44679706 0x288447380d50642 0x14ec3754321860a))) (q (q (w 0x25a456d462589ea 0x14ec28c46db9286 0x237c12246eb89ea 0x210437588cf10e6) (w 0x1764073857d0372 0x1e143e183c502f6 0x308c36d876b0e1a 0xbe45c98adf0276)) (q (w 0x2182122c0d50b52 0x9141e986db8742 0xf4e40986ba848b 0x1fb40bc87170c9e) (w 0x1074299877f0262 0x6e413847618816 0x2fbc2ec82c90d1e 0xf241e2817b0d6e))))) (q (q (q (q (w 0x1dcc38b89690f92 0x2a1c3c78785157e 0xf7450f84c90ec2 0x13d429d862510b2) (w 0x201c2d480d505f2 0x83c1098aa1008a 0x91410a8b9303b2 0xc1451085a901aa)) (q (w 0x24c431142458642 0x2a1c60d87870c4b 0x1b943c1841d1152 0x2af45b88be316de) (w 0x2fea3b0c3e303ae 0x75c3b0870f0c4a 0x1f4c543462587c6 0x11a420e8bd50afe))) (q (q (w 0x1d861f187830fd2 0x1b9c05180250e25 0x4fc3b086fb16de 0xe6456f8c21026a) (w 0x2d64312826904de 0x1cf2012c3e303ae 0xf8c0eb8bfb16da 0x28c1cc831e8147)) (q (w 0x1ae40f781e910ca 0x134426484cd004a 0x2d6450f8bd303ae 0xbe442c83e30ec6) (w 0xe8452d40258b52 0x1762012c0250147 0x15fc1e481d79336 0x13245b78b750ec2)))) (q (q (q (w 0x2f8c1f18a1f099a 0x76c109821503b2 0x15fc5e785f884df 0x1f1c1e485d90482) (w 0x1c3c38889310ede 0x287c264885504de 0x216443283e303b6 0x2f5c13841db8b52)) (q (w 0xb24120835f0b0e 0x7241e483c50bb2 0x24c438f876f0f8e 0x5e4387870d0e22) (w 0x83c0ed83a10276 0x16a417c802503b2 0xb241af8ba6804b 0xf241e285d90b5e))) (q (q (w 0x1c7c3b787c70392 0x2b7c3868711041e 0x218409d88b902f2 0x23f443d88c30db6) (w 0x9142d480d5004a 0x9651083050642 0x179c10a839b0c19 0x161426785de83b3)) (q (w 0x7840ee831283b7 0x5ec49285dc848b 0x14dc33f861884df 0x4a40958014860b) (w 0x107c2138c14863f 0xe6e36888688643 0x2e3a312caa101a9 0x11743f089070816)))))) (q (q (q (q (q (w 0x11403082430e02 0x206a121c3b10b76 0x2bfc12186b989ca 0x150c3688625116a) (w 0x354012839b0686 0x4c00783d48487 0x146c37583f10b2a 0x221c42489110252)) (q (w 0x189627a854312e2 0x1b6e3b589430649 0x25c237dc11707ad 0x21c22e476189ea) (w 0x2744204845a8ef7 0xc7e08b831e8efb 0x8da0abc3a302ad 0xae630c86150572))) (q (q (w 0x1dfe0988bb50bb9 0x1e0604384e508b9 0x1e1606a83431729 0x11742b584d70b9d) (w 0x107c312478f8a5e 0xc7c04f86eb0f1e 0x2ec11f85d302de 0xc7e2a1876109ea)) (q (w 0x1e3c37581291091 0xc7c2138533009e 0xc7e27a85430ba6 0x285c312c5eb0d09) (w 0x1e3c2d3842508f6 0x45c28d86eb07e2 0x27c3cd801105de 0x150c3b084f50ba6)))) (q (q (q (w 0x15d431247c7835e 0x173c30d830908f6 0x1e3c26b865d0dd6 0x14cc027805908ba) (w 0xc7c3e384270a5e 0x8fc2e9816f0da2 0x1b2c27a80bb0a86 0x11ee31585ea863f)) (q (w 0x11522f5c09f0ef9 0x135c312c45d005a 0x14cc29a84fb0b9e 0x17ae2f5800502ce) (w 0x24241d085bb0089 0x1dc16781d910c6 0x1152022c40b084a 0x11ac26b81d98812))) (q (q (w 0x14cc29a84fb0b9e 0x17ac001877d009e 0x5bc3658aff008a 0x2ec2a1823f0ba6) (w 0xd0c0128785063e 0x6c2022c24301aa 0x8541ca41b18746 0xc7e08b851a8487)) (q (w 0x14222f5c3a916e5 0x1e162ec862b932a 0x3542a180450d11 0x15bc3164025804a) (w 0x18b627e83d8808b 0xc523c7c0a90389 0x23ba3e3c1290706 0x9406a87c98da2))))) (q (q (q (q (w 0x16ec1d48b30804b 0x2d44341831881ab 0x110c25485dc8fa7 0xb1c60844a98992) (w 0x21565f083c89083 0x218e09d83a10649 0x1772439c40b0a5d 0x1e9c28344af895e)) (q (w 0x128c2ef487b8fae 0x4ec1d081cc8947 0xe7c10d83229153 0x129425086089173) (w 0xc5a257c4af119f 0x16e42ee48df83ca 0x239e11383348b73 0x18524bec5c90a5d))) (q (q (w 0x3f428749958ca2 0x209430b499b87d6 0x1402412c6af0c2a 0xfdc1034a1781c2) (w 0x296e26885dc9443 0x3240658027015d 0x2be26785da804f 0xc52543c3a30789)) (q (w 0x9ec1de4a998236 0x109457c43b98772 0x2ace0298434877b 0x288a4e9c05113a5) (w 0x19b42924abd8822 0x17644bf8524958f 0x2b3631785f092ff 0x2b6e0b089ef0a65)))) (q (q (q (w 0x25fa5a8c08b07b1 0x12e421a4b6b8b6a 0x15f44bf44358a62 0x664027819e96db) (w 0x28861fc8a2096df 0xfbe36c877707dd 0xc5c3bbcab7040d 0x2dd632086ac96e3)) (q (w 0x17fa5c7c4f70a39 0x185a5d3c6390402 0x17725d4c61504fa 0x25ec53b4bd38b6a) (w 0x17a42ff497b923a 0x2f7649f852497af 0x2f8e08c808f0329 0x2cb25f3c5e90bf9))) (q (q (w 0x13d42994b2d857a 0x1534510851e97e3 0xbac0b68ad09443 0x1f0c3368bdc82db) (w 0x14a25eec5dd148a 0x290c2ec4bfb8822 0x2ff62f48ba89487 0x1b9a600c28d1791)) (q (w 0x11a445f81370282 0x26343044c11953a 0x26343064c158a52 0x179c1f189e09847) (w 0x6d60da81c8984b 0x2fc2618c1251655 0xf8c2874c3382ca 0x30e62f385f2986f)))))))) (q (q (q (q (q (q (q (w 0x149a61dc4ef12fd 0x17a43424c3d8286 0x30166028750987f 0x310628b80350a31) (w 0x5d22f7c5ef0e25 0x3e42c38ae195c2 0x282e0488a0a9887 0xc6c18a82ef1175)) (q (w 0x311e07b8174988b 0x982624cc450a39 0xe841e44c4b841a 0x3e42c3850e989b) (w 0x16cc1d18958989f 0x25262d9894898a3 0x147a629c93f146d 0x185262ac12707f2))) (q (q (w 0x7f418d4c578842 0xa641024c598696 0x317604e819a98b7 0x116a62fc3f70a35) (w 0x16843564c61884a 0x76631281d898c7 0x1a22421c8430f69 0x1bd43ec4c6586a2)) (q (w 0x14c425c853298cf 0x31ae29d853098d3 0xe8409d8bb50bb1 0x1fdc3a582fe98db) (w 0x2ebe1708bae8fef 0x31be3b68993189d 0x31c628c84950a35 0x31ce3a787d50be9)))) (q (q (q (w 0xf2236dc6db0789 0x10944e84c75859e 0x31e655f844498ef 0x14c25d7c3b1175d) (w 0x14d263dc52f00b6 0x14ec63d442d885a 0x1c843ae4c7d89ea 0x4ec43183a10392)) (q (w 0x12d427d800e8e43 0x11744e885330a6a 0x218e02880590a86 0x14ca63fc4050c01) (w 0x190c1024c8180b2 0x320e323861a8c87 0x1f422289411879 0xb841d18324990b))) (q (q (w 0x32263af8a02990f 0x31924e3c215138d 0x1d141684c8b8ab2 0x13d429c8b9a991b) (w 0x323e08e89cc9737 0x117a648c4f50a7a 0x15c428c4c9389ae 0x19ec63d4c958af2)) (q (w 0xbbc27e80e4992f 0x146264cc15b021e 0x57c2164c9b89f2 0x327627c8c5e885b) (w 0x186a64fc5e90c01 0x1d7c1e94ca1884a 0x328e27e899e87a7 0x109415c88630c31))))) (q (q (q (q (w 0x260e4c186ba90c7 0x1baa652c5e910c5 0x144c18b4ca7823a 0x1d8e3b188c49953) (w 0x135c655c3f708a9 0x12d422b4cad883e 0x32be0af85350116 0x2712658c5b50bb1)) (q (w 0xcf24e2c1230a7a 0x13ec2984cb3872e 0x32de33f85fc996b 0x316e3008c5b0bf9) (w 0x138c22f4cb98cfe 0x32f611782609977 0x67264ec1111939 0x8bc19c4cbf8116))) (q (q (w 0x330e09183169983 0x1842662c46f0b9d 0x6e41e24cc78692 0x7f408783169993) (w 0x155404e819c9997 0x6a60d480e4999b 0xcfc18a4ccf89fe 0xcfc0fe8a3499a3)) (q (w 0x144e289860099a7 0x1e6266ac95b064d 0x238400780090026 0x14c4218862c91c3) (w 0xb4c131462d8a6a 0xdc1024cd78456 0x1834155822099b3 0xe1c57342218c12)))) (q (q (q (w 0x41c3734cdb8502 0x45c3744cdd81e6 0x256c1924cdf89f2 0x338649f89430286) (w 0xbde06d830905ed 0x25f2184c7fd05fd 0x16644d147fd89f6 0xe8c2d989f492fb)) (q (w 0x1d74526892c9347 0x258e4b1814f19c7 0x1eaa442c6d11109 0x263429447ab89d2) (w 0x2d22672c411167e 0x12b40ba4b4986da 0x1f42088936895b 0x33a6014826499cf))) (q (q (w 0x2cde03b82cf166d 0x6f606581bd018d 0x26ea675c5bb0bb1 0x14e43b049bb82ca) (w 0x33b61f185f48ec3 0x33be19f811f1181 0x33c60fd802904c1 0x25c2679c969125d)) (q (w 0x8cc5834cf58a9e 0x33de2dd8b80960f 0x26842924cf98b0e 0x33ee03b817a9343) (w 0xd5a67ec20115a5 0x14e462f4357847e 0x131c2ee4cff89ea 0x340e2f48bf49a03)))))) (q (q (q (q (q (w 0x1ad2560cac10c15 0x125c2024d05944a 0x2f1e1158bc69a0f 0x10ca5a3c4f9168d) (w 0x342e30b8d098976 0x2092686c3f70a39 0x1bd417e48258ca2 0x65404e855a9a1f)) (q (w 0x19ec28e4d118332 0x345604e81969a27 0x163a68bc3a90789 0x22144404d198906) (w 0x12843368a369103 0x56c651488597fe 0x28260308a089947 0x267a68dc0370809))) (q (q (w 0x191c5464d1d8a8a 0x5b61a1816c951b 0x3272635c4f518d5 0x15146514c9d8a9e) (w 0x200e2a488029947 0x1dd2460c33f1181 0x150c63b47758aaa 0x32b629c8cac98ef)) (q (w 0x1a6a665c34b1995 0x445a3469b8d26 0x233609188cc968f 0x2f72613c539184d) (w 0x11d42e84bdd8b66 0xbbc66545cd8b9a 0x2e3627c8b8c8ba3 0x332e22d80350ef9)))) (q (q (q (w 0x347e44c808d118d 0x34862bf858508d1 0x2e8a691c5e71481 0x1d4a5d1c88101ea) (w 0xa8c1ad80cf17be 0xc9c124830105fa 0x1d7c39b86f5147e 0xa8e440821505c2)) (q (w 0xa8c124828705f9 0x85417087370dea 0xabc4da82488547 0x1d4e5b4821517c2) (w 0x845ef80cf0dc9 0x250c18085f5064e 0x1cbc39689d51262 0x7b42f3876305c2))) (q (q (w 0xc02010c881042a 0xb8437a82a30032 0x12245ea42a38ec6 0xa8c3ec85f50be6) (w 0x1f8c010824b0492 0x179c10a87410dc6 0x18840f682e10ea6 0x19da010c88116d2)) (q (w 0x2f22279c69109e6 0x13ac5aa47538912 0x1a4427986770db2 0x122414480210ea6) (w 0x1f642fa85f3087a 0x188435887630546 0x92c020824916d2 0x22042f382150c1a))))) (q (q (q (q (w 0xa8e0f983008043 0x92a244ca390a0d 0xfba275c21700ce 0x24fc66a43ef9102) (w 0x254c61e44f39286 0x1a4624a8d1a8cef 0x29dc2858cdd1a41 0x4dc29346b19102)) (q (w 0xc023a9c41109e2 0x254c49649b598e6 0xd74191495382ea 0x10443044a3986b6) (w 0x50c0bb46098bce 0x2da6349868496ab 0x149254cc34b1531 0x8b41304be1826e))) (q (q (w 0x10442934c738112 0x1bee09586fa99ab 0x6620fac28503e9 0x330a692c15b021e) (w 0x23c23bbc1230eee 0x21aa478c5bb0b6a 0x2176478885d0b66 0x53c2e083b113e9)) (q (w 0x17c4146863290d7 0x3342146c6710bea 0x11c0aa48f185d6 0x2e320aac3250646) (w 0x2bda43fc11710fe 0x16f43594af7884a 0x1e0c20d4cd18d1a 0x24f6171893c8837)))) (q (q (q (w 0x5e2693c67f0a39 0x120c2ec4d29827a 0x22045444d2b8bba 0x2c0e4408b029513) (w 0x22f25afc88116bd 0x220436c48bd9102 0x644080008db3 0x28a236ec8810db9)) (q (w 0x22043734a299102 0x29e64408a788dcf 0x1d02372c8810dc9 0x22043a147419102) (w 0x1cf6440873c8e87 0x1bba371c8810dc5 0x220445f46ef9102 0x2efe4408bbe917f))) (q (q (w 0x26e23b2c8810ec9 0x220460d49b99102 0x9c644082709837 0x134a5cec8811739) (w 0x220408544d39102 0xfb644083ec8217 0x2d825f6c88117d9 0x22046084b619102)) (q (w 0xc2644083089823 0x23b2440c88119b9 0x20b266ec8350a7a 0x20b666e853b0aa2) (w 0x82a2fbc3e30bed 0x4644634cdd95ba 0xfe422d4d2d821a 0x16ec56c8a6a9a5f))))))) (q (q (q (q (q (q (w 0x34ac2344d318752 0x34d639d87ba9a67 0x10c3734d379a32 0x6cc07781c90396) (w 0x10c0e540ef8202 0x22040d280438392 0x1ee40778d1901e6 0x129423487390e3a)) (q (w 0x18842ec85dd1a56 0x1dc43e5876b0e3e 0x193c53c87ec81df 0x247451b84ab0826) (w 0x2f4416689b88203 0xf143b180ee8e73 0x27b435b868f1a62 0x3be2dd83a90d76))) (q (q (w 0x206a3f6c94f0671 0x31a698c8d709a2 0x18f414b86690986 0x3bc6158812852f) (w 0x89c19c40ef8752 0x30ae3568cdb0cfa 0x34e614c82910cd1 0x20437cc6d90df1)) (q (w 0x1d0438c8bba8103 0x2ad238cc6e514f2 0x16cc5c04bbb8a86 0x16ac2bf87849a77) (w 0x34fe2d986ba9a7b 0x208446380890339 0x50c4a94a0b9416 0x2400787c09a83)))) (q (q (q (w 0x11a247ac8f50026 0xe6460d4d438dce 0x110a6a2c3c50796 0x28fa6a3c4c9081a) (w 0x86c32583af1a0a 0x13f40b185309a0b 0x352e0f683009a93 0x3536131802b04b9)) (q (w 0x186c54ac1df1529 0x35461a08b2e9a9f 0x254a0a9c6dd02a5 0xcfc2384d53827a) (w 0x8c421886189aab 0x28162a28a049aaf 0x295a6acc2a70c9d 0xcec19b8a57844e))) (q (q (w 0x295c4474d5b868e 0xd045954a578676 0xed43614d5d823e 0x357e1ef8d428d87) (w 0xfe4090854f0a3d 0x358e095851c9ac3 0x10ca6b2c6731481 0x7b41274d6780a6)) (q (w 0x185c02e86149ad3 0x35b60b083389ad7 0x6760ce80d7033d 0x2b526b7c215147d) (w 0x50c2944ad5842a 0x106e373841a9ae3 0x293e19e840b149d 0x17f26b9cba911e9))))) (q (q (q (q (w 0x65266cc5ff19b2 0x5242924d758232 0x16cc0a181b09aef 0x16cc62885288363) (w 0x46408683d69af3 0x1dda6bdc1cf032e 0x14723bbc2eb0682 0xa3c2f94b1b9636)) (q (w 0x3fc6a9428b8516 0xddc1bd87428be7 0x25a4497891c9afb 0x26422e4d7f927e) (w 0x308603e8c209b03 0x36026c1c64b0e79 0xf8c6914d818a8a 0x1c2636e87089b0b))) (q (q (w 0x24d203fc6f900fd 0x1f412746f9827a 0x14cc55981969b0f 0x320602e8c809567) (w 0x2cd652a85a51669 0x1aea6c4c1230629 0xe8c628895b10da 0x24426c5c5b30286)) (q (w 0x1b9439449118da2 0x181c5134d8d8442 0x16cc6288d7912b6 0x181e0a183a31b16) (w 0x145c28d811d0b4d 0x75e0eb83ca944f 0xbf2436c95b10d9 0xf8c2854d8f83da)))) (q (q (q (w 0x35c62d98d709b23 0xc8a6c9c13502e9 0xf8c5ae4d9585ce 0x16f42914d9781fe) (w 0x306a6ccc41109de 0xb241274d9b8dca 0xfac2fa4d9d83d2 0x121c2ef4d9f83de)) (q (w 0x177a6d0c4cd0892 0x368e26683e10916 0x1cc03486dd0e8d 0x24444864da585a2) (w 0x24461ce8c12921b 0x29e26d3c0710dc9 0x1b9a109c73d0426 0x177a6d4c1370282))) (q (q (w 0x1bbc3934dab8b0a 0x1d02111c2231b5b 0x28ea6d7c3a7073a 0x8341944a3b824e) (w 0x36ce335860a9b63 0x209a6bac0911ae9 0x36d62da814f12b6 0x182a0a8c15114f1)) (q (w 0x66a305c2a9055e 0x43854db78242 0x132c4dc415582aa 0xf8c4c8470b9082) (w 0x36e60838a789323 0x122e1f4848b0a0d 0x163639d87bb0b19 0x5e239dc11301c9)))))) (q (q (q (q (q (w 0x8923ddc14100ce 0x36ee125824f0542 0x92a6decda91a41 0x1a2c3594dbf8096) (w 0xb2439e4dc18d5a 0x92c0fa824c9b87 0x7421e83ee83eb 0xaa615483c2887b)) (q (w 0x17726e2c37d0605 0x7c41814dc78942 0x306c1e04dc986f6 0x372e045879a8783) (w 0x373608d834110ad 0x34826e7c3410671 0x24345994dd18dce 0x374e11a86189667))) (q (q (w 0x22d200fc019003d 0x36ea6eac8370682 0xb1439e4dd78e4e 0x79c1bd8302858b) (w 0xeb634783ac83cf 0x12ac6ecc68d08d1 0x18ca6edc6bb0d6e 0x7b43f78303051e)) (q (w 0x37765e885dc851f 0x377e347835b0d6d 0x180a162c2cb0589 0x1fc12542cb8c6a) (w 0x29e439e82c50542 0x1d8c5af82490ec6 0x11a4395822480ff 0x23ea162c40d0822)))) (q (q (q (w 0x1046df472b90ba 0x11c01e824a9b7f 0xf0a293cdbf0a4e 0x77c19a43c386f6) (w 0x194430b4dbf83c2 0x104c03584448ca3 0x378e0ae879a9bc3 0xa026f2c6410409)) (q (w 0x243405a4281921a 0x1f3648687cc816b 0xe0a1c3c90d070d 0x24344b34383921a) (w 0xed648683b492cf 0x2cf2516c90d1459 0x24344474b3d921a 0x264868008911f))) (q (q (w 0x4a007c90d001d 0x24345d54013921a 0x1f1e48687c69757 0x218a190c90d0641) (w 0x24346524863921a 0x336e4868cda994b 0x30aa6adc90d1ab5 0x24343614c2b921a)) (q (w 0x353e4868d4e8d87 0x295a54ac90d1529 0x33c0a9490d921a 0xe7c3a040cf8ec6) (w 0x1b0e59686c294af 0x29da6f3c0130f35 0x27465d4de99326 0x37ae31c85fe9977))))) (q (q (q (q (w 0x77418b4ded83f2 0x18e43014def83c2 0x3c6f34df183f2 0x155468a4de78012) (w 0xddc1bd87409a2b 0x32ee2aa8cba9be7 0x1b0a6fac5e70be9 0x37bc55b8a2d0d26)) (q (w 0x98a361c2eb11e2 0x7f464f4df785ba 0xe0c1da88e69bf3 0x373a473c8f10712) (w 0x15540cd4dcf845a 0x294c4524dfb813a 0x37f609e817494a7 0xa024e4c15d1391))) (q (q (w 0x311a6ffc2d305b2 0xe944dc4c47827a 0x38060fe8d54874b 0x20da486c3b51219) (w 0x1ef2701c869027a 0x207640e8113024a 0x22d265dc3dd1975 0x7c417e4de39bc6)) (q (w 0x13c12d41f186f6 0xa1614283ca9c0b 0x20f2703c2eb1981 0x11a2704ccc10d02) (w 0x2dfc6958da90942 0xf3c2d980fd0bba 0x382e6ff82629b53 0x357a706c62f0bf1)))) (q (q (q (w 0x3f437343e587ca 0xad412d4d5f81da 0x8c41304e0f945a 0x384e157864e9c23) (w 0x24c44c985e70915 0x385633586b68917 0x330422882f11c15 0x148a705c22f1c12)) (q (w 0x330443e4b05960a 0x104458241e183c2 0x7460e88d1490fb 0x220a438c2eb10e1) (w 0x21be0ee886f152e 0x2c1666a898d167d 0x219a66acd0b0c31 0x3e441a4d0b8dae))) (q (q (w 0x17046854d15908e 0x342e2e085b310be 0x385e428885710d1 0x239e17588e7122d) (w 0x1b344554e198dae 0x21bc70c88af1c37 0xcd41db872a9c33 0xbac18a8383044e)) (q (w 0x38761ee84588e57 0x148470c872b14a5 0xa4c1da472b90de 0x245212dc33504b6) (w 0x386607389170d86 0x1b3434280e10f39 0x5b4117836908f6 0x1e2c438839315a2)))))))))) (q (q (q (q (w 0xbac55b831519a6 0x38643698a9703f6 0x16d44334e1981ce 0x20e2710c8f71c3f) (w 0x2d0c4b6884b01f2 0x1b2c425c0e7063a 0x38647108a9703f6 0x294a70cc5a901ce)) (q (w 0x1cac70c88af1c36 0x2452395c0e71a16 0x342e0738a5390ae 0x66a677ccef1041) (w 0x21f403081950bc2 0x24146fd88d507c6 0x23fc2748cef1c0e 0xea46ed45e199a6))) (q (q (w 0x122c4b480cf0dce 0x1f143e18a5d0092 0x23dc4a4858712fe 0x33bc70389050bc2) (w 0x345407c810301e2 0x231447f8d0b108e 0x334c395831d09d2 0x32c447c45e181ce)) (q (w 0x17d42828b4f0aa6 0x1adc70b89010cd6 0xe0c1138335072e 0xc54669886f10ae) (w 0x39c54b81e505d6 0x564369879a9a17 0x2d3c2fa4ddb82ba 0x19ac3688e199202)))) (q (q (q (w 0x207c07c883a9c37 0x154c6ed8e1b0de6 0x2a5c0fd81e519a6 0x1f0c52688111a16) (w 0x24b43d68931127e 0x39c3578b430262 0x21244a488f88aa7 0x204468585530da2)) (q (w 0x24fc52689310f86 0x2d0c098892d0f5a 0x1abc39580e70bc2 0x24b46d485228aa7) (w 0x17862748a4d0f96 0x154c395c6a31155 0xcd41db89188aa7 0x215c18a8383044e))) (q (q (w 0x2adc486483b85d6 0x34544108b3c9a17 0xbac55b88c1122e 0x3841ec48c181ce) (w 0x8bc6d4c47b0d0a 0x2cf41da816d066a 0x2adc0fd884b0d36 0x334c41d88c1152e)) (w 0x425c0e705d6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,1333088032240345093),(16,59488956659663841706005026728650768388),(18,8412530502476195242009),(19,515044718053547161499015979150),(33,10551960982613777399815),(34,1144052860663341242),(63,3300654586221377625692393813007578311145078788),(64,178283314408939000453610389508),(81,247718872306884616),(87,12986944728738600427537),(90,4422080338314117699579800034803847),(97,7047444454062500708488),(103,16321605477540953281576964),(106,572017632325533727),(119,572010483016966175),(128,3813600310836138461948333715317828014259191812),(133,207993875794555023565875363844),(168,119989097627488584571437060),(169,163424406791147737239764647940),(170,421964425521710937570674693505602948218884),(171,1860056471401062422),(181,117659959230615),(182,1121500773102297223),(206,7969822190145161552008),(212,66196437058138960729112723),(216,4685909891718528237593),(218,708130115659372115451963482134),(222,62870636581021727692275848),(232,68009493705635181274251412),(235,436900847075950640),(236,68916741666351189388239046),(237,1585320400853245969),(240,6789226070776596316262),(243,1387137825308483604),(248,1387164214124494893),(250,732948758531360015135107252228),(258,810742502202318980),(259,1026915284316102788),(260,1026919682362613892),(261,1026919682631049348),(265,17613609726801645310645872814238875652),(272,886453927976544622506294968326),(273,262474118076930293647676858374),(274,10847144912193109417990),(283,819750800968704134),(284,1035927981531660455),(285,1035923583082487942),(286,1035927981531652230),(289,3800308532600855928854),(290,103366442524835),(297,833265998501306502),(301,42372976196676532995588376372647837832),(311,3579091732646768836616),(312,32038784983802034472189980),(318,1121523314164293729),(320,102266259734690),(322,175925887344677),(325,1603336999258267693),(326,13430833022658805334084),(327,901327954361351796875558461460),(331,626460531658767154985043107976),(337,11363649242107861958661),(340,1441184869329002535),(348,8523413684433464918150),(354,144294679154188313281223648958407906746374),(357,139103590449316),(379,837771247731761301),(386,8523395679381877997718),(388,51177427936563469212387987540404125700),(399,7969952822025031950483),(400,65894390187793823386845316),(408,279256165802983460),(427,1116994424628510761),(439,124258908332187),(440,136903694672025),(449,851279847053607069),(451,1139514621251829917),(456,138551150149788),(458,279253416688271382),(461,2039838),(466,2150158270771006118244577152696351),(470,1720444882952609823),(474,1148522920622260386),(476,17047216310),(478,8523368657784315240595),(480,122113314174700370147098665),(481,1441185969176182829),(489,1400689310483333182),(490,887298196832829572),(491,896305396087570564),(492,950348591616016516),(493,124804368744580),(498,2150158272886700121074969509773318),(502,25390246441303524251942918),(503,247610980104290664207699984388),(514,954875284611965060),(515,1026932878649892996),(516,1026937276964839556),(525,252563344724350999821138575364),(526,12027736550504854511622),(534,8191327264457945718919),(537,963883583378350214),(538,569517707998579934010404946054),(539,1035945575865442438),(542,247610980067397176060280905734),(561,1513259508011958288),(563,1589840494832894014),(564,15053020595190753755202),(566,923326993851793540),(568,846777897297813668),(569,932334193106534532),(571,3579082729298824781846),(572,986377388634980484),(573,15436906723),(574,119860593524899),(578,200118431785009),(580,27808430166968156451012616),(581,15385048483766427336781),(582,126034501605920164077404172),(593,193520556802127),(596,12987985061900918005828),(598,279256163923705876),(599,13209454080476299665487),(617,17614157431096058850378155918396276740),(629,10920936384940078211079),(630,1139547059999326365),(633,15237433991081509568534),(640,981902380739747986),(646,7748722306208515335563014614532116),(649,8449626718586067517589),(659,103374078441400680801665031),(681,3732416504208087636329107135299605),(683,136904298635417),(692,1531274456948449348),(701,9224371956933029240979),(710,262472305979671133941301526556),(722,2941225),(727,1585320401255964703),(732,1585320400517718047),(741,9408812373322977894601),(742,139653010940118),(744,1031423831812808851),(752,8701468188776658409987367395074069),(757,38386973864499872247554073),(759,10367398970685036765209),(761,3468379745757778141209),(763,107598382897339361951031332),(771,38387896242242555199545369),(772,13208364209366677250121),(773,1612345298024652847),(776,136903493353625),(785,195720251220036),(786,972891882211819653),(787,1135037413527748780),(788,1139542110049312935),(789,1589821251701587988),(790,69823657410009289765077124),(792,200118431940652),(793,200118431744044),(801,71637304344289428509073540),(802,968391031027835033),(807,1648378493358686254),(808,140203236540582),(812,1144045712428351662),(827,10367462027677024051225),(840,995412079304810661),(845,9408969982265559056532),(847,1013428127551529110),(849,16711581748),(856,3791270980257251462960290220463081835398078470),(860,138552492498960),(862,1040453574143418569),(865,631425892784817697169792639124),(876,1751936540138848260),(877,279256165937201174),(878,1769950938648330244),(879,136902688039065),(880,1720506457818873950),(881,1751958533056086060),(882,1823994134176776196),(883,1842008532686258180),(884,7748447747163028619411),(885,1121517267924459668),(886,226501073223688),(887,1769972931565568044),(888,136901614051380),(889,1720444884831887391),(890,3547445),(891,1134992874514653269),(892,3468379737509964488712),(893,7859209291242790887558),(895,67962582286406772106685809587392741382),(896,8523368657784785150088),(897,3350799),(899,176473294143496),(900,212945635140021792123253735428),(901,435579043897361968613270922093486078681105),(904,3449113),(906,3514649),(907,3547417),(908,214020291254243630300654520572190951052600703864324100),(910,3350811),(911,3383583),(912,3468235611326772363289),(913,3547423),(917,1474612),(920,2892073),(921,136903493230745),(923,3547433),(924,17614096561584327188257083268694155310),(925,63475284052849770200481939),(926,1783483730447679532),(927,14942340130748496445506),(928,1819512527466643500),(929,1842030525603495980),(932,11252991316006586122306),(934,136903627563161),(937,12618036865012607426579),(938,2924855),(940,136903694655641),(943,3547447),(944,968391031363379333),(945,67),(946,63473212927221098099327446318045315116),(948,756685010740740136),(953,3547457),(954,1040455222470844551),(955,68916630855267512113897604),(956,2150183033198643116711202311913476),(957,7969930299079226695815),(958,68916741666347340694356100),(959,45641635600347819841929271),(960,972888033719361671),(962,3579091739247865643028),(964,136354073288905),(965,76169374120719644240347284),(966,3481897),(967,66498484090639526938181777),(968,1261054626988498963),(969,2576140874392781259207890914787391),(970,2287643984011888607252),(971,3318109),(972,954843394345042004),(973,138548264091780),(974,1143994578694602878),(977,1878051627853185044),(979,3514709),(981,31133566489239492302766102),(983,3449175),(985,1771072098453726330888),(987,963850593599782998),(989,1261055727171215367),(990,684627416702812184),(992,1008886589873487968),(995,64382089111547529435299997),(996,16711860310),(997,3514721),(998,8523251547150365327510),(1001,68916557090809215412502669),(1002,3481957),(1005,65289410679057909577621637),(1006,3449191),(1007,3481959),(1014,8781690611767021191318),(1015,107605761626495690282967060),(1018,13134568224770857803817),(1019,36875853429412795251048468),(1020,15385039458423552778281),(1021,138548934582325),(1022,1148538315999994054),(1023,125909249663177),(1024,8449581680390435315848),(1025,1031448024021803144),(1026,136354073264332),(1027,16711843924),(1028,7268841412844082880644),(1034,756683907134595081),(1038,6678405983748827086872),(1040,1116993323170717828),(1042,140204444541154),(1043,1396163716932059167),(1046,119311306506264),(1053,455617249491749862538482974846),(1054,1040455772025577641),(1056,175925014814737),(1057,1544768760739938326),(1061,455617249491749862536402083861),(1062,80273342496798),(1066,13209309965288424849455),(1067,9334881264245931221140),(1070,139652338819167),(1073,75264155684704446714396840),(1077,14094852773211485429791),(1078,115767265224433358701256726),(1079,100616253898804),(1080,76169115861799011873947796),(1081,999917878962176071),(1082,5111734264969496157248869949997204),(1085,1607835650211070020),(1086,31133308234820811101863944),(1087,65289853472986468395065491),(1088,15089819494550180372486),(1090,945892588104301574292467490895),(1095,77075810226508334890238102),(1105,125909249663140),(1108,10551960978765486694414),(1115,139650191056927),(1116,1396172513025081391),(1117,108312969494662),(1118,59152694578462176571797440854736879652),(1119,983027757818548728225922727940),(1123,136349240836228),(1125,522466313918402277334697787524),(1126,544758907138954726934582444164),(1127,1612345298024800335),(1128,1261037034399662085),(1135,828761849185075237),(1136,981901280825409620),(1139,5030493198955106015001456801906814),(1141,981902380337037398),(1144,846777347407683732),(1146,1008926177124515936),(1158,77075810226505036154028182),(1160,210015244632123),(1165,175925887426591),(1166,12618036868861838114889),(1167,12618036870511105556559),(1168,76473782579684614330622005),(1169,240188175608655739887695306760),(1170,2892057),(1171,3579091739243838603272),(1172,855785096552554646),(1173,10920927384338228887560),(1174,1540282755446382614),(1175,1720444882952806462),(1176,3416421),(1177,1265563178176659478),(1178,3468379737509561810952),(1179,3579060201952221798408),(1180,108313439240333),(1181,12618009843414641926169),(1182,11363577188362718978073),(1183,3383639),(1184,2810185),(1185,3383607),(1186,2547993),(1187,2287643992258225815572),(1188,12987079838376353505309),(1189,7564052382712138514580),(1190,2629913),(1191,130857387319462),(1192,1261055728110739476),(1193,3468379745755899019284),(1194,1265563178176757782),(1195,2941239),(1196,12655038443398636167190),(1197,1540282755446104086),(1198,972895731307806868),(1199,1130524467246309524),(1200,1396149973036736534),(1201,28412966877252667945951263),(1202,1531274456680013844),(1203,105015844151461),(1204,3383679),(1205,4685864854623212724255),(1206,9371635123209427206198),(1207,7969952822025367224453),(1208,7969952822025367494789),(1209,1387154318519672857),(1210,119307279958088),(1211,119302649348120),(1212,8117540287063797440665),(1213,255046176938135870873455444041),(1214,8302007727800893153481),(1215,3579091739247999860758),(1216,3137889),(1217,4685968444013859700798),(1218,1544781406935744532),(1219,28412966877263664068984852),(1220,101715093651496),(1221,64987179143083960426365063),(1222,2941271),(1223,2548021),(1224,13134536690778379984932),(1225,3416405),(1226,140203236540614),(1227,139103590695108),(1228,1040455773166575782),(1229,12544240884268098854917),(1230,3579091732649252192304),(1231,8523368657784919367830),(1232,115465033918161135642271766),(1233,115465033918153988346667030),(1234,8191327264457543041159),(1235,1720444884831944759),(1236,2810177),(1237,29058646064),(1238,2629943),(1239,4685896367176019271718),(1240,621503028255454755554388623508),(1241,8117540287063462060180),(1242,30528992813381748808515604),(1243,1116976830227316788),(1244,262470492037476332793191841836),(1245,7932928714643804070023),(1246,846777897163399315),(1247,959370087072440467),(1248,27917795388),(1249,7933005284632488460420),(1250,990910129817165977),(1251,38387195238940657773371433),(1252,7010591510957722378375),(1253,193528878342238),(1254,9335025395928627650708),(1255,136903627808952),(1256,972890232944377992),(1257,127008760733831),(1258,3416373),(1259,101716168220726),(1260,2213848007114865426452),(1261,1535756613347213332),(1262,25692699239112873404039188),(1263,119307279974472),(1264,30528992889958886600376340),(1265,3579082728199984545812),(1266,1121499673590669445),(1267,16711745608),(1268,3137857),(1269,3383655),(1270,1720444883154198590),(1271,950360688727212182),(1272,1531270607113969684),(1273,138544975437911),(1274,115465033918152339079282710),(1275,571990141716283430),(1276,1017935026519163058),(1277,188572754493520),(1278,7969952819276588228756),(1279,16711352344),(1280,3579091736498750930966),(1281,1396185707164614694),(1282,64987179116064012466552977),(1283,27649359932),(1284,7969822186296668495881),(1285,5030572427419925521217902966153362),(1286,2629929),(1287,1031448573777617060),(1288,1017933926403367090),(1289,972890232944361608),(1290,972894631259349128),(1291,981902380739747991),(1292,180871340670984),(1293,3137879),(1294,175930383663135),(1295,3579091732649990455304),(1296,616560638343416474999018791060),(1297,3579091732649990471688),(1298,3137847),(1299,5111721883152247919017177722159257),(1300,262468981064678267941168398340),(1301,1261146439967514644),(1302,1139514621721690274),(1303,3449129),(1304,1017928977325973682),(1305,138550679625751),(1306,828762948898160788),(1307,12618144956902162448454),(1308,1396149423549374502),(1309,8449599696438547423365),(1310,175930383720496),(1311,1396149973036736550),(1312,13134536697924198768681),(1313,4686022487209388245054),(1314,572024229395562527),(1315,9187509997278986576008),(1316,26297162157928486757777430),(1317,1126024165750956215),(1318,3514711),(1319,846811137941312940441556729943),(1320,226505905651804),(1321,9150413823508835704980),(1322,10920927384338698674214),(1323,14905446627756328017964),(1324,9334881264245931221125),(1325,1585320401457192977),(1326,3579091739247999860806),(1327,1396185707164639270),(1328,4685720713594532995080),(1329,1387199398496583700),(1330,23689936956),(1331,436900847075967036),(1332,3579091735399373381661),(1333,279256165802983444),(1334,9297595910146922586120),(1335,3514697),(1336,69823731201487537983512728),(1337,945894393560854486646461612094),(1338,153941761531912),(1339,12544240884268099321929),(1340,1787965337157812228),(1341,38386973855493776128655380),(1342,1261048030589820948),(1343,4685909894469455069254),(1344,1261030437330010129),(1345,1017933926738911410),(1346,15975263202941212065817),(1347,175930383761463),(1348,945824577910286286126261583916),(1349,153941761531924),(1350,129754184147025),(1351,1720444882952609847),(1352,117658684162199),(1353,103367843513964111937658905),(1354,1040433780048076967),(1355,1121496924677243028),(1356,6936791021115223023769),(1357,136901278285876),(1358,14610298737421724516418),(1359,136904499511396),(1360,2039934),(1361,136903493492920),(1362,153940822007828),(1363,138542156292119),(1364,3394583760612538630164),(1365,3579051200253008257044),(1366,139103590695076),(1367,2531609),(1368,15384967400829044949012),(1369,38219686411668413205998678092641648788),(1370,136903694672041),(1371,828761849185280148),(1372,11363577184513824161817),(1373,4685855830930679390233),(1374,31133418946813199999639560),(1375,3481929),(1376,38387453520385336395939878),(1377,71333560125763489279221905),(1378,1860056471401062438),(1379,1540298698834763798),(1380,66497856775238581375606917),(1381,1121499673590669476),(1382,1603411766250586180),(1383,3579082725447514095624),(1384,1121500773102297238),(1385,1139536614974136484),(1386,93695551328666361425813529),(1387,176473294159892),(1388,1720444882952634419),(1389,65289927250955564112724121),(1390,17047216301),(1391,2287643984011888607240),(1392,3394583752915957235732),(1393,279249566853939220),(1394,12544222866021097775172),(1395,1139540462862303419),(1396,12618144956902162473030),(1397,1955580071587468181512),(1398,1261048029516038149),(1399,127008962560166),(1400,117657945956485),(1401,1031448573777313925),(1402,1135012122142802076),(1403,8523409192380991725769),(1404,972895730301067411),(1405,1117010917370028164),(1406,3468402264857574031380),(1407,16711975012),(1408,896317493198864519),(1409,314470321470415540720478142508),(1410,31133566489237843035340822),(1411,1071983720276615343),(1412,65288783476258500376731781),(1413,2924825),(1414,1040455769877504071),(1415,139654889914463),(1416,828762948695810071),(1417,6936804533563037032601),(1418,8523251547150365376687),(1419,74961370746404434629689413),(1420,1724930340168572950),(1421,881479806750528373025441333284),(1422,7969952822025031950489),(1423,1022420481855627428),(1424,1022418282630906004),(1425,136903627710648),(1426,8302021240249378193558),(1427,8523224525002509566087),(1428,139650796069038),(1429,8449437547608159715461),(1430,1076461478293684399),(1431,828762948898250902),(1432,572017632124321840),(1433,626473526762809314453939830934),(1434,33249260523574189116170278),(1435,279245718563225617),(1436,8523368653936024158343),(1437,1017928977191755954),(1438,77075810226509984157679766),(1439,13208332683068834390054),(1440,4686022481711024300054),(1441,9371774752393350267028),(1442,136349105922089),(1443,65289853477490068022427795),(1444,8338788611661828890771),(1445,130857387729094),(1446,7969952822021810364549),(1447,1135032463845400645),(1448,63778253305456582278062212),(1449,68916741670855888258367620),(1450,10330568524683177787400),(1451,3394583752915957219336),(1452,3579051193653321211912),(1453,1032498819066746063026261762116),(1454,15384967400829514850324),(1455,2150190453584585897409895756611588),(1456,14647012062339038109700),(1457,1139540462862303411),(1458,767607451451952784539962777622),(1459,1261023840260128773),(1460,1148557008368713906),(1461,3579082729299630088214),(1462,8153897781426362400790),(1463,7969822190145161560199),(1464,68915560935102388437680260),(1465,38386973864499874327928857),(1466,9335178527112722612397),(1467,572010485097603134),(1468,1531277205727518788),(1469,1396149973036507155),(1470,1585336894333083677),(1471,1585336894333083733),(1472,38386973864503724162400276),(1473,1860056472475123774),(1474,16643514423),(1475,16644038719),(1476,136347965464671),(1477,887303695062114436),(1478,8412688192242479177875),(1479,990912328840544404),(1480,14093884489946423025695),(1481,16710623287),(1482,16711598134),(1483,139654888955999),(1484,9335025395928627847325),(1485,1139528917520589001),(1486,119996218156275477900419097),(1487,8117540287063797440645),(1488,572010484359102495),(1489,14942159953224739758086),(1490,14094708658021262041135),(1491,125909249466541),(1492,1121527164602957921),(1493,564566552341255224669725327508),(1494,1261048030589820950),(1495,11437553313092724842521),(1496,14130629332913430413334),(1497,75264044833085625088704680),(1498,13023973324872827199510),(1499,4624934147632914851794182187778205),(1500,990910129817329812),(1501,1121514518205620393),(1502,1720444884831576111),(1503,6896281739058667973788143892611076),(1504,1720444882952527919),(1505,4462662491399139192998255449546760),(1506,74960337607122626161082516),(1507,127006881996969),(1508,4021795574921199894572),(1509,4021795576570601553969),(1510,122408425186410819356295234),(1511,4021809092317285990449),(1512,262470492148165809933201719312),(1513,1585320400987488287),(1514,200118431744049),(1515,129757876101284),(1516,1135025315879510148),(1517,11437229051170506792998),(1518,4685909891720205819926),(1519,1612345298024325127),(1520,12617996332616565071891),(1521,55616491367525793297211525),(1522,1603340847884836932),(1523,129757876101316),(1524,980480551227314684194674253890),(1525,119688342092277903713206338),(1526,4021732513529488326700),(1527,210015244607582),(1528,972895731307823254),(1529,1603340847750348851),(1530,1071983720075550921),(1531,1612345298225651719),(1532,990910129817288852),(1533,12618036868861838041110),(1534,1121527164602982497),(1535,14094897809210108289103),(1536,4021795574921199894565),(1537,1040449725718405270),(1538,169876224393236),(1539,9298118379386046660742),(1540,140203236311206),(1541,14094897809208564785231),(1542,8117535783463230546077),(1543,1783486482179801134),(1544,465523892125557326400555437718122614956036),(1545,1720444884026376251),(1546,33249260510085932839911446),(1547,1837529677708247086),(1548,194065480204296),(1549,1819512527466668073),(1550,127008761110703),(1551,572024229194088508),(1552,2693503884329522348057),(1553,1544791303614152742),(1554,31133566480230643780583444),(1555,9408956488511255027847),(1556,7969961829224622252167),(1557,344404972012461013918664546596960299360406),(1558,2089208),(1559,4686022485557973049373),(1560,8449437547608159789189),(1561,7969961830873688367239),(1562,1945624866200469566),(1563,12544240884268099248148),(1564,1603340847884836900),(1565,3579091739248268337174),(1566,12617964804669589348377),(1567,1126026915805282482),(1568,990910679573217413),(1569,3579051193653321211926),(1570,7268863942938726662278),(1571,10330568523584068886553),(1572,544758000333941088814342766726),(1573,828755251175686183),(1574,175925551824927),(1575,12544222866020157857817),(1576,12655038445049581330454),(1577,15237582615368918777926),(1578,8117540287063193264261),(1579,1071983720075485385),(1580,8449455562006065258644),(1581,8449626707038980866180),(1582,65289410679062857111486612),(1583,8449581680390569533588),(1584,8523368657784315347080),(1585,9335178530960543547549),(1586,136903694557337),(1587,2924853),(1588,972895731106570390),(1589,1121518367436087446),(1590,38386973864503722148880409),(1591,11843246591219194896409),(1592,972894631594926228),(1593,6789226070776663449735),(1594,175926021529617),(1595,9187518998432538239112),(1596,1914069978505052168),(1597,999917878962176135),(1598,1121518367436087431),(1599,69219342056134121580953732),(1600,972895731106242695),(1601,127006881923183),(1602,215426352508498191853126230041),(1603,1396185707164639254),(1604,1950128461331185702),(1605,136902687924377),(1606,14314894102872073764880),(1607,9335025395928627650713),(1608,1139528917520195737),(1609,972891332455989384),(1610,986407079945396372),(1611,1130525566757953671),(1612,968373436022988947),(1613,990910679572709523),(1614,1031441426146336915),(1615,127008962543780),(1616,1071983719337238694),(1617,1040449724912705683),(1618,75264155698215245596508328),(1619,9187469458837173674137),(1620,65592084914379326806704292),(1621,8449581680390435315910),(1622,1031442526463713481),(1623,534855084371945943980223701127),(1624,1585320401323089951),(1625,824256599484973119),(1626,999919528296767638),(1627,129757741736132),(1628,8449559153044570308740),(1629,1013420428419604549),(1630,8523224525001905701000),(1631,65289410679057909309161607),(1632,8523224525002509721750),(1633,7859141737249454194841),(1634,1144037465621381325),(1635,136903493345433),(1636,1441203012210237461),(1637,68916741666347340694462600),(1638,68009493773195773224362134),(1639,8080475631340185878675),(1640,1720444884026613847),(1641,1031424932129874068),(1642,8523413693230765883526),(1643,1040432680737775752),(1644,8707894651362471149736),(1645,76473265944715673285705885),(1646,9371972915174934093956),(1647,959366236768223379),(1648,15237433991081979469849),(1649,1400671166997897238),(1650,31133566520765789206003734),(1651,31133418915280303409061913),(1652,6789194545579271823493),(1653,1585336894333091871),(1654,13134536697925339783204),(1655,9150409318808891367575),(1656,6789217063577542893701),(1657,1860056471401291838),(1658,7859258841835083341957),(1659,38386973855492675073204244),(1660,38386973823954831217500180),(1661,1261030437329993745),(1662,1139536614974202029),(1663,1031442526463664276),(1664,193528073035870),(1665,1071983720276877513),(1666,4686022490505305563183),(1667,1067469673342738564),(1668,1076477972109123718),(1669,5172470066180667748505332833501332),(1670,8449599694789079015572),(1671,1950091627557437476),(1672,41210611658986026705938331489403060372),(1673,1130524467044843668),(1674,1116978479696093205),(1675,175930383761439),(1676,12839352759550854438940),(1677,954875284611965093),(1678,8523364151435908554902),(1679,9150490364358582894632),(1680,123314344747336099095494722),(1681,13134545706772720951337),(1682,65289927187903518518485139),(1683,1022438075987951764),(1684,1261055726500126728),(1685,193520556818509),(1686,1116979029519540358),(1687,7969952817077363474565),(1688,1135017066924613713),(1689,1010265461440143036158426333250),(1690,12876304794493026664514),(1691,2150165702038314504837535380291612),(1692,130855843766437),(1693,38386973855493776128589844),(1694,3579078225700204462100),(1695,14093884489946423287870),(1696,3468379745757912309780),(1697,262470492037476332790507159556),(1698,14906410421716219519017),(1699,12101501009351378804804),(1700,999917878961954963),(1701,11363649242107862130708),(1702,828759099802173573),(1703,8781690619463803961513),(1704,824258249356419222),(1705,3468379745756301697044),(1706,846777347407683748),(1707,1040455773166313607),(1708,1648378493358686257),(1709,75262642858011976906588310),(1710,8449433044008532385925),(1711,15089819494548301324294),(1712,990909029500002437),(1713,8117526774614708363397),(1714,13134536681430517702697),(1715,963883583378350217),(1716,10920927384338698674184),(1717,130857387704455),(1718,7932928714643804045465),(1719,11437445230550093045801),(1720,103367843486942513972305945),(1721,616566079173800146065191190732),(1722,55616823422432118175875205),(1723,12617996332616565317651),(1724,4685909891719534927894),(1725,4381493223491685054086858595696774),(1726,1842030525804879918),(1727,124826276812127629019258942),(1728,7933036810931807658129),(1729,119688342114800850189107244),(1730,107598198429891477224464425),(1731,10920801280799883427865),(1732,7859159753297432559769),(1733,4685968444013389733913),(1734,59485042142221567771490256506192969732),(1735,11363649245956354228265),(1736,12544240880419607224340),(1737,1261038133911388179),(1738,1396149973305188390),(1739,126034243319974085320417305),(1740,12618144960200965808201),(1741,262463237744567271133242507268),(1742,1333121018059104264),(1743,13134536697925339521029),(1744,12987985061900783788040),(1745,107607384908447333017559113),(1746,12130544221903226470881691335905116169),(1747,122406174390860263425384454),(1748,619039541289835006042911588484),(1749,1585320400853270605),(1750,1328620168083259436),(1751,1819524075560099884),(1752,1396207697866973206),(1753,1612356293946564646),(1754,12618969115633971027999),(1755,65289853400911829846261893),(1756,119989023840511190087385094),(1757,732949363068065805943653335046),(1758,17614238568164834107961725334996574212),(1759,104465954168995),(1760,945862663279975253389777682526),(1761,14610298719827592069161),(1762,1387137824704405524),(1763,1585320401457242183),(1764,1387164214124453908),(1765,9298064320797154025604),(1766,1139511323186667673),(1767,55315034770457620273873031),(1768,2150175606465360032561454028734468),(1769,1040455772025577607),(1770,1135008823070081048),(1771,970634455073768626038872539142),(1772,123315119627687931564097602),(1774,58488181990143066183722422001935597584),(1775,1720444882952626235),(1776,12101455965657785245703),(1777,9297848146915528572982),(1778,76473302878739515617616004),(1779,138553096519884),(1780,15385039471619370270793),(1781,125909249400996),(1782,125909249401001),(1783,101167217795220),(1784,125907236135081),(1785,1819512527668027438),(1786,1603338098971279396),(1787,828755251309977736),(1788,1040457421158785193),(1789,68009493773195772754575508),(1790,1261055726500126740),(1791,102266461036706),(1792,1031427681043259561),(1793,138548666359831),(1794,55617081717386495296462983),(1795,8523224525002711048342),(1796,8523287575947384266902),(1797,571993889791979661215455789206),(1798,1603411766250340388),(1799,42040709774929214065692443350622552200),(1800,8523224517304988532871),(1801,1648378493358686271),(1802,1720444883288440894),(1803,6789226064178519113758),(1804,107603696131645818943479844),(1806,936859236700323909),(1807,136345952182359),(1808,136354475008087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713683,get4 s2713683 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713683 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154c4258a9b1155 0x219a2a9c0e710de 0x121c2c6484b8b82 0x142c35d84b10ace) (w 0x264c40881cd0392 0x1eb452683a90e46 0x2bf449688670f6a 0xce446284e90262)) (q (w 0x6bc17585d31096 0x110458b48c1845a 0x264c26381730a16 0x1ed43d68bdd0e2e) (w 0x13c02d892d10ce 0x11062d984e90262 0x23fc0f289311871 0x38046aa862f0f5a))) (q (q (w 0x4f41c68c2b125a 0x219c56e89150afa 0xcec48283971a76 0x157c2d984411c0e) (w 0x231c11688c111ee 0x46c0898125106a 0x154c290850314a6 0x3092220c6af1106)) (q (w 0xbac6fd88d511be 0x381c4828cd311fe 0x18aa460c4e919de 0x18ae27489490b0e) (w 0x22f6258866b1179 0x73437983ad0d76 0x1c8c4988811078e 0xdd40f2829f0ee6)))) (q (q (q (w 0x160c3da87ad149a 0x24b418a8317145a 0xea409e891515fa 0x230441a88670b82) (w 0x23141758cd311fe 0x211c31588f71106 0x237e1888e0e9183 0x30944f08cbb11a9)) (q (w 0x355447f81e50bce 0x8b448a88df1c02 0x231c48280891392 0x33bc08f810f1c0e) (w 0x18ac47b888309d2 0x12c401d8d4291bf 0x142c35d801d0346 0x20440b981c9039a))) (q (q (w 0x293438b87231326 0x162c2c187b50f5a 0xea409e8afd125a 0x237c41a88670b82) (w 0x13a422088471182 0xc4a220c8c50aa6 0xedc1da838303ee 0x494463822d066a)) (q (w 0x220c17588e70226 0x342a460c441122e 0x237e44182eb19de 0x43c4108dcf118d) (w 0x237e17588df023e 0x1a143618573142d 0x1484281847b122a 0x2452361ccd305d6))))) (q (q (q (q (w 0xcd41db88e7945a 0x220c17586c3045e 0x23c444182eb1a16 0x2bc409743b78d36) (w 0x148428180d70d87 0xc4c44188e691e3 0x23c44868b2f03ee 0x245c46088df076e)) (q (w 0xede17588830882 0x2cbc220c1591bc5 0x21bc54b838303f6 0xc7408d8dcd1532) (w 0x159c45e48c185d6 0x73437983ad0d76 0x24c440883c70392 0x1eb452687730e46))) (q (q (w 0x385c57e892d0f6a 0xe5c48088c9161e 0xe0c14f8227066a 0x2a5c18a81e506ea) (w 0x14844378cd310ae 0x5a21e3c6af05d6 0x89c19a82b51c0a 0x186242bc2eb0706)) (q (w 0x2f405848bd8bca 0x11a42c6870317ba 0xac425883cd090e 0x73428586bb0ace) (w 0x264c40881730392 0x1eb452687170e46 0x170457e892d0f6a 0x27fc1cd80bd89d2)))) (q (q (q (w 0x5a401c816d072e 0x148409883c70226 0xedc46081af0aa6 0x232c1ed8a30878f) (w 0x2d0c08981250776 0x2cbc19c81df045a 0xbac35783c715a2 0x21bc41d43c7876e)) (q (w 0x44c18888568b1b 0x116433382628e07 0x30944f088d907ba 0x197c30d483b8bce) (w 0x240c41d890904c6 0x8b4580804f076a 0x7940fb816902da 0x14843818acb1c02))) (q (q (w 0x2a4408982eb09d2 0x7dc59e47038a42 0x8b41c1879d1596 0x1c0c597833903be) (w 0xf1c2c68113024a 0xedc17585531182 0x1f041d48cf8878f 0x57436b884d002a)) (q (w 0x163654b81fb02b2 0xe6c2e08b190de5 0x334c23d86850d16 0x1144219470385d6) (w 0x98c30d86d314e2 0x384381883b8d12 0x4c4290850302d2 0x12c41e68d428e07)))))) (q (q (q (q (q (w 0x142c35d801d0346 0x20440b981c9039a 0x293438b87231326 0x162c2c187b50f5a) (w 0x170405e8afd125a 0x2cb438180390736 0xd8c516896713fe 0x13a41cb83330f16)) (q (w 0x2a5c17583150262 0x154c1db83c70b1a 0x8bc4d88da8817b 0x5b419a8333844e) (w 0x2a5c18a81fb017a 0x2f61db82eb19a6 0x18ac47a86d31bcd 0x5423c846d08e6))) (q (q (w 0x35c0ae811f002b 0x140c05e80d70d86 0xf1c1db85530a42 0x9fc1dd8dbe817b) (w 0x2f635780bd04f2 0x5608f810f0029 0x18ac1cdc6d711f1 0x2ccc34244b19092)) (q (w 0x4bc0fb847b01ba 0x28b44f28acb1c02 0x8b45a180150962 0x381c597833903be) (w 0x154c28186af017a 0x561e383b705d6 0x1a6c1ed83d90d09 0xc744b6815902ba)))) (q (q (q (w 0x1a9434240bd85d6 0x38441d82eb08f6 0x28b44b3879d165a 0xcd44388363076a) (w 0xc5466985210a06 0x7ec05e82eb156e 0xc546698333152e 0x2f654b81fb05d6)) (q (w 0x13c1b1896704c5 0xc5405e816d045a 0x2f6175886f152e 0x47c0be825b0f39) (w 0x5a418880d705d6 0x7dc1da417d81ae 0x5f44f28acb0f3a 0x5f606b82eb066a))) (q (q (w 0x28b43cd811f15e1 0x2f40be822701ae 0x14841db83c7002a 0xf645b4879a82fb) (w 0x5f44f2879d07b6 0x5405e80d705d6 0x4ba0bec3b7078e 0x96e06b800302ba)) (q (w 0x222412286c50725 0x96c0be827504fe 0xf1c1db8503017a 0x28b43c540bd802a) (w 0x114c2ae417d862a 0x1b34301868904ca 0x11ec35f868484b7 0x43c06e8add04b6))))) (q (q (q (q (w 0x96e17585210a06 0x33a419c822d0f35 0xa04149829b04b6 0x381c1888363145a) (w 0x2cbc19c81df02fa 0x1e7212dc2eb15a2 0x11ec48682811692 0x27945658e0103ee)) (q (w 0x77c116817d04b6 0x381c5688b2f0672 0xedc1e38015017a 0x353200ac72b05d6) (w 0x359c13140bd85a6 0xa0416c8e0b02fb 0x20f434482bd0976 0xbc4340833b129e))) (q (q (w 0x7e4569425b8672 0xd1c19f88aa84eb 0x185a00ac01504ff 0xb4c13243338caa) (w 0xed66118c3c8727 0x98a1dbcb6b10cd 0x2aa21e3c2d30452 0x24b2258c8351a2a)) (q (w 0x1f122a9c5b318a2 0x53c433448b8916 0x162e36a89148b07 0x12c22c6c38d1625) (w 0x245a258c8470b0e 0x24542a9869b8d8e 0x1afe459858b11ee 0x1afa24ac4950809)))) (q (q (q (w 0x160e00a88b30b06 0x24fc4b4886b10d1 0x1b0e36b85828d7f 0x1e6a366c0151169) (w 0xe4c381c0910112 0xc6c18b838305de 0x24b21c9c11b110e 0x269c40687af1466)) (q (w 0x1afc3e8479d8b66 0x17b43ce866b1c32 0xe4e47c839303ca 0xe4c35fc6cb1231) (w 0x1f144a486be8727 0x21242c38a771326 0x1b3446b88f90726 0x160c00a84e90d86))) (q (q (w 0x316459088748727 0xe0c18d46cd83fa 0x1794523479d8236 0x14243d089eb0c1a) (w 0x10442ab88f90b0e 0x47c3cd8e11120e 0x1e7442486cd01ce 0x994130820d0566)) (q (w 0x24040fe85d10e06 0x13a41c9888711ae 0xe4e2c18c8b0b06 0xe4a2abc87b0be9) (w 0xc921c9c5830da2 0x263430445d197e6 0x155e1f485568c13 0x18042ff80351a0d))))))) (q (q (q (q (q (q (w 0x1b441c988368d9b 0x7dc14043938b06 0xe0c18a831b05da 0xe8c4b5885e8f3b) (w 0x5445a81430aa6 0x21a21c9c3930d86 0xe4c35f46c396d6 0xe4e2c186d10b06)) (q (w 0x1eac58281e51895 0xe4c456458389d2 0xe4e1c988ab0da2 0x1eae1d1896b10cd) (w 0xd3400a883b9166 0x39c6a0484d8726 0x245c36788f690af 0x1b3e1c9884d069a))) (q (q (w 0x1f44282875f0ba1 0x24b46708d410f6a 0x15f4356862f1c3e 0x245c48a8693071a) (w 0x12c45c281430aa6 0x5445981430d9e 0x23fc11f8989106a 0xedc2748393069a)) (q (w 0x20d40a184e90d9e 0xd34459823f1312 0x24121dbc0150726 0x215c18c44b18c36) (w 0xc9416f83c506ea 0x24b43da875f0ee6 0x1b5447b45d18286 0x1742367c9150d27)))) (q (q (q (w 0x20d436781fd1c3e 0xd3445983b7170a 0x8fc1c98989002a 0x229436988ac876f) (w 0x2a6a2e8c3b71156 0x208c0a185d10aa6 0x227c11f83931312 0x561db88ab002a)) (q (w 0x29343ef881114e5 0x16fc32485230f62 0x4f44334393882e 0x17463d38a76876f) (w 0x213631b83f30c05 0xcca0d0c1a10391 0x5f242bc281152a 0xbc44a784bb1bfe))) (q (q (w 0x5f61178cc11c12 0x21ae1d1896b10d1 0x116c22f84b3086d 0x21c636b891490df) (w 0x305243ac22f04b5 0x180a2dfc5bf082e 0x7fc1fd82650cca 0x256c17f487b812a)) (q (w 0x23061178cd4913f 0x7fc1fd8cbd10dd 0x2741a2882102ba 0x4140e888469197) (w 0xac44dc41d181ce 0x2f740e686bb094a 0xdec1bb85850afe 0x2dac1d487231022))))) (q (q (q (q (w 0x21a43da8a4d01de 0x23242748131125a 0x3bc43448df8b66 0x1826304891c91cf) (w 0x235a478cb0107ad 0xddc58186091916 0x16142bf88e706f6 0x16cc48088c909d2)) (q (w 0x239e082862a8c13 0x29ea484c4e912f5 0x66c0738ccb0816 0x242446b8559013a) (w 0x237c43a89070c12 0x148428189190b66 0x221c43888f9002a 0x1b2c48a83511202))) (q (q (w 0x28cc2a94609922a 0x22d443888f91232 0x182648a86cb0c12 0x13a41f189851239) (w 0x24366a988689213 0x544b5c0ff13e6 0x21c447c8609106e 0x8f6159823c8c13)) (q (w 0x21f246fc8df1541 0x7e41ee826500c2 0x2c0a4b6c2d91be2 0x3bc1d68d2b06f6) (w 0xe5c43489ed0d76 0x1f0c408896d1ab6 0x16cc51b893f149a 0x232444388f91232)))) (q (q (q (w 0x235c3658411068e 0x21d4483496d8dbe 0x13a429088df12da 0x21c447c8609002a) (w 0x182648a8347110e 0x54304896b106d 0x258a304c87111f2 0x21a446fc5b50742)) (q (w 0x21c447c8609116a 0x1c1c1e24609802a 0x20f422882628e0f 0x105c6a14451845e) (w 0x102c64144178832 0x25ae349860892c7 0x13a44848a0910f9 0x160a484c5b307c6))) (q (q (w 0x21f448480610262 0x160e2d983e309d2 0x2f740e784d11031 0x5f409881591416) (w 0x5f646a88830a42 0x29a44238583120a 0x235427485b310ce 0x140c29085d30ab6)) (q (w 0x182400a896b0d36 0x1eac48b4583906a 0x23dc30486c90f57 0x237e46f886690fb) (w 0x542c188b310fa 0x20445818dc08b07 0x2974526857d0b0a 0x5f44828411123a)))))) (q (q (q (q (q (w 0xdec1bb8b770c6a 0x231407783a906ea 0x140c290855b11aa 0x13a42d98a69108e) (w 0x20d436a886711ee 0x23fc41d817d8d36 0x156e2c180150c12 0x245c36488df11ed)) (q (w 0x23fc0be88b30ab6 0x5f630480150b06 0x1d922adc6d50c11 0x73435d84a70562) (w 0x1ed452687231022 0x2f745b5892d0906 0xea45bb85b309d2 0x272466e8c728b07))) (q (q (w 0x35d446fc10d118e 0x252c20449099a22 0x199c6ff8459034e 0x220c6398265118e) (w 0x16142ab494b813a 0xcec1068ac11606 0x1abc0f2820b15ba 0x2c0a2abc5e70bda)) (q (w 0x102c5608a5d0b0a 0x155c130894b041a 0x27446284e90a06 0x179c5bb85b30bda) (w 0x11a424585d88aaf 0x155c00b86e71a42 0x382c4828393030e 0x2ddc2d9888309d2)))) (q (q (q (w 0x5341bb83750752 0x160c0988909028e 0x231443380ef06f6 0x156c47b88e7108e) (w 0x5417c86af0bda 0x237a0c3c5030a42 0x4c40c3819b0232 0x219c077837b0b06)) (q (w 0x17b404e88c505f2 0x5447b88e7108e 0x61e41d855b0d5e 0x155429088cb1075) (w 0x102c1ee89868917 0x219c22e845f0b82 0x122c0e88ccd0bc6 0x74604e84e90aaa))) (q (q (w 0x21ec41085531165 0x122e0e8813111ee 0x165c28387891c39 0x19e413a45538afa) (w 0x154a13ac6ad1856 0x29fc20587c51326 0xdd413a857d0bb2 0x220c274886701de)) (q (w 0x211c31a85b3013a 0x74441d88f711ce 0x61c47f848b11fe 0x209a0c3c609002a) (w 0x219a0e8c5b519c6 0x53c0e84275904e 0x61c34d41d190ce 0x5f641a817d0c12))))) (q (q (q (q (w 0x5f441a887d13ad 0x5f44eb82e103a2 0x24b20bec015106a 0x212c48b41879086) (w 0x74647b86090d92 0x142c28483eb1b79 0x387c0e8448b89d2 0x3fc6a9886683a3)) (q (w 0x560be81d1002a 0x2ba20bec2c71661 0x117446a41d19b8e 0x18420584c7087e) (w 0x1f140bd8ae90bba 0x1e844c98717127e 0x14842e9855f0f52 0x160a2a9c50302de))) (q (q (w 0x72a2aac0ef06f6 0x155e0d2876b0e3e 0x7121ccc39914ad 0x17046a9455b86ea) (w 0x160e2be87848abf 0x178e00a86d10c11 0x2ea2304c34710e9 0xf8c4ee46e18dc2)) (q (w 0x276c284471f83da 0x1cc6398824e904f 0xa3a421cd090571 0x2782147c9d51262) (w 0xf8c38f884b8ce6 0xdd4181471f83da 0xf961e683e490eb 0x61e2e083b1030d)))) (q (q (q (w 0x81243dc6530c35 0x10a44634295852a 0x4640c5810d1996 0x53c0c341898312) (w 0x3794300418785c2 0x22c463418b8bfa 0xfec101860090fb 0x16602c86189197)) (q (w 0x237e1fd81ff193d 0x1e343ef8d9f0041 0x179c3ab875b1262 0x219a484c2e103da) (w 0x2abc1814187830e 0x21ee210887a9297 0x122a2afc55f10cd 0x28dc5f787631b8e))) (q (q (w 0x24fc4b487a70f96 0xc0c4a9874b0ea2 0x16cc27481ed01fe 0x25b66fe886692d7) (w 0xdd44bdc0ef10cd 0x1d043268b30930b 0xfac3728c1b1b5e 0x50409b848b0a16)) (q (w 0x254c1bd83770aa6 0x242c27480ff12d6 0x336a245c5b3118a 0x2e22a9c65b0caa) (w 0x10842628473014a 0x6ac19e8805046a 0xa04178836b034e 0x15ec46340b99106)))))))) (q (q (q (q (q (q (q (w 0x1b944028429002e 0x8cc3a0887b0c36 0x198c31d80b9053e 0x1b44462890b0d42) (w 0x336c33c8c1c8173 0x2e40e241ab8d5a 0x26a451b40b98382 0x117440c840b18ea)) (q (w 0x2e40c68191039e 0x15f42a981ab0cc6 0x34ec098814d028e 0x3bc2aa837b06ee) (w 0x62443385cd0752 0x242c27485210a06 0x239c4238883118a 0x1b1c48b848b106a))) (q (q (w 0x1b4447f86d511ee 0x1dac2058c528313 0x206449c8c7508b2 0x2e40e181cf031e) (w 0xdac19c82351a5a 0x14842e688f705e2 0x245c43383a90daa 0x198c3e686d10d8e)) (q (w 0x73c04980ac831b 0x63405c81c30336 0x8d41408d2d06d6 0x6ac31d87ed0466) (w 0x51c2be87cd0aa6 0xddc69d8131029a 0xea4077855506f6 0x14840c488670b9a)))) (q (q (q (w 0x220c462890b09d2 0x122c41a88e7108e 0x1b5447b86c7122e 0x155a056c6d111fe) (w 0x1c6c06a8a1d0562 0x1b940008c1b0e82 0xdec1bb8b77029a 0x16cc1d480ef0aaa)) (q (w 0x6079810711ce 0x242c05680b990ce 0x23dc3638917118a 0x1c62056c6d10daa) (w 0x264c50e850b07d6 0x204c40587730e46 0x15f4356868b0de6 0x34ec1bb814d028e))) (q (q (w 0xea4077855516ee 0x231448584e910ce 0x18f414188e70b66 0x2b4462890b0172) (w 0x23dc363891711aa 0x2b636888ff0daa 0x22ca0c4c09310f9 0x1b1c48b80ad030e)) (q (w 0x245c4c286d11156 0x1b5436388ab11ee 0x194c62b40ad8da2 0x63607f8784830f) (w 0x24b42848001019d 0x1cdc49f87a70a4e 0x1d8c3ec87d10fae 0x63627485b3031a))))) (q (q (q (q (w 0x16142bf8417146d 0x13a43e8818d127e 0x2b620c6c0f3020e 0x27dc1e2818f93d2) (w 0x1b4434d41ab8746 0x1f545e48c388563 0xc04413874f0afe 0xdec1bb807f05ca)) (q (w 0x7b44f083e907d6 0x263451b407f8bce 0x105e067804917be 0x2d7c3728c1b1669) (w 0xddc0a081371606 0x25ac4a98d3d06f6 0x27841f483eb0b66 0x122e2f384e903da))) (q (q (w 0x1fbc284857f1791 0x1cbc4ea89931262 0x28dc48f804900fe 0x13a40f689e107d2) (w 0x1b6203fc37b0bce 0xc043f18bdf05ca 0x1ec437a828f0fbe 0x179c0f687b50f5a)) (q (w 0x1a345e783ca851f 0x1db43fb88271872 0x1d3c4ea82e50faa 0x124077830302a6) (w 0xa3c51b891f00fe 0x7b44f083e907d6 0x1fe24585e709d2 0xddc58185bf1791)))) (q (q (q (w 0x24c418181e70fde 0x1ed43d6857f0dea 0xfa403f892d15fa 0x179c0f684e913c2) (w 0x14144bf407f8b66 0x6340008d23082e 0x16cc03f80ff020e 0x242c27486d511ee)) (q (w 0xac42f381ed118a 0x241447f88ab063a 0x9d2000c0ad0da2 0x445982e11212) (w 0x1b4445588ff120a 0xa442ff4001815a 0x25ec48b407f99b2 0x1a542cb86ac815b))) (q (q (w 0x1b542c188f6831b 0x1e844b486b284eb 0xf7469c850b0c8e 0x1a2c66c85fd0bfe) (w 0x1e2413a86ad0cf2 0x1b1c48b8635031a 0x211c2d984e9130a 0x23dc363891711ce)) (q (w 0x242c05c88ab0daa 0x23dc3638917118a 0x258a13ac8ab0daa 0x9d446a428f841a) (w 0x2262000c0010da2 0x600082758da2 0x271a148c20d1255 0x307414044178822)))))) (q (q (q (q (q (w 0x131633c86970917 0x1e9c6a38de10d61 0x149e1f184e914de 0x193408089411a8d) (w 0x245c2d986b31512 0x19cc33581f10d8e 0x1d443eb8a411b0a 0x231448585271022)) (q (w 0x1c7c079810707c6 0x29ea0f8c69309d2 0x10346e840b98172 0x28dc08380f30826) (w 0x264c3d7850b0a0e 0x191c6e0880b101a 0x101424785a30cd2 0x1fc1c783dd006e))) (q (q (w 0x17a466c85fd0bfe 0x18d421c84e90a06 0x15f405c45278b66 0x219a05cc8c51216) (w 0x2e4356868b0de6 0x293440884110c6a 0x211c2938905123a 0x22640f888ff11ce)) (q (w 0x16cc48588c51156 0x1b4447b86c7122e 0x245c4c284e90002 0x1b4445588f70d8e) (w 0x1a2c37040018daa 0x1b946f940b98cf2 0x149e39f8dae83e3 0x62a2a9c07d04dd)))) (q (q (q (w 0x2a424e4555880a 0x18fc1f985a309be 0x137e08c8ac8893b 0x14020c7c18f14d5) (w 0x292c1b980e30af2 0xc45c540e385e2 0x15e629f8af68aaf 0x28a22c1c2eb1ab9)) (q (w 0xa245f6459787a2 0xfbe1e683ee8513 0x106a0a9c76302a5 0xf3c21e441b879e) (w 0x168e6f7879c887b 0xa5a1e6c3cd0ef1 0x7b4010429785b6 0xb1620982c48043))) (q (q (w 0x26f22e6cbef1511 0x114c1e3463f871a 0xa0428c8497080e 0xa64103824505da) (w 0x14742fd8c490006 0xc5433e86ad0d06 0xe34094831b0b42 0xf1e020843c848b)) (q (w 0xb1214bc4d9052d 0x1f45aa42c5879e 0x17ee2f48824887b 0x245a350c9fb15d1) (w 0x157e36888350abe 0x2358c67d0679 0x1b86368890b002a 0x211a38dc6790d59))))) (q (q (q (q (w 0x245c3708dcd0c56 0x22cc47b855f0da2 0x22c22e455f8da2 0x157e36a855e8dc3) (w 0x157e2af86d10f55 0x135626d84d50011 0x157a26dc9570c19 0x63c1e2455f8d8e)) (q (w 0xed43398a48831f 0x377c13843b58286 0xf1416182c90c1b 0x20445c3871f8792) (w 0x3fc07c85e10ee2 0x2264485855f106a 0xeb41e047798b66 0x1240a986e50752))) (q (q (w 0x29fc4bf877312d2 0x161c1ba87cf0f86 0xc5408180f11292 0xd046e682eb108e) (w 0x157c07384e9063a 0x5bc2d988c51216 0x245c3bc80011076 0x6368889911ee)) (q (w 0x2078c06108b1 0x23c0cb40018d8e 0x25a470a85f48207 0xf06397872d1262) (w 0x22afc13d1681 0xf4c45c40018daa 0x21e9c3a30c96 0x6368890b002a)))) (q (q (q (w 0x56225848f0809 0x5d23bcc681066d 0xe5c35d479d81fe 0x186c3408647067a) (w 0x149420581310c32 0x16cc49f8969146e 0x7c608381f08f57 0x77c0f186511111)) (q (w 0x335c6b38d4e8ca3 0xf6a3d7c27b0caa 0x1f3600780130012 0x23da3ebcaa1122d) (w 0x34ac6ee47ed8da2 0x1c543e58bff19f6 0xc043a5875112d2 0x22ac44c88ff03da))) (q (q (w 0xdf44bd47f79216 0x20ee5c3818e904f 0x20d243ec6d11105 0x4f44aa48898da2) (w 0x24e643389099bfa 0x1fb42d988890da2 0x250636387d70daa 0x19d433684ef0fed)) (q (w 0x23143f685b31282 0x22243eb86d10daa 0xa223fbc4390d8e 0xc0c3f78da106ee) (w 0x27544988abf0f9e 0x1c3c38987170586 0x1f40f6817b0f66 0x227448188af0513))))))) (q (q (q (q (q (q (w 0x2ffc3c947ef91b2 0x34ac5f7892f0d66 0xf4433687cf1026 0xc0433785cc8f27) (w 0x1c3416489d512d2 0x5ec26487b30e1e 0x235403e855303da 0x1b44455889911fe)) (q (w 0x1b1c30287ef0b66 0x23660f68aea8fdf 0x1fdc3f786d10d25 0x1b4445947ef9112) (w 0x240e4aa81748fef 0xb9409b8c050601 0x13c409b89029283 0x24ce49981749207))) (q (q (w 0x372418181f30611 0x252636888e28613 0x288201fc03f0449 0x62c14c86a70066) (w 0x62e1fb8a0f0bfa 0x1aec69584c90a4d 0x25a42d98cd10aa6 0x5ec38b87cf0e1a)) (q (w 0xb0c4dc495780fa 0x17a41fb899692c7 0x154a4b5c00111c6 0x245c2d98957151a) (w 0x17a431a86c700fe 0x27540f388c51216 0x235403e817b0e1e 0x1fbc368869312d6)))) (q (q (q (w 0x1b44455407f84ea 0x1fe444807f0fdf 0x255e08a84f91399 0x4f42ee892502e9) (w 0xcc28f49258b6a 0x26162018af312d7 0x261e05281270389 0x2b1a4c6c5e9141d)) (q (w 0x25224cbc6f30b82 0x78412d49a98002 0x7861178605068e 0x1484098813d10ce) (w 0x16cc55088669363 0x1c5c3e785d91962 0x26c62be89b102ea 0x2306460805b1079))) (q (q (w 0x9746a682990415 0xa641608ae28533 0x17a43568335072e 0x4c446086790d02) (w 0x14841a381e11546 0x13bc3c949c9845e 0x245c4ebc5b30a4a 0x1c5c49f86c713b7)) (q (w 0x27241db81750e1a 0x1fc4d486051362 0x164c2ce88049363 0xbfc33a89389393) (w 0xad615a828085ff 0x1a040f1833506c6 0x2a8c12e88c10526 0x24e6117834703c2))))) (q (q (q (q (w 0x79449c8e1f05fd 0x14844d883750606 0x78217fc07f1352 0x1c544b685211516) (w 0x78603f82ff0ea2 0xf2463182c10531 0x1c541be8771108a 0x82c49c8175095a)) (q (w 0xcd41cb8af115ba 0x4c433c86810bd2 0x1b14551825b1182 0x78447b8879068e) (w 0x1fc11785211352 0x1c3203fc7f70fde 0x17046fe890919e6 0x1b2448b88670752))) (q (q (w 0x2bca03fc07f0da6 0x293a0f0c5e903fe 0xe5c323861b129e 0x1eac336892f0d66) (w 0x7fe4b4893f0b66 0x82e1ed83d71079 0x1d0212dcdf30611 0x7fa14cc37906fe)) (q (w 0x1a0419a42ff845e 0x102c32383970c3a 0x149429489a1125e 0x2222184c93f12d2) (w 0xa3c4d0407f80fe 0x231a147cd7109e6 0x254403f44f3822a 0x1c344a18c868f57)))) (q (q (q (w 0x1a6c03f81430f56 0xdec14283028fdf 0x50c64387d6850b 0x1c344a187ef0d8a) (w 0xa3a3d5c07f0f56 0x16cc0a1893f12d2 0x1fbe3af8c34851f 0x1c3414786c5115d)) (q (w 0x22ac36988a502ea 0x20d403f81430f56 0x113428e407f8da2 0x1b1633c867b107a) (w 0x11f4007801307a9 0x303a3d5c40307fa 0x14a44d088bf0956 0x1a420989348fef))) (q (q (w 0x211632d86ac8827 0xccc30b88af870e 0x186a460c67b0cfe 0x1b142268bc7115e) (w 0x230428e89cd0ac2 0x8bc44188470b42 0x39c45985d30a42 0x113600088e301ee)) (q (w 0x33444f683a70201 0x4062648c1109de 0x219c09e89551a51 0x235428c807d09ce) (w 0x16842e985210ac2 0x5e4033841a8d8b 0x14a44d087170956 0x1abc49f896913b6)))))) (q (q (q (q (q (w 0x118c68c441b8b66 0x19c36c879f0f72 0x5e454085d90bba 0x420d870d0f86) (w 0x10e41db88c50b66 0x181442388990d8a 0x3ac07d80f701ce 0x40220dc44d0b66)) (q (w 0x106c47141018b66 0x1fe03f80010d26 0x104a20dc6dd1bad 0x1fc45544138282) (w 0x1494157892e80ff 0x219a157c7f71342 0x1d74526844d932e 0x50c643875f1026))) (q (q (w 0x1b160a189a288c7 0x1fe03f84631155 0x1fa231c5b314a1 0x4042ee407f8da2) (w 0x2fbc53787cb1b42 0xf4451b41018b66 0x11f41eb43cf879e 0xfe41f884f909ee)) (q (w 0x117c28c84210852 0xf621e8c54d08ba 0x13e430c89d303be 0x147c016844f0cfe) (w 0xb62a683d10a32 0x321c6288a2513e9 0xaba1e8c5b30746 0x1bb4157c93f12d2)))) (q (q (q (w 0xf141ce8c1a8ddb 0xfc428e479f8796 0x2a8403f869a8f73 0x13bc292407f80fe) (w 0x422457c5bd0fef 0x4263b186d90e0a 0x1c1653c814d117d 0x2fa2460c4f11aed)) (q (w 0x24e669585dd16fa 0x20d24aac67505f9 0x13c4292496d80fe 0x25b2292c109019e) (w 0x2c34291496d8da2 0x1874261805e932f 0x265c35d405f885e 0x12dc00744c3925e))) (q (q (w 0x1d0c60b44b7891e 0x265e1708d8e8c3b 0x18d41fb8cb718bd 0x268e27b85169343) (w 0x27544b949a98b26 0x3dc62389090e1e 0x25ce07b89d89213 0x1c344ea893f113d)) (q (w 0x2c6a44fc1750e1e 0x36d24d8c4e70ce2 0x23524ecc943127e 0x1c824edc81900f2) (w 0x352a068c2e901a2 0x3dc44f49e98e96 0x363c33a8a36913f 0x1f643e886f5127e))))) (q (q (q (q (w 0x8340988ce493ef 0x24aa4fdc335066e 0x5ea2d2cb3f0b4a 0xdf407b894b9296) (w 0x111e50c84469413 0x25ce170837d12e5 0x2924193867109b5 0xc0a193c3b50cea)) (q (w 0xf9c2fa43b598ce 0x2c4459f43e783de 0x104449f89eb0a52 0x10440a1832689b7) (w 0x35c0964327842a 0x285e0f68a089417 0x1be250cc47d07b1 0x1cfc60d46f98b82))) (q (q (w 0x28a614c8d449443 0x28c626685890bbd 0xe7c519c2c30791 0x21b44fa439f9452) (w 0x21b61d8814f12b2 0x32c2370c54f0dc1 0x358a4fac9d90f86 0xe9c5194a2987f2)) (q (w 0x291e16a82809467 0x29261fb854f0a2d 0x1c12525c54f18bd 0x712382c8bf028e) (w 0x163a3e9cbb70fa6 0x1c45b348bf9a6a 0x234603888d0949f 0x25a449f88850bb9)))) (q (q (q (w 0x244e5f78912910b 0x29461bf82c90795 0x134a529ce130d65 0x1aea52bc5810b12) (w 0x153c62e43b38766 0x5260a4815094d3 0x54607d80eb0dcd 0x17f2537c3f708b1)) (q (w 0xcf2538c493091e 0x946340877904a2 0x349c35680e710e9 0x78c50747798cf2) (w 0x19b448e487583ba 0x25a449f86f30b82 0x54e27881528de7 0xa62539c6f310bd))) (q (q (w 0x14c22a4a7b9746 0x4ac3de4a7f88be 0x135c26e80088f7b 0x50420c85289503) (w 0x13c62788be09513 0x1d4e20887531b19 0x1b92545c25908bd 0xcc2546cba315da)) (q (w 0x105c34d4a9186fa 0x23dc46a8899120a 0x1d40a944178da2 0x93c48e852917ee) (w 0x27ac3798d7f077e 0x1f444fb8737127e 0x16cc20881ed0fb2 0xb9410b810882a7))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c6c78303167e 0x1ed43d889210dea 0x26c428e8a370cf6 0x209c42385a1023a) (w 0xf9c61c83dd0c5e 0x1b1c48b81530bea 0x22ac2f381ed0822 0x235447f8899120a)) (q (w 0x1b440b7800111ee 0xc9c4694153882e 0x24fc4f58752842f 0x177403480730f86) (w 0x1d12172c4111446 0x217a193c2d10dc6 0x14a6208807d0df2 0x83409889ef1399))) (q (q (w 0x16940738935108e 0x1f414485b31412 0x22cc48b835903da 0x1b1c47f88990ac2) (w 0x222420885210da2 0x2412144c41702a6 0x1fb414483598da2 0x105e36888d48513)) (q (w 0x339c42842898512 0x208c45288a11116 0x1b540a98289114e 0x136c1cb8a0682a7) (w 0x35e2144c37513f6 0xa2418a44db8286 0xbac47f81230682 0x20d467388668513)))) (q (q (q (w 0x16cc4e388b30512 0x1b1c47b8899122e 0x54e20881530da2 0xd62144c4c90ec9) (w 0x3144563415382a6 0xd662d981430c0e 0x105a2d2c39d1371 0x17720a9c6d502a6)) (q (w 0x219a2fac07b0e62 0x343c3c9460790da 0xabc50346f98cea 0x219c1ba81310752) (w 0xd0400b83151686 0x245c46281230eee 0x24fc4eb473185d6 0x1d160bc870d0e2e))) (q (q (w 0x24c46a583e70211 0x51c337866b0dea 0x29143e787c5029a 0x17a084cbd317ba) (w 0xf6440282350106 0x147469384f909ee 0x71441080a9080e 0x134440c81cf130e)) (q (w 0x220c07783750212 0x6bc0b788ff11aa 0x13442fa40a9823a 0xdec6d643e7859e) (w 0x29541e5839d007e 0x1cdc0f683c9049e 0x352a01fc7731466 0xefc0848ad90a4a))))) (q (q (q (q (w 0x1f3c37a85b306fa 0x1d43e18969127e 0x33c181410980d6 0x1ac157810901de) (w 0x1f0c0f685b300ea 0x1732067c7cf0dea 0xf8420682c50d1a 0x33c50f8a231256)) (q (w 0x16cc519803f0592 0x25a43e787370ee6 0x33e2d985dd0f86 0x4262e6868d0ec9) (w 0xfc4b48a330592 0xb163e787c30ee6 0x17642be80a910cd 0x33c26484cd058a))) (q (q (w 0x242c18e800102de 0x23fc2d98605118a 0x2a617c896d11aa 0x306c6d782e30661) (w 0x10ec51b43bf8592 0xfc3b687b50ff2 0x1be439f83bf0796 0x2a4423837d16fa)) (q (w 0x33c26484cd058a 0x23143028001063a 0xbe44b6816f1216 0x235447f85b303da) (w 0xfc30388b2807f 0xfe2d9889902a6 0x219c03e813d0e89 0x147a054c1cf106a)))) (q (q (q (w 0x7941ee8bc50322 0x134403d83e7143e 0xe343e980a91032 0x18142d08129048a) (w 0x16cc46a889902a6 0x25a451981088153 0xf8420680cf8ee6 0x287c51187cf0f86)) (q (w 0x1f0a084c5b30bba 0xf12067c7cf019e 0x219a0c8ca330532 0x6443b5893f0e0a) (w 0x24e45be873f1b5e 0x42426484cd019e 0x22642d981ef03d2 0x7a6462890b11fe))) (q (q (w 0x17745be82c30511 0x1f2c1278d9d1462 0x1dbc3b88969145e 0x36bc0c8424f8ed6) (w 0x13340678b7d0e7e 0x29442d981090992 0x23140f4824f019f 0x16cc44c88ff1216)) (q (w 0x7a65c389168213 0x3142144c6050e61 0xde439e88c10292 0x29440c883c50dca) (w 0x24e20c8c5b31466 0x1dc415787cb0292 0xa2445981910ed6 0x42403a806b03d2)))))) (q (q (q (q (q (w 0x226448588c50c0a 0x40203ac9170b66 0x93c49f896903de 0x1f42d9876b0ee2) (w 0x1f43a28137019e 0x2a44238075106a 0x242c46281530c0a 0x245c44c88ff11aa)) (q (w 0x1344061881880eb 0xfc03a88aa8153 0x1b4447b86c7122e 0x22741d1888c807f) (w 0x30e2e0886c80eb 0x347201fc6d5007d 0x19d44f040cf82c2 0x4060f683e3136a))) (q (q (w 0x2caa084c0931b6d 0xf8c31141498256 0x6463298b4a82a7 0x242a0f7c62507a9) (w 0x1aea127c90f0da2 0x196469c42898752 0xabe139846b09ba 0x2a8443487fb01dd)) (q (w 0xefe1a788ac858b 0xefa109c20f0425 0x10ca162c39b058a 0xce4329852d1602) (w 0x8da1dfc6170c32 0xf8630b861500ba 0x98a21dc41f0a5d 0x2f92050cd4d0142)))) (q (q (q (w 0x14fc21d452587c6 0x4470443b8b8a 0x1f460c45f591d6 0x14cc2b985ce8c0f) (w 0x7428745358a6a 0x1f3c38b80fd02f6 0x180a2b9c7c51326 0x58c1ea462387ee)) (q (w 0x640ba465982ca 0xf45df46f982f2 0x1c164cd817502f6 0x142401e801d0b2d) (w 0x1cc60ba817b0a1e 0x3ba163c2c717a1 0x1344511474586fa 0x1dde1a186888ea7))) (q (q (w 0x22423c9c6270cd1 0x19c46c847d3804a 0x78c30c47ed8202 0x21dc212882383be) (w 0x115464081ee90a3 0x7be2128ca30a8a 0x2f5a436c87d110d 0x3466a487d8c6a)) (q (w 0x17fa006c1e303be 0x110a441c1e303ba 0x552445c8cf081e 0x55617080f3020e) (w 0x21ca446c0f31b71 0x77445148738b52 0xeac609489d83c6 0x1fb607f87ec8757))))) (q (q (q (q (w 0x3b607680fd0dc9 0x145a450c53b0a35 0x154451348a38a9a 0x17162e28c7a914b) (w 0x146a453c5c318f5 0x3ac36e48ab8242 0x179c30588549183 0x19f435283148c17)) (q (w 0x24c44c885068d4b 0xd3434448559326 0x23862158190919f 0x25aa475c06108b9) (w 0xfdc65c491d806e 0x261e31b85fc92d7 0x28024b5c96b18bd 0x22822d8c5b10992))) (q (q (w 0xcc450499189ea 0x26d2450c4f5006e 0x12e43d5499b8bce 0x13d431685330ad6) (w 0x185425f852e8973 0x1a402381789363 0x16602c82b8938f 0x275e2cf85950011)) (q (w 0x176218fc4f9063d 0x7b44cd485d90ba 0x170e2e18cb49337 0x22aa4f0c5470eb1) (w 0x198c22f48ab87f2 0x28062ca851893ef 0xfdc62f867f0c01 0x45c28c4a278a9a)))) (q (q (q (w 0xb845354a3789f2 0x2f343a04a958746 0x11d42d347419466 0x107c0044a9988d6) (w 0x181c2ee43218642 0x2a6e3b98c748c0f 0x3402554cbb50bb5 0x151c6324aaf976a)) (q (w 0x2b1e001812c9583 0x264c498828d1b21 0x2b262188c32851b 0x1a12109c2e70425) (w 0x35c06d85310aea 0x12e406f868481b7 0x36c28c851b0ade 0x2f9a06fc5e909ea))) (q (q (w 0x12e63d582e78c6e 0x15be039806914f1 0x15d627a853d0a5d 0x18de29d84f50a5d) (w 0x2112565c63917cd 0x2b4e33f8bf50cf6 0x29d2144c5bb0511 0x16ec2ee4a7580c2)) (q (w 0x2bae45d845a95c7 0x3312576c09316a1 0xf7c5724af788d6 0x294e52986b695cb) (w 0x110c22480410839 0x16dc26485d695fb 0x2c162f48d568baf 0xce2586c4310a65))))))) (q (q (q (q (q (q (w 0x29ba587c2f302c6 0x2d32537c08d0846 0x16a451141218242 0x2c4629985310816) (w 0xf5a0d0c7230341 0x18dc63e8c6b01ae 0x2b1e0058ac69627 0x1baa58bcbeb1271)) (q (w 0x13d429d8c411626 0x16e626485b89627 0x300a58cc3a318e9 0x101232cc3f90cb2) (w 0x20da24cc0310932 0x327a58dc89b06a2 0x95412c8619089e 0x3ec460444f8bd2))) (q (q (w 0x328c2128aea9183 0x16cc4424aeb8a8a 0xd8c14982b4910b 0xcfc6788a968527) (w 0x1e4a15ac1fb045e 0x2f1c3d7846b0966 0x2ea434087c705a6 0xcfe1a68aa3139e)) (q (w 0x18c637187e30c61 0x1e4e099813914f1 0x142c284848707dd 0x1ebe33889b487df) (w 0x27e23e3c4291ba5 0x13fc50847e389fe 0xc5419786e893f3 0xaf419e4a1185d6)))) (q (q (q (w 0x10ca596c233160e 0x12ec597c0130ffe 0x13f400585e90c32 0xcb418a4b3589fe) (w 0x4a1b1c2eb06c6 0x125c2028b3d830e 0x24a418686010bfe 0x19ec00285e901c6)) (q (w 0x13fc07084fd09f2 0xd8c59a861681c3 0x3762f480dd01c2 0xcf425d8163165d) (w 0x1a7400586190c2e 0xbac06e868506da 0x125c59e40e18bd2 0xc3c36686010bfe))) (q (q (w 0x284408b80d71252 0xda434e836d01c2 0x17a406e868506de 0x2e9c14040dd85d6) (w 0x37400885e90466 0xa041878dea81c3 0xbac06b8b2d0672 0x17a407080dd0022)) (q (w 0x17fc14d831881c7 0xccc140429b8402 0x37407080e30536 0x37617585e90022) (w 0x80c46586cd1655 0xa042808b3a81c3 0x1b3431c84750632 0x80c46585ff0866))))) (q (q (q (q (w 0x12542fe40e38006 0x28b431a84c5108a 0x186430b805b165a 0x33f417587c7046a) (w 0x43db43638bd2 0xda606e83630f32 0x1b345968a2d0631 0xda410188cb15e2)) (q (w 0xda61a082eb0bd2 0x17f224ac1dd10f9 0x3841b1863507aa 0xbac2f4849506d2) (w 0x221a1b1c91501ba 0x38c1eb4369892a 0x185458381df046a 0x37417585e90c2e))) (q (q (w 0x1b343e383d481c7 0x80414d8601006a 0xa6e06e82eb0bd2 0x2c041b1c34306c5) (w 0xbac2f482350c32 0x125e32d85fc892b 0x3742f4849507aa 0xd8c070449581c6)) (q (w 0x38617585e9092a 0x7741b1c65b0bfd 0x3862f480e301c2 0x3a071c8750019) (w 0x1a1427b87ab130e 0x10cc02d833d06da 0x2e9c14082eb0c26 0x38407185e9183a)))) (q (q (q (w 0x2bcc1ea405b8ca6 0x22ec24b433d8c02 0x16c30c8235067a 0x38407180dd0bd2) (w 0xf5c101833c80b7 0x17a430b8615046a 0x38e07080e301ba 0x38c02d83f7092d)) (q (w 0x185202dc5e901c2 0x22ec1eb85fd0cb6 0x17a406e833d0406 0x220c32d861681c3) (w 0x3862f480e103be 0x22071c4311ba5 0x125c1ea84010ca6 0x8cc14d82811506))) (q (q (w 0xbac30c86151046 0x16c07180e101ba 0x2a0c245433d8bd2 0x80c30084010012) (w 0x374175829b07ae 0x10ac2f480e301c2 0x31fa06ec05b067a 0x37400381dd113a)) (q (w 0x38c070833d084a 0xc6202dc5e900b6 0x2cc206ec2010716 0x2c9a070c3a90b82) (w 0x223c5a1429b82ca 0x17f219ec2eb156e 0x4476436d8f56 0x1654563448b91c6)))))) (q (q (q (q (q (w 0x125627b851b0a2e 0x1eac1b68643193d 0xbc44b344978bd2 0x2ea433f851a8a03) (w 0x139432e809f0052 0x17062a6845508b6 0x422309c1170f79 0xfdc56541098a9e)) (q (w 0xf5c1ea845a8c73 0x293c3dd8a788c87 0x2f9c348887c8d0b 0x166440246918c6a) (w 0x48c30945918b22 0x137e0e784de8c27 0x229a366c54912f9 0x1534655479989f6))) (q (q (w 0x211621589b08f7b 0x187230fc61f0c61 0xb84010461d8c42 0x16fe32485be8043) (w 0x16c20f7c1df03dd 0xf8c42a45b1881a 0xcf66f7833c8c43 0x34da318c0eb1281)) (q (w 0x9b416348558906 0xb1e6348ab284db 0x552136c26d0e71 0x4544d941558ec6) (w 0x20dc07f88ac8e73 0x229e1f982e6911f 0x19a430b82b307c1 0x259e1798cce9283)))) (q (q (q (w 0x22d44bec0c310d1 0x3c61ee80f09363 0x1fcc23485bd14a5 0x4fc6af45bd9bb2) (w 0x15bc3f9c17b02f2 0x28462db8beb08d2 0x364a529c4cd1b55 0x1cc03486e71abe)) (q (w 0x2f6c12447f38fe6 0xd741ad83249567 0xd762f4899886b7 0x289c474821711e5) (w 0x100c0958991193e 0x10bc0c842178406 0x261e2f48987001e 0x25024c8c1151935))) (q (q (w 0x185410181fd002a 0x25065f38bd70bd2 0x5de03880fd02ed 0x1a041788ded0501) (w 0x2b2e55d8868944f 0xe6a2f1c90f0bc5 0x21ac48c4af18ba6 0x2bce1d4886890d7)) (q (w 0x82580ca6110d1 0x1d5c4ea8d4b01f6 0x863ad87df0f1a 0x1400181690679) (w 0x19cc5424b0796e2 0x7b43f681010f52 0xd0c19e467381fe 0x27723f6c0e7111e))))) (q (q (q (q (w 0x2b5c50e484b9096 0xefa542c13110d2 0x22121dfc22f08a2 0x114638687170f9e) (w 0x16cc3da87cf03a1 0x2b446a588ac83a3 0x7448a83ef0102 0x34fc33783970a16)) (q (w 0x2ba4526881117fe 0x129426584c90f42 0x23242ee88850942 0x74437a85b309d2) (w 0x22b46a5889a87df 0xf1c48a8ad10c12 0x1acc1cb866f0a16 0x128425589071306))) (q (q (w 0x24fc4b48ae9123e 0xfbc3e287c31326 0x148444381d10dea 0x1ada0e8c5b309d2) (w 0x1e84337896915e6 0x5ea1e3c50b13ba 0x4c4481845103a2 0x23e42d989530282)) (q (w 0x10cc15c41d190e2 0x23e42d986be87df 0x21aa359c91510e2 0x372a435c9150d96) (w 0x18ac42440938126 0x21c447c80e70236 0x6fc0d087b48c57 0x60c017892d10d2)))) (q (q (q (w 0x2a5c09881591bc6 0x161c424811b067a 0xd0c43888f90afa 0x68648a886b116a) (w 0x18ac19e81310d85 0x1a242ae8af30342 0xd0c27485030a42 0x16cc43588b50d46)) (q (w 0x21c447c89151542 0x1c5c3f68a2a8343 0x17644bf87cf0262 0x21ac45a891509d2) (w 0x6fe43888f9106e 0xd0c34485591c05 0x68443588b50d46 0x3b460d462b922a))) (q (q (w 0x1c7c3dd83cb073a 0x1dc4408871706ea 0x39c2f087b5062a 0x161c3158953125a) (w 0x1a242ac8837037e 0xbac55085b30342 0x232448786a30686 0x22d444d887111f2)) (q (w 0x2432076c91510d6 0x3b417c8837111e 0x245443588b50dbe 0x68643888f913e6) (w 0x20dc44786b312a5 0x24520dfc0ed05f2 0x15f426f45e19542 0x2dac1ba87fb1a62)))))))) (q (q (q (q (q (q (w 0x21a42f080ef17ba 0x4c40df81591bc6 0x22d443888f909d2 0x18ae0d080ed10d6) (w 0x16bc1d685b11441 0x1f0c3da8773143a 0x24b45268811127e 0x264c57288690b66)) (q (w 0x17842d9892d0f5a 0x23e427488c9121e 0x68446b889b10e2 0x132420686a08bc3) (w 0x23e42d981a111ae 0xf0414846a190e2 0x1e6c1798af30672 0x2f8c0ca80610106))) (q (q (w 0x39c0828849039e 0x7b41f3884b1036 0xd2446b8901169e 0x1842668488820b) (w 0x22040ca8d2108d2 0x7ac373429181ce 0xa443c283c71a42 0x5340a38b7707ca)) (q (w 0x13a4464890f0752 0x68446b889b01da 0x245443588b50692 0x1a8443888f90b66) (w 0xf7464f8906828f 0x288c50f81e50822 0x206c698807b07ce 0x235c44d887111f2)))) (q (q (q (w 0x51c434414d8342 0x4140a685e1039e 0x22d407681a10c56 0x13a448a889b10d6) (w 0x41643888f90b66 0x23e408288e71091 0x245455080ed10e2 0x7442bf83e4820b)) (q (w 0x2b9428589651232 0x50438789930d96 0x6fc03e817b026e 0x243c0828837111e) (w 0x245443888f909d2 0x3b417c886b116a 0x3b60d088d71136 0x96a082c7171739))) (q (q (w 0x178c07641378dca 0x4843418b0881db 0x50622088b48243 0x2334434857d13e9) (w 0x67c5b781210282 0x2bc42a888f90332 0x245407688e5110e 0x23c041879a8283)) (q (w 0x51e2128d80811f 0xbc434e84f7187d 0x30740c382811bce 0x229c31c85e9110e) (w 0x57c0ad879a829b 0x6fe1a789148343 0x4840d0814111dd 0x4860918199033e))))) (q (q (q (q (w 0x4820a0c87111f1 0x2d1c0494121837e 0x6fc091819b14d2 0xdd44df808e8127) (w 0x23e63a83c51036 0x1dac4ec89cf11dd 0x5041d08915011e 0x6fc0cd889b10d2)) (q (w 0x1c0c0cd408f8246 0x506091834b10fe 0x23c45a8dd50679 0x48c0b780930282) (w 0x6043088914811f 0x2452047c121011e 0x2fd2047c08f0aa2 0x151465f40938cc2))) (q (q (w 0xbac19c412182be 0x23bc4f089148283 0x23e04788e501da 0x249a0ccc5a11819) (w 0x10a43bd419f80fa 0x74616d8a46837f 0x7ae1d485bb1485 0x96e21380991af5)) (q (w 0x19fc65c802b141d 0x1dc43e588848523 0x1fcc23442db8ed6 0x13242068a228693) (w 0x16ac2778a5c8697 0x5e409c8d5e869f 0x11a454e856f02f6 0x13242ee43c18f22)))) (q (q (q (w 0x294c2dc83c0878f 0x46408143c18b5e 0xa84153860e8207 0x10360738aa487cf) (w 0xdca220c47d0641 0x16b42e6447d8d3a 0x34ac39f44898d1a 0x13a60778df30b72)) (q (w 0x83c3af87371565 0x173608b8c06841f 0x17163cc85c5001d 0xc6a2f0c5e9174d) (w 0x2392289cb1f0a26 0xd0419e45e38b0e 0x16cc4ad86da8c23 0x294063462b98a2))) (q (q (w 0x18e60af8b0c814b 0x330a109c2e90425 0x2392330c2eb0682 0x25ba350c8ef01da) (w 0x846b746a3824e 0x2d845f5402185c2 0x25fc3368a428d67 0x15ec4e146c38b66)) (q (w 0x26ca2bdc6990b92 0x108c22a45998b32 0x128e25187048b93 0x189234ccc4512b9) (w 0x9cc31346db884a 0x2be42e183208c4f 0x166236fc53f02c6 0x1f2c67545998a92)))))) (q (q (q (q (q (w 0x1c1604788368e07 0x2c3238fcd2b117d 0x154a3bdc43100b2 0x28cc3a089b90992) (w 0x1e661bb893c8f0b 0x79c5298b7f0f0a 0x1c5c4ea87710f9e 0x3fc0bd870f0e2a)) (q (w 0x28cc3a1478580fa 0x1dc42de81e71222 0x114426689d512d2 0x154c387870d0e2a) (w 0x1eb62d9807d02f6 0x1e7e5198df30f3d 0x25a43e58d2b0b79 0x1e7c3b5877105b6))) (q (q (w 0x3ec07586e50dce 0x23bc2d984130f5a 0x23243c288e50a76 0x150c1de47ed921e) (w 0x5343e386a107aa 0x23ba0a6c3690bd2 0x39c45d87ad01c6 0x13dc2ca85191322)) (q (w 0x1e1442488e506da 0x181403e87ed1412 0x243c46486530c8e 0x235c0f288251232) (w 0x17f42ff8037029a 0x1cac2f48ba90cb6 0x1a820a6c89b00b6 0xdc61b88cc70a8e)))) (q (q (q (w 0xd1c55a8a27077d 0x197c1b88837029a 0x17a460e8ba906d2 0xda64fc8012829b) (w 0x31821b8c371106d 0x1b440a643bd8a86 0xcbc299414d972a 0x1f1e20080088f0b)) (q (w 0x15b634e856d187d 0x53434ec6d10735 0x13c62788684829b 0x2eca412c2f906a5) (w 0x5b60b68add15ea 0xb22e8c5d10ea1 0x17642ee857d098e 0x181c4398446805b))) (q (q (w 0x111e03e8b110262 0x235a303c0250e55 0x19c4425486b975a 0x19fc4cf41018202) (w 0x185c32f83be8ce3 0x195419f43bf845e 0x8dc31386689097 0x9f43c2425384a6)) (q (w 0x402313cb950d3a 0x16f2080c3e303da 0x25a43e586e71b46 0x1cb439a80fb1262) (w 0x18c46c387b30e5e 0x16cc1a5841303da 0x1d0c69045bd80fa 0x79c2848a3317fe))))) (q (q (q (q (w 0x264c4b487710f9e 0x1c3438a871713aa 0x19bc33a82e30e1e 0x79e07f88d902f6) (w 0x1f449589c70835 0x1cb64eb8c408a13 0x1cd6329842b0c35 0x1e161758129160d)) (q (w 0x38c32f8d4d07ad 0x2c3c34e8ba9107a 0x2e523d9cb95068e 0xf6c1df483d8e9a) (w 0xbac15a8ab50536 0x2e541a3822f161e 0x1cbc3b185088537 0x1e6a15ac1ed0e1e))) (q (q (w 0x1cd43968b53022a 0x14ec27a86271592 0x19cc42488e5139e 0x9403e872b142e) (w 0x20dc0a68901172a 0x1b4446b88ef107a 0xb046a643bf8d3a 0x330407f820b150a)) (q (w 0x1a0439588e51376 0x1ecc14d89cf161e 0xefc44d8347045e 0x221c477883d106e) (w 0x37da105c6d1172a 0x1f0c52d881b14ea 0x8bc17f86090e1a 0x235c00685b3068e)))) (q (q (q (w 0x2e54105852106e2 0x1bb214dc69d0da2 0xcf45b88131002e 0xbac3c2816d0b9a) (w 0x16cc365814d0c0a 0x1f434e8cc71192 0x1a841b8829b1136 0x235c5ca820b0a42)) (q (w 0x230453540178da2 0x1fac1718377073a 0xb241618d590c3a 0x191c5d485e50b7a) (w 0x1a2400b872b0fda 0x104c48788c90c0a 0x1f40a689010696 0x2e541b8829b1136))) (w 0x1b4446b820b0b66 0x178d3a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(4,119860593524869),(6,127007955943587),(7,119860593524871),(9,119860593524883),(10,954878033323925636),(11,9187518990184791138358),(15,1333088032240345093),(16,31133566376633007601950745),(18,8412530502476195242009),(19,515044718053547161499015979150),(22,871585051812533863480403173470),(31,9335079439123485098071),(33,10551960982613777399815),(34,1144052860663341242),(44,8523413684433464918167),(45,127008962437301),(47,69823804943402543954854023),(58,1144014372185038888),(63,9335092931777203462169),(64,178283314408939000453610389508),(71,16912916633),(73,8523413693781125963953),(80,495231632795869496454140788870),(81,247718872306884616),(82,62870636581019528467644549),(84,5030510527697029477226264367079497),(86,1144050651304001589),(87,12986944728738600427537),(90,4422080338314117699579800034803847),(92,115461677160245397711233118),(94,828758550046359685),(97,69824827285535),(103,8523364151435908800665),(104,3468235600881009205267),(106,572017632325533727),(109,68312389455026564260602003),(110,9335083925129450070164),(111,4685803661178187157829537433280644),(112,572017631654445087),(113,1040455773166428295),(118,16912146517),(119,572010483016966175),(120,936859236699774985),(128,3726625148993387438100),(129,65287897924442826694860933),(130,130880867070920388507852825),(132,7859218300090709098629),(133,207993875794555023565875363844),(144,7933005276386017091719),(155,51177428023221085351094015532831129604),(160,828762948898177174),(163,8523364150336396927121),(164,8449568153646822473861),(166,136904701681718),(168,15089733919008555704326),(169,1603340297994674249),(170,51509329334359951176778211917119528966),(171,1860056471401062422),(181,117659959230615),(187,10330559509787341668357),(190,4685968442362444505105),(195,127008761307337),(196,1117003218775326857),(197,626472923960300146151321403560),(198,1139540462795194525),(199,4685896367176086364180),(200,127008962633926),(204,9335020892328060952733),(206,7969822190145161552008),(207,29319919527911915526496276),(208,1135025313866244228),(212,66196437058138960729112723),(213,572008833749540902),(216,4685909891718528237593),(218,708130115659372115451963482134),(222,62870636581021727692275848),(223,8523368653936024232071),(232,102266460979345),(235,436900847075950640),(236,68916741666351189388239046),(237,1585320400853245969),(240,1040457422299537541),(243,21103644618596734082429105023536537608),(244,17047683135),(245,572024229395660831),(247,69823399128566814393819289),(248,2150145887743282344719585862893574),(250,732948758531360015135107252228),(255,124830114095222515898785879),(258,810742502202318980),(259,1026915284316102788),(260,1026919682362613892),(261,9187518990180965597238),(263,15975128093302922223652),(265,262463237633895815541051154436),(267,41376866595266262354723307043678396441),(272,886453927976544622506294968326),(273,262474118076930293647676858374),(274,10847144912193109417990),(283,819750800968704134),(284,1035927981531660455),(285,1035923583082487942),(286,1035927981732978822),(289,3800308532600855928854),(290,1139527816062607517),(295,107),(296,8375677594009993519254),(297,41875509645274048677889035987116679302),(301,4381532849361518494536726897410193),(310,2150158271677774314972788484948017),(311,3579091732646768836616),(312,32038784983802034472189980),(314,16979918888),(318,1121523314164293729),(319,101717107875892),(320,102266259734690),(322,1441321209106374676),(324,1720444884026662943),(325,1603336999258267693),(326,1032552008740217231164765143060),(327,124830113842983000930181145),(328,567040921078029975302104744073),(329,105016045478050),(330,851279296895164548),(331,9334984841538728763528),(332,1819512527667970077),(333,9187518990183784505398),(337,11363649242107861958661),(340,1441184869329002535),(343,9371981930072179581093),(344,2072702),(346,69121924836681150685723065548819021828),(348,8523413684433464918150),(354,1135044007711441049),(355,4665489063924366819391797042790548),(357,139103590449316),(365,1445725305884565583),(370,140212620182001502745039476981979731525657),(371,127008962617540),(379,837771247731761301),(386,8523395679381877997718),(388,8377207150223629689048501349703702),(399,972894630655205523),(400,8043748802220925706402),(403,32038674262801896899411984),(408,279256165802983460),(409,127008761045158),(414,828762948898046100),(415,2810232855801530446327840670742838545204093025),(420,46525130010744942251767835077227503641),(421,3579091736498683846664),(423,436899747497435206),(427,1116994424628510761),(428,4685936918815998140441),(429,1396149423549374486),(430,1040457422434017446),(433,131407009300644),(436,8338856175002692501651),(438,8707894651365021622478),(439,124258908332187),(440,138555176706072),(449,851279847053607069),(451,1139514621251829917),(456,138551150149788),(457,4685936913318104653886),(458,279253416688271382),(460,1819512527802261548),(461,16913473632),(463,14906410421715883859997),(466,2150158270771006118244577152696351),(469,1720444884026351671),(470,1720444882952609823),(473,14093884489946221633567),(474,1607818055877165076),(475,136345280520215),(476,17047216310),(478,9187518998432269762696),(480,7140101458947501073167453675315225),(481,1441185969176182829),(483,1585320401457242185),(486,262473514794756239832910438404),(487,1540300898059345987),(488,4685909891718528278550),(489,4685936917164583174191),(490,887298196832829572),(491,896305396087570564),(492,950348591616016516),(493,124804368744580),(496,8781690634856698331304),(498,262470492295739760873408970758),(499,1612345296145489967),(502,25390246441303524251942918),(503,571996610354788228586070671494),(514,954875284611965060),(515,1026932878649892996),(516,1026937276964839556),(518,153941628231705),(521,423386198627786759),(523,16980181064),(525,49183504813245866964854251157456994308),(526,12027736550504854511622),(534,8191327264457945718919),(537,963883583378350214),(538,569517707998579934010404946054),(539,1035945575865442438),(541,1013428127752904905),(542,84628017435285879810891796),(544,8043748803320638677191),(547,534855084482157969181793132569),(550,14094852839734623526934),(551,8523427196881815806089),(552,1265581320789745743),(561,1855552871975321687),(563,1589840494832894014),(564,15053020595190753755202),(566,923326993851793540),(568,846777897297813668),(569,932334193106534532),(571,3579082729298824781846),(572,986377388634980484),(573,15436906723),(574,8080529691580627828890),(578,200118431785009),(580,115457101705612302823833644),(581,139104865665236),(582,126034501605920164077404172),(586,66196658576715274691739783),(587,4685803660875844981924644397580420),(588,116561655931021),(590,9335083938325132976273),(593,58492928527080002236423596970835386388),(596,12987985061900918005828),(598,279256163923705876),(599,13209454080476299665487),(600,1117023562760503398),(603,1076480171736342663),(604,8523427206229543993549),(609,7748727289405614060789395989651518),(610,9335183031809378451618),(617,17614157431096058850378155918396276740),(618,1013429776953188485),(621,4685909891719534927897),(623,8117414155484079988869),(628,479138676269290048863689727588864222412831),(629,10920936384940078211079),(630,1139547059999326365),(632,8052963448264860111174443603304473),(633,9150544413602230616196),(640,860288146155643045),(646,7748722306208515335563014614532116),(649,69219010019235597269770404),(658,13134568225872584286281),(659,314468809833471633322033012780),(660,554635524795084800213154865177),(666,76775054659769705311027350),(681,29319919473868719998050324),(682,5132016674573996467982646822371460),(683,108313439338637),(685,8117288054694178029629),(687,4686022481711024300057),(692,1531274456948449348),(694,8523427207879213932722),(695,14647043593583743614985),(697,1589821251701121029),(698,999917329072046233),(700,1040455223679312073),(701,5172559208745083154613084496306308),(705,1031424932129742981),(709,2031841),(710,9334881263145278742681),(712,1117016417478811854),(715,32039670540121858879045636),(716,1013427027905683604),(721,6789217066326523355284),(722,2576128490155799620174094440710188),(727,1585320401255964703),(728,436896997912944662),(732,1585320400450560031),(734,11601851324661553231374255231021361067799137820697),(735,4685936919365754150934),(736,41376907132847162643800009874454134881),(737,1013430327178879126),(738,8302007728900404772999),(740,7969930302377963323527),(741,9408812373322977894601),(742,1135024216233648262),(744,11400542751698107121737),(747,12987079838376689000521),(752,127008962420909),(753,1135023660840230941),(757,38386973864499872247554073),(759,10367398970685036765209),(761,3468379745757778141209),(762,9335034403677772824780),(763,107598382897339361951031332),(765,140204444541157),(771,8412152194057900466201),(773,1612464595372122159),(774,7748194937404919070959372553519132),(776,824258247879999636),(777,959366236432547864),(782,4095636594410358423596),(783,490947338857463852),(784,15385039471619370197028),(785,1062975420436652196),(786,972891882211819653),(788,1139542110049312935),(789,38386973832962032418611222),(790,69823657410009289765077124),(792,391842307055493139),(793,200118431744044),(795,1121518367436087494),(796,8523368657784918974599),(799,1139511872942481555),(801,65289410579971019784634500),(802,968391031027835033),(807,1648378493358686254),(808,15503483006),(812,69823399142073764716929186),(816,959367338091905177),(824,8523418197930911801494),(825,3726625148993387438105),(827,10367462027677024051225),(834,983009019209995691254937231378),(840,9335092958719869878472),(841,16980574304),(844,534855084593248318371994435718),(845,16980574334),(846,2039904),(847,1013428127551529110),(848,16913187028),(849,7969952822025367298181),(850,1139548706783535252),(856,1130507972356915350),(857,21103644608692608973194863281422131204),(860,138552492498960),(862,1040453574143418569),(863,16913473662),(865,4685909894469454905366),(866,115465033918153988346667033),(870,1013427028241260745),(871,2031712),(876,1751936540138848260),(877,8523368657784785150085),(878,1769950938648330244),(879,68010010372119423368839315),(880,7859249834636969451655),(881,1751958533056086060),(882,1823994134176776196),(883,1842008532686258180),(884,7748447747163028619411),(885,1121517267924459668),(887,1769972931565568044),(888,136901614051380),(889,15237582618667453587487),(890,3547445),(891,1134992874514653269),(892,153933305790469),(893,7859209291242790887558),(895,67962582286406772106685809587392741382),(896,8523368657784785150088),(897,1932114065640620063),(898,16912916504),(899,279256163923689480),(900,212945635140021792123253735428),(901,435579043897361968613270922093486078681105),(904,3449113),(906,3514649),(907,3547417),(908,214020291254243630300654520572190951052600703864324100),(909,1139540463332327612),(910,3350811),(911,58488181990143066294456934038170517532),(912,3468235611326772363289),(913,3547423),(917,1474612),(918,7969952822025702842501),(920,6896712543703496560642099014475796),(921,136903493230745),(922,127008023109798),(923,3547433),(924,66498890031623881197068435),(925,63475284052849770200481939),(926,1783483730447679532),(927,14942340130748496445506),(928,53171695959888906963146080612499423273),(929,1842030525603495980),(930,572010482547023901),(932,11252991316006586122306),(934,136903627563161),(937,3579091728801498013704),(938,2924855),(940,136903694655641),(943,3547447),(944,968391031363379333),(945,67),(946,63473212927221098099327446318045315116),(948,756685010740740136),(953,3547457),(954,1040455222470844551),(955,136903694672053),(956,6247608626919592062976466960687140),(957,571996610428615742775113351303),(958,68916741666347340694356100),(959,45641635600347819841929271),(960,972888033719361671),(964,136354073288905),(965,76169374120719644240347284),(966,3481897),(967,66498484090639526938181777),(968,1261054626988498963),(969,14647012049144898576388),(970,2287643984011888607252),(971,3318109),(972,1387155418434150425),(973,138548264091780),(974,1261054628464893974),(975,14906410433264178602025),(977,1878051627853185044),(979,3514709),(981,1031444175731146949),(982,1416247061962479772527814232961420093779288084),(983,30528439411059537521967124),(987,963850593599782998),(988,8117526774615312507028),(989,1261055727171215367),(990,9187509990133973196998),(992,1008886589873487968),(995,1031444175261311109),(996,16711860310),(997,3514721),(998,124809201172684),(1001,68916667739741308687400985),(1002,3481957),(1003,2080894),(1005,65289410679057909577621637),(1006,3449191),(1007,3481959),(1009,1017935026518900883),(1015,1400689311288639550),(1017,123622995615123215393153049),(1018,13134568224770857803817),(1019,1540282755714834454),(1020,15385039458423552778281),(1021,138548934582325),(1022,1148538315999994054),(1023,125909249663177),(1024,8449581680390435315848),(1025,1031448024021803144),(1026,136354073264332),(1027,16711843924),(1028,7268841412844082880644),(1034,756683907134595081),(1038,6678405983748827086872),(1040,1116993323170717828),(1041,15503769763),(1042,833265997897203765),(1043,1116962533086240797),(1046,119311306506264),(1053,9150157069393687126036),(1056,175925014814737),(1057,591805162583386717836973244550),(1058,8523413694331284504783),(1061,2810232854638395065639355520461481360818937953),(1062,125907840344228),(1064,127007083225174),(1066,262471399174598938578800623644),(1067,8523413677835724071074),(1070,1585406721173233756),(1073,75264155684704446714396840),(1077,10331311698337360715798),(1078,163),(1079,69521204585161854402232454),(1082,125908377215139),(1085,127007486189734),(1086,139103724937380),(1088,15089819494550180372486),(1089,15839568035),(1092,16979787800),(1093,108210962383546307593183300),(1094,14647097636781151133702),(1095,1135006072345108501),(1102,15369609379),(1103,28412966764657727714304022),(1104,1121514519010779269),(1105,9187469457737461080260),(1106,5111783781967674704429161278636185),(1107,127008962617545),(1108,10551960978765486694414),(1109,7969952822025367265413),(1111,1540300897656692758),(1115,139650191056927),(1116,1396172513025081391),(1117,108312969494662),(1118,127006881923171),(1119,262471399174598936929398964252),(1120,14499438108649850052614),(1123,136349240836228),(1125,1031448572972146821),(1127,136903694655657),(1128,1261037035473543173),(1132,30527332525343722908581896),(1135,1040457421494231173),(1136,127008962699471),(1141,972891882211819529),(1144,60150848751903525773131908),(1146,1008926177124515936),(1153,423386195406520339),(1156,3468379728164115685401),(1161,210023767433310),(1165,175925887426591),(1166,990910679572848773),(1168,76473782579684614330622005),(1169,240188175608655739887695306760),(1170,3579060207449779937300),(1172,855785096552554646),(1173,10920927384338228887560),(1175,1720444882952806462),(1176,3416421),(1177,3468379737509561810964),(1178,3468379737509561810952),(1179,3579060201952221798408),(1180,8032705751221024315005589015511069),(1181,12618009843414641926169),(1183,3383639),(1184,71939794170730649035915445),(1185,3383607),(1186,2547993),(1187,2287643992258225815572),(1188,16980279380),(1189,2213847999418284015624),(1190,2629913),(1191,130857387319462),(1192,1261055728110739476),(1194,1387154318989631524),(1195,1139529467276009619),(1196,12655038443398636167190),(1198,972895731307806868),(1199,1130524467246309524),(1200,1396149973036736534),(1201,2150158270771006118241827769647145),(1203,8080498149338322731155),(1204,3383679),(1205,567041827846181653771925487748),(1206,1139537711398584407),(1208,7969952822025367494789),(1209,247727118509875222),(1210,119307279958088),(1211,119302649348120),(1212,8117540287063797440665),(1213,1116962533086298165),(1214,138546988638263),(1216,3137889),(1217,4685968444013859700798),(1218,8449626720235536687237),(1219,1040457422635303047),(1220,101715093651496),(1221,64987179143083960426365063),(1222,1040457422299799716),(1223,2548021),(1224,990910679572783251),(1225,3416405),(1226,140203236540614),(1227,11363649245956488470569),(1228,1040455773166575782),(1229,31133566403653505653219348),(1230,3579091732649252192304),(1231,8523368657784919367830),(1232,9335083944373252595860),(1233,990912329042010308),(1234,8191327264457543041159),(1235,1720444884831944759),(1236,1139531116745236676),(1237,29058646064),(1238,2629943),(1239,4685896367176019271718),(1240,138550679953495),(1242,30528992813381748808515604),(1243,1116976830227316788),(1244,262470492037476332793191841836),(1246,846777897163399315),(1247,959370087072440467),(1248,27917795388),(1249,7933005284632488460420),(1250,990910129817165977),(1252,1139547059999383758),(1253,193528878342238),(1254,9335025395928627650708),(1255,136903627808952),(1256,972890232944377992),(1257,127008760733831),(1258,3416373),(1259,995412629462950021),(1261,1117002668414541833),(1262,25692699239112873404039188),(1263,119307279974472),(1264,136903627546777),(1265,3579082728199984545812),(1266,1121499673590669445),(1267,16711745608),(1268,15200572009439448866836),(1269,3383655),(1270,1720444883154198590),(1271,950360688727212182),(1272,1531270607113969684),(1275,1067471872433094792),(1277,3854113441943198152676959230550089),(1278,7969952819276588228756),(1279,16711352344),(1280,8080646798916378140820),(1281,1396185707164614694),(1282,64987179116064012466552977),(1283,27649359932),(1285,6641530511650326749316),(1286,2629929),(1288,25577694894906750154112539950533017660214971932690),(1289,972890232944361608),(1290,972894631259349128),(1291,3726481016211514793992),(1292,65894242622850078675615876),(1293,3137879),(1294,175930383663135),(1295,3579091732649990455304),(1297,3579091732649990471688),(1298,3137847),(1300,8117526774615043907717),(1302,1139514621721690274),(1303,3449129),(1304,1585320400316342301),(1305,175930383654953),(1306,828762948898160788),(1307,990910679572979859),(1308,1396149423549374502),(1309,8449599696438547423365),(1310,175930383720496),(1311,1396149973036736550),(1312,13134536697924198768681),(1313,4686022487209388245054),(1314,572024229395562527),(1316,8449599694789079015577),(1317,8449568167941815607444),(1318,3514711),(1319,1261030437598470149),(1320,175924880678941),(1321,1585320400853246025),(1322,10920927384338698674214),(1323,17614238568162113323670618696392425476),(1324,9334881264245931221125),(1325,1585320401457192977),(1326,3579091739247999860806),(1327,1396185707164639270),(1328,4685720713594532995080),(1329,1387199398496583700),(1330,23689936956),(1331,436900847075967036),(1333,279256165802983444),(1334,9297595910146922586120),(1335,69218862422775455957721223),(1336,125909249695949),(1337,124829855588569268135583817),(1339,12544240884268099321929),(1340,1787965337157812228),(1341,262463237855234218180017823750),(1342,1261048030589820948),(1343,972891882211803271),(1344,119860794826885),(1345,1017933926738911410),(1347,175930383761463),(1348,12618036868861837647879),(1349,65289669010055928265121957),(1350,1002816059322052934992117514246),(1351,1720444882952609847),(1352,279252317310844957),(1353,103367843513964111937658905),(1354,571990141716307988),(1355,1121496924677243028),(1356,1135030266232430748),(1357,238048428498961),(1358,14610298737421724516418),(1359,136904499511396),(1360,2039934),(1361,136903493492920),(1363,138542156292119),(1364,314466089898014505589604278294),(1365,3579051200253008257044),(1366,139103590695076),(1367,63171059984759941667151894),(1368,15384967400829044949012),(1371,828761849185280148),(1372,11363577184513824161817),(1373,4685855830930679390233),(1374,31133418946813199999639560),(1375,3481929),(1376,136903627448473),(1377,71333560125763489279221905),(1378,1860056471401062438),(1379,810733705035423879),(1380,8523368657785120546951),(1381,9297731017035225669657),(1382,1603411766250586180),(1383,3579082725447514095624),(1385,76473081477297478796124348),(1386,93695551328666361425813529),(1388,1720444882952634419),(1389,65289927250955564112724121),(1390,17047216301),(1391,2287643984011888607240),(1392,3394583752915957235732),(1393,1585336894332993567),(1394,12544222866021097775177),(1395,1139540462862303419),(1397,69823399088010775026008198),(1398,7785431311701242953865),(1399,127008962560166),(1403,139653010940109),(1405,1117010917370028164),(1406,812187196989031197201966637124),(1407,16711975012),(1408,9297731000541410172936),(1409,314470321470415540720478142508),(1410,1040457422433755271),(1413,2924825),(1414,8523368657784918950023),(1415,968375087236694163),(1417,9187478468785342161058),(1418,8523251547150365376687),(1419,8032705751221024314995693410861085),(1420,1441221703438245905),(1421,1135044007710490648),(1422,7969952822025031950489),(1423,1022420481855627428),(1424,1022418282630906004),(1425,136903627710648),(1426,8302021240249378193558),(1428,139650796069038),(1432,572017632124321840),(1433,626473526762809314453939830934),(1435,279245718563225617),(1436,8523368653936024158343),(1441,9371774752393350267028),(1442,136349105922089),(1445,130857387729094),(1447,1135032463845400645),(1449,68916741670855888258367620),(1451,3394583752915957219336),(1452,3579051193653321211912),(1453,1032498819066746063026261762116),(1454,15384967400829514850324),(1455,2150190453584585897409895756611588),(1456,14647012062339038109700),(1457,1139540462862303411),(1458,767607451451952784539962777622),(1462,8153897781426362400790),(1465,38386973864499874327928857),(1466,9335178527112722612397),(1467,572010485097603134),(1468,1531277205727518788),(1469,1396149973036507155),(1470,1585336894333083677),(1471,1585336894333083733),(1472,38386973864503724162400276),(1473,1860056472475123774),(1475,16644038719),(1476,136347965464671),(1478,8412688192242479177875),(1479,990912328840544404),(1480,14093884489946423025695),(1481,16710623287),(1482,16711598134),(1483,139654888955999),(1484,9335025395928627847325),(1485,1139528917520589001),(1486,119996218156275477900419097),(1487,8117540287063797440645),(1488,572010484359102495),(1489,14942159953224739758086),(1490,14094708658021262041135),(1492,1121527164602957921),(1493,564566552341255224669725327508),(1494,1261048030589820950),(1495,11437553313092724842521),(1496,14130629332913430413334),(1498,13023973324872827199510),(1500,990910129817329812),(1501,1121514518205620393),(1502,1720444884831576111),(1504,1720444882952527919),(1505,4462662491399139192998255449546760),(1507,127006881996969),(1508,4021795574921199894572),(1509,4021795576570601553969),(1510,122408425186410819356295234),(1512,262470492148165809933201719312),(1513,1585320400987488287),(1514,200118431744049),(1515,129757876101284),(1516,1135025315879510148),(1518,4685909891720205819926),(1523,129757876101316),(1525,119688342092277903713206338),(1528,972895731307823254),(1530,1071983720075550921),(1532,990910129817288852),(1533,12618036868861838041110),(1534,1121527164602982497),(1535,14094897809210108289103),(1536,4021795574921199894565),(1537,1040449725718405270),(1540,140203236311206),(1541,14094897809208564785231),(1546,33249260510085932839911446),(1548,194065480204296),(1549,1819512527466668073),(1550,127008761110703),(1551,572024229194088508),(1552,2693503884329522348057),(1555,9408956488511255027847),(1556,7969961829224622252167),(1558,2089208),(1559,4686022485557973049373),(1560,8449437547608159789189),(1561,7969961830873688367239),(1563,12544240884268099248148),(1565,3579091739248268337174),(1567,1126026915805282482),(1568,990910679573217413),(1569,3579051193653321211926),(1574,175925551824927),(1575,12544222866020157857817),(1578,8117540287063193264261),(1581,8449626707038980866180),(1583,8449581680390569533588),(1585,9335178530960543547549),(1588,972895731106570390),(1589,1121518367436087446),(1590,38386973864503722148880409),(1591,11843246591219194896409),(1592,972894631594926228),(1594,175926021529617),(1595,9187518998432538239112),(1596,1914069978505052168),(1600,972895731106242695),(1602,215426352508498191853126230041),(1603,1396185707164639254),(1604,1950128461331185702),(1606,14314894102872073764880),(1607,9335025395928627650713),(1608,1139528917520195737),(1609,972891332455989384),(1610,986407079945396372),(1611,1130525566757953671),(1612,968373436022988947),(1614,1031441426146336915),(1615,127008962543780),(1616,1071983719337238694),(1617,1040449724912705683),(1618,75264155698215245596508328),(1619,9187469458837173674137),(1620,65592084914379326806704292),(1622,1031442526463713481),(1623,534855084371945943980223701127),(1625,824256599484973119),(1628,8449559153044570308740),(1635,136903493345433),(1636,1441203012210237461),(1637,68916741666347340694462600),(1643,1040432680737775752),(1645,76473265944715673285705885),(1647,959366236768223379),(1648,15237433991081979469849),(1650,31133566520765789206003734),(1651,31133418915280303409061913),(1653,1585336894333091871),(1654,13134536697925339783204),(1658,7859258841835083341957),(1659,38386973855492675073204244),(1661,1261030437329993745),(1663,1031442526463664276),(1665,1071983720276877513),(1666,4686022490505305563183),(1670,8449599694789079015572),(1673,1130524467044843668),(1674,1116978479696093205),(1675,175930383761439),(1677,954875284611965093),(1678,8523364151435908554902),(1679,9150490364358582894632),(1680,123314344747336099095494722),(1681,13134545706772720951337),(1682,65289927187903518518485139),(1683,1022438075987951764),(1684,1261055726500126728),(1685,193520556818509),(1686,1116979029519540358),(1687,7969952817077363474565),(1688,1135017066924613713),(1689,1010265461440143036158426333250),(1692,130855843766437),(1700,999917878961954963),(1701,11363649242107862130708),(1704,824258249356419222),(1708,1648378493358686257),(1711,15089819494548301324294),(1712,990909029500002437),(1714,13134536681430517702697),(1716,10920927384338698674184),(1717,130857387704455),(1718,7932928714643804045465),(1719,11437445230550093045801),(1721,616566079173800146065191190732),(1724,4685909891719534927894),(1726,1842030525804879918),(1727,124826276812127629019258942),(1729,119688342114800850189107244),(1730,107598198429891477224464425),(1732,7859159753297432559769),(1733,4685968444013389733913),(1738,1396149973305188390),(1739,126034243319974085320417305),(1740,12618144960200965808201),(1741,262463237744567271133242507268),(1743,13134536697925339521029),(1746,12130544221903226470881691335905116169),(1747,122406174390860263425384454),(1751,1819524075560099884),(1752,1396207697866973206),(1753,1612356293946564646),(1757,732949363068065805943653335046),(1761,14610298719827592069161),(1762,1387137824704405524),(1764,1387164214124453908),(1766,1139511323186667673),(1775,1720444882952626235),(1779,138553096519884),(1780,15385039471619370270793),(1782,125909249401001),(1785,1819512527668027438),(1786,1603338098971279396),(1788,1040457421158785193),(1790,1261055726500126740),(1792,1031427681043259561),(1798,1603411766250340388),(1808,136354475008087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713683 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb446c82e30c39 0xb242d9807d0696 0x37cc3fc416d8586 0x146c15a86e507ba) (w 0xb0c0b680e701f6 0x104c33f85e50b7a 0x5b60f686310b66 0x1b9420d8a0d0f3d)) (q (w 0x2ea432387ad01f6 0x1cac0f6863102da 0x104c00b83430d0e 0xdc414d889b00fa) (w 0x232448788d70d42 0x2e540a686051202 0x82c2d985210da2 0x2a8c35040178d3a))) (q (q (w 0x2e541a1816d9646 0x1c02105c0170da2 0x79c03080770d72 0x240446483711136) (w 0x150c368869d029a 0x2e5400b8bbb049e 0x1a84472820b0e56 0x19642e040778da2)) (q (w 0x14842128ac910a2 0xd1c2a68cc70d3a 0x1dc3e48b951546 0x103422e41e7802e) (w 0x1c343e1865d005a 0x8d421481ff0c36 0x5c03b854d172a 0xa6e34e81e70b66)))) (q (q (q (w 0x1c4464890f026d 0x16cc481872b1466 0x5ec01e8dfd109e 0x369c3cf407182ea) (w 0x1c446188fd112a 0x5ec4818175007a 0x1d2c3e1802d01ce 0x5340ff876b0e1a)) (q (w 0xd1c105872b0da2 0x2e5400b80771546 0x1c634e81e70b66 0x39c26388eb02f5) (w 0x1c343e1802d0bba 0xa0209bc54d0d3a 0xe440558373053a 0x392055c11501b2))) (q (q (w 0x198c00980ab192a 0x13e426b84e50cce 0x1c5c69488688157 0x1174030802d0f9e) (w 0x4dc4b480b90156 0x8241ea81e70b66 0x17041fc83f1029a 0xcac663829b068e)) (q (w 0x8cc551832d065e 0x1b4410581df172a 0x153434e807104fa 0x9b2016c01700ee) (w 0xf2c6958489073a 0x1dc43e78283078a 0x1c5438b84510502 0x9bc1c887fb06e6))))) (q (q (q (q (w 0x39c08a80d902f6 0x2ac22e8061005a 0x25a41e789130172 0x8241ea8137127e) (w 0xcac2e083f907e2 0x8cc13e832d065e 0x181414d807103be 0x10e436586d1029a)) (q (w 0x1534663820b0e56 0x5c03b8aa3068e 0x79c34e85b3172a 0x2e5403b8cc7106e) (w 0x3b200bcaa10da2 0x197422e40018002 0x2bbc15c8051005b 0x1c62f48017063a))) (q (q (w 0xb203bc22b0665 0x124422a40ab889e 0x45c18c40b987e2 0x7b44da40d985de) (w 0x4ac1a940e585c2 0xf62076cd610a3e 0x40e0cb81030106 0x145a09bc5ab0fed)) (q (w 0x2d4a0a6c4f50a76 0x12dc22e41df8e5a 0x7fe0fe851283cf 0x17a45fe81fd06c5) (w 0x82e3688b1a8413 0xa0e403873313fd 0xc04023c04702a9 0x1d7c37a8c8714be)))) (q (q (q (w 0x1a820aac2e10746 0xad6281829b8da2 0x289464342838506 0x14cc2d481310d76) (w 0xbfe32383a30a5e 0xb8419280470645 0xc040a581f0808f 0x1bd40aa8c8705fa)) (q (w 0x55617087630ebe 0x10942a182ff0c35 0x2b044ff41f1802e 0x84c19442838506) (w 0x1caa109c763064a 0x61429942ff8d32 0x218c2128c770cfe 0xc8e2a38017063a))) (q (q (w 0x108443d86e104a5 0x1552129c65309ae 0x36c1ea43298012 0x26143bd88450f56) (w 0x20b427a814d0dd6 0x17a41418017063a 0xcae27b8a0081b7 0x5a196c9d31671)) (q (w 0x4c46d8432f9726 0x218a1a5c5330c36 0x5c18e85430ce2 0x1abc2fd8a9e86e3) (w 0x30fc18586ac8723 0xc2e34a859309ee 0x1a743298bfd15fd 0x1a9c24d88a4877f)))))) (q (q (q (q (q (w 0x36c3d5836d09ea 0x17a4436869d0ba6 0xefc4ff88070a42 0x30c42d40db95fe) (w 0xf3e00b8aa111b6 0xf3c2a88759092d 0x36c1f78003001e 0x27fc1418017063a)) (q (w 0x36e57f85e9077e 0x2bdc31643cf856a 0x1b4417384010342 0x1a741c8886d0ba6) (w 0x379a173c9ff0a8e 0xf3c4f082e70652 0x2bfc2f480db0a06 0x36e4ff8283077e))) (q (q (w 0x229c6f3818b0be9 0x2ff465280710976 0xa0c00b831d0bd2 0x15643ac8aff0d3a) (w 0x23ba06dc0db13fe 0x2a84368818b92fa 0x18d45f342e7802e 0x22ec06f84048653)) (q (w 0x196c2ff8be7006e 0x151c65284fb0ef6 0x2bfc2f48bfd05ce 0xc744ff80db08de) (w 0x21b434e8283002e 0x20443e584e881b7 0x2e5c06a8b910586 0x194c6f3856510d2)))) (q (q (q (w 0x235c48787630c8e 0x1cac00b86cb1542 0x1a74141889b011e 0x379c08681a885cf) (w 0x6845868c690f36 0x83e10781548353 0x33b408087d901e6 0xb8446b890f11ca)) (q (w 0x1d541a5439183da 0x77c1ee842b1482 0x6a408c839112ba 0x2ea4340867f0bca) (w 0x2a4442485ed05ce 0x5c170832f1542 0x36c047872b03da 0x148434e82831136))) (q (q (w 0x17945d583908353 0x204a173c5ed0cfe 0x19ac07986b5041e 0x243c47283910202) (w 0x83e0f682e111ae 0x191c10784f503bd 0x21242f682e71752 0xb841978aa11522)) (q (w 0x226c06d81ed002e 0x77e290869d0506 0x39c08e810111c9 0x11bc0ef420f91ae) (w 0x212410781a908d6 0x7b4170832f1522 0x36c44d808f0e56 0x2a840c580170506))))) (q (q (q (q (w 0xa6a0c5c6d1002e 0x27fc0c585470aa2 0x6a60b38c688317 0xcac4fe82531bcd) (w 0xcbc5488849023a 0x2a8c2a685ed063a 0x7b400b82e10316 0x36c41b808f0e56)) (q (w 0x77e14186d11136 0x379c198856b0ab5 0xef425a83a10062 0x14bc3128869058a) (w 0x6040bf81850646 0xb840f6867f0342 0x218c21283711646 0x23c35085590e56))) (q (q (w 0xa0c18e88371136 0x77c0c580db002e 0x1c45a540db8da2 0x5fe26a862480e3) (w 0x36c0c0c0251135 0xc7465285210da2 0xa6c1cd88cf002e 0x23ba0c2c72b0da2)) (q (w 0x116a0c5c39b14da 0x35ca0d0c42913a6 0x28620efc4dd0cba 0x1840c5420f8012) (w 0x1b440ef845f01b6 0x68415c840b0842 0x19fc27b84f50a22 0x62e4678017063a)))) (q (q (q (w 0x1f043db84db0ca1 0x146c18f86fb0343 0x6841eb41df8816 0x5bc0b541a18816) (w 0x337c00b831d01b6 0xfc40d080130ae2 0x1084212842903be 0x62c4b880db002e)) (q (w 0x77e2c9839a82d7 0x4c129c6d11531 0xa0e18f83f103be 0xa0e14185a10735) (w 0xa2454782870c39 0x204c1ca81ab053e 0x186c3af820d046e 0x127c25f834b1542))) (q (q (w 0x15ac42780130742 0xdc435e81310b52 0xc7430280251122 0x2c46780db002e) (w 0x8de18f83f707e2 0x118a173c3a30d85 0xcbe5508323851e 0x36c00b8283046e)) (q (w 0x8de0b5818b0afa 0x5c2be832f01b5 0x186c0f383bc8507 0x1af4640804f0ad6) (w 0x94448876906e2 0x25c446780db00e2 0x8dc0b5818b0506 0x1c639581850dae))))))) (q (q (q (q (q (q (w 0x12440f3c4d7001d 0x2a84070885e8507 0xdc430d88e90c8e 0x205c0278051059e) (w 0x224c14181bf08ba 0x8dc03887c103be 0x233c0c5897102d6 0x1c636b81850e56)) (q (w 0x205c55083a3166d 0x224c3c080db002e 0x14641ea80e70852 0x28dc27b89a312e2) (w 0x3a070c8cf10f2 0x19fc28b83f110f6 0x79a0b5c0e10c32 0x5ac028845d13a2))) (q (q (w 0x19fc4b840e181c2 0xc7407082b90f82 0x38651b88cf002e 0x382076c3f901d9) (w 0x3b451b87c10852 0x5c18e88cf0d12 0x1c341478aa081c3 0x50c073817502d7)) (q (w 0x18520c5c0db002e 0x147c33f84f7096e 0x62c01241bf8a32 0x5ac4a8418b81b6) (w 0x6d20b5c0db002e 0x176c48d88130e46 0x191c5da876b0d76 0x186c550807502ae)))) (q (q (q (w 0x1b2c09885a9109e 0x13d41b886bd1902 0x62c41f816b1122 0x39c1878129131a) (w 0x5c18e84c7037e 0x2a8203ac689119e 0x5c448816b9b16 0x5ac012418b81b6)) (q (w 0x233c06d80170316 0x1441b8861b0c8e 0x1d43de845d009e 0xae203ac0e1119e) (w 0x28dc03a80e187b6 0xc74467868901da 0x10a40d04075802e 0x28dc0768075084a))) (q (q (w 0x1a240c286d700e2 0x233c06d8017063a 0x220c01240718e56 0x3430b85210cb6) (w 0x1da41ed83d704fa 0x1d646780db0f82 0x224c4698c8511d1 0xf7425d8ba901db)) (q (w 0x19fc27a851f0866 0x1d45cf812b09ce 0x233c06d80170816 0x19fc15c4075946e) (w 0x233c00b831d173e 0xc7403a80e100ea 0x1d651b88cf002e 0x101c070c6c115ed))))) (q (q (q (q (w 0x62e061885e830b 0x6d600b88e91542 0x50c147870d10d5 0x5c3e9803f1542) (w 0xfc44d80db119e 0x6fe46780db0fa6 0x61430d41b5836a 0x13d431b8c81029a)) (q (w 0x61603a8003036a 0x1a2428c830f06c5 0x1eac4c341b58bd2 0xc3c64f41df8ca6) (w 0x13dc0ef41e78a3e 0x1d40c28b4b036a 0x1a243d581e6830b 0xf740df80ec83cf))) (q (q (w 0x10c421784f703ce 0x139c0c2840b00ea 0x3b606d8017119e 0x234c47486770879) (w 0x147c07381bf1126 0x139c27b81e701da 0x102c46780db002e 0x1d40c28431085e)) (q (w 0x23a42f7843c81db 0x5c0df889311a6 0x10c420588cf01b6 0x145c1ee8075030a) (w 0x6fe076851901ce 0x6fc2f481b50c2d 0x1d40c2805d01da 0x1d6218861a80bb)))) (q (q (q (w 0x1c439586d700b9 0xa04183856c80bb 0x196c4418bd706da 0x3b62f085e90caa) (w 0x2a640768bfd0735 0x6d61918180830b 0x1b4455081850736 0x17436b857d0d12)) (q (w 0x5c39588cf01b6 0x5c0da80da830b 0x15f41cd8aa1119e 0x13e40228c3e836b) (w 0xf843e0827b05de 0x85c47a86531ad6 0x36c00b831d1126 0x194c07640458bd2))) (q (q (w 0x1a240da804517fa 0x11636b88cf0d96 0x112076c14305cd 0x6142d085950b3e) (w 0x327a022c72b00ba 0x260a02ec2030f8e 0x284423481858992 0x6d65bb87630fe6)) (q (w 0x1aec1e482c90e81 0x1c544b487710756 0x6fe1d187630e1a 0x6fc5d681350369) (w 0x6041cd41b58746 0x1b4402286a10a42 0x6fe39588cf01b6 0x213c42d88650369)))))) (q (q (q (q (q (w 0x101423f885903cf 0x196c5f38bd70406 0x36c5fe85bb0c8e 0xe6c5508017119e) (w 0x4ec0bc42178da2 0x18b40988b64846f 0x204c3af87170b9e 0x226c1d186bb1662)) (q (w 0x80c18382811506 0x195432d8bd703ba 0x85c34e8bfd0c8e 0x1a2436886d711c2) (w 0x1b2c55088cf01b6 0x1a842f085e9002e 0x1c402286d1037e 0xd9465440458e56))) (q (q (w 0x7fc6fc81fd10ae 0x226a038c5e90bc2 0x2a820dfc70d175a 0x5c49f89690d8a) (w 0x6fc0ffc69d01b6 0x50c3958687048a 0x5bc290855d002e 0x1a742e9804501b6)) (q (w 0x1a1c12241bf8872 0x9cc038884a842f 0x4a41a685a3001a 0x5bc290855d042e) (w 0x10e434e85d301b6 0x360df872b008a 0x13dc176836f08f9 0x19540ef83830502)))) (q (q (q (w 0x17a42f08bfd1086 0xc7429d88770fa6 0x11439580db002e 0x173c29b40718d3a) (w 0xbb454188e10d5e 0x195439585e10502 0x1574218805917fa 0x174c02280db02de)) (q (w 0x5c18e84390d3a 0x29840f340598bd2 0x36c0dd80c5102a 0x1a745fe8647002e) (w 0x3143438314818b 0x15c02c867b06e6 0x1264247847f041a 0x261c4e9800f15de))) (q (q (w 0x2a0c1c188e10862 0x34038855d05da 0x174c02280db02de 0x1cac2f082810872) (w 0x17a434e8bfd0caa 0xf5c1b7873a80b3 0x16415c852b0a5a 0xa041768a8300ba)) (q (w 0x17842f48017063a 0x1c42ae88e10e56 0x11406d816f001a 0x2ff432a84390ba6) (w 0x101464f40598d3a 0x16400381dd113a 0x60421c800d00e2 0x3406d869d0e56))))) (q (q (q (q (w 0x2182003caa10da2 0x1c4411b885b0bee 0x18bc3b6876f1262 0x3041ba8669078a) (w 0x7941ed80a1137a 0xcfc15f806100a6 0x335c05e85e504ba 0x2f1c03b82d30caa)) (q (w 0x5bc13982790456 0x1cac1a686d10872 0x2a8400b83a301b6 0x1d2006c69d000e) (w 0x1665d483db0462 0xc1438685a91705 0x98c030804f02f6 0x197c3cd82310862))) (q (q (w 0x44c2ae80590c8e 0x168c0738129024a 0x174c022816f001a 0x1cac1a686d10872) (w 0x2a8400b83a301b6 0x1a72006c69d000e 0x3402cc72b0412 0x3c1074007800e)) (q (w 0x5c18e83b8801b 0x2a82003c0070d96 0x36c00b8ce10b66 0x2eb43868b930d3a) (w 0x17600b80db0286 0x25440bc80e90add 0x1d8c54e81ff0e1a 0x225c00b80db0286)))) (q (q (q (w 0x30ea030c007107e 0x2a82038c5ab0b02 0x1c4030858901da 0x50c02e883f0b62) (w 0x1a7406d8007002e 0xf7c0da405d8f92 0x212448788e516b2 0x1c00b8aa100fa)) (q (w 0x1a745fe864701b6 0x94022853b0da2 0x1cac06d805d0a42 0x1b4444d40258d3a) (w 0x2fac2ec4025804a 0x1f543e2856f02a6 0x1e944c98135099a 0x30dc5708b5713c6))) (q (q (w 0x212202ec3e30ec6 0x240437b805d01f2 0x177421f8d7880bb 0x16cc38687c302f2) (w 0x14ec4778143051e 0x1b44550805d100e 0x1c022801700b2 0x1e012869d01b6)) (q (w 0x235a012ccc902e9 0x1c02280598a9a 0x235a02ec6d111ca 0x1b44030c6a10a86) (w 0x17402280070a06 0x11623385d8800f 0x128a02cc05900c1 0x1ebc4ee405d8b0e)))))))) (q (q (q (q (q (q (q (w 0x1c6326898280c3 0x7cc03040758992 0x1de1bb8a6a80c3 0x16ec1d88bb515c5) (w 0x263c6a540a18276 0x1d7c5d740bd975e 0x88c52f40c19026 0x32940558d02818b)) (q (w 0x1a2400b831d084a 0x113c4fb8be68157 0xbe400b831d06a6 0x1a2406d816f000e) (w 0x112c32e8b4a82a7 0x6d617a83688303 0x11740d0801110ae 0x37b40a98181065a))) (q (q (w 0x61c1a9844f11be 0x17a434480ab114e 0x1c17c816f063a 0x23ba055c0db002e) (w 0x14642be839b0646 0x2a8436880db002e 0x50c2d9893282a7 0x39c1cd818191de)) (q (w 0x5c205842502a6 0x2a8427f86d101b6 0x186412a802c82a7 0xc741a981530c2a) (w 0xbe406d816f002e 0x2ac2048689000e 0x1f8a016c013000a 0xc74451851b05ee)))) (q (q (q (w 0x54e27f8689002e 0xa6c4cc82550779 0x5bc00b831d06a6 0x54c00382f901b6) (w 0x1a2400981b5005a 0x185432e81d8805b 0x54c212829a82a7 0x2ea41cd40ab8156)) (q (w 0x2541fc845f0cba 0x1b4421284290342 0x5c18e8353005a 0x5bc344800705f2) (w 0x190a0a9c0ab01b6 0x186411882551a5e 0xd4c05581531046 0x5bc00b831d005a))) (q (q (w 0x1a2400382f901b6 0x2b2c550402d830e 0x36c00b8007100e 0x9541a940ab8da2) (w 0x12fc25a861b08ba 0x1c17c816f063a 0x14bc34480db002e 0x32040f84153884a)) (q (w 0x53462080d707aa 0x1f342b58aa10dd6 0x10944cf852f02a6 0x54e33f81e3000e) (w 0x50c0d0c3d11541 0x2ac0a9839b11de 0x1c06d8017005a 0x604550402d8da2))))) (q (q (q (q (w 0x39c05c840b084a 0x36c00b8c711146 0xb41f886d10736 0x23bc323816a8173) (w 0x2e433f84f51752 0x1b441cd80db002e 0x19fc070852e8173 0x31dc12a89990c36)) (q (w 0x1a2405c86a1084a 0x5b2016c6d1005a 0x5c18e802d06a6 0x1c17c80db02de) (w 0x1b4402c86d70da2 0x2a9c4b9402d8872 0x36c3688007002e 0x196c06f836c8173))) (q (q (w 0x2ff44708b050f36 0x1b4444385e903c2 0xbe400b831d06a6 0x5bc29d8689000e) (w 0x6a439640df81b6 0x5c18e80050006 0x13d429d80db02de 0x250c5d78aa0800b)) (q (w 0x21a409881750e1a 0x39c08a879b161a 0xb400b800716a6 0x13d429d80db0da2) (w 0x212405580df000a 0x1f2434e80b90da2 0x1c0d0839a800b 0x36c00281430da2)))) (q (q (q (w 0xd343954005802e 0xfcc545884c800f 0x168462a401789ba 0x2ae27a843a805b) (w 0x2e4205cc75f147d 0x4744fe40c18182 0x167c29c873881b7 0x31c43dc856081bf)) (q (w 0x54e20f8cae81c3 0x2f9a094c1290e55 0x1caa0b5c6350f56 0xbbc395411b8236) (w 0x6066bf8a0682db 0x1caa0d0c99315c9 0x57c60141a993ca 0x6ee1c4872a836b))) (q (q (w 0x1caa0dfc1f70e55 0xc5c39541dd8626 0x786494872a83bf 0x1caa0f1c3150e55) (w 0x48c39541e78686 0x7c618c872a8247 0x4b20f9c31b0e55 0x494395412d85f2)) (q (w 0x44e089872a824b 0x1caa087c10f0e55 0x47c3954117822e 0x4ae095872a823f) (w 0x1caa0fbc30f0e55 0xd0439541fb83f6 0x826175872a83ff 0x1caa107c2ed0e55)))))) (q (q (q (q (q (w 0x7f43954217870a 0x806100872a83fb 0xd52101c2030e55 0xbe4102422385f2) (w 0x956186872a840b 0x1caa13cc3110e55 0xe2c395427b871a 0xa0e4bc872a84fb)) (q (w 0x1caa147c4710e55 0xe0c39542b994b2 0xb9e54b872a857f 0x1caa175cb1d0e55) (w 0x2adc39542ed8c8a 0xbd63c5872a85df 0x1caa17bca2d0e55 0x2c7c39543059686))) (q (q (w 0xc36590872a860f 0x1caa187cb990e55 0x2e34395431196b6 0xc564b8872a8627) (w 0x1caa18bc6290e55 0x30c439543199932 0xc8e374872a8637 0x1caa196c2f91971)) (q (w 0x33d4395432f8ec2 0xcfe51a872a8663 0x1caa1a0c9c50e55 0x354439543439a4a) (w 0xd362c1872a8697 0x1caa1a9cb330e55 0x207439543559b9a 0xd96700872a86c7)))) (q (q (q (w 0x1caa1b4c58d0e55 0x18fc3954245848a 0xdc6465872a86df 0x316a03fc2f900fd) (w 0xbe44b6437385f2 0xe1617c8a0a8707 0x1caa1c4cd890e55 0xbe414a438b946e)) (q (w 0xe36352872a852b 0x1caa18fc31f0e55 0xbe44474391937e 0xcf619e872a8773) (w 0x125206ec0dd0e55 0x184c39543bd85f2 0xf3e17c8ac6877f 0x1caa0a4c1490e55))) (q (q (w 0x2504395405b80b6 0x5060a0872a87a3 0x1caa047c08f0e55 0xbe414841998332) (w 0xf86330872a8523 0x1caa1f7c7770e55 0x184439544018e0a 0x36606c872a881b)) (q (w 0x1caa20dca290e55 0xbe44b544218b9a 0x10a62f0872a85f3 0xa8a185c30b0e55) (w 0x2ae2217c3eb13e2 0x6c218c50b0cea 0x15c40d6401b803a 0x6b653e88d4803b))))) (q (q (q (q (w 0x172a21ecc5509e5 0x782225c4f50a72 0x114429341e183fe 0xdfc0dc8cfb166e) (w 0x13c2227c5890b02 0x1dac3b7893f0e22 0xf145288dae88c7 0x16cc39f8a9d08c6)) (q (w 0x240a233c5890b02 0x1cf43dd8a791746 0x28cc527839d1b5e 0xb6c22883c514a2) (w 0x1d92233c5b308ce 0x25a43e78b7d1a56 0x2944386871708a2 0x3a4481446f9466))) (q (q (w 0x11f6616891688e3 0x242c231868508de 0x1132231c471118a 0x11364b4893f0262) (w 0x39c3fd883b122d 0xfc42cc80df1146 0x1b7c2d485c71736 0x14fc008838b1a92)) (q (w 0x13d4366401189ea 0x13d429f8c4087e3 0x11bc36b88c688df 0x4429f84f51852) (w 0x170c22085328023 0x14fc21d85c502ce 0x1a7c592800e82cf 0x59a21dc4270a7e)))) (q (q (q (w 0x461f8801109ea 0x35c34f85c30025 0x4600883f10a7e 0x145c1ea815f0875) (w 0x14fc6b0811110da 0x146400883f109ea 0x1642008c4f50a7e 0x4600886d70156)) (q (w 0x2ae0a785b519c9 0x258a06bcd2b1539 0x1f141e484a90b5e 0x65a088c76d0f0e) (w 0x59e045854502be 0xf5608c810d08d9 0xf14643835b04e1 0xd6e1d187730ebe))) (q (q (w 0x117a1f8c1fd0c05 0x1f7c6d9443b9502 0x23bc36888ec8883 0x28cc52885a488df) (w 0x4c41ca447f878a 0x9ec08d81e28913 0x1106220875a891f 0x292a0b6c16d03c5)) (q (w 0x153c4004495823a 0x125e64e887515da 0x3224dc4910b4d 0x17f422d84930966) (w 0x13dc33f854f07ee 0x125c64e887515da 0x115404583d68927 0x2741b9449788be))))))) (q (q (q (q (q (q (w 0x21d41eb83db08b6 0x22ac1fb82eb193a 0x1a221b9c54f0926 0x3c2c98495058a) (w 0x22ac24b84d70922 0x124c5248875193a 0x164c48a83f70a9e 0x29242488373001e)) (q (w 0x124c455849709ae 0x21d41fb8c9d0a9e 0x1f3431a836c86e7 0x1a2448a436d8b4e) (w 0x27c331862304b2 0x13dc2c98c5f0052 0x138c27284d706da 0xfdc22d84550922))) (q (q (w 0x26a41b6409f86e6 0x96665683f71736 0x254014829118bd 0x95c102429187ee) (w 0x117c331860284af 0x33fc1fb80290066 0xa41c285308053 0xa627a8cff06e6)) (q (w 0x1a2415780170409 0xac48a884d0d96 0x169c24d884d08be 0x109412c80290ad6) (w 0x4604f83f70022 0x21bc69c82570cd1 0x1fc3c480330976 0x26a44d086351392)))) (q (q (q (w 0x20d404f83f7122a 0x5e00888ed06e6 0x5c014c2cb1229 0x1b5c129401787ee) (w 0x4400b8005086e 0x200c2d34011813e 0xbe433f808d0ffe 0xf3c1de8c5f1342)) (q (w 0xdcc1fb80110006 0x13e44c2812c8023 0x4428b851f0cfe 0x3a008c37307ee) (w 0xf643ff808d1926 0x264433f84f7065a 0xfdc43a85171476 0x135c53740178022))) (q (q (w 0x13e4006832d07b2 0x172204fc3f710ea 0x17f2096c00f09ae 0xf5c1ed84550cc6) (w 0x21d404f8c5f022a 0x5c2cf8595025a 0x10ea04fc3f70022 0x5c2ca809f0522)) (q (w 0x11ca008c3f70022 0x19fc006812d06e2 0x4a44fe8c5f0656 0xfdc008831f10ea) (w 0x145c271836c802f 0x11b423983d908aa 0x4418f887507ae 0x29fa00bc01707ee))))) (q (q (q (q (w 0xc5204fc12d09ba 0x5a096c3710cfe 0x4409683f7013e 0xfdc4d48914802f) (w 0x7dc301409f802e 0x29fc04f86890cc6 0xc7c43a812d08f2 0x4400b84f718be)) (q (w 0x13dc006401187ee 0xd64483401789f2 0x4b62278466813f 0x94e10682150961) (w 0x95e68682790d59 0x1cf41ce8ddf0789 0x25a452884631466 0x17643e787c30ee6))) (q (q (w 0x211c36389170b66 0x226412b857d0b42 0x17f41f886790cfe 0xfdc48a86350596) (w 0x242c281843912ee 0x1534476854911ee 0x371212bc0110a72 0x17643e786f501ee)) (q (w 0x211c36389170b66 0xfdc16585a103ca 0x23dc281843912ee 0x14e42a688ed0a92) (w 0x24542be82570022 0x94212cc0110a9a 0xa5422683c5072e 0x2484019876d1166)))) (q (q (q (w 0x1d2c4ea83590d5a 0x241448b86791a4e 0x1fc36385fd0ef2 0xdcc1fb89150c6a) (w 0x23dc281843912ee 0x14e42a688ed0a92 0x79412c82570022 0x442a680288067)) (q (w 0x1872008c3f70066 0x10437340298556 0x10610081f08067 0x1e3a03fc5bb0759) (w 0x9d444d42518b3e 0xf740f2843084af 0x96607f85fd0bfe 0x20e041815f0329))) (q (q (w 0x110a023c0ff008d 0x36ca13ac3df099a 0x2a5213ccbbd0542 0x86451f429186fa) (w 0x31bc5434295875e 0x143c240873085f3 0xc7e083842e862b 0x1a2c3358acd0d59)) (q (w 0x23545fd88ec8657 0x9c05b8280865b 0x30c433402788d6 0xdb636489170187) (w 0x10321d6ce0d0d59 0x48c48e851f1012 0x16041a743af87c2 0x25c04c803e869f)))))) (q (q (q (q (q (w 0x23544ef89a4807f 0x251a1dec15f0a42 0x1e7a1ebc13b0762 0x95a1edc8d10dca) (w 0x64019436586ca 0x1b6200cc4490886 0x2122019c135027e 0x13ac1ed43f18bc6)) (q (w 0xfde3b987170e6e 0x28c40398b61162d 0x1c543e5817b02ea 0xfa41f586b280e7) (w 0x12c222440d895a 0x204a217c06b0097 0x2ec435b44318e46 0x10ee5408456886f))) (q (q (w 0x78a132c26504ad 0x7f412b444f8d02 0x115634181e283fb 0x231a22bc8510c85) (w 0x4862a281210686 0xd2a0b6c10f02d9 0x57c463434382c2 0x1154299446d82b6)) (q (w 0x11560af819b00a6 0x95a239c67d03c5 0x98412b40898112 0x1484651845684c3) (w 0xb243a144578a8a 0x35f41e283cb073a 0x1fbc4b043cb9466 0x21a4368886688f3)))) (q (q (q (w 0x12465ce873c8903 0x124e46386d10f35 0x12e2006c0130019 0x15140a9449588d6) (w 0x96e2a2825a82a7 0x9e224bc3a30c55 0x73c0814279854e 0x6e07e801a8207)) (q (w 0x95a07ec35104ad 0xb6412b42d785ae 0x6fe0df825685b3 0x95a1a3c34704ad) (w 0xb4c12b42dd85ba 0x25e04b825685a7 0x95a04dc09b04ad 0x24412b409d813a))) (q (q (w 0x21604282568123 0x95a046c08d04ad 0xd1412b41fb83f6 0x9fe13f8256868b) (w 0x95a113c22704ad 0x8ac12b42298452 0x8c611882568457 0x95a117c22f04ad)) (q (w 0x25412b41f983f2 0x8b61168256812b 0x95a003c00704ad 0x98c12b425d84ba) (w 0x95e12f825684c7 0x8ea11cc23f0471 0x8fc103423b847e 0x81611f8204840f))))) (q (q (q (q (w 0x88a12fc23f1049 0x3e402e4223847e 0x8fe0fe860080bb 0x3f62a380fd0d11) (w 0x15141a8c09d08b5 0x126e0358d9a88b7 0x128e10481ff0711 0x6cc0d1856f02e5)) (q (w 0x7244f68855153a 0x293438687231022 0x2a4c37985b10f6a 0x16d4000890f1192) (w 0x2f742418005120e 0xe6c09e83a90d86 0xfdc40989ec82e7 0x7b42df863110aa))) (q (q (w 0x1d1400889010bce 0x16455183ef068e 0x22d4361817311ae 0x24641ac83a917ba) (w 0x448788c90d96 0xe6c29086a1027a 0x35b20b9c005120e 0x16ec63641a3868a)) (q (w 0x17742db8d208367 0xb4c14044838bbe 0x291443344a985b2 0x2f2436384c9122e) (w 0x16141bd866b122a 0x1fe45bc8a410fea 0x1d8c4c989310c42 0x12b60f683e311ee)))) (q (q (q (w 0xf8c08885b90749 0x44648588670f8a 0xe96495849b14a9 0xddc1bd857f0221) (w 0xddc1bd81108937 0x1f5431987f48223 0x126c08885690f4a 0x22343f2837b07c6)) (q (w 0x133457e41118202 0x22043c1811108c2 0xe945af878707c6 0x3cc1bb837b0e5e) (w 0x10bc08081071216 0xf8c4858377074a 0x1cbc080810701e6 0x12c12541118f0e))) (q (q (w 0x12e3c3872f00d6 0x165c69085d105f9 0x306c26684a105c6 0xf8c6b48449088a) (w 0x41c372888103da 0x18ca035c10101e6 0x36143fa841d08c2 0xb8c17e874f0faa)) (q (w 0x92e0f683e304d2 0x1d3c3ea88bd1481 0xaa4112426987c6 0x103c4828269132e) (w 0x102c36e87270eda 0xe9410686e51836 0x1f9444087830496 0xf8c0f6804b111a))))))))) (q (q (q (q (q (q (q (q (w 0x3cc083872f0222 0x8963b1890b0202 0x1e943a7895514ed 0x348457e8d230faa) (w 0x22043c1843f044a 0x7b4025806b0202 0x1cbc3c3811107c6 0xbf2035c7631216)) (q (w 0x1e9437a87d51aca 0x165c69085070f52 0x1ac22182750992 0x1e1c088804b1102) (w 0x7b41f1890b0ec6 0x12e2568101020e 0x34b4213822d15b5 0x2742a281610336))) (q (q (w 0x27422e406b868a 0x2734614843c8223 0x89627a85a10a72 0x1e7409c81330e31) (w 0x894471831f16fe 0x1f2c50e8baf1166 0x1c5c39186f51326 0x202c40887730ebe)) (q (w 0xea4462890b1026 0x3bc1bd8377122a 0x1472125c745108e 0x238c27a83ff024e) (w 0x124a093c46b09da 0x26009800f0012 0x3e066804d0191 0x8d414081a70925)))) (q (q (q (w 0x1a0426140138466 0x4c419d8339072e 0x25a449f822f0612 0x861d18020809b) (w 0x15ea064c9d718a9 0x112c06487fd0b2a 0x2540468492819b 0x8ce0fd83e0834f)) (q (w 0xe1211ac43517e1 0x1c34442699882 0x98c17884a884eb 0x284a154c3450346) (w 0x100c17642f187e6 0x47c0fd81f285fb 0x23c461984928613 0x4ac45082e6863f))) (q (q (w 0x8340f28256874b 0xffe1a3868887e7 0x2fc211ac4f50469 0xc12029c04f00a6) (w 0xadc11d440383fe 0xbcc0b18b0f066e 0x99411e82608477 0xade00088dc847b)) (q (w 0xcec19c850104c5 0xb6616c8264866f 0x124a207c18b1161 0xada0acc15d02b2) (w 0x1b2c47d840f198e 0x103e36888f882bb 0x23da19fc1fd067d 0x8bc131415d82ba))))) (q (q (q (q (w 0x306c1cc8d94883b 0xcdc13043998592 0xcd4149825c84c3 0xcde2a683fe8527) (w 0x30021ffc5b31511 0x179c2928df51116 0xa040df8264884f 0xcca114c22900a2)) (q (w 0x16c1e843338456 0x7f430143d18c6a 0x8a6114825c885f 0xa7221acacb1231) (w 0xb5e0fc80a705ae 0x7e632081f90bfd 0x110e04480910925 0x6fc147444585e6))) (q (q (w 0x8b40b281408893 0x9f4224449b84fe 0x574474427d84fe 0x3cc282801882bb) (w 0x204420873c8033 0x6c3c881390f26 0x3fc14287990ec6 0xa1632082d68037)) (q (w 0x20ba16bc1bf05b1 0xfec22b42d982ba 0x8c4212809d08b6 0x253c0d1423186ba) (w 0x8ac13141a3845e 0x73c3c7435d85a6 0x1060dd80408893 0x2b0a0ddc20f1505)))) (q (q (q (w 0x115e13d82010c82 0xcc0b8872503e9 0x5840f0401f803e 0x51e27281468067) (w 0x48c355845505fd 0x36920b8c53d0682 0x164c00441e180f2 0x14f40918c7083eb)) (q (w 0x27450a42ff89ea 0x72c06981a488ab 0x2c3c22140d3839a 0x10720d2c22f0552) (w 0x7e466d41cb85ba 0xaa638d8aac83f3 0x107616f8cb315b1 0x110e2db83cb1a41))) (q (q (w 0x16b426683cb08d1 0xe1c1ea81c48797 0x2f9c60e80e30932 0x38e436863b0bd2) (w 0x18d40718d1b17cd 0x38e430869110fa 0xece58183b31371 0xf561a383451069)) (q (w 0xf0203bc2e300ed 0x1dc438882e38f96 0x10fc1f3445b8ede 0x26e438b87dd02f6) (w 0x1aec2648813101a 0xdec58189831662 0x2c8a1f3c077031e 0x6c3ce443f868e)))))) (q (q (q (q (q (w 0x1dcc38b86f51326 0x177413787cf0f8a 0x1ac41a401b81fe 0x8c1e64499887e) (w 0x2cc426583268047 0xe8c2db898307a6 0xf144d68046879b 0x1d2023c3a301de)) (q (w 0xfac03040758b6e 0x204c15080b880c3 0x16dc32686bb1662 0x2aec43340b98746) (w 0xf406242a18da2 0x1f3c5da8a230ebe 0x260c2418b030956 0x37cc4dc8bcd0992))) (q (q (w 0xdec1d180771afa 0x110468240c5952a 0xb8458188b90436 0x18d42f481f88437) (w 0x51443341f990da 0x1d6a220c8c514f2 0xa5401e804918f2 0x1841f18441007b)) (q (w 0xa343ab404985c2 0xb841f18049064a 0x7e447f40498746 0x1f9c10d89050092) (w 0xa7c05c873f153a 0x2a5403b837b018a 0x161436888c51216 0x1261d1857d0afe)))) (q (q (q (w 0x55426487cf0905 0xddc1bd8d7d1372 0x642ea8bc080c3 0x1d7c1ca8abf1026) (w 0xa5410c803d0eb6 0x18405c8d211102 0x3cc282804705f6 0x231448585210092)) (q (w 0xe8c2bf85850da2 0x2c0c1e640198542 0x1262128534807b 0x1c0402484c70efd) (w 0x2f3424f803d120a 0x242c2e98df31372 0xe8c35782e1118a 0x14ba01ec37b013a))) (q (q (w 0xc427d81c30aee 0xd443be8ccb0f12 0x27421282310e02 0x297c1f983008093) (w 0x204c160875f0dea 0x37cc5e686bb1662 0x1244828b030436 0x2a5403b837506f6)) (q (w 0xe8c17088c51216 0x86c4824061813a 0xdec1bb8049007a 0x2354030804706ea) (w 0xa8441a801913be 0x1b4446285030a42 0x1a6c2be857f0b0a 0xb2a00cc6d11166))))) (q (q (q (q (w 0xc0c47f83dd03ca 0x275407f8d9716ba 0x26aa01ec3c50eda 0x177403c87cf05a2) (w 0x2f34264874704de 0xdec6f989b90dde 0x242c5c38077007a 0xb8a01ec0ff118a)) (q (w 0x1aec40988110e2e 0x219c22d83c91ab2 0xe9c07f8b8907ce 0x1fc43638917007a) (w 0x1b4448588c50e7e 0xe9c03a857f0b0a 0x23543638917007a 0xf62bf85850da2))) (q (q (w 0x191c58181a31209 0x26e45e684c91306 0x242c4bd837b1be6 0x34a023c077118a) (w 0x2cc440982a50e46 0x126133864b0766 0x122030c86d0349 0x1c7443380758b76)) (q (w 0x231448581af1a42 0x11c03b8061120a 0x643638917170e 0x3162bf85850da2) (w 0x192c06285b70309 0x1b1c48b8b87008e 0x1b4400c8061120a 0x25ea023c57f0b0a)))) (q (q (q (w 0x1b1c48b890b1afa 0x13243248982818b 0x16ec1d940d38b6e 0x183c3ef8867101e) (w 0x105413582670c96 0x11c44080c5043a 0x18448280d31a42 0x643638917170e)) (q (w 0x161436888c51216 0xa1466d40478afe 0x31643688ff0c6a 0xf41ea80471069) (w 0xf636888d50032 0x2d741818dc90045 0x302c257402393aa 0x11e3e787e11026))) (q (q (w 0x55636886c703d1 0x26e46be80231381 0x1dc2c2857f1a42 0x132c16880d48047) (w 0x1d1c433801b094a 0x16dc0c7837b0dde 0x245c462890b0046 0x55403b84390d8e)) (q (w 0x1b4401e849901fe 0x191c65040238032 0x9b448280d5045e 0x219c2dd801b0092) (w 0x15fc0d78d210e3a 0x245c462890b0b0a 0x3fc03b84390d8e 0x92c433401b8932))))))) (q (q (q (q (q (q (w 0x1aec2658819018a 0x6c2db864d1306 0x554011829f070e 0x1b1c48b803d0932) (w 0x21b42be86d10032 0x159c39088668033 0x78200dc2e10b5a 0x2e8450f837b01a2)) (q (w 0x8e2dd80ef07ae 0x1efc2ee8d7d14c9 0x163c2db84c90172 0x8a01ec3a3117e) (w 0x219c0608ba1054e 0x6c01e8487099a 0x245c462890b035e 0x324441a88d50d8e))) (q (q (w 0x1c200dc01911c6 0x25ec1bd8d7d1b5e 0x16dc26487bf0f2e 0x231448588bf0b1e) (w 0xdec1bb83268047 0x1f2c1e283c914b6 0x27b440988110ee6 0x13445e1403d8b5a)) (q (w 0x12646a881913b6 0x1dcc3ee860b0189 0xf4409880d053e 0x1ac201ec90b13da) (w 0x2bec34b86550776 0x138409389210cd2 0x8bc39a88050c76 0x3bc1ba803d120a)))) (q (q (q (w 0x12416e88670752 0x1b1c48b85650b5a 0x238c648883511aa 0x2ec3258326807b) (w 0x1244c1837b06ee 0x242c2dd80ef1742 0x324441a88670752 0x1c647186c7122e)) (q (w 0xddc03bc2a70c39 0x3bc5d0898306f6 0x1c443385bb0752 0xf40118461099a) (w 0x6bc46a801b1166 0x15f400c86c7122e 0x1e24331818c8037 0x22cc54a845d06ea))) (q (q (w 0x26440738d1f1386 0x14e45dc802d044a 0x6c43686c7122e 0x1b4400c88e30afa) (w 0x2a1c03987708033 0x8e31a86688037 0x1b1c01ec827122d 0x64039c84700e3)) (q (w 0x27f440240198da2 0x309c2e580cd087a 0x2e643684f50a72 0x21a205dc0191229) (w 0x39c1a388b507ae 0x3162be86eb139e 0x34844dc871d00e9 0xea41bd837701a6))))) (q (q (q (q (w 0x1d62c2857f01de 0xfc447281af10d2 0x243c46480c5024f 0x2a8446b8005120e) (w 0x2c6c4e78126818b 0x232446b8aa1018a 0x3160028907121e 0x199c3a58a6304ad)) (q (w 0x3204098845d02ae 0x270c2498bf100a6 0xb841488849022a 0x16a40738aa1116a) (w 0x2c4c3758c41066e 0x14e436854309ea 0x1abc21a843f1169 0x15f402988e51542))) (q (q (w 0x2c6c5914127818a 0x6405d80c5024e 0x238424a88048033 0x7b41da8d228177) (w 0x1e5c60d8ba0818b 0x49e45f858f0992 0x55624384cd143d 0xea406a80291841)) (q (w 0x1c8c0218dba8053 0x10e39388130e6e 0x1dc37782890182 0x23fc0f680290586) (w 0xea446a807d1216 0x245c077837706f6 0x159c36389050176 0x55409384650aca)))) (q (q (q (w 0x231448580ef06ee 0x16a436389170a06 0x6446a807d122a 0x55c4f4418590ce) (w 0x63e459813105c2 0x89460188ff01ce 0x245c0c280111772 0x642be85a90d8e)) (q (w 0x6164828847122a 0xa2406081ed0085 0xb0c03b88ff0dde 0x15942b380290176) (w 0xddc0aa812708ca 0x16ec07783a906f6 0x23144858c2d122e 0x1af446a807d0a06))) (q (q (w 0x219c00c8905030a 0x21542438a1e8053 0x1c5c1ed4043824e 0x4e409980778ee6) (w 0x159c4f684371026 0xddc06980430d1a 0x16ec03e80ef0752 0x30b448b88670087)) (q (w 0x2314485801911aa 0x39205dc0290a06 0x22cc28b85e707ba 0x89429c88ff01ce) (w 0xa405d80111772 0x13d400c857d108e 0x21f447f4029922a 0x1f44a58a1703ca)))))) (q (q (q (q (q (w 0x2ee07b837d11aa 0x2ee429c82691805 0x6bc27a816f0176 0x245c023847e8177) (w 0x1c5438b86c70ee2 0x242c46a807d02f6 0xf7406240c1918a 0x4429c88ff0a2e)) (q (w 0x3dc05d89050182 0xa42c4858106fa 0x245400c857d09ea 0x17a431a82588053) (w 0x1c3c47f89d51326 0x3fc46a81ad0ce6 0x277407888d88177 0x7b4125892f15b2))) (q (q (w 0x22060c3a901fe 0x64431a88a7031a 0x206427280c111fe 0x3bc1d48375166e) (w 0x1b1c48b842501fe 0x2e2448280bb10ce 0x161c42386c7122e 0x6448a802911c6)) (q (w 0x204c082873c8177 0x2c0c06a82890586 0x306077837b06ee 0x1614363891710ce) (w 0x2ec48588c50afe 0x6448a802911c6 0x245464880728053 0x1ce014883511c6)))) (q (q (q (w 0x12e2e985210095 0xb3c06a40bb91aa 0x29c469c88190c8e 0x101410283750892) (w 0x2f9c48b803701de 0x17a443e86c70c6a 0x140c48a80bb11fe 0x189205dc86701ce)) (q (w 0x124c09888b3155e 0x328c31c8533019e 0xdd45698545084a 0x219c07785bb0752) (w 0x15f405d86c7122e 0xa441a89150032 0x2ee0398587108e 0xa240e780e31165))) (q (q (w 0x1a2c3238819134e 0x2dd469c844314b6 0x1f144058a71071e 0x2ac420282050eda) (w 0x79448b83dd006e 0x21f4363863517ce 0x235408088ff0bd2 0x231448580190afa)) (q (w 0x140c0148835122a 0x2ec0398587108e 0x33c0c78d1c81c7 0x23fc1fd832881cb) (w 0x2b4c68e80e508da 0x219c07785bb06ea 0x2ec07186c7122e 0x20d448a80190afa))))) (q (q (q (q (w 0x281205dc9050052 0x1d434d40e3839e 0x161c48a88c51216 0x1d643380bb00e6) (w 0x137c236825b0a69 0xb3c4dc8819093e 0xddc58180d50586 0x174c077837506f6)) (q (w 0x21b448b88c51216 0x23544ef86c710ce 0x642be852100ea 0x15fc0148835122a) (w 0x1cc2c388470b0a 0x1b4448340298176 0x1d60148073800a 0x1aec58182c90785))) (q (q (w 0x1dac4098443151e 0xe8c52f89430ebe 0xacc11c40bb842a 0x39c375880681cb) (w 0x25a420e40f18afa 0x348c0b28c810fa2 0xf7424988b51336 0x31044c880210b52)) (q (w 0x13d4589814d0a76 0x1b4443688e5106e 0xa4078857d1542 0x201a010c0750032) (w 0x15f401080f1994e 0x10c43440218052 0x240441b801111ae 0x1b44464890f11ca)))) (q (q (q (w 0xa403a8aa1035e 0x15f407880210032 0xe1411a40218052 0x1bac6208011079e) (w 0x239448084f50a76 0x273a021c0050da2 0x10c36888e5058a 0xf7407380c48087)) (q (w 0x23943fd814d0dd6 0x15f401080430da2 0x8603a80290032 0x16142bf80c110d1) (w 0x1b4441b890f1192 0x2ec48c40439542 0x15fc3a686cb116a 0x243c02187630b0a))) (q (q (w 0xa403a80210da2 0x8634e80198032 0x2e002800b0475 0x6601080190d9d) (w 0x861e4894d0359 0xa62b78b6102f1 0x235440c89db0ea5 0x1d64b383208087)) (q (w 0x31a429885771009 0x167c2ca80088177 0x3342cf80088183 0x21b429c80b90896) (w 0x11d420f843a8173 0x256064809507f2 0x219a062c3a919ed 0x33600c80c98366)))))))) (q (q (q (q (q (q (w 0x5ec153813303c1 0x1dcc38b83c902ea 0x33ac1bd80450f9e 0x219c07783a90b76) (w 0x3c646a88c50032 0x78439e879302f1 0x1dcc38b8a1d054e 0xdec1bb80450f9e)) (q (w 0x3bc1d485bb19d6 0x3c407d80eb10ce 0x23dc462890b0032 0x3c641a847d11aa) (w 0x1d2080c82708f9 0x124c299811501be 0x3344598c2915f6 0x2e429c8917012a))) (q (q (w 0x21b4080884709ea 0x245c062886680eb 0x238c07f89150d8e 0x3c400c8075012b) (w 0x23da03ac8f7106a 0x1c648a884700e2 0x1b1c26483cb122d 0x1dc43e789150bbe)) (q (w 0x67c0bd87150e2e 0x242c00c88d500fa 0x2f445940c5918a 0x2454125822515b2) (w 0x245c43383a90b76 0x31400880b911fe 0x1c403a88f7106a 0x2f660c8cea8173)))) (q (q (q (w 0x2f43e7813900ed 0x219c23e807799d6 0x242c00c88d500fa 0x273448a40c5918a) (w 0x39c07580c50a72 0x20d427a80710172 0x2e0203ac07511ee 0x1d404a40b98752)) (q (w 0x1d647b88350032 0xafa04ac86d0501 0x21b417b40c590da 0x37e43683d8819b) (w 0x18b2078c86d0641 0x21b466d410190da 0x4564368352820b 0x742093c86d0989))) (q (q (w 0x21b412d413390da 0x40e4368102829b 0x9a0aac86d1385 0x21b41d7402790da) (w 0x616436831e82cb 0x4a0c7c86d0451 0x21b4149401390da 0x245436a80748347)) (q (w 0x1a542b886ac80eb 0x35bc381875c834b 0x1b5403841c38762 0xd140304071922a) (w 0x14d433f818680c3 0x10942a28161019e 0x19fc3c481ee819f 0x7464ca8c090ffa))))) (q (q (q (q (w 0x40a0f0cc911229 0x26e2081c2c709fa 0x19b43e2864b0342 0x1141bd837701a6) (w 0xea40f58b770bb2 0x219c0d0c5bb01de 0x78403a41e991c6 0x640f481e180e2)) (q (w 0x245c46a890b118a 0x7a647b8c2d120a 0x1e240f7c6350319 0x4640aa81110efa) (w 0x324404e8545021a 0x135c20f8110821b 0x51453c41198a8a 0x133c38541458296))) (q (q (w 0x2ed40ab85db0ed6 0x23fa0fcc5bb0746 0x1e9c28641ef83de 0xfac3a5875112d2) (w 0x51444681ef0546 0x23142b281f90296 0x16ec1d182e11216 0x3bc1bb837b06ea)) (q (w 0x13f42984219922a 0x117c1de83f5118e 0x8643c488050b9e 0x10e400c80e31032) (w 0x324447188b30a8a 0x4640778375021a 0x1c40358867122a 0x23dc48b8075013a)))) (q (q (q (w 0x133c4f6870a821b 0x176c3b588131032 0x2ed40ab835b09be 0x13b4086813108da) (w 0xdec1bb89150e7a 0x16ec07783d306ea 0x231400c89170746 0x22cc17081af1216)) (q (w 0x23dc038806b10ce 0x1ae61680750232 0x67422e87db02a9 0x206404c84e5039e) (w 0x280c4a1876b1632 0xc7417082150446 0x43603a854500e2 0x117208cca9b1031))) (q (q (w 0x1d42a284d7083e 0x27b405783b2833b 0x1dc432489690f96 0xb3c63a80d50ed6) (w 0x14d2057c3a90b76 0x206404c814d033a 0x3bc1bd8377015e 0x434459816110ce)) (q (w 0x242c4628019122e 0x1d42a288f700e2 0x30b448281e900d6 0x16ec554406b8b16) (w 0x1c8c38c8c4c815f 0x41c079814b0ee6 0x2ed41bd83770f9e 0x3bc5bb85d91702)))))) (q (q (q (q (w 0x242c46289170b76 0x238c43380f38742 0x1c40d7801903c2 0x1ac03a80611166) (w 0x235402588f7185a 0x5469c404b91ee 0x30745f381050f8e 0x21f431a81ef0c2a)) (q (w 0xdd432388b30d22 0x3bc02280f3122a 0x6bc35785bb0752 0x11f447f85e911c6) (w 0x238c02588ff11c2 0x1ac038801903c2 0x562c5886711ee 0x11ac0c884d703b1))) (q (q (w 0x2bc26386da8097 0x12c29a813108da 0x22cc1d889151922 0x1c400c8917019e) (w 0x1ac43384250a8a 0x12e47b8075002a 0x186212854503a1 0x15e43ba817f118d)) (q (w 0x328c21280610096 0x1d403580150a8a 0x12e0d0881e802b 0x18610882790499) (w 0x2ba035c94d0795 0x6cc43440718762 0xd1c1cd88b51232 0x21a203ac9cf0da2)))) (q (w 0x232447289190342 0x1d403986d1049e 0x273a039c69d13ce 0x12c41540758416) (w 0x20a441c882f00ea 0x1cc3b188331062 0x25c6d7000a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(2,2040039),(3,136901613223976),(4,14631420108),(5,9187446923794593243177),(6,119860929085644),(7,7674638256168252833927),(8,15369674953),(9,69822218365786768201179268),(10,16644759605),(11,117112150016204),(12,14429167669),(13,21103644608685959512225079749274443796),(14,121508518396059),(15,49183464248426962298819205536252354581),(16,74960779792986060580134932),(17,1139541562978074800),(18,96724396164720463477678102),(19,515045625116864774940935815313),(20,983009018693486864887382687748),(22,9335025395928023670917),(25,968378385771470900),(30,1144050651303944221),(31,76472970765273749857050711),(32,8449410521610939695156),(33,74960780162308171616534553),(34,4685968444013859799102),(35,1945624864925425743),(36,5030582340310521850520689164664857),(37,628948803522244945504520020008),(38,1022608294705032899583736995880),(41,623997043549638452678849110056),(44,138555176984648),(45,127008962437172),(46,7140250064340820585500926894383129),(47,69823804943402543954854023),(48,945894399795930544750801002504),(53,382498484063743525541990775110419872129065),(56,38386973855489925824372758),(59,172881056634402422045382380290175204999176),(63,1720444883153936415),(64,178283314408939000453610389508),(65,64986551926765506207555719),(66,79723788034088),(68,84121834545192),(70,110510113611816),(71,16912687156),(72,84121834528808),(73,8523413693781125963953),(74,12483674284),(75,84122371432488),(77,110510650499112),(78,110511187370024),(79,76170812710006029229154329),(80,4685909887870237401113),(81,247718872306884616),(82,62870636581019528467644549),(84,5030510527697029477226264367079497),(85,255046177048793809618980880415),(86,1144050651304001589),(90,4422080338314117699579800034803847),(92,38386973864503724162146324),(93,74961370777936233655132310),(94,38386973855462985776152584),(96,121510330744989),(97,136347965382711),(98,103915527053364),(100,9150157071045102067737),(102,139100905914420),(104,3468235600881009205267),(105,4685936918815461417022),(106,572017632325533727),(107,980554900497293909560847351874),(108,959370085729984564),(109,7969952819276588228761),(110,9335083923479846879284),(111,116008275722372),(112,5030592245342030360152408532910228),(113,64987179102553213584441489),(114,1035927981732978729),(118,4685909894469454848025),(119,572010483016966175),(120,981902929958609095),(126,136903627317288),(128,8523395679932774531204),(129,38219686411665389194155528105957163153),(130,9335115471767049961629),(132,7859218300090709098629),(133,207993875794555023565875363844),(135,84122639949876),(136,7969930299079226761256),(137,86321663205428),(138,76473819184913245789143092),(139,117107988783156),(140,1950194987757453353),(141,86321931657268),(143,84122639835188),(144,614083246664772770601980952628),(145,117108257234996),(146,86321663090740),(147,1139548709937668268),(148,117108525670452),(149,117107988668468),(150,21103644608692004916113417892131971089),(153,12483698833),(155,1540284404982276118),(160,828762947891413044),(162,14647012062339440762884),(163,1040449724912705681),(164,8449568153646620778548),(168,15089733919008555704326),(169,7933032307332046069895),(170,968384434159108228),(171,1860056471401062422),(172,100615582834820),(174,123159664861280),(178,8117540287061985271860),(179,7933005263191407755399),(181,9335092958719668560078),(182,846777895284269108),(184,9335020892327255416884),(185,1135044001133748249),(187,10330559509787341668357),(190,4685968442362444505105),(192,38387195225429859092643900),(194,534855084593230303423527796868),(195,127008761307337),(196,1117003218775326857),(197,1008876141962518583),(198,1139540462795194525),(199,56221839806623085169639464),(204,9335020892328060756020),(207,29319919527911915526496276),(209,57128534202866953104949288),(210,1139540462795194523),(211,110510717607976),(212,1121499673590276148),(213,572008833749540902),(214,10331293683938851233812),(216,4685909891718528237593),(217,4685909894467307167769),(218,8523364153085175996551),(221,1017933926738911284),(222,62870636581021727692275848),(223,95118829191208),(225,314467903397424378231124205599),(229,8523224525000294858792),(235,436900847075950640),(237,1585320400853245969),(238,846777896962129972),(239,828760198978109492),(241,846777896961998900),(243,136901614297140),(245,572024229395660831),(247,9335169514413761994852),(248,846774597487591476),(249,846777896022474804),(250,1139532216055480524),(251,101715899752500),(252,1416241615949024700820823981246511362743648273),(253,90718635196456),(254,125905154768936),(255,101717107744820),(256,125905692565556),(257,125905155432500),(258,774709854475821097),(259,1026915284114505769),(260,12282388532),(263,12550823988),(265,767554863178799545422083964932),(267,139100906020916),(272,886453927976544622506294968326),(275,100617059360808),(277,127005338427432),(278,100616522227752),(279,127005875298344),(281,7859137218253643218984),(282,69521204589672051367919750),(283,1261038134314082312),(284,1035927981531652137),(286,69520023849405603923410984),(287,1031448572635545640),(289,3800308532600855928854),(290,1139527816062410804),(295,107),(296,64382863906313925882445969),(297,9150657026126594252839),(298,103916265316404),(302,828759099600830504),(303,833265996822650921),(304,6789226069126456344616),(305,828759099600601128),(306,828759099466383400),(312,32038784983802034472189980),(314,136903693598760),(317,139100905775156),(318,1139511322648936488),(319,101717106917416),(321,8117540287063797211188),(324,1720444884026662943),(325,1603336999258267693),(327,846777897297674292),(331,9334984841538728763528),(332,1819512527667970077),(333,16711860436),(340,9335115476717939425444),(343,9371981930072179581093),(344,2072702),(346,16711860309),(347,123159530176599),(348,9334881264244320411700),(357,139103590449316),(361,11879702568),(363,828757448319205416),(364,123159664394264),(365,1445725305884565583),(366,11879456808),(370,140212620182001502745039476981979731525657),(371,1121496923536261172),(373,7969952822025031721012),(374,968391031027605556),(375,828760199582089268),(376,1031443075682607240),(378,76169374120717993496444980),(380,314466089565865014876189204505),(382,8449577176787116400692),(383,968391031631585332),(386,9371774752391269875764),(387,1022420481855488052),(388,6936804518167793008680),(389,626468995025186888999563993140),(390,1022418281489924148),(391,9335025395928627650612),(392,1032498819066385770107799896116),(393,8412688192242478899252),(394,6896712543703496560643748416135188),(395,1139542110049198132),(396,968358592548855860),(397,8449437545957482864692),(401,7748326147773932134452),(405,107603732989098573951705156),(406,103372308125991632708026390),(407,968391031362986036),(408,7859258841833204129844),(409,127008761045032),(411,1121513418693992488),(414,828762946817654836),(415,8449437548705657290792),(416,990910129816936500),(417,968374536943902772),(418,101717107744808),(420,46525130010744942251767835077227503641),(421,824254949345116212),(422,1031424930250530868),(423,436899197473046557),(426,1139511321576022068),(427,1116994424628510761),(428,4685936918815998140441),(429,1072094461326869549436589277206),(430,1040432680737505320),(433,5608481308422950846488),(434,1031427681042202664),(436,9334881253798960111668),(438,1139547060266786871),(439,1139511871331786804),(440,1031448572971753524),(441,125908377215129),(449,1139537709519003701),(452,7859159753297231028276),(453,990910679572701236),(454,1139548706783264820),(456,959370087072161844),(457,4685936913318104653886),(458,279253416688271382),(460,122112945239815046927032358),(461,16913473632),(463,14906410421715883859997),(466,9187446939737511731252),(469,1720444884026351671),(470,881489781753644313157145493540),(475,136345280520215),(476,1134990674685763605),(479,959348643239198744),(480,7140101458947501073167453675315225),(483,1585320401457242185),(488,9335124485017309970484),(496,959367336950964276),(498,262470492295739760873408970758),(502,25390246441303524251942918),(503,136903694671924),(507,71947041400352655986627024470765936658),(511,103367843513969610435272711),(512,16911859736),(513,9371770232298968088628),(515,1026932878649892996),(516,1026937276964839556),(518,11601851323299759088815664106909089642689622908948),(519,16711942240),(521,423386198627786759),(523,16980181064),(525,8117526774615043514420),(528,1135024214086041652),(531,487343506729481704610435086698211244015682),(532,127008962355252),(534,8191327264457945718919),(535,1062975419294580776),(536,3137823),(537,963883583378350214),(539,38387896201690913341390870),(546,824257148368265256),(547,534855084482157969181793132569),(548,66498484090637877402304657),(550,1860122995680338007),(551,1022420481855356980),(552,1265581320789745743),(554,7969952819276588195880),(555,76473007492139706985095220),(557,794789545334485120562950823961),(561,982999348172499781774869766169),(563,21103644608692004916113428338297774105),(564,15053020595190753755202),(566,1117010915356762244),(567,1753174),(568,423386195674996755),(569,1130506872912248884),(571,3579082729298824781846),(572,38387896201690914952224790),(573,15436906723),(574,2031742),(575,53171695959886790715772456505453125661),(576,30),(578,200118431785009),(580,680077632284786726),(581,139104865665236),(582,126034501605920164077404172),(583,9334881261495541506100),(584,46525129998359798723265975957856706585),(585,9798992004),(587,4685909891718863839254),(589,968374534258720808),(590,9335083938325132976273),(593,959370087005102132),(617,17614157431096058850378155918396276740),(623,8117414155484079988869),(658,13134568225872584286281),(660,554635524795084800213154865177),(666,76775054659769705311027350),(681,29319919473868719998050324),(683,108313439338637),(687,4686022481711024300057),(697,1589821251701121029),(698,999917329072046233),(709,2031841),(728,436896997912944662),(747,12987079838376689000521),(757,38386973864499872247554073),(761,3468379745757778141209),(771,8412152194057900466201),(774,7748194937404919070959372553519132),(782,4095636594410358423596),(783,490947338857463852),(807,1648378493358686254),(834,983009019209995691254937231378),(840,9335092958719869878472),(841,16980574304),(845,16980574334),(846,2039904),(848,16913187028),(849,7969952822025367298181),(863,16913473662),(865,4685909894469454905366),(871,2031712),(880,7859249834636969451655),(881,1751958533056086060),(882,1823994134176776196),(888,136901614051380),(889,15237582618667453587487),(892,153933305790469),(895,67962582286406772106685809587392741382),(896,8523368657784785150088),(899,279256163923689480),(900,212945635140021792123253735428),(904,3449113),(906,3514649),(907,3547417),(911,58488181990143066294456934038170517532),(913,3547423),(923,3547433),(926,1783483730447679532),(927,14942340130748496445506),(929,1842030525603495980),(930,572010482547023901),(932,11252991316006586122306),(934,136903627563161),(943,3547447),(945,67),(953,3547457),(964,136354073288905),(966,3481897),(970,2287643984011888607252),(977,1878051627853185044),(981,1031444175731146949),(996,16711860310),(997,3514721),(1002,3481957),(1003,2080894),(1007,3481959),(1009,1017935026518900883),(1017,123622995615123215393153049),(1021,138548934582325),(1026,136354073264332),(1027,16711843924),(1040,1116993323170717828),(1046,119311306506264),(1062,125907840344228),(1066,262471399174598938578800623644),(1070,1585406721173233756),(1086,139103724937380),(1092,16979787800),(1103,28412966764657727714304022),(1108,10551960978765486694414),(1111,1540300897656692758),(1115,139650191056927),(1116,1396172513025081391),(1119,262471399174598936929398964252),(1120,14499438108649850052614),(1123,136349240836228),(1136,127008962699471),(1156,3468379728164115685401),(1165,175925887426591),(1168,76473782579684614330622005),(1169,240188175608655739887695306760),(1170,3579060207449779937300),(1176,3416421),(1177,3468379737509561810964),(1178,3468379737509561810952),(1179,3579060201952221798408),(1180,8032705751221024315005589015511069),(1181,12618009843414641926169),(1183,3383639),(1185,3383607),(1186,2547993),(1188,16980279380),(1195,1139529467276009619),(1196,12655038443398636167190),(1199,1130524467246309524),(1204,3383679),(1210,119307279958088),(1216,3137889),(1217,4685968444013859700798),(1220,101715093651496),(1221,64987179143083960426365063),(1224,990910679572783251),(1225,3416405),(1230,3579091732649252192304),(1235,1720444884831944759),(1239,4685896367176019271718),(1240,138550679953495),(1243,1116976830227316788),(1244,262470492037476332793191841836),(1253,193528878342238),(1255,136903627808952),(1267,16711745608),(1269,3383655),(1270,1720444883154198590),(1271,950360688727212182),(1277,3854113441943198152676959230550089),(1279,16711352344),(1281,1396185707164614694),(1293,3137879),(1294,175930383663135),(1303,3449129),(1304,1585320400316342301),(1305,175930383654953),(1308,1396149423549374502),(1310,175930383720496),(1313,4686022487209388245054),(1314,572024229395562527),(1319,1261030437598470149),(1320,175924880678941),(1321,1585320400853246025),(1323,17614238568162113323670618696392425476),(1325,1585320401457192977),(1326,3579091739247999860806),(1328,4685720713594532995080),(1331,436900847075967036),(1337,124829855588569268135583817),(1340,1787965337157812228),(1341,262463237855234218180017823750),(1347,175930383761463),(1348,12618036868861837647879),(1350,1002816059322052934992117514246),(1351,1720444882952609847),(1354,571990141716307988),(1358,14610298737421724516418),(1360,2039934),(1361,136903493492920),(1365,3579051200253008257044),(1366,139103590695076),(1374,31133418946813199999639560),(1375,3481929),(1378,1860056471401062438),(1383,3579082725447514095624),(1386,93695551328666361425813529),(1388,1720444882952634419),(1390,17047216301),(1391,2287643984011888607240),(1395,1139540462862303419),(1397,69823399088010775026008198),(1403,139653010940109),(1405,1117010917370028164),(1408,9297731000541410172936),(1409,314470321470415540720478142508),(1413,2924825),(1418,8523251547150365376687),(1420,1441221703438245905),(1425,136903627710648),(1428,139650796069038),(1432,572017632124321840),(1435,279245718563225617),(1442,136349105922089),(1447,1135032463845400645),(1449,68916741670855888258367620),(1451,3394583752915957219336),(1457,1139540462862303411),(1462,8153897781426362400790),(1465,38386973864499874327928857),(1467,572010485097603134),(1469,1396149973036507155),(1470,1585336894333083677),(1471,1585336894333083733),(1475,16644038719),(1476,136347965464671),(1479,990912328840544404),(1482,16711598134),(1483,139654888955999),(1486,119996218156275477900419097),(1488,572010484359102495),(1490,14094708658021262041135),(1494,1261048030589820950),(1498,13023973324872827199510),(1500,990910129817329812),(1509,4021795576570601553969),(1510,122408425186410819356295234),(1512,262470492148165809933201719312),(1513,1585320400987488287),(1514,200118431744049),(1516,1135025315879510148),(1518,4685909891720205819926),(1530,1071983720075550921),(1532,990910129817288852),(1535,14094897809210108289103),(1546,33249260510085932839911446),(1549,1819512527466668073),(1551,572024229194088508),(1552,2693503884329522348057),(1556,7969961829224622252167),(1558,2089208),(1559,4686022485557973049373),(1569,3579051193653321211926),(1575,12544222866020157857817),(1585,9335178530960543547549),(1588,972895731106570390),(1589,1121518367436087446),(1604,1950128461331185702),(1606,14314894102872073764880),(1607,9335025395928627650713),(1611,1130525566757953671),(1617,1040449724912705683),(1635,136903493345433),(1637,68916741666347340694462600),(1651,31133418915280303409061913),(1653,1585336894333091871),(1654,13134536697925339783204),(1659,38386973855492675073204244),(1665,1071983720276877513),(1673,1130524467044843668),(1674,1116978479696093205),(1675,175930383761439),(1680,123314344747336099095494722),(1681,13134545706772720951337),(1683,1022438075987951764),(1685,193520556818509),(1688,1135017066924613713),(1689,1010265461440143036158426333250),(1692,130855843766437),(1708,1648378493358686257),(1711,15089819494548301324294),(1712,990909029500002437),(1727,124826276812127629019258942),(1729,119688342114800850189107244),(1733,4685968444013389733913),(1740,12618144960200965808201),(1743,13134536697925339521029),(1751,1819524075560099884),(1761,14610298719827592069161),(1780,15385039471619370270793),(1790,1261055726500126740),(1808,136354475008087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2713683 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f40cf806b02f5 0x1dc434406b8992 0x232448c806b01d6 0x13d4223807d049e) (w 0x1b4446b853b0da2 0x1ce368839b0096 0x3fc03e806b159d 0x1b4448c88c911ca)) (q (w 0x279c039804b049e 0x6400a89ff0d3a 0x2a52025c0150d96 0x30442487fb01ee) (w 0x1b4448c8053116a 0x7e440d4053866e 0x11e422e868d0136 0x135c20f837b06ee))) (q (q (w 0x14c07788b70276 0x243c5cb8869116a 0x1d8c2a186d11232 0x2e44344053866e) (w 0x239448c83b9172e 0xe6c368805300d7 0x1f8c2e740538da2 0x31ac634899105e6)) (q (w 0x21243518bd90926 0x174c48c88690e8a 0x97c27a85431852 0x140088aa308f6) (w 0x1b4403580530da2 0x12c36880190736 0x543688837002a 0x21a2025c0150d96)))) (q (q (q (w 0x246448388b50386 0x3f400286d10e9a 0x5402586cb0d3a 0xdf444f40158032) (w 0x72415680b08033 0x34ac45f8567038e 0x242c46285b108ee 0x1c8c3e186fd0b6a)) (q (w 0x1ed449f80791182 0x24dc20985f31266 0x4f42da89091276 0x2314482841110ce) (w 0x23dc00a88d511da 0xe0c48a404b906a 0x1b5400a88ed0096 0x1b54710404b922a))) (q (q (w 0x14e48a801511da 0x211c02983b70031 0x6641a801511da 0x114442a893f115d) (w 0xea46fe86c30e1a 0x1ae000813d124a 0x1cf46d7864b02f9 0x1b60368a790dca)) (q (w 0x242c462806b10cd 0x23b441a8019035e 0x1a4c48a869b002a 0x4dc6994019922a) (w 0x106449f87cf02a2 0x24d4386871708a2 0x18c036406b82f2 0x34ac1f68d2280c7))))) (q (q (q (q (w 0x1ed43e787d907fe 0x3ac07f81ed07ee 0x1ed439181cc80db 0x18c0408a890076) (w 0x3bc035837b06ee 0x1b4433813d0752 0x242c4628383120a 0x3ac07d80530872)) (q (w 0x3fc471801111fe 0x23b448b804b0032 0x1b3c48a8835002a 0x65200cc9150d8e) (w 0xee04b84df1042 0x5448b80c311d9 0x14e1a2804c8097 0x982031c5b30301))) (q (q (w 0xd141178339088a 0x20640e7803a80d7 0xdd43e185a114b6 0x219c07786f3122a) (w 0x16cc00088e3023a 0x5447688d5122e 0x6402588b3068a 0x206201dc03d108e)) (q (w 0x208452d80910396 0x2414029806b0f86 0x16cc00c83450076 0x235402588b3122e) (w 0x2af201dc01511da 0x2e82029c07b09a2 0x37a035c4d1059e 0x349c27c801700be)))) (q (q (q (w 0x21f401f84070a3a 0x208405382050026 0x94426f81c1038a 0x219c0358819039e) (w 0x235402588b3122e 0x168447683750076 0x2b448a848b023a 0x6401e8847002a)) (q (w 0x366450d89ec8027 0x1f0c42e8bd310aa 0x219c1d486f301a6 0xf40008013120a) (w 0x245c48588c511aa 0x1b82009c01511da 0x37c49084230cc6 0xb406d867b002e))) (q (q (w 0x238c4ba8c8f12ae 0x3bc0008915108e 0x5447688670e8a 0x4c21c89170032) (w 0x44714013985a 0x4e00986ce8033 0x1f2201dc71f0bb1 0x401ec013002a)) (q (w 0x17e36880128097 0x21a2036c4e10011 0xf4009805f02e6 0x1ce0008806807b) (w 0x4a03ac8070025 0x246201ec03d13fe 0x11bc18e805f1362 0x331c45a4015802a)))))) (q (q (q (q (q (w 0x4c01e801500be 0x12c03a80130d96 0x2f341e3873e8027 0x5aa00aca3116fa) (w 0x16740fa403d91c2 0x39c2be8bb88097 0x124202fc1750bb2 0x58c24940759466)) (q (w 0x54c681840880ef 0x40429a8af7097e 0x1514001815f036a 0xa6423f4079884a) (w 0x5842014081802a 0x4c3788170812f 0x26c2368c688137 0x13d41a082fd0096))) (q (q (w 0x26e009808f0a7a 0x29e009827b18c5 0x1f3c30e87731465 0x176424f837f06f2) (w 0x15f40258a67008a 0x24145c38062815b 0x128c1ba801300b6 0x105c36880c31166)) (q (w 0x11bc158801306e6 0x5941b688b280c7 0x5742a5859b0da6 0x26c009846f00c6) (w 0x6ea031c013011e 0x8fc3d580950026 0x17a421488e10666 0x14540f8408f8026)))) (q (q (q (w 0x124a04dc0130d5a 0x126c19f8149022e 0x2be009820904fe 0x9ec187868303e1) (w 0x21f2058c0130252 0x4c31a803d0616 0x16844af80a6807b 0x30600982748173)) (q (w 0x85446b807d1601 0x14483853b0182 0x4448a8063106e 0x612067c9150d7e) (w 0x8240f383a50016 0x14ec06080cf116a 0x302067c013122a 0x14840318835105a))) (q (q (w 0x28c40148a9c81b7 0x25a438887cb13da 0x1dbc3b880e901ea 0xdd41e2801b0ed6) (w 0x34c053809b108e 0x2ab448286790d02 0xe8c31a808f085e 0x105c3b181fd1216)) (q (w 0x30200dc0130022 0x6c48b40298a76 0x2bc01488b30d8e 0xa434980cf01b6) (w 0x18c444401b819e 0x29844334029819e 0x245c014807d042a 0x33c01e89050d8e))))) (q (q (q (q (w 0x23e00d801111aa 0x12426381330cd1 0x195c43385bb148a 0x1a2c34b8805020a) (w 0x29c0c6804107fa 0x1684094827b0332 0x1b1c48b86350052 0x22cc1048011019e)) (q (w 0x9a020c013011e 0x29144028133098e 0x1a2c34a869707fa 0x245c31a86ad17f2) (w 0x4e453d40278d8e 0x299c05e819f0c96 0x2064013857d008a 0x74c2dd83a900d6))) (q (q (w 0x2314485806310ce 0xa42e9801b00fa 0x1b1c48b801111aa 0x104423803d120a) (w 0x23c459820901ba 0x202013c013019e 0x11c0308b7d1462 0x25a43c687710f9e)) (q (w 0x1c4c38a871713d6 0x34c52b40498e1a 0x16ec1d4813914ce 0x39c013837510ce) (w 0x124527817b175a 0x245c4828041108e 0x242c06786c7007a 0xa400d807d118a)))) (q (q (q (w 0x33c349801111aa 0x231a00dc0cf0da2 0x85c08b82d3031e 0xd9419f8149019a) (w 0xd64459820904fe 0x2412013c01303fa 0x4c0fe802710fa 0x23b403188350d26)) (q (w 0x9e23e89150036 0x242c231834f1539 0x2e2014c5b3118a 0x307a01ec0130252) (w 0x1cf453d8daf0d1e 0x2944519817b151a 0x24e43e787730e2e 0x16cc209846308e2))) (q (q (w 0x1a6c03e88c51216 0x235431a803d108e 0x442e985610022 0x6c4768063106a) (w 0x24543498027122a 0x68c1168420804f 0x7f41048365067e 0x1afa020c013000e)) (q (w 0xe6c002890706b2 0x6c3e48041116a 0x1060138063106e 0x18646b8ce710d1) (w 0x6c3e480410022 0x20dc1cd8005120e 0x9a008c02700c6 0x25a008c0110da2))))))) (q (q (q (q (q (q (w 0x20d200dc0130246 0x2aaa013c0131312 0x8c4158363098e 0x9742498317021e) (w 0x39c01a82d3031e 0xc341ee80cd042e 0x18d4556842f060e 0x8e00981fd0022)) (q (w 0xd624980910479 0x4c01380230801 0xdc403c84928047 0x10600985e91946) (w 0xe7a031c0130801 0x2b9c04a4081802a 0x10a432a8255011f 0x4434883d110fa))) (q (q (w 0x552048c0130c6a 0x11b405d85330632 0x2134165867f07f6 0x25e0098545155a) (w 0x25a45018b8915b1 0x206458c876b1286 0x80c23683a301c6 0xc8a04dc013012e)) (q (w 0x55407884fd034a 0x26427282f108ba 0x2be00985450c6a 0x19403785bb0e11) (w 0x280c12382e915b2 0xe544a18969145e 0x2c64167876b0ede 0x95423680af1032)))) (q (q (q (w 0x25c0f2820303ee 0x174c0208905042a 0x19600989170746 0x9ec0f886811559) (w 0x1f3a037c0130236 0x33ac057c66f1912 0xf7c3d140b983d6 0xe7c040873f0f8a)) (q (w 0x2ee1d18b770b0e 0x161c05cc0b910cd 0x44471806f108e 0x64c065406f842a) (w 0xb5405b84d90206 0x73c22481050012 0x7ac05785d8816f 0x1ac40c80b70afa))) (q (q (w 0x241410a88d50b76 0x18d42f681ef10ce 0x11b412a81f70402 0x244482806f0406) (w 0x2be00988b3122e 0x6dc1ef84cd0919 0xde439f861f0f8a 0x29440408a330176)) (q (w 0x2ddc2c38a87073e 0x541cc40818746 0x250c51787cb0492 0x2043b5876f0ee2) (w 0x794057884701a6 0x2354482821500de 0x245c1d180650122 0x18c471890b1166))))) (q (q (q (q (w 0x8c3b180110bda 0x1ec167892280cb 0x194363840080df 0x33404740658026) (w 0x46c04d407b8caa 0x1044828215122e 0x20600985d30d8e 0xdd422e816d02a9)) (q (w 0x7540d5809909ca 0x4c2a285d30b76 0x48410a808110ce 0x245c0208203120a) (w 0x174c20086c7012e 0x73c04140418026 0x241410a806f1032 0x2d8c249857d0d22))) (q (q (w 0x9ec247836f0406 0x4446a811b06d2 0x2e2037c0130c6a 0x161c3638917042a) (w 0x1bc423801111c6 0xf44214807a80df 0x18d403789050d22 0x194459804100c6)) (q (w 0x23b400980230022 0x4400c4023906a 0x21c0de40198046 0x8545ff8d588047) (w 0x306c1cc83610756 0xe8c1278a3d078a 0x2dfc1a440418fe2 0x18d413d82a880cb)))) (q (q (q (w 0x4c0fe857d122a 0x1b1c064891680df 0x1be037807b922a 0x1832011c7890045) (w 0xb2438385a912d2 0x8403e8c970e1a 0x8c46a8563035a 0x206414f82d50166)) (q (w 0x8042498b37020a 0xe340ee831b01ce 0x6343568b630746 0x18d413d836f122e) (w 0x448a88ed0d8e 0x238c0b785d30afa 0x4c0d7890b0022 0x25a43b880408043))) (q (q (w 0x2f3438687151286 0x17642eb8a5300ca 0xd5c010807a8047 0x640b788b300de) (w 0x238c2c380c88043 0x84423847d0022 0x100200cc8b30032 0x64010c0130da2)) (q (w 0x1be00888068083 0x19c3af804709a5 0x1c343ca81770b0a 0x4ec0d980a315aa) (w 0x243c5cb8869158a 0x24641d18b77042a 0x1b443658007120e 0x1bc00087c91646)))))) (q (q (q (q (q (w 0x1d8c5ca8013000a 0xf02023c0410032 0x4ec5da81570e1a 0x243c5cb886900cf) (w 0x83451c407b8746 0x2e94143825d1372 0x1dc41e483c50582 0x1c3438a894312d2)) (q (w 0xe8c2c28d210fe6 0x2a8403d80588103 0x1bc36580c10da2 0x1fcc4a2839880f7) (w 0x20e2c28d210e7e 0x2d5c3e78737003d 0x4fc1f280830046 0x34c56f8c21026a))) (q (q (w 0x1f4483890f042a 0x1b4400983a316ee 0x2a844f380050bda 0x11c5ca807b00de) (w 0x6600c80410ec6 0x1f2c00fca5300c9 0x8e3b787710e22 0x78a020c01303bd)) (q (w 0x4c0f840478026 0x1be00981f280cb 0x43a03dc0130251 0x4c08b40838026) (w 0x23e009811e810f 0xe02048c0130255 0x4c10440978026 0x26e009820e8133)))) (q (q (q (w 0xa0a051c01304f5 0x4c4db40af8026 0x2de009828e8167 0x31205cc0130571) (w 0x4c17340bb8026 0x31600981a8817b 0xbb2067c01305d5 0x4c17740db8026)) (q (w 0x37e00982f481bb 0xc32066c0130199 0x4c18840e98026 0x3be009831281d7) (w 0x42a078c01304e1 0x4c30340f38026 0x3de009831881eb 0xcc207dc013065d))) (q (q (w 0x4c1a040fd8026 0x406009834a81ff 0x452081c0130699 0x4c1aa41078026) (w 0x43600983048217 0xdba087c01306d1 0x4c1c441158026 0x476009838a822f)) (q (w 0xcf208fc0130721 0x4c1df41218026 0x16e009805a8253 0xf82095c0130281) (w 0x4c1f741338026 0x36600980d8826b 0x91209bc0130835 0x4c08941418026))))) (q (q (q (q (w 0x52600981fe8227 0x46a0a5c01303cd 0x4c091411b8026 0x49600981248247) (w 0x1a0a6c013091d 0x4c0fe40078026 0x54e009898882a3 0x11ca0aec013089d)) (q (w 0x4c0fd41638026 0x5ae009827e82cb 0xd0a0b6c013037d 0x4c1b241738026) (w 0x5ee00984a282ef 0x9f20bec0130611 0x4c16b417f8026 0x616009849a8303))) (q (q (w 0x115a0c7c0130465 0x4c0b841918026 0x64e00982fe82e3 0x84a009c0130065) (w 0x642074033828a 0x162a00cc01911ee 0x6600c81458dae 0x302092c1250925)) (q (w 0xad424540c18a82 0x89c0d141958d42 0x2640318199819a 0x640bb816b02a2) (w 0x440cc88e4833b 0x5dc0b581510132 0x66448a419f8032 0x5dc0b581510132)))) (q (q (q (w 0x2e5c2f541998032 0x2ec47c88490902 0x1b2c5508227019a 0x2640cc80c10346) (w 0x640bb816b02a2 0x67c0ca819f033a 0x252447240bb8022 0x33dc43340c18022)) (q (w 0x211c1cb80e70b0e 0x208408580130242 0x6406081030292 0x195c082410391ee) (w 0x64402280090afa 0x19a440c8647093a 0x18d405d82c1059e 0x7bc3c485bb0752))) (q (q (w 0x35a082c5ed0146 0x192438887cb173a 0x287406a876f0ee2 0x3561d48b770b76) (w 0x3540828b73108d 0x93c05d83a90b76 0x16c48288c50182 0xc542ef40d78032)) (q (w 0x41638687a10f86 0x20d447b80d710cd 0x357c0d640d78206 0x10dc69087170272) (w 0x1fc1af81eb1026 0x116c1e285bb0d1e 0x42e1d488c511aa 0x42c03a804901e1)))))))) (q (q (q (q (q (q (q (w 0x34c51983c50592 0x23141d4845b01aa 0x35c43388d500fa 0x16c482824f0176) (w 0x40c41a88f70032 0x162c23e80c1122a 0x31c26c806c8093 0x1d6010804880db)) (q (w 0x1440de84c70aa5 0x4bc073812b00ae 0x3140238bd90926 0xb0468b881b06ea) (w 0x16ec06a845b00d6 0x2324483839b11ae 0x26400886d11542 0x2c8c005824f00b6))) (q (q (w 0x30402480190296 0x120405d807502de 0x4424586a08017 0xad406040118016) (w 0x11a005c0110016 0x9cc05a401186ea 0x262c0ea823901ca 0x36200cc1670116)) (q (w 0x7413b8367040e 0x7600580ff01ee 0x57c21684c10031 0x3ec26b801d0926) (w 0x8d200cc1930246 0x12c00c8b530006 0x48c27a80ff0b26 0x1c445940038016)))) (q (q (q (w 0x90c459401d898e 0x195c04a40478582 0x1aac3538669053a 0x1aac032809b008e) (w 0x15f435788b7003a 0xc4001813110ce 0x12c00c8b53006e 0x3fc06d81530b26)) (q (w 0x2c30284f50246 0x3fc2d080628007 0xe29e80028033 0x1abc45b80ad108d) (w 0x10ac2ba85a902a6 0x241443380ff0096 0x20d400c80630006 0x20d40b880628007))) (q (q (w 0x238c47b846f0006 0x235403480f28007 0x5d402f81b901a2 0x246c0d982370df2) (w 0x2ed40ab876b0e1a 0x219c1d1813b0b76 0x23b447187631166 0x124a001c8f70006)) (q (w 0x10200cc0870122 0x48200ec09102ca 0x7457d8493010e 0x20d407a816b030a) (w 0xc04c88e30036 0x23dc476800b0d5e 0x23c0aa8cca8007 0x151404e819b0106))))) (q (q (q (q (w 0x15f41d6401b8016 0x43c075816303ca 0xc6498811b0146 0x99407480930e01) (w 0x11b40478165006a 0x27400d815f02b6 0xa2a00dc54502a6 0x280c07887571262)) (q (w 0xd610a864b0356 0x624575868100c9 0x2414651807917ea 0x2b64323866b006a) (w 0x1abc144807f134e 0x16ec1d188ff1216 0x46c0d788f710ce 0x4c407140358016))) (q (q (w 0x28cc164881906b6 0x204c3b98a1d1632 0x242c03180a3006a 0x20d408d81af10ce) (w 0x140c41a801b1166 0x287424285f0806b 0x1dac1f487e90bb6 0x1cfc3a189310f96)) (q (w 0xdfc3ab875d1286 0x19240d58a030532 0x161c2dd82150c96 0xb3c24481968083) (w 0x7540c482531996 0x51c65184251032 0x191c3358041120a 0xa2403f89a715b2)))) (q (q (q (w 0x23fc485876313da 0x6c2a288b30746 0x23dc43385bb0a06 0x367a020c00b108e) (w 0x51c01989050bce 0x29441bc88190e7a 0x24c41e28b191466 0x204c40587730ebe)) (q (w 0x219c01a88470082 0xe8c47f890b0ec6 0x140c41a801b1166 0xa1c078401b8016) (w 0x22e450e83c500fe 0xb7c3b687571016 0xe8c031814d0062 0x252018c1af07c6))) (q (q (w 0x5740b6809b0666 0x18c051810f029a 0x242c08d8031120a 0x20d40a988b311fe) (w 0xdd407540318016 0x161c2ec8a670f8a 0xe8c2dd8031108e 0x54c47f83e31166)) (q (w 0xc6433800b106a 0x13245e589310bf1 0x26bc522880b0482 0xb24078868f00fe) (w 0xe8c50e83c51466 0x272c19540338b76 0x25a449887cb134e 0xcc3b5876d0ee2)))))) (q (q (q (q (q (w 0x1d8c0d780630146 0x16ec45988ff1216 0x19b46f440338016 0x33ac0f580358f8a) (w 0xf8c01988470b0e 0x22cc1d18b7711fe 0x1762019c8670016 0xc201aca43006a)) (q (w 0xc00d88d50066 0x10c4454401b91ee 0xf2405f81788063 0x2ed43b5870d0bba) (w 0x1aea019c3a302ae 0x2f4425284a70062 0xe8c09d80a10066 0x16145c4890b10ce))) (q (q (w 0x22cc1d18b770ec6 0xc645988f70192 0x242c43383a300cd 0xeac292864e8083) (w 0x25c498896904d6 0x2f54143870f0e1a 0x1fc41e483c50fe6 0x8c69087670fce)) (q (w 0x161402085b7179a 0x6bc1d188ff1216 0x22cc3b180c90016 0x17744c08a8e8083) (w 0x23dc0208030808f 0x1b942b981da8063 0x161c1bc82991372 0x2dcc20682f88083)))) (q (q (q (w 0xfa462140498746 0xde402089b9027e 0x1f2c02e404186fe 0x1dbc3b889930e22) (w 0x104646404b8eda 0x12c1e48ba50dc6 0x2dec024837906fe 0x16dc082894312d2)) (q (w 0x211c68a858716e6 0x5bc07a8b770062 0x23fc47b83a30036 0x1d8c00188b31216) (w 0x5b404a401b8016 0x20c07b806f06d6 0x81a018c17d0926 0x33404780b715ba))) (q (q (w 0x52400981730242 0x124a020c0630016 0xc2024c1150172 0x4c0a481851652) (w 0x102009c83502e6 0x20d400981610d5e 0x12448a40138d5e 0x2dca018c18502d6)) (q (w 0xc44238b871712 0x6c47b801301ea 0xe476800b0006 0x124c009c16500dd) (w 0x4a00dc11f0252 0x4e08f84930122 0x492018c037040d 0x2c48040418226))))) (q (q (q (q (w 0x1fcc5858cec8093 0x204690804b83ca 0x241c48785e701a6 0x1243b18b77006a) (w 0x1447280590746 0x1a244e78003000e 0xd60018063000e 0x2f4086816500ed)) (q (w 0x10600381850082 0xc02080351169 0x150c42c40358d5e 0x202028c0070d12) (w 0x243c23485e70096 0x7a025c585120e 0xdd4075870f0f8a 0x243c1d18023078a))) (q (q (w 0x1d8c024805107c6 0x1c4e7806311ca 0x239402480510096 0x16b42db89cf0b76) (w 0x1c0318763006a 0x16ec4298003000a 0xc3578041006a 0x109a00fc0030f92)) (q (w 0x2afc3ea87c516fa 0x1e944c984cd13d6 0x3e46278aab0f42 0x235c46489071092) (w 0x18c4038b4f1202 0x1a242a1800b000a 0x7c0018007139e 0xce41168018803f)))) (q (q (q (w 0xc00f87c88047 0xa00fc0030736 0x18a00fc01f0da2 0x1b4400f800b01ea) (w 0x103c001401f8006 0x2c47f4003803e 0x5c2118492803f 0x358408880af023a)) (q (w 0x1bfa00bc54f08aa 0xaac10f84690e46 0x34c26887b5182a 0x235419684110156) (w 0x16245ee84c7002e 0x16cc290857d0b02 0x211c48585e70ec6 0xc433814f0746))) (q (q (w 0x7c433814f0d86 0xc1d180270282 0x18c00088e3106a 0x5e00183590006) (w 0x33404a809b022d 0x10ca00fc35d0302 0xb3430d861d093e 0x267414f822b0caa)) (q (w 0xdd406680471306 0x206400d88d509a2 0x7c01f8089013a 0x16cc29089050746) (w 0x2c0018027002e 0x403188e3106a 0x12943a440178006 0x17741688d2b115e))))))) (q (q (q (q (q (q (w 0xa1c1538bb512b2 0x362c1d184970066 0x1d8c2d9890b0362 0x5e00180170286) (w 0x5ec0ac81010199 0x20d447188b3031e 0x5c00180630002 0x23433282628037)) (q (w 0x7e06680130d5a 0x19a404686a90025 0x7c16982bd04c6 0x10c16e800e804f) (w 0x145c20884930aae 0x9c2b088d501de 0x5040b7833b13de 0x264290848b003a))) (q (q (w 0x2c0b5817f020e 0x8b40668012801f 0x3a009c16b044e 0x2f7436184c70afa) (w 0x219c0e98397027a 0x5040b785b30676 0x1484245801302d6 0x1a5c00f400f8006)) (q (w 0x114c28e401d812a 0x69c00c84f9023a 0x741698263011a 0x1f7c01c8220803b) (w 0x543d881690e52 0x235419680ef0822 0x17642be801d0ac2 0x3c098844d0f86)))) (q (q (q (w 0x23140b785b30bce 0x211c0bf88ff1216 0x122c009816b0282 0x2c45980030a42) (w 0x13c16e80ca801f 0x296c0b4881900aa 0x742b088d501de 0x74c2ee857d098e)) (q (w 0xe5c3e181310d86 0x241419a804d0672 0x5ac0a08013001e 0x22cc245817f0132) (w 0x5c2d98521122a 0x2c001801b02de 0x27a009c021001f 0xc00980158da2))) (q (q (w 0x1202009c00f000a 0x2154277868d0abe 0x2141314017835e 0x5c06f8019045a) (w 0x35fc16e87c30bb2 0xb941cb8d310992 0xcdc2f388d713f6 0x243c46489070132)) (q (w 0x142d98901116a 0x2c29082b5000e 0x4c01080030da2 0xc290829b001e) (w 0x18f41034007801e 0x2c016803d0162 0x147c31e8030801f 0x2c2d0803d0162))))) (q (q (q (q (w 0x5e06180028027 0x66273813116d9 0x6e07e81091ac2 0x147c06780190335) (w 0x1b415d89fa8033 0xb540a48099171e 0x23fc02988190d56 0x2c46a817b019a)) (q (w 0x60c0548bdc803b 0x40458a88670262 0x235400c801d120a 0xdc017802b0036) (w 0x4cc06e80cd040e 0x22cc04c814902f6 0x18c41a80b3002e 0xc00080070b66))) (q (q (w 0x9442340178016 0x3b41d1876b0e1a 0xd5c48a81570282 0x5bc2d9831d0286) (w 0xec3428a9c8033 0x2cc200dcd2b0002 0x114c3238297168a 0x243c48d131a72)) (q (w 0x18f4157818d014e 0x3c2d080a30d5e 0x29408c87b4801f 0x2420584bd0a46) (w 0x1e2431d866508b2 0x344c5c784e7014e 0x81c01b802b026e 0x2c2d085b3001e)))) (q (q (q (w 0x28c0328605170e 0xe746e1400f8132 0x119c14f8a6703ae 0x762d98375019a) (w 0x114c09682971031 0x344c4af8a430012 0xabc356868b0d2a 0x118c00e86af0c7a)) (q (w 0x7e462890b0b66 0x102c014858914b9 0x139c3c4839308b2 0xdc0158137171e) (w 0x18142d9801f040e 0x119c0eb401f8016 0x962d982c906fe 0x299c02283791b05))) (q (q (w 0x118c00f857d004f 0x231448580250b66 0xe9c1ce873c803f 0x194012801f0053) (w 0x3c4238463003a 0x26448588c50b66 0x1cf41618b30801f 0x119c2c083791606)) (q (w 0x16cc01385b30b12 0x118c0128029004a 0x16cc007807b108e 0x32007c90b118a) (w 0x349c5c7863b030e 0x49c01b8137014e 0x28c03285a1040e 0x22005c00b0132)))))) (q (q (q (q (w 0x19e433d818701c2 0x2c31e818d014e 0x30ba004c0a30b42 0x27b400d400b8d1e) (w 0xb6c4b487110f96 0x28cc3b5876f0ee2 0x16cc238800b0e7a 0x118c0128029004a)) (q (w 0x2e48588c50b66 0x148400780091209 0x2c423807b02de 0x158400940098006) (w 0x2c423807b0012 0x5bc29089151166 0xc00b80190006 0xc00088e3000e))) (q (q (w 0x52004c0210003 0x153409a8b95000a 0x1403089068017 0xc004800b0da2) (w 0xa003c001000e 0x6003800100e6 0x1e000818b0005 0x260008a730005)) (q (w 0x2e04c80230219 0x217c07380111a2d 0x1c34005813102ea 0xcdc46980090ed6) (w 0xc29082d90d5e 0x264000800511e6 0x14a446940098296 0x22c40a580091546)))) (q (w 0x23dc00288f3000e 0x4001852105b2 0x5140008003056e 0x1f5a001c47d0003) (w 0x186cb0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h56 h58 h59 h62 h64 h79 h116 h120 h122 h123 h128 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713683 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z927,Z1757,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z164,(R Z4011 u60 60),Z164,Z164⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨⟨Z476,(R Z4146 u62 62),Z476,Z476⟩,(R (R Z1312 u28 28) u58 58),Z2112,Z3388⟩,⟨Z597,(R Z1525 u62 62),Z2333,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3921,(R u1 Z44 1),(R u1 Z44 1)⟩,Z957,Z1797,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z189,Z4038,Z189,Z189⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u128 Z3186 128)⟩,⟨Z500,Z1358,Z2170,Z3465⟩,⟨Z618,(R u32 Z1559 32),Z2374,Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3947,(R u1 Z92 1),(R u1 Z92 1)⟩,Z990,Z1831,Z2797⟩,⟨⟨Z386,Z4086,Z386,Z386⟩,Z1182,(R u101 Z1999 101),(R u128 Z3245 128)⟩,⟨Z521,Z1423,Z2255,Z3524⟩,⟨Z720,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2401,Z3756⟩⟩,⟨⟨⟨Z141,(R Z3973 u79 79),Z141,Z141⟩,(R Z1039 u116 116),(R u37 Z1873 37),(R u120 Z2895 120)⟩,⟨⟨(R u65 Z447 65),Z4119,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1239 57),(R u120 Z2053 120),Z3322⟩,⟨Z548,(R u21 Z1456 21),Z2274,Z3598⟩,⟨(R u85 (R u65 Z873 65) 85),Z1724,(R u128 Z2480 128),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,Z933,Z1763,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z175,Z4016,Z175,Z175⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z481,Z4153,Z481,Z481⟩,Z1317,(R (R Z2140 u44 44) u58 58),Z3424⟩,⟨Z605,Z1543,Z2344,Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3928,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,Z1801,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z288,Z4045,Z288,Z288⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u128 Z3199 128)⟩,⟨Z504,(R (R Z1366 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3505⟩,⟨Z651,(R u32 Z1563 32),Z2382,Z3715⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3959 u62 62),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1011 u28 28) u52 52),(R (R Z1844 u44 44) u52 52),Z2823⟩,⟨⟨Z403,(R Z4099 u62 62),Z403,Z403⟩,(R u32 Z1193 32),Z2016,(R u128 Z3293 128)⟩,⟨Z528,Z1430,Z2260,Z3551⟩,⟨(R Z747 u16 16),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2420,Z3761⟩⟩,⟨⟨⟨Z150,(R (R Z3979 u62 62) u79 79),Z150,Z150⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z460,Z4124,Z460,Z460⟩,(R u57 Z1251 57),(R u57 Z2067 57),Z3328⟩,⟨(R Z560 u79 79),(R u85 Z1482 85),Z2299,Z3613⟩,⟨Z896,Z1729,(R u121 Z2516 121),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,Z943,Z1773,Z2636⟩,⟨⟨Z181,Z4024,Z181,Z181⟩,(R u85 Z1103 85),(R u101 Z1933 101),(R u57 Z3124 57)⟩,⟨⟨Z489,(R Z4159 u62 62),Z489,Z489⟩,Z1331,Z2148,Z3434⟩,⟨Z610,(R Z1549 u96 96),Z2356,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3933,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,Z1811,(R (R Z2775 u56 56) u62 62)⟩,⟨⟨(R Z323 u5 5),Z4056,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1145 21),(R u37 Z1974 37),Z3231⟩,⟨Z512,Z1378,(R Z2219 u123 123),Z3510⟩,⟨Z677,Z1572,Z2387,Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3964 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1017,Z1853,(R u120 Z2837 120)⟩,⟨⟨(R u1 Z411 1),Z4104,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1205 u56 56),Z2029,(R u128 (R u120 Z3301 120) 128)⟩,⟨Z532,Z1440,Z2265,Z3569⟩,⟨Z816,(R u37 (R u1 Z1677 1) 37),(R Z2433 u79 79),Z3775⟩⟩,⟨⟨⟨Z155,Z3992,Z155,Z155⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨⟨Z466,Z4132,Z466,Z466⟩,(R u121 Z1274 121),(R u57 Z2080 57),Z3335⟩,⟨Z567,(R u85 Z1493 85),(R u101 Z2311 101),Z3618⟩,⟨Z901,Z1749,(R (R Z2562 u52 52) u58 58),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3915 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z953,Z1785,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z185,(R Z4031 u60 60),Z185,Z185⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u121 Z3143 121)⟩,⟨⟨Z496,(R Z4167 u62 62),Z496,Z496⟩,(R Z1339 u122 122),(R Z2166 u122 122),Z3445⟩,⟨Z614,(R u32 Z1554 32),Z2366,Z3668⟩⟩,⟨⟨⟨Z88,Z3939,Z88,Z88⟩,Z984,Z1818,(R u120 Z2792 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4079,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R Z3235 u64 64)⟩,⟨Z517,(R Z1391 u123 123),Z2251,Z3517⟩,⟨Z690,(R (R Z1602 u79 79) u96 96),Z2391,Z3742⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3969 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1029,(R Z1867 u116 116),Z2858⟩,⟨⟨(R u65 Z437 65),Z4113,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1221 120),(R u120 Z2047 120),Z3317⟩,⟨Z541,(R Z1446 u96 96),Z2269,Z3575⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3783⟩⟩,⟨⟨⟨Z159,Z4000,Z159,Z159⟩,(R u85 Z1065 85),(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨⟨Z472,(R Z4139 u62 62),Z472,Z472⟩,Z1288,(R u121 Z2100 121),Z3351⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1503 32),(R u101 Z2320 101),Z3635⟩,⟨Z922,Z1753,(R (R Z2567 u52 52) u58 58),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,Z1758,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z172,(R Z4012 u60 60),Z172,Z172⟩,Z1076,(R u37 Z1907 37),(R u121 Z2944 121)⟩,⟨⟨Z477,Z4147,Z477,Z477⟩,(R (R Z1314 u28 28) u58 58),Z2117,Z3390⟩,⟨Z598,Z1532,Z2336,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,Z1798,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z271 u5 5),Z4040,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u128 Z3187 128)⟩,⟨Z501,(R (R Z1363 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),Z3467⟩,⟨Z619,(R u32 Z1560 32),Z2375,Z3708⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3948,(R u1 Z99 1),(R u1 Z99 1)⟩,Z995,(R (R Z1839 u44 44) u52 52),Z2798⟩,⟨⟨Z400,Z4087,Z400,Z400⟩,(R u32 Z1187 32),(R u101 Z2000 101),(R Z3263 u123 123)⟩,⟨Z522,Z1424,Z2257,Z3525⟩,⟨Z722,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2409,Z3758⟩⟩,⟨⟨⟨Z146,(R Z3974 u79 79),Z146,Z146⟩,(R Z1040 u116 116),(R u37 Z1875 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u65 Z450 65),(R Z4121 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1242 57),(R u120 Z2054 120),Z3323⟩,⟨Z554,(R u85 Z1475 85),Z2275,Z3601⟩,⟨(R u85 (R u65 Z875 65) 85),Z1726,(R u128 Z2481 128),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,Z1765,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z176,Z4017,Z176,Z176⟩,(R u21 Z1081 21),(R u37 Z1913 37),Z3105⟩,⟨⟨Z484,(R Z4156 u60 60),Z484,Z484⟩,Z1319,(R (R Z2141 u44 44) u58 58),Z3427⟩,⟨Z607,Z1544,Z2347,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3929,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,Z1808,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z295 u69 69),(R Z4047 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u128 Z3200 128)⟩,⟨Z505,Z1369,Z2198,Z3506⟩,⟨Z654,Z1566,Z2383,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3960,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1013 u28 28) u52 52),Z1845,Z2824⟩,⟨⟨Z404,(R Z4100 u62 62),Z404,Z404⟩,Z1194,Z2020,(R u128 (R u120 Z3295 120) 128)⟩,⟨Z529,Z1434,Z2262,Z3563⟩,⟨(R Z748 u16 16),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2425,Z3762⟩⟩,⟨⟨⟨Z151,(R Z3980 u79 79),Z151,Z151⟩,(R u21 Z1050 21),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨Z462,Z4128,Z462,Z462⟩,(R u121 Z1265 121),(R u57 Z2070 57),Z3331⟩,⟨(R Z561 u79 79),(R u85 Z1487 85),(R u101 Z2304 101),Z3614⟩,⟨Z897,Z1732,Z2537,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,Z944,Z1774,Z2639⟩,⟨⟨Z182,Z4025,Z182,Z182⟩,(R u85 Z1104 85),(R u101 Z1934 101),(R u121 Z3132 121)⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,(R Z1336 u122 122),Z2158,Z3436⟩,⟨Z611,(R Z1550 u96 96),Z2361,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3934,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,Z1813,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z332,(R Z4062 u60 60),Z332,Z332⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R (R Z3232 u59 59) u64 64)⟩,⟨Z513,Z1384,(R Z2220 u123 123),Z3512⟩,⟨Z678,Z1573,Z2388,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3965 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1020,Z1859,(R u120 Z2838 120)⟩,⟨⟨(R u1 Z417 1),Z4105,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1215 120),(R Z2034 u56 56),(R u128 Z3302 128)⟩,⟨Z533,(R Z1441 u96 96),Z2266,Z3570⟩,⟨(R (R Z826 u79 79) u96 96),(R u37 (R u1 Z1678 1) 37),Z2435,Z3776⟩⟩,⟨⟨⟨Z156,Z3995,Z156,Z156⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R u57 Z2927 57)⟩,⟨⟨Z469,Z4134,Z469,Z469⟩,(R u121 Z1277 121),(R u57 Z2083 57),Z3337⟩,⟨(R (R Z587 u16 16) u44 44),Z1496,(R u101 Z2313 101),Z3619⟩,⟨Z903,Z1750,(R (R Z2563 u52 52) u58 58),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3916 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,Z1788,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z186,(R Z4032 u62 62),Z186,Z186⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u121 Z3144 121)⟩,⟨Z497,(R Z1340 u122 122),(R Z2167 u122 122),Z3446⟩,⟨Z615,(R u32 Z1556 32),Z2367,Z3670⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3940 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,Z985,Z1819,(R u120 Z2793 120)⟩,⟨⟨Z353,Z4081,Z353,Z353⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R (R Z3236 u59 59) u64 64)⟩,⟨Z518,(R Z1392 u123 123),Z2252,Z3519⟩,⟨Z698,(R (R Z1603 u79 79) u96 96),Z2392,Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3970 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1036,(R Z1868 u116 116),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u65 Z440 65),Z4114,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1224 120),Z2048,Z3318⟩,⟨Z542,(R u21 Z1449 21),Z2270,Z3577⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R Z2459 u16 16) u64 64),Z3784⟩⟩,⟨⟨⟨Z160,Z4001,Z160,Z160⟩,(R u85 Z1066 85),(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨⟨Z473,Z4140,Z473,Z473⟩,Z1305,(R u121 Z2102 121),Z3380⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1511 32),Z2325,Z3641⟩,⟨Z923,Z1754,Z2586,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,Z930,Z1760,Z2594⟩,⟨⟨Z173,(R Z4013 u62 62),Z173,Z173⟩,(R u21 Z1077 21),(R u37 Z1908 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z478,(R Z4151 u60 60),Z478,Z478⟩,Z1315,Z2135,Z3412⟩,⟨Z599,Z1533,Z2340,Z3652⟩⟩,⟨⟨⟨Z61,Z3924,Z61,Z61⟩,Z962,Z1799,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z284,Z4041,Z284,Z284⟩,(R u21 Z1132 21),(R u37 Z1961 37),(R u128 Z3188 128)⟩,⟨Z502,(R (R Z1364 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3488⟩,⟨(R Z643 u5 5),(R u32 Z1561 32),Z2376,Z3712⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3952,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1001,(R (R Z1842 u44 44) u52 52),Z2804⟩,⟨⟨Z401,(R Z4097 u60 60),Z401,Z401⟩,Z1188,Z2009,(R u128 Z3291 128)⟩,⟨Z524,Z1428,Z2258,Z3545⟩,⟨Z723,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2413,Z3759⟩⟩,⟨⟨⟨Z147,(R Z3975 u79 79),Z147,Z147⟩,(R Z1041 u116 116),(R u37 Z1879 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z455,(R Z4122 u62 62),Z455,Z455⟩,(R u57 Z1245 57),(R u120 Z2056 120),Z3325⟩,⟨Z558,(R u85 Z1478 85),Z2276,Z3602⟩,⟨Z883,Z1727,Z2488,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,Z1770,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z177,Z4018,Z177,Z177⟩,(R u21 Z1083 21),Z1931,(R u57 Z3117 57)⟩,⟨⟨Z486,(R Z4157 u60 60),Z486,Z486⟩,Z1325,(R Z2142 u58 58),Z3432⟩,⟨Z608,Z1545,(R Z2353 u62 62),Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3930,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,Z1809,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z296 u69 69),(R Z4048 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1143 21),(R u37 Z1971 37),(R Z3209 u122 122)⟩,⟨Z506,Z1372,Z2205,Z3508⟩,⟨(R (R Z668 u69 69) u79 79),Z1569,Z2385,Z3718⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3962 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1014 u28 28) u52 52),Z1846,Z2826⟩,⟨⟨Z405,Z4102,Z405,Z405⟩,(R u32 Z1196 32),Z2022,(R u128 Z3296 128)⟩,⟨Z530,Z1435,Z2263,Z3564⟩,⟨(R Z749 u16 16),(R u37 (R u1 Z1666 1) 37),(R Z2431 u79 79),Z3763⟩⟩,⟨⟨⟨Z152,Z3982,Z152,Z152⟩,(R u21 Z1052 21),(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨⟨Z463,(R Z4130 u60 60),Z463,Z463⟩,(R u121 Z1268 121),(R u57 Z2074 57),Z3333⟩,⟨(R Z563 u79 79),(R u85 Z1488 85),(R u101 Z2307 101),Z3615⟩,⟨Z898,Z1734,Z2541,Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,Z1775,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z183,Z4026,Z183,Z183⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R u121 Z3137 121)⟩,⟨⟨Z492,(R (R Z4165 u60 60) u62 62),Z492,Z492⟩,(R Z1337 u122 122),Z2161,Z3437⟩,⟨Z612,(R Z1552 u96 96),Z2362,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3937 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,Z1814,(R u120 Z2790 120)⟩,⟨⟨Z333,(R Z4063 u62 62),Z333,Z333⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R (R Z3233 u59 59) u64 64)⟩,⟨Z515,(R Z1389 u123 123),(R Z2221 u123 123),Z3514⟩,⟨Z681,Z1592,Z2389,Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3967 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,(R Z1865 u116 116),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z421 1),(R Z4111 u60 60),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1218 120),Z2042,(R u128 (R u120 Z3304 120) 128)⟩,⟨Z534,(R Z1442 u96 96),Z2267,Z3572⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 (R u65 Z1692 65) 101),Z2437,Z3780⟩⟩,⟨⟨⟨Z157,Z3996,Z157,Z157⟩,(R u85 Z1061 85),(R u101 Z1895 101),(R u57 Z2928 57)⟩,⟨⟨Z470,Z4136,Z470,Z470⟩,(R u121 Z1280 121),(R u121 Z2093 121),Z3339⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1500,(R u101 Z2316 101),Z3620⟩,⟨Z908,Z1751,(R (R Z2565 u52 52) u58 58),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3918,(R u1 Z39 1),(R u1 Z39 1)⟩,Z955,Z1791,(R Z2646 u123 123)⟩,⟨⟨Z187,Z4033,Z187,Z187⟩,Z1128,Z1957,(R u121 Z3150 121)⟩,⟨Z498,Z1341,(R Z2168 u122 122),Z3449⟩,⟨Z616,(R u32 Z1557 32),Z2372,Z3672⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3942,(R u1 Z90 1),(R u1 Z90 1)⟩,Z988,Z1822,(R u120 Z2794 120)⟩,⟨⟨Z360,Z4082,Z360,Z360⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R Z3237 u59 59)⟩,⟨Z519,(R Z1393 u123 123),Z2253,Z3521⟩,⟨Z708,(R (R Z1604 u79 79) u96 96),Z2394,Z3747⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3971 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1037 u116 116),(R Z1869 u116 116),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u65 Z441 65),Z4115,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1227 120),(R u120 Z2049 120),Z3319⟩,⟨Z546,(R u21 Z1452 21),Z2271,Z3578⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3787⟩⟩,⟨⟨⟨Z161,Z4004,Z161,Z161⟩,(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨⟨Z474,Z4142,Z474,Z474⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2106 121),Z3384⟩,⟨Z593,(R u32 Z1512 32),Z2329,Z3644⟩,⟨Z924,Z1755,(R (R Z2588 u116 116) u122 122),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,Z1761,Z2613⟩,⟨⟨Z174,(R Z4014 u62 62),Z174,Z174⟩,(R u21 Z1078 21),(R u37 Z1910 37),(R u128 Z3097 128)⟩,⟨⟨Z479,(R Z4152 u62 62),Z479,Z479⟩,Z1316,(R (R Z2138 u44 44) u58 58),Z3417⟩,⟨Z604,Z1536,Z2342,Z3653⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3927,(R u65 Z62 65),(R u65 Z62 65)⟩,Z967,Z1800,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z287,Z4043,Z287,Z287⟩,(R u21 Z1133 21),(R u37 Z1962 37),(R u128 Z3198 128)⟩,⟨Z503,(R (R Z1365 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3500⟩,⟨Z650,(R u32 Z1562 32),Z2379,Z3713⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3958 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1010 u28 28),(R (R Z1843 u44 44) u52 52),Z2806⟩,⟨⟨Z402,(R Z4098 u60 60),Z402,Z402⟩,(R u32 Z1190 32),Z2011,(R u128 (R u120 Z3292 120) 128)⟩,⟨Z525,Z1429,Z2259,Z3546⟩,⟨(R Z746 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2414,Z3760⟩⟩,⟨⟨⟨Z149,(R (R Z3978 u60 60) u79 79),Z149,Z149⟩,(R u21 Z1044 21),(R u37 Z1880 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,(R u57 Z1248 57),Z2064,Z3327⟩,⟨(R Z559 u79 79),(R u85 Z1481 85),(R u37 Z2285 37),Z3603⟩,⟨Z894,Z1728,(R u57 Z2490 57),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,Z1771,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z178,Z4021,Z178,Z178⟩,(R u21 Z1085 21),(R u101 Z1932 101),(R u57 Z3118 57)⟩,⟨⟨Z488,(R Z4158 u62 62),Z488,Z488⟩,Z1328,(R (R Z2143 u44 44) u58 58),Z3433⟩,⟨Z609,Z1546,(R Z2354 u62 62),Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3931,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,Z1810,Z2753⟩,⟨⟨(R Z298 u69 69),Z4049,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),(R u37 Z1972 37),Z3211⟩,⟨Z507,Z1375,(R Z2217 u123 123),Z3509⟩,⟨Z671,Z1571,Z2386,Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3963 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1015 u28 28) u52 52),Z1848,(R Z2829 u56 56)⟩,⟨⟨(R u1 Z408 1),Z4103,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1199 32),Z2026,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z531,Z1436,Z2264,Z3568⟩,⟨Z814,(R u37 (R u1 Z1672 1) 37),(R Z2432 u79 79),Z3764⟩⟩,⟨⟨⟨Z153,Z3984,Z153,Z153⟩,(R u21 Z1057 21),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨Z465,(R Z4131 u62 62),Z465,Z465⟩,(R u121 Z1271 121),(R u57 Z2076 57),Z3334⟩,⟨Z565,(R u85 Z1490 85),(R u101 Z2310 101),Z3616⟩,⟨Z899,Z1735,Z2551,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3909,Z35,Z35⟩,Z946,Z1782,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z184,Z4028,Z184,Z184⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u121 Z3138 121)⟩,⟨⟨Z495,(R Z4166 u60 60),Z495,Z495⟩,(R Z1338 u122 122),(R Z2164 u122 122),Z3439⟩,⟨Z613,Z1553,Z2365,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3938 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,Z1817,(R u120 Z2791 120)⟩,⟨⟨Z336,Z4064,Z336,Z336⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R (R Z3234 u59 59) u64 64)⟩,⟨Z516,(R Z1390 u123 123),(R Z2222 u123 123),Z3515⟩,⟨Z688,Z1597,Z2390,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3968 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,Z1866,(R u120 Z2842 120)⟩,⟨⟨(R u65 Z434 65),(R Z4112 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1220,(R u120 Z2043 120),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z538,(R Z1445 u96 96),Z2268,Z3574⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),(R (R Z2456 u44 44) u64 64),Z3782⟩⟩,⟨⟨⟨Z158,Z3998,Z158,Z158⟩,(R u85 Z1062 85),(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z471,(R Z4138 u60 60),Z471,Z471⟩,Z1282,(R u121 Z2096 121),Z3341⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1501 32),(R u101 Z2317 101),Z3632⟩,⟨Z920,Z1752,(R Z2566 u58 58),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3919 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,Z1796,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z188,Z4034,Z188,Z188⟩,Z1129,Z1958,Z3155⟩,⟨Z499,Z1355,(R Z2169 u122 122),Z3460⟩,⟨Z617,(R u32 Z1558 32),Z2373,Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,Z1825,Z2796⟩,⟨⟨Z372,Z4084,Z372,Z372⟩,Z1180,(R u101 Z1998 101),(R u128 Z3241 128)⟩,⟨Z520,Z1422,Z2254,Z3522⟩,⟨Z719,(R u32 Z1608 32),Z2399,Z3749⟩⟩,⟨⟨⟨Z139,(R Z3972 u79 79),Z139,Z139⟩,(R Z1038 u116 116),(R Z1870 u116 116),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,Z2050,Z3321⟩,⟨Z547,(R u21 Z1455 21),Z2272,Z3579⟩,⟨(R u85 (R u65 Z868 65) 85),Z1723,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3789⟩⟩,⟨⟨⟨Z163,Z4008,Z163,Z163⟩,(R u85 Z1069 85),Z1905,(R u121 Z2942 121)⟩,⟨⟨Z475,(R Z4145 u60 60),Z475,Z475⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2109 121),Z3385⟩,⟨Z594,(R u32 Z1514 32),Z2330,Z3645⟩,⟨Z925,Z1756,(R (R Z2589 u116 116) u122 122),Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
