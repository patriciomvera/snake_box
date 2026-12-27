import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2753221 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362001438) (lf 286725) (lf 286725)) (lf 26940786647049) (lf 6510223439) (lf 2056419)) (node (node (lf 84122371432581) (lf 1597547) (lf 84122371432581) (lf 84122371432581)) (lf 16040452239) (lf 999917328870719638) (lf 3350935)) (node (lf 99516339626117) (lf 12416524441) (lf 53332690001951) (lf 3547567)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 131407277777095) (lf 3449251))) (node (node (node (lf 1409359877) (lf 14228414548) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034107016) (lf 1728595) (lf 8389615707)) (node (node (lf 10035389090457605734408) (lf 125359358771296) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1466419) (lf 14832853147) (lf 3211543)) (node (lf 10256777031044682629126) (lf 139100905971885) (lf 1585320401457348688) (lf 3375445)) (node (lf 123156108116120) (lf 745549) (lf 893035) (lf 92368640737296))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 1531270608053633044) (lf 1153060609606910172)) (node (lf 14161207443) (lf 103916265447589) (lf 68725987057741) (lf 3326245)) (node (lf 153933305774088) (lf 2621488) (lf 9445746397716005126304) (lf 3408225)) (node (lf 55528894341157) (lf 6241755205) (lf 110016824868412175078228012) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 1540278906820018198) (lf 140754267521214)) (node (lf 46732801122309) (lf 12013854871) (lf 123709890928797) (lf 3391797)) (node (lf 7969822190145161576584) (lf 55531042086981) (lf 130307766132901) (lf 3506535)) (node (lf 8412526040113556504708) (lf 5436465223) (lf 7449976913) (lf 13087506460)))) (node (node (node (node (lf 1106053) (lf 876574) (lf 1106053) (lf 1106053)) (lf 1333088032240467976) (lf 663629) (lf 1859763)) (node (node (lf 684626317392527492) (lf 123159530176596) (lf 684626317392527492) (lf 684626317392527492)) (lf 401455) (lf 15101272279) (lf 3514795)) (node (lf 6641530511650192507012) (lf 12819341499) (lf 12913153249393756454942) (lf 3375433)) (node (lf 8117414157133615890572) (lf 963883583311200390) (lf 131407143297191) (lf 3391869))) (node (node (node (lf 4630683653) (lf 15033720928) (lf 4630683653) (lf 4630683653)) (lf 483363) (lf 6107619411) (lf 16980598971)) (node (node (lf 7674638247921714299016) (lf 138553498501216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 14698569883) (lf 3424537)) (node (lf 118207768879239) (lf 1135011022429913260) (lf 193520556802128) (lf 3490133)) (node (lf 319523) (lf 1794253) (lf 1941739) (lf 116557896908816))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 119311307530389) (lf 1153060608667254972)) (node (lf 29138736029715) (lf 846777897163571348) (lf 68725718556701) (lf 3326247)) (node (lf 88520954929289) (lf 680003) (lf 6913040483) (lf 3514795)) (node (lf 88255274414894044026257412) (lf 14027432133) (lf 139104127393965) (lf 123155503644696))) (node (node (node (lf 2751537159) (lf 14227767363) (lf 2751537159) (lf 2751537159)) (lf 7449468967) (lf 119311441748167) (lf 2105597)) (node (lf 86321931657363) (lf 101167016493206) (lf 139103053717709) (lf 3522869)) (node (lf 50029859676187) (lf 125908377182341) (lf 1044961022799544484) (lf 3285391)) (node (lf 10846892702916925472774) (lf 6375989319) (lf 202317522370608) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 11275624488) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 663569) (lf 17248886969)) (node (node (lf 9887797121270329483268) (lf 15772319828) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288670225) (lf 14564368537) (lf 3178761)) (node (lf 17044108140563) (lf 12819325083) (lf 15101321431) (lf 3490121)) (node (lf 52231030431767) (lf 5436399625) (lf 1071984270166769830) (lf 3506557))) (node (node (node (lf 11074084997) (lf 15436374118) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 14295916691) (lf 68727732019293)) (node (node (lf 1543675923) (lf 138553766936676) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 68725987057755) (lf 3244315)) (node (lf 963853893275631750) (lf 4228243487) (lf 123710025179297) (lf 3424599)) (node (lf 1368227) (lf 1925327) (lf 1941613) (lf 126453501706256))) (node (node (node (lf 9597689991) (lf 15771959336) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 972894631594852500) (lf 17248936159)) (node (lf 15944596496389) (lf 12819308723) (lf 123709890978005) (lf 3457321)) (node (lf 88520954912905) (lf 1728707) (lf 1876069) (lf 3391845)) (node (lf 99517145063557) (lf 14832738501) (lf 7449927759) (lf 15771828248))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 119311441649815) (lf 3162371)) (node (lf 117108525670547) (lf 12416622745) (lf 9298167940976811344076) (lf 3326271)) (node (lf 119859250946194) (lf 1630279) (lf 61029808365607) (lf 3441009)) (node (lf 11342766215) (lf 14966989007) (lf 202317387923504) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 1597475) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 123159329751244) (lf 17181769912)) (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 6376104027) (lf 3358995)) (node (lf 47830433718279) (lf 103916399665309) (lf 1008928926708973774) (lf 3244363)) (node (lf 88521223381137) (lf 180324605132808) (lf 15638257833) (lf 85771570872336))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 1744981) (lf 1711436586065690716)) (node (node (lf 10134659219) (lf 16912449643) (lf 10134659219) (lf 10134659219)) (lf 169328347856916) (lf 68725718605853) (lf 3359007)) (node (lf 1261021641035644936) (lf 21475344432) (lf 141302345474257) (lf 3277149)) (node (lf 29140078370853) (lf 5436448837) (lf 8389501005) (lf 10200834072))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 52232641470487) (lf 16846282943)) (node (lf 46730922074117) (lf 12819308695) (lf 121510733455517) (lf 3260715)) (node (lf 6789122479188201341064) (lf 6778626117) (lf 1603336999258325028) (lf 3539301)) (node (lf 125905692565637) (lf 14832738445) (lf 16040911023) (lf 10940022812))) (node (node (node (lf 79790579942186610048679940) (lf 15435874371) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745419407) (lf 999917878962176198) (lf 3252619)) (node (lf 117108525703317) (lf 1515673) (lf 1826911) (lf 3440961)) (node (lf 88521223348365) (lf 5839052807) (lf 13208364209366475784230) (lf 3539313)) (node (lf 15503515783) (lf 13893165199) (lf 811091) (lf 12080021534))))) (node (node (node (node (node (lf 155655) (lf 15033171998) (lf 155655) (lf 155655)) (lf 10920688686960707141640) (lf 663631) (lf 2056403)) (node (node (lf 92918464454789) (lf 16912449603) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 123709622509781) (lf 3416479)) (node (lf 117108525670533) (lf 1531963) (lf 53332689936415) (lf 3178821)) (node (lf 8117414157133615939732) (lf 118211393151111) (lf 131407277777063) (lf 3187075))) (node (node (node (lf 2483101701) (lf 14362001443) (lf 2483101701) (lf 2483101701)) (lf 368675) (lf 5839167571) (lf 8389615675)) (node (node (lf 97316510998665) (lf 126458870415456) (lf 97316510998665) (lf 97316510998665)) (lf 3959857203) (lf 14967070931) (lf 3277079)) (node (lf 10268893331) (lf 139100905971869) (lf 193520556818524) (lf 3391829)) (node (lf 123156108116112) (lf 12175328519692063703106) (lf 909419) (lf 98965710602256))) (node (node (node (lf 1543577607) (lf 13087604776) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 12544200348022960848916) (lf 1153060609606910140)) (node (lf 14161240211) (lf 103916265447573) (lf 53332555702301) (lf 3211559)) (node (lf 88520954929301) (lf 1597507) (lf 9445746397715736690848) (lf 3440993)) (node (lf 55528894275589) (lf 7315497029) (lf 139104127590605) (lf 13087473688))) (node (node (node (lf 1122313) (lf 12080472116) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1540282755446259734) (lf 140754267390142)) (node (lf 83417800140907063963435012) (lf 12819161239) (lf 139103322218701) (lf 3424565)) (node (lf 7969822190145161560200) (lf 97926681115943859833552900) (lf 128108474179749) (lf 3539303)) (node (lf 1368103) (lf 6376005711) (lf 7449976881) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 1925150) (lf 1204357) (lf 1204357)) (lf 1333091880732508168) (lf 6510223437) (lf 1728691)) (node (node (lf 756683911430455428) (lf 125358553464916) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288703017) (lf 14564384921) (lf 3547567)) (node (lf 7822122132367603810436) (lf 12685107355) (lf 123710025195735) (lf 3408201)) (node (lf 34636696870935) (lf 1035941177349128326) (lf 1071984270166999238) (lf 3416479))) (node (node (node (lf 4630814725) (lf 15301640227) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 5839151123) (lf 2056411)) (node (node (lf 7674638256168252850316) (lf 126459138850916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 9224371956933029675162) (lf 3473689)) (node (lf 14429659287) (lf 1135011022429847708) (lf 123710025212121) (lf 3539285)) (node (lf 417827) (lf 1925325) (lf 1958123) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 117112149942421) (lf 17249034479)) (node (lf 46730922074131) (lf 828761849185206420) (lf 68725718491165) (lf 3375401)) (node (lf 101715631349911) (lf 811075) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 99517413531813) (lf 14832771277) (lf 1067481769849749676) (lf 125354526933016))) (node (node (node (lf 22541666164741) (lf 14228676692) (lf 22541666164741) (lf 22541666164741)) (lf 4228243471) (lf 119311441748119) (lf 17249050849)) (node (lf 99516071190675) (lf 104465954029718) (lf 121510330736797) (lf 3391803)) (node (lf 32437673615379) (lf 954875284410613892) (lf 1062975421309026468) (lf 3309935)) (node (lf 10847144907794593103878) (lf 7449731143) (lf 1657385143260282928) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 12080021539) (lf 1335431) (lf 1335431)) (lf 128104447402121) (lf 6510223377) (lf 17248755897)) (node (node (lf 9887797121271134789636) (lf 138552693194836) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 401449) (lf 15101272217) (lf 3178765)) (node (lf 47830433718291) (lf 16845889723) (lf 15101321423) (lf 3539273)) (node (lf 10551960982613777399830) (lf 180325276237892) (lf 1071983720075411622) (lf 3539325))) (node (node (node (lf 13221568645) (lf 876579) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 14698602707) (lf 1711436586065690716)) (node (node (lf 1812111379) (lf 15435915366) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 53332555816989) (lf 3440925)) (node (lf 1253401) (lf 1432179320012783646) (lf 123710025113761) (lf 3473751)) (node (lf 1466531) (lf 1794243) (lf 8389501029) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 990909030104334484) (lf 17248936127)) (node (lf 29139004497941) (lf 12416606375) (lf 139103322218715) (lf 3506473)) (node (lf 101715631349909) (lf 1859779) (lf 59930162274341) (lf 3424613)) (node (lf 125906229469349) (lf 15906480325) (lf 7449927727) (lf 138548666662936))) (node (node (node (lf 1677860873) (lf 15033983072) (lf 1677860873) (lf 1677860873)) (lf 11879702671) (lf 122609976631495) (lf 3187075)) (node (lf 117110136283283) (lf 1515701) (lf 8265136760400524181660) (lf 3350935)) (node (lf 1286173) (lf 5839118407) (lf 61029808136231) (lf 3457393)) (node (lf 15503532199) (lf 16040730831) (lf 1007715) (lf 286750)))) (node (node (node (node (lf 873787397950718084) (lf 1335363) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 114912791199888) (lf 17181638840)) (node (node (lf 918828891648401540) (lf 14362173526) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 14967087323) (lf 3178773)) (node (lf 47830836371475) (lf 139100906021045) (lf 1843297) (lf 3260747)) (node (lf 123705863938201) (lf 180325276237832) (lf 15638241449) (lf 9663922192))) (node (node (node (lf 13221666949) (lf 16912449571) (lf 13221666949) (lf 13221666949)) (lf 1532067) (lf 51132995510293) (lf 208915598770268)) (node (node (lf 14161191059) (lf 16913358972) (lf 14161191059) (lf 14161191059)) (lf 1387137825643986964) (lf 53332555767885) (lf 3522847)) (node (lf 153933305790484) (lf 2621502) (lf 141302345474209) (lf 3211615)) (node (lf 55528357437477) (lf 6241787981) (lf 8389500973) (lf 10939990040))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 52232641372183) (lf 16846151871)) (node (lf 46732801155093) (lf 12416508055) (lf 139103053766813) (lf 3309867)) (node (lf 7969714099905612644488) (lf 6778691653) (lf 1603340847750348836) (lf 3359079)) (node (lf 125906229436549) (lf 15906480269) (lf 131407143362735) (lf 92369446043676))) (node (node (node (lf 84122371432583) (lf 15436636262) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 999917878962176150) (lf 3260675)) (node (lf 99516071190661) (lf 101716973658265) (lf 53332690034775) (lf 3473729)) (node (lf 103914654638229) (lf 6912794631) (lf 1612345298024710182) (lf 3359091)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 811059) (lf 548894))))) (node (node (node (node (node (lf 286739) (lf 15301640222) (lf 286739) (lf 286739)) (lf 1333091880732508196) (lf 6510223439) (lf 2056371)) (node (node (lf 92919001325701) (lf 16913031292) (lf 92919001325701) (lf 92919001325701)) (lf 3288719401) (lf 14564384981) (lf 3449251)) (node (lf 117110136348821) (lf 4228341787) (lf 52232909938719) (lf 3227973)) (node (lf 8117414157133615939724) (lf 127007486173319) (lf 128108608413863) (lf 3219847))) (node (node (node (lf 4630585349) (lf 14362632278) (lf 4630585349) (lf 4630585349)) (lf 385059) (lf 6107603027) (lf 2072827)) (node (node (lf 6493974569610265067656) (lf 15033262176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3557187603) (lf 16846151899) (lf 3375385)) (node (lf 118207768879251) (lf 139100905906333) (lf 1585320401457348688) (lf 3424597)) (node (lf 1335331) (lf 1695949) (lf 876643) (lf 9664225296))) (node (node (node (lf 2617319431) (lf 116559507521576) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 1531274456545656852) (lf 1153060609606779068)) (node (lf 1220629) (lf 103915996881045) (lf 68725987057693) (lf 3227943)) (node (lf 84122774184073) (lf 565315) (lf 9445746396616225063072) (lf 3473761)) (node (lf 88253503491431971867082756) (lf 7315628109) (lf 139104127590573) (lf 116558433779736))) (node (node (node (lf 22541666164743) (lf 15772057652) (lf 22541666164743) (lf 22541666164743)) (lf 3288719375) (lf 12617996332616565440534) (lf 140753462083774)) (node (lf 83418980732527781374738436) (lf 104465954128038) (lf 123709890863261) (lf 3473717)) (node (lf 17044376608787) (lf 125908377247941) (lf 1062977070778040516) (lf 3309933)) (node (lf 56628003282983) (lf 7449747535) (lf 7315529777) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 16912449566) (lf 1335429) (lf 1335429)) (lf 1333091880732491784) (lf 794705) (lf 137454121795762)) (node (node (lf 756688309476966532) (lf 126458065109076) (lf 756688309476966532) (lf 756688309476966532)) (lf 3288703017) (lf 15101272277) (lf 3358983)) (node (lf 7822230218758660702340) (lf 16845873339) (lf 15101321435) (lf 3424585)) (node (lf 52228882915351) (lf 5436399685) (lf 1071984270166999206) (lf 3441021))) (node (node (node (lf 9463472261) (lf 15302156388) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 14430150867) (lf 2056379)) (node (node (lf 7674638256168252850312) (lf 15301697636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532083) (lf 1810525) (lf 3490073)) (node (lf 14429642899) (lf 1564735) (lf 141302345490653) (lf 3359063)) (node (lf 811043) (lf 1695939) (lf 1925347) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 990910679573217476) (lf 17249034463)) (node (lf 29139004465171) (lf 846776247694688404) (lf 105180088500219139439820828) (lf 3408169)) (node (lf 119307817394327) (lf 1614019) (lf 15504023779) (lf 3342691)) (node (lf 95119098552453) (lf 15906513101) (lf 1135037413930401964) (lf 126454038577176))) (node (node (node (lf 1677795333) (lf 14362001475) (lf 1677795333) (lf 1677795333)) (lf 7449600047) (lf 122610110881991) (lf 2105569)) (node (lf 117108257235091) (lf 104465551376534) (lf 139103053717661) (lf 3211583)) (node (lf 10404369013426366930962) (lf 1026932878448541828) (lf 1062977070777794724) (lf 3375473)) (node (lf 11745435815) (lf 7449862223) (lf 1657385143260282928) (lf 10469859356)))) (node (node (node (node (lf 1597575) (lf 12080930868) (lf 1597575) (lf 1597575)) (lf 128104447385737) (lf 123709085573265) (lf 15638143161)) (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (lf 3288670225) (lf 1008925627905638552) (lf 3260685)) (node (lf 17044108140551) (lf 16845856923) (lf 14967070935) (lf 3162443)) (node (lf 10551960982613777399822) (lf 1477224662940811272) (lf 15638257893) (lf 3383707))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 1433763) (lf 14430134419) (lf 208915598884972)) (node (node (lf 1812127763) (lf 15772467302) (lf 1812127763) (lf 1812127763)) (lf 29140480991253) (lf 68725718605909) (lf 3490077)) (node (lf 13745439023113) (lf 1564859) (lf 123709890961617) (lf 3539287)) (node (lf 1859747) (lf 1053962173398220994) (lf 7315693645) (lf 85772107743256))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 990910679573102740) (lf 17248805055)) (node (lf 46731190542357) (lf 12416606359) (lf 123709890977949) (lf 3522857)) (node (lf 119307280490633) (lf 1613893) (lf 1603340847750594628) (lf 3457381)) (node (lf 125905424130181) (lf 13758931085) (lf 13503516619794991923246) (lf 10469228572))) (node (node (node (lf 2751602697) (lf 15301640259) (lf 2751602697) (lf 2751602697)) (lf 16040468655) (lf 118211661586583) (lf 3195139)) (node (lf 86321931657349) (lf 12416524441) (lf 9298167940976811278492) (lf 3375425)) (node (lf 1279072873654468628) (lf 6912860231) (lf 1612349146651181126) (lf 3482023)) (node (lf 127004935774343) (lf 14966972615) (lf 1007699) (lf 1335326)))) (node (node (node (node (lf 1089541) (lf 1597603) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 123159329751184) (lf 15571026104)) (node (node (lf 918828892453707908) (lf 15772336214) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318457409704) (lf 14832853203) (lf 3277077)) (node (lf 47830836371463) (lf 139100906021021) (lf 53332690051153) (lf 3293515)) (node (lf 123705863938193) (lf 180325276221448) (lf 128108541542568) (lf 9663963152))) (node (node (node (lf 13221798021) (lf 16912769148) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 1531274456545771588) (lf 139105067180221)) (node (lf 10403111059) (lf 1387137825643986964) (lf 68725987057749) (lf 3227941)) (node (lf 1261021641035644936) (lf 21475344432) (lf 9445746397716005191888) (lf 3318163)) (node (lf 29139809902597) (lf 7315529805) (lf 68726792429645) (lf 92369177608216))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1540282755446358086) (lf 16040845503)) (node (lf 29139004465157) (lf 12819259559) (lf 123709890928845) (lf 3326251)) (node (lf 7969822190145161576596) (lf 5704818693) (lf 128108474425541) (lf 3408231)) (node (lf 6641602578041397330052) (lf 8707854109071898083468) (lf 16040714415) (lf 98966515908636))) (node (node (node (lf 92918464454791) (lf 876611) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 972895731106496662) (lf 3293443)) (node (lf 117108257235077) (lf 12416622761) (lf 53332690034719) (lf 3506497)) (node (lf 121508719763613) (lf 56630687948871) (lf 1612349146650951718) (lf 3391859)) (node (lf 1384489) (lf 16040714383) (lf 679987) (lf 1597470))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874334) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 6510223437) (lf 1859795)) (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 3288719401) (lf 119311441764505) (lf 3482023)) (node (lf 117110136283269) (lf 11585104751532957909018) (lf 52232641437727) (lf 3342661)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 127008828350631) (lf 3375485))) (node (node (node (lf 2483200005) (lf 15033172003) (lf 2483200005) (lf 2483200005)) (lf 876591) (lf 5704933395) (lf 16980599003)) (node (node (lf 7674566190327676371080) (lf 15772418144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482931) (lf 14967070875) (lf 3408153)) (node (lf 10268893319) (lf 851282596235411612) (lf 193520556818512) (lf 3473749)) (node (lf 303139) (lf 1679555) (lf 1007723) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 119311307530437) (lf 1139548160517701820)) (node (lf 15944596496403) (lf 846777897163571364) (lf 68725718556749) (lf 3309863)) (node (lf 119307280507029) (lf 581699) (lf 1859683) (lf 3490145)) (node (lf 88255274378863047984037892) (lf 7315496973) (lf 130307497500845) (lf 117657945423896))) (node (node (node (lf 1677795335) (lf 138550545711156) (lf 1677795335) (lf 1677795335)) (lf 4228243495) (lf 122610110882003) (lf 137454927200446)) (node (lf 83418980840616371454885892) (lf 104465954128022) (lf 139103322218653) (lf 3506485)) (node (lf 32437673631771) (lf 125907840311429) (lf 1062977070778040484) (lf 3211631)) (node (lf 56627600613383) (lf 5436465167) (lf 202317522370640) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 11274616867) (lf 1597573) (lf 1597573)) (lf 128104447402149) (lf 6510223377) (lf 17248887001)) (node (node (lf 1155085) (lf 14227955796) (lf 1155085) (lf 1155085)) (lf 401453) (lf 123709622493337) (lf 3383707)) (node (lf 1237015) (lf 12819325107) (lf 123710025162959) (lf 3457353)) (node (lf 52231030431771) (lf 4765294601) (lf 1044962122311188646) (lf 3473789))) (node (node (node (lf 10000343173) (lf 15435874339) (lf 10000343173) (lf 10000343173)) (lf 1417379) (lf 14698586323) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 15772450916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466515) (lf 53332555817045) (lf 3522841)) (node (lf 14429642887) (lf 4228341791) (lf 123710025179345) (lf 3408215)) (node (lf 1351843) (lf 1794255) (lf 2056427) (lf 125353990062096))) (node (node (node (lf 79187223900077411688054791) (lf 11275165736) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12685025453) (lf 990910679573217428) (lf 17249034431)) (node (lf 46732801122323) (lf 846777897163456660) (lf 105181121531399715726917660) (lf 3424553)) (node (lf 119307280507017) (lf 1630403) (lf 8634112179769926238370) (lf 3375461)) (node (lf 125905692598437) (lf 14027432077) (lf 1957999) (lf 10201423896))) (node (node (node (lf 2751537157) (lf 14362894422) (lf 2751537157) (lf 2751537157)) (lf 11879702695) (lf 122610110881943) (lf 17249050849)) (node (lf 99516339626131) (lf 12416622761) (lf 139103053652125) (lf 3277119)) (node (lf 102265051635858) (lf 1026937276495052932) (lf 1892455) (lf 3408241)) (node (lf 127005338443943) (lf 14027448519) (lf 202317522141232) (lf 15771861020)))) (node (node (node (node (lf 1335443) (lf 548899) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 123709085556881) (lf 17181769944)) (node (node (lf 95118293082253) (lf 125358687682646) (lf 95118293082253) (lf 95118293082253)) (lf 401425) (lf 1794139) (lf 3490065)) (node (lf 47830836387863) (lf 9224227824150620029082) (lf 14967038159) (lf 3195211)) (node (lf 10551960982613777367054) (lf 1477224662940811272) (lf 128108608659625) (lf 83572547584016))) (node (node (node (lf 13221601413) (lf 1335403) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 8043744303020015894674) (lf 208915598884956)) (node (node (lf 82814444134824463330082835) (lf 138553901154406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 169328347856932) (lf 51133398294557) (lf 3522845)) (node (lf 1261021641035644936) (lf 1564847) (lf 123709890961569) (lf 3178845)) (node (lf 1351717) (lf 1679437) (lf 7315693613) (lf 10200793112))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 1761367) (lf 16846282975)) (node (lf 29138736029701) (lf 12819308711) (lf 139103053766869) (lf 3244331)) (node (lf 119307817394313) (lf 5704884293) (lf 1603340847750594596) (lf 3506533)) (node (lf 125906229502117) (lf 15906611405) (lf 16040911055) (lf 10469269532))) (node (node (node (lf 2751668233) (lf 15302418532) (lf 2751668233) (lf 2751668233)) (lf 12819226791) (lf 122609976533143) (lf 3227907)) (node (lf 99516339658901) (lf 1515689) (lf 9298154428528259072156) (lf 3408193)) (node (lf 1279072873654419468) (lf 6912925767) (lf 1612349146651181094) (lf 3506545)) (node (lf 15503581351) (lf 16040714439) (lf 1007667) (lf 11274616862)))) (node (node (node (node (lf 872488965) (lf 14227767331) (lf 872488965) (lf 872488965)) (lf 8560118009301034123400) (lf 123159329734800) (lf 2056315)) (node (node (lf 113261375774854) (lf 138552827412566) (lf 113261375774854) (lf 113261375774854)) (lf 97318457409680) (lf 16846135515) (lf 3326229)) (node (lf 10256524826167014998022) (lf 103915996946589) (lf 1585320401457348688) (lf 3342667)) (node (lf 123705863905425) (lf 647245) (lf 1925227) (lf 10939924496))) (node (node (node (lf 7231862348606289805445) (lf 98967321215016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430754) (lf 1531274456545771540) (lf 139104127525053)) (node (lf 12013723795) (lf 169328347742228) (lf 53332555767837) (lf 3309861)) (node (lf 153933305790472) (lf 21475344432) (lf 9445746397716005191840) (lf 3375457)) (node (lf 55528894308389) (lf 5436448781) (lf 68726792429613) (lf 98966247473176))) (node (node (node (lf 13355901063) (lf 125356405981236) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 1540282755446358038) (lf 140754267521246)) (node (lf 46732801187861) (lf 12819259543) (lf 139103322218709) (lf 3375413)) (node (lf 7969822186296669536392) (lf 6778560517) (lf 130307766132933) (lf 3457383)) (node (lf 8412490009117514285188) (lf 1695823) (lf 1076488969238724782) (lf 10469531676))) (node (node (node (lf 92919001325703) (lf 1925187) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 999917878962077846) (lf 3326211)) (node (lf 117110136316053) (lf 12416622745) (lf 53332690001999) (lf 3522881)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 128108608643271) (lf 3252619)) (node (lf 22542605918217) (lf 1712209) (lf 1666398938913718322) (lf 14227767326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x117245ec37708b9 0x1d0a45fc37d09fe 0x230e35488c18f02 0xa9c17348c58a46) (w 0x2326211845e918f 0x232e31985f50879 0x1a14343878d0e4e 0xd6c2ad87530eaa)) (q (w 0x1e2c3a848cd8b66 0x118a468c76f119f 0x1a9434788d38e5a 0x140446bc13f11ab) (w 0x26e1ea809a91b3 0xae246dc50108c5 0x145c23c48dd81b6 0x23863ca872c91bf))) (q (q (w 0x1e2c3c448e38e12 0x18cc473c74111cb 0x61a475c52311d3 0x1632476c3d507a2) (w 0x180c32f48ef8c12 0x624185817091e3 0x238435248f38302 0x117a47bc45f11eb)) (q (w 0x3c400d48f98bfa 0x23ee226844f0076 0x23f63208603089d 0x10fa47fc6250c81) (w 0x3ec00d49018846 0x23943b7490381d6 0xae2482c5e70c66 0x24262fe890781a6)))) (q (q (q (w 0x23fa46dc11711b5 0x2436433890b8cd2 0x1c82487c5490ae9 0x1bda488c72d0f2a) (w 0x189432249138f16 0x245e3ca873e922b 0x17fa48cc9110881 0x185a3bdc68f0ef6)) (q (w 0x1e04371491b8cd2 0x1d7c3ba8732923b 0x24863c58722923f 0x245c39649238e82) (w 0x1d1a492c521122f 0x24a637e89278e92 0x1b82495c33d0a4e 0x249c292492d9226))) (q (q (w 0x24c63a08524925f 0x1482499c7810e49 0xc0441f45219246 0x1894321493585fe) (w 0x74c457823e926f 0x1bd249cc1af0396 0x19ac48a493b8f2a 0x24fe3ca8786927b)) (q (w 0x8fa350c6a1023d 0x3fc3f149418396 0x16c432349438fba 0x3fc41f4945895a) (w 0x1e543b64947908a 0x1a2435a49498eb6 0x252e39f85268d6b 0xe8c36d873d0e39))))) (q (q (q (q (w 0x7c4174494d8456 0x254615582c8929f 0x3cc00d495381e6 0x8ac34086dc92ab) (w 0x255e0f882ea8dbb 0xb9a4acc7410a51 0x17ec2ac495b855e 0x257e196833e92bb)) (q (w 0x250c07b80f910b1 0x2586276844e9287 0x258e26c84eb0769 0x1b824b2c929067d) (w 0x1d2437349678f16 0xaec4b5c72912d3 0x1dd4393496d8882 0x1564220896f8eaa))) (q (q (w 0x25ce491852892e3 0xb224bac1f30b21 0x7b417549778646 0x25ee19a823e92f3) (w 0x11124bec92d0681 0x1d24394497f92e6 0x260e33486189303 0x8724c2c2fd0c31)) (q (w 0x1d6a4c3c1af0362 0x262e3a789898f2a 0x19124c6c60b05d1 0x17f4220498f895a) (w 0x1b6e36d822a9323 0xed24c9c3011091 0x6a4cac49b07a2 0x5da3fec7f50ffa)))) (q (q (q (w 0x6cc1744997898a 0xa9c4bb49998362 0x247648e878c92ef 0x258c47d499b8572) (w 0x26763c0878c92c7 0xafa4aac10712a9 0x267e0df829312fa 0xd024d0c5b30c75)) (q (w 0x1dbc2f849a38526 0x269e1b48450934b 0x26562288995089d 0x26a617c82f30f7d) (w 0x11ec4d5c64d0c19 0x26b621682db05a6 0x26be07a80e90035 0x16cc4d8c5670f95))) (q (q (w 0x244c3c449b38b62 0x1b843c586cc9227 0xa4c15b8205136b 0xa5c1a049b7837e) (w 0x26ee062815e9373 0x1be24dec0f502c5 0xd044dfc6cf0f02 0xa4c4e1c2051383)) (q (w 0x271e1e985cc938b 0xae24e4c2f30c39 0xb4c30649cb8bfa 0x26ce0db89b2939b) (w 0x1cb434786f51345 0x274616b8666939f 0x14043db49d38c3a 0xae42fe845d13ab)))))) (q (q (q (q (q (w 0x1a3c342872d0dc6 0x18dc06287870f1a 0x1f4c27a84c5089e 0x274c301861f1236) (w 0x115c1c483af07ea 0x18428d8371069e 0x2e400d49d382e6 0x1134227847b0076)) (q (w 0x1296216849f094a 0xe0421683b5139a 0x6c41a789d30f8e 0x1f442c3858900c2) (w 0x274e3df85850c3a 0xe2430b89ad0c39 0x1841a789d3074a 0x17c24d6c5850b0e))) (q (q (w 0x103414982051366 0x1a0c366876f1367 0xbdc3de86370f12 0x23ec25684ed0fa6) (w 0x6c41a786030c3e 0x18742c3806103c6 0x274e4d687b50b0a 0x258a0c1c1710305)) (q (w 0x6c41a78389085a 0xd541c9496380c2 0x18742c489d093af 0x258c1fa89d30b0a) (w 0x26b63e889ad0f6a 0x1a1c36787731365 0x12b422649b38d0a 0x1cc63c0873093a3)))) (q (q (q (w 0x18744d682b31351 0x16c44d849ad8b0a 0x8142f881b7037e 0x1a1434386cf0ee6) (w 0x1c324d8c6f90df6 0x27663a189d38f02 0x19924edc5270736 0x189432f49dd85ae)) (q (w 0x278630989dc93bf 0x19da4f1c0750f2d 0x1c36b89e58efe 0x15a412b85cc93cf) (w 0x95c11049e98aca 0x8fa4f5c5cd04a2 0x1e0436749ed8642 0x114a4f8c77113df))) (q (q (w 0xc6c4f649f3895a 0x1c4f2871893db 0x249c29349e58746 0x23a6474851e93eb) (w 0x18344fbc64f05cd 0x1e2431b49f9855e 0x239c31b49fb8d06 0xb2a4ffc52913fb)) (q (w 0xda44f449419282 0x1a3c28088d29403 0x43c1c987090f6e 0x111c00d840d13f2) (w 0xd3c4f48a0106aa 0x161403081b106e2 0x1c62469c7d10b0e 0x17cc2ab4a038efe))))) (q (q (q (q (w 0x281e15382ca940b 0x6dc0df87bf12aa 0x1dc434286cf040a 0x7cc3de82930be2) (w 0x103446987cb0b66 0x278430c86690fa6 0x1f1c1c483a507ea 0x6c41a789ad090a)) (q (w 0x16242c2806103c6 0x1c8c3c5870a91a7 0x8fa4f0c393135b 0x27a18ec31d064a) (w 0x6fc2ac4a0984f2 0x19fe340867e9417 0xe8c34987830e29 0x15a412889c68d03))) (q (q (w 0xbf40e985670442 0x271e2fc85548d27 0x1a0c3918751087a 0x6a507c70b141b) (w 0xab43064a1181de 0x1d0c4d987449427 0x78c20687d30a52 0x1f4c25e85870b0a)) (q (w 0x7cc3de88d30f8a 0xd542b248d38cd2 0x23843c349b3887a 0x285e39f8522942b) (w 0x1cb422e4a19897a 0x108c50c8a1b8d1e 0x254607789509433 0x8fa50ec1bf0409)))) (q (q (q (w 0x4044bb4a1f855a 0x1cb43478a1692ef 0x2332510c45d142f 0x37c21f4a23837e) (w 0x125430b4a25897e 0x28a64d48618944f 0x149a469c8d30b0a 0x26c41a04a2b881a)) (q (w 0x14a24d8c293081a 0x78c4d84a2d91ce 0x161446981f30f7a 0x11b44ee48d38b0e) (w 0xcea4d8c6170c32 0x28c62918a2f9252 0x28ce15c892d0675 0x148a51ac40d0a51))) (q (q (w 0x285c46d4a3793fa 0xe241fa89dc942f 0x26c4030834f0c32 0x28e6242861693bb) (w 0x277251dc293067d 0x8fa4eec5890b0a 0x244c31a4a3d8c5a 0xa72520c341147f)) (q (w 0xa4c10542118422 0x1c4434486d31487 0x1dc522c40d0736 0x18d2524c847148f) (w 0x45c46c4a4b8b76 0x20fc3fc807711b3 0x293e3a48710949b 0x1a2c3574a518da6))))))) (q (q (q (q (q (q (w 0x2912529c1410d5f 0x295603b81e306e2 0x290252bc1f3108a 0xe6a52cc2930b66) (w 0x43c09f4a5b80ee 0x297e209852694bb 0x1f72530c35b0879 0x24cc3c64a6381aa)) (q (w 0xd54319844514cb 0x299e2b385690b62 0x29a631b85f5087d 0x1a14344878d0e52) (w 0x1a344c6e30dce 0x19e633c86778cee 0x17f43428725087d 0x1a2431b82b90f1a))) (q (q (w 0x2316462814094d7 0x502536ca471095 0x16cc2aa4a6f80ee 0x1d4421e85f914e3) (w 0x234a3a8c6830e46 0x1dc1cc4a5594aa 0x29d61ad885e94e7 0xb9a53bc0db14d5)) (q (w 0x29e60d881f7143e 0x1b3a53dc2a7058d 0x1a2c36a46cf9182 0x14a44ec83948dab) (w 0x7be0f7823e872b 0x1dc460c40d0735 0x1ba634586e894fb 0xe4a4f3c9e70455)))) (q (q (q (w 0x75c53d4a7f8e16 0x2a0e1798a069503 0xe52542c9d90a51 0x291c3d0840d00e6) (w 0x8fc13c826f0152 0xf241ea860d0c5a 0x23421a82ab0756 0x74c0eb801b06d6)) (q (w 0x15942b38355007a 0x78c0d88371069e 0x1d0451a427980c2 0x1e24543c683072b) (w 0x183430f86331513 0x76c00d84350556 0x16c403081b1069e 0xdac01d8a829517))) (q (q (w 0x9e4545856907a6 0xd542b44279869e 0xae2546c1b71517 0x2a462fb8a8f8d12) (w 0x20fc53bca7701b6 0x2a5625e8a471527 0x2a5254bc4bd14ed 0x78c1b8827903e6)) (q (w 0x10e446985870b0a 0x10341c94279897a 0x12f453b88d2952b 0x2a6e206897e9533) (w 0x10fa36bc6d70455 0x2a7e3198a9d94ca 0xe8a550c5f30aa9 0xc6411f4aa38e32))))) (q (q (q (q (w 0x244c31d4319863e 0x18141868940954b 0x17d431b49418b5e 0x1c8c3c4843d154f) (w 0x1dd43b94aa98d06 0x17c4555c7450ee7 0x2a144604aad8a52 0x1dc558c40d155f)) (q (w 0x14a44ec83929567 0x2ade206835b156b 0x7cc25e8ab31096 0x103455a4ab386e2) (w 0x234c13c8ab29573 0x2ace1ad839284f3 0xe4a55dc6691161 0x26c255ec6850e1a))) (q (q (w 0x214a4d8c5890b0a 0xdc40f18a4703e6 0x26c64d88669157f 0x1a9a54dc4bf1535) (w 0x1c2a560c6e10f16 0xa4c50e4ac3919e 0x2b1e46786cc958b 0x1bfc2f8868b0ef1)) (q (w 0x2b2601c82c88d17 0x26c2565c0310119 0xb2213cc8d304f2 0x36c15d49b184a6) (w 0x1c3e3ba870e959b 0x36c5314acf8d56 0x2b46567814094c7 0x2a2569c35512fd)))) (q (q (q (w 0x26b42204ad5813e 0x2b661798a7a95af 0x1e8256dc6f9067d 0x230256ec07700e6) (w 0x14a2568c07715a2 0x2b860a08adf9186 0x159a571c2f3118d 0xd542204ae58b8a)) (q (w 0x24843534ae78ad2 0x1a575c44115d3 0x822338c6730ce2 0x1c8c21f467380ee) (w 0xd02576c6a70d06 0xe45084aef8dee 0xbcc18c8ad90592 0x3043064a11854e))) (q (q (w 0x2bce3ba86d095e3 0x45c4064af58d56 0x2be647a846095ef 0x22c255fcabf11a5) (w 0x2bee0db81bf0ad2 0x1fe257ec4950c39 0x14043fc4aff942e 0x2c0e3748acc9603)) (q (w 0x6c05d80b913f1 0xbcc56c82c90072 0xcb457149f9854e 0x1bdc09d833b021e) (w 0x1c8c3418b058d4e 0x140450b4b07887e 0xcd4405823e942f 0x16bc51e4b0995c6)))))) (q (q (q (q (q (w 0x3042518436947b 0xb8c51e860d0cce 0x31454182531612 0x6c415389f9160e) (w 0xd3c0fb87f90872 0x108c2c3858900c2 0x128e1b884bd142e 0x285e21f8ae90275)) (q (w 0x2b360d381ab1599 0xcea251ca970945 0x1e245344b07865a 0x12f458286830e46) (w 0x27742518a9910b6 0x2c164698279157e 0x28460d881f71421 0x225c2d885f51365))) (q (q (w 0x1c8c4d0863b0c6e 0x28443f249b38f12 0x2a6442d8b0501aa 0x1841a784a3113a) (w 0x2afc4ee827911a6 0x2a663c086a88947 0x2c1609d8abf8df2 0x31409d4b09867e)) (q (w 0x128a586c10f1617 0x189433044a38cd2 0x16142518a26961f 0x9e628d843904f2) (w 0x502251c34f0711 0xb5c5874a2780da 0x2c462c485850c32 0x295a49dc93b0e59)))) (q (q (q (w 0x11ea52bc8d304f2 0x236c3fb4b13885a 0x2c4258ac68f0e5a 0xda42b44b118cd2) (w 0xd0455f813e962f 0xc3418486669633 0xe241d883f5047e 0x18741648253090a)) (q (w 0x7dc17982a71506 0x1840d8834f12aa 0x21124aac5890b0a 0x9e44aa8a5503e6) (w 0x25561498a4084f3 0x82252ac0d70281 0x1842514b1b837e 0x2c7e04b80aa963b))) (q (q (w 0x2c8615c85f70c6d 0x2c8e34186e10f12 0x12144b14b258e82 0x16cc5364963963a) (w 0x1ab44b482b894db 0x203258ec13b12d3 0x245c2934b278a02 0x4fa595c4631653)) (q (w 0xda422a4b2d959e 0x1dc46c880c965f 0x7cc42988d306e2 0x22c2598cb11113e) (w 0xafc58d8afb06ca 0x1a0c34386e10da2 0x129435386ab076a 0xb4c069860d0282))))) (q (q (q (q (w 0x258c30e80770fe2 0x2cc41c08485085a 0x6c41a788bb10a6 0x161c2c2806103c6) (w 0x234c0f98a571622 0x50457a8b1a8d0f 0x1f6c1b280770fd2 0x28dc25684c5089a)) (q (w 0x258c4ca83b5018a 0x13e42d7861f094a 0xb6c169847b0c1a 0xe04242842d0c3a) (w 0x1840f181b1069e 0x7cc52b85870b0a 0x1f52252c68711a6 0x1f943ed807711b2))) (q (q (w 0x6c41b8834f11f6 0x8043fb48fb80c2 0xcec1a082bf0322 0x1bdc371813b0282) (w 0x1e3434186850d4e 0x12b431b8a370f12 0x18144fb420191f6 0x17f42308a488d0b)) (q (w 0x1a0c39686e10572 0x4ec35286a70d1e 0x8043098685021e 0x187c30181e306e2) (w 0x295c0f98687094a 0x61c3ea420191a6 0x6c12a8253017a 0x2caa0c3c3690ace)))) (q (q (q (w 0x1b8e28086e1881a 0x43c1b8834f030e 0xdc45248a3d14da 0x12b430184530b62) (w 0x61e30f86370c6a 0x292247dc0770fed 0x1a9c09f88fb11b6 0x1e2434786830e5a)) (q (w 0xdc408781870f0e 0x12b45448636830f 0x61c3428613089e 0x180c30f8201018a) (w 0x161403081e30362 0x7dc0f98a570b0e 0x61e252868711a6 0x1cb446d8a470fed))) (q (q (w 0xcb419d86f50d1e 0x8060f18a490cce 0x1e2c3c486370c3e 0x234c2c48371072a) (w 0x1a0e343838107ea 0x1a3e21882af0c19 0x1a0c26281870401 0xfd42c483710d0e)) (q (w 0x216a0c3c8d30702 0x234c1b88187149a 0x27740f9838104f2 0x314529874a830f) (w 0x13e44ca85230403 0xb6c41f847b00ee 0xe24242842d05ee 0x13144328061069e)))))))) (q (q (q (q (q (q (q (w 0x219c43289630fba 0xe24242861d094a 0x9e458888d3069e 0x1842c28a57030e) (w 0x1d2437e89a2830f 0x1b9c59042798e8e 0x26a430e44a58f22 0x4cc2c284910d07)) (q (w 0x24a42944687830e 0x234e17c81868f13 0x2ca247dc66910cd 0x48c21b4995881a) (w 0xc2418688c70c1a 0x2a0c1648253047e 0x23ec48182a703ee 0x122c1c483b1075e))) (q (q (w 0xd3c0d888d30c3a 0x61c2c3858500c2 0x4cc2c28a290d0e 0x1e54384430d830e) (w 0x23ee25f87f08d0f 0x27de3a487570ab5 0x1614514c48b0c39 0x2a52523c18705f2)) (q (w 0x1b4c5624a498e16 0xd6c1c987110e92 0x1dfc0348676949b 0x3841d18719148a) (w 0x110425784bb019e 0x29243c58723087a 0x22e4441883b0846 0x19dc1aa89e88cef)))) (q (q (q (w 0xdc40f18a4d1162 0x227c2c2830d0b0e 0x29a186c1f310a6 0x103418646778102) (w 0xd3c1c483df074a 0xc363348a4700c2 0x186418686691125 0xc360c382f90b0a)) (q (w 0xe2238cc4910c39 0x1c6418683b11452 0x1614030834f05f2 0x1e54365430d830e) (w 0x292614887b28d97 0x108c25f89731449 0x294e06f8a8e949b 0xe2252bc6890579))) (q (q (w 0x1c62536c3f50916 0x1d242524a8f8602 0x2bee51280df0e52 0xdc421185011441) (w 0x26ca588c30d097a 0x161458889b3950e 0x2a1e18684bd0b0e 0x19da588c4bd1469)) (q (w 0x12f44d94677812a 0xc2e18583289367 0x2ac0c48181049e 0x5641588af09637) (w 0x28c108823f147a 0x199a051c1b104de 0x1fda108c62d066a 0x2b404388051446))))) (q (q (q (q (w 0x25c2e685650146 0x19dc00d836b1636 0xacc31781b1135e 0x103452640a38872) (w 0x2bea137c1990faa 0x28a158c423097a 0xe941d88061069e 0xac43ea83f907de)) (q (w 0xe941d784f104de 0x146c030834f0712 0x26cc25e84390c5e 0x16142c38187150e) (w 0xa5c19e40a3861a 0x1d2437e834084df 0xcd629482b18e8e 0x1e6a33bc2910681))) (q (q (w 0x12f43a385290826 0xcf414b879a935f 0x288427c8667065a 0x1bf43c886370c3e) (w 0xdc405189af0e92 0x26cc21184bd0b12 0x16142c3830d150e 0x1d243a38a2a8147)) (q (w 0xa4c28083410dfa 0x7cc42287ff0e8f 0xbe40c385850e32 0x1c624d7c0a3030e) (w 0x26bc44389b385f2 0x28e05181870b0a 0x1b4431a87750f1d 0x16cc4db8ac50bee)))) (q (q (q (w 0x26de180861c935f 0x122c511c2f90c39 0x61c2c280a3150f 0x2bee17f861c8147) (w 0x286258dcab710bd 0x216418683711602 0x16140c388d30e32 0x28e0518a4710b6)) (q (w 0x844469c2530655 0x6c45088a8313f2 0x16242c38061069e 0x18bc1fa890313f3) (w 0xd3c1c483b1061a 0x6c40518061148e 0xbe430c40a3830e 0x28e05181870b0a))) (q (q (w 0x18d20c3c4910c2d 0xbcc30c430d9336 0x1dd435581409337 0xa4c508c20b0da2) (w 0x1be41a04a1980ee 0x15a41e98566948f 0x15541aa84549643 0x18d431d85f3095a)) (q (w 0x18ec532843c9653 0x29b44fc4b3186b6 0xd3c0d8890315f6 0x229c334858500c2) (w 0x240e05189dd0cda 0x1d42f889f10415 0x94405487ad0822 0x8fc01e85670b62)))))) (q (q (q (q (q (w 0x8441b58033006e 0xfd41f783f913d2 0x18742458389074a 0x240c42e89af1142) (w 0x78c17c81f70e32 0x1614030834f0362 0x22a445385890b0e 0x19b405182930cd2)) (q (w 0x1aac09f421193ba 0x82c368c6d10eea 0x1f2414980771207 0x19b405181e30422) (w 0x45c40149af93ba 0xe0444a89af13e3 0x277433682110f92 0x11ec1c449af8146))) (q (q (w 0x199c30186850c26 0x27742c48061069e 0x27c444a4685935e 0x277433682110f92) (w 0x273430e4a6d8146 0x1934536846d08e6 0x43c2c385850d0a 0x11a444a446d93ba)) (q (w 0x1874401860d022e 0x11b432782d705ba 0x8443e485870b0a 0x11b605189dd0cda) (w 0x36c3f389631111 0x27e442e858781a6 0x1e04354813b018a 0xcb432a833f0df2)))) (q (q (q (w 0x1f2414988a70cd2 0x28c4ee866d0422 0x161a326c46d135e 0xd022c3c0a3114e) (w 0xa4c2c38685960a 0x277433682110f92 0x84623689af0146 0x2b8c30e84710711)) (q (w 0x1934108885d05e6 0x19b42c28061069e 0x8464d780a313ba 0x21221c4c42d08a1) (w 0x19b4051821103e6 0x1324529421193ba 0x161e3ca874e88db 0xaec326c5fb0aad))) (q (q (w 0x240453286368d53 0x18724b1c0df0992 0x1dc50849af890a 0x277603b820a939b) (w 0x27e600b80130261 0x1184508c5f90ae9 0x29b6264890094a7 0x122430d4b0581aa)) (q (w 0x2cd6208839a9667 0x253259bc4c9087d 0x4e259cc16702d2 0x123430d4b3b95d2) (w 0x16542a6858e967b 0x2c0048130967f 0x35459d84409683 0x26764ce87529677))))) (q (q (q (q (w 0x11e25a1c55b0c6a 0x2b2456c4b458a1e 0x11e25a3c2a71593 0x11f25a4c4330a16) (w 0x10fa5a5c12d086a 0x1ffa5a6c8c91222 0x1d243b04b4f822e 0x2d4e357813896a3)) (q (w 0x4e25aac3550ad5 0x24fc3ad4aed95da 0x2a7654e8636927f 0x247c2304b578992) (w 0x2d443884b598afa 0x2b3c09c47118af6 0x1e2c3ae4acf8736 0x2d6e49f857496a3))) (q (q (w 0x2d7602f806105d1 0xe625afc4f70a79 0x9540c44b619586 0x2d962fc857a96c7) (w 0x2d9e2f489490ae9 0x16325b4c8e30731 0x1e043b84b6b8a9a 0xb9c13b81fa96db)) (q (w 0x11825b7c60b131a 0x108c1bb89011222 0x58c01882ca96e3 0x17cc2ba4b7381f6) (w 0x110c532863896eb 0x1d4e3c0875296ef 0x1d7a5bcc96f0aa9 0x2d44391475f8eea)))) (q (q (q (w 0x11025bdc57b16a3 0x2dfe2118b7d94ea 0x1d6a5c0c12b1331 0x16cc31a46cb8d96) (w 0x2e161b885929707 0x2d0a5c3c1e30b9e 0x1ca25a1c35b0b66 0x1614174472993ee)) (q (w 0x2e2609589f788fa 0x2e2e0f1810f05d1 0x5723aac7750ea9 0x18723bac161005e) (w 0xc244694b8d8b2a 0x1c32469c2cb0592 0xe742f8870d96da 0xb925b6c0750822))) (q (q (w 0x120c5894b8f83ee 0x223421188988907 0x161e2c3872c9723 0xddc1ad84610ab2) (w 0x3fc228472d8a92 0x2e5630482c69727 0xe725cbc3550739 0xf342a24b998822)) (q (w 0x19fe33f80069737 0xe725cec51108fd 0x7e41744b9f80ea 0x11740c681749743) (w 0x1e2c3c0872f0d66 0x25ea0c6c7230e4a 0x132431b46b3866e 0x1c9611b832a8e47))))))) (q (q (q (q (q (q (w 0xb923c0c1db0595 0xcdc330897b84f6 0x9dc1744ba38c4a 0xb2a5d2c2a7118e) (w 0x144423d49b19362 0x1bfe38086fe974f 0x10442f84ba9867a 0x2eb635988c69757)) (q (w 0x2ebe1bb85490af5 0x27b25d8c24d0539 0x19825d9c2a71746 0x2ec3064bb5947a) (w 0x1d6c3438398976f 0xb92343cbaf06b6 0x10443cb475b80ba 0x2eee06f8b369773))) (q (q (w 0x11425a6c4231699 0x9442b34bbd8066 0x16cc552833c977f 0x1aee38086ba9783) (w 0x1902394c7290879 0x280c3824bc38abe 0xd6c4584a038746 0xd412a81de978b)) (q (w 0x26e01b809a978f 0x2f1a02cc0591411 0x16ac2ef4a09835e 0xe2e1a7838a8bbf) (w 0x10da2a7c3530a9d 0xd341b5443786a2 0xdb61a6836c86d7 0x7ea1b7c34d06dd)))) (q (q (q (w 0x16a42e541fb8362 0x17362d485cc8b97 0x7720efc1af03bd 0x6bc0f041dd835e) (w 0x17062d085c083c3 0x7aa0f4c1a903d1 0xd141b141eb8352 0x7160d381c486c7)) (q (w 0x152a2eac5a30ba9 0x69c0e3454b8b4a 0x7260d381c8838f 0x27aa5a3c2f3168d) (w 0x131451b49eb8b52 0xa5614a8b6c978f 0x1a33ec67d000d 0x19ec00346758cea))) (q (q (w 0x13e346804e800f 0x8aa05bc699016d 0x1bac183422b8db2 0x19ee38a83a2860f) (w 0xe8a346c7170745 0x1c741d146998e36 0xe8e38f83a28db3 0x17fa2a5c74d0a95)) (q (w 0x1e5435c45ff8efa 0x13e3ca804e8d73 0xc1a05bc795016d 0x1e2c2ff43078f16) (w 0x1a5e3a486968bff 0x1ada356c7490d59 0x1e0c33d46b78e02 0x19d63c286748cf7))))) (q (q (q (q (w 0x1af2346c7850d19 0x1dfc36246bd8efe 0x1bae3bf87048d8b 0x1a34ac7690d29) (w 0x1da411540078ed2 0x1a663b486988457 0x1b6233ec73d0cf9 0x1bcc37846d98e7a)) (q (w 0x1b0637986c08de3 0x1a7a364c6f30d91 0xeb400d469f8de6 0xd461a8801a875b) (w 0x6a1a6c34d0035 0x220400d46f39032 0xd0e1a1801a8e03 0x6a1a7c34f0035))) (q (q (w 0xe9c00d435386a6 0xece1d9801a874f 0x6a382c8430035 0x21ac00d471590ee) (w 0x1c6e442801a8e2f 0x6a38ec86f0035 0x1f0c00d471f90f6 0x1d26439801a8e7b)) (q (w 0x6a3a6c8570035 0x1f8400d47698f4e 0x6600c83b48037 0xed23bec81d0769) (w 0x541da400f801e 0xed641c877c802b 0x1bca2a7c1b50a9d 0x20dc38046f3834a)))) (q (q (q (w 0xd0e40d83428e03 0x152a1a9c1b506a5 0x2044382454b835a 0x1c5641687148e0b) (w 0x1c6a38bc8210e2d 0x209438e471b907a 0x1c7e418871e8e3b 0x1d2239ec7bb0e79)) (q (w 0x20543a647499052 0x1da63cf87688e9b 0xbaa00dc7d90035 0x166c349477d94f2) (w 0x1aa60df86a88d27 0x181c31d85b10ad5 0x1dfe22a8451095a 0x1e0e0df895d056d))) (q (q (w 0x1e1615282a313cd 0x1e2e15f82b9037a 0xb2c4d8803103bd 0x259c46787828f2b) (w 0x1bdc46785568f07 0x16cc52c83410be6 0x48c1a6479f837e 0x2c8c37b47a7824e)) (q (w 0x1f0e06f84c90682 0xb923f0c1f30b1d 0x6345b8481991a6 0xddc21180df1776) (w 0x144c00a418d8992 0x96c322481d8a1a 0x180c42bc5cb1087 0x23f4227845507a6)))))) (q (q (q (q (q (w 0x9c414f486b89be 0x21be12681e0853f 0x18b44d8832b0591 0xaac165462d8c0a) (w 0x1acc173487383a6 0x3b407e870490ef 0xa5c2d98baa90f7 0x22161bb88609103)) (q (w 0x118c21583790cf1 0x141436c495d88be 0x7441654a598a0e 0xd425b6c2a714f3) (w 0x19025d5c98d03e2 0x10c41a6485790ae 0x11341e988569793 0x137c5e5c8ff0c4a))) (q (q (w 0xa940b280b6979b 0x233c4728b28816f 0x2ca644085b30ede 0x1e7a5e7c7550aad) (w 0x43c23e479f8526 0x9c413e80a497a3 0x1dcc20685f084fb 0xa4c2d983410df6)) (q (w 0xb3c504818897a7 0x155c2f9863297ab 0x27925ebc8cf11ca 0x11124f2c427084a) (w 0x10341ce4bd981aa 0x12fc06a897e97b7 0x2f7e544863a97bb 0x2ba60a08ae90889)))) (q (q (q (w 0x291a5f0c4bf01aa 0x172a5f1c1411532 0x13e42404be584ae 0x24844c882b897cf) (w 0x2a44535499192ce 0x2a46242861a94d7 0x279e0f281e713cd 0x17a25f4c6250cc5)) (q (w 0x102c1d14beb8b9e 0x3bc38b4bed880a 0x2fc6068814097df 0x251629489450be1) (w 0x268a5f9c4fd0a45 0x13e432f4bf58dfe 0x168c2f44bf78b9e 0x69c1024bf98b42))) (q (q (w 0x1c3514bfb8352 0x1d942e041218242 0x31422045c18db2 0x12bc5f947659242) (w 0x32c088813a97e7 0x2ffe37f834097fb 0x1a72600c2b10a4d 0x4142274c03800e)) (q (w 0x301e1eb8644980b 0x113a604c70d0739 0x31c33e4c0b820e 0x8342a985f0981b) (w 0x1dc1ad839c981f 0x102e20585289823 0x304e0328115027d 0x30562d085a30bcd))))) (q (q (q (q (w 0x69c0d685571055 0x306603b813e982f 0x220a4f9c0c513e5 0xd141a5887514e2) (w 0x16cc25e8bd69837 0x30760d3882b1076 0x12f44d0c8e51341 0x30862d38632983f)) (q (w 0x1142611c6230c6d 0xd1421e4c25818a 0x16942ab4c278692 0x30862d08c209853) (w 0x30ae0d481a70411 0x15ea073cc0301cd 0x3640a04c038096 0x13c3524c2d80d6))) (q (q (w 0x300e0248c02809f 0x652617c5490aa9 0x9940cb416d82da 0x16c4320419584c6) (w 0x30a62d08c289863 0xe6a550caa10c69 0x2c40734c338802 0x30d601e834c81cf)) (q (w 0x1dea61bc42d1809 0xcbc19d4c398a92 0x5b6132816c9877 0x3c00c80150e29) (w 0x30f6123863a84cb 0x1c6a61fc6ad0275 0x2bd41064c41820e 0x4142294af58282)))) (q (q (q (w 0x6bc61a4c43885a 0x3116198833e986b 0x311e2d085a50aa9 0x312622883d109e9) (w 0x1b6a625c8c3027d 0x1c72626c2850516 0x227400c800f002a 0x149c4ec839c989f)) (q (w 0x1bbe377833293b3 0x314619f89bf0415 0xcea629c4250879 0x50262aca990df2) (w 0x1abc6164c57957e 0x316e493852898b3 0x3176355870f0739 0x155262fc35f0731))) (q (q (w 0xdc423f4c61933a 0xf441b64c63821e 0x77a632c44f08a2 0x319e1798a7b168e) (w 0x304c5fe8c2d0cf1 0x31a61aa83989827 0xf44635c00f06d9 0xcea636c44f08a2)) (q (w 0x24842204a3f947e 0x10b4242844e98df 0x2f461b88bd098e3 0x148a639c8cf188d) (w 0x19a449b4c759252 0x78c087890298ef 0x31e615382e5118e 0x78c54c8a5d05d1))))))))) (q (q (q (q (q (q (q (q (w 0x297619f8c510df2 0xa9c1798c79065a 0x78c6284c798526 0x31f6206892a98f7) (w 0x1dc63c4c7f8526 0x32060838a8298f3 0x19142d884ad1419 0x17c2506c62518ee)) (q (w 0xfbc20c4c838b66 0x321e25e8522990b 0x197a644c4c50a45 0x6bc1634c8b8b5e) (w 0x16ac6454c8d8366 0x323e46185269917 0x12f43a84c918282 0x414083801a8ea3))) (q (q (w 0x325646785549927 0xd0264bcbed0a51 0x32662dd8aa5954a 0x2a962d984c51549) (w 0xed2649c0f31925 0x326e00d834f09b2 0x153a64eca9915b5 0xd4c4d5454f8b5a)) (q (w 0x2dba4d5cb4b08f2 0x10fa5a5c4751332 0x177a64fc5231246 0x2fa44ef8ca184fe) (w 0x301e6038c769947 0x31da652c9270a45 0x4bc23f4ca78b96 0x32ae21a83509953)))) (q (q (q (w 0x319e1798bb318cd 0x32b608283190591 0x319c321825715b1 0xbcc33486251766) (w 0x32be25e88cc98cf 0x10041c983e90a4d 0x32ce06a8b369963 0x32d61ac85bd0aa9)) (q (w 0x11e265bcc2710d1 0xf4c1b64cb986e2 0xf941f085749977 0xd1c1a28392997b) (w 0x33062818526997f 0x11e2661c1ed05c9 0x2a9c59b4cc58a2a 0x712663c92111ca))) (q (q (w 0x8442c642498492 0xfdc1c54cc98b16 0x128a666c5811997 0x333e02f83f508ee) (w 0x186a668c0c1086d 0xb404e4cd38916 0xb22016c0ab015a 0x19bc30d409d81ee)) (q (w 0x335e4728b8299ab 0x183266cc66d0c35 0x124c66a4cdb886e 0x337e26f845499bb) (w 0x2202670c55f10ad 0x2a82604c4111812 0x17e45bb4ce38b66 0x26042214b778be6))))) (q (q (q (q (w 0x18e42aa85f50eae 0x16c42b6444396ee 0x2dde2498cd88c73 0x57a672c37713b5) (w 0x18ea673c2e900aa 0x117a630c5b318c2 0xbaa674c523122e 0x33b60308ceb8caa)) (q (w 0x33be216847d08f6 0x28da678c12b08f5 0x24845dd8cf38bea 0x33d625e85230e82) (w 0x11f267bc8e11179 0x33a267cc12b131a 0x104c5564cfb8a02 0xfd41c54cfd852e))) (q (q (w 0x10d423e8cff88f6 0x17441ba85749a03 0x341655585289a07 0xd6c4bf4d078bde) (w 0xf42b181de9a13 0x34364ce863a9a17 0x343e0ae805302c5 0x344651b85f519d1)) (q (w 0xddc45e8bf70ae9 0x28b6516863a9a27 0xb2c68ac9b103bd 0x2d965b288bc9a2f) (w 0x2f9a394c35b0e51 0x3d43824be78842 0x28c2c64d1981d2 0x14042934d1b8b16)))) (q (q (q (w 0x16542a685649a3b 0x25ee13f897a9a3f 0x1c12690c42d08f9 0x2cfa691c10701e6) (w 0x1d6c5714d2583f2 0x2ecc322475b854e 0x2f62693c6250cd2 0x1740fd4bd986b6)) (q (w 0x16542a68d1a9a53 0x34b62ca86189a57 0x257408981190cfd 0x15d2697caa30746) (w 0x29c2698c463123e 0x1af45514a718a92 0x25ec51e4d33838a 0x34d635986650cc6))) (q (q (w 0x34de2a4835b12e1 0x294a69cc0731731 0x1922529c8e11312 0x2de42204d3b89be) (w 0x2cd60398b349a7b 0x2a0269fc0c51361 0x4043c04a81863e 0x350e0978d209a83)) (q (w 0x155a4e3c9c70881 0x10a46744d458a92 0x2f7a674c4b109f6 0xd026a3c4c10b72) (w 0x15343064c3d987a 0x352e61f86e69a93 0x3536226803b089d 0x10f26a7caa912b1)))))) (q (q (q (q (q (w 0x2144de4d519242 0x3556357813a9aa7 0x4ea6abc4bd184d 0x12fc2224d5981a6) (w 0xd1c54a4d5b81aa 0x173c6954d5d868a 0x309e2648c269abf 0xd0a6b0c96b0571)) (q (w 0x37c15c4d6381f6 0x359e12b81dc9acb 0x4ea6b4c6e90eb1 0xfd423e4d6b91ea) (w 0x121423d4d6d88f6 0x35c66b584609adf 0xae264acc950e5d 0x2fa23bdc77b0dbe))) (q (q (w 0xf442284d738cd2 0x31242274d75889e 0x1b943aa85589893 0x28d44d087409aef) (w 0x35ee1c088de9af3 0xe526bec5171add 0x173c2ba4d7f9242 0xc5418886629b03)) (q (w 0xc5638783988623 0x185a6c1c6ff0eb1 0x137422a4d858b2a 0x362633686169b0f) (w 0x11ea6c5c8cf1835 0x5c26c6c47900be 0xe0c23f44a7894e 0x10b42428d8c9b1f)))) (q (q (q (w 0x364e1b585689b23 0x276a6cac05d08f9 0x10344d24d9780ee 0x155442088cf0526) (w 0x16cc1a583450b32 0x21043cf8854934b 0x362e6c5872e9b33 0x11026cdc5c703b9)) (q (w 0x36761a2834901b6 0x21d46ae8ac31415 0xd142cc85951082 0x2b0c60d4d9f8696) (w 0x36861a283470726 0x23f466f855f0c2d 0x368e039813e99bf 0x369632f8ca10cc5))) (q (q (w 0x10b424380f912c1 0x36a63018d8c9b4f 0xd141a48aeb0275 0x36ae218844e95d7) (w 0x17326c7c1291b1d 0x15342b44dad84ba 0x35866b084409b5f 0x12ae286862b0955)) (q (w 0x36c61f883f30cc9 0x11346d9c6030c81 0x17ba6dac3c9079a 0x36326dbc2970822) (w 0x3b41a14db98866 0x36f62cc861c9b77 0x21c26dfc9d30df1 0xc046694dc19aba))))) (q (q (q (q (w 0x371614985ee9b87 0x103445e88e3197d 0x14043fd4dc78692 0x372e3c8863a9b93) (w 0x373625e8aa915dd 0x31c26ddc0fd1b75 0x6dc2b64dcf81f2 0x4a409283429ba3)) (q (w 0x374c07e89a69ba7 0x269e243842d08f6 0x11e26e9c5010a45 0x10cc23d4dd58716) (w 0x376615782e89baf 0x181c2b48d670ac9 0x66c6e488709bb7 0x377e0f9821c9bbb))) (q (q (w 0x371a673c12719cd 0x1fec66c88710a02 0x21e4228842d10da 0x1d8c37f8a3a9bc3) (w 0xb9c0f1832d0af6 0xd2c1a3860b131a 0x2a1465f4de3824e 0x12b429d8871081a)) (q (w 0xe5c52784a4950b 0x18c03d87a50822 0xd141a38a8502c2 0x33ba3d2c4ad024e) (w 0x1e944414a85824e 0x21546f1844d0cd2 0x3b407e80ff0686 0x210430d8de1018a)))) (q (q (q (w 0x336443847a590f2 0x1c9c3878d5d19df 0x21c40cd815c9bc3 0x11046ab87df018a) (w 0xd141a48de1184e 0x24846ab8cee984f 0x309c08784610e5e 0xd241a386691106)) (q (w 0x33b41c54c278c36 0x4ac23e847b07ea 0xb9c32a847e99db 0x33b45b7860b16ba) (w 0x309c436812b16df 0x2e3430d87a510d2 0x1e96511881b0b36 0x1e92676c95f05d9))) (q (q (w 0x124c6e047a585f2 0x1184399870f19df 0x1e940878349068e 0x1df26e0c12b10da) (w 0x378643f881b0d66 0x12b427c83ff0a81 0x378412b85689bc7 0x370417c85951a3e)) (q (w 0x257c1754dc18a9a 0x21b46e48dc69bc3 0x21e4249848b10e2 0x242a3d2c7a51b82) (w 0x29842aa84ad0b62 0x1c2c6d08921119e 0xd141a48d5d081a 0x186a6d0c8750696))))))) (q (q (q (q (q (q (w 0x14042324dc18cd2 0xd1c174810f0ff6 0x12b46304dc98692 0x78c6e4860b089a) (w 0x21e447089890af6 0x220c60d89a50e9e 0xd2c1a283471b82 0x21a4248871910ea)) (q (w 0x186a4d2c7a51b42 0x12b46184dc98922 0x17fa6f2c5551863 0xbe44d24de7856a) (w 0x191c18e87de934b 0x12b425f88830b62 0x233c65b8d570aaa 0xd1443f881b1242))) (q (q (w 0x1f7a65bc8690696 0x1841c54de9897e 0x11f41fa85851bd7 0xb9c305861d08f6) (w 0x1616245812b05d6 0x25fa6f6cd9f0b39 0x103406280f51bd2 0x84c680834302be)) (q (w 0x18746cf8ded03e2 0xbe4245812b068a 0x367e4d2886d0f4a 0x83c6808d631505) (w 0x122c09581f303e2 0x357465b870a841f 0x83c2ce8b890c06 0x9dc30e8d9f10aa)))) (q (q (q (w 0x21a42c2848b05ba 0x21b43d2887505f2 0x195430d420f934a 0x83c4c6847b05bb) (w 0x122c17c812b0b0a 0x36ea107c9a510da 0x2a442168451150a 0x2694436848b05f2)) (q (w 0x2ddc438420f841e 0x832107c2f9041e 0x137c22645858522 0x269633588fe8f4b) (w 0x7cc1744a8589be 0x32de07f82ca9713 0x358e019803b02bd 0x33e602a805719f1))) (q (q (w 0x37826cfc32d1751 0x5740b08dbb00aa 0x1f7c6ee886c9bc3 0x14a427c84c5134e) (w 0x1bfc3a28de10a4e 0xa4c65f87130e1e 0x166c4388841081a 0xbe4248871916ee)) (q (w 0x36ec2188d74934f 0x21e40fc836d0686 0xd2c1a381e30af6 0x140422e4cbf841e) (w 0x21b26ddc349068e 0x1fec6dd865508f6 0x26341758cd910e2 0x1d3c4708989197e))))) (q (q (q (q (w 0x12446b18dc91836 0x306e4d3862f041e 0x306c17882f51b31 0x37024d3c9a710ea) (w 0x220c60dc2f90922 0x362c23049a7934e 0x43c1a483470cd2 0x1e9c1b4812b10da)) (q (w 0x3724107881b134e 0x309c43449a785f2 0x32fe6778c27934e 0x36844344cef949e) (w 0x344c43c4d8b934e 0x19a431286190b2a 0x1c2c4908d571106 0xd2c1a48d8b1aba))) (q (q (w 0x33bc3b089a710d2 0x21c42498c2699df 0x1c3c65f4c2799de 0x2dba613cc270e66) (w 0x2e34511861b0b36 0x4ac2458d6306de 0x83c40d8c2710da 0x144432f420f934e)) (q (w 0x7ae36281ea86df 0x772107c2f9041d 0xbbc16449a784aa 0xbbc0e98a0696df) (w 0x32fe19182cc984f 0x5400780190e2d 0x3ec38b4cef9122 0xe1c6554d5d81d6)))) (q (q (q (w 0x1c5a655c47f08f6 0xe626c5c0e901ea 0x7fe5d7837703fe 0x7726ccc48d0c2d) (w 0x9a40f44da1807a 0x1f826ddc5750af6 0x4141654ddd8a9a 0x2b626f0c2a705e6)) (q (w 0x18945d986430ac2 0x38433f4de99336 0x12f45544ded819e 0x5400c873c9bdf) (w 0x2c3a6f8c7d1001e 0xc2411f4df38d66 0x37d6322864104b6 0x37de01c802f042d))) (q (q (w 0x33123c2c7850571 0x3ec4d84cc58866 0x37762cb8ddc9bf3 0x37ee14083fd0bbd) (w 0x37f611682370651 0x1fca6ffc5b30aad 0x1b2c5fd4e018a02 0x20bc1bb82930af6)) (q (w 0x1b2e0d681a90b2a 0x380e0d381ab056d 0xe72702c203101d 0x21c4074a5194a2) (w 0x381e14b82930f3a 0x1fc0428d010de5 0x166c4074e098b32 0x1d0436a8c1d0406)))))) (q (q (q (q (q (w 0x30760d381a90e96 0x12f460e8e010a45 0x27bc7024c1d9076 0xd0441586f90b36) (w 0x2a960d381a9154a 0x2842f883c70125 0x1b4c36a86970ef2 0x20ba049c2230002)) (q (w 0x80c407859919ca 0x1a5428084130126 0x66434e87f30f3a 0x307455287d701ca) (w 0x69c00280010352 0x381c031883b0266 0x204c4be8e028003 0xd02049cafb000b))) (q (q (w 0x270410140a18df6 0x44118e09101e 0x69c0d4815d0126 0x67038063018a) (w 0x203c10189b51c05 0x6a417f83011026 0x316c3734093834e 0x21443986f28447)) (q (w 0x357c2f7469580fe 0x1b541bb8779105e 0x1a544078203148a 0x20ac1118e031026) (w 0x207c20684bd119a 0x424584911046 0x6a40318e070126 0x19a441d80c5034e)))) (q (q (q (w 0x103425e83348003 0x12049c491103e 0x16049815f05fe 0x233440981d31055) (w 0x207c3eb84bd01be 0x183c24881990442 0x203c180815f02b2 0xa0c14b82930f3a)) (q (w 0x19a441d8001000a 0x209a000c0c5034e 0x600080058cda 0x104c10186cf1a39) (w 0x204042879d101e 0x69c0d481230de6 0x24e3f9805300c6 0x209c049812b1045))) (q (q (w 0x2fea049ce070cda 0x88e149833f137e 0x17942924413901e 0x6643eb84c50c76) (w 0x209c28082970f3a 0x1bdc3c983410cda 0x1b9c4b386e9124e 0x208c334883b1c06)) (q (w 0xbe404981630256 0x329437340938fe6 0x20ea34ace03097a 0x207c28086950cd2) (w 0x124c2488823104e 0x24e3f980930916 0x7444158bd3101d 0x48c54186f303b6))))) (q (q (q (q (w 0x20ec0498813024e 0x31400080050cd2 0x162448cd88003 0x118a049c4230e59) (w 0x1a561bb8baf123e 0x2fea34bc1170fe5 0x2bcc615469d8526 0x7cc17246cf8d56)) (q (w 0xb2405c86f28e5b 0xb940f689ed168e 0x20d40d28ae30eb6 0x1e023cec2f3054e) (w 0x49c09186f301f6 0x72c6334873854e 0xcdc4f682c70d66 0xbcc15381a5106a))) (q (q (w 0x153c1898bb692fb 0x7c40f9823f0de6 0xa9c41a81a50396 0x25f40e984128627) (w 0xcb419b89ed058e 0xbcc1538835034a 0x6943348de88827 0x69463382f3106a)) (q (w 0x104e209879d106a 0x24843cec35b0881 0x2a04415813b0d4e 0x4bc41184230d66) (w 0x40440f86f30eb6 0xbcc41a81a5020a 0x25f605c80c5021e 0x43c4dacc550275)))) (q (q (q (w 0xbcc3ad832d018a 0x166c466882a954b 0x331c3534bb7834e 0x41c40f84c90276) (w 0x25f43eb8aa50de6 0x104c41d80c50172 0x1acc172497d821e 0x1dc3688c2a954b)) (q (w 0x6945524c1d821e 0x2a9617982a7106a 0x1bcc4a0854f15e1 0x2a9402e81ed03e6) (w 0x30744078c2703a2 0x2a0c4d882c9034a 0x25f615382f312fa 0x2a9603b837711b1))) (q (q (w 0x314211869715d9 0x132457182a711a6 0xc643eb84131076 0x20d4179897d174a) (w 0xdc45574c1d834a 0x1954240840d1857 0x19b44138c1d1046 0x2edc30c822100c6)) (q (w 0x3cc05d881f0992 0x8fc129824f1076 0xc6446987d70612 0x6945d2883515c6) (w 0xbcc153897d0826 0x8842648bb6983b 0x1bcc083802f103e 0xba441d81f1183a)))))))) (q (q (q (q (q (q (q (w 0xa9c18c88d30fae 0x8fc129824f0826 0x2e940d28ae30612 0x1bce41a82f312fa) (w 0x203c03b86cf0281 0xc6446980c50de6 0x2e942098835034a 0x25f457182f3054e)) (q (w 0xc4e0e983128d9f 0x5e605681790151 0xc4c407832d0445 0xb245a382c705d2) (w 0xbcc5d282a70d9e 0x20ba111c97d15c6 0x147c2ca873f19ee 0x1404466840d1056))) (q (q (w 0x207c41184bd0846 0x69c4cd8dc919a6 0x1fcc209883b05e6 0x10fa189c2230f72) (w 0x21cc4908bad1a7e 0x2334291882b0e82 0x208c25e84230a02 0x694248848b103e)) (q (w 0xbcc15381a7106a 0x1ee43f984131076 0xddc2bd46cf8446 0x21ce0d681a90de7) (w 0x20bc2ca8dff1055 0x1cfc467898910e6 0x6b40d38d1d0e82 0x2eac5a548cd881a)))) (q (q (q (w 0x11ec65580eb16ba 0x19544d88df908fe 0x6940958ae3175a 0x1ee417982a7106a) (w 0x69636783130446 0x18740d288cd1045 0x104c41d82f30d9e 0x2ddc41341a58fe6)) (q (w 0x88c3dc82f3034a 0x88e2488b92834b 0x305a189c12b08f9 0x19ca209c82b0b66) (w 0x29e2339c1a70352 0x4bc4a746cf820e 0x20d61ad85588fe7 0x20ac0d6c1ad034e))) (q (q (w 0x25f634e880e919b 0x2daa53cc98910e5 0x182c1654b6b83ee 0x2ede0eb8ae49727) (w 0x334a60bcaf30d39 0xf4c1b54c1d85fe 0x316e336861898ab 0x14a2655c4bd1201)) (q (w 0xfdc2514cc7881e 0x259c7014cf78b1a 0x104a69fc1a51026 0x380c40944138b36) (w 0x1b3434e4d5f834a 0x1a7617b880f1a7e 0x16644078ac51055 0x1c64439882f0b2a))))) (q (q (q (q (w 0x1b340d288130352 0x207c34e8d3f0eba 0x13fc37883a29bd3 0x149c6a384b10666) (w 0x103451a8d1d0676 0x89430e848d104e 0x1bdc41988170452 0x34fc40f869d0e82)) (q (w 0x8a6339880e844b 0x894439882f0b32 0x1d743668de90f72 0x262c0d642259a7e) (w 0x1b2e365880e835b 0x295a378c2ad05c9 0x69440981a70356 0x1d3c53c882e902f))) (q (q (w 0x1b2c419c4130b32 0x20aa365c2f90c32 0x124c41386cb195e 0xbe411281a70c36) (w 0x12f400088168d97 0x1b2c112866d104e 0x205e17b861c8d97 0x8a441982f718b5)) (q (w 0x260421f84bd104e 0x108c37286e715e6 0x357c0d2881301b6 0x89611286cb0f72) (w 0x172a114c6e9056d 0x102a365c3db04ba 0x6b4439440b8976 0x16642cd882f1056)))) (q (q (q (w 0xada0d6c2f70c32 0xa4c5fd86cd12ce 0x6ac0d68833901e 0x6b60d28813034e) (w 0x2b3415d80010f71 0x69440981a70356 0x1b945798bfa90e7 0x20ec33481ac94af)) (q (w 0xbe466e41ad844a 0x2fee273864494f3 0x4fa657c66f1b31 0x1a5e03b86ad0d2e) (w 0x1a5e34b86d30ce5 0x61c3dc82f7101e 0x19a40d6881f0c32 0x207a0c3c2251076))) (q (q (w 0x89441d81ad1836 0x6b434b87b8835b 0x2ebc1148762835b 0x166c2cc882b105e) (w 0x204c0d381ab0352 0x203a0c3c187034a 0x15120c3c187035a 0x294433941a987e2)) (q (w 0x1384413840d00ee 0x114422787d706aa 0x69440980c501a6 0x61c4118485085a) (w 0x204c0d381ab0576 0x305c37241ad834a 0x205a0d6c1ad044b 0x203c0c38823090a)))))) (q (q (q (q (q (w 0x35a42094673835a 0x1a5e334883b1abe 0x208c34b82f71521 0x6b44078673030e) (w 0x19ce3348dc2835b 0x6b43dc81871046 0x204c0d381ab1066 0x104c4be41ab834a)) (q (w 0x1b346af86e50eaa 0x6ae0d5883b1a7e 0x69440981a7057d 0x4407829314ae) (w 0x6ac51c87190602 0x61c41181ad0f72 0x89440b880e8003 0x207c2cd88cc834f))) (q (q (w 0xbdc30c41ab8002 0x20ec209c669035b 0x12244138a35097a 0x207c0c38823034e) (w 0x6ac37389270002 0x1b943aa8225101e 0x4439881e834f 0x2b3440941ab834e)) (q (w 0x69c000881f034a 0x208c34e8cd28003 0x43dc81ab030e 0x61e01e836a8003) (w 0x152a0d2c20f0f81 0xf6c6d641a78696 0x83e179875a8357 0x692112c42d1add)))) (q (q (q (w 0x3fc6ae434b9b3a 0x1a5e1778b6c8a97 0x36d234ec42d1af9 0x33405b475b8796) (w 0x18b6312862c816f 0x301a3b1c0111a01 0x19ac5e647b98c4a 0x17062d085c08f83)) (q (w 0x6923ebc2f31a4d 0xa3c64c480f95d6 0x207e3348a0c9027 0x107620f83a50839) (w 0x61220fc6690f71 0xe8a0c2c3d107aa 0x282a3dcc4af0976 0x34460648238a92))) (q (q (w 0x1dc4f148278002 0x20be6f384409057 0x277a419c1c30575 0x25ac15f483b8cd6) (w 0x23365a88bae90e7 0x1c3c3aa81ff0ab1 0x298439087271312 0x19224b5c5490846)) (q (w 0xbcc30d497d87a6 0x11046f687b893c7 0x1182505c00114c2 0x28361bb842b0226) (w 0x2322528cd770575 0x86252bc13b11ea 0x299459b4acd8b36 0x2bae2fb85fd0c6e))))) (q (q (q (q (w 0x2d4601e856306d9 0x15245b6c3770ae9 0x9964578264979b 0x992603c6250c19) (w 0x7a2606c4d309c6 0xbec04e4c17808a 0x3266089845e813b 0x337603f81f10439)) (q (w 0x1426346873b0a11 0x155239dc37708c1 0x17e41ac8d018b6a 0x34fe13485d49a4f) (w 0x4338869b01c5 0x3fc68a8cb681c7 0x3576325860c9a2b 0x3512502ca051705))) (q (q (w 0x6a429f4d0d9a1a 0x357e33489de8353 0x98613082690bdd 0x2dba354c8cf0d51) (w 0x18423f4b6f854e 0x15c23f405d80ba 0xa8c46e4d6f80a6 0x215c2e2864091bb)) (q (w 0x35f608b813e9aef 0x367629383bb0a45 0x1e2a59cc0011671 0x44f3478b8002) (w 0x19c6000867093cf 0x19d2003c001000d 0x44f246758002 0x19fe000867e93cb)))) (q (q (q (w 0x19f233cc0010cf1 0x436d467d8002 0x1b7600086dc8db7 0x8aa36bc0010dad) (w 0x44ae422b8002 0x486000812092bb 0x31324a6c0011299 0x46094c4d8002)) (q (w 0x39e00080e69827 0x1e12697c0011a5d 0x46f647858002 0x36b624d85188003) (w 0x205a6dac4011299 0x12443e34dc38b36 0x7c410f4de9890a 0x166c4554ded80fe))) (q (q (w 0x122c3e24dff8b32 0x24b415b4e01910e 0x380e6e187e8925b 0x300c33e86c703d1) (w 0x2cc0c94e058162 0xdec2bd40b38162 0x38066f48e008327 0xba2703c599102d)) (q (w 0x165c2c64e0991de 0x211a705c54d03e6 0x1eca706c897037e 0x41d14e0f881e) (w 0x71c33e86be9c23 0x1b6c358816c9c27 0x5820b6c67d0cf2 0x3352358c199010e))))))) (q (q (q (q (q (q (w 0x10342f74cd58912 0x3c00a87489c2b 0xe8a70bc8a70032 0xdcc1c94e198cfe) (w 0x4b423d4e1b8802 0xf444be4e1d886a 0x387e06987e292fb 0x17dc2364e2181b6)) (q (w 0x96c0c44e2392c6 0x6c40f7425d84ba 0x2d865b0855483df 0x1332589c12b1625) (w 0x384a266c67b0e6e 0x19ee15b82b9004e 0x15b220dc3ef0835 0x19d4350473783b2))) (q (q (w 0x295e08b8a568d43 0x384e1168237064d 0x38a712c2ef14f5 0x13ec55140e38162) (w 0x7b450f4e2789fe 0xbdc50fc2eb05ce 0x3ec17887809c53 0x38b635986669c57)) (q (w 0x1b3a717c3571c31 0x78c5c246cf85de 0x15940c38566970b 0x61e2d685a90756) (w 0x27721d5c1e30b25 0x16b42d58a5b170a 0x38c602b84a2970b 0x1832719c1bf0419)))) (q (q (q (w 0x6dc5aa44498892 0x38d606d813c96ab 0x375271bc9af030d 0x253271ccd91085a) (w 0x17ec5b64e3b8b76 0xb9469482e69c7b 0x38fe48f88bc9a53 0xe4a720c35b12d5)) (q (w 0xd5444e8e4386ee 0x16a42cd85651c6e 0x274c5c24e378b5a 0x17c43bc87710daa) (w 0x2e5e03b8b96970b 0x39162d485af0c81 0x36862b38da10ac9 0x391e2d685a90466))) (q (q (w 0x202a724c42b0bfd 0xbc468a4e4b8a02 0x24e42b34d15854e 0x16a411e8239115e) (w 0x122425142398b5a 0x39364c6847a9273 0xdba727c2a705c9 0x295a1b7c5ab0b5e)) (q (w 0x391445d4e5181b6 0xb2c07b832a9c8b 0xa944f342c7858e 0x1dc6284e538546) (w 0x39561ad882298a3 0x39125b2c37716c9 0x22ea722c4ad097a 0x13e463e4e578b66))))) (q (q (q (q (w 0x19a472b88ae98fb 0x2ea43bc4e578b36 0x18ca72dc5f11cb3 0x198272ec621096a) (w 0x397e2d585af065a 0x3652730c0770419 0x26245b24d9580c2 0x174c4a64b6591c2)) (q (w 0x16b42d485669cc7 0x398414989c09ccb 0x266c43281bf0526 0xbdc42882f90fa2) (w 0x270472388ae9383 0x270630c899b05ee 0x2702733c0ff0591 0xa3c4a64e698cd2))) (q (q (w 0x16cc1ad8a0e9cd7 0x10341bb88af1566 0x22d4514889d030e 0x12f42d685ab1a36) (w 0x39a445d87191122 0x283e2d98b30830f 0x205a0c3c2f9030d 0x28a60c388a70926)) (q (w 0x2194514879f10a1 0x61c453849315f6 0x391a514ce691176 0x2bec51488af136e) (w 0x61e0c388a70926 0x2caa4dbc8e10e75 0x392c2068377021e 0x1b3c347889d1756)))) (q (q (q (w 0x332445a8839135e 0x270433688a70b56 0x16b42d782a70c1a 0x224425e8b308d9f) (w 0x16cc5e988510d9e 0x19b44538e691176 0xa9c30684211382 0x2242367c5ad0b5e)) (q (w 0xd5422382931b9a 0x22bc11c856510a2 0x16bc153860d0d9e 0x39a445d85ad0b52) (w 0x270433688a70c3a 0x28d43a887408473 0x34ba3a8c35b0d9f 0x1b447089891a06))) (q (q (w 0x392c29389db0e7e 0x167c2a48d790962 0x22d41bb840d10fe 0x351c2d685ab1992) (w 0x39a445d866d114e 0x20e60c387d11382 0x183438982a10451 0x39942238e37036e)) (q (w 0x20e445785651c8e 0x22444d7889d081a 0x16bc11c8865152e 0x1f4473488bb0b52) (w 0x16ac66488b5030e 0x270433688a70b5a 0x19f436341878c3a 0x61a11ccdbb0453)))))) (q (q (q (q (q (w 0xbdc428444785e6 0x22ec22388650f3e 0x391a41cc1871cd2 0x20e4457844705ee) (w 0x12b451a4187830e 0x20e60db82be888f 0x1fba4e0c7550aa9 0x12f426288911b9e)) (q (w 0x17e45b64a29895a 0x28c44534dcd917a 0x370427c832d0a56 0xec42d58da50cc2) (w 0x190425681870b32 0x34ba71bc5af0b52 0x2a4444e8d130852 0xd6c1af85d11122))) (q (q (w 0x1dcc65a85550bce 0x1d1446788e11312 0x103429387410e7e 0x22d42a4887f0b3e) (w 0x22bc71b88bb0b66 0x16bc6d284f90b36 0x344e1d881870b32 0x45c1ad8c951191)) (q (w 0x2cf444e880b1122 0x152468988a706de 0x38dc45d85b3116a 0x369427c859b115e) (w 0xec40c385990b5e 0x1034722851e9a27 0xec42d78da509f2 0xd6c2aa8757124e)))) (q (q (q (w 0x344c3e88dc91122 0x152471b88bb0b66 0x166c4578599116a 0x2ddc4534e37830e) (w 0x344e68987d11c6e 0x2db271bc0db1321 0x391e2f38e459292 0x276c39f8c1716c9)) (q (w 0x1b643638e4b0a4e 0x167c5ef84b10982 0x174c2e8837710fe 0x22bc2a4840d1c8e) (w 0x155456183929c8f 0x308c310894c9587 0xa3c22684ad11d2 0x17c41aa85d10ba6))) (q (q (w 0x1dcc65a85550bce 0x1d043a288cf11ca 0x10b471c84f90a4e 0x152443f859f0762) (w 0x1b3a1d8c40d116a 0x22442cfc35b097a 0x3e427a43b18762 0x2272367c44d08a2)) (q (w 0x229c45d8e470762 0x22d43368dc11cae 0x183c2cd88af0b32 0xec60c388511a26) (w 0xd0243fc5191b49 0x13e44954c7598ea 0x19a45878d5f065a 0x16742d98b849a27))))) (q (q (q (q (w 0x8325c2c1fd0aa2 0x15ac36a8e47836e 0x276429383550e96 0x3852725c5ad0b52) (w 0x274c3b98a5b0ae6 0x314419f86f90df6 0x392c27c8667065a 0x2e144578595116a)) (q (w 0x16ac2d78d131176 0x1dc2068293030e 0x2f4c45d4b858762 0xec414985ab1a26) (w 0x16ac6894c51881a 0x344e20683b10526 0x1d2c37f89a30761 0x1152725c40d0a4e))) (q (q (w 0x1fbc1bb80f913ae 0x12f4262889d1122 0x249c29484ad1452 0xcfc37c86fd13a6) (w 0x322c333860f065a 0x344c45d8e4b09f2 0xec414985ab0b5e 0x22d45c287d1081a)) (q (w 0x61c62888af0b2a 0x16dc2da894c8fdf 0x1fbc66c88a68b6b 0xcfc55f8d7c8b6f) (w 0xec41498e5f1016 0x61c03b85b70c1e 0x12242db43b18762 0x1fbc45383b1113a)))) (q (q (q (w 0x16bc27386408763 0x299453045b78b52 0x1c363868a5a9123 0x229c1d88b770fa1) (w 0x13e451843b18fde 0x16ac330832d1916 0x16bc2d48641095a 0x1fbe0c383b10c22)) (q (w 0x229c2db82f3064d 0x8f411989370fde 0x61c1d886110b52 0x8f617b83b08467) (w 0x13e411e8c7f10a1 0x1844330832d1916 0x16ac2d781870762 0x1bd44db88b4847b))) (q (q (w 0x1084457833b0b2a 0x2194428860d0f3e 0x45c17982f705a2 0x229c1b7889d1016) (w 0x16b411988bb047a 0xec43088661065a 0x61e2d585af030e 0x1f42119c1bf056d)) (q (w 0x61e1d8818705f2 0x8f61a089bf0419 0x1bf41b7c9271469 0x16a602d838a8763) (w 0x9262ac82490aa9 0x39a2d5c2a3056d 0x1c1c1b145ad8052 0xd6c4c845af8cfe)))))))))) (q (q (q (q (q (w 0x16fc69945b781b6 0x71635f81c48fa3 0x1fbe1ad84b518a5 0x832405c9e70af5) (w 0xe720ddc1bb0516 0x1b745f6485180ee 0x227614985f090cb 0x148c29384b117d9)) (q (w 0x44c08c867e914f 0x22d63118634915f 0x253245dc28f0671 0xeec2f849bf8512) (w 0xafc0dc878a8777 0x2afe0818b2e9453 0x23ca5c2c5f30aed 0x9b42bb4c51812a))) (q (q (w 0x17f45124c5384ce 0xcb41374c7f9aca 0x1ba44908c7e9917 0x344e070867898ff) (w 0x34ce03281190279 0xf8e1f683e30bdd 0x11821f6c66b17d1 0x392e457867f06fe)) (q (w 0x133e34c8739099d 0x4fa34cc4230f39 0x1fda39cc11900ca 0x1fbc1d14e57822e) (w 0xe3c09e4e5f8cfe 0xe3e211844108c2 0x18d2732c2970be1 0x1fe2734c5a10b4e)))) (q (q (q (w 0x35f43fc4e6d822e 0x39c60e082be9cdf 0xa9c17481b11759 0x1d22739c18705e2) (w 0x37e44d881f901d6 0xbc41538e7305d2 0xc7c5ea4e739146 0x39d62868df097ab)) (q (w 0x386273bc2f105d1 0x1fe273cc35d06e6 0x7e42c74e7b9a3a 0x84013820c9cfb) (w 0x3a0617887d29cff 0xf861f083eb0bcd 0x69a1f5c1b9057d 0x31120d3c67f1cbe))) (q (q (w 0x12d45514c45989a 0xcc436b4e83898e 0x18fc2b54e85865e 0xd5c1bc8e788c7f) (w 0x118408e80009cf3 0x108c1ab8e790746 0x2c9c4544e87819e 0x3a2e1e185f09d13)) (q (w 0xeee26783c50775 0xd62b58035134d 0xeee1f184990775 0x269e5f68e8b0745) (w 0x3a2e0d981b105c9 0xfa4283811f08c1 0x400383a30d46 0x33c07081a50846))))) (q (q (q (w 0xde40348398800f 0x48c093871a823f 0x3a362ec883a8d47 0x8fa747c5c503b9) (w 0x61c500423f830e 0x1df60c3877c9403 0xc72349c1870d25 0x61c18c431d830e)) (q (w 0x27a60c389e88633 0x27b2359c1870d65 0x61c5d949ed830e 0x2eb60c38bac9767) (w 0x3a43bc18710ed 0x61c00a400f830e 0x660c38018802b 0x31b240ec1871039))) (q (q (w 0x61c6354c6d830e 0x32b60c38cac98d7 0x1f5a633c18718cd 0x61c69a47d7830e) (w 0x37d60c38df49a6b 0x38a26f9c1871be5 0x61c7164e29830e 0x7be0c381ee9c5b)) (w 0x1a820c3c187143d 0x1d32350c1a50162 0xa1f801e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(2,15101255864),(3,465523892145839736004465362548103865081862),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,515044718053547161499015979150),(26,71335072983970160288530573),(39,84929621543246900267909127),(44,13825794191),(46,999917878961823879),(73,3800484190580992409622),(77,108313439240333),(78,6936791021115223023769),(80,3473456),(81,127006949040225),(89,10551960982613777358867),(91,124824616379946375282081811),(113,163423802254450953630540414980),(115,207993875794555024665588318212),(143,1477228511097069575),(144,25994340227052891329839108),(182,214020291254243630300654520572190951052600703864324100),(188,62870636581021727692275848),(193,544759510679549847462585991314),(194,7564052382712339865754),(195,7010591504910408499350),(198,37782732284096246259638301),(201,1612345298024448007),(202,10551960975468025602070),(210,548888),(211,3791296842548006398360331910219114163919175684),(212,9445746396616225054880),(213,16913375373),(214,17181769897),(221,1333121018059104264),(226,14905203422929881440260),(227,10773348923201055662084),(228,10773348927599370608644),(238,810742502202318980),(239,1026915284316102788),(240,1026919682631049348),(244,1324083581899038726),(245,1787985130246430726),(247,1040433780048076967),(253,1035923583082487942),(255,886464203846024866999950450725),(256,194073801728008),(263,12752167047),(264,15503777959),(273,959382182505652377),(274,122060220833942),(276,1328598175166021636),(277,1806001728584532012),(281,1387164214124494889),(284,7261357683376656222098046144528388),(286,26391030824968),(287,102266259734690),(292,881501563282706316697627066372),(302,8744747577974843482260),(304,202315508604967),(306,1026940575633997924),(311,21475344401),(316,2891817),(318,7047444454062500708488),(330,59378191638545),(335,105015240130704),(344,2891824),(355,623978001639660807331530440857),(366,122610043576504),(387,15385134030717125541914),(389,1135011022027194523),(390,4612235516959112183828),(392,140752388055195),(393,972895731106496665),(394,233650919079944),(396,851279847053607069),(398,1139514621251829917),(410,53332488618032),(417,80273342496835),(421,186922681524277),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(433,11953940565911115702276),(437,116561924366468),(438,125358017388676),(439,28790497372),(452,972895731307806868),(453,126457663250566),(455,846853755896435892686703214612),(458,27918082140),(465,15053020595190753755202),(467,923326993851793540),(469,1071983720075411495),(470,932334193106534532),(472,21542740060),(473,986377388634980484),(474,119860593524899),(477,7464233775313633912863685140152348),(496,202317387915335),(497,202316515500080),(501,1387137825308483604),(502,139103322226878),(517,193520556744781),(521,16980443305),(525,114912656941200),(526,15034097808),(527,16980222140),(539,981902380739747986),(545,940872212773703600151911235604),(547,23624130657),(548,9224389969681868800149),(566,562996686222671901),(577,1013431976379195542),(593,117661570228358),(594,1927609366165757972),(595,122608030015634),(597,1013430877135978650),(614,2150173130585465956269840052797468),(615,2515281263158786803703400460992540),(644,262472306053458110236139733022),(656,1535780805556273232),(677,815235655193903188),(679,15436906723),(706,1333088032106094600),(707,2924887),(719,68726255525973),(724,126457663250575),(725,169328750534692),(726,207994783005536658841307095046),(727,247613398103503846055725809668),(730,269902968825080357342314709038),(731,1878056575655387161),(736,307042076661112988414421516332),(741,130307430383788),(742,138554371571884),(746,1648378493358686254),(751,131407076245678),(767,1878068121400131634),(790,1130504673687732372),(796,1044961020786016365),(799,76473007717346079250292900),(806,1603340847750209572),(824,1751936540138848260),(825,139102650704025),(826,1769950938648330244),(827,21475172369),(828,1787965337157812228),(829,6247229765881803170348101124898822),(830,1823994134176776196),(831,1842008532686258180),(832,9924825742699498405954),(833,127557844762648),(834,26389956968468),(835,31133566489239492101455880),(836,1391681010508931092),(837,176478864670768),(838,14499618272979467206722),(839,137454121820307),(841,9298190461721243885704),(842,3800484194429417340950),(843,99517144924293),(844,1531279404482338836),(846,118211795869846),(847,3350805),(848,1106912743459423043588),(849,1134991228871409788),(852,126041880375618785197236244),(854,3514649),(855,3547417),(856,65288783422203759506407569),(857,12819202210),(858,3514653),(859,3547421),(860,3383583),(861,3547423),(862,3252517),(864,3350821),(866,3252519),(868,3350823),(869,15906668685),(871,5111721883152247919017177722159257),(872,163279154626568),(874,3547433),(875,1783483730447679532),(876,14942340130748496445506),(877,1819512527466643500),(878,1842030525603495980),(880,436900846740488214),(881,436896997308620822),(884,3547445),(885,3252549),(887,1801474489457164318),(888,104466155503782),(889,1612345298024849446),(895,3547457),(896,80273342496875),(898,756685010740740136),(902,1661872247662780441),(903,3481929),(904,1481740908830965798),(906,1026900988382969956),(907,954843394345042004),(908,127557644517529),(909,1134987379439861884),(910,963850593599782998),(911,1035908187637710950),(913,1711436586065502237),(914,1135011021691650204),(916,3984951634066867372068),(918,1040435979876712617),(920,3449175),(923,8707908163811694452869),(924,1261055727171215367),(925,1540287703248683030),(926,684627416702812184),(931,53332152754207),(932,1008886589873487968),(934,810728206269186100),(936,563005485268828245),(937,3449189),(938,3481957),(941,9445872495206566863053),(943,3481959),(945,1035946675980648595),(946,1878082963934691396),(948,657604719426961424),(953,3481969),(954,7969822190145161576581),(957,4501446951832146821140),(958,1040435979876663446),(959,940903648830014760769889140861),(960,8449437547608159715461),(961,1878056574514536489),(962,6247244621162274576897000062631940),(964,176478126571600),(965,6247244621162274576897001472032774),(970,68915560935102388437680265),(974,1531279404348096532),(975,68726255165481),(978,9335065929974743187652),(979,887298197302730884),(988,123314344747336099095494722),(992,9335079445721628975314),(993,562996686222655517),(1000,1393944955634461165888940487110925186152833028),(1003,139102986346658),(1008,1044962122311188649),(1015,1531292599561445461),(1017,968375086901174407),(1022,80273342496798),(1029,487301963791058876397327476192998517260292),(1031,46733740654612),(1033,8389361709),(1035,15571026089),(1036,76169115852790163351765140),(1038,123710025072775),(1039,15385724071540362485828),(1041,13134545706772720951337),(1043,14942159953224739758086),(1045,83572547723273),(1047,8458606640825314068308624958464037),(1049,11363649242107861958661),(1050,1603336999258464292),(1052,169335864074260),(1053,139104194666718),(1057,9445872513899875238061),(1064,1477224662806372377),(1067,9445872513899271258316),(1074,262472608100405034161413668908),(1077,77380587534781988810170516),(1079,1026919682966593668),(1081,187470289600532),(1083,828760199515095190),(1085,7859069664260307075112),(1087,77380476863324196186013902),(1088,202318528946193),(1090,1035926876180766772),(1096,1715926989540073554),(1102,202317387923497),(1107,123323420671528301392281666),(1111,15089828501747556081668),(1114,208915598770235),(1117,21475344429),(1118,1540287703718486098),(1119,12618036870511105556559),(1120,180326417088520),(1121,2892057),(1122,3579091739243838603272),(1123,104465954152598),(1124,1540282755446382614),(1125,114860497212369227316109380),(1126,1535784104560877606),(1127,3416421),(1128,3023205),(1129,76169374120719644240347284),(1130,1265563178176659478),(1131,3468379737509561810952),(1132,3579060201952221798408),(1133,12618009843414641926169),(1134,1387155418434150425),(1135,972895731106570438),(1136,3383639),(1137,2810185),(1138,3416445),(1139,3121505),(1140,37783433354953239219109968),(1141,4612235516962065334364),(1142,7564052382712138514580),(1143,1071984270166614182),(1144,140753462083795),(1145,66498963579883003948712076),(1146,2810137),(1147,1265563178176757782),(1148,1540282755446104086),(1149,9297861642867715055701),(1150,77380587570808037050065044),(1151,140754468831452),(1152,1531274456680013844),(1153,1771072099553237975048),(1154,4612235518062315143248),(1155,1387137825643929625),(1156,1387154318519672857),(1157,16980476124),(1158,1062970470419103796),(1159,1612349146651205702),(1160,2810197),(1161,3121473),(1162,140754468700348),(1163,2892119),(1164,1544781406935744532),(1165,16980443352),(1166,3121461),(1167,2941271),(1168,3416405),(1169,2892117),(1170,1544788004811014224),(1171,3514721),(1172,2892097),(1173,436900846270660656),(1174,176475173437476),(1175,1932097572764876880),(1176,1873550777609060432),(1177,3449173),(1178,101715093651496),(1179,140754468831420),(1180,1013429226996031622),(1181,2810177),(1182,139103322210492),(1183,3121511),(1184,621503028255454755554388623508),(1185,689132662241525788),(1186,911230263721344474257608540208),(1187,6198795141428650868776),(1188,3023207),(1189,226505905651792),(1190,262470492037476332793191841836),(1191,828760199313670279),(1192,846777897163399315),(1193,959370087072440467),(1194,68727664902185),(1195,855785095612776583),(1196,228704928890960),(1197,104465953898643),(1198,119998505593084561080893444),(1199,21476401200),(1200,9335025395928627650708),(1201,4612235505416387600413),(1202,23689936944),(1203,3416373),(1204,154484940881940),(1205,31133566511758590756814889),(1206,25692699239112873404039188),(1207,2924885),(1208,30528992889958886600376340),(1209,187473242849360),(1210,1071984270166769833),(1211,1139511872942481541),(1212,855785096015585430),(1213,131403989008559),(1214,1153060606586691772),(1215,3579082728199984545812),(1216,3514709),(1217,16980443320),(1218,140753059094697),(1219,1044936279962443912),(1220,3383655),(1221,2941285),(1222,116010826121366),(1223,1153060609606516829),(1224,1878047778421514260),(1225,1008908031625003048),(1226,23019135070),(1227,10478313637148706897932),(1228,12349366422),(1229,17181769909),(1230,3121509),(1231,55528894308372),(1232,229256563826780),(1233,2621481),(1234,139104060448988),(1235,8276134274198908866357629110730800),(1236,12415565848),(1237,636366470119990467754036609156),(1238,2793801),(1239,127557778972856),(1240,828761849185280148),(1241,15571001497),(1242,34086538362900),(1243,1860043276791988246),(1244,2621457),(1245,7969822186296669437973),(1246,65288783381671362859958405),(1247,262470492037476332793191866412),(1248,1914089222039158852),(1249,26391030841380),(1250,2751774756),(1251,107606942218116409841975316),(1252,15571026101),(1253,169330361147412),(1254,216195324652494868),(1255,2809897),(1256,972894631594852445),(1257,3449161),(1258,684600476050317336),(1259,180333128056902),(1260,436900846270709768),(1261,436900846270726152),(1262,1333091880732508185),(1263,140754468847838),(1264,187472101818436),(1265,17181638837),(1266,262468981064678267941168398340),(1267,2150190453584585897409895756611588),(1268,9298203974172413624516),(1269,76171071437359852419358856),(1270,1139514621721690274),(1271,3449129),(1272,1008859098927800343),(1273,959382182504931349),(1274,235851754487888),(1275,576949881743031782161312530582),(1276,117658684162199),(1277,229256563998812),(1278,194072191909980),(1279,563017030140919888),(1280,76170886956420413016080517),(1281,11990861078954968186946),(1282,14021128846213328445476),(1283,101167217803412),(1284,125355601207437),(1285,462801633332184016474644802299873380966406),(1286,1540287703248216083),(1287,563005484933226578),(1288,1612349146651058246),(1289,137454121795771),(1290,3121495),(1291,3394583760612538630164),(1292,22542538711060),(1293,1860038328989663302),(1294,10920927384338698674214),(1295,65894058146388948185825332),(1296,3579091739247999860806),(1297,15571026073),(1298,12544222866021097578525),(1299,153933305774085),(1300,762603103169222970812420751366),(1301,23623114846),(1302,563009333559525456),(1303,2891838),(1304,53332622934078),(1305,34088417640468),(1306,23623114844),(1307,563017030140936284),(1308,140753059373269),(1309,21475344425),(1310,138000387637410),(1311,68727664902206),(1312,68727664902192),(1313,162730472685576),(1314,436887649513685000),(1315,3440688),(1316,1134986279256465449),(1317,208915598884909),(1318,3579060210201847570461),(1319,3514697),(1320,30528992813381748808515604),(1321,15237506057473788264470),(1322,1261037034399662085),(1323,3468379745756301697044),(1324,122407650373614628820762655),(1325,1477224662940590105),(1326,55617155022412750564565000),(1327,193520556818449),(1328,1531279404817883218),(1329,810733700538114069),(1330,3121493),(1331,4706086072895540145821421006397460),(1332,14021056788618216644628),(1333,563000536660877332),(1334,12544348967910376710164),(1335,153934379556884),(1336,1603350193733673028),(1337,1477219165248233497),(1338,1026919676791791668),(1339,563000536660877337),(1340,16980385945),(1341,103366442524836),(1342,1477234008789426201),(1343,228703787860036),(1344,1031425481885720733),(1345,12148048020),(1346,139104060448981),(1347,15571017881),(1348,25569271900),(1349,1044961022799282245),(1350,1044961022798503973),(1351,127557644394649),(1352,140751918506168),(1353,54407860551667615931891737),(1354,180326417088580),(1355,563003285439946777),(1356,3449113),(1357,436895897662758932),(1358,4612235508165166907412),(1359,37783433354950489835978772),(1360,14021128846213328445508),(1361,14610298737421724516418),(1362,3800466176179530096665),(1363,208915598639187),(1364,1878069770264944708),(1365,3023201),(1366,486442092244631600),(1367,436899746759098376),(1368,53332488536072),(1369,1477236208819634246),(1370,436899746759098436),(1371,454916894853079110),(1372,53332488536132),(1373,141302546006116),(1374,231452566929476),(1375,8449599696438547423365),(1376,2531609),(1377,3984951637365066612804),(1378,1333121018595975206),(1379,2924841),(1380,846777897163571333),(1381,756695457309204614),(1382,8449437544858776813732),(1383,2951794317512816099336),(1384,436887649513578516),(1385,7268454064788658061332),(1386,515045322516465967765447049350),(1387,1481731012152557588),(1388,12617949348),(1389,28186230832),(1390,92368640614409),(1391,154487894016080),(1392,3579082725447514095624),(1393,12752167062),(1394,9335097462319832473764),(1395,841869352861222924863956205588),(1396,3394583752915957219336),(1397,4612100396325772959764),(1398,27808430166937916458303496),(1399,3407920),(1400,1126024163603177619),(1401,3481897),(1402,1771072098453726330888),(1403,1134975281656963095),(1404,1265559329550417942),(1405,127557845819545),(1406,8560298174179735699608),(1407,445687734062264818577738989593),(1408,810701265616691252),(1409,15975263202941212065817),(1410,12544348967910376710169),(1411,2621631),(1412,279249566853939220),(1413,153941627314198),(1414,153941762547737),(1415,140754468847806),(1416,193522435891285),(1417,999917878962200729),(1418,124827789418116226006450201),(1419,8560320698775009263749),(1420,26389956968456),(1421,68915412982800145491476532),(1422,238718269719232532),(1423,62870636653085369849487502),(1424,1044961022799618212),(1425,1878069770264682516),(1426,1589839394112970772),(1427,1134975282328625239),(1428,7969952787935406104593),(1429,3579091736498750930966),(1430,180871340670984),(1431,8449599696438547349637),(1432,4612172462718655832146),(1433,140752589611192),(1434,180324604780561),(1435,12544348966810663755796),(1436,2150128559605231334346751075393563),(1437,25692699239099677586669576),(1438,140752589594808),(1439,127008962560166),(1440,117657945956485),(1441,563017030409297956),(1442,8302007728900404797638),(1443,12617949317),(1444,1013430327178879174),(1445,69521167678161807784345734),(1446,3468402264857574031380),(1447,954810955395702807),(1448,128106796458149),(1449,1950072384023330824),(1450,1062975421307985957),(1451,4612235504316674449428),(1452,33249260460539738727956502),(1453,1715931938080702534),(1454,109413756452999),(1455,42540407589477549259031706479166587036),(1456,3984951637364395507720),(1457,66497856833789775383339156),(1458,1860043277261791270),(1459,4058770141607283441712),(1460,188570942341128),(1461,1071984270167023791),(1462,1612349146651181143),(1463,103366241099924),(1464,3800443658184345960468),(1465,65288783476258500376731781),(1466,1612356293946564678),(1467,15101001881),(1468,1535786853340037188),(1469,1535784104359411750),(1470,102767107193235759079784468),(1471,102767107193236858792738836),(1472,118209849352345),(1473,208915598884965),(1474,1612356293946564646),(1475,1040455766186188839),(1476,1040432680939102358),(1477,101167015452695),(1478,127008962707640),(1479,1040435979876712623),(1480,1035945576267300947),(1481,950360688592978068),(1482,1022420481855627428),(1483,1477288985041903641),(1484,180324470497288),(1485,77379997225458082443272352),(1486,1013428677844189334),(1487,1477224662806372369),(1488,1040432680938946695),(1489,1153060605177249967),(1490,101167217893526),(1491,1013428677844287638),(1492,29058646064),(1493,63777626147688221615734916),(1494,828761848782536854),(1495,1612345298226176038),(1496,97318457376933),(1497,9445872480361213501602),(1498,9445804926915887595682),(1499,9335097462319832539309),(1500,83572548050968),(1501,12544348966810663952413),(1502,7969952822021810364549),(1503,8560320698772593418404),(1504,563005484933038128),(1505,77380587633865579531305157),(1506,1135032458745126981),(1507,563017030140936221),(1508,7859263343234412232836),(1509,77380587534779240031101138),(1510,1612349146651205719),(1511,1914089222039158820),(1512,972895731105456151),(1513,68726255525929),(1514,4624934138867132626823659052572820),(1515,15385147566807594008612),(1516,12544240884268098887705),(1517,180326417072136),(1518,3579051200253008257049),(1519,68726725288028),(1520,3579051193653321211912),(1521,26389956952072),(1522,130307430383781),(1523,968382781602914387),(1524,140754468716734),(1525,202326179414064),(1526,15053020599039849799746),(1527,64079746868077093224218708),(1528,1261023840260128773),(1529,1585320401255964703),(1530,3547177),(1531,140754266480735),(1532,24696938544),(1533,9445872513899069669533),(1534,1261054626988498963),(1535,3547184),(1536,53332622835760),(1537,1612345298024325127),(1538,8117540287063797440669),(1539,139103389237426),(1540,563005483322056712),(1541,8117540287063797440645),(1542,9335079445721964462180),(1543,911213333151293993680575471624),(1544,12101519022650443505689),(1545,119996218156275477900419097),(1546,24696938576),(1547,1324083581899038729),(1548,153934379556886),(1549,16980287641),(1550,140751918243993),(1551,1878069770869022805),(1552,208915598762076),(1553,208915598639163),(1554,972894631594852373),(1555,125906229469332),(1556,195720251220004),(1557,896269658335346696),(1558,1261054627659587589),(1559,1603340847884836932),(1560,1153060609605869661),(1561,1477234009393643528),(1562,108312969494662),(1563,8117540288163510395037),(1564,15237560100670256332850),(1565,21475319839),(1566,1711543788650594349),(1567,235846922059796),(1568,76170185763930494244798588),(1569,8117535783463230546077),(1570,122113314174698170251288607),(1571,195720251220036),(1572,623989487689483388551901184148),(1573,194065480204296),(1574,1819512527466668073),(1575,981902380337037398),(1576,544759509646401568347849367685),(1577,1612345298024652847),(1578,130306356584580),(1579,176473294143496),(1580,1950105370647273477),(1581,15571099832),(1582,154486752968712),(1583,1477236207812411397),(1584,563005485335937092),(1585,999917878961037335),(1586,8412688192243149996164),(1587,1139536062198382754),(1588,180333127974920),(1589,1026940575633998021),(1590,68916815471344631917691028),(1591,1878047779361161236),(1592,120960709206164),(1593,229255355867204),(1594,53332622934064),(1595,16980476092),(1596,12147040281),(1597,752135225852895240),(1598,122602056564784),(1599,15976758422209103831069),(1600,117110136406149),(1601,1657393389127729200),(1602,123159329734855),(1603,1585335794821480533),(1604,1585335794821480477),(1605,21476401169),(1606,103366442524835),(1607,154487894032464),(1608,3579091732646768836616),(1609,959366236432547868),(1610,1544794052594778180),(1611,123323420585954960334340162),(1612,12617996332616565071891),(1613,4482939947130961613721524744781852),(1614,18858098736),(1615,3579091739247865643028),(1616,131407076245695),(1617,1153060608264618190),(1618,235851754487900),(1619,1139536063742050476),(1620,999917878962077831),(1621,12544348973408069525524),(1622,64382089111547529435299997),(1623,139103792013525),(1624,1585447395251576900),(1625,12544348966810663755801),(1626,1603350193599430733),(1627,7859141737249454194841),(1628,999917878962176071),(1629,130307430326404),(1630,1612345298024800335),(1631,9334867750697129189524),(1632,1585320400517718047),(1633,855785096216961193),(1634,120411020517574),(1635,193520556802065),(1636,130857454854370),(1637,131407076188294),(1638,131407277514886),(1639,14966907031),(1640,981902380739747991),(1641,140751918268569),(1642,139103322169528),(1643,229256563998821),(1644,15101264056),(1645,75566202636138020875944082),(1646,8560118005452407775367),(1647,633901773121827542679561085076),(1648,633901773896644844117984641221),(1649,1711563579859968068),(1650,3800466180030908203016),(1651,7969822200040766210183),(1652,563003285842878486),(1653,1157547712130105494),(1654,1441249748434731056),(1655,981901280825409620),(1656,999917878962176153),(1657,563003286044246099),(1658,4612122919273994035229),(1659,70126220951341722831732870),(1660,7969961814927749488775),(1661,3579082729299630088214),(1662,59380138213393),(1663,69521204589670402033369222),(1664,1603336999258398788),(1665,196819494387791),(1666,202866405638224),(1667,495449291499372592),(1668,3726679202636424151060),(1669,1049447026616762533),(1670,4612172463818771496996),(1671,7969822190145161560199),(1672,4612122919274464075798),(1673,119989023840511190087385094),(1674,8412674663849263308932),(1675,68915560935102388437680260),(1676,6198813158030546354216),(1677,1071984270166999137),(1678,1585320400987488287),(1679,129757876101316),(1680,972895731307823254),(1681,7859128219301800099880),(1682,127008962560135),(1683,195719848419405),(1684,8486358059002610696360),(1685,130857387728993),(1686,140752992379064),(1687,56826646987983072070380302455355416580),(1688,33249260510085932839911446),(1689,10330568516986596392967),(1690,9445732866023583219874),(1691,3800484189481279455252),(1692,180324470562833),(1693,9445872506202488479932),(1694,32644723813297375276466196),(1695,1648378493358686247),(1696,8449437547608159789189),(1697,972895731307823239),(1698,1603340847884836900),(1699,8389402701),(1700,1126026915805282482),(1701,169876224393236),(1702,990910679573217413),(1703,4612122918174482628676),(1704,1878051627853299780),(1705,65288783422205409042309253),(1706,238045945315348),(1707,1531292599292960835),(1708,1261037034668236822),(1709,12544222866020157857817),(1710,1157556511042060466),(1711,16980492510),(1712,3136315825087020679188),(1713,7969880750134456926341),(1714,1387155418031472669),(1715,1067452079008948356),(1716,2924853),(1717,188567922065428),(1718,972895731106570390),(1719,999917878961578119),(1720,3210102802479491235860),(1721,16980361406),(1722,972894631594926228),(1723,9445872513898734256301),(1724,68726255525980),(1725,1040450275608510671),(1726,1261055726500126728),(1727,22884917340),(1728,1612420065151172678),(1729,2924865),(1730,140752992379096),(1731,8302007727800557535380),(1732,15571099864),(1733,7822126636516986896468),(1734,999917878962176135),(1735,8191327264457945718919),(1736,122060220833927),(1737,70126147164364328817426564),(1738,972895731106242695),(1739,3579091732649788907545),(1740,140753059455189),(1741,71637304344289428509073540),(1742,193520556818509),(1743,29059702832),(1744,71335183677961894102401192),(1745,153933305790481),(1746,1153058958997176526),(1747,1139528917520195737),(1748,1130525566757953671),(1749,990910679572709523),(1750,1008928926910300366),(1751,1044962122512498852),(1752,140751515803838),(1753,1153060608667254995),(1754,2150175605558518084890695901233196),(1755,24696963089),(1756,999919528296767623),(1757,108209708004949294739423238),(1758,127008090030249),(1759,2695489),(1760,16980312248),(1761,15369699497),(1762,202317522141225),(1763,463924094242054211),(1764,140751784050841),(1765,235303877836892),(1766,13209409048328652177495),(1767,990910129816969369),(1768,1062977070777794597),(1769,1585320401323089951),(1770,69521425955105635693084806),(1771,999919528296767638),(1772,101166211055763),(1773,70126147096801536703266948),(1774,127008962560169),(1775,8560329682881567031432),(1776,117110136406173),(1777,9445746363622755115089),(1778,881490688558824548731148017732),(1779,126035018141776923609833493),(1780,119311306506264),(1781,126457663250599),(1782,8560118009301034016903),(1783,1878069770600489028),(1784,981897982155882520),(1785,1153060608801079458),(1786,77380587633858430155210914),(1787,6789194545579406041221),(1788,6789217068525815013509),(1789,16040902799),(1790,138551150149807),(1791,128104446869604),(1792,119302783664152),(1793,972870438714376220),(1794,59485042142220358107737827984432865284),(1795,15503917225),(1796,8781695141205238923414),(1797,130857387729065),(1798,8412679160296561352741),(1799,1134986279256858705),(1800,2150158272886700134584118252052486),(1801,103915929854108),(1802,202317522280496),(1803,1008926177124515936),(1804,262470492037476332790507159556),(1805,1477234009930588228),(1806,122060287959187),(1807,7822122094977765023765),(1808,954848886466486293),(1809,562997787881807901),(1810,103366241099940),(1811,119687567288493311217205314),(1812,855778498543108246),(1813,1031423832416788613),(1814,1126030763625906338),(1815,2150158272886700103058918511525892),(1816,117661570228361),(1817,10920927384338698674184),(1818,10330559516384411435016),(1819,1878047778421514265),(1820,8486502191785355944142),(1821,2535571103424878000936832075251758),(1822,1612349146651090995),(1823,1616848897383784530),(1824,3800484193329906098217),(1825,1477237308465479748),(1826,1661888742552256599),(1827,1333156202632519688),(1828,15385134050510213890067),(1829,8296352310013454361379438493581316),(1830,8191327264456402321558),(1831,104465954152614),(1832,3468379745757778141209),(1833,2150190453584401461496005454520324),(1834,13134545706773861802025),(1835,756652568838610967),(1836,24763678768),(1837,59378997116976),(1838,1711436585126027349),(1839,462804790350095957188268001042685331816452),(1840,1333091880732491801),(1841,2251609940426824538008949281472556),(1842,202317387923473),(1843,7859159753297432559769),(1844,25502392427),(1845,262470492037476332793191866414),(1846,810695765172363287),(1847,10330987377042521268232),(1848,1387164214124453908),(1849,8264956580677139873888),(1850,8302039249149590962200),(1851,815249400230256790),(1852,262470492369558261266127536146),(1853,12987318529156604100660),(1854,1044962122311188615),(1855,1333091880732368901),(1856,1135008823070654488),(1857,119688268305299409180672066),(1858,1783483730783207455),(1859,465523892044420259741250102404323073056789),(1860,1135030259721953367),(1861,12752191651),(1862,1139537714419056815),(1863,76473302878739515617616004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753221,get4 s2753221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38e0d2811d01c5 0x38b21f4c3e90a11 0x16cc2ad4e9192f6 0x3a4e00c871a8ab7) (w 0x3c00c80150e3d 0x3a5e472863a9d2b 0x287a74cc9110e75 0xb2a50fc019002a)) (q (w 0x17a274dc1b3035e 0x643824e9d8ee6 0x300c6dd4e9f801e 0x3a8e04a803e9d43) (w 0x36ba752c5f7056d 0x547494daf8b2e 0x36c42e4e93801e 0x3a9431b4ea78f92))) (q (q (w 0x37d42718df09d53 0x20ec5f485d90bae 0x3aae33586250f76 0x1562756c37908c1) (w 0x18947484eaf8a92 0x3a464d88e9b13da 0x298c3da80df0f7d 0x3ace06d87ca9d63)) (q (w 0xc7448a4eb590be 0xa9c7488b6e9d6f 0x2f565408bd49d23 0xc7c18c86b31985) (w 0x2dbe1538b6f063f 0x330e0d889f905d1 0x217273bc1f11ced 0x19ac75b4eb99602)))) (q (q (q (w 0xdc46ee88849d6f 0x198c19b8df49d77 0x3afe3358ebd8c4a 0x1424760c1170275) (w 0x3b0e26384bd0932 0x1d224abc12712ad 0x3562762c0e901ea 0x4747564ec7822e)) (q (w 0x38960e98e249d5b 0x11026ddc5491b75 0x38435049e193c2 0x2c3c1fd85188d43) (w 0x1acc0c34ec997d2 0x6400a801a830f 0x94c3244ecb801e 0x203408b87d29d9b))) (q (q (w 0x3b4608b87d49d9f 0x2eb273bc2a71ced 0x3b4e4cc82a71362 0x12dc73c4ed5821e) (w 0x3b5e0298216896f 0xd0276cc2af1711 0x5474f4edb8486 0x3b762e985ee9d3f)) (q (w 0x8fa76fc2a71711 0xd747174ee1862e 0x32c06c867e9c5f 0x7d42cb821c9dc7) (w 0x3aee75d8a7483eb 0x1cec1b88ddd100d 0x19e47414ee588c2 0x3ba606780e11dcf))))) (q (q (q (q (w 0x1172775c441087a 0x3afa5b4c37716d2 0xa9c40c4ebf89ce 0x6bc54188149033) (w 0x1cec48f8bae9ddb 0x33de67b858e9ddf 0x29e44334ef18b32 0x16cc5b04ef39d62)) (q (w 0x243c48f873a9deb 0x1cea48fc861110a 0x29d42d98549192a 0x16642cd886110be) (w 0x3256211810f18b6 0x3bde0cd849302b9 0x3bba77cc59b18b5 0x2e24174886103c6))) (q (q (w 0x173c2cc891e9df7 0x3bec302865f18b6 0x325477b87bf022e 0x1fe43368ef910be) (w 0x3bee2118eed16de 0x3bec5b78ebf10cd 0xebc2ef4efb9dda 0x3bf63068667086e)) (q (w 0xfe2b681ab007d 0x3ae277fcaab0bdd 0x13e47768efb16de 0x3c0612786b29df7) (w 0x3bf2781c2e5042e 0x25ec0f9854f15e2 0x2eb43598e2d1032 0x309c4d8862d1d22)))) (q (q (q (w 0x31422b8439054e 0x2ddc758481989f2 0x3bb477d88191d72 0x3543e44819818a) (w 0x3041a84af18fce 0x7cc748c54f0c1a 0x2eb4359820f05ca 0x2a0c4d881d10c5a)) (q (w 0x3141538c2716de 0x19c1148c169d73 0x247c7778b6904d2 0x36408b885510c2) (w 0x124c2cc87bf0196 0x1fe453a8cd918b6 0x7f42118ef910be 0x10f475d846296d3))) (q (q (w 0x1d0439f892111c2 0x3aee21184bd190e 0x10342cc88851655 0x3aec4338669035a) (w 0xa46a84efd821e 0x3aec64380e30e82 0x2c6a071c423097a 0x166c2568b1b910a)) (q (w 0xc940d686450b32 0x38c43386690c4a 0x4cc77e81870ff2 0x21740b980c51dda) (w 0x12f458d40e396d2 0x187443385990b36 0x115c21c84951b82 0x3ae45b480e310ba)))))) (q (q (q (q (q (w 0x38e0628eed1032 0x3be42648a0f10bd 0x7d258dc7dd1de6 0x73c2eb84a31c62) (w 0x29d44308d2b1bba 0x2484470843d117a 0x3bf43a0873f030e 0x2c6c42e84bf0a46)) (q (w 0x206475c80e30fba 0x314776842308ae 0x7d61e084ce81c7 0xf061ad80731811) (w 0x3dc04e8eed063d 0x3b5c098409d854e 0xc640f682e504e2 0x3bb45b74271854e))) (q (q (w 0x3bc1628270863f 0x2066359820e84e3 0x9c456c81cb0262 0x115c4fc80ef08ae) (w 0x2b640e58bac84e3 0xba40d8831913f3 0x27418f8271174a 0x2504748409d854e)) (q (w 0xb92138c1ed03e6 0x9c415389b10d66 0x74415382c9184e 0x3bb44d888191506) (w 0x5147814271854e 0x2e409882c5054e 0x2b640e586b2863f 0xc7e15382e5063e)))) (q (q (q (w 0x1c7c38d84c916e1 0xdcc34048198036 0x188412584610122 0x5dc31b863b078e) (w 0x1cc35b88e10f22 0x2bb439587211302 0x1f343f584c9166e 0x1252048c42310f2)) (q (w 0x3bbc3f48e031df2 0x3ec5a0424b88ae 0x2e408789ed1032 0x9c418f81f303da) (w 0xf1e22b809d01c6 0xd4c1a88c071031 0xc7c0f983c7168e 0x2e408782a708ae))) (q (q (w 0xc7e071809d04e2 0x2e400481270215 0xcac0a38dc0878f 0x3411d8c8d0216) (w 0x2e41e3831f045e 0x9c604e843904e2 0xc7e16489ed11a5 0x1adc0bb801f0121)) (q (w 0x132459b8aed0e56 0x1f3440387eb022e 0x45c125401f8846 0x108c21c87d50f6a) (w 0x166c77c8afc8123 0x7c5ab80908497 0x45c77746818846 0x1f4c45b88b1101a))))) (q (q (q (q (w 0x183430f86811033 0x3ac05d824b0a9e 0xa9c21184570872 0x1c8430f8c389283) (w 0x15ac306826515d6 0x1c7c38d84c9166e 0xecc1d383ad069a 0x108c5d5801b06a6)) (q (w 0x2bb617481f10362 0x2cdc39089890de5 0x7c34080910be6 0x8842cd88190846) (w 0x250457680fb005e 0x27b411f824f04b6 0x3b7c21182c50612 0xba40d8831f03c6))) (q (q (w 0x27e41538ae3174a 0x27413882e90362 0x2d8200fc2a701c6 0x29d444285b30a92) (w 0x217c031859910c2 0x219c56682170432 0x2461928253049e 0x7c40a82e30d66)) (q (w 0x173c48f885e813b 0x6b46f985990b36 0x24440a83290cd2 0x24621182e5055a) (w 0x1104138cef914e9 0x12f4162c92110ba 0x219c4648b4d0e5e 0x3bec04881ed063a)))) (q (q (q (w 0x20540718423013a 0x2d0204ec10f003e 0xca60f8874d01ea 0x3c0c6fb81450219) (w 0xb7c3598253049e 0x43c40a84390122 0x27405c83290172 0x2452048c01f08ae)) (q (w 0x12f4433809d8cd2 0x2484220827110ba 0x23245a6872f095a 0x38c77d81458846) (w 0x9c6048810f003e 0x1fe42808c9510b9 0x43216fc10f028a 0x219c6e081471682))) (q (q (w 0x38c22b843905be 0x9c405c8091003e 0x9c63378bfa8123 0x1cbc566892116f9) (w 0x5144648253049e 0x173c48f41458846 0x3be4336885f0cbe 0x51427c850110ba)) (q (w 0x2dfa0a2c7f90846 0x248448688670b8a 0x288439784ad097a 0x2ddc42e8501117a) (w 0x51408b87bf110a 0x5163fc842310c2 0x166447786530359 0xbac3028187028a))))))) (q (q (q (q (q (q (w 0x7c40a80e305d2 0x23345bf42df8122 0x151c533432990be 0x1c844c4857b0be6) (w 0x19a443384bd087e 0x3be40e781ad10ba 0x108c44283290b36 0x374c3fc432990c2)) (q (w 0x61a340c9210e82 0xb7c0f181f30652 0x7c40a80e30122 0x61c30281448123) (w 0x1cba0a2c81505d2 0x2dc439d84bf058a 0x78c19442c58846 0xb140878187028a))) (q (q (w 0xcf20a2c861102a 0x5143ee42c598a6 0x516071801f0122 0x24843a08b011911) (w 0x19a442e8867166e 0x5142cc81ad18b6 0x38c21180910fba 0x16cc42f401f803e)) (q (w 0x38e2cc86188123 0x7a0a2c1cf15c9 0x35fc530401f85ee 0x108c74c8a6085bf) (w 0x1bce2e2823e8653 0x270240cc8910c6d 0x298440c87270be6 0xd6c25e84230b66)))) (q (q (q (w 0x224625f82de9033 0x159c466c3d30b99 0x37bc53f49158ad2 0x43c67d8804923f) (w 0x270628088049283 0x389a4fcc3771442 0x22443f54a678cf2 0x13e450d874e9123)) (q (w 0xe942d88da50aaa 0x286e33488570c82 0x228a53fc5e10725 0x1bfc3bc48919122) (w 0x2bb620f8ca6959b 0x2b0a491c92314c1 0x2c6e2068afd8b66 0x228c5a6c4bd05bd))) (q (q (w 0x2da648b8a3496af 0x1e44393875519c5 0x2dbe1ad84411302 0x31525a9cb530e69) (w 0x2df62b485670076 0x8fa5d5c6691309 0xb2416782a90396 0xdf459542a98632)) (q (w 0x285a167c4ff080a 0x16e471d4bfb897a 0x135427280189813 0x30e668285e6984f) (w 0x10f25bccb790879 0x141c7734c539bca 0x32563578d7c98ab 0x327409f4ca78e6a))))) (q (q (q (q (w 0x4fa682c073052e 0xdac4f44c5d98ba 0x3796387839a9aa3 0x1a926fbccfb0ff1) (w 0x166c4c24e03936e 0x2de61ad8b78930b 0x287a50dc4ad1435 0x20ba718c4d309c6)) (q (w 0x1cec049872f1242 0x24e2a4835b0846 0x17fc22082b50ab1 0x69a15ac921119e) (w 0x15541f08379019e 0x1d4c3b984610882 0x1e343c788e11266 0x2e0c04981c30f0e))) (q (q (w 0x2cc4263835b1686 0x397a0d3c4230b66 0x1dbc23083e106f2 0x1d5c46788e11302) (w 0x155406780e10e9e 0x131c0d385f31a7a 0x16cc211835b1662 0x17fe4c08dca834f)) (q (w 0x3b0a417cbbb0992 0x1ab423088c907c2 0x1b9437388e10ee6 0x1e4a5a1c2b90dbe) (w 0x17dc5a14bbb9aaa 0x36c2118bbb0c6a 0x4f25a1c01f14ee 0x1c525ddc11900ce)))) (q (q (q (w 0x354c77b8d0f0246 0x3ad43f484930336 0x354e15980c501be 0x2d6231cc3550c71) (w 0x100c2f08eeb008a 0x18dc21d83930732 0x239449083770c6a 0x1cec399870f0e5e)) (q (w 0x2ea43894d558846 0x73c5df821a9b97 0x2efe47c82b88437 0x232271dc3791c31) (w 0xe3a1f4c46107d2 0x1b9c47086ad1302 0x7cc778438f8dbe 0x18d2748c54d1cbf))) (q (q (w 0xd542d8844114ca 0x4f274cc5690ace 0xac01189910d4e 0x4cc0d281a68047) (w 0x201275cc8a1003e 0x7c2118cfb034e 0x3ae425e8133034a 0x2dea75cc66d021e)) (q (w 0x10445614b7b83c6 0x1ac42a483770f5a 0xc042cc860f1146 0xbac32988ee9d77) (w 0x3baa5c4c1f31712 0x10c3ab84031302 0xddc5b085551586 0x3aec5c488a30a92)))))) (q (q (q (q (q (w 0xc0400f842306b6 0x69c2d98133034a 0x22842d9882f0fce 0x4cc0d2801f0846) (w 0x37fa417c819034f 0x27e44554dff93f2 0x108c6ff8b8913f3 0x69c25e882f0602)) (q (w 0x20be3858ab2834f 0x69e3368eb9034d 0x21c42d989f11685 0x19b445087c90cda) (w 0x20643e54dff834e 0x7c0d38dff152e 0x37fe5ae834e834f 0x203428089951191))) (q (q (w 0x16645c44995821e 0x300c68e86a09d73 0x26243a2844108c2 0x1c24387892111c2) (w 0x10341bb8ab30e16 0x1a862a4842306b6 0x265475c8ebb916e 0x22c433688a9003e)) (q (w 0x3b0e1808133034e 0xd6c206837713c1 0x295c40649e18846 0x3b7e06d8ed7964e) (w 0x22a476187d3003e 0x3a620d3c66d034e 0x15ec2f985471aaa 0x87439981e30ebe)))) (q (q (q (w 0x228c0ea83770e76 0x49c0918e910e92 0x7c2118457029e 0x21c42cd881705ee) (w 0x296452b4e91821e 0x8c0e386bf1006 0xe3c26385bb057e 0x3a9c3e48a771686)) (q (w 0xacc0fe810f1d22 0x21c40d3801f0aa2 0x1142bd40238cda 0x1c3c3af85f30732) (w 0x3ab408e87331aaa 0xe4a1c7c3770846 0x100c22e88e391c6 0xe3c33f83a30a0e))) (q (q (w 0x108c26384b50876 0x2d0e07080cf06ee 0x1cbc1c98409000d 0xddc554838f0e16) (w 0x3a5a003c5051686 0x3a1c2b6872f0b62 0x141c282800706aa 0x18e431d40079686)) (q (w 0x1cbc4728aa9071f 0x200c5a1800708ba 0x4cc438801f0846 0xddc4148187039e) (w 0x9740ab89ea800f 0x2dec22046398b8e 0x18242a3835505d2 0x5fa5bdc5670ada))))) (q (q (q (q (w 0x13c44f584a102ae 0x6ac2e3825b0c72 0x6343f38ec516f6 0x33741bb80071006) (w 0x73c00f84230872 0x228c1258829030e 0x115c21c80231d72 0x69c2cd881705ee)) (q (w 0xe3c6f740078cda 0x1ff439781d511ca 0x166c09381231dca 0x108c25e810f19f6) (w 0x43c67d8a970f6e 0x27aa011c423097a 0x159c1a683d3010a 0x337430482af0ad2))) (q (q (w 0x15ec49f863a82af 0x15a42b685470b62 0x10341bb891f06aa 0x61c0e784bd100e) (w 0xa40b6424b9332 0x24846f7833d087e 0x188431186ff0d76 0x1d2c3a0811b023a)) (q (w 0x321c67d8cf5146e 0x78c196824b0a02 0x73c0ab82e905ce 0x26640c38eb90482) (w 0x12f417b859b0846 0x2a5c0d38023034a 0x10e424a801f000e 0x69c2cd881708ae)))) (q (q (q (w 0x2d9439f40078cda 0x2034011c5011a3a 0x73c0ab82e903c6 0x22a42cd8187081a) (w 0x22da014c2f7107a 0x166c4ca80291712 0x1c33688a9034e 0x3b7c3e9402985ee)) (q (w 0x1c454801f0052 0x12d44a640078cda 0x166c30e4029898e 0x103449288bc82af) (w 0x69e33c8e8482db 0x92e039829717c5 0x253415c850711f1 0xcc4147896711c2))) (q (q (w 0x1a1435386a5065e 0xe3e08b813b136a 0x2db2290c521087d 0x35ac39d46398eba) (w 0x247e08b8c3e91f3 0x1f32492c59b0359 0x1edc5078b4301c6 0xbdc0d280070846)) (q (w 0x2d0c507493f803e 0x2ddc49f49958846 0x7c49282f71aa6 0xbdc5bb493f800e) (w 0x2d0c5b787ca9687 0x1c4928423127e 0xc04249861a927f 0x24fe003893f0fa6)))))))) (q (q (q (q (q (q (q (w 0xd6c69e85fb1ac1 0xe3c4024b7b8b66 0x131c25a8b7b10ea 0x249406d842314ee) (w 0xe3e00f893f000e 0x34f25bdc2f701c5 0x15241bb8bcd14fe 0x26243878b7b116e)) (q (w 0x2f1422087210e4e 0xe3c21189251162 0x1c00f893f01b6 0x16cc4ca8d3c871f) (w 0x15241ad84231006 0x2d5c0d2801f0d42 0x1a860038b7b0846 0x228425e8b7b13f1))) (q (q (w 0x1c49284230d42 0x125430d46a1871e 0x1c17b84570872 0x1a861c786a10266) (w 0x22c249fc59b0c31 0x7c4928b7b1d76 0x1a84003838f1152 0xe3c76b88a8800f)) (q (w 0x1a8400f800701b6 0xe3e26487b4800f 0x1a861bf837d1c31 0x386c55983791415) (w 0x27e63b985f0932b 0x282e14d8299047d 0x1ee253fc4ad1be9 0x139c75b4b578002)))) (q (q (q (w 0x33d63598ec8987f 0x24dc32285c509b6 0x35565ff8778926f 0x285c35381f518dd) (w 0x19a400341f58276 0x358653c88a298df 0xe4c21e8409099d 0x3582267c7210e12)) (q (w 0x1f326b5c30101c6 0x23e26b5cd6b16f6 0x17ec15c48f98846 0x3a465bd88069d0f) (w 0x186a74bcd1d100d 0x233c6294e9985ee 0x24c397861f1242 0x15241ad84230e76))) (q (q (w 0xad430f8c528127 0x381215ac921119e 0x1d745d7890f0ba6 0xd6c2a48093056a) (w 0x314e07083770846 0xbdc4928d531141 0x35ac0d281fd18a6 0x2acc2f0890e9aa7)) (q (w 0x34f415a870b0eba 0x1f2a559c35b0a92 0xbdc49288a116ee 0x35ac1bb8d531566) (w 0x35640fa4d538846 0x21e440381170a0a 0x36c317842316f6 0x11041ef872b0d5e))))) (q (q (q (q (w 0x22ac1ad86251b4a 0x36c211892516f6 0x1b1c75041f589f2 0x44c08c867d0eba) (w 0x152404981c3056a 0x36c2118d3706b6 0x45c47c409386ee 0x249440248f981b6)) (q (w 0xddc55988f91ab3 0x354c06d842303ea 0x7d600f800718de 0x24841a580931ab1) (w 0x3a441bb845d0e5e 0x108c6a981f51ca2 0x31bc003801f03fa 0xc941d48cf48127))) (q (q (w 0x1d04256881f10ae 0x18944038d1d05be 0x20c43f5835b081a 0x115c4928b7b1156) (w 0x22420fac51b0846 0x2dec0fa88ab02e6 0x7d628d8423124a 0x22f216fc1fd18a5)) (q (w 0x20142808d1d122e 0x27821a5c925081a 0x7d4211834b05be 0x125474c41f5834a) (w 0x24c28d81f50266 0x1c00f84570872 0xc74322400798de 0x357c2ee8da48127)))) (q (q (q (w 0x3ac43dd8c3e85bf 0x134c6fa434b9d4e 0x18945f48eab1d1a 0x2aac29348918f76) (w 0xd6c15a49178bce 0xd6c4b642b58a92 0x248c28f49e1837e 0x2aae03a8b989247)) (q (w 0x2fa2559c40f173d 0x18943308b9987f6 0x217c53a896a973f 0x314e3b98e1492d7) (w 0x2784637c5fb12e1 0x33d65a988c893c3 0x35661b881e3167d 0x35ae0df835b13c1))) (q (q (w 0x38ba5a9cb530e75 0x9ec1754e05868a 0x3aae2e186409d23 0x34f6456835b1a79) (w 0x15a275bc25303b9 0x1632747c5651d1e 0x2b0415f4ebb8bb2 0x8fc0f78eba9583)) (q (w 0x3aee26d864483df 0x16c4761c7551a89 0x9342b34ec98dca 0xbe424a4ed79b42) (w 0x202a76fc6190c2e 0x202e2fd82a50546 0x16c425681bf0e51 0x1ca63128c770c8a)))))) (q (q (q (q (q (w 0x1abc772cec10fed 0x3bae17c861a9dcf 0x3bbe6f985d90639 0xc9415f81bf105a) (w 0x3bde28c8d5e9de7 0x5c0d981b519b5 0x2bbe3c18aee99b7 0x3bba77cc5d91be5)) (q (w 0x177c5874eef864a 0x19045cd88569df7 0x3bf628087f69737 0xa72781ca790f79) (w 0x3c1605780a704e6 0x1bca783c07115e9 0x189449b46298c52 0x170c27786408de7))) (q (q (w 0x4640328cf4926f 0x3c2603b8c9099eb 0x2484779898f1201 0x263e3bc876f0dd2) (w 0x3bcc256892f0dcd 0x17c42d88c770c82 0x35ac3f48625131e 0x103452682930846)) (q (w 0x263e2ca8ede925f 0x146c22b8439125e 0x249c45e8e96925f 0x108c3b6877711c2) (w 0x2c3c196892a9d2f 0x24bc74b85ef0b9e 0x2d5a495c40d0526 0x47c70d851f17f2)))) (q (q (q (w 0x1e0c38587410ede 0x103406d81a506b6 0x3474402492f8526 0x173c4af8b0e9d2f) (w 0x1bfc3b985ef1de7 0x24bc74b874b0e8a 0x10e44c78293081a 0x238a497c51b08ae)) (q (w 0x5b41bb88bd0876 0x3472471c40d0846 0x24bc47188070562 0xac6495840d0526) (w 0x173c1968e591b89 0x103427c8d5f1ae6 0x1fda158c2b10526 0xd6c4ca492b9a3a))) (q (q (w 0x1d04490840d0846 0x3aea497c74313a6 0x175c2ec8e9f063a 0x24bc4258d2b126e) (w 0x2104408884f1256 0x103452687db0c4a 0x2656151894c925f 0xae412f828f0ba2)) (q (w 0x16c418e85f10bce 0x190432286e90ee6 0x12ec25787350e66 0x5b445e88e3095a) (w 0x213c211892f109a 0x1f6c31288411022 0xac477e840d149a 0x238e1e688568563))))) (q (q (q (q (w 0x1a9c0db8a8b1c6d 0x1dc149814115ea 0x30fc1168ef8925f 0x12da74bc82d1517) (w 0x285c59d88d7016e 0x1dc76081170d4a 0x228453c88050f96 0x108c6b588ad10ea)) (q (w 0x35ac4508e970fd2 0xdac6ed40b78846 0x16540d9800d1a92 0xc7475d8e16896f) (w 0x189449b84b7187e 0x153466485d90bae 0x10e476f44b78b2a 0x3a5e2ca8b3b88ae))) (q (q (w 0x14342958eab1be1 0x3a5c249892f1122 0x16542a68cc90bae 0x2de31280b71b0a) (w 0x22844148eef0e51 0x3be41a54e978846 0x9c41928a790f76 0x3a5e06d86251d2e)) (q (w 0x3aae7588a790fcd 0x1f9a75dc0df1d2e 0x12dc785ceb10926 0x2dc06f8ebb1b0a) (w 0x37d205bc2b10872 0x3036450882d181a 0x37d426984e31d95 0x37c74b87e70fb2)))) (q (q (q (w 0x18942118c0d1ad6 0x124c4978890981b 0x16542a68d851676 0x224406f8f0a9123) (w 0x17646068d85096e 0x13e46af8d730bae 0x2de1588439016e 0xc7432286290c91)) (q (w 0xfac67a878a896f 0xddc22e87350dd2 0x79c10546298846 0x12dc12f878b00d2) (w 0x24841f58901095a 0x1cd439786d50dd2 0x22462e286b28c93 0x9fc18e892f98ee))) (q (q (w 0x117427c8d5f1ae6 0x229445183770c92 0x35ac45088711052 0x13e452b4b3b8846) (w 0x124c6d287cb100a 0x167442b8d89074a 0x1fd2606c4e70c4a 0x201a67ac7bb14ae)) (q (w 0x295c3fd88090c52 0xddc324845c8c53 0x18a40d287cf0f9a 0x108c67a8c3f04be) (w 0x336c61f46298526 0x35cc6d2827f075e 0x29e431484f91abe 0x10e41498b3b181a))))))) (q (q (q (q (q (q (w 0x108c6b5862508ae 0x35941ae880a8c53 0x1ba44c8875f07d6 0x192639a872f0e66) (w 0xe941d784f31be9 0x357c6b98da504fe 0xddc324845d09f2 0x20a445287e71146)) (q (w 0x1894211843910e2 0x1f3452b88068c93 0x202e5cf8efa9013 0x12b422e89111201) (w 0x33d44048df506ee 0x202c53c86250846 0x358440449118c92 0x240439088e1117a))) (q (q (w 0x2444709893d095a 0x502404c6490846 0x24463e68077193a 0x1ba44c48e8716d9) (w 0x295e480872b0e42 0x35dc59dc309064d 0x2442606c625127a 0x30342568a7914ae)) (q (w 0x36942e7832d074a 0x202427c8d5f1ae6 0x189431486490526 0xcdc18e86f28c53) (w 0x38bc26746499052 0x79c2d885eb0806 0x125c26d857d0c82 0x2e7c5878e170b9e)))) (q (q (q (w 0x1dcc45089370c92 0x1ccc47082b50ebe 0x18bc21184570e5e 0xddc14988a50c4a) (w 0x31dc44888a0899f 0x36942ee831d0e52 0x22f427c8d5f1ae6 0x108c41488a3099e)) (q (w 0x69406780df0c4a 0x2e7c73a44cf81b6 0x3ad449b86b31ae6 0x108c45e872f056a) (w 0x1eec3128271064a 0x13e416f427181b6 0x18941a587cd04e2 0x133c53c84cf01b6))) (q (q (w 0x18a406f8eab0c52 0x2a2a05bc2b1016e 0x3a3453f42719022 0x45c27c8a171ae6) (w 0x204421187f71ca2 0x212478188490c4a 0x3c0c47c87f6856b 0xac442482b5109a)) (q (w 0x238c32042b5816e 0xad406d8f0285bf 0x2de15880b71092 0x2272158c40d1e11) (w 0x1dc5f142b58b62 0x17147668ae48697 0x2fe472288b2899f 0x2bd22f5c5a30b4a))))) (q (q (q (q (w 0x234444e4629836e 0x2de33480b68c93 0x1bfc3b98ef31b89 0x19a4149872b0e4e) (w 0x1ca62a88b7e8de7 0x146c3348457131d 0x1dcc15a890c9013 0x11740b68733095a)) (q (w 0x2c044308885081a 0x20245bf42b58c5e 0xad420684390de6 0x3b043fc48918846) (w 0x1dc7368b5291a3 0x26a45bb48e390c2 0x238c488c7bf11f3 0x234448848e390ba))) (q (q (w 0x2174394872b0d5e 0x2cfc40e84a28e53 0x37d40f185c31ae6 0x176471889cd121a) (w 0x124c66487bf0bae 0x217c6c285950a9a 0x224442e88e30e52 0x2054317842308ae)) (q (w 0x19a4312883f0526 0x176477b4729816e 0x1f741d283a9063a 0x12b425f864510ae) (w 0x1bcc404885f14c2 0x189440a84570872 0xad4206851b0cd2 0x2a2c75842b58846)))) (q (q (q (w 0x23e2379c669102a 0x207637988098266 0x22144b585491435 0x15441ad881d10c2) (w 0x361240ec6250846 0x1bce33486f30926 0x1fe408b8e031af9 0x202421187bf00ee)) (q (w 0x207442f86f310c2 0x20fc39482b510ba 0x1c346e240b7816e 0x1bce2ec8b6a856b) (w 0x7ae19881eb1d09 0x3712386c5d11cc5 0x116c34247298ae6 0x10341498ad11e12))) (q (q (w 0x20762eb88f09013 0x30e06184a9086d 0xc5e1568a13062e 0x2c4a254c0f91b15) (w 0xa9c7154891890e 0x238e17a895691a3 0x37b247cc2f519b9 0xd244f2495785ea)) (q (w 0x263e2428e3892d7 0x3ae24f2c1b31985 0x3a6c1544a1b85ee 0x295e2648aea8553) (w 0x302253fc3471cf1 0x16842da4a8b8b42 0xd1e1a386a08b6b 0xc7a350c5a30e19)))))) (q (q (q (q (q (w 0xd144d3431f9d36 0xeee5fc83ba8e1b 0x33ea4d3c66f1679 0x2fe43864aeb822e) (w 0xc8c6468c668e1b 0x16544c14b1385e6 0x2c4e1798b1316a7 0x3bb44cc81470215)) (q (w 0x37046338017001a 0x2c4c17982b30872 0x2dfe2e78d069627 0x2d4c5894bf9881a) (w 0x2772589c0b705e6 0x257a5a9c1e30526 0x51c4f24c098dfa 0x24ba4f2ceed1332))) (q (q (w 0x34a44f28c671766 0xacc3348dc11746 0x115c497c2a705e6 0x58a05bcb13016e) (w 0x367c3a549e58332 0x10240378e189627 0x3036431801e9747 0x370264ec7cf000d)) (q (w 0x169469e4cc385ee 0x19bc49280070b42 0x115c21c8cc3092a 0x1a661c1330846) (w 0x1e743938755188e 0x1a66dc42306b6 0x336c05b4cdd915a 0x33d600380b699b7)))) (q (q (q (w 0x33d43e783011305 0x3372661c0b71986 0x2dc66d8cc30b36 0x336e03981409987) (w 0xafa372cec30dc9 0x6fc27386411d92 0x18141764cdd8c4a 0x33b60f18cec99eb)) (q (w 0x2e8e1c98ba30731 0x1f6269ec1bd0575 0x33ea6b0c7bb01aa 0x24ec19f4d658846) (w 0x16542eb8cc89277 0x3543ed4d6b8a9a 0x38145d14d778f7a 0x362e1568a0a9747))) (q (q (w 0x2da6cfc2e5043e 0x36c6064c9d993a 0x327605b8cc3193a 0x19a409981f51aa5) (w 0x2dc60680b7193a 0x2eae05b8bab03eb 0x10341bb835b1585 0x169445288b3115a)) (q (w 0x16642cd80070b42 0x1d725d5c0b71756 0x22b45e6835b18e6 0x38c00385a31166) (w 0xbf45d5866f130a 0x1b7205bc0b703ea 0x7d614780e38512 0x4ea4c2c60905cd))))) (q (q (q (q (w 0xbd40c34bab81b6 0x327615681ee98e7 0x7cc35982e50c12 0x3b0408b88f69987) (w 0x6fc4b382be91ef 0x44c6a582ba9aa7 0x235409d42bb854a 0xafc0e1878491ab)) (q (w 0x259c3544d4b9ce2 0x37b60df8af48d53 0x3c22701c29300ee 0x2706701840d1382) (w 0x10344958ee70e95 0x202441f492b9382 0xa4c1a548099256 0xbc56a87a09257))) (q (q (w 0x1d6c1ed829d0012 0x96c084824b074a 0x9c442b84311c26 0x189454287c1127a) (w 0x123433784df10d6 0x2dc49588451092 0x267c3e542719012 0x9c613887bf0f7a)) (q (w 0xa4c5688d591399 0x20261b88c688f83 0x6dc3878b3f0ad2 0x273457a86ab03c6) (w 0x1dc2ca854d0282 0x284a4e0c2710526 0x13a474f4a85885e 0x2a1474f4ad589ae)))) (q (q (q (w 0x190426785c3047e 0x1bcc6b5866915aa 0x204442285950c4a 0x9c42a680b71382) (w 0x249c68e87b6899f 0x10342e785ef0eee 0x32bc3e48d2b0526 0x133c3de87c50b2a)) (q (w 0x149a138c0b704e2 0x10c44b044cf9dfe 0x230c09d496181e2 0x140408b85271187) (w 0x2a1601c84549383 0x23fa634c369162e 0x8fa421c6251086 0xd942b54e2b83ee))) (q (q (w 0xcb463d4e2f8b86 0x286e50d8b7a98f7 0x166472f805f0fc1 0x8ae11586ee9c63) (w 0x166420946ef8512 0x18c62b427184e2 0x315e6f286aa8827 0x379666d80730822)) (q (w 0x38e61a9834f0fc1 0x128a722c1cd1bbd 0x349c5514e5f80be 0x117e22f895d0852) (w 0x257635982ad05d9 0xafa731c0f10e99 0x13b40494e759db6 0x5400c834c8127))))))))) (q (q (q (q (q (q (q (q (w 0x39e61b48365076a 0xe741cd83591c75 0x4fc033867c9c77 0x3a3602f82ea9d0f) (w 0x464033837911ad 0x12346c2886a9d2f 0xa4c58c4e9b8cde 0x3ae61ed88f29d57)) (q (w 0x13b44218ef90125 0x1dc75540938c4a 0x29f422d85269d77 0x3aec5ff87130e96) (w 0x2044761c40d0526 0x20a40494ec98126 0x323c09f40938fce 0x45c2808077081a))) (q (q (w 0x34c76487d50fb6 0x3a6c0698b7b0126 0x1462049c669018a 0x9c2647c3a50752) (w 0x3aec42240938126 0x1ffc08b866916f6 0x287a049c093016e 0x20fa764c4d709d2)) (q (w 0x1abc3348b7b1832 0x45c20685270e96 0x3a6c42e87f90a02 0x9c406280b710b2) (w 0x1a6c0724ecd8126 0x300234dc1a50ce2 0x1ef4600c40d0526 0x1f244ea866916f6)))) (q (q (q (w 0x1f1413880c51d36 0x1e82138cecd016e 0x3b6276dc293052e 0x1d2276cc2f50246) (w 0x8ca779c0ed01fa 0xdb43d24ef78c9a 0x3bee1808dbc9df3 0x3bfe26b842f0899)) (q (w 0x23dc35389671211 0x2efa47bc0d31d8e 0x1a9c352896711c2 0x2d945c58462977f) (w 0x2efe5df813a9e07 0x1df2785c60b05c9 0x10bc306414d829a 0x3c3635486a68efb))) (q (q (w 0x541a8810908a5 0x39e41da8019001e 0xc046e44f0f8b86 0x353465d844c9e23) (w 0x43c34a4f138c82 0x3c5617282e703c6 0x50262bcc570281 0x3c5e0698ac19582)) (q (w 0x215a596cb2d0735 0x180c2264c8f991e 0x35a66b482be9e33 0x3be626f8d4d1df1) (w 0x386278dc5cf1b99 0x1cec5068d030852 0x3c7605c81089c33 0x7ba78fc5cf14a5))))) (q (q (q (q (w 0x124477541ef8b2e 0x259c4678ef69e43 0x1dc0df820d0d9a 0x3c843eb87c910ba) (w 0x228441488490526 0x3c5a47fc8ff0b62 0x17d42324ef7837e 0x54c3128b9a88cb)) (q (w 0x123443589a709be 0x2e6e3018ef882a7 0x32ec77cc6030f49 0x41c65dcd3b0c8a) (w 0x20ac1064f178586 0x137c78b4f238526 0xb7c3ad8b9a9e2f 0x137c66f4f2589be))) (q (q (w 0x2f0c77f4cdf891a 0x157c77c4bc38c4e 0x157e26f8d3b0c8a 0x39e47878db30f49) (w 0xed41a84d3b89be 0x2afc3018937002a 0x39e469d87a512c2 0x157c6574d3b89be)) (q (w 0x384c4054db3891a 0x1a9478f8d5e9df3 0x45c47b8ec709f2 0x173c27c8d3091ef) (w 0x3c3e27c84629dff 0x183278fc5130a85 0x1b646264cd199a2 0xa16142833e9e4f)))) (q (q (q (w 0xb22c2c0750b09 0x2b2016c0ab04b2 0x374c3fb4f298506 0x3c6678c86449e57) (w 0x1982646cc8d1029 0xa8c119495f92be 0x2fc60358bf08467 0x243a035c06b14a9)) (q (w 0x16d2796c5d106fa 0x227456282610466 0x16d620285268467 0x1c0a562cdd31009) (w 0x3a842314f2f8ce2 0x3cc645e83770bf2 0x149c29184b317d9 0x11543d3815e9e67))) (q (q (w 0xe4c01283629e6b 0xfcc2c84f378736 0x19fa2c8c419190a 0x305279cc0d70192) (w 0x9c43e64f3b881a 0xf341e485649e7b 0xddc5394f3f8832 0x3d0e03b8e6e9e83)) (q (w 0x4fc1b188af0e0d 0xac2d74f4597e2 0x2774106840903ce 0x31477245af94b6) (w 0x3d26083873c9e8f 0x326262fc06d18bd 0x283411c4c998856 0xd242fc823986ee)))))) (q (q (q (q (q (w 0x35f439d806700da 0x1445654f4b822e 0x19f27a6c0af0156 0x393a413c827144e) (w 0x330a177c1f305de 0x19246a24a2785ea 0x27bc3b982328c93 0x1bdc37c86fb12ce)) (q (w 0x30041a084ff09f6 0x26ca119c293081a 0x262411c4cc38b3a 0x1b439f8e4f91c2) (w 0xddc4ed852700ce 0x15242068efd1e9f 0x3d4642588410f7a 0x3b0c0d282330f95))) (q (q (w 0x3b0c3e642339ea2 0x8ce6618233109a 0x3bdc3f384ed11fd 0x228442487c900ee) (w 0x8ce3348cc30466 0xe8c21484b31441 0x1fe2068c0d1115e 0x1efc42e883f154a)) (q (w 0x8ce661823310c2 0x8ce119859d195d 0x19a4119859d1335 0x23fe78b886a8467) (w 0x1d2c2e786ff12bd 0x257e2808d1d099e 0x2fa42e784f9099d 0x2f6a661c6250cc2)))) (q (q (q (w 0x2bcc2068293181e 0x319a607c7730e1e 0xa4c0508c0f105a 0x2c4c6614f5180ee) (w 0x103414989d50a4e 0x319a589c2711ea2 0x8cc1388b131022 0x2c4c4148c669627)) (q (w 0x2c4e790823304e2 0xa4c52e4cc38cd2 0x149a7a8c07714bb 0x173c2674f53945e) (w 0xe4c5c38e149eab 0x1b34385876f143a 0x54c1384a1d881a 0x12344d38e9b1e2e))) (q (q (w 0x54e66182330cde 0x2bcc37e8ced13b9 0x8ce14986ab0d5a 0x16245c3c3f70bbd) (w 0x180c67a848104f6 0x13c22c4c6630cca 0x5fc1e585350942 0x18620bfc0af0312)) (q (w 0x128647782eb0ca6 0x19a44aac9551171 0x198a661c5a70b42 0x31e43e74ced85b2) (w 0x2eb4177812b109e 0xa9c41b89b10d66 0x326a177c89b05e6 0x11f400780150032))))) (q (q (q (q (w 0x12142278d750a2a 0x223c112869d085a 0x326e06280db01a6 0xda426c8d7b18d5) (w 0x1214228844f1aea 0x34c44787ed085a 0x4bc3e7870101b6 0x3a6e062812b025a)) (q (w 0x2e3445c879f1159 0x3c5e24582f91b82 0x286c64d884f0f9e 0x31417788631d36) (w 0xa4c2f44c9b9136 0x1684354876f1d37 0x330c6c246a98b46 0x25c2354c6a9115a))) (q (q (w 0x6fc1ad8a510bfa 0x25c43e088ac92e3 0x1214244888f114a 0x213c78b87cf0d52) (w 0x3622354c5a51436 0x1f044274a518912 0x2a5c44747c185ee 0x1f044c189af1172)) (q (w 0x1f3c2ca8a51114a 0x12f448247c18256 0x260c4d788b9111e 0x22942d185a70b42) (w 0x3c3409d4cc3800a 0x330c2cc8f0d909e 0x168400288a5081a 0x330c17b8f0c9987)))) (q (q (q (w 0x1f3c3e088ad0b42 0x1aa6354810f0256 0x131444781050fd9 0x169c2d08905097a) (w 0x166463347c18b46 0x15443e088b91306 0x1f06179840d106e 0x194c6ae846b15c5)) (q (w 0x15345c68d2d1a56 0x1445287c1115a 0x218c15382f305de 0x22cc44d8c9b0d52) (w 0x198c16c8cd885df 0xbaa354c66d0c06 0x35cc4aa47c19bd6 0x169c2d08ba705b2))) (q (q (w 0x255617b884f0a22 0x3cea64dc1070f01 0x18d4661c78f0ee6 0x16842428dc11172) (w 0x109c1144f0d8b4e 0x2f6c3ce81e900da 0x262452789810aee 0x30bc1bd874f0eae)) (q (w 0x22b4206835b1586 0x2a5c45c89830b36 0x168c11385a103fa 0x7a606d887d0b4a) (w 0x50435587731829 0x7a44278077081a 0x7a6786888f01b6 0x13144478c370fd9))))))) (q (q (q (q (q (q (w 0x249c51a84ad097a 0x22e42068c150eee 0x2412113c89b1b82 0x19a445c84bd081a) (w 0x8a62d185a70b42 0x12b425e87d71171 0x2a2461047d7906e 0x15845f247d78fae)) (q (w 0x2ecc56c8c77083e 0x1f5c45c487d9336 0x1214447822910fa 0x22940f48863044e) (w 0xbbc44d8837000a 0x89e1928c7683d3 0x10341498d551829 0x1f3c0f482f7109e))) (q (q (w 0x5400787008faf 0x38746eb8df509c6 0x14445f48625106e 0x2ece24488a49513) (w 0x2fa41fb83371511 0x2e74288883b0cd6 0x22e45ad86349513 0x2ecc5ce83711512)) (q (w 0x16942d185a70b42 0x11d44aa4a89914a 0x1aa423c495588e2 0x2a24244851112aa) (w 0x1f3c0f487d7114a 0x37020f4c2ef1136 0x1aa617c82ef8916 0x13144478dcf0fd9)))) (q (q (q (w 0x23aa3ebc4ad097a 0x1f5c2d385a109f2 0x223c1148cd28faf 0x229445c87d71122) (w 0x7a417c86a9000a 0xd6c62341e99136 0x1f5e4e5843e8453 0x1492448c29316cd)) (q (w 0x1a6a36ec6dd17da 0x19e45518e830972 0x84c40b44b9834a 0x1c5c157812305d2) (w 0x1a6e17b808500fe 0x3962475c4c51af1 0x238c14b8881065a 0x57c35884a90f52))) (q (q (w 0xf8422f46b185ea 0x2cac46788e10ee6 0x743a0873f0e8a 0x1ffc38b8d1d0a02) (w 0x223c08781270246 0x117e20685b310d2 0x17d450d88bd1119 0x1cfc47288e10c6a)) (q (w 0x222c2d985270e82 0x14043ff4955881a 0x222422f89551397 0x222c0998e010926) (w 0x66c22f888892ab 0x49c44384a902c6 0x255434d86b10256 0x1a8234dc88b05ea))))) (q (q (q (q (w 0x1d7c6a28bcd0382 0x11843978733119e 0x18d445a85f50c42 0x1d3c65a83770b66) (w 0x16cc2f446b18f0e 0x2a263358ca292ab 0x215a2f6cacd0bd9 0xd02566c6270752)) (q (w 0xb6c2c6468b8d16 0x172c6c28da496b7 0xebc322864104b6 0x172e26986270752) (w 0x189e0d981b50c19 0x2d9e42c80b710b5 0x87c10b856103c1 0x2ece4678c2e8ac3))) (q (q (w 0x30ba2bfc57f0a9d 0x9546d04be586b6 0x6c471542558ace 0x20825f4c54d0b26) (w 0x30de4128c15816e 0x311e62780b719dd 0x38ae1f780150715 0x312a786c50b0b95)) (q (w 0xfcc20c4c4b80ee 0x50401284449e2f 0x24843a586af01b2 0x73c64e4f3b8e82) (w 0x4b41a64c9d8ace 0x8409d4f57825e 0xa2c11e4021827e 0x30f461186d6847b)))) (q (q (q (w 0xfb628883ec8517 0x108c5f285871179 0x114424e84f48b0f 0x182c6ba4f5988aa) (w 0x11e023857a9eb7 0x131438b8c430035 0x2dda621c4ad097a 0x195402e4f5d85f2)) (q (w 0xba45718cd30a96 0x3d7e17c82a70256 0x2b8c7af89b10d65 0x20844438e010256) (w 0x3d7e15382f90266 0x1c5c468845f1115 0x19a45d688930246 0x3d7c7ae88891042))) (q (q (w 0xbe467389b113c6 0x2d9437a445f854e 0x1ffc2808293067a 0x7e40f8888d108a) (w 0x83c174832d03c6 0x117c07b854b078e 0x3d7444482a705f2 0xddc78143c79ebe)) (q (w 0x51c4d8445f91c2 0xa9c17282e90d66 0x16cc695888a9e07 0x21146e2889d0b9e) (w 0x1dcc22f888d03e6 0x1034293873f0e8a 0x3d8628086691126 0x152c4d886b31769)))))) (q (q (q (q (q (w 0xa9c0fc81f70b06 0x117c39f8d1c976b 0x223428082a7081a 0x3c0c7b08edf176a) (w 0xa9c17c88210ffe 0x3d7c22b8f5d1112 0x1e7c44943c7878e 0x15a25dacdc108bf)) (q (w 0x2ed442c4edf8b2a 0xbe45c6888b078e 0xbe430e8599108a 0x53c7228716976b) (w 0x286c76c8a27024e 0x2ed417c88210b32 0x249c68e87fe944f 0x34ac2e78dc50eee))) (q (q (w 0xf1c42c879f1116 0x289c422840d1c02 0x22244c188930266 0x391617c8bb50926) (w 0x224c312895f0ffd 0x222c422879f0526 0x289c72285950c1e 0x124c7008889081a)) (q (w 0xf1c42c8133176a 0x289e703884492bf 0x222c34d88eb0fc5 0x224a34dca230b36) (w 0x1a6e17c869b1b82 0xbe434d8b771111 0x2ed63108a8a8d37 0x39162628c230c6e)))) (q (q (q (w 0x3925dac6231769 0xae41838e7f02d6 0xe8c151832f0d3e 0x2ed431b84b11516) (w 0x17442e985b91c8a 0x27bc3b98dc50be2 0x1be437d896711ca 0x222420683410dee)) (q (w 0x3704449829316ee 0xbe4099888f10d2 0x1a6c42283c710b2 0x3963ff895f111a) (w 0x1b0c38682931e61 0x9468186750cfe 0x22f472185f90852 0x274c3b980450236))) (q (q (w 0x276c59588e11312 0x8c39f87430e8a 0x21a43ff8d1d0a02 0x2234700840d06ee) (w 0x124c444813312be 0xddc370404581ca 0x5ae2a486b081cb 0x3d2c2fa8cd70d4d)) (q (w 0x5ac47089890e76 0x3bfc6b943078f3e 0x30fc11683371be6 0xc1c44988f70fc6) (w 0x1524336882110d2 0x1ffc02287c506ee 0x296401581c4860f 0x32d42ab85550482))))) (q (q (q (q (w 0x294c27c874f1a6a 0x7161bb85491a62 0x32d403680671c31 0x23844c487530272) (w 0x1e4c3c3878d0d5e 0x26c430f80c51706 0xa9c2a48d350cbe 0x196c66882e88273)) (q (w 0x143434a8f1503c6 0x7142e7813909f2 0x224c0fe85b30ffe 0xbcc4cd887d0b3a) (w 0x21a41838859054e 0x115c4458821111e 0x153c33680450f8a 0x2fdc23141398ade))) (q (q (w 0x4e20e2c8e114a6 0x4e602287c5169e 0x114159827108bd 0x26c405c8130860f) (w 0x7dc2c18661147a 0xa9c571820f05ca 0xf1e336899b05e6 0xbcc1e3832d14b9)) (q (w 0x20841838859054e 0x1dc02287c508ae 0x4e44468b7b108a 0x222c02287c50cda) (w 0x9c422f88448273 0x12544f18b7b10b2 0x289a183c04508ae 0xc1c334889317a6)))) (q (q (q (w 0x115c24a8889111a 0x272c7a74307808a 0x22243e28869081a 0x23643ff43c7808a) (w 0x15241bb83c700ee 0x1f1409c8889060e 0x377a09cc88b008a 0x38e2183c2f70b32)) (q (w 0x7cc10e88f9010a 0x1cea1e3ced905ea 0x1a944b388e11212 0x196e069813b0d4e) (w 0x26c43fc86e310b5 0x1a5630982e50d66 0x32b43df8f51107d 0x2fc00b82d9066e))) (q (q (w 0x2c4c27a866516f6 0xdb422983af199e 0xe9400583f71a56 0x30405c805f0946) (w 0x31e4423469b96f6 0x199234fc7c710b6 0x2dec34f869b065a 0x123408783710d2a)) (q (w 0x28c05f8017199e 0x2e402f84a307ee 0x17e43ce46958922 0x6d42c7469b92e2) (w 0x145450f469f8362 0x30da370c5170d63 0x2052371c9a719aa 0x3146b080db0552)))))))) (q (q (q (q (q (q (w 0xb1a154c133046a 0x8ec0d781b3045e 0x236617c8b80858f 0x1e7c41685951229) (w 0x6d40d7822f0c5e 0xb1c05b854a91ef 0x4c0d982ff0596 0xb1e46c8825035e)) (q (w 0x15a42b3891b1199 0x152e0da81af045e 0x1182466c6691015 0x24ee21183771276) (w 0x1c4afc2930e09 0x5c6e488211276 0xcb441b8013001a 0xbe44cc810f1d16))) (q (q (w 0x272e28080e49277 0x43c49d866d1052 0x209417c89990ffa 0x5c006801311b2) (w 0x4c778493b8f76 0x246a513c1b50362 0x1c5c24881530b2a 0x1c1447b883d016e)) (q (w 0x1d3449d8831144e 0x1eec46c8825058e 0xb1e009800d002e 0x33da3ddc42d0c4d) (w 0x23660da81b10026 0x17962d985e51e6d 0x20ea3ddc6250f75 0x12b431d483b8a22)))) (q (q (q (w 0xbc465b48f788aa 0x24ee1b285cc85e3 0x154e1aa855311ed 0x23de65e83750725) (w 0x20dc40d80df1451 0x294e0678d12944f 0xe2a52ec4f91971 0x6bc5904b1387de)) (q (w 0x1340904b21836a 0x29f40c880b108b6 0x4fc0a089dd1cfe 0x1abc36a89d3067e) (w 0x133c3bc87710dfe 0x1c1403b82931b8a 0x4c00680170b36 0x103416385cf1036))) (q (q (w 0x2e0672c8e148243 0x2f4e2b38b210b99 0x1c5437d85b313f1 0x261c141859b067e) (w 0x43c5968063042e 0x6c40d782f71332 0x5c009800d058e 0xa4c6e58a7c93f3)) (q (w 0x257e4af8b8094fb 0x257a5c0c5010fe9 0x4c0068017035a 0xaa44bf4bf78cd2) (w 0x215c1ad82f7095a 0x2fdc09087150b3a 0x328c2e78821074a 0x18943348d5f0f76))))) (q (q (q (q (w 0x1c7427c82c7081a 0x4c00680171702 0xdc453e87048243 0x5c2c685930b32) (w 0x6d40d88013001a 0x16644af42a9858e 0x1eee009800d002e 0x189448d84690c4d)) (q (w 0xaa42e787bb0d3e 0x5c5c0871d0242 0x10347a98013001a 0x3b0c4fc88108243) (w 0x20f4163840d06ee 0x2c3463844698242 0x2a64234871d044a 0x13e4256833b0df2))) (q (q (w 0x12f438b840d0a4e 0x20f41638a2f146a 0x4c00b800d0242 0x28e42168d5c88d3) (w 0xaa42e787bb11b2 0x12f438b84691062 0x48441e8a2f146a 0x4c00681b3002e)) (q (w 0x303c0504121836a 0x1c12050c0770526 0xbb417b810f1d76 0x340d980171d16) (w 0xcb416381b10026 0x54c60a41218242 0x6bc1178bd28553 0x307c4984469836a)))) (q (q (q (w 0x11423ddc40d097a 0x36c34d48318212 0xd5c2dc88ca9263 0x358465f88149197) (w 0x6bc0d980c501b6 0x17cc5e7495f8266 0x233c326883293f3 0x3bb2326c1c312ce)) (q (w 0x138422a4833818a 0x120e2888482961b 0x20a25c0c5951b11 0x278a5e7c12114a2) (w 0x20542448bd38cda 0x4844148bf78f3e 0x305441d883c982b 0x2f3c2cc8705199a))) (q (q (w 0x20a42448b810e2a 0x4c00680170242 0xfb416c8b9c982b 0x20f261bc4890dc6) (w 0x1c1460a8c3717ee 0x2e0438a8bcf0b32 0x5c09088290912 0x1fd25e7c013001a)) (q (w 0x1de435780771afa 0xb1c382829312aa 0x1c542e78bcf104a 0x5c09088291702) (w 0x2f3c7788013001a 0x2fde00981b1036a 0x2fdc41e8ef10551 0x6d40d880131702)))))) (q (q (q (q (q (w 0x2f3c41281211052 0x1dbc3b282ca97ef 0x16cc3cf85e9102a 0xa4c38a883d06b6) (w 0x165430a80b70846 0x3bc446c88210e0a 0x6cc2e78bf7091a 0x20a40da81b1035e)) (q (w 0x4c00680170242 0x1da23b2cbcf104a 0xb2c1e0832b02f2 0x123430a8821191a) (w 0x20a411d81af0366 0x128c1f783f90242 0xb1c099808d0b26 0x20541178235053a))) (q (q (w 0x2094154883d0f3e 0x1c142ca8715179e 0x6d43b2858d0b32 0x5c009800d0362) (w 0x193c17982e491b3 0x10dc25686270a7a 0x5c21c84231662 0x209441e81b10366)) (q (w 0xb2c082832a8c4f 0x6bc0d9822f191a 0x2cc617988150476 0x205446c86270e2e) (w 0xfd441e85b30f3e 0x1c541548705075e 0x16542cc84a307de 0x20943b2858d0b26)))) (q (q (q (w 0x20a40da81b1179e 0x4c00680170242 0x189e1598b308553 0x8bc195810b0599) (w 0x6bc00681b3002e 0x6ce16381330476 0x316c412801f0b39 0xacc4148837000a)) (q (w 0x1e343a98be48ecb 0x2084179876491b3 0xaa42a881210c4e 0x209400388208c4f) (w 0x19b441b8005167a 0x2044090882905ee 0x20f4313874d0f3e 0x189e009800d002e))) (q (q (w 0xa4c3a680db0695 0x5c009800d1042 0xf240574765858e 0x2ba41ec36b07aa) (w 0x15ac2e681ab079a 0x92a598c19d107a 0x2cc43b482b31066 0x23438287650366)) (q (w 0x166c14e82c70266 0x189c416823508d2 0x6bc0da81211052 0x4c0068017045e) (w 0x209408b8b188367 0xa4c2708c710ffa 0x3400b870500ee 0x11a42cd82c70026))))) (q (q (q (q (w 0x20a40d98627105a 0x34c1a547658242 0xbcc3a687650036 0x11a42cd87050526) (w 0x5c313882d058e 0x6cc59e8013001a 0x6e09088290cda 0x3400b89e30211)) (q (w 0x6f472947658266 0xfac15c82bf13ba 0x1bdc37c896713de 0x1d94082874d0682) (w 0x206c336801b018a 0xaa438f82c7106e 0x11a42cd87050526 0x6cc0908829091a))) (q (q (w 0x3400b8627105a 0x5ec0d4401b8026 0x2f0c66f8d3b064e 0xbcc657859d0abe) (w 0x6ce26f848d0cde 0x23fc66f82c31b65 0x152a161c48d0cde 0x484414848d0b36)) (q (w 0x15140bd8cba88d3 0x137c4358f250212 0x152c23481b28a97 0x3400b822f0586) (w 0xaa416381330476 0x123400d866f0dc6 0xc9a0d9c1211052 0x1c7c11d822f19ba)))) (q (q (w 0x484414866f0552 0x208400d82c712be 0x34009874d0366 0x6c1178aed002e) (w 0x4c00680170e2a 0x8ec17b88108477 0x6c09088290dc6 0x1a9c4b38a268477)) (q (w 0x27340a081e503ce 0x1d344af82a90e3e 0x166c38280770526 0x2dc38e84890c2e) (w 0x19bc11d81b31042 0x3400d81211052 0xb0e16380170026 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(2,15101255864),(3,92915846799445),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,2064547),(15,761166616981053492),(16,153933305790469),(17,3800466176182147399711),(20,2535563671855448907461402672087084),(22,515044718533180521813973803150),(26,71335072983970160288530573),(31,623991905946860888497117528197),(34,14228332628),(35,13208332681416278089735),(39,84929621543246900267909127),(44,13825794191),(46,999917878961823879),(53,1261037035473543173),(72,1026919679476473908),(73,76473081297118850762317849),(77,108313439240333),(78,16980345020),(80,55531847098393),(81,127006949040225),(89,10551960982613777358867),(91,16979255381),(97,117661972979867),(104,1182071540700682063875114361678087732961927189),(113,1842030525603520556),(114,463924094242054166),(115,207993875794555024665588318212),(143,1477228511097069575),(144,1335393),(156,125358553358420),(162,9335097462319832473769),(166,69823472825457920598876313),(169,1139536064345866327),(171,125908578402473),(181,1020100375103500494258305409046),(182,3800466180031243804754),(188,62870636581021727692275848),(191,343040685466027991641699281211697637982344),(193,544759510679549847462585991314),(194,7564052382712339865754),(195,828756900778885270),(198,37782732284096246259638301),(201,1612345298024448007),(202,10551960975468025602070),(210,548888),(211,262463237929012188374643032068),(212,9445746396616225054880),(213,16913375373),(214,17181769897),(217,1745059),(221,1333121018059104264),(226,124831036734132739109339158),(227,10773348923201055662084),(228,10773348927599370608644),(238,810742502202318980),(239,1026915284316102788),(240,1026919682631049348),(244,876630),(245,32040297639329678275895302),(247,69823915709446375725146274),(250,224857241894961),(253,1035923583082487942),(255,886464203846024866999950450725),(256,194073801728008),(263,12752167047),(264,15503777959),(269,70126147164342885991891080),(273,959382182505652377),(274,122060220833942),(275,139104060022941),(276,195720251220053),(277,3910993502291873857566),(281,1265609361892646937),(284,59489889650504704169129979344263888900),(285,15302295715),(286,24741763383304),(287,102266259734690),(292,881501563282706316697627066372),(293,1677885457),(298,71335183677961894102368397),(302,8744747577974843482260),(304,202315508604967),(306,1026940575633997924),(311,21475344401),(312,1139537711398584407),(316,2891817),(318,7047444454062500708488),(322,175926021578793),(325,119697677108564914904727598),(330,59378191638545),(335,105015240130704),(340,1892515),(344,436900843653111828),(346,495439944173821977),(349,3209972179398599802899),(353,12080930845),(354,13209309965288223408175),(355,1335320),(359,463924093772226582),(366,122610043576504),(367,9445872513899271258321),(375,139102650826905),(376,959366238378950809),(387,127004935749768),(389,1135011022027194523),(390,4612235516959112183828),(392,140752388055195),(393,972895731106496665),(394,233650919079944),(395,75566202618122521378521275),(396,851279847053607069),(398,1139514621251829917),(399,57732997103667068974366868),(404,3800484193329906098198),(410,53332488618032),(417,80273342496835),(419,262474421489161483201370275844),(421,26391030734868),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(433,11953940565911115702276),(437,116561924366468),(438,125358017388676),(439,28790497372),(452,972895731307806868),(453,126457663250566),(455,5756068766866458976280),(458,27918082140),(465,15053020595190753755202),(467,923326993851793540),(469,1071983720075411495),(470,932334193106534532),(472,21542740060),(473,986377388634980484),(474,119860593524899),(477,911161349156650691078725697564),(480,563005484462972945),(483,8560329674634894262425),(496,202317387915335),(497,202316515500080),(500,465523892166122145608117060006296082956310),(501,1387137825308483604),(502,139103322169534),(517,193520556744781),(521,176480810377236),(525,114912656941200),(526,15034097808),(527,16980222140),(539,981902380739747986),(545,940872212773703600151911235604),(547,23624130657),(548,9224389969681868800149),(559,9298113831801591341097),(562,12618126940854385426454),(566,562996686222671901),(577,123709488275606),(592,8560329682882238136470),(593,117661570228358),(594,1927609366165757972),(595,122608030015634),(596,707149264137011284),(597,1013430877135978650),(603,77380587539282836839481501),(604,20771337599837721755763337266649415684),(614,2150173130585465956269840052797468),(615,495449291633590320),(644,262472306053458110236139733022),(656,29319919527918515348176916),(679,15436906723),(681,940899719710127775770143662117),(685,1603350193599184932),(688,4807386692408058821700975837905028),(703,128108407316679),(706,162730472669201),(707,3984960646214528458837),(708,1153043564827492502),(712,8560329704874484269222),(719,68726255525973),(724,126457663250575),(725,169328750534692),(726,207994783005536658841307095046),(727,29964084215785844580670183920955633326053199593480),(730,193520556818511),(731,1878056575655387161),(736,307042076661112988414421516332),(741,9445872500154973249752),(742,138554371571884),(746,1648378493358686254),(751,131407076245678),(754,812186593374775202268337193009),(757,126451018555440),(758,1445715960773869616),(767,187475122028636),(788,6087641739647932071944),(790,1130504673687732372),(796,1873557925038669911),(799,76473007717346079250292900),(804,3984960646213588557860),(806,15385071001762416197637),(813,3800421121490753363990),(824,1751936540138848260),(825,139102650704025),(826,1769950938648330244),(827,21475172369),(828,1787965337157812228),(829,6247229765881803170348101124898822),(830,1823994134176776196),(831,1842008532686258180),(832,12581490159535329566772),(833,127557844762648),(834,26389956968468),(835,31133566489239492101455880),(836,1391681010508931092),(837,7248412720),(838,14499618272979467206722),(839,137454121820307),(841,9298190461721243885704),(842,4685773949105976281628531223175220),(843,99517144924293),(844,1531279404482338836),(845,12544240880417660805140),(846,118211795869846),(847,127558852591779),(848,33551491928950896100589612),(849,1134991228871409788),(852,16980304025),(854,3514649),(855,3547417),(856,8228216244057734021172),(857,12819202210),(858,3514653),(859,3547421),(860,3383583),(861,3547423),(862,3252517),(864,3350821),(866,3252519),(868,3350823),(869,15906668685),(871,5111721883152247919017177722159257),(872,163279154626568),(874,3547433),(875,1783483730447679532),(876,14942340130748496445506),(877,1819512527466643500),(878,58488181990143066257563435993804423212),(880,1004420928095289396),(882,1391671665398423588),(884,3547445),(885,3252549),(887,3910993502292075184158),(888,104466155503782),(889,127558852845743),(895,3547457),(896,80273342496875),(898,756685010740740136),(902,123324010841229073163264048),(903,3481929),(904,1481740908830965798),(906,1026900988382969956),(907,954843394345042004),(908,127557644517529),(909,1134987379439861884),(910,963850593599782998),(911,1035908187637710950),(913,1711436586065502237),(914,1135011021691650204),(916,13577267552997079326759),(918,1040435979876712617),(920,3449175),(923,8707908163811694452869),(924,1261055727171215367),(925,1540287703248683030),(926,684627416702812184),(931,53332152754207),(932,1008886589873487968),(934,810728206269186100),(936,563005485268828245),(937,3449189),(938,3481957),(941,9445872495206566863053),(943,3481959),(945,1035946675980648595),(948,657604719426961424),(953,3481969),(954,7969822190145161576581),(957,4501446951832146821140),(958,1126024166355148978),(959,940903648830014760769889140861),(960,8449437547608159715461),(961,1878056574514536489),(962,6247244621162274576897000062631940),(964,176478126571600),(965,6247244621162274576897001472032774),(970,68915560935102388437680265),(974,1531279404348096532),(975,68726255165481),(978,9335065929974743187652),(979,887298197302730884),(988,123314344747336099095494722),(989,563005485268844629),(992,8486430124843791220886),(993,562996686222655517),(1000,1393944955634461165888940487110925186152833028),(1003,12545173129390964776980),(1008,1044962122311188649),(1015,1531292599561445461),(1017,968375086901174407),(1022,80273342496798),(1028,180333263233032),(1029,1153060608264356014),(1031,46733740654612),(1033,8389361709),(1035,15571026089),(1036,563005485268787285),(1038,1153048513099751631),(1039,15385724071540362485828),(1041,13134545706772720951337),(1043,122414069709916001290829830),(1045,83572547723273),(1047,1873552976028237894),(1048,4381527900321333847748344156405892),(1050,1603336999258464292),(1052,169335864074260),(1053,139104194666711),(1054,64080337249461892902092932),(1057,140754468700333),(1064,1477224662806372377),(1067,9445872513899271258316),(1074,262472608100405034161413668908),(1077,77380587534781988810170516),(1079,1026919682966593668),(1081,187470289600532),(1083,828760199515095190),(1085,7859069664260307075112),(1086,1153060605177274530),(1087,77380476863324196186013902),(1088,202318528946193),(1090,1035926876180766772),(1096,4058770141607283441705),(1102,202317387923497),(1107,123323420671528301392281666),(1111,15089828501747556081668),(1114,208915598770235),(1117,21475344429),(1118,1540287703718486098),(1119,12618036870511105556559),(1120,180326417088520),(1121,194065480204308),(1122,3579091739243838603272),(1123,104465954152598),(1124,1540282755446382614),(1125,14021056788618216644685),(1126,139103657509038),(1127,3416421),(1128,125906229338245),(1129,76169374120719644240347284),(1130,3468379737509561810964),(1131,3468379737509561810952),(1132,1715930838569099349),(1133,12618009843414641926169),(1134,1387155418434150425),(1135,972895731106570438),(1136,3383639),(1137,104464947290247),(1138,3416445),(1139,3121505),(1140,37783433354953239219109968),(1141,68726255525917),(1142,7564052382712138514580),(1143,1071984270166614182),(1144,140753462083795),(1145,66498963579883003948712076),(1146,2810137),(1147,13209345994085242626116),(1148,1044928033289609351),(1149,9297861642867715055701),(1150,77380587570808037050065044),(1152,1531274456680013844),(1153,1771072099553237975048),(1154,4612235518062315143248),(1155,1387137825643929625),(1156,1387154318519672857),(1157,16980476124),(1158,1062970470419103796),(1159,1612349146651205702),(1160,123707138146328),(1161,3121473),(1162,9298203974172413362340),(1163,495455339148984400),(1164,1544781406935744532),(1165,16980443352),(1166,3121461),(1167,1932092070978330644),(1168,3416405),(1169,30528956037008634526974032),(1170,17181745321),(1171,3514721),(1172,2892097),(1173,2751668244),(1174,176475173437476),(1175,1139537163924709544),(1176,12544240880417660805145),(1177,3449173),(1178,101715093651496),(1179,9445872513899338244253),(1180,1013429226996031622),(1181,9298226492169678004396),(1182,139103322210492),(1183,140752857792681),(1184,68914343085157418468565074),(1185,689132662241525788),(1186,911230263721344474257608540208),(1187,6198795141428650868776),(1188,3023207),(1189,226505905651792),(1190,262470492037476332793191841836),(1191,828760199313670279),(1192,846777897163399315),(1193,959370087072440467),(1194,1657393389731881008),(1195,1044931881915850887),(1196,228704928890960),(1197,104465953898643),(1198,842267699459670166),(1199,1139500321626857493),(1200,1139529467276009619),(1201,4612235505416387600413),(1202,23689936944),(1203,3416373),(1204,154484940881940),(1205,32039670540121858879045636),(1206,25692699239112873404039188),(1207,2924885),(1208,3726683702385613021204),(1209,187473242849360),(1210,1071984270166769833),(1211,1139511872942481541),(1212,855785096015585430),(1213,131403989008559),(1214,1153060606586691772),(1215,3579082728199984545812),(1216,3514709),(1217,16980443320),(1218,124807321944214),(1219,1044936279962443912),(1220,3383655),(1221,2941285),(1222,116010826121366),(1223,1035949974516048078),(1224,1878047778421514260),(1225,1008908031625003048),(1226,2150158270771006118239079124811820),(1227,10478313637148706897932),(1228,12349366422),(1229,17181769909),(1230,3121509),(1231,55528894308372),(1232,229256563826780),(1233,2621481),(1234,139104060448988),(1235,139103322153144),(1236,12415565848),(1237,636366470119990467754036609156),(1238,2793801),(1239,127557778972856),(1240,828761849185280148),(1241,15571001497),(1242,34086538362900),(1243,1860043276791988246),(1244,2621457),(1245,7969822186296669437973),(1246,65288783381671362859958405),(1247,262470492037476332793191866412),(1248,3579060207449779937300),(1249,26391030841380),(1250,2751774756),(1251,107606942218116409841975316),(1252,15571026101),(1253,463924093771833366),(1254,216195324652494868),(1255,2809897),(1256,972894631594852445),(1257,3449161),(1258,684600476050317336),(1259,180333128056902),(1260,436900846270709768),(1261,436900846270726152),(1262,1333091880732508185),(1263,140754468847838),(1264,250089580634885928402423152660),(1265,17181638837),(1266,65288783368158364619120776),(1267,2150190453584585897409895756611588),(1268,9298203974172413624516),(1269,76171071437359852419358856),(1270,1139514621721690274),(1271,3449129),(1272,1008859098927800343),(1273,959382182504931349),(1274,235851754487888),(1275,576949881743031782161312530582),(1276,1914097468846153764),(1277,229256563998812),(1278,194072191909980),(1279,563017030140919888),(1280,76170886956420413016080517),(1281,11990861078954968186946),(1282,14021128846213328445476),(1283,101167217803412),(1284,125355601207437),(1285,837766848812695697),(1286,1540287703248216083),(1287,563005484933226578),(1288,1612349146651058246),(1289,137454121795771),(1290,3121495),(1291,3394583760612538630164),(1292,22542538711060),(1293,15503532182),(1294,8438054391725280229465048438145065),(1295,981897982156111924),(1296,3579091739247999860806),(1297,15571026073),(1298,12544222866021097578525),(1300,762603103169222970812420751366),(1301,23623114846),(1302,563009333559525456),(1303,2891838),(1304,53332622934078),(1305,34088417640468),(1306,23623114844),(1307,563017030140936284),(1308,140753059373269),(1309,21475344425),(1310,138000387637410),(1311,68727664902206),(1312,68727664902192),(1313,162730472685576),(1314,436887649513685000),(1315,3440688),(1316,1134986279256465449),(1317,208915598884909),(1318,3579060210201847570461),(1319,3514697),(1320,15571099863),(1321,14647097636781151133702),(1322,1261037034399662085),(1323,562996686088282132),(1324,122407650373614628820762655),(1325,1477224662940590105),(1326,972895731105652807),(1327,193520556818449),(1328,1531279404817883218),(1329,810733700538114069),(1330,3121493),(1331,2150175607069896720337864199553028),(1332,14021056788618216644628),(1333,563000536660877332),(1334,12544348967910376710164),(1335,153934379556884),(1336,1603350193733673028),(1337,1477219165248233497),(1338,1026919676791791668),(1339,563000536660877337),(1340,16980385945),(1341,103366442524836),(1342,436887650922995737),(1343,32039855025580842439712786),(1344,1031425481885720733),(1345,12148048020),(1346,8117540287062857785477),(1347,15571017881),(1348,1139537164663242958),(1349,37782953658532082238308398),(1350,1044961022798503973),(1351,127557644394649),(1352,140751918506168),(1353,54407860551667615931891737),(1354,180326417088580),(1355,563003285439946777),(1356,3449113),(1357,436895897662758932),(1358,4612235508165166907412),(1359,37783433354950489835978772),(1360,14021128846213328445508),(1361,14610298737421724516418),(1362,3800466176179530096665),(1363,208915598639187),(1364,1878069770264944708),(1365,180324470693905),(1366,486442092244631600),(1367,436899746759098376),(1368,53332488536072),(1369,1477234008655208465),(1370,436899746759098436),(1371,454916894853079110),(1372,53332488536132),(1373,141302546006116),(1374,231452566929476),(1375,8449599696438547423365),(1376,238710573137821704),(1377,3984951637365066612804),(1378,12987534703588656513111),(1379,2924841),(1380,846777897163571333),(1381,756695457309204614),(1382,1153060608130384091),(1383,2951794317512816099336),(1384,436887649513578516),(1385,7268454064788658061332),(1386,9335047913926496157736),(1387,1481731012152557588),(1388,12617949348),(1389,28186230832),(1390,92368640614409),(1391,154487894016080),(1392,3579082725447514095624),(1393,12752167062),(1394,9335097462319832473764),(1395,841869352861222924863956205588),(1396,3394583752915957219336),(1397,3579082729299630088217),(1399,454900949316927529),(1400,8264843990133075779605),(1401,3481897),(1402,1771072098453726330888),(1403,1134975281656963095),(1404,1265559329550417942),(1405,127557845819545),(1406,4612140935871191367748),(1407,445687734062264818577738989593),(1408,810701265616691252),(1409,15975263202941212065817),(1410,12544348967910376710169),(1411,2621631),(1412,279249566853939220),(1413,153941627314198),(1414,8302007727799953236116),(1415,140754468847806),(1416,193522435891285),(1417,126457864577158),(1418,124827789418116226006450201),(1419,8560320698775009263749),(1421,4612140935872332218436),(1422,238718269719232532),(1423,62870636653085369849487502),(1424,127558718431395),(1425,1878069770264682516),(1426,1589839394112970772),(1427,1134975282328625239),(1428,7969952787935406104593),(1429,3579091736498750930966),(1430,360326454774513672),(1431,8449599696438547349637),(1433,140752589611192),(1434,180324604780561),(1435,12544348966810663755796),(1436,2150128559605231334346751075393563),(1437,860291444757594268),(1438,140752589594808),(1439,127008962560166),(1440,117657945956485),(1441,15100879001),(1442,8302007728900404797638),(1443,12617949317),(1444,1013430327178879174),(1445,69521167678161807784345734),(1446,563005485268770898),(1447,954810955395702807),(1448,128106796458149),(1449,162738928427033),(1450,1062975421307985957),(1451,2150175606465360032561456377667590),(1452,33249260460539738727956502),(1453,8781695141208057651351),(1454,109413756452999),(1455,42540407589477549259031706479166587036),(1456,3984951637364395507720),(1457,66497856833789775383339156),(1458,1860043277261791270),(1459,1139528367697461300),(1460,23019135068),(1461,1071984270167023791),(1462,1612349146651181143),(1463,563005484463439892),(1464,3800443658184345960468),(1465,65288783476258500376731781),(1466,1612356293946564678),(1467,15101001881),(1468,3984951637365872042066),(1469,17181761705),(1470,8560320698774942154901),(1471,1076413643430166576),(1472,127008962781400),(1473,208915598884965),(1474,1612356293946564646),(1475,131407076188334),(1476,9482671416006201909398),(1477,101167015452695),(1478,127008962707640),(1479,1040435979876712623),(1480,1035945576267300947),(1481,950360688592978068),(1482,1022420481855627428),(1483,1477288985041903641),(1484,1153060608868475070),(1485,76473819383094722090934476),(1486,1013428677844189334),(1487,140754468593854),(1488,1040432680938946695),(1489,54500497985454437489163651991176626182),(1490,101167217893526),(1491,1013428677844287638),(1492,29058646064),(1493,1261054628464893974),(1494,828761848782536854),(1495,1612345298226176038),(1496,97318457376933),(1497,1878060425154437188),(1498,4612240021110173220910),(1499,9335097462319832539309),(1500,83572548050968),(1501,1261055726097432583),(1502,7969952822021810364549),(1503,3468379728163712974868),(1504,563005484933038128),(1505,633901773269419509667948331221),(1506,1135032458745126981),(1507,563017030140936221),(1508,7859263343234412232836),(1509,77380587534779240031101138),(1510,1612349146651205719),(1512,972895731105456151),(1513,15101264053),(1514,544749234551770163685759361172),(1515,15385147566807594008612),(1516,12544240884268098887705),(1517,180326417072136),(1518,3579051200253008257049),(1519,68726725288028),(1520,3579051193653321211912),(1521,26389956952072),(1522,1603340847884836949),(1523,968382781602914387),(1524,8781690636507039613100),(1525,202326179414064),(1526,15053020599039849799746),(1527,64079746868077093224218708),(1528,1261030437598470149),(1529,1585320401255964703),(1530,3547177),(1532,131398149832752),(1533,37782510914158511343714324),(1534,1261054626988498963),(1535,3547184),(1536,6510329897),(1537,1612345298024325127),(1538,8117540287063797440669),(1539,139103389237426),(1540,28724158512),(1541,8117540287063797440645),(1542,810740847498403892),(1543,1914085373479559176),(1544,12101519022650443505689),(1545,119996218156275477900419097),(1547,1324083581899038729),(1548,153934379556886),(1549,16980287641),(1550,140751918243993),(1551,1878069770869022805),(1552,208915598762076),(1553,208915598639163),(1554,972894631594852373),(1555,1013431426018943123),(1556,195720251220004),(1557,896269658335346696),(1558,1261054627659587589),(1559,1603340847884836932),(1560,1153060609605869661),(1561,1477234009393643528),(1562,108312969494662),(1564,495455339148968016),(1565,21475319839),(1566,1711543788650594349),(1568,76170185763930494244798588),(1569,4361203391989789400602839052197981),(1570,122113314174698170251288607),(1571,9335034403677772824780),(1572,623989487689483388551901184148),(1573,194066553970710),(1574,1819512527466668073),(1575,981902380337037398),(1576,544759509646401568347849367685),(1577,233653603672112),(1578,170158797658472577358491870530887147896836),(1579,360326454774497288),(1580,1950105370647273477),(1581,15571099832),(1582,360325355262885896),(1583,1477236207812550661),(1584,563005485335937092),(1585,999917878961037335),(1586,8412688192243149996164),(1587,1139536062198382754),(1588,70126147164368727669645445),(1589,1026940575633998021),(1590,68916815471344631917691028),(1591,30528513261094473547677716),(1592,120960709206164),(1593,774712055513161878),(1594,53332622934064),(1595,16980476092),(1596,12147040281),(1597,860279341270245384),(1598,122602056564784),(1599,15976758422209103831069),(1600,117110136406149),(1601,1657393389127729200),(1602,123159329734855),(1603,1585335794821480533),(1604,1585335794821480477),(1605,21476401169),(1607,633901773896604306773737439446),(1608,3579091732646768836616),(1609,959366236432547868),(1610,1950106469487812616),(1611,123323420585954960334340162),(1612,1540282755445891091),(1613,8449568153646822473861),(1614,584377824763664348869828092066),(1615,3579091739247865643028),(1616,131407076245695),(1618,235851754487900),(1619,1544782503024467976),(1620,999917878962077831),(1621,12544348973408069525524),(1622,64382089111547529435299997),(1623,139103792013525),(1624,1585447395251576900),(1625,12544348966810663755801),(1627,7859141737249454194841),(1632,1585320400517718047),(1633,25569353825),(1634,120411020517574),(1635,193520556802065),(1636,130857454854370),(1637,131407076188294),(1638,131407277514886),(1639,14966907031),(1641,140751918268569),(1642,139103322169528),(1644,15101264056),(1645,153933305774097),(1647,9445872502354197782676),(1648,633901773896644844117984641221),(1649,1711563579859968068),(1650,3800466180030908203016),(1651,7969822200040766210183),(1652,563003285842878486),(1653,1157547712130105494),(1654,1153058958460002455),(1655,981901280825409620),(1656,999917878962176153),(1657,563003286044246099),(1658,138001461330070),(1660,7969961814927749488775),(1661,3579082729299630088214),(1662,59380138213393),(1663,69521204589670402033369222),(1664,1603336999258398788),(1665,196819494387791),(1666,34086538362897),(1667,495449291499372592),(1668,3726679202636424151060),(1669,1049447026616762533),(1670,4612172463818771496996),(1671,7969822190145161560199),(1672,4612122919274464075798),(1674,8412674663849263308932),(1675,68915560935102388437680260),(1676,6198813158030546354216),(1677,1071984270166999137),(1678,1585320400987488287),(1679,129757876101316),(1680,972895731307823254),(1681,7859128219301800099880),(1682,127008962560135),(1683,195719848419405),(1684,8486358059002610696360),(1685,130857387728993),(1686,140752992379064),(1687,56826646987983072070380302455355416580),(1688,33249260510085932839911446),(1689,10330568516986596392967),(1690,9445732866023583219874),(1691,3800484189481279455252),(1692,180324470562833),(1693,42540427881791579919349884147113296024),(1694,11363433067675876753413),(1695,1648378493358686247),(1696,8449437547608159789189),(1697,972895731307823239),(1698,1603340847884836900),(1699,8389402701),(1700,1126026915805282482),(1701,762603104460553606615871422470),(1702,990910679573217413),(1703,4612122918174482628676),(1704,76170886956420412948971652),(1705,1878056573507805204),(1706,3022896),(1707,1531292599292960835),(1708,127008961519655),(1709,12544222866020157857817),(1710,1157556511042060466),(1711,16980492510),(1713,7969880750134456926341),(1714,3579082729299831414806),(1715,1067452079008948356),(1716,196266382622740),(1717,15504023759),(1718,972895731106570390),(1719,999917878961578119),(1720,3210102802479491235860),(1721,16980361406),(1722,972894631594926228),(1723,6198808653876867432469),(1724,68726255525980),(1725,1040450275608510671),(1726,1261055726500126728),(1727,22884917340),(1728,1612420065151172678),(1729,2924865),(1730,140752992379096),(1731,8302007727800557535380),(1732,15571099864),(1733,806241651421102225),(1734,999917878962176135),(1735,8191327264457945718919),(1736,122060220833927),(1737,70126147164364328817426564),(1738,972895731106242695),(1739,3579091732649788907545),(1740,140753059455189),(1741,71637304344289428509073540),(1742,193520556818509),(1743,574461608994011161171470721160),(1744,71335183677961894102401192),(1745,153933305790481),(1746,1153058958997176526),(1747,1139528917520195737),(1748,1130525566757953671),(1749,990910679572709523),(1750,1008928926910300366),(1751,1040457421158686884),(1752,140751515803838),(1753,9445872502354197782716),(1754,2150175605558518084890695901233196),(1755,24696963089),(1756,999919528296767623),(1757,108209708004950944006864902),(1758,127008090030249),(1759,2695489),(1760,16980312248),(1761,15369699497),(1762,202317522141225),(1763,463924094242054211),(1764,140751784050841),(1766,13209409048328652177495),(1767,990910129816969369),(1768,1062977070777794597),(1769,1585320401323089951),(1770,69521425955105635693084806),(1771,999919528296767638),(1772,101166211055763),(1773,70126147096801536703266948),(1774,127008962560169),(1776,117110136406173),(1777,9445746363622755115089),(1778,38484584857617),(1779,126035018141776923609833493),(1780,119311306506264),(1781,126457663250599),(1782,30527332516336523653840904),(1783,1878069770600489028),(1784,981897982155882520),(1785,1153060608801079458),(1786,77380587633858430155210914),(1787,54405240965387612492038166),(1788,6789217068525815013509),(1789,16040902799),(1790,138551150149807),(1791,7342632901535245418628),(1792,119302783664152),(1793,454892702174224404),(1794,32039855016569794759639046),(1795,15503917225),(1796,8781695141205238923414),(1797,130857387729065),(1798,8412679160296561352741),(1799,1134986279256858705),(1800,2150158272886700134584118252052486),(1801,103915929854108),(1802,202317522280496),(1803,1008926177124515936),(1804,3992298914429289661154767546009636073489088516),(1805,1477234009930588228),(1806,122060287959187),(1807,7822122094977765023765),(1808,954848886466486293),(1809,562997787881807901),(1810,125906699329705),(1811,119687567288493311217205314),(1812,855778498543108246),(1813,1035947775090065607),(1814,1126030763625906338),(1815,9335083949870810767524),(1816,1040455773099204759),(1817,10920927384338698674184),(1818,10330559516384411435016),(1819,1878047778421514265),(1820,70126220694607953212260484),(1821,446468079719961639672241948649216935002116),(1822,1612349146651090995),(1823,1616848897383784530),(1824,3800484193329906098217),(1825,1477237308465479748),(1826,940872212810579066202964213789),(1827,1333156202632519688),(1828,15385134050510213890067),(1829,8296352310013454361379438493581316),(1830,8191327264456402321558),(1831,8376890211578125284713651559776260),(1832,3468379745757778141209),(1834,13134545706773861802025),(1835,756652568838610967),(1837,59378997116976),(1838,1711436585126027349),(1839,117661570228375),(1840,1333091880732491801),(1841,64381941429492603098791988),(1842,202317387923473),(1843,7859159753297432559769),(1844,25502392427),(1845,262470492037476332793191866414),(1846,810695765172363287),(1847,10330987377042521268232),(1848,1387164214124453908),(1849,8264956580677139873888),(1850,1441321209106374676),(1851,815244451555491975),(1852,1031444175731146949),(1853,12987318529156604100660),(1854,1044962122311188615),(1856,1135008823070654488),(1857,119688268305299409180672066),(1858,1783483730783207455),(1859,122414069709913802066247684),(1860,1135030259721953367),(1862,896320791800758407),(1863,626467786025566774630070681732),(1864,1076464776895651990),(1865,1135026966690889852),(1866,1035947774888738918),(1867,51682885181447),(1868,17181638825),(1869,202317522370601),(1870,233653603762224),(1871,981897982156013608),(1872,108209708004949294739423255),(1873,59243416400319521383055493),(1874,169333045501988),(1875,8264952076524132671509),(1876,14020912673430140526628),(1877,22541666271240),(1878,1540278906819698695),(1879,1603338098971279396),(1880,810733705034899477),(1881,8412399899736201928725),(1882,8412526029114077519893),(1883,851279296895164548),(1884,586850077585052796939236704402),(1886,1153060607727730850),(1887,1139534415682355357),(1888,1261055726500126740),(1889,53332152754201),(1890,8264848494286016135264),(1891,10330568523584068886553),(1892,9335047913926496256052),(1893,981897982155915292),(1894,9335092931777203462169),(1895,1134990677303287831),(1896,702609372504858647),(1897,101167217688724),(1898,101167217672215),(1899,71335183677961894102442152),(1900,127004935659667),(1901,11275468849),(1902,1657381293090275375),(1903,1040457423172173988),(1904,619027450555899340452879679642),(1905,15089819494548301324294),(1906,10330933333846187515924),(1907,15975637020401310310420),(1908,2535563671855448907461402336337926),(1909,17181638809),(1911,9445872503451293073565),(1913,8265100695865148883040),(1914,4612140935870520262664),(1915,3726481016211514793992),(1916,77380587543769944799215772),(1917,127008089907353),(1918,756658070088245288),(1920,105016045478050),(1922,62870489056614781230874760),(1923,1771072098453726330897),(1924,3579091732647842619412),(1925,116011228922022),(1926,9445872500154771898583),(1927,1540353673946251286),(1928,140751783927961),(1929,633901773896604304574244364498),(1931,131406673617100),(1932,77380587498748243787415740),(1933,13209409119247152169047),(1934,6641530511650326749316),(1935,9445746394416664928416),(1936,17181614233),(1937,1333149062249390116),(1938,77380587534781988810170577),(1939,262470492037476332793191866409),(1940,7674566190327676338225),(1941,12987264485961411256360),(1942,1612345298226176079),(1943,1463706163987136516),(1945,123323420585954960468361245),(1946,4462664967282427803512542579458180),(1947,99143871148965503710101574),(1948,15089733919008555704326),(1949,1589821251701121029),(1950,9334863232799689334808),(1951,8560320698775747829966),(1952,12101528030948404568089),(1953,10330987377042521399321),(1954,381132868066176022943822649301671394615304),(1955,10330933367934202216473),(1956,64381978300462753186365464),(1958,515036255277630428717780181132),(1959,2089330854743741493598214468993049),(1962,1076413643564384304),(1963,968382232652865668),(1964,623989487615682896509439017108),(1965,972894631259168916),(1966,1843353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15142b583cd0769 0x340ce883d0352 0x1e2a0dac1b5035e 0x1a9c0dc81e512ce) (w 0x336c78389cd009a 0x139c0da87691bca 0x23414982c30fb2 0x8ec2cd8705053a)) (q (w 0x206c11a822f0e9a 0xaa438f8133106e 0x185c78682c712be 0x208405b871d0912) (w 0x4c00b800d0366 0x6c09088290cde 0x2dc38e848913c6 0x6c33781b31042))) (q (q (w 0x20a4009800d002e 0x10ec31d40138242 0x48624484788037 0x4820d9c4b50c6d) (w 0xd441a781b58a22 0x19a451c422f8026 0x3b2c7778da4846b 0x12b425f84f90c8a)) (q (w 0x385c2068a350a4e 0xecc1d383ad045e 0x249c31280130cd2 0x11f211dc33b0dfa) (w 0x19a42428a9105aa 0xd4c11d87170c1a 0x18940098351069e 0x278c15389aa8477)))) (q (q (q (w 0x27a42cd87048553 0x307c19f82650526 0x28d43a587410dfe 0xeb41a984850e2e) (w 0xd3462183b3074e 0xd3c154871b0026 0x8ec1178e1706a2 0x4c1d383b3075a)) (q (w 0x1cf454b87168587 0x1c5a163c48b090a 0x1cf425e89b5184a 0x13e4087812b0a46) (w 0x249c163847908fa 0xb0c3a6833b0dfa 0x385c1a8834f069a 0xeb411d871b045e))) (q (q (w 0x8ee00983a70766 0x301a161cbf3192d 0x2ff474343b5854e 0xcbc19886af0db6) (w 0x1ff43a58f3b1026 0x1c5c087873d146a 0x1c042428ae30916 0x310c11d832d0686)) (q (w 0xd4c1a883b50e36 0xeb41178e17069a 0xaa400983b3074e 0xaa60098351069e) (w 0xadc31d85b3038d 0x1abc37488e50042 0x1d2c3a085f70d7a 0x148c51b8e850526))))) (q (q (q (q (w 0x1c044e8881318ea 0x1c5c0098351069a 0x4ac3fe873d152e 0x11e423e84f9021e) (w 0x8bc70b8351069e 0x4c1d983a7075a 0xb1c154874d0476 0xe9c1d6822f1c2e)) (q (w 0xaa43a680130766 0xb1c6b9871a858f 0x3702234c23b065a 0x11a4237860d05aa) (w 0x1894009835106a6 0x2332234c2c70e36 0x1c1417b8a1b12f2 0x1c5c20680db1e12))) (q (q (w 0x120423e84f9090a 0x385c1a8834f08d2 0xecc1d383ad045e 0x1d3411d832d0026) (w 0x8be163871b0552 0x1c6a11dc48b1dd5 0x1cf2154c2c70d52 0x38e2117c2a9045e)) (q (w 0x131c46542a98b32 0xd441a78312858f 0x32c06c867c8627 0x152e242845088d3) (w 0x11322afc0771c69 0x27e4393462789c2 0x3a92371c43f153e 0x114a3b2ca4b0382)))) (q (q (q (w 0x1e2e25684c51926 0x38623ecc0130551 0x336240dc8e11312 0x166c4f44821891a) (w 0x26843498264905b 0x28d4557874100c6 0x301c38d878b081a 0x1f6438f837706a6)) (q (w 0xacc380801f0e2e 0x8bc627834d06a2 0x4c1d983a7075a 0x208470b4693854e) (w 0xbf400f87170d26 0xeb41178c4f0e02 0xacc00983b3074e 0x20ce2468bd28d27))) (q (q (w 0x8dc4bd8be903bd 0x324c6f08cad1362 0x20de15382f31d96 0x13d451a820108a5) (w 0x1c6c0b9862f0f16 0xd3c1a98837076a 0x1cf4349870500ee 0x385c1a683510446)) (q (w 0xecc1d383ad1066 0x1e2c51a42018026 0x1c3c49787450e36 0x80438f83770736) (w 0x1dc4198e17081a 0xd441a682230e7a 0xe9c1d6822f189e 0x1a4c38280130766)))))) (q (q (q (q (q (w 0x5b428087fc8403 0x313c2118223897a 0xecc1d383ad045e 0x167462d43b58026) (w 0x20de0988bac8f17 0x20dc540810b1361 0xed470b878b16ee 0x1c6c38b86930e3e)) (q (w 0xecc1178201188e 0xa9c17983ad074e 0x8cc760410b8026 0x26c406287fd0262) (w 0x1c145bb873d106e 0xeb41178c4f0d26 0xbcc00983b3074e 0x347c13243b5854e))) (q (q (w 0x77a3c5c5b10b66 0x173c54189b11a56 0x103454f8905018a 0x77e15382f3097a) (w 0x1e2c0ef83b51c2d 0xa9c306861f0216 0x1a4c1a8834d06a6 0x1c6c62787170846)) (q (w 0xecc1178201188e 0x42e00983ad074e 0x1a0efc0070e09 0xeb41178c4f0e02) (w 0x80600983b3074e 0xed60ee85cd0ad5 0x15ac349c25316c5 0x124c775478b84ba)))) (q (q (q (w 0x1da40ce878a907b 0x36c53b8de5095a 0xd341a9873d021a 0x388c76583770872) (w 0x313c05b871b0e9a 0xeb41d983a7045e 0x9941da8f5d0026 0x385c10087050f3e)) (q (w 0x42c3a6834d06a6 0x8bc62780b70e36 0x4c1d983a7075a 0x2dc111871a8403) (w 0xeb41178c4f0846 0x80400983b3074e 0x88e2a48afc8403 0xed62068c1f105d))) (q (q (w 0x1da646788e51541 0x1e7c0ef478b86b6 0x313c05b871b0e02 0xecc1d383ad045e) (w 0x77e085874d0026 0x77c132859513d1 0xd341a982010e3e 0xeb41178c4f016e)) (q (w 0x77e00983b3074e 0x5aa100c9cf0e75 0x45c3fe416b936e 0x114425484f48ffb) (w 0x37c42488b43089a 0x1f6438f816b0ffa 0x8bc62783510686 0x20b438a83b3075a))))) (q (q (q (q (w 0xe9c0ef87170c5e 0x1d341a98013069a 0x1664547416b8216 0x12b40b644a984e2) (w 0x369449f84f910ae 0x269c70b86250cd2 0x77c38b84a90e3e 0xeb41178c4f0216)) (q (w 0xbdc00983b3074e 0x1e920b5c16b0e36 0x20c23d2ce17091a 0x1f662468b430c4e) (w 0x274c71d80671035 0x1e342e884590e7a 0x241447480f90f0e 0x114425684f50c66))) (q (q (w 0xd341a18701089a 0x17d40ef871706a2 0xd7c1ac84290856 0xddc70b840d1586) (w 0xe9c1d6822f189e 0x1c6c2d980130766 0x19c56747fd8bf2 0x10ac71386791037)) (q (w 0x17e4561835f06b2 0x10341bb85b301ca 0x17e422c8f4e905f 0x19c2568aae88b3) (w 0xe8c062867f08a6 0x1cf422c82cf105e 0xd641af87fd0922 0x7f41a187011586)))) (q (q (q (w 0x16cc214842b0bf2 0x10341178c4f06ee 0x20b438a87d91c2e 0x1c5c0b5871b06a6) (w 0xd341a8810b03be 0x4c1d983a7075a 0xb3c154871e859f 0x116407242a98026)) (q (w 0x3c446d2873d09f2 0xd0c20686250cd2 0x12a438f816b03fa 0x42c0ef87170552) (w 0xe9c1d6822f189e 0xaa43d280130766 0xe9c1d6834d0766 0x77c38b801306a2))) (q (q (w 0x11447ae810882d7 0x1c5c24686270216 0x4c1a6835103be 0xb3e24886ce8553) (w 0x18bc1678ec30e79 0xaa470b8351069a 0x5ac382822f189e 0xeb41d381df0e2e)) (q (w 0x21fa167c0130766 0x18943348e8f0b2a 0xaa4167871b02a6 0x42c0ef871702d6) (w 0x8bc627834d06a6 0x4c1d983a7075a 0x5ae2478b0c8217 0x11820efc50b1b19))))))) (q (q (q (q (q (q (w 0x16b40a042a98bea 0x18ac3be42cf827e 0x10f44d68e428687 0x19ac2e543518846) (w 0x17d42f98b7886a7 0x3ec38e43a78c66 0x49c73b43ad81d6 0x48c093871c8767)) (q (w 0x1fc042871c8953 0x18ec48989a28b5b 0x35d45a884508b97 0x1b3e4728ea88c4f) (w 0x1c063a587410dd2 0xaf42fb85fd1539 0x259c36746898d12 0x123466f886a8d9f))) (q (q (w 0xf4c67086168e2b 0x113c22a88fd0c06 0x2bec10a815e8e2f 0x8e210ac2fb0916) (w 0x23844c48a4f18be 0xddc2a4874f0eae 0x1b40338e4e8473 0x1b46368820c85f7)) (q (w 0x1b4238fc4c10a51 0x268a39ec29300ee 0x16543b1477d8dee 0x1f6601e8a848f4b) (w 0x1e2620787890ced 0x1ff627f84011655 0xadc417c5f71705 0x1d643aa86e90f1e)))) (q (q (q (w 0x152a15bc5b31a8a 0xe42a54831885a 0x1d5a01cc42d007a 0x1374715454b93ea) (w 0x21ae29f854309a2 0xfee1fb83fb08fd 0x21fe0338049027d 0x18ea465c3811689)) (q (w 0xc2c0c448e98b76 0xee41b1430b8302 0x142e2858dd691fb 0x2bea47fc54d1dbd) (w 0x20bc15e49058916 0x1d643aa86e90f1e 0x113a489c5b31a8a 0x3e40b5492f89b2))) (q (q (w 0xbe4248815c82d7 0x1d2c63f874092bf 0x3543568a6e92f3 0x26ae12182be9343) (w 0x26b66e08cd91151 0x2f224dbc35515dd 0x343c0b1844f0066 0x273e0cd84e102d6)) (q (w 0x2e724e8c2f70009 0x198c32f82d90b02 0xb6433249f58a22 0x36a45d381b5199a) (w 0x19b44fa89f98c06 0x27d600285110912 0x1444244866d13f1 0xfec2ef49f9800a))))) (q (q (q (q (w 0x197c513c33705b2 0x144fa89f90cc6 0x294428884890cda 0x1b5c742828493f3) (w 0x239461d8c3d1826 0x1d2c3a086ff0d5e 0x215427c8c870ff2 0x2532142c4bd10c6)) (q (w 0x101c20086d9188a 0x308c61e852917e6 0x1abc47286fd0e96 0x2a1625e86a70d5a) (w 0x1bfc61e8e85067d 0x313420685290e96 0x2a7625e88e51846 0x19fc54e87410585))) (q (q (w 0x30b460c81150cfa 0x12f45428c1317fa 0x2a1608b8d648587 0x2a761d283af09e9) (w 0x126c1f883cb143d 0x2a7e625852687e3 0x12b42628943089d 0xd946c34aa18872)) (q (w 0x105c20a8a1e959f 0xa06140809e95db 0x207257ec5b30b95 0x7c42c481d8cda) (w 0x2c6600f883e961b 0x2cae09481250e99 0x2cc613884911b09 0x39e450f84e90899)))) (q (q (q (w 0x19a46b98b9f0a2a 0x2d0e216848510ce 0x11f453ec37114f9 0x1efc4fc82d910ba) (w 0x2d0c17c832d107e 0x28e421684850b36 0x2d0e43386691522 0xb64306857f08f9)) (q (w 0x2a4451c862505a2 0x10b424288670cd2 0x13a4789457f9686 0x35cc5cf8515143e) (w 0x12142168b430afe 0x15fe43386690c4a 0x15fc42d8e9902a5 0x38a251cc8670cd2))) (q (q (w 0x22142a48d31021e 0x12440a9827110c2 0x173c76488431472 0x35cc5878b9f09f2) (w 0x216c4338669102a 0x1aca51cc85f0afe 0x2d1640a8b439086 0x1d8257fc4f915fd)) (q (w 0x357c2e78bcd06de 0x22145a284ad15fe 0x21743df827110c2 0x216c334848d0922) (w 0x28e442f88670afe 0x301c2108aea86df 0xbe41688ecd0a9e 0x21743fc88671352)))))) (q (q (q (q (q (w 0x15fc42d84ad09be 0x219c1b78dc11472 0x19a440a8a391686 0x1404518436f90ce) (w 0x21745cf832d0ff2 0x19a425684df1d92 0x1fe408b80e48ec3 0x13e450f850d10ba)) (q (w 0x170c3598d73173e 0x1efc3b0890d1086 0xdbc59888611e42 0x19a440a857f10b6) (w 0x2e7c358436f90ce 0x170c2e286b31ae6 0x3be22bfc669102a 0x287c1e884ef1a3e))) (q (q (w 0x19a46b98b9f0a2a 0x31f22bfc57f18ee 0xf4468f8da50526 0xa4c68346b1874a) (w 0x1d86492883f081a 0x13cc2e785151abd 0xcb441f86b10ec2 0x19a4312857f124a)) (q (w 0x5cc256851b16ce 0x15fe433836f121a 0x287c28b85dd1abd 0x1f7449b831d09b6) (w 0x20544868c770afe 0xdbc5b386690c4a 0x12b461c457f90ce 0x10343348815096e)))) (q (q (q (w 0x12746a48ca0896f 0x12dc6fa84f3075e 0x173c13f823f061e 0x17143708d731abe) (w 0x189440a85b10b86 0xdbc5b3851b0cd2 0x2172187c57f10ce 0xdbc5b3830f13f2)) (q (w 0x27e45b3430f90ce 0xe5224ec86706de 0x37d418e84ad103e 0x1f7225bc6690c4a) (w 0x205420684b717ba 0x29d433987bf10be 0x219c5b3830f10b2 0xcdc24e885d06de))) (q (q (w 0x219c5fc8d5e896f 0x13e44b285228aff 0x20fc149832d0afe 0x12b424e885d096e) (w 0x19a440a86251bea 0x2f6224ec33710ce 0xc743ee84bf1afe 0x37043df846f1d22)) (q (w 0xc3c42f881519a6 0x1b8420f8b0f10b2 0xfb442e86691ae6 0x219c1b78b67093a) (w 0x2f7449a87be896f 0x1f7453a840d1802 0x21641878815063a 0x35cc370841f09f2))))) (q (q (q (q (w 0x2d9c24e83ed10ba 0x12de25b886706de 0x152e206854b17c9 0x2184277890d0b62) (w 0x107c25b85d91c26 0xfb427c86e110ba 0x217c24e8d73161e 0xdbc42c8b67061e)) (q (w 0x336a187c8670cd2 0x2cb21b7c40f15be 0x89423c810f06e2 0x276a1f6c42d090a) (w 0xfb427c8a9f17a2 0xfb62168077081a 0x24084449d890a 0x10ec43f82ce896f))) (q (q (w 0x1dc428814113ba 0xa4c20688550f7e 0x1de436a86af107e 0xd2a2bfc77113a6) (w 0x104462e46739d62 0x36a466681b48d63 0x144424487618c06 0x1234586885a90ff)) (q (w 0x147a486c8630912 0xa342f849fd93fa 0x230e4618528851b 0x4241c38b2b08f9) (w 0x1b8423d41098e9a 0x33146dc838a9473 0xa061fe828095bf 0x2bfe03680670cf1)))) (q (q (q (w 0x106444e8d6b0121 0x2abc3a288850ee6 0xf2c25683ff1ba6 0x20fc3fc885d061e) (w 0x246031841d010e 0x11e2586c8f111bd 0xaa431b4b2b885a 0x3d743df87f9022e)) (q (w 0x1e4439088e110ba 0xc3c211843f1302 0x29d42d984429663 0x2cc44428d8510be) (w 0x108c21f89810f22 0x134426a88591d62 0x14e47ae830f095a 0x3412598c85d0a6a))) (q (q (w 0x36c43d1832d1cda 0xf2c5988a1f15da 0x21747ae87bf0a72 0xfcc1f78b0c95db) (w 0x197c6668d88961b 0x287c24f8db9198a 0x14d4576885b161a 0xf2c1f8885d0a72)) (q (w 0x146c1e58418893f 0x14e61d78535893e 0x1efa576cc0d107d 0x146c29c84f11e42) (w 0xc3c31783cb093e 0x2cae2428b2a9663 0x1dc39c82cf10a1 0x152417d839a859f)))))))) (q (q (q (q (q (q (q (w 0x2dec42f8861110a 0x2d0e42a81fd124a 0x274c5a182cf107d 0x1d2c39f87430d5e) (w 0x2cc4595885b0a52 0x13d41f7843902e6 0x215429c8a1f09e2 0xf2c1f884ad07fe)) (q (w 0xc3c24f851b0c5e 0x1abc7a1883e87df 0xd8a29cc5290e96 0x152438186330b72) (w 0x1b417d86710be6 0x2394557839300ce 0x28343a189d30e82 0xd8e294873f11c2))) (q (q (w 0x238444288db0ff1 0x12b424f85290e7e 0x7cc2c8463387fe 0x146c1e585390c66) (w 0x183c24f83ff095a 0x22fc4a643ef87de 0x1d2c3578f428a73 0x127c1ff84ad0a52)) (q (w 0x218444283628b23 0xebc27884391b7a 0x164441f82f70832 0x12b41ff885507de) (w 0x127c28d862f0796 0x279420e4363861e 0x3e424889a90122 0x146c1d784f1153a)))) (q (q (q (w 0xc3c31783cb093e 0x24629a83630f7e 0x32141d78b2b09e1 0x24442d83cb0832) (w 0x146c187862f07e2 0x1bac79b4091893e 0x182c170848086c7 0xfbe2888a8885c3)) (q (w 0x7241ae80270881 0x150c048853e8393 0xfc61c3847c8123 0x1076157812d05d1) (w 0x2ef224fc4bd1509 0x13e44ed44f181fa 0x14d623e847b06e2 0x22042d98bb30edd))) (q (q (w 0x18ce27e894c8b23 0x2a3a381c8e50aa5 0x217c6e2883f0b36 0x5a40b385b30d42) (w 0x1dcc0ba863b11d2 0x1d043a286b711ca 0x218420685250e96 0x250c07c80ed0212)) (q (w 0xedc6ba80c501fa 0x10e442a87f91472 0x2a84095822509f2 0x3d7442e842d090e) (w 0x40c7314109861e 0x89405c834e890f 0x12da46dcb2b1b22 0x18ac6d244b78022))))) (q (q (q (q (w 0xf9e1f3894c9473 0x29cc62f8cb10fa1 0x1c3c3a58c2f0ab2 0x1a9c35586af119e) (w 0xbdc0c345598a92 0x1dc0bc883f0536 0x205466d81410f46 0x15c4308559018a)) (q (w 0x217c1f8837100b6 0xd947ab83c91a86 0x31c4226848706aa 0x218c42a84851a9a) (w 0x12b437083b7102a 0x12c421681090f7e 0x144442e84c50fba 0x236c6384179861e))) (q (q (w 0x121e21684851a9a 0x5e640a84ad02f2 0x20c22acc4011981 0x274c09d80c513ae) (w 0x10343a587430d5e 0x5e408487bf146a 0xdc44fc885d021e 0x113a3e8cb2b044a)) (q (w 0x67420d49d79bd2 0x1974329853d0a7e 0x15342cb81448837 0xdc1ea836a828b) (w 0xd6c2d989c6950b 0x25324e3c8cf1242 0x21442f482690806 0x221a544c29313ba)))) (q (q (q (w 0x173c1d54aa18272 0xeae1498dc50416 0x3a8201ac03507b9 0x2384231845d0bf2) (w 0x4540d34b319312 0x45433c4b438222 0x1acc18b4b458222 0x2dac13f82ec96a3)) (q (w 0xc245a84b6383ee 0x5c153854d05da 0x10d421886030462 0xb5c1644b518182) (w 0x2452184c2a70612 0xc5c463831b0582 0x10c430182310a9a 0x2d42060c0c1086a))) (q (q (w 0x30605d80c10612 0xa9c0608a3d0c19 0x8c411b80170a9a 0xb340798b7c8183) (w 0x8fc0eb856704b6 0x5c153854d03ee 0x196430642c18182 0x2e405d830985da)) (q (w 0x1534160858d054e 0x159c12d82cc862f 0x4b4251491583ae 0xc5c48a823f16c6) (w 0xb042c7858d07ee 0x153400880170182 0x20ac5f04017854e 0x1f1c44387e5112a)))))) (q (q (q (q (q (w 0xc6c11f40c1908e 0xd9c48a82cd0b9a 0x76c2b4856716fa 0x2dac0d881f9069e) (w 0xa9c2a6858d0b16 0x27b477041b1802e 0x18942ec86b30186 0xa9c2a68bb7180e)) (q (w 0x76c1b542c18362 0xea42e689e90ace 0x153451e860d086e 0xb061608017054e) (w 0x15340eb8b7d1229 0xb061608317854e 0x176c5b18e5f0b1d 0xa9c2a682c103ee))) (q (q (w 0xd320d8c0130362 0x76c160c569162e 0x16342c581f9069e 0x6c400980170a9a) (w 0xb040ed810a86d7 0x245422585688583 0x1964359860d03ae 0x7e42c7805f05da)) (q (w 0x5c153854d0582 0x6c61b581b10026 0x4c2a680170581 0xb061c38e7c83af) (w 0xb342b3831b0b99 0xd3401d8c3506ce 0x76c117431b8a9a 0xc5c11f831b0ad2)))) (q (q (q (w 0xa9c2c7869f03ee 0x6c416081d7002e 0x18f42e6431b8a9a 0xb3400784330c1a) (w 0x15a42b38b7d06ce 0xa9c18b834f03b6 0x153416081d7002e 0x5e0d8831b0702)) (q (w 0x340d78b211b25 0x6c416081d7002e 0x8cc0a0400d8a9a 0x6be2748646802f) (w 0x1ef20d8ca43108d 0xd0c00a41d79d36 0x49c5d041db8bae 0x3bc080810a8467))) (q (q (w 0x5e03b8016859b 0xc5e3e280b70f8d 0xc6e42280b7108d 0x18fa006c5950019) (w 0x3af432183d11d6e 0x170c312865d0ca6 0x38bc75b81ae8687 0xd0c2c98387086e)) (q (w 0x301c17686b3028a 0x18940fc800d0a9a 0x16542b341458b86 0x7ba0d7c5c30a9a) (w 0x6bc20f8eb704a6 0x514156800d0a9a 0x17c59f4145802a 0x295a0a2c1f9028a))))) (q (q (q (q (w 0x42a0d7c46d01be 0x39e42b241ef9a4a 0x73c4ae823e8687 0xd362cb8daf0de6) (w 0x216c44f846d0fc9 0x45c358436b910e 0x1f143ff87a91056 0x37943d14381908a)) (q (w 0x3ac4211896d0f7e 0x11b43ed43818702 0xdaa225c84510a6 0x23cc1aa81b70702) (w 0x159c12a8ed7014a 0x171c298852b0aca 0xab4168823f0cc6 0x1bcc18482a10c0a))) (q (q (w 0x332421b810d1a5a 0x12343368b7b0b2a 0x540fc800d0a9a 0xe1c1b88013028a) (w 0x7bc02d805f00ae 0x359c68f40a58216 0x286c73c814591fe 0xe1c00680a5092a)) (q (w 0x29608581ef00be 0xbe42ca84a116b9 0x294168c05f03f2 0x42a0f7c10b03de) (w 0x340a2436b85a2 0x23b41c080c0828b 0x3adc054835502e2 0x3b5c50982a1036e)))) (q (q (q (w 0x36243258d5d0ace 0x15346c285951992 0xf24006810d086e 0x540a283d507a6) (w 0x15c1c3837103de 0x15e1b5810b00b6 0xf6c1ea83cf0069 0x13ac25b403587b2)) (q (w 0x16e3058f5b089a 0xbb435985c71a3d 0x3402b8e7900b6 0x7bc00a81f90026) (w 0x15e1b5810b00be 0x327202dce790699 0x15341a6830907a6 0x16c21b8e0b0b2e))) (q (q (w 0x4c1c3805f00ae 0x15e085801503f2 0x114422684d9096d 0x366c47f405b885e) (w 0x16542a68e790686 0xf6c1ea8d1e8183 0x134426e8e9e821b 0x5c60798f48828b)) (q (w 0x18ec13183bd1299 0x30f461183410676 0x2fc439c867883df 0x149c2588db48687) (w 0x3b721a6cd9d0a46 0x199a145c28b0512 0xdae30f85f31b02 0x12a21c0c8730881))))))) (q (q (q (q (q (q (w 0x14341a943878256 0x5c607f817086a7 0x77a1dec66f1b65 0x19bc38a41df8866) (w 0xf6e289881c87ab 0x2f0a236c5171619 0x19a443e44a189ae 0x13461b987fc8953)) (q (w 0x3c1a26cc9871b3d 0x32415d44dd8522 0x15a603986b08577 0x116217dc07705f5) (w 0xd147a243498692 0x7be61081ee868b 0x2bc0538273013d 0x1f4c06d886684e7))) (q (q (w 0x1b3c2d88dd088b3 0x23941aa843b0c76 0x6ac12e830a8b2f 0x26e04d830a8357) (w 0x42a12ec0130d65 0x8b439245d9801e 0x188424c86368bb7 0x2c008808c8933)) (q (w 0x1f247538a18811b 0x2224424817f0332 0x494094874882ff 0x241424587a48c7b) (w 0x1444335853e8c7f 0x19660788daa8c8f 0x3a5232ecaff0dad 0x123427381a906a6)))) (q (q (q (w 0x226405b888d0cde 0xf540bd83bc86a7 0x19bc3ad83531e4a 0x226405b888d091a) (w 0xef44be836c86a7 0x1514081817b1e32 0x1234273866f06a6 0xf5444c80b7111a)) (q (w 0xd4e44c80b7111a 0x191c273817b1279 0x191e1a9848909ce 0x23cc0c080bd0ec5) (w 0x482299c4890a66 0x14cc090cda90716 0xf341e786410c06 0x12243378f0d09ce))) (q (q (w 0x144429e43cd874a 0xd4c337848909ce 0xf342368e94879f 0x12243378f0d079e) (w 0x37521a9c64706a6 0xf3630183a51b52 0xa721e7cc4b1469 0x15f214ec231046e)) (q (w 0xe62136c26704da 0x150a299c39b11fa 0x180c090464788da 0x2f420d816e8243) (w 0x12ac32f86630622 0x375c5a484330c56 0x144429e846d1d26 0x33b205ec66d0912))))) (q (q (q (q (w 0x11fc0da80050c06 0x5be288866d0912 0xe9452885811b49 0x5bc33685110cbe) (w 0x1f4c17c8004836b 0x29444fa838a8623 0xe940b781b51b52 0x25aa0b7c5110912)) (q (w 0x2bcc21f820b03ce 0x1aac0de83571242 0x336c26e8ae90d4e 0xf7c45c89f5116e) (w 0xc44038813308b2 0x219c4e888530522 0x185c336848913c6 0x11b42a1819d0f66))) (q (q (w 0x138426a88931d26 0x12b4288866d0912 0x89428584f680e3 0x21fc33241b58912) (w 0x294400282d90cc6 0x1c40da85110cda 0x150a038c0bd0a22 0x1c205ec53f0796)) (q (w 0x246439d407182de 0x22e4003416f8846 0x227c4298893000f 0x6d424689ac836b) (w 0x214c17b80710a36 0x240988ed2836b 0xbcc0628d170016 0xba2098c30f054e)))) (q (q (q (w 0x1b5409e810f16a6 0x4c434c872b0d5e 0x6d403b81fd1162 0x122444f8f5d0fa6) (w 0xa9c179848d1126 0x35f44064131861e 0x1cec47086a5027b 0x4c400688b71d9e)) (q (w 0x1f4c0da8077061e 0x122444f84231eba 0x157a098c48d1126 0xc46211873b11ea) (w 0x106e2118ad71e81 0x6d445b8af70621 0x3d743e98489113e 0x2b9a219c48d1126))) (q (q (w 0x2bd435381b71242 0x20e447f44ab8282 0x259c490844106aa 0x1dc21981410d4e) (w 0x122444f8423036a 0x4c47ae87d301b6 0x2782219c48d1126 0x10cc4588bc5037e)) (q (w 0x224c211813101b6 0x6d4244848d113e 0x2c0a098cf5d0fa6 0x24c44b8872b0bf6) (w 0xc3a219c0db037e 0x1f4c0da843317a6 0x137645881311eba 0x142e0db810f0da1)))))) (q (q (q (q (q (w 0x227a2afc13117a5 0x13843568c71027a 0x34c71987f10da6 0x1dc149855f10ce) (w 0x6d44588f5d0fa6 0x4f606284dd1126 0x1dc4f18ded10cd 0x6d44588f5d0fa6)) (q (w 0xa4c336813d0262 0x1b54719413d836a 0x16060f189cc89bb 0x28340f38f2f0a65) (w 0x19b46c288b706ee 0x2384579870f13ba 0x1b4435286ab037a 0x220c40681171afa))) (q (q (w 0x15447ae87d300ee 0x6d4098813d0526 0x14ce2af88670872 0x14ce2998071113d) (w 0x157e3f880d50695 0x116434cc2f31da5 0x22f445b469f818a 0x240425583bb0b2a)) (q (w 0xa4c44180170c12 0x238435389210846 0x50435587730d4a 0xa4c2af43bb80ee) (w 0x361439d88b68abf 0x157c0b983ba8d63 0x146c09e81b50d3e 0x1c444f8f5d0fa6)))) (q (q (q (w 0x1ac21ddc5331126 0x35f435288e10cda 0x6d4098813d00ee 0x227c2118f5d0fa6) (w 0x43c299889300e2 0x25b2038c80d0776 0x1954173413198de 0x103468e880c827b)) (q (w 0x1c6a0dac0711152 0xecc1ddc0fb01d6 0x14ce3568c088767 0x1caa2afc0711d11) (w 0x1a6a34fc8af18b2 0x248a358ca6116ae 0x6f433f46d1881a 0x1a426e87128e2b))) (q (q (w 0x151c41a411f823e 0x1c9c4908755143a 0x1c2a26ec35b037e 0x13743588e1b0f06) (w 0x1cfc0da411f823e 0x2c9c45e41b591c2 0x1c44548423036a 0x3dc47d8c9e836b)) (q (w 0x45c76987d3018a 0xc3c1798423021e 0x1ac603888a90a02 0x1dac05983310ba9) (w 0x248436c867f0f3a 0x1ee4034806f0d76 0x1d2c3a084af0976 0x1b444ec84cf09a2))))) (q (q (q (q (w 0x22e428086b11a3a 0x214c14984231106 0xc3c45b800d1162 0x203403888a9081a) (w 0x47a059c00d178a 0x47e149842306b6 0x47c4588f551a55 0x214c14988831172)) (q (w 0x157c03888a9081a 0xc3a08fc1b5116e 0x6d445b811f0166 0x1a5c3514007800e) (w 0x47e4e5880c8167 0x1a8c278860b16e5 0x1c6a0dac15d02c6 0x1c6a278c08100f6))) (q (q (w 0x6d22afc129024a 0x1c445441b581fe 0x4cc74081b48d63 0x4cc7408ed2836b) (w 0xa7405446bb81fe 0xcac7ac809f0796 0x5f454e81a30bb6 0x26c461a8a090fb2)) (q (w 0x49c4688ac9196e 0x2cc35182a70246 0x52c358851b01fe 0x12440da86bb0292) (w 0x8540e8855e8167 0x2cc4498007113e 0x38120bec3b31506 0x111421f8425084e)))) (q (q (q (w 0x85615382e8836b 0xeea14ec0310e35 0xbfc0ae816119f2 0x224c003889f0916) (w 0x1c44f812b0166 0x2e4a195c0b31126 0x11ec6b78435053a 0x2e4c5248e46853b)) (q (w 0x1d2c1b886d508fa 0x214c707852713b6 0x18c03888a902fa 0x5240a8829d09f2) (w 0x227c17f848b0656 0xa760598893000e 0x204155863f1a2d 0x5240a8829d09e2))) (q (q (w 0x2cc4498007113e 0x52617f832b02fa 0x10340a8c2790a51 0x1c445484bf04f3) (w 0x214c0af80f70fe2 0x227c24582ff02fa 0x4ac0598893000e 0x224c003889f0292)) (q (w 0x6dc68640b38166 0x2a220a4c5b30596 0xd6c2d982c7116a 0x1e3c467876f149e) (w 0x1d5c4c087ef0eaa 0x10cc63c885a82fb 0x31403b88c4853b 0x13e437082ff9aea))))))))) (q (q (q (q (q (q (q (q (w 0x10b40bc8225090a 0x1ce2195c10f10b2 0x3b8c4578065009e 0x1a7c5fd404f81b2) (w 0x99c135804f087e 0x1b644a68c4d067e 0x13ec27f84230746 0xf0c1dc8a2c809f)) (q (w 0x1c2118681087a 0x19642c885b16ce 0x1dc53081c90405 0x1b6c626833f04ce) (w 0x30f439c84690d7e 0x218c37f86af0daa 0x308c211843f10aa 0x216c5b38859000e))) (q (q (w 0xe8c45783ce8393 0x1d2c64384ff09f6 0x19442a88630392 0x2d9c003843f01b2) (w 0x72642c885b0846 0x249c39c8a67190d 0x7243c987910d5e 0x218c21f80cb01b2)) (q (w 0x2d9c003842310aa 0x726032885910b6 0x116c1d18ee30275 0x308c02784ff09f6) (w 0x1e4461e8739190e 0x260437f86af0e82 0x1940e4872b1242 0x218c42c8b67000e)))) (q (q (q (w 0x1c7a027c85b10aa 0x13fc27d83a317da 0x1a845b64065914e 0x1ddc4938e7a8393) (w 0xc3c2d9840d0be2 0x21640bc885b0526 0x99e08b8eaa8407 0x3d743df80770ff2)) (q (w 0x5e442d820310ba 0x2bf4187420390b2 0x304448842038406 0x1dc460f89d310ba) (w 0xc3c2d985f10ede 0xc3c2d9876884d7 0x151c0be85548767 0x78c1b885cf0b26))) (q (q (w 0x27740dd8a7312aa 0x16cc366870b0ede 0xecc0bec0770526 0x103442e8f5d0f7e) (w 0x21544318a7504d6 0x9ae149830f0aa2 0x13e21c84bd009d 0x80e430826b0405)) (q (w 0x9ae3ee84c50b95 0x3d7442e840d1139 0x21621d9c30f0b66 0x15441ad859d0e32) (w 0x233c617856f03fa 0x16cc10183b30ede 0xece09989a9061e 0xee62e981e50aed))))) (q (q (q (q (w 0x15fa1ddcd831345 0x9ac44e8aad02e6 0x16cc20681fd0526 0x2d82135c3b3061e) (w 0x216c42c837714ea 0x154433689f91b32 0x1dc18785b30a92 0x7f42ce83b30f7e)) (q (w 0x21742a882030ade 0x5e442c426b84d6 0xdcc6194179897a 0x8c412c818286e7) (w 0x26e22a88f30136 0xac204834501cd 0x1ce452d813f0282 0x2a647a080771cc2))) (q (q (w 0x218444289d313de 0x217c19f8d850df2 0x3a6441f826b0526 0x215421c848d0cda) (w 0x2cfc40488fe8307 0x82c73081e3036e 0x8c603b89d313de 0x39ba12cc29315b5)) (q (w 0x1efc03b82591532 0x60c42c8b191eba 0x60e7ae87bf10c6 0x966486866d1d31) (w 0x3b5c12a819d1e99 0x16c43d183ff0ace 0xa4c2f48db70bde 0x95641f826b10be)))) (q (q (q (w 0xd161498231148d 0x3d743df826b10be 0x1fe21e1c259107e 0x199427c88bd194e) (w 0x1dc0c1832d0cda 0x96441f8f5d0f7e 0x218424688590846 0x2a347a044258786)) (q (w 0x1dc436a89d31cc2 0x173c21244278ef2 0x2184213825508b7 0xa4c135885f0786) (w 0x3d743df8259107e 0x95475884aa84ab 0x1dc135885f0526 0x96441f8f5d0f7e))) (q (q (w 0x95624688590846 0x34c2213c6730f7d 0x173c3fc84f9022e 0xcb433684250cc6) (w 0x21847ae87bf0306 0x151c30083c3110a 0x22d4136822a88d3 0x23944c48d7d1496)) (q (w 0x1dbc3b685f30d5e 0xa4c2f488910ef2 0x15564bd8d288957 0x37f401a818507b9) (w 0x14bc29585df143e 0x129c28685130a62 0x181415782ad0cc6 0x109425585b10aaa)))))) (q (q (q (q (q (w 0x60c196862f10c6 0x218403b826b10be 0x216421383c3110a 0x20fc14987bf091a) (w 0x183c7ae830f04b2 0x116c23482550c2a 0x6162088b2c806b 0x6743fc87a3022e)) (q (w 0x13e473688d684ab 0x11441aa8f408787 0x216437c80c513a6 0x95421383410696) (w 0xf0c33180910c06 0x2184336888500ee 0x1efc1498183065a 0xd412c883f1eba))) (q (q (w 0x20fc135885f1702 0x216a01ac03504b2 0xc3a01ac03513f2 0x24601a885d02f2) (w 0x21746e18d7910bd 0x5e6048830f006a 0xc3a0c1c8d9074d 0x95601a885d050a)) (q (w 0xcac2168b0b1ae9 0x20fc3df825510b2 0x148c3a586af02f2 0x13e401a885d0dc2) (w 0x4f477542598122 0x4ac17c847d0c16 0x28c6f5425984b2 0xbe4775865505d6)))) (q (q (q (w 0x11dc1fa803510ba 0xbfc42c428584b2 0x1b8414287bf04aa 0x20fc048803510ba) (w 0x96423984f902f2 0xf3c6318aae84ab 0x30ac23f4259881a 0x18c01a885d0122)) (q (w 0x9643df812b04aa 0x20fc12a809100c6 0xd442e840d02f2 0x314308815e850b) (w 0x1a449081b511e2 0x2abc2e785d10e82 0x2444318d070a52 0xa1401a885d081a))) (q (q (w 0xdc423d810910b2 0x1654430812b08fe 0x20fc149826b10be 0x962084c25502f2) (w 0x24408487bf00ee 0x217412a8179107e 0xb0c3fc4109806a 0xa163e8885904b3)) (q (w 0x95414281090d05 0x21544318179107e 0x426187803510ba 0x1dc01a8ab110b9) (w 0x31c4138c4c82f3 0xb3c0a08c230682 0x1bfc35788e513a6 0x14a43a587410e86))))) (q (q (q (q (w 0x21544318379071a 0x1dc01a885d061e 0x424027885b02f2 0x31e01a885d061e) (w 0x34408983431c4d 0x1ce40a08c1901ce 0xd442e885510c6 0x2b4442e40d180ee)) (q (w 0xe341d540e7806a 0x181c0738371110a 0x1aac3b98af3089a 0x12b422a80c50282) (w 0x13c42c8355018e 0x42442d8077061e 0x3d3a027c03510ba 0x217c2a4840d1602))) (q (q (w 0x20fc7038dc310c2 0x42442d8855009e 0x88a027c03510ba 0x381c42f8861110a) (w 0x42442d830f1b86 0xd442e840d009e 0x39e5ff8712818f 0x31c41f829310a2)) (q (w 0xd442e840d009e 0x424606885a809f 0x2184580816c818f 0xecc42f8b8d02f3) (w 0x1efc4d480c7107e 0x217418784bd009e 0x42442d8423006a 0x43c2568df6818f)))) (q (q (q (w 0x11440af84550842 0x2b0c1aa88eb1286 0x166c42f85b30a92 0x3bec4308885151e) (w 0x1efc187883f126a 0x42442d8063009e 0x217420680c710b2 0x250c4f24223806a)) (q (w 0x13140a842558fba 0x31c031830f04aa 0x1e8c01a885d081a 0x13c3df822300ea) (w 0x5462628334818f 0x31e02789a9018d 0x155a111c04f1351 0x2d8438588cf0e06))) (q (q (w 0x218444285490736 0x10342d9883f1df6 0x1efc42c89430766 0x42442d80c7009e) (w 0x956187803510ba 0x2984393870f17b5 0x95425e842314ea 0x42442d80c7061e)) (q (w 0x95642f803510ba 0xe6c38787451cf5 0xd442e80c7081a 0x88c12a8b8d110a) (w 0x2aba111c10910b6 0xc3c11184c5018e 0x27ea063c03510ba 0x288412ac7410bea))))))) (q (q (q (q (q (q (w 0x31a142c5011ba6 0x23ac42f8b8d110a 0xd442e830f081a 0xbe4111810910b6) (w 0x34aa027c04f0f7e 0x124442c84bd16fe 0x2174206830f009e 0xa4c42f8179006a)) (q (w 0x217418784bd0766 0x124442c8423006a 0x31e027848b10b6 0x2bb2084ce311435) (w 0x124442d8859018e 0x1dc2063c04f0916 0x34ac2e78dc50462 0x217a0bcc293081a))) (q (q (w 0x42441f81790406 0xd42b787bf10ba 0x21740bc883e8407 0x3772111c7bf006a) (w 0x88c161ca1b08e2 0x24442c875110be 0x13c1878203090a 0x2162101c03510ba)) (q (w 0xc3c24280910ea2 0x88e01a885d009e 0x2d045ae86950e99 0xbdc396865312ea) (w 0x88c24a8a1b16f6 0x2174135883f0b32 0x217c304804f006a 0x80e06382030a9a)))) (q (q (q (w 0x9ae20083751569 0x28d2111c22310bd 0x922167c70f0e8a 0xe6462f80670472) (w 0x152442a82cf1e82 0x2b0a11cc03510ba 0x2882124c4070b7a 0x8e2167c4fb0852)) (q (w 0x9ac12483a30d82 0xb3c2a4885510c6 0x8e601a885d061e 0x148c55782fb0e7d) (w 0x9262a484ff0802 0x2da45068aff1561 0x8e41ac82491546 0x217442a8863059e))) (q (q (w 0x14745964239806a 0x19fc57f8e970493 0x3446dd42fb915e 0x1cd439986af0ebe) (w 0x2a8c17d8003141a 0x218c26083a30d92 0x217411c84b110aa 0x3bd2001c30f006a)) (q (w 0x1524001806d06be 0x365c7a74003861e 0x10e400184ff0802 0x88c42d8495110a) (w 0x31c3df804f10aa 0x217c2a4803510ba 0x20fa001c20310c2 0x1b0c59840d184b2))))) (q (q (q (q (w 0x1cfc03b806d0cea 0x149c4ed8e970226 0x2174580840d01ca 0x22143df8855006a) (w 0x88e1018861018e 0x61c11cc12d045d 0x15b43f981cf03aa 0x166c41689eb0c12)) (q (w 0x28f4333425985ee 0x11bc26c81ed0bbe 0x15b20c3c1870d66 0xe940c381cf0b8e) (w 0x1e8c1c9835504b2 0x1d0c031807313a6 0xbdc2068a35155e 0xc3c31788150b36))) (q (q (w 0x217406387bf009e 0x2440018203006a 0x218c068822310b6 0x217406387bf10aa) (w 0x216c2428859006a 0xe187804f0446 0x36406586790515 0x24844728773036a)) (q (w 0x1d2c3a087450dfe 0xdec1ba840d146a 0x121404888590006 0x80c430822310b6) (w 0x215443180c70f7e 0x13c187803510ba 0x233c4728a048007 0x13e67a8666806b)))) (q (q (q (w 0x14a2048c47505d9 0x34620680c7898a 0x61e11f8a3d1425 0x50409f81151dc5) (w 0x2ff41d18aa315fe 0x6d65f9840b0ab2 0x7be26281ef0a51 0xcec13181910455)) (q (w 0x6466118c3d0682 0x15ec2e781e3009d 0x841a3404f8aea 0x45c231402188c6) (w 0x88e2dd828c8407 0x16a212cc3af1471 0x15b444b428d87f2 0x23441c388c685f7))) (q (q (w 0x14342898c4e85ff 0xa7614e8886861f 0x198a195c0f31881 0x140454f43358c56) (w 0xde625f88928687 0xe3647c886f12ad 0xa1d5c3f10215 0xa9c17843b38c5a)) (q (w 0x28942fa89fe85e3 0x12f429487411242 0x345c075810a8787 0x227c0038892879f) (w 0xfd628a825887bb 0x42a1fcc4bd087d 0x375a203c10301e2 0xa9472444258a2a)))))) (q (q (q (q (q (w 0x8e60978238884f 0x116e0018a631c3d 0x15602a805305d5 0x1f8a234c0b30fa5) (w 0x159a239c4bd098a 0x16542a688ff1276 0x268437e447783ba 0xd546a744a79346)) (q (w 0x13662f683408957 0x288c4d9848b07b9 0x7e47468d2487bb 0x155602287c48a3b) (w 0x2114206829309b1 0x1a3c443457586d2 0x5e4423457f9c3a 0x16542a682c10b27))) (q (q (w 0xda41eb8d1e8b53 0x16542a68c691402 0x268c62986fa8b7b 0x42c2de88450526) (w 0x370c2e7857f0b52 0x153468d864b0ca2 0xc54b8d850b2a 0x5e4422457f801a)) (q (w 0x2a5c6e185bd0bbf 0x177a2f6c00d0006 0x177e0068003152e 0x185615c80c90cf5) (w 0x210430a8b150dbd 0x18fe150855102f2 0x349402f837105da 0x904085804103f2)))) (q (q (q (w 0x17b42ef84770d1e 0x340018dc30afe 0x153468d864b0ca6 0x42a0fccd850b2a) (w 0xbb62a6868f0b7a 0x7e42bfc17910a5 0x165c55441f99b86 0xa4c70a8a6b0ede)) (q (w 0xbb42dec7c5097a 0x192c00680030b9e 0x1f4c6c2854d1a36 0x165451181f90f7a) (w 0xd5455e42ed9b86 0x385402d85df8ee2 0x16f41b88057081a 0xbb400880091a4a))) (q (q (w 0x7e43e987bd0526 0xc6e18a231ad6 0x153468d85cf001a 0x177c4f4405b8b2a) (w 0x29420683a91b8a 0x346c2e784910f7a 0x4402d85950a9a 0x7e66928371070a)) (q (w 0x34940fc82d10929 0xb9a0fcc05b0a36 0xbe40918d2d0ca6 0xabc2ca854d1a36) (w 0x35ac0608df085a3 0xb4424a868f0c56 0x146c00681f90216 0x1f4a0fcc05b0a9a))))) (q (q (q (q (w 0x4240fc42d187ba 0x30400c41f98a9a 0x1534347862b1ad6 0x18fc0ed40c1801a) (w 0x16a41b880a50752 0x42c0208d25070a 0x125423b82410182 0xc08481f90266)) (q (w 0x153468d851b001a 0x3682020c05b0b2a 0x1c0429140a58b9a 0x195c051848083b7) (w 0xabc21a860d0612 0x10416082390216 0x1062ca854d1a36 0x119c17386130cc5))) (q (q (w 0x28f4359860b08d6 0x16542a686f3030e 0x171c02d801303f3 0xbb602083671a3e) (w 0x29041a085f71259 0x2ee426c43098afe 0x346c2e78edb0612 0x23fc0ea81b70b62)) (q (w 0x10dc248800d0006 0xd9c68f85c7030e 0xe94251858f03ee 0x4c2a685950012) (w 0x10400582ed0752 0x164054405b80b6 0x163c0fb8bb100b6 0x75401882ed0946)))) (q (q (q (w 0x4341b38f3f11fe 0x146c2ca854d074a 0x346a018c0410012 0x242ca854d0502) (w 0x153468d8f170152 0x1ef202cc51b0b2a 0x15d202dc2d10b7a 0x173c02d857f152e)) (q (w 0x159c2d88a011a36 0x27a461a8033060e 0x2c2ca854d0062 0x3400180410012) (w 0x1dbc76d8e1480b7 0x16c1ee80451bde 0xc1c2e6825100b2 0x30d401980370ace))) (q (q (w 0xc44f48a0106aa 0x16542a68d1b0b9e 0xc602080090016 0x15346e182c30211) (w 0xc6c0bc8316806f 0x17141298c768083 0x10448d81f915ca 0x4c2ca854d006e)) (q (w 0xbe44c140418062 0x10601885950082 0x9c43e380370b25 0x26cc11a800d0062) (w 0xc601885950082 0x30d415784351a91 0x1062ca854d0582 0x1acc108860b0121)))))))) (q (q (q (q (q (w 0x16542a686f3030e 0x347c47f82570026 0x194416d847e80b3 0x163c0fc8d85171a) (w 0x1642a685950b16 0x4c68f88ff04ae 0x2cfc23a8d5c80b3 0x36145c682d505b6)) (q (w 0x36c2c0405b8a9a 0x1f24444858f0526 0x24624484711092 0x2445c6805b16b5) (w 0xc2a6823906d2 0x1642ca8a87001a 0x15342ca8cc880b7 0x36c4c8870a8123))) (q (q (w 0xdc42c0858e8153 0x36c03b80a90732 0x21243e488890526 0x16542a68489090a) (w 0x159c32580408153 0x1066c285950a9a 0xf4c6c484251c2d 0x24405483fb0082)) (q (w 0x2a1c02c835500b6 0xc400680030b2a 0xc22d8ac08083 0x16e2fb863480b3) (w 0x1e442b382b90b62 0x1cac4c081b70dd2 0x36c21184410702 0x21241a287c88123)))) (q (q (q (w 0x36142ca8a230cda 0x5e61fb89388153 0xd9450080c10215 0x15341aa80911112) (w 0x1ac400680030b2a 0x8c43b885e88183 0x34940608d1f0b62 0x30642482930b9e)) (q (w 0x95c0ee80090945 0x35ac0068d1f11fe 0x200c64a8712830f 0x61c1aa80770732) (w 0x21243e480c106e2 0x3062ca854d1992 0x246a883a900ad 0x33246b581790022))) (q (q (w 0x15e24685950a9a 0x35420bcc50d0669 0x6743d44187801e 0x50455580db08b6) (w 0x82436986ad149e 0x21120fcc00300ee 0x24600181f90122 0x150404889c50f79)) (q (w 0xd541e883c9036e 0x28f42e385650ace 0x19b424680130cc6 0x155471187b48123) (w 0x7e456e805883f3 0x6041e98567036e 0x23405d8ddb014e 0x27c06184370016))))) (q (q (q (q (w 0x14ac32b85310c1a 0x61c08680910a5e 0x78c16982d702f2 0x19b402b858f1a4a) (w 0x1bcc060848d18b6 0x16542a68d6b1992 0xc435880410152 0xe6202bc00d0006)) (q (w 0x1b3438581b11ab2 0x16642380771c6e 0x1f1a046c6f91345 0x10402b8847068a) (w 0xf5c0a681aa80af 0x3468f89e90b8e 0x16542a68cc90ca6 0x42a048c2f91a5a))) (q (q (w 0x4c3d380a792b6 0x5fc14a87ac8177 0x159c128825b0b62 0xd9c01e8033014a) (w 0x2441aa8a850176 0x3b14251858f03c6 0x33243f386530a3a 0x212444a8e231ad6)) (q (w 0x124c4d980451a5a 0x1534358805705f2 0x2a400680030b2a 0x2252019c0310082) (w 0x26cc022803d816e 0xd5402c40578926 0x18a447f4059910e 0x221c06d807700b2)))) (q (w 0x1f1c44a8293091a 0xcc02b8271108e 0xc2ca80410152 0x3601b8031001a) (w 0x18243f084710211 0xbdc5c4865305ca 0x16640d6881703e6 0x63))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1474612),(2,15101255864),(3,138546787311701),(6,1892581),(7,119860593524869),(9,163),(10,119860593524871),(11,801723199795699732),(12,119860593524883),(13,14020088505352013258773),(15,761166616981053492),(16,465552803077886752121695516220810607116306),(17,3800466176182147399711),(20,2535563671855448907461402672087084),(22,515044718533180521813973803150),(24,16040911017),(26,1878069771338817572),(28,118211795525765),(30,1139533865389129813),(31,623991905946860888497117528197),(34,14228332628),(35,13208332681416278089735),(39,108207052065644437662613574),(42,104465953792135),(45,208915598770227),(46,999917878961823879),(50,123323420671528301392224322),(53,1261037035473543173),(56,16913277052),(70,3440681),(73,76473081297118850762317849),(77,343041184048290204432563338692438235693200),(78,16980345020),(80,55531847098393),(81,127006949040225),(83,855785094337577092),(89,138550613057660),(91,16979255381),(94,9445746397715736666272),(99,1585335794821365789),(104,193522435891229),(113,1842030525603520556),(114,463924094242054166),(115,2695216),(133,9798992004),(143,9297717516134767058966),(144,75868581696523863552876750),(152,30528513261094473681895444),(156,125358553358420),(158,1157547712130203798),(162,8302030245798761267240),(164,455616644918064994844874154076),(168,563003285104361501),(169,1139536064345866327),(171,125908578402473),(181,1013427027301343385),(182,3800466180031243804754),(183,3800421139085556629524),(184,959366236432547864),(190,69124541326951119009055901593016541209),(193,4612172463818771497045),(194,315265719287816200),(198,37782732284096246259638301),(200,114859759342605179623800855),(201,1612345298024448007),(202,10551960975468025602070),(210,548888),(211,262463237929012188374643032068),(212,9445746396616225054880),(213,76171071383303461140668564),(215,68725181423645),(217,1711436586065551445),(218,871594416375427377095166386201),(221,1333121018059104264),(226,124831036734132739109339158),(227,10773348923201055662084),(228,7261357683377394186456381132324908),(235,13577560326557894803480),(237,4612122919274463797284),(238,810742502202318980),(239,1013430327178879111),(240,1026919682631049348),(244,876630),(245,32040297639329678275895302),(247,7708187255893969360900892949757981),(250,224857241894961),(253,1035923583082487942),(255,886464203846024866999950450725),(256,463918595878232086),(257,12617996332615759814681),(263,12752167047),(266,101167217819798),(269,70126147164342885991891080),(273,1657393387718156329),(274,122060220833942),(275,139104060022941),(276,195720251220053),(277,3910993502291873857566),(279,118207298977924),(281,1040432680938971271),(282,139103791931605),(284,14429642884),(285,17181630617),(286,24741763383304),(287,102266259734690),(292,29319956425902012231761928),(293,1677885457),(298,194072191664211),(300,140752925212891),(302,1564844),(304,202315508604967),(306,1026940575633997924),(307,391835709650182152),(309,463924094107770948),(310,1612345296145604655),(311,21475344401),(312,1139537711398584407),(313,62871743399174749788635270),(316,6510313513),(318,7047444454062500708488),(322,4612122918174616764447),(325,8032775148708900260653327480225872),(326,15436669071),(334,7896161282199799537689),(335,105015240130704),(340,1540298698364862486),(344,436900843653111828),(346,495439944173821977),(347,563006585048571940),(349,391842307055493139),(354,13209309965288223408175),(355,1711554783766814797),(358,99516339626118),(359,436899747497435206),(360,138554035372056),(366,122610043576504),(367,9445872513899271258321),(368,999917328065257639),(375,139102650826905),(376,117110136406169),(381,71335183610391405943095382),(383,8449464570855392747606),(387,127004935749768),(389,623988277361513036796581281932),(390,4612235516959112183828),(391,1013432526067826774),(392,31133049971380634846961686),(393,65289927088808932613865604),(394,233650919079944),(395,1139528367697231896),(396,851279847053607069),(397,1139528367697362984),(398,1139514621251829917),(399,57732997103667068974366868),(404,3800484193329906098198),(405,9298118379386046562428),(417,29319661219434095207194646),(419,262474421489161483201370275844),(420,255044967754021302964389617687),(421,26391030734868),(422,7139717697535322645810782765695020),(423,896305396087570564),(424,3800443658184346435652),(425,1139537164662710374),(433,119997989111270446650196038),(437,13208868660355175080006),(438,125358017388676),(439,436899743067701265),(441,1477234009930588168),(444,9298113844446847803421),(451,84122774044758),(452,972895731307806868),(453,126457663250566),(454,70126110063686955616493700),(455,5756068766866458976280),(458,27918082140),(465,15053020595190753755202),(467,14020088505353087189077),(469,69823436044574056038678660),(470,7896021699202881994838),(472,21542740060),(473,1130504672009945140),(474,563005485268770886),(476,1612345298024521769),(477,2924585),(478,1139536614907355324),(480,563005484462972945),(481,4612122914325856165917),(483,8560329674634894262425),(486,9261301474976778084557),(487,564556275180358766081812250756),(490,139103322153108),(493,127008694231247),(496,202317387915335),(497,202316515500080),(499,2150158271677700482952799449350159),(500,465523892166122145608117060006296082956310),(501,1387137825308483604),(502,7969961830866909208601),(503,1139537164663185614),(504,8523368657784918950023),(506,140752925188311),(508,12544348973407935283220),(509,1076479072627450006),(515,117108525670534),(517,193520556744781),(521,176480810377236),(525,31133049971388881184170004),(526,118209849376915),(527,16980222140),(530,120411020517526),(531,15385134050510213914643),(537,454910295165706265),(545,940872212773703600151911235604),(547,23624130657),(548,9224389969681868800149),(549,76170148811899393718763560),(556,9297969744653746610197),(557,954862087518232597),(559,9298113831801591341097),(562,12618126940854385426454),(564,138550612819992),(566,1153040266292764879),(569,954848891298914397),(577,123709488275606),(579,999920077985456290),(588,208915598663771),(590,968391024382910489),(591,4612122915425703157785),(592,77380587557302186171629781),(593,117661570228358),(594,1927609366165757972),(595,46731995881497),(596,139100570427554),(597,7268580168327473307728),(603,810733705035423879),(604,20771337599837721755763337266649415684),(614,2150173130585465956269840052797468),(615,495449291633590320),(616,53332153065494),(620,60480387940400),(622,844344925985391291102027710505),(632,9297848144166682435708),(644,262472306053458110236139733022),(645,6088105614258915713032),(656,29319919527918515348176916),(665,18859155504),(666,65289927304980062171430920),(668,3813571725788089097428966604677465285943738412),(677,3984960646214729842773),(679,15436906723),(681,940899719710127775770143662117),(682,14227767320),(684,193520556695583),(685,1603350193599184932),(687,9298127371192272715900),(688,4807386692408058821700975837905028),(692,37385073246225),(706,162730472669201),(707,3984960646214528458837),(708,1153043564827492502),(712,563006585048694801),(715,1032512118910716580204273639445),(719,68726255525973),(725,169328750534692),(726,7895967656007152246870),(727,29964084215785844580670183920955633326053199593480),(730,193520556818511),(731,1878056575655387161),(736,307042076661112988414421516332),(741,68726725247017),(746,1648378493358686254),(748,981897982155833478),(749,138551150108828),(754,812186593374775202268337193009),(757,126451018555440),(767,187475122028636),(778,6247229765881803170348101124956166),(787,8597155632980245651604),(790,1130504673687732372),(793,17614238573113873849913672600012554271),(796,1873557925038669911),(798,8265109703064537825376),(803,77379554490087315441574048),(804,3984960646213588557860),(806,15385071001762416197637),(812,990910679572783251),(813,3800421121490753363990),(814,262463237744553761984097697801),(824,1751936540138848260),(826,1769950938648330244),(827,21475172369),(830,1823994134176776196),(831,1842008532686258180),(834,26389956968468),(835,31133566489239492101455880),(836,4612100396325907234836),(837,7248412720),(838,14499618272979467206722),(839,137454121820307),(841,8117346605888185802900),(843,99517144924293),(844,12147933332),(845,12544240880417660805140),(846,118211795869846),(848,33551491928950896100589612),(852,16980304025),(854,3514649),(855,3547417),(856,16912449632),(857,12819202210),(858,3514653),(859,3547421),(860,3383583),(862,3252517),(866,3252519),(869,15906668685),(871,1878069770264682532),(874,3547433),(875,1783483730447679532),(876,14942340130748496445506),(877,1819512527466643500),(878,58488181990143066257563435993804423212),(881,309517654545131344502293037076),(882,1391671665398423588),(884,3547445),(885,3252549),(887,3910993502292075184158),(888,104466155503782),(895,3547457),(898,756685010740740136),(902,123324010841229073163264048),(903,3481929),(904,1481740908830965798),(906,123615100264526885496700934),(907,9445872497405791477908),(908,127557644517529),(910,963850593599782998),(913,1711436586065502237),(916,13577267552997079326759),(920,3449175),(923,8707908163811694452869),(925,1540287703248683030),(926,22542404493334),(931,53332152754207),(932,1008886589873487968),(937,3449189),(938,3481957),(943,3481959),(944,75868913773947637013872855),(945,1035946675980648595),(946,14020912673430744506413),(948,1878069771338817604),(953,3481969),(954,7969822190145161576581),(957,4501446951832146821140),(958,3407913),(959,940903648830014760769889140861),(960,8449437547608159715461),(962,6247244621162274576897000062631940),(964,53332488298513),(965,1878069771338817621),(970,68915560935102388437680265),(974,1531279404348096532),(975,68726255165481),(979,887298197302730884),(989,563005485268844629),(992,8486430124843791220886),(993,562996686222655517),(1003,12545173129390964776980),(1004,990910679572848773),(1029,1153060608264356014),(1031,46733740654612),(1033,8389361709),(1035,15571026089),(1036,563005485268787285),(1037,2951794317512816099335),(1039,15385724071540362485828),(1040,15101239480),(1041,13134545706772720951337),(1047,208915598712883),(1048,118211795779732),(1049,15101239477),(1050,1603336999258464292),(1051,529893954080341093488270655622),(1053,139104194666711),(1054,17181712537),(1057,140754468700333),(1067,9445872513899271258316),(1074,262472608100405034161413668908),(1077,633894821650777292974023303328),(1083,828760199515095190),(1085,7859069664260307075112),(1088,202318528946193),(1102,202317387923497),(1111,15089828501747556081668),(1114,208915598770235),(1117,21475344429),(1118,1540287703718486098),(1119,12618036870511105556559),(1120,180326417088520),(1121,3579082725447514112020),(1123,104465954152598),(1124,1540282755446382614),(1125,8523409190731657134287),(1126,139103657509038),(1127,3416421),(1128,125906229338245),(1129,76169374120719644240347284),(1130,3468379737509561810964),(1131,3468379737509561810952),(1133,8191322759755786788996),(1134,1387155418434150425),(1135,972895731106570438),(1136,3383639),(1137,104464947290247),(1138,3416445),(1139,3121505),(1140,208915598639149),(1141,68726255525917),(1143,1071984270166614182),(1144,140753462083795),(1145,66498963579883003948712076),(1147,13209345994085242626116),(1148,1044928033289609351),(1153,1771072099553237975048),(1154,127557778710681),(1155,1387137825643929625),(1156,1387154318519672857),(1157,16980476124),(1159,1612349146651205702),(1161,4612149944717901332500),(1163,495455339148984400),(1165,16980443352),(1166,3121461),(1167,1932092070978330644),(1168,3416405),(1170,17181745321),(1171,3514721),(1172,2892097),(1173,2751668244),(1175,8080646798916378140820),(1177,3449173),(1178,101715093651496),(1179,9445872513899338244253),(1183,140752857792681),(1184,68914343085157418468565074),(1185,689132662241525788),(1186,911230263721344474257608540208),(1187,6198795141428650868776),(1188,3023207),(1189,226505905651792),(1190,262470492037476332793191841836),(1191,828760199313670279),(1192,846777897163399315),(1193,959370087072440467),(1194,1657393389731881008),(1195,1044931881915850887),(1196,228704928890960),(1197,104465953898643),(1199,959354691829022868),(1200,1139529467276009619),(1201,4612235505416387600413),(1202,23689936944),(1203,3416373),(1204,154484940881940),(1205,32039670540121858879045636),(1207,2924885),(1208,3726683702385613021204),(1209,187473242849360),(1210,1071984270166769833),(1211,1139511872942481541),(1212,1589824000480419869),(1213,131403989008559),(1214,1153060606586691772),(1215,3579082728199984545812),(1216,3514709),(1217,16980443320),(1218,124807321944214),(1220,3383655),(1221,2941285),(1222,116010826121366),(1223,1035949974516048078),(1225,1008908031625003048),(1226,2150158270771006118239079124811820),(1227,10478313637148706897932),(1228,12349366422),(1229,17181769909),(1230,3121509),(1231,55528894308372),(1233,2621481),(1234,139104060448988),(1235,139103322153144),(1237,1387137825576951828),(1238,118759604846688),(1239,127557778972856),(1240,828761849185280148),(1241,15571001497),(1242,34086538362900),(1243,887264655486353449),(1244,2621457),(1245,7969822186296669437973),(1246,65288783381671362859958405),(1247,262470492037476332793191866412),(1248,3579060207449779937300),(1249,26391030841380),(1251,1878069770868924436),(1252,15571026101),(1253,463924093771833366),(1254,216195324652494868),(1255,557138307531822040482724389012),(1257,3449161),(1258,684600476050317336),(1259,8117526774611486359576),(1261,436900846270726152),(1262,1333091880732508185),(1263,140754468847838),(1265,17181638837),(1267,2150190453584585897409895756611588),(1270,1139514621721690274),(1271,3449129),(1272,1008859098927800343),(1273,959382182504931349),(1274,128108608626903),(1275,576949881743031782161312530582),(1276,1843415),(1278,4612235510914550038608),(1279,563017030140919888),(1281,11990861078954968186946),(1283,101167217803412),(1284,125355601207437),(1285,837766848812695697),(1286,1540287703248216083),(1287,563005484933226578),(1288,1612349146651058246),(1290,3121495),(1291,3394583760612538630164),(1296,3579091739247999860806),(1297,15571026073),(1299,8818579613909146656953),(1300,762603103169222970812420751366),(1301,23623114846),(1302,563009333559525456),(1303,2891838),(1304,53332622934078),(1305,34088417640468),(1306,23623114844),(1307,563017030140936284),(1309,21475344425),(1310,138000387637410),(1311,68727664902206),(1312,68727664902192),(1314,436887649513685000),(1317,208915598884909),(1318,3579060210201847570461),(1319,3514697),(1320,15571099863),(1321,14647097636781151133702),(1322,1261037034399662085),(1324,122407650373614628820762655),(1325,1477224662940590105),(1326,972895731105652807),(1327,193520556818449),(1328,1531279404817883218),(1330,3121493),(1332,14021056788618216644628),(1333,563000536660877332),(1334,12544348967910376710164),(1335,153934379556884),(1336,1603350193733673028),(1339,563000536660877337),(1340,16980385945),(1341,103366442524836),(1342,896269656321761305),(1343,32039855025580842439712786),(1344,1031425481885720733),(1345,12148048020),(1347,15571017881),(1349,37782953658532082238308398),(1352,140751918506168),(1353,54407860551667615931891737),(1354,180326417088580),(1355,563003285439946777),(1356,3449113),(1357,436895897662758932),(1358,1135030266232430748),(1359,3579091732647842619414),(1360,125358688600148),(1361,14610298737421724516418),(1362,3800466176179530096665),(1363,208915598639187),(1364,1878069770264944708),(1366,486442092244631600),(1368,53332488536072),(1369,1477234008655208465),(1371,454916894853079110),(1372,53332488536132),(1373,141302546006116),(1375,8449599696438547423365),(1376,238710573137821704),(1377,3984951637365066612804),(1378,12987534703588656513111),(1379,2924841),(1380,846777897163571333),(1381,756695457309204614),(1382,1153060608130384091),(1383,8449622214436684669076),(1384,436887649513578516),(1385,7268454064788658061332),(1386,9335047913926496157736),(1388,12617949348),(1390,92368640614409),(1391,8486502193434690511054),(1392,3579082725447514095624),(1393,12752167062),(1396,3394583752915957219336),(1397,3579082729299630088217),(1399,454900949316927529),(1400,8264843990133075779605),(1403,1134975281656963095),(1404,1265559329550417942),(1405,127557845819545),(1407,1787965337627672585),(1410,12544348967910376710169),(1411,2621631),(1412,279249566853939220),(1415,140754468847806),(1416,193522435891285),(1417,126457864577158),(1421,4612140935872332218436),(1422,238718269719232532),(1423,62870636653085369849487502),(1425,1878069770264682516),(1426,1589839394112970772),(1427,1134975282328625239),(1428,7969952787935406104593),(1429,122060220833990),(1430,360326454774513672),(1431,8449599696438547349637),(1432,124832438024648248009474088),(1433,140752589611192),(1434,180324604780561),(1435,12544348966810663755796),(1436,2150128559605231334346751075393563),(1437,860291444757594268),(1438,140752589594808),(1440,117657945956485),(1441,262463237929012188375112933380),(1442,14647012049144898576388),(1443,12617949317),(1444,1013430327178879174),(1445,69521167678161807784345734),(1446,563005485268770898),(1447,954810955395702807),(1450,1062975421307985957),(1452,33249260460539738727956502),(1455,42540407589477549259031706479166587036),(1458,1860043277261791270),(1462,1612349146651181143),(1463,563005484463439892),(1464,3800443658184345960468),(1465,65288783476258500376731781),(1466,1612356293946564678),(1467,15101001881),(1470,8560320698774942154901),(1473,208915598884965),(1474,1612356293946564646),(1475,131407076188334),(1477,101167015452695),(1479,1040435979876712623),(1480,1035945576267300947),(1481,950360688592978068),(1482,1022420481855627428),(1483,1477288985041903641),(1484,1153060608868475070),(1485,76473819383094722090934476),(1487,140754468593854),(1488,1040432680938946695),(1489,54500497985454437489163651991176626182),(1490,101167217893526),(1492,29058646064),(1493,1261054628464893974),(1495,1612345298226176038),(1498,4612240021110173220910),(1501,1261055726097432583),(1503,3468379728163712974868),(1504,563005484933038128),(1506,1135032458745126981),(1507,563017030140936221),(1509,77380587534779240031101138),(1513,15101264053),(1514,544749234551770163685759361172),(1515,15385147566807594008612),(1516,12544240884268098887705),(1517,180326417072136),(1518,3579051200253008257049),(1519,68726725288028),(1521,26389956952072),(1522,1603340847884836949),(1523,968382781602914387),(1525,202326179414064),(1527,64079746868077093224218708),(1529,1585320401255964703),(1530,3547177),(1534,1261054626988498963),(1535,3547184),(1536,6510329897),(1537,1612345298024325127),(1538,8117540287063797440669),(1541,8117540287063797440645),(1543,1914085373479559176),(1544,12101519022650443505689),(1547,1324083581899038729),(1549,16980287641),(1550,140751918243993),(1553,208915598639163),(1555,1013431426018943123),(1556,195720251220004),(1559,1603340847884836932),(1560,1153060609605869661),(1562,108312969494662),(1564,495455339148968016),(1565,21475319839),(1571,9335034403677772824780),(1572,623989487689483388551901184148),(1576,544759509646401568347849367685),(1577,233653603672112),(1578,170158797658472577358491870530887147896836),(1579,360326454774497288),(1581,15571099832),(1584,563005485335937092),(1586,8412688192243149996164),(1587,1139536062198382754),(1589,1026940575633998021),(1590,68916815471344631917691028),(1592,120960709206164),(1593,774712055513161878),(1594,53332622934064),(1595,16980476092),(1596,12147040281),(1597,860279341270245384),(1600,117110136406149),(1601,1657393389127729200),(1603,1585335794821480533),(1604,1585335794821480477),(1605,21476401169),(1607,633901773896604306773737439446),(1608,3579091732646768836616),(1609,959366236432547868),(1610,1950106469487812616),(1612,1540282755445891091),(1613,8449568153646822473861),(1615,3579091739247865643028),(1618,235851754487900),(1620,999917878962077831),(1621,12544348973408069525524),(1622,64382089111547529435299997),(1623,139103792013525),(1625,12544348966810663755801),(1627,7859141737249454194841),(1633,25569353825),(1635,193520556802065),(1637,131407076188294),(1639,14966907031),(1641,140751918268569),(1642,139103322169528),(1644,15101264056),(1649,1711563579859968068),(1650,3800466180030908203016),(1651,7969822200040766210183),(1652,563003285842878486),(1653,1157547712130105494),(1655,981901280825409620),(1656,999917878962176153),(1657,563003286044246099),(1660,7969961814927749488775),(1661,3579082729299630088214),(1662,59380138213393),(1663,69521204589670402033369222),(1664,1603336999258398788),(1665,196819494387791),(1667,495449291499372592),(1668,3726679202636424151060),(1669,1049447026616762533),(1671,7969822190145161560199),(1672,4612122919274464075798),(1674,8412674663849263308932),(1675,68915560935102388437680260),(1676,6198813158030546354216),(1678,1585320400987488287),(1680,972895731307823254),(1681,7859128219301800099880),(1683,195719848419405),(1684,8486358059002610696360),(1687,56826646987983072070380302455355416580),(1689,10330568516986596392967),(1690,9445732866023583219874),(1691,3800484189481279455252),(1692,180324470562833),(1693,42540427881791579919349884147113296024),(1694,11363433067675876753413),(1695,1648378493358686247),(1696,8449437547608159789189),(1697,972895731307823239),(1698,1603340847884836900),(1699,8389402701),(1701,762603104460553606615871422470),(1702,990910679573217413),(1705,1878056573507805204),(1706,3022896),(1707,1531292599292960835),(1709,12544222866020157857817),(1711,16980492510),(1713,7969880750134456926341),(1716,196266382622740),(1718,972895731106570390),(1720,3210102802479491235860),(1721,16980361406),(1722,972894631594926228),(1723,6198808653876867432469),(1724,68726255525980),(1725,1040450275608510671),(1726,1261055726500126728),(1732,15571099864),(1733,806241651421102225),(1734,999917878962176135),(1735,8191327264457945718919),(1736,122060220833927),(1738,972895731106242695),(1740,140753059455189),(1745,153933305790481),(1746,1153058958997176526),(1747,1139528917520195737),(1748,1130525566757953671),(1750,1008928926910300366),(1757,108209708004950944006864902),(1759,2695489),(1760,16980312248),(1761,15369699497),(1762,202317522141225),(1763,463924094242054211),(1764,140751784050841),(1766,13209409048328652177495),(1767,990910129816969369),(1769,1585320401323089951),(1772,101166211055763),(1776,117110136406173),(1777,9445746363622755115089),(1779,126035018141776923609833493),(1780,119311306506264),(1781,126457663250599),(1783,1878069770600489028),(1785,1153060608801079458),(1786,77380587633858430155210914),(1788,6789217068525815013509),(1789,16040902799),(1790,138551150149807),(1791,7342632901535245418628),(1792,119302783664152),(1793,454892702174224404),(1794,32039855016569794759639046),(1796,8781695141205238923414),(1798,8412679160296561352741),(1800,2150158272886700134584118252052486),(1801,103915929854108),(1802,202317522280496),(1803,1008926177124515936),(1806,122060287959187),(1808,954848886466486293),(1809,562997787881807901),(1810,125906699329705),(1811,119687567288493311217205314),(1812,855778498543108246),(1813,1035947775090065607),(1814,1126030763625906338),(1817,10920927384338698674184),(1821,446468079719961639672241948649216935002116),(1822,1612349146651090995),(1823,1616848897383784530),(1824,3800484193329906098217),(1825,1477237308465479748),(1826,940872212810579066202964213789),(1829,8296352310013454361379438493581316),(1830,8191327264456402321558),(1832,3468379745757778141209),(1834,13134545706773861802025),(1835,756652568838610967),(1837,59378997116976),(1838,1711436585126027349),(1840,1333091880732491801),(1842,202317387923473),(1843,7859159753297432559769),(1844,25502392427),(1845,262470492037476332793191866414),(1848,1387164214124453908),(1849,8264956580677139873888),(1850,1441321209106374676),(1852,1031444175731146949),(1857,119688268305299409180672066),(1858,1783483730783207455),(1864,1076464776895651990),(1867,51682885181447),(1868,17181638825),(1870,233653603762224),(1871,981897982156013608),(1872,108209708004949294739423255),(1873,59243416400319521383055493),(1875,8264952076524132671509),(1877,22541666271240),(1878,1540278906819698695),(1879,1603338098971279396),(1881,8412399899736201928725),(1882,8412526029114077519893),(1884,586850077585052796939236704402),(1886,1153060607727730850),(1887,1139534415682355357),(1889,53332152754201),(1890,8264848494286016135264),(1891,10330568523584068886553),(1896,702609372504858647),(1897,101167217688724),(1898,101167217672215),(1900,127004935659667),(1901,11275468849),(1902,1657381293090275375),(1906,10330933333846187515924),(1907,15975637020401310310420),(1908,2535563671855448907461402336337926),(1909,17181638809),(1911,9445872503451293073565),(1913,8265100695865148883040),(1915,3726481016211514793992),(1918,756658070088245288),(1920,105016045478050),(1922,62870489056614781230874760),(1924,3579091732647842619412),(1925,116011228922022),(1927,1540353673946251286),(1929,633901773896604304574244364498),(1932,77380587498748243787415740),(1933,13209409119247152169047),(1934,6641530511650326749316),(1935,9445746394416664928416),(1936,17181614233),(1937,1333149062249390116),(1938,77380587534781988810170577),(1939,262470492037476332793191866409),(1940,7674566190327676338225),(1941,12987264485961411256360),(1942,1612345298226176079),(1945,123323420585954960468361245),(1946,4462664967282427803512542579458180),(1947,99143871148965503710101574),(1948,15089733919008555704326),(1949,1589821251701121029),(1950,9334863232799689334808),(1952,12101528030948404568089),(1955,10330933367934202216473),(1965,972894631259168916),(1966,1843353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753221 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1c10c829b0111 0xce0f982f70b32 0x1ac409f86cf0d4d 0x18c55881b70f92) (w 0x12b4019824d043e 0xdb476c849508a6 0x7cc17b8013069e 0xe941b88599102e)) (q (w 0x7341e340338946 0xcc00140379682 0xdc1a780b91362 0x43c716898318b6) (w 0x17c23886010c0e 0x163470488ef199e 0x7cc40b803112ea 0x1664009800d05ee))) (q (q (w 0xce53283a68063 0x35c326870b17b5 0x2f9a01bc06d06be 0x108423c404186e2) (w 0x1eec507837109f2 0x352a02bc4bd076a 0x105c2a240599776 0x2460738ab280bf)) (q (w 0xc4a052c79f0005 0x2a62168c6501da 0x2a46b180fd1061 0x10b4248800d07e2) (w 0x1e7c7ae87bc8153 0x2ee0188bd30006 0x3ac1c38ba10215 0xa060c2a701f6)))) (q (q (q (w 0xbe466c40c397a6 0x2ee00680bb0f96 0x343e584c9141d 0x124c24487c70846) (w 0x39e05d848d0aaa 0x97c0db831915b1 0x1d9c69f85d5040a 0x75c2f883e50d1a)) (q (w 0x69400986cd0ede 0x4263de82930f9e 0x156c06281b71505 0x4361ad88cf138e) (w 0x283c26384b50212 0x1ef405284230b66 0x1f2c3e380e70f6a 0x123424984890aaa))) (q (q (w 0xc4006856f0176 0x17f42fa830c8177 0x16e02d82b881cf 0x4263fb891f108d) (w 0x16cc06d80e716dd 0x536288848681cf 0x1abc0a68ee5108d 0x13843cf80130f26)) (q (w 0x1b9c4fa810882f3 0x18d42fb82b91b12 0x12343cf85b302f2 0x15a40ce87a08213) (w 0x31ac08b83c90a8a 0x123433683db0fee 0x211c1aa842f09c2 0x314638844f08aa))))) (q (q (q (q (w 0x211424684e10212 0x225a084c79f01ce 0x4dc087811707e2 0x20144d186f91532) (w 0x3534227810b018a 0x1dc270848d0cb2 0x225c133880482f3 0x5e603b8179085a)) (q (w 0x5e444580db1255 0xc400681091096 0x1f6468b41098176 0x12346f084e1020a) (w 0x2f520bcc2a705e6 0x2c0048837095a 0x108c5078f471a2e 0x1a9c0ce8005108e))) (q (q (w 0x21141e0810d0f42 0x4c15381331096 0x9f20bcc17905e6 0x1be44f78f23033a) (w 0xc645c7832d1476 0xb243ca81b71412 0xbcc00982a71506 0x3141498b0882ff)) (q (w 0x43c166820f065a 0x5e40bf82cd1742 0x42400182f3054e 0x2ec0998031001a) (w 0x13240198bd88213 0x270a0bcc5b30067 0x234c0db82e503c6 0xa9c179862f1506)))) (q (q (q (w 0x314495417f8526 0x5fe05d810902fe 0x21120c0cc7b05d1 0x1f6c2d988330066) (w 0xc4006817f1096 0x162019c1090176 0x232c0a2417f8512 0x164423842d029a)) (q (w 0x1abc37483410512 0x2104427848d0dfe 0x1ab4763405981a6 0x10b437387f7108e) (w 0x17dc256844d0572 0x338c31a863b06aa 0x123402c87590f26 0x212c3ed80d30b66))) (q (q (w 0x5363cf87e880b3 0x1640a680d31255 0x2ec0188013001a 0x16601980030212) (w 0x222a05dc1af1089 0x2ec3cf82930f86 0x2ec0a687da8177 0x424019800300b2)) (q (w 0x185a019c031001a 0x1f9202cc48913ea 0x221a05dc7e3016e 0xc6c44b83170866) (w 0x319c001827100b2 0x29e40188013001a 0x16601980710cde 0x3982084c9f5195d)))))) (q (q (q (q (q (w 0x38346a982930d9a 0x42442388970f8e 0x54c4f180c50006 0x19bc02c848d07aa) (w 0x34019807114f2 0xcdc5c740338062 0x42611c83aa80b3 0x2a6009812b0151)) (q (w 0x13b44b08d4d0211 0x42415789f6829b 0x3b0c44b41878472 0x3b0c44f41ad8f3e) (w 0x28444b41ad835a 0x28600181ad04e2 0x6b600682f305f2 0x1f1c3cf82710fa5))) (q (q (w 0xbe400681ad0f96 0x38ea0d6c2f30006 0x1d9437741b186e6 0xd0419d8d7d0b56) (w 0x1bfc35786e911ca 0xaec0d887130e16 0x12c42d98037081a 0x22d437741d79af2)) (q (w 0x23941a0833b1afa 0x1c4c38586ff0d5e 0x25a409b41f38b66 0x6c408982a50192) (w 0x10340eb81c103e6 0x35e425885b3006e 0x17c407180648363 0x23943b9874b116a)))) (q (q (q (w 0x38e35386ab0d5e 0x4d457f84d11545 0x5fc1a041358192 0x1943a586ff0dd2) (w 0x16cc01b813b115e 0x38c4b38e70806f 0x6c409a80370d4e 0x16cc6bc8d470962)) (q (w 0x10340498853006f 0x210442587bd108e 0xc400681ad109e 0x196179800305f2) (w 0x3142aa89b71061 0xa4c1ad8aee8127 0x24e149809301c7 0x1f2c179800300ca))) (q (q (w 0xc417c87bd001a 0x6b626e869a82ff 0x1ef43e5817f133d 0xc17c8031001a) (w 0x380c001417f85e6 0x197a0d8c17f05e6 0x9940ebc5170bae 0x3bbc20f864509b6)) (q (w 0x340d886690c4a 0x3a7a0d8c0650026 0x107c32284db03ae 0x7ce33486251dde) (w 0x19401880130362 0x136c0eb8cee8363 0x1894777841f0c8a 0x4c0d880db0cd2))))) (q (q (q (q (w 0x5fc03282f30006 0x75e2d88c768363 0x267c44584a70fd1 0x8164bc8a3483f3) (w 0x7e442287db097e 0x116c0018031001a 0x6c6179817f0362 0x53621684850299)) (q (w 0x12746bd8ad51795 0x6c4242842d0cd2 0x5fc0328031001a 0x7e647587da8363) (w 0x31c46a6810901e2 0x2f7a078c42d090a 0x16cc42280f1095a 0x3c64258853152e))) (q (q (w 0x121c06284f90561 0x1274078410998e2 0xc032817f0362 0x846006803105e6) (w 0x43c54f8a5d1659 0x29f210fc0770a6a 0x8c62c48481065a 0x22c2126c45f1115)) (q (w 0x9361268a970866 0xc400680f10422 0x5fc03282f30006 0x16465640658362) (w 0x21120bfc2a70026 0x23ac3ed817f0b3e 0x214c42580f10006 0x5fe2428dc081e3)))) (q (q (q (w 0x10340f98bdd0fb5 0x3c40bf884506b6 0x214a078c84b0026 0x2a42aa805705de) (w 0x212c07887bd0916 0x3c60328031001a 0x11fc305813d19a5 0x334a09ec0a308fa)) (q (w 0x5fe1758e4d0caa 0x1f4a09ec065027a 0x6c63e580571b82 0x89423e80a319d5) (w 0x1552051c42d1522 0x3409e80a30362 0x24c0d6413d80ca 0x319c57780028127))) (q (q (w 0x3c401880130526 0x1f2c22b8e0106b6 0x6b609e848b001a 0x1eec1da80411699) (w 0x38043e581ad0fa6 0x115c006813d0916 0x4f62cf87ca8083 0xe405281711505)) (q (w 0x4f63e5813d0aaa 0x5c622b8de91b81 0x5c42aa82930125 0x4bc11c813d0fa6) (w 0x10409587cb00ca 0xa049c0f1001a 0x4f43e9809318ce 0x104095812f0472))))))) (q (q (q (q (q (q (w 0x3c40188013001a 0x4ac0608ed28083 0x1de418e89448127 0x1b543f1874503ee) (w 0x303c1268603131a 0xc10f8e331dee 0x31e4149840d00ee 0xa051c0130146)) (q (w 0xfb4445413d98f2 0x182c00b40a38146 0x31e42068eb5043e 0x10843ce41718266) (w 0x187449089f7018a 0xc38582a71da6 0x5c420684331822 0x3403280410146))) (q (q (w 0x10cc09e40a381e2 0x8c20b8c0f10082 0x5c27c8abb0c16 0xc75a8c91152e) (w 0x5c463c840d00ee 0x10409980f1001a 0x1de4777894482e3 0x1d143f186690c4a)) (q (w 0x303c77b824d0daa 0x103403b80031c66 0x5c44458c790526 0x4c00680a3090a) (w 0x1cf2051c04101e2 0x32020b8c10f037e 0x10b410f41ad8072 0x10340b8888b090a)))) (q (q (q (w 0x28c0208c790006 0x7aa0b8c0f1001a 0x2c2448181b9009a 0x2014149873d15a2) (w 0x4f406d80770866 0x115c0f4856f02e2 0x34051810f0082 0x45c1a1404181e2)) (q (w 0x10409980a08147 0x1552050c00d0566 0x3702078c0b702a6 0x5c62aa81531c02) (w 0x30020d8c79f113d 0x6c43cf81eb964e 0xc4032804102e2 0x34720b8c0a1001a))) (q (q (w 0xe7438788050e8a 0x7ce248845506aa 0x343c09180810215 0x6644af808182c6) (w 0x7ca0fbc0f90922 0x1ebc03a8789095a 0x5443f480f903ee 0x225c14981531162)) (q (w 0x10342aa81710f96 0xc403280410142 0x2040ae40a1801a 0x225c3a388048103) (w 0x7ce1498aee82e3 0x10405080e302e1 0x17e409840a1801a 0x54c18d413192e2))))) (q (q (q (q (w 0x35544404171908e 0x1f6c0fb87a11db6 0x103401b421191d6 0x210442782110f7a) (w 0x1040b88853108e 0x34050884b00ca 0xacc54940378062 0x18ec4738dd28423)) (q (w 0xdc42284bd0fee 0x211c0b888530b66 0xc400680a11096 0x16418c40378082) (w 0x2d1c42988eb0fb6 0x4cc11983cf01e2 0x28642582a70026 0x3c63de849f0fed))) (q (q (w 0x3c44228cad03f1 0xa9c633805910a6 0x211c05088471096 0x31437140a18026) (w 0xa9c56c82c9036e 0x173c793895481e3 0xf8427c84fb0cce 0xc0c61484611192)) (q (w 0x18b40db823f021e 0x2a0c4d88ed3063e 0x32ac21e80c506c2 0x24cc3a987731aae) (w 0x1e1c3c6878f11c2 0x16cc07883190c76 0x3c625e8423054e 0x12f421189411da5)))) (q (q (q (w 0x5c6153805901e2 0x32ac49087411589 0x3140b841f9897a 0x16400980f103f2) (w 0x542078c007054e 0x1fa40b8c293081a 0x87e47587b483f3 0x199a0fcc1f918f2)) (q (w 0xb9454e8dad0b06 0x26cc18f862d0fb2 0xbc407f8d150922 0x16409c8cad03f2) (w 0x4c63380f1054e 0x28c40640f18142 0x2840788469081a 0x1dba078c01318ce))) (q (q (w 0x1f9444e84c517ae 0xb240db8319081a 0x16cc3e380c11506 0x3c444b889f18f2) (w 0xa9c0508c6700b2 0x19402080370006 0xcc0188013001a 0xd62d98034806f)) (q (w 0x173c1c88f0f0ccd 0x1dbc1038955113a 0x78c01a86cd0e5e 0x28f454182e5036e) (w 0x43c6fc80fb0d66 0x15bc1198e73079e 0x16445085b30026 0x1064248293054e)))))) (q (q (q (q (q (w 0xa4c73080350d99 0x2a0c062834a80b3 0x1043e48059036e 0x10642482931142) (w 0x225202cc32d041d 0x8cc1e740418082 0x54c4444065854e 0x225402088a9016e)) (q (w 0x26bc0d681868083 0x2c22050c485085a 0x4ac19687c915e2 0x2e945c78293021e) (w 0x4c5a3897713da 0x3060508889054e 0x19406280170f91 0x212406082391a2e))) (q (q (w 0x5f200bc041054e 0x1f22032c35b021a 0x5c35880650126 0x10422b80a11112) (w 0x212445288711142 0x212445080a5002f 0x212407188a08083 0x1ac2032c0170006)) (q (w 0x2a444a81530f3e 0x228400b80031092 0x3401880651112 0x102049c0370066) (w 0xdc019800d0062 0x1f9c069899e8083 0x22a41388895029a 0x222404987c90082)))) (q (q (q (w 0x228400b800300ca 0xcc01b8849001a 0x20c444440178062 0x2bbc0628ea706aa) (w 0x22541498003133e 0xc3cf88a904e2 0x212400b82f905e6 0xc401980371142)) (q (w 0x6fc0984017801a 0x13bc677403186b6 0x4045f7403389b6 0xa4c4aa40378fc6) (w 0x2dc65580068083 0x24e24c81ee80cb 0x1132050c3051299 0x27f2052c42d090a))) (q (q (w 0x1e2a054c4b10c42 0xf444440c18b66 0x137c7928544807b 0x641178c4681c7) (w 0x138c26f800f002a 0x3c63a387b6801f 0xd2080c42f125d 0x23942d987690aa6)) (q (w 0x4361ad8844806b 0x2e4a098c6691d79 0x4e660581070fb2 0x135400ac0150bb1) (w 0x225a0a6c4e5184e 0x6400a4153853a 0x660ce805e802b 0x1c2c20183e10725))))) (q (q (q (q (w 0x1bfc583405f8ede 0x191424d801482fb 0x61e3128669083e 0x242c75e85c3061d) (w 0x520d6c66f104a 0x25aa0f7c4db09de 0x13a400a41f99a4e 0x2a5c443420789ae)) (q (w 0x32457f422f912a 0x2bfc09f4231827e 0x6a428680148467 0x199200cc0190a7e) (w 0x122433686630ec2 0xfcc5af424d8a22 0x9646d2865f074a 0x97e17e800284a7))) (q (q (w 0x23943b4801b0571 0xf84487401b92ce 0x397426380290d42 0xa62d9863b116a) (w 0x6a132c54918c1 0x6e2d988e5105e 0x2122138c66f0c2d 0x29b4003427d9b12)) (q (w 0x3b9c39a4281816e 0xddc2118e5708c2 0x3a7a14ac017109a 0x1e8456582730132) (w 0x144c286852f0a62 0x1acc69a8da3041e 0x278c54182a71362 0x31406d800305e6)))) (q (q (q (w 0x118439a86af052a 0x108c408866d1cae 0x1ef400b884d06ee 0xa761288736852b) (w 0x122400b886b1655 0x5c28682588563 0x16cc2dc8f3684b3 0x81c73c80a48577)) (q (w 0x237c1fb89de8583 0x2b2400142c38a2e 0xb361bb8b308593 0x3a7a169c1050005) (w 0x8ca16ac4251ada 0xa2c3fb8b4517fa 0x1bfc35788e50ee6 0x1d2c3a087451e76))) (q (q (w 0x1ef4145c40d146a 0x213442788410916 0xb5e42284bd002e 0x213442788410515) (w 0xa2e42984bd002e 0xbe404042db908a 0xbb663a8edb0332 0x393423f80611695)) (q (w 0xbb2030c12b19e2 0x182c6ca844b1a32 0xb9c17580030542 0x18427c8655118e) (w 0x12f400b82f90256 0x3bac3de8853108a 0xb6c3de885305ae 0x5260a4800280c3)))))))) (q (q (q (q (q (q (q (w 0x13e42628ca50949 0x21ec07c8d910fb6 0x35d40628439128e 0x214c0308485085a) (w 0x26ac144878485b7 0x19c37f86e90682 0x149c648874b00da 0x21044c7840d09f2)) (q (w 0x3141d28017109e 0xbb6242842d1aea 0xec402cc0590675 0x41469187db098a) (w 0xb6c3de82ed0006 0x184242842d1aea 0x2a64772410590a6 0x1ef402c88470df2))) (q (q (w 0x10e406289471a46 0x43c34c40598006 0x238464c802085b7 0x28ac3a5873f0d5e) (w 0x16416d8ce9109e 0x5c4268003076e 0x211c4298efd108e 0x176c6944021820a)) (q (w 0x342c22a84eb11a6 0x399c65b89b115f6 0x1ef424889351eb6 0x16400180170042) (w 0x2bfc1244021820a 0x118c1548aa30c6e 0xedc427884109a2 0xc52124ca0d06ee)))) (q (q (q (w 0x295456086ab0056 0x2a8c4578aff01ae 0xedc42788410746 0x22fc20083488057) (w 0x28341bb82490056 0xb3a124c017109a 0x2bfc52a42a98962 0xe8c55188af059f)) (q (w 0xbbe27f85b485db 0xbbc55182ed0465 0x1e4c3c886af124e 0x213c4208a0d0492) (w 0x21341bb82a9076e 0x4d409f4233802e 0x44c01542498276 0x1abc39f82ef0492))) (q (q (w 0xaa4119873511c2 0xedc427884106ee 0x14e2015c017109a 0xd042fe82a304c6) (w 0xae473a84b10676 0x259c59188e10dfa 0x8ce35386a50d5a 0x13ec27f82450141)) (q (w 0x32244cb817504c6 0x1d0435a833b0682 0x131459184a50dee 0x212c2a48b1a8143) (w 0x11541aa836506ee 0x1f6c07c824589d6 0xedc42788410142 0x1ef42488017109a))))) (q (q (q (q (w 0xa143fb42498056 0x188427d8bc685db 0x33406e82ed068e 0x5c426884f098a) (w 0xbb412287da85db 0x5c42683b7018a 0x92401587bd0922 0x4144298021108e)) (q (w 0x1fdc76a8cfa8043 0x12f42118003126a 0x211c010884510a6 0x18841a3402b820a) (w 0x1fdc2808285146e 0xac53580cf01c2 0x5c42683b7109e 0x844228853097a))) (q (q (w 0x2c42015c105108e 0xd1c23088e10e7e 0x285c67480d90196 0xac3de8a9305b6) (w 0x5c42683b7109e 0x211442984bd0846 0xae08288470042 0x19449087411e55)) (q (w 0xa065c847097a 0x31406540d981ee 0x41401088450056 0x24c644402190a6) (w 0x29ac00180f70fb6 0x23843a08791117e 0x1c8449089810dfe 0x108c25e80650e56)))) (q (q (q (w 0x5c42688531082 0xefc0bb402b818a 0x12943a086b50a52 0x1f6c26280a11646) (w 0xac422894701f2 0x314429884f1082 0x35b428a8e9e8057 0x10b443d8d8d0252)) (q (w 0x145c6c74093908a 0x1c1409484251d3e 0x29ac00180fb01d6 0x211c2458093097a) (w 0x31401088530056 0xac14587bc8057 0xcc40c786dc8127 0x30ec1a08175051e))) (q (q (w 0x1bdc3a086b50676 0x12b424b8b23094a 0x40c6a687db09ea 0x4bc69187050006) (w 0x146c42788410172 0x843fb842d018a 0xb544298093108a 0x840498845085a)) (q (w 0x28657180028127 0x14044da8bbf065a 0x1fdc0628847022e 0x8cc2608b228173) (w 0x210402c80f78d4e 0x211c00b884d109e 0x16606280cb108a 0x16409d810f0171)))))) (q (q (q (q (q (w 0x121416b4059818a 0xac3de80590126 0x145456f402b90a6 0xdc455c4059875e) (w 0x16474f842d11be 0x20c41aa8c71095a 0x840158061090a 0xa9c0014021802e)) (q (w 0x24e155800280c3 0x2e4c30e85631a2d 0x113c30584550272 0x2efc09a88d68173) (w 0x41611981408197 0x32e26083470195 0xae2094c2f919cd 0xd041318e75132a))) (q (q (w 0x12c451b41358676 0x90c74241398c42 0x294c5188c7503b6 0x29ac2118cfb023a) (w 0xb6c072418f897a 0x140400b884d0006 0x213c42080ca83b7 0x32409c8017109a)) (q (w 0x2baa065cbbf01ae 0x140408b80cb19e6 0x21341bb82848197 0x1672119c7f7002e) (w 0x4a44d98705157e 0x113c3ed860b0862 0x124411984ad098a 0x63c42280cb0f7a)))) (q (q (q (w 0x21043fb850103b6 0x844238017109e 0x39d2015c8530056 0x1e4c53440cb81a6) (w 0x62c115418f8e56 0xcec09d8289060a 0x1abc37f88130682 0x5da0c5c6b702ea)) (q (w 0x5de264818f0d6e 0xa0e5c1cb0005 0x231c00141db8596 0x8ce17980028457) (w 0xa07fc0ff0005 0x3ac00140ef81de 0x3ce079800281d7 0xa07dc0fb0005))) (q (q (w 0x7440014107820e 0x90e159832683a3 0x7720e9c1d30005 0xacc0f041dd8566) (w 0x916191800283c3 0xa124c3210005 0x2b64001428594f6 0xa9e18c80028517)) (q (w 0xa155ca830005 0x234c00142cb9336 0xb5e4f6800285ab 0xa16dcb730005) (w 0x2e5400142ed8f02 0xbce34b800285df 0xa17eccad0005 0x83c00143039926))))) (q (q (q (q (w 0xc1e5408002841f 0xa184cd410005 0xacc6fe430d983a 0xc5650380028627) (w 0xa18ccde10005 0xacc709431f91a2 0xc8e1598ea68643 0xa193ce250005)) (q (w 0xacc59d433592a2 0xd161598f3c8687 0xa1a3c2b31a75 0x278c00143498952) (w 0xd3e15985608697 0xa1afc2b31e39 0xacc1854367920a 0xdb64a980028617))) (q (q (w 0xa1b9c2b308b1 0xacc25b43819da6 0xe4664d8002870b 0xa0d5c2b30355) (w 0x2cc0014215842a 0x26e159809a8167 0xa17fc2ff0005 0x272400142f185e2)) (q (w 0xe9e2348002873b 0xa1d5c3ad0005 0xdc001432b8656 0xace159838c806f) (w 0xa1c6cc050005 0xe1c0ac40038172 0x5c44640b985ea 0xbd6774844082b3)))) (q (q (q (w 0x2f621d6c0d71a79 0x16c42568be512de 0x22621d8c6430c8a 0xa21dac159016e) (w 0x7042fb82b9123a 0x6c3b7875d056e 0x4dc60b80468053 0x352c36b8c030d8a)) (q (w 0x18d43c986e911ba 0x16cc1a082890052 0xadc0e0854901b6 0x6c3ae86a70dee) (w 0x11e24789ce8053 0xede617899d0885 0x2f1a1dfc0fd165d 0x239402d43c18bea))) (q (q (w 0x2dc003405b92ce 0xf1e2888646800f 0x1f5a1e4c4bd0291 0x1dfa1e7c9671242) (w 0x12f40c143d1836e 0x16cc0c143d78b66 0x13f461d86a087b7 0x179c0e088010a4a)) (q (w 0x1d4c3b989270aae 0x1e343c787910dfe 0x318431d83590f26 0x10342d9854910da) (w 0x3d7444a8dc3112e 0x1eaa1eec0171132 0x1f940fb80f91652 0xf5c44383dd098a))))))) (q (q (q (q (q (q (w 0x225c1808f5d112a 0xf7600b88991b86 0xc041ee8dc1113d 0x225c2cd898287bb) (w 0xf0c4bf889f06b6 0xf0e06f84bf081a 0x2e40ea84ab1d45 0xf8625e8199010e)) (q (w 0x1a2438e81b711f1 0xf8406280f501d2 0x12f41eb88970b36 0xf0c3f280171132) (w 0xc041ee81331c02 0xf867ae8895081a 0x7c41748d8b042d 0xe1c05c80e90e3a))) (q (q (w 0xf960cc8087104a 0xf9407a8ad31d45 0x342444b43ed810e 0x95c63b43f183aa) (w 0x255c2cd81e1064a 0x7c417482ad1416 0xe1c05c80e90e3a 0x66441283ed07e2)) (q (w 0x380404383c30fca 0x103418083dd0266 0xf8444f8f5d112a 0x9ac1bd81f887db) (w 0x7e61ad8ab714c2 0x233c4c1859b112e 0x38429487411242 0x4cc700889b07da)))) (q (q (q (w 0x2254206830107ba 0x227c00b88991eba 0x1064139426b87c2 0x25447983af0752) (w 0x664005800901ea 0x7841168df48017 0x282c4ab859b0c1e 0x238c1748605055a)) (q (w 0xf94074871d03e2 0x12b400583870172 0x6641f0889f04d6 0x209404383c30fca) (w 0x38041808f5d112a 0xd3a005c13307ba 0x190432285c91e02 0xc04159860f10ae))) (q (q (w 0x255a04ac8e303e2 0x2542cd821b053e 0x238c17486050c12 0x27204ac30103e2) (w 0xabc17481ed063a 0xc0441280950e3a 0x380425e889f070e 0x12b47ae88950266)) (q (w 0x260a04ac3dd0016 0x16b415782e90426 0x225425e889f012a 0xf7470083011eba) (w 0xbea04ac3870266 0x24845548a6106aa 0x331c2fa85b10e82 0x2e620789ff145a))))) (q (q (q (q (w 0x33f42d8822718e5 0x225400587ab104a 0x78604a83871eba 0x225c2cd81cf0171) (w 0x1d044908c7314c2 0x227c4ff8cc70bea 0x20941c3809503c2 0x103c09983dd1c02)) (q (w 0x3d7444a800b0f56 0x166c0ea80b8812b 0x1d044908a61112e 0x12f44ff8cc70bea) (w 0xc946f940b9881e 0x16c42e7866918ee 0xa5c4128cfd1a0e 0x225c27c854a83c3))) (q (q (w 0x242c2cd8ebd0b62 0x226441289830cd2 0x227c0f084ad002e 0x380418080950172) (w 0x1eac207813307ba 0x2e7ae88950016 0x380400583c30fc9 0x3d7444a813307ba)) (q (w 0xe1c4a7400b8602 0x25603080fb0756 0x25417983870701 0x3002005c3010016) (w 0x136204acd5f09f2 0x2542e78d071862 0x22543348625081a 0x2c42382931eba)))) (q (q (q (w 0x2e120f0c89f0173 0x16e44f386210d42 0x308c31b80e1019e 0x12f459188130b96) (w 0x1bdc47286f51312 0x4a4045421b9346 0x275c1df8f350c16 0x18dc0cc80f9095a)) (q (w 0x17447228bb50fca 0x103470a889d0ba6 0x1dcc10d88871c02 0x225c37b86fb11ca) (w 0x209444d81b11346 0x3d7444a813310da 0x18bc14980171132 0x22e005884703c2))) (q (q (w 0x3fc1c0831f070d 0x225c03081488363 0x3fc00184ad0362 0x5c44c81331bd2) (w 0xcb45e041b18016 0x1840a4814305ce 0x211c14980171132 0x6c444384bd0016)) (q (w 0x3d7444a81e10116 0x10344b285288287 0x211c14982ff065a 0x3d7444a84bd0016) (w 0x6c44438143112e 0x22e17c81e10116 0x12f453585971bdd 0x40432c809a8287)))))) (q (q (q (q (q (w 0x221c70081f701f2 0x225409984ad097a 0xbe444f808b1eba 0x7dc10d88868137) (w 0x1f9404d87890f56 0xbe4206829302a2 0x21b444d80b9113e 0x3d7444a80171132)) (q (w 0xa04dc00b108e 0x12f44a188871c02 0x225409984ad098a 0xe17c800b1eba) (w 0xc7c70083c9112d 0x226409982db01f6 0x225417c808b002e 0x22e04d80611eba))) (q (q (w 0x3fc4438ba9031d 0x8ac1c0832d018a 0xbe4001808b070e 0x2c42382930136) (w 0xee43c2400383c2 0xae40dc81bd0bf6 0xa1c76e400b857e 0x26e079810a8117)) (q (w 0x2dd205cc1e51451 0x3ee31d86370bc2 0x23844c48a1108b9 0x6c627f85d106fa) (w 0x35ca0f0c2330691 0xb0c16041e5960e 0x16411a859d0437 0x121421680170cd2)))) (q (q (q (w 0x120c16c824c844f 0x2124242827d19b2 0xe6a010c2270042 0xddc59a42279b7e) (w 0x21344dc86f913a6 0x1e840108847002e 0x1e8456e81848457 0x1f6c32d80c2830b)) (q (w 0x21341bb8185033a 0x211c08b848d002e 0x6163fb80c38042 0x1ef411ac66d1e41) (w 0x19b429f4185830a 0x8aa0c2c48d030a 0x12340a28543082a 0x61411a87bd0cda))) (q (q (w 0x8d406187bc830b 0x374a061c7f7030a 0x211c3fb81e51252 0x204475e84ad0042) (w 0x30c424802b0cd2 0x212406283d48187 0x1fdc08b80e511aa 0x21341bb80c309f2)) (q (w 0x6160108847002e 0x6160c28c1b0f79 0x21246cc80170b39 0x23520f2c1850056) (w 0x31479087bd022e 0x51473c845506ee 0x794289850d0fee 0x844238017109a))))) (q (q (q (q (w 0x212424680c309f2 0x212433681850056 0x3462010c1850056 0xbe4040816119f2) (w 0x170c74f40818256 0xc6c48585170a2a 0x84408802b0262 0x19ac2888ebc8187)) (q (w 0x84408831b028b 0x36941e68e9e830b 0x12241fa853d08da 0x19b42b781e58a22) (w 0x1f6a115c0c31092 0x20f43de8cb3052a 0xddc22e872f1242 0x8ac42384230cda))) (q (q (w 0x30c424818510a6 0x21320c2c021108a 0x179a0c2c185002e 0x77c1c5422b8806) (w 0x2e120efc4891692 0xf34715423584c2 0x9ae30184790a7a 0x212400b866d03c9)) (q (w 0x1e440c840c38186 0x285c0c789810dfe 0x1f6c6bb8b050992 0x21140038423109e) (w 0x20f414a87bd0042 0x211442381850cda 0x30c18d802b1092 0x388c00340c38042)))) (q (q (q (w 0x2f41e38e9e830b 0x122400b866d07ea 0x5c1d781de817b 0x1c0c5818e8323) (w 0x1f6c42780bd108e 0x1ef46bb8021108a 0x12b401088451eba 0x388c1a540bd8186)) (q (w 0x21140c5c847000e 0x14b428887db0042 0x4820efc0c30a56 0x13dc1d28da5002e) (w 0x64400b80210c5e 0x20ec16c83fa8243 0x484429800f049a 0x14ec0c88b330c2e))) (q (q (w 0x84422818b0a6e 0x2f429b853b0fb6 0x32a205ec0c303be 0x48628784890706) (w 0x3a7c0908295108d 0x211406184e509aa 0xa5442241218042 0x3d7405e88470042)) (q (w 0x387418487048317 0x143c24480610466 0x1ef410881210316 0x12b401088451eba) (w 0x135474f84e710a6 0x2f606180bd09ca 0x18bc090c02b1091 0x173c61c418b817a))))))))) (q (q (q (q (q (q (q (q (w 0x103463b8d5f0b62 0x13bc1228e9f0a2e 0x212406184ad09b6 0x1c4238853017a) (w 0x64601088450316 0x92403181a11e09 0xf641e5841f0282 0xfd43a584f30d5e)) (q (w 0xdbc3d08017146a 0x12b401088451aee 0x2124334830d0f7a 0x211c42980bd0186) (w 0x84422818b000e 0x81442241918322 0xc740eb41df8042 0x357c2e7827f0bce))) (q (q (w 0x111c3a287731ae6 0x13bc74f8517081a 0x6440ef87db09b6 0x212406184ad1022) (w 0x1c4238853017a 0x2f601088450316 0x27440f84ad12b1 0x434206802b048a)) (q (w 0x8442280bd1096 0x2124244839c8187 0x2f400b859d0186 0x1e840cd80808187) (w 0x214c07385910f7a 0x434422848904e2 0x1674426884b0042 0x20606180bd002e)))) (q (q (q (w 0x16dc35387410369 0x246c24587bd0fee 0x30c04088490056 0x210442780170b3a) (w 0x2f44258021108a 0x21147ae82948057 0x48401588470042 0xae010802b0636)) (q (w 0x16cc00b81831099 0x2f442580070992 0xac3ed8021108a 0x35dc06f83668103) (w 0xac3ed8021108a 0xeda061c081108e 0x214c26481218b66 0x2a6c424848904e2))) (q (q (w 0x212c086859d0186 0x1f6c0108845017a 0x213404088470056 0x134c0074021802e) (w 0xae11488ac801f 0x3c64322897d1735 0xc84322408189be 0x2e6205ec6251016)) (q (w 0x82061cdf30d66 0x18840d9410d864e 0xd342ac86328307 0x2c4f381928317) (w 0x17ec15182a5037a 0x11ea005c2b9057e 0x1428882d911e2 0x12e20c8c66d0912))))) (q (q (q (q (w 0x109c31a86370b72 0x289c0c8419391ca 0x64600b8489000a 0x6ce23983790fe1) (w 0x6f611988250691 0x341c27c84ad0261 0x25420685cf099e 0x2560108293104a)) (q (w 0x5042b98c530d55 0xa4c03b8ad1139a 0x77e1f5800a83af 0x1bd437b898912ce) (w 0x226c102c9a303cb 0x36c00b889910da 0x84601080030f8e 0x25444a84df0359))) (q (q (w 0x19bc6cc80170b3a 0x25444a8211110e 0x1541a74095837a 0x25ec5a080bf0216) (w 0x7bc4858e2905ee 0x9d413d81870486 0x19846b9822d046e 0x209419688cd173e)) (q (w 0x189404a8003002e 0x43c2b440bf8cd2 0x221c71487ab06b6 0x146429889a70156) (w 0x225c56682df0d96 0x1f1c412861b127e 0x35cc5cf80950006 0x198413a8dfb045a)))) (q (q (q (w 0x5c46686690c4a 0x90c0f782f71216 0x35cc1168237030e 0x25400b88cd173e) (w 0xb43d541878cd2 0xd6c127870b1a72 0x1f9444383b10b6e 0x226427389a70a6e)) (q (w 0x1acc17b80030f8e 0x25474c8925112e 0x61c41283371bea 0xe9432f83f31bf6) (w 0x189400b86691b4a 0x22545178a34805b 0x14ac01641ad895a 0x3a6419b8df5035a))) (q (q (w 0x189404a8825030e 0xd22016c0bf0cd2 0x254412802d04be 0x25606d8b1c805b) (w 0xe6205fc4111cc9 0x884010404d809a 0x6b60e98020830f 0x3ae075809303b5)) (q (w 0xf6a0abc1570041 0x1fc01041bd8992 0x5c092876280ff 0x31400541258916) (w 0x11e07c804683a7 0x27fa0f7c21d0041 0x5c44c4211898a 0x8861198820843b)))))) (q (q (q (q (q (w 0xd22114c9a70175 0x8de40682330fea 0x52121c54716a9 0xca122c5150a2e) (w 0x126409c403389da 0xde18180368493 0x962126c511061d 0x335411442598cda)) (q (w 0x9ce4b180068453 0x7da13ac0171b49 0x63400341f785f2 0x660ce8018831b) (w 0x26fa13dc5b90bc9 0xa440484247848e 0x1844cc88768123 0x9fe180802084fb))) (q (q (w 0xca45f286311bcd 0x7fc010801f0a92 0xac399875f0e1e 0x233c757816f0aa2) (w 0x1c211873b0e5e 0xa6c010401f86b6 0x5be0e680208057 0x820e5c1cb0041)) (q (w 0xbdc01041cd8b36 0xa1e14c802083ff 0x82043c0870041 0x20c0104085810a) (w 0x1f603e80208107 0x820e8c1d10041 0x84c010425f84be 0x7b60f680208427)))) (q (q (q (w 0x820e7c1cf0041 0x7c401041d583aa 0x86610c802083e3 0x7ea010c2170041) (w 0x7f40ee41fb83fa 0x7f60fe859c83bb 0x187210bc11115fd 0xa56245829184fe)) (q (w 0x15245d7898b1069 0x1b3c4f982be8533 0x18ec4f9805a8537 0xa6c0db856b0b62) (w 0x134104429b91ca 0x13638586cd00d2 0x42a104c4bd0c75 0x21403f82131bb2))) (q (q (w 0x300c09b421384fe 0x1d741318d4b00ce 0x16c51f8a410d4e 0x4de15c85f70a92) (w 0x2c24293819507cd 0x21920cac19717e6 0x1ae429381950662 0x1abc3a58bf30d4a)) (q (w 0x28342d741958276 0x1dc1bb873113de 0x8aa0cbc9d31e82 0x100c79b422b8ba2) (w 0x2bfc33f8aa30e0e 0x2aa14fc06d00ce 0x71a028c0af00a2 0x3a40854027804e))))) (q (q (q (q (w 0x7c409782ea815f 0x34846b687c08567 0x21c0b042c1885a 0x57467c80ae85b3) (w 0x2be3ba812b02c2 0xb6e09381230215 0x11f46f582dd05d5 0x5c0958cf105f2)) (q (w 0x9fa16fcd6d05bb 0x5c30d861703fa 0x195402e81fa85e7 0xba417381cd066e) (w 0x4ac17c8eeb150e 0x73414a405d802e 0x1ba42d98136852b 0x22944388a710eb2))) (q (q (w 0x4de3e480171146 0xf4c450890b1152 0xb4c22683551cf2 0x385c6ba84eb018a) (w 0x10b400b80590d3a 0x39e409b88a085ef 0x13ac062844d06aa 0x10b428b8e171aea)) (q (w 0x40e08188da826f 0xbee00b82651145 0xbec45083690471 0xd544148487095a) (w 0x20a409b81030712 0x40e17b801700b2 0xe0c0968c350631 0x13ac1c48e1711be)))) (q (q (q (w 0x164081838d05a6 0x40e17b842d002e 0xf4209bc1ff0c39 0x27bc1cb858506aa) (w 0x19da17bc07513a6 0x1eb420882f70df2 0x1df447280f903ee 0xbee00b88a306ee)) (q (w 0xbfe06e80cd0971 0x132c005840303ce 0x18dc52585ef0afa 0x2624333836b0b9e) (w 0x1bdc47289670dea 0xc061bb86fb0ee6 0x3ec0f382ff0571 0x15f42fd84090806))) (q (q (w 0x1bd44c48b6d0bde 0x1dcc37b88e512ce 0x64a17fc3770df6 0x28a408780dd08ca) (w 0x78c0f3857105d6 0x1bdc4b386f511c2 0x12e206ec5d10ba6 0xae431b80cd0996)) (q (w 0x17ec2f9806900de 0x174406e857b0416 0xddc18084f905fe 0x259c37a89890526) (w 0x1be44f786f711ca 0x1be09582c080d3 0xa6c17383690f4d 0x259c30086030c0a))))))) (q (q (q (q (q (q (w 0x22544d186f700d2 0x2294414887100de 0x228400b88a30266 0x1a617c89ad0f3e) (w 0x1be1b481d90efd 0x182c21881290215 0x68c03d810a819b 0x15744af815f0d1e)) (q (w 0x1bc06684510f4e 0x259c472800b018a 0x90437a86f71312 0xcb432786b30672) (w 0xa4c3cf88a100d2 0x21c417c8f21135a 0x5c45188a51052 0x10b410d40698fce))) (q (q (w 0x1ee59c817480df 0x2fa06ec1cd0521 0x2fe01a87ad0ede 0x236c31e8d9519d5) (w 0x16462480fd1de6 0x370400b8829085a 0xac35941299b92 0x7c40db82eb0042)) (q (w 0x3bcc07f81a31226 0x84c0af8161018a 0x21c0d141939052 0x228a0ecc15f02ba) (w 0x22844d680170326 0x64e4c989b3039a 0x189c0b786b31e15 0x1acc378823e82df)))) (q (q (q (w 0x5bc010802b050e 0x58c5d781a303c6 0x42c01a80850eba 0x64c09381231de6) (w 0x22844d68129112a 0x5c4d981cd1146 0x3482094c8291326 0x1e7c014416399fe)) (q (w 0xbc406686268053 0x42a07fc39d01fe 0xaaa0b7cdff1a86 0x58a01cc1070072) (w 0x9dc0fd4163885a 0xabc096841d05ce 0x3fe18f80fe825b 0x26cc0f186871111))) (q (q (w 0x48c157821305d2 0x18c03f80850e92 0x5c451837704fe 0x1c9c3aa8a7083cf) (w 0x43c0af80c50f3a 0x1c00f842306b6 0x79c13f80171146 0x64a10dc0dd1142)) (q (w 0x79c13f815f01f2 0x86c44480dd1142 0x7dc2d980be8327 0x49c7798129135a) (w 0x228410d88890326 0x18d205fc27f01ba 0x2d641c985f30bc2 0xfc0f183550af6))))) (q (q (q (q (w 0x23941bb81d503de 0x1ccc3af870f0e5e 0x73416d810f0e76 0x53c0a3801f1142) (w 0x9fc00b88a3021e 0x108c0038457007a 0xfe05f84911112 0x1eb41578c8b05cd)) (q (w 0x9fc03f80870e92 0xcb44ad4087807e 0xa0c0f8833d0e92 0x734043818703de) (w 0x2aa2043c03f04fe 0x46c2838e0505ea 0x3ab439d88bd0306 0x1bdc470892111ca))) (q (q (w 0x21c41c080870dea 0x108c00b88a3114a 0x2fc2488889000e 0x21e401827f007e) (w 0x3b14086818d0fcd 0x7bc4c281f11e02 0x21c0aa8b7d030e 0x9fc00b88a31052)) (q (w 0xfc05f84911112 0x8fa043c1cd1006 0x1acc15682eb03da 0x73c043412790ee) (w 0x20a413f803f024e 0x51e3618ea0810f 0x296436389891b75 0x283c2c3874f098e)))) (q (q (q (w 0xd6c08e85b314e2 0x200c04388a1003e 0x228c1bb88a510e2 0x22242118007002e) (w 0x1642043c0bf0922 0x26240a3414f86b6 0x33c3a780490cea 0x7c69b88350532)) (q (w 0x7440ea88a10a92 0x228c1bb8871036e 0x12444448423002e 0x51e043801d017e) (w 0x10442a387111c85 0xa743d6856706aa 0x61c0f1802b04a2 0x228c1bb81cd03de))) (q (q (w 0x31542c34155802e 0x16cc507811d0236 0x49c0aa88a1003e 0x228c452882910e2) (w 0x742118007002e 0x1244444827f1006 0x21c042803f017e 0x7f44d9403f828e)) (q (w 0x23dc25c4087802e 0x233c0268989149e 0x33c263874f0eae 0x390472a835b01c2) (w 0x21c4448031000e 0xfc09988a5037e 0x5c45185490aa2 0x1f9c06c8380809b)))))) (q (q (q (q (q (w 0x390400f84c9021e 0x78404388a91112 0xfc00b88a31052 0x13602682f90aa2) (w 0x1c644d682fb00d1 0x1344508491007e 0x3ab408d8ba280d3 0xb1c0c183e30a12)) (q (w 0x1de43c98461117a 0x21c4389872b0e6a 0x108c0038377114a 0x228c4448bf5017f) (w 0xfe01f8293002e 0xfc248806901fd 0xfe02688a105f2 0xe8a026c1ad0629))) (q (q (w 0x2a2c2dc85ab0e2a 0x42c359820e80d3 0x78206cc1d10396 0x323c098411d9052) (w 0x45c32d87e709da 0x189433481cd1006 0xfc3e488291306 0x115c01e80171146)) (q (w 0x3c0410c403d823a 0xcc4735411d85ca 0xa8c4da8685098e 0x36c53585070a0a) (w 0x25608b8e51012a 0x34ca01ec1ff0079 0x51e08c837f15f2 0x5562df81c10aad)))) (q (q (q (w 0x34ba007c00f1d79 0x22f42fe8429075a 0x64e2898014831b 0x1fe03f80850215) (w 0x2161288257030d 0x70613f821302c1 0x1f60f8807d0041 0x8520f3cb430675)) (q (w 0x4be12f81f1025e 0xe8a109c03f1129 0x332c23c41f583ea 0x198c33286031b52) (w 0x3afc49b824c842b 0x5210dc6250cd6 0x2d0a11fc417082a 0x3402126c28f00da))) (q (q (w 0x16e431d425186c2 0x95e74181831546 0x24844728aa707f1 0x3c040104277897a) (w 0x84c3e4402185c6 0x15e02b87ca8427 0x3e288866b001d 0x38b20d3cead034d)) (q (w 0x8b611683371d22 0xb9c3338b8705c1 0x8b6302822d05d6 0xa1e33583c707dd) (w 0x3a148c5c31349 0x1b62007c83b07f6 0x1b6c5f9840b0ab2 0xcbc0c54299865e))))) (q (q (q (q (w 0x4c11682e68317 0x1f4c6bc87ca845b 0x3f4085429b8f92 0x29e11c80a681fb) (w 0x4c414ec46f1b81 0x7c40bf42ad8026 0x1fc0af80f50216 0x3d624581250256)) (q (w 0xab409383250139 0xab61518a3282ff 0x140c64882170329 0x12bc14481f50dae) (w 0x5fa0cac40d0976 0x6d20bfc013095a 0x1be437e8a99124e 0xcfc45d8194836b))) (q (q (w 0x7fc0bf4195836a 0x6d473a829882ff 0x1a9c4b3833101b6 0x2eac40786af0e96) (w 0xab40ca41b581b6 0x9045a1419581b6 0x29c087801d024e 0x65419681b50566)) (q (w 0x3d43e941958026 0x220c0ff880d032a 0x115c0f484bd02fe 0x5fe00b880681eb) (w 0x39d20cac12b0f6d 0x2c3a0dac6ff0dd2 0x149c2e7874b02fa 0x13e4334840d122e)))) (q (q (q (w 0x4c48581310b62 0x2f8a10bc4ad02fb 0xa941518aff03ea 0xcbc0fa42999546) (w 0xd0a152c9b50d0a 0x19a412280bd0b92 0x5c4858131013a 0xe140b140bd8026)) (q (w 0x2d0c58e42ad86be 0x8c44da42af9466 0x4441678b448463 0x249c2ac8aa30462) (w 0xcec37c86fd1532 0x8ac375827a8223 0xa3c0fa8e8506ea 0x1bfc4e987730682))) (q (q (w 0xcbc3a587430e8a 0x8e46758a908463 0x7c40b1427b83fe 0x121400b823904f6) (w 0x121c242842d1a9a 0x149a15cc4ad0026 0x8c620681110462 0xcbc0fa8a8b0d15)) (q (w 0x8c408885030662 0x13042aa8231881a 0x21a444781590962 0xae425e87ff097a) (w 0xb3e0e686188583 0x3d40d942e183fe 0x85c16082b91126 0x984064806881eb)))))))) (q (q (q (q (q (q (w 0x5042f883e30096 0x2a643b988c113ba 0x1bec4b389d313de 0x268c60086f70df2) (w 0x1dc149840d1d56 0x2a7c0358b428097 0x1d2c20085030d5e 0xcbc198818b129a)) (q (w 0x6e411e40698222 0x6fc6b4882280d7 0x42600981088223 0x1ffc03b806b00d1) (w 0x12c4084888f10d2 0x12b407a84bd0982 0x1fac07c87cc80d3 0x1f2c07c87e880d7))) (q (q (w 0x62e1b282448213 0x31403581110212 0x121c0528c7106aa 0x1a42aa8013002e) (w 0x3d425684bd098a 0x37142e885c080d3 0x259c3b983eb0be2 0x10344d186f70df6)) (q (w 0x369c05e41098526 0x13e40628f090f9a 0x103400b848718e2 0x3ae412241b98026) (w 0x4c48581310a2a 0x24409287b10332 0x31406d843b0f9a 0x5c25f87eb095a)))) (q (q (q (w 0x19a449b8244842f 0x8f600986250262 0x2be24582f9015d 0x85c018823d1155) (w 0x6e40ac84bf0fd6 0x1a445b80f5095a 0xeec6a24031802e 0x8f42d8888b037e)) (q (w 0x31463881599216 0x6e471085548373 0x12b40628c711126 0x6e6018806901ea) (w 0x3e410bc1d70fa5 0x3c4a122c89318e2 0x10b43128669047a 0x9140ac82b9890a))) (q (q (w 0x267c0844159895a 0x220c3f884c30966 0x6e40ac80bd02b2 0xc403480f5095a) (w 0x56c628855e82b3 0x2443d9819909e2 0x31400b812500b2 0x10ec1b984ad0916)) (q (w 0x56e21d81f28123 0x6e67598abb0475 0x6e2057c12b015d 0x244256815b047a) (w 0x56e05e81b28123 0x24621c84ad0122 0x182c16f41b9933e 0x176245812b00ba))))) (q (q (q (q (w 0x6e404888b1042e 0x85e11e887483e7 0x85c25d84af0211 0x24425681b903e6) (w 0x6fc37282be8123 0x10e4048815a8213 0x1a407a84ad02b2 0x353415640318062)) (q (w 0x5c216848518e2 0x2461a988a280d3 0xae4444821b1115 0x9c207ac01308ae) (w 0xae4444848903fa 0x3d600b80f50aa2 0x33520accdcf0089 0x3d415c888903fe))) (q (q (w 0x1ac207ac031095a 0x121c28884850206 0x9ac13a415b8026 0x964288853d08da) (w 0x222424481b98cda 0x3d40ac801702b6 0x228207ac031095a 0x242c11e85b10212)) (q (w 0xc8c25680170122 0x4260e681368123 0x96c0ff829d024d 0x2444858131013a) (w 0xbca048c013095a 0x2442458669047a 0x246256803101ea 0x12b404880130289)))) (q (q (q (w 0x5c008812c8123 0x21c445282048023 0x4b619180171146 0x904150801d055d) (w 0x49c15982e7014e 0x76009846f0caa 0xcb40c384130675 0x49c116802b039e)) (q (w 0xa0c0c340a78026 0x8e4342808303aa 0x1eb400e80a7021e 0x73430c861d0496) (w 0x200c01488a103fe 0x1ac43e48323025a 0x21c445280f50122 0x7600b80311146))) (q (q (w 0x6fc72a8ac70b09 0x6643d6805d1142 0xa600b88a3015e 0x2bc0cc814f0f59) (w 0xa5445080171146 0x244358801d0052 0x6e200ec0f50062 0x12b4014c489002e)) (q (w 0x2f4358401d803a 0x1a401488888107 0x1f9c264808280d3 0x1a4041c029095a) (w 0x1a600e8031095a 0x228c088818b1141 0x3140948355002e 0x222424380a518e2)))))) (q (q (q (w 0x20c01480130916 0xc4256801d00d2 0x4ec1268140803b 0x1bdc353833b0682) (w 0xc60cf82d88053 0x1a645b84bd1119 0x2532041c38f0f89 0x1dcc68186a1046a)) (q (w 0x188431185bb1312 0x28b439f87450be6 0x24651a8d4713fe 0x98c18280b50cb9) (w 0x5d41a088c30282 0x296069833b0196 0xa9a053c0131479 0x4c16b40af8026))) (q (q (w 0x2f600982fc816b 0x782065c0131be5 0x4c78040f58026 0x11e00980468223) (w 0x30a094c0130261 0x4c0b740c38026 0x36600980d8825b 0x472010c0130041)) (q (w 0x4c093411d8026 0x3e009800e824f 0x4e53783cf0d4d 0x4c678982c3040d) (w 0x5840ae80e900fd 0x1d3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15089819494550180372486),(1,14362550358),(2,15101255864),(3,8322211925),(5,7261865241211832352356026535976980),(6,1892581),(7,1139534415280136342),(8,118209849221161),(9,3394583744670693793812),(10,14631420108),(11,231),(12,9445746396616224645265),(13,1878069770868924469),(14,14429167669),(15,463926292795531286),(16,57733181584610906826932264),(17,3800466176182147399711),(19,10773348923201055662101),(20,15348168487172812513300),(21,97318390079528),(22,16980295766),(24,68010047175509187746734120),(25,1139532215585316948),(26,15385557452101199568997),(27,671110017394835484),(28,118211795263540),(30,1139533857470210088),(31,123155570753623),(32,1657393389731881001),(34,14228332628),(35,1013427026496037017),(37,309517049934638566951467950105),(38,1031425479670136872),(39,108207052065644437662613574),(40,7674638256168252833927),(42,104465953792135),(43,564565947841177162893889282072),(44,126458535805143),(45,1878069771338424340),(46,15369691289),(47,228705666981956),(48,1466420),(50,1531277205459083284),(52,9298194957618987671645),(53,8486461622547485261848),(55,77380587539281740146860245),(56,16913277052),(61,386578382959305069783817477897526960168980),(62,6789194542829217570856),(63,84122438541352),(64,77380587534781988810170556),(65,7822122132365992763416),(66,8744801627218558124072),(67,125358621007913),(69,1657381293090267177),(70,3440681),(72,37782843036624882242289730),(73,12013690932),(74,309517049565681167479139983385),(77,959348643239854132),(78,16980345020),(80,12751913012),(81,3579060207450451075097),(82,3568538506834219486358845931131456505994518553),(83,16845750444),(84,563003286044237904),(87,103915527053364),(89,138548733771828),(90,139100905914420),(91,16979255381),(92,6247244632345318055201785776340998),(93,1139528367697264668),(94,7859141735599918260276),(95,1069647897588928649329482530857),(96,229256563826773),(97,140754468593836),(99,1585335794821365789),(101,140754468847788),(102,7969952822571901812868),(104,193522435891229),(108,90719507611688),(110,125908578148392),(113,77380587534781988810170528),(114,463924094242054166),(115,563005484463202329),(116,65288783381671362860073000),(117,828752501658509364),(119,86321663205428),(120,684600475513069592),(121,117107988783156),(122,2072628),(123,5699666615676275420161756730138644),(125,114861161295153132080865350),(126,959350843269857414),(127,1031443076219084852),(128,986407079945412756),(129,554662427527168857867843248224),(130,170158797820741757707687475583432677031944),(131,117107988668468),(132,15369699368),(133,9798992004),(134,125906698272808),(136,12819341489),(142,70124671235668553455927336),(143,9297717516134767058966),(144,37782732347150491481309204),(146,14429659283),(147,101166613708840),(148,16980361436),(150,65289927318509558187573380),(151,118206560108584),(152,633901773896604302375154000082),(154,6491133676272589314955955927425044),(156,68725987065947),(158,3489996825),(161,126039077015468333349904437),(163,31133049957863237821300743),(164,455615737116792044564228309044),(166,123709890871453),(167,563006585048834065),(168,563003285104361501),(169,8412679184485817065497),(170,13134644785966536368173),(171,125908578402344),(177,8486475169637701173382),(181,1013427027301343385),(182,3800466180031243804754),(184,68725986631709),(187,562996684611813388),(188,563005484463005721),(190,16980344929),(191,835614),(192,57732997090140868472807432),(193,208915598630997),(194,47834460495901),(195,8560118009300698333224),(198,3813846674439143418487930540430831094952435737),(199,1945623764675502100),(200,15101255871),(201,123710025187532),(202,118207633670168),(203,8539149489011801638991632645038105),(210,548888),(211,56826646970649492893914926663671627780),(212,9445746396616225054880),(213,76171071383292465822990389),(214,125905154768936),(215,68725181423645),(216,1860043277463117903),(217,1135023664799686749),(218,238047824551956),(221,1333121018059104264),(222,563006585048834077),(224,8597155603839362187304),(226,124831036734132739109339158),(227,10773348923201055662084),(228,7261357683377394186456381132324908),(229,95118829191208),(230,15638241320),(232,90718635196456),(233,7261865254207895760318066063671337),(235,463924090684776468),(236,554662426383214017919933644840),(237,828760198978109492),(238,774709854475821097),(239,886458159327616253949710245908),(242,97020208197724666755096596),(243,792313664112031556765942472708),(244,876630),(245,1134975282328559657),(246,11745419304),(247,8560118003803140194344),(248,11208286248),(250,32039854985043497655418929),(251,117108525703313),(252,7221379650167043433495905012719620),(253,1035923583015108649),(254,128108541542441),(255,1515560),(256,463918595878232086),(257,12617996332615759814681),(258,3911173650675484925972),(260,1711436585126076501),(263,12751790132),(264,563017030140821533),(265,123159664394264),(266,9445768915713873600702),(268,8560118009300832780328),(270,14362132566),(271,5756068766866995945496),(272,15101239348),(273,1657393387718156329),(274,122060220833942),(275,176476985540616),(276,1139534413132169244),(277,202317388111951),(279,67707742059714627722715161),(280,170158797820741758614677033242728889311257),(281,1515572),(282,111234383827305894330892335),(283,8321925150),(284,14429642884),(287,123709689569425),(289,1062975412785160229),(291,269902968419197943425664499761),(292,208915598680155),(293,1677885457),(296,1603336999258464333),(297,5192920855880977701809251747004572),(298,194072191664211),(299,119697676230352540797616194),(300,1843419),(302,1564844),(303,12415565864),(304,202315508604967),(306,563006585048891460),(307,391835709650182152),(310,1612345296145604655),(311,21475344401),(312,139103792013528),(313,549486988999696413),(314,140754267390158),(315,1878069770600488980),(316,6510313513),(317,8228216247903474188328),(318,101166613708852),(319,12416393256),(320,1531271707766267924),(322,103366442385460),(323,9335088452920883732640),(325,12617809972),(326,15436669071),(328,1139536614907412685),(330,125908511039528),(332,2150158270771006118239079124639764),(333,9298185957020158099480),(335,446468079699679229161748303532911577153545),(338,2150158270771006118226982751879188),(340,563003285842878534),(341,11007066164),(344,9445746397715669622944),(346,495439944173821977),(347,563006585048571940),(349,99143871261569238558179398),(354,13209309965288223408175),(355,1711554783766814797),(356,846777896961876020),(357,17181769780),(358,15238334719805694337064),(359,140752857792552),(360,138554035372056),(361,117108525670452),(362,76169374120717993496444980),(365,10268893316),(366,972895731106562201),(368,17181745192),(374,8449437545956878884916),(375,1022420481855488052),(379,573098648869866809690250274831898115383313),(387,1031425481348718644),(388,8449437545957482864692),(389,623988277066311086771828523061),(392,31133049971380634846961686),(393,138551150108725),(395,1139528367697231896),(396,117108995498036),(399,125904350126132),(401,8264825944947502260245),(405,9298118361792853803060),(410,846777895552704564),(418,9334737104521325355032),(419,42540427881791579919349884147113066549),(424,3800443658184346435652),(433,119997989111270446650196038),(438,959370087072161844),(448,101165137297460),(456,8449568153646620778548),(458,27918082140),(462,15571025972),(465,15053020595190753755202),(467,138546787024920),(473,1130504672009945140),(474,1139537163924963430),(478,1139536614907355324),(479,8449599696438547390597),(480,563003286044172317),(483,9445746394417134690464),(487,1878051627853062164),(490,139103322153108),(491,563006585048932437),(493,563006585048891477),(497,202316515500080),(500,465523892166122145608117060006296082956310),(515,117108525670534),(525,31133049971388881184170004),(547,23624130657),(548,9224389969681868800149),(577,123709488275606),(588,208915598663771),(592,77380587557302186171629781),(614,2150173130585465956269840052797468),(616,53332153065494),(644,262472306053458110236139733022),(645,6088105614258915713032),(656,29319919527918515348176916),(665,18859155504),(679,15436906723),(682,14227767320),(707,3984960646214528458837),(712,563006585048694801),(725,169328750534692),(741,68726725247017),(749,138551150108828),(757,126451018555440),(767,187475122028636),(778,6247229765881803170348101124956166),(787,8597155632980245651604),(796,1873557925038669911),(804,3984960646213588557860),(813,3800421121490753363990),(824,1751936540138848260),(826,1769950938648330244),(827,21475172369),(830,1823994134176776196),(831,1842008532686258180),(836,4612100396325907234836),(837,7248412720),(838,14499618272979467206722),(839,137454121820307),(841,8117346605888185802900),(846,118211795869846),(848,33551491928950896100589612),(852,16980304025),(855,3547417),(856,16912449632),(859,3547421),(862,3252517),(866,3252519),(871,1878069770264682532),(874,3547433),(875,1783483730447679532),(876,14942340130748496445506),(884,3547445),(885,3252549),(895,3547457),(902,123324010841229073163264048),(903,3481929),(907,9445872497405791477908),(913,1711436586065502237),(916,13577267552997079326759),(925,1540287703248683030),(937,3449189),(943,3481959),(953,3481969),(957,4501446951832146821140),(975,68726255165481),(1033,8389361709),(1036,563005485268787285),(1037,2951794317512816099335),(1040,15101239480),(1054,17181712537),(1057,140754468700333),(1088,202318528946193),(1102,202317387923497),(1111,15089828501747556081668),(1114,208915598770235),(1118,1540287703718486098),(1119,12618036870511105556559),(1121,3579082725447514112020),(1127,3416421),(1131,3468379737509561810952),(1135,972895731106570438),(1136,3383639),(1138,3416445),(1140,208915598639149),(1141,68726255525917),(1155,1387137825643929625),(1156,1387154318519672857),(1157,16980476124),(1165,16980443352),(1168,3416405),(1172,2892097),(1173,2751668244),(1188,3023207),(1189,226505905651792),(1196,228704928890960),(1203,3416373),(1209,187473242849360),(1215,3579082728199984545812),(1216,3514709),(1220,3383655),(1233,2621481),(1235,139103322153144),(1241,15571001497),(1244,2621457),(1245,7969822186296669437973),(1246,65288783381671362859958405),(1248,3579060207449779937300),(1253,463924093771833366),(1254,216195324652494868),(1257,3449161),(1258,684600476050317336),(1261,436900846270726152),(1262,1333091880732508185),(1271,3449129),(1272,1008859098927800343),(1276,1843415),(1279,563017030140919888),(1281,11990861078954968186946),(1287,563005484933226578),(1290,3121495),(1296,3579091739247999860806),(1297,15571026073),(1302,563009333559525456),(1306,23623114844),(1309,21475344425),(1311,68727664902206),(1314,436887649513685000),(1317,208915598884909),(1318,3579060210201847570461),(1320,15571099863),(1321,14647097636781151133702),(1325,1477224662940590105),(1327,193520556818449),(1333,563000536660877332),(1339,563000536660877337),(1340,16980385945),(1343,32039855025580842439712786),(1349,37782953658532082238308398),(1354,180326417088580),(1355,563003285439946777),(1357,436895897662758932),(1360,125358688600148),(1361,14610298737421724516418),(1362,3800466176179530096665),(1366,486442092244631600),(1368,53332488536072),(1375,8449599696438547423365),(1377,3984951637365066612804),(1383,8449622214436684669076),(1392,3579082725447514095624),(1396,3394583752915957219336),(1403,1134975281656963095),(1407,1787965337627672585),(1411,2621631),(1415,140754468847806),(1417,126457864577158),(1421,4612140935872332218436),(1423,62870636653085369849487502),(1425,1878069770264682516),(1426,1589839394112970772),(1427,1134975282328625239),(1430,360326454774513672),(1435,12544348966810663755796),(1438,140752589594808),(1447,954810955395702807),(1458,1860043277261791270),(1462,1612349146651181143),(1464,3800443658184345960468),(1467,15101001881),(1470,8560320698774942154901),(1473,208915598884965),(1477,101167015452695),(1480,1035945576267300947),(1483,1477288985041903641),(1487,140754468593854),(1498,4612240021110173220910),(1503,3468379728163712974868),(1506,1135032458745126981),(1525,202326179414064),(1530,3547177),(1535,3547184),(1536,6510329897),(1547,1324083581899038729),(1549,16980287641),(1553,208915598639163),(1579,360326454774497288),(1581,15571099832),(1590,68916815471344631917691028),(1601,1657393389127729200),(1603,1585335794821480533),(1610,1950106469487812616),(1615,3579091739247865643028),(1623,139103792013525),(1633,25569353825),(1641,140751918268569),(1650,3800466180030908203016),(1661,3579082729299630088214),(1665,196819494387791),(1667,495449291499372592),(1672,4612122919274464075798),(1678,1585320400987488287),(1680,972895731307823254),(1698,1603340847884836900),(1699,8389402701),(1701,762603104460553606615871422470),(1709,12544222866020157857817),(1711,16980492510),(1720,3210102802479491235860),(1724,68726255525980),(1726,1261055726500126728),(1732,15571099864),(1740,140753059455189),(1760,16980312248),(1762,202317522141225),(1763,463924094242054211),(1766,13209409048328652177495),(1777,9445746363622755115089),(1781,126457663250599),(1783,1878069770600489028),(1789,16040902799),(1792,119302783664152),(1794,32039855016569794759639046),(1800,2150158272886700134584118252052486),(1802,202317522280496),(1808,954848886466486293),(1811,119687567288493311217205314),(1822,1612349146651090995),(1823,1616848897383784530),(1825,1477237308465479748),(1829,8296352310013454361379438493581316),(1837,59378997116976),(1838,1711436585126027349),(1844,25502392427),(1852,1031444175731146949),(1858,1783483730783207455),(1867,51682885181447),(1870,233653603762224),(1872,108209708004949294739423255),(1877,22541666271240),(1878,1540278906819698695),(1889,53332152754201),(1896,702609372504858647),(1933,13209409119247152169047),(1935,9445746394416664928416),(1936,17181614233),(1940,7674566190327676338225),(1942,1612345298226176079),(1945,123323420585954960468361245),(1947,99143871148965503710101574),(1948,15089733919008555704326),(1952,12101528030948404568089),(1966,1843353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753221 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x29637486b70149 0x4561bd81151035 0x1ffa09bca771151 0x1b437f81b503ce) (w 0x28d44618ae10e96 0x516206888f10d2 0x51451a83cf0e81 0x12140acc01d028b)) (q (w 0x1bfc5838b9e82b7 0x28d40be874b0066 0x24444640338cd2 0x36c4478869002e) (w 0xcc048c893081a 0x740ad8e2101b6 0xb843e5415b890a 0x19a44bf835b02bb))) (q (q (w 0x1d020b0c40d003a 0x1f4c0b7c52904ee 0x586206801d02c2 0x233c0fc866902b9) (w 0x7429487411242 0x103400b87cd0f9e 0x1d040e6814282bb 0x1f4c1eb85290f96)) (q (w 0x5c3e6801d02ba 0x50e0b080e1081a 0x56e22b815b1c02 0xb120aec66905c1) (w 0x2ba40338d4b0512 0x1c844c486ff0a92 0xd6c222872b0dd2 0x21c43e4815d1142)))) (q (q (q (w 0xc8c00b88a3114a 0x57624484851112 0x4da090c35b0241 0x56c3e4888902ba) (w 0x4de2448485003a 0x95a009c0db0025 0xdd43668a5311ca 0xa4c522820b06f6)) (q (w 0x4e009888882b7 0x122409b82790f92 0x185a09bc01d090a 0x10b4098415d839a) (w 0x36c01941318c4a 0x57409881591c42 0xce09b801d0cd2 0x56654a837111bd))) (q (q (w 0x9ea0b0c1370211 0x8940b18deb0012 0x230c0878d210d3a 0x562004c40d002e) (w 0x3142288c6d06aa 0x28d43a189d30012 0x2600b8059085a 0x240a280db0121)) (q (w 0xcc09b801d02c2 0x4c40a187c48013 0x2409b866902ba 0x65403d87b48067) (w 0x7fc03e8163080e 0x6dc14182890f2e 0x351464188810456 0x1d4c3b980c502aa))))) (q (q (q (q (w 0x1e343c784510d6e 0x18ec1aa83590f26 0x16cc3e2842d04ca 0x5843e580570a92) (w 0x1f3420680330fa6 0x7400481a50f9e 0x1ba004c137002e 0x9e400440338cd2)) (q (w 0x7fc6e04009803a 0xa44014057826e 0x40c3f380d31646 0x1be358801d10e2) (w 0x1bc03dc1ff0009 0x2402b845703d2 0x1ec3e44091826e 0x222203dc0090122))) (q (q (w 0x7346c4809194ee 0x228419181208207 0x852090c8a31112 0x4c6288866d0322) (w 0x40e00b81030242 0x19b40ae83db0f95 0x40c3e687c90f8a 0x15c358807b002e)) (q (w 0x15e0048137003a 0x246c0fe80330025 0x4e3e4801700b2 0x4c3e488a500dd) (w 0x2400e813700ae 0x1f2400986b10122 0x15c0048137003a 0x2400b81308013)))) (q (q (q (w 0x1a7416e4009826e 0x4e216848b0256 0x4ac0af80c502dd 0x25fa019c8b11116) (w 0x1141ad812b1376 0x1fc14a840d0066 0x9fc2458dc1024a 0x4c44440338026)) (q (w 0x228c45086b107b6 0x5c00e8dc10066 0x2413f82950916 0x4e004827f16ee) (w 0x22a43cf805d1141 0x3a019c6a904f2 0xac2007c2870296 0x19b428884830296))) (q (q (w 0x9d40cd83c680af 0x239431b861f04a6 0x1c402b8a3b0dee 0x854669832d001e) (w 0x5c01985110cda 0x7f4511400f8916 0xce245801700ba 0x4c004801d001d)) (q (w 0x223454b88b68013 0x34c14c8906801f 0x37140cb87708027 0x1234567401d8526) (w 0xe8c79c8bbe80af 0x1cfa02cce9709a2 0x389c79986c7059a 0x1b457f88af0cfa)))))) (q (q (q (q (q (w 0x130c08c811318ae 0x3b0c20680d30cb6 0x3dc09d406d86ee 0x2cb41d180671e72) (w 0x19e1bb82a909a2 0xe8c57f8f390209 0xddc15484ff1c4e 0x6c4202894a80df)) (q (w 0x126450a873a80f7 0xf1400940918852 0x16c59185050a0e 0x34c0148bbf12ce) (w 0xa942dc805a8027 0x71c36740298052 0x2bfc6be8eab0d4e 0x133455186bf1026))) (q (q (w 0x32406b80130db2 0x4e28285070052 0x1e4a06bc07704cd 0x2a8c31d8aff192a) (w 0x188c51f40f7899a 0xa3c1448e850dae 0x40e5968aff0d16 0x17bc15d85d11405)) (q (w 0x38141a841058be2 0x147c12a816c8243 0x3b407e4125881a 0x1d42078ce481db) (w 0x297c494867681fb 0x13141e08a208257 0x1f60db807c8263 0x1cbc26384b507d1)))) (q (q (q (w 0x1c211805b14d6 0x1514286823e826f 0x89c33b413b8a7e 0x384203ac0750822) (w 0x2c16381830a0e 0x24844728ead117a 0x1bdc470898912ce 0x97451d82410dea)) (q (w 0x2e0038423065a 0x25c58f8051013d 0x6241858313049e 0x1ba43af81de80a3) (w 0x14439a8733018a 0x1abc05240518132 0xf204bc74b0dfe 0x25c51a40999256))) (q (q (w 0x34c04c406d80da 0x34c4e08806812f 0x240168017068a 0x18c056879a8133) (w 0x341c5588283052e 0xff425681a107e6 0x357c09482750b9e 0x189433484f90a02)) (q (w 0xa4c03c4063881a 0xcb4386869104de 0x94587867f0ce2 0x10a421589090b9e) (w 0x1dcc45e8dcd1c86 0x1ba4470898913a6 0x1d0c3a280430dfe 0x1ec4ed874b0e7e))))) (q (q (q (q (w 0x18c2938dc701ca 0xb4206809906ee 0x4a2031c0090cd2 0x71427c873f088e) (w 0xddc312866901ca 0x1fac3da8ed100f3 0x18c004802d002e 0x18c790804480c7)) (q (w 0x2401680b70cd2 0x84c04b87e680c7 0x18e004802d00c6 0x25e06384c51649) (w 0x1a8411a4099881a 0x26243b98d031516 0x17cc31086230b76 0x28b46a3873f0e8a))) (q (q (w 0x103426285290422 0x244368899113e 0x34c04c409f802e 0x26600b87cd116e) (w 0x103444188b900d9 0x1b620680d3012e 0x26243b982610aed 0x1d1427f8a8b0d42)) (q (w 0x188c2dd85b90e7e 0x28b429481250be6 0x1f4c26282110552 0x2641bb806d034a) (w 0x1b6031809f081a 0x1d2c4d98bf50399 0x23ac29480451156 0x5c45b84c5149a)))) (q (q (q (w 0xac03e4097881a 0x31407682a1057a 0x76417486e90346 0x78c3a581270382) (w 0x272c0118d1d021e 0x124420682f9101a 0x11404b81eb1366 0x18c04f840d149a)) (q (w 0x1dcc082402380da 0x1d142dc824713a6 0x169c31184ff0e86 0xaa40988529145a) (w 0x293401184c50422 0xddc2068133034a 0x18c04f806d012e 0xae28087d48047))) (q (q (w 0x9843628293182d 0x274c3b98aa3020a 0x1cfc3a1874516ca 0xaa403d89db0a4e) (w 0x130425e8377081a 0x1f7c3f6802b024a 0x8c3f287eb0fe2 0x8e03180170012)) (q (w 0x5c45189f10cb5 0x2410988950fce 0x19b416740238046 0x18e00187c68057) (w 0x1ac424681af110d 0x1b628d8009005a 0x2cf444b80e7110d 0xb435881ff0212))))))) (q (q (q (q (q (q (w 0x19b4102851b0012 0x21b444d889900da 0x1b606980170012 0x7fc16789a71541) (w 0x210c061407b8cde 0x25e0ff882080fb 0x7fc04b802b1541 0x34c004892b030a)) (q (w 0x74a036c02300da 0x1be420882f70446 0x23944b386f51312 0x26637d87730dee) (w 0x1f41a3409f8cee 0x137c6cc81fd0942 0x29e42aa807b091a 0x5c35880070cde))) (q (q (w 0x1ee00480630a36 0x5c3e681ff16ed 0x18ec1348a8a80fb 0x1e445b6857b1a06) (w 0x17cc31086231312 0xa0413987211302 0x25c2aa80df0992 0x18c0d2807d06ee)) (q (w 0x3d743e6407d8012 0x22c5da40a5802e 0x12b431b85cb01f6 0x541ef85130a7a) (w 0x1dcc0f280c500ae 0x1bdc37d898911ca 0x1e5c11f89a30dea 0x1f2c3368259013e)))) (q (q (q (w 0x17ac1bb848d0f3e 0x240318293002e 0x15540528f5d034a 0x1f40048063030a) (w 0x15e036802300f6 0x146c35881ff0451 0x15440cb808c80db 0x12343ef827103fa)) (q (w 0x1ed400b87eb0526 0x1c05d806d14f2 0x243f2851b0d62 0x1fa2036c0570046) (w 0x1f8c0ff80e70056 0x164401887988057 0x1fa400f835b021e 0xac3da849301ba))) (q (q (w 0x7fc3f180170fd6 0x1b400487e5012e 0x1f52015c0570046 0x3d743da403181ae) (w 0x8c00487e50062 0x227a011c0570056 0x13b40be402b805a 0xb600b88a3116e)) (q (w 0x210c03c810f024d 0x8c276802d0cd2 0xf40ff80090056 0xb2018c0090056) (w 0x8c004802b023e 0xac57b80310d62 0x19d201ec0310012 0x1b0c721842b004a))))) (q (q (q (q (w 0x238416689d3117a 0x149c021873f0e86 0x96206837713b6 0xc440685011396) (w 0xb401e81a50426 0xb6004802b0046 0xb40048ec30055 0x32c3b68bea8063)) (q (w 0x242c42181c50b62 0x228c1bb86250cd2 0x240158293002e 0xc44f886b109da) (w 0xb4004802b0046 0x124433487168063 0x5cc00b87cd00d6 0x2c3a01ec02309da))) (q (q (w 0xcb447089891e36 0x16c42f88e5b0eda 0x19a4094890b09f2 0x8c276803d081a) (w 0x84c01682930056 0x3f201ec0090062 0x22dc0fb87b3164e 0x84c01e87d3002e)) (q (w 0xac011802d0062 0x1e41da402d8012 0xac0038893002e 0x42455040318012) (w 0x2d3c018403d892a 0xac003802d1112 0x173c74e40318012 0x16c44d180cb0df6)))) (q (q (q (w 0xa4c04e890b064a 0x11418b40578cd2 0xb4449803100db 0xb6004802b000e) (w 0x288c06683bf03f9 0x38a018c0f9002e 0x19bc0ae808102f6 0xd1a03cc3d5091a)) (q (w 0xef4250817b0352 0x7f4246866f09ce 0xf540998017195e 0x8c016807100f2) (w 0x4a4148819280f7 0x8c2738aa104b2 0x1c03d802d00e2 0x1e203dc0090056))) (q (q (w 0x1b403884e700ae 0x1c016807100f6 0xb601180090056 0x2002012c02501c9) (w 0x13f411840578012 0x226c436843900ae 0x246a380171132 0x8c44004057805a)) (q (w 0x22646a380570272 0x10e400b886d1136 0x5fa02bc009005a 0x1c602b806d8a02) (w 0x19c089811900dd 0x1be6618e6880cf 0x351c03787fb00cd 0x1c4280802d081a)))))) (q (q (q (q (q (w 0x45c403406780ae 0x5c43c88b300b2 0x19c09c8d4700ae 0x371c0124059805a) (w 0x15e02b806700b2 0x154440181170025 0x21c44528009112a 0x4e02b802d0872)) (q (w 0x16679689490455 0x3dc014c0c90051 0x19e1d18509115e 0x1e1c1968989009d) (w 0x24424c8a3f021e 0x70c02c80670c42 0x22842a485b3056e 0x225427c83770026))) (q (q (w 0x228c43888a50012 0x5cc0168439002e 0x40a009c0570046 0x16e440181170052) (w 0x4c1cf83a10812 0xddc4528871005a 0x15c4518009112a 0x3cb414f4013802e)) (q (w 0x3ce4387875f0746 0x2efc46b87330192 0x10e440181170406 0x228c1bb88a510e2) (w 0x2444a8e97002e 0x1852014c0570026 0x2e0c52585e31c7a 0x23943af83410c6a)))) (q (q (q (w 0x1cbc39986ff0dd2 0x188421488bd0e6a 0x324081404f9d2e 0x16e44018117177e) (w 0x21c402780290812 0x228c0098377114a 0x2444a802d002e 0x1e4c124401380ae)) (q (w 0xb4149804b17fe 0x3b0c004889b10da 0x16e444e40298026 0x12641f185090812) (w 0x35c0cb878d0ee2 0x21c421c82930f3e 0x12e00b88a3114a 0x16e437488e10319))) (q (q (w 0x227438987090ba2 0x1dc41bb8a5b003a 0x763cf8293032e 0x8347a0824316d9) (w 0x1ccc36a870f0ebe 0x22f42d885e10e6a 0x1dc31084290c6a 0x17d471f404f8526)) (q (w 0x13c266863701f6 0x1e3400e84030812 0xa4c3cf81971142 0x10e40b983770096) (w 0x5c45188a510e2 0x4c0148009112a 0x84a009c023005a 0x1244004806313aa))))) (q (q (q (q (w 0x9c2d5401d8026 0x4d41368333051e 0x1ba44c4833b0682 0x3cdc38987090dfe) (w 0x1bac34686ed06ee 0x13ec6a38e270d7a 0x9e206850109fe 0x10843bd4029834a)) (q (w 0x113431182a3018a 0xd5425681f508aa 0x103458d8d790d16 0x351c2d9854906ee) (w 0x13ec0d284390052 0x5fc00e806f09fe 0x2403182130a02 0x9200ec02d0026))) (q (q (w 0x5c3e68029834a 0x241098063003a 0x22aa025c0130922 0x34743a08157006a) (w 0x1f34035817f04fe 0x10340148173002e 0x84c01680630046 0x12c00e80090026)) (q (w 0x389c4e98362803b 0x10344d18d470df2 0x1ec2014c79f06ee 0x1f34036812b03ee) (w 0x3c40314035802e 0xa4600404b8012 0x18c0378035034a 0x24109801d005a)))) (q (q (q (w 0x4e01184390026 0x4a00ec031089d 0x1ca44ee4029812e 0x1bec04c89ef0ee6) (w 0x1eac20889b90df2 0x226444b866d0032 0x1384004886d1136 0x5c0098023091a)) (q (w 0xa4016879f0526 0x274c5cb84548063 0x26e412586f9018a 0x35c40340358822) (w 0x643cd404f802e 0x138406b80350cda 0x4c0118031091a 0x1a4c0ee40318052))) (q (q (w 0x39e40d486110ace 0x113c3038101157e 0x7201ac48d09c2 0x5cc00b87cd00d6) (w 0x6404f8796803b 0x123427087cb0cda 0xa4c2f5879f034a 0xd202bc377002e)) (q (w 0x5ac02380870356 0x15c27080f90336 0xa40188063003a 0x1234016862f0012) (w 0x4e011801309c2 0x7645188191119 0x92007c00f1145 0x2a5c0378869004e)))))))) (q (q (q (q (q (q (q (w 0x9408488a0804b 0x9600b862f001e 0x125401280e70079 0xb4009822f0266) (w 0x2e44ee40258012 0x2fc0a386d50dd2 0x2294444842301b6 0x94761829310e2)) (q (w 0x5c004822f001e 0x3e01680130c5e 0x37bc4708a7f08b9 0x14843a0873f0162) (w 0x1b46438d110152 0x1a44468b91081a 0x4c31780171166 0x3c0318213005a))) (q (q (w 0x16ec10440258012 0x1a244c081c70f22 0x722013c4bd00ca 0x18dc61185bb0be6) (w 0x1ccc472875f0412 0x10341a883570e5e 0x12f4211816d09f6 0x18dc2f98ea08053)) (q (w 0x1c2c38488e51312 0xa439d80430736 0x1af436280270002 0x13ec27f8e270746) (w 0xd440b6835706ba 0x1bc2aa8423097a 0x4c0d28377081a 0x3c0318213005a)))) (q (q (q (w 0x2a82000c0250012 0x1544009800907ae 0x84c0128001005a 0x9e2000c009001e) (w 0x5c009862f00d2 0x1140254025805a 0x1240ad40278026 0x33c27d81210086)) (q (w 0x29ac0b688bf0e76 0x9c21184bd0052 0x2403181a5081a 0x4012802d00de) (w 0x6004800f0426 0x44c7258f2d0745 0x4dc397875d0386 0x108c2d9801b056e))) (q (q (w 0x25453b84b5098e 0x7340ff8c5a801f 0x407388970037 0x221c00187c7005a) (w 0x2a82012c0090026 0x400980090036 0x22cc04a88068037 0x2012013c01710f2)) (q (w 0x2540ff866d059e 0x9c28d80db001e 0x19b41678874801f 0x16c31c402981ce) (w 0x3c2d085a30b4a 0x36c01381ff0052 0x9401680010036 0x220409d87b0801f))))) (q (q (q (q (w 0x304507876f095a 0x66c33680dd1156 0x108c00b87cd0926 0xb3c0a787ca804f) (w 0x66c0ce87970cda 0x283c6f18ac28053 0x16cc2a4835b0b0e 0x26f2018c3770846)) (q (w 0x3a409182db00fe 0xb3c01887cb0926 0x9c0ff80290cda 0x4012800f0036) (w 0x812007c023005a 0x226c44c888701b6 0x4c00b800910da 0x99c3ff401b801e))) (q (q (w 0x174415a402580ee 0x17ac0898e050806 0xa4c1bb83110836 0x36c25a814701b6) (w 0x13c0128a770846 0x3c01680130036 0x294000401b802e 0x20f43db40258036)) (q (w 0x14400a40278cda 0x150427c8513117a 0x28ea00ac23f033a 0x90437f88e1034e) (w 0x18dc05387930f0e 0x33c070861f0bba 0x14ac53586630cca 0x2c00a84ad029a)))) (q (q (q (w 0x69431784930f2e 0x19b41bb80750846 0x3c7c0a6400b84b2 0x560ce8019047e) (w 0x2c00a883d0f2d 0x9c03a866d04b2 0xa4c00b83770bd6 0x6c03180250aaa)) (q (w 0x400980230012 0xb92000c02d001e 0xffc794400983da 0x3fa005c5e70bd2) (w 0x2ca007c0010922 0x26a009c0011836 0x97c097804d0722 0x4b200ac00100c2))) (q (q (w 0x8cc01c80118022 0x400a848500c2 0x4740f8832a802b 0x6b4030810d009a) (w 0x6600081cd04be 0x540158aa51019 0x22dc35880130fa6 0x407a8019002e)) (q (w 0x5617785668027 0x404980f303b5 0x7bc08880548033 0x40f8825f0432) (w 0x8e0b887b48037 0x43400c801b0215 0x8cc0308391035a 0x4408440198002)))))) (q (q (q (q (q (w 0xe4421c8e0100c6 0x96000823300c2 0x42a00cc1cd0031 0x189c12e8431041e) (w 0xe4418c82d3060e 0x41ce823300c2 0x8cc0308010804f 0x5c43f240298002)) (q (w 0x6400980270052 0x411980610722 0xa62858380804f 0xa4c0eb80c50556) (w 0x5c01384851132 0x9400c823300ee 0x272c3db40258002 0x8c1698381021e))) (q (q (w 0x9400c80170f9a 0x4009800f0466 0xc641698028801f 0x1f54011c0010466) (w 0xa4c20680a302a2 0x64009800f00ee 0x1214008400f804a 0x46000823300c2)) (q (w 0x4400782211129 0x8cc03083910032 0x35c40140138002 0x4400782210426) (w 0x8cc03083910032 0x52007c0010026 0x6b40c3824f010a 0x1c01540138002)))) (q (q (q (w 0x6600081da802b 0x41a012c00101e5 0x403040278002 0xb600082848053) (w 0x282018c0010515 0x405740358002 0x10e00082aa807b 0xb52022c0010595)) (q (w 0x405a40478002 0x12e00082ec8093 0x4f2027c0010765 0x405e40518002) (w 0x15e000820e80ab 0xc2202cc0010591 0x418c405b8002 0x19e000831e80c3))) (q (q (w 0x3d2034c0010669 0x41b6406b8002 0x1be000838080db 0xe72038c0010291) (w 0x41d340758002 0xde000803680f3 0x8ca03dc00101dd 0x40d6407d8002)) (q (w 0x206000823680ff 0x9f2042c00103a1 0x40e540878002 0x23600080ea8117) (w 0x132048c0010219 0x406c404d8002 0x256000812e8127 0x422000c0010071))))) (q (q (q (q (w 0x125408440398912 0x2340854097801e 0x2360ff807f00ce 0xa402d807b0215) (w 0x7d202dc1ff009a 0x1a8470a857906ea 0x18ec0b481670b72 0x26243b9817511d2)) (q (w 0x1d143ff86b711ca 0x3443a587410e7e 0x151c02488930366 0x4745be81e303da) (w 0x223401b8889039a 0x34014800f10d2 0x134062809100fe 0x16c22b81e903fe))) (q (q (w 0x16c41154037812a 0x5941aa8e050ada 0x1dcc0ba8d5b02d2 0x1d043a286b71242) (w 0x103451a81150e96 0x22dc3f8880d097e 0x31400682d10d62 0x16c22b81e9009a)) (q (w 0x7b40248037012a 0xa40ff807f023a 0xe52024c1cd0122 0x1f24041807b84ee) (w 0x1ee25e807a8133 0x239459b85f50e45 0x2c4c055409b9242 0x12040178089051a)))) (q (q (q (w 0x21c08886550026 0x234048800d006a 0x2df43038045012a 0x73400781ff009a) (w 0x16c4005401380fe 0x15b42e78dfb0f5a 0xec017866700e6 0x8e4171846f027e)) (q (w 0x26c3b78013021e 0x5dc0c7808f0d5e 0x26403d87e70992 0x2df430081a10092) (w 0xdc08481cd023a 0x1fc0068029001e 0x7fc02680c50122 0xe404a805b011a))) (q (q (w 0x73400d808d012e 0x73462d809100fe 0x8e4037400b83fe 0x2222009c0290096) (w 0x4c06281d7000a 0x3c446807d0aaa 0x27fa00dc00b001a 0x2ab42e985d1176a)) (q (w 0x1f2425e840d1a0e 0x1ac03c805d0f9a 0x2c149801b034a 0x14cc172401b801a) (w 0x273403b81e30282 0x2c14980290036 0x1403e8013018a 0x43c688401380fa))))))) (q (q (q (q (q (w 0x12f464f80c500de 0x1f42aa80070846 0x18c00782130a02 0x43c100401b8026) (w 0x3812017c00b00de 0x110428285070236 0x248422e8ead0e76 0x108c37a86f711c2)) (q (w 0xbc06289a306ee 0x108c7ae87cf0f9a 0x18c00d807d0aaa 0x4c005800d001e) (w 0xa40c080348037 0x2c03e80770526 0x43c75540358036 0x2c00d8077006a))) (q (q (w 0x6c00988008037 0x3c00d87fe8027 0xd62ed81fa801f 0x10340628973087d) (w 0xb6c01f806f097a 0x6c3db80671eba 0x4c003842300fa 0x2e2c4e64007801e)) (q (w 0xddc01780c51ae2 0x6c0068029100e 0x2c211807d0526 0x1e009800f000e) (w 0x2e03680590215 0x3601280270215 0x3e01380850031 0x2f143f880d51535)))) (q (q (q (w 0x4e00380791126 0x15c17280350015 0x2e03e8029002e 0x66085804f0d1d) (w 0x7fc01483370011 0x3600680188013 0x97404580210059 0x7c417482e500a6)) (q (w 0xa40078055001a 0x2562006c00903fe 0x1fa420684bd0136 0x24a007c0071142) (w 0x7fc01e803100d2 0x17fc03240098012 0x16cc0148071018a 0x222c0d98d788033))) (q (q (w 0x1ac00680091126 0x6e00380170a9e 0x1bc14d808505b5 0x1fa406280d50086) (w 0x14a43a080c1001e 0x240d98013081a 0x146c00d843900d6 0x2a82007c00703fe)) (q (w 0x7fc0068889000a 0x1c00780170a9e 0x22840de87e6801b 0xf6a009c0071146) (w 0x10e43e587cd0106 0x45c402401b800e 0x225c26480d516e2 0x8600388ab0fd2))))) (q (q (q (q (w 0x12d426381170a11 0x1f941ed801f0b0e 0x17c3ef87eb0fda 0x16cc1ad81790182) (w 0x3d74002801b0042 0x1ac00486b10026 0x5c0ff800f001a 0x140008010800b)) (q (w 0x2602885548003 0x3662006cf5d0f89 0x1c00b866d03fa 0x1ac03c400f800a) (w 0x103405180808023 0x1ac4544013800a 0x44000802b0026 0x6dc030821e8003))) (q (q (w 0x1f342d9840d0c92 0x7f44d987cb0f92 0x1c0028001002e 0x193c22480468023) (w 0x1d402280230016 0x153c0fe802900fa 0x18bc0088077002e 0x1c00282930002)) (q (w 0x32000c0050012 0x54a004c001001e 0x5c0fe800114a2 0x3c00380050012) (w 0x3c55040098002 0x1c000800908ae 0x102004c4390003 0x22d472e81bb0d42)))) (q (q (q (w 0x23944f7877304a2 0x1bdc37c86fb119e 0x400285490b66 0x2e00280771346) (w 0x1f32006c0330009 0x14403c87cb07ae 0x14006806b002e 0x1ac2007c0070002)) (q (w 0x21c43e488a30016 0x1ac00b800f1142 0x2e4fc8007001a 0x327c08780c500dd) (w 0xbe4402850119f6 0x5425e80030846 0x3600380010016 0x12f400182f90031))) (q (q (w 0x34000800b002a 0xe0058003007e 0x2c001849500e9 0x24002801703fa) (w 0x744554003800e 0x5400b8003043a 0x400380090016 0x7f433680448003)) (w 0x1c0028001002e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h122 h123 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753221 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3971 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1001,(R u36 Z2016 36),(R u121 Z2939 121)⟩,⟨⟨Z178,Z4093,Z178,Z178⟩,(R u85 Z1171 85),(R Z2222 u123 123),Z3328⟩,⟨Z502,(R u124 Z1440 124),Z2389,Z3620⟩,⟨Z719,Z1808,Z2626,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3996,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1041,Z2064,(R u57 Z3111 57)⟩,⟨⟨(R Z379 u16 16),Z4133,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1235,(R u101 Z2311 101),Z3424⟩,⟨(R Z538 u27 27),Z1544,(R (R Z2457 u16 16) u44 44),Z3707⟩,⟨(R (R Z826 u79 79) u96 96),(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37),Z3900⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,Z1076,(R (R Z2141 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨(R u65 Z447 65),Z1325,Z2343,Z3496⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2485,Z3759⟩,⟨Z901,(R u37 Z1910 37),Z2778,Z3926⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R (R Z2194 u44 44) u59 59),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z479,(R u91 Z1381 91),Z2368,Z3564⟩,⟨Z616,Z1729,Z2580,Z3791⟩,⟨Z934,(R u37 Z1959 37),(R u56 Z2862 56),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3975 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1013 u28 28) u52 52),(R u56 (R u36 Z2023 36) 56),(R u121 Z2943 121)⟩,⟨⟨(R Z189 u100 100),Z4115,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u56 (R u32 Z1191 32) 56),(R u124 Z2255 124),Z3337⟩,⟨Z506,(R u85 Z1475 85),(R Z2406 u63 63),Z3652⟩,⟨Z723,(R Z1813 u100 100),Z2639,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1053 21),(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3434⟩,⟨Z547,(R Z1548 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3713⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101),Z3907⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),Z2147,(R Z3210 u122 122)⟩,⟨Z462,(R Z1337 u122 122),Z2348,Z3506⟩,⟨Z596,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3763⟩,⟨Z908,(R u101 Z1932 101),Z2799,Z3931⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4081,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1142 21),Z2198,(R u127 (R u124 Z3291 124) 127)⟩,⟨Z486,(R (R u91 Z1391 91) u123 123),Z2372,Z3570⟩,⟨Z622,Z1758,(R Z2591 u122 122),Z3823⟩,⟨(R Z957 u27 27),(R u37 Z1969 37),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1020,(R u56 (R u36 Z2030 36) 56),(R u124 Z3096 124)⟩,⟨⟨(R Z270 u5 5),Z4119,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1199 32),(R u124 Z2265 124),Z3351⟩,⟨Z513,(R u85 Z1487 85),(R u127 Z2414 127),Z3658⟩,⟨Z743,(R u36 Z1825 36),(R Z2645 u123 123),Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u121 Z2100 121),Z3166⟩,⟨⟨(R u1 Z408 1),Z4146,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1280 121),Z2332,Z3445⟩,⟨(R Z560 u79 79),(R u32 Z1561 32),Z2468,Z3719⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),Z2753,Z3911⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4029,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R Z2167 u122 122),(R u127 Z3245 127)⟩,⟨Z470,(R u91 Z1368 91),Z2356,Z3512⟩,⟨Z602,(R u101 (R u65 Z1703 65) 101),Z2541,Z3776⟩,⟨Z923,(R u101 Z1936 101),(R u56 Z2812 56),Z3935⟩⟩,⟨⟨⟨Z158,Z4085,Z158,Z158⟩,(R u85 Z1157 85),Z2205,Z3317⟩,⟨Z492,(R u91 Z1423 91),Z2376,Z3612⟩,⟨(R (R Z670 u69 69) u79 79),Z1765,Z2607,Z3828⟩,⟨(R u91 Z970 91),(R u101 Z1986 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R (R Z2058 u100 100) u120 120),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z288,Z4126,Z288,Z288⟩,Z1214,(R u37 Z2278 37),Z3401⟩,⟨Z521,Z1532,(R Z2430 u79 79),Z3665⟩,⟨Z814,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u124 Z2682 124),Z3896⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),Z2117,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2339,Z3460⟩,⟨(R (R Z587 u16 16) u44 44),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2475,Z3746⟩,⟨Z894,(R u37 Z1906 37),(R u56 Z2767 56),Z3920⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),Z2183,(R u127 Z3252 127)⟩,⟨Z474,(R u91 Z1373 91),Z2362,Z3522⟩,⟨Z612,(R u36 Z1724 36),(R (R Z2565 u52 52) u58 58),Z3783⟩,⟨Z928,(R u101 Z1940 101),(R u127 Z2850 127),Z3942⟩⟩,⟨⟨⟨Z162,Z4089,Z162,Z162⟩,(R u85 Z1167 85),(R Z2217 u123 123),Z3322⟩,⟨Z498,(R u124 (R u91 Z1430 91) 124),Z2382,Z3616⟩,⟨Z708,(R u36 Z1774 36),(R Z2617 u52 52),Z3832⟩,⟨(R u91 Z982 91),(R u101 Z1997 101),(R u57 Z2926 57),(R Z3964 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3972 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1010 u28 28),(R u56 (R u36 Z2017 36) 56),(R u121 Z2940 121)⟩,⟨⟨Z179,Z4099,Z179,Z179⟩,Z1182,Z2250,Z3331⟩,⟨Z503,Z1447,Z2391,Z3632⟩,⟨Z720,Z1809,Z2627,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3997,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1045 21),(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨⟨Z391,Z4134,Z391,Z391⟩,(R u57 Z1242 57),(R u101 Z2313 101),Z3427⟩,⟨(R u91 Z541 91),Z1545,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3708⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37),Z3901⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4021,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R Z2142 u58 58),(R Z3206 u122 122)⟩,⟨(R u65 Z450 65),Z1326,Z2344,Z3500⟩,⟨Z592,Z1659,Z2486,Z3760⟩,⟨Z903,(R u37 Z1911 37),Z2796,Z3927⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,(R u21 Z1131 21),(R (R Z2195 u44 44) u59 59),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z480,(R u91 Z1384 91),Z2369,Z3566⟩,⟨Z617,Z1737,Z2583,Z3792⟩,⟨Z936,(R u37 Z1960 37),(R u56 Z2863 56),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3976 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1014 u28 28) u52 52),(R u56 Z2025 56),(R u121 Z2944 121)⟩,⟨⟨(R Z190 u100 100),Z4116,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u32 Z1193 32),(R u124 Z2259 124),Z3339⟩,⟨Z507,(R u85 Z1481 85),Z2409,Z3653⟩,⟨Z736,(R Z1814 u100 100),(R Z2641 u123 123),Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4001,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z403,Z4141,Z403,Z403⟩,(R u121 Z1271 121),Z2325,Z3436⟩,⟨(R u91 Z548 91),(R Z1550 u96 96),Z2462,Z3715⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),(R u101 (R u85 Z2742 85) 101),Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1086 21),Z2152,(R u127 Z3239 127)⟩,⟨Z463,(R Z1338 u122 122),Z2349,Z3508⟩,⟨Z597,(R u37 (R u1 Z1678 1) 37),Z2511,Z3764⟩,⟨Z920,(R u101 Z1933 101),(R Z2802 u120 120),Z3932⟩⟩,⟨⟨⟨Z155,Z4082,Z155,Z155⟩,(R u21 Z1143 21),Z2200,(R u127 Z3293 127)⟩,⟨Z488,(R (R u91 Z1392 91) u123 123),Z2373,Z3591⟩,⟨Z630,(R Z1760 u100 100),(R Z2592 u122 122),Z3824⟩,⟨(R Z962 u27 27),(R u37 Z1970 37),(R u56 (R Z2882 u52 52) 56),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,(R u56 Z2031 56),(R u124 Z3097 124)⟩,⟨⟨(R Z272 u5 5),Z4122,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u56 (R u32 Z1200 32) 56),(R u124 Z2268 124),Z3372⟩,⟨Z516,(R u85 Z1488 85),(R u127 Z2416 127),Z3660⟩,⟨(R Z747 u16 16),(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2646 u123 123),Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4005,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),(R u121 Z2102 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4148,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,Z2333,Z3454⟩,⟨Z565,(R (R Z1579 u27 27) u63 63),Z2470,Z3721⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R u56 Z2764 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R Z2168 u122 122),(R u127 Z3246 127)⟩,⟨Z471,(R u91 Z1369 91),Z2358,Z3514⟩,⟨Z603,(R u101 (R u65 Z1704 65) 101),Z2560,Z3778⟩,⟨Z924,(R u101 Z1937 101),(R u56 Z2813 56),Z3938⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4086,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1158 85),Z2207,Z3318⟩,⟨Z495,(R u124 (R u91 Z1424 91) 124),Z2377,Z3613⟩,⟨Z671,(R u36 Z1770 36),Z2613,Z3829⟩,⟨(R u91 Z971 91),(R u101 Z1987 101),(R u57 Z2923 57),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3991,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1038,(R (R Z2060 u100 100) u120 120),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R Z296 u69 69),Z4127,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,(R u101 Z2304 101),Z3412⟩,⟨Z525,Z1533,Z2435,Z3666⟩,⟨Z816,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u124 Z2688 124),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4013,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1069 85),Z2135,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4159,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1312 u28 28) u58 58),Z2340,Z3467⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2477,Z3752⟩,⟨Z896,(R u37 Z1907 37),(R u56 Z2768 56),Z3921⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),Z2188,(R u127 Z3253 127)⟩,⟨Z475,(R u91 Z1375 91),Z2365,Z3524⟩,⟨Z613,(R u36 Z1726 36),(R (R Z2567 u52 52) u58 58),Z3784⟩,⟨Z929,(R u101 Z1941 101),Z2851,Z3943⟩⟩,⟨⟨⟨Z172,Z4090,Z172,Z172⟩,(R u85 Z1168 85),(R Z2219 u123 123),Z3323⟩,⟨Z499,Z1434,Z2383,Z3617⟩,⟨Z709,(R u36 Z1775 36),(R (R Z2618 u52 52) u59 59),Z3833⟩,⟨Z985,(R u101 Z1998 101),(R u57 Z2927 57),(R Z3967 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3973 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1011 u28 28) u52 52),(R u56 Z2019 56),(R u121 Z2941 121)⟩,⟨⟨Z181,Z4100,Z181,Z181⟩,(R u32 Z1187 32),(R u124 Z2252 124),Z3333⟩,⟨Z504,(R u21 Z1461 21),Z2395,Z3635⟩,⟨Z721,Z1810,Z2630,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1049 21),(R u57 Z2070 57),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z400,Z4135,Z400,Z400⟩,(R u57 Z1245 57),(R u101 Z2316 101),Z3432⟩,⟨Z542,Z1546,(R (R Z2459 u16 16) u64 64),Z3710⟩,⟨Z830,(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37),Z3904⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1079 21),(R (R Z2143 u44 44) u58 58),(R Z3207 u122 122)⟩,⟨Z459,Z1331,Z2345,Z3501⟩,⟨Z593,(R u37 (R u1 Z1666 1) 37),Z2487,Z3761⟩,⟨Z904,(R u37 Z1913 37),Z2797,Z3929⟩⟩,⟨⟨⟨Z149,Z4045,Z149,Z149⟩,(R u21 Z1132 21),(R Z2196 u59 59),(R u127 (R Z3262 u123 123) 127)⟩,⟨Z481,(R (R u91 Z1389 91) u123 123),Z2370,Z3568⟩,⟨Z619,Z1755,(R Z2588 u122 122),Z3816⟩,⟨Z943,(R u37 Z1961 37),(R u56 Z2875 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3979 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1015 u28 28) u52 52),(R u56 (R u36 Z2028 36) 56),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z191 u100 100),Z4117,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u56 Z1195 56),(R u124 Z2261 124),Z3340⟩,⟨Z509,(R u85 Z1482 85),(R u127 Z2411 127),Z3654⟩,⟨Z737,(R u36 Z1819 36),(R Z2642 u123 123),Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R u121 Z2093 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z404,Z4142,Z404,Z404⟩,(R u121 (R u91 Z1274 91) 121),Z2329,Z3437⟩,⟨(R u91 Z554 91),Z1553,Z2464,Z3716⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101),Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R Z2164 u122 122),(R u127 Z3240 127)⟩,⟨Z465,(R Z1339 u122 122),Z2351,Z3509⟩,⟨Z598,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3774⟩,⟨Z921,(R u101 Z1934 101),(R Z2803 u120 120),Z3933⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4083,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1144 21),Z2201,(R u127 (R u124 Z3296 124) 127)⟩,⟨Z489,(R (R u91 Z1393 91) u123 123),Z2374,Z3608⟩,⟨(R Z643 u5 5),(R Z1761 u100 100),(R Z2593 u122 122),Z3826⟩,⟨(R u91 Z967 91),(R u37 Z1972 37),(R (R u56 Z2883 56) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1031,Z2046,(R u124 Z3098 124)⟩,⟨⟨Z284,Z4124,Z284,Z284⟩,(R u56 Z1201 56),(R Z2271 u100 100),Z3376⟩,⟨Z517,(R u85 Z1493 85),(R u127 Z2420 127),Z3661⟩,⟨(R Z748 u16 16),(R (R u36 Z1840 36) u44 44),(R u124 Z2675 124),Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1065 85),(R u121 Z2106 121),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1296,Z2335,Z3456⟩,⟨Z567,(R u127 (R u91 Z1592 91) 127),Z2472,Z3724⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),(R u56 Z2765 56),Z3918⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R Z2169 u122 122),(R u127 Z3247 127)⟩,⟨Z472,(R u91 Z1370 91),Z2359,Z3515⟩,⟨Z606,Z1712,(R (R Z2562 u52 52) u58 58),Z3780⟩,⟨Z925,(R u101 Z1938 101),(R Z2832 u63 63),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4087,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1159 85),Z2211,Z3319⟩,⟨Z496,(R u91 Z1428 91),Z2379,Z3614⟩,⟨(R (R Z694 u16 16) u30 30),(R u36 Z1771 36),(R (R Z2615 u52 52) u59 59),Z3830⟩,⟨Z972,(R u101 Z1995 101),(R u57 Z2924 57),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,Z1039,(R (R Z2062 u100 100) u120 120),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R Z298 u69 69),Z4128,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1230 u96 96) u120 120),(R u101 Z2307 101),Z3417⟩,⟨Z530,Z1536,Z2437,Z3668⟩,⟨Z818,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2696 u100 100) u120 120),Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4014,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R (R Z2138 u44 44) u58 58),Z3193⟩,⟨(R u65 Z443 65),(R (R Z1313 u30 30) u58 58),Z2341,Z3491⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2482,Z3756⟩,⟨Z897,(R u37 Z1908 37),Z2770,Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R (R Z2191 u44 44) u59 59),(R u127 Z3257 127)⟩,⟨Z476,(R u91 Z1378 91),Z2366,Z3525⟩,⟨Z614,(R u36 Z1727 36),Z2570,Z3786⟩,⟨Z930,Z1957,(R u127 Z2852 127),Z3944⟩⟩,⟨⟨⟨Z173,Z4091,Z173,Z173⟩,(R u85 Z1169 85),(R Z2220 u123 123),Z3325⟩,⟨Z500,(R u124 Z1435 124),Z2386,Z3618⟩,⟨Z713,Z1782,(R (R Z2619 u52 52) u59 59),Z3835⟩,⟨Z989,(R u101 Z2000 101),(R u57 Z2928 57),(R Z3968 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3974 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1012 u52 52),(R u36 Z2022 36),(R u121 Z2942 121)⟩,⟨⟨Z184,Z4114,Z184,Z184⟩,(R u56 Z1189 56),Z2253,Z3335⟩,⟨Z505,(R Z1470 u30 30),Z2400,Z3641⟩,⟨Z722,Z1811,Z2636,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3999,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1052 21),(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨⟨Z401,Z4136,Z401,Z401⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2317 101),Z3433⟩,⟨(R u91 Z546 91),(R Z1547 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3712⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37),Z3905⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),Z2145,(R Z3209 u122 122)⟩,⟨Z460,(R Z1336 u122 122),Z2346,Z3505⟩,⟨Z595,(R u37 (R u1 Z1672 1) 37),Z2488,Z3762⟩,⟨Z906,(R u37 Z1915 37),Z2798,Z3930⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4048,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1140 21),Z2197,(R u127 (R Z3263 u123 123) 127)⟩,⟨Z484,(R (R u91 Z1390 91) u123 123),Z2371,Z3569⟩,⟨Z621,Z1757,(R Z2589 u122 122),Z3820⟩,⟨Z946,(R u37 Z1962 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,(R u36 Z2029 36),(R u124 Z3095 124)⟩,⟨⟨Z247,Z4118,Z247,Z247⟩,(R u56 (R u32 Z1197 32) 56),Z2262,Z3341⟩,⟨Z512,(R u85 Z1484 85),Z2413,Z3656⟩,⟨Z740,(R u36 Z1822 36),(R Z2644 u123 123),Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4003,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1061 85),(R u121 Z2096 121),Z3158⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,(R u121 (R u91 Z1277 91) 121),Z2330,Z3439⟩,⟨(R u91 Z558 91),(R u32 Z1556 32),Z2466,Z3718⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101),Z3910⟩⟩,⟨⟨⟨Z113,Z4028,Z113,Z113⟩,(R u85 Z1104 85),(R Z2166 u122 122),(R u127 Z3241 127)⟩,⟨Z469,(R Z1340 u122 122),Z2353,Z3510⟩,⟨Z600,(R u101 (R u65 Z1698 65) 101),Z2537,Z3775⟩,⟨Z922,(R u101 Z1935 101),Z2806,Z3934⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4084,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1156 85),Z2203,(R u124 Z3302 124)⟩,⟨Z491,(R u91 Z1422 91),Z2375,Z3610⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1762 u100 100),Z2594,Z3827⟩,⟨Z969,(R u101 Z1985 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3989,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1036,Z2052,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z287,Z4125,Z287,Z287⟩,(R u56 (R u32 Z1202 32) 56),Z2276,Z3397⟩,⟨Z519,Z1496,(R u127 Z2425 127),Z3663⟩,⟨(R Z749 u16 16),(R (R u36 Z1841 36) u52 52),Z2677,Z3895⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4007,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),Z2112,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z429,Z4152,Z429,Z429⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2336,Z3458⟩,⟨(R (R Z586 u16 16) u28 28),(R u127 (R u91 Z1597 91) 127),Z2474,Z3742⟩,⟨Z883,Z1905,(R u56 Z2766 56),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),Z2170,(R u127 Z3251 127)⟩,⟨Z473,(R u91 Z1372 91),Z2361,Z3521⟩,⟨Z609,(R u36 Z1723 36),(R (R Z2563 u52 52) u58 58),Z3782⟩,⟨Z927,(R u101 Z1939 101),(R u127 Z2849 127),Z3941⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4088,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1166 85),Z2214,Z3321⟩,⟨Z497,(R u124 (R u91 Z1429 91) 124),Z2380,Z3615⟩,⟨(R (R Z697 u16 16) u30 30),(R u36 Z1773 36),(R (R Z2616 u52 52) u59 59),Z3831⟩,⟨(R u91 Z980 91),(R u101 Z1996 101),(R u57 Z2925 57),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3995,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1040,(R (R Z2063 u100 100) u120 120),Z3105⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4131,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1232 u96 96) u120 120),(R u101 Z2310 101),Z3420⟩,⟨(R Z533 u27 27),Z1543,(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨Z821,(R u37 Z1873 37),Z2700,Z3899⟩⟩,⟨⟨⟨Z87,Z4017,Z87,Z87⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2140 u44 44) u58 58),Z3204⟩,⟨(R u65 Z446 65),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2342,Z3495⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2484,Z3758⟩,⟨Z898,(R u37 Z1909 37),Z2771,Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R (R Z2193 u44 44) u59 59),(R u127 (R Z3258 u123 123) 127)⟩,⟨Z478,(R u91 Z1379 91),Z2367,Z3563⟩,⟨Z615,(R u36 Z1728 36),Z2579,Z3789⟩,⟨Z932,Z1958,(R Z2855 u120 120),Z3947⟩⟩,⟨⟨⟨Z175,Z4092,Z175,Z175⟩,(R u85 Z1170 85),(R Z2221 u123 123),Z3327⟩,⟨Z501,(R u124 Z1436 124),Z2387,Z3619⟩,⟨Z718,Z1785,Z2623,Z3854⟩,⟨Z992,Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3970 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
