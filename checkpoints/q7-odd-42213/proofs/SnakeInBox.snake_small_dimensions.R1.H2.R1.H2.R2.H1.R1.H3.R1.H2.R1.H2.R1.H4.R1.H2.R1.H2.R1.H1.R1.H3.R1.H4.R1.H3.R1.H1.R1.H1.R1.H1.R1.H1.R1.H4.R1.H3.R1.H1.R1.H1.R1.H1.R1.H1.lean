import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17046896766) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 7315496973) (lf 1666398938913718322)) (node (node (lf 15944059559941) (lf 126456051843126) (lf 15944059559941) (lf 15944059559941)) (lf 16040468655) (lf 1531270608053633044) (lf 17249067233)) (node (lf 7822122132367603810436) (lf 855785096552431766) (lf 123710025195735) (lf 3506487)) (node (lf 12819062927) (lf 581699) (lf 130857387475110) (lf 3342697))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331929608) (lf 7449862223) (lf 8389615675)) (node (node (lf 13892706439) (lf 16913031292) (lf 13892706439) (lf 13892706439)) (lf 11879702697) (lf 122060220809414) (lf 3416479)) (node (lf 14429642899) (lf 4228341787) (lf 9371954918371161194702) (lf 3227975)) (node (lf 6509830161) (lf 14295801989) (lf 13429720636300764741676) (lf 3187075))) (node (node (node (lf 10134560903) (lf 17046683683) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 1712335) (lf 208915598884972)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 16846119067) (lf 3391773)) (node (lf 1270046982634954770) (lf 103915996946589) (lf 106993846205060452603936802) (lf 3473749)) (node (lf 1466531) (lf 15503777927) (lf 13503584176538449985582) (lf 10201726992))) (node (node (node (lf 9731907719) (lf 100067638165556) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 6107603027) (lf 1720444884831944766)) (node (node (lf 99516071190675) (lf 16644882534) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 139103053717661) (lf 3244331)) (node (lf 1279039888305586188) (lf 12819325111) (lf 125909249589412) (lf 3195235)) (node (lf 125906229469349) (lf 745549) (lf 16040730801) (lf 1245219)))) (node (node (node (node (lf 1597573) (lf 100066027552796) (lf 1597573) (lf 1597573)) (lf 127004935774343) (lf 14832738501) (lf 1859795)) (node (node (lf 95117487743109) (lf 138550679928886) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 120960574963908) (lf 17249018081)) (node (lf 1252030384766599174) (lf 136901614297269) (lf 140202833862871) (lf 3522875)) (node (lf 14966513807) (lf 1630403) (lf 197919140249640) (lf 3211631))) (node (node (node (lf 11074117765) (lf 1597603) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 14966972615) (lf 114248139091603012690067514)) (node (node (lf 114910844559501) (lf 123159530176596) (lf 114910844559501) (lf 114910844559501)) (lf 11879686289) (lf 999917328870719638) (lf 3383707)) (node (lf 14429905047) (lf 12819341499) (lf 193520556818464) (lf 3195211)) (node (lf 10805780625) (lf 125907840311429) (lf 15906676909) (lf 3375485))) (node (node (node (lf 13355835527) (lf 11274838056) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 14027448465) (lf 141304224653533)) (node (node (lf 7748434236364146507923) (lf 15033262176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 123709890977949) (lf 3178789)) (node (lf 10537361555) (lf 851282596235411612) (lf 59930430972003) (lf 3408215)) (node (lf 55528357437477) (lf 8486466157489704943750) (lf 17114718415) (lf 98965710602256))) (node (node (node (lf 84122371432581) (lf 117659824472116) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 6107586579) (lf 141304358985919)) (node (node (lf 117110136283283) (lf 2031851) (lf 117110136283283) (lf 117110136283283)) (lf 34638307581975) (lf 9298167940976811344028) (lf 3244337)) (node (lf 121508719730843) (lf 140200551833775) (lf 57731273252903) (lf 3424613)) (node (lf 6641602578041397330052) (lf 1679555) (lf 140753462198480) (lf 12215058486)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 15906480269) (lf 2097401)) (node (node (lf 112711552868493) (lf 15033983072) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 1761367) (lf 3195139)) (node (lf 118207768879251) (lf 101716973658265) (lf 17114603743) (lf 3506497)) (node (lf 999903581619568790) (lf 55531042086981) (lf 1007723) (lf 3342703))) (node (node (node (lf 13221798021) (lf 15302156388) (lf 13221798021) (lf 13221798021)) (lf 828755251310133384) (lf 14966972559) (lf 17114816731)) (node (node (lf 7674638256168252850316) (lf 16644735060) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691421747) (lf 12765696389844703002650) (lf 3178773)) (node (lf 101715094446217) (lf 12819325083) (lf 141302345474257) (lf 3342667)) (node (lf 123705863938201) (lf 56630687948871) (lf 139104127590605) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 123156577386536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 15101206733) (lf 1153060609606910172)) (node (node (lf 46732801122323) (lf 139653010145376) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 123709890928845) (lf 3309863)) (node (lf 12550627475) (lf 1135011022027194524) (lf 59930430971973) (lf 3539287)) (node (lf 55528894341157) (lf 14027366537) (lf 140203773452463) (lf 117657408552976))) (node (node (node (lf 10268778629) (lf 138550545711156) (lf 10268778629) (lf 10268778629)) (lf 4228259887) (lf 14698602707) (lf 1153061709118423230)) (node (node (lf 99516071190661) (lf 17047576702) (lf 99516071190661) (lf 99516071190661)) (lf 1396149973036613654) (lf 1826911) (lf 3424565)) (node (lf 8117288054694580748428) (lf 175926021586976) (lf 13208364209916567371814) (lf 3359079)) (node (lf 1368103) (lf 1794243) (lf 140753461969072) (lf 14362542166)))) (node (node (node (node (lf 1409359877) (lf 138548935098396) (lf 1409359877) (lf 1409359877)) (lf 57727649128485) (lf 7449747535) (lf 17181909176)) (node (node (lf 9731956871) (lf 1597547) (lf 9731956871) (lf 9731956871)) (lf 3288702993) (lf 1540278906820018198) (lf 3293443)) (node (lf 100615582834823) (lf 833265998702641304) (lf 140202699579599) (lf 3227973)) (node (lf 1318945) (lf 14295867589) (lf 2056427) (lf 3424627))) (node (node (node (lf 4764803079) (lf 2031651) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 53331750412305) (lf 2072701)) (node (node (lf 82814444134824463330082835) (lf 125358687682646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405331) (lf 14967070931) (lf 3195163)) (node (lf 828746454143238280) (lf 9224227824150620029082) (lf 1153045214564843680) (lf 3342673)) (node (lf 417827) (lf 15503843527) (lf 69826438291535) (lf 3408255))) (node (node (node (lf 1188959098322862084) (lf 15771959336) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12685025453) (lf 1712273) (lf 1153060608667254972)) (node (node (lf 46732801122309) (lf 138553766936676) (lf 46732801122309) (lf 46732801122309)) (lf 101716973625493) (lf 123709890863261) (lf 3457321)) (node (lf 1286173) (lf 4228309039) (lf 13134568226422340206628) (lf 3408225)) (node (lf 99517413531813) (lf 13289160840) (lf 17248936173) (lf 16644177936))) (node (node (node (lf 11342585993) (lf 116560447045686) (lf 11342585993) (lf 11342585993)) (lf 7449600047) (lf 1744981) (lf 17249067261)) (node (lf 117108525670533) (lf 101717107859607) (lf 69825498701911) (lf 3359031)) (node (lf 12819112091) (lf 175926021586976) (lf 131407143297191) (lf 3506535)) (node (lf 56628540203047) (lf 7315529805) (lf 1007667) (lf 1245291))))) (node (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 14027432133) (lf 2056419)) (node (node (lf 24740957921293) (lf 12214689846) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 1531270608053633044) (lf 17249050873)) (node (lf 1237015) (lf 855784546461073558) (lf 140202833862875) (lf 3522871)) (node (lf 14966546575) (lf 680003) (lf 57731273498665) (lf 3178861))) (node (node (node (lf 10000343173) (lf 12215148598) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331913224) (lf 14027448519) (lf 8523833435)) (node (node (lf 927837190414786694) (lf 17046683715) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702673) (lf 122060220809366) (lf 3449251)) (node (lf 118209782145171) (lf 8254906427) (lf 1843297) (lf 3293511)) (node (lf 10805813401) (lf 15369543813) (lf 13429788191944845393964) (lf 3219847))) (node (node (node (lf 11208302727) (lf 17046986878) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 14027448465) (lf 25502392428)) (node (node (lf 14161207443) (lf 139652339056726) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 9224371956933029675162) (lf 3440925)) (node (lf 1270064574820999186) (lf 139100905971885) (lf 15504023779) (lf 3490133)) (node (lf 1859747) (lf 127008023109831) (lf 17114718439) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 12080144436) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 5704933395) (lf 1720444884026638398)) (node (node (lf 117108257235091) (lf 138553901154406) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 139103053652125) (lf 3309867)) (node (lf 103914654638235) (lf 140200551866551) (lf 129757741613220) (lf 3309923)) (node (lf 125905424130181) (lf 745551) (lf 17248919761) (lf 1335448)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 15906480325) (lf 1859763)) (node (node (lf 112709673787525) (lf 139650191573046) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 120960574963860) (lf 1157564759124410592)) (node (lf 1252047976952643590) (lf 101717107875993) (lf 15101321431) (lf 3375425)) (node (lf 14966841487) (lf 1728707) (lf 893035) (lf 3244399))) (node (node (node (lf 13221601413) (lf 14228414548) (lf 13221601413) (lf 13221601413)) (lf 6789194545579406164104) (lf 16040714439) (lf 17114833147)) (node (node (lf 6493974569610265067656) (lf 125358553464916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879653521) (lf 1794139) (lf 3211529)) (node (lf 118209782145159) (lf 12685107355) (lf 1585320401457250336) (lf 3244363)) (node (lf 15100813465) (lf 125908377182341) (lf 16980484301) (lf 3391869))) (node (node (node (lf 11208417415) (lf 13087604776) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 15101206733) (lf 141304224653501)) (node (node (lf 1220629) (lf 15772418144) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 139103053766869) (lf 3227941)) (node (lf 12550643867) (lf 1135011022429913260) (lf 57731139264549) (lf 3424599)) (node (lf 29139809902597) (lf 14027382981) (lf 17114718383) (lf 100065222246416))) (node (node (node (lf 92918464454789) (lf 123157382692916) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 14430150867) (lf 141304358887615)) (node (node (lf 86321931657349) (lf 16912449643) (lf 86321931657349) (lf 86321931657349)) (lf 1396149973036711974) (lf 9298167940976811278492) (lf 3227955)) (node (lf 121506572181645) (lf 17114325175) (lf 56631493189671) (lf 3457381)) (node (lf 8412490009117514285188) (lf 1794253) (lf 140753462198448) (lf 1245251)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 1695823) (lf 17181909176)) (node (node (lf 112711552966797) (lf 15302418532) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 52232641372183) (lf 3227907)) (node (lf 10268893319) (lf 136901614280873) (lf 140202699612375) (lf 3522881)) (node (lf 999903581619568782) (lf 55531042021381) (lf 1941739) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 15436374118) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 828759099802173576) (lf 16040714383) (lf 17114816699)) (node (node (lf 7674638256168252850312) (lf 138552693194836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 14967087323) (lf 3211543)) (node (lf 6789122479188201341064) (lf 16845889723) (lf 1153045214564942032) (lf 3178833)) (node (lf 123705863905425) (lf 56630687883271) (lf 139104127590573) (lf 3539325))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 14027432081) (lf 1153060609606910140)) (node (node (lf 29139004465157) (lf 126459138850916) (lf 29139004465157) (lf 29139004465157)) (lf 1387137825643986964) (lf 139103322218709) (lf 3375401)) (node (lf 14698111123) (lf 1564735) (lf 57731139018789) (lf 3391835)) (node (lf 55528894275589) (lf 13960265924) (lf 131407143362735) (lf 123154966773776))) (node (node (node (lf 11342520453) (lf 139650057355316) (lf 11342520453) (lf 11342520453)) (lf 7449485359) (lf 14430134419) (lf 1153061708313116862)) (node (node (lf 117108257235077) (lf 16913465468) (lf 117108257235077) (lf 117108257235077)) (lf 11437260579116744491030) (lf 53332690034775) (lf 3473717)) (node (lf 8117414157133615939732) (lf 21475344432) (lf 13208337187768711561254) (lf 3408231)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 140753327751344) (lf 15033630816)))) (node (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 10920688686960707141640) (lf 6375989319) (lf 2056315)) (node (node (lf 11745239183) (lf 2031683) (lf 11745239183) (lf 11745239183)) (lf 3288670225) (lf 12617996332616565440534) (lf 3318163)) (node (lf 118207768879239) (lf 1116994424628740264) (lf 14967038159) (lf 3293509)) (node (lf 2214830097) (lf 15369609413) (lf 1941613) (lf 3539315))) (node (node (node (lf 2617434119) (lf 2031779) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 53331750395921) (lf 208915598884972)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 92484965266054652776169490) (lf 16846151899) (lf 3244315)) (node (lf 828750302635278472) (lf 103916399665309) (lf 1153045214430625952) (lf 3375445)) (node (lf 811043) (lf 13893165191) (lf 69826438291503) (lf 3441023))) (node (node (node (lf 1188972292462395396) (lf 16644374568) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 11879686285) (lf 15101206673) (lf 2089087)) (node (node (lf 10182836931262867980292) (lf 139653278580836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103915996881045) (lf 139103322218653) (lf 3522857)) (node (lf 18143888236565) (lf 8523341879) (lf 13134550210374361710628) (lf 3490145)) (node (lf 95119098552453) (lf 13960265864) (lf 16040960209) (lf 138548129792016))) (node (node (node (lf 11342651529) (lf 117659958689846) (lf 11342651529) (lf 11342651529)) (lf 11879702695) (lf 186922681647172) (lf 141304359002337)) (node (lf 117110136348821) (lf 855785096552530086) (lf 69825498701903) (lf 3408183)) (node (lf 10805764239) (lf 21475229728) (lf 130857387704518) (lf 3539303)) (node (lf 56628540137479) (lf 5436448781) (lf 811091) (lf 1925272))))) (node (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (lf 100616656707719) (lf 14832771277) (lf 2056403)) (node (node (lf 42333143965709) (lf 15772074038) (lf 42333143965709) (lf 42333143965709)) (lf 11745419407) (lf 186922681532436) (lf 141304224751841)) (node (lf 47832446984211) (lf 101717107974313) (lf 15101321435) (lf 3359035)) (node (lf 14966841499) (lf 811075) (lf 197919140266084) (lf 3309933))) (node (node (node (lf 11074084997) (lf 548899) (lf 11074084997) (lf 11074084997)) (lf 101716705222823) (lf 14966989007) (lf 8523833403)) (node (node (lf 82209907429036952849072136) (lf 17047249022) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318390276241) (lf 118211594469526) (lf 3514795)) (node (lf 12282159239) (lf 8254873627) (lf 193520556818512) (lf 3342663)) (node (lf 10805813393) (lf 125908377247941) (lf 16980484325) (lf 3277179))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 15101206735) (lf 141304224768221)) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 123709890978005) (lf 3490077)) (node (lf 1270064576834273307) (lf 139100905971869) (lf 8634112179769926238370) (lf 3539285)) (node (lf 1351717) (lf 118211393151111) (lf 16040911055) (lf 10939924496))) (node (node (node (lf 10268778631) (lf 13087703092) (lf 10268778631) (lf 10268778631)) (lf 12684992653) (lf 6107619411) (lf 14093884496544365527102)) (node (node (lf 99516339626131) (lf 139653412798566) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 9298167940976811344076) (lf 3326251)) (node (lf 121506572230805) (lf 17114325179) (lf 1892455) (lf 3375461)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 17248919729) (lf 11275534376)))) (node (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 13758931085) (lf 1728691)) (node (node (lf 95118293082253) (lf 14228676692) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 117112082825364) (lf 3162371)) (node (lf 10268893331) (lf 136901614297257) (lf 140202833862863) (lf 3408193)) (node (lf 855771900466610318) (lf 1859779) (lf 909419) (lf 3285391))) (node (node (node (lf 11074183301) (lf 14362632278) (lf 11074183301) (lf 11074183301)) (lf 828759099802173604) (lf 13893165199) (lf 16980599003)) (node (node (lf 7674566190327676371080) (lf 126458065109076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 797232803100295312) (lf 6376087579) (lf 3522833)) (node (lf 101715631349911) (lf 16845873339) (lf 1585320401457250336) (lf 3260747)) (node (lf 15100813457) (lf 8412670172895966150788) (lf 16980484269) (lf 3416479))) (node (node (node (lf 13355901063) (lf 116559507521576) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 1712333) (lf 141304224522429)) (node (node (lf 29139004465171) (lf 16644833376) (lf 29139004465171) (lf 29139004465171)) (lf 169328347856932) (lf 121510733455517) (lf 3309861)) (node (lf 14698127515) (lf 1135011022429913244) (lf 59930162520133) (lf 3473751)) (node (lf 55528894308389) (lf 13356277897) (lf 16040714415) (lf 13087408144))) (node (node (node (lf 9731907717) (lf 15772057652) (lf 9731907717) (lf 9731907717)) (lf 1433647) (lf 14698586323) (lf 1153061709118554334)) (node (node (lf 99516339658901) (lf 16913358972) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973036711958) (lf 9298154428528259072156) (lf 3375413)) (node (lf 121508719730829) (lf 17114325167) (lf 61029808136231) (lf 3506533)) (node (lf 8412526037914533249156) (lf 1695939) (lf 130857723101360) (lf 1597592)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 5436465223) (lf 17181909176)) (node (node (lf 918828892453732493) (lf 15436636262) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288719377) (lf 1540282755446358086) (lf 3252619)) (node (lf 12282175639) (lf 136901614280857) (lf 14967070935) (lf 3547567)) (node (lf 999903581619536014) (lf 11953868503918561476612) (lf 1958123) (lf 3359091))) (node (node (node (lf 1105927) (lf 1335403) (lf 1105927) (lf 1105927)) (lf 828759099802157192) (lf 8781650092566125265038) (lf 16846119099)) (node (node (lf 7674638256168252833928) (lf 139652204838996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 16846135515) (lf 3277079)) (node (lf 720660063086346376) (lf 12550824091) (lf 1013431976714698912) (lf 3211601)) (node (lf 303139) (lf 12027736546106338197510) (lf 9298226494919463764140) (lf 3359103))) (node (node (node (lf 22541129293831) (lf 126455112319016) (lf 22541129293831) (lf 22541129293831)) (lf 7315234829) (lf 1843409) (lf 1153060609606779068)) (node (node (lf 46731190509573) (lf 15772450916) (lf 46731190509573) (lf 46731190509573)) (lf 169328347742228) (lf 123709890928797) (lf 3408169)) (node (lf 14698373275) (lf 4228341815) (lf 59930162274341) (lf 3318163)) (node (lf 88253503491431971867082756) (lf 114362498449544) (lf 140203773255855) (lf 125353990062096))) (node (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 14698569875) (lf 1148555359906676926)) (node (node (lf 117110136316053) (lf 17047683198) (lf 117110136316053) (lf 117110136316053)) (lf 101717107957927) (lf 69825498701915) (lf 3506485)) (node (lf 8117414157133615939724) (lf 21475344416) (lf 13208364209916567142438) (lf 3424615)) (node (lf 30239321546759) (lf 1679437) (lf 1007715) (lf 15302066276)))) (node (node (node (node (lf 2483200005) (lf 11275624488) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331929636) (lf 7449731143) (lf 8523849851)) (node (node (lf 13892722831) (lf 2031811) (lf 13892722831) (lf 13892722831)) (lf 11215841098488869093392) (lf 122609976631495) (lf 3326211)) (node (lf 118209782161559) (lf 1116994424494424216) (lf 17114587351) (lf 3162439)) (node (lf 53328528777233) (lf 13758931077) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 4764917767) (lf 16912449571) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 1513254010252525584) (lf 208915598884972)) (node (node (lf 10403094675) (lf 15772336214) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 14967070875) (lf 3277083)) (node (lf 828750302635262088) (lf 139100906021045) (lf 1859683) (lf 3391829)) (node (lf 1351843) (lf 15503909063) (lf 69826438094895) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 138549740404776) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 1728595) (lf 1720444884832075870)) (node (node (lf 10182981046450943836164) (lf 15435915366) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 846777897163571364) (lf 139103053717709) (lf 3162411)) (node (lf 1279039888305635348) (lf 8523341871) (lf 129757741859012) (lf 3514795)) (node (lf 125905692598437) (lf 13960249480) (lf 17248936145) (lf 139647641436176))) (node (node (node (lf 6198790635083801870468) (lf 123157516910646) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 1531270608053633044) (lf 17249067257)) (node (lf 117110136283269) (lf 855785096552530070) (lf 69825364451415) (lf 3424567)) (node (lf 14966841505) (lf 1597507) (lf 130857387704486) (lf 3178857)) (node (lf 88859811084653856798556166) (lf 7315497029) (lf 811059) (lf 2031768))))) (node (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 15906513101) (lf 2056371)) (node (node (lf 86321394720901) (lf 16644489270) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 121510330671253) (lf 17249050849)) (node (lf 47832446984199) (lf 101717107974297) (lf 123710025162959) (lf 3391803)) (node (lf 12819030159) (lf 1614019) (lf 197919140266024) (lf 3342701))) (node (node (node (lf 13221568645) (lf 1335363) (lf 13221568645) (lf 13221568645)) (lf 101716168335497) (lf 16040730831) (lf 8255135803)) (node (node (lf 114908697043081) (lf 117661971955796) (lf 114908697043081) (lf 114908697043081)) (lf 11879686313) (lf 122060220711062) (lf 3547567)) (node (lf 14429642887) (lf 11585104751532957909018) (lf 1585320401457250336) (lf 3162443)) (node (lf 15100813469) (lf 117111747289221) (lf 15906676941) (lf 3309947))) (node (node (node (lf 11208351879) (lf 100066832859176) (lf 11208351879) (lf 11208351879)) (lf 1532067) (lf 123709085573265) (lf 139105067180253)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 139103322218715) (lf 3522845)) (node (lf 1270064576834265106) (lf 139100905906333) (lf 1876069) (lf 3359063)) (node (lf 29140078370853) (lf 127008023044231) (lf 16040911023) (lf 92368640737296))) (node (node (node (lf 11342520455) (lf 116560312827956) (lf 11342520455) (lf 11342520455)) (lf 15906349229) (lf 5839151123) (lf 141304358985951)) (node (node (lf 117108525670547) (lf 2031723) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 8265136760400524181660) (lf 3178801)) (node (lf 121506572230797) (lf 12819292335) (lf 61029942616135) (lf 3391845)) (node (lf 125906229436549) (lf 1695949) (lf 17248690353) (lf 12080840756)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 15906611405) (lf 137454121795762)) (node (node (lf 112710479126669) (lf 14362894422) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 120960574849172) (lf 3187075)) (node (lf 100615582834835) (lf 136901614297241) (lf 15101321423) (lf 3440961)) (node (lf 999887088542466190) (lf 1613893) (lf 876643) (lf 3309935))) (node (node (node (lf 13221666949) (lf 15033720928) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 16040845519) (lf 16980598971)) (node (node (lf 7674638247921714299016) (lf 15772319828) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 8255135771) (lf 3522835)) (node (lf 101715631349909) (lf 12819325107) (lf 193520556703776) (lf 3293515)) (node (lf 88521223381137) (lf 1630279) (lf 15906480301) (lf 3441021))) (node (node (node (lf 13356032135) (lf 117659019165736) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 14027432081) (lf 139104127525053)) (node (node (lf 46731190509587) (lf 138553498501216) (lf 46731190509587) (lf 46731190509587)) (lf 169328347856916) (lf 139103053766813) (lf 3211559)) (node (lf 120407060603027) (lf 1135011022429847708) (lf 59930162520101) (lf 3490135)) (node (lf 55528088969221) (lf 14027382921) (lf 140203773452495) (lf 116557896908816))) (node (node (node (lf 92919001325701) (lf 16644472884) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 14295916691) (lf 1153061709118554302)) (node (node (lf 117108525703317) (lf 17046683755) (lf 117108525703317) (lf 117108525703317)) (lf 1396146124410372118) (lf 9298167940976408625308) (lf 3391797)) (node (lf 6936696433977169445004) (lf 1144019321196298414) (lf 13208364209916567371846) (lf 3539301)) (node (lf 8412526040113556504708) (lf 1794255) (lf 1153052362329948336) (lf 14228324436)))) (node (node (node (node (lf 1089541) (lf 16644276252) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 6376005711) (lf 2039992)) (node (node (lf 918828892453707908) (lf 876611) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703017) (lf 1540282755446358038) (lf 3260675)) (node (lf 14429659287) (lf 136901614182553) (lf 17114587355) (lf 3178821)) (node (lf 999903581216882830) (lf 11953940561512599404548) (lf 1925347) (lf 3391859))) (node (node (node (lf 1543577607) (lf 1925283) (lf 1543577607) (lf 1543577607)) (lf 876591) (lf 1712209) (lf 9372081034554964132026)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 14832853147) (lf 3293463)) (node (lf 828750302635278484) (lf 16845856923) (lf 1153045214564941984) (lf 3244369)) (node (lf 319523) (lf 14430101703) (lf 1957999) (lf 3383707))) (node (node (node (lf 22541129293829) (lf 11275165736) (lf 22541129293829) (lf 22541129293829)) (lf 11879686309) (lf 15101206673) (lf 1139548160517701820)) (node (node (lf 46732801187861) (lf 16644866148) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447589) (lf 139103322218701) (lf 3424553)) (node (lf 981886983818403986) (lf 8523341883) (lf 13134568226422340206660) (lf 3375457)) (node (lf 88255274378863047984037892) (lf 114362498449544) (lf 9372022478413690945710) (lf 126453501706256))) (node (node (node (lf 10268844169) (lf 13087719478) (lf 10268844169) (lf 10268844169)) (lf 7449468967) (lf 8043744303020015894674) (lf 141304359002361)) (node (node (lf 99516339626117) (lf 139654889193596) (lf 99516339626117) (lf 99516339626117)) (lf 105015777091751) (lf 53332690001999) (lf 3522869)) (node (lf 8117414157133615890572) (lf 175926021586976) (lf 127008828350631) (lf 3457383)) (node (lf 56628540153895) (lf 5436448837) (lf 1007699) (lf 15436284006)))) (node (node (node (node (lf 4630683653) (lf 12080021539) (lf 4630683653) (lf 4630683653)) (lf 10920940888539839889416) (lf 5302181903) (lf 8389615707)) (node (node (lf 11745222791) (lf 16912449603) (lf 11745222791) (lf 11745222791)) (lf 97318524493969) (lf 122609976533143) (lf 3350935)) (node (lf 12282159251) (lf 4228341811) (lf 17114587343) (lf 3211591)) (node (lf 6509830173) (lf 15369674949) (lf 68726792429613) (lf 3449251))) (node (node (node (lf 4765048839) (lf 16912769148) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 15101206735) (lf 25502392442)) (node (node (lf 12013707411) (lf 16644751446) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 14698569883) (lf 3293467)) (node (lf 1269787) (lf 139100906021021) (lf 6913040483) (lf 3424597)) (node (lf 1368227) (lf 14430036103) (lf 13503516619794991923246) (lf 3539327))) (node (node (node (lf 92918464454791) (lf 139649252048936) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 5839167571) (lf 1720444884832075838)) (node (node (lf 86321931657363) (lf 15772467302) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163571348) (lf 121510330736797) (lf 3195179)) (node (lf 1279039888305635340) (lf 69823216672815) (lf 129757741858980) (lf 3539297)) (node (lf 99517145063557) (lf 647245) (lf 17248936113) (lf 10470227996))) (node (node (node (lf 1155085) (lf 125356540198966) (lf 1155085) (lf 1155085)) (lf 11879702671) (lf 186922681647124) (lf 141304358969569)) (node (lf 6641530511650192507012) (lf 828762948696850582) (lf 69825364418639) (lf 3473719)) (node (lf 10403111055) (lf 565315) (lf 127008761233574) (lf 3211625)) (node (lf 100617059377319) (lf 5167947789) (lf 679987) (lf 16912679036))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1252314c5910c51 0x5247cc3b109ee 0xbf247dc05d00d2 0x77c17248fd857a) (w 0x187433048ff81ee 0x240e22f84969203 0x241612f826102dd 0x241e31d85f708f5)) (q (w 0x10d2484c5f70cc1 0xa042878195009a 0x1c400a490b84fa 0x1eb43b3490d80ca) (w 0x244628c84a0921f 0x1be2489c7b70e8d 0x1eb43d549158f6e 0x18ec48cc759122f))) (q (q (w 0x7cc175491b8a52 0x1b840eb823906be 0x1a4c34786950d92 0x28a1afc0010d1a) (w 0x182c2be46c9851a 0x19842fc82ec923b 0x1a8c35287bb0e02 0x125a48fc74b0e9e)) (q (w 0x39c00a49218bfe 0x248e244848b005e 0x1942492c6050915 0x117c23f49278c56) (w 0x24ae08b84a29253 0x1ea4496c7b70f69 0x4340898014925f 0x141c1db84a69263)))) (q (q (q (w 0x24d61d0848c9267 0x1694455493781fa 0xc4c30b49399166 0x24f60d5813a9277) (w 0x1b0249fc53f0add 0x25063ac86c18f5a 0x1cea4a1c0f50915 0x251e3a389458f6e)) (q (w 0x252622f849508fa 0x1ca24a5c7ad0e19 0x1edc3ab47298f46 0x18024a7c7b5129b) (w 0x216a3cac6a90f2a 0x9224a8c311062a 0x19dc308495386da 0x255e3cf86f092ab))) (q (q (w 0x25663bb87930e99 0xf9435e878d0e59 0x257648a86ec92b7 0xbf24afc36b0601) (w 0x1eb439e496186d6 0x11f44b2c75912c7 0x1d1a23ec45f0a4e 0x253624a8527929a)) (q (w 0x1c444b3c75d0eb5 0x25ae4a586ee92d3 0xc962578325028d 0x1cfa257c3bd0949) (w 0x120c361896d8f3e 0xe6424446c382c2 0x211418b886e92df 0x18ac329497192a2))))) (q (q (q (q (w 0x25d61df84a692e7 0xd6c33049778a3a 0x25ee3db870a92f3 0x1ae24bec45507b5) (w 0x1acc08446b98f46 0x260648a870a92ff 0xb524c1c1a30319 0x26161b8870f12ae)) (q (w 0x261e40380f51019 0x123a359c6b30215 0x68c0c749898732 0x263637c82ea9317) (w 0x21124c7c4550a75 0x22c2422c84d01ea 0x1ada4c8c86f01ea 0x1a94362469b8d36))) (q (q (w 0x1b8c3aa872e8d6f 0x922362c23907ca 0xb7a4c9c5950b96 0x265e07489958582) (w 0x524ccc0e90029 0x764172499b877e 0x8e434f86e4933b 0x267e48484948dcb)) (q (w 0x19524d0c2050601 0x147449549a3868a 0x26960d181349257 0x261c07680ef10cd) (w 0x133426f83f2930f 0xf6420183da934f 0x26a612b82488807 0x524d5c7ad0ddd)))) (q (q (q (w 0x221a44ec83b113a 0x19624d6c30b062e 0x1bd24d7c4e30b56 0xb444d8c7430eba) (w 0xac44dac4811367 0x1dac3c98740936f 0x156c4ddc4811373 0x26fe4b2852e937b)) (q (w 0xc024e0c34505bd 0xd8c12449c383fe 0x25ee4bd87b4938b 0x1d0a242c9bf0909) (w 0x19dc30949bf8eba 0x266e1c4899a938f 0x27260de81bf0461 0x4d24e5c50112e9))) (q (q (w 0x142c25349cd8362 0x27463db8770939f 0x17a24e9c6230cc1 0x183417f49d58b4a) (w 0x1b8e371823893af 0x27660d585110a71 0xfca4edc42b0bad 0x10a44eec4b30812)) (q (w 0x130a4efc5390a76 0x8d20a7c475029e 0x242424b49e1854e 0x20b4447893093c7) (w 0xbfc4114931822e 0x17aa4f2c1bf0382 0x27024f3c23504c6 0x43c00a49c1857a)))))) (q (q (q (q (q (w 0x27a6452888b0232 0x1eba4f5c98106e9 0x269c491495792ae 0x269e3cf87ae9247) (w 0xb544f6c9570c7d 0x266607e899893df 0xb8a4f8c61d0c7d 0x10141a783dd004a)) (q (w 0x541cc848f09ba 0x1834236846f07e6 0x27d625a860e93e7 0xe6400a83f30582) (w 0x27cc246848b0742 0x3e424749999332 0xfcc00a84df0732 0x27ce491846d08de))) (q (q (w 0xfcc4c4c4df1311 0x101424749f788da 0xfcc486839907ba 0x17b2486c46d08de) (w 0xf2c1f984cb0b6a 0x12342458399073e 0x52486c389121a 0x24344fcc0f301c6)) (q (w 0x1dc09a490d8712 0x12344ee848a93f7 0x18da4fcc9f913bb 0x91412184bb0cce) (w 0x1874497897893fb 0x23ee0a488fa93ff 0x128a500c9150f51 0xbaa501c46b13f2)))) (q (q (q (w 0x18741ad863f1402 0x1fbc18a88669403 0x1f9c18487e8940b 0xc3c18a8860940f) (w 0xc3c43c4a07940e 0xd6c1754a098fde 0x3ac06f80149417 0x283e4f582ea941b)) (q (w 0x252c3d54a1186b6 0x1b5250ac3751427 0x285e10e86ef0f5a 0x148250cc0eb0279) (w 0x6342148a1b897a 0xee44864a1d832a 0x24362bc804f037e 0x1fd450fc39f0ac1))) (q (q (w 0x183a510c1c5039a 0x27b43ff4a238c6a 0x122406584dd05aa 0x11341ee4a25891a) (w 0x27da514c399144f 0x90c4cc892301f6 0xb32491c20f0476 0x85418c499993da)) (q (w 0x89c51449f785ce 0x28424fbc9f70fca 0x19f44004a2b833e 0x28844cc861d145b) (w 0x2002517c6830ffe 0x13c427c8a318cea 0x1ea43548747092a 0x1ffc51785f90c7e))))) (q (q (q (q (w 0xc3417b87e50d06 0x185c3f389f70fd2 0xc244914a338c22 0x248e30b81bf0626) (w 0x17fc51286051465 0x28841cc8a2f0bf2 0x27dc3f4830d0fca 0xebc3f386170c22)) (q (w 0x12542ff82ce93ef 0x1aa435187470de2 0x13e431f87a90f5e 0x1ffc24588010196) (w 0x186c31684b50c62 0xd4c5074a2188da 0x67c50088010cea 0x277424584cb0ffe))) (q (q (w 0x11b430782af0ff6 0x12cc5088a3093bb 0xe841978489033e 0x277405f80150592) (w 0x183c15782f50fd2 0x27dc1f9846d1442 0x27cc3ef89230fce 0xef41dc87f10c2e)) (q (w 0x7c40df83af0712 0x1fec2bb8579009e 0xf943948788817f 0x1d3c4cf47298b7e) (w 0x1c0435186a50f76 0xd6c27c82eb0dfa 0x1d2e3cf874a9247 0x25e44cfc4950f76)))) (q (q (q (w 0x13e449185f90bfe 0x2776315866c9247 0x1bf63dd879f0df9 0x1a4a4f9c66105d6) (w 0x437089f78f3a 0x28861a18248941f 0x288236bc79f0dad 0x27dc3954a21867a)) (q (w 0x18fa4fbc3e50002 0x18fa512c6a10f56 0xac41664a2f9232 0x28ce3ce872a9463) (w 0x125251ac2bd05c1 0x1aa44c64a3789f2 0x28e62d8855c931b 0xbaa51dc5b10abd))) (q (q (w 0xd1c1244a3d8562 0x7342ad4a3f867e 0x63c198836e9483 0x1a7c34e4a43832a) (w 0x1a7e16080c88d3b 0x155a522c6310c1d 0x1cf43b3847b0bf6 0x97c12447678d42)) (q (w 0x23f417082df06c2 0xb0c3074a47857a 0x292e4b385249493 0x1d3a526c9130f51) (w 0x29463808a4f8eba 0x183a4cac0e51329 0xb0c1244a53897e 0x295e3d4863e94ab))))))) (q (q (q (q (q (q (w 0x1aa624a87470d52 0x20043ff84f90c3a 0x1fc422f867d0d06 0x2fc3f783af077a) (w 0x187422f86a8817f 0x29661ad8a3c8d53 0x11fa52dc35b13e5 0x2fc3084a5d81ae)) (q (w 0x246648c852e817f 0x297e294896906e9 0x14a24a6c94d0a51 0x117c24a4a6192ca) (w 0x299650a863e94c7 0xb3c533c96b06e9 0x29ae1de886894d3 0x17ac21185af07e5))) (q (q (w 0x14a2536c3890be2 0x9742f44a6f945e 0x149c294425d8be2 0x17a412e85b494e3) (w 0x9ec112820e94e7 0x29de319824894eb 0x128a53cca5105dd 0x25b43d74a7b8a2a)) (q (w 0x18fc2fb847e94fb 0x1a943d7874314ff 0x1a9637886f50d46 0x1a4e34a86930001) (w 0x1a56351873f08fd 0x18fc16787af0bfe 0x251c51b46a38d4a 0x642378c45f08fe)))) (q (q (q (w 0x13e4354473f8296 0x1d0e37287908d53 0x18ec21b859b0bd9 0x2a063ab87a90a5e) (w 0xde2541c3fd0c75 0x1c2c5408a858522 0x2a1e15e82dc9503 0x1c0a36dc6a70db5)) (q (w 0x80c12447038d4e 0x1a9e35386f69513 0x2a1a37bca0f0471 0xc2451a4a0f83ca) (w 0x2a3635282ce9517 0x1b8411c4a8f8bf2 0x2a4653e847e8dc3 0x922395c72b07c9))) (q (q (w 0x190a549c3410676 0x19f44784a139426 0x11ec2fb863e952b 0x2a5e350873d0f56) (w 0x2a6633e868311ed 0x18c428b814d0985 0x2a7648786d49537 0xb2254fc25f05bd)) (q (w 0xc2454340c5818a 0x2a8e0a583389543 0x157a552c30911f9 0x17e43304aa78b66) (w 0x2555ca0b1553 0x642346c68f0d1a 0x1e4c36c468f8292 0x2ab622c83dc8db3))))) (q (q (q (q (w 0x21ca557ca790931 0x2ace4918ab18cfa 0x29da55ac5f90c7d 0x145c33a4a778b32) (w 0x24545404ab78c62 0x2a06461835b1416 0x1a8439e87ab14fd 0x13e45388a369573)) (q (w 0x2aee315866e94e3 0x28da53ac1bf14e9 0x252c39e4abd88be 0x16fc1ab87429297) (w 0x1d0e32e866104f2 0x184255fc2b105dd 0xc2430b4ac18d06 0x2b161d585609587))) (q (q (w 0x2b1e30e835b14c9 0x28f2522c4751489 0x40c50e49eb93d6 0x2b2617582ef06a6) (w 0xb3a565c14902e5 0x1bbc3d58acd956a 0xaa405846a18d42 0x1eae1d5848e8ddf)) (q (w 0x10a433384bb0a41 0x199e08181948977 0x2b3e42784f910bd 0x2b4623782c50c1d) (w 0x39c569c1490191 0x2b5e1b2867495ab 0x2b663d886f51599 0xde44b4c9690a5d)))) (q (q (q (w 0x21cc4918a6a95b7 0x281c18a88710cee 0x185c05f83af03e2 0x4540994a6b8c22) (w 0x2b7e03480ac95bb 0x2062570c4770c1d 0xc3c30b4ae38346 0x296a573c0bf15cb)) (q (w 0x1edc3694a5b8562 0x2b261588ac895d3 0x298c24c84f10ccd 0x2b24380875d0e9e) (w 0x230c22f8523075e 0x63447d81348ccf 0x68447dc7db022e 0xde414d88fa9593))) (q (q (w 0xe240df8a0d1592 0x248c460835b009e 0x1be43db870b075e 0x28aa47dc1f114b2) (w 0xa6c3ed4a0d8562 0x23ec0cc81af06f2 0xa141418a0d1032 0x1c2c18b820f10ba)) (q (w 0x296437c87b70c2e 0x13c0df81f106b6 0x31c30746f99112 0xc5c30b48fb82ae) (w 0x2fc37c8a98941b 0x18445738ac114d6 0x28ae18b86188df3 0x2a32535c1a3026d)))))) (q (q (q (q (q (w 0x299c1664a8d81ae 0x21ec1588a8094cf 0x11c423981569503 0x6640d18a810946) (w 0xa141418195032e 0x185c18b820f0486 0x2a0602781bf03e2 0x15e427884f915ce)) (q (w 0x2b2637c861d017e 0x2a344c18a5b1011 0x27f430782af018a 0xa141418a81093a) (w 0x185c18b820f0486 0x18e402781bf03e2 0x21ea540c61d0596 0x18740f88a8114b6))) (q (q (w 0xebc56486a915ce 0x1be405f85790aee 0x23ee31b88fa8af3 0x130647d84c114a5) (w 0x65447dc0c50346 0x9141428283032e 0x185c18b820f0486 0x294e165804f037e)) (q (w 0x7c45018a5b10f1 0x248c4534a5b837e 0x148425c89f910f2 0xebc0df81f114b6) (w 0x10a4291804f0712 0x296e506820e93f3 0x2b9c52989f9048a 0x2fc2bb804f037e)))) (q (q (q (w 0x15e437c861d0c72 0x294e23584a293f3 0x280a540c8af117a 0x65a501c3890786) (w 0xa0c5018a1d11f6 0xc5c1078243050a 0x13c0df8617061e 0x18e405f85230aee)) (q (w 0x66450848fb8df2 0xac41428283032a 0xc3c18b8a09041e 0x13e454088fb0c2e) (w 0x7c42bc89f909e2 0xb2c05f804f037e 0x83c11d890c8af3 0x185c187831714ea))) (q (q (w 0x23ee05f804f037e 0x13040a6863715c1 0x45c08681930592 0x83c12182850506) (w 0x6fc1878317025a 0x183a260c2cb0c72 0x185a19bc337066a 0x13c1c488fb0982)) (q (w 0x15e437c80bf0aee 0xc5c121820e8983 0x43430786170592 0x12ec29084b9022a) (w 0x13c0df849f0852 0x91408a8a5a8593 0x6fc2bc82c90982 0x2fc2918577009e))))) (q (q (q (q (w 0x243445a42c98596 0x68c40d8a8d093f 0x27f430744bb91e2 0x6340ca80c5093a) (w 0x127a24ec243022e 0x6fc0f8849d0cce 0x222c47882cb0aee 0x12ec14182850476)) (q (w 0x222c10782b10476 0x6fc187831714ea 0x1be431c80bf009e 0x2b7a164c6170592) (w 0xcac1a5449d810e 0x12ee0b88259093f 0x28a260c63315ad 0x1ec09e40a3850a))) (q (q (w 0xdea2bcc3170aef 0x199e3ad875d0e22 0xa6c1bd46f98a5e 0x23ee52884988eb7) (w 0x19f416442f385e6 0x243618a86168593 0x281c18a8ab310d1 0xb2405f83af03e2)) (q (w 0xd3a05fc617077a 0x8fc1a842c984be 0x45417e423f869a 0xd4630e8978869b) (w 0x2fc30849f989f2 0xde44c082f0817f 0x282618486129407 0x234252dc50b0a69)))) (q (q (q (w 0x184405f8a818d12 0x29f653e847a9567 0x2ace308867d1565 0x17aa1a6c30f0699) (w 0x1992564c5f1080e 0x2ca332c56f0bea 0x1a243094ad78136 0x2b862a1857e95bf)) (q (w 0x18f43b4c9a70ed1 0x48c23984a4934f 0x1d1e574874695cf 0x240c4a3c94708fd) (w 0x2a46548863e95d7 0x1dca576c9590931 0x13c17f4aef8f5a 0x17ec2b94af1809a))) (q (q (w 0x2bce2a1857c8bf7 0x3c409e802505c1 0x2bde2ff849a95eb 0x17f43ae87790ae5) (w 0xbce24c82f30e9e 0x135c3a7c44b0a75 0x19043b485588ebb 0x155a320c59f0392)) (q (w 0x25143da47799372 0x1dde3c987768f6b 0x14e239ecaef0e79 0x142c29c4945888a) (w 0x279608e89e49373 0x28623b8cae90ee1 0x1e4c3b54ae980e2 0x4ec01181368ed7)))))))) (q (q (q (q (q (q (q (w 0xb7c19482c88f27 0x3b417242c985c2 0x17ee2fd849895df 0x194a57cc38f07a9) (w 0x9f44d44afb8b4a 0x2bf6065847e9353 0x123257fc0450afd 0x180c3374b0181ea)) (q (w 0x2c1630582dc9607 0x182c1704b078abe 0x1a7634e80009613 0x129a585c501094d) (w 0xa405a4b0d8a12 0x2c4604d8194961f 0x2712589c0990165 0x79c17049c586d2))) (q (q (w 0x2c5e14382fa962b 0xaf447e828305fd 0x2c6e4bd86629633 0x2c763178b190491) (w 0xf6a58fc53f0ae1 0x2a7c1704b218782 0x2c8e28484a2953f 0x23f2389c7150e25)) (q (w 0x2c645234b25938a 0x10c02380aa948f 0x2ca602582fa964f 0x27923bac79f0ee9) (w 0xe6c2ae49e585ce 0x150c2bd4b2b8b4e 0x2bae22f8aea965b 0x4da597c0270919)))) (q (q (q (w 0x187432f4b31822a 0x2cd61e0897c9667 0x19cc33885cb14ed 0x2ce61a98670966f) (w 0x2cee2fc861b05da 0xe5c1f28a330e31 0xaf408a89609467 0x13044a98b36967b)) (q (w 0xd9433849538b86 0x7aa59fca770492 0x1b225a0c02904c2 0x11c05146c98866) (w 0x2d060de8b408147 0x175a2ccc5990c6d 0xe241e445d78b2a 0x15161c685448793))) (q (q (w 0xeb223bc38b08ed 0x6fc10743ad870e 0x84e0df8212841f 0x16d2108c1bf0421) (w 0x6f40f545b58b26 0x7a60de81e883d7 0x7ba0f6c1bd03d9 0x16544ed41ef837a)) (q (w 0x31619a80c48c6f 0x26a219ac3071679 0x162c2d149a9837a 0x16862c585a08b47) (w 0xaea0dbc1b703f9 0xdfc1cb41fd8372 0xe5e1c083b48577 0x17020eac1b503a9))))) (q (q (q (q (w 0xdfc1ca43b58b1a 0x16fe2c685be872b 0x75a2a0c58f0a81 0x49c4bb41d7836a) (w 0x25de42189e88b83 0x185a24ec1af0939 0xa9c4f349db861a 0x277e1c389de93cf)) (q (w 0x1a8a4f4c24114d9 0x9fc4854a6d81ae 0xd7e0da835e9217 0x234cc6990001) (w 0x1a5c00046918d22 0x2e635780b88003 0x8e234bc6dd0471 0x1bac0fe42398dbe))) (q (q (w 0x1abe382832683fb 0xc9a36ec707064d 0x1c9c1f243278e12 0x1bae39683e48dbf) (w 0xf92382c72f07c9 0x1d4c25843e58e62 0x1c1e3b085408963 0x18022a0c7630a81)) (q (w 0x1e6430047098f2e 0x18063cd86008e4f 0x18a2396c7a50c51 0x1edc35746298f4e) (w 0x1b763d686dc8d5f 0x1c22258c7ad0961 0x1e7c39347098f5a 0x1b1e38a86c68e4f)))) (q (q (q (w 0x2e2356c7150d59 0x1c5419340b98e2a 0x1c563d0871c864f 0x1b7a34bc7a10d2d) (w 0x1e8c34846df8f42 0x8e63d182388d23 0x1b2a383c7a30e0d 0x1e7438c46cb8f3a)) (q (w 0x1c763ce87208e33 0x20fec79d03f9 0x1e3437540018f1a 0x1afe3aa86be8dd7) (w 0x1c8a38dc7550e35 0x1d5434c47218eaa 0x1c163aa87048d33 0x521f6c3ed0029))) (q (q (w 0xe1c00a438b8716 0x1c8e44c8014870f 0x521bec37d0029 0xe3400a43898712) (w 0xfa61f48014871b 0x521f8c3f10029 0x224c00a472f9096 0x1d4e44680148e63)) (q (w 0x523aac8a10029 0x223c00a4761914a 0x1e3643b80148ec7 0x523cbc8950029) (w 0x224400a47998fda 0x1e7643280148f37 0x523cfc7cd0029 0x4c1f940159016)))))) (q (q (q (q (q (w 0x1e8641483f28027 0xfca004c00907e5 0x20dc3d0400f801e 0x15160e1854487e7) (w 0x1c8a062c1c10189 0x209c1be4723906a 0xe360e1838c86fb 0x1c1a2a0c1bb0a81)) (q (w 0x207439741bb8376 0x1cbe41887308e0f 0x1d52398c82b0ea5 0x210c3b04753907e) (w 0x1d8641687628eab 0x1e5a3b1c8230f19 0x1f8c3cc478d9066 0x1e66417879a8f2f))) (q (q (w 0x1e7a3cdc8210f39 0x200c00a479d8f8a 0x1e7e0328b34802b 0x1e8615a82b30ded) (w 0x11543d1c39f07b9 0x3c009889c8f4b 0xf723d3c8e90012 0x22723d6c4550746)) (q (w 0xbb23dbc119021e 0x1f363df87c58e06 0x1fb62d384510bd1 0x18cc54f834f05bd) (w 0xb0417048038c0e 0x271417e480b83c2 0x38c07987069053 0x9441fe86c49057)))) (q (q (q (w 0x20be2ac855b0b16 0x20d615e81df05c1 0x123c4a1846f070d 0xe4c04086c2906f) (w 0xbec1b189a88103 0x170c48e82330462 0x43c3834363840e 0x247c481484b8232)) (q (w 0x21de01682dc90cb 0x27da446c7170729 0x1a8a447c46308c2 0x18ac33846a3951e) (w 0x224e27a89d29123 0x2a8a44ac1f7163d 0x4840644899857e 0x52416088a188e6))) (q (q (w 0x253c29448a581ca 0x13d627a889313a7 0x11fa4fbc2b905d9 0x1d5c4b1892d1212) (w 0x1e9a484c5290eb2 0x95c0f54a8f8a26 0x2cf607d848a966b 0x2cf25a1c1f70ae5)) (q (w 0x103c32a4b4589c2 0x24461db8910968f 0x1e9a5a4c4dd12dd 0x128c5a5c51b0a2a) (w 0x2d362358b490252 0x1d525a7c1f505dd 0x2d464788009001e 0x2d4e043806d0169))))) (q (q (q (q (w 0x2aa589c0611625 0x25d25aac099011a 0x164431d4975824e 0x2d6628d84a696af) (w 0x22725adc6210c7d 0x2272589cb531626 0x2cf25aec121024e 0x9cc32f4b5f88d6)) (q (w 0x1e0c2d14b6184e2 0x1b9a5b1c58b0dbe 0x1b7c39946e78d2e 0x9442d146df887a) (w 0x2d9633c89dc8e67 0x15625b3c36b1121 0x7f4370458f8b1e 0xa1c51041fd863e))) (q (q (w 0x2d5a18fc1bf0b2a 0xe443b34b578b16 0x170c2f647678b3a 0x2dae01e857296d3) (w 0x2db6139826f163d 0x1ba25b5c03b16d5 0xd4c17546e98d26 0x2dc61de857e96df)) (q (w 0x155a5b9c5c30be1 0xf8421e45578a7e 0x1b943c343e187c6 0x19725bac58b0e66) (w 0x15ea5bbc5910b1a 0x11641eb4b79877a 0x163e2c5858e96f7 0xe1a5bec59f0c79)))) (q (q (q (w 0x7410f4b7f8062 0x4c007872e9703 0x9443214b838012 0x2e1e2e18674970b) (w 0x19525c4c46b095d 0x16025c5c62b0cf2 0x6f45bf4b8d8b86 0x2e3e094830296ff)) (q (w 0x19825c8c7370879 0x102427544fb89f6 0x17244ee4b93891a 0xd0c2d68972972b) (w 0x27422480b0972f 0x2e6e00983889733 0x1f525cec7910b7d 0x170c2be4b9f88b2))) (q (q (w 0xa4c14b86e29743 0x171c105857c9747 0x2e9e33c8b96974b 0x4c004800f0ec1) (w 0x24b433048bd917a 0x6945894ba98e16 0x199e33385289627 0x27c25d5c7b313e1)) (q (w 0x25e25d6c70d122e 0x180c33a4baf93a6 0xefc09584a49763 0x11341cc83d49767) (w 0x129428980410f4e 0xefc23589110942 0x2ede3898374976b 0x11ea5d4cba906e9))))))) (q (q (q (q (q (q (w 0x2c6c1bc4bb988c2 0x138c26787a69637 0x2d745a584a69777 0x1dc63b882209697) (w 0x7dc2ad8a9d043d 0x1e3c2df4a9d8a7e 0x225420e85728f1f 0x2d760fb853f0b06)) (q (w 0x5ee05a817b015d 0x15fc2bd82870491 0x19542d686030c5e 0xef41ed4bbd8cb2) (w 0x110422687a6977f 0x285650a89f09783 0x24025e1c62f0ca5 0xa2c59f49d393a6))) (q (q (w 0x2e5e5cb889113ba 0x92451085ad0ca5 0x2f1e30e8a6e978b 0x15f25e4c00f16fd) (w 0x19f42e1866d0c06 0x19b4301857a9797 0x2f2c2e180bf179b 0xee42c04bcb8cfa)) (q (w 0x1b4a5e8c5c5179f 0x4c5a84bd3931a 0x1e5439d48f191e2 0x24544968aaa96a3) (w 0x2f56235848a9557 0x198a5ebc67d0c21 0xd144d74bd98f7e 0x1dc42b94bdb8d06)))) (q (q (q (w 0x1dc62c1853f03ee 0x2f760e081bd05b9 0x2e6e1db83bf1735 0x2d061718b4102dd) (w 0x2f7e385891505d9 0xf725f0c46b126d 0x2f962278be3873a 0x12825f3ca1306f5)) (q (w 0xf6a5f4c3b70a36 0xeb41ec4beb80c2 0xa1c1074bed8806 0x2f925f7c57f0af6) (w 0x11641ed4be580da 0x165c2a24bf180c2 0xf6c01383d28a8b 0x2fd61d683d297e7))) (q (q (w 0x11fa5fbc0e90919 0x2fe6294896592ca 0xf5243bc87705bd 0x2fee036839d089e) (w 0xe2a5fec96308f5 0x253c32e4bff88e6 0x187432e494f8a52 0x9241b2866e9803)) (q (w 0x300e15482a314ee 0x249e2d584dd124d 0x3016151809b0161 0x301e2e5836d0cdd) (w 0x302607d8a9305bd 0xde2601cc030be1 0xebc1ed4c0b975a 0x7560ea855a981b))))) (q (q (q (q (w 0x922607cb6d06f1 0x17b426082a70542 0x1c6c3c24c118b86 0x11ea3c2c5a10576) (w 0x241a609c76d137e 0x245c4b1859d0722 0x1b9e373829c920f 0x30561ac81f905d5)) (q (w 0x15ba60bc1fb05dd 0x2c220cc419082a 0xbea2b7c0b30042 0x144c2504c1983fe) (w 0x30762e1857a9837 0x17d433a85b70ae1 0x15f260fc63f0c36 0x196c2bd8ab39566))) (q (q (w 0x19a419985989843 0x13bc1f584e89847 0x13be1cf81ea89d3 0x2c40598021012d) (w 0x25e0cf85288043 0x2b9a4a2c50f1289 0x3c409e4ae7877a 0x44c3834c2580e2)) (q (w 0x16943284c27821a 0x30ae19581569853 0x158a57fc04315fd 0x169c2f94c2d8b4e) (w 0x14a42938496985f 0x30c608e84a28a4f 0x30ce30e8a250f71 0x17dc5374c359202)))) (q (q (q (w 0x212e034884a986f 0x129261cc6830c29 0x186261dc11d13ae 0x1941c54c3d8cfa) (w 0x44c0348706987f 0x44c09d4c41821a 0x311602e81a91887 0x311e09b80410279)) (q (w 0x1582277c3a109dd 0x1c5c15d4c499612 0x246432147178d1a 0x312e04680b49233) (w 0x31362d481e50abd 0x1c1a627c9131205 0x15f2628c0df01d6 0x157a629c57b017e))) (q (q (w 0x150c2ae4c558a86 0x26c13d80aa98af 0x2c5e1458b1698b3 0x123a62dc46b0949) (w 0x2ca455244ef89de 0x12c1084b29857a 0x317e2a18c5298bb 0x19cc3388b1714ed)) (q (w 0xe7c2444b17938a 0x318e22a85f298c3 0x316a507c341141d 0x11942934c5b8256) (w 0x2e141bd4c6589e6 0x319e22a8538970b 0xb3a634c5430c1d 0xbc2454c6b8562)))))) (q (q (q (q (q (w 0x1bc50c4c6d8912 0x13e41ad891e9433 0x29f653e89f098df 0xb3a638c4f9012d) (w 0x172c3394c739362 0x19cc146819498eb 0x31de4898a36851b 0x123a299c4550a65)) (q (w 0x14d263cc0f90742 0xee42bd41ad835a 0xb9263ec5cf18f7 0x19b263fc31103c2) (w 0x11ac4954c818b86 0xac43ca8a569907 0x27621c1c3850706 0xe7c24649d98d02))) (q (q (w 0x321606b82ce94af 0x4e2643c26303d1 0x147c3394c8980f6 0x138432b4c8b8b92) (w 0x2fd65f98bf4991b 0x4d23e2c7c50ea1 0x18ac6034c8f80e2 0x324e353876e9923)) (q (w 0x27ea64ac3b70949 0x1bb41674c978352 0x1d40994c998f2a 0x19dc4484c9b8352) (w 0x122c204848c993b 0x2e4e5c9848a993f 0xde2650cbdf06e9 0x1ef41a84ca38536)))) (q (q (q (w 0xd6c32f4ca5949e 0x32a633f8610994f 0x32ae250804d0945 0x30aa1e2c3c5094d) (w 0xaac117416382c6 0x1094238800e9857 0xf6c20184a5094e 0x1842656c0430096)) (q (w 0x16942af4caf8d12 0x32b6656857e9963 0x14da659c04b0949 0x13c41a84cb5834e) (w 0x32e61ad82ec996f 0xb5c2af4cbb8562 0x7dc4914cbd8ca6 0x32fe2358b489247))) (q (q (w 0xeb4660c44107b9 0x12fc25b848a9987 0x331e28d8974998b 0x2ca664c3c107b1) (w 0xac4384490b9216 0x333628589749997 0xf52228c4510a69 0x123a667c44b0736)) (q (w 0x11cc0644cd1873e 0x334e08880e10582 0x272e49989cb001d 0x2f0a66ac46f0915) (w 0x9f42f74bc38b4a 0xf1608d83c499af 0x272a3d6c0710f59 0x19408d83bf199e))))) (q (q (q (q (w 0x333e2378a569397 0xe0a66ccc730901 0x1ec432143838c3a 0x2f663818bd899b7) (w 0x2fba66ec473095d 0x150c656c3bd195a 0x338648687ea99bf 0x1a0c4518383113d)) (q (w 0x218c43a861117ae 0x23c05a438399c2 0xd1457d486388a6 0x11042f848758c56) (w 0x17cc21385ea9147 0x324633c8c90884f 0x1b9e44b88250dcd 0x226a412c679172d))) (q (q (w 0xe7c1e943838706 0x2e5e1db8441112f 0x17aa670c1c50ac5 0x67c1ba4ce38b9a) (w 0x29ee2388a7a99cb 0x1572673c4710945 0x321c2ae4ce98c12 0x33ae3048c878ac2)) (q (w 0x226a676c45507b9 0x81c1184cef861e 0x333e0718cce99e3 0x464679c0650275) (w 0x169433c865099eb 0x185c44d4cf78c56 0xf72677c38319de 0x81c17f4cf980f6)))) (q (q (q (w 0x33f607a82e099f7 0x30ea67fc1ab026d 0xbfa680c043008a 0x3841704d038c16) (w 0x1ec09d4d0583c2 0x2e562868b949a0f 0x28d2684c30505bd 0xf52685c30503c2)) (q (w 0x4c3984d0d80da 0x22be457800f0012 0x2a4c44cc3651131 0xaa4151824914ee) (w 0x38407887309a1f 0x128c1e38bfe9a23 0x2dc37b4bff894e 0xbac60a82ef06aa))) (q (q (w 0x78415f82dc8def 0x80c15082329a27 0x10ac02283c89a2b 0x246a68bc3d307ba) (w 0xc40f4491b8c3a 0x8d413d82309a33 0x347618686189a37 0x1a724a7c61d129d)) (q (w 0x1e5a68fc0d101b2 0x1fec004800f0026 0x11bc074869e9a43 0x55e19881569a47) (w 0x922692c9c51575 0x19441338d278652 0x1e841674d298caa 0x306e2388c1a8f43))))))))) (q (q (q (q (q (q (q (q (w 0x63a695c1131349 0x1dc099415782ae 0x25be268896e9a5b 0x1b2c0838b4f03ad) (w 0x34be37186e10d32 0x26ac16682530c85 0x90c1a54253922e 0x10541cb4d318476)) (q (w 0x6d40dc82cc9a67 0x6e65768572836b 0x1292576c30915bd 0x1ec11a4d35823a) (w 0x2bce1058af29a6f 0x34e622d81b30165 0x20e269dc1e5154d 0x11ac52b4d3d8c22))) (q (q (w 0x35063048a1e9a7f 0x2c1a6a1c5c31575 0x1a0c41c4b0783c2 0xc5430a4d3d9a7a) (w 0x1f8618a87e08c2b 0x35161ad86fd0cbd 0x184a3f0c7e10c2d 0x13e432e467f8cfe)) (q (w 0x1f8441c4d478c3a 0x228e2e488a28fc3 0x1ecc5eb89f11081 0x207c41c81b50d4e) (w 0x170c61041b58fc2 0x1bd44df847e8fc3 0x20e603d8adc903f 0x11ea420c07b0265)))) (q (q (q (w 0x34f441e4add871e 0x1ec09a41b5836a 0x3086212853a907b 0xf6269ec6a71755) (w 0x44466e4d49875e 0x6cc22d853899bb 0x5342cc860e9a97 0x1faa062c337018a)) (q (w 0xe142a0459999de 0x6ee1c281ba8a83 0x350a1c2c3091651 0x3d468847eb8cf2) (w 0x20d618288349653 0x341243ac67910e9 0x18ac4014cef8622 0x20de07a88369007))) (q (q (w 0x202532c19f14c9 0x160c54e408181aa 0x33be1608cee953b 0x2fb244ac5831129) (w 0x1f62682c3d9005e 0x5d2688c85b00f2 0x29020bac409081a 0x4c5e4440d8a7e)) (q (w 0x2f2635382cc9483 0x2f4c10e4d438562 0x7dc2c18b6d04f2 0x2dc34c4b6d912a) (w 0x156c177801f16d6 0x26ac487891505a2 0xe0c15886d50da6 0x160c0e6853f05ce))))) (q (q (q (q (w 0x18025e9c1b503ee 0x1a641ca861f08c6 0x20bc00d83fd0e66 0x350c3b7855b0ab2) (w 0x2f4c10f821d0072 0x1b8c34b871b0f06 0x15cc5ae82e70706 0x2db429f81f70b06)) (q (w 0x22542c681cd0562 0x11a43004463836a 0x223c30044698c4e 0x2d8c38c8621072a) (w 0xe560da83fd0e56 0x180434684611119 0x118c1ca862708d2 0x156c2ac83fd04a2))) (q (q (w 0xb9c1c18d430ede 0x87444a858d16ba 0x160c2b9821f0072 0xe560da853f03ee) (w 0xb42230c78b0769 0x6d438b446983a6 0x11fc4d882d48e2f 0x18b426789a28e37)) (q (w 0x1e2e20586588e67 0x20be1688c930ab5 0x22362fc85ff1521 0x6d414e86e70dd1) (w 0x1b9e46a8b82853b 0x8c2374c5091a95 0x12a2447c063040a 0xae417744a988e2)))) (q (q (q (w 0x2a0c23d49a3820a 0x36a541c91712c6 0x36e0da868d0d62 0x4da5aec3111081) (w 0x8aa5b1c11101c2 0xac45004b6d8402 0x2f4e61085369707 0x3086082810701b5)) (q (w 0xdca649c2bd1a11 0x2f7e1ad82b117be 0x5cc14482651a4d 0xa260c8898b02e2) (w 0xbb4175803b0215 0x10402284a68217 0x34361d08d0c9a13 0x2d9a693c725072d))) (q (q (w 0x6d43a1467b8cf6 0x1a360da868c8e87 0x1a42000c1b50001 0x6d434e4691836a) (w 0x1a4e0da86928d3b 0x1b8a34cc1b50d31 0x6d437246e3836a 0x1b860da86e08dcb)) (q (w 0x8e234bc1b50d2d 0x6d43624239836a 0x7f60da81fc8d8b 0x2dd25d1c1b51745) (w 0x6d437b4b75836a 0x1e860da87a08def 0x34ba68fc1b51a3d 0x81411941b5836a)))))) (q (q (q (q (q (w 0x1a0c4594d2f80c6 0x35363418d1c9a87 0x353e06f80eb1139 0x354634c86d1036d) (w 0x1b126a9c6990dc5 0x1efa6aac6df0532 0x95c2f64bb7976e 0x1a643664d5784c6)) (q (w 0x13cc5fc41d783ae 0x356627c86628d9b 0x356e2d5844d0bd1 0x10546aec69d07c9) (w 0x7c1c880b7007a 0x11ec24a89030a4a 0x258c3a5896708fe 0x117c3dc87bb0f7a))) (q (q (w 0x133c690441589f2 0xd545d14d5f89c6 0xbbc2fe85709ac3 0x48c2514d6393a2) (w 0x10243c54d6588e6 0x359e0e682d08f17 0x35a6134826702ed 0x2c62544c1bf1511)) (q (w 0x740eb4d6b860e 0x25fa0ebc2cd059e 0xc14543497f8d22 0x35be05b80da9adb) (w 0x35c627b84f30e55 0xc0441481ff14a9 0x26ac06b8acc94ab 0xc1c58a4acd922e)))) (q (q (q (w 0x3cc2474b1581e2 0x1c741cb4d738742 0x47417f471d8e56 0x4ec05d813c9aeb) (w 0x35e60fb8a3c9aef 0x73436a89ab1461 0xbec62e82fc9af7 0x35ee6bd821c98bb)) (q (w 0x16026bec0f30279 0x1a746934d7f875e 0x157c68c855c9a4f 0x165c2c982411a33) (w 0x360e07581329b03 0x4da6c2c105092d 0x116c2f44d8781c6 0x165462988cb0d12))) (q (q (w 0xab447485970b26 0xe22120c2450482 0x6bc09a80eb01be 0x232c62988e8848b) (w 0x2b7a6c4c5970b2a 0x1654474857d044a 0x8966c482410b2e 0x1ec120c1151279)) (q (w 0x362e4b583729b13 0xdca465c6891195 0xd3a5d6c35b175a 0x363616e82e101da) (w 0x2d4623f888d16a1 0x363e4748a0d0ff5 0x160c0fb81cd1af5 0x364603b83da9af7))))) (q (q (q (q (w 0x364e30b83150ff5 0xa4446a8d7b10da 0x89642c822511be 0x8961128d931b01) (w 0x894442830f0ff5 0x17a2112cd8f0c2e 0x89447448d588b2 0x1ace34886b2844b)) (q (w 0x17ee1d981070bf5 0x25fa6c0c117094d 0x13c6594d8f81a2 0x165411285ea9967) (w 0x164e34182258b26 0x21b40fb8b831529 0xc5c18a888510b2 0x314c46f8617061e))) (q (q (w 0x23b411285970b2a 0x89611288cb0b26 0x29ba2c9c1f114b1 0x1fea2cac61d09f2) (w 0x13e42924225844a 0x1fee22f847a8b2f 0x122424680ef09d5 0x247c49087cc90b3)) (q (w 0x257416647cd86a2 0x22161588d7910db 0xb32465c1cd0599 0xadc17548df8566) (w 0x247e26a8a5a91db 0x2b5234bc6970f05 0x1e0e23782c5023e 0x296e0e783930ab5)))) (q (q (q (w 0x2a561ae83570dc5 0x123a541c45f1505 0x3e43d54ad5804e 0x34ae02e8d2a8f57) (w 0x360a5aec0ed16b9 0x41c3494d9380de 0xdcc10b8a3c9b2b 0x17ee0fd85fa9b2f)) (q (w 0x9d613a82790ae1 0x1ad213cc0f30271 0x325a000c10b0002 0xb14569410b81de) (w 0x1ad60758c968ae3 0x63a651c1a11945 0x3643494d998092 0x89611288e89b37))) (q (q (w 0x11ea33dc5110cf5 0x107460048e98722 0xf226cec4ff092a 0xf5c059842d0132) (w 0x368669984949b3f 0xb526d1c03f043d 0x2a0c1f24da5839a 0x369e27e84ff0c3a)) (q (w 0x1e3a6d4c1d105a9 0x1a1c4c747218e42 0xdb455d478f8356 0xadc3714abb8ba2) (w 0x36b62d285f29b57 0x27026d7c62b1851 0xbfa4e0c0ed060e 0x89458e4db1860e))))))) (q (q (q (q (q (q (w 0x36ce106857e963b 0x88a5c0c0191701 0x36c2111c019003a 0x71c16a4db1857a) (w 0x166406c8d8e9b6b 0x107431183e49b1f 0x25fa330c6630cc2 0x36e601e8db78b32)) (q (w 0x73415881c706bd 0x36ee04c805086bf 0xaee37087190575 0x158a38cc1b1131d) (w 0x2dc6db4dbd8b4a 0x1b8431387949b7f 0xbac19187948c4f 0x7260e486e08647))) (q (q (w 0x1c626e0c5f90c75 0xe46d14dc389b6 0xde01b821e8073 0xda6d1c6871b85) (w 0xde01c84990076 0x15d201cc4db0a6d 0x180c2ae457583ee 0x33fe08a8cfe9b8b)) (q (w 0x7a24fbc10513ed 0x8941244dc78b66 0x277e11289de8493 0x28fa523c225148d) (w 0x8945494a3f844a 0x29ce1128a729527 0x26a24a9c22512a5 0x8944e249a9844a)))) (q (q (q (w 0x28861128a20938b 0x2c9259fc225167d 0x8944144b25844a 0xd8e11283629053) (w 0x3a004c2250011 0x894009400f844a 0x209611288248027 0x2f125dec2251779)) (q (w 0x8946044bc5844a 0x30461128c109813 0x2e6a601c2251805 0x89458b4b9b844a) (w 0x272e11289ca962f 0x32b2694c2251a51 0x8946924cad844a 0x337e1128cde9a4b))) (q (q (w 0xa22687c2251a1d 0x8945204289844a 0x2a261128a889483 0x1e52112c22514a9) (w 0xadc1914795856e 0xf941fb852e8647 0x166406d869d033e 0x4343a94a55803e)) (q (w 0x1e5631087949b93 0x1d8a6e5c3590dc5 0x1d4a6e6c0090026 0x10fc4784dcf8026) (w 0x6ac01c443f8896 0x112e03d8cec8073 0x157a624c1e11891 0x94c0eb4dd18b52))))) (q (q (q (q (w 0x8961b582249ba7 0x181c3384dd5822a 0x375e08a836b12c2 0x376600480130e0d) (w 0x2cfa6edc3911ae1 0xdb463a4ddd980e 0x15626efca2118eb 0xdb41244de18a7e)) (q (w 0x2840ab81949bc7 0x264c33a41578226 0xb324c9c607057e 0x18fc3ff4de58bf2) (w 0x37a60d585769bcf 0x373e004800f1b9d 0xb340eb824d06e5 0xd642b581b69bd7))) (q (q (w 0x15ae24982ed05de 0x25f26f2cde50c7d 0x6f41704ded80f6 0x377c63f4def8382) (w 0xdb41464c7f9bde 0x37c61b68672851b 0x37ce3ef80d70fcd 0x35260818d490931)) (q (w 0x37d60d181ab1021 0x37de0d181a90f85 0x377e33c8ddf1715 0xda44e28a931339) (w 0x37e60d38df2933b 0x9224d0c1191341 0x8bc6fdc2a1054e 0x37fe0f08d6c9bfb)))) (q (q (q (w 0x38061b383610491 0x194c2f982811441 0x380e2d5844d1ab6 0x28846fd85cb0bdd) (w 0x19443298405067a 0x35b2702c62b0b56 0x68c5ae4e0783b2 0x80404f805096bb)) (q (w 0x35a66b486569c13 0x2d40bb829f147d 0x367a14fc44f011e 0xa226cfcb53075a) (w 0x3dc3cb42898292 0xb32705c7df01ca 0xf46c74e0d83a2 0x170c15385ea9c1f))) (q (q (w 0x29614a80a49c23 0x37326ecc00f1bb1 0xaf467d4dcd801e 0x384e19c824899f7) (w 0x38565108e011385 0x44c0994e178686 0x4341444e1980c6 0x6de13b81b68513)) (q (w 0xcf451081ff1bf9 0x37f60ef802310ee 0x8c2144c0110511 0x1ec49e4e1b8412) (w 0x23a64b188e8927b 0x7ba70ec1151911 0x2d4e5a980b504c2 0x387e700873f0491)))))) (q (q (q (q (q (w 0xdca710c30b1b11 0x28fc6b44b6196c2 0x182c18183671c02 0x3646a94d698c06) (w 0xd844d44e2381a2 0x223e4d0888f1a5e 0x198a4d4c1b11079 0x34820dbca3d036e)) (q (w 0x2a2c41d4e258a0a 0x291a713c1bd1042 0x33fc4358e29822a 0x380460c4e2b9c4e) (w 0xaf416f8a9f1526 0x49408f889c9833 0x38be56f886e9c5b 0x38ac718cadf0ff9))) (q (q (w 0x38ac3f980cb09f2 0x324a715c4f90196 0x267417d81ff1526 0x21ca4cec2bd11ea) (w 0x3064719c86f187a 0xcd43fe4e359c4e 0x25dc4004e3791ea 0x32c1738a4712ef)) (q (w 0x38e433e8b169c73 0x38dc5458a9f03be 0x2c5e27880cb057a 0x37cc71dc67d1bad) (w 0x38d458b886f10e6 0x32c71384f11c56 0x30667138c18962f 0x38743fe4e2b8196)))) (q (q (q (w 0x31c44674e1d8196 0xd9c17d4e359032 0x27c471a8a2103fe 0x245c3ab8e2b15be) (w 0x40c48187491226 0xaf470e82df148e 0x387658b80cb1c4e 0x15e43f34e2b9c5e)) (q (w 0x38be0658bc70332 0x21ac7178d4d10e1 0x38744378b171c56 0xbec1b48976962f) (w 0x77c54981ff1632 0xb9c4ce8a8b05be 0x1edc5924369857a 0x183c061838a92ef))) (q (q (w 0xe1417d82070a8a 0x38e44018b25138a 0x38dc5458a9f03be 0x32c15e8d0b06d2) (w 0x32c7138b171c66 0x38045498e0686d3 0x814716830106ce 0x306407280f7113a)) (q (w 0x259463843679076 0x18745a8438588be 0xb7c54f8e149007 0x238429f880311e6) (w 0x20ec15e8e2d19f6 0x117c41a8d0b11ae 0x227410282fe9007 0xaf408a80f101c2))))) (q (q (q (q (w 0x2a2e30e8a9092cb 0x20ec15e8dfd1c59 0x2a4622f8a8b11e6 0x380458e89c31c25) (w 0x35b408081d9017a 0x11e45488e1710ee 0x23cc4b2883b057a 0xd9c401845f1516)) (q (w 0x38b417f40bd86d2 0x39407b889d040a 0x2f441d82bd133a 0x258441a8e2c81cb) (w 0x1ec460f4367857a 0x1cec4df84f113a2 0x2884479847f15d6 0x238443b883b08be))) (q (q (w 0xbec0f881ff040e 0x40c05d810106d6 0xd9c4b082bd08f2 0x2f447a80e5066a) (w 0x8ca05ec2bd06d2 0x185c05e40e58bce 0xb7c51082c8817b 0x21bc50687e68203)) (q (w 0xc1443740bd817a 0x2f605e82c9861a 0x2a2c0658de90ff9 0x434089889c860b) (w 0x13e4652890286cf 0x5d60ba83ac86d3 0xda4466845f0609 0xc1605e88870206)))) (q (q (q (w 0x1e9a401c5c70af9 0x32243fe44c98992 0xc1422f8a8b0196 0x92453b8898860b) (w 0x23fc68d8a92906b 0x20ec03d836703be 0x80411948998ffa 0x2d743fe49658542)) (q (w 0x30941b348999132 0x267649e87fd0356 0xebc57c49c38ffa 0x244c4b6849908f6) (w 0x24643d487af086e 0x2a460cf845f0c86 0x18fc04085f503a9 0x14bc3b587b10dbe))) (q (q (w 0x11ec3ac8741137e 0xdda0eac19f152e 0x1e543628359052a 0x1f643af87570e26) (w 0x1d0621b84590a5e 0x2d6c2b981f90d89 0x1d243a689170eee 0xf5c47083af0932)) (q (w 0xe3c2a687411822 0x16746b886cb03aa 0x13dc548859b0b3e 0x117c2938c6509e2) (w 0x1ec0cf883b042a 0x23d440b89c3119a 0x22643fe8383060a 0x752182c0bd110e)))))))) (q (q (q (q (q (q (q (w 0x35c436586930726 0x13cc22f859f0b3a 0x295423d41d589ee 0x1ec44b6896708fe) (w 0x13dc0ea86430f5e 0x2920eac45f09e6 0x1aac371841f00b6 0x1a643ec84370e82)) (q (w 0x326c2cf83d70d22 0x2bf4321838f0726 0x258c48b8767152e 0x187c31083af0d5a) (w 0x25343af87590bea 0x117c0ea852914de 0x233403d819f042a 0x1ff41c188171386))) (q (q (w 0x41c08281031132 0x16e05e8887060a 0x2332052c50f0f4d 0x2db444e41d5933a) (w 0x4cc07080f105b6 0x7560ea87fc85b7 0xd145ae88ff06cd 0x13c441d8824860b)) (q (w 0x117c29384f911ea 0x107e1828817033e 0x38407880631139 0x198216dc84105b6) (w 0x29c43ac854d91d2 0x31c427a84f9082a 0x1ab60cf845f06b6 0x228c365c5170f4d)))) (q (q (q (w 0x23d433c8ddf1c0a 0x1f64040869d0d5a 0x288415082db0352 0x205c0cf883b08be) (w 0x1a742a642db860a 0x105453880d50eb2 0xe1463884f509f2 0x15360cf845f06b6)) (q (w 0x172c27385170ce5 0x381451082db06da 0x153447a86791076 0x11e42918305102e) (w 0x139c28b8ddc85b7 0x381416d8b8b0d5b 0x40c41d8679174e 0x41c2a688f50c56))) (q (q (w 0xc1440b841f020a 0x240a16dc4790a46 0x1ff2182c4f918de 0x221c1c181d505b6) (w 0x16e05e805b11e6 0x1bc14382810455 0x38641b6889d0cea 0xd3c133855e8457)) (q (w 0x7841708b09057e 0xe6c62442db8c72 0x8ac28f85170f4e 0xb945498cef0346) (w 0x3b417086071076 0xb6c172422b83c2 0xd6454242db83c2 0x100412a86c5046a))))) (q (q (q (q (w 0x1ec40b08b5b0c86 0x26fc03187130d8e 0x3c457e889d0e8a 0x149c27b82db0196) (w 0x8ac40b819f18ca 0x1ff422f81e119de 0x2a5a115c36911ea 0x13dc4ad4255871e)) (q (w 0x18fc3218401064a 0x1ec40b0815d012e 0x258c4df86c70eb2 0x32c57e86cd0e8a) (w 0x2d7440b819f05b6 0x8ac08181050ffa 0x221c1c1845f03aa 0x75602d88d7017a))) (q (q (w 0x2bba02fc05f16a9 0x192c2af422b868a 0x7841728b0918fe 0x344c2d9824885b7) (w 0xebc7048a21160e 0x1cec03189130932 0x3c423f889d06ce 0x33bc41d845f0196)) (q (w 0x13e416d88f4864b 0xc940cf852709e2 0x78422f822b102e 0x235c4e188cd0ffa) (w 0x2c2465842db91e6 0x2a9c124432583c2 0x288429e8d13069f 0x8c40f882010ae6)))) (q (q (q (w 0x386c29488e10926 0x258c03189d10eb2 0x3c423f889d0e76 0x117c0cf83250196) (w 0x24f44668cef1076 0x78411588170206 0x75447982db0ffa 0x126a02dc05b11ae)) (q (w 0x2c141a741d59226 0x8d413d8a211a26 0x4343b1422b8462 0xc96549883485b7) (w 0x23e41f285fb0d39 0x1006086872e869f 0x107e0768a9305c9 0x330a24dc6931ae1))) (q (q (w 0x156a303c3c907ce 0x2724115455b9826 0x1c9c3d7422b83c2 0x1c9e01f8d268c97) (w 0xbca3a0c6fb05d9 0x149a179c3b303f6 0x33c0cf854d020e 0x9222a6c4f908be)) (q (w 0xb7c17282bf03b2 0x16a3b3ca9305cb 0xa9402f405b8c2e 0x244c4e8834e80bf) (w 0x22660658a8a906b 0x19fc43981ab0af2 0x664537467f88be 0xda430e81030276)))))) (q (q (q (q (q (w 0x1de423d436989f2 0x21ac1b48e328ef3 0x2184437807b0cfe 0x1f9c02d8871017a) (w 0x30e443740bd80b6 0x366202dc05b017a 0x1ec431d40bd809a 0x11ec3bc89bf0bea)) (q (w 0x30aa1b4c59d0722 0x17d610a87d91a22 0x238231dc58111c1 0x1ff233fc5b71afe) (w 0x85402d89710626 0x270e5eb887292b7 0x32d252ac6850c21 0x25c43f34a8589b6))) (q (q (w 0x16e4ad821500b6 0x293c3bb87bd0cc9 0x13fc2dc84950e9a 0x38444e46658762) (w 0x132626c84c892b7 0x2a462d3839b0ac5 0x37ea365c51f0d95 0x74c4db4aa786ca)) (q (w 0x4f4017836695df 0x1ec0d5844b127a 0xd745b04b078ffa 0xebc47d82ec962f) (w 0x26b46f682b106b6 0x23ee02d845f0ffa 0xac41c780cb19b1 0x26b422581b1107a)))) (q (q (q (w 0x23ec08187fd163b 0x187422f8a6d102e 0x2c1c02d868111ea 0x28641b3813a91f7) (w 0x336a50cc07b0362 0x23ec4794a6d937e 0x2c1e1d7849491f7 0xf225a8c1131b91)) (q (w 0x2d561ec83dd0846 0x23ea5aec5b70b01 0x17942b148fb8d12 0x1cc0f183a3046a) (w 0x2d864d58dd28bcb 0xb345ad83590369 0x1a9c48b825305da 0xac43a887490e06))) (q (q (w 0x1c4c3538dea96db 0x1d243538dd29823 0x17ec68f4c138ea2 0x293c38282cf0a82) (w 0x369c3848a830eee 0x1c0427f84fd1356 0xbb443286fb0dfe 0xac422f861d06b6)) (q (w 0x150658e8a1889fb 0x1c0637a89bf1251 0x78c1d18cf116a9 0x1ec18587b70232) (w 0x35c4d4881683c7 0x44c16d49a98196 0x44c086875485b7 0xb342aa86429433))))) (q (q (q (q (w 0xac44d58917152e 0x240c01f849a963b 0x1bec3a482ef0932 0x1a8c06880d9163a) (w 0x40c08a88870562 0xfe3fe889b08be 0x183c6ab84751781 0xb1417e86690cd6)) (q (w 0x8d42a281db113a 0xa9c03d83631a5e 0x126e41d830b044a 0x1ce4334c1a10879) (w 0x13cc68f85290a4a 0x117c1a785fb11f2 0x1c9a1a7c0d901a2 0x126448182ef0836))) (q (q (w 0x34cc292441b88be 0x1c94393cd7114c6 0x106c0838d1f0d26 0x1dcc06880d9069e) (w 0x1a8c37d87490eb2 0x126c44382b1163a 0x117c46b8369007e 0x23cc3fe868b1136)) (q (w 0x126e47d88cd00b6 0x1bc60cc3a31a91 0x34406c836716da 0x40c08a88870d46) (w 0x151c3fe889b08be 0xa9c0ee8d36983f 0x30ae41d830b044a 0xfdc1fc8a6d08f5)))) (q (q (q (w 0x205c03d89a498cb 0xac43518a8d0196 0x126c60f8c2b110e 0x16c479868b0ffa) (w 0x2934481449b91f6 0x106a345c4f913e2 0x363c34a4c1f8562 0x1aa44f8803d0f5e)) (q (w 0x153c31e469588be 0x26ac48b8709059a 0x4e406586a28a9f 0x1a5263fc31700f6) (w 0x13e434589f113fe 0x31fe63f805a93ff 0x126a644ca0d0935 0x23ec3f949db93b6))) (q (q (w 0x1a5434548fb9912 0x1a5602d82e7145a 0x2c743dc89f91459 0x1fd402d86950fd2) (w 0x1a5624d8c8911f6 0xe12578caf10711 0x26c46424c9b81ae 0x329615889b194ba)) (q (w 0x1a5465acc890ffd 0x330e13d82128d2b 0x126c3458c891459 0x1efa644c10311f6) (w 0x27e401d8c119822 0xac45c1830506b6 0x28b466dc6a301a2 0x23ec6448c7f0fd2))))))) (q (q (q (q (q (q (w 0x16c10a89db0706 0x32d434a85470936 0x10b621683d48937 0x23322d0c6970b41) (w 0x1bea34ac30b1b12 0x117c27e82ed0a9e 0x13f61ad82b10c3a 0x205c27e81030a81)) (q (w 0x1a5444382b1151a 0x16c479889b08be 0x14446eb44fd919a 0x23d4466849b0616) (w 0x112a27ec7fd09fa 0x126c22a8ded13be 0x221c65288170362 0x233422f805b09fa))) (q (q (w 0xd9439f44fd8ffa 0x153e22287a68a83 0x16c22f8369007d 0x235c5b68c18807f) (w 0xd9c00b807b007e 0x221c35180d11136 0x16c22f8103022a 0x24bc4fc403f91e6)) (q (w 0x27fc47a469593e2 0xb145228bc08d2f 0x76c131889d0be6 0xa9c2a282351a5e) (w 0xc2c1128c2b06c6 0x1c9a1b1c07b1076 0x41c34886930e3e 0x1d643b9834f183e)))) (q (q (q (w 0x2c741b486fb0e92 0x1a8c06c80d108be 0x205c06589a486d3 0xd8c4438ca50d46) (w 0x23cc02d849b08be 0x149201fc03f00f6 0xfc34b43639b42 0x16c47987fd09fa)) (q (w 0x13f622685f2807f 0x1a5e01f849b1a39 0x348238fc31715bd 0x14e429d850509b2) (w 0x1f7c22a89450e4f 0x16c22f87e9194a 0x1a5c01f871f0936 0x23ee2888c668e7f))) (q (q (w 0x69c1658df31515 0x1c7c02d845f1002 0xfc654873f007e 0x24be1d783d68e7f) (w 0x269601f871f0ffd 0x26924edc9ab1909 0x5340b8473f8e7e 0x27fe1b5834c934b)) (q (w 0x28ac3f983690fd1 0x16c1c1803f0936 0x28b651587f286d3 0x379a522ca2b0fd1) (w 0x1bec2b58b3b0c96 0x13c43488b610d9e 0x2db424c89030766 0x36406882b108be))))) (q (q (q (q (w 0x16a42f9456b8d46 0x1f0459f84590556 0x6640d084f1051a 0xd3c632852f0a4a) (w 0x304c5b087590ee6 0x20042b58103020e 0x28ac3f187f50fee 0xac466d86a301a2)) (q (w 0x85422f8a2d148a 0x16c1c1803f0936 0x150c3f0434f86d2 0x336c51587f51002) (w 0xda41a78a2d148a 0xe0c01f849b042a 0xd3e34b873f00b6 0xfc24d8a2b0ffd))) (q (q (w 0x13e45fc403f869e 0x28ac3fa434f88be 0xecc1d88d5c86d3 0x15ae0d388fa8937) (w 0x205c325c9db0df5 0x40c1b380eb05da 0xd6c0d5893d0aee 0x16c6c488870562)) (q (w 0x37c447889c8d2f 0x4540d188411b26 0x233464d88170e7f 0x23ee34b805b111f) (w 0x13c1eb814b02e9 0x8c451f85e71bf6 0x164a0bacd1b046a 0xa9c3768233122a)))) (q (q (q (w 0x5d40e281ef05a2 0x364c06580df113a 0xc1408181a31082 0x205c47d88870562) (w 0x16c16584791936 0x151c03d883b007e 0x205a0bac697119a 0xd9c642857701d6)) (q (w 0xbb437d89ab0356 0x78c44382b106b6 0x78e49e84910206 0x17943db8305110d) (w 0x15de0f18103119a 0x133c23d8bc115f1 0x17964b1847e8b27 0xebc2db856d0c75))) (q (q (w 0x179e55e866303e2 0x1bec3a487b905d6 0x68c42080cb0bca 0x223c44382b106b6) (w 0x13e422f8c9b102e 0x15dc46b81e3119a 0x5d602d817511ae 0xd541798d1f059d)) (q (w 0x1c241f286eb0e5a 0x18e422f89ab11d2 0x14fc02d82b1007e 0x78e02d82b10e82) (w 0xbce15889ab059d 0x5d42bbc67911e9 0x23820bac7fd007e 0x7c433f463b96ba)))))) (q (q (q (q (q (w 0x1a1c466467f8cc6 0xe4c5774697807e 0x15da396cd1f0d3a 0x1d0634b803f09f2) (w 0x6dc39d856d18ed 0x117c20a847b0cc6 0x1b3c1ad821514b2 0x36418281070d22)) (q (w 0x1bea447c05b01a2 0x2ee247dc45f17fa 0x23ec44788930f6a 0x294451b488f86b6) (w 0x10543328661036e 0x16c10a845f07ca 0x17d41558b52927b 0x27cc0d081f10fb2))) (q (q (w 0x12ac31184f51782 0x1b3c4478391127a 0xd6c0838d1f0d22 0xb2c33c88f5060a) (w 0x68c03d889b007e 0x1a5c65288170562 0x117c0ba87fd135a 0x16c06c80d10e82)) (q (w 0x1f1448149db8a8e 0x14fc0fc86268f8b 0x1d641758e0d06c6 0x258c38186a71226) (w 0x7e615887450e76 0x2af4331856d036d 0x37aa0dbc913125a 0x29640db870b0dda)))) (q (q (q (w 0x1f14083889b11f6 0x29621b1c8f50562 0x1d7c3ab8703036e 0xd8c38b83f70a4a) (w 0x1b3c10a867911ea 0xac43e281070d22 0xd8e068889b01b2 0x276c1b1835b0aed)) (q (w 0x5d44d6803f00b6 0xd8e3a086970ffa 0x1a4452c86cf036d 0x1d1439d81d30e06) (w 0xd6c22f8481136e 0x15de1828105020e 0x2c6c0e281a10be9 0x1bb42de826f05a2))) (q (q (w 0x29640f881b71aa2 0x1b3c1ad82b1042a 0x1bea0dbc89b0d22 0xf9433281b705e6) (w 0x1a741c8835b08be 0x85402d85770726 0xc14082889b020e 0x6dc0fc847e836f)) (q (w 0xe4c34e86930e4a 0x16c10a845f0aee 0x414083835b1136 0x179c52c41b7860a) (w 0xbcc37d87490f72 0xfc33c88f506b6 0x1ff44d6805b0d2e 0x5d61b1874102ea))))) (q (q (q (q (w 0x2aa20fcca611251 0xe440b4363976e 0xfc02d80d70aef 0x233427887fd02ea) (w 0x233471087fc8b7b 0x205c40f8c848bcf 0x221c15880390beb 0x16c22f85bd0bce)) (q (w 0x13c43fe8175007e 0x135c3d345bd919a 0x131c3d345e7898e 0x6ac3ae8537128a) (w 0x7ec1d98aae8c4f 0x1a5e64088e08ccb 0xd646a946cf8cca 0x383460f85fb06aa))) (q (q (w 0x1a9c48989d105da 0x11ec3a2873b0e06 0x2d9c44382b11136 0x34422f8175007e) (w 0x1a4a2fdc05b01b2 0x17ec1c88d710d9e 0x18ac44d80d101b2 0x23d45b388870562)) (q (w 0x13c40ba803f09f2 0x22422fdc45f00b6 0x1d1438182ed06a6 0x221c158845f0902) (w 0x23d401f84f116ce 0x1b3e02d817509f2 0x18a40a280b90c01 0x78c33283550d26)))) (q (q (q (w 0xfc31c845f0a7e 0x1af434b805b0562 0xe4c6b887050dd6 0x32942fd86cf0722) (w 0x13cc27b889b08be 0x23d45b388870c56 0x13c40ba803f09f2 0x30541da40b980b6)) (q (w 0x23d464088e1127e 0x1d1439d870313a2 0x1e441f2839108f6 0x41439682b11136) (w 0x221c05c8493020e 0x13cc47a862b16ce 0x13c42de84f909ee 0x226c01f805b08be))) (q (q (w 0x26b46c440b982ea 0x1d443818cbb110e 0x51602d88f51206 0x2e40a2867b007d) (w 0x23320f1c8cd0ffa 0x313c39d44938eba 0x321428885768b7b 0xac448187510d4e)) (q (w 0x16c0a281e3110e 0x2e43fe8175007e 0x40c4d44145919a 0x16c3fe88cd028a) (w 0x251428287a683c7 0x6ac2498a850aef 0x298a2fdc8cd0ffa 0x244c496869d0cc2)))))))))) (q (q (q (q (q (w 0x336437683910726 0x4142fd8817190a 0x221c158835b020e 0x16c22f88f51c42) (w 0x1ff40ba889b007e 0x78c0a288cd0172 0x51433d88cc828b 0x144401c45fb807e)) (q (w 0x17ec44382b10bea 0xfc02d845f028a 0x78c46687fd02ea 0x5160d188168073) (w 0x1cfa0f1c8f51936 0x32ec2fac887135a 0x326c3a888170e06 0x17ee02d88f51206))) (q (q (w 0x18a6065830b1071 0x18a402d80d70289 0x1fac470414595d6 0x34406c86990cca) (w 0xb3c158889b08be 0xd643538e0d0dc6 0x1f143a8835306aa 0x51444382b11206)) (q (w 0x1ff401f805b0bf6 0x292a0a2c0390172 0x224c0d087bd07c2 0x223c1c8893d09ea) (w 0x1b4468f873906b6 0x16c06880d90d32 0xa7e271829e8bf7 0x21044d681070bf5)))) (q (q (q (w 0x40c44d80cb03c6 0x221a314c05b11ea 0x326c40b873f036e 0x26b233dc05b11ea) (w 0x19ec31488f5036e 0x356c36541b78c52 0x18ac64085c30c53 0x168c1fc85248cf7)) (q (w 0x156c4b181d10eb2 0x10622adc47b0ef2 0x1d5c3a685250eee 0xf961f2883511f2) (w 0x6843ab83e10a49 0xebc531894d1226 0xf942558bc107ae 0x14fc2ad838f0722))) (q (q (w 0x18e422f867b11c2 0x3440ba889b007e 0x1e1c39c805b01b2 0xf961aa8dca87c3) (w 0x347c0db807b07c1 0x40c42089ad020e 0x68c02d889b0196 0xf8602d80d7102e)) (q (w 0x7c423f873d163d 0x1ec4f382330b6e 0x16b41538e1111c2 0x117c44389ad044a) (w 0x31cc23f42259076 0x117c112855b8562 0x40c0ba803f00b6 0xe40a283e1036e))))) (q (q (q (q (w 0x1ff201cc7fd0172 0x15da05cc8cd0c4e 0x1ff40d580b90926 0xfc0ba80b9919a) (w 0x136c4d88816828b 0x28fc1b68670836f 0x896315883b0caa 0xd9c03783a31981)) (q (w 0x138c26787a70ffa 0x205c01c88d7044a 0x23d45b38887194a 0x13c40ba803f09f2) (w 0xf8622f805b028a 0x28fc12485b312e5 0xf84146c28d0a82 0x221c65288170346))) (q (q (w 0x13c427c88f516ce 0x20ec01f805b08be 0xe446b87fd02ea 0x78c42043e1828a) (w 0x326c2fa881683c7 0x124e3fe814500b6 0x25840ee860b1961 0x124c47a81151baa)) (q (w 0x20ec01f8887135a 0x77601c88d70ffa 0x30a430d8c1112f1 0x854249c35b0562) (w 0x235c0ba889b007e 0x41408383e10072 0x7740a2805b060a 0x28fc6fd8ce2828b)))) (q (q (w 0x37ec213433f867e 0xcfe2d2833f1786 0x109e27184cf0f4e 0x5d441d803f028a) (w 0x329440b803911ae 0x51622f805b03ba 0x89432885b10d95 0x2ce43e242258c56)) (q (w 0x138c365828d0206 0x51447a862b044a 0xac465288170346 0x16c22f83e103ba) (w 0x1ff40ba883b007e 0x1cc03911ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287759922768338584462920419164164),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,515044718053547161499015979150),(27,846840451219166216171825692679),(28,9150346227178059522133),(31,9297920179767735935061),(45,6235476935654773530676),(47,6383334645811997974663),(64,30528513261074680861827077),(75,193520556818461),(81,113260906021007),(82,1117016417613070540),(92,140754468929632),(94,999908529421893767),(95,1121523314164293729),(98,628949710622483078592865738907),(109,19949194611137382822494212),(114,9482567807375242477704),(128,472948712273240629038416101524),(133,959353042561581201),(167,9224371956933029240979),(171,549711271537550547573542109319),(177,981888633421389970),(189,7674638251220450508936),(214,1013431976714698897),(218,28317776298909169624835092882556359134184931999748),(219,626472621581248701529483288626),(220,257522661627167870579594543126),(221,216060880781411),(228,119687567306487366009823269),(234,15237433991083321770006),(235,6247229765881803170348101124898822),(241,345768094591924648322981725776511136079925),(244,810742502202318980),(245,1026915284316102788),(246,1026919682362613892),(247,1026919682631049348),(252,3579091736499086163988),(254,262462330902642123870004674578),(263,819750800968704134),(264,1035923583082487942),(265,1035927981531652230),(273,10920940892388331790341),(277,9335083926778918805640),(284,1769972931565568044),(287,138551150149788),(288,1013411083510292616),(290,492749102924242514252317917318),(292,102266259734690),(297,1878069767647412269),(298,229261395861589),(302,140753461969069),(314,13208337187768711503919),(316,7859141721854412128389),(324,67103500276666613709832339),(334,1176501089039917271056484411686916),(335,5131957236223072967631589717713032),(349,262473514278206863475046973444),(356,101717107875892),(365,819739254955474998),(370,56826302738953897734586516),(377,229251865813012),(386,4685909891720541560854),(399,1139542110049312935),(401,124833028297934009629335590),(402,9408654724793481052317),(403,15975429841075831193626),(410,140200014946457),(411,124258908332187),(415,77380587539275689678356637),(422,1121500773102272665),(423,4685909891720541372436),(424,1720444885033271351),(431,3456788386828252150479121295447848218536230916),(433,572008833883725856),(435,136349710737540),(436,1153058409106710628),(446,80273342496835),(449,1491011),(450,4685909891720541347860),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(458,59488956659663841706005026728650768388),(459,1468229558850871302),(470,1026937276964839556),(474,1648386740299874350),(482,999917328669024391),(484,1035945575865442438),(498,1819512527802261548),(500,923326993851793540),(502,932334193106534532),(504,986377388634980484),(505,119860593524899),(512,8412404431376664789092),(513,13758939272),(518,107598235332395619655786537),(522,7768477347008829157950831796592706),(524,13208337187768711651407),(525,465557787601701690339386409654765251346436),(527,55617266207344130883035289),(531,633901773822821832425634807965),(534,936862535101046920),(543,1144038015041675390),(549,123708212846745),(552,1013431976714674336),(560,1783494729120989230),(561,886396201694690895436865437737),(564,11363649242107861958661),(571,981902380739747986),(574,240188780588241035894852943892),(578,3579051200253008281620),(585,23386847553297265260663715394589212218798070972422),(589,2150190460839210870385628521054212),(590,7674552683927042113669),(591,1135011022027194523),(596,999919528229519510),(599,127008023134358),(600,15385134048311459332122),(605,5111711970865893116038532394287244),(608,140203706269883),(612,1117016417478754461),(628,1135030266232471708),(631,8117526753722108256404),(634,572010485097414688),(637,14093884496543492988990),(638,140753327726768),(659,3579091736498884837398),(665,140752589668572),(672,9408839379524223475862),(674,15436906723),(678,21103644618596734156301656859059920917),(679,1117016417277452492),(683,13134568226422474448964),(685,382851051994652692),(693,140754602959005),(695,7674638256168252850309),(696,7748456756011550802067),(698,108202919607636518030991401),(700,1121489226686472340),(711,1603340298196131876),(713,6896645737863001515347799857340498),(714,572025878663061536),(715,1585336894333050960),(716,67),(720,32947139744644019507281964),(730,1135037413527748780),(734,1535779155819012118),(735,1648378493358686254),(736,17114521735),(747,1144045712428351662),(754,229253879316500),(755,1139547060267884750),(765,15438527285924774355282579727901589455794562310150),(768,1945622115810689074),(771,569521334739154296395780898948),(778,140754199945369),(788,9445881522749135765727),(795,1144045712428294318),(797,1117001570380013670),(800,37783433336941040000933929),(805,1400666216913584157),(816,8276168942867201469388755357417534),(818,31133049957870936080433159),(819,53332622573600),(820,12396648911232129663009),(829,1153061709319962855),(831,945861148100779050597792333863),(837,4686035998007800537110),(838,1751936540138848260),(839,8191210140627708854419),(840,1769950938648330244),(841,1787965337157812228),(842,572025878663061559),(844,1823994134176776196),(845,3318039),(846,1842008532686258180),(847,7748447747163028619411),(848,229256563433492),(849,68725181423636),(850,169882935795732),(851,3547445),(852,4686035998007800537158),(854,42540468498603966751884245023749062812),(855,15237560078127449128986),(857,3173137230899041058820),(858,707149264204210309),(859,3514653),(860,3219739),(863,3318043),(864,3416349),(865,25692699239101327122530316),(866,262470492037476332793191841836),(867,3547421),(868,131401304367238),(869,140204377366732),(870,29319808824936074953621524),(875,3449129),(876,3481897),(877,3547433),(878,15385134030717125541914),(879,32039854998555396720312336),(880,1783483730447679532),(881,1819512527466643500),(882,1842030525603495980),(883,1026940575633997924),(884,9445881507353757687953),(887,7674624745369370738828),(888,4685909891720541683732),(891,421967749342159458715783104809592705564676),(892,53331683049504),(894,3137847),(896,169880385658900),(897,3547447),(898,14942340130748496445506),(899,756685010740740136),(900,1878068121400131634),(905,3547457),(906,3187015),(908,1153045214430208153),(909,382851051860295700),(910,262474119257666047147430658054),(911,136904298537113),(912,1472738107891236910),(913,80273342496875),(915,77379554427031419408851096),(916,274854729019115366590001463342),(917,14610298737421724516418),(919,1026900988382969956),(920,954843394345042004),(921,1153060607526084765),(927,9150413823508030398617),(929,945824577910286286126261583916),(931,2810153),(933,3449175),(935,1153045214430601376),(937,1134987379439861884),(938,1143994578694602878),(941,175924612169745),(942,1153060607928934560),(944,963850593599782998),(945,819735405523927094),(947,55617266207346879662104724),(948,3121509),(949,3481957),(952,31133566412661804285370376),(954,3449191),(955,3481959),(961,117110270566547),(962,4021840609817492029444),(965,1153060606586691772),(966,1035908187637710950),(967,139103322210457),(969,828750302635278469),(970,15237573608719084118071),(971,83572682702980),(972,1008886589873487968),(973,810728206269186100),(974,657604719426961424),(975,127008693756039),(976,6247244621162274576897000062631940),(977,125908377272456),(978,125909182619784),(979,136354073264332),(981,1031445275242373253),(982,125909182128261),(986,3137877),(987,1116993323170717828),(998,38388006882169101574660118),(1008,140204444541154),(1013,140204712976574),(1014,1153052361860325581),(1021,186922815889476),(1025,127008761045158),(1029,8449437547607555735699),(1042,1148557008100040866),(1044,77075810226508334890238102),(1045,7859069664260307075112),(1047,257522057164172478927826354196),(1051,66498779207020608142491780),(1054,761196308224721044),(1058,6198795141428650868776),(1061,55314555042511816999641128),(1068,623989487689469876103349305497),(1073,7563957791726800871560),(1074,38386863152510234679238678),(1078,170977615298596),(1082,1148557008569802909),(1083,846777897163571333),(1090,3800308532601191473188),(1094,68725181407252),(1097,1720444883154198590),(1098,13208364209366676987945),(1099,125908377272518),(1100,671106171855872082),(1102,136349240836228),(1104,968371786755506323),(1105,140754602811568),(1106,118209647976595),(1111,981901280825409620),(1118,981902380337037398),(1125,1387164214124494889),(1130,140753462198417),(1135,169328750534692),(1140,1878056575655624781),(1142,1396149973305188390),(1144,1144034165945630846),(1148,12618036870511105556559),(1150,855785096552554646),(1151,6936804533563372576901),(1152,1720444885033271358),(1153,1540282755446382614),(1154,6383316631413488566420),(1155,1878069770868924493),(1156,38386973864499874327953428),(1157,4564057206446336809721012212007047),(1158,16711590041),(1159,3416421),(1160,140202162667727),(1161,3383639),(1162,3383607),(1163,3416445),(1164,563009333559427104),(1165,4686036004055785652256),(1166,130857387319462),(1167,8302003224201131196573),(1168,1540282755446104086),(1169,38387195238940657773371433),(1170,138003474981012),(1171,1153061709319676109),(1172,186922815889428),(1173,140202162667673),(1174,3383679),(1175,114362363740231),(1176,84122774044758),(1177,123709488226454),(1178,117112082432133),(1179,117112082702469),(1180,1067469668241670228),(1181,16711590057),(1184,2892061),(1185,990909030104211609),(1186,140752589545632),(1187,188571949088788),(1188,3468379745758919294996),(1189,2793793),(1190,3579091736498885148704),(1191,4686036005155297280032),(1192,101716973527080),(1193,9445881510652762488994),(1194,17114833145),(1195,3121461),(1196,2941271),(1197,9150400296215131504772),(1198,2548021),(1199,1148519072331514006),(1200,1148519072331612310),(1201,3416405),(1202,828758550046113927),(1203,3514721),(1204,176478126473248),(1205,2629941),(1206,3449173),(1207,123709354033357),(1208,101715093651496),(1209,1153061709319864508),(1210,14899929223),(1211,5172628522808001532572920202862724),(1213,3137857),(1214,15101116552),(1215,2435213424755130548228),(1216,2629943),(1217,7010469897823791005838),(1218,2287634982310930284564),(1219,689132662241525788),(1220,117111746961556),(1221,8191061518541202309262),(1222,1860020734655873062),(1223,140752589652128),(1224,1116976830227316788),(1225,77077212210584783945040034),(1226,846777897163399315),(1227,959370087072440467),(1228,563017027187785764),(1229,968383332164452484),(1230,9150598471643313807513),(1231,1724930340168548422),(1232,7010591510957722378375),(1233,1396163716931960851),(1234,8117553768722064375948),(1235,196271215165548),(1237,3416373),(1238,101716168220726),(1239,1153060606586618013),(1241,1535756613347213332),(1242,25692699239112873404039188),(1244,1153045214095081632),(1245,1607831801718931476),(1246,257522057164249056065618214932),(1247,3514709),(1248,1139511323186667673),(1249,136901278285876),(1250,1148522920622260386),(1251,140204713124024),(1252,101166412488840),(1253,1031448024155627655),(1254,8301741982433502462088),(1255,123709488152726),(1256,3383655),(1257,4686035998008270110752),(1258,1153060608801546448),(1259,950360688727212182),(1260,140202833739929),(1262,1153061709319880926),(1263,9445746390018014355616),(1264,828757450534715528),(1265,115465033918152339079282710),(1266,968375087236669593),(1268,9445804942310728138925),(1269,279253417023815712),(1270,20737663098),(1271,563017027187671060),(1272,25502408829),(1274,1017935026519163058),(1275,1396163717401862163),(1276,14093884498192760496183),(1277,720660063086346385),(1278,1157563659545469103),(1279,1148554806459515033),(1280,572025875844186150),(1281,2287643989510319243286),(1282,1121512867863625780),(1283,136901613240372),(1284,140754199961781),(1285,1396185707164614694),(1286,16711491737),(1287,8449437548707872874653),(1288,571987392601571360),(1289,21542969452),(1290,69827377479712),(1291,11400556238304780271652),(1292,1143998428126150782),(1293,9371954918370892693659),(1294,628941247698974383220416757902),(1295,125909249728676),(1296,1139514621721690274),(1297,1017933926403367090),(1298,27985420410),(1299,13758922888),(1300,14295867528),(1301,140754199847065),(1303,23690453114),(1304,169328482099236),(1305,262473514794756239832709087236),(1306,828762948898160788),(1307,12618144956902162448454),(1308,1139536614974398660),(1309,1139536614974398628),(1310,1396149973036736550),(1311,1139514621251829917),(1312,981897982156251301),(1313,76774980719648480066453646),(1315,6789226077373598974100),(1316,1126024165750956215),(1318,3121495),(1319,3514711),(1321,122060220833942),(1322,16980582625),(1323,125908377288852),(1324,1396185707164639270),(1325,107598235323386772274356229),(1326,1531270608053510173),(1327,53332622688288),(1329,1540282755446382662),(1330,563017030140674077),(1331,279252317310844960),(1332,279252317310812180),(1333,828748653367836820),(1334,22885146732),(1335,563017030140936224),(1336,4685909891720340357152),(1337,9445868003702574022860),(1338,833265998501306502),(1339,1148555905367113890),(1340,1544764912113598486),(1341,14698602646),(1342,572025877857714244),(1343,1711554783766814740),(1344,1157564758922084448),(1345,15385147574503235821645),(1346,1153060607929073821),(1347,846777897297813668),(1348,1040433780048076967),(1349,572025877857714196),(1350,562996686222671901),(1351,9408956492909435797708),(1352,15369609380),(1353,851279847053607069),(1354,1819524075560099884),(1355,229256563695684),(1356,141303955308668),(1357,1148538865957093533),(1358,31133566403654604560826376),(1359,828761849185280148),(1360,1121499673590669476),(1361,9224227824150620029085),(1362,1121500773102297238),(1363,1148522920219582626),(1364,1720444882952634419),(1365,15237582613717973393446),(1366,13154525320),(1367,26297162157928486757777430),(1368,1157562005512503348),(1369,9187550532427432124542),(1370,25502392371),(1371,140203706245310),(1372,229256563695636),(1373,1153061709319823535),(1374,12618144956902162473030),(1375,1396146124611698710),(1376,2072825),(1377,16711606453),(1378,1031448573777313925),(1379,69827377422368),(1380,140753461944496),(1381,8117414157133615890579),(1382,1878069769794920477),(1383,9371909852130196578344),(1384,1126024165952250003),(1385,7748434238013413949587),(1386,990909025943101573),(1387,7674638264415596716168),(1388,235303877386260),(1389,436893148481191968),(1390,186930197864530),(1391,16711950520),(1392,127008962560166),(1393,1134995627052072988),(1394,16711606425),(1395,127008022913171),(1396,828750302903738501),(1398,136904298651829),(1400,60150848751903525773131908),(1401,1071983720276615343),(1402,6789217068524942598277),(1403,12617996332615759978518),(1405,1153060609606852796),(1406,186926976639058),(1407,127008760733831),(1408,959382182505652377),(1409,1153061708313157822),(1410,1022420481855627428),(1411,1540340480276619346),(1412,1022418282630906004),(1413,1013430327111630998),(1414,1148541614467629206),(1415,62870636617056572025143429),(1416,8191210148874247389329),(1417,9150521906049991196817),(1418,8449433044008532385925),(1419,1720550988039798831),(1420,828762948898250902),(1424,127007552766087),(1425,1148541614467727510),(1426,77075810226509984157679766),(1427,6494006103054195196039),(1428,815235655193903188),(1429,15369781453),(1430,130857387729094),(1431,959382179284066437),(1432,828762947488784532),(1433,1720444885033402430),(1434,1026918033095172228),(1435,9445881505702812680354),(1438,990909030104211613),(1439,9445881505701738938530),(1440,4624854909797813294788254985568404),(1441,108202698242201285109932073),(1442,1139527817807437981),(1443,9445872513899875115196),(1444,139102516822221),(1445,1117010918779699332),(1446,1139547059596730551),(1447,11437229051169969717255),(1448,1134991228871409788),(1450,1035945575193837702),(1451,25502392427),(1452,118211393142934),(1453,25502392379),(1455,990910129817165981),(1457,7932928713543084351635),(1458,140204713033950),(1459,1153061709319749815),(1460,1148547662855405744),(1461,13208337187768711176199),(1463,1396220891536703526),(1464,127008761372838),(1465,1153061707843240112),(1466,37480722140567033904218156),(1467,210015244607582),(1468,130857387704535),(1469,108864805675144),(1470,1711436586065633325),(1471,108312969494662),(1472,10920940888539839766533),(1473,572025875844210726),(1474,1711543788650209312),(1475,1148555359436914878),(1476,127008023158934),(1477,140204712886460),(1478,140203236311206),(1479,968378385771675814),(1480,1783469987894755344),(1481,76170591758968490734878868),(1482,1153061709319774415),(1483,125908511531215),(1484,932341890627543180),(1485,8043748802220791185540),(1486,1837529677708247086),(1487,125358352138256),(1488,140203236540582),(1489,1819512527466668073),(1490,127008761110703),(1491,140204712566957),(1492,572024229194088480),(1493,28992069757),(1494,69827377422384),(1495,4686022487209387941920),(1496,1148548762098712766),(1497,118211594346631),(1498,1148554258851471495),(1501,1139547059999326365),(1502,77380587548290037705048226),(1503,127008023117960),(1504,16644784337),(1505,1153060608197230779),(1506,77380587633839737786450082),(1507,572025878663118880),(1508,238047824592932),(1509,1148554809681100897),(1510,9445881514501657575622),(1511,130857387548838),(1512,15503843494),(1513,1153045214430617760),(1514,120960709206164),(1515,2089209),(1516,1400689310483333182),(1517,1139547608681193629),(1518,103366442524835),(1519,571987392802979862),(1520,118211795656837),(1521,114362967720069),(1522,13758505093),(1523,68726724886560),(1524,14430126287),(1525,114362498031751),(1526,1026937276561686660),(1527,8523413684433464918150),(1528,13288743047),(1529,13960265861),(1530,1026937277233332422),(1531,959382182505652371),(1532,3579091735399373209620),(1533,112713230590085),(1535,8523395679379461947524),(1536,1720444885033402462),(1537,9445881514500113580177),(1538,936844940499099788),(1539,140754603163823),(1540,64382089111547529435299997),(1541,572025876313931808),(1542,13959757895),(1543,886461786031288140784453672992),(1546,1396172513025081391),(1547,11437445226701466550279),(1549,140202431144134),(1550,140203236540614),(1552,215421516141055859897210675204),(1553,1157563659545428159),(1554,828761847977156741),(1555,756688860172288040),(1556,1153060609606852828),(1558,125907840303268),(1559,1153047412648550576),(1560,999917328870596761),(1561,25703735421),(1562,69827377741886),(1563,563003286044172320),(1564,16980582584),(1565,7932991765588678590617),(1566,17114800312),(1567,7785255666367503343748),(1568,6198795142532256833576),(1569,828750302635163783),(1570,101165338599559),(1571,828750302635262087),(1572,8449491592453157101716),(1573,62870636653085369849487496),(1574,125909249466541),(1576,6198813158030546354216),(1577,1121527164602957921),(1578,129757876101284),(1579,129757876101316),(1580,6457112614906776092808),(1581,968391031162069127),(1582,69520245219352135872135336),(1583,1121527164602982497),(1584,125908847075538),(1585,140753327890608),(1587,140752589668512),(1588,1126026915805282482),(1589,169328482099220),(1590,120960574963845),(1591,12655038445049581330454),(1592,1585336894333050909),(1594,140754602934447),(1596,120960574529669),(1597,130857387704527),(1598,140203236540623),(1600,1153061709118496990),(1601,140202162692249),(1602,1387155418031472669),(1603,8449626707038980866180),(1605,140754602811582),(1606,9335178530960543547549),(1607,720660063086346373),(1608,17114833071),(1609,846777347407683732),(1610,118211594543254),(1611,84122707067025),(1612,4501446951832146821140),(1613,4685909891720541544477),(1614,1148557009912316094),(1615,117112082899092),(1616,279253416822439958),(1617,1441205211233591313),(1618,382851051994652701),(1619,1720444884832075831),(1621,122060220809351),(1622,1040455773166420136),(1623,2040033),(1624,139103590695076),(1625,118211594215559),(1627,1720497661725876279),(1628,1396185707164614678),(1629,1396185707164639254),(1630,633901773896640338319736512693),(1631,139102651064525),(1632,13893140616),(1633,1035927981732978822),(1634,120410818699412),(1635,14430101639),(1636,127006747459719),(1637,15385134050509878386741),(1638,15101255815),(1639,125908376821907),(1640,125908847075476),(1641,968373436022988947),(1642,120960574455955),(1643,9445804952206936891567),(1644,3136315825087020679188),(1646,127008022667411),(1647,1040457422433861800),(1648,129757741613093),(1650,175928370511901),(1651,122060489285782),(1652,129757741736132),(1653,8449559153044570308740),(1654,15101100168),(1657,828750302635278471),(1658,828762947488784519),(1659,140204712960220),(1660,114362364010649),(1662,7859141737249454194841),(1663,1013411083510292628),(1664,7932928714642126086279),(1665,1022418282765140118),(1666,1026937276561793160),(1667,828755250907390102),(1668,122060220211335),(1670,959381083127947397),(1671,9408654726442077364369),(1672,136348636086288),(1674,1040432680737775752),(1675,1076486769141743812),(1676,8707894651362471149736),(1677,828758550046343304),(1678,140754199961769),(1679,15089819494550180372486),(1680,119860593524888),(1681,959366236768223379),(1682,77380661434355418943291554),(1683,30830486412040401280090116),(1684,77380587633858430155210914),(1685,707149264069992583),(1686,6789122479188201341073),(1688,138551150149807),(1689,1468229559052197894),(1690,968389381894627481),(1692,8301827550826086908040),(1693,1139536614974202029),(1694,20737679485),(1695,125908511531156),(1696,125908377297060),(1697,1157562007659970644),(1698,1400689311288770615),(1699,14093884498193632993367),(1701,1153045214564393105),(1702,139104932520105),(1703,1116979029519540358),(1704,252559716987521837668862312452),(1706,2150158271677774314969489413120046),(1707,130855843766437),(1708,14093884489946423287870),(1711,1139532215585317016),(1712,14905446627756126642217),(1713,1022632168259496368033604354070),(1714,122060220588179),(1715,11363649242107862130708),(1716,42041440018426925176632528130437988500),(1717,824258249356419222),(1719,19949194611138482535448580),(1720,119687567288493311217205314),(1721,120960574496901),(1722,7932928714643804045465),(1723,828750302635253896),(1724,11437445230550093045801),(1725,3800484172986658979881),(1726,7859141725702904152197),(1728,122060220711065),(1729,55616491367525793297137797),(1730,12617996332616565317651),(1731,7859141725702904266899),(1733,20737146928),(1734,623978001639660807331530440857),(1736,114362498097297),(1738,119989097627488584571437060),(1739,96725502829749450922336293),(1741,119989023840511190087385094),(1742,115465033918169381509677135),(1743,313097664906103861118466553564010214727816),(1745,139103321694361),(1746,1387164214124421140),(1748,1387164214124453908),(1749,14905446623357811671084),(1750,1153060608197394608),(1751,1153061709319807196),(1752,824258248752439446),(1753,1040455772025577607),(1754,1387137825308483604),(1755,243207025469734916),(1756,319785261900906500),(1757,7305658333200229924999),(1758,139103590449316),(1759,243207025671061508),(1760,208915598770227),(1761,1153060607928541337),(1762,138004548853956),(1763,76473302878739515617616004),(1766,981897982156128310),(1767,1135026966690889852),(1768,125909249400996),(1770,77075810226505036154028185),(1772,981897982156013608),(1773,8032096676863346030010875498766402),(1774,9445881521098122952866),(1776,13134568226422474448932),(1777,1148522920823586978),(1778,1711537191580508196),(1783,101167217795220),(1784,1153061708313116847),(1785,810733705034899477),(1786,88520954478620),(1787,88520953921552),(1788,8301845569623112196117),(1789,102266461036706),(1791,1031427681043259561),(1792,105015642783906),(1793,9445872513897727434914),(1794,77380661434337276867190946),(1797,815235105438089244),(1798,1387164214124494893),(1799,3136266277794537988117),(1807,549700692219197857197966205078),(1808,123707340431513),(1809,2150145887743171664255145149112326),(1810,1013432525530955928),(1812,6789226077373598998676),(1816,15101001880),(1821,9408960995957226791065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182c16188030491 0x19420a2ce010606 0x5d62d8839b1b8a 0x13c427c8b6711e9) (w 0xe4341803e83bb 0x1fcc54287de844b 0xfc27884f91456 0x16c06b82250072)) (q (w 0xf8618b8c38851b 0x1f7c26d81a7131d 0xe401f83e10fe6 0x15de02d80d7044a) (w 0x168e1128a2b0071 0xcfe19f8d5f0925 0xc1408385fb06d2 0x1f8c3ef8d4d0fd2))) (q (q (w 0xe401f82150b46 0x166406b80d1044a 0xfe2bb828d00b6 0x16e01c82250c21) (w 0x206a112c4150cc1 0x147c59f428d81ae 0x194c6af85ad06d3 0x18ac6038a3f0caa)) (q (w 0x16cc1b444158fc6 0x28fc32a86531abe 0x5d21b4c7e30c56 0x145c28f8d211abe) (w 0x5d61b4836d193a 0xd7a1b4c9d10729 0x29e424b435f8396 0x15de08386648927)))) (q (q (q (w 0x29722d1c9b308fd 0x2aba2d9c6f5137e 0x174c69045f5875e 0x10cc52145fb8492) (w 0xda22e9c5d3085e 0x15643b787650db6 0xda6158853f039a 0x3692191c9150645)) (q (w 0x16dc62946279356 0x1d4435382d48ccb 0x1af60e686979206 0x9222d9c5b305a9) (w 0x82c0a246cf9546 0x2f042e285e88da3 0xf0444e46eb8f4e 0x4c407580df1a0a))) (q (q (w 0x27e04f82488e2f 0x1574014864902ed 0x7d424940298ac2 0x1c46c1472d820e) (w 0x834162889d0e73 0x89239ec30105fa 0x347c69383df07c6 0x3ac014422581b2)) (q (w 0x371c2b040298746 0x19444e43df8aba 0xe8c0f3856087c7 0x1de6025857e8e83) (w 0x15f23c3c07b1391 0x296c1ca45d18ba2 0x1bfc48786d90eee 0xac40e6853f0df6))))) (q (q (q (q (w 0xc0c10586ce8f23 0x1e9c2218b128d9f 0x5dc0a68149011e 0x11546d647c582e6) (w 0x92454485d0903f 0x20d61cd8a388ba3 0x191c3d383b91779 0x1baa323c83b0c5a)) (q (w 0x1952375c659099e 0x9243d3862f099e 0x26bc41d85c70b8a 0xeb404e849c9073) (w 0x9ec156807707ae 0x1e9c2f88bd10772 0x191c32a84cf1782 0x26bc23c85ad1072))) (q (q (w 0x326c40b89af0dd6 0x184443787fd0172 0x184433d88f4875b 0x16b412443ad875a) (w 0x1bae1b282488c8f 0x28dc41ccbc90ea1 0xd6c0e685a3044a 0x117c15884f90e5a)) (q (w 0x235a112c305020a 0x45436848418c22 0x326c40b8a3f068e 0xa8c56b46d19076) (w 0x1f6403b8459111f 0xac41ad8a670342 0x205c4438a3f0346 0x23d405c8c9b0da2)))) (q (q (q (w 0x21bc0e687fd0cf6 0xeb442086111076 0x92431786ce875b 0x38040a2820b05ea) (w 0x326c40b883b022a 0x233433c88f50ffa 0x1cf20a2c6830d0e 0x20ec08a81a31c02)) (q (w 0x1ff464d8817028a 0x1a1c466867911ea 0x24c3d341458d06 0x2eec0b98177029a) (w 0x1f640d08bf885eb 0x11042e285ed0552 0x117c2d681a305ea 0x1b3e64d881709f2))) (q (q (w 0x29c4293803d1a4d 0x17b415487d90342 0xbd420984410b8a 0x1b3c06c80d10346) (w 0x13e444d856508be 0x16b43fe8c9b102e 0x834681857e8d9f 0x3ac6a787b70782)) (q (w 0x11e40a286cf0e2e 0x23d43fe8c9b102e 0x1a0c34388cd0cf2 0xf8e03883e2828b) (w 0x89444346cf8292 0x239c2b28145044b 0x233433c88f51136 0x1a0c43788d70d0e)))))) (q (q (q (q (q (w 0x1b441124145875a 0x233447a87fd028a 0x239c44d886f11ae 0xeb434186870cf2) (w 0x19e433d41458aca 0xeb62e28c7a844b 0x11fa368c27b0bd5 0x26fc01b89031b7e)) (q (w 0x1d943b686db1226 0x1c5e22f84f90ede 0x11fc3a286a71b49 0x25746bc473d88be) (w 0xd1c2e58d248ecb 0x160c6f0476d947e 0x1c5e06c87169083 0x25fa448c5cd0bd1))) (q (q (w 0xad448986d9006e 0x326437686f30726 0x117c16a86bd137a 0x1af62cc81cd09f2) (w 0x2aa2368c2870da1 0xd8c50848fb92f6 0x1b2c5b3436386b6 0x35c40b89af127b)) (q (w 0x19e446b886f0e7a 0x35c2d9493f9582 0x117c49f876d102e 0x21bc46b81cd1076) (w 0x2b0447a86791582 0x1af42fc85a28b67 0x14fc2c181cd08be 0x2dac4ac8a368d7b)))) (q (q (q (w 0x260a49fcdbf007a 0x2b404681671c02 0x6843ec8077013a 0x2f043d3893f0a4e) (w 0x4540d18659099e 0x36438b88410b36 0x205c4d787fd0d7a 0x20ec22f84f91936)) (q (w 0xb9c29f8583039a 0x1ff46e188168d7b 0x1af405c495981ae 0x189e31387488d7b) (w 0xf44bf82b50b45 0x26f41c98627146e 0x160c29f845f039a 0x189e27c81cd0d2e))) (q (q (w 0x1cd41ab86b90281 0x10f431184b11126 0x1ef429284190dbe 0x293c0d087770eae) (w 0x149c3a4874d1226 0x103449f83911206 0x189c06c80d10e2e 0x1a1c46684f91936)) (q (w 0x73444d88e708be 0x223a0a0c53f0b06 0x14943ec843700ee 0x244c29387570342) (w 0x1ff451f81a31206 0x189c40b80d9127e 0x226c22f84f91936 0xd5e29f85831076))))) (q (q (q (q (w 0x21bc20cc73d11ad 0xd5c46689591582 0xb9c2d981410d7a 0x2b0447088d710de) (w 0x117c2d14141828a 0x285c70643578562 0xd5c06c86f7052e 0xac40fb87910aee)) (q (w 0x7342c18141110e 0x226c43788d711c2 0x117c0a28ac111ce 0x51612b85f28283) (w 0x12ac15a83fb0935 0x3364361894908fa 0x158c548838f09ce 0x7140e588e1033e))) (q (q (w 0x1db438d867b102e 0x117c23c8daf12e6 0x20ec44d88e70b4a 0x157a0eec1dd0a46) (w 0x180c5e08d19028a 0x169432c8653099e 0xbec08a831c828b 0x1b443058e010606)) (q (w 0x5141a38a3f1a32 0x23d464d843d902e 0x21bc41d85a503ba 0x36bc5ca85e683bb) (w 0x346412b855e88fb 0x31746a5831c8963 0x10bc1a482ad0652 0x2bec2eb84db04b2)))) (q (q (q (w 0x180c30585431852 0x17a4140847d0962 0x1694466881f08aa 0x77406b843c855b) (w 0x21bc41d85a5055a 0x1e9a0eec1411582 0x138c2678bc11122 0x28fc68c86031852)) (q (w 0x20ec2d28145068e 0x5146528816828b 0x50422f81dd110e 0x195a0a2cac110de) (w 0xce20eec62d099e 0x59c30582491c02 0x2b425882a30552 0x1f6404e80770166))) (q (q (w 0x1e9c0cc81a10ffa 0x20ec32284e317f2 0x7745e08687119a 0x24b432e41678b4a) (w 0x355c24085b70e76 0x34642ae855f071e 0x59c32b86030c36 0x23d42d281dd1782)) (q (w 0x5345e041678cf2 0xa1414389830bda 0x45418182ad84f6 0x34643058e010ffa) (w 0x117c0b38347147e 0x205c27c883b0b4a 0x233433c88f51936 0x1420b3c86f0d0e))))))) (q (q (q (q (q (q (w 0x6541c382f700ca 0x10ac219842f0292 0xbd409b8d57120a 0x34642ae855f0052) (w 0x2f040d181151076 0x17b2014c5a503ba 0x2a8c12485cd04f6 0x164a17ace010606)) (q (w 0x1940278dbf0b7a 0x1ff422f8211006a 0x198c3da8592863b 0xd2647a85b70c6e) (w 0x1f6456e894b1945 0x17b46ab82a90ac6 0x1b3c4c5443d8b4a 0x10f4219842f0692))) (q (q (w 0x8ec18e830306a6 0x195c27187a705ea 0xa4301860b0a86 0x169422f81dd1782) (w 0x32c17384f91076 0x205c3fe811501b2 0x19e447a81671936 0xa64378687119a)) (q (w 0x346470082ad1ad1 0xa43268347147e 0x32c3fe81150346 0x205c41d85a502ce) (w 0x233433c88f51936 0x28da014c86f0d0e 0x1ee46bc8a3d0cfe 0xd6c27c86fb0e92)))) (q (q (q (w 0x17940658a6a82cf 0xc143fe810302ce 0x205c01488870636 0x19e446688f51936) (w 0x2b0443781450d0e 0x216a014c45f0282 0x378a014c0291582 0x7c42c0414186ca)) (q (w 0x198c1d78a0b0b6e 0x244c4968a371552 0x13e43a2873b0e06 0x38040ca414586b6) (w 0xab6134816e82cf 0x4ea17ac4390a59 0x2cc218ec30f022a 0x1d2401b4347861e))) (q (q (w 0x2b4c3aa40378daa 0x68c09a807100ca 0x68464b87dc8693 0x145c6ec442f8206) (w 0x10f63a3821a8867 0xd321afc35f0599 0xd3670082490586 0x2aa223ec6db0445)) (q (w 0x23ec5344481925a 0x31c25f84768963 0xb0c5248339018f 0x11de28984a88673) (w 0x2682254c2bd1629 0x45416d44bf8616 0x10362c1840c85b7 0x247a267c6810dd1))))) (q (q (q (q (w 0xc5c68344e3834e 0x16ce343881e8a5b 0x2dd22dec51d1049 0x166406d425184a2) (w 0x17362cc8d6e81b7 0x38122f9c30b1ba9 0x1a242b5461b8cf2 0x188e6f787668ad7)) (q (w 0x291a172cbdd05c9 0xdfc51946279bde 0x19161c0871c86ff 0x26720abc00b02ad) (w 0x173c2e943118622 0x126e1c0849a8ba7 0x402329c4650d99 0x160c1b441019bde))) (q (q (w 0xa7e03c829e86d3 0xe5220ac6790829 0xe043304395839a 0x19860d287c48703) (w 0x106a33dcb770e85 0xc4c56f441b8b32 0x17e0d2805e8cff 0x55a34bc1c11325)) (q (w 0x37c144415787de 0xe065bb83808513 0x18420bac67702e9 0xd945e246b99532) (w 0x1b0e18a89c68d7b 0x2512366c5a51979 0xe0453146cf8356 0x414489892d0d3a)))) (q (q (q (w 0xdcc432870b020e 0x18bc32346d186b6 0x191e51f86550cb2 0xe0c10a8683067d) (w 0xcfe3fa87e305ce 0x1fa232ac3131871 0x389232cc317061a 0x69c5428bd30eba)) (q (w 0x1b641ca41a789b6 0x1c2c1b844db93a2 0x1ba656087fc86e3 0x2782052c5050149) (w 0xb4c44e81c500de 0x1a9c25f82af058a 0x1d141b585f312c2 0x205c64d8a5d11ea))) (q (q (w 0x20ec22f88cd0e7e 0xa41858ac110de 0x1ba471086e9022a 0x154c66c44bf8052) (w 0x154e22f82b10b46 0x17244518aa70ce5 0xa42a980388b47 0x21bc25f888711ce)) (q (w 0x15a431d45539582 0x296433183af03e2 0x251c37d87b9146e 0x13e41ad845f05e6) (w 0xbce56088e70072 0x20ec67b8679084d 0x235c01482f311ea 0x117c65288170aa6)))))) (q (q (q (q (q (w 0x21bc25f8887119a 0x1e3c37442f39582 0x21bc15882f3036e 0x2b0425f888708be) (w 0x27041c28816836f 0x1ff456088f5036e 0xbce5608887119a 0x2e2213c06507b5)) (q (w 0xbcc34385231582 0x38045888e1e85e7 0x1e4c67a895a897f 0xc1c08a81ab19fe) (w 0x15b43908d328aa7 0x1494175841d04ee 0x24b43ac8aa90cc6 0x1d1439d89630e06))) (q (q (w 0xc1408386f108fe 0x23d41ad845f09f2 0x2e2179c2f31582 0x2b0417988cd0d0e) (w 0xb944b2889c85e7 0xb961a288ff132a 0x2e9c20ec6cb1bb9 0x18ac41d86791c06)) (q (w 0x6de56081b705e6 0x18ac55d86bd0fd5 0x18ac20e42f38cf2 0x216c30d8ba70cf2) (w 0x2d1c4b9441d9076 0x15b601a889c8ad3 0xdd22f9c14d0321 0x67c3ef44b18962)))) (q (q (q (w 0x29c46dc85268c37 0x205c06a80cf033e 0x6dc22f82e71382 0x514470463b89f2) (w 0x73c00c847b153a 0x117c0ac85cd0726 0x6dc01482cb10b6 0x13e41ad8865020e)) (q (w 0x153440b414591ae 0x6dc44d88e7028a 0x1ff4014863b110e 0x2b0446688f511ae) (w 0x28dc148843c828b 0x2f441cb85ed03e2 0x1e9c38a84130ba6 0x150c2c288350efa))) (q (q (w 0x2f042d285470aca 0x1dc2c98660887b 0x328c10d87d90522 0x1ee438986db12c6) (w 0x159c1d786630f7e 0x10f447081f71246 0x40c0db80cb08be 0x13e41ad8865020e)) (q (w 0x16940ee88870346 0x20d41d687a6887b 0x15362d281dd0a86 0x7dc10f8aab0da5) (w 0x6421e854d11c2 0x5641a285cd003a 0x219408382cb036e 0x18ec44384f906b6))))) (q (q (q (q (w 0x13e40cf8a5e8033 0x10f400c8816887b 0x51431d888706b6 0x233447a87fd0052) (w 0x2cfa00ccac110b6 0x27742e485cb07e6 0x147c1f941458cee 0x2e9c6488145064a)) (q (w 0x5165ed86770e66 0x288428b84e71715 0x19dc3158e031bba 0x5143f18c91174e) (w 0x1b0c00c802908f2 0x10f600c81458052 0xcd4014454d8ffa 0xc943658df08acf))) (q (q (w 0x2e2c5dd85c91076 0xd1433c8ba7135e 0x164e21e80190052 0x2e2c4b9840f0d59) (w 0x19e441d862b08f2 0x118444a45cd974e 0x1b4c48989d111f2 0x11862c181f7043a)) (q (w 0xc8e191835506e1 0x1dc20e4c1c908c1 0x72434983b300aa 0xa4415187d90646) (w 0x1b2c22685ab0bde 0x238433981f70a7e 0x196c22f82f306da 0x19e441d889b11ce)))) (q (q (q (w 0x173451085cb04da 0x6dc06780d51076 0x221c2c98817033e 0x6401488d70ace) (w 0x7262a6843d10b6 0x139c13e84b30ce5 0x30a42d28e030bd6 0x2bec51085cb10ea)) (q (w 0x20ec23c86790c56 0x12a454f897684db 0xbce41d8307057a 0x722191c0690269) (w 0x64014843d04da 0xa40a288cc8053 0xa652a80198032 0x2e20a2c28d10e5))) (q (q (w 0x1a1c01480190a46 0x10546f940198032 0x1c32014c801036e 0x117c1b986d111d2) (w 0x305205cc35b09f2 0x7261ad85bb17b2 0x50c38686250db9 0xa6427a83750dc2)) (q (w 0x367a0a1c6bb0342 0x11640d28079053e 0xa440a187c104db 0x161c2b281c90172) (w 0x85406584790922 0x13e43fa8df302b2 0x1fe401f87e306b6 0x347c3c082b10032)))))))) (q (q (q (q (q (q (q (w 0x41c3f380d90d26 0x6dc3f48305016e 0x1a0c00c8d1d0706 0xcfa014c7f30052) (w 0x37cc00c8305020e 0x13e43f381b701a2 0xa7e1d98db6807f 0x200401f8d4d0fd1)) (q (w 0x151c0db8df302ea 0xa63f980290032 0xa434281a71be5 0x195400c83e1036e) (w 0x19c1c340298032 0x3124405822b0746 0x1a440838304807f 0x161c112877f11ea))) (q (q (w 0xe444d821511c2 0x26b406c80d111ce 0xa40db87fd0032 0x2eec36585a282eb) (w 0x20ec51f8647135e 0x18a433941a78cf2 0x69c33c85cb06da 0x50c13687d8834f)) (q (w 0x11e446b80b90522 0x364068883b1136 0x69c47a835b0922 0x239c06b88170562) (w 0x1ff400c89ad0196 0x162205cc029036e 0x13e40e480b90a8e 0x1a4c3c081a711ea)))) (q (q (q (w 0x5d42b285771a3e 0xe444d821508be 0xac406c80d111ce 0x35c40b8019135a) (w 0x233401481b70ffa 0x6201cc02910de 0x6dc06b8817034e 0x40c0f140b98052)) (q (w 0x50e46687fd0196 0x1cfc3818cbb110d 0x13e40a184970ea2 0x6422f80b911ea) (w 0x1ff406b8817119a 0xe401481b710de 0x8544a887fc8073 0x2e601c80290032))) (q (q (w 0xe401482150839 0xa43fe41438032 0x37ec0ff823282eb 0x69e649833d1442) (w 0x11ec34e83910701 0x149c4b1892d020e 0x67c3ac875714e2 0x205c06a80cf18e2)) (q (w 0x69c443835b05ca 0x23d427c817500f6 0x2e401f88d70286 0x226c0db80cb08be) (w 0xa446680191076 0x368c40b40398072 0x6dc3fe803901ae 0xfe014886f0052))))) (q (q (q (q (w 0x1ff400c83110071 0x174200cc029007e 0x130a014cdfb13d2 0x2e84421403982aa) (w 0xe3201fc1bf0386 0x2e600780130012 0x50e37a89670a51 0x2b4a0bacac11075)) (q (w 0x74c3d041a788de 0x13ba0dbcda905aa 0xf7c1318649005a 0xe7c50f86110aba) (w 0x2b14016848e8393 0x6fc17f41e38756 0x3e40bb42258382 0x2740ca422b810e))) (q (q (w 0x287a172c50f04db 0x109405943118a86 0x1e9a19fc09d032a 0x9221b8c4cb09ba) (w 0x2d243d343df84fa 0xb3a1f0c6050c5a 0x39c56542b38566 0x107618887f4882b)) (q (w 0xfcc0078013070d 0x6d21d2c3ab074a 0x86a0dac1cd038e 0x1bf44f143ab838e) (w 0x13e41ad8cbb18de 0xe0c15881b4887b 0x9c05641b585ce 0x1ac406e40278056)))) (q (q (q (w 0x107206ec5990d1a 0x361220ec1c5039a 0x264056446188ce 0x119e0838b4e815b) (w 0x134e34384d3131d 0x1b945ce44e78356 0x13d66c588ca89df 0x295a2a6c2b11195)) (q (w 0x159e2d2839f19d2 0x1222234c0d308d1 0x1626265858788da 0x6522c9c4c30f4d) (w 0x26c19f818d1436 0x1a9c5c08d66867f 0xda4420876f0db6 0x7dc1588583039a))) (q (q (w 0x70c3f0883286d3 0x140e2818c808b47 0x3fa2e6c51f18e9 0xfcc1c545d18176) (w 0x174e3b2854c87e7 0x173664585cd0dd5 0x122c09a846f187d 0x27401045ef9ae6)) (q (w 0x44c08683868043 0x13846b985ef091e 0xa8c12445ef81de 0x18a603b83dc8547) (w 0x18ee07a83071c51 0x191e29486690a49 0x191232ac29706f5 0xf624a8497007a)))))) (q (q (q (q (q (w 0x191622784431bb1 0x372330c3070c4d 0xe7c67c4669803a 0x19de0828d948ce7) (w 0xf5a2f7c1a30bdd 0x2643aa4685873e 0x75e12681d68d1b 0x9360de81c3143d)) (q (w 0xf4a356c46d1535 0xc0a358c3dd008a 0x19dc60b46bb824a 0xd541f286e10d32) (w 0x110422680088d7b 0x1b4611483dc8d87 0x37235dc20d0d75 0xda446d40dd816e))) (q (q (w 0x67c53346db91ca 0x1b96493893c8dbb 0x1bae0cf81a10f85 0x67c1bd896b1195) (w 0x217c1ad88468de3 0x35440e982cc8dfb 0x28f44fb82ed020e 0x1c5615887030d4e)) (q (w 0x162c0e689a70b1d 0x1c413c458f8b22 0x16462e28b2c84f3 0x355a38bcbf3070d) (w 0x8ec1f3844d0bae 0xb42d481e88e37 0x2b1c558471d8aba 0x1c8618a8a07033e)))) (q (q (q (w 0x21c4390868910d5 0x18f2390c315100e 0x1a2440847338b36 0x1cfe34488ce8e6b) (w 0x1c0c353832706bd 0x28043d9815b03ea 0xac406689f1158e 0x34f4167415b8c3a)) (q (w 0x232433e88d102b6 0x166439a873f0d12 0x21420adc7210562 0x56e18b815b0d12) (w 0x1c0c35381b50599 0xe7c62b41b58562 0xd6c33e8a80864f 0x1a2443e415b82b6))) (q (q (w 0x9220adc30f02b6 0x63c69c83310552 0x111444782e5013a 0x13c10742e58366) (w 0x32ea198c57d0af6 0xd7e44382b10c96 0xc0a1b7c28b06dd 0x98468c464b809e)) (q (w 0x6445747218abe 0x13343564735917a 0x1d0e1cf85628d5b 0x48e0958123070d) (w 0x1e723a3c0770f91 0x311c03b8071021a 0x16423a6c13d026e 0x183464f45918772))))) (q (q (q (q (w 0xa5614a86de8ebb 0x1b7e1c4838b0941 0x16dc2e1865f0ea9 0x1d9e3328c008ecb) (w 0x23da3b6c4f11801 0x70c2bf47719796 0x1df641683bd037e 0x33741e98cb30e2d)) (q (w 0x34f44654717877a 0x1d8a3c8c2b10eff 0x1e6c4f2879d9706 0x44003800d121a) (w 0x1e723d0cac1107e 0x1e6c41f87a1061e 0x1c008890d1582 0x8f46c6479d801a))) (q (q (w 0x8f612381bd0382 0x1d8c3c681f70f39 0xc5c1878707195a 0x70c00680070022) (w 0x91e5eb88430c2e 0xec05b801d1aa1 0x28c4167821704de 0x1c0c35383731976)) (q (w 0x2e0c3b287bf0e26 0x1c008835b0562 0x20cc30e8827001a 0x7341ad8884842f) (w 0xc3c16d82248ecb 0x3400380110ec6 0x1c1c3c8883e844b 0x4430c87870d06)))) (q (q (q (w 0x1c1a16dc00d000e 0x4416d83170eca 0x2ca216dc00d000e 0xc54170823d0032) (w 0x20b40de800d0382 0xb6c11241c1848e 0x340e0879b1086 0x8f65eb8011000e)) (q (w 0x210c0ba8217107d 0x70c41d857d0b46 0x8f41128833037e 0x3441d81c10f36) (w 0x18420bac011000e 0x6fc2be82178bb2 0x8960e181bd0abe 0x8f615881f71401))) (q (q (w 0x2f5c3b187071086 0x1c0088ae5141a 0x157c2d2883f001a 0x8943c681c3037a) (w 0x7043cd81751062 0x44003800d1076 0x169462a400d8fc6 0x18ac33c8afa82eb)) (q (w 0x70e26c84508383 0xac406880d90001 0x4dc41e831a844b 0xb6e0688d9a848f) (w 0x1bca228c4d10e9d 0x136e15886ed09b6 0x14da3a7c4d5091d 0x45c4e74537898a))))))) (q (q (q (q (q (q (w 0x1e1e1588ca08ecb 0x55e28781ab02ad 0x18c431980290af5 0x1a0464085c30c06) (w 0x18ce079848c8053 0x1e4607080f10ec1 0x1e7608781190ec1 0x303a3d0c0f505bd)) (q (w 0x2b213ac53f04ea 0xee45fa47b580c2 0x1f0e48b8de48f7b 0x1f163af87590d4e) (w 0xb4e352888d05a5 0x26ac48b8ab51195 0x1d6e0d0875a8d4b 0x21ca3e1c9ab0f85))) (q (q (w 0x23d43f5c801121a 0x207e65788d09017 0x123c668803103d9 0xe7c6758c60904b) (w 0x2096412802d03da 0x33aa413c1f7157d 0x1a32419ca57073e 0x6a409a80ab01c6)) (q (w 0x1d6c08187dd00ee 0x26ac48a870d05de 0x217c0fb8a310dda 0xc9c472468d8562) (w 0x95c13182610d1a 0xb2c0e281ed03d2 0x7b630b830f1116 0x11b412bc6c307b9)))) (q (q (q (w 0x9401880f3091a 0x295446841ed83da 0xb2c412432783da 0x1d540ad8d868d1b) (w 0x6ac19386111432 0x131426888f102ae 0x7b4468868d09aa 0x56c21f853882af)) (q (w 0x55c0798025027a 0x131426a88f10a1e 0xc9c0d5868d09a2 0x23d440081ed11a2) (w 0x56e14c83e482af 0x20040ab8a0d11e9 0x206a0abc8b51016 0x1de45f741ed899a))) (q (q (w 0x137c2668008864f 0x1a3629f882e887f 0xa223bcc46f17ed 0x127c0bb42898346) (w 0x66c1bd417782e2 0x1a360e6868c893f 0x18ca280c50119cd 0x178c30846338742)) (q (w 0x20be266848a9017 0xe7c52b86090ac1 0x1d3e077874e906b 0x287419f827b1b75) (w 0xc3c09b433f8132 0x11bc074848a907b 0x150c5598b2c90eb 0x224e03883dc910b))))) (q (q (q (q (w 0x33b2451c0cb1b49 0x1a045b948af80ee 0x13f62d784fc9193 0x23a61f383ef09d5) (w 0x23ee0d087470fcd 0x23fe5cd83b70011 0x323a48fcc3306a1 0x284c24f492381d6)) (q (w 0x110c216849c927b 0x2b04438442d80e2 0x49c09086de8887 0xc07f46df97fe) (w 0x251e1e38c5a927f 0x314a4a4ca2f0a49 0x31c062494b9606 0x31e2268c2e818b))) (q (q (w 0x315a4a8c2c70191 0x45c67349598b4e 0x16a62d48c5692b7 0x325a4aec01f06fd) (w 0x1c461f496b822e 0x172428c8b6492e7 0x2b602e80ac92ef 0x1a121e3c3c70949)) (q (w 0x2cba342c0670776 0x3cc56a497981e6 0x25fe07789cc92f7 0x1b8a1e3c127078d) (w 0x2c49f498f84ee 0x264e26689a4927f 0x2772493c679124d 0x18ac3388d290516)))) (q (q (q (w 0xd6c65149958cf2 0xe840918b88933b 0x217418b87fe8247 0xca412c83de9343) (w 0x1ed622787b487bf 0x52c18180a30319 0x67c53740a38586 0x26a61e08db2934b)) (q (w 0x31324d6c47513e9 0x11d451149af8a86 0xb7c17c869e9363 0xa2c18142f9857a) (w 0x4a145c20b15e6 0x15fc4d9c42b1656 0xb7a4dbc4750a86 0xbde15e832905ee))) (q (q (w 0x157c20583ad0025 0x23f416b840b8ac2 0x11bc30285430672 0x30e23a80c308e6) (w 0x30c17b89b70af9 0x15f2060c5430182 0x183c31a857f1366 0x30e2a182bd0182)) (q (w 0x2ec47e82d90815 0x18d419980c305f2 0x3043078337065a 0x922060c2bd0a86) (w 0x442a1820b189a 0xb646e840c38182 0x2ec14582ff0492 0x30c0608011057a)))))) (q (q (q (q (q (w 0x99c17140c38a86 0xa2a105c1e50abe 0x30c1058249023e 0xaf42a180110182) (w 0x3062a189a88023 0x30e41f81bd02e9 0x6fc10687410711 0x442a1857d0af6)) (q (w 0x1764504889c82eb 0x150c06083870aba 0x150c3a081750022 0x1764504883a8023) (w 0x5d400881bd0abe 0xd0c17140118a86 0x643f840c183ca 0x35c44641758fde))) (q (q (w 0xe942ae420b951a 0x23cc5468816841b 0x22fa145c8b110de 0x24fa17bc8b10032) (w 0x11b42468489099a 0xcb63e187b885f3 0x1a243f984f91202 0x314c304848c866f)) (q (w 0x11642ee807d0046 0x127a19cc3d307b2 0xe7c2d443a58536 0xe241c383d88817) (w 0x9c41fc86c48aff 0x2d6c1bd83750c86 0xfac29043f9970a 0x13443d345a987ce)))) (q (q (q (w 0xa14107460f898a 0x22360a58192850b 0x256a3cec11d0f39 0x1634277495b8a2a) (w 0xe56158839489df 0x1c5a25fc1a5097d 0xf9c3de41bf837e 0x1a362c1868c8b1b)) (q (w 0xa52172c50f05c9 0x89211bcd55046e 0x2d5c1fc42258b32 0x1f0c2cd8ce0852b) (w 0xfe648b838f0c86 0x11ec23f8b5712b9 0x1ef61cd89588e2f 0x25662918df50a69))) (q (q (w 0x17b42be827b0661 0x1a0431885028663 0x25764e28b368a07 0xa238bca830e2d) (w 0x9ec2be40298a22 0x1d8a13dc60314ee 0x180e1c4838b1a6a 0x297a4d9c61f0c7d)) (q (w 0x1a64158825307ca 0x258c23d801f1842 0x149c3ac8107020a 0x26de22f852917f2) (w 0x1ed24dec3a30ac1 0x39c66a47b5811e 0x7841e583309383 0x315c62a85430af6))))) (q (q (q (q (w 0x145c0d185f28663 0x14de28285368797 0x17ce2be85b7194d 0x148c39fc73f0c21) (w 0x27264ef8cec938f 0x273638187131b2d 0xdfa4e3c9c711e5 0x23ca06ac0d507ee)) (q (w 0x2b943ff437f97ae 0x276e44488f3139f 0x24b434e83811579 0x1bb41c983911226) (w 0x13e422f8d67136a 0x6845334381839a 0xe040658c970fb6 0x243443882b1039a))) (q (q (w 0x21940818107020a 0x23cc44f835b0ffe 0xdfc47b84f910ba 0xe064ed89c7119e) (w 0x1e0448a8d790b09 0x1bb4166458586b6 0x1cb468f85850d3b 0x1e0627c845f0562)) (q (w 0x1c2c3c0821906e5 0x1cb468f835b0b0a 0x227c27c845f0562 0x156c43889c7119e) (w 0x23dc42e845f10e2 0x8661c089db06fe 0xdfe479890d0ffd 0xe4c26d42198432)))) (q (q (q (w 0x13e45eb88f68703 0x271c467845f0926 0x1af22adc1f711e6 0x1bec6bc8585982a) (w 0x71c0e5845f0bca 0x23ac44f855b020a 0xf946bc455b8562 0x72c34c81c711d6)) (q (w 0x202c1e941c7913e 0x158c29e8573075e 0x1ddc23d838f0ac2 0x71c37d86ff12c6) (w 0x73446c855b01a2 0x7dc10c88f3038a 0x21c4158857710ba 0xac443641c788be))) (q (q (w 0x87229ec1c710e2 0x28c437986d91ac2 0x227c47580d90d32 0x14f46bc83570ab7) (w 0x15dc42e81f70432 0x71c22f88710562 0x14f406883568a7b 0x23da0e3c871038e)) (q (w 0x7c427c83af171a 0x244c4d184610932 0x34416886ed122a 0x271c467845f020a) (w 0x13e43b843578562 0x23cc4e388cf09e2 0x14f62ee861088c3 0x298c1d7858107a6))))))))) (q (q (q (q (q (q (q (q (w 0xb441c786ed1226 0x23cc158845f136a 0x35622b9c8e308c2 0x2e342c088f70b6e) (w 0x244c4968a63075e 0x1a7423089c7119e 0xba60f882b105d2 0xac417488391205)) (q (w 0xba643888e308c2 0xac42ad886d05d5 0x87c02983d88ab7 0xe3c37980bf0db2) (w 0x156c4da82d10ae6 0x23cc10c835705d2 0x1184158845f0e5a 0x217443881c711c6))) (q (q (w 0x315205fc9c7119e 0x73446c8c5f042e 0x71c47180bf038a 0x23cc4e388cf10e2) (w 0x170c60140bf90ba 0xecc08381b8838f 0x3b41c288188373 0x85e4e388cf0196)) (q (w 0x252a05fc37f017d 0x19c210cc67d0b86 0x2222168c6310a2e 0x2fe47980bf139e) (w 0x233c21e81030a59 0xba605f88f3138e 0x45405f852d11e5 0x1ffc54c82e91112)))) (q (q (q (w 0x8544d0861911e6 0x30f2174c8f3017e 0x23cc05f82151342 0x32c1c28ae286af) (w 0x271c46781030272 0x2fc10a89a10ffe 0x13e403d852711e6 0x117c174835711ee)) (q (w 0x1ffc05f89c7119e 0x6645748b5085d3 0xd5c0cf881886af 0x8544d081990a5a) (w 0x233c47980bf0ffe 0x1ffa174c2e9138e 0x149a1abc0bf00f6 0x85c3ff43858206))) (q (q (w 0x110c1898c3d11ee 0x85e47982e9017e 0x7840ef860717d9 0xc4c4b28d1b1a2a) (w 0x149c081813888c3 0x11843118819033e 0x13e41ab87ff042e 0x110c1898c3d11ee)) (q (w 0x233c47980bf05d2 0x124423c845f138e 0x25e43068af4817f 0x18d42368c68842f) (w 0xeb41248dcf0586 0x102c2a1883f174a 0x4443a942e98f7a 0x147c19f43578236))))) (q (q (q (q (w 0x3c40708af0867f 0x17845bc440b857a 0x14b608d8cf288c3 0x2c8a2adc2bd05fd) (w 0x23ca2b9c11108e6 0x270c43745e1921a 0x181e5eb886e8bcb 0x188e14b859f17cd)) (q (w 0x16d2338c45513b1 0x2faa134c2690822 0xadc65044118782 0xe9e1d3848e856f) (w 0xa8a34ecaf705d9 0x247c43942a38552 0x1af627884430a3a 0x1af44308ae50fcd))) (q (q (w 0xefc03b82448d7b 0x1efc389899c848b 0x1e6c2268be28e5b 0x11cc4b983bf11fe) (w 0x208425184a719ce 0x1af63f386bd022e 0x13961f383ef09c9 0x1dc624488251a81)) (q (w 0x18246758025143d 0xebc081869c8f03 0x11640d783db026a 0x201c4c3899d0f92) (w 0x299438987030e96 0x27e41ad87bf0f76 0x2184439861d09f2 0x32bc4358ae50c0e)))) (q (q (q (w 0x11e43f386bd10d2 0x27e44e146078886 0x1a7623d873b125a 0x1d2e1d786a91385) (w 0x219a37cc19f0df1 0x110c30383d90e96 0x1af44348caf10d6 0x187427c8bae8e97)) (q (w 0x1d2c47d8bd710e6 0x281c2218caf10d6 0x1f9c4b886bd10d2 0x1cb639689f88e97) (w 0x32bc43587470bca 0x25c435e8869140e 0x1a722f2c4430fce 0x1794303886708be))) (q (q (w 0x32bc435874b071e 0x25c435e88690886 0x110e30b8a070fce 0x2f2a2f2c35b19c9) (w 0x1da42ab46078a3a 0x1a762788bca8aaf 0x1bba221c44310dd 0x2df433d46bd811a)) (q (w 0x1c6c22581e88cf7 0x112e548839b0f5a 0x14ba377c0eb0645 0x1d2e0cf8747852a) (w 0x275210bc217106d 0x108c45e47698d0e 0x22f23e4c4070f37 0xc6a3f3c4c709ae)))))) (q (q (q (q (q (w 0x201e09a813700ea 0x1cba200c1130801 0x52412486e7067e 0x260c0ca814b029a) (w 0x23420081a51062 0x27e446d433f811e 0x20c4700814110fe 0x141428786e69017)) (q (w 0x146c28a86e68a0b 0x209620087f49043 0x29c21a4837831e 0x111e223890a814f) (w 0x175414780a90869 0x11405340a991b6 0x1fd42008c96814f 0x3bc3fa428f810e))) (q (q (w 0x174397428f851e 0x6940c6833f0292 0x100404788210a0a 0x254219fc0870fea) (w 0x92439784b901be 0x26c04c81830dce 0x23c0468831013a 0x12e604387f50802)) (q (w 0x20c40a089f111b5 0xcfc40587b9122e 0x6446c808d0972 0xa3c4558505118a) (w 0xcfe04788211172 0x53c163816d1545 0x1b9c124872f0c6a 0x20c404e809b0132)))) (q (q (q (w 0xcfc043808f011a 0x231418280a8829f 0x12c43f88b9088e 0x4940938041009a) (w 0x92408186e70e5e 0x22340ca814d0292 0x694418814f0326 0x22ac043808f011a)) (q (w 0x142025c33f051e 0x29c0598423104a 0x9241b7828304fa 0x29e41881411c02) (w 0x29c12188251485 0x29e41881411c02 0x29c373814d106d 0xcfc043808f034a))) (q (q (w 0x20da053c08d0096 0x694053872f0292 0x130a053c33f010e 0xccc19780c902d6) (w 0x1b9c124872f08ea 0x27404d80990302 0xcfc02580a7030e 0x20c4046808f010e)) (q (w 0x1a9c4e68a308097 0x6d41aa82ec814f 0x124c3a881f30e06 0x2a622f82b11206) (w 0x2a3a093c1a50f69 0x13441d3414f8a32 0xaf41838cfc82d7 0xf66ce803c82db))))) (q (q (q (q (w 0x22ca0c0c0651885 0x1a320c3c8c1017e 0x6d61588d670702 0x287a07cc0f91269) (w 0x9f61cf8a570e3a 0x339a141c3fd0f09 0xeec1e9428f8a26 0xcbe33b8498860b)) (q (w 0x33b2199c3bd17e5 0x14ea19fc39d00e2 0xc021b7c5390966 0x16d21c0c0430082) (w 0x8c1f644478476 0x124e32c861688eb 0x24142af82670559 0x351c0e2832c84cf))) (q (q (w 0x19f42ec888b0abe 0x150c43e8c530b6e 0x2224221887b0c22 0x281a156c6110d12) (w 0x337c30b82ad0596 0xab630886830926 0x26a40c38ae7070d 0xc4061854305d2)) (q (w 0x18442ec855d0abe 0x4a061c54318a6 0x2b943f742e99362 0x1fc43b686de8927) (w 0x20043e187b91a8e 0x7140de80110886 0x15742a1855f0062 0x30c57286110bb2)))) (q (q (q (w 0x150c62985b70fc2 0xc63e285288023 0x461568ac10021 0x18f2061c3a90011) (w 0x32bc3f941bd92ae 0x441568ae50753 0xab616583188023 0xc3c41e884b0279)) (q (w 0x6760ce8bc68973 0x1fca261c609095d 0xc72282c87d15ca 0x110a18ec0770352) (w 0x11544e4453b9586 0x18f665785048bab 0x202232cc1210ec5 0x1b9e073868d934a))) (q (q (w 0x1c76220844d1b99 0x1d8a020c0410cb1 0x1294304847315fe 0x1c745df83330082) (w 0x10643d83bd0a2a 0x2dc438e8227177d 0x185c3048471064e 0xef402084a70942)) (q (w 0xe6443c404190f6 0xebc1dc86a91b9a 0x19ea193c3dd07b6 0x244c49687b11b3a) (w 0x117c23d873b137e 0xa12250c4f90c3a 0x2f4421a82270086 0x185c1cc8dcd0b8a))))))) (q (q (q (q (q (q (w 0xf4c1c784a110f2 0xc9c008887f0aca 0x1045e5888b0e3a 0x186c4a642858c7a) (w 0x262422e846f12e6 0x10d627c8823091a 0x10d401186e70711 0xf343548dcd10f2)) (q (w 0xa141d780450772 0x13e430e8823064e 0x18f40208bcb1116 0x24b401e40458e3a) (w 0x10dc2cb87571226 0x12841d7839117ea 0x220c43c845f0d52 0x160201ec4f910fe))) (q (q (w 0x19c10483db0bba 0x3ec07783c10632 0x3e44e0848b07e2 0x184430b8823099a) (w 0xf4142c68d08da 0x13e402284ab07d6 0x15945e5888b0c3a 0x116020863d0022)) (q (w 0x11427882850c79 0x184433e888b0c3a 0xf3622385ec850b 0x89c21aca75041e) (w 0x17145e883270086 0x16a414285210e3a 0x185c308867d1116 0x18e431e85230022)))) (q (q (q (w 0x89e02280410922 0x445eb858d0a41 0x124438e863d0a46 0x11611380450082) (w 0xfac5eb803d1115 0x10411380450956 0xf631e80110aca 0xf601e8ac11111)) (q (w 0x1fc40e6832d1a8d 0x10618787e50fea 0x1602022c43f18d9 0x10fa113c5c50786) (w 0x3e463c8609075a 0xd4c0948aa481f3 0x2b0c01e4285942a 0x11fc7078496864f))) (q (q (w 0x1fc2196c45f0d52 0x13e419643c395ca 0x1ebc489896d0786 0x1874249863f0f52) (w 0x13c43b3432d830e 0x24b425784a70c12 0x187431f87a90252 0x273c1de803d0c7a)) (q (w 0xcb401e86110d06 0x1844341803d0c7a 0xce2196c3270886 0xef44a3877d0246) (w 0x2b94308863d0922 0x48e01e8617061a 0xcb409183c30079 0x33143c18b928673))))) (q (q (q (q (w 0x34f43ff44478192 0xf457286110d06 0x1824332804088ff 0x48c31e8011091a) (w 0x1ffc23f82d50196 0x1f9420e86110d06 0xcb45728617061a 0x1061938443007a)) (q (w 0x1e5c237811f088d 0xabc35d80410742 0x11fc16a88cb0196 0x1f9420e833706a6) (w 0xc3419c87ff0fea 0x110c196861715ca 0x18f42918011064e 0x463088683007a))) (q (q (w 0xf4020cae51001 0x46308867d0022 0xf6a01eca0d1001 0x2b845f780430bba) (w 0x48e2a1801105ce 0xabe30b83151001 0x230c3808c6b0021 0x3462193c2af0886)) (q (w 0x17640d180c504ce 0xb9c2a188850c22 0x376c23d40c58022 0x1d241d789bf14c6) (w 0x232c3e18bf50dea 0x23bc1c186110bba 0xac417380bf08be 0x31446d81cd0022)))) (q (q (q (w 0x200419380cb028a 0x217c23c88c30032 0x99e1578443007a 0x1d2420d81030691) (w 0x314a196c7c30df6 0x1824196426784ce 0xac405f85650c16 0x73406c80d10022)) (q (w 0x32c0a280c511b6 0x230c00c8801064e 0x110c01e885f08f2 0x10bc05440c5855e) (w 0x2fc4778383136e 0xb9c01e885f0032 0x34406b80cb0022 0xabc221832701b2))) (q (q (w 0xfd46b888011186 0xb9c477838304ce 0x2a606288c30022 0xd40fa85f517dd) (w 0x31405482db0cee 0x217c461845f0706 0x4415882e7007a 0xabc221832701b2)) (q (w 0x26cc3a34035903e 0x12bc08b88008153 0xb9c01e8cad0c12 0xc6201ac0350022) (w 0xb9c43a848b01c6 0x1d6c46840c588de 0x4d464b81ab0fba 0xb344d5870d1432)))))) (q (q (q (q (q (w 0xc6415881cd01c6 0x1442f82e70886 0xc4446d803d055e 0xd445a861702ae) (w 0x2f4447840058022 0x8fc10784cd09be 0xb9c32682af1a62 0x185c01e80c50016)) (q (w 0x4401a88b50c22 0xb0407482e28017 0x1c343ad881e818b 0x1dc46587dd1356) (w 0x236c30b82e70632 0x1401e885f0622 0x2c06284430562 0x4401a88b502ae))) (q (q (w 0x1b40308754800b 0x3161e08bf08017 0x3142bf83a11559 0x1401a88b51086) (w 0x123c07e8318818b 0x1be446841459ae6 0x206c2988157886e 0xee42bf8145087e)) (q (w 0x210c1ee83d90782 0x7d642f87dd0536 0x1104478815703d9 0x1f7414d81ed8a62) (w 0xf041ed839910be 0x3140fa83a10afe 0xb9c3088617007a 0x22d442180050022)))) (q (q (q (w 0x3ec18c4267806a 0x11b440d848b01de 0xa6c22088f102ae 0xf6c1cc885f0fba) (w 0x7d41d0857f0782 0x184430b803d018a 0x210c002801105ce 0x32bc1338035116a)) (q (w 0x182457f838a818b 0x441738489028a 0x10140f641458c2e 0x184442183d1028a) (w 0x1f7414d8035116a 0x217c00280c50016 0x1c4400400b807a 0x3141e983c10eaa))) (q (q (w 0x2002005c00b000a 0x2c1d0875500ca 0x3140028035116a 0x2e19086c4800b) (w 0x4d4377805d0715 0xf61fa8704806b 0xe9a062c5d90abd 0xada0a2c009087e)) (q (w 0x37ec27e415786aa 0x147c1b281411a42 0x168c5e582190a2e 0x7b633e8a2b0aca) (w 0x7d61b9826f0e29 0x440f686950009 0x270426f8d2083db 0x11436f87970a2a))))) (q (q (q (q (w 0x7c43ef83c7044e 0x18741ad8b8314ca 0x1fc42358bd7000a 0x1fbc3f1801103da) (w 0x2682022c3130886 0xc5c10a80451582 0x7c449685f2808b 0x18744f88a010f52)) (q (w 0xc5c02283a884cf 0x7434c40458c2e 0xb3c70683e5020e 0x28f417789a3059a) (w 0xb9c1c187030d4e 0x24ec221426f8562 0xade38f87f0855f 0x1c343dc8b170e29))) (q (q (w 0xb9c1c18ccb0c02 0xd6c30e845f0562 0x15240de8a3085df 0x6f630e82ef0a96) (w 0x1fd4177c54304cd 0x16c0148005037a 0x8542b2871f0ff2 0x19fc22182b1001a)) (q (w 0xa615b80450022 0xa60148a0d0fe5 0x640ba871f116d 0x11423c80290e7e) (w 0x16e01d82248053 0x5d43ff81ed0fe1 0xa40228479141a 0x1c0c02d8cba8053)))) (q (q (q (w 0xd6c5c189f10f66 0xbb402d82ea82eb 0x2f5c002405b8562 0x110c3518175037b) (w 0x11401484911276 0x2b043ff40298022 0xa65068029008b 0x2f5c008835b0009)) (q (w 0x896486844283db 0x110c053c0a71755 0x21440f683a9121a 0x2f5c00280110052) (w 0xadc560873e856f 0x1ca425686ae856f 0xada188c42109de 0x109c21a42b7995e))) (q (q (w 0x171422083b917a2 0xcb608b8b58864f 0x71a19bc46d105d 0x116434a80050cfa) (w 0xadc00881a10f82 0x1a7400241c7801a 0xb9c1c18695136e 0x50219cc011056e)) (q (w 0x19f42e1821904ba 0x2b1c48c8005086e 0xd2600882b7001a 0xd220c2c1851681) (w 0x6943e041c7838e 0x5f410c43498e5a 0x1f7a1b2c2b71796 0xd6c30e834914ca)))))))) (q (q (q (q (q (q (w 0x1fc21a4c365000a 0xd2415b41c7838e 0xd2601480110fca 0xd960088695056d) (w 0xce40d084590f81 0x17ac14886f90ff2 0x170c33e85e9086e 0x71c1b280050b36)) (q (w 0x61219cc2b70fe2 0x1f7c19c87ef01f6 0x10dc14883df0df2 0x17a418c860b0bd6) (w 0x1f842e18bcb0432 0xd94002867d187a 0x151c0e3859b0692 0x44173800d056e))) (q (q (w 0x120c2c7f10052 0x1fd42a187e106ca 0x2b20c2c7f1030a 0x177c05a40ad8352) (w 0xadc62f861100ee 0x141d786a8838f 0xadc03b8bd707b6 0x6140d481c71156)) (q (w 0xe1c07181348433 0x18a403b83a10802 0xd6c05343398352 0xce600683388693) (w 0x6a40568219038e 0x176439041c7830a 0x317c2a18611121a 0x57a10cc2b70052)))) (q (q (q (w 0x1c340c686c1027e 0xa4412d837b0282 0x44c04c805d0166 0x89212dc07f0352) (w 0xce4455845f194a 0x67c563800504b6 0x71c10c804b1026 0x61415b800d0022)) (q (w 0x71e57f8b208097 0xadc62f85430189 0x19ac0cb40c58c22 0x290400281530a2e) (w 0x315c496839b13f2 0x43416682630dda 0xee41c481c503d2 0x71c5f786c9018a))) (q (q (w 0x184448684430562 0x34014801105ce 0xadc62f8543030a 0x3141d18892818b) (w 0x1cb40de40c5830a 0xadc008802910a6 0x12e02580c50faa 0xadc0d089690eb5)) (q (w 0x3160148853086e 0x2e7a0e3c5171795 0x317a062c04b018a 0x12c06282b70a7a) (w 0x31648681848097 0x443f083490009 0x22e42a180c50886 0x12e014804b109e))))) (q (q (q (q (w 0x2b242f884251179 0x19f45e581c70b86 0x29c27a80050522 0xa4427804b056e) (w 0x7b411280110562 0x1c4c0fa40c5830a 0x27e45c180a70f7e 0x15940de82e70706)) (q (w 0x31402582b70022 0x12e0c2822503da 0x4417384c31959 0x6163038004818b) (w 0x10445f981210f2d 0x1f0422c83bd018a 0x1f940f682b71946 0x71e014804b121a))) (q (q (w 0x7cc17881030189 0x197c27d8b7d09de 0x7b400885650c3a 0x24b448a80290fca) (w 0x1c3448b8b5b0e16 0x61415b804b121a 0x61615b804b038e 0x37c450860b04cd)) (q (w 0x2b405883e90306 0x1bbc229808f17fe 0x89c4ad81171bb2 0x7c43f287c7100a) (w 0x12c0068b83014e 0x6840cc8ce50562 0xadc1b9829106ea 0xa40f681850886)))) (q (q (q (w 0x9dc18840b18022 0x240432f8e0d07ea 0x256c49689ab1bb2 0x1f94385870d044e) (w 0x29c05881f110ae 0x2f5c002861d1706 0x15940c284430562 0x4401482e70706)) (q (w 0x214a002c1ed0096 0x110c15880a705de 0x7b40088029121a 0x337c3fa40a7800a) (w 0x4401482e7014e 0x160de80050096 0xb9c18c85430d99 0xa400287ff0c26))) (q (q (w 0x18bc2fd404b8022 0x317c006804b0c5a 0x184c18c8d3b056e 0x1ffc014801105ce) (w 0x1e2a025c543000a 0x16c451d8c5705ae 0xb9c30983190096 0x143ff80290022)) (q (w 0x1fd43ff86830a86 0x72439a404b800a 0x48c21587bd1b9e 0x150c62f8cdf0c22) (w 0xadc014801105ce 0x2b0446c40a7800a 0x1448680a70163 0x1405840a78096)))))) (q (q (q (q (q (w 0x48e236827c8163 0x48c0c1cac1030d 0x140538543121a 0x337c05880290096) (w 0xa400882e70162 0x29e0cf84848097 0xcdc4c483271b9d 0x7b436e881901de)) (q (w 0x185c2a382b705ce 0x110c0e680110562 0x217402587ff0bc2 0x4600280291582) (w 0x1ffc0c381170189 0x2b0400880050052 0x26c1b68192800b 0x3c00483f28023))) (q (q (w 0x12e30e8a648053 0xb1c17440b186b6 0x18746a28cba818b 0x61618984428247) (w 0xa0411d85b518c5 0x11545fa8a730c6e 0x71e26a89c0837b 0x72623981210945)) (q (w 0x7b6158835b14d1 0x11341cd86d11521 0x2d54001883283eb 0x142468973121a) (w 0x31e210ccccf073e 0x145401c422789c2 0x16f4221403988e2 0x2f605e83c884b7)))) (q (q (q (w 0x10ca133c0ef1311 0x21dc22142778a3e 0xade28f826c84fb 0x129a163c3b70659) (w 0x105438342cd8242 0x26cc14a422b8456 0x3ee07d8442852b 0xba62e58cd70cdd)) (q (w 0x23c0568c5113f5 0x68440287c708a6 0x2b608b8199033e 0x2b450a8ae50df9) (w 0x21745eb885f0fca 0x110c48687e4815b 0xc464c4880485df 0x13cc27b824f0015))) (q (q (w 0x25c0b0815d04e2 0x1d6435b837506f6 0x2e3508ad90e1a 0x27fc42382b10aed) (w 0x21244a68d710d26 0x217c002885510ae 0x13cc4d2424f8b2a 0x34c127849b0c3e)) (q (w 0x1442a8857019a 0x1d7464f845d0622 0x93e3f283f50196 0x93c00582671009) (w 0x1f941fa88571092 0x309c01a424f909e 0x51464f89c1006b 0x20143e380ef09be))))) (q (q (q (q (w 0x93c0cc819f0342 0x217440e82ef0fca 0x51605683eb07ce 0xf245fd8c27192d) (w 0x20141f380051a56 0x2b40d087c7033e 0x16545eb885e849f 0x2b4427885d05df)) (q (w 0x110a127c7e5049e 0x194c3a3431181da 0x1ec43a287131092 0x1cec48988f9137e) (w 0x1d64002885508be 0x32c427892912c6 0x3b435184428627 0x1f94189819f100a))) (q (q (w 0x514426824f0196 0x2a2056c85d015a 0x110c0768805033e 0x1d643d888f90d46) (w 0x258c4df87131226 0x117c49487450e76 0x1442a885d1092 0xfec0b040a98196)) (q (w 0x2b643ac86b70a5e 0x20140cf800b0d42 0x2a4426884501de 0x32c42e88571092) (w 0x325428a8dd88017 0x11ac4158cab0236 0xb1c6ec40a9909a 0x2b1c423414592b6)))) (q (w 0x93e402819f050a 0xa3c6ec85190789 0x1c1c08d824f10be 0x110c07880ed01c2) (w 0x2c42780a90d46 0x2e06580ad10ba 0xb42054caa50885 0xed8cfa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287759922768338584462920419164164),(2,2040039),(4,119860593524869),(5,76171513870959205400977448),(6,163),(7,119860593524871),(8,9408839372927153684625),(9,119860593524883),(10,702641815212294172),(12,16979255381),(16,515045625780947561594479673489),(19,7674732831760427630725),(20,981900731069595794),(24,4612122919271846412320),(26,287226234755330090456544869161869847330856),(27,125732122554547016065908743),(28,1126020867820282043),(30,14942785995908504469570),(31,15503483006),(32,139654688333950),(34,16711352444),(37,572025878662856733),(45,93694924242954495960981525),(47,779215654804922503),(64,30528513261074680861827077),(75,193520556818461),(79,837764099563708551),(81,510088727061914898414886371472),(82,136354543165644),(83,3579051200253008257044),(84,1121500773102043188),(86,9298280522168046198824),(88,572025878662799389),(92,124809201172684),(94,69521425946093487897444506),(95,138546787311701),(96,9335083925129450070164),(97,1031444175261311109),(98,1017926779175133331),(99,140752857964720),(106,2150183033198901393649530917068821),(109,1918587496001439842308),(110,3099179117818564100100),(114,9482567807375242477704),(118,140204444442814),(124,127007888482437),(125,117108525670452),(128,57732997103667068974366868),(133,959353042561581201),(145,4686036005152478371862),(147,112710479126663),(160,140200551743650),(161,169881056821280),(162,968386081346232360),(167,1148554259388358860),(171,32439284269078),(173,14905446627756126642193),(177,981888633421389970),(179,67102135271651103980306574),(181,1013427027905249413),(182,959367338091905177),(186,38388006846139204574289941),(187,623988277361513036796581281932),(189,7674638251220450508936),(192,101165808427143),(193,136903560691836),(194,136901614182452),(195,138552828133500),(206,4686035998008269840401),(211,7859114702455671259283),(214,1013431976714698897),(218,31133566480215799031472148),(219,762603104460553606615871422470),(220,257522661627167870578587910151),(221,216060880781411),(222,633902076201855196124281471180),(223,8523364151436378431641),(224,140204712960188),(225,1013431975707672733),(227,123709353599123),(228,14899929235),(234,15237433991083321770006),(235,51177306242103731571514162414583169030),(238,1139540462795194525),(241,1031448574247477381),(244,810742502202318980),(245,1026915284316102788),(246,571987392802848788),(247,1026919682631049348),(250,125907840213161),(252,3579091736499086163988),(254,262462330902642123870004674578),(261,68725181423645),(262,8707894651365021622478),(263,819750800968704134),(264,1035923583082487942),(265,1035927981531652230),(267,4462657530877369218564238037033094),(268,616563358463458137058183422100),(273,10920940892388331790341),(274,16711360564),(275,139102516387973),(277,4462657532085815413824101704319016),(283,262470492148165809932799000625),(284,1769972931565568044),(286,4686036001304187674665),(287,138551150149788),(288,1013411083510292616),(290,64987105338097116107686033),(291,74960116241685743234367636),(292,102266259734690),(294,15369674915),(296,4575283464424686755886),(297,1878069767647412269),(298,229261395861589),(299,119859921879173),(301,1148557007630123060),(302,140753461969069),(307,117111746961561),(308,138554371768461),(310,8191286718314249896081),(311,130870131137938629398536230),(314,108210667240147478122979360),(315,1148540514217558056),(316,959367885968556165),(317,77078282337941328869294242),(318,846777896961876020),(321,490947339595644932),(324,999920074092650643),(325,9298276022417515315250),(326,9371648620261259255829),(327,140202431144086),(330,114859759342591434587389984),(334,1176501089039917271056484411686916),(335,31133049908330788611571716),(337,102266460979345),(342,833265997897203765),(343,16711491636),(345,169328750534676),(347,9408771827179080302737),(349,262473514278206863475046973444),(355,14430101657),(356,101717107875892),(358,122060220711059),(360,140754602909886),(361,562996686222557204),(365,14647097636781151133702),(370,68009715035036669172654216),(372,9445881521099062771887),(375,75261830940022718108860448),(377,77078171616918101954863252),(378,12986944728737727643665),(379,139104865665236),(380,8080633278769633886343),(386,114363102429319),(392,86321931657268),(398,136901479833745),(399,1139542110049312935),(401,5903647236803349586053),(402,9408654724793481052317),(407,983027757560271791546584981508),(408,8781713155606768435381),(409,127008023117957),(410,140200014946457),(411,120410818715796),(415,123708816695429),(419,1121496923267866772),(420,572025875844210729),(422,9187302803108221173913),(423,4685909891720541372436),(424,1720444885033271351),(427,9298127371192272715900),(431,74960116002953724585811990),(433,572008833413857312),(435,136349710737540),(436,3984960646211910934569),(439,1153045214363517088),(440,1139547059999383758),(446,80273342496835),(447,16912916604),(448,855785096552194183),(449,1491011),(450,5571353611107025174560),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(458,886454532439467932373360123908),(459,1468229558850871302),(466,175924612145169),(468,16711352416),(469,89462466222551896017911816),(470,15503999183),(474,1648386740299874350),(481,136903560454230),(484,1035945575865442438),(485,9408825870374407446678),(486,76171108312835801694470319),(495,105016045478050),(496,1139548711078764750),(497,136349710696585),(498,1819512527802261548),(500,923326993851793540),(502,932334193106534532),(504,986377388634980484),(508,1878126947084050485),(513,13758939272),(517,60150848751905175040630933),(518,13134545706772720951337),(524,74961812923264520769839124),(527,55617266207344130883035289),(531,114362498097287),(534,7637834838364650610821),(542,4685909891718528278550),(543,995412629462950021),(545,1474612),(549,76775276079250882472345753),(552,1153045213960839328),(560,1040455773166641329),(561,886396201694690895436865437737),(563,11437373169107428777991),(564,11363649242107862032389),(570,7637681711578803675270),(571,1148538315932745878),(574,15975348768584748933125),(576,1860056471401119795),(589,262474421489161483201370275844),(590,7674552683927042113669),(591,175925081907217),(596,1031424932129742981),(599,127008023134358),(600,4685896367175616430100),(604,616549454119193415013868118056),(605,5111711970865893116038532394287244),(607,67102135271651103778979985),(608,140203706269883),(612,1117016417478754461),(615,1148541614467260561),(617,139103322153120),(621,93393320049403090404974596),(625,1013428127954239645),(626,1135030266232471759),(627,139103322153113),(628,1135030266232471708),(631,4095636594410358423596),(640,123709756727446),(641,140203236532443),(642,136904230830134),(659,3579091736498884837398),(662,968375085693083783),(665,140752589668572),(667,1153045214363558048),(669,16711606324),(672,9408839379524223475862),(674,15436906723),(678,1387164214258737193),(679,1117016417277452492),(681,1117016414928412825),(683,14056905430107952029764),(685,828762948898177174),(691,139103590588564),(692,9445881522749269713084),(693,140204444491933),(694,136349240819719),(695,7674638256168252850309),(696,7748456756011550802067),(697,1148541614467260563),(698,108202919607636518030991401),(699,3800421137435417001991),(700,1121489226686472340),(706,421967749342211455522458759613479662010372),(707,120960977641668),(708,139102919499972),(711,4612167960768899620905),(712,15504023759),(713,619044981234851520566003335322),(714,572025878663061536),(716,67),(720,32947139744644019507281964),(729,139103590686896),(735,1648378493358686254),(736,17114521735),(742,1153061706232332450),(744,6641530511650326749316),(745,3800484176835083935785),(746,1153045213020946568),(747,1144045712428351662),(754,1441221706256932893),(755,1139547060267884750),(759,1139527814586015897),(769,64985740238497216365363254),(775,1117016417478811854),(778,140754199945369),(781,85772108308513),(785,563005481778749472),(787,828762948898046100),(788,114362363879569),(793,117112082473093),(797,959367338091888793),(800,37783433336941040000933929),(802,981899629007347752),(803,12988021090698943643724),(805,7342659925882862485639),(810,175924880678944),(816,824258247879999636),(819,53332622573600),(820,3099219652963989602310),(824,17114603673),(825,1031441426616230041),(827,14647106643980540108804),(834,8449568166842706763911),(837,4686035998007800537110),(839,8191210140627708854419),(840,1769950938648330244),(841,1787965337157812228),(842,572025878663061559),(843,9408839381174900383916),(844,1823994134176776196),(845,3318039),(847,7748447747163028619411),(848,229256563433492),(849,68725181423636),(850,1878069770868662313),(851,3547445),(852,4686035998007800537158),(854,140202431127709),(856,13960249479),(857,3173137230899041058820),(858,707149264204210309),(859,3514653),(860,16711139452),(862,7674624745370176069774),(863,3318043),(865,14631444613),(866,262470492037476332793191841836),(867,3547421),(869,140204377366732),(871,140752589545625),(875,3449129),(876,3481897),(877,628943061603883831368224251945),(878,3578947602616963858461),(879,1040453574143000708),(880,1783483730447679532),(881,1819512527466643500),(882,9445881522749135560887),(884,2072728),(885,85771571437601),(888,30528955852337957577236509),(891,421967749342159458715783104809592705564676),(897,3547447),(898,14942340130748496445506),(899,756685010740740136),(900,1878068121400131634),(905,3547457),(907,567654133250253927688188317675075574317134),(908,1153045214430208153),(909,1144040762948034725),(913,80273342496875),(915,77379554427031419408851096),(917,14610298737421724516418),(918,38388006895679899986894865),(919,1026900988382969956),(920,954843394345042004),(921,208923115102330),(924,6789122481387425939589),(926,3726634162789711945748),(927,138555176222816),(928,125909249466501),(929,129757741752484),(933,7708187255893969360900892949757981),(934,828750302635261968),(935,1013427027301343385),(937,1134987379439861884),(938,1143994578694602878),(941,175928370339857),(942,117111747141780),(944,963850593599782998),(945,819735405523927094),(946,123709488152729),(948,1139541562978214096),(949,3481957),(952,8449599694788139319464),(954,3449191),(955,3481959),(956,117111143178387),(959,4686036000204541804585),(960,69218862436280206116585609),(961,117110270566547),(963,279253417023766550),(966,1035908187637710950),(967,139103322210457),(968,7896021699202881994838),(969,828750302635278469),(970,15237573608719084118071),(971,83572682702980),(972,1008886589873487968),(973,8043744301370278731862),(974,824242854582845526),(975,127008693756039),(976,7859159753297432559769),(977,125908377272456),(978,125909182619784),(979,136354073264332),(981,1031445275242373253),(982,125909182128261),(987,1116993323170717828),(990,15504023757),(993,229256563433508),(996,8744738593318865789014),(998,38388006882169101574660118),(1011,9335065932723589333078),(1013,139654687866932),(1014,1153052361860325581),(1021,186922815889476),(1025,127008761045158),(1027,614073272251889608575939674257),(1039,139654687866976),(1043,11437445226701668032534),(1044,77075810226508334890238102),(1049,8449568151446926557316),(1050,125908376912020),(1056,13134568225872583925796),(1068,623989487689469876103349305497),(1073,7563957791726800871560),(1095,936844940499099784),(1096,1153051260939264175),(1098,13208364209366676987945),(1099,125908377272518),(1100,671106171855872082),(1102,136349240836228),(1105,1387190605624811561),(1106,118209647976595),(1111,123708212715665),(1124,1148544913673683120),(1130,140753462198417),(1135,169328750534692),(1140,1135030266232430748),(1142,1396149973305188390),(1148,12618036870511105556559),(1150,855785096552554646),(1151,981902929958592674),(1152,1720444885033271358),(1153,1540282755446382614),(1155,1878069770868924493),(1156,38386973864499874327953428),(1159,3416421),(1160,140202162667727),(1162,3383607),(1163,3416445),(1164,563009333559427104),(1165,4686036004055785652256),(1166,130857387319462),(1168,1540282755446104086),(1169,720662262310944901),(1170,138003474981012),(1171,140204712829133),(1172,186922815889428),(1173,140202162667673),(1174,3383679),(1175,114362363740231),(1176,84122774044758),(1177,123709488226454),(1178,117112082432133),(1179,117112082702469),(1180,1067469668241670228),(1182,563009330270674961),(1183,810733705035423879),(1184,2892061),(1185,990909030104211609),(1186,140752589545632),(1188,563017030140936272),(1190,3579091736498885148704),(1191,4686036005155297280032),(1193,9445881510652762488994),(1194,17114833145),(1196,8302034753246813429788),(1197,14698602649),(1198,9445881505702342918306),(1199,1148519072331514006),(1200,1148519072331612310),(1201,3416405),(1203,3514721),(1205,118207768854673),(1206,3449173),(1207,123709354033357),(1208,101715093651496),(1209,950348592085876873),(1210,14899929223),(1211,140204712845519),(1213,990909026278645893),(1214,15101116552),(1215,8301994186211859808392),(1216,2629943),(1218,2287634982310930284564),(1220,117111746961556),(1221,8191061518541202309262),(1222,1860020734655873062),(1223,14905469169393964777511),(1224,1116976830227316788),(1225,8080633258976881049740),(1226,1148557008100360354),(1227,959370087072440467),(1228,563017027187785764),(1229,968383332164452484),(1230,11806488217656794357777),(1231,1724930340168548422),(1232,1135044007711178792),(1233,1396163716931960851),(1234,563017030140936221),(1235,196271215165548),(1237,3416373),(1238,1017935026518900883),(1239,127008962420909),(1244,1153045214095081632),(1245,1607831801718931476),(1246,125909249327237),(1247,3514709),(1248,120960574529683),(1250,1148522920622260386),(1253,1031448024155627655),(1256,3383655),(1257,4686035998008270110752),(1259,950360688727212182),(1260,140202833739929),(1268,9445804942310728138925),(1269,279253417023815712),(1270,20737663098),(1271,563017027187671060),(1272,25502408829),(1277,720660063086346385),(1278,1157563659545469103),(1280,572025875844186150),(1281,2287643989510319243286),(1282,1121512867863625780),(1283,136901613240372),(1285,1396185707164614694),(1286,16711491737),(1287,8449437548707872874653),(1288,571987392601571360),(1290,69827377479712),(1295,125909249728676),(1296,1139514621721690274),(1298,27985420410),(1299,13758922888),(1300,14295867528),(1301,140754199847065),(1304,169328482099236),(1306,828762948898160788),(1307,12618144956902162448454),(1310,1396149973036736550),(1318,3121495),(1321,122060220833942),(1323,125908377288852),(1324,1396185707164639270),(1325,107598235323386772274356229),(1327,53332622688288),(1330,563017030140674077),(1331,279252317310844960),(1332,279252317310812180),(1333,828748653367836820),(1334,22885146732),(1335,563017030140936224),(1338,833265998501306502),(1339,1148555905367113890),(1341,14698602646),(1342,572025877857714244),(1343,1711554783766814740),(1347,846777897297813668),(1349,572025877857714196),(1352,15369609380),(1353,851279847053607069),(1354,1819524075560099884),(1355,229256563695684),(1359,828761849185280148),(1360,1121499673590669476),(1364,1720444882952634419),(1371,140203706245310),(1372,229256563695636),(1376,2072825),(1379,69827377422368),(1382,1878069769794920477),(1383,9371909852130196578344),(1384,1126024165952250003),(1388,235303877386260),(1389,436893148481191968),(1391,16711950520),(1394,16711606425),(1396,828750302903738501),(1398,136904298651829),(1400,60150848751903525773131908),(1406,186926976639058),(1408,959382182505652377),(1410,1022420481855627428),(1411,1540340480276619346),(1412,1022418282630906004),(1413,1013430327111630998),(1414,1148541614467629206),(1415,62870636617056572025143429),(1417,9150521906049991196817),(1419,1720550988039798831),(1420,828762948898250902),(1425,1148541614467727510),(1426,77075810226509984157679766),(1427,6494006103054195196039),(1428,815235655193903188),(1429,15369781453),(1433,1720444885033402430),(1434,1026918033095172228),(1435,9445881505702812680354),(1438,990909030104211613),(1441,108202698242201285109932073),(1442,1139527817807437981),(1444,139102516822221),(1445,1117010918779699332),(1446,1139547059596730551),(1450,1035945575193837702),(1453,25502392379),(1455,990910129817165981),(1457,7932928713543084351635),(1460,1148547662855405744),(1463,1396220891536703526),(1469,108864805675144),(1471,108312969494662),(1475,1148555359436914878),(1478,140203236311206),(1479,968378385771675814),(1480,1783469987894755344),(1481,76170591758968490734878868),(1483,125908511531215),(1484,932341890627543180),(1489,1819512527466668073),(1491,140204712566957),(1492,572024229194088480),(1494,69827377422384),(1496,1148548762098712766),(1497,118211594346631),(1498,1148554258851471495),(1503,127008023117960),(1504,16644784337),(1505,1153060608197230779),(1507,572025878663118880),(1510,9445881514501657575622),(1511,130857387548838),(1512,15503843494),(1514,120960709206164),(1515,2089209),(1519,571987392802979862),(1520,118211795656837),(1521,114362967720069),(1522,13758505093),(1524,14430126287),(1528,13288743047),(1529,13960265861),(1532,3579091735399373209620),(1537,9445881514500113580177),(1538,936844940499099788),(1540,64382089111547529435299997),(1541,572025876313931808),(1542,13959757895),(1546,1396172513025081391),(1549,140202431144134),(1550,140203236540614),(1552,215421516141055859897210675204),(1553,1157563659545428159),(1554,828761847977156741),(1555,756688860172288040),(1558,125907840303268),(1560,999917328870596761),(1562,69827377741886),(1563,563003286044172320),(1564,16980582584),(1565,7932991765588678590617),(1566,17114800312),(1568,6198795142532256833576),(1570,101165338599559),(1571,828750302635262087),(1573,62870636653085369849487496),(1574,125909249466541),(1580,6457112614906776092808),(1584,125908847075538),(1587,140752589668512),(1589,169328482099220),(1590,120960574963845),(1596,120960574529669),(1598,140203236540623),(1600,1153061709118496990),(1601,140202162692249),(1602,1387155418031472669),(1603,8449626707038980866180),(1605,140754602811582),(1606,9335178530960543547549),(1610,118211594543254),(1611,84122707067025),(1613,4685909891720541544477),(1616,279253416822439958),(1618,382851051994652701),(1619,1720444884832075831),(1623,2040033),(1624,139103590695076),(1627,1720497661725876279),(1628,1396185707164614678),(1629,1396185707164639254),(1631,139102651064525),(1632,13893140616),(1633,1035927981732978822),(1634,120410818699412),(1635,14430101639),(1636,127006747459719),(1638,15101255815),(1639,125908376821907),(1641,968373436022988947),(1646,127008022667411),(1650,175928370511901),(1651,122060489285782),(1653,8449559153044570308740),(1654,15101100168),(1658,828762947488784519),(1663,1013411083510292628),(1664,7932928714642126086279),(1666,1026937276561793160),(1668,122060220211335),(1670,959381083127947397),(1671,9408654726442077364369),(1672,136348636086288),(1675,1076486769141743812),(1679,15089819494550180372486),(1681,959366236768223379),(1685,707149264069992583),(1686,6789122479188201341073),(1692,8301827550826086908040),(1694,20737679485),(1695,125908511531156),(1697,1157562007659970644),(1703,1116979029519540358),(1713,1022632168259496368033604354070),(1714,122060220588179),(1715,11363649242107862130708),(1717,824258249356419222),(1720,119687567288493311217205314),(1721,120960574496901),(1722,7932928714643804045465),(1723,828750302635253896),(1725,3800484172986658979881),(1726,7859141725702904152197),(1728,122060220711065),(1736,114362498097297),(1745,139103321694361),(1746,1387164214124421140),(1749,14905446623357811671084),(1752,824258248752439446),(1754,1387137825308483604),(1758,139103590449316),(1760,208915598770227),(1772,981897982156013608),(1778,1711537191580508196),(1785,810733705034899477),(1787,88520953921552),(1788,8301845569623112196117),(1791,1031427681043259561),(1792,105015642783906),(1797,815235105438089244),(1799,3136266277794537988117),(1809,2150145887743171664255145149112326),(1816,15101001880),(1821,9408960995957226791065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f92005c00b0fc9 0x6a41914145828a 0x5160568144849f 0x10a41ed80650fc9) (w 0xb042214285884a 0x1e0c34a88468583 0xa143838bd710be 0x514427885d17e6)) (q (w 0x1094214852309d6 0xa1605684b31bb2 0x4f2189cc371299 0x1f944b88c47042e) (w 0x85e221881d0332 0x213a18cc61f14dd 0x9c01a42ef85de 0x67c0d088050f8e))) (q (q (w 0x10943f282ef0332 0x11b42378dd90862 0x2074142848f0916 0x51400580ad10ba) (w 0x684187874c804f 0x217c34a8595108e 0x20143f281a304ee 0x4543f240358416)) (q (w 0x1a5442383090c4e 0xd4221827710be 0x2b442e8027109a 0x9e0a2884f0016) (w 0x25ec01584bb0155 0x123c11582cb0e0e 0x34ac0cc82170512 0x1f940cf8805004e)))) (q (q (q (w 0xd600581a10f8e 0x9644c58c410155 0x12720b4c08d02d2 0x52438382178c8a) (w 0xfbc046816902de 0xd40cf88051a56 0x1f940058027013a 0xd60d087c70332)) (q (w 0x50415b8217184d 0x207434a885f006a 0x213c423809d07de 0x67c402885d028a) (w 0x6643f2800b0972 0x1c1a01ac1a10f8e 0x1f940cf88051a56 0xa2410b81a10f8e))) (q (q (w 0xfbc04e803509ca 0x201400580270a46 0x1f940d087c7033e 0x64c1ef80aa806b) (w 0x1a54076885e82d3 0xd3412488470652 0x177416840ed903a 0x305414e41938cea)) (q (w 0xdac1b988470aee 0x2b3c2fc819306a6 0x1ec42928b5b0c7e 0x26fc38686fb0eb2) (w 0xe3c21b87fb152e 0x97c12c8033016a 0x1a8c06880ed0496 0x5a404d8a930886))))) (q (q (q (q (w 0x21c0b8816f096a 0x215440e801700d2 0x20140a687c7000a 0x1f9200bc84f08be) (w 0x5c6138077026a 0x6843e38199109a 0xcdc0cf8dd90fca 0x67c40280351bb2)) (q (w 0x51400580ad10ba 0x10ec48c400b804e 0x19f464540178b3a 0x51400582ee804f) (w 0x17e4534400b90ba 0x5aa01aca65033e 0xdac16840ad81e6 0x1d143d98a7e81db))) (q (q (w 0x5143638160828b 0x5a61a08442829b 0x110a0b5c1d90885 0xb74221416f862a) (w 0x76617084428327 0x110a10bc8fd0885 0xc24221422b85be 0x3d607a84428497)) (q (w 0x3fa12cc2e30885 0x3dc22140ff8596 0x386070844281ef 0x110a074c0e90885) (w 0x3f422140f181e2 0x97e16c844281fb 0x110a0efc1df0885 0xaf42214277860e)))) (q (q (q (w 0xa2615f8442850b 0x110a14ec33b0885 0x78422142bd867a 0x7960f2844283c3) (w 0xc6a0f3c1e70885 0xb2c0f442bf8596 0x7be16581ee83d3 0xd2a11fc2cb047d)) (q (w 0xb5c22142d18596 0xb661a2844285af 0x110a16ec3430885 0x2a1c22142df9286) (w 0xb8e550844285c3 0x110a177c6270885 0xcd422143079526 0xc5658084428613))) (q (q (w 0x110a18dca9f0885 0x2c9422143239442 0xca658c8442864f 0x110a196cb050885) (w 0x2d1422143359612 0xcee45284428673 0x110a19ecba70885 0xc7c2214341926e)) (q (w 0xd0e6048442863f 0x110a1a2cc250885 0x283c221434b96be 0xd966698442869b) (w 0x110a1b6c6150885 0x1a7c22143a79652 0xf1e6918442878b 0x110a1e8c2cb19d5)))))) (q (q (q (q (q (w 0x28d422143eb97c2 0xfce687844287df 0x110a1fdcb630885 0x12a422144019ad6) (w 0x10566d884428823 0x37ca20dc6970885 0x382c221441d8596 0xc9619284428843)) (q (w 0x110a080c1010885 0x107c22144259bfe 0x10a62a98442883f 0x110a179c2f30885) (w 0xb2c643442f8e82 0x10ce57684428863 0x91a21ac2cb0ba1 0x1e8422142478596))) (q (q (w 0x5de1658176888f 0x110a23fc7790885 0xb2c1454485932e 0x124e31d84428517) (w 0x110a24ecc4d0885 0xb2c6fc40c18182 0xbe616582f88943 0x112a254c2cb127d)) (q (w 0xcc4221444b8596 0x12b62ad84428663 0x1e0225cc2cb0ee1 0x102c22144bb8596) (w 0x5b60b684428817 0x110a1bfc37f0885 0x198422144c38f22 0x13d6165880689cb)))) (q (q (q (w 0x110a165c2cb1065 0x2cf422144fb935e 0x13f622980b48887 0x146645880051159) (w 0x4dc09d80650985 0x14862a189bc8987 0x149628c80191175 0x96229ec70d093d)) (q (w 0x319a144c289053a 0x14746c0429d8a12 0x152e23589108a93 0x26922a9c277042d) (w 0x11ac4b7455b8bee 0x294c63684348abf 0x32bc44e457f88d6 0x24cc585800e8b1b))) (q (q (w 0x14040094597877e 0x2ee2af80bb1266 0x15fc66683eb0b19 0x165a05dc0bb0a16) (w 0x3424483870236 0x157c2358d7301c6 0x2ec22a84e28abf 0x2ee235848b0abe)) (q (w 0x131400981211265 0x11d2090c0bb09a2 0x11d624383d51a12 0x11ac23a893507d9) (w 0x2ec666883b076e 0x141c65784550242 0x2ee05d8caf0c1e 0x274417585fd1685))))) (q (q (q (q (w 0x18c4289866c8243 0x2fe00c80be85d7 0x4d223ac68906d9 0x862243c0650236) (w 0x67c40780ef0af2 0x392262c82d0332 0x28ac339831700f6 0x28440f881f7109e)) (q (w 0x39626280051176 0xac40728bd71185 0xeec44b40e5914e 0x1d84207800f0882) (w 0x182423681e70aba 0x11fc52b8835091e 0x1fc2207c8a7073e 0x103e453840f01ea))) (q (q (w 0x31ac262c3c310f5 0x166c32187b30d4e 0x182424486491182 0xe7c2b18611143e) (w 0x10143cd44d1914e 0x2d541ee83d905f2 0x185c0028a0d0452 0x39429888b689c7)) (q (w 0xf0c098887b07ba 0xe7c30b86110fe2 0x1f242ae43c3914e 0x8a430483dd07b2) (w 0xf0c25c85870912 0xe7c30b80cb09a2 0x8643f843c3914e 0xf0c41a848f09c6)))) (q (q (q (w 0x103c453839f105a 0x230411e84c48433 0x22ec5eb86831186 0x22fc4278611000a) (w 0x87c00d840c8787 0x87e65788be8037 0x230a0bac1750d45 0x283445f440f987a)) (q (w 0xa6c0cc86668973 0x12e442781a90fa2 0x302a262c21f116e 0x6641e1821706a6) (w 0x213c0d487d10536 0x45445f830f0972 0x85c71d88c2842f 0x131427888bf061e))) (q (q (w 0x664563840e842f 0x103e10b887b117e 0x153456680e51171 0x1c344d5840f02de) (w 0x22fc10b887b093e 0x68c407821f116e 0x213c0d487d10536 0x255446140e58972)) (q (w 0x22ec0fb82b11422 0xc3c0b7887b000a 0x12e44278199117e 0x230461c80e51182) (w 0xe52072c8bf01ca 0xac46b3840d003e 0x87e25c83c2842f 0x274451e835508c5))))))) (q (q (q (q (q (q (w 0x15342cf86ed122a 0x2a5a1b4c1f706d2 0xd14498439587f2 0x87c0b780e50986) (w 0xb040d340e5917e 0x87e13480b4834f 0x1e8a1e1c0ef14ad 0xfe6667824d12e6)) (q (w 0xa2207c40509d5 0x15741ec84070846 0x25cc2368609073e 0xfe61fc8ccf049a) (w 0xf741e980650711 0xf6403d8430880f 0x333c1268389071a 0xfe4319839f062a))) (q (q (w 0x185c09780bc8847 0x12dc2598cc914ae 0x101c2208405001e 0x31841268ccf0c66) (w 0x1941ec83bf07f2 0xd4c01a40bd873e 0x205c46680cb032e 0x13402480bd11e6)) (q (w 0xf6425984b70996 0xc542118065001e 0x31842028a570786 0x18cc203844108aa) (w 0x9341cf8ccf07f2 0x2e42d2820c817b 0x13e40ce40b989d6 0x23d447988170fb2)))) (q (q (q (w 0x176c2f1866d0c22 0x185c3fe412f88b2 0x2f409787430452 0x11e410c88be825f) (w 0x83409787f2841b 0x10d42538455017a 0x12d452b802300fa 0x2e423684b30996)) (q (w 0x101422a84590882 0x2f41cf83d907a6 0x32fc2c480b8825f 0x295a106cb97073e) (w 0xe7c03980230976 0x178c30887fc8433 0x8c01683dd0ac6 0xb669f80bd073e))) (q (q (w 0x2f401684350945 0x7a2016c46b1a7e 0x2f5c30b871b03ea 0xf7401287fd1522) (w 0x12cc275840f1522 0x2ec1de820d005a 0xb609780bd073e 0x17a20fac0bd0ff9)) (q (w 0x32bc47485a50d06 0x2d541e483cf0856 0x4bc01681f5000a 0x1e94275402d873e) (w 0xb2c30480671656 0x12a417c8a570ace 0x2f41cf802d0006 0x11bc0f180fe805b))))) (q (q (q (q (w 0xb4244848f0c12 0x3a016c0bd073e 0xe2c59580671982 0x2704304846d07a2) (w 0xe7c12684890f56 0x11043424067805a 0x11bc01483d10716 0xc12097c39f049a)) (q (w 0x22720f1c00f0882 0x178c03e82290c32 0xf4c50f855d08b2 0x39c1c4838d07b2) (w 0x2f4126812f14ae 0x19c26f84cd03c6 0x95a03ec39f005a 0x19c266807d0432))) (q (q (w 0xfb2016c39f005a 0x182401481e3085e 0x3ec4c48a57066e 0xe7c016847f049a) (w 0x122422a80b88053 0xfa41f6838b07a6 0xb423f824d0712 0x1ac2014c029073e)) (q (w 0xd02033c1e3089a 0xa203ec42f0c12 0xb403e839f00ce 0x178c12f85628053) (w 0x2f43fe86110c2e 0xfc4358846d14ae 0x11fc126807d0052 0xe92014c39f005a)))) (q (q (q (w 0x134325402d8e26 0x19e28f8bb0809b 0x1f632688910645 0x2e6205cc1e504b1) (w 0x216a073c3f3010e 0x2b04005412f995e 0x2e097885110b6 0x4be343850b0a65)) (q (w 0x2fa028c0a100a1 0x105c14a41e38d2a 0x258c48b871683eb 0x1f0a106c0bf08be) (w 0x245c3218a970aaa 0x17dc4f68c848433 0x2b644df84830bfe 0x9361de87648453))) (q (q (w 0x1fba12bc4d305ed 0x139c17b4295883a 0xbe6212800a8597 0x30e00480c31859) (w 0x22fa114c0d70451 0x1a1c36743059582 0xc543f3878e862b 0x9b60d4826c862b)) (q (w 0x2a11ac2350015 0xb040ec41e183c2 0xfec44e434181c2 0x474200439f8a5a) (w 0x44408d889c8787 0xf4604c889c879f 0x223c1f98c4b0649 0x18e031800a87a7)))))) (q (q (q (q (q (w 0x2a1fcc0bd10fd 0x9dc19342318462 0x7406e4327823a 0x37600287fc803b) (w 0x563cc819f0029 0x33d2203c61b0fe5 0x1e9a207c2770332 0xfa41f683f10866)) (q (w 0x33fc00680f101c2 0x2042207c277081e 0x107c37587d30336 0x4cc03480250802) (w 0x3413b819901e2 0x1392200c115081e 0x9dc69644178622 0x105c408819b0fa6))) (q (q (w 0x10762078199022a 0x38400acc450029 0x20440cd87d3083a 0x4542078277082e) (w 0x5437544178802 0x103c13b831101c2 0x45420b84e50802 0x10060d087f2802b)) (q (w 0x17c5938b3505c5 0x1084183834d011a 0xbfc1948e0101ee 0x343fe80a905de) (w 0x1f040ac8199050a 0xbea02fc0150802 0x3804183802518b2 0xc6c11581d9010e)))) (q (q (q (w 0xa1400684210f2e 0x17c092811f02b2 0x540cc84010f82 0x9400a8e30804b) (w 0x1ff456f8406804b 0x1ff2012c015004a 0x56012824b002a 0x15a2012c4550ed1)) (q (w 0x2b0444e405f8c56 0x2a6157800a810f 0x1d4a07bc00d070d 0x18d401c4087810e) (w 0x8ae20087c08073 0x15c2157c6a9017d 0x9dc20542e3823e 0xca62c585a0860f))) (q (q (w 0x26420dcc1fb0371 0xd84051434d95fa 0xd862ca80be8147 0x39a1c3c61d162d) (w 0x193c03e4007800e 0x39e18b800a80fb 0xa9400543178c32 0xa9e153800a854b)) (q (w 0x2a0edc1db0015 0xc34005416b82d6 0xaae155800a861b 0x2a150c2a10015) (w 0x1e4005407580ea 0x1ee03d800a80f3 0x2a037c06f0015 0x77c005406b80d6))))) (q (q (q (q (w 0xc2e185800a83bf 0x2a164c2c90015 0x80400541ff83fe 0x80e101800a8403) (w 0x2a104c2090015 0x1cc0054207840e 0x816102800a80e7 0x2a0c2c1850015)) (q (w 0x8cc005422d845a 0x2e117800a8467 0x842107c215041d 0x8540f54211842a) (w 0x7a610a81e883d7 0xafa117c2150559 0x7842b04215842a 0x158413181e8855b))) (q (q (w 0x39c30b42638aba 0xf6603d83d8857f 0x111a03cc07916f5 0x2b7a200c28504ee) (w 0xe241ec440b81ce 0x1cba1ecc00d01ee 0x5bc3b1826306d2 0xe3407b8087061e)) (q (w 0xf6444e80050f1a 0x24a446f8e2286d3 0x25b41c3845f006e 0x1ee43b086410d4e) (w 0x14fc3d987af0e1a 0x1a9430181cd0b06 0x98c11e872f13e2 0xf641c6872306fa)))) (q (q (q (w 0x1e3433e87550c3a 0xe2c1f488590e62 0x341f8863901ee 0xda430c8689000a) (w 0x22741128087113a 0xfc1c4857a810f 0xfe3aa838d0b86 0x9e207bc0870f2d)) (q (w 0x8ca131c30b022a 0xc2c6ba436980f6 0xa9403580b486fb 0x81407b406b8112) (w 0xe2615584fc870f 0xe2e15382a10491 0x353c1df82051875 0xc2c03d811d0272))) (q (q (w 0x1a9c3d88de4871b 0xf6a1ecc745137e 0x369415d43e980f6 0x46407b42bb9b6a) (w 0x3da1f8cd770276 0x37c07b440f80c6 0x47409d81371a02 0x107621f8c78882f)) (q (w 0x108e089810d01ed 0x19d2171c47305c5 0x2d0c2db85fd16de 0x7dc48a89d10aea) (w 0xf041048580884b 0xfc08680c88413 0x18245c98633198a 0x82432d857d123a)))))))) (q (q (q (q (q (q (q (w 0x1c6c0f440c98b86 0x8cc161838a83d3 0x289a1bec30b06fa 0x85407843c18736) (w 0xfc2215c1350276 0x1a0c18b43f19afa 0x10ce18686168863 0x2c057826103dd)) (q (w 0x2fc41558049009e 0x1af2024c00308b2 0x8c20c5ce010316 0x9220f7c2351986) (w 0x2714161830103fe 0xa9c11a42619052 0x257c1628386886b 0x27c07b443f92c2))) (q (q (w 0x6440ca81490296 0x22a44f880be813f 0x1ddc10b88c5017a 0x26ac48789170db2) (w 0xac450586fb0dfe 0xc3c43e81f702de 0x1446382bf0c2e 0x52c5eb88d08297)) (q (w 0x46408780f68297 0xfbe0f083ee8233 0x23b20a5c14b1199 0x111e14b8ba307ca) (w 0xbee17d83df0459 0x11be1ae85bb1665 0x156220ec41d01ed 0x167c4d3859f03a2)))) (q (q (q (w 0xc8c20282e888ff 0x18ac2d5805f0ca2 0x144c2388c3080bf 0x8262e1820885d3) (w 0x10c124816b0469 0x80c40142018402 0x3c00980f6880b 0x135c26380098012)) (q (w 0x4e0f08562801f 0x11c63d689cb01ed 0xba4673812d03dd 0x33b45bf839d09da) (w 0xfa403d83bf1336 0x6c42b984550a12 0x232412e827a825b 0x804116427b8b86))) (q (q (w 0xb1407f875c8403 0xefe03780f685d3 0x5ac170448380c6 0x43c07082ee8913) (w 0x81409584ac821f 0xb74244412b8592 0x52c45b42dd8592 0x127e0b5841e8913)) (q (w 0x8d2254c8630011 0xa241508201077e 0x25c41a08311083e 0x274004428983c2) (w 0x25c424f8324877f 0x45c1478008883f 0x25dc007428f858e 0x11540968538801f))))) (q (q (q (q (w 0x14243408533001e 0x1ce406f8386801f 0xdac08a81330602 0x4b60d1807b0616) (w 0x6a41e582b70011 0x5ae0b58434856f 0x13e118804f03dd 0x120a24fc4890fe5)) (q (w 0x22256c13d021a 0x25dc33c805f05d6 0x23415280b480bf 0x80c119408d834a) (w 0x31401f42038542 0x14842028c7d0492 0x150c27d81e10f7a 0x130201fc2090cb6))) (q (q (w 0xe2c4f440c589e2 0x14442608953179a 0x82634085030b86 0x129c30283af0849) (w 0xa1c10842338946 0x13602686750606 0x5a405c42878c1a 0x2c34302804c8173)) (q (w 0x93a026c5091646 0xa1c2534169822e 0x190a127c11d1862 0x2caa143c2530506) (w 0xa96147892b0c12 0xca2175c11d0aa5 0x7c141432987fa 0x245c55c8a970c86)))) (q (q (q (w 0xa0e2b98470803f 0x190c54b8b5b0651 0x172c1914329922e 0x3da02fc1c100be) (w 0x2640a480b500d2 0x64404984530546 0xadc2a08195097e 0xada0e0c1a5022a)) (q (w 0x1a425442b7822a 0x13dc17a4007800e 0x140c3f6800880d3 0x2217ac5c30d02) (w 0x3cc04343fd8996 0x10160d78862810f 0x2ca212c07b1451 0xefe0d28863077e))) (q (q (w 0x112400444538556 0x1af428d81668953 0x6940948449013a 0x260402d4167801a) (w 0x16e0f6835b06ea 0x2f0468884530fb1 0x2654493814e88a7 0x9cc277414f801a)) (q (w 0x12ce2d285ec84e7 0x380412482c305f9 0x145400442c3801a 0x121c49180f685fb) (w 0x12e60d789fa896b 0x3594162818b171d 0x49c602821101ee 0x694004808f17ca)))))) (q (q (q (q (q (w 0x29ec006845902ce 0xd7a0b3c0050252 0x1e9a0c5c103023a 0xb1664a84a3097a) (w 0xd7e26f84cd0011 0x53e4bb8371029d 0x294c47984f1178d 0x107225dc129169a)) (q (w 0x11ac3c18bb317d2 0x12f653d8008883b 0x12fe49985010f4d 0x130649985010011) (w 0x29da124c00d0491 0x3419144c3801a 0x13160068b368647 0x96a1f6c00d07d9))) (q (q (w 0x341a1425b801a 0x131e0068c028687 0xfca266c00d11fd 0x3470043f3801a) (w 0xc96006832489a3 0xb92269c00d0bdd 0x3436f42e5801a 0x506006814089af)) (q (w 0x265226fc00d12e5 0x3424944e3801a 0xf7e00683de8927 0x2bc2275c00d12b9) (w 0x3415144ed801a 0x91600682448547 0x1f2183c00d060d 0x344cd407d801a)))) (q (q (q (w 0xf4e00683d289df 0xc9a27ec00d0b99 0x3404f4327801a 0xa260068288813f) (w 0x107a007c00d001d 0x341be441f801a 0xe2e006838a86fb 0x9ea100c00d0401)) (q (w 0x3417d427b801a 0x986006826085f7 0x82201fc00d007d 0x3402f4209801a) (w 0x3600681c080bf 0x195a097c5e7025d 0x36020e0c62d096e 0x320c47a44b789e2))) (q (q (w 0x24ac302824e8a03 0x7b2127c51d06d6 0x34c0004503833e 0x140c000c2b1019a) (w 0x284438581fb122a 0x53c47a835b0bca 0x67c158889b0922 0x2b1c28040d3902e)) (q (w 0x23ca0a7c19f0ffa 0x34e40b814f01a6 0x31aa0a7c2b10515 0x7ec38186a70002) (w 0xd6c4f88a010f66 0x16c45840018562 0x205c0cf849101a6 0xa9c2f6405b91ea))))) (q (q (q (q (w 0x7fc16185d70b5e 0x45c03d830b06fa 0x67c25d428b858e 0x1c40f442a7902e) (w 0x9420f4c3c11522 0x33941bd832113e2 0x1ecc13a884102ba 0x27443b586b70e1a)) (q (w 0x1bcc37a89ab0d4e 0x7342c18da50dda 0x22c406b81e911ae 0x1e9c1fa828b054e) (w 0x16c4438a7b1782 0x1ff447a8117058e 0x16e40b819f11c2 0x7242268be31139))) (q (q (w 0x1ec28e85c1051e 0x233402d87fd02bb 0x6d415288d684a3 0x205c06988b101ae) (w 0x93c44340d38ffa 0x238402d825101a6 0x2efa02dc8cd0ffa 0x29ec2578bc109be)) (q (w 0x16c069ccdd022e 0x2f040df405b8ffa 0x30745c68c1b0c12 0x62c499812e837f) (w 0x2ec45888170ffa 0xe3c114412f80b6 0x205c3fe807b19da 0x23cc02d80bb1162)))) (q (q (q (w 0x112c46b4251825e 0x1a9c1288da50982 0x4bc47989f10f66 0x35c3fe88f50316) (w 0x16c05d88b1102e 0xd4c306804c825f 0x221c4c2811d1862 0x66414d81b5039a)) (q (w 0xa0c14e87d911ae 0x1a0428484cf001e 0x35c3fe88e1025e 0x205c02d80bb1162) (w 0x1e7c199889c801f 0x16c22a800f19ba 0x37c241400f8ffa 0x2272026c13b026e))) (q (q (w 0x16e032813105c6 0x37c27784031695 0x68c08b82471246 0x772032c7fd001e) (w 0xedc1f440bb8b4a 0x2ec46b412f8882 0x1ec1c680648177 0x13ba032c00f0ffa)) (q (w 0x6bc6bb83db15d2 0x26743ec807708b2 0x85450589150e16 0x3c17382b103ee) (w 0x26ec20641318ffa 0x2ecc1ea845d071e 0x32c06f8d4f09de 0x7a402d88d7026a))))))) (q (q (q (q (q (q (w 0x22c45e087a7082e 0xb1c20e8a7b1246 0x1ff408e800f0346 0x19447a8131110e) (w 0x91a02dc8e1119a 0x45c2e0824f1a9e 0x1943fe800f0346 0x70c25f405b80b6)) (q (w 0x16c0d881170a16 0x235a007c7fd001e 0x3a02dc219072a 0x6fa007c7fd01a6) (w 0x331c1f64065877a 0x4c6572887881bf 0x62e3b9862108c5 0x308c4fe82110605))) (q (q (w 0x8c07f82e915a2 0x29ec0048b931452 0x4a45f4841d14a6 0xa42a286111582) (w 0x185c1178bb3000a 0x7ec00e402388d6 0x31ac5008cbb1462 0x10cc3f482b10002)) (q (w 0x166424884790046 0x1a9c38180050fee 0x148c30e863f0f66 0xaea000cac10ffe) (w 0x8a40b081cb07fe 0x186c3ef82d50566 0x1d6c3e08167052a 0x1fbc0ba87e90866)))) (q (q (q (w 0x1c4c3fc84910002 0x11bc3d986c70d4e 0x187431f87a9125a 0x1fdc56087ff1002) (w 0x2f5c00783a9000a 0xd244714001801e 0xd5a011c881003b 0x36441ee82450746)) (q (w 0x1f6c40c807708b2 0x85c4ce85e511b2 0x243c36c87770e16 0x1bec37f89151356) (w 0x238c47b81f714b2 0x1a940c5899881ff 0x1b6c46d859f039a 0xb1c4ad800903d2))) (q (q (w 0xac407f834911ca 0x3fe15f8ac1000a 0x1f2c43f88a312d5 0x1a9c004875b03d2) (w 0x1ecc163895b0e26 0x222c444861d0c7e 0x1415f8ae501fe 0xd2440f40ff9582)) (q (w 0xafc07f8ac10e7e 0x4a4657887c8253 0x45eb80ff15ca 0x2940d64001801e) (w 0x1b9207fc127001f 0x50c0db41278cf2 0x2c4a094c4b106ba 0x1420a1c4590556))))) (q (q (q (q (w 0x1a2c47a40518776 0x59e241813282c3 0x27a0bac99f0cb9 0x3cc1e8409f86ce) (w 0x62e64b819501c6 0x24b434c898f0cc5 0x744066803b0c4a 0x1e1c5d4870b03a6)) (q (w 0x179436e81ed06c6 0xee1ad82b1033e 0x235c01d84d3102d 0x226c47982f70052) (w 0x23d427c87fd11ce 0xd6c61a8001117e 0x445f88f509f2 0x21e0718086835b))) (q (q (w 0x1e0c0b341b58132 0x3bc18581150346 0x5e45a4859282cf 0xc044eb83e102fa) (w 0x23cc102805106e2 0x205c071819d113a 0x59c13c83f10272 0x13e40d083611162)) (q (w 0xc2c00088bf11ea 0x221c3fe811500f6 0x6a409d4051835a 0xc2c08a80510fb2) (w 0x1ff403d81ad110e 0x13e414d866680a3 0x15b40944167833e 0x325c06580e301e6)))) (q (q (q (w 0xa446b81670fb2 0x226c0cf8c9b1162 0x22fc47a84f911ce 0x1ff408a80510002) (w 0x4d2028c1ad110e 0x1e0c07780e387c6 0x3ce0d181151162 0xabc0b08e0f0d45)) (q (w 0x14440b80f3017e 0x23d43fe8001117e 0xe22028c1ad110e 0x166c48c408b8116) (w 0x2240ed843704d6 0x554124406b80d6 0x6540c887a70136 0x82044c1a904da))) (q (q (w 0x25040af40218892 0x2ac21b807f0a5e 0x1fe09f817f0ade 0x19d42ee8b0f0015) (w 0x1fc0088213098a 0x843d38631170e 0x22c03581410112 0x1d40d481590006)) (q (w 0xe22005c2ab11e6 0x54c12487a70122 0x6540c8809b02a2 0x4603a81a904da) (w 0x454185843504c1 0x67c2ad894c8043 0xdd40ad837a80d7 0xa5c0e6832880ff)))))) (q (q (q (q (q (w 0x199c018875904e2 0xc605f852914be 0x1724220825d09f9 0x22633c84e306e2) (w 0x1b141f2862114c9 0x19dc3c3408b8e0a 0x26ac129846907ca 0x35c4382807f0e1a)) (q (w 0x13dc27982b1002e 0xd9c04384f480ff 0x1f6400581a90092 0x22fc473889b00fe) (w 0xa446b8001110e 0x1b2c04488f300f6 0x2e02887fd084a 0xb3c0af80cd028d))) (q (q (w 0x190c3d986a70d8e 0xf942ce80850d7e 0x1261ac82b10116 0x1fe12982990a79) (w 0xd9a024c2b10092 0x62c0bd86290056 0x1f640d482ab08b2 0x1b8c60a88e0810b)) (q (w 0x188434c89150192 0x7c40e881d30196 0x299408281070e16 0x33944f58a67006a) (w 0x148c473889b0f0e 0x221c1588001117e 0x23cc40b802911ae 0x1ff421286cb0112)))) (q (q (q (w 0x19dc0ea403580a2 0xfa40e987a9075e 0x11945e089990c7e 0x22fc44d84ab0c3e) (w 0x1ff444382b10002 0x1612048c02911ae 0x1a844708469019a 0x1d645c387030d4e)) (q (w 0x1e9c29586310ebe 0x24402484130872 0x144473889b0dc2 0x235c1588001117e) (w 0x23cc3fe84250052 0x221c1aa835906a6 0x23cc44382b100fe 0x2c01a8353010a))) (q (q (w 0x10943658089047e 0x205c3fe805100f6 0x3114043813c8017 0xa6c3ec80770352) (w 0x205c00582150de2 0x235c3fe88870562 0xe841ee400b8052 0x91c5e0836700e2)) (q (w 0x2c07781a30d5a 0x10b2005c7fd00a2 0x91c3d383670742 0x205c07782670d5a) (w 0x6640d0819f0fb2 0x2e02887fd0016 0x1ebc1fb896d0ff5 0x14bc1aa81f5046e))))) (q (q (q (q (w 0x1c343ac837506f6 0xd627b84f3017e 0x245c54b8219050d 0x14a2024c6a301b2) (w 0x226c0248759006a 0x2fc44382b111ce 0x445f800b1162 0x4340a0801080e3)) (q (w 0x116403b8143011a 0x126441383968023 0x34b468f81030e4a 0x13dc008821508ce) (w 0x117c028889b09e2 0x53c0d186a30196 0x6843ec87fd05ee 0x1243a486fb00e2))) (q (q (w 0xac400588b1017e 0x1fe00088bf110e 0x85422985170021 0x1fc48181030266) (w 0x1f6403b80490e92 0x32c0d180710342 0xbdc05f86a3029e 0x221c158800b1162)) (q (w 0x445f80510ffa 0xc2c13c843e8017 0x1ff4028800b022a 0x4d40da80b28023) (w 0x18a2038c1150352 0x1c203fc4590742 0x1f64148807708b2 0x1f0c38683a506f6)))) (q (q (q (w 0x7343fe8817033e 0x23cc01488d70022 0x3cc028800b024e 0x4600587fd08f2) (w 0x35c16981c50041 0x22c405f800b00a2 0x1ec00088bf0022 0x4b440b40218ffa)) (q (w 0x2c02887fd0042 0x8342fc80488043 0x1f643ad870d0d4a 0x13c427984f7001a) (w 0x8410588170ffa 0x22fc00888b1017e 0x2c028836b0002 0xf5c3a48b06801b))) (q (q (w 0xaa40bb840900b6 0x1dc15b83bf011e 0x3401881a10fb2 0x4540d183cb1782) (w 0x14400587fd06d6 0x1a8c065845f05ee 0x2fc010820b102e 0x445f80111162)) (q (w 0x362e78bce8017 0x1d469c81b509e9 0x153a008c1ab0556 0x1a044ec84510a6e) (w 0x183c29a40218356 0x34e40088189013a 0x1f6422d82ab00ea 0x8447a8ac70336))))))))) (q (q (q (q (q (q (q (q (w 0x221c0d584e711e6 0x463fe800b119a 0x2944c9854f0a69 0x13540d880ad0056) (w 0x120a010c0ef0e9e 0x841b3897f038e 0x205c3fe800b119a 0x32dc4ac40118022)) (q (w 0xeec37684c9125a 0x1ff40658d4f18d6 0x8640b800b119a 0x16dc48b87330bd9) (w 0x2f7c09186fb0522 0x8412381031972 0x187400888b10452 0x175447a868711e6))) (q (q (w 0x221c15881ab0ce2 0x11541ee838f07d2 0x2c46687fd00f6 0xc2c03d82408023) (w 0x2c46687fd0022 0x594050818e8023 0xb43d940219a9e 0xd9c010402b8c7e)) (q (w 0x1874015402181d6 0x40d5825711e6 0x2c46687fd0022 0xae40b87d911ea) (w 0xdcc1f183530d1d 0x1ecc08a8713026a 0xd244f88021110e 0x444ac84c90536)))) (q (q (q (w 0x23cc0d8815908aa 0x1ff400588cd1b46 0x1e7c0f484188043 0x445f80cb1a9e) (w 0x29413388b10022 0xac47a87d90042 0xb63fe800b119a 0x5cc04980a305a1)) (q (w 0x4d41f1814902e2 0xd9c1a48887005a 0x294287833f09b2 0x1f6447a80110042) (w 0xac6d188f30362 0x863fe800b119a 0x23cc47a83490021 0x233401081b304ae))) (q (q (w 0x221c00087fd0016 0x8a41c788ae8057 0x454172860f1162 0x440b825711e6) (w 0x840d980770056 0xb63fe800b119a 0xf0446b81cd13dd 0x4d4065802d001e)) (q (w 0x115c008802b022a 0x95c479861d00ee 0x2c46680210366 0x3e47a80010ffa) (w 0xae6228d4f0279 0x4d426480ff1a9d 0xac10a811505ca 0x6cc03b84570022))))) (q (q (q (q (w 0x1ff400588cd0042 0x19c43fe400f801e 0x2c466800f0023 0x2f401d88d28017) (w 0x237429286e911ca 0x2c00283830002 0x3e005800511c6 0x863ff80bd11b1)) (q (w 0x2302015c0e50fe1 0x12b4026402d9582 0x68c1a340318346 0x1461fc87e8809b) (w 0x3da02dc4331115 0x10fc092843f023e 0x125c14f849480e3 0x111c02c83aa80eb))) (q (q (w 0x1b54355875b0dee 0x1a64348870d0df6 0xac42bb81f70092 0x12606c80d108be) (w 0x220a02cc1310fdd 0xf5a042c7f915ca 0x1cc00483c9073a 0x1c436180270006)) (q (w 0xc3400280ed06d6 0x9e01488da8007 0x11646868bf101ed 0x1ce560800a80e3) (w 0x13fc2dc83b102e9 0x1c61d78070810f 0xc2044c4f30631 0x19a4518408d81de)))) (q (q (q (w 0x2022047c2b1059e 0x2b944454091811a 0x1a943a440939002 0xac3bf85ff146e) (w 0xafc400409b8002 0x4015800b09f2 0x28e01487f4813b 0x29605184310041)) (q (w 0x23ac01d808d1031 0x1cc3ff89a111ee 0x23600580a50b32 0x2222052c4330fd1) (w 0x2340528ae50862 0x1a9c047408d8016 0xd4408281070f7e 0x2004051803b087a))) (q (q (w 0x401585990ff2 0x274046800b057e 0x2b944d28090811f 0x24c052861d01ce) (w 0x2c04e808d011e 0xc5c61a8d42811b 0x1fbc02c84f906b6 0xac005808d116a)) (q (w 0x2360058bd70002 0x401584f90d71 0x114005408f8016 0x3c2698814808b) (w 0xb9c005800511c6 0x206408587da801f 0x10f401d829b0206 0x23dc47580211af6)))))) (q (q (q (q (q (w 0xac2cc800f00e6 0x234022808f0002 0x1cc5728888801f 0x3e0058045001e) (w 0x143fb823d1001 0x7447240218016 0x6a00ec00b000a 0x1a9426d876f0daa)) (q (w 0x7342c1854d04de 0x7dc11e88ef004e 0x18e4000802b003a 0x1f04038809a8037) (w 0x1f7c38687830eb6 0x13e430e89a50d4a 0xac40080a30fd2 0x2b94440401d8002))) (q (q (w 0x2b940284027800a 0xad408489208077 0x2a543bf83b30d36 0x187423f89010136) (w 0x14fc000802b09f2 0x1ee404985830b1e 0x9c01d86a50e92 0x2c007801b003a)) (q (w 0x3e0058bd7011a 0x24e43e785b711a9 0x1efc2e9899d0cc6 0x350c48a87030e16) (w 0x13e41ad823d1416 0xac4000802b116a 0x14456805903ee 0x2340078bd70016)))) (q (q (q (w 0x32bc24f400f8016 0x3c000800b0037 0x25b41c787fa801f 0xebc11587af00f2) (w 0x127c157836113e2 0x4015800f017e 0x3442bb81d6803b 0x31ac51882b1175a)) (q (w 0x2b7c1868d3d0fd2 0x1fdc22f8599003a 0x3c05f800b000a 0x2002013c0010056) (w 0x2c013803b97ae 0x34406c8074804f 0x13e41ca86a30e92 0x143fb845f0042))) (q (q (w 0x2fc40080270fea 0x2c000802b001e 0x116657800a8043 0x13ac00482a9018d) (w 0x131c07684f10b92 0x1d6c3e0807508b2 0x34406c80490fd2 0x1a8c38687490cfa)) (q (w 0x11424f83950042 0x117c2cc87f5004e 0x2c3fc80050fee 0x4015800f017e) (w 0x1f7c25087268043 0xf9c10587e918d6 0x11540de830d1a7a 0x200400e868915be))))) (q (q (q (q (w 0x2fc00c8479000a 0x2c000802b001e 0x191a00ec0210a8e 0x1fea013c7371ae2) (w 0x2fc1c8859d14da 0xecc19787e8808b 0x23e401382db0006 0x1a8c3a4875901b2)) (q (w 0x1fe422f85990432 0x7433e80050fee 0x2c0108045017e 0x127c000802b001e) (w 0x15ac3ef40038002 0x2b7c18687e9194a 0x2c22f801d0006 0xe000802b001e))) (q (q (w 0xdc47c82db004d 0x11410c87490eb2 0x1cf42c181cd08be 0x3c05f80030ff2) (w 0x1fdc01080010056 0x6c2cc800b000a 0xd2001c00b0002 0x149c46d805b072a)) (q (w 0x4e40cc810306c2 0x117c2cc807b027a 0x32c001800b01ce 0x401580bf0d46) (w 0x1a54042401b801e 0x2fc005801b11de 0x30f4000802b001e 0x6e001800b01ce)))) (q (q (q (w 0x144728ae50045 0xac00780190016 0x1d200ec0030002 0x24c27c89f1149a) (w 0x364068845f0016 0x401580bf0d46 0x8600d801d001e 0x841a488ef0091)) (q (w 0x6c3518599003a 0x3c000802b017e 0xc0a5800b17ae 0x13200dc0010056) (w 0xebc40a88811a0a 0x1ec1578c9b0d2a 0x52c23c800511ca 0x2fc00d85470006))) (q (q (w 0x2c000802b001e 0x68416d8b90803b 0xd841d989490d46 0x187415784f9010e) (w 0x11405f845f0b32 0x3c00d80030296 0xa32010c0010056 0x2fc35180cb0062)) (q (w 0x3c001800b01ce 0x7401080010056 0x1f5c18e8022803b 0x64005800511ca) (w 0xc000802b001e 0xb6c2c780268043 0x8e2c188f9006e 0x1d243ac875b0042))))))) (q (q (q (q (q (q (w 0x73410c86a30e1a 0x2fc22f8599003a 0x6c001814b008a 0x76000802b001e) (w 0xc00e867d062d 0x345c26340218016 0x19f400287d708b2 0x1fec3ad838f0046)) (q (w 0xf6438687490eb2 0x840e682190d46 0x52c00d8045003a 0x117c05f85990016) (w 0xc000802b001e 0xc1a4840a8037 0x3c05f801b0016 0x2200ec0010056))) (q (q (w 0x1c641b784d9128a 0x82c40480218362 0xac00780bf003a 0x186418784550002) (w 0x2c001801b0d12 0x3294010881a803b 0xac007845f1116 0x186418784550002)) (q (w 0x2c001801b0d12 0xc00d8671003a 0x2401c838a8003 0x2e26e83fc8007) (w 0x3e63e85cf00cd 0x3da00dc44f0951 0x146c17e401d8132 0x331c16680f68043)))) (q (q (q (w 0x2c1d084cd0a36 0x11ac5ea848d0996 0xc544604023997e 0x9ec64040278912) (w 0x1a0417a84450a1a 0x45c16384bc8063 0xde02e80f6806b 0x139201ccdf70e99)) (q (w 0x1a0c1b64045823a 0xb6464640498002 0x183412c404d8002 0x407d82d90672) (w 0x1384492804c80a3 0x16600080a8809b 0x13600080fb0099 0x16e00082bd1785))) (q (q (w 0x12a2033c001034d 0x3dc02e83d3080a 0xfcc003842300ce 0x435681a301ea) (w 0x17648a8120800f 0xbc417681f31b55 0x407a804480e7 0x8c41ef8380808b)) (q (w 0x410282c9045a 0x2840aa87a680eb 0x1faa03cc1950322 0xd7a042c00117ae) (w 0x11ac221833b01be 0x24546b140878002 0x44b887fc811b 0x108421b80a6811f))))) (q (q (q (q (w 0xc7c07084b30fde 0xa84100822d01ee 0xc8c15e80cb005e 0x4c1968335071e) (w 0x78401485a51962 0xc11a40138002 0x784097807b1522 0x1bc0f740038002)) (q (w 0x13a4001402f81ee 0x429180290512 0xac04780130ffa 0x4e3de80348007) (w 0x3da01aca910069 0x79c19d81a3090e 0x2c440b8311006a 0xdfc44388f50002))) (q (q (w 0xcec25a40358002 0x408b83110346 0x12941b284ee8123 0x18241d183cf058a) (w 0x46588a911b7a 0x12dc1e084cc8127 0x282c10d8aa900a6 0x1c3c48a892d0dae)) (q (w 0x1f644ce829b0e16 0xd6c2a380bb0972 0x24c0f383cf038a 0x7041e240538002) (w 0xf6c27784cd08e6 0x169403b84590782 0x15c35940998002 0x282c10d82b900aa)))) (q (q (q (w 0x1c3c50189150dae 0x1f644ce829b0e16 0x205c0cf809900af 0x97c16b83cf00a6) (w 0x7dc04981c503ce 0x23d41ad801311c2 0xe0c01a88870002 0x17e44c640358006)) (q (w 0x67c53283750e16 0xd6152803480a7 0x408b831114d5 0xd6c30e8a65102e) (w 0x15a04cc2a511ea 0xe7c0fb81990352 0x7140f3835b11c2 0x17c04988f50026))) (q (q (w 0x221c000809906fe 0x22fc0018383006a 0x5540b140038ffa 0x106c03c81970326) (w 0x44c0a0838b008e 0x5ac11a82310d96 0xfc03d8a91005e 0x23c00081e10682)) (q (w 0x221c0f188f50ffa 0xd600180291162 0x424e860b0171 0x2ec4217809e807f) (w 0x15e00081410346 0x199c3ac8297003d 0x11ea02fc19f012e 0x1e622f892901aa)))))) (q (q (q (q (q (w 0x1c4c049c7b10e95 0x14bc03c8745137e 0x1e60cf80bf0112 0x1d643898655003d) (w 0x17c27b80790ebe 0x24ba00fc0bf033e 0x6840a4894d07c6 0x9fc1b387d9031a)) (q (w 0xe6c2f681e70546 0x1b2c5e085a71522 0x172c02b84f10a2e 0xfc19281410486) (w 0x7c40b83110346 0x22c422f88e70a8e 0xe0c01a80010052 0x221c0f188f50ffa))) (q (q (w 0xe00180291162 0x7e00081a507a5 0xd60008ac106fd 0x281430b403f8006) (w 0xa02bc0010052 0xa02fc0010152 0xbf203cc001044a 0x10bc07b8975198e)) (q (w 0x128a04bc0011656 0x25c08184f10c12 0x24b419d82f106a2 0x18fc3d987a90e06) (w 0x1874058835b0fbe 0x143fb81f7010a 0x78c01d40858002 0x1e43f480850056)))) (q (q (q (w 0xfc001805700be 0xb605f802c8007 0xee030806d01ed 0x40148a0515bd) (w 0xc01488a91162 0x15e00081d8807f 0x3ea02fc00104b1 0x407040618002)) (q (w 0x1e600080e880db 0x3f2042c00101e1 0x416040978002 0x26e00082848133) (w 0x79a04ec00103c9 0x416f409f8002 0x28e00089908143 0x2812052c00105c1))) (q (q (w 0x417740a78002 0x2ae0008a068153 0xc6a056c0010611 0x419140b98002) (w 0x2f6000834c8177 0xcea063c0010669 0x419e40c98002 0x346000825a819b)) (q (w 0xd0a06ac00103f9 0x41a240d78002 0x37e000827c81b3 0xf1a070c0010695) (w 0x41f540e58002 0x36e00080da81cf 0x3082074c0010449 0x41fd40eb8002))))) (q (q (q (q (w 0x3be000841081db 0x402078c0010829 0x421440f38002 0x3f600082f281f7) (w 0x124a07fc0010909 0x406041018002 0x41600083308183 0x5b2083c001060d)) (q (w 0x429d41098002 0x47e000837e8217 0x13ea090c00109c9 0x41d341238002) (w 0x49e0008276824b 0x5ba094c0010495 0x4188412d8002 0x3d600080f4825f))) (q (q (w 0x1f2098c00108e9 0x40c2407d8002 0x4fe00081e0827b 0x77a0a1c00112e1) (w 0x400a41478002 0x5260008326802b 0xf0a0a5c0010591 0x41a0414f8002)) (q (w 0x54e00082f882a3 0x10020aac00107dd 0x420f415b8002 0x43e000810e82bf) (w 0x5aa0b0c00105b9 0x415641638002 0x4ae000812a82cb 0x922000c00105d5)))) (q (q (q (w 0xa0404c806d0182 0x16cc012847100b6 0x12446680258d0e 0xc01f80bf004e) (w 0x32bc3fe4027823e 0x9c060c7f30093 0xafc46640278006 0xbc031804f12fa)) (q (w 0x1594001814302a2 0x13e00180c1027e 0x18e00180e91199 0xa6c0cc89fb0fb1) (w 0x44447a8bad158e 0x4c4141847100da 0x4d435a803682cf 0x2f464b4037825e))) (q (q (w 0xa6c3d787d912da 0x4c42118bad13e2 0x4d6015845f0f5a 0x5ae098867111e9) (w 0x5aa02ec1f700b9 0x13c0318167026a 0xc060803f004e 0x3dc0368136804f)) (q (w 0x13e0c080d90846 0x231c3f98013093d 0x47a009c0270006 0x171c1244025804a) (w 0x1fda031c123020a 0xc1402d8063004a 0x47c05f85a50d0e 0x135c04f80c2804b)))))))) (q (q (q (q (q (q (w 0x164408b850b14f6 0x29f202dccaf11c2 0x150c22f8165071e 0x18e657803111ea) (w 0x9cc3c481bb0f29 0x240459984ff0b7e 0xa4c14b87a9125a 0xd6c0318bad13e2)) (q (w 0x16c015845f0a8e 0xc447a803f004a 0x4c657802711c2 0x4c06e87f68027) (w 0x32bc4434013804e 0xe009800310fa 0x4e0c3802d05ed 0x9626b808502d1))) (q (q (w 0xa43f780750249 0x52c0aa8153027e 0x7fc17d40278006 0x4fc04d88f30176) (w 0x185c00181530296 0x3da016c0030296 0x52c09f80ef02a2 0x4ac3fe80318006)) (q (w 0xc0a586170006 0x1ff403a8030807f 0xc60018153027e 0xc461e8a8b0081) (w 0x9c01f802b08be 0xc0a581550196 0x2741614027805a 0x1e740a780bb014a)))) (q (q (q (w 0xc24880ef024e 0x42c01488b0805b 0xb43fe40298006 0xd4c50a402d91e6) (w 0xb4018c0150002 0x2ba01fc7fd0006 0x2ae4386401b8036 0x6c3ec829b06ee)) (q (w 0x10c05283df04ca 0x32c04e8477008e 0x52427680f101ee 0x1edc000810f01fa) (w 0x9c04d80ef024e 0x23d40148003002a 0x6e3fe802d007e 0x6c1a980010ff9))) (q (q (w 0x6e001810b0006 0x226405440278056 0x3bc22f80bf0f6e 0x23d2016c003024e) (w 0x1ff4016803f815a 0xb601380030052 0x184c3448361093d 0xb4094801b002a)) (q (w 0x6e01380290006 0xc0948c3d0081 0x22001c01b005a 0x25d407b401b875a) (w 0x39c043402781ce 0x51c1d080328053 0x68c0d48423012a 0x1094027813902c6))))) (q (q (q (q (w 0x9a016c0f500f6 0x8c65f80790042 0x205c02588f28043 0x221c1ad80290042) (w 0x8646688bf1162 0x8e07f80df01ed 0x9e03c809701ed 0x8445880450ff9)) (q (w 0x81405d80228043 0x584268830103fe 0x22fa011c14b0136 0x4bc25a40218042) (w 0x3412014c1170192 0x4e4036808509de 0x2efa019c00300f6 0xbc11a80c708c2))) (q (q (w 0x4441e78085028e 0x50c03d80330236 0x10ac036801c8067 0x1dc4b584590166) (w 0x267414887d90352 0x45c443835b06f2 0xebc25b8480803b 0x1c2c48a805d1416)) (q (w 0x34c47081f7003a 0xcc466888706b6 0x205a00ec4790ffa 0xa60cc819f0052) (w 0x742c180d311c1 0xa446b84790066 0x8400188cd0ffa 0x2a408384a6803b)))) (q (q (q (w 0x32c4844029824e 0x49c01480a909e2 0x1ff40008353023a 0x8400e88cd002a) (w 0x20c0a64001917e 0x8602c8000803b 0x47c3ef80b10fd1 0x106094812d0053)) (q (w 0xec22c8c0d00b9 0x18fc11587a90192 0x18741ad8583158e 0x47c05587f50fee) (w 0x40108005025a 0x2b0400086170006 0x2b0402040218002 0xee00080210c2e))) (q (q (w 0x2020cac1119d 0x2b1c020404381d2 0x10c01084070002 0x401d85050076) (w 0xc46b40018056 0x1ff4047802c8043 0x405f88b1005b 0xec34a80008077)) (q (w 0x98c08c80228077 0x2fc3fe88b1110e 0x8e01d8001023e 0x7fc150814306d1) (w 0xc0407283868083 0x92406b80f30656 0x56c05c81190082 0x26c0a180f504c6)))))) (q (q (q (q (q (w 0x167c06a87088083 0x149c05b87590b76 0x14a44a7891b13a6 0x104458845f069e) (w 0x239c30e84f90a7e 0x221c00a88d70ffa 0x1bc11840418006 0x81c17f87b7028e)) (q (w 0x50c04d804111c2 0x401187fd110e 0x1fba011c0590076 0x78c406403b83c6) (w 0x20240d1804e8083 0x18744d2810b0fd2 0x8ec0f5404389f2 0x109c03e820f00be))) (q (q (w 0x1442d681ea808b 0x11e0018227009a 0x182423683990035 0x11200dc0a1091e) (w 0xeb4220860b17e6 0x6c0058bd10772 0xd8a00dc8e10006 0x205c00d819f03ee)) (q (w 0x28c27c82e7008e 0xe1200dc001017e 0x7ac319827908ba 0x49c00a81090172) (w 0x28c00d88870136 0x8c27c811f0ffa 0x22c40018001017e 0xda00ac001017e)))) (q (q (q (w 0x1f340d7810300ce 0x28c396835b0fb2 0x269440b84790ffa 0x221a00dc61d09f2) (w 0x43fe801b0202 0x48200dc0150046 0x78c44c8887022a 0x445887fd08be)) (q (w 0x7aa00ac0150036 0xd400a401b8172 0x42c07487e8806b 0x19c0388b42806f) (w 0x1f0429f858300c2 0x3a43fa87f70052 0xc08182e7000a 0xd6c3dd87cd0eea))) (q (q (w 0x13e401b872d06a2 0x18e400a80230002 0x12440c14005806a 0x4b409780388053) (w 0x2694396803b0082 0x10a01ac61d09f2 0x1401480350156 0x160008023002a)) (q (w 0x140008491093d 0x235c002ccaf0003 0x1e4c20740158006 0x6ac08b80ed0276) (w 0x26e2011c0010286 0xa634384550356 0x238201ac3cf0271 0x47a01bc583049a))))) (q (q (q (q (w 0xda014c0010052 0x9447040378262 0x27c43ec87a900ba 0x1d941d78bad0536) (w 0x409880370a16 0xd6c01180150052 0x4c40188886802b 0x1240008029002a)) (q (w 0x1ff200ac0010056 0x50c00081ab009e 0xb2c00040238ffa 0x9a42f640258922) (w 0x1ff40d58077016a 0x329c2db800308b6 0xa6c3d487d9125a 0x221c5d689f10522))) (q (q (w 0x9408f861d0002 0x3ec3fe80150046 0x15a000c0010ffa 0x200ac0030036) (w 0x4f40474001800a 0x2428b84e2800b 0x19e406684fd0016 0x34447a400b924e)) (q (w 0x6e00088bf11e6 0x124417b800b11e9 0x6e479801b0002 0xcc07a80e70069) (w 0x22fc3fe800500f6 0x961af80e08047 0x122c5c980991359 0xba013c02701ee)))) (q (q (q (w 0x4cc1b3810d028e 0x1409781a3188e 0x7ba014c7fd00f6 0x140898367028e) (w 0x1d64049402b8ffa 0x2ae44df871309ee 0x32c05e814517f2 0xbe0cf808908be)) (q (w 0xc627b83b100d5 0x33c650801d07c9 0x17e4512401d8572 0x1a4c24c85770e92) (w 0x1cac33b801d0936 0x117c04080170e0a 0x5e018819f0112 0x1f640d4802b1a59))) (q (w 0xa440b802f002e 0x8400d8383119a 0x1444388e70aca 0xb445887fd00f6) (w 0x1ff447a86710046 0x178002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,229),(2,1515560),(3,1148535013505179793),(4,14631420108),(5,17114833109),(6,140203236384934),(7,140203236384958),(8,17114792161),(9,117661972267093),(10,828760197904236585),(11,136351656501288),(12,16979255381),(15,1148532264726044808),(16,2031716),(18,118211795861661),(19,623990092373740612299229544580),(22,16644743208),(24,4612149942521160130589),(30,14942785995908504469570),(31,136351724019838),(41,4612122901679794602013),(44,2039848),(48,14295474325),(50,1148554259925229721),(51,959353042360238227),(52,12986944724889436946449),(57,1000349247404596392922376904726),(61,10268778536),(63,117108257202309),(66,10268876933),(68,563003285842878496),(69,170158797699029966205144363584085859598365),(70,124825649627337668176429078),(72,14429692057),(83,136903426252884),(86,17114259609),(95,8322211925),(98,140203705983071),(109,126112335646474244),(113,9150305720623023947922),(115,14430150789),(116,2039961),(117,26296571794549288422514692),(122,14295441557),(124,127007888482437),(133,2039991),(143,2064508),(160,17114325164),(171,32439284269078),(174,1148554258850979880),(175,1148513573028438056),(177,101166680703016),(180,968358042457481349),(220,31435871780660140451487751),(228,14899929235),(252,3579091736499086163988),(257,1040432680737505320),(260,140203236532264),(263,819750800901324841),(271,623993417067295968429570400392),(273,10920940892388331790341),(281,8377266582831491193191153260748841),(284,1769972931565568044),(298,229261395861589),(307,117111746961561),(337,12483698833),(393,4612122919274128392224),(411,120410818715796),(466,175924612145169),(470,15503999183),(474,1648386740299874350),(486,76171108312835801694470319),(498,1819512527802261548),(529,10268893316),(531,114362498097287),(574,15975348768584748933125),(609,140204578291884),(631,118210855846020),(652,14227914836),(659,3579091736498884837398),(674,15436906723),(676,140202162569369),(677,140202162692303),(683,14056905430107952029764),(716,67),(785,563005481778749472),(819,53332622573600),(824,17114603673),(827,14647106643980540108804),(844,1823994134176776196),(866,262470492037476332793191841836),(875,3449129),(897,3547447),(898,14942340130748496445506),(941,175928370339857),(1021,186922815889476),(1098,13208364209366676987945),(1155,1878069770868924493),(1159,3416421),(1162,3383607),(1163,3416445),(1164,563009333559427104),(1172,186922815889428),(1182,563009330270674961),(1201,3416405),(1203,3514721),(1233,1396163716931960851),(1281,2287643989510319243286),(1325,107598235323386772274356229),(1338,833265998501306502),(1371,140203706245310),(1389,436893148481191968),(1453,25502392379),(1460,1148547662855405744),(1475,1148555359436914878),(1498,1148554258851471495),(1504,16644784337),(1515,2089209),(1566,17114800312),(1611,84122707067025),(1720,119687567288493311217205314),(1760,208915598770227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x246432183f70aad 0x401f401b8b3a 0x23d200bc0170ffa 0x43fe88bf02ba) (w 0x8e2a58024803b 0xebc3ac825507ad 0x13c45e083130a52 0x205c5c38ab7033e)) (q (w 0x58c0af84c30282 0x1ff4002807b0406 0xb428c84910026 0x5c47085c3003a) (w 0x2382002c00111ea 0x233447a80170412 0x1602c8001000a 0x440080e911e9))) (q (q (w 0x4c005811e8027 0x22c40538c3c8017 0x7601188be802f 0x268c0e780550d31) (w 0x1b4c381821d0442 0xed444a808d0ef6 0x188c1f282390f12 0x160c501815706b2)) (q (w 0x1414d88e703ee 0x19c07140238002 0x9603081030346 0x1f62011c1a10045) (w 0x104c0128023000e 0x166419b82670012 0x5c010801d00c2 0x83c53a83cc800f)))) (q (q (q (w 0xee43058427002a 0x2407c83ad001a 0xcdc13385c31782 0x18431c800711c2) (w 0x1ff40028003002e 0x39c2a28026800f 0x22fc032846b176a 0xc00980170c72)) (q (w 0x1fc211400d8ffa 0x7cc0294015992e 0x1b1200ec00506b2 0x2d6c31f861f00d2) (w 0x24f448b89670b3a 0xe9414d870d0e22 0x8e002819f0c46 0x7401180150fb1))) (q (q (w 0x166407a88e7102e 0x4c00b88cd0042 0x2c00387fd001a 0x221c4668013002e) (w 0x1ff2003c01317ae 0x2b4003400b815a 0x1c08587fd0026 0x1ff2003c0130ce2)) (q (w 0x1e009800717ae 0x1f62000c00111e9 0x1c2c0428169074a 0x72411984ef102e) (w 0x147408b85490122 0x1ff4443806511c2 0x3645f80050002 0x342c1806511c1))))) (q (q (q (q (w 0x446b88bf0ffa 0x12006c003000a 0x116400f40158eb6 0x296c06d401780ee) (w 0x258c48789a31252 0x54385870d122a 0x117c29f81f70372 0x3aa00ac007000a)) (q (w 0x7e4293875f08fa 0x1c002845f0a52 0x3c01e8008803f 0x261a983e5156e) (w 0x1cc49482230ced 0x35c448a89630dae 0x1c2c386870f0e0a 0x2456d83790876))) (q (q (w 0x170c00f84f309ee 0x684311801511c2 0x56400b87d90536 0x2fc44d88d711ce) (w 0xc00380050ffa 0xc400d808a801f 0x2fc0448623003a 0x560028007033e)) (q (w 0xc22c821f16d1 0xa8c06286668037 0x170c00dc01b0522 0x1dc0d4801511c2) (w 0x67c00e80230fb2 0x226c473800f102e 0x1ff405f801911ae 0x23340068003000e)))) (q (q (q (w 0x1f62007c001110e 0x5600280170eb6 0x370433b800905d9 0xe4c27984f71ae2) (w 0x259c3fd85290aa2 0x24544b18917120e 0x54385870d0e22 0x5c3ec81a10c46)) (q (w 0x170c05f889b11ce 0x1c46b858311c2 0x6a004c003000a 0x8c3ec80770352) (w 0x2440b819f003a 0x3c2c188e10b86 0x235c44d88e70ffa 0x233400680bf0032))) (q (w 0x1c0028001110e 0x44000800b0006 0x98bd70002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h44 h46 h58 h59 h64 h79 h100 h108 h116 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3939 u12 12),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,(R u37 Z1915 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z258,Z4058,Z258,Z258⟩,(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),(R u120 Z3298 120)⟩,⟨Z507,(R Z1392 u123 123),Z2409,Z3578⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1672 1) 37),(R (R Z2645 u116 116) u123 123),Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1014 u28 28),(R u37 Z1972 37),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z344 79),Z4100,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u120 Z1215 120),(R (R Z2217 u108 108) u123 123),Z3331⟩,⟨(R u79 Z551 79),(R u21 Z1461 21),Z2429,Z3645⟩,⟨(R u32 Z797 32),(R u100 Z1753 100),(R Z2776 u56 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4015,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u120 (R u100 Z2043 100) 120),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨(R u65 Z441 65),Z4131,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),(R u101 Z2322 101),Z3452⟩,⟨(R (R Z639 u5 5) u15 15),Z1543,Z2511,Z3712⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1801 100),(R Z2830 u56 56),(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4034,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1108 85),(R u57 Z2070 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z488,(R Z4151 u60 60),Z488,Z488⟩,(R Z1338 u122 122),Z2374,Z3521⟩,⟨(R (R Z697 u30 30) u46 46),(R u79 Z1591 79),(R (R Z2591 u116 116) u122 122),Z3767⟩,⟨Z924,(R u37 Z1875 37),(R u120 Z2895 120),(R Z3920 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,Z972,(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨⟨Z285,Z4063,Z285,Z285⟩,(R u85 Z1169 85),(R (R Z2164 u108 108) u122 122),(R u120 Z3307 120)⟩,⟨(R (R Z533 u12 12) u15 15),Z1424,Z2414,Z3596⟩,⟨(R u79 Z768 79),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2673 u36 36) u56 56) u60 60),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1029,(R u101 Z1995 101),Z3129⟩,⟨⟨Z395,Z4115,Z395,Z395⟩,(R u120 Z1224 120),(R Z2222 u123 123),Z3341⟩,⟨(R u79 Z557 79),(R u85 Z1475 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3663⟩,⟨(R u79 Z808 79),Z1757,(R u120 Z2792 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2047 120),Z3198⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,Z1282,Z2359,Z3488⟩,⟨(R u79 Z645 79),(R Z1547 u96 96),Z2542,Z3718⟩,⟨Z896,Z1817,(R u120 Z2840 120),Z3901⟩⟩,⟨⟨⟨Z178,Z4040,Z178,Z178⟩,(R u85 Z1112 85),(R u57 Z2083 57),Z3241⟩,⟨⟨Z495,(R Z4157 u60 60),Z495,Z495⟩,Z1358,Z2378,Z3547⟩,⟨Z707,Z1597,Z2604,Z3778⟩,⟨Z930,(R u101 Z1890 101),(R u120 (R Z2906 u116 116) 120),(R Z3924 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,(R u101 Z1941 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z289,Z4086,Z289,Z289⟩,Z1182,Z2170,Z3319⟩,⟨Z542,Z1434,(R u79 Z2418 79),Z3618⟩,⟨(R u79 Z773 79),Z1729,(R u37 (R u21 Z2720 21) 37),Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1039 u116 116),(R u101 Z1999 101),(R u121 Z3143 121)⟩,⟨⟨Z403,(R Z4121 u60 60),Z403,Z403⟩,(R u57 Z1239 57),(R Z2299 u46 46),Z3412⟩,⟨Z605,(R u85 Z1487 85),Z2475,Z3670⟩,⟨Z816,Z1782,Z2796,Z3878⟩⟩,⟨⟨⟨Z139,Z4025,Z139,Z139⟩,(R u21 Z1080 21),(R u120 Z2051 120),(R Z3205 u122 122)⟩,⟨⟨Z469,Z4140,Z469,Z469⟩,(R (R Z1312 u28 28) u58 58),Z2366,Z3505⟩,⟨(R u79 Z656 79),(R Z1552 u96 96),Z2553,Z3724⟩,⟨Z901,(R u100 Z1857 100),Z2850,Z3908⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4048,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1131 21),(R u121 Z2102 121),(R Z3260 u123 123)⟩,⟨⟨Z499,Z4161,Z499,Z499⟩,(R (R Z1366 u28 28) u59 59),Z2382,Z3566⟩,⟨Z719,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R Z2616 u59 59),Z3784⟩,⟨Z936,(R u101 Z1898 101),(R u120 (R Z2910 u116 116) 120),(R Z3930 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3959,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1002,(R u37 Z1961 37),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u79 Z331 79),Z4093,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1196 32),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨Z546,(R Z1441 u96 96),Z2425,Z3635⟩,⟨Z777,(R u100 Z1749 100),(R u101 (R u85 Z2746 85) 101),Z3837⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4011 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2020,Z3158⟩,⟨⟨Z429,Z4125,Z429,Z429⟩,(R u57 Z1251 57),(R u101 Z2313 101),Z3443⟩,⟨(R Z615 u108 108),Z1496,(R Z2486 u108 108),Z3696⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1797 100),Z2823,Z3882⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4029,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1104 85),(R u120 (R u100 Z2056 100) 120),(R Z3210 u122 122)⟩,⟨⟨Z479,Z4146,Z479,Z479⟩,Z1328,Z2370,Z3512⟩,⟨Z671,(R u32 Z1558 32),(R Z2563 u58 58),Z3759⟩,⟨Z920,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2887 120),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4054,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1144 21),Z2117,(R u120 Z3292 120)⟩,⟨Z503,Z1375,Z2388,Z3572⟩,⟨(R u79 Z753 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2639,Z3791⟩,⟨Z954,(R u37 Z1908 37),(R u57 Z2925 57),(R Z3934 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨Z261,Z4059,Z261,Z261⟩,(R u85 Z1166 85),(R (R Z2142 u46 46) u58 58),(R u120 Z3301 120)⟩,⟨Z512,(R Z1393 u123 123),Z2411,Z3579⟩,⟨(R u79 Z765 79),(R u37 (R u1 Z1677 1) 37),Z2651,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3986,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1015 u28 28),(R u101 Z1985 101),(R u57 Z3117 57)⟩,⟨⟨(R Z349 u69 69),Z4101,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1218 120),(R (R Z2219 u108 108) u123 123),Z3333⟩,⟨Z554,(R u21 Z1462 21),Z2435,Z3649⟩,⟨(R u79 Z804 79),(R u100 Z1754 100),(R Z2777 u56 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u100 Z2044 100),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),Z2325,Z3454⟩,⟨(R (R Z640 u5 5) u15 15),Z1544,(R u121 Z2516 121),Z3713⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,(R u120 Z2837 120),Z3896⟩⟩,⟨⟨⟨Z175,Z4036,Z175,Z175⟩,(R u85 Z1109 85),(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z489,Z4152,Z489,Z489⟩,(R Z1339 u122 122),Z2375,Z3524⟩,⟨Z700,Z1592,(R (R Z2593 u116 116) u122 122),Z3773⟩,⟨Z925,(R u37 Z1879 37),(R u120 Z2899 120),(R Z3921 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨⟨Z286,Z4064,Z286,Z286⟩,(R u85 Z1170 85),(R (R Z2166 u108 108) u122 122),(R Z3313 u96 96)⟩,⟨(R (R Z534 u12 12) u15 15),Z1428,(R u79 Z2415 79),Z3614⟩,⟨(R u79 Z770 79),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3996,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1036,(R u101 Z1996 101),(R u121 Z3132 121)⟩,⟨⟨Z400,Z4116,Z400,Z400⟩,(R u120 Z1227 120),Z2276,Z3352⟩,⟨Z558,(R u85 Z1481 85),(R (R Z2459 u46 46) u64 64),Z3665⟩,⟨(R u79 Z810 79),Z1758,(R u120 Z2793 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4021,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u100 Z2048 100),Z3199⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,Z1288,Z2361,Z3491⟩,⟨(R u79 Z647 79),(R Z1548 u96 96),Z2545,Z3719⟩,⟨Z897,(R u100 Z1845 100),(R u120 Z2841 120),Z3902⟩⟩,⟨⟨⟨Z179,Z4041,Z179,Z179⟩,Z1128,(R u121 Z2093 121),Z3246⟩,⟨⟨Z496,Z4158,Z496,Z496⟩,(R (R Z1363 u28 28) u59 59),Z2379,Z3557⟩,⟨Z715,(R u79 Z1598 79),Z2610,Z3780⟩,⟨Z932,(R u101 Z1891 101),(R u120 (R Z2907 u116 116) 120),(R Z3926 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,Z1958,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z293,Z4088,Z293,Z293⟩,(R u32 Z1187 32),Z2188,Z3321⟩,⟨(R u79 Z543 79),Z1435,Z2420,Z3619⟩,⟨(R u79 Z774 79),Z1732,(R u101 (R u85 Z2736 85) 101),Z3830⟩⟩,⟨⟨⟨Z87,Z4004,Z87,Z87⟩,(R Z1040 u116 116),(R u101 Z2000 101),(R u121 Z3144 121)⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3424⟩,⟨Z612,(R u85 Z1488 85),(R Z2482 u108 108),Z3689⟩,⟨Z821,Z1785,Z2797,Z3879⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,(R u21 Z1083 21),(R u120 Z2053 120),(R Z3206 u122 122)⟩,⟨⟨Z476,Z4141,Z476,Z476⟩,(R (R Z1313 u30 30) u58 58),Z2367,Z3508⟩,⟨(R u79 Z657 79),Z1553,Z2557,Z3735⟩,⟨Z903,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2851,Z3909⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4049,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1133 21),(R u121 Z2106 121),(R Z3262 u123 123)⟩,⟨⟨Z500,(R Z4165 u60 60),Z500,Z500⟩,(R Z1367 u59 59),Z2383,Z3568⟩,⟨Z720,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2618 u59 59),Z3786⟩,⟨Z941,(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2911 u116 116) 120),(R Z3931 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3960,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1010 u28 28),(R u37 Z1969 37),Z3105⟩,⟨⟨(R u79 Z334 79),(R Z4097 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1199 32),(R Z2196 u59 59),Z3326⟩,⟨Z547,(R Z1442 u96 96),(R u79 Z2426 79),Z3639⟩,⟨(R u32 Z791 32),(R u100 Z1750 100),Z2753,Z3841⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4012 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),Z2026,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1256,(R u101 Z2316 101),Z3445⟩,⟨(R Z616 u108 108),Z1532,(R Z2487 u108 108),Z3707⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1798 100),Z2824,Z3883⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4031 u60 60),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u85 Z1105 85),(R u120 Z2057 120),Z3211⟩,⟨⟨(R Z480 u12 12),Z4147,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1331,Z2371,Z3515⟩,⟨Z672,(R u32 Z1560 32),(R Z2565 u58 58),Z3762⟩,⟨Z921,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2888 120),Z3916⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4055,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1156 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3293⟩,⟨Z504,(R Z1389 u123 123),Z2390,Z3574⟩,⟨(R u79 Z755 79),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z2641 u116 116) u123 123),Z3792⟩,⟨Z956,(R u37 Z1909 37),(R u57 Z2926 57),(R Z3935 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨Z262,Z4060,Z262,Z262⟩,(R u85 Z1167 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3302⟩,⟨Z528,Z1422,(R u79 Z2412 79),Z3589⟩,⟨(R u79 Z766 79),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2668 u36 36) u56 56) u60 60),Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1020,(R u101 Z1986 101),(R u57 Z3118 57)⟩,⟨⟨Z378,Z4102,Z378,Z378⟩,Z1220,(R (R Z2220 u108 108) u123 123),Z3337⟩,⟨(R u79 Z555 79),(R u21 Z1467 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3651⟩,⟨(R u79 Z805 79),Z1755,(R u120 Z2790 120),Z3870⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),(R u120 Z2045 120),Z3187⟩,⟨⟨(R u65 Z449 65),Z4133,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1277 121),Z2356,Z3456⟩,⟨(R (R Z642 u5 5) u15 15),Z1545,Z2537,Z3715⟩,⟨Z883,Z1809,(R u120 Z2838 120),Z3899⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4037,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1110 85),(R u57 Z2076 57),(R Z3237 u59 59)⟩,⟨⟨Z491,Z4153,Z491,Z491⟩,(R Z1340 u122 122),Z2376,Z3525⟩,⟨Z704,(R u79 Z1595 79),Z2594,Z3775⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),(R u120 Z2900 120),(R Z3922 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨⟨Z287,Z4082,Z287,Z287⟩,(R u85 Z1171 85),(R (R Z2167 u108 108) u122 122),Z3317⟩,⟨(R u79 Z539 79),Z1429,Z2416,Z3615⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1037 u116 116),(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨⟨Z401,Z4117,Z401,Z401⟩,(R Z1229 u96 96),(R u37 Z2291 37),Z3399⟩,⟨Z597,(R u85 Z1482 85),(R (R Z2460 u44 44) u64 64),Z3666⟩,⟨(R u79 Z812 79),Z1763,(R u120 Z2794 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u120 (R u100 Z2049 100) 120),Z3200⟩,⟨⟨Z465,(R Z4138 u60 60),Z465,Z465⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2362,Z3495⟩,⟨(R u79 Z648 79),(R Z1549 u96 96),Z2547,Z3721⟩,⟨Z898,(R u100 Z1848 100),(R u120 Z2842 120),Z3905⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4045,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1129,(R u121 Z2096 121),(R Z3258 u123 123)⟩,⟨⟨Z497,Z4159,Z497,Z497⟩,(R (R Z1364 u28 28) u59 59),Z2380,Z3563⟩,⟨Z717,(R u79 Z1599 79),Z2613,Z3782⟩,⟨Z933,(R u101 Z1894 101),(R u120 (R Z2908 u116 116) 120),(R Z3927 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,(R u37 Z1959 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z297 u69 69),Z4090,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u32 Z1190 32),(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨(R u79 Z544 79),Z1436,(R u79 Z2421 79),Z3620⟩,⟨(R u79 Z775 79),(R Z1734 u36 36),(R u101 (R u85 Z2742 85) 101),Z3833⟩⟩,⟨⟨⟨Z88,Z4007,Z88,Z88⟩,(R Z1041 u116 116),Z2009,(R u121 Z3150 121)⟩,⟨⟨Z405,Z4123,Z405,Z405⟩,(R u57 Z1245 57),(R u101 Z2310 101),Z3427⟩,⟨(R Z613 u108 108),(R u85 Z1490 85),(R Z2483 u108 108),Z3690⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1788 u36 36),Z2804,Z3880⟩⟩,⟨⟨⟨Z147,Z4027,Z147,Z147⟩,(R u21 Z1086 21),(R u120 (R u100 Z2054 100) 120),(R Z3207 u122 122)⟩,⟨⟨Z477,Z4143,Z477,Z477⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2368,Z3509⟩,⟨(R u79 Z660 79),(R u32 Z1554 32),Z2560,Z3756⟩,⟨Z904,(R (R u100 Z1866 100) u108 108),Z2852,Z3910⟩⟩,⟨⟨⟨Z184,Z4051,Z184,Z184⟩,(R u21 Z1140 21),(R u121 Z2109 121),(R Z3263 u123 123)⟩,⟨⟨Z501,(R Z4166 u60 60),Z501,Z501⟩,Z1369,Z2385,Z3569⟩,⟨Z721,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2619 u59 59),Z3787⟩,⟨Z944,Z1905,(R u57 Z2923 57),(R Z3932 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1011 u28 28),(R u37 Z1970 37),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z335 79),(R Z4098 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1205 u56 56),Z2207,Z3327⟩,⟨Z548,(R Z1446 u96 96),(R u79 Z2427 79),Z3642⟩,⟨Z792,(R u100 Z1751 100),Z2770,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4013,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1061 85),(R (R Z2034 u36 36) u56 56),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3446⟩,⟨(R Z617 u108 108),Z1533,Z2488,Z3708⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1799 100),Z2826,Z3885⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,(R u85 Z1106 85),Z2064,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z481 u12 12),Z4148,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1336 u122 122),Z2372,Z3517⟩,⟨(R (R Z694 u30 30) u46 46),(R u32 Z1562 32),(R (R Z2588 u116 116) u122 122),Z3763⟩,⟨Z922,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 Z2893 120),Z3917⟩⟩,⟨⟨⟨Z188,Z4056,Z188,Z188⟩,(R u85 Z1157 85),(R (R Z2139 u44 44) u46 46),(R u120 Z3295 120)⟩,⟨Z505,(R Z1390 u123 123),Z2394,Z3575⟩,⟨(R u79 Z760 79),Z1659,(R (R Z2642 u116 116) u123 123),Z3793⟩,⟨Z959,(R u37 Z1911 37),(R u57 Z2927 57),(R (R Z3937 u12 12) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,Z971,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨Z284,(R Z4062 u60 60),Z284,Z284⟩,(R u85 Z1168 85),Z2161,(R u120 Z3304 120)⟩,⟨Z532,Z1423,Z2413,Z3591⟩,⟨(R u79 Z767 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2672 u36 36) u56 56) u60 60),Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3991,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1023,(R u101 Z1987 101),(R u57 Z3124 57)⟩,⟨⟨Z392,Z4114,Z392,Z392⟩,(R u120 Z1221 120),(R (R Z2221 u108 108) u123 123),Z3339⟩,⟨(R u79 Z556 79),(R Z1470 u30 30),(R (R Z2457 u44 44) u46 46),Z3661⟩,⟨(R u79 Z807 79),Z1756,(R u120 Z2791 120),Z3871⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1069 85),Z2046,Z3192⟩,⟨⟨(R u65 Z450 65),Z4134,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1280 121),Z2358,Z3458⟩,⟨(R (R Z644 u5 5) u15 15),Z1546,Z2541,Z3716⟩,⟨Z894,Z1811,(R u120 Z2839 120),Z3900⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4039,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1111 85),(R u57 Z2080 57),Z3240⟩,⟨⟨Z492,(R Z4156 u60 60),Z492,Z492⟩,Z1341,Z2377,Z3545⟩,⟨Z706,(R u79 Z1596 79),Z2600,Z3776⟩,⟨Z929,(R u101 Z1889 101),(R u120 Z2905 120),(R Z3923 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,Z983,(R u101 Z1939 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z288,Z4084,Z288,Z288⟩,Z1180,(R (R Z2169 u108 108) u122 122),Z3318⟩,⟨Z541,Z1430,(R u79 Z2417 79),Z3616⟩,⟨(R u79 Z772 79),Z1712,(R u37 (R u21 Z2719 21) 37),Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1038 u116 116),(R u101 Z1998 101),(R u121 Z3138 121)⟩,⟨⟨Z402,Z4119,Z402,Z402⟩,Z1235,(R u37 Z2296 37),Z3410⟩,⟨Z603,(R u85 Z1484 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3668⟩,⟨Z814,Z1765,(R u120 Z2795 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1079 21),(R u100 Z2050 100),Z3204⟩,⟨⟨Z466,Z4139,Z466,Z466⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2365,Z3500⟩,⟨Z651,(R Z1550 u96 96),Z2548,Z3722⟩,⟨Z899,(R u100 Z1851 100),Z2849,Z3907⟩⟩,⟨⟨⟨Z181,(R Z4047 u60 60),Z181,Z181⟩,(R u21 Z1130 21),(R u121 Z2100 121),(R Z3259 u123 123)⟩,⟨⟨Z498,Z4160,Z498,Z498⟩,(R (R Z1365 u28 28) u59 59),Z2381,Z3564⟩,⟨Z718,(R Z1601 u96 96),(R Z2615 u59 59),Z3783⟩,⟨Z934,(R u101 Z1895 101),(R u120 Z2909 120),(R Z3929 u12 12)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3958 u60 60),Z35,Z35⟩,Z990,(R u37 Z1960 37),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R Z298 u69 69),Z4091,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1193 32),(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨(R u79 Z545 79),Z1440,(R u79 Z2424 79),Z3632⟩,⟨(R u79 Z776 79),(R Z1735 u36 36),(R u101 (R u85 Z2745 85) 101),Z3835⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4008,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1052 21),Z2011,Z3155⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1248 57),(R u101 Z2311 101),Z3428⟩,⟨(R Z614 u108 108),(R u85 Z1493 85),(R Z2484 u108 108),Z3691⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1796 100),Z2806,Z3881⟩⟩,⟨⟨⟨Z153,Z4028,Z153,Z153⟩,(R u85 Z1103 85),(R u100 Z2055 100),(R Z3209 u122 122)⟩,⟨⟨Z478,(R Z4145 u60 60),Z478,Z478⟩,Z1325,Z2369,Z3510⟩,⟨(R Z669 u69 69),(R u32 Z1557 32),(R Z2562 u58 58),Z3758⟩,⟨Z906,(R (R u100 Z1867 100) u116 116),Z2858,Z3911⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4052,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1142 21),Z2112,Z3291⟩,⟨⟨Z502,Z4167,Z502,Z502⟩,Z1372,Z2387,Z3570⟩,⟨Z723,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2636,Z3789⟩,⟨Z945,(R u37 Z1906 37),(R u57 Z2924 57),(R Z3933 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3983,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1013 u28 28),(R u37 Z1971 37),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z343 79),Z4099,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1214,Z2214,Z3328⟩,⟨(R u79 Z550 79),(R u21 Z1458 21),(R u79 Z2428 79),Z3644⟩,⟨(R u32 Z793 32),(R u100 Z1752 100),Z2771,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4014,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R u100 Z2042 100),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4130 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3447⟩,⟨Z618,Z1536,(R u57 Z2490 57),Z3710⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1800 100),(R Z2829 u56 56),Z3886⟩⟩,⟨⟨⟨Z173,Z4033,Z173,Z173⟩,(R u85 Z1107 85),(R u57 Z2067 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z486,Z4149,Z486,Z486⟩,(R Z1337 u122 122),Z2373,Z3519⟩,⟨(R (R Z695 u30 30) u46 46),Z1571,(R (R Z2589 u116 116) u122 122),Z3764⟩,⟨Z923,(R u37 Z1873 37),(R u120 Z2894 120),(R Z3918 u12 12)⟩⟩,⟨⟨⟨Z247,Z4057,Z247,Z247⟩,(R u85 Z1158 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3296⟩,⟨Z506,(R Z1391 u123 123),Z2399,Z3577⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2644 u116 116) u123 123),Z3794⟩,⟨Z967,(R u37 Z1912 37),(R u57 Z2928 57),(R Z3938 u12 12)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
