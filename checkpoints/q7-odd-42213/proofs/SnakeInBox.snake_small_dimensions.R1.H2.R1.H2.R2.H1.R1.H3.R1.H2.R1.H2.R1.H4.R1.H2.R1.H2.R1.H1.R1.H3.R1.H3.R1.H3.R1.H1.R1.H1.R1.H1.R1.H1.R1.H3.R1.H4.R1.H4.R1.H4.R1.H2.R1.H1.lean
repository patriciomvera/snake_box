import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 11342766245) (lf 1794243) (lf 8855504637150434525356)) (node (node (lf 95117487743109) (lf 16644595832) (lf 95117487743109) (lf 95117487743109)) (lf 7583703087) (lf 1794259) (lf 2040053)) (node (lf 47832446984211) (lf 1531963) (lf 15101321435) (lf 141303956250849)) (node (lf 999903581619568782) (lf 1597507) (lf 131407143526599) (lf 3277151))) (node (node (node (lf 873787397950718084) (lf 1376323) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433773) (lf 1695823) (lf 16040714415)) (node (node (lf 13892706439) (lf 136354475212896) (lf 13892706439) (lf 13892706439)) (lf 3691421747) (lf 1761367) (lf 8389615707)) (node (lf 2147663892) (lf 16845856923) (lf 53332690051153) (lf 3277079)) (node (lf 15100813457) (lf 13758931077) (lf 7584161893) (lf 3219847))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 8781650092566125265038) (lf 141303419363505)) (node (node (lf 1543675923) (lf 16644923512) (lf 1543675923) (lf 1543675923)) (lf 32988906012692) (lf 999917878962077846) (lf 68727664771132)) (node (lf 33537319477275) (lf 95509714816837451367415836) (lf 6913040483) (lf 3260715)) (node (lf 10773348923200854310916) (lf 127008023044231) (lf 1117024664621449384) (lf 131951059927056))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 123709085573265) (lf 811059)) (node (lf 3556941829) (lf 34088551858198) (lf 1126021967331868826) (lf 16846282975)) (node (lf 846764701413179532) (lf 1432179320012849198) (lf 9003074085041039229092) (lf 3195211)) (node (lf 56628540137479) (lf 57179973910536) (lf 68726792429613) (lf 131951865233436)))) (node (node (node (node (lf 548871) (lf 15436374118) (lf 548871) (lf 548871)) (lf 128104447402121) (lf 6241787981) (lf 62129856897103)) (node (node (lf 112711552868493) (lf 125358687682646) (lf 112711552868493) (lf 112711552868493)) (lf 11216124826914795126800) (lf 14698569875) (lf 16980549813)) (node (lf 14429642899) (lf 8254890043) (lf 15101321431) (lf 3195139)) (node (lf 2214830097) (lf 811075) (lf 1071984270166999206) (lf 3178861))) (node (node (node (lf 2483101701) (lf 15302197348) (lf 2483101701) (lf 2483101701)) (lf 1433763) (lf 6375989319) (lf 62129856946225)) (node (node (lf 44533509398541) (lf 15772450916) (lf 44533509398541) (lf 44533509398541)) (lf 3691405331) (lf 51682885648454) (lf 16980599003)) (node (lf 1269787) (lf 4094124061) (lf 53332622835744) (lf 3195173)) (node (lf 303139) (lf 1630279) (lf 136904835916005) (lf 10939924496))) (node (node (node (lf 1543577607) (lf 131953475846196) (lf 1543577607) (lf 1543577607)) (lf 11879686309) (lf 62128917192783) (lf 141303419314353)) (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 12148170917) (lf 136904298930391) (lf 141304224653501)) (node (lf 88521223397525) (lf 103915996946589) (lf 59930162520101) (lf 3211569)) (node (lf 125905692598437) (lf 1035945575395639430) (lf 876643) (lf 10940022812))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 132505178579089) (lf 2007267)) (node (lf 12147925139) (lf 12819292311) (lf 68725987057741) (lf 140754267390142)) (node (lf 14966595739) (lf 12819292335) (lf 9003074085041038983332) (lf 3342667)) (node (lf 96218610196615) (lf 876621) (lf 110016824868412175078228012) (lf 1376419)))) (node (node (node (node (lf 1204357) (lf 16107044899) (lf 1204357) (lf 1204357)) (lf 15637815465) (lf 7315628109) (lf 16175194343)) (node (node (lf 918828892453707908) (lf 131955757547606) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 14564237461) (lf 2039929)) (node (lf 14429905047) (lf 12819341499) (lf 14967070935) (lf 3293443)) (node (lf 53328528777233) (lf 1859779) (lf 1908841) (lf 3211631))) (node (node (node (lf 4630814725) (lf 16107503728) (lf 4630814725) (lf 4630814725)) (lf 1925307) (lf 14966989007) (lf 508967238281003088)) (node (node (lf 114910844559501) (lf 15435915366) (lf 114910844559501) (lf 114910844559501)) (lf 12550856883) (lf 423386199232135190) (lf 16846119099)) (node (lf 12550643867) (lf 4094074909) (lf 141302345441441) (lf 3211559)) (node (lf 1351843) (lf 5839052807) (lf 136904835915945) (lf 9664225296))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 62128917192781) (lf 8892402629997261095088)) (node (lf 12013756563) (lf 12148056213) (lf 6376104027) (lf 1153060609606910140)) (node (lf 103914386186381) (lf 851282596235411612) (lf 486445941139456036) (lf 3326271)) (node (lf 99517413499013) (lf 7047012361) (lf 1925347) (lf 10469531676))) (node (node (node (lf 73733) (lf 15435874371) (lf 73733) (lf 73733)) (lf 12819226791) (lf 1080978823360118928) (lf 2056403)) (node (lf 12147925125) (lf 12282405033) (lf 12839366271999406604316) (lf 17249050865)) (node (lf 10403111055) (lf 4228358177) (lf 495453140528414790) (lf 3178845)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 139104396091597) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 876589) (lf 15906480325) (lf 16175194287)) (node (node (lf 11745239183) (lf 126458870415456) (lf 11745239183) (lf 11745239183)) (lf 1080961229026328744) (lf 134154915823764) (lf 17249018073)) (node (lf 1543675913) (lf 12819325107) (lf 14967038159) (lf 3326221)) (node (lf 794657) (lf 6778560517) (lf 66528037642343) (lf 3309935))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 10000375941) (lf 10000375941)) (lf 4094042157) (lf 16040714439) (lf 132507192107241)) (node (node (lf 7674638256168252850316) (lf 138553901154406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 122609976533143) (lf 68727731888189)) (node (lf 14698111123) (lf 8389107741) (lf 1153045214564843680) (lf 3326247)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 136905372803241) (lf 125353990062096))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 7583965201) (lf 1007715)) (node (lf 1946329107) (lf 34638307680279) (lf 16846151899) (lf 17249034431)) (node (lf 6936696433977169445004) (lf 1135011022027194524) (lf 130307766132933) (lf 3293509)) (node (lf 8412490009117514285188) (lf 43985163288584) (lf 62129722662989) (lf 125354795368476))) (node (node (node (lf 92368171745412) (lf 1597547) (lf 92368171745412) (lf 92368171745412)) (lf 16040452239) (lf 6107619411) (lf 1728691)) (node (lf 5838659603) (lf 12215287976) (lf 53332690001999) (lf 17248952545)) (node (lf 14966513807) (lf 4161241120) (lf 495452590436827174) (lf 3293533)) (node (lf 127005875298439) (lf 1925325) (lf 139104127590573) (lf 1597603))))) (node (node (node (node (node (lf 155653) (lf 15301640227) (lf 155653) (lf 155653)) (lf 11879653543) (lf 1053962173398220994) (lf 9298240007368015970476)) (node (node (lf 112709673787525) (lf 16912449603) (lf 112709673787525) (lf 112709673787525)) (lf 3288702993) (lf 1728659) (lf 16712114357)) (node (lf 47832446984199) (lf 4228358203) (lf 15101321435) (lf 1157563659344281824)) (node (lf 999903581619536014) (lf 565315) (lf 127008828350631) (lf 3293535))) (node (node (node (lf 1089541) (lf 1597608) (lf 1089541) (lf 1089541)) (lf 1417379) (lf 5436465223) (lf 8855513644349823500462)) (node (node (lf 113811198697607) (lf 138553498501216) (lf 113811198697607) (lf 113811198697607)) (lf 3959857203) (lf 52232641470535) (lf 8389615675)) (node (lf 1476558856) (lf 9224227824150620029082) (lf 53332690051105) (lf 3195163)) (node (lf 123705863938193) (lf 125907840311429) (lf 8121032805) (lf 3277179))) (node (node (node (lf 13221798021) (lf 126455917625396) (lf 13221798021) (lf 13221798021)) (lf 4094009357) (lf 1712209) (lf 141303419347177)) (node (node (lf 3422724115) (lf 16912449643) (lf 3422724115) (lf 3422724115)) (lf 29140413874196) (lf 999917328870719638) (lf 563017030879117372)) (node (lf 51129237020685) (lf 103916399665309) (lf 15504023779) (lf 3309867)) (node (lf 10773348927598900822020) (lf 1035945575865442498) (lf 1925227) (lf 136349106503696))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 132505178595473) (lf 679987)) (node (lf 10182836931262867980292) (lf 30239925518358) (lf 68725987057755) (lf 16846282943)) (node (lf 10805797015) (lf 12819325111) (lf 8707908163813707907236) (lf 3244363)) (node (lf 10846928735012479320070) (lf 647245) (lf 68726792233005) (lf 136349911810076)))) (node (node (node (node (lf 548883) (lf 1925155) (lf 548883) (lf 548883)) (lf 11879653541) (lf 7315529805) (lf 62129856897071)) (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 97318524493969) (lf 14564352197) (lf 2007269)) (node (lf 118209782145171) (lf 4228341811) (lf 15101321423) (lf 3227907)) (node (lf 270365) (lf 1614019) (lf 1044962122311188646) (lf 3244397))) (node (node (node (lf 4630585349) (lf 15436415078) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 7449731143) (lf 62129856716849)) (node (node (lf 44533509398537) (lf 131956697071716) (lf 44533509398537) (lf 44533509398537)) (lf 12282405043) (lf 51682885648406) (lf 16980598971)) (node (lf 1270064576834273307) (lf 8389107771) (lf 53332488618016) (lf 3227941)) (node (lf 319523) (lf 5839118407) (lf 128108608659625) (lf 11275468816))) (node (node (node (lf 2617319431) (lf 136351522422836) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 53331750412305) (lf 141303419117745)) (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 16711950553) (lf 1153060609606975724)) (node (lf 103914654638235) (lf 139100905971885) (lf 55531981545509) (lf 3326257)) (node (lf 99517145063557) (lf 5436399685) (lf 1007723) (lf 11275567132))) (node (node (node (lf 1140924423) (lf 15033983072) (lf 1140924423) (lf 1140924423)) (lf 11879702695) (lf 132506252353681) (lf 2007251)) (node (lf 99516339626117) (lf 12282290327) (lf 53332555702301) (lf 140753462083774)) (node (lf 12819112087) (lf 1564855) (lf 1892455) (lf 3211601)) (node (lf 127005338443943) (lf 647235) (lf 139104396091621) (lf 12080021539)))) (node (node (node (node (lf 1335429) (lf 16107462768) (lf 1335429) (lf 1335429)) (lf 15637749897) (lf 14027432133) (lf 132507192058063)) (node (node (lf 9731956871) (lf 136353804124246) (lf 9731956871) (lf 9731956871)) (lf 132503030833321) (lf 16443449493) (lf 17249018101)) (node (lf 118209782145159) (lf 12685107379) (lf 14967070935) (lf 3326211)) (node (lf 6509830173) (lf 1613893) (lf 62129454243941) (lf 3244399))) (node (node (node (lf 9463472261) (lf 16644374648) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 16040730831) (lf 508967238281003056)) (node (node (lf 6493974569610265067656) (lf 15772467302) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282388627) (lf 122610110881991) (lf 2072701)) (node (lf 14698127515) (lf 8389107765) (lf 1153045214564909264) (lf 3227943)) (node (lf 1368227) (lf 6912794631) (lf 136905372803301) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 117659958689846) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 53331750395921) (lf 9445818464107209818288)) (node (lf 14161240211) (lf 103915996881045) (lf 6376087635) (lf 1139548161054703804)) (node (lf 88521223348365) (lf 1135011022429913260) (lf 468429893160960036) (lf 3350935)) (node (lf 125906229502117) (lf 7047094341) (lf 2056427) (lf 13087506460))) (node (node (node (lf 139273) (lf 15436636262) (lf 139273) (lf 139273)) (lf 11745419407) (lf 1080987069898670224) (lf 2056371)) (node (lf 810733704834072708) (lf 16711606453) (lf 12839492372788972978204) (lf 17249050849)) (node (lf 12819062935) (lf 4228259873) (lf 495453140528414758) (lf 3195229)) (node (lf 100617059360903) (lf 1695949) (lf 139104396091565) (lf 548899)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (lf 876591) (lf 13758931085) (lf 132507191861423)) (node (node (lf 13892722831) (lf 15033262176) (lf 13892722831) (lf 13892722831)) (lf 1080961229026295952) (lf 1098997070428668052) (lf 16712016089)) (node (lf 2214780937) (lf 12819325083) (lf 1827031) (lf 3227925)) (node (lf 6509830161) (lf 55530505150469) (lf 7584161895) (lf 3342703))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 3288702989) (lf 13893165199) (lf 141303419363565)) (node (node (lf 7674638256168252850312) (lf 16107044971) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661834789) (lf 999917878962176198) (lf 68726792364093)) (node (lf 14698373275) (lf 68723570810925) (lf 9445746397715736690848) (lf 3162411)) (node (lf 55528894341157) (lf 127008023109831) (lf 1117024664621465828) (lf 126453501706256))) (node (node (node (lf 10134610055) (lf 12214689846) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488437388) (lf 62128917192721) (lf 1007699)) (node (lf 3556941843) (lf 30239992635415) (lf 14967070875) (lf 17248936159)) (node (lf 720662262378037388) (lf 1564735) (lf 128108474179749) (lf 3342661)) (node (lf 8412526040113556504708) (lf 468418346409820168) (lf 68727060930637) (lf 126454307012636))) (node (node (node (lf 1155085) (lf 16107044931) (lf 1155085) (lf 1155085)) (lf 8781505959783715618958) (lf 5839151123) (lf 1126034062429536434)) (node (lf 3691175943) (lf 16644489396) (lf 1576312652513886286) (lf 141304224751857)) (node (lf 855771900466610318) (lf 34088887386144) (lf 131407277777095) (lf 3342685)) (node (lf 6715398561535624495238) (lf 1695939) (lf 130307497500845) (lf 14362001443))))) (node (node (node (node (node (lf 548869) (lf 15302156388) (lf 548869) (lf 548869)) (lf 11342766217) (lf 1679437) (lf 9298226494919463764140)) (node (node (lf 95118293082253) (lf 16913031292) (lf 95118293082253) (lf 95118293082253)) (lf 7583703085) (lf 14698602707) (lf 16980549861)) (node (lf 10256777044238822162438) (lf 4094124083) (lf 123710025162959) (lf 3162371)) (node (lf 999903581216882830) (lf 581699) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 872488965) (lf 14362673238) (lf 872488965) (lf 872488965)) (lf 1532077) (lf 6376005711) (lf 1974385)) (node (node (lf 13892968591) (lf 126459138850916) (lf 13892968591) (lf 13892968591)) (lf 3557187603) (lf 52232641470487) (lf 13946297033705294348346)) (node (lf 2147663880) (lf 1548349) (lf 53332555735073) (lf 3277083)) (node (lf 123156108116112) (lf 15369543813) (lf 8121098345) (lf 85771570872336))) (node (node (node (lf 7231862348606289805445) (lf 12080472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 6510223439) (lf 141303419347121)) (node (node (lf 3025491222364862709779) (lf 16913358972) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 32988905898004) (lf 15101272279) (lf 68726725247036)) (node (lf 2213753419977885646860) (lf 139100906021045) (lf 8634112179769926238370) (lf 3326251)) (node (lf 99517413531813) (lf 963883583311200390) (lf 893035) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 132506252353741) (lf 67076786634802)) (node (lf 99516339626131) (lf 34088551759894) (lf 53332555816989) (lf 140754267521246)) (node (lf 10805797007) (lf 1564859) (lf 9003056068993060733092) (lf 3260747)) (node (lf 10847144907794593103878) (lf 630851) (lf 110016382146554406048989228) (lf 138548935098396)))) (node (node (node (node (lf 9518817198302440767492) (lf 1335403) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11342749833) (lf 6241755205) (lf 13503521126143666798638)) (node (node (lf 112710479093893) (lf 14362173526) (lf 112710479093893) (lf 112710479093893)) (lf 132503030849705) (lf 14161584277) (lf 16443547829)) (node (lf 12282159239) (lf 4228341787) (lf 15101321423) (lf 3252619)) (node (lf 6509830173) (lf 1630403) (lf 1071984270166769830) (lf 3309933))) (node (node (node (lf 2483200005) (lf 1376363) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 7449862223) (lf 62129722695729)) (node (node (lf 2951695242168969035784) (lf 136354743648356) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12550840499) (lf 47834259308566) (lf 2056411)) (node (lf 1270064576834265106) (lf 68723570860085) (lf 123710025179297) (lf 3309861)) (node (lf 417827) (lf 6912860231) (lf 136905372803303) (lf 98965710602256))) (node (node (node (lf 4764803079) (lf 138550545711156) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 6510223437) (lf 9445818464107210014928)) (node (lf 14161191059) (lf 12685058213) (lf 136354476007638) (lf 9445872513900345131196)) (node (lf 86322065875085) (lf 139100905971869) (lf 59930162274341) (lf 3277117)) (node (lf 125906229469349) (lf 4765294601) (lf 1941739) (lf 98966515908636))) (node (node (node (lf 1140924423) (lf 15301640259) (lf 1140924423) (lf 1140924423)) (lf 12819243183) (lf 1080987069898670284) (lf 2007219)) (node (lf 10537312389) (lf 105015642742935) (lf 68725987057693) (lf 137454927200446)) (node (lf 14966595735) (lf 1564847) (lf 56631493189671) (lf 3293521)) (node (lf 100616656707719) (lf 745539) (lf 132507057823949) (lf 12080930868)))) (node (node (node (node (lf 1597573) (lf 16643981347) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 15906513101) (lf 132507192058031)) (node (node (lf 96216999387271) (lf 138552827412566) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 134154915823812) (lf 16712114409)) (node (lf 963870385950048390) (lf 12685107355) (lf 1827035) (lf 3350935)) (node (lf 270353) (lf 6778626117) (lf 66527500755045) (lf 3260783))) (node (node (node (lf 11074084997) (lf 16912810108) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 14027448463) (lf 508967238012370992)) (node (node (lf 7674566190327676371080) (lf 131956831289446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824083) (lf 119311441649815) (lf 68727732019293)) (node (lf 120407060603027) (lf 4094009373) (lf 1013431976446263456) (lf 3260711)) (node (lf 1466531) (lf 56630687948871) (lf 132506789388457) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 7584096337) (lf 9445818464106941382832)) (node (lf 7748434236364146507923) (lf 9002857884217955877012) (lf 8255168603) (lf 1153060609204256956)) (node (lf 103914654638229) (lf 1135011022429913244) (lf 486444291670442020) (lf 3178821)) (node (lf 125906229436549) (lf 5436383241) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 92918464454791) (lf 876611) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 1080987069898653840) (lf 1859795)) (node (lf 1237015) (lf 16711606441) (lf 1826911) (lf 17249018097)) (node (lf 14966546583) (lf 4094042145) (lf 468430992672604198) (lf 3244381)) (node (lf 127005875364007) (lf 1679555) (lf 132507057627309) (lf 1597475)))) (node (node (node (node (lf 1335443) (lf 12080971828) (lf 1335443) (lf 1335443)) (lf 876603) (lf 15906480269) (lf 16040911055)) (node (node (lf 113811198713999) (lf 15772418144) (lf 113811198713999) (lf 113811198713999)) (lf 1080961228892078224) (lf 134154513055892) (lf 1153058410180968664)) (node (lf 2214764553) (lf 16845889723) (lf 1827023) (lf 3277077)) (node (lf 10805813393) (lf 11953940561512599404548) (lf 8121032807) (lf 3252619))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 16040845519) (lf 141303419363561)) (node (node (lf 7674638256168252833928) (lf 16108052592) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661720085) (lf 999917878962176150) (lf 68727664902236)) (node (lf 981886983818403986) (lf 68723570810909) (lf 1153045214162190496) (lf 3195179)) (node (lf 55528894275589) (lf 118211393151111) (lf 1080992019110461608) (lf 9664552976))) (node (node (node (lf 11208351879) (lf 15772074038) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 101553901350691461298487312) (lf 1007667)) (node (lf 1946329093) (lf 34638307581975) (lf 14698569883) (lf 17248936127)) (node (lf 846764701413228692) (lf 4228341815) (lf 130307497435301) (lf 3293511)) (node (lf 1368103) (lf 57179302821896) (lf 68727060930605) (lf 10469859356))) (node (node (node (lf 9887797121270329483268) (lf 16107724912) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 12470404365078690807826) (lf 16980582645)) (node (lf 5838659591) (lf 16644489384) (lf 1576312102422495310) (lf 141304224751841)) (node (lf 999887088542466190) (lf 4161142816) (lf 131407277777063) (lf 3211615)) (node (lf 8486285992611741450374) (lf 1794255) (lf 139104127393965) (lf 14362632278))))) (node (node (node (node (node (lf 155655) (lf 15435874339) (lf 155655) (lf 155655)) (lf 15637749927) (lf 5436448837) (lf 1957999)) (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 7583703057) (lf 14430134419) (lf 2072821)) (node (lf 12282159251) (lf 4094124059) (lf 15101321431) (lf 3187075)) (node (lf 1318945) (lf 680003) (lf 1071984270166999238) (lf 3342687))) (node (node (node (lf 1409359877) (lf 15033761888) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 7449747535) (lf 62129856946257)) (node (node (lf 1187857) (lf 15301697636) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 52232641372183) (lf 2072827)) (node (lf 2147647496) (lf 4094124085) (lf 53332622934048) (lf 3178789)) (node (lf 1335331) (lf 1026932878448541828) (lf 132506789404901) (lf 9663963152))) (node (node (node (lf 1105927) (lf 15772057652) (lf 1105927) (lf 1105927)) (lf 3984766962290204639244) (lf 7583965263) (lf 141303419314385)) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (lf 12685058227) (lf 16711885015) (lf 139105067180221)) (node (lf 3394471143134332141580) (lf 139100906021021) (lf 1876069) (lf 3178801)) (node (lf 95119098552453) (lf 1035941177349128326) (lf 909419) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 14362894422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 123709085556881) (lf 2056437)) (node (lf 10537312403) (lf 12819292327) (lf 68725718605853) (lf 140754267521214)) (node (lf 12819112091) (lf 12819292335) (lf 9003074083391570215076) (lf 3293515)) (node (lf 100617059377319) (lf 745549) (lf 110016824881924623630434348) (lf 1376291)))) (node (node (node (node (lf 1106053) (lf 1925283) (lf 1106053) (lf 1106053)) (lf 15637749925) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 112711552966797) (lf 15772336214) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849681) (lf 16443449541) (lf 2007221)) (node (lf 14429642887) (lf 8254906427) (lf 1843423) (lf 3260675)) (node (lf 2214830097) (lf 1728707) (lf 1071983720075411622) (lf 3342701))) (node (node (node (lf 4630683653) (lf 1925288) (lf 4630683653) (lf 4630683653)) (lf 1532067) (lf 14027448519) (lf 62129722499121)) (node (node (lf 114908697043081) (lf 138553766936676) (lf 114908697043081) (lf 114908697043081)) (lf 12148170899) (lf 51682885550102) (lf 2056379)) (node (lf 10537361555) (lf 4094074925) (lf 141302345441489) (lf 3326245)) (node (lf 811043) (lf 6912925767) (lf 132506789404841) (lf 100065222246416))) (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 7583965261) (lf 9445818464107210014896)) (node (lf 10403111059) (lf 12685058197) (lf 1794139) (lf 1153060609606975676)) (node (lf 103914386186389) (lf 139100905906333) (lf 486445941139456068) (lf 3277119)) (node (lf 125905424130181) (lf 5436399625) (lf 1958123) (lf 100066027552796))) (node (node (node (lf 73735) (lf 15302418532) (lf 73735) (lf 73735)) (lf 16040468655) (lf 1008921229322190992) (lf 2056419)) (node (lf 12147990677) (lf 855784546461073558) (lf 68725718491165) (lf 17249050873)) (node (lf 14966595727) (lf 4228358193) (lf 61029808136231) (lf 3277139)) (node (lf 127005875314855) (lf 876635) (lf 132507057823917) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 483373) (lf 14027432077) (lf 16175194319)) (node (node (lf 113809185431687) (lf 125359358771296) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 118761350267028) (lf 17249018089)) (node (lf 2214780949) (lf 16845873339) (lf 14967038159) (lf 3178765)) (node (lf 6509830161) (lf 5167947781) (lf 7047274597) (lf 3285391))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 3288703013) (lf 14966972615) (lf 508966138500743216)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 118211661586583) (lf 68727732019261)) (node (lf 12550627475) (lf 8389107757) (lf 1153045214564909216) (lf 3309863)) (node (lf 1859747) (lf 56630687883271) (lf 136904835899561) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 125356540198966) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 6510223377) (lf 9445818463007429755056)) (node (lf 1220629) (lf 1499191) (lf 6376087579) (lf 17249034479)) (node (lf 103914386137229) (lf 1135011022429847708) (lf 486445941139210276) (lf 3227973)) (node (lf 6641602578041397330052) (lf 57179973926980) (lf 68727060930661) (lf 123155772080156))) (node (node (node (lf 92918464454789) (lf 1925187) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 1728595) (lf 1859763)) (node (lf 3691175955) (lf 16711590057) (lf 53332690034775) (lf 17249018081)) (node (lf 12819030159) (lf 4161241136) (lf 495453140528185382) (lf 3277149)) (node (lf 127005338427527) (lf 1794253) (lf 139104127590605) (lf 1335363)))) (node (node (node (node (lf 1597587) (lf 12215189558) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 1062963875027648652) (lf 16040911023)) (node (node (lf 11745222791) (lf 131956428636256) (lf 11745222791) (lf 11745222791)) (lf 1466419) (lf 134154915709076) (lf 2056315)) (node (lf 17593662603272) (lf 12550824091) (lf 1843297) (lf 3293461)) (node (lf 15100813469) (lf 15369609413) (lf 66528037642341) (lf 3187075))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 16040714383) (lf 132507192074449)) (node (node (lf 1204243) (lf 16643981419) (lf 1204243) (lf 1204243)) (lf 32988906012708) (lf 972895731106496662) (lf 68727664902204)) (node (lf 1286173) (lf 68723570745373) (lf 1859683) (lf 3244331)) (node (lf 10773132750418740527108) (lf 127007486173319) (lf 1117020816129425576) (lf 15771762704))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 132506252353743) (lf 811091)) (node (lf 3557007381) (lf 34088551858214) (lf 16846119067) (lf 17248805055)) (node (lf 846763051944411276) (lf 4228309039) (lf 9003074085041039229124) (lf 3162443)) (node (lf 56628540203047) (lf 57179973926920) (lf 68726792429645) (lf 15771861020))) (node (node (node (lf 86321394720901) (lf 16643981379) (lf 86321394720901) (lf 86321394720901)) (lf 3288719377) (lf 1761491) (lf 16712114405)) (node (lf 5838921751) (lf 16644473000) (lf 123710025195735) (lf 141304224686305)) (node (lf 999903581619568790) (lf 4026925088) (lf 128108608413863) (lf 3244383)) (node (lf 8486322024707295297670) (lf 1925327) (lf 9298240007368016167084) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a2352c5cb0d49 0x13e425448cd875e 0xc9436948cf876a 0x1b5433386d091a3) (w 0x1b5628b84ba8da3 0x158e2b186690ad1 0x1c1438387270381 0x19dc2c44569801a)) (q (w 0x235607f812091a7 0xb540e681c50c01 0x235e33c848d0832 0xe9a46cc6710dc9) (w 0x125424c85eb0082 0x120434386a90d96 0x2376039812491b7 0x12aa46fc65d05c1))) (q (q (w 0x39c01048e18cc6 0x238e24a84990082 0x125e24f866b092d 0x1b2c24fc6710931) (w 0xa8417048e58d0e 0x23a635386ca91cf 0x37c16048eb8d0e 0x198c477c33111db)) (q (w 0x1cd63cb873491e3 0x23ce33e86ef11d1 0x232a47ac84b109a 0x15c247bc6830d12) (w 0x17ac47548f98a82 0x1e843b048fb9052 0x23fe35386ce91fb 0x1a72480c67d0d39)))) (q (q (q (w 0xdb411949038d02 0x241e377869c920b 0x12f2484c7a10e79 0x166431a490b8a36) (w 0x243e32f84a8921b 0x12f2488c5eb0abd 0x1a9c36649138a12 0x7344548232922b)) (q (w 0x19a48bc1b1038a 0x1bcc47f491983e2 0x1c8e3d087229237 0x1b4a48ec2a10585) (w 0xa8c1b0491f8baa 0x1a0c33e884c9243 0x24962f586d09247 0xfc43a187850ecd))) (q (q (w 0x18641194927843e 0x3a401049298b9e 0x87c38a87449257 0x24b623f84988e8b) (w 0x154a497c1ed00cd 0x1a2436749318cc2 0x1a1c24c4933869a 0x205c4408020926b)) (q (w 0x24de09780209103 0xacc49cc12f01a9 0x7bc2c6493b81ce 0xd8e1b18232927b) (w 0x24fe16a86790939 0x87a4a0c6a909c1 0x1a1c48d47438e86 0x251620c864c9287))))) (q (q (q (q (w 0x4d6244813509c1 0x1226276833d0d81 0x1b12495c0f11255 0x1e7c39d49478bae) (w 0x252603e821f0e2e 0x14a24a5c6b10cf5 0x23f43c8494d88aa 0x11fc471494f87e2)) (q (w 0x1940d9838d078a 0x254e1c983d692a3 0x1b924aac2a105bd 0x1e7438549578d4e) (w 0x180a4acc00d0e7e 0x256e2af856504a6 0x25761a2834b0465 0x15424afc2a1057d))) (q (q (w 0x4cc27049618cb2 0x25962fb856092c7 0x8ca4b3c66105bd 0x15824b4c347069e) (w 0x1c54389496b839a 0x1c5615780d48e27 0x1ac44b6c2b10cf5 0x149a4b8c48512df)) (q (w 0xe341e249738332 0x25de33f869c92eb 0x25e642b85d710bd 0xa844bdc3330581) (w 0x25fe22a852a92fb 0x17d420149818332 0xe3432a864f085e 0x261607f82e49307)))) (q (q (q (w 0x261e32a824d0c99 0x1a724c4c4b30dc9 0x1bac37384b30cce 0x1a04263869c9317) (w 0x263e0cc8378931b 0xccc1bc49918666 0xbdc0cc883d1327 0xd6c13882e703f6)) (q (w 0x26341e284370dd6 0x265603281b3071a 0x265e4c98985106d 0xb9c0fd82f70332) (w 0x10dc375835b04e2 0x7740d9838d078a 0x16144ca84a100ca 0x261c30249958afe))) (q (q (w 0x10dc1e249998c9a 0x9ac10181fa9337 0x267e4cd86ea933b 0xdfa4d0c6af0465) (w 0x3fc25749a38666 0x269e2ee86be934b 0x1f424d4c1991299 0xb8a4d5c7b1033a)) (q (w 0x26be07f89ad8542 0x324d8c0f50249 0x157a385c70d0e16 0x175c35e470d8cfe) (w 0x26d6098817e9367 0x252a4dbc3250d81 0x1d143cd494b890a 0x26ee2ea86509373)))))) (q (q (q (q (q (w 0x3d409049bd8886 0x27060f58232937f 0x20c24acc959043d 0x20c24e1c19912fe) (w 0x115c29549c588aa 0x272632e82c0938f 0x272e35782b50cf5 0x1bd44e6c97f1091)) (q (w 0x274622a83d6939f 0x153a39fc73f043d 0x1d8c1f849d38cb2 0xd241a182328ec7) (w 0x275e32d86c093ab 0x23224ecc5a107ad 0x1a724edc6ef0dea 0x262633e86a71312))) (q (q (w 0x2776356851512c5 0x277e42682f71069 0x15824f0c069024d 0x80420182330bf6) (w 0x1b940fd86ad0d5e 0x262c259827105ce 0x1940d9838d0d3a 0x67405e49e38cfe)) (q (w 0x279e06882b693cb 0xc8a4f4c08504b5 0x1cc3d549eb8262 0x15824f7c12713db) (w 0x1c1400649f18bf2 0x3fc25647058e0e 0x27ce07a84ae8e0f 0x1bb24d0c5d31341)))) (q (q (q (w 0x27de35689f58a2a 0x26724fcc6a70dcd 0xd6c172499d8366 0x27f64c6897493f7) (w 0x49a4ffc25706a1 0x10dc4ab4a0180e2 0x194263838d078a 0x19f42bf869d0b0a)) (q (w 0x281626388249407 0xf62503c0d70931 0x6740b04a098726 0x28364d488309417) (w 0xb8a507c94d10bd 0x1bbc5014a1181fe 0x284e263892c9407 0xb8a50ac2f3103d))) (q (q (w 0x3fc50bc4ad0cc6 0x24b41d488251433 0x265434c82f3103e 0x24ac34181dd106a) (w 0xbdc1c681b300ca 0xe942b2492b9406 0x95c18b83569437 0x287e1b586ec943b)) (q (w 0x1df2510c0e1024d 0x25d2484c21f1212 0x4bc0ae4a2380ca 0x289e14389a2944b) (w 0x218c0c1819d0f5e 0xd6c1bc4a2990be 0x28b6143837e9457 0x33c0c0819d0f5e))))) (q (q (q (q (w 0x6645158a29022a 0x28a642f88630666 0x1b02517c0850171 0x28ce1608a318cba) (w 0x1f3c51ac4ed0a55 0xeec21b84551452 0x66442f80650876 0x37c4bd4a2990c6)) (q (w 0x28c62768a3112f7 0x131c4a84a378666 0x28dc3e789519446 0x280c43186f51452) (w 0x1a044a84a298d02 0x19c434c88e292a3 0xe344aa835b0dda 0x161403281dd0366))) (q (q (w 0x28a44a884370d02 0xeec50c87d49473 0xf1251dc1dd0752 0x242a51ec38d0942) (w 0xe8424a4a3f81ea 0x42435680210806 0xd6c28d84bd0dda 0x131c23f8a3f05ca)) (q (w 0x1f7c51d8a3d0faa 0x1940ee81b3071a 0x28e451486810b0a 0x28a4150833311da) (w 0x13d44df84bc91db 0x25443f280df1352 0x6641dd84c708fe 0x286444a4a399406)))) (q (q (q (w 0xea447689db1472 0x23b65148a0303ba 0x5840ae807f126d 0xa844bd49378922) (w 0x28e627687ca9453 0x125a51dc2950171 0x280c41a4a3d874a 0x149a51fc8ed03de)) (q (w 0x13d44a88a399472 0x131c23f82eb097a 0x66447681ef0776 0x238c3e54a41947e) (w 0x1a0403281b3071a 0x23b40f786710d32 0x290e06b849c91c7 0x1a7c50f4a458582))) (q (q (w 0x10dc2c286c1148f 0x292651f833311da 0x292e24182b30cf5 0x292427688e3143d) (w 0x10dc2c288ed147e 0x24e6073893891c7 0x207249dc4831275 0x1bb2471c92b11c6)) (q (w 0x26841198a3f86ca 0x20f450c88369493 0x77447181ef11da 0x238e1dd892b0752) (w 0x218a476c2f51069 0x23b444a81dd1432 0xea41dd88e3132a 0xbd440e48e39406))))))) (q (q (q (q (q (q (w 0x13b40c689ce932b 0x29044a887cd109a 0x24ac501838d078a 0x1942bf88e313fa) (w 0x24ae37d865491c7 0x12f24e7c13302b9 0xc7c33d49fd88fe 0x12e44cd4a038642)) (q (w 0xcec35f44b9871a 0x23f43be499b8bba 0xd4a47ec4fd07e2 0x1abc51f4a41862a) (w 0x293614387ae947f 0xd561aa822506b1 0x9c41acc98b133d 0x1941c681b303f6))) (q (q (w 0x215450c88869317 0x265c0c38538933f 0x265c4aa883c932f 0x293c4cb8852949f) (w 0x10dc21786eb06b6 0xe341d4899f078a 0xf1426588a2878b 0x77433386a70d3a)) (q (w 0x143c37243c580ca 0x262c17b83c5132f 0x293e2c2857f11c6 0x293c42a89a5110d) (w 0xea41e286e509ea 0x1614471898b05ee 0xccc35f43c58afe 0x228c44b85d7149f)))) (q (q (q (w 0x260c264889f107e 0x1ab44d089e30d3a 0x1b942e986670d3e 0xeec4c481b30a36) (w 0x262c17b81eb078a 0x160c2bf8065133a 0xd621e2c8e30b0a 0x1941c683c505ce)) (q (w 0x15821acc5850afe 0x160e2b283c58832 0x14d24c4c393092d 0x1754319498b885e) (w 0x278e0c588d4933b 0x238c06f89510fad 0x294623f849a92a3 0x294e19c818b06fd))) (q (q (w 0x7bc1d481dd133d 0x238c1ac86f7104e 0x295617b8826933f 0x295e47183590dee) (w 0xccc15089510581 0x1bbc4518a57107e 0xeec41381ef10aa 0x238c1ac86f7133e)) (q (w 0x2546330855086b3 0x267e32a84150c9d 0x12b452bc65f0ae1 0x296e22c83de94b3) (w 0x162a52ec0990175 0x29862d48a5f8a86 0x8ca531c08502c1 0x141425d4a658c3e))))) (q (q (q (q (w 0x29a6085888094cf 0x582535c50f0dd1 0x197c2ba4a6d84a2 0x29c62a1858894df) (w 0x1afa539c6070aed 0xea42c74a758bae 0x29e630386e494ef 0x12b253dc09904f5)) (q (w 0xebc2574a7d94de 0x27f626289fc94ff 0x572540c3930aa5 0x1840fd4a838262) (w 0x1b32176c27105da 0xebc4484a858bd6 0x2a261d784ac950f 0x60a545c0590b15))) (q (q (w 0x19bc3734a8d89ea 0x2a461c983e0951f 0x14f2549c45907c1 0x10740484a95882a) (w 0x1c4e389800c952f 0x2a662a185a70b15 0xd8a54dc0990305 0x8ac1ab436386d2)) (q (w 0x2a7e2a08572953b 0x18da550c6070dd9 0x15042ba4aa388b2 0xa62553c3af154b) (w 0x26c22042998492 0x2aae12880b69553 0x161a556c26f1341 0x15643654aaf8a86)))) (q (q (q (w 0x218c19c87ce9563 0x1ba430c89a09567 0xce43ed4ab58dd6 0x241455a4ab79172) (w 0x159a482c611147e 0x2aee3658ab98cde 0x268411983650dd1 0xec12881d8957b)) (q (w 0xbb60d982ec957f 0xada55fc1b1157d 0x173c31142b7836a 0xf0e1c683c28c47) (w 0x15121e3c38d078d 0xe2c1d345458722 0x7ee0d981fa874f 0x7f20ffc1b303fd))) (q (q (w 0xe341e441fd8366 0x18062e686008793 0x17fa301c5cd0c05 0x173430245ff8b9a) (w 0x7660d881d88c0b 0x76a0ebc1b103ad 0xc7c4f341db8362 0x279e3638a1c863f)) (q (w 0x179a2f4c5c50bd1 0x17142f245e78b8a 0x78e0d581e28bcb 0x11f20f2c1ab03c9) (w 0xe0c1ce447d870e 0xee61c283b8873b 0x18320dfc1a9037d 0x171c307460d8b8e)))))) (q (q (q (q (q (w 0x7060d481c08c1f 0x25920e1c1a90385 0x1a144f849658d0a 0x286e3458a1a93e3) (w 0x2aea50ec597154d 0x89c4c14aa78d0a 0x236e20088da844f 0x24da46bc5cd11ad)) (q (w 0xa8449049378716 0x15a60d485689243 0x32388c7110019 0x1c3c00647098e12) (w 0x1c3e39d821e801b 0x87a39dc73d043d 0x1d7c1f8421f8e82 0x1d063b083f08e7b))) (q (q (w 0xfc23afc76507e1 0x1da41f847618ece 0x11f63b7847c87e3 0x1c3a352c7a30d49) (w 0x1e7c39e470f8f3e 0x1ca63d087288e7b 0x1c223b2c7a10ee5 0x1e8439d47098f42)) (q (w 0x1d063d087408e77 0x1caa38dc79d0e35 0x1e74399472b8f3a 0x1d5e3ce87568e67) (w 0x323b3c7970f29 0x1e5c10f400d8f2e 0x1d7e3cb875e843f 0x1d6238fc7850e3d)))) (q (q (q (w 0x1e143ae47598f0a 0x1da63c2876c8ebb 0x1e0a3b6c7850ef1 0x1e14388476f8f0a) (w 0x1d863c287608e23 0x1cba3a8c7530ea1 0x1d4c39c472f8ea6 0x1c663a987188e73)) (q (w 0x823a5c7530e95 0xe3c01043fb87f6 0xe2e1c58020871f 0x823a9c7f50041) (w 0xe04010477390f2 0xe361c680208703 0x821c8c3910041 0x100401043f587ea))) (q (q (w 0x1de641180208803 0x823c1c86f0041 0x21f40104785910a 0x1e5e43380208f2b) (w 0x823cec8510041 0x21ac010479f90e6 0x1e8e41d80208f43 0x823d9c7b30041)) (q (w 0x7c20140218fa6 0x1f4e3fc8402803f 0x100a00ac0150805 0x203c3e9401b8036) (w 0x15160db85448807 0x1d4a18fc1b5063d 0x20343b94753834e 0xe063fb83808ee7))))) (q (q (q (q (w 0x1de21c8c1b70721 0x20143c147798fd2 0x1e1640d87848f07 0x1e5a3cac8130f29) (w 0x1fc43ce47978ffa 0x1e7e404879e8f3b 0x1e8a3d0c8010f41 0x1ea43d947a38fda)) (q (w 0x863e480208f67 0x235a3e9c3f711b5 0x67449b47f58cd6 0x203e33082c28ff3) (w 0x2562411c5d50acd 0x220241dc2a50546 0x230400a801b003e 0x219e0f7858a90a3))) (q (q (w 0x19362f684650c99 0x1804435c2570d9d 0x125c20c867110df 0x21ce47286870932) (w 0x2a8a43cc2a10581 0x249a43ec2870bae 0x154c2e2823d081e 0xebc42148858aa2)) (q (w 0x11ec1d8870a91af 0xdf246dc4ab095e 0x167c4204937850e 0x168c42b49599092) (w 0x16542cf88b49307 0xccc19c87cc9547 0x21be43786ca9577 0x2b06285845f0a65)))) (q (q (q (w 0x2b0e24a841910dd 0x22ba562c5a31081 0x16bc4694ac78b46 0x7bc2c44ac98c22) (w 0x150c566c6111597 0x92c5564acf8b6a 0x2b461c9849c955b 0x2f2569c29f05c1)) (q (w 0x196435e4ad58886 0x11541f04ad78aa2 0x2b6e27a84c295b3 0x1c2a56ec6a70dd1) (w 0x11441f84adf81ee 0x17643184ae18892 0x247e48f863695c7 0x1b92572c2ad13d5))) (q (q (w 0x258a573c60709ea 0x2ba63548513090a 0x121c575c10901a9 0x39409782af15db) (w 0x2bc603f878315df 0x416082800d0e41 0x17a2390cad305a9 0xb82569c7610f1a)) (q (w 0x2bd607b8af38552 0x214257bc51b15b9 0x198c1704af98a22 0x35c0dc82d495f7) (w 0x2bfe35586ce95fb 0xd061a0821f0e99 0x1c723a6c0930305 0x106c048471d801a)))))))) (q (q (q (q (q (q (q (w 0x3a407883808123 0x2c0e07784989603 0x3c424c4b058d12 0x2c2606c8710960f) (w 0x1d32585c07f0179 0x214059474d821e 0x18c2587c093161b 0x200a588c5c50b8e)) (q (w 0x2c4e0d481af0aa2 0x2b7a58ac42d0c61 0x175c2a74adf81f6 0xe244368883162f) (w 0x1afc4614b198706 0x58258dc5c50b96 0x24c3c18af101d6 0xe9a578caef0306))) (q (q (w 0x127458ec41b007a 0x2c7e34780ef02c2 0x23f2590c5cb0d79 0x1992591c6c10d42) (w 0x1a8c3604b25854e 0x4240878880964f 0x29a60898a689653 0xbf2595c0d7024d)) (q (w 0x1d1a596c2d50556 0x8f42f34b2f8e1e 0x29ee1b38a7a9663 0x2b72599c6f112ad) (w 0x1bc456e4b3586d6 0x44c0858784966f 0x2cee3a583f09673 0x2cf6130825f05c9)))) (q (q (q (w 0x1b12590c5c51641 0xcac5934b3f8472 0x101c4e986bc9683 0x1c740714b438bbe) (w 0x14602885748e3b 0x2d16131825f153d 0x15c25a3c5410aa1 0x1425a4c429085a)) (q (w 0x184432a4051809e 0x2d362a0854e9697 0x1c2c3bb80d909e5 0x1e3a5a7c7630ebe) (w 0x2d462e28b310e8a 0x1425a9c4110a9d 0x11fc24e4b558a82 0xd6c192837896af))) (q (q (w 0x178411c86be96b3 0x11fc0778ad096b7 0xf825afc68f16bb 0x15243324b618a9a) (w 0x274c35f4b638d6a 0x2d9622283de93a7 0xe2a5b3c0c10e39 0x115c1f04b698086)) (q (w 0x17844b08b5a96d7 0x2db606b82d496b7 0x5400f801b0f05 0x2cfe11e8b3e96df) (w 0x1ba437686110e05 0x2dce1c98b5696e3 0x16325bac0f10f09 0x3bc24e4b778c22))))) (q (q (q (q (w 0x6c45b44b7988fe 0x2dee08882ee96d3 0x2c7a5bec69f0dd9 0x17242a74b7f88fe) (w 0x185c4ab4b818b8a 0xd2c2f989149707 0x118c05c4b858d12 0xeec2204b878136)) (q (w 0x146404d84630c26 0x2e2e37888fe9713 0x1e342f24b8d8d12 0x543c14b8f8ec2) (w 0x1bb417684c29723 0x18540fa858885db 0x2e563788b849727 0x7c00a801b0f2d))) (q (q (w 0x3040714b97911e 0x2e6e3a783609733 0x2e76195835d06f1 0x12f25cfc66f0dd9) (w 0x11fc2614a6994d2 0x2e8e35586d29743 0x8e42a886590d85 0xf725d2c23d046e)) (q (w 0x3a424c4ba78732 0x2eae0ce80b49753 0x2af25d6c4250a4d 0x2e1456e895704ee) (w 0x25742f986cc975f 0xd343ef4bb18466 0x2ed600a83a69767 0x1844372866f0b11)))) (q (q (q (w 0x161a5dbc5ad0dea 0x238c5dcc6e50cde 0x1bd42d68bb70c22 0x2eee1b68ab4976f) (w 0x1b025dec34913aa 0x13f25dfc4ed0672 0x6c5c84bc189a2 0x1bd44c64b919152)) (q (w 0x2f1637789149787 0x11b25e3c4390dd9 0x114c2954bc9885e 0x2f2e276852688a7) (w 0x1b925e6c4570a51 0x130a5e7c5cf0ba6 0x2f4e07a8bd18752 0x2f5607780f10041))) (q (q (w 0x22f400f801b0f29 0x2f66074838c97af 0x2f525edc33706fd 0x9d40fd4bd581d2) (w 0x14a20fdc58b0b0e 0x17442a24bdd89ea 0x2f7e13b86228a8b 0x1b9a5f0c487071d)) (q (w 0xa3c4d0823306ca 0x185c4cc4be3852a 0x2f9e043816097cb 0x23aa5f4c4e311f9) (w 0x26405c4beb8be2 0xdb43734bed851e 0x24c0594bef8c32 0x2f8e5f1865497e3)))))) (q (q (q (q (q (w 0x2afe55f867905a9 0x19425f9c6f50d39 0x924209867b0dae 0x7641d3853f0baa) (w 0x6e402185530aae 0x2cec1444bf58726 0xf5c29480730852 0x1784328844307c2)) (q (w 0x97430c827d0baa 0xc944ea837f13a6 0x3bc1c98bf5165a 0x20cc3e585a316f2) (w 0x1fa4416882f1042 0x13b431282ab05e2 0x2cee23f84e309d2 0x2c7a5b5c07316d5))) (q (q (w 0x1f3c5fbc47f033a 0x10a42944bf989da 0x110c3a08bfb87ae 0x178414486510e92) (w 0x274c12e86190baa 0x2fe419289d506fe 0xe4c5b587af052e 0x216c3e7898316f2)) (q (w 0x21843f8885d109e 0x13b43128b3b103e 0x215a59dc4e309d2 0x2cec5fcc82905e2) (w 0xd8c30c8b7c9677 0xc941a489d50d82 0x2cb45fa8b5696fb 0x1fa415580ef16fa)))) (q (q (q (w 0x13d441985a3105e 0xce45914bf588fe 0x149c410882d17fb 0x2ffc5fa87ca97ff) (w 0x14ac2938445089a 0x27a41194bf585e2 0x151433d82ad0592 0x186430886d713aa)) (q (w 0x1cbc0df49e98ca2 0x153c1f8839917ff 0x1b1432c86a1047e 0x2c8a600c6bd15ae) (w 0x149c42d884f1566 0x49c33c8afc9807 0xf2c1e789e90aa6 0x15042b88c0313aa))) (q (q (w 0x181c30c861110b2 0xa5c60085d50ca2 0x115c222844d0f5e 0x216c4c1852b0886) (w 0x21843f8885d109e 0xae459d8bf5103e 0x2bf65fc851f0e06 0xa2259dc44517f5)) (q (w 0x1aec1bf837904c2 0xc945964bf58bc2 0x2fd42ab89d30372 0x2dac59d83f10e96) (w 0x1f2c0778b790726 0x20b427684e909c6 0x2e640924bfb9042 0xf561cc83d5024e))))) (q (q (q (q (w 0x2e6622b8bf70f55 0x2e625fbc06f0249 0x13d441787e916fa 0x18945fd85270a56) (w 0x2df45fe87ca96fb 0x14ac2938445089a 0xbc4416882117f6 0x23f25bec5910c4a)) (q (w 0xde435b866509a6 0xa7c33986ed06b6 0x26da5ccc4f50a82 0x2e6433d82d50d3e) (w 0x3004601847f01de 0x14ac2938445089a 0x26de42d884f0572 0x153c1f8874b17e9))) (q (q (w 0x2de41c98b6b1676 0x13b427484e30f9e 0x151442c8541136e 0x213c42d85af041e) (w 0x164431e8b7d103e 0x147c381862515fa 0x2e945ed49b797f2 0x24c03f879e95fb)) (q (w 0x67457780bb017a 0x1eec5918ab716fb 0x149c295842510e2 0x4f40c24b999642) (w 0x3a43d2810f0126 0x1abc36c80ef17aa 0xce414f867b05aa 0x134c5918665064a)))) (q (q (q (w 0x11fc47e84cf0d42 0x149c27a852b084a 0x26e430646d99642 0x1fcc2ba857103be) (w 0x2e642a086d9070a 0x149c2128afd1682 0x115c2958b431642 0x3bc16a46d98a56)) (q (w 0x2bf61e781249373 0x147c38186250db1 0x2d141be46d98a8a 0x153a5fcc35f174b) (w 0x2ff61ca8bfb8bbe 0x300e016872b037d 0x84c2d7820f0db1 0x1c0c2c886470c92))) (q (q (w 0x26dc16b82fd0a3e 0x1efc3d48a488c8f 0x19441498297051a 0x27a4577838e8db3) (w 0x1eec55b807500ee 0x18442e78b991012 0x149c27a86d90c82 0x2bf2320c52b0886)) (q (w 0x1504332857105b6 0x1b643038641153e 0x175435084d31646 0x2c8415c8c0111fa) (w 0x109427a8b430886 0x190629584570a4e 0x181c30885711731 0xa5c2ea80690ca2))))))) (q (q (q (q (q (q (w 0xe243d8854f07ba 0x110c32083850706 0x190629584571686 0x1ea6149828d0465) (w 0x26ea524c651147e 0xf0444049bb852e 0x2ade10081cb16ee 0x1c0a57ec51b0dd9)) (q (w 0xb5c17e851f0c82 0x2202320c647136e 0x8c1578ac903e2 0x1cbc07781bf05aa) (w 0x15541f887e30372 0x1a8419283370672 0x175435e86c50cb2 0xf4c3e182970ca2))) (q (q (w 0x110c2268457088a 0x184443f88bf0572 0x14ac2d18597116e 0x191c32082d705fa) (w 0xf4e4db851f0e06 0xd94093891716d9 0xb7c5788071053e 0x2cf412f80f515be)) (q (w 0x1c3c12e835f06fa 0x1f643c4878b033a 0x91419283390bca 0x1ee435086bd0d82) (w 0x115c22284f511fa 0x2d042958527089a 0xf4c453880310da 0xbf428f87030c4a)))) (q (q (q (w 0x1eea1e9c9b705ae 0x153a320c7db16fa 0x1d2438d8bf507aa 0x13a427687410ec6) (w 0x1f72323c45709c6 0x1902564cb8116ba 0x192632482130b5e 0xf7419b8071037d)) (q (w 0xf541d489d30aae 0x1c6c395858717ea 0x1d043b1853f0e92 0x138c27484ed0c8e) (w 0x26ec2a743d588ae 0xf541c183890f62 0x115c22186250c22 0x26ee20c83a687ab))) (q (q (w 0x11fc32089e9006e 0x22cc4048b79052e 0x19241ea87db0f76 0x110c2768ac90572) (w 0x1d2c3cd43d588ae 0x15c42a7860d17ea 0x2fe432383850706 0xae422b83d50a82)) (q (w 0xf562768ac90c4a 0x19061c2838307ad 0x13a41ea852911fa 0xf562768ac909c6) (w 0x852323cb790fb5 0x2d5c1688bd503e2 0x27a60dc82148c93 0x1b62324c5af0c91))))) (q (q (q (q (w 0x1844324864b0c8a 0x15045a446458b5e 0x1a403986450c8e 0xe4c27a842907be) (w 0xf542228b3b0a52 0x1bc1dc43d589da 0x1ab44b143b987ae 0x191e21483d68c8b)) (q (w 0xf5a324cb490a51 0x1b66222864b875a 0x181400782570ff1 0xa5c3288419074e) (w 0x164422184570f86 0x21fc47e4605902e 0x27543fc4ac9917e 0x8543e181eb03e2))) (q (q (w 0x230440b806900e6 0x2b2656485288ff3 0xe4c3f187f907b1 0x28fc5778ab70f52) (w 0x230440b84f50852 0x2b2429486110fc6 0x3bc30884990c0a 0x1f8c45b847f16f2)) (q (w 0x1c0c2c885a30b2e 0x26dc16b82fd0a3e 0xf4c27184e909da 0xbf428f870307aa) (w 0xf561e989b705ae 0x2ea1dcc3b907c1 0x2641b6827b040a 0x67458f89d50c32)))) (q (q (q (w 0x110c22b87b9052e 0x2922102c8a9100a 0x104c20c88a50c22 0x2cec5c885910b3a) (w 0x81429488fd0842 0xe4c28d8aef0c8a 0x21b43ec847f16f2 0x201445688a9114e)) (q (w 0x13b427484e307aa 0xbf428f870307a6 0x14aa102c9b705ae 0x2cbc14443d3975a) (w 0x1816034821487ab 0x19161af81df05bd 0x2b7c3d4c1e105c5 0x1fe63a1873f0e22))) (q (q (w 0x26de21384230ae1 0x66410246498c92 0x29263c8860c840b 0xce05d80330171) (w 0x2ade2d786110ca1 0x6fa564c28306fd 0x16bc5664af18482 0x2c8e3038572959b)) (q (w 0xd662c383590b11 0x15ec597c439078d 0x12e603184b896db 0x126a5c8c1971799) (w 0x1bfc3654b998d02 0x2fd627a84a8975b 0x274a5fcc5eb0d95 0x2db43724c018bae)))))) (q (q (q (q (q (w 0x1b0e2ef86c2980b 0x300202bc0571515 0xccc4a34a8b8666 0x20a42cf88309803) (w 0x302622d8636980f 0x12fc25e8437078d 0x15c2606c4871817 0x20aa607c609075a)) (q (w 0x156c0ec4c118b3a 0x21405e455b8086 0x30562fc86d29827 0x233260bc4810939) (w 0x74c2b04a6f94de 0x16944184c198bde 0x161c47185889837 0x307e2a18560983b))) (q (q (w 0x30862d485430e19 0x308e083810d0ef1 0x1de2612c47f097d 0x2982613c0f101d2) (w 0x3f43894c2983f2 0x1d8c1f888db01f2 0x30b6262892c9857 0x296a549c0731525)) (q (w 0x164c2a84c2f80e6 0x5d40ad4c318a82 0x13dc293416d82da 0x25fa619c4e302eb) (w 0x2cfc1bf4c3589d2 0x6b416f4b3f866e 0x1cc3d84c378356 0xe14221846b07b2)))) (q (q (q (w 0xe143834c398706 0x167c58c4c3b870e 0x150c33d4c3d90da 0x31060c58120987f) (w 0x4cc3e88c4381be 0x137426d84bd01ea 0x10424c4c45898e 0x31263408c47892a)) (q (w 0x312e41c82f71041 0x6340904c45988a 0x313e0c6852a989b 0xf1a628c1330fa1) (w 0x6640904c538b62 0x315e61d886498ab 0x1992622c84f188a 0x31661c483870542))) (q (q (w 0x60a62dc6190dd5 0x15c262ec6eb04f2 0x181c30888710b2a 0xe1461e887b0dca) (w 0x317e43686b30712 0x3ca630c4c518ad 0x126424a80c90082 0x2742631c13309ba)) (q (w 0x31961c183850b4a 0x1b2a633c6871105 0x168c2a74c698de2 0xe0c2ea85eb10da) (w 0x64c6284c6b8712 0x31ae6358c6898a3 0x319c636cc6510f6 0x21c2633c88309be))))) (q (q (q (q (w 0x1fdc2a78595120a 0x21b41c4838310ee 0x153a637c5d50bd6 0x31c61c483830b3e) (w 0x2b72639c6f30d95 0xc94364837906b6 0x110c2d286408d93 0x31de0d0853498eb)) (q (w 0x137c63986c91235 0x220c633886909b6 0x319e63a85348d93 0x31d6099818b0fa1) (w 0x1bfc63cc46b0a71 0x1a1c63a86c898f7 0x1b26622887f1106 0x317a638c5d718e1))) (q (q (w 0x31d626d84df0d16 0x1be443d868b1879 0x21fc36486b318ea 0x2c1c6314c45988a) (w 0x311442784dd18c2 0x242226ec1390702 0x2cfc1bc84fd06be 0x13b419c85271682)) (q (w 0xfac61d81330fa2 0x31441f688750fe6 0x2a60548948988b 0x2cfc1bc837f06be) (w 0xce429581471682 0x314409987d109da 0x1fcc36484dd10d2 0x213c1f2800510ea)))) (q (q (q (w 0x2a41bf44dd8252 0xce42958147167e 0x21d43f984ed0326 0x21ea054c3e5000a) (w 0x1a1c63646c998ca 0x1bc462d8bb09293 0x314635388770fee 0x1b924a4c6a71291)) (q (w 0xc245924c638c22 0x262a592c389070e 0xe14256498b8a0a 0x142c3754c6d870e) (w 0x541c04c758c2e 0x31fe22f8c7d803e 0x75a640c3310581 0x18742c7425384a6))) (q (q (w 0x31fe2328c7e9907 0x1baa642c50f0dd5 0x1b4a643c6170a3a 0x1adc4418c898d0e) (w 0x322e2ea869f064a 0x702646c70710c9 0x3b41c04c8f8e56 0x28a43e84c918192)) (q (w 0x33c1d283809927 0x21a463089130936 0xd7c1ae80a908fe 0x20e43468b0106f2) (w 0x1f440c583391926 0x324e61d88650252 0xe0464ac3a516ad 0x324c3458c91025e))))))))) (q (q (q (q (q (q (q (q (w 0xbea649cc3b10ca 0x1a3c4964c978d22 0x213c64b8c3b10ca 0x1a414b8b0a9933) (w 0x115c1ee87b11356 0x20842d186410886 0x4fc64c8c6110d2 0x31c443d8383070a)) (q (w 0x213c4418c9310da 0x21a437c8a6a9933 0xc6c1bc835f0152 0x62c19c83010642) (w 0x4464c87d1027a 0x21b4638887b0252 0x220c42784dd1926 0x142463084bc98e3))) (q (q (w 0x33c0698c3b10ca 0x2d041af80a898c3 0x1f4419c84ed06f2 0x31844348199025e) (w 0x213c0948c710702 0x2a664b8b011106 0x2c9411c859f16a1 0xdf41bc85530aaa)) (q (w 0xf941c483830fe6 0x2d463538932964b 0x8cc436825d1649 0x16045974b25839a) (w 0x219433d84c30dca 0x1bcc353850f1876 0x34406780d30d12 0x2c92069c0a9109e)))) (q (q (q (w 0xb5417e81b9038a 0x21dc3fb8379064a 0x1b22592c84f0d22 0x2c941ad851b18a2) (w 0x1acc4278c3b10ca 0x4dc592c18b0d12 0x4bc3e880d310d2 0x34606880c90152)) (q (w 0x4bc069c8ef0fa1 0x213c06888390542 0x311c2628c8c81a3 0x315a628c387070a) (w 0x1a1c6288c6188fe 0x72c17e4c518702 0x31444274c7185aa 0x31c2068c0d10152))) (q (q (w 0xa844774c519602 0x3444a4886891df 0x284c64640a98152 0x19f41c383851922) (w 0x4f418a86ce81a3 0x1a9c377867d1293 0x11fc62340d181a2 0x324e3538bee98e3)) (q (w 0x137405480d110fd 0x132462b40d1909e 0x3266039812689bb 0x326e25e8437097d) (w 0x284a64ec4c70979 0x327e62b867d0192 0x2b72258c0ff0961 0x63446a4ca18dde))))) (q (q (q (q (w 0x213c64f80d09947 0x312a068c0a910fe 0x312e3e888831452 0x126264fc333057d) (w 0x213c0688c4b1922 0x3184054887f0d02 0x131c64640d1909e 0x21fc1c3838501a2)) (q (w 0x267a054c84f0152 0x181c2b840d18526 0x31fa630c8711897 0x16b434e4c7f90ee) (w 0x32962d4869c9923 0x12c61c383850961 0x12c6258850910c9 0x12f2653c1a10a75))) (q (q (w 0x1802654c4bb00c6 0x131c6544cab8832 0x32be28d8cad88fe 0x32c603482970429) (w 0x32ce33e84c7120d 0x130a657ccaf0151 0x1c0434e4cb5821e 0x143c6544cb78992)) (q (w 0x32ee2f585609973 0x213a65ec5fb03ad 0x32bc4328cbf9876 0x33060cf8536995f) (w 0xe0c1c289d910d9 0x330e166856093b3 0x239424b85590d39 0x1b945ef86e891cb)))) (q (q (q (w 0x21ec14b865497bf 0x115c22a86070f62 0xe141eb85710886 0x2422662c3890706) (w 0x149c0a384fd0476 0x220c276833906fe 0x60c43d89ab0de2 0x146c087809318ca)) (q (w 0xfac1ad835d06be 0x21941f688750fe6 0xa221f6c7b10332 0xa9c387874718ca) (w 0xde41708b3d0472 0x49403983ed06fa 0x2a409488750fe6 0x32bc43f884f197e))) (q (q (w 0xef426143ed8332 0x1a8c19b873a89fb 0x183433283790f22 0x15c416d82dd03be) (w 0x1bc42ce88830aea 0x31941e0887b10e2 0xfac1c2847f0986 0xe2443a87f3070e)) (q (w 0x21941f6819901ea 0x2a4657887f197e 0x32fc432851b109e 0x1a2c28d8c5e85b7) (w 0x30ec43286871106 0xd6c37443ed8cce 0x3164199869f06f2 0x242661d88650a36)))))) (q (q (q (q (q (w 0x167466285b518bd 0x3194438887b1042 0x219423f84c30782 0x83c16a4c5f9876) (w 0x2ef4077859d198a 0x4f4438887b1042 0x19cc19083c118ca 0x20e428d8c5f0986)) (q (w 0x2194087847f1212 0x1fdc4418c451876 0xfb40cc801710ee 0x32bc43f82db0152) (w 0x106400d420f909e 0x1b2c0a7851916ae 0x252426d88770d9e 0x1b22190c01709b6))) (q (q (w 0x1b3c365825718de 0xfb410786a70642 0x32bc43f884f05b6 0x83e4278c570152) (w 0x322216dc68517f1 0x2840c143218baa 0x32fc262886487db 0x24263388ca889b7)) (q (w 0xde24a4ca950da1 0x2fe619c8a958316 0x311623f84c51225 0x169443d4c5f821e) (w 0x30e62218c390c82 0x21c41e081f11531 0x31be2d2859d10f6 0x2a461d8c5f10c9)))) (q (q (q (w 0x2a61078869109e 0x219423f8b2b0931 0x6843d880731876 0x1be429e420f830e) (w 0x31fe00d8c7e98bf 0x213c1078c3918bd 0x2082107c68d09b6 0x141c2994caf8b6a)) (q (w 0x331e2418498998b 0x1cb43b4807308b9 0x6fc28f83e507d6 0x153c32083dd0482) (w 0x83c43685a30aa6 0xe241c18005070a 0x31f2107c6250572 0x63c1bf47698036))) (q (q (w 0x117c43b8c7e831f 0x1da643b876898fb 0x159263fc2590c05 0x11fc6464cc98a86) (w 0xe1c1c286890932 0x24b2646c84f09b6 0x30ec61e88650d1a 0x21ec26d884f191a)) (q (w 0xe141ee420f841e 0x3d4489492d8706 0x11fc0c58c3d8242 0x3bc3e8870710ca) (w 0x83c06b8387070a 0x2a12107c4db109e 0x119462f4a858d0a 0x136c2878c66991b))))) (q (q (q (q (w 0x12a44324c67833e 0x1a7c27084f509fe 0x2a41c3838518b2 0x323462f8c7d0902) (w 0x136c1078839033e 0x136e633887b109e 0x316628086ad09c1 0x20e426d88ef0fa1)) (q (w 0x1b2a107c84f041e 0x105426dc4950ce2 0x213a62fc6870826 0x1bdc29984f50962) (w 0x269a258c20f10fe 0x143c65349a7866e 0xa1c22c863498cf 0x329e12b8602991b))) (q (q (w 0x21fc38085b91205 0xff45ef4ccb841e 0x33343548b18999b 0x1a742c885b10b6e) (w 0x140c665887b0d02 0x1bdc410820f10fe 0xf6a58cc20f10fe 0x16441c1838500e6)) (q (w 0x1a7433f89d887b7 0x1ec437b83db87b6 0x1da463e846110f6 0x110c107887f1632) (w 0xf6c43d49d98962 0x1194221820f10fe 0x12c44ec84670f62 0xf6e107887f0dee)))) (q (q (q (w 0x21fc1ed84dd109d 0xe14254420f841e 0x31c1c043db870e 0x12f46548a13188e) (w 0x11fc340852909ea 0x32fc43284c70332 0x21a422a820f10d2 0x21c05e44b1841e)) (q (w 0x2f0c43244dd88d2 0x21ec41085b9197e 0x8f41ea44b18962 0x1cc59b88830d7e) (w 0xd7c16c81250a36 0xc941bc837f06b6 0xa7c32e82a718a2 0x66431288750fe6))) (q (q (w 0x213c10788690d1e 0xe942b142d98962 0x1bb4102863b0c7a 0x1a7c1bc835b0dd2) (w 0xe1c359851b0cca 0x128434781990712 0x83c43488210396 0x1bc464943d58962)) (q (w 0xd1459287d093b3 0xc941ea8883069a 0xb64580868f18a2 0x12c443f820f10d2) (w 0x2c963788bae9633 0x12c443f868f18d5 0x1fc0ac4baf8ce6 0x1f444e387b11356))))))) (q (q (q (q (q (q (w 0x199419283390d72 0x2c645d7888307aa 0x2a41c4838705b2 0x83c4348b010332) (w 0xe041578aea85b3 0x11fc0548b0105b2 0x21b42d185528153 0x21fc1c48383039a)) (q (w 0xb6641081b90962 0x195c32985af18c1 0x1e3c2f386b3040a 0x9040df82970e5e) (w 0x154c2ea84430f62 0x168c2a7864116d6 0xe0c002838510da 0x83c43483e50712))) (q (q (w 0xae431284b110fe 0x21c2002c4a10d1e 0x8540ee81f10aea 0x2dac03487b1052e) (w 0x146578c6f125a 0x21fc1c48383070a 0x2a410788690962 0x213c62b882105b2)) (q (w 0x21a436484b105f6 0x16258887f041e 0xde2054c61b0c9d 0x185c32a420f8326) (w 0xf561e384ba85b3 0xf9624285130979 0xdda258c33106f1 0x1a1448845e786b6)))) (q (q (q (w 0x1b2637f89248d73 0x1a1435385eb18d1 0x2446133860c909f 0x23aa4d5c6870929) (w 0xa7c1604aeb8de6 0x2c6630389f89603 0x2e0a5d7c5070dc9 0x147c2664b838a16)) (q (w 0x315e2ce857498a3 0xe140ee81ef10e2 0x2a82630c0050712 0x16742b84c6989ea) (w 0x31be1c4838518d7 0x17c0c1819f01a5 0x16242c5843912ea 0x31a463788710b56))) (q (q (w 0xbbc14f86730cee 0xdac63084f5000a 0x1462888691042 0x12b407a84a90d22) (w 0x34e4328385070e 0x18bc10a85af10f5 0x314600281ef04fa 0xdfc15d8c8b0cc9)) (q (w 0x1a408d81b918a2 0x19041ee85530a9e 0xe0c1c383850b46 0xe1c25688210712) (w 0xc3c1bc42bb870a 0xa8c1608665022e 0x78c398873b064e 0x15c42a982670376))))) (q (q (q (q (w 0xaec4388595154a 0xe1425680d310da 0x2443a87f3070e 0x1416b83890706) (w 0xdac17740d390ca 0x20e417888208577 0x292a069c00501a6 0x2da411987690d62)) (q (w 0x15842af81c9073e 0x1a2c00288770fee 0x8cc4b787688c83 0x185432085ef0bda) (w 0x2a642c483bb0782 0x21dc3fb85430d16 0x140f785af08fe 0x154c14b89e88c83))) (q (q (w 0x24b403480730f62 0x7bc320886d0b46 0x141c483830b5e 0x1e6c30643839042) (w 0x99c0f186418e72 0x21c42ce85710aea 0x21a4632887b0706 0x241f58385098a)) (q (w 0x34c00282d70712 0xfcc22f8be48013 0x238417140d38df2 0x1da61b28ae48707) (w 0xa3c11989a113aa 0xf045f047f3852a 0x2462260c4c1097a 0x56a48cc3c10126)))) (q (q (q (w 0x13441f8496f810e 0x132c48149e98822 0x93c02181d69207 0x1b2c33785610e1a) (w 0x10e37d85eb124a 0x15c42ba826703c5 0x2b962a188669533 0x113c35e840d07ad)) (q (w 0x46c2944be18bb6 0x166c607411b87be 0x8cc4b48ba297cb 0x120c07487149747) (w 0x31463798a6a981f 0x169445a4c618ce2 0xd8c4fc4c698b3a 0x3fc47082e098df))) (q (q (w 0x95c188823298fb 0x2f5a645c6cf0d96 0xada5ebc8bd002a 0xb02649c0cb0596) (w 0xa4410a483b9076 0x159a657c077038e 0x16ac5724cbf8bf6 0x323e647873e95cb)) (q (w 0x188a665c2410d89 0xafa13cc279087e 0x12b221fc33b1996 0x332e08182e300a6) (w 0x327a666c2f70fcd 0x333e3f581a9035a 0x54e05d8153016d 0x6bc0d583af0ae9)))))) (q (q (q (q (q (w 0x334e19c837899a3 0x1bb466ac4f50955 0x29c60fa8a7099af 0x2b7266cc2f10fcd) (w 0x336e61b835b0a0e 0x33760d681ab05c5 0x336c17180ff0ff5 0x1fbc37981ad0356)) (q (w 0x74c4f84cdb99b2 0x30dc1ad8af699bf 0x33643f78af78ff6 0x6ac66c87ef1422) (w 0x18444fc4ce1835a 0xb8c07f8af699c7 0x234257bc1ad0356 0x66c31b837f0baa))) (q (q (w 0x246222dc28708b6 0x1604261491980ea 0xb2c23f8ce58cf6 0x121c3a94ce78d12) (w 0x33a616a8ce50396 0x8cc2bd8585195d 0xabc15684c30ea6 0x25746738ce90cf2)) (q (w 0x15cc403861f1232 0x1fec28d86ed0c0e 0x1f9c22d87a701fe 0x337407a8c3706b6) (w 0x6ac37886a71022 0x1fbc0d7880b034e 0x336c3ff868919b2 0x1d7c23e475399c2)))) (q (q (q (w 0x20442d2881488fb 0x33843a986f10dde 0x181c27a86ea8ea7 0x6b40d58a108f4f) (w 0x337666c87ef19b7 0x181c3388bd10af1 0x337462287fa99c3 0x15842f789a099cf)) (q (w 0x19bc33381cd03d6 0x169c2c487e70b4e 0x1bac333866f040a 0x20640d386110dda) (w 0x33743fd851b0ea6 0x30dc1ad8ce70ffe 0x6b40d582e301ea 0x33a666c87ef199a))) (q (q (w 0x13b41eb8b5d0f8d 0xea44c085a508aa 0x1ba433386710986 0x206467488110e06) (w 0x33743fd851b0ea6 0x30dc1ad8ce70ffe 0x6b40d582e301ea 0x33643f78ccd102a)) (q (w 0x166459186ea96bb 0x6bc0d588110e06 0x1d4e66688150ea6 0x6ac3758ce10dd1) (w 0x19d44b54b23835e 0x130c3f388030cd6 0x15e42b983a90b2a 0x6ac303863b0c7a))))) (q (q (q (q (w 0x15e66668815035e 0x19c426183a918ad 0x1d4c59185790dda 0x33743fd851b035e) (w 0x3d461b835b19ce 0x20540d681ab05c6 0x6ae66c87ef199a 0x6ae0d58b5d100d)) (q (w 0x25d22bcc0f50985 0x33423a9c5890872 0x181c318496b8b3a 0x2d760d58cce9647) (w 0x201a61bc75310cd 0xbd43f3480792d6 0x315e308835892d7 0x333620e82590c01))) (q (q (w 0x1fac0d481ad0585 0x25ac3f74ccf8356 0x19c424e496b99b6 0x3366218853c99a3) (w 0x60a66ec40909e5 0x167c5894ce1821a 0xac44f54b139006 0x162430f823313d7)) (q (w 0xd8c2a181ef0b56 0x14a20d3c80b034e 0x201a405c4f50886 0x1fbc58985f9034e) (w 0x1bc44088cdb0fce 0x1f1c64485d50d9e 0xb0c15f80df064a 0x1a1c0d481ad0d4e)))) (q (q (q (w 0x25ac40a8b5d1032 0xdfa0d3c1ab0fd6 0x16b462b47c78332 0x25ae5ae8818900f) (w 0x2bdc40c4b138dde 0x2c4c17a87ef16ba 0xc9415f47e78fce 0x6ac3f581a9035a)) (q (w 0x1a1435386cf15ef 0x12741c985549627 0x333c06b847f0d0e 0x69c3fd81af0352) (w 0x200c57b86d10baa 0x6be5ae88191626 0x58424b868b1639 0x1bc440c45558932))) (q (q (w 0x2044401c1af16ba 0x20563f388150b4a 0x6be0d787e70e05 0x239c37682e90fdd) (w 0xea408c86070986 0xf8431884f506de 0x1754294891f07ae 0x2d5c64481990726)) (q (w 0xc940d786870d4e 0x1fec23f80d7057e 0x6a40d682c3034e 0x204422a81ab0fd6) (w 0x131440a88030ffe 0x281a0d7c1a70ff6 0x6a40d682c30d0e 0x11fc0d587eb035e)))))))) (q (q (q (q (q (q (q (w 0x25320d3c1a70ff6 0x69c4b541a989ea 0x6ae20e8c7e834f 0x284a0d6c67d1789) (w 0x11fc64e41af8d02 0x1fae3788ce28fcf 0x2de23f7c6f91581 0x165455247fb8d1e)) (q (w 0x200e2ca8a9e8fff 0x2c1a408c59516a9 0x43c48c48158d1e 0x24660d1896e9033) (w 0x21f24b5c5c513d1 0x16545a3487d8b42 0x27a63478ba892df 0x34a509c0171819))) (q (q (w 0x171456940d387fe 0x167e2cf8b16954b 0x2ec2021c67f0085 0x8dc5ad4ac18d12) (w 0x2bde1428bda95a7 0xa6e14d82210539 0xa7623a83f308e5 0x23fa239c48313d1)) (q (w 0x16cc02144758dde 0x27a62048b428087 0x2c1e0d380dd1611 0x2c263688ccd02c1) (w 0x255a589c1bd0585 0x1be463c4b178de6 0x2d0e20c86d0963b 0x2d1e23d80f90959)))) (q (q (q (w 0xc1416f4b5b875e 0x259c2b943058606 0x15c24b3c26304c2 0x2de62a08b5d875e) (w 0x2dba5d4c0ff0245 0x12c0f14b6f9152 0x2f1607c84aa9763 0x2f6e3a0877d09f5)) (q (w 0x153a606c953092d 0x315e32f83950bb2 0xb8a5ecc0f117b1 0x14aa63fc1010552) (w 0x64627684570322 0x32762d285a31155 0x19ea667c61f0b19 0x115c3e04cdb8dae))) (q (q (w 0x187c3764ce388aa 0x25864b08a7499cf 0x163c532c5cf14c9 0x336666c853699d3) (w 0x130a675c6ef12ad 0x119429c4ced8a0e 0x97c133863499df 0x33ce26289aa99e3)) (q (w 0x18c431a823d1549 0x2b260ca8ac899eb 0x33de23384610029 0x127267cc6f31669) (w 0x149a67dc6690cea 0x240267ec5290812 0x69c4424cff8df6 0x1c160d38704910b))))) (q (q (q (q (w 0x1c22006c1a70019 0x69c3894709834e 0x1c2e0d3870a8e27 0x1d0a388c1a70e21) (w 0x69c3a24743834e 0x1cfe0d3873e8e8b 0x1cea387c1a70e1d 0x69c10f473b834e)) (q (w 0x236e0d388da843f 0x249a082c1a70209 0x69c1a04927834e 0x2d3e0d38b4e8683) (w 0x2d9a38ec1a70e39 0x69c56f4b67834e 0x1fe60d387f895bf 0x20ea615c1a71855))) (q (q (w 0x69c647483b834e 0x323e0738778834f 0x3406388873703c9 0x1d0a681c75f0eed) (w 0x1cdc0f14d058e22 0x1c9c0e04d078e22 0x7bc2d585889a13 0x3242704d0b8a86)) (q (w 0x1cfc39981e29a1b 0x344622a86349a1f 0x7c00a801b0f41 0x1c4c1f84d13913a) (w 0x11141d583d69a2b 0x2f2e0c98bca9a2f 0x5a60af816902c1 0x1a8c35085df124d)))) (q (q (q (w 0x58268cc6c10d8a 0x270268dc25904ae 0x1dc427849c18366 0xb42b44d1d8e7a) (w 0xd422b4c2bf0582 0xafa68fc2210456 0xf042c54d218376 0x1d8a692c1f11a47)) (q (w 0x1bb2693c4f909ee 0x3c424e4d2986c6 0x3fc1704d2b8d1e 0x25d2697c2a11a5b) (w 0x169c2c44d3180b2 0x162403285869a67 0x34de2e885cf1a6b 0xf5269cc3c11969))) (q (q (w 0x249a69dccad08fe 0x3fc1c14d3d8bba 0x34fe389896a8707 0x163c17783a913e5) (w 0x350664488c493e7 0x20ba6a1c1010955 0x13d450f4d458422 0xe326a3c5cf0ba6)) (q (w 0x1582020c0410192 0x8c411688a9122e 0x2b2a6a4c5d10b9a 0x20ba565c5d10b9e) (w 0x2bec3834d4b8406 0x16226a6c0ff15f7 0x352e2e885cf1a96 0x174c6a7c35b0dd9)))))) (q (q (q (q (q (w 0x8446a54d518b9e 0x11fc6794d4b905e 0x31c63438c7099e7 0xb52690c32f1a41) (w 0x3fc09080d70416 0x12726a9c32506e2 0xccc6a04a819502 0x35062e685d3064a)) (q (w 0x249a6aac68b0ac1 0x141c3764d5786be 0x1bb26acc5cf0ba6 0x174c1ad8d5b8a1e) (w 0x1bcc3684d5d8b9e 0xddc1928333118a 0x357e13e85cd1aba 0x1f1a6b0c19906f9))) (q (q (w 0x9f46af889d1a82 0x143c3e3889c9a83 0x173c2e986ed04fa 0x35222f3c27d0bce) (w 0x211a6afc8a90d1a 0xebc6a64d638d1e 0x352c4598d531acb 0x1cfc60181209aa7)) (q (w 0x3fc170835d06e2 0x2272601c5c3047e 0x1bb427a850f0a52 0x173c2e9835b06e2) (w 0x354c14f8d2c9acf 0x179c6b182f110ba 0x34b66a08847111e 0x189c39d89b71491)))) (q (q (q (w 0x15441ae8d67048a 0x19145ae8c031a5a 0xbc442e8d53053e 0x170c44785e71ac6) (w 0x211c6af85950a82 0x179e6a588b31a82 0x173c2e9835b15f9 0x8fc12285508c4f)) (q (w 0xe640df855095fb 0x65422e859f0bae 0x1cac1a089e90332 0x170c39d876b0e7e) (w 0x18dc305860915fa 0x22f419585d70c66 0x227458b86f9118a 0x146c5e7818b0332))) (q (q (w 0x16542a0827d0b9e 0x189c1be8d4b1166 0x9f4313837704fa 0x179c6a088471abe) (w 0x173c2e98bae88bb 0x19f437786ca8bcf 0xdda3b5c5cd0ba6 0xbdc4234baf8666)) (q (w 0xdfc3b588c50666 0x1174460827d0332 0x227437b89968ed7 0x23042e785d30ed6) (w 0x3d4177445d88ba 0xebc537476b86b6 0xedc0818a7c932f 0x117622e882e94df))))) (q (q (q (q (w 0x29f60df872b0e7d 0x1172601c29f057d 0x1d143cd445d9a8a 0x350603283c69a5b) (w 0xafa6a2c3af111d 0x182c4934d4b8372 0x358e17a882e9aa7 0x173c2e9835b0dcd)) (q (w 0x34bc4c6888e9acf 0xbdc423885d1ace 0x12ba6b1c82f1ac6 0x11541d7859b0236) (w 0x35a63778d629acf 0x1cda6b5c2f7105d 0x12626b6ca990e22 0x11dc33d8c939926))) (q (q (w 0x12ac2e882310ba6 0x34bc1ad86ed09ea 0x21742e785d301fe 0x223c31383789adf) (w 0xccc41782f51ade 0x35a44628d6b108e 0x22740cc86990d26 0xb12349cd630dee)) (q (w 0x3bc6064d638372 0x35bc28d888e981b 0x1a5417a82f7108e 0x1a4c34b8bcf0d36) (w 0x17c1e34693905e 0x35a6017871c8d2b 0x1cc2f38d4507bd 0xffc1fc87bf08de)))) (q (q (q (w 0x3fc53f45e78886 0x35ae1ad8d2e9a8b 0x3846b7c0db0ff1 0x35ce19282c09ae3) (w 0x153a6bac0f70241 0x3452578c55315e2 0xa8c15f4d7781b6 0xccc6a783789af3)) (q (w 0x223a6bdc5cf0ba6 0x8163598693040a 0x12841d784cd1819 0x1f7c6a48547040a) (w 0x35ec423868f09da 0x14ac28f852909ea 0x1a4c46081990b3a 0x35260178b66981b))) (q (q (w 0x19442218c0d105d 0x22f422e85cd0b9e 0x1d245c88288981b 0x138c6bd874109ea) (w 0x2b4c5fe86491a32 0x170c2da88a90a82 0x9842ce88bd10ee 0x2304199837f06f2)) (q (w 0x346641781990d26 0x18343c88c330e81 0x81450e8b7904ce 0x15045fe86490d1e) (w 0x21dc2e185b51152 0x23042ce8199117a 0x346441788470d26 0x151c5bf4205981a))))))) (q (q (q (q (q (q (w 0x211c3ef8d5f033a 0xde44aa83250672 0x21744ba81dd0c4e 0x161c69b858908de) (w 0x173c2d78ab71596 0x17442e683ff07f2 0x20bc0cc851f08ba 0x81645e82051166)) (q (w 0xfe628484c50a69 0x22721ffc8110e21 0x1e22237c8bd0df2 0xa9408247898e1e) (w 0x816102846e9153 0x120c15981071271 0x227423587be88df 0x179a49cc199032a))) (q (q (w 0x16bc459859108d6 0x11743278653105e 0x179e45e85cd0b9e 0x227429484f5179d) (w 0x194c22189390bce 0x11742e685cf040a 0x10342954205917a 0x14aa2f3c44d07c2)) (q (w 0x2b2e226839516a6 0x1c403787090e91 0x1bc445e4b538512 0x33cc4474b7f918a) (w 0xf841ef8393075e 0x110c23587bf00e6 0x14a427a89568f7f 0x24e445987bf113a)))) (q (q (q (w 0x194c2c885af0886 0x23144178b7f0c9e 0x17342e788bd040a 0x99c3a2420588ba) (w 0x1efe1b58d5a88bb 0x22ce35084d10d79 0x149c29484e315c1 0x3e407e8712917b)) (q (w 0x211c347867a9273 0x1a8c19686be96ff 0x22742e68aea979f 0x4446224c0d918a) (w 0x34de6ae889c9a33 0x1efe2e785d30f7d 0x227469b8c7d10ba 0x356e3df889c9a6f))) (q (q (w 0x357669b8627111d 0xb8414f82a116fd 0x174c23f89fd01ea 0x21742e8c5070ba2) (w 0xcdc142837696ff 0x223c2e8889c9abf 0x35746ad885d1a6e 0x18c22e8c2051352)) (q (w 0x2fda69bc635047a 0xec41ef4bf781fa 0x35ee1ca83d69abb 0x249a6bec2f1105d) (w 0x12c50b4d7f8502 0x26026c0c0ff009a 0x81443b85c3169e 0x9c2e884f709f2))))) (q (q (q (q (w 0x13ac5d986d29b07 0x17342e984510a56 0x4946c08d829767 0x351c42e80ff0242) (w 0x1a1c0cc8bb30ba2 0x2ece10288c5181a 0x174c31388d106f1 0x17360cc86870b9a)) (q (w 0x30344628bb3111e 0x21746a78d2e8c4f 0x173c2e9888f1a8e 0x173442385d109ea) (w 0x17364628c0d0c4e 0x170e43b85c317b5 0x18d2313c73b0e61 0x10a42168d4d06e6))) (q (q (w 0x102431b48c5884a 0xdc41b986c511a3 0x245c3904bb38bb6 0x1b042eb832506e2) (w 0x8b435084d11166 0x17342e8882f0462 0xdd4468422d840a 0x2ecc46f86bf0d7a)) (q (w 0x3bc11685c30bb6 0x17440c588c50fbe 0x35f442e80ff0d1e 0x3542116c2050b9a) (w 0xce438e423189ea 0x3604118837915ea 0x3fc0908125004e 0x174443b8d7d10ba)))) (q (q (q (w 0x223c423822d0b9a 0x21741188d2e845b 0x8b444785d11ab6 0x1af42048630845b) (w 0x109432342318bb6 0x249c323c3930b87 0x189e31381e48e43 0x35641ad87bf16fd)) (q (w 0x1b92116c89d045a 0x18942e785d30e06 0x147c35985d109ea 0x1a4c10285cd045a) (w 0x1a4c46082050b4a 0x8b60768a3c840b 0xafa2e6c1dd0aed 0x19642b945cf846e))) (q (q (w 0x114e27484528ba3 0x1c2a2e9c2690c69 0x78453746938206 0x99413485728f7f) (w 0x10b421286348fbf 0x211e0ca8936905f 0x33e242ec8b317b5 0x1bcc56e48778a1e)) (q (w 0x1c4c1db84ac911f 0x2d4445c489d9272 0x143c58e48c18fb6 0xdac37c86ea918b) (w 0x245e1b587ea91a3 0x1afa2f0c5e10d7d 0x18c445d4a3d8d46 0x2dfe143863694df)))))) (q (q (q (q (q (w 0x2ece1f883b10e25 0x20fa606c1d50ef1 0x33e641b884d10ee 0x351e19781bb0589) (w 0x17826a7c199024d 0xcac51e45e1866e 0x35660fc858a9aa3 0x21543e786f31265)) (q (w 0x172433249338d4e 0x2e044534d5b8b96 0x108c21586309afb 0x169c3088aae8857) (w 0x215c43b88969b07 0x35e61968d789b0b 0x2104426884f1091 0x17e41b18adc9b0f))) (q (q (w 0xb6c365881310be 0x362610286850d4e 0x362e37986f1113d 0x3126c6c6f11669) (w 0x18446994d8f8202 0x19bc2af4d338a86 0x364e69988ba9b23 0x157a6cac61f162d)) (q (w 0x4045794d978b4e 0x210c699884895e7 0x364c4584d999082 0x150c6cb4d93914e) (w 0x8ce10282329b2f 0x27524b4c20512d1 0x8144ad49d5840a 0x2666102899892b7)))) (q (q (q (w 0xd8a482c2051209 0x8144ae4363840a 0x2af61028abc92bb 0x6a00ac2050029) (w 0x81400f401b840a 0x2c961028b24803f 0x2ef2560c2051581 0x8145da4bbd840a)) (q (w 0x2f8e1028be2976b 0x31ba645c2051915 0x8143f94c6f840a 0x2e8e1028ba28fe7) (w 0x34a267bc20519ed 0x8144e04d29840a 0x18dc131860e840b 0x34cc40449c18c62))) (q (q (w 0x366e0d988051026 0x2f6a6cec0150f45 0xd7c3a14d9f8852 0x107468d86009b43) (w 0x2e360b08b8d0da6 0x368e00a801f0f39 0x2e326d2c01f0f09 0x2e361a686a70d12)) (q (w 0x5400f801b0f3d 0x36a62d78b769b4f 0x1b126d5c3a90959 0xa8466542bd857a) (w 0xaf615e8ad69997 0x2b5e00f801b1b39 0x36760e485ef0ac1 0x17bc2b14dad8b6a))))) (q (q (q (q (w 0x249a6d7c5b50392 0xf9c27d4db1887e 0x7c3bc43e787c6 0x2fbc55e4db3802a) (w 0x36de1b68c5a9b6b 0x2a626dcc36d0465 0x1fc0224dbb80a2 0x36fe19986c49b7b)) (q (w 0x26626e0c65d057d 0x16ac6644dc38c22 0x5400d8da49993 0x37162a685689b4b) (w 0xafc2b4823706ed 0xc9c19787429b8f 0x372e19c87ca9b93 0x1e926e6c78707cd))) (q (q (w 0xec42564dcf832a 0x15042a94dd18206 0x31761b68c5c9ba7 0x1b4c04280870c01) (w 0xdb46734dd582c2 0x375e30386ea99cf 0xde26eccc5d1579 0x7346644ddb8656)) (q (w 0xa2c0594ddd8d1a 0x56c0b0817112d2 0x2640594ddf80fe 0x378e2688bda9bc3) (w 0x8ca035c06b0249 0x8ca6f2c28d0526 0x5840ae80850262 0x21dc40f4de792d2)))) (q (q (q (w 0x150454c4de9906a 0x1b926f5c7311533 0x17c43654ded8872 0x37c63448def8d4e) (w 0x5400f801b0041 0x2c9428a851d1be7 0x37c63e486f11be2 0x20fa6fac24f0da1)) (q (w 0x2d141bd4df785e2 0x2d161b689d486f7 0x344a6fcc2b30f45 0x344a6fdc5150a3a) (w 0x362c16d4dfd8a2a 0x193a6c5c6a7113e 0x37fe2d786110526 0x369623084671b49))) (q (q (w 0x368a6d9c01b1b65 0xa041be4da38036 0x2a0c1194e0186be 0x792701c9691507) (w 0x31fc5798e0584ca 0x41c08687a098ff 0x382611b837e9c0f 0xf72705c40907ad)) (q (w 0x38361d884ad0092 0x14e2707c241057d 0x26d41194e1188be 0x1a146c84e1386c6) (w 0x364616d85b50bd6 0x70270ac7330ec5 0x385e16182c1047e 0x48470cc0f50575)))))))))) (q (q (q (q (w 0x43408388809c37 0x1d4e3a9858a9c3b 0x3f43884e1f8b62 0x388e13c81809c43) (w 0x27c2712c6fd0d9d 0x1cc3e14e278392 0x185630a85889c53 0x38ae230846710a1)) (q (w 0x1da611989a10ed1 0x21424e3c19b138d 0x105429c4e2d8a1a 0x1bcc287886f0d96) (w 0x14544284e2f8d4e 0x2c3e03a8b0e9c63 0x1582719c6ff05b5 0x8ca71ac5eb0b6a))) (q (q (w 0x27543b44e378bf2 0x38e620c86028ed3 0x2c3a71dc35b14d5 0x36040924b0f8522) (w 0x13e41da84ae9c7b 0x39061d487069c7f 0x390e30581df0ae5 0x340269ec5db1a79)) (q (w 0x109c3194e4599e2 0x61c46a4e478c6e 0x1cc0ca81249c93 0x84c10880ba9c97) (w 0x393e31086ec9c9b 0x19e44ee88510a3a 0x394e37b869c9ca3 0x2c5a5ddcbbb1579)))) (q (q (q (w 0x18744284e558c3a 0x38b62808e2c9caf 0x38c272cc5431c69 0x1cc1ef4e318a3a) (w 0x397603987ac9cb7 0x397e0c381a3024a 0x398611982050c29 0xccc4e4c9c9149d)) (q (w 0x3f403781229cc7 0x399e49c83f09ccb 0x1bb2734c1950f85 0x1dfa735c18304f2) (w 0xbea736c4fb0e16 0x4343c24e6f8572 0x6ac0b04e71820e 0x1e263c485e49ce7))) (q (q (w 0x28b24dac3651369 0x39d63e18a2d832a 0x14f273bc36705dd 0xea45fa4e7988ca) (w 0x39ee2878cc097eb 0x349a73ec13302b5 0x7846824e7f8e66 0x66e0cd89369d03)) (q (w 0x8ca741c0990465 0x2282742c2910516 0xa1c6044e8790ee 0x36861ae8da09813) (w 0x3a2630f836d13f1 0x8ca745c9691235 0xbbc33b82b10c2a 0xe8d86c6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,14563614787),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(25,7674638256168252850309),(32,7342691439533838475398),(33,9335174030110768922792),(40,468430992672219143),(43,1044962122310688903),(53,17593662578695),(72,887303695062114436),(84,77380144848956864486310063),(104,77380144857964063606808745),(105,9298244508218461790415),(130,25994340335139282386731012),(141,3837359668177857462295),(154,1126021967331434643),(169,62870636581021727692275848),(180,1004406081533935756),(182,1004389038701052044),(186,436899747497435168),(199,32988570296337),(200,68725986533393),(205,62128917037073),(211,32040223829836485148057604),(212,122603130593312),(213,138554573168781),(214,139104932954300),(215,16711868564),(223,1315079681447600132),(224,1315106069726666756),(225,1315106070263537668),(235,810742502202318980),(236,1026915284316102788),(237,1026919682631049348),(241,1324087980348203014),(242,1324114368627269638),(253,70126220951332925597876358),(254,1035923583082487942),(255,1035927981531652230),(258,1040433780048076967),(263,53330475188253),(271,1806001728584532012),(275,633898146676441616215547707565),(278,125908578181253),(280,4612235519711716900941),(281,102266259734690),(297,1067452079008948356),(316,131957436235919),(332,1080961229026295973),(333,131953274978448),(334,131956429430928),(347,837769598330101906),(349,100617260679318),(350,37782916828106975730901013),(364,9445818460806795878576),(365,1153060609606951141),(374,619041958920279965994392551591),(386,33539064520742),(399,100067639189659),(400,139104999669869),(416,307041168527758110209454997532),(426,138551150149788),(428,1121527164670107874),(433,105015642783906),(445,31435871794157193961791520),(448,80273342496835),(449,51682885427238),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(462,1459221259950268420),(467,125358017388676),(476,98531291680774055686422596),(481,126458200178887),(482,73753035317191154129739940),(483,126457663250566),(484,126458200121478),(489,53332488609824),(490,69521425955105635693084806),(493,6308945987),(498,120411020517526),(499,192420978090061),(502,8191286718314249896071),(504,15053020595190753755202),(506,923326993851793540),(508,123709488234656),(509,932334193106534532),(511,1002768005627685544232784904196),(512,986377388634980484),(513,119860593524899),(533,508966138500735047),(543,563000534513369133),(553,563003284902903825),(557,76473782561602588541460497),(558,15089936610131060293671),(567,12282208403),(569,14496997523),(570,139104933019836),(574,262470492332655769768214151186),(580,563017030140600349),(587,14497120404),(591,138005085618324),(600,34088417493021),(604,14966907031),(608,69823657410009289765077124),(621,9445872510601273213124),(622,72845344589573134576918664),(638,8191322758109539254407),(674,15436906723),(682,7969939299129105817748),(685,1049447026616762533),(689,1062977070777794724),(692,247607957346947703477347958790),(700,999917328870719511),(705,9003056068993060806820),(719,4612231016111485501508),(737,57180980633668),(742,752161617890566214),(743,270245118056210477),(744,554003234286264358),(745,4169432579004298559535),(752,68727664844845),(754,13429734148748914294828),(755,468427692728123400),(756,13429788191944442740780),(767,1135039063399366828),(768,1080994217999302828),(769,1135039063399170220),(770,8560081976655523119113),(774,1648379043718479918),(775,1648378493358686254),(778,8892375605650314879142),(785,1080995317645164718),(787,32040297616812779986280454),(800,1328623470175174702),(802,56628540227631),(803,108308875436111),(804,3837386691975785865248),(805,468430991464718404),(806,77380144857964065217847501),(841,119989097627488584571437060),(842,126457663250575),(850,1801508028924248122),(860,9335137996365948010692),(865,4612235513113438953532),(868,1139543212245655740),(872,140754468831420),(874,972895731106570438),(876,468430992605569092),(898,1751936540138848260),(899,47834259308599),(900,1769950938648330244),(901,1787965337157812228),(902,9187541525778134745284),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,7748447747163028619411),(908,3350797),(909,3252501),(910,19949194611137382822494212),(911,3318037),(912,32734389589141783927652375017132769324),(913,3219739),(916,3219749),(917,3252517),(919,3350821),(921,3252519),(922,3285287),(924,3350823),(925,1769972931565568044),(926,14352044320389790793794),(927,1783483730447679532),(928,14499618272979467206722),(929,1819512527466643500),(930,1842030525603495980),(933,3350833),(934,8191322747111268819079),(936,3350847),(937,8560329705974331129990),(939,3252549),(940,3318085),(942,3318087),(943,14794766178158820032578),(944,14942340130748496445506),(945,14610298737421724516418),(946,3219805),(947,3285359),(948,815247201609728157),(949,824256599484260375),(950,3318109),(951,3318111),(953,80273342496875),(956,92368775725188),(961,1026900988382969956),(962,1134987379439861884),(964,277331515939669825596911108140),(970,1080944183911415920),(971,963850593599782998),(974,819735405523927094),(975,1035908187637710950),(976,1008886589873487968),(977,810728206269186100),(979,140750239948895),(980,463901001544548359),(985,657604719426961424),(991,468430991934283783),(995,6510051376),(1001,1153060609002791128),(1007,468430992672546863),(1011,136904097587350),(1013,139104396042430),(1015,132506252411087),(1017,8892145892378209919121),(1018,72544293883936524698296489),(1020,17614360195764928077450771906454241284),(1021,118210654806173),(1023,544992186539229222),(1025,544996034964398118),(1027,136905372786914),(1029,122609573044256),(1031,54429382639636),(1032,544992186538844167),(1034,118761350144133),(1036,1040449722765156487),(1041,9003042556542897651821),(1047,508963938873499696),(1053,2150098844208105591415719610859524),(1059,7583809553),(1063,16980517093),(1064,1117012568181407864),(1070,309517654729616805135188066370),(1075,8560329705973257527465),(1077,9445872513900345139373),(1079,77380587633871627583520972),(1081,9445872508401713086612),(1083,16980385975),(1084,32989040254996),(1086,68727060865041),(1088,1116972980930379896),(1090,17282012711237326575327518455906025508),(1095,139103322226878),(1102,123616465476733269268643844),(1108,212945636025596127444004290564),(1113,68726725271643),(1118,1010196855158174857030877593632),(1120,9445768893167710289948),(1122,132506251952273),(1126,56631157776466),(1127,463924093772251215),(1128,1085498367181308087),(1129,1071984270166614182),(1130,47832447057940),(1131,1035926876180766772),(1132,140753462083795),(1133,14647138180723541983236),(1134,2147663889),(1135,67624126308374),(1136,51682885394454),(1137,1121523314164293729),(1138,77380587629368027217854612),(1139,34088551882774),(1140,140754468897004),(1141,17181941996),(1142,138555176706172),(1143,3691421725),(1144,5570469917),(1145,16980582636),(1146,1062948476428419124),(1147,134702322122872),(1148,495453140528439366),(1149,1153060609002373220),(1150,32040039506532928642973762),(1151,140754468896956),(1152,1153060609539768536),(1153,140754200363233),(1154,9445818460257979302050),(1155,1139547611298857176),(1156,1130525566757953671),(1157,118761685926038),(1158,4464621033075656753200),(1159,54432134520902),(1160,1648379043718479911),(1161,1013428677844287638),(1162,1153060609204256956),(1163,139104396042423),(1164,8301958157414907936913),(1165,139104597319868),(1166,30240126828564),(1167,626473226744986180251969781808),(1168,1432179319677280302),(1169,136905640345652),(1170,1153060609002873020),(1171,262470492037476332793191841836),(1172,1085498914319466658),(1173,76473745654672370307825840),(1174,6979870728),(1175,59848580340445931772117127),(1176,468429891147554852),(1177,9334872255941459755036),(1178,139102718148756),(1179,62126567981073),(1180,1842020080779714564),(1181,100615851262099),(1182,8781695141206178586793),(1183,9002893916863466864788),(1184,1139532766213980314),(1185,16980385980),(1186,77380144857964063808397509),(1187,563012082607030332),(1188,77380587521266241387331744),(1189,9003029041897000100018),(1190,62128917299232),(1191,13540387581146570522690),(1192,486445941139071012),(1193,108308875313222),(1194,34088551882790),(1195,140754468847838),(1196,8855464075059792781364),(1197,623995533130310267332200071364),(1198,1139514621721690274),(1199,32989040255012),(1200,37783101313563761207377956),(1201,1126021967331868829),(1202,9335097462319832735908),(1203,3837386668333064380454),(1204,1139514621251829917),(1205,15053034108739421585474),(1206,9224471039422762541239),(1207,544994935452770340),(1208,9003029041897000100023),(1209,6510329948),(1210,117661570228358),(1211,1153058409375637720),(1212,8855464076159572877366),(1213,68723033915421),(1214,68723168157716),(1215,62128917282848),(1216,7584096348),(1217,1026920778719633462),(1218,47832917008422),(1219,9445818464106941382829),(1220,14496727109),(1221,8302007728900203405472),(1222,140754200363223),(1223,6510067772),(1224,68725986803765),(1225,68723637919776),(1226,136901480054836),(1227,468430992404308006),(1228,633901471333153050184327495884),(1229,563017031214342189),(1230,1067415241476603952),(1231,9445818464106941358256),(1232,138000387637410),(1233,68723033899040),(1234,51682885550135),(1235,68727664943149),(1236,7584096350),(1237,139102718148804),(1238,30240126844950),(1239,47832447229990),(1240,10133700616),(1241,563017031214735452),(1242,999901932352151702),(1243,468430992672694351),(1244,9002857884217955877021),(1245,130307430326404),(1246,8892402627794478932049),(1247,10133700628),(1248,110620881945345169050697806),(1249,131952670416988),(1250,131952670416977),(1251,6510313489),(1252,563009331076177940),(1253,1099002567986733203),(1254,8855247856645999853600),(1255,986391683225854100),(1256,508963939007643716),(1257,4612172464368527114300),(1258,851279847053607069),(1259,68725651431484),(1260,16980517039),(1261,141303955292272),(1262,14698561693),(1263,138555176222772),(1264,9194176532),(1265,47832447033364),(1266,7674638254518985392264),(1267,138004615635100),(1268,563007134804615245),(1269,9224227824150620070045),(1270,11275468809),(1271,92368640671764),(1272,9335097462319832473764),(1273,4827785482278566801817606686490711),(1274,137454927175870),(1275,15973703870),(1276,140754468847806),(1277,105007051751446),(1278,123709958054038),(1279,1067457028019355804),(1280,2147647493),(1281,1099002567986733211),(1282,136903761657942),(1283,134154915823637),(1284,108307264618504),(1285,846763051541733516),(1286,131952670416990),(1287,8855256863845388828704),(1288,47832447205414),(1289,1035946675980648595),(1290,136901345738806),(1291,391851654179504150),(1292,47833453879334),(1293,1044961022799282309),(1294,56631627538470),(1295,137454927200439),(1296,29139205685253),(1297,117661570228391),(1298,846764701413179539),(1299,563012079385313297),(1300,68723168157725),(1301,12818284576),(1302,7583793169),(1303,62870636653085369849487502),(1304,563003283762225181),(1305,563000534983155732),(1306,563003285104230429),(1307,68725986730013),(1308,6198808639034266206240),(1309,72845455256526777146785932),(1310,68726724984891),(1311,15973728443),(1312,1135011022027194523),(1313,134154513055765),(1314,9002956971648175480882),(1315,130856783372411),(1316,1765472634030112814),(1317,1126034062429315219),(1318,819734304602374193),(1319,68727664902197),(1320,1098997070764212372),(1321,8389001245),(1322,136904231526496),(1323,495453140528291910),(1324,4058752127208035762198),(1325,508963937195270152),(1326,7674638264415596716168),(1327,1044962122512515238),(1328,1121523316177813670),(1329,6936754982421794029713),(1330,1076487317018214562),(1331,8302007728900404797638),(1332,614085362838499057492575682680),(1333,140754267414718),(1334,6936754985170774499476),(1335,8854932610720404930640),(1336,8781695141208258961583),(1337,1076417492458979366),(1338,563017031214735420),(1339,1071983720075149383),(1340,140754267390063),(1341,8781474434586324025489),(1342,32038674276312695781498884),(1343,56631157776406),(1344,73752223295593263903031332),(1345,56825933763533429223432340),(1346,9445872513900143747260),(1347,1080981565830127687),(1348,56630687973398),(1349,4612194982366663966773),(1350,855771900198109279),(1351,140753462124734),(1352,108308875313160),(1353,62129386848273),(1354,4161241117),(1355,1067447680156934276),(1356,88859885128368867582066694),(1357,8191210148874247389329),(1358,1135011021691650204),(1359,495453140528439334),(1360,137453853196399),(1361,1080990362527146085),(1362,307042076661112988414421516332),(1363,9445872506202756776100),(1364,8781650092566125265041),(1365,62870636653088117823225992),(1366,1130534910794539170),(1367,1071984270167023814),(1368,77380587633871627113767109),(1369,1135007172124975158),(1370,9445818455308029493410),(1371,8892393620047616409769),(1372,9261364533069014925476),(1373,98966516506685),(1374,1153043562075881634),(1375,604183655728356383366185123981),(1376,633901773896662832675353378978),(1377,5192923331761572848966106965803218),(1378,1026919679208005684),(1379,1135032458745421929),(1380,4026900497),(1381,3837377684776531107872),(1382,1085494518957400233),(1383,1085494519158726825),(1384,134154512662597),(1385,563007134804353069),(1386,6493974569610130817105),(1387,981897982156111924),(1388,508963939007627272),(1389,968389381894357087),(1390,140754468716734),(1391,1787965339640979460),(1392,123314603042287727034376258),(1393,4169459613798752714829),(1394,1040457421293019305),(1395,140754266480735),(1396,139102919516317),(1397,16980476129),(1398,968371786755506323),(1399,118209647976595),(1400,88255422209552704338296836),(1401,47832917008403),(1402,4161200147),(1403,68727060406304),(1404,9150589481488167305336),(1405,391851654649405462),(1406,468429893160902701),(1407,1153060609203863739),(1408,98410317651988),(1409,1098997070428545181),(1410,1139529467074879645),(1411,1823994134915096582),(1412,633901773527669405504108732564),(1413,62870636594536924620849285),(1414,53199119357155448965939336),(1415,6383334645811997974663),(1416,62129588469840),(1417,454892702778163205),(1418,4169450606599095320655),(1419,139104194666718),(1420,140754468454511),(1421,16912310332),(1422,1085491220153893009),(1423,8412661156899544367261),(1424,8389484636),(1425,1076422440597127248),(1426,1139543211775533218),(1427,68725651243067),(1428,1117010915222388856),(1429,9999482888),(1430,74962403673991226116571284),(1431,131407076188294),(1432,13429788193594314162225),(1433,139104396099806),(1434,140754468716727),(1435,139104395968702),(1436,9298127387684947132540),(1437,468427692862636064),(1438,30239858483222),(1439,68725651120160),(1440,8389361723),(1441,1153060606586691772),(1442,860291444824621213),(1443,5839044627),(1444,468430992672809039),(1445,9445818460808339390640),(1446,486445941273698372),(1447,20605184100368234123130393486312914948),(1448,140754468380829),(1449,277318517883936931955645480969),(1450,468430992873545735),(1451,134154848600212),(1452,12819341344),(1453,6912925715),(1454,495453140528414807),(1455,118209647976517),(1456,4021858637960634998792),(1457,37782953708079925550268453),(1458,468427692862652424),(1459,19949194611138482535448580),(1460,108312969494662),(1461,57181114761233),(1462,131407277514886),(1463,1026940575633997924),(1464,76171551124778208997392574),(1465,134154848206917),(1466,9297974246605583335548),(1467,1085495069048881318),(1468,495453140528439383),(1469,968378385771675814),(1470,4665486585927598045061330173493350),(1471,508966138500743185),(1472,58830852235332),(1473,1153060609002840271),(1474,1153060609002479789),(1475,8892262985418631422092),(1476,1085494518219399313),(1477,139104597450940),(1478,9335079421528614609044),(1479,2271899778577775274351287710793772),(1480,6510329873),(1481,8892375605650314944687),(1482,139104395632813),(1483,981902380337037398),(1484,1121515068565520532),(1485,1801474489457229870),(1486,68723436609568),(1487,130857119236286),(1488,122060220711062),(1489,76473561164678446676459677),(1490,3837386693622704234528),(1491,468429891281420293),(1492,47832446959624),(1493,7674552679528794259592),(1494,9335178535360469500129),(1495,68723637919792),(1496,1324087980348203017),(1497,2150158273491163044394182490865668),(1498,1026940575633998021),(1499,1121528813870366817),(1500,9445804950009457393862),(1501,1153054010657570978),(1502,77380144785882828458180765),(1503,68727664812061),(1504,1576312102623821902),(1505,136905372795095),(1506,51682885648403),(1507,1126021966526472382),(1508,1080987069898653895),(1509,68725987065885),(1510,53332622442513),(1511,68726724976693),(1512,999917328870326343),(1513,999917328869679127),(1514,99515802632220),(1515,1080983771162443888),(1516,896315842521899142),(1517,32040076422541273222185026),(1518,122602056712224),(1519,9445858997602965242062),(1520,4612235519711314026566),(1521,77380144857964063808045201),(1522,62129319985231),(1523,7564011834922329342097),(1524,2535563673064743729522496907083842),(1525,140754468872397),(1526,8892267488468502978700),(1527,140754267545775),(1528,6493974569610130817159),(1529,1121530463808979160),(1530,122608901873746),(1531,5838733319),(1532,8389115933),(1533,4612154448320548937796),(1534,563007134804754509),(1535,1842000837849948164),(1536,563012082607030325),(1537,98410317652004),(1538,9445858993754137485446),(1539,1080989266169765993),(1540,508966138500882449),(1541,8486475169637499846790),(1542,8449424029661579591814),(1543,99516138307731),(1544,126455112474729),(1545,62870636653085369849487496),(1546,9335178535359663800493),(1547,134155117035668),(1548,73753367372096930460377261),(1549,131952670613609),(1550,9187550532977523703905),(1551,9003074085041173471396),(1552,1121526065091354820),(1553,100616589467780),(1554,118761685827734),(1555,99517077823622),(1556,9187519006128649724039),(1557,262471701406067351385574752260),(1558,134155519844500),(1559,62129386864657),(1560,508966138433806372),(1561,563003285842878496),(1562,563012082338471968),(1563,574474002033391384641664237702),(1564,123709084868675),(1565,5839020087),(1566,8302007728900403363860),(1567,9224471042172816867506),(1568,1946337300),(1569,3557007382),(1570,15101255830),(1571,134154915823749),(1572,136903694893189),(1573,1076417492459208774),(1574,53328260284436),(1575,53332488618013),(1576,139104999973054),(1577,9187528000683587739782),(1578,6509740052),(1579,508963939276185677),(1580,123709756686490),(1581,1153054010657718447),(1582,1153043562142892182),(1583,1153060607324987597),(1584,139103322136766),(1585,1153058959735447774),(1586,66528037576771),(1587,1153045214162190481),(1588,131956831363177),(1589,544996034964373574),(1590,5839020054),(1591,9445872507299181199522),(1592,139102718189701),(1593,1139548161054703841),(1594,1153054010859184318),(1595,1013431976446263441),(1596,9445818456959444320401),(1597,9335137992517187010705),(1598,51682885484599),(1599,10847144930335655092230),(1600,29140413816852),(1601,1040455772629680294),(1602,140753462108350),(1603,140753663287486),(1604,139105000063164),(1605,77380587633871624294744226),(1606,62129789796369),(1607,756691059061342340),(1608,9445854496203099398360),(1609,9002984000950977872051),(1610,1099004217589399685),(1611,12215287929),(1612,2147647505),(1613,972895731106570390),(1614,131956697145449),(1615,68723033915428),(1616,139104932839614),(1617,436896996301971476),(1618,9445854496202428293336),(1619,1135039063399170237),(1620,999917878962176135),(1621,1080994217999245484),(1622,136904097587335),(1623,8560068465856640852101),(1624,72846340682231216505757705),(1625,139104932921559),(1626,999917328870719623),(1627,9187577559523157352663),(1628,1013428677844287623),(1629,76473561187228334476247204),(1630,71637304344289428509073540),(1631,73752924623204367514050724),(1632,1153045214564909213),(1633,73753182904656193364926645),(1634,1153045214162247888),(1635,134154915315859),(1636,9003051565391419875492),(1637,391858251249393671),(1638,131957302001805),(1639,1044962120431952038),(1640,138005085454484),(1641,68723637747741),(1642,122601385639958),(1643,9224443998025533767702),(1644,1153045214162182304),(1645,9482725463602595774642),(1646,12839492372788973019164),(1647,9335097462319832539309),(1648,8191210153272293834887),(1649,131951059804241),(1650,5071206587893929989214439466221718),(1651,137454457438383),(1652,69823804902881143901438114),(1653,139104932970718),(1654,1013428127752831126),(1655,9445818456959444689056),(1656,508963937866604583),(1657,139103322169540),(1658,20605326119329653072614739004164243522),(1659,1013429776952729733),(1660,810716109090504756),(1661,15235317908),(1662,53332622811168),(1663,1139547611097530584),(1664,30830043577577798159613956),(1665,12876304794493026664514),(1666,262463237744553761983627837444),(1667,19949268479188366558019588),(1668,1747451633954234372),(1669,1071983720276615337),(1670,9224371956382669381779),(1671,32038674285319895036256262),(1672,508967238012510256),(1673,1008926177124515936),(1674,262470492037476332790507159556),(1675,468427693399597124),(1676,15101255863),(1677,1067448230181314708),(1678,262472305979671133941301526556),(1679,103915929854108),(1680,55528894382125),(1681,8560329705974398238855),(1682,8560329705974398263431),(1683,119687567288493311217205314),(1684,9224444015624163000482),(1685,115461875736709),(1686,1652879341253935148),(1687,47832917008437),(1688,117661570228361),(1689,132506655170726),(1690,1071984270166999175),(1691,508967238012370989),(1692,1040453574143393927),(1693,9187514498681939878094),(1694,2535581007852476998544656895000622),(1695,269899643983874462136911577092),(1696,126457663250599),(1697,423386199232012307),(1698,56631157776439),(1699,55528894341140),(1700,20856405592772658254225414),(1701,90713736257586),(1702,47833453936695),(1703,6509723656),(1704,8389492795),(1705,18777597050402363529304283675741339692),(1706,1062977070778040484),(1707,2150158270771006118244577152786476),(1708,8560329705973257527431),(1709,7181320242),(1710,468422195371114503),(1711,68727060545581),(1712,6510067760),(1713,90713736257556),(1714,56630687809591),(1715,508963389252026455),(1716,20856405592772658119983110),(1717,105009199374389),(1718,2109625644049131934423140899274756),(1719,144296838723706290810587421937615167987716),(1720,17614360195764928077464284904494039061),(1721,103907406004244),(1722,30238717411347),(1723,2150158270771006118239077111218180),(1724,68723436593188),(1725,468429891953074246),(1726,125351507066948),(1727,2292174755704676234238832587186220),(1728,47832446869511),(1729,132506655170758),(1730,1139536056761974838),(1731,810716110164623412),(1732,9445872502353995628598),(1733,1139536614839418976),(1734,139104395968695),(1735,26297162090371741957390355),(1736,9445872508951535845545),(1737,747659117976141924),(1738,1139537714419056815),(1739,9003096605238333579460),(1740,6641575525653079162932),(1741,89617714692196),(1742,73753367372096930460311721),(1743,32040076422541273087926338),(1744,1819512527802261548),(1745,981897982156128310),(1746,9298172442926566744188),(1747,1035947774888738918),(1748,1085494517078237350),(1749,109407246106646),(1750,9003096601389706879145),(1751,1085493417432424617),(1752,170158797597617918186886011465999340421166),(1753,119860593524904),(1754,9445858998152183775394),(1755,140753663410351),(1756,105015844110498),(1757,88859885128367218314625047),(1758,59243416400319521383055493),(1759,68726725247029),(1760,67623992074276),(1761,633901471333126028036807459020),(1762,18112131092258351762118115267283402758),(1763,247607957420766206619247853574),(1764,1819512527668027438),(1765,92369446740029),(1766,224306815295565),(1767,85771570913308),(1768,47834259185671),(1769,468430992873914404),(1770,42041906573286160531193399308411109521),(1771,140752388079727),(1772,9445732859425439613078),(1773,68723637968928),(1774,1040457421158785193),(1775,42040263495061917167090103663262236805),(1776,6494042131851214160008),(1777,32040076422542922489626690),(1778,1085469776657326242),(1779,76470978287234057325674641),(1780,123706333429814),(1781,118478567708927282362368006),(1782,1153058958460182727),(1783,1153060609204297933),(1784,1139543209023864860),(1785,981897982155915292),(1786,1153060608666869925),(1787,1008906933187117108),(1788,6752319077325906935860),(1789,123160269258848),(1790,1008928925903585376),(1791,9445818463007362359465),(1792,62126098341920),(1793,76470978332271153312407700),(1794,1324114369768120326),(1795,1008906931979452512),(1796,32988369035296),(1797,468425493705179204),(1798,468422195505823751),(1799,490925348289396781),(1800,9445818456959444705440),(1801,549700692219197857197966205078),(1802,10884056434532395089986),(1803,10773348928149528936452),(1804,100617260679191),(1805,824256599484006420),(1806,1116993323036344440),(1807,75264155684703894810968198),(1808,14942254549157745410052),(1809,72544367756494956485935258),(1810,9335178538109449806012),(1811,9335097462319832473769),(1812,136349106503689),(1813,9150598490336890331256),(1814,1117016417612955768),(1815,9335151511562809516192),(1816,136354408792184),(1817,1139548160853319905),(1818,76473561187226685007012004),(1819,9335119980315284979874),(1820,1135039063399112876),(1821,140754267414591),(1822,391843406298660871),(1823,463924093772226582),(1824,109407246106679),(1825,4169432591651031146543),(1826,2292169807571370293487072987627524),(1827,508966138500735024),(1828,88516524957716),(1829,180241),(1830,8597119579990615269518),(1831,1126021966526398639),(1832,619044980570633608879127371896),(1833,1121530463204942040),(1834,1139537714419056847),(1835,9150661547879103561848),(1836,76473561187227784719966372),(1837,57179973926929),(1838,98965710602249),(1839,8301845569623447470102),(1840,596757225156504618829234905250),(1841,68726724927508),(1842,5838635015),(1843,262470492369526738817313333252),(1844,136349106503713),(1845,75566719199019676841803926),(1846,237713202851774110547277037572),(1847,16644489269),(1848,1135007721545826428),(1849,76171182140333495109787796),(1850,1116971880479072316),(1851,824256600089084054),(1852,9445818456959042035872),(1853,140752589619357),(1854,986376289861664908),(1855,89162190343223924555874370),(1856,17614360195764928077432756408097587204),(1857,837764099563724943),(1858,837766848812695697),(1859,1139547057448484960),(1860,140754468790447),(1861,9335151503312847913117),(1862,596757225156310956348273868950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a3e51681a10f85 0x2cd2748c0290589 0x115c1ef4e9389ea 0x3a5e1ba86369d2b) (w 0x3a6628a851d1b45 0x2ca74dc9690d9d 0x38d44094e9d833a 0x10f456e4e9f8362)) (q (w 0xd8a750c6a70dce 0x8ca751c7eb0be6 0x16844634ea5813e 0x1842c54ea7915a) (w 0x32ee3428cba9d53 0x3962755c61f0b11 0x20aa72cc68d039a 0x16644524ead8b2a))) (q (q (w 0x17cc6ff4eaf9156 0x8cc1028eaa9bff 0x3ac62f982329d57 0x193a759c3650465) (w 0x297275ac5f30496 0x27ac1194eb7851e 0xd3c30c8c6e93d7 0x38c459a4eb992d2)) (q (w 0x18e631c8c6e9d77 0x18e275ec18b0fad 0xd946dc46398be6 0x307e2d38c1e9b73) (w 0x27e275fc61f18dd 0x112c2944ec18c46 0x38de3558e368897 0x27aa761cdfb1669)))) (q (q (q (w 0x27ae36985f906c6 0x36ca762c5f70d95 0x14546d34ec78a2a 0x3b2e15189269d93) (w 0x1b42766c41510dd 0x38de4b486cf1c6e 0xd42760cea11d81 0x3b343654ecf8622)) (q (w 0x39de0fa8e769d9b 0x37d62fc8df513e1 0x29c2768c2811b91 0x187450f4ed38c3e) (w 0x354e3048d529dab 0x24276bc61d11b1 0x19f423a4091807a 0x31c62628c7088eb))) (q (q (w 0x2e0a652c67f1949 0x168462b4b838de6 0x23160d088c498af 0x389276cc19f07f1) (w 0x1a1471a4e258cfa 0x3a7e0db8e9e9c6b 0x2c92762c6851d89 0x131c69d4edb8a36)) (q (w 0x363e1548d8e9a77 0x18e275cc6f11d71 0x21dc76146398c86 0x38de3428e369d87) (w 0x354a69ec5c51a79 0x77c4b34d538b8e 0x31fe0038c7e92cf 0x27aa728c6731ca1))))) (q (q (q (q (w 0x4c6ef49eb8d0a 0x3a7e3428e9e9bbf 0x363a5bcc59716f1 0x6745874d8f88f6) (w 0x39461b68e50961f 0x377a4f5c96913d5 0x36546454ddf833a 0x13d463e4edd95ba)) (q (w 0x1fac6318edf86b6 0x3b8e37786a71dc3 0xdb41b2c3651581 0x3ac2560c6a7100a) (w 0x25a436786d10d56 0x3b960ca8c989d63 0x2142712c3251c49 0x19cc1774ee78c42))) (q (q (w 0x36ae6d588669dd3 0x384a775cdb71d61 0x2c9254dc3631536 0xd943f54eed8a1e) (w 0x3bbe37886a71d12 0x185c30c84031579 0x393a778c6ef12ae 0xd62727c51d06da)) (q (w 0x3bce2a185a90c3a 0x324277ac4610a71 0x19f44834ef78df6 0xa141408744920f) (w 0x3ab675688289df3 0x1b3277dc5a31051 0x17cc75a85890cd2 0x1fac308836305ce)))) (q (q (q (w 0x14da173c6a70de2 0x37fc1b145f38a06 0x3aaa366c6f10fd6 0x2b326ffcde5044e) (w 0x2292366c6cd036e 0x167444c4eb58b3a 0x3bfe2ce88429dfb 0x3bba780c59d10b1)) (q (w 0x168c44b4f038fe2 0x257457f82329e0b 0x168c75a4aff8d12 0x6dc30885889d6b) (w 0x168c4024f078366 0x7c00a83909e13 0x2a8c7574f0b8036 0x19dc1588eaa9547))) (q (q (w 0x3c362d2885e9d5f 0x15a2787c5a51091 0x2f5a788c217064e 0x16b44194f138a02) (w 0xb9e17c87e905ce 0x20ea78ac2a50585 0x3c5e6a382c5037a 0x1bbc749ce930a51)) (q (w 0x664419883108aa 0x3c6e37e89029e33 0xe9a78ec833104e 0x68c07684951292) (w 0xcc471287cb0ce2 0x252637e84cb064a 0x49c03987ab06fe 0x49c0378f169c4b)))))) (q (q (q (q (q (w 0xa0414387ab1292 0x20a441688211c4a 0x17ce2f98db29293 0x61c29e8cd918be) (w 0x132c37e88731292 0x1a1c41988271062 0x207c173881d1e32 0x2526240896c85cf)) (q (w 0x36ca712c4610a69 0x37d42fb82331292 0x3b4c77986ef0d96 0x1fa440f85a90d4e) (w 0xb9c2a186871066 0x39c241893485cf 0x286c01f84969293 0x21ac4754df5874a))) (q (q (w 0xbfa435c6870d4e 0xb9e1738f198d22 0xdf278fc1f50465 0x582768c3791da2) (w 0x2d2790c07f01da 0x56c099817119ee 0x3c9604d81829e47 0x3c843d04f278a1a)) (q (w 0xe7c2b3493b9276 0x23fa794c6870bee 0x277472b4f2b8d0e 0x395e2fe8e310dda) (w 0x6f44568f291ca1 0x8cc12e8dc90e22 0x6e419887e31cae 0xac436982c30582)))) (q (q (q (w 0x3ba414f86770cf2 0x205c43f88bf05de 0x3d407c80fd06d6 0x2e6a728c1ef0d0e) (w 0x39440904b9b843e 0x394617382f50332 0xa7c4df8a2b05dd 0x9b41194e578582)) (q (w 0x6640f78e569e5b 0x39461738e51064a 0xb9c72882f51141 0x394417a884a9ca3) (w 0x322c56e4e5185ce 0x217a72bc6a70fe2 0x3a6436585f11352 0x1a9c7448e5709ea))) (q (q (w 0x394443088550dde 0x7bc61b4e518d0e 0x395e0c587e2986f 0x377a797c0711441) (w 0x16c478d4f3181da 0x394443b88611e67 0x1dac1bc4e5185ce 0x18123b5c18b1882)) (q (w 0x18161bf812704fa 0x39dc10a80771c0d 0x1f5c3db89690516 0x18140cc81951002) (w 0xb1414f81b90ed6 0x7bc47f83250582 0x39de28a8ad691ff 0x21ac11982b11c35))))) (q (q (q (q (w 0x1fb441f81991d12 0x181247fc1ef11fe 0x2c043b546059ac6 0x934369476b8662) (w 0xb0c75581b9042a 0xa7c0da86770562 0x7bc15d86a703de 0x2c0419286049603)) (q (w 0x48409380f500d2 0x2c02302c1ef0332 0x48409380f500d2 0x24ec33b80569ac7) (w 0x1f5c0f782bb1602 0x3b403b8dde9277 0x6543db893b1c0e 0x24ee3eb8d63030e))) (q (q (w 0x339c667866317e9 0x24ec19289690582 0x1dac30288010fae 0x1262302c6a703de) (w 0x32bc079893b899a 0x389c4ac845b0f5a 0x19e415882b31d56 0x7bc34884a10cee)) (q (w 0x20fc42487ed0d4e 0x150c0e78a1a9603 0x1e8c5878b0097eb 0x256422d87ad195e) (w 0xac41598eab1c4e 0x6644df82bb0cee 0x18143f6883f1092 0x23fc0f786f10d4e)))) (q (q (q (w 0x181634382e71ca2 0x23fe1c8838d10cd 0x1bcc745886b1d7d 0x181643b860492b3) (w 0x1c2c1eb83951a4d 0x3e407e84a700e2 0x11544a68121024e 0x26ec36949bf8332)) (q (w 0xb041928495188e 0x1a9c15d829f0cf2 0x1e8479887b69603 0x6640ca80690fae) (w 0x43408381210246 0x2c060f78b0101ea 0x20fc42489bf1081 0x2c024dfc8451072))) (q (q (w 0x13344df86870ed6 0x26fe0f786910942 0x3c5a580cdc91e2d 0x3e47104ccf86e2) (w 0xb0458983710242 0xca419a87429ac7 0x16bc43b89be8653 0x18142c882e70b56)) (q (w 0xe6449842e79ca2 0x1d8a302c1bd1626 0x12ac46d847918ae 0x26fe20983a69263) (w 0x13e427b84eb1a29 0x25344bf80f901fa 0x154e01585529c37 0x1a9c379850f1db9))))))) (q (q (q (q (q (q (w 0x3afe13f8d609c43 0xb9e72882e7192d 0x4ae26b87230255 0x1c8e1b182b105dd) (w 0x21e264bc2a30581 0xa84170812106e2 0x388441f4e5181fe 0x1a1c3f680ff18aa)) (q (w 0x4aa173c2e71ca2 0x363c39884ab0282 0xc0c68081e508f6 0x21e4132806f00e2) (w 0x34bc1718ba90242 0x3fc16b80050542 0x50607387a28257 0x3882512c0e71449))) (q (q (w 0xb126c7cf33102e 0xbe2704c32f1c12 0x1a1c74d4edd85ae 0x11c467b83a69d37) (w 0x163a67bc413085e 0x33dc1028bb50866 0x2c2429c834f0826 0x19bc33886a9093a)) (q (w 0x1a1c5848ecd068e 0x1694318434f8a72 0x31ee0d08c7a99ef 0x100c00d801f0715) (w 0x1272798c3a5073e 0x545da801f071e 0x219a799c4030036 0xf7c1c983a919f6)))) (q (q (q (w 0xe4c67d4f3587c2 0x11c1d88c3707ba 0x3cd422783f10e26 0xe545d943b18942) (w 0x31b25d9c3e107be 0xf7279bc92d0232 0x12044b14f39880e 0x21ca79dc6a912c7)) (q (w 0x3bdc37e84cb194a 0x20da79ec67d0996 0x21dc3eb4f3f932a 0x1d8c1c98b809e83) (w 0x11e462b83ab093a 0x12ac25788db08ee 0x13341a7892d09ea 0x16442d58d8510e6))) (q (q (w 0x35f27a1c6870942 0xea41e583b115ca 0x13d425584af08f2 0x3cd422184470a72) (w 0x1a1c6c785a5125a 0x1edc7448de68763 0xec67a183b11002 0x379c23b861f19ad)) (q (w 0x1edc353836b126a 0xec43798801099a 0x6547a082ff0942 0x37c06b8187023a) (w 0xec617380db01c2 0xa14140806f1a09 0xd441bf81250602 0x1bcc3678257064a))))) (q (q (q (q (w 0x1f443eb86a715d6 0x1d8a496c6870fba 0x11e462b83ab043a 0x1d3c25584af06c2) (w 0xde4006870b0502 0x13d46c28c6d06fe 0xd3e584834f064a 0x2d6448d4b098b56)) (q (w 0x2c24296c52d15ba 0x2c2634385ab10e6 0x150c61b801912b1 0x14b41a74c578d0e) (w 0x1bc5848c5710e6 0x25621a7c6870942 0x1a1c092834f0fd2 0x21cc2408f30869f))) (q (q (w 0xd8c7508935092e 0xd3c40084cd10d6 0x25a4190434f8942 0x163c303861f0c62) (w 0xea41e7882703de 0x11dc33a84ad024a 0x133435385a5126a 0xd3c37988a11002)) (q (w 0x35c25083b1125a 0xb9c06d80e101be 0x1fc47108854869f 0xd3e343834f0763) (w 0x1f8444f895910bd 0x1f3a296c6871026 0x7bc17f492d9e82 0x24d433c89598576)))) (q (q (q (w 0x35c2508877099a 0xd3c07a83b105ce 0x1a1c17380df0a5a 0x4940378d00869f) (w 0x1bcc71d8d2e8763 0xd7c680452d8d4e 0x2c266e88d2f05c6 0x14b4266893508ee)) (q (w 0x38406b856b0942 0xa8407f82e701b6 0xd3e1a782d7000a 0x14b63538e891d35) (w 0x7a4cec2691339 0x36046804135826a 0x14046f94c57824a 0x2bac6318b830be2))) (q (q (w 0x35f637887d70d4e 0x213c2f885011e65 0x1a9c5758c631706 0xd3c34386f101ae) (w 0x20042964d8f85ce 0x37c6be8d8f1be7 0xd3e1a786f105ce 0x27063c8896b1381)) (q (w 0x1c2438984ab12fe 0x345c7068119023a 0x125c23b839315b2 0x169422a84cd126a) (w 0x36c07080d70942 0x1c4c4e04d178a3e 0xe4c23b8e0d0e12 0x133427c84970932)))))) (q (q (q (q (q (w 0x169422a8981129a 0x6644e0c51f0942 0x36c07080d70ad6 0x1f8c3f087d10d0e) (w 0x319468b4d7d81be 0x1cc6ef87c09b1f 0x434092879500d2 0x20c40f782bb01ea)) (q (w 0x25242b58d8f0332 0x128426689350cf2 0xd3c6be80d70a3e 0x3b547994e3b85ce) (w 0xf411683a102da 0x38ec4ac84971c3a 0x120433c86a70d0e 0x147c25084cd126a))) (q (q (w 0xb9c1a78d7d01ae 0x3fc1508b0882db 0x36c0708d8f10be 0x147c266893508ee) (w 0x2566250800501ae 0xa2c04c836d04f5 0x6746f3861f03d6 0x363e30e8f309613)) (q (w 0x392c3e18b091065 0x256440b886101fe 0x35f406b856b02da 0x4920b6c2e7069e) (w 0x245c0b6434f8332 0x37cc3eb416d85f6 0x21ac5ee8abc922f 0x35f628e8cea92b3)))) (q (q (q (w 0x1f8422a819912b1 0x37ce74480df0f92 0x6cc0db8e1f0fd1 0x12846f9852d0032) (w 0x35c79e86ef122e 0x3c1c645491781be 0x3a2448b85ad0fd6 0xb9c37786a70cfa)) (q (w 0x181c50f416d82da 0x35c2b589c0922f 0xb9c06e80d91072 0x1a1c710883f031a) (w 0x5b4424884b0fda 0x1fac5f78c8a9383 0x2fbe35387ed0de2 0x116c40e8b090f59))) (q (q (w 0x388441f86a70b4a 0x212c5f788490fda 0x35c5f789c10f9a 0x27060b6868705ce) (w 0x63422a87ed12b1 0x3a2429688490f9a 0x20fc37787ed17de 0x5b434389c11e7a)) (q (w 0x161a173c2e701ae 0x2566337858f040e 0x350a4e0c4790955 0x6746f34b0988f6) (w 0x350e0c9852897df 0x2d26f3c2870f55 0x21e44304df38126 0x6a76ac3311c77))))) (q (q (q (q (w 0x2b4279ac4130866 0xe9c4d54ad181ae 0x3d0615982ee9e7b 0x12527a1c4810931) (w 0x3d1e3438f458902 0x1a927a4c0df11a9 0x37c62646a5843e 0x35ea7a5c0ff189b)) (q (w 0x197c5404d7b889a 0x11e41f84f4d88ee 0x3d46240867a9e9f 0x3d4e0da81b70806) (w 0x8cc1c783130cf5 0x100c00f80150036 0x1fac64385150a8a 0x1fae4ec86a71942))) (q (q (w 0x3d4c1fe851d1de1 0x21ac36787eb1916 0x2fac3538687109e 0x185c6be47eb93b2) (w 0xe3c079849c9afb 0x100c00f80150036 0x3bc634385f71e62 0x19ec24e80cb056d)) (q (w 0x3d5e1b68c8a9eab 0x26ec24a4f598d4e 0x3d6e34386cb1892 0x3cc27aec0df024d) (w 0x364616d8d910d52 0x36d27afc0731d29 0x1a9c6a287e909ea 0x3b8c4154d45972a)))) (q (q (q (w 0x6dc40388089b6b 0x28546a28db49dc7 0x36d6732883a9a8b 0x3b0a7b0c6710929) (w 0x14046314ec397d6 0x3d9628e8db69ec7 0xbea47dc54711f5 0x335446c4ec39d86)) (q (w 0x48406b893b08ee 0x31bc42a80ff0942 0x2bfc3eb86190316 0x1a1c4358ec316a2) (w 0x2a41194ec39002 0x19bc3558e271bca 0x2372054c5b50bd6 0x18146da41898312))) (q (q (w 0x8ca355c2c50376 0x140462c83151b6e 0x36043884db58902 0x246a7b3c0db01c2) (w 0x36d643586871b6a 0x3ccc00f8eb901e5 0x36d43438da3002a 0x36d63438beb1236)) (q (w 0x19842a08d0105c5 0x360424e83930a9e 0x49406b80dd01b2 0x1baa7b4c0ff0242) (w 0x3d9c3a14f6b9eb2 0x484092835f06ba 0xa8407f8d2f1a42 0x1a1c6238f3c9ecf)))))))) (q (q (q (q (q (q (q (w 0x3db60548d909e7b 0x2a223d3c7a714b1 0x335456e4f6f88ee 0xd6c06b849d08ee) (w 0x3fc3438d2f10f2 0x29641ad8dd699ab 0x3dc607f8dd79a9a 0x347c76786230dd5)) (q (w 0x3dce06380f29d9f 0x2494021866f1985 0x10e2d985eb05b6 0x26aa492c6711e79) (w 0x1b3c4dd8cc38ce2 0x3cf616780f10da2 0x1a743f4863915d5 0x18e634384cb05f2))) (q (q (w 0x249279ec6871e79 0x3b363438ecd18be 0x2396265868711c9 0x1a1c3548ab11e8d) (w 0x1b3c2ac8cc29563 0x136a661c6870da2 0x136e3438f311de2 0x6c778c403071d)) (q (w 0x252411686711d8a 0x136e79884db1356 0x3d1e2658cc31e35 0x3dd6418859b1055) (w 0x181272ac50b1ca9 0x2e1457f4f7781c2 0x3dee27a84ae9ef3 0x3df607f8f719ee2)))) (q (q (q (w 0x1fa43438f5913f1 0x321c7b28eb29eff 0x2de43038f7e9d67 0x14747634f659052) (w 0x1a9c4158c631d8f 0xd927b2cf6517d6 0x3b221b2c6eb1b6e 0x20244218b250a3a)) (q (w 0x14545924ec997d6 0x2b065608c8716de 0x1a9c6378e9906c9 0x181c5bc4365972a) (w 0xb9a1b2c36518df 0x13ac2954f7f8572 0x19227c1c44d1f03 0x20145604f858a82))) (q (q (w 0x3e1e0ee8ee89583 0x1a1c55382d30939 0x23ee47d8f6485a7 0xca2553c28f0465) (w 0x3d961be83790502 0x1c2a7c4c2690c65 0x3d843674f8b81b2 0x23ec4184f618d0e)) (q (w 0x253427a86e891f7 0xc94353837906b6 0x2e6a47dc19911f6 0x23ec7954f8d84d2) (w 0x64c4a648fb904e 0x3e3e209846c9e57 0xdfc1bc82851b41 0xca44ce86d29f23))))) (q (q (q (q (w 0x64c1bf8d61064a 0x49c0128144933b 0x3cac418402581ba 0x1d84228891e828b) (w 0x64c1bf899d064a 0x3e4e15c82fe9e57 0x3d342564f958d22 0x49406b8b4f009a)) (q (w 0x9449c81bf1882 0xfc4493872b061a 0x13e40c984eb1a4e 0x9403e4f4d89ee) (w 0x1c6403ec30d028e 0x14ac2288ae1124e 0x20841bc8f951e9a 0x13e44188193105a))) (q (q (w 0x11447c0471989ee 0xa1419487189f03 0x116c3598f2b0502 0x3e0441084f90ec2) (w 0x51427b81931062 0x147c47d86f10d4e 0x1bc4603882d0d0e 0x516414851f11f6)) (q (w 0x1c6628f86f111f5 0x287a7b7c0f51edd 0x1aac40f8d1718de 0x20b441086911ece) (w 0xdfc4c782610d4e 0x3bc5c646ab8332 0x2074355883098df 0xdac6118e6a8d57)))) (q (q (q (w 0x3d9c192881f1e42 0x31bc40e82e70d56 0x66450684f5033a 0x20c4353845b0f56) (w 0x5143e58719180e 0x1a1c4108829105a 0x2c7c55f8160828b 0x2afe68184f28d57)) (q (w 0x301e30483b511f1 0x12b2670c09319c1 0x13947954d0388f6 0x3cae38287549a2f) (w 0xebc32f8dbb095d 0x13942934f97919a 0x2a947c44f9989ee 0x20c2552c3350652))) (q (q (w 0x3e2628f88fb0de2 0x494257804d169d 0xc3401289391882 0xa141948927131e) (w 0x2b843b0899d0502 0x3e047cc86b3105a 0x14a4224852707b6 0xca47c8881e8893)) (q (w 0x345c3038281143e 0x1a9c359852b19ea 0x3e04410882d0ec2 0x249c03e898e933b) (w 0x1d8414082850652 0x1f67c0873d0e2e 0x1f41bf8aa51ac1 0x20b43b0899d0a42)))))) (q (q (q (q (q (w 0x116c7c086b31042 0x112427c84f50d4e 0x1a1c7cc8f890d4e 0x2832224c1450a8e) (w 0x380a38bcf890c4a 0x20ac04280d719ce 0x129c1d780b30242 0x1a431b83d704fa)) (q (w 0x24c2f38411081a 0x260422a8779157e 0x6742668949045a 0x1bc4418845b0f56) (w 0x1fa441687cb0d4e 0x1a1c25086b31042 0x51428f88fb0d22 0x13dc27c84f50892))) (q (q (w 0x7744fd41458e2e 0x5160cc81448893 0x306a38bc01b071d 0x2b820a2c1450e32) (w 0x1c66294852709ca 0x11e4398876519b9 0xca247dc8cd1f2e 0x1d844cecf911c02)) (q (w 0x24c61d5893093f7 0x173e14489210b9d 0x248642f82f11091 0x22c2080c1010d25) (w 0x29ba349c5c716f2 0x2922506c5c50b8e 0x2de450e874104ce 0xca47c846938d26)))) (q (q (q (w 0xf5c015839c9493 0x3e0c3e74a6f87be 0x1fc442c8e9b0d26 0x318c59a8db710ae) (w 0x2a9635386250de2 0xf7c5658e7f1761 0x2de450e85410c16 0x349a68bc455075e)) (q (w 0xf5c2068a6f0eae 0x340a7c4c52b1c07 0xe54693870b0202 0xebc3df83d70732) (w 0x1ee03d81609a07 0x3e427cbc66f0b1d 0x27ea7cdc7611b92 0xebc7be4f9d9f02))) (q (q (w 0x18c42088abe9f3f 0x38406d87129f43 0x14a41e784ae9f47 0x1c2c7c18d271f4b) (w 0x125a7d3c02701b2 0x3ea60778b050fea 0x340c7c44fab899a 0x340e1d782d7000a)) (q (w 0x3372775c6f11dd5 0x14a429384ab08f2 0x183422a8d0299bb 0x13e41d78a590b8e) (w 0x1c143c8877119ba 0xd7c6c08d010e12 0x49417180e101b6 0x1acc07f8c551a5e))))) (q (q (q (q (w 0x3d2c15082d7000a 0x3eac6444cdd8332 0x25bc4534d03869a 0x3bbc42781bf1d92) (w 0x211445d872d0de2 0x2c1c2e2880d0432 0x86609280271f4e 0x3bbe3f68e9b0f99)) (q (w 0x36dc7778b511be1 0x1f82777c6a70de2 0x86477788491a06 0x1428f86910942) (w 0x36047d284f50d4e 0x337407f8c55024a 0x2c4210cc14505ae 0x235a777cfa708aa))) (q (q (w 0x14aa7d6c4ad05ce 0x2a8422a8fa19f42 0xd6c7d68d030fba 0x3bbc38e847b15ea) (w 0x13e427b82190c4a 0x36040138fa509ea 0x1acc07f8c55024a 0x51428f86910942)) (q (w 0x337416b86a7000a 0x345c7c442198332 0x15c266ec455075e 0x22d2681c65f0946) (w 0x5438b4d17929a 0x8cc18985150cf6 0x1b9c75086191ea6 0x263c525835b15ba)))) (q (q (q (w 0x213c43583250a8a 0x1a1c3788beb1716 0x23ea38bc6a705ce 0x86435988cd11e2) (w 0x1c72478c5270a52 0x1347d388fb88f6 0x48425584af004e 0x2122777c3db024a)) (q (w 0x23c441b8717129a 0x6f42a948f18432 0x1c5c68b45539442 0xb9c478821910b2) (w 0xa44078dba8e2f 0x48409384a71272 0x2afc39980df101f 0x13dc27c8d2707e2))) (q (q (w 0x1ce639c880e91e3 0x1ce407080db1139 0x8644278aa48e73 0x1c5c27b84f909ea) (w 0x27ac5a688aa901f 0x287c79d8bd70c42 0x203c42f88130fc2 0x1014275840d0822)) (q (w 0x13d410c86b311e2 0x15d2407c6a70e2e 0x128c478cd031222 0xfc43c887390cbe) (w 0x203c295844d0e82 0x1c5c27b84f90432 0x216c6c688ba8e73 0x146c6887a901f))))))) (q (q (q (q (q (q (w 0x13d410c880f0e72 0x86438b8cdd0e2e 0x171c2e48b5c8e73 0x79c53d47398e72) (w 0x15c43538aa0901f 0xe14002838906d6 0xca47a6898e870b 0xa14140876119ea)) (q (w 0x14ac7d0890d1f02 0x212422a84f709f2 0x1a9c37686f10c0e 0x20dc422836b166a) (w 0x1a1c35983850e72 0x1ce638b84f50432 0xa04550cecb0581 0xcc406f8f81050a))) (q (q (w 0x22d422a8fa10c6a 0x1a9c37686f10c0e 0x210c438836b166a 0x13dc39c88591162) (w 0xb9c38b84f509f2 0x399a38bc2190d66 0x25bc2a786490062 0x1bc47cc8ac10a82)) (q (w 0x2d4447585d51be2 0x1c5c3788beb109e 0x1ce4178885e8e73 0x1c5c67e82b91dde) (w 0x216a39cc1450432 0x8640a2873905e2 0x215a39cc94d0e2e 0x1bc45f5884f06ca)))) (q (q (q (w 0xd9610c87f10e2e 0x97403e82851e99 0x25744c7837f0f9e 0x1a1c3598325069a) (w 0x13dc27c87170572 0x1f610c87f110b6 0x153c0dc8393127d 0x1a1c36985d512de)) (q (w 0x48406b88eb8a82 0x1c5c343845b00fa 0x17645a6407d8e72 0x1cc438487410736) (w 0x129c07e80f91b76 0x13dc27c854100fa 0x1f610c885b0e72 0x11541d78e031301))) (q (q (w 0x216c1b2885f00fa 0xbc435382190e72 0xe1203ec1450e2e 0x1f603e83db09ea) (w 0x216438b8f03141d 0x253a1b2c07d0432 0x18c43e7860f1f02 0xa0436985d51f52)) (q (w 0x128422a84cd123e 0x51428f86910d0e 0x217c27b84f910b6 0x13d4673895d1e06) (w 0x216438b87f10d4e 0xbc410c836500fa 0x1203ec1450e2e 0x51438b807d05e2))))) (q (q (q (q (w 0x8662ce807d8332 0x1f21b2cc6900f9 0x104c2af4385993a 0x1766236839b882a) (w 0x36c1af8c5705c5 0xa8409588e701c2 0x2164421871781fe 0x1f4173859d000a)) (q (w 0xae43788ec88e73 0x1a9c3788ee0927f 0x396442b493f927e 0x86449f88590b46) (w 0x86639c807d028a 0xd1415687f50cf5 0x204c3fac6a71d56 0x337c2b085a50d0e))) (q (q (w 0x7341b28ddd0a86 0x16440a28687070a 0x86639c821900fa 0x1f6203eceb500f9) (w 0x66410c43858b46 0x1ce617882e68433 0x1f23b5c0df0ed5 0x51410c86cd109e)) (q (w 0x1c1443a870e80fb 0xa9407e81c10e4e 0x382416282610546 0xdfc1bc82c10242) (w 0x49a43ac33101be 0x37c43a893f9d22 0x1f41b248758662 0x1f60a282190e72)))) (q (q (q (w 0x3ab44158f9f103d 0x51603e88270dfe 0x51210cc07d104d 0x19c45404145909e) (w 0x1a1c59688eb0372 0x1eaa1b2c5410d22 0x396c3d547398342 0x253e32a8a7b0886)) (q (w 0xc9477280d706c9 0x9f4147837f0f56 0x62c30381dd129e 0x3de41d78b79143a) (w 0x1fa441588290f96 0x51478c86ff16a2 0x1a442df8c110432 0x186c1358652851f))) (q (q (w 0x308c7bc83631dd2 0x3cc422f8b850fd2 0x19c435482d3074a 0xa3c2f586c91c66) (w 0x86437f81451e32 0x1acc7be8de8828b 0x24e43ad428f875e 0x51460d828e85a7)) (q (w 0x51610c86f30432 0x20aa147cb070651 0x3d646304145828a 0x19843ef43658de6) (w 0x194e24089dc8b7f 0x20044f58e4f1bf9 0x43417746c98d4e 0x1c4408087a8929f)))))) (q (q (q (q (q (w 0x283e1ae8da10e7e 0x21bc0cf83f31d9d 0x246c4358e2f0a1e 0x21be34386a70de6) (w 0x1f434886f11d85 0x12c60c584b094f7 0x2a0653d86ff1f3d 0x36d2552c8770fe1)) (q (w 0x2e0c5408aa51dda 0x2e9a540ca7b0dfe 0xbc1ee4aa580e2 0x2a0675a8a809583) (w 0x368406d80e10e21 0xa841b88d210582 0x335a5c1c7bf1ece 0x341a5c2c47b01f2))) (q (q (w 0x2e9e54f88f9076e 0x11e4187830b0cc9 0x1c2c3a7876306c2 0xedc257430b801a) (w 0x10141854bd781fa 0x147428a8b851a26 0xd6c44d88690db6 0x2e1623d8bc48617)) (q (w 0xc2c5e2c917174d 0x21542a087df10d2 0x154c0708cce8617 0x2f5c5c2830b18af) (w 0x2e0c2a087df180e 0x358a185c8691136 0x2e9a630c2a501b6 0x78c39b8c6118ae)))) (q (q (q (w 0x1f7c54f88f9076e 0x13d41854c578a82 0x315c30389f90dda 0x1a9c44d88691706) (w 0x2c1c524430b86b6 0x23aa5c1c18b1882 0x2e0a475c34d01de 0x215262bc0ff0f7e)) (q (w 0x1f5c62b8c6185e2 0x1f7c185883f11d6 0x1a9c44d88690a82 0x23ac3eb430b80fa) (w 0x390c6978c57107e 0x1f444d88690a82 0x37544078968999f 0xde406b827d030e))) (q (q (w 0x181c6e48b0106ee 0x21a45c28ba70e22 0x211c3db88011136 0x12c43eb8855113e) (w 0xebc5ad8d6c901f 0x21544348bc4908f 0xc1c26b86a4978b 0x31469086650582)) (q (w 0x11ec07c82a501b6 0x1acc40784f5178a 0x3ddc353889b0a82 0x2e9c27a8916818b) (w 0x314003800117ae 0x31642a86a710d2 0x182c4b483210c65 0x1f5c062825d0502))))) (q (q (q (q (w 0x333c40086870962 0x37dc03e889f0d4e 0x1a9c1858ccf10aa 0x21ba062c07d113e) (w 0x2a0455180c50572 0x1bcc7cf4307828a 0x2a045518145018a 0xc862ea8aea8617)) (q (w 0x38bc1bf81a11499 0x23ac178892d0316 0xc9435386b319f2 0x1f4343891b1242) (w 0x514062830b060e 0x3612062ca811546 0x246c19286f319aa 0xc1e03e88970d0e))) (q (q (w 0x1f6412e8c5710ad 0x21045a88aff05e2 0x95c3008419060e 0x22ac57586f31236) (w 0x225c4368805114e 0x51403e8687018a 0x21d2062ca811546 0xedc52c43078316)) (q (w 0x3db4719430b81fa 0x15da258c6251d3e 0x12c226bca5905ba 0x113c4a944b18dfe) (w 0x11e42168bdb092a 0x29fc2668a5908ee 0x1a4425083af1512 0x3fc6c5889b10d2)))) (q (q (q (w 0x2a32352c07d0d0e 0x2334049819d06d6 0x323407a865f0f6e 0x203e1d78a5916ba) (w 0x19dc108820b12c9 0x287c177827b0d92 0xdac4f58e07013e 0x1e840f6880f0c0e)) (q (w 0x12842668949045a 0x1a9442a88010d22 0xc1c3eb8d8b0d4e 0x1f5a116c07d0a8e) (w 0x77c23b8b83160a 0x3fc3df8a190e0e 0xebc03e889b10d2 0x21542508691099a))) (q (q (w 0x20fc427889f05e2 0x8b62ce807d045a 0x38423c842d1cd9 0x30ec3838a7f14b2) (w 0xebc07f8e510f7e 0x142c78946a596b6 0x2bac3798d890bee 0x27743108da28d93)) (q (w 0x3a2c1b2850f1ed6 0x21dc37987f10f9e 0xc1c3438aeb0bee 0xa8c788480f8a8e) (w 0xf7c39a8bb090db 0x2f6c27d844f0f02 0x2a2432f84790aea 0x203a39ac3af14fe))))))))) (q (q (q (q (q (q (q (q (w 0x514116807d0d4a 0x1c41ee46a5818a 0x2f6c3be8709072e 0x11e42e3842d09f6) (w 0x1c1c0028a59095e 0xebc16b80ff0f7e 0x182439a439796b6 0x29641c385c70c16)) (q (w 0x28021c3c3af1512 0x1cc439b8709160e 0xa04132837c8e6b 0x1efe0c5873503c6) (w 0x3daa407c2f11265 0x1efc379850f14e6 0x203c17880050fe2 0x1b2467c838701fa))) (q (q (w 0x1acc1d78b5b072e 0x8b4258807d0d0e 0x31a40a280c50d4a 0x514062822d0962) (w 0x21bc2878eea818b 0x202409580df0fb6 0x1f406288990d0e 0x21dc42c422d8572)) (q (w 0x1f40628899045a 0x9741b28f68845b 0xbc44ae818b10b2 0x175411688431182) (w 0x1acc57586f31236 0x202443881450d0e 0x314452807d1132 0x14e42198da6845b)))) (q (q (q (w 0x3d640cf89dd0dd6 0x1bcc40483650a1e 0x17dc2a383070fb6 0x2264343822d15d6) (w 0x2e0a1b2c07d018a 0x216412e80ff1c7a 0x2304178895d0316 0x1bcc48d83651086)) (q (w 0x22c443886870d66 0x8b425888b51012 0x3140a2807d1132 0x31a21b2ceb5045b) (w 0x226411683650962 0x51603e8145018a 0x33ec2c38a230b11 0xd9649884ae845b))) (q (q (w 0x2e0a352c2e70289 0x227c0928e011b02 0x21a40c58a7b01fe 0x1f4630807d1136) (w 0x1b4a364c6a50432 0x128437886a71f56 0x2d441a686910d0e 0x86435286c90fae)) (q (w 0x1a1c710407d80fa 0x2c1c50087108433 0x5143f482188d93 0x7e44a747bf80fa) (w 0x16bc7838eec901f 0x1f435281450f7e 0xd6c3538c5090df 0xde40c38e2e90eb))))) (q (q (q (q (w 0x1a1c48d832510ea 0xb52437c86f00fa 0x1a1c3fa48758aba 0x7541d285668feb) (w 0x389c25887f49183 0x150c0e685611bba 0x1efc35285ab0d0e 0x1fd60a2886f00fa)) (q (w 0x1fd43538e551ea5 0x150c0e68f290d0e 0x21bc03e87bf0d4a 0x516419807d828a) (w 0x1fac41884551d25 0x1f4419881f0332 0x1d1a352c8271dba 0x1fae14487bf8e1e))) (q (q (w 0x1fd603e86ef1065 0x18e441946a58d4a 0x18e635286ff00fa 0x16f403e851f1e39) (w 0x51231cc6a50c72 0x340a352c6391a8a 0x13d46758a890c0e 0x207c07f886f895e)) (q (w 0x3dd40a282f3075e 0x20ac3fa86390d4a 0x21ac7448afe8c73 0x1bbc31c82e70fd2) (w 0x3cf44394145828a 0x1cec19382be8c73 0x7946808731037a 0x2bcc17081031a42)))) (q (q (q (w 0x188a081c2a112aa 0x130c13a85850872 0x1ba437586711dd2 0x1a962d288ba84eb) (w 0x1a963528acf1059 0x2b723facb5f1701 0x230c3798e2706c6 0x16ac1788845149e)) (q (w 0x172c40685c50a86 0xbc441648eb8a0e 0x22ec22a8a0c922f 0x248617a882c9237) (w 0x1324729492d90b6 0x1154475889a9263 0x20b40f78d931622 0x24b445f88a70d4a))) (q (q (w 0x1a9642d888d1162 0x17145278cf31185 0x23ae5c083930b96 0x293c46186cd1235) (w 0x171441688eb1136 0x1a9442d888d0b96 0x168c45f48eb9162 0x2112352c6a5125a)) (q (w 0x1a94475892d922e 0x172c52746a590b6 0x24ce46188eb8b8a 0x13ca4a7c85b125a) (w 0xcc40f187310eca 0xfa410d8917108a 0x86e359885b07de 0x1bc45a68a85114d)))))) (q (q (q (q (q (w 0x260429588bb0796 0x15cc35385c50436 0x171c2ce85710766 0x253c19288bf0b92) (w 0x86e352885b1242 0xf2c16d8b4d114d 0x1bc459b84f50a52 0x86c1bc835b1236)) (q (w 0x171c2e2859d0ae2 0x22fc4a786a70b92 0x664352885b1242 0x244c3358c8a8437) (w 0x141c56e86a7101a 0xfbe496885a87d3 0x293c46186f31915 0x19e4177836907de))) (q (q (w 0x77467686710cd6 0x16742b885730752 0x20342e284c9117e 0x216c2e485c70b96) (w 0xda41f443ef9136 0xfa628386f315ba 0x1d9648b8a4f1089 0x17141f783e91186)) (q (w 0xfa642d889b0b96 0xfbe2e585c50ec9 0x11fc2e5c4c50975 0xfbe1f7885a8ecb) (w 0xba41f7888f1185 0x86c44d850707d2 0x86e352888d10b6 0x12ea174c613155d)))) (q (q (q (w 0xf1c26143e98cd6 0x17242e38c6a87df 0x1a962ea8a4e8b93 0x179248bc50d1c49) (w 0x10944874921881e 0x13b44a3490f936e 0xff43e98470925b 0x14dc0d0853307ee)) (q (w 0x1f4e65483c688e3 0x251e0928bd307bd 0x12403882a11151 0x22a609081270582) (w 0x168c4488e331111 0xc544ff494f8b4a 0x120436786cb09c2 0xc5679d86a90d0e))) (q (q (w 0x49c06b8a910939 0x253c24087b500e6 0x214a4ffc4430d52 0x9ec03781e71706) (w 0x9f43038825024a 0x60c1bf863101ea 0x264448837906b6 0x14e422189ff18f6)) (q (w 0x1b2c2ea86cf064a 0x9740c5888d10ca 0x22424a7c6a9129e 0x1ed41bf82871b6e) (w 0x2574192894f0342 0x1aa40c586cf0ffa 0xc54347807d0faa 0x37c45443159e76))))) (q (q (q (q (w 0x11c42628314929f 0x6d40db867a862b 0x280603282ee93ff 0x3c7a506c07d0ff9) (w 0x288e2a1858f0366 0x161a526c4b50791 0xe2a539c61d0776 0x15a253dc1130216)) (q (w 0x482540c5dd0bae 0x2862546c125004e 0xfc21dbc1e1076e 0x1d1463e84f908a6) (w 0xdf419b832b04fe 0x1cfa548cc3306f2 0xbba557cb3f1682 0x80e1b181110406))) (q (q (w 0x23f2447c507111d 0x1a9c3694aff89a2 0x150c2d4858696bf 0x360c0328d329703) (w 0x2ec67988494974f 0x15d25e2c4e307e1 0x2044092804b009a 0x1a3c0778c2c9023)) (q (w 0x315e59e837c98a3 0x494153804b1a09 0x315c17082e5151a 0xe3c25d4c6195ea) (w 0xd6c4474c6b871a 0x13b43fd8020911f 0xc56281831498f7 0x140e3a2878f0bd1)))) (q (q (q (w 0x1592228c45115c5 0x1a8469e45e98b52 0x2b9c2574ae38d46 0x1a942b14ae794b2) (w 0xb1416081b90cba 0x144456b46a58666 0x1f441e4ccf8a2e 0x335e3808c9099ab)) (q (w 0x19fc2b282530e19 0x16c43bc4cdf8b66 0x33d62db877899db 0x15942b089071c71) (w 0x19fc0db81b10446 0x340e3778ec099f3 0x341623f868713fd 0x6dc0d980190ea5))) (q (q (w 0x742d587789a0f 0x12a268bc0190026 0x382a69ec47909a2 0x2b4c6bf4d45881a) (w 0x16ac2d787831026 0x64009801d0fd2 0x358e40687f70b22 0x35b62eb862f14dd)) (q (w 0x2c5a682c6a71a09 0x16ac4024d7f8a0e 0x164431887e90bae 0x36263568f529b0b) (w 0x18cc51e86a11ac5 0x345c3c185d714ea 0x204c6c2844f088e 0x64009801d0c22))))))) (q (q (q (q (q (q (w 0x355268bc6070b22 0x192a6aac1b70362 0x1bc4542464b936e 0xecc2bb49b78d4e) (w 0x115451a4a8583c2 0x358e1e38764946b 0x1bac338861707dd 0x10bc1e34d858dd2)) (q (w 0x6dc0d885829b17 0x1df466e8bc08b07 0x1e7c31184210e82 0x18c43f484110b56) (w 0x744c0894d09a2 0x1fdc11480190026 0x6642c88607101a 0x6b266ec81308aa))) (q (q (w 0x175c40d8d0316b2 0x18940cc82290c62 0x4c00e878308aa 0x188c1f986010032) (w 0x8a411185b70b62 0x181c2c887e90c4a 0x2d6656588fc835b 0x180a6c6c2f70fd9)) (q (w 0x33ac2c1c5610b06 0x6c4111867f0b6e 0xbd43ce4d93836e 0x1c0c35386ec9b4f) (w 0x13d43038db58dd6 0x34143cb4dd586b6 0x4c6f8c07d1bd3 0x1c826fbc019003a)))) (q (q (q (w 0x355466e856706ba 0x175c37588050d16 0x10446fb881b0e06 0x18c414282810baa) (w 0x18941ad8dd51a22 0x20343fb81b70362 0x134427a84550a3e 0x16944c08199129a)) (q (w 0x6400e80131102 0x2c5658a89268e43 0x1fdc6ed84e90d76 0x13440cc8379101a) (w 0x33766b08281050a 0x33746eacdf11035 0x742d2894d1302 0x66422a80190026))) (q (q (w 0x341c544879e99bb 0x1e7423b81ad01fe 0x1bbc6758b3513fe 0x4c00e84a10d4e) (w 0x37a427a867d0032 0x4c00e8cdd102e 0x66422a85290032 0x2cd617b8778835b)) (q (w 0x37c600c8013003a 0x264440d4dfd8fda 0x2cd43f641ad835a 0x6400e8013035a) (w 0x26320d6ccdd102e 0x6dc0da8c1d19b6 0x74676847f0d02 0x1c8440480190026))))) (q (q (q (q (w 0x387c3bc4cdd835a 0x4c00e880919ba 0x1c840db81b30032 0x38fc7cd4cdd835a) (w 0x1fdc1af80ff1866 0x6646fe8c35101a 0xd6c3908d031036 0x33742b58625035a)) (q (w 0x743f48da70452 0x6b439080190026 0x6040a68b989bfb 0x364c0ce83a7016a) (w 0x1a403987e90f66 0x362c21c843b07be 0x34ec25d83f30752 0x1a7c244851b0f92))) (q (q (w 0x1a04263847f13fe 0x340c40d859b08aa 0x740098dfd0f2e 0x6b41ad87210032) (w 0x8a466e856b0c4a 0x1de40d687211b1a 0x6b600c801d0026 0x160a114cb230b1d)) (q (w 0x33d40db81b10446 0x1fb45ea82d48913 0xff41fb8d888b07 0x122633f84888e43) (w 0x745ccc2f10f39 0x264266ec0190026 0x25445894cf586b6 0x1bdc48141bd837a)))) (q (q (q (w 0x33b40d6880112a3 0x2c4e00c8013003a 0x1ff41d780ff15cd 0xbd43ce89ff08fe) (w 0x1bdc589879f0b26 0x4c3f481ad1002 0x29d24ffc01d0032 0x1a0419989ff0d3e)) (q (w 0x7440d8df10f46 0x160a4ffc0190026 0x6d419283330672 0x20122c1c1b10032) (w 0x7431289ff0912 0x3362244c0190026 0x239426d835102aa 0x3c6c2de8cc31562))) (q (q (w 0x136e26586fd05e6 0x18e447282cf1e8d 0x33e22dec4cb0dfa 0x6b440084cb0b6e) (w 0x26ec7b046398c4a 0x3cc29e81550da2 0xbe2368c8731d9a 0x16f4368863909b6)) (q (w 0x4c00e82230c4a 0x122437e8b13045e 0x12260d688010996 0x6b4400888f06f1) (w 0x1224440807d0f2e 0x62c00c801d0026 0x4c00e80190042 0x3dc3888f6489b7)))))) (q (q (q (q (q (w 0x1e740248071111e 0x4843f482f1024e 0x1f43cb880d0fee 0x7400984891102) (w 0x6b4400818b0032 0x6c40da82d501ae 0x7400c80210d12 0xc9426d45bd8026)) (q (w 0x8bc1ab44db8b7a 0x358a1abc4db0446 0x1fa226dc3fd09fe 0x8462080ff19ba) (w 0x6c40da82d501ae 0x74009868f06ae 0x1a3c16a45bd8032 0x18e60d881b501ae))) (q (q (w 0x2004262847f1879 0xd5c31c818b035a 0x6401085bd0f2e 0xaea1abc013003a) (w 0x6cc0da85bd8222 0x223e77287b28c73 0x20024ffc2f10ef1 0x2ac61ab81ad18a2)) (q (w 0x20246838d170b1d 0x6cc3838a890752 0x1ff43ce80ff036e 0x6de00e80190026) (w 0x36842ed876d09e1 0x275c17089a70d7e 0x6dc331865b08f2 0x4fc406879d01fe)))) (q (q (q (w 0x1a3c07782d5064a 0x1f440d81b1036a 0x12244408ab10ffa 0x6b400c8013003a) (w 0x4c00e89ff06ae 0x21c20141b78032 0x194c0cf8f2702c2 0x28a41ad80d70f92)) (q (w 0x1e7408a8d2f10f2 0x1f440d83330942 0xd5e009801d0032 0x341c3cf8c69070d) (w 0x194c20184611c9a 0xbbc17f80f502e2 0xb5c25081b50c4a 0x68c0b0808702ba))) (q (q (w 0xd5c0d9876b0f92 0xd4c1998a2d0f66 0x6b4400822f0446 0x1f440d81b70f46) (w 0x7400984891102 0x176c6cf41718032 0x1b0435f84ad09a2 0x1fdc32e866311c2)) (q (w 0xdac17780f5101a 0x28b43d98357036a 0x8bc11183530666 0x6dc3d1807d1036) (w 0x200400984891102 0x6400e81b3035a 0xb0406b8170870f 0x1ecc1ab836b070e))))) (q (q (q (q (w 0x88c1a98333145a 0x1e8c03e881b045e 0x4c2448881036e 0x6b44008019003a) (w 0x21e431c879c82e3 0xd5e00c8013003a 0x37c3e481a30aa9 0x28b41ab87b301ae)) (q (w 0x11fc0d68801098a 0xccc117822306a6 0x5c43cb8d051036 0x4c00c81b70f46) (w 0x13143684171803a 0x6de07d88e6835b 0x172a111c4c90975 0x14240b8838f071a))) (q (q (w 0xd5c0cc8d1286af 0x5c41fa83fb0802 0x253407a8ada870f 0xe2c5ab80d70242) (w 0xe1c0b8838f071a 0xfd41fd83571a26 0x122634381710802 0xe3c1c681a90985)) (q (w 0xd5c689838702e2 0x5c420083f507f6 0x22cc57045558222 0x31ec293852b0c5e) (w 0xccc19587a30e8a 0x38041be828506f2 0xe1c1c583810ee6 0x344c2aa879d02e2)))) (q (q (q (w 0x10041fa83fb06ae 0x1556244878502e2 0x1ba406b866716ad 0x3d426387030242) (w 0x1acc28d84c318d6 0xe1c1c7838d0716 0xd6c312817106ae 0x12243c243878aaa)) (q (w 0x16c447f4387870e 0x15564118b6e8913 0x12522e5c4c50929 0x1d9c3c046398d1e) (w 0x56604281588da3 0x12523b3c0d7092d 0x6ec6e047818d02 0x19ea3e4c99b0676))) (q (q (w 0x16dc4ad47f78556 0x159c1278a6c9013 0x7744d7424f9a36 0x2e5c2448e1f0f3a) (w 0x1e8c20083fb070e 0xe440b883f5166a 0x2a2407f8da6901b 0xe1c5cb880d0f3e)) (q (w 0x5c41fa840107f6 0x344c26589aa901b 0x1e0626587809047 0x349c385806f1765) (w 0xe5423c847b09f2 0x29fc32f854f0732 0x23fe22a85d70b42 0x23fc252c4a50a51)))))))) (q (q (q (q (q (q (w 0x2e5c1c087730332 0x1e046898455070e 0xe4434088090f06 0xe3c40687850c4a) (w 0x10041fa83fb0716 0x774508478182e2 0x1e7c2448e1f0f3a 0xe1c5cb83910f02)) (q (w 0x5c420083f507f6 0x29fa244c80d0cc6 0x2f7c27a8199094a 0x189422a86a70dde) (w 0x1224173879f101a 0xfec1c38b97166a 0x208c0b8840107ea 0xfec1c584010912))) (q (q (w 0x1de40b8838f07ea 0xe2c26684948913 0x12240b88387071e 0x29d42aa8a4e8f03) (w 0xb04162865d0372 0xe4424e80d70666 0x1f43c2838f0716 0xfd41fd8387172e)) (q (w 0x122444081710802 0x127419c8bd48aab 0x1f43c2838f14ea 0xfd41fd8387172e) (w 0x1e0c24488810802 0x20260b8838b1bba 0x9941d58e1503c9 0x237c6e8870705c6)))) (q (q (q (w 0x1fdc5fe879d01fe 0x1a7c32c865b0d42 0x37743c188090cba 0xe043b983910f3e) (w 0x1e142d2838f0716 0xfec1c38b9700fa 0x22040b8840107ea 0xe5a3fbc7790912)) (q (w 0x1fdc5cc88098a3e 0x16943bc85550f46 0xfd41fd8387172e 0x122444081710802) (w 0x3d3c66545558f02 0x18c40f2844f088e 0xe443cf858f0c0e 0x1e8c1c683810ee6))) (q (q (w 0x1a2c3c185d70d1e 0x220403e87850b4a 0xfec1c38b970912 0x7740b8840107ea) (w 0x2d6c55287f88f03 0x1d143998781075e 0x34bc17182650e7e 0xe043b980ff0542)) (q (w 0x1e0c2eb8bcf0f92 0x155434787a30d16 0x2e5c03e87850b4a 0x10041fa83fb070e) (w 0x1e06244888102e2 0x211c6a988b317ad 0x2de42a08aa5072a 0x175c5e783af169a))))) (q (q (q (q (w 0x161c0f785c08fef 0x22cc25445c18b1e 0x1a84527480d88f2 0x113c2238281124e) (w 0x170430386310c66 0x1e043ce87f70f3e 0x1e0c2eb87c9179e 0x1554347868b0f46)) (q (w 0xe043b983910c4a 0x1f43c285a5071a 0xfd41fd8387172e 0x122444081710802) (w 0x15562828ca88913 0x161a3c0c4ff1951 0x19bc35686af1bfe 0x1be463186110b5e))) (q (q (w 0x1fde32d84ac8f93 0xeec33d84df003d 0x352409348238a86 0x169c65348df824a) (w 0x7544608b2d0aca 0x23fe2a182f1074a 0x266e16689e70acd 0x26be60784831405)) (q (w 0x305a4f3c6ad1ea1 0x1bcc2384a118d1e 0x29b606d87089453 0xdee2a087df06f5) (w 0x145798d2f0e39 0x8dc53e4ab185ae 0xdfc1bc830f110a 0x1504001800b06f6)))) (q (q (q (w 0xc240018a7c8017 0x15043ef8ba4861f 0xc3c35b8550910b 0xc2457e88850682) (w 0x19946ad84d50016 0x150409080db0186 0x30e37b8e7a8017 0xc2663f8e7f1611)) (q (w 0xc3e26588e510e5 0x3dc332c6c91491 0x1c4037884691cb 0x2c2634f8bbe95b7) (w 0x1134589c4e90a55 0xba61dd82e89733 0x2ca5d2c093016d 0x157a21ac0bd086a))) (q (q (w 0xa0c6d04bbf8bda 0x2f5e27c84ae8507 0x340260bc33312bd 0x10f425d4c3d81b6) (w 0x19cc06a443d8b0e 0x1bc02781249987 0x336675481fa9997 0x18e2533c3bb14cd)) (q (w 0x13fc25e4cdd874e 0xccc1624ced88fe 0xdfa682c0d719f3 0x492122c245047a) (w 0x1b1268bc06f01f6 0x1efa19fc33f0bba 0x38a3dfc28906ba 0x4945d4818b18fe)))))) (q (q (q (q (q (w 0x1cc470280011b02 0xb8c6d0873b0e3e 0x3fc170835f06ba 0x3f403582888e3f) (w 0x1d0c39d87110e92 0x1ae1bf837904c2 0x29060ad8a4102c1 0x63a203c4070739)) (q (w 0x11fc489418f8672 0x117c38085329753 0x19fc2a185e89ac7 0x36262898f308bd3) (w 0xb126c6c3a51b79 0xe326c9c239046e 0x2d2a6cfc03f0196 0x3dcc6764b4b8df2))) (q (q (w 0x1a2c2628499188e 0xbc45594da7890a 0x37763598abb0f96 0x20726f8c39f092d) (w 0x118456b4dfd8b6e 0x1bdc76b4dff88ce 0x381e3408f449c07 0x210c46b859b15cd)) (q (w 0x1bbc35382e701fe 0x37f44c64ae7909a 0x3d6a705c84d0dde 0x131c42686ef0d4e) (w 0x20da705ce0b08fe 0x12bc07f8e1585ea 0x13d40a282e711ae 0x382c41e884d1942)))) (q (q (q (w 0x248c3f68f589c43 0x248e710884d0dde 0x248c2a38ae71b0d 0x39da573ce0b107a) (w 0x17dc1b18ca11d42 0x2b9c41b88f510d6 0x1bbc3f686911246 0x42463548f5909a)) (q (w 0xc12260c4c1021e 0x3c07949239a02 0x361e08882f895cf 0x382e22f846515ad) (w 0x3886089810b0f45 0xc3c0d680e71ee5 0x132437e8c711752 0x88c6c5853a835b))) (q (q (w 0x155626485050aaa 0x14da5d4cdfd0d39 0x13fc6ff4dfd8a12 0x38960d185370a7a) (w 0x37fa713c87d11e9 0xd6c6338a6b0d5a 0x1f3455d818b06f2 0x23d471387ad1c4a)) (q (w 0x19fc5d44dff9082 0x14246604ba99bfe 0x3cc7b98a129983 0x11fc0d78c4719ae) (w 0x2ea44248cc10d02 0x324433488069427 0x32462c98b4c9753 0x2a3c60e4cc18bae))))) (q (q (q (q (w 0x38963458bb09bff 0x32c25e84d90cf5 0x1a2c23f8499018e 0x17b46cb40cb8a86) (w 0x330c27044d99e62 0x124479885130272 0x272c7554cc388fe 0x2fd43d18d9d1397)) (q (w 0x1a2c40e88491a4a 0x3bfc56285a50a86 0x365e2c8847f0fda 0xfdc23f8ccf1951) (w 0xfc664881c9c4f 0x389c3d183a50936 0xfe345847f0196 0x2ec2065c5ab1039))) (q (q (w 0xfe345847f007e 0xfc1dd80cb0879 0x2b5a01fc54308fe 0x29bc15a84051296) (w 0x1c142c48755040a 0x33dc038806f0c0e 0x151c6cb883907be 0xea405f884908aa)) (q (w 0x157c2ea8cc90392 0x11fc26183bb1986 0x131441f851b0212 0xfc6928bf50f46) (w 0x20742d5868b0a86 0x1e8c23f89ca807f 0x169c6ce8d2517ea 0x1fb42a1803f0d16)))) (q (q (w 0x444261403f903a 0x1c4037870a8197 0x126e0cc883e887b 0x272e6c18ba712e9) (w 0xb8c17087311c09 0x33de71186ec9987 0x1b526cec09302f9 0xdac41b46d591b2)) (w 0xe2381fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,14563614787),(5,17282053283485685419283147776415940627),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,270233571774644229),(25,7674638256168252850309),(31,8523427204578061262900),(32,7342691439533838475398),(33,77380587629368028023267496),(40,468430992672219143),(43,1044962122310688903),(53,18611342091828325623268568281328533508),(61,846764701413179405),(62,16979533911),(72,108313439338637),(84,633901773933556344464017268898),(97,136904298922141),(98,1139537157682946135),(101,999917328870719671),(104,77380144857964063606808745),(105,9298244508218461790415),(128,14647106643980540108804),(129,2150187988283678258524364139307054),(130,25994340335139282386731012),(141,3837359668177857462295),(149,459414994439020564),(154,9224371949235441213587),(160,6641535013599545688116),(162,139103523110999),(169,62870636581021727692275848),(172,56825896815999337094086801),(180,1004406081533935756),(182,1139537711398051893),(184,1335409),(186,436899747497435168),(196,1946337297),(199,68722698199057),(200,68725986533393),(205,62128917037073),(211,32040223829836485148057604),(212,122603130593312),(213,138554573168781),(214,76473745650163272652611764),(215,16711868564),(219,34088551882759),(222,3984965149811403816965),(223,1315079681447600132),(224,1315106069726666756),(225,1315106070263537668),(235,810742502202318980),(236,1026915284316102788),(237,1026919682631049348),(241,1324087980348203014),(242,1324114368627269638),(253,70126220951332925597876358),(254,1035923583082487942),(255,1035927981531652230),(257,64986515114355347831464098),(258,1040433780048076967),(263,53330475188253),(268,139103724904610),(269,7181353014),(271,1806001728584532012),(273,9187491980683735875782),(275,633898146676441616215547707565),(276,571996609764312226408547811408),(278,71939646596769812619755668),(280,4612235519711716900941),(281,102266259734690),(290,7315234848),(295,604183958513249633633201004692),(297,1067452079008948356),(314,77380107892408975294390422),(316,131957436235919),(321,14905446627756126642193),(327,32038969464750270773895174),(332,1080961229026295973),(333,131953274978448),(334,131956429430928),(347,837769598330101906),(349,100617260679318),(350,37782916828106975730901013),(361,1463717712080592900),(364,9445818460806795878576),(365,1153060609606951141),(371,139103724535895),(372,8892375605650516533455),(374,619041958920279965994392551591),(386,33539064520742),(387,54981420294173),(388,262474119515960996575675080723),(389,495453140528324615),(391,9445872513350320791700),(394,1153060607929049209),(399,100067639189659),(400,16980385901),(404,1819512527667970077),(415,563012082002665501),(416,307041168527758110209454997532),(423,6509740040),(426,138551150149788),(427,8302003187362525380721),(428,1121527164670107874),(433,105015642783906),(434,279806489139381418887819214852),(445,3837386693622570016800),(448,80273342496835),(449,51682885427238),(450,1026906485068472348),(451,968354193227153521),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(459,468430992538525751),(461,9003056068993060839629),(462,1459221259950268420),(467,125358017388676),(472,252559716987517330221212778500),(475,56630687752199),(476,98531291680774055686422596),(481,126458200178887),(482,73753035317191154129739940),(483,126457663250566),(484,126458200121478),(489,53332488609824),(490,69521425955105635693084806),(493,6308945987),(498,120411020517526),(499,192420978090061),(500,1103503968993730758),(502,8191286718314249896071),(503,69521425950599287017750662),(504,15053020595190753755202),(506,923326993851793540),(508,123709488234656),(509,932334193106534532),(511,1002768005627685544232784904196),(512,986377388634980484),(513,119860593524899),(515,1459221260285812740),(533,508966138500735047),(538,7637744768020833730696),(542,218257487446025),(543,563000534513369133),(548,105014568083478),(549,436900846203306001),(552,4169459613798752854093),(553,563003284902903825),(557,76473782561602588541460497),(558,15089936610131060293671),(567,12282208403),(568,9445872500154973249752),(569,14496997523),(570,16980582588),(574,262470492332655769768214151186),(580,80273342496881),(587,14497120404),(589,123157382332449),(591,138005085618324),(594,3579060209102335770647),(600,1139543212245655721),(604,14966907031),(608,8523395679932774629508),(619,33249297426088228964261943),(620,73753367367593330296340685),(621,1035951624051941510),(622,72845344589573134576918664),(638,8191322758109539254407),(641,307042076882518952194490089516),(662,1153060608331235485),(674,15436906723),(681,3837377684773577949189),(682,633900564232901413448623710368),(685,1049447026616762533),(689,1062977070777794724),(692,247607957346947703477347958790),(700,999917328870719511),(705,134151358357565),(719,4612231016111485501508),(734,118209782366374),(735,468430990323638319),(736,614090803816416130059610931383),(737,57180980633668),(740,66527634972742),(741,1099002018566652100),(742,752161617890566214),(743,6450558955357364215230386860834832),(744,554003234286264358),(745,4169432579004298559535),(748,604187283280763150677002821838),(752,68727664844845),(754,13429734148748914294828),(755,468427692728123400),(756,1121523316177797284),(761,77379554463060219380695200),(767,1135039063399366828),(768,1080994217999302828),(769,1135039063399170220),(770,468429890140667909),(774,1648379043718479918),(775,1648378493358686254),(778,8892375605650314879142),(785,1080995317645164718),(787,32040297616812779986280454),(796,118761350267061),(800,1328623470175174702),(802,56628540227631),(803,108308875436111),(804,3837386691975785865248),(805,468430992672677956),(806,77380144857964065217847501),(809,1794205),(818,2292174748450272631196984434376710),(841,4665231538542250625440836231987266),(842,126457663250575),(850,8560320682276428357652),(853,604183654879774623630791778452),(860,9335137996365948010692),(865,4612235513113438953532),(868,14942159954874275610630),(870,1139543212379529385),(872,3006815),(874,77380034105433231889916102),(876,468430992605569092),(898,1751936540138848260),(899,47834259308599),(900,1769950938648330244),(901,1787965337157812228),(902,9187541525778134745284),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,7748447747163028619411),(907,3763527640491904901152),(908,1010193228122421062063626649629),(909,3252501),(910,19949194611137382822494212),(911,32040297747422117519310892),(912,16376357027),(913,6899906536868322492566),(916,3219749),(917,3252517),(919,3350821),(921,3252519),(922,10883876258658174255110),(924,123706333732880),(925,1769972931565568044),(926,14352044320389790793794),(927,1783483730447679532),(928,14499618272979467206722),(929,1819512527466643500),(930,1842030525603495980),(933,3350833),(934,8191322747111268819079),(936,3350847),(937,8560329705974331129990),(939,3252549),(940,3318085),(942,3318087),(943,14794766178158820032578),(944,14942340130748496445506),(945,14610298737421724516418),(946,123709958054086),(947,14497120277),(948,815247201609728157),(949,100616454447133),(950,3318109),(951,3318111),(953,80273342496875),(956,92368775725188),(960,8302021240249378291847),(961,1026900988382969956),(962,1134987379439861884),(964,277331515939669825596911108140),(970,1080944183911415920),(971,963850593599782998),(974,819735405523927094),(975,1035908187637710950),(976,1008886589873487968),(977,810728206269186100),(979,633882727927933085959997407254),(980,463901001544548359),(985,657604719426961424),(991,277330607658682447458564669456),(995,6510051376),(996,8892371098751884140706),(1001,69521425955105635693084871),(1007,468430992672546863),(1011,136904097587350),(1013,33853833920188962826453008),(1015,132506252411087),(1017,8892145892378209919121),(1018,7932915189546505535589),(1019,67625804152854),(1020,17614360195764928077450771906454241284),(1021,118210654806173),(1023,544992186539229222),(1025,544996034964398118),(1027,136905372786914),(1028,1013367097675931703),(1029,122609573044256),(1030,563009333156831302),(1031,1040435979809603719),(1032,36573843430036157654892551),(1034,118761350144133),(1036,1040449722765156487),(1041,40546139675099903163493854070885802131),(1047,508963938873499696),(1053,2150098844208105591415719610859524),(1059,257522661627167861782427516932),(1063,16980517093),(1064,1117012568181407864),(1070,309517654729616805135188066370),(1075,8560329705973257527465),(1077,17181941933),(1078,3689646084756466712582),(1079,76473745037604994591277078),(1081,9445872508401713086612),(1082,604186376475573839181181763732),(1083,16980385975),(1084,32989040254996),(1086,68727060865041),(1088,1116972980930379896),(1090,468430992873742368),(1095,657604719426961428),(1102,123616465476733269268643844),(1108,3173137251242355195924),(1113,68726725271643),(1118,1010196855158174857030877593632),(1120,9003074083391570092165),(1122,16175079569),(1126,56631157776466),(1127,463924093772251215),(1128,1085498367181308087),(1129,1071984270166614182),(1130,47832447057940),(1131,1035926876180766772),(1132,140753462083795),(1133,14647138180723541983236),(1134,2147663889),(1135,20856405592774857612918790),(1136,51682885394454),(1137,1121523314164293729),(1138,2292174748450272631196984434417670),(1139,34088551882774),(1140,140754468897004),(1141,8389484597),(1142,138555176706172),(1143,3691421725),(1144,60814452694558171799640557226235117638),(1145,16980582636),(1146,136901278269492),(1147,134702322122872),(1148,495453140528439366),(1149,215426654481617591692678971396),(1150,32040039506532928642973762),(1151,41875712508991118697611001003181768837),(1152,1153060609539768536),(1153,140754200363233),(1154,9445818460257979302050),(1155,139104932921560),(1156,1130525566757953671),(1157,118761685926038),(1158,4464621033075656753200),(1159,3837386685927398170694),(1160,1648379043718479911),(1161,1013428677844287638),(1162,1153060609204256956),(1163,1013428677307007121),(1164,8301958157414907936913),(1165,131948576833633),(1166,30240126828564),(1167,626473226744986180251969781808),(1168,13429734148748914237484),(1169,2068969206095951766085968437755908),(1170,1139548709736612044),(1171,262470492037476332793191841836),(1172,1085498914319466658),(1173,76473745654672370307825840),(1174,4612194980717128024093),(1175,59848580340445931772117127),(1176,1121530463204942039),(1177,16912310325),(1178,139102718148756),(1179,62126567981073),(1180,1842020080779714564),(1181,9150684062028681330836),(1182,8781695141206178586793),(1183,270245116848013317),(1184,1139532766213980314),(1185,16980385980),(1186,77380144857964063808397509),(1187,67103316034376716024807432),(1188,139102717714579),(1189,9003029041897000100018),(1190,62128917299232),(1191,3173137251242355195933),(1192,16712007905),(1193,108308875313222),(1194,34088551882790),(1195,140754468847838),(1196,1130534363857469609),(1197,623995533130310267332200071364),(1198,1139514621721690274),(1199,32989040255012),(1200,37783101313563761207377956),(1201,137453853434013),(1202,9335097462319832735908),(1203,468430989786751023),(1204,1139514621251829917),(1205,15053034108739421585474),(1206,9224471039422762541239),(1207,544994935452770340),(1208,9003029041897000100023),(1209,6510329948),(1210,117661570228358),(1211,1153058409375637720),(1212,8855464076159572877366),(1213,68723033915421),(1214,68723168157716),(1215,62128917282848),(1216,7584096348),(1217,1026920778719633462),(1218,47832917008422),(1219,9445818464106941382829),(1220,14496727109),(1221,8302007728900203405472),(1222,140754200363223),(1223,6510067772),(1224,68725986803765),(1225,68723637919776),(1226,136901480054836),(1227,468430992404308006),(1228,633901471333153050184327495884),(1229,621519652645884097418602389660),(1230,14905478176593018093597),(1231,9445818464106941358256),(1232,138000387637410),(1233,68723033899040),(1234,51682885550135),(1235,68727664943149),(1236,7584096350),(1237,139102718148804),(1238,30240126844950),(1239,9003029024302532051091),(1240,10133700616),(1241,563017031214735452),(1242,999901932352151702),(1243,139104396026044),(1244,9002857884217955877021),(1245,130307430326404),(1246,8892402627794478932049),(1247,125358352932996),(1248,51683154124822),(1249,131952670416988),(1250,131952670416977),(1251,6510313489),(1252,563009331076177940),(1253,1085494519158980814),(1254,8855247856645999853600),(1255,986391683225854100),(1256,508963939007643716),(1257,4612172464368527114300),(1258,851279847053607069),(1259,68725651431484),(1260,16980517039),(1261,141303955292272),(1262,14698561693),(1263,138555176222772),(1264,9194176532),(1265,47832447033364),(1266,7674638254518985392264),(1267,134155586986162),(1268,563007134804615245),(1269,76473782494087081736028317),(1270,11275468809),(1271,92368640671764),(1272,9335097462319832473764),(1273,4827785482278566801817606686490711),(1274,137454927175870),(1275,15973703870),(1276,140754468847806),(1277,2292174755704676234238832385720349),(1278,123709958054038),(1279,824258247410106500),(1280,7342659925882862485639),(1281,1099002567986733211),(1282,136903761657942),(1283,134154915823637),(1284,108307264618504),(1285,846763051541733516),(1286,139102583545977),(1287,144296839149656701945826493130459018575876),(1288,120409678061716),(1289,77380439947313652381941812),(1290,136901345738806),(1291,391851654179504150),(1292,47833453879334),(1293,1044961022799282309),(1294,56631627538470),(1295,137454927200439),(1296,29139205685253),(1297,71939609694265668510605484),(1298,103364831715475),(1299,563012079385313297),(1300,1139534415682822360),(1301,12818284576),(1302,7583793169),(1303,62870636653085369849487502),(1304,563003283762225181),(1305,563000534983155732),(1306,563012082338103325),(1307,68725986730013),(1308,6198808639034266206240),(1309,72845455256526777146785932),(1310,68726724984891),(1311,15973728443),(1312,76168968238295280820322444),(1313,134154513055765),(1314,9002956971648175480882),(1315,130856783372411),(1316,122105677222650005162295325),(1317,1126034062429315219),(1318,1035947224662728838),(1319,68727664902197),(1320,1098997070764212372),(1321,8389001245),(1322,136904231526496),(1323,495453140528291910),(1324,4058752127208035762198),(1325,508963937195270152),(1326,7674638264415596716168),(1327,1044962122512515238),(1328,1121523316177813670),(1329,6936754982421794029713),(1330,1076487317018214562),(1331,8523409190731657134287),(1332,614085362838499057492575682680),(1333,140754267414718),(1334,14499438108649581494276),(1335,11953958589105986699334),(1336,8781695141208258961583),(1337,1044962122311327951),(1338,563017031214735420),(1339,1071983720075149383),(1340,140754267390063),(1341,7932987261437885997188),(1342,32038674276312695781498884),(1343,56631157776406),(1344,2535581007851001123897026340339718),(1345,56825933763533429223432340),(1346,495453140528062471),(1347,1080981565830127687),(1348,56630687973398),(1349,4612194982366663966773),(1350,2147663877),(1351,140753462124734),(1352,2535563673064448460006931931856913),(1353,62129386848273),(1354,4161241117),(1355,1067447680156934276),(1356,88859885128368867582066694),(1357,549700692145365843807141281937),(1358,1135011021691650204),(1359,495453140528439334),(1360,17614096554156082120646062487361650708),(1361,1080990369707925609),(1362,57181383213061),(1363,8892168410377017901201),(1364,8781650092566125265041),(1365,62870636653088117823225992),(1366,1130534910794539170),(1367,14610384314611676856352),(1368,26296424220596698611761156),(1369,1135007172124975158),(1370,9445818455308029493410),(1371,8892393620047616409769),(1372,9261364533069014925476),(1373,98966516506685),(1374,1153043562075881634),(1375,307041169708493860410606764060),(1376,468412845562855429),(1377,5192923331761572848966106965803218),(1378,1026919679208005684),(1379,1135032458745421929),(1380,4026900497),(1381,3837377684776531107872),(1382,1085494518957400233),(1383,1085494519158726825),(1384,134154512015381),(1385,563007134804353069),(1386,6493974569610130817105),(1387,981897982156111924),(1388,508963939007627272),(1389,31435871780660139377737737),(1390,140754468716734),(1391,1787965339640979460),(1392,123314603042287727034376258),(1393,37783470270965980770877486),(1394,1040457421293019305),(1395,810733704834072711),(1396,139102919516317),(1397,16980476129),(1398,968371786755506323),(1399,118209647976595),(1400,88255422209552704338296836),(1401,47832917008403),(1402,4161200147),(1403,68727060406304),(1404,9150589481488167305336),(1405,391851654649405462),(1406,468429893160902701),(1407,32040039520043727525085250),(1408,1000287592003346619396503273478),(1409,1098997070428545181),(1410,1139529467074879645),(1411,1823994134915096582),(1412,137997098688541),(1413,62870636594536924620849285),(1414,53199119357155448965939336),(1415,779215654804922503),(1416,62129588469840),(1417,563003285104599072),(1418,1260139123313870602897710596919520052052869164),(1419,139104194666718),(1420,140754468454511),(1421,16912310332),(1422,1085491220153893009),(1423,8412661156899544367261),(1424,8389484636),(1425,1076422440597127248),(1426,1139543211775533218),(1427,68725651243067),(1428,1117010915222388856),(1429,9999482888),(1430,74962403673991226116571284),(1431,131407076188294),(1432,13429788193594314162225),(1433,139104396099806),(1434,1121495822816559236),(1435,139104395968702),(1436,9298127387684947132540),(1437,468427692862636064),(1438,30239858483222),(1439,68725651120160),(1440,8389361723),(1441,1153060606586691772),(1442,860291444824621213),(1443,5839044627),(1444,468430992672809039),(1445,8892375605650248040624),(1446,486445941273698372),(1447,20605184100368234123130393486312914948),(1448,140754468380829),(1449,277318517883936931955645480969),(1450,468430992873545735),(1451,134154848600212),(1452,144297005587189147951293642795418974175264),(1453,6912925715),(1454,495453140528414807),(1455,139104597409980),(1456,4021858637960634998792),(1457,37782953708079925550268453),(1458,468427692862652424),(1459,19949194611138482535448580),(1460,108312969494662),(1461,57181114761233),(1462,131407277514886),(1463,1026940575633997924),(1464,76171551124778208997392574),(1465,134154848206917),(1466,9297974246605583335548),(1467,1085495069048881318),(1468,60480052568151),(1469,968378385771675814),(1470,4665486585927598045061330173493350),(1471,508966138500743185),(1472,1121527164602982598),(1473,279806487847933670800211755014),(1474,6308945939),(1475,8892262985418631422092),(1476,1085494518219399313),(1477,139104597450940),(1478,9335079421528614609044),(1479,2271899778577775274351287710793772),(1480,6510329873),(1481,8892375605650314944687),(1482,139104395632813),(1483,981902380337037398),(1484,68725986926624),(1485,3910993502292410744876),(1486,68723436609568),(1487,130857119236286),(1488,122060220711062),(1489,76473561164678446676459677),(1490,7674638247921580048519),(1491,132506655170695),(1492,1153058409979633880),(1493,7674552679528794259592),(1494,9335178535360469500129),(1495,68723637919792),(1496,9003042552146193694926),(1497,144297005587169337887797071298041693143044),(1498,1026940575633998021),(1499,1121528813870366817),(1500,9445804950009457393862),(1501,1153054010657570978),(1502,77380144785882828458180765),(1503,73753367372096930460573892),(1504,1576312102623821902),(1505,136905372795095),(1506,1010196854899879905402200621122),(1507,1126021966526472382),(1508,1080987069898653895),(1509,68725987065885),(1510,53332622442513),(1511,68726724976693),(1512,999917328870326343),(1513,999917328869679127),(1514,99515802632220),(1515,436896997912920086),(1516,896315842521899142),(1517,32040076422541273222185026),(1518,122602056712224),(1519,9445858997602965242062),(1520,4612235519711314026566),(1521,77380144857964063808045201),(1522,62129319985231),(1523,7564011834922329342097),(1524,2535563673064743729522496907083842),(1525,140754468872397),(1526,8892267488468502978700),(1527,9334836216703174738065),(1528,6493974569610130817159),(1529,1121530463808979160),(1530,1044962122512277637),(1531,5838733319),(1532,8389115933),(1533,4612154448320548937796),(1534,563007134804754509),(1535,1842000837849948164),(1536,563012082607030325),(1537,98410317652004),(1538,9445858993754137485446),(1539,4169432591651232735311),(1540,508966138500882449),(1541,8486475169637499846790),(1542,8449424029661579591814),(1543,99516138307731),(1544,126455112474729),(1545,62870636653085369849487496),(1546,9335178535359663800493),(1547,68723168157732),(1548,73753367372096930460377261),(1549,131952670613609),(1550,9187550532977523703905),(1551,9003096605238333579428),(1552,1121526065091354820),(1553,100616589467780),(1554,118761685827734),(1555,99517077823622),(1556,9187519006128649724039),(1557,262471701406067351385574752260),(1558,134155519844500),(1559,62129386864657),(1560,508966138433806372),(1561,563003285842878496),(1562,563012082338471968),(1563,70126220951341721758015622),(1564,123709084868675),(1565,5839020087),(1566,252559717245803276298761584644),(1567,9224471042172816867506),(1568,1946337300),(1569,3557007382),(1570,15101255830),(1571,134154915823749),(1572,136903694893189),(1573,1076417492459208774),(1574,53329870954518),(1575,53332488618013),(1576,123709488013469),(1577,9187528000683587739782),(1578,6509740052),(1579,279253416621113366),(1580,123709756686490),(1581,1153054010657718447),(1582,1153043562142892182),(1583,1153060607324987597),(1584,32038969469258819210313750),(1585,1153058959735447774),(1586,66528037576771),(1587,1153045214162190481),(1588,131956831363177),(1589,67103352950414751847989380),(1590,5839020054),(1591,1139536062198317213),(1592,139103322169477),(1593,1139548161054703841),(1594,1153054010859184318),(1595,1013431976446263441),(1596,9445818456959444320401),(1597,4361203391989789400602839052197981),(1598,51682885484599),(1599,1324114371378864147),(1600,29140413816852),(1601,1040455772629680294),(1602,140753462108350),(1603,140753663287486),(1604,139105000063164),(1605,77380587633871624294744226),(1606,62129789796369),(1607,756691059061342340),(1608,508966138433806404),(1609,9002984000950977872051),(1610,1099004217589399685),(1611,32989308690452),(1612,2147647505),(1613,972895731106570390),(1614,131956697145449),(1615,68723033915428),(1616,139104932839614),(1617,436896996301971476),(1618,1153058409308528856),(1619,1135039063399170237),(1620,999917878962176135),(1621,1080994217999245484),(1622,136904097587335),(1623,8560068465856640852101),(1624,72846340682231216505757705),(1625,139104932921559),(1626,999917328870719623),(1627,9187577559523157352663),(1628,1013428677844287623),(1629,9335137996365948010660),(1630,71637304344289428509073540),(1631,73752924623204367514050724),(1632,563012082741321796),(1633,14462706751190205644806),(1634,1153045214162247888),(1635,134154915315859),(1636,9003051565391419875492),(1637,2617507847),(1638,131957302001805),(1639,1004420928095289396),(1640,138005085454484),(1641,68723637747741),(1642,1139528365549494324),(1643,9187577559523090243800),(1644,70126220951332925597876375),(1645,9482725463602595774642),(1646,8412688190593480171652),(1647,616566985794377865346520776836),(1648,8191210153272293859463),(1649,131951059804241),(1650,5071206587893929989214439466221718),(1651,137454457438383),(1652,69823804902881143901438114),(1653,139104932970718),(1654,1013430327178879126),(1655,9445818456959444689056),(1656,508963937866604583),(1657,139103322169540),(1658,105011749855285),(1659,75566719199019676841803930),(1660,68723033800724),(1661,15235317908),(1662,53332622811168),(1663,1139547611097530584),(1664,30830043577577798159613956),(1665,9335174029561080299694),(1666,81922005311524),(1667,127558852722851),(1668,1747451633954234372),(1669,1071983720276615337),(1670,9224371956382669381779),(1671,32038674285319895036256262),(1672,508967238012510256),(1673,1008926177124515936),(1674,262470492037476332790507159556),(1675,3691249671),(1676,15101255863),(1677,1067448230181314708),(1678,262472305979671133941301526556),(1679,103915929854108),(1680,55528894382125),(1681,8560329705974398238855),(1682,8560329705974398263431),(1683,119687567288493311217205314),(1684,9224444015624163000482),(1685,115461875736709),(1686,1652879341253935148),(1687,47832917008437),(1688,117661570228361),(1689,132506655170726),(1690,1071984270166999175),(1691,508967238012370989),(1692,1040453574143393927),(1693,1121522765952377038),(1694,51133398310982),(1695,269899643983874462136911577092),(1696,126457663250599),(1697,53332622835741),(1698,57180846399558),(1699,55528894341140),(1700,20856405592772658254225414),(1701,90713736257586),(1702,47833453936695),(1703,6509723656),(1704,8389492795),(1705,279808000370424893023302664236),(1706,129757943210147),(1707,2150158270771006118244577152786476),(1708,8560329705973257527431),(1709,7181320242),(1710,468422195371114503),(1711,68727060545581),(1712,6510067760),(1713,9187564039927511056591),(1714,56630687809591),(1715,508963389252026455),(1716,20856405592772658119983110),(1717,105009199374389),(1718,802222928558244485493789605937),(1719,144296838723706290810587421937615167987716),(1720,17614360195764928077464284904494039061),(1721,103907406004244),(1722,30238717411347),(1723,2150158270771006118239077111218180),(1724,68723436593188),(1725,468429893093924934),(1726,139104932995279),(1727,139104194666711),(1728,47832446869511),(1729,132506655170758),(1730,633898146381248673390049542278),(1731,118209580957847),(1732,1031446924644434117),(1733,126457864577158),(1734,69217054412140212074381445),(1735,1076487319904272581),(1736,9445872508951535927465),(1737,29140346839060),(1738,1139537714419056815),(1739,968372884052189236),(1740,6641575525653079162932),(1741,89617714692196),(1742,8191075029339883053191),(1743,7342610376390283010182),(1744,1819512527802261548),(1745,981897982156128310),(1746,9298172442926566744188),(1747,8449622216086086123676),(1748,1085494517078237350),(1749,574474002033251765351130742806),(1750,9003096601389706879145),(1751,1085493417432424617),(1752,170158797597617918186886011465999340421166),(1753,119860593524904),(1754,9150666055327424430270),(1755,140753663410351),(1756,12819202210),(1757,88859885128367218314625047),(1758,59243416400319521383055493),(1759,68726725247029),(1760,67623992074276),(1761,633901471333126028036807459020),(1762,18112131092258351762118115267283402758),(1763,247607957420766206619247853574),(1764,1819512527668027438),(1765,92369446740029),(1766,224306815295565),(1767,85771570913308),(1768,47834259185671),(1769,468430992873914404),(1770,6014296167251048366201),(1771,633892399334489998594207571990),(1772,9445732859425439613078),(1773,68723637968928),(1774,702630265440616476),(1775,626448742787238901243712700549),(1776,6494042131851214160008),(1777,32040076422542922489626690),(1778,1085469776657326242),(1779,92368641335345),(1780,9334786668309637005398),(1781,118478567708927282362368006),(1782,1153058958460182727),(1783,1153060609204297933),(1784,125908578574484),(1785,7674566190327542120583),(1786,1044961022799708293),(1787,16979878009),(1788,6752319077325906935860),(1789,123160269258848),(1790,1153045214162247840),(1791,77380440005869244704604257),(1792,62126098341920),(1793,9187519003931237310671),(1794,1324114369768120326),(1795,136903896268996),(1796,29140078297108),(1797,8892344073304956895284),(1798,468422195505823751),(1799,490925348289396781),(1800,9445818456959444705440),(1801,549700692219197857197966205078),(1802,1121495274603593780),(1803,10773348928149528936452),(1804,100617260679191),(1805,2292174757820628414903070497103876),(1806,1116993323036344440),(1807,75264155684703894810968198),(1808,7932924209393097015348),(1809,860286490713161751),(1810,1031444175932506318),(1812,136349106503689),(1813,9150598490336890331256),(1814,1117016417612955768),(1815,9335151511562809516192),(1816,136354408792184),(1818,9335137994716478775460),(1819,9445872502350774812829),(1821,9150404781666843664404),(1823,463924093772226582),(1824,109407246106679),(1825,4169432591651031146543),(1826,2292169807571370293487072987627524),(1827,508966138500735024),(1828,88516524957716),(1829,180241),(1831,16778911919),(1833,1121530463204942040),(1835,136349911810081),(1837,57179973926929),(1838,98965710602249),(1839,8301845569623447470102),(1840,596757225156504618829234905250),(1841,68726724927508),(1842,5838635015),(1844,136349106503713),(1845,75566719199019676841803926),(1847,16644489269),(1848,1135007721545826428),(1849,76171182140333495109787796),(1850,1116971880479072316),(1852,9445818456959042035872),(1854,986376289861664908),(1856,17614360195764928077432756408097587204),(1857,837764099563724943),(1858,837766848812695697),(1859,1139547057448484960),(1862,596757225156310956348273868950),(1863,9150598458994835988540),(1866,468427692258238472),(1867,4169450606598088532001),(1868,122609238196278),(1869,9445872513895646904477),(1870,6493961058811382956168),(1871,1139536611148849264),(1872,140754468593854),(1873,9335137999114860945570),(1874,837764099563708551),(1875,1117024664285020265),(1877,70126220951326327857029282),(1879,70126220757667695589400738),(1880,77380587606848376122130589),(1881,1153054009650938018),(1882,126459139006569),(1883,8892267488468502978696),(1884,9335137972723360481437),(1885,9445872512798148714616),(1886,123155772080161),(1887,53330475081745),(1888,9445872508401847091374),(1890,1153060609606852813),(1891,14966948008),(1894,9445872508401713086673),(1896,14905478176593488027680),(1897,1044962122512392367),(1898,9150404781666373705748),(1900,123709488234653),(1901,1139543211305771170),(1902,12080971831),(1903,122608365002807),(1905,136905372229734),(1906,163857),(1907,9150661540731338219640),(1908,1130507972356915350),(1909,9335151512112162160797),(1910,1139543211976859810),(1912,65894242622850078675615876),(1913,136904701681871),(1914,9445746397715132317841),(1915,9335174031760842088664),(1916,1842034377115516977),(1917,125355600846953),(1918,1035951067718557792),(1919,1035926878462746676),(1920,1035927977974374454),(1922,1026943868463816800),(1923,132506722295971),(1924,125355265302633),(1925,124809201172684),(1926,1080963974248079414),(1927,1080962874736451636),(1930,29139474219027),(1931,262473816140686350512724017158),(1936,846764701413154949),(1937,4563938349090107170273023491113093),(1938,8191286718314249896081),(1939,8301967182756507205777),(1940,1139536614974398628),(1941,1463706163987136516),(1942,860289795288826018),(1943,3557031941),(1944,125908712800453),(1945,9003038048545895186580),(1946,1076480171736342663),(1947,57180443664405),(1948,468418896635412488),(1949,139103120875677),(1951,136901277696052),(1952,855784545655636115),(1953,134155117199508),(1956,391843407708028957),(1957,436896996302168093),(1962,619043772456560814832307585204),(1963,9445872513900344762530),(1966,29139205857288),(1967,57181114777617),(1968,1153060607324881084),(1969,9445858998152788189403),(1975,116008611012695),(1976,77375089842022193840971798),(1977,810733704968315012),(1978,131956831748201),(1981,122601385541654),(1983,139103723774005),(1984,508960089374457885),(1985,53331481591837),(1986,3837386693625053306912),(1987,1130507972356784167),(1989,14647012048045118373892),(1990,4095654600562530762796),(1991,1080987069898670277),(1992,14905478176593353826336),(1993,16644374581),(1994,11275280437),(1995,1130534363857469606),(1996,436899197472735261),(1998,2292174757820739149429401725435933),(1999,1152978686124417079),(2001,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b56219842f0da9 0x12ea548c1991521 0x3cfa713c4c708fe 0xa145ff4e3381fe) (w 0x2f9431b803107e2 0x175c6188b4d17fa 0x3c8455d4bff8a82 0x31043e64c31864a)) (q (w 0x1ea271cc0d701da 0x333c63147a980a2 0x1b4c31d86ce999f 0x393608487a29c7b) (w 0x2cca728c0531a1d 0xba272ac6170a2e 0x382c29942e98b4e 0x2c2e03b8b0a9c17))) (q (q (w 0x34962a185ab1a49 0x11c41c88df16d5 0x16c2614e5980e6 0x2a9456f405b80be) (w 0x39b61e084be9ccf 0x50253ecafd14f9 0x31c1c6414181da 0x2bf67138cad0fce)) (q (w 0x389e23f810f1cd9 0x2bb2726c10f1c99 0xa5c40e4137826e 0x2b9e00b8ae695db) (w 0x10624a804109c1 0x7bc2d78caf1d19 0x24c04d87a3078e 0x8e41be4e778fda)))) (q (q (q (w 0x23760cb88dc9cf7 0x207273fc39f16ad 0x2cac5ab4e899d0a 0x3a2e04980b89657) (w 0x1bb2748c6ad17bd 0x1a2c64a4e939646 0x8e611c8c60992b 0x211441c898f1ac2)) (q (w 0x2adc40e4ea98332 0x2fae3788bea9d5b 0x1ba4645827712ad 0x3e7455f4c8b8d4e) (w 0x18c41b1842d106e 0xc9436985d50bfa 0x211441c835b131e 0x115435384050fda))) (q (q (w 0x3b0e426894d09a2 0x33942c28d9f0429 0x347c573862316da 0x6740a7817e9b3f) (w 0x48407a84c31b3e 0x170c1c98b5701ae 0x175413e8b5f15fe 0x1bb430386310c6a)) (q (w 0x1eb4034881d1d86 0x115422d894d128e 0x12843f688451072 0x10141f9851b08fe) (w 0x2fac42486a70d0e 0x23d44258d97109a 0x322c379883f0332 0x146c3f6884d0d0e))))) (q (q (q (q (w 0xfc13c8e9c829f 0x3a1431885d71082 0x1ba437586af0c0e 0x21c40e80690fda) (w 0x11544a380730f5a 0x365c23f88490a36 0x53c27687cd0332 0x1aec1408b14807f)) (q (w 0x263c1be8ddb1abe 0x11544a6803f06b6 0x20fc381819909c6 0x1acc20288451072) (w 0x212c6cb814f1092 0x12640638356807f 0x13144898ca9188e 0x2bf40d7435788fe))) (q (q (w 0x18d623f84c71892 0x18d44248357007d 0x382a01fc7ed0a36 0x2bf628d84c50df2) (w 0x11a4043805f016d 0x1a43d682970986 0x49c772881d01ea 0x66406b81410242)) (q (w 0x2bf441f84ed0f9a 0x146c0a7847f07ee 0x17c57680b6962b 0x1eb423f8cb500b2) (w 0x18d44258d9716d6 0xf72576c7ed0a36 0x2f4e21e812517a6 0x1d8c57687a3017e)))) (q (q (q (w 0xe8420d84131676 0x138c58a8b570726 0xfc57e883f0332 0x365c23f88451072) (w 0x18d442583f7080a 0xfe0a787ed0a36 0xc6c11982710b11 0x107c0af85f50c86)) (q (w 0xc6c20e8eac8637 0x263c1be832504fa 0x18446318b7106b6 0x12f4261848f078e) (w 0x199c35983f308fe 0x53c0a0803f0cd2 0x6643f6851b0c6a 0xc6e1fb8afd107e))) (q (q (w 0x1a4043829713c9 0x237409287ad103a 0x20fc0cc831b01ea 0x251a18dc3f715fa) (w 0xc6c22184691cba 0x11fc57e883f0332 0x18d44258d9707ee 0x29e218dc7ed0a36)) (q (w 0x110c23386310e06 0x115459186e48c87 0x29e6424883f0e06 0x131458ac1a30a69) (w 0x21f43d6864314f2 0x365c18d88490bae 0x146c31a884b0d66 0x2104333814f0fda)))))) (q (q (q (q (q (w 0x3dca18dc03f0d16 0x274c1c984971c72 0x2bf407a88490bae 0x13b441f84c51226) (w 0x365c23f87cd1576 0x146c31a884b07ee 0x1a2c420814f0fda 0x175c53c4643807e)) (q (w 0x2da53cc6b31092 0x1a440e829700b6 0x29e42348aed11be 0x66472c87ad010e) (w 0x11c65484c5107e 0x2104321813f0636 0x53c01f86670d16 0x212c6cb847f1072))) (q (q (w 0xfe3f6851b0c6a 0x16e1de865315ad 0x146c23f8cb5007e 0x71c0ce8a40829f) (w 0x2fc3d1807f008a 0x2074034806f0e3a 0x237454681250f5a 0x4fc41c80f50242)) (q (w 0x3aa218dc83f0332 0x287c1ad883715be 0x108421c87630dda 0xea4552865315ae) (w 0x124c247831b0986 0xfc23f88451072 0x146c31a884b1b2e 0x138c27486b30fda)))) (q (q (q (w 0x2c2a18dc83f029e 0x20742218297033a 0x2b5a247c3a907ae 0xa5c329819d170e) (w 0xf45b587ad103a 0xc6c5ab8393074e 0x18d44258d97007e 0x5042a387ed0a36)) (q (w 0x2aa218dc83f029e 0x2dac3d68463096a 0x10ec74480b68927 0x1eb423184930986) (w 0xf430b8b6b006e 0x2d5c56b8393074e 0xc6c33386ad0d5e 0x212c6cb803f08fe))) (q (q (w 0x151c3f6851b0c6a 0xc6e41f814f0282 0xe9c5b5848f0f59 0xc6c24b84bb0726) (w 0xfc23f814f0282 0x18d44258d97107e 0x53e2a387ed0a36 0xc6e34386f11915)) (q (w 0x2fc59d8bd30ec5 0x32545ab87a30726 0x11fc42288390282 0x18d44258d970332) (w 0x123e34587ed0a36 0x130a249c9291a51 0x2104247810f00b6 0x20fc27484e3029e))))) (q (q (q (q (w 0xc6c426803f08fe 0x136a02dc7ed0a36 0x1be465486ad199e 0x11fc02d84c515fa) (w 0x13f202dc51b007e 0x146c23f814f821e 0x29e46ef884c891f 0x2fc1c38c951082)) (q (w 0x20e407a81210e3a 0x1bc0388069027e 0x251c40e80730f5a 0x11fc02d884908aa) (w 0x123c0a081991b2e 0xfc3298ad7107e 0x1fb428d86351096 0x2afc3598702891f))) (q (q (w 0xea421c8d450dca 0x2534268848f0986 0x211441c883f0332 0x212409f8d9708fe) (w 0x146c31a884b00b6 0x194c56b84210fda 0x3d472f448f807e 0x131448987651316)) (q (w 0x11fc3298ad7091e 0x2532247c51b007e 0x13a4271819911fa 0x2b5c426883f0842) (w 0x199c35686a706ae 0x20e402d8849091e 0xfc28d84a1108a 0xd5e25088fc80b7)))) (q (q (q (w 0x95405b81650179 0x175409d8b5f06a2 0x11b4318827d09c2 0x1084216882f15ae) (w 0x251c3d6806906ae 0x212422a894d08b6 0x213434386a70636 0x20fc27684e509d6)) (q (w 0x365c23f88451072 0x1fb428d86351096 0x16c3e6818b007e 0x294c317884886af) (w 0xe4c37c83d713a6 0x38e41ad84970dd2 0x21343d18abb19a6 0x13845148841019e))) (q (q (w 0x212c6cb8da70d5a 0x1f340c587ed0c6a 0x244c07a8ca900b6 0x1d941d484c508fe) (w 0x1d8a067c51b06ae 0x13bc27380d9087a 0x35fc4268121024a 0x33c56b84210872)) (q (w 0x62c01f88451072 0x146c3b2805b0f9a 0x131423f891301ea 0x2fcc4e6403f86ae) (w 0x33e25986ec80b7 0xd5e2eb85a10c61 0x29b2247c5a11919 0x108c48744db81c2))))))) (q (q (q (q (q (q (w 0xc441258f2c8847 0x384014891c8623 0xbba27eca210053 0x7bc469858d0972) (w 0x27b409146438b5e 0x243e06f87d491bf 0x15ac3494929907a 0x12a432f8dba8d27)) (q (w 0x10dc5e3498b895e 0x20c20f49cd92ea 0x1f444140838742 0xbae17587149453) (w 0x29c438ac27705dd 0x42c4ba4a6d83ea 0x162c2c482ef0872 0x120c33d831d002e))) (q (q (w 0x29c634685430556 0x280c53880e905d5 0xbae34685430906 0x95c538c0e905a9) (w 0x7d411981d30ac2 0x7434682ab0a86 0x1b8c33d4a7985d6 0xaac06380cd05de)) (q (w 0x150c53c85890d1a 0x158412b82d4819b 0x29b253cc68d03a6 0x33453c8233020e) (w 0xaac2a1801d05d6 0xbae3468c18819b 0x12047988bbf0035 0x18c177831d0cf6)))) (q (q (q (w 0x1a34155858512ea 0x150c5c982eb0466 0xe2a18ec6131a0e 0x1de22c2c5651436) (w 0x7e42c281d515ca 0x1a34066831d0b16 0x161218ecd070a86 0x161c0fc838d03aa)) (q (w 0x33434685430b12 0x12243ca4a6d9a0e 0x161457ec1d515db 0x12342b24b0b8d1a) (w 0xd8c33d81d314f2 0x162c03182ef0dc6 0xaac2a18b0b03f2 0x29b468380cd0d1a))) (q (q (w 0x303218eca6d063a 0x150c0668585039a 0x4c4ff45858d1a 0x3562066c0cd0b0a) (w 0xc7406685858782 0x5c440940cd8a86 0x27fe2fd8362863b 0x159a536c0eb0089)) (q (w 0x1a34166834d194e 0x16ac2d48832859b 0x41c1c64a79819a 0xd8c17780631647) (w 0x2e4e15581d503a6 0x125c0c081a10999 0xe341d282cd027a 0x10ec13d829b020e))))) (q (q (q (q (w 0x18c4ba83f307fa 0xd9c17782cf0972 0x16a415585430456 0xc742bf857b0b56) (w 0x2c8a166c0cd0b4e 0x18c4ba83f311fe 0x16a415582ef059e 0xb344ae868d0afe)) (q (w 0xd9e06685a7063a 0xd6c41a8bf90f95 0xb344ea895d06ce 0x3342d3831d0b56) (w 0xd9e5c989b8859b 0x1a34155818b0f96 0x334c1b38ddc8973 0x1a3415582d706f2))) (q (q (w 0xd9e25c807d106a 0x1bc23d84211a7d 0x2a344ba86c10d7e 0x18c3fb8125095a) (w 0xdbc17789f301ea 0x20d425c836706b6 0x150c410883300fa 0xea42d585a90556)) (q (w 0x169c18e857f0af6 0x23ea1b3c2cd019a 0x4842568a8d00de 0xd6c17780f5024a) (w 0x12e441a837d14a6 0xea415582b91042 0xc742bf85ab00fa 0xd9c16680cd0b4e)))) (q (q (q (w 0x3342d585a91066 0xb3606685ab104a 0xe7c4ff8b930acd 0x42c60782ef1046) (w 0x11fc5ec8c95071a 0x150c2bf82cd0782 0x169c18e868d0556 0x146400f42cd819a)) (q (w 0x303c26184df1cfe 0x11fc33d82cd0216 0xd9e34685430556 0x163a1c3c3870f29) (w 0x44c0fc84c30dc2 0x15fe0788c948973 0x15fc1c380e906cd 0x150c23f867b0972))) (q (q (w 0x3342d3868d0556 0xd2c16a4367859a 0x1c521c3c68d03a6 0xaac1198a2303ea) (w 0xb3406685a7063a 0x28b40c587a48973 0x2f44188de706fe 0x1c0c239852f0a62)) (q (w 0xdac30e851d0dd6 0x95403c85671e62 0xc9412b83490496 0x12e40e9838705aa) (w 0xaac60789af09be 0x3342d585a90b4e 0x292c07480170022 0x95608385430d1a)))))) (q (q (q (q (q (w 0x363a1c3c6af19d1 0xe2c0fc858f0d5a 0xd2412b899b1182 0xaac2a181d305aa) (w 0x3342d3831d0d1a 0xe1a12bc255059a 0xb3406685a7063a 0x1a342a182ab0cf6)) (q (w 0xc5c57e82d48973 0x12e42be81f91446 0xb3406685a704ae 0x150c155867b04aa) (w 0x299451142578d1a 0xb3406685a7063a 0xa041428b9a8973 0x1f2c0c58a5319a6))) (q (q (w 0xd0c41a8b1b1062 0xc0434682d5064a 0x75416b882500fa 0x203c1c783670b56) (w 0xc7412b82550556 0x32fa12bc0cd0b4e 0x203a1b3c68d03a6 0xd8c12b44df86c6)) (q (w 0x169c18e84b914f2 0x150c1cf8367019a 0xc7415584de84af 0xc7412b80f107ea) (w 0xd9c12a80cd0b4e 0x6a12bc543073e 0xaac1b3c61d13ce 0x7e42c782570d1a)))) (q (q (q (w 0x12e2166c2cd0a86 0x23fc16a85f9068a 0x2bb407881d51182 0xaac2a18257059a) (w 0x3342d485a70d1a 0x3ac57640cd84aa 0x298417f425581ca 0x2bb457280cd03f2)) (q (w 0xb36798855e84af 0x3b4c0e487230465 0xbfc1a2c5ab1992 0x18c066868b1e62) (w 0x95c18e84cb03f2 0x94c61044b995da 0x133417a8f310bd2 0x95c1e080cd0972))) (q (q (w 0x306c419425395da 0xb3634582cc84af 0x308225cc6790929 0xbbc1b182ff0bf6) (w 0x3343458f310972 0x94c00d81f9063a 0xd1226fcaed00c6 0x18c26f868b1e62)) (q (w 0xd1657681f9063a 0x137e0fc83bf1905 0x3cc41668cbd0bd1 0x3082297c5a90a86) (w 0xbfa20ec41d0836 0x249a298c2ef0556 0xde436282610816 0x102e59f8b4106fe))))) (q (q (q (q (w 0x2104424859f1099 0x19bc3578eaa8afb 0xea41e582288aff 0x154432f853f095a) (w 0x1a3c3f642298aae 0x263c4c885830797 0x160c19983ca8dc3 0x1ffc48888f88797)) (q (w 0x1c560d18b1c8b07 0x1be42878c790f65 0xde44008187032a 0x37dc40d83cb0dc2) (w 0x4c00c81711026 0x2ac2391c35b003a 0x23541728a8d00a6 0x30fa3cac0ff1a9a))) (q (q (w 0x45c1bc48138d16 0xb8470282e29047 0x23ee3798c8a9183 0x1bb247fc1e30aed) (w 0x244634f86591896 0x6024cdc53f14ed 0x5c46cd49af8262 0x5c60b88e9e9373)) (q (w 0xc724f3cee30639 0x19f477b49f39e0e 0x288e2d58bf493ff 0x312532c50f1bf5) (w 0x18c52640c58ad6 0x29de37a8ba8949b 0x4da0a0c0ef0281 0x6847934137856a)))) (q (q (q (w 0x1e062428780856b 0x380a187c6fd061d 0x145c36a4a798a16 0x2a60b880a88dab) (w 0x140a021c67f0085 0x3b46c641718b8a 0xe1e33783868a07 0x2a6a558c31d1bb1)) (q (w 0xeac5eb4a9b833a 0x236e1ed88da95fb 0x315a58ec0db1e29 0x3bc3554b2386be) (w 0x2abe5908aae8d57 0xd925c9c62d1ad9 0x1654408436587b6 0x102e590840a9023))) (q (q (w 0x2902590c59d1171 0x3d8a5d4c1ab1a36 0x2ad25dfc6f90d5a 0xcdc5644bc786c6) (w 0x2f4e39183629593 0x16224a2c9451331 0x9ae33789a104d6 0x30dc00b800f0689)) (q (w 0xfdc1f9854315ca 0x2f5e2d288c895cb 0x112637584490b11 0x4bc5fac01515d9) (w 0x88454e4c0d8266 0x1a8426886c0953b 0x2b7c5a78c54981f 0x30fe11b85509833)))))))) (q (q (q (q (q (q (q (w 0x89411586231a51 0x5c08583ee9897 0x30e26580c287df 0x32da62bc0e7198d) (w 0x141429a4c798b66 0x36b41194c8388c2 0x322265ac6770562 0x3143f24cb792d2)) (q (w 0x32f603e8834818b 0x32fe13282690aed 0x101e1ef840707b9 0x181c2ba8f87143d) (w 0x1bac0b58554998f 0x88c6548b6d18a6 0x132428386f71226 0x11fc34089310b62))) (q (q (w 0x88e15c82d705f2 0x277a29dc6d50a75 0x88e47688630446 0x3c8a1f4c7d307d1) (w 0x1f922aac07f01da 0xbdc4268c430186 0x218c111889501fe 0x3182111c83505ea)) (q (w 0x87610e821706ba 0x283a36ac9cd19d1 0x4cc67b47d38c8a 0x18446ff48ed8d5a) (w 0x145437449138dea 0x32c66c49318d5a 0x121624285130986 0x1c4c38ccd270e31)))) (q (q (q (w 0x23f24efc71d0e16 0x2c1c6ba4a0f9676 0x314e2ca8b4c96db 0x13dc1f88ae11625) (w 0x1e6a45ec8bd09f2 0x197c478445d88ba 0x1af4523883691e3 0xf5c015840f0202)) (q (w 0x1d04274844d07be 0x20e442287910f26 0x103e27b84f909ea 0xbfc6d687ff1081) (w 0x3ba437a81dd1096 0x1bac333866f1342 0x1c1c41b836b143e 0xebc42484f50fda))) (q (q (w 0x291e54480f504ba 0xbbc40e868b1969 0x15dc5bc81dd1082 0x1fb412e8a470c0e) (w 0x291e2ce83af1092 0xbbc3458cb505fd 0x15dc5bc81dd1082 0x1a443f686070c32)) (q (w 0xdac54480f50b3a 0x2b861d78707106e 0x287c30685cd1dd1 0xdac5238ae1081e) (w 0x1c1c544883701ea 0x3354426859d1092 0x13e427a83af0942 0x10f422683de881f))))) (q (q (q (q (w 0x23c43c887930e82 0x211427c84f7081e 0x2d6c1d7859d1072 0x1d8c399898a881f) (w 0x46c07f8423089a 0x103c46684af08f2 0xebc2ce8839108a 0x10f479c83de8237)) (q (w 0x18343c887930e82 0x63e143818e881f 0x17361ca89e907c1 0x3582478c3ab16c9) (w 0x1d1445e498b8502 0x262c0cc8ddb1abe 0x27a6422883911ea 0x3fc092804b1309))) (q (q (w 0x1ccc1d781e48097 0x376c1be82810e7e 0xcdc41b88450096 0x20dc07f8afb11ea) (w 0xde441b80ff05ca 0x62c06187cc8097 0x12e4f4883f0096 0x12a0f2c3a1092d)) (q (w 0x2e0c3e6404b932a 0x3fc1af83b70186 0x12c41c82f5106e 0x394a025c8451086) (w 0x12c2d889858d02 0x2fca025c81d0996 0x16e4523c6810996 0x2a9a025c04b1092)))) (q (q (q (w 0x18fc2994aa7852a 0x12e025881c8c7f 0x12c41e84c91425 0x132633f8c788097) (w 0x12a1f4c66b07d1 0x393425e404b8dee 0x126e025849a9427 0x16a570c6971809)) (q (w 0x16e025883f0cd6 0x19fc1f986171331 0x12ec5f983c71b16 0x3c47a86b300b6) (w 0x16e453b86f50936 0x20fc28d897f1092 0x16e01f849b0096 0x25fa24dc5b917e5))) (q (q (w 0x12c41f8199007e 0x266424d88489333 0x19ac02d8a129333 0xfc4b9405b9332) (w 0x16c27a804b107e 0x2bdc493405b903a 0xd741af898109d2 0x2bf461989738332)) (q (w 0x20dc4ccc9e901fe 0x23d441c8845132a 0x27a6025883f0332 0x16e424805b107a) (w 0x207402d86810935 0x126e19c892c80b7 0x23d441c88451331 0x24b6025883f0332)))))) (q (q (q (q (q (w 0x38524ccc4c700b5 0x20744cc883d125a 0x2edc76f8912925b 0x20fc41e8995106e) (w 0x266442485ad0096 0x2a94578492d925a 0xfc439785970a82 0x20e442283d317f6)) (q (w 0x6640ba85970a82 0xf4e025883f11ea 0x492509c4f90a4d 0x24e45ad8a77887a) (w 0xe6450983f10ec6 0x21140ba83d3072a 0x12c41f81991072 0xf4e5fb871282eb))) (q (q (w 0x13a41f8819916b6 0x5d42718839108a 0x2a9447a804b107e 0x111429441758b2e) (w 0x235c0ba88f589f2 0x20fc0cc8999107a 0x24b442188410096 0x36bc7bd8ab48097)) (q (w 0x1fb464389311e62 0xd6c57d41758dea 0x265441b82f902ea 0x235c71989e91092) (w 0x20f2025c04b125a 0x12e02d804b098e 0x2a5202dc68b183d 0x28ea0bac7cd1576)))) (q (q (q (w 0x11ac29a4837810a 0x26563428c14925b 0x335411485d71099 0x8a6025884b107a) (w 0x2dea4ccc1070575 0x7bc3f683631d5e 0x9a41818b9a93d3 0x6542478a2d06fa)) (q (w 0x8d465787ad050e 0xb5c0f7884513d2 0xc0c1218b9a93d3 0x28b4056837d04d2) (w 0x1cc1438195091e 0x3ba4376424388b2 0x130a181c36b0a36 0xaec18186790af6))) (q (q (w 0x21244f481ef0a36 0xaea181c1111082 0xc0c71088191bf2 0x211442482430f5a) (w 0xc0e42082d703de 0x123e2a789bd07ad 0x123c1c9814119f5 0xd6c5e981750526)) (q (w 0x12c425853f1082 0x123e32186ec8283 0xea41e0884d0282 0x36a42d786cd0cde) (w 0x7bc1818acd0c22 0x38847a087a28283 0x85475782028607 0xc0c0e78caf00ee))))) (q (q (q (q (w 0x1eb469285ab0fda 0x36646858607191a 0x15ac0f781410a8e 0x34cc562414186d6) (w 0x80e025884b1e1e 0x1eb474281c90429 0xd9c64682b11d5e 0x366461b860700ae)) (q (w 0x342c2d58ae50d16 0x1fb42a38543159e 0x7bc10181410ad6 0x8542218aaa8607) (w 0x181c02b805f0c62 0x19dc4698c3710ce 0x8a2366c29103de 0xbbc10a8e230372))) (q (q (w 0x30dc433806300ae 0x1eb43668291107a 0x21042eb88450486 0x335442682d70606) (w 0x80c0a0804b1096 0x26643d1486783de 0x15440dc821500ea 0xa4436688670a7e)) (q (w 0x335442685d7195e 0x1eb40f782030282 0xb5c18188410486 0x1546422804b1096) (w 0x3a4c28f844717b5 0xd9427a88b316e2 0x21145fe857d0732 0x175c025884b1072)))) (q (q (q (w 0x15f642688411092 0x15f432f853f1b55 0xd8c75782ef01ea 0x33543f685510afe) (w 0x7bc1018141107a 0x2124181804b1096 0x8c428f8d1c8aa3 0x17041c3860716e2)) (q (w 0xce427a85c30752 0x29d425584ad09a2 0x196432f854b1366 0x2744ba423186c6) (w 0x26842bd806304f6 0x14fc118409d870e 0x3d4114809d0afa 0x213441e883905de))) (q (q (w 0x7bc101814119aa 0x210442482430f5a 0x12c42582d70606 0xd8c2a88211108a) (w 0x187c13d409d8fda 0xac436a8233012a 0xd8c04e86730cee 0x7bc10181410fda)) (q (w 0x210442482430f5a 0x84442282d70606 0x2244f240958aa2 0x133c1b08ad702ea) (w 0xa0410f89270e9e 0x18cc2218447089e 0x2114303861d0c62 0x1c0a04ec2351072))))))) (q (q (q (q (q (q (w 0x27437686e70a1e 0x15441088213012a 0x211412187ad1aa2 0x212418188410bae) (w 0x12c4258cd5109a 0xb5c0f782030282 0x10bc21d80b682eb 0x18c55d8975010a)) (q (w 0x1a7c774895914ea 0x84c04a809d02ea 0x1eb46a885510422 0x21042eb88450486) (w 0x335442688490606 0x80c0a0804b1096 0x2561b582d703de 0x1844337836b091d))) (q (q (w 0x313a04ac095159a 0x50622a809d89da 0x5d611989a112d9 0xf5a04ac0951039) (w 0x102c29542038a42 0x8a62768339043f 0x253401f811b1079 0x8c6025884b0a4e)) (q (w 0x11bc0ce8e770305 0x21343608abb103a 0x32c47e8b3709aa 0x20e4422836b0222) (w 0x2604424823109ea 0x111422689c70f5a 0x210c41e803f0a56 0x90e41f8199012a)))) (q (q (q (w 0x13a41ef843d1a4d 0x2134181c98108aa 0x1f41d7811b16b6 0x6642ce82310486) (w 0x212c41c8845107e 0x46e04a88430096 0x1c40378f2b14dd 0x20e442283df17fe)) (q (w 0x8c6025884b0b3a 0x1cc42488c50f59 0x378c21183df0462 0x147c41c884516b6) (w 0x335442684d10236 0xfc41e83af1a8a 0x210c025884b0b3a 0x2c3c54d403f812a))) (q (q (w 0x30c43d1881d021a 0x20f41d789110d82 0x1f3468c836b08de 0x1fb40ca818b0f5a) (w 0x254421859d0236 0x13d40c3804b1096 0x1a1c47d4231807e 0x19645f28ae28487)) (q (w 0xdfc36086c50502 0x249c3a28dcc86c3 0x113c6a943878502 0x2f941c386370c66) (w 0xe1e32c86a10d6e 0x20f2247c8451735 0x123c65f88d71a32 0x8c459f8b4105ae))))) (q (q (q (q (w 0x46c27a8243109a 0x254421859d0fda 0x123e01f804b1096 0xea446b87651079) (w 0x2e4c3ab8aae89ab 0x176c247837d0502 0x21141b083870d7a 0x2cfc5a0851f1072)) (q (w 0x1fb4121884d0462 0x12c42588430b3a 0x46c27a84d5007e 0x98c2bb4361812a) (w 0x2d242c1426384be 0x2f6a1c3c59d0a82 0x179453788b3084a 0x1d143cd83870f1e))) (q (q (w 0x2abc3ab8b41167e 0x1d143c383e70b3a 0x2d0428f8839108a 0xe1e025884b167e) (w 0x98e65f826306f9 0x12c425859d070e 0x90c426823106c2 0x135401f88430fda)) (q (w 0xfe04a811b09ea 0x2d72118cd190235 0x197c07a8e23198e 0x16741d788cd14fe) (w 0x12c42580951086 0xd8666385708487 0x8c441e803f0485 0x20f201fc11b0a1e)))) (q (q (q (w 0x11fc04a88431ede 0x140c55d411b807e 0x1cc2ea87ad0d7e 0x101c0e783a50ace) (w 0x211c54c86591082 0x3bfc33a866b05ae 0x1d54384873111ae 0x2d6c41c80230e0a)) (q (w 0x210c23b8a8901fa 0x212c66a884d012a 0xfc23f883d0096 0xaea118c04b05fe) (w 0x46e01f811b0cf2 0x73c1d282090ac9 0x28743d188410462 0x207408d81dd03da))) (q (q (w 0x19d433580951086 0xfc23f883d0906 0x2561af870e807f 0x1c4c23d8a890611) (w 0x13dc11441018202 0x8260c982288237 0xbea118cc130465 0x2a5a01fc04b007e)) (q (w 0x36b4730404b84b2 0x90e2a186670d62 0x10ac255844f17b5 0x196c35087f70c6e) (w 0xbee4d385dd050a 0x113c2ed8e970d7d 0xe1e1fe8e908613 0x23021f3c6c90651)))))) (q (q (q (q (q (w 0x10ec34a442b8552 0x13562858e10891f 0x2dd22a5c5a31111 0x3dc3fc455181d2) (w 0x150c2d382ea8afb 0x170630888d085d7 0x28b4056832500f5 0x654039812701ae)) (q (w 0xc4c06a407b850e 0x2dbc11987830902 0x5ec04d80990126 0xc5c11940ad900a) (w 0x5e404c8b6f12c6 0x21c04288050136 0x194c28e8b6e81ab 0x354189c18102f3))) (q (q (w 0x21403f8157015a 0x36e40438151033a 0x1102056c085100a 0x2c422040af815e) (w 0x18c030862104f6 0x28943c1801b02e6 0x1fc056819d0132 0x2ba058c133010e)) (q (w 0x10bc05d40af80b2 0x9dc13680af00ce 0x6c058818304e2 0x28940ae87830266) (w 0x2b403f8087033a 0x21c0bc40678132 0x14740c0406780ce 0x19c54140af9b72)))) (q (q (q (w 0x6740568085100a 0x21c0ce831280cf 0x39c3c18093029a 0x20146dc807f00ce) (w 0xa045c74067810a 0x39c0ad40ad924e 0x2c60978067033a 0x2be2004c00910fd)) (q (w 0x39b457640d58a2e 0x3b40738aec829b 0x55e43c885282a3 0x1bb20aec32d164d) (w 0x99474041739f2e 0x5e615088e705c6 0x112a136c07d1191 0x2bb2138c3f11a4e))) (q (q (w 0x2d5a085c1130216 0x90416241138d16 0xc4e03e888a84ef 0x222218bc07d110d) (w 0x33e401f444b80fa 0x12442f481b905a2 0xbdc40f466b81ae 0x120464988128d2b)) (q (w 0x3bcc1ac86d71b46 0x7242f485610832 0x16a42a1867f044a 0xe7c3014225994a) (w 0x150c33f85e90ac2 0x54c3d746b18b52 0x25d45168ae700be 0x180c20a84970c6a))))) (q (q (q (q (w 0xccc42f87f10aba 0x13820a9c03f10c6 0x54c16684811406 0x804106820b14c2) (w 0x3aac1ac86db0d62 0x19fc4838ef30afe 0x32943f885a90a86 0x19ea0a9c22505ee)) (q (w 0x6e412184811806 0x18ec3098561059a 0x218c42a8333183a 0xfc0a986fb0e02) (w 0x16a42a1867f05ee 0x1ac20a9cca50fe2 0x54c40f41d783ae 0x89634a82e682a7))) (q (q (w 0x90e0a984c710a6 0x21522aeca2d0f5d 0x18c0c146138996 0x1ac634c81528d2b) (w 0x35da309c61302a5 0x6745d446b781c2 0x13b414387cf0f5e 0x66442f86c506fe)) (q (w 0x1754431803f0666 0xc6449846cd900e 0x10e400d8eab06ce 0x7241008a611c3e) (w 0x1b343868561073e 0x131c35882f70cd6 0x218c0a987f10cfe 0x150c3098c1d0486)))) (q (q (q (w 0x201a0a9c81f0b52 0x150c6fa42018a86 0x36c2b442438b52 0x151c41083198582) (w 0xbbc14f85698666 0x11c0fc8c2900c6 0x75c525823515da 0xfc17a867f0486)) (q (w 0x307436b86dd019a 0x80465285a90a86 0x7a121c2f5106a 0x292c3568ef30a5e) (w 0x14be06685430cfe 0xd9c14f85691069 0x30a41df825307ee 0x8d42978aed008e))) (q (q (w 0xfc33f82f503ae 0x16a42a18c1d019a 0x1ba20ebc2430402 0x6644d142538d32) (w 0x15a66f388350a5f 0x15a2309c4c70485 0x33401f85e9039e 0x73c41881d70746)) (q (w 0x75c10083a30bd2 0x2dc0b782528ad3 0xd8c14c8569017a 0x25d42c581f51342) (w 0x17ec0e780350c26 0xe8c2ec8c210bd2 0x150c33f83f3083a 0x80418e851f0b52))))))))) (q (q (q (q (q (q (q (q (w 0xd60eb800f0486 0x256a0b7c43308d9 0x16a42a18035074a 0xd60eb82010cfe) (w 0x20920ebced302e9 0x33401a82e705ea 0x54c01a85a91966 0x329437b8826806b)) (q (w 0x80426588268403 0x90e11188a28403 0x290201ac0350401 0xbd401a4201833e) (w 0x2894244403582a6 0x300442b41539e42 0xf4a129c03f006a 0x48414cc0e101b6))) (q (q (w 0xf4e57e83f10747 0x13a426388530332 0xbdc01f825309c6 0x2154431885b000a) (w 0x6f2129c2f510be 0x22f20dec5a101c2 0x214c0de841d9272 0x216c0028199098e)) (q (w 0x215c17b803f0bae 0x218c42a885f006a 0xb9a129c2f504a6 0x131c42942e785ee) (w 0xbd412982e70ad3 0x2f7431a42538996 0x34c402f8baa8c27 0x28b4303858d0f5e)))) (q (q (q (w 0xd5c1f9841303e2 0x311c1d3841b0912 0x1f3c62b8455092a 0xd5a335c8570936) (w 0x19ac33a8c1d0c0e 0xc7443183330c26 0x1a0417b803f0332 0xd442b85b104a6)) (q (w 0xbd442a885f08aa 0x11540cc861286af 0xd5c173885310aa 0xb9e17a885f063a) (w 0xb9a1abce651e2d 0x94e2d88253130a 0x207a0b7c41702dd 0x184e17982e784a6))) (q (q (w 0xfa335c3370e89 0x346441246b185e6 0x20b4529828106ae 0x1f2c19e80df1042) (w 0x94c17380351052 0xcf6309803f0186 0x51441282f30359 0xb9c01a833d0446)) (q (w 0x6b6129883104a6 0x31240a6c10b0299 0x94c418433d9292 0x1b364788bb28c27) (w 0x1b3407c80db023d 0x6f422a85a10332 0x47e60084e30bae 0x46421e8afd0ec5))))) (q (q (q (q (w 0x107409046cd81b6 0x1b342eb81bd0332 0x300461a84e3023e 0x20940cc816d106a) (w 0xd441688211052 0xbcc01f861304a6 0x1464261411f85ce 0x131c19e441d8776)) (q (w 0x3d043bc433d88fe 0x238c1bc8c4906b6 0xcc46c384bf1cda 0xbcc01f82530f96) (w 0xcf40cc847f098e 0x1f2a19ec2e7023e 0x53407384bf8936 0x11fc26381af1892))) (q (q (w 0x94c01a8829106a 0xb9c19e811f0c26 0x47e2eb8960806b 0x94c0d68035104d) (w 0x215417a8826806b 0xd42d68a46835b 0x201c3088a8e84a7 0x94e12981ac85cf)) (q (w 0x244a19ec9d502c1 0x94c01a85ad19ea 0x184e40f82f7007e 0x15a4309822510c5) (w 0xd4309886313fe 0x16b41b58912844b 0xd61128253006a 0x8a2112c2f7007d)))) (q (q (q (w 0xabc5384229981e 0x15a6034812484a7 0x1efa309c4f71381 0x131c24a46cd86be) (w 0x313236ac68108fe 0x79400a46d781ea 0xd7c1d882e28dbb 0x3fc16b80051a5e)) (q (w 0x38406d82a10332 0x57a1d8c0350ad6 0x59e047816102ce 0x3152384c09b1619) (w 0xec601a80ff0762 0x22f43a2835f1315 0x2e740cc82d7000a 0xec4112470d8332))) (q (q (w 0x40e12f81028763 0x14f2260c51b0981 0x26244e947319d9a 0x4a40a3474f8bae) (w 0x51e1e285e88253 0x33a21e2c515176d 0x134455f478783ee 0x1bbc64547a38a52)) (q (w 0x1efe0a288248f5b 0x60604c836d0301 0x5663b489d502b1 0x396072812f0302) (w 0x1ab40998ce702b1 0x60600a8ef082b3 0x20d23e6c9f30719 0x3e4441847ed9b96)))))) (q (q (q (q (q (w 0x161a40ec82d100b 0x125c33a84811e6a 0x2b8460e48398932 0x25d421b8439104e) (w 0x2054338867508fe 0x20f623982f7166a 0x5430e851d0dc9 0x125c0fd83a10d2e)) (q (w 0x3c433886750902 0xbdc01a82d7102a 0x16b40fd483f907a 0x20f441f839115da) (w 0x11cc17b803505ae 0x20a425f883083f7 0x20f641384bf906a 0x126416780ef08ea))) (q (q (w 0x1a0c2d485ad05ee 0xd241a18786907f 0x1ba23c3c01913aa 0xb542ad816702d2) (w 0x125c1d3841b0f0e 0x12fa2adc00f01de 0x29542ad87878f7e 0x20fc338867908fe)) (q (w 0x16b40fd82f70d06 0x20f22adc6970b52 0xe9c20c86970d96 0x19d424c863901de) (w 0x16b42d4855b0cde 0x7ec00782f70d06 0x1efe02b8df28ab7 0x1a0c34e86f5097d)))) (q (q (q (w 0x12fe17b8825028a 0x2bf46198d571521 0x20b441a87ab173a 0x20f607f82d7000a) (w 0x7641248235016e 0x7660b082d5030e 0x10140fb805d13aa 0xe9c20d858b00ae)) (q (w 0x125c41c86790cea 0x51425f80ef0932 0xbdc01a8a55104a 0x156c0fd800f0032) (w 0x7de0fd8e270d06 0x1a7424c82cb19b5 0x21d241cc5430d06 0x17a241fc679091a))) (q (q (w 0xd9a2f4c49705a2 0x20e433c85e9073e 0x156c0fb85431702 0x17a20fbc1fb0d06) (w 0x187c4ea43679e62 0x642c484bf03b2 0x19d4032805900be 0x6c20d8413080a)) (q (w 0x1a0c0078679091a 0xd9c4138825028a 0x7ec1e083bf0902 0x156e01a82f703ee) (w 0x1e1c0ec8b450dcd 0x156c2d6857b0d2e 0x106c4138825028a 0x1a0c01a848d0826))))) (q (q (q (q (w 0x17c007801905ee 0x19e433883c100b2 0x12041b3801b080a 0x7660fd81f7077e) (w 0xbdc2d68787104d 0xefc24083670782 0x125c07781fb03ee 0x12fc413448d83b2)) (q (w 0x76424b80ef091a 0xefc17b848106ce 0x7660fd81f70782 0x209c25f85ad0f0d) (w 0x7ec0fb83c105ee 0x1a0c0ec849901de 0x16a441c858886cf 0x1940ec83670a86))) (q (q (w 0x394a0ecc1fb03ee 0x7de34181d90b52 0xfcc53c8c4719b9 0x7ee0fb81d90d06) (w 0x105414d825b1579 0xb3c30f8467082e 0x125c46c801b05a2 0x14cc4df84951c0e)) (q (w 0x1bdc0fb831d05ee 0x335c2398aed03f6 0x76214dc68303b2 0x2ed20ecc29b0a1e) (w 0x3c4240849703ca 0x7dc0fd81d9102a 0x6c5fa41d9807e 0x7de46c849883cb)))) (q (q (q (w 0x51a0f2c01f03c9 0x4920a3c5a90a86 0x7ee2c386750af2 0x198c1548dd10e39) (w 0x295214dc2d7000a 0xb460ec803f0996 0x349a17bc4e7124d 0x14a445e84e90202)) (q (w 0x20d416b80050a56 0x1154038806f105a 0x2d441b3c0ff024a 0xb4401a8831007e) (w 0xb440ec869b1226 0x2d4220bc1d90d32 0x66420b448d8d32 0x76220bc22505a2))) (q (q (w 0x105e1128417140a 0x20940cc83671061 0x76401f84c7091a 0xd9e01a822505a2) (w 0xd6c63e851b1049 0x13d401a8225082e 0xd9e1b382d1176e 0x29da0c0c01b0301)) (q (w 0xb5c002856b18fe 0xd407f82d10332 0xb5c00287630e66 0x3e647c1882d006a) (w 0xd407f87cb15fa 0x209416883670332 0x76611281d9098e 0x1f52168c25f0c4d))))))) (q (q (q (q (q (q (w 0xd415089291902 0x14b40ec82b902da 0x76415c816d0ffa 0x3b7401a416d8dde) (w 0x28821b3c1d90572 0x131c0b64417887a 0x1a742d882f882db 0x76415c803505ae)) (q (w 0x5b6377816d0cfa 0x7620d4c1a90c69 0x1b0a246c03511de 0x131c62444bf89d2) (w 0x15ac4f384c108fe 0x146c31a44c1898e 0x156e0ee8b768a5b 0x132c41285b11ca5))) (q (q (w 0x51a2bcc4c10d02 0xa843298b971a96 0x3bcc199848d0faa 0x7640b688950cfe) (w 0x3c2a0a3c4c1006a 0x14746dc82f901a2 0x2edc48986f5078a 0xd416b88070c22)) (q (w 0x221c3fe81d90572 0xf162d684c10af2 0x123601a89ad03b1 0x9a4307842d0a51) (w 0x1456f879308aa 0x18c42eb81bd05ae 0x175c2b5848d12aa 0x22242d0816d112a)))) (q (q (q (w 0xf144488455028e 0x7642608579110e 0x36c6c9448d806a 0xb5c00286271a02) (w 0x30f443c45ad9a2e 0xb5c00285ad065a 0x123431b8cf11a2e 0x168422a888d0ad6)) (q (w 0x5b444a85d7037a 0x224401a81471112 0x15e444381d9078a 0x15e444381990982) (w 0x136c66141478982 0x14092812100de 0x6f607f82a105ae 0x6f21e2c0db0241))) (q (q (w 0x76401a81470ad6 0x12361d58d1c837b 0x2542260c1990379 0x130441488970b62) (w 0x16b62d489508af3 0x290407387bf0f41 0xb340f281ab0bf6 0x1f5c3db8a230ca6)) (q (w 0x3bcc1b385ad0bb2 0x150c2d4818b032a 0xae426085790cfe 0x61c312816d03b2) (w 0x1dc0224579837a 0x2c3c09787a10742 0x21e406b8a4102b6 0xd6430e81e5010e))))) (q (q (q (q (w 0x1f5c0dc87b70ca6 0xae40c58c9f032a 0x5b401a81d90542 0xccc0de81870c4a) (w 0xec40a341bd83b2 0x16a64c48a9286b3 0xd9c1ac89510379 0x21e4568854e837b)) (q (w 0x14fc2d085d70666 0xd40de86690cea 0xd9a0dec57903b2 0x6f60de83598b62) (w 0x90c0a383b11069 0x1afa0b6c16d037a 0xb9a0dec33b1c1e 0xd40ec86f51ad6))) (q (q (w 0x254444f4035828e 0x5b41ac84c1006a 0x51e6f68bde806b 0x217a0b6c6fd08e1) (w 0x62c6e741d98aba 0x215c4bc8c9085cf 0x2521acc85f10b2 0x10424c409586ba)) (q (w 0x3a52020c6a90d0e 0x4921b3c7ab13da 0x104c32b43b193da 0x13062888db288e3) (w 0x153e3e5897b1069 0xe1e01a8501070d 0x157641483931981 0x174a2bcc0d71945)))) (q (q (q (w 0x360408045a1967a 0xfc407f8a8d024a 0x24e41d141019a4e 0x16b628e8f248747) (w 0x16c603880e10245 0x17ca2e9c66719a1 0x176673c853d08be 0x3bea2f4c0dd15bd)) (q (w 0xbf22f9cc1105d2 0xcc03c46978d22 0x1646c540338176 0x123c0428a2f0166) (w 0x3c8451287788d37 0x1d443a585ce8d3b 0x20d401f84e307e2 0xcc04c896913aa))) (q (q (w 0x25342948443088a 0x29c3f4882d1042 0x98413e8325033a 0x199c521883a8b9f) (w 0x25a44188b71050a 0x2cc05e809908d2 0xfc3298db3010e 0x1a4038806f0ff6)) (q (w 0x14841eb83df0726 0xd6c13085cf09ea 0xc941bf898f04fa 0x20b4410819d0d3a) (w 0xd9c0cc851f0fd2 0xeec01a83a91a8a 0x22a22e7c47f0782 0x35c5ec803f0662)))))) (q (q (q (q (q (w 0xf5c18d89c48d3b 0x2d5c24c83930966 0x6643f488210d3a 0x11fc1e084a10752) (w 0x1f2c27688350d0e 0x202c0c145cf8b9e 0x24c02c80630176 0x10bc21d80328d3b)) (q (w 0xd6c13e869d12ea 0xce0cc89911346 0x11dc1c982030951 0x1a3c0778b03092e) (w 0x1f2c0ce8033007e 0x20942668cbd09da 0x20cc1b3851f0b9e 0x38a101c3a9006a))) (q (q (w 0x10f41ee8127005e 0x38e5a38d270e36 0x32541d08e7d1e65 0x1de403f8d2b0877) (w 0xeec1e08aef08fe 0x1a3c07780e3104a 0x1134293882d1042 0x4fc0cc82030a56)) (q (w 0xfc1d48367033a 0x1fc21d8b5681c7 0x2a9c118443b833a 0x1de403c81371d6e) (w 0x102a03cc19d0fd2 0x1a1c1928835181e 0xf0403c843b1e42 0x67422188210776)))) (q (q (q (w 0x20940198cbc80f3 0x8c60768c8e8067 0x38c01983c100f2 0x149c1d48367033a) (w 0x14ac22289811062 0xd441981990406 0x1e6198894e8067 0x20841148edb1069)) (q (w 0x1fb2071c1990fd2 0x260441887e91db6 0xfc07182030066 0x149c41084a100f2) (w 0xcc3e589811062 0x664101852b088a 0x209408d8cbc81c7 0x208401987cb01c6))) (q (q (w 0x80c29584450a4e 0xce01a88330332 0x395418d8beb0981 0x88454d40e38fd2) (w 0x3bc25a8bef05fa 0x1fa417f847f160a 0x20d41d483670d22 0x46e27a8cbd104a)) (q (w 0x1b2418d83291009 0x1fa4416882101ee 0xdac29842038332 0x4840328203103e) (w 0x12d406b8bd904c6 0x1fa4037863916ae 0xea4019882b0d22 0x1e401f868909ea))))) (q (q (q (q (w 0x11fc41a88210f96 0x32f441281990236 0x20941c98b2b0726 0x1f2c03c803f0d12) (w 0x46c41a8821197a 0x3b6c4e242038332 0x1e401f820307ae 0x1fa4410811b0f96)) (q (w 0x209441a83a90332 0x38c41a4079997a 0x25344188cbd104a 0xe7203cc19900f2) (w 0x1cf4389875516aa 0x46e29384e307e2 0x22cc3c78b551241 0x2abc49387450e16))) (q (q (w 0x46c2908b41167e 0x1154222802f0182 0xf7c09381250bce 0x3060cc826307ba) (w 0x22cc3c7800b0bc9 0x1d1421e8b0709a6 0x11142268743124e 0x14ac5a08b3f155e)) (q (w 0x46403781991302 0xd6c4c8803e8017 0x133425a81830ff6 0x1f2c1c98497033a) (w 0x2c29084ed07ae 0x1a44247851f01ae 0x3040cc826306ce 0xea4019882b00f2)))) (q (q (q (w 0x2e27a8821105a 0x36e41be827d0d35 0x1f2c0ce818306b6 0xcc24787e909da) (w 0x13d403c83a906ce 0x664005812101ea 0x1e3c54c85e48237 0x1d143998adf1166)) (q (w 0x2abc222844d124e 0x26042958b41167e 0x98c00581210236 0x30403780710332) (w 0xea4019882b00f2 0x2e6a005c821105a 0x358418083371b42 0x2ec13e8aa706fe))) (q (q (w 0x11143e58761033a 0x2f2c41884e30886 0x2534293852919fa 0x98c06080690016) (w 0x20b4410836700f2 0x20ac0cc83a90fd2 0x13c2005c033091e 0x196c23c89d70612)) (q (w 0xeac60784fa8067 0xdc401984ad0956 0x31fc21e81250316 0x1cfc3b6876f0e66) (w 0x95c28f82fb1b42 0x20842b58035099a 0x209407f8831105a 0x209a019c35f06ba)))))))) (q (q (q (q (q (q (w 0x11e45a4880912e6 0xebc54484af0cbe 0x2084019882b1eea 0x209407f8831105a) (w 0xccc6e08a4e8067 0x306628803e80f3 0xccc08dc0ef007d 0x1baa101c6b30fda)) (q (w 0xbf6287836b0c7e 0xbba17fc51b1775 0xd6c160829f1a82 0x207c0888c2506f2) (w 0xccc1f9803510f2 0x11fc24c80d7106a 0xc260cc84c70d02 0x126427a80ef1471))) (q (q (w 0xd41f9847f1a76 0x131c01f81990d06 0x207a184c8350612 0x3bc3e582f30af2) (w 0x27921b3c03f104a 0x3fc09280690fe6 0x1f2c0cc803f0fd2 0x20c43d58087142a)) (q (w 0x1f2c22184551722 0x66401f8bcb0a52 0x3fc50a439d904a 0x23c505883c8817) (w 0x36dc5de8769046a 0x209420287e90dea 0x1c32047c1990612 0x23c418881d066e)))) (q (q (q (w 0x208427c876109ea 0x207c1ce8c33105a 0x10141b3819905e6 0xc24412803f106a) (w 0x1bd411a8ab4811f 0x2a5440e835b1b42 0x207c04787cb0fda 0x13d427c876105e6)) (q (w 0x20840cc8c33073a 0xfc41287e9105a 0x23e41a84050612 0xe7c1ef85971051) (w 0x1b0421e849d0a42 0x12bc3fb876308ee 0x20b44108afd1512 0xe765ad83af080a))) (q (q (w 0xfc43b184171271 0x105e202882d1042 0x105c46784450949 0x6641998681073a) (w 0x30cc01a882b16b6 0x208421e439d8332 0x21c0ce8df2882f 0x14a422180ab0f56)) (q (w 0x20b441084171a4e 0x2ae03480f9080a 0x66451887cb06fe 0x1de409081270666) (w 0xe7406b80ed01ce 0xccc0cc8a310f96 0xccc2768a32873b 0x20d41ce808e882f))))) (q (q (q (q (w 0x28ca047c309104a 0x309c17c43098666 0x146c3f38cad0222 0x1f2c518836685f3) (w 0x60a1cec2030ca6 0x207a0a4c1850292 0x5241ad836b1a5e 0x3b407387790142)) (q (w 0xd9c28e8a310f96 0x80c412839d1b66 0x66406b812101ea 0x28641a808f05f2) (w 0xbe664389311b65 0x6ba1b3c5191b65 0xabc01f439d8142 0xebc20584ae855f))) (q (q (w 0x13d401f80351056 0x130647a83f0894b 0x2fdc6a780e10e26 0x149c27483d301f2) (w 0x1d8a269c1991866 0x3e4269843d11ea 0x30cc29384e907a6 0x13d441688210332)) (q (w 0x9847048aa087a7 0x149a269c37906fe 0xf4c252457989c6 0xf4e1ce8825106a) (w 0xa646a780710745 0x13a441084e307e2 0x194c6d98421105a 0xa6641284ed0f96)))) (q (q (q (w 0x20841d1cb5b0879 0x2f8a252c0351056 0x3dd437a861708c6 0x1fa425283df0b22) (w 0x129601a882b075e 0x1eac564883d1429 0x12941ce8825106a 0x194c6d98a7f0a42)) (q (w 0xfc2058afd0ec6 0x20ac41688210532 0xe74412808f006a 0x13b43e584e909c6) (w 0x1c3214cc199106a 0x194c6d9440b95ee 0xbcc205881e894b 0x1bd4643440b905a))) (q (q (w 0x1f4c57b88310a43 0x4841ad80e101b6 0x208407f82a11a5e 0x129401a882b105a) (w 0x20d41ce8825011e 0x14844e145cf8332 0x12942e7881f06d6 0xfa2e7c299011e)) (q (w 0x20d40cc85cf0816 0x2e1a205c39d104a 0x1eac1248251033a 0x207c3398a9105aa) (w 0x1b945de835b1b72 0x185c37a852105e6 0x20c43f4882d1042 0x1a042e7803f0816)))))) (w 0x20941e9808f094a 0x28641a80a1073a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(4,16644776003),(5,896308692944486497),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,270233571774644229),(20,30240126607365),(25,72543556027668428050915383),(26,2040039),(31,1474612),(32,626464763342037828284525592710),(33,9445872513350387933352),(37,130302598029444),(40,468430992672219143),(43,1044962122310688903),(45,1085497268072390820),(51,1026907036435193956),(53,18611342091828325623268568281328533508),(60,68726724927524),(61,720662259626016785),(62,16979533911),(65,1062963875027230853),(71,1135044009053716577),(72,108313439338637),(74,1751958533391704108),(78,68725986951197),(80,1135044006570598497),(84,77380587638373577205080233),(85,34064875225555859884872869518288019465),(86,18112881625602677411431079099358388268),(87,7637726754722842624142),(88,1026907036569444452),(96,123709487816756),(97,16711950493),(98,5755942663878540451868),(101,999917328870719671),(102,127008962437301),(103,9224444012877531635902),(104,77380144857964063606808745),(105,9298244508218461790415),(106,1117015317564457080),(113,139104395911336),(114,67102061439637713155416209),(128,17614238573117501033254939201622171680),(129,17614340000019892293831591029203410983),(130,25994340335139282386731012),(133,1080982120351064196),(137,125908511391892),(141,10537312308),(143,4612194982366663901220),(148,5718905027003175641100),(149,459414994439020564),(154,9224371949235441213587),(155,118210050556051),(160,68727060832285),(162,139103523110999),(163,9445858997602965242055),(164,8191210138977971642510),(166,594281042293027106009832898692),(167,999917328870793351),(168,131951932645510),(169,6936696433976565350513),(171,7896026165962896482324),(172,4685786330016345651700611532619921),(174,68725651234869),(179,7564025361115448058004),(180,1004406081533935756),(182,9335174021314206458072),(183,1080995317242536077),(184,37480722248663321169739820),(185,8781690632658748948646),(186,73752813870670235114504354),(188,17614360195764928077464281604348329988),(192,981900731069595794),(196,1946337297),(199,68727060275217),(200,68725986533393),(205,62128917037073),(211,32040223829836485148057604),(212,9187446911695267307552),(213,138554573168781),(214,136904230830134),(215,16711868564),(219,34088551882759),(222,563017027187785773),(223,1315079681447600132),(224,1315106069726666756),(225,1315106070263537668),(235,4949482417293151709350253110329506),(236,1080963975791214646),(237,1026919682631049348),(241,1324087980348203014),(242,131956026753228),(251,9445831974905152471188),(253,589329584920774338725992988680),(254,1035923583082487942),(255,1035927981531652230),(256,76170628481297308768698508),(257,92368976977981),(258,1040433780048076967),(260,4612122917074501124125),(263,53330475188253),(268,139103724904610),(269,7181353014),(270,297270014690721814),(271,309514329667076999896671682592),(273,138555177050236),(274,16711491636),(275,633898146676441616215547707565),(276,309514329777703414545927897117),(278,71939646596769812619755668),(280,92369514045574),(281,102266259734690),(284,262463237892195274617109348374),(289,138555176222816),(290,7315234848),(295,604183958513249633633201004692),(297,1098981675319459987),(298,1080963426908545158),(299,136355549347945),(305,468430990793367584),(309,75868876875959185482023074),(310,1080932088410931287),(312,67798659881706363680014104443079622673),(314,77380107892408975294390422),(315,490925348289355796),(316,131957436235919),(321,14905446627756126642193),(327,32038969464750270773895174),(332,1135044006570106973),(333,26296165952681512649531396),(334,131956429430928),(343,12013690932),(346,1013423728363749521),(347,837769598330101906),(349,100617260679318),(350,37782916828106975730901013),(358,8707908163813708087502),(360,32040297616814429253722118),(361,1463717712080592900),(364,9445818460806795878576),(365,1153060609606951141),(371,10470162465),(372,1085494519158989007),(373,1085494519158710445),(374,619041958920279965994392551591),(379,20771337599837721755952508793843449885),(380,1153054009449758888),(381,2535581006945708873883935742205974),(382,9445818461357692616887),(383,1153054010187808930),(385,20771479608899247131786730091139579922),(386,33539064520742),(387,54981420294173),(388,68725651185684),(389,495453140528324615),(391,1139547611030364308),(392,105016045478050),(393,1139537163924217958),(394,1153060607929049209),(395,1139533865389334624),(396,30225580730828577084637190),(397,139104395968674),(398,1966243),(399,100067639189659),(400,16980385901),(404,1819512527667970077),(414,54710313534170732180963468),(415,563012082002665501),(416,307041168527758110209454997532),(418,4868350302393597628638938247872644),(423,6509740040),(426,138551150149788),(427,262473816915476627055050080276),(428,72544035706072435863879734),(432,549702808171324465044328824902),(433,105015642783906),(434,34156065568772145859969028),(435,1004422578101125288),(445,3837386693622570016800),(448,80273342496835),(449,51682885427238),(450,1026906485068472348),(451,1153058409912475867),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(459,468430992538525751),(461,9003056068993060839629),(465,1787985682753929225),(467,125358017388676),(472,92368640671766),(475,56630687752199),(476,98531291680774055686422596),(481,126458200178887),(482,29139205799955),(483,126457663250566),(484,126458200121478),(485,10939768893),(489,1135044010261676129),(490,69521425955105635693084806),(493,6308945987),(498,120411020517526),(499,262463237855234219829553676294),(500,9039940546092263465166),(502,8191286718314249896071),(503,69521425950599287018021011),(504,15053020595190753755202),(506,923326993851793540),(508,123709488234656),(509,932334193106534532),(511,1002768005627685544232784904196),(512,986377388634980484),(513,119860593524899),(515,11953958589105315053572),(519,18611443550929551276646208151964991506),(523,563003283292266516),(526,1040449725517127830),(529,468430991934496847),(533,10847144912741254455302),(538,7637744768020833730696),(541,73752408024271919598674053),(542,218257487446025),(543,563000534513369133),(548,633897239760711477159113711638),(549,1139536064412590180),(552,4169459613798752854093),(553,563003284902903825),(557,76473782561602588541460497),(558,13540410107939457957927),(567,12282208403),(568,77380144848956864352264368),(569,14496997523),(570,16980582588),(574,262470492332655769768214151186),(578,70126220951344472684806312),(580,80273342496881),(582,2150173130585465969779539087736860),(583,15436669071),(585,75566756056459235562979490),(587,14497120404),(589,563012082607071261),(591,138005085618324),(600,1139543212245655721),(604,134154915709107),(607,4612235513113774497852),(608,1010191112170163814090788061216),(612,1121528813736173783),(617,2150158270771006118242927549612052),(618,1153054010859184288),(619,33249297426088228964261943),(620,73753367367593330296340685),(621,1769950940997263366),(622,72845344589573134576918664),(623,1040455772629557383),(638,30240126795781),(641,8449347462419258081413),(656,136905372590270),(662,16711868578),(663,68725986730032),(664,9150440845105727586454),(669,77379554490087315441574048),(674,15436906723),(677,1026938370905677910),(679,1134999475543515186),(680,1135006621899997308),(681,3837377684773577949189),(682,68007981018574642490704005),(685,1085495069048881191),(686,8412602599105513791591),(689,1062977070777794724),(692,9194176534),(700,563003286044237856),(702,17614360195764928077450771906454282244),(703,9261310487120881983650),(705,906208682895480807262507352134),(706,8560329705974398378119),(719,4612231016111485501508),(720,34155991687203214269472790),(724,972858890956636177),(726,932349587208978577),(728,3556950021),(734,118209782366374),(735,468430990323638319),(736,1085494518890610871),(737,57180980633668),(740,66527634972742),(741,1099002018566652100),(742,563007134804582408),(744,554003234286264358),(745,16845930644),(748,9445818456959041732768),(752,68727664844845),(754,13429734148748914294828),(756,14647012062339306545173),(761,8892299031258617290857),(767,1135039063399366828),(768,1080994217999302828),(769,1135039063399170220),(770,468429890140667909),(774,1648379043718479918),(775,1648378493358686254),(777,53332421566486),(778,8892375605650314879142),(785,1080995317645164718),(787,32040297616812779986280454),(794,136904097587362),(796,118761350267061),(800,1328623470175174702),(801,72846562322414615743881385),(802,56628540227631),(803,108308875436111),(804,3837386691975785865248),(805,468430992672677956),(806,77380144857964065217847501),(809,1794205),(818,2292174748450272631196984434376710),(821,15089999660526044921902),(841,277329702366427932968436203586),(842,8191250689517230866567),(843,12215189625),(850,8560320682276428357652),(853,73752887558566238236180637),(856,16711606324),(859,262470492037476332792856092678),(860,9335137996365948010692),(868,14942159954874275610630),(870,33853833942710259699515408),(872,3006815),(874,16711868612),(875,83019637891101),(876,468430992605569092),(878,981903479848206469),(880,89618587066430),(898,1751936540138848260),(899,47834259308599),(900,62568405198181712555810952),(901,1787965337157812228),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,1085491220153868433),(907,3763527640491904901152),(908,67798659899040244571357978239244173341),(910,19949194611137382822494212),(911,32040297747422117519310892),(912,16376357027),(913,12819128441),(916,3219749),(917,3252517),(919,3350821),(920,77380587588826834210062496),(921,3252519),(922,10883876258658174255110),(924,123706333732880),(925,1769972931565568044),(927,1783483730447679532),(928,14499618272979467206722),(929,1819512527466643500),(930,1842030525603495980),(934,8191322747111268819079),(935,65287455058447876269842492),(937,8560329705974331129990),(939,3252549),(940,3318085),(942,3318087),(943,14794766178158820032578),(944,14942340130748496445506),(945,14610298737421724516418),(946,123709958054086),(947,14497120277),(948,815247201609728157),(949,100616454447133),(953,80273342496875),(956,92368775725188),(960,1013430327178879111),(961,1026900988382969956),(962,1134987379439861884),(964,277331515939669825596911108140),(970,391847256132943900),(971,963850593599782998),(974,819735405523927094),(975,1035908187637710950),(976,1008886589873487968),(977,20605184110272661205574135652058136604),(979,633882727927933085959997407254),(980,3837386691972967055367),(982,1139547611298775202),(985,657604719426961424),(995,6510051376),(996,8892371098751884140706),(998,8560329691126360490116),(1007,468430992672546863),(1013,33853833920188962826453008),(1014,138549740666941),(1015,132506252411087),(1017,8892145892378209919121),(1018,7932915189546505535589),(1019,67625804152854),(1020,17614360195764928077450771906454241284),(1021,118210654806173),(1023,544992186539229222),(1025,544996034964398118),(1028,1013367097675931703),(1030,563009333156831302),(1031,1040435979809603719),(1032,4464575992131244785671),(1033,1126026915805282482),(1036,1040449722765156487),(1041,34088887181333),(1047,508963938873499696),(1051,72845455256526777952116878),(1053,2150098844208105591415719610859524),(1055,73753219784623644351103157),(1063,16980517093),(1064,1117012568181407864),(1070,309517654729616805135188066370),(1077,17181941933),(1078,3689646084756466712582),(1079,76473745037604994591277078),(1081,9445872508401713086612),(1083,16980385975),(1084,32989040254996),(1086,68727060865041),(1088,1116972980930379896),(1090,468430992873742368),(1095,657604719426961428),(1102,123616465476733269268643844),(1108,3173137251242355195924),(1113,68726725271643),(1118,1010196855158174857030407831584),(1120,10847144912743133528070),(1122,16175079569),(1126,56631157776466),(1129,1071984270166614182),(1130,47832447057940),(1133,1787980734951243780),(1134,6509740049),(1135,92368640589844),(1136,51682885394454),(1138,2292174748450272631196984434417670),(1139,34088551882774),(1140,140754468897004),(1141,8389484597),(1142,72544035679071183427600541),(1143,3691421725),(1145,16980582636),(1146,53332153065504),(1147,134702322122872),(1148,495453140528439366),(1150,32040039506532928642973762),(1151,727941992397229680522726588422),(1152,1153060609539768536),(1153,140754200363233),(1154,9445818460257979302050),(1155,139104932921560),(1156,1130525566757953671),(1157,118761685926038),(1158,4464621033075656753200),(1159,963856087936049173),(1160,8191210120283186585670),(1162,1153060609204256956),(1163,1013428677307007121),(1164,8301958157414907936913),(1165,131948576833633),(1166,30240126828564),(1167,626473226744986180251969781808),(1169,2068969206095951766085968437755908),(1170,1139548709736612044),(1171,262470492037476332793191841836),(1173,76473745654672370307825840),(1174,8892344075504449749137),(1175,59848580340445931772117127),(1176,17181663422),(1177,16912310325),(1178,139102718148756),(1179,62126567981073),(1180,1842020080779714564),(1181,9150684062028681330836),(1182,8781695141206178586793),(1183,270245116848013317),(1184,1139532766213980314),(1185,16980385980),(1186,633901471333153050184327495877),(1187,67103316034376716024807432),(1188,139102717714579),(1189,9003029041897000100018),(1190,62128917299232),(1193,108308875313222),(1194,34088551882790),(1195,140754468847838),(1198,1139514621721690274),(1199,32989040255012),(1201,137453853434013),(1202,9335097462319832735908),(1203,468430989786751023),(1204,1139514621251829917),(1205,15053034108739421585474),(1207,544994935452770340),(1208,9003029041897000100023),(1210,117661570228358),(1211,1153058409375637720),(1212,8855464076159572877366),(1214,68723168157716),(1215,62128917282848),(1216,7584096348),(1217,1026920778719633462),(1219,9445818464106941382829),(1220,14496727109),(1222,140754200363223),(1223,6510067772),(1224,68725986803765),(1225,68723637919776),(1226,1139548160047677613),(1227,468430992404308006),(1229,1071983716048068679),(1230,14905478176593018093597),(1231,9445818464106941358256),(1232,138000387637410),(1233,68723033899040),(1234,51682885550135),(1235,68727664943149),(1236,7584096350),(1237,139102718148804),(1238,30240126844950),(1239,8191210155471317213326),(1240,10133700616),(1242,999901932352151702),(1243,139104396026044),(1244,10939580516),(1245,130307430326404),(1247,125358352932996),(1251,6510313489),(1252,563009331076177940),(1253,1085494519158980814),(1254,1126017567943016582),(1255,986391683225854100),(1256,508963939007643716),(1257,4612172464368527114300),(1258,851279847053607069),(1259,68725651431484),(1260,16980517039),(1261,141303955292272),(1262,14698561693),(1263,1260136399559208892119734373530681077569470468),(1264,9194176532),(1265,47832447033364),(1269,76473782494087081736028317),(1270,11275468809),(1271,92368640671764),(1272,9335097462319832473764),(1273,15571148963),(1274,137454927175870),(1275,15973703870),(1276,140754468847806),(1277,2292174755704676234238832385720349),(1278,123709958054038),(1280,7342659925882862485639),(1281,1099002567986733211),(1283,134154915823637),(1284,108307264618504),(1286,139102583545977),(1287,17614380554937998020080439457856634912),(1288,120409678061716),(1291,391851654179504150),(1292,47833453879334),(1293,1044961022799282309),(1294,56631627538470),(1295,137454927200439),(1296,29139205685253),(1297,127008962322565),(1298,103364831715475),(1299,563012079385313297),(1300,68177841807427),(1301,12818284576),(1302,7583793169),(1303,62870636653085369849487502),(1305,563000534983155732),(1306,563012082338103325),(1307,68725986730013),(1310,68726724984891),(1311,15973728443),(1312,76168968238295280820322444),(1313,134154513055765),(1314,9002956971648175480882),(1315,136905372795105),(1316,122105677222650005162295325),(1318,126458401448087),(1319,68727664902197),(1320,1098997070764212372),(1321,8389001245),(1323,495453140528291910),(1324,4058752127208035762198),(1325,508963937195270152),(1326,7674638264415596716168),(1327,1044962122512515238),(1329,6936754982421794029713),(1330,14966947936),(1331,8523409190731657134287),(1332,614085362838499057492575682680),(1333,140754267414718),(1334,59244043621148172366184581),(1335,11953958589105986699334),(1337,1044962122311327951),(1338,563017031214735420),(1339,1787965338097467410),(1341,7932987261437885997188),(1342,17614380564842423958690922368594124804),(1343,56631157776406),(1344,2535581007851001123897026340339718),(1346,495453140528062471),(1347,1080981565830127687),(1348,56630687973398),(1349,4612194982366663966773),(1350,2147663877),(1353,62129386848273),(1354,4161241117),(1356,88859885128368867582066694),(1357,67102135271651103778979985),(1358,138551150108828),(1359,495453140528439334),(1361,1080990369707925609),(1362,57181383213061),(1364,8781650092566125265041),(1366,1130534910794539170),(1367,1783494178089844768),(1368,9445813951707194065046),(1369,1135007172124975158),(1371,8892393620047616409769),(1372,9261364533069014925476),(1374,1153043562075881634),(1375,307041169708493860410606764060),(1376,468412845562855429),(1377,5192923331761572848966106965803218),(1379,1135032458745421929),(1380,8388976657),(1381,3837377684776531107872),(1382,1085494518957400233),(1385,563007134804353069),(1386,6493974569610130817105),(1388,508963939007627272),(1389,31435871780660139377737737),(1390,140754468716734),(1391,1787965339640979460),(1395,98966516703367),(1396,139102919516317),(1397,16980476129),(1398,131951194325124),(1399,118209647976595),(1400,88255422209552704338296836),(1401,47832917008403),(1402,4161200147),(1403,68727060406304),(1406,53332153065494),(1407,32040039520043727525085250),(1408,1000287592003346619396503273478),(1410,1139529467074879645),(1411,1823994134915096582),(1412,137997098688541),(1413,594281345004146879235148103814),(1416,62129588469840),(1418,8302034751047790207121),(1419,139104194666718),(1420,140754468454511),(1421,16912310332),(1422,3557064723),(1423,8412661156899544367261),(1424,1135033558257049705),(1425,30239724142614),(1426,1139543211775533218),(1428,1117010915222388856),(1430,74962403673991226116571284),(1431,131407076188294),(1432,13429788193594314162225),(1433,139104396099806),(1436,9298127387684947132540),(1437,468427692862636064),(1439,68725651120160),(1440,8389361723),(1441,1153060606586691772),(1443,5839044627),(1444,468430992672809039),(1445,8892375605650248040624),(1446,486445941273698372),(1447,20605184100368234123130393486312914948),(1448,140754468380829),(1449,277318517883936931955645480969),(1451,134154848600212),(1452,144297005587189147951293642795418974175264),(1453,6912925715),(1454,495453140528414807),(1455,139104597409980),(1456,4021858637960634998792),(1457,37782953708079925550268453),(1459,19949194611138482535448580),(1460,108312969494662),(1461,57181114761233),(1462,122406174453914507237548038),(1464,76171551124778208997392574),(1465,134154848206917),(1467,1085495069048881318),(1468,60480052568151),(1470,4665486585927598045061330173493350),(1471,508966138500743185),(1473,279806487847933670800211755014),(1474,6308945939),(1475,8892262985418631422092),(1476,1085494518219399313),(1477,139104597450940),(1478,9335079421528614609044),(1479,2271899778577775274351287710793772),(1480,6510329873),(1481,97927603583770076916531249),(1482,139104395632813),(1483,981902380337037398),(1484,68725986926624),(1485,3910993502292410744876),(1486,68723436609568),(1487,130857119236286),(1488,122060220711062),(1489,76473561164678446676459677),(1490,7674638247921580048519),(1491,132506655170695),(1492,76171182140329097063276692),(1494,9335178535360469500129),(1495,68723637919792),(1496,9003042552146193694926),(1498,1026940575633998021),(1500,9445804950009457393862),(1503,132506655138011),(1504,1576312102623821902),(1505,136905372795095),(1506,1010196854899879905402200621122),(1507,9445818455307559731362),(1508,1080987069898653895),(1509,68725987065885),(1510,53332622442513),(1511,68726724976693),(1512,999917328870326343),(1513,105015642783865),(1514,99515802632220),(1515,1135039055815188585),(1516,896315842521899142),(1517,32040076422541273222185026),(1518,122602056712224),(1519,9445858997602965242062),(1520,4612235519711314026566),(1522,62129319985231),(1523,7564011834922329342097),(1524,2535563673064743729522496907083842),(1525,16980517069),(1526,8892267488468502978700),(1527,9334836216703174738065),(1528,6493974569610130817159),(1531,5838733319),(1532,8389115933),(1534,563007134804754509),(1536,563012082607030325),(1539,4169432591651232735311),(1540,508966138500882449),(1541,8486475169637499846790),(1542,8855365009064546492550),(1543,68725852823612),(1544,126455112474729),(1545,62870636653085369849487496),(1547,68723168157732),(1548,4426866719576560047238458454988997993672261636),(1549,131952670613609),(1553,100616589467780),(1557,262471701406067351385574752260),(1558,134155519844500),(1559,62129386864657),(1561,563003285842878496),(1562,563012082338471968),(1564,123709084868675),(1565,5839020087),(1567,3984965149814423953453),(1568,1946337300),(1569,3557007382),(1570,15101255830),(1571,134154915823749),(1572,136903694893189),(1573,619042563678369201485962993826),(1574,53329870954518),(1577,544994935452770372),(1578,6509740052),(1579,134154915389587),(1580,123709756686490),(1581,1153054010657718447),(1582,1153043562142892182),(1583,1153060607324987597),(1584,32038969469258819210313750),(1585,1153058959735447774),(1586,66528037576771),(1587,1153045214162190481),(1588,131956831363177),(1589,67103352950414751847989380),(1590,5839020054),(1591,1139536062198317213),(1592,139103322169477),(1593,1139548161054703841),(1594,1153054010859184318),(1595,1013431976446263441),(1597,4361203391989789400602839052197981),(1598,51682885484599),(1599,1324114371378864147),(1601,8302007728900203085969),(1602,140753462108350),(1604,139105000063164),(1605,1153060609204142242),(1606,62129789796369),(1610,125908510998661),(1611,32989308690452),(1612,2147647505),(1613,972895731106570390),(1614,131956697145449),(1615,68723033915428),(1616,139104932839614),(1617,436896996301971476),(1619,1135039063399170237),(1620,999917878962176135),(1621,1080994217999245484),(1624,72846340682231216505757705),(1627,9335178530957926088861),(1628,1013428677844287623),(1629,9335137996365948010660),(1630,92367299223639),(1631,468430990793498671),(1632,563012082741321796),(1634,1153045214162247888),(1637,2617507847),(1638,131957302001805),(1641,68723637747741),(1645,9482725463602595774642),(1647,616566985794377865346520776836),(1648,8191210153272293859463),(1649,131951059804241),(1650,5071206587893929989214439466221718),(1651,137454457438383),(1653,139104932970718),(1654,1013430327178879126),(1655,9445818456959444689056),(1657,139103322169540),(1658,105011749855285),(1661,15235317908),(1662,53332622811168),(1663,1139547611097530584),(1664,30830043577577798159613956),(1665,9335174029561080299694),(1666,81922005311524),(1667,127558852722851),(1668,1747451633954234372),(1670,9224371956382669381779),(1671,32038674285319895036256262),(1672,508967238012510256),(1673,1008926177124515936),(1674,262470492037476332790507159556),(1675,3691249671),(1676,15101255863),(1678,262472305979671133941301526556),(1679,103915929854108),(1680,55528894382125),(1681,8560329705974398238855),(1683,119687567288493311217205314),(1684,9224444015624163000482),(1685,115461875736709),(1686,1652879341253935148),(1687,47832917008437),(1688,117661570228361),(1689,132506655170726),(1690,1071984270166999175),(1691,508967238012370989),(1692,1040453574143393927),(1694,51133398310982),(1696,126457663250599),(1697,53332622835741),(1698,57180846399558),(1699,55528894341140),(1700,20856405592772658254225414),(1702,47833453936695),(1703,6509723656),(1704,8389492795),(1705,279808000370424893023302664236),(1706,129757943210147),(1709,7181320242),(1710,468422195371114503),(1712,6510067760),(1713,9187564039927511056591),(1714,56630687809591),(1715,508963389252026455),(1716,20856405592772658119983110),(1719,144296838723706290810587421937615167987716),(1720,17614360195764928077464284904494039061),(1721,103907406004244),(1724,68723436593188),(1725,468429893093924934),(1726,139104932995279),(1728,47832446869511),(1729,132506655170758),(1730,633898146381248673390049542278),(1732,1031446924644434117),(1736,9445872508951535927465),(1738,1139537714419056815),(1742,8191075029339883053191),(1744,1819512527802261548),(1746,9298172442926566744188),(1748,1085494517078237350),(1750,9003096601389706879145),(1752,170158797597617918186886011465999340421166),(1753,119860593524904),(1754,9150666055327424430270),(1755,140753663410351),(1756,12819202210),(1757,88859885128367218314625047),(1758,59243416400319521383055493),(1759,68726725247029),(1760,67623992074276),(1761,633901471333126028036807459020),(1762,18112131092258351762118115267283402758),(1763,247607957420766206619247853574),(1764,1819512527668027438),(1769,468430992873914404),(1770,6014296167251048366201),(1771,633892399334489998594207571990),(1773,68723637968928),(1776,6494042131851214160008),(1778,1085469776657326242),(1779,92368641335345),(1780,9334786668309637005398),(1781,118478567708927282362368006),(1783,1153060609204297933),(1784,125908578574484),(1785,7674566190327542120583),(1787,16979878009),(1790,1153045214162247840),(1792,62126098341920),(1796,29140078297108),(1798,468422195505823751),(1801,549700692219197857197966205078),(1803,10773348928149528936452),(1804,100617260679191),(1805,2292174757820628414903070497103876),(1806,1116993323036344440),(1810,1031444175932506318),(1812,136349106503689),(1813,9150598490336890331256),(1814,1117016417612955768),(1815,9335151511562809516192),(1816,136354408792184),(1818,9335137994716478775460),(1819,9445872502350774812829),(1821,9150404781666843664404),(1822,9335178535360469524668),(1823,463924093772226582),(1824,109407246106679),(1825,4169432591651031146543),(1826,2292169807571370293487072987627524),(1827,508966138500735024),(1828,88516524957716),(1829,180241),(1831,16778911919),(1832,32039153918684608174850087),(1834,139104395911375),(1835,136349911810081),(1837,57179973926929),(1841,68726724927508),(1843,119989724974421326877351959),(1844,136349106503713),(1845,75566719199019676841803926),(1847,16644489269),(1848,1135007721545826428),(1849,76171182140333495109787796),(1850,1116971880479072316),(1853,34088954470432),(1854,986376289861664908),(1857,837764099563724943),(1859,1139547057448484960),(1861,7674638256168252833927),(1862,596757225156310956348273868950),(1863,9150598458994835988540),(1868,122609238196278),(1869,9445872513895646904477),(1872,140754468593854),(1873,9335137999114860945570),(1874,837764099563708551),(1875,1117024664285020265),(1880,77380587606848376122130589),(1881,1153054009650938018),(1882,126459139006569),(1883,8892267488468502978696),(1884,9335137972723360481437),(1885,9445872512798148714616),(1886,123155772080161),(1887,53330475081745),(1888,9445872508401847091374),(1890,1153060609606852813),(1891,14966948008),(1894,9445872508401713086673),(1896,14905478176593488027680),(1897,1044962122512392367),(1898,9150404781666373705748),(1900,123709488234653),(1906,163857),(1907,9150661540731338219640),(1908,1130507972356915350),(1909,9335151512112162160797),(1910,1139543211976859810),(1914,9445746397715132317841),(1916,1842034377115516977),(1917,125355600846953),(1918,1035951067718557792),(1920,1035927977974374454),(1922,1026943868463816800),(1924,125355265302633),(1926,1080963974248079414),(1931,262473816140686350512724017158),(1936,846764701413154949),(1940,1139536614974398628),(1941,1463706163987136516),(1943,3557031941),(1944,125908712800453),(1947,57180443664405),(1949,139103120875677),(1953,134155117199508),(1956,391843407708028957),(1957,436896996302168093),(1962,619043772456560814832307585204),(1963,9445872513900344762530),(1966,29139205857288),(1967,57181114777617),(1968,1153060607324881084),(1976,77375089842022193840971798),(1977,810733704968315012),(1983,139103723774005),(1984,508960089374457885),(1985,53331481591837),(1986,3837386693625053306912),(1989,14647012048045118373892),(1990,4095654600562530762796),(1991,1080987069898670277),(1992,14905478176593353826336),(1993,16644374581),(1994,11275280437),(1996,436899197472735261),(1998,2292174757820739149429401725435933),(1999,1152978686124417079),(2001,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c37a8b090dc9 0x1ba41ad820e8493 0x9246d986ad0dea 0x1fb44bf87cb1062) (w 0xf4c14c81990142 0xcf2047c835011e 0x199c55c40a181de 0x92634584d881df)) (q (w 0x230a14cc50f0a65 0x37c70442f380fa 0x8dc6e0433d8316 0xcbc122837f149e) (w 0xd261a4803e873b 0xfa0e8c1d1007d 0xae415b41c5838a 0xb5616a803e856f))) (q (q (w 0xfa079c2b901e5 0x3a401f40eb81d6 0xb3e167803e81d3 0xfa078c0f1007d) (w 0x1a3c01f43d38d12 0x1296346803e8817 0xfa0e5c1cb007d 0xaac01f42f185e2)) (q (w 0xd4615c83508557 0xfa163c2c7007d 0xb2c01f42c98592 0xab6156803e8597) (w 0xfa1a1c343007d 0x74c01f41cd839a 0x7560ea803e83a7 0xd520edc2b903b5)))) (q (q (q (w 0xae41a943558572 0xd361a6803e86a7 0xfa1a5c34b007d 0x275401f44d991ee) (w 0xc7e15c831e8b9f 0xfa2f3c95d007d 0x2bbc01f463f960a 0x1a265ca803e8d07)) (q (w 0xfa346c7fb007d 0x2c7c01f468f965a 0x11ce239803e8d37 0xfa34ecbd5007d) (w 0x1fcc01f46a996fa 0x1c365a8803e8d87 0xfa38dcbd9007d 0xae468f473d9a56))) (q (q (w 0x1d46592803e8e97 0xfa3aac769007d 0x3bb401f4769971a 0x1dbe15c8f548edb) (w 0xfa3c3cc6f007d 0x31ec01f46ab8d56 0x1efe15c8cde8f1f 0x3dca3e9c7f5007d)) (q (w 0xae452047e78572 0x18e631c803e8fe7 0xfa3faca11007d 0x2c2c01f47fb94da) (w 0x95612a803e900b 0xfa403c2b915cd 0xae45d440cd819a 0x94e129803e9017))))) (q (q (q (q (w 0x8022a8c551007d 0xbac01f42018572 0x396072803e8573 0xfa0acc159007d) (w 0x28401f42eb907e 0x4340838796807f 0x195c20985628143 0x243c16041078bda)) (q (w 0x19d4176858c902b 0x29cc30e893d0cde 0x19ea176c3bb0a2e 0x1d522c6c6af055a) (w 0xfd240ec5cf14c6 0x5fc4288093025e 0x387447685ad0306 0xb5241cc31d06d6))) (q (q (w 0x38921a1c2ad0686 0x31aa41ec4c508fe 0x31c449a80c71952 0x1314622850708fe) (w 0x19ae195866a907f 0x2722280c5010e29 0x33ba38ac33101be 0x8f461f4841833e)) (q (w 0x1ab428886e49087 0x14ee283853a908b 0x1b0452784110bc9 0x25468448478666) (w 0x212e2ea88e89093 0x193a426c2871a21 0x2552188c9f90622 0x69a134c26704d2)))) (q (q (q (w 0x10fc36286a30bae 0x13e411441a78d82 0x209c3f687cb0a4e 0x197435f4229904a) (w 0x120c24081808c9f 0x24c431d89f48303 0x28fc052823290cf 0x21d630b851d0882)) (q (w 0x158a467c0631401 0x2da468c5ef03a6 0x295c25448d78096 0xed627c8609076a) (w 0x64c41082291069 0x1ac2114c8270f96 0x884115847506a2 0x1acc65e88331a06))) (q (q (w 0x8a21a8c82506d6 0x147c09f883509da 0xd445f58ec68453 0x32f441980351942) (w 0xd46412836b0d66 0x1be448184cb05f9 0x4fc1a88229104e 0xc2c39a88fe85fb)) (q (w 0x27bc13180d908eb 0x231460882e7075e 0x1bac30382fd1066 0x20842e086f91056) (w 0x143c412836b05ae 0x4fc1a88229104e 0x2d6c7958b9285cf 0x334415830b075e)))))) (q (q (q (q (q (w 0x18b431480251052 0x28f418684ef14ea 0xde45cd8b410d46 0x3e4c1bf82850502) (w 0xb5c410882d0316 0x20c419c8d19104a 0x20aa17ec877106a 0x11dc1008a89019a)) (q (w 0x33ec24e807f049e 0x392c1d280ed0f56 0x20940cf80f51846 0x93a066c68b1a32) (w 0x7f41d280ed0a86 0x9cc02e8e1315da 0x1a2c06685310306 0x143c43b836b0fd2))) (q (q (w 0xbf43e5819f08de 0x22c7c9803e819b 0x9cc02e8e1315da 0x11bc1b585310306) (w 0xe5424687f6861b 0xc944e98a750d8a 0xd943e588b31e42 0x231441882fd0bae)) (q (w 0x20b477d8e4b0f56 0x21dc41a851f1042 0x20a44198d19104a 0xd46611802301ea) (w 0x3d41a88e4b0e71 0x346417382fc86a3 0x7f42e0830c85cf 0x14c40c1827300ba)))) (q (q (q (w 0x143c1b587e906a2 0x17617387cb033e 0x143c37c8cef05f1 0x33402e41fd833e) (w 0xdac17387cb03fa 0x173c0e8868e80bb 0x1de433380ed1f26 0x7d40fc8b711342)) (q (w 0x8a43e5846f0fd2 0x209c419882500fa 0x3361b5853100ba 0x2d0425f84e30e81) (w 0x1e443cd873b0cd6 0x1c0c2f086250c1a 0x181c37686eb0d3e 0x150440188850c92))) (q (q (w 0x208441680cd1056 0x20cc412807d197a 0x77402e88270332 0x1de20fec36b0a62) (w 0x49c09089a30156 0x66406b811b01da 0x30444cb40ab997a 0xdac29881dd1056)) (q (w 0x20cc28d882509ea 0x5a47c985ce84e7 0x7d40fc8779011a 0x1f2c23780ab04e6) (w 0x3b1c412807d0452 0x14c441987e90a36 0x23602e882706d6 0x20ac419859503f9))))) (q (q (q (q (w 0x23d45c740ab819a 0x20b45cd8a3d0c5e 0x1eaa066c2611042 0x1fa411a8ac91536) (w 0x67462e881c82d3 0x2e3c3128de70e06 0x138c066852909f2 0x2e6c5a08a3d09d2)) (q (w 0xde413087cb0236 0x20b40cc87c70452 0x1a4425088210fd2 0xb5c28f8cbd00fa) (w 0x7d646287aa819b 0x17440f41f99592 0x1b240fc8da103fb 0x62c19c837917ee))) (q (q (w 0x2e143488821105a 0x1f2c65e8bcb104e 0x17cc1248db283f3 0x31aa139cc111df6) (w 0x13fc6238499018e 0x9cc3458ced0f02 0x11fc3f48c1b1df6 0x61c49640c7898a)) (q (w 0x14ca173c12111be 0xbe623284c50df2 0x299c5df8db30a12 0xb9a17ec4c508fe) (w 0x102c24c430d898a 0x131423f80d701be 0xd4476c87ca86a3 0xc3607a830d08be)))) (q (q (q (w 0x142418682f91b65 0x35c1f4849885f3 0xbe41fe84ff05ce 0x131423f80f505fa) (w 0x153a173c50913fa 0x1c6c11880410542 0x119c0f287651952 0x48446f818707f2)) (q (w 0x35c262847f0fd2 0x10668c881f0a12 0x142402080f513f9 0x2a2c414404185ce) (w 0x20d4205868b0726 0x10449a8499092e 0x20c406384c508fe 0x1a2c2ae404185ce))) (q (q (w 0x24d441a8499092e 0x299c41582e71062 0x8c623f84c50082 0x31041ad80f50569) (w 0x2c543e5818b19a6 0x131477287ab08c2 0x8c406b80410a0a 0x1eac0d08c828463)) (q (w 0x20d467983931526 0xb9c41880410462 0x245a020c4c5018e 0x1be463a40c78342) (w 0x28b410185a88463 0x1eac3f78831197a 0xb9e0208825018e 0xb9c34887ef04ad))))))) (q (q (q (q (q (q (w 0x96096802484af 0x35c101839d1075 0xac03684970c72 0xf5c1ef82630726) (w 0x2efc4158c11075e 0x11ac6d981810f56 0x2084416844308ca 0x1be42ec818704ae)) (q (w 0xa640208825197a 0x1a2c414402b8df2 0x60424c840b1516 0x1b624b83930826) (w 0x1743e589e3103d 0x119c0f2818113ba 0x1b406b8ee50f56 0x306c41882570d22))) (q (q (w 0x1044128cbd0056 0x1eac2878b1480db 0x1b406b8ee5025b 0xe4c549812c84af) (w 0x306c4188257092e 0x31da096c06d0056 0x1f2c0c787ab0a1e 0xac418806d025a)) (q (w 0xae0208825197a 0xde4348803303f9 0x209465e802b0316 0x2d6c23a406d8082) (w 0x20ac60883af09ae 0x1be437586070c22 0x98403681f909ea 0x294c0c5837906b6)))) (q (q (q (w 0x1f441087cb0fda 0x1b60208825197a 0x14040d184dd1b65 0x7f2096c06913da) (w 0x8c4096812501fe 0x2094348827d06e6 0x4b61ad806d0082 0xdfc0fac19503e9)) (q (w 0x7d41bc412d825a 0xe5c0fe412d825a 0x13544e5882b1822 0x67c355851f0df2) (w 0x102c348832500da 0x209465e812d0666 0x14c168412d8082 0xbec1bb8d4d054e))) (q (q (w 0x202401982e105ca 0x20b402e881f01fe 0x20c4412851f1042 0x1044128cbd0d22) (w 0x7d6015812d1836 0xcc17280470c4d 0x1de412e80ff1012 0x1745128755103e)) (q (w 0x1a3c35581d503a6 0x80c19983370816 0x306c0fa83250656 0x20b4036819f025a) (w 0x32f401586910fd2 0x23d2015c041104a 0xce01588270332 0x10616a81d30ea9))))) (q (q (q (q (w 0x102c155811b0b9e 0x14c47c9882903e6 0x11bc04680ab0ef2 0x24e440f802306d6) (w 0x20843f480f501fe 0x134389405d8942 0x12bc5468125009b 0x33f427183f100ba)) (q (w 0x20844168b850a4e 0x1f2c0cc8cbd0d22 0xac41384a10452 0x24ea036c03300fa) (w 0x1c0a046c40b0ce2 0x8ac04686e90926 0x1f2c34887e90eaa 0x13d403e84a10452))) (q (q (w 0xac413806d06d6 0xd240e882d4811b 0x8a43e5808d025b 0x1f401588270942) (w 0xb52046c2ab0816 0xc9402041d183a6 0x14c441480cd03e6 0x308c3bc81690156)) (q (w 0x1fa420582ab011a 0x35c27a8cbd0d22 0x11bc1b581990242 0x128411487cb00da) (w 0x10603e802b104e 0x2e6c557896b1479 0x36c130870b0e26 0x2644199839d1346)))) (q (q (q (w 0x2084416881f0082 0x4840368033197a 0x664092806f151a 0x189a020c02b104e) (w 0x26b41ce80db0ff2 0x236591821d0542 0x402055c3af0e3d 0x2d1c0558b3f09d2)) (q (w 0x104046871d0552 0x484546812500de 0x8a465e8821105a 0xcc0cc807d0942) (w 0xac413806d09ee 0x2365cc83f08083 0x1b427b804100ba 0x8a40cc87cb0066))) (q (q (w 0x12843488821105a 0xac413807d197a 0x1b0c03f8b868067 0x1761398c1a8083) (w 0xfb2036c51306cd 0x9445b48db9021e 0x1fa434781610d1a 0x1a0c08d840b0d22)) (q (w 0xcc412806d1f2a 0x118c1d840ab9b66 0x3d425a870310ea 0x18840c186eb0932) (w 0x11fc34887e91b72 0xac41381990816 0xcc412806d0236 0xd242e78db3014a)))))) (q (q (q (q (q (w 0x3e5435987e90156 0x2e45b587aa8157 0xc941bf809f04fa 0x1a6c77d8779007e) (w 0xe7c1d0841b0826 0x1fa4055868d0726 0xac413819908fe 0xcc4128f950d06)) (q (w 0xe4c02e8b6a807f 0x209401588270d1a 0xfc0ce87ab0066 0xea4242403f9f2a) (w 0x115c1ec85911822 0x20943d589ed16d6 0x2ae01588270066 0x10ec3bc810f1b39))) (q (q (w 0xe4c33780ab033a 0x144c09987f512c6 0x2094341803f07fa 0x3e5408d840b0066) (w 0xcc02e8824807f 0x8242128bca80bb 0x13b436086a10a56 0xfc3e587ed0157)) (q (w 0xac41388210332 0x32c34b403f8d66 0x3bec1d0800b00da 0x11fc0768c95093a) (w 0x20d401588270d0e 0x3360198825007e 0x2fb42f882951745 0x21c41884430172)))) (q (q (q (w 0x13d4036894d0a52 0x174049800b0196 0x11bc574819d0ef2 0x334343847f0fd2) (w 0x209401f88350332 0x1b601588270066 0x2ba427a805d128d 0x27b40cc847f1722)) (q (w 0xcc412803f106a 0x1a5c03687ab08ae 0x127202ec02b104e 0x310406b8b4f0c8e) (w 0x251c07a807100de 0x13ac27284f51742 0x11544c0894d0016 0x20b407188311836))) (q (q (w 0xcc412847f1042 0x63401f88350d0e 0xac413805d0f96 0x20cc3f4852c8017) (w 0x282424a402b8016 0x11944f68181075e 0x14dc29981a10886 0xd441586811ac6)) (q (w 0x1c04265802b104a 0x1eaa019c00b1066 0x14dc41881a1031e 0x1f2c26586f70066) (w 0xce00588330186 0x317c6d9843319d5 0x88c37e816d0a66 0x2c41984cb0066))))) (q (q (q (q (w 0xfe37d80428067 0xcc41387ad011d 0x2c41986810fd2 0x1bbc7628ec68067) (w 0xcc00588330d4e 0xae0158825028a 0x23c413850f0065 0x2e00588330056)) (q (w 0xa1415f82410c65 0x116403d402b865e 0x10e22386308067 0x3c5a02ece7b06f1) (w 0x6644c7837f04c2 0x1ee2868ef480db 0x792047ca7f1125 0x205c3b640b98bee))) (q (q (w 0x89446340cd844a 0x68471740cd819a 0xf4c1128a2d0f86 0xc9403e80cd0c4a) (w 0x3dc36440cd9286 0x316c4488f911706 0xde41ad86f30a1e 0x179c0c5825d1a2e)) (q (w 0x33444687fd0faa 0xd3419282d7000a 0x35c72440cd9286 0x24042dc88730e62) (w 0x1f8a071c6fd0996 0x67c71741019886 0x2fac7168db682d3 0x5a437f8eb10dfe)))) (q (q (q (w 0x205c07f8c430fc6 0x3b3414c40e381c6 0x1bf426589010b72 0x1a1c06680e31126) (w 0x5a61908c5281c7 0x1c445808dc91045 0xb5c00288e715ea 0x36c6b9416d911a)) (q (w 0x5b41ae87f91286 0xb5c00281690732 0x1ea4322888d1a42 0x3342d182a10a82) (w 0xc4a066c0e30896 0x38c3fe80cd0432 0x2492066c0e300fa 0x1a1c7b086cf1686))) (q (q (w 0x5a6066800a81c7 0x1a9c760874b0d9d 0x1dc03a888082db 0x3b421d418f8016) (w 0x227c29788c883a7 0x7ce178800a83ab 0x2a0e4c1c90015 0x7d62a1868b1b5a)) (q (w 0x2a0fcc5b50015 0x1f2400541fd83de 0x9c02642038a0e 0x1c9a013c3e107ae) (w 0x12dc177404d812a 0x2c25880cc8413 0x87617a800a819b 0x946066822990a6)))))))) (q (q (q (q (q (q (q (w 0x364212bc2250015 0x9ea054c2db0152 0x7a4051861b1456 0x1dbc241838f0302) (w 0x15143fe822b051a 0x66411282f5006a 0x26ec2f88251110e 0x1bec33e86cb0016)) (q (w 0x1ff44b488148147 0x89417a88530542 0x1bec33e86cf0016 0x24ac21887ac83d3) (w 0xadc33d81810c36 0x8ac14680a30022 0x1ff436585f103d2 0x1bec2dc80350a8a))) (q (q (w 0x2c11282f50cfa 0x2b7c1e240118d4e 0x9746e4873f0e22 0xc9c19787d51d62) (w 0x2a40088f2f0662 0x219444682251a2e 0x66437d867d0ffa 0xbd44298251110e)) (q (w 0x3b140f240118016 0x1bbc3538ea11262 0x115442586308147 0x166c33e8a6b110e) (w 0x1b9c30388911116 0x1bbc00880350d4e 0x1a9c33e87fd1eae 0x11645bf40118dde)))) (q (q (q (w 0x7a63538c728153 0x27d4376851d172d 0x9762d7800a84a3 0x2a139c1cb0015) (w 0x16dc0054295838a 0x7c60f8800a8533 0x2a0e6c1cd0015 0x304c3aa41eb83d6)) (q (w 0x1b2a153ceb70d86 0x281c43c42ab9586 0x7741d48da8856f 0x221c07f8383095e) (w 0x39ba15fc4f50a36 0x392c3db42d1806a 0x2adc552846915be 0x225c2ea873f0b46))) (q (q (w 0x1afc11a83a91a26 0x15fc2c38a731b5a 0x2e7c333869f0d5a 0xd6c1af835d16e2) (w 0xd445088691136 0x2ccc4518a3f1bca 0x200430882bf0b5e 0x56426e8bb485b7)) (q (w 0x72c07580771b7a 0x20643d08a2302b3 0x1f5c3db86831712 0xde454a8187032a) (w 0xafc51f8de505b6 0x1e820e5c8010c22 0x2e240ce881902b2 0x20043088a3f1bca))))) (q (q (q (q (w 0x399c39f41598d06 0xdf40fd827f0752 0x1edc0ca80731c96 0x226c44b85a302b2) (w 0x16bc01a88a110d2 0xce43eb83370656 0x184459988a30396 0xae41024159857e)) (q (w 0xafc51f81591a66 0x3ac16a41598c22 0x15fc69a81c50f42 0x2dc45cf86670ce6) (w 0x1f5c341815906b6 0xb440e583250672 0x18444008b331146 0x215415f85af006a))) (q (q (w 0xea40ee8a1682b3 0x71607f85870b12 0xb940e5c3a90ab5 0x7145cf835b1a9a) (w 0x25520fdc61101fe 0x7ec44341038206 0x21542d782bf02b2 0x1b7c0688bd282b3)) (q (w 0x228428886431a26 0x16bc1768611006a 0x19bc3088a1f02b2 0x287a068c159159a) (w 0x564566866f0c22 0x13d470c84ae840b 0xea40688887040a 0x5640f7893d11a6)))) (q (q (q (w 0x34600586110b5e 0xde419e82611075 0x49c090837f0092 0x22da0acc0df0662) (w 0x3af20f7c59b0b4a 0x24bc00542058332 0x6643db427f8126 0x7b60f6800a857f)) (q (w 0x214a168c07d0fa9 0x145c0f242db80fa 0x3bc36942e58a22 0xbb62da86b885cf) (w 0x1c8479887230461 0x1324440838b0d16 0x1be466242f995da 0x2bb417c89bf098a))) (q (q (w 0xbee46287b285f3 0x1c8c17780f51c96 0x6cc0da821d1102 0x3e7a17ec38b15da) (w 0x2c6d4879f0b2e 0x25d40d982fd0f3a 0x1e0c17c879707e6 0x2bb41c586f9073e)) (q (w 0xbf610a800a85f3 0xe9a186c1f915d9 0x16cc481432185f2 0x1c8420143378df2) (w 0xcdc44087230462 0x2bb417c83210d16 0x37a440d42f98716 0x32c41ee43218716)))))) (q (q (q (q (q (w 0x2dac1d487b30016 0xe4c1c88aed0b16 0x1e841c581b316d2 0x3c24576825d05f2) (w 0x303c2bc43378716 0xa243a48741067b 0x66444283cb06fe 0x1dcc244864b16d6)) (q (w 0x9042a0838b0702 0x1e845a685df1ba6 0x1e0c3cf839305f2 0xe2c1908f09066e) (w 0xade19982b68483 0x131c17a879d044a 0x205c005847f0d02 0xc861c587970482))) (q (q (w 0x33fc19bc5b90015 0x131c57683211036 0x1e5c1c58241102e 0x3fc17787f08483) (w 0xc860d981b501ea 0x1e7c2a0864b0d25 0x49403482150b5e 0x9f42ef83210c26)) (q (w 0x1b843e389d306b6 0x1f43c281990796 0xe4c1c0848915da 0x1e0c1c581b316d2) (w 0x2c12082f90f42 0xa5c03987b28643 0x6cc5b48069042a 0x205c0058aed0b72)))) (q (q (q (w 0xf721a8c38b0642 0xd43cf8393075e 0xd441c58321102e 0x165c3cf42418482) (w 0x9042c8878313e6 0x16744dc42418716 0xc861c582410a8e 0xf2c1bc835b0a41)) (q (w 0x19fc3908f310332 0x32ec3c28321102e 0x2da41c88aed0b22 0x90417c87a10716) (w 0x206c71a800a8643 0x2bb42d389f286a3 0xe2a1b3c2410716 0x14409243998796))) (q (q (w 0x9c389843d0a4a 0x13a427183f10ec6 0x1afc32c86c50c96 0x175406d80e10732) (w 0x1e8419083670f3e 0x1dcc1c0839305f2 0x1a416e8124804f 0x15cc17882150f3a)) (q (w 0x1f7c13e860d0016 0x1e640cc86e10f8e 0x138c32c864b0ec2 0xc9436286bf09d2) (w 0x17542ac802705aa 0x35c34581b3036a 0x90419083670f3e 0x2da41c582f90f42))))) (q (q (q (q (w 0x12243b983810726 0x9c0fc8d54804f 0x9e1c5824115da 0xa5c10a819913c1) (w 0x1ecc0d9800b0b6a 0x2da41c98aed16d6 0x1e84120838b0642 0x2bb41a8802705f2)) (q (w 0x9041c58b690722 0x1bec2dc898c804f 0x1e145768dd5102e 0x35f420140518016) (w 0x205c3438beb0e42 0x1e145768051141a 0x89401f814480a3 0xfec200807d10a2))) (q (q (w 0x1e14576805107ea 0x5163df8144807f 0x1a9c5c583470edd 0x132c3d08c4d0042) (w 0xbd43ce80ff1356 0x1f4428803f028a 0xe3c013839115da 0x1441fa840107f6)) (q (w 0x263201fc7850d0e 0x2e820a2c6fb066e 0xbc43ce41b3871a 0x1394222876315be) (w 0x6cc27a85270a52 0x49c07a80711f06 0xe043b9800b18aa 0x33cc3d080510332)))) (q (q (q (w 0x1e14013868d0042 0x1a1c521803f0f2e 0x9c028838f0f0a 0x2bb4176800a8367) (w 0x290a0dac0270722 0xc945c542158d0e 0x484024806d044b 0x1dcc0da8783024e)) (q (w 0x2bb40cc86870702 0xfc3cb8cf30f42 0x1441c781b3042a 0x94a01fc0270f0a) (w 0x1bdc1c340498816 0x1b608880a080a3 0x301a050c195057d 0x1be426a41b38b26))) (q (q (w 0x85607686dc836b 0x1eb2120c3f30491 0x68403d42498cfa 0x94e24383ee80f7) (w 0x1e2215fc40b05d5 0x1ab443342eb8b8a 0xbc601a8b7085db 0x12e217ac0270f1d)) (q (w 0xc7440242f98cda 0x8be1178c4a8643 0x54a1a3c5c5171d 0x740724153833a) (w 0xd4601a8db481cb 0x1021b3c5950b05 0x67440e40418026 0xc463788310870f))))))) (q (q (q (q (q (q (w 0x1732155c6870555 0x8f4056438b8b46 0x8f62a08810815b 0x2a148c2910015) (w 0x71c00542938526 0xe662d5800a838f 0x2a14bc2970015 0xa2c005428d851a)) (q (w 0x846108800a8517 0x2a03bc0770015 0x84c005407580ea 0x81e103800a8427) (w 0x2a0f3c1e70015 0x82c00541cf839e 0x2e106800a8417 0x103a0fbc40b03ed))) (q (q (w 0x8e41bc420d8b8e 0x7cc3ce423986fa 0xf1628d8ba08763 0xf2e25281cd0ac9) (w 0x1e62ea81b900f1 0x100434582cd0aca 0xc341e5803f07f6 0xbf2186c391004e)) (q (w 0x7f42c543d783fe 0x7e4345856487b3 0x9846bc8b9a87d3 0x76c11a898f06fe) (w 0x305c0cc83330ee6 0x1e8418681b9007e 0x290c16241b18362 0x1afc32e8a4483b7)))) (q (q (q (w 0x76c0dc85670baa 0x7e41e541db8d16 0xfb62d18782861b 0x18444f9838d0b0d) (w 0x1b521f7c39115da 0x9741f743f5804e 0x13a468a43ef95da 0x154c78b821f01b6)) (q (w 0x1e7c2a0823d0c92 0x263c130833d07de 0xfa43c183ed06fe 0x147c0cc83330362) (w 0x9c57687730702 0xfd4440803f0722 0x21e468c879c87db 0x1314013849701ae))) (q (q (w 0xfc19983ed0f42 0x9c079849687db 0x14f4235888e87eb 0x9c24b80d715da) (w 0x2bb41fa819f0df2 0x2bb477282fa87eb 0xfe6287853885f7 0x168c5e78b611af1)) (q (w 0x654564878300d6 0x6043d981db00e6 0x110c22f846508d6 0x2bb424487730702) (w 0x36c0708391004e 0x220401f833305f6 0xfd41f687970996 0x76c37c83f883b7))))) (q (q (q (q (w 0xbec06f8021033e 0x1a2c2b341db95da 0x13a42f186c485f7 0x1c441f88da107eb) (w 0x36c68b8afd0e26 0x235461983f981c2 0x8743ce80ff06f2 0xccc0cc87730702)) (q (w 0x1e5c01f81db0f42 0x13a413843fb87da 0x1c4c3a48aaf0512 0x38406d84db0e16) (w 0x664199833d1e2e 0x1e7a138c99104c2 0x1e0c138823d07de 0x268c0d8839d07d2))) (q (q (w 0xe040cc83fb1102 0x2bb401f84890ee6 0x76c3d08391004e 0x95c0d8c3ed0f2e) (w 0x18446c241db9102 0x3d428486f90dd6 0xfa6576835b024a 0xde419c80c10041)) (q (w 0xfa61f4803f0362 0x11ac37c84c518cd 0x2bb41f480730f66 0x3040c5802087d3) (w 0x87a1f4c1b107d2 0xfb62958425181e 0xfb419c868d0041 0xbd401383810a4e)))) (q (q (q (w 0x1e840cc803f0362 0x168c0ed402187d2 0xf64683838c85eb 0x2bb412e80210722) (w 0x11e45a48692871b 0xebc07f8707095e 0x22743cd43e98a82 0xebc349836708f2)) (q (w 0xfa41d843ed96b6 0x6c4244838117fa 0xbd41f7879f0a82 0x1e0c0108797007e) (w 0x9c1c881b1061a 0x2c43dc402195da 0x120c24e40278fb2 0x200c457403f8816))) (q (q (w 0xebc2d88d008163 0x297c590405380a6 0x72417e42f5958e 0x3a341c8c2930703) (w 0xbd403180590763 0x2f5c0f68ac71642 0x206c1d840639036 0x17bc02d41ed8222)) (q (w 0x7b4088800b1d1a 0x150c2c4843912ea 0x2f5c5638b2105ea 0x1dc05e400b9036) (w 0xb5202dc0810522 0x24fc0ac41ed8816 0x2a0acc0df0662 0x62c0ac400b80c6)))))) (q (q (q (q (q (w 0xbd644188c300c7 0x19cc33380eb0259 0xdb430f835081d7 0xec60fc8650825b) (w 0xa36149828d0465 0x11fc1d080ed0939 0xe7c2b143e98d0e 0x11fc2e543fb8bda)) (q (w 0x33ec06b86a487fb 0x7341898b21059a 0xfcc1fd82410bda 0xe7c34583fd07ee) (w 0xf2a200c59d0b22 0x23242af856500f2 0x224445a807d0a86 0xff42ce85a50802))) (q (q (w 0x1e63458591073e 0xd12200cc171195 0x21841ec8975002e 0x6e40e781cd0802) (w 0x150c2af85650bee 0x16441fb83f30482 0x1e41cf868b07fa 0x341446544018996)) (q (w 0x19bc67d8403975a 0x17b40dc81cd059a 0x10040f788c707f6 0xfdc1f9859100f2) (w 0x1e6265839f0d16 0x10063e18e2914b5 0x33ec0dc84030399 0x7e416685630cde)))) (q (q (q (w 0x1a2c1fb83f30bda 0x1002201c4cb073e 0xb1406f87e3010e 0xebc0dc81cd0666) (w 0x10960f98860881f 0x10c606b8c4101fe 0xd8c0bd83231d05 0x235406488610342)) (q (w 0x10c407987e706aa 0x21c0448e570fc6 0x35c01c8ee50f86 0x159c077867719f6) (w 0x22dc40b8079081e 0xff420188c71126 0x132c465839f0d16 0x22671584008073))) (q (q (w 0x22420f81e90071 0x22dc1d78403118e 0xe7c34583fd1126 0xe61fb84cb00f2) (w 0x232c1ae8bcf0849 0x249c6a980428193 0xde414282810192 0xce443f88bf14a6)) (q (w 0x10a064c8cb0fc6 0x139c06440438c12 0x232c3f183390d8a 0x49405b8e288193) (w 0x1fec07f838f013e 0x7cc109821110c2 0x127401f82330796 0x73408d834319f6))))) (q (q (q (q (w 0xff44498817149e 0xfe35084cb0d16 0x218427a80f51535 0x1d6c2238a6e813f) (w 0x1bc21e87130ec6 0x46c0b040ef80e2 0x68c3628dbf064a 0x2a402187c31a3a)) (q (w 0x4fc43f88bf0a3e 0x232c064803f01e7 0x27c544403f8996 0xebc40b8707119a) (w 0x6543e180f308f2 0x17ec465803f1cae 0xe42ea85f70356 0x1e41fb84050112))) (q (q (w 0x231c44988b7075e 0x1a2c1fe84cb0806 0x289c3e14039873e 0x25d402c805f016e) (w 0x231c2a183f307b2 0x35c100403f8732 0x1e607f88d50202 0x1e4430820b007d)) (q (w 0x17dc0d585fb1196 0xb341cd83cb0aca 0x150c44983f30732 0xfdc120868b07fa) (w 0xfe1cf84cb0072 0xe3c0f88e410b15 0x35c24e84770906 0x224c40b82a10586)))) (q (q (q (w 0x17c05a8e6880f3 0x21841ec897500b2 0x6ac0dc81cf00f2 0xe6c1e585650bee) (w 0xe7c1f98399059a 0x150c1fb82410d16 0xff401c803f030e 0xe6265839f0d16)) (q (w 0x3fc383856d1359 0xa7c0f6405f8cbe 0x150c1cc856080f3 0x27e0dc80898d16) (w 0xb0405ac02d0381 0x1cec19682a31af2 0x7245d140c98e52 0x3ce34285f712ca))) (q (q (w 0x58645088010a59 0x1d3a0bdc35b05e1 0x286a105c87901ae 0xe642a18211839e) (w 0x9061d28a508427 0x76a191c47f1815 0x60c09781311d4a 0x40c6e3413182fe)) (q (w 0x6dc1bb8af30c8a 0x2472081c35f0542 0x325a017c031005e 0x10a4255417f865a) (w 0x2f845ed4355895a 0x7f41cc8a5e86ef 0xe6e2278d1c871f 0x2141cfc07517e1))))))))) (q (q (q (q (q (q (q (q (w 0x36c41d43d98522 0x14446894007800e 0xf4e1e98dee87fb 0x1a1c5f583fd1915) (w 0x228c18b8e551002 0x100e0e382fc87fb 0xbf2207c3c71741 0x7ac30a443180b2)) (q (w 0xa4c32b443b84ba 0x158a234c1f90bde 0xf52235c1f9039a 0xfb21eac5071972) (w 0x2ff455283df0846 0x15042ce83af15b6 0x3cc42f6846a87db 0x23e422e836688eb))) (q (q (w 0x169c32643678ffe 0x2d2c4c3826a88bb 0x10e41ea426b8c22 0x11fc26287650dd6) (w 0x1c6c24c44858a0e 0x6c00a8020890f 0x6e22f8015803e 0x7400980190361)) (q (w 0x12262628dfc803f 0x9f405d816f0165 0x12363038279121a 0x17e4254c1c90ac1) (w 0xdac73544ab8d0a 0x1c4476844ad8a36 0x12b608884ac8963 0x9d225acd45157d)))) (q (q (q (w 0x9d628d836b0222 0xc0e6b38b5b0605 0x1eda25bcef907e1 0x2bd425844b9991a) (w 0xb52258c2d7000a 0x954010829f04e6 0x1a0c07a810f05c2 0x249c21488f884ab)) (q (w 0x18c469b841102e2 0xd741af86ed0c0e 0x13d416b800506b6 0x2cbc25d417189a2) (w 0x1ba437586711212 0x704395878a85c3 0x12fe704857c8977 0xbfc6dc863b0dd9))) (q (q (w 0xf2c23588d10cde 0x368217fc1f90a36 0xdfc1bc846b9086 0x13261f887610cd6) (w 0x1d243a08f850191 0xe7419e82610512 0x66419989911346 0x228c37883fc89ab)) (q (w 0x21241ff817887fb 0xe741bc835d1b42 0x1f921ffcc170666 0x25c0f242f585ea) (w 0x25e74580bb010e 0x25c233846103c9 0x12ee25d884689df 0x5213bc2771cc5))))) (q (q (q (q (w 0x1be411885019262 0x143604d80148463 0x41c00a845f05b1 0x41e37c81f9039a) (w 0x1d1c5838ee50511 0x14461338d0e85b3 0xa6017802915b1 0x2e2017c19d0f75)) (q (w 0x52c4f58b5f0c42 0x146c50f868515d2 0x1c0c13a40b98d4e 0xd741428d6e8297) (w 0xa844c787c710f2 0x145e0cc84fd1c02 0xbae0bf82eb1cc5 0x1a8c292c4bb1af1))) (q (q (w 0x114c17580e11736 0x98406487490512 0x6641ce87c706f2 0x18a418540c98666) (w 0xb042df8b9a85d7 0xd5427d452d82fe 0xc47218a7c8a5f 0x175c4b785410b3e)) (q (w 0x14ce0c98f988a63 0x11b229bc18d1f01 0x2f421a825b082a 0x19e41044415810a) (w 0x1a142558bd302ea 0xe6452f8ed30a86 0xa4420a420983fa 0x3a8c18889148a7b)))) (q (q (q (w 0x16f2188c6110de2 0x39122a7c1fd11a6 0xb5c002802908aa 0x156e30f8d348aa7) (w 0x1bc41e988450029 0xa4405e43d39caa 0x339a2aec19d010a 0x266a2b3c43b0cde)) (q (w 0x11446a28acb0c0e 0x15b62a68b1c88a3 0x3e422bcc2910e11 0x27ea2becd170e22) (w 0x14ce2998f8311ea 0x35e40bf85d70169 0xa0439787451aa2 0x6643e388bd073a))) (q (q (w 0x31fc38540b58666 0x349c4a6457f8e66 0x18442a745839732 0xa34113458784ba) (w 0x143c51f89051772 0x1be45df825d0c22 0x183c3688bc0844f 0x9f456a458b885a)) (q (w 0x9ea2cfc6330c62 0x7ac1b680990516 0x2b7c5c145a78c3e 0x106465345a98e7e) (w 0x1a142fb81e88b57 0x16be2c6823283d3 0x746252834903a1 0x218a1a4c2ad1295)))))) (q (q (q (q (q (w 0x18642f345b386d6 0x522dac9b707a6 0x184437c8bbf08ba 0x191425f8c5488bb) (w 0x54a25fc1990542 0x11fc7278969029e 0x1a4473745b78d4e 0x14fc163867a8b73)) (q (w 0x10445af88fd17ca 0x1430386310baa 0xb1e268845518d2 0x17542a0804316b1) (w 0xd2c4ca8b5f10ae 0x13d416386ed1b72 0x6644c0894d09a2 0x217c42a821b10b2))) (q (q (w 0x1418e847f0942 0x16e434386a718d2 0x35142b78304858f 0x18c47ce8abf0682) (w 0xa045af85d50086 0xde402e837d064a 0x253429584d102e2 0x115434386a70d66)) (q (w 0x194c2db8f3082e3 0xd063c383058d1a 0x1c443998adf0855 0x181c69b8da10e7e) (w 0xd6c1ae835f0dda 0xa0449187428857 0x263c6b0805d0e22 0x1bc038842b15ea)))) (q (q (q (w 0x11fc22a8171128e 0x7920b8c1990d4e 0x194c64484190c42 0x1a3408d834d070e) (w 0x44a2b7c6a7063a 0xe4c33d88ab0596 0x192459d853f0a82 0x15bc3f08f8311fa)) (q (w 0x251c26880730f82 0x11fc25085290a56 0x246c34386a7000a 0x1d8a165c8b518d2) (w 0xc01245bf9832 0x249c39283350b7e 0x15bc3f084e50ebe 0x2bb2001c1990d66))) (q (q (w 0x35c0c28c95021e 0x163462a82af027a 0x22ac29f82dd0cf6 0x11fc47c85710aee) (w 0x961ad86ed0c0e 0xea41e789b11741 0x133c2b78025066b 0x338c001852711fa)) (q (w 0x2a14165844d088a 0xd7c376860704f2 0x14250835b06ba 0x22d40cc86870d4e) (w 0x2d4a001cc691236 0xa3c6b4402580e6 0xea4012812707ba 0x318407a80fb0986))))) (q (q (q (q (w 0x263c6b0805d12ce 0x5c445a800315ea 0x16e4002847f0332 0x246c3488703058e) (w 0x1f5a001c51b18d2 0x181c2b78d370b52 0xd6c1ae835f0dda 0x146c44f889b0d4e)) (q (w 0x16dc79887688597 0x1a3408d8653033a 0x1c441408a490fae 0x1edc1658af506fa) (w 0x251c039806f00e2 0x227c44d831d08fe 0xb745c142cb8a36 0x15bc54285770fae))) (q (q (w 0xd6c1af86ed0c0e 0x146c44f889b0d4e 0x199418287d6879f 0x18ac07d88f9112e) (w 0x1741be8c610502 0xcd43db83cf15ea 0x227c18e82cb08b2 0x282165c89b0a36)) (q (w 0xb2c0c382050682 0xc44f88990a36 0x16e46348005063a 0xe3488703058e) (w 0xc1659d83930d19 0x10cc6dc8291145d 0x2f7c37486e50136 0x1dc5764341863a)))) (q (q (q (w 0x123437543cf80ea 0x11544c8835b033a 0xe4c507443390b2 0x13b43e784330d1a) (w 0xb1c3d788631732 0x246c00180050942 0x1cc034898109a2 0x11fc4a684f5128e)) (q (w 0xb1e634819908aa 0xdbc6d080070e21 0x1bac3038d110056 0xa842588e0106b6) (w 0x1e0cc894d09ea 0x2f941d6854114dd 0x10446d088fd0eb2 0x1bac30386311a6e))) (q (q (w 0xae27a84d106b6 0x2f0419583e309e5 0x1dd43bf873f1492 0x17421e87110502) (w 0x134457a898f1ac2 0x1c40378199129a 0x10a43ac8a6e8657 0x18c447e8da10bae)) (q (w 0x1a7c3038b99134e 0xac37486eb1172 0x1c0b8832b06b6 0x251c0378071058e) (w 0x11544a684d109ea 0x1423f84a11302 0x664634891b0006 0x1b244b383288057))))))) (q (q (q (q (q (q (w 0x2bd44c78d61150a 0x1c341ad86070fc2 0x5c60cc8add12ae 0x13b447e83050fc1) (w 0x1284295852909a2 0x2b435f42c79732 0xb5419287c7067a 0xb740e68c5501ae)) (q (w 0x181c47c85771156 0x1ba437586730d3e 0x102c0cc835b06ba 0x1746ed87ea815b) (w 0xcd405682631ac2 0x2e641638457088a 0x146c2dc81711192 0x66401588b510be))) (q (q (w 0x31a448d8003000a 0x6745c187d68057 0x1a4038848d15be 0x1edc44c889b128e) (w 0x31a444f8607191a 0x5c655680ba815b 0x35c3eb82d5033a 0x4940908b8300d2)) (q (w 0x15dc44b82dd039a 0x2b4221833511f2 0x269c646873f0f6e 0x19cc34f860704f2) (w 0xd6c1ae86e90dd6 0x226c28d831d08fe 0x345c44f8e010816 0x1444c82cb1146)))) (q (q (q (w 0x2ac2056cc6910aa 0x6740e683cf082a 0x1f5c07a88970d06 0xc94298827d0f6e) (w 0x24dc6698ddb0472 0x228c056837906fa 0xc00285b90596 0x215428d8899113e)) (q (w 0x2b60158c691136 0x45c070884911cd 0xccc4be8c1714ea 0x9bc05d42c7934e) (w 0x9e42468443070e 0x61c18e835b0dd6 0xa5429e42cb8236 0xc741b68db90b9e))) (q (q (w 0x110c0b8825485ab 0x1bac13c848d0306 0x3941e782cb05aa 0x1a7c35388a3058e) (w 0x81405083410cce 0x215428d80ad030e 0xac44d889f1132 0x3512001c003063a)) (q (w 0x3b455f810b17a2 0xb5c10d847f027e 0x61c256402b8942 0x5c60a48806815b) (w 0x9565ab839313a1 0x123c21c840f02e2 0x4440658a1f0752 0x1a9c634847f06d6))))) (q (q (q (q (w 0x22aa165c1f30d0e 0x181c0c288f90172 0x287c73583a9091e 0x1f841b581110196) (w 0xb2c43d88b502b2 0xc7423f86a703e6 0xc25082d70436 0x1a440a5819918d2)) (q (w 0x12e205cc51b0006 0x287c7358607033a 0x5643eb836b0222 0x31a425082d70436) (w 0x7cc353889f10d2 0x1a440a586a7015a 0xe28d80b90006 0x2744207880716e5))) (q (q (w 0x56c09781b0815b 0x1374043807500ee 0xce405540b9852e 0x84043839e8157) (w 0x12fa0adc1d3002a 0x66427e8879064e 0xb2e11b8da08363 0x37244c7837f12be)) (q (w 0x19140d880db0e22 0x218c68b82a109fa 0x6c60cc80051172 0x2f3c2a68b6b09a9) (w 0x2e6c0648b991af2 0xe7400288591e02 0x6644d1899104c2 0x36c68b871085bb)))) (q (q (q (w 0xb744be84fd1b42 0x6640d88991073a 0x6c649980050c4a 0x9ec37688371341) (w 0x77430b84630136 0x239c4d6801506b6 0x28408b82970172 0x38432983ff030e)) (q (w 0x25f43eb80d701b6 0x226442a88a311de 0x7c18d89330362 0xc6a00fc0050006) (w 0x67415341b19bee 0x2dac01087c500ea 0x1a341c984130742 0x210c69642a78d06))) (q (q (w 0x22bc05885410c1a 0x1f1c0ee82071436 0x1d5419280a504f6 0x2e7c33980eb03da) (w 0xd6c1af835d0dda 0x9cc46184210236 0x259c0128126814b 0x2bd402e837d0e3a)) (q (w 0x53c0108023014a 0x5430b8a3f051a 0x4fc3298683054e 0x66468b862508fe) (w 0x8cc1c888ae80bb 0x186431e813b11f2 0x1bb40c289310c0e 0xf9c4c740a58d5a)))))) (q (q (q (q (q (w 0x1512058c19915ea 0x4f400a8a0308ea 0x2c41ad8185014a 0x123c02c806504c6) (w 0x5c08784c30752 0x345c461840b08fe 0x218c02e87e50332 0x6c40028b211172)) (q (w 0x81e1d282fe814b 0x2cc411b896f115e 0xa3c3c68da10f8e 0x2c8c11c8021160e) (w 0x103c07a81090242 0x345c4618625014a 0x218c02e87e51f06 0x2c840cc80051172))) (q (q (w 0xec41d340a58362 0x2dc048803d04b2 0x11041d483dd00d2 0x2dac3e284630136) (w 0x15445ab828d0726 0xfcc30b814f147e 0x1423f805d014a 0x2c8443188b90816)) (q (w 0x176001801f0362 0x2966a080610985 0x8e60e681f905f9 0x14ac59f833506cd) (w 0x192426484e31682 0x6645cc88850a82 0x15411c42598b3a 0x1561de84c300c2)))) (q (q (q (w 0x251c5b383351581 0x18623f8125024e 0x840348ba50f5d 0xe84146806116d6) (w 0x8f41c984130836 0x151442b868d0b1a 0x1423f801508ea 0x1a0c32988590816)) (q (w 0x674020428f8f9e 0x18403987af05bb 0x841038857047a 0x1f3c341828f029e) (w 0x1423f88591e02 0xc160ce815a851f 0x11d43dc831d852e 0x102c3298683002a))) (q (q (w 0xf1408480208653 0x81c11c8d41014a 0xca43d287d9052e 0x1f4c3ee432988fe) (w 0x16740cc80ab04b2 0x81c16e87b884b3 0xec2195c6830042 0x3254231809b11ae)) (q (w 0xa3419587a50fb2 0x185c0a78a3f0d3a 0x1a403982590652 0x11fc2ce8d1700c2) (w 0x14055828f0c4a 0x1aa43dd42598332 0xa340308b6b00d2 0x163468b83930826))))) (q (q (q (q (w 0x11d42a28eb50d1a 0x194c205847f002a 0x118c35443298fb6 0x18403480730f76) (w 0xa341038eb51a2e 0x185c0a78a3f0042 0x9643ed86830652 0x66402e80ab051e)) (q (w 0x7c002800308fe 0x1cc18e87b680bb 0x4fc329868300c2 0x43c1e242598816) (w 0x15c409c83a90042 0x158430384e10a7e 0x3cc435682ed13ee 0x7340fc82ff040e))) (q (q (w 0x1d0a09cc40b08fe 0x225c569870f05b2 0x259c1ad835d0272 0x9643eb8a5319a6) (w 0x226c44c86251a2e 0x215400281b11146 0xa5c0ad41399dfa 0x81405080e50ca6)) (q (w 0x4e62058139030e 0x8403982dd0f6d 0x53c09f868300c2 0x104417b415b88fe) (w 0x1a7c35f86c1048a 0x259c1ad835d0dda 0x1f5c19c8a5319a6 0x108444d8d1702b6)))) (q (q (q (w 0x104010415b8c2e 0x61c10280a101ca 0x228c09c814f02b6 0x17477e889910aa) (w 0x6c400f800508fe 0x64010401f8006 0x1f92009c01d0026 0x6643188ef1db2)) (q (w 0x7619980c703b1 0xd6c3768667056d 0x311407a801d11ce 0x10bc21c8b170032) (w 0x131423f83d50eca 0x660018d190006 0x6438d840b1859 0xc2628cb90eca))) (q (q (w 0xf1a001c01308fe 0x140a00cc48f0d2a 0x1c6c12a401d839e 0x176009840b0752) (w 0x1f3a063c1971931 0x2aa09cc00502b2 0x345c00340ab8326 0x154a003c0290332)) (q (w 0x56e57a8955036e 0x24cc3488703000d 0x264c08b88e6800f 0x7942fb82cc8363) (w 0x1a9c409831f1282 0x7740b941b78a86 0x3d447389ad06b6 0x11fc30e83bb0986)))))))) (q (q (q (q (q (w 0x73e68e8db082e7 0x4e63e7818b0271 0xbbc1e082b30719 0x7660fe810b0986) (w 0x95634886b30295 0x17f45ab8d0d03c9 0xe341928b5f1376 0xd6c1b183c1131e)) (q (w 0x11fc08581d90986 0xc10486870d4e 0x194c0f242598026 0xa3e0768b570742) (w 0xade34385b904b2 0x170c318856d0e09 0x13cc47e86070ee2 0x1144268806f143e))) (q (q (w 0x11544c0894d128e 0x311c00482b70fb2 0x6643b582590046 0x86c0fe847f0d22) (w 0x1a1c35384a105ae 0x4c00185b90412 0xe342fe81348413 0xda41b183c1196e)) (q (w 0x11fc08581d90986 0x1f5c14780130d4e 0x7f434382090ed6 0x1a440a585b90006) (w 0xa3c3f041358b72 0x23243b582590d0e 0xc0fe8135113e 0x9542dc41358b72)))) (q (q (q (w 0x8263d1852a8297 0x52c09a83bb0195 0x34642dc800308fe 0xacc67241358b72) (w 0x16142c4838d0dc6 0x1a2c2a1810b03b2 0x4d42c88c9d0426 0xc23f85b903fa)) (q (w 0x18c4140858a826b 0x26044a684550c6e 0xa54119414b8332 0x4c07481370092) (w 0x16c0b280b6826f 0x52c05487b682cb 0x1f045b5889e84ab 0x934270816504aa))) (q (q (w 0xe4c65581e508da 0x1cf41d0803d006e 0x175409b83ef0426 0x4b469c85e716be) (w 0xc2b5847f0942 0x4c35381350816 0xe4c39e83ee826f 0x23f426185c30212)) (q (w 0x52c268841100ba 0x15ac2508981129a 0x246c23f8d39026a 0x79202ec1990006) (w 0x194c34683ef0742 0x23945c1414b8d06 0x1f5c68b8e0104ab 0x1402e889b10aa))))) (q (q (q (q (w 0x2ac464405d840a 0x52c02e87e1113e 0x4d4001847f1a72 0x2ca02ec137000a) (w 0xa7403b80810522 0x36e4084844107de 0x18740a7816b02ee 0xd4400983bb0986)) (q (w 0xc23f805d0c3a 0x2ce32388fc80bb 0x131465c84870ec9 0x426009840b08fe) (w 0xabc1f781f11a45 0x159479886ad1026 0x84c0e6854314e6 0x42402e8591193a))) (q (q (w 0xc09a840b03e6 0x4c00f400388fe 0x61400b813c803f 0x1762478a4d078e) (w 0xbc209accf513ed 0x4de06b835b0ba6 0x268209ecadf1359 0x18441788b9f0876)) (q (w 0x1e416f414b8026 0x5433b8a7280f3 0x194c2e782a703da 0x1b220bbc01304ba) (w 0x97c03c425996da 0xde41be80b1064a 0x5dc3f282591b42 0x230c2a881991a2e)))) (q (q (q (w 0x5203cc00510c6 0x19dc1788a7302ce 0x173c01081ed01d6 0x1a74058c6830ca6) (w 0x34e400280ab0f9e 0x2c2075c01308fe 0x2c6009847f1a72 0xa7c339817b05bd)) (q (w 0x263c36687c682cf 0x7740b381ed064a 0x184034807305fa 0x1a7405887dd1a2e) (w 0x34e431281990156 0xa5411a828d08fe 0x159c3088a3f0466 0x4c001831b04ba))) (q (q (w 0x2c608d80b080c3 0x1403c806101d5 0xa5411a847f1a72 0x159c3088a3f0466) (w 0xc6c2dc801f04ba 0x962030c0130006 0x62c6d080799a2e 0x226c42a88a317f2)) (q (w 0xa5405880610fae 0x159c51f8233046a 0x16e400f861104ba 0x4c00280030636) (w 0xc3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,131956295262329),(2,1491011),(3,41875550200163438172697963776830791733),(4,16644776003),(5,76170886749221838834835561),(6,1805979735667294212),(8,139104932773974),(9,163),(10,14631420108),(12,8486502186286723874976),(13,1085491219885859020),(14,1031410636062523525),(15,8486511202283145314425),(16,9798992004),(18,33852358140129020014116873),(19,1026901535856230416),(20,4169432588349610565637),(21,2676391630292215026775133406997606912538296386),(23,1035916435518177296),(25,87971467239441),(26,2040039),(28,1031448024290271352),(31,8449622214985902915616),(32,72845418304490185304350772),(33,508966138500931663),(36,103365100068916),(37,130302598029444),(38,1319612969164136492),(40,136905305628891),(41,215423027704163261301594963986),(42,4888627758121361310770538675757108),(43,1044962122310688903),(45,936843840987472005),(46,4665503920111790890126140371320988),(47,463925193283657781),(48,8265141262348870164584),(49,58278545891357),(51,1026907036435193956),(53,18611342091828325623268568281328533508),(54,100615448461398),(58,9731907719),(59,9731907717),(60,1823994136660017181),(61,140752589545617),(62,16979533911),(65,1062963875027230853),(68,129757876101284),(70,1010196854899879903752933097504),(71,9150548896857805537302),(72,108313439338637),(74,1751958533391704108),(75,4868318109604165922084120947654791),(78,68725986951197),(79,129757876101157),(80,15033565217),(81,1139547611030397118),(82,69521425950599287017889927),(84,62129655578641),(85,68725986836509),(86,2721004010888741397828394343197561760416055349),(87,7637726754722842624142),(88,343043178153975016415847405276008570658868),(89,487780415850010274763366826050),(90,37783101304552712722464821),(92,72845344517513890667569205),(96,123709487816756),(97,16711950493),(98,5755942663878540451868),(99,6509723665),(100,37783064411066215241793589),(101,999917328870719671),(102,1139543211977130039),(103,9224444012877531635902),(104,132506655129696),(105,9298244508218461790415),(106,1117015317564457080),(113,1153060608130351292),(114,8191075030988949168180),(116,10000425012),(119,18777495633401678419436921370217431049),(120,10000310324),(121,626467786025566779577470304413),(128,1116978477548347414),(129,32039744250527063038402607),(130,25994340335139282386731012),(131,8892362091552361021492),(132,123709958053940),(133,1080982120351064196),(137,125908511391892),(141,10537312308),(143,4612194982366663901220),(148,5718905027003175641100),(149,459414994439020564),(150,1080990919196131503),(152,4503165401215386987791949969260664),(154,1071977116226822197),(155,76170850040412067294863381),(156,819740901202378805),(158,14647012062340917280772),(160,68727060832285),(162,139104932995287),(163,9445858997602965242055),(164,8191210138977971642510),(165,76171219006819840134987948),(166,594281042293027106009832898692),(167,999917328870793351),(168,131951932645510),(169,846763051340316785),(171,7896026165962896482324),(172,477417847942021149),(173,34155991786301098239123509),(174,68725651234869),(176,123159731699808),(178,515036255462052825211459403909),(180,1139536065151549495),(182,633901773675297424381071032373),(183,1080995317242536077),(184,67102393426981796078215221),(185,8523395679382481068085),(186,73752813870670235114504354),(188,17614360195764928077464281604348329988),(191,68723436593172),(192,14161658060),(196,1946337297),(199,1116972981668618360),(200,68725986533393),(205,62128917037073),(211,20771479608895618989079653222183116804),(212,9187446911695267307552),(213,138554573168781),(214,136904230830134),(215,16711868564),(216,562984041973194773),(217,508963389520404559),(218,132506252337312),(219,42041703719476843025592538348505186357),(222,563017027187785773),(223,1315079681447600132),(224,1315106069726666756),(225,1315106070263537668),(226,8781695141208056848439),(227,11611185285),(228,15369347237),(229,1085495069047840807),(230,15369281588),(231,1393940870584299983679428142381370126870364188),(232,8449410521610939695156),(233,9002979495150380785797),(234,9298240000213001871408),(235,4949482417293151709350253110329506),(236,594281042514388034894817583236),(237,80273342496888),(241,1324087980348203014),(242,131956026753228),(243,12282355879),(244,139103590686925),(245,15503581351),(246,846774597487591476),(247,136354877808745),(248,15503515783),(249,1499188),(250,132506655170733),(251,9445804944510892015668),(252,16175145189),(253,8892375605650045722679),(254,15503646887),(255,1035927981531652230),(256,76170628445260264808480821),(257,1085494518890553506),(258,15033663521),(259,8892362086051044433972),(260,2515281263460538589216845594886172),(261,534827880072579826467100614709),(262,2271904729733100517136004282695698),(263,53330475188253),(264,127558718603397),(265,15504023685),(266,981903479848280197),(268,139103724904610),(269,7181353014),(270,2039991),(271,309514329667076999896671682592),(273,138555177050236),(274,139104597450813),(275,132506655137954),(276,136903559659574),(278,71939646596769812619755668),(279,75566719199019677915766967),(280,132506252312766),(281,102266259734690),(284,8892362064610836152372),(286,544992186538917895),(288,9003042551046614450309),(289,138555176222816),(290,7315234848),(292,139104932839586),(295,604183958513249633633201004692),(296,9224444011227525922902),(297,8486502191234995904659),(298,279806487847933670800413138950),(299,2039860),(302,16175145191),(305,468430990793367584),(308,61026586763311),(309,633901169101671124379312455842),(310,1080932088410931287),(312,170159794802595731748581825158964991852550),(313,11074052148),(314,140753596244151),(315,562982942327283732),(316,131957436235919),(319,7305734894393895223431),(321,14905446627756126642193),(325,11879702673),(326,132503634845858),(328,11879686289),(329,16174686381),(330,11611185204),(331,16174686353),(332,16712016101),(333,26296165952681512649531396),(341,77380587633869427754860754),(342,12550823988),(343,12013690932),(346,1013423728363749521),(348,1085494519158644788),(349,100617260679318),(350,37782916828106975730901013),(351,8744788131264694026292),(355,37783433377476182540722209),(356,12013838388),(357,14905446627756126642213),(358,8707908163813708087502),(359,12684795956),(360,1139528363938881564),(361,1463717712080592900),(362,594278925750257849604185849908),(365,1139528365683712054),(368,9445768915713873600702),(370,131956362371276),(371,76473561164708684857049252),(372,1085494519158989007),(373,34156176262752334801936391),(376,9298285040065083850942),(377,68177841971287),(378,138548935098421),(380,14497120435),(381,1062975421309026468),(382,1044931881714614408),(385,2535581006945708905414632101429314),(386,604180633561462361426700157073),(387,54981420294173),(388,68725651185684),(389,495453140528324615),(390,1085493419445878836),(391,1139547611030364308),(392,76473561187228334610112674),(393,1139537163924217958),(394,1153060607929049209),(395,1139533865389334624),(396,30225580730828577084637190),(397,139104395968674),(400,72544109497576520995094580),(401,1035946675980648582),(411,16712081641),(415,563012082002665501),(416,633900866833313720423180116113),(417,9002853371271070253108),(418,4868350302393597628638938247872644),(419,277331515718263861816842534956),(420,9003029041897000099892),(421,139100905906228),(422,139100905775156),(423,6509740040),(425,1135011022429847605),(426,47834259382294),(427,262473816915476627055050080276),(428,72544035706072435863879734),(432,549702808171324465044328824902),(434,34156065568772145859969028),(443,170161456479579711635329858031830025420866),(445,3837386693622570016800),(448,8560320671284534231176),(449,51682885427238),(450,1026906485068472348),(451,6420196607112154062900),(453,563016480653418504),(455,127008962560183),(459,468430992538525751),(460,15638257893),(461,2292174757518618429041630098505756),(462,68723033874464),(463,792721505079361671),(465,1787985682753929225),(474,4169432591650964299855),(475,56630687752199),(476,98531291680774055686422596),(481,126458200178887),(482,14430027926),(484,126458200121478),(485,1044961022799544372),(487,131951194415241),(489,1139543212849553460),(490,8486515702584238031054),(491,574473698178451860763951825030),(492,779210707002597511),(493,6308945987),(498,120411020517526),(500,1139528916983324805),(502,309521583959923010061050855478),(504,15053020595190753755202),(506,563003284903133229),(508,11419163613187715116502555921700439993246915149845),(509,1085495068914720932),(510,1085490663821090912),(511,20771641868175772969816922762520969220),(512,9150233644884560773190),(513,8560081978854546145413),(515,11953958589105315053572),(517,2007092),(519,8486502191234995634310),(523,563003283292266516),(526,1040449725517127830),(529,468430991934496847),(530,136347495350324),(533,2787895339335649319449802774099251963730378756),(536,8560185563295243337863),(538,7637744768020833730696),(541,132506655146159),(542,218257487446025),(543,563000534513369133),(548,633897239760711477159113711638),(549,1139536064412590180),(552,4685647648692570395980582248620064),(553,563003284902903825),(557,76473782561602588541460497),(558,1085494519159070926),(564,1153054011127627949),(565,1000287592114184734565871312945),(567,12282208403),(568,77380144848956864352264368),(569,14496718900),(574,262470492332655769768214151186),(578,1153047963545297086),(580,140752589611168),(582,326710787595983853626409625164066079957072),(583,15436669071),(585,75566756056459235562979490),(587,14497120404),(589,563012082607071261),(591,138005085618324),(594,16443547700),(596,9003074085041039229101),(597,1139538264443338925),(600,279806487700359722059027234820),(602,2515281265576638442932658407751708),(603,279806488733480985624857493553),(605,309521886191364376528297435140),(608,1010191112170163814090788061216),(617,2150158270771006118242927549612052),(618,20771459326489643701486236180075159568),(619,33249297426088228964261943),(620,134698496884788),(621,1769950940997263366),(622,72845344589573134576918664),(623,1040455772629557383),(631,4868335443787030466444542472159367),(638,30240126795781),(640,140751314452670),(646,119860458823823),(648,33551602465288054177587206),(651,279806489213181894436265058357),(656,136905372590270),(658,309521886191364379827436355588),(662,20771337627079957926961096561200037908),(663,105784551419033653483290646),(665,279806488991775929555141001245),(667,62128917159965),(669,9445746394417134690464),(670,4868332958839897586125880188608648),(674,15436906723),(677,1026938370905677910),(679,1071984270166909111),(681,2292169807571997433253681202085894),(682,68007981018574642490704005),(685,1044962122311000199),(686,936843840786145416),(689,1062977070777794724),(691,132506655113391),(692,9194176534),(700,7637731257222756966536),(702,279806487847956193746352226308),(703,119989651124392437494104068),(705,980486294215325730432828850208),(707,132506655056055),(710,1099002567986733108),(719,396184641297983610593089519720),(720,34155991687203214269472790),(723,15503581329),(725,1135039063399112893),(726,932349587208978577),(727,73752813870665287177879604),(728,3556950021),(729,138551283908662),(730,9335137994715740520500),(731,626464763194423316907105067121),(732,12214804533),(734,118209782366374),(737,57180980633668),(740,66527634972742),(743,851275997957562420),(744,554003234286264358),(745,16845930644),(754,13429734148748914294828),(755,1139514621251829812),(756,14647012062339306545173),(767,1135039063399366828),(768,1080994217999302828),(769,1135039063399170220),(770,468429890140667909),(775,1648378493358686254),(777,53332421566486),(785,1080995317645164718),(787,32040297616812779986280454),(794,136904097587362),(799,1139529467074682932),(800,1328623470175174702),(802,56628540227631),(804,3837386691975785865248),(807,68726724984883),(809,1794205),(821,1842040974185308206),(833,118208037281844),(836,139104395567156),(838,118210654609460),(841,277329702366427932968436203586),(859,262470492037476332792856092678),(868,14942159954874275610630),(874,16711868612),(875,83019637891101),(876,468430992605569092),(898,1751936540138848260),(899,47834259308599),(901,1787965337157812228),(903,1751958533056086060),(904,1823994134176776196),(906,68726724927517),(907,3763527640491904901152),(908,67798659899040244571357978239244173341),(910,19949194611137382822494212),(920,77380587588826834210062496),(921,3252519),(922,10883876258658174255110),(927,1783483730447679532),(929,1819512527466643500),(930,1842030525603495980),(933,103915594154037),(934,8191322747111268819079),(935,65287455058447876269842492),(936,1139543211775377460),(937,8560329705974331129990),(938,783720904035377204),(939,3252549),(940,3318085),(942,3318087),(944,14942340130748496445506),(945,14610298737421724516418),(946,123709958054086),(947,14497120277),(949,100616454447133),(963,1139536060789006388),(970,391847256132943900),(979,633882727927933085959997407254),(980,3837386691972967055367),(995,6510051376),(998,8560329691126360490116),(1011,702644564997996597),(1013,33853833920188962826453008),(1017,76168673036345256067563573),(1019,67625804152854),(1020,17614360195764928077450771906454241284),(1027,85771907293237),(1029,76171182140318101745598517),(1030,563009333156831302),(1031,1040435979809603719),(1033,1126026915805282482),(1047,508963938873499696),(1052,41210936217156788667412297821262479480),(1054,1031448024357462222),(1055,139103322169506),(1056,9445818456959444689053),(1057,468429893160804397),(1060,32040223852359431087235076),(1062,508967238012510225),(1063,16980517093),(1064,1117012568181407864),(1070,309517654729616805135188066370),(1077,17181941933),(1078,3689646084756466712582),(1079,76473745037604994591277078),(1083,16980385975),(1084,32989040254996),(1086,68727060865041),(1088,1116972980930379896),(1090,468430992873742368),(1108,3173137251242355195924),(1113,68726725271643),(1118,1010196855158174857030407831584),(1120,10847144912743133528070),(1122,16175079569),(1126,56631157776466),(1127,896320791733747847),(1129,1071984270166614182),(1130,47832447057940),(1133,1787980734951243780),(1134,6509740049),(1136,51682885394454),(1141,8389484597),(1145,16980582636),(1146,53332153065504),(1148,495453140528439366),(1150,32040039506532928642973762),(1153,140754200363233),(1155,139104932921560),(1157,118761685926038),(1159,963856087936049173),(1160,8191210120283186585670),(1164,8301958157414907936913),(1165,131948576833633),(1166,30240126828564),(1167,626473226744986180251969781808),(1171,262470492037476332793191841836),(1179,62126567981073),(1180,1842020080779714564),(1184,1139532766213980314),(1185,16980385980),(1186,633901471333153050184327495877),(1188,139102717714579),(1190,62128917299232),(1193,108308875313222),(1199,32989040255012),(1208,9003029041897000100023),(1210,117661570228358),(1211,1153058409375637720),(1212,8855464076159572877366),(1214,68723168157716),(1215,62128917282848),(1216,7584096348),(1217,1026920778719633462),(1220,14496727109),(1222,140754200363223),(1223,6510067772),(1224,68725986803765),(1225,68723637919776),(1226,1139548160047677613),(1230,14905478176593018093597),(1231,9445818464106941358256),(1232,138000387637410),(1233,68723033899040),(1234,51682885550135),(1235,68727664943149),(1236,7584096350),(1238,30240126844950),(1239,8191210155471317213326),(1242,999901932352151702),(1245,130307430326404),(1251,6510313489),(1252,563009331076177940),(1253,1085494519158980814),(1254,1126017567943016582),(1255,986391683225854100),(1257,4612172464368527114300),(1259,68725651431484),(1260,16980517039),(1261,141303955292272),(1263,1260136399559208892119734373530681077569470468),(1265,47832447033364),(1272,9335097462319832473764),(1277,2292174755704676234238832385720349),(1281,1099002567986733211),(1283,134154915823637),(1284,108307264618504),(1292,47833453879334),(1294,56631627538470),(1295,137454927200439),(1296,29139205685253),(1300,68177841807427),(1301,12818284576),(1302,7583793169),(1303,62870636653085369849487502),(1305,563000534983155732),(1306,563012082338103325),(1307,68725986730013),(1311,15973728443),(1315,136905372795105),(1316,122105677222650005162295325),(1319,68727664902197),(1320,1098997070764212372),(1321,8389001245),(1324,4058752127208035762198),(1326,7674638264415596716168),(1330,14966947936),(1332,614085362838499057492575682680),(1335,11953958589105986699334),(1337,1044962122311327951),(1338,563017031214735420),(1339,1787965338097467410),(1341,7932987261437885997188),(1343,56631157776406),(1344,2535581007851001123897026340339718),(1347,1080981565830127687),(1348,56630687973398),(1349,4612194982366663966773),(1350,2147663877),(1354,4161241117),(1356,88859885128368867582066694),(1357,67102135271651103778979985),(1358,138551150108828),(1359,495453140528439334),(1361,1080990369707925609),(1362,57181383213061),(1364,8781650092566125265041),(1368,9445813951707194065046),(1369,1135007172124975158),(1374,1153043562075881634),(1375,307041169708493860410606764060),(1379,1135032458745421929),(1380,8388976657),(1381,3837377684776531107872),(1385,563007134804353069),(1389,31435871780660139377737737),(1391,1787965339640979460),(1396,139102919516317),(1397,16980476129),(1398,131951194325124),(1400,88255422209552704338296836),(1403,68727060406304),(1406,53332153065494),(1407,32040039520043727525085250),(1411,1823994134915096582),(1416,62129588469840),(1418,8302034751047790207121),(1420,140754468454511),(1421,16912310332),(1424,1135033558257049705),(1425,30239724142614),(1428,1117010915222388856),(1436,9298127387684947132540),(1440,8389361723),(1444,468430992672809039),(1446,486445941273698372),(1451,134154848600212),(1453,6912925715),(1454,495453140528414807),(1455,139104597409980),(1457,37782953708079925550268453),(1461,57181114761233),(1467,1085495069048881318),(1468,60480052568151),(1475,8892262985418631422092),(1480,6510329873),(1483,981902380337037398),(1484,68725986926624),(1485,3910993502292410744876),(1486,68723436609568),(1487,130857119236286),(1488,122060220711062),(1491,132506655170695),(1495,68723637919792),(1496,9003042552146193694926),(1503,132506655138011),(1505,136905372795095),(1506,1010196854899879905402200621122),(1507,9445818455307559731362),(1508,1080987069898653895),(1509,68725987065885),(1510,53332622442513),(1511,68726724976693),(1513,105015642783865),(1517,32040076422541273222185026),(1518,122602056712224),(1520,4612235519711314026566),(1522,62129319985231),(1523,7564011834922329342097),(1524,2535563673064743729522496907083842),(1525,16980517069),(1527,9334836216703174738065),(1531,5838733319),(1532,8389115933),(1534,563007134804754509),(1536,563012082607030325),(1540,508966138500882449),(1542,8855365009064546492550),(1543,68725852823612),(1547,68723168157732),(1557,262471701406067351385574752260),(1559,62129386864657),(1561,563003285842878496),(1562,563012082338471968),(1564,123709084868675),(1565,5839020087),(1568,1946337300),(1569,3557007382),(1570,15101255830),(1571,134154915823749),(1572,136903694893189),(1574,53329870954518),(1578,6509740052),(1579,134154915389587),(1580,123709756686490),(1581,1153054010657718447),(1585,1153058959735447774),(1586,66528037576771),(1587,1153045214162190481),(1590,5839020054),(1598,51682885484599),(1602,140753462108350),(1604,139105000063164),(1605,1153060609204142242),(1606,62129789796369),(1610,125908510998661),(1613,972895731106570390),(1614,131956697145449),(1615,68723033915428),(1617,436896996301971476),(1619,1135039063399170237),(1620,999917878962176135),(1621,1080994217999245484),(1627,9335178530957926088861),(1628,1013428677844287623),(1629,9335137996365948010660),(1631,468430990793498671),(1632,563012082741321796),(1637,2617507847),(1638,131957302001805),(1641,68723637747741),(1645,9482725463602595774642),(1648,8191210153272293859463),(1651,137454457438383),(1654,1013430327178879126),(1658,105011749855285),(1661,15235317908),(1664,30830043577577798159613956),(1671,32038674285319895036256262),(1672,508967238012510256),(1675,3691249671),(1676,15101255863),(1678,262472305979671133941301526556),(1683,119687567288493311217205314),(1684,9224444015624163000482),(1687,47832917008437),(1688,117661570228361),(1689,132506655170726),(1691,508967238012370989),(1692,1040453574143393927),(1694,51133398310982),(1696,126457663250599),(1697,53332622835741),(1698,57180846399558),(1699,55528894341140),(1700,20856405592772658254225414),(1702,47833453936695),(1703,6509723656),(1704,8389492795),(1709,7181320242),(1710,468422195371114503),(1714,56630687809591),(1719,144296838723706290810587421937615167987716),(1720,17614360195764928077464284904494039061),(1724,68723436593188),(1725,468429893093924934),(1726,139104932995279),(1728,47832446869511),(1729,132506655170758),(1732,1031446924644434117),(1738,1139537714419056815),(1744,1819512527802261548),(1746,9298172442926566744188),(1755,140753663410351),(1756,12819202210),(1757,88859885128367218314625047),(1759,68726725247029),(1761,633901471333126028036807459020),(1762,18112131092258351762118115267283402758),(1764,1819512527668027438),(1771,633892399334489998594207571990),(1776,6494042131851214160008),(1781,118478567708927282362368006),(1784,125908578574484),(1785,7674566190327542120583),(1792,62126098341920),(1798,468422195505823751),(1801,549700692219197857197966205078),(1803,10773348928149528936452),(1805,2292174757820628414903070497103876),(1806,1116993323036344440),(1812,136349106503689),(1813,9150598490336890331256),(1814,1117016417612955768),(1816,136354408792184),(1819,9445872502350774812829),(1821,9150404781666843664404),(1822,9335178535360469524668),(1823,463924093772226582),(1825,4169432591651031146543),(1827,508966138500735024),(1829,180241),(1831,16778911919),(1832,32039153918684608174850087),(1835,136349911810081),(1837,57179973926929),(1841,68726724927508),(1845,75566719199019676841803926),(1847,16644489269),(1848,1135007721545826428),(1849,76171182140333495109787796),(1850,1116971880479072316),(1854,986376289861664908),(1859,1139547057448484960),(1863,9150598458994835988540),(1868,122609238196278),(1869,9445872513895646904477),(1875,1117024664285020265),(1881,1153054009650938018),(1884,9335137972723360481437),(1885,9445872512798148714616),(1887,53330475081745),(1890,1153060609606852813),(1896,14905478176593488027680),(1897,1044962122512392367),(1898,9150404781666373705748),(1906,163857),(1907,9150661540731338219640),(1908,1130507972356915350),(1909,9335151512112162160797),(1918,1035951067718557792),(1920,1035927977974374454),(1922,1026943868463816800),(1926,1080963974248079414),(1940,1139536614974398628),(1943,3557031941),(1944,125908712800453),(1947,57180443664405),(1949,139103120875677),(1953,134155117199508),(1956,391843407708028957),(1957,436896996302168093),(1966,29139205857288),(1967,57181114777617),(1976,77375089842022193840971798),(1983,139103723774005),(1989,14647012048045118373892),(1990,4095654600562530762796),(1991,1080987069898670277),(1992,14905478176593353826336),(1999,1152978686124417079),(2001,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c4be81371321 0x4d400a85f50ca2 0x2b1c146859102e6 0x8cc0fa89830636) (w 0xc2b38611147e 0x3c14009801f00c2 0x159c51f823303ea 0x7c001861100c2)) (q (w 0x7ac2d740eb8026 0x4c69985430572 0xe140558f04826b 0x28fc11982950162) (w 0x102c09a8ac70ace 0x164400f861101d6 0xc6c23f800500c2 0x2ce200fc0130006))) (q (q (w 0x124c5cf8ee90422 0xc6c115861903ce 0x3252030c01303f2 0x14fc2b840b181da) (w 0x1bb4158860719b6 0x2f1c03089a10466 0x1a2c001847f17a6 0xd1c5e740618026)) (q (w 0x17bc25440eb842e 0x22bc34581f900c2 0x22e41b0853f0a82 0xea41b580030636) (w 0x4c23f81110196 0x1f6c5b5802e80c3 0x12ec2a4854d06c2 0x5fc3518bcf005a)))) (q (q (q (w 0x9841ce8b9b1af2 0xccc055837f06f2 0x18940c3836b05ae 0x128416b821b0006) (w 0x1a4425e80090752 0x11fc065848f0306 0xbe030811106d6 0xd845cd85410a49)) (q (w 0x22a4070839d1222 0x2264199826306f2 0x60c0c38061005e 0x12f41d4848f0012) (w 0x1a441b581110196 0x86c001862508fe 0x161c250801f05ae 0x3502017c01f0006))) (q (q (w 0x168c06440618c2e 0xc6c3128b211dfa 0x7c16b821b0006 0x4de009802f0942) (w 0x2e7c1ad899101a1 0x18440fe85890016 0xc6c0178591026e 0x7cc009801f0006)) (q (w 0x5ac242400b803e 0x7e37c8489188a 0x7c017c0130405 0xe001800b003f) (w 0x20fa005c68b0481 0x3cc408940d18026 0xe28d8002826f 0x2ea0b3c1fd16ed))))) (q (q (q (q (w 0x2ee0ce84dd0a1a 0x137405d84630029 0x1d741dc416b852e 0x2146dc813082e7) (w 0x5aa098c01300fe 0x1ebc034816b833a 0x21420bbcee5024e 0x146c5748ce701e6)) (q (w 0x4c2a18a730d4e 0x8cc4b881e482f7 0x12ac3428ed301e6 0x3ce009854314e6) (w 0x4c18d8beb01a9 0x7ae5e687c283cf 0x34443e1827d0609 0x2ca42078017109a))) (q (q (w 0x146c32981e507d2 0x231c34388b70c12 0x26ec5ab42038842 0x32dc0a883e90bee) (w 0x194c0968d3903ca 0x1a1c28f82030a36 0x4c21086a708fe 0x3a9c0bd81ee8407)) (q (w 0x1acc55f82030b22 0x231c43f88bf027e 0x29cc0db417b83ce 0x8461cc82038a86) (w 0x7942db80a90f85 0x4c06a88c70ca6 0x3a9c10181ee842f 0x11fc16b82170b22)))) (q (q (q (w 0x2e82101c0d5118e 0xea45ab8c9514f6 0x4c1f18d450056 0x22dc5a688ac8057) (w 0x21fc359802a842f 0x3b42015c40501aa 0x5ce1f1845502e6 0x3c0f28c0d1281)) (q (w 0xd6c37681d90c3a 0xac10b856b02e6 0x11fc45f86870942 0x80c43080d50d4e) (w 0x5ec202840d0822 0xae0cc81e7118e 0x164475380f303dd 0x104410188610056))) (q (q (w 0x79c463817b080a 0x6644a688c68057 0x163c259814c81e7 0x1b6c17786770566) (w 0x42e0fe81d90216 0x79c01584d101e5 0xaaa079c1450057 0x276c35382e51d8a)) (q (w 0x131c31a847f0d66 0x87442f41458026 0x66400981a8829b 0xae01580f3028a) (w 0xdfa079c07504fd 0x3ec3884145896e 0x31347c88f2f01ee 0x2d7a0b9c1930662)))))) (q (q (q (q (q (w 0x8843a583f70c02 0xdac311822f00ba 0x5ee3538a1f0872 0x5d403b82910805) (w 0x169c085857b0b02 0xdac50f817b03fa 0x22fc0b988610196 0x28b43e186a710fe)) (q (w 0x231c28d8c8b0662 0x2b20b9c0130fc6 0x23f421484210dae 0x146c43f88bf1a86) (w 0x12843f188c708aa 0x5cc28d821103ce 0x2da056c47f03ce 0x2d7c1fb804b1792))) (q (q (w 0xa2c02e83cf001e 0x8bc129840f0e96 0xdac088848f0c46 0x1763538a1f0872) (w 0xdac02e82130215 0x322c0b980ad0196 0x147c51687c30a36 0x231c23f87e30662)) (q (w 0x242a02ec01303ce 0x17462384990fce 0x6da02ec68708fe 0x11fc28d8a7303ae) (w 0x150c25580130a86 0x231c2c881ef1d4e 0x1394343805d03ce 0x17601587e309d6)))) (q (q (q (w 0x31243f388070645 0xd423f84c7035e 0x16f2015c02b00ba 0x199c3368a1f00c2) (w 0x28245ab405d8a36 0x1f0c714845700ba 0x123c0c18149033a 0xdac08880cb0752)) (q (w 0x1f8c737847f0a36 0x17601588cb09da 0x974308854f1cdd 0x3a9c3a7405d80ba) (w 0x39ba030c68b115a 0x147c02e870304ea 0x21e41ac405d8056 0x14642898f31043a))) (q (q (w 0x1b541c98635006a 0x4c19981af01ae 0x2b44d488c8815b 0x2b6009863509ea) (w 0xd74142802d1add 0xdfc322895f12fa 0xb615083331322 0xae01580ad00b9)) (q (w 0x21e43e7851302ed 0x6bc10e80d70332 0x17400983330c6a 0x2632056c4ed0056) (w 0x2b419b862513b6 0x3622015c05d0056 0x146c096405d8a32 0x1bbc76282e4815b))))) (q (q (q (q (w 0xaac00986a70492 0x32e23f86a70dde 0x582085c3371785 0xac00986350a12) (w 0x36e404c8148825b 0x6744da87f30466 0x119c00a40998026 0x8743e7414988c2)) (q (w 0x5ee06888a082e7 0x12620d4c12d0056 0x7c0a888c700c2 0x6a446583331972) (w 0xac450847f098a 0x1fc0ed4061825a 0xf3c0d1843509de 0x2f404380148353))) (q (q (w 0xf3c0d18e2b0352 0x6a603a8020817b 0x6d437c88410029 0x7c45041af833e) (w 0x3b520dac12d0056 0x6de3f180df1a32 0x3a3c29a8e2b1ce9 0x21e4430811119da)) (q (w 0x14243f180df0662 0x231c01588a100c2 0x2284262812d036a 0x398a015c12d0056) (w 0xa2c6f040618bae 0xeb41d986b68223 0x65e0cb81ea825b 0x6d627f85051079)))) (q (q (q (w 0x11fc26280b114d1 0x75e20b88ca8163 0x231c0ecc02b1301 0xc6c0eb41db9142) (w 0x4c3f180df0a36 0x2e1a0f2c1db1142 0x1dc00a8b290262 0x194c0ce80bb0172)) (q (w 0x1f0c27a8443052e 0xac4e385270a56 0x232c18480d70332 0x794450802b03ce) (w 0x4c11940bb83b6 0x76e00989a08263 0x179a0f2c0130b9d 0x4c55e42038026))) (q (q (w 0x85e0098d288423 0x1d5210dc0130ea1 0x4c709422b8026 0x8ce0098e36845f) (w 0x3ae2120c0131535 0x4c10c42538026 0x9660098e9a8433 0x36e212fc01317dd)) (q (w 0x4c64542758026 0x5d6009817484ff 0xe1a057c013015d 0x4c124428f8026) (w 0xa760098eea8493 0xc42153c0131d65 0x4c14642ab8026 0x9ae009826a851b))))))) (q (q (q (q (q (q (w 0x16d2113c013044d 0x4c10342b18026 0x6de0db80ba8027 0x38ea103c0d10175) (w 0x6d424c80b101ae 0x131423f83330d16 0x300445640b18176 0x6dc10388cb0162)) (q (w 0x2ea058c02b118e 0x2ec200fc0b1003e 0x2c623f8c9b07ca 0x216205dc4c7003d) (w 0xa644bb41b5843a 0x2ec065801e836f 0xccc5038a328197 0x764464847f0d02))) (q (q (w 0x7c05d802b0196 0xccc0c38a2a8057 0x141c37b853b05c2 0x90c01a816107aa) (w 0x2ec01580cb08fe 0x7e00f810b003e 0x2144073812f1231 0xec3f9402b817a)) (q (w 0x202c1d282fb049e 0xee345815115da 0x36c7d1843d1ab9 0x2bf469388d507e2) (w 0x2ee07f84550a46 0x32e2918a771a4d 0x127a073c0391be1 0x13a405d410b8cce)))) (q (q (q (w 0xe8c1ef40bb89ee 0x5860cb87c2825f 0x5120cbc2f90575 0x3fc0cc8c3515fa) (w 0x232c1998b9d1866 0x231c45f887f1efe 0x7c44988610332 0x13dc25a8980828b)) (q (w 0x21fc53f83af1886 0x3fc45b8e3f117e 0x7c0f7889310c2 0x22dc0168145118e) (w 0x22fc43f8861028a 0x5420a2c199118e 0x1ba4339810b101e 0x4820ecc4f506d6))) (q (q (w 0x76429442079f46 0x231c22a84ed0fc6 0x231c266897f0332 0x147c38181450332) (w 0x7c4498f7f1196 0x24e438c4145916e 0x3e40938071087a 0x66406f8c4309d6)) (q (w 0x13dc27c84b483b3 0x22fc43f81d90a52 0x11542b581ef0332 0x260400f8893075e) (w 0x1bc103424f918e 0x30cc57e83df07e2 0x353a103c3af0332 0x349c1f8843d1f46))))) (q (q (q (q (w 0xace0cc8c3309f2 0x81c07e80f90a52 0x21fc22a824f186a 0x66400f8893117e) (w 0x5142b588c703de 0x327c57b8848828b 0x1cfa127c2a1117e 0x93c64f81bb14ee)) (q (w 0x3845ce88bf10fe 0xd7c150812101b6 0x7c44980ff1326 0x124420f424f90c2) (w 0xac14882010bfe 0x52442880870072 0xd4c1258a2e8057 0x28fc22083bf02a6))) (q (q (w 0x2c54015861d0136 0x93c0ca87c30292 0x67c28788b7118e 0x40446586531142) (w 0x22dc7bf80ff028a 0xe600f889310c2 0x8cc0f486531dcd 0x3fc62181690fc6)) (q (w 0x9d4642801f1126 0x25f2119c6f310d6 0x303c27d877d09b6 0x23c125c3b70666) (w 0x52429a802b0842 0x21fc12781950f86 0x232c0cf88c701fe 0x228400f889310c2)))) (q (q (q (w 0x143c07f81010ca6 0x224c43080390466 0xae0a288a1003e 0xe601581451d0d) (w 0x39c01d84df10a1 0x2f43e1408f8a86 0x39e463827d050e 0x1f8c23786531346)) (q (w 0x5c2080c12101be 0xec047810d0126 0x143c1b580390a86 0x11bc0a288a1030e) (w 0x1f0c72b86530056 0x20c428408f832a 0x85c120861d1c3a 0x2f414885ff03b6))) (q (q (w 0x1f0c0a4808f0b4e 0x395c0ca846f0ca6 0x228428780390056 0x5144508101028a) (w 0x20e01c88cb0056 0x150c0fe83990b11 0x20e04188b6811f 0x60c0498975071d)) (q (w 0x28b43e181a1056a 0x232c199801f118e 0x143c015836b0072 0x274a05ec1451142) (w 0x18406b849d0726 0x7f4177866d0cf2 0x2f44568ea70bae 0x231c04180f506d6)))))) (q (q (q (q (q (w 0xe446583330056 0x39c1bf4083916e 0x310c3f183331142 0xe9467d803a817b) (w 0x1f0c41c800f01da 0x67c32980bd032a 0x232c62187e308de 0x2f6450850f0ad6)) (q (w 0x524428803f0a69 0x68415a8e6b0d5a 0x11bc01d403f8a1e 0x60c72b866f0126) (w 0x2f407a803f1cd6 0x684287802b06d6 0x7bc44983af0802 0x7c01c80830ad6))) (q (q (w 0xee0a288a1118e 0x3b403f805b0fe5 0x143c32988390292 0x1c543f1403f8342) (w 0xec45685d7007e 0xe446583af0802 0x15ac0f7801f1126 0x228401588c70106)) (q (w 0x2fac75d402b828a 0x3fc430802b0de2 0x75c00f88931886 0x38c414e403981be) (w 0xee465868717d6 0x25f407f83f91325 0x224c0cc8c330666 0xfe43f88bf003e)))) (q (q (q (w 0x20e034816b1c51 0xe43f18653069e 0xaca05ec02b1142 0x22fc43f80e79732) (w 0x3b60cc801f1126 0x3b40b0818f02d5 0x11bc05e80fd01f2 0xec329803f10c2)) (q (w 0x228401580390fc6 0x273201cc01f1126 0x162446988cf0cde 0x7f401dc36b16ee) (w 0x2f632981ae807f 0x8c2076c0390056 0x40637c836b1082 0x5163f18e571eb9))) (q (q (w 0x51401c850f01d9 0x3b44628e2881db 0x11b2015c0390056 0x71c21a80450742) (w 0xe6148805b0102 0xdfa022c13b0261 0x16e19989930506 0x310a040c50f0201)) (q (w 0x87401540ed81fe 0x216c0ec89808203 0x217a09dc0051e92 0xac008813b1e92) (w 0x4ee0c68101003e 0x5162cd83af10dd 0x3fc3e7836b02d9 0x1f84377867d028a))))) (q (q (q (q (w 0x7c00880350fb6 0x6b209dc13b0056 0x4ec0a2c7d701da 0x4ee015801f0022) (w 0x7c44881411129 0x218a0b0c13b1e96 0x4ec0b0885f0282 0x2ec29541618202)) (q (w 0x11543ee87d114fe 0xd43ed859b01fe 0x7c3ea81730332 0x5843f287e10056) (w 0x51444340bb8276 0x2ee05d802b003e 0x1bdc028814918cd 0xcc400f815680a3))) (q (q (w 0x132c028413b81be 0xcc446a8a2d0f5e 0x4ec015818b01be 0x3b442f40518176) (w 0x40400f80511122 0x5a414c890680a3 0x90c10e87cf0996 0x2ec015801f0a3e)) (q (w 0x82c3ec40ed80a2 0x132c19986f7036e 0x1f3c01a87db0b36 0x2ec076802b043a) (w 0x2252028c0510fc2 0x2f7412440118022 0x226445c819908aa 0x2c6431840bb806a)))) (q (q (q (w 0x23cc12c85d506da 0x166c22a86a70dde 0x3b601580510176 0x92442a84f51349) (w 0x2ec076821d075e 0x3b600f802b0022 0x444375816f012d 0x84413a81530516)) (q (w 0x4060ce865306a6 0x540a884130939 0x15741488435073e 0x19c43578101010a) (w 0x2160ce86530682 0x44404b816f04f5 0x9d44d781310516 0x6741ec8093033a))) (q (q (w 0xf401c8098812f 0x315c0108115092e 0x25c34c8151033a 0x1cc32987c5010a) (w 0xf7c0ee84f500d2 0x218c07f8a1914fe 0x166c1d78681006a 0x7c00880bb08aa)) (q (w 0xac076824300a2 0x233201ec02b043a 0x28c655849d08ee 0x34bc090835b01ae) (w 0x924479886b09ea 0xd445a80ff13b6 0x5340cc88c90cfa 0xf400f8011113e)))))))) (q (q (q (q (q (q (q (w 0x554398403d8056 0x132c37e81b701c6 0xac1118051061e 0x2194016403d807a) (w 0x222c1148199111a 0xac00f803d006a 0x2161998f90805b 0x6d204cc10d0041)) (q (w 0x22c461a8761010a 0xf4015803510e2 0xb427c84f70332 0x3e407e82b2810b) (w 0x87400240a3840e 0x115461a88eb0146 0x66401e802b0b36 0x6644a6802d010a))) (q (q (w 0x34bc30484d6805b 0x166c1d788690496 0xf40d680351132 0xac016801f110e) (w 0xebc4d281ac810b 0xac01a8899010a 0xb6016801f110e 0x1c2c15983f50e7d)) (q (w 0x19145ce80e101b6 0xccc15088d51a2e 0x22ec01e814d0332 0x22440158035116a) (w 0x53201ec87b003e 0x22d4543803d134a 0x7c448802b006a 0x802016c02d113e)))) (q (q (q (w 0x30c016403d8aba 0x5aa016c02b00a2 0x14603b807f1cfa 0x7c015897d0021) (w 0x118c28e8aa8810b 0x2e41e480150c2e 0x1ed40b5819d00ea 0x36c329871100b6)) (q (w 0x21406b890f01c2 0x221c42981991a2e 0xcdc37a8903043a 0xd44468865005a) (w 0x46015801f0022 0x3fc57e8c330119 0xd603b81a8803f 0x1402028c0510041))) (q (q (w 0xb4697835b1afa 0xb45f5802b0022 0x1cc0b587c480b7 0x3fc329812500d2) (w 0x16c12187e50332 0x3fc0158c43005a 0x23ac00f405b8022 0x140cc8d171f46)) (q (w 0x5ac3db401f8022 0x194c092806900e6 0x1de06f87d701fe 0x5430b84630ca9) (w 0x28432982970172 0x7c3eb8077030e 0xcdc4be80d701be 0x16c0158011005a))))) (q (q (q (q (w 0x3a64340827e803f 0xac016886317d6 0x3f4073405b803e 0x1de0cc8c5501f2) (w 0x542e985f508e1 0x36dc10885210dd2 0x37c3e78cf50ca6 0x844149807701ae)) (q (w 0xcdc00884f51b6e 0xb4015885b000a 0x2160cc817680ef 0x194c0428fa30981) (w 0x2fdc5e584e90f9e 0x16c61980770a4e 0x7c42a885b0332 0x460088005005a))) (q (q (w 0xac0168337148d 0x1bd4015821d0022 0x15d2008c02d0056 0x254c2b1401f84ce) (w 0x11a40e485ef0886 0x189c09e402b875e 0x345c16b80050e7e 0x16e03783de805b)) (q (w 0x19e440740778766 0x345c27a842a810b 0x1a9c22a8c65129a 0x442d2815b0052) (w 0x4400182db0332 0x154c029805a811b 0x3fc06d82e30b42 0x2254150815b0256)))) (q (q (q (w 0x1694001808d10c6 0x16e008845518ca 0x169c04b815104bd 0x13d462b83cf0ca6) (w 0x116c4a687d50f6a 0x1a1c0fe81990ed6 0xc353807d0626 0x442d2891b00b6)) (q (w 0x49c0388e1a811b 0x4463280df189a 0xea41c788ae8147 0x28c1048d4508a2) (w 0x31942d2897f11ea 0x6640fe801108aa 0x16c04688b9112a 0x246c3488003099a))) (q (q (w 0x214a02dc0110b4a 0x16946328003000e 0x3d7a003c0110d66 0x1a046c8dd094e) (w 0x169448d8c65016a 0x65a003c01100b6 0x170c10a839300da 0x23f40fe86530842)) (q (w 0x44001888b0faa 0x1a4400184cd016a 0x28dc2d2891b18ca 0x138c4a68b99000e) (w 0x1e02d801112fe 0xbc404b81510215 0x664003405b8ca6 0x34040cc8cca800f)))))) (q (q (q (q (q (w 0xb8c07080db04ca 0xa8409580ff1a5e 0x3245fb8270812f 0x22ec43d81d5073a) (w 0x4446480031122 0x224403e80970332 0x44001800710f6 0x2d618988b8800f)) (q (w 0x5fa05cc2d10fc9 0x2140a840bb8ece 0x203a042c497092a 0x125c04281510cda) (w 0xc941b7891e810b 0x1a9c34385170962 0xc42988950052 0x167422a807718ca))) (q (q (w 0x351410440298022 0x16741d783b50146 0x444bf845518ca 0x287c0ce848c8147) (w 0x1ed44a483cf0ad6 0x1a1c0ac845b0172 0x28c44a80290d4e 0xc266894d09ea)) (q (w 0x1154632891b0d22 0x66400880070b3a 0xa413688908053 0xc62014c0110006) (w 0x34dc47c86610d76 0xeb43048be50086 0x25344bf84e311fa 0x115403b891b1732)))) (q (q (q (w 0x21940cc80110b3a 0x319418140439122 0x28e1d780110b3a 0x1d5c1d18a21080d) (w 0x23d461987630d26 0xebc008859d1732 0x28c43d81990146 0x246c00180290086)) (q (w 0x1e00880070b3a 0x4c42ae85791f1d 0x6741e783010176 0x1edc5cd85a708de) (w 0x28b41bc87d704c2 0xccc0ac89a3073a 0x21a444d871710aa 0xc18b88a3110e))) (q (q (w 0xa644c8011113e 0x111c227847917b5 0x14c1ef8707095e 0x36c08e89ad04ca) (w 0x169409580ff1a5e 0x104c6f940438022 0x85404380850042 0xf3c02d851d14ca)) (q (w 0x284329846f06d6 0x10c42a81fd040a 0x1a442668029030e 0x221c434889b113e) (w 0x22640088003062e 0x2f841f84029800e 0x3e8c3fb8be508f2 0x3fc46a805f0e0e))))) (q (q (q (q (w 0xebc00885a51a2e 0x35441758a8080b7 0x98c1bc8b9b0546 0x16c19989a3073a) (w 0xc5c45188691136 0xc44383af16b6 0x16e008889f0b4a 0x1fdc5f2847906ed)) (q (w 0x3fc02f870714fe 0x2161d780110b4a 0x21e1d787a714fd 0xf0c10a80f30041) (w 0xdac04380f50b5a 0x814381865308de 0x1a44266805b030e 0xebc61787b70ad6))) (q (q (w 0xa404288550b4a 0xc44383171146 0x4444f889b10d2 0x39442b94007800e) (w 0x3bc1ef40298ae2 0x21e082812480b7 0x4400182191129 0xaec109806c8143)) (q (w 0xb042eb829f1112 0x214c0fe83331cc6 0x284008800312fa 0x3842be40a3800e) (w 0xe6c31b40bb81b6 0xdcc35086b51c8e 0xd7c0d380bb058e 0x169415081b1182e)))) (q (q (q (w 0xccc06f80e10022 0x1fcc03f806c8177 0x11bc1e7855d0482 0x1ed40a480bb10a6) (w 0x2194446851f0066 0x143c359806d8006 0x44329819f01ae 0x28400180a3121e)) (q (w 0xc44580070022 0x21dc42940a18022 0x22544a1832510f2 0xa2051c0110006) (w 0x14b45d782810c52 0x398c16085dd0cc2 0x22342d2833312fa 0x44051817f0006))) (q (q (w 0x14e2014c0a1000e 0x1bcc2878f3b0292 0x175405487b50346 0xc2d2889515d6) (w 0x35c03640a18022 0x194c28780a10d66 0xc487819f0022 0xa600380110052)) (q (w 0x172407f8c6d0109 0x1c5a036c011075e 0x111c1ef40438086 0xe2c68e83ab010b) (w 0x10f43ba40a18b4a 0x36fc35084f10142 0x2a2c2eb8a75072a 0x28619980110b4a))))))) (q (q (q (q (q (q (w 0x2ff415e880d1a39 0x16942a085d70366 0x28e00883af0b92 0x39c205dc2d3080d) (w 0xf3c2ae82410aaa 0x194c287846f0292 0x3b9417a87c5033e 0x1f4003812b10c6)) (q (w 0x902061c0110052 0xf3c2ae801d1ce2 0x143c329846f0292 0xc1c05c839710c6) (w 0x1f4250851f115e 0x3f468740e38022 0xd5c56d83270246 0x287430583971a8e))) (q (q (w 0x147c071854116f2 0x30bc3e28a2905e6 0x4403e85a5075e 0x30e01480070186) (w 0x24dc19783271f19 0x16940ca8a2d191a 0x1fc73840e38022 0xf3c2ae82410fe6)) (q (w 0x143c329846f0292 0x38c3e280e78346 0x1f428f804310c6 0x2e406b8a2905e6) (w 0x1c00884a101be 0x218a076c0290186 0x1f428f839701ce 0xebc61787c50022)))) (q (q (q (w 0x35c06f80b901da 0x169425080070186 0x30e008802900fa 0x39e42c808910ad) (w 0x1f62076c3070fb5 0x17540768089060e 0x19740dc8a750d7e 0x3b619982c1058a)) (q (w 0x1ee2079cee50f75 0x3b9416285d5013e 0x3cc03083331cc6 0x7404c824080c3) (w 0x11bc0a483cf0aba 0x27e452850f0ca6 0x4ac42c8e630bae 0x175c0dc80e681e7))) (q (q (w 0xccc73182c50baa 0x5d4148838081f3 0x34c400b83450902 0xe3c3a98ed30c3a) (w 0x1a2c1098399011e 0x80200bc1fd0a86 0x524407855d02a2 0x194c1b58067079e)) (q (w 0xccc1608027053e 0x29c008813f00fa 0xdac6708152811f 0x40619281a30a1e) (w 0x5c04785d71392 0x3b403080f301f2 0xa425080070256 0x11643de40618186))))) (q (q (q (q (w 0x28b43d2408f9622 0x38c3d740ed8666 0x3e607187ba81e7 0xe6401084df0599) (w 0x194c23785430426 0x2840cf87b91016 0x3b407980f901c6 0x44475804300fa)) (q (w 0x280c09840e38a3e 0x2c54245809b015e 0x5242af82cd0392 0x150c345839901ce) (w 0x202c28785a70ca6 0x1f3c05081a310ae 0x23ac021807d10b2 0x1f62021c51f0022))) (q (q (w 0x12843ed80170142 0x28404f409b91d6 0x27e28f809b11d6 0x19c1e781490079) (w 0x5c05080270ca6 0x29c021809b013e 0x36c79b88eb01c6 0x147c03080d701be)) (q (w 0x1f425085a5000e 0x9e06180110052 0x34f468e80ef0109 0x29d45f086c1060e) (w 0xccc287836b1222 0x1b45ad80f30f62 0xebc61785c90a3e 0x347201ec0110b4a)))) (q (q (q (w 0x176c69e866117ca 0x172473183090582 0xccc021c011075e 0x18245f08d1c80c3) (w 0x29643fb8c0f13ae 0x17242d28a7f1512 0x2ea033c011075e 0x38403380858232)) (q (w 0x4fc030c0a100c2 0x169400283330272 0xebc2e4806d16b6 0x175c183406d8022) (w 0x18204dc0df1392 0x1694199809b0fa2 0x441d785c916b6 0x1b4080804280c3))) (q (q (w 0x73a021c13f0a3e 0x18243058be1065a 0x1fdc033866308f2 0x17242d28a8914b2) (w 0x212033c011075e 0x19c02180e10146 0xebc00885a50a3e 0x13d458a4043827e)) (q (w 0x10c0048c3907b6 0x147c348803d00c2 0x30c0088029000e 0x34e40104009804e) (w 0xa60018010804f 0x3d42788c0f11c1 0x383400682bb0eee 0x327445586050a9a)))))) (q (q (q (q (q (w 0xa940dc81fd0112 0x1754208829f0cc6 0x398c16082c510be 0x18c45a812b0612) (w 0x2324199887b1176 0xf72006c01100fa 0x293c64e88ab0a9a 0x202c3fb806f0112)) (q (w 0x6e40cf80531a02 0x3fc60b89ad0206 0x1f44648333116a 0x21ec45d80630fc2) (w 0x3406d80e101ae 0x2401488910022 0x1aa01ec0070a3e 0x11c0ca8ac910da))) (q (q (w 0xe6400b87530f82 0x22ec43d88ab0a86 0x224403e88c90666 0x13c200bc1fd0022) (w 0x5743bd8b6308f2 0x24e41518d79179e 0x1cc725806b0716 0xccc0088063032a)) (q (w 0x8bc03f80988087 0xf3c0a4855d0fe6 0x11e287819f0b4e 0x11c3e08ac90085) (w 0x217c00b846f0ca6 0x35c07080db007a 0x147c03187e1001a 0x232445a88bb10f6)))) (q (q (q (w 0xa4448800700fa 0x2242006c0110012 0x4400480178006 0x1dd4211812e807b) (w 0x104469e84f11a3a 0x143c4888a4f0d82 0x18c199885f06d6 0x1f41d788c9072e)) (q (w 0x21ec003851f007a 0x342ce80091176 0x16e400840078022 0x3606688948013) (w 0x214a01ec0031115 0xc00640438006 0x1a1c155400d8022 0xf412e8029112a))) (q (q (w 0x2600380090022 0x2252014c0031119 0x28a404b40478006 0x233c4e640538022) (w 0x1624469866f0b66 0x14c43181fd02ce 0x128405a825d0c22 0x89c45140538022)) (q (w 0x128403e80b500a6 0x2600880070012 0x2d8a016c4fd0059 0xd7c016405388fa) (w 0x8dc4c888eb06ba 0x6641998c170f8e 0xc308803a805b 0x974016804303fa))))) (q (q (q (q (w 0x221a01dc011007a 0x4401d80618006 0x1c008803d044e 0x19d424c403b8012) (w 0x4ac0e280d70cd2 0x236a033c61104ba 0x38406d89390196 0x134c1f8821f0ec6)) (q (w 0x66461988f51732 0x23ac19988711132 0x9425183dc80d7 0x3cdc4c48b631856) (w 0x57479780d701b6 0xa8c0bf8d79179e 0x32413085a31736 0x30cc47a839d1732))) (q (q (w 0x66401689910f8e 0xb600888eb0666 0xb4033803f10a9 0x1334035825d0c22) (w 0x4400386250d22 0xb601d84a10012 0x18c28780bd0fb5 0x1c016822710e2)) (q (w 0x35c2004c00911d6 0x14c075402d8542 0x35e45e7815d09c6 0x119400d403b8546) (w 0x179427186bc8037 0x2a7c5cc878b025a 0x45c56f85d10aee 0x1fe40bc81df04d2)))) (q (q (q (w 0x36c07080110b3a 0x1dc6e2403f8542 0x104401d84450db2 0xcb46bc8bcf02ba) (w 0x36c008859d007e 0x109c537403b8542 0x3e8c2b8875b07e2 0x13a40dd87a9025a)) (q (w 0x10fc4af86590d42 0x167401d833b037a 0x2a6201dc2a10022 0x894454403f8e66) (w 0x42029c1990d0e 0x21dc021406787fa 0x11c0298067001a 0x1f52029c0070022))) (q (q (w 0x1ae00188870102 0x28cc021841109aa 0x14c199897d1cc6 0x1674003862500c6) (w 0x440048ee50052 0x1b6001886480a7 0x257c3e382cb131d 0x66468b87111b92)) (q (w 0xa84006864500ce 0x36008806d0052 0xdac1298e3d04a1 0xc3ea86a717d6) (w 0x36c00680430d0e 0x1b4031804701c2 0x21a006c0110052 0xe74442823d004a))))))))) (q (q (q (q (q (q (q (q (w 0x66401d80c90f8e 0xa419980db01c2 0xee008859d00da 0x13c4204840d07c1) (w 0x7843508fa30ef6 0xb44d681bd087e 0xffc1ae8117023a 0x167415086450362)) (q (w 0x36c070801100c6 0xb40358042805b 0x18c029800d0076 0x1c312802900da) (w 0x228a006c0110012 0xb6c431402d80fa 0x15043968e168077 0x1c456d87110cc2))) (q (q (w 0x2354090812701fa 0x14e0088b5b0b3a 0x1c143ac806f080d 0x1442033c7270e5a) (w 0x2d742ba8a89009e 0x70416186610cc6 0x441d785c90b3a 0x16c411f8178809f)) (q (w 0x2d6c07f891d10f2 0x440bf83af0b92 0x2d74288857480d7 0xb14161833b0cc2) (w 0x403883dd0062 0x5fc1d785c90b3a 0xcec13b40018022 0xfb40008067009e)))) (q (q (q (w 0x16741d7817f00d6 0x14a000c01116b6 0x20401d404f8332 0xb40318397018a) (w 0x12843128001009e 0x441d785c90b3a 0x11e45a4820c8003 0x1c1c53f8a59197e)) (q (w 0x167407f8d2f00be 0x13e0088b5b075e 0x11e4216801f0419 0x29fc5448a590cbe) (w 0x445ad83af0b3a 0x21426d8dea803f 0x384027801f01fa 0x16741d786250002))) (q (q (w 0x99c32040018022 0x31b45ae85751b76 0x41f583891876 0x1c312800d075e) (w 0x600880090b3a 0x82003c0031111 0x3cc464a805d029e 0xbcc446400988fe)) (q (w 0x461458a5c801b 0x2f1200fc0030fa9 0x89c3f0404f89d2 0x143c05e40538fb6) (w 0x142c1358c6280bf 0x18e37c845d08be 0x7d421b82750295 0x52033cd831396))))) (q (q (q (q (w 0x3cc2035c9cf17ce 0x370a036c68b1e86 0xd3464440718df2 0x41a440738002) (w 0x10ec1868f310262 0x12942a182b905d2 0x7cc01d40778002 0x2d6c309820c80ff)) (q (w 0xebc6a6835f09ae 0x20607f8afd0b3a 0x84c09a84830f99 0x2e9c6c184a503f2) (w 0x20405a80858002 0x189402384a11106 0x402384a100fe 0x23242cc8f9e810f))) (q (q (w 0x147c34880870e06 0xafc5034097808e 0x10642668ca70242 0x150c1cc80890796) (w 0x12940e68097016a 0x12840cc851f0d22 0x402380ff010e 0x402384a100fe)) (q (w 0x2d45908f9e810f 0x228c0fc86f900c6 0x25e02384a1010e 0xbf204cc599072d) (w 0xc8402bc1f100ae 0x180c653824d0092 0xe6404483cb0832 0x232404c80b50a86)))) (q (q (q (w 0x128404381cd012e 0x128403f8001008e 0x204a043c001008e 0x415780490d8e) (w 0x29bc3ac8a48812f 0x27ec41784290502 0x40f940998a6e 0x1b4c4ec82028137)) (q (w 0x17ac0fc8cbb0cde 0x404381cd094a 0x18fc33c81ec813f 0x286000811b069a) (w 0x134405080990fa9 0x26040cc84cd0a52 0x2194348851f08aa 0x1ed204cc5a500fa))) (q (q (w 0xc54516801500f6 0x250c37981e9064a 0x7342a38099110e 0x27c000807d1122) (w 0x1fc001800d010e 0x1a32006c0010006 0x124574811b0012 0x17401340098002)) (q (w 0x692013c47f074a 0x174654407b816e 0x3c4010847f0922 0x95a02ec00101d2) (w 0x34465807f8002 0x1fc15888c6810f 0x3c400540998002 0x12940588b290017)))))) (q (q (q (q (q (w 0x734004409f8002 0x10c41e240098002 0x2ca444080a504de 0x325472786ed0ab2) (w 0x17e409882750226 0x1a9c03f81cd08fe 0x3ca41728b5f0002 0x12940f68677055a)) (q (w 0x2640e680490c4a 0x9bc03d40a38002 0x1645e480190c46 0x12c13a80cf091e) (w 0xb9c4ca83c50bee 0x27c02e8b29029e 0x28c07888810a36 0x11fc25280490012))) (q (q (w 0x1a9c312851f039a 0x3403f80870132 0x16403d40098002 0x11b41e28e6b081e) (w 0x32541fb80911652 0x1fc00681370226 0x146c13a86ed04f2 0x393c376826f059e)) (q (w 0xd2c101851b04ea 0x189428f8009069a 0x21c00686a70132 0x156c44040098002) (w 0x16344f880970262 0x150c1cc80890426 0x11fc00684a50012 0x403f81cd010e)))) (q (q (q (w 0x21c006807f02f6 0x214472782028013 0x19d424081ed1e52 0x1a9c25284990cf2) (w 0x328c21240198002 0x2843f1801901ae 0x147c2668001039a 0x3446580091126)) (q (w 0x7bc1d78dd68033 0x21846ca80ff116e 0x80c0f988c71c5a 0x250c379884f03d2) (w 0x2444980191142 0x1fc000800d1196 0x2242d585648013 0x2435984a50732))) (q (q (w 0x42006c001039a 0x46c072828f079e 0x4600081a10a1e 0x1d8c39f86a1134d) (w 0xf2c02480268033 0x35240634027801a 0x12e0008b6b11ba 0x5ac02080e50351)) (q (w 0x147402587b5033a 0x345c00f8653172e 0x1400181990156 0xfec030800905ae) (w 0x40e6801703f2 0x1674042803c8083 0x9a020c0170082 0x1a32013c5430732))))) (q (q (q (q (w 0x25345cc84e30166 0xb5c00281991302 0x27400f80290b4a 0x1b202cc00108aa) (w 0x133424b88fd0842 0x1644a68b9909c6 0x7c08d81991302 0xa40308455013a)) (q (w 0x2416b80050082 0x356c3b140418002 0xa6c38e857f08f6 0x23d40928a8d00de) (w 0x6640558c551732 0x184c16b80050102 0x2402cc00101fe 0xe5c44c405d8082))) (q (q (w 0x17444f80851dfa 0x19ac7c8405d8082 0x356c1aa88bd0ec2 0x360438e82a908f6) (w 0x380461a8125151a 0x140cc80ab18aa 0x407f861305ae 0xe6430e844880db)) (q (w 0x1b4004407b8a86 0x2262043c05d0082 0x541cb8a6500f6 0x129408d8f431be2) (w 0x1ee00085a501fe 0xce468b8b071f21 0x1ec3eb820513c6 0xb5c00286b30e06)))) (q (q (q (w 0x1284266889b0c4a 0x17404380090082 0x17602f801e8083 0x1ed203dc39f0041) (w 0x21e5648003118a 0xa240c485e91dc9 0x21c04a873f0e8e 0x2c6c54a826106ba)) (q (w 0x1acc02e833914a6 0x5c00482d7000a 0x400540878082 0x2462ce83968017) (w 0x1cd4122864f1181 0x4945918d17004a 0xce40c58a5301b2 0x1402f805313c6))) (q (q (w 0x147c04880ff05ae 0x93403d40258012 0x10640d586030092 0x224109800d0796) (w 0x68445a85430732 0x1acc72587c10122 0x2407f851f039a 0x1040438001004a)) (q (w 0x1ee0a48010804b 0x67c01986530f6a 0xce00086250182 0x62c043c0791f21) (w 0xa4019801f0672 0x25600482d7000a 0x150c044800d1ce5 0x46c0e680090d66))))))) (q (q (q (q (q (q (w 0x194c03d40978002 0x67c04b87bb0133 0x1241e7859e813b 0x342ea81ab0c0e) (w 0x150c1cc8089038a 0x2743d287db0342 0x3fc72585a50d66 0x2431281cd0122)) (q (w 0x256000851f012a 0xce40c58b1b010d 0xb5c00286b3012a 0x9602080250012) (w 0x194c440805510a1 0xd0c14686830026 0x11fc25287e30236 0x7340fc83fb01aa))) (q (q (w 0x4a2020c001004a 0xd6c6d081850476 0x13b40cc820f14a6 0x130c364848f0672) (w 0x1407a80f701f6 0x1dc23f88bf05ae 0x7340fc83fb01aa 0x9446380410332)) (q (w 0x12202ac0010012 0x19444081ff153a 0x1acc0098b290986 0x35403b847f05ae) (w 0x940e681f907f6 0x4e0008009027e 0x1a471482970471 0x15409240658002)))) (q (q (q (w 0x10400980650332 0x944508025118e 0x2ac40ce84008027 0xea40a3867303a2) (w 0x1c0c07a851b078a 0x46c31280090d66 0x4012801303de 0x24c16a81828083)) (q (w 0x220428d819d1652 0x38a438e801d017e 0x484546806900de 0x189416b8005024a) (w 0x4c0cc87e30082 0x7600080251142 0x9e00081cd004d 0x6640138a350039))) (q (q (w 0x228400980090c4a 0x2ca46224013804a 0x224c00984c50016 0x20c092400b804a) (w 0x13343f1811b1e86 0x228407f81990942 0x19409240138002 0x3fc0cc8a1903ba)) (q (w 0x231c04288b7075e 0x7601288a10016 0x7bc45b83af1ee1 0x93402b8880804f) (w 0xf2c20c86030092 0xe640448213001a 0x189438180270a86 0x73400486b3003a))))) (q (q (q (q (w 0x4012800b01fe 0x9e1ad8230803b 0xfec0138d650015 0x400e81f9039a) (w 0x9c03188b6804f 0x9e00e802503f2 0x42020ce290249 0x194c20080559c56)) (q (w 0x2c1d7801d0fc6 0x22dc01388c703de 0x50c1234057804a 0x70c142833f0bba) (w 0x374583872d0e86 0x77c02b833913c6 0x22dc1db83af1432 0x22fc16b80050a8e))) (q (q (w 0x940138b9d118e 0x15e000800b0012 0xc840f8856905f9 0x10643018049049a) (w 0xe64044800d0796 0x2435980570a86 0x9c00580ff039a 0x194c02a400b8002)) (q (w 0x2c0ca8e570f86 0x2e00e8025004e 0xc2c0f1400d8086 0x1d8410687370aee) (w 0xebc5ad82631866 0x1acc42f806710b2 0x6645cc84a110b6 0x76004800510aa)))) (q (q (q (w 0x42c3d78e4f051d 0x108400e894d011a 0x37c42528f43002a 0x442a81990236) (w 0x3c340338f00803b 0x2425086b3003a 0x7405587ce803b 0x2400684a1099a)) (q (w 0x760058855000a 0x1eba012c05f10bd 0x18941d78c2f0132 0x68c05487ae804f) (w 0x216407380970baa 0x151c0128625004e 0x3162012c001039a 0x41c62d8181008a))) (q (q (w 0x9f41ad850f054e 0x1f3c0048a5317f2 0x216401581cd07f6 0x9437c81f900c6) (w 0x18bc02d402b8002 0x2d046a88be109ce 0xebc5ad8b9b0d46 0xa145fc885b000a)) (q (w 0x2e6a022ca530502 0x11407385d51aa2 0x294c5fc82850502 0xac42f87cf10b6) (w 0x240e68547004a 0x18c78040098002 0x3400485911e1a 0x2604d801d0016)))))) (q (q (q (q (q (w 0x4004800b0849 0x2b24493400980fe 0x36000811a8017 0x3c200ec00101d1) (w 0x40df40258002 0x116000840a8057 0xd32024c0010591 0x426c40558002)) (q (w 0x16e00081e480af 0x1a0a031c0010405 0x434440658002 0x1be000847280cf) (w 0x86a03bc0010e39 0x411540838002 0x21e0008786810b 0x2bc2044c0010181))) (q (q (w 0x44ef40958002 0x266000868c812f 0xa3a04ec00103ed 0x4139409f8002) (w 0x28e00082948143 0xb52052c00103d9 0x41e940a98002 0x60008108815f)) (q (w 0x5aa058c0611141 0x24c03a817d0266 0x34028819d021e 0x94010405180ca) (w 0xd40b5401d803a 0xee01d8860804b 0x22ba03ac26d118d 0x24e00488ad0896)))) (q (q (q (w 0x1e616b800500f1 0x5a201fc597007d 0x1c9c01540b38012 0x2a05bc0310e1e) (w 0x11ec3dc835508a6 0x360403b865302d6 0x2e7454687d900d2 0x30cc62a8b23024a)) (q (w 0x229c07f81990156 0x1c0488009000e 0x1b41cb400b8012 0x24c00588ab1546) (w 0x22b442b80070006 0x1e00480050ad6 0xa9c00a85150105 0x2e5f586f100ce))) (q (q (w 0x2b2c4a68aff1301 0x150418b81990c92 0x2c00b80290b2a 0xc05980050006) (w 0x3152023c0470086 0x35ec0cc8081012e 0xebc0488b5b154a 0xbcc01d83b701fe)) (q (w 0x165400280470942 0x9341eb4047800e 0x32ac00780370442 0x26403980491376) (w 0x390c12a40498012 0x1f8c0cc8d170332 0x16ec05885930092 0x79c068867b118e))))) (q (q (q (q (w 0x142b5854508fe 0x15c45f80070a82 0x224c43088cb0d4e 0x328a024c009008e) (w 0x19e0cc899d160e 0x1a6004819d010d 0x1f0c03480670fc5 0x2c03a84551cb6)) (q (w 0x165c1d783b71142 0x232c02484a102d2 0x1402388bf10c2 0x2532023c009000e) (w 0x5ac00b898117d2 0x1ed4329806f006a 0x2ff40258003099a 0x8f40558649003e))) (q (q (w 0x1504002851f0332 0x1c2ca8029008e 0xcc02e80168093 0x11ac5fc4033827e) (w 0x1760c58a5300f2 0x18402e8033003d 0x165402180290092 0x10e02380070a82)) (q (w 0x7aa024c35f1d7d 0x271c45f804f1692 0x29c56480490e8a 0x1260cc8b9d117e) (w 0x1243e1819d00a1 0x11c2a080050a36 0x1c2cb889310c2 0x212027c043118e)))) (q (q (q (w 0x840e980390c42 0x674054874d0dd6 0x146c0068045079e 0x30243e1403980ca) (w 0x18942eb87030072 0x224c02386b3009e 0x147c00380430b2e 0xd7c42187ea809f)) (q (w 0x83c5298b9d0092 0x218445f8541000a 0xce40a081990b2e 0x10c02787e3000e) (w 0x1be404e4049808e 0x7428387650872 0x13e262847f1972 0xe4c0278cc1118d))) (q (q (w 0xf5465c801d14a2 0x15ac022847f098a 0x1240588047000e 0x202021c0431126) (w 0x126002809100da 0xfb41d7803f0b05 0x216c0028199047a 0x141f6403f8092)) (q (w 0xfc42a8595004e 0x29d41f640278092 0xdec4218b9b0d46 0x2acc0c58a5317f2) (w 0x12442d80270f9e 0x1acc2a080050b2a 0x9e0218007008e 0x1a4a01fc4f91795)))))))) (q (q (q (q (w 0xfc24d84f717fa 0xfe2cb85411796 0x4c4938af7118d 0x147c6198bfd15fa) (w 0xebc50c81df0a82 0x22fc5ce80450b2e 0x1c09f8005008e 0x10c013886101fe)) (q (w 0x13e02f807a8093 0x1f0c32980491142 0x10c43080ff1c96 0xc47c54049804e) (w 0x274c5fe801913c6 0x231c2eb81b3023e 0xce401f88a1118a 0x15045ce80490fc6))) (q (q (w 0x28640ef83b7117e 0x392c3e18597075e 0x11c021886101fe 0x1e0138005000e) (w 0x395c4508653009d 0x392c3e180070332 0x10c013886101fe 0x1b402c40078136)) (q (w 0x9e2d3809e8033 0x97430882970ca1 0x1ebc42f84430baa 0x64424d852b0d8a) (w 0x215c19c84ed0326 0x2dc4e940318012 0x2b4c140811f007f 0x294c5ce85d70672)))) (q (q (w 0x28c29e40438316 0x169c0b5808500b6 0x12c3da819d006a 0x13340cc806f1a2e) (w 0x7c0198653110e 0xc2a58007007a 0x2ac443401f8012 0x5c0058227112a)) (q (w 0x7c0c58079133a 0x1c4298029007a 0x1eea00bc003000a 0x647258899009e) (w 0xc05a87db0ca6 0x1f81fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,15101313239),(1,1761401),(2,1491011),(3,2031719),(4,229),(5,2072817),(6,1286293),(8,1080987619586973841),(9,614092012852884624550694150172),(10,14631420108),(11,136351656648790),(12,563016480385065015),(13,132506252427473),(14,1220742),(15,8486047265542237511708),(16,9798992004),(18,1085487367501004945),(19,127004130312337),(21,160531650748420),(22,1008874494372872279),(23,132506655138007),(24,8523215485911981015069),(26,9799082121),(28,9445813952809591349393),(29,1117010367546884150),(31,20771378196851229020850921013072199717),(32,1116971880478408726),(33,37783101304556561952595997),(34,245),(38,1319612969164136492),(41,1013395685582356508),(42,16980091037),(43,16442687608),(45,12685000861),(49,16980091054),(50,14429692051),(53,7600905323069748445329),(55,1769619),(56,623994626140793147031515955404),(57,139105000063133),(59,2435096330065307287556),(62,16979533911),(63,249),(66,11678351517),(67,139103523045533),(68,15101255837),(70,468427693936533521),(71,79172421378152),(74,10773366968939539103748),(76,14430011549),(77,183),(80,1351813),(82,103366039732372),(86,1080990919196074159),(87,139104396099799),(88,136354475016278),(92,963856090486743068),(104,16980386007),(105,9298244508218461790415),(143,4612194982366663901220),(152,12483674284),(160,68727060832285),(165,76171219006819840134987948),(178,515036255462052825211459403909),(180,1139536065151549495),(200,68725986533393),(205,62128917037073),(229,1085495069047840807),(253,8892375605650045722679),(263,53330475188253),(275,16175128801),(278,71939646596769812619755668),(298,279806487847933670800413138950),(302,16175145191),(326,16174760113),(426,47834259382294),(434,34156065568772145859969028),(449,51682885427238),(526,1040449725517127830),(663,105784551419033653483290646),(665,279806488991775929555141001245),(691,132506655113391),(700,7637731257222756966536),(703,119989651124392437494104068),(723,15503581329),(775,1648378493358686254),(809,1794205),(899,47834259308599),(927,1783483730447679532),(935,65287455058447876269842492),(970,391847256132943900),(1013,33853833920188962826453008),(1070,309517654729616805135188066370),(1086,68727060865041),(1113,68726725271643),(1130,47832447057940),(1146,53332153065504),(1165,131948576833633),(1171,262470492037476332793191841836),(1184,1139532766213980314),(1186,633901471333153050184327495877),(1212,8855464076159572877366),(1215,62128917282848),(1217,1026920778719633462),(1231,9445818464106941358256),(1245,130307430326404),(1257,4612172464368527114300),(1277,2292174755704676234238832385720349),(1311,15973728443),(1321,8389001245),(1337,1044962122311327951),(1338,563017031214735420),(1350,2147663877),(1385,563007134804353069),(1406,53332153065494),(1411,1823994134915096582),(1425,30239724142614),(1480,6510329873),(1484,68725986926624),(1486,68723436609568),(1503,132506655138011),(1542,8855365009064546492550),(1561,563003285842878496),(1568,1946337300),(1598,51682885484599),(1614,131956697145449),(1621,1080994217999245484),(1638,131957302001805),(1641,68723637747741),(1664,30830043577577798159613956),(1675,3691249671),(1678,262472305979671133941301526556),(1691,508967238012370989),(1692,1040453574143393927),(1704,8389492795),(1728,47832446869511),(1746,9298172442926566744188),(1827,508966138500735024),(1829,180241),(1835,136349911810081),(1875,1117024664285020265),(1953,134155117199508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2715732 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x13d41c181cb095d 0xa607f825d03f6 0x1cfc22a860f1a6d 0xd742bf88c90f26) (w 0x1e545918a8d0032 0x66448d8d1711ea 0x660048c9d01fe 0x169c03585790109)) (q (w 0x1edc192819d006a 0x392c037800d0e9e 0xb43eb8897113e 0x327400b8003099a) (w 0x3694008402d8012 0x463298e4b0f8a 0x11ec3bf88b30a5d 0x2a3403b857f06ca))) (q (q (w 0x175c07f8d1711aa 0x31f4227885c8067 0xdd41b886371c8e 0x1a841aa8d1c806b) (w 0x29d436283950cb6 0x175c019803513a6 0x1f0404787b90067 0x340088e4b004e)) (q (w 0xa400c8c9d01fe 0x24002807d003e 0x1f7401980528023 0xb400880b90fb2) (w 0x7c0148c9d0032 0x1f40018005000e 0x46004801701fe 0x229412a80291155)))) (q (q (q (w 0xf441e68095114e 0xb8c33086630e0e 0x36045838d010e5a 0x4945918a8d01b2) (w 0x3fc008818b1882 0x2400b8005000e 0x1ebc0468b908023 0x13340378f43004a)) (q (w 0x344c180450a3e 0x251411640198012 0x1be45df801b01a6 0x974308801910aa) (w 0x24006807d0006 0x21f401387ae8033 0x1f3c006801910be 0x1c42c8857002e))) (q (q (w 0x2400880030076 0x6c4cf80708033 0x97430886f9177e 0x354401f401b8012) (w 0x6c42f8979023e 0x215413e8ad304c2 0xc4529833919a6 0xec4c180190316)) (q (w 0x4442d885710b2 0x1c001801700fa 0x29cc00a40038012 0x29412d86770bea) (w 0x16c14680a10116 0x159c51f8021010a 0x146c32980651a72 0x22dc308825d001a))))) (q (q (q (q (w 0xc449847f000e 0xdfc1af87ea8023 0x64419c820f173a 0x159c51f8131046a) (w 0x22fc00887e30a36 0x232c0cc862510c2 0xbc0588611015e 0x1c00188b71126)) (q (w 0x58c20e8c0c8023 0x26ec20c815f001e 0x2640398055199a 0x1c45b86a7010e) (w 0x44449800d08fe 0x1f0a007c0090006 0x232c381803910fa 0x224c4568089001e))) (q (q (w 0x240018011118e 0xac026819a801f 0x25040b285570f86 0x8c01b801508da) (w 0x10642108235049a 0x33341c98cab1376 0x1b4c24e89fb0baa 0x15c45684eb09ca)) (q (w 0x7405680630d4e 0x2c428d847f1a72 0x395c4658ea701a2 0x44463800f0fc6) (w 0x22dc00288bf10c2 0x240018893000e 0x2c40078e5712fe 0x231c465889301a2)))) (q (q (q (w 0x1f8a00ac0030022 0x141c00040178282 0x3c00a80170162 0xc4498011118e) (w 0x218402280128003 0x3e28f80010006 0x52c11a8b99124d 0x149c1ad835f09ea)) (q (w 0x2bf400784ed19a6 0x2c4658b9d1866 0x1c45b88bf000a 0xc43080ff0a3e) (w 0x102005c0010332 0x1c45b800d004e 0xc430819901fe 0x14cc3f1400f8002))) (q (q (w 0x1400588c7001e 0x6640018861117e 0x89c45b40058002 0xc00288a1000e) (w 0x22dc00680268017 0x232c43e87c3000e 0x1445084a102d2 0x4430800b118e)) (q (w 0x1e0048003115a 0x22fc00380430fc5 0x12840b488cb1d4e 0x218400288a10002) (w 0xc456800b118e 0x3f809b0012 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h20 h28 h32 h36 h44 h58 h59 h64 h79 h92 h100 h106 h110 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1017 92),(R u101 Z1898 101),Z2802⟩,⟨⟨Z285,Z4098,Z285,Z285⟩,(R u32 Z1191 32),(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,⟨Z528,Z1447,(R u127 Z2411 127),Z3307⟩,⟨(R u79 Z774 79),Z1659,Z2632,Z3754⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4020 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1060 85),Z1958,(R u127 Z2852 127)⟩,⟨⟨(R u79 Z344 79),Z4138,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1239 57),Z2170,(R u57 Z3111 57)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u85 Z1493 85),Z2437,Z3427⟩,⟨(R u79 Z812 79),(R u106 Z1756 106),(R u36 Z2659 36),Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),Z2009,Z2894⟩,⟨⟨(R u1 Z408 1),Z4157,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2221 u123 123),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z674,Z1525,(R u57 Z2490 57),Z3522⟩,⟨(R Z906 u20 20),Z1811,(R Z2699 u100 100),Z3914⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),Z2046,(R u57 Z2927 57)⟩,⟨(R u12 Z473 12),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2325 u110 110),(R u127 Z3251 127)⟩,⟨(R Z723 u110 110),(R (R Z1579 u15 15) u63 63),Z2589,Z3663⟩,⟨Z956,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2771,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4004,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1025,(R u37 Z1907 37),Z2812⟩,⟨⟨Z289,Z4125,Z289,Z289⟩,(R Z1205 u20 20),(R u121 Z2109 121),(R u121 Z2979 121)⟩,⟨(R u79 Z551 79),(R u21 Z1456 21),(R u79 Z2415 79),Z3319⟩,⟨(R u12 Z788 12),(R u37 (R u1 Z1678 1) 37),(R Z2642 u123 123),Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4026 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1065 85),(R u37 Z1969 37),Z2863⟩,⟨⟨Z369,Z4143,Z369,Z369⟩,(R u57 Z1251 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨Z618,(R u32 Z1503 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3489⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z2675,Z3899⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4046,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1103 85),Z2019,Z2903⟩,⟨⟨(R u65 Z437 65),Z4163,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1316 92),Z2255,Z3199⟩,⟨Z698,Z1543,Z2548,Z3546⟩,⟨Z922,(R Z1815 u100 100),(R u37 (R u21 Z2719 21) 37),Z3942⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,(R u21 Z1144 21),Z2053,(R u121 Z2932 121)⟩,⟨(R u106 Z495 106),(R u92 Z1373 92),Z2343,(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u79 Z754 79),(R u127 Z1597 127),Z2593,Z3670⟩,⟨Z968,(R u37 Z1876 37),Z2778,(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4009,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1033 92),(R u37 Z1913 37),(R u127 Z2837 127)⟩,⟨⟨(R Z298 u69 69),Z4129,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,(R u106 Z2158 106),Z3052⟩,⟨(R u79 Z557 79),(R u85 Z1475 85),(R u127 Z2420 127),Z3325⟩,⟨Z792,(R u101 (R u65 Z1704 65) 101),Z2647,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4030 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1073 85),(R u101 Z1986 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z395,Z4148,Z395,Z395⟩,(R u121 Z1274 121),(R (R Z2196 u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u79 Z647 79),(R u32 Z1512 32),Z2480,Z3500⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1774 36),Z2682,Z3904⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),Z2025,Z2908⟩,⟨(R u65 Z449 65),(R u92 Z1328 92),(R u37 Z2278 37),(R Z3208 u110 110)⟩,⟨Z705,(R Z1547 u96 96),(R (R Z2563 u58 58) u178 178),Z3612⟩,⟨Z926,(R u36 Z1828 36),(R u101 (R u85 Z2745 85) 101),Z3947⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4089,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1166 85),(R Z2060 u100 100),(R u121 Z2940 121)⟩,⟨(R u106 Z505 106),(R u92 Z1422 92),(R Z2351 u42 42),(R u127 Z3292 127)⟩,⟨(R u79 Z761 79),(R u32 Z1609 32),(R (R Z2615 u59 59) u179 179),Z3742⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),Z2793,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1048 21),(R u101 Z1937 101),(R u127 Z2841 127)⟩,⟨⟨(R u79 Z334 79),Z4134,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1230 u96 96),(R (R u106 Z2166 106) u110 110),(R u92 Z3097 92)⟩,⟨(R u12 Z567 12),(R u85 Z1484 85),(R u79 Z2426 79),Z3380⟩,⟨(R u32 (R u12 Z796 12) 32),(R u36 Z1728 36),Z2652,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1078 21),(R u101 Z1996 101),Z2886⟩,⟨⟨Z403,Z4152,Z403,Z403⟩,Z1288,Z2214,Z3168⟩,⟨(R u79 Z657 79),(R u32 Z1516 32),(R Z2485 u110 110),Z3506⟩,⟨Z883,Z1791,Z2691,Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R u36 Z2030 36),(R u57 Z2923 57)⟩,⟨(R u12 Z460 12),Z1353,(R u101 Z2316 101),(R u127 Z3241 127)⟩,⟨Z718,(R Z1552 u96 96),Z2579,Z3639⟩,⟨Z932,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2765,Z3953⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4093,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u85 Z1171 85),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R u12 Z516 12),(R (R u92 (R Z1441 u76 76) 92) u96 96),Z2387,(R u127 Z3298 127)⟩,⟨(R u79 Z768 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2620 u59 59) u179 179),Z3747⟩,⟨Z982,(R u101 Z1892 101),Z2797,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4001,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1020 92),(R u101 (R Z1904 u69 69) 101),Z2803⟩,⟨⟨Z286,Z4099,Z286,Z286⟩,(R u32 Z1196 32),(R u121 (R u106 Z2100 106) 121),(R u121 Z2976 121)⟩,⟨Z532,(R u21 Z1449 21),(R u79 Z2412 79),(R Z3316 u96 96)⟩,⟨(R u79 Z775 79),(R u37 (R u1 Z1666 1) 37),Z2636,Z3755⟩⟩,⟨⟨⟨Z35,(R Z4021 u20 20),Z35,Z35⟩,(R u85 Z1061 85),(R u37 Z1959 37),Z2855⟩,⟨⟨Z345,Z4139,Z345,Z345⟩,(R u57 Z1242 57),Z2181,(R u57 Z3112 57)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1496,Z2439,Z3443⟩,⟨Z818,Z1757,(R u36 Z2661 36),Z3870⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1084 21),Z2011,Z2896⟩,⟨⟨(R u1 Z414 1),Z4158,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2222 u123 123),(R (R Z3183 u58 58) u190 190)⟩,⟨Z689,Z1532,(R u121 Z2516 121),Z3524⟩,⟨(R Z907 u20 20),(R Z1812 u100 100),Z2700,Z3915⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),Z2047,(R u57 Z2928 57)⟩,⟨(R Z484 u42 42),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2332,(R u127 Z3252 127)⟩,⟨(R u79 Z751 79),(R u127 Z1592 127),Z2590,Z3665⟩,⟨(R Z957 u20 20),(R u37 Z1873 37),Z2773,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4006,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u92 Z1026 92),(R u37 Z1908 37),Z2813⟩,⟨⟨Z290,Z4126,Z290,Z290⟩,Z1214,(R u106 Z2145 106),(R u121 (R u106 Z2980 106) 121)⟩,⟨Z554,(R u21 Z1458 21),(R u127 Z2416 127),Z3321⟩,⟨(R u32 (R u12 Z789 12) 32),(R u101 (R u65 Z1692 65) 101),(R Z2644 u123 123),Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4027 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z2869⟩,⟨⟨Z372,Z4144,Z372,Z372⟩,(R u121 Z1265 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1504 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1770 36),Z2677,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4047,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1104 85),Z2020,Z2905⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1317 92),(R u106 Z2261 106),(R Z3205 u110 110)⟩,⟨Z700,Z1544,Z2551,Z3551⟩,⟨Z923,(R u36 Z1819 36),(R u37 (R u21 Z2720 21) 37),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4086,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1156 85),Z2057,(R u121 Z2933 121)⟩,⟨Z502,(R u92 Z1375 92),Z2344,(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u79 Z756 79),(R u127 (R u79 Z1598 79) 127),Z2594,Z3690⟩,⟨Z969,(R u37 Z1878 37),Z2790,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1035 92),(R u101 Z1932 101),Z2838⟩,⟨⟨(R u79 Z331 79),Z4130,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1221,(R u106 Z2159 106),(R u92 Z3091 92)⟩,⟨Z558,(R u85 Z1478 85),(R u79 Z2421 79),Z3327⟩,⟨(R u32 Z793 32),Z1712,Z2648,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4031 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,(R u121 Z1277 121),Z2201,Z3158⟩,⟨(R u79 Z648 79),(R u32 Z1513 32),(R Z2482 u110 110),Z3501⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1775 36),Z2684,Z3905⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),Z2026,Z2909⟩,⟨(R u65 Z450 65),Z1331,(R u37 Z2287 37),(R Z3209 u110 110)⟩,⟨Z708,(R Z1548 u96 96),(R (R Z2565 u58 58) u178 178),Z3613⟩,⟨Z927,(R u36 Z1830 36),(R u101 (R u85 Z2746 85) 101),Z3948⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4090,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u85 Z1167 85),(R Z2062 u100 100),(R u121 Z2941 121)⟩,⟨(R Z506 u76 76),(R u92 Z1424 92),(R Z2354 u42 42),(R u127 Z3293 127)⟩,⟨(R u79 Z762 79),(R u32 Z1614 32),(R (R Z2616 u59 59) u179 179),Z3743⟩,⟨Z979,(R u101 Z1889 101),Z2794,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1052 21),(R u101 Z1938 101),Z2842⟩,⟨⟨(R u79 Z335 79),Z4135,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1233 u96 96),(R u106 Z2167 106),(R u92 Z3098 92)⟩,⟨(R u12 Z570 12),(R u85 Z1487 85),(R u127 (R u79 Z2427 79) 127),Z3415⟩,⟨(R u32 Z797 32),Z1731,(R u36 Z2653 36),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1079 21),(R u101 Z1997 101),Z2887⟩,⟨⟨Z404,Z4154,Z404,Z404⟩,Z1293,(R Z2217 u123 123),Z3178⟩,⟨(R u79 Z660 79),Z1518,Z2486,Z3517⟩,⟨Z901,Z1808,(R Z2694 u100 100),Z3911⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1128,Z2031,(R u57 Z2924 57)⟩,⟨(R u12 Z462 12),Z1355,(R u101 Z2317 101),(R u127 Z3245 127)⟩,⟨(R Z719 u110 110),Z1553,Z2583,Z3641⟩,⟨Z934,(R (R u36 Z1841 36) u164 164),Z2767,Z3954⟩⟩,⟨⟨⟨Z247,Z4095,Z247,Z247⟩,Z1180,(R u57 Z2080 57),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u12 Z520 12),(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R Z2406 u15 15) u63 63),Z3301⟩,⟨(R u79 Z771 79),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2626,Z3749⟩,⟨Z983,(R u101 Z1894 101),Z2798,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4002,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1023 92),Z1905,Z2804⟩,⟨⟨Z287,Z4100,Z287,Z287⟩,(R u32 Z1197 32),(R u121 Z2102 121),(R u121 Z2977 121)⟩,⟨(R Z538 u15 15),(R u21 Z1452 21),Z2413,Z3317⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1672 1) 37),Z2639,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1062 85),(R u37 Z1960 37),Z2859⟩,⟨⟨(R u79 Z346 79),Z4141,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1245 57),Z2183,(R Z3129 u63 63)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1500,Z2450,Z3446⟩,⟨(R (R Z829 u76 76) u96 96),(R u106 Z1758 106),(R u36 Z2664 36),Z3896⟩⟩,⟨⟨⟨Z87,Z4044,Z87,Z87⟩,(R u21 Z1085 21),(R u36 Z2016 36),Z2900⟩,⟨⟨(R Z429 u137 137),Z4159,(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2250 106),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z692 u142 142),Z1533,Z2537,Z3525⟩,⟨Z920,(R Z1813 u100 100),(R u37 (R u21 Z2710 21) 37),Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z491,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2333,(R u127 (R Z3258 u123 123) 127)⟩,⟨(R u79 Z752 79),(R u127 (R u79 Z1595 79) 127),Z2591,Z3666⟩,⟨(R Z959 u20 20),(R u37 Z1874 37),Z2776,Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1029 92),(R u37 Z1910 37),(R Z2830 u63 63)⟩,⟨⟨Z291,Z4127,Z291,Z291⟩,Z1215,(R u106 Z2152 106),(R u121 Z2981 121)⟩,⟨(R u79 Z555 79),(R u21 Z1461 21),(R u79 Z2417 79),Z3322⟩,⟨(R u12 Z790 12),(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123),Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4028 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),(R u37 Z1972 37),Z2872⟩,⟨⟨(R Z379 u136 136),Z4145,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R (R Z644 u5 5) u15 15),Z1507,Z2468,Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1771 36),Z2678,Z3901⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u36 Z2022 36),Z2906⟩,⟨(R u65 Z441 65),(R u92 Z1325 92),(R (R Z2274 u76 76) u100 100),Z3206⟩,⟨Z702,Z1545,Z2560,Z3602⟩,⟨Z924,(R u36 Z1822 36),(R u101 (R u85 Z2736 85) 101),Z3944⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4087,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1157 85),(R Z2058 u100 100),(R u121 Z2934 121)⟩,⟨(R u106 Z503 106),Z1384,Z2345,(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u79 Z757 79),(R u127 (R u79 Z1599 79) 127),Z2610,Z3694⟩,⟨Z970,(R u37 Z1882 37),Z2791,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4011,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R u101 Z1934 101),Z2839⟩,⟨⟨Z332,Z4131,Z332,Z332⟩,Z1224,(R (R u106 Z2164 106) u110 110),(R u92 Z3093 92)⟩,⟨(R Z562 u76 76),(R u85 Z1481 85),(R u127 (R u79 Z2424 79) 127),Z3328⟩,⟨(R u32 (R u12 Z794 12) 32),(R u36 Z1724 36),Z2649,Z3822⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4032 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R u101 Z1988 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z401,Z4150,Z401,Z401⟩,(R u121 Z1280 121),Z2205,Z3166⟩,⟨Z651,(R u32 Z1514 32),(R Z2483 u110 110),Z3503⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,Z2686,Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1110 85),(R u36 Z2028 36),Z2910⟩,⟨Z455,Z1339,(R u37 Z2290 37),(R Z3210 u110 110)⟩,⟨Z709,(R Z1549 u96 96),(R (R Z2566 u58 58) u178 178),Z3632⟩,⟨Z929,(R u36 Z1831 36),Z2753,Z3951⟩⟩,⟨⟨⟨Z173,Z4091,Z173,Z173⟩,(R u85 Z1168 85),(R Z2063 u100 100),(R u121 Z2942 121)⟩,⟨Z512,(R u92 Z1429 92),Z2382,(R u127 Z3295 127)⟩,⟨(R u79 Z763 79),(R u32 Z1620 32),(R (R Z2618 u59 59) u179 179),Z3745⟩,⟨Z980,(R u101 Z1890 101),Z2795,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4017 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1057 21),(R u101 Z1941 101),(R u127 Z2849 127)⟩,⟨⟨Z336,Z4136,Z336,Z336⟩,(R Z1234 u96 96),(R (R u106 Z2168 106) u110 110),(R Z3099 u123 123)⟩,⟨(R u12 Z576 12),(R u85 Z1488 85),(R u127 (R u79 Z2428 79) 127),Z3417⟩,⟨(R u79 Z805 79),(R Z1737 u42 42),(R u36 Z2655 36),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z2890⟩,⟨⟨Z405,Z4155,Z405,Z405⟩,Z1305,(R Z2219 u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z669 u69 69),Z1519,(R Z2487 u110 110),Z3519⟩,⟨Z903,Z1809,(R Z2696 u100 100),Z3912⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,Z2035,(R u57 Z2925 57)⟩,⟨(R u12 Z470 12),Z1358,(R u101 Z2320 101),(R u127 Z3246 127)⟩,⟨(R Z720 u110 110),(R u32 Z1554 32),Z2586,Z3649⟩,⟨Z936,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2768,Z3955⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4096,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,(R Z2086 u42 42),(R u121 Z2973 121)⟩,⟨(R u12 Z521 12),(R (R u92 (R Z1445 u76 76) 92) u96 96),(R (R Z2408 u15 15) u63 63),Z3302⟩,⟨(R u79 Z772 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2627,Z3752⟩,⟨Z985,(R u101 Z1895 101),Z2799,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4003,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1024 92),(R u37 Z1906 37),Z2806⟩,⟨⟨Z288,Z4124,Z288,Z288⟩,(R u32 Z1202 32),(R u121 Z2106 121),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R u79 Z550 79),(R u21 Z1455 21),(R u127 Z2414 127),Z3318⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R Z2641 u123 123),Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4025 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),(R u37 Z1961 37),Z2862⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,(R u57 Z1248 57),Z2188,(R u127 (R u121 Z3132 121) 127)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u32 Z1501 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3488⟩,⟨Z830,(R Z1761 u100 100),Z2674,Z3898⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,(R Z1102 u150 150),(R u36 Z2017 36),Z2902⟩,⟨⟨(R u65 Z434 65),Z4162,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1315 92),(R u106 Z2252 106),Z3193⟩,⟨(R Z695 u142 142),Z1536,Z2541,Z3545⟩,⟨Z921,(R Z1814 u100 100),(R u37 (R u21 Z2716 21) 37),Z3941⟩⟩,⟨⟨⟨Z139,Z4084,Z139,Z139⟩,(R u21 Z1142 21),Z2052,(R u121 Z2931 121)⟩,⟨(R u106 Z492 106),(R u92 Z1372 92),Z2339,(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u79 Z753 79),(R u79 Z1596 79),Z2592,Z3668⟩,⟨Z967,(R u37 Z1875 37),Z2777,(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1030 92),(R u37 Z1911 37),(R Z2832 u63 63)⟩,⟨⟨Z293,Z4128,Z293,Z293⟩,Z1218,(R u106 Z2157 106),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R u79 Z556 79),(R u21 Z1462 21),(R u127 (R u79 Z2418 79) 127),Z3323⟩,⟨(R u32 Z791 32),(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123),Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4029 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1069 85),(R u101 Z1985 101),Z2875⟩,⟨⟨Z392,Z4146,Z392,Z392⟩,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u79 Z645 79),(R u32 Z1511 32),Z2478,Z3496⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1773 36),Z2680,Z3902⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u36 Z2023 36),Z2907⟩,⟨(R u65 Z443 65),(R u92 Z1326 92),Z2276,(R Z3207 u110 110)⟩,⟨Z703,Z1546,(R (R Z2562 u58 58) u178 178),Z3610⟩,⟨Z925,(R u36 Z1825 36),(R u101 (R u85 Z2742 85) 101),Z3945⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4088,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u85 Z1159 85),(R Z2059 u100 100),(R u121 Z2939 121)⟩,⟨(R u106 Z504 106),(R Z1393 u123 123),Z2349,(R u127 Z3291 127)⟩,⟨(R u79 Z759 79),(R u32 Z1608 32),Z2613,Z3703⟩,⟨Z971,(R u37 Z1885 37),Z2792,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R u101 Z1935 101),(R u127 Z2840 127)⟩,⟨⟨Z333,Z4133,Z333,Z333⟩,Z1227,(R (R u106 Z2165 106) u110 110),(R u92 Z3096 92)⟩,⟨(R u12 Z566 12),(R u85 Z1482 85),(R u127 Z2425 127),Z3372⟩,⟨(R u12 Z795 12),(R u36 Z1725 36),(R u36 Z2650 36),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z402,Z4151,Z402,Z402⟩,Z1282,Z2211,Z3167⟩,⟨(R u79 Z656 79),(R u32 Z1515 32),(R Z2484 u110 110),Z3505⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,Z2688,Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R u36 Z2029 36),Z2911⟩,⟨Z459,Z1341,(R u37 Z2291 37),(R u127 Z3239 127)⟩,⟨Z714,(R Z1550 u96 96),(R (R Z2567 u58 58) u178 178),Z3635⟩,⟨Z930,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2764,Z3952⟩⟩,⟨⟨⟨Z179,Z4092,Z179,Z179⟩,(R u85 Z1170 85),Z2064,(R u121 Z2943 121)⟩,⟨(R u12 Z515 12),(R u92 Z1435 92),Z2383,(R u127 Z3296 127)⟩,⟨(R u79 Z767 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3746⟩,⟨Z981,(R u101 Z1891 101),Z2796,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4018 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1957 u110 110),(R u127 Z2850 127)⟩,⟨⟨(R u79 Z343 79),Z4137,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1235,(R (R u106 Z2169 106) u110 110),Z3105⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u85 Z1490 85),Z2435,Z3418⟩,⟨(R u79 Z807 79),(R u106 Z1755 106),Z2658,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R u101 Z2000 101),Z2891⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2220 u123 123),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z671,Z1520,Z2488,Z3521⟩,⟨(R Z904 u20 20),Z1810,(R Z2697 u100 100),Z3913⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1130 21),Z2045,(R u57 Z2926 57)⟩,⟨(R u12 Z471 12),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2322 101),(R u127 Z3247 127)⟩,⟨(R Z722 u110 110),(R u32 Z1558 32),Z2588,Z3661⟩,⟨Z954,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2770,Z3956⟩⟩,⟨⟨⟨Z284,Z4097,Z284,Z284⟩,(R u32 Z1190 32),(R u121 (R u106 Z2093 106) 121),(R u121 Z2974 121)⟩,⟨(R u12 Z522 12),(R (R u92 (R Z1446 u76 76) 92) u96 96),Z2409,Z3304⟩,⟨(R u79 Z773 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2630,Z3753⟩,⟨Z988,(R u101 Z1896 101),Z2801,Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
