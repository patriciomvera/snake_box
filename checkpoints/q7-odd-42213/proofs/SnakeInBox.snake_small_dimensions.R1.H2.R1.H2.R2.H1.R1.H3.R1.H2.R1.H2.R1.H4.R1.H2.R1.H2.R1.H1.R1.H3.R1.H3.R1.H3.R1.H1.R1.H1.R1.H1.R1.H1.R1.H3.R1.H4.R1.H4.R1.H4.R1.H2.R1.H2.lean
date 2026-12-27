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
private def s2709294 : Store4 := (node (node (node (node (node (lf 155655) (lf 1826911) (lf 155655) (lf 155655)) (node (lf 3394471143134332141580) (lf 1957999) (lf 3394471143134332141580) (lf 3394471143134332141580)) (node (lf 11879702673) (lf 3211569) (lf 11879702673) (lf 11879702673)) (node (lf 57179973926920) (lf 16912449590) (lf 57179973926920) (lf 57179973926920))) (node (node (lf 4764803079) (lf 1153045214564843680) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 9445818464106941382832) (lf 303139) (lf 303139)) (node (lf 4094124061) (lf 3244399) (lf 4094124061) (lf 4094124061)) (node (lf 15906480269) (lf 15301640278) (lf 15906480269) (lf 15906480269))) (node (node (lf 13892722831) (lf 1908841) (lf 13892722831) (lf 13892722831)) (node (lf 10847144907794593103878) (lf 68726725247036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1564847) (lf 10469425180) (lf 1564847) (lf 1564847)) (node (lf 6510223377) (lf 15772450916) (lf 6510223377) (lf 6510223377))) (node (node (lf 5838659603) (lf 1941739) (lf 5838659603) (lf 5838659603)) (node (lf 3984766962290204639244) (lf 3326211) (lf 3984766962290204639244) (lf 3984766962290204639244)) (node (lf 5167947781) (lf 15302156388) (lf 5167947781) (lf 5167947781)) (node (lf 52232641372183) (lf 138554572243056) (lf 52232641372183) (lf 52232641372183)))) (node (node (node (lf 1335431) (lf 1576312102422495310) (lf 1335431) (lf 1335431)) (node (lf 999903581619536014) (lf 16175194319) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 16174686353) (lf 3342661) (lf 16174686353) (lf 16174686353)) (node (lf 1679555) (lf 15033983072) (lf 1679555) (lf 1679555))) (node (node (lf 1122313) (lf 486445941139456036) (lf 1122313) (lf 1122313)) (node (lf 1368227) (lf 1007667) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 3252619) (lf 8389107741) (lf 8389107741)) (node (lf 7449747535) (lf 16107044950) (lf 7449747535) (lf 7449747535))) (node (node (lf 7674638256168252833928) (lf 66528037642343) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 876589) (lf 16980476092) (lf 876589) (lf 876589)) (node (lf 4161241136) (lf 125354795368476) (lf 4161241136) (lf 4161241136)) (node (lf 123709085573265) (lf 876646) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 47832446984211) (lf 62129722662989) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719399) (lf 3227941) (lf 3288719399) (lf 3288719399)) (node (lf 15369609413) (lf 1335416) (lf 15369609413) (lf 15369609413)) (lf 51682885550102))) (node (node (node (lf 873787397950718084) (lf 15101321423) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6509830173) (lf 62129722499121) (lf 6509830173) (lf 6509830173)) (node (lf 34638307581975) (lf 3260747) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436448837) (lf 1597542) (lf 5436448837) (lf 5436448837))) (node (node (lf 9731907719) (lf 1062977070777794724) (lf 9731907719) (lf 9731907719)) (node (lf 1417381) (lf 67076786634802) (lf 1417381) (lf 1417381)) (node (lf 12684992669) (lf 9664118800) (lf 12684992669) (lf 12684992669)) (node (lf 6510223439) (lf 15033221216) (lf 6510223439) (lf 6510223439))) (node (node (lf 1946329093) (lf 8121032805) (lf 1946329093) (lf 1946329093)) (node (lf 1925295) (lf 17248952545) (lf 1925295) (lf 1925295)) (node (lf 4026925088) (lf 131951865233436) (lf 4026925088) (lf 4026925088)) (node (lf 132505178579089) (lf 16912449638) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 2147647496) (lf 139104396091621) (lf 2147647496) (lf 2147647496)) (node (lf 7449468967) (lf 3260711) (lf 7449468967) (lf 7449468967)) (node (lf 5839052807) (lf 704566) (lf 5839052807) (lf 5839052807)) (lf 14899962010))) (node (node (node (lf 4630683653) (lf 1843297) (lf 4630683653) (lf 4630683653)) (node (lf 6509830161) (lf 508966138500743216) (lf 6509830161) (lf 6509830161)) (node (lf 4228341787) (lf 3211615) (lf 4228341787) (lf 4228341787)) (node (lf 7315628109) (lf 1597560) (lf 7315628109) (lf 7315628109))) (node (node (lf 86321394720901) (lf 495453140528414790) (lf 86321394720901) (lf 86321394720901)) (node (lf 1368103) (lf 68726792364093) (lf 1368103) (lf 1368103)) (node (lf 4228341815) (lf 9664512016) (lf 4228341815) (lf 4228341815)) (node (lf 7583965261) (lf 15033368672) (lf 7583965261) (lf 7583965261))) (node (node (lf 1286293) (lf 893035) (lf 1286293) (lf 1286293)) (node (lf 4094042157) (lf 3227907) (lf 4094042157) (lf 4094042157)) (node (lf 680003) (lf 1335363) (lf 680003) (lf 680003)) (node (lf 1769668) (lf 1925240) (lf 1769668) (lf 1769668))) (node (node (lf 14698373275) (lf 139104396091565) (lf 14698373275) (lf 14698373275)) (node (lf 3288702993) (lf 3260715) (lf 3288702993) (lf 3288702993)) (node (lf 5436399625) (lf 876598) (lf 5436399625) (lf 5436399625)) (lf 68725987057741)))) (node (node (node (node (lf 9518817198302440767492) (lf 53332690034775) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6936696433977169445004) (lf 62129856897103) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 132503030849681) (lf 3277119) (lf 132503030849681) (lf 132503030849681)) (node (lf 57179973910536) (lf 704579) (lf 57179973910536) (lf 57179973910536))) (node (node (lf 2617434119) (lf 6913040483) (lf 2617434119) (lf 2617434119)) (node (lf 319523) (lf 9445818463007429755056) (lf 319523) (lf 319523)) (node (lf 8389107771) (lf 3285391) (lf 8389107771) (lf 8389107771)) (node (lf 1695823) (lf 835670) (lf 1695823) (lf 1695823))) (node (node (lf 2951695242168969035784) (lf 62129454243941) (lf 2951695242168969035784) (lf 2951695242168969035784)) (node (lf 1450149) (lf 17181941996) (lf 1450149) (lf 1450149)) (node (lf 4228358177) (lf 13087506460) (lf 4228358177) (lf 4228358177)) (node (lf 7583965201) (lf 131956697071716) (lf 7583965201) (lf 7583965201))) (node (node (lf 3691175943) (lf 1958123) (lf 3691175943) (lf 3691175943)) (node (lf 15906349229) (lf 3350935) (lf 15906349229) (lf 15906349229)) (node (lf 6778560517) (lf 1335398) (lf 6778560517) (lf 6778560517)) (node (lf 51682885648454) (lf 16912449656) (lf 51682885648454) (lf 51682885648454)))) (node (node (node (lf 1597575) (lf 15101321435) (lf 1597575) (lf 1597575)) (node (lf 2214830097) (lf 16175194287) (lf 2214830097) (lf 2214830097)) (node (lf 3959873587) (lf 3162443) (lf 3959873587) (lf 3959873587)) (node (lf 1695939) (lf 15301640259) (lf 1695939) (lf 1695939))) (node (node (lf 73735) (lf 468429893160960036) (lf 73735) (lf 73735)) (node (lf 1351717) (lf 811091) (lf 1351717) (lf 1351717)) (node (lf 68723570745373) (lf 3187075) (lf 68723570745373) (lf 68723570745373)) (node (lf 6375989319) (lf 983126) (lf 6375989319) (lf 6375989319))) (node (node (lf 1543675923) (lf 7584161895) (lf 1543675923) (lf 1543675923)) (node (lf 10994736881380318609442) (lf 140753462083774) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 4161241120) (lf 10469818396) (lf 4161241120) (lf 4161241120)) (node (lf 132505178595473) (lf 1925222) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 47832446984199) (lf 68727060930637) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228259887) (lf 3309861) (lf 4228259887) (lf 4228259887)) (node (lf 5839118407) (lf 16912769148) (lf 5839118407) (lf 5839118407)) (lf 1835225))) (node (node (node (lf 872488965) (lf 1843423) (lf 872488965) (lf 872488965)) (node (lf 270353) (lf 508967238281003088) (lf 270353) (lf 270353)) (node (lf 34088551858198) (lf 3293515) (lf 34088551858198) (lf 34088551858198)) (node (lf 6241787981) (lf 1925187) (lf 6241787981) (lf 6241787981))) (node (node (lf 9731907717) (lf 127558718357668) (lf 9731907717) (lf 9731907717)) (node (lf 15369347237) (lf 8389615707) (lf 15369347237) (lf 15369347237)) (node (lf 16980091053) (lf 13087408144) (lf 16980091053) (lf 16980091053)) (node (lf 7583965263) (lf 15033262176) (lf 7583965263) (lf 7583965263))) (node (node (lf 1243008891726479364) (lf 8121098345) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1925307) (lf 141304224686305) (lf 1925307) (lf 1925307)) (node (lf 1597507) (lf 10469965852) (lf 1597507) (lf 1597507)) (node (lf 132506252353681) (lf 16107044971) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 10537361555) (lf 132507057823949) (lf 10537361555) (lf 10537361555)) (node (lf 7449600047) (lf 3309863) (lf 7449600047) (lf 7449600047)) (node (lf 56630687948871) (lf 15033172022) (lf 56630687948871) (lf 56630687948871)) (lf 68725987057755))) (node (node (node (lf 4630814725) (lf 53332622934048) (lf 4630814725) (lf 4630814725)) (node (lf 10805813393) (lf 9445818464107210014896) (lf 10805813393) (lf 10805813393)) (node (lf 12819341499) (lf 3277151) (lf 12819341499) (lf 12819341499)) (node (lf 14027432133) (lf 16912449603) (lf 14027432133) (lf 14027432133))) (node (node (lf 95118293082253) (lf 495453140528414758) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540203047) (lf 68727664902236) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 15771762704) (lf 4228309039) (lf 4228309039)) (node (lf 62128917192781) (lf 138553498501216) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 1220741) (lf 909419) (lf 1220741) (lf 1220741)) (node (lf 7315267629) (lf 3252619) (lf 7315267629) (lf 7315267629)) (node (lf 1614019) (lf 704547) (lf 1614019) (lf 1614019)) (node (lf 1769620) (lf 16912449643) (lf 1769620) (lf 1769620))) (node (node (lf 1286173) (lf 139104127590605) (lf 1286173) (lf 1286173)) (node (lf 7583703085) (lf 3309867) (lf 7583703085) (lf 7583703085)) (node (lf 7047012361) (lf 1925174) (lf 7047012361) (lf 7047012361)) (lf 53332555702301)))) (node (node (node (node (lf 1335429) (lf 53332690001999) (lf 1335429) (lf 1335429)) (node (lf 846764701413179532) (lf 62129856897071) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 16174686381) (lf 3227973) (lf 16174686381) (lf 16174686381)) (node (lf 647245) (lf 1597526) (lf 647245) (lf 647245))) (node (node (lf 4764917767) (lf 1876069) (lf 4764917767) (lf 4764917767)) (node (lf 417827) (lf 1007715) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 3309935) (lf 4094009373) (lf 4094009373)) (node (lf 5436465223) (lf 876630) (lf 5436465223) (lf 5436465223))) (node (node (lf 7674638256168252850316) (lf 66527500755045) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1908913) (lf 140754468831420) (lf 1908913) (lf 1908913)) (node (lf 4228259873) (lf 10469687324) (lf 4228259873) (lf 4228259873)) (node (lf 62128917192721) (lf 15301804132) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 5838659591) (lf 1941613) (lf 5838659591) (lf 5838659591)) (node (lf 15906218125) (lf 3178765) (lf 15906218125) (lf 15906218125)) (node (lf 55530505150469) (lf 1335403) (lf 55530505150469) (lf 55530505150469)) (lf 51682885648406))) (node (node (node (lf 1335443) (lf 15101321435) (lf 1335443) (lf 1335443)) (node (lf 270365) (lf 1080995317913600174) (lf 270365) (lf 270365)) (node (lf 3691405331) (lf 3195211) (lf 3691405331) (lf 3691405331)) (node (lf 1794243) (lf 15302418532) (lf 1794243) (lf 1794243))) (node (node (lf 73733) (lf 130307766132933) (lf 73733) (lf 73733)) (node (lf 1315075282931302404) (lf 811059) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12685107357) (lf 3219847) (lf 12685107357) (lf 12685107357)) (node (lf 7449862223) (lf 16912449622) (lf 7449862223) (lf 7449862223))) (node (node (lf 1220629) (lf 8121032807) (lf 1220629) (lf 1220629)) (node (lf 1417379) (lf 17249050865) (lf 1417379) (lf 1417379)) (node (lf 34088887386144) (lf 10469859356) (lf 34088887386144) (lf 34088887386144)) (node (lf 132506252353741) (lf 16107044966) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 2147663892) (lf 68727060930605) (lf 2147663892) (lf 2147663892)) (node (lf 7449485359) (lf 3211559) (lf 7449485359) (lf 7449485359)) (node (lf 6912860231) (lf 548918) (lf 6912860231) (lf 6912860231)) (lf 6376104027))) (node (node (node (lf 1409359877) (lf 1827035) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 508967238281003056) (lf 6509830161) (lf 6509830161)) (node (lf 30239925518358) (lf 3342667) (lf 30239925518358) (lf 30239925518358)) (node (lf 7315529805) (lf 1597547) (lf 7315529805) (lf 7315529805))) (node (node (lf 1155085) (lf 129757741613220) (lf 1155085) (lf 1155085)) (node (lf 1876133) (lf 8389615675) (lf 1876133) (lf 1876133)) (node (lf 16980091037) (lf 9664380944) (lf 16980091037) (lf 16980091037)) (node (lf 62128917192783) (lf 15772418144) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 10537312403) (lf 16175145189) (lf 10537312403) (lf 10537312403)) (node (lf 1053944579064430754) (lf 141304157569248) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 565315) (lf 442403) (lf 565315) (lf 565315)) (node (lf 6107619411) (lf 16108052592) (lf 6107619411) (lf 6107619411))) (node (node (lf 12550643867) (lf 132507057823917) (lf 12550643867) (lf 12550643867)) (node (lf 1450033) (lf 3162411) (lf 1450033) (lf 1450033)) (node (lf 56630687883271) (lf 15301640246) (lf 56630687883271) (lf 56630687883271)) (lf 53332555816989))) (node (node (node (lf 13221798021) (lf 53332622835744) (lf 13221798021) (lf 13221798021)) (node (lf 15100813469) (lf 8892402629997261095088) (lf 15100813469) (lf 15100813469)) (node (lf 104466222637210) (lf 3318163) (lf 104466222637210) (lf 104466222637210)) (node (lf 15906513101) (lf 16913031292) (lf 15906513101) (lf 15906513101))) (node (node (lf 112710479126669) (lf 468430992672604198) (lf 112710479126669) (lf 112710479126669)) (node (lf 56628540137479) (lf 68727664902204) (lf 56628540137479) (lf 56628540137479)) (node (lf 1432179320012849198) (lf 9664659472) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53331750395921) (lf 15301656676) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 1237015) (lf 876643) (lf 1237015) (lf 1237015)) (node (lf 7315234853) (lf 3260675) (lf 7315234853) (lf 7315234853)) (node (lf 1613893) (lf 1335382) (lf 1613893) (lf 1613893)) (node (lf 1605780) (lf 16913358972) (lf 1605780) (lf 1605780))) (node (node (lf 51129237020685) (lf 8855504637150434525356) (lf 51129237020685) (lf 51129237020685)) (node (lf 7583703057) (lf 3326251) (lf 7583703057) (lf 7583703057)) (node (lf 57179973926980) (lf 16107044918) (lf 57179973926980) (lf 57179973926980)) (lf 68725987057693)))) (node (node (node (node (lf 1597573) (lf 1576312652513886286) (lf 1597573) (lf 1597573)) (node (lf 999903581619568782) (lf 13503521126143666798638) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 132503030833297) (lf 3293509) (lf 132503030833297) (lf 132503030833297)) (node (lf 12175328519692063703106) (lf 15033172035) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 4765048839) (lf 486445941139456068) (lf 4765048839) (lf 4765048839)) (node (lf 1351843) (lf 1007699) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 3342703) (lf 8389107757) (lf 8389107757)) (node (lf 6376005711) (lf 1925206) (lf 6376005711) (lf 6376005711))) (node (node (lf 7674638256168252850312) (lf 7047274597) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1044931881714614408) (lf 17181941948) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 4094042145) (lf 123155772080156) (lf 4094042145) (lf 4094042145)) (node (lf 132506252353743) (lf 138553766936676) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 5838921751) (lf 68727060930661) (lf 5838921751) (lf 5838921751)) (node (lf 1433647) (lf 3277077) (lf 1433647) (lf 1433647)) (node (lf 11953940561512599404548) (lf 16107462768) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 47834259308566))) (node (node (node (lf 1597587) (lf 15101321423) (lf 1597587) (lf 1597587)) (node (lf 6509830173) (lf 1974385) (lf 6509830173) (lf 6509830173)) (node (lf 12617810068) (lf 3244363) (lf 12617810068) (lf 12617810068)) (node (lf 1053962173398220994) (lf 835651) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 139273) (lf 129757943210148) (lf 139273) (lf 139273)) (node (lf 1315106069256880132) (lf 679987) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16980091067) (lf 10939924496) (lf 16980091067) (lf 16980091067)) (node (lf 1712209) (lf 125359358771296) (lf 1712209) (lf 1712209))) (node (node (lf 1946329107) (lf 66528037642341) (lf 1946329107) (lf 1946329107)) (node (lf 1433763) (lf 17249050849) (lf 1433763) (lf 1433763)) (node (lf 4161142816) (lf 15771861020) (lf 4161142816) (lf 4161142816)) (node (lf 123709085556881) (lf 983142) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 2147663880) (lf 68726792429645) (lf 2147663880) (lf 2147663880)) (node (lf 4228243495) (lf 3227943) (lf 4228243495) (lf 4228243495)) (node (lf 6912925767) (lf 1597494) (lf 6912925767) (lf 6912925767)) (lf 6376087635))) (node (node (node (lf 4630585349) (lf 1827023) (lf 4630585349) (lf 4630585349)) (node (lf 794657) (lf 508967238012370992) (lf 794657) (lf 794657)) (node (lf 34088551759894) (lf 3277149) (lf 34088551759894) (lf 34088551759894)) (node (lf 6241755205) (lf 16107724912) (lf 6241755205) (lf 6241755205))) (node (node (lf 9887797121270329483268) (lf 61029808136231) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15369347237) (lf 2072701) (lf 15369347237) (lf 15369347237)) (node (lf 1564735) (lf 125353990062096) (lf 1564735) (lf 1564735)) (node (lf 6510223437) (lf 131956428636256) (lf 6510223437) (lf 6510223437))) (node (node (lf 1220755) (lf 1925227) (lf 1220755) (lf 1220755)) (node (lf 3288703013) (lf 3195139) (lf 3288703013) (lf 3288703013)) (node (lf 581699) (lf 1335350) (lf 581699) (lf 581699)) (node (lf 5839151123) (lf 983147) (lf 5839151123) (lf 5839151123))) (node (node (lf 14698127515) (lf 139104396091597) (lf 14698127515) (lf 14698127515)) (node (lf 7583703087) (lf 3244331) (lf 7583703087) (lf 7583703087)) (node (lf 4765294601) (lf 835638) (lf 4765294601) (lf 4765294601)) (lf 68725718605853))) (node (node (node (lf 2617319431) (lf 53332488618016) (lf 2617319431) (lf 2617319431)) (node (lf 15100813457) (lf 9445818464107209818288) (lf 15100813457) (lf 15100813457)) (node (lf 1548349) (lf 3211631) (lf 1548349) (lf 1548349)) (node (lf 15906480325) (lf 15033172054) (lf 15906480325) (lf 15906480325))) (node (node (lf 11745239183) (lf 495453140528185382) (lf 11745239183) (lf 11745239183)) (node (lf 10846928735012479320070) (lf 68727664771132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1564859) (lf 10940022812) (lf 1564859) (lf 1564859)) (node (lf 7584096337) (lf 15301697636) (lf 7584096337) (lf 7584096337))) (node (node (lf 3691175955) (lf 1007723) (lf 3691175955) (lf 3691175955)) (node (lf 7315365933) (lf 3293443) (lf 7315365933) (lf 7315365933)) (node (lf 6778626117) (lf 15033720928) (lf 6778626117) (lf 6778626117)) (node (lf 14497120404) (lf 16107110512) (lf 14497120404) (lf 14497120404))) (node (node (lf 2213753419977885646860) (lf 9298240007368015970476) (lf 2213753419977885646860) (lf 2213753419977885646860)) (node (lf 11216124826914795126800) (lf 3178801) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 57179302821896) (lf 983094) (lf 57179302821896) (lf 57179302821896)) (lf 12839492372788972978204)))))
set_option maxRecDepth 65536 in
private def p2709294 : Prog := (q (q (q (q (q (q (q (q (w 0x1b21f2c11f0591 0xbc03743e780ce 0xfae154811287d3 0xbc21f6c2af03c9) (w 0x88c11c42f18646 0xfc6196830c87df 0x3521f9c2ab03c5 0x29c05880b50782)) (q (w 0xfd616782c68163 0x61c17d831d0625 0xb8c17e43f78196 0x4d416342fd8196) (w 0xda41cc801087f3 0xbee17d80ca8733 0x8721fdc2670581 0x5740be43fd837e))) (q (q (w 0x4bc09980d487ff 0x10061528228825f 0xb8203bc07703e1 0x6fc10f42e185c6) (w 0x52a201c09705c7 0x9b415e4405812e 0x102604b83fc880f 0xb6616d82d90005)) (q (w 0x89a16dc2f70195 0xc3c0c342f7854a 0x4c409680d4861f 0x4c610a8076825b) (w 0x472205c02900e1 0x19c0f3407580ea 0x10360168070823b 0x452207c0670229)))) (q (q (q (w 0x19c208c1e7055e 0x105607e81508827 0x8240c383f10631 0x105e07e833087e3) (w 0x67e119819f045d 0x54220cc08d07cd 0x8e220dc129011a 0x60220ec1e70556)) (q (w 0xfc023441f8386 0x108e01d80848843 0x8fa212c2ab0479 0x99c15e44278502) (w 0x109621281e68853 0x8aa215c16f03d1 0x5bc0f3442d82ba 0x10c60ae8182885f))) (q (q (w 0x8ea170c2e10005 0x88c11e44338446 0xd0221bc16f086b 0xa3221cc3810252) (w 0x98413e428d84c6 0x9fe130827e84fb 0x30205fc0a3017d 0x5540b340c18146)) (q (w 0x2b605080ac82ab 0x2ba0b3c25b050d 0x91c21b40a18142 0xa1e16f8002815f) (w 0xa16bc2d70005 0xbd4065400385ba 0x32e17c80ca85bb 0x61a16fc30b030d))))) (q (q (q (q (w 0xc440c342f5861a 0xc2e189818685f3 0xb720c3c315030d 0xcac16f42dd8656) (w 0xb5e19682d685bf 0xba217ac32d05e9 0xca417742e98652 0xc16194830485df)) (q (w 0x32a001c3230005 0xc8c17c40cb8646 0xc1e18e830685f3 0xc2a143c31d050d) (w 0x62c008430b863a 0x56e0ad80108317 0x42186c3950021 0x624008415382a6))) (q (q (w 0x6360c680108313 0x42188c38d0021 0xe5c0084313873a 0xc761c28010862b) (w 0x42191c36f0021 0xe2400843298722 0xcb619980108657 0x63a008c3430021)) (q (w 0x1c0c7400f801e 0x2e005818e800f 0x54a0c7c3650619 0xd84188415386b2) (w 0xc461b58312861b 0xc72189c3670629 0xd5c191431586ba 0xc8e1b18328863b)))) (q (q (q (w 0xcb2194c35f0655 0xcfc008432b865e 0x2c00783988023 0xb1a196c3d9000e) (w 0xcbe161827d01c6 0x61a199c05f05b1 0x44a0dac1b50376 0xabc0894343821a)) (q (w 0xe00182e686bf 0xa1a173c05903b5 0x96c149436f809e 0x6b4149438584b2) (w 0xcce03183328713 0x96412f82bd07b5 0xe4612f82ba871b 0x45a1cac2b5057d))) (q (q (w 0xe421cbc0eb01d2 0x364160439184b2 0xe56091839481b3 0x8f2001c00300a5) (w 0x3a42194025804a 0x88c114405381da 0x6ac0d6823881d3 0x8e011802481db)) (q (w 0x7fa012c223044d 0xbe416c8317009e 0x664113439d861e 0x10de11180228867) (w 0xa17bc2f70579 0x740ad404b8096 0x60e0e08182803b 0x1c007800b0619)))))) (q (q (q (q (q (w 0x36606d80d88383 0xb1200ec0a70039 0x4ce099827984f2 0x11602081cb0089) (w 0x4ca162c2cd058d 0x2c18a4133859a 0x10ee1d3800f000e 0x52a09ec3030279)) (q (w 0x5fa181c1230272 0x15c0ed416382c6 0x3540978278887b 0x10fe09a834e84f3) (w 0x87a104c1ed0411 0x7f410d41bd837a 0x16402d80108883 0x7cc1f8405780ae))) (q (q (w 0x9de13b82c280b7 0x89a0c1c02f0305 0x5f2221c15f04de 0x3b410e44458356) (w 0x5b60b6817c888f 0x6a60d481a50471 0xc7c0b34447888e 0x3e607c81508893)) (q (w 0xa5206ec0dd0159 0x9c4161444b84ce 0x9d405b822e889b 0x113e017841e816f) (w 0x11460f982030435 0x542171c1f905c5 0x47206cc12701b2 0x1b2229c15902ae)))) (q (q (q (w 0x23c10f4455811a 0x116604b806c88af 0xb0a145c28b0595 0xb3c161445b859a) (w 0x117e0e9822088bb 0x83c165446185a6 0x85c16544638512 0xbc03844658512)) (q (w 0xf9e04783e688cf 0xdb61c1845306d9 0x4a4229c08d0295 0x7c610581f088d3) (w 0x78a203c127080d 0x1220abc15902ae 0xa8201ec1d1007a 0x9c422d40498512))) (q (q (w 0x78e078816683a3 0x1d2144c3ed0229 0x3540968075827e 0x2fa081c1070206) (w 0x41e11c823d01e2 0x6e415d819702f9 0x94c1e642a184d6 0xfb4089445b849a)) (q (w 0x46c06a43ed80ce 0x46e16382c301c6 0xa640a8826507c9 0x26607e81c50132) (w 0xd5405280a3081d 0x25c0a840a386b6 0x7161228434814b 0x3a21aac245086d))))) (q (q (q (q (w 0x1441b740e9848a 0xb4422f435b8146 0x75c03081e686df 0x5bc11c43e582de) (w 0xf040e042398446 0x103e00f80be8383 0x10d617a8319040d 0x4520efc3ff03bd)) (q (w 0xf0a21bc069021a 0x10a222fc25304a2 0x73411044018802 0x3e604980f8839b) (w 0x11ae10e81930435 0xb8216bc0a305ad 0x28c16c42e18146 0xa1e051828685b3))) (q (q (w 0xbf217dc0a305f5 0x28c16d42fd8146 0xb7605182dc85b7 0xfda065c0a30195) (w 0x28c1ce43f78146 0xe0518002873b 0xcca025c0a30095 0xbcc06040a38146)) (q (w 0xbe418b4333850e 0xc5e0df829685f3 0x212220c0910881 0xc3a071c0e501c6) (w 0xf52072c2050406 0x8ba225c3dd0896 0x34c06883c10162 0xd7c08e446d84c2)))) (q (q (q (w 0x30c087435f80ce 0x50c033806d009a 0x8dc08e40c3823e 0xa5415482a7022a) (w 0xb3c1ee82670852 0x84c08482cb07aa 0x25c04983b50676 0xf2c07a826300ce)) (q (w 0x11c621783ca88df 0x11ba216c42d03b9 0x5441e58245026e 0xdec07a846d0186) (w 0x42422540c3874e 0x45c19d82370592 0x47c1af80670126 0x914061814f0292))) (q (q (w 0xf2c07a826108da 0x53a061c37b074e 0x5bc1af4149812e 0x30e06183d88897) (w 0x10960ba806b0849 0xe9a061c0c50185 0xa1c17940c582de 0x1640ef446d820e)) (q (w 0xbc062818083bf 0x1b2062c1af0676 0x374113446f80be 0x7ac0ef40dd8456) (w 0x7f41a783a702de 0x93410f821903bf 0x12a115c3d9012e 0x6bc11540198032))))))) (q (q (q (q (q (q (w 0x30c1308263053a 0x114417a404b87aa 0x8e40788167063e 0x110c22383a7015e) (w 0x95c12a83c10446 0x93404b83d50726 0x12e1e5804b07b2 0x12c1ea82d10769)) (q (w 0xed40e9833a8097 0x312115c0970126 0xa7c1e5824103a6 0x98413180c30536) (w 0x77c10f40c587aa 0x8ac1e580c5076a 0xa6c14f8241035e 0x30c13082630096))) (q (q (w 0x10cc10f404b87aa 0xc02061c1b702be 0x3fc016802b05ae 0xf7416683d4818b) (w 0x98402583dd0586 0xacc0f682ba8097 0x8740f981b483a7 0x19417041df8436)) (q (w 0x98422e422b80c2 0xfda14dc3dd076a 0x8dc0b9829504d6 0x75420383cb0492) (w 0x4ec0f481e5054e 0xdec03381390512 0xf64025839304ae 0x5416c42958536)))) (q (q (q (w 0x1b416d802703ae 0xa240f481e500de 0x5141bd80670272 0x95c14a80fb01ee) (w 0xdea013c04b0726 0x10241d3802707da 0x57c0be40278096 0x8400f841082bf)) (q (w 0xe74201428980ce 0x814025839304ae 0xa5600a80270406 0x87c0fd843f0591) (w 0xa52130c2610376 0x19c036806f0512 0xa6c04b826106f6 0x9861d3804b07ba))) (q (q (w 0xa561c982570869 0x6b41af8145052d 0xa6214dc1a70356 0x51416082998326) (w 0x43a0a1c26b0286 0xafc133811f0162 0x34415981ed03a6 0x12c130802701a6)) (q (w 0xaec0a382988163 0x9ac0a183eb057a 0xd3c02c80b1052a 0x19c013808d0536) (w 0x2c6025826106f6 0x34601381ef08e1 0xf2c0d581ad0839 0xf9416b40d3852a))))) (q (q (q (q (w 0xf2c0c282070632 0x5414480d101a6 0xdec033806d00de 0xe9c05880270726) (w 0xaec0c982928163 0x69c22240d184d6 0xfda069c3f702ba 0xb5416540d181a2)) (q (w 0xa3c13180270402 0xadc05882190096 0x3420a1c13704c2 0xf2c11b80bb080e) (w 0xfac08981170216 0xdec033814306be 0xe4c12b82050406 0x12c13080b1004e))) (q (q (w 0xf640258253074e 0x12e0fc81bc804f 0x8ea058c0bd0849 0xa5a068c0ef01e6) (w 0x79a079c1ad034e 0x42e11582e102ea 0x45e1a583f907a1 0xaf20a1c21306dd)) (q (w 0xfe20a2c123056a 0x51e1b98341059e 0x61612f825d0561 0xd0a0c9c44d06f9) (w 0x9c06a406980d2 0x4b6013812c81ab 0x1a097c027025d 0x9c0054007804e)))) (q (q (q (w 0x3e013800e8017 0x46a0dec02704f1 0x9c081411b804e 0x40e09d82fa804f) (w 0xb240d080e304f9 0xc72071c085058a 0x38a0d0c007001e 0x2c19140e3826a)) (q (w 0xa2a0e9c007001e 0x95e09781ef8282 0x79a011c023020d 0xb2a035c06b02e2) (w 0x95c16241718502 0x48c0a54257859a 0x41e111810684bb 0x1c007800b0021))) (q (q (w 0x9dc12b8215042e 0x532008c33f059a 0x2c0d0405380a6 0x4ec07b814e829b) (w 0x30607780c08343 0x882034c43700d2 0xbc19e425f838e 0x7240e7832c84c3)) (q (w 0x1d603a80d484c7 0x882135c2110659 0x84c19782c3033a 0xb4c226419d859e) (w 0x9c412a822e84f3 0x1d6096807484e3 0x8ea13ec28900dd 0x1ba14ac2850176)))))) (q (q (q (q (q (w 0x9aa14bc02f0126 0xbc0c0420b8416 0xa66115818684d7 0x39214dc0930829) (w 0x4e4081429d85de 0x85410b814c8207 0xa7e09f80d4829b 0x50a0e9c21503a5)) (q (w 0x40344143813e 0x1a612382388003 0x50409fc13f0379 0x24c23341bd86c2) (w 0xa9e10982568473 0xef2158c1c90441 0x9341d842bb849a 0xc061268376858b))) (q (q (w 0xaea197c12f058d 0x93c1b042bb84a2 0x32c09e424f86ce 0x4f604683528197) (w 0xbea19dc1eb03b5 0x1182090c121024a 0x6440bf4125813e 0xcfe0ea81e48323)) (q (w 0x10b20afc1b702bd 0x50408d43438556 0xd3e10b81ee8237 0x19c036804d0675) (w 0xfe41a3808d06e6 0x22e04583e88677 0xab411183330229 0xa240ee815d044e)))) (q (q (q (w 0x1bc0268051009e 0xb2a1b7c06700da 0x4dc0b8411b8236 0x19c0b8c35f083a) (w 0xdec10081e886f7 0xa7a1c9c06706f7 0x4fa14fc465069e 0x74a09fc2cb03de)) (q (w 0x9dc1b18257042e 0x70410a825683a7 0x4fa0dec1bd08ca 0xa04034413f829a) (w 0x7ec10f413f827e 0x6f20e0c1b7029b 0x13c16c41bd86c2 0x52c07d8102869f))) (q (q (w 0x4c03f43a782a2 0x79a009c05100e2 0x1341ce80210686 0x8ac056845500de) (w 0xfdc17481190026 0x2440fd80e5030e 0xda03fc203040a 0x4e08c80810026)) (q (w 0x38a01bc1bb0299 0xbe40ff408180b2 0xa0c0b983ee81c7 0x80c0fa821a8233) (w 0xfdc0098404829b 0xc2c07b80fb0242 0x4e01b82df05ca 0x87410d81f50369))))) (q (q (q (q (w 0xe9c0d0812082e7 0xf220fac30b0377 0x11220fdc25b00d2 0x1a405782f501e2) (w 0x4841d340f183f6 0x5f400b81548243 0xa7420740178302 0x88c14281810186)) (q (w 0x6fc0b78069015e 0x5c18280e480d3 0x87c057c17d032e 0xd601a808482ab) (w 0x38a042c16f0725 0x7a2071c2930332 0x3940bcc21d02f2 0x5402782d90382))) (q (q (w 0x65e0f582e682fb 0x2b40e980e9077d 0xf4c17582cd03a2 0x5f41ad82590192) (w 0x42056c06f002a 0xd42064c2cd07f2 0x86405680c9032e 0x1164037828906da)) (q (w 0x6fc1c240ad80ce 0x8dc1a540c982fa 0x6fc071821e8383 0x79c0cb834d0382) (w 0x32400181d7086e 0x5e41028203015a 0x11640378289002a 0xdb410c82b700ce)))) (q (q (q (w 0x1a40aa40ad812e 0xa034c1bf02de 0x54010817d03ae 0x1bc03681e503d2) (w 0x6c14c40c982ae 0x88c0748227088e 0x44166814d037a 0x7441fc82c304ca)) (q (w 0x3241be82cd04ee 0x2b41bc80ad08d6 0x4fc1ba401187fa 0xd5c166827703a2) (w 0x3ec03f40c9815a 0x5441a080e70026 0x47c09a812f080a 0xde41018205056e))) (q (q (w 0x43a009c0ad06ae 0xb2413280e90156 0x4c036804d00ff 0x92009c0110132) (w 0xb5c17a816504d2 0x194030802305da 0x814111801303c2 0x2b41bc80110406)) (q (w 0x5bc05784028027 0x3241be8013037e 0xdb4056801106f2 0x4405683768023) (w 0x4e1268011812e 0x74a008c45b0021 0x460088013059a 0x4e00882cd0675)))))))) (q (q (q (q (q (q (q (w 0x8e00982d30109 0x4c0118357054d 0x8e01681628027 0x482009c2bb0025) (w 0x96046845506b6 0x18609a805900fd 0x1fe03380b10049 0xa5403f8061068d)) (q (w 0x441d983870446 0x5bc1f2846c8133 0xedc04c83728157 0xb3c04240998022) (w 0x2b6009845f0132 0x6740a8809f082d 0x47c0308341011a 0x26405683f506fa))) (q (q (w 0xdd2030c01308be 0xcbc1a480e700fe 0xefc1e182cf07f2 0x1841d7838b06c2) (w 0x4e009845f0022 0x18620e8111047d 0x2ec01282e7068d 0xe1c03380b10826)) (q (w 0x7ac0b780110766 0x440e883b706e6 0xb3c0c9407f849a 0x604178840e8133) (w 0x10d410381b90636 0x10bc15581d5047a 0x5fa056c16f0856 0xc6416b8161005a)))) (q (q (q (w 0x96c0d68207086a 0xdb420e81e903aa 0x5bc03380b1023a 0xa0c05640af87ca) (w 0x10740ac825b050a 0x1032056c16f085e 0xbb417982d706b6 0x3dc077814e8163)) (q (w 0x2fe04680b1017e 0xb3c10984270235 0x51c1b68357017e 0x2bc04c80ad00ca) (w 0x1fc008816f07ca 0x1fc13c845b0026 0x39c1b740138026 0x45c097808d06ee))) (q (q (w 0x117416783f504ca 0xec41b1838f056e 0x19600983bd0022 0x39c033827d0049) (w 0x45c097808d06ee 0xe3c15b82cf07ea 0x9e41e683630792 0x4c00883b100ca)) (q (w 0x116a03fc2bb00cb 0xec4032807f04f2 0xa1a008c0110026 0xfca009c35b081a) (w 0xfea032c1a9034e 0x9e41d0407f83fa 0x26612982510752 0x1c4026843103b9))))) (q (q (q (q (w 0x6bc04c8335005e 0xac01283708133 0x4dc044805d00de 0x49401f83a90296) (w 0xb1c08f82210132 0x39c04683a50706 0x3f40f783a880bb 0x17404f833502a2)) (q (w 0xb1c1ae812f023e 0x1dc0088345011a 0x1de008835c80bb 0x56037801500d9) (w 0x1b605e81750825 0x8f2044c1ed07e1 0xd54037801f0042 0x861cb814e803f))) (q (q (w 0x8ba02ec20d00b9 0x6a40b64099814e 0x2f6053819e815b 0xbd418c80690411) (w 0x664191828d0346 0x100c1fe81ed0526 0x33c0048005001a 0x904140836506b2)) (q (w 0x1a61b381bf012e 0x2f611780bd04fd 0xb5405fc0110629 0x141cc82810596) (w 0x4dc1008009001a 0x8d409c80d28193 0xb2c1b0809900d2 0x1dc1b582d504ce)))) (q (q (q (w 0x3ec07b82650332 0x4dc06483170526 0xd941ac80a7051e 0x7b410081bf0432) (w 0x94c201809707fa 0x2400680050732 0xae41c483f680d3 0xd941ac825d03f2)) (q (w 0x3ec0f680970296 0xdaa064c14901ee 0xff420180c9017e 0x24002800d04a6) (w 0x1a41b48097037e 0x29c06680bc80d3 0x4a402b810e817b 0x15e0538009023e))) (q (q (w 0x29e12080bd049d 0x29c18e80af06c5 0x1a4147835d0022 0x2400680050732) (w 0xee01d808280d3 0x1a40ad81eb03b1 0xc7410c80ae8107 0x62c21d82530646)) (q (w 0xe64034818d0312 0x34402940698106 0xac05540538446 0x7e410f4083805a) (w 0x7a2055c1b7014f 0x36c0a840bd840a 0x18c03740bf81be 0x9b416040638056)))))) (q (q (q (q (q (w 0xac16c40c98256 0x2541f440cd805a 0x34e1668276819f 0xc4a032c1a500c9) (w 0x6541fb40df80d2 0x5440a582c101d6 0x101206cc0d9072a 0x9341b140e380ae)) (q (w 0x7140f183ee81d3 0x44c060811481df 0x2f60b580bc8183 0x7a010c13b0041) (w 0xe4406c401f848a 0x44e12683d081b3 0x8a207cc12701f1 0x3940b940d781ae))) (q (q (w 0x45e00182d905c2 0x29a08dc35b08dd 0x8141018187036a 0x6440c040a783be) (w 0xc7c19082f5019a 0x4a403f412582ce 0x8140d8821c80ff 0x4fe0fe84568257)) (q (w 0x7f409480d9043d 0x51e09d82dc81b3 0x97a06cc09101b1 0x47c01a4149841e) (w 0x1c4026829b0086 0xd607e8093005e 0xe8a021c01107c1 0x441cf40718022)))) (q (q (q (w 0x53600883a081fb 0x1002093c12705f9 0x80c19f414f84ce 0xfc0a0808682a3) (w 0x1d4096803a807f 0xee02a8073007e 0xabc086806b0005 0x4e40a3403f86da)) (q (w 0x1ae02880a280ab 0x8c2039c01107b5 0x21e13982a30336 0x1d6096842300e9) (w 0x732051c123024d 0x36c06b4123813a 0x36e15482bc81af 0x112093c2d108c5))) (q (q (w 0x1102013c0270072 0xacc10f80d9034e 0xd201cc1fd057e 0x84415840358386) (w 0xf7c1b482a6808b 0xcf404f819c81b3 0x4406c828f0536 0x4a06cc3f5023e)) (q (w 0xea41d3802500be 0x4dc16782130516 0x23407380630296 0xe941ae8345025e) (w 0x4d408f836d01b2 0x94c1e7402587ea 0x441b8405f8496 0x3a41c9835681b3))))) (q (q (q (q (w 0xd8c168816f0732 0x39e18a815b01be 0x3c2096c06706ad 0x5441918223015a) (w 0x15c17b826f025a 0x54c03480110622 0xca4186815b02ba 0x56c1b4831501ce)) (q (w 0x4b6123832280af 0x56a02bc057061a 0x3a60ad836901d2 0x1ba097c27106d5) (w 0x31c18e80290222 0x34407a81670476 0xc9404b80e3014a 0x7cc15280ad0616))) (q (q (w 0x47c16082bd03f2 0x2a4132822d021e 0x15c0748323009a 0x740ad80e70652) (w 0x1a40c7815302ba 0x29412a8098814b 0x2660ad805701be 0x42406380970815)) (q (w 0x60c19580a904aa 0x3a400e815d01be 0x39c194805702b6 0x7406f812f0132) (w 0xda200ec05702b6 0xcb202bc31100ee 0x6240c6818b0022 0x15e18a831100ae)))) (q (q (q (w 0x52203bc2430231 0x27c022409985a2 0xee006803a808b 0x9a052c24501dd) (w 0x26c03a4027800a 0x7e111801e80eb 0x8ca054c25b0249 0x3c2056c255016a)) (q (w 0x4740f481d501da 0x346111816f00ce 0x2940ea810b064d 0x2961f2816f01e2) (w 0x54c22180d10639 0x4b4191822300d2 0x2b4186831500ae 0x8c200ec0df003a))) (q (q (w 0x107a02bc27302d2 0x5a034c33d04c2 0xb8418783090366 0xb6016802b019a) (w 0x2b60f381ab03c9 0x95413a81050545 0x60403280a4819b 0x5bc04184430046)) (q (w 0x72032c223049a 0x1e007800b000e 0x1a005c0d70205 0x71c024400f8082) (w 0x95405a8087000e 0x23c01b404185a2 0xbbc00082d8806f 0x2ac07283fc8003))))))) (q (q (q (q (q (q (w 0x20e13d845c8093 0x37a017c02f0189 0xe2043c0310066 0x95406340398252) (w 0x2400e408f816a 0x119a002c00d000a 0x24401c4009812a 0x18c08d8012801b)) (q (w 0xf400780468027 0x72c003400f8136 0x26c084803d001e 0x7240e78006801f) (w 0x76018801c8073 0x2641688123000d 0x1406a4031813a 0x11e0028256807b))) (q (q (w 0xa7a03ac00500e9 0x4c40184005800a 0x24603c803c8063 0x8c2019c0330039) (w 0x2cc13a81af07fe 0xf4204ac16f019a 0xb40c0407180e2 0x2661778106805b)) (q (w 0xe92052c0d90701 0x40421040b380e6 0xc61098030818b 0x1841f281510151) (w 0x9340b7835f0276 0x1c4030c067017a 0x29414783ad0736 0xf8412480848153)))) (q (q (q (w 0xeb410c80a905aa 0x212054c0a500e2 0xeec16880710226 0x2ba042c3ad0152) (w 0x2141f080710492 0x21605283ad0152 0x3dc00b83070241 0xdc0fa80f30356)) (q (w 0xde0e88084802f 0x7b417380170689 0x100c04b81eb043a 0x441c18219037e) (w 0x11419a401784a6 0x47c02e829b000e 0xe7c1fa82cf0106 0x441d48225002e))) (q (q (w 0x2940598085006e 0x1341f3837e8023 0x7ac173835303b6 0x5e00883ab0432) (w 0xf3c02f816f02e1 0xf7c105837f00ce 0xee416781d10106 0x441f183ab002e)) (q (w 0x1d404380c48023 0x27c10980590076 0xb6c1598406802f 0x640044037861e) (w 0x72004c183019e 0x26c00780270076 0x10ec10b8009066a 0x3403183450262))))) (q (q (q (q (w 0xe7c008836d012e 0x2d41d4825500ae 0x6412683a28033 0x4fc0cb83448033) (w 0x4400c839f037e 0x75c0c2830e8033 0xac01f80030002 0x2ac095806f002a)) (q (w 0x18404b800d08b2 0x6033815106da 0xec200ec0190022 0x741628027815e) (w 0x28c1d3401d8032 0x61405680a70616 0xa24001810d03ae 0x684171806f002a))) (q (q (w 0xdb404b800d08b2 0x44015c06702a2 0x9a01dc01d0032 0x7401d801904a6) (w 0x7601883448033 0x9e07c81430669 0x3fc045806b0471 0x9c02a82db05fe)) (q (w 0xe3422980eb0272 0xadc00e81290836 0x641d4801106da 0xee12680ae804f) (w 0x2c405f80db0181 0x1bc0108063005e 0x4a4046841b009e 0xdb4018834b0832)))) (q (q (q (w 0x4410c803b00ce 0x86401d83cc805f 0x9e00c8027005e 0xcd4017c039002d) (w 0xa3c04e80350262 0xe600983a6806b 0xd41a28129011a 0xfe008836d074a)) (q (w 0xce4022c131005d 0xec03382970696 0xfe10c803f051e 0x4a4046838d0071) (w 0x441b682b7007e 0x23a00cc019004e 0x9e01482610212 0xd4a01cc0190755))) (q (q (w 0x1ba01fc1eb05ce 0x25c20980b9004e 0xf7c1e7816f00ce 0x9e00c83b90072) (w 0x17c1e7816f06f5 0xadc013828f05aa 0x6401c80670022 0x1e405b803c804f)) (q (w 0x49c0f7832d03e2 0xf609b82d10416 0x15c01e844b0071 0x640138255016a) (w 0x5a01ec019079e 0x4c4034801784c6 0xe40b7802706a6 0xf3c01e83df00be)))))) (q (q (q (q (q (w 0x1f4070404d8032 0x28407d80c904da 0x1441ad82eb05f6 0x2ec02681290832) (w 0xf3c036816f0826 0xf7c1eb836d044a 0x4400c803d0606 0x4c400b40398072)) (q (w 0xe4049813d067a 0x5e0138019007a 0x341a0401986e2 0xdb400881eb05ce) (w 0xdf2013c01706e6 0x11419840398062 0xf6147816f089e 0x7c201cc03906ee))) (q (q (w 0x84c020828b0122 0x106c23480f5026e 0xddc04a83410022 0x10601c82d104aa) (w 0xa840fb82910059 0x32c15a8395028a 0xde41b6816f07ca 0x106c07b80fb08d2)) (q (w 0x1041be834106ee 0xc0400882250072 0x4601380170032 0x46008801706fd) (w 0xdfa00bc0f907ed 0x10c1ef4019814a 0xf140a683c6804f 0xdb4009402d8022)))) (q (q (q (w 0xe612380988027 0x5a020c0110049 0x75c19b80ad0096 0xa240018131001e) (w 0xc0c00a83490052 0x114422c802100de 0xefc0338097001a 0xe8401d80110742)) (q (w 0xac05740038022 0xb400183c308be 0xdb41e283750742 0x85402340038022) (w 0xb340998005000e 0x224201400581a6 0x25c22380c307fa 0xe94122822301fa))) (q (q (w 0x1041b680050752 0x1162003c3ad06e2 0x57c04b8061022e 0x5bc01d83e50046) (w 0x1cc00c806d00ce 0xc122836d000e 0xf9a00bc3ab000f 0x6604b81bb06b6)) (q (w 0x8e008809b0101 0xcf4011801906a5 0x1401381bf04d6 0x91c0b7806d0772) (w 0xdfc1f18017004a 0xc1b6800707ae 0x16c1fe40058022 0xcc00783a90806))))) (q (q (q (q (w 0x7ac19a8131087a 0x111c1a284430012 0x86404b801f001a 0xe94002822306da) (w 0xea2003c003048a 0x2603d8035003a 0x106c009800b08d1 0x241a2400b811a)) (q (w 0xe94003839f0016 0xc111824506e2 0x182003c3ab000a 0x261b6803b0056) (w 0x1940b780390091 0xde41b68097003e 0xdb4032400b8012 0x2c1b98245007a))) (q (q (w 0x10a4032400b8012 0x14c06b80cb056a 0x10e4046841b08d2 0x241bc800b0682) (w 0xadc111836d048a 0x260038003000a 0x3c2005c2050881 0x2c03f82030886)) (q (w 0x2e12382230882 0x2403d8219007d 0x3e018802e801b 0xcf4098800d0772) (w 0x1c1bf8067052e 0x6c1a7400d8012 0xbdc22180370832 0xf7c1338077029e)))) (q (q (q (w 0x4a400583b90286 0x88c181800d06a6 0x104c05d806d07ae 0xa5c19e824702de) (w 0x14003837f00ce 0xe004836d0006 0x4f41dc8131001d 0xa5c19e8003012e)) (q (w 0x1c004837f00ce 0x601580008007 0xce2002c0030745 0x414b83b1001e) (w 0x19c038834b0262 0xef2000c0050006 0x4740bd817701ba 0xbac08a82ad055e))) (q (w 0x13c144835b0666 0x11540378021002a 0xc0338001011a 0xddc008800506da) (w 0xc1e740018006 0x2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2709294 : (runProg 5 (evenMask 217) (s2709294,get4 s2709294 0) p2709294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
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
  have u90 := (R (R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96) u124 124)
  have u84 := (R (R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2709294 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2382,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z695 u142 142),Z2806,(R Z695 u142 142),(R Z695 u142 142)⟩,⟨(R u84 Z1214 84),Z3546,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z4063 u91 91),(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩⟩,⟨⟨(R u1 Z92 1),(R Z2485 u110 110),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2910,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u32 Z1503 32),Z3821,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u101 Z1941 101),(R Z4125 u107 107),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u79 Z335 79),Z2647,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z959 u20 20),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z3945 u91 91),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2029 36),Z4143,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩,⟨⟨(R u12 Z516 12),(R u101 (R u85 Z2736 85) 101),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1102 u150 150),Z3327,(R Z1102 u150 150),(R Z1102 u150 150)⟩,⟨(R u36 Z1725 36),Z4002,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2188,Z4163,Z2188,Z2188⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z2408 u15 15) u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z775 79),(R u127 Z2840 127),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u84 Z1227 84),Z3641,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u101 Z1890 101),Z4086,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z141,(R (R Z2563 u58 58) u178 178),Z141,Z141⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2925 57),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u32 Z1516 32),Z3854,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u37 Z1961 37),(R Z4129 u107 107),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z405,Z2652,Z405,Z405⟩,⟨(R u21 Z1048 21),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u21 Z1048 21),(R u21 Z1048 21)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3953,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩,⟨Z2046,(R Z4148 u115 115),Z2046,Z2046⟩⟩,⟨⟨Z528,Z2765,Z528,Z528⟩,⟨(R u21 Z1130 21),Z3491,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u106 Z1755 106),(R Z4012 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u79 Z2417 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u32 Z793 32),Z2875,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨Z1358,Z3666,Z1358,Z1358⟩,⟨(R u37 Z1906 37),(R Z4090 u115 115),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u84 Z173 84),(R Z2590 u113 113),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u90 (R u84 Z920 84) 90),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u90 Z1543 90),(R Z3902 u91 91),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u36 Z2016 36),(R Z4134 u115 115),(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩,⟨⟨(R u12 Z470 12),(R u36 Z2661 36),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u85 Z1068 85),(R u127 Z3298 127),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z3957,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160)⟩,⟨Z2053,(R Z4152 u115 115),Z2053,Z2053⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2790,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1142 21),Z3503,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u36 Z1774 36),(R (R Z4055 u91 91) u107 107),(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2435,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z797 32),(R (R Z2885 u64 64) u184 184),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u21 Z1461 21),Z3752,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z1913 37),(R Z4098 u124 124),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z284,(R (R Z2615 u59 59) u179 179),Z284,Z284⟩,⟨Z936,Z3178,Z936,Z936⟩,⟨(R u32 Z1554 32),(R Z3911 u115 115),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u36 Z2023 36),(R Z4138 u124 124),(R u36 Z2023 36),(R u36 Z2023 36)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R u37 (R u21 Z2710 21) 37),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u21 Z1078 21),Z3321,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3991,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),(R Z4157 u124 124),(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z660 79),Z2794,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1196 32),Z3522,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u36 Z1825 36),(R Z4059 u91 91),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2343⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2383,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z718,Z2812,Z718,Z718⟩,⟨Z1218,Z3610,Z1218,Z1218⟩,⟨(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z4083 u107 107),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u36 Z1844 36) u44 44) u164 164)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z2490 57),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2911,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1504 32),Z3823,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z1958,(R (R Z4126 u107 107) u115 115),Z1958,Z1958⟩⟩,⟨⟨(R Z379 u136 136),Z2648,(R Z379 u136 136),(R Z379 u136 136)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R u32 Z1609 32),Z3948,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u36 Z2030 36),Z4144,(R u36 Z2030 36),(R u36 Z2030 36)⟩⟩,⟨⟨(R u12 Z520 12),(R u101 (R u85 Z2742 85) 101),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u85 Z1111 85),Z3328,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u36 Z1728 36),(R Z4004 u115 115),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z4165 u124 124),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z2411 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u12 Z788 12),(R u127 Z2841 127),(R u12 Z788 12),(R u12 Z788 12)⟩,⟨(R u57 Z1248 57),Z3661,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u101 Z1894 101),Z4087,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z2565 u58 58) u178 178),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨Z883,(R u57 Z2926 57),Z883,Z883⟩,⟨Z1520,Z3866,Z1520,Z1520⟩,⟨(R u37 Z1969 37),(R (R Z4130 u107 107) u124 124),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u1 Z408 1),(R u36 Z2653 36),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u127 (R Z3261 u125 125) 127),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z3954 u115 115),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160)⟩,⟨Z2047,(R Z4149 u115 115),Z2047,Z2047⟩⟩,⟨⟨Z532,Z2767,Z532,Z532⟩,⟨(R u21 Z1131 21),Z3495,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u36 Z1770 36),Z4014,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R (R (R Z2274 u76 76) u100 100) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 (R u79 Z2418 79) 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 (R u12 Z794 12) 32),(R (R Z2880 u64 64) u184 184),(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z3668,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1907 37),Z4092,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z2591 u113 113) u122 122),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z922 84),(R u57 Z3111 57),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u90 Z1544 90),Z3905,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u36 Z2017 36),Z4135,(R u36 Z2017 36),(R u36 Z2017 36)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R u36 Z2664 36),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u85 Z1073 85),Z3304,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1659,(R Z3958 u124 124),Z1659,Z1659⟩,⟨Z2057,Z4154,Z2057,Z2057⟩⟩,⟨⟨(R u79 Z645 79),Z2791,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u21 Z1144 21),Z3505,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1782,(R Z4056 u91 91),Z1782,Z1782⟩,Z2332⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z805 79),Z2907,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨(R u85 Z1475 85),Z3754,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1932 101),Z4099,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z287,(R (R Z2616 u59 59) u179 179),Z287,Z287⟩,⟨Z954,(R (R (R Z3179 u58 58) u64 64) u190 190),Z954,Z954⟩,⟨(R u32 Z1558 32),Z3913,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2025,Z4139,Z2025,Z2025⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R u37 (R u21 Z2716 21) 37),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u21 Z1080 21),Z3322,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z3997 u107 107),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z4158,(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122)⟩⟩,⟨⟨Z671,Z2796,Z671,Z671⟩,⟨(R u32 Z1197 32),Z3524,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u36 Z1828 36),(R Z4060 u91 91),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2387,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z723 u110 110),Z2813,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u84 Z1221 84),Z3635,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u37 Z1873 37),(R Z4084 u107 107),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R u1 Z103 1),Z2541,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2923 57),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u32 Z1514 32),Z3824,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u37 Z1959 37),(R Z4127 u107 107),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z403,Z2649,Z403,Z403⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (R Z3206 u122 122) u125 125),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u32 Z1614 32),(R Z3951 u107 107),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2031,(R Z4145 u124 124),Z2031,Z2031⟩⟩,⟨⟨(R u12 Z521 12),Z2753,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u85 Z1112 85),Z3372,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1731,Z4007,Z1731,Z1731⟩,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u79 Z2412 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 (R u12 Z789 12) 32),(R Z2855 u115 115),(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,⟨(R u57 Z1251 57),Z3663,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u101 Z1898 101),Z4088,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z2579,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨(R (R Z904 u20 20) u26 26),(R u57 Z2927 57),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u90 Z1532 90),Z3868,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u37 Z1972 37),(R Z4131 u107 107),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨Z459,(R u36 Z2655 36),Z459,Z459⟩,⟨(R u85 Z1061 85),(R u127 Z3292 127),(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨(R (R (R u32 Z1630 32) u64 64) u160 160),Z3955,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R u32 Z1630 32) u64 64) u160 160)⟩,⟨Z2051,(R Z4150 u115 115),Z2051,Z2051⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2768,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1133 21),Z3500,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u36 Z1771 36),(R Z4051 u91 91),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u37 Z2278 37)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R u79 Z2424 79) 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u12 Z795 12),(R (R Z2881 u64 64) u184 184),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z3670,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1908 37),Z4093,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z247,(R (R Z2592 u113 113) u122 122),Z247,Z247⟩,⟨(R u90 (R u84 Z924 84) 90),(R u57 Z3112 57),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u90 Z1545 90),(R Z3908 u107 107),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2019,Z4136,Z2019,Z2019⟩⟩,⟨⟨(R u90 Z491 90),(R u84 Z2686 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z3316 u96 96) u124 124),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z3985 u91 91),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2076 57),Z4155,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R u79 Z647 79),Z2792,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1182,Z3517,Z1182,Z1182⟩,⟨Z1785,(R Z4057 u91 91),Z1785,Z1785⟩,Z2333⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z807 79),Z2908,(R u79 Z807 79),(R u79 Z807 79)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3756,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u101 Z1934 101),Z4100,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z288,(R (R Z2618 u59 59) u179 179),Z288,Z288⟩,⟨Z956,(R (R (R Z3180 u58 58) u64 64) u190 190),Z956,Z956⟩,⟨(R (R Z1579 u15 15) u63 63),(R Z3915 u124 124),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2026,(R Z4141 u115 115),Z2026,Z2026⟩⟩,⟨⟨Z512,(R u37 (R u21 Z2719 21) 37),Z512,Z512⟩,⟨(R u21 Z1083 21),Z3323,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1712,(R Z3998 u107 107),Z1712,Z1712⟩,⟨(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z4159,(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122)⟩⟩,⟨⟨Z689,Z2802,Z689,Z689⟩,⟨(R u32 Z1202 32),Z3525,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z4061 u91 91),(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u36 Z1839 36) u44 44) u164 164)⟩,Z2345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2406 u15 15) u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z774 79),(R Z2830 u63 63),(R u79 Z774 79),(R u79 Z774 79)⟩,⟨Z1224,Z3639,Z1224,Z1224⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4085,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z2562 u58 58) u178 178),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2924 57),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u32 Z1515 32),Z3825,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u37 Z1960 37),(R Z4128 u107 107),(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z404,(R u36 Z2650 36),Z404,Z404⟩,⟨(R u84 Z1038 84),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u32 Z1620 32),Z3952,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2045,Z4146,Z2045,Z2045⟩⟩,⟨⟨(R u12 Z522 12),Z2764,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1129,Z3417,Z1129,Z1129⟩,⟨(R Z1737 u42 42),Z4010,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z2416 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u12 Z790 12),Z2859,(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z3665,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4089 u115 115),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z2589 u113 113) u122 122),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z907 u20 20) u26 26),(R u57 Z2928 57),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u90 Z1533 90),Z3899,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2011,Z4133,Z2011,Z2011⟩⟩,⟨⟨(R u12 Z460 12),Z2658,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u85 Z1065 85),(R u127 Z3293 127),(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3956,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩,⟨Z2052,(R (R Z4151 u115 115) u124 124),Z2052,Z2052⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2770,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1140 21),Z3501,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u36 Z1773 36),(R Z4052 u91 91),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u37 Z2287 37)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R u79 Z2428 79) 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 (R u12 Z796 12) 32),(R (R Z2884 u64 64) u184 184),(R u32 (R u12 Z796 12) 32),(R u32 (R u12 Z796 12) 32)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z3746,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1910 37),Z4096,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R Z270 u5 5),Z2613,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u90 Z927 90),Z3158,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1553,Z3910,Z1553,Z1553⟩,⟨(R u36 Z2022 36),Z4137,(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z2700,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u21 Z1077 21),Z3319,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z3986 u91 91),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2080 57),(R Z4156 u124 124),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R u79 Z648 79),Z2793,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1191 32),Z3521,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u36 Z1822 36),(R (R Z4058 u91 91) u115 115),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2339⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z812 79),Z2909,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1500,Z3820,Z1500,Z1500⟩,⟨(R u101 Z1937 101),(R Z4124 u107 107),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2619 u59 59) u179 179),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z957 u20 20),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3942,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2028 36),Z4142,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩,⟨⟨(R u12 Z515 12),(R u37 (R u21 Z2720 21) 37),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u21 Z1085 21),Z3325,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u36 Z1724 36),Z4000,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R u106 Z2169 106) u110 110) u122 122),(R Z4162 u124 124),(R (R (R u106 Z2169 106) u110 110) u122 122),(R (R (R u106 Z2169 106) u110 110) u122 122)⟩⟩,⟨⟨(R Z692 u142 142),Z2803,(R Z692 u142 142),(R Z692 u142 142)⟩,⟨(R Z1205 u20 20),Z3545,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z4062 u91 91) u124 124),(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R u36 Z1842 36) u44 44) u164 164)⟩,(R Z2354 u42 42)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2709294 ok2709294)
