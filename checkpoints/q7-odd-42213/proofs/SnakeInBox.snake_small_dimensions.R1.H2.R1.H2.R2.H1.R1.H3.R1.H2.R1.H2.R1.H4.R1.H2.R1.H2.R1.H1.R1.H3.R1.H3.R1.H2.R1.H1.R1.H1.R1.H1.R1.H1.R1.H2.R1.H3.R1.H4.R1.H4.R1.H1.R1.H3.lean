import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2539998 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16980091067) (lf 1925347) (lf 131953475846196)) (node (lf 10403094675) (lf 1695939) (lf 2040053) (lf 139654889193596)) (node (lf 1859747) (lf 14430134419) (lf 141304358969585) (lf 1859747)) (node (lf 132503030849705) (lf 69825498701903) (lf 92368640737296) (lf 132503030849705))) (node (node (lf 11074117765) (lf 17114325167) (lf 1957999) (lf 14228676692)) (node (lf 14295441557) (lf 15906480269) (lf 16577650871) (lf 14295441557)) (node (lf 127005875364007) (lf 51682885648454) (lf 3162371) (lf 127005875364007)) (node (lf 12148170899) (lf 14967038159) (lf 123155503644696) (lf 12148170899))) (node (node (lf 1122313) (lf 680003) (lf 9372022478413690945710) (lf 136353669906516)) (node (lf 1253401) (lf 16040714439) (lf 68726792364093) (lf 1253401)) (node (lf 1925293) (lf 119311441764505) (lf 3178813) (lf 1925293)) (node (lf 9076653868811560468630) (lf 1892579) (lf 14362632278) (lf 9076653868811560468630))) (node (node (lf 96216999387271) (lf 5839052807) (lf 2056437) (lf 15772467302)) (node (lf 12617728148) (lf 123709085556881) (lf 69826371108926) (lf 12617728148)) (node (lf 15906218125) (lf 16846119067) (lf 3293533) (lf 15906218125)) (node (lf 1116992775226982552) (lf 9076870067985174806694) (lf 123156577386536) (lf 1116992775226982552)))) (node (node (node (lf 1597573) (lf 2072765) (lf 68727060930605) (lf 1491011)) (node (lf 7748434236364146507923) (lf 1679437) (lf 16980549813) (lf 7748434236364146507923)) (node (lf 10773096719422698307588) (lf 50583239802900) (lf 17249067233) (lf 10773096719422698307588)) (node (lf 97318390276241) (lf 140202833862875) (lf 131951059927056) (lf 97318390276241))) (node (node (lf 13221798021) (lf 17114325179) (lf 69826438291535) (lf 1597547)) (node (lf 1237015) (lf 7449747535) (lf 8523849851) (lf 1237015)) (node (lf 8486285992611741450374) (lf 119311441748167) (lf 3252619) (lf 8486285992611741450374)) (node (lf 1482805) (lf 1843297) (lf 131951596797976) (lf 1482805))) (node (node (lf 1677860873) (lf 1728707) (lf 132507191877809) (lf 15772336214)) (node (lf 17593863946248) (lf 16040714383) (lf 141304224768237) (lf 17593863946248)) (node (lf 1532067) (lf 136904298930389) (lf 3309887) (lf 1532067)) (node (lf 1499305) (lf 129757540286628) (lf 1925283) (lf 1499305))) (node (node (lf 13892968591) (lf 963883583311200390) (lf 2056439) (lf 139653412798566)) (node (lf 104463940632718) (lf 1080987069898670224) (lf 141304358887615) (lf 104463940632718)) (node (lf 11879702695) (lf 68725718605909) (lf 3342691) (lf 11879702695)) (node (lf 12819341499) (lf 8121016361) (lf 131952670539816) (lf 12819341499)))) (node (node (node (lf 1335443) (lf 1564735) (lf 16175177901) (lf 15033876576)) (node (lf 46732801122323) (lf 6241755205) (lf 17114800375) (lf 46732801122323)) (node (lf 11611185285) (lf 1098997070630109380) (lf 141304224686305) (lf 11611185285)) (node (lf 132503030833297) (lf 15101321431) (lf 10939990040) (lf 132503030833297))) (node (node (lf 11208302727) (lf 17114325167) (lf 132507192058063) (lf 16912449603)) (node (lf 118209782161559) (lf 7449862223) (lf 17114833147) (lf 118209782161559)) (node (lf 11879653543) (lf 9076798002144061571270) (lf 3178773) (lf 11879653543)) (node (lf 29140413874196) (lf 53332622835744) (lf 11274616867) (lf 29140413874196))) (node (node (lf 92918464454789) (lf 5704818693) (lf 9445818464107209818288) (lf 139652339056726)) (node (lf 1532059) (lf 7583965263) (lf 1153060609606975676) (lf 1532059)) (node (lf 11879686309) (lf 1008925627905638552) (lf 3195211) (lf 11879686309)) (node (lf 16711606441) (lf 1892455) (lf 16912769148) (lf 16711606441))) (node (node (lf 936828446616682632) (lf 5436399625) (lf 2056419) (lf 16912449643)) (node (lf 122058542596238) (lf 6107603027) (lf 9445881521099734106302) (lf 122058542596238)) (node (lf 12819226791) (lf 68725718556749) (lf 3211631) (lf 12819226791)) (node (lf 9224227824150620029082) (lf 925737) (lf 12215287860) (lf 9224227824150620029082)))) (node (node (node (lf 10000343173) (lf 17114325179) (lf 16980484301) (lf 16107618416)) (node (lf 46732801122309) (lf 15906513101) (lf 17114783959) (lf 46732801122309)) (node (lf 100616656707719) (lf 1098995421161226388) (lf 17249018097) (lf 100616656707719)) (node (lf 8855234388183685070992) (lf 140202699612375) (lf 10201096216) (lf 8855234388183685070992))) (node (node (lf 11208417415) (lf 140750240579760) (lf 140203773452495) (lf 123159530176596)) (node (lf 12282159239) (lf 14966989007) (lf 17114816699) (lf 12282159239)) (node (lf 10994736881380318609442) (lf 9076798002144061472918) (lf 3195179) (lf 10994736881380318609442)) (node (lf 9002857884217955877012) (lf 140752589668560) (lf 1491107) (lf 9002857884217955877012))) (node (node (lf 13758505101) (lf 954875284410613892) (lf 1007667) (lf 136354475212896)) (node (lf 12684845205) (lf 62128917192721) (lf 2089087) (lf 12684845205)) (node (lf 11611185293) (lf 6376104027) (lf 3342667) (lf 11611185293)) (node (lf 16711590057) (lf 1108016365720846502) (lf 11274838056) (lf 16711590057))) (node (node (lf 1204243) (lf 1695949) (lf 1859763) (lf 138554572243056)) (node (lf 811043) (lf 14430150867) (lf 9408965512754617893054) (lf 811043)) (node (lf 16040583343) (lf 53332690034775) (lf 3342703) (lf 16040583343)) (node (lf 1423171021246464044) (lf 876643) (lf 123157382692916) (lf 1423171021246464044))))) (node (node (node (node (lf 1106053) (lf 16980091061) (lf 2056427) (lf 136351522422836)) (node (lf 12013707411) (lf 1794255) (lf 16712114389) (lf 12013707411)) (node (lf 1351717) (lf 8043744303020015894674) (lf 17249067257) (lf 1351717)) (node (lf 11879702673) (lf 69825364451415) (lf 12214992912) (lf 11879702673))) (node (node (lf 13221601413) (lf 2089151) (lf 69826572574823) (lf 14362894422)) (node (lf 14295408773) (lf 1062963875027648652) (lf 2039929) (lf 14295408773)) (node (lf 127005338427527) (lf 51682885648406) (lf 3187075) (lf 127005338427527)) (node (lf 12550856883) (lf 17114587351) (lf 126454038577176) (lf 12550856883))) (node (node (lf 1677795335) (lf 811075) (lf 1974385) (lf 138552693194836)) (node (lf 18143619768341) (lf 13893165199) (lf 68727664902236) (lf 18143619768341)) (node (lf 1433763) (lf 136904298930391) (lf 3326269) (lf 1433763)) (node (lf 1499317) (lf 15906414757) (lf 15033720928) (lf 1499317))) (node (node (lf 11745239183) (lf 127008023109831) (lf 2007267) (lf 131956831289446)) (node (lf 12617728140) (lf 132505178579089) (lf 141304358985967) (lf 12617728140)) (node (lf 8707709976289488437388) (lf 1126021967331868826) (lf 3318163) (lf 8707709976289488437388)) (node (lf 1531963) (lf 8121098343) (lf 126455112319016) (lf 1531963)))) (node (node (node (lf 1204359) (lf 12685058221) (lf 13429734148749316948012) (lf 1597622)) (node (lf 1220629) (lf 5436448837) (lf 2007253) (lf 1220629)) (node (lf 11611218085) (lf 46734747664404) (lf 141304224751857) (lf 11611218085)) (node (lf 132503030833321) (lf 15101321435) (lf 136349106503696) (lf 132503030833321))) (node (node (lf 1105927) (lf 12819292335) (lf 69826438291503) (lf 16107724912)) (node (lf 47830433718291) (lf 6375989319) (lf 8389615707) (lf 47830433718291)) (node (lf 8486322024707295297670) (lf 122610110881991) (lf 3293443) (lf 8486322024707295297670)) (node (lf 33538661834773) (lf 53332690051105) (lf 136349643374616) (lf 33538661834773))) (node (node (lf 2751668233) (lf 1859779) (lf 1153054011731837136) (lf 131955757547606)) (node (lf 17593863929864) (lf 8781650092566125265038) (lf 139105067180221) (lf 17593863929864)) (node (lf 1053944579064430754) (lf 123709622493337) (lf 3326271) (lf 1053944579064430754)) (node (lf 1499289) (lf 134155586797732) (lf 16107462768) (lf 1499289))) (node (node (lf 927837190414786694) (lf 1035941177349128326) (lf 2023651) (lf 16108052592)) (node (lf 122056126677134) (lf 1080987069898653840) (lf 140204578824383) (lf 122056126677134)) (node (lf 12819243183) (lf 53332555767885) (lf 3178861) (lf 12819243183)) (node (lf 16845873339) (lf 843817) (lf 136350717116456) (lf 16845873339)))) (node (node (node (lf 1597587) (lf 174826577149998) (lf 139104396091597) (lf 15436529766)) (node (lf 29138736029701) (lf 7315497029) (lf 16712130791) (lf 29138736029701)) (node (lf 12148056197) (lf 972894631594852500) (lf 17249050865) (lf 12148056197)) (node (lf 11879653521) (lf 140202833862863) (lf 92369177608216) (lf 11879653521))) (node (node (lf 13355786375) (lf 1564849) (lf 132507192058031) (lf 16913031292)) (node (lf 12282159251) (lf 7449731087) (lf 16980599003) (lf 12282159251)) (node (lf 11342749833) (lf 8191327264458147414166) (lf 3227941) (lf 11342749833)) (node (lf 32988905898004) (lf 53332488618016) (lf 11275624488) (lf 32988905898004))) (node (node (lf 756688309476966532) (lf 14295867589) (lf 1153054011731607728) (lf 126458870415456)) (node (lf 1794203) (lf 6510223437) (lf 1153060609606910140) (lf 1794203)) (node (lf 12685025453) (lf 1117012018962530456) (lf 3244363) (lf 12685025453)) (node (lf 1482921) (lf 127008828350631) (lf 17046986878) (lf 1482921))) (node (node (lf 936845489248256140) (lf 581641) (lf 2056403) (lf 16913358972)) (node (lf 999903581216882830) (lf 6107619411) (lf 9445881521099733975230) (lf 999903581216882830)) (node (lf 11745419407) (lf 12839366271999406669900) (lf 3244399) (lf 11745419407)) (node (lf 1548349) (lf 991273) (lf 12080144436) (lf 1548349)))) (node (node (node (lf 11074084997) (lf 1564855) (lf 16980484269) (lf 16644489336)) (node (lf 10182981044251920580612) (lf 14027432077) (lf 17114783927) (lf 10182981044251920580612)) (node (lf 127005875314855) (lf 1098997070629994644) (lf 17249018081) (lf 127005875314855)) (node (lf 1466419) (lf 14967070935) (lf 13087473688) (lf 1466419))) (node (node (lf 13355901063) (lf 1597507) (lf 140203773452463) (lf 126458065109076)) (node (lf 14429642887) (lf 16040730831) (lf 16846119099) (lf 14429642887)) (node (lf 1433773) (lf 9076798001593970114710) (lf 3244331) (lf 1433773)) (node (lf 12282388647) (lf 1153045214564909264) (lf 1335363) (lf 12282388647))) (node (node (lf 13758472325) (lf 1630279) (lf 811059) (lf 138553498501216)) (node (lf 12684845197) (lf 132506252353743) (lf 69827176546398) (lf 12684845197)) (node (lf 15906218149) (lf 6376087635) (lf 3277139) (lf 15906218149)) (node (lf 1384601) (lf 1071983720075411622) (lf 13087604776) (lf 1384601))) (node (node (lf 5570207763) (lf 1679555) (lf 1728691) (lf 139654083887216)) (node (lf 1351843) (lf 14698586323) (lf 141304359002361) (lf 1351843)) (node (lf 16040452239) (lf 69825498701915) (lf 3252619) (lf 16040452239)) (node (lf 1423205656064114732) (lf 1007723) (lf 126455917625396) (lf 1423205656064114732))))) (node (node (node (node (lf 1204357) (lf 1548461) (lf 1941613) (lf 138550545711156)) (node (lf 10403111059) (lf 1794243) (lf 2072821) (lf 10403111059)) (node (lf 29140078370853) (lf 1744981) (lf 141304358904033) (lf 29140078370853)) (node (lf 16174686383) (lf 69825364418639) (lf 116557896908816) (lf 16174686383))) (node (node (lf 11074183301) (lf 12819325111) (lf 69826572574799) (lf 15033983072)) (node (lf 14295670933) (lf 1695823) (lf 1153058410315284696) (lf 14295670933)) (node (lf 127005875298439) (lf 47834259308566) (lf 3195139) (lf 127005875298439)) (node (lf 12282388627) (lf 17114587343) (lf 10201423896) (lf 12282388627))) (node (node (lf 1677795333) (lf 1614019) (lf 141303419363565) (lf 139652204838996)) (node (lf 17593863946260) (lf 16040845519) (lf 68727664902204) (lf 17593863946260)) (node (lf 1532079) (lf 123709622509721) (lf 3162431) (lf 1532079)) (node (lf 12282405033) (lf 134156258132164) (lf 15436374118) (lf 12282405033))) (node (node (lf 13892722831) (lf 118211393151111) (lf 2007251) (lf 136354877866086)) (node (lf 12617678988) (lf 132506252353681) (lf 141304358953199) (lf 12617678988)) (node (lf 1433647) (lf 53332555817045) (lf 3228003) (lf 1433647)) (node (lf 4228358203) (lf 925799) (lf 11275165736) (lf 4228358203)))) (node (node (node (lf 1335431) (lf 16980091061) (lf 16980517101) (lf 14228570196)) (node (lf 29138736029715) (lf 6241787981) (lf 2007221) (lf 29138736029715)) (node (lf 12148088997) (lf 50583239688212) (lf 141304224751841) (lf 12148088997)) (node (lf 11879686289) (lf 123710025162959) (lf 138548129792016) (lf 11879686289))) (node (node (lf 4764917767) (lf 140200551833775) (lf 110620845065368920025317422) (lf 16643981379)) (node (lf 47830433718279) (lf 7449731143) (lf 8523833435) (lf 47830433718279)) (node (lf 1384489) (lf 119311441649815) (lf 3326211) (lf 1384489)) (node (lf 32988906012708) (lf 53332622934096) (lf 138548666662936) (lf 32988906012708))) (node (node (lf 84122371432583) (lf 1613893) (lf 1153054011731837104) (lf 136353804124246)) (node (lf 14563877013) (lf 1712209) (lf 1153060609606975724) (lf 14563877013)) (node (lf 7315234853) (lf 136903762026649) (lf 3350935) (lf 7315234853)) (node (lf 2039991) (lf 1099008066618687652) (lf 16643981347) (lf 2039991))) (node (node (lf 97316511015053) (lf 581701) (lf 2023635) (lf 16643981419)) (node (lf 122058542629014) (lf 1728595) (lf 140203773386943) (lf 122058542629014)) (node (lf 11879702671) (lf 68725987057749) (lf 3309933) (lf 11879702671)) (node (lf 16845889723) (lf 991345) (lf 138549740404776) (lf 16845889723)))) (node (node (node (lf 873787397950718084) (lf 12819325111) (lf 139104396091565) (lf 1491051)) (node (lf 46730922074117) (lf 7315628109) (lf 16712130775) (lf 46730922074117)) (node (lf 6641602578041397330052) (lf 1098997070630109332) (lf 17249050849) (lf 6641602578041397330052)) (node (lf 16174686377) (lf 15101321423) (lf 98966247473176) (lf 16174686377))) (node (node (lf 11208351879) (lf 2105533) (lf 140203907735759) (lf 17047249022)) (node (lf 14429642899) (lf 4058707078566841466894) (lf 16980598971) (lf 14429642899)) (node (lf 792726454291169416) (lf 9076798002144061571222) (lf 3309861) (lf 792726454291169416)) (node (lf 12148170917) (lf 141302345441489) (lf 12080930868) (lf 12148170917))) (node (node (lf 9731940485) (lf 117111747289221) (lf 1153054011597390000) (lf 15772418144)) (node (lf 14698373275) (lf 7584096337) (lf 1139548161054703804) (lf 14698373275)) (node (lf 15906250925) (lf 1117015867454570648) (lf 3260747) (lf 15906250925)) (node (lf 1482905) (lf 131407143297191) (lf 98967321215016) (lf 1482905))) (node (node (lf 936845489248256136) (lf 565257) (lf 2056371) (lf 17047576702)) (node (lf 53328528744465) (lf 5839151123) (lf 9445881521099197104318) (lf 53328528744465)) (node (lf 16040452263) (lf 12839492372788973043788) (lf 3285391) (lf 16040452263)) (node (lf 68723570860085) (lf 893035) (lf 13087703092) (lf 68723570860085)))) (node (node (node (lf 13221568645) (lf 17114325175) (lf 15906480301) (lf 16912924796)) (node (lf 14295408787) (lf 15906480325) (lf 16577781975) (lf 14295408787)) (node (lf 127004935774343) (lf 1761367) (lf 17248952545) (lf 127004935774343)) (node (lf 3959857203) (lf 17114587355) (lf 116558433779736) (lf 3959857203))) (node (node (lf 13356032135) (lf 565315) (lf 131407143362735) (lf 15772319828)) (node (lf 14429905047) (lf 14027448463) (lf 9372081034554964132026) (lf 14429905047)) (node (lf 1417379) (lf 123709622509781) (lf 3309867) (lf 1417379)) (node (lf 12819292327) (lf 140752589619408) (lf 1597603) (lf 12819292327))) (node (node (lf 918828891648401540) (lf 5839118407) (lf 679987) (lf 139653010145376)) (node (lf 103364428988556) (lf 132505178595473) (lf 69827176546366) (lf 103364428988556)) (node (lf 12684992653) (lf 16846151899) (lf 3178845) (lf 12684992653)) (node (lf 2039977) (lf 1108012517094375590) (lf 116559507521576) (lf 2039977))) (node (node (lf 3422740499) (lf 1794253) (lf 9224480056518695862450) (lf 138555109113976)) (node (lf 1368227) (lf 14295916691) (lf 141304359002353) (lf 1368227)) (node (lf 8781505959783715618958) (lf 53332690001999) (lf 3187075) (lf 8781505959783715618958)) (node (lf 12685107381) (lf 1941739) (lf 12080472116) (lf 12685107381))))) (node (node (node (node (lf 1335429) (lf 16980091053) (lf 68727060930637) (lf 139650057355316)) (node (lf 12013756563) (lf 1053962173398220994) (lf 16980549845) (lf 12013756563)) (node (lf 29139809902597) (lf 50583239802948) (lf 17249067249) (lf 29139809902597)) (node (lf 132503030849681) (lf 123710025195735) (lf 117657408552976) (lf 132503030849681))) (node (node (lf 13221666949) (lf 140200551866551) (lf 69826572574767) (lf 15436636262)) (node (lf 7822230218758660702340) (lf 5436465223) (lf 2056315) (lf 7822230218758660702340)) (node (lf 6715398561535624495238) (lf 51682885550102) (lf 3227907) (lf 6715398561535624495238)) (node (lf 6863008549520194945170) (lf 9371954918371161194702) (lf 15771828248) (lf 6863008549520194945170))) (node (node (lf 22541666230281) (lf 1630403) (lf 132507192107185) (lf 126458199326806)) (node (lf 13745371906056) (lf 14966972559) (lf 68727664771132) (lf 13745371906056)) (node (lf 1925295) (lf 136903762043033) (lf 3211583) (lf 1925295)) (node (lf 16711606453) (lf 134156258132132) (lf 1335403) (lf 16711606453))) (node (node (lf 11745222791) (lf 127008023044231) (lf 2007219) (lf 138553901154406)) (node (lf 14966546583) (lf 1080987069898670284) (lf 141304358887647) (lf 14966546583)) (node (lf 7449600047) (lf 68725987057755) (lf 3309923) (lf 7449600047)) (node (lf 4228341811) (lf 991335) (lf 15771959336) (lf 4228341811)))) (node (node (node (lf 1597575) (lf 16980091053) (lf 16175177933) (lf 14362787926)) (node (lf 46730922074131) (lf 7315529805) (lf 16443416757) (lf 46730922074131)) (node (lf 11342749829) (lf 119311307415701) (lf 17249050873) (lf 11342749829)) (node (lf 16174686381) (lf 140202833862871) (lf 139647641436176) (lf 16174686381))) (node (node (lf 10134560903) (lf 17114325175) (lf 140203907735783) (lf 16644595832)) (node (lf 14429659287) (lf 5302181903) (lf 8523833403) (lf 14429659287)) (node (lf 11342766245) (lf 118211661586583) (lf 3350935) (lf 11342766245)) (node (lf 32988906012692) (lf 53332622934048) (lf 139648178307096) (lf 32988906012692))) (node (node (lf 92918464454791) (lf 5704884293) (lf 1085498367919390896) (lf 138552827412566)) (node (lf 1269907) (lf 6510223439) (lf 9445872513900345131196) (lf 1269907)) (node (lf 7315365933) (lf 136904298930329) (lf 3162443) (lf 7315365933)) (node (lf 12282306713) (lf 134156257886372) (lf 16644333688) (lf 12282306713))) (node (node (lf 792713258540826760) (lf 4765294601) (lf 2023603) (lf 16644923512)) (node (lf 122058542629006) (lf 5839167571) (lf 9445881521099734106334) (lf 122058542629006)) (node (lf 16040468655) (lf 68725987057741) (lf 3342701) (lf 16040468655)) (node (lf 12550824091) (lf 8121098281) (lf 139649252048936) (lf 12550824091)))) (node (node (node (lf 2483200005) (lf 1564859) (lf 132507057627309) (lf 1925302)) (node (lf 46732801155093) (lf 14027432133) (lf 17114783975) (lf 46732801155093)) (node (lf 127005338443943) (lf 9002984002601856041108) (lf 141303956250849) (lf 127005338443943)) (node (lf 16174686353) (lf 17114603743) (lf 12215058456) (lf 16174686353))) (node (node (lf 13355835527) (lf 2105521) (lf 140203907735727) (lf 117661971955796)) (node (lf 118209782145171) (lf 14027448519) (lf 17114816731) (lf 118209782145171)) (node (lf 483373) (lf 9076770979996205891734) (lf 3162411) (lf 483373)) (node (lf 12148056213) (lf 140752589668568) (lf 1490979) (lf 12148056213))) (node (node (lf 11611021453) (lf 14295801989) (lf 1007699) (lf 131956428636256)) (node (lf 14698373275) (lf 6510223377) (lf 1153060609204256956) (lf 14698373275)) (node (lf 12684992677) (lf 1117015867454554264) (lf 3293515) (lf 12684992677)) (node (lf 2039989) (lf 1108016365720846534) (lf 12215189544) (lf 2039989))) (node (node (lf 936845489248239752) (lf 12175328519692063703106) (lf 1859795) (lf 136355548954736)) (node (lf 303139) (lf 102157552558725185994768402) (lf 9445881518900173848766) (lf 303139)) (node (lf 12819226767) (lf 1826911) (lf 3309935) (lf 12819226767)) (node (lf 68723570810925) (lf 909419) (lf 117659824472116) (lf 68723570810925)))) (node (node (node (lf 10000375941) (lf 1564847) (lf 9298240007368015970476) (lf 17047142526)) (node (lf 117110136283283) (lf 13758931085) (lf 16577781943) (lf 117110136283283)) (node (lf 100617059360903) (lf 52232641470535) (lf 9482770506747171700960) (lf 100617059360903)) (node (lf 3557187603) (lf 140202699579599) (lf 117657945423896) (lf 3557187603))) (node (node (lf 7305658333200028598407) (lf 581699) (lf 9372026984762365821102) (lf 131955623329876)) (node (lf 118209782145159) (lf 14966972615) (lf 2072701) (lf 118209782145159)) (node (lf 1532077) (lf 136903762043093) (lf 3326251) (lf 1532077)) (node (lf 16577388711) (lf 13060772241828601151522) (lf 14228414548) (lf 16577388711))) (node (node (lf 9731956871) (lf 6912925767) (lf 67076786634802) (lf 15435915366)) (node (lf 10335977612) (lf 132506252353741) (lf 69827176415294) (lf 10335977612)) (node (lf 15906349229) (lf 14967070875) (lf 3277149) (lf 15906349229)) (node (lf 2039961) (lf 1108016365720617126) (lf 117659019165736) (lf 2039961))) (node (node (lf 10134659219) (lf 1925325) (lf 16980582645) (lf 139654620758136)) (node (lf 1466531) (lf 14698602707) (lf 17249067261) (lf 1466531)) (node (lf 11879702697) (lf 69825498701911) (lf 3219847) (lf 11879702697)) (node (lf 1548475) (lf 1958123) (lf 15772057652) (lf 1548475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8a341c4a909bd 0x115c183468585de 0x8840a546878986 0x137a10cc2190443) (w 0xa7c02e468988ae 0x135c23084d28d17 0x135e12f832689a7 0xf261e48463079d)) (q (w 0xf3e237847907b1 0x322346c42309b9 0x1174191468f8092 0x9c04e80148d23) (w 0xc4a349c311062a 0x1332189c31b08ca 0xc2218dc4870962 0x126419a469585de))) (q (q (w 0xccc23683388d2f 0x5c40de812a8667 0x180420686048673 0x18fc20686428d33) (w 0x143c28d865a8d37 0x85c10f814a8d3b 0x12c427f84d08d3f 0x140c28786808d43)) (q (w 0x15462bf85508d47 0x1a960ef81db0bd5 0x1292353c4b109a1 0x14241db46a98906) (w 0x19f427f867e8d57 0x10341e246ad8d46 0x72c0ed85d68d5f 0x165c0e485928d63)))) (q (q (q (w 0x16aa35ac6b10d67 0x1a96352859303ba 0xc8435bc45709b5 0x1aee25884ce8d73) (w 0x190235ec40d09a5 0x155a35fc47f090e 0x4e413b853d0ac6 0xabc15986b88a7b)) (q (w 0x122410184d0855f 0x4e4297853e8567 0x1ae625a814a8a7f 0x52360c4870629) (w 0xc2a317c5cf0c5e 0x89c0a546c385de 0x1b1625684de844f 0xc2a363c40d0899))) (q (q (w 0x5140d346c988ba 0x3f40ee81d7024e 0x1b3620283c68d97 0x131a367c05500dd) (w 0xa641e246d18952 0xb9e17386d3852e 0xafc1d3c35f074d 0x6ba36ac0f101d2)) (q (w 0x15442b846d788ba 0xc822a8c42d04ee 0x12c4277457186fe 0xf2c0ad841e8db3) (w 0xbbc2b846db878a 0x1b7e06983628dbb 0x806100820f0295 0x130a296c52f0a59))))) (q (q (q (q (w 0x129c261452f8d9a 0x101426146cd88fa 0x12ec0d1847c8dc3 0xd8425e46e385fe) (w 0x21419786cb08fa 0x21601e80ef01e2 0x11f2197c4a90985 0xd4425246e58966)) (q (w 0x1ba616a83b08dcf 0x49c0b9817101e1 0x1bb60e685968dd7 0xeca377c24704d1) (w 0x105c14346f185aa 0x91c229844d056e 0x114c0aa844a882f 0x1bd619584ee8de7))) (q (q (w 0x13c419584610949 0xcfc25246f789ee 0x77409346f98906 0x3f437b8171037a) (w 0x88c27b46fb807a 0x91c37d8269057e 0x1bee24983d5007a 0x4c60b48131024d)) (q (w 0x175a37ec4b90295 0x114c30c46ff87e2 0x5a437f8269056e 0x3f412381cd024e) (w 0x1c060ee83d5007a 0x5140b981710109 0x7740e68085824e 0x1c0437c832b0c7a)))) (q (q (q (w 0xf407e8493094a 0x1bec24084bf07a6 0xb6616c83b08e03 0x149e29485270001) (w 0x40c294c4810a5d 0x1c160e6861e8e07 0x1c12383c4810789 0x117418447098df6)) (q (w 0x5a411c470b8362 0xdb4385470d82e2 0x1c0c38086ed012e 0x12a4380836d07a6) (w 0xd8404447038e12 0x44c23e8015097a 0x51c0a281b5036e 0x12f41b080f2836b))) (q (q (w 0x45400286cb08fa 0x51c0b98171036a 0x3f4093813b028a 0xc320a3c481097e) (w 0x1b2e24083cb049a 0x45413e813f0979 0x71c12c847d0bfe 0xf140a380290376)) (q (w 0x12a42618405078e 0x1a1a0a3c4bf01fa 0xf1c1e58405049a 0x181c0e38127036a) (w 0xc1425f80fd028e 0x344076414786da 0xcac1968146836b 0x91c25283510652)))))) (q (q (q (q (q (w 0xc141e983a90926 0x1bec38081dd0e06 0x130a0a3c481007a 0x15ac20542938526) (w 0xca613b854f0a46 0x38a2ffc1170295 0x25c186468781a2 0x1c06081870a8df7)) (q (w 0x14a625480970a52 0x77430083f10ba9 0x1bb41e985290a32 0x49a381c36d028e) (w 0x11f425e8145038e 0x96418081a104fa 0x1c1c1e38029002a 0x120401e80fd048e))) (q (q (w 0x12a41b686e08e1f 0x96413f870e8e23 0x1c1c1e38029021a 0x91c26c87030e22) (w 0x12fc18283d30926 0x140c38747038902 0xa4086825904fe 0x12041238707078e)) (q (w 0xc040d086cc84ff 0x3f41238113002a 0x6862028481007a 0x49c09d8519083d) (w 0x6841e5829d038e 0x3f413f83fd03b2 0x68624084bf007a 0x1b2a0ecc0970e15)))) (q (q (q (w 0x140c30380970e02 0xf4c24987030342 0x51c1b683050dda 0x9fe29d81388343) (w 0x14ee18484570985 0x52a2a9c55304ed 0x12920fec20b03fa 0x82e23f84b10dea)) (q (w 0x6e615984750371 0x52c159c41d078d 0x12dc25c812f050e 0x5c40de84ef024e) (w 0x91c25286f70656 0x1a8c240803d01fa 0xf5424986730d02 0x1c12097c26307a6))) (q (q (w 0x124c09786a30416 0x1b240d8412f87aa 0x25c0d8420b812e 0x21e04381a68d97) (w 0x1602366c41b09a9 0x1bde02586f58092 0xcac19681cd0dd5 0x3f4249850f094a)) (q (w 0x1bae0ee847f007a 0xc2a380c41b078d 0x14840004703849a 0x77404245218a46) (w 0x73424084a50656 0xf4c01e80fd0926 0x1464339812f09b2 0x33c07640858cf2))))) (q (q (q (q (w 0x7741f885ec825f 0x2160d086eb010a 0xc9a0d0c1cd0c39 0x25c34a432b8152) (w 0x100c37e452386da 0x140c0e386068ce7 0x1bae281861e838f 0xbbc12d8571038e)) (q (w 0x14a432841c78a46 0x71c1b683d30a06 0x14a63768085028e 0x71c29481d70bed) (w 0x1bb404281a1028e 0x84a294c50f038f 0x68c0f846518a8e 0x1bf625884f08ddb))) (q (q (w 0x183a098c0fd0261 0x14a4373470b839a 0xc1404281c708fe 0x9a2042c3a90926) (w 0x18641238453056e 0x11fc252833f0dfe 0x18fc34d844c838f 0x4c40e385dd07e2)) (q (w 0xf424981dd039a 0x143c25f808507aa 0x71e12b83ca8263 0x1832134c5190c31) (w 0x146431f4529839a 0x4c4321814707e2 0x7742ee469b810a 0x1a4a042c0850d36)))) (q (q (q (w 0x120c01e80fd048e 0x1a4e04282f9067e 0x38234dc03d0ddd 0x21c23e46e7819e) (w 0xafc07980d1097a 0x84434d82830586 0xc9c34182ed0152 0x185c307837f0ae2)) (q (w 0x96c26c86930c3a 0x4c41e980fd0926 0x216042848303ae 0x3ce0d78459098d) (w 0x2160e680850dd5 0xec2141c19100e5 0x95c18943d385ae 0x177c1bf85ee8d27))) (q (q (w 0x1c3e17985708dd7 0x22604e80cf0111 0x13e2388c2fd034a 0x51c0d047138452) (w 0x2160ef8131010a 0xcd2098c0d301c1 0x7dc262414785f2 0x12e438947158812)) (q (w 0x1c5e0b9806a8e27 0x1c24042851b0cb9 0x31a32ec7090a06 0xa6422647098096) (w 0x98c1a8471988a6 0x1c7621184da8e37 0x1c7e24983c107b9 0x52a390c0b70c5d))))))) (q (q (q (q (q (q (w 0x13ca391c1ff040a 0xb0421f4725872e 0x1ca61e083d88e4f 0xeda395c4a909b5) (w 0x3440f8472d870e 0x1cbe06880e083e3 0x1cc631f84230c75 0xf2a211c4230e55)) (q (w 0x14b40004733803a 0x1cd60aa83cc8a5b 0x3c239bc25f0649 0x8b4113473980c6) (w 0x8b633984f0844f 0x1cee018803500dd 0x137239ec3c107ad 0x10dc339473f8952))) (q (q (w 0x8843a0c4f709e6 0x88624b842f0e26 0x19cc0a5822909e5 0x13d423484f68453) (w 0x13de011868a89eb 0x69a339c0350e2d 0x100c25e41a781fe 0x11061ff84408807)) (q (w 0xc0a135c24704d5 0x91412c43038492 0x49e07e812684b3 0x4a2095c0fd0255) (w 0xffc21f412981fa 0xff61fe841e887f 0xce208ac0fb0229 0x125437c433981fa)))) (q (q (q (w 0x21e0f78086883f 0x102a0f7c3ff0e4d 0x90417b440b87ea 0x10b61fb842c85ef) (w 0x4221dfc3f9077d 0x121438040f781ee 0x71e24581c68213 0xaba0a0c141082d)) (q (w 0x14ac00042af870a 0x62928000882f 0x4e225ec5370271 0x153c13b41398a72) (w 0x14ae2aa82768a4b 0x9da29bc55704ed 0x156c17b42778ab2 0x14e62b283be85ef))) (q (q (w 0xefa2a7c569077d 0x15f42a243bf8ace 0x12f62be84bc8a8b 0x2292c57d0a49) (w 0x15fc09c40018afe 0x14ce2bd85328273 0x14aa29cc57b0a71 0x158c2b0452b8aea)) (q (w 0x105e2b184168aab 0x152a29bc5630a6d 0x15342a1454b8a9a 0xa0614080148a87) (w 0x52124c2490029 0x18a400a4245848a 0x8ee11d80148a9b 0x52123c2470029))))) (q (q (q (q (w 0x9ec00a424b8496 0xa16142801484f7 0x522abc5db0029 0x18cc00a45598c42) (w 0x158631a80148ab7 0x522b1c62b0029 0x182c00a45658c46 0x15a631380148acf)) (q (w 0x522bac59b0029 0x17d400a457b8c4a 0x4e0098286802b 0xa1a2bec5bd050d) (w 0x3c14340098012 0xa1e2e4857c801f 0x1532043c0ff010d 0x16ec11d454d8b8e))) (q (q (w 0x92e080824a8477 0xefa2a7c0f90a9d 0x3e429c43bf81f2 0x14e62d9855681f3) (w 0x156a2abc5bf0ab1 0x174c2b045598ba2 0x15862e585628ab7 0x159a2b1c5c10ac9)) (q (w 0x17142b445658b72 0x15a62c885748acf 0x522bac5c30af5 0x4c31740158b6a) (w 0x15ee3378009001e 0x46c2bec49f07b9 0x103c16f844a8aff 0xbd413085268b37)))) (q (q (q (w 0xf622ddc323064e 0x1b240d745bd8236 0x13440aa86b88b8f 0x12c427945c989a6) (w 0x6340c1814a8bb7 0x17d61bd86c4831b 0x12cc1cd82ff0dbd 0x19bc0c6858a8c17)) (q (w 0x70c30d46218b9e 0xd941bd83ae8c47 0x86c111861e8c4b 0x18a61cc857a8c4f) (w 0x15ea315c06500e5 0x156a319c3a10736 0x18d633a8009001e 0x1ba345c4ff0bb5))) (q (q (w 0x12c06446b980ae 0xfec26286708d8b 0x15040fc46c987ea 0x2d405d862e83f3) (w 0x1be605f87208a83 0x1862380c42f08a5 0xdd2389c61d0a26 0x14ac293855f011e)) (q (w 0x11d426847178aa6 0xfec1fb84da8e43 0x13fc289867a8e4f 0x19e428386808e87) (w 0x12240dc47438e86 0x122617c83188373 0xe041d882a909b5 0x1d1601482448553)))))) (q (q (q (q (q (w 0xc623a3c04b0195 0x1d123a4c2f9014a 0x15cc216474581f6 0x19416e80728ae7) (w 0x1d040c782388e97 0x10b23a6c5070446 0x4841ec474f8af2 0x3c2b147518866)) (q (w 0x192632480130012 0xcd2368c1f30da1 0xcea37cc4a10df2 0x12d426a475385f2) (w 0x141c10c87408eab 0x61410c822c8eaf 0x15ea116c507031e 0x65c11c42898512))) (q (q (w 0x1d6e21084da8eb3 0x133a3aec05500e5 0x8c43a0475f896a 0xe041bd85368ec3) (w 0xe041bd85528ec7 0x19d400986348ecb 0xbe419f83148c6b 0x63c0c2814a8ceb)) (q (w 0x1da61b6861c8ecf 0x19ac009800f0ac1 0xf5c0ba81268ed7 0x27c18b476d87ba) (w 0x1dbe1808248813f 0x1ca3b8c4130635 0x1ba3b9c18700c6 0xaec21f477580be)))) (q (q (q (w 0xf5c32e83d88eef 0x1de6160826a8cbb 0xc5a3bdc0f507a5 0x144426643178906) (w 0x1dfe181847c8efb 0x8b624b842f0459 0xf40ba83d50251 0x1e0627f86fc87ab)) (q (w 0x9aa3c1c06301d1 0x1e1619b8335057e 0x17a23c3c3e70bc5 0xf0c18c478987da) (w 0xf5c04283d88787 0x1e2e1e083c6810b 0x14e23c6c3c10e0d 0x1a823c7c0b30172))) (q (q (w 0xf0404247918412 0x2b429647938926 0x154c13b85bb0156 0x97415782b48f2b) (w 0x140c27942af884a 0x39e07380de856b 0x1e5e21082110e7d 0x8f412080970615)) (q (w 0x1e6628986bc8483 0x1e6e18880270629 0x824268479d8906 0x1e8621b84f48f3f) (w 0xee23d1c48b0629 0x10bc27747a585ca 0x121426647a7892e 0xe4c27a47a9881a))))) (q (q (q (q (w 0xaf40784393886a 0x127419b42bd8776 0x1eb60ad81148f57 0xee23d7c20909a5) (w 0x12143cf47b18a3a 0x10d41d284f48f67 0x1ede24384d48f6b 0x12142588207099d)) (q (w 0x14cc07b44cf8836 0xcd415f83368a67 0x125419f83348f73 0xcc401d83348f77) (w 0x125417c833f0f7b 0x1f0605d833a8f7f 0x12541a185170949 0x1f1620683c68f87))) (q (q (w 0x12923e3c039066d 0x4523e4c4930902 0x3d416c47cb883a 0x996132833a85b3) (w 0x1f3623484730f79 0xee2224c4490471 0x65422a47cf872e 0x1d7e206875e8fa3)) (q (w 0xf2a3e9c16107f9 0x121c3c847d58782 0xe2425b83628f23 0x1f663de82468faf) (w 0xa6418884730999 0x1da3edc487052e 0xddc1d847dd80b2 0xbfc1cd83348fbf)))) (q (q (q (w 0x1f8e17f83348fc3 0x1aba3f2c22f0381 0x144435e46af890a 0x1fa625081c08fcf) (w 0x51a3f5c4870621 0x72c30441478942 0x5660ac81148fdb 0x155a3f7c49b0fc9)) (q (w 0x18f400780090026 0xcd4133876e8c7b 0x10fa199c49d0666 0xbbc192476f82de) (w 0x1fce24b83d68fe3 0xf641ed849d0ddd 0x1aa61a486a88feb 0x55c3fbc0290229))) (q (q (w 0x133423883c70e0e 0x1fe6285840d0d7a 0x134a3fdc3c10afd 0x1d523fec2090a26) (w 0x14b23aac14b0402 0x15a23ffc0910132 0x169c004800f0026 0x20061f686628b4f)) (q (w 0x7a40a5480387ce 0x1344266815f100b 0x19ac004876a900f 0x1dae0fb84c68cd7) (w 0x1ac13182c70675 0x202612683c880d7 0xcea394c1210e51 0x1adc191480b817a)))))))) (q (q (q (q (q (q (q (w 0x10bc24b86fc8d6f 0xbde29582f6901b 0xcea407c29d04b1 0x136a27cc4f908e6) (w 0x1a52408c4a906fe 0xadc3fa469586da 0xb0437747f587b6 0x17322bfc57f07b2)) (q (w 0x7240e685b107e6 0x11cc18c45b18b6e 0x173615c83bc8b6f 0x3ca394c49f0e51) (w 0xaec220481386da 0x96240ac44d08aa 0xb7c22a48178052 0x1fb42cc44138826))) (q (q (w 0xefe12183be8b33 0x153a07cc24301f1 0xa843e9454f8486 0x19d624186748fa7) (w 0x16623ddc2f90f75 0x13fc26742418482 0x1fb627e880c899f 0x2123a4c48f0e91)) (q (w 0x124415a40858926 0x1d7e242875e856b 0x1aa3fcc4810ff1 0xe14157406b893a) (w 0xbac13c82e8855f 0xf6c23583de85d3 0xabe16882ae85d7 0x9da168c29f01c5)))) (q (q (q (w 0xf0a1b5c36506d6 0x134426981b908e6 0x1e1a052c0a5041a 0x142c35e41b987e6) (w 0xf0e14e84d2841b 0xc8a1edc353076d 0xa4c18343df8156 0x138c23e446b86e2)) (q (w 0x17341db44e389ca 0x12641c7833a89cb 0x1e1e16f83b88b9b 0x1c92406c33d0fd5) (w 0x57440247258446 0x3ac06f80e102ee 0x2d4199415d81da 0x5de00880050722))) (q (q (w 0xcce256838309b5 0xa361d8828d075d 0x2290c5b10a41 0x16c429640018b62) (w 0x149e2d885268a5b 0x14fa20bc5b1082d 0x16c413f453f8b62 0x12f62d884bc84ff)) (q (w 0x16ea09cc5b10271 0x16c429e45bb8b62 0x1c5e2d887168a7b 0x1ffa3cac5b10f29) (w 0xd0432645b18b62 0xd342cf47ff8b56 0x16723ffc7ff067e 0x157a402c637068e))))) (q (q (q (q (w 0x1ffc402452b8a56 0xf042de455f8946 0x3dc20b85348fff 0x1244249866881ef) (w 0x2400785748a6b 0x9da32ac6550026 0x2dc19a48058a5a 0x39240cc3010942)) (q (w 0x17fa0b0c16102be 0x2c40a345ff81fa 0x14942ae8372828f 0x6bc00b80f69037) (w 0x55411c4017835a 0x97419040f782be 0x99c1ee4155870a 0x20120afc49d023a))) (q (q (w 0x127c3ff4805849e 0x16f624f85bc903b 0x207e1ec803d07ad 0x1f0207cc0f90aa5) (w 0x1bbc1f047c184ce 0x208e04b80c69043 0x185a204c4090a79 0x125c2784825839a)) (q (w 0x20260818808904f 0xcae0e0825b0655 0xf12414c49f07c2 0x1e02415c3c70fee) (w 0xdc0784781892e 0x10041ff85bc905b 0x100617c880c87ff 0x16f624382f90f35)))) (q (q (q (w 0x13123e3c03d0f8d 0xddc395480d8952 0x20c604b85c6905f 0x9aa419c1f301e5) (w 0x9408a4835806e 0xffc1f985e6906f 0x3921ffc8250cde 0xf9c3304235846a)) (q (w 0x185c412866f07fe 0x179e0ce81ac87ff 0x10a61c0842909b5 0xbf40d280b30111) (w 0x185e09c86508113 0x2ae05580ad0a59 0x3c2328c3550d81 0xbbc23546618ce6))) (q (q (w 0x19be28a87ae88d7 0x131a349c0a30d25 0xab4395482586da 0x20ee1c283211073) (w 0x184241ec22f0fd9 0xa2c1d9483f8386 0x31a145c36b060e 0x3a2137c32504de)) (q (w 0x9bc185430781a2 0xa2c13b426f85de 0x7940b382128517 0x1fba192c72b0d06) (w 0x1d021b5c72508ea 0xf6a392c74d040a 0x1c340e0474d8a2a 0x134411c84690b92)))))) (q (q (q (q (q (w 0x1c361ff84850a2a 0x125c21d82310df9 0x17c026803e8dfb 0xfec1fc845e807f) (w 0xfee2568276809b 0x12b638684850e41 0x137a386c1cb0c31 0x1fca257c4af03ca)) (q (w 0x702390c42f0782 0xda42a948418936 0x7d42f3437186e2 0x210e0e585948bcf) (w 0x1ff23e7c5090f9d 0x840ac47fd881a 0x1a2a0acc3cd0043 0xf62345c49b043a))) (q (q (w 0x211624b83c1085e 0x452423c4710789 0xf041e248498836 0x8661ff82189097) (w 0x1a7a0a5c3ff0295 0xffc100469f87fe 0x7f61ff81fc8403 0x1c8a36dc3ff0db5)) (q (w 0xffc110472387fe 0x89e1ff82268443 0x22114c3ff0451 0xffc2e4400987fe) (w 0x6361ff818c8b93 0x4a007c3ff001d 0xffc3ab401387fe 0x1d9e1ff87668eaf)))) (q (q (q (w 0x201a116c3ff0459 0xffc3aa480787fe 0x5761ff815c8eab 0x17121ffc3ff0bfd) (w 0x3f42e985cb108a 0x7e625e81f88b8b 0x17fe00480130ac9 0x159a426c0130ab1)) (q (w 0x213e0048013001e 0xf1a428c1c90be1 0x175a429c10b0822 0x10441e448558396) (w 0x4c29c48578216 0x76c2f748598012 0x8c611887a090b7 0x17c43d0c0970b2d))) (q (q (w 0x24007884c90bb 0x123408687d4909b 0x2186031806e90bf 0x15c431c0d10295) (w 0x219610080e501c2 0x219e11582250295 0x17bc434c1c90c3d 0x21460e9885090d7)) (q (w 0x2162436c15709a5 0x3c2ff4859801e 0x2ac15382768bff 0x2541d88625051a) (w 0x8fe11f837f0186 0x14b2128c2511009 0x1372047c08f012a 0x7bc3ff4625884e))))) (q (q (q (q (w 0x6b23ffc49f0ff6 0xb6c1dc41ad829a 0x6d40a548058a22 0x121442341b590ce) (w 0x18ba423c7a9081a 0xc82437c0b90166 0x8fe1778685047e 0xf620fcc14f03f1)) (q (w 0xe542bd48718866 0x21d61ca880490e7 0x162a43bc39d0af5 0x106c0a5487981ea) (w 0x21f640783c690f7 0xf2c1e38027101d 0x101e2038408804f 0x15ea15ac2230569))) (q (q (w 0x96436d440981a6 0x8a63b08228901f 0xbaa3b0c3a510ed 0xb7c12c48778842) (w 0x220611581c090ff 0xef2441c11b0ffe 0x34c06f488585be 0x21de12d8876910f)) (q (w 0x1ab428a837f0cb1 0x10240764889897e 0x220e24f88828813 0x52a445c1c90c35) (w 0x70423c81a310e2 0x1dfa446c49f10ce 0x212043c087019e 0xadc1dc475b8eb6)))) (q (q (q (w 0xdc37742bf857e 0x133e26782188eff 0xb142ed488f89e6 0x17c22edc4b109e2) (w 0x942448c1cd03ae 0x7342eb4251847a 0x22560e685f09127 0x208a44bc1cd0c21)) (q (w 0x105410c48238096 0x226e0f8814a9133 0x175c1f887f90c31 0x1fe60e681dd03ae) (w 0x45244ec4150d3d 0x19c0a5489f82ae 0x228e0bd86d49143 0x1fdc12c82070785))) (q (q (w 0x10341e283c70052 0x186a3fbc3c1090a 0x229e2d588a58396 0xf2a454c5cf0d3d) (w 0x212624283c51092 0x10bc3f688990899 0x1fdc33b4899845a 0x16ac0ed86a507e2)) (q (w 0x22ae0d487f9060a 0x144c33b83f10d49 0x1fe433287f91156 0xe601c83dc8d4b) (w 0x44c455c3c304b1 0x1a940ea8602915b 0x1b1a0eac7f90b56 0x1d9a352c2010866))))))) (q (q (q (q (q (q (w 0x12143e246c78ebe 0x17bc1f7867a8ebf 0x80421d8780915f 0x10ec1ec4781899e) (w 0x164c1f785a89163 0x18041f785d49167 0x22de0ed8590916b 0xf1c1e282031159)) (q (w 0x12141e0840d0fee 0xf123fbc1b90bd2 0x1f14206810f1156 0xc143e2c4850782) (w 0x22b60ed85a89157 0x76c2d148ab9156 0xfb43fb88ab1173 0x1a92455c30507e6))) (q (q (w 0x22e44568195116e 0xfcc1f687f71156 0x17a2352c1d5060a 0x144c1f983ed115a) (w 0x229a0eac1d50d4a 0x7560ea83e70ff2 0x1a9606884b50dd9 0x229e1bf82d90c42)) (q (w 0x127c0e081211135 0x52c45183dc9137 0x6ee0d181bb079e 0x127c41584c91136) (w 0x173c36344c98782 0x226c45386769137 0x4b40f0821b0472 0x106435d489b8182)))) (q (q (q (w 0x1aee3458761090a 0x18623b0c7f91115 0x93442348a38392 0xe5415e48a78d86) (w 0x19642e784ac857b 0x1a1405482091136 0x1fe40ea861b0436 0xdfc1db86589137)) (q (w 0xc74182835306ee 0x7543fc889b0182 0x226c3b085ea9137 0x10cc10047618ff2) (w 0x6543e2c7c5089a 0x16d430085fb0d32 0x10343e24699897e 0x228a3e2c1950c26))) (q (q (w 0xfb41f987f7114e 0x1fdc34c8097060a 0x1d841f983ed07ce 0x17aa0eac1d5060a) (w 0x19dc1f886999116 0x75428987f90ec3 0x17a40e487129117 0x144c44583f307da)) (q (w 0x188c0eac4bf03aa 0x74c3fb47138ff2 0x222e1f683f3060a 0x222c28981d30bd1) (w 0x75438983f307da 0x186c10486ba83ab 0x1fe425f86ad0cfe 0x1f1430c46bb83aa))))) (q (q (q (q (w 0x1fdc1f385c50392 0xfcc25f81d50e86 0x75618286bb07da 0x125c0a583ff1161) (w 0x105620a814a8d77 0x11841b1c0d506c5 0x5441e3471388ca 0x219c07847439056)) (q (w 0x11c4253875a8f8b 0x219c23c81ba8eb7 0x1fde25a887a8377 0x20aa3fcc4190999) (w 0x134a43dc4cd08e2 0x1fde10084d10fee 0x2122440c1211101 0x494377484984b2))) (q (q (w 0x222e21f83d907ae 0x42620d886d0211 0x2202436c43b0e51 0x5ec4104881893e) (w 0x51a0bdc06900ce 0xcf42de41478682 0x29624680a48b7b 0x1d42209c5110825)) (q (w 0x12143fc4751893e 0x208628388988ff3 0x101a3fbc4850fed 0x5cc0bd440787ea) (w 0x141c111872482f7 0xfc41f586628e4b 0x134c25a84148cc7 0x21a20ac20109a2)))) (q (q (q (w 0x11d40e0408781a6 0xe2c439489988d2 0x219c39c81b490e7 0x226e06980ec8e73) (w 0x197206cc0d901d1 0x21ca451c635087a 0x21cc1dc48a785be 0x17841f786569157)) (q (w 0x22c61f98788915b 0x96245bc3f30bdd 0x55c41548b9852e 0x13820abc3c10f16) (w 0x11e421081c10422 0x96c05483dd05d6 0xdfc24f85710646 0x576045815c89c3))) (q (q (w 0x17ea45dc3e70ca5 0xf9c30948bd87ce 0x11c423184d0917f 0x23061f6861888c7) (w 0xc8a461c3ed0c01 0x143435448c5815a 0x10340ab87e6918f 0x27417e86c09193)) (q (w 0x14a435488969197 0x1a7625f869d0926 0x1aa61bb868b0dd5 0x222c3bb87430c55) (w 0xf0409d841b00ae 0x12cc20c85fe8c57 0x1fdc26884d3087a 0x143c0e685b90412)))))) (q (q (q (q (q (w 0x75435f869d0f26 0xdfc34585ae8d3b 0x1e04350468b86ee 0x1e0621984528eef) (w 0x1e4e2d587470bd5 0x134411c84b50c41 0x1e4c07a821b0412 0x1e4e2d581d50d7e)) (q (w 0x95c0e380250625 0x49431583d89117 0x222c437862f0992 0x232c1e0849f0b9e) (w 0x162c10d820906aa 0x222427f867705b2 0xc741d487930a26 0x16ac0ea86410d7e))) (q (q (w 0x1722264c69d0c36 0x824315c2390306 0xf8415b857a8f27 0x4840b784b31156) (w 0x1fdc11c84d10832 0x1afc10d82090cde 0x196428a849f0b9e 0x132430d83c103aa)) (q (w 0x20f432244c98d3a 0x1c3c3ca469d8c7e 0x17bc02282cf04e2 0x32c14683b10eee) (w 0x16cc2ee84870d52 0xc743a385d90bca 0x132425181e103aa 0x8e4352818c84e3)))) (q (q (q (w 0x16fc10d85850412 0x10540c282388d4b 0xdfc41446a98412 0x163c0b7812108ea) (w 0x18ac11c85c909a2 0x163e104877708c6 0x3f40e080a90e11 0x1a94243858f01fe)) (q (w 0x3d424f81d50436 0x121c10d87928b1f 0x163c2d985dd0b02 0x9c40f080f503aa) (w 0x702138c4c90946 0xfcc264458f8336 0x1c3c28987888e1f 0x163a138c2710992))) (q (q (w 0x8040d788670242 0x1c3e24f81f3040e 0x70420d81210295 0x129c25a84df0422) (w 0x164426884d308ea 0x1c3c3458487093e 0x1e260ea859d0b22 0x121c3c486a10b5d)) (q (w 0x164438781d50b3a 0x1edc20d81ba8d43 0x15a409281c11132 0x127c2c8821b0e22) (w 0xea418e83550d26 0x2a438781d50b3a 0x1a8427f85950b22 0x132425185950152))))) (q (q (q (q (w 0x22ca0ddc2710b2e 0x16ec13f46a18d7a 0x1adc34484af02ce 0x7cc35084ff0b5e) (w 0x6c40d78105020e 0x1a2c0dd83230d22 0x16542c985970b4a 0x41e26482710b32)) (q (w 0x6ee02a80a301c9 0xe54138c06501e1 0xb841a983bc84ff 0x9fc1ed838b0c7a) (w 0x9fe10d85150946 0x232425681430331 0x19bc11c80f7090a 0x2a410d827f0412))) (q (q (w 0x1c2428a81d5063a 0x3de0ea85dd0c72 0x19407882b900e9 0x50e28988ac80eb) (w 0x13442e481211131 0x86c0a181998472 0x3dc24380a90e1e 0x132408385f90b86)) (q (w 0x50e08385e10e12 0x13440cc80fd1131 0x3fc07e81c08333 0x86c24f81990e1e) (w 0x8240cc427f8152 0x145424380a90436 0x18ac37a41998e12 0x8242d98515090e)))) (q (q (q (w 0x175413f80c70436 0x50c28a84870332 0x784264810701ee 0xf8207bc4c90946) (w 0x169c090843d057e 0x12cc20d84190296 0x134c23184d1096a 0x16442438515093e)) (q (w 0x8240ea859d0b42 0x3de08380f70b2e 0x15fa083c16b0295 0x186a0a1c11b093e) (w 0x5ae07b81c903ba 0x108417583cf0655 0x115c34484db0422 0x66624f837f09c2))) (q (q (w 0x1aa207bc1c901ed 0x230428987af113a 0x75430684870b72 0x70207bc16b01ee) (w 0x6620b5c2270346 0x6740d741998236 0xae604e86e684ff 0xb8628683490f91)) (q (w 0xf82084c10910f5 0x3c377432b887a 0x94c1ee83d90582 0x12d4259831907fe) (w 0xf04243846908e6 0x3c0098244879f 0xffe12b8253050e 0x1adc2dd82ad0ae5))))))))) (q (q (q (q (q (q (q (q (w 0x106c1e742ad864e 0x8241e7c66f09a2 0x121c18e81c90c22 0x10f607b808b1162) (w 0x10f4257c2090d79 0x13442398650887b 0x121c045831d0412 0x10f607b843d0752)) (q (w 0xa8431e835309c9 0x1d3407080e506be 0x1a921afc2090cde 0x18e41bf81d50ef6) (w 0xc7421e860d06be 0xd7e07b808b03aa 0x58427b88670c55 0x11cc18c820901ca))) (q (q (w 0x8243d7816189a2 0x1afc30d85cf0c82 0x3dc04581d506be 0x18440e488ac86bf) (w 0x10f61af85130a2a 0x12d628981c91161 0x1b0406182ed0645 0x22c18e83550dd2)) (q (w 0x144c28a84b50c32 0xfbc2ee44b586fe 0x12d4306863f0332 0x144c07b81d5087a) (w 0xbb432843ef86be 0x754320831d0646 0x3dc06186e8887b 0x222421e86770cb2)))) (q (q (q (w 0xd7c28a851307de 0x19ba1afc0f70116 0x586104851502c2 0x1adc19181670d11) (w 0xbec36f42ad855a 0x82428a83ce8647 0xfbe1708896879f 0x11fc104875b09a1)) (q (w 0xfbc21ec37f0a1e 0xd7c0ea852906be 0xfbe10f862a86bf 0x19ea1e7c3cf03c1) (w 0xd7c33f84b587da 0xfb431f44c98f22 0x13260ea84c90c82 0x174c28986270d51))) (q (q (w 0x121c264835f107a 0x13841af861e89c3 0x138411187ec89c3 0x1a7430644e18992) (w 0x754264844309c2 0x228c3fb44c986be 0x118c07284b30542 0x1a8c10487af09a2)) (q (w 0x174c249847f097e 0xd7c07b808b0992 0x80426844e18f22 0x12c42df847f0dfa) (w 0x754270864509f6 0x582100c4c906be 0x167424385910116 0x121c1e7416183aa))))) (q (q (q (q (w 0x3dc045831d02c2 0x8042d081d50b3a 0x1484298809a81ef 0xfcc2d5409b8b32) (w 0x165c10081990b26 0x3de10085af01ee 0x1674170843d0b41 0x3dc10085af03aa)) (q (w 0x121c2c8877681ef 0x3dc10081d50b3a 0x3da0b0c0a101ef 0x17c03841998396) (w 0x145427283fe80e3 0xd2c36082fb0626 0x66430880f702c2 0x66629f874e82c3))) (q (q (w 0x176a100c4850f15 0x10340ab42e1899e 0x126024858a82af 0xffa17dc4870f3d) (w 0xd7e3d488470966 0xc621e7c2df10b1 0x1e9a21ec3cd106e 0x88c3da44c98712)) (q (w 0x138623488c6899f 0x1fe400782870491 0x1fac465869308e6 0x138426844f787fe) (w 0xe541dd44e1890e 0x80c41543bb85b6 0x1ea435e8471040e 0x61c0a54521881a)))) (q (q (q (w 0x82424386a6830f 0x1622294c4af115e 0x137c108862b05ae 0x121c1d884d1094e) (w 0x14a4104837f0b96 0x14a41bf86e9095e 0x16241f787f68a53 0x172c38685a901ea)) (q (w 0x82425783ed090e 0xf8c32943ef8a52 0x12bc1f7865702c2 0x14ac1ba43e3814a) (w 0xfbe28983e286eb 0x10b626d81670859 0x17a2257c5131161 0x12bc1f144db8a26))) (q (q (w 0x144c3e843e38752 0x113415d835e895f 0x10342898195095e 0x24c046852c8577) (w 0x12be3fe880286bf 0x12bc0e981db01ed 0xf9c33443e387c6 0x14a61f385a2895f)) (q (w 0x81c21e887507fd 0x11cc259847109a6 0x1444243840d0efa 0x1444269820307de) (w 0x80e45883ef081a 0xf7a103c0b90381 0xaec40142f585ea 0x85437642038406)))))) (q (q (q (q (q (w 0xf5c34d83d8842b 0x81e092820687bf 0x58610183e302c1 0x582101c3e3107e) (w 0x2961018515014a 0x1d441eb81410295 0x209c23884b70972 0x874283842f045a)) (q (w 0xbe419e83308283 0x80e206866e82c3 0xc221f1c4310e79 0xdc404d43ef8dae) (w 0x9aa04dc5990a4e 0x49a1b8c3370742 0x10f61ec83d7007a 0x7c6234846f03e1))) (q (q (w 0x11be28a84b30f65 0x422295c5150f65 0x11c423081c90996 0x19da084c5150386) (w 0x13843f3866507ca 0x70c07b80a50212 0xf9431f41098a2a 0x84410482390d8e)) (q (w 0x80c31d873109ba 0x70c07b81090c8a 0x14ac25884a70a2a 0x2940e685ce8213) (w 0xa1a084c1090b7e 0x100410483c309ca 0x14542e085bf067a 0xf0e1f985dc8407)))) (q (q (q (w 0xf0e1e181cd0c81 0x16f437c838d09ed 0x100632682f9067a 0xe340b088190fb1) (w 0xbe419e85bd09ee 0xfcc2ef41618942 0x11bc0b081cd0802 0x11bc10183c30a2a)) (q (w 0x17da084c1c90212 0x5860ea80970386 0x161c0548047018d 0x219c104862b095a) (w 0x177c2e084850836 0x7542cf81610cde 0x11e28a81090392 0xa1c43380bd0959))) (q (q (w 0x106c20c804708de 0x42628a82090cde 0x38c070801f00b9 0xee415b880a803f) (w 0x13442398109071a 0x11c25085150412 0xeda023c1cb090a 0x98c3f941098722)) (q (w 0x21dc19041618872 0x7409a42038e56 0x1cf2143c10f0796 0xf442243c38926) (w 0x92419844018e42 0xe1440d446f848e 0x183c0ea860c895b 0x134639180e48997))))) (q (q (q (q (w 0x138604284211021 0xc82100c40d0401 0x51a27bc2f306b2 0xbe425080b106e2) (w 0x10341e640b18682 0x40608080fb090a 0x126416182c909f1 0x72c2b2414781e2)) (q (w 0xdc605e87e88593 0x1c27cc3ed0c5d 0x15940e6800d0022 0x14ae00680070022) (w 0x2312298c1cd0ac9 0xdcc20b82f30706 0x15540498097011a 0xafe15f86ee882f))) (q (q (w 0x128405e821b0381 0x1ce22b9c5650aab 0xd0c198457f817a 0xe8c19d4587892a) (w 0xf5c0ba843e8b13 0xcfc18b459187ba 0xad61d182b4862f 0x15920a8c1510e69)) (q (w 0x167629c85958392 0x1ef227cc53109f1 0xfc433b45a1870e 0x604680008b4b) (w 0xb4e169836f0765 0x12921f1c26307c5 0x9418b45a78a32 0xcc218bc2f90052)))) (q (q (q (w 0xb1624e83d7058a 0x27a01cc0390ed9 0xf042be409f891e 0x27e17e809e891f) (w 0x1e8a17ec7f508a5 0xe1c3f140a18142 0x16a624087d48afb 0x19722ddc39b07fd)) (q (w 0x20d229ac3c10a6a 0x1c8c11c45bd8586 0x17061d187248b7f 0xafa2ddc3a10b75) (w 0xf041e183d9007a 0xd7423e403d8926 0xc5403f8083066a 0xf0424e848b05f2))) (q (q (w 0xafe24e83e28107 0xd761ff840f1095 0xcea1e1c0f50195 0x149a1f1c0bd0942) (w 0x3b2021c0450086 0xd5c3f145c9817a 0x1c8420086ee8b9f 0x174e28387a68803)) (q (w 0x125419f82f90661 0xb8624c82e08bb7 0x17e627f8499111d 0x137a170c4ff05c1) (w 0xb3c1d6442d885a 0xf040af42cf8702 0xd6c03d82f682bf 0x1154283844080f7))))))) (q (q (q (q (q (q (w 0x12643ab42f7889e 0x137e13387aa86b7 0x1aaa27fc7df0669 0x1fc123463d871e) (w 0x176e2ed87bf0f76 0xc9629b85490649 0x1a3a2a4c51d1109 0x122c244463f81ea)) (q (w 0x194602f80728c8b 0x60c0c687230d0d 0x122c12b84888307 0x122627e877084af) (w 0x13cc40381790db1 0x176c33a41798962 0x176e17c833f0f3a 0x13f624384fd02f1))) (q (q (w 0x962132c0bb04c9 0x232ec023053e 0x54c08340018126 0x85c183410783d2) (w 0x19cc0744153831a 0x6360d180d10382 0x15820acc1590545 0x14ac2e541e989f2)) (q (w 0xc1e17f86e4842f 0xdaa103c49f040d 0x8e21b5c2a3076a 0xbe419d84ed09ce) (w 0xf8438f836b06aa 0xf340108125093e 0x1fec0e1848b0782 0x11f427581c086d7)))) (q (q (q (w 0xa8c01f82e8876b 0x4540a8836b0696 0xffc1e6889f0042 0x1fec00781c30916) (w 0x7a405c81250782 0xd4c2e68356807f 0x8740e0847b0396 0x127c38f80b9007e)) (q (w 0x81a01fc1e9024a 0x10740a582270346 0x127c1f0843b007e 0x7a400781250782) (w 0xffc1e2403f842e 0x52c1a9841d02a3 0x119c0d181cd0876 0x142444c81c109e2))) (q (q (w 0x89e1e0849f043a 0x21b4085816b0295 0x89a0b5c49f0faa 0x49400782670076) (w 0x89e0f4803f042e 0xffc2d487ad0f19 0x89c1aa835103a2 0x7a401f82670386)) (q (w 0x16942f5403f8396 0x122c0a841d19162 0x89e23387ee82a3 0xa8414f829b02b1) (w 0x13c411b817c82b3 0xf043a1429b8876 0xf1c44f8238853f 0x119c0e1829f0782))))) (q (q (q (q (w 0x127c092821d0382 0x29c11a81e90076 0xf040e1846702b2 0x226414d814b083a) (w 0x8740e081a3006e 0x7a401d849f024a 0x72c0f4800f042e 0x1f9423d831082b3)) (q (w 0x127c0ac848b07fe 0x7a401d803f024a 0x122c1ff816a807f 0xf1c08586ba82b3) (w 0x5ac1da829d0346 0x89c40e83c1093e 0xec01f81590606 0x3c092821704ce))) (q (q (w 0x1f2c2d4403f83d2 0x5661e083ff02a2 0x17120b5c1e503f1 0x1caa0fcc52b07ce) (w 0x8d6341822782ce 0x133a080c101042d 0xf4429a429b8a0e 0xa8617f85a0853f)) (q (w 0x55a151c4810b4d 0x126c0a04157890a 0x51e1d281468283 0x1722162c2630589) (w 0xfd40b543038436 0x6661fb819882d7 0xc921a8c5130a41 0xf9c33343258e4e)))) (q (q (q (w 0xe960ea861c86d7 0xed62d680970c09 0x844054858f08bd 0xbbc254873f0fe2) (w 0x2a442b888c87eb 0x46c36187f1049a 0x7542e887fb04b6 0xfe412180f887ef)) (q (w 0xccc25483f508d6 0x90e1778321070a 0x12ec39180d50429 0x241238720842b) (w 0xcce31a8013001e 0x113c1ec81690879 0x141425b84c882d3 0xfa61f48666870b))) (q (q (w 0xcca1dac1c50769 0xe1437982db05be 0x4f428284d9085e 0xce40df84f2827b) (w 0x12dc1c481350256 0x9640018009003a 0x42c22a82db05be 0x6e40c5841110ae)) (q (w 0x76282813b027a 0x141426c81f90441 0x4f61f3884e8257 0x13640fc821909e9) (w 0xc1400e83970a0a 0x13640fc8218837f 0x1f5a10cc305003a 0x4f421b814b01ae)))))) (q (q (q (q (q (w 0x11b409581bf086a 0xc1400e82190e82 0x141426c81f9072e 0x742828786803b) (w 0xc01f401d872e 0xf043fd81430016 0x19e2005c27d04f2 0x74460403f87da)) (q (w 0x128c0e888030016 0x1b0a005c31d003a 0x19ac13680d302ba 0xe5c00584d903f2) (w 0xf0412d87f30872 0x2a41f6801d1006 0x35e17783210d0a 0x119c42084e9076d))) (q (q (w 0x73c12c83530db6 0x20740a1803b0006 0x4ae1e087fb0236 0x230209ec00903d1) (w 0x2c06b83770256 0xc7400e81d11006 0x2e25181d5060a 0x7602680f908bd)) (q (w 0x74418e81431181 0x13625188030782 0x123442f810d10f9 0x2e444140d78782) (w 0x90400e819b1182 0x80c1c180d71186 0x20ec0268003023a 0x12d41e884a908d6)))) (q (q (q (w 0xc140e88803007e 0x13617784a303aa 0x127c12d842107e9 0x1b0a07cc7fb103a) (w 0x185413b82510b62 0x11ac41d838301f2 0x116c22c82ef0406 0xfda086c241033e)) (q (w 0x18740e7812b876a 0x47401581d5021a 0x73c121812a821b 0x207424f825b0842) (w 0x4ae1e881d50ff6 0x55410183830a6d 0x12a4235845f077e 0x4ac304861d0c2a))) (q (q (w 0xbbc0ea8869021a 0x2c08e83d1009a 0xefc07c85f0821b 0x80c0aa83830a6e) (w 0x18142f984a908d6 0x35c08685fd0c0e 0xbbc0ea8305023a 0x35e00183d10016)) (q (w 0x94207cc3f30bd9 0x70c2ea410d8bca 0x5561f9812b8bae 0x740cf83f30219) (w 0x1b0c184823d06d2 0x12a4235802b07a2 0xbbc0ea80f91076 0x1b2413b410d82aa))))) (q (q (q (q (w 0x10b422f83830356 0x9042d885790a9e 0x11ac41d8155021a 0x13422182ef0952) (w 0x3e401583d10016 0x35c45b81d501ae 0x1dac20540d78016 0x16c404d856f065e)) (q (w 0x24625480990122 0x1fc400e807d04a1 0x1b0c184826d06d2 0x10b203ec46b05de) (w 0x2662bc82770706 0x50c2cb83f30d61 0x26e1e080d7063a 0xfcc04d88550b25))) (q (q (w 0x2b413087f08137 0x50c30a409b8136 0x8f403e410d8bca 0xbbc41d84a90d86) (w 0x1824047809880fb 0x1f404b81550286 0xf041e8831d021a 0x11ac177883b07e6)) (q (w 0x2c02684430952 0x187a047c09b01ae 0xfcc04785ef0286 0xf0406b800b063a) (w 0x23c42d85ae811f 0x17c20aec3f30016 0x2440aa814303a6 0x110c18e810d00fa)))) (q (q (q (w 0xfcc2cc83c107a2 0x12a423582ef1076 0x13406b809b011e 0x262026c15d0016) (w 0x50c1d2408f87f6 0x35c1e0831d01f2 0x168a026c1d5009a 0x1341f388bf0396)) (q (w 0x9bc056807c8123 0x71445e8091012e 0x6e41f3865f117e 0x13425781d506d6) (w 0xd64263400b8016 0x15c071404d8956 0x754052863a80fb 0xedc1c5884e8123))) (q (q (w 0x1994286834909ca 0x191c0ea863b0122 0x19941a4850d0fb6 0x191c0ea863b0122) (w 0x19941a4850d077a 0x191c0ea863b0122 0x1f3413585868133 0xa6426684730722)) (q (w 0x9e41a1850d08fe 0x14341a183bc8137 0xe341db40d78132 0x1cb406b809b109e) (w 0x26e04c83430a1a 0xa6442788051001 0x182c04d86650cde 0xe4428a83b90132)))))))) (q (q (q (q (q (q (q (w 0xaac41c40998132 0x35e429814a8137 0x35a086c0bf0fd1 0x6e206bc4790346) (w 0x17720aac8030576 0xeda0aec5ed014a 0x135c156419b8716 0x684005867c833f)) (q (w 0xdfc338823e8347 0x32a0dfc1a30cb6 0x1c5a0e2c6c304ea 0xebc01682a706ca) (w 0xc8414683b10d0a 0x196c17786310ce2 0x1fc2016c0950346 0xa2c05580c904e6))) (q (q (w 0x254016837d06f2 0xbbc3188671038a 0x2132016c1a30cb6 0x10dc1188719073a) (w 0x1d640cb829b0e46 0x163401f82230ba2 0x68c32d802d01ea 0x141c01f402d8cfa)) (q (w 0x1b72016c67d005a 0x68c32d86c304da 0xb60168681037e 0x3e401681db0b59) (w 0xc407402d8cfa 0xf042c8876d04f2 0xb60d0802c812b 0x2ae25b839d09e5)))) (q (q (q (w 0x48c175803702f9 0x68e283870081f3 0x8d20dfc46701ad 0x95418941c586fe) (w 0x61e0c8818683a7 0x131a0edc4810f85 0x5ae254832f02d6 0x17520fcc48b0f15)) (q (w 0x80e44a860307e6 0x119c23c887101ad 0x35e08d849f0b6a 0x137410882070285) (w 0xc7424f83d90842 0x181425483c10236 0x180406b80c101ee 0x50e02b828281af))) (q (q (w 0x180a06bc0d70405 0x181c06b889507da 0x694143801481af 0x57c441816f08ce) (w 0x46c1e0881d0ffe 0x81e06b85f7017a 0x1cfc23e84850c09 0x6940e0821103da)) (q (w 0x540a58301016e 0x562da810f0216 0x1cfc10881bf06e1 0x108400a82010c0a) (w 0xf0440e815f10e2 0x127c2da811b040e 0x80c30380d70bee 0x35e1d380e8802b))))) (q (q (q (q (w 0x210a0afc4850d99 0x50445a4015802a 0x5444a86030b6a 0x119c26a40158392) (w 0xeb414784c2837f 0xf9c30141ed86de 0x5600a85fb112a 0x1af2100c29b0801)) (q (w 0x542f8420382ae 0xa4a0fec1fd002b 0x12dc27942078522 0x60c4304219892e) (w 0x1b40a942218e46 0x36c3c1872280db 0x14f4312832881b7 0x8c634184dd0562))) (q (q (w 0x18a211ec21f0e45 0x70c00a423f873e 0x193c01686428387 0x90e04b88128483) (w 0x1a7c10f84111029 0x111c3a142338466 0x956217829e84a3 0x1b7a106c2090419)) (q (w 0xb1c074425b8716 0x2dc0f4426d81da 0x101440440b7817e 0x7c60f8818c84e7) (w 0x18608f806102f9 0x7dc406814d0365 0x1d9c391872e829b 0x2443234185830a)))) (q (q (q (w 0x940ee81148123 0x1e342d4815b036e 0xb4412c4275861e 0x45444f815b0e0e) (w 0x94053808103ba 0x33413a8027036e 0x10fa012c3c10902 0x187a013c5190a06)) (q (w 0x18743e485031022 0x18441e080850842 0x2063e4851b0c1e 0xe6133803909bd) (w 0x17fc1ff809f02b1 0xe416285650106 0x124c1e081dd05f2 0xe418b81c68073))) (q (q (w 0x21430840398782 0x20e1e08517088a 0x10f421f81a709c5 0xff40eb813b027e) (w 0xa742ff82ff0106 0x1f2424085a9078e 0xc3b68263000a 0x2040ee84930782)) (q (w 0x175c1f88618813f 0x44441587c90106 0x44c1e081dd0902 0x5dc2b24083813e) (w 0x10f41ec86110246 0x2041e08493010a 0x45204fc08303ba 0x12a40f7852f0276)))))) (q (q (q (q (q (w 0x184430f809506da 0x110c28d850303ae 0x1f241e084810926 0xe430681dd0c3a) (w 0x9a404f80830102 0x143c3e440398f92 0x75c07b40398072 0xe41a6833f0c1e)) (q (w 0x5140d383068103 0x1db438d81ef0bfe 0xf0442480050006 0x4ec41540058996) (w 0x1413c8419087e 0x12043bb40058782 0x80c00240838b72 0x143c0ee81d70106))) (q (q (w 0x2141d484810926 0x20426583470782 0xd0c26540058072 0xe400286110692) (w 0x7fc06a80e0800b 0x1044207814b0bfe 0xa443f40818b72 0x20438383c708aa)) (q (w 0x94218843304a2 0xd2428b83c103ae 0x145c01e84810072 0xf601c86110686) (w 0x9641e381131055 0x1bbc13c86db07fa 0xf641eb813b0246 0x1c1a040c3c1087a)))) (q (q (q (w 0x100a041c2ef0e06 0x1c8c0ff83610876 0x1f4c06f80e5010e 0xf040eb885d0106) (w 0xd3c306860f0b72 0xd241a1803d0102 0x9424984810c22 0x960ee80050072)) (q (w 0x95430c81dd0dfd 0xf04270403d89b2 0x187401e861f004a 0x115421f4081800a) (w 0x96413c8297004e 0x1d0c41580290276 0x14bc37084810e0e 0x183c19f860d06da))) (q (q (w 0xf430f84a90102 0x1430e80390902 0x7741e08025010a 0x23400b400583ae) (w 0x7340024017835e 0x6ec15c84f8800b 0x13fc05486c4804b 0x1e1c02d80e6804f)) (q (w 0xb201cc25b0012 0x9ba01ec1d50a46 0x1a54016405b812e 0xcfc188408183aa) (w 0x22041c48305f2 0x13ec0bc408583a6 0x4c007813c810f 0x27e2128406812b))))) (q (q (q (q (w 0x29e0fb81ad0989 0xd8a066c2db10b1 0x216206ac2ff0736 0x3860cd85490776) (w 0x1f72073c5bb0bb5 0x2d40974111832e 0x95a089c2230746 0x5040dc41238146)) (q (w 0x1b40c1412f83a2 0x175c2d9812e80db 0x92097c8930bd6 0x17ba09ec0590e76) (w 0x24c063412f825e 0x110c4584045808a 0x16da0a0c8930bd6 0x81c194414588c2))) (q (q (w 0x1720acc6fb029e 0x9f40988887040a 0x5e6044853880bb 0x14e42e780a3110d) (w 0x1bc171805f10b2 0x17a40c8874b00ee 0x12842bf805707da 0x1bdc05480790bae)) (q (w 0x32c06280410086 0xddc06083a90b66 0x1d9426c86eb0946 0x6e2021c5e50bb2) (w 0x12141a8406f857e 0x6ec15c853880f3 0x6461d18228818b 0x21620cdc2530625)))) (q (q (q (w 0xe8442c41a78736 0x6de1b383ae835b 0x74e02c85b309a1 0x344071810701d1) (w 0x1c4039802f030e 0x28c04e853900be 0x1642d9877303a6 0x1c6245835c805f)) (q (w 0x226a039c22f0155 0x41e054821b0716 0x14743d887870199 0x3341bb819e819b) (w 0xfb409785d90bd2 0x7d40ce8016830f 0x78200bc4a90e2a 0x6a408a419f8352))) (q (q (w 0x74e3118014822b 0x55a00ac7490029 0x6a407b41578352 0x860d4802081ef) (w 0x1b2a0d4c1a904a1 0x18ea0ebc30b08ba 0x19220f0c641000a 0xef427282df0716)) (q (w 0xd4c28e80c107b6 0xfcc0e485de83df 0x2e4059856283ff 0x72c0f7859e8167) (w 0x128c30783ed0c96 0x7be03286ce8173 0x7860f081d50c8d 0x13ba101c4990ea5))))))) (q (q (q (q (q (q (w 0x81e24c84b70732 0x30c293828d0aa5 0x75401640c38126 0x162c31086b8805b) (w 0x1c2c326413f827e 0x7540ff860e83ab 0xb6016815c83ab 0xf7a070c51d01c1)) (q (w 0x21620aec49f0782 0x1be0dc806f00e2 0x11ba050c2f90141 0xe1c3cd831500fe) (w 0x1274245857d0542 0x16cc0dc88b100de 0xe4a03fc33d05f2 0x5042f441ff8a0a))) (q (q (w 0x61a070c0e10453 0x1e3c0764187808a 0xe2c09880d30146 0xe540f887668263) (w 0x147406687590472 0x61c05481410bd2 0x177c2d981c30262 0x3841a5859300fe)) (q (w 0x3360f985d70436 0x23e047854b0425 0x17942ec812f0282 0x206a098c25f04ba) (w 0xa540984141809a 0x33440684a9098e 0x1fc2ef802d025e 0x13418f801c8263)))) (q (q (q (w 0x12a426382950bb2 0x105c0d74187825e 0x176421681c30aee 0x4aa0f8c12f0752) (w 0x175c0c381f1002e 0x12a4263829503ce 0x164c09780cd101a 0x9742ec802d0696)) (q (w 0x1fc2ef826104be 0x50411a401781c2 0xea4182825d0bca 0x203425484c7052a) (w 0x177c016812f019a 0x5c09885d900fe 0x17642f284ac802f 0x38609783a9060a))) (q (q (w 0xdcc10985450ab9 0x203414a80e1046a 0x5c27b83050752 0x4bc25480cd098e) (w 0x4c603f85df005a 0x17642f282af1035 0x203414a83a9060a 0x12a406684c709ee)) (q (w 0x1fc2ef802d025e 0xa941e784508283 0x175c40d8767020e 0x1cac19381e30842) (w 0x17a428e80e10262 0x16cc00b84f70282 0x12a42638295080a 0xb409780cd101a))))) (q (q (q (q (w 0xc141d4807f0bbe 0x38200bc5e50bb2 0xa5400b8683009a 0x12a4066880d098e) (w 0x1fc2ef802d025e 0x5ac0fa84c6802f 0xfb42a88367011e 0x20442ec85e504be)) (q (w 0x12a40f68683038a 0x1784016809b06fe 0x30c0d7404d802e 0x5742f1407f864a) (w 0x70c03f82a50852 0x175c22e82f3015a 0x7b40268571064e 0x12a41bf842105ea))) (q (q (w 0xc742ec85e51022 0x4bc00b85e1005a 0xbe171802e805b 0x1aa016c02d0d69) (w 0x39401b85bd00ae 0xcec0da808b01e2 0x128405e83770086 0x8440b385d70e56)) (q (w 0x16cc0b2872306de 0x9dc29f8231009b 0x176425482a906de 0x5e2035c5e506ce) (w 0x23429682570056 0x5342eb808b0126 0xdbc1b3827700d6 0x177c17c880d098e)))) (q (q (q (w 0xaa42f285d9005a 0x4bc00b85e10952 0x10ac0d5801c80d7 0x1a0c26e804300f6) (w 0x177c2ec85e5009a 0xcba00ec4a90552 0x15ac00e86f10816 0x17642f285250a7a)) (q (w 0xb42ef82f9060a 0x5c2f084a90552 0xdec0db401d83ee 0x10c169801c8087) (w 0x5c2f0812f00d6 0x34c01080e2803b 0x177c0dc806f03f2 0xfb420285e9005a))) (q (q (w 0x1784097836f065e 0x89c2fa4021802e 0x15b419484bd0ec6 0x130420582cf0ad6) (w 0xa940d380f08087 0xc9405d805f0422 0xd9c1d580c50d06 0x177c00b85e10bb2)) (q (w 0x10c19781f3005a 0x8445883ed005e 0x176409781f303ee 0x7407a85810bca) (w 0x6b2010c0170bc2 0x1bc2ef404d8736 0xc0c0cf406b805a 0xbc026806b01a6)))))) (q (q (q (q (q (w 0x59c04f85e9005f 0xd9c1d5872b0d06 0x1604010880d098e 0x177c251801d01ea) (w 0x4bc06084a9005a 0x762ec80170bc2 0xb42ef84a3005d 0x1dec2c088b10182)) (q (w 0x1d92010c0170bc2 0xdbc04980210a66 0x6742f384c7035e 0x179400e813703ea) (w 0x12a400b85e10bb2 0xd040504017825e 0xb42ef80170b26 0x760a78042802f))) (q (q (w 0x6ea00bc0170255 0x136c35e40218412 0x17b410483ed0bd2 0x224c2f54017802e) (w 0x21a00bc017005b 0x11c2eb402f8922 0x17ac1e881b88087 0x79400e404d9126)) (q (w 0x20941b6832f03da 0x74200ec4a90d06 0x1e4114406b800a 0x179400e812e80df) (w 0x1e600b85dd0bb2 0x177400583910bbd 0xcb4330407b802e 0x84421083d707b2)))) (q (q (q (w 0xee417286830e56 0xf04097851d076e 0x177c15f807b093a 0x110c03c85e10016) (w 0x1774114806f0bda 0x178c00285eb002e 0x72c2c9406f809a 0x17940e183ed02b2)) (q (w 0x20941b6832f0bb2 0x142f5812f0952 0xe042eb80170bba 0x1bc2f6812f06f6) (w 0x12141a881d080f3 0x52a03cc079000a 0x12741e087290dc6 0x1fe23a825a80f7))) (q (q (w 0x1fc23e836101dd 0x1ec093817102e6 0x1044207885905fe 0x1bc1bb85b300d6) (w 0x98c40f80790bc2 0x12741e083d907ae 0x140b481d080f7 0xd14105859280ff)) (q (w 0x22e403f81c31032 0x93408180290e8a 0xddc03d83c5078e 0x178400b85dd00de) (w 0x12741e0881f00f2 0x8e4389876680f7 0x1c8c2cd81bd10b2 0x16cc394806b0a3a))))) (q (q (q (q (w 0x1e42f0806f06ee 0xf041eb826307b2 0x1ee2eb807b093a 0x175c1f183d506e1) (w 0x1bc1bb873f0422 0x119c232807b0842 0x1fe09784850bda 0x10cc28e81a90b7d)) (q (w 0x4bc39f821100d6 0x1e42f083c10b66 0x1fe03f807b0842 0x75a043c1570fcd) (w 0xf141e3824d0206 0x21c0e8408d812e 0x1784002807f0bda 0x10c2f0407f80f2))) (q (q (w 0x11241dc404380f2 0x1ac219851d03fa 0xddc2d9873f0422 0x108403c85e100de) (w 0x10c2f6807f00f6 0x1342f14043825e 0xdfc09740438086 0x177c037800b0bc2)) (q (w 0xb400b85dd0086 0xb626b864c802f 0x15ea021c0a91045 0x214400b404d870e) (w 0x1be20c809480d7 0x2fc08f822b0fd1 0x1ee1b6853a80f3 0x183a03fc7690c19)))) (q (q (q (w 0x21e308860d0016 0x5a047c0470c1d 0xadc229409b83ba 0x1c842178401045a) (w 0x1c6432a40a18a0e 0x11c42e940bf857e 0x2fa060c39f02c2 0x8b4283842f040e)) (q (w 0x170c05040bf8b86 0xe6c32a40a1817e 0x63c0b140bf8742 0x31615881988187) (w 0x3361f283ed0cc9 0x3861cc839f0129 0x16e40e683f30c5d 0x38e2ca8245002e))) (w 0x3fc05488410b71 0xe581fa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438108649850052614),(2,2040039),(4,119860593524869),(5,123703179010133),(7,119860593524871),(9,119860593524883),(10,118211795779636),(11,1376296),(14,314474553042897654390150832194),(15,918837689620578448),(16,139102516289669),(18,959370084454809713),(19,4990007617582793082260203461935129),(22,9150548896857805537302),(23,9408979025203170099362),(28,5192915901400552931151704545722501),(30,436896998315434009),(31,138554572243065),(33,680090276534231065),(34,29138736037893),(35,16980385975),(36,1116971880478351369),(38,74961702855361106359713912),(45,391859900382388246),(46,120406456533124),(48,71938096854073946101915783),(53,426024),(54,97317651923089),(55,1139542663026655438),(56,8892371094902989766861),(57,1153061708849963191),(58,7637807827212045525128),(60,968374537145409671),(61,563009333559468052),(62,103365704106129),(63,1135023666544517213),(64,53332153114644),(65,136903627808964),(66,8043753310768690528389),(67,963886880704634976),(68,14295687315),(70,9003074081732839251993),(71,139103322161238),(72,1139537163924217958),(74,131956026753228),(76,139103657795686),(77,2039848),(79,2576175538829833561149505236582446),(80,1148550411634606176),(82,139102516093015),(83,563017027187785773),(85,1153061708849963198),(88,8486470664936548933766),(89,963870935705747542),(91,1080982120351064196),(92,1013427578130604118),(95,1008928926507565152),(96,1148550411634532559),(97,8892393596405767504012),(98,33854018585813373099032620),(102,16644882545),(106,137453652074683),(107,628941248031083339339705532558),(108,855787843116769422),(109,7010614017409712005261),(112,1148549861341847756),(113,108311694327940),(114,140200484560919),(115,1121514519011041442),(121,563000534983155732),(123,1139537709519003701),(124,8781690615065086386311),(128,16980148387),(132,140752589619415),(134,7932955736241568268423),(136,1085481873164083336),(137,17114521747),(138,774711505958502453),(145,14430150789),(147,819750800968704134),(148,1035923583082487942),(156,1769972931565568044),(158,64382863906322722646532209),(159,9150364261369926058000),(161,1085481871016599694),(162,138003005079700),(163,1148536116372553878),(165,102266259734690),(166,572025875709927444),(168,1062973771504853198),(169,797226204553945230),(170,139103657697401),(175,139104999669933),(176,1148544913740849359),(187,1040455223477985427),(189,9076838540038198648975),(193,97317651882124),(194,132503030743188),(198,74356538820644808399437968),(200,77380661402831872966623394),(205,118761551667348),(207,1116992774421545013),(208,16913473660),(209,1148550411634475184),(221,117110606012549),(223,1139548160517439667),(225,1499188),(226,572025878663061551),(227,124259109470341),(233,16643981364),(234,1753174),(236,414377898519330841),(237,136905372737751),(240,9335088446873300566118),(244,131951194325124),(247,932341889620836485),(252,129757875970212),(255,1148550411231813822),(256,140203907670230),(257,9408839394920943370390),(259,1153061708313092311),(262,16980582641),(266,986391135013683362),(267,1966243),(268,9445881510652762874046),(272,851269399746805896),(281,9445877012551230283938),(282,69827377741871),(285,80273342496835),(286,12819341474),(287,9408956492909435781240),(288,138552828133500),(289,4612122914324513988633),(291,896305396087570564),(292,950348591616016516),(293,124804368744580),(299,118211795386501),(301,137454054760658),(306,9076798001593970188423),(309,126457663250566),(310,113812205420694),(312,999912929481638033),(313,7315431461),(315,15053020595190753755202),(317,923326993851793540),(319,32989308690452),(320,932334193106534532),(322,986377388634980484),(324,1117012568180719693),(333,17114734799),(337,136905708413144),(342,314470623664994976676175855620),(345,1099002567651074212),(346,140204511797463),(348,14295728275),(350,9445746394416597680278),(351,132506655056079),(356,84122438516868),(359,69825498677327),(364,508960090515251217),(368,1148557007630491810),(371,9003092096140678144206),(372,131956429430928),(373,130857387475110),(379,72846488530926476014780590),(381,140754468946133),(382,633898146676437117012423262342),(385,122060220588186),(397,1153061709319864533),(401,137453853434069),(405,74357461319989076585472166),(429,9408924967162288111778),(431,15089733919008555704326),(437,138553901154425),(442,307041169708493863709275947074),(450,1148550411634614491),(481,436862909092601864),(484,15839297700),(489,53332622442513),(497,999917328870719671),(500,1135033558257049641),(503,414377898989232148),(511,119861063303365),(512,1148550411634524366),(516,74961592098329422048968824),(521,1139543211977056432),(522,9445872510601608413346),(527,140754200223957),(529,572025879736934494),(543,1144046262788145326),(544,1144045712428351662),(561,140754468757692),(580,1148557009375371469),(583,127006882062502),(617,140754468831420),(623,8523368657784918950023),(634,1153061708313116862),(636,80273342496881),(638,77078356160951921304838306),(660,126454038732824),(664,136898996650116),(672,1117010915222388856),(673,3350845),(676,132506252411085),(678,80273342496875),(682,118209782366374),(683,954843394345042004),(684,1134987379439861884),(685,1143994578694602878),(687,1121515609998917656),(689,963850593599782998),(690,100065357119620),(691,1035908187637710950),(692,684627416702812184),(697,7932901683698043240580),(698,1008886589873487968),(701,1117012568181407864),(703,8191322743263783567505),(708,9408947481311798935702),(718,80273342496808),(733,122609976647877),(734,15436669071),(735,1153025970024071330),(736,1148553161084690594),(739,382843355748802580),(745,1148555360108077278),(749,1121518367436087458),(755,68723436593188),(764,9408979025751449460898),(773,16980336855),(779,477416199010238508),(787,1564798),(789,77380587606820339515146385),(791,1116972980930379896),(793,1117015317564457080),(798,140202833805527),(799,53327991848977),(802,118211795779732),(808,936845489248239751),(814,14228693133),(817,16108011561),(825,113260906021007),(833,69827377741886),(838,572024230469492798),(840,51682885394454),(843,9408839395470833500310),(844,16643981352),(847,12819202210),(854,141295700902008),(855,139104396001476),(856,1253416),(857,10200875032),(858,327704),(862,140754468872380),(869,382835108740366361),(872,103912372674652),(873,134155586904269),(874,76775054650753708889129102),(887,117661570228358),(888,62128917282848),(898,17047691390),(899,136905037201604),(900,22541666271252),(908,1153054011731583152),(910,572024230469492830),(912,140203907670214),(913,12685000866),(921,1099002564899315845),(923,56630687973398),(924,8191178622027722571921),(927,69827377872958),(931,22542136057876),(938,9335151509360161947810),(940,1153054008510218385),(942,936845489248256133),(943,139104396001444),(944,16644964472),(947,132503634845858),(951,1144046262788145329),(953,1085481871150817420),(954,792713258406576263),(956,131407076188294),(957,53332622385169),(959,117661570228367),(960,9445818460257039810735),(962,74357424381469331744276614),(963,1153054010859307213),(971,131404458352765),(972,16980517052),(975,140754468946164),(976,819738700769828885),(978,1153054010859307153),(980,140754468946161),(983,17181941996),(984,132506252460240),(988,9076770979996205965462),(992,9076838537839242788999),(994,8191178622027722571918),(995,9076770979996205637767),(998,1130525566757953671),(999,17114603728),(1008,1108005919353659542),(1012,7932955736241568268438),(1019,140754468323490),(1020,140754468946125),(1022,2072817),(1025,16108011641),(1032,572025879535558743),(1035,116561924366501),(1040,1148557009375518882),(1041,382835108136296470),(1046,999908531435126919),(1047,122604070346862),(1048,382843355748802585),(1049,851249055224209428),(1056,9408695262138332397718),(1073,95669055668379),(1074,1139506374109200529),(1077,17046683688),(1079,1116993323036344440),(1080,9076883578784056729766),(1081,1117016417612955768),(1084,9150233644883486449689),(1088,1040432131183337622),(1091,14698053772),(1094,72846303851796762539081878),(1096,2039860),(1099,16711942240),(1104,837764099563708551),(1106,16644251768),(1107,9150670551780159004792),(1108,136352261046392),(1109,9445849982155896750200),(1117,126458870571104),(1119,15436529785),(1120,16107618425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539998,get4 s2539998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4062ac80e30201 0x38c12586af03d1 0x2bc2c441078ab2 0x4408040af8932) (w 0x35625d80d48203 0x782059c0bd0165 0x126c03940918122 0x2fe1c880be80e7)) (q (w 0x21208fc1490429 0x9e403840858146 0x446171811080e3 0x18f2017c47f005d) (w 0x12c42fc412b868a 0x3e621980f8825f 0x36a098c4990321 0x109c04f40db847a))) (q (q (w 0x4de112818c813f 0x5a0a0c189002d 0x5fc00b41498316 0x55e0c98016829f) (w 0x5a0acc195002d 0x60400b415d8392 0x146028801682cf 0x5a027c04f002d)) (q (w 0x45c00b4169839e 0x47608e8016822f 0x5a08dc11b002d 0x43c00b410b8216) (w 0x4ce0998016821f 0x5a08cc119002d 0x4b40934017826a 0x4a60968128824f)))) (q (q (q (w 0x14a08ac12d0229 0x4b40cf4053825a 0xddc00e80be825b 0x56c08a8014803b) (w 0xd5c24581510796 0x2cc1f183370722 0x38c12585650942 0xa041428249048e)) (q (w 0x155a00ac4a3063a 0x153405883e3003a 0x9ec08384f90476 0x92412380af0ab6) (w 0xf8a00ac0150aca 0x10840ba8127105e 0x12741ee83d70ab6 0x41c0f4824b0e42))) (q (q (w 0x167400a8249048e 0x7624c85c0802b 0x2be00a809b0c5d 0x56c05781151121) (w 0x18bc24087070796 0x56071824b002a 0xf2c057c15b0229 0xf12058c4810e0e)) (q (w 0xf2a057c3cb015e 0x3fc2b940b38916 0x42200ac01501fa 0x159205fc33d0a3a) (w 0x2bc0ac40fd8436 0x6cc08183ca815f 0x122c057823903e6 0x147412580e301fa))))) (q (q (q (q (w 0x3ec1e540af83d2 0x38c24583190492 0x2be057808b0496 0xbb412480e50e6d) (w 0x10041aa83110ace 0xb2407181e90916 0x2bc25180150ac6 0x3960f480fd0536)) (q (w 0x4e40568691014d 0x12a410985470002 0x61bf8683038a 0x179c000814d0c2d) (w 0x156c1bf8683038a 0x158c057857501ca 0x41c1648569002a 0x2ca000c23b0a9a))) (q (q (w 0x4081824b01c6 0x18bc058809a8003 0x92c0718001014f 0x2c01e85748003) (w 0x542b182c90ad2 0x38c05380010aae 0x14c431740018496 0x40e18564802b)) (q (w 0x8e0118144814f 0xfa2056c48f06d5 0x5a057c119024a 0x2c644681490216) (w 0x2b41f9803b0066 0x174401f80af06d6 0x2f42e880b08067 0x20c40f98162815f)))) (q (q (q (w 0xf24321824d0cba 0x22340a4841103f2 0x2f409981690b5a 0xf6416086ef015e) (w 0xfcc24f81c30782 0x174401f836b015a 0x1e7a019c11b0066 0x59c0a5403f8966)) (q (w 0xe3402640ad8292 0x2be0ae88c0809b 0x103c0ac851d08a9 0x2bc1f980b185be) (w 0x1c43b040b387e6 0x38e059834904fa 0x3341f580b10ced 0xd2405980e30cca))) (q (q (w 0x3360c186508167 0x29a071c0a310dd 0x14a072c089019a 0x29404840198032) (w 0x1e12048c31d01ee 0x43c0e340a58f8e 0x16f407840f78782 0x344450801481f7)) (q (w 0x3f607680f1019e 0x1dd207fc1f504fd 0x340804107809e 0xffc3224101800e) (w 0x49e08b88708233 0x4bc1cc806f0635 0x104c40b406f85c2 0x11c405683c50ebe)))))) (q (q (q (q (q (w 0x40435e87a903d6 0x2b6242840d097e 0xaca014c0290229 0x25421d814b0216) (w 0x86427a84610972 0x4061e0821709e6 0x24009800f0001 0x171c0f980c2822b)) (q (w 0x10441e4824d0cba 0x4be30687a10216 0x7fc27984b70229 0x29a08ac499071e) (w 0x26009800f0012 0x5640d1871905b6 0x2007c42f070a 0x4e0088007001a))) (q (q (w 0xbf2084c33d0211 0xf04219811701f2 0x42c20881f881f3 0x7040518038822f) (w 0x11c423c84770002 0x5f40bd806900ce 0x2242df84330242 0x610d849f0026)) (q (w 0x4e0ac80f90b7d 0x42c02b814102c5 0x106c08583c68073 0x1de41984057890a) (w 0x13cc27a84730f9a 0x9cc18640698932 0x29a03dc1d900f6 0x1e0088007001a)))) (q (q (q (w 0x1a2006c22301f5 0x1ac41ab82230746 0x4605785070946 0x452051c15d0c25) (w 0x1424097821d0162 0x200c003838f06b6 0x4603580110256 0x14a404b80811175)) (q (w 0x20600881d50d62 0x20407cc15d0c19 0x2e400580f88103 0x4603580110102) (w 0x1ea01cc41b0071 0x2e203dc61d00fe 0x304004400b8016 0x2062178507040e))) (q (q (w 0xeb425383770ba5 0x204120836d0986 0x1c6441082cd080a 0x10bc05081a3089a) (w 0x1c05781590a0e 0x88c08040818022 0x3c1c783c102c2 0x20400584970a12)) (q (w 0x4a2005c0f90022 0xfcc005400f82e6 0x3e01a800e8017 0x46027805103d1) (w 0x240538059020d 0xec00640358246 0x48c0f4400d84d6 0xcec05a80bb0077))))) (q (q (q (q (w 0x126400582f9001a 0x55c00881ee801b 0x7a4054863f0b06 0x189c1328113028e) (w 0xbe424c84d90c22 0x3600686b50016 0xcf4284862700d1 0x57400584d9001a)) (q (w 0x99c0d280a6801b 0x126405b833b1082 0xbe410e80f70236 0x7400588c1001a) (w 0x2e1d183f3000e 0xf22006c15d0c39 0x104408580c30cba 0x15c0938754809f))) (q (q (w 0x12741e08485081a 0x1c46088bf0c3a 0x15c25f807a80af 0x3e40ae86b5012e) (w 0x2541d0857e80af 0x1c20c841b0c16 0x16400c807680d3 0x220400482e710ca)) (q (w 0x11cc23a84df0f72 0x1a431584d5046e 0x82424283c1093a 0x1de003821b0c16) (w 0x1940a183a10f89 0x1ee00380bd05ba 0x6bc0d8810503f5 0x12c43fc80e08103)))) (q (q (q (w 0x6fa017c02f09f6 0x1b4c004409588ea 0xbe003802e8143 0x126427e8489047d) (w 0xf4c2c540b7800e 0x1c07380828173 0xf04206808c8107 0x1d7c0148706811b)) (q (w 0x4ec20687a908e2 0x1c23f850b082a 0xe610780388053 0x112a060c4190011) (w 0x16420787730882 0x144408440e185c6 0x43c399801681cf 0x3e624a82a2802f))) (q (q (w 0x161207dc0290135 0xe8400480e10ef6 0xddc26c80050736 0xcfc18e855f0a32) (w 0x3841b681a081c3 0x38607c80fb112e 0x3ec0e6807f0c21 0x38600380e10bb6)) (q (w 0x1254287847f0949 0x3c419682ca81f3 0x5b40b782e90742 0x106411c862b0012) (w 0xfc3fb84d3043e 0x11fc07dc0070412 0x3e607080f90a1e 0x26a03fc1cd00fd))))))) (q (q (q (q (q (q (w 0x20c03f865707e2 0x1c12070c0e101f2 0xa604d8029005e 0x384014808300fd) (w 0x3ec0134029912e 0x121c17c871d0756 0x19dc16a82fb094e 0x48419540278cb2)) (q (w 0x15ec013866504c6 0x12843cc87f70832 0x118c3d78487007e 0xa42d580070412) (w 0x1d52013c029025a 0x17c03c8031027e 0x1a40128095021a 0x86c3a380f50b16))) (q (q (w 0x1c1048677090e 0x4641328014805f 0x95c30580890b76 0xbe4017808b0c8a) (w 0x16ac32c812d0942 0x9e01480270a26 0x53c017c21f0471 0xc600382090fee)) (q (w 0xe04132828906e9 0x18b4336837706f6 0xd201fc2f9060a 0x55c008869f00ea) (w 0x46003860b0072 0x162c07a803f0171 0x1a7c31980fc806b 0x11a426a815f0832)))) (q (q (q (w 0xc05d8011006a 0x12fc30582b90076 0x144c0038209090e 0x2e2001c6590062) (w 0x9c001401181ea 0x1ba001c0290b56 0xc33f86ad016e 0xe00384bf0052)) (q (w 0x16aa013c0290d31 0x16ac04b83ab0e8e 0x196400180270c82 0x9c42bd40318052) (w 0x182c10d80bd0c66 0xd5c03b80a4806b 0x25426a855508e6 0x82424280bd00d2))) (q (q (w 0x19dc16c858b0942 0x186c01886590b56 0x1e640148003004e 0x8f407640038412) (w 0x1c05a80cf0572 0x3c401b803a804f 0x186c10d80bd07c6 0x190417c8377004e)) (q (w 0x1964001867d06da 0x19c06c40318052 0x191421f876f005e 0x99c1d085bb07c2) (w 0x19943e083c1024a 0x136417c803b0846 0x190404484a10cee 0x186c05e821b06da))))) (q (q (q (q (w 0x136428f867d0062 0xbe01486590006 0x12743e080f7014d 0x144110403185f2) (w 0xde00381bb00aa 0x33c15c80db01bd 0x1f201cc007013a 0xd7c065403b840a)) (q (w 0x48c053804b0056 0x9c336862d04ee 0xdbc1bb83ab0702 0xae1b6864106ce) (w 0x33201fc82d07c5 0x14600382e300b2 0x144008c0110b15 0x186c10d803f0c66))) (q (q (w 0x156091854105f2 0x27401385bb0c89 0xac0918055002a 0xdb4320802f0d32) (w 0x19642d580030cfa 0x48c32040278052 0x1964001867d06da 0x20b4101402b8052)) (q (w 0x88c0898541014e 0x19fc015802f8746 0x19f41b68641004e 0xe01486590006) (w 0x9e02081110091 0x186a014c123005d 0x16f419d402b808e 0x96c069846901d6)))) (q (q (q (w 0x19cc00b402f85fe 0x3bc23084710a82 0x34c12d802f0466 0x1e1c2bd82ff02b2) (w 0x1a7a00bc0070a3a 0x5c009823d009e 0xb6c003851d0212 0xc28e87b10f4a)) (q (w 0x2c402640178ec2 0x740018761002e 0x4b200bc0070ec2 0x15ec00ec0d30606) (w 0x14743c387b105b6 0xe440018761002e 0xd0c1db40178006 0xe4400180170a36))) (q (q (w 0x77c45280038006 0xe405340038006 0x1c431801e802f 0x39414c8094803f) (w 0xd409e80590aaa 0x150402f81530c36 0x3d42c58021004a 0x16ac00182090de2)) (q (w 0x1b2010c0070cb2 0x1b4411c4025800e 0x4b405e821b004a 0x147c37880f50b16) (w 0xc33f80210cfa 0x16ac32c86770d32 0x98c06040218052 0x12741e08331079a)))))) (q (q (q (q (q (w 0x2040f2868d0cca 0xeb413b83770a86 0x18b43368003059e 0x40c24282d5097e) (w 0xbc4126824f0d96 0xc3422e845705da 0x182c1ab83ef0612 0x19dc0018641012e)) (q (w 0x16ac34c80210cb2 0x2f44178334804b 0xbb4178809f0942 0xd5c18484c3025a) (w 0x12a400180970c5a 0x190434c824303ea 0x9433e86590b56 0x9601086770cfe))) (q (q (w 0xe8c17680430d2d 0x1a6400183570612 0x942d58641012e 0x86c09640218042) (w 0x14431940258eb2 0x86c0918015007e 0x5617c8089017a 0xc1d940298c36)) (q (w 0xb5c00a858a805f 0x162a00ac61b005e 0x196400a80f50052 0x1d1a00ac0210b56) (w 0x8240124029812e 0x30c0a540258a26 0x14c06e801b01a2 0x103c32887730032)))) (q (q (q (w 0x65c08882e300b2 0x1f840044019800e 0x6409684a100f6 0x90c0f988230152) (w 0x3d42c580250cfa 0x8434c83570052 0x16ac00a86410cb2 0x11ec00787e8802b)) (q (w 0x52a007c5bd07c6 0x1c34f4019800e 0x8600387228037 0x1ce2012c0070ecd) (w 0x1c1194029800e 0xd60038184805f 0x4c201cc0070479 0x1c009403f800e))) (q (q (w 0x1e00385be8027 0x3cc0f9804f1151 0x7cc11c8641012e 0x424320809701e6) (w 0x1474015867d0006 0x16ac3b08159002a 0x3a020c12d0057 0x1e1c078857b057e)) (q (w 0xe4410d80bd003a 0xac02087610a3a 0x26c007c8a5002a 0x540028662802b) (w 0x20cc0d0401d801e 0x160c017820d0eb2 0x18343d0874701ea 0x146400281cd0b2e))))) (q (q (q (q (w 0x146400a8003083e 0x225a001c00f003a 0x74007800303b6 0x12dc05082f68007) (w 0x4ec0c7841108e2 0x1401f829b056a 0x7400184810a02 0xe00781df001e)) (q (w 0xef2007c0d10031 0x1ff43b040158166 0x9b4030800e803b 0x50c3ae886f0c5e) (w 0xb2007c2dd00ca 0xc326866506fe 0x9e416d88aa8057 0x221c0118322805b))) (q (q (w 0xb7c439857b00ba 0x147400a88aa8047 0x1c240458023002b 0x1d8428e802d0b56) (w 0x8c17280148047 0xac32c861b02ba 0x1e9200ac67f0ec2 0x8e024802710e6)) (q (w 0x21e2015c2df0f9d 0x21431780c900a2 0x19641aa8089004e 0x186c039857b0056) (w 0x1d8400a85070536 0xab200ac5ab0006 0x1c240ae40278126 0x19fc1bf80270b56)))) (q (q (q (w 0x16ac3b084430c5a 0x186c001864d07a2 0xc3b08201002a 0x8c0634027802a) (w 0x8e3b085ab0a3a 0x1e1c3d2805d0af5 0x1c2015c51d005a 0x3dc01588730716)) (q (w 0x4b401187610116 0xb407181368047 0x40cb8025006a 0x8c24f851d0006) (w 0x1d8400a80270cb2 0x193402d85aa8003 0xf42d540158006 0x1902011c0030c9a))) (q (q (w 0xa2000c001002a 0x84102806301ae 0x10840cb8759001e 0x19fc1bf88110022) (w 0x5632683a90436 0x18bc02883c30b15 0x126c05580850af6 0x1d8404480150536)) (q (w 0xc1d483550436 0x15ea012c5ab0096 0xa6c24d80ab0336 0x940458089002a) (w 0xd5410d87610b56 0x18ba00ac0030752 0x96042857b00a2 0x3a4031811f0031)))))))) (q (q (q (q (q (w 0x3c01280d30076 0x4421081970112 0x141c33f837f1022 0x1a6400e867d002a) (w 0x186c10d80a90ec2 0xd5432685ab0002 0x1022007c0030752 0x1522008c51d0f0e)) (q (w 0xb400888730166 0x3c32c87610a3a 0x430d821b0152 0x4445383bc801f) (w 0x8c32c851d057a 0x186c10d80a90ec2 0x3c1a986410002 0x1e0400340018006))) (q (q (w 0xb0c3bf40038a3a 0x229400040078daa 0x1600286128003 0x2007c09b0001) (w 0x73400783eb000a 0x24400640018002 0xfcc0578000800b 0xe44018400d8002)) (q (w 0x31439f400f82ee 0x2008c6170d06 0x15c323401587e6 0x18da00ec0010ca6) (w 0x8e000863900ae 0x187a00dc04f0035 0x72005c60f0016 0xdac04c800102aa)))) (q (q (q (w 0x1c4004401d8002 0x45c093801901aa 0x6624e82bf0782 0x193a012c00d003a) (w 0x9600680250ffa 0x196c013c4850119 0x15c013864e8053 0x401280230052)) (q (w 0x23a011c00d003a 0xcf4007402581ce 0x9e019861c801f 0x3e012800f0c9d) (w 0x3c01385110159 0x34000801d0046 0x41f98001000a 0x3e02282ac800b))) (q (q (w 0x4307801900ad 0x57400686130c22 0xe400d4019802a 0x184c05f851d0026) (w 0x1e5c0014013801a 0x183a001c51d08a6 0x540ae80190026 0x47401b80168027)) (q (w 0x844054800705d6 0x1a0c00784210b06 0xdfc408860d0ef6 0x110c3098611007a) (w 0xc7426c8005001a 0x42003c6090026 0x22007c14d01fe 0xb9416d82df00ba))))) (q (q (q (w 0x564045800301ee 0x1e9408b801e8007 0x8d41bb80210f0e 0x1474001800f02ca) (w 0xea43098615010e 0x140068443000e 0x574009831d0002 0x2a001c00107e6)) (q (w 0x41f9800102ba 0x80400640058006 0x21ac002831d0146 0x41f380150006) (w 0x1ac400083f30d66 0xe0358001802a 0xa002c0011121 0x1400081d307e6))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h110 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2539998 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u78 Z1536 78),(R u101 (R u85 Z2745 85) 101),Z4046⟩,⟨(R u65 Z437 65),(R u101 Z1894 101),(R u121 (R u114 Z2974 114) 121),Z4167⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2106 121),Z3295,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1215,Z2390,Z3900,Z1215⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1588 96),Z2806,Z4082⟩,⟨(R u78 Z498 78),(R u101 Z1941 101),(R u121 Z3041 121),(R u78 Z498 78)⟩,⟨Z980,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317,Z980⟩,⟨(R u121 Z1271 121),(R u79 Z2426 79),Z3931,(R u121 Z1271 121)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1677 1) 37),Z2858,Z4121⟩,⟨Z565,(R u101 Z1996 101),Z3178,Z565⟩,⟨(R u85 Z1064 85),Z2253,Z3598,(R u85 Z1064 85)⟩,⟨Z1393,(R u121 (R u114 Z2516 114) 121),Z3998,Z1393⟩⟩,⟨⟨Z332,(R u36 Z1774 36),(R u121 Z2931 121),Z4149⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z2052,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u85 Z1112 85),(R u101 Z2322 101),Z3747,(R u85 Z1112 85)⟩,⟨(R u92 Z1444 92),Z2646,Z4025,(R u92 Z1444 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 (R u78 Z1542 78) 96),Z2768,(R Z4051 u27 27)⟩,⟨Z455,Z1905,(R u121 Z2979 121),Z455⟩,⟨(R Z906 u50 50),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u96 Z3300 96),(R Z906 u50 50)⟩,⟨Z1220,Z2411,Z3914,Z1220⟩⟩,⟨⟨(R u65 Z71 65),(R u79 Z1595 79),Z2823,Z4093⟩,⟨Z512,(R u37 Z1961 37),(R u57 Z3106 57),Z512⟩,⟨Z985,Z2198,Z3322,Z985⟩,⟨Z1288,Z2435,Z3936,Z1288⟩⟩,⟨⟨(R u36 Z159 36),(R u101 (R u65 Z1703 65) 101),Z2895,Z4128⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z2000 101),Z3186,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1069 85),Z2261,Z3611,(R u85 Z1069 85)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R u114 Z2590 114) u116 116),Z4008,(R u96 (R u92 Z1425 92) 96)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1813 u100 100),(R u121 Z2935 121),Z4153⟩,⟨(R (R u79 Z771 79) u80 80),(R Z2062 u100 100),Z3246,(R (R u79 Z771 79) u80 80)⟩,⟨(R u85 Z1156 85),Z2335,Z3774,(R u85 Z1156 85)⟩,⟨(R u85 Z1475 85),(R u52 Z2656 52),Z4030,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1553,(R u114 Z2792 114),(R Z4056 u27 27)⟩,⟨Z469,(R u37 Z1910 37),(R u121 Z3026 121),Z469⟩,⟨(R u114 Z928 114),(R Z2164 u110 110),Z3304,(R u114 Z928 114)⟩,⟨Z1224,(R u79 Z2415 79),Z3921,Z1224⟩⟩,⟨⟨(R u65 Z117 65),(R u79 Z1599 79),Z2838,Z4099⟩,⟨Z548,(R u37 Z1972 37),(R u121 Z3132 121),Z548⟩,⟨(R u92 Z1020 92),Z2217,Z3412,(R u92 Z1020 92)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3981,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z179,(R u36 Z1727 36),Z2909,Z4132⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z2017 36),(R Z3207 u110 110),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1103 85),(R Z2271 u100 100),Z3663,(R u85 Z1103 85)⟩,⟨(R u92 Z1429 92),Z2594,Z4014,(R u92 Z1429 92)⟩⟩,⟨⟨(R Z401 u80 80),(R u36 Z1825 36),(R u121 Z2939 121),Z4158⟩,⟨(R (R u79 Z775 79) u80 80),(R u57 Z2070 57),Z3259,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1166 85),Z2346,Z3820,(R u85 Z1166 85)⟩,⟨Z1496,(R u52 (R u36 Z2666 36) 52),(R Z4034 u27 27),Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1583 96),(R u114 Z2796 114),(R Z4061 u27 27)⟩,⟨Z479,(R u101 Z1934 101),(R u121 Z3037 121),Z479⟩,⟨Z970,(R Z2168 u110 110),(R u96 Z3308 96),Z970⟩,⟨Z1231,Z2420,Z3926,Z1231⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R Z1656 u80 80) 96),Z2849,Z4115⟩,⟨(R u79 Z555 79),(R u101 Z1986 101),(R u121 Z3144 121),(R u79 Z555 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2221,Z3519,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1339,(R (R Z2485 u80 80) u110 110),(R Z3986 u27 27),Z1339⟩⟩,⟨⟨(R u78 Z288 78),(R Z1760 u100 100),(R u57 Z2925 57),Z4138⟩,⟨(R u78 Z703 78),Z2031,Z3211,(R u78 Z703 78)⟩,⟨(R u85 Z1108 85),(R u37 Z2278 37),Z3670,(R u85 Z1108 85)⟩,⟨(R u92 Z1435 92),(R Z2642 u116 116),Z4020,(R u92 Z1435 92)⟩⟩,⟨⟨Z406,(R u101 Z1889 101),(R u121 Z2943 121),Z4163⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2093 121),Z3263,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1170 85),Z2383,Z3825,(R u85 Z1170 85)⟩,⟨(R (R Z1521 u14 14) u32 32),(R u37 (R u21 Z2719 21) 37),Z4041,(R (R Z1521 u14 14) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1539 96),(R u101 (R u85 Z2746 85) 101),Z4047⟩,⟨(R u65 Z440 65),(R u101 Z1895 101),(R u121 Z2975 121),(R u65 Z440 65)⟩,⟨Z883,Z2112,(R u96 Z3297 96),Z883⟩,⟨(R u96 Z1216 96),Z2394,(R Z3902 u27 27),(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 (R u79 Z1589 79) 96),Z2811,Z4084⟩,⟨(R u78 Z503 78),(R Z1957 u110 110),Z3052,(R u78 Z503 78)⟩,⟨Z981,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318,Z981⟩,⟨(R u121 Z1274 121),(R u79 Z2427 79),Z3933,(R u121 Z1274 121)⟩⟩,⟨⟨(R u36 Z150 36),(R u37 (R u1 Z1678 1) 37),Z2859,Z4122⟩,⟨Z566,(R u101 Z1997 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z566⟩,⟨(R u85 Z1065 85),Z2255,Z3604,(R u85 Z1065 85)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R u114 Z2586 114),Z4000,(R u96 (R u92 Z1421 92) 96)⟩⟩,⟨⟨(R u79 Z334 79),Z1808,(R u121 Z2932 121),Z4150⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),Z2053,Z3239,(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨Z1128,(R Z2325 u110 110),Z3756,Z1128⟩,⟨Z1447,(R u52 Z2652 52),Z4027,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u78 Z1543 78),(R Z2776 u50 50),(R Z4052 u27 27)⟩,⟨Z459,(R u37 Z1906 37),(R u121 (R u114 Z2980 114) 121),Z459⟩,⟨(R u114 Z922 114),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3301,(R u114 Z922 114)⟩,⟨Z1221,(R u79 Z2412 79),Z3915,Z1221⟩⟩,⟨⟨Z88,(R u79 Z1596 79),Z2824,Z4096⟩,⟨Z516,(R u37 Z1969 37),(R u57 Z3111 57),Z516⟩,⟨Z988,Z2201,Z3325,Z988⟩,⟨Z1294,Z2439,Z3937,Z1294⟩⟩,⟨⟨(R u36 Z161 36),(R u101 (R u65 Z1704 65) 101),(R Z2906 u116 116),Z4129⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2009,Z3193,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2262,Z3612,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R (R u114 Z2591 114) u116 116),Z4010,(R u96 (R u92 Z1426 92) 96)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1814 u100 100),(R u121 Z2936 121),Z4155⟩,⟨(R (R u79 Z772 79) u80 80),(R Z2063 u100 100),Z3252,(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1157 85),Z2340,Z3810,(R u85 Z1157 85)⟩,⟨(R u85 Z1482 85),(R u52 (R u36 Z2657 36) 52),Z4031,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1574 u15 15) u27 27) u32 32),Z2793,(R Z4058 u27 27)⟩,⟨Z473,(R u37 Z1911 37),(R u121 Z3027 121),Z473⟩,⟨(R u114 Z929 114),(R Z2165 u110 110),(R u96 Z3305 96),(R u114 Z929 114)⟩,⟨(R u96 Z1225 96),Z2416,Z3922,(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u92 Z1637 92) 96),Z2839,Z4100⟩,⟨(R u79 Z550 79),(R u37 Z1974 37),(R u121 Z3137 121),(R u79 Z550 79)⟩,⟨(R u92 Z1029 92),Z2218,Z3491,(R u92 Z1029 92)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3982,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z191 u100 100),(R u114 Z1755 114),(R Z2910 u116 116),Z4134⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z2022 36),(R Z3208 u110 110),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1104 85),(R Z2273 u100 100),Z3665,(R u85 Z1104 85)⟩,⟨(R u96 (R u92 Z1431 92) 96),Z2636,Z4016,(R u96 (R u92 Z1431 92) 96)⟩⟩,⟨⟨(R Z403 u80 80),(R u52 (R u36 Z1828 36) 52),(R u121 Z2940 121),Z4159⟩,⟨(R u79 Z776 79),(R u57 Z2076 57),Z3260,(R u79 Z776 79)⟩,⟨(R u85 Z1167 85),(R Z2351 u14 14),Z3821,(R u85 Z1167 85)⟩,⟨Z1500,(R u52 (R u36 Z2667 36) 52),Z4036,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 (R u79 Z1585 79) 96),(R u114 Z2797 114),(R Z4062 u27 27)⟩,⟨(R Z481 u14 14),(R u101 Z1935 101),(R u121 Z3038 121),(R Z481 u14 14)⟩,⟨Z971,(R Z2169 u110 110),(R u96 Z3309 96),Z971⟩,⟨Z1235,(R u79 Z2421 79),Z3927,Z1235⟩⟩,⟨⟨(R u65 Z129 65),Z1659,Z2850,Z4117⟩,⟨(R u79 Z556 79),(R u101 Z1987 101),(R u121 Z3150 121),(R u79 Z556 79)⟩,⟨(R u85 Z1060 85),Z2222,Z3521,(R u85 Z1060 85)⟩,⟨(R u92 Z1369 92),(R Z2486 u80 80),Z3991,(R u92 Z1369 92)⟩⟩,⟨⟨(R u78 Z291 78),Z1765,(R u57 Z2927 57),Z4139⟩,⟨(R u78 Z705 78),Z2045,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u78 Z705 78)⟩,⟨(R u85 Z1109 85),(R u37 Z2287 37),Z3703,(R u85 Z1109 85)⟩,⟨(R u96 (R u92 Z1437 92) 96),(R Z2643 u116 116),Z4021,(R u96 (R u92 Z1437 92) 96)⟩⟩,⟨⟨(R u1 Z415 1),(R u101 Z1890 101),(R u121 Z2944 121),Z4164⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2096 121),Z3291,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1171 85),Z2385,Z3854,(R u85 Z1171 85)⟩,⟨(R (R Z1524 u14 14) u32 32),(R u37 (R u21 Z2720 21) 37),Z4043,(R (R Z1524 u14 14) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 (R u78 Z1540 78) 96),Z2753,Z4048⟩,⟨(R u65 Z443 65),(R u101 Z1898 101),(R u121 (R u114 Z2977 114) 121),(R u65 Z443 65)⟩,⟨Z894,Z2117,Z3298,Z894⟩,⟨(R u96 Z1217 96),Z2399,Z3907,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z69 65),(R u79 Z1591 79),Z2814,Z4086⟩,⟨(R u78 Z504 78),Z1958,(R Z3099 u116 116),(R u78 Z504 78)⟩,⟨Z982,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319,Z982⟩,⟨(R u121 Z1277 121),(R u79 Z2428 79),Z3934,(R u121 Z1277 121)⟩⟩,⟨⟨(R u36 Z156 36),(R u101 (R u65 Z1692 65) 101),Z2887,Z4123⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1998 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1066 85),Z2256,Z3606,(R u85 Z1066 85)⟩,⟨(R u92 Z1422 92),(R (R u114 Z2588 114) u116 116),Z4004,(R u92 Z1422 92)⟩⟩,⟨⟨(R u79 Z335 79),Z1809,(R u121 Z2933 121),Z4151⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z2057,Z3242,(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨Z1129,Z2330,Z3769,Z1129⟩,⟨(R u21 Z1449 21),(R u52 (R u36 Z2653 36) 52),Z4028,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u78 Z1545 78),(R u114 Z2790 114),(R Z4054 u27 27)⟩,⟨Z462,(R u37 Z1907 37),(R u121 (R u114 Z2981 114) 121),Z462⟩,⟨(R u114 Z924 114),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3302,(R u114 Z924 114)⟩,⟨(R u96 Z1222 96),Z2413,Z3916,(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z103 1),Z1597,Z2829,Z4097⟩,⟨Z521,(R u37 Z1970 37),(R u57 Z3117 57),Z521⟩,⟨Z989,Z2205,Z3327,Z989⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3938,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z172,Z1712,(R Z2907 u116 116),Z4130⟩,⟨(R u92 Z607 92),Z2011,(R Z3205 u110 110),(R u92 Z607 92)⟩,⟨(R u21 Z1083 21),Z2265,Z3613,(R u21 Z1083 21)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R u114 Z2592 114),Z4011,(R u96 (R u92 Z1427 92) 96)⟩⟩,⟨⟨Z382,(R u52 (R u36 Z1821 36) 52),(R u121 Z2937 121),Z4156⟩,⟨(R (R u79 Z773 79) u80 80),Z2064,Z3257,(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1158 85),Z2341,Z3816,(R u85 Z1158 85)⟩,⟨(R u85 Z1488 85),(R u52 (R u36 Z2664 36) 52),Z4032,(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1580 96),Z2794,(R Z4059 u27 27)⟩,⟨Z474,(R u37 Z1913 37),(R u121 Z3028 121),Z474⟩,⟨Z930,(R Z2166 u110 110),(R u96 Z3306 96),Z930⟩,⟨(R u96 Z1226 96),(R u79 Z2417 79),Z3923,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 (R u92 Z1645 92) 96),Z2840,Z4102⟩,⟨(R u79 Z551 79),(R Z1983 u167 167),(R u121 Z3138 121),(R u79 Z551 79)⟩,⟨(R Z1038 u116 116),Z2219,Z3495,(R Z1038 u116 116)⟩,⟨(R u92 Z1316 92),Z2478,Z3984,(R u92 Z1316 92)⟩⟩,⟨⟨(R u78 Z284 78),Z1756,(R Z2911 u116 116),Z4136⟩,⟨(R u78 Z654 78),(R u36 Z2028 36),(R Z3209 u110 110),(R u78 Z654 78)⟩,⟨(R u85 Z1106 85),(R Z2274 u100 100),Z3666,(R u85 Z1106 85)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2639,Z4017,(R u96 (R u92 Z1432 92) 96)⟩⟩,⟨⟨(R Z404 u80 80),(R u52 (R u36 Z1834 36) 52),(R u121 Z2941 121),Z4161⟩,⟨Z795,(R u57 Z2080 57),Z3261,Z795⟩,⟨(R u85 Z1168 85),(R Z2354 u14 14),Z3823,(R u85 Z1168 85)⟩,⟨Z1507,(R u37 (R u21 Z2710 21) 37),Z4037,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1586 96),(R u114 Z2798 114),(R Z4063 u27 27)⟩,⟨(R u78 Z492 78),(R u101 Z1937 101),(R u121 Z3039 121),(R u78 Z492 78)⟩,⟨Z972,Z2170,(R u96 Z3310 96),Z972⟩,⟨(R u57 Z1242 57),(R u79 Z2424 79),Z3929,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1666 1) 37),Z2851,Z4119⟩,⟨(R u79 Z557 79),(R u101 Z1988 101),Z3155,(R u79 Z557 79)⟩,⟨(R u85 Z1061 85),Z2250,Z3524,(R u85 Z1061 85)⟩,⟨(R u92 Z1372 92),(R (R Z2487 u80 80) u110 110),Z3992,(R u92 Z1372 92)⟩⟩,⟨⟨(R Z296 u69 69),(R u36 Z1770 36),(R u57 Z2928 57),Z4140⟩,⟨(R (R u78 Z718 78) u80 80),Z2047,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R u78 Z718 78) u80 80)⟩,⟨(R u85 Z1110 85),(R u101 Z2316 101),Z3742,(R u85 Z1110 85)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z2644 u116 116),Z4023,(R u96 (R u92 Z1438 92) 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 Z1891 101),(R u121 Z2945 121),Z4165⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2100 121),Z3292,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1180,Z2387,Z3866,Z1180⟩,⟨(R u96 Z1527 96),(R u101 (R u85 Z2736 85) 101),Z4044,(R u96 Z1527 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z1541 96),Z2767,Z4049⟩,⟨(R u65 Z449 65),(R u101 (R Z1904 u69 69) 101),(R u121 Z2978 121),(R u65 Z449 65)⟩,⟨Z897,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u96 Z3299 96),Z897⟩,⟨Z1218,Z2409,Z3908,Z1218⟩⟩,⟨⟨(R u65 Z70 65),Z1592,Z2815,Z4090⟩,⟨Z509,(R u37 Z1959 37),Z3105,Z509⟩,⟨Z983,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321,Z983⟩,⟨Z1282,Z2429,Z3935,Z1282⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1698 65) 101),Z2889,Z4126⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1999 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1068 85),Z2259,Z3608,(R u85 Z1068 85)⟩,⟨(R u92 Z1424 92),(R (R u114 Z2589 114) u116 116),Z4007,(R u92 Z1424 92)⟩⟩,⟨⟨(R u79 Z343 79),Z1811,(R u121 Z2934 121),Z4152⟩,⟨(R u79 Z763 79),(R Z2058 u100 100),Z3245,(R u79 Z763 79)⟩,⟨(R u21 Z1144 21),Z2332,Z3773,(R u21 Z1144 21)⟩,⟨(R u21 Z1458 21),(R u52 (R u36 Z2655 36) 52),Z4029,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u78 Z1546 78),(R u114 Z2791 114),(R Z4055 u27 27)⟩,⟨Z463,(R u37 Z1908 37),(R u121 Z2982 121),Z463⟩,⟨(R u114 Z925 114),Z2158,(R u96 Z3303 96),(R u114 Z925 114)⟩,⟨(R u96 Z1223 96),Z2414,Z3917,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z116 65),(R u79 Z1598 79),Z2837,Z4098⟩,⟨(R u79 Z545 79),(R u37 Z1971 37),(R u57 Z3118 57),(R u79 Z545 79)⟩,⟨(R u92 Z1017 92),Z2211,Z3328,(R u92 Z1017 92)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3939,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z173,(R u36 Z1723 36),(R Z2908 u116 116),Z4131⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z2016 36),Z3206,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1085 21),Z2268,Z3661,(R u21 Z1085 21)⟩,⟨(R u92 Z1428 92),(R (R u114 Z2593 114) u116 116),Z4012,(R u92 Z1428 92)⟩⟩,⟨⟨(R Z400 u80 80),(R u36 Z1822 36),(R u121 Z2938 121),Z4157⟩,⟨(R (R u79 Z774 79) u80 80),(R u57 Z2067 57),Z3258,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1159 85),Z2343,Z3817,(R u85 Z1159 85)⟩,⟨(R u85 Z1490 85),(R u52 Z2665 52),Z4033,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 (R u79 Z1582 79) 96),Z2795,(R Z4060 u27 27)⟩,⟨Z475,(R u101 Z1932 101),(R u121 Z3036 121),Z475⟩,⟨Z969,Z2167,Z3307,Z969⟩,⟨(R u96 Z1228 96),(R u79 Z2418 79),(R Z3924 u27 27),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u92 Z1650 92) 96),Z2841,Z4114⟩,⟨Z554,(R u101 Z1985 101),(R u121 Z3143 121),Z554⟩,⟨(R u21 Z1046 21),Z2220,Z3517,(R u21 Z1046 21)⟩,⟨(R u92 Z1328 92),(R (R Z2484 u80 80) u110 110),(R Z3985 u27 27),(R u92 Z1328 92)⟩⟩,⟨⟨(R u78 Z287 78),(R u114 Z1758 114),(R u57 Z2924 57),Z4137⟩,⟨(R u79 Z660 79),(R u36 Z2029 36),(R Z3210 u110 110),(R u79 Z660 79)⟩,⟨(R u85 Z1107 85),(R Z2275 u100 100),Z3668,(R u85 Z1107 85)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R Z2641 u116 116),(R Z4018 u27 27),(R u96 (R u92 Z1433 92) 96)⟩⟩,⟨⟨(R Z405 u80 80),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z4162⟩,⟨(R u21 (R u1 Z836 1) 21),Z2086,Z3262,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1169 85),Z2382,Z3824,(R u85 Z1169 85)⟩,⟨Z1518,(R u37 (R u21 Z2716 21) 37),Z4040,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 (R u79 Z1587 79) 96),Z2803,(R Z4064 u27 27)⟩,⟨Z495,(R u101 Z1938 101),(R u121 Z3040 121),Z495⟩,⟨Z979,Z2181,Z3311,Z979⟩,⟨(R u57 Z1245 57),Z2425,Z3930,(R u57 Z1245 57)⟩⟩,⟨⟨Z139,(R u37 (R u1 Z1672 1) 37),Z2856,Z4120⟩,⟨Z558,(R u101 Z1995 101),Z3158,Z558⟩,⟨(R u85 Z1062 85),Z2252,Z3525,(R u85 Z1062 85)⟩,⟨(R u92 Z1376 92),(R Z2511 u50 50),Z3996,(R u92 Z1376 92)⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1773 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4148⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z2051,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u85 Z1111 85),(R u101 Z2317 101),Z3746,(R u85 Z1111 85)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z2645 u116 116),Z4024,(R u96 (R u92 Z1439 92) 96)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1892 101),(R u121 Z2973 121),Z4166⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2102 121),(R u96 Z3294 96),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u96 Z1213 96),Z2388,Z3868,(R u96 Z1213 96)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R u101 (R u85 Z2742 85) 101),Z4045,(R u96 (R u78 Z1529 78) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
