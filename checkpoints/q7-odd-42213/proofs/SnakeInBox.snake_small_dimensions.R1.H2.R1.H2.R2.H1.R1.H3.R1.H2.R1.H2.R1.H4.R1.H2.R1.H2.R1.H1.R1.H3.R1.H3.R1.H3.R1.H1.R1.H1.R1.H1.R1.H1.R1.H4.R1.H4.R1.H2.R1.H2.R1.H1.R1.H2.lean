import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065222246416) (lf 57349) (lf 57349)) (lf 15906218149) (lf 6241755205) (lf 110016382146554406048989228)) (node (node (lf 11610988677) (lf 131953475846196) (lf 11610988677) (lf 11610988677)) (lf 33538661834789) (lf 14698602707) (lf 16712114405)) (node (node (lf 14429642899) (lf 136354743648356) (lf 14429642899) (lf 14429642899)) (lf 68723570860085) (lf 68725718605909) (lf 141304224751857)) (node (lf 99517413531813) (lf 1153027620231119024) (lf 13060772241828668530722) (lf 3309885))) (node (node (node (lf 1409392645) (lf 12214255651) (lf 1409392645) (lf 1409392645)) (lf 16040468655) (lf 6375989319) (lf 13503521126143666995278)) (node (node (lf 1771031555610981269512) (lf 116561118134336) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1499191) (lf 9003002018649834406036) (lf 16577781943)) (node (lf 155037179789339) (lf 139101174472885) (lf 15101305045) (lf 3326211)) (node (lf 100617059377319) (lf 14295801989) (lf 1892455) (lf 3293511))) (node (node (node (lf 2617319431) (lf 1925155) (lf 2617319431) (lf 2617319431)) (lf 11216124826914795126800) (lf 53331750412305) (lf 62129789829200)) (node (node (lf 10134659219) (lf 1925315) (lf 10134659219) (lf 10134659219)) (lf 9076653868811560468630) (lf 8191327264458147414166) (lf 68727732019261)) (node (lf 120958896734348) (lf 106115691405495) (lf 15101321435) (lf 3244315)) (node (lf 12416524453) (lf 127007486173319) (lf 1892581) (lf 3277149))) (node (node (node (lf 1122313) (lf 15436415078) (lf 1122313) (lf 1122313)) (lf 8855234388183685070992) (lf 123709085556881) (lf 2023669)) (node (node (lf 117110136283283) (lf 14362173526) (lf 117110136283283) (lf 117110136283283)) (lf 4228358203) (lf 6376104027) (lf 1153058960071049438)) (node (lf 53330676293649) (lf 35738356260913) (lf 53332690051105) (lf 3162411)) (node (lf 1925295) (lf 876635) (lf 909419) (lf 3211631)))) (node (node (node (node (lf 1106053) (lf 117657408552976) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 15906513101) (lf 139104396091597)) (node (node (lf 1171471) (lf 13087719478) (lf 1171471) (lf 1171471)) (lf 32988906012692) (lf 51132995625029) (lf 16980549845)) (node (node (lf 14429905047) (lf 131956831289446) (lf 14429905047) (lf 14429905047)) (lf 68723570810925) (lf 68725718556749) (lf 141304224555201)) (node (lf 125905424130181) (lf 1728707) (lf 59930162520101) (lf 3277119))) (node (node (node (lf 4630814725) (lf 1597475) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 6375989263) (lf 16175194319)) (node (node (lf 114908697043081) (lf 126456722931776) (lf 114908697043081) (lf 114908697043081)) (lf 34088551858214) (lf 1761367) (lf 2056315)) (node (lf 14698111123) (lf 12685058221) (lf 139103053717709) (lf 3227913)) (node (lf 127004935774343) (lf 1630279) (lf 60480052543558) (lf 3244363))) (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (lf 132504104607919) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 7748434236364146507923) (lf 117661971955796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288719529) (lf 9076798001593970114710) (lf 68727664902204)) (node (lf 12819062927) (lf 12953575607) (lf 15101321423) (lf 3326241)) (node (lf 483373) (lf 1630405) (lf 2040039) (lf 3244383))) (node (node (node (lf 92918464454791) (lf 16644374648) (lf 92918464454791) (lf 92918464454791)) (lf 3959857203) (lf 16174948497) (lf 2007219)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (lf 4228341811) (lf 8255168603) (lf 1153056760510791870)) (node (lf 319523) (lf 35738289143856) (lf 53332622934048) (lf 3309867)) (node (lf 1417261) (lf 1794253) (lf 1958123) (lf 3309935)))) (node (node (node (node (lf 1597575) (lf 15771762704) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 15906611405) (lf 130307497500845)) (node (node (lf 11745239183) (lf 125356540198966) (lf 11745239183) (lf 11745239183)) (lf 99517816152213) (lf 50583239802900) (lf 16443416757)) (node (node (lf 1543675913) (lf 16108052592) (lf 1543675913) (lf 1543675913)) (lf 106115557187765) (lf 123709890978005) (lf 3162371)) (node (lf 6641602578041397330052) (lf 55530505150469) (lf 59380406698020) (lf 3178821))) (node (node (node (lf 10000375941) (lf 14362001443) (lf 10000375941) (lf 10000375941)) (lf 35737416622097) (lf 14966972615) (lf 131407143362735)) (node (node (lf 936845489248256140) (lf 136352327729216) (lf 936845489248256140) (lf 936845489248256140)) (lf 105015777091735) (lf 52232641372183) (lf 2072827)) (node (lf 12684845197) (lf 9298023808194401697964) (lf 9298167940976811344076) (lf 3178765)) (node (lf 127005875298439) (lf 1468220762757849094) (lf 495452590436827174) (lf 3178833))) (node (node (node (lf 11208302727) (lf 12080971828) (lf 11208302727) (lf 11208302727)) (lf 106114751766673) (lf 16174948559) (lf 9445818464107209818288)) (node (node (lf 46732801122323) (lf 14227955796) (lf 46732801122323) (lf 46732801122323)) (lf 136902151184565) (lf 15101272279) (lf 9445872513900345131228)) (node (lf 104463940632718) (lf 12819325111) (lf 14967070935) (lf 3309861)) (node (lf 876603) (lf 1777861) (lf 2040037) (lf 3342687))) (node (node (node (lf 9731907717) (lf 13087703092) (lf 9731907717) (lf 9731907717)) (lf 92484965266054652776169490) (lf 6107603027) (lf 2056419)) (node (node (lf 5838659603) (lf 15772418144) (lf 5838659603) (lf 5838659603)) (lf 12685107379) (lf 14832853203) (lf 17249050849)) (node (lf 1368227) (lf 35738154827808) (lf 141302345474265) (lf 3326257)) (node (lf 4094009381) (lf 1925327) (lf 68727060930661) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 1376291) (lf 1089541) (lf 1089541)) (lf 4058562945784431820814) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 13892968591) (lf 131953610063926) (lf 13892968591) (lf 13892968591)) (lf 9002857885867424759956) (lf 121510330785941) (lf 2023655)) (node (node (lf 2147663880) (lf 16913358972) (lf 2147663880) (lf 2147663880)) (lf 139100906021045) (lf 14832853205) (lf 3252619)) (node (lf 56628540137479) (lf 14295867589) (lf 15906676933) (lf 3293509))) (node (node (node (lf 13221798021) (lf 15301640227) (lf 13221798021) (lf 13221798021)) (lf 62126769446957) (lf 16040714383) (lf 62129856946257)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 9076653869361651925158) (lf 51682885550102) (lf 2056379)) (node (lf 103364428988556) (lf 1432179870104240182) (lf 1576312652513886286) (lf 3326229)) (node (lf 101716705222823) (lf 13893165191) (lf 131407143526599) (lf 3277139))) (node (node (node (lf 11208417415) (lf 14228455508) (lf 11208417415) (lf 11208417415)) (lf 132504104607913) (lf 132505178595473) (lf 811091)) (node (node (lf 46732801122309) (lf 138552693194836) (lf 46732801122309) (lf 46732801122309)) (lf 1116994424628740264) (lf 16711885013) (lf 9335178535360133824700)) (node (lf 122058542596238) (lf 12819292335) (lf 1827031) (lf 3227943)) (node (lf 1532077) (lf 745549) (lf 2039977) (lf 3178861))) (node (node (node (lf 9731940485) (lf 125356405981236) (lf 9731940485) (lf 9731940485)) (lf 12550856883) (lf 12470404365078758055954) (lf 1859763)) (node (node (lf 47832446984211) (lf 126459138850916) (lf 47832446984211) (lf 47832446984211)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 17249018049)) (node (lf 55528894341157) (lf 869299194305118384) (lf 1153045214564942032) (lf 3309875)) (node (lf 12685025453) (lf 1679437) (lf 68727060930605) (lf 9663963152))))) (node (node (node (node (node (lf 155653) (lf 105562780467216) (lf 155653) (lf 155653)) (lf 15906349229) (lf 7315497029) (lf 110016824881924623630434348)) (node (node (lf 13758472325) (lf 136351522422836) (lf 13758472325) (lf 13758472325)) (lf 29140480991253) (lf 14430134419) (lf 16712114389)) (node (node (lf 118209782145171) (lf 138553766936676) (lf 118209782145171) (lf 118209782145171)) (lf 35738221977645) (lf 53332555767885) (lf 141304224751841)) (node (lf 125905692598437) (lf 1153027620096901296) (lf 8634112179769926238370) (lf 3326269))) (node (node (node (lf 4630618117) (lf 12215148598) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 7449731143) (lf 13503521126143666798638)) (node (node (lf 2951623176328392572936) (lf 117660629778496) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 34638307680295) (lf 9002984002601856041108) (lf 16577650871)) (node (lf 1269907) (lf 12953559213) (lf 139103322218701) (lf 3350935)) (node (lf 127005338443943) (lf 15369543813) (lf 61029808365607) (lf 3342663))) (node (node (node (lf 4764803079) (lf 1335403) (lf 4764803079) (lf 4764803079)) (lf 106114751783081) (lf 62128917192781) (lf 62129789829168)) (node (node (lf 10403094675) (lf 16107724912) (lf 10403094675) (lf 10403094675)) (lf 106115288719541) (lf 9076798002144061571222) (lf 68727731888189)) (node (lf 10403111055) (lf 12953575611) (lf 123710025162959) (lf 3277083)) (node (lf 12416589993) (lf 127008023044231) (lf 15504023721) (lf 3342685))) (node (node (node (lf 1140924423) (lf 1376363) (lf 1140924423) (lf 1140924423)) (lf 8855301943827497320592) (lf 132505178579089) (lf 2056437)) (node (node (lf 12147925125) (lf 15772336214) (lf 12147925125) (lf 12147925125)) (lf 4094124083) (lf 6241869907) (lf 1153058960071049406)) (node (lf 1297089473536073744) (lf 35738356260897) (lf 53332689952801) (lf 3195179)) (node (lf 1532067) (lf 1486246157188972620) (lf 876643) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 123154966773776) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 14027432077) (lf 139104396091565)) (node (node (lf 25839664226311) (lf 116560447045686) (lf 25839664226311) (lf 25839664226311)) (lf 29140413874196) (lf 46734814781461) (lf 16980549813)) (node (node (lf 118209782145159) (lf 136354877866086) (lf 118209782145159) (lf 118209782145159)) (lf 11658630518499585720364) (lf 12839366271999406669900) (lf 141303956119745)) (node (lf 99517413499013) (lf 1859779) (lf 55531981545509) (lf 3309887))) (node (node (node (lf 9463472261) (lf 1597603) (lf 9463472261) (lf 9463472261)) (lf 16040452239) (lf 14027448519) (lf 16175194287)) (node (node (lf 114910844559501) (lf 12885778496) (lf 114910844559501) (lf 114910844559501)) (lf 34088551858198) (lf 52232641470535) (lf 8389615707)) (node (lf 12550627475) (lf 139100905971885) (lf 14832804045) (lf 3260681)) (node (lf 100617059360903) (lf 56630687948871) (lf 60480052543526) (lf 3260747))) (node (node (node (lf 4764917767) (lf 16644333688) (lf 4764917767) (lf 4764917767)) (lf 132503030849681) (lf 12396644407632502292496) (lf 17248952559)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 136902151184567) (lf 123709622509781) (lf 68727664771132)) (node (lf 14966546575) (lf 12953575607) (lf 15101321423) (lf 3178789)) (node (lf 876589) (lf 14564335815) (lf 1892521) (lf 3277151))) (node (node (node (lf 9731907719) (lf 16912810108) (lf 9731907719) (lf 9731907719)) (lf 3557187603) (lf 132506252353681) (lf 2056439)) (node (node (lf 954862087049461892) (lf 125359358771296) (lf 954862087049461892) (lf 954862087049461892)) (lf 4228341787) (lf 6376087579) (lf 1126035162746568894)) (node (lf 417827) (lf 35738289143840) (lf 53332622835744) (lf 3326251)) (node (lf 3288703013) (lf 1925325) (lf 1925347) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 131951059927056) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 14832738445) (lf 139104127393965)) (node (node (lf 13892722831) (lf 126456051843126) (lf 13892722831) (lf 13892722831)) (lf 103915996881045) (lf 46734747664404) (lf 2040055)) (node (node (lf 2214780937) (lf 16643981419) (lf 2214780937) (lf 2214780937)) (lf 12953559227) (lf 139103322218715) (lf 3187075)) (node (lf 8412490009117514285188) (lf 55531042021381) (lf 55531914428452) (lf 3195205))) (node (node (node (lf 11074117765) (lf 14362632278) (lf 11074117765) (lf 11074117765)) (lf 62126769446959) (lf 16040714439) (lf 16040714415)) (node (node (lf 936845489248256136) (lf 138551351017536) (lf 936845489248256136) (lf 936845489248256136)) (lf 100617327796375) (lf 51682885648454) (lf 16980599003)) (node (lf 14832328845) (lf 1564735) (lf 1826911) (lf 3244301)) (node (lf 6715398561535624495238) (lf 1468229558850871302) (lf 16577847527) (lf 3211601))) (node (node (node (lf 13355786375) (lf 12215189558) (lf 13355786375) (lf 13355786375)) (lf 132504104607917) (lf 14027448465) (lf 1007715)) (node (node (lf 3556941829) (lf 15772319828) (lf 3556941829) (lf 3556941829)) (lf 136901614280873) (lf 16711885015) (lf 9445872513900345131196)) (node (lf 122056126677134) (lf 12819325111) (lf 1827035) (lf 3326245)) (node (lf 10994736881380318609442) (lf 1777873) (lf 1876137) (lf 3162467))) (node (node (node (lf 11342520453) (lf 116560312827956) (lf 11342520453) (lf 11342520453)) (lf 12282405043) (lf 5704933395) (lf 2056403)) (node (node (lf 3691175943) (lf 131956428636256) (lf 3691175943) (lf 3691175943)) (lf 12685107355) (lf 16846135515) (lf 17249050817)) (node (lf 1466531) (lf 106115691421873) (lf 9445746397716005191888) (lf 3162419)) (node (lf 7315234853) (lf 1794243) (lf 62129722662989) (lf 3277179)))) (node (node (node (node (lf 1409359877) (lf 1376419) (lf 1409359877) (lf 1409359877)) (lf 11879702695) (lf 5436465223) (lf 1957999)) (node (node (lf 927837190414786694) (lf 136351656640566) (lf 927837190414786694) (lf 927837190414786694)) (lf 9002839869819446395028) (lf 121510330671253) (lf 2023639)) (node (node (lf 2147647496) (lf 136355548954736) (lf 2147647496) (lf 2147647496)) (lf 16980091067) (lf 16980353243) (lf 3260675)) (node (lf 10846928735012479320070) (lf 15369609413) (lf 15369543845) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 15302156388) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695672337) (lf 8781650092566125265038) (lf 62129856946225)) (node (node (lf 3422724115) (lf 15302418532) (lf 3422724115) (lf 3422724115)) (lf 9076653869361651925142) (lf 122610110881991) (lf 16846119099)) (node (lf 120956615032972) (lf 1432179870104240174) (lf 1576312102422495310) (lf 3277079)) (node (lf 11879653543) (lf 15503909063) (lf 131407143297191) (lf 3342675))) (node (node (node (lf 13355901063) (lf 14362673238) (lf 13355901063) (lf 13355901063)) (lf 132503030800529) (lf 15101206733) (lf 811059)) (node (node (lf 10182981059645083369476) (lf 123159664394326) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1116998273120780456) (lf 16711950553) (lf 9445872510601273245884)) (node (lf 4362346513) (lf 1564855) (lf 1827023) (lf 3260711)) (node (lf 1925293) (lf 876621) (lf 1117024664420122792) (lf 3244397))) (node (node (node (lf 95117487743109) (lf 126455917625396) (lf 95117487743109) (lf 95117487743109)) (lf 12282388627) (lf 14430150867) (lf 1728691)) (node (node (lf 47832446984199) (lf 15301697636) (lf 47832446984199) (lf 47832446984199)) (lf 1548349) (lf 1810525) (lf 17248952545)) (node (lf 55528894275589) (lf 9445602264933595545776) (lf 1153045214564909264) (lf 3178813)) (node (lf 15906250925) (lf 5436448837) (lf 68726792429645) (lf 10939924496))))) (node (node (node (node (node (lf 155655) (lf 13087408144) (lf 155655) (lf 155655)) (lf 15906218125) (lf 7315628109) (lf 110016824868412175078228012)) (node (node (lf 13758734477) (lf 138550545711156) (lf 13758734477) (lf 13758734477)) (lf 33538661720085) (lf 14698569875) (lf 16712114357)) (node (node (lf 12282159239) (lf 15435915366) (lf 12282159239) (lf 12282159239)) (lf 68723839311925) (lf 68725987057749) (lf 141304224751809)) (node (lf 99517145063557) (lf 1614019) (lf 1876069) (lf 3211583))) (node (node (node (lf 2483200005) (lf 12885426211) (lf 2483200005) (lf 2483200005)) (lf 11745419407) (lf 5302181903) (lf 13503516619794991923246)) (node (node (lf 2951695233922430500872) (lf 123158187999296) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 30239992635415) (lf 9003002017000365523092) (lf 2039929)) (node (lf 1532059) (lf 139101174472877) (lf 15101305037) (lf 3178761)) (node (lf 100616656707719) (lf 117111747289221) (lf 56631493189671) (lf 3162443))) (node (node (node (lf 2617368583) (lf 1925283) (lf 2617368583) (lf 2617368583)) (lf 97318524493969) (lf 53331750395921) (lf 62129789599792)) (node (node (lf 10403111059) (lf 16644595832) (lf 10403111059) (lf 10403111059)) (lf 101717107974313) (lf 9076770979996205891734) (lf 68726792364093)) (node (lf 12819062935) (lf 12953575611) (lf 15101321431) (lf 3293467)) (node (lf 6789194545579406164104) (lf 8486466157489704943750) (lf 1974503) (lf 3162463))) (node (node (node (lf 1140924421) (lf 1925288) (lf 1140924421) (lf 1140924421)) (lf 1466419) (lf 16175079633) (lf 2007267)) (node (node (lf 14295408773) (lf 131955757547606) (lf 14295408773) (lf 14295408773)) (lf 4094124059) (lf 8255152219) (lf 1153058960070918334)) (node (lf 1335331) (lf 35738356162593) (lf 53332555735073) (lf 3244331)) (node (lf 1925307) (lf 1695949) (lf 1007723) (lf 3260783)))) (node (node (node (node (lf 1597573) (lf 125353990062096) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 14832738501) (lf 139104127590605)) (node (node (lf 9731956871) (lf 117659958689846) (lf 9731956871) (lf 9731956871)) (lf 32988905898004) (lf 51132995510293) (lf 16443547861)) (node (node (lf 963870385950048390) (lf 138553901154406) (lf 963870385950048390) (lf 963870385950048390)) (lf 11658900736126696767532) (lf 12839492374438441861196) (lf 141303419248833)) (node (lf 125906229502117) (lf 1613893) (lf 59930162274341) (lf 3326271))) (node (node (node (lf 10000343173) (lf 14227767331) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715618958) (lf 14966989007) (lf 16040911055)) (node (node (lf 792713258540826760) (lf 15772155968) (lf 792713258540826760) (lf 792713258540826760)) (lf 30239925518358) (lf 52232641470487) (lf 8389615675)) (node (lf 10403094669) (lf 16980091061) (lf 16980353237) (lf 3293449)) (node (lf 127005875364007) (lf 56630151012359) (lf 56631426072614) (lf 3293515))) (node (node (node (lf 4765048839) (lf 16912449571) (lf 4765048839) (lf 4765048839)) (lf 106114751766697) (lf 12396716465226540220432) (lf 17248952529)) (node (node (lf 3556941843) (lf 125358553464916) (lf 3556941843) (lf 3556941843)) (lf 136901614297257) (lf 14564384981) (lf 563017030879117372)) (node (lf 14966513807) (lf 12953575599) (lf 1843423) (lf 3195173)) (node (lf 483375) (lf 1777863) (lf 1974501) (lf 3293535))) (node (node (node (lf 11342520455) (lf 100067638165556) (lf 11342520455) (lf 11342520455)) (lf 3959873587) (lf 1728595) (lf 2023635)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 8254906427) (lf 4501428942933745877018) (lf 17249050873)) (node (lf 811043) (lf 292768064666468384) (lf 53332488618016) (lf 3178801)) (node (lf 4094042157) (lf 1695939) (lf 2056427) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 136349106503696) (lf 1597587) (lf 1597587)) (lf 4228243471) (lf 15906480269) (lf 9298240007368016167084)) (node (node (lf 11745222791) (lf 12214689846) (lf 11745222791) (lf 11745222791)) (lf 6936804533563976614036) (lf 50583239688212) (lf 16712130775)) (node (node (lf 2147663892) (lf 16644923512) (lf 2147663892) (lf 2147663892)) (lf 139101174472891) (lf 15101305051) (lf 3195139)) (node (lf 1368103) (lf 1459212463857246212) (lf 59380406452260) (lf 3227973))) (node (node (node (lf 11074183301) (lf 15033172003) (lf 11074183301) (lf 11074183301)) (lf 62125695688721) (lf 13893165199) (lf 8855513644349823500462)) (node (node (lf 936845489248239752) (lf 14228676692) (lf 936845489248239752) (lf 936845489248239752)) (lf 105015642742935) (lf 51682885648406) (lf 16980598971)) (node (lf 12684796045) (lf 35738356244535) (lf 53332690034775) (lf 3178773)) (node (lf 8486285992611741450374) (lf 14430101703) (lf 16040911047) (lf 3293521))) (node (node (node (lf 11208351879) (lf 12886278208) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 132506252353743) (lf 1007699)) (node (node (lf 5704425477) (lf 131955623329876) (lf 5704425477) (lf 5704425477)) (lf 864792845495992488) (lf 15101272277) (lf 9445872513900345000124)) (node (lf 122058542629014) (lf 1564859) (lf 14967038159) (lf 3162407)) (node (lf 1433773) (lf 972891882010476680) (lf 2040049) (lf 3309923))) (node (node (node (lf 11342585993) (lf 117659824472116) (lf 11342585993) (lf 11342585993)) (lf 12550840499) (lf 6107619411) (lf 2056371)) (node (node (lf 5838659591) (lf 136354475212896) (lf 5838659591) (lf 5838659591)) (lf 16845873339) (lf 14832853147) (lf 17249018097)) (node (lf 1859747) (lf 141300197728433) (lf 1013431976714764496) (lf 3227955)) (node (lf 7315365933) (lf 1925339) (lf 62129722662957) (lf 3309947)))) (node (node (node (node (lf 2483101701) (lf 12080021539) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 6376005711) (lf 62129856897103)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 9002857884217955877012) (lf 9003002018649834406084) (lf 2023607)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 123709890928845) (lf 3293443)) (node (lf 10847144907794593103878) (lf 13758931077) (lf 130307497435301) (lf 3211591))) (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 62126769446929) (lf 1712209) (lf 62129856716849)) (node (node (lf 5570207763) (lf 15436636262) (lf 5570207763) (lf 5570207763)) (lf 9076626847213796245654) (lf 135804250415303) (lf 2072701)) (node (lf 120958896783508) (lf 1432179870104207406) (lf 123710025195735) (lf 3293463)) (node (lf 12416524455) (lf 14430036103) (lf 9076870067985174806694) (lf 3178845))) (node (node (node (lf 13356032135) (lf 15033761888) (lf 13356032135) (lf 13356032135)) (lf 132504104607889) (lf 16174948557) (lf 679987)) (node (node (lf 12147925139) (lf 125358687682646) (lf 12147925139) (lf 12147925139)) (lf 1116998273120764072) (lf 1117015867454570708) (lf 17248936159)) (node (lf 6509830161) (lf 1564847) (lf 1843297) (lf 3309863)) (node (lf 1433763) (lf 745551) (lf 1925227) (lf 3309933))) (node (node (node (lf 11611021453) (lf 12080472116) (lf 11611021453) (lf 11611021453)) (lf 12550824083) (lf 14698586323) (lf 9224480056518695862450)) (node (node (lf 10256777044238822162438) (lf 15772450916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 35738222026805) (lf 53332555817045) (lf 17248952513)) (node (lf 10773132750418740527108) (lf 1153027620231151800) (lf 1153045214430691536) (lf 3195197)) (node (lf 12684992677) (lf 6241787981) (lf 68726792429613) (lf 11275468816))))) (node (node (node (node (node (lf 1161947396767268868) (lf 116557896908816) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 8707709976289488437388) (lf 14832771277) (lf 139104396091621)) (node (node (lf 918828891648401540) (lf 105565330604086) (lf 918828891648401540) (lf 918828891648401540)) (lf 32988906012708) (lf 1744981) (lf 16980549861)) (node (node (lf 14429642887) (lf 15772467302) (lf 14429642887) (lf 14429642887)) (lf 68723839311917) (lf 68725987057741) (lf 141304224686305)) (node (lf 125906229469349) (lf 1630403) (lf 59930162520133) (lf 3244351))) (node (node (node (lf 4630683653) (lf 12886237248) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 7449862223) (lf 16175194343)) (node (node (lf 97316511015053) (lf 125357211287616) (lf 97316511015053) (lf 97316511015053)) (lf 34638307581975) (lf 9003002018649834291348) (lf 9445854497302812229816)) (node (lf 1794203) (lf 16980123837) (lf 16980386013) (lf 3211529)) (node (lf 127005875314855) (lf 125907840311429) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 4764852231) (lf 16107044899) (lf 4764852231) (lf 4764852231)) (lf 106114751783057) (lf 62127843418129) (lf 62129655382064)) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (lf 136901614297269) (lf 9076798002144061472918) (lf 68727664902236)) (node (lf 14966546583) (lf 106115691372719) (lf 15101321431) (lf 3326235)) (node (lf 385069) (lf 14564253893) (lf 16175128745) (lf 3211615))) (node (node (node (lf 1188959098322862084) (lf 16107503728) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3691421747) (lf 15101206673) (lf 2007251)) (node (node (lf 14295670933) (lf 136353804124246) (lf 14295670933) (lf 14295670933)) (lf 8254890043) (lf 6376087635) (lf 1153058959534047422)) (node (lf 303139) (lf 35738221944865) (lf 53332622934096) (lf 3260715)) (node (lf 1053944579064430754) (lf 1679555) (lf 1941739) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 126453501706256) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 15906480325) (lf 139104127590573)) (node (node (lf 113809185431687) (lf 123157516910646) (lf 113809185431687) (lf 113809185431687)) (lf 101716973740181) (lf 50583239802948) (lf 16443547829)) (node (node (lf 2214780949) (lf 16107044971) (lf 2214780949) (lf 2214780949)) (lf 11658900734477227950124) (lf 12839492372788973043788) (lf 9482761497348356702400)) (node (lf 125906229436549) (lf 55531042086981) (lf 59380406698052) (lf 3350935))) (node (node (node (lf 11074084997) (lf 14228414548) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 16040730831) (lf 16040911023)) (node (node (lf 936828446616682632) (lf 131954281152576) (lf 936828446616682632) (lf 936828446616682632)) (lf 34088551759894) (lf 47834326425623) (lf 13946297033705294348346)) (node (lf 14832328853) (lf 16980091053) (lf 16980353229) (lf 3326217)) (node (lf 127005338427527) (lf 56630687883271) (lf 60480052314150) (lf 3342667))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (lf 97318390276241) (lf 15101206735) (lf 17248952497)) (node (node (lf 5704425491) (lf 126458065109076) (lf 5704425491) (lf 5704425491)) (lf 106115288703145) (lf 136903762043093) (lf 68726725247036)) (node (lf 14966841495) (lf 1581247) (lf 14967070935) (lf 3227941)) (node (lf 876591) (lf 1630345) (lf 16175112361) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 105565196386356) (lf 92918464454789) (lf 92918464454789)) (lf 3691405331) (lf 5839167571) (lf 2023603)) (node (node (lf 3691175955) (lf 15033262176) (lf 3691175955) (lf 3691175955)) (lf 12819341499) (lf 14967087323) (lf 17249050865)) (node (lf 1351843) (lf 35738289045536) (lf 123709890961617) (lf 3211569)) (node (lf 7315267629) (lf 1794255) (lf 1941613) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 138548129792016) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 8707854109071898083468) (lf 8855504637150434525356)) (node (node (lf 13892706439) (lf 15772074038) (lf 13892706439) (lf 13892706439)) (lf 9002857885867424759972) (lf 121510330785989) (lf 16712130743)) (node (node (lf 1476558856) (lf 16912449643) (lf 1476558856) (lf 1476558856)) (lf 12685107381) (lf 139103053766869) (lf 3227907)) (node (lf 56628540203047) (lf 1459221259950268420) (lf 130307497681061) (lf 3260741))) (node (node (node (lf 13221666949) (lf 15033720928) (lf 13221666949) (lf 13221666949)) (lf 35737416605713) (lf 16040845519) (lf 1974385)) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (lf 7010591510958326464662) (lf 47834259308566) (lf 2056411)) (node (lf 14832607373) (lf 35738356211759) (lf 53332690001999) (lf 3277077)) (node (lf 11342766245) (lf 15503843527) (lf 16040911015) (lf 3342673))) (node (node (node (lf 13355835527) (lf 1597608) (lf 13355835527) (lf 13355835527)) (lf 106114751733905) (lf 123709085573265) (lf 1007667)) (node (node (lf 5704687637) (lf 136353669906516) (lf 5704687637) (lf 5704687637)) (lf 1116998273120780468) (lf 136904298930389) (lf 9445872513899808129212)) (node (lf 122058542629006) (lf 12819292335) (lf 14967038159) (lf 3211559)) (node (lf 1417379) (lf 647245) (lf 1974441) (lf 3342691))) (node (node (node (lf 1207006484530044932) (lf 123157382692916) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12148170899) (lf 5839151123) (lf 1859795)) (node (node (lf 5838921751) (lf 138553498501216) (lf 5838921751) (lf 5838921751)) (lf 12819325083) (lf 14967070875) (lf 17249018081)) (node (lf 1351717) (lf 141300197695665) (lf 1153045214564942040) (lf 3277107)) (node (lf 11879686309) (lf 1053962173398220994) (lf 68727060930637) (lf 3342715)))) (node (node (node (node (lf 4630585349) (lf 12080930868) (lf 4630585349) (lf 4630585349)) (lf 11879702671) (lf 7449747535) (lf 62129856897071)) (node (node (lf 44533509398537) (lf 13087801408) (lf 44533509398537) (lf 44533509398537)) (lf 9002857885867424645268) (lf 8117540287063797563540) (lf 16577781975)) (node (node (lf 155035032051730) (lf 138555109113976) (lf 155035032051730) (lf 155035032051730)) (lf 12953559221) (lf 139103322218709) (lf 3318163)) (node (lf 10847144912192639614982) (lf 15369674949) (lf 9003074083391570215076) (lf 3227975))) (node (node (node (lf 1543577607) (lf 15436374118) (lf 1543577607) (lf 1543577607)) (lf 11215908654132681342992) (lf 62128917192783) (lf 62129722499121)) (node (node (lf 3025491222364862709779) (lf 1597547) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 9076653869361651826838) (lf 9076798002144061571270) (lf 68727732019293)) (node (lf 120958896783500) (lf 1432179320012849198) (lf 15101321435) (lf 3326231)) (node (lf 11879653541) (lf 118211393151111) (lf 16175128805) (lf 3244381))) (node (node (node (lf 7305658333200028598407) (lf 15302197348) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8855301943827497320616) (lf 14027432081) (lf 67076786634802)) (node (node (lf 14295408787) (lf 126458199326806) (lf 14295408787) (lf 14295408787)) (lf 1531963) (lf 1794139) (lf 17248805055)) (node (lf 6510092321) (lf 1581121) (lf 53332690051153) (lf 3326247)) (node (lf 1532079) (lf 876623) (lf 893035) (lf 3342701))) (node (node (node (lf 13758505101) (lf 15772057652) (lf 13758505101) (lf 13758505101)) (lf 1482805) (lf 14295916691) (lf 16980582645)) (node (node (lf 12282159251) (lf 131956697071716) (lf 12282159251) (lf 12282159251)) (lf 68723839311931) (lf 68725987057755) (lf 17248821441)) (node (lf 10773348923200854310916) (lf 1153027620231151792) (lf 6913040483) (lf 3277117)) (node (lf 11611185293) (lf 7315529805) (lf 68726792233005) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ca357c5e50d5d 0xafa490c3ab0a6e 0xa7a15bc2b70cde 0xca414ac2950cd2) (w 0xaea15fc0e30316 0x61414a492384e6 0x11bc25a492581c6 0x1b1c32a848e924f)) (q (w 0xd141a681e69253 0x1b6c33186d6868b 0x1b6e06b82888daf 0x155425f492b84ce) (w 0x452497c69b125b 0x89c160493181ae 0xcbc0f383590dc6 0x5fa499c6d70636))) (q (q (w 0x1c38887130e96 0x24de115809a926b 0x1b8249cc0f70229 0xaaa49dc66d0ce6) (w 0x197425a493d8cae 0x129c333849e927f 0x129e33984a0893f 0xaaa4a0c6890da2)) (q (w 0x1ac4368494384ce 0x12424a3c689128b 0x1a6c261494988de 0x130433684c69297) (w 0x25362a183b50983 0x3a44a7c3a10945 0x1d6e3f3875a92a3 0x12cc4a9c6590b51)))) (q (q (q (w 0x19fc376894492ab 0x1a14345891e928b 0x25662bf85a892af 0x256e35886f30da9) (w 0x257637c86ed1165 0x1b524afc7f10f4d 0x1a2c4ad49618d62 0x1bfc2bb49638642)) (q (w 0x176444149658a9a 0x1b524b4c85112cf 0x25ae37886b10656 0x12ca4b6c34f0dc9) (w 0x1bcc458496f8cb2 0xada4aec95d123e 0x176444d497186b6 0xd6c15d497390a6))) (q (q (w 0x174c45349758d3a 0x1a8c15d497790aa 0x25ee4ba888692f3 0x1a9a4bec2670515) (w 0xe6424e497f8cfe 0x260e23784929303 0x25d24c2c6b10da5 0xef4263498784e6)) (q (w 0x79a263c69b0ab2 0x5bc0c0818711fa 0x262e1de84c09313 0x262a4c6c5d911e9) (w 0x6a402f498f8a8a 0x264637889608353 0x79a4c9c66f0531 0xe6424f4995849a))))) (q (q (q (q (w 0x266612c8382932f 0xdba4cdc4150db1 0x181c36b499d8666 0x1c7e38f873c933f) (w 0x1cf633f868911ad 0x2686345868910e5 0xf8c3b487cf0f59 0x18ac0f349a383a6)) (q (w 0x69415e49a58bd2 0x26a613b8298934f 0x5a4d5c25906f5 0x60414a49ad877a) (w 0x26c634486d4935f 0xe024d9c3210da9 0x1c8c3b549b5869e 0x11ec250476b83a6))) (q (q (w 0x26e634e82ba936f 0x26ee1a481a5056d 0xdea4dec34f02b1 0x26fe1908181068a) (w 0x1b524e0c1a500bd 0x79a4e1c32d0d16 0x1a2425049c58d6a 0x1c8c39f49c78a5a)) (q (w 0x27260fb81e68e7f 0x231642588c5002d 0x1b5a4e5c01d12f9 0x3224e6c52f0c12) (w 0x37c13d89cf8246 0x274e196829893a3 0x79a4eac1a1056d 0x17bc323435386a6)))) (q (q (q (w 0x276633d84a493af 0x61c1cf89db853a 0xd2415d49dd8d22 0x26b61c389ac93bf) (w 0x2786336867b0579 0x124a4f1c69d0579 0x1da40e949e58cba 0x279e34986a68ed3)) (q (w 0x15da4f4c54d0af5 0x149c4e149eb89ea 0x24cc33486d093db 0x27be2f886469267) (w 0x4a6242812909f1 0x26f24f8c2590701 0x1a8c15e49bd8a9a 0x27ce0b881731046))) (q (q (w 0x274e139868b13a5 0x19f24fac5f10d9d 0x14ac4cb49f789e6 0x27ee35886e093f3) (w 0x1d944fec7ed0e2d 0xcac0f349ff800e 0x280e27d84a49403 0x1ea218cc3191401)) (q (w 0x27f61f1800713fa 0x1baa500c5070acd 0x99c1434a058cea 0x28263f687a8940f) (w 0x13e2505c6530b21 0x79a506c1270a36 0x196c1544a0f84ea 0x284e13382a89423)))))) (q (q (q (q (q (w 0xc6e18d832f03cd 0x163a390c7230e41 0x79a391c48f0cb2 0xa6c14c835103fa) (w 0x26a250ac2731246 0x3744e949a981ba 0x286613c81e6942f 0x19f250dc0e313a5)) (q (w 0x57c2b44a1d8d66 0x22442f88898943f 0x288e1ad86e29443 0xdc2512c6b903cd) (w 0x136442c4a27860a 0x28ae2fc86c89453 0xe0c1c083230689 0x28be224856a945b))) (q (q (w 0x1c5e38c8717000d 0x1c66145865d0921 0x1b2a518c12502a9 0xc143654a3385f6) (w 0x28de0768114946b 0xdba51cc4030d8d 0x286415d4a3b845e 0xa5a51ec171035a)) (q (w 0x17c44334a3f84e6 0x290e092813e9483 0xde2522c0d712f9 0x27fc0e94a4784ae) (w 0x29260c68a3e93ff 0x35c525c6570511 0x28d651a8305149b 0x74a527c85510a2)))) (q (q (q (w 0x195436347658eca 0x194c2c74a518922 0x1ea63d483e294a7 0x79a52ac31103cd) (w 0x1b2a18bc329062e 0x13e252bc48f0caa 0x1adc2a98a59824e 0x7f60fe829894b7)) (q (w 0xbe252ec0d70515 0x29860f38a5f824a 0x1a531c2c71245 0x552388c7130e22) (w 0xbec1bc4a658246 0x29a61a586e294cf 0x2972512c5ed1449 0x2152535c16702d6))) (q (q (w 0x1c940334a6d834e 0x9e417c47138e26 0x3b4065811494df 0xf8c38987a494e3) (w 0x29ce35886e28e27 0xab253ac2670559 0x1b1a53bc4b70cba 0xd6c3754a798be2)) (q (w 0x29f6069811a94f7 0x1b2a53fc1230279 0x19f2540c2890cae 0x273a541c47f04f6) (w 0x11fc4e849cf81be 0x2a161aa86ea93a3 0x4f2536ca6d110d 0x32c2484a87824e))))) (q (q (q (q (w 0x2a2e23d84c29513 0x2a362fc83090d91 0x14ec1f1895f0f8d 0xbce179833092bf) (w 0x26a542c6b91509 0xc7452a409b844a 0x2a3e2a3857494ab 0x12da548c65b0b21)) (q (w 0x91c52a495392a6 0xd12549c38106fa 0x2a561be838304a2 0xa5a54bc6790b3d) (w 0x7ec369867503ee 0x2a6e04c81569533 0x1a9a54ec0910165 0x50254fc68309ae))) (q (q (w 0x18bc0f34aa180fa 0x8840fc82609547 0x12fa552c38106fa 0x1312553c4810a7a) (w 0x2aa635181030906 0x2952555c5b70ca1 0xa62556c3211232 0xc8c0f34aaf8196)) (q (w 0x189c4404ab18626 0x2ad62a686e49567 0x1e4a55bc57f0b55 0x3b44bd47938fe2) (w 0x16c02e82bc92f7 0x2aee0bb82949573 0x6d255ec6590b59 0x19ec4f082bb0446)))) (q (q (q (w 0x2b061248380957f 0xe041c183471561 0x2b1622d857c9587 0xa4c2cf4ac78a46) (w 0xe0c12983449593 0x151c2bd4acb86fa 0x2b3e2f886c8959b 0xd14568c21b0701)) (q (w 0x8b2569c31d14aa 0xd141238ad58122 0x2a5418e8a5515a6 0x2af655e84b695a7) (w 0x1b5256bc3a90b59 0xd040f34ad98a4e 0x1a741a582b895b7 0x2a2e2658a8a95bb))) (q (q (w 0x88c15a80590365 0x2b7e30386d28367 0x9d44e4c21d1391 0xa7e1c18299053e) (w 0x2b8633286790535 0x1a571c4090af9 0x151426047218e42 0xd1c56882b895cb)) (q (w 0x2b9e048815895a3 0xd4a574c08d0165 0x1194555435386b2 0x1a3c0c7829a9557) (w 0x2bb611382b895d7 0x1a7435883590dc6 0x248c11182bc95df 0x7f414d4af184e6))))))) (q (q (q (q (q (q (w 0x2bce2a2894a83fb 0x1baa55dc2fb1575 0x2bde1998af58c36 0x285257cc57f0b59) (w 0x1a744914a1595e2 0x24c21d4af18696 0x9cc577831895f7 0x2bfe02c82b895fb)) (q (w 0x79a580c51f0941 0x29ca581c325062a 0x2892582cb030442 0x2c1e37486e50c56) (w 0x1aa415583330dc9 0x28243ca4b098cae 0x2c2e1cb8a0987c6 0xe0a586c5f10bee))) (q (q (w 0x167a587c31d04a6 0x1b92588c6d10ce2 0x2c4e51281e706aa 0xa7c33a85e70da5) (w 0xa7e190837d0532 0x1b9e373866b0dd1 0x1ba601981ff0325 0x26a49bc439126d)) (q (w 0x5c40d9409b80aa 0x1ba60b786e88367 0x18d21e2c3870789 0xe2c2c146358bd2) (w 0x2536268894c8b07 0x185a0dac1710369 0x179c30c46178bce 0x18562f386148c33)))) (q (q (q (w 0x6420c9c16f0325 0x1a5c531419182de 0x2bc61618af094c7 0x18124e4c16f1391) (w 0x177c30146058bbe 0x18062ef86008c07 0x66a0cfc169033d 0x5a40ce419b82d2)) (q (w 0x9c60b58270833b 0x188a0bec16702f9 0x178431246238bc2 0x18862f086208c4b) (w 0x5fa2c0c5e30b01 0x1a2c4b5417f82ce 0x263e268898e92d7 0x131a4ddc1051375))) (q (q (w 0x1a1c58844c7820e 0x2a661958a989623 0x25ea51ec6a11479 0x19b455f497b81ee) (w 0x2c161ba8b04957f 0x26fa586c5df1619 0x1ac449949bf82de 0x24d60b389349267)) (q (w 0x1a38ec71d000d 0x1c6c00347158e2a 0x1c6e3b081d2800f 0x74a3b0c76303a5) (w 0x1dd413841d38ece 0x1d9e3bb82708ec7 0x9c23bac77904e1 0x1e941f142718ee6))))) (q (q (q (q (w 0x1dde3d383e28ee7 0xf8a3bcc7ab07c5 0x1ebc1f147a58f5a 0x1e9e3dc847887c7) (w 0x160223cc7bb08f1 0x1f542c047ab8fae 0x16063e985808f5b 0x1aba3d7c7f30d5d)) (q (w 0x1fd435747b98fee 0x1d563f787548d5f 0x1c6a3ddc7ef0f89 0x1fbc138471b8fde) (w 0x1dce3f7877284e3 0x1d322c0c7ef0b01 0x1fc43be474d8fe2 0x1c563f887148efb))) (q (q (w 0x1dda3b0c7f10ec1 0x1fb439447778fe2 0x1d3e3f6874e8e53 0x1e523acc7ed0eb1) (w 0x1fb43cf47958fda 0x1d8e3f687628f3f 0x1caa3e2c7e70fc9 0x1f9c3cb472b8fce)) (q (w 0x1e3f380068f2f 0x1de20e9c7e703a5 0x1f3c39647798fce 0x1d163e787448e5b) (w 0x1e823ccc7cf0f31 0x1f3c3da47a18f9e 0x1f363e787cc8f6b 0x1e9238ec7cf0e39)))) (q (q (q (w 0x1e3c3c647a58f9e 0x1d4e3c787528f1b 0x1d7a3a3c78f0e8d 0x1e3c397475f8f1e) (w 0x1ce63c787388e5f 0x1d223c1c78f0f05 0x1e3c3b847498f1e 0x1e3e46080168ee3)) (q (w 0x5a1f6c3ed002d 0xe1400b43898712 0x1f3e4148016870b 0x5a3e9c8bf002d) (w 0xe2c00b4387870e 0xf9e1f380168717 0x5a1f9c3f3002d 0x22ec00b47d590ae))) (q (q (w 0x1f9645a80168faf 0x5a3f3c89f002d 0x230c00b47ed918e 0x1fc645b80168fdf) (w 0x5a3f9c889002d 0x22e400b47f5917a 0x20a643880168fef 0xfda00bc805002d)) (q (w 0x20ac1fb4015802a 0x3600683f6900b 0x2012008c01107ed 0x21143c743f7908a) (w 0x160e0ba85828f1f 0x1f4a3e7c1650f9d 0x5d41c547d39086 0x201616489ba8717)))))) (q (q (q (q (q (w 0x1eb23d5c16d0f55 0x5b42c047ad82da 0x1f5640d87d48b03 0x1f923ebc83b0fad) (w 0x209c3f347e5905e 0x1fb642787ec8fcf 0x1fc23f7c8490fdd 0x208c3f947f19066)) (q (w 0x1fd641f87f48fe7 0x20a23fbc8370fed 0x1fec00b4829903e 0x1fee3458a98802f) (w 0x2c12415ca3d056d 0xb3c4df437386e6 0x21c634e893290af 0x167a444c65b0515))) (q (q (w 0xe2244fc6cf0bde 0x128424f847f0742 0x27fa45ac6890a3e 0x231245bc26b04d2) (w 0x24540068011002a 0x22ee10186d49173 0x103c33988bd8c2e 0x250434484a1093e)) (q (w 0x99c14448bf8a3e 0x230e1a989b89183 0x177c0f784031345 0xdba463c5910b26) (w 0x61414d4933847a 0x26fe34582731377 0x15ca45ec8bd0da1 0xe0222ac54908aa)))) (q (q (q (w 0xd365818373069a 0xdf4123825115b5 0xd1c1c043738706 0xd361a6837c947b) (w 0xa5a54cc2650555 0x1e441ca4adb806a 0x2c563748140960b 0x194c3634b17852a)) (q (w 0x11c44fe4b198b22 0x80430b4b1b88e6 0x1b5414b8411163b 0x2c7e335866f0da6) (w 0x2712590c9e50511 0x271636b86d503f6 0x79a591c6b10dc9 0x1c5a592c251048e))) (q (q (w 0x110c1f14b2781de 0x3743f24b29887e 0x2cb62f986409657 0x1ad4597c27514bd) (w 0x27fa598c37f164a 0x17843214b3384da 0x12045064b358bbe 0x322506c6b30aa2)) (q (w 0x9dc59bc4830202 0x205259cc0dd0246 0x24564258915164a 0x1cee07e80070e75) (w 0x43c54cca990539 0x1f743024b3b8196 0x100c24a4b3d8f4a 0x2d0613782aa967f))))) (q (q (q (q (w 0x4244ef4b4381de 0x277e35182730586 0xf8a5a2c0cb0925 0x13f42474b47884e) (w 0x1a6c2ac8b229693 0x2d3634d8b229697 0xce619c81cd0679 0xaaa19ec4110c2d)) (q (w 0x74c3bf4b4f8cba 0x2340ac4b51861e 0x15641a78b4c96a7 0x1c39b4b558de6) (w 0x2d5e26684a08e6f 0x39c2504b5981ce 0x2d7620886d496b7 0x26025afc3b5125d))) (q (q (w 0x3a44d64b618a52 0x13e425084bf0186 0x2d8445c85170a9e 0x212c34584cd16be) (w 0x2d8e34d86b108f6 0x1f9a5b2c0e90941 0x2d9e0068011002a 0x2d25b4c0790169)) (q (w 0x2db603c8b6b80e2 0x2ba25b7c6f31645 0x13ec2484ae980d6 0x2dce2f7864096e3) (w 0xde25bac34f06fd 0x114c05a4b778586 0x1e4038800d16f3 0x2df603e80ac96f7)))) (q (q (q (w 0xb0c15d4b7f811a 0x2dde1a48b769703 0x19025c1c4430ad9 0x20e25c2c5df0bc2) (w 0x2e1e0b3816d0b22 0x2c9a5c4c4270c81 0x41c4c54b2781e6 0x2e2e2f8858e9317)) (q (w 0x245a5c6c5050ad9 0x2e3e2ef85e50d92 0x1c6c5c8c77b0615 0xd2c1bc4b9385ce) (w 0x17c42828b18972b 0x2e663b98b90972f 0xb8419d81d30f11 0x2e761a586ea9737))) (q (q (w 0x1b3c36385e51725 0x2e7e2f286c69727 0x13025d0c26d0cbd 0x1ab43654ba38aae) (w 0x2e9e34d86ea974b 0x2ea65b68ae91189 0x25425d5c34f0dd5 0x41c46249518d22)) (q (w 0x9cc16d4bad8202 0x180a5d7c295053a 0x180e2ef87730fb2 0x1bf45ba4bb183de) (w 0x2ed63b987b09767 0xeec25f4bb7889a 0x1c843cd4bb98d3e 0xa625ddc027072a)))))))) (q (q (q (q (q (q (q (w 0x130a5dec2730586 0x2b525dfc47b099a 0x1bbc4fd4ad586ae 0x2f0e1ad8b229783) (w 0x2d325e2c5e30b21 0xc745834bc78dde 0x1bf4161834b06f6 0x1dc63b883e29793)) (q (w 0x2f2e106820b055d 0x1b3a5cfc5df173d 0xe3c3914bcd83da 0xbfc5d24bcf8bf6) (w 0xfec52986c697a3 0x1cdc06d4bd38bf6 0x2f5602585ac8e6f 0x2f5e107820b156d))) (q (q (w 0x2c6a5ecc57f0b21 0x2f6e2488495071e 0x10845eec4270b51 0x1a2c1908bbc97bf) (w 0x2f560248bd497c3 0xe525f1c0770145 0x15fc2c74be587f6 0x1a2c1908a3e97cf)) (q (w 0x33c2874be98586 0x1ea43bc87170f82 0x2d5e23d8b5697d7 0x2fb614e86750da9) (w 0x22aa5d8c4051761 0x22ba5f7c91712c6 0x2eea5f8c6ef0de6 0x1bf44594bf3891a)))) (q (q (q (w 0x163a5facbf1123a 0x1a2c5f64bf7880a 0x2fe631386e697db 0x2f525fdc69116ad) (w 0x177c5e24bfd8afe 0x17f40f686c8978b 0x1a4423d8b5897ff 0x1afc2c4865e96b3)) (q (w 0x1afe52986c88b13 0xe125c0c2731701 0x11ec5ad4c018072 0x2fee5fd888a9807) (w 0x2ffe2fe8a0b17fd 0x3400a80110fad 0x2f360f78bcc980b 0x1c3a603c3fb091d))) (q (q (w 0x302637286eb0c4e 0x2fee44580e717f5 0x2ab6190884f1559 0x11ec605c0e70949) (w 0x303e58a8bae981b 0x2d9a600c16f1801 0x5dc2ca4b67915a 0xfec1ff87229823)) (q (w 0x177c2f1858e9827 0x305e31489fa982b 0x1a2c195860b1309 0x306e13282989833) (w 0x2c260ec1330161 0x258260fc09308b2 0x308634589618dde 0x24a2611c015070d))))) (q (q (q (q (w 0xdfa494c3fb07fe 0x1bf41a78b0704a6 0x1e943ee8600984b 0x30a618389fe984f) (w 0x2c1a615c6ef1831 0x1a741a58bc904a6 0x443f84bc98dfa 0x30b64718015001a)) (q (w 0x14ea617c789067d 0x42c262453b8fa2 0xf52618c6a3077a 0x13c45c845d0732) (w 0x2d7c25f84c50a9e 0x30ce1de847b0d36 0x123a61ac47b0991 0x146c45c4c3788e2))) (q (q (w 0x1ad436c4c398a5e 0x164432986cc9877 0x30f60f781eb03da 0x2ef261fc34f0dcd) (w 0x3106348831f01ce 0x2ee2621c25d06fd 0x22e25dcc4cd08f6 0x10742b44c45939a)) (q (w 0x27ec1148b12988f 0x1b4a624cc19169a 0x312e0f383190c16 0xca418b835d160d) (w 0x2d262388b48989b 0x313e23d84cf0941 0x1c06380832d1399 0x2612628c10912e9)))) (q (q (q (w 0x8a452a4c538dda 0x2a4e54a8ad31526 0x15b2569c5050ad1 0x9240f34c55888a) (w 0x17b4370425384a6 0x5cc0b7829698af 0x315e2f48c5698b3 0xa6a60ccc190689)) (q (w 0xea42644c5b8cea 0x317e282889c98bb 0x318628285f10e45 0x3162631c31f0529) (w 0xef46114c65863e 0x443f74c23876a 0x2542633c911002a 0x1aac3634c6988f6))) (q (q (w 0x31b6183837098d7 0x160a496c3b51259 0x38425145838bd6 0x2b6e56d829898df) (w 0xef41e48c6f070d 0x18d21e4cc6908f6 0x2d344fd8c6f8452 0x2d765ae8c52969b)) (q (w 0x31c61de810b0981 0x251a639c27318a1 0x2c263ac6090a52 0x1b8a63bc24b0122) (w 0xa6263cc62b06ba 0x2b263dc0e7062e 0x1dc41204c7d811a 0x217c16288908ee3)))))) (q (q (q (q (q (w 0x300e601885898ff 0x12fa640c75302f9 0xf2623d84cd0792 0x282641c41d12bd) (w 0x113411880630116 0x1ec40e9800700ee 0x33c13887670e62 0x123c248865f0726)) (q (w 0x2f4464184710d56 0x30f4636408b883a 0xf2442c808b04e3 0x15b42b48bd30a66) (w 0x206442a88610afe 0x175c2e2881b10c6 0x1a6c387863704fe 0x2162045cc7f0aba))) (q (q (w 0xb141e4cc03099a 0x22c27d850517f6 0x11365eb836e8117 0x15643754bfb866e) (w 0x2f7e5ef856a9807 0x2adc61ec04d0761 0x1e8c3f586230b52 0x139c32f816b0ed6)) (q (w 0x15fc5fd895f0d56 0x2f4c1388bd1173e 0xe5c3cc87dc84e3 0x175c38747dd8c02) (w 0xa8416d8bfb8aba 0x311c2b6408b8116 0xcdc0cb82a8988f 0x320e0cc82ac98ff)))) (q (q (q (w 0x1da43b2871d164e 0x107c20d85a8990b 0x1f9a5efcbdf190f 0x2cc05a808d00f2) (w 0x1a403787e69913 0x322c2348c889917 0x21544018b3904b6 0x1c3c045815f02ba)) (q (w 0x14141e4408b8aba 0x31cc42943c989f6 0x17141388860991b 0x18dc623856d0ad2) (w 0x1c3c64683c910be 0x197a045c08b0aba 0xac058427184ca 0x8dc1b8402b8166))) (q (q (w 0x32360d082b88793 0xeb61d681990b59 0x22a647c54f097d 0x7cc0be408b97f6) (w 0x22c2eb885497f7 0x3222045c55d0e1e 0x2ce412d8c8b0c9a 0x57c0ae88551006)) (q (w 0x22e2ae870f0116 0x19361c980d50929 0x1b22648c61b0b55 0x113c2bd4c93860a) (w 0x25fa64bc54b192b 0x1a0c251497f8e06 0x326e2f886429933 0x29ca14fc68b053d))))) (q (q (q (q (w 0x1c1c3684c9d8d3a 0x328628f849e993f 0xd32651c6070da1 0x1f521a6c34b0d3a) (w 0x17c435f4ca58246 0x32a62fd86cc994f 0x279a655c00d0fa9 0xc1465349e78df2)) (q (w 0x32be18289f4995b 0x6d21a6c6f30699 0x17602e82270b76 0x542658c6f314e5) (w 0x11242b64cb38122 0x32de1108260996b 0x32ae00a80111955 0x32e6587834506f9))) (q (q (w 0xe5a65dc68f0531 0x64a65ec7110f22 0x2d265fc29b03fa 0xc8c1bc4cc180fa) (w 0x33160c982949987 0x1f52576c22915d9 0x1f52663c0ff020a 0x3843ea4cc981ba)) (q (w 0x2bfc5314ccb81d2 0x6d2531c2730d2e 0x2c945164aff80b2 0x14b44ad4ccd8626) (w 0x8bc3214ccf864e 0x334e06b849099a3 0x2a5266ac47b0939 0x8845584ccd999a)))) (q (q (q (w 0x28b41a7837d0dce 0x33663498b2299af 0x1b9c3728aed1449 0x2c941bc4cdb86a6) (w 0x337e37c86e499bb 0x338626a839f0939 0x5624dbc4cb136d 0x2922671c2b700aa)) (q (w 0x38c5754a498652 0x33260718cc895d7 0x13fc672c5350ad1 0xc1c5e6837099cf) (w 0x2d0c0cb8b3299d3 0x15ea599c2af0556 0x1242675c4d108ca 0xaa2273c4e109ce))) (q (q (w 0x12da676c16902d6 0xb3c4cc4cef81ee 0xdf417b89c89333 0xdc25042f78706) (w 0x33c634189c9893a 0x197a679c15f0229 0x18ac3734cf584ce 0x1b9c115815899ef)) (q (w 0x2a5e54b829c99f3 0x33ee23284d10ae5 0x33f607283a1093d 0x15d267fc1870539) (w 0x11ac2bc4d0188ce 0x63c14e446b8e0e 0x1a6431386e09a07 0x341e1738ba09a0b))))))) (q (q (q (q (q (q (w 0x34262a1844f0ae9 0x342e31485490dcd 0x128a686c6fb13d1 0xc9c36b4d0f873e) (w 0xbde17b82949a23 0x344e0c382cf0529 0x1b9a2cec59d0949 0x156c3734d158a9a)) (q (w 0x14b436c4d178c52 0xc943694d198d12 0x346e30786870d62 0x2bca68ec6b113d9) (w 0x1a245804d1f89a2 0x13ec30486d09603 0x348e3588c789a43 0x349634a84cf0985))) (q (q (w 0x128a66cc6ed19b1 0xdaa693c4a1081a 0x186c2d44d29860a 0x12fc02d84c29a57) (w 0x34be20786169a5b 0x1a5423d84cf1a59 0x34ce182892a9a63 0x328269ac1070991)) (q (w 0x1b924a0c9410b32 0x343a637c6e118de 0x1a245b04d0f8d1a 0x34de23d84cd16c3) (w 0x262a69cc15d145d 0x70414e4d3b8aae 0x328a69fc2991a7b 0x17bc68c4ca38d0e)))) (q (q (q (w 0x151c268898a9a83 0x13de27b89ea9a87 0x344a4f5c45b0ae9 0xc7c09e4d13863e) (w 0x351e2a685789a8b 0x127a6a4c1870535 0x11fc2504d4b873e 0x353e10e86509a9b)) (q (w 0x15d26a8c2050c31 0x26ca6a9c44f0a96 0x1a1c56f49b38e12 0x333e3448cce95bf) (w 0x3556216842f0dcd 0x28aa6abc07f027d 0x14942ba4a2b860e 0x1a5426986a69ab3))) (q (q (w 0x357618282869ab7 0x2d26afc0ed0555 0x118e2318d6180fe 0x358e358832d15bd) (w 0x1a6c691c6ef1a45 0x31263778c489acb 0x33526b3c505091d 0x15442614cd5873e)) (q (w 0x12042614d698902 0x275e4eb86d89ad7 0x1b426b6c6a30581 0x1a1c35886070dde) (w 0x35c610986229adf 0x1a9a6b9c69d14f5 0xae2353c67f0dda 0x1a2424e4d7586b6))))) (q (q (q (q (w 0x1bc44a34d778a3e 0x9941444d798a3e 0x35f6347829a9af7 0x15143704d7f84e6) (w 0x305e2a48c169b03 0xb020c8c1ff0321 0xbe26c1c69d06b6 0xb1414c412b8256)) (q (w 0xb140c38d7e9b0b 0x3626196829c9b0f 0x24e26c5c07107a9 0x24fc1564d8d81ae) (w 0x3400a87e49b1f 0x2cba6c8c8d30022 0x289418b8b2f86aa 0x95612a824b03ce))) (q (q (w 0x6a61e1808d0351 0xf0e292807f0275 0xab419a80b913fd 0xa5a154c2a918fe) (w 0x26524ffc18704ea 0x1a8415c49958486 0x365623784b69b27 0x365e20284e107c5)) (q (w 0x16a42d682130335 0x2bee2298afa9b33 0x30ee0f3831b1875 0x366e06880d90e41) (w 0x19cc33686f11569 0x113c22d80109b3b 0x19cc56486d89b3f 0x3272564c6770cce)))) (q (q (q (w 0x24fc1554c9d86a6 0xbbc0f34da181ee 0xbbe36a86d10406 0x319e488800d18cd) (w 0x1b2401287211b2d 0x368e14386cb0512 0x3696295851918cd 0x335245bc8b70511)) (q (w 0x12046474cd58d1a 0x18442cf4c8f8d36 0x260628e89808c23 0x1b3a6d3c4e90f71) (w 0x10e431a4da983e6 0x36a4143422b8456 0x19d45684da98612 0xab402684b695a3))) (q (q (w 0x106c1d94dab81f6 0x36be2ec88189b5b 0x26ea6d8c3471919 0x269a4ddc69101d2) (w 0xd4c15c49a78216 0x59414d81fd036e 0xb1434e82731082 0x31a62668c689b67)) (q (w 0x211c6dac5f1170d 0x20642e985d71072 0x28265048be49b6f 0x21345f481b715b9) (w 0x6de13982c51b6e 0x3b431d899d1371 0x32c41e81150b56 0x174c5c38db30b96)))))) (q (q (q (q (q (w 0x9cc0b6816902be 0xb146db884d0d16 0x175c42381b7104a 0x1bc457e41b79032) (w 0x21040b28187052e 0x36dc426868b04e6 0x267616281b7106a 0x5943788afd1309)) (q (w 0x36dc426868b1082 0x16442f781b7106a 0x5b40b3899d1072 0xada0dbc819058a) (w 0x1354250499d86ae 0x36ce29984b495fb 0x15145914db98dd6 0x36ee67683330d36))) (q (q (w 0xab26dec67b0535 0x1b4a6dfc16b02d2 0x20c26e0c5230c2e 0x5a46dd82ad01ee) (w 0x6dc41086f102d6 0x370e07b82ac9b77 0x371623d84cd1a1d 0x20c467683331695)) (q (w 0x20846e181b71042 0x2d2e0b58169036e 0x370e313869914e5 0x13ec2f782fb0db1) (w 0x5842b6864706e2 0x283a6e3c23d0892 0x59414a82990302 0x30c17c4a0f9082)))) (q (q (q (w 0x60414887cf03ce 0xa464208165030a 0x16d633d85b50991 0xa465078291052e) (w 0xa420d4c0690351 0x20f431781a90632 0x1564375861b0b56 0x5a407b88310d36)) (q (w 0x3b40b6884102ca 0x33b440c83331b7e 0x6dc4108dc70ff2 0x1bcc41286ef108e) (w 0x36ec41a8b4b0d62 0x16e426442918d16 0x38c3e745b98cfa 0x1a2c14785b90906))) (q (q (w 0x61424187ce851f 0xa3c2da829d0b72 0x20f431781a90632 0x1564375861b0b56) (w 0xa4407b88310d36 0xccc40c8dc70ff2 0x211c6df80ed19da 0x1bcc37786b1104a)) (q (w 0x5b4420816502d2 0x20d434581b71042 0x36fa0b2cb4b1b76 0x1de43d341a981ee) (w 0xa462e58818851f 0x16d637586730991 0x14144a445b98752 0x1f3e34c86e48f4f))))) (q (q (q (q (w 0x6a60db81a91041 0x186c3398c5d0b61 0x16b430d85b88b63 0x1a6c0b681690b56) (w 0x134426045b98ab2 0x16e441e85590776 0x22a2dcc1a91062 0x1bac37386630b7e)) (q (w 0x594426835f0c4e 0x6a441885590d36 0x33b419985b9106a 0x5ac0b482ad01da) (w 0x22e0db88211b5e 0x1b9433983bb0991 0xd7c0b2808b0e1e 0x6a441885590d36))) (q (q (w 0x3b467683330b72 0x36bc0b58169055a 0x1b9a045c1b71042 0x5b40b4870f1922) (w 0x1b922dfcdaf02ca 0x5b40b486e70b62 0x2b5c26445b18d36 0x16c432586eb0ce6)) (q (w 0x1a6c1af816d0b7e 0x16e40d488310ab2 0xab40768ced0666 0x6dc410816b02d2) (w 0x5b4045883c82db 0x21346da88388117 0xc444ff416582ca 0x20620b6c2cf0d1e)))) (q (q (q (w 0x15642d845b98ba6 0x33b4156833301da 0x6a4418816b02d2 0x211c37e8291107a) (w 0x16e40db882102ca 0x2b02045c08b104a 0x32e45878a55068a 0x5a61a589f082cb)) (q (w 0x6a6346839f0949 0x6de0458a6b1039 0xa4620a82050c2d 0x1b522d8c5031705) (w 0x15342bb45b98a5a 0x192e3158b028b7f 0x15f23fcc2451539 0xff42874821885a))) (q (q (w 0x20c61ab8158904b 0x20d623284d50af9 0x101441cc3fd0c8d 0x210613c8a5e907b) (w 0x17bc40c85d3170d 0x1ac414382fb1a32 0x6dc416816702d6 0x22c40e8db7109a)) (q (w 0x1a741a58cb08117 0x5ae2828a8082cf 0x1b5a0dbc5450aed 0xc9c56f48198c16) (w 0x20b62088618903b 0x2db2423c1c306fd 0x10546a8484d88ce 0x283e33f8c5293ff))))))))) (q (q (q (q (q (q (q (q (w 0x298a535c683189d 0x11ec6924a63858e 0x2b5e3798d1a9583 0x1a9a56fc6ef1b85) (w 0x133466a46a78d26 0x26fe16289be961f 0x30325a5c6fb08a9 0x9745d94b878d22)) (q (w 0x29263478a48981b 0x337a627c68d19c1 0x13446844c538d26 0x26ce34589b298bb) (w 0x269a5b2c69116c9 0x1bbc6b149a78d46 0x32e62ef8d969923 0x2f3a45ac4d51169))) (q (q (w 0x1ac45ae4bcf8a12 0x215e379885696bb 0x2cf258fc661163d 0x13346194b3d8bbe) (w 0x31ee3488c7a9867 0x5925a6c69b1699 0x1bf460c41658dfa 0x335618f83829833)) (q (w 0x2ffa625c68b1895 0x8e46364bff83d6 0x336e34e8cda98db 0x2d72604c6991811) (w 0xff46094b5d8dda 0x2f4e1fe8bd29827 0x3122494c5091251 0xc9c5984c498d36)))) (q (q (q (w 0x21a403a88149663 0x332403587fc99bf 0x21a403688c499c3 0x13f428183e299db) (w 0x2fb4339859c9a13 0xcb429686d50dae 0x7040c9459d81ce 0x80425282990072)) (q (w 0x2fb436b86730cea 0x14b4073832d1386 0xa440a041938d12 0xa2a68dc6d70383) (w 0x22c65e4d2582f6 0x354637889fa997b 0x358e359851b1385 0x12da6cbc40f0dad))) (q (q (w 0x32126d7c47701e2 0xab4155819705c2 0x11942bc4db58116 0x2f0e34e8bc29b6f) (w 0x83c1068a110b55 0x36ee07b81169423 0x1f3e35886f30f9d 0x19f2602c8fd1809)) (q (w 0x370e3588dbf8d3a 0x372623284d50ae5 0x2eea6e5c6f31a21 0x22c08d81190172) (w 0x373e07884b49b9b 0x1dcc388853508ea 0x374604583950f22 0x12cc07883ab13f9))))) (q (q (q (q (w 0x14e24fec08b124e 0x37563bb8dd38f8e 0x13226ebc5f30b1d 0x123a6ecc69b0902) (w 0x32f46edc3e30a02 0xab26eec08b0e42 0x123a6efc0f904de 0x30a26f0c5091472)) (q (w 0x124424786cb004e 0x17c45ec4c298116 0x379631786ea9bc7 0x282e2f88a0b159d) (w 0x1a642de85e91545 0x3400a80169547 0x15da6f3c8110022 0x1bb44fd48219042))) (q (q (w 0x37ae29386d89bd3 0x37b61a482c9056d 0x37be10582130c89 0x15e26bbc4cb1aed) (w 0x2ad26f8c44f0a92 0x69c56e4df3869e 0x7bc59e4df58592 0x361259ec6410c8a)) (q (w 0xc1c3654d8584e6 0x37e60ad83c89bef 0x130254dc35d1535 0x268a6fdc04f00a6) (w 0x164c2c884030bea 0xeec5534dfd8116 0xe846c54aa78d3e 0x38063d183b29bff)))) (q (q (q (w 0x32701c2690db5 0x2f0a702c46108ae 0x19dc2524e078de2 0xff42b446658cca) (w 0x22c4634e098ad6 0x1c460458710918f 0x1c52003c08b000d 0x22c58d47158116)) (q (w 0x1c8604587209637 0x1c7238bc08b0e2d 0x22c3b4471d8116 0x1dae045876a8ed3) (w 0x1c6a3b2c08b0ec9 0x22c3b0471b8116 0x74e04581d28ec3 0x2e4a5edc08b17b5))) (q (q (w 0x22c39d4b938116 0x268e04589a28e77 0x2fca5a8c08b16a1 0x22c5f54bf38116) (w 0x1cde045873697d7 0x2e6a5ddc08b1775 0x22c5934b9b8116 0x32160458c84964f)) (q (w 0xaa2599c08b1665 0x22c45b42a98116 0x368e0458da2916f 0x1f52045c08b1b35) (w 0x1d740ce4d9b81be 0x1de43e04e0b8e3a 0x1da2707c8251c1b 0x1d740cd4e118e3a)))))) (q (q (q (q (q (w 0x1d2c0bf4e138e3a 0x2edc11b89a29c2b 0xaf40d081e6846f 0x385e33586750d6a) (w 0x386603387110e49 0x7449a4e1b9a4a 0x386e06b8a5d1c36 0x1fda6f4c6931bd1)) (q (w 0x23c400a800d0022 0x387e39083e29c3b 0xab4710c65b0b55 0x1a8c08184c29c47) (w 0x10346cb4e258906 0x192e3258cb09b2f 0x1ab435585fb1345 0x502713c6cb0d9e))) (q (q (w 0x142a102c2050406 0x24d2714c7730f7a 0x24d61438289004a 0x1ea2715c2c5147d) (w 0x2862716c5370a6a 0x286615b88c30342 0xf52717c3530dd5 0x38c61d0849f005a)) (q (w 0x1292719c2c51375 0xaaa71ac69101d2 0x38e61338e3781ee 0x124271dc5cb10c9) (w 0x38dc44b4e3d8a0a 0x38de14b8a3f04ca 0xeca0ddc1bb10c9 0x1b4a71fc7a90f3e)))) (q (q (q (w 0x39062f385ed0d16 0x251a5dacbb50895 0x17e44d14e438a3e 0x391e0668bba9c8b) (w 0x2bfe15c8aff0575 0x112447886ff1a29 0x39262f485f10c8e 0x32c433083270da5)) (q (w 0x17a41a785e70de6 0x392448c4e4b8bda 0x95c6f3822f1c96 0x24441f583f507e2) (w 0xfae1a7886504b2 0x246455686f31c81 0x174c47e43f183c2 0x392634d8c0287eb))) (q (q (w 0x6a2725c5e90bda 0x2192726c1150196 0x15b21f5c3eb07ea 0x39462248e4f82ba) (w 0x19f2729c5f107e9 0x17ac2f6847b0d46 0x363a72ac69104e6 0x1c847004e5781ee)) (q (w 0x396e68c89189cb3 0x12d272ec4770cbd 0x1a646584e5f81f2 0x398e27d856c9cc3) (w 0x97a02bc05702b1 0x7840ed85c50b96 0x1a444694e6587d6 0x17b4236846f0cfa))))) (q (q (q (q (w 0x14cc53d4e678bd6 0xe1a53dc5e90bda 0x15e201bc0370186 0x1a2436840c38a42) (w 0x33ba734c5e70bda 0x1baa5a7c0f7169e 0x17a42f683330d32 0x35de23d8d769cd7)) (q (w 0x147c344847b1391 0xab42d38cee9cdb 0x2b3c32186570caa 0x244437889190be2) (w 0x20442a6825b0dce 0x3dc0af815b11e2 0xfac456822f0bd2 0x8bc1b88e65120e))) (q (q (w 0x396a737c3eb115a 0x179c2f682fb060a 0x14e42b08e269cb7 0x197c1d584e90f5e) (w 0x1c5c23b84b7096a 0x1d942bf82ad0332 0x17743b087c703a6 0x3ec15382a89c4f)) (q (w 0xcd40bc817b1c4e 0xda41b882870512 0x99c63f822f0bba 0xfac4568e65120e) (w 0x9c06887168553 0x13ec6d58949091e 0x246446986d908de 0xc1417e8e5b0eca)))) (q (q (q (w 0x17b415482fb0606 0x99c63f85e70bba 0xfac4568e65120e 0x17b42a286ea81a3) (w 0x153437542a98bd2 0x17a42f683331c4f 0x149c37886d69ce3 0xda417d83051232)) (q (w 0x22b411785e71ce2 0x4143c74e7187d6 0xb1415e892501fe 0x2be425882ae9ce7) (w 0x141428085389ceb 0xa9425b8c290756 0x22b42ee865f04de 0x241c0cc819707d6))) (q (q (w 0xe4c0be4e779cca 0x1b0436187230b22 0x1d843a787c71cee 0x177473a81970eca) (w 0xc1c73289070afe 0x36841f588ad05fe 0x153456988f08e47 0xccc1b186eb0a66)) (q (w 0x22b42f485ed0e46 0x234c739889707d6 0x1a2c3488e671232 0x1c8e17d887f0cd2) (w 0x300a733c02502f9 0x39ce2f485ed0666 0x39d60f881f50b21 0x3602739c69b1ce5))))))) (q (q (q (q (q (q (w 0x36062f485ed0d36 0x39de17e83030ed5 0x39e609f80310279 0x28d273dc6690571) (w 0x3ec55e4e7d8a0a 0x57c1b74abd875e 0xfac456822f1cff 0xbec7374e818666)) (q (w 0x225c068887f052e 0x19bc34d869d11c6 0x23f474086e30cc2 0x6fc2f485ed0ba6) (w 0x22b2068c8650386 0x22b251dc3eb1476 0x35c4694e6f82be 0x21fc1b881151cb6))) (q (q (w 0xae415b827301da 0xccc456822f0d3a 0x97c0e18e6f1476 0x34432781db03c2) (w 0x36345a84e5b87d6 0xbec68c88d31cea 0x23f41b886bd0afe 0x17b42ec85d30e1e)) (q (w 0x241c11785e70bba 0x193c12f855d1cca 0xfac45681e103b6 0x39cc19a833711c6) (w 0x28ec4568e5b112e 0x3461f580d11cde 0x28ee0be874f0ec9 0x363635585010d8d)))) (q (q (q (w 0x1ecc3c9877717ca 0xa41fd8c870896 0x17742c8858f0c8e 0x3994483857f045e) (w 0x2742e988fd0be2 0x2444131825f1232 0x7840ed864f0de2 0x98e06888f107d6)) (q (w 0x193e2f483331a29 0x1c8a3d9c5d310c9 0xc1443f8e370cc2 0x193c117836905f6) (w 0x70c0df83eb115a 0x98c6c088e310ca 0x1ecc47e80d111e2 0x1984738887e837f))) (q (q (w 0xda417d86d31c82 0x193c11785e70bda 0x23c413183eb115a 0x3460df891901a2) (w 0xa5a0dfc5d910c9 0x2ba131c6610cde 0x175c43243eb80f2 0x1c8e34e86e08c9f)) (q (w 0xa1a068c1bb01a1 0x187c4d141bb82ee 0x37460148dd08f67 0x268a71bc1770519) (w 0x29a2720c5f50be6 0x29a62f485ed0d3a 0x34c72dc0cd1909 0x193e32789109ccb))))) (q (q (q (q (w 0x24463518109177d 0x163a23cc72108f1 0x1e3a5fdc59317f6 0x33470f4e6f811a) (w 0x3a0613482869ce3 0x3a0e2a384cb0ae9 0x3a0a742cbfd0e39 0x140461b4e838a42)) (q (w 0x1f6638d87d89d0f 0x11fc13d80ff139d 0x3c40678116939f 0x3a2e1d78af89d13) (w 0x2c825abc68916ad 0x304c3234e8d81ae 0x84c3b54e8f8be6 0x2a3e2688a8e9d23))) (q (q (w 0x17b4345832d1bd5 0x13442ba4e938bce 0x3a5e26a849e9d2b 0x3462749ce9310fd) (w 0x17b40af88ad064e 0x3dc4934e998bce 0x1a7447188971d37 0xd6c7134e9d8d36)) (q (w 0x249c07b88971d3f 0x3a7674e85e90bda 0x1b1a154c69b0551 0x2522750c6ab09c2) (w 0x238a751c927021e 0x14145698ea31c92 0x2ca2724c5e90bda 0x3a962b4856b09fe)))) (q (q (q (w 0x3a9e07880f50e41 0x3aa643f86910cf9 0x3aae35683010d91 0x1bc47218e9d11a5) (w 0x147c7344e438bce 0x390e72189189cd3 0x3602491c2c51245 0x390c74ec8e30de2)) (q (w 0x389a721c91911e2 0xccc2f485ed0d3a 0x17dc4d14e2791e2 0x241c2d383ab0c86) (w 0x195423a8e6b1456 0xcdc25c84b50a9a 0x225c07b83351b1e 0x193c47885dd1c4e))) (q (q (w 0x6c38b4ead9c86 0x4543b2804d08ee 0x363c25c84b50232 0x389c44b80f7066a) (w 0x3ab411c823306ca 0x3a7a713c64f0bba 0x3a7e34e85e90bda 0x23c47138da1112e)) (q (w 0x3ab637f8a689c4f 0x389c757c8ad11e2 0x7b40148db49c4f 0x2b3c5c585910c86) (w 0x174c2d388fd0be2 0x196423b8aa3120e 0x24fc0ca83a90caa 0x3dc6c784b9096a)))))) (q (q (q (q (q (w 0x21140ed8e27112e 0x21942f585dd03ca 0x23c26dac64f1c86 0xccc1544e279d3e) (w 0xaa66da88e311e2 0xaac13282671d51 0x17b423d8a8b01da 0x2b3c1fa4ea98bd6)) (q (w 0x1c421fac64f10ca 0x14043a58773075a 0x2f642bf86c702fa 0x174c47e85f1179e) (w 0x1344263878f0032 0x28ac48388650bba 0x193c6c086ff115a 0x1a3c2cf43ad912e))) (q (q (w 0x3ace47e89891d63 0xc1443f8b390759 0x234c71d8b4307ea 0x1bfc45685451d52) (w 0xeb644b869b1b02 0xfd6183823906d1 0x23f443f81871d61 0xe340148393148a)) (q (w 0x31fc64280d50926 0x177432b86550d5a 0xeb443285eb0bce 0x38ec48383f5075b) (w 0x1bfc4568ea911a6 0x2d0c6c085450d36 0x238c3278e4311e2 0xaa471388971b6a)))) (q (q (q (w 0xf541c689828553 0x3d438b83a901aa 0x13743d484b301e2 0x121c27e846f124e) (w 0x6fc154855d0bba 0x1346e844dd91c6 0x15fc55b858f0b52 0x23f46dac5dd17b2)) (q (w 0xdc431e863f0ba6 0x234c34486d905f6 0x179c2f688e309ba 0x10f42b484fb1c12) (w 0x11244088075087e 0x193c0af856b10ca 0x1a2c43f44dd8552 0x241c2ac84dc9ba3))) (q (q (w 0x1bac65888ad0b96 0x21942f485ed0d3a 0x2faa721c9190666 0x46423a843f0036) (w 0x15a42b58e09022a 0x3a6425c84b5009a 0x177449388d31b1e 0x3dc48c82a90c9e)) (q (w 0x1a6c37986e29d63 0x238a75ac5e90bda 0x225c7588eb79ce6 0x1bcc5344e439c86) (w 0x241c26e8a69915a 0x238c75888971c76 0xbf46e844dd9232 0x10fc17d89a30db2))))) (q (q (q (q (w 0x8e411984fb09fa 0x15a42b58e0906d6 0x17742f6815f1cfe 0x2464154864f0bce) (w 0x1a2436c4dd19c86 0xdac46984fb05f6 0x17b40af8dd10ad2 0x390c48c82a90bce)) (q (w 0x390e1a78eb49ba3 0x246426e8dd1115a 0x2f94500839489bb 0x15fc5ec8b8b0052) (w 0x1e4c2e988fd0be2 0x172c48383390f0a 0x1b8c387835f0542 0x17a42f6869d0666))) (q (q (w 0x15743278637037e 0x219426e86bd0552 0xaa426e83331c92 0x14147518ad28673) (w 0x17a42f68a228f27 0x43c6dc4a018d3a 0x21fc32b86550512 0x2e5417d8c410d92)) (q (w 0x137406885e90bda 0xd2c43282c90d3a 0x2f7c27f8a089447 0x288c2b4856b1c12) (w 0x2e2c0148a010e1e 0x23f42f8857f17b2 0x241c3c988d30ba6 0x18dc2ee88e31c76)))) (q (q (q (w 0xaa435e855d10ca 0x28060df84dd0c9e 0x39240af834b1159 0x57c6944a0995a6) (w 0x22b41a58c029447 0x234c72a887f1446 0xce434e8a011412 0xaa426e85e90bda)) (q (w 0x1b1c2838db48673 0x169c1d588fd0be2 0x195455189070ba6 0x12e425a81950752) (w 0x76c3c980f71b1e 0x21942f581e5108a 0x225c32782a909ba 0x1e4e75b83398672))) (q (q (w 0x57c500c34f1159 0x21fc5118a009413 0x15a446984fb16b2 0x1e4c7258a0915a6) (w 0x1374154833911c6 0xce606b8e928553 0x13763bc87c10a19 0x17a42f686f10e45)) (q (w 0x1e4e26a85748e47 0x246415485330e45 0x100426e472391e2 0x139c4c189490842) (w 0xaa42ee83391b2a 0x225c07b88f11232 0x1bc473443398e46 0x23c448c833911a6)))))))) (q (q (q (q (q (q (q (w 0xce647889191d3a 0xaa4391c69d14f5 0x35402187169403 0x24e46778119019e) (w 0x17742378e2d01ee 0x2db47374a098552 0x10f403a8b390166 0x204436c84fb0ada)) (q (w 0x179c2f6868b1b8e 0xdac17d886501a2 0x29ee0af864f1ce6 0x24c408d80491c35) (w 0x21fc06b82671426 0x2d0c11c8a7b1266 0x28244718e7306de 0x57c2d88a01112e))) (q (q (w 0x280653480498c9e 0x252406b83f110fd 0x2b4099815294d3 0x1e3c0468069020e) (w 0xb3c59c86d9124a 0x3442f385ed0d16 0xc9c154853310ca 0x179c343859e94f7)) (q (w 0x109c4af4be58bd6 0x23f41c7858d0c82 0x12540bb838d17ca 0x21fc06b897d09ce) (w 0x204453488e314f6 0x17740ae85630ac2 0x124456864f0552 0x246419c8a01112e)))) (q (q (q (w 0x282472188e29023 0x280444b88110b62 0xce448c8049115a 0x10453b40498c9e) (w 0x19a408c0f70086 0x1774500ce2d0e52 0x1b62504c01b0552 0x110c2b684fb065a)) (q (w 0x2822534c5e70bda 0x45408c8dc71022 0x225c1f880f7115a 0x29a415485ed0e46) (w 0x12446986891d32 0xfc632789190672 0x19f41328d5f177d 0x17ac2f68e730d36))) (q (q (w 0x11ec34482a90a66 0x238c72a8a09912e 0x246402488d307e2 0x12941e889c687e3) (w 0x1bac336852d138f 0x38e408a83330196 0x238c391889701ee 0xaa429985e90bda)) (q (w 0x29a643f8e990d12 0x282415485331221 0x12446983f114d2 0x15e2024c9190672) (w 0x17746ea433988ce 0x17c41c68eb287e3 0x7842708ea1186e 0x21942f585e703ca))))) (q (q (q (q (w 0x179e32780490552 0x378438a86571b55 0x12429c83f10f8e 0xaa42378cef0842) (w 0x24462f380d5019e 0x2fc175c2eb0241 0x1d1c3908b4304de 0x204400f891987c6)) (q (w 0x260c4a48dbb0a12 0x3dc67784211222 0xaa42ee8e9f112e 0x1242f3846f11e2) (w 0x282a2f3c87f11c6 0xa6c17d88fd02ee 0xb141398d851b0e 0x23f6327804910ca))) (q (q (w 0x1912488c7610ead 0x10842138b4f06ca 0x20e43674983883a 0x28262fb836306ca) (w 0x29a634880e711f9 0xbec1b189891531 0x138475086cb0be2 0x21940f281e10d56)) (q (w 0x29ee32780490552 0x1b2436383671071 0xfc42fb8a09127a 0xaa44c180e714f6) (w 0x29a444b80f70d22 0x30fa41cc64f0092 0x17a441c88ad0dfe 0x20e647882a90a66)))) (q (q (q (w 0xaa44328e531d41 0x254a53dc64f0092 0xfc44838421084e 0x1cda1f8c5331cd6) (w 0x37e40334be59686 0x1f2c3b0872b060e 0xfc41eb85390f8e 0x29ec5f28335066e)) (q (w 0x45408c801b1022 0x1774534889701ee 0x234c41c80490552 0x20143c7472b90fe) (w 0x9cc47e8e3301c2 0x26223c7c69110ca 0x24f447ec2fb159e 0x19bc19982990536))) (q (q (w 0x32c37f8c570dce 0x1e3c44b80f7022a 0x20e439588ad059e 0x21fc2f388d30d22) (w 0x21940f281e10bd2 0x238c47882a90a66 0x368a2f3c64f0092 0x241c1f881990d56)) (q (w 0xab47358a09019a 0x3dc71c89831182 0xc14713889704ce 0x238c15485330bba) (w 0xfc62f3864f0092 0xff4320472b9d5e 0x1b9a3c7c5f70d8e 0x225c71c83330dfe)))))) (q (q (q (q (q (w 0x17a41f888ad0e56 0x238c47882a90a66 0x1a7437543f18bce 0x17b4182836b0666) (w 0x12415485330bd2 0x22b2395c3f10bce 0x1cae478872b1d5a 0xb5c18281bb0389)) (q (w 0x18437386ff115a 0xab408c8333032a 0x225c13380f71c72 0x179c13f83f10e56) (w 0x219406885e911c6 0x6fc02482a90a66 0xeb446941bb91e2 0x38ec483869b1d52))) (q (q (w 0x225c73983f51686 0x12415485331d3e 0xeb60dd88f10c9e 0xeb445686ff1b01) (w 0x19020ddc1bb11e2 0x42454543ad8be2 0xfd6488819c87e3 0xfc22f3c78f1345)) (q (w 0x28cc1bc43f18d46 0x23f414d472b8ac2 0x1cac08a80cb0532 0x198406881e503c2) (w 0xb3c2f686eb0cde 0xaa429986e70e1e 0x193c31b81bf0bd2 0x12435e81bb0aba)))) (q (q (q (w 0x17dc32040d190ca 0x1e343bb81e19652 0x8442d3833b0f0a 0x195435682ad19de) (w 0x241c1af80d10cae 0x1bac37386990e1e 0x17742f485ed0666 0x157435e85330c6e)) (q (w 0x14dc0df864f0092 0x1c8c44b80f70a6a 0x179a395c2a90376 0x22b42d381971456) (w 0x654551834f120e 0xabc1d480d104da 0x1cac5a7893d0556 0x14d4391889701ee))) (q (q (w 0x79442281db0a6e 0x6ec15485eb0bba 0x1c3a068c64f0092 0x1a6c37086eb069e) (w 0x17a42f680d111c6 0x1af415485330c6e 0x193c02481bb0aba 0x3346d140d1837e)) (q (w 0x17745468b9b1182 0x18dc373870f06be 0x84429b86bd0aba 0x3dc13382ad0332) (w 0x1a7444b869b11c6 0xccc3758699120e 0x17a42f682a90a66 0x193c02480d110fe))))) (q (q (q (q (w 0x36a20edc1bb037e 0x1e143bb87610a0e 0x8440ed86ad0676 0x3dc29b8535055a) (w 0x225c471835f04ce 0x1b9c34e869b0e1e 0x17a42f683330dd6 0xaa429986370bba)) (q (w 0x1240dd855d0d7a 0x34443f81bf0c9e 0x17b434e8b9c837f 0x1a6c5d541db8bd2) (w 0x76c44b8e3911c6 0x21fc0df8a23115a 0x17a42f681bb01a2 0x12602482a90a66))) (q (q (w 0x3782068cbfd1b29 0x1d7c0cd41bb88de 0x76e37d8650837f 0x7963b286ad159d) (w 0x3152154c5351345 0x85c32245dd8a0e 0x17a607d87168bcf 0x16aa2f5c1991579)) (q (w 0x191a2f6c211042e 0x108c322464f83ea 0x1c543ce8dad0766 0x249c25980f101ea) (w 0x1074322472388de 0x56c499472b884e 0x17c47508dd48f1f 0x14cc3958d5110d6)))) (q (q (q (w 0x21744318e8f0e46 0x1aec1a882f89073 0xc5c0f380150246 0x23404880930faa) (w 0xd46024881b04e6 0x2db4059807d00fe 0x21163fe8467016a 0x35441c8865847a)) (q (w 0x217c35085a110ba 0x225e2a68e0690ff 0x11bc24983931071 0x21fc42f885d10ca) (w 0x12da432c6a10b42 0x219a43fc9270842 0x2112432c85310ca 0xb04199885d0f1e))) (q (q (w 0x1ac46f5484584e6 0x219c4228852915b 0x170443285b70b66 0x1a6441c45b38b8a) (w 0xc5c14a45b78b42 0x2d405986e90122 0x20e611e87fd08ce 0x217442f80d50b6e)) (q (w 0xa8416d80cb1036 0xf8a2dbc0490d4a 0x204403384e70e5e 0xe4c493842102b6) (w 0x3dc67789391b76 0x124c200886310be 0x22b2422c46f0922 0x18bc43583170d16))))))) (q (q (q (q (q (q (w 0x186c32185ef0be2 0x217c41c80491036 0x32c2db881b10ba 0xa8416d85c1108a) (w 0x219c02486a50b66 0xebc25b45b38b8a 0x191a2dbcea70e42 0x6d241cc9290bee)) (q (w 0xd6c0ac8055044a 0xcb456c48459b06 0x2fdc24748658e0e 0x1d9c32f48ad871e) (w 0x188a3b3c5e503a2 0x21fa469caf90846 0xba43d4836b021e 0x2f4417f865f0a02))) (q (q (w 0x1c7438b87690d5a 0x21fe06780d508de 0x238e3cd83971bb5 0x2f72478c4e50cbd) (w 0x211247ec9fd0756 0x152c65548458a9a 0xcb46b18db7139a 0x342483c0490e0e)) (q (w 0x56c03340d1875e 0x214c13988449223 0x1d9c47e87a89307 0x23f623780070e2e) (w 0x3a9c27387c30a19 0x124c20084b70966 0x14324c4c46f0922 0xf741d94a0987ba)))) (q (q (q (w 0x1e8c3e189890a1a 0x100408b80f51d4e 0x28ce23784910926 0x12ca2d9c35f0b65) (w 0x19a534c56b1b5a 0x56c3894a7b8e5e 0x45c08a80d10842 0x3b42808927096e)) (q (w 0x13ec483898310d6 0x168443184910802 0x176c23784930726 0x21742c286a50b42) (w 0x2a2e2e288609307 0x12dc08b80430765 0xf8c3d48ea70f3e 0x219c39184e70e56))) (q (q (w 0x124420089831516 0x218c23784930726 0xeac0ad87708e47 0x23f407884b7022a) (w 0x21ac2808bff01a2 0x2a2c2bf8bd7120e 0x100427d827f0c6e 0x11bc24983930922)) (q (w 0x1dc6391885d10c6 0x161435285a10bb5 0xd9c38b81e49307 0x45c08d8a3301ea) (w 0x331c2d980611d12 0x119c4c1886116da 0x8f411c82330ffa 0x1c8c117877110ce))))) (q (q (q (q (w 0x124c431839310ba 0x29a20f2c85308de 0x1e8c1f18e2d1242 0x3c407a8ea70e2e) (w 0x7940af84fd022a 0x124c200839310c6 0x1b9a0f2c46f0922 0x2b7a2d9c35b0df6)) (q (w 0x178c3b3472386b6 0x1d942808bd08ecf 0x1aac36547718f52 0x13f43d449838a02) (w 0x12cc70485690836 0x15b2519c46f0ad6 0x14dc7168d091826 0x1c5c00387671466))) (q (q (w 0x57c23780f51d4e 0x214c07688448ecf 0x1dc44354a698b42 0x1dd470381c9039a) (w 0x1c5c38e84e90cbe 0x14cc1d583af07c6 0x22b45348927096e 0x218c237857f0b6e)) (q (w 0x149c6074a6990a6 0x502545c68b065a 0x1f5403c800d0a4a 0x5540498123024e) (w 0x2842a687fd02b2 0x1da403b81b1042a 0xbec17083070582 0x218c1b783710666)))) (q (q (q (w 0x3292050c0490d42 0x5540d8846716da 0x153410ac35b1b06 0x106c21280a30ffa) (w 0x218423784b31c02 0x360c37d8aaa884b 0x3a8411985ef10ce 0x8bc43183e30ee2)) (q (w 0x28c10a87fc8ee3 0x14cc3b8841d0852 0x8bc5ff8077084a 0x2a2c4358bcf0142) (w 0x3a9c38b871d0e66 0x3b4087811101ea 0x32c1af85850d4a 0x214c1398a6910c2))) (q (q (w 0x9fc0f280d5019e 0xd7c3528a8a80ef 0x191c7508bb48143 0x17f436441118be2) (w 0x4442e28866842b 0x52212c8630223 0x54c0648093090a 0x331c3ea81230786)) (q (w 0x119c212822f16da 0x10c08c815b0ffa 0x21ac5e78e59007a 0x12dc29984210142) (w 0x29a44308077124e 0x161413f846f10ba 0x79406780d50196 0x1de024885304e6)))))) (q (q (q (q (q (w 0xf8c1e1c38f091d 0x14dc29a87211a12 0x46449384b70086 0x218c03b815f0ece) (w 0x11bc0f280d5019e 0x2044389407784fe 0x139c200839302b6 0x124424989391b76)) (q (w 0x249c2378cef0842 0xcdc59941e581ee 0x21ac6148df7084b 0x217432f80a104da) (w 0xf8c71684e109d2 0xebc2db88ad0e2e 0x33bc21085850afe 0x32c07b892708de))) (q (q (w 0x218c0f280cf01aa 0x108472c471380ee 0x3dc493846f19de 0x218c0f280cf01aa) (w 0x21aa399c71300ee 0xd9442e80a10222 0xabc456815f02b6 0x2044026865b0232)) (q (w 0x1c4c43087331b56 0x108443181e50196 0x1dc07b8cef124e 0x221a03bc58508de) (w 0x2e02050c8a5112e 0x24da088c6a10692 0x1b9c09384671b3e 0x1bfc4de81550af2)))) (q (q (q (w 0x22ca0f2c0490a9a 0x446486889d0222 0x1c4e28a852516cd 0x26243de84210ee5) (w 0x124c20084e70a1a 0x3422399c46f0922 0x14dc08a87679d4e 0x1dc623784910ac2)) (q (w 0x21aa4c4c7850675 0x3424280885d1366 0x13ec1c98ea711fa 0x9fc23784910926) (w 0x19ac07a80f110c6 0x2e0435088610afe 0x23f642980ed0692 0x23f4065831f1779))) (q (q (w 0x21842bf83ab115a 0xd245c086610d42 0x11bc49384b301da 0x23f6429807710aa) (w 0x33241a48cc719c5 0x161418f8b1701c6 0x1dc42a88530586 0x11bc24884fb0a66)) (q (w 0x290458c49b391fa 0x4e427d82f70e1a 0xa543748177162e 0xbde0248585063e) (w 0x21745cb8bc910cd 0xc7c14a817705ee 0x26cc0658be110d6 0x214c16188fd0a66))))) (q (q (q (q (w 0xbde03b88551036 0x10041c988111231 0x12442498dbb09ce 0x249c2378cef0842) (w 0x289453046e981ee 0x2adc0cb876903d2 0xdfc37382210c36 0x994136834f0dfe)) (q (w 0x14d4274885d0cbe 0xebc45683e30e3a 0x206c431857f0b6e 0x14cc2378cef0842) (w 0x22b602480f7124e 0x1c242938db71a35 0x1f3e1a787ce91fb 0x8bc64d49198a66))) (q (q (w 0x1b9c1bf88670c36 0x206c34c86ff184a 0x219c2828a789367 0x1a644d98c2510ba) (w 0x13432b82af0666 0x108440d8e591b56 0x21ac299846f19de 0x33c45688611232)) (q (w 0x249c43186e901aa 0x215417b831f01ee 0x9cc6c1407780ee 0x22b635686c885ef) (w 0x243a17bc2f7110d 0x169432f49198c82 0x34242828bee9367 0x100465e4a4189f6)))) (q (q (q (w 0x54c09680ae94c3 0x1ff46648ce1011a 0x79c1a8883082a7 0x5040c6812500fe) (w 0x1f521a8c29d027a 0x48c66483171a06 0x21140aa81b1035a 0x206c1ad8d830a9a)) (q (w 0x3b403b885f0d1e 0x249c07b885304e6 0x32f2418c04910ba 0x57c4184a69803e) (w 0x3c407a8a690236 0x124c2008077124e 0x32f2418c46f0922 0x1244249840100ee))) (q (q (w 0x2a2e07a80f108de 0x9cc347881b06a1 0xd5c57343518092 0x119c0a98351062e) (w 0x7c08d815b0ffa 0x3dc4298a8b0032 0x1dc42f881b01da 0x11bc24884fb0926)) (q (w 0x54e02488310a66 0x45c210801f1615 0x7c08d4351896e 0x12443b885611517) (w 0x21723b8c46f0926 0x139c1a8877102a6 0x100443180771062 0x54e23784910926)))))))))) (q (q (q (q (w 0x79c418c12502a1 0x2924664821b00aa 0x2ef41a48b77056e 0x3b407b88530586) (w 0x12418f868f1036 0x249c27383508437 0x11bc24884930802 0x54c42a821b06a3)) (q (w 0x54e03b885f10c6 0x9cc42f85c11089 0x14e210dc85310ba 0x86a422c3d707b2) (w 0x301c2b6421b81da 0x14dc7168a499a12 0x3a9c38b821b1466 0x11bc07b80f5021e))) (q (q (w 0x33c06a807710c6 0x1704430421b82a6 0x32f4555c3af1547 0x1c546e94abd90be) (w 0x2aae5558ad98842 0x249c42f8abd07b2 0x191a58bc46f096e 0x1dc58b4b77847a)) (q (w 0x86c0a980cf01aa 0x10844318dd4962f 0x10ea5c0c4e1096e 0x186c04a801108ae) (w 0x21c32087d503ce 0x219c0938123024a 0x634483813d0282 0x21ac1968baf031e)))) (q (w 0xfe428483fd080a 0x2c5c24784fb1702 0x1a3c40d86a510ba 0x54c065807710be) (w 0x12dc1d489270a66 0x241e024846f0436 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(6,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(21,936845489248256133),(27,7342691439533838475398),(36,235),(43,999908531435126919),(46,131404995559591),(59,6678478025947488116821),(69,1842018980395655174),(77,113260906021007),(80,1139516265283977270),(97,1153045214564884688),(104,463926292795531271),(136,76169005032684441536299062),(148,1126021967399051411),(149,9224227824150620029075),(169,6678478025946548576276),(178,8892384591956030169250),(179,139104194404535),(180,9445818439364708327593),(181,4612122914324513988628),(182,1031430430090764457),(190,1315079681447600132),(191,1315106069726666756),(200,810740302977540228),(201,1153060608130326709),(205,1324087980348203014),(206,1324114368627269638),(207,1324114369164140550),(212,1031445275242807444),(217,105014636109975),(218,1035923583082487942),(219,1153045214430691543),(221,563017029469773901),(223,1842001937495810054),(224,8855504633851362640020),(233,1806001728584532012),(237,8892402629996791333040),(240,1010196855158192876377390923853),(242,1013430875390984342),(254,9002839869819446468756),(258,130306893258900),(266,563017030409093165),(269,6678478025946548576279),(277,131957436235919),(283,18611342099260499994968267783582130222),(297,8892384591956164354210),(298,8892384585358490484881),(305,1112492474403037348),(312,98414478770258),(327,262470492332660276116754890770),(328,131957302001805),(330,846777897163456660),(335,77380587377133459514605716),(340,2150175607069896729350563697115180),(347,855785096552431766),(351,101167217877125),(373,155037179830299),(375,5192923331761572821935160869372066),(377,9298023808193998979227),(379,7084364967106553839670),(395,1053946228801650850),(396,9335106447525834768546),(397,1139539361270186146),(412,1153045214564941969),(414,1080994217999442092),(418,1053948428495978658),(422,9335106449725059424418),(424,3911160151423622234132),(425,1053947328447479970),(441,633896029395852146904256495761),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(470,563012083211083856),(481,454914145604223053),(482,1035945575865442438),(484,292766964148076561),(497,1837526928123871308),(499,923326993851793540),(501,936828446616649861),(502,932334193106534532),(504,1013431976379195575),(505,986377388634980484),(506,32040297616812779986280454),(507,119860593524899),(530,2150190453282243775554243214229508),(550,3800484178484821090336),(554,9445818456959310561487),(561,1085480221950484616),(565,9335137992517187502225),(572,27204004159657834113449988),(591,990910679573102740),(595,9261364524272049627284),(608,999917878962077846),(611,14497276039),(622,37480611550193828399530060),(627,52232909922324),(635,1153045214363582619),(669,1837520880809984078),(704,213861857525859),(705,15436906723),(708,37782953708079925550268453),(718,9445872510600803426485),(728,508960089911697440),(729,1085498367181308087),(730,74357719556396108056346774),(731,15089900570890291265540),(732,9445872513900344942780),(735,140752589652184),(750,563003284902903825),(755,508950742586228783),(756,14647106637931078631428),(757,56630687752199),(758,56631426015279),(768,13429734148748914294828),(769,37480832969667857997201452),(770,13429788191944442740780),(776,73752924623204367514050724),(778,1135039063399366828),(779,1080994217999302828),(780,1135039063399170220),(784,1648379043718676558),(785,1648379043718479918),(786,1648378493358686254),(794,1080995317645164718),(805,626472017708693310749634175138),(806,55531511914501),(807,508950742452011053),(818,1022438075987951764),(851,139104932790456),(855,1819522427433730106),(863,563009333827764284),(875,1153060608667254972),(877,46733271146546),(883,140753462083774),(884,3911164655023249874964),(896,1139547611097309365),(904,213856219611140),(905,1013431426019229760),(906,216055242866692),(907,218254266122244),(908,414377898519330836),(909,1751958533056086060),(910,222652312633348),(911,3318039),(912,224851335888900),(913,139104396042423),(916,3252489),(917,62128782958640),(918,3318025),(919,3350793),(921,307041169819196847799406854148),(923,3099287203109908037636),(924,3350805),(925,3173083187703512612868),(926,139104663568468),(927,3350807),(930,3318043),(931,3350811),(932,3350817),(934,3219749),(935,3252517),(937,3350821),(938,3186983),(940,3252519),(941,3285287),(943,3350823),(944,1769972931565568044),(945,14646976032994075500562),(946,1783483730447679532),(947,262472608211112530648137654276),(948,1819512527466643500),(949,1842030525603495980),(952,3911146645022921367572),(953,1751958535203831884),(954,14905230450026009223186),(955,1769972933713313868),(956,1806001730732277836),(958,3219773),(961,3350845),(966,3350847),(967,62126769553425),(969,1013431976714739920),(970,3252549),(971,3285317),(972,3318085),(975,3252551),(976,3318087),(978,1824016129241759820),(979,563003285574426644),(980,1783483732595425356),(981,224307217989731),(982,222108194734179),(983,1801508028924248122),(985,2292187139941694766760776815820844),(986,3318097),(988,1837536825943212090),(989,3187039),(994,3285359),(998,3318111),(999,139103724880065),(1001,80273342496875),(1002,92368775725188),(1003,1026900988382969956),(1004,1643872141999194156),(1006,33853944789819434383802372),(1010,954843394345042004),(1011,864771401797632064),(1014,1134987379439861884),(1015,1080944183911415920),(1016,963850593599782998),(1017,819735405523927094),(1018,1035908187637710950),(1019,1008886589873487968),(1020,936844941103079560),(1021,9445872477612233072813),(1026,106115154387079),(1032,47832446869511),(1036,9445872508950931800237),(1038,9445872513900143747265),(1040,1153045214430691535),(1042,12839492372788973043793),(1044,810728206269186100),(1045,70730683699002957085638806),(1046,1135039063399309484),(1048,104466155225230),(1050,1153054010859290837),(1052,563012081533165616),(1054,62128648724528),(1056,1126004373065261239),(1058,192420978090061),(1059,9445602264933595553961),(1062,123706870472837),(1067,76473192036146037067686053),(1074,9335178535360469409973),(1080,633901773380122492105926131862),(1087,170158797719304950284180501543437207773190),(1092,54429382639636),(1099,16980385975),(1103,604183958513249628683049336892),(1110,68726724984891),(1114,9335065928322052685958),(1115,262461424171356899302904479748),(1116,1117012568181407864),(1117,77380587633871627382128813),(1118,633901773896676373164203933900),(1119,633901773527669425848832401556),(1120,32989040254996),(1121,70728949673531531723030678),(1122,1116972980930379896),(1123,250093509938992619872183500836),(1129,110620845065367270690504742),(1137,8275532635339926829492671884132356),(1144,441403896880578610),(1150,76472970819354881758298260),(1155,58035117819528147538468949),(1160,9740173623036968222724),(1162,9150454357554480742416),(1164,1080924390957080656),(1168,463924093772251215),(1169,9076653868811761819798),(1170,846777897163497605),(1171,51682885672982),(1172,68725181653069),(1173,46733271162933),(1174,1108004270019068111),(1175,972895731106570438),(1176,46732801212438),(1177,508942496181780497),(1178,30225359338372845508116486),(1179,131401304367238),(1180,47832447057940),(1181,140753462083795),(1182,67624126308374),(1183,51682885394454),(1184,633901773121827542679561085076),(1185,34088551882774),(1186,139104932954332),(1187,1153060608667254997),(1188,50583374045204),(1189,999917878962176150),(1190,123709488226454),(1191,9002984002601855647877),(1192,972894631594729605),(1193,495452589698629654),(1194,495452590168531014),(1195,134702322122872),(1196,60480052568134),(1197,1139544860908855484),(1198,141295566651456),(1199,3911137635074820390988),(1200,1139544862318362812),(1201,139102986444981),(1202,123709823844545),(1203,98967388880948),(1204,12080578612),(1205,1139534415548293293),(1206,1153058960070918337),(1207,54432134520902),(1208,101167352037526),(1209,12214796342),(1210,101167352135830),(1211,12885721152),(1212,7932955736791659724950),(1213,7084378484498277859351),(1214,30240126828564),(1215,9335174032859279851704),(1216,9003024536647971258573),(1217,68725584339004),(1218,1153060609204256956),(1219,101167352160406),(1220,1765446242529656878),(1221,122060287959175),(1222,123156644692064),(1223,123709487759495),(1224,1139544861244620988),(1225,9113790554088039424148),(1226,8633945523490613698722),(1227,990910679573176468),(1228,9445818439364976746665),(1229,76473782561661419192287373),(1230,828762948495523990),(1231,9445872508951536042172),(1232,139104663273524),(1233,32039854985043497118449708),(1234,1085498914319466658),(1235,7932928714643804070023),(1236,1098981675520925843),(1237,77380144655278989490192553),(1238,968383332164452484),(1239,6936804533563641110676),(1240,9445872513898734330044),(1241,4501469469831491633191),(1242,140750441873584),(1243,9003024538847128756372),(1244,855785096552530070),(1245,7859141737249454235781),(1246,123708011364494),(1247,9334876759545986842757),(1248,59848580340445931772117127),(1249,1153060609606779061),(1250,5192923329947815094563755007525026),(1251,9335151500566686482580),(1252,9003002018649834406021),(1253,247727117905764357),(1254,1153060609002676412),(1255,14295687315),(1256,117110270509203),(1257,1139511873076895892),(1258,7010591510958125162646),(1259,626473226745130336672335659056),(1260,9003002016999425859732),(1261,604181237950540163048856125588),(1262,69219120699700039325655188),(1263,118210453495989),(1264,950360688727212182),(1265,828762948696850582),(1266,46733808001044),(1267,1121530462130938040),(1268,140752589619408),(1269,1013431976714764493),(1270,1153060609606820021),(1271,563012082606932016),(1272,9445818439365110988969),(1273,968375085894385718),(1274,563012082607030332),(1275,74357940935342691024781490),(1276,118761551667348),(1277,1153060609338491102),(1278,17614360265099242864738250831928803332),(1279,138554573168781),(1280,2150175607069896720310375804878852),(1281,9002970490152766570589),(1282,1108016365116571827),(1283,32989040255012),(1284,12839492374438441771084),(1285,563012082606768164),(1286,16980336855),(1287,139104932954300),(1288,463901001477644326),(1289,34088551882790),(1290,4990076947966431863398354908266644),(1291,1139511873076895891),(1292,579413369151215735964855189654),(1293,1139511873076895877),(1294,76473634987712128990462130),(1295,53332622934081),(1296,8855464076159572877366),(1297,563003284097843253),(1298,138000387637410),(1299,562985691106377760),(1300,136903761657940),(1301,563017031214440493),(1302,9445786914167316676770),(1303,508960090515308561),(1304,122058542899350),(1305,119687567288492761461465120),(1306,563000536660975669),(1307,10133700628),(1308,563017029805252677),(1309,32038674276312695781498884),(1310,9445602261634725052591),(1311,9002857885867559002276),(1312,123317111758947155528237120),(1313,120958897053836),(1314,46732935602212),(1315,7121298999747529744529),(1316,1010191112170141293344006447136),(1317,67623992074260),(1318,67625669853237),(1319,7084360464604760604757),(1320,563009333223923732),(1321,67627213692996),(1322,8633945525140149616802),(1323,563000536661000252),(1324,1126021967399051474),(1325,14765744338),(1326,46732801359908),(1327,1126004373065261234),(1328,3689767687441614946308),(1329,1121500773102297223),(1330,122058542596243),(1331,869299194036617277),(1332,3689691126247949672454),(1333,1121517267924459668),(1334,1040437078246555702),(1335,9224227824150620070042),(1336,10134659104),(1337,1153060609338491070),(1338,30240126844950),(1339,391851654179504150),(1340,563017031214735452),(1341,1841981044291584004),(1342,29139205685253),(1343,120958896734355),(1344,563000534983155732),(1345,75566940623001156706558099),(1346,135255903944891),(1347,120960977436820),(1348,81919790981202),(1349,37935298805765),(1350,563017031214342189),(1351,123709823836368),(1352,59380406312996),(1353,77379886400858658551644305),(1354,77379886400860857776226449),(1355,604186074244114431924260602004),(1356,604171565363247488111751913494),(1357,122059683651738),(1358,936845491261546632),(1359,9445854497301537136824),(1360,990895283725566097),(1361,15369306214),(1362,633897844481704544926036197520),(1363,1040455223679320279),(1364,972895730301067411),(1365,4645087776107157372353191642021892),(1366,869298644079460476),(1367,9002857885867424759829),(1368,1053948428361777314),(1369,1076487316615069748),(1370,1153058960070942910),(1371,60480052568102),(1372,9076694401758298259591),(1373,828761847171096613),(1374,415978079555453919529908977668),(1375,569516195697485668369336287366),(1376,1121518367436087446),(1377,77379886400858658685976738),(1378,1153045214430691533),(1379,1153060607929024717),(1380,626468994951359375908892221589),(1381,77380144839928223479824546),(1382,1153045214162247888),(1383,563017031214735420),(1384,77380513828852892930859183),(1385,563003286044188704),(1386,8781474434586324025489),(1387,139103590424749),(1388,29017724957488105341894660),(1389,9002857885867424759941),(1390,869295895434641574),(1391,139104396042430),(1392,1022418282630906004),(1393,9445800442560801079501),(1394,1013428677844189334),(1395,999903582626168977),(1396,114361021636743),(1397,1031425481885761669),(1398,9076874545743393079471),(1399,9445872477612367298735),(1400,106115154485398),(1401,1013428677844287638),(1402,1126035161672564847),(1403,1126035161671917631),(1404,56631627399206),(1405,1071978770998018193),(1406,9003024538846994514068),(1407,609136019573626447386241253544),(1408,9335065929974743187604),(1409,9335106449725394895010),(1410,1747442840008957956),(1411,77380329338910101019656354),(1412,9445840973301669093398),(1413,32040223973969267557703684),(1414,37783101318059662709923844),(1415,125908847091925),(1416,77380587570812985120686244),(1417,77380329307384902554321058),(1418,8412706192894945697940),(1420,563009333827960868),(1421,32039670540121858879045636),(1422,1080994217999302821),(1423,633901773785977887723682726069),(1424,382843355748802580),(1425,1153060609338359998),(1426,8633945523490613641361),(1427,218256749289476),(1428,15053052129185513554001),(1429,7822234720708013883476),(1430,508967237811044429),(1431,137451571470517),(1432,633901773306150851733557100689),(1433,262474420455999682290085052420),(1434,7584178224),(1435,968371786755506323),(1436,14429888659),(1437,604171565363247440832281976853),(1438,307043285955912527111399260236),(1439,490942942623146004),(1440,34088551628819),(1441,4161200147),(1442,81919321194564),(1443,15053043121986124595276),(1444,53332421550148),(1445,1085491220020134095),(1446,77380587588827933520355534),(1447,47833453936695),(1448,37480611392548597437677612),(1449,999903580948406407),(1450,16980304065),(1451,1139531666433941652),(1452,120960709206197),(1453,9003002018649834406069),(1454,1139547611298635964),(1455,118761685926095),(1456,1139529467276443853),(1457,9335169512216416657528),(1458,8117540287063797440645),(1459,981897982156210240),(1460,936845489248206981),(1461,936845489248239749),(1462,114361021636741),(1463,1139545960554700990),(1464,121501739794452),(1465,130299712094288),(1466,140750441906352),(1467,508966136890007569),(1468,932341889620869256),(1469,8634058123376835305605),(1470,792728651904958600),(1471,792728651904909447),(1473,508960090381459488),(1474,7584178256),(1475,990910129817288885),(1476,508966137896763471),(1477,563012082607079492),(1478,563003285440167968),(1479,16912310332),(1480,14314961665113761153068),(1481,37782916774043436552929324),(1482,869298094525046960),(1483,4612194980717128228900),(1484,2150158270771006109236278386393132),(1485,3910998008641286946860),(1487,8389484636),(1488,549493036112371767),(1489,972895730905170070),(1490,68725651243067),(1491,1126030763626258622),(1492,9150521906049252991096),(1494,1117010915222388856),(1495,614092011044941609281114112148),(1496,37480832969669508069965873),(1497,132504104698032),(1499,33853834064321745236099088),(1500,127008492937429),(1501,3099395315889445421062),(1502,9002880406064719110292),(1503,1108007568553975958),(1504,1139545961830138078),(1505,140754468716727),(1506,7181475876),(1507,1139543211775811774),(1508,8892330548760434614434),(1509,30239858483222),(1510,68725651152941),(1511,68726255427661),(1512,68725651284027),(1513,68726255394893),(1514,56631425687559),(1515,56631627227183),(1516,59380540940324),(1517,262473817100029646078455365636),(1519,463924644199129120),(1520,1139516820879220884),(1521,5435883867156147364742822828769284),(1523,59380540940356),(1524,1139516820879220900),(1525,2515281262251981704483687591100420),(1526,77380587498732848476881044),(1527,990891432146198592),(1528,141304223629376),(1529,3431436709216217350150),(1530,141295566585920),(1532,1153054011261960382),(1533,10773353456489376153604),(1534,56631627014151),(1535,68726255132717),(1536,108312969494662),(1538,1026940575633997924),(1540,623997346814183088106639982782),(1541,9003002017000365523125),(1542,132504104698001),(1544,90716957876292),(1546,7181475908),(1547,9445872511701120458959),(1548,76473450475217251800096930),(1549,9002857885867424514099),(1550,8154397726069541183630),(1551,1085481321462112396),(1552,1139543211641372853),(1553,70730204196258027511496836),(1554,9076883573834039918754),(1555,277331515939669833294834925612),(1556,170161456337568176345753887287366488571910),(1557,139104395632813),(1558,981902380337037398),(1559,1801474489457229870),(1560,972895731106373767),(1561,9150670546281929171064),(1562,9076798001594171441302),(1563,50583642480708),(1564,1139547059999326328),(1565,626471413061316077540284399778),(1566,1468220762757849127),(1567,140753462083777),(1568,117110941868213),(1569,9445818439365111021713),(1570,633901773822875873974379053176),(1571,53332488609824),(1572,76473450475233196329312418),(1573,5192923331761462141452026243301538),(1574,633899657944405608341880348834),(1575,1031448024491663570),(1576,118209849516210),(1577,1126036810940031166),(1580,1098981675520925859),(1581,9261364504478491115668),(1582,123709823836367),(1583,9297978721614351212598),(1584,4612194980717128228932),(1585,869295895300309140),(1586,1098984424299995299),(1587,1080983771162443888),(1588,118211795656837),(1589,68726725247067),(1590,563012080190726176),(1591,77380476935390587122335950),(1592,999917878961954951),(1593,118209849516213),(1594,1153060609002741965),(1595,1085481871150817420),(1596,1153058960071073967),(1597,70730019589193056174588066),(1598,792713258406576263),(1599,463906499438460975),(1600,1842000837849948164),(1601,463901001544548359),(1602,2150190451166623604740542028726276),(1603,56631426162767),(1604,62871226962398830050476096),(1605,7084310912915574169664),(1606,74355948497810652570968233),(1607,120411020517574),(1608,139104396026037),(1609,563017030878896181),(1610,1153045214564909263),(1611,140752589619407),(1612,9187451443338951557268),(1614,77380587579822930671272098),(1615,76473782561672966145056988),(1616,9335065929974743072916),(1617,9445872513900143747292),(1619,563012082606833724),(1620,4612235513113438953532),(1622,4612194980715181908021),(1623,4612194980716792520757),(1624,1139545961628442814),(1625,855780146803818641),(1626,508960090381090833),(1627,8855513613009849483408),(1628,1837528577726980174),(1629,8449455563656138211476),(1630,3689691126247949647876),(1631,604183654732200676539210301572),(1632,936845491127328904),(1633,869299194036617389),(1634,564557484216872358152156381316),(1635,100616589467780),(1636,99517077823622),(1637,959366237707739270),(1638,9445786914167316562065),(1639,16980287681),(1640,97314363261036),(1641,50583239802933),(1642,1153027619828441264),(1643,9445786930110839324834),(1644,139104932839614),(1645,633896030465745288230809731234),(1646,579414276066963901516975718545),(1647,136348636741648),(1650,436899747497435168),(1651,563003285842878496),(1652,563000535318634528),(1653,1153054010859307223),(1654,1116972981131706488),(1655,47834259308599),(1656,9187469459386929922181),(1657,53330676203540),(1658,549493036112338997),(1659,1153054010657718447),(1660,1153043563149648022),(1661,9445818456959444811991),(1662,120960776315013),(1663,73752924452054386326446228),(1664,1013431976714764433),(1666,1153058959735447774),(1667,441397847553171511),(1668,15053020599040051159118),(1669,1153054010859184318),(1670,132506252411088),(1671,1031443076219551892),(1672,1153060608667254977),(1673,1031430429688012948),(1674,140753462108350),(1675,140753663287486),(1676,1139548160517644476),(1677,77380587588826833874288788),(1678,140754468741301),(1679,123709488251030),(1680,77380587633871627650441309),(1681,139104731668655),(1682,454892702778163205),(1683,9002984002601856114836),(1685,131398552535110),(1686,9076798002144061571207),(1687,1080994217999245484),(1688,1121518367436087431),(1689,562996687028019253),(1690,9076798001593970114695),(1691,139102651064525),(1692,62128917299217),(1693,118761685901447),(1694,73751411805529543261102228),(1695,9002857884217955917972),(1696,1139548158973935725),(1697,15101255815),(1698,990898033041555604),(1699,140752589652176),(1700,73752924434039987816964244),(1701,1031445275444158612),(1702,9003002018649833898131),(1703,77380144857966262831538351),(1704,1139545961628704990),(1705,123709823844559),(1706,140751515803838),(1707,990904630581084305),(1708,1013431976446263501),(1709,1153058410180829368),(1710,562985691106394148),(1712,936861434247258248),(1713,140754468692149),(1714,139104395911343),(1715,563003285440184388),(1716,1108005919353659542),(1717,9076798003793396162710),(1718,7932955736241568268438),(1719,139104396026076),(1720,1648379043718479911),(1721,137454927200439),(1722,1107986675685277862),(1723,1139534415213011140),(1724,139104060448981),(1725,98410317651988),(1726,8449437547608159846548),(1727,8449437548707872800916),(1729,100617260679318),(1730,9002857885317668872340),(1731,1031424932129874068),(1732,9335151479123860553876),(1733,7969930297429825036421),(1734,68726725238869),(1735,423386197419933718),(1736,981901280825409620),(1737,8523251547150365376678),(1738,47834460635158),(1739,1153060606586691772),(1740,10847149439983603335174),(1741,959359089606967428),(1742,139103322136766),(1743,1053966022494265479),(1744,51682885484599),(1746,1080985420899663984),(1747,1837536825943253050),(1748,563000534513369133),(1749,391858251249369095),(1750,1468229559052197894),(1751,5839044627),(1752,74356059178275094828277929),(1753,122601385639958),(1755,1153054010859307228),(1756,75566940595959759276490774),(1757,47832446959624),(1758,9002961468658854166676),(1759,9224471039422762508466),(1760,42540427933790804778689814218281549996),(1761,9335151503865019818162),(1762,125908511531156),(1763,76473782561602588071436305),(1764,9445818456959444811989),(1765,139104060408001),(1766,3099395315890183536646),(1767,51682885648403),(1770,3911142141423495266380),(1771,508962289807368260),(1772,999919528229519510),(1774,20771337617170998147547140217255280644),(1775,47832447107091),(1777,563012082741321764),(1778,9224480049371601682607),(1779,981897982155816976),(1780,139104932970718),(1782,869295344739205270),(1783,62127776063527),(1784,140752589652175),(1785,1153058960070942913),(1786,1040437629077045417),(1787,563017029805154349),(1788,35738154803217),(1789,999917878961578119),(1790,2292174759029960170999003052621860),(1791,7969952820925654245509),(1793,46733271195701),(1794,8634089656273022886021),(1796,53332622811168),(1797,3763342978061292322820),(1798,1571814550109012044),(1799,307041169708493863709477290060),(1800,32038674249289996760563716),(1801,1992455546985175367684),(1802,1747451633954234372),(1803,5132071146352543551684886922543254),(1804,81073589989720068),(1806,1008926177124515936),(1807,32039854985043494433767428),(1808,60480052158502),(1809,495452587550883862),(1810,999917878961954963),(1812,32040076413534074370113612),(1813,9002857885317668872356),(1814,14610298741271156154444),(1815,619044377362300580600430821538),(1816,8117540287063663362181),(1817,7859137233649826865285),(1818,8117526774614708363397),(1819,90713736257556),(1820,47832917008437),(1822,563003285440184340),(1823,32040297760945562395926534),(1824,279807396018245097444260397102),(1826,2535581007852476998544657566089262),(1827,3099395315891592929286),(1830,8449599694789077630998),(1831,53332488618001),(1832,62128917282833),(1835,51682885427238),(1836,3763487110841554223108),(1837,17614360175956980680733000241349042180),(1838,549493036447842323),(1839,423386199232012307),(1840,1139541563112169662),(1841,121502545084448),(1842,2150190451166623618253540068524053),(1843,1315079681447600149),(1846,9335065929974877429893),(1848,262470492037476325643882905604),(1850,55531914371117),(1851,15089914069593136472110),(1852,120958896783493),(1853,9076901570639759335590),(1854,563003285440045109),(1855,53330676531248),(1856,32989308690468),(1857,123709488275664),(1858,14942326625993236824068),(1859,68725584339012),(1861,463926292795146247),(1862,46733808074805),(1864,15089936610131060293671),(1866,1013431976714756304),(1867,1013430876733210772),(1869,51682885673015),(1872,68726725271643),(1873,423388948346871841),(1874,123315045795675641727402016),(1875,224855966539780),(1877,68726724976693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c3908a4907c5 0x241c0af85350232 0x33c06a886310aa 0x11bc25b842102a6) (w 0x2af2483c21b124e 0x11bc25b80cf01aa 0x29260a980770436 0xa74091818f0fa9)) (q (w 0x1c8401e8dab04ca 0x13ec2708d4507c6 0x3544318a49091e 0x11bc25b8421019e) (w 0x2ef4429821b124e 0x1a3c0a980cb063e 0x2926483807710be 0x12dc06780d51555))) (q (q (w 0x217c10d892708de 0x29241ec815300ee 0xe5c2b0848e9493 0x1e5438b80430232) (w 0xdfa555c46f1c5a 0x2b5c59886e7196e 0xd3c18f86f31922 0x71c19d4abd8092)) (q (w 0x1c743c287810616 0x1ab449e8dab0e2a 0x21ac0dd86cf0cae 0x140c2478403157a) (w 0x2ef44298a491556 0x14cc483835f063e 0x33c10d8927096e 0x1a3c0a980cb01aa)))) (q (q (q (w 0x1dc431881b10be 0xa3203bc46f04fe 0x225c43b41538d8a 0xf8a10dc86d110a) (w 0x74c3bf49078a02 0x1c743ba477f861a 0x23f619388fc8eeb 0x29266128323160d)) (q (w 0x2aae07a80f11979 0xa3255ec15f0ad9 0xa2258bc30302f2 0x25d44358265060a) (w 0x215416e8b31912e 0x214c076885101ae 0x1a9403b892701ee 0x124427d81e49703))) (q (q (w 0x3b4237885101ae 0x214c42e8b810692 0x2e0603b892701ee 0x45c08a80431221) (w 0x24463978ea7096e 0x108425b80ed1661 0x1ba4429891107c6 0x124c20088630726)) (q (w 0x139c42e846f0922 0x1a9442a82dd1702 0x244603b885101ae 0x3b407b8b3110a5) (w 0x215416e891106a2 0x214406b885d10c6 0x15e2488c6a500ee 0x2e762bb8b3187a6))))) (q (q (q (q (w 0x2e0429989110dfe 0x35c24884fb10ba 0x244603b846f10a2 0x219a519c15f1465) (w 0x372c56f85ef0c82 0x108c51988550692 0x1e8c68488611b5a 0xe4c753871713fa)) (q (w 0x13f4249840109f6 0x1244282886b0966 0x214c07a80f108de 0x24443b8892701ee) (w 0x1dc431885101ae 0x215417d895a9467 0x46c014815f051a 0x217c5348aab0d0e))) (q (q (w 0x21ac07880f51466 0x24443b88505124e 0x124424984fb0802 0x1dc428886301ae) (w 0xc1c10a407788de 0x24463788d1c842b 0x2ada519c6fb1b6d 0x116c6334aab842e)) (q (w 0x7961a781e49703 0xe0a5d5c2ff1159 0x79a5dac3210e12 0xaf41a0834702e2) (w 0x27b25dec0490576 0x1ac44478bdd8de2 0x17942f1865e97cb 0x106c211864097ef)))) (q (q (q (w 0x301e046805e9807 0x303e448889711d5 0x14343e08797072d 0xeac2c047978802) (w 0x197c1cb8b0b0f22 0x160620087970d86 0x221a3c8c69d0581 0xc047404797864e)) (q (w 0x28261eb8a088f83 0x29862488a610925 0x1ee627282e70f71 0x21f2609c2ed0cbd) (w 0x20744404bef97de 0x22bc2e288a8903b 0x1a741a98b22984b 0x1b4442488990c1e))) (q (q (w 0x12434386b11946 0x1bc437788f298ab 0x2f0a62acc5518af 0x38dc5884c918dde) (w 0xbec71b4c9b85f6 0x181c64d899e994b 0x32ae5e1888e9937 0x64241ec83d09b9)) (q (w 0x20f2019c59f0066 0x2dba0c8c72b09c2 0x15da41ec69d0696 0x5c415c4cb78a4e) (w 0x1bc44524ce182e6 0x2f0c4434ce38de6 0x347607c80be9a07 0x34a634e834b0dc9)))))) (q (q (q (q (q (w 0x14dc47b8ce31955 0x1e643a84cab8a66 0x1ac46944d45872e 0x21bc379886d10de) (w 0x1a643178d509abf 0x2d0607c8b409b03 0xd126d1c0271cb1 0x1240f343458092)) (q (w 0x21c6024887083cf 0x20aa42bc04910ad 0x12450a482b8092 0x28b60248a2c942b) (w 0xc5a18dc0490635 0x12452a43178092 0x2ac60248ab094ab 0x2b2a561c0491585))) (q (q (w 0x1241a94acb8092 0x2a560248a9486a7 0xc62581c0491605 0x12458943198092) (w 0x230e02488c29627 0xdca006c0490019 0x1244e243738092 0x2c960248b24938b)) (q (w 0x52008c0490021 0x12462440158092 0x312e0248c4a9893 0x31325bdc04916f5) (w 0x12463d4c4d8092 0x2a4e0248a9298f7 0x592129c04904a5 0x12460c41658092)))) (q (q (q (w 0xd36024834c9833 0x336a611c0491845 0x12466e4cdb8092 0x33360248ccc99bb) (w 0xbba66bc04919ad 0x12464e42ef8092 0x26560248994993b 0x367a12ac04904a9)) (q (w 0x12461d4d9f8092 0x36d60248e049877 0x192a6e5c0491c5d 0x12450c464b8092) (w 0x1260248e169433 0x1f3e43787cf10f5 0x2ab26e8cb9f122d 0xd3c373837d0c5e))) (q (q (w 0x1ab45d04aad8dfe 0x223c5e488f29743 0x376e00688289ba7 0x37526f0c105056d) (w 0xcdc3b44deb8842 0x2c6455d86ce9c03 0x21dc6e988a49577 0x189c44c4dd3906e)) (q (w 0x381e73a830a9c0b 0xdf25c8c71b1721 0x2ab44864e17863e 0x357c4424aad91ee) (w 0x105410286169abf 0x386e0a08c210db2 0x1b44232845b0c2d 0x1bc4358896b0ae6))))) (q (q (q (q (w 0x2acc43d496b8d16 0x389e00a87ec9567 0xcb4358868b1c35 0xe3c2db83e29c37) (w 0x1934248848f019e 0x2f244844e2f88de 0x2f2644988a9107e 0xf5271bc2731be9)) (q (w 0xc7c6064e3b80ea 0x309471b88991002 0x7c40be4c259792 0x390e2f88b970d9e) (w 0x22cc44e8e371219 0x4640ae8c251c86 0x1c5c75384b70086 0xe3c3d483e30e9e))) (q (q (w 0x12442478e2f019e 0x9fc299846f0c9a 0x309603b85350a6e 0x5f432286030b21) (w 0x71c10682170d96 0x9b419d85631c0e 0x1e343c186570cb6 0x36ac15781190e9e)) (q (w 0x13402187a907c6 0x38bc677838f1c7e 0x3dc3b880d5091e 0x11bc29b8535184a) (w 0x109c4ac41c784fe 0x123c1c78dd50842 0xd3c70b460388de 0xbda612c2cf0dfe)))) (q (q (q (w 0x374c5e48c2514da 0x3b408883ad04fe 0x38dc70286e68223 0xd6c6c942f7869e) (w 0x12da702c2731b27 0x108420e84270222 0x180c247838f1baa 0x66a088c53308de)) (q (w 0x1c743ba875d039a 0x15fc4ac85ab075e 0x84c74587749c2f 0x1fac70b8623039a) (w 0x193424880bb0b6e 0x38de2bf846f0cbe 0x385e2bf8e170cbd 0x23da724c27f1c6d))) (q (q (w 0xd3c37386ff14f2 0x392c53c88b29c97 0x124405d8e170c36 0x15fc237865f0c9a) (w 0xbda70bc27f1c92 0xb1470242f78dfe 0x2f2417b888714da 0x2ab217bc27f1ba6)) (q (w 0xbdc53c88b3059e 0x4441ee84e91c2e 0x4460e380770a66 0xe041be83111329) (w 0x23da17bc34f0dfe 0xa8c5554311984a 0x1b342fe8b330ed2 0x1c74136877b1c0e))))))) (q (q (q (q (q (q (w 0x15fc1d7865f0e22 0x1bf447942a381ee 0x212452a46cd8dfe 0xe041be824304b2) (w 0x13415783330d9a 0xb3c18882a31cb2 0x33bc32680f704fe 0x1dee2378491019e)) (q (w 0x1dee3bd85d7115d 0x1dec53c83111165 0xe3c2108dd509d2 0x71c088848f19de) (w 0x1b3a088c07708de 0x1bf44f841c7850a 0x35c43688810592 0x38b43a78e428ef7))) (q (q (w 0x1dec4428d67071e 0xd3c3b880d701aa 0x1dee088807708de 0x196c1368e070d95) (w 0x38fc3c18dab0cae 0x2f3c6ca83e31c5e 0x1dc407b80d7110a 0x27c629a853708de)) (q (w 0x1dec43780d70ee1 0x2b723bdc11113e2 0x335c33a89f182e2 0xb2434e86ff156a) (w 0x252406b886d10ee 0x2aca536c077069e 0x13a43738a790546 0x21dc6ea834f0dfe)))) (q (q (q (w 0x33c1c78421110a 0x12442478cef01ae 0x14cc2378a6d0c9a 0x21ba151c77b0222) (w 0x27c4558477b99a6 0xdf437282430cea 0x1a741a586ff0702 0x35c43688770592)) (q (w 0x444151877a93e3 0x17c455d411188de 0x29b61338daa8547 0x3a846ea841d1711) (w 0x29b40454aab8be2 0xe0c18e8344955b 0xd141be431d8702 0x90c1268a551567))) (q (q (w 0x964516431d863a 0x295641b86cd11e6 0x23fa0e3c1c71631 0x2c2a55dc0cb1a26) (w 0x83c5c94b898b62 0x2c3441c8641179a 0x2e242b180271616 0x14d429b827f161b)) (q (w 0x2e262378d67004e 0x1bf42e7883b0639 0x1dc1678b891576 0x2aec68989029577) (w 0x11bc24880770196 0x344c4754abb8222 0x20ec3478c649713 0xb3c5c486ff063a))))) (q (q (q (q (w 0x1ab45c8431d8196 0x44418e80769713 0x2ac218ec9491576 0x9643738bb30c56) (w 0x391255dc34f0dfa 0x1b3c10486ad0806 0x2e4e17d8ab10d96 0x207c55d8b0d1101)) (q (w 0x35406b88851ace 0x14cc23785370a6a 0x446ed4b0d80ee 0x14cc55d4bc9802a) (w 0x260c5c94c25903e 0x9341a24b9385f6 0x211a689c37d0706 0x22045c98d13069e))) (q (q (w 0x123c6778421184a 0x221443b881f0dfe 0x14cc58689f101ae 0x11bc18e80770222) (w 0x35f441d431d9292 0x227a4f8c17302de 0xbec44f4b0d871a 0x227e347829515c2)) (q (w 0x446088831d12ed 0x286218ec187113d 0x1e5c1be489f86b6 0xc8460d4b93869e) (w 0x368c3e78dab0d16 0x3dc24784b71c5e 0x1ac4694846f1726 0x2e4e06780cb0de6)))) (q (q (q (w 0x2e4c1678e2f0f9d 0x14d44a480d700ee 0x1f3e29981110a6e 0xa7e3458c65053d) (w 0x1bcc14f881f19ad 0x23f443b429f8196 0xb3c14f48fd8196 0x161403b853311fa)) (q (w 0x4443e7894901ae 0x1f3e4ca8378853f 0x27c466b48fd868a 0x33425c9c6f3059e) (w 0x1b9c1bf85ef0c36 0x2074193834f0da6 0x35c5c988790d0e 0x1ac403b85330196))) (q (q (w 0x44414f89490de6 0x215c13a8994853f 0xc8462c82950532 0xc544ca481d8d16) (w 0x26aa42bc9b51a26 0x543ea49ab9832 0x26541c04b93801a 0x1bcc42b4c19868a)) (q (w 0x316437989aa90af 0x37024d5c68b0642 0x26544e2816d0d6a 0x2ed44cc82430ff6) (w 0x26520b6c68b0642 0xe0e1c1837d0682 0xc5458189951479 0x38bc45447fb8706)))))) (q (q (q (q (q (w 0x14dc29a85cb12ee 0x27b4452499990aa 0x11bc3bd899919c6 0x446088829f0d62) (w 0x33da14fcc791625 0x266618c877b86ba 0x346a51ec35d03cd 0x19843438d510c92)) (q (w 0x15e435886d50dae 0x2ed62e388928c93 0x16da4c9c6611325 0x306e237887b019e) (w 0x2f2a556c46f1559 0x2d041b7871701f6 0x33a43b44c25866e 0x30966128c6597a2))) (q (q (w 0xea63ccbd51b31 0x8341b54cf780f2 0x1b3a6b3cc6506e2 0x21b444e8d7d860a) (w 0x1b3c1b1893c9b47 0x10c25b4dab8376 0x33c75381190e42 0x22426e0c46f02be)) (q (w 0x36aa18ec89d063a 0x36ae237848f0806 0xa1a6e9c5d31205 0xb1403b4ddb8cae) (w 0x37041fd83e29c0b 0x11bc2478027157a 0x381e29b85351292 0x171c44c4e178222)))) (q (q (q (w 0x109472c4e2f9126 0x37dc5e888111852 0x3962614c46f096e 0xd8c157804d1666) (w 0x1da2599cc290232 0x8f419b83711cea 0x175c136891d0f1e 0x1c942bf80670cbe)) (q (w 0x1c4438e8a691cb2 0x33bc07b81191022 0x109621287648e4b 0x109411c85f50c8d) (w 0x197c38b844b04da 0x16dc2bf80d10f6e 0x172c2eb890d123a 0x33c392815b01ee))) (q (q (w 0x11bc2478949004e 0x175c44c44259ba6 0x1ede2108cee8e4b 0x161c2d2876b0f55) (w 0x2d046ef865f066e 0x1f3461247ab8176 0x3dc29c8dab0f92 0x123c1ec83d7004e)) (q (w 0x37dc59947c988de 0x10846ea84e91306 0x1f360678cef01ee 0xe5c55586031c5d) (w 0x108425b8ea70f36 0x11bc24780271baa 0x180e4a48e1700ee 0x2aac5108e371769))))) (q (q (q (q (w 0x2a5a5dace170b0a 0x2ed444881870d1e 0x3a844c185ef05f6 0x9fc30183dd09d2) (w 0x123c1c689490196 0x1eda301c07708de 0x1eac5994a9788de 0x260c6fb80f7096e)) (q (w 0x2a5c6ea84e91d42 0x123c0138e170c06 0x4445e8894908de 0x22442e988528c07) (w 0x180c1c787c90f57 0x123c4a48e170222 0x13a4212460388de 0x108470b81111baa))) (q (q (w 0x180c44e886b19de 0xe3c6e9442588de 0x123c301886b084a 0x44713442588de) (w 0x170c4494603801a 0x224421084270b52 0x194c143858d1baa 0xc1436589830cae)) (q (w 0x385c429886d1b46 0x11bc0888425091e 0x123c01387cc952f 0x2a5c088846f0922) (w 0x1f246d147cd9c2e 0x124470b87cd0806 0x11bc0888425091e 0xbf418187688f93)))) (q (q (q (w 0x1f2406b88848f9b 0x109623784250922 0x12dc3e4c0ed12e9 0x11bc70b8dd50842) (w 0x2a5e2128e0504e6 0x1bec30d864111fd 0xa540c08cdb1b96 0x1b3c354869d05f6)) (q (w 0x100c0dd89f111d6 0x361c54b838f07f6 0x32c70b853300ee 0x9cc237848f1292) (w 0x23ca4f8c4251c0a 0xd9c10c4a978bae 0x10c023811906c6 0x1d9425b8621009a))) (q (q (w 0x1dd43b180f50fc6 0xa8c71b85870cbe 0x123c0138bd10196 0x37dc365827f08de) (w 0x1f5a023c949019e 0x11c4ba810501fe 0xa541508077030a 0x1b2c17d82990d1e)) (q (w 0x9cc4a480cb1c0a 0x27c41ee84e91d42 0x21da023c111084a 0x171c43d458781ae) (w 0xeb44ac88810c43 0x3754210841d084e 0x123c70b838f01ae 0x11bc02380771292)))))))) (q (q (q (q (q (q (q (w 0x12dc07a8cbc8ec7 0x385c0678dd50842 0x2524237848f004e 0x1f4442247e38ec6) (w 0x35f443c85c31836 0x385c3b187e30806 0x2524237848f004e 0x1d8e03b80470222)) (q (w 0x2aac4408e370c41 0x385c03b84250542 0x13a406b83d907ba 0x188602389490ec6) (w 0x11bc2e18c1b11c5 0xf6406b862110f2 0x9c03b876307ba 0x11c4a4846f091e))) (q (q (w 0xf766a2817e808f 0x6843f683171249 0x338415c810501fe 0x9cc34e835b12ea) (w 0x3814023886b0b87 0x334c4424425884a 0x11e2378047084a 0x8242c885f50ec9)) (q (w 0xa6414d831902ee 0x197c38b826504da 0x1a2c237857f01a2 0x197c1328d3c81a3) (w 0x1a2c237857f01a2 0x10962e588ec81a3 0xcb421280d1152d 0x13a45ee8077106e)))) (q (q (q (w 0x2f9467784211baa 0x32c32680470d62 0x123c1c78491019e 0x3460888e0708de) (w 0x1ac45ee85d311d5 0x3440888e07008e 0x32c4e940d180ee 0x11bc0688e050922)) (q (w 0x5bc14d40d1808e 0x15fc2c9442582e6 0x1b9c11581588c43 0x79c34c83550ec7) (w 0xd7467c47e39626 0x238e06b8880908b 0x1b4445e84090af1 0x27c606b887893a7))) (q (q (w 0x14cc29386f11739 0x3442488e070b0e 0x11e023846f0222 0x1f4068c07f0c2d) (w 0x3792088c1410db2 0x21ea54bc69906ba 0x186c3734b338b96 0x19041198624973b)) (q (w 0x1f8e42287e2976b 0x2faa5eec5d310a1 0x306e06a81191022 0x30a644e8c2581ee) (w 0x3702612cc25110d 0x258c6128cf981aa 0x141427084fb1852 0x14dc68485030ac2))))) (q (q (q (q (w 0x26646104c25808e 0x30943b849998dde 0xf9c0d282b8984b 0x6040c3861706a6) (w 0x308471586d918b2 0x9cc1968a171436 0x285e34586b10d3a 0x13ec03b8a1b8b86)) (q (w 0x309470280470a0a 0x30962378cee9843 0x2aac614c5d31121 0x14cc4478a331132) (w 0x11bc6ea842119de 0x142403b84e109f6 0x1b143214aab808e 0x24745da81909a7b))) (q (q (w 0x1f4451987c50b6e 0xc4429c88b30f96 0x101447b84fb0a66 0x33c27084dd07fa) (w 0x1374200849301aa 0x2aac44e8c250842 0x1dc02384e108de 0x1892555cbe50623)) (q (w 0x83c06a80cf0b6e 0x19040c884930f8a 0xff420087cb0fa2 0x17bc21084dd0a72) (w 0x270c36c8c57184a 0x138427d846f065a 0x1ac435e8c21008e 0x30841888aab0d16)))) (q (q (q (w 0xff617f836a8623 0x23b23e2c5f10b29 0xae40ca81a70b5e 0x37541ad8421084e) (w 0x10846ca47cb8d3a 0x13844ba80ed1baa 0x9cc70280470a12 0x2ed61a98c8c9557)) (q (w 0xd641a98317135d 0xc446108aaa98af 0x1f263e481149557 0x2aac03b8e051435) (w 0xc46188804709f6 0x138428285091ba9 0x309421080471437 0x140c60d87709557))) (q (q (w 0x108407b84e10ac2 0x8f40c84c1b984a 0x10045a24c219836 0x13ec19384dd0c92) (w 0x1ffc610886f0de2 0x28cc2bc888108ce 0x221460d88770de2 0x11bc61284211556)) (q (w 0x11c27084fb0a66 0xc8c60c4b458622 0x306637f8d130626 0x375260dc0910159) (w 0x33e43b84c2189c2 0x361e0d3822a991b 0x14146848c8d1abd 0x2d1402385330a6e)))))) (q (q (q (q (q (w 0x18c08c4c8d8622 0x36ae1648c189b47 0x2da2610cc21008d 0x234414806f1b6a) (w 0x5540ac8123024e 0x8f4076835b0ffe 0x108439584b7045e 0x22046d5886f1842)) (q (w 0x13ec299846f1466 0x2d14436881f10a2 0x11c2848c8d10ee 0x2d14646821b0622) (w 0x1b146bd43118622 0xb2452a86410f96 0x69c47647cb89c2 0x99432d8d830b52))) (q (q (w 0x1f2c45283050512 0x107421384b701da 0x2aac4478a1b0842 0xc4413f846f0b0e) (w 0x11c282885d0a12 0x2d041758d1c8f97 0xa2c24980290e2e 0x11bc5368267155a)) (q (w 0x35c18842eb8e8e 0x3dc1a847478ee2 0xd9c0c843518dd2 0x23ac08d828d18aa) (w 0xe4c00f80291956 0x13ec299873309ba 0x124c20088f709c2 0x1d1c2c3835108de)))) (q (q (q (w 0x1f2c188827f008e 0xd4609281e68323 0xc6c0a0813d00fa 0x1f4404584928dd3) (w 0x13846ea85390802 0x1f0c17587be8117 0x29b4270808b1412 0x79444342eb88de)) (q (w 0xb246708daa83cb 0x6f46c147478d3a 0x1efe13289750ee3 0x22bc32086c50512) (w 0x109c20e835b0e8e 0x1f2e2ae84e11baa 0x1f2a3a3c34b0e8d 0x13ec29980d71466))) (q (q (w 0x142403b81910622 0x12dc07681e5008e 0x375421084fb08de 0x157402384e10a12) (w 0x7cc70a47cb8322 0xa436487110b1a 0x3a34144828d0cae 0x1f4606b80f501e2)) (q (w 0x10843e583051b2a 0x157418884e11baa 0x1f2e02385090322 0x9a405281ed0619) (w 0xa343c1874902c6 0x8c3e1811b0516 0x10a4504801f0052 0x40458493083a))))) (q (q (q (q (w 0x11c23780d70e66 0x8e0c8855d0622 0x1d5438d819f0431 0x16a41b383630606) (w 0x10a421387bd04d2 0xa2c444828d0842 0x426e850d0236 0x1ccc200801f0052)) (q (w 0x1f2c06b84930046 0xc4402384e108de 0x8aa011c1910aba 0x26f45b786e70d32) (w 0x2274443834f0de2 0x26f46c386e68117 0x22cc1ad86ff1bda 0x29441e80a0814b))) (q (q (w 0x22e2ae8a330116 0x208c4298c19110d 0x29613289748143 0x208c44388571139) (w 0xbac555802282c7 0x8c0c8855d008e 0x61c71540238622 0x15fc6cc40478d1e)) (q (w 0x67e16487fa8323 0x44210cc1250f9d 0xa6414a8675030e 0x2272175c68b065a) (w 0xb3c443430d8b86 0x2bc44bd43119c0a 0x137675185688853 0xc344b18a17110d)))) (q (q (q (w 0x143628284fb00ee 0x90c12c8df50c69 0x256c1bd84370cd2 0xd2c37983271962) (w 0x21b443788850d3a 0x13ec03b850d1abe 0x21ba286c4dd0a0a 0xc46188886d0592)) (q (w 0x124a286c0770a1a 0x11bc67c8ea71516 0x15ac20d8d088b87 0x12cc0af85c38b86) (w 0x11bc26e850d124e 0x35c3d344dd8046 0x1cce2378cd28a1b 0x9e450c89951985))) (q (q (w 0x1a741a789b919c2 0x22a401489fc8e93 0x25c413281a714ba 0x124c0b1874912f6) (w 0x35c49380ed01ea 0x141427e807708de 0x8c26e87330a06 0xc9c379884682c7)) (q (w 0x1d261a782c9113a 0x172c1c989fd1151 0x1d243aac46f12ee 0x249c06b80f50926) (w 0x13f4282850302c6 0x1dc011846f0e66 0x170c669416389ba 0x58c49384b302be))))))) (q (q (q (q (q (q (w 0x58e011846f09ba 0x58a26ec4490acd 0x2d9a0b1c0231d36 0x1ee432f45c38a36) (w 0x2d9a3a4c7210b16 0x1d223c1c5530ab6 0x124c14582891a4a 0x1f2e2e988788e93)) (q (w 0xc6a3e7c08d0ffd 0x1fc05a8141048a 0x28444747fb88be 0x215e40f8daa8143) (w 0x8c49349bd90de 0x3b413984289413 0x10a44de88768853 0xc440b18a090142))) (q (q (w 0x5dc2c8431180ee 0x8c74d83108853 0x3b44c3888e8623 0xc3444b8be4937b) (w 0xc3649389bd00ee 0x5cc0b889e31045 0xc74151889893c7 0x1dc37d89870d7a)) (q (w 0x123c1c689490196 0x249c07689bd08de 0xa540c08b12863b 0x82417d854d1326) (w 0x1dc7518c651ace 0x12cc025871d0196 0x2e4237848f004e 0x249c07689e31292)))) (q (q (q (w 0xdb65eb836c9327 0x26f4188831d1325 0xc34011892702c6 0x249a186c1630046) (w 0x8cc43f431d937a 0x190432287ad0bf2 0xf8c20d8423075a 0x354753871d13fa)) (q (w 0x3c423784b30096 0x108c1d647ad924e 0x27f43d183e31b5a 0x249c02583931d4e) (w 0x30a41d6c46f0966 0x108e44c87ad0926 0x3b44c3846f00ee 0x15346db487f924e))) (q (q (w 0x140443f89938df6 0x227243fc4fb0a12 0x21fc4c389bd97ca 0xc3418e892701da) (w 0xc3618881630046 0x16ac6ee86530375 0x186c00c83ab156e 0x69c375882910f6)) (q (w 0x25c41ad8195034a 0x12cc33a827b0a9a 0x3d4078821b12ea 0x21b434e892701da) (w 0x8c237830d10ee 0x13b20ddc07702c6 0x20e43d6430d8d56 0x3a8c67487650466))))) (q (q (q (q (w 0x1c5c3a0811f061a 0x2f44259804b01aa 0x11bc49380f10922 0xc7603b8725061b) (w 0x142428089930845 0x11bc03b831d09f6 0xc76702888f137a 0x21e432f857f10f5)) (q (w 0x1b9c2e786a90c4e 0x1dd444086fb156a 0x12445e8830d01aa 0x3c423784b30096) (w 0x1f3a186c9270a9a 0x6408d882902b6 0x124c1d68a6114d2 0x28cc09188810f5a))) (q (q (w 0x1424280815902aa 0x15341ad830d09f6 0x21dc078869d0436 0x12cc025831d05ae) (w 0x11bc0dd892701da 0xd7c0b180230d4a 0x8c74d80770622 0x99453382888377)) (q (w 0xb2444f8975049a 0xd6c41b885d114a 0xc3618287d08437 0xa2c3a4802914c1) (w 0x124c4ba82650623 0x9943a4431d88de 0x6f42e9879111d6 0xd6c10d830d063a)))) (q (q (q (w 0x223c07680f501e2 0x161c6698e9b124e 0x6ec13f802308de 0x124210dc16310ba) (w 0xa1a188c4930622 0x197a18ec30302f2 0xa2414586c30b16 0x25ec1a789b8875b)) (q (w 0xa42c0442381da 0xeb6144828b075a 0x1d52050c4230141 0x99405081e50592) (w 0x12c0b18501075a 0x124c248840109f6 0x11bc011892701da 0x6ec10d807701ae))) (q (q (w 0x3b42a6808a8143 0x11bc24884fb0142 0x1dc06b8023124e 0x11bc25981bb0436) (w 0x26541bf408b8046 0x22a050cab1024a 0x6ea045c0231d36 0x17bc5bb416381ae)) (q (w 0x10f423386d71002 0x22643f18579065e 0x1bc441180ed1326 0x13ec186889d0a9a) (w 0x796493846f0922 0x1dc23787bf0621 0x12cc186804b01da 0x79449380f108de)))))) (q (q (q (q (q (w 0x6ec10d808b02c6 0x8e0118e9b0046 0xdba025c0111725 0x67203bc3370466) (w 0x377c5a0808b8422 0x21c33a899a82c7 0x50414c82eb0302 0x6ee492868b052a)) (q (w 0x23f20f2c5cb0fe9 0xbae09e821b824a 0xde42098257010d 0x86c1a282eb0272) (w 0x5b6384816c8437 0xbae0b78be9109d 0xadc08280ff0fcd 0x361418c81a106ae))) (q (q (w 0xc363458827137e 0x67a188c1a51bc1 0x31640b643ad8e12 0x4143fb416d8d16) (w 0x354390441381fe 0x6041a94423819e 0x2ada2c0c3191c56 0xeac59947498336)) (q (w 0x1eb60b88dec8eab 0x79a3dfc1f3050d 0x8623e7c3531462 0x16ac48242199562) (w 0x178c2f08195034e 0x1a744318d750fa3 0x225470282731073 0x32ea43fc02310fa)))) (q (q (q (w 0x305424988fb0196 0xe4c2e988fa91fb 0x197c13783e115b2 0x11bc25b85e30bca) (w 0x1b2428282fb11fa 0x21f443185df0d8e 0x179432f826510fe 0x23f601185e308de)) (q (w 0x124c47d80cb1a91 0x10a465e497b982a 0x10a606580270536 0x112c29c87bb0f61) (w 0x2cd4320823d0abe 0x210c2ef8999121e 0x17841f083db07be 0x25243d8c4fb0a66))) (q (q (w 0x1a2c4bd84290f77 0xf6c2ef88fd122e 0x9bc132887d10c6 0x8c2f185e50cbe) (w 0x21fc07b846f10fe 0x2cd42eb890e87b7 0x17942ef86c906c2 0x2aba214c02310c6)) (q (w 0x1ec454b84910632 0x10a448b86b10d16 0xebc0268905055e 0x210c1ed80fb096e) (w 0x197c132853310fe 0x21f423785e30bca 0xbdc47743db8046 0x210c2ef86c70a0a))))) (q (q (q (q (w 0x2a2440e44298bca 0x10a45f7891709f6 0x218c23783db1156 0x33fa1edc02310fa) (w 0x123460a88fb0d1e 0x7c56c44298196 0x10a424981171022 0x1b2436382fb0a0a)) (q (w 0x309407b83e10bbe 0x9bc132886310fa 0x178c23785e50cbe 0x23ea1f0c87f0046) (w 0x10a60bb8187178a 0x1eec34580cb1b11 0xb3c45583e1122e 0x11bc2f2865f04ca))) (q (q (w 0x21f41ed84290bc6 0x24121edc02310c6 0x197c15285ab0b96 0x17842f2846f124e) (w 0x218c43f83db0bc6 0x20e444a42a58046 0x179432f826504ce 0x8c23782a50bc6)) (q (w 0x245c44b88ee87b7 0xf6c16488ab1926 0x11bc32f8267112a 0x179415288630bc6) (w 0x360a1edc0230bbe 0x158408a83e181da 0x334c3e8826507b6 0x99c06b8863112a)))) (q (q (q (w 0x178c23785e50cbe 0x249a1edc023054a 0x22543e883db07c2 0x11bc32f826504ce) (w 0x8c43185e30bca 0x90c5584023854a 0x2312152c3831586 0xbe21c1c10501fe)) (q (w 0x60446281e7018a 0x361414a89250cc6 0xae40d081a5062e 0x9cc34e8c571246) (w 0xf861ac82ee87b7 0x1c72214c02312cd 0x7d45c847b181ea 0x6941c182bc8f77))) (q (q (w 0xf6c06e80e3118a 0x8c34e884b04e6 0x1f462998af487b7 0xd4a1edc5d907b5) (w 0xf6c214481d83fa 0x20e6115815687b7 0x220a43fc5d31201 0x8c1ed82cd058a)) (q (w 0x13e027810c859b 0xc7c49289af0435 0xf6e28a88b88437 0x33bc2108bcf1ba9) (w 0x23ee355892708de 0xbec2eb891b159e 0x2cba47ec0230aba 0x24e2491c1e7144a))))))))) (q (q (q (q (q (q (q (q (w 0x93c4a4c81502b6 0x4346768059038a 0x60414a80cb0182 0x259e25480231136) (w 0x2f642c7802902f9 0x1d2c2e5890b0afe 0x2b3c17f83070e36 0x24944b389230412)) (q (w 0x17c444d80ed11fa 0xbdc45885d71236 0x23ec01182cd1096 0x1574166889b01da) (w 0x1edc6ea48fb8046 0x119c1278ba88f6f 0x32c06e894912cf 0xbdc4588181052a))) (q (q (w 0x23124bdc0231096 0x5540ac8123012a 0x24944bd892306ba 0x3dc425854d11fa) (w 0xb3444d88fb0046 0x27d448d40958046 0x141401182fb0bae 0x98c58486c691f7)) (q (w 0x23f40bb8b9691fb 0x175c48d870f0be2 0x57c2b4853311f6 0x934121892291f7) (w 0x22c418f834f06f2 0x226c07b88fa91fb 0x8c47a85050d7a 0x212c04a88fd06be)))) (q (q (q (w 0x246a04ac023059a 0x152c62248fb8bae 0x11ac38388fd8d66 0x247c196895710ca) (w 0x2bc0688c3a88d7 0x259c5d4808d048a 0x11ac0dd80dd118a 0x56c40a8cdf08ce)) (q (w 0x1614425832d124a 0x23d4011891f12ae 0x22e2068c4fb0046 0x23f46db446b8a96) (w 0xcb44ab88650e0e 0x32c49c4865923e 0xcb443281bb11fb 0x259e27d88f5123e))) (q (q (w 0x1ac4378854d13a5 0x8c068896692f7 0x6ea068c0231136 0x149c19688651512) (w 0x247c23788f501a2 0x154c45c40d18046 0x219627d89c28377 0xcb449185330ef5)) (q (w 0x1bbc61588650ad2 0x2196358815f1096 0x386a4b3c44916ed 0x57c2c284fb11fa) (w 0x261e594856c91fb 0x9dc462803d0846 0x249424880cb0532 0x23f42b4832d0a6a))))) (q (q (q (q (w 0x3440af88651236 0x247c4ab889b08de 0x2cc40a40d18046 0x1ac458f896c90cb) (w 0x26ac493853312ba 0x247c45883210b0a 0x226c04a80d101ee 0x295a04ac2cd0046)) (q (w 0x25443f40d1871a 0x1a45bf40958046 0x25b65298a7891fb 0x2524c9c3171245) (w 0x2b8c36840958bb2 0x185c507499b917a 0x7ac32149af96ba 0x9d40c081e6937b))) (q (q (w 0x249a4dfc299052a 0x11bc28485010f6e 0x93c47e49d381ee 0x14dc1d584b891fb) (w 0x27f60cb85aa93eb 0x17dc7224a098c3e 0x14542928014942f 0x286e1a78c529433)) (q (w 0x21ba04ac0950851 0x171c4854a33864e 0x17c475087b694a7 0x274c237848f071e) (w 0x25416982cd1136 0x226c07b89270046 0xb34011809505a6 0x1edc488891e8f6f)))) (q (q (q (w 0x240447a85d71236 0x1ede04a82d30046 0x339c1f185b714a5 0x14dc71e80d5019e) (w 0x57c23785050ad2 0xb4c01182cf1162 0x24045e787b7012a 0x244604a82d30046)) (q (w 0x1d3c4888e431235 0x15a406a83c31c5a 0x240423785051c7a 0xb3c45887b702be) (w 0xf0e011809505a6 0x165449181e902f9 0x12342db890b152e 0x212c23780cf01aa))) (q (q (w 0x255c27d86d90bde 0x8c48f86b1065a 0x38b4684874f19e6 0x140c07b85330a6e) (w 0x1edc1e180f7124e 0xb3444d82cf1162 0x8c04a82d31202 0x2446040803a859b)) (q (w 0xa7413b88c500e6 0x242c54b89230302 0xf8c38b803d0b6e 0x123c1c6838f1c5a) (w 0x14d406580cf01aa 0x15a424885330a6e 0x247c358832d059a 0x1edc0af83c312ae)))))) (q (q (q (q (q (w 0xb3c458846f1202 0x8c04a82d31096 0xb3600f8492812b 0x252169c6330dd5) (w 0x209a04ac4290ba6 0x14941ed42eb85d6 0xf6e29f846a8787 0x98a0ddc55b0375)) (q (w 0xc145674263830e 0x2541828a4d012a 0x324a214c0231236 0x10a2235c3051496) (w 0x8c48f89010bae 0x8ac50244298bb2 0x56411586ea8f6f 0x1ede3db81589247))) (q (q (w 0x2302214c5d30851 0xa459049d3860a 0x29360b08cb4940b 0x16b2529cab9070d) (w 0x1bfc4584a558082 0x268a214c4290046 0x10a2530c5090a02 0x10a6011898d0bb2)) (q (w 0x54412b854b0135 0x2ac410c837902aa 0xb241a48ded13aa 0x162e2c58492931b) (w 0x299e15682111735 0x1ccc04a4a699c72 0x10a4011891f0a0a 0x1cce3ec86008853)))) (q (q (q (w 0x28c2214c5d90851 0xd6c44d47d986aa 0x56c11e83709463 0x119c544c81514db) (w 0x28d427d854d0af2 0x10a447a85d71236 0x8c458891f060a 0x2544588e7d012a)) (q (w 0x20e2545c023123e 0xb241524a978d32 0x13dc54b8df2854b 0x101c6aa88b90d6e) (w 0x153437385770af6 0x19b46f944f7869e 0x116c45c86b714b6 0x2a5e2a68df10af2))) (q (q (w 0x10e4050c0a102ad 0x212c54b83c30c66 0x10a41a7854d0dce 0x23d21e1c0231516) (w 0x11bc06b83c31c7a 0x1764011891f012a 0x10a60f88b9a8787 0x2a2e1d783ab1c3d)) (q (w 0x24ca54bc1991c21 0x24c059493382c2 0xa2c181817e9557 0x9140f34aad8512) (w 0x8c47d4aaf849e 0x2ae635e895c91f7 0x8c1e186f111e9 0x2b8e0af893095b3))))) (q (q (q (q (w 0x124c24883930ecd 0x35c571876788de 0x2b6455c8537012a 0x8c43f80230786) (w 0xd861b086449573 0x15aa3b3c0d70ecd 0x1d9e0af8767087e 0x57c47d8ae3822a)) (q (w 0x2b6455c809501ae 0x2ae655c892691f7 0x265410c804914dd 0xd241bc89d5049a) (w 0x3b407b889b0592 0x23ec45883271572 0x21fc011884b0786 0x148c45c40498046))) (q (q (w 0x10641f145238a26 0x1fee29787fa91f7 0x29ca4cac3351c01 0x2ae634c862f06ba) (w 0xf0a56cc60f1309 0x2bd601188f5112e 0x45408d80651d4d 0x18243b3891a9613)) (q (w 0x14bc67980ed10e2 0xf0c5e185330376 0x25406b80491096 0x21fc011889b15ea) (w 0x1e541cb47678046 0x14cc19c894890e3 0x35c47a852711ea 0x1d9c07b8cf31d36)))) (q (q (q (w 0x35c02480230786 0x7c43bf4339812a 0x1dfe425819e8ecf 0xdfc11582430141) (w 0x1a6437383271576 0x212c299834f16de 0x1dfc44d80f7124e 0x8c02483391162)) (q (w 0x2862ec80498786 0xf0e07a83af12a5 0x170a3bfc31b0da9 0xccc71c45c38a5e) (w 0x1a4c49385330dca 0x2b5c1a2487f8d62 0x2aee193895a9293 0x1ac437184371645))) (q (q (w 0x21fe07b887e95af 0x21fc42982cb0699 0xd3638285d91036 0x174430b81fb19a9) (w 0xc842ea8b5d130a 0x19fc1a6885105a2 0x2c4a1a6c7050bb2 0x2c8c1ae831915b2)) (q (w 0x17641a688548e0b 0x21fe43f8852869b 0xd34011804910d1 0x2b663178e608093) (w 0xd3402480231225 0xd3611086348093 0x2c0c192834515b1 0x2bd61a48ce095b3))))))) (q (q (q (q (q (q (w 0x79a597c60b03cd 0x92c54e4b3586aa 0x210642081e68497 0xc6c197862b1939) (w 0x2dbe2ea8868968b 0x264251ec3551479 0x114c0574b7f8a4e 0x2e4e31a8a729723)) (q (w 0x21fc5e1853315c5 0x219c024886302be 0x14cc5e1487f90be 0x20842a0804a95c7) (w 0x136c2938cb7158e 0x2dbc06b887f10ba 0x2bc10f825e90ff 0xd4c415421f816a))) (q (q (w 0x2f96220856a9057 0x210243fc6ed10fd 0x210636c860f06a6 0x21fa5f4c5530095) (w 0x57c49c487f8ba2 0x21fe43f885097df 0x305668d8ab90635 0x22f2610c2691345)) (q (w 0x2b5c5c94c258812 0x309661286d09727 0x1eca622c2330f99 0x1fc20b47b38c3a) (w 0xe6c297845f18a7 0x5841b84c558c1a 0x319643f886898af 0x2a9a5aec67f16b9)))) (q (q (q (w 0x153c6ec4aa789a2 0x32761398e32991b 0x1ee2655c4cb1cd9 0x10045f947b98d86) (w 0x305e3788c1697e7 0x167254dc55b1535 0x1bfc6f9459d8d1e 0x26ae16789aa996f)) (q (w 0x372a624c5591891 0xb3c17b4cbb8d3a 0x5b6167816c85ef 0x26ba0b4c6fd02d1) (w 0x31644df49af8cfe 0x2d163778b44937f 0xc32212c4251429 0xb3c10d430d97c2))) (q (q (w 0x28562ef8a168437 0x13da50bc5df1c81 0x17843d944f78dfe 0x28460cb8a108f67) (w 0x1922524c34f1491 0x140b146498a4e 0x1fee03a87fa82c7 0x37f2420c6871081)) (q (w 0xcb44d44bc5978a 0xf4425049a98d16 0x14b414c867b094a 0xf4619680e70d16) (w 0x1b5410185d50c2d 0x19b424e840f0b32 0x19ac28f86d109ae 0x1666381867f153e))))) (q (q (q (q (w 0x5b20c9c59d0325 0xb240b4416d8642 0xc36162830c82d3 0x19222cec6fd1491) (w 0xc6c42046498de2 0x2c8c6c082ee8da3 0x2bbc1ad8afe9083 0x9cc34b82c70dda)) (q (w 0x2a7e2e4887f1493 0x266a577cbef0091 0x1ac433f84db0baa 0x21742e88b710dda) (w 0x2a7c237885315de 0xd561aa8c4a9337 0x15ca382c5330e09 0x2cba54fc5410a26))) (q (q (w 0xc6c36a86d70d6a 0x266e2ec899a95df 0x2cbe33586750581 0x21a2577c77b15dd) (w 0xce602489130672 0x7d4321499b9336 0xd4c57387ce96e3 0x2f862e9886895cf)) (q (w 0x2fbe2ad862d15f5 0x2c4a625c12702a9 0x27ec314862b07ee 0xfda661c6ed0d26) (w 0x348c66189930ab6 0x1bb46b18c2b0d26 0x172452447018e02 0x26bc1008a989493)))) (q (q (q (w 0x1a2c4c288530e02 0x358c0258ad70666 0x1bb4349832d16ba 0x1c0438285688e03) (w 0x57c07b89c309f6 0x266c0658a4910a6 0x319434580490d62 0x12640d86ed0d26)) (q (w 0xb4e2ad835d05a5 0x1f4380c0931721 0x217402488688e0b 0xcb458a8bec8093) (w 0x266c06587030a4e 0x21a42e8887f0092 0xede1db8bee8093 0x26fa024c5d90091))) (q (q (w 0x12419c487f8632 0x144c2a085768093 0x12601180488673 0x45243fc68b10fd) (w 0x14fc633499b82b6 0xa340bd88b6937f 0x172443448b7962e 0x145c294804a9387)) (q (w 0x2a661a58ad69493 0x20f22ccc2cb0b31 0x2b644ad4b158a66 0xd601a849e95b3) (w 0x27161bf82471389 0x15a25aec72311a9 0x22ec4a34b9195c6 0x13ec45dc6890d62)))))) (q (q (q (q (q (w 0x454076882b1722 0xb7440d885910a6 0x270c352804906be 0x15a427d8ad89723) (w 0x216442a8689162a 0x214c5c880491036 0x14b419389c495b3 0x21543fe86890692)) (q (w 0x57c024881b10b2 0x1e5c54a49c582ba 0x221c41182d91002 0x2b640af815d138a) (w 0x1b623cbc9c30d4a 0x182e415831b0c16 0x27160b981710579 0x2b66024852d10b1))) (q (q (w 0x8cc321821706dd 0x219c2f7871d0ed2 0x182c36c801d05fa 0x99433a828b0512) (w 0xcbc0f481d510c6 0x1a244ba881b1056 0x2b6442a804910b2 0x45401f80ed01e2)) (q (w 0x1a9416e88510236 0x214c3cb86f31386 0xcbe379885483ab 0x7560ea815f0f2e) (w 0xdba305c89710b9 0x182a3cbc36b188a 0x20aa0eac85303aa 0x502305c6a1138a)))) (q (q (q (w 0x562350c07901ca 0x270e2a5882b8126 0x24c0ac842d0165 0x7cc0f5864695b3) (w 0x2e460218e58962b 0x22e25f6c1d3185d 0x7525f7c5170a52 0x22242c941d58b96)) (q (w 0x2ba617c01d003e 0x1f3445b4c458296 0x330e1b188b698cb 0xd8c08a80f10f61) (w 0x164a3d8c2891a4a 0x19cc64f4cd5803e 0x210264fc60916c2 0x1ac434c86f10a9a))) (q (q (w 0x371c6178e189083 0x12444586891122 0x1a46034c2f9132 0xbec1b389d699db) (w 0x33e6134828893af 0x1d5c23b8bf70ec1 0x7c4170819d1c16 0x2304108801d1022)) (q (w 0x25f471c82ad1b76 0x20a20cec0f704ce 0x6744284cff81be 0x7560ea85a10b96) (w 0x30ec0928d570c2d 0x30ee127824503ce 0x231253fc0df14fd 0x7ac1b84d1b81be))))) (q (q (q (q (w 0x55a68ec303051a 0x13425c4d2386a2 0x1dfa07dc0fb055a 0x22fa3bfc6890a5a) (w 0x13546a54d4989aa 0x352628f8d491a97 0xe126abc51f1069 0x57c1b54d638742)) (q (w 0x35d62e588509acf 0x14b4359847d14b1 0x36062ec88509af7 0x75406586f11a91) (w 0x1ac455c877e9b0f 0x361c2e5885c9573 0x365609480149b0f 0x149c42086871829))) (q (q (w 0x361c41788cb0de2 0x21060ea80cb0092 0x1bbc6ab88371571 0x2d144e64c159082) (w 0x36846c8888b1aaf 0x305c19985330a7e 0x1ac434c8adf1a0a 0x1bbc60a882f1196)) (q (w 0x792420c0491082 0x3056009800b001e 0x14b434480cb138d 0x12dc29b8b90938f) (w 0x4644e3846d096a 0x57c06980cd0b42 0x6c46b184a4938f 0x27444dc82b70cf6)))) (q (q (q (w 0x1a64670852d0d12 0x271c42a4b9186b6 0x172c16e8b9101da 0x7544208ccf0196) (w 0x2e464088e18938f 0x4644338dc710a6 0x214a60bc15f0d12 0x3340698c1701ee)) (q (w 0x358e1cc84a4982f 0x1ac42e58c1710a9 0x271c0ea8841199e 0x1242e5885883ab) (w 0x1c8e39181d583aa 0x38e416b89e31571 0x3414199834f029e 0x75435886ef15be))) (q (q (w 0x2d74445414f8e46 0x341419985331b42 0x53c35886ef15be 0x172402481d50c6e) (w 0x75630d8d72829f 0x12d2391c14f1ae9 0x11dc72f484188ea 0x2ae611e87fc938f)) (q (w 0x2a6256fc08d015d 0x11f424e4a998d3a 0x22ba5aec6890a2e 0x74c3d74c17999e) (w 0x1e0c3bd877e83a7 0x1ebe41386b118ea 0xd143254d87999e 0x11f433e464b864a)))))))) (q (q (q (q (q (q (w 0x36ae0b9817507ee 0x36b6358835d05dd 0x1a2425280cb1935 0x36d62ad877a9937) (w 0x1c726dbc34f1a2d 0x36ee06680d31022 0x1da26e0c3110fcd 0x46419b83351b76)) (q (w 0x3dc71c831d022a 0x3dc53b4dbb84ce 0xc84167826294ef 0x6bc1e085bc84c7) (w 0x135456341af8c62 0x1a24358851f117a 0x18c63cd83948783 0x19b42368db31645))) (q (q (w 0x230419980cb094a 0x36ce07b86891c72 0x13546e5c44f0ae5 0x375622d85729ba7) (w 0x250626b851f1281 0xe526ecc3f70711 0x36d459a4ddd8806 0x156c5f44b359a2e)) (q (w 0x1ac44308d051bcb 0x154c4cc4d0598ea 0x163c1c68db29bdb 0x251c36a85ef05f6) (w 0x1ac4682857f0a5a 0x345c5f44d058d12 0x214c63a835b1786 0x36d41aa4be99a0a)))) (q (q (q (w 0x37b21aac6b11a2e 0x31d41aa804b1492 0x2f7a1aac81b10a2 0x2fa41aa4d058afe) (w 0x2fa60c9885086ab 0x38d21aac35510bd 0xe7c64d4db58742 0x129264dcca30ce6)) (q (w 0xe7c3448b110526 0x328c339860710a2 0xd542968c9b133e 0xd5619388548527) (w 0x104430b81fb16e9 0x2154344898512b6 0x163a303c29306aa 0xebc2bf88b71c8e))) (q (q (w 0x18f4391886112b2 0x218c43388510c7e 0xdc4106804910be 0x267e2b58e0906d6) (w 0x1a743d2899510a5 0x14d445e86e507f2 0x8e435885330a6e 0x1a244318867133e)) (q (w 0x64c1b5833306e2 0x57c149860705f6 0x16e2303c52d0c0e 0x181c2dcc6890d62) (w 0x267e1968a328c0f 0x2e72519ccd106fd 0x2dd411786430ab6 0x26144ad85ef1492))))) (q (q (q (q (w 0x206c43388551292 0x181c14983550d12 0x6be0d7801086ab 0x219a4a4cc59103d) (w 0x137c70742938526 0x214c34e8ad70096 0x10fc4a38db30c1a 0x15ac704833309f6)) (q (w 0x1af4428836b0ad2 0xe7c43182fb0092 0x8e464249858326 0x34c0668337066a) (w 0x99c71c886106e2 0x218c4288723022a 0x214c0c98b1181ee 0x181c4c285331786))) (q (q (w 0x57c14982fb06aa 0xa4e42e85b906aa 0x2652197c55d065e 0xd561b8836b0472) (w 0x16e62ae86ef0525 0x181e5b68ae90fa9 0x97c03581ab180d 0x346435081fb0faa)) (q (w 0x181c117837105f6 0x3b407b885313a2 0x11d425984b50752 0x15ac21e843f1c1e) (w 0x12435e8e090ad2 0x1ac4433852d10c6 0x386a12fc15f06be 0x2dea4c2c52d01ce)))) (q (q (q (w 0x2a0c663860708be 0x2c44429869d1246 0x359c1b88333045e 0x1ac46e387fd02be) (w 0x1c8c6bd88670d12 0xd6c663892295d3 0xbec42986a10d3a 0x1c8c2c18ae91b76)) (q (w 0x97c299898510a2 0x1ac46e387fd02be 0xcbc29685b910ce 0x16e6344885f10c6) (w 0x3462287ce0d0a1d 0x25624c2c52d0382 0x3932574c61d0756 0x2bea256c46d095a))) (q (q (w 0xea437480b30442 0x46425b80cb00c2 0x2bee2298093022a 0x2c4622f84530095) (w 0x16e45cec5cd10cd 0xcbc12f87fc980f 0x15ac60384490c6e 0x5641ad885284bf)) (q (w 0x24c57d80ed01ee 0x206c2568c550096 0x1ff42998d7b0a5a 0x1ac437788671b8e) (w 0x16e42ae82930d12 0xcbc0af825f065e 0xa4e008838884bf 0x1eba197c5d704bd)))))) (q (q (q (q (q (w 0x3e42f444ad8dde 0x177c2f0891881f3 0x17a63798c3e8b73 0x14cc3778ccf1a05) (w 0x24663af81628f5f 0x301e3d287cd06a9 0x1af45fa8d87182d 0x2c0e3fc8b02982f)) (q (w 0x22aa4adc95b00ea 0x3dc25a4c3f999e 0x382421f850f08ea 0x12435e856b0ad2) (w 0x168c2c789769937 0x17a445480f7055a 0x101420086410c36 0x12435e856d0a1e))) (q (q (w 0x3345c845a38e46 0x3dc08a811901a6 0x14dc29a85a30892 0x9fc61f8c9b0a66) (w 0x143a2d1cc1704ce 0xeac5c8c641080a 0x159c66788a90b4e 0x326e61f80490d7a)) (q (w 0x34c19d82e11181 0x2ca471f8a8b0f1a 0x11d464d843f0886 0x3ec4e384b9096a) (w 0x30fc60b827f0e46 0x99c07b82ad0422 0x3343904c9b9c72 0xb844608ca381a6)))) (q (q (q (w 0x1ba23c6c78d0676 0x1fe40578157025a 0x2d9c229809319a3 0x1d43c683e307f2) (w 0x200c2f5852d1af6 0x14d466788271152 0x84464d85330a6e 0x3dc71c82ad0666)) (q (w 0x1c8c2d18c3f02ba 0x168e12f827f04ce 0x386a3c6c9dd1309 0x14b4073898593ba) (w 0x168c4cf8ccf10de 0x114c55545a384be 0x2aae3778aee93bb 0x15a425a84751049))) (q (q (w 0x12ac4d948258ad6 0x38646e3862312a6 0x209429b85350d5e 0x1c4438e87e10f7a) (w 0xcd44088e0b0e2a 0xab406980cd066e 0x3dc6798e390232 0x1ac434480490d7a)) (q (w 0x168c0af85a304ce 0x39c19689848d5f 0x1cda3dec56909f6 0x1dfa412c01b138e) (w 0x1bbc3bd8193103e 0xcb43c6477b8d62 0x1dec440878d8a5a 0x209429980cb0d62))))) (q (q (q (q (w 0x3dc67981191022 0x12412f85a30d5e 0x2bec3fd8bc88ef7 0x207c3ff852d1af6) (w 0x26165c8856c8ff7 0x1cdc23b878d0ff5 0x14cc3bd86371b8e 0x32c408801b104a)) (q (w 0x12407b8cf30232 0x168c358825f0d12 0x168e2d1815f0d5e 0x1d72357c0e70435) (w 0x39d46fc477b8f42 0x169413887908f1b 0x99449a4271832a 0x18f411c8791156e))) (q (q (w 0xbec18d83710342 0xdc41408bd88f23 0xc62140c63d0c72 0x9cc162832b176a) (w 0xb141e847fb8d3a 0x196425585a887a3 0x221c4ad8800904b 0x34c70c495b9046)) (q (w 0x45408c84771367 0x2bbe25c83af096a 0x1fe4644831b1875 0x209c4018c8b0ba6) (w 0x13ec3448ccf13a2 0x256c57780ed0c6e 0x10f427d8c170892 0x97c344856b0ad2)))) (q (q (q (w 0x1bcc0cf495b8b46 0x256c436886f103e 0x2faa4adc5a304be 0x12d408a847501a6) (w 0x22a257dce090ad2 0x2c0c1bc4b91999e 0x203c12b80750692 0x10f41978909145e)) (q (w 0x22a441f82c90ad6 0x168c12f895b1126 0x1c9412f495b8e46 0x3414947258b46) (w 0x79c17885530cfa 0x1b8c56b862b1b56 0x359c54183331646 0x35bc45d82fb0b06))) (q (q (w 0x1a243778c7512c2 0xa4e34e86b10e46 0x12e4220804315f5 0x28be2b58aef0232) (w 0x15fc32f82650ee1 0x1dc4052865e8ee3 0x13942e988ff0afe 0x243c1d584af1c1e)) (w 0xa581da 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(17,8120885333),(21,936845489248256133),(25,604186074244249544311061151885),(26,8117540287062857785477),(27,7342691439533838475398),(35,1031427681043259561),(36,16979255381),(37,119860593524904),(39,963870385950048393),(43,999908531435126919),(46,131404995559591),(59,508942495712141344),(69,1324114369768120326),(74,761166616981053492),(77,113260906021007),(80,92915846799445),(82,21924565308200694669446709874052729927805600063511),(97,1153045214564884688),(104,887277852243435580),(124,1787976884513071108),(125,423386197420032007),(136,5132068673496845767985538316533905),(148,1126021967399051411),(149,9224227824150620029075),(167,1139537711398051893),(169,4612176961917619044372),(177,1324114371378864147),(178,1085473625417883810),(179,139104194404535),(180,132504104657065),(181,4612122914324513988628),(182,1139534413736353961),(190,1315079681447600132),(191,1315106069726666756),(200,10847149441632870776838),(201,140754468642997),(205,1324087980348203014),(206,459414994439020564),(207,9445872482560169549986),(212,1031445275242807444),(215,74357461319995124302078087),(217,105014636109975),(218,1035923583082487942),(219,1153045214430691543),(221,136354408792184),(223,1842001937495810054),(224,8855504633851362640020),(227,4612172462718655569941),(233,37481238784526679382802476),(234,137453853139055),(237,8892402629996791333040),(240,1010196855158192876377390923853),(242,761188610368110694),(243,102266259734690),(254,9002839869819446468756),(258,130306893258900),(266,563017030409134125),(268,58337681387911867599700123),(269,869294245227544724),(271,594274090083926928477748560008),(277,131957436235919),(283,18611342099260499994968267783582130222),(293,1085481871150817416),(297,1085473625552068770),(298,1085467027878199441),(303,1139527814988177495),(305,9335165016312028504233),(312,470472528819264591644167036967),(320,2292187139034926574533965081108512),(327,262470492332660276116754890770),(328,131957302001805),(329,5132046383321587386588855196639297),(330,846777897163456660),(335,77380476935391136340869282),(337,55617266090229096805867612),(338,1153027619761234082),(340,2150175607069896729350563697115180),(347,855785096552431766),(351,101167217877125),(358,382851049645481989),(361,137455463948463),(373,824258248550875200),(375,633901773896676362166604251298),(377,9298023808193998979227),(379,1013416031178530978),(390,9334876759545986842688),(392,855785096552456327),(395,103915996954786),(396,1139514621721690274),(397,139100905914530),(398,454899300049502253),(407,1139543211170865239),(412,1153060607929049304),(414,1080994217999442092),(418,106115691282594),(422,1080995317645164721),(424,95669055668379),(425,105015642783906),(426,122105677222655503660146720),(432,4169459600602197123133),(438,31133566390147655244570656),(441,77378373745326616365777041),(449,1116993323036344440),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(470,9335065917328345866402),(475,15503843473),(480,9445872508401713160405),(481,60480052453383),(482,1035945575865442438),(484,292766964148076561),(488,1139527815995498665),(493,1117016417612955768),(494,3689691126249694732292),(496,633901773896676362166604325026),(497,1837526928123871308),(499,923326993851793540),(501,936828446616649861),(502,932334193106534532),(504,1013431976379195575),(505,986377388634980484),(506,32040297616812779986280454),(507,119860593524899),(510,562985691710447648),(521,1008906931979452512),(529,224855832305670),(530,74357940746170613403664532),(532,3910998008641286946853),(550,3800484178484821090336),(554,9445818456959310561487),(561,1085480221950484616),(565,563009331411722260),(572,27204004159657834113449988),(591,990910679573102740),(595,9261364524272049627284),(598,1139543211171643456),(608,999917878962077846),(611,14497276039),(622,508960090515800081),(627,52232909922324),(635,9150666048180061741176),(646,563003285574426677),(647,37480611536681379847323724),(657,9335169517714511872120),(669,1837520880809984078),(704,626471411400879405884952092834),(705,15436906723),(707,1008905279020638229),(708,37782953708079925550268453),(709,3726688205987186515988),(716,9335174021313602265271),(718,1108018014384038050),(721,1139527810223366199),(728,508960089911697440),(729,1085498367181308087),(730,74357719556396108056346774),(731,15089900570890291265540),(732,16107003984),(735,140752589652184),(737,1139532215585603648),(750,563003284902903825),(755,508950742586228783),(756,139104194642113),(757,56630687752199),(758,56631426015279),(768,13429734148748914294828),(769,1135026966690889852),(770,13429788191944442740780),(771,936845490791792785),(773,1040432681274671254),(776,73752924623204367514050724),(778,1135039063399366828),(779,1080994217999302828),(780,1135039063399170220),(784,56631627382820),(785,1648379043718479918),(786,1648378493358686254),(792,1837514832556367876),(794,1080995317645164718),(804,1139534415682568340),(805,9335160519309470965922),(806,55531511914501),(807,508950742452011053),(818,1022438075987951764),(848,990909028627521669),(851,139104932790456),(855,959372835650085026),(863,563009333827764284),(870,141300197097568),(872,76473782494107423305220258),(875,1153060608667254972),(877,46733271146546),(883,140753462083774),(884,9335043388883439091857),(896,113809185407112),(898,113811064496264),(904,213856219611140),(905,1013431426019229760),(906,216055242866692),(907,218254266122244),(908,414377898519330836),(909,1751958533056086060),(910,222652312633348),(911,3318039),(912,224851335888900),(913,139103724535895),(914,9335011868080738148439),(916,3252489),(917,62128782958640),(918,3318025),(919,3350793),(921,277331515939669825596911108140),(923,3099287203109908037636),(924,3350805),(925,3173083187703512612868),(926,139104663568468),(927,3350807),(930,3318043),(931,123708011634857),(932,88860106489297751022878726),(934,3219749),(935,3252517),(937,3350821),(938,6641589022706522185780),(940,3252519),(941,3285287),(943,3350823),(944,1769972931565568044),(945,9445813956108596265110),(946,1783483730447679532),(947,37480611406061045989883941),(948,1819512527466643500),(949,1842030525603495980),(953,1751958535203831884),(954,17531416866987303042596868),(955,1769972933713313868),(956,1806001730732277836),(957,2679079),(958,3219773),(959,9445872513898264248482),(961,122609238278208),(966,454917442796625937),(967,62126769553425),(968,12706018750477008192383273102093591475343140834095538515361798),(969,1013431976714739920),(970,3252549),(971,122105677222655503794348064),(972,3318085),(975,3252551),(976,3318087),(978,1824016129241759820),(979,563003285574426644),(980,1783483732595425356),(981,12214632502),(982,869295344739180694),(983,9335137985911593631798),(984,1002761960408129529494366470164),(985,34156250045217882449068076),(986,3318097),(987,74357793379405047667253398),(988,224308627218493),(989,32947139582506186584784942),(990,76472417218845143366090784),(991,490925348289396781),(992,68723436593188),(994,563012082606833700),(996,828762948695752724),(997,98967388717108),(998,14905446628856040955950),(999,8191178623127905386646),(1000,1126035159524434015),(1001,80273342496875),(1002,92368775725188),(1003,1026900988382969956),(1004,14899699862),(1006,33853944789819434383802372),(1009,9445813951707194081430),(1010,954843394345042004),(1011,864771401797632064),(1014,1134987379439861884),(1015,1080944183911415920),(1016,963850593599782998),(1017,819735405523927094),(1018,1035908187637710950),(1019,1008886589873487968),(1020,936844941103079560),(1021,9334903782244068171938),(1026,106115154387079),(1032,47832446869511),(1036,9445872508950931800237),(1038,604172472168378250068537655444),(1040,1153045214430691535),(1042,495452590235639891),(1044,810728206269186100),(1045,999912929481638033),(1046,1135039063399309484),(1048,104466155225230),(1050,1153054010859290837),(1052,8855513642150263242906),(1054,139103120662711),(1056,51683154124822),(1058,140752387956886),(1059,9445602264933595553961),(1062,123706870472837),(1067,8301904128514775654452),(1074,74961075454353280875823120),(1080,1787984032748314628),(1087,76471347307691621823561876),(1092,54429382639636),(1099,16980385975),(1103,6789226072426266509462),(1110,68726724984891),(1114,9335065928322052685958),(1115,262473816103792862365304913926),(1116,1117012568181407864),(1117,1153060607593455789),(1118,633901773896676373164203933900),(1119,633901773527669425848832401556),(1120,32989040254996),(1121,6789226075725002719382),(1122,1116972980930379896),(1123,250093509938992619872183500836),(1129,110620845065367270690504742),(1137,1080962874132307989),(1144,441403896880578610),(1149,1837582454534914124),(1150,95119098388615),(1155,123315045764143296704790604),(1160,7231902889799566033029),(1162,9150454357554480742416),(1164,1842028328526471187),(1168,463924093772251215),(1169,75566940604988957824368790),(1170,846777897163497605),(1171,51682885672982),(1172,68725181653069),(1173,46733271162933),(1174,1108004270019068111),(1175,972895731106570438),(1176,46732801212438),(1177,508960088569397265),(1178,30225359338372845508116486),(1179,131401304367238),(1180,47832447057940),(1181,140753462083795),(1182,67624126308374),(1183,51682885394454),(1184,77380587629359780612186260),(1185,34088551882774),(1186,139104932954332),(1187,1153060608667254997),(1188,1098981675520778292),(1189,999917878962176150),(1190,123709488226454),(1191,9002984002601855647877),(1192,972894631594729605),(1193,495452589698629654),(1194,495452590168531014),(1195,134702322122872),(1196,60480052568134),(1197,626462041819561665484688982048),(1198,141295566651456),(1199,3911137635074820390988),(1200,1139544862318362812),(1201,139102986444981),(1202,123709823844545),(1203,508966138030858257),(1204,12080578612),(1205,76472970819354883570466997),(1206,4612194984565687418948),(1207,54432134520902),(1208,101167352037526),(1209,12214796342),(1210,101167352135830),(1211,12885721152),(1212,7932955736791659724950),(1213,9335151511562809516252),(1214,30240126828564),(1215,9335174032859279851704),(1216,9003024536647971258573),(1217,68725584339004),(1218,20605326119330257424844084075651776544),(1219,123314603042287727168667680),(1220,1765446242529656878),(1221,122060287959175),(1222,8301904128514037399702),(1223,123709487759495),(1224,1139544861244620988),(1225,99517480665250),(1226,14905446628856175190060),(1227,990910679573176468),(1228,9335137990867785523362),(1229,35735604461585),(1230,828762948495523990),(1231,139100905013300),(1232,139104663273524),(1233,32039854985043497118449708),(1234,1085498914319466658),(1235,7932928714643804070023),(1236,139100570427539),(1237,1139543209829376169),(1238,968383332164452484),(1239,9335174029560946065580),(1240,9445872513898734330044),(1241,1955449457302065717254),(1242,140750441873584),(1243,9003024538847128756372),(1244,855785096552530070),(1245,7859141737249454235781),(1246,508967238280519717),(1247,8855450587906115731568),(1248,59848580340445931772117127),(1249,1013423728363749521),(1250,1107986675685154966),(1251,51682885427219),(1252,9003002018649834406021),(1253,247727117905764357),(1254,1153060609002676412),(1255,14295687315),(1256,117110270509203),(1257,562985691240636436),(1258,7010591510958125162646),(1259,5132068673496107380231658717814817),(1260,9003002016999425859732),(1261,604181237950540163048856125588),(1262,113811265822856),(1263,118210453495989),(1264,950360688727212182),(1265,101166009729078),(1266,46733808001044),(1267,1121530462130938040),(1268,140752589619408),(1269,1013431976714764493),(1270,1153060609606820021),(1271,563012082606932016),(1272,1026919677798555669),(1273,968375085894385718),(1274,463924093772226582),(1275,74357940935342691024781490),(1276,118761551667348),(1277,1153060609338491102),(1278,495452590436704303),(1279,138554573168781),(1280,2150175607069896720310375804878852),(1281,9002970490152766570589),(1282,3136216737647807332357),(1283,32989040255012),(1284,508963389318815791),(1285,563012082606768164),(1286,16980336855),(1287,139104932954300),(1288,56628540219439),(1289,34088551882790),(1290,37783101318059662709833774),(1291,34156176249234388490338350),(1292,123709890871443),(1293,137455665397953),(1294,76473634987712128990462130),(1295,53332622934081),(1296,8855464076159572877366),(1297,563003284097843253),(1298,138000387637410),(1299,562985691106377760),(1300,136903761657940),(1301,563017031214440493),(1302,1153027619828400290),(1303,2515281265274554580000935961165846),(1304,136352260620342),(1305,77378373754336009945727084),(1306,563000536660975669),(1307,10133700628),(1308,563017029805252677),(1309,32038674276312695781498884),(1310,12819202210),(1311,9002857885867559002276),(1312,123317111758947155528237120),(1313,120958897053836),(1314,46732935602212),(1315,7121298999747529744529),(1316,1139532216055480488),(1317,67623992074260),(1318,508960090381361169),(1319,7084360464604760604757),(1320,563009333223923732),(1321,609126650177158998776142250116),(1322,463924642386616327),(1323,563000536661000252),(1324,1126021967399051474),(1325,14765744338),(1326,46732801359908),(1327,1126004373065261234),(1328,309517049787042102961060036652),(1329,1121500773102297223),(1330,122058542596243),(1331,262462633466178955450008305686),(1332,2150150838898976585444420363845654),(1333,1121517267924459668),(1334,62126769537041),(1335,9224227824150620070042),(1336,10134659104),(1337,1153060609338491070),(1338,30240126844950),(1339,47833453879334),(1340,563017031214735452),(1341,1841981044291584004),(1342,29139205685253),(1343,120960574783635),(1344,563000534983155732),(1345,75566940623001156706558099),(1346,135255903944891),(1347,120960977436820),(1348,9150233644884560453692),(1349,262474421489161483201370275844),(1350,563017031214342189),(1351,123709823836368),(1352,59380406312996),(1353,9445602261634590720145),(1354,9445602263833815302289),(1355,2150190451166623586725043672072196),(1356,1153060606720876727),(1357,13892968602),(1358,936845491261546632),(1359,9445872500154771898576),(1360,990895283725566097),(1361,15369306214),(1362,633897844481704544926036197520),(1363,127008694296791),(1364,972895730301067411),(1365,9335151512112162635938),(1366,88255274473445787856699396),(1367,837766848812695697),(1368,106115557081250),(1369,9445602263833815384226),(1370,1153058960070942910),(1371,60480052568102),(1372,756683909819277361),(1373,139104597278913),(1374,53332488618049),(1375,569516195697485668369336287366),(1376,1121518367436087446),(1377,9445602261634725052578),(1378,1153045214430691533),(1379,1153060607929024717),(1380,626468994951359375908892221589),(1381,9445818439364976771234),(1382,1153045214162247888),(1383,563017031214735420),(1384,77380513828852892930859183),(1385,563003286044188704),(1386,8781474434586324025489),(1388,7637807827212045525128),(1389,9002857885867424759941),(1390,869295895434641574),(1391,936828446482432135),(1392,1022418282630906004),(1393,140754468397151),(1394,1013428677844189334),(1395,8191178622027722571921),(1396,508963389520404559),(1397,1031425481885761669),(1398,9076874545743393079471),(1399,31133308234804865431420944),(1400,106115154485398),(1401,1013428677844287638),(1402,1107991623554752675),(1403,1126035161671917631),(1404,56631627399206),(1406,9003024538846994514068),(1407,609136019573626447386241253544),(1408,9335065929974743187604),(1410,1747442840008957956),(1411,77380329338910101019656354),(1412,1842020078497988625),(1413,32040223973969267557703684),(1414,604183958513105492052281958460),(1415,125908847091925),(1416,119860794556561),(1417,9445840973305092604066),(1418,62127776047141),(1419,454899300049461268),(1420,563009333827960868),(1421,32039670540121858879045636),(1422,1080994217999302821),(1423,633901773785977887723682726069),(1424,382843355748802580),(1425,1153060609338359998),(1426,869296994543485073),(1427,218256749289476),(1428,15053052129185513554001),(1429,7822234720708013883476),(1430,508967237811044429),(1431,1130507972356915350),(1432,1153045214564942041),(1433,98967388733492),(1434,1153054009650938018),(1435,968371786755506323),(1436,14429888659),(1437,604171565363247440832281976853),(1438,307043285955912527111399260236),(1439,490942942623146004),(1440,47832917008403),(1441,4161200147),(1442,1139543209560957090),(1443,15053043121986124595276),(1444,53332421550148),(1445,1085491220020134095),(1446,77380587588827933520355534),(1447,47833453936695),(1448,37480611392548597437677612),(1449,999903580948406407),(1450,16980304065),(1451,1139531666433941652),(1452,120960709206197),(1453,9003002018649834406069),(1454,1139531116745236676),(1455,118761685926095),(1456,1139529467276443853),(1457,9335169512216416657528),(1458,8117540287063797440645),(1459,981897982156210240),(1460,936845489248206981),(1461,936845489248239749),(1462,114361021636741),(1463,16174612600),(1464,508967235126427693),(1465,130299712094288),(1466,140750441906352),(1467,508966136890007569),(1468,932341889620869256),(1469,981896880765149317),(1470,792728651904958600),(1471,139104597319868),(1472,8855450585157538005104),(1473,508960090381459488),(1474,7584178256),(1475,990910129817288885),(1476,309522188201296226113074610220),(1477,563012082607079492),(1478,563003285440167968),(1479,16912310332),(1480,1139537163856953408),(1481,77380587615855029379383470),(1482,869298094525046960),(1483,4612194980717128228900),(1484,2150158270771006109236278386393132),(1485,3910998008641286946860),(1486,15369306224),(1487,8389484636),(1488,563003834994483255),(1489,972895730905170070),(1490,68725651243067),(1491,1126030763626258622),(1492,9150521906049252991096),(1493,68726725025851),(1494,1117010915222388856),(1495,614092011044941609281114112148),(1496,37480832969669508069965873),(1497,132504104698032),(1499,33853834064321745236099088),(1500,127008492937429),(1501,3099395315889445421062),(1502,74356059178275094828253334),(1503,1108007568553975958),(1504,1139545961830138078),(1505,140754468716727),(1506,279804977871408416812245041188),(1507,1139543211775811774),(1508,981897982156111924),(1509,30239858483222),(1510,68725651152941),(1511,68726255427661),(1512,68725651284027),(1513,68726255394893),(1514,56631425687559),(1515,56631627227183),(1516,59380540940324),(1517,262473817100029646078455365636),(1518,15369404468),(1519,463924644199129120),(1520,16644874360),(1521,5435883867156147364742822828769284),(1522,436900846203306001),(1523,59380540940356),(1524,1153060607123324980),(1526,3910993502292410744876),(1527,9335169515514951745656),(1528,141304223629376),(1529,418872699906048006),(1530,141295566585920),(1531,7181320242),(1532,1153054011261960382),(1533,10773353456489376153604),(1534,56631627014151),(1535,68726255132717),(1536,108312969494662),(1537,62129655373895),(1538,1026940575633997924),(1539,18777495598732707710880011305603153952),(1540,623997346814183088106639982782),(1541,9003002017000365523125),(1542,132504104698001),(1543,1139536056761974838),(1544,90716957876292),(1545,441397847687389234),(1546,11342733414),(1548,1013416031379857570),(1549,792729751416569992),(1550,8154397726069541183630),(1551,1085481321462112396),(1552,262470492037476325645896499244),(1553,8043748802220791185540),(1554,633901773896676373164203933905),(1555,277331515939669833294834925612),(1556,100066900344886),(1557,139104395632813),(1558,981902380337037398),(1559,189339914732778927354740637188816612820814953655115782),(1560,972895731106373767),(1561,9150670546281929171064),(1562,9076798001594171441302),(1563,50583642480708),(1564,1139547059999326328),(1565,42041784868921391234281073705487712401),(1566,1468220762757849127),(1568,117110941868213),(1569,9445818439365111021713),(1570,8228184690818836168840),(1571,53332488609824),(1572,1139543211305771170),(1573,122060489080982),(1574,77380329338910100952621218),(1575,1031448024491663570),(1576,118209849516210),(1577,8707854109071898083473),(1578,139103590523025),(1579,436884902009765905),(1580,1098981675520925859),(1581,9261364504478491115668),(1582,123709823836367),(1583,9297978721614351212598),(1584,4612194980717128228932),(1585,869295895300309140),(1586,1000287592003342115796875902982),(1587,1080983771162443888),(1588,118211795656837),(1589,68726725247067),(1590,563012080190726176),(1591,77380476935390587122335950),(1592,999917878961954951),(1593,118209849516213),(1594,1153060609002741965),(1595,1085481871150817420),(1596,10847149439983603335191),(1597,7859141737249454276770),(1598,792713258406576263),(1599,463906499438460975),(1600,1842000837849948164),(1601,463901001544548359),(1602,2150190451166623604740542028726276),(1603,56631426162767),(1604,62871226962398830050476096),(1606,120410953269398),(1607,120411020517574),(1608,139104395968695),(1609,563017030878896181),(1610,1153045214564909263),(1611,140752589619407),(1612,9187451443338951557268),(1614,959367338091946117),(1615,626471413245742985883552489677),(1616,9335065929974743072916),(1617,224853684822022),(1618,103914922221588),(1619,563012082606833724),(1620,4612235513113438953532),(1621,1139534415213011077),(1622,4612194980715181908021),(1623,4612194980716792520757),(1624,1139545961628442814),(1625,855780146803818641),(1626,508960090381090833),(1627,137455464095937),(1628,1837528577726980174),(1629,9224444015624163000482),(1630,3689691126247949647876),(1631,604183654732200676539210301572),(1632,936845491127328904),(1633,2150185501522381808961020984721414),(1634,564557484216872358152156381316),(1635,100616589467780),(1636,99517077823622),(1637,959366237707739270),(1638,1153027619828285585),(1639,16980287681),(1640,42041338606386463590128241660679798920),(1641,50583239802933),(1642,454917440850173957),(1643,1153043563351048354),(1644,139104932839614),(1645,77379443638467942919012514),(1646,58337681405932864185581713),(1647,136348636741648),(1648,1107989974287311011),(1649,141304223498304),(1650,436899747497435168),(1651,563003285842878496),(1652,563000535318634528),(1653,1153054010859307223),(1654,7305671852795540676743),(1655,47834259308599),(1656,9187469459386929922181),(1657,53330676203540),(1658,549493036112338997),(1659,7231862348606625349765),(1660,32989308690452),(1661,9445818456959444811991),(1662,120960776315013),(1663,7859123705255805616180),(1664,1013431976714764433),(1666,463926293466570784),(1667,441397847553171511),(1668,15053020599040051159118),(1669,1153054010859184318),(1670,132506252411088),(1671,1031443076219551892),(1672,1153060608667254977),(1673,9445602263833815359650),(1674,140753462108350),(1675,140753663287486),(1676,1139548160517644476),(1677,9150544409203177455736),(1678,292763115857379348),(1679,123709488251030),(1680,77380587633871627650441309),(1681,8191210148325296980110),(1682,454892702778163205),(1683,9002984002601856114836),(1684,1153058958460068023),(1685,131398552535110),(1686,9076798002144061571207),(1687,1080994217999245484),(1688,1121518367436087431),(1689,562996687028019253),(1690,9076798001593970114695),(1691,139102651064525),(1692,62128917299217),(1693,118761685901447),(1694,4612194985664661921840),(1695,9002857884217955917972),(1696,1139548158973935725),(1697,15101255815),(1698,1319609671501783044),(1699,140752589652176),(1700,9445872508401511735444),(1701,1031448024491663508),(1702,9003002018649833898131),(1703,77380144857966262831538351),(1704,1139545961628704990),(1705,123709823844559),(1706,140751515803838),(1707,9445872508949925126306),(1708,1013431976446263501),(1709,1153058410180829368),(1710,562985691106394148),(1711,8191165084833983938612),(1712,936861434247258248),(1713,9003002017000365596820),(1714,139104395911343),(1715,53330676531260),(1716,1108005919353659542),(1717,9076798003793396162710),(1718,7932955736241568268438),(1719,139104396026076),(1720,1648379043718479911),(1721,137454927200439),(1722,15503622196),(1723,1139534415213011140),(1724,139104060448981),(1725,139103120875733),(1726,563009333223759925),(1727,8449437548707872800916),(1728,16711581748),(1729,100617260679318),(1730,9002857885317668872340),(1732,9335151479123860553876),(1733,7969930297429825036421),(1734,68726725238869),(1735,423386197419933718),(1736,981901280825409620),(1737,1040432681274720422),(1738,9224371956932157210771),(1739,1153060606586691772),(1740,10847149439983603335174),(1741,959359089606967428),(1742,139103322136766),(1743,123709689569415),(1744,51682885484599),(1745,17593662578695),(1746,1080985420899663984),(1747,1837536825943253050),(1748,563000534513369133),(1749,75566940622994009411387555),(1750,9445872510600199266466),(1751,5839044627),(1752,74356059178275094828277929),(1753,5192923322693485305482959911313461),(1754,990909030104211589),(1755,140753663287489),(1756,75566940595959759276490774),(1757,32040260853939467859697696),(1758,9002961468658854166676),(1759,9224471039422762508466),(1760,475426405851243791222517563456),(1761,9335151503865019818162),(1762,125908511531156),(1763,76473782561602588071436305),(1764,9445818456959444811989),(1765,9445746397716005191887),(1766,3099395315890183536646),(1767,51682885648403),(1768,16912310364),(1769,9445746397716005167311),(1770,9445746397716005191885),(1771,508962289807368260),(1772,65894242622850078675615876),(1773,67623992074276),(1774,1459226208289464324),(1775,47832447107091),(1776,855785096552431751),(1777,563012082741321764),(1778,14966948008),(1779,981897982155816976),(1780,139104932970718),(1781,3911142141423495249991),(1783,62127776063527),(1784,140752589652175),(1788,35738154803217),(1789,999917878961578119),(1791,7969952820925654245509),(1793,46733271195701),(1796,53332622811168),(1797,3763342978061292322820),(1799,307041169708493863709477290060),(1800,32038674249289996760563716),(1801,1992455546985175367684),(1802,1747451633954234372),(1804,81073589989720068),(1805,1139536064815734932),(1806,1008926177124515936),(1807,32039854985043494433767428),(1808,60480052158502),(1809,495452587550883862),(1810,999917878961954963),(1812,32040076413534074370113612),(1813,9002857885317668872356),(1814,14610298741271156154444),(1816,8117540287063663362181),(1820,47832917008437),(1821,7969930297429825233041),(1822,563003285440184340),(1831,53332488618001),(1832,62128917282833),(1835,51682885427238),(1837,17614360175956980680733000241349042180),(1838,549493036447842323),(1841,121502545084448),(1842,2150190451166623618253540068524053),(1843,1315079681447600149),(1848,262470492037476325643882905604),(1850,55531914371117),(1851,15089914069593136472110),(1852,120958896783493),(1853,9076901570639759335590),(1854,563003285440045109),(1855,53330676531248),(1857,123709488275664),(1858,14942326625993236824068),(1859,68725584339012),(1862,46733808074805),(1864,15089936610131060293671),(1866,1013431976714756304),(1867,1013430876733210772),(1869,51682885673015),(1872,68726725271643),(1874,123315045795675641727402016),(1875,224855966539780),(1877,68726724976693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196423a8bdf1c1d 0x243c51780a50966 0x13ec70487250526 0x97c4ad856b0ad2) (w 0x46a052c6bd0092 0x1fe437480cb185e 0x208c07880f50c6e 0x12cc23a8e0e8e4b)) (q (w 0x1d42e987248ee3 0x10f42d1825f1002 0x1a246e3856909f6 0x69467647258ad6) (w 0x2adc140865e9047 0x208c3eb42818afe 0x203441d87910d42 0x1ac434485831506))) (q (q (w 0xa042e9835b0d3a 0xd6c70784e504e2 0x12435e83a9095e 0x1ac46e384fb04be) (w 0x3d4076843f0d12 0x10fc704877101e2 0x1a246e38aef0e4a 0x1af4024856b0ad2)) (q (w 0x12bc13842818d62 0x178c2d485ab06b6 0x1c9414085e50bc2 0x2946e38aef01da) (w 0x1ac44ad87230d12 0x10c23b8736814b 0x45425a84b90036 0x30ec6b042718232)))) (q (q (q (w 0x1fe42ad831b1792 0x382470784df1246 0x207c2b484fb087a 0x1d42b5843f0d3a) (w 0x22043588dc70ffe 0x21f4138835b01da 0x174c43686bd0092 0x1a24052886d0526)) (q (w 0x13ec39185a304be 0x3352052c95b0ad2 0x23fa138ca7d02f6 0x2340f242818ba6) (w 0x274461d86a10166 0x1fe4076831b0da2 0x1d47078475096a 0x242421f8449101e))) (q (q (w 0x12435e86b10526 0x10f4704825f0d12 0x256c2b484fb0ad6 0x20fc48285a31126) (w 0x2262052c723014a 0x31e20f2cbf115c6 0x12c4753801d1112 0x143a149c1150236)) (q (w 0x221a272c5350a6e 0x17a63588d730bd2 0x1c9629a85371309 0x16da149c75f0525) (w 0xa4e14980d3019a 0xa4c29a8b290e49 0x20f444a4771904a 0x17a430d87711156))))) (q (q (q (q (w 0x12435e87af03ca 0x1af46af85330b46 0x79605285330b46 0x18cc3688be711fd) (w 0x21246b98d7b18ce 0x1004202832f1132 0x1af427d84e507f2 0x29429985a30092)) (q (w 0x35c42d645e98d62 0xa4c32c84ab104a 0xa4e3bb83e30fc2 0x14b403a822b19a1) (w 0x2124409835b1ae6 0xa4c222832f1132 0x97c2f4856d087a 0x14dc29987230b46))) (q (q (w 0xa4e35880a50a6a 0xa4c44a8c91121d 0xa4e05285330b46 0x10145f38d731851) (w 0x14cc2b684e50802 0xa4c3b8861b0d62 0x12412f85a3014a 0x1f341b844458d7a)) (q (w 0x1114221863d0f4a 0x12435e87710c3e 0x29429a85370b46 0x452222c29303ca) (w 0xebc13581191366 0x20942d48bf70962 0x371c22285e10bc6 0x79405286890d62)))) (q (q (q (w 0x68456a42938526 0xc6c3688c3a888b 0x1d429687f90166 0x1ffc39284ab887a) (w 0x186c11588811b8e 0x2f0c35886eb0dde 0x21f440f869d06b6 0x1af40f2829310da)) (q (w 0x168c12f86890092 0x79605285330e46 0x2612149cc210511 0x24246e3880f0956) (w 0x1bac377861b0456 0xd6c5e186b11722 0x224c482883f0d3a 0x14cc29b853503ca))) (q (q (w 0x12435e8723014a 0x2962d1825f0d12 0x79644389ab1131 0x1b5424c85831b85) (w 0xbac3fd8299008e 0x2fc40f282c504e6 0x11e35886890d7a 0x79612f87bd0149)) (q (w 0xd3c5918263163d 0x98e3798321059e 0xc341ad80e11b81 0x98c44382c5193a) (w 0x11e29980470c6e 0x276a131c32d0149 0x2f642c78177071a 0x15fc34486d90bde)))))) (q (q (q (q (q (w 0x454065852d05d7 0x2f9a131c0a504c6 0x1c543bb83910be6 0x3d40788c790eae) (w 0x14dc2bf82630962 0x168c44a81e50a6a 0x168c19788991852 0x3382131c6b104be)) (q (w 0xbec3fd8d670666 0x230a186c2c50d3a 0x31640658181146e 0x9cc1868d85147e) (w 0x1a24131830d858a 0x2942d081e5008e 0x1652023c25f0b46 0x97a0f2c01d003e))) (q (q (w 0x11c2d188930b96 0x11e12f80a507a2 0x57c2d18ccf110d 0x1e0c6bd40a5808e) (w 0x1fe4169845f16ce 0x98e03a8ccf0d62 0x322420488fd0c2d 0x37c68c8c3b0fce)) (q (w 0x1ba4368831b01ca 0x12b4401807504c6 0x1a742968ccf104e 0x57c12f86890d62) (w 0x11e052804702ba 0x2172052c00d0711 0x1a2464f425f808e 0x12a131c4d50a3e)))) (q (q (q (w 0x98c3838455153e 0x97c28f84d508ca 0x98c35285da84c7 0x1bc46d68d9c8643) (w 0x1b646528850865f 0x19dc3398ac90b3e 0x354c02543d18196 0x352c5ae83d10c1a)) (q (w 0x1354190839f189e 0x11c344885d0a3e 0xf4623e8a5a8643 0x2292204c5d70641) (w 0x333c67180470782 0x320a1e0c0470812 0x26543b2871d01f2 0x1a244bd40f9866a))) (q (q (w 0x38443f44558a3e 0xc4420987f713aa 0xc4641b82c5193a 0x1146228845d0019) (w 0x1a2418883570b01 0x34c38e4311906e 0xc741448995019a 0x17ac6dd826706c6)) (q (w 0x11dc0788db88933 0x25641d78e128957 0xba432f44ad956e 0x1ea419f847505da) (w 0x1e00387170f12 0xba607a83af0971 0x12ac70e83f9000d 0x23bc36e855b0aa6))))) (q (q (q (q (w 0x1e447869d0666 0x12b219fc4771b9d 0x17b400384ab83aa 0x330a003c88f0afe) (w 0x1c272c27101a6 0x17b457482e9067e 0x1e47784990afe 0x160613580cd0f61)) (q (w 0x1d742c084e50959 0x2adc4ac83af0336 0x1a272c57f0bda 0x186c53986eb0a66) (w 0x1264447869d09ca 0x1e19986b111de 0x14b419680e705d5 0x1ac400382eb90ee))) (q (q (w 0x38e41754007808e 0x111418d42eb808e 0xda4065822f0222 0x1c7430d87cd18ca) (w 0x20dc477833f095a 0x223c479878f1016 0x1116255888e86d3 0xa2417284eb03a5)) (q (w 0x33405f831d0cbe 0x111423b80f104d6 0x15fc35e83690a66 0x275a0e9c6b111de) (w 0x22dc1c887b50896 0x9c4069859318ca 0x23bc2bf81d302f6 0x23cc3c786b115d2)))) (q (q (q (w 0x12b429981d483a7 0x74c002800105d2 0x190a0e9c88f0d62 0x8cc30f831b1a82) (w 0x1a2429681d30412 0x23cc35882eb106e 0xc4443b41d3808e 0x1c175888f03a6)) (q (w 0x115402388f30d62 0x1e1e083210812 0xbec3788db3181d 0x23ac28f86891322) (w 0x64c43c41d3808e 0x80c30b840f03a6 0x147c6bc86f11322 0x11c344800711d6))) (q (q (w 0x1e19085d30812 0x2aaa0c9c549137d 0x1a2441f84550a9a 0x11c00388ed0a3e) (w 0x1c2e98320800f 0x11e1a08a6e800f 0x74e00385cb04bd 0x1a12fce7516a1)) (q (w 0x1c8c00342e58b96 0x1b6458e829c85d7 0x22d40d783188623 0x19dc23e83990622) (w 0x328433686730cf6 0x135428f86891602 0x1c13180e71036 0x170417281d305d6))))))) (q (q (q (q (q (q (w 0x1c6c3b64007800e 0x16ec2198634835f 0x19cc59784c9044e 0x74e34e86e50dce) (w 0x89e48285cb10c5 0x1e8a131c2cb13cd 0x16ac02683b1037e 0x17840e783df0b52)) (q (w 0x22aa0dfc2270bc6 0x12fa113c87d1926 0x10744b742e58cce 0x19bc52f42eb990e) (w 0x153466b43118cd6 0xc863788b4c863b 0xcba1a0c5130aed 0x20bc09384f90cce))) (q (q (w 0xcbe6bd86b30a26 0x32da1b4c2c913a9 0x5d433e43918d36 0xc9436b43c182e6) (w 0x1c242688340864b 0x12443a44098a7a 0x198473d440f90e6 0x112e0038858888b)) (q (w 0x14fc69444998092 0x1c02487e48957 0x20cc0cf885a895b 0x21a2204c4090e12) (w 0x2162272c84b033e 0x135c57a84eb833e 0x139434b82cb12fe 0x102402482cb8e12)))) (q (q (q (w 0x20bc0cf849889cb 0x102402484e5000e 0x1c24275419f8e12 0x102400382ca8813) (w 0x1c2cc884a8597 0x12fa165c2cb105e 0x20841fb4409876a 0x35dc28f83271b2e)) (q (w 0x1c24419882f0996 0x308c55483848933 0x35dc6558d371862 0x216c0cf847b0996) (w 0x67c165849910b2 0x13ae2a18dca89cb 0xa92289c8330759 0xb2c0cf87090932))) (q (q (w 0x4244f942a589ca 0xb2415083ad0597 0xeb615280490a26 0xa9424cc04910b5) (w 0x134420442a5875a 0xc404344098a86 0x3252018c13f027a 0x12c043c4d10a86)) (q (w 0xeb40cf8709158e 0x21620cfc2a509a2 0x1246c842a58932 0x19dc2de43ad985a) (w 0x354224cc69f097e 0x198417244e58d36 0xf4628c83d085cb 0x144e2fc85f11269))))) (q (q (q (q (w 0x6e08c801b0229 0x368429b85dd07c5 0xc1c17f82310ed6 0x1606673836b06de) (w 0x164e6748bd10ec9 0x45408d803f17b5 0x1ac436c45998c9a 0x16ee1a489788b47)) (q (w 0x4ae35a83150255 0x2c6a18ac4ff07c5 0x1254248803f003e 0x16b22f4c1150236) (w 0x2ff408c80410086 0x8c41198bb68c2f 0x1a4407389b68463 0x19ae5e5836e8c7b))) (q (q (w 0x46413680411c21 0x19ac15582af0036 0x19ec25f46b59686 0xe2425f46dd8cde) (w 0x2e1c3f24707870e 0x1b1a391c4fb0a0a 0x222a392c6cf1712 0x228a3b8c88d0092)) (q (w 0x150419747838046 0x1dac3ef8604865f 0x1e462218b2c8c0b 0x1ebe35686ab1429) (w 0x4623d8c7b30c81 0x1c46547b582b6 0x153c5e447bd8092 0x1c20747df8aaa)))) (q (q (q (w 0x14541fb440f90ea 0x2c00987d48fef 0x1a241e047fb801e 0x11846ac482388f6) (w 0x1fde29287f688c3 0x38a2425c6910539 0x1ac4411487f880a 0x13962a284e49047)) (q (w 0x4c444c5cb0fa9 0x1b3a45ac00f0016 0x20fa4adc49f09f6 0x16344ad496f9112) (w 0x1a6c411495b871a 0x25e62e987d49047 0xe6c4bdc60d0b3d 0xe6e343817502de))) (q (q (w 0x7024bfc52513d5 0x14bc4b086d90c1a 0x10d421c85b48383 0x10e60ac84358d36) (w 0x12422daca0d07ed 0x17643ea498588e6 0x2646007800b0026 0x144428e844f07ed)) (q (w 0x2b124d5c5770af6 0x14fc1fb89b38a3a 0x26ae37f89ab0a92 0x212a4dbc34f104d) (w 0x288c17d881f01ce 0x1f9442789b71ace 0x5cc0098023095a 0xccc0b7800f0016)))))) (q (q (q (q (q (w 0x1d843b7823e9097 0xc043238641041e 0x39c14e49b78be2 0x208c3f849bf903e) (w 0x3c009800b095a 0x3c009800b118a 0x1ddc21184e693a3 0x10841d8879d0f46)) (q (w 0x25643c88ab7009a 0x362440f49d59086 0x5bc0b980cb01ae 0x157c2818b3c93af) (w 0x10644eb849109ce 0xf04236848107ee 0x275441d839b0d0e 0x4c00587f10d7a))) (q (q (w 0x2c4bc439b801e 0x209a4eac00f0026 0x27ae0af89db96aa 0x28be2d58c3d0b51) (w 0x15fc4eac9d51075 0x210c3d4879f145e 0x27ac2b5843f0b62 0x1fc434d86b10736)) (q (w 0x2c009800f095a 0x1a6c1cd856909fa 0x12b43f889eb0d62 0xe6e00780130016) (w 0x35c4eb868b103d 0x124c00f806693af 0xf043f3846d1b8e 0x1ac434d868b12c6)))) (q (q (q (w 0x46c08a803f09f6 0x275c2f48d090e5e 0x12b43f889eb0b62 0x210c00780130016) (w 0x1eca4b1c39b0c3a 0x187c68e87cd1c06 0x276c421861d0f4a 0x17a427e89631052)) (q (w 0x16c41cd861d13ae 0x12b43f8884313d6 0x25bc00780130016 0x2c46289d1105e) (w 0x318a1cdc00f0026 0x32c0b7881b059e 0x141c3b5863092c7 0x9c36788ad0a0a))) (q (q (w 0xdc435f820d0472 0x258c3f3815f1ace 0x3c009800b1086 0x18c61cd884f0be2) (w 0x1c6c4b1c15f00ed 0xb143a587e70fe6 0x206c0be86ad059e 0x3545cb81f10d8e)) (q (w 0xa74348882f0a0a 0x207c31882fb052a 0x32c421816f02e6 0x17c400780130016) (w 0x12d2318c39b109e 0x20cc753896f9c5a 0xe54266879b0f2a 0x141c1c68659093e))))) (q (q (q (q (w 0x2c642ca859109f6 0x4c00587e51086 0x3d44b74595801e 0x13341ca88330f2a) (w 0x256c32a850717e6 0xa1435f8acf0d9e 0x34c06687e50b2a 0x210c2f8863101ae)) (q (w 0x4c005839b109e 0x31aa2cac0cb001e 0x16dc1f1863189fe 0x10440d4846d1242) (w 0x167c2f7861907f2 0x1a341cf88330fea 0x3343f28dc50b82 0x4c0eb80d701a6))) (q (q (w 0x5d40b7800f0016 0x1e6e065884f1086 0xc7c425870f0dc5 0x1aa431a81a90cda) (w 0x186436483e50822 0xe7c419859f0bde 0x7740ba81d71b8a 0x2c462884f0aba)) (q (w 0xbec2e0800f0026 0x5bc0b9868f053a 0x14145868a569097 0xa7417d884b105e) (w 0x20ec3cd881f0d1e 0x5cc31b80cb0b2a 0xe6c427817502de 0x195c36182888b2b)))) (q (q (q (w 0x1fcc16289e28d87 0x1e6e007800b0026 0x35b441483331445 0x3bc3f887f30f36) (w 0x7944b38e1901e2 0x45408d80ed007e 0x17c40b8817302be 0xe6c427859513aa)) (q (w 0x1fec00780130016 0x212e50487688f37 0x23042bf81790602 0x20a43f987f512fa) (w 0x71416782c90b96 0x5c03382570e5a 0x213c421817102de 0x2c4ea85950736))) (q (q (w 0x209c3fd800f0026 0x1fca490c0610f36 0x4c07680ef0f5a 0x4524b7c00f0016) (w 0x25bc002892102ba 0x16543fd879b104e 0x1fec2ca896f022e 0x3052002c79b104e)) (q (w 0x3864020804315f2 0x25be08a811702ba 0x15ac32084ff168d 0x248422485dd1ca2) (w 0x210c01f81130e42 0x17c43fd800512de 0x16544ea839b109e 0x15fc0bc884a8227)))))))) (q (q (q (q (q (q (q (w 0x20a43fa8eab12fa 0x71438e82cf0b96 0x1fcc03a825701e6 0x46c0ae87ad002e) (w 0x5bc4b780ed0226 0x27542f8884302e2 0x2c1cd884f0b2a 0x209c3fd800f0026)) (q (w 0x3492002c0050f36 0x714167882904ce 0x5c3f9807504ae 0x46c076815d0f5a) (w 0x209c00281e5022e 0x27542f887fb0f36 0x4c1cd884f0b2a 0x5c40b7800f0016))) (q (q (w 0x2c00987d50bb2 0x2a446924005801e 0x19cc6d5411382f6 0x1656290849e8737) (w 0x5cc17d8305137d 0xb3c3ea479b82de 0xfda3fdc9490f5b 0x360a425cd5312fe)) (q (w 0x24860b881730212 0x212a4b7c48d0d9d 0x13ec2a284d114b6 0x1a3c3eb85f10d9e) (w 0x2c00288370cce 0x212a4dfc00f0026 0x151426883c10902 0x1b3c35484fb0d36)))) (q (q (q (w 0x1441b85f1159e 0x13ec068859e9097 0x119c4bf85750c32 0x1514536801709a2) (w 0x18dc4df884b1076 0x20dc0ba816f03ae 0x2c35e882f000a 0x1fea068c00f0026)) (q (w 0x212e41d87fb8d1e 0x13ec26886ff036d 0x1441b85f10d9e 0x344413831f1096) (w 0x3c009800b04fe 0x34417d87fa81a3 0x3c009800b04fe 0x1fee2e982da836f))) (q (q (w 0x6dc3fd8e2b0fa9 0x9fc0b7868f1292 0x3c009800b1322 0x38420dbc0d105f6) (w 0x1dc07980ef03ca 0x1fee42181150236 0xd9c323843d151d 0xbfc00288370ff6)) (q (w 0x17c452884fb060e 0x1fec16287f28ff7 0x2c00987e71036 0x296c1fb484b801e) (w 0x1344496897f0fee 0x198400288370a8e 0x212c065829d0cce 0x1f5c17d816f02e6))))) (q (q (q (q (w 0x212e007800b0026 0x32c3fd82cb0fe5 0x5bc3f3884b052a 0x4c00587d705f6) (w 0x198c1c842cb801e 0xb2c17d827f1292 0xb2c3d68005106e 0x6dc007800b0026)) (q (w 0x213a068c82f01a2 0xcb4002883716fe 0x346068884f0d16 0x20dc06885210c79) (w 0xe641cd40d1800a 0x135424f84a11aa6 0x1f9434880e70a42 0x231406888330046))) (q (q (w 0x3c00580131322 0x2bf20dbc005106e 0x39c29081b70cda 0x20cc01187e50d22) (w 0x2314002883701a2 0x3c009800b1322 0x50403f83f681a3 0x1f941e885211386)) (q (w 0x230449583330196 0x12a43f9810d1c72 0x3c256884f060a 0x1e4a086c00b0026) (w 0x51c1e883f708ae 0x1fc09e81730582 0x5c434e85210282 0xc145368017021a)))) (q (q (q (w 0x1f9c0f181d70662 0x3444148005106e 0x264446284ad109e 0x51e00780130016) (w 0x12dc27085f71bd5 0x197449f86cb0d92 0xb0407688430cae 0x43434e817306b6)) (q (w 0xcc41828a6d002e 0x213c3f381e303ae 0x23140688829095a 0x1441b800b1322) (w 0x6de007801302e2 0x32c06b81470fc9 0x4341ad81b70512 0xcc41828a6d002e))) (q (q (w 0x213c3f381e303ae 0x23140688829095a 0x3c009800b1322 0x20ba086c005106e) (w 0x13544d541478046 0x147428883f6836f 0x78e37f8d4683af 0x43400281b7106d)) (q (w 0x3c4c888c5028e 0x18d2086c0130016 0x18dc1a786e7010e 0x20dc37f854503ba) (w 0x2c08687f1000a 0x51e45a800f0026 0x4c46089210fe5 0x213a0eec00f0016)))))) (q (q (q (q (q (w 0x77417d83050c92 0x51c3f380d701d6 0x15140688829105e 0x4c005810d0fe2) (w 0x3ae0028837001e 0x29b400b85211a01 0x1441b84cb0a8a 0x208c42787e7060a)) (q (w 0x20a408687f101d6 0x4c005800f01a2 0x3440db80ea81a3 0x2b9a002c005106e) (w 0x1a6c25f40d18212 0x141c4838709a2 0x57c70e40eb8a8e 0xf9c1f683f301d6))) (q (q (w 0x1564264410d800a 0xd541838994828f 0x1fcc345830c836f 0x1f4c49886b51052) (w 0xb2c07681468597 0x8e434d8389070e 0x3874086836f0faa 0xfcc1f383ed01d6)) (q (w 0x133424e42cb800a 0xc360028389070a 0x15b421e84cd1c75 0xe1c1c2830d09f6) (w 0xfb40758e1d021a 0x1a2400283f307ce 0x24cc00b82cb0fca 0xfb40758e1d0faa)))) (q (q (q (w 0xb2e00283f307ce 0xe241c384cd0989 0x2b4c3f2430d800a 0xe1c264830d0a66) (w 0x1fb434d810d0712 0xf9c1f680eb1c3a 0xc36084800507e6 0x3a8459443318596)) (q (w 0x1c8c2b4856d0c7e 0xc1417f88290ed6 0x1dc1b7823906d6 0x1408683850fa6) (w 0x3ac70e83310fe6 0x141f983e707da 0x1c1a165c2cb0fda 0x1a6c002855909a6))) (q (q (w 0xe5c61b8b288663 0x6c53c856d0b62 0x1dac26687990fca 0x1b9463681b70d52) (w 0x1af439183310e1e 0x387408683850fa6 0xf9c1f6835f01d6 0xcdc199863707e6)) (q (w 0x132438380ed066a 0x141c483870ab2 0x2dc20dbc2cb0d36 0x1c743b483550472) (w 0x33cc08c8041019e 0x1063e982ad0036 0x186c02084cd0fc9 0x1a2c33e86eb04ca))))) (q (q (q (q (w 0x3b40db87ed0d62 0xcd42ac84c90e0e 0xe241c3838b066e 0x3ac70e869b021a) (w 0x141f983e707da 0xc32020c2cb0666 0x6de02087f30d7a 0xb2e139868b1b85)) (q (w 0x1fcc16581b70fd9 0x141c583890082 0x1a6c26687068083 0x24c43f241b7800a) (w 0x104414810d036e 0xe1c0a380ed0ab2 0x106002869b0712 0x43606780d50e39))) (q (q (w 0x28ba0dbc4cf1931 0x3012165c7a90f3e 0x244558430d8ba6 0xe2e2ac8a1a8663) (w 0x24ac4a18da914cd 0x20a43d682948737 0x5dc14280cb05f6 0x14145cb8a510d9e)) (q (w 0x1fb42f884cd0fca 0x2d9c0758e1d16aa 0xf9c1f983ed0082 0xe241c38559097e) (w 0x25e43eb869b000a 0x3ae03e81388083 0x45430b80f11c31 0x230222bc57f0236)))) (q (q (q (w 0x1fcc71c8a091736 0x1f41a28a470592 0x1fe412b8ab1016a 0x27422b815f16ce) (w 0x15fc0898e1d0fa6 0x172c3fa8bd902f2 0x12b43f685f10faa 0xf9c1f68041185a)) (q (w 0x276462800507e6 0x8ec31ac5371345 0x191c2b584ff046a 0x5742248e510bba) (w 0x141c27f86348477 0x191c2b6856b041e 0x33422b46358c82 0x185c1388dcd1c32))) (q (q (w 0x172c3fa857f17ce 0x17c4755823b0886 0x10461684ad0fda 0xf9c1f683f30fa6) (w 0x18d222bc7d5000a 0x1f4c22b864717fe 0x12b43f685f11d56 0xf9c1f68041185a)) (q (w 0x376a22bc00507e6 0x18d6546830902f2 0x159432d89b7050d 0x18d42f88b190b22) (w 0x158408784b48c7b 0x2b3c36786550d86 0x10f404e46498be2 0x19244db8285013b))))))) (q (q (q (q (q (q (w 0x115c0af86350c7a 0x3aac11d801700ea 0x387425687ed0be2 0x1f4c26c84d5118a) (w 0xfb41f98041185a 0x121c3ea800507ce 0x26dc03a809c8c7b 0x1f4c70e823b002e)) (q (w 0x18d42f88eab0faa 0xf9c1f68041185a 0x5e182800507e6 0xfb41828b67196e) (w 0x27600283f307ce 0x32c04e8a4b159d 0x198c34186890fda 0x18f424e849f0cc2))) (q (q (w 0xe241c285d30fae 0x5a04ec7d5000a 0x148458c86cf050a 0x1a243eb87ed0be2) (w 0x27427d86830d1a 0x115c00b86488477 0x1046168e1d0d4a 0x141f983e707da)) (q (w 0x12b43f685d30fae 0x10461685d9118a 0x141f383ed07e6 0x148406584870faa) (w 0x2741c483850946 0xc3200bc0050476 0xfb41f980170c7a 0x5e3ea800507ce)))) (q (q (q (w 0x10461687d30141 0x141f383ed07e6 0x5e00b87e50faa 0x27634884fb1815) (w 0x1fcc3a58a090e35 0x39d417d8e2b02fa 0x1b3c0bb86ad0052 0x2c6453c8be70afe)) (q (w 0x172c3eb87f50be2 0x1fb41c4809d0ba6 0x12b404a87e50d22 0x30b41c285d9118a) (w 0xfcc1f383ed0082 0x5c41487d3000a 0x1061398dbe802f 0x167a00bc0170fa9))) (q (q (w 0xd9c39240958c32 0x19043238bcd041e 0x150c696420f8d82 0xc3629e8d2c8477) (w 0xd021b3c655096d 0x16456e43418de2 0xe1613982c315e2 0xdb222bc0cd0e29)) (q (w 0xaaa1b6c57f0bda 0x1d8438a83350172 0x2d0471c87368173 0x231c0f58a3a8c33) (w 0xdb41b8836b05da 0x28ea31ec57f0006 0x1132324c2e70006 0x1642226c57f0bda))))) (q (q (q (q (w 0x11345a886490d82 0x13a431e82e71cea 0x33405d865f17ee 0x16fa274c57f022a) (w 0x3400b45bf8dee 0x367c00a863d98ce 0x15f429f864988b6 0x136c37b85771042)) (q (w 0x1b060358ade8cfb 0x1b0e26b8941117d 0x15b2383c44d1345 0xe401a47158a0e) (w 0xe61238ab0806b 0x2b3a391ca671285 0x11ec0db47258cae 0x2ef413c81e6836f))) (q (q (w 0x10cc21b84c08f3f 0x14645bc800c886f 0x146400647ad8a56 0x7bc1b847d38a56) (w 0x100c5dd47e583ea 0x90419a81ae8fdb 0x1fce1338d5c835f 0x1dbc07a8da30481)) (q (w 0x8343b487610e3a 0x2fb23fac37106d6 0xbcc0a047f9841a 0x299c15542f38276) (w 0x208628c84a08ff7 0x12823c9c5210f25 0x212e348847f01c2 0x22fe28289290ad9)))) (q (q (q (w 0x231e61183b50019 0x13bc21684071791 0x25062008e289243 0xb2a4a4caa50dc5) (w 0x2f9a165c5b117be 0xd341bd49798be2 0x10fc4af434d8dc6 0x2646093815686f7)) (q (w 0x2ac24d5c1271791 0x9265168acb0492 0xe6561803906e5 0x13221b9c7df1295) (w 0x398a4dbc1090d46 0x114c43b87ff02ba 0x2f224dfc43d089e 0x26fe20389bf0a36))) (q (q (w 0x2f224e8c10902a9 0x2f224eac44f154e 0x393c3ff49db889e 0x113c22989eb90ee) (w 0x101c27d843d1792 0xf4c25f4a2d8a32 0x1a7c49083bb09e2 0x21d44ea89bf0a62)) (q (w 0x101c51688730046 0x13c655e886e87a7 0xd3c41cc8390dd5 0x2f2427984f50d36) (w 0x13c472887ff08a6 0x101c49084fb087a 0x2f221e9c3d31102 0xf4c43b844f0a2a)))))) (q (q (q (q (q (w 0x11944f543d3880e 0x13ec21e83d308d2 0x13ce49d892e87a7 0x21d40118a2d10e5) (w 0x21b21e9c96907a6 0x13ca27ac0f706b6 0x1602217c42f0856 0x8408d458182be)) (q (w 0x12fa010c0650146 0x28e34a84cf08f6 0x2dda3e5c5f10f95 0x119c43c87ff0be2) (w 0xf4c21e8c4f1243 0x25a62eb88509277 0x20a24dfcbd51905 0x9c58549eb8202))) (q (q (w 0x1bc423389e8945b 0x1ffc51bc87709a2 0x1c9c05c886c94af 0x386403381090176) (w 0x45408c801b0c2e 0x15fc076840f10fa 0x220c6ba887b10f2 0x8cc11c8bdd1b02)) (q (w 0x57c51b40b9847a 0x103c11e87ff0172 0x295a05ccd811106 0x220c207815f02b6) (w 0xb8412f40bb9b02 0x2ec1b78371089a 0x35d443d857f0172 0x1af45ee887910fa)))) (q (q (q (w 0x15fc6ba887a8173 0x21f45a84a379cea 0x168c2978bc894af 0x132437586670c5a) (w 0x85c32185590bde 0x1a6c1dd8c8d14ae 0xccc51b82fb05c2 0x1ac405c837106de)) (q (w 0x220c2078bdd10f2 0x2d4252bc6bd1b02 0x28dc52b887b089a 0x21f41b7837105c2) (w 0x28de35e8bdd10f2 0x11ec2668d3706e5 0x295e6c08883081e 0x1f7c1b983cd0991))) (q (q (w 0x3604441840f0d36 0x18ec5f343738172 0x11c458d82cb0726 0x2d4417382e30cbe) (w 0x21f42bf8bdf0c2e 0x21cc43c840f0952 0x220c5ee80b914ae 0x8cc11c86bd1b02)) (q (w 0x151419042cb946e 0xf3616588770643 0xf941fc85cb10f6 0x220c31b840f06e6) (w 0xf32533c8511b02 0x3604441840f0b42 0x2ccc1fc83e50c6e 0xb2c59943cd90a2))))) (q (q (q (q (w 0x2f244a688770b62 0x103c5338481079a 0x220c05c8a5710e6 0x2ca165c8511b02) (w 0x12045e48453086a 0x8bc05c87df06e6 0x8f43ff885100ea 0x2e66c08883081e)) (q (w 0x2e422f80751ac1 0x2144165836b0666 0x28dc117823d0ffe 0x2d5443740b98176) (w 0x3604441840f0172 0xe7404184168173 0xb2e34d8bc08177 0x2e41b9c9691101))) (q (q (w 0x18a42aa82ca8173 0xf360af83708597 0x15da21ac06f16d1 0x2d4a51bc57b07a6) (w 0x1ffc2ac8107069e 0x14ac24e4a5782ba 0x19843ef839914cf 0x13341de84c50982)) (q (w 0x28da262c10708f6 0x28ea3efc5450dfe 0x2e44424a379cea 0x29be0728cfe9477) (w 0x34c456080c1070d 0x41c4f540c18146 0x13e406283f2870f 0x31623d88c70742)))) (q (q (q (w 0x13e21f9c51914b1 0xdba01bc49d006e 0x24c4d549eb83da 0x2c24d5c15902aa) (w 0x4e40a0814907a6 0xd14592807d0646 0x57c43789ab0686 0x2abc4284149903e)) (q (w 0x29ce03c882894b3 0x2c2548cc771561 0x2ac45214a9f811a 0x2142521c247164a) (w 0x24441480ad00de 0x50409d8ab10246 0x1f7a552ca6f103e 0x290c55244cb8996))) (q (q (w 0x132c43b8a57103e 0x1e41c38148954b 0x29bc2ac8aa500fe 0x1ffc265887714ae) (w 0x526265887702ba 0x312265c6b718dd 0x128424f86630732 0x2efc26284bf14de)) (q (w 0x1a6c23d881f099a 0x2a9637e8bf8818b 0x31627d85590189 0x31d2555c1ed0d69) (w 0x8a44fd4aaf8dde 0xbbe35886e505de 0x133c67880c114d5 0x269465d49fb88f6))))))))) (q (q (q (q (q (q (q (q (w 0x12ec25e86ea934b 0x2f5c30b8e108977 0x34c22b44bd8afe 0xbae20d82ea88af) (w 0x272e53e80d31395 0x20c253ec45f0d81 0x105a418cb250686 0x7c1ca40338066)) (q (w 0x12cc32c8c78872b 0x12144fb4ac38972 0x1fbe00b87ee890b 0x28724fbc0051091) (w 0xe9c4bd4a1d8902 0x25ee347818f001a 0x167a562c0e30075 0xe9e347818f074e))) (q (q (w 0x1a3c0c6832b0539 0x1a3c0c686109593 0x37407187ee8c23 0x216c01188589597) (w 0x220c011887495ab 0x1244734ad790e6 0x19ec5334ae391ae 0xadc13982dc94cf)) (q (w 0x14740254aef8582 0xffc4d14af58a22 0xdc41b586cf041a 0x1eea57dcce917a2) (w 0x195436386cb05c2 0x368472b84b50422 0x1dec04547bb81ee 0x2e2c44243b38766)))) (q (q (q (w 0xc923bdc8791102 0x9dc00b43258c26 0xa54347818f0532 0x1bec0eb857284ef) (w 0x14424854508ca 0x75e266847b16be 0x288c3cd8691103d 0x75c41b879b9ace)) (q (w 0x21220ebc823109e 0x119426a80051a1a 0x12b4427879b106e 0x4c19981d71066) (w 0x14424800f0016 0xed427941d7904e 0x13442b987f70c52 0x212437d84650a8a))) (q (q (w 0x12f441d44ad800a 0x33c06a829d0d1e 0x22fc20e85e90196 0x57c2828ad3171a) (w 0x1fc425688371cfe 0xc14183881f0046 0x5cc00982fb05fe 0x210c0b7800f0016)) (q (w 0x20ca0b7c8b5107e 0x20dc256879b8046 0xccc0b7836b02be 0x5be0eb882f104e) (w 0x11b41fb8d210921 0x5d40b983c1143a 0x1243f880051092 0x5ce009800b001e))))) (q (q (q (q (w 0x77417d89cd0b69 0xb2c0b9868b103e 0x275c37787f10d36 0x5bc42780490d62) (w 0x2c00981d7105e 0x160028849001e 0x5be57c8d7112b1 0xabc00d804d0c31)) (q (w 0x5ce07b8b4f1272 0x5d6155808b0559 0xbba0ebc2c91b61 0x34ac37541dd8de2) (w 0xaba1e0c6a90ca6 0x4940ab42af81ee 0x12b652180b487ef 0x36da2dac6f31531))) (q (q (w 0x151c1f846198dfa 0xd0629f834087e3 0xda23f8c0e714dd 0x13544c04347868e) (w 0x12ae35b84aa86d3 0x16ea275c4d109d5 0xd0c09545bb8212 0xc36240830c8257)) (q (w 0x10ba361c7030d85 0x11f41f9442f8aaa 0x10e62ad843887e7 0x2742302c5df0c09) (w 0x116c4ea47038692 0x13ce2aa84f28fef 0x1f8a1d9c04d0765 0x1ac40e047e393ee)))) (q (q (q (w 0x19ae19b866a8383 0x73e11b81cf0461 0x83a118cb9f0b25 0x2e7c57d420f970a) (w 0x164e06f8996846f 0x8164ff820505e5 0x123c2488b9f1459 0x89e2ef822685e7)) (q (w 0x37e2411c353160d 0x1a744114837860e 0xd3c00283529047 0x49c091863c800b) (w 0x1aac27086ca907f 0x1bc417282ee9087 0x12446648498a8a 0x4640798422916b))) (q (q (w 0x7ac2c849818236 0x1e0e3c188a093a3 0x275617182e10555 0x379a4ebc07f14f9) (w 0x15343c9897f08ce 0x148426a8d5307a2 0x148426b85be93ff 0x16fe03e813e89af)) (q (w 0x233a50ec0df1a99 0x291a516c049000e 0x17dc5cc4a6f859e 0x1b2c36389d503ea) (w 0x112e225886a94fb 0x21aa54cc5531895 0x10bc2bd4afb8bb2 0x21ac48b80a095fb)))))) (q (q (q (q (q (w 0x1c82580c8d90143 0x1092581c3e30bd6 0x148467e4425858e 0x2f46098b42960f) (w 0x1d2c38d871104da 0x2f9c01281f317f6 0x231a05ec57f0c42 0x145427c4b0b92fe)) (q (w 0x144462744f9824e 0x57440b4b0d88fa 0x2c761768da69633 0x7440e483350d69) (w 0x2c7e011891e8d6b 0x20e207ccc7f01f1 0x16b241cc6b7024e 0x2b441304b23875e))) (q (q (w 0xe041be81f91292 0x154c37241f98696 0x102c30142618d6e 0x2b40ac80b30aa6) (w 0x198c62d440b95b2 0x25263338dbc8c07 0x17c414d817717b1 0x17602e84ba95a3)) (q (w 0x14d41f18b290e29 0x21e225dcea50a6e 0x171443d8ab70b9e 0x268c73f8211042e) (w 0x1c56440887d039e 0x171c07a874910f5 0x27c61383350232 0x188c1b888ad06d6)))) (q (q (q (w 0x20dc38a81cd05fe 0x1d7c440815f176e 0x13fc3d287e910a2 0x21f41f1887d0a0e) (w 0x2e4442850709fe 0x21ec17580c510ea 0x21d431b85c50ad6 0x37120e6c873018a)) (q (w 0x37122e3cbbf14e2 0xaa262c4c50fe2 0x24c1c383f7164a 0x15641a78bc91356) (w 0xf4c29585190ffe 0x52640f814902ba 0x275438ace910fd5 0x5bc4ac8af903ea))) (q (q (w 0x21b453c86cb0d8e 0x171c08483c110f2 0x3b4062887d069e 0x133425f83a9177e) (w 0x2ee443d869b08f6 0x1fa40b78c268783 0x10741e045c78f4a 0x3142ac85690ada)) (q (w 0x19120a4ca3b0292 0x21e21e0c5670fa2 0x37223a4c5f117ba 0x1dcc58247d18df6) (w 0x29c60af8b8c9357 0x2c162f886311651 0x2bfa596c2331cfd 0x4343b44b3395da))))) (q (q (q (q (w 0xf941f78530967b 0x20d638688349683 0x1c3a5a3cb2f0dd5 0x2344144b4f8d62) (w 0x15a42828a3a96a7 0x185c3ba865e96bb 0x35d443d82a10afe 0x21e42e788508eeb)) (q (w 0x33c35584710eea 0x2f442f4895f01aa 0x29c428288bf083a 0x8c43e815f15a6) (w 0xd6c5e388851106 0x36042438ad70ab2 0x2ad43398d1e8eeb 0xd6c3ba88770df6))) (q (q (w 0x121c56b81090d46 0x156449147759b02 0x1a8c3398b6786b6 0x1dd42438ad70212) (w 0x1c3a5b4cd811aea 0x15644a581d309a2 0x1af45b4810906b6 0x121c3ba8ad71476)) (q (w 0x2c1a3bac35f1b02 0x3fc4148b6989aa 0x2dc63ba8873020a 0x1a740848559177d) (w 0x18dc387876296ef 0x35d405c83731b02 0x22023b1c35b06be 0x7363ba8569039a)))) (q (q (q (w 0x1ffc00c89d71051 0x73425d84490e42 0xba42b58bc9139e 0x14cc2ad8553067e) (w 0x22140af887d0ec6 0x2ddc43a887b0172 0x1dd44398d7510ee 0x19d416e8b32839b)) (q (w 0x21e437286e70ba6 0x11dc19f84e90a66 0x27d4387873901b6 0x1dd443e86370976) (w 0x57c08a801b0d3a 0x35d443d80b9110a 0x1ce66c0887706be 0x11dc2e684e910f1))) (q (q (w 0x21ec08a801b01b6 0x1d8e11b856c81b7 0x2f243ff809307d5 0x11443b983f90bba) (w 0x14dc06d83d10e6a 0x184673887310fa 0x2e4442815f0232 0xcfc174873681b7)) (q (w 0x20a439c888101b6 0x41407f801b022a 0x2ddc43a81cd01da 0x21cc6ba887b06b6) (w 0x73643b815f0eea 0x7764d0851f03b9 0x1f44440893b0ae9 0x774442852109aa))))))) (q (q (q (q (q (q (w 0x21cc34e81cd0a66 0x21ca0eec81f0eea 0xfae0e6877507e2 0x16b430d8195168d) (w 0x19641f8c69d0b52 0x12e425980ed09ea 0x313a228cd7510f6 0x56c4ff45a98a42)) (q (w 0x46c06585948b5b 0x13541ea80610b5a 0x77443a84510752 0x1dd443981cd07d6) (w 0x114629087d083bb 0x165643c857f0ef6 0x774232893b1101 0x21cc2d48595071a))) (q (q (w 0x103c44281cd0eea 0x220c6ba887b07d6 0x7360e6854d1b02 0x2403982dd157d) (w 0x14416e89e083bb 0x207c0ee882900da 0x11fc1af8d751b02 0x2dc43ba8873039a)) (q (w 0x2f245a585da80a3 0xf5424b8399073e 0xd7c40f82dd14a6 0x36046ba867b0cda) (w 0x20a46cf805109aa 0x21cc0e6847d08fe 0xe342ca41dd8eea 0xea429983d50ba6)))) (q (q (q (w 0xb0427a84b7096a 0x20a46cf81dd034a 0x11fc236867b0cda 0x35d443d887508fa) (w 0x220c0e6847b081e 0x21cc26a8b711b02 0x135458380510eea 0x25d2028c77510e6)) (q (w 0x6f60e6867b037a 0x19b407682b51b71 0x11ec43a846d0ce6 0x6f43ba8873039a) (w 0x174c43c8ab70c36 0x6f66ba887b032a 0x12d439c80db1101 0x3b4082882906b6))) (q (q (w 0x21d423f846d1aea 0x1dd443981cd08f6 0x19ec6c1805110ee 0x14642881bd039a) (w 0x141c2b383ff0d8d 0x5a60b4885081b7 0x21ba02ec67500b9 0x5a6440805102d2)) (q (w 0x15411282c90369 0x248c33a8b2f12ea 0x21bc1a48d750d3a 0x18dc0a1814b00a2) (w 0x14cc569414b82d2 0x524084887302aa 0x2214028886f0692 0x1f2c5ec41bd8172))))) (q (q (q (q (w 0x21442e9817d10f2 0x221440f8a2503d2 0x21420e6c0190172 0x19d441481cd03ae) (w 0x5546b980ff020a 0x144437834910f6 0x1a7431b8d750456 0x1ffc4e78b52839b)) (q (w 0x15ac39084490032 0x73429982e9067e 0x21d456b84bb0ea6 0x221443e814b037a) (w 0x21ec6c081690172 0x290c058414b9aea 0x156c3ff8bc900fe 0x13ec21e84490aa6))) (q (q (w 0x207c29985690ad6 0x6f60b4805110de 0x2bfa0e6c0790159 0x95c589827906ee) (w 0x7341288247164a 0x414414881f00e2 0x6f40ac869d01fe 0x35d4028886f0692)) (q (w 0x75c22289d8839b 0x214416482190342 0x1ffc72884fb0fe2 0x20a41d0869d039a) (w 0x42407f810515ae 0x52c0de815902ae 0x1444378349103e 0x2b20a5cd8102d2)))) (q (q (q (w 0x227c04880ff14e6 0x1d452383231562 0x207c40282c904ae 0x5a6028886f0692) (w 0x2b405783d31485 0x5a442840ad903e 0x52e0a5815d0ffe 0x1bfc60c803903f1)) (q (w 0x52c42b88768073 0x146428805110de 0xe5a0a5c3370e35 0xbca0b4c4e7004e) (w 0x6f66c686c70caa 0x12e20e6c4af0cbd 0x21b429b80f70eaa 0x75e43b885100a2))) (q (q (w 0x7242b2823f0c89 0x57c0ae833b0f76 0x1c84045801b0b4e 0xf8c3b6875d0f16) (w 0x11d406d87730f4a 0x12d4108804d0caa 0x363c6d089c70972 0x21dc07b81d710fa)) (q (w 0x103c442805110da 0x22e6c088830952 0x84432087af0cbd 0x9bc6d785a70b4a) (w 0x1cdc23b81631bbe 0x45400d875d1022 0x157c3d281730232 0x21f428285070ac2)))))) (q (q (q (q (q (w 0x14443680f703ae 0x220c254840f110a 0x21dc04585351b02 0x7e610786ce83bb) (w 0x24f415682110f5e 0x15b40af8a7d0cae 0x21b407b81d710fa 0x12a4207888500a2)) (q (w 0x22c29a8d811106 0x19a0ebc1dd10ee 0x46400d872f1022 0x39440eb85631652) (w 0x21f4045853503ba 0x144436887701ee 0x2994414408b86e6 0x22c5aa887483af))) (q (q (w 0x75e1c381d683bb 0x1ffc1a78257086a 0x159c0ae8a57087a 0x22142828ad30ab2) (w 0x21dc0a4887303ba 0x83e045887510a2 0x15a210cc15f16b9 0x57c10c8873018a)) (q (w 0x21d443b820f10de 0x1dac582420f8116 0xdcc262807710f2 0x2e44428bd119d2) (w 0x21f443980c509e2 0x144045887510da 0x2e643b886f02be 0x1dc2f888710461)))) (q (q (q (w 0x363461b837302be 0x10742f4895f01aa 0x21f428288bf14e2 0x2e40af820f0116) (w 0x14443b886f10da 0x1d2444240b99476 0x3202062c0b903ba 0x194c5cb8b051cea)) (q (w 0x31436386cf037a 0x2e3420e85e901aa 0x1414107887d117e 0x52443981dd110a) (w 0x21dc05c808b10ea 0x14140fc86c6818b 0x52443981dd110a 0x158c05c808b10ea))) (q (q (w 0x6f643b820f018a 0x14cc04581d710e9 0xd4409f41d7841e 0x2b40488ab1040e) (w 0x62421a807907a6 0x17c443c81d700de 0x295c1a781bd0bde 0x39443ff8257018a)) (q (w 0x22142828851103e 0x21d40a4887303ba 0x2b643b80b90116 0x21d434d881f0b39) (w 0x2e410785330116 0xe42045c0ad1102 0x1a3449040ad8d6e 0x103c442847d0942))))) (q (q (q (q (w 0xf4c21e89691102 0x220c43a802310e6 0x2e64ed808b1b02 0x3161e989650115) (w 0x24e4065845b0171 0x21b443a808b02b6 0x2e6062886f00a2 0x22c05c84670ffd)) (q (w 0x31629085748173 0x15d20a4c54d0f25 0x21cc29081898a9a 0x220c04588750046) (w 0x21cc26a80b91b02 0x360444188750046 0x1fdc04540b98116 0x119c04541bd8172))) (q (q (w 0x113c41c8bc883af 0x21bc3c7833308b6 0x1a6c045854512ca 0x25a444083d30172) (w 0x13440de81d70ffe 0x132a0dec0b90116 0x134405c41d787de 0x22c4f481dd8116)) (q (w 0x362c41441f9837a 0x151440f8d431616 0x123c1c6808b0172 0x2e423684830902) (w 0x7e42b884fb037a 0x2a1452c420f8116 0x2f2404984330056 0x151440f85250a2a)))) (q (q (q (w 0xe1c04580b90d36 0x15141078af3097e 0x15c40de80b90d36 0x21ca107c08b03f2) (w 0x15142b8820f018a 0x6f404581f90172 0x22c54780b8818b 0x21ca062c1bd018a)) (q (w 0x3a0c38b8115019e 0x31b403280630eca 0x56c08c86b50cd6 0x22c028886d10fa) (w 0x3143ff81bd0172 0x1f7a028c9691102 0x2e4028886f03ba 0x2c2a028ca3b0116))) (q (q (w 0x2c2c57240c589a2 0x151440f84d11ad6 0x3b405c869b0116 0x49466e405180a2) (w 0xce4616408b8272 0x5b442d40b9958e 0x100451c416d80a2 0x14fc2a48c2c837b)) (q (w 0x1c42786ae83bb 0x83e0778c8483f3 0x866186823b0021 0x2c7211dc0271355) (w 0x16ca15ac2ed0ed6 0x1c45a42f38c4e 0x2ac45218c1a8673 0x11f417880c886e7)))))))) (q (q (q (q (q (q (w 0x23460281e70fae 0x20ec0a880930122 0xfcc17a81e68193 0x24c0a68091180a) (w 0x53603f807d1076 0x5461e8855b1809 0x3240a682f182ae 0x4c403e8079026a)) (q (w 0x152c60240c980fe 0x154460241358a82 0x28f4064414d8aae 0x10ea064c07d1076) (w 0x2a6c60240a98152 0x10ea17ac5190266 0x164319822d0156 0x440a2805b80b6))) (q (q (w 0x24417a8a7f0fae 0x49c03f80790192 0x14e02980a88157 0x14c02f842b0165) (w 0x5641118229043a 0x1f5c09380110156 0x1fc17a8a7f027a 0x14e04880c900f2)) (q (w 0x14a02fc519150d 0x55a029c07f02a2 0x79c0928a3d0ab6 0x24c03e883b00a6) (w 0x1fc064805f180a 0x4b403f82f080a7 0x14c06f87d7011a 0x3b44a1405380f2)))) (q (q (q (w 0x20ec51e805280bf 0x86c662405380fa 0x32c4f882c3063e 0x29c41840a99076) (w 0x4c46598ab0814f 0x12471e89028157 0x233409a88eb08de 0x1fc0a688dd00a6)) (q (w 0x237474d88910152 0x2334299807f029a 0x2a603e807900a6 0x229c064c15f15a5) (w 0x12448185330152 0x4d4475814d11ba 0x14e02988cd00fe 0x4a413e813714bd))) (q (q (w 0x30140f387d70d76 0x20ec0498091011a 0x14c03c807f00fa 0x301402d87d68153) (w 0x564093812303ce 0x20ec054815707ee 0x14c03c807f00fa 0x14e41d807d147a)) (q (w 0x2c94128834507ed 0x17542ec886680b7 0x4b63d083b08153 0x319a098cb0111d1) (w 0x145409ac193192a 0x14f45c041378a4a 0x4f604385770afa 0x1fba0a2c54f03ad))))) (q (q (q (q (w 0x253a0a6c0e501be 0x35c0b5415181ca 0x216c286885882d7 0x350c3f7421d90ba) (w 0xbc62a084f88447 0x48c5df866f166d 0x1f4a17ac10101be 0x54467e8661125a)) (q (w 0x11ec4c582f50fde 0x272c59342f5899a 0x1c02488d486ef 0xe1c5aa88e4870f) (w 0x164c26387ee8723 0x11ec5af8da519fa 0x4a44d64397899a 0x323c094c6b70a9e))) (q (q (w 0x369467e839718ce 0x27dc266847b16be 0x12542c68280872f 0x2474282897d14a2) (w 0x134409b813c8503 0x35c14088f30d9a 0x4de1c8839711aa 0x15f42bb845b0325)) (q (w 0x8c46a84d50a42 0x230209ec8f30d9a 0x1e2c069833b0602 0xeac06d87a51516) (w 0xcfc25c865508ea 0xab40cb8e39096a 0x2e920c9c26701ee 0xcec28382818602)))) (q (q (q (w 0x115c38b87850f52 0x23021cbc0cd01a6 0x14dc1cb897d0852 0x65c0cc81930a6a) (w 0x3dc09e8e39055a 0xe4448e813711ca 0x243c1af890910ce 0x4de13380a91236)) (q (w 0x4de09b85cb10cd 0x239409ec02311a9 0x1d9a1c8c4d109aa 0xab415589d50422) (w 0xf4e01e8cbc872f 0x1254014858d0fb9 0x2a5a1f5c97d14a2 0x99c4a182ad0422))) (q (q (w 0x23fc2e9886687e7 0x103e34d8d6887ff 0x23cc36689b30269 0x10a62908d52826b) (w 0x4d2215c51d132d 0x23542ae895108fa 0x148442541358046 0x8c46a81350fde)) (q (w 0x2a448d813700a2 0x10d6080894c826b 0xa74600802f07a9 0x319c17286dd089e) (w 0xbe3f789f7118e 0x25fc0178515150d 0x2ce42a3831f1596 0x4dc028813511ca)))))) (q (q (q (w 0x23542148c66805f 0x14445ad41358046 0x23543488369026a 0x14742ba43698046) (w 0x12d46cf81350a66 0x23541b4846d08fa 0x350c47280f70046 0x246c09b8051005e)) (q (w 0x2a448d83910152 0x246c01188e4805f 0x86c43341358152 0x39c09b805113ee) (w 0x4d446a813700a2 0xda64fb821a826b 0x219c1b484c71595 0xda609b8051026a))) (q (q (w 0x2fd21c8cc470b31 0x111648783910a0a 0x204c53788fd0689 0x174c47f844502ba) (w 0x86c68980cb1596 0xd7c18f89f7059e 0x23cc1b484cd11aa 0x4d409b8051005e)) (w 0x5f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,105015642783865),(3,139102516093015),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496881),(13,2147663877),(16,360305563516649477),(17,8120885333),(21,936845489248256133),(23,1080970024783314999),(24,8117486230121823289488),(25,40546241087151246336802813209816236200),(26,990910679572848773),(27,2787925302296982284059550938786404027631575174),(28,74357793356871106209177762),(32,9224471039422762508469),(35,9224241334949502181530),(36,16979255381),(37,119860593524904),(39,963870385950048393),(40,1474612),(41,125354057506916),(43,999908531435126919),(45,8191223660772775305358),(46,65592158710366119300235431),(47,83017289097269),(59,508942495712141344),(67,140752589611215),(69,477902286077393004113463222412),(74,5111771407403391015998046680219812),(77,113260906021007),(78,959382182505652317),(80,138546787311701),(81,1121518367436087494),(82,65894242622850079749456006),(83,7121240438656440869005),(84,2039920),(85,58337681410423267391578253),(86,123709756727489),(92,77380587521266241991458902),(93,1062970472298815621),(94,2150190464163055803465018911137798),(96,75263823593770421912248452),(97,1153045214564884688),(98,8302034752147771941026),(100,563003286044188737),(104,8191322743263783567505),(109,563017030140936269),(117,846771848037433489),(124,17614360247760525642791494429786128388),(125,423386197420032007),(134,222656809050118),(136,5132068673496845767985538316533905),(137,486444288650149893),(148,8117553798961452826756),(149,1139516821147631763),(150,1824005133320118278),(152,138552828133500),(158,1080980466922553431),(162,9445840983204455735511),(163,1108003719927611542),(164,15101239504),(165,117571946960034927953240108),(166,131955690741894),(167,1139537711398051893),(168,1098997070630109317),(169,4612176961917619044372),(177,1324114371378864147),(178,1085473625417883810),(179,139104194404535),(180,97926681165491703145660485),(181,563003285440004149),(182,9335065928873888366644),(183,13503521121745284743238),(185,391859351230799904),(186,10847144912743133528070),(190,1315079681447600132),(191,1315106069726666756),(196,123709823844560),(200,10847149441632870776838),(201,2535563674878206250424883950837813),(205,1324087980348203014),(206,459414994439020564),(207,139103321989303),(212,1031445275242807444),(215,2271892338544684694316302878474256),(217,105014636109975),(218,1035923583082487942),(219,1121514519011033236),(221,136354408792184),(222,68727664648261),(223,7181353014),(224,1139544859902181524),(227,4612172462718655569941),(230,4501446954582133850135),(231,2271892346101135253292024875925553),(233,77380107892408975294390422),(234,137453853139055),(235,9445840983204455760091),(237,8892402629996791333040),(238,1013432526067826774),(240,1010196855158192876377390923853),(241,123709823779009),(242,59380405968901),(243,102266259734690),(252,64382421152935905049124951),(254,9002839869819446468756),(258,76171182140351089443504276),(263,2150190451166623604740542028767236),(266,563017030409134125),(268,74357239914028594649202823),(270,8265105231901644267573),(271,594274090083926928477748560008),(273,1080987620056645764),(275,864790092891242603),(277,131957436235919),(280,14610384306913283522592),(283,309512818435974972918651650080),(285,32039855012066195602448405),(292,1153054008711512226),(293,1085481871150817416),(297,1085473625552068770),(298,1085467027878199441),(303,307041170003677785039921643566),(304,140753998930110),(305,1121530462130938039),(312,454917441991213061),(315,69217939977471082215030897),(320,68725651234869),(327,262470492332660276116754890770),(328,131957302001805),(329,2150158270771006091217481025028116),(330,846777897163456660),(335,77380476935391136340869282),(337,55617266090229096805867612),(338,139102583947432),(340,2150175607069896729350563697115180),(343,47832917008422),(346,37481238784529428497416236),(347,855785096552431766),(351,101167217877125),(357,139104395911375),(358,382851049645481989),(361,137455463948463),(370,1103503968993730758),(372,56631157776391),(373,56630687965263),(375,77380587615857227866013858),(376,137454054760658),(377,1085494518890610871),(378,131956295262421),(379,1013416031178530978),(390,9076811514592278274183),(392,135802438254779),(394,123315045764145496264917068),(395,103915996954786),(396,1139514621721690274),(397,139100905914530),(398,1153045212618490018),(400,9335133491666540486862),(402,9445872497405053116589),(407,139103322202196),(408,869298642804154511),(412,1139536058171293783),(414,1080994217999442092),(415,6308945939),(416,139103322202328),(418,106115691282594),(419,869295345141883030),(422,42540367076657264214541907287900389560),(424,95669055668379),(425,105015642783906),(426,122105677222655503660146720),(432,4169459600602197123133),(435,67625804152854),(438,3800484178484686872608),(441,66498041373286456242569352),(443,1787959292192882711),(445,279806488991811971548380274764),(449,1116993323036344440),(450,106115154485383),(451,1139542655241158743),(452,950348591616016516),(453,137455665340609),(456,32040260898990309553471508),(458,1459212463857246217),(459,307041168638452087100130238486),(461,2535563671553217389501302945759254),(467,8707894651364148945029),(470,9335034403677772824780),(473,459410047710519335),(475,15503843473),(480,619044375590868145243817639984),(481,60480052453383),(482,1035945575865442438),(484,292766964148076561),(486,53330676514864),(488,1794261),(489,4981071301650388500484),(493,1117016417612955768),(494,3689691126249694732292),(496,633901773896676362166604325026),(497,1837526928123871308),(499,923326993851793540),(501,2535578526833688868107797263646740),(502,932334193106534532),(504,67102393575601130919706694),(505,2150190451166623618250239922814980),(506,32040297616812779986280454),(507,122058542899342),(510,562985691710447648),(511,16107044964),(516,1108009217821393103),(517,623979210270192887048948482172),(519,120411020517526),(521,1008906931979452512),(529,224855832305670),(530,75264709168073857765130388),(532,123709555384527),(533,1013428677710028948),(535,1153040266292764879),(538,123709488226451),(539,1076479072627450006),(540,118211393077398),(549,756672915240050772),(550,463926291318824992),(552,132506252460245),(554,1139542662422733013),(555,216057591799814),(560,1013431976446238865),(561,1085480221950484616),(565,563009331411722260),(572,27204004159657834113449988),(578,74357940935342691024519315),(588,71939609662750368669941926),(591,990910679573102740),(595,9261364524272049627284),(597,1153045214363394231),(598,66498594793623066038599816),(605,123315045795675641727344672),(606,2150190464162686841557547969822724),(608,999917878962077846),(611,14497276039),(619,16711950549),(622,508960090515800081),(626,139104194666711),(627,52232909922324),(628,2089338281779071533674134981754899),(629,1153045214430683343),(633,9445804941212290506950),(635,9150666048180061741176),(646,563003285574426677),(647,37480611536681379847323724),(649,309519165997409635185704714246),(657,9335169517714511872120),(669,1837520880809984078),(704,309517049934625055603434119185),(705,15436906723),(707,1008905279020638229),(708,37782953708079925550268453),(709,3726688205987186515988),(713,990910679573176467),(716,32040260876468462656159764),(718,1108018014384038050),(721,1139544861982818492),(728,508960089911697440),(730,139102114029751),(731,15089900570890291265540),(732,16107003984),(733,968380035106267314),(735,990895283725615249),(737,1139532215585603648),(739,2271899778577885954815729968136236),(750,563003284902903825),(755,508950742586228783),(756,32039928803546090067722260),(757,56630687752199),(758,56631426015279),(768,13429734148748914294828),(769,1130504673687797908),(770,37480722248663321169739820),(771,936845490791792785),(773,1040432681274671254),(776,8449626711987857039533),(778,1135039063399366828),(779,463926293533294599),(780,16174932161),(784,56631627382820),(785,1648379043718479918),(786,1648378493358686254),(792,68726725288027),(794,563012082606710829),(798,8855419053362740609158),(804,1080987620258488526),(805,9335160519309470965922),(806,55531511914501),(807,508950742452011053),(818,1022438075987951764),(821,292764215503224854),(830,136905305628892),(848,990909028627521669),(851,139104932790456),(858,292766415063351318),(863,563009333827764284),(864,114358941220999),(865,9335174029560744943764),(870,141300197097568),(872,76473782494107423305220258),(875,1153060608667254972),(877,46733271146546),(878,999917878962077875),(883,140753462083774),(884,9335043388883439091857),(896,113809185407112),(897,999917327729746074),(898,113811064496264),(899,17614360282430403082651639610041794592),(904,213856219611140),(905,1013431426019229760),(906,13540410107939457957927),(907,218254266122244),(908,414377898519330836),(909,1751958533056086060),(910,222652312633348),(911,3318039),(912,224851335888900),(913,262462633392364956457894248470),(914,563012082606768179),(916,3252489),(917,62128782958640),(918,3318025),(919,3350793),(921,277331515939669825596911108140),(923,3099287203109908037636),(925,3173083187703512612868),(926,139104663568468),(927,3350807),(930,3318043),(931,123708011634857),(934,3219749),(935,3252517),(937,3350821),(940,3252519),(941,3285287),(943,3350823),(944,1769972931565568044),(945,309514329667076999896604573728),(946,1783483730447679532),(948,1819512527466643500),(949,1842030525603495980),(952,1139528367697477686),(953,1751958535203831884),(955,1769972933713313868),(956,1806001730732277836),(958,3219773),(959,9445872513898264248482),(961,963886881375723584),(966,454917442796625937),(967,62126769553425),(968,508967237811183693),(970,3252549),(971,122105677222655503794348064),(972,3318085),(973,117658683908181),(975,609124836788429574634028155030),(978,1824016129241759820),(979,563003285574426644),(980,1783483732595425356),(981,12214632502),(982,66801010639396920578080901),(984,279807093676060184251115978796),(985,34156250045217882449068076),(986,35735604437000),(987,74357793379405047667253398),(988,224308627218493),(990,1139533859148005463),(991,490925348289396781),(992,68723436593188),(994,563012082606833700),(996,828762948695752724),(998,14905446628856040955950),(999,8191178623127905386646),(1000,1085491220154384597),(1001,121510330744965),(1002,92368775725188),(1004,14899699862),(1009,1153053460901757078),(1010,59927746158624),(1011,864771401797632064),(1014,4021768548371941965830),(1015,131951194325124),(1017,562985691240636452),(1018,18611342091828023391813664624034856964),(1020,3910993502292410769452),(1021,32038895677778925147488278),(1032,47832446869511),(1036,9445872508950931800237),(1038,604172472168378250068537655444),(1040,9002997515050207035540),(1041,9445818455307559731362),(1042,495452590235639891),(1045,999912929481638033),(1046,1135039063399309484),(1048,7121240438656440869006),(1050,1085491220020109505),(1051,68723839180817),(1052,9076879074634405470398),(1054,139103120662711),(1055,1080977173958058118),(1056,51683154124822),(1057,68725852823612),(1058,140752387956886),(1059,9445602264933595553961),(1060,626472017118334462642206851234),(1061,990910679572979859),(1062,123706870472837),(1074,74961075454353280875823120),(1087,32947139726638968994431054),(1092,127003392000132),(1099,16980385975),(1103,6789226072426266509462),(1110,68726724984891),(1115,262473816103792862365304913926),(1116,1117012568181407864),(1117,1153060607593455789),(1118,633901773896676373164203933900),(1120,32989040254996),(1121,6789226075725002719382),(1122,1116972980930379896),(1123,981902929958592674),(1129,110620845065367270690504742),(1137,1080962874132307989),(1144,441403896880578610),(1149,1837582454534914124),(1155,123315045764143296704790604),(1160,7231902889799566033029),(1162,9150454357554480742416),(1164,1842028328526471187),(1169,75566940604988957824368790),(1170,846777897163497605),(1171,51682885672982),(1172,68725181653069),(1173,46733271162933),(1175,972895731106570438),(1176,46732801212438),(1177,508960088569397265),(1178,30225359338372845508116486),(1179,131401304367238),(1180,47832447057940),(1182,67624126308374),(1183,51682885394454),(1184,32040076413534074370113605),(1185,34088551882774),(1186,139104932954332),(1187,1153060608667254997),(1188,950360688592978068),(1189,999917878962176150),(1190,123709488226454),(1191,9002984002601855647877),(1193,495452589698629654),(1194,495452590168531014),(1195,134702322122872),(1196,60480052568134),(1197,534854477731978009061391564837),(1198,141295566651456),(1199,3911137635074820390988),(1200,1139544862318362812),(1201,508960088569339951),(1202,123709823844545),(1203,508966138030858257),(1205,76472970819354883570466997),(1206,4612194984565687418948),(1207,4612172453921019101205),(1208,101167352037526),(1209,12214796342),(1210,101167352135830),(1211,12885721152),(1212,563012082741321796),(1213,76473007717344430653874309),(1214,30240126828564),(1215,123709958062285),(1216,1842018980529963016),(1217,68725584339004),(1218,50583239294995),(1219,123314603042287727168667680),(1220,1765446242529656878),(1221,122060287959175),(1222,8301904128514037399702),(1223,123709487759495),(1224,122060489080974),(1225,99517480665250),(1226,14905446628856175190060),(1228,9335137990867785523362),(1229,35735604461585),(1230,828762948495523990),(1231,139100905013300),(1233,32039854985043497118449708),(1234,75566756056459235562979490),(1235,7932928714643804070023),(1236,139100570427539),(1237,32039855012066195602448388),(1238,968383332164452484),(1239,9335174029560946065580),(1240,9445872513898734330044),(1241,1153045214162231501),(1242,140750441873584),(1243,999917328870719671),(1244,855785096552530070),(1245,7859141737249454235781),(1246,508967238280519717),(1247,463924641380319239),(1248,59848580340445931772117127),(1249,1013423728363749521),(1250,1107986675685154966),(1251,51682885427219),(1252,9003002018649834406021),(1253,30240126795781),(1254,1153060609002676412),(1255,14295687315),(1256,486444291670286381),(1257,562985691240636436),(1258,33539064520726),(1259,13758505095),(1260,9003002016999425859732),(1262,113811265822856),(1263,118210453495989),(1265,101166009729078),(1266,46733808001044),(1267,1121530462130938040),(1269,292768064733552672),(1270,1153060609606820021),(1271,563012082606932016),(1273,968375085894385718),(1274,463924093772226582),(1275,1966243),(1276,118761551667348),(1277,9187478468785342161058),(1278,495452590436704303),(1280,2150175607069896720310375804878852),(1281,9002970490152766570589),(1282,3136216737647807332357),(1283,32989040255012),(1284,508963389318815791),(1285,563012082606768164),(1286,16980336855),(1287,139104932954300),(1288,56628540219439),(1289,34088551882790),(1290,37783101318059662709833774),(1291,34156176249234388490338350),(1292,123709890871443),(1293,137455665397953),(1294,1098999269854716051),(1295,53332622934081),(1296,8855464076159572877366),(1297,563003284097843253),(1298,138000387637410),(1299,562985691106377760),(1300,136903761657940),(1301,563017031214440493),(1302,1139537157682937943),(1303,12027772588649064611918),(1304,136352260620342),(1305,77378373754336009945727084),(1306,563000536660975669),(1307,2150185511495946056326714382131204),(1310,12819202210),(1311,9002857885867559002276),(1312,123317111758947155528237120),(1313,8117436684477937098892),(1314,46732935602212),(1316,1139532216055480488),(1317,67623992074260),(1318,508960090381361169),(1319,7084360464604760604757),(1320,563009333223923732),(1322,463924642386616327),(1325,14765744338),(1326,46732801359908),(1327,1126004373065261234),(1328,309517049787042102961060036652),(1329,1121500773102297223),(1330,122058542596243),(1331,9002984002601520496819),(1332,2150150838898976585444420363845654),(1333,1121517267924459668),(1334,62126769537041),(1336,563003285440168001),(1338,30240126844950),(1339,47833453879334),(1340,563017031214735452),(1341,1841981044291584004),(1342,170161456479579708008330961683569126572054),(1343,120960574783635),(1344,563000534983155732),(1345,75566940623001156706558099),(1346,135255903944891),(1348,9150233644884560453692),(1349,262474421489161483201370275844),(1350,563017031214342189),(1351,123709823836368),(1352,72845455346614713753673868),(1353,9445602261634590720145),(1354,9445602263833815302289),(1356,14698397846),(1358,936845491261546632),(1359,936845489248239751),(1360,990895283725566097),(1361,15369306214),(1362,1085494518689046718),(1363,127008694296791),(1364,972895730301067411),(1365,262462935660740370959815671830),(1366,88255274473445787856699396),(1367,139104395894989),(1368,106115557081250),(1369,9445602263833815384226),(1370,1153058960070942910),(1371,60480052568102),(1372,756683909819277361),(1373,139104597278913),(1374,53332488618049),(1376,1121518367436087446),(1377,10847149437785721061430),(1378,7231938918596048126085),(1379,1153060607929024717),(1380,9335083925129450070164),(1381,131953543258246),(1382,1153045214162247888),(1383,563017031214735420),(1384,4949363559935925648437974859047013),(1385,563003286044188704),(1386,117661972627577),(1388,7637807827212045525128),(1389,9002857885867424759941),(1390,869295895434641574),(1391,936828446482432135),(1392,1022418282630906004),(1393,1139547059529613432),(1394,1013428677844189334),(1395,8191178622027722571921),(1396,508963389520404559),(1397,1031425481885761669),(1398,9076874545743393079471),(1399,614092615507860424894467850390),(1400,106115154485398),(1401,1013428677844287638),(1402,1013431426489106600),(1403,1126035161671917631),(1404,56631627399206),(1405,16913473660),(1406,9445746397715736748239),(1409,2150190460839210879395575816667140),(1412,1842020078497988625),(1414,125909182669013),(1415,125908847091925),(1416,119860794556561),(1418,62127776047141),(1419,454899300049461268),(1420,1134986279256858657),(1421,32039670540121858879045636),(1423,1135043453861421141),(1424,382843355748802580),(1425,463924643527704583),(1426,869296994543485073),(1427,218256749289476),(1428,15053052129185513554001),(1429,7822234720708013883476),(1430,508960088569397295),(1431,1130507972356915350),(1432,1153045214564942041),(1434,1153054009650938018),(1436,14429888659),(1437,604171565363247440832281976853),(1438,32039670427514273861378054),(1439,490942942623146004),(1440,1135030266232471759),(1441,4161200147),(1442,1139543209560957090),(1444,53332421550148),(1445,1085491220020134095),(1446,77380587588827933520355534),(1447,9482756993748729331904),(1448,37480611392548597437677612),(1450,16980304065),(1451,1139531666433941652),(1452,120960709206197),(1453,9003002018649834406069),(1455,118761685926095),(1456,1139529467276443853),(1457,9335169512216416657528),(1458,8117540287063797440645),(1459,75566940604988957354549398),(1460,15101239429),(1461,936845489248239749),(1462,114361021636741),(1463,16174612600),(1465,130299712094288),(1466,140750441906352),(1467,14430150839),(1468,932341889620869256),(1469,981896880765149317),(1470,792728651904958600),(1473,508960090381459488),(1477,563012082607079492),(1478,563003285440167968),(1479,16912310332),(1481,77380587615855029379383470),(1482,869298094525046960),(1483,4612194980717128228900),(1485,3910998008641286946860),(1486,15369306224),(1487,8389484636),(1488,563003834994483255),(1489,972895730905170070),(1491,1126030763626258622),(1492,9150521906049252991096),(1493,68726725025851),(1494,1117010915222388856),(1495,614092011044941609281114112148),(1496,37480832969669508069965873),(1497,132504104698032),(1500,127008492937429),(1503,1108007568553975958),(1506,279804977871408416812245041188),(1509,30239858483222),(1510,68725651152941),(1511,68726255427661),(1512,68725651284027),(1513,68726255394893),(1516,59380540940324),(1517,262473817100029646078455365636),(1519,463924644199129120),(1520,16644874360),(1521,5435883867156147364742822828769284),(1522,436900846203306001),(1523,59380540940356),(1524,1153060607123324980),(1526,3910993502292410744876),(1527,9335169515514951745656),(1529,418872699906048006),(1530,141295566585920),(1531,7181320242),(1536,108312969494662),(1537,62129655373895),(1539,18777495598732707710880011305603153952),(1540,623997346814183088106639982782),(1542,132504104698001),(1544,90716957876292),(1549,792729751416569992),(1550,8154397726069541183630),(1551,1085481321462112396),(1554,633901773896676373164203933905),(1555,277331515939669833294834925612),(1557,139104395632813),(1558,981902380337037398),(1560,972895731106373767),(1561,9150670546281929171064),(1562,9076798001594171441302),(1563,50583642480708),(1564,1139547059999326328),(1568,117110941868213),(1569,9445818439365111021713),(1570,8228184690818836168840),(1572,1139543211305771170),(1574,77380329338910100952621218),(1575,1031448024491663570),(1576,118209849516210),(1577,8707854109071898083473),(1578,139103590523025),(1579,436884902009765905),(1582,123709823836367),(1583,9297978721614351212598),(1584,4612194980717128228932),(1586,1000287592003342115796875902982),(1588,118211795656837),(1590,563012080190726176),(1591,77380476935390587122335950),(1592,999917878961954951),(1593,118209849516213),(1596,10847149439983603335191),(1597,7859141737249454276770),(1598,792713258406576263),(1599,463906499438460975),(1602,2150190451166623604740542028726276),(1604,62871226962398830050476096),(1606,120410953269398),(1607,120411020517574),(1609,563017030878896181),(1611,140752589619407),(1617,224853684822022),(1619,563012082606833724),(1620,4612235513113438953532),(1622,4612194980715181908021),(1623,4612194980716792520757),(1624,1139545961628442814),(1625,855780146803818641),(1626,508960090381090833),(1627,137455464095937),(1628,1837528577726980174),(1629,9224444015624163000482),(1630,3689691126247949647876),(1631,604183654732200676539210301572),(1632,936845491127328904),(1635,100616589467780),(1636,99517077823622),(1637,959366237707739270),(1638,1153027619828285585),(1639,16980287681),(1641,50583239802933),(1643,1153043563351048354),(1644,139104932839614),(1645,77379443638467942919012514),(1647,136348636741648),(1648,1107989974287311011),(1650,436899747497435168),(1651,563003285842878496),(1652,563000535318634528),(1653,1153054010859307223),(1655,47834259308599),(1657,53330676203540),(1658,549493036112338997),(1659,7231862348606625349765),(1660,32989308690452),(1661,9445818456959444811991),(1662,120960776315013),(1664,1013431976714764433),(1666,463926293466570784),(1667,441397847553171511),(1668,15053020599040051159118),(1669,1153054010859184318),(1671,1031443076219551892),(1672,1153060608667254977),(1674,140753462108350),(1675,140753663287486),(1676,1139548160517644476),(1677,9150544409203177455736),(1678,292763115857379348),(1681,8191210148325296980110),(1682,454892702778163205),(1683,9002984002601856114836),(1686,9076798002144061571207),(1687,1080994217999245484),(1688,1121518367436087431),(1689,562996687028019253),(1690,9076798001593970114695),(1691,139102651064525),(1692,62128917299217),(1693,118761685901447),(1694,4612194985664661921840),(1695,9002857884217955917972),(1697,15101255815),(1698,1319609671501783044),(1700,9445872508401511735444),(1703,77380144857966262831538351),(1705,123709823844559),(1706,140751515803838),(1707,9445872508949925126306),(1708,1013431976446263501),(1709,1153058410180829368),(1712,936861434247258248),(1713,9003002017000365596820),(1714,139104395911343),(1715,53330676531260),(1716,1108005919353659542),(1719,139104396026076),(1721,137454927200439),(1726,563009333223759925),(1727,8449437548707872800916),(1734,68726725238869),(1735,423386197419933718),(1736,981901280825409620),(1737,1040432681274720422),(1738,9224371956932157210771),(1740,10847149439983603335174),(1741,959359089606967428),(1743,123709689569415),(1745,17593662578695),(1748,563000534513369133),(1751,5839044627),(1754,990909030104211589),(1758,9002961468658854166676),(1761,9335151503865019818162),(1762,125908511531156),(1763,76473782561602588071436305),(1766,3099395315890183536646),(1768,16912310364),(1769,9445746397716005167311),(1770,9445746397716005191885),(1771,508962289807368260),(1772,65894242622850078675615876),(1773,67623992074276),(1774,1459226208289464324),(1776,855785096552431751),(1777,563012082741321764),(1778,14966948008),(1780,139104932970718),(1783,62127776063527),(1784,140752589652175),(1788,35738154803217),(1789,999917878961578119),(1791,7969952820925654245509),(1793,46733271195701),(1796,53332622811168),(1797,3763342978061292322820),(1802,1747451633954234372),(1804,81073589989720068),(1805,1139536064815734932),(1807,32039854985043494433767428),(1808,60480052158502),(1809,495452587550883862),(1810,999917878961954963),(1812,32040076413534074370113612),(1813,9002857885317668872356),(1814,14610298741271156154444),(1816,8117540287063663362181),(1820,47832917008437),(1822,563003285440184340),(1832,62128917282833),(1837,17614360175956980680733000241349042180),(1838,549493036447842323),(1842,2150190451166623618253540068524053),(1843,1315079681447600149),(1848,262470492037476325643882905604),(1850,55531914371117),(1851,15089914069593136472110),(1852,120958896783493),(1854,563003285440045109),(1855,53330676531248),(1857,123709488275664),(1858,14942326625993236824068),(1859,68725584339012),(1862,46733808074805),(1866,1013431976714756304),(1867,1013430876733210772),(1875,224855966539780),(1877,68726724976693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219a09ac07119ed 0x289417c402f805e 0x219a09bc1e7069e 0x1e9c58f421b8592) (w 0x247217cc91b070e 0x2ac45ca4369870e 0xd1c4fb889f049a 0x4f21a3c89910ce)) (q (w 0x246c43382731376 0xbe647182f8827b 0x22c55883751835 0x22e666807100f2) (w 0x11161f18e2d17c9 0x33403187210e2e 0x177467381150232 0x394045881302ba))) (q (q (w 0x4f402882f911aa 0x641a4890f13ee 0x1fbc48d8387123a 0x42408280ff11ca) (w 0x23cc44c834701da 0xbc44c80a90436 0x4f61358e5c8117 0x86e08581030fdd)) (q (w 0x6943f7827b1371 0xbe61a482c9056e 0xbe408280ff0fdd 0x2da446a42f990ce) (w 0xd1e08488e50046 0xbe41a389f71319 0x22c44c891b10ce 0x2b32017c0a9005e)))) (q (q (q (w 0x22e26884650e1a 0x22c17cc5d715a9 0xe1e28e8834868f 0x17141e24347868e) (w 0x119400685111c62 0x135464b84d50012 0x35c38c43c58e1a 0xd1c1e282f8891f)) (q (w 0x20ba1a3c02f0116 0x8c6c843c58f36 0x175c0254497985a 0x1c341a584ab1a16) (w 0x253400844ab805e 0x1a8c268810b061a 0x12be2eb881a861b 0x2bca262c10b131d))) (q (q (w 0x13141f381030906 0x10aa262c4af09a2 0x8c467442b89aa 0xe1c17c44cb91be) (w 0xbc1a384ab098a 0xd1e0f9828c85f3 0x21aa0b2c2c302c9 0x7e6474813103f2)) (q (w 0x2b720b2c17102c9 0xbc0b282730586 0x231c264416580a2 0xb601683ec82e3) (w 0x237a1c3ce090a1d 0x1ef446d44ab945a 0xce619c88dc898b 0x2f6431084030729))))) (q (q (q (q (w 0x100e0698e70872b 0x24d2278c2fd1c05 0x5a27ac289019a 0x5a27cc6a114fe) (w 0x280a00bccfd143a 0xc1c3b54547871a 0x15c618b82988a97 0x37822cac7210975)) (q (w 0x32c2b845a98692 0x16b608187d48ae3 0x2caa2d9c3170281 0x1e9c050462781c6) (w 0x14d4420466f8092 0x1abe2f8896c8d1b 0x1a0c23d84cf0939 0x12ec4b1876a893b))) (q (q (w 0xcd41fe46bb82be 0x1aee0af86bb07fb 0x315a386c2fb06a9 0x11f44104719847a) (w 0x1afc4ad8a0a8e6b 0x138428747398be2 0x1bb417744e18ad6 0x2441ae81568e93)) (q (w 0x264c18b80ea8eab 0x3ae06e81230eaa 0x1d5409c807d1325 0x113c6cf80a48ecf) (w 0x346ec40a588b6 0x3a401a8dbc8eeb 0x4431e403596ca 0x149450c85150c7b)))) (q (q (q (w 0x18f600a863c8ef7 0x216a3bac0110ee9 0x14bc31e478b89a6 0x141c65447938a36) (w 0x1e8659389428f37 0x1e9e18487bf0d91 0x1bdc33e8c970ef5 0x2bf4190467d89b6)) (q (w 0x25bc14443218a8a 0x300c4ac46bf8d7e 0x17c439286be8f5f 0x1c9623f80a48d7f) (w 0x1eee08081070fcd 0x12a0a5c3350295 0xd5c0da47bd80fe 0x1f5413d82bb057a))) (q (q (w 0x14b467e42bd998e 0x116c29e804a8f7f 0x21c268857d0aee 0x15f634d81d6810f) (w 0x145c34480370941 0x29244d840378d66 0x1f2e62480508d67 0x142054c6370151)) (q (w 0x153c02547d7863e 0x1f7e299859c8fbb 0x15da3f3c5d110bd 0x136c64b80a90ef6) (w 0x75a385c54d0e16 0x1fc62e486930a7e 0x8fa3fbc4fb1a21 0x1ffe32086470c3e)))))) (q (q (q (q (q (w 0x206c37c853319ad 0xb4410e8050900b 0x121c3858805103f 0x28a4024886b0952) (w 0x12a4243881e900b 0x1c2c514804910d6 0x2a4c0ae87fc903f 0x206c10e80510ad2)) (q (w 0x201440f84a910ba 0x2174024886b0a0a 0x28a424386f90e16 0x207e5aa886a900b) (w 0x20861c586b91649 0x2dd2402c8050f15 0x206c10e86f91042 0x5ac17d87fd090e))) (q (q (w 0x297a410c70b10ba 0x9d618f82750686 0x14434282d113cd 0x2174402815d1042) (w 0x1be454a43438e16 0x1a144f348219036 0x2174402816b00a2 0x5ae41082fb0e16)) (q (w 0xd0c0b58cb50ff9 0x219c385885d0a0a 0x1aa453c416b8152 0x8742e8885f0716) (w 0x14140b582d100a2 0x219c385885d090e 0x29e43f3416b8152 0x14cc2b4421d90ce)))) (q (q (q (w 0x217410e86a91436 0x2c0a10ec0a90e16 0x29ac42d80f713ea 0xa2401280cb019a) (w 0x17244308863050e 0x10fc320434384ce 0xc043d989fd1346 0x218c1a186c50612)) (q (w 0x13fc27d85c910c2 0x15fc3f343438a0e 0x8741a185c910c2 0x2a4433870b10ba) (w 0xb44028826310a6 0x5ac42c868313ce 0x117c058421d900a 0x290c1bf8ab10122))) (q (q (w 0x13c05942d180fe 0x35544fd815900b6 0xb44025855b0126 0x1be4131881b143a) (w 0xf441a788050d06 0x55c02d8c1c809f 0x12c2ad80931aaa 0xd3c1e8804f0a56)) (q (w 0x1be410e815d0ffa 0x2164385885d1036 0x8bc303404f82d6 0x876027881e82d7) (w 0x874131cccf0549 0xa92027c04f10d6 0x167210ecccf16aa 0x1564433869b1036))))) (q (q (q (q (w 0x2c3c30a841685a3 0xe6a1a1c52b0732 0x1f64028826501da 0x14142ac827514be) (w 0xd3c512834310b2 0x91c1288b251562 0x11243fe807f016a 0xd7c40d8863087a)) (q (w 0x87443582d10c6e 0x216428283c084eb 0x9441a78a250686 0x1fc05a822f048e) (w 0x18dc34d886b1036 0x2c3c5dc85da84a3 0x14142b588590a66 0x1ff4728815d09f6))) (q (q (w 0x13c31b886b04a2 0x164c69687d484a3 0x14cc23d84cd19fa 0x574282856b10b2) (w 0x101c22f87fd1ca2 0xb4434d827504a2 0x127a128c21d10d6 0x21640658399099a)) (q (w 0x57427d85050236 0x13342c942759ca2 0x40453243438a56 0x1f541c5c34f0ab2) (w 0x1ff403580710737 0xb44128806104ea 0x142128c21d10d6 0x9d617d831f1256)))) (q (q (q (w 0xde40a08acb05b1 0x39443fe45939486 0x27604e80508c2b 0x39443fe80790b25) (w 0x21645a0850504ea 0xe2c08387d505ea 0x157440d834f0872 0x87443586370542)) (q (w 0xb440258555009e 0x17e4391892a8b27 0x38f452880510cba 0x1e409c80cb1596) (w 0x55c13a87d5126e 0x13ec1c580ed020e 0x2a6409386eb10b2 0x153c1a783d114b6))) (q (q (w 0x9442c984810d6e 0x874435835f10c6 0x94616886370d36 0x94c5d9831f05b1) (w 0x13c40d86fd0492 0x217c07381a88493 0x219c2898acf00a2 0x22b436584fb0492)) (q (w 0x94e15082df13aa 0x1ddc3ad83ab02e9 0x94c19d87850f12 0x84432a846d01b6) (w 0x24fc25a8859009a 0x249c34684b91b1e 0x216c4e3835f10c6 0xaac10e886b04a2))))))) (q (q (q (q (q (q (w 0x94442d80f7127e 0x29f46068866809b 0x5cc0ae85610ffa 0x14d429b835f10c6) (w 0x250c028831f127a 0x21a4011821d10d6 0x186443340db809e 0x17fc5e6804b0c86)) (q (w 0x1ddc3b083f90a0e 0xecc19d85a70f0a 0x1ab41b382ad0422 0xf4406d835f0cae) (w 0x14dc29a802310b2 0x21a410e886b009a 0x94442d8863009e 0x29f4552886684a7))) (q (q (w 0xab4711826710c2 0x7d45cd8211042e 0xd7c43186cb0d8e 0x2f2c2f34275869e) (w 0x20440228be285a3 0xab40ba823f0002 0x18940e4826d0c8a 0x2a9443382d10676)) (q (w 0x61a7835f10c2 0x11dc6d785a51741 0x9b4156801b0e2e 0x1162f582d10676) (w 0x9242ce83130621 0x1cc4000804510ce 0x1d643b787850fc2 0x158471687770ee6)))) (q (q (q (w 0x206c13a85070abe 0x14cc1a782a106be 0x13429b853501b6 0x874435825110b6) (w 0x216c07b825310c6 0x843fe400184a2 0x331c0ac8089011a 0x1b22010c0190faa)) (q (w 0x194437185ef0d52 0x310c17d8ab10c56 0x11612e86fd1036 0x2dd408280a71485) (w 0x331c055404d89f2 0xdd404880b10056 0x1ef2015c81b1562 0x56441880b10ab6))) (q (q (w 0xac27c8105011a 0xae1e8834b1036 0x1acc30487dd0549 0x1bcc40d864b0dae) (w 0xc9c51940898d62 0x219c37987f70bde 0x20f4658861b0112 0x13ec1a5869d0b6a)) (q (w 0x1fc52186068113 0xf444e7804b1622 0x21ac28288591036 0x29e42984fb0112) (w 0x29c055cd390ff9 0x29e2ad853310ce 0x2efc2668cfd0435 0x1f5404680aa81b7))))) (q (q (q (q (w 0x219c1a589cf02b2 0x141442c80a7198e 0x2ae429808910d6 0x11dc13580cd017d) (w 0x47401e87211d4e 0x273c0aa87d50042 0x2ac2af85610976 0x1441a58863198e)) (q (w 0x36c42d88671882 0x1a742828859014e 0x214c27d808910d6 0x2ae03c84ac8043) (w 0x1c8403187fd1622 0x46408a8061019a 0x158425d8ea707a2 0x13ec00c881b10c6))) (q (q (w 0x2aa08ec50510b2 0x1ff41e88b1100e2 0x216c010811d1a72 0x206c43380a701b6) (w 0x216462080510d3a 0x13ec044886b0a0a 0x2f7c70f402190a6 0xba42bf815d04e2)) (q (w 0x218419f87fd10be 0x11742e280450b9a 0x218c30c83d10096 0x141c27f834b0d3a) (w 0x141442c8c4100a2 0x214c044886b0042 0x214c34e881b0fbe 0x103c46340218042)))) (q (q (q (w 0x1f540818aa90686 0x11ec2668c3119fa 0x2164010885b008b 0x13ec044886b0a0a) (w 0x112010c8531036 0x35c71e40459036 0x51c578805108da 0xe6c044c69d077a)) (q (w 0x16b2053c04510b2 0x217a053c0a70216 0xa5413b8177172e 0x59418f8cc90586) (w 0x117c30a40ab80a2 0x20fc1ce8083082e 0x1c0c2ce843910ce 0x29442f785590212))) (q (q (w 0x29c00480ab01ae 0x1a7440d804510b2 0x11601088530696 0x394401d80710ff9) (w 0x1f541ce848f02ee 0x4cc4338051107e 0x21645a08089025e 0x1c0c2ce89df0716)) (q (w 0x206c5bb85590212 0x22635e869d0aba 0x29e02883850155 0x8442980890089) (w 0x11410e886a808b 0x22656d8050808b 0x216c429850d014d 0x116022826310d6)))))) (q (q (q (q (q (w 0x2a42053c55b1055 0x10f43fe8c4300fe 0x12c2b4856702ba 0x1bf42ce86190a66) (w 0xcc402640ab9036 0x1fc521802b0162 0xae22f852b1036 0x29c02d8b7b198d)) (q (w 0xac025855b0126 0x2ac4338e510ffa 0x84022885907a2 0x4429869d0696) (w 0x13442bd40019036 0x442e86ff0a8a 0x42a6885c8043 0x8c42c86ff0186))) (q (q (w 0x442e802110b6 0x12a010c04f10d2 0x15bc203842f015a 0x8c42d80210dfe) (w 0x13c434800110ba 0x21a4011885b010e 0x442e86ff009e 0x426a885c8057)) (q (w 0x2592022c02b10b2 0x1bfc1a78d5515ea 0x114010800110ba 0x2cf2000c02b10b2) (w 0x1f52010c1970332 0x31a44c584c10202 0x262c3ea402b899a 0x1362e6885e808b)))) (q (q (q (w 0x135462787250ae9 0x162c52e405b961a 0x21e06b865b0cb2 0x2ae2fa89bd0b21) (w 0x2b65068c550095 0x8da061c0d70bd1 0x3946cd40db9086 0x42e011844a8207)) (q (w 0x476594844914f5 0x15ac42e846503b5 0x256420f861b084e 0x219c2f788630b8e) (w 0x268c356813c825f 0x5ec09783ab1516 0x17ec1b6822f0c42 0x2f9c1b885f10bfa))) (q (q (w 0x217c43188610afe 0x39c028412f860a 0x59642a8305028f 0x5d63158d4f0dc5) (w 0x21640278a7110a9 0x62c10f41db90d6 0x1f541ce80710076 0x131c59c8cc900fe)) (q (w 0x76c21e84490ffa 0x293c2ea886709a6 0x2164027886b0a0a 0x127427d8a8083b7) (w 0x349c0b280cb0732 0x13c267868308f6 0x3a42ac80c0843b 0x11ec693821d00a2))))) (q (q (q (q (w 0x206c0ed8683099e 0x13644fc40c190d6 0x109210ec14703b7 0x3b407b88530d2e) (w 0x1ff45888606846f 0x2b7a124c71700ca 0x10f404f87fd00fe 0x8bc1248e2d0ad6)) (q (w 0xf41f483f910c6 0xdc404fc06101e2 0x13c42a830502be 0x37c3ea81150236) (w 0x57c0ed80cb01ca 0x87442d804f10aa 0x219a0edc0c110d6 0x8763fe85d5149a))) (q (q (w 0x3540678a8b096d 0x1a1411b849119ce 0x2154431815f149e 0x172443083f9009e) (w 0x2164435850508de 0x8de060885b03b6 0x32c124c66f10b5 0x94e1828a8084a3)) (q (w 0x76c42c8251046d 0x175443340c18182 0x8de0838cc883b7 0x155c26083bf1991) (w 0x14411b8d690096 0x2154060886b1cfa 0x14211bc695009e 0x34c427d8ccb1502)))) (q (q (q (w 0x32c40d855913f6 0x8dc42c804f02ca 0xf4442c423790d6 0x214a128c0cb0492) (w 0x564199835b1c72 0x39406f87d5012e 0x94402581470ab6 0x32c124885910b6)) (q (w 0x57c065811501da 0x8da04bc04f10aa 0x30404b84a90f16 0x12c4638ba2812f) (w 0x215211bc81b1ad2 0x208a128c04f02be 0x1a14163827303fa 0x19cc16941fd8dea))) (q (q (w 0x2ca45c6425d96be 0x1dac12e804b09be 0x206c43189930412 0x20fc09c426390ce) (w 0xca414e867b16be 0x31b4131818b0102 0x41c3ea85d510ce 0x141452786850202)) (q (w 0x424429825107fa 0x134c11b804f10aa 0x25c43588590d2a 0x155c02541398182) (w 0x1212131c4ef046f 0x28c3ea88c7018e 0x1a5440d8ac11a62 0xe842c182630d06)))))))) (q (q (q (q (q (q (q (w 0x4e40db8a6b1b8a 0x28e04b80c10b92 0x13c42a8dff0439 0x29343fe40c789b2) (w 0x17543ea886700d6 0x215425183d508fe 0x4e626c8683009e 0x217c2ea86af10cd)) (q (w 0x31c09c838d0ba2 0x10c427d809710d6 0x304277804b085a 0x25242cd8cbe818f) (w 0x128433d849f006a 0x156c02540358d06 0x136434184a108fa 0x83468e82928273))) (q (q (w 0x15a20dbc36b06e2 0x31c09c421d89fe 0x2152063c0970182 0x1414299804f143e) (w 0x31e43580c710b2 0xe7c42f873903b5 0x13ec04b84d9093e 0x4e6435850510b2)) (q (w 0x268c4ca8b2d03b5 0xb1c20c88530f4a 0x136439a80350096 0x1a0c28384ff10c6) (w 0xc1402882ff060e 0x216427d804f10aa 0x25c06081390a0a 0x17ec367403590d6)))) (q (q (q (w 0x98e63686ba8273 0x13c42a886303b6 0x1adc375427590b6 0x9cc2b8835715da) (w 0x9245278685058e 0xa4e34b804f1036 0xa4c42c86830e69 0xaba13ac27510a6)) (q (w 0xa7c19981e90042 0x98c43386f50dca 0x214c1fe86930d6e 0x136442c82490526) (w 0x206c431804b04ea 0x1724430804f10aa 0x1aec429424990b6 0xa4e431835b04eb))) (q (q (w 0x2b4415e8aeb10bd 0x2184163827314c6 0x214a14fc6850b92 0x31b4149829f04c6) (w 0x13c527885510c6 0x94442d81db0d26 0x21ac04b80a3006a 0xa4e37a8d1684c7)) (q (w 0x33407c8c6d10ce 0x38e408a833301a6 0x218443180f704ce 0x92402788550b92) (w 0x216c04b80c70182 0x94443580350146 0x1744657885e81f3 0x214c1ad829310ce))))) (q (q (q (q (w 0x924027885501f2 0x28c04b80c70182 0x3e6435803504a2 0xb1c139881d053d) (w 0x31b413a881b0d2e 0x144027885510c6 0x94407c88590d06 0x216c131809710d6)) (q (w 0x7fc60f42758146 0x160414e87fd03ee 0xccc51e88530cea 0xa4c0fe86e1189a) (w 0x218c34986290dea 0x219c02788551036 0x1a0c07c805104ea 0x304124826310b2))) (q (q (w 0x25c051885b018e 0xd6128803510d6 0x564230808d107d 0x16ca04bc9c302aa) (w 0x1c46840a381ce 0x7ac6ed40c1922e 0xc0c3f283711926 0x39e3788578818f)) (q (w 0x39a07cc613082d 0x39e2a684670a4e 0x1420fec32900a1 0x604028418b8316) (w 0x7fe14b80508303 0x142124c29b00a1 0xa640284251857e 0x9d614e805084c7)))) (q (q (q (w 0x142149c29500a1 0x38c0284295924a 0x37606e805081c7 0x142070c0e100a1) (w 0x1a2c02840e981d2 0xa663488050852f 0x14214dc68f00a1 0x614028429d859e)) (q (w 0xa7e1628050830b 0x142139c27300a1 0x6340284187830e 0x63e0c78050831b) (w 0xb52156c27f05b9 0x9fc16b42af84fe 0xafe1968050857b 0x142161c32b00a1))) (q (q (w 0x28fc02842c592ae 0xb3e13f8a4e858f 0x142168c31700a1 0x2b8402842d58632) (w 0xb6659c805085af 0x14216ecb3b00a1 0x30ac02842df96c6 0xc4e5d780508623)) (q (w 0x14218bcc7b00a1 0x31cc028431993da 0xca65ac8050863f 0x142195ccc900a1) (w 0x31a4028432d95d6 0xd0e6bf80508663 0x14212ac25500a1 0x290402843579c56)))))) (q (q (q (q (q (w 0xa8e151805086cf 0x1421b6c27f0b0d 0x25ac02843759332 0xe6e4c98050870b) (w 0x14217bc2f700a1 0x26a4028439d9c36 0x53e13f814e8767 0x1421dfcd3f00a1)) (q (w 0x10402843e99096 0x89e13f82268083 0x142203cac500a1 0x184402843a7874e) (w 0x107e4bd8050881f 0x142019c27f0065 0x2b2c02844259592 0x9de13b8050885b))) (q (q (w 0x142102c27f0409 0x7e4028427f8c06 0x10be6da805083f3 0x142218c62700a1) (w 0x1d9c02840eb81d6 0x12165ad805088c3 0x142015c02b00a1 0x279469240518146)) (q (w 0x197452e40a38726 0x127600f801d0926 0xd14559884710b5 0xc963848833064a) (w 0xc941d685411661 0x37c449582fb0172 0x67c3b888c90a4e 0x1f8a05cc16d0e12)))) (q (q (q (w 0x93439180ed0a9a 0x1bfc1a7837f04b2 0x99c49582fb0612 0x2e409888e106be) (w 0x20cc17b88c9111a 0x281414640b990b6 0x1d1c05c416d81b2 0x14ac31e40b990b6)) (q (w 0x2d3c373419f8a32 0xa9217bc6990dd6 0xc8457d86c30bb2 0x172437b84db15f6) (w 0xeec2918848864b 0x139434d84d10c5a 0x1bc4268832086ff 0x13441bf8320875b))) (q (q (w 0x352437889f715c6 0xc96192891f0de2 0x2a221bfc5d117c1 0xf6c26a85211a02) (w 0x242a263c8b10856 0x176a267c62d17b2 0x10ec02a85bd077e 0x9d41dc8177099e)) (q (w 0x19ec33b80a50022 0x128400b87350cda 0xbec182829907d2 0x27dc4588521098e) (w 0x17c421583db09aa 0xc9448d837f1202 0x374a052c4d509ee 0x1fc431e85490a42))))) (q (q (q (q (w 0x29605286f70856 0x1aba192c44f0c91 0x363453089a3071e 0x2a841cd437f8be2) (w 0x19f443443b985a2 0xf6e1828a6c877f 0xf9a1f4c3050d7d 0x55445c808d0246)) (q (w 0xe0c41c80a702b2 0xf9e4fb869d06b6 0x252227c2d90445 0x63c12883a30cf2) (w 0xa6c227897f065a 0x2a9c2be409589a2 0x15142bd8ceb064a 0x10f42248864898f))) (q (q (w 0x134e34d8c34899f 0x1baa17fc2ff0a95 0x18b42e584990366 0x1a7c25f86730982) (w 0x1d5416841b38776 0x5e46f143bb88c2 0x1f4c1da82e488c3 0x11ec2668cfd02a2)) (q (w 0x126667e8d1a82a3 0x136e23d84cd16bd 0x3a0a22dc45b1d05 0x350c272c7ef08ca) (w 0x37e06f84d119fa 0x13946ca853d0029 0x1024331849f0742 0x37c25086610432)))) (q (q (q (w 0x37e268845b08f6 0x147428884350029 0x37ec016421981be 0x22ba016c49b07aa) (w 0xe841114435805e 0x150c172802d0946 0x27dc31e8325118e 0x1474288847b09a2)) (q (w 0xfb2111c21901be 0xb9423d802d129e 0x150c6a184af076a 0x134406f821908ca) (w 0x175c57a402d8446 0xb606f8223005a 0x37e46a85d710b1 0x2820f7c1ef13a1))) (q (q (w 0x2cfc1f540a18092 0x175c472421994a2 0x24545be422390b6 0x18020ecc1d9102a) (w 0xc143658c93080a 0x141405c88da87d7 0x52c70a445b890e 0x126e1c68cf68297)) (q (w 0x84e10982171425 0x25f431080cd0fd9 0x99c2bf8a5d0b22 0x128e32b86c88943) (w 0x1dd2257c5d110d1 0x79a23ec47f08fa 0x156c21d8a850132 0xeac4aa40998c52))))))) (q (q (q (q (q (q (w 0x165223fc5370c3a 0x13be17484e58036 0x18f227bc5d30559 0x13dc15d44f988a6) (w 0xd6c34e81a90cf6 0x1ac436f83e08353 0x21540b58a268577 0x206c02d416b90d6)) (q (w 0x276202dc5210a9a 0x32b44dc838d0cd2 0x2040728051055a 0x89402a87cf0fde) (w 0x1a741ad8aef02b2 0x135467e4051939e 0x1444334081998e 0x89402a81b505e6))) (q (q (w 0x217c0408aef02b2 0x215434e835b1036 0x21ac290854d0002 0xc4a028c05b112e) (w 0x25d415682d10316 0x1f54331867501ca 0x6b40d88c09144a 0x216c00389cf1036)) (q (w 0xd6c577805110d2 0x1dda02dc0010d3a 0xbfc5e8879b09fe 0x188c3f087eb0ec2) (w 0x1aa438782150c6e 0x2f7c30d86eb0dce 0x21842bf8ab7089a 0x121c225886300b6)))) (q (q (q (w 0x57c434885b000e 0x65442a805110ba 0x434e835b15de 0x25d4156814680b7) (w 0x198c33986751ac6 0x27c3ea40818a56 0x39408d8115144e 0x112c0af80cb028e)) (q (w 0x8ec45b409f890e 0x1ff442f812f0882 0x289c0b581a9041a 0xfe443183051446) (w 0x112c2b484ff0a56 0x57c2b5843d090e 0x379400389cf013e 0x2184174800110aa))) (q (q (w 0x21a42ac885b0a66 0x502097c05110ba 0x6ac168839b010a 0x12cc54580190faa) (w 0x4bc14c804108da 0x206c43183990cca 0xfe434e835b15de 0x15a427f833f0a56)) (q (w 0x121c225815f0a66 0x216c4e7809f0102 0x14442e8de50ab2 0x2184000885510d2) (w 0x80c156860a8083 0xe940a0841705a2 0x6b40d887d50106 0x15ac21e809f0082))))) (q (q (q (q (w 0x379442d89cf0a56 0x21a440d85330ab2 0x57c34e835b15de 0x442a805110ba) (w 0x13d413289b88083 0x21541568305018e 0x18fc5ce40518002 0x217c4318bed115a)) (q (w 0x2b9c3fe4081841a 0x21640d81e9106e 0x2ae438788450771 0x15ac29b8c270c6e) (w 0x13ec28384ff0102 0x51c5f68bd1115a 0x57c1e6836b041a 0x1a9440d886306be))) (q (q (w 0x1574243844b000e 0x27e00088548103 0x217a040c2a10102 0x5dc1c687c5073e) (w 0x59414c8313093e 0x56c5368a2705f6 0x4be42a810b0d4a 0x10a457a854d0fa1)) (q (w 0x10a457a81888283 0x1ff455c812e82cb 0x442a816508ce 0x504433842915ea) (w 0x4be26a802d10b6 0x214c42f804100b5 0x219c07680f70b9a 0x15ac20d843f0972)))) (q (q (q (w 0x57c25486a50a6e 0x4bc42e800110aa 0x9d40c6839a8283 0x9cc0a382d102cb) (w 0x14442f81ab0532 0x10402d87d515de 0x6434e835b139e 0x3d407b8ea710a6)) (q (w 0x106254881b01da 0x6c08c80430e41 0x13fc1f180410972 0x218c19f85691c12) (w 0x21540af810b0d4a 0x504097885d0002 0x7dc12a821e8087 0x181c1d08079080e))) (q (q (w 0x2c444e7816b0faa 0x18c40887fd10a6 0x21540af881b007a 0x4bc42e800107a2) (w 0x282a028c061000e 0x218c43384bb05fe 0x18e42f815f0216 0x1f4c2b6843d0131)) (q (w 0x269433984a5013a 0x5dc0c78c0100c6 0x1a74299885502be 0x77c0048299139e) (w 0x440d839b0412 0x18e097885d0086 0x1aa436584fb085d 0x269438740998ce6)))))) (q (q (q (q (q (w 0x9d417d80990dca 0x206c1cd81df00c6 0x1c000810b0d4a 0x10c1ad869d0a66) (w 0x18e1398299025e 0x18c0fe818b04e9 0x592031c2730532 0x217c04081ab05f6)) (q (w 0x1f54042805b15de 0x36bc1d48063198e 0x206c14c82730e6e 0x14cc08586a5090e) (w 0x14408a80cb0036 0x1a7442a815f0232 0x402189cf06b6 0x18e097885d0952))) (q (q (w 0x2fb41188cb91159 0x33410687170e42 0x288c18280c7144e 0x42c431885300c6) (w 0x6c08a80430282 0x21540af811900a2 0x18e097885d0002 0x31c0668c8507e9)) (q (w 0x19ac35a826714ea 0x1cb42ee80668103 0x2160af89951346 0x20dc67485071401) (w 0x1ad43358173010a 0x6c08c805100c6 0x57c085848710c6 0x14d40a0800110aa)))) (q (q (q (w 0x146097885d0086 0x12ec02d804d10cd 0x3b407b804110a6 0x57c021853300a2) (w 0x1a94431800110aa 0x4bc42e810b0952 0x10e17f83c88083 0x26dc261805d15dd)) (q (w 0x214c2ac810918a2 0xccc42a869b066a 0x2dc25e885e809b 0x40c3ea801b1a1e) (w 0x2efc696886101da 0x11ec4318bb902a2 0x146020885b099a 0x2ca40e784410481))) (q (q (w 0x14cc10e856b1c12 0x1c6c3b5876d00a2 0xdc410680c7009a 0xc14156815f1446) (w 0x218c000869b10aa 0x11ec097885d0d4a 0x8da026c04110b6 0x24c3fe40518aa2)) (q (w 0x14ac194405b8876 0xaa02ec04110b6 0x206c02e8051118e 0xae026804110b6) (w 0x216c01585190651 0x21aa015c04d0082 0x366a026c02b0a5a 0x2d5c4e480511316))))) (q (q (q (q (w 0x1a242668b61009a 0x216c23d802b10d6 0x135c434402b8082 0x1a4c3a440418056) (w 0x217401a852d009b 0xac43486830082 0xac25740519036 0x21a43768be880bb)) (q (w 0x13c35382af0056 0x13e015886909b2 0x6ac5338cc70581 0x22ec3bf88bd1a5e) (w 0x1ac437682bb128a 0x206c29687bf002e 0x136431b80510d06 0x21a4027869700ba))) (q (q (w 0xac43481db0056 0xd4020885c802f 0x5e00b802b10d2 0x21aa015c2fd19f1) (w 0x442a8d6f0192 0xb6a020c01710b2 0xc4c13b818f0436 0x19c06582bf007a)) (q (w 0x46408a801b1262 0x5c42c86a501da 0x1a1c42a815f10ce 0xab41958312809f) (w 0x9ec6e189b90b2e 0x1a1c3528001000a 0x301c1d940518c1e 0x14442982db00ee)))) (q (q (q (w 0x442a88630906 0x1c410f40518d4a 0x1443ea405d80f2 0x5c4236849280a3) (w 0x12c0338555003e 0xef42118c8d0236 0x5c42c881b007a 0x6da031c72f0d36)) (q (w 0x21617d82bf01ae 0x168c028860f00b9 0x1cbc0278063010a 0x21ac594868718aa) (w 0x1ff427e843d087e 0x16c42b4856b15a6 0x8c42d815f1a72 0x2164431804110ce))) (q (q (w 0x1060008855002e 0x15542a7860d0095 0xd402682a5128a 0x206c02088690d02) (w 0x15141774041802e 0xa9434386f10d36 0x3752027c0171036 0x33ea028c54509a2)) (q (w 0x13ac025405d8a8a 0x1684028805d028a 0x63c18940518d36 0x25fa02ec7d50656) (w 0x10442e854509a2 0x1ff42338a8e80c7 0x219c42a8a6d0133 0x3a5204ec0510df6))))))))) (q (q (q (q (q (q (q (q (w 0x389402e40c988ce 0x25202ec4d1061a 0xbec182805d05b6 0x21ac2a28855013a) (w 0x13c02886f70df6 0x10442e800100c6 0x3b406b899a80a3 0x5c42c84d115e6)) (q (w 0x14414d80990cce 0x10442e800110aa 0x14601184ae8083 0x5c42c804110b6) (w 0x1adc24082f08083 0x1060208aa280bb 0x18e06b8153091d 0x1574499833305ed))) (q (q (w 0x32c13140958b92 0x2764f5836a8133 0x5843228af706dd 0xc943fe8ab910ba) (w 0x40e433843d1622 0xce3068033083d 0x31bc0198d590e1d 0xe8c33b83b5118e)) (q (w 0x174440d85cd0206 0x215433984810cce 0x14cc2e0869b0002 0x1ed43fe40338082) (w 0xf54076806100e2 0x173408180330982 0x1a6c02085330746 0x1204339800110aa)))) (q (q (q (w 0xcc4c583888067 0x104299881b0906 0xcac1e7803a8067 0x231a030c3a3031e) (w 0x206c52d80610106 0x14cc01984bf1a5a 0x34cc030c69b0082 0x5c42c885510d6)) (q (w 0x4043ea810910a6 0xcc4a5869b1a5a 0x40e00080410a66 0x21740af893100c1) (w 0x3b442a8103009e 0x4043ea801710b2 0xcc69680011296 0xce34d80410a66))) (q (q (w 0x257c027c4190159 0x1ac44338dc70ffa 0x13f4281886b1ade 0x12a4431856d14e2) (w 0x21540af801710b2 0xcc268885d0002 0xcac09a40618082 0x112406187fd031e)) (q (w 0x157c2e688670b62 0x241d18061083a 0x57c00b885910c6 0x134442e800110aa) (w 0x1f52030c0410066 0x30dc06780d507a6 0x30c4af85e905b2 0x12a400b885910c6))))) (q (q (q (q (w 0x219c6b7886a815b 0x157c05684431252 0x57c00b88590b0a 0x134442e800110aa) (w 0x257a081c0410066 0x40c2b684fd0a06 0x57c254804110c6 0x442a84d110ba)) (q (w 0x184019801710b2 0x219c55c872a80c3 0x29c44358d6f009e 0x215400b8859083a) (w 0xcc268885d0002 0x39f443540418082 0x104030829b0d0e 0x216401984d110ba))) (q (q (w 0x2b540008855002e 0x74a019c4af002e 0x32ea020c0050436 0x7f436586a90c66) (w 0x63c18982fb05a2 0xa6c40d8e250faa 0x216401984fb059e 0xfec2f4404f802e)) (q (w 0xafc4164061892a 0x173414982d70b3e 0xa6c1d1818f04a2 0x108c29d41038066) (w 0x1f54056803d07b2 0x15a42c282d90206 0x32c42d803309f6 0x1074030801710b2)))) (q (q (q (w 0xb6c0af80230ad2 0xd7c01984fb10c6 0x2af400b88590d4a 0x18201ec03309f6) (w 0x57c2b6841d01ae 0x216401984fb10c6 0x13ec50f803d002e 0xc1406d403d8066)) (q (w 0x16c406140ad883a 0x14bc02582cb10ce 0x218c056886b0a36 0x13ec2b68569083a) (w 0x5c42c815f0066 0x32c21280d0815b 0x219c22480610ffa 0x107440d88630b9a))) (q (q (w 0xcc27d85690ada 0x36e139801710b2 0x10341d3840f0081 0x31bc29886710822) (w 0x1a74352870f03ae 0x36c2e68b410b82 0xcc2ac815f015a 0xf400b835f0aba)) (q (w 0x27c257801715aa 0x5c0288858807b 0x1462e683ac8083 0x17343bd832b009d) (w 0x416d8c710066 0x14443584d10a8a 0x10442d85c10ba2 0x12a027c03d10ba)))))) (q (q (q (q (q (w 0x217401985250a2a 0x4040224051807a 0x2174020885b09a2 0x150c36e832d007a) (w 0x145402888c7129a 0xcc40d804f0a4a 0x2174020885b09a2 0x41674041807a)) (q (w 0x5c42c852710d6 0xf442e803309f6 0x5d418d40338082 0xf622e8609139a) (w 0x1e743f08623145d 0x1f2c118886a8083 0x185c06b80cf0e2e 0x15fc226864d0722))) (q (q (w 0x206c43185c510c2 0x21540af803310be 0x11600b88590002 0x1bbc18d89cd0095) (w 0x21ac5068d650596 0x216440d80450a0a 0x18a42794045802e 0x149428a804b118e)) (q (w 0x11942a286fb0ae6 0x206c022885d09a2 0x176c35283be808b 0x114019877b0366) (w 0x13442ba854509a2 0x27bc435404b8a8a 0x119c1928ab90682 0x217c268804b087a)))) (q (q (q (w 0x215402288670066 0xb8450b404b8002 0x191c322872b042e 0x57c2b58e7f06e2) (w 0x2ae45068b10809f 0x141427e886b009e 0x219c019885f0ada 0x442a815f008a)) (q (w 0x5c42c804b10ba 0x32c13a4051887a 0x26bc15784910402 0x1b74158846d141e) (w 0x10dc27d892f0636 0x1345a682290866 0x356c2ac8cd91bd2 0xd43c5867f0dda))) (q (q (w 0x12a4019881b0b92 0x12c42e8001008a 0x2f62026c01710b2 0x1e8c0bb8a2f0c72) (w 0x32c21182970626 0x218c2b685e90186 0x21642bf86170b62 0x57c019885f002e)) (q (w 0x341c5a8409f90aa 0xa9c1aa846d013a 0x3b463c8af902e2 0x1e7408a8c650762) (w 0x1ddc3d2875f0846 0x185c04f84fd1a12 0x206c431857f089a 0x16c4254803310be))))) (q (q (q (q (w 0x21540af801710b2 0x10641f783e50d7a 0x18b404a805a813b 0x14434d809d10c2) (w 0x21740228867009a 0xed400088550096 0x21427e80c280b7 0x218c20c805b057e)) (q (w 0x219c00b88590b62 0x12c42e815f008a 0x2fb202dc00110aa 0x380c06b8d1d0412) (w 0xafc18d892b1ace 0x3862042c15f05f6 0x2ae411e8607016e 0x13f408e804f045e))) (q (q (w 0x9c408d8391007e 0x218c06b80871262 0x5c42c803310be 0x109c3bb404f82be) (w 0x474393856b0c82 0xfc0f284fd00ce 0x16c408a811b0722 0x254065839c812b)) (q (w 0xa5c6e386d90bde 0x1ac402d8793010a 0x57c42f881b10c6 0xcc027801710b2) (w 0x2154025885d00a2 0x16e02288670002 0x29c4569863106f5 0x2760af85b10be2)))) (q (q (q (w 0x32c2468c110625 0x1e4c36c85ef012a 0x14cc2aa8dc70ad2 0x1ac4042805b052e) (w 0x134027809d10d6 0x12c42e815f00a2 0x206c431800110aa 0x5c42c803310be)) (q (w 0x602288670952 0x1252019c0d90145 0x8c5b740458d8a 0x442d801710b2) (w 0x12c01183be8097 0x5c42c800110b6 0xd456a88688097 0x4152804b10ba))) (q (q (w 0x333c5714001802e 0x2aec3308cb6802f 0x201ac6b10a4e 0xcd41f9404b8486) (w 0x3dc71c80cd0956 0x12435e80c1029e 0x1b4c19e86d48093 0x13e0c18000809b)) (q (w 0x2502028c5cf0001 0xa7c000405b8d56 0x2560d38000810b 0x294204eca250781) (w 0x3cc388409f8a0a 0x317c44540a381de 0x222c011888c815b 0x30e2ec8000816f))))))) (q (q (q (q (q (q (w 0xe07e800300cd 0x206cc5d70001 0x1f5c14940db830a 0x42e0c080008207) (w 0x208ec1870001 0x68c000412f838a 0x5062e98000826b 0x92c12a8cc10735)) (q (w 0x54e2e5800082a3 0x1fba0b2c3ab14c1 0xdc463416b8bae 0xde1de847b1a6e) (w 0x46c07780f31c31 0x6841684175822a 0xa7c1398ce10572 0x414f89748307))) (q (q (w 0x60c14a418584e6 0x104c1ad885d053e 0x198c1ab41878d3a 0xe6c37d8181156a) (w 0xae414a81a10fde 0x9cc14f818319c2 0x3fc000835b0d3a 0x57c0c28187020a)) (q (w 0x205401188068303 0x270400041839012 0x269c0004185811a 0x57c405418784e6) (w 0x62e0d280008313 0x1dc20c6c10b058d 0x18f20c7c88d000e 0x20d1c54f0aaa)))) (q (q (q (w 0x210c10e416b82d6 0x30605080c0834b 0x5aa0d3c4650649 0x9f409541a98026) (w 0x6ae0a384308257 0x6220d6c54503b9 0x1794113418982b6 0x51634d81448363)) (q (w 0xad20d9c50d0141 0x13544d941b58bca 0x71614c8484836f 0xc720e7c4d1098d) (w 0x27143cf41d78dfe 0x77634d825c83b7 0x2c8a0efc5df0e65 0x177c61341f78332))) (q (q (w 0x80603c87ac83fb 0x20e2009c01301d5 0x35424e40eb8aa6 0x8562bf86168407) (w 0x9cc15089e31185 0x8761268000842f 0x210fc24f0001 0x964000422584ae)) (q (w 0x8a61648000844f 0x211bc29d0001 0x914000424384b6 0x70e0e18000848b) (w 0x20dcc1b90001 0x1bc000407580ea 0x1a6034800080df 0x2036c06d0001))))) (q (q (q (q (w 0x1cc00041a18342 0x2f9c5d884948003 0x2aac1b54073817a 0x2a446240bd86de) (w 0x84c4fe40a98fde 0x16340228e8c8497 0x2ac2022c0d700c6 0x27cc15b83790342)) (q (w 0xa8411481090692 0x89c114838080c7 0x9042838444844f 0x1c5c390876f0462) (w 0x22dc06980cd08ae 0x8340af8305034a 0x210c3b1424d9446 0x257a127c56d083a))) (q (q (w 0x1c5c11842558c62 0x96610a844d04af 0xa2a12dcab71205 0x9760698117003a) (w 0x2daa13bcbdf0e0d 0x1c7203dc07b043e 0x130a13ec10d130a 0x242a14ac4c9078e)) (q (w 0x1bbc6ab429b82a6 0x40e0a38102853b 0x3dc67785a514e9 0x8dc081429f8cb2) (w 0xa96012817e8207 0xc0413487c10512 0xa2a156c74d0ec2 0x33f2157c0cd04d6)))) (q (q (q (w 0x146409442b18fa6 0x4a626d82b1191e 0xac64758ca711e5 0x168a15ac0d911e5) (w 0x6840f342bb8f26 0x230c1a98279056e 0x9ec0c580a8856f 0xd0a054c97512e2)) (q (w 0x9c4be411d823a 0x1d844c440278052 0x17c431a8eab04f7 0xb1e1808cf88583) (w 0xb2625b84210969 0x6a2167c06918f9 0x5aa005c00b001e 0x360068011002a))) (q (q (w 0x5ba007c8191045 0x4657c89590e2a 0x15ec2bb8511034d 0x14fc006401589aa) (w 0x560db80150a92 0x13c03e821f040d 0x5be34e8b66809f 0x6320c3c085030d)) (q (w 0x63614b80850586 0x15641ad810903a5 0x6de042831e8353 0x9d20e9c1ed0c9d) (w 0x10b40b5826501b6 0xb6407681070556 0x996210895883db 0x10f403c806f015d)))))) (q (q (q (q (q (w 0x8ac083864502d6 0xd9437589230c36 0xaae2ac869b0666 0xb0e0bf874f0fb5) (w 0xb5e21c8a990019 0x83a16dc1b1122d 0x6dc44e420f9a3a 0xba627188f085c3)) (q (w 0x26540a58e8507e5 0xc14063836b066a 0x23c31e414b8fe6 0x23e54f80b300fe) (w 0x79a177c1b71131 0x10b408e42f3848a 0xc8208ec187010a 0xb0c1f542f78de2))) (q (q (w 0x986130800c8587 0x272186c0930019 0xde4117821d0096 0x16d4193834c813b) (w 0xc4e1a586f30d62 0x15642dd81090f6d 0x23da18dc34b0d36 0x12c1cd431d96aa)) (q (w 0x32f218fc379043a 0x17dc0138659137e 0x1f5c18f4027808a 0xe218fc34f046e) (w 0x1b143d840398452 0x32190c4ff0a0e 0x1bbc1658a0d007a 0x86201ec69b0d62)))) (q (q (q (w 0x248a10cc2671b52 0x57c498832581da 0x4240b743298666 0x156434d83288657) (w 0x80c01f80668653 0x24c43cb811b0e5a 0x6fc499815f01ae 0x2262194c3290952)) (q (w 0xca635883290656 0x1c3c0d48e7d1139 0x5ba194c6a50652 0x6a4084870f0d62) (w 0x1a94194888702df 0xca40b7888e8653 0x3514556416f8d4a 0x5be06c816e8653))) (q (q (w 0x124c28180290651 0x146c00743298922 0xa745a2800d0a9e 0x2f6a007c6ef0596) (w 0x15fc4df8bdf1a12 0x2422165c267155a 0x34743b282cb00ee 0x177c4b3890e8597)) (q (w 0x2c9c3a587210596 0x5d4051803f01de 0x272c278811b022a 0xb2e06c815f01ae) (w 0x3424213826502fd 0x1c847288d390e96 0xfc07781750146 0x35c08d81151396))))) (q (q (q (q (w 0x28e4958a4503e2 0x284c10f8195025d 0x4be0058333147a 0x1af43588325072d) (w 0x12544c2802682ff 0x22cc2828a511c7a 0x200c03a812f02fe 0x99c45780a302ba)) (q (w 0x24ac45580d71152 0x862013ca4502ee 0x18dc01e88b30a0a 0x1564013417f8016) (w 0x1a6c16580d702fe 0x9e35282a1057a 0xc920bfc3770229 0xd8c03a8943025e))) (q (q (w 0x15643b2817f0312 0xc0c0bb86b1007a 0x24ac52284f111ee 0x22941b68c7f1a66) (w 0xaf401388ef11da 0x1a940b782a104ce 0x73a013c69b0016 0x25fc16b416f8de2)) (q (w 0x151444e835b0212 0x16341ee419589a2 0xa34590850903e6 0xc1451a846b02da) (w 0x5b60b7819501ae 0x13ec02e81a7151d 0x2b941b1805e832b 0x1743b280c502fe)))) (q (q (q (w 0x13c4486830318fe 0x99c06b8d331256 0x2c0b7816d05b6 0x17e01384d10a8a) (w 0x1c4c248846d0811 0x17431e416d89f6 0x1514268897f18ba 0x7ce06b869b02da)) (q (w 0x7cc37d816d19f5 0x151434d805f01ae 0xcac4454027804e 0x1c3c0d4405f8d62) (w 0x9c352888b00be 0xcd411c8e5a80bf 0x99c6b383cd1182 0x5b60af89cb00ee))) (q (q (w 0x32143b280cd02fd 0x272c0b6830305fa 0x57c02f826700ee 0x233c45088d111aa) (w 0x236202fc0271196 0x22840058305007a 0x5fe1638bec82db 0xb0c2c4821508f1)) (q (w 0x9a45d58bd10f82 0x3340698bed0d5a 0x31c0d2820d02fe 0x23641828a23144e) (w 0x12a4005888b001e 0x3e468815f0c6e 0xa2446c80cd0295 0x99c4e5816d007a)))))))) (q (q (q (q (q (q (w 0x2344005815f001e 0x77c235400f9142 0xb0c3e0403d858e 0xf40698bed0d5a) (w 0xab43b782410bba 0x31c1e6836b041a 0x17a01ec30502be 0x9c46788cb001e)) (q (w 0x5ac03d80d0801f 0x13440058c711c4a 0x17e536880708ce 0x3b45e88da907e5) (w 0x324097809709f6 0x281c06980cd02ee 0x222c15e82671182 0x2364403807500be))) (q (q (w 0x234435282f714da 0x3c46a84d10a8a 0x17e01388a1119e 0x17c182816f11b1) (w 0x36400780271142 0x9e0a088dc801f 0xf344958d1d0ff1 0x57c06b84f11ace)) (q (w 0x9da02fc02311c2 0x261419484fd0afe 0x1cec13582af08e6 0x16c40518203007e) (w 0x57c06b89310236 0x238402f830305fa 0x8c46d88e511be 0x9a02fc00f01b2)))) (q (q (q (w 0x11cc67a40278046 0x39dc642827d0f72 0x24ac4df8a0918ca 0x2c5c44b80b704ce) (w 0x15fc09880d709e2 0x132c01383e90066 0x36401188e511c2 0x3c3c1800f00be)) (q (w 0x17e053800c804f 0x15b2027c60f009d 0x11244b3856b1972 0x156c0ea407b82c2) (w 0x3ac27a863d0786 0x8e41068bed04d2 0x23446b383cd0666 0x2354445869d119e))) (q (q (w 0x24c1698d22812f 0xbec31e804f0ab6 0x201c62a809701d6 0x1a1c02888d51b8e) (w 0x1a74358800b119a 0x64204bc88b06b6 0x9a41768119039a 0x2fb470c87570193)) (q (w 0x22dc11c80cd08ae 0x11346b383cd14da 0x57c2bf8271042a 0x19c066811a81a3) (w 0x39dc396871d00f6 0x85422680d10f9a 0x57c2bf8bdf04e2 0xa7468b826080f7))))) (q (q (q (q (w 0x25c03d88d50dde 0x2c445869d06b6 0x386203dc8d1119e 0x12406683031bf2) (w 0x17ac49c89cb0232 0x2324467807b01ee 0x18ec1e1404982be 0x9a4182803d09ea)) (q (w 0x8340638bed1756 0x1ee511815f144e 0x1ec2f882150499 0x8340638bed1756) (w 0x1ee511815f144e 0x274c2f589cb0101 0x12446c807b01ee 0x233c46888cb02be))) (q (q (w 0x3c01388a11192 0xcbc0d385788093 0x1ee37885270a9a 0x2cc03f8093092d) (w 0x8ac1fb4081816a 0x91451281e71ae6 0x1d40758081043e 0x18dc536880708ce)) (q (w 0x153434e83050016 0x222c03d88d906b6 0xb2429c408181be 0x1e9c32a86ab096a) (w 0x33422b8c850f8e 0x31fc2f5825d066a 0x3dc1338e3913a6 0x234403d88d90102)))) (q (q (q (w 0x9c45088c9119e 0x3e024855d001e 0xae404481a105a9 0x63446180050436) (w 0xa5c34d8273010a 0xe6c169800c804f 0xafc62a804f141a 0x20fa024c6b10d36)) (q (w 0x2cc0ab845308be 0x2e9c491822b020e 0xdac1b88333045e 0x1cfc07e404f8d36) (w 0x11c458d83e30036 0xb8c173865f08e6 0x8545ef804f04be 0x124448857f089a))) (q (q (w 0x16c42ac880100ea 0x9c447815f1b8e 0x2c00786b1052e 0xb8431b8023037e) (w 0x9643d5407b801e 0x107403080cf01aa 0x2b40af8b8d15a6 0x1af401181bf111e)) (q (w 0xa4c06585e880c3 0x20666d82fb0216 0x15b4299824f083a 0x27dc28285b10ad2) (w 0x60404282730c6e 0x1ec0db80608113 0x1c3c0444061801e 0x23b44498027121a)))))) (q (q (q (w 0x6fc00786a500c2 0x18631b89f70046 0x1ee5d8848917cd 0x85432680cf04ad) (w 0x7a410b4089889a 0x4542cc80ed14c2 0x108c4838258812f 0x11345e7809701aa)) (q (w 0xbba04bc181042a 0x186030800f01b2 0x3c03081b7110d 0x10b41de8d3480c3) (w 0x2b60ff82930cf6 0x4341aa8d070ed1 0xe4c2fa81751636 0x1dc2bf862117b2))) (q (q (w 0x740ba40d1842a 0x275c21640df8236 0x1d4380863d0382 0xafc14b880d00a6) (w 0x18dc506814100a7 0x3f614b86b11b8e 0x1d441aa8e751ccd 0x85406880df021a)) (q (w 0x52e2d8812f97be 0x2c6c26480191359 0x341c0f689bf08da 0x13c12f833504da) (w 0x27dc34d85b117be 0x282414b86b10c6e 0xb6415f85590afe 0x15780ea)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1122437),(1,688374454119849186072822095878),(2,105015642783865),(3,139102516093015),(5,163),(6,14631420108),(7,1035944475413651509),(8,277330609134629154882717171756),(9,122055656874036),(10,17181712597),(11,1139547059529457784),(13,2147663877),(16,262474421304563426528397156373),(17,8120885333),(19,76473413496155211956166708),(21,35738087759892),(22,15101255893),(23,16107708528),(24,8117486230121823289488),(25,55531041890309),(26,16980385985),(27,76472749417889753648914594),(28,9076879071883679948962),(30,309518863655454435261511286837),(32,118478862856830813521690670),(33,1012672734978306524923184807953),(34,563009883583717429),(35,9224241334949502181530),(36,9335083943820073771060),(37,12953460911),(38,633901773896676373164203671724),(39,41543243216103018816162304759091920928),(40,1974501),(41,76473413554721244404154384),(43,999908531435126919),(45,309522188201440358895484256325),(46,15101288663),(47,981896881704714385),(48,569520125850228166064727564342),(49,118210453495984),(52,9731907719),(54,1122439),(55,9731907717),(57,92798047644405389431966495723935155872450470144753670),(58,1187977),(59,508942495712141344),(61,20605305819587981918329865953625096241),(64,191582222995371748108795829538650359043485811891142688),(66,12416639028),(67,55531981676597),(68,309516143387856826214683770901),(69,132506252402881),(71,72543592894139377095082119),(74,15503646887),(75,2051917665728741080580015468514628093857923090),(76,9002857885867222401045),(77,113260906021007),(78,40877675845913709095281745349663490128),(79,563009333559468052),(80,8322211925),(81,279806489213181904881289961504),(82,1080987619922444408),(83,113812205387921),(84,828762946817523832),(85,508967237811191853),(86,4990076949781222689488938439311412),(91,963886880704634934),(92,1013427578131193942),(93,1062970472298815621),(94,3911002511690755735574),(96,68177841971287),(97,249),(98,8302034752147771941026),(99,562985691106353184),(100,3278349757302664366799027849803804455307640838),(104,1260136400556413864979420771782513488673636368),(108,241),(109,11074052148),(110,10000425012),(111,247718322618138640),(112,117107988783156),(113,10000310324),(115,16980385937),(116,117107988668468),(117,1108017465165308094),(124,76472675594879163092541580),(125,423386197420032007),(126,76472490699538730391707700),(129,117110941712436),(133,11611185204),(134,222656809050118),(136,5132068673496845767985538316533905),(137,486444288650149893),(142,1080989819080204340),(148,986407080080089250),(149,139101174456467),(150,1824005133320118278),(151,10323037393358142645629784251895878009955092267024),(152,138552828133500),(154,15503581351),(155,58337607573913975198597274),(156,563005484933161020),(158,549493036447866899),(160,229),(162,1153053461439013079),(163,14295408692),(164,15101239504),(165,1260136400556413897171604522886963452476391440),(166,131955690741894),(167,139103723774005),(168,8892267481320670691380),(169,231),(171,1551057613429636836246027779358193821174800054415652192288),(177,1324114371378864147),(178,20771337624601056419397614313392160812),(179,139104194404535),(180,97926681165491703145660485),(181,9798992004),(183,16980386007),(184,609133602755144512689226924182),(185,391859351230799904),(186,247715573033730052),(190,1315079681447600132),(192,100609676443681),(193,1117010369560313872),(194,7305734894393895223431),(195,118209782014004),(196,123154966519841),(197,12282290311),(198,139100503253044),(199,1139528365683712054),(201,2535563674878206250424883950837813),(202,15101255773),(205,1324087980348203014),(206,459414994439020564),(207,131956228137166),(208,12282355879),(209,131956362371276),(211,15101280465),(213,81922609545268),(214,123710025072726),(215,2271892338544684694316302878474256),(216,105561505751093),(217,53332153114677),(218,4575346525265165926444),(220,12416589991),(221,136354408792184),(222,68727664648261),(223,7181353014),(225,1515697),(226,990910679573217332),(227,4612172462718655569941),(231,17181712599),(233,62127776178221),(234,137453853139055),(235,123708011643042),(236,74960522038520270707163152),(237,74356059178275094559817878),(238,118761685901487),(240,1010196855158192876377390923853),(241,123709823779009),(242,59380405968901),(243,102266259734690),(246,604187282653389163343596937268),(247,55531914272813),(251,463924643527843847),(252,9298122889581065871412),(254,33853944789827131569438764),(256,8154420244067006873733),(258,76171182140351089443242037),(263,1182079702658448434847217676399960976684908548),(265,61026586763311),(266,56631627087879),(270,12953460909),(271,11879686289),(273,14362214486),(274,12953460881),(275,1153054008711561399),(276,12953526455),(277,131957436235919),(280,14610384306913283522592),(283,12953526324),(285,32039855012066195602448405),(289,16174686353),(290,11879702673),(292,9002839868169239298100),(293,463924641380343855),(294,170159794802595731748581820655365364482054),(295,37782510959200007860224032),(296,101166680678452),(297,563000535318700052),(298,309517654729621308735352324172),(300,309516143387856815217352785924),(301,9298185902041758228518),(302,29140413759493),(303,307041170003677785039921643566),(305,9002857885867223187508),(306,495452590638358607),(313,12282388532),(314,9002857882567748780084),(317,3910998008641085620268),(318,1824008432324231172),(319,1130504672546816052),(320,68725651234869),(327,262470492332660276116754890770),(328,131957302001805),(329,846777896022474804),(330,9076798001593970106518),(331,16980549684),(332,16443416628),(333,16643981414),(335,463925193283657781),(337,55616048501530842670792756),(338,1315106069726666773),(340,2150175607069896729350563697115180),(341,41543243216100900650327284341734367265),(343,3557064723),(344,72543961901050404488642620),(346,15033303136),(347,828762948294164630),(349,9335151511563346231484),(351,16980090932),(352,309519165886913824376356249646),(354,134698496884788),(355,68723436593172),(356,47834259382294),(358,382851049645481989),(359,96766755176583),(360,103915527094324),(361,137455463948463),(362,1139514621251829812),(364,14429610036),(366,604171564735598771315673407509),(367,9335169512216416157748),(370,1103503968993730758),(372,53882311630898),(373,56630687965263),(376,137454054760658),(377,837766849014022289),(378,131956295262421),(380,1013416031312355440),(383,15089999660526313381934),(390,119860458823823),(392,139104395567156),(393,76473634969699927759192247),(394,123315045764145496264917068),(395,7859141735599918301236),(396,1153060609606819892),(397,8855473101505333493943),(398,1008924526984003680),(399,12953337908),(400,2535581006038756241241284419207212),(408,118211795263540),(412,1139536064412590180),(415,6308945939),(416,139103322202328),(418,106115691282594),(419,490925348289355796),(424,95669055668379),(426,122105677222655503660146720),(432,4169459600602197123133),(435,123314012687923975297695796),(436,1080932088410931287),(438,1008859098793811989),(441,66498041373286456242569352),(442,9335137990867785367604),(447,2535581006945598143874949244633132),(449,1116993323036344440),(450,76472970819354883570466868),(451,2515281263461055165612601662619680),(453,14429986963),(456,32040260898990309553471508),(458,11953954086056383250441),(459,307041168638452087100130238486),(461,95669055668276),(462,1139536064815464500),(470,1139542662556950743),(475,15503843473),(477,8191084036539003576372),(481,60480052453383),(482,117661972586617),(486,53330676514864),(488,1794261),(493,563012080190791697),(497,1837526928123871308),(499,614090803521227667739163787384),(502,932334193106534532),(504,67102393575601130919706694),(510,562985691509088288),(511,16107044964),(513,32039854985043496782700550),(517,623979210270192887048948482172),(529,224855832305670),(533,123709353992340),(534,131951395651636),(538,16107044928),(540,118211393077398),(550,463926291318824992),(551,1080987620056530996),(552,132506252460245),(554,1139542662422733013),(555,216057591799814),(557,7896075727001489162325),(560,4612194981816908029997),(561,1085480221950484616),(574,117112150016204),(575,508963389251969103),(588,74961518356394068535197816),(589,6051198668645304672325),(591,990910679573102740),(592,3800484172986658881542),(593,68726724984883),(595,9261364524272049627284),(597,1139537163924217958),(598,66498594793623066038599816),(605,123315045795675641727344672),(608,999917878962077846),(610,1139533865389334624),(615,614071457461099532494769496145),(617,999917329072046230),(622,508960090515800081),(624,2515281263461018231586559636373536),(626,2535581006945450578904267639373830),(627,52232909922324),(628,2089338281779071533674134981754899),(631,20771479608898944900327322831668035602),(636,1080983771363770513),(646,563003285574426677),(647,37480611536681379847323724),(675,9002970490149544894533),(704,309517049934625055603434119185),(705,15436906723),(708,37782953708079925550268453),(721,1139544861982818492),(724,869295895434543239),(728,508960089911697440),(730,139102114029751),(731,15089900570890291265540),(732,16107003984),(735,990895283725615249),(737,1139532215585603648),(750,563003284902903825),(757,56630687752199),(758,56631426015279),(770,37480722248663321169739820),(784,56631627382820),(785,1648379043718479918),(792,68726725288027),(806,55531511914501),(821,292764215503224854),(838,53332421566486),(848,990909028627521669),(864,114358941220999),(870,141300197097568),(872,76473782494107423305220258),(877,46733271146546),(878,999917878962077875),(884,9335043388883439091857),(896,113809185407112),(898,113811064496264),(902,122108481159302445227499552),(907,218254266122244),(908,508960088569380881),(909,1751958533056086060),(910,222652312633348),(911,3318039),(912,224851335888900),(916,3252489),(918,3318025),(919,3350793),(922,1098998720098902164),(923,3099287203109908037636),(926,139104663568468),(930,3318043),(935,3252517),(937,3350821),(940,3252519),(943,3350823),(944,1769972931565568044),(946,1783483730447679532),(948,1819512527466643500),(949,1842030525603495980),(956,1806001730732277836),(958,3219773),(961,963886881375723584),(966,454917442796625937),(967,62126769553425),(968,508967237811183693),(969,139104328851662),(970,3252549),(971,122105677222655503794348064),(972,3318085),(976,1787963140617969668),(978,1824016129241759820),(979,563017027187785773),(980,1783483732595425356),(983,4169459615997910360143),(985,34156250045217882449068076),(989,968379483135443008),(992,68723436593188),(994,563012082606833700),(996,828762948695752724),(997,1139543211305615412),(998,14905446628856040955950),(1003,12953559092),(1015,131951194325124),(1018,18611342091828023391813664624034856964),(1021,32038895677778925147488278),(1023,752701700024875955080495726608),(1032,47832446869511),(1042,495452590235639891),(1051,68723839180817),(1062,123706870472837),(1087,32947139726638968994431054),(1092,127003392000132),(1116,1117012568181407864),(1118,633901773896676373164203933900),(1120,32989040254996),(1121,6789226075725002719382),(1129,110620845065367270690504742),(1149,1837582454534914124),(1160,7231902889799566033029),(1164,1842028328526471187),(1169,75566940604988957824368790),(1173,46733271162933),(1177,508960088569397265),(1180,47832447057940),(1184,32040076413534074370113605),(1187,1153060608667254997),(1193,495452589698629654),(1196,60480052568134),(1198,141295566651456),(1199,3911137635074820390988),(1200,1139544862318362812),(1203,508966138030858257),(1209,12214796342),(1210,101167352135830),(1211,12885721152),(1212,563012082741321796),(1214,30240126828564),(1215,123709958062285),(1216,1842018980529963016),(1217,68725584339004),(1219,123314603042287727168667680),(1221,122060287959175),(1224,122060489080974),(1226,14905446628856175190060),(1230,828762948495523990),(1231,139100905013300),(1233,32039854985043497118449708),(1237,32039855012066195602448388),(1242,140750441873584),(1244,855785096552530070),(1247,463924641380319239),(1251,51682885427219),(1253,30240126795781),(1255,14295687315),(1257,562985691240636436),(1259,13758505095),(1262,113811265822856),(1274,463924093772226582),(1275,1966243),(1276,118761551667348),(1283,32989040255012),(1284,508963389318815791),(1286,16980336855),(1288,56628540219439),(1290,37783101318059662709833774),(1291,34156176249234388490338350),(1295,53332622934081),(1296,8855464076159572877366),(1297,563003284097843253),(1298,138000387637410),(1301,563017031214440493),(1303,12027772588649064611918),(1304,136352260620342),(1306,563000536660975669),(1307,2150185511495946056326714382131204),(1310,12819202210),(1317,67623992074260),(1318,508960090381361169),(1320,563009333223923732),(1322,463924642386616327),(1332,2150150838898976585444420363845654),(1334,62126769537041),(1336,563003285440168001),(1338,30240126844950),(1339,47833453879334),(1340,563017031214735452),(1345,75566940623001156706558099),(1349,262474421489161483201370275844),(1350,563017031214342189),(1351,123709823836368),(1358,936845491261546632),(1367,139104395894989),(1368,106115557081250),(1371,60480052568102),(1377,10847149437785721061430),(1379,1153060607929024717),(1383,563017031214735420),(1385,563003286044188704),(1388,7637807827212045525128),(1393,1139547059529613432),(1395,8191178622027722571921),(1396,508963389520404559),(1398,9076874545743393079471),(1412,1842020078497988625),(1418,62127776047141),(1420,1134986279256858657),(1421,32039670540121858879045636),(1426,869296994543485073),(1428,15053052129185513554001),(1431,1130507972356915350),(1434,1153054009650938018),(1441,4161200147),(1442,1139543209560957090),(1444,53332421550148),(1445,1085491220020134095),(1450,16980304065),(1451,1139531666433941652),(1455,118761685926095),(1462,114361021636741),(1465,130299712094288),(1466,140750441906352),(1468,932341889620869256),(1473,508960090381459488),(1477,563012082607079492),(1478,563003285440167968),(1479,16912310332),(1481,77380587615855029379383470),(1483,4612194980717128228900),(1485,3910998008641286946860),(1487,8389484636),(1488,563003834994483255),(1491,1126030763626258622),(1492,9150521906049252991096),(1493,68726725025851),(1494,1117010915222388856),(1506,279804977871408416812245041188),(1511,68726255427661),(1512,68725651284027),(1513,68726255394893),(1516,59380540940324),(1519,463924644199129120),(1520,16644874360),(1523,59380540940356),(1526,3910993502292410744876),(1527,9335169515514951745656),(1529,418872699906048006),(1530,141295566585920),(1531,7181320242),(1554,633901773896676373164203933905),(1561,9150670546281929171064),(1564,1139547059999326328),(1570,8228184690818836168840),(1577,8707854109071898083473),(1584,4612194980717128228932),(1590,563012080190726176),(1591,77380476935390587122335950),(1599,463906499438460975),(1602,2150190451166623604740542028726276),(1604,62871226962398830050476096),(1609,563017030878896181),(1617,224853684822022),(1623,4612194980716792520757),(1625,855780146803818641),(1629,9224444015624163000482),(1639,16980287681),(1641,50583239802933),(1647,136348636741648),(1650,436899747497435168),(1651,563003285842878496),(1652,563000535318634528),(1653,1153054010859307223),(1657,53330676203540),(1659,7231862348606625349765),(1662,120960776315013),(1666,463926293466570784),(1667,441397847553171511),(1674,140753462108350),(1676,1139548160517644476),(1678,292763115857379348),(1689,562996687028019253),(1691,139102651064525),(1692,62128917299217),(1693,118761685901447),(1694,4612194985664661921840),(1697,15101255815),(1705,123709823844559),(1712,936861434247258248),(1715,53330676531260),(1721,137454927200439),(1726,563009333223759925),(1737,1040432681274720422),(1740,10847149439983603335174),(1745,17593662578695),(1748,563000534513369133),(1763,76473782561602588071436305),(1766,3099395315890183536646),(1768,16912310364),(1771,508962289807368260),(1774,1459226208289464324),(1777,563012082741321764),(1783,62127776063527),(1788,35738154803217),(1796,53332622811168),(1797,3763342978061292322820),(1804,81073589989720068),(1807,32039854985043494433767428),(1808,60480052158502),(1812,32040076413534074370113612),(1820,47832917008437),(1822,563003285440184340),(1832,62128917282833),(1837,17614360175956980680733000241349042180),(1842,2150190451166623618253540068524053),(1850,55531914371117),(1851,15089914069593136472110),(1852,120958896783493),(1854,563003285440045109),(1855,53330676531248),(1859,68725584339012),(1867,1013430876733210772),(1875,224855966539780),(1877,68726724976693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720664 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c38086130019 0x28f4085821f00fa 0x5b615581ed1246 0x27dc34d807502ae) (w 0x156414b86b10c6e 0x55e50682d9057e 0x55c2bf81890295 0xa5c3588dc701fa)) (q (w 0x359a07ec061001e 0x108c08a82a7061e 0x6643ce87a30efa 0x178c2d58a2f02be) (w 0xf7c0e881cb0bc2 0x1c1451e414b8046 0x55e4fb86e518de 0x97a0bfc1411205))) (q (q (w 0x646536878f066a 0x198c33a870d04e9 0x37c0ab80cb021a 0x205c068807502ee) (w 0x15fc10a8bdf0322 0x1dc2d8855902fe 0x52c07e870f02be 0x18434d800f0d4a)) (q (w 0x7d430240d18c6e 0x186c3228643088e 0x1dc1998335174e 0x56c536878f047a) (w 0x37c024880a81bf 0x1ac431b89f711d6 0x64206fc55911ee 0x3e207ec57f1412)))) (q (q (q (w 0x28f41e5852f00fe 0x1324261829502e2 0x341c0f6846d1246 0x2834027825f066a) (w 0x1ac44fb869b057e 0x3e603a8559052e 0x202c2bf88ef11ee 0xafc506816c8297)) (q (w 0x202c03a814b0026 0x37c2bf8a0901fa 0x23dc35882970ab2 0x1a6c00780d111de) (w 0x34631b89f700c2 0x37e08d82cd02e9 0xe7409987010f25 0x196406f80cb0776))) (q (q (w 0x2834024805301f2 0x203c03b855900ea 0x1ac414b8dc702be 0x3444768905121a) (w 0x18dc4fb8061001e 0x268c0b48e868093 0x15b4118841d0f2a 0x1dc2d8856918da)) (q (w 0x14145e886bd1ba2 0x28da068c15f00a7 0x15fc5c580291412 0x1d3c03b823081bf) (w 0xa4183817d02be 0x2e5c2f886cf18c2 0x55a068c50501a2 0x29b4405855900ea))))) (q (q (q (q (w 0x2f6406f8acf0d52 0x50447585f11756 0x1c3c06888ef11da 0x1a9431b80490d7a) (w 0x126030869b001e 0x2472068c7cb07fd 0x2c06880fd81b2 0x17bc16982ba81a3)) (q (w 0x5dc0858bd90736 0x42e15f82970d62 0xcd44ca812d0021 0xe42008cd671bf2) (w 0x11c403d80730916 0x97c19a8d071cfe 0x3e4409801100e7 0x57c226821517be))) (q (q (w 0x1f2c484890f0afe 0x1ee068800b0046 0x2f7c10a844d00e5 0x6ba039c57f02be) (w 0xdc46b3801103de 0x113410a8bdf00e6 0x243448b857f02be 0x4601180d100f6)) (q (w 0x1ce234807502a1 0x242203dc0d907fd 0xe44067825901b2 0x374403d815f0c9a) (w 0xad400886bd0a0a 0x46030800f0092 0x17bc69c81e500cd 0x168c4af872f1302)))) (q (q (q (w 0x8c27d84fd06ce 0x22942d8899f052e 0x70c64440499156 0x200c21e807500f7) (w 0x2b40248e510ada 0x2f7c2ac82d90216 0x18dc413869b042a 0x15fc452899f052e)) (q (w 0xb3a024c141114e 0xa442168647045e 0x15942d181110bde 0x34614b863709f6) (w 0x257c2b3843d00f5 0x1ee16c80751156 0xccc2e187bb0871 0x32c16e839d19ee))) (q (q (w 0x11c45a48491071a 0x4460ae8803052e 0x159a096c38f1bad 0x1ec21f861d04ca) (w 0x2b40688111025a 0x200c2ac80750216 0x229c2bf804902ba 0x1ac414b899f0282)) (q (w 0x209c34d80231166 0x12631b88a51152 0x29e436786ad01bd 0x14144bb8b970be2) (w 0x229445488ab0092 0x1e045d0830a8093 0x9f458d89830bfa 0x8545ef895f04aa)))))) (q (q (q (q (q (w 0x15fc5e7802315a6 0x200a03dc5050c9a 0x229c03d815d00e6 0x22bc3e588b300a2) (w 0x209c45488a50092 0x3c03080111156 0x45416a80988023 0x230c15c80ed0342)) (q (w 0x1a7414b818d000a 0x93a002c08504e6 0x2b4c21f85330102 0x4c4387850514e2) (w 0x2140c085b1000a 0x20cc00786a504e6 0x8c3c188db11c2 0x4ba002c6370022))) (q (q (w 0x371c0a088dd0afe 0x57c2d886b1052e 0x952024c02311c2 0x2b4c029843f0be2) (w 0x16c4024813114e2 0x3c00280b702be 0x236c47088df0f06 0x4411180110046)) (q (w 0x2bb416840058046 0x94413f82931976 0x9d2008c273085a 0xb9436e81dd05a2) (w 0x10b4062800d01b6 0x25fc6a1805d089e 0x126268800b0a8a 0x36c00840518c6e)))) (q (q (q (w 0x1bec675401182d6 0x3c02480538a8a 0x1ac418c4049800a 0x2ac3b440618de2) (w 0x15fc04b871d0c3a 0x2eac0c0844d042a 0x1ce4bc83930be2 0x237403980cf0f91)) (q (w 0x9cc04281810282 0xe6a039c02311c2 0x23403e80b3048a 0x5aa03dc0750d82) (w 0x4c03d842d19ee 0x29b40c1846700ea 0x2eac1c6817701be 0x23742f8897917b2))) (q (q (w 0x1cc05b854d0282 0x1a9431b80610262 0x88c01188e1078a 0x14024878311be) (w 0x201a002c00f0046 0xa5c6e3815f01f2 0x234400786bd0d62 0x23542bf88a11412)) (q (w 0x13a024c005119e 0x57c2ac8acf0d52 0x2eac403807501be 0x23642f8896717b2) (w 0x222c0a088cd0092 0x235446888a1001e 0x12600288cb119e 0x2f640148bdf1355))))) (q (q (q (q (w 0x15fc5c584ff0a0e 0x236446682a30be2 0x604013811d0356 0x3c0248187010a) (w 0x235446888a1105e 0x9e00288cb119e 0x3c013805111a9 0x26aa013c0d9000a)) (q (w 0x13a44e340498032 0x24e400d873708ee 0xe6a027c21501ee 0x3fc0d087ef04a2) (w 0xd6c4ba82b900b2 0x222c34e8273010a 0x11fc0a088cd009e 0x20bc00788cb02be))) (q (q (w 0x235401388c91142 0x126a028c005119e 0x6ac0b58b8b01b6 0x39c03d801311b2) (w 0x201c2a6846700ea 0x15fc417804f02b6 0x3fc008404f95d2 0xd6c4ba82b900b2)) (q (w 0x1a7413980850a9a 0x504466804f1116 0x2284417800f00a2 0x233c46a80271192) (w 0x5aa002c0d9000a 0x3e1128b6d011e 0x2d5444e8a21013d 0x27a008c88f01ae)))) (q (q (q (w 0x11440640278be2 0x35c58c815d013e 0x5d422485b8808b 0x13e06b80a31396) (w 0x3e007845f09f1 0x13c022805180ea 0x2d541a7838b01d6 0x2432022c69b005e)) (q (w 0x23e406b8b55004e 0x1eba013c02f008a 0xc042f8837f0c3a 0x21c73a8a09063a) (w 0x23b41b688eb1182 0x44017802711de 0x236a008c0050282 0xc0409840278046))) (q (q (w 0x2d0c5ba8c850de6 0x28244048b9b044a 0xcc73a82fb02ba 0x2374495804f010e) (w 0x50401188e111be 0x4405b8267004e 0x46002802f06be 0x1bfc01181cf0171)) (q (w 0xc6a008c0050022 0xce00880050452 0x1b3c32a82850921 0x116c53c85f1172e) (w 0xc4c09840458046 0x8c0a088dd008a 0x9c00882290d3a 0x46002802f0066))))))) (q (q (q (q (q (q (w 0xcc00880230171 0x27dc18f4011800a 0x460028011004f 0x32143d98a110c85) (w 0xa1c06983090d8a 0x99c4be82af0f82 0x3aac5a18c848067 0x11613385f10582)) (q (w 0x12c02686611725 0xd3c1938b75043a 0x11446c86b10de6 0x26fc250817902f6) (w 0x23441af82671412 0xbc0a088cd0afe 0x13600888cf000a 0x110c36782fb0139))) (q (q (w 0x18c401489ab0a0e 0x17c45c5847f17b2 0xc4c18d88d91192 0x222c34e834b0452) (w 0x23444fb88cb009a 0x23342bf8005005e 0xbe00888cf0282 0x134445869d0071)) (q (w 0x1400889f7005e 0x54c06c8005004e 0x1b40008888800b 0x1f410f80b48023) (w 0xbe04a8d92804f 0x1f0416385f10549 0x8cc3a9876b1756 0x57c1e684bb018e)))) (q (q (q (w 0x58c38b404d860a 0x914116404f8eb2 0x18bc09a835d0122 0x1860e98b9a80b3) (w 0x2b1c0d381ad0af5 0x2e0a039c6f10682 0x1ae4023407b8a0e 0x91c59281431562)) (q (w 0xeea023c0b5015e 0x227203ec553024e 0x83c679408186b6 0x21e0af826718fe) (w 0x256034806f0fdd 0x34dc0d18037097d 0x13344fb847b0d36 0x25e28b800c806f))) (q (q (w 0x272c46082fd010d 0xbd4002408782be 0x276270856c8133 0x3aaa04cc0d90131) (w 0x26204fc1c903fa 0xc3405940998ab2 0x116400640a388c6 0x28e12184630146)) (q (w 0x874025810903b5 0x1a8c0a989228157 0xd6c08485590d62 0x2ce061891a815b) (w 0x4fc05a812505e5 0x205422f807f004e 0x106445c893319be 0x1e943cb40b58016))))) (q (q (q (q (w 0x2e60af850309fa 0xbec05c8a0d0169 0x244c13384fb0db6 0x2e61b0892a816b) (w 0x2ca43d28e7706a9 0x2e9c30d80b9087e 0x2d419983370ab2 0x57c06189130d62)) (q (w 0x2b44b9850309fa 0x235a056c0d90166 0x30c06c80ad006e 0x1a60348184815b) (w 0x4a424c89f91171 0x11ec2668c3316be 0x141446b84fb0016 0xbd2059c0ad123e))) (q (q (w 0x235c05980b58ab2 0x2b6056891f0a0a 0xcd411c80251cb5 0xdc463f8a0713a6) (w 0x9613383051446 0x32056c0c30159 0x65447a40b38aa2 0x1912056c0ad0186)) (q (w 0x4ac0f340b9846a 0x2ea426780270122 0x112440a8cdf044a 0x22c2068c00b087a) (w 0x37e06180ad16aa 0x1a8403c806f06e5 0xc8c2df40e78016 0x235c2668cfc81f3)))) (q (q (q (w 0x23d406f891f0a0a 0x134a084c4fb0186 0xe2c5d6816b00ae 0x235c0848559069e) (w 0x23d406f891f0a0a 0x15e06180ad1162 0x73a01cc00b0071 0x2b445880df8dfe)) (q (w 0x2de202bc0c300ae 0x5645d6807900de 0x32ca037c2250126 0x4ac07c81e7068a) (w 0x337c00781010246 0x3442b6815d102a 0x2c48d8057141a 0x1d40ec400f91ea))) (q (q (w 0x2054049806f068a 0x3442ab856d02ba 0x30e447a891b00ae 0x18a007c00b001e) (w 0x18e11486a30156 0x112440a82251751 0x235c1c58b8d087a 0x142037c91b016a)) (q (w 0x20541a7838b01d6 0x3c48f806f02ba 0x3640a9869b11ea 0x14ac28c800c801f) (w 0x2c1a8803080a3 0xdc657891e8063 0x246c02b8be11202 0x257a01bc00f1162)))))) (q (q (q (q (q (w 0x15a42b6843f09ce 0x12a406b815f0b62 0x235c02b89131236 0x23d400788b1006e) (w 0x22c406f800f81b2 0x1be00581e6806f 0x2892049c00b0689 0x2c16840ab8016)) (q (w 0x2d60058ab0815b 0x1f2a068c00b07d9 0x2c18b40df8016 0x406005837481f3) (w 0x1b42084c00b0735 0x2c573410b8016 0x4760058b448223 0x75a094c00b0dd1))) (q (q (w 0x2c256412b8016 0x31600580c4825b 0x2cd2097c00b026d 0x2c18f41318016) (w 0x4de00582b6826b 0x1f2023c00b008d 0xbc4006400b8016 0x4fe0b7800e80fb)) (q (w 0x15c09f8253123d 0xb446b80d7006e 0x24c1be400f801e 0x34201bc9b5043a) (w 0x30c00740579a76 0x24e092806e801f 0x29a2068c0291355 0x129a092c0f704ce)))) (q (q (q (w 0x5c48f413f8cc6 0x45200bc00f1162 0x14dc2b083e31946 0x17ac28384ff01ee) (w 0x1b2418087b28287 0x12d42b286550c82 0x13fc2f880f7022a 0x50e23081430a0e)) (q (w 0x50c0668bf30b1d 0x50e2bf85f10bd6 0x23d40a5c6ff0029 0x2f84480814302a3) (w 0x5c458891b1226 0x50e00788e70536 0x78c1158991034d 0xd3c37f854d1a2a))) (q (q (w 0x50c46b850d11ea 0x5c2d088b109f6 0x50e00788e70536 0x17c448981250d9d) (w 0x240400788e708c2 0xa6c48d801717c2 0x2c440a40178286 0x17bc20a86410892)) (q (w 0x23d430d822b0442 0x251c5f088bd184a 0x1ac401a81671726 0x2844ae8ae30e7a) (w 0xd2c48d88e7123e 0x26aa01ac69d1162 0x17c44bc823b0226 0x240424389130a6e))))) (q (q (q (q (w 0x13fc48d88e717c2 0x226c27d80350a0e 0x3c14d85a1002e 0x39c1c180a88163) (w 0x34e440a41138452 0x246c45880b10226 0x2c600b889b09f6 0x50e08a80cd09dd)) (q (w 0x2c645880b102a1 0x235c282803911e9 0x22c427d80350162 0x1a74007829b0b42) (w 0x2fba01cc0171136 0x22c448f80350b6a 0x25e402483e6806b 0x244c08a815d102a))) (q (q (w 0x14dc29a85330b42 0x12648d800f11ce 0x114c03880790259 0x15b40ae881507ce) (w 0x1241fc84431172 0x12648d85330b42 0x121c489823b12f1 0x3c47385370a6a)) (q (w 0x1e402340b19236 0xf9c22980a700e2 0x1ec0ae8815008f 0x12405883f91172) (w 0x14cc2d084870696 0x246c5f0890107a2 0x11e1a580468093 0x67c0238e511029)))) (q (q (q (w 0x246c29985a10092 0x3b425883f0808f 0x11c024c5330afe 0xd401c88b10696) (w 0xa6c2d080171136 0x3c4738be11202 0x67c1c18ad8806b 0x337c08982250402)) (q (w 0x246c1a584dd102a 0x226c01c80351162 0x5e4588151002e 0x235c237803919a5) (w 0x5e00788e7002e 0x81422f839918a5 0x1c6440a83b71172 0xc141af891b09f6))) (q (q (w 0x17c436783d1123e 0x235c0658be11202 0x247c1828e7d022a 0x5c0af891b029e) (w 0x3c473889b01ee 0x10142008be6806b 0x11e346850e8073 0x2c607b80a10072)) (q (w 0x57c6798ca3130d 0x2f8448080b119ca 0x242c4fa89130bd6 0x57c44d80f7006a) (w 0x3c473891b002e 0x226c01a890b004a 0x5c0af891b1226 0x3345458958804b)))))))) (q (q (q (q (q (q (q (w 0x239c489811501a6 0x1e445f08901001e 0x14cc29a8d730c36 0x2f8448f86b11202) (w 0x3c473891b02be 0x15a44fa8046806b 0x244c01a8e0902be 0x121c00788e702be)) (q (w 0x11e1ad8048806b 0x1fbc09d80711889 0x22e44eb807f029a 0x10f440a80a71246) (w 0x137c48d856b1a72 0x121c48984fb0a1e 0x11fc076891f0d62 0x239c48d815f0b42))) (q (q (w 0x1260af8569001e 0x110c0dd81d50c81 0x11c02483f90be6 0x1ac4541803506b6) (w 0x3c473891f0e7a 0x240448d84870d3a 0xd62d08be10b06 0xd6c37286a91925)) (q (w 0x50c2f8869d0a66 0x57c00788e71226 0x11c75384ba808f 0x1af46f1870f02f6) (w 0x244c5f08901006a 0x239c2ae835f1236 0x28201ac15f001e 0xa6c01a88d71cfa)))) (q (q (q (w 0x5c00788e7004a 0xf440d38148804b 0x11e01288f5006b 0x3b407b8a3102a9) (w 0x1fe69980a08093 0x2ec6b981fb0155 0x2bc45c822b0122 0x213403880790e02)) (q (w 0x3ac40a81a707ce 0x45434e835b02b6 0x13ec06b807f1136 0x239c0508a350a9a) (w 0x1c60a988f5001e 0x6404d8ea711f5 0x1540dc87ef1752 0x248c33a8b2f1372))) (q (q (w 0x1a7402481231226 0x3dc44d835b02b2 0x9c088405581da 0x15400883db102a) (w 0x226c0918127034e 0x1c407680f70092 0x9447a891b0a9a 0x5c51a85010a12)) (q (w 0x239c02388d70142 0x368a007c0d9001e 0x4744b0401182ba 0x962838138802f) (w 0x2d2023c0650e39 0xde4da80370096 0x246a024c21d00dd 0x14b4094405581b2))))) (q (q (q (q (w 0x3e061800e80cb 0x15a2037c4530019 0x62c2d44071870e 0x80203cc9cf02d6) (w 0x1e411280e7012a 0x1b40b5407f939e 0x4140b5406d8002 0x5ac08280688123)) (q (w 0x158419f8a8a80d3 0x3fc0b540958a0e 0x26e05481050152 0x203c03fc22900fd) (w 0x12ac48640a79152 0x23a466788a28153 0x1d9413d87a08157 0x2be13382811b52))) (q (q (w 0x2a32058c1a10571 0x12205ac3091496 0xae41bc82790096 0xa22024c2290692) (w 0x26446f404b8946 0x39e04c888c8177 0x1622075c09911d1 0x21fc14040ff851e)) (q (w 0x26445141059d56 0x44e04c88da8223 0x399208ec54d08a1 0x3fc04f412384ce) (w 0x1f04755828109fe 0x264470409f84d2 0x49e0c7889c81ff 0x3dc4be83971181)))) (q (q (q (w 0xd1c025412984ce 0x7c44be412d8612 0x14a404b413b9182 0x281c15288c0812f) (w 0x52659486468287 0xfe08a803f0235 0x2d5a05cc4490171 0x54c05d414d8a5a)) (q (w 0x38620a7c00f0177 0xa0a8c11b1396 0x24cc08a811b007e 0x1da438f872d17da) (w 0x26446e400382be 0x28e03a80a282ab 0x23920abc0d90869 0x54c05441598132))) (q (q (w 0x58e007814f0952 0x3a037c45f00dd 0x277400641678132 0x140b380aa82d3) (w 0x1c00240ab801e 0x48a055c00f0156 0x99c63f830305fa 0x7ac19a812282db)) (q (w 0x5b41b8836b140e 0x99c63f815f010e 0x48e06088e0810f 0x824226810b02a9) (w 0x3474358815f0006 0x14b4043815f0056 0x2a72001c00f000e 0x194037810b848a)))))) (q (q (q (q (q (w 0x32c032c07507a2 0x1a246e388090006 0x239400780070d62 0x1c344852d002e) (w 0x3c0918087024e 0x58c0078167000a 0x37742c840038156 0x1f3414287990c42)) (q (w 0x3c402340178afe 0x11e08a811b007e 0x131400384d500e5 0xc0078099000a) (w 0x1ce11480788007 0x2f9c3ff8bf31ca1 0x1840e481430be6 0x2ca41f180cd0676))) (q (q (w 0xa7c71c85ed08fe 0x1e143b78ca30d1a 0x97438e875108ae 0x3342f5826701ee) (w 0x3ac48b812901fa 0xe404e4061801e 0x205c58c84491ca2 0x50403f847f1206)) (q (w 0x8a401b86fd17ea 0x245c4598061113a 0x58c07580050142 0x5aa01cc003001e) (w 0x205c00c840b011a 0x39fc3c7871d045e 0x273c0408bed0ed2 0xac48b8005113a)))) (q (q (q (w 0x3c4076803f1a3a 0x3c075815f022a 0x1e6226817e80c3 0x273c036815f00c2) (w 0x245c0028087113a 0x11c3b44061801e 0x28c4818817089a 0x3474030891d0b9a)) (q (w 0x3ac1e8815f0056 0xae0078005122e 0x1d5c3b48e190191 0x115c38e8d6714da) (w 0x5fc2bf8215002e 0x245c043815f0142 0xf3200bc0cd01a6 0x5a023c3030472))) (q (q (w 0x5e0af804700f2 0x1f840cd862304b5 0x11345ef84570eae 0x1734481857f042a) (w 0x21c0158017123a 0x3ac48b803902be 0x5e00781630006 0x5c015c03511ed)) (q (w 0xe0078003000a 0x2db40b5806b011d 0xe62ab80b2802f 0x4642b08b9f015d) (w 0x844705881101f6 0x3dc06980cd14ea 0x11e133819d1c72 0x3a9c58480111945))))) (q (q (q (q (w 0x10d4053815d0976 0x8a400c80370dfa 0x22a4467889300e6 0x11e02381b3120a) (w 0x89403a806f1ac1 0x53c0a9804680c3 0x1343fa40478006 0x6744e58335019a)) (q (w 0xd7c0d88a23060a 0x203a035c15f018e 0x93405180f50022 0x1341e8803d1212) (w 0xf341af81b1000a 0x3c0af80c7060a 0x53c023815300d6 0x84c05c403d8006))) (q (q (w 0x99c4e58151190a 0x18402f40478276 0xf44023815d1012 0x3c07f8099069e) (w 0x13604c8222808f 0x3b407980ef008e 0x230409d82c70ff6 0x3c08880ff04ce)) (q (w 0x17e0a08154808f 0x1ae007824b0afe 0x194c59489bf0e41 0x1e613387a7162a) (w 0xcc03c804500bd 0x1ac057850709fe 0x334069800f01fe 0x140078047009a)))) (q (q (q (w 0x34144af4033801e 0x394469c815509fe 0x20240a0815d0bba 0x88c37e800500fe) (w 0x4441148063006e 0xc01981bf01ce 0x27a019c00f007a 0x5542bf85f117be)) (q (w 0x3aac06685070282 0x2fb400782c70502 0xf340638087041a 0x57c73e8a230362) (w 0xc019835f060a 0x1c5c3c34033807a 0x17940e8813d0676 0x141c2018938806f))) (q (q (w 0x64c05785370ac2 0x1a3414f8e39006e 0x65c0cc826704ba 0x34f201bc0f714ea) (w 0x12c42d585690416 0x196c3b58d990c3e 0x74146828b0612 0x46c01f875f1d4e)) (q (w 0x7616384bb022a 0x47a01fc5070629 0x11d435584ed067e 0x28540a440458a6a) (w 0x1db411f803f008a 0x1dac3b4871b0e8a 0x37bc7108288808f 0x187c16385650642))))))) (q (q (q (q (q (q (w 0x45c05f8e18809b 0x16ac258865b04ba 0x158c4128def0b5e 0x17e30f83c302ba) (w 0x89403a806102d1 0x186039880107a2 0x221c40189cf00d1 0x1c5c1d4801900c2)) (q (w 0x48402f833f1586 0x1de43d4875d0e86 0x57423f80050f4a 0x17e007861f0786) (w 0x1c5c00c806112ed 0x11419f8a790e82 0x1402f85350d56 0x11c026861f0786))) (q (q (w 0x7423f82c702ba 0x190200cc00f006e 0x187c00c85f70886 0x574163847f008e) (w 0xf40198037003a 0x6600180b50006 0x4641d7865914a9 0x12ec7538ca30b6e)) (q (w 0x12e200ec0cd01a6 0x1163468561012a 0x254c65181e11515 0x1a3406680d30786) (w 0x1b3a026c01d021e 0x187c0238a150612 0x1a340228281009a 0x34c00e815d021e)))) (q (q (q (w 0xcc23f80030032 0xbac2b54019807a 0x295408c401d8a6e 0x328c2db8ea70cb2) (w 0x141c27f803f1516 0x7600e80cd01a6 0x24a00cc01902ad 0xde40d08e79043a)) (q (w 0xbec34e804900e6 0x22541a7822909f6 0x640d88b9f171e 0xdc00780050d7a) (w 0x66001803d0066 0xd7c0d8815f0039 0x8345f682c70502 0x6c41e680c7010e))) (q (q (w 0xd7c182815f1446 0xc01e80330032 0x140a588da8033 0x54c476401d8132) (w 0x4fc23e807c8067 0x148426a842b1aa6 0x3c00e8110806f 0xd4002401d8032)) (q (w 0xce0078033007b 0xbe405b40458032 0x17ec5f340479142 0x494460404d837a) (w 0xf5c082405f825a 0x1e143e1833b0a16 0x17c06b84571946 0x6640cb80af05d2))))) (q (q (q (q (w 0x3dc14f825d14ea 0x4ba02fc2671c72 0x68415980310266 0x24440248083026e) (w 0x12c0bb82fb0076 0x50447585f117b2 0x1fc00083a101ca 0x223c34e822900e6)) (q (w 0x1431b805f114a 0x3c0028035001e 0xd3c36682268003 0x11a018c8a5111e) (w 0x10d40188023023a 0x17c254800f0002 0xa0c17489408003 0x17c44bc8bd9038e))) (q (q (w 0x504475857f15d2 0x3c00280cb006e 0x11400080d702ae 0x600c8003003a) (w 0x13ec547843d0b71 0x22c46880d714a2 0x22ac2ef88e1005a 0x8c0a588d0803b)) (q (w 0x445588ef003a 0x600c8003001e 0x35f200ec03d001d 0x2ba42f88acf00b6) (w 0xd40a088eb0562 0x6c40198023000a 0xc14007863706be 0xb400e82b4805b)))) (q (q (q (w 0x600180190002 0x64000803d0225 0x1bc00b4001801e 0x415f8d188007) (w 0x5e0008102801f 0x12ec3d282ff06a9 0x9bc23b8bf70592 0x46400d88110e6e)) (q (w 0x57c679807700f6 0x6600080f70d1a 0x23cc00ec147006d 0x74476402d8002) (w 0x15c028401d8002 0x423d81c505b2 0x429081c48063 0xee00082488067))) (q (q (w 0x9d201ec00104c5 0x414940458002 0x1260008146808f 0x3a2025c00101c1) (w 0x40be40518002 0x16e000829880af 0xafa02fc00104e5 0x416240618002)) (q (w 0x1a600080ac80c7 0xb7a035c00105b1 0x418840738002 0x1e600080de80ef) (w 0x1cda03ec0010fad 0x407c407f8002 0x20e00083308103 0x402043c0010545)))))) (q (q (q (q (q (w 0x4084408b8002 0x23e00081f8811b 0xe12049c00101b9 0x400940958002) (w 0x27600080e28027 0x8da04fc001089d 0x406d40a78002 0x21600080848157)) (q (w 0x2a056c0010269 0x2740b540018002 0xf603e803c8017 0x23d203ec00511ad) (w 0x8449c409d8226 0x2be0ad8c6c8043 0x43453b81650921 0x17ac05789950042))) (q (q (w 0xcd419b846f0142 0x262c0b5402182b6 0xc2050c083099a 0x282018c083099a) (w 0x53469b804b0072 0x144055803a8073 0x2834001403b80b6 0x12401e400380d6)) (q (w 0x24c005403d80b6 0x12e0a988928017 0x1b74083800b0089 0x6844ce40458982) (w 0x1c4594051810a 0x49c44d40839162 0x2861b4891a8127 0x50448083391205)))) (q (q (q (w 0x273c0488050815f 0x21402f803b0102 0x1c6c3a580568077 0x6401a88ea80a3) (w 0x121c05780d911fe 0x22440aa80050132 0x2ada01ac1411202 0x154c045405791a6)) (q (w 0x1dc0988097001a 0x19203bcaaf0dde 0x5646e388090092 0x1314358805b00ee) (w 0x135404a40398072 0x3ac01c854d0a3e 0x1e340da40398282 0x9bc23b88170cbe))) (q (q (w 0xf44038807f0146 0x33cc48e815f090e 0x1c607b815f0036 0x2f9c58a83fb1355) (w 0x1c45e28a1700a2 0x2f7c05e801b066a 0x15fc0af868d089a 0x17ac0608007090e)) (q (w 0x24c003802b01ee 0x1401a80390952 0x239c039891e800f 0x914046402b800e) (w 0x10f40018039804e 0x34e42b58003902a 0x1ac03680791236 0x3944001856c80e3))))) (q (q (q (q (w 0x16c4038895f09fa 0x1b403c891b1226 0x57c03e88e700d6 0x1e42d083ad013a) (w 0x1c473891f0056 0x30e45b985a28007 0xc20c861d087e 0x16841d6809d00c6)) (q (w 0x18447380791236 0x2b8a001c007123e 0x259a015c4a900ee 0x19400788150bde) (w 0x12a457186b10092 0xc48f802b0142 0x115447a400f800e 0x12a4571802b001e))) (q (q (w 0x504003891f0006 0x1d8441b88088007 0x3fc0ac80410146 0x26aa003c03107a2) (w 0x1ec3188dcd003e 0x121c00385f11716 0x2f7c10a844d01fe 0xe42003c57f02be)) (q (w 0x3e0af85050112 0xff4007800700f9 0x3fc073800302be 0x25e40ac4007806a) (w 0x10ac23e838d1696 0x14840248033093e 0xd4001800509aa 0x239a003c0070226)))) (q (q (q (w 0x1c02a400f8062 0xae01c8ba8803f 0x205466f806f00d6 0x18dc3878a4d028a) (w 0xd7c2ae8505003e 0x3c03e88e70d7a 0x3e2d08003000e 0xb940ee80690089)) (q (w 0x25fc062800d0156 0x1514029805d013e 0x239c007809d09a2 0x10c4d14007800e) (w 0xaa2007c4ff007e 0x1774007856919d2 0x15fc1fe844d17be 0x1442218b14801f))) (q (q (w 0x3a00fc0291356 0xfc118400f82c2 0x3c033872f0e52 0x1fc137847717ee) (w 0x33cc22681190036 0x8c2bf815f17be 0xe52007c5eb01ee 0x6c4ca80510f32)) (q (w 0xff40b9844d0232 0x28c4058189106e 0xdc01688ef07a2 0x3c011804901ee) (w 0x1aac5e98e28805b 0xc1c5158b150d9e 0xc62f88bab00a2 0xa4018803711dd))))))))) (q (q (q (q (q (w 0x2e2c5ec8ae91412 0x1242bf802d0be2 0x15a007c00f0046 0x1e943af87e90336) (w 0x20042ee8ce707c6 0x57c44a88990146 0x1ec31880d08053 0xa42f88b8b17b2)) (q (w 0x8542bf8bdf0046 0xf4444a815f089a 0x2d2c0064029801e 0x226426a842b0e6a) (w 0x36290804900b6 0x345c5838d1d2d 0x223c2bf80490a42 0x8c03e800f0052))) (q (q (w 0x3600380350006 0x292007c57f03ed 0x268a011c04901b2 0xcdc0af83070bba) (w 0x9441b89a28053 0x16044fa83370052 0x42c046402581ee 0x205466f806f004e)) (q (w 0x339c1fe83d1004a 0xd401188f502be 0x3444d89130006 0x4e470f4023800e) (w 0x339c2c08029001e 0x38f406780d507fa 0x141450f853702be 0x1bc015400f88de)))) (q (q (q (w 0x205466f80010026 0x287c0658533001e 0x11bc48985051c7a 0x226c003802300fa) (w 0x600680350006 0xaa001c0210f1d 0x205466f84670026 0x36448d80030a9a)) (q (w 0x8c03e800111ea 0x1c006889b1226 0x17c1ac80b08003 0x2001c69d010a) (w 0x11a003c0050076 0x26a005c00b00d2 0x1e0008007010a 0x1c00480ab0015))) (q (q (w 0x600080850006 0x232001c8370ec9 0x1d40378059004e 0x2600080ba800f) (w 0x20440278003101d 0xff4335801b0146 0xf440af89090232 0x2a4482801d0032)) (q (w 0x1424380f70132 0x24000804b02a6 0xc000829a8007 0xc01d80048007) (w 0x24017890a8013 0x4001805f010a 0x3445ec40018186 0xe2f8897915d2))))) (q (q (q (w 0x7a004c00102ad 0x2f9c5ec804d0d5a 0x15fc5048ae90006 0x1392001c5f10c62) (w 0x57400884bb1232 0xc45480071006 0x22ac04180f707a2 0x44518887114e)) (q (w 0x50404c800900fa 0x151c3e24003815a 0x12433d8177010e 0x29c02d803d002e) (w 0x405688b0800f 0x22a2001c0030017 0x127c0a9838d17ce 0x445380490a42))) (q (q (w 0x20c2f8814109aa 0x445288a3114e 0x264004800300fa 0x1c475400d8282) (w 0x264667812b011e 0x240068141014e 0x1f2003c07d0006 0xc47a86ff002a)) (q (w 0xec00380011162 0x14005400180fa 0x618001090e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h12 h14 h20 h28 h33 h44 h58 h59 h63 h64 h78 h79 h80 h100 h116 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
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
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3902,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z2776⟩,⟨⟨(R u78 Z290 78),Z4046,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1293,(R u121 Z2102 121),(R u121 Z2974 121)⟩,⟨⟨(R u79 Z551 79),Z4145,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1507,Z2335,Z3301⟩,⟨Z920,(R Z1657 u80 80),(R Z2511 u33 33),Z3603⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3985,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1159 85),(R u37 Z1969 37),(R Z2827 u63 63)⟩,⟨⟨(R Z374 u136 136),Z4068,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1341,Z2166,(R u121 Z3040 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1539,(R u78 Z2368 78),Z3327⟩,⟨Z967,(R u100 Z1753 100),Z2594,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1205 u20 20),Z2020,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z434 65),Z4094,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1393,Z2218,Z3167⟩,⟨(R (R u78 Z723 78) u80 80),Z1580,(R u79 Z2412 79),Z3445⟩,⟨(R u116 Z1030 116),Z1810,(R u116 (R u100 Z2676 100) 116),Z3746⟩⟩,⟨⟨⟨Z141,(R Z4027 u20 20),Z141,Z141⟩,Z1231,Z2052,(R u121 Z2930 121)⟩,⟨⟨Z495,Z4127,Z495,Z495⟩,(R u21 Z1449 21),(R u37 Z2278 37),(R u127 Z3258 127)⟩,⟨Z797,Z1608,Z2439,Z3517⟩,⟨(R u85 Z1068 85),(R u37 Z1885 37),(R u37 (R u21 Z2716 21) 37),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R u101 Z1934 101),Z2793⟩,⟨⟨Z300,Z4052,Z300,Z300⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2122,(R u121 Z2978 121)⟩,⟨⟨(R u79 Z557 79),Z4150,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1518,Z2346,Z3306⟩,⟨Z925,(R u101 (R u65 Z1703 65) 101),Z2548,Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),(R u37 Z1973 37),(R u127 Z2840 127)⟩,⟨⟨Z392,Z4072,Z392,Z392⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2170,Z3105⟩,⟨(R u78 Z651 78),(R u78 Z1543 78),Z2372,Z3353⟩,⟨Z972,Z1765,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4010,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1217,Z2031,Z2888⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,Z1425,Z2222,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z764 79),(R u79 Z1585 79),(R u127 Z2416 127),Z3475⟩,⟨(R u21 Z1046 21),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z2681 100) 116),Z3753⟩⟩,⟨⟨⟨Z173,(R Z4031 u20 20),Z173,Z173⟩,(R u57 Z1242 57),(R u100 Z2056 100),(R u121 Z2934 121)⟩,⟨⟨Z505,Z4131,Z505,Z505⟩,(R u21 Z1458 21),(R u37 Z2290 37),(R u127 Z3262 127)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨Z1076,(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3913,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),(R u101 Z1939 101),Z2798⟩,⟨⟨(R u79 Z334 79),Z4057,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1322,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨⟨(R u12 Z567 12),Z4155,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1527,Z2356,Z3317⟩,⟨Z930,Z1731,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3997,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1190,(R u101 Z1995 101),Z2851⟩,⟨⟨(R Z403 u80 80),Z4076,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1373,Z2188,(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u78 Z705 78),Z1548,Z2376,Z3372⟩,⟨Z982,(R (R Z1787 u33 33) u36 36),(R (R Z2620 u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4017 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1222,(R u100 Z2043 100),Z2909⟩,⟨⟨Z469,Z4118,Z469,Z469⟩,Z1433,(R u100 Z2254 100),Z3205⟩,⟨(R (R u79 Z771 79) u80 80),(R u79 Z1591 79),(R u79 Z2421 79),Z3495⟩,⟨(R u21 Z1057 21),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z2687 100) 116),Z3757⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4037,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1256,(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨⟨(R u12 Z516 12),Z4136,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u85 Z1478 85),(R u101 Z2307 101),(R u127 Z3293 127)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2473,Z3551⟩,⟨(R u21 Z1081 21),(R u101 Z1896 101),Z2764,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3981 u20 20),Z35,Z35⟩,(R Z1154 u151 151),Z1958,Z2803⟩,⟨⟨(R u79 Z346 79),Z4061,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1337,Z2150,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4159,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,Z1533,(R u78 Z2362 78),Z3322⟩,⟨Z956,(R u100 Z1749 100),(R u116 Z2579 116),Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1197,(R u101 Z2000 101),Z2862⟩,⟨⟨(R u1 Z408 1),Z4086,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1389,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R (R u78 Z718 78) u80 80),(R (R Z1576 u15 15) u63 63),(R (R Z2406 u15 15) u63 63),Z3420⟩,⟨Z1020,(R u100 Z1798 100),Z2632,Z3703⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1226,Z2047,(R u57 Z2926 57)⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,(R Z1444 u76 76),(R u100 Z2263 100),Z3209⟩,⟨(R (R u79 Z775 79) u80 80),(R u127 Z1597 127),(R u127 (R u79 Z2427 79) 127),Z3501⟩,⟨(R u85 Z1062 85),(R u37 Z1875 37),(R u116 (R u100 Z2693 100) 116),Z3810⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4042,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1274 121),(R Z2086 u33 33),(R u121 Z2943 121)⟩,⟨⟨Z528,Z4141,Z528,Z528⟩,Z1496,Z2325,(R u127 Z3297 127)⟩,⟨Z901,(R Z1653 u80 80),(R Z2485 u80 80),Z3560⟩,⟨(R u85 Z1104 85),Z1905,Z2768,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3903,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),(R u37 Z1911 37),Z2777⟩,⟨⟨(R u78 Z291 78),Z4047,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1296,(R u121 Z2106 121),(R u121 Z2975 121)⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,Z1511,Z2340,Z3302⟩,⟨Z922,(R Z1658 u80 80),Z2537,Z3604⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3986,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R Z2830 u63 63)⟩,⟨⟨(R Z375 u136 136),Z4069,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1352,Z2167,(R u121 Z3041 121)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1540 78),Z2369,Z3328⟩,⟨Z969,(R u100 Z1754 100),Z2607,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1213,Z2025,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z437 65),Z4096,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1421,Z2219,Z3168⟩,⟨(R u79 Z761 79),(R u79 Z1582 79),Z2413,Z3446⟩,⟨(R u116 Z1033 116),Z1811,(R u116 Z2677 116),Z3749⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4028 u20 20),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1232,Z2053,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z502 78),Z4128,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u21 Z1452 21),(R u37 Z2281 37),(R u127 Z3259 127)⟩,⟨(R (R Z801 u14 14) u15 15),Z1609,Z2444,Z3519⟩,⟨(R u85 Z1069 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 (R u21 Z2719 21) 37),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3909,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),(R u101 Z1935 101),Z2794⟩,⟨⟨Z306,Z4054,Z306,Z306⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2126,(R u121 Z2979 121)⟩,⟨⟨Z558,Z4151,Z558,Z558⟩,(R Z1521 u14 14),(R Z2351 u14 14),Z3309⟩,⟨Z926,(R u101 (R u65 Z1704 65) 101),Z2551,Z3611⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3992,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1171 85),(R u101 Z1985 101),(R u127 Z2841 127)⟩,⟨⟨Z395,Z4073,Z395,Z395⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2181,(R u57 Z3111 57)⟩,⟨(R u79 Z656 79),Z1544,(R u78 Z2373 78),Z3355⟩,⟨Z979,Z1782,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1218,(R Z2033 u36 36),(R u116 Z2890 116)⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,Z1427,Z2250,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z765 79),(R u127 Z1586 127),(R u79 Z2417 79),Z3488⟩,⟨(R u21 Z1048 21),(R u100 Z1849 100),(R u116 (R u100 Z2683 100) 116),Z3754⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4032 u20 20),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u57 Z1245 57),Z2057,(R u121 Z2935 121)⟩,⟨⟨(R Z509 u76 76),Z4133,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u21 Z1461 21),(R u37 Z2291 37),(R u127 Z3263 127)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u21 Z1077 21),(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),(R u101 Z1940 101),Z2799⟩,⟨⟨(R u79 Z335 79),Z4058,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1331,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u12 Z570 12),Z4156,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u78 Z1529 78),Z2358,Z3318⟩,⟨Z932,Z1732,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3998,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1191,(R u101 Z1996 101),(R u127 Z2852 127)⟩,⟨⟨(R Z404 u80 80),Z4077,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1381,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R u78 Z706 78),Z1553,Z2382,Z3375⟩,⟨Z983,(R (R Z1788 u33 33) u36 36),(R u116 Z2625 116),Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4018 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1223,(R u100 Z2044 100),(R u57 Z2923 57)⟩,⟨⟨(R u12 Z473 12),Z4119,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1435,(R u100 Z2257 100),Z3206⟩,⟨(R (R u79 Z772 79) u80 80),(R u127 Z1592 127),(R u127 (R u79 Z2424 79) 127),Z3496⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z2689 100) 116),Z3765⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4039,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1265 121),(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z520 12),Z4137,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u85 Z1481 85),(R u101 Z2310 101),(R u127 Z3294 127)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1634,Z2482,Z3553⟩,⟨(R u21 Z1083 21),(R u101 Z1898 101),Z2765,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3982 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1156 85),(R u37 Z1959 37),Z2806⟩,⟨⟨(R Z349 u69 69),Z4062,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1338,Z2161,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4162,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,(R u78 Z1536 78),(R u78 Z2365 78),Z3323⟩,⟨(R Z957 u20 20),(R u100 Z1750 100),(R u116 Z2583 116),Z3641⟩⟩,⟨⟨⟨Z87,Z4002,Z87,Z87⟩,Z1198,Z2009,Z2863⟩,⟨⟨(R u1 Z414 1),Z4088,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1390,Z2201,(R u121 Z3150 121)⟩,⟨(R (R u78 Z719 78) u80 80),(R (R Z1577 u15 15) u63 63),(R (R Z2408 u15 15) u63 63),Z3427⟩,⟨(R u116 Z1022 116),(R u100 Z1799 100),Z2639,Z3706⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1227,(R u100 Z2048 100),(R u57 Z2927 57)⟩,⟨⟨(R Z484 u14 14),Z4124,(R Z484 u14 14),(R Z484 u14 14)⟩,(R Z1445 u76 76),(R u100 Z2266 100),Z3210⟩,⟨(R u12 Z794 12),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z2428 79) 127),Z3503⟩,⟨(R u85 Z1064 85),(R u37 Z1876 37),(R u116 Z2695 116),Z3813⟩⟩,⟨⟨⟨Z285,Z4043,Z285,Z285⟩,(R u121 Z1277 121),(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,Z1500,Z2329,(R u127 Z3298 127)⟩,⟨Z903,Z1654,(R Z2486 u80 80),Z3598⟩,⟨(R u85 Z1106 85),(R u37 Z1906 37),Z2770,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3905,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),(R u37 Z1913 37),Z2778⟩,⟨⟨(R u78 Z293 78),Z4048,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1305,(R u121 Z2109 121),(R u121 Z2976 121)⟩,⟨⟨(R u79 Z555 79),Z4148,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1513,Z2341,Z3303⟩,⟨Z923,(R u101 (R u65 Z1692 65) 101),Z2541,Z3608⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3987,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1167 85),(R u37 Z1971 37),(R Z2832 u63 63)⟩,⟨⟨(R Z376 u136 136),Z4070,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1355,Z2168,Z3052⟩,⟨(R u79 (R u78 Z647 78) 79),Z1541,(R u78 Z2370 78),Z3351⟩,⟨Z970,Z1756,Z2610,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4008,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1214,Z2026,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z443 65),Z4098,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1422,Z2220,Z3178⟩,⟨(R u79 Z762 79),(R u127 Z1583 127),(R u127 Z2414 127),Z3447⟩,⟨Z1036,Z1817,(R u116 (R u100 Z2679 100) 116),Z3750⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4029 u20 20),(R u12 Z152 12),(R u12 Z152 12)⟩,Z1235,(R u100 Z2054 100),(R u121 Z2932 121)⟩,⟨⟨(R u78 Z503 78),Z4129,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u21 Z1455 21),(R u37 Z2284 37),(R u127 Z3260 127)⟩,⟨Z830,Z1614,Z2450,Z3521⟩,⟨(R u85 Z1073 85),(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3910,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R u101 Z1936 101),Z2796⟩,⟨⟨(R u79 Z331 79),Z4055,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2135,(R u121 Z2980 121)⟩,⟨⟨(R Z562 u76 76),Z4152,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1524 u14 14),(R Z2353 u14 14),Z3310⟩,⟨Z927,Z1712,Z2560,Z3612⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3995,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1180,(R u101 Z1986 101),(R u127 Z2849 127)⟩,⟨⟨(R Z400 u80 80),Z4074,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2183,(R u57 Z3112 57)⟩,⟨(R u78 Z702 78),(R u78 Z1545 78),(R u78 Z2374 78),Z3357⟩,⟨Z980,Z1784,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1219,(R Z2034 u36 36),(R u116 Z2902 116)⟩,⟨⟨(R u12 Z462 12),Z4116,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1429,(R u100 Z2251 100),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z768 79),(R u127 Z1588 127),(R u127 (R u79 Z2418 79) 127),Z3489⟩,⟨(R u21 Z1050 21),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z2685 100) 116),Z3755⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4034,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u57 Z1248 57),Z2064,(R u121 Z2937 121)⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,(R u21 Z1462 21),(R Z2299 u173 173),(R u127 Z3291 127)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1630 u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u21 Z1078 21),(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3915,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1143 21),(R u101 Z1941 101),Z2801⟩,⟨⟨(R u79 Z343 79),Z4059,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1335,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4157,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,Z1530,(R u78 Z2359 78),Z3319⟩,⟨Z936,(R (R Z1734 u33 33) u36 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3999,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1192,(R u101 Z1997 101),Z2855⟩,⟨⟨(R Z405 u80 80),Z4082,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1384,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R u78 Z714 78),Z1554,Z2383,Z3412⟩,⟨Z985,(R u100 Z1796 100),(R u116 Z2626 116),Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4019 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,Z2045,(R u57 Z2924 57)⟩,⟨⟨(R u12 Z474 12),Z4120,(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1441 u76 76),(R u100 Z2260 100),Z3207⟩,⟨(R (R u79 Z773 79) u80 80),(R u127 (R u79 Z1595 79) 127),(R u127 Z2425 127),Z3498⟩,⟨(R u85 Z1060 85),(R u100 Z1866 100),(R u116 (R u100 Z2690 100) 116),Z3773⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4040,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z521 12),Z4138,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u85 Z1482 85),(R u101 Z2311 101),(R u127 Z3295 127)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1647,(R Z2483 u80 80),Z3557⟩,⟨(R u21 Z1085 21),(R u101 Z1901 101),Z2766,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1157 85),(R u37 Z1960 37),Z2812⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,Z1339,Z2164,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,Z1537,Z2366,Z3325⟩,⟨(R Z959 u20 20),(R u100 Z1751 100),Z2586,Z3644⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,Z1202,Z2011,Z2869⟩,⟨⟨(R u1 Z415 1),Z4090,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1391,Z2204,Z3158⟩,⟨(R (R u78 Z720 78) u80 80),(R (R Z1578 u15 15) u63 63),Z2409,Z3428⟩,⟨(R u116 Z1024 116),(R u100 Z1800 100),Z2646,Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4025 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1228,(R u100 Z2049 100),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z491 78),Z4125,(R u78 Z491 78),(R u78 Z491 78)⟩,(R Z1446 u76 76),(R Z2272 u76 76),(R u127 Z3245 127)⟩,⟨(R u12 Z795 12),(R u127 (R u79 Z1599 79) 127),Z2435,Z3505⟩,⟨(R u85 Z1065 85),(R u37 Z1879 37),Z2700,Z3816⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4044,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u121 Z1280 121),(R u121 Z2096 121),(R u121 Z2945 121)⟩,⟨⟨(R Z538 u15 15),Z4143,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1501,Z2330,(R u127 Z3299 127)⟩,⟨(R Z904 u20 20),(R Z1655 u80 80),(R Z2487 u80 80),Z3599⟩,⟨(R u85 Z1107 85),(R u37 Z1907 37),Z2771,(R Z3900 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3907,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1128,(R u101 Z1933 101),Z2790⟩,⟨⟨(R Z296 u69 69),Z4050,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2117,(R u121 Z2977 121)⟩,⟨⟨(R u79 Z556 79),Z4149,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1515,Z2343,Z3304⟩,⟨Z924,(R u101 (R u65 Z1698 65) 101),Z2547,Z3609⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3988,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),(R u37 Z1972 37),(R u127 Z2837 127)⟩,⟨⟨Z382,Z4071,Z382,Z382⟩,Z1358,Z2169,Z3101⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1542 78),(R u78 Z2371 78),Z3352⟩,⟨Z971,Z1757,Z2613,Z3663⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4009,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1216,Z2027,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1424,Z2221,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z763 79),Z1584,(R u79 Z2415 79),Z3449⟩,⟨(R u21 Z1044 21),(R u100 Z1846 100),(R u116 Z2680 116),Z3752⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4030 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u57 Z1239 57),(R u100 Z2055 100),(R u121 Z2933 121)⟩,⟨⟨(R u78 Z504 78),Z4130,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u21 Z1456 21),(R u37 Z2287 37),(R u127 Z3261 127)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1620,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3911,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),(R u101 Z1937 101),Z2797⟩,⟨⟨Z333,Z4056,Z333,Z333⟩,Z1317,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨⟨(R u12 Z566 12),Z4154,(R u12 Z566 12),(R u12 Z566 12)⟩,(R Z1525 u14 14),(R Z2354 u14 14),Z3316⟩,⟨Z929,Z1729,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3996,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R u101 Z1987 101),(R u127 Z2850 127)⟩,⟨⟨(R Z401 u80 80),Z4075,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2185,(R Z3129 u63 63)⟩,⟨(R u78 Z704 78),(R u78 Z1546 78),(R u78 Z2375 78),Z3359⟩,⟨Z981,Z1785,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1220,(R u100 Z2042 100),(R u116 Z2903 116)⟩,⟨⟨(R u12 Z463 12),Z4117,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1431,Z2252,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z769 79),(R u127 (R u79 Z1589 79) 127),(R u127 Z2420 127),Z3491⟩,⟨(R u21 Z1052 21),(R u116 (R u100 Z1854 100) 116),(R u116 Z2686 116),Z3756⟩⟩,⟨⟨⟨Z179,Z4035,Z179,Z179⟩,(R u57 Z1251 57),(R u57 Z2067 57),(R u121 Z2938 121)⟩,⟨⟨(R u12 Z515 12),Z4135,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u85 Z1475 85),(R u101 Z2304 101),(R u127 Z3292 127)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2472,Z3546⟩,⟨(R u21 Z1080 21),(R u101 Z1895 101),Z2753,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),Z1957,Z2802⟩,⟨⟨(R u79 Z344 79),Z4060,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1336,Z2148,(R u121 Z3029 121)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4158,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,(R u78 Z1532 78),Z2361,Z3321⟩,⟨Z954,(R (R Z1735 u33 33) u36 36),Z2574,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1196,(R u101 Z1998 101),Z2859⟩,⟨⟨Z406,Z4084,Z406,Z406⟩,Z1388,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u78 Z717 78),Z1558,Z2387,Z3417⟩,⟨(R u116 Z1019 116),(R u100 Z1797 100),(R u116 Z2627 116),Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4021 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1225,Z2046,(R u57 Z2925 57)⟩,⟨⟨(R u12 Z475 12),Z4121,(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1443 u76 76),Z2261,Z3208⟩,⟨(R (R u79 Z774 79) u80 80),(R u79 Z1596 79),(R u79 Z2426 79),Z3500⟩,⟨(R u85 Z1061 85),(R u37 Z1873 37),(R u116 (R u100 Z2692 100) 116),Z3774⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4041,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z522 12),Z4139,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1487 85),(R u101 Z2317 101),(R u127 Z3296 127)⟩,⟨Z883,Z1650,(R Z2484 u80 80),Z3559⟩,⟨(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),Z2767,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1158 85),(R u37 Z1961 37),Z2813⟩,⟨⟨Z372,Z4066,Z372,Z372⟩,Z1340,Z2165,(R u121 Z3039 121)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4165,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R u78 Z1538 78),Z2367,Z3326⟩,⟨(R Z960 u20 20),(R u100 Z1752 100),Z2592,Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1203 u20 20),Z2019,Z2875⟩,⟨⟨(R Z429 u137 137),Z4093,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1392,Z2217,Z3166⟩,⟨(R (R u78 Z721 78) u80 80),(R (R Z1579 u15 15) u63 63),(R u127 Z2411 127),Z3430⟩,⟨(R u116 Z1028 116),Z1809,(R u116 Z2674 116),Z3745⟩⟩,⟨⟨⟨Z139,(R Z4026 u20 20),Z139,Z139⟩,Z1230,(R u100 Z2050 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u78 Z492 78),Z4126,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1447,Z2276,(R u127 Z3247 127)⟩,⟨(R u12 Z796 12),Z1606,Z2437,Z3506⟩,⟨(R u85 Z1066 85),(R u37 Z1880 37),(R u37 (R u21 Z2710 21) 37),Z3817⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4045,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1288,(R u121 Z2100 121),(R u121 Z2973 121)⟩,⟨⟨(R u79 Z550 79),Z4144,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1504,Z2332,(R u127 Z3300 127)⟩,⟨(R Z906 u20 20),(R Z1656 u80 80),(R u57 Z2490 57),Z3602⟩,⟨(R u85 Z1108 85),(R u37 Z1908 37),Z2773,Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
