import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2742139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275165736) (lf 57349) (lf 57349)) (lf 8560118009301034123400) (lf 647245) (lf 140203907735783)) (node (node (lf 42333143965709) (lf 126459138850916) (lf 42333143965709) (lf 42333143965709)) (lf 11216124826914795126824) (lf 123709085556881) (lf 16712122600)) (node (lf 100065692762246) (lf 9076653869361651826838) (lf 69825498701903) (lf 3227943)) (node (lf 55528894341157) (lf 12819341473) (lf 9076870067985174806694) (lf 100065222246416))) (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 1053962173398220994) (lf 62129856946225)) (node (node (lf 2951695242168969052168) (lf 17046683755) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 1466419) (lf 1728709) (lf 16846119099)) (node (lf 119859250954395) (lf 8254890043) (lf 140202699579599) (lf 3178813)) (node (lf 8412490009117514285188) (lf 581699) (lf 136905372803241) (lf 100066027552796))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 6376005711) (lf 1085498367919390896)) (node (lf 7748434236364146507923) (lf 33538661720085) (lf 9076798001593970114710) (lf 69827176546398)) (node (lf 6375858203) (lf 11658617006051033448476) (lf 15504023779) (lf 3162443)) (node (lf 96218610196615) (lf 15369609413) (lf 62129722662957) (lf 12214255651))) (node (node (node (lf 13355901063) (lf 125358687682646) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 1712209) (lf 2056371)) (node (lf 810733704834072708) (lf 34638307581975) (lf 1843405) (lf 3260675)) (node (lf 123156108116112) (lf 69823216705591) (lf 61029808365607) (lf 3195245)) (node (lf 26391030841380) (lf 127008023044231) (lf 139104127590573) (lf 1335403)))) (node (node (node (node (lf 155655) (lf 139649252048936) (lf 155655) (lf 155655)) (lf 385059) (lf 876623) (lf 140203907735727)) (node (node (lf 95118293082253) (lf 138553766936676) (lf 95118293082253) (lf 95118293082253)) (lf 11879702673) (lf 132506252353681) (lf 16712007864)) (node (lf 2214764553) (lf 136901614297269) (lf 6376087639) (lf 3162411)) (node (lf 88255274414894044026257412) (lf 12685090993) (lf 136905372803303) (lf 123154966773776))) (node (node (node (lf 2483101701) (lf 117659958689846) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 486432745389064204) (lf 62129789829168)) (node (node (lf 7674638256168252833928) (lf 139654620758136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 14094467220) (lf 8389607532)) (node (lf 33537319477269) (lf 16845873339) (lf 6510329936) (lf 3309885)) (node (lf 30239724216359) (lf 1630403) (lf 1925227) (lf 123155772080156))) (node (node (node (lf 2617319431) (lf 15436636262) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 5302181903) (lf 1007699)) (node (lf 29139004465171) (lf 32988905898004) (lf 549490837693284378) (lf 140204578824383)) (node (lf 270365) (lf 16980091067) (lf 59380406698052) (lf 3342667)) (node (lf 127004935774343) (lf 56630687883271) (lf 68726792429613) (lf 1335363))) (node (node (node (lf 2751537159) (lf 131955757547606) (lf 2751537159) (lf 2751537159)) (lf 11745419407) (lf 62127843418129) (lf 1126035161941164210)) (node (lf 5838659603) (lf 34088551759894) (lf 16980385949) (lf 3178761)) (node (lf 417827) (lf 8523341879) (lf 60480052543526) (lf 3244399)) (node (lf 97318121824421) (lf 15638077639) (lf 1957999) (lf 16912449571)))) (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 1679555) (lf 140203773255855)) (node (node (lf 113811198697607) (lf 131956831289446) (lf 113811198697607) (lf 113811198697607)) (lf 11879686289) (lf 5839151123) (lf 8389615675)) (node (lf 1476558856) (lf 12416622761) (lf 8523604055) (lf 3309867)) (node (lf 99517145063557) (lf 855787295642878112) (lf 136904835915945) (lf 15771762704))) (node (node (node (lf 4630814725) (lf 12214689846) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 1679557) (lf 132507192107217)) (node (lf 3025491222364862709779) (lf 12282405043) (lf 51682885648406) (lf 8389492796)) (node (lf 10805813397) (lf 1548349) (lf 6510215200) (lf 3227973)) (node (lf 56627600613383) (lf 1459208065340948484) (lf 1007723) (lf 15771861020))) (node (node (node (lf 4765048839) (lf 1925315) (lf 4765048839) (lf 4765048839)) (lf 3288719375) (lf 14027448519) (lf 679987)) (node (lf 10182836931262867980292) (lf 103915996881045) (lf 1794203) (lf 1148555359906676926)) (node (lf 6509830161) (lf 16980091061) (lf 128108474425509) (lf 3293521)) (node (lf 6715398561535624495238) (lf 14430101703) (lf 110016824868412175078228012) (lf 15033172003))) (node (node (node (lf 9740061023700435124228) (lf 125359358771296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8781505959783715618958) (lf 15101206735) (lf 16712130743)) (node (lf 3691175943) (lf 105015642841239) (lf 1135030266031079580) (lf 3227925)) (node (lf 1466531) (lf 12819292335) (lf 131407277777063) (lf 3252619)) (node (lf 97318121808009) (lf 14027366537) (lf 69826572574799) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 12080472116) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 1794255) (lf 9372026984762365821102)) (node (node (lf 26940249612297) (lf 16108052592) (lf 26940249612297) (lf 26940249612297)) (lf 16174686377) (lf 1728659) (lf 16980599003)) (node (lf 6107144219) (lf 1116994424628740264) (lf 123710025162959) (lf 3309873)) (node (lf 125906229502117) (lf 104465954111648) (lf 132506789388457) (lf 10469269532))) (node (node (node (lf 11074117765) (lf 139650191573046) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 1679501) (lf 132506789224625)) (node (lf 14161191059) (lf 12282388627) (lf 999917328870719638) (lf 2089087)) (node (lf 4228128791) (lf 33538661785629) (lf 123709957996704) (lf 3211591)) (node (lf 88859811120685952419553314) (lf 13758931077) (lf 2056427) (lf 11274616867))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 16040714439) (lf 2023635)) (node (lf 99516339626117) (lf 846776247694688404) (lf 1843419) (lf 3187075)) (node (lf 6509830161) (lf 103915996946589) (lf 1044961022799544484) (lf 3342675)) (node (lf 26940786663461) (lf 14430036103) (lf 139104396091597) (lf 15435874339))) (node (node (node (lf 11342520453) (lf 131956428636256) (lf 11342520453) (lf 11342520453)) (lf 62125695688721) (lf 123709085573265) (lf 16577781975)) (node (lf 5838921751) (lf 7010591510958326464662) (lf 6510338139) (lf 3178789)) (node (lf 55528357437477) (lf 140200551833775) (lf 9076870068535266394278) (lf 9663963152)) (node (lf 6789194545579406164104) (lf 1044949476048404616) (lf 69826438291503) (lf 117659019165736))))) (node (node (node (node (node (lf 155653) (lf 15771959336) (lf 155653) (lf 155653)) (lf 8560118009301034107016) (lf 745549) (lf 132507192058063)) (node (node (lf 9887797121270329483268) (lf 15301697636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11216124826914795126800) (lf 16175079633) (lf 136905708339384)) (node (lf 117657878806662) (lf 9076653868811560468630) (lf 6510338127) (lf 3260711)) (node (lf 55528894275589) (lf 12819308721) (lf 132506789404901) (lf 9664225296))) (node (node (node (lf 873787397950718084) (lf 139650057355316) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 5436448837) (lf 62129856716849)) (node (node (lf 6493974569610265067656) (lf 17047576702) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691421747) (lf 1728661) (lf 9372081034554964132026)) (node (lf 119859250946194) (lf 4228341811) (lf 1008928926708973774) (lf 3195197)) (node (lf 8412526037914533249156) (lf 680003) (lf 16175145129) (lf 10469531676))) (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 7449747535) (lf 1085498367650955440)) (node (lf 1220629) (lf 32988906012708) (lf 1794139) (lf 69827176546366)) (node (lf 6375858199) (lf 11658900734477227884572) (lf 8634112179769926238370) (lf 3195211)) (node (lf 127005338443943) (lf 15369543813) (lf 68727060930637) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 62128917192783) (lf 1859795)) (node (lf 1237015) (lf 34088551858214) (lf 2072801) (lf 3293443)) (node (lf 1335331) (lf 8523341883) (lf 56631493189671) (lf 3309933)) (node (lf 22542538801160) (lf 8486466157489704943750) (lf 8855504637150434525356) (lf 1925283)))) (node (node (node (node (lf 286727) (lf 100067638165556) (lf 286727) (lf 286727)) (lf 483375) (lf 876635) (lf 132507191861423)) (node (node (lf 918820095555379332) (lf 139653278580836) (lf 918820095555379332) (lf 918820095555379332)) (lf 16174686383) (lf 8855446076609906966672) (lf 2056315)) (node (lf 17593662603272) (lf 12416639145) (lf 8523604059) (lf 3195179)) (node (lf 99517413531813) (lf 12685090977) (lf 16175145191) (lf 125353990062096))) (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 1712333) (lf 62129789599792)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 1761367) (lf 68727664902204)) (node (lf 144131132739452940) (lf 12550824091) (lf 53332622835744) (lf 3350935)) (node (lf 56628003282983) (lf 1728707) (lf 893035) (lf 125354795368476))) (node (node (node (lf 4764803079) (lf 876611) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 7449862223) (lf 1007667)) (node (lf 1946329093) (lf 99517816152213) (lf 1827035) (lf 1148555360443678942)) (node (lf 6509830173) (lf 103916399665309) (lf 59380406698020) (lf 3178833)) (node (lf 100617059360903) (lf 12027736550504854511682) (lf 68726792233005) (lf 1597603))) (node (node (node (lf 1140924421) (lf 136353804124246) (lf 1140924421) (lf 1140924421)) (lf 16040452263) (lf 62128917192721) (lf 17114800375)) (node (lf 188423) (lf 101717107957911) (lf 2072781) (lf 3293449)) (node (lf 811043) (lf 8523341871) (lf 495452590436827174) (lf 3285391)) (node (lf 92919941079177) (lf 14027382921) (lf 69826572574823) (lf 16912769148)))) (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 1794253) (lf 9372026984762366017742)) (node (node (lf 113259362508934) (lf 138553901154406) (lf 113259362508934) (lf 113259362508934)) (lf 16174686381) (lf 12470404365078690807826) (lf 8523833435)) (node (lf 2147663880) (lf 16711622837) (lf 8523604047) (lf 3326251)) (node (lf 125906229469349) (lf 104466222612656) (lf 15638257833) (lf 131951059927056))) (node (node (node (lf 10000343173) (lf 15772074038) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 15906480325) (lf 132507192107185)) (node (lf 10134659219) (lf 12550840499) (lf 47834259308566) (lf 16980599021)) (node (lf 6936696433977169445004) (lf 33539064504349) (lf 15101321425) (lf 3293509)) (node (lf 56628540203047) (lf 1459221259480481796) (lf 1941739) (lf 131951865233436))) (node (node (node (lf 2582715319200744800263) (lf 16107044931) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 7449485359) (lf 14966989007) (lf 67076786634802)) (node (lf 99516339626131) (lf 846777897163571364) (lf 16846151899) (lf 1148553160883421374)) (node (lf 2214830097) (lf 12684992669) (lf 128108474179749) (lf 3342673)) (node (lf 8486285992611741450374) (lf 15503843527) (lf 139104396091621) (lf 15033720928))) (node (node (node (lf 9731907719) (lf 126458870415456) (lf 9731907719) (lf 9731907719)) (lf 1450033) (lf 16174948559) (lf 17114783975)) (node (lf 5838659591) (lf 105015642742935) (lf 1826911) (lf 3277077)) (node (lf 1859747) (lf 17114325175) (lf 128108608413863) (lf 3187075)) (node (lf 128104984289445) (lf 15637979273) (lf 69826572574767) (lf 100066832859176)))) (node (node (node (node (lf 1335431) (lf 15772057652) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 1925327) (lf 9372022478413690945710)) (node (node (lf 44533509398537) (lf 16644923512) (lf 44533509398537) (lf 44533509398537)) (lf 132503030800529) (lf 14698602707) (lf 16980598971)) (node (lf 10404369013426366930962) (lf 1531963) (lf 140202833862871) (lf 3326257)) (node (lf 125906229436549) (lf 103366442483872) (lf 16712016101) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 14362001475) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 15906480269) (lf 1085498367919587536)) (node (lf 10403111059) (lf 6863008549520194945170) (lf 1108007568553951382) (lf 69827243663423)) (node (lf 6375612439) (lf 68723570810925) (lf 1859683) (lf 3227975)) (node (lf 88859811084653856798556166) (lf 1876165) (lf 1941613) (lf 11275624488))) (node (node (node (lf 10134610055) (lf 17046683715) (lf 10134610055) (lf 10134610055)) (lf 4228243471) (lf 16040845519) (lf 2023603)) (node (lf 10537312389) (lf 846777897163456660) (lf 16980386011) (lf 3195139)) (node (lf 10805813393) (lf 139100905971885) (lf 1062975421309026468) (lf 3318163)) (node (lf 22542605918217) (lf 15503777927) (lf 139104396091565) (lf 15436374118))) (node (node (node (lf 11342585993) (lf 136354475212896) (lf 11342585993) (lf 11342585993)) (lf 62125695672361) (lf 15101206733) (lf 16577781943)) (node (lf 47832446984199) (lf 9076653869361651925158) (lf 53332690001999) (lf 3227941)) (node (lf 29139809902597) (lf 1144019321196298414) (lf 8781695141208057757862) (lf 10939924496)) (node (lf 8560118009301034123428) (lf 127556637982856) (lf 110620845065368920025317422) (lf 123156577386536))))) (node (node (node (node (node (lf 286725) (lf 131952670539816) (lf 286725) (lf 286725)) (lf 385069) (lf 876621) (lf 132507192058031)) (node (node (lf 9887797121271134789636) (lf 15772450916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879702697) (lf 15101206673) (lf 16712122552)) (node (lf 1543675913) (lf 12416639157) (lf 8523620447) (lf 3309863)) (node (lf 88253503491431971867082756) (lf 12819308705) (lf 15638257893) (lf 13087408144))) (node (node (node (lf 1089541) (lf 12214362166) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 7315529805) (lf 62129722499121)) (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 14161584277) (lf 2072701)) (node (lf 1286173) (lf 8254906427) (lf 1144037465621479630) (lf 3244349)) (node (lf 8412526040113556504708) (lf 811075) (lf 16712016041) (lf 13087506460))) (node (node (node (lf 1006706695) (lf 15302418532) (lf 1006706695) (lf 1006706695)) (lf 15906349229) (lf 6375989319) (lf 1085497268139327664)) (node (lf 1946329107) (lf 32988906012692) (lf 6376087635) (lf 69827176415294)) (node (lf 279240770828025870) (lf 12685107381) (lf 1876069) (lf 3244363)) (node (lf 100616656707719) (lf 1630279) (lf 68727060930605) (lf 548899))) (node (node (node (lf 1122313) (lf 14362173526) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 62128917192781) (lf 1859763)) (node (lf 188435) (lf 34088551858198) (lf 1843357) (lf 3326211)) (node (lf 303139) (lf 4228309039) (lf 61029808136231) (lf 3342701)) (node (lf 26391030841352) (lf 15637995717) (lf 9298240007368015970476) (lf 16107044899)))) (node (node (node (node (lf 548883) (lf 12080144436) (lf 548883) (lf 548883)) (lf 876591) (lf 12175328519692063703106) (lf 140203773452495)) (node (node (lf 918828892453707908) (lf 15435915366) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686313) (lf 1728595) (lf 8523849851)) (node (lf 17593662603272) (lf 16711622839) (lf 69825364418639) (lf 3244331)) (node (lf 95119098552453) (lf 12685025441) (lf 132506789404841) (lf 126453501706256))) (node (node (node (lf 2483200005) (lf 125356540198966) (lf 2483200005) (lf 2483200005)) (lf 3288702989) (lf 15906513101) (lf 62129655382064)) (node (lf 1543675923) (lf 3959840787) (lf 52232641470535) (lf 8389607484)) (node (lf 270233571774644236) (lf 16845856923) (lf 6510329888) (lf 3178821)) (node (lf 30239321546759) (lf 1859779) (lf 909419) (lf 126454307012636))) (node (node (node (lf 2617434119) (lf 1925187) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 7449731087) (lf 811091)) (node (lf 3557007381) (lf 103916265447589) (lf 1794259) (lf 1148555360443678910)) (node (lf 270353) (lf 12685058221) (lf 55531914428452) (lf 3211601)) (node (lf 127005875364007) (lf 12027664488512300269574) (lf 110016382146554406048989228) (lf 14362001443))) (node (node (node (lf 2751537157) (lf 138552827412566) (lf 2751537157) (lf 2751537157)) (lf 12819226767) (lf 12396644407632502292496) (lf 16712130791)) (node (lf 450583) (lf 105015777091735) (lf 1679517) (lf 3195149)) (node (lf 1351843) (lf 12819325111) (lf 56631426072614) (lf 3309935)) (node (lf 128104447402149) (lf 15637995657) (lf 62129856897103) (lf 17046683683)))) (node (node (node (node (lf 1335429) (lf 125356405981236) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 1925325) (lf 9372026984762366017710)) (node (node (lf 113261375774854) (lf 139653412798566) (lf 113261375774854) (lf 113261375774854)) (lf 132503030833297) (lf 1761491) (lf 8523833403)) (node (lf 2147647496) (lf 136901614280873) (lf 123710025195735) (lf 3178801)) (node (lf 125905424130181) (lf 104466222612640) (lf 136905372803301) (lf 138548129792016))) (node (node (node (lf 11074084997) (lf 131953610063926) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 13758931085) (lf 132507191877809)) (node (lf 10403094675) (lf 12148170899) (lf 51682885550102) (lf 16980484285)) (node (lf 4228128795) (lf 68723570860085) (lf 15101321377) (lf 3342661)) (node (lf 56628540137479) (lf 1679557) (lf 1958123) (lf 138548935098396))) (node (node (node (lf 10134560903) (lf 16107724912) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 16040730831) (lf 2056439)) (node (lf 10537312403) (lf 846777897163571348) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 6509830173) (lf 16980091053) (lf 1062977070778040516) (lf 3195219)) (node (lf 8486322024707295297670) (lf 13893165191) (lf 132507057823949) (lf 15301640227))) (node (node (node (lf 11342520455) (lf 15033262176) (lf 11342520455) (lf 11342520455)) (lf 26941189333009) (lf 14027448465) (lf 17114783959)) (node (lf 5838921751) (lf 135802505322647) (lf 53332690034775) (lf 3277083)) (node (lf 1351717) (lf 17114325167) (lf 131407143526599) (lf 3219847)) (node (lf 101716168319113) (lf 127557309087940) (lf 62129856700463) (lf 11274838056)))) (node (node (node (node (lf 1597575) (lf 131953475846196) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 1794243) (lf 1974385)) (node (node (lf 44533509529617) (lf 16912449643) (lf 44533509529617) (lf 44533509529617)) (lf 16174686353) (lf 14430134419) (lf 17114816731)) (node (lf 120407060603027) (lf 4228358203) (lf 140202833862863) (lf 3195187)) (node (lf 6641602578041397330052) (lf 1597507) (lf 15638241449) (lf 92369446043676))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 1695823) (lf 1085498367919587504)) (node (lf 12013723795) (lf 1482805) (lf 1108003719927611542) (lf 69827243532351)) (node (lf 6375612431) (lf 68723570810909) (lf 6913040483) (lf 3293511)) (node (lf 88859811120685952352403462) (lf 1613957) (lf 68727060930661) (lf 12080021539))) (node (node (node (lf 11208351879) (lf 17047249022) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 14966972559) (lf 2056419)) (node (lf 12147990677) (lf 1499191) (lf 2072795) (lf 3227907)) (node (lf 15100813469) (lf 1564735) (lf 1062977070777794724) (lf 3195235)) (node (lf 26940786663433) (lf 127008023109831) (lf 132507057627309) (lf 876579))) (node (node (node (lf 756683911430455428) (lf 138553498501216) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695639569) (lf 16174948557) (lf 16577650871)) (node (lf 118209782145171) (lf 9076653869361651925142) (lf 69825498701911) (lf 3309861)) (node (lf 55528894308389) (lf 12819341497) (lf 9076843046387410583718) (lf 92368640737296)) (node (lf 8560081976655523119240) (lf 127557309087880) (lf 110621361578709332567638062) (lf 125355600674856))))) (node (node (node (node (node (lf 548869) (lf 138549740404776) (lf 548869) (lf 548869)) (lf 876589) (lf 745551) (lf 140203907735759)) (node (node (lf 95117487743109) (lf 131956697071716) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849705) (lf 16174948497) (lf 136905708339384)) (node (lf 2214780937) (lf 101717107974313) (lf 69825364451415) (lf 3326247)) (node (lf 88255274378863047984037892) (lf 12819243169) (lf 128108608659625) (lf 117657408552976))) (node (node (node (lf 1409359877) (lf 13087719478) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 7315497029) (lf 62129789829200)) (node (node (lf 7674638256168252850312) (lf 139654083887216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 1613973) (lf 68727732019261)) (node (lf 33537051025429) (lf 12819341499) (lf 1843297) (lf 3277117)) (node (lf 1368103) (lf 1614019) (lf 9150666052579048063144) (lf 117658213859356))) (node (node (node (lf 1543577607) (lf 15435874371) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 7449731143) (lf 1007715)) (node (lf 3556941843) (lf 29140413874196) (lf 6376087579) (lf 69826371108926)) (node (lf 1318945) (lf 12685107357) (lf 59930162274341) (lf 3293515)) (node (lf 127005875314855) (lf 56630687948871) (lf 68726792429645) (lf 1597475))) (node (node (node (lf 1140924423) (lf 15772336214) (lf 1140924423) (lf 1140924423)) (lf 12819226791) (lf 53331750395921) (lf 1728691)) (node (lf 3691175955) (lf 30239925518358) (lf 16980385997) (lf 3350935)) (node (lf 319523) (lf 69823216672815) (lf 60480052543558) (lf 3211631)) (node (lf 26391030824968) (lf 13356277897) (lf 9298226494919463764140) (lf 16107462768)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087703092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876603) (lf 1695949) (lf 140203773452463)) (node (node (lf 1171471) (lf 15772467302) (lf 1171471) (lf 1171471)) (lf 132503030833321) (lf 6107619411) (lf 8389615707)) (node (lf 2147663892) (lf 136901614297257) (lf 6376054863) (lf 3260715)) (node (lf 125905692598437) (lf 12416589985) (lf 16712016103) (lf 9664552976))) (node (node (node (lf 4630683653) (lf 126456051843126) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 14027432077) (lf 132507192107241)) (node (lf 5570207763) (lf 92484965266054652776169490) (lf 51682885648454) (lf 68727664902204)) (node (lf 88521223397525) (lf 9224227824150620029082) (lf 53332622835744) (lf 3195205)) (node (lf 56628540153895) (lf 1613893) (lf 876643) (lf 10469859356))) (node (node (node (lf 4764917767) (lf 1597547) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 4058707078566841466894) (lf 811059)) (node (lf 3556941829) (lf 101716973625493) (lf 2056411) (lf 1148555360443547838)) (node (lf 794657) (lf 12685058205) (lf 59380406452260) (lf 3244369)) (node (lf 127005875298439) (lf 12027736546106338197510) (lf 110016824881924623630434348) (lf 14362632278))) (node (node (node (lf 2751602697) (lf 139652339056726) (lf 2751602697) (lf 2751602697)) (lf 16040583343) (lf 12396716465226540220432) (lf 16712130775)) (node (lf 712727) (lf 101717107859607) (lf 2072733) (lf 3244301)) (node (lf 1368227) (lf 17114325179) (lf 60480052314150) (lf 3342703)) (node (lf 128104984289447) (lf 15638077637) (lf 62129856897071) (lf 17046986878)))) (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 1695939) (lf 8855513644349823500462)) (node (node (lf 1187857) (lf 16107044971) (lf 1187857) (lf 1187857)) (lf 11879653521) (lf 1794259) (lf 17114833147)) (node (lf 3959660571) (lf 16711622825) (lf 140202833862875) (lf 3211569)) (node (lf 99517413499013) (lf 104466222547104) (lf 16175145189) (lf 139647641436176))) (node (node (node (lf 13221568645) (lf 138550679928886) (lf 13221568645) (lf 13221568645)) (lf 3984766962290204639244) (lf 1941709) (lf 132507057660081)) (node (lf 12013707411) (lf 12550856883) (lf 1108007568553951430) (lf 139105000063164)) (node (lf 6375612443) (lf 68723570860061) (lf 15101206689) (lf 3162439)) (node (lf 88858040197222780681601030) (lf 15369609413) (lf 1925347) (lf 139648446742556))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 14966972615) (lf 2023651)) (node (lf 12147925139) (lf 828761849185206420) (lf 16846119067) (lf 3162371)) (node (lf 53328528777233) (lf 16980091037) (lf 1062977070778040484) (lf 3277139)) (node (lf 1384489) (lf 15503909063) (lf 132507057823917) (lf 15302156388))) (node (node (node (lf 9731907717) (lf 15772418144) (lf 9731907717) (lf 9731907717)) (lf 62125695688745) (lf 132506252353743) (lf 17114783927)) (node (lf 47832446984211) (lf 135801968320663) (lf 69825498701915) (lf 3293467)) (node (lf 29140078370853) (lf 140200551866551) (lf 9076870068535266394310) (lf 85771570872336)) (node (lf 128105521160329) (lf 114362498449544) (lf 69826438291535) (lf 13087604776)))) (node (node (node (node (lf 1335443) (lf 136351522422836) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 1925339) (lf 62129856946257)) (node (node (lf 2951695233922430500872) (lf 16913358972) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8855234388183685070992) (lf 14698569875) (lf 17114816699)) (node (lf 119857237680274) (lf 4094124083) (lf 140202699612375) (lf 3227955)) (node (lf 8412526040113757855906) (lf 565315) (lf 16712081641) (lf 98966515908636))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 5436465223) (lf 8892402629997261095088)) (node (lf 14161207443) (lf 33538661834789) (lf 1108007568553853078) (lf 69826438225983)) (node (lf 6375858209) (lf 68723570745373) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 100617059377319) (lf 15369543813) (lf 62129722662989) (lf 12080930868))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 4058562945784431820814) (lf 8781650092566125265038) (lf 2056403)) (node (lf 12147925125) (lf 34638307680295) (lf 1794205) (lf 3252619)) (node (lf 15100813457) (lf 4228341815) (lf 1892455) (lf 3342691)) (node (lf 26940786647049) (lf 118211393151111) (lf 139104127590605) (lf 1925155))) (node (node (node (lf 1155085) (lf 139653010145376) (lf 1155085) (lf 1155085)) (lf 11215841098488869093392) (lf 132506252353741) (lf 2039929)) (node (lf 118209782145159) (lf 9076626847213796245654) (lf 6510338135) (lf 3211559)) (node (lf 55528088969221) (lf 12819341489) (lf 9076870068535266164902) (lf 98965710602256)) (node (lf 8560118005452542083208) (lf 127557309071496) (lf 110621361574202983892762670) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbe617c865b0601 0xb6a180c2b105f9 0x1b1206cc0d90322 0x22be1b488ad8d1a) (w 0x22c611f82410265 0xdbe1b783750449 0x12d2459c6490d89 0x148425b48b589fe)) (q (w 0x141445748b78cea 0xd9c0d482e29173 0x1be438681870422 0x1b5c36e86d90dbe) (w 0x19942bc48bb801e 0x17ac36148bd8cb6 0x196432f86ca917f 0x230e32582e49183))) (q (q (w 0x194425848c58d8a 0x232615182e4918f 0x19d425d48cb81f2 0x233e34686ac919b) (w 0x234616c81f505a9 0x12fa469c0f90965 0xf4425cc4b90cb2 0xef425444bf8a32)) (q (w 0x197c46bc0df11ab 0x236e06682c491b3 0x1c0a45ac0ef1169 0x14f42b347038ed6) (w 0x19ac2cf88a691bb 0x1d0a46fc6850d12 0x169434448e18eea 0x23962ce855491c7)))) (q (q (q (w 0x12f2473c3d70af9 0x192436048e987ae 0x1ada476c4af11d7 0x221411248ef8d2e) (w 0x23c60b6818b0326 0xb52479c59f0d11 0xa3411248f58cb6 0x96c12b82e291ef)) (q (w 0x96e15182c684af 0x23e6335866f10dd 0x19c434348fb8d0a 0x1d1a47fc5a511fb) (w 0x84420687110eb6 0x240e33786849203 0x1a12482c1c505fd 0xad416a49078ce2))) (q (q (w 0x8a485c0d71213 0x1134476490d81ae 0xa641c9444d8892 0x243e1ec802291db) (w 0x1c4e10886e70e25 0xe4a488c67705f9 0x244e1a8818b06de 0x89248ac64f0a99)) (q (w 0x6fc17c49178472 0xdde1bb82249233 0x7fa487c3a9121d 0x1b1248dc16d02de) (w 0x199c17f491d8d26 0x19dc17f491f8cb2 0x1c4638882109243 0x1b1a491c66b0d09))))) (q (q (q (q (w 0x72410049258bd6 0x116430d49278b26 0x24ae219863a9253 0x115c26584310841) (w 0x22cc258492d8a72 0x24c633e82fe925f 0x24ce0b781710f86 0x24d62d182990401)) (q (w 0x1ab249bc2a105cd 0xa8c1624939867a 0x243249ec33d1277 0x133c334490d81be) (w 0x118403283fe927f 0x250e24a84ba9283 0xb0a4a2c68b0d59 0xeec2ac494782fa))) (q (q (w 0x252e19e82c29293 0xb8a4a6c64b0d59 0x13f4257494f86ba 0x1034470876692a3) (w 0x254e15182e291c3 0x1b724aac6970d95 0x3c38689578ee2 0x156412185e492b3)) (q (w 0x5f40f0495b8aaa 0x3c4ab874492bb 0x16ec3554957881a 0x25860cb82d692bf) (w 0x152a4b1c2a30585 0xac416b49658c8e 0x177e2ef855492cf 0x14ba4b4c17d0a99)))) (q (q (q (w 0x1b9c372496b8a0a 0x1b9e15a80c08dcb 0x24224b6c2b70cd1 0xadc11240d381a6) (w 0x25be19883969213 0x18f422885dd0841 0x18ea4b8c3a90c86 0x1a024b9c643047a)) (q (w 0x25cc2f349758cda 0x1a7c11249738c76 0x25e607a84b492ef 0x25e24bdc2a305cd) (w 0x3bc089497989fa 0x25fe235852e92fb 0x3a4c0c4610a61 0xe4a36ec6df0dba))) (q (q (w 0x179a36fc26704c2 0x260e31e8643085a 0x44a4c2c3310d59 0x38c087498780de) (w 0x262e21386a89313 0x5bc0e6890905f9 0x263615882d29213 0xe424c7c1c30449)) (q (w 0x25641084991852e 0x264e0ac853092b3 0xb8a386c70d0421 0x191c2a449958c9e) (w 0x1d163a2840c932f 0x8924ccc3450449 0x1ac21a5c3590696 0x19408a43598b7a)))))) (q (q (q (q (q (w 0x267611f82d49337 0xba24cfc2a105b1 0x192c36249a181da 0x1b6436b800e9347) (w 0x1b661b489a08daf 0x1b324d2c1550a59 0x16e44bb49a786e6 0x26a6279852c92ef)) (q (w 0x44a4d5c06f0f0d 0xadc19749ad81e2 0x26c6061810e935f 0x20a24d9c6970d99) (w 0x33c08a49b5861a 0x26e6311852e936f 0x26ee259865105cd 0xf0c2ac49bd81ea))) (q (q (w 0x27064a682c4937f 0xb124e1c2a10589 0xa8c4e2c0cd067a 0x27263468938938f) (w 0x19a24e5c5051159 0x14ba4e6c4990572 0x16f435449cf828e 0xcb4195866893a3)) (q (w 0x171419d86aa8657 0x274e1a68998865b 0xc2434149d585aa 0x275e01a83fe8613) (w 0x152a4ecc4950951 0x277616389db8c9e 0x277e321842d0c79 0x258616a89611331)))) (q (q (q (w 0x266600f801b0205 0x2786259864d0acd 0xe641ca828913a5 0xe6c148836e93c7) (w 0x17ac36049e5872a 0x45c08c890093cf 0xfec24185a6822f 0x18bc12449e987ee)) (q (w 0x4408149eb8526 0x183c11249ed8026 0x99411d829e93df 0x12da4f8c399072a) (w 0x145425b49f38a32 0x127425e49f58936 0x27e633e80fd13ef 0x4324fdc4950979))) (q (q (w 0x146c36749fd81c6 0x274a4ffc67d06e6 0x892500c351113e 0x15a2501c34706a6) (w 0x1dd43974a058a7a 0x1a1a503c74d0e5f 0x6841694a098b36 0xbfa505c2170566)) (q (w 0xb6a506c06100c6 0x116430c4a0f82ea 0x17dc2fc89009423 0x2856326856c9427) (w 0x15e2486c3a91219 0x6bc2b74a178a82 0x286e2f58a049433 0x22ba50ec5eb0ad1))))) (q (q (q (q (w 0xa2c1cc4a1f8a22 0xe6c1b88a029443 0x17243574a238732 0x289e34686c0944b) (w 0x14e2512c33f1449 0x1aaa514c4770a32 0xf142c04a2b8b7a 0x22aa517c5e9145b)) (q (w 0x28ce4368a318a22 0x28d60d380e305fd 0xe6a51bc2610731 0xdd41b789d30522) (w 0x89251cc15f13c6 0xe6c1b683710526 0x73417d4a3b872a 0x285650a84b2947b))) (q (q (w 0xbea51fc36d0449 0xb52520c67706e6 0xd416d4a438166 0x17c0e84a458066) (w 0x1ada523c26705e6 0x1adc44f4a498ba6 0x293628888ac9497 0x245a527c0c305b5)) (q (w 0x1642be491784c6 0x294e2f58a2694a3 0xb5a52ac66505a5 0x120c3214a578cca) (w 0x1b940074a598b2e 0x296e33985788dcb 0x12e252ec68d0d51 0xa2c4e94a5f8a36)))) (q (q (q (w 0xdc451b82fa94c3 0x298e0e782fe946f 0xe6c1cc837113a5 0xdde1bc837694cb) (w 0xbea533c19b05ad 0x29ae3668a6984d6 0x29b633b869706f2 0xac4180826705fd)) (q (w 0x28f633d8a3c94df 0xb5a538c3db07f9 0x146c466499d933a 0x69c1ae82f894e7) (w 0x29de2f5862894eb 0xbe2507c331141d 0x14f42b64a7984c2 0xdcc33b830094f7))) (q (q (w 0x29fe4bb86cc94fb 0xb5c25483bb0341 0x17541db85549503 0xd541a482249507) (w 0x2a1e33086cc950b 0x29e61b88a790731 0xfda544c68d0d85 0x18244bb4a8b878a)) (q (w 0x1b3a546c6d30d9e 0x192c34582e506ba 0x29945308a3a951f 0xd34149839a94c3) (w 0x1b4432a86d294cb 0x1b4e07c882e8da3 0x2a4601c82410341 0x2a42523c16f148d))))))) (q (q (q (q (q (q (w 0x5c415d4a9182da 0x1a8e2dc86a28577 0x184a30dc5b50c35 0xea41f146138b6a) (w 0x185e2da861687c7 0x150a30ac5b50c29 0x5bc0e84543875a 0x7560b781d483a3)) (q (w 0x18620e9c16f03a5 0x16cc2f146198b6a 0x17962d985e48bc7 0x6822f3c5b30bcd) (w 0x5b40ce41a182da 0x68e0b681a2833b 0x67a0d2c16d0349 0x16d4494419f82da))) (q (q (w 0x2a4e33786809253 0x29f2184c6710611 0x5b448b4a7d860a 0x28462da8a10922f) (w 0x173a2e8c5ab0ba1 0x16ac2e645cf8b56 0x6de0b381b68b9b 0x6e20dec1670379)) (q (w 0x59c0dd41b982ce 0xabe0b482ae8377 0x124a1d9c39f0765 0xe841e644938746) (w 0xf2e1d083ca879b 0x6121e7c3a1079d 0x16b42fe418582ca 0xec61cf83b08bfb)))) (q (q (q (w 0x17ea2ffc5ad0bfd 0x16bc29f45fb8b5a 0x61e0b281868a7f 0x249a0c4c1650311) (w 0xc4c483492780ea 0xc3e18788fe920f 0x242247fc3a71259 0x8644b849098cf6)) (q (w 0x25c61108a0a925b 0x2582226c50d0899 0x16b45094961802a 0x244e0b689129417) (w 0x3a45dc1651175 0x1b6c00746e38dc6 0x3e370800e8db7 0x842370c7090421))) (q (q (w 0x1c3c10847098e16 0x1c2e38f82ae8423 0x1032157c71d055d 0x1d0c206470f8e82) (w 0x1c7e3a3840c8e3b 0x124a206c7490819 0x1d6424947418eae 0x124e3aa84928e87)) (q (w 0x14fa3a3c75f0a7d 0x1dcc39b453f8eba 0x1b863b986e08e6f 0x1bb2387c7730e1d) (w 0x1dd439146ed8eea 0x1d263ba87608e47 0x1c2236dc7750db5 0x1dd415747098eea))))) (q (q (q (q (w 0x1c763ba871c855f 0x14fa249c7750925 0x1dc4378453f8eea 0x1bee3b886fa8de3) (w 0x1cc2380c7710e01 0x1dc439d47318ee2 0x1c2e3b8870a8e77 0x842007c76b001d)) (q (w 0x1d6c37542118ed6 0x1bde3ad86f68dd7 0x1cf2399c75b0e65 0x1d6c3a8473d8eb6) (w 0x1b8e3ad86e28ea3 0x1c1a38fc75b0e3d 0x1cac38d47078e56 0x1cae42880228e37))) (q (q (w 0x8a20bc4170045 0xe9c01143ab8756 0x1d563e38022874f 0x8a3abc84f0045) (w 0xea4011439d873a 0xeb61d680228753 0x8a208c4110045 0x1fdc011441d883a)) (q (w 0x1d6e42280228eb3 0x8a3aec8590045 0x2154011475f90ba 0x1dae41e80228ec3) (w 0x8a3b8c8270045 0x210401147739092 0x1f1e40780228eeb 0x8a3c2c7850045)))) (q (q (q (w 0x8421040238f4a 0x1e963e584208043 0x108200bc0170841 0x1f8c3d2401d803a) (w 0x1cae3f1872a8843 0x1d522a1c1730a85 0x1f843ab475582c6 0xe763e4839c8eaf)) (q (w 0x1d1a1d6c1730759 0x5ac29f474782d6 0x1d663dd87588a7f 0x1d723adc7d70eb5) (w 0x1fbc3af475d8fd6 0x1d863f387608ebf 0x1dc23b5c7cf0ed5 0x1f6c3b947718f86))) (q (q (w 0x1dd63e987748ee7 0x1e123d2c7bf0f8d 0x1e6c011477b8ef6 0x1e1648482f88047) (w 0xb1a3e3c3111225 0x5f44ee47cb8c9e 0x203e0be854e8fef 0x209e0be89150585)) (q (w 0x20f615382a512b1 0x210616482c502f6 0x120c2cb83bb07fd 0x212633d857c908b) (w 0x147400e484f838e 0x8e40d248518a2e 0x7242c9892703fe 0x21661b488ca90ab)))))) (q (q (q (q (q (w 0xff242ec3771221 0x2402484c4830b46 0x15342d5822f084e 0x180431e49138a96) (w 0x17ac40b49158b1a 0x64416b4927903a 0x247c0e283aa93bb 0x2a560e385789427)) (q (w 0x2a5e13e806f03cd 0xe541448291147d 0xdc41cc4a998736 0x2a6454282891537) (w 0x28ac3258946953b 0x2a8615082e4953f 0x2a8e131826d0145 0xacc552c03d05a5))) (q (q (w 0x1cb41d8497192e2 0x152c2a4870f02fe 0x152c32386a8954f 0x2aae23285309553) (w 0x2ab621b82430bc5 0x195432d86b705a6 0x6ac0d88958955f 0x2ace34b86ce9563)) (q (w 0xb52550c0ed1541 0x8924b8c2b312e2 0x1b72148c2910512 0x6bc2b44ab581ce) (w 0x160255bc53d0bd6 0x5e43884ab987ae 0xd9c170836103c2 0x247627b891c9577)))) (q (q (q (w 0x2af623184650819 0x18b428085bf0819 0x2aec48e8abd0a5e 0x1a407386e50dc6) (w 0x2aee08a810f00da 0x2af427b86930d81 0x1a543894abf8c46 0x24743118abd0d86)) (q (w 0x2b060658114923b 0x14b2561c1af1409 0xb840f24ac589f2 0x13cc36542e18226) (w 0x16ec314852d0bd2 0x2b1e33a869711de 0x2b261b480ed1189 0x18a2565c2a912b1))) (q (q (w 0x782566c5ab0b5a 0x1b92567c16702ca 0x1a43724ad181e2 0x17c42064ad380da) (w 0xaa407382e495ab 0x6b40d487130dca 0x79c0f2817f02f2 0x2b6615582e495af)) (q (w 0x2b4c56b4adb81ce 0x51c4c44ad395b6 0x2b7627b852c95af 0x28d60f08a35021d) (w 0x23ba56fc6751565 0x210c42d85490b76 0x2632570c39f074a 0x19441724ae3860a))))) (q (q (q (q (w 0x2b9e2e0862895cb 0x1bca574c4ef0f4d 0x34407886f3801e 0x44c0f38adb005a) (w 0x1c4a575c2e1022a 0xd9c1b086bf15ce 0x118c27b840d15a6 0x1eac2988aab0a5a)) (q (w 0x2af2573c4ef0f6e 0x2aec06286e515ba 0x68255dc06900da 0x2b1455e4aed8472) (w 0x3b408780c50dca 0x232577c06900da 0x14142964435886a 0x2bce076811295e3))) (q (q (w 0x2b9e573853115de 0xec2577caf11071 0x2bd62a4854b02fe 0x28d257bc3d7096d) (w 0x263416a81750186 0x28d633e82b1060a 0x2b345678ae715dd 0x53c563814f146a)) (q (w 0x4ae062812a958f 0x2b9e07380c5021d 0x1b1a577c1af0ad9 0x187c57cc3690a0a) (w 0x28d44128ae10a62 0xe7c1d288430a92 0x35c06f839c95c3 0x53c5708ac695f7)))) (q (q (q (w 0x10341708ad2958f 0x11945748add1576 0x20ec5668acf08c6 0x53c437853110c2) (w 0x2b4c27c8abc85c3 0x17a427986d106ba 0x14c42dd86290a5a 0x2b3c0a782e111de)) (q (w 0xb86430883b159a 0x169c23084a707fd 0x38c17f867b0a62 0x79c08781a700ca) (w 0xb540ba80c303c2 0x53c30e81d7131a 0x2b1c17088290562 0x2b4e1ea83f69577))) (q (q (w 0xb8441483051575 0xf4445b42e1958e 0x2b1e06286e29577 0x2b8629e85eb0acd) (w 0xb9a170c35105c1 0x743af4ae9835a 0x2a257ec8a3002e 0xd8c3624aff88ea)) (q (w 0x5ac2a587d49603 0x2a440544b0382ca 0x2ad60788ab4960b 0x2c0c38983631239) (w 0x9dc4b58625157e 0x5d44c6496b84f6 0x220c4898b07860a 0x83c20585af1062)))))))) (q (q (q (q (q (q (q (w 0x9dc4b584090fba 0x2094583854c9227 0x244c1cf83a51086 0x1b0419287129227) (w 0x14bc3118abf123a 0x25ae1eb87ac923b 0x1a5c2a182b50cd1 0xf6444a888f0202)) (q (w 0x125425b84bb07ae 0x2c1e16e8ac3157f 0x12dc55d83d70c2d 0x222c4aa8ab306ea) (w 0x2c1e4d48495160e 0x19e44458ac31129 0x14c43118b070cea 0x2476282891c960f))) (q (q (w 0x244c28289b915f1 0x26e607f875e9227 0xb5425d803d01ae 0x19f4158830505a6) (w 0x185a57cc4951072 0xdd455f855f1576 0x19d4367895506e6 0x26a424a8af90d2e)) (q (w 0x2c1a57cc9130c3a 0x244e4898af90c3a 0x20a457cc0ed05c9 0x19cc559835d06e6) (w 0x2bd4327853d10c6 0x13cc27c87450e62 0x14c4296846308ca 0x247443788ef0b76)))) (q (q (q (w 0x1f3441d886510c2 0x9ec13b814f1226 0x2b42170c35105c2 0x45457381130196) (w 0x24762de85489227 0xe7c1d2884310ae 0x1c86390834095a3 0x2af2583c3210dc2)) (q (w 0x14c434783210e26 0x14ba584c6b10d52 0x2af4206862b0896 0x1a3c5534b0b959a) (w 0x14f40de4aa78c8e 0xf5c46e8892837b 0x2adc4494b0d878a 0x19f433c88ab106e))) (q (q (w 0x26a425b4b0f8cea 0x2c3c2988623161a 0x188e24a8889029e 0x1ac435485b1160d) (w 0x2c461ae8396960f 0x2c24589c5b10d51 0x2c561b983929613 0x16f4581814f1611)) (q (w 0x188c13d827715a2 0x2c243128530962f 0x2c5c3ea814f1633 0x2b4413b827b0c46) (w 0x76c2a5462385c2 0x187c089853d0ada 0xf5c58680e31126 0x2c3c25b84bb078a))))) (q (q (q (q (w 0x22240a785311352 0x1b41d84b0d892a 0x1aa2587c1e70a9e 0x18b42318465154e) (w 0x194a553cacd0b7a 0xd7c56d4b178552 0x1b403487130dca 0x20b427c8aeb1616)) (q (w 0x2b3c15e834f146a 0x14c4232852d159a 0x13e45854aeb8f56 0xd941744b0b8e26) (w 0x28d441680ed0352 0x1f5c442824b0696 0x1ab251ac7ab15d6 0x2c6e19b8aeb8d22))) (q (q (w 0x14b45668acf1615 0x2c6c29885c508ca 0x62437186fc9617 0x7840f2806d00d2) (w 0x2c765678ae70352 0x169c03283bd07fd 0x3fc1eb81130eb6 0x12ec25b80e301fa)) (q (w 0x28d258fc4950cfa 0x2b3c0a78b091616 0x19d436a4b09954e 0x1a34445836f1617) (w 0x18a435485e90d16 0x22143eb82270b8a 0x28d458e8b089643 0x118458f882d1642)))) (q (q (q (w 0x75c296853109e6 0x2c34553814f0c3a 0xaf41708ad10c46 0x2c640aa8b068c47) (w 0x1f3415e827704f6 0x21b455388610b7a 0xb84568862310c2 0x188e06184a885c3)) (q (w 0x6ae2f781ab0ad1 0x28d612782530d85 0xa0a553c5e90c81 0x255a584c207041a) (w 0xdbc56f495781d6 0x452586c8ef0bb6 0x1d2438b4b198186 0x8bc21282830b9e))) (q (q (w 0xa0c3708714963b 0x2c86017854e963f 0x11bc3a5c70f0e95 0x2c9644b88531647) (w 0x1cbc38e83a515e9 0x2c22397c46f0e9a 0x11bc39787530e36 0x2bde33c8af695eb)) (q (w 0x2bd2584c22f0b9d 0x1d343a48b0909f2 0x2afa3a4c44108de 0x30c16c865b0562) (w 0x14f40ba81df022a 0x108c21285490a9e 0xd4427985050e92 0xf4401083a68e93)))))) (q (q (q (q (q (w 0x12a425c84dd07b2 0x1f0c24a88d709d6 0x1b9439a4abf9066 0x2bd61cf802f0762) (w 0x2c26158830505a9 0x38c58480ed157d 0x1bc08a81130186 0x14b427983510e92)) (q (w 0x18044aa47498a62 0x20d441788390cf2 0x44c0ee82e6957f 0x53c1708748964f) (w 0x1f0c58688348e93 0x267a594c8391066 0x16bc2a5499f82ea 0xc8c385870c9657))) (q (q (w 0xe4c1a68a8c8647 0x15b2385c30506e6 0x2c9c44981dd0c9e 0x38c1e283d70226) (w 0x20dc24a8943096e 0x19d43f582730e16 0x3fc07e875c965b 0x12544a188d7165f)) (q (w 0x141459688aa9663 0x14b42798749114a 0xba23a4c2e1029e 0x2c4a596c24f049a) (w 0x5940f14b138b56 0x8ac3584b3382ce 0x171c2374b358b92 0x1c6434887510d52)))) (q (q (q (w 0x2cd45898283163e 0x194a3a8c5310882 0x4ac1a042af855e 0x1bb439186db0106) (w 0x1b4034846f0e9a 0x16ec30086408107 0x216c2b58549108e 0xe841cf83a510a6)) (q (w 0x2c4c27c8b228257 0x14c4230812b0882 0x108c4cb86a88ad7 0x9342b546ed8b8e) (w 0x1bb4139875104a6 0x1c622b5c14f0a62 0x153414183b10e66 0x140b2816b0412))) (q (q (w 0x14c43768b350ad6 0x281c2374283829e 0x1bce37980d08ad7 0x5fc0f181bd0a99) (w 0x2ccc38f89570e0a 0x216c53e8824837b 0x3ac57a81bd0e47 0x38c05684f901da)) (q (w 0x9d408a81131666 0x1414376828300de 0xb840a785310882 0x14b20dec7491626) (w 0x6f60de8283829e 0x15b23a4cabf106d 0x9345024751809e 0x14f42a54a0784a6))))) (q (q (q (q (w 0x2c361a88b0c957f 0x2cde222844b0acd 0x2ce61a8834f0f69 0x1d4259dc3511611) (w 0x2c742a54751809a 0x2c9c59681df0c9e 0x108c1d84b3d8226 0x2d063008642967f)) (q (w 0x2c825a1c53d0a91 0xd444774b2182fe 0xc141a8898c968b 0x2d1c53e88aa968f) (w 0x101c201846e9693 0x7401087709697 0x132c21b8521002e 0x20cc1a888ef1652))) (q (q (w 0x2cf2594c8371072 0xc141804b3d80de 0x2d3618282fa8603 0x2d3e2d885ad0d81) (w 0x1b42594cb491651 0xf5c2bb4b498c02 0x2d4e300858b16a3 0xfe25aac53d0ea1)) (q (w 0x16ac5954b57890e 0x2d664cb86aa9657 0x5125adc03f074d 0x682128c24f04a2) (w 0x30c16c4b5d8bb6 0x26b603489ac96bf 0x3fc07e88d70eb5 0x14144454b61892a)))) (q (q (q (w 0x20b45b0852d14fa 0x8ac0a0812c96c7 0x1bcc58f82e9045a 0xaac036806f03ba) (w 0x2c9c089810f0552 0x26b429680ed165a 0x210c3ea8883057a 0x743ad412d96c6)) (q (w 0x4b20a0c0170042 0x4b60de82e1029e 0x6f60bf806d03cd 0xb9a116c67d1661) (w 0x19f41804b2783b6 0x2d8e06f875c9663 0x28061a887eb1401 0x2d9633a86010afd))) (q (q (w 0x43a5b3c4f31159 0x5b45ad4b6981da 0x38c27984b896b7 0x1b7427c874496d7) (w 0x14b422089ad15ce 0xa743c04ae78a62 0xa744534b6d906a 0x108c2b54b6f8f2e)) (q (w 0x2a9c095456b967e 0x1e0c2a6829d03b6 0x1d342dd871d074a 0x15ac237872f164a) (w 0x255a095c46100de 0x38c07280ed0e46 0x141427c812b0226 0x6f45678b130dda))))))) (q (q (q (q (q (q (w 0x1c8e298852d0882 0x1cbe2d585af0a91 0xb9a3a6c6950d85 0x2d1c116478381da) (w 0x5d40ed87830e92 0x15242a7864f0a7a 0x15ac397812b084a 0x5d4594422d80de)) (q (w 0x44c0f380e301da 0x1c8c28284f9045a 0x14b422084f3037a 0x4b609682e10a62) (w 0x8b60f0899f0f05 0x15ae254843109e1 0xd6c391c5db11dd 0x4b60a7812c86b7))) (q (q (w 0x12a2397c0210751 0xa7432284b707ca 0x1bc354878b0b76 0x43c0898a8f0186) (w 0x13cc298846101da 0x1d2633a84950a5a 0x1d244168b6114f9 0x1d2458688888e93)) (q (w 0x22143eb852d09e6 0x1c7c3b185cc8e93 0x267e3b785fa8b9b 0x221c3a48af11115) (w 0x2c3639d87448e93 0xb84096814f0e91 0x18140e68578825b 0x2ca656188628e93)))) (q (q (q (w 0xddc2f486011052 0x1f3c4338ab312aa 0x44c036812a96c3 0x2c2441484f901da) (w 0x1ae4432834f01ba 0x14c4376852d0882 0x131c04186ac96e3 0x1b4037812b0d1e)) (q (w 0x2d2a041c6ed0882 0x1b743a9870d04ea 0x255c41489ad1226 0x38c05680cb14fa) (w 0x2c6c0418113022a 0x1f3415e8b710f4e 0x110435c88651076 0x2cd429886ed0a5a))) (q (q (w 0x2dc43d3408390c2 0x1c2c1498a8c8257 0x4aa13ac67706e6 0x219441d87cd15ce) (w 0x20a40de85310dda 0x1f3c29684f304ea 0x20e430808310d2 0x1b4433985e91651)) (q (w 0x743b5412b96c2 0x131e4338021002e 0x14ac0768b3d0225 0xc14414812b09e6) (w 0xd6c1b782730726 0xd4443387cf10d2 0x4ac414470b90da 0x1f3c1ad836f04ea))))) (q (q (q (q (w 0x30c116412b90ce 0x20a40d780ed021e 0x1b34339867710c6 0x4ac26584c70c0e) (w 0x23bc1b784370e16 0x21b41a8869706b6 0x1f3c43388690106 0x2bc4437408390c2)) (q (w 0x20e09682e10106 0x4ae18283710725 0x15da041c14f0105 0xf5c30084c10cc6) (w 0x171c354412d8b16 0x291c32e86d4845b 0x18045b2812d0aee 0x2a02096c3d70cf2))) (q (q (w 0x235c15a80d7133a 0xf6407f84bc85c3 0xed41fb470b8cfa 0x255e1b78a8c9227) (w 0xa4c145836f14fd 0x29fe29e854c948f 0x2a061a780dd1611 0x277a096c58b0259)) (q (w 0x1804523858b0c02 0x2bde24a8af695cf 0xe4a594c3c50971 0x1a6c35b4b3d86ba) (w 0x2d862ed86b69697 0x1c7a5b2c01d16b5 0x1d125b8c50109ee 0x2bf25b9c50109ee)))) (q (q (q (w 0x14c257ec8a30042 0xa2c1124b7588ce 0x1b2c4514b778526 0x5b41694b798b72) (w 0x16d45bc4b7b82e2 0xd6e1ad836e96f3 0x8a5becb730d81 0x1cba5bfc0dd01be)) (q (w 0x1d82397c3d107b2 0x2e0644c8021003a 0x235a5c1c4230a91 0xee41ff4b85892a) (w 0x2e2634786a8970f 0x7425bfc0d716fd 0x2e2e2be857704d6 0xfd22a1c5b70a85))) (q (q (w 0x1b625c6c3fd006e 0x35c2544b8f835e 0x2a9655282d49723 0xea25c9c1af03c1) (w 0x12541ec83e51722 0x9bc30b4b95970a 0x2b7e56f8955172f 0xfda5ccc43711dd)) (q (w 0x133c3514b9b80aa 0x28140ec8628973b 0x14143604b9f8a96 0x12e25d0c5eb0d1a) (w 0xeaa5d1c3d901fe 0xc4c3424ba5893a 0x20c5d4c66f174f 0x2eb630486cc9757)))))) (q (q (q (q (q (w 0xb525d7c3af14fd 0x1a025d8c0dd0696 0x2e3c4314bb38cd6 0x1a0c414866d11f2) (w 0x20c1898bab0612 0x23e64d482748613 0xc26041859f0611 0xe4c1a689a912ad)) (q (w 0x2a945ae82d2976b 0x2d7632a865b0d6e 0x2e7e29e85eb173d 0x21a45dbc68d13a1) (w 0x23ec5d588610612 0x1a1247dc0830626 0x23ec4368351155e 0x20c5d583130612))) (q (q (w 0x12545ca84b68613 0x59c0b482e691f7 0x2eae06e82d8972b 0xf3259bcb370a5d) (w 0x6d41734bb980a2 0x1c343718ab51777 0x10fc2b34bbd8e22 0x2cde59b8bbf8886)) (q (w 0x2f061cf83a50a91 0x14ba5e1c2a10ca5 0x6fc17d4bc58a06 0x2f2628f84b6978f) (w 0x2d4a5e5c2330309 0x17a42b44b538cea 0x1ab434586470daa 0x2f3e32486ac979b)))) (q (q (q (w 0x6825e8c4ff0a59 0x11c429c4bd38776 0x25602d809497ab 0x18a25ebc45707c5) (w 0x2ddc54d4bd98b7a 0x28ee51d8349150a 0x291a531c67b14c5 0x1aba5edc6730c02)) (q (w 0x15c5284bdd8b8e 0x2f7e2ea864494a3 0x2a141c9863311dd 0x2692319c9b30c12) (w 0x11ac2984be18a0a 0x29941b7839497c7 0x2d765ae8aae97cb 0x154e01f85530341))) (q (q (w 0xfe25e9c3bd17a5 0x26740d04be788c2 0xcc44674be985ae 0x2fb62a0855697d7) (w 0x1d62534c26f14d1 0x185a5f7c0df01ae 0x2acc536857108b6 0x19dc1b989b30c66)) (q (w 0x2a1c52045719482 0x74a319c1cd0c1e 0x8f41c94bf180be 0x1136226844e97e7) (w 0x40a227c53d1239 0x163c3434bf580b6 0x2fe63358ab297ef 0x74a48bc36d122d))))) (q (q (q (q (w 0x2ff617c8bfb84c2 0x191248bc9171319 0x57c54e4bff8906 0x2b6c0d98aca953b) (w 0x12fa565c2e905ca 0x138400e84711736 0x2e6e1ec84d9094e 0xb8a600c4830a71)) (q (w 0x234a601c16702d2 0x28fa602c3a30742 0x19a251fc3930256 0x5542984c078a82) (w 0xb5415a8b5a9813 0x3340874c0b85b6 0x194a607c155181b 0x30461d283a30546))) (q (q (w 0x25fa609c6090da1 0x13fc4d2497f82a2 0x305e0768c0c982b 0x216c33a80ed151d) (w 0x234c41d4c198d1a 0x2f062de8bc09837 0x183460ec3d30aed 0x18043654c1f8ce6)) (q (w 0xe844a84c218ce6 0xc8458b4c238746 0x2d42190c3a50746 0xe842594b178cf2) (w 0x7a42bc4c258746 0x30a628e86d0984f 0x5c1ce4c2b8c0e 0x30be23b8c2d8042)))) (q (q (q (w 0x25a2618c17d14fd 0x6724b4c3a5073e 0x19e44744c338486 0xe941d08aee91d3) (w 0x30be23f8c2e986b 0x12a261bc3bb0951 0x168c0fd4c3997a6 0x69c61dc2990622)) (q (w 0x30d453d88530fea 0x30f642183a115a2 0x1a5c61fc3550d6d 0x125461b45e18bc2) (w 0x236e15188da9883 0x1572621c5411291 0x115c25e4c458776 0x19bc25d4c478976))) (q (q (w 0x312e2cf8bb29893 0x25d2626c2a315f1 0x10c425449758b1e 0x211c61a87f48863) (w 0x313e2f48566986b 0x1a02617c84d185d 0x31322c4c66d0b12 0x125425b4c5186d2)) (q (w 0x12dc03084ba98a7 0xf7e1ef84b898ab 0x12f2353c6a70a91 0x14445294c5780be) (w 0x1b2c5cb86ce98b3 0x316e1dd8554972f 0x14b262ec29b0c85 0xa843344c5f828e))))))))) (q (q (q (q (q (q (q (q (w 0x30be00e8c2e98c3 0x211a474c49511d1 0x20ec61e8c6395ee 0x153460284e302ea) (w 0x151429a83a5073e 0x1944224c3d904a 0x210c07681470226 0x30b261ec825187a)) (q (w 0x174c5a54c2d803a 0x11dc4268c2e9697 0x28a46164c2f8856 0x14e427984af1076) (w 0x30f426c84e1185e 0x30be1d1884d0742 0x30d2616c84d1859 0x30da61ac5850b3a))) (q (q (w 0x15042ac4c3d8932 0x2bec5cd8c1a98cb 0x2bee1d1884d0742 0x13843318c3512b5) (w 0xeec57d8c3709c6 0x2bee6178825109a 0x214c5e084e310ad 0x2bee6178afb1086)) (q (w 0x1b425cdc4af1075 0x215a5e0c45308aa 0x13943d184e3138a 0x2bec40688250546) (w 0x19e41eb857e95f7 0x30be12285e49837 0x159a2c8c5910d0d 0x319e2f583a50742)))) (q (q (q (w 0x2e6a611cc23107d 0x26cc368867509e6 0x176c616836f0c0e 0xe8447784eb09ba) (w 0x2e6e1d1884d0f92 0x216c2778be10f45 0x2e6e57d883f1736 0xd5c40688db0f45)) (q (w 0x215c5cd833106a2 0x13cc60c48db904a 0x20ec0aa86ad0a5a 0x209457d883f180a) (w 0x14842768c2c9737 0x1ab260cc85b0a3e 0x1e8c60c80ed151e 0x20ec42d86751736))) (q (q (w 0x2e6e41288db180a 0x3441a086f10e49 0x3b40878a8f1822 0x30644ab8227029e) (w 0x1c42687c90f46 0x20ec42d8675001a 0x20fc5cd8321180a 0x1912003c82515f6)) (q (w 0x2a3c35485bb11f6 0xa4c298846101da 0x213429684f312ae 0x20fc602883b0cea) (w 0x1f2441288db15f6 0x5545cd833d101a 0x2bec41f885b000e 0x20fc46d88b911b6))))) (q (q (q (q (w 0x14c2003c82515f6 0x53c006c1151282 0xeec24a8c370186 0x20946028c351076) (w 0x318a068cafb107e 0x216c2968ae109e6 0x30b43d18abb02aa 0x13ac24a84dd09de)) (q (w 0x210c6028ad11076 0xe84003885301a2 0x1e4128afb107e 0x165c068c3bb07e9) (w 0x1902190c3d108e6 0x126c25d43419782 0x1c9633185548de3 0x20962ac8c330aa9))) (q (q (w 0x120c1ff48db8cc6 0x25060e381fe91f7 0x17f257dc67d0605 0x2fcc4774b9b84b2) (w 0x304628d86ca97e7 0x306624f811d0181 0x259a616c30705a9 0x7fa4b3c3070326)) (q (w 0xfda619c59300f2 0x231c1734c3580ee 0x12ec1f08ba498c7 0xb4a5d2c6790972) (w 0x23da634c1930566 0xa1c10048f7850a 0x19ec17d42878386 0x116402c83e298d7)))) (q (q (q (w 0x15da636c3f507fe 0x19ec4b64c6f8ce6 0xd841b3890092db 0x31ce01f819c98e3) (w 0x155c63ac555047e 0x15b412c81b698ef 0x15044274c798ace 0x126406b86e6909f)) (q (w 0x11c423d801c98f7 0x31fe46382e498fb 0x13bc3d94c8181ea 0x5c5c04c83819a) (w 0x5246064b819132 0x13b426f8b80990b 0x20f641e82c4990f 0x2f2633a849b1791))) (q (q (w 0x213a644c33b0d59 0xd5c35b484f8b0e 0x1ac2646c65d1917 0x323e19d82c30466) (w 0x12ca648c661146d 0x324e07d82e700a2 0xb9a64ac5bd0a95 0x2cc3aa4c9781ea)) (q (w 0x35c3aa4c9985aa 0x327606f87549937 0x2c0a5e3c371178d 0x1f6264fc7d50b7a) (w 0x165c2c287e5143a 0xf32650c16b02ce 0x15b42fb870f091e 0x162c39b87d90ad2)))))) (q (q (q (q (q (w 0x16f41d887e50e5a 0x1f54581854d0b8e 0x5a40b38ca10ca6 0x5ac0b2800b000a) (w 0x2e34687dd0f8a 0x24124eec0df13b9 0xddc17d490581fe 0x58c16b899d03da)) (q (w 0xc1c33b82b10fbe 0x1d540e28a4083db 0xac418381ed01ae 0x29f20f6c00b0fda) (w 0xac4651ca4100be 0x15444a28668994b 0xb5c4ce83310342 0x1d5406b849905aa))) (q (q (w 0x1fb433b82b1194a 0x7b618281ed0016 0xddc33b8a6b12c1 0x58c15880df133a) (w 0x2c3f688d90fbe 0x32620f6c1ed060a 0x7cc51f4551954a 0x58c1a88b470316)) (q (w 0xc1c0f687e90fbe 0x1f7c0b1857091b3 0xc140f687e90562 0x28ec58e89ce8ae3) (w 0x8243ef81630c3a 0x189429442098fd2 0x1bc18282090fca 0x2b3c0f1854b09fa)))) (q (q (q (w 0x1fb465087d50106 0x59c46c87b90ae2 0x7b4483816b02ca 0x82603781e28107) (w 0x2a743bc816502ce 0x23643dc87df02c6 0x1f440f687e9060a 0x27743aa40838106)) (q (w 0xbfc0e280d703db 0x7fa2b8c3070562 0x245a312c1910066 0x1540ff820105a2) (w 0x1f7c17986250eaa 0x236605983070106 0x236417d805f03d9 0xc1c15885710166))) (q (q (w 0xa6450e87e483db 0x18943aa80550402 0x5ac0b380b305ee 0x19dc3f683070106) (w 0x15c60f6867b0fb2 0x13f4312c1590a5d 0x121c24187790fa2 0x1f9414c863f08c2)) (q (w 0x15a42dd85e90bd6 0x23660b581671606 0x19dc3f680830326 0x19ec3ec867d0f9a) (w 0xdc448c41ed83da 0x58c0f682d313a6 0x15c418382b10fbe 0x1d540c881fa83db))))) (q (q (q (q (w 0x29bc17d80fd04c6 0xc1c4828083037e 0x27722b8c2b10cfa 0x258618389178562) (w 0xac43ef816313a9 0x1fb24e7c1ed060e 0x29043e687d911b2 0xdc40df857118d6)) (q (w 0xc1c0f68967139e 0x1fa20f6c0830562 0x15c61988b3b119e 0x19dc3f682b105aa) (w 0x1fb4288892e91b3 0x12c24e7c35d06f2 0x120c31f49d589e6 0x2afc2dd85bd0fca))) (q (q (w 0xbec0e682610fb2 0x59459d83710fd2 0x1f443ea8a690106 0x3f43aa8a670612) (w 0x236453787cd01fe 0x27760f687b90562 0x1f9250bc1cd142d 0x5543588bb50c42)) (q (w 0x1f7c0b18a390fa2 0x15c43f64a1d84e6 0xd3c3f48799143a 0xac416a83311676) (w 0x78c0378779159e 0x1ee40b5856902ca 0x99c0b388d903da 0x15c64e782fa84cf)))) (q (q (q (w 0x15c40e682670fb1 0x236453780e30562 0xdc417d426793ba 0x15c6158867b039a) (w 0xdc417d81cb1939 0x99c53780b30562 0x17a45fa827091b3 0x2cc567856904e6)) (q (w 0x99c0b5816705ea 0x7b43dc85710fb2 0xbe217ac8d90cfa 0x326a17ac2f506e2) (w 0x99c17a81cb01be 0x5243cc4267860a 0x2c24061810f1762 0x274c18280e30562))) (q (q (w 0xbd60b182670fbe 0x1f522b8c8eb0961 0xffc1d783bb0a9a 0x2366242816b02ca) (w 0x1b141ae8c5f0721 0x7b43dc8acf04e6 0x99c3ef89d3060a 0x23ae53e87ed02c6)) (q (w 0x192425881070a59 0x23643e884fd11d6 0x20c17a8a7d0fda 0x78c037877900ca) (w 0x7b43dc816502ce 0xc0407f8550820f 0x1f6217ac22506da 0x66417a45518ad2))))))) (q (q (q (q (q (q (w 0x58c18289d315c6 0x19f413382b10fbe 0xebc24283fe84cf 0x1f54184854d0fa2) (w 0x1de408387cd04ce 0x59c0f1806500de 0x1ee4041816b02ca 0x29ec3ec408383da)) (q (w 0xff40b383c507ae 0x7b60378114820f 0x5c00e80210ea9 0xbd62798af684cf) (w 0x20c3e080ed1729 0x5a40b38c968107 0x1f6633989b28eab 0x15045a848d98c02))) (q (q (w 0x273e56787b891d7 0x27762f484f30da1 0x287634684fd0d81 0xb8251cc31311e5) (w 0xd1463442e18932 0x54c08a4a3f8622 0x274c1b78a2094d7 0xec2510cbe514ca)) (q (w 0x142a6854b0b8e 0x30da002c16b02ca 0x137c1334a65891a 0x1c3c21e87df09da) (w 0x2c0c2e380050e5a 0x1f743e28a650faa 0x30c0b58653091e 0x5a416380cd0f32)))) (q (q (q (w 0x1604187bd02ca 0x1b3a133c14f17a1 0xdcc33b84b109e6 0x1a2c3aa87c101de) (w 0x1434687ed0c92 0x1d560c68202800b 0x318a3e2c42d0aa9 0xadc17d47dd81ea)) (q (w 0x5940b482c694cb 0xe4a537c0830f7a 0xcc41614a9d8662 0x18245424acf872e) (w 0x2c7627e852c9607 0x14ba5a8c4fd0505 0x19ec50b4b95829e 0x13cc230852e942f))) (q (q (w 0x33427787989763 0x2ed60b28169058e 0x20c3de80050fd2 0x19dc1b989b2800b) (w 0x12d4517857097cb 0xbe417d80e30cca 0x2a4a517c4fd0cf6 0x2ed43de4bf58b3e)) (q (w 0x122429c4bb58106 0x1fa65da87e898d3 0xb0c19e84e50f31 0x1ef43f4816902ca) (w 0x300c3e04bb58106 0xe5c1cd835d0616 0x41c3ea4c978532 0x121c00287cd186e))))) (q (q (q (q (w 0x19403787790016 0x5ac329848d1666 0x2cf2005c1690d1a 0x14143e088ad0616) (w 0x2c3dc82990db2 0x594161833102ce 0x20c3de8bb50fa2 0x29bc06181690fd2)) (q (w 0x325c13989ce8017 0xb0c1ae8331072e 0x1ef40b281691806 0x2ddc56741078106) (w 0x1f7c0b181690d3e 0xdcc04187bd02ca 0x2c3f681070f82 0x17a430085508fa3))) (q (q (w 0xdcc3e885518d9a 0x5ac0b381070f82 0x1f3400587ed0cea 0x59c2a84107800a) (w 0x2c3f6867502d6 0x1f020b5c0050f9a 0x5a40b383730f06 0xc2c10487b88aa3)) (q (w 0x1f0416183310726 0x5940b481670f06 0x56c3bc80830f7a 0x1a7c5bb894b0f32) (w 0x1fb4083855102d6 0x1f7c0b181690016 0x1fa404187bd02ca 0x1f9461b8c9e8017)))) (q (q (q (w 0x1f3424a87e90016 0x1653780c3000a 0x1d1a005c7370e59 0xe9429f4083874a) (w 0x58e24a8c48820f 0xa1a0b2c67d1209 0x7c17041678b1a 0x5ae1828a6082d3)) (q (w 0x2b9a104c01110a9 0x19d456f42878ce6 0xe9633d863285c3 0x14fe2bd86570afd) (w 0xa1a104c0750411 0xde41d24287882a 0xe9605989f686f3 0x19f425e89331425))) (q (q (w 0x62c5a3455193f2 0x140658ac68af7 0x18ce0108b648aff 0xc74056875112b1) (w 0x78416382c3049e 0x6bc151895305ce 0x8ac1614737800a 0x6bc151873703c2)) (q (w 0x1cdc01382c68e6f 0x78c16e80070546 0x1d1e0be853d035e 0x1de63a287310761) (w 0xb1a3ccc0830ca5 0x1a40f147b98306 0xa5432247bd8362 0x6bc17342958bb6)))))) (q (q (q (q (q (w 0x1f360d78c628f83 0x1f4624880e90965 0xb940d9831d1779 0x2b523eac00505ce) (w 0x123c24886c10dca 0xb8a3efc0050c92 0x15a218fc31d063e 0x93e129824f132a)) (q (w 0x5023f2c0f50221 0x19dc3344141910a 0x2bd23f6c6970fd3 0x1408a8113015a) (w 0x241607484b090ab 0x24ce07b82ab05cd 0x21ba4a5c1570a61 0x2afa4acc50509fe))) (q (q (w 0x256429649958b7a 0x14441b4892e939f 0x2594515492f81f2 0x5443bb49658b7a) (w 0x16d44f741518296 0x1dea4f7c6730b02 0x1e4400e80170042 0x93412c862a93ef)) (q (w 0xc2c0e38a40849b 0x1d0626287409427 0x12e2530c2b11859 0x27d2537c05500b2) (w 0xba2563c67907ae 0x30d2567c36901f2 0x141c3604ad5877a 0x14442b84adf8d26)))) (q (q (q (w 0x14242584ae781de 0x230c3614b3381de 0x2d9639f83ce967b 0x14283850d1201) (w 0x45e0028116976b 0x2102505c0051415 0x145584841800a 0x1b5e00286d69563)) (q (w 0x1b6a007c005001d 0x1437246db800a 0x1b7600286dc8dcb 0x1c42371c0050dc5) (w 0x143894711800a 0x1c36002870c8e27 0x1c22370c0050dc1 0x141084709800a))) (q (q (w 0x2c1e0028b068423 0xc8a480c0051201 0x1458f4323800a 0x2bd60028af4963f) (w 0x2ad2379c0050de5 0x145de4ab5800a 0x2b2e0028aca977b 0x20f2601c00518e1)) (q (w 0x132c2914005800a 0x30b654987f8907b 0x6ea61ac66d105d 0x218a624c6e30e0a) (w 0x23aa621c8611886 0x1b8c38848eb8b0a 0x1da636e876898e3 0x15040e385870af1))))) (q (q (q (q (w 0x21840be87f8992f 0x90c11c863e9933 0x1c436b86e88c7f 0x61c37186fc8dd3) (w 0x1c3438081b69937 0x19ac33688948e03 0x5c00e8774993b 0x103264fc8770042)) (q (w 0x56c1cb4ca18dca 0xb9c3278568994b 0x19f407e84ba994f 0x5f41634ca9893a) (w 0x2c0e58189b29957 0x32b6100803503f5 0x326a4c7c16f131d 0x326e16182c5005a))) (q (q (w 0x192c34682c51045 0x11043134caf8d5a 0x2632658c5f10d82 0x13d43a24cb3860e) (w 0x1a3445f4cb589f6 0x32de07a82e4917f 0x144465cc0ef0961 0x16d4241863a9977)) (q (w 0x16e435b4cbd8b66 0x69c2c04cbf8b66 0x325e33d8c969983 0x16dc2d9858518b5) (w 0x228c4ac88ac9987 0x3316255835d06e6 0x3314663c8cb1065 0xa7444c4cc586ba)))) (q (q (q (w 0x38c4744cc98f22 0x228a665c2a305ca 0x327c1ae83731396 0x272e20f84150836) (w 0x131c4e58ccb1065 0x106c64f835d198a 0x32fc44f841f082a 0x29cc1bd49cb86fe)) (q (w 0xdcc52688a286f7 0x12ac663886706ba 0x2f41bd4a7386ba 0xaee111821f0576) (w 0xbc44518b670975 0x125433482bb06e6 0x16e453984c70cf2 0x16dc20f841b082a))) (q (q (w 0x227c4e582bd06ba 0x1cb215dc37f197e 0xac59f82590dc2 0x79c2a7862d0c52) (w 0x2a7c19d833512ba 0x2a52178c17d0b7a 0xdfc65f437b8cf6 0xa8465b88329397)) (q (w 0x309a539c2d3131a 0x2a562db85b503e6 0x309e2bc80630aed 0x12a45ad8a950aa6) (w 0xb5432d8667056a 0x16dc2da821905b6 0x16dc2da8c26996f 0xd740d382e2984f)))))))) (q (q (q (q (q (q (q (w 0xf845398866998b 0x29cc662858094e7 0x16d432d82a10596 0x682165c35d0b6e) (w 0x86454a8c270b0a 0x1e4414b81a094e7 0x3d408781531986 0xb4c539867910ce)) (q (w 0x1cac06182190596 0x3743d880d701be 0x206c1c1837f196e 0x28342c042cb8576) (w 0x20cc158867b039e 0x37c06b872b0596 0xe0c2db85b5196e 0xaee15d881b06fe))) (q (q (w 0xb2e3a2873b079d 0x502395c65b1549 0x32fc44f4a7382fa 0xb1c2ab8a72952b) (w 0x107c20d84150542 0x2682539c5b70b66 0x1bc66449a1835e 0x200c0f982d2984f)) (q (w 0x2be44d0881b0542 0xdfc1c1835d189a 0xdcc41982bb111e 0x32de2828c9e83e7) (w 0x226427986390a72 0xe1c1ae88bf115a 0x223c20a841b083e 0x292c0f988a30576)))) (q (q (q (w 0x7ce1bf85b30b72 0x5d447885c50a95 0x19403581ff1596 0x27dc44c814d0226) (w 0x69c0da82970532 0xba440d864f1006 0x3b46268af91342 0x88c10f83731066)) (q (w 0xe0c1ae884d0b52 0x223c20a841b083e 0x272c44f81f30576 0x1414600887683e7) (w 0x22b427988bf1132 0xe1c1ae81f31146 0x272c44f82bb111e 0x16dc2d98c5a83e7))) (q (q (w 0xdfe0d781e48577 0x44a1c1c50b1415 0x165c2aa4639829a 0xeec2db85b31397) (w 0x6bc17d88329497 0xeec2ad4acb834e 0x16cc0f0817518b7 0x17ac5734cc58b6e)) (q (w 0x1d2e3a5846c998f 0x15ba504c66f1411 0x16cc62d4ccb9652 0x2e4c4194ccd8b6e) (w 0x16e436686771727 0x1b745be4ccf8b6a 0x6c4064864b08ca 0x78416482c30c56))))) (q (q (q (q (w 0x6742718025193e 0xd4419887b11036 0x105410c8cbf06ae 0x21342d4841f0836) (w 0x2df62f581751006 0x18ac27984610a71 0x1a3444c815f0d82 0x2e8464f4cd1913e)) (q (w 0x17ac5be889f19a2 0x33340ba8ccf1146 0x107c20d841504e6 0x87c10c829f03e6) (w 0x200c4428a4b1132 0x2df62e289009497 0x3d45d0c1af12f5 0x333e0d787dc999b))) (q (q (w 0x19dc27988671066 0x200c36686d10cea 0x33462dc85b503e6 0x2bd2669c36905d1) (w 0x169c5398cd5818e 0x1e4433e829d1596 0x1cdc213806f1066 0x1ef42a581e703c2)) (q (w 0x67c618817d037a 0x86413983091036 0x157c0f9884d0b52 0x131c401853d0a8a) (w 0x19fc20a841b083e 0xf1457047379496 0x121444c85a707fa 0x1940378791053a)))) (q (q (q (w 0x292c2a288030abe 0x2b2a539ccd11146 0x20ca565c67d0562 0x5f440d8acb06fe) (w 0x29ca565c1e703ca 0x21dc5658a738cfe 0x200c0f982730e6e 0x105420d841f098e)) (q (w 0xc1440d47379496 0xdfc0f3883302fa 0x292c401827314e6 0x18ac1e28be694e7) (w 0x22642d385eb15c2 0x1940378791053a 0x5f461883af03ce 0x29cc64f83091036))) (q (q (w 0x200c2a2855f04e6 0x106c20f8cd11146 0x1cdc525867f082a 0x29ce0d7895c8e6f) (w 0xc3418988331036 0x2b2e4018a4b04e6 0x2f9e17d8bf105f9 0x106c20f8903098d)) (q (w 0x1cdc44d8acb082a 0x227c5008cbe8e6f 0x1bc0f2489b843e 0x309a65fc1af1597) (w 0x9cc55f81e70b7a 0xbea613c8031496 0x2fc6158830117e2 0x228c567c1af159d)))))) (q (q (q (q (q (w 0x200c419873719a2 0xcc44678a0099af 0x227a395c21f0e56 0x6845a382d317d6) (w 0x335c1588bf10e56 0x157c0f9821f0432 0x33444518a4b0a8a 0xb1c2488af48e57)) (q (w 0x38c28888c70962 0x7840d381b105f2 0x9cc6188abf084e 0x1cdc66888a303e6) (w 0x206c4018a4b02fa 0x206c0be8b930e56 0x200c52582730e56 0x5f46138a948e57))) (q (q (w 0x292c39583891006 0x6bc50d8cc88e6f 0x206c1828833197e 0x3344451872b0e6e) (w 0x1cae13988031496 0x318c25a85650c51 0x286e1af88ca8e6f 0x1cb443388330dc2)) (q (w 0x1b3459f86750cee 0x18b40c181810bde 0x16f42a585490c52 0x16e42da853d0b52) (w 0xb1406687b09497 0xcc41ab82a3152b 0x26cc33b86b71066 0x16d42d98a4b113e)))) (q (q (q (w 0x138c43b4a4b8b72 0x22641398a4a967f 0x292e0f9872b0532 0x219c41980f50e6d) (w 0x1b4433a867709e6 0x206c44d85bd0d9a 0xa6444c82731496 0x16e42da81f30e56)) (q (w 0xaee2ce82ba8e6f 0x1cdc3958a4b910a 0x18ac2358b3e8e6f 0x106c14b89f704e6) (w 0x227c2f58415083e 0x228c39582991132 0x16f452549f78e6e 0x19f43344a4b94ee))) (q (q (w 0xac42db85b9092a 0x1cdc52588a29727 0x9cc39582991132 0xcc4515472b93ee) (w 0x19cc36647378d1a 0x219c497883293ef 0x27dc45185b7162e 0x16d40f9872b111e)) (q (w 0x247444f4a4b8b72 0x330c27183af0282 0x794326806507fe 0x57c29c84f3095e) (w 0xf14401829f090a 0x15e42bb81a7038e 0x32f444c8a4b0cf6 0x219c10f821904e6))))) (q (q (q (q (w 0x223c2da85b7162e 0x105420d841f0e56 0x206c4ae81409497 0x12d407183011986) (w 0x69c0e383c51006 0x9cc33d85790aee 0x13f420f841b082a 0x16e40f989f71146)) (q (w 0x16d42db8b1710ce 0x14fa613c72b111e 0x12d40d38cbd878a 0x309c41980f518c6) (w 0x219c5258c9f09fa 0x106c20f85b7162e 0x223c4fb88a3082a 0x16e42da81f30e56))) (q (q (w 0x2c5e0d386d89497 0x2d92613c3091035 0x297444f4b658dca 0x24bc4334cbf89c6) (w 0x27dc45183d71993 0x16d40f9872b111e 0x1602668c8330b72 0x16dc2da8679162e)) (q (w 0x223c4fb88a31992 0x16e42da81f30e56 0x2ae258bccd11066 0x223c2db85b50cf2) (w 0x1cdc44f4ab98e56 0x206c5a38305131a 0x1cde0f0895d02ea 0x1adc40d82f1113d)))) (q (q (q (w 0x69c5178389060a 0x16cc2d482730e6e 0x1cac44789f71146 0x5042dc85b503e6) (w 0x162c2c288031132 0x107c20d84150b26 0x206a178c72b111e 0x16140a0830912ba)) (q (w 0x2ae40d381ef1006 0x105413982f1098e 0x1cac447841f0836 0x226439b814085e3) (w 0x7bc401858b0b0a 0x106c20a8273034e 0x223c4fb88a3083e 0x16e42da81f30e56))) (q (q (w 0x1f7c2df8cbe83df 0x13cc25a84af01e6 0x219c0a08539037a 0x10541eb858507d2) (w 0x21342d4841f0836 0x226414f815f078a 0x21dc10f821904e6 0x16dc0f7858105e2)) (q (w 0x223c4fb88a30cf6 0x16e42da81f30e56 0x1cac447858b1006 0x292c2c98b171496) (w 0x22120f7c72b111e 0x31cc2aa41f39986 0xf0c2ad42f18aae 0x106e07b84b0882b))))))) (q (q (q (q (q (q (w 0xdea20fc05f03a1 0x234a1bdc5b70b6a 0x12ea395c0f515ca 0x146c36a4737923e) (w 0xbea3efc5b50b72 0xb40c2491f8562 0x8c411a854a945f 0x16e433a8c109497)) (q (w 0xa9c5584ab98b6a 0x1b9439f4ae5854a 0x3ec50a4b17879a 0x1bec3864a158792) (w 0x18c62b4c11830a 0x31ce389876e98af 0x1aaa661c17d157d 0x14144f34cc98d1a))) (q (q (w 0x335e28288a299a3 0x33662e085bf1201 0x16cc2da858b0c79 0xd5c54a4cdb83de) (w 0x19dc4d34a958662 0x18f24d3c5b50b72 0x7bc2d985b50b46 0x5f407a8c2699bb)) (q (w 0x1bc0ac81e30226 0x165c24388850f22 0x16d40f7863d0c82 0x337440181af0b66) (w 0x336c44789a71066 0x309c2418876984f 0x7bc2d985b50c82 0x336e0638bbc984f)))) (q (q (q (w 0x12e44334cdd819e 0x14bc07184f309fa 0x1e4403781590226 0x168c1f484871006) (w 0x16d432084610c7a 0x228c43b81ef0b66 0x2d9a1f4c899184e 0x120c1f4479186ba)) (q (w 0x7bc2d985b50c82 0xc145f843e99132 0x15345e585489133 0x6c41e48a7a96cf) (w 0x138c5db889e8363 0x2afa5e5c3e910ee 0x7ca0ecca0503b2 0x22fa5e5c88f1796))) (q (q (w 0x1a345e589e7027e 0xfa443b84e3113e 0x23ae33c88ea9797 0x309e2da850d10ce) (w 0x337e22085f10c55 0x7ce1f485bd03e5 0x1a344f3888f0d52 0x33861f484e3113e)) (q (w 0x17ac0f9c1f3111d 0x142c4804ce387d2 0x339e42685a919cb 0xc7467382551989) (w 0x22146718a89119e 0x227c2de85c50b86 0x21dc6708cdf09c6 0x1a3435483e91006))))) (q (q (q (q (w 0x331643b84e3113e 0x21dc27188cf113d 0x337c18e8ce499bf 0x9ec13b884d0b52) (w 0x2a2434686c10b86 0x138c44f8cc50c42 0x337e40183e910ee 0x15bc61b81dd1631)) (q (w 0x309c433888f092a 0x1b0466f850d088a 0x1a342de8621110a 0xfa443b84e3113e) (w 0x32fc4018bcb198a 0x6b436e462190ee 0x322c3d84bcb8e1a 0x309e2d985b902aa))) (q (q (w 0x1884282889f0a5a 0xfa44f381f29917 0x223a0f9c5050d1a 0x7cc3544cbf95ee) (w 0x7ce3108c8b0d1a 0x223a310c6750fbd 0x318c1ae81af13ee 0x219c41980f51902)) (q (w 0x16d42dc8ab9134e 0x1f7e0f988a31006 0x322e17481af111d 0x1b423efc7df10ed) (w 0x228c2da8cc586ba 0x337e3ef84f303e6 0x20cc33980f51915 0x2ae44d386cb10ce)))) (q (q (q (w 0x228c2da85b919be 0x200c3ef84f303e6 0x200e14187df90ee 0x322e07480f30dc9) (w 0x13fc433867516f1 0x7cc451880309e6 0xcd435541f38fbe 0x2cfc44f47df8d22)) (q (w 0x2cfe11589009007 0x228a1bdc59306f5 0xdec4478a53134e 0xdee1f4880303e6) (w 0x279c44785930a7d 0x69c0f983e90b6a 0xc43ea4cdf8c92 0x24742a586290456))) (q (q (w 0x159444285bd1456 0x228c4f7888f0576 0x1924326849119be 0x12c446381a7078a) (w 0x20cc07a8c63096a 0x88c3f1821906f6 0x7cc42685b70b52 0x200a10cc3e91006)) (q (w 0x228c1bd8833115e 0x219c43b835d0c42 0x318417242bb8432 0x16e424a894301c6) (w 0x146c33a85b78b6e 0x200c43b88ad1146 0xdec419821910ce 0x228a10cc2830576)))))) (q (q (q (q (q (w 0x5243d842bb8a22 0x300c55a82e486f7 0x140442685a916e6 0x1244dd45018432) (w 0x8623eac0f50096 0x269c66b47e389fe 0xa428049ef8432 0x45412d84650672)) (q (w 0x33427b85311276 0x13bc47787b11146 0x27bc41982a3152a 0x200c613889b1036) (w 0x227c10c83e90b66 0x22140ba89648a03 0x29844b382d70662 0x14040f983070562))) (q (q (w 0x1c2437f45b387d2 0xe6c1a7837a8f63 0x7cc0f781470622 0xdee077810e83df) (w 0x16ce2d988038186 0x23c2442c5110431 0xb5c46183311456 0x1b4432d835d05aa)) (q (w 0x30c44288a316f2 0x16cc41980f5021e 0x16d440d81ef0622 0x13cc0f98223043e) (w 0xfa428088670432 0x8644d382ba83df 0x170c35441f390ce 0x87c1968c02843f)))) (q (q (q (w 0x16a4346850d0a0e 0xfa42808219109a 0x1b4445142239196 0x20cc465835d0446) (w 0x86427985b503e6 0x223a0f7c1ef10ce 0xda445f85b70cf2 0x8642798b931066)) (q (w 0x7ce0f783e90a02 0x20ca111cb9303dd 0x18841ae82230b6e 0x13cc0f988a30cea) (w 0x7ce0f788770432 0x2402111c7b10375 0x16a41b58363043e 0x140434683e9109a))) (q (q (w 0xaee10c850b0a26 0x13cc15d88bf197d 0xcb428083e90432 0x7bc1f485010d1a) (w 0x228a0f9c1f31036 0x21dc0f781f31572 0x7bc282821883df 0x7be3f181ee83e7)) (q (w 0x7bc43386750d95 0x16d42dc81f31146 0x15720f7c21909e6 0xba20f9c3ed07ce) (w 0x12243204219834e 0x279c32385688577 0x6d450a43e98bd6 0x95412e85688a03))))) (q (q (q (q (w 0x16ce23083f68b53 0x16d603480f30221 0xf3c025805103c9 0x112c220862a8b6f) (w 0x18862238a268b73 0x2a223d8c50d095e 0x1440f147e386ba 0x20ce34886aa9037)) (q (w 0x1c9a426c627112d 0xfd2108c3430422 0x219e2c587278906 0x249243bc55f0b4d) (w 0x20da442c3e914ea 0x15f2447c8ab14fa 0x5bc112489b839e 0xbf417f836d06e2))) (q (q (w 0x16bc329489f83de 0x111c31348a38b62 0x297444e48f1887e 0x1a5458049678b56) (w 0xa8c0bb88ba934f 0xc7436248bb82fa 0x150463749ef8d2a 0xc0a50ac5830c02)) (q (w 0x9dc3864a618cee 0xdcc5304a7584f6 0xc961928652952b 0x192c35442e385c6) (w 0x206e025881a9573 0x2c0633b83731565 0x2dce0b8816f05f5 0xce60bb83390591)))) (q (q (q (w 0xb940d786bd0f31 0xdcc367479985ce 0x2d1c4094b798cee 0x15525c9c87d1056) (w 0x3dc56c4c038b06 0x2b660d783ce81ef 0x2554300860d1701 0x15046014c278ce6)) (q (w 0xdbe0f7836e9807 0x23fa112c1ef0449 0x7bc3e348ff83de 0x1e160f787848f8f) (w 0xd2a4c1c1ef1305 0x7bc4ad434b83de 0x274e0f789d292b7 0x25ca501c1ef1405))) (q (q (w 0x7bc511497383de 0x5ae0f7816a9447 0x2a121bbc1ef06ed 0x7bc4f14a8583de) (w 0x21760f7885c93c7 0x2a6200bc1ef002d 0x7bc4f24a9983de 0xa460f7829093cb)) (q (w 0x8200ec1ef0039 0x7bc428402183de 0x291e0f78a4690a3 0x2dda4abc1ef12ad) (w 0x7bc5104b7783de 0xd6e0f7835a9443 0x28ea5edc1ef17b5 0x7bc3974a3b83de)))))))))) (q (q (q (w 0x23de0f788f68e5f 0x18ca630c1ef18f9 0x7bc4c7463383de 0x7be0f78b02931f) (w 0x194a171c2a905c5 0x2c4c44e42df85be 0x62611981889607 0x189c2ff82770c59)) (q (w 0xdcc51b8be698fb 0x1e9251bc2b10cee 0x283c3584cbf802e 0x9545444a0f9552) (w 0x1b843904cd784b2 0x5c01087708e43 0x3386010875c99bf 0x11ec2388c61002e))) (w 0x19c7 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,1491011),(5,2679109),(6,1044942872199299092),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(65,224307217989731),(74,113261375840399),(104,127558718456006),(105,846777897163399315),(108,6936804533563372576901),(123,47832917008403),(131,216060880781411),(139,262466865186185465618499870747),(149,846777347407741103),(150,9408924972110560551080),(160,1026940575633997924),(168,85771571437601),(177,136904097587350),(178,7932928714643804070023),(179,8892371076208741654664),(180,101167217836179),(181,1085468127658262688),(194,10773132750418941878276),(195,10773348923201055662084),(196,10773389486384832880644),(206,810742502202318980),(207,1026919682631073957),(208,1026915284316102788),(209,1026919682362613892),(210,1026919682631049348),(213,508963389318750249),(216,463926292795170823),(219,10846928735012546469894),(220,10847144912193109426215),(221,10847144907794660253702),(222,55528558764037),(232,819750800968704134),(233,1035923583082487942),(234,1035927981531652230),(236,4058770141607484596265),(246,22542136016913),(247,77078356160951919157158050),(249,1062975419496824969),(260,8523422683936004055175),(264,37480611392548597035008028),(268,91813382119446),(271,68727664943181),(273,262474118076930293647676858374),(274,102266259734690),(278,68727664844877),(294,62127776063527),(295,463901001477644326),(296,220702222412103702),(299,30239925592079),(301,30240126828564),(307,794711),(314,9408924967160140701858),(321,794718),(323,1148550411634450594),(328,102266460979345),(330,9335137996364538290321),(343,973057746731738307766518186002),(349,8892402629996791070865),(357,262474119257666047147430658054),(367,4501446951832817950759),(368,77078356133924276226678990),(369,441397847418920998),(376,71335183677961894102401192),(378,15503908959),(380,855785096552431766),(384,1107989974220185750),(388,1026920227353051177),(391,16711606441),(399,33539064520742),(400,132506520838351),(401,262462330902642123870004674578),(402,441397847687389234),(405,1108009767241474203),(406,563017031214342189),(412,238715522013962260),(416,77077913403062605470744752),(421,851279847053607069),(428,68727060865084),(429,9408979020801566482594),(439,140200551743650),(443,1148522920622260386),(444,1148544910922014895),(445,5838733332),(447,463901001410486280),(449,314470321470438058718614994988),(462,80273342496835),(466,1108003719121903763),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(472,178125984538628),(473,178127595151364),(485,1468229559387799623),(486,1468220762757849094),(487,1468229558850871302),(495,999917328668999815),(497,1035945575865442438),(500,572019281996005414),(518,15053020595190753755202),(520,923326993851793540),(522,1062975421308764293),(523,932334193106534532),(525,423386199232012307),(526,986377388634980484),(527,819750800968704151),(528,119860593524899),(536,14094540948),(538,887303695062114436),(550,38387453479846891496267846),(551,563012082741321796),(585,1769964137351897106),(604,122060220711062),(607,123709488226454),(611,981902380337037398),(640,56630687752199),(671,1071984270166769830),(673,15436906723),(680,532374065510010513126495125558),(681,1049447026616762533),(693,9298167939327006572692),(696,572017632124526614),(701,1139511323186798761),(703,1823994134915096582),(708,16712081639),(712,1121531562649125033),(724,56631426015279),(729,108864805601361),(730,47831507435527),(731,12027736546106338050089),(732,62128782958640),(742,2271899778577775274351287710793772),(743,13429788193594314162220),(744,13429788191944442740780),(751,9335097462319832735940),(752,140204712960173),(753,1080994217999302828),(754,1135039063399170220),(755,1135037413527748780),(765,13503521126143398363182),(766,13503584177088541343790),(767,13503584176538181550126),(777,1144046262788341966),(778,1144046262788341934),(779,1080995317645164718),(780,1144046262788145326),(781,1144045712428351662),(784,572025878461669447),(785,14094467093),(786,53332622835729),(793,981897982156251301),(796,1476534280),(799,8892402627796626940069),(849,1144052860663316666),(851,4612240016713468903485),(872,140203706269886),(873,1035927976699158551),(875,1751936540138848260),(876,8523276326),(877,1769950938648330244),(878,1787965337157812228),(879,103366442475687),(880,1751958533056086060),(881,1823994134176776196),(882,1842008532686258180),(883,7748447747163028619411),(884,19948751844240868136501252),(885,3318025),(886,68726255394893),(888,1108007568822427798),(889,19949194611137382822494212),(891,3318043),(893,3252517),(896,262460819745340580137078677510),(897,3285287),(899,3350823),(900,1769972931565568044),(901,118211594346631),(902,1783483730447679532),(903,14352044320389790793794),(904,1819512527466643500),(905,1842030525603495980),(909,3350833),(910,14499618272979467206722),(911,14942340130748496445506),(912,32038784983802034472189980),(913,1148557009375166637),(914,1062977070777917636),(915,1085495068646228164),(917,47833453936695),(919,8043748802220791185540),(920,3252549),(921,3318085),(923,74357129229043508522041494),(925,3252551),(926,3318087),(928,1801492083522560018),(929,1837518131762454546),(930,14610298737421724516418),(931,3911173669917072728105),(932,74357830281905344559374511),(933,262472305868950137102397882384),(934,69826370846779),(936,56631425687559),(938,70124486732196270763475077),(939,80273342496875),(940,756685010740740136),(941,1026900988382969956),(942,1134987379439861884),(943,1143994578694602878),(944,1080944183911415920),(948,1652857348336697348),(949,963850593599782998),(952,819735405523927094),(953,1035908187637710950),(954,1008886589873487968),(956,32039854985043497856811012),(957,657604719426961424),(961,3691397158),(962,8523251547150365327510),(968,122608365330557),(972,8275537585286510760625446454632470),(978,810728206269186100),(984,572025877991931983),(988,454892702778163205),(990,56627600588807),(992,463901001544704022),(994,8560320698774741164228),(995,9408978987815210918053),(997,54429382639636),(998,3800452665381587591190),(1000,5839044627),(1002,47832446869511),(1004,1148557009174192318),(1006,51682885427238),(1007,68726724976693),(1009,105011884302446),(1010,47832446959624),(1012,9408965501757622247602),(1014,9408979012556504359090),(1019,486444288650321940),(1025,9999933472),(1031,486444289657053225),(1037,39035414544391),(1042,70126147164355531113824388),(1043,454900949786730537),(1049,68726724984891),(1054,123160269340878),(1056,2150098844208105591415721020260358),(1058,132506520920200),(1060,8560329705973257527462),(1062,1080924390957080656),(1063,1040457421293019305),(1064,1148541615004549255),(1066,342311506978865158),(1068,69824827285557),(1070,77075810226508334890238102),(1075,1085494518890414276),(1083,9150666052578913353831),(1090,55617339886213690410459230),(1095,9297974247153996890166),(1100,74357424264358147300638888),(1101,74357498236005667501957255),(1103,9076626847213796294806),(1105,7181320242),(1110,69827377741886),(1111,69827377741879),(1112,6383316631413488566420),(1113,69825297276990),(1114,6510272582),(1115,1148536116574019782),(1116,69827377766455),(1117,172881056005563541084963187352185109266436),(1118,1071984270166614182),(1119,572025879736934462),(1120,140203706269907),(1121,67624126308374),(1122,572008833883758614),(1123,51682885394454),(1124,34088551882774),(1125,47832917008437),(1126,1148539965200285846),(1127,8523849788),(1128,6936791021115222950025),(1129,47834259308599),(1130,14094073989),(1131,14094344325),(1132,1148557009375518910),(1133,70126147096801536703266948),(1134,60480052568134),(1135,136901546721392),(1136,13540387581146570522690),(1137,16711614633),(1138,1062975421309026473),(1139,9076843046387410722982),(1140,15503909014),(1141,130857387729111),(1142,1085471976418902185),(1143,140204713017532),(1144,62129655373895),(1145,16712081592),(1146,1112492474403037332),(1147,102266461036706),(1148,77077913155334386374942752),(1149,1085495068646211720),(1150,136904768422071),(1151,1013424278723928224),(1152,262470492037476332793191841836),(1153,16711868600),(1154,51682885648403),(1155,16711606453),(1156,1085491218543353992),(1157,103366442524819),(1158,896315842521899142),(1159,968383332164452484),(1160,9408695262688423854230),(1161,114362968227976),(1162,9408924974859943280809),(1163,828762948898201733),(1164,7010591510958125162646),(1165,1044936279962443912),(1166,563012082607079492),(1167,9076653869361651949734),(1168,9408668240540568174742),(1169,17114800312),(1170,572019281996005438),(1171,8855473082259450224692),(1172,1144045712428294318),(1173,8892402627796627202245),(1174,72846562326915467196104877),(1175,8523538487),(1176,7932928714643804045462),(1177,47832447107091),(1178,1085468676608802952),(1179,98409981984790),(1180,68727664451613),(1181,32989040254996),(1182,562980193548083220),(1183,1108009767845642418),(1184,70126220762173494038659208),(1185,135254830145686),(1186,16845348924),(1187,454896551270432809),(1188,127558718603428),(1189,53331682893841),(1190,8389099571),(1191,105007051849766),(1192,572010484829143110),(1193,34088551882790),(1194,1148557009711120606),(1195,9408947495606255190178),(1196,139652338819167),(1197,76171182117838041390874820),(1198,454892702644117542),(1199,130300517498940),(1200,100617462030469),(1201,32989040255012),(1202,563012082606768164),(1203,16912474219),(1204,55529833930793),(1205,968383331761438748),(1206,9224412492627606724791),(1207,104465417109565),(1208,8412562077158187901096),(1209,76171219038349435975893196),(1210,2040039),(1211,1148555905367113890),(1212,572010484829044791),(1213,30240126844950),(1214,5838733320),(1215,62128917299217),(1216,14026547232),(1217,76171219038349435975631020),(1218,12684599418),(1219,22542136033297),(1220,10133700628),(1221,68727664648261),(1222,846777897297813668),(1223,1040433780048076967),(1224,7010609525905987731601),(1225,6510215185),(1226,563012082741321764),(1227,67627213692996),(1228,14362632343),(1229,9194176532),(1230,828761849185280148),(1231,15053047628335000698926),(1232,56629010030633),(1233,69825297104947),(1234,6510329885),(1235,8523595835),(1236,14966071328),(1237,963849490866184201),(1238,30239321489415),(1239,9224227824150620070042),(1240,9999482902),(1241,1148557009711120574),(1242,1121513967375269942),(1243,29139205685253),(1244,76774722469722402436710526),(1245,391851654179504150),(1246,47833453879334),(1247,1044961022799282309),(1248,68723503702036),(1249,98410317651988),(1250,68723033915421),(1251,68723168157725),(1252,69827377405981),(1253,1085497267938148548),(1254,1126035161940942995),(1255,139652338819104),(1256,68727664943205),(1257,103915996954786),(1258,122601385639958),(1259,1044949475913932933),(1260,14430011540),(1261,59380406312996),(1262,140200484135007),(1263,1085498367650930864),(1264,495452589698629654),(1265,7010591509857741045905),(1266,9408686255487759679633),(1267,572024230469492830),(1268,614087781132905173920030982280),(1269,72846599224890719823233164),(1270,14362534021),(1271,69825297096763),(1272,72544367576330079193792656),(1273,9076811512392852299974),(1274,1108009218089869510),(1275,1148555359906750654),(1276,118210789040275),(1277,135254360244374),(1278,83015275544584),(1279,1148555359034204343),(1280,103915996954748),(1281,103915527094429),(1282,60480052568102),(1283,56631627227183),(1284,136904567349432),(1285,314470321470415540720478142508),(1286,9076694401758298259591),(1287,6789217052029919002725),(1288,1144046262788087982),(1289,1148544910854865065),(1290,1148550411634647238),(1291,8781695141208258961583),(1292,495452588557656105),(1293,47832715681845),(1294,572025879535558743),(1295,69827377684535),(1296,9408924946269285400736),(1297,6789226074624819986589),(1298,563017030408970269),(1299,69827377872990),(1300,1085491219684516000),(1301,563017031214735420),(1302,9076870067985174544455),(1303,10773132750418941878293),(1304,1144052852139483223),(1305,1144052858179518559),(1306,69827176046639),(1307,77077507331469465179455648),(1308,16712081589),(1309,9335137969974581412000),(1310,8523251547150365376687),(1311,125906632220841),(1312,1148519072331612326),(1313,6936804533563976507539),(1314,846777897163235461),(1315,9408947495607328972962),(1316,1139548160853319868),(1317,55531914371117),(1318,69827377684542),(1319,846777897163456533),(1320,9076843046387410083975),(1321,572025879736934494),(1322,1022420481855627428),(1323,1022418282630906004),(1324,1085498367449768112),(1325,9408911461862038323366),(1326,8523849836),(1327,1148541614467629206),(1328,9408695262138332397718),(1329,8523224525002509566087),(1330,9076653871010986516646),(1331,8449437547608159715461),(1332,9076874545743393079471),(1333,15944260919304),(1334,9408978989464948195503),(1335,122060220211335),(1336,1044962121102721159),(1337,3800484172986658979881),(1338,14610330271413866733609),(1339,572019282331623472),(1340,828762948495474838),(1341,56631627399206),(1342,140200014946454),(1343,56631627382820),(1344,12282405021),(1345,1085495068914893005),(1346,139100905914530),(1347,1148553160883159219),(1348,69827377872958),(1349,114362363740231),(1350,77078097884006443725979810),(1351,9408947485154249990166),(1352,125355601207437),(1353,16712007895),(1354,1148518522240155798),(1355,62125158727697),(1356,6936804534662414467217),(1357,828762948562706592),(1358,104465954111549),(1359,4612194980714644938793),(1360,12012994615),(1361,7047444454062500708488),(1362,846777897163571333),(1363,1085497266528452719),(1364,68726725320740),(1365,62128917159968),(1366,131957302001829),(1367,76473671863186975331123381),(1368,2150190453584585897409895756611588),(1369,1148557009710989502),(1370,1787965339640979460),(1371,4685981958111746252841),(1372,8389492787),(1373,140202162667727),(1374,123314603042287727034376258),(1375,59380540940324),(1376,17594132267013),(1377,495452590638030889),(1378,6510305312),(1379,127008694296791),(1380,8523595831),(1381,26391030841361),(1382,7584178224),(1383,572013783363805225),(1384,138553766846531),(1385,936862535100989575),(1386,114362498031749),(1387,10805764116),(1388,98530332310453589293457414),(1389,4161200147),(1390,69825498669088),(1391,69826371084375),(1392,572019281996062790),(1393,103366375415972),(1394,2150190453584401461496005454520324),(1395,8523726935),(1396,247725470047715335),(1397,8389099579),(1398,1026918033095172228),(1399,463924642386993193),(1400,8523620384),(1401,3691249672),(1402,342311506240749574),(1403,15503966423),(1404,4161200178),(1405,7932955736241568268438),(1406,1144034165945630846),(1407,7637744768020833730696),(1408,140204712902839),(1409,2064491),(1410,564563528550763975474693677192),(1411,4612172435777533607964),(1412,103366375415956),(1413,9408965508355497582782),(1414,12064648055249806393410),(1415,97926976340410231442186276),(1416,103365905481791),(1417,1024107),(1418,1148521271422017712),(1419,25994783133581884581265412),(1420,9999482888),(1421,8389091357),(1422,69825498636320),(1423,33853833920188962826453008),(1424,486444287844851717),(1425,277330608654923736974124138512),(1426,72539681652918763341316112),(1427,2029367050631890780169),(1428,122060220317767),(1429,7181475876),(1430,30239858483222),(1431,9298127387684947132540),(1432,968378385771700374),(1433,6107619410),(1434,68726255132717),(1435,463924644199129120),(1436,103915996545052),(1437,139100503318676),(1438,572017629976780822),(1439,2150158270771006118243477641109550),(1440,9408924972660920287408),(1441,59380540940356),(1442,140204713017525),(1443,139100503318692),(1444,1148550411634589886),(1445,1139543212245352635),(1446,9076653868811761893542),(1447,8523702366),(1448,8523620439),(1449,1148550411634622679),(1450,56631627014151),(1451,8892375587506359509128),(1452,563009333827764284),(1453,108312969494662),(1454,76473671809121789301661864),(1455,846776247694688277),(1456,1139548160852983981),(1457,9297974246605583335548),(1458,30830486412040401280090116),(1459,88255311515560969450618884),(1460,3691249684),(1461,118210788319255),(1462,819752446477123600),(1463,1144011620587798544),(1464,122408425186410819356295234),(1465,1107989974287311011),(1466,53331481591825),(1467,132503634845858),(1468,140204511576247),(1469,103366442524835),(1470,20771479616327491572077834781940203566),(1471,99515802632220),(1472,1080983771162443888),(1473,486444291670548557),(1474,14429888645),(1475,1044949476517675141),(1476,8389492827),(1477,609136625549358428175966994566),(1478,127557309087877),(1479,69825901027369),(1480,115461875736723),(1481,8264880003536931700788),(1482,6510329936),(1483,77078245480486929828659406),(1484,140204712763580),(1485,13503584177088541343783),(1486,139654890217658),(1487,4685981960860659916841),(1488,463901001746030614),(1489,122060220588167),(1490,8523395679379461947524),(1491,16712122549),(1492,16711868597),(1493,846776247694688413),(1494,9408965512754818957487),(1495,108308808376356),(1496,122609573044256),(1497,17114800360),(1498,2576128491667288936085707345477676),(1499,69827377897573),(1500,1468220762757849127),(1501,463901001544548359),(1502,17614360195764928077450771906454241284),(1503,56631426162767),(1504,140201759989950),(1505,98414478770258),(1506,53331683303456),(1507,9076626847213796319401),(1508,140202431144134),(1509,17613609726801645310645872814238875652),(1510,631423777164660361275428536358),(1511,8389287996),(1512,6510272544),(1513,108313439436965),(1514,123709957988512),(1515,1035950524204638342),(1516,563012083211083824),(1517,1148550411634221218),(1518,563017030409232444),(1519,8892375604549595537584),(1520,8523620381),(1521,62128916791313),(1522,140204713033911),(1523,609136019573626447386241253544),(1524,68915560935102388437680260),(1525,12684615805),(1526,1062977070912282788),(1527,815243901531111464),(1528,609136019573626447386442580136),(1529,9408978992763818672301),(1530,16712081623),(1531,136905708331192),(1532,1148557009912316094),(1533,1035925232349929606),(1534,569509848836932696514374058118),(1535,1085497268139466928),(1536,132506252460192),(1537,1085497268072390852),(1538,5839020087),(1539,9224480049372071608498),(1540,6510215197),(1541,7268863942938726662278),(1542,29139205857302),(1543,53329870954518),(1544,262460819671553603842240454660),(1545,1148550411030347951),(1546,6510272541),(1547,30240126795805),(1548,8080475631340185878675),(1549,1071984270166909094),(1550,9076870068535266394319),(1551,1148545463832297679),(1552,1148555360108077278),(1553,123153825849411),(1554,5839020054),(1555,77078356093387481265307760),(1556,1148548761964372158),(1557,1148550411231813822),(1558,1121523861839069224),(1559,1135039063399170237),(1560,463926291520200745),(1561,8523224517305122979973),(1562,1121532109115932726),(1563,15369650324),(1564,945850491023433876),(1565,1085467027341361316),(1566,15369142419),(1567,139105000063149),(1568,15369691284),(1569,8560253110688288637014),(1570,129757943210148),(1571,1108003719927685270),(1572,252559716987521837668862312452),(1573,17114800369),(1574,4161200181),(1575,131398552535110),(1576,8523276341),(1577,135254830145734),(1578,1108007568553951367),(1579,1108003719927357575),(1580,572025879736934487),(1581,129757741858980),(1582,8892402627796626907281),(1583,10805321822),(1584,123709689569415),(1585,423386197419933718),(1586,1044962122512498852),(1587,69826572509251),(1588,1085491220153893009),(1589,8523251547150365376678),(1590,8818588628804915822788),(1591,9408911461862038323398),(1592,262463237744553761983627837444),(1593,1652879341253935148),(1594,584377824689863841435209760933),(1595,71335183677961894706446504),(1596,88859848212345678522023942),(1597,99516138307731),(1598,906210194089666827543739220009),(1599,423386197889835030),(1600,51682885484599),(1601,1139542654636695573),(1602,3557007382),(1603,131955221045360),(1604,68727664451629),(1605,1842020080779714564),(1606,139104060465309),(1607,68723033915437),(1608,9261373511677880164512),(1609,391858251249369095),(1610,563012082607079460),(1611,1071983720276615337),(1612,8412679160296561352741),(1613,2028404386586195586886435954900998),(1614,136905774579814),(1615,1008926177124515936),(1616,262470492037476332790507159556),(1617,9408668240540769599623),(1618,855787295105851537),(1619,495452587550883862),(1620,122060220588179),(1621,454892702778335252),(1622,8560118009301034123397),(1623,1144013269787705364),(1624,572024230469533775),(1625,846777347407683748),(1626,119687567288493311217205314),(1627,8265123243004034801759),(1628,6308946002),(1629,8523538514),(1630,1071984270166507591),(1631,65894058146388948185825332),(1632,9076870067985174806567),(1633,486445391383273513),(1634,140203706269759),(1635,69826572509271),(1636,69827377856572),(1637,8191322725117680476198),(1638,463918594066391081),(1639,463922444504588329),(1640,572024230469492833),(1641,69822679662614),(1642,342311508388257798),(1643,69827377356839),(1644,2292182188181463838263381710028846),(1645,144296838723706290810587421937615167987716),(1646,17614360195764928077464284904494039061),(1647,8043708269823003770934),(1648,76170370343991457789018236),(1649,1135030815786934396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742139,get4 s2742139 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742139 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x339623d847115f9 0x5c010801d0ee5 0x136c2738c2719cf 0x33a603d83f6984f) (w 0x283a634c15f18d1 0xd341b74a0f8b7a 0x33b61cc839b19d7 0xa344e9836f0729)) (q (w 0xdba676cced050a 0x7465f4cef8bae 0xa341b74cf18042 0x2a32679c3950736) (w 0x23da546c67706e6 0xb6c16a87c70566 0x23b267ac35116f6 0x843ac4cf786b6))) (q (q (w 0x23dc1cc4cf9802e 0x2dec67b4cfb86de 0xdb447b4cf786a2 0x2a6a67ec39b072a) (w 0x33f41a48a8511ee 0x33fe32582c29537 0x3382632c58718c9 0x1ab2670c017003a)) (q (w 0x5b416b4cff99fe 0x17a43684d0182e2 0x34162d18bfe9a07 0xa6e14d85a30401) (w 0x341e0b7899905fd 0x33cc1a3835319f5 0x33ce0338112868f 0x43a67dc0ef1909)))) (q (q (q (w 0x342e0778d098292 0x16ca659c1931965 0x45429785b380ca 0x26cc22d85229a1b) (w 0x18243204d0f9566 0x8400e80229a23 0x24843e14d13802e 0x1322490c17102de)) (q (w 0x167440a4d158d1e 0x120c2d186429a2f 0x33e600e8cf89a33 0x89266fc01d19bd) (w 0x17bc3154d1b86da 0x347e0e38c6a9a3b 0xa642d18c6d1a31 0x5b45a387ea9a43))) (q (q (w 0x167447b82029a47 0x346a692c193147e 0x17cc3614d1b86e2 0x34a611982c29a4f) (w 0x34ae65681a503f5 0xe5a696c4730c35 0xa145014d2f96ee 0x15e2698ccfd1446)) (q (w 0x256443f4d339422 0x11ec1dc83f69a6b 0xac44ce889e8773 0x97411a8720913f) (w 0x34de5e389d28e43 0x34e617d835d1499 0xa6a69bc2b11a6d 0x3d4087429b80f6))))) (q (q (q (q (w 0x34f630586409a77 0x274269fc15b0721 0x1b7465a4997932e 0x350e1d783fe9a83) (w 0x16422e7c7630b9d 0x192c36145918cda 0xacc0c582248ec7 0xd2c6a2c2d505b6)) (q (w 0x351e0d985688697 0x170c5be4d498bde 0x18b4221862896fb 0x35360248c489a97) (w 0x353e306867312a9 0x35462ea83b70ab9 0x280c1a986091305 0x35562f4853e9aa7))) (q (q (w 0xea26abc6570ab1 0x9840ea4d59941a 0x25062c389409ab7 0x19125f1c15917c5) (w 0x5741a34d5d88fa 0x5b40b781fa868f 0xf241e38ca09abf 0x358e0da8c709ac3)) (q (w 0x1b126aac3c51aa9 0xd744b74d658c8e 0xc74118821092df 0x176c68d83929acf) (w 0x80a6b4c30b0532 0x5ec45d4d6b80f6 0x12c407188849177 0x35be2f0836e9adb)))) (q (q (q (w 0x1a5c366845b1565 0x35c636e8a749567 0x7b26b9c159130d 0x121c3224d7582b2) (w 0xbec36f8be69aef 0x2f9e19c88408dbf 0x35e6189830d1015 0x14fa6bdc59b0d01)) (q (w 0x176c1b74d7d8c06 0x360630186429aff 0x180446c8d7f0c79 0x66c2ac4d8397b6) (w 0x17c2be4d85877e 0x18cc23986449b0f 0x155434c8b77076e 0xadc6354d898aae))) (q (q (w 0x246c47b82009b17 0x2d2c32e8d889237 0x1f626c4c5d31492 0x183c2bc47d98c1e) (w 0xefc0ca8c649b1b 0x9961328616877f 0x360a632cd330af9 0x346c6354d338b16)) (q (w 0xc4415881c70af6 0xd541b787d89b07 0x1bc53547d9950a 0x36262cb8d889b1f) (w 0x19dc1b98a6d17e1 0x346a5f8c3050562 0x3624438457b8af6 0x51c5884d9190f2)))))) (q (q (q (q (q (w 0xc2c0df8d2a9623 0x364e5a58b769a57 0x36326bec3d31af9 0x263e3398225131e) (w 0x36022efc3b70bbd 0x180c57e4d8188e6 0x180c60e4d8d8c02 0x9ac130863c983b)) (q (w 0x195c63b8a4884c3 0x31de2ca85d30caa 0x8926aac1a71aa9 0x365632e869b0e92) (w 0x26ca5f6c58317d9 0x1a40894d978c2e 0x365e5598d969b33 0xb0a6cdc60f142d))) (q (q (w 0xec21a417782ee 0x10d62cb8d508077 0x33d26a8c58b1af9 0xc4467b4cf58622) (w 0x1d2633d874899ef 0x2cca60ec58b1839 0x19f439b4b33891e 0x2d961d08b648e6f)) (q (w 0x34da683c1711a0d 0xc446924d378622 0x33f61858cfc9a4b 0x34c2676c31119d9) (w 0x34041a54d318616 0x2a6e1858a9a8697 0x15426a2cb7b1a89 0xe84165455185ba)))) (q (q (q (w 0x28de1828a368597 0x33625bec5ab16f9 0xe846b04cd98b56 0x93e0d9824e8743) (w 0x1a0a6a9c3571aa5 0x182c32146838b3e 0x166c4454d6188e6 0x19c418686849afb)) (q (w 0x367e11a86289b3b 0x32fa6d0c17b058d 0x147428b88510042 0x150463a8bec90a3) (w 0x1fbc3008a5a98eb 0xeb252dc16f02e6 0x32fe00e8021002e 0x31ac33282b7131d))) (q (q (w 0x2e026d1c1c706ee 0xa9c1634da58a2e 0x36a62dd87f69b4f 0x13746d5c4eb19f1) (w 0x36be1b98ab29b5b 0xdea6d8c15b1445 0x13bc3cd4db3829e 0x36de0e682249b6b)) (q (w 0x231c259844516c9 0x25226dcc651054e 0x21c46ddc5410b0a 0x36e4163817502fa) (w 0x16d42af811100da 0x36cc3fd881301de 0x8cc114862c9b67 0x36f60a3837a9b73))))) (q (q (q (q (w 0x6926d9c4e31b65 0x36fe0fd8cad0486 0x1912131c2630449 0x344a6b4c2991ad2) (w 0x13bc6e0c4dd09d6 0x123c34984c89b87 0x6040024dc58a0e 0x36f454d40058592)) (q (w 0x12ac33d830b1a0e 0x13bc3d04d079b66 0x36f6015854c9b67 0x3bc08781551b65) (w 0x341e68384e31056 0xd742c0866518d5 0x15c445983c50bd2 0x36ce33d84b1096a))) (q (q (w 0x22cc2f48a2d095d 0x32f439548b38d8e 0x86407a8b3d0bd2 0x228c384421981ea) (w 0x6ec62486ff0922 0xa43ea8231063a 0xb9c3f2893b04aa 0x1c151825b1196)) (q (w 0x15c2451c0f505ba 0x25e46318a2d9aaa 0x355606a87a4997b 0x204c6e3c15506f5) (w 0x228c277879f09c6 0x3726683855f03ae 0xa8c12d8b271145 0x1f644f24b2781ea)))) (q (q (q (w 0x1bc3bf892f1046 0x51c59387f10f7e 0x372418c87e5021e 0x3d416e855f0cfe) (w 0x3d465e4b279a0e 0x53c0874cbd89fa 0x3d4271887b1b93 0x21ee4ba8d07164e)) (q (w 0x3ec17380510969 0x7401083a6964f 0xf061e183c10842 0x2d92683c4250c51) (w 0x13bc3d44dcb8096 0x21ec06684e31b9b 0x373e0a7811290f7 0x366243dc26710f5))) (q (q (w 0x53c40940f381e6 0x37461b48c809b33 0x273a6e9c35d1195 0x13ec6e54dd5829e) (w 0x148a6e5c4b10966 0x33c26ebc40f0826 0x99c4094dd989d6 0x377643d84e31bb7)) (q (w 0x377e283848f0961 0x254a20dc4910835 0x2ba26f0c3670352 0x1c4c4cf40fb81f6) (w 0x1e1668d8784933f 0x36ba574c2a3128d 0x1c9461b4daf8cee 0x1c962e983bb0b2e))))))) (q (q (q (q (q (q (w 0x343a6f1c1a105b1 0x379633b837309ba 0x379e16482a715e9 0x303a6f4c0cd1a75) (w 0xb040874deb81de 0x23bc3d585bb157e 0x37b634b83311492 0x16646e086070c79)) (q (w 0x6045de4def8ba6 0xb0c2d4835f1be3 0x37bc3d5853d1902 0x37b408780cf018e) (w 0x37ac3d784ff029e 0x3bc27780070546 0x1eb2161c29905ba 0xb0c3ce4ded99f6))) (q (q (w 0xb0e2778ded1bd6 0x37ae15181af0f05 0xb0e27782c31bda 0x35fe4778d7f0725) (w 0xb1433b80cd0f41 0x1e826f6c33103de 0x266454a4def99f6 0x26660b8816f0f86)) (q (w 0xdbc6f680ef118d 0x19dc6f74a9586aa 0x13742ed836f1a1e 0x13bc2558a9511de) (w 0x12ac4cc852709fe 0x2a561d78b429333 0x137435a83410a45 0xb0c4cc43418da2)))) (q (q (q (w 0x26662c58a5a8587 0x31d26f6c6b91a66 0xbea63ac5d30b06 0x12ba6f7c6590cce) (w 0x55469d4df38c9a 0x35fe14c8d7e9beb 0x23bc2ed8cf71bc5 0x378e0b880150f7e)) (q (w 0x20b416c8175157d 0x37de32d880b105e 0x8941b786090681 0xd541a487bf16ee) (w 0xec254434186a2 0x7dc08780a50186 0x35fc1cb864302c2 0x117466787f10532))) (q (q (w 0x52c3038bc10da2 0x13bc3cf8cf101f2 0xdbc687865909d6 0xd0426e88ef0bb6) (w 0x26c201dc4ab0a4e 0x2afc0ba82d9029e 0x333c3fe41f781de 0x196c01d8cf703ee)) (q (w 0x1a5c524836f1a1e 0x23bc2ed85bb09ba 0xee25585270682 0x378c67b8ccf17dd) (w 0x292401d801b0f7e 0x1a5c25585270682 0x106c5908b648077 0x1ffc4d6810f096a))))) (q (q (q (q (w 0x339c67b814b087a 0x205c3d686d31102 0x37b427584ef0076 0x16ec26e86971492) (w 0x12ac293834111de 0x371a01dc4ff05ba 0x19dc6fb87a10186 0x16ec34b8a491bda)) (q (w 0x1f0c1b741f791de 0xec0fb8d0f06e6 0xd0447784dd0bb6 0xee27785270956) (w 0x7de14c83110725 0x20240fb835d1901 0x2bf21a0c351199e 0x69c26e84eb1aa2))) (q (q (w 0x3e41a0889518c6 0x62c16943419046 0xdbc0f7445d8622 0xadc3f641ef86aa) (w 0x1fb62cf86808da7 0x2c863d680cd1955 0x21ca61ac6711869 0x343e3fd88711986)) (q (w 0x35fe2778cfb0f51 0x2ddc69e4dc79026 0x333a1a4c349150a 0x181c69ec6d109e6) (w 0x2fc44398c9f1056 0x1f4c1ad8ded09ba 0x200a1adc4eb0ff6 0x378e59d8bf18292)))) (q (q (q (w 0x1f4c30e83511b21 0x24bc3f94d918a8a 0x37de0a389b09bdb 0x43a6fcc92f1055) (w 0x2c4607a88cb1622 0x37ee26e84eb193d 0x357a6fec3751851 0x37fe14c830b0b46)) (q (w 0x14046a482a918e1 0x2afc0bf82e71266 0x31fa638c1af0a7a 0x17a469e4e0189e6) (w 0x21cc0d780f5194e 0x20ac3fd8ab30ce6 0x1f4c6b78dfb1b5e 0x3d46384e0390fe))) (q (q (w 0x26f60d789bc98e3 0x20726fec6111bf9 0xd746814e0599f6 0x340e07a872b13c2) (w 0x382703c6170da1 0xc5c4714e098166 0x382e30d864091c7 0x2c52706c4210755)) (q (w 0x14746a74b158616 0x340c27984b49a9f 0xc343414d0381ea 0xebc5b346718ce2) (w 0xcc46f389469c1f 0x152c21385bb11de 0x14f40be81b11862 0xd6e1ad88129c23)))))) (q (q (q (q (q (w 0x1eda4eec35d13b9 0x25641a04e1389de 0x5543cd43418956 0xd6c70888729c2b) (w 0x21c43fd87d31a66 0x34ce1338d7e86b7 0x1ea46bfcde31bf1 0x21fc699881309de)) (q (w 0x36021adc26706b6 0x31d41614d818b16 0x1eda161c5d311de 0x2f4427782c30296) (w 0xb0c01d88228587 0xee15e803a8587 0x2d1c09581990449 0xd4441c8b4b1b26))) (q (q (w 0xaf401d87ef0682 0x5546e0403b8586 0x13bc70a84ef0692 0x1e6c0ab877a8587) (w 0x364c00f80150036 0x1b042f48641053a 0x174c1618a490d16 0x14a423084ef09fa)) (q (w 0xd6c01d84fd0a5a 0xd6c6c88dc68077 0x13cc4d2403b8076 0xb0e1b9831882af) (w 0xd064f386491ad9 0x1efa1a4c1af07d1 0x6bc653435b96f6 0x31d633d85769697)))) (q (q (q (w 0x1ea41a88cfb1025 0x2aca6b6c26706ae 0x36bc339882b1ba6 0x21c40be8abf10e6) (w 0x23bc3fd8e030b76 0x99c6b6887f1bf6 0x25541ae8e009b23 0x21cc339860d13ee)) (q (w 0x1a945c980f518e2 0x90c34b8875107e 0x1fec43885e3044e 0x10dc2dd803b10f2) (w 0x99c6b68dfb11de 0x99c43f8d911c06 0x33ec6bf88128077 0x2d2a01dc2670076))) (q (q (w 0xec6e645e38bd6 0x379c413403b84ce 0x322a5c9c17d128e 0x1b45604c7180da) (w 0x322e03689b69583 0x35b62f683c711b9 0x17ea6bfcb4f1141 0xb2a2fdc6c104ba)) (q (w 0x12be25784b1009e 0x31d26c8c5850aa9 0x31d61e285410b0a 0x21326e0c36b0d8d) (w 0x1b92426c5ab0b5a 0x29826e3c0cf018e 0x29860d385631786 0x2f0e2ce83bb07f1))))) (q (q (q (q (w 0x374e32684ad0acd 0x378e03a80790ec1 0x36f64db81831b79 0x7da6f3cb011061) (w 0x348c2bdc3510af6 0xc42a44d238d4a 0xa4015854e9c03 0x246c1b68d8a9c07)) (q (w 0x2204666882c9b17 0x385668587b69c23 0xfd270bc4e30075 0x21ca70cc3ff00b2) (w 0x24bc43f4e1b89c6 0x1f4c2bd8cf71056 0x2c446b4882a8af7 0x168c23986450d6a))) (q (q (w 0x1ea42bd8813019a 0x1f4c14c84ef1bf6 0x15ee27182671c2e 0x33b235accc710fd) (w 0xb7a588ccf51bee 0x2c4435a42df8d7a 0x1f4c07a8d331026 0x379435a4cf584ce)) (q (w 0x385c2558cf51056 0x15ee2bd826710f2 0x15ea16fc2df1679 0x8a453b457b89c6) (w 0x11cc23e80168453 0x241624889048d6b 0xb7a53bcc6710a5 0x12d216fc5631ba6)))) (q (q (q (w 0x3d439589e10d7e 0x33d628e8da4967b 0x33de2bd82671c35 0x3bc699c1490225) (w 0x26be1b689ae9b4b 0x24bc3e98b1110fd 0x37746c1882b01ea 0x99c3e98cf70076)) (q (w 0x19ec48f403b89c6 0x105248fc1c7060e 0x1b8438a44158336 0x2c462798c628e2b) (w 0x33de34a83610d89 0x8926c1c51b096d 0x1a7c3a48577125a 0x2f6c4fb865d0d3a))) (q (q (w 0x360a496c3730c02 0x27de33e89ff0cbe 0x13cc62fcc5f072d 0x21d45818de70fb2) (w 0xdcc3f083d713ee 0x228444b8acd04e6 0x1f66446883110ca 0x2f6c1bc89d30725)) (q (w 0x1f841b987d9060a 0x374e41888a1111a 0x160c441817d1655 0x19f43f087d9125a) (w 0x20c443288a1111a 0x379628d89429657 0x299a6f3c30d1245 0x16344964e1781be)))))))) (q (q (q (q (q (q (q (w 0x228433e87e10fb2 0x2004446883110ca 0x374c40c47d99656 0x146c57b47d98fb2) (w 0x16bc2d685669657 0x146c33e84b7078a 0xaba6e9c831092a 0x2b436d8493019e)) (q (w 0x83c2d88d731aea 0x83e42585af0816 0x11bc29784f31601 0x1c1c3a781b7041e) (w 0xf3439c873f0e76 0x10242b3856900a2 0x16bc2d68405041a 0x1f6441888a11606))) (q (q (w 0x124c530420f8c3a 0x44c1b980e3015a 0x1c1c0db81dd022a 0x1441e687390e7e) (w 0x225c56685670ad2 0x83420485b1041e 0x22842d785ad0816 0x6de0a787d91062)) (q (w 0x21940db8dd310e9 0x1b1a0dbc7d91142 0xbe439b835d09e6 0xabe1868902841f) (w 0x50e09f8143021d 0x102e2718967036d 0x21d435c85051afd 0x2f2a0dbc1b70816)))) (q (q (q (w 0x211444441a98352 0x11046f9440b90fa 0x18c0e84493977e 0x1b92383c5790aee) (w 0x1cde20680e501d6 0x19a23ecc30b1231 0x2de24b3c17102e6 0xec3e74a618a2e)) (q (w 0x35fe066837a9797 0x2a126e9c3d1096d 0x37ce18583811232 0xeaa6e9c5191ba5) (w 0x374c5d18ca9171a 0x146433e847107a2 0x53464287769747 0x5bc6db4e1d821e))) (q (q (w 0x349a6dbc5410b02 0x14645ea4d2786d6 0x18e603786389c3f 0x339c1d3872f10cd) (w 0x7401080171702 0x360e33a8d829c43 0x2b5e70f8ad7097d 0xe944a184cb0e5d)) (q (w 0x18341ee8c6e9c47 0x3fc07e83a698df 0x17142de8c9a9c4b 0x44c013810e9937) (w 0x2b365668896804f 0x10c20bbc33b02ed 0x295c4df4e278cce 0x12c2b64e298336))))) (q (q (q (q (w 0x2d565aa81130092 0x127415c80fd0181 0x196c33384b69c57 0xea41d584b69c5b) (w 0x30c6fa8b7e9c5f 0x1c4c3b285d09c63 0x1d9615b8b768ba3 0x38ce348868f16f9)) (q (w 0x38d60ae8a030729 0x351271bc0b30205 0x1fe271cc31113a6 0x38f64088e3b8612) (w 0xf5c0b781730af9 0x33c271fc7cf0cf2 0x2042720c5210a3e 0x16544124e438076))) (q (q (w 0x209614c8d5e8b2b 0x357e1e6873b0e19 0x5e455f822f03c1 0x1a5c24a89669c8b) (w 0x39262a386b09c8f 0x2922723c6751c8d 0x174c2ad4a498d2e 0x2522725c17302da)) (q (w 0x39360b9816d0b2e 0x136427084710841 0x13842104e4f8a72 0x393e727851d0a2e) (w 0xd6a728c369117d 0x2eaa1adc7bf06a2 0x1c5413f4bab869e 0x1d32129c2530e2b)))) (q (q (q (w 0x13cc1414e5386c2 0x12e433e81009cab 0x12541e88e55096e 0x7c00a803b0ed6) (w 0x13742104e578036 0xf3272bc4eb1cae 0x2ee42b34b0d961a 0xd643f54bb98ad2)) (q (w 0xcc416c4e599cae 0x5b40b887bf1cb2 0x39245ac4e598186 0x39645accaa90582) (w 0x392672b87eb0b7a 0xeec2ad84370bc9 0x5cc0b682151cb3 0x156c2dd86b09cb7))) (q (q (w 0x392472d87d69cbb 0x3962724ce570c3a 0x5cc0b682150c3a 0x1ac272cc7d71cae) (w 0x5c416c8e5b8662 0x29043f74e5f82da 0x38c43b88a5d060a 0xc240b781711cbe)) (q (w 0x1efc00d801f002a 0x16f42a287590fee 0x395c3f58e491cb2 0x38c600d801f002a) (w 0x60419a8d490e21 0x1dcc12d893b0a7a 0xc2c2c987a50ee2 0x1bac0fc81fd0622)))))) (q (q (q (q (q (w 0x5b43bd8071052e 0x395c3f587e102de 0x7c00a8e591c92 0x19471881d70036) (w 0x1c40ac810e80e3 0x44472480e50012 0x1f6a004ce4901ca 0x12c0fe8a7b0b26)) (q (w 0x1dec37482970092 0x43c088815900ca 0x5b400d8015003e 0x1bae0eb87c902de) (w 0x1bac0238be300e1 0x392472c8e310012 0x1c60a781148013 0x1c2004ce490012))) (q (q (w 0x39642de80091c06 0x2672b87eb1c92 0x1c60c189db0f71 0x314a375c4e501c1) (w 0x138c3e947c98a32 0x25143f547e18012 0x19d446787ee93b7 0x380e3f087eb0662)) (q (w 0x125470189db12cd 0x2a3a4edc7e10662 0x6bc27987db0ce6 0x1a3417384b10fde) (w 0x316a701c64b0c92 0x28ac35587d70b76 0x1dc407a8e030faf 0x5b418883050eb2)))) (q (q (q (w 0x276c3e7833102e6 0x7c00a87e10fd6 0x342c01147e18036 0x5c43f082d70186) (w 0x544ed87cf02da 0xb623f0c01f0036 0x5b40b887e117e2 0x6c00f80150046)) (q (w 0x540a480228fc3 0x2d7a62dc01b003e 0x1dc25afc16d02e2 0x2dec62d830516d2) (w 0x1f843b589db16be 0x1f8600d801f002a 0x1f840b681711755 0x5cc0b687d68fc3))) (q (q (w 0xec3f587ef0d1a 0xcf4272879a8faf 0x1e9400487d30fae 0x5401d87eb0fc2) (w 0x393a3cdc01b003e 0x243e9879b02ba 0x138426c84208f37 0x1e6c67d80228faf)) (q (w 0x7c00a87e10f4a 0xdcc368479b8036 0x2bdc6e986170202 0x125410d801b003e) (w 0x187433a851b1286 0x7c00a879b0ed6 0x86e00487d30036 0x1e9410d8c510fdd))))) (q (q (q (q (w 0x6c00f80150fc2 0x259c26c86a28c2f 0x19f410d8221092a 0x1dc400487d309c6) (w 0x6c3cd876b0c2e 0x12da004c015003e 0x2ec41fb421b8cde 0xea425e4221896e)) (q (w 0x33a230bc0090756 0xda43b8479b890a 0x2b842228cd88fc3 0x1674230875b0c4e) (w 0xe9c1ce83fb07ee 0x259e2f580090752 0x259c03286230221 0xeac1d385e30eb2))) (q (q (w 0xea425c80e30012 0x1e62311c4f30012 0x16745dc87590c9e 0x1c4438985550e7a) (w 0x27442dd85c50282 0x327c271875d0d52 0x188c20384c509ee 0x13cc35e84b901c6)) (q (w 0xea41d38757075a 0x104420e84170956 0x1dc41b383610012 0x19e43b985eb0cfa) (w 0x56438b827e880f 0x118c59b87090c56 0x23943ad8cd90b82 0xe743ab83ad0b76)))) (q (q (q (w 0x13163ac8009074e 0x189c47884651619 0x138c2b38c9f098a 0x6d43ae86470d26) (w 0xfa41a48a5313ce 0xd84255839d0eae 0x17ac33e877106ce 0x107420386790ee6)) (q (w 0xfa60048411082e 0x1862203c4e30eb9 0x13162be857704d6 0x327c2718bb70eb9) (w 0x107425587a50612 0x1f840e387590822 0xfa426285850eb6 0x241d484170d72))) (q (q (w 0x149227bc61d075a 0x19457b83f70a66 0x107427b817d03c6 0x13142c2875b074e) (w 0xea420b86b907d2 0x69c30e83ad0012 0x13163f081c70eb2 0x289c27bc4070a49)) (q (w 0x10741d584b709e6 0xfa426285810bd2 0x241d484170d72 0x13cc62944c5875a) (w 0xfa400483a9144e 0x101c26287730bd6 0x104420b8cb707d3 0x327c1418009083a))))))) (q (q (q (q (q (q (w 0x1074208841707d2 0x38c25c43e98012 0x1dc4361864b05ca 0x249427983a90cfa) (w 0x19e43b980090bd6 0x22b427b44c587d2 0x1ae420e841709e6 0x131425b800907d2)) (q (w 0xfa600483ab0752 0x38c08980650441 0xea41d38617098b 0x327c0a786750756) (w 0x10741f4875f0a36 0x13de0048411082e 0x12da262c4c50979 0x241d583a909ee))) (q (q (w 0xfa61f4875f0cea 0xeac27280e1186d 0x139468944f78012 0x13dc3ad8a9f067a) (w 0x105c20e8411057a 0x131a203c4070012 0x101c64f83e904ce 0x2420e8411082e)) (q (w 0x5644cd83f8880f 0x94a27bc77b0916 0x1184313862d166a 0x13dc04b807b07f2) (w 0xea41d387570c3a 0x16f43ef8c9f0eb2 0xfa4263803b0eba 0x2420e8411082e)))) (q (q (q (w 0x2d5407486e884a7 0x53c29e8115021e 0x1c464f839d012e 0x1d6412985930ee6) (w 0xec3ae85bd080e 0x104420b83e9098e 0x2f8c3bd8009083a 0x10742088417193e)) (q (w 0x1ec24540718012 0x1d6a129c3f507f6 0x1874129859d00e2 0x104420b83a9074e) (w 0x30c20387590012 0xeac1d384a90dd6 0x2dfa038c009057a 0xe9c25480c31a16))) (q (q (w 0x131c03887a50756 0x1074208841707d2 0xac43f440718012 0xcf406689c084a7) (w 0x101e28c8c5487d3 0x12ca245c51518a9 0x135c01044f78c92 0x14ce2a083dd0cd2)) (q (w 0x1706158830514cd 0x185e63d84990655 0xfe2311c7c512b5 0x90c216819d006a) (w 0x328a35ec95b0aaa 0x1b6a375c2b1060a 0x232c37946db818e 0x3de16e800701ee))))) (q (q (q (q (w 0x1e665c0801700e1 0x11ee23d8c610042 0x12a23e2c94d128d 0x1a1c32c87df975e) (w 0xc542c888950b4a 0x325445545a59116 0x1a242d088a7155e 0x14f42d282d10d0a)) (q (w 0xc540ba8591112a 0x22a441181931116 0x16463368bf6862b 0x1a2432c85530951) (w 0x8fc16682d10d0a 0xc4c411423f9152 0x3634239863e859b 0x121c3cb42d18c66))) (q (q (w 0x194037855387fe 0x169607a89b08b43 0x6bc2d2893705a9 0x22522d2c82301ea) (w 0x202445485a50b22 0x21bc50483088b4b 0x169448388388fc3 0x8fc16688090fc2)) (q (w 0xb364548823062a 0xa441f783f31609 0x199c15984a9186e 0x37447a82d50d0e) (w 0x5643db87970626 0x1fbc166814702aa 0x22a44118315047e 0x237c4ca8d7c847f)))) (q (q (q (w 0x1a1434488ab193a 0xb360ba831309c6 0x21fa18ac9951155 0x22a4411823f059a) (w 0x33419e82c8847f 0x20e46f58894859b 0x22a44048d9d12ea 0xfce1dd88da87df)) (q (w 0x280a2d2c15b15fd 0xfcc61b42898512 0x1a1e0638c4887e7 0xfc3f0c03d0951) (w 0x22a246fc4950fd3 0x8fe11f83ef11c6 0x22ac45389651115 0x19f402a810087df))) (q (q (w 0x12fc6e983f70166 0x13643978afd19ca 0x22a624a87ef09c2 0x5546868b6b021d) (w 0x13ac19e88aa91cb 0x2cc06a8e230f6e 0x20e433e870b0ebe 0x12543f782c904b6)) (q (w 0xf6447248f18186 0x37406b87b70ebe 0x22a443f88f11046 0xf406183bb02ea) (w 0x116c25b48a99882 0x21fa478c6790aee 0x3f44dc4937829e 0x259e6c38b8a929b)))))) (q (q (q (q (q (w 0xc243f4c7e90345 0x265640484950956 0x266e27684df002d 0x26e633c83dd13e5) (w 0x13844edc4d9002d 0x13845638afc93e7 0x12544ca887f1372 0x5244d887de932b)) (q (w 0x12540ba84e50f6e 0x265444a80e31116 0x35cc2d287968fbf 0x1edc27684df15fa) (w 0x26560718cff067a 0x22ac2778c0f0f6d 0x208c0cf8239132a 0x38c548880902ea))) (q (q (w 0x67e01a87df10fe 0x20240cf84ab0611 0x68a0cfc7df10fe 0x21fc0cf89958612) (w 0x67e40484ab0fbe 0x26523efca7f1129 0x265645488090956 0x2652504c03f13b1)) (q (w 0x12543f048df91be 0x1d7c28c83de8fc3 0x138426c80d715fa 0x12543f081a30952) (w 0x1fbc5d287de8347 0x1454270863287bf 0x222c0ba83df0a32 0x21fc0d1803f075e)))) (q (q (q (w 0x67e454819f11be 0xf6432d80c10ebd 0x132c26884b90976 0x104c29284ba8347) (w 0x2bdc3ef43df881e 0x3412209c88b0996 0x5d43ef48df8bce 0x7ac29f49959116)) (q (w 0x164c229845b07fa 0x1cbc319899515ee 0x5d43f783b50826 0x22a40cf803f075e) (w 0x104e3ef888a83d7 0x45407180c30345 0x2bf443f81590226 0xfd4239848308fa))) (q (q (w 0x24a431f41a3892a 0x2e440d244538426 0x68c1eb83eb08a6 0x1ec03a87970ebe) (w 0x168c24a8065006a 0x1e5c4c9887e8347 0xffc47d8461090e 0x67c0f585a30346)) (q (w 0xe9425441a39152 0x164c1fd80750ebe 0xe9624a867907ae 0x1eda18ac315114d) (w 0x21fc39784ef11ca 0xc5427184dd09d6 0xe9444a84a90186 0x5d43f781a30fc2))))) (q (q (q (q (w 0x67c0f5888b092a 0x7143af419f9152 0x34dc17d81a39216 0x24d20f5c2b10fde) (w 0x52418a811300ca 0x247c0f5889505ee 0x62c0c8888b1a36 0xec0ba87ef0326)) (q (w 0x2a043db830501c6 0x342c0618be883d7 0xc1415889ed05ef 0x21bc0f58a810f6e) (w 0x196461b41eb833e 0x30f43af805f05f6 0x66c68d8d0b0186 0xac43f781eb0332))) (q (q (w 0x21bc54087b7060a 0x150442441eb833e 0x347c05e875e874b 0xc2c4278d1b00c2) (w 0x4ca05ec7ef031e 0x28a099c0b30176 0x4cc3af805500b6 0x8e4120879702b6)) (q (w 0x2f4404819d0c72 0x208c0718cfb0f6e 0x28c2d28094817b 0x25610982390482) (w 0x346c0ce830b1321 0x27b40a68797012a 0x43c088814700ca 0xb343db80e30fde)))) (q (q (q (w 0x21bc01d88ab1046 0xe8445a409582ea 0x56c43f879716ea 0x2254698814702ba) (w 0x1fbc0d2819d017a 0x22ac16687b71142 0x208c59981750076 0x14bc21f87448147)) (q (w 0x25645ba88b50dba 0x44c43f879700ce 0x22840a3815d02b6 0x2f64378b3310b6) (w 0x22c409984d10245 0x28c10b8241017a 0x22ac16687b701c6 0x30c0ba886f0076))) (q (q (w 0x208c04a80cf018e 0x5d467f409593da 0x208c437803b1156 0x67c0f580950662) (w 0x28e0778638812b 0x139405ec26710fd 0x5d441182cd0f6e 0x48e437803b1156)) (q (w 0x227c4ce86591871 0x3bc0a4810f0186 0x2a043db83050562 0x68a099c12310de) (w 0x346c48c82f913a6 0xc14099818b0322 0x67c3f780950246 0xe446fb8d44812b))))))))) (q (q (q (q (q (q (q (q (w 0x48e18881e90382 0xe4406e82851a89 0x43c68581470f6e 0x34d448241338622) (w 0x216c3db86f302ba 0xc520d1c19f10de 0x68c0628c49126a 0x51c089802700ca)) (q (w 0x92c14282e70722 0x30c16a8d450542 0x5d442d81230266 0x67c43780f50076) (w 0xaf40eb80951072 0x1d7c02181931116 0x48e0c883111216 0xb5406180dd1c29))) (q (q (w 0xd7407a82e50542 0x20e40cf886f0246 0x2f72091c311012a 0x1b94172840d0c96) (w 0x142406580c50096 0x342c089872b0a1e 0x22841ae814918fe 0x222c07a88ab10b6)) (q (w 0x109c57a41338662 0x22542098abf0347 0x31403287d502ce 0x3d40ba810f0226) (w 0x59e0cf886f1116 0xfbc0b381470731 0x1edc09983310622 0x1fbc4e98285069e)))) (q (q (q (w 0x25441c81930246 0x5d40cf886f0076 0x4ce24c8b908247 0x144089813f0969) (w 0x59e624813f8faa 0x33c19d8335177a 0x96c4b18255018e 0x208c15188cb05ce)) (q (w 0x216c45081d70246 0x3d401d88ab02ea 0x25441c819f10de 0x33c19a81a88247) (w 0x96c4b18177018e 0x208c0f4c2a305ce 0x22ac0ba885b1142 0x7ae40480f50076))) (q (q (w 0x44c3f281290d61 0x22ac27287b70b42 0xfe2094c0f50076 0x30f211cc3db00e6) (w 0x1da42fe424181ae 0x78c6538b2d00da 0x6bc1e3893303c2 0x8e218ac0f5137a)) (q (w 0x35cc43f4239890e 0x16ec11c87970252 0x10c18a88951806 0x165c1dd82410ebe) (w 0x3d40ba885b0336 0x21fa094c61d10de 0x8e43cb8d7310ce 0xb2a11cc3db0b16))))) (q (q (q (q (w 0x12c42598241888a 0x19342e384c30597 0xed42a6854f05a2 0x10c0d08239075e) (w 0x20240ba88a10022 0x8e62c5855f1116 0x171c26180fb0595 0x153c168864f0c9a)) (q (w 0xebc5e983b50a9a 0x3ee2c5855f02ea 0x65e0cb81330ebd 0x154c6b988fb10fd) (w 0x3ec0cb81a1006a 0x22ac450858b0472 0x4a444580f50076 0x3ee404886f03d6))) (q (q (w 0x3ec44a81b10629 0x5d442d81291116 0x187443781eb1012 0x1edc272893681f7) (w 0x15fc58d87108253 0x2cb413d81ad0252 0x44c3f281e703c6 0x3d4455885b1142)) (q (w 0x5d440488a70076 0xcfc2e286b0832f 0x4a60a48128835b 0x18ac2e18cb508d9) (w 0x1db43a785ff0c52 0x11142db873d0e76 0x95425981af03ba 0x3dc48284911266)))) (q (q (q (w 0x1b403480f50de6 0xebc2a6888a81ef 0x123432684a9186e 0x2d941dd88768363) (w 0xf1422283f707fa 0x12140d884b10966 0x30c07b80c5017a 0x1a40368129021e)) (q (w 0x2a5c3cb819700ca 0x7ac15e80fb114e 0x20e407a81231012 0x5d442d88a1012a) (w 0x21bc01d88ab0cfe 0x1b5a04ac23f033e 0xec439686e1055a 0x14b4220846e817b))) (q (q (w 0x145437840f78a62 0xc4414c81fa81f7 0x4a632386a68247 0x2de01e80b70751) (w 0x19120cbc5dd1ab9 0x13c20cfc5d50b32 0x3420d8c40f0832 0xf4400b40d18b36)) (q (w 0x8e626e81eb8e5e 0x33c211fc42b19e1 0x11e467842ad89b2 0x27c436642cb8902) (w 0xc5650f880a85a3 0x33c21f7c4e119e1 0xdf45cc84dd1576 0xdf624a88211206)))))) (q (q (q (q (q (w 0x2fe4559851f1bb1 0xdf6410866b06fa 0x204c1be82671021 0x205a1bec82109c6) (w 0x163c3f88815156e 0x1a0418b8d790b36 0x19bc1be88230d0a 0x2042209cbf5103a)) (q (w 0x35e42098453925e 0xd2223cc37d1046 0x202c408881d09fa 0x208c6ce841311e6) (w 0x138c40987f106fa 0x11e42c888171042 0xc3c6e8880a88f3 0x104c408851108f2))) (q (q (w 0x382187c37d1046 0x11fc678437d8022 0x3f43d2441388ee 0x28a41f7447981fe) (w 0x13cc457448189b2 0x3d431c44b39046 0x14e4228823e8a9f 0x1a7410d8685070a)) (q (w 0x146c36886cb1182 0x13846e98cf08437 0x8fe563866f092a 0x114640b88bf061d) (w 0x11441b482af1015 0x19bc6bd423f847e 0x11461ae89a0855f 0x1fc44ba8ac3102d)))) (q (q (q (w 0x379c405881511c6 0xabc337821b0bd2 0x8fc2cf881c8437 0x2072157c66f0d02) (w 0xabc408859f18b2 0x1a22157c30f102e 0x23f22a9c2af062e 0x1b642c7c80b1af2)) (q (w 0x1fc4157858f035e 0x1dfa157c553102e 0x2e7a051c15f0146 0x9f43bf45538b7a) (w 0x118426c862b0596 0x249c52984f30a72 0x390c4108817103a 0x13cc29c42cb8956))) (q (q (w 0x12ac7218821144e 0x29722c7c63b0bd2 0x120c2c785a18b76 0x20843f880a30596) (w 0x329a165c4ab1c86 0x3d459e857105be 0x202a16fc30b1016 0x249c16f892f0682)) (q (w 0xb7e2888817103a 0xa6468c85e9144d 0x2084165851105be 0x1aa2165c4ab1c86) (w 0xb7e1b5836316fa 0xadc36f45718d1a 0x1bc1bf880b0cfa 0x205c1c3838d071e))))) (q (q (q (q (w 0x20722c7c2730fe2 0x1644479881714a6 0x9941c945a5861e 0x248c40f42658d9a) (w 0x25d43e688168b6f 0xc5c3f8881f01ea 0x17fe27f881f1af2 0x204a2dbc5b71022)) (q (w 0x6a22dbc5b709ca 0x1d941c946338552 0x1fc418b89028c77 0x1a742768cf08c7f) (w 0x6bc17382a10cd2 0x2aec2cd88170a86 0x19ac24a8a9312ea 0x166e076881f0b6e))) (q (q (w 0x16dc2cd8d791205 0x207c2db863f103e 0x13cc4c481628b37 0xf945e441638a5a) (w 0xc3c35289d90ad6 0x58a1f2ca93092a 0x1e7c0aa83e50186 0x207c10d88130b36)) (q (w 0x86e625881e82c7 0xf96270851d19e1 0x57c24285390996 0x16de13e8aca8b37) (w 0x86c40e859b0efe 0x35e44ba8817035e 0x204c40f83170fe2 0x248a10dc81f1246)))) (q (q (q (w 0x58c408821b0bfe 0x22e41874163903e 0x58c411881f1af2 0x208c2d2881e8437) (w 0x58c411850502c6 0x18144c1421b8436 0x2a6218bca0306a6 0x35e2144ca230512)) (q (w 0xabc33686851ba2 0x208c40f821b1026 0x1624157435382c6 0x58c411821b1026) (w 0x8fc40e42af903e 0x208c10d8813055e 0xd4a10dc81f02c6 0x208c10d88110a22))) (q (q (w 0x197c367416382c6 0x8fe23e8bde8437 0xabe1458a851b25 0x300a1a9c4d30cd1) (w 0x56408944d38baa 0x166e26c83ee8b13 0x36422d2c4cb15ed 0x169467883c1086e)) (q (w 0x161447845a58a82 0x150424a85a507ba 0xda428288c48b4b 0x313c36a45ff81da) (w 0x19b61b48a888c7f 0x1e7c23a84df19e1 0x14c45f181550efe 0x1a1640e842b08c2))))))) (q (q (q (q (q (q (w 0x1a1440984710559 0x264c40942ad8856 0xab424384830efe 0x175c60142ad88c2) (w 0x1a2606189d88d0b 0x3622353c7511775 0x14145ca472f950a 0x1614135857c8ea3)) (q (w 0x186433c83d70a82 0x146c17046138c26 0x1d9624a8e4285c3 0x208c2718af11025) (w 0x1d947218cf11576 0x1d942718d988ecb 0x31723b2c4eb09ba 0x32923b4c4870b46))) (q (q (w 0x17fc40547cd853a 0x17ee2fd86c48fbf 0xc743548721144d 0x1c8634688ad119e) (w 0x255a3f0c2ad0a71 0x7bc391481f8cea 0xbfa391c675103e 0x207e33e82b901fa)) (q (w 0x21de03a83d51785 0x1f7a15dc29d0575 0x12ca454c4950e16 0x208425e84b90cea) (w 0x1c2c40583d90eca 0x26843f844b3892a 0x2a2440989271212 0x208c40b83691152)))) (q (q (q (w 0x1d9441086750cf2 0x1254385880b07b2 0x2082454c4b300aa 0x1c2c4058765115e) (w 0x12544548c5509e6 0xed415683f69163 0x315445888231c82 0xf6425980551152)) (q (w 0x146c3f044b3892a 0x22c606d8d549153 0xa0a390c1550e41 0x231640982838a0a) (w 0x282c48085a90d85 0x310440a853d0b8e 0x20843468819101a 0x163c5bb45a989c6))) (q (q (w 0x12043bf86410532 0x289c2f489270576 0x29742dd85a90a16 0x1efc4678337067e) (w 0x10f43cf84e31042 0x33c424a89b9102e 0x231415684e509b2 0x14b2240c4950862)) (q (w 0x19f41ef458f8e42 0x1ae424a85ff1016 0x22c21efc4e11026 0x1c863cf85a98966) (w 0x38c2708dc91025 0xf7e24080c307be 0xdf22d4c5a90901 0x19f43ef437d8032))))) (q (q (q (q (w 0x43c07184950976 0x1e7c0aa84810186 0x1d9441045a98b52 0x16a4279858f0fbf) (w 0x146467845a99032 0x19f440545158a2a 0x43c07180ed1286 0x145424080c30292)) (q (w 0x1c841ef85a91026 0x280c1c843df8902 0xf7c45488228903 0x16a60a38d990a2b) (w 0x1862390c69d172d 0x3894474461984de 0x33c36d48a9877a 0x191c3538c9a8db7))) (q (q (w 0x24ec06486ad0d62 0x124a064c33d0546 0x8ec131443f887e 0x12740804263864e) (w 0x19d428d84b714be 0x33c014825a864f 0x3343d34493936e 0x31ca478c811118b)) (q (w 0x22b42fd89ef04ba 0x23f6346850715be 0x2292481c02b0761 0x3ac36e49198816) (w 0xec42b40e581ca 0x19ec1ed889a923f 0x127e24f893e9253 0xac416a82ef0dcd)))) (q (q (q (w 0x285c137830285df 0x82373c67b039a 0x15e422c8a111506 0x19a44bb86a11092) (w 0x19ec2a082b10932 0x24de10b821d003e 0xca449b80d705dd 0x19ec24c86690656)) (q (w 0xb62177c2b10a82 0x155c122832981ae 0x15040e682250332 0xcae177801f0562) (w 0x1b242ab85d70c31 0xbfc3348225059e 0x2cc05c86e70606 0x1164177801f0562))) (q (q (w 0x150419585791092 0x91416c40b98cf6 0x8230cc1990aae 0x19a45ce85df0d32) (w 0x8946cd86e7017e 0x15e422c80b90c32 0x7c177832b1092 0x2e615885410cf6)) (q (w 0xbbe0048e4d0fcd 0xcae2ac89bf074d 0x15dc0e783a90336 0xbbc05c85410af2) (w 0x1c43b045df8cf6 0xcae195819b0ec3 0x66430c84a50ab1 0x284436483770cd2)))))) (q (q (q (q (q (w 0x212403086e70606 0xac42a0832b039e 0x177c33d82ef0172 0x155431883f4894b) (w 0x24a46c283bb0752 0x150417785df094a 0xf8444d40b98172 0x243f344a58cf6)) (q (w 0x283408182fe8bbf 0x1866158867b060a 0x242c635837113a5 0x15cc15883050c32) (w 0x15ce05c85830bbe 0x10542678437002d 0x135c2768120882b 0x3f463d86170a66))) (q (q (w 0x125433484150752 0x19ec2b983e107ba 0x160c2ef82b10a82 0x29a46db43e18172) (w 0x2c244ce834513a6 0x177c158867b060a 0x35c1f080b90b06 0x274c0cc8ae2882b)) (q (w 0x177c13784d79a36 0x19ec0e785810b06 0x2d3405c83e10a82 0x73e33d81cf0562) (w 0x73c3b080df0b81 0x2e620a80b90b06 0x15520e7c0ff14c5 0x137c1be426f8782)))) (q (q (q (w 0x1a8a1e0c4970952 0x33e21f0ca11043a 0x1a1220ac4d909c2 0x11f41ff45338776) (w 0x3345354573876a 0x2b0407986dc8b83 0x197434f898e8c2f 0xb5415a80708c33)) (q (w 0x1eea0cdc2db0336 0x23244d087bf1876 0x243f3816f02da 0x2d4c3ed868581da) (w 0x1a8e00487e702e6 0x18042c083c50e55 0x5bc34287db0ce6 0x1a1600487e702e6))) (q (q (w 0x1b2600489990fcd 0xd7435186850f9d 0x1a161b9836f0f86 0x5b42e985970aad) (w 0x2600487e702e6 0x5ce53d8b9b11b9 0x2f1a351c6751bc9 0x146c70346e78616)) (q (w 0x19f437383731426 0x1a2c323863e8f87 0x22b412e8a268c7f 0x17413481d08fcf) (w 0x15dc29f845f0cf6 0x74652d85de80bb 0x37ea44dce4b0bbd 0x20942ef493789c6))))) (q (q (q (q (w 0x2de0b680b6904b 0x1f62458c0dd1161 0xd3422e47d986e2 0x24fe06f8e2888bb) (w 0x122a4c7c69d14c1 0x165c11f448b8936 0x126e1b884d6847f 0x174226bc6771259)) (q (w 0x16b44cf45d18b56 0x264632a8d94925b 0x38824cac2131a55 0x31c6d349998842) (w 0x2f61cf80bc933f 0x27be68d830b1a3d 0x27c614c830b03f5 0x134a506c03500f9))) (q (q (w 0xae460c44d3876e 0xdde1bb8a649427 0x2d02495c92b12e5 0x11dc22f4a1797b6) (w 0x287e1b786ce88ef 0xcec664823312c5 0x296e5be8a5c9447 0x22544048c311115)) (q (w 0xc1468d82fa94bf 0x15042c288e694c3 0x146c62a48e78cf2 0x9042584a638cea) (w 0x1882120c0f511a6 0x11045134445888a 0x3fc57d46218886 0x299e14b8d6a94cb)))) (q (q (q (w 0x1ed2534c41b0de5 0xbb410d457b8af6 0x86e28d84bf1ba6 0x3302535c8e3100d) (w 0x208253dc2e90cba 0x29ac0d78ba912f6 0x25ec5d3830e9507 0x29aa187ca6b035e)) (q (w 0x22ac541886d159e 0xc3e076830f0cd6 0xc3e18789751125 0x20da335cc511155) (w 0x30c2187c30f1b3a 0xc9456d4a6b875e 0x1b8436b82a9015e 0xb41198b670df2))) (q (q (w 0x2be29e8a7f1686 0x12d435f8d031155 0xf14192c72b13c2 0xc9236bc86d01ea) (w 0x3364313432581ea 0x1b442f4835f1507 0x2a0a548c35d10ae 0x2a4445585eb06c2)) (q (w 0x15945414a9190ae 0x2a4417282e90552 0x22946a484c310ae 0xda445544c38a7a) (w 0x130c27985171902 0x3d42308ce30906 0x130e19283c71112 0xba4171825d0e21)))))))) (q (q (q (q (q (q (q (w 0x6bc5618179095a 0xebc403854d199e 0x15fc03283f71212 0x51c3da810f0226) (w 0x215c44e853909ca 0x1404444853d01ea 0x2ba171c4c3064a 0xff41d785a703ae)) (q (w 0x44c606806507ee 0x1ed40a4855f021e 0x3d442b889d09ca 0x22946a484c30a02) (w 0xc3c444853d05c6 0xfdc2df8a9485c7 0x44c01380650742 0xa401687e4861f))) (q (q (w 0x15342a485bf0742 0x13943da45658a7a 0x1e6c3ca81531507 0x22741878565075e) (w 0x123c20d84c3064a 0x333c40380f50962 0xc3e44482e309e6 0xed4495845b19c1)) (q (w 0xc3c45285a307ea 0xb8c2798ccf100e 0x3312171c4c309b2 0x17a43ee82e909e6) (w 0x3d4187c1af194e 0x22942f188ab064b 0xfd42ce8597100e 0xb8c1dd84d919c6)))) (q (q (q (w 0xb8e43680f50dae 0x64c51f88f703f5 0x119c29544c38622 0x44c01386e90742) (w 0x12c425a848f029e 0x215c44e84ff0836 0x2292233c50101ea 0x224c51983410536)) (q (w 0x21b452088ab1a3e 0x1d5214dc2fb0cfa 0x654101452b80f2 0xb44648829e8acb) (w 0xdcc1cc83950476 0xa7e49788aa8477 0x301c33989791155 0x20dc3ae84cf056a))) (q (q (w 0xf142a080b91b0a 0x125c60342d1892e 0x89467082b70d42 0x1fac33d8749183a) (w 0xe5626985330a82 0xf5c2a088e912ce 0x69c58845338cf2 0x3544239860300ba)) (q (w 0x136465e887c80bb 0x134c07a805d19c2 0xe5441b853310da 0x1762a08a151156) (w 0x208460784df0f69 0x3d426c887d05a2 0xe54269883719c2 0xf5c1e983db10da))))) (q (q (q (q (w 0x10dc4ad405d80ba 0x15041dd82d18aaa 0xeec35e405d80ba 0x14b21cac5411b76) (w 0x24c221bc6dd196a 0x72c13845338562 0x1af61b48af88d43 0x362a36bc35517e5)) (q (w 0x31c408a4755838e 0x2af4298479b821e 0x13d629684f51263 0x91e123843b0bcd) (w 0x146c62983d10b35 0xf7c41189678cea 0x282c08b8dc492f3 0x289c3f38a250b8e))) (q (q (w 0x1474411868d14ba 0x166c2798b1b087a 0x28c27287e10f3e 0x203440c89791022) (w 0x168c3f887651042 0x33223b2c58b102e 0x31024bcc5c91496 0x1732259c4b31162)) (q (w 0x173638f876d02e6 0x14ec704803d0ab5 0x2ee42598c410776 0x17344e8861f102a) (w 0x16ec21287450e76 0x206435686a9046a 0x12ce1ef84ab101a 0xd741b98af91015)))) (q (q (q (w 0x13e4259864b0c7e 0x250c25b8817078a 0x14b4298844115ee 0x208c33a84951caa) (w 0x11063ef85a907be 0x12ce27088510fc1 0x4a22adc4411025 0x1ac40bf868f0ef2)) (q (w 0x16a62de8aa913a2 0x1b8453a85f517b1 0x4a41d8872d0e62 0x1ac40bc817f0d22) (w 0x10042de8aa913a2 0x1e6c39a89028253 0x17360798af510aa 0x4a63ef88190251))) (q (q (w 0x10343768a5d18f9 0x1f445c486e50ede 0x5fc2de880d1032 0x18b22fac7df01e6) (w 0x2e240ef871d0dda 0x2d9439c80e90226 0x206407985f5079e 0x4a43ef85bd101a)) (q (w 0x146c409412982fe 0xf7c57b84411046 0x16f40948aa883bf 0x205c0ef88110fbe) (w 0x110428a88128253 0x1bb422185a883bf 0x203440c8bd90c5a 0x2792221c7df0b7a)))))) (q (q (q (q (q (w 0x32e2161c3970586 0xb0c1988a2b0c92 0x14560b1867f0f7e 0x1dfc28a8bb71045) (w 0x75c221827304fa 0x4a40a381df1022 0x2edc3ef41df8fbe 0x208c72d82c28887)) (q (w 0x9cc13e877f0886 0x19fc2de81d70f7e 0x1f7c0b18129028e 0x16e437685a88253) (w 0x20640ef81290c5a 0x4a63ef85bd101a 0x58e2de81d917b1 0x1b420ecc4230c59))) (q (q (w 0x77e1b9898f07ca 0x108c2988155160d 0x202c22886d08587 0x1de21f2c1df0a36) (w 0x206416185bd1712 0x34f2161c5bd101a 0xf94405881108a2 0x17b4161881303be)) (q (w 0x58c0bc817f0bd2 0x154c4118abf0356 0x4a429e85bd1686 0xf7c40841638fbe) (w 0x77e03c8b8682ff 0x2522161c03313b1 0xf9633188db006a 0x208a221c18d1865)))) (q (q (q (w 0x15044b9451596a2 0x377433d858b183a 0xab4270859b0c06 0x256a2a9c813103a) (w 0x15041dd858509c2 0x157c3f88129102a 0x27343d241298c3a 0x213c26c892907c2)) (q (w 0x19ec2a08c97077e 0x2edc40a43bf8b26 0x154c30e8129077e 0x377441085151026) (w 0xefe411817f1046 0x7ec4a0823d03e5 0x213c2c38da3031e 0xae452041f3838e))) (q (q (w 0x8246d184430f4a 0xefc3df81f30b26 0x135a0f9c30b038e 0x58c40e82098b16) (w 0x7cc3f883bf0f7e 0xf862c184d6847b 0x4a41e288b51025 0x204440e8e43072a)) (q (w 0x20543df83bf07c2 0x20542c281f3047a 0x25dc4b64129847a 0x11f45c6423d844a) (w 0x4b42c583d71c82 0x169440a8163103a 0x4a40f983bf0fe2 0x11e4351855a825b))))) (q (q (q (q (w 0x4a61df8129025a 0x1aa2096c0270741 0x4b20f9c529084a 0x53c45a80ef120a) (w 0x1104408439589fe 0x1e42b243a184ce 0x208c2cb82ca877f 0x19f440881290cee)) (q (w 0xb2a1f0c3a11026 0x4a433b88230eca 0xe84409867d1022 0x27521f0c3e1102a) (w 0x91435589570c92 0xcc432280ef0b76 0x208c4c78b150826 0x1efc14c85a30596))) (q (q (w 0xf8427188210252 0x12ca1f0c3a11026 0x1fc41d088130146 0x165c40a43e187c2) (w 0xf8441182cb0eca 0xf861d088130252 0x181c2cd417f82fe 0x208c1b9851b0da2)) (q (w 0x204c1f0881102fe 0x2b9c408417f8742 0x12d21f0c3df124e 0xa2411d441381de) (w 0x86c1f7423b868e 0x263c25980a31022 0x1fc41d088130cee 0xf84411421b8616)))) (q (q (q (w 0x86e094817f0436 0x27dc33083d10f85 0x374c2cd428993fe 0xe84409867d092a) (w 0xe842cd8812868f 0x1ab447b8a9c87c3 0xdcc5bc868b0d3e 0xfbc62c882287df)) (q (w 0x86c40e87bf0a6a 0x205c0bf83471022 0x204c27188210252 0x2edc68b421b8742) (w 0x86c25988230596 0xe8440984e31042 0x2044094817f103a 0xa40c4421b868e))) (q (q (w 0x28d412a81e503c2 0x2c6c38789010df2 0x29743cf821f0b8a 0x1a344938adf117e) (w 0x28c259882309ca 0x10f410d87f102c6 0x20741a3881107c2 0x204c271882102fe)) (q (w 0x205c40688190742 0xc40f340a38252 0x156c408402b8056 0x16345a041299bb6) (w 0x15c0ea41638532 0x16640c781fb0406 0x259c094417f851e 0x49c0a241899046))))))) (q (q (q (q (w 0xf1423b86af011e 0x16ec0a48d0b0e56 0x1b44320868b06ba 0x14743cf8a470d96) (w 0xab42cd84e50c0e 0x202c07a81290f7e 0x204472188210146 0x1fc2093c8230312)) (q (w 0xdbc1498d1908a2 0x166c303851d0da2 0x1efc0938673102e 0x208c051880b0252) (w 0x202c22983df024f 0x67a093c1270146 0x17a43f1419f88fe 0x170c46186a883ab))) (q (q (w 0x1b94388840d06ca 0x2ccc06287d50dc6 0x3d40878113004e 0x14e458d81ad028e) (w 0x139421e851d0f3e 0x203440c82ad0b36 0x4a440880a31016 0x49c40e8e431042)) (q (w 0x106439041279046 0x49e0c481268253 0x189c315822f0e29 0x86e1ef81268313) (w 0x49c3ef80a30629 0x232051c21b1022 0x9b455180a7085e 0x2364e9834d04c6)))) (q (q (w 0xd44157897116ed 0xd7457c40a78532 0x86e1af8cda824f 0x18042a085830e0d) (w 0x26ac1bf42638ce6 0x28a136c273053a 0x268443142ad93a6 0x98e41487f904c6)) (q (w 0xb2e241858b142d 0x348218aca3f0145 0xd4405143478906 0x28c478893a86ff) (w 0xcc43e789d31406 0x145c28e84c68743 0x38e44858b6287bf 0xf8618887eb13a6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150185501824502583400235148558340),(3,1491011),(4,16980418723),(5,2679109),(6,1044942872199299092),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,2147663877),(21,37936372719621),(29,2072663),(46,9298203975272126283900),(56,80273342496881),(65,224307217989731),(70,3874408230342189728021400932909188),(74,17047003262),(81,1474612),(83,9335137969974447317154),(87,144296839433615389063801394304991000436742),(91,896314743211597958),(92,127008962437301),(94,262466260464953687277568049156),(100,309519165776075728998667452445),(104,136904567292102),(105,846777897163399315),(108,6936804533563372576901),(114,218257487486980),(121,47831507533831),(123,12396716474022498664464),(125,1108009218089869462),(131,216060880781411),(139,262466865186185465618499870747),(145,8892375578158698905764),(147,12818243634),(148,9408947495057036656859),(149,846777347407741103),(150,2150190460839210870385626239385618),(153,13154820243),(159,3210017225841173512199),(160,1026940575633997924),(161,6375858196),(168,85771571437601),(171,14966071325),(177,1148550411634475177),(178,7932928714643804070023),(179,138849662396992084963562174950457332613124),(180,101167217836179),(181,1085468127658262688),(185,110621361578704934185582662),(187,562979093835259945),(191,596756620619618681836570779817),(194,10773132750418941878276),(195,10773348923201055662084),(196,279807698249605407915045617680),(203,1085495067303870637),(205,69217939977471082215030897),(206,810742502202318980),(207,8892362091551488606377),(208,1026915284316102788),(209,490930293943975942),(210,1026919682631049348),(212,2150098843603716459575852614696964),(213,508963389318750249),(214,68727060406301),(216,138553499181212),(219,7181353014),(220,10847144912193109426215),(221,10847144907794660253702),(222,55528558764037),(231,8523364137141049639047),(232,127558852305022),(233,1035923583082487942),(234,131404458352765),(236,508966136688713776),(239,1044949476517945477),(244,309517048790782801246886854678),(245,981902929958592674),(246,22542136016913),(247,9408979023553701060770),(249,563017030140936269),(251,1085471976418877609),(260,1148550411634270370),(263,64986552030355444596727918),(264,37480611392548597035008028),(268,8560329651539981877303),(269,144296838723718670210980275740364159229956),(271,68727664943181),(272,609131486839735713014007734304),(273,262474118076930293647676858374),(274,102266259734690),(276,4685981960860659458085),(278,68727664844877),(284,1139528916916560034),(285,5172623587974355405675666850709661),(286,631419243840500862888850063522),(287,132506520756400),(288,262474119257706582842947330054),(291,138554371768461),(294,62127776063527),(295,56628540219439),(296,220702222412103702),(297,9408965501757622247605),(299,30239925592079),(301,30240126828564),(304,1085497268139057319),(305,5172611205249010710550919363870782),(306,5172633493308612027640250214351032),(307,794711),(310,72845676635438720129359913),(311,8707908163813708087502),(314,9408924967160140701858),(321,1040481),(323,1148550411634450594),(324,9408920465211928273065),(328,102266460979345),(330,9335137996364538290321),(333,5111637692952489403676742269411452),(335,1144052852139417655),(342,103915527094324),(343,1139543212245262498),(349,1085498367919530129),(353,118210654445701),(357,1148550411634614434),(358,68723033800733),(360,9298240004618901536964),(367,314474553411864057212368863295),(368,77078356133924276428005582),(369,9298172440721838891063),(375,1876131),(376,71335183677961894102401192),(378,15503908959),(379,564556275180358766080402579485),(380,855785096552431766),(384,1107989974220185750),(388,1026920227353051177),(391,9408303396185937616918),(394,125906632122420),(395,5111763977345377460462385349542045),(399,33539064520742),(400,132506520838351),(401,262462330902642123870004674578),(402,1148474535667228713),(403,9408852905718818717830),(404,846776247694688403),(405,594281345004146879235148103814),(406,563017031214342189),(412,238715522013962260),(416,55617339782623201728381015),(419,8892366595151720120489),(420,4685981958111276490793),(421,6789217066326523355284),(425,9076816020391130185906),(428,68727060865084),(429,139100570279988),(439,140200551743650),(443,631423775873361286408464285858),(444,1148544910922014895),(445,5838733332),(446,98966516703367),(447,16980090932),(449,314470321470438058718614994988),(458,3911173667720398561356),(462,80273342496835),(464,963874235783757879),(466,8560329707622524969126),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(472,178125984538628),(473,178127595151364),(476,1013422629388877957),(479,8560320675682782093445),(480,120409678053511),(485,1468229559387799623),(486,1468220762757849094),(487,1468229558850871302),(495,9408852910117939150934),(496,9297974260351022186620),(497,1035945575865442438),(498,70126147096801536703266953),(500,8389042205),(505,8560320673483221794948),(515,9076811512392852299911),(517,9298244455434923311200),(518,15053020595190753755202),(520,923326993851793540),(521,6308945990),(522,123708883927080),(523,932334193106534532),(525,51682885427219),(526,986377388634980484),(527,819750800968704151),(528,119860593524899),(536,14094540948),(538,132506520756388),(539,2150175604651639207684296268627972),(543,56630687965263),(546,69827377619015),(550,38387453479846891496267846),(551,563012082741321796),(558,99517749108905),(563,76166901892176011747319848),(571,72846562295392469364818062),(573,1080987620258488526),(576,57430765626243213715308701),(581,1108009218089869447),(585,30240126795781),(589,1031429330310701218),(591,1108009767845380243),(594,8560329705974398378119),(599,262474119405294048980687765580),(604,122060220711062),(607,123709488226454),(609,8560320674033044865186),(610,74356870952116175904710688),(611,981902380337037398),(617,132506655170765),(634,123314603042287726832926752),(635,67625804152854),(640,56630687752199),(661,8560118009301302583429),(665,7932928714644005372054),(671,1071984270166769830),(673,15436906723),(679,47832447131665),(680,64987068543702455215636612),(693,9298167939327006572692),(696,38388006967739144835973183),(697,132506722082952),(701,702629718503645212),(703,1823994134915096582),(708,53327790481416),(711,4686036002956274024500),(712,16711999672),(714,616566985794377865346520776836),(720,15905841277),(729,108864805150729),(730,47831507435527),(731,62125158744081),(736,29139004432392),(742,26296940792502049325711378),(743,14905527719491078291500),(744,37480722248663321169739820),(751,1966243),(752,140204712960173),(753,4685981958108659130390),(754,1135039063399170220),(755,1135037413527748780),(765,110621398517234025747955790),(766,13503584177088541343790),(767,8523620407),(777,9372026984762030350542),(778,1144046262788341934),(779,119989097627480888594112530),(780,77078282310919730769502370),(781,1144045712428351662),(784,69827377635407),(785,76171182117838041390915780),(786,53332622835729),(793,2150098842696874520912291057254404),(796,2751643665),(797,72844791241307314703458466),(821,1144052852139155509),(822,69827377872951),(824,16712081591),(833,136905708413112),(834,17114325164),(835,2068969203677620443952951140073476),(836,14430011413),(848,71938096854073946101891207),(851,463924641380319239),(858,132505782591621),(862,8523276338),(868,15503483006),(872,140203706269886),(873,9408979012556504391863),(875,1148557005952581805),(876,8523276326),(877,1769950940997263366),(878,1787965337157812228),(879,609136019573644462334842126504),(881,1823994134176776196),(882,1842008532686258180),(883,1107986125593895081),(884,19948751844240868136501252),(885,140200014946439),(886,68726255394893),(888,1108007568822427798),(889,19949194611137382822494212),(891,3318043),(893,3252517),(896,262460819745340580137078677510),(897,3285287),(900,1769972931565568044),(901,118211594346631),(902,1783483730447679532),(903,14352044320389790793794),(904,1819512527466643500),(905,1842030525603495980),(906,32038674262801896899411984),(909,3350833),(910,14499618272979467206722),(911,14942340130748496445506),(913,9408979020803647135906),(914,139104396026004),(915,1085495068646228164),(917,47833453936695),(919,1139543212245237922),(920,3252549),(921,3318085),(923,32039854985043497655132164),(925,3252551),(926,3318087),(928,1801492083522560018),(929,1837518131762454546),(930,14610298737421724516418),(931,3911173669917072728105),(932,8892375605650314944687),(933,262472305868950137102397882384),(934,69826370846779),(936,8523620432),(938,8560329682882506596488),(939,80273342496875),(940,756685010740740136),(941,1026900988382969956),(942,1134987379439861884),(943,1143994578694602878),(944,131951194325124),(945,69826370846771),(948,132507124441233),(949,963850593599782998),(952,819735405523927094),(953,1035908187637710950),(954,1008886589873487968),(956,32039854985043497856811012),(957,657604719426961424),(961,3691397158),(962,8523224525002107011222),(968,122608365330557),(972,8855419053362740609158),(973,15089828501748629897236),(984,572025877991931983),(988,454892702778163205),(990,56627600588807),(992,463901001544704022),(994,563005482785480745),(995,9408978987815210918053),(996,1108009217821368518),(997,54429382639636),(998,1085471976418680977),(1000,5839044627),(1002,47832446869511),(1003,15101182115),(1004,100617059377302),(1006,51682885427238),(1010,47832446959624),(1011,69827377741871),(1012,1026936175842361509),(1014,16712122609),(1019,486444288650321940),(1025,9999933472),(1031,486444289657053225),(1037,39035414544391),(1039,968375087236694163),(1042,127555698237603),(1043,454900949786730537),(1049,68726724984891),(1054,123160269340878),(1056,2150098844208105591415721020260358),(1058,132506520920200),(1060,8560329705973257527462),(1062,16107003984),(1066,342311506978865158),(1068,69824827285557),(1070,77075810226508334890238102),(1075,1085494518890414276),(1083,1031438677770051719),(1085,1139537711398051893),(1090,55617339886213690410459230),(1095,9297974247153996890166),(1100,74357424264358147300638888),(1101,139103590449315),(1103,9076626847213997441172),(1105,3763527634444456624148),(1108,1040449724644516002),(1110,69827377741886),(1111,69827377741879),(1113,609136323133165828765366542398),(1115,1148536116574019782),(1116,69827377766455),(1117,21103644531929143198848045331077283846),(1118,1071984270166614182),(1119,572025879736934462),(1120,140203706269907),(1122,963856087936049173),(1123,51682885394454),(1124,34088551882774),(1125,47832917008437),(1126,1148539965200285846),(1127,8523849788),(1128,6936791021115222950025),(1129,47834259308599),(1130,14094073989),(1131,14094344325),(1132,1148557009375518910),(1133,70126147096801536703266948),(1134,60480052568134),(1135,623994625993192159646647156905),(1136,13540387581146570522690),(1137,2039977),(1138,7932991772179975872532),(1139,127008962699430),(1140,15503909014),(1141,130857387729111),(1142,1085471976418902185),(1143,140204713017532),(1144,963869286773473301),(1145,16712081592),(1146,1112492474403037332),(1147,102266461036706),(1148,77077913155334386374942752),(1149,1085495068646211720),(1150,21104030011616605038841566175724806188),(1151,1013424278723928224),(1152,262470492037476332793191841836),(1153,178125984538633),(1154,6308945939),(1155,16711606453),(1156,1085491218543353992),(1157,103366442524819),(1158,896315842521899142),(1159,968383332164452484),(1160,9408695262688423854230),(1161,114362968227976),(1162,9408924974859943280809),(1163,828762948898201733),(1164,9297771570876174336096),(1165,8560127020898335375496),(1166,563012082607079492),(1167,8322211907),(1168,1148519070989205558),(1169,17114800312),(1170,572019281996005438),(1172,1044962122311065735),(1173,76171219038349435975893189),(1174,33854018585804027250196524),(1175,8523538487),(1176,123314603042287727034253344),(1177,47832447107091),(1178,1085468676608802952),(1179,16980230240),(1180,68727664451613),(1181,32989040254996),(1182,562980193548083220),(1183,1044961019980849285),(1185,135254830145686),(1186,16845348924),(1187,454896551270432809),(1188,127558718603428),(1189,53331682893841),(1190,9371914363979785339006),(1191,105007051849766),(1192,572010484829143110),(1193,34088551882790),(1194,1148557009711120606),(1195,9408947495606255190178),(1196,139652338819167),(1197,76171182117838041390874820),(1198,454892702644117542),(1199,130300517498940),(1200,100617462030469),(1201,32989040255012),(1202,563012082606768164),(1204,55529833930793),(1205,968383331761438748),(1207,96767761178685),(1209,76171219038349435975893196),(1210,2040039),(1211,1148555905367113890),(1212,572025878931587117),(1213,30240126844950),(1214,5838733320),(1215,62128917299217),(1216,14026547232),(1217,76171219038349435975631020),(1218,12684599418),(1219,22542136033297),(1220,10133700628),(1221,68727664648261),(1222,846777897297813668),(1223,140202833830071),(1224,626473528865958842727098843298),(1225,6510215185),(1226,70126110077203803356389545),(1227,563012083076866116),(1228,68010121102126211715170406),(1229,13825712261),(1230,828761849185280148),(1231,3557064723),(1232,56629010030633),(1233,69825297104947),(1234,6510329885),(1235,8523595835),(1236,14966071328),(1238,30239321489415),(1239,1126003273486491802),(1240,9999482902),(1241,1148557009711120574),(1242,1121513967375269942),(1243,29139205685253),(1244,1040455223410835663),(1245,391851654179504150),(1246,463918595073040425),(1247,1044961022799282309),(1248,68723503702036),(1249,98410317651988),(1250,68723033915421),(1251,68723168157725),(1252,69827377405981),(1253,1085497267938148548),(1255,139652338819104),(1256,68727664943205),(1257,103915996954786),(1259,1044949475913932933),(1260,14430011540),(1261,123708884222085),(1262,140195182403647),(1263,1085498367650930864),(1264,495452589698629654),(1265,7010591509857741045905),(1266,9408686255487759679633),(1267,572024230469492830),(1268,614087781132905173920030982280),(1269,72846599224890719823233164),(1270,14362534021),(1271,8523220018653700628642),(1272,8892375579258210533540),(1273,15101182085),(1274,1108009218089869510),(1276,118210789040275),(1277,135254360244374),(1278,83015275544584),(1279,1148555359034204343),(1280,103915996954748),(1281,103915527094429),(1282,60480052568102),(1283,56631627227183),(1284,118208574161029),(1285,314470321470415540720478142508),(1286,756695456772333702),(1287,6789217052029919043685),(1288,1144046262788087982),(1289,8080498149338322731155),(1292,495452588557656105),(1293,47832715681845),(1294,572025879535558743),(1295,9408965512753543741602),(1296,9408924946269285400736),(1297,572025875844210733),(1298,563017030408970269),(1299,69827377872990),(1300,1085491219684516000),(1302,574473998380395573308752715798),(1303,10773132750418941878293),(1304,1144052852139483223),(1305,1144052858179518559),(1306,69827176046639),(1307,9408875406123628560544),(1308,16712081589),(1309,9335137969974581412000),(1310,8523251547150365376687),(1312,1148519072331612326),(1313,6936804533563976507539),(1314,846777897163235461),(1315,9408947495607328972962),(1316,1148557009375502524),(1317,55531914371117),(1318,69827377684542),(1319,846777897163456533),(1320,9076843046387410083975),(1321,572025879736934494),(1322,1022420481855627428),(1323,1022418282630906004),(1324,1085498367449768112),(1325,314474553079719074496292274222),(1326,8523849836),(1327,76775276074715941461065781),(1328,74355690229880072573337762),(1329,1148541614467727495),(1330,7932955736241568268423),(1331,1044936279962452113),(1332,1906761924259398075710938697220100),(1333,887265758219247657),(1334,9408978989464948195503),(1335,122060220211335),(1336,1044962121102721159),(1337,3800484172986658979881),(1338,14610330271413866733609),(1339,131949919002691),(1340,828762948495474838),(1341,621520257440857817149086294038),(1342,140200014946454),(1343,56631627382820),(1344,12282405021),(1345,138553565610012),(1346,139100905914530),(1347,1148553160883159219),(1348,69827377872958),(1349,114362363740231),(1350,9408924967160140628130),(1351,9408947485154249990166),(1353,16712007895),(1355,62125158727697),(1357,1139511322381402272),(1360,12012994615),(1361,7047444454062500708488),(1362,846777897163571333),(1363,1085497266528452719),(1364,68726725320740),(1365,62128917159968),(1366,131957302001829),(1368,2150190453584585897409895756611588),(1369,1148557009710866622),(1370,1787965339640979460),(1372,8389492787),(1373,140202162667727),(1374,123314603042287727034376258),(1375,59380540940324),(1376,22542136090629),(1377,495452590638030889),(1378,6510305312),(1379,127008694296791),(1380,8523595831),(1382,16107003952),(1383,572013783363805225),(1384,138553766846531),(1385,936862535100989575),(1386,114362498031749),(1387,123709488226324),(1388,98530332310453589293457414),(1389,4161200147),(1390,69825498669088),(1391,69826371084375),(1393,103366375415972),(1394,2150190453584401461496005454520324),(1395,8523726935),(1396,454896551404675113),(1397,8389099579),(1398,1026918033095172228),(1399,463924642386993193),(1400,8523620384),(1401,3691249672),(1402,342311506240749574),(1403,15503966423),(1404,4161200178),(1406,1144034165945630846),(1408,140204712902839),(1409,2064491),(1411,4612172435777533607964),(1412,103366375415956),(1413,9408965508355497582782),(1415,97926976340410231442186276),(1417,1024107),(1418,1148521271354851497),(1419,25994783133581884581265412),(1420,9999482888),(1421,8389091357),(1422,69825498636320),(1423,33853833920188962826453008),(1424,69518990471414865811882025),(1425,277330608654923736974124138512),(1426,72539681652918763341316112),(1427,423386197420032007),(1428,122060220317767),(1429,140203236532439),(1431,9298127387684947132540),(1432,968378385771700374),(1433,745559),(1434,68726255132717),(1435,463924644199129120),(1436,103915996545052),(1437,139100503318676),(1439,2150158270771006118243477641109550),(1440,9408924972660920287408),(1441,59380540940356),(1442,140204713017525),(1443,139100503318692),(1444,1148550411634589886),(1445,495452587550908438),(1447,8523702366),(1450,463926293533294599),(1451,8892375587506359509128),(1452,563009333827641365),(1453,108312969494662),(1454,76473671809121789301661864),(1456,1139548160852983981),(1457,9297974246605583335548),(1458,3763487110841554223108),(1459,88255311515560969450618884),(1460,3691249684),(1462,819752446477123600),(1463,1144011620587798544),(1464,122408425186410819356295234),(1465,1107989974287311011),(1466,53331481591825),(1467,132503634845858),(1468,140204511576247),(1470,309519165997544756919495245870),(1471,99515802632220),(1472,1080983771162443888),(1473,486444291670548557),(1474,14429888645),(1476,8389492827),(1478,127557309087877),(1479,69825901027369),(1481,3726584609449915523078),(1482,6510329936),(1483,77078245480486929828659406),(1484,140204712763580),(1488,463901001746030614),(1489,8560302678328783331490),(1492,16711868597),(1494,9408965512754818957487),(1497,17114800360),(1498,2576128491667288936085707345477676),(1499,69827377897573),(1500,12027772588649064611918),(1502,17614360195764928077450771906454241284),(1503,56631426162767),(1504,140201759989950),(1506,53331683303456),(1508,140202431144134),(1509,16980295843),(1510,631423777164660361275428536358),(1511,8389287996),(1512,6510272544),(1513,108313439436965),(1514,123709957988512),(1515,1035950524204638342),(1517,1148550411634221218),(1520,8523620381),(1522,140204713033911),(1523,2150098844208105591414070947512326),(1524,68915560935102388437680260),(1525,12684615805),(1526,1085497268072390820),(1527,815243901531111464),(1528,9999933469),(1530,16712081623),(1533,1035925232349929606),(1534,569509848836932696514374058118),(1535,1085497268139466928),(1536,132506252460192),(1538,5839020087),(1539,9224480049372071608498),(1540,6510215197),(1541,7268863942938726662278),(1542,29139205857302),(1543,53329870954518),(1544,262460819671553603842240454660),(1545,1148550411030347951),(1546,6510272541),(1547,30240126795805),(1549,1071984270166909094),(1550,1108018014988288207),(1551,1148545463832297679),(1552,1148555360108077278),(1553,123153825849411),(1554,5839020054),(1555,77078356066365882695024742),(1556,1148548761964372158),(1557,1148550411231813822),(1558,1121523861839069224),(1559,1135039063399170237),(1560,463926291520200745),(1562,136905774383158),(1563,15369650324),(1566,15369142419),(1567,139105000063149),(1568,15369691284),(1569,8560253110688288637014),(1570,129757943210148),(1571,1108003719927685270),(1572,252559716987521837668862312452),(1574,4161200181),(1576,8523276341),(1577,135254830145734),(1578,1108007568553951367),(1579,1108003719927357575),(1583,855787295105359966),(1584,123709689569415),(1585,423386197419933718),(1586,628947897750361596845895303334),(1587,69826572509251),(1588,132506252460177),(1589,8523251547150365376678),(1590,8818588628804915822788),(1591,9408884439714182652111),(1594,1071983720276615239),(1595,76473745681695617137934504),(1596,88859848212345678522023942),(1597,99516138307731),(1599,423386197889835030),(1601,1139542654636695573),(1602,3557007382),(1603,131955221045360),(1604,68727664451629),(1605,29139809861637),(1606,139104060465309),(1607,68723033915437),(1609,391858251249369095),(1612,8412679160296561352741),(1615,1008926177124515936),(1616,262470492037476332790507159556),(1619,495452587550883862),(1620,122060220588179),(1621,454892702778335252),(1622,8560118009301034123397),(1623,1144013269787705364),(1624,572024230469533775),(1625,1031427681043259561),(1626,119687567288493311217205314),(1629,8523538514),(1631,124809201172684),(1633,486445391383273513),(1635,69826572509271),(1636,69827377856572),(1637,8191322725117680476198),(1638,463918594066391081),(1639,463922444504588329),(1640,572024230469492833),(1641,69822679662614),(1642,342311508388257798),(1643,69827377356839),(1644,279807395833728110513388732462),(1646,17614360195764928077464284904494039061),(1647,981897982156128310),(1648,1135026966690889852),(1649,1135030815786934396),(1651,1035947774888738918),(1653,1148522921024987298),(1654,1148517422124515488),(1655,9408924975409564999842),(1657,17593662578695),(1658,9408920465212465315952),(1659,69825297080375),(1660,981897982156013608),(1661,5838905373),(1662,846777346602320032),(1663,68723503702052),(1664,101167217795220),(1666,1085497267669303465),(1667,508967236468842544),(1668,1946337300),(1669,5838708756),(1671,69521647352037471857410101),(1672,9408924974858399776943),(1673,981897982155915292),(1674,563001636575395866),(1676,1085498367180931241),(1677,105015642783906),(1678,508963388110798895),(1679,8523251547150365376681),(1681,1139543209158287529),(1682,1031423831812882568),(1683,69827176570927),(1684,490925348289396781),(1686,9372031488361724780718),(1687,8892186430823780860064),(1689,1946337288),(1691,9076649365212134449314),(1692,609122116668419431171762397271),(1693,47832447057940),(1695,7010609525906457469073),(1696,2150175607069896720337864199553028),(1697,127557308579909),(1699,495452590436704303),(1700,508963389318815791),(1701,62129655373872),(1702,252559716987521837668862337028),(1703,1148557008704381135),(1704,132506654990502),(1705,631422266376491896438263136413),(1707,1112516666678870180),(1708,609126650177158998776142250116),(1709,1035927981732978822),(1711,262469283111634195767028449286),(1712,1085495067438088367),(1713,17614360195764928077432756408097587204),(1714,69825632911422),(1715,37480611401557445557133340),(1716,626470506219260302796833235106),(1718,508963389520404559),(1719,1148557008569884834),(1720,2292174748450383325177172637827076),(1721,53329065590801),(1722,53329065574417),(1723,1085497268139065489),(1727,47832312840221),(1728,132506654990512),(1729,1148541614467727558),(1730,1044961022799421573),(1732,1139543212245352610),(1735,22541934690321),(1739,77078356160951372085706926),(1741,9408884439714383716527),(1742,2039991),(1743,508967235126427693),(1744,238718270792957957),(1746,5838708744),(1748,1067408640581115924),(1749,1139530566317965352),(1750,139102046715944),(1751,140204712779959),(1752,6789226074624819962001),(1753,571983915489803958286568579094),(1754,16979877916),(1756,62127776047141),(1757,15504023716),(1758,454917441991213061),(1759,586853704731351957705168593062),(1760,69826371108911),(1761,16980230172),(1763,1842008535035191302),(1764,6509740052),(1765,252569087675446006927650267140),(1766,139103254085660),(1767,6509740040),(1769,1108009217821393103),(1770,17047404641),(1771,123160269340877),(1774,139103724535895),(1775,69825095983126),(1776,571987392802971689),(1777,1080956829100482672),(1780,391843407708028957),(1781,56628540252201),(1782,819747499681701928),(1783,950363987329343654),(1784,1182079708640136682584413127151059828226539524),(1785,76471531784136808924979350),(1786,436896996301971476),(1788,1008906380612730967),(1790,140202833731759),(1791,132503433453731),(1792,486444291670188037),(1794,1080962874132324381),(1796,810733704968315012),(1797,628946386445504106124769886382),(1798,65894242622850078675615876),(1799,88258853303950413241057284),(1800,69521647162848902702866473),(1801,139654956302364),(1803,1031425481885761669),(1804,127557309071495),(1805,139103656788064),(1806,702640710263947284),(1807,123709488226464),(1810,7932987261437885997188),(1811,13758783636),(1813,968374535534575763),(1814,122060220711091),(1815,74357129229031411410845828),(1817,37783470270965980770877486),(1818,8301890618265246646429),(1819,117657878831238),(1820,815247201408401556),(1821,8412679167448890220630),(1822,8412679160297299820596),(1823,127558852304982),(1826,463926289976598566),(1827,140204712845475),(1832,572025879736934455),(1833,69826370822199),(1838,8449626707037906772028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742139 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec08981530f29 0xfbe2c9891b00ca 0x12ac171846710f9 0x237a217c03b03ae) (w 0x130c1cc816109c2 0xa6c54085a30532 0x1fac158845d1a36 0xd04452429b8622)) (q (w 0x29044558a330536 0x12ac21788370562 0xa6e01d88930622 0x28c2217c4ff10f9) (w 0x70c1f044418076 0x2fc43da41c38392 0xec3f58e3901ba 0xac422e89ee8393))) (q (q (w 0x114668587b48887 0x51c1c883ef1671 0xd740288c49004e 0x31fc25a87dd0836) (w 0x157c18881d710ae 0x164c30c43ef81ea 0x19cc1ba860f0daa 0xa141f784f30882)) (q (w 0x724109821d0496 0x1fac0e18443106e 0xb8c21741c38076 0x69c44984ab0fba) (w 0x7260e1829b0076 0x20dc0df81c507c1 0xec0e1829b0392 0x17ac4a889188387)))) (q (q (q (w 0x7262b6856f0c9a 0xa6e26c8ce307ed 0x2c221f0ca8108a1 0x1ed43f589d317e2) (w 0x20da1f7c8371502 0x68c53f43e187c2 0x68e4448abf0f7a 0x229403282830815)) (q (w 0x14442a283410226 0xb5c0ba81a30292 0x38c1f080c3018a 0xc1452082f91156) (w 0x20dc54087b50562 0x12ac0b481028683 0x224c1a081cb111e 0xac41f78371147a))) (q (q (w 0xf864038837060a 0xf1414d8b1d10f9 0xf840d185450392 0x78c032810917a6) (w 0x30c06282d702ea 0xd040d38a810f6a 0xc141588a3d1126 0x201c109883706e2)) (q (w 0x35c5b141a387de 0x1ed40d18d0a8393 0xb5a0d1c8371502 0x3fc59781c91412) (w 0x722109c86d0562 0x84c17f889f18ae 0x68c43684950cfa 0x68e41b83050562))))) (q (q (q (q (w 0x1ed4109c0ed1a11 0x23214dc0c301ba 0x1e540328aa30072 0xd3c3f586390226) (w 0x52407683811402 0x201c16a82d71672 0xe60d1829b0346 0x49a046c0c30425)) (q (w 0xe60d180390542 0x199c15a88d70eb9 0x10ac67184f08427 0x21b446983c507ee) (w 0xa6e2468495099a 0x15342a584270b99 0xfc14d84a88683 0xb5c16a834f006a))) (q (q (w 0x12c201fc1c90426 0x172109c0f509fe 0x12b4109405d8b0a 0x5a43ae42138fba) (w 0x7201fc1a3007e 0x2fa214dc48b080e 0x229403280c3108a 0x5242f18af31a12)) (q (w 0x13943da801101da 0x196c24a8a631156 0x68c40386791126 0x23421843e1807e) (w 0x13943da83e10536 0x23624a803f0346 0x1ed41ec83bb11c9 0x21f418480c301ba)))) (q (q (q (w 0x21f41848c410956 0xfc40384ab011a 0x6bc10989bc811b 0x76c1a0421390fa) (w 0x372c150864d05ce 0x1b406180c517d2 0x1744448113021e 0x21f40aa82131126)) (q (w 0xf8607a880710ae 0x1bc3ca815f13c5 0xe44038da50fd6 0x44046886d07c2) (w 0x1e5201fc1a3007e 0x2ddc14888a5152e 0x1e52148c7eb0722 0xa440a3815b130e))) (q (q (w 0xb5416d82b302ea 0xfc59c87b501ba 0xe4046886d01ea 0x21b201cc1a3100e) (w 0xfe08980f51882 0x34ec0d789330de5 0x310402e886d1126 0x215c4d6803f00da)) (q (w 0x37415e814f100e 0xfe0d1887d0f6a 0x373a017c02f0ef1 0x21f4403830901ea) (w 0x1cd420083b0811b 0x19343728b650a9a 0x12c420d84b503b6 0x1a407a87dd199e)))))) (q (q (q (q (q (w 0x23427f829180da 0x215c01f88890612 0xfe40381a310fa 0xfa046c92f10d9) (w 0x338201fc7b509ca 0xe4628b851d09c2 0x26e445285e31125 0x13642708ce11452)) (q (w 0x310418443e1892a 0xa4444443ef8956 0x215c27f811300ba 0x84a02ec0ed100e) (w 0xfba109c86d05c6 0xc9a148c10f0186 0x22ac53184e103d6 0xa4443e83e109b2))) (q (q (w 0x3b416e87eb092a 0xe44242853885c7 0x17431c887d0f2a 0x21b4109829f1126) (w 0x201c076814905c6 0x1b3a01fc03f0346 0xfea02ec6730d3a 0xd946a641a39152)) (q (w 0xa7e15586328427 0xb8e27e87b1095d 0xc9e1a880a70735 0x238c4348acf1009) (w 0x248c44888a71752 0x241c51c88350b22 0x2242189c0a30626 0x367441a439192ea)))) (q (q (q (w 0x33d45ea8b8087c3 0x4a628f812887df 0xf864028deb07c1 0xe42203c06f163d) (w 0x23521c8c8e307c2 0x29ac25440db81b6 0x102e49788a687c3 0x19121c8c3910625)) (q (w 0xa74243839719de 0x225466688088837 0x1652217c83910de 0xeec61b8949007a) (w 0x25d470844318b3e 0x1fb432b86590862 0x30c1f04441857a 0xf8627e88c71956))) (q (q (w 0x5643c08b6d1aed 0x1c55f83410b76 0xf84074817d0a7a 0x10bc2208659199a) (w 0x167c4ba8bb30fda 0xe4447188f3061a 0x314461a40e98626 0x2ecc3f6842f01d2)) (q (w 0x238c479830d12ea 0x37b418983910b3e 0xc344ba8bb3085e 0xe44471859f11e6) (w 0x25bc57440e98626 0x6bc539895304e6 0x21843fc89b510c6 0x195c32c843101d2))))) (q (q (q (q (w 0x238c15e89750fda 0x3a6189839111e6 0x8bc6f0831f080d 0x29cc57481e30b56) (w 0x8be0d7817d1986 0xe442cf8a9301d1 0xc5e1c4831681d3 0x25d4340866f10c5)) (q (w 0x195c32c8430863f 0x2f5c02c88fa8683 0x10ba203c48311fe 0x238c4ba8bb31526) (w 0xc4c1c882dd0b3e 0x2ecc18688388863 0xe44218859f11e6 0x138c06889728863))) (q (q (w 0x138466f845b08ae 0x20ac2418c010996 0xe440748d9d0b3e 0x5041178ce68887) (w 0x344495845b19f2 0x25d4271840707ea 0x300424184cb0b3e 0x42a068c4e111c6)) (q (w 0x2a4c0684407829a 0x2e843fd40d18b3e 0x25d4439445181ea 0x11465fa885f08a2) (w 0x3a4471844301a2 0x34621883130722 0x3a61518cc31641 0x5f40748abf105d)))) (q (q (q (w 0x110443040e98ce2 0x19c45fa897501d2 0x37a43ce40e989de 0x16ec0748c2d0fe6) (w 0xe2c32a86b709de 0x167c0a388f30fda 0xe2c34140e98ce2 0x3a40048c771b12)) (q (w 0xd043f64009857a 0xb343d040e9857a 0x20ba189c17d02ba 0x25d4220892f07c2) (w 0x1fb432c88f3061a 0x10c6228882a8683 0x23cc18683411bd9 0x1e8411787ac8683))) (q (q (w 0xd02220c7ab0f3a 0x8bc18f434181de 0xd0441487f910c2 0xcf4220815d0862) (w 0x2a4c4ba8bb3085e 0xc7e2cf88f3061a 0x2224449822f106d 0x1f04440422f900e)) (q (w 0xa8c574886101de 0xc7c2cf8a9312ea 0x10c407783e0863f 0x20b441789b50626) (w 0x2ecc2178659063e 0xc3454989750fda 0x1fe2189c59f11e6 0x8bc18987f310b2))))))) (q (q (q (q (q (q (w 0x2ecc549830d085e 0x2407488f312ea 0x18f2004c59f01a2 0x22068c6451a5a) (w 0x28e4051400991c6 0x3a61c880098012 0x22ec12d810503c5 0x2e841b080e701e2)) (q (w 0x229a082c1af12a6 0x93c12f41e398a2 0xd9c12b85f90366 0x93e2498ab4845f) (w 0x136c70f84e71701 0x97e56b82e084af 0x3b412f8dc910f1 0x97e641803b10d2))) (q (q (w 0x321a170c14f0989 0x1eca186c4951576 0x125455d89c5190e 0x97c189c2a3114a) (w 0xd0627287b2863f 0xf8643c8391938e 0x192424781f30729 0x2baa0f9c0f50962)) (q (w 0x13fc0f94395866a 0x229418f886907c2 0x225c44881e304be 0x312427f8b2683e7) (w 0x95445180c7019e 0x232c15180f505ce 0x5f46dd888684bf 0x3d412f81e902ea)))) (q (q (q (w 0x22942af8853112e 0x7a60be81e884bf 0x21a218fc51f1701 0x372212fc25f0626) (w 0x97c641831381da 0x146c613425f83e6 0xaf443d8d4f10d2 0xe4445243e18abe)) (q (w 0x7cc12f887907c2 0x9546b141e383c6 0x7ce15188c905ce 0x97e33a851f0de1) (w 0xe4643c84e107dd 0xb6446980351515 0x229c34686ad0662 0x125c5c0839108e2))) (q (q (w 0xef42708667091a 0x229429380df11ae 0x324c12043e18076 0x153447e864f0c9a) (w 0x29740ba85c714fe 0x1ab4198833f05b2 0x1ecc453843d0d1a 0xebc44383911702)) (q (w 0x30f426c84e109ca 0x1d8406b82b50266 0x225c01d88a507c2 0x9060f185270146) (w 0x1b0c3628b1b0705 0x2d0c2e485c706d2 0x26e445388910d1a 0xebc4438b810722))))) (q (q (q (q (w 0x138445287b309b2 0x139406b8133187a 0x1274293885309c6 0xf865c287608707) (w 0x28c12088690706 0x6bc057424183c6 0x221c1d78cd30366 0x225c0618c4113b2)) (q (w 0xe0e44880ed10a6 0x221c4bc822d1415 0x2014032850b1a4a 0x22bc36185610552) (w 0x1b6417289a10216 0x52407688530bbe 0xe0c1f7c68d06d2 0x10be02180a31122))) (q (q (w 0x10bc27086790535 0x1ecc24a8a63114e 0x95e12b88a509ca 0xa6e29384d90721) (w 0x90412b88690816 0xe144ce424183c6 0x33d450f86cf0946 0x21a449788a709c2)) (q (w 0x196432f8667092a 0x261c40242578bbe 0xfd21c8c5df1c72 0x2fc41c8440b87aa) (w 0x2e046fe8abb10d2 0x5743d9814709b2 0xe46270815f0f26 0x22441c181b519a5)))) (q (q (q (w 0x21a4076853515ee 0xfbc4484383925e 0x5743d9853515ee 0x24bc43484e3114a) (w 0x3b412b8391114e 0x95c1c888a70706 0x78c12080ed0146 0x95e0628d408483)) (q (w 0x21e41c1c26710d1 0x16cc29843918482 0x31021f7c3d9022a 0x53c076810f0186) (w 0x90443c8391085f 0x229c2ef8cec8863 0x10c418488050bfe 0x90443c81e30146))) (q (q (w 0x1ba2218c3910956 0x32c062853d16aa 0x164c089810f1122 0x2c92220c1d710a6) (w 0x1e0c298864b045a 0x2294296850309f2 0x299c10087c7034e 0x221c2ff88a70882)) (q (w 0x1ec3d98d2501da 0x21e42ef809702b6 0xc4421881470482 0xcba04bc1e30146) (w 0x56e112868512ee 0x8040e080dd1c71 0x3640698de30ec2 0xc442ef8161069e)))))) (q (q (q (q (q (w 0x78c05184310482 0xebc11041c1812e 0xb541258667015e 0x30c33a83d90696) (w 0x34c03388a70ec2 0x17fc1a780d9021e 0x225c0b080ed0226 0x75c0a3887910a6)) (q (w 0x34e3c980a30622 0x2244069806515e5 0x7042ce8593110e 0xe4412081e3012e) (w 0x56a04bc431028e 0x17fc71c88a7025e 0xa3414b82b302c2 0x25c1c6828511ee))) (q (q (w 0x21e40f180a30bbe 0xa4204bc4310482 0x34e0a3880501da 0xd444778aad05b5) (w 0x10c404b80d281b3 0x28c12088790722 0x3f41f0409783c6 0x177c24d8b3101fe)) (q (w 0x2a044d287b281a7 0x34e069886909fe 0x28a097c3051215 0x70604b883512c2) (w 0x229c01d858f1149 0x594375886912b2 0x28c1588305112e 0x5940e0876082cb)))) (q (q (q (w 0x59604b883510f2 0x34dc33e8677139d 0x28c2ef8165025e 0x25c41a8879028e) (w 0x12444d286f2825f 0x12c46e4806900da 0xc2427f80ef12fa 0x28c069812f100a)) (q (w 0x21e404b883510a6 0xae43b0412f828e 0x19f44d4894282cb 0x3344c48097106a) (w 0x1d820e0c879028e 0x4740f540db81b6 0x35471589f909da 0x1c2c0e087b301b6))) (q (q (w 0x25c41a85df092a 0x2f4443440db825e 0x36e43c814701b6 0x1ecc133830d10d1) (w 0x229a08ec8a507d2 0x47643c811d0506 0x4be6d7831f1601 0x13ac0978af1114d)) (q (w 0x53c08e803b10d2 0x47643c8097106a 0x2a9467e8aed0735 0x34c53c89d305a6) (w 0x21e418282b10bbe 0x4be07e838281a7 0x99c43480ff07c1 0x34c04b8835025e))))) (q (q (q (q (w 0x20d406d811d0146 0x32ba069c879012e 0x36e05180cd067a 0x169c4e98d1b1479) (w 0x37c70b8aa5133a 0xa6c06d83050562 0x12140af807707fe 0x75c27188a50bbe)) (q (w 0x36e27287b3077a 0x369208ec3050145 0x1ecc06d879300de 0x38141a040db89ca) (w 0x75c2a282f6825f 0x2a043d982b1060a 0x18c02b83f68383 0x15403083f68443))) (q (q (w 0x3184116c22105f2 0x221c24d84d90776 0xc140b487610382 0x36c09781d70bbe) (w 0x13845c040db906a 0x19f424a8dd309b2 0x3fc07e87608383 0x36c0e088688483)) (q (w 0x1e4417e40db906a 0xf643b082b91952 0x19f412088a70aa2 0xc2c27188a50512) (w 0xdcc52688a68383 0x1eca144c8a506ba 0x28c06a8291990a 0xa6e24c8c7b0182)))) (q (q (q (w 0x38e427282910145 0xae4077829b016a 0x1f6417c81c50ec2 0x21a4144830b0bbe) (w 0x383a05ac4e30382 0x9c2bf81330dfa 0x52468580a316aa 0x14f427287b319f6)) (q (w 0x347c61b8891110e 0x214c15c80bf0166 0x70443482890616 0x201405a80e309c6) (w 0x14f437e8b66817f 0x342c44880cb0afe 0x31841fe859319f6 0x12a444384d9075e))) (q (q (w 0x10c4028853186e 0x342c3d942918682 0x37bc14880c309ca 0x1d846f181c500c2) (w 0x21a4144830b017e 0x201405a84e30382 0x2d61e889f280c3 0x27d41dc87c91701)) (q (w 0x2d605a867d00f2 0x2d44348917025d 0x36c402830b00c2 0x3a404b80d3106a) (w 0x77c29585e680c3 0xa642d18bff077e 0x25e24184e30616 0x117a05ac63b0dbd)))))))) (q (q (q (q (q (q (q (w 0x332205fc3d10a32 0x3343fb40d3867a 0x36e3db88091116 0x27cc097c3d10f91) (w 0xa4c0cb41c18cfa 0x263c615801683bf 0xf4c433428986e6 0xe1c1c78bfc8523)) (q (w 0xbde0778e1c8537 0xbdc4368a5d10dd 0x10406180df0146 0x16ec12385e70486) (w 0x190c3208a5907da 0x14e40af89ed0536 0x442418bd708b2 0x25c27184e50512))) (q (q (w 0x1061de89db0522 0x3694089814d0eed 0xc14522409781de 0x233c198833d0146) (w 0xa6e03280968523 0x21b43d3829110dd 0x2b541fb84e30536 0x120c27283bd0082)) (q (w 0x1840e084e10512 0x70667d80a28083 0xfdc03e815f146e 0xb2c1d383a9068e) (w 0x108400e80211a26 0x120c1b9898f1856 0xfdc0328da48513 0x8468983a70752)))) (q (q (q (w 0x13942418421003a 0x29742dd82ba8523 0x25e6d287b7012e 0x25c01f81c10f69) (w 0x219c1fb834700ca 0x25e272848309c6 0x224c4448c310145 0x1eaa01fc03f100e)) (q (w 0xcf4496879d1862 0x233c3f38c89063a 0x297c34688ad144e 0xc14680816a8383) (w 0x162c01f81c10146 0xeec49584a70b46 0x116c22b8097075e 0x120c271853909e6))) (q (q (w 0x2fa201fc43d09ca 0x1e7204bc3050562 0x7063bb80ef0c72 0x30c04b80a3019a) (w 0x51c2d1859706f6 0x15c02a82f88537 0x105c68d884505ef 0x5a4680899d012e)) (q (w 0x28a04bc3050562 0x70440180971afe 0x25e272815f028e 0xe4c15c82f30181) (w 0x91420b8dbf0242 0x179c03a8e39042e 0xeec25083fd094e 0x35846c08c6d08b2))))) (q (q (q (q (w 0xa644128d191a0a 0x138c14d80970616 0x57c14884e50906 0xa442728289007e) (w 0x17a4544403f89b2 0xbe40ea8640812f 0xfdc0f3805504e6 0x1e1c1ea822100de)) (q (w 0x5ac0b4815f0ed6 0x151c16680a3060a 0x138c4368483075e 0x1fe427287a70f9e) (w 0x24435040c18b76 0xe044e9838d0c16 0x5ac0b4898d0ed6 0x29fc0518175060a))) (q (q (w 0x2463fc87cf1862 0x1f3c0b589390145 0x21bc34684e50f4e 0x25ca090c4e310da) (w 0xf5422c807d108a 0x24443141c18906 0x1f402b88611aa2 0xfd41fe83af0776)) (q (w 0x70624184e30382 0x70414c85a11a09 0x57c43784e310da 0x30452e41218242) (w 0x162c43088630122 0x21bc09085a30b2e 0x30aa048c4e310da 0x1364263809106e6)))) (q (q (q (w 0xfe0208061007e 0x3f471283a907e9 0xe9c1fa409181fe 0x3ec0f5801d0042) (w 0x24633e8ba30122 0x3f44fc80fb03d5 0x12fc00e40c18cfa 0x3ee33e80ff0916)) (q (w 0xe5c05183310f89 0x57c14e835d02d6 0x27a43af807d115a 0xea43ac84f30a36) (w 0x162c717875d0eb6 0x3041d385a30b2e 0x19f424184e30122 0x374c3eb409181f6))) (q (q (w 0xfc33e8091092a 0xfe020806101d2 0x382a020c58b1c7d 0x346c1b88b770bba) (w 0x1042074c40f06da 0x9d405140fb81fa 0xfe270803e8243 0x28a0b5c5bb01a5)) (q (w 0xc2c47641c19502 0xd8c1b5890083ab 0x21b40e18038842f 0x1dd44c2890a8073) (w 0x1f4c530805f060a 0x2fac55241c38562 0xac434683050386 0xac41828a428387)))))) (q (q (q (q (q (w 0x17c69c885e8443 0xac4182877501fe 0x70c1a68221154a 0x1ea202fc2b1060a) (w 0x23d40618d0b1502 0x70e33e885f060a 0x17e051805f17d6 0x13cc288894310bd)) (q (w 0x70c180835d115a 0xa0c43e805f17d6 0x2fea02fc0a3007e 0x70e1c981f717b6) (w 0x375c03b80fd0ee9 0x165c12385e7014a 0x58424386430c82 0x274c1c6860904d2))) (q (q (w 0x29040e1834f069a 0x288413a8a7d0dd6 0xc143e9887f06e6 0x1dc07d41f78562) (w 0x91c2f380a51bae 0x121c32186410b2e 0x288413a8a7d02c2 0x2ddc1a6834f060a)) (q (w 0x9ac13481cb068a 0x1c2203bc16f13a6 0x17f43b3871d0b96 0x1a3c2b4856d088e) (w 0x1ac43568b1b0c8e 0x216c45587b7112a 0x92c51e80771142 0x69c0b789d31a36)))) (q (q (q (w 0xd3c19882b1060a 0x30544374077869a 0x1fbc3db8a610cfa 0xd3c1a680771482) (w 0x1de0fb82b1060a 0xfc03b809515c5 0x2dcc0e140a580c2 0x19dc1b986eb1482)) (q (w 0x18402f8077014a 0x28c1588305007e 0x65c2c580e880bf 0x186a03bc37308fa) (w 0xfdc2c58073082e 0x35642438641052a 0xdcc2ed890b02c2 0x4c42538b5d0342))) (q (q (w 0x2a946c483930256 0x2d1c59d8327014e 0x17c1ad8d2306a2 0x18405183050562) (w 0x21c0b0405f807e 0x296478810e810f 0x105c17f881f01c6 0x29e330865503a6)) (q (w 0x29607180ff0149 0x2944a189cf10bd 0x190430d845b014e 0x924043808b090e) (w 0x1dc1b8858b0fd2 0x19541b68b771a36 0x582043c1470cbe 0x21c322808b890e))))) (q (q (q (q (w 0x2ddc1b8872f1476 0x13bc01d86b706da 0x217a043cd1b0bb6 0x7ac25e40a59baa) (w 0xec04382ed014a 0x19541b68b7700ee 0x176c35b86990cbe 0x17c15e803f1a36)) (q (w 0x32340b0407780c2 0x1d540e383eb1092 0x2a6c6b480d1090e 0x176c03b830b0b46) (w 0x18401f8d1b16ee 0x1fba03bc37106da 0x1da043c7d30506 0xfc1b88087150a))) (q (q (w 0x296019841680ef 0x1a6c3598b770c81 0xbac25b866908b6 0x24dc2398c4707a2) (w 0xa0c053c67d092a 0x36242a1867d016a 0x346030807703aa 0xec452587330b9d)) (q (w 0x109c5aa8dbd1726 0x30c40be853d157e 0x20244458895029e 0x19f405a80a701a2) (w 0x7542a1805f0d4a 0x29e0308d8900ee 0x2d643f826710dd 0x2d2068c03b10c5)))) (q (q (q (w 0xec42f40b58506 0xfc05380b501d3 0x2d62138cd4814f 0x30c43de8abf1aea) (w 0x1fe44308c990f0e 0x13bc05d811e81f7 0x36a205dc4d111d2 0x218427786b711e2)) (q (w 0x36244d780bb0ff2 0x2ee15e8ddd03aa 0x2ee05d8b610449 0x51c3228981193d) (w 0x2ddc69785db03be 0x1a6c34c8991183a 0x162c33d80bb0cba 0x1dc02f803f014e))) (q (q (w 0x121c04940a780c2 0x9c4321830300b6 0x18140e68d810cca 0x24e2c5867b0e92) (w 0x1fe443088f10fed 0xa0c68740bb857a 0x36e02f803f01b6 0xce416384270179)) (q (w 0x30c40668b551582 0x22543db853d02fa 0x6dc14188091116 0x16ec320860b126e) (w 0x121c3e6803b01b6 0x51c125805f05ba 0x1dc0ea828b0126 0x13bc0b0409380c2))))))) (q (q (q (q (q (q (w 0x874697803f0126 0x1846c48077014e 0x4540238be68127 0x1eac0aa80cd181a) (w 0x210c44188710ffa 0x109c3de8af4814f 0xa9c066854b0f5a 0x251c41382c90c9e)) (q (w 0x36f400240bd82fa 0x14f40aa80cd16aa 0x20043fa87ff0f3a 0x2f43fd4005817a) (w 0xd5c19880a7000a 0x2ea002ca850496 0x18f429f85bb07ae 0x162c30281cd1bba))) (q (q (w 0xa2c1ab82bd000a 0x184049803f150a 0x1bc2e0400580be 0xec3fc87870f4e) (w 0xeb426e8016814f 0xc0c0538a6501fa 0x191432b8665090e 0x8fc6b082f104c2)) (q (w 0xaf400285970ba6 0xd5c1aa807700be 0x1840498a850516 0x32b47048724800b) (w 0x2a6c6f981bf132a 0xa2c002830b0b46 0xaf40498357150a 0xfc043806100be)))) (q (q (q (w 0x1de2138902800b 0x172043cabf14fe 0x5f4554405d8a2e 0x29e0ae823a8127) (w 0x1aaa05dc5bd0125 0x13d205ec2c50c96 0xdcc36b40db8f36 0x4ae18480a2823f)) (q (w 0x179a098c4471259 0xad419441cb848a 0x74e2de8996839b 0x1c172829f05d1) (w 0x183461441d585ba 0x279467589e283bf 0x8765288a7083ef 0x8861ed8a5107f5))) (q (q (w 0x1e6211dc0171c19 0x38ec42f4245803a 0x9160108244848f 0x926306852112a9) (w 0x28a130c96510e1 0x7411d40dd81ba 0x9a62f88b7c8477 0x9c626e84eb0489)) (q (w 0x9ce19d8d290d55 0xb4a13ac34f0145 0x2552144c199069a 0x19d429088b708b2) (w 0x1fe424a8dad0523 0xd6440242958076 0xfa4403429b8ffa 0x6642ba8542853b))))) (q (q (q (q (w 0x40415a81cd0cd2 0x1b2c367836f069a 0x28c5f7856b099e 0xb7429387bb053a) (w 0x12dc62a8295024a 0x55c24a86750976 0x99c3fc41579012 0x1e720abc1570333)) (q (w 0x314a14ec15709da 0x33e429087bb03d6 0x137c3ce429f8cea 0x20240ab829d053e) (w 0x147c6d541578332 0x137c55d8cf8853b 0x2c0214fc49509da 0xa6a14ecdaf053a))) (q (q (w 0x2a9470b833111f2 0x1bac15880fd0eb2 0xfa405183051662 0xa7440383730f76) (w 0x1fcc14f879d0296 0x52e55280a281fb 0x66214dc65f0951 0x3f6404815701fa)) (q (w 0x55e07e84e50ff5 0xe5c1cc834f0631 0xa7e28e8414853b 0x14e407e87fb1012) (w 0x14e2172c0fd0ff6 0x15fc388429f853e 0xba4154824d0092 0x3b457c8b690226)))) (q (q (q (w 0xdcc11387f30292 0x20043fa835d06de 0x2f0420a424d8f76 0x1e7407e87fb049a) (w 0x2024172846102ae 0x3f43fd8537049b 0xffc1108a0c85cb 0x8861dd8dbb0a82)) (q (w 0xfd4175c3d30829 0x87429d891c85db 0xbb41d783bd00fa 0xb9433982210ffa) (w 0x3f43fd824d02be 0x8864048295100e 0xb9411082eb07f9 0x2aa2110c0fd0ff6))) (q (q (w 0x1b8c19f86fd030a 0x314065806706b2 0x3bc67d837b0226 0x1ff42de8b2b0ff2) (w 0x1e743fa82210b0a 0x201c3be814702ae 0x1fec126815f052a 0x2302110c80901fa)) (q (w 0x33e41fb853508b2 0x138426c83bb186e 0x21c19f818485d7 0x1bf417587fd06b2) (w 0x19c37286e30e6a 0x9c06180c500ca 0x3bc67d837b1b4a 0x6163be81470fea)))))) (q (q (q (q (q (w 0x4be33a812f0829 0x8843ff81850ff2 0x9340af81570f3a 0x201c17280fd0ff6) (w 0xa7a0abc809052a 0x293c05141858906 0x19044658b690486 0xdbc1c38381070a)) (q (w 0x120c615860706ba 0x4bc3fc8415028e 0x201401f87f3030a 0x202407e87fb02ae) (w 0x24bc3fc40fd8f76 0x187401f87f301fa 0x45c0478144825f 0x17e42e385c9017e))) (q (q (w 0x201c5448a5d0bd2 0x2bdc27187fd0ffe 0xda440087f50642 0xfc3f980fd0906) (w 0x51c28c843d0c3a 0x5743ce84bf01c6 0x23e09784151452 0x3f404782830ff5)) (q (w 0x3f42ff87f2811f 0xf5c45482e0822f 0x4be33e84950f76 0x20140978cd10ffd) (w 0x1a340cc80fd011e 0x296a08bc11701fa 0x2ccc2f985f1134e 0x20143fa8ae70a22)))) (q (q (q (w 0x1052097c0fd011e 0x1fe424a867d1ba6 0x55e08b87fb025e 0x3f44028bb70ff9) (w 0x4cc70484be830b 0xeec620841509ca 0x1fec0478759030a 0x271c3ce4185822e)) (q (w 0x6145c284e50146 0x55c3f981170ff6 0x3f445f87fe830b 0x1544894199900a) (w 0x26e44748c6119f2 0xf641b48199158e 0x45c3fd808f01fa 0x61424a81570fe6))) (q (q (w 0x23c09787f8811f 0x23c2718806811f 0x1fec14180fc811f 0x394642408f811e) (w 0x45e15a80a281fb 0x2272097c21f0819 0xb3c10041578076 0x62c051418583fa)) (q (w 0x66616980a28317 0x28a110c2d70145 0xd34051424d85aa 0xa7e16c80a2852b) (w 0x38215ac2db0145 0x35c05140e1857a 0x37e06f80a281af 0x28a167c3110145))))) (q (q (q (q (w 0x234405141918322 0xb5618380a285a7 0x28a158c2b10145 0x64c05142b38566) (w 0x67615e819c8327 0x28a0d2c2bd0349 0x267405142d794fa 0xb6e52a80a285b3)) (q (w 0x28a170ca570145 0x2cc405142e58602 0xbb659d80a285d7 0x28a178cae30145) (w 0x235c051416982d2 0xbf65bf80a285e7 0x28a180ca210145 0xaf446d43039816))) (q (q (w 0xc1e5c280a2860b 0x28a184c90d0145 0x283c051430d9132 0xc6669b80a28623) (w 0x28a18fccb30145 0x3614051432799da 0xcbe15e887a8653 0x28a19cc93f0145)) (q (w 0xaf470443419c72 0x94e12980a2868b 0x28a1a5cbe90145 0x4cc05141238246) (w 0xd3648580a28267 0x28a1a7c6eb0145 0x126c05140b98172 0xcae19580a286a3)))) (q (q (q (w 0xdf21aac2bd0781 0x66c0514357857a 0xd6670b80a28337 0x28a1adca610145) (w 0xaf41f2436d8a66 0xe601c80a286f7 0x28a0e6c1cd0145 0x70c05141c98392)) (q (w 0xdf65a280a28387 0x28a15ec2bd07e5 0x7dc05140d981b2 0x91e12380a283ef) (w 0x28a144c2890145 0x2da441440a3830a 0x14f42f58bb8830b 0x144c28582168703))) (q (q (w 0x280c1c48d10842f 0x24d413583408707 0x321403280c31a32 0xa643e78113021e) (w 0x51c0ae87a701da 0x9ae01f882910d2 0xe841ba88cf10dd 0xe6c19884e310da)) (q (w 0xfc414826b0732 0x3132135c8690532 0x20a413582cf06ba 0x31341674341807e) (w 0x1fe401f882904d6 0xd7c6f88862870b 0x11fc0cf816310c2 0x20ec4328c1307be))))))))) (q (q (q (q (q (q (q (q (w 0x67e12582a30532 0x218c2c68bed062d 0x33241b085bb177a 0xe140cf886f1446) (w 0x231406383a10496 0x24ec4368175005a 0xe5c19884e312c6 0x20ec3e788650682)) (q (w 0xb3c15188690532 0xfc41487f904d6 0x5744628184833f 0x9ac167819f028e) (w 0x9120cfc03f0ff2 0x3682135c4df09da 0x28d459f4317819e 0x32c43148b89063a))) (q (q (w 0x1a3410f8a891992 0x142c28985708683 0x1a7c1598668870b 0xe1e238847a8567) (w 0x30da1c6c33112c9 0x164184832b0cc6 0xcae09983f507fe 0x2aea170c2e10ab1)) (q (w 0x1874122438f892a 0x1ce41c043919332 0x2d0c2d585bf0e3a 0x22aa1c0c5130a16) (w 0x16ac0f943b9889e 0x60c49d8b43066a 0xefe15182c70302 0xefc0668c510f6d)))) (q (q (q (w 0x314444543bf8cd6 0xcf44e043bf877e 0x1e841f488368783 0x34121dfc007077e) (w 0xb4c0e583d38532 0xebc1df8e2d1212 0x146424a80e30952 0x139405581eb071e)) (q (w 0x8425f80b31882 0x138400f80c109b2 0x334c04a41cb89c6 0x6bc29c838b039a) (w 0xefc0e58169011e 0x125407184a9075e 0x3041c784710a32 0x310427280ab003e))) (q (q (w 0x136401084bf0166 0x29fa0b4c4e309c2 0x72e1d781cd02ea 0x14e41c583d30695) (w 0x1a344c281ca85a7 0x5a441c882d106e 0x2ac27284e3077e 0x3104071838f0182)) (q (w 0x2cc00f84a9075e 0x138426c8021097e 0x2fac4494169892a 0x2a241218aa68717) (w 0x73416781a115da 0xda4626838b0606 0x5a44498895105e 0x30400c801309c6))))) (q (q (q (q (w 0x31044dc8471071e 0x12fc059801f0952 0x125427084d90042 0x22045db88908027) (w 0x78a00cc893112a 0xcc41d781cb03a6 0x221a0b4c68d0d5a 0x24920b4c1691ca2)) (q (w 0x72e45283690702 0xebc00381691112 0x222c1dc88a682d3 0x5a61d78169039b) (w 0x20b441a844f106d 0x641d7816903c7 0x2cc62084a90026 0x841c784bf1372))) (q (q (w 0x1254255801f0182 0x4e27084d909c6 0x2961fb8a6f0149 0x30624a83bb186e) (w 0x2222052c4a70149 0x16f403041698cda 0x7340b481cb1686 0x1c1c784ab03c6)) (q (w 0x12a41d785df0182 0x2fc2f48019092a 0x12a41de876100b6 0x374c33e80c1014a) (w 0xe3c25f85191372 0x177c122838703d6 0x138426c84e3092a 0xda404b40198026)))) (q (q (q (w 0xef43b9805b017e 0x20bc3ed80a50952 0x4c2718893112a 0x12fc1c780190906) (w 0x19f41e885191372 0x201a04bc4951ba6 0x3060b4866d1586 0xd8c1b58d5f0acd)) (q (w 0x14f43468a89144a 0x6dc41687a1106e 0xb4c14f40c18182 0x20e404a88091742) (w 0x2fc31780c10906 0x16c052890907fa 0x6c008804300aa 0x139427184ab0202))) (q (q (w 0xe3c21e84830026 0x12fc07180190642 0x19f432d83d10a32 0x10e04b84951ba6) (w 0x17a423b805b0201 0x146425f80130086 0x374c33e801907a2 0x2e3c66f4043892a)) (q (w 0x2bf42d184150122 0xea41d38d8307ea 0xe4400e87d7002e 0x642418bf50086) (w 0x125426c84e10026 0x318c51684b48027 0x6607a82190d7e 0x74c58d80311821)))))) (q (q (q (q (q (w 0x1b2a021c5bd1552 0x16e33a869d0a3e 0x23aa048c46115a9 0x17544e540978c26) (w 0x1dc2a640a5876e 0xa9c37287350fee 0x32ac32780491076 0xac3fc895d02fa)) (q (w 0x32ac327854d03ce 0x2c52015c7f902fa 0x64c2ae40498532 0x1ad41ff40778b3a) (w 0xa8411040bf8b2e 0x5a6277886c8183 0x72e12c825d12a5 0x48c1c9818b0d09))) (q (q (w 0x48e14c82cf055a 0x152c12d80b514fd 0x54c04240b58a7a 0x2efc22480a1013e) (w 0x1cfc1408bb90802 0x1b7437287190dde 0x1e1c3b580ab0dc6 0x19403c807b00ea)) (q (w 0x5d40c0818303fa 0x6d42d18123016a 0x281446e81a70366 0x20a441d87cf0a7a) (w 0x18242f4829903ae 0x216434860110c6 0x27e11f84df098d 0x292443689c50f4e)))) (q (q (q (w 0x20a415188690742 0xc540bf82248143 0x21443080a1059e 0x1f3c30386010c12) (w 0x1b42042c8690532 0x51c34280a19352 0x612055c7cf064e 0x62c14a82b50186)) (q (w 0x75c0cf885f0156 0x1f3c1938147059e 0x1e1c23086248157 0x48e2d187690c86) (w 0x5fe27984611729 0x49c36884f30245 0x67c42f80ab0546 0x21a40eb8299010a))) (q (q (w 0xa8c71e40859052 0x2ae34281270bae 0x51c0aa829d0f4d 0x190433f80ab0142) (w 0x19469940a19052 0x57c14e80a90f4e 0x3b421d86390f0e 0x1fe433f86d107be)) (q (w 0x28442f88290c82 0x2184700854a8143 0x175c32780ed03aa 0xd743428127044e) (w 0x1fe441488650142 0xf7a050c6410b76 0x1b440bf885f08fe 0x313413182468157))))) (q (q (q (q (w 0x3b431c87870912 0x20a4055835d06ea 0x9b443140ab8ff2 0x1fe441487cf17b6) (w 0x48c05580a08247 0x6bc0768ca68143 0x2842f4860110c6 0x21a441480850ff2)) (q (w 0x35d404f88c4810b 0x21b41f487a6813f 0x2ae52487cd0143 0x1f3c5428a030141) (w 0x27c05587868143 0x774015409f8142 0x3ec3e688c5022a 0x51c04f8861140a))) (q (q (w 0x218c18680a1072e 0xdcc2f486070c02 0x317a015c7f90cee 0x19dc1b9830d0142) (w 0xac36884f30412 0x148a015c3730f9e 0x181c050815b09aa 0x291c15b830d151a)) (q (w 0xac5bb8bdb0526 0x217c33b83730f9e 0x1e1c0ac852c8057 0xcc44af8382813f) (w 0x1f3c3e6817f1b62 0x13cc4d287a706e6 0x13cc145885f013e 0x1824366868b1826)))) (q (q (q (w 0xdcc434803f0056 0x18245f2886d0cee 0x21401f88690056 0x182454386e68057) (w 0xac02483190142 0x1f3c04283730cee 0x24435402b90d2 0x217a004c8690056)) (q (w 0x10ac278402b8bfe 0x21632781aa8093 0x252a04fc2771a39 0x11d456940a188d6) (w 0x3ee0a885308157 0x13c465f85d304dd 0x49e4c987768247 0x1e220adc5c10f29))) (q (q (w 0x56a0bfc7a90b82 0x5fc093806507d2 0x121c239812309ba 0x194230842b0906) (w 0x165c1dd83fb07ea 0x20dc1e087a0824f 0x2dc603867b04b6 0x125c2678c370186)) (q (w 0x36ec269817509e2 0x12ac01d81b107c6 0x1dda05bc527024e 0x340a381590836) (w 0x270419882830f6e 0xeec1778dc30f6a 0x310406183210b2e 0x13ac26e812282b7))))))) (q (q (q (q (q (q (w 0x320bfc3210b2e 0x30c0ad819f82aa 0x56e2cb83bb1882 0x56c462819f0f4d) (w 0x2de2cb83bb016e 0xb320adc4e301d1 0xf8c6dd819f82ea 0x49c43e87a90362)) (q (w 0x190a0adc0b702b6 0x67401081f108b2 0x30dc01a824301c2 0x195c32c8d570aaa) (w 0x136424185970776 0x1f20dac84509c2 0xdec0af8c370066 0xeec5eb83470a72))) (q (q (w 0x1f642284830b2e 0x307401a80210751 0x1f417785411b76 0x211426c84e1036a) (w 0x30da03ec12702b6 0xeec03c803306f6 0x21fc0b585548067 0xeec4a188cd0cae)) (q (w 0x10d2093c013092a 0x49c26584f1033e 0x31042cb8033068a 0x4c3d4817f10fa) (w 0x49a0adc0b700fa 0x21fa059cc410166 0x16ec318805b01a6 0x2cc20e803d0aba)))) (q (q (q (w 0x56c1ff80490996 0x4c0bf887d0f52 0xbbc05b807d1882 0x13c203ec5970776) (w 0x198c03a80a5108a 0xd5461b8725057a 0xeec03e801106ae 0x11cc43b40118b2e)) (q (w 0x126411d83050756 0x1f62cb83bb05de 0x29600e84730815 0x121c3bd81590019) (w 0x3541d4877507ea 0xbbc03e8c370186 0x13b426f80a509ca 0x361dd85970022))) (q (q (w 0x137c0068033017d 0x362cb83bb0022 0x8ec0528329082d 0x13b461b84df0cc6) (w 0x4cc2cb82ef01ba 0x48a008c3bb001a 0x104420b83f50906 0x4cc2cb82ef0752)) (q (w 0xce00883bb001a 0x1f6052847d1c31 0x296194866305e5 0x2941dd807d0065) (w 0x1fea019c597001a 0x3ec3d487891b1e 0x30c26c801108c2 0x107470c8487186e))))) (q (q (q (q (w 0x4cc1778597014a 0xcc24b83bb001a 0x3bc076882880fb 0x1dc31b80a28167) (w 0x386402c806300fa 0x4cc17780a5083a 0x340198497186e 0x1e2202cc3bb0b2e)) (q (w 0x45403bc14d02a2 0x4402c83fb00ca 0x125c61b80c309b2 0xcc20e8e19090e) (w 0x3409982ef014a 0x8ea006c3bb0b2e 0x17a008c499092e 0x45c33440338c3a))) (q (q (w 0x1f6004886e80b3 0xbaa039c0730155 0x35c3b040a38482 0x2960068c41060e) (w 0x2ae30b80c50f35 0x2de3cd80f31b8d 0x2fe0ed8ae5058d 0x1c02069c505134d)) (q (w 0x3f43a2405180a2 0x254c02688c881f7 0x48e3258c8e809b 0x49e0b8816d053d) (w 0x18842fb850d0899 0x56e18f808e82a3 0x36bc46281550309 0x217c27787a704e2)))) (q (q (q (w 0x26004861d09c6 0x23a0b5c6b507ed 0x9d415a417f8406 0x67e1bf824c830b) (w 0x2e62051c3510145 0x64c04741b586fe 0x73608b82208327 0x38cc0edc50f0961)) (q (w 0x77635686b1179e 0x23a0f1c1ff011d 0x197461041e7926a 0x327c0f8c52118de) (w 0x24540b1858d085a 0x180402d87d317b6 0x130420f858082c7 0x23041ba83730cba))) (q (q (w 0x14841ee8b491842 0x327a0ffc6730c02 0x58c02d81ff050e 0x30820b1c7d30c02) (w 0x1cac27983c514f6 0xd74339860118fe 0x20ac0b1885f01f2 0x2f0464f40f986e6)) (q (w 0x1f4c5ed89df1682 0x19cc07c86cd0d3a 0x26ea07cc58b0c02 0x15dc2bc83c5034e) (w 0xc743a6416381ea 0x80e275823883ff 0x892104c5db187d 0x18242a180110da6)))))) (q (q (q (q (q (w 0x1e9a008c8d90bb2 0x262c5a142398076 0x4c43f423b8b8e 0x91e01d8828847f) (w 0x97628f85210489 0x13ec65a80ab0819 0x1a3c358852d084a 0x55404785310d5a)) (q (w 0x98e618812a8157 0x1904136c45b0fad 0xd2c14f838905a6 0x120c0b887e50186) (w 0x9b4634426f85de 0x9bc037877b0576 0xed43ad85e703d2 0xe743ab876105de))) (q (q (w 0xe9c10a8b5b011e 0x7a63b580f50d4a 0x1dc2136c2ef074d 0x179c1e9803f03d2) (w 0x1d84271875d04da 0x4c1d3821500e2 0x1043b041e9876a 0xb43724041874e)) (q (w 0x44c08a840d01ce 0xfc4322421595ba 0x5bc5ad829903fa 0x16ec1d387610b46) (w 0x1dcc1318b43011e 0x7a43ba83af0082 0x1ec447e40418eb6 0x171c32686c905c6)))) (q (q (q (w 0x203c2a687db046a 0x8d60be8c31104e 0x98e0618df505f9 0xcc413a80ab0045) (w 0x17c3b88263053e 0x1c401d875d046a 0x2d6c1d7839d0eae 0x1dd43ad83a702e2)) (q (w 0x2ae0eb804103d2 0x1ec07a85890ef5 0x37fc0fe877100ca 0x2d6c3b082990b46) (w 0x2ac04783a702de 0x9b40f487750082 0x2ae167808e8083 0x5bc4f885ff0ee1))) (q (q (w 0x138c3ba876102da 0x5c63ae87610b46 0x2f2c09580e113b1 0x1dd4020889b0076) (w 0x36d4092808f09c6 0x2f2a092c75d02e2 0x1d7409287ef1c8e 0xacc60b8770824b)) (q (w 0x292447782250022 0x19d40f78bad1366 0xdbc0aa803b0ed6 0x1a5c27782090046) (w 0x49420b83ab075a 0x1d7427187750ec2 0x1dc433e8e2e8023 0x107420b85250bfe))))) (q (q (q (q (w 0x1d7c2718775024a 0x1d7401d876b0022 0x4962d1808e8023 0x4a20b8c483070d) (w 0x19cc12441298cea 0x7be158835a83d3 0xba104c39f0ef1 0x17cc134402f873e)) (q (w 0x5461e38150846b 0x2d520e1c16f0385 0x248442e42498a7a 0xa34047426385ba) (w 0x9b6147808e84d3 0x23a0c6c18d011d 0xa14047418b8316 0xa0614b808e84df))) (q (q (w 0x23a142c299011d 0x161c04742878b32 0xa362ce808e8517 0x23a147c58d011d) (w 0xc2c04742938b26 0x1ee03d808e852f 0x23a03ac075011d 0xb5404741918322)) (q (w 0x6fe0df808e8533 0x23a0e3c1c7011d 0x654047418f831e 0x1e603c808e832b) (w 0x23a0fac1f5011d 0x7ec04741c5838a 0x7e60fc808e83f7 0x23a100c201011d)))) (q (q (q (w 0x75c0d0408f83fa 0x6760eb819c8343 0x3820ebc35105c9 0xfd2070c9d909ca) (w 0x64c2ac41fd82e2 0x1564121819c853b 0xa14100419d8aaa 0xace0e3857c853f)) (q (w 0xaee0208b1913b1 0xaf6092807b16ad 0x5641fd80650575 0x7f464f82bd0ef6) (w 0xea43b08041024a 0x7f620b841d0822 0x351a15dcd1b0901 0x5d472e41cb8396))) (q (q (w 0x19ec15942cf99fe 0x7441d485768567 0x1d7c1d687610c02 0x1bc3a780f683a3) (w 0x1ef41d888550e62 0x13cc57b87731862 0x24c0be85c70a5a 0x1c4645800d0eb6)) (q (w 0x5ca07bc0110ec2 0x1ce43b38215079a 0x1b6c5ba8b37016a 0x454089877b01e2) (w 0x19403d853d0ee2 0x7ec0478773052e 0x5b40b78e3f0eb6 0xe740fe800d024a)))))))) (q (q (q (q (q (q (w 0xa1425580710eae 0x280a047c76101ee 0x53c04740f7837e 0x1d8414781d0811f) (w 0x1dd402080e082db 0x33ec3b5408f811e 0x8e2728023011e 0x1daa070c2970731)) (q (w 0x8c3ba808f04ce 0x23e339816c8047 0x12541d6894504a5 0x4c3ba82830ebe) (w 0x2a3a0b6c0110046 0x14b407686ad09e6 0x19d40a7816d0ee2 0x4c3ba82830ebe))) (q (q (w 0x49c1d4416d8022 0x43c27980c30982 0x1dc4080852d01da 0x1d7c33a814f092a) (w 0x8c00987750506 0x2902080c16d0662 0xac408e83730386 0x1d7c0b683310202)) (q (w 0x4c3ba87610506 0x23c3af41018046 0x404497876a811f 0x5b602f8770824f) (w 0x23c0118071024e 0x5be1048b66824f 0xa40e1c7e502d9 0x1dac0118071145e)))) (q (q (q (w 0xbc0e141d18202 0x5bc0e88a7f010e 0x1c7c38786fd0e5a 0x8c0388757073a) (w 0x1a3411d853d12f2 0x44093877302a2 0xc8a043c1010ed6 0x12c4456890501ea)) (q (w 0x2b7c28386530bf2 0x1a344bc8087091e 0x1dcc29e80230eae 0x4043b58011024e) (w 0x404599876a810f 0x56411d812c82df 0xaf43bd87270eea 0x194415588d3078a))) (q (q (w 0x49402087570c96 0x49c3b9816f0ec2 0x4043b580f50022 0x2dd401780ae825b) (w 0x1dec3ba81591a76 0xf141e382bd0e4e 0x8c0208757073a 0x14040b78761024a)) (q (w 0x3d409682e70366 0x4043b581270ee6 0x8ec4708172805f 0x278427b84b50896) (w 0x1d5c1ce80f5005e 0x1dcc043816f00e2 0x4043b58011024e 0xbe011807102da))))) (q (q (q (q (w 0x1dc4011807100bd 0x333c4ee82e88083 0x1c607a81af1586 0x1804339858b02c5) (w 0xeb43b080710ee6 0x1c6080876b005e 0x1dcc3b0858b0431 0x1dac038875f159e)) (q (w 0x62043c02f0202 0x4043b587610b16 0x171c52e40198ee6 0x5e43968b0e815f) (w 0x2ed438785c9166a 0x2b7c513850d015e 0x21c1b383610032 0x104038875f159e))) (q (q (w 0x443ab839d005e 0x343ad81010ed6 0x2ac01c40118ec2 0x44401482c68033) (w 0x207c080402f819e 0xa7a01ac03503ea 0x63468d4041852e 0x1c614b81e318d6)) (q (w 0x1ed40a784e510f9 0x2be0558392810f 0x4060e382971481 0x612093c29705f5) (w 0x158c4bd412d81ba 0x58e32680f511a6 0x2a40df80890575 0x22ca044c28103f2)))) (q (q (q (w 0xbe417f835d0cca 0x19ec0e38db301c6 0x5be016818682db 0x5ce45f838514a5) (w 0x311c0c2c0e31909 0x13bc49b867d0f52 0x1254271818d9056 0x8745c680108387)) (q (w 0x16142a0861308aa 0x7461eb867911d6 0x21e405d81c310f9 0x3a45db887c8387) (w 0x4420e1c8790386 0x327a027c04b009e 0xdcc07041f59792 0xc1c099877481c3))) (q (q (w 0xae41a981ea842b 0x12ec3ba89fb0a86 0xef41da8e251152 0x1254385867d0fa6) (w 0x87631a805a8433 0x12e2129c1750719 0x1f4c0f58c9f0a42 0xa4449b425f84be)) (q (w 0xa4624a833d10fa 0x17a4327894f1615 0xa7e0d78a1915de 0xa2c2a08195137d) (w 0xa4c1eb81a28577 0x17b40258b168347 0x42c01285690ada 0x29040718241034e)))))) (q (q (q (w 0xa8432782a71222 0x5240d18873058a 0x24ec415829706e6 0x1f4c41f80cd0522) (w 0x42e30e84ab0f52 0x13ac1da804907ed 0xa461c78bc9193e 0x15ac1eb8543093d)) (q (w 0xc240528937022e 0xbcc14883d9121e 0xe3c24a86750fa6 0xed41f381f48523) (w 0xfa443e41f5871e 0x27f412f84eb05a7 0x97e06680650292 0x8541ec805513f5))) (q (q (w 0x15633a81f504be 0x7d63e9820305a5 0x2f2464f842b1225 0xe3c02a829103ea) (w 0xf0c4ec40558f52 0xda43b18af883eb 0x85610c821484bf 0x83c27981a71995)) (q (w 0x1c2107c5eb110a 0x9bc0d28225056e 0x71c10081e304d2 0x29410a40718526) (w 0xd2c4950e16 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139654956769392),(3,1491011),(4,1148557007562391605),(5,2679109),(6,1974501),(7,1805979735667294212),(8,9798992004),(9,1843415),(11,119860593524869),(12,1135024762163462184),(14,119860593524871),(16,119860593524883),(17,80273342496821),(19,2147663877),(21,1008923972798693431),(23,29140413759493),(25,16174735412),(26,64986515060305552884154408),(28,1135024766190583860),(29,2072663),(31,15100993648),(32,8892375579258008961064),(33,2535581006945597995238568415789085),(36,1135030266031120540),(38,34088551882759),(39,4764893191),(40,262464748901864310168371920935),(42,1148541064711471200),(44,9224480046622016954420),(45,140203706245335),(46,1148544913673773246),(47,12281839668),(48,1966192),(56,571997213710789787792846528552),(57,113812608000135),(58,9195020328),(59,123155772473377),(60,9195003944),(61,9731907624),(62,117656200806486),(65,224307217989731),(66,508963386164633641),(67,138546786869276),(68,34563660306910510917376112414436687912),(69,1085490669525672092),(70,1135024762365378615),(71,8523053361275547402280),(72,108861383024721),(73,563009333827641385),(74,17047003262),(75,9372026980363983839438),(79,508963388110790697),(80,62128916766737),(81,72543998754038045528326196),(82,125908510883892),(83,631423777828900806356892926109),(85,12415565864),(87,855787295104991272),(89,14362787863),(90,3800484172986658881542),(91,15089828501749435277344),(92,127008962437172),(93,563012082606710825),(94,563009331076177940),(95,17614360195763416514307347751828004868),(96,828752501322186803),(100,309519165776075728998667452445),(104,139103657705574),(105,8523620411),(107,10000425012),(108,77078356133923174164365364),(109,279806488991775929554201477140),(110,10537312308),(111,10000310324),(112,1148518522105888808),(114,218257487486980),(116,139103255052384),(121,47831507533831),(123,6973693510414113153064),(124,1148550411634606176),(125,262470492037476332792856158212),(126,1787965339506810884),(128,1148544910854864936),(130,38387305946415151916163113),(131,216060880781411),(133,5172569111054294609458697578389544),(139,12013690932),(142,12416639028),(143,1148557005549920429),(144,9408924967160140546100),(145,68727731560493),(146,16175145000),(147,9076653868811560468520),(148,1148549861811642583),(149,1026874047126208553),(150,101166076895284),(151,1010196855490247780502575104066),(152,33854018585800178959499308),(153,13154541620),(159,3210017225841173512199),(160,1026940575633997924),(161,6375858196),(165,846777896961876020),(168,572025879065714767),(171,8322375767),(173,1031427681042202664),(177,463925193283657781),(178,1080964527896445060),(179,138849662396992084963562174950457332613124),(180,117658281279574),(181,8892312537111576248453),(182,69822255308792517060386856),(183,10773348923201055662101),(184,15101280465),(185,572025879736934466),(187,562979093835259945),(191,8560118009300698333224),(194,10133872669),(195,10773348923201055662084),(196,279807698249605407915045617680),(197,95118829191208),(198,76472823200359692227756085),(199,125905692565544),(200,90718635196456),(201,125905154768936),(202,125905155432488),(203,1085495067303870637),(204,846777896962129972),(205,69217939977452939333476404),(206,70126147164355527891656745),(207,1139511872741081140),(208,1026915284114505769),(209,8523364136589884194856),(210,1008924526312685620),(212,2150098843603716459575852614696964),(213,508963389318750249),(214,68727060406301),(216,138553499181212),(218,140204712763444),(219,7181353014),(220,10847144912193109426215),(221,10847144907794660253702),(222,55528558764037),(223,100617059360808),(224,12282208308),(225,594278923388808862250136150057),(226,100616522227752),(227,127005875298344),(228,1134989028707237940),(229,463924641380343855),(230,828752501322965044),(231,8523364137141049639047),(232,9372026980363983839378),(233,68727060865092),(234,32038821863774984626946052),(235,9076829509195954044980),(236,508966136688713776),(237,47834259382294),(238,37783101218967275560091670),(239,1148544913673674942),(241,8560118003803140194344),(243,1085468676407230504),(244,1148557008704299215),(245,981902929958592674),(246,22542136016913),(247,9076622337566049583156),(248,9408924972660920344783),(249,17614360195764928077464281604348329988),(250,125908510998661),(251,9408668228994487951412),(252,6789194543930004275240),(253,8560118009300832780328),(254,7932829615108083712040),(255,69826370838587),(256,8560118009300832550952),(257,139102650949794),(260,3911115110478942609412),(263,64986552030346646960087143),(264,37480611392548597035008028),(265,2068969206700267034382850647465988),(267,38387305910391853193617452),(268,8412724222138808459360),(269,144296838723718670210980275740364159229956),(270,9408924965513020973233),(271,68727664943181),(272,828760198978109492),(273,262474118076930293647676858374),(274,102266259734690),(276,4685981960860659458085),(278,7674728344656092258439),(279,572013781216280623),(282,314474553079813667132507963450),(284,139102583488540),(285,563017030543646797),(286,631419243840500862888850063522),(287,139652406165600),(288,1080982120351064196),(290,131956026753228),(291,139102583701558),(292,56631627087879),(294,846777896961998900),(295,14647012062340917231639),(296,220702222412103702),(297,851271047671849061),(299,17614238573116593933007789571059007492),(301,30240126828564),(302,1148549861341847756),(303,8523726903),(304,68917036422390967108599844),(305,9408668240540568223894),(306,5172633493308612027640250214351032),(307,794711),(308,11879686184),(309,16107815069),(310,132503030833192),(311,11879702568),(312,16980508878),(313,563017027187785773),(314,12684861492),(320,11879456808),(321,1040481),(322,16174686248),(323,132506789388328),(324,1031425481684394036),(325,128108608659496),(326,15638241320),(327,132506789404712),(329,15638257704),(330,12684992564),(331,12416639016),(332,101717106917416),(333,16845930644),(334,8560320698773867495464),(335,631424986090592553798444965929),(342,103915527094324),(343,1139543212245262498),(344,12282388532),(345,8560329705973257527336),(346,846777896022474804),(349,127008962027560),(350,1085476375001964584),(353,118210654445701),(357,1148550411634614434),(358,68723033800733),(359,8449626707035288993845),(360,9298240004618901536964),(363,140200014692404),(364,828760199582089268),(365,1022420481855488052),(367,314474553411864057212368863295),(368,70126147029240944149037108),(374,139100503048244),(376,103366375276596),(378,15503908959),(379,855785096552194183),(380,855785096552431766),(384,9408924946268010315828),(387,14429495348),(388,896305396288897076),(391,9408303396185937616918),(392,6789068420597026693172),(393,6510010388),(395,29140413915141),(402,1148474535667228713),(405,72544109497566628746117172),(406,563017031214342189),(407,139103723774005),(412,1044961019980455988),(416,38388006967750141965844546),(420,4685981958111276490793),(422,103366442246196),(423,140200014569524),(424,1031429330310545460),(427,85771907293237),(428,1031425481684066356),(438,7932928714642998607924),(443,631423775873361286408464285858),(444,1148544910922014895),(446,140204713017396),(447,16980090932),(455,17114521807),(458,8389091381),(466,8560329707622524969126),(472,178125984538628),(473,178127595151364),(485,1468229559387799623),(486,1468220762757849094),(487,1468229558850871302),(500,8389042205),(503,7932982731445616508948),(515,12095970222088),(518,15053020595190753755202),(521,6308945990),(535,125908510580791),(539,2150175604651639207684296268627972),(543,56630687965263),(546,69827377619015),(551,563012082741321796),(585,30240126795781),(591,1108009767845380243),(594,8560329705974398378119),(604,122060220711062),(673,15436906723),(679,47832447131665),(693,9298167939327006572692),(697,132506722082952),(701,702629718503645212),(730,47831507435527),(731,62125158744081),(744,37480722248663321169739820),(751,1966243),(752,140204712960173),(753,4685981958108659130390),(754,1135039063399170220),(765,110621398517234025747955790),(767,8523620407),(778,1144046262788341934),(779,119989097627480888594112530),(785,76171182117838041390915780),(796,2751643665),(834,17114325164),(835,2068969203677620443952951140073476),(836,14430011413),(851,463924641380319239),(858,132505782591621),(862,8523276338),(872,140203706269886),(876,8523276326),(878,1787965337157812228),(881,1823994134176776196),(882,1842008532686258180),(884,19948751844240868136501252),(886,68726255394893),(891,3318043),(893,3252517),(897,3285287),(900,1769972931565568044),(901,118211594346631),(902,1783483730447679532),(904,1819512527466643500),(905,1842030525603495980),(906,32038674262801896899411984),(909,3350833),(910,14499618272979467206722),(911,14942340130748496445506),(913,9408979020803647135906),(920,3252549),(923,32039854985043497655132164),(925,3252551),(926,3318087),(928,1801492083522560018),(929,1837518131762454546),(930,14610298737421724516418),(931,3911173669917072728105),(933,262472305868950137102397882384),(934,69826370846779),(936,8523620432),(944,131951194325124),(961,3691397158),(962,8523224525002107011222),(988,454892702778163205),(990,56627600588807),(994,563005482785480745),(997,54429382639636),(998,1085471976418680977),(1000,5839044627),(1002,47832446869511),(1010,47832446959624),(1011,69827377741871),(1037,39035414544391),(1039,968375087236694163),(1049,68726724984891),(1054,123160269340878),(1056,2150098844208105591415721020260358),(1062,16107003984),(1090,55617339886213690410459230),(1105,3763527634444456624148),(1108,1040449724644516002),(1110,69827377741886),(1111,69827377741879),(1116,69827377766455),(1118,1071984270166614182),(1119,572025879736934462),(1122,963856087936049173),(1123,51682885394454),(1124,34088551882774),(1125,47832917008437),(1134,60480052568134),(1139,127008962699430),(1140,15503909014),(1141,130857387729111),(1152,262470492037476332793191841836),(1153,178125984538633),(1154,6308945939),(1159,968383332164452484),(1166,563012082607079492),(1167,8322211907),(1172,1044962122311065735),(1174,33854018585804027250196524),(1175,8523538487),(1176,123314603042287727034253344),(1177,47832447107091),(1181,32989040254996),(1182,562980193548083220),(1185,135254830145686),(1188,127558718603428),(1190,9371914363979785339006),(1193,34088551882790),(1194,1148557009711120606),(1195,9408947495606255190178),(1196,139652338819167),(1197,76171182117838041390874820),(1198,454892702644117542),(1201,32989040255012),(1204,55529833930793),(1205,968383331761438748),(1212,572025878931587117),(1213,30240126844950),(1215,62128917299217),(1217,76171219038349435975631020),(1221,68727664648261),(1223,140202833830071),(1229,13825712261),(1231,3557064723),(1232,56629010030633),(1233,69825297104947),(1234,6510329885),(1235,8523595835),(1236,14966071328),(1238,30239321489415),(1240,9999482902),(1243,29139205685253),(1246,463918595073040425),(1248,68723503702036),(1249,98410317651988),(1251,68723168157725),(1252,69827377405981),(1256,68727664943205),(1259,1044949475913932933),(1260,14430011540),(1263,1085498367650930864),(1267,572024230469492830),(1269,72846599224890719823233164),(1270,14362534021),(1276,118210789040275),(1279,1148555359034204343),(1283,56631627227183),(1288,1144046262788087982),(1289,8080498149338322731155),(1292,495452588557656105),(1293,47832715681845),(1294,572025879535558743),(1299,69827377872990),(1305,1144052858179518559),(1306,69827176046639),(1310,8523251547150365376687),(1312,1148519072331612326),(1318,69827377684542),(1320,9076843046387410083975),(1324,1085498367449768112),(1332,1906761924259398075710938697220100),(1334,9408978989464948195503),(1338,14610330271413866733609),(1339,131949919002691),(1345,138553565610012),(1348,69827377872958),(1351,9408947485154249990166),(1355,62125158727697),(1360,12012994615),(1364,68726725320740),(1365,62128917159968),(1368,2150190453584585897409895756611588),(1369,1148557009710866622),(1370,1787965339640979460),(1372,8389492787),(1374,123314603042287727034376258),(1375,59380540940324),(1376,22542136090629),(1378,6510305312),(1380,8523595831),(1382,16107003952),(1383,572013783363805225),(1384,138553766846531),(1388,98530332310453589293457414),(1389,4161200147),(1390,69825498669088),(1395,8523726935),(1403,15503966423),(1404,4161200178),(1409,2064491),(1411,4612172435777533607964),(1417,1024107),(1425,277330608654923736974124138512),(1428,122060220317767),(1431,9298127387684947132540),(1433,745559),(1434,68726255132717),(1441,59380540940356),(1445,495452587550908438),(1447,8523702366),(1452,563009333827641365),(1458,3763487110841554223108),(1460,3691249684),(1463,1144011620587798544),(1464,122408425186410819356295234),(1468,140204511576247),(1470,309519165997544756919495245870),(1473,486444291670548557),(1476,8389492827),(1483,77078245480486929828659406),(1488,463901001746030614),(1499,69827377897573),(1500,12027772588649064611918),(1502,17614360195764928077450771906454241284),(1506,53331683303456),(1510,631423777164660361275428536358),(1520,8523620381),(1538,5839020087),(1540,6510215197),(1542,29139205857302),(1543,53329870954518),(1549,1071984270166909094),(1551,1148545463832297679),(1553,123153825849411),(1554,5839020054),(1559,1135039063399170237),(1560,463926291520200745),(1563,15369650324),(1568,15369691284),(1569,8560253110688288637014),(1570,129757943210148),(1571,1108003719927685270),(1574,4161200181),(1576,8523276341),(1578,1108007568553951367),(1586,628947897750361596845895303334),(1587,69826572509251),(1594,1071983720276615239),(1596,88859848212345678522023942),(1602,3557007382),(1604,68727664451629),(1605,29139809861637),(1607,68723033915437),(1615,1008926177124515936),(1616,262470492037476332790507159556),(1620,122060220588179),(1621,454892702778335252),(1629,8523538514),(1635,69826572509271),(1636,69827377856572),(1643,69827377356839),(1644,279807395833728110513388732462),(1646,17614360195764928077464284904494039061),(1657,17593662578695),(1659,69825297080375),(1661,5838905373),(1663,68723503702052),(1667,508967236468842544),(1669,5838708756),(1674,563001636575395866),(1677,105015642783906),(1683,69827176570927),(1689,1946337288),(1693,47832447057940),(1695,7010609525906457469073),(1697,127557308579909),(1700,508963389318815791),(1701,62129655373872),(1705,631422266376491896438263136413),(1709,1035927981732978822),(1714,69825632911422),(1715,37480611401557445557133340),(1718,508963389520404559),(1719,1148557008569884834),(1720,2292174748450383325177172637827076),(1721,53329065590801),(1722,53329065574417),(1739,77078356160951372085706926),(1741,9408884439714383716527),(1743,508967235126427693),(1746,5838708744),(1751,140204712779959),(1756,62127776047141),(1757,15504023716),(1758,454917441991213061),(1760,69826371108911),(1763,1842008535035191302),(1764,6509740052),(1766,139103254085660),(1770,17047404641),(1775,69825095983126),(1781,56628540252201),(1783,950363987329343654),(1786,436896996301971476),(1788,1008906380612730967),(1801,139654956302364),(1805,139103656788064),(1811,13758783636),(1818,8301890618265246646429),(1819,117657878831238),(1826,463926289976598566),(1833,69826370822199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742139 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78a01bc0370585 0x5fa10ac17f1ab6 0x19dc1bb426d84da 0x71c14583a48523) (w 0x17240c0854a856f 0x2ac55081988587 0x90c2f480ed1696 0xd7434289551056)) (q (w 0x327c55985211b5e 0x19d41be81b506fe 0x6fc0f740e981d2 0x1f320ccc295055a) (w 0x71402041bf86e6 0x9c20f7c075024a 0x2ac14441e983d2 0x7de0af81f68487))) (q (q (w 0x1760ef805d0489 0x27fc08183571c4d 0x29c17c86610572 0x177c14b81c70202) (w 0x1761b9805d0ce6 0x77e44989c70f59 0x8400e80170021 0x7617b81f8802f)) (q (w 0x8629c84d902e1 0x8428e8517002d 0x10e400b402189c2 0x1b4436789eb0d3a) (w 0x71407f836c84e3 0xa5c05340ff8532 0xa660a98112814f 0x7e2169c4631789)))) (q (q (q (w 0x93c08742d5834e 0x31e2127c2dd000e 0xa601483cd0f96 0x365a171ccf30db9) (w 0xf3463c42e594da 0x9b2174c53d0492 0x18c10a418b8316 0xa0469f406383c6)) (q (w 0x78c07b820083c7 0x3de14b828100f6 0x99453683311385 0x19dc34b8daf1b2e) (w 0x1ec0bf420186e6 0x39417142158502 0x31c0ac82d30e8a 0x9bc71a4265819e))) (q (q (w 0xc4a136c15d0732 0x86e1518af90436 0x22a171c1551555 0x18244c1864314b2) (w 0x9d41bf8301055a 0x47c11e408b852a 0x4041bc8def0cca 0x47e1b98297038e)) (q (w 0x180402d81f1002d 0x1d403c808e83e3 0xa3c4ef81f0811f 0x84a0f8c2850c02) (w 0x1e0c0138113018e 0x53c1898c4d01da 0xf1414f42138546 0x19d425d84b90cbe))))) (q (q (q (q (w 0x11b214acba101c6 0x4a4074429f9a96 0xd9438640e990e6 0x24c20eac1d506be) (w 0x43c03480c70dca 0x1cdc5628c8b0226 0x2aac64582d3158a 0x2b417342eb829e)) (q (w 0xdcc41b40ad8556 0x97410184b68557 0x177c24a867509d6 0x38c4d8829a8407) (w 0xed433a8943172e 0x4a61c78129048a 0x243c3b0807507ed 0xc1c099826b0092))) (q (q (w 0x12612283b50bbe 0x42122c4dd002d 0x5600f80150036 0x98200dc3e90f41) (w 0x88419881750326 0x7e06b8117069a 0x9aa094c14f0251 0x3243d4425d871e)) (q (w 0x4a4439882b10fa 0x4c030820304ba 0x303c3da40c9800e 0x82422787aa8253) (w 0x2b1455582d3186e 0x25ac0a78dc90186 0x38c101812907d2 0xb740db8495096e)))) (q (q (q (w 0x1e408580250956 0x9044cd801300c2 0xe3c33a89430192 0x1a742a18058804b) (w 0xc1c02480a5121e 0x80c62a84b7004a 0x125433a8013071e 0x23744444025802a)) (q (w 0x6540bf40499126 0x240202cc079051a 0x1940fc40c9991e 0x9657b80248217) (w 0x5426f84ed03d5 0x124464801a832b 0x16c36785e906ba 0x7ac1e281950d3a))) (q (q (w 0x250c0cb84b701c6 0xa144ab8125001a 0x9439184950cea 0x7c40124049802a) (w 0x15aa024c04900b7 0x65408b8197893e 0x12dc2a1890f0612 0x19d4006830718aa)) (q (w 0x9400a8723092a 0x21f2024c05b0092 0x584070405b8252 0xffc24386b5043a) (w 0x8c0ca83bd00f2 0x49462a84b71952 0x12401284950cea 0x5401280490242)))))) (q (q (q (q (q (w 0xa540ef40258026 0x65402d801b8036 0x80c4a184b701c6 0x2bdc01284950cea) (w 0x38c0ca805a8093 0x19d41018943096e 0xbac3d940e1892a 0x12dc0ca83e90f46)) (q (w 0x6dc01284950cea 0x384255804905ba 0xe3c13580548093 0xa5444940498092) (w 0x124391801b106e 0x12dc0ca8015004a 0x6e24a867515ee 0x15cc13883311381))) (q (q (w 0xdc0f580c3007a 0xdcc5bc869d0536 0x6541de805b12ae 0x12dc65480e30046) (w 0x6c1c7894318aa 0x12439184950cea 0x294095401b802a 0x125433a84ab18aa)) (q (w 0x65a011c01b004a 0x65418481170a86 0x315425b890f014a 0x125433a8af7060e) (w 0x7a40744025802a 0x54011801b0e46 0xde0768d328047 0x4c00d80230049)))) (q (q (q (w 0x8e0a789a90037 0x147c00b84ed00a9 0x6c28d80230a42 0x8e0c7817e8037) (w 0xb1a012c1ff0421 0x155a01ec2c51ace 0x13a443940498516 0x16e13c862a80ab)) (q (w 0x1c32053c015014d 0x5aa070c3350676 0x1e41de841907a2 0x5411240e99336) (w 0x4a600a82ac8243 0x346a0b0c01503d5 0x546a9416b802a 0x65e00a8d6e832b))) (q (q (w 0xd420efc0150f09 0x5415741e9802a 0x7c600a88a883d7 0xb2a0fcc0150479) (w 0x5419541ff802a 0x75e00a81d68407 0x9b2051c0150145 0x5407b421d802a)) (q (w 0x22600a808881ef 0x68a045c0150115 0x5403841a3802a 0x7f600a81fc80e3) (w 0x7da08fc015023d 0x540cc41f7802a 0x5600a82908333 0x8a112c06f080d))))) (q (q (q (q (w 0x3c41e64023851a 0x8f6009887281e3 0x9bc51e805902c9 0x15044948c6506e2) (w 0x16633d81c70526 0x289a0b2c81b079d 0x2102120c5f10a1a 0xc4104425d8b6a)) (q (w 0xa5c04780708063 0x1ae408082b9011f 0x1262a080488203 0x15040e3828b0af1) (w 0x7e60c781f88413 0x18b42f980990e29 0x2660c085470c4e 0x3452130c2690d09))) (q (q (w 0x179208cc5090232 0x9b60bf855704d2 0x1ce26e8073002d 0x42138cbb710c1) (w 0x222a03cc07900ea 0x24bc41b4279801a 0xa566e6887c8523 0x31c5de82330451)) (q (w 0xa8c4b182c5005a 0x367a016c2dd000e 0x19ec10442298456 0x9fc38d873e8413) (w 0x5d408581148457 0x344449410b858e 0x8ce11c87b481a3 0x8e600d803b0011)))) (q (q (q (w 0x15a214dc4e310d9 0xd0a028c56700a2 0x29a156c71f0e52 0xec45540a78cee) (w 0x4e409d88ac855f 0x20e209cc1150222 0x73a09dc8290036 0x7ec01a84a50cca)) (q (w 0xa3c14282970082 0x6c4314035838e 0x6c4364041912a 0x2443741cf9156) (w 0x16b450e88748013 0x217c00d887e851f 0xb2e1338872858f 0xa8c66e42ef81f2))) (q (q (w 0x17e41b58a8885e7 0x219400d88a085ef 0x20ec00d885a85f3 0xbfe01d887c85fb) (w 0x194a123c247106d 0x8c412d43018e82 0x14f416142319276 0x28d466b895c8607)) (q (w 0x13ac12243058d1a 0x258c0b7893a848b 0x20a4475882c82df 0x53c56e4309905e) (w 0x25fc13f862d157a 0x1c4c38885d116e2 0x1d42185c7090e2e 0x34e069830b08ca))))))) (q (q (q (q (q (q (w 0xa7e2e8829f0c59 0x1aec0c4cd070311 0xa7c20187430ca6 0x413f822312a6) (w 0x93c0c381530006 0x5bc10880cd04b6 0x1c4c04187530546 0x1c3437d87090e2e)) (q (w 0x21c427188888003 0x26dc07281128007 0x18a413f809d0136 0x1c5c38685d10c4e) (w 0x138c41540838e12 0x1543d6409b906e 0xc02c80559126 0x1ae430e809b052e))) (q (q (w 0x224a04ec0d30002 0xc2400182091c36 0x1ac13f818882df 0x524642811501ca) (w 0x3340b785e90106 0x1c3438b8001013a 0xc02000c0d30e12 0x6ec37f8703020e)) (q (w 0xd8456d8953009a 0x13634a82a519ee 0x5bc2f483630e99 0x60698001009a) (w 0x1362f985051b81 0xadc00140838002 0x5bc30a8a110136 0x4125808318a2)))) (q (q (q (w 0xb12000c6b90c3a 0x14b2001c2a50666 0xb8c001871116e2 0x43a041c0cd02aa) (w 0x11c08a409d81d6 0x1ee2023c0cd181a 0x52407e8dbd0c9e 0x34e06680030e1a)) (q (w 0x60c15282110591 0x26408840eb8f72 0x15240728423021e 0x142c386890119b2) (w 0xb14164864f1346 0x26607585f10422 0x71c0ef82690215 0x43c071809b052e))) (q (q (w 0x217c1498c1a81fb 0x26c0e3808709c6 0x17a404c82a501fa 0x7642a4408781a6) (w 0x132404cc90119b2 0x27409a814d04fe 0x1c2438686dd0e2e 0x193c32882a5054e)) (q (w 0x21c35f86bb007a 0xf62f880d301d6 0x3940a280450225 0x4f46b28098808b) (w 0x4240a6805304fe 0x34c08d80e5008a 0x1c4437186f70e1a 0x1c2438b80c7019e))))) (q (q (q (q (w 0x1a4c28586c4808b 0xa4c45e4045808a 0xa5c0e3867b05f6 0x6e4022835d0136) (w 0x1c2439f86ff0796 0x15401e85e90e26 0x462885f101a6 0xa6c42f403d8506)) (q (w 0xf417a89a6808b 0x11400080d300aa 0x50c360403d8506 0x94162864b0d86) (w 0x4c14a405381a6 0x11401e8053019a 0x16a01ec0010506 0x2e0c313405388d6))) (q (q (w 0x3ec156405b8b7e 0x416287b90a26 0x33457b8054810f 0x1b1c279805b010e) (w 0x11432586470d26 0x17cc0268d2706d6 0x6000803d0416 0x71c43788e71115)) (q (w 0x84c09d403d823e 0x73c020803d009b 0x15640f808e807b 0xa5c08f81c710de) (w 0x6c271887e80b7 0xf4043c1cf008a 0x151402d804c807b 0x21c0e78041007a)))) (q (q (q (w 0x6c43040018002 0x14414403d9116 0x224c002882e80b7 0x4c01a882a811f) (w 0xa0c0228c51011e 0x23e00080610d72 0x1f401a804d010d 0x4030808f0082)) (q (w 0xd64d48af68003 0x136434801b114d 0x219417c82f50d81 0x42d885ad111a) (w 0x27e403c81a28003 0x1c423883b07ae 0x1c440f8078811f 0x26e4fc81d08133))) (q (q (w 0x5b2000c08f0001 0x24bc12382971466 0x34e25580d10d72 0x31c4bd825502cd) (w 0x228c07a88cb019e 0x36ea075c001123e 0x37bc2a08d9b03f2 0xaac0e382970202)) (q (w 0x22ac14980eb048e 0xec25580d101a6 0x307c13540018002 0x3ae149800d0a82) (w 0x3ee271828310e5 0x3f625580411126 0x8c40668c511c25 0x20aa083c0010036)))))) (q (q (q (q (q (w 0x44403281a3029e 0x23a40718013021e 0x13bc0f887a08217 0x42c06180cd13b2) (w 0x49e0b581268217 0x41e083810b01f9 0x42e2558c51039d 0x71c1598665024d)) (q (w 0xa4c1eb810b106e 0x89c07e8679020e 0x5a446240fd8002 0x34419780010462) (w 0x1e4038410781fa 0x49c30e80590572 0x19ec0e3805b052e 0xcbc11386b91052))) (q (q (w 0x16c08f886e80b7 0x419781071052 0x25ea02dc0fd01a2 0x232c06780c702ce) (w 0x215c10288a301ea 0x366c090407190da 0xa4c14b8101002a 0x1c41238015838e)) (q (w 0x16c43680d31156 0x411380fd01a2 0xd60a780348003 0x38c01a8c851b99) (w 0x3ec01ac8e90026 0x16c01a804080b7 0x2443ca40358956 0x2cbc43e8d730ea2)))) (q (q (q (w 0xf5c474801301c6 0x42c41b84ab039e 0xd600080351126 0x34419782830089) (w 0xcbc004405b806a 0x2601a80d100b6 0x16e35c80351ba9 0x231c2f8831716c9)) (q (w 0x3bc5738413120a 0xfc35c85b51466 0xbfc000808d048e 0x2401a886d00b6) (w 0x33427282328003 0x21b402d82ff0002 0x21b2000c0350012 0x16e01a800904ce))) (q (q (w 0x840ae8cfb0f69 0xd4436805b05fe 0x600480011156 0xb411480830049) (w 0xa8c11785eb1ca6 0x1c342f780528013 0x93c07384930dd2 0x11c0018231022a)) (q (w 0x1c0668c0f02aa 0x24709800385ba 0x2616e80070036 0x2b345dc846b0455) (w 0x8342d685af109a 0x18740048409040e 0x6040e5821a8013 0x124c124853d016a))))) (q (q (q (q (w 0x1c628814f04f2 0x2c5dc402585ba 0x2afc5a181830762 0x10142d685af1106) (w 0x3401285ab0812 0x2600d800900c2 0x2e0038c670009 0x303c0718c470489)) (q (w 0x4ec709867d092a 0x400480258506 0xc3d340098036 0x21942ff807d02d2) (w 0x187446282008007 0xa0c437807d02d2 0x157c0018829052e 0xe01d80090002))) (q (q (w 0x8e46f5803b0049 0x21ba001c0010006 0xec11c80030506 0x260ab88648007) (w 0x13bc10781850f51 0x31444158297000a 0x112002c6b90026 0x1600280258076)) (q (w 0x4c43a81050319 0x2c0028025092a 0x9425580870d72 0x31e42fb83cc800b) (w 0x1bfc388873d00a2 0x4c41d400b8e12 0xd600d823e805b 0xe00080030009)))) (q (q (q (w 0x21f40098cfb10d9 0xc141887d1506 0x1413381ce800b 0x33ec2bd40478006) (w 0x11c43e802102ba 0xc00281cf1156 0x6c3d340018002 0x23c10940038f6e)) (q (w 0x71c4738054800b 0x3ac0804047852e 0x1409d804710de 0xfa414180030082) (w 0x63c6dd40058002 0x1200ac0150202 0x1a9c372400584ce 0x9cc6dc8647157a))) (q (q (w 0x11e16e80070546 0x182028c28d1889 0x11c01e8053801a 0x31c19d89630302) (w 0x124c08781b305e6 0x1e0c57c835f158a 0x1c151814f01da 0x11e45c82f905ba)) (q (w 0x39202aca1302c1 0x43c08a809d0052 0x1e1c1b980f68053 0x30c1328c4110de) (w 0xba401e828d0052 0x1c743a287050e72 0xbf41698aab0e3e 0x2b1409d83e90006)))))))) (q (q (q (q (q (q (q (w 0x27e2014c1b7029e 0x253427680d500aa 0x6c0f780e903fa 0x4ec014807d00c2) (w 0xfa402382830006 0xba002c0050002 0x48c6444029918e 0x161338004808f)) (q (w 0x20a4430829700b1 0x21fc00a882a80ab 0x4c432401590e6 0xa5c1d2809880b3) (w 0x20ac14983d7038e 0x218a02dc87310be 0x1ae45db801300aa 0x8c0b540558c3a))) (q (q (w 0xa34140807b01ee 0xa5c3d688810f1a 0x314402a805a8047 0x20a202ac0050002) (w 0x1ee01f80718026 0x1402a8c5100b6 0x29dc10b89e680ab 0x187445f821f065a)) (q (w 0x137c0b0405b8d1a 0x1ea43c484ed057a 0x2c12489c9029a 0x21c41ca853d0606) (w 0xbdc42f800d0432 0x16c0308c511056 0x2c628807a8017 0x14000805500b6)))) (q (q (q (w 0x1e9c462893c8017 0xd4437802102ba 0x1560028001058e 0x16ec2de80510079) (w 0xcf416680bd02ea 0x21bc05387a7118a 0x141638001006a 0x15602a813b0c3a)) (q (w 0x2c02a803500f9 0x16443a400b800a 0x20b2005c0050016 0x5b40114055986e) (w 0x24740a68055052e 0x262c2fd80c30226 0x24041e4804f0096 0x1c44222876f0dc6))) (q (q (w 0x104c01482730e26 0x12441b1836b169e 0x194424683a30c9a 0x32ec5268511125e) (w 0x2ccc67d80ef0d1a 0x1e840ae80208047 0x13943db404b9072 0x1eb202ac05d009f)) (q (w 0x12c02a8895014e 0x4ba00ac61d002a 0x2de4033868b1b8e 0x10f428e81130eee) (w 0x8400b814702be 0x138402780a7131e 0x121404440178c3a 0x843cb87b7012a))))) (q (q (q (q (w 0x4440a3814d00ca 0x1eba02ac297021e 0x1540278017014e 0x2ccc67d861d0096) (w 0x18aa00bc0ef184a 0x103412885ef08d2 0x11c21e811b0e22 0x1b8c37a826b072a)) (q (w 0x44c0338dc7001e 0xa3407b8789029a 0x33c3d488750c3a 0x16f45ac400f818e) (w 0x2ccc67d800f10e2 0x2f2007c0ef184a 0xa3419888710b7a 0x5343c480f703c6))) (q (q (w 0xdcc14b800f021e 0x5c43f87a91056 0x8c67d80ef002a 0x56077813e801f) (w 0x5e60286871145 0x5743d7804703e5 0xa8c0178c050042 0x1ba2023c0c7009e)) (q (w 0x1f940a1814d120a 0x323c0f9404f9a76 0x13c063804710ea 0xbc1b28015002e) (w 0x30144658a1b0f06 0x33ec077800f0546 0xfc025400f8046 0xe4c0068194808f)))) (q (q (q (w 0x20ac1428373052e 0x494023887f0f52 0xb0c179404780c2 0x3427287af0f56) (w 0x21c2025c163180a 0x21d4179800d0586 0x5c02781630096 0x1e0c0178365002a)) (q (w 0xa8c60288cb1436 0x8c0078061008e 0x400580ef19f6 0xfa40004005800a) (w 0x2c27287a68017 0xf5c04d400b8026 0x193c481854c801f 0x1a240be8cab0272))) (q (q (w 0x24c07085c70e62 0x21c410c83050f8a 0x56628882b001a 0x16c438800f10e5) (w 0x20ac00a80610386 0x31440db86b910be 0x400580050506 0x5601f882c801f)) (q (w 0x15042c289d70339 0x5c463388471b76 0x341dd84d910a6 0x332200bc9691086) (w 0x17ec11a81650582 0x1b8c3b783c90b6a 0x1c4438984450e7a 0xdac5a7841302ee)))))) (q (q (q (q (q (w 0xa4463849106c6 0x29342888b3315ce 0x1a3400b80ef1976 0x5e00780050002) (w 0x24b44c58c3110e1 0x5dc22280c9001a 0x231c25a836306d6 0xa0c5998ae700c2)) (q (w 0x1a340778a4d0a22 0x31d44384023851e 0x70c25a85e90596 0xbac573805b1bf2) (w 0x187449780ef0a22 0x5c611828f0046 0x3e0028001001e 0x1d1459180e51ae5))) (q (q (w 0x171c29685310a06 0xf46458ac50126 0x13417e82f9001a 0xbe41754017829e) (w 0x192c196402385fa 0x8c00b402982ee 0x14000800b058e 0x57c010400b801e)) (q (w 0x8e3db8777002f 0x3bc67d863909ca 0xbe007800b000a 0x1f144158331037d) (w 0x3417788710e8e 0x18443f87890f52 0xbc007800104ce 0x2c077863919f6)))) (q (q (q (w 0x1d4c237400f800a 0x13fc0a7852f016e 0x1024202884b10ea 0x140778639001e) (w 0xb3a007c02f0016 0x972023c3bb0a82 0x11b2025c2c5010a 0x27c323843f043e)) (q (w 0x1d4c386804d8356 0xa407980b70dba 0x79413b81dc809f 0xe54558804f0212) (w 0x33fc0bd804b018e 0x3094014804710e6 0x3bc31c80bb10e2 0x13b44ad404784ce))) (q (q (w 0x12e1dd85850a82 0x13e4cf8d7103c1 0x1b743a9804d01c1 0x4dc058404d8dca) (w 0xafc0268491120a 0x44403680bf009e 0x99c01485b5021e 0xcd40778c250c72)) (q (w 0xb043de804c8053 0x21cc01480cf018e 0x1ea443880470096 0x33ec1338639184a) (w 0x435280bb01de 0x3c30e800b005e 0x60008b13000a 0xeec2c286230405))))) (q (q (q (q (w 0x42002c0010a82 0x5fc02b81c9039a 0xa1c142833903f6 0x2e00080ab0326) (w 0x22940e785eb04bd 0x2944008400f8016 0x10cc617826d069a 0xa2c02482bb053a)) (q (w 0x2ac0c986790a82 0x6640ad40298002 0x224c00788370cfa 0x4436800b0052) (w 0x38c2798b288017 0x17ac2f183491432 0x3740d8400f914a 0x40098c41012e))) (q (q (w 0x73c006800f1126 0x2e005886d0036 0x75c08e8359165d 0x2c41b867d0562) (w 0x342005c00110da 0x47441b8acf000a 0x12ac00c800d0072 0x20da007c0010016)) (q (w 0x6401c811d064a 0xa600088ab0956 0x3442a0858505a1 0x341dd800f0052) (w 0xfea005c00b0956 0x29414683d900ea 0xb6a007c0010776 0xa344a4837f0156)))) (q (q (q (w 0xa6000800b0326 0x1cc3c4807703d9 0xeec05280c301ba 0x40098c4109d6) (w 0xa4005842f005f 0xbc6ba8780808f 0x294061870b00e6 0x125462084eb0776)) (q (w 0xa400580470002 0x4740f48392805f 0x17fc12381eb06fe 0x1f4000802f0016) (w 0x2c01d802f0c3a 0x38c4ac8884808f 0x30c3d38155021e 0x34417681c1023a))) (q (q (w 0xbc02388690172 0x435c800b0076 0x1242ff82468093 0xc6c53a4049805e) (w 0x2d2c3148121156a 0x1b4406885e90c22 0x14b455984f30ce6 0x1e9c12281551582)) (q (w 0x13bc0cb85e10b76 0x21a441d800906fa 0x1244378029008e 0x4017800b0076) (w 0x4740f482e48013 0x91c05c82b10cee 0x11c024886f0012 0x4017800b0076))))))) (q (q (q (q (q (q (w 0x2c01d802f008a 0x2e06f81f48013 0xa3426c81710405 0x462014c0010776) (w 0x3c434402f891e 0x21941a04047801a 0x17ac028800f0b76 0x64c16e80070012)) (q (w 0xa3462140498002 0x64c2a28049001e 0x882007c001008e 0x53c5b480c30156) (w 0xa344a486650002 0x40c9800f058e 0x45c06b8220801f 0x4055812c808f))) (q (q (w 0xb9c06180c08093 0x7ec03281a70fca 0x64c143828502fe 0x12e00080ab01ea) (w 0x1ddc06181591a75 0xeec146821505c2 0x40c980490156 0x3143ea8436809b)) (q (w 0x37d406581131606 0x1c352815505c6 0x134027c0f505ba 0x3e029800f0012) (w 0x1e4216806307f1 0x2ac121801f0bca 0x1446dd89490cca 0x2435283bb051a)))) (q (q (q (w 0x430e819305ba 0x21a2007c053001e 0x136006801f8026 0x3a005c0010015) (w 0x12c014404d809a 0x1e0a025c00f009a 0x4a4150826f05aa 0x19406182b50442)) (q (w 0x2ac0a4803716d2 0x1874014404d8002 0x11a007c00f0096 0x76c56c40478002) (w 0x1b7424889330fa2 0x3d416e80070e76 0x1c0b9823c8097 0x1ce4078405185ba))) (q (q (w 0x1114327870905ce 0xd042b785690b8a 0x22fc2f5836106ce 0x1c4328863035e) (w 0x17fc028405585ba 0x146004805300aa 0x310405280c307dd 0x15600083bb006a)) (q (w 0xb4c01380ad1941 0x1c0768dc9158a 0xbe44d68aab05ba 0x5c1634057835e) (w 0x154437878700ae 0x1eda02bc1af0b6e 0xd4620815501ba 0xb1a02cc0010036))))) (q (q (q (q (w 0x1644378021029e 0x1440208057028e 0x1a94002405180a6 0x14400480530c3a) (w 0x15e4978051801e 0x37244d6802714d1 0xb74003814f09fe 0x3c02cc00101ea)) (q (w 0x14c0048051009e 0x2ccc5be8ab880b7 0xb9c2f782a9078e 0x1c0d789bd1696) (w 0x1e3202ec0f505ba 0x18e44a8873002e 0x3d43528639000a 0x16c004805d0c3a))) (q (q (w 0x3c029805700a2 0x14600081f6801f 0x4ea029c0010381 0x15e007882b0506) (w 0x2b04079825701b5 0x16e0aa89a505c6 0x3c415826700ad 0x15c006802880af)) (q (w 0x15c00780708053 0x20bc663883480bb 0x24352800d000a 0x57c31c8780800b) (w 0x1441c802101de 0x1740148057001e 0x28a006c053000b 0x3e000800b8016)))) (q (q (q (w 0x24007817310c5 0x400f802d0172 0x7e0008032801f 0x2e000800b0f4d) (w 0x69c1a683311799 0x19dc1a78a410206 0x474144886f04c6 0x2f84020805503d2)) (q (w 0x13cc0aa82b10172 0x2c0008009134a 0x4c0d2400b803e 0xd6400840298002) (w 0x21bc08e8133069e 0xeec014885f001e 0x7c00580010562 0x21ca005c005001a))) (q (q (w 0x7c03080b9198e 0x4002800b04ce 0x293401782de801f 0x8b4008402d8d1a) (w 0xac40f4811d06b2 0x5c400083bb0266 0x3c002803389b2 0x6c441e8bcc801f)) (q (w 0x38dc0cd81a70662 0x19dc16b834f1482 0x21cc43f81e9023a 0xac405c80090d4a) (w 0x3c25580330002 0x3400f806104ce 0x882002c00b000a 0x412640098002)))))) (q (q (q (q (q (w 0x36000811c8017 0x372007c0010569 0x406b401f8002 0x10600080de8067) (w 0xdfa02ac0010561 0x409440578002 0x19e00082d680bb 0xbc2036c00105b1)) (q (w 0x409540718002 0x1e6000814a80ef 0xc4203dc001060d 0x458340838002) (w 0x226000834c810b 0xe2046c001069d 0x402f40398002 0x23e00080d880bf))) (q (q (w 0x10a048c00104e9 0x40da40438002 0x25e00080aa8127 0x64204cc001033d) (w 0x400c409b8002 0x27600080ae8033 0x62a045c0010115 0x407f409f8002)) (q (w 0x600081988147 0xe6a005c0910015 0x2440ae821d04c2 0x22403c80108123) (w 0xcc020801080f3 0x10404d80088067 0x29e04b81e6814b 0x1e2007c09b001d)))) (q (q (q (w 0x15433e80a30002 0x104007409b812e 0x30c04c400f8022 0x52435e810f0542) (w 0x25c27787a901da 0x2a020c09b1056 0x194053400b803e 0x1ea45db803710f2)) (q (w 0x1b6415081a70016 0x1443880970d7a 0x3e044800e8017 0x20ac020800b10f9) (w 0x1dc005c2830136 0x2bdc4394041800a 0xda456489a109e6 0x20aa005c00b0082))) (q (q (w 0x2e020800b0052 0x2f843d340298056 0x217c014882900a6 0x1b40d0400b8016) (w 0xae497800a8053 0xe2020c2670015 0xac123800d0076 0x12a005c00b0956)) (q (w 0x12e07a89ad004e 0x104015805f1055 0x104438800b176e 0xae009800b800a) (w 0x106497800510c2 0x56002800b002a 0x25e4496823b1201 0x142c12c864f0552))))) (q (q (q (q (w 0x1b6435e85ad0a26 0xb74003825f115e 0x149c022868d002a 0x20a202fc02b0016) (w 0x2c015805f007e 0x149c012803880bf 0x24bc02f406d8956 0xbdc4d389008113)) (q (w 0x25e404488310a22 0x1a3429e823b02a2 0x17c00a8ddf000e 0x26601f800a8113) (w 0x104c4d387e70261 0x26e02f851115ce 0x32ec04d864d12f1 0x9400682908137))) (q (q (w 0x2c255852700da 0x26a051c05f004b 0x17c00a80ef0112 0x2200ac0a30132) (w 0xa6a014c0050052 0x9c2005c00b0056 0x1400580150056 0x20b2012c0250017)) (q (w 0x545db80050082 0x904016402b804a 0x5442180530f56 0x1401580250016) (w 0x2e0128015176e 0x20aa000c001001d 0x2a3c4e8401584ce 0x12402687b6804b)))) (q (q (q (w 0xae0058839012a 0x113c6b68031157d 0xdc400e402d8b7a 0x4402e81c504de) (w 0x2540528071008e 0x2c0158055012e 0x1d404f86848023 0x494045800f013a)) (q (w 0x1840088285012e 0x2840398786803b 0x24c001800f094e 0xe40b48057011e) (w 0x25c008801b0c3a 0x20a007c00b000a 0xf400fc097003e 0xc2015c0050016))) (q (q (w 0x30240e98aa908c6 0x2e24015800305c6 0xf417c800f0b7a 0x99c002800b003a) (w 0xae0d68042801f 0x21c2018c0c30105 0x13bc0488019003e 0x1404b80110036)) (q (w 0x7e018810e8033 0xb1c17f887101ea 0x1ea40a4800b000a 0x7400c80971056) (w 0x1b40224039801e 0x14f46a4802a8083 0x19cc29a80248087 0x2cc010804310c6))))))))) (q (q (q (q (q (w 0xf409d82f90006 0x96002800b0036 0x170c04084690851 0x10f426c81408087) (w 0x1cd41d98043081a 0x31401784e10dca 0x44c087806b0faa 0x1eac3c580f502a6)) (q (w 0x140038883105a 0x11634789d08087 0x7e0108147003d 0x144012804301ea) (w 0x281c3164047812e 0x16f401684690056 0x350c0e9402b805e 0xac41782930a6e))) (q (q (w 0x3bc018810d00ca 0x1e843c0802102a6 0x9402180471062 0x6401c80510082) (w 0x6c00e800f012e 0xcdc419400f8022 0x19dc04680008033 0x6008800f052e)) (q (w 0x14000826700ed 0x2cd403f8236801f 0x2a42e48179067e 0x2dbc03281d502be) (w 0xdc560804b0f2e 0x13943db81490c72 0x120c44588a1055e 0x21bc41c80f5114e)))) (q (q (q (w 0x1400580010026 0xfc005800f10fe 0x46005800f10fe 0x3d407c830f10e5) (w 0x6c007882b10be 0x3e03080010022 0xcc014807b13d9 0x1540068067011a)) (q (w 0x44007801b8002 0x6bc72281d4801f 0x57c031878b0f1e 0x4010852703fe) (w 0x1e0200ec00b000a 0x31430b801d02be 0x44c013806f0046 0x139400380b3021e))) (q (q (w 0x40098021028e 0x44030807d0016 0x6c005800f0026 0xcc014400f8022) (w 0x34033808d13da 0x2c002803c8023 0x2c03b82c68027 0xbfa00dc001000a)) (q (w 0x21c200ec01b04ce 0x96002801b04ce 0x2013c0590001 0x1bb43a540298a9e) (w 0xae2de8d4b0c5a 0xac13d82770109 0x9c43a80291666 0x942de801b000e))))) (q (q (q (q (w 0x9e000801d001e 0xb6000806f0531 0x1140258a750055 0xb42de80190292) (w 0x21d4017c00101ea 0x1c0128027009e 0x5400d801d001e 0x14c3d540158036)) (q (w 0x94c0044025800a 0x234004c03300f2 0x15400680530f6e 0x9600780250016) (w 0x2b440128b0300b5 0x1400086a5001e 0x2340068008804f 0x3c013887f10e2))) (q (q (w 0x6c00a8055003a 0x1e52004c00b000a 0x3d4119802d002e 0xec157824709ca) (w 0x2429380870956 0x3140d440158016 0x8942db81bd02f2 0x57c3c3827d152e)) (q (w 0xd4437802101da 0xbe40098527001e 0x400484e50006 0x16f400180190016) (w 0x3c009813b09ca 0x2c00a80070012 0x840af80428007 0x24007888b09ca)))) (q (q (q (w 0x2c0028003002a 0x1e8401480228027 0x2c001800909ca 0x22840178838802f) (w 0x5c00380090a4e 0x5400780130006 0x1e3c017401b8016 0x57c077802d0f02)) (q (w 0x6c00385270042 0x3c0048013002e 0x102001c003002a 0x21ba003c527001a) (w 0xd400180550022 0x2c00080090a4e 0x3140348d708023 0x18e46d2802b0196))) (q (q (w 0x2b4407780451a16 0x42de80190d4a 0xb43c54001800a 0x34445805101de) (w 0x2002c00b000a 0x3c01280051142 0x149c01a80070022 0x600580090006)) (q (w 0x1400080ef003d 0x1c008800d004a 0x24293800f006a 0xb0006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h52 h58 h59 h64 h79 h96 h100 h106 h108 h110 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4028,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1040,(R u37 Z1873 37),Z2837⟩,⟨⟨Z262,Z4141,Z262,Z262⟩,(R Z1204 u32 32),Z2052,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨(R (R Z559 u76 76) u79 79),Z1392,Z2390,Z3501⟩,⟨Z901,(R u96 Z1635 96),Z2646,Z3902⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),Z2863⟩,⟨⟨(R Z378 u136 136),Z4160,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1235,(R u110 (R u106 Z2148 106) 110),(R u121 Z3150 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R u21 Z1456 21),Z2425,Z3598⟩,⟨Z932,(R u37 (R u1 Z1672 1) 37),Z2691,Z3945⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R Z2909 u128 128)⟩,⟨Z455,Z1305,Z2222,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z740 15),(R Z1521 u32 32),(R u121 Z2516 121),Z3661⟩,⟨Z968,(R u106 Z1755 106),Z2766,Z3985⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),Z2011,(R u121 Z2941 121)⟩,⟨(R Z506 u76 76),Z1358,(R u110 (R u106 Z2366 106) 110),Z3323⟩,⟨(R (R Z825 u76 76) u79 79),Z1566,Z2607,Z3811⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1811,Z2797,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4033,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1049 21),(R u37 Z1880 37),Z2841⟩,⟨⟨Z287,Z4146,Z287,Z287⟩,(R u96 Z1216 96),Z2057,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨(R u12 Z576 12),Z1424,(R u15 Z2395 15),Z3517⟩,⟨Z908,(R u96 Z1643 96),Z2678,Z3909⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),(R (R Z1931 u46 46) u166 166),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z405,Z4166,Z405,Z405⟩,(R u57 Z1248 57),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z683,(R u85 Z1482 85),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3603⟩,⟨Z941,(R u101 (R u65 Z1698 65) 101),Z2700,Z3952⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4090,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,(R u37 Z1971 37),(R u57 Z2924 57)⟩,⟨Z465,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2299 u46 46) u173 173),Z3252⟩,⟨(R u15 (R u12 Z778 12) 15),(R u96 Z1530 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3670⟩,⟨Z972,Z1785,Z2771,Z3991⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4129,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1167 85),Z2027,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u12 Z516 12),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u110 Z2371 110),Z3351⟩,⟨(R u21 (R u1 Z847 1) 21),(R u15 Z1572 15),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3821⟩,⟨Z1016,(R u100 Z1850 100),Z2806,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z2852⟩,⟨⟨Z345,Z4150,Z345,Z345⟩,(R u96 Z1222 96),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u96 Z1431 96),(R u15 Z2401 15),Z3524⟩,⟨Z923,(R u96 Z1653 96),Z2682,Z3913⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4059,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u110 (R u101 Z1936 101) 110),Z2888⟩,⟨(R Z429 u137 137),(R u121 Z1265 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u110 Z710 110),Z1500,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3635⟩,⟨Z946,(R (R Z1734 u36 36) u42 42),(R u37 (R u21 Z2720 21) 37),Z3956⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4094,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1132 21),(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨(R Z484 u42 42),Z1331,(R u110 (R u101 Z2311 101) 110),(R Z3261 u128 128)⟩,⟨(R u15 Z786 15),(R u96 Z1539 96),Z2571,Z3694⟩,⟨Z983,(R u100 Z1796 100),Z2778,Z3999⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4133,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1180,(R u100 Z2042 100),(R u121 Z3029 121)⟩,⟨(R u12 Z520 12),Z1379,(R u110 Z2379 110),Z3415⟩,⟨(R u85 (R u65 Z873 65) 85),(R u96 Z1584 96),Z2627,Z3854⟩,⟨Z1027,(R u100 Z1857 100),Z2814,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u101 Z1895 101),Z2856⟩,⟨⟨Z370,Z4155,Z370,Z370⟩,(R u96 Z1226 96),(R u121 (R u106 Z2100 106) 121),(R u121 Z3137 121)⟩,⟨(R u15 Z622 15),(R Z1444 u76 76),Z2413,Z3550⟩,⟨Z927,(R (R u96 Z1657 96) u128 128),Z2686,Z3941⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u110 (R u101 Z1940 101) 110),Z2904⟩,⟨(R u65 Z441 65),(R u121 Z1277 121),(R Z2218 u108 108),Z3211⟩,⟨(R u15 Z730 15),Z1517,(R (R Z2486 u108 108) u128 128),Z3644⟩,⟨Z958,(R u100 Z1751 100),(R u101 (R u85 Z2746 85) 101),Z3981⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R u121 Z2937 121)⟩,⟨Z502,(R Z1339 u122 122),(R u110 (R u106 Z2356 106) 110),Z3318⟩,⟨(R u12 Z795 12),Z1543,(R Z2591 u122 122),Z3706⟩,⟨Z990,(R u100 Z1800 100),Z2793,Z4003⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4137,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1192,Z2046,(R u121 Z3039 121)⟩,⟨(R u15 Z531 15),Z1388,(R u15 Z2386 15),Z3488⟩,⟨Z896,Z1597,Z2642,Z3898⟩,⟨Z1036,(R u100 Z1867 100),Z2824,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4029,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1041,(R u37 Z1875 37),Z2838⟩,⟨⟨(R Z270 u5 5),Z4142,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1206 u32 32),(R u100 Z2054 100),(R (R Z3100 u122 122) u128 128)⟩,⟨(R (R Z560 u76 76) u79 79),Z1393,(R u15 Z2391 15),Z3503⟩,⟨Z903,(R u96 Z1637 96),Z2674,Z3904⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4049,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),(R u37 Z1906 37),Z2869⟩,⟨⟨Z400,Z4161,Z400,Z400⟩,(R u57 Z1239 57),(R u110 (R u106 Z2150 106) 110),Z3155⟩,⟨(R (R Z670 u69 69) u79 79),(R u21 Z1458 21),(R Z2430 u79 79),Z3599⟩,⟨Z933,(R u37 (R u1 Z1677 1) 37),(R u100 Z2692 100),Z3947⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R Z2910 u128 128)⟩,⟨Z459,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z743 15),(R Z1524 u32 32),Z2537,Z3663⟩,⟨Z969,(R u106 Z1758 106),Z2767,Z3986⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),Z2019,(R u121 Z2942 121)⟩,⟨Z512,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u110 (R u106 Z2367 106) 110),Z3325⟩,⟨Z830,(R u15 Z1569 15),Z2610,Z3816⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1817,Z2802,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4034,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1050 21),(R u37 Z1885 37),Z2842⟩,⟨⟨(R Z295 u69 69),Z4147,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1217 96),Z2061,Z3105⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u96 Z1425 96),(R u15 Z2398 15),Z3519⟩,⟨Z920,(R u96 Z1644 96),(R u100 Z2679 100),Z3910⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),(R u110 (R u101 Z1933 101) 110),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,(R u57 Z1251 57),Z2170,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z693 u46 46) u142 142),(R u85 Z1490 85),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3613⟩,⟨Z943,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3953⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4091,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨(R u12 Z470 12),Z1322,(R u110 (R u101 Z2304 101) 110),(R Z3258 u128 128)⟩,⟨(R u15 Z781 15),Z1532,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3689⟩,⟨Z979,(R Z1786 u36 36),Z2773,Z3992⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4130,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1168 85),Z2031,(R u121 Z3026 121)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1370,(R u110 (R u106 Z2372 106) 110),Z3357⟩,⟨(R u21 (R u1 Z849 1) 21),(R u15 Z1573 15),(R (R Z2617 u52 52) u179 179),Z3823⟩,⟨Z1018,(R u100 Z1851 100),Z2811,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u101 Z1891 101),Z2853⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4152,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u96 Z1223 96),(R Z2086 u42 42),(R u57 Z3117 57)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u96 Z1433 96),(R u15 Z2402 15),Z3525⟩,⟨Z924,(R (R u96 Z1654 96) u128 128),(R u100 Z2683 100),Z3914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u101 Z1937 101),Z2889⟩,⟨(R u65 Z434 65),(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u110 Z3192 110)⟩,⟨Z718,Z1506,(R u110 Z2463 110),Z3639⟩,⟨Z954,(R (R Z1736 u36 36) u42 42),(R u101 (R u85 Z2736 85) 101),Z3957⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4095,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z491,(R Z1336 u122 122),(R u101 Z2316 101),(R Z3262 u128 128)⟩,⟨(R u12 Z788 12),(R u96 Z1540 96),Z2583,Z3696⟩,⟨Z985,(R u100 Z1797 100),Z2790,Z4000⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4134,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1182,(R u100 Z2043 100),(R u121 Z3036 121)⟩,⟨(R u12 Z521 12),Z1384,Z2382,Z3417⟩,⟨(R u85 (R u65 Z875 65) 85),(R u96 Z1586 96),Z2630,Z3866⟩,⟨Z1028,(R u100 Z1860 100),Z2815,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),(R u101 Z1896 101),Z2858⟩,⟨⟨Z372,Z4157,Z372,Z372⟩,Z1227,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨(R Z643 u5 5),Z1447,Z2414,Z3551⟩,⟨Z929,(R (R u96 Z1658 96) u128 128),(R u100 Z2687 100),Z3942⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4083,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R Z2906 u128 128)⟩,⟨(R u65 Z443 65),Z1282,(R Z2219 u108 108),Z3226⟩,⟨(R u15 Z731 15),Z1518,Z2488,Z3645⟩,⟨Z959,(R u106 (R u100 Z1752 100) 106),Z2753,Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1143 21),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨(R u106 Z503 106),(R Z1340 u122 122),(R u110 Z2358 110),Z3319⟩,⟨(R u96 Z817 96),Z1544,(R Z2592 u122 122),Z3756⟩,⟨Z992,(R u100 Z1801 100),Z2794,Z4004⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4138,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1195,(R u100 Z2048 100),(R u121 Z3040 121)⟩,⟨Z532,Z1389,Z2387,Z3491⟩,⟨Z897,(R Z1605 u79 79),Z2643,Z3899⟩,⟨Z1037,(R (R u100 Z1868 100) u108 108),Z2829,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4030,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1044 21),(R u37 Z1876 37),Z2839⟩,⟨⟨(R Z272 u5 5),Z4143,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u96 Z1213 96),(R u100 Z2055 100),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨(R u12 Z567 12),(R u96 Z1421 96),(R u15 Z2392 15),Z3505⟩,⟨Z904,(R u96 Z1638 96),(R u100 Z2676 100),Z3905⟩⟩,⟨⟨⟨Z35,Z4051,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),Z2875⟩,⟨⟨Z402,Z4163,Z402,Z402⟩,(R u57 Z1242 57),(R u106 Z2152 106),Z3158⟩,⟨Z671,(R u21 Z1462 21),(R Z2432 u79 79),Z3601⟩,⟨Z934,(R u37 (R u1 Z1678 1) 37),(R u100 Z2693 100),Z3948⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4088,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R Z2911 u128 128)⟩,⟨(R u12 Z460 12),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2287 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z745 15) u143 143),(R u96 Z1527 96),Z2541,Z3665⟩,⟨Z970,Z1765,Z2768,Z3989⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,(R u85 Z1159 85),Z2025,(R u121 Z2943 121)⟩,⟨(R u15 (R u12 Z513 12) 15),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u110 (R u106 Z2368 106) 110),Z3327⟩,⟨(R u21 (R u1 Z836 1) 21),(R u15 Z1570 15),Z2613,Z3817⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1847 100),Z2803,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4036,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1052 21),(R u37 (R Z1888 u5 5) 37),Z2849⟩,⟨⟨(R Z298 u69 69),Z4148,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1219 96),Z2064,(R u57 Z3106 57)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u96 Z1427 96),Z2399,Z3521⟩,⟨Z921,(R u96 Z1646 96),Z2680,Z3911⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4057,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1079 21),(R u101 Z1934 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z408 1),(R u57 Z1254 57),Z2181,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R Z695 u46 46) u142 142),(R u85 Z1493 85),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3632⟩,⟨Z944,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3954⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4092,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R u37 Z1974 37),(R u57 Z2926 57)⟩,⟨(R u12 Z471 12),Z1325,(R u110 (R u101 Z2307 101) 110),(R Z3259 u128 128)⟩,⟨(R u15 (R u12 Z782 12) 15),(R u96 Z1537 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3690⟩,⟨Z980,(R Z1787 u36 36),Z2776,Z3997⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4131,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1169 85),(R Z2033 u36 36),(R u121 Z3027 121)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1373,(R u110 (R u106 Z2373 106) 110),Z3373⟩,⟨(R u85 (R u65 Z862 65) 85),(R u96 Z1580 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3824⟩,⟨Z1019,(R u100 Z1854 100),Z2812,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),(R u101 Z1892 101),Z2854⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4153,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1224,(R u121 (R u106 Z2093 106) 121),(R u57 Z3118 57)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1435,Z2409,Z3545⟩,⟨Z925,(R (R u96 Z1655 96) u128 128),Z2684,Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4061,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R u101 Z1938 101),Z2895⟩,⟨(R u65 Z437 65),(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u110 Z3204 110)⟩,⟨(R u15 Z727 15),Z1507,(R u110 Z2465 110),Z3641⟩,⟨Z956,(R u106 (R u100 Z1749 100) 106),(R u101 (R u85 Z2742 85) 101),Z3959⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4096,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R u121 Z2935 121)⟩,⟨(R u106 Z492 106),(R Z1337 u122 122),(R u101 Z2317 101),Z3263⟩,⟨(R u12 Z790 12),(R u96 Z1541 96),(R Z2588 u122 122),Z3699⟩,⟨Z988,(R u100 Z1798 100),Z2791,Z4001⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4135,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1188,(R u100 Z2044 100),(R u121 Z3037 121)⟩,⟨(R u12 Z522 12),Z1386,Z2383,Z3446⟩,⟨Z883,(R u96 Z1588 96),Z2632,Z3868⟩,⟨Z1029,(R (R u100 Z1865 100) u108 108),Z2816,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R u101 Z1898 101),Z2859⟩,⟨⟨Z373,Z4158,Z373,Z373⟩,(R u96 Z1228 96),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨Z651,(R u21 Z1449 21),Z2416,Z3555⟩,⟨Z930,Z1659,(R u100 Z2689 100),Z3943⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),Z1958,(R Z2907 u128 128)⟩,⟨(R u65 Z446 65),Z1288,(R Z2220 u108 108),Z3227⟩,⟨(R u15 Z733 15),Z1519,(R u57 Z2490 57),Z3649⟩,⟨Z962,(R u106 (R u100 Z1753 100) 106),Z2764,Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4102,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨(R u106 Z504 106),Z1341,(R u110 (R u106 Z2361 106) 110),Z3321⟩,⟨(R u96 Z819 96),Z1553,(R Z2593 u122 122),Z3767⟩,⟨Z995,Z1808,Z2795,Z4005⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4139,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1201,(R u100 Z2049 100),(R u121 Z3041 121)⟩,⟨Z554,Z1390,Z2388,Z3495⟩,⟨Z898,(R u96 Z1633 96),Z2644,Z3900⟩,⟨Z1038,(R (R u100 Z1869 100) u108 108),Z2830,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4032,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1048 21),(R u37 Z1879 37),Z2840⟩,⟨⟨Z285,Z4144,Z285,Z285⟩,Z1215,(R u100 Z2056 100),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u12 Z570 12),Z1422,Z2394,Z3506⟩,⟨Z906,(R u96 Z1640 96),Z2677,Z3908⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4052,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u37 Z1911 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z404,Z4164,Z404,Z404⟩,(R u57 Z1245 57),(R u110 (R u106 Z2161 106) 110),Z3167⟩,⟨Z677,(R u85 Z1475 85),Z2435,Z3602⟩,⟨Z936,(R u101 (R u65 Z1692 65) 101),Z2695,Z3951⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4089,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨(R u12 Z462 12),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2291 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z777,(R u96 Z1529 96),Z2560,Z3668⟩,⟨Z971,Z1782,Z2770,Z3990⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4128,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1166 85),Z2026,(R u121 Z2944 121)⟩,⟨(R u12 Z515 12),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u110 Z2369 110),Z3328⟩,⟨(R u21 (R u1 Z842 1) 21),Z1571,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3820⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1848 100),Z2804,Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1057 21),(R u101 Z1889 101),Z2850⟩,⟨⟨Z300,Z4149,Z300,Z300⟩,Z1221,(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1429,(R u15 Z2400 15),Z3522⟩,⟨Z922,(R u96 Z1649 96),(R u100 Z2681 100),Z3912⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4058,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u101 Z1935 101),Z2886⟩,⟨(R u1 Z415 1),Z1256,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z698,Z1496,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3633⟩,⟨Z945,Z1712,(R u37 (R u21 Z2719 21) 37),Z3955⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4093,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R Z1983 u167 167),(R u57 Z2927 57)⟩,⟨(R u12 Z473 12),Z1328,(R u110 (R u101 Z2310 101) 110),(R Z3260 u128 128)⟩,⟨(R u15 (R u12 Z784 12) 15),(R u96 Z1538 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3691⟩,⟨Z982,(R Z1788 u36 36),Z2777,Z3998⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4132,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1170 85),(R Z2034 u36 36),(R u121 Z3028 121)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1375,(R u110 (R u106 Z2374 106) 110),Z3375⟩,⟨(R u85 (R u65 Z868 65) 85),(R u96 Z1583 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3825⟩,⟨Z1022,(R u100 Z1856 100),Z2813,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R u101 Z1894 101),Z2855⟩,⟨⟨Z353,Z4154,Z353,Z353⟩,(R u96 Z1225 96),(R u121 (R u106 Z2096 106) 121),(R u121 Z3132 121)⟩,⟨(R u15 Z621 15),(R u96 Z1438 96),Z2411,Z3546⟩,⟨Z926,(R (R u96 Z1656 96) u128 128),(R u100 Z2685 100),Z3917⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1102 u150 150),(R u110 (R u101 Z1939 101) 110),Z2901⟩,⟨(R u65 Z440 65),(R u121 Z1274 121),(R Z2217 u108 108),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u15 Z728 15),Z1510,(R u110 Z2476 110),Z3642⟩,⟨Z957,(R u100 Z1750 100),(R u101 (R u85 Z2745 85) 101),Z3960⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),(R u101 Z1995 101),(R u121 Z2936 121)⟩,⟨(R u106 Z495 106),(R Z1338 u122 122),(R u101 Z2322 101),Z3317⟩,⟨Z792,(R u96 Z1542 96),(R Z2589 u122 122),Z3703⟩,⟨Z989,(R u100 Z1799 100),Z2792,Z4002⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4136,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1189,Z2045,(R u121 Z3038 121)⟩,⟨Z528,Z1387,Z2385,Z3447⟩,⟨Z894,Z1592,Z2641,Z3896⟩,⟨Z1035,(R (R u100 Z1866 100) u108 108),Z2823,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u101 Z1901 101),Z2862⟩,⟨⟨(R Z376 u136 136),Z4159,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1231,(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨(R (R Z666 u69 69) u79 79),(R u21 Z1452 21),Z2420,Z3557⟩,⟨Z931,(R u37 (R u1 Z1666 1) 37),(R u100 Z2690 100),Z3944⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z2908⟩,⟨(R u65 Z447 65),Z1293,(R Z2221 u108 108),Z3231⟩,⟨(R u15 Z734 15),Z1520,Z2511,Z3651⟩,⟨Z967,(R u100 Z1754 100),Z2765,Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u151 151),Z2009,(R u121 Z2940 121)⟩,⟨(R u106 Z505 106),Z1352,(R u110 (R u106 Z2362 106) 110),Z3322⟩,⟨(R u96 Z823 96),(R u15 Z1565 15),Z2594,Z3774⟩,⟨Z1001,Z1809,Z2796,Z4006⟩⟩,⟨⟨⟨Z247,Z4140,Z247,Z247⟩,(R Z1203 u32 32),Z2051,Z3052⟩,⟨Z558,Z1391,(R u15 Z2389 15),Z3500⟩,⟨Z899,(R u96 Z1634 96),Z2645,Z3901⟩,⟨Z1039,(R (R u100 Z1870 100) u108 108),Z2832,Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
