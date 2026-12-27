import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2732400 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11275165736) (lf 155655) (lf 155655)) (lf 15906250925) (lf 909391) (lf 1153058410315186360)) (node (node (lf 113811198697607) (lf 2031851) (lf 113811198697607) (lf 113811198697607)) (lf 3557187603) (lf 745555) (lf 3424537)) (node (lf 1270064574820999186) (lf 1564859) (lf 61029808136231) (lf 3490121)) (node (lf 6641602578041397330052) (lf 1859779) (lf 69826572574823) (lf 3375485))) (node (node (node (lf 4630814725) (lf 138550679928886) (lf 4630814725) (lf 4630814725)) (lf 91277957943850287122137102) (lf 7584096337) (lf 208915598770268)) (node (lf 10403094675) (lf 12416622771) (lf 15101305051) (lf 3326247)) (node (lf 10537361557) (lf 16980123821) (lf 9076870067985174806694) (lf 3178845)) (node (lf 96218610196615) (lf 5839052807) (lf 62129722499121) (lf 125353990062096))) (node (node (node (lf 10134560903) (lf 2031683) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 6107619411) (lf 141303956250849)) (node (lf 12147925139) (lf 101717107957927) (lf 6510272591) (lf 3391797)) (node (lf 123705863938193) (lf 69823350956087) (lf 909419) (lf 3457381)) (node (lf 162730472685604) (lf 22012362820) (lf 9445818464107209818288) (lf 105563585773596))) (node (node (node (lf 86321394720901) (lf 15033262176) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766697) (lf 1761367) (lf 3326211)) (node (lf 100615582834835) (lf 106115288719529) (lf 15504023779) (lf 3408193)) (node (lf 55528088969221) (lf 175926223028272) (lf 68726792233005) (lf 3309935)) (node (lf 483375) (lf 5436448781) (lf 2056371) (lf 15302156388)))) (node (node (node (node (lf 1335429) (lf 105565196386356) (lf 1335429) (lf 1335429)) (lf 1417357) (lf 16040714439) (lf 8389615675)) (node (node (lf 1225023082331250702) (lf 16644964464) (lf 1225023082331250702) (lf 1225023082331250702)) (lf 12550840499) (lf 1126020867820241050) (lf 3244315)) (node (lf 12550643867) (lf 12550824091) (lf 1612349146650951718) (lf 3244363)) (node (lf 1368103) (lf 6778560517) (lf 69826438291535) (lf 3473789))) (node (node (node (lf 11074084997) (lf 125357211287616) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 101553901350691461298487312) (lf 17249050861)) (node (lf 14161240211) (lf 12416622741) (lf 14832853149) (lf 3457321)) (node (lf 855771900466610318) (lf 16980025501) (lf 136905372803303) (lf 3318163)) (node (lf 127004935774343) (lf 98531217821735768159698950) (lf 1657386792661942320) (lf 98966247473176))) (node (node (node (lf 13355835527) (lf 1597566) (lf 13355835527) (lf 13355835527)) (lf 35737416572945) (lf 1794259) (lf 1157563659344281824)) (node (lf 12147990677) (lf 101717107859607) (lf 8523538511) (lf 3522869)) (node (lf 303139) (lf 11732696719070832541742) (lf 1958123) (lf 3408231)) (node (lf 128104447402149) (lf 1794253) (lf 1007699) (lf 125354795368476))) (node (node (node (lf 112711552868493) (lf 138553498501216) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607917) (lf 14430036119) (lf 3457285)) (node (lf 118209782145171) (lf 106115288703145) (lf 1603340847750594628) (lf 3522881)) (node (lf 88253503491431971867082756) (lf 12953526449) (lf 139104396091621) (lf 3441009)) (node (lf 1532077) (lf 100344827939109294114897932) (lf 1126035161941164210) (lf 2031651)))) (node (node (node (node (lf 1597575) (lf 16644472884) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 1712209) (lf 16980598971)) (node (node (lf 7674638247921714299016) (lf 2031742) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824083) (lf 68725718605853) (lf 3490077)) (node (lf 14698373275) (lf 16980123835) (lf 128108608413863) (lf 3391821)) (node (lf 56628540153895) (lf 125907840311429) (lf 132507192058063) (lf 3383707))) (node (node (node (lf 13221601413) (lf 16644571200) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 132506252353741) (lf 8523735103)) (node (lf 29138736029715) (lf 1499191) (lf 15101304989) (lf 3260715)) (node (lf 104463940632718) (lf 1135012671697354908) (lf 132506789388457) (lf 3473761)) (node (lf 127005875298439) (lf 127008023044231) (lf 132507192107185) (lf 125354526933016))) (node (node (node (lf 7305658333200028598407) (lf 14362173526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91882494582086001678942224) (lf 14698569875) (lf 1157561459784024256)) (node (lf 30238247673875) (lf 9076653869361651925142) (lf 193520556802128) (lf 3473719)) (node (lf 1368227) (lf 12953575607) (lf 68727060930661) (lf 3539303)) (node (lf 128104447385737) (lf 1925327) (lf 679987) (lf 11275624488))) (node (node (node (lf 918828892453707908) (lf 16644866148) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030800529) (lf 1761433) (lf 3383707)) (node (lf 118209782145159) (lf 136902151184537) (lf 1603340847750348836) (lf 3293509)) (node (lf 95119098552453) (lf 9445602264933327044768) (lf 139104396091565) (lf 3539313)) (node (lf 1053944579064430754) (lf 15906480325) (lf 16577781975) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 125356540198966) (lf 1089541) (lf 1089541)) (lf 3154436111) (lf 6510223437) (lf 1711436586065690716)) (node (lf 1543675923) (lf 169328347856916) (lf 68725718491165) (lf 3309861)) (node (lf 10478164980977407000588) (lf 12953493677) (lf 9076870068535266394278) (lf 3424599)) (node (lf 88858040197222780681601030) (lf 5839118407) (lf 1080995317913600174) (lf 3539327))) (node (node (node (lf 1105927) (lf 14362894422) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 1080987069898670284) (lf 141304224751809)) (node (lf 29139004465157) (lf 1396149973036711958) (lf 16980353181) (lf 3211569)) (node (lf 12953329809) (lf 1564735) (lf 1117020816129425576) (lf 3309923)) (node (lf 1384489) (lf 180325276237892) (lf 132507057660081) (lf 10201579544))) (node (node (node (lf 756688309476966532) (lf 138552827412566) (lf 756688309476966532) (lf 756688309476966532)) (lf 132503030849705) (lf 1810629) (lf 3227907)) (node (lf 47832447000599) (lf 106115288719541) (lf 1153045214430625952) (lf 3391803)) (node (lf 29140078370853) (lf 1581121) (lf 68727060930605) (lf 3342701)) (node (lf 8560118005452542083208) (lf 1679437) (lf 2023635) (lf 14362632278))) (node (node (node (lf 11745239183) (lf 138553901154406) (lf 11745239183) (lf 11745239183)) (lf 8855301943827363070096) (lf 16711950489) (lf 3277077)) (node (lf 153933305790484) (lf 9150449853405299277976) (lf 1044961022799544484) (lf 3375433)) (node (lf 125905424130181) (lf 811075) (lf 8855504637150434525356) (lf 3252619)) (node (lf 7315234853) (lf 8707854109071898083468) (lf 16712130745) (lf 117659019165736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644374568) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417381) (lf 14027448519) (lf 2056315)) (node (node (lf 13892968591) (lf 16912449643) (lf 13892968591) (lf 13892968591)) (lf 3959873587) (lf 745499) (lf 3473689)) (node (lf 1270064576834273307) (lf 1532059) (lf 1612349146651181126) (lf 3539273)) (node (lf 8412526040113757855906) (lf 1613893) (lf 62129856897103) (lf 3391869))) (node (node (node (lf 9592613182896179609605) (lf 12214845494) (lf 9592613182896179609605) (lf 9592613182896179609605)) (lf 11879702695) (lf 6510223377) (lf 139105067180253)) (node (lf 12013707411) (lf 12148170917) (lf 139103322218715) (lf 3375401)) (node (lf 10537361549) (lf 16980123805) (lf 132506789404901) (lf 3244381)) (node (lf 127005338443943) (lf 6912794631) (lf 1657386792662171728) (lf 16644177936))) (node (node (node (lf 11208302727) (lf 2031811) (lf 11208302727) (lf 11208302727)) (lf 62125695672361) (lf 5839151123) (lf 141303956250817)) (node (lf 99516071190661) (lf 101717107957911) (lf 8523620439) (lf 3424565)) (node (lf 123708011454621) (lf 69823350956079) (lf 876643) (lf 3506533)) (node (lf 162730942472230) (lf 12175328519692063703106) (lf 9445818464106941382832) (lf 13087506460))) (node (node (node (lf 112709673787525) (lf 15772418144) (lf 112709673787525) (lf 112709673787525)) (lf 97318390276241) (lf 5839151175) (lf 3350935)) (node (lf 118209782161559) (lf 136902151184567) (lf 8634112179769926238370) (lf 3440961)) (node (lf 55528894341157) (lf 21475369008) (lf 110016382146554406048989228) (lf 3342703)) (node (lf 876591) (lf 6241755205) (lf 1859795) (lf 15436374118)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 1941677) (lf 13893165199) (lf 8523833435)) (node (node (lf 1225023082331250700) (lf 138554572243056) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 12148170899) (lf 1810525) (lf 3293467)) (node (lf 14698127515) (lf 16845856923) (lf 13208364209366475784230) (lf 3260747)) (node (lf 30239724216359) (lf 11953940561512599404548) (lf 69826438291503) (lf 3506557))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 132506252353743) (lf 17249050845)) (node (lf 7748434236364146507923) (lf 101716973625493) (lf 139103053766813) (lf 3506473)) (node (lf 104464343318678) (lf 16979959965) (lf 132506789404841) (lf 3375457)) (node (lf 100617059360903) (lf 127008023109831) (lf 1657386792527724592) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 1728659) (lf 1157563659344281792)) (node (lf 12147925125) (lf 105015642742935) (lf 1576329145255411790) (lf 3359031)) (node (lf 319523) (lf 106115691405495) (lf 1925347) (lf 3424615)) (node (lf 101716705222823) (lf 1925325) (lf 1007667) (lf 126454307012636))) (node (node (node (lf 112711552966797) (lf 15033417824) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 1108003719927611542) (lf 3482023)) (node (lf 12282159239) (lf 136902151184565) (lf 1603340847750594596) (lf 3547567)) (node (lf 88255274378863047984037892) (lf 17248559289) (lf 132507057823949) (lf 3457393)) (node (lf 1433763) (lf 14027432133) (lf 16712130791) (lf 2031779)))) (node (node (node (node (lf 1335443) (lf 12080627764) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 6510223439) (lf 16846119099)) (node (node (lf 7674638256168252850316) (lf 16912466044) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6863008549520194945170) (lf 68725987057741) (lf 3522845)) (node (lf 981886983818403986) (lf 12550840477) (lf 127008828350631) (lf 3178833)) (node (lf 56627600613383) (lf 15369543813) (lf 132507192058031) (lf 3408255))) (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 123709085556881) (lf 1720444884832075838)) (node (lf 15944596496389) (lf 34638307680295) (lf 123709890863261) (lf 3309867)) (node (lf 10805813393) (lf 1135012671697289372) (lf 136904835899561) (lf 3490145)) (node (lf 6715398561535624495238) (lf 963883583311200390) (lf 141303419363505) (lf 126454038577176))) (node (node (node (lf 92918464454791) (lf 15772336214) (lf 92918464454791) (lf 92918464454791)) (lf 91882494649641645491191824) (lf 1810643) (lf 3162371)) (node (lf 47830433718291) (lf 9076626847213796245654) (lf 17248821457) (lf 3506487)) (node (lf 1466531) (lf 12953575599) (lf 62129722662989) (lf 3178861)) (node (lf 6789194545579406164104) (lf 1794243) (lf 1666398938913718322) (lf 12215148598))) (node (node (node (lf 1171471) (lf 15301853284) (lf 1171471) (lf 1171471)) (lf 132504104607889) (lf 2040033) (lf 3178765)) (node (lf 1253401) (lf 7084382990303170461848) (lf 130307497435301) (lf 3342661)) (node (lf 125905692598437) (lf 565315) (lf 139104127590605) (lf 3359091)) (node (lf 1417261) (lf 13758931085) (lf 16577781943) (lf 100066832859176)))) (node (node (node (node (lf 2483134469) (lf 126456051843126) (lf 2483134469) (lf 2483134469)) (lf 7449468967) (lf 7583965261) (lf 208915598884972)) (node (lf 1812127763) (lf 1387137825643986964) (lf 12839492374438441861196) (lf 3211559)) (node (lf 1279072873654468628) (lf 12953493661) (lf 8781695141208057757862) (lf 3473751)) (node (lf 88859811084653856798556166) (lf 6912860231) (lf 1076488969238724782) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 15033172035) (lf 2617434119) (lf 2617434119)) (lf 35737416622097) (lf 1008921229322190992) (lf 141304224686305)) (node (lf 10182836931262867980292) (lf 1396146124410372118) (lf 9298167940976811278492) (lf 3309873)) (node (lf 15100813457) (lf 35738356244535) (lf 1117024664621465768) (lf 3375461)) (node (lf 26940786663461) (lf 180325276237892) (lf 9445818464107210014928) (lf 10940022812))) (node (node (node (lf 1155085) (lf 14362329174) (lf 1155085) (lf 1155085)) (lf 106114751783057) (lf 1810581) (lf 3252619)) (node (lf 47832446984211) (lf 101717107974313) (lf 1859683) (lf 3277119)) (node (lf 55528357437477) (lf 175926223028272) (lf 62129722466349) (lf 3211631)) (node (lf 8560118009301034123400) (lf 5436448837) (lf 2023603) (lf 15033172003))) (node (node (node (lf 13892722831) (lf 15436071014) (lf 13892722831) (lf 13892722831)) (lf 1466419) (lf 136354475983000) (lf 3277079)) (node (lf 18790686742) (lf 1531963) (lf 1062975421309026468) (lf 3408201)) (node (lf 125906229502117) (lf 1614019) (lf 9298240007368015970476) (lf 3449251)) (node (lf 11879686309) (lf 1695823) (lf 17249018089) (lf 123156577386536))))) (node (node (node (node (node (lf 1106053) (lf 138549740404776) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 16040730831) (lf 8523849851)) (node (node (lf 927837190414786694) (lf 1032299) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691405331) (lf 16846135515) (lf 3490073)) (node (lf 1270064576834265106) (lf 2056379) (lf 1612349146651181094) (lf 3162443)) (node (lf 8412490009117514285188) (lf 6778626117) (lf 62129856897071) (lf 3416479))) (node (node (node (lf 9463472261) (lf 117660629778496) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 7583965201) (lf 16980599021)) (node (lf 10403111059) (lf 12148170901) (lf 123709890977949) (lf 3408169)) (node (lf 10537312397) (lf 12148121757) (lf 136904835916005) (lf 3277149)) (node (lf 100616656707719) (lf 56630687948871) (lf 1657386792662171696) (lf 9664708624))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 12470404365078690807826) (lf 141303956119745)) (node (lf 12147957909) (lf 105015777091751) (lf 8523620431) (lf 3473717)) (node (lf 123708011454609) (lf 69823216705591) (lf 1007723) (lf 3539301)) (node (lf 162730942472228) (lf 1695949) (lf 9445818463007429755056) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 131956428636256) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833321) (lf 5839052823) (lf 3416479)) (node (lf 12282159251) (lf 136901614297257) (lf 1876069) (lf 3473729)) (node (lf 55528357404677) (lf 12953575609) (lf 110016824881924623630434348) (lf 3375473)) (node (lf 10994736881380318609442) (lf 7315497029) (lf 1859763) (lf 1925283)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 16040714383) (lf 8523833403)) (node (node (lf 6493974569610265067656) (lf 16107159664) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 68725987057755) (lf 3326235)) (node (lf 12550627475) (lf 12953542837) (lf 131407277777095) (lf 3293515)) (node (lf 56628003282983) (lf 15369609413) (lf 110620845065368920025317422) (lf 3539325))) (node (node (node (lf 10000375941) (lf 12885778496) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 123709085573265) (lf 16980484317)) (node (lf 1220629) (lf 12148056213) (lf 15101305037) (lf 3522857)) (node (lf 104464343318670) (lf 864793395117523100) (lf 136904835915945) (lf 3408225)) (node (lf 127005875364007) (lf 118211393151111) (lf 141303419363565) (lf 117657945423896))) (node (node (node (lf 13355901063) (lf 125358687682646) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 14698602707) (lf 1157563659344150720)) (node (lf 6641530511650192507012) (lf 7010591510958326464662) (lf 1843297) (lf 3408183)) (node (lf 811043) (lf 12953575611) (lf 2056427) (lf 3457383)) (node (lf 128104984289445) (lf 1695939) (lf 811091) (lf 16644276252))) (node (node (node (lf 774704907479523460) (lf 126459138850916) (lf 774704907479523460) (lf 774704907479523460)) (lf 106114751733905) (lf 1843415) (lf 3514795)) (node (lf 14429642887) (lf 136901614280873) (lf 1603336999258325028) (lf 3178821)) (node (lf 88255274414894044026257412) (lf 17248559281) (lf 132507057823917) (lf 3482023)) (node (lf 1532079) (lf 15906513101) (lf 16712130775) (lf 1032227)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 7583965263) (lf 1135045110511911098)) (node (lf 7674638256168252850312) (lf 1482805) (lf 53332555702301) (lf 3178789)) (node (lf 1286173) (lf 16980074677) (lf 131407143297191) (lf 3277139)) (node (lf 56628540203047) (lf 1026932878448541828) (lf 132507191861423) (lf 3441023))) (node (node (node (lf 13221798021) (lf 12885934144) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 132505178579089) (lf 141304224751857)) (node (lf 29139004497941) (lf 34638307581975) (lf 16980353229) (lf 3326251)) (node (lf 12953329821) (lf 1135009372759752860) (lf 136905372803241) (lf 3514795)) (node (lf 8486285992611741450374) (lf 1035941177349128326) (lf 132507057856721) (lf 16644243480))) (node (node (node (lf 92918464454789) (lf 131955757547606) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783081) (lf 1728709) (lf 3187075)) (node (lf 30238247673863) (lf 9076653869361651826838) (lf 15101206689) (lf 3522871)) (node (lf 1859747) (lf 12819325111) (lf 62129722662957) (lf 3244397)) (node (lf 8560118009301034123428) (lf 1925339) (lf 2056439) (lf 1597603))) (node (node (node (lf 9731956871) (lf 15435915366) (lf 9731956871) (lf 9731956871)) (lf 8855301943827497320616) (lf 1843353) (lf 3522833)) (node (lf 153933305790484) (lf 9150418326558640242840) (lf 1062977070778040516) (lf 3211591)) (node (lf 99517145063557) (lf 581699) (lf 139104127590573) (lf 3391859)) (node (lf 3288703013) (lf 15906611405) (lf 16577650871) (lf 105564391079976)))) (node (node (node (node (lf 2483200005) (lf 131953610063926) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 5436448785) (lf 208915598884956)) (node (lf 82814444134824463330082835) (lf 1387137825643986964) (lf 12839366271999406604316) (lf 3227943)) (node (lf 1279072873654419468) (lf 16980123829) (lf 9076843046387410583718) (lf 3490135)) (node (lf 88859811120685952352403462) (lf 5302181895) (lf 1974385) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 15033983072) (lf 4764917767) (lf 4764917767)) (lf 62126769446959) (lf 1080978823360118928) (lf 141304224686273)) (node (lf 99516339626131) (lf 1396149973036613654) (lf 6510305367) (lf 3326257)) (node (lf 15101075617) (lf 69823350956091) (lf 1117024664621449384) (lf 3391845)) (node (lf 1333091880732508196) (lf 22012280900) (lf 9445818464107210014896) (lf 92369446043676))) (node (node (node (lf 42333143965709) (lf 125359358771296) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607919) (lf 1613973) (lf 3260675)) (node (lf 47832446984199) (lf 101717107974297) (lf 6913040483) (lf 3350935)) (node (lf 29139809902597) (lf 175926223028272) (lf 68726792429645) (lf 3244399)) (node (lf 8560118009301034107016) (lf 6241787981) (lf 2056419) (lf 15033720928))) (node (node (node (lf 11745222791) (lf 16107044971) (lf 11745222791) (lf 11745222791)) (lf 3691421747) (lf 761947) (lf 3375385)) (node (lf 18790686740) (lf 4228341787) (lf 1062977070777794724) (lf 3424585)) (node (lf 125905692565637) (lf 1630403) (lf 9298226494919463764140) (lf 3187075)) (node (lf 1450157) (lf 663631) (lf 17249018041) (lf 125355600674856))))) (node (node (node (node (node (lf 1204357) (lf 11275321384) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 14027448463) (lf 8389615707)) (node (node (lf 1187857) (lf 1925246) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 16846119067) (lf 3522841)) (node (lf 10537361555) (lf 16845889723) (lf 1612345298024710182) (lf 3195211)) (node (lf 8412526040113556504708) (lf 5167947781) (lf 69826572574767) (lf 3441021))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 62128917192721) (lf 141304224653533)) (node (lf 12013756563) (lf 12416622757) (lf 16980353243) (lf 3424553)) (node (lf 8117288054694580748428) (lf 16980025517) (lf 128108608659625) (lf 3211615)) (node (lf 127005875314855) (lf 56630687883271) (lf 13577312605488510795824) (lf 92369177608216))) (node (node (node (lf 11208351879) (lf 1032259) (lf 11208351879) (lf 11208351879)) (lf 62126769446957) (lf 1761491) (lf 141303419248833)) (node (lf 10537312389) (lf 105015777091735) (lf 8523571287) (lf 3506485)) (node (lf 8265006124671490523280) (lf 69823216672815) (lf 1941739) (lf 3359079)) (node (lf 101716168335525) (lf 1679555) (lf 1007715) (lf 123155772080156))) (node (node (node (lf 112710479126669) (lf 16644833376) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 1540278906820018198) (lf 3449251)) (node (lf 14429642899) (lf 136901614297241) (lf 59930162274341) (lf 3506497)) (node (lf 55528894275589) (lf 17248559295) (lf 110016824868412175078228012) (lf 3408241)) (node (lf 1433773) (lf 7315628109) (lf 1728691) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 1071971074416623758) (lf 16980599003)) (node (node (lf 7674566190327676371080) (lf 16913465468) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388627) (lf 53332555816989) (lf 3391773)) (node (lf 14698111123) (lf 12953542813) (lf 131407277777063) (lf 3342667)) (node (lf 30239321546759) (lf 13758931077) (lf 110621361578709332567638062) (lf 3359103))) (node (node (node (lf 11074117765) (lf 131954281152576) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 132505178595473) (lf 1153060609606910172)) (node (lf 15944596496403) (lf 828761849185206420) (lf 16980386013) (lf 3244331)) (node (lf 104464343285902) (lf 1135012671697354924) (lf 136905372803301) (lf 3440993)) (node (lf 127005338427527) (lf 127007486173319) (lf 132507192107217) (lf 123155503644696))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 62126769446929) (lf 14430134419) (lf 1157563658807279808)) (node (lf 1237015) (lf 9076653869361651925158) (lf 6510321745) (lf 3424567)) (node (lf 1351843) (lf 106115691372719) (lf 1941613) (lf 3506535)) (node (lf 128105521160357) (lf 1794255) (lf 811059) (lf 10470015004))) (node (node (node (lf 918828891648401540) (lf 15301697636) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607913) (lf 2040023) (lf 3547567)) (node (lf 14429905047) (lf 136902151184553) (lf 13134568224772871192612) (lf 3227973)) (node (lf 99517413531813) (lf 17248559265) (lf 139104396091597) (lf 3506545)) (node (lf 1925295) (lf 14027432077) (lf 16712130743) (lf 1335422)))) (node (node (node (node (lf 873787397950718084) (lf 123157516910646) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 62128917192783) (lf 2072701)) (node (lf 7674638256168252833928) (lf 169328347856932) (lf 68725987057693) (lf 3227941)) (node (lf 1279038238836817932) (lf 16980074653) (lf 9076870068535266394310) (lf 3359063)) (node (lf 56628540137479) (lf 1630279) (lf 131407143362735) (lf 3473791))) (node (node (node (lf 7231862348606289805445) (lf 14362001475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622121) (lf 132506252353681) (lf 141304224751841)) (node (lf 29138736029701) (lf 1396149973036711974) (lf 14832738461) (lf 3457327)) (node (lf 15100813469) (lf 1135012671294636188) (lf 1080992019110461608) (lf 3539297)) (node (lf 8486322024707295297670) (lf 5436399685) (lf 141303419347121) (lf 138548666662936))) (node (node (node (lf 684626317392527492) (lf 16644751446) (lf 684626317392527492) (lf 684626317392527492)) (lf 97318524493969) (lf 1728661) (lf 3195139)) (node (lf 47830433718279) (lf 9076653868811560468630) (lf 17248821409) (lf 3359035)) (node (lf 1351717) (lf 12819292335) (lf 68727060930637) (lf 3309933)) (node (lf 8560081976655523119240) (lf 1053962173398220994) (lf 2023651) (lf 14362001443))) (node (node (node (lf 96216999387271) (lf 16644882534) (lf 96216999387271) (lf 96216999387271)) (lf 8855301943827497287824) (lf 2039961) (lf 3358995)) (node (lf 153933305790484) (lf 9150449853405433495704) (lf 1062977070778040484) (lf 3227975)) (node (lf 125906229469349) (lf 680003) (lf 130307497500845) (lf 3424627)) (node (lf 7315267629) (lf 15906480269) (lf 17249018103) (lf 11274838056)))) (node (node (node (node (lf 4630683653) (lf 16644489270) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 62128917192781) (lf 1711436586065690716)) (node (lf 10134659219) (lf 169328347742228) (lf 12839492372788972978204) (lf 3309863)) (node (lf 88521223397525) (lf 12953428125) (lf 9076870068535266164902) (lf 3539287)) (node (lf 100617059377319) (lf 6912925767) (lf 62129856946225) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 15301640259) (lf 4765048839) (lf 4765048839)) (lf 35737416605737) (lf 1728595) (lf 141304224555201)) (node (lf 10537312403) (lf 11437260579116744491030) (lf 8523620443) (lf 3375413)) (node (lf 106113677893777) (lf 35738356211759) (lf 893035) (lf 3424613)) (node (lf 1333091880732508196) (lf 22012362822) (lf 8892402629997261095088) (lf 100066027552796))) (node (node (node (lf 9887797121270329483268) (lf 126458870415456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849681) (lf 120960373522580) (lf 3293443)) (node (lf 10256777044238822162438) (lf 136901614297269) (lf 106993846205060452603936802) (lf 3375425)) (node (lf 55528894308389) (lf 21475369022) (lf 68726792429613) (lf 3285391)) (node (lf 385069) (lf 7315529805) (lf 2056403) (lf 15301640227))) (node (node (node (lf 13892706439) (lf 2031723) (lf 13892706439) (lf 13892706439)) (lf 3959857203) (lf 6241869851) (lf 3408153)) (node (lf 1269787) (lf 11585104751532957909018) (lf 1892455) (lf 3457353)) (node (lf 125906229436549) (lf 1728707) (lf 1957999) (lf 3219847)) (node (lf 11879686285) (lf 647239) (lf 16712016057) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3616685db05a9 0xb56340877b0e5d 0x1cf244ac28705a1 0x225e3b3873d8f0a) (w 0x1c5a44cc3f300dd 0x1e44365489b8f22 0x1e0a44fc67d113b 0x228e39688a18f0a)) (q (w 0x7941a3818b056d 0x196c34a86af02d6 0xc32986590caa 0x176c2f28518914b) (w 0x22a62c08632914f 0x1e3a455c27d0571 0x22be3c088ad8f22 0x1864458c8a10ecd))) (q (q (w 0x2d414c48b38b46 0x44a45bc5d1116b 0x209a45cc28f051a 0x20ca45dc6390c6e) (w 0x22f645d88690c8a 0x7c245fc5d50c5d 0x140a1a6c34d06a6 0x1e1434748c189ba)) (q (w 0x219c09e88308d1f 0x23163c286e09187 0x231e44986391069 0x174a464c77f0e0d) (w 0x1b0a3b9c6710ee6 0x231c44846c38ef6 0x1d343b6871a9197 0x233e44e86be919b)))) (q (q (q (w 0x1b9c399c7350e65 0x234e46286c091a3 0x1b7a46ac5f505a1 0x1e443c048d78f22) (w 0x236e44e86de91b3 0x40246ec16f03e1 0x9840f8447f88fe 0x87410c82b691bf)) (q (w 0x87636582b68433 0x1d922f6c5ed10b5 0x238e3a388e18f22 0x1a42472c8db06c1) (w 0x1ca438646918cda 0x239e0f283c30d66 0x1ad2474c0c1002d 0xb3235ac1e50cc6))) (q (q (w 0x13b2475c351034a 0x1e1436048ed8b9e 0x1fac421801691df 0x23c639a86c69087) (w 0x23ce0d385f30a3d 0xd8446bc8d70f1d 0x23de176860091eb 0x23e60a7815103b1)) (q (w 0x1cec47dc7910e8d 0x23fe2b485ba91fb 0x24062ec85e705a5 0x792481c60f0911) (w 0x23843c746b38d66 0x23860d481da8f1f 0x15c62b882650b89 0xb4a482c8d71151))))) (q (q (q (q (w 0x54c3e989078bea 0x236c1af47d382a2 0x19c436582ba9213 0x1b0e36187869217) (w 0x2d424b861d0532 0x243e361861c921b 0x1872474c0cb11d1 0x234c14c4911892e)) (q (w 0x24561a082b69227 0x245e1a08909056d 0xd7c462c8c50f05 0x1b043c286a49233) (w 0x1a9c3bd86e29237 0x17a248fc363123b 0x248e22489218c26 0x249624b890f052d))) (q (q (w 0x1d6a493c2c50261 0x23262c683c31192 0x1bf238cc77b0e31 0x24ae39789298ef6) (w 0x130c3dc492d877e 0x1e543bd86ce925f 0x24c63bc86588d9f 0x15ea499c0030d5e)) (q (w 0x24d627a84f9040e 0x24de0bb862909ed 0x117a49cc32703e1 0x24ee15785e70c56) (w 0x1da449ec77b0d4d 0x2506245845e927f 0x1eb249cc3151271 0x1c224a1c46f0986)))) (q (q (q (w 0x24c61e180031262 0x18724a2c54f0c35 0xaba4a3c4d11146 0xe4c49a48dd91ba) (w 0x252e13e82969293 0xaba4a6c5c709d5 0x250c3dc494f850e 0x42c25584889287)) (q (w 0x254614481f08957 0xada4a9c34106c1 0xcac0f8495584fa 0x57c2764957862e) (w 0x1986331866092b3 0x7c2331c28b0155 0x225415783550406 0xa342f4495b850e))) (q (q (w 0x257e44d878092bb 0x1b4c38ec7350e39 0x258614681f08da7 0x18724b1c34112a9) (w 0x228c26849658c0a 0xd7a4b4c61912cf 0x246430e496b91a2 0x25be469835e92db)) (q (w 0x108426849718532 0x170c10085ba92e7 0x25d62dd857d0403 0x25de11181cb0365) (w 0xd8c4bcc8c50c35 0x6cc171882512f7 0x16ec11a81cb0a9e 0x245a4bec1510b86)))))) (q (q (q (q (q (w 0x202c412897f84fa 0x20540d982ed05de 0x70a4c0c18902a2 0x1fe4412824b123e) (w 0x21544c081a705c6 0x247e302818912fa 0xbac426815f1015 0x92c0ab882509ee)) (q (w 0x19b435581c30382 0x15ec21083bf0e02 0x68c2e187f910aa 0x100c48f81e70446) (w 0x216c42983b3078a 0x13c0c4839706fa 0x144430b85130a2a 0x25f636982ba923f))) (q (q (w 0x1b541df866f0e05 0x9f415d84211303 0xe5c261882301b2 0x261626188129307) (w 0x130c44649839306 0xecc20185c3130f 0x6cc11189831313 0x5441be82e305d6)) (q (w 0x186a4c5c04f0312 0x8d41b1498d8ab2 0x2646261891e931f 0x18844c9c8a10cfd) (w 0x265605a849701fa 0x42416f87cf1026 0x88c0f8854f0366 0x5442e182010b76)))) (q (q (q (w 0x1cd438045bb910e 0xefc4ccc6ab132f 0x266e12584210386 0x88c0d982c9124d) (w 0x266c44685c30b76 0x20d41d9840b0806 0xdf44c58991100e 0x13c0c48151072e)) (q (w 0x16ee48f85110a2a 0x186a493c37d1311 0x19f407d49898b3e 0x1b2c4c8c6711317) (w 0x9f44cfc2bb133b 0x208c40980d91343 0x268e0d382ed0986 0x16ee0c4891f0b76))) (q (q (w 0x3f4343c66f0d0d 0x250c23785ba923f 0xdc418f834c8b77 0x33c07d49a5826a) (w 0x17ac2dd8600934f 0x196400145bb8a22 0x19c410e49a98cb6 0x26ae33f80fc843b)) (q (w 0x15f24d6c4870155 0x26be2de85c307da 0x4aa4d8c4110b85 0x113449049b38212) (w 0x26de06780f6936b 0x5440d6896105a1 0xa3418385e89373 0x6b40a881f11372))))) (q (q (q (q (w 0x1ab633786ac9377 0x7c236ac66f0da9 0x10841df49bd8346 0x19be33786c8937f) (w 0x253a364c93303c9 0x24ac268493385be 0x1abe35781e49257 0x13a24e0c5cf056d)) (q (w 0x1c241e149c38b8e 0x271618681f08e13 0x271e192831303e1 0x23724e4c8c50c41) (w 0x23762a685e1060a 0x1daa4e5c4230f49 0x2736398876b8eda 0x273e210892b137d))) (q (q (w 0x274644986351119 0x7c40d9861112b9 0x170c10082230396 0x42c24441cb82a2) (w 0x1b043c2867e8403 0x275639e86fa93a7 0x26fc38186ad0381 0x1a924ebc7f5105e)) (q (w 0xbbc30049d98e7a 0x239448a49db8c72 0x1db437f48e58682 0xa4a4efc68313bb) (w 0x277c07e40a7814e 0x278e371836093c3 0x13424f2c9e1137d 0x22524f3c0fd05aa)))) (q (q (q (w 0x15d427b49e985be 0x27b60ae88a493d7 0x194e32a86530005 0x1aa232ac15f13d9) (w 0x27b634186a98eda 0x271a4bec97d08cd 0x35407d49ef82a2 0x196c32c800313e3)) (q (w 0x196e08583d68cb3 0x1b8c4f9c77b0d01 0x25da4fbc0f713eb 0xb8c40a497782a2) (w 0x130c41249f9904a 0x20d44fec46f13f7 0x28061be83b293ff 0x280e3fc899b10a9))) (q (q (w 0xe5c20183ab0b86 0x281e2378a00940b 0x14540278189140a 0x266c4034a058a22) (w 0xe5c505c4c31413 0x170c4c38a0d8312 0x281423083b30806 0xdf411181a313fe)) (q (w 0x28162888515009e 0x255c181820b0659 0x114e2f484530c5e 0x13c493c461124d) (w 0xa6a507c5150a22 0x284e07e8a1193a6 0x6241cb8a0b141d 0x28562618834941f))))))) (q (q (q (q (q (q (w 0x57c4eb4a0f941e 0x282c3fa88091052 0x167413a81fb13d6 0xb7c2898189072e) (w 0x13c0a88a050366 0x283c2f585110c02 0x177c229813084eb 0xb244c381cb8396)) (q (w 0x5440d982c50582 0x2026261880688a7 0xf44205840308a5 0x13c230837d0766) (w 0x28140d982df0a26 0x1444300804f02a2 0x9d613a85eb0a2a 0xdf42e184030765))) (q (q (w 0x6244d1827488a7 0x14442f586011286 0x9f448b885a84eb 0x11bc41288151016) (w 0xbb40d382750312 0x20a628885eb0c02 0x2152229c45310a9 0x102c201899b0396)) (q (w 0x20943fc8a0110a6 0xb2416282c108de 0x9d441481b305be 0x6240a88397140a) (w 0x18042898515009e 0x114a0e5c5110bd6 0x90c32a4275924e 0x70406880d5068a)))) (q (q (q (w 0x1aac15d82b70386 0x1c04338866d0d96 0x216c13e89bf0df2 0x21443fc88151016) (w 0x9d44c188370fae 0xb8c4bb839708de 0x18040e589db05d6 0x144402781890bd6)) (q (w 0x20520e5c9430a2a 0x624412880b12fe 0x9d631c846f0986 0x11bc162ca031049) (w 0xe5c2618275034e 0x9d631a86390312 0x2052164c4c310a5 0x9d40e5445388de))) (q (q (w 0x1956237885a84eb 0x11bc42d80d9133d 0x204c0c4882304fa 0x2822336c94304ea) (w 0x231c4e8866d034e 0x185c0c4839704ea 0x68c49c42758396 0x221c504866d82a2)) (q (w 0x6241cb88c713a2 0x130c16248298c2e 0x6241cb8a070756 0x11bc1644927809e) (w 0x9d441489270cda 0x72e0e586390c6a 0xa2c22f802b002d 0x7f415781dd0bce))))) (q (q (q (q (w 0x5a13ac8e902de 0xabc2f481750896 0x12ec13a895111d2 0xf141e783d113de) (w 0xbb446e846f0766 0x144c28885eb0346 0xdf40a8804f11d2 0xb2640487f884eb)) (q (w 0x133413a866d88de 0x174415d48298396 0x72c30a48dd88ce 0x13c1be83b3079e) (w 0x25461c984f8924f 0x16ec4ff8a0d1115 0x15f42df864f058a 0x17a4225801712a2))) (q (q (w 0xbac15082a7124e 0x14440c485eb072e 0x9d40a885130a2a 0x7b40f384cd0396) (w 0xecc20183c50446 0xa8602781ef06fa 0xc6c1b781130259 0x249e2be85bf0c9e)) (q (w 0xabc145801712a2 0xf3c1e288e9099a 0x18041be83b30806 0x5c0bf892692ef) (w 0xf3c1e285e90896 0x18041be83b30806 0x88c15089770546 0x7b40f7822b0452)))) (q (q (q (w 0x144c0e584cd03ce 0x54402785110a2a 0x174423342a18bd6 0x1b2c38b88dc924f) (w 0x72c30a82a091bb 0xdf41d983cf03da 0x208a0f7c04f03de 0x25de40a82a18986)) (q (w 0x3ea0f7c46f03dd 0x268e1b1898393ea 0x24740de49d7904a 0x275c261883506c6) (w 0x5fc2be85bf046a 0x193c22580cf002e 0xc1418085e913d2 0xf4420181f1061a))) (q (q (w 0x80c23783b3078a 0xa1c499860102ae 0x20a40f781b305be 0x17ac1be88e904ea) (w 0x13c0c48151099a 0x250c28985150a22 0xc1419941bd8396 0xd044b641ef8416)) (q (w 0x125c4b442758c0a 0x25a605b80fc9053 0x21624ebc15f0381 0x13c50049db8986) (w 0x280e067812e93df 0x281615b82bb0672 0x2812504c6f9077d 0x27bc20584211302)))))) (q (q (q (q (q (w 0x1f14321813510aa 0x130c4bf890d104a 0x11bc4ed860504fa 0xe5c0c489430396) (w 0x260426188149303 0x194049498188de 0x282e2e5861c940b 0x199436087830532)) (q (w 0x27ba507c72d141b 0x26044114a1788de 0x1a1447882989433 0x3644c888dc91e3) (w 0xe5c50b83ab10b6 0x260450c89430312 0x260618f81f091bb 0x4ba4c8c12d0212))) (q (q (w 0x261c42a4a1786a2 0x5444c887ce9433 0x26443e24a1b86a2 0xd440a88a1b0986) (w 0xecc20583d1035a 0x19fa4c8c04f06fa 0x3dc08dc11b0d1e 0x33c4c880b5092e)) (q (w 0xd440968a1701fe 0x13c1be83b30816 0x26464ef80fa8767 0x125c4954a17937e) (w 0x1f3c50dc9bf0842 0x33c13d82d0943b 0x130c3e28a17121a 0x4d450c8a1d0c0a)))) (q (q (q (w 0xb8c23783510766 0x250c2f583970c86 0x9ac04943b391ba 0x287e50a8824943b) (w 0x276a1d9c46f0766 0xecc4638a2188de 0x130c4e843b38396 0xecc0c483971336)) (q (w 0x216446e81a7100a 0x18524cdc46f0396 0x177c2a689bb03d2 0x119c2df82c49377) (w 0xd8c2e8854f046a 0x1e0c37182990c36 0x199433387170d82 0x19f433f86810ce2))) (q (q (w 0x17f44dd80cf01ee 0x144c0c485eb072e 0x100c1e7860306b2 0xecc4cd846f13de) (w 0x250c0e588dd034e 0xee2162c5110a2a 0x1a0c33586ff099e 0x122c22f8383072e)) (q (w 0x180c30e80fb0bbe 0x19fc07d466b819e 0x33c33587830cca 0x19ac2fe89ba8cd7) (w 0x27bc1e782c5015a 0x23740e585130bd6 0xb16237899b1286 0x57c335c4f910e5))))) (q (q (q (q (w 0x181414b880702ae 0x16fc2a7861b0b96 0x1b7c3c08363046a 0x4cc3d246718d7e) (w 0xd8c19c8249025e 0x55c33546ff86be 0x1b04353829713ae 0x1b8437186650cce)) (q (w 0x172c23380cf0dfe 0x1f3c27a89450b92 0x3f44eb80b510e6 0x1dec3c186810d4e) (w 0x199637086e30f0a 0x24c04a8025002d 0x8d437f813301ca 0x199e1b182490f4a))) (q (q (w 0x153c33389950f9d 0x19941b182350b7e 0x5440c4880710b6 0x199633887910e2e) (w 0x3ea333c0b501f9 0x1e743e281331406 0xa64056845e8cd7 0x924333866a8ce3)) (q (w 0x19fc4a183ab0816 0x153c30d87830f0a 0x193c28882350b7e 0x100c26681cb06b2) (w 0x1fe44cd86050a2a 0xd7c1b183390986 0x72c1ac864f0cca 0x102c1d588dd099a)))) (q (q (q (w 0x144c28a89430806 0xe5c1be804f0a22 0x130c3fc466b9336 0x130c4eb884c8d03) (w 0x186c2a784f50d02 0x1e143bd87830d4e 0x181433586e10dc6 0xe5c0c4864f0cca)) (q (w 0x144c288804f06fa 0x100c0e584cd0a2a 0x250c1ac83ab0816 0x17a2332c99b11ba) (w 0x275a335c44b051e 0x2132340c3bd1332 0x1a04353c8730986 0x19ac00b83930592))) (q (q (w 0x23743328383058a 0xe5c2f581510312 0xeac289804f06fa 0x2fc08380aa858b) (w 0x1996225828f0a27 0xb14340c9851015 0x1a02162c3ab037a 0xeac0de82c50766)) (q (w 0x69c46e8680858b 0x6f61d581bd058a 0x224a162c9db1125 0x16ec16243b38986) (w 0x6f60e583ab037a 0x281a0e5c91f0e6d 0x6f623b804f037a 0x1a8a2ddc8d109a1)))))))) (q (q (q (q (q (q (q (w 0x1b0636586818f22 0x2232365c6350b85 0x25bc14b46ff8c86 0x1e0e2a886188e2f) (w 0x237618583090bd1 0x2124a1c303065d 0x9241b149458456 0xafc369846692df)) (q (w 0x1b4e18c89c4857f 0xcda4cac2030665 0x2192198c33103d2 0x11cc434433788e6) (w 0x233e46782989337 0x236e1b088db0579 0x6f44ddc47310d5 0x288e16f8600938b))) (q (q (w 0x4bc095840b0cb5 0xfc427b465b86fa 0x289e49f81c2944b 0x13aa4fbc9f706c5) (w 0x27b407e4a298b9e 0x140a516c1c31457 0x1b4a517c4670b9a 0xefa518c37104b6)) (q (w 0x1e404a4a33884a 0x28de3bd8794946b 0x17ac29284e10a39 0x28ee07488429473) (w 0x1d3a51ec4490225 0xc3c4c04a3f8e6a 0x186c46c87469303 0x236626e85510a0a)))) (q (q (q (w 0x3d2380ca3f0e01 0xb4a51fc3bf13be 0x1662520c04d009e 0x27541de4a438812) (w 0x16242c588e6948b 0x29262e68506948f 0x140a474c37d11d1 0x1462471c5a511c6)) (q (w 0x1dec3b44a4b89c2 0x18142c088d8949b 0x293e44b85a491b3 0x29461b8834f1301) (w 0x294e528825d1301 0xaba52ac5c70a05 0x1dec39f4a57818a 0x296639a87428e7f))) (q (q (w 0x1d3251bca370e95 0x1a043a3474d8eda 0x1d1e2a8861a8d03 0x1d0252dc3970a41) (w 0xc044ca47418eda 0x293437e4995855e 0x29361e085ab0dfb 0xd3452ec22306e1)) (q (w 0x8ca52fc3190da6 0xd3412d8a6180f2 0x297e18c86d314be 0x119a531c1ad059d) (w 0xe0c2764a499492 0x299e022851c94cb 0xf02534c36d1469 0x17941574a6b884a))))) (q (q (q (q (w 0x1986330800294db 0xb3a537c25d0da5 0xb4a52ec34f14ba 0xd3c3694a718362) (w 0xe7c2844a7386e2 0x29de03c812e94eb 0xaba53cc1ed0665 0x8b41674a7b82fe)) (q (w 0x225411482d294fb 0x1bf41df4a7f850e 0x10942c085a91503 0x2a1626e85049507) (w 0xaba543c5f314c5 0x16042d24a898406 0x1ba637586e89517 0x4ba546c339059d))) (q (q (w 0x2a3e1ab82cd0456 0x141a548c2230599 0x256a549c39f09ba 0x9243d1495b94fe) (w 0x296652c8684952b 0x2a5e09e834d06e1 0x1d2a54cc04b059d 0xc440f8474b8ef6)) (q (w 0x7b419a4a9b8642 0x138428b4a9d83ce 0xd3c5488370953f 0x2a8630286329523) (w 0x29ca551c6e906c1 0x177427d4a6f94de 0x2262552c62f14e7 0x11c4a248998062)))) (q (q (q (w 0xa4e0a98292928b 0x166a2a6c54d0c29 0xdf41da459b8a92 0x138e1c084e2876b) (w 0x6ca1cac37b0729 0x5440db41b382a2 0x6d60a881b4836f 0x15e22ccc5490b31)) (q (w 0x151c2bd45798a8e 0x151e2a3857c8af7 0x6020c2c14f0309 0x53c0c34181829e) (w 0x60e0a78182830f 0x29a2bec5ef13d1 0x17bc51140a78612 0x7be31281ee8613))) (q (q (w 0x159a2a4c5491485 0x14fc2b245678a7e 0x158e29f85628acb 0x6720ccc14b0331) (w 0x52c0cd419d8296 0x11161bb84448337 0xea21c5c3730715 0x5240b443a986ea)) (q (w 0x163e2a0858e82d3 0x137a2c6c5410b19 0x5240b544df8a86 0x5b60a4816c82d7) (w 0x26e230ac0eb11d5 0x4dc32d48eb8be6 0x26e62a08a468cb7 0x22924f4c13914bd)))))) (q (q (q (q (q (w 0x197c00148a58292 0x195e32b80028cbf 0x8a001c65d0005 0x19dc04e40238cd2) (w 0x79635881e4813b 0xbfa110c6b70441 0x1b6417f465d8dae 0x19a638283c285ff)) (q (w 0xf0a33bc7070785 0x1c341e146b18e16 0xf0e38783c28d6f 0x11121f4c71107d1) (w 0x1ce426f44458e2a 0x1b5e3ba85d289bf 0x2722e9c7770ba5 0x1e4432e409d8f22))) (q (q (w 0xbfe3c282fe8cbb 0x1b5a1f4c78507d1 0x1db401146d78f0a 0x8863b682208047) (w 0x1a122e9c77b0ba5 0x1bac34946858e6a 0x19d637586748d27 0x195a334c77d0cd1)) (q (w 0x1dfc33b46578efe 0x1a5e3bc86968cef 0x1bba34ec7790d39 0x1de437b46d98ef2) (w 0xe3af80028dd7 0x1ac20f2c75f03c9 0x1ca434546b18ebe 0x1bbe39486f08d17)))) (q (q (q (w 0x1ada32fc7290cbd 0x1b7434646b78e52 0x1a8636e86a08d1b 0x5a35ec6dd0d79) (w 0xdfc00b43cd879a 0xdee1bd801686ff 0x5a1bec37d002d 0xf1c00b43818702)) (q (w 0xf4e1e98016878f 0x5a36ec849002d 0x20f400b46f19072 0x5e3e180168def) (w 0xf5a00ac01507ad 0x2c1eb47058faa 0x4600883d68017 0x138a1ebc7e50e09))) (q (q (w 0x54c05344e382aa 0xe060aa8380814f 0x137a30ac2e10c29 0x1fbc36e44df829a) (w 0x1bc63ec86f08dbb 0x5a37bc7dd0ded 0x23ac16640178f76 0x57c47682968e0b)) (q (w 0xa0413f86c88e0f 0xa7c14c815d0e17 0x23bc39e87068e1b 0x4400a88428e0f) (w 0xa5a387c8810016 0x1e1c337873f1452 0x57c2a8861b0f1a 0x1c562f9851c8e23))))) (q (q (q (q (w 0x9941964729834e 0x15a431785c50c22 0x82c2bc47358a62 0x1ce614582ae8af3) (w 0x14fc0fb83e511cd 0xfa23afc4eb09da 0x12641c2805d083a 0x5d415743e98aba)) (q (w 0x15e62bc862e8edb 0x109c0e2893f0b55 0x1d042754775849a 0xa5c2e387778d8a) (w 0x1de62a8815f0e22 0x96c3bdc34f06e1 0xe0c22f477d9536 0x1c442e587788eff))) (q (q (w 0x1dac21085aa8e23 0x92c2a883630dca 0x13ac2e386188ef3 0x1e4639e88a10f0b) (w 0xf023e1c4210781 0x64c36447d59256 0x96c0f847e5831a 0x3444d4426784ce)) (q (w 0x105c20f83c29073 0x26e04d8100882f 0x3f241ec5530b45 0x64454248498166) (w 0x3ec15a81c291d7 0x24c606889309257 0xadc0b082830d91 0x18c42d446c98382)))) (q (q (q (w 0x290e12583629447 0x52e0a58149037d 0x12ae307844d0955 0x2aa523c6870ee1) (w 0xa2c227c44f01ce 0x24aa05ec0bd020e 0x288a495c6ad0d0e 0xc33d4a238ee2)) (q (w 0x19ee01d80df81be 0x159e35b87570acd 0xae252fc0d50cc1 0x1ad4330828301a2) (w 0x5840ad818f0316 0xae2553c1c50386 0x2aae0688aa9850a 0x3bc556c35105a1))) (q (q (w 0x207c2fa828705b2 0x2ac61a88822955f 0x19e2559c5d10571 0x2ec06a8ab58006) (w 0x3ec0e28aab003a 0x1a1c36a892b01fa 0xfcc0384ab78d5a 0x2bc059867a9573)) (q (w 0x1a1c07e80fb0386 0x2bc07b467b8d5a 0x1ab45534abb81a2 0x2bc32f4abd8daa) (w 0x13742c08502957f 0x71427385aa9583 0x21c4561c4210782 0x1b9449e89290ed6))))))) (q (q (q (q (q (q (w 0xc7441883630dc6 0x2b1e2e582b6958b 0x1b72564c18f0575 0x2b2e443800b0022) (w 0x2b3603a80650119 0x1f7a567c2d905a1 0x5260a4814d09d6 0x25020a6c0d51071)) (q (w 0x2cc52f47df815a 0x20e607e8abb01f6 0x2b14125831d1061 0x21142a884e894bf) (w 0x20fe1b98379107e 0x14fc2a2861b1105 0x2aee3028746908b 0x1872562c5450c31))) (q (q (w 0x18144484ad18c12 0x25cc39688a10c32 0x297c44788710aa2 0x2b5618d87cc95a7) (w 0x20c45698ad7892e 0x2b6652f888f0496 0x2b6e07380ed1085 0x293251dc0f11475)) (q (w 0x32422f83830842 0x122c24b87cd088e 0x223c2a88ad915a6 0x293652f887110ae) (w 0x297e10982150c65 0x3ec569c03b0381 0x159256cc6ad0d0e 0x7dc29f86690ea6)))) (q (q (q (w 0x8445638a5e8acb 0x7c27847538426 0x1c4e3348712958f 0x3ea530c35714c1) (w 0x7c07e4add8d0e 0xdd41b983bc95bf 0x2b8e2a184ea95c3 0x2b9610982110579)) (q (w 0x2ea562c53f1589 0xf42834ab5956a 0x8541088a8495cf 0xffc200850295d3) (w 0x3ec04c866095d7 0x2b9a576c16101fa 0x13742744ae78076 0x2b1e0b08ac695df))) (q (q (w 0x2bc61f183e709e1 0x2bce2fa80ef05ad 0x150c56f893115b9 0x15940a484eb09e2) (w 0x5263438ad915e2 0x2b9a278c3e709d1 0x111c22f456589ba 0x13aa56cc3831263)) (q (w 0x14fc5714adf89b6 0x2bc62af861a95c7 0x186a57ac33d06bd 0xa1c5674af79386) (w 0x2be620983be959f 0xdea55ac0991569 0x108c1e04afb806a 0x157c4a68af095fb))))) (q (q (q (q (w 0x2c0600e81c095ff 0x712581c1f70c41 0xec55a4b0582c2 0x52c0e180fb01fa) (w 0x2c1e2fa8ace8297 0x3f4584c9ed0389 0x2c360568ad89617 0x2c3e22380c908bd)) (q (w 0x52a57dc14f15f5 0x18343194b11960a 0x1ec21780929627 0x16441d5840e962b) (w 0x158a58bc07b085e 0x3ea3abc6b70eae 0x12fc1e14b1985aa 0x1aca58dc0990cc2))) (q (q (w 0x146258ec237047e 0x1bc258fc593035a 0x214c00a800b0022 0x27cc49e8b109643) (w 0x2bd2591c3630dc6 0x239c3818b258dd2 0x133c26283c1164f 0x8fc448848d0926)) (q (w 0xe0c4e3820f1646 0x122c24b87cd161e 0x21fc3f487eb052a 0x215c43888411102) (w 0x1b6c1a44b239062 0x1ba457a88e68693 0x13443ea8737070a 0x2bd236dc4bf098a)))) (q (q (q (w 0x1b6a594cad1118a 0x8dc11f88e70832 0x2ca4420887f0fd2 0x70a36dc4bf098a) (w 0x52a595c361123a 0xe2434386ad0cf6 0x52e26887d50e6e 0xd8c37088a112c9)) (q (w 0x21c459188910db6 0xcfc59546db9062 0x3440804b238316 0x1b8c32e89f301f6) (w 0xcec141835f0dbe 0x2c7455e41018c12 0xf0434687030202 0x131426786b70786))) (q (q (w 0x123424984970682 0x58456380228203 0x13444d483db07c2 0x1cfc3998aab13e2) (w 0x1e243c586d50d0e 0x157430c878d0f0e 0x8dc11f86af11ce 0x2a9c2ae83c28047)) (q (w 0x2274450893d0c32 0xd8436f86e10dc6 0x181426284bf0046 0xd7a011cb290682) (w 0x2c9c1df43e18dd2 0x11ac3e68397092a 0x21fc3f484470652 0x20c411b823f1082)))))) (q (q (q (q (q (w 0x2b1e37483628cbb 0xefc1cb844708d5 0x133c32e8ac70e06 0x197625f84c51062) (w 0x141a496c92d09a1 0x2cc33084dd0326 0x129c38783ab10ee 0x2641c18931096a)) (q (w 0x3ec07e83bd015a 0x1b8c47d89f31252 0xca43e6835f0dbe 0x10641e188e7067a) (w 0x111c2358397125a 0x21c4420887f0fd2 0x2c6a593c23f046e 0x3ec07e81c30076))) (q (q (w 0xd8c37189f3127a 0x106438183bd0712 0x11ac0a58ac7072e 0x3bc32e8447164e) (w 0xa5444884c5097e 0x20c4420887f0fd2 0x17d443886db111e 0x7020a5c857103e)) (q (w 0xca43e6465d8312 0x27cc371835e9637 0xf0c594c839164f 0x21fc3f48b1b092a) (w 0xd0444788311082 0x2cb625f84c51062 0x1a1c3848aab0cb1 0x1cdc1c483850daa)))) (q (q (q (w 0x2c6a32cc4d10faa 0x21fc1e187e91652 0x2cb432c84191082 0x21fc3f484c5097e) (w 0xd04438888f1082 0x1b6c0a588911062 0x1b6e4fa80fc8297 0x1a0c58dc9dd0781)) (q (w 0x7dc0fa87849653 0x1ad43c2c8a10e7a 0x1cb41a283470786 0x1f542688659070a) (w 0x22b43a98252965b 0x1bec37c86d50f0a 0xe241de47538e06 0x22745728252965f))) (q (q (w 0x3ec33f867d0f0a 0x13b44ec81c08f0b 0xea44ecc4dd0322 0x5841c48b31877a) (w 0x1e1406880d51352 0xf0c37586bd0ea6 0x2cb421184190e12 0x196449587368ea7)) (q (w 0xd1c35a478589a2 0x1864553855f068a 0x1a0c450889d0d52 0x24ae302867f0cfa) (w 0xf0c495883915a9 0x2b5c3a987850832 0x1fa426284bf155e 0x293442b884110fe))))) (q (q (q (q (w 0x2244438814b06b2 0x1bac4f883a88ea7 0x1c2434388fb11d6 0xe1439b872b0c62) (w 0x24b43ea84d10cb2 0xf0a32cc4bf098a 0xc744474785870a 0x7020a5c14b0ea6)) (q (w 0x267415e47538322 0x24ae307870e9073 0x10bc25d8133011d 0x259225dc3cf00f6) (w 0x227c55549199232 0x2936237814a913f 0xd82553c5930a3d 0x27b40e04aaf8db6))) (q (q (w 0x2b5e1c183bc95ab 0xe52596c01115f5 0x1b543a84b338016 0x25b624b896c966b) (w 0x1ada4bcc97906bd 0x8a59bc4c5097e 0x2bb40e040238202 0x40634386ad13e2)) (q (w 0x1c22576c2371645 0x534591c4c5097e 0xd0441c8389070a 0x1ab411f86c89673) (w 0x12543818ab70daa 0x2bb420c86590782 0xd0441c80d501a2 0x1c0c59846c99672)))) (q (q (q (w 0x1bac0a6810102c2 0x12fc3648b230786 0xd0441c80d5098a 0x227c07d41019672) (w 0xe14591814d1352 0x2c72364c3410712 0x1be455e88ad1626 0x16341d483bd0e06)) (q (w 0x2c8c1e187610dd6 0x12fc2628341166e 0x1cf40dd81488b1b 0x125438186fb156e) (w 0x163420c86590782 0x64457684c5097e 0x526080818f0d92 0x2b2a10ec21d0d45))) (q (q (w 0x3ea2c6c887002a 0x27b407d46eb95aa 0x2b0a4f6c1c3113f 0x1b9449e89290ed6) (w 0x8bc3694ab78dc6 0x27a609c89e91462 0x9a6134825d03e1 0x5a1d4c6f50751)) (q (w 0xae200bc0c90196 0x172c37ac6df113a 0x181c30c4a3186be 0x27264e48362957b) (w 0x5a561c8c506c5 0x8b40d940178182 0x278a565c51d0a2e 0x152c27149e393e6))))))))) (q (q (q (q (q (q (q (q (w 0x152e0c88b2a89c7 0x2416302890506c1 0x24a576c6870ea1 0x2cee12f8b3180f2) (w 0x269a531c35714c5 0x1e342be8b3d8d0e 0x125c4b689650672 0x62456a4b3f8c0a)) (q (w 0x33c0ab82cf01f6 0x271c4ad893306ae 0x2b5659f87c50192 0x52c2f7828705be) (w 0x216c41287d910a6 0x63c3644b3f949a 0x2cfc40a80231672 0x213442888370fae))) (q (q (w 0x8e526882510b6 0x214441b87d70291 0xc2440a884d0b3a 0xa5401188590c6a) (w 0x2934412885b0296 0x1f644298ad48047 0xa1c2f7885b104a 0x52c526881505be)) (q (w 0xb3c354865c8293 0x24e407d83570d06 0x256c49980cf02ae 0x1b2616f82870bde) (w 0x1bc40758a7f1271 0x216436480c10196 0x20542f782df0292 0x29343ec88530296)))) (q (q (q (w 0x5240c881008293 0xa540118529109e 0x214441b87d70296 0x2934412885b109a) (w 0x1ab433d8b108047 0xd841a08a230d0e 0x2154210824b156e 0x1f5c14a885b0046)) (q (w 0x2934412884d106e 0x3ec4c9861c8047 0x1d40464101819e 0x125c18d87c48293) (w 0xd44080857c8cf7 0x1f1424b885b0c0a 0x29340a580230636 0x108c4f4879c8203))) (q (q (w 0x1f64429885b0cb2 0x190c42888370fae 0x40440a82eb0cf6 0x52c5268023109a) (w 0x52e18e88588203 0x4060118a4d0202 0x108418d88290f89 0x215442d86050aa2)) (q (w 0x2934011884d0202 0x8e52680230296 0x4061c2855d09d1 0x140a0a5c3f10729) (w 0x65415b46598b1e 0x65c15d467b867e 0x1abc32f814d0d93 0x1d6c2c748298d66))))) (q (q (q (q (w 0x254012809290a7 0x293612283629327 0x1c24e2c9c50a31 0x960498095004a) (w 0x62455bc0cf0599 0x160430288b295ab 0x2ce631d862e9623 0x1dea59fc5690c5d)) (q (w 0x2d061888a9b04d2 0x2a0a538c5f314e1 0x10c5334a83873e 0x2d0631e8b4094cf) (w 0x140a5a1c0790251 0x13425a2c5830736 0x18824e6c5a9139a 0x2a240c2496792ce))) (q (q (w 0x112422f4b47855e 0x15b40bd84f69693 0x2d362f586009697 0x2d3e2f585290c01) (w 0x6f628b81bd0a31 0x18025a8c4e109ed 0x138427a4b538a5e 0x2d5e2a78b558a4a)) (q (w 0x28e253ec22f14f9 0x2a642be4b598362 0x2d4a54cc2870bde 0x12c0da4b5b8c6a) (w 0xc3c13389a48097 0x149427081bc861f 0x14943004b5d8bd6 0x2d407a4b5f8bd6)))) (q (q (q (w 0x15a445f8b5a96c3 0x2d96466850696c7 0x28ba3c7c78f0b45 0x18ca517c89b11f6) (w 0x5143be4a37946e 0x2d9e26e84ea8efb 0x155c4b988a30c41 0x2c0c1b148a38926)) (q (w 0x2da606c84669607 0x20ea5b5c4e10bd1 0x26243194b6d88e6 0x1b843c9878106ba) (w 0xddc13e86d70ee6 0xdde1a0860506f2 0x13625b7c231025d 0x17a5b8c63b086e))) (q (q (w 0x91c1b1405f8ce6 0x2dce041812e8ce7 0x2dd61bc837312b1 0x117a5bbc2070301) (w 0x11bc41b4b798726 0x11cc41d88470986 0x1a940e24b7b9082 0x2dfe2c985be96fb)) (q (w 0x2e06362874109d9 0xd825c1c6f506bd 0x50c26c4b858492 0x2e26076846a970f) (w 0x168a5c5c56909ed 0x20fa44bc4e9112e 0xdcc1ba83b913aa 0x20fe15384f686e7)))))) (q (q (q (q (q (w 0x4ba4eac27d0531 0x11aa039c33900e6 0x121c08943ad875a 0x12c426c4b8d8c22) (w 0x2e46067812a971f 0x18ba5c9c20d0af5 0xd0415c4b958bbe 0x3645ccc27d172f)) (q (w 0x93c21285a89737 0x2e7e105857a973b 0x16a25d0c9290dc5 0x19c04b4ba38496) (w 0xbac3004ba5886a 0x2ea62ca85bc974f 0x13d25d5c1b90a71 0x178c5bbc4f916ee))) (q (q (w 0x2ebe0d381d8975b 0xb5a5d8c41109b1 0x18d43004bb38bea 0x2ede0d382d2976b) (w 0x6725dcc5291769 0x8140c04bbb8d3a 0x2efe0338126977b 0x237a113c2270b31)) (q (w 0x9642de48df84aa 0x76a5e0c9570b26 0xb3a5e1c1a304b2 0x17c45004bc58be6) (w 0xf0a5e3c5190a36 0x25725e4c3e708fa 0xd1c473495d8be6 0xd40c04bcb868a)))) (q (q (q (w 0x13d45e7c203179b 0x17745e9c4f717a3 0x2f5631a85690c5e 0x140c283821b0331) (w 0x2f66270872897af 0xa1c16f80c9055d 0x112c060866297b7 0x1c2e38582988cc7)) (q (w 0x75a488c6051221 0x2f7602a817104c6 0x2f625efc57709f5 0x2b240b54bd98a4e) (w 0x1abc32f869701ba 0x130c3f64be18d66 0x2f8e59380f68fdb 0x1f6c23787ed0fad))) (q (q (w 0xd4416747d788e6 0x1fb61248aae8fb7 0x1fa23b6c0cb0ed9 0x17cc53147d78fae) (w 0x5d401381d88fd3 0x2abe1ab82cc94c7 0x299422f4be5833e 0x292e0d68a4a94cb)) (q (w 0xaba5f3c54f09d5 0x5ec4f54be98bce 0x24fe49f85a897d7 0xd04367c6cf0c65) (w 0x2fbe21085a897db 0x13425f8c49709a1 0x68c5534bf38846 0x146c2018bc6954f))))) (q (q (q (q (w 0x2fd62048a00978f 0x2fe63948bf78a32 0x117a5fdc45916a9 0x17cc5254bfd8bbe) (w 0x1714202859a9497 0xe0c2774bff8b7a 0x15bc21885c489df 0xde61bc84de9803)) (q (w 0x2a6226fc3f71725 0x17ac0de4a9985be 0x2e4e2f58b6a837b 0x2f0a5b1c63516c5) (w 0x14fc5e44bc38a56 0x2a9e2958aa69793 0x159a537c2d914dd 0x18fc3be45678a7e))) (q (q (w 0x2bfe0fa8afe8efb 0x2f0225dc3c50975 0x79c13c4bc18a56 0x175c28f427784ee) (w 0x14bc5ea42798a36 0x147e26e89588a37 0x25663eb80b3157d 0x6fa55fc0151659)) (q (w 0x644574821f043a 0x26432f41bf91d6 0x13b415d801f15ce 0x23bc39e889d0536) (w 0x2dec13e86a50d46 0x1f5c0c8815f09ba 0x6fc0c886b30382 0x23ac2a0815f04fa)))) (q (q (q (w 0x59c14d41bf8fae 0x23ae0c981c0843b 0x2ba62f782e50c01 0x209a596c5351769) (w 0x15fc4d84bd5942a 0x110c06984669363 0x14d45744c03873e 0x2e065c0829a980b)) (q (w 0x1412603c53303a9 0x85410989c19382 0x10842a889669813 0x30361cf85029817) (w 0x36407c4c0f89ba 0x25cc3c8872c9823 0x1c9c2654c138aa2 0xe7c2334c158cee))) (q (q (w 0x2a4c59a82ba982f 0x36c14282ba9833 0x30760fa816c9837 0x1f1260fc4c310ad) (w 0x307c4484c218986 0x25364a68746983f 0x1362611c47710cd 0x16a2259c4310966)) (q (w 0xd72612c2110436 0xd0413e86f58dea 0xf942aa88e6984f 0x30a63eb84ed09d6) (w 0x1f5c26384c911cd 0x10cc216800a9857 0x30be2f1845e985b 0x1c324dcc7d71371))))))) (q (q (q (q (q (q (w 0x1f5c3f2470d8fae 0x1d7e3eb875e8fcb 0xa329c7d70ca5 0x1f5c32b40038fae) (w 0x19863eb86608caf 0x197a4d4c7d71351 0x1f5c359465f8fae 0x1ad63eb86b48d67)) (q (w 0x792357c7d70d5d 0x1f5c06f41e58fae 0x239e3eb88e681bf 0x2ad258ec7d71639) (w 0x1f5c0a64ab58fae 0x20a63eb8828829b 0x1c2a5e5c7d71795 0x1f5c5f0470b8fae))) (q (q (w 0x2f8623787f88faf 0x30c63da847110ad 0x30ce23784770f59 0x18d46024c359862) (w 0x197c34f819a986f 0x1c9635887249873 0xb4a61dc65f0d65 0x149c28c4c3d914e)) (q (w 0x1fe261fc4e1034e 0x1e62620c84d02be 0x197c34c4c4387c2 0x17ac43d4c4582d6) (w 0x2c00886f6988f 0xf0a431c863002a 0xcec58e4c498cc2 0x2552625c35f06c6)))) (q (q (q (w 0x6542c583470d9e 0x31360af829a8d9f 0x313e0ed802903a9 0x26f2628c5e10c5d) (w 0x314e13c89bd82a2 0x28f2522ca4509d1 0x1c8424e40a98152 0x746224a3d8cd2)) (q (w 0x168a622c2970532 0x7b41964c5587fa 0x7941a44c5783ce 0x130425e870883cb) (w 0xb440cf89608693 0x258617285ef059a 0x30e06182dd14f5 0x117a5dbc5f3176d))) (q (q (w 0x24f43ca4c598196 0x296e0c48a5a98b7 0xae262ec4c310c5 0x30fa62fc27d01b2) (w 0x1145004c618be6 0x31960af81c498c7 0x319e28c804f0a2d 0x25525c4c3b11711)) (q (w 0x18144544c698322 0x31b62378b2098d7 0x3032637c55911cd 0xf2c62e4c718b9e) (w 0x252a62ec3d507a2 0x31ce0af86a511de 0x12e167804b05a1 0xf2c1e883d518d9))))) (q (q (q (q (w 0xf461cf83b88797 0x9f40e2891b052d 0x15442d243d582be 0xaec2e88b6898db) (w 0x13dc5e684f498eb 0x31de1c984fa979b 0x295e14382dd14ad 0x22a2559cab316d1)) (q (w 0xcfc4734c798686 0x31f600e816898f7 0x31fe13f82810fc9 0x29261d380dd1491) (w 0x5a60b486970d5d 0xf2c443847318b9 0x2fbc55187708797 0xf2e1e588808d2f))) (q (q (w 0x239a440c339156d 0x242462f48878b0a 0x2a8e12388e69213 0xa6415c80991889) (w 0x1d1c0cb827d18d2 0x1b543028963131a 0x1e4c45087990cde 0x305a04cc34118d6)) (q (w 0x197c34f47939136 0x55c14f496397ae 0x31164508746956f 0x239a62ec6050e92) (w 0x19f2640c5550aa6 0x1b6c1b14c83945e 0x321e0af8296990b 0x7122a5c3410a95)))) (q (q (q (w 0x322e1b18c89923a 0x70a0e5c1cb12e5 0xd040c88c6b18b6 0x1ba45114c5b8496) (w 0x32362108363120a 0x1aba647c0490769 0xcc0c04c91829a 0x32560588c489927)) (q (w 0xada64bc27f052d 0x7c55a4c998506 0x30ee57f8c3a9937 0x2c723f2c7e50a0d) (w 0x8fc0e24c9d8cbe 0x1c4c2144c9f82b6 0xa3c07285128853 0xf8c26845138896))) (q (q (w 0x1342389c4190782 0x13c620c838509e2 0xb3a650c33d1625 0x63c4d44ca38312) (w 0x35c3304ca58d5e 0x182430d4ca781a6 0x1aba655c8e71953 0x7dc2d14cad8b0e)) (q (w 0xcf43594caf8b52 0x29544544cb18686 0x295619e8c2a9153 0x32ce16681890a11) (w 0x188265ac5c70a09 0x3744d44cb787be 0x29260cb8a489973 0x87e10b821f0a09)))))) (q (q (q (q (q (w 0x16a265dc0d701f1 0x119a65ec40107fa 0x32fe6538661074e 0x7040e282110339) (w 0x330e01f81c09983 0x21f20efc1df0339 0x30740e14cc58b46 0x58c14f4c1d8382)) (q (w 0x332614186b2998f 0x14725ddcbbb0d5d 0x5440f84ccb8362 0xb44169834b069e) (w 0x150c3b94ccd8796 0x1a6c66045438a8a 0x9f40ac88a4999f 0x1d402848a582be))) (q (q (w 0x70c10d85a680a3 0x1adc1bc45a78472 0x90c11c86ae99a3 0x15a455b8aa499a7) (w 0x330c5698466956f 0x2ef60178bbc95a7 0xef2661c159053d 0x7e40e24cd58742)) (q (w 0x33662ee84f499af 0x2aa266dc52309e9 0x15d40c04aa981b6 0x336e2708cda99bb) (w 0xd320f8c3cb03e1 0xf2c4a4434d8796 0x1c161e587049293 0x26924adc3cb12b5)))) (q (q (q (w 0xf2c4d749a58796 0x255e1e58956935f 0x24d24e3c3cb138d 0xf2c36949358796) (w 0x26061e589808da7 0x25d232dc3cb0cb5 0xf2c52849758796 0x29be1e58a6e94a3)) (q (w 0x2a6a54bc3cb152d 0xf2c49c4a9b8796 0x2e1e5800a9273 0x42133c3cb04cd) (w 0xf2c00a40118796 0x2cce1e58b32802b 0x9a24f4c3cb13d1 0xf2c5a042698796))) (q (q (w 0x294e1e58a529683 0x1df2187c3cb061d 0xf2c46f477d8796 0x2f061e58bc091bf) (w 0x2afa616c3cb1859 0xf2c4b04abf8796 0x314e1e58c5292c3 0x1dca1e5c3cb1379)) (q (w 0xacc3b949bd8506 0x26f630489bc99bf 0x29ba670ca5d0095 0x3ac1664a6f8c8e) (w 0x339612585aa99c7 0x3052673c33f0d65 0x4f43e34ce99796 0x15b427b4ceb826a))))) (q (q (q (q (w 0x168a676c53102e6 0x237c3bd4cef87ca 0x2f5a3bdc3111536 0x18401b4cf195ce) (w 0x33d62e5829699e7 0xe842334cf78c3a 0x54c0a782ae99f3 0x33f606e8cf899f7)) (q (w 0x7c267fc0790119 0x7c2680c25904ca 0xa5a681c35706aa 0xd2c0f84d0582c6) (w 0x341e2c285a88697 0x66a684c287176d 0x306c5548d0b842e 0xc4446f8a969a1b))) (q (q (w 0xd3c1a54d0f8642 0x29162a78a448697 0x344607280eb0ded 0x30fa689c5870c65) (w 0x30fe2f98bd90a92 0xa5a68ac5af04f1 0x10ac26c41f983f2 0x191c5294d178c76)) (q (w 0x340c4d981f09a33 0x32ce19c8cb29367 0x169268dca5f06b9 0xd5c4ab4d1d8b0e) (w 0x2dba68fc5e505ae 0x1ca428c854906ae 0x54c5db87e296df 0x14c42b48cd88fc7)))) (q (q (q (w 0xf741dc4cd9967e 0x348612a89808773 0x348e07580e51085 0x233660b88cd1525) (w 0x14b45fbcbf70a39 0x13f426f80369a4b 0x14d412c8c4e806f 0x34a663181da9a4f)) (q (w 0x152420481f104ca 0x14b44538729045e 0xb4c14685e5059a 0x14b45a64d2b8bde) (w 0x34b60b989ea969b 0x1c3a697c5930a31 0x2da2698c42d0866 0x10c4214b6596ca))) (q (q (w 0x2b360298acc9a67 0x13da69ac63b167d 0x1e0a69bc5690a62 0xfc42bd49c39386) (w 0x26a41a44d3989ee 0x2b361318acc9a77 0x34f62c281950a09 0x61a637c55718dd)) (q (w 0x157c6154187800a 0x350610d86329a7f 0x1c3a6a1cc251871 0x9e443b4d458216) (w 0x278e4f180fa9a8f 0x2ca407d4d49849e 0x352e4ee83be9653 0x1b543a68c710571)))))))) (q (q (q (q (q (q (q (w 0x1c6e60b871f0e36 0x347238fc3431a35 0x15fc13c4c71847a 0x34760d38d2a9a37) (w 0x31226a6c39f1581 0x69c6924d4f8742 0x354e68189609aa3 0x234626888d106c5)) (q (w 0x2a126aac9d301ed 0x29041be4a37946e 0x31ee19d8c7a9aaf 0x28226acc4650a0d) (w 0x28262c0839f145e 0x2d5e2d1838316ad 0x1c3a6adc42709a1 0x93c6424d5d8856))) (q (q (w 0x35861ab82d69abf 0xd7a6a8c5ef1aa1 0x14cc5744d638db6 0x38607082d29acb) (w 0x340a6b3c10b024d 0x14cc3004d6982e2 0xd2634e83489ad7 0x35b60a7815103a9)) (q (w 0x3122692c5eb1a49 0x346a1d2c3a7074a 0x1bf42d14d1b872e 0x35be3b585aa8dfb) (w 0x18fc6b8c4c310cd 0x35ce30b88311196 0x14826a2cd450255 0xcec6734d759402)))) (q (q (q (w 0x34d42ee8d3699cf 0xa3469781f09aef 0x17cc68182d70bca 0x10ac2188abe9af3) (w 0x35dc39a8cd90c1e 0x130c44847359a6a 0x34761728d1c9aef 0x2a0a6bdcaa712ad)) (q (w 0x34dc3f34d7d849e 0x574452414f829e 0x217c5af885c8fcf 0x63c1d0897c914b) (w 0x2fd65fa8aca9a6f 0x1f226bfc76b17dd 0xc3e3f087a1061e 0x36061cb81891471))) (q (q (w 0x33040e2869d19a5 0xdc418882669b07 0x3e26c2c3510272 0x1f40f84b099612) (w 0x13d466e84f89b0f 0x23e446f81da99bb 0x23e6067813091bf 0x16326c4c2491911)) (q (w 0x97c51a458d8b22 0x35e40758a00946b 0x4dc0d68d1704f2 0x17cc61e4d8b92ae) (w 0x8b411185bc987b 0x15a42eb8bd29b1b 0x140c04bd38a5e 0x2f340fd84f69b1f))))) (q (q (q (q (w 0x346e0c48d1a9b23 0x1f96140827f0fc9 0x17743088b1f03e1 0xcac2c98d8a9b27) (w 0x340c0974d8b92ae 0x2d462918b509b2b 0x1dde2a78777052d 0x1c12527ca4f16cd)) (q (w 0x17745e64d979a06 0x9fc4734d998c5e 0x18bc1f685789b37 0x35860d68d609b3b) (w 0x264a6cfc20313d5 0x120c0814da1985a 0x120e1c18cdc8207 0xa5a443c583110d))) (q (q (w 0x17cc6b04cdd82b2 0x34de06e8d369ac3 0x20c03e82311ae9 0x2ae60188ab89aeb) (w 0x3422061c2870185 0x18ec6004d0985b6 0x53e0aa814e9803 0x346258fc5f3163d)) (q (w 0x33ec4e34d198286 0x1dee170877a9b47 0x31ba67dccfb12b5 0x14fc6404c6f8a7e) (w 0xdd61ba83a49903 0x35d21d2c541110d 0x65460448878456 0x60008d0c9813)))) (q (q (q (w 0x347a686c15f0ea5 0x2b8c6144d1f8bae 0x2b360998acc9853 0x347a687c63f1a1d) (w 0x17ac5dc4d1f82aa 0x35d65208b589773 0x34326d2c4030a2d 0x17cc5b74da78d52)) (q (w 0x178416b4b6f834e 0x32c41b04da98baa 0x340c53b89b29b57 0x1a14373836294ef) (w 0x200c6d6c0fd0496 0x36c659a85069b5f 0xa6a6d9c90b0cf9 0x173c4be4db582ba))) (q (q (w 0x13625b2c0d916ca 0x10b426c4db7826e 0x91c11e86b49b73 0x36f62cb8a009b77) (w 0x36fe2eb85e505a1 0x2f462708bd116a1 0x2f026e0c1110911 0x18ec2ce814f0ad2)) (q (w 0x370e07586dc829f 0x164c5e18c6318a5 0x8bc61f4bc383da 0x371668182d698a7) (w 0x19fc6e3c8ef053d 0x372e0af8dc981fa 0x130c40388731026 0x373e23988909b9b)))))) (q (q (q (q (q (w 0x9fc5dd4dd190d6 0x1aa414d89d715a6 0x8dc11f88ef1136 0x2c2c33f867d0d06) (w 0x2174430815f01fa 0x57c6e34dd38ff6 0x200c438867f1b8f 0x374c6eac47301fa)) (q (w 0x11cc4064dd389fe 0x374e6e988111baf 0x2034509c15f1425 0x20426ecc7fb10ba) (w 0x17446ec84731baa 0x18ec4334dd39ba6 0x37366e68dd29bab 0x1eba6e9cdcb10e1))) (q (q (w 0x37762398ddb925e 0x37366e68ddf8f6a 0x34c6f0cd550535 0x59c3854de38502) (w 0xd7a385ccc7053e 0xcdc4444de59962 0x37a6239885c9bcf 0x11cc3fd4deb90e2)) (q (w 0x146a6f7c8031bdb 0x28b25fdc56917f6 0x261c12589e51b02 0xe5c56b4d8197f6) (w 0x277451c84f91be3 0x2c2c341818902ae 0x149427080fd145a 0x36045fd8de70496)))) (q (q (q (w 0x15a45e84d819b9a 0x179c3f44df38a46 0xe4c063845f12ae 0x37d63f58d971a46) (w 0x36046f98daf1111 0x20246f74d819b9a 0xa826c0cddf1b02 0x130c4394daf85c6)) (q (w 0x377e4c28dcb1b9b 0x11cc40b82e3104d 0x185c45e85eb0c02 0x37de23988269bdf) (w 0x226c3548ad31b05 0x174413f867d0d06 0x21840af8dd901fa 0x205a569c47310ba))) (q (q (w 0x2b4c19b4dd988e6 0x377c6f785291bae 0x1fea569cd8109fe 0x37e62398ddf9012) (w 0x37ee2928a151bdd 0x37ec31c8daf0c01 0x37e456985251bde 0x2b4e6ee85eb1b02)) (q (w 0x13346d7c46108f5 0x374a6fccad31bdf 0x37ce40188111be6 0x2a926fdcdc710e1) (w 0x16ac1c181570a9e 0x9342128a6b1616 0x2e3405485e89bfb 0x4bc09680e50586))))) (q (q (q (q (w 0xc8c1888a9b00f2 0x1df42f988c306a2 0x1e8c3f5883110ce 0x1a0c3b589dd1bfa) (w 0x18fc33f8dfb09c2 0x3f443384af1062 0x200c4088df31112 0x2b4c3da881f1bf2)) (q (w 0x1e454d40a99b02 0xb4a569c12f0587 0x7c20a9c15302a2 0x54c6cb4b8d835a) (w 0x1ec09741538be6 0x15cc1c684fa9b03 0x37ce2968ae89b2f 0x13fc17287e31a55))) (q (q (w 0x13439447e3834e 0x7926a8c52d1aa2 0x8940f84df9847a 0x5545e28301044b) (w 0x7546a881fd0bca 0x69c29682e50fc6 0x118414f81571aee 0x26dc3f14dfb8152)) (q (w 0x1b1c342847b08c2 0x37ee05484611bf6 0x1f746888bdd1a05 0xb3c19c8d490f3e) (w 0x34ac6a880cf0bca 0x14b461b82e51bce 0x37ec43387dd104e 0x2a40d385f308c2)))) (q (q (q (w 0x34ae4c2880c97bb 0xa8440b4bdd97ba 0x37ca5eecbdd1bf7 0x10ac4954dfd8c6e) (w 0x9942b8862f1802 0x1fac0d38d790416 0x1a1407e45719bfa 0x15e26ffc6c71257)) (q (w 0x13642ee84e10866 0x357c3d1813b16de 0x12bc2b888891c03 0x15c66fe80cf1062) (w 0x172c1b188d71a25 0x1c2c14c823d0686 0x210443f8e039bfe 0x149c43888891122))) (q (q (w 0x204406b85710a56 0x33e22b8cdfd1062 0x23bc44d870b116e 0x19fc33e834310e2) (w 0x3dc5f187350f9a 0x210443f84611b16 0x204441884af0fd6 0x1cd66fe88910ae2)) (q (w 0x37f444484af1c01 0x69c2f98bf899f3 0x2f8c6388a5497f3 0x1a0c477876b198e) (w 0x210443f80f70cfe 0x15e4438854f07b2 0x2fe42ee84e10c5e 0x1cd44448cf901d6))))))) (q (q (q (q (q (q (w 0x20c440884611122 0x1cd62b88dfd095e 0x320452ac41b0b45 0x13243188c2b0ed6) (w 0xd0c19e8247098e 0x3dc5f189f70d06 0x21c4638c84110fe 0x14ac2938889198f)) (q (w 0x20c42b887351122 0x347c5fc45719bfa 0x1a0a39ac1a7000a 0x2b3453b4cf99ade) (w 0x1fac33287351086 0x17945b747358276 0x17cc5f1833905ae 0x357c3d1813b034e))) (q (q (w 0x2b366fe863b1112 0xd0c2e587991a25 0x21c43858299123e 0x35c62b8c3f1bfe) (w 0x21fc2308acd0e6a 0x357c3d188911082 0x20c4408863b1112 0x1384663470b9bfa)) (q (w 0x1c2c06780eb17f2 0x2224448883108c2 0x1a0a385cdfd0c76 0x3f421287359a96) (w 0x31c406b8e02923f 0xc60188bfc959b 0x2244420887f1599 0x18ec444852710e2)))) (q (q (q (w 0x20443858dfd1062 0x207a2b8c5711bfa 0x2a45ee857108e6 0x1c2e31c8df28ae3) (w 0x1c2c3f58d0f1b5e 0x18e45a6470b85c2 0x1c2c40f8acd85de 0x32c22b8c0a90ae2)) (q (w 0x5e44a8470b848e 0xdf43944bdd89c2 0x5c45d743818702 0x3941c082c71a06) (w 0x314c63042c781d6 0xfc4090845e97c7 0x1ca4118865b0252 0x17942f388a718a2))) (q (q (w 0xcac4ab8d031ac2 0x48625781a7026e 0x196e1af870b06c5 0x131c1e1855314a9) (w 0x1c2e1c488ec8aa7 0x196a476c3eb0729 0x9fc14c4a558cbe 0x1ed46fe8dda98a7)) (q (w 0x2a605485710f56 0x4ba2b8c4731061 0x130c41347ab8092 0xe841f183ba98e3) (w 0x1a7420c819b09a2 0x12f426086af11ce 0xa7c0fa83628337 0x66e5bd819a998f))))) (q (q (q (q (w 0x3042687c2ef1699 0x2a468fc27d11e2 0x20442398d2a8153 0x35dc43340a98152) (w 0xb5616a89729a97 0x28041de80050905 0x28e428c83970812 0x17ac42e84e10a4a)) (q (w 0x357e05487b48907 0x35be23984c30f5d 0x36626afc0a91abe 0x357c3dc4d779b3e) (w 0x30b41ca40a98152 0x30b61f58403087a 0x18bc2bc83ed1b6d 0x68c4ab87be8af3))) (q (q (w 0x9e26afc151034e 0x16e42d781d718c6 0x16e629584d91a2e 0x2ccc0078d011801) (w 0x147422f85911402 0x177c308860f0a32 0x14ac25785d50bba 0x2ccc20285209b17)) (q (w 0xcac1f58c2d0796 0x61c5004c2d89b2 0x136468a8d170b72 0x30b422f41878a56) (w 0xc5c2ee85df0c1e 0x4dc25784d91b3a 0x1efc62b8c3e862f 0x2f7469181208b73)))) (q (q (q (w 0x48640f87eb0a4e 0x2f645fc804d16dd 0xc5a5b7c52709c2 0x2b425785790baa) (w 0x2d427287cd062f 0x2d418b87c88af3 0xc5c09085b8862f 0x48605480b50af2)) (q (w 0x18bc1958137030d 0x53c23084af1b16 0x2b40908d5f0f9a 0x48643380a9016a) (w 0x1fa20a7c0b50f99 0x13644ab8d9d0bc2 0x12bc40f87eb026e 0x255c0f38df4830f))) (q (q (w 0x53c0c3881f0fd6 0x4ec5b8414f895e 0x31442da88a6830f 0x6b42c987e909b2) (w 0x207c3f58957026e 0x2a405a814f0f9a 0xdea0a7c4af05f2 0xe341eb8011002a)) (q (w 0xdfc22f43178726 0x440058b33002a 0x6b44ab457987ae 0x4840a788668b6b) (w 0x5442da41219bde 0x2dc06b8a54829f 0xe146a745b58162 0xe022dcc3c1077e)))))) (q (q (q (q (q (w 0x1341664a5581ca 0x348c0858da09667 0x1e412b8a77025a 0xd5c0f381370fd6) (w 0x1a1c2da80fa96e3 0x10942dc87030dd2 0x21c44ab8b710f46 0x131c264813716de)) (q (w 0x21fc05880b708c2 0x1f343f588891082 0x2a440f8831016a 0x14725b7c1210ca2) (w 0x179445380eb1b7a 0x17cc0d687e9151e 0x2fe61c9837a96e3 0x179c14780eb08be))) (q (q (w 0x30b64ab87e9151e 0x30b429e8b7112ad 0x12bc0568461026e 0x207c05a87cd0fd6) (w 0x4843288b6f05f2 0x37bc0908dd50152 0x33ac5d885b88243 0x333a328c4c70992)) (q (w 0xc8c3e64b6f8cae 0x2a4616c0b516e3 0x1bb41c541218242 0x315e06b80fa987f) (w 0x802090c1211021 0x333e25c860f0892 0x345606c899d1731 0x35746db4d4f9062)))) (q (q (q (w 0x4846a788109abb 0x57c0ac87d68243 0x2d45b881208faf 0x1f1a090c8110152) (w 0xac1634b718986 0x34942f28c2f178a 0xb940d38d1101d6 0x118440b87dd0fc6)) (q (w 0xb1e261852d08e6 0xb1a6a7c4c3102d 0xb1e09080a9015a 0x281a5b8c4b916e1) (w 0x30bc2018395000a 0x34bc2b785690d96 0x2dc416346cb84b2 0x48405480b508e6))) (q (q (w 0x2dc644f81c4858f 0x21946afc24b1345 0x57c2414d8b88e6 0x1fec0e181c50312) (w 0x1b8c494893d0907 0x48405484610b6a 0x1fec12588611076 0x219441387fb1b16)) (q (w 0x16d6163812108e6 0x18bc1cb83831489 0x364c13c84db185e 0x79c2c98b1f148b) (w 0x12e44ab8deb029e 0xbcc3e387dd17f6 0x2ee431a852908e6 0x4842f580ad0b6a))))) (q (q (q (q (w 0x130c16380a9016a 0x11cc19187c6858f 0x48416380b50986 0x345441342c78152) (w 0x277424145b5959a 0x2e6412586d10d52 0xc8c41344838ff6 0x1f1c06c84610906)) (q (w 0x48416385b5016a 0x48423988650152 0x68c36544838986 0x14a42f58bc11af6) (w 0x18d425c89570b26 0x16d419182f28b6b 0x2ee43e387dd0b6b 0x2b424184c308e6))) (q (q (w 0xac405480b50242 0xcf458e42c7858e 0x2032241c36306be 0xb1c09084730986) (w 0x2dec13e87d68243 0x1b2e0908890858f 0x30bc01a802b175d 0x3946a880eb0dba)) (q (w 0x1f5e29682e50fc6 0x2b1c3818465137d 0x20d2406c24b1abe 0x2ebe403880d0646) (w 0x11cc43584610fae 0x2b405a87cf0972 0x34bc52288729783 0x53c5fd81e70b26)))) (q (q (q (w 0x2744446852912ae 0x185c23087d71782 0x2d43e784b90bd6 0x2a405686cb0fde) (w 0x19cc0cd47d78242 0x317c15d833b067e 0x22744ee86e70e6e 0x19f434186850d0e)) (q (w 0x36444284ff01f6 0x21ac0dc888d04fa 0x2ebc2398acd106a 0x1b2c239886b111a) (w 0x208c05480b50f9e 0x2ee20cdc1210fae 0x1f3c3eb819b0b6a 0x1b2c05a81210fde))) (q (q (w 0x204c054c0a9015a 0x2e5422f41218242 0x16a42ad8cac8337 0x1c24669841b0b56) (w 0x16d609087b48ab7 0x19ce1a3818b12a9 0x4843dc8d6f0b69 0x16d623a88668243)) (q (w 0x2b22365c075011d 0x2b43bf40dd81ba 0x1c123ebcdc70e0e 0x15a45a84a458696) (w 0x1ee417888349593 0x6fe47d81be972b 0x9f40c88db301ed 0x274c4ea4baf81b2)))))))))) (q (q (q (q (q (w 0x23c407b4bc181ee 0x3645fdc0b511e3 0x148c5e84cad84fa 0x17642f382ce97a3) (w 0x2ebe05a8bae9adf 0x299621f85cd14c9 0x117a6b5c2ef1ad5 0x2c008837f019a)) (q (w 0x15cc18b83d7002a 0x117c05182929af7 0x153c56f40a38bd2 0x1b142de81bd0e82) (w 0x2a6c1b482970b26 0x343256fc5291772 0x2ebe5d787c918e6 0x31ce05a8d551899))) (q (q (w 0x2b7a3e5c86d0f96 0x37340af8c730f76 0x24bc06c8baf0f96 0x1eee191827d1012) (w 0xe7c39ac73501f9 0x1e6c3ff87cb8846 0x2d41718d851772 0x1f443de87f30f4e)) (q (w 0x1ef605a8dc88f37 0x130c3e747d182be 0x1e6e3cd87d10fe7 0xb8c6c287cb0f41) (w 0x1f843e48819016a 0x1e6e3dd892f0f36 0x2ee43d0c4c310f5 0x1eec3cd82a105c6)))) (q (q (q (w 0x1014005479b8646 0xda40c085c50b7a 0x12d422c84fd0642 0x14bc5e98b5b094e) (w 0x1e6a3ddc51b0ad2 0x31423cdc7bb08ee 0x1dde16b827b0eee 0x1eee549868113ad)) (q (w 0x1ee413e80d91831 0x116427a47cb9046 0x1ffe2b48b630fc3 0xc5a40cc991077d) (w 0x21b659f8cd90c1e 0x116418b860f167d 0x15a45ae8b550b22 0xaec2e68db095bf))) (q (q (w 0x11dc3dc497d92fa 0x2f4e22c84fc975f 0x25f65b285d112f9 0x1ffe5ad85d70ffd) (w 0x177c2e78be71671 0x1cf425787d7190e 0x26c41df47d782be 0x324c22f49b1981e)) (q (w 0x23bc3eb4b5b89f6 0xa0c0dd875e8faf 0x1324263835b0b9e 0x1cf444e86e70572) (w 0x20e433f867d0d0a 0xd0406c884101f6 0x5841c484ec86b7 0x34045d481f082c3))))) (q (q (q (q (w 0x15a42ee86111a5a 0x16bc26c44ed8a62 0x25f606c897c8b5f 0xe7c4be4b658322) (w 0x27c0664ba98322 0x233e4678c5e9833 0x314619187d10f8d 0x324e3fd84770f5e)) (q (w 0xae2508ca111821 0x177441f4cd99796 0x15a459f8b630a36 0xe7c42f483f8a5e) (w 0xf5e1eb837e9a1b 0x2aca6c5c5d1182d 0x9e444e889b072e 0x20e407d81890cfa))) (q (q (w 0x97454d4ab381b2 0x79c12f80249b33 0x368624a84d09b3b 0x8dc1b04db18832) (w 0x36f635b8c4a9b67 0x1f3c26084bd1b62 0x12e43e74dd5910a 0x37be0678d609bd7)) (q (w 0x926d9c3431b65 0x117a012c0930412 0x7c2552caa5055a 0x91c6734df584be) (w 0x36826fec36306be 0x1c9424f4da1883e 0x367603c8d9c893f 0x1d8a5bfc25f16fd)))) (q (q (q (w 0x8fc1b14e01994e 0x13f4270853a9c07 0xe0c2a7815709f6 0x9341e085ab038a) (w 0x381e32986ec9c0b 0x13ea704c01106fd 0x1adc6fe417d82fa 0x36e06d8cb89c17)) (q (w 0x21d62a08c0f10e9 0x32e629f85411989 0x2a4c33b821b10a5 0x382a33bc875181e) (w 0x3645b048539b42 0x2dc058866090eb 0x1734231850296c3 0x383606086dc998b))) (q (q (w 0x13d26e1c0e51b85 0x10e4707c3ed07d6 0x38461cf83bc8873 0x136256bc39f15ad) (w 0x3ac16b4e138276 0x197c06d86c89c2b 0x36e19d8ce70d5e 0x258a364c01f0779)) (q (w 0x14224b1c39f1806 0x385e47d8a2f056a 0x1c9c32b83870779 0x150420084cb182a) (w 0x2da45bd8a2f0882 0xe7c47d80d91492 0x200c89b1806 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,99515802632220),(17,8412530502476195242009),(18,62871669684264296399380622),(24,1130524462682316933),(27,5111761501465224958596606862622853),(37,609136019573626447386241253544),(40,7305658333200229924999),(47,14315015698960621871108),(57,87970997067791),(76,314474553079777614694311190581),(77,1270064574820999191),(78,124824616366432827151122451),(81,5071211535724672334564730135298228),(83,100067639189659),(84,76473081297118850762317849),(94,118209647976595),(97,1031424932129742981),(109,28317776302992558027903688022702974432708674076676),(110,11437373169107428777991),(111,25994340335139282386731012),(112,74355727132375418844422291),(128,1603350193599430733),(129,155035032059931),(141,1265562074772357140),(144,1139537711398584407),(164,6493974569610130817159),(165,130307430326404),(166,14647012062339038109700),(167,1139537711600033949),(169,1040432681274671254),(176,1603336999258103813),(180,262460819671553603842240454660),(181,10773348923201055662084),(182,10773348927599370608644),(190,8707894651363544899717),(192,810742502202318980),(193,1026919682631073957),(194,1026915284316102788),(195,1139543211977179281),(204,10846928735012546469894),(205,9445872506202152796308),(206,10847144912193109417990),(217,819750800968704134),(218,1035923583082487942),(219,1035927981531652230),(222,9187550532977523703905),(223,1022569606016082725675769102377),(229,508960090381033492),(239,10847144912193042309126),(242,38085074311363111413989420),(247,138004615659676),(248,102266259734690),(252,1387168612171005997),(256,1126020867820241053),(268,1396146124410445839),(270,11363649242107861958661),(271,1612345298024652847),(272,128452426897000134244352014),(274,860289795288826018),(275,131957436039345),(307,869296994543485073),(308,1085473625552068770),(314,572025878327337015),(315,1080969475564830864),(316,1071984270166769830),(329,837769598330101906),(336,100062068400182),(351,215426352397781691466688806934),(353,1139516819469639823),(354,138552827412577),(355,421967749017621098016838501415330152333316),(356,117659019255848),(358,855785096552431766),(362,154488967798876),(383,15385134030717125541914),(388,1153058409375260853),(391,77379665039929768600109072),(395,125908712800453),(408,138551351476380),(411,136905304703072),(420,10884056438381289766978),(421,869299743725289634),(422,106115691282594),(429,5030352049004179723231170255986713),(441,1135032458006888515),(442,262474421489161483201370275844),(443,38388006967726499579748405),(444,222108194734179),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,574474000446768720772995268740),(453,1459221259950268420),(458,125358017388676),(466,279808000370424893023302664236),(468,14462706768234515324934),(470,9076766473647597731975),(473,138546787393623),(474,126457663250566),(476,1477231810236170308),(481,15053020595190753755202),(483,923326993851793540),(485,1040433780048076967),(486,932334193106534532),(488,1477237308465479748),(489,986377388634980484),(490,454893802491346985),(491,65894242622850078675615876),(496,29058670654),(500,15385147562957692182545),(512,1022637609015975936777825738777),(523,123314603042287727034376258),(532,2271892347914856037619194541916176),(540,72544109497576526230200526),(546,1801489334743490578),(551,968371786755506323),(553,136901412175926),(575,1270066224088440850),(577,14906410433264178700329),(591,307041169708493860410606764060),(597,139102919516317),(601,9445818456958303469725),(605,623994625845600194305648066696),(623,138554573168781),(625,15436906723),(630,633901773933556344464017268898),(631,13134969048988199436324),(632,13135667103081949831245),(649,12282208403),(653,76473745654667421699965096),(655,13134545706772720951337),(673,227056332455986),(675,1135037413527748780),(676,131957435981998),(677,4685936901221664555049),(678,138555311210682),(681,67798092026235779524462009069112770626),(685,65804250032558405567460275649184743465),(689,13429734148748914294828),(690,1612345298225651719),(691,307042076661112988414421516332),(696,15101067328),(700,8412706209390170570900),(701,1135039063399170220),(702,1121500773102297238),(710,8892407130847169839230),(711,13503584177088541343790),(716,131957436039342),(717,131407076245678),(723,111232096386003657017385001),(727,77380144862470413355810976),(730,16644251744),(732,54500498012690629842802972247218864132),(733,176478126571600),(745,1896082519909613618),(758,136905774579798),(778,106115154387079),(808,245462125502133122305932331099557684605519708937142276),(809,1751936540138848260),(810,16711139414),(811,1769950938648330244),(812,7424248318089935559899494610419758),(813,14906410433264648798273),(814,162738928427044),(815,1823994134176776196),(816,1842008532686258180),(817,99516138307731),(818,100615851262099),(819,153935184896025),(820,14352044320389790793794),(821,1126035161940942995),(822,136900472741928),(823,3547445),(824,11364185256784979992626),(825,11437553313092724973609),(826,3547409),(827,487322567291523635773375323645597236953154),(829,11437445232199360462895),(832,2941225),(834,3514649),(835,3547417),(837,3318043),(838,3350811),(839,3416349),(840,3514653),(841,3547421),(843,4169459609948045951024),(846,3252519),(848,3350823),(851,125358687682657),(852,3481897),(854,3547433),(855,1783483730447679532),(856,14794766178158820032578),(857,1819512527466643500),(858,1842030525603495980),(859,14942340130748496445506),(862,3350833),(864,2548009),(865,3121461),(868,180324604747781),(869,7674566190327542120583),(871,4686022490505305563183),(873,106115020210338),(874,3547447),(875,1878068121400131634),(876,3252549),(877,21542150164),(878,80273342496894),(884,3547457),(885,184668477859242006),(887,3318085),(888,963850593599782998),(890,2398355982999064281110),(891,1008886589873487968),(894,1481746407194722384),(895,1157562006384918640),(896,2941257),(898,8523251547150365327510),(899,1878056574514536489),(900,14610298737421724516418),(901,1603336996103946245),(902,6247244621162274576897001472032774),(903,136354073264332),(904,563012082606710825),(905,193536058990669),(906,8560329705973257527462),(907,292768064196722724),(908,3449175),(909,33249260460539738191224854),(910,3514711),(911,14094753694022032171055),(914,12876304794493026664514),(916,8560329705973257527465),(921,3514721),(922,43985162936340),(924,828761848245551251),(926,3416421),(927,3449189),(928,3481957),(931,1711436586065731685),(933,3449191),(934,3481959),(937,1333122118241820708),(939,2271899778577775274351287710793772),(943,59152694578462176571797440854736879652),(949,3481969),(950,828761849185247365),(953,1860053722890649650),(954,4169450602747180384273),(955,2854839792045467222813092742973548415100035108),(956,4612194980717128065065),(957,77380587377132908953485472),(958,76472859994754360032903313),(959,120960373129285),(961,14020088513050473963612),(962,123314344765348847867699266),(967,1724940787072729168),(968,15385147566807594008612),(969,1860043276791988246),(973,42540427931314016271544195641386917941),(976,126450683093079),(981,896320790190014599),(989,3800484190578844966950),(990,29139474292761),(993,180327491051588),(997,450656118130067208839522328614),(1000,454892702174257177),(1001,968375085894385718),(1002,53332488618052),(1003,126039851832817600529080361),(1005,9076667380160534036646),(1007,115461875015701),(1008,1062977070778040541),(1009,9187518997881305768086),(1010,487301963791058876397327453678848872620036),(1011,421971238626495623837783361260723659489286),(1012,1040432681274720431),(1014,2398355975300804935697),(1017,85768417239068),(1023,9335174030110970650808),(1028,92365487005736),(1030,4169401057655331823641),(1036,43985162936342),(1044,3456759802610970293228846808983953707041439748),(1052,279253416017076246),(1054,13577312605488041033805),(1055,77380587629366377950445736),(1057,136349240836228),(1058,25503432811),(1060,153933574250501),(1065,479170744036687511012086748975743252226077),(1073,1008926177124515936),(1078,77380587593330983257620649),(1082,10330568524685056909337),(1088,828762947890700311),(1091,9076838540038198648975),(1098,9076653869361651949718),(1099,34156213174253781957345348),(1100,108313439240333),(1101,3383639),(1102,3383607),(1103,19931537430),(1104,3416445),(1105,68727060832333),(1106,77380439942792452984569952),(1107,1071984270166614182),(1108,945894393560868001294238400574),(1109,1396149973036736534),(1110,3383679),(1111,3137917),(1112,3121521),(1113,37783433377478385121067088),(1114,1387137825643929625),(1115,1387154318519672857),(1116,981885336094474395),(1117,1157564209166024768),(1118,1157562001754161216),(1119,1153060609405583580),(1120,1612349146651205702),(1121,136350247157824),(1122,3121473),(1123,1157562001888608320),(1124,2271904730338006202848682145497134),(1125,141295700901952),(1126,3800484190580791099414),(1127,26296424220610444453421076),(1128,436899746759057456),(1129,2629941),(1130,7932955736791659724950),(1131,3137857),(1132,4686036006804967432230),(1133,2398355982998929981462),(1134,1108009767241474203),(1135,70124818818631641123307656),(1136,70126220762169645747732615),(1137,34156213174254881468891184),(1138,4685765758937930792998),(1139,262470492037476332793191841836),(1140,896315842521899142),(1141,1333122117302255623),(1142,125358352932996),(1143,3416373),(1144,238718269719232532),(1145,8781695141206178586793),(1146,210560839303216),(1147,9445854497302006636713),(1148,104463940567063),(1149,3383655),(1150,2941285),(1151,77380587593335931865440464),(1152,950360688727212182),(1153,1139531666702352538),(1154,38388006967746290789105712),(1155,7932928714643804045462),(1156,3210026236889792946201),(1157,1860016886029533206),(1158,37783433305389451108917273),(1159,169882936098908),(1160,1711437685778554909),(1161,176475173437460),(1162,11437553318590417354790),(1163,571992890495352870),(1164,572025878327337022),(1165,2531625),(1166,2629929),(1167,508945242477723665),(1168,9076816018191502762162),(1169,1108009767845454002),(1170,37783433305389451108974621),(1171,1540278906014556182),(1172,3449161),(1173,28789907476),(1174,53332488618054),(1175,83569393983512),(1176,120960709066900),(1177,1121496924677243028),(1178,76171182117838041390874820),(1179,77682819007702244307411113),(1180,139100369043618),(1181,77682818845547915690410132),(1182,3449129),(1183,1337631219118637104),(1184,115461875466333),(1185,1135012671294636187),(1186,113260906021007),(1187,563017030140919888),(1188,76171182117838041390874757),(1189,169328482099236),(1190,114861087508182335874703396),(1191,828762948898160788),(1192,1044961022799282309),(1193,1441221704109449264),(1194,1396149973036736550),(1195,139099899183261),(1196,14942159953224739758086),(1197,74355727132377067843403924),(1198,9224412492627606724791),(1199,3121495),(1200,75262642858011976906588310),(1201,487341176016934536553512853846852173348868),(1202,208915733127260),(1203,563009333559525456),(1204,153935184863237),(1205,23689961534),(1206,4612235510912603635741),(1207,175926222856209),(1208,292768064196722708),(1209,193521630584924),(1210,633901471333153050184327495884),(1211,117659958779958),(1212,563017030878896190),(1213,563017030878896176),(1214,3800421130838347137049),(1215,571992890495377446),(1216,106114550349981),(1217,21542150166),(1218,98962556772404),(1219,131948912320599),(1220,14020088513050474045489),(1221,27649056790),(1222,1711436586065731629),(1223,21476286529),(1224,22079021078),(1225,7674638256168252850309),(1226,623979815286658158755778363540),(1227,3514697),(1228,2695465),(1229,138555176222816),(1230,20871061526),(1231,247725469846413334),(1232,247727119113854998),(1233,35737349333014),(1234,9445602261634255175837),(1235,18791718937),(1236,1787965337157812228),(1237,27917492244),(1238,75868175800576053846638739),(1239,633901471333153050184327233708),(1240,59489606075623129515172843169371578438),(1241,55314776489015142755049622),(1242,9076816018191838306482),(1243,153941761531924),(1244,314470321470415540720478142508),(1245,16711139424),(1246,15237573608719084118071),(1247,180327491051590),(1248,108210298332287599078989862),(1249,940942028867029695485570678852),(1250,616568497283720817802066059390),(1251,99517480583325),(1252,563009333223759920),(1253,79173293711441),(1254,4169459609949858037808),(1255,62128917282886),(1256,1157562001888608368),(1257,2531609),(1258,169328482099220),(1259,1333121018595975206),(1260,3800484180133618720804),(1261,1135024762365378657),(1262,3481929),(1263,2695449),(1264,22079021076),(1265,292768063860973590),(1266,508960088904638484),(1267,436899746758729748),(1268,9445602261634590720145),(1269,9335097462319832473764),(1270,216195324652494870),(1271,117661570228391),(1272,153935319080967),(1273,3449113),(1274,2629913),(1275,292760365736050708),(1276,9187442420738211446838),(1277,963875881897173056),(1278,1121501868855140416),(1279,136902083354688),(1280,117661570228358),(1281,104464343220247),(1282,62870636653085369849487502),(1283,136903023714438),(1284,4685981958110806933526),(1285,208915598639155),(1286,1878069770264682516),(1287,1589839394112970772),(1288,26296165957184563057991700),(1289,3726481021160122425364),(1290,105559626539072),(1291,508960088904638486),(1292,131955757547617),(1293,563012082338414621),(1294,72845455256526777146785932),(1295,117660629868608),(1296,1135044003818864737),(1297,15938558898965504843824),(1298,8560320698774472663204),(1299,202863116886054),(1300,1603340847750209572),(1301,19931537428),(1302,216195324652494868),(1303,15237506057473788264470),(1304,553978492455673878),(1305,180327490830353),(1306,8892267488468502978696),(1307,38387896273771052065603622),(1308,1121523316177813670),(1309,1117010917370028164),(1310,262472305979671133941301526556),(1311,360326454774513684),(1312,9076694401758298259591),(1313,175929444278313),(1314,69822587354720235020370070),(1315,3023129),(1317,8781695141208258961583),(1318,175926222888977),(1319,34156213174254881670037540),(1320,633883637574137181230851162269),(1321,633898145016018457555637633181),(1322,574474000446768720773330813060),(1323,100617461989529),(1324,2924825),(1325,9076870067985173766183),(1326,633899656173292975843179880608),(1327,1720444884831576111),(1328,8781474434586324025489),(1329,70124486754712069675851909),(1330,13135072653769861390372),(1331,9076843046387410083975),(1332,77681158625065533736886408),(1333,180327490813969),(1334,1022418282630906004),(1335,72846082535909922618753184),(1336,8523224525002509566087),(1337,1130533264211607716),(1338,1612349146651090982),(1339,55314702657001751930126481),(1340,1135012670959091868),(1341,8449437547608159715461),(1342,9076874545743393079471),(1343,9076626847213997645974),(1344,24763826246),(1345,4685981958110806671377),(1346,1612349146651205670),(1347,8523251547150365376687),(1348,828761849185280148),(1349,13577375657532561612848),(1350,9076626847213796245567),(1351,828762948495474838),(1352,77378373727311667563593878),(1353,1612345298226176038),(1354,1116971876787560489),(1355,77379554359465331444252834),(1356,1121500773102297223),(1357,139101174349986),(1358,138550546129052),(1359,9076870068535266418886),(1360,1720444885033402430),(1361,18777495598732707710884520403124232238),(1362,633901773380099974109601497269),(1363,9076883578782177681577),(1364,1396163717401862163),(1365,1396149973036507155),(1366,9076667380160534036630),(1367,828762948495523990),(1368,106115690905654),(1369,71939646596699983966560281),(1370,19949194611138482535448580),(1371,6247616059698279057990599152410644),(1372,108313439338637),(1373,1711437685778686053),(1374,1711436585126035547),(1375,981897982156251301),(1376,13208440776058035019846),(1377,25569009712),(1378,208915598762076),(1379,29058670640),(1380,1139543212379906212),(1381,609136625549358428175966994566),(1382,1139547610426122409),(1383,9076667383459068944534),(1384,208915598639163),(1385,76471679389610747567980689),(1386,855785096551391255),(1387,180333128245335),(1388,120960708673605),(1389,136353871487108),(1390,29058342934),(1391,77380587629366378084737121),(1392,2687043),(1393,195720251220004),(1394,1396146124343336982),(1395,1612345298024325127),(1396,1153058409375260841),(1397,196819494387791),(1398,2941209),(1399,1603340847884836932),(1400,1711436586065633325),(1401,968378385771675814),(1402,175930383802427),(1403,14021128846213328445508),(1404,180326417162310),(1405,108312969494662),(1406,180326417072145),(1407,14021128846212858257453),(1408,1333088032240345093),(1409,14020966716625669070893),(1410,1333121018260430853),(1411,7932969250889076744342),(1412,1771072098453726347284),(1413,216195324518277140),(1414,120960708026389),(1415,990910128676315293),(1416,38388006967749042118557776),(1417,1720444884026376251),(1418,8892262985418631422092),(1419,1085494518219399313),(1420,23689633814),(1421,28521922628),(1422,14905446628855839596585),(1423,8892375605650314944687),(1424,981902380337037398),(1425,14610393321811267387458),(1426,238052790771771),(1427,18858123326),(1428,43985028718614),(1429,292768063861104678),(1430,9335174032860353331369),(1431,180326685523973),(1432,7674638264415596716172),(1433,7342659926432953974919),(1434,2941239),(1435,14942434715138039316546),(1436,9335178533710866424028),(1437,8892267488468502978700),(1438,29059375129),(1439,9445872513900143747292),(1440,76473450290564718738555040),(1441,7010550965915685666961),(1442,1612350795918622799),(1443,68915560935102388437680260),(1444,120960977502356),(1445,8892375604550803300525),(1446,1153058409308160169),(1447,1153058409979633848),(1448,1085497268072390820),(1449,9445854497302611009720),(1450,1121526065091354820),(1451,911199133069738041490151178309),(1452,9187519006128649724039),(1453,4787215711312213245700121644335272),(1454,1121527164602982497),(1455,1153058409308528824),(1456,15089733919008555704326),(1457,9335174030110769250488),(1458,3800421130838347161625),(1459,1603340847884836900),(1460,12617964804669589348377),(1461,9224480049372071608498),(1462,16710893635),(1463,6003845802398177119733184955727876),(1464,216195324518277142),(1465,932349588215693462),(1466,1603336997177827369),(1467,70126147164355531113824388),(1468,1031445275040972933),(1469,67),(1470,228701640138788),(1471,72846488539946319787450513),(1472,30528992813381748808515604),(1473,292768064330940438),(1474,1441187619047546897),(1475,9445746396615688069277),(1476,1108012516356276359),(1477,9335137996365948010660),(1478,8523233532201361793186),(1479,1153045213624926365),(1480,104464343318551),(1481,9224493560170953719986),(1482,1121498020497063960),(1483,11437553318590417354774),(1484,11437553318590417379350),(1485,93696436884977388666396697),(1486,1657386792661819409),(1487,138554573168844),(1488,2695489),(1489,13577312605486631624745),(1490,72845344589573134576918664),(1491,9445854497302006735029),(1492,463918594066292761),(1493,1117020816129425449),(1494,70126147096801536703266948),(1495,16711139352),(1496,1153045214430232657),(1497,7932955736241568268438),(1498,9335174032860353724600),(1499,8523224525002509721750),(1500,1139547611097522360),(1501,262474118076966323544475885574),(1502,98967322140813),(1503,66498483964537087903039633),(1504,247727118241415188),(1505,4888635188481643205669913334481065),(1506,8523251547150365376678),(1507,71939646596776409890603142),(1508,1837528577592639554),(1509,2576128490155799620174094440783916),(1510,71335183677961894102401192),(1511,108313976307877),(1512,8892393620049025728680),(1513,1062977070777999524),(1514,123158187925568),(1515,886453927976544622506294968326),(1516,1040457421293019305),(1517,1121496924677243037),(1518,1044962122512277637),(1519,8449626711987856973988),(1520,136900472651816),(1521,8855477612801408032937),(1522,828762948495548566),(1523,1603411766250586148),(1524,950360688592978068),(1525,9335097462319832539309),(1526,11474446838077608960055),(1527,1657386792662081584),(1528,1585335794821365789),(1529,193520556802065),(1530,4990064567963310287404147288637574),(1531,74357498236005668575559814),(1532,1031432627436011654),(1533,238718269987692566),(1534,138003474841748),(1535,77380144848956866029813934),(1536,9335137996365679403184),(1537,1540287703248216083),(1538,1153058409979240617),(1539,75264081708555524902273188),(1540,13209264929289064030255),(1541,563012082607071324),(1542,1612349146651181143),(1543,1612349146651205719),(1544,1261055728110739476),(1545,4612194980717128286244),(1546,38085074459999492914118722),(1547,1540287703248683030),(1548,6641530511650326749316),(1549,1396163716931960851),(1550,89471284000410158097547268),(1551,16644751457),(1552,963856090687873052),(1553,15033639008),(1554,1657386790648406055),(1555,4685765758938132119574),(1556,59152937974807478921969944492704645156),(1557,314468809722782156182425813036),(1558,9335169500111050055701),(1559,124809335308436),(1560,16643702808),(1561,16710811672),(1562,704536),(1563,1139547611097129129),(1564,252559716987521837668862312452),(1565,4237626170582651432904893260144566382616428548),(1566,71939646596753318401589398),(1567,1747451636101980164),(1568,8412679160296561352741),(1569,25703227454),(1570,1878069772278440037),(1571,136905774579814),(1572,262470492037476332790507159556),(1573,14906410421716555063337),(1574,11363649242107862130708),(1575,8560118009301034123397),(1576,626465366845198967127106986009),(1577,169328750534676),(1578,1657386792662171727),(1579,153937466564615),(1580,990907379897245829),(1581,38388006967746290789048361),(1582,1616862093603905637),(1583,11437373172956055117849),(1584,1071983720276615337),(1585,117661570228361),(1586,1333121018596032553),(1587,9076870068535266394247),(1588,11437445230550093045801),(1589,14093884498193834369086),(1590,13577366650333441073200),(1591,309519165997544756919495245870),(1592,1008911878170796096),(1593,30527332525343723177058326),(1594,846844681832268992830538719254),(1595,1062975421308764293),(1596,115457101795693092269465647),(1597,2150158270771006118245676999958572),(1598,10773132750418941878293),(1599,2150190453584401461496005454520324),(1600,279807395833728110513388732462),(1601,10367565622014466637846),(1602,35737349333012),(1603,1387164214124494889),(1604,176474837819428),(1605,35737349464100),(1606,38388006967746292936613936),(1607,126457663250575),(1608,2150098843603716468584700197396484),(1609,626472923775684061880799461429),(1610,17614096554156082120614521895129235460),(1611,169328750534692),(1612,1396149973305188390),(1613,20856405592772658254225414),(1614,2150098845719447346883892655210500),(1615,1333121019401314345),(1616,1720444884026400827),(1617,9076653869361651925031),(1618,17613609726801645310645872814238875652),(1619,15089828501747556081668),(1620,208915598770235),(1621,63140865368411048762361011645593272364),(1622,391843407708004377),(1623,1657386792661942317),(1624,14905541226988472623148),(1625,886420685468218481171663208511),(1626,1612356293946564646),(1627,1711436584052203597),(1628,202326246514768),(1629,1261055726097432583),(1630,202317723459632),(1631,8296352310013454361379438493581316),(1632,89471357796394751702106118),(1633,1387137825308483604),(1634,1612349146651091027),(1635,11807303351597028188180),(1636,14905446623357811671084),(1637,74357498236005667501957255),(1638,74356059178275094828253334),(1639,16980336797),(1640,262474119626695511910847709250),(1641,14610330271413866733609),(1642,180325745983495),(1643,1333125416306974761),(1644,421971238626555051005072979392653101989910),(1645,1085497268072390852),(1646,1387137825644060713),(1647,124826092322162295106363431),(1648,42540285907390561996508960222390583456),(1649,855785096552431751),(1650,13577312604387119996969),(1651,14905446628856175190060),(1652,2150173129678328833665704181293100),(1653,106113677393948),(1654,1085493419445690537),(1655,13577312605486631723077),(1656,886453927976544622506294968343),(1657,59243416400319521383055493),(1658,169333045501988),(1659,14020912673430140526628),(1660,1265573624946491440),(1661,9076626847213997441172),(1662,1540278906819895303),(1663,6494042131851214160008),(1664,1085469776657326242),(1665,105015642783906),(1666,1387164214124494893),(1667,13577312601638340788271),(1668,1040432131384615062),(1669,10847144917140509089798),(1670,1035951066040688711),(1671,1153058409308233897),(1672,1008906931979452512),(1673,14093884496544566591535),(1674,4685864843627626668057),(1675,9335137992517053178016),(1676,72846082535910472508784797),(1677,1044962114592628775),(1678,75264155630643656852258966),(1679,391843407707971604),(1680,869292046204289181),(1681,136351724003460),(1682,75264155684703894810968198),(1683,75264524430412744175698053),(1684,574468863360720706075104714918),(1685,123157382619188),(1686,9335097462319832473769),(1687,74357830281905344559308966),(1688,1117016417277452433),(1689,1116984526607818884),(1690,9335178533710396661980),(1691,3210102794234831904775),(1692,623994323909329235073576566948),(1693,262472607989702051718334824452),(1694,13208377720165357772847),(1695,21104030004188964766217775932282191918),(1696,14093884496541143916583),(1697,61146779970955291758093282631647019012),(1698,74961001793504165493973142),(1699,9150657044827889516646),(1700,4169256928720676110353),(1701,16644833367),(1702,13208440776058035019863),(1703,1008906380612657206),(1704,75264155684703895750516887),(1705,9187302802008508219542),(1706,169876224393236),(1707,609126650177158998776142250116),(1708,13208332681419566661655),(1709,1585329197751697425),(1710,633900262407274882162256085149),(1711,508942494772437014),(1712,1040432131183337622),(1713,35738288857108),(1714,1153058409173934249),(1715,8117553768722064375948),(1716,7047480487808664354949),(1717,9445854497301805408425),(1718,1044936280432255139),(1719,950363987329343654),(1720,136354475270231),(1721,1157564209098842176),(1722,616568497025452864129841119367),(1723,5192923327529889708911492072898728),(1724,596757225156310956348273868950),(1725,5132036482521614609736889760186520),(1726,4685981958110806810641),(1727,1914091971422199856),(1728,932349587208978577),(1729,6003873049170070558247691414175750),(1730,77380587377133459648823441),(1731,837764099563708551),(1732,1445691217265590289),(1733,1540287703248429078),(1734,9445818463007429484711),(1735,810742502202318983),(1736,71335183677961894102442152),(1737,5132071149981424160061995609325730),(1738,6752283039184784113806),(1739,1139536614974398628),(1740,1139543209829343394),(1741,2150158270771006118239079124811820),(1742,72845455396146612939227281),(1743,1139538264443338925),(1744,1585329197751574557),(1745,828761848916713620),(1746,74357719601440902302277839),(1747,15680196388943766659113),(1748,1130507972356915350),(1749,122113314269300151913152556),(1750,508942494772437012),(1751,136354475475031),(1752,193520556679197),(1753,1441221704109383721),(1754,11363433067675876753413),(1755,1153045214430625949),(1756,9445746396615620690065),(1757,15089945617330784911409),(1758,6490633543660572011995914073202729),(1759,1022421581367271574),(1760,1126020867820241083),(1761,100615448461438),(1762,74355690216365974753656982),(1763,1878056573507805204),(1764,29139474259988),(1765,454892702174224404),(1766,125351037247575),(1767,1843326),(1768,1032288),(1769,9150611910414787878932),(1770,58492522571884843941719880115757178921),(1771,136901278040116),(1772,136901412257846),(1773,123155503570968),(1774,136899398918168),(1775,123156577312808),(1776,1955580071587468197908),(1777,3209972179398599802899),(1778,14906410433264178700332),(1779,16107044960),(1780,136904499298400),(1781,139103053004828),(1782,136900472733736),(1783,1040432131183337495),(1784,22013337797),(1785,1153058409308151977),(1786,8892168410377017901201),(1787,136902083346496),(1788,2555863416547921549635402221363244),(1789,123157516836918),(1790,14906410425567597305911),(1791,20736843796),(1792,13540301999555953745924),(1793,175926222889001),(1794,500950148459655933253255014664145278935057),(1795,1463706163987136516),(1796,65894242622850079749456004),(1797,6490650879657268016648745269076023),(1798,815233455163998334),(1799,1044961022799651021),(1800,180326819881028),(1801,1153045214430625937),(1802,9076653868811560468615),(1803,124825649622825273462874167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732400,get4 s2732400 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732400 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c524c95901f9 0x33f667e89a89c33 0x146270dc24d0389 0x38524f7c51713de) (w 0x35c5244e158362 0x292652486b29c3b 0x20c263bc17f18ed 0x22ea70fc6350c7a)) (q (w 0x185c4658d730986 0x35ce23b8d4a9177 0x376a710c7a110bd 0x35cc6ef8e211752) (w 0x1ea45d487f09bb7 0x1e6c50a47a9901e 0x18041718a148f37 0x1e6c29b82a10bde))) (q (q (w 0x376c45d8d731b5e 0x219c64988268a6f 0x14de695853710ba 0x64426187cb1b99) (w 0x1e6e40487a10562 0x217c3fd8ba90f5d 0x35cc3d48d730f36 0x226c47d89628f37)) (q (w 0x1f2e06788188f53 0xd5c38487770832 0x22146f589571352 0x12f43e787ef108e) (w 0x6240c984c30982 0x1f443dd80b1016e 0xe7c26e815f1b96 0x36bc15085ef1b9a)))) (q (q (q (w 0x1fc640487a1125e 0x305a404c80d130d 0x19f439e889b14ca 0x344406380fb0cfe) (w 0x255c1ab8777019e 0x17bc0af84dd0fba 0x12e43dd818910ce 0x7123bbc7d10f8e)) (q (w 0x92c407cd4d0d02 0x1ddc3d749639bce 0x217c42e87fb102e 0x1dde3cd8d730fe2) (w 0x1e6e230863508f5 0x24bc3cd88091bbd 0x1e6e3bb8d730a6e 0x57c31a896310d5))) (q (q (w 0x217c42e87fb10ce 0x34ac29b87770f36 0x1f5c1248b7c8a6f 0x1dde43887a302be) (w 0x11d43cdc4730f69 0x200a404c5370fe3 0x9744d8496388e6 0x1f5c54d86fb0e92)) (q (w 0x1fac43885391062 0x298229cc63b073e 0x303c4ab82350afe 0x1d243e68189038a) (w 0x1f443dd87770d4a 0x207c29c815f0fae 0x2ea423987eb10e2 0x14e6404853712c6))))) (q (q (q (q (w 0x58405a80b10ca1 0x1d3c39e8dc7132e 0x13344488d4d0e92 0x137443f8841095e) (w 0x23ec56088908ca3 0x20c412581c50d46 0x21c4444815f0ca2 0x19464b18473073e)) (q (w 0x2244125815f101d 0x22ec43888031112 0x202429c86510c6e 0x11cc43b45398a6e) (w 0x204229cc5370a72 0x14de29b853908e6 0x1ebc29cc4c3175d 0x1dde6a5865188ee))) (q (q (w 0x62407d8aed1525 0x340c53f82cf019e 0x17bc14383271272 0x208c3f787d785be) (w 0x14dc261839f16ca 0x1f743eb88169013 0x377c1cf8b651012 0x1dde29b8d4b0eee)) (q (w 0x1dde3bb8dcd10b9 0x17446628b350571 0x1dde3bb8e208faf 0x1ed2404c33d11cd) (w 0x22ee3bb880f88ea 0x23ec1b08631181d 0x26c638186f90dd2 0xe241e18ca71345)))) (q (q (q (w 0x9244d88e11070a 0x132426381870f46 0x22ec18e88911062 0x21fc4208777095e) (w 0x21dc40188710a6e 0xefc09d8bb09177 0x224454189b10f46 0x222418e88310496)) (q (w 0x200c43b839f1176 0x14dc3bb84af10e2 0x36aa29bc77708e6 0x106c20a85550d6e) (w 0x1d945d185a5098e 0x35343a888fb0dd2 0x2224448824b0b02 0x21c440188771062))) (q (q (w 0x18fc31d884110fe 0x14de3bb85370c6e 0x1c5a3bbc5931271 0x8fc58e8cb104fe) (w 0xd043bb8ab29177 0x130c3ee87af102e 0x14a423b81210612 0x1dde6a586350a6e)) (q (w 0x1a1c37387371ba9 0x208c06c80fb0d0a 0x1ddc6e88baf100e 0x484194830916f6) (w 0x352c31a852908ee 0x139c0e247778a6e 0x108412587c319ca 0x1aa4439888d09cf)))))) (q (q (q (q (q (w 0x139a4d8c76b13ba 0x139e3b589dd0d52 0x92c4d886e506c5 0x21ac3bb8807111a) (w 0x298623b81209363 0x26c2576c7e91271 0x3644f14b358986 0xa1c5764b7d8682)) (q (w 0x1ebc5be881705be 0x219412587dd0242 0x26c459a84770ff6 0x1dde3bb85371a96) (w 0x1ddc090831d1429 0x26c66a584770a6e 0x26c4413831d14c1 0x1dde29b8d4b0eee))) (q (q (w 0x38640ce49b188e6 0x27cc07d81c301ae 0xd8c10786e3127a 0xbdc12582b11272) (w 0x210427f831d1062 0x200c3da88890fd6 0x14dc09083290f9a 0x54c40f419d9362)) (q (w 0x27cc07d80cf01b2 0xc9c12583630dc6 0x1ed40ce831d1062 0x222440185370242) (w 0x54e3bb84751362 0x1b9c1b181871529 0x358406780fb0d0a 0xd6c40f4187850e)))) (q (q (q (w 0x83c4018871030e 0x20c425787eb1272 0x11d409088910f6a 0x54c3bb89b10a6e) (w 0x14dc23a8121063a 0x37bc07d41538eee 0x239a0c3c6e313e6 0x50426c419d870a)) (q (w 0x21f42108cb88283 0x21f6237885086b7 0x21fa530c0cb14f5 0x235c319487d90fa) (w 0x2b4e1a88ad2952b 0x2e1a54fc591153d 0xb8c5564aed8c8e 0x2b7e31a8ade955b))) (q (q (w 0x57c46088fd15c5 0x92c47148fd8a82 0xa0c637861a91c7 0x2cd60c58ca495c7) (w 0x302a1f2c3e50ac5 0x29045004b7d892e 0x1474169859108d2 0x53415d4a418a32)) (q (w 0x9f405880b7166a 0x76c2fd8370970f 0x65451b4bb185de 0xc341344a37868e) (w 0xb5a649c319152e 0x934516404f809e 0x32e62398856994b 0x8d45414d2b88da))))) (q (q (q (q (w 0x2d041b887a31112 0x21dc448834b0efa 0x1df631f84730fd6 0xb0c501ca031411) (w 0x222426c8411087a 0x21dc4488537167e 0x1df417183650fd6 0xc8409e83c9079e)) (q (w 0x128c18e80f30242 0x6e4695863f0c1e 0x1fac3bd88028587 0x4f4161863f08e6) (w 0x48429b42c38fe2 0x18fc3bd8365863a 0x10442038a028947 0x21dc444889109b2))) (q (q (w 0xc846bd834b08e6 0x12bc1918b3f0c5e 0xb0c251831d0242 0x345c29d44078c7e) (w 0x2d6c6bb82e3062e 0xc8454d862514ba 0x17742ea877b0586 0x12bc31f831d0bc2)) (q (w 0x101c18e81210bbe 0xb0e31f877b06ca 0x230a1b2c4730fd5 0xb0c1ac84cd08e6) (w 0x8440e242c386ca 0x34aa1b2c15f13ae 0x10242e042c38586 0x13dc1028bcc880f)))) (q (q (q (w 0x14840a88b8c840b 0x3cc40744a389c2 0xdea161c2c308f2 0x25f223cc0f101d2) (w 0x13aa1d3c197074e 0x8fc645416582ca 0xa1c69182d68a6f 0x1dee0a280948c4b)) (q (w 0x17ac27085250a2d 0x1fc6190834c8efb 0x254246ac35111a9 0xcca501c17f14da) (w 0x12341e1410d821a 0x2d6e2128e049683 0x13e220fc41f1079 0x8bc61e483d8a4a))) (q (q (w 0x2e360f381ad0e0a 0x322e304860718dd 0x40460b84810ced 0xff439e889b11f6) (w 0x3ec40c867f0cfa 0x12061cf84dd09fe 0x120268bc8fb17ad 0x2b467d4d2b819e)) (q (w 0x352e07d80fd019e 0x313c6b9c2651a05 0x35ee2648bc89aef 0x36be3a78997165d) (w 0xe7c26e8ca719e2 0x9f446746a18d42 0x226c45b8c16919f 0x3dc33f867d11de))))))) (q (q (q (q (q (q (w 0x16fa6e3c0b5116f 0x8c3fc4dcd8a8e 0x2dde2978b769ba3 0x5540a8800f17ed) (w 0x5561f183b882a3 0x13ea1dcc3e71479 0x10644734bf78ae6 0x376e2108bf09bab)) (q (w 0x28ba6efc4030769 0x22b42c08c6b1102 0x379e59b8cb09103 0x3c00980091085) (w 0x37be26187ee9bd7 0x542702c46f0de1 0x37bc7024e2388de 0x37ac00780130012))) (q (q (w 0x37be23788429bd7 0x2af2702c3451625 0x28a410e4abd891a 0x28a60b388ef0e7a) (w 0x1f726d3cda70d89 0x20a26f5cdeb08e6 0x22c46364e259812 0x389e127836298db)) (q (w 0x4c0048deb1085 0x3bc53b400f801e 0x38a613e8b829bd7 0x239a1dbc3b709d1) (w 0x8b42cc44e9968a 0x2602715c51d0a2e 0x13044734e2d80f2 0x38c6249848d1c5f)))) (q (q (q (w 0x33d64c6816319e9 0x122c24b801708bd 0x130c2398862802f 0xf346f78b210dba) (w 0xf4e00783d3078e 0x210a606c5811819 0x172423343d387a6 0x17a424380149c67)) (q (w 0x3f271ac4e10756 0x2e7a64dc0fb1936 0x5fc63b84f90a46 0x13ea71bc4e10726) (w 0x23720f7c2a703de 0x189271cc6630896 0x5b2312c7eb1a06 0x197c34a869f03be))) (q (q (w 0x7406c80d30ca6 0x71407e80fb0076 0x186a00ec24b0386 0x26f20b6c24119ae) (w 0x1b9c62541df8882 0x90606c80fb0d0a 0x208a34fc0b10cad 0x17b462389bd9752)) (q (w 0x282c6434cd78bde 0x33da505c8ef1142 0x38c267bc8ef1142 0xd7c26882130676) (w 0xd240004e3186c6 0x2c40af8de28003 0x36406b87a88693 0xe7c1df88190df2))))) (q (q (q (q (w 0x38ee24c88e68f53 0x304a71ecdc305a5 0x23ec33b4e3f892e 0x104c20c867d097a) (w 0x13fc40c80fb0842 0x211c06c8677873e 0x21cc239886b0f72 0x354a720c46f10b6)) (q (w 0x208c6a9c7ef1b86 0x193a720ce411c87 0x1f3a722c6d31272 0xc6c6098e47892e) (w 0x1dfa724c8351196 0xd643278b290c56 0x1dfe435859d1c92 0x13442af84ef002d))) (q (q (w 0x1cf437387371c62 0x3ec33f86850d0e 0x22344e88643106a 0x224442388850efe) (w 0x942277c0d910d6 0x228444e8ae515fe 0x3ec33f867d0e7a 0x20d41e189a30d7a)) (q (w 0x22344e88643097a 0x13bc21084130832 0x21ac4488847110a 0x392437f425181b2) (w 0x3492277c891106a 0x173c26d82bb0312 0x19f444e81b904a2 0x22441768b4d01f6)))) (q (q (q (w 0x2382128c85b01b2 0x112c12846bd80a6 0x223413886bd0dba 0x224417687a50a5a) (w 0x178c12846ff8f72 0x95c0d186bd1a4a 0xab437f859d1c8a 0x21cc0ba81570fde)) (q (w 0x1ee4237847302ee 0x224429682ed169a 0x1cdc71842518f4a 0x274434286870dce) (w 0x268c127824501f6 0x364128842309de 0x390443d8b4d1c86 0x11cc237886b10b6))) (q (q (w 0x5dc0ba816f10e6 0x55c423888505da 0x224423b87b91026 0x94618d8e46848b) (w 0x274235ec8351196 0x268c521823f1c62 0x211c44284d10d7a 0x1cdc34286e71122)) (q (w 0x1af606c80fb0d0e 0x190c25e8dbd1069 0x10842098419111a 0x3ec34286e70d7a) (w 0x11bc435885b01b2 0x211c4428b5f08e6 0x1adc12046ff9122 0x221425e84130832)))))) (q (q (q (q (q (w 0x8c27786bd108e 0xa9c37f887302ae 0x90644889bb100e 0x1de460982511069) (w 0x1ddc2948893111a 0x11cc300885b10d6 0x1bfc439824108de 0xa9c2f5880702ae)) (q (w 0x19745e242419122 0x3ec3418d030d52 0xa9c10181570fde 0x1ee406788070546) (w 0xab42f587ef12b6 0x1ee41208823054e 0x19dc43942419122 0x33c4238dc314f6))) (q (q (w 0xe7c5b2882312b6 0x216c66b87ef10f6 0x904239886b08de 0x224415382ad0546) (w 0x1342120c8070f72 0x13be20c82518926 0x21ea33bc3ab153d 0x81c5ff46bd9752)) (q (w 0x90237fc1e703f6 0x22444098477048a 0x12e467b88928483 0x91624587bd0f9e) (w 0x6023bcc27d1421 0xa54019877f8406 0x1dfe14a877e91c3 0x23a4adcd8912dd)))) (q (q (q (w 0x1e94099807b085e 0x13d42b5800b12b6 0xe4c22f8c2f0892 0x12ec3d24a118a5e) (w 0x12dc370800b12de 0x223450882450952 0x1f3c4358617101a 0x2232122c7b90f7a)) (q (w 0x224c25c851b101a 0x1dfc014802f048a 0x216c239886b052a 0x1ef43e788e108de) (w 0x201c3dc8157106a 0x12dc25d800a848b 0x80c0c144bb8952 0x91614a82450eff))) (q (q (w 0x7ec37f858d0b79 0x17fc4d24a11840e 0x304c44686431422 0x55c3f784a9096e) (w 0x1f3a0fdc1fb0916 0x60c44981fb0f7a 0xa540ab88730eee 0x11bc42d847310d6)) (q (w 0x1ee20c1c2450f72 0x190c5a941fb8f7a 0x25cc67b872c9423 0x252c4e980fa94f7) (w 0xb8c5084ae581b2 0x2b944118aff8bde 0x29ee4498a7b111a 0x1494270858d1269))))) (q (q (q (q (w 0x12e453d4b4d96ba 0x122c0c181fb0f9e 0x216c239886b02ae 0x60e12287b908de) (w 0x284452e85fb1291 0x2ab4171804b1b86 0x2ea44118ab1026a 0x179c2248b4d10f6)) (q (w 0x201c22f8c2f0bb2 0x2f3c237885b0f72 0x15ac27a404b90d6 0x260252ec52f1423) (w 0x4fc04b8a7b84b6 0xbc2a787750f4a 0x2eb427a84390052 0x223443581570fde))) (q (q (w 0x4d4670413f900e 0x21ec5d488231562 0x4fc2fd85ff0a4a 0x30bc2ec85e714ba) (w 0x12c1e2838d08be 0x11bc42d87b9100e 0x55c0fd87cf0efe 0x9144708473052a)) (q (w 0x386c3d2404b8306 0xb8c3818d850d5a 0x2ea41cf8823137e 0x1ddc41f887b111a) (w 0x60c02586390242 0x21ac237885b048a 0x55c3f787b908e6 0x12e40382951122)))) (q (q (q (w 0x25ba09fc24b0d2d 0x224a0c1c4230b76 0x11dc02541fb8e22 0x11dc448404b9122) (w 0x208c0ab8ae4848b 0x10e63dc85ed0bde 0x37845c086a10f09 0x35a416745bb89ba)) (q (w 0x16ea350c7ef1c7a 0x16ee0dc8847110a 0x9ec2dd80b70f51 0x108425e84c10d42) (w 0x2234435885b09ba 0x11bc43d88730392 0x35945748c0508e6 0x211c41182e51be6))) (q (q (w 0x267a0e4c1b902ae 0x8542854197832e 0x1b4437a85cd0e9a 0x65433d833f057e) (w 0x2b9442d42bf81b2 0x10e40e4850b88de 0x26920e4c7b902ae 0xdb441a44399a42)) (q (w 0xa45d845bb8392 0x142c4118d53033e 0x16ec10183671302 0x1ee40ab87ef026a) (w 0x21ca1b3c1c9106a 0x55c6a981791826 0x19144358643111a 0x1b741478aac8b77)))))))) (q (q (q (q (q (q (q (w 0x18542dd81711b86 0x125c28588230bde 0x1ee40ab83670f9e 0x72441a864510d6) (w 0x12c12281c91196 0x167c60743679122 0xa54090887b16ce 0x1b143a086bf11f6)) (q (w 0x1b840ab83630caa 0xd642ce864f11de 0x7241b389bb099a 0x2244120804b048a) (w 0x3804240450b90e6 0x303c4b48aeb0b1e 0x167e26e88fb108e 0x370a2ddc0d901f5))) (q (q (w 0xb940d38d1d189e 0x167c43d8ae51046 0x223429a87ef10b6 0x8d4439815708de) (w 0x27441af83630426 0x23bc34286e10a16 0x1ee40e486bf0d8e 0x904025824506ce)) (q (w 0x9ec35041c99122 0x199436e8297034a 0xb9414f80b50f9e 0x208c6e181570bde) (w 0x21ea1b3c1571296 0xb3c0c481a7119a 0x33c14b827b0ba2 0x17bc1728d0312c2)))) (q (q (q (w 0xd9c0b8894b1046 0x21cc0e4846f10b6 0x9143dc81570fde 0x72644882410096) (w 0x55c32a8ae50f71 0x5cc6a98823048a 0x90402581c902f2 0xec07d404b9122)) (q (w 0x90644f89d68393 0x91625b84a90015 0x2d221b3c0b5053d 0x1564310450b8942) (w 0x17364ac8c4a8b3f 0x49a30ac21303c9 0xf6c1c546659286 0x1bd6270883c8d43))) (q (q (w 0x138462389c50ef9 0x9f405a89708e83 0x1df60c489008eef 0x1c455c83f709f9) (w 0x1e1659b86b28eff 0x2b023d4ca3112f1 0x1ccc3a1483d98ba 0x2614237880a913f)) (q (w 0x238658a859a919b 0x30f2480c0cf1651 0x250e2348b8d0a92 0x2702066c0050199) (w 0x375a3a5c6d50e96 0xedc46048cd919a 0x1e043c388fb0e7e 0x4e41b843b789ba))))) (q (q (q (q (w 0x258604f845e8e7f 0x1c064df87010a11 0x1e524c2c2831669 0x1d2e31987990e96) (w 0x26ba4e0c643169d 0x27164c0831f0b26 0x2694518c25d1301 0x2ba612185aa9583)) (q (w 0x19da408c8cd1021 0x15ac66d46778be2 0x17d423548cd862e 0x38b40964b4d81de) (w 0x2e361a0863296cb 0x2eb662b8c9b0781 0x22a25d8c1330259 0x22a62c088fb115a))) (q (q (w 0x96c09c80790049 0x19de291867684b7 0x8025e7c1331bd5 0x3406642018952) (w 0x2ffe0a68708819b 0x113a602c4a91acd 0xe3c498444f821e 0x326e03a80929827)) (q (w 0x24c266bc02b1261 0x3b41d64cdb8726 0x1cf44508af6875b 0x3386117859895ef) (w 0x348627085271a59 0x132465883e70d6d 0x131c319861b0c3a 0x1afc33788ad0f1a)))) (q (q (q (w 0x2dc34f4d2d8c0a 0xc040fe82248d3f 0x24ca6a9c1d3044b 0x69c16d852d14c6) (w 0x25140944a6382ea 0x4a6146810905ae 0x25163d680b50f89 0x100c6e6480b9016)) (q (w 0x9645538bc3078a 0xbb429a846f138e 0x18c1fc4aa78bd6 0x11444904063871e) (w 0x248611782d688a3 0x292e2f981ad1496 0x17a25e1c0e91401 0x13842f9844b060a))) (q (q (w 0x82c27b4d67850e 0x7c46c4c17b1ad3 0x359c00984e1035a 0x7c45e18a4a9b9b) (w 0x1c5428c84091b12 0x340098d671b9a 0x4e14384e10be6 0x112418b8a110021)) (q (w 0x13416b83070bd2 0x7c414385151402 0x5442708b1f1696 0x210a28ac5910be6) (w 0xdea508c1b102fe 0x28425e1c4f912a2 0x6c45e185ad0612 0x138400985150a3a)))))) (q (q (q (q (q (w 0x2bec27a85f302a2 0x145428e81b11786 0x17cc0a8801309c2 0xdf40bf8bc28a2b) (w 0x138428c85170362 0x28462f981510026 0x2f0e5e1817f07a5 0x1c540268a4b0a91)) (q (w 0xa1c2708bc30362 0x28442f981510026 0x2f0a28aca110a2a 0x4e00784e10026) (w 0x28462f983b11995 0x4e27085150026 0xf2418385730a99 0x2c1c88bf6860f))) (q (q (w 0x2e7c27d439182fe 0xb641a88bc48a2b 0x3846ab4a4b850e 0x38614380c305ba) (w 0x145615383290a29 0x1345e1c0e506f9 0x5fc0bd8d0305ae 0x14944444bf7850e)) (q (w 0x11ea665c0130a46 0x1454089812d0276 0x9dc072837d0726 0xf141e7840b0466) (w 0xb3c16b804d1402 0xa1c27081ed06ae 0x292c28685270a4a 0x3c28885f301c2)))) (q (q (q (w 0x2f0a070c0130a46 0x13450083c51c6e 0x14442f9828705ae 0x4c00780e11272) (w 0xd745d083bc8227 0x9dc125880284ef 0x5ec10584fb0706 0x44c19c830103e2)) (q (w 0x149c29284e101c2 0x332c009800f072e 0x44e5fb84fa81c3 0x149452580e11061) (w 0x2a070c0130a22 0x336c63b848507ea 0xe34183811284ef 0x3a43318bb31c6a))) (q (q (w 0x23a42f4827706fa 0x3841d883ab088e 0xa1c27085f30a22 0x11aa070c013001e) (w 0x17cc22380e101d2 0x188c1fa8b9e8227 0x11aa13bccdb18ee 0x9da180c5f301e2)) (q (w 0x44c6f742778196 0x111c2f4830104ee 0x148c14384e10be6 0x2482089c0e10026) (w 0x17cc0f884a3035a 0x9de070800f050e 0x121c13b83270a99 0x17cc33586631c72))))) (q (q (q (q (w 0x29f4251430189c2 0x2a2418686d3060f 0x3c14385f305b2 0xc1c0f8437d81c2) (w 0x3941804307860a 0x15341e785988603 0xdec0d88521090b 0xc9410581ef18ee)) (q (w 0x13842f981e703d2 0x3840098523001e 0x165c38741ef8602 0xa9c25181f11b2e) (w 0x17cc3078611064e 0x1494070800f09c2 0x38dc31244878026 0x128c287854d0792))) (q (q (w 0x4c29280e10be6 0x17a424381ef060a 0x7be2f984e1050e 0x17a40f78a89060d) (w 0x3c14384e10be6 0x4dc5c741ef81c2 0x192c5cf83ed08f6 0x365c70443058666)) (q (w 0xa9c27d83050722 0xb742248317001e 0x128c0f88a7d0b2e 0x149414384e10be6) (w 0x3840098523001e 0xa9e0f783010226 0x1b8c49e89f30039 0xa5427f84e506c6)))) (q (q (q (w 0x149c401824b1082 0x4c29185251112 0x149442b87b51062 0x385200ec1130026) (w 0x5ec5ef41138be6 0x6c42cc8520860b 0x38400985230be6 0xc1415381ed078a)) (q (w 0xc1e1be84e1071a 0xc1c1bf80c30039 0xc04007837d03de 0x30e0f68598803b) (w 0x148406180eb04ed 0x7406583c70362 0x4c291800f0be6 0xc141e2830101c2))) (q (q (w 0x24e200ec4e1071a 0x23d431940c3801e 0x92c061888f0c0a 0x20c440188891122) (w 0x149c19c822f0da6 0x14842bf8523001e 0x38427085f30362 0xa1c08980130a4a)) (q (w 0x15d418a82a68027 0x32c63b8e3706fa 0x138400e801307a6 0xc5c27a40138602) (w 0x30e4778c86803b 0x188410983df11cd 0x2c0c568836306be 0x212462b89a881c3))))))) (q (q (q (q (q (q (w 0x9de292874083df 0x204c62c8e0d08bd 0x50621b8140854f 0xaea180c4ef11cd) (w 0x186a182c2b91a16 0x1c3a183c35d03ee 0x2f721bec4a1095a 0x13fc13b43918a4e)) (q (w 0xf1e09d8d8084ef 0x2ab21efc0cb1405 0x3bc46a44878bde 0x128e2918a9e8943) (w 0x1b4a100c4490401 0xddc04c450d869e 0xdde00784ec8133 0x29da276c5d51b25))) (q (q (w 0x191c649450f8266 0x145612489e28a23 0x2902311c0b11bc5 0x3540cb46258be6) (w 0x38656280e0832f 0x1362325c1b916b5 0x1d06266864719d6 0xf4a409c53f0c35)) (q (w 0x334436b48d58016 0x79c53c45438a86 0x23d63218ba68daf 0x2486303847d0c39) (w 0x278e16c834b059d 0x2602501c6050f05 0x369c4a54a4186a6 0xd046218b8c9297)))) (q (q (q (w 0x294e1718a529497 0x2da462f83ff19d1 0x13e253bc89d1136 0x2a7e1c98a79985e) (w 0x17941468ced03e1 0xefc35083bc955b 0xd043eb871a8d43 0x4bc052812c8e37)) (q (w 0x70c36082bc814b 0x1f5e0758a708d83 0x38aa562ce070d41 0x33c2434b039402) (w 0x42c252848896b7 0x18960d38624894b 0x237c204894318c5 0x179414688a70e52))) (q (q (w 0x4ba453c1a705ca 0x2e3e50088df809a 0x15242048887045e 0x2b2e5008aca97bb) (w 0x2caa06dc67b01b5 0x5743304bdf8492 0x9e4024823297ef 0x241a621c523035e)) (q (w 0x12e45874907850e 0x8fc2af89c8961f 0xf0c20b82509393 0x151a128c4c1097a) (w 0x2be2106c20d07ee 0xa0c5c143998732 0x31de06c898295f3 0x227444d89270571))))) (q (q (q (q (w 0x28e46f886f4924f 0x70c0e2818902ae 0x2062649c929127a 0x9ac6fa4ccb884a) (w 0x8fc5618af099a3 0x234624b88d09587 0x1da2675c34106bd 0x2d742bf8ba31926)) (q (w 0x2872649c24b0842 0x5e429d4a1d80ca 0x2ba2676c4f509f6 0x10c0db4ae98ab2) (w 0x102e2058c8e836f 0x23fa534ca690da5 0x181449248ff8c76 0x323e3698810924b))) (q (q (w 0x21a218ec31d1021 0x224c685c4730986 0x148c5a54d57911e 0xd1417f4b4b89c2) (w 0x216217fc60d0506 0x355e4478d5708de 0x4cc09681231675 0x29ec67f412d80f2)) (q (w 0xe5422f4cff9302 0x48c5a189809acf 0x25ac4b94b438266 0x360633a870292d7) (w 0x2f160d38be31789 0x1cfa142c2851309 0x2fc1e9473f84ce 0x11bc42a4985818e)))) (q (q (q (w 0x27161b489c497c7 0x199a2d8c5b11b21 0x2c8a6c4c8b513a6 0x243c66e4d91829a) (w 0x65460482209b27 0x8661a382190b16 0xf4a110c2d91021 0xfd42a342d981ca)) (q (w 0x10c02082cc87eb 0x302618d88108a8f 0x16626cbc0c10ded 0x34e437a4da78c86) (w 0x34e60c0852509c2 0x25da101c2031ad1 0x37624bbcdd908de 0x2dc64a4d698542))) (q (q (w 0x10845ab87c2992b 0x149427081bd0afe 0x2886510889296af 0x16cc6b68aad0c49) (w 0x149458f82e51aca 0x2ccc5ac45b389c2 0x2bec19c86258362 0x204413d828f0e2e)) (q (w 0x35d2556c1570026 0x2a541af4b338bd6 0xdec07282d10672 0x12c3028aad1666) (w 0x17f427a84f7006a 0x6f42bf85eb0b5a 0x19aa54ac52509c2 0x2afc22e8455135a)))))) (q (q (q (q (q (w 0x171457d83eb01ca 0x16c42c885eb09ee 0x13840de80130b66 0x114400a49ad8a4a) (w 0x15b42b581f117f2 0x164458f85eb135a 0x114629284e1037a 0x180c4bc854f17a1)) (q (w 0xb5c19c845516d6 0x11440d88b59009a 0x13840de85b30bd6 0x114654a80130a4a) (w 0x15b4005892303e1 0x11445aa8b7714ba 0x16cc2c88b1f0bd6 0x4c29284e1037a))) (q (q (w 0x23409987c488a3 0x299c02484c3124a 0x12c1f5843b1422 0x17141028afb02ae) (w 0x28e42b684f509ee 0xa3c14682c103e2 0x2a545af845104f6 0x164458f84cd0bd6)) (q (w 0x13840de85b30b62 0x388c00988110a4a 0x30ca102c5250bd6 0x81451043eb8a72) (w 0x10ee64987f8840b 0x19aa228cd510fc5 0x79c27085eb090a 0x1f8e0098d3903d2)))) (q (q (q (w 0x1f8c1e9854916b1 0x4c2288d3903ce 0x81429284e1037a 0x15ee2bd8bcc9247) (w 0x2c0a491c46f1245 0x13842f583c508de 0x248c00282050a4a 0x81429284e11292)) (q (w 0x250c22842059246 0x138417281a717b2 0x215421d89238a4a 0x11bc00982050242) (w 0x81456f897708ee 0x2bfc102c9ff12ee 0x1dac5ab443b92ee 0x1e563ca87971252))) (q (q (w 0x2d644a487e30799 0x13846d38549078a 0x2d7c31c800f0a4a 0x189450047e385c6) (w 0x6b42cb822f1472 0x1896171846f0fc6 0xb8c29288a71789 0xf140028b028fc7)) (q (w 0x1bd449a82070302 0x149427085eb16aa 0x8143f18624914f 0x149427081bd0876) (w 0x153433541bd92ee 0x15ec1e983cf03d2 0xe341c981b11402 0x189445385190a2e))))) (q (q (q (q (w 0x4c29284e10bd6 0xb8c5af863915fe 0x172c30d420588de 0x2e4c0f4854c8877) (w 0xf141e784550af6 0x14942708a07114e 0x11cc32788a50582 0x4c10284e509fe)) (q (w 0x149428c81b10a2e 0x25ea312c4e10bd6 0x15240f38bcd0a9e 0x1fec125852509c2) (w 0x21ac302882710ca 0x11542f447e39336 0x24d42bd81e9090a 0x38ac0d682c1078a))) (q (q (w 0x193c45287e30a3a 0x17ac27f862508e6 0x81429284e109ca 0x25dc0de846f0026) (w 0xb06239884a83d3 0x11bc0f484770242 0x7a64bb81bd0026 0x18d42b487e1107d)) (q (w 0xdea242c52509c2 0xa3446e81b10156 0x2ae58f81f11af2 0x3444055856d17a1) (w 0x17ac22e84550726 0x4c29284e10fba 0x12ec33240ab88e6 0x1ba44b7879f0266)))) (q (q (q (w 0x186c3de878d0f8e 0x55c5de80330052 0x1bd45bb854f0ada 0x21ac30280ab16aa) (w 0x11cc3fd88270f5e 0x814009881108ee 0xce242899b09c2 0x7a2055c1370cc9)) (q (w 0xce0de89770066 0xcc63085b31245 0x11a4228403392ee 0xb3c16685e50e52) (w 0x14b40d382e50bd6 0x7a60078224837b 0x10452a4205837a 0x3c1028c4f03b6))) (q (q (w 0x1ca42f28bb7034e 0x14b40de822f0a92 0x313c5e141db85ca 0x69c172800f040a) (w 0x23cc61e804d0a5a 0x14b417281a703b6 0x28a437d87c283b7 0x37ea102c389016e)) (q (w 0x76e0ed845303b6 0x76a117cb370cb5 0x24a45d641db88e6 0x139c67286830ed2) (w 0x1544011842116fa 0x2b1c381437b852a 0x55c499445195fa 0x10ee21d829888d3))))))))) (q (q (q (q (q (q (q (q (w 0x121614382df0fad 0x21921a7c34f150d 0x2f8c23984bb930e 0x7142e7875e8a93) (w 0x321c246839906ca 0x282c494893d192e 0x1b8437188ef0e7a 0x2034426457b82be)) (q (w 0x203442c45b38e22 0x1b9452145b38b66 0x16cc090884d09ce 0x28544fc44e79022) (w 0xb8c173854909ce 0x16ce019897705be 0x1eb438881210f6d 0x152401985b30f62))) (q (q (w 0x25dc16f881105ce 0x18961cc85b88b67 0x325c55d8cf51bf1 0x19bc450836306be) (w 0x189438186fb0dd2 0x154410284210c46 0x37e2394cc0b091a 0xd8c1af8abb1952)) (q (w 0x1c0c37d86e91142 0x2c4478475f8aa2 0x1d7c31280d30502 0x814210872902c6) (w 0x2014605848d0aa2 0x1e9c3fa87f90152 0x16cc40087f70ffa 0xb9c2a481db0066)))) (q (q (q (w 0x25dc16f881105c6 0xd8c6548dba8b67 0x1ccc370878d04a2 0x1ca636388ef0cde) (w 0x30d22d9c46f0b65 0x8c408475f88c2 0xa1c1a786d28f4f 0xcc23786a68f63)) (q (w 0x1ede38885488d4f 0x2dc44184bd0c49 0x18964c884210162 0xa6c4eb827b1945) (w 0x19fc34188ef0d52 0xdcc1a8862501f2 0x3cc14a80a91066 0x360a1b9c42102be))) (q (q (w 0x275c4df827f007e 0x23bc35489dd0536 0x57c07c867f0d06 0x1f5e191880a8c4b) (w 0x21f441288590c4a 0x25dc2f584ff06e6 0x139c35387b70b66 0x152414a846f01e6)) (q (w 0x1f5c42c43738066 0x2a41d94625904a 0x1f5e07982950c4a 0x62436286a913ad) (w 0xd4413d82cd189a 0xa54054883316b6 0x29123f0c0cf01e6 0x1f8441288590642))))) (q (q (q (q (w 0x3c1b980cf0fae 0x1a9c3db85b312ee 0xa5423780f309ce 0x21621b9c0330a92) (w 0xd4467144e78e22 0x19b41b983ea8d4f 0xdec449437383b6 0x28542618873108e)) (q (w 0x24bc0a9800f0f62 0x30424283d28cdb 0x19b23dbc287168e 0x30d2336c2c908ee) (w 0x2044164866d0046 0xcc2d9846f06e6 0xdce2a4897703b6 0x154439e88a11299))) (q (q (w 0x11a412581c50d4a 0x1fec42e87b70196 0x16ce23b87ae88d3 0x11a4413800f0f61) (w 0x11a44d8886888d3 0x1fea234c46f1096 0x25dc23488110e22 0xdcc42e854903b6)) (q (w 0x212a336c4730066 0x21a409087b188de 0x11a423b866d0f6f 0xdcc019854912ee) (w 0x1eda234c1db08e6 0xb9c16f88110e22 0xdcc42e87fb08d2 0x76c4bb84730a92)))) (q (q (q (w 0x57c4ad41db8066 0x1a7c5c0437390ba 0x1c5434d827f09b6 0x33541cb8cc11776) (w 0x6241b284ff077a 0x2dba234c15f0382 0x152607c8cbb01a6 0x28041228c2f0e29)) (q (w 0xe437b8061162a 0x152405680b116de 0x144c23483830712 0x327c11a81890266) (w 0x1a9437d81c50382 0x20ec40b84ff0cfe 0x11a6425815f10c2 0x218c135807b1409))) (q (q (w 0x4cc03080630cca 0x35e40ff80948a93 0x6c403a8a670d96 0x4cc2a486f71a22) (w 0x186c22584490a9e 0x172c0568c2f08be 0x321c14f848b0706 0x23bc4508cf70e0e)) (q (w 0xa543ee85eb08d2 0xdcc3cf835902be 0x266c29484770f5e 0x76c40b885d02a6) (w 0x6e4019846f1096 0x218c0568b488a93 0x10d414f848b0706 0x23bc67b8707085e)))))) (q (q (q (q (q (w 0x1ef43e384690a92 0x11dc0a987af1336 0x11bc42583730f3e 0x57c0dc81db0a52) (w 0x27021b9c03310ba 0x76c1b9882705c6 0x35dc6884373902e 0x14a42378d1d037a)) (q (w 0x1fec17281a70fba 0xdce0ed881706e6 0x11a65318d111a11 0x1baa2a4cd11102d) (w 0xb3c0c485b3019e 0xc2432185eb132a 0x11a43fd8bb90a52 0x24cc0ab828705be))) (q (q (w 0x11a43f489c688d3 0xa1c3ee85490196 0x205c1b9881105be 0x32c6cb446983b6) (w 0xb7c2f58cfb14e2 0xdcc4088469050e 0x12cc0054373902e 0xdca234c4a5026e)) (q (w 0x164c553437388e6 0x114c15083728a93 0x2cda229cdf30543 0x19b624186658e26) (w 0x13ac3a28b3d1af1 0x13b426d862f0a9e 0x53c4ab81e7163e 0x1eb43e887c50972)))) (q (q (q (w 0x4843fc884d1882 0x14a418488110066 0x76c5a782e708a6 0x5444ed814f8542) (w 0x76c23785290bd6 0x5440a7889306e6 0x76c29485eb08de 0xd7c33681e4829f)) (q (w 0x1b9c39b8c9706ca 0x1a1c47786a913ba 0x14dc33f86830d0a 0x275c0e48b6e89db) (w 0xd8c33686148d97 0x1ccc3728c9706be 0x1aac35488ef132e 0x2dc27686cb0d4a))) (q (q (w 0x27e429b8dc90162 0x1fe442688371882 0x114c1b9803309fe 0xa841848811169e) (w 0x11bc43e81db0a52 0xb9c49786159866 0x76c1508b4f06e6 0xdcc261861485cf)) (q (w 0x1a944778c968dd7 0xd8c365821303ca 0x14dc2bd896906be 0xd260af834909da) (w 0x201c4398847110a 0x1854229803309fe 0x53c29483091022 0x2d3c17186eb106a))))) (q (q (q (q (w 0xdcc17382a103b6 0x190c4fe8372829f 0x1b2a173c1db029e 0x19fc35286fb15c2) (w 0x1b94336445382be 0x1aac35489970e66 0x1cf45ba84ed0d96 0x372405880b708a6)) (q (w 0x1eb43fc87a702be 0xcc27f846f109a 0xb9e43e82e706e6 0x3ac0de8d770701) (w 0x14a43ec8d1d01ca 0xa840d382e503b6 0x11dc173438188de 0xb9e1b984c30702))) (q (q (w 0xa9a1c0ca670db9 0x121422e845b08ae 0x12c15082951266 0xd2440842a785ce) (w 0x13fc237885b054e 0x16744e88885108e 0x11dc3dc803310e6 0x53c32182e7106a)) (q (w 0x6f2019c37303b6 0x3c02581d51ae6 0x201c0d385fd0a52 0x76c0a782e70066) (w 0x14a447a40338542 0x8d44d1414f8bd6 0x7540c4899e837b 0x20d413e81bd03b7)))) (q (q (q (w 0xe02150c7b901b2 0x7f41e542a78056 0xa2c15381d903ba 0x204453682af0512) (w 0x12c01985fd0542 0x7f62f5852d08ee 0x38c2153c0d91339 0x1b9c39b88e70832)) (q (w 0x2b94342868703ea 0xcfc19d80fb1346 0x9f444984bd1706 0x7f447b88110242) (w 0x11dc3dc80d90982 0x2dec2f588070a5a 0x216c41a8033110a 0x7f6435845d08de))) (q (q (w 0x268c44e81bb0575 0x36407d867d15ca 0xb9e408827d0f72 0x2dec62587130d6d) (w 0x1a0c4ee84c1110a 0x1a1c39b86850dce 0x11dc3dc80d901f6 0x12f4019846f10b6)) (q (w 0x21ac237885b03fa 0x54c0fd41fd906a 0x7f20fdc1b910e6 0x36459441fd88e6) (w 0x21ac21084770f72 0x2234019838308e6 0xd261c18b28867f 0xdce0d1825503a9))))))) (q (q (q (q (q (q (w 0x79c2c98b5d135d 0x106469d43818a52 0x2b743818cd50782 0x57c3bc80b1016e) (w 0x12221e5c0d916f6 0x7c4229c61311ba 0x16c432185eb0702 0x13dc1c6856d0b1a)) (q (w 0xf2c43984e104ee 0x1ee44358455100e 0x204409084731a1e 0x14a447a864308ee) (w 0x1fbc01985eb067e 0x7f41c1804b110a 0x22844e141fd8caa 0x13da13bc5510e7a))) (q (q (w 0x339c5c1433f8b5a 0x181c38486b7029a 0x188430e855f0aba 0x224a1c0c27d16f6) (w 0x11640fe448582a6 0x216c5be848483fb 0x21cc239846f10d6 0x1f3c3888c08890b)) (q (w 0x54c44984850a6f 0x1bd4439846f10b6 0x343c403804b03fa 0xe1469b8d3a890b) (w 0x9f45bd83cb14ca 0x1de405b80b1015a 0x3640af8add0e8a 0x104425e85b88797)))) (q (q (q (w 0x12a425b858d12ea 0x2b7438183990796 0x1de43e780b1016e 0x9f40af815318e6) (w 0x204442d886b01b2 0x23d42378473172a 0x12144468529169e 0x17ac1ac8d0f100e)) (q (w 0x21cc442803316f6 0xf2e02581fd0dea 0x339c58e818b1655 0x2b4438986b711ce) (w 0x277439b89c9097a 0x1a0c34388931142 0x6e407d81530cfe 0x1304439888516f6))) (q (q (w 0x133c718448581b2 0x228437387370702 0x1a14343816702c6 0x224c07d8ae50cfe) (w 0x201c47b88110242 0x1bd4439888516f6 0x364260804b03fa 0x21ac01984770f72)) (q (w 0xf2c41a85eb08e6 0xe06294846f10b6 0x1b9c25e84931b79 0x12140a986851126) (w 0x13041c081b901f6 0x216c43587b901b2 0x2dec237847308ee 0x7f437a88850066))))) (q (q (q (q (w 0xe061e588350096 0x11dc3dc837b1375 0x7ec0a988111126 0x22344398b7b0372) (w 0x317c6828c7a83f7 0x130425e87290926 0x224c2a88c0b054e 0x2044090886b04fa)) (q (w 0x11dc47b84730f72 0x17ac0fd88070a5a 0x21cc442803316f6 0x20d402581fd0dea) (w 0x19541c0888d0796 0x12140648e4683f7 0x224c3dc880705ce 0xe14655437b82a6))) (q (q (w 0x1f0c57485a7157a 0x190c44684210aa2 0x1dac1cc837b106a 0x1a0c45086a913ba) (w 0x2dec0568c110cfe 0x11cc43581fb110a 0x11dc3dc88070066 0x11bc42d81531126)) (q (w 0x12c0fe86f510e6 0x22345be853686f7 0x2fa44a043818c86 0xe0441a82e7090a) (w 0x201c0a9889306f6 0x7f437a88730066 0x17f4237885b0096 0x1ee4239886b03f6)))) (q (q (q (w 0x34040ed42e788ee 0x7520edc27b0512 0x30436e81bd0352 0x1fbc0ed82af0eda) (w 0x25cc2478852837b 0x1a1434386e70e6e 0x24ec3e780ad1822 0x6f4446864f0652)) (q (w 0xd6415084c11022 0x12c0fe888516f6 0x21ac0fd85fd0bf6 0x11dc3dc80d908e6) (w 0xb9c019846f10b6 0x3ec24b82d4837b 0xa8618d87cf03b7 0x22744ee80010b71))) (q (q (w 0x2ca433e8683070a 0x2dec26084bd01f6 0xa84408820501b2 0x216c06c888509fe) (w 0x1ee40dc803308de 0x21ac21082e708ee 0x190c446855108e6 0x7ec0de88cb106a)) (q (w 0x12c0fe86f510e6 0x1bd41c68b9e8003 0x5dc0dec4e109ee 0x7f619d8af883f7) (w 0x2150c49712d5 0x11bc3d682d58986 0xb9e23b84730f5e 0xea219dc98d1955)))))) (q (q (q (q (q (w 0x22b45c6437b8cae 0x168c2e387650703 0xa445c943a9912e 0x4e409742918c22) (w 0x121623985b28797 0x2dec15c82850579 0x54e2928152850b 0x48229bc4c30909)) (q (w 0x15ee2f58639174e 0x1bd22c6c6631021 0x31440845a7944a 0x11241518b6a818b) (w 0x344c57142a38c1e 0x227445688a10572 0x2dec1ae86df0dc2 0xf5a1aec3410c0a))) (q (q (w 0x292c412400b8016 0x92c1ae43d78c0a 0x23c0ff807086bb 0x4446a4071812a) (w 0x7fe6e8884a811f 0x209200ac015011d 0xb9c0ff88551926 0x149427085a6811f)) (q (w 0xa142e7816083ff 0x260c1af41618572 0x209c1a080d90b4f 0x11bc425803305ce) (w 0x24da2d6c00108e6 0xc6c2d645b189c2 0x9345b845b39022 0x93467c80fa8b73)))) (q (q (q (w 0x15444f4879f084a 0x1fec0a98d5710ba 0xbac29685250bf6 0x16b40a78865001e) (w 0xcc17380d91022 0xd1424c8c2a82a7 0x22740b08619068e 0x19fc33e873d1142)) (q (w 0x3ec2a8860516f6 0x55c0de885d02b6 0x1f1c01980d910c2 0x22f4079857b0b66) (w 0x2e9c00082e706b2 0x53c43285eb02a6 0x14620adc8110b5a 0x156a0b0c51d17ba))) (q (q (w 0xd142e880b319fa 0xaec60d84c71822 0x226c3428771057a 0x1a8c35586ad113a) (w 0x2dec0b081890382 0x156e26480d908c2 0x15442758a5901f5 0x156c26d84e110ba)) (q (w 0x56c2dc879f0272 0x3640a7886510c2 0x22f42d987c705ce 0x42f58ba706b2) (w 0xcc40885ad02a6 0x3ec622867e82b7 0x53c432860501b2 0x2e9c45e803305ce))))) (q (q (q (q (w 0x54c00083590bd6 0x2172275c8110b5a 0x56c3fd84eb03f6 0x54c2bd8811029e) (w 0x54e17380f30b5a 0x56e408814f03f5 0x7ee00783730da5 0x54e23981530f61)) (q (w 0x4e4356865d02c1 0x1dd42d1879d0ee2 0xd1c26284bf18de 0x1e5421086331c0a) (w 0x6f442a860502ae 0x15fc000846f1aae 0x14945af8b5d0c72 0x2dec2f5802309c2))) (q (q (w 0xbac0a982e70066 0x8e5f08811029e 0x55c18d8e3f0f89 0x7ec42a8859109a) (w 0x14b4566846f02b6 0x53c17581530046 0x8e0a982d51022 0x271a0a7c2d502a5)) (q (w 0x1f646e88b5d0b26 0x54c40882e708de 0xca4408415b829e 0x2044237808e837b) (w 0x2f840a98023099a 0x1522047c14f02b6 0x17ac59681e703d6 0x56e047881105da)))) (q (q (q (w 0xbb40ad80c91b45 0x2d720adc08f1022 0x54c2708177067e 0x14b42f5881111ee) (w 0x193a0adc08f02b6 0x23dc01184cd0652 0x23c29685eb1022 0x2042047c15302b6)) (q (w 0x4400540c98192 0x41eb88588017 0x324c2bf885515be 0x374441287f916ba) (w 0x20441738033029e 0x46237802302a6 0x2094302834112d9 0x11bc26188590f8a))) (q (q (w 0x23c0198b2d0002 0x204417681530046 0x1f520a7c0110bd6 0x2dec7058495070a) (w 0x56e21084bf098a 0xf0407d83890299 0x27cc3998da10e12 0x56c37186e71252)) (q (w 0x215421084c5097e 0x2dec261884d10a2 0xcc23789fb1842 0x23c011815305ce) (w 0x193c2d88001029e 0x23dc0118153099a 0x4429685eb1022 0xce447c4011829e)))))))) (q (q (q (q (q (q (w 0x8e13e89550576 0x1fe463983230f89 0x9f45cc8825159a 0x4414a80a90066) (w 0x284a047c2e701e6 0x213430b827d0c4a 0x2b343fc83590066 0x3cc00882950152)) (q (w 0x59c6e4414f85ce 0x255c1078c39016e 0x13fc5dc82f30372 0xa5407982b116f6) (w 0x54e17380330022 0x59c0af876b1a85 0x10841af87170dca 0x1ddc3e2815310aa))) (q (q (w 0x53c4128341122a 0x13fc04780d101aa 0x21343ec827d16f6 0x4414a80a90066) (w 0x2a416082e701e6 0x4417380f3052a 0x2a46758824811f 0x3cc0198011052a)) (q (w 0x1894626414f85ce 0x53c1ac8acd0ff2 0x1b3444e88ef0dbe 0x185c019827d011e) (w 0x4414a80a9109a 0x23e00082e701e6 0x28e40e38d8f0365 0x10242cb8b5f029f)))) (q (q (q (w 0x1bd459085750c4e 0x116425384b516aa 0x212c5ae80330562 0x4414a80a908e6) (w 0x54e04782e701e6 0xac42048597029d 0x53e00882950066 0x138400283911595)) (q (w 0x11243078b6a82b7 0x742b98b2082cf 0x16640f6829302ce 0x6040e38d25001a) (w 0x2d7c6cf814f02b6 0x2a401982b10bd6 0xb9c0798011052a 0x34a2006c52509c2))) (q (q (w 0x16641138e2b045a 0xf342258290829f 0x165c51c81f10352 0x34840bc814f0812) (w 0x18e44128c930ff2 0x1f642f5800d0bfa 0x21545ae852509c2 0x23c239884b15be)) (q (w 0x3cc00882950152 0x2c6c368400d85ce 0x7c40c488dd0046 0x102420685971472) (w 0x2d743ec80330bd6 0x212c56f88550842 0x4414a80a908e6 0x14944f582e701e6))))) (q (q (q (q (w 0x1bd422a838309c2 0x240a011c08f001a 0x8c5908167014e 0x340ff86f508aa) (w 0xac42f5808f02a6 0x4414a80a90066 0x872006c2e701e6 0x32011c96913a6)) (q (w 0x2dc011400d88de 0x3540c782408047 0x29e1c28708811f 0x57c61c41539352) (w 0x25c438b80d1016e 0x9f45bd83411706 0x129c25a801482b7 0x18145f68b9882cf))) (q (q (w 0x9f46ff88b4838f 0xb9c00880b50066 0x7ee3218ac083d7 0x40ffc6051495) (w 0x3442c8b5d0afe 0x11bc239884b0066 0x53c2cb8980845b 0x17ac6b582ef0c86)) (q (w 0x2d7429284e10fb2 0x7ac3e284731096 0x53e237822d104a 0x1f143ec81af1301) (w 0x2fd4116882503d6 0x212c5ae8525029e 0xac4270846f08e6 0x26020a7c5eb0066)))) (q (q (q (w 0x4d40a781610b26 0x7ac3e287d90bd6 0x212c5ae852509c2 0x11bc116882508e6) (w 0x86c06a815a829f 0x7fc4bf83411706 0x27140fd415b84fa 0x40ad88250c86)) (q (w 0xcc00884ff0a52 0x1f143ec800d10b2 0x53c42682e703d6 0x228c591415b88de) (w 0x8145bd80b11352 0x1b0c4ea41618aa2 0x18140b081af8c36 0xfc48541618aa2))) (q (q (w 0x35407d88190cfa 0x4413e800102c2 0x214400688590066 0x11cc425842105ce) (w 0x53c426815b10aa 0x53e16a803f88de 0x1a1c15d81c91871 0x6bc3c680b10daa)) (q (w 0x13fc2a281e3108a 0x364006827d16f6 0xb9c01f80110066 0x17243038a7682b7) (w 0x2bdc67a8747070a 0x19fc33e88ef1142 0x36407d855116f6 0x8c0a7871102b6)))))) (q (q (q (w 0xcc173803f04fa 0x2f020adc5510022 0xe4182869b0d3e 0x13fc15d81891a4a) (w 0x1184008827d16f6 0xcc173803f01b2 0xcc06c899d09c2 0x53c6f682e7007e)) (q (w 0x5860ad814f1bd2 0xb1c22181030139 0x2e1c345877902ba 0x62c5bd86af0d66) (w 0x9f406c889d0576 0x40e2398860813b 0x77c24e41e386b6 0x1984391837904a2))) (q (q (w 0x155c05889a90cbe 0x32a45e0815d0c3a 0x78c04e8c970c12 0x1cdc45a8cdd01ba) (w 0x23bc450889d0ed6 0x19fc33e86830d0e 0x13fc0ad816101f6 0xfc06c827d16f6)) (w 0x442ce803305ce 0x1bb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711999614),(1,1805979735667294212),(5,981900731069595794),(6,16980582631),(7,163),(8,16711999540),(9,127008962437301),(10,14631420108),(11,63475837468670134038831197),(14,8707908163813708087502),(17,454892702778204165),(18,62871669684264296399380622),(24,1130524462682316933),(25,16711999542),(27,5111761501465224958596606862622853),(31,16711999574),(37,1351806),(39,74356280566225577106915463),(40,7305658333200229924999),(47,14315015698960621871108),(49,8707854109071897665669),(56,515044717463179285298995593348),(57,87970997067791),(71,3726490030008644608007),(76,38388006967746290789048373),(77,1270064574820999191),(78,68623545433233367305145120931398778905),(81,5071211535724672334564730135298228),(82,104464343261326),(83,119687567306504960343580738),(84,76473081297118850762317849),(85,5111724359635903807229822470619276),(94,118209647976595),(97,1878056573507878953),(98,10268876852),(100,10537312308),(102,810733705035423879),(109,3456759802611396243640586916833859183545827332),(110,136904700829809),(111,25994340335139282386731012),(112,7708107968795103873711117114556481),(128,1603350193599430733),(129,16710983776),(134,9298023798846539391123),(137,1040435979809603719),(141,1265562074772357140),(144,1139537711398584407),(148,4989982851225372839189438702731408),(150,8892267496715846918289),(159,4169459609948045951017),(160,9445818456959310078097),(164,6493974569610130817159),(165,130307430326404),(166,14647012062339038109700),(167,16711999585),(168,1108013067185864867),(169,2150185509078721655943252760641540),(170,180326148710470),(178,13134568224772871004165),(179,16980353230),(180,262460819671553603842240454660),(181,10773348923201055662084),(182,114858873898898434302484497),(190,8707894651363544899717),(192,810742502202318980),(193,436899745752227857),(194,1026915284316102788),(195,11843850127452715474969),(203,463901001544572935),(204,10846928735012546469894),(205,9445872506202152796308),(206,2150185509078721655943255445323820),(215,4612235516959246426132),(217,819750800968704134),(218,1035923583082487942),(219,1035927981531652233),(222,16979828788),(223,1022569606016082725675769102377),(227,38388006954214600514904086),(228,153934245339143),(229,508960090381033492),(237,4612194978513541079062),(242,38085074311363111413989420),(244,1564849),(247,119996218165282676349804562),(248,102266259734690),(252,1387168612171005997),(253,9187564022332774432925),(254,35738087776278),(256,16779010205),(257,127558718603437),(262,138554371768461),(268,1052357243690982082456530075695),(270,11363649242107861958661),(271,1612345298024652847),(272,106115288719412),(274,12819243170),(275,131957436039345),(279,792320012706857735962011123777),(288,3726481016212118773782),(290,121509860581509),(296,1010265462141191375150966825026),(301,7674764375101774463121),(307,869296994543485073),(308,1085473625552068770),(314,572025878327337015),(315,15385147569556373078084),(316,1071984270166769830),(322,767554863178799545422083964932),(329,837769598330101906),(336,4612194978515957301277),(337,76473634929166983101849765),(339,170979897040921),(351,255041944812201889348811350041),(352,136903559741526),(353,139103321989303),(354,138552827412577),(356,117659019255848),(358,855785096552431766),(362,136904700600407),(364,100615448477828),(371,16711999512),(383,1878070867561734170),(384,58488567378209362966962027421277470764),(387,114859759342613973703311405),(388,1153058409375260853),(391,77379665039929768600109072),(395,125908712800453),(398,16980123700),(408,138551351476380),(411,136905304703072),(413,517249969381994382514134057650763080417326),(420,108307264249878),(421,869299743725289634),(422,106115691282594),(423,8523265057949247488175),(429,202326246514785),(430,2576175538829058658273076353245206),(434,1333121018596024361),(435,1387137824704405529),(442,262474421489161483201370275844),(443,77380587638373577205080233),(445,252565762797351157964002607108),(446,136354543149262),(447,950348591616016516),(448,15237582629114357489719),(453,1459221259950268420),(458,125358017388676),(460,180326417227855),(466,279808000370424893023302664236),(467,463918594066161671),(468,2576145827362085630813199076433975),(470,1108003719927685255),(473,138546787393623),(474,126457663250566),(475,14056914439506230026321),(476,269902968640626434001976442908),(481,15053020595190753755202),(483,1013423728363749521),(485,869299191754662030),(488,1477237308465479748),(489,9798992004),(490,454893802491346985),(495,1044961019980849285),(496,29058670654),(498,13429734148748914237484),(500,15385147562957692182545),(501,16710901784),(506,1135037413527888044),(512,1022637609015975936777825738777),(515,77380144848943670346965168),(517,15436669071),(523,123314603042287727034376258),(527,13577312605488041173069),(532,2271892347914856037619194541916176),(540,9445602261633785413789),(541,14020912673431214268436),(546,1801489334743490578),(551,986406527840714899),(552,436886551612751889),(553,9076816018741862744251),(564,633900866870184683978479607941),(572,7932987261437885997188),(575,1270066224088440850),(576,2555893128923655251886275052118038),(577,14906410433264178700329),(578,16710893592),(579,1121502422369714326),(591,307041169708493860410606764060),(592,968380035106267314),(593,9076883578784258318534),(594,1126023616599310493),(597,139102919516317),(601,9445818456958303469725),(605,131956428636247),(623,138554573168781),(625,15436906723),(627,76170222351147474696445993),(628,487303126926414804873430394193598350737452),(630,46691283537456363934846613083904090148),(631,193522435891277),(632,13135667103081949831245),(645,123709756571796),(646,869299743725363362),(647,6752283039184582787217),(648,8892344059559383834786),(649,12282208403),(650,2398355975300804952081),(653,76473745654667421699965096),(655,13134545706772720951337),(667,136897721196568),(668,136895707930648),(673,567659611894114294978831787170373013356594),(675,855785096552194183),(677,4685936901221664555049),(678,138555311210682),(681,67798092026235779524462009069112770626),(689,13429734148748914294828),(690,1612345298225651719),(691,307042076661112988414421516332),(696,15101067328),(700,8412706209390170570900),(702,1121500773102297238),(710,84672462872628),(711,13503584177088541343790),(716,131957436039342),(717,131407076245678),(719,1711436585461579821),(723,35738288857110),(727,77380144862470413355810976),(730,16644251744),(733,153937466810393),(742,53171269930242354252782666467992838150),(745,1896082519909613618),(758,136905774579798),(785,391842307055493139),(805,7464738912279247243005853398540305),(808,136904230756376),(809,1751936540138848260),(812,7424248318089935559899494610419758),(813,14906410433264648798273),(814,162738928427044),(815,1823994134176776196),(816,1842008532686258180),(818,122416727221059599343558722),(819,153935184896025),(820,14352044320389790793794),(821,1126035161940942995),(823,3547445),(824,11364185256784979992626),(825,11437553313092724973609),(826,3547409),(827,1085494519158989007),(829,11437445232199360462895),(832,2941225),(834,3514649),(835,3547417),(837,3318043),(838,3350811),(839,3416349),(840,3514653),(841,3547421),(843,4169459609948045951024),(846,3252519),(847,14499438108649850052614),(848,1477358805372682244),(851,869295895434543239),(852,3481897),(854,3547433),(855,1783483730447679532),(856,14794766178158820032578),(857,1819512527466643500),(858,1842030525603495980),(859,14942340130748496445506),(862,8486069775291889557529),(864,2287643989510520619030),(865,3121461),(868,180324604747781),(871,4686022490505305563183),(874,3547447),(875,138551351435420),(876,3252549),(877,21542150164),(884,3547457),(887,3318085),(888,963850593599782998),(894,1481746407194722384),(895,9445818460808271995045),(896,4169459613248728383526),(898,8523251547150365327510),(900,14610298737421724516418),(901,1603336996103946245),(902,6247244621162274576897001472032774),(903,136354073264332),(904,563012082606710825),(905,193536058990669),(907,292768064196722724),(908,3449175),(909,38387453520379287135772694),(910,3514711),(911,14094753694022032171055),(914,12876304794493026664514),(921,3514721),(922,43985162936340),(924,828761848245551251),(926,3416421),(927,77378373754334915199254673),(928,8892344074404401520668),(931,1711436586065731685),(933,38387896273771049448300582),(934,3481959),(937,1333122118241820708),(939,2271899778577775274351287710793772),(943,1761304),(949,3481969),(950,828761849185247365),(953,1860053722890649650),(957,68009752068149049088393352),(958,950360688727080999),(959,70126146921143557438939268),(961,14020088513050473963612),(962,314468810091717037656616845356),(967,1724940787072729168),(968,15385147566807594008612),(969,1860043276791988246),(973,15100739608),(976,126450683093079),(979,8412152194057900466201),(980,4612172442925433020438),(981,896320790190014599),(984,136904230830166),(989,3800484190578844966950),(990,29139474292761),(993,180327491051588),(997,83018497179673),(1000,454892702174257177),(1001,968375085894385718),(1002,53332488618052),(1005,9076667380160534036646),(1007,115461875015701),(1010,487301963791058876397327453678848872620036),(1011,421971238626495623837783361260723659489286),(1014,2398355975300804935697),(1016,139101174489250),(1017,85768417239068),(1023,9335174030110970650808),(1028,21103644591356310488466182758950354988),(1030,4169401057655331823641),(1031,16644841496),(1032,1474612),(1033,208915598884971),(1036,43985162936342),(1044,3456759802610970293228846808983953707041439748),(1052,279253416017076246),(1054,4686036006804967432262),(1055,77380587629366377950445736),(1057,136349240836228),(1060,153933574250501),(1078,77380587593330983257620649),(1082,10330568524685056909337),(1086,876630),(1088,68625127698899583332016240310006505542),(1091,9076838540038198648975),(1098,9076653869361651949718),(1100,108313439240333),(1101,3383639),(1102,3383607),(1103,2924897),(1104,3416445),(1105,68727060832333),(1108,15237582624166085443646),(1109,1396149973036736534),(1110,3383679),(1111,3137917),(1112,3121521),(1113,37783433377478385121067088),(1114,1387137825643929625),(1115,31133049827252251557806100),(1116,981885336094474395),(1117,1000293939048362533337340125220),(1119,1153060609405583580),(1120,1612349146651205702),(1121,136350247157824),(1122,3121473),(1123,1157562001888608320),(1124,2271904730338006202848682145497134),(1126,8892371100950639263949),(1127,3210012722242485690388),(1128,4612122911576070422557),(1129,2629941),(1131,3137857),(1132,4686036006804967432230),(1133,2398355982998929981462),(1134,1108009767241474203),(1135,896320790189949063),(1136,596759340739570269703627743372),(1137,279807698323495988993156718633),(1138,4685765758937930792998),(1139,262470492037476332793191841836),(1140,896315842521899142),(1141,1333122117302255623),(1142,125358352932996),(1143,3416373),(1146,9187586566722411831477),(1147,9445854497302006636713),(1149,3383655),(1150,3948067158065498464297),(1151,76473450493253093336817872),(1152,83018497163289),(1154,38388006967746290789105712),(1155,7932928714644005372054),(1156,3210026236889792946201),(1158,37783433305389451108917273),(1159,169882936098908),(1160,1711437685778554909),(1161,176475173437460),(1162,11437553318590417354790),(1163,571992890495352870),(1164,572025878327337022),(1165,2531625),(1166,2629929),(1167,508945242477723665),(1168,25502392411),(1171,15237402456538739040278),(1172,3449161),(1173,28789907476),(1174,53332488618054),(1176,120960709066900),(1177,1121496924677243028),(1178,76171182117838041390874820),(1180,139100369043618),(1182,3449129),(1183,1337631219118637104),(1186,7895909108658213396501),(1187,563017030140919888),(1189,3800484172986658922532),(1191,828762948898160788),(1192,1044961022799282309),(1193,1441221704109449264),(1194,1396149973036736550),(1195,139099899183261),(1196,14942159953224739758086),(1198,9224412492627606724791),(1199,3121495),(1200,990907379897000083),(1201,15100870696),(1202,208915733127260),(1203,563009333559525456),(1204,153935184863237),(1205,508960090381361214),(1206,4612235510912603635741),(1207,175926222856209),(1208,292768064196722708),(1209,193521630584924),(1212,563017030878896190),(1213,563017030878896176),(1214,3800421130838347137049),(1215,571992890495377446),(1216,106114550349981),(1218,10537312390),(1219,131948912320599),(1220,14020088513050474045489),(1221,27649056790),(1222,1711436586065731629),(1223,21476286529),(1225,7674638256168252850309),(1226,623979815286658158755778363540),(1227,3514697),(1228,2695465),(1229,138555176222816),(1232,247727119113854998),(1233,35737349333014),(1234,9445602261634255175837),(1235,18791718937),(1236,1787965337157812228),(1237,27917492244),(1239,633901471333153050184327233708),(1241,55314776489015142755049622),(1242,9076816018191838306482),(1243,153941761531924),(1244,314470321470415540720478142508),(1245,16711139424),(1246,6715182353014013108249),(1247,180327491051590),(1250,42540407629094653310382290513947803805),(1251,99517480583325),(1253,79173293711441),(1254,4169459609949858037808),(1255,62128917282886),(1256,1157562001888608368),(1258,169328482099220),(1259,1333121018595975206),(1260,3800484180133618720804),(1262,3481929),(1263,2695449),(1264,22079021076),(1265,609124836751527081486377599138),(1266,508960088904638484),(1267,436899746758729748),(1268,9445602261634590720145),(1270,216195324652494870),(1271,74357719601440902302318798),(1272,153935319080967),(1273,3449113),(1274,2629913),(1275,292760365736050708),(1276,9187442420738211446838),(1280,117661570228358),(1281,14020097521898996146268),(1282,62870636653085369849487502),(1284,4685981958110806933526),(1286,1878069770264682516),(1287,1589839394112970772),(1290,105559626539072),(1291,508960088904638486),(1292,131955757547617),(1293,563012082338414621),(1294,72845455256526777952116878),(1295,117660629868608),(1297,15938558898965504843824),(1299,202863116886054),(1301,19931537428),(1302,216195324652494868),(1303,15237506057473788264470),(1304,1085473624947966109),(1305,180327490830353),(1306,8892267488468502978696),(1307,38387896273771052065546287),(1309,1117010917370028164),(1310,262472305979671133941301526556),(1311,360326454774513684),(1312,106115691200669),(1313,175929444278313),(1315,3023129),(1316,5679337152260212272467214726275078),(1317,572024230267854903),(1318,175926222888977),(1319,34156213174254881670037540),(1320,633883637574137181230851162269),(1321,633900564638585650286750335133),(1323,100617461989529),(1325,9076870067985173766183),(1327,1720444884831576111),(1328,1031425481885761669),(1332,636364051456563875070856011912),(1333,180327490813969),(1334,1022418282630906004),(1335,72846082535909922618753184),(1337,1130533264211607716),(1338,1612349146651090982),(1340,8560320695475333529748),(1341,869292045734486161),(1342,9076874545743393079471),(1343,9076626847213997645974),(1344,24763826246),(1345,4685981958110806671377),(1346,1612349146651205670),(1348,828761849185280148),(1349,13577375657532561612848),(1350,9076626847213796245567),(1351,828762948495474838),(1352,77378373727311667563593878),(1353,1612345298226176038),(1355,77379554359465331444252834),(1356,1121500773102297223),(1357,139101174349986),(1358,138550546129052),(1359,8560320695473185915013),(1360,1720444885033402430),(1361,18777495598732707710884520403124232238),(1362,633901773380099974109601497269),(1364,1396163717401862163),(1365,1396149973036507155),(1367,828762948495523990),(1368,106115690905654),(1369,71939646596699983966560281),(1370,19949194611138482535448580),(1371,6247616059698279057990599152410644),(1372,108313439338637),(1373,1711437685778686053),(1376,9445818439364708155549),(1377,4612235513111626752041),(1378,99135606872502593243889668),(1379,29058670640),(1380,1139543212379906212),(1383,9076667383459068944534),(1384,208915598639163),(1385,76471679358085550176387217),(1386,855785096551391255),(1387,180333128245335),(1388,120960708673605),(1389,136353871487108),(1394,391843407708061721),(1395,1612345298024325127),(1396,13577366650331427348521),(1397,196819494387791),(1398,8892344074404401520797),(1399,1603340847884836932),(1400,1711436586065633325),(1401,968378385771675814),(1402,175930383802427),(1403,1878069771338817604),(1406,180326417072145),(1407,1121528813735911607),(1408,1333088032240345093),(1409,609139043437913678975182946438),(1410,1333121018260430853),(1411,7932969250889076744342),(1412,1771072098453726347284),(1413,216195324518277140),(1414,120960708026389),(1415,1139528916379541661),(1416,38388006967749042118557776),(1417,1720444884026376251),(1418,8892262985418631422092),(1419,1085494518219399313),(1420,23689633814),(1422,14905446628855839596585),(1425,14610393321811267387458),(1426,238052790771771),(1427,18858123326),(1428,43985028718614),(1430,9335174032860353331369),(1431,180326685523973),(1432,7674638264415596716172),(1434,2150098843603716459575852614696964),(1435,14942434715138039316546),(1436,9335178533710866424028),(1437,8892267488468502978700),(1439,9445872513900143747292),(1440,1010196854899879905402200621122),(1441,58337681288823328673505421),(1442,1612350795918622799),(1444,120960977502356),(1445,1085494519158710445),(1446,118211594469559),(1448,1085497268072390820),(1449,9445854497302611009720),(1453,1121502422369714199),(1456,15089733919008555704326),(1457,9335174030110769250488),(1458,58337681288824978410782865),(1459,1603340847884836900),(1460,12617964804669589348377),(1462,16710893635),(1464,216195324518277142),(1465,932349588215693462),(1468,1031445275040972933),(1469,67),(1471,72846488539946319787450513),(1473,292768064330940438),(1474,1441187619047546897),(1475,540419908405385789073630399235132445892629),(1476,1108012516356276359),(1477,9335137996365948010660),(1478,14093884496544365289527),(1479,7896134314485085372558),(1480,104464343318551),(1483,11437553318590417354774),(1485,93696436884977388666396697),(1486,1657386792661819409),(1487,138554573168844),(1488,2695489),(1489,13577312605486631624745),(1490,72845344589573134576918664),(1492,463918594066292761),(1493,1117020816129425449),(1495,16711139352),(1496,855770251199127694),(1497,7932955736241568268438),(1498,9335174032860353724600),(1503,66498483964537087903039633),(1504,247727118241415188),(1507,71939646596776409890603142),(1508,1837528577592639554),(1509,2576128490155799620174094440783916),(1510,71335183677961894102401192),(1511,7932924204995788906641),(1513,1062977070777999524),(1514,123158187925568),(1515,886453927976544622506294968326),(1517,1121496924677243037),(1519,292768063391318033),(1522,828762948495548566),(1523,1603411766250586148),(1524,950360688592978068),(1525,9335097462319832539309),(1527,1657386792662081584),(1528,1585335794821365789),(1529,193520556802065),(1531,123615100264526885496700934),(1533,238718269987692566),(1534,138003474841748),(1535,2150158270771006118240176891420676),(1536,9335137996365679403184),(1537,1540287703248216083),(1538,986376289861664908),(1539,75264081708555524902273188),(1540,12953296948),(1542,13208440776058034995287),(1543,1612349146651205719),(1544,1261055728110739476),(1545,990910129280024709),(1546,38085074459999492914118722),(1547,1540287703248683030),(1548,6641530511650326749316),(1550,89471284000410158097547268),(1551,16644751457),(1553,15033639008),(1554,1657386790648406055),(1555,4685765758938132119574),(1556,59152937974807478921969944492704645156),(1557,314468809722782156182425813036),(1558,9335169500111050055701),(1559,124809335308436),(1560,16643702808),(1561,16710811672),(1562,704536),(1563,1139547611097129129),(1565,4237626170582651432904893260144566382616428548),(1567,1747451636101980164),(1568,8412679160296561352741),(1569,596759038545247553771170816135),(1571,136905774579814),(1572,262470492037476332790507159556),(1576,626465366845198967127106986009),(1577,169328750534676),(1578,1657386792662171727),(1579,153937466564615),(1580,990907379897245829),(1581,38388006967746290789048361),(1582,1616862093603905637),(1585,117661570228361),(1586,1333121018596032553),(1587,9076870068535266394247),(1588,11437445230550093045801),(1589,14093884498193834369086),(1590,14056981996249889415216),(1591,309519165997544756919495245870),(1592,1008911878170796096),(1594,846844681832268992830538719254),(1595,176477455179801),(1596,115457101795693092269465647),(1598,10773132750418941878293),(1599,2150190453584401461496005454520324),(1600,279807395833728110513388732462),(1601,10367565622014466637846),(1602,35737349333012),(1603,1387164214124494889),(1604,176474837819428),(1605,37783470270965980770877486),(1606,38388006967746292936613936),(1607,106114550349876),(1608,2150098843603716468584700197396484),(1610,2150158270771006118239077379776518),(1611,169328750534692),(1612,1396149973305188390),(1613,7674638256168252833927),(1614,2150098845719447346883892655210500),(1615,1333121019401314345),(1616,1720444884026400827),(1618,4169148829135479668753),(1619,15089828501747556081668),(1620,208915598770235),(1622,391843407708004377),(1623,1657386792661942317),(1624,14905541226988472623148),(1625,886420685468218481171663208511),(1626,1612356293946564646),(1627,1711436584052203597),(1628,15101247574),(1630,202317723459632),(1631,8296352310013454361379438493581316),(1632,89471357796394751702106118),(1633,1387137825308483604),(1634,1612349146651091027),(1635,11807303351597028188180),(1636,14905446623357811671084),(1637,508945242477740049),(1638,74356059178275094828253334),(1639,16980336797),(1640,1085469776657268881),(1641,14610330271413866733609),(1642,180325745983495),(1643,990910125454729349),(1644,421971238626555051005072979392653101989910),(1645,1031445275376517253),(1646,1387137825644060713),(1647,124826092322162295106363431),(1648,131957436039359),(1649,855785096552431751),(1650,13577312604387119996969),(1651,14905446628856175190060),(1652,2150173129678328833665704181293100),(1653,175930383802423),(1654,614090803742624650714901151877),(1655,13577312605486631723077),(1656,886453927976544622506294968343),(1657,59243416400319521383055493),(1659,1878069770264682532),(1661,9076626847213997441172),(1663,58336648262148001348288648),(1664,1085469776657326242),(1665,105015642783906),(1666,1387164214124494893),(1667,13577312601638340788271),(1669,1135044003818864727),(1670,1035951066040688711),(1672,1008906931979452512),(1673,14093884496544566591535),(1674,4685864843627626668057),(1675,1022627332297936452745198632966),(1676,72846082535910472508784797),(1677,1044962114592628775),(1679,391843407707971604),(1681,136351724003460),(1683,75264524430412744175698053),(1685,3062955848824366547401274967998489),(1686,6267579042081335271672296522653740),(1687,74357830281905344559308966),(1688,1117016417277452433),(1689,1116984526607818884),(1690,9335178533710396661980),(1694,13208377720165357772847),(1695,21104030004188964766217775932282191918),(1696,14093884496541143916583),(1698,74961001793504165493973142),(1699,9150657044827889516646),(1700,4169256928720676110353),(1701,10331284667953034207257),(1702,13208440776058035019863),(1703,1008906380612657206),(1705,57732997049617275705114760),(1706,169876224393236),(1708,13208332681419566661655),(1709,1585329197751697425),(1710,633900262407274882162256085149),(1711,508942494772437014),(1712,1040432131183337622),(1713,35738288857108),(1715,8412706204991989383300),(1716,136901412184118),(1719,950363987329343654),(1720,136354475270231),(1724,596757225156310956348273868950),(1725,15053115181229295722562),(1726,4685981958110806810641),(1727,1914091971422199856),(1728,2695441),(1730,77380587377133459648823441),(1731,837764099563708551),(1732,29140413816857),(1733,1540287703248429078),(1734,9445818463007429484711),(1736,2576128492271345972481354520256516),(1737,37783433282871452972195881),(1738,6752283039184784113806),(1740,1139543209829343394),(1741,2150158270771006118239079124811820),(1742,72845455396146612939227281),(1746,74357719601440902302277839),(1748,1130507972356915350),(1749,122113314269300151913152556),(1750,508942494772437012),(1751,197369115754501),(1752,193520556679197),(1753,1441221704109383721),(1754,11363433067675876753413),(1755,1153045214430625949),(1756,9445746396615620690065),(1757,15089945617330784911409),(1759,1022421581367271574),(1760,1126020867820241083),(1761,100615448461438),(1762,74355690216365974753656982),(1763,3800421121490753363990),(1764,29139474259988),(1765,454892702174224404),(1767,1843326),(1769,9150611910414787878932),(1770,2150175605558518093897895155974188),(1772,136901412257846),(1773,1585335795895246877),(1774,136899398918168),(1775,126457864577158),(1778,14906410433264178700332),(1779,314468810091717037657086746668),(1780,136904499298400),(1787,136902083346496),(1789,123157516836918),(1790,14906410425567597305911),(1791,20736843796),(1793,175926222889001),(1794,1720444884026351671),(1797,6490650879657268016648745269076023),(1799,1044961022799651021),(1800,180326819881028),(1801,1153045214430625937),(1803,124825649622825273462874167),(1804,10884840047670129270790),(1805,1333127614860394513),(1806,122414069804511934699216919),(1807,141304224686144),(1808,126458870415447),(1810,32704555895081563765100676978835830029307414200324),(1811,175929444278289),(1812,292768064330965014),(1813,74357793388417197140459718),(1814,869283799061635215),(1815,2150175605558739445819580415852588),(1817,1540298698364862486),(1821,20771337599841348607198328976205774877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732400 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ba0adc669187d 0x2d40d74161815a 0x3740a7899a835f 0xb544cd40dd801a) (w 0xfa0a7c03f001a 0x7e430d41df8986 0x22d466e809c83c7 0xf9c4b2409d84fa)) (q (w 0x85445088c90c36 0x71c36684c70992 0x2dec4138c271736 0xfa0e3c60501b2) (w 0x7ae01982e7054e 0x27142708d2f1301 0x1f1c0f582bb0312 0x71c321860117f6))) (q (q (w 0x4413e84ff08e6 0x37401980d9001a 0x40ef810305ce 0x11842f58151029e) (w 0x77c06e8337007e 0x14a419b400d8002 0x40ef80dd001a 0x3617688108003)) (q (w 0x25ea008c8af1575 0x30439c40338c0a 0xd04714403f85da 0x53e2ab8bca81bb) (w 0x54613e834112e1 0x91c2aa8163149d 0x77e6688992838f 0x1aba0f5c44d1b81)))) (q (q (q (w 0xbac40841f98c1a 0x2f3437f84f683ff 0x45a9852f0bae 0x8b624b8946840b) (w 0x2042148c0c71825 0x2dc07c4017802e 0xb1e6cc8370854f 0x4d4602831f00dd)) (q (w 0x1146ef406f8792 0x102c0328a05011a 0xe3c6028578811b 0x914030893119b6) (w 0x248407042458266 0x9fc1098e2e81c3 0x331c246835f06c6 0x23bc50686e70532))) (q (q (w 0x204216ac67f0d0a 0x47c09742e78afa 0x124c506411f8262 0x2042175c67f05aa) (w 0xb5407e428b8516 0x331c6cd829885ab 0xbb61af83630426 0xbce1af89270dbd)) (q (w 0xc162c38a5f0b51 0x204218dc0b5198d 0x5bc4084325864a 0xa4e14a829282df) (w 0x2042157c2af1021 0xb7c4084329912a 0xc36186881085bf 0x204218cc3191021))))) (q (q (q (q (w 0xaa440840c18182 0x32e06588108553 0x2042155c2ab1021 0x5d440842e985d2) (w 0xb6e16d881082eb 0x204216ec2dd1021 0xa5419a4287850e 0xcb614a832c866b)) (q (w 0x2042152c2a51021 0xc4c40842898512 0xc5618a88108627 0x20420bbc1771021) (w 0x5fc408417b82f6 0xbe614a82f882ff 0x60217ac29505e9 0xa541984181852a))) (q (q (w 0xcbe14a832e8663 0x2042156c2ad1021 0x23dc4084327864e 0xdce67d8810867f) (w 0x20421bcc9c71021 0xc2440843919266 0xf3654488108613 0x20421ebc9951021)) (q (w 0x29fc408440d9272 0x129e5368810893b 0x204225ac2951539 0x2b3c40840bd817a) (w 0x1496583881089d7 0x2042294c9e91021 0x1db4408452d9532 0x146e14a851a8a93)))) (q (q (q (w 0x20422adc94f1021 0x23a4408457997b6 0x15f662c88108af7 0x20422c3ca6f1021) (w 0xa5405445ad97d6 0x28e14a80a28153 0x20422d8caa51021 0xf7c40845b39a96)) (q (w 0x1446288881087bf 0x3062090c2950241 0x4c40845b9852a 0x143628688108027) (w 0x2042066c2950199 0x278c40845c994c2 0x17ee48388108bd7 0x20422fecb0f1021))) (q (q (w 0x295c408460797d2 0x185647a88108c23 0x2aa312ca691021 0x2d2c40840ab852a) (w 0xa8e15188108cab 0x81201fc03f1021 0xe7432f4205852a 0x322c2d086b3077e)) (q (w 0xa5630e86210c12 0xefa1ceca911301 0x1bc22d0c1c314b6 0x239a32bc0eb01ca) (w 0x1f12331c75706ca 0x52336c8b51582 0x13e2352c4a9096e 0x2b461781570bfe)))))) (q (q (q (q (q (w 0x17fe13e89d5052e 0x3242365c9e10f85 0x1b4e13e82bb0ce6 0x1b7636286a90ea5) (w 0x216c375c3450fcd 0xc8c4a282988deb 0x3cc36688ef0def 0xd644fc81ff04fa)) (q (w 0xc8c4a2829e8dff 0x25541a287e701e6 0x20dc42880d110b6 0x9f437f82bb01aa) (w 0xbbc3fc819103fe 0xd644fc8001109e 0x34406a87e70dba 0x1bfc4aa82bb068a))) (q (q (w 0x9f441b885110b6 0xd644fc819103fe 0x442782ef0ff2 0xbbc36e87f88dff) (w 0xd644fc8001109e 0xaec06880d50dea 0x214435f889d12aa 0x6440ff827d106e)) (q (w 0xbbc3fc835913f2 0x216a36ec001109e 0x214410986af068a 0x1b7417787f919ba) (w 0xd644fc81ff04fa 0x14142e3861a8e0f 0x170c2e2857f0a9e 0x1fe432181910822)))) (q (q (q (w 0x2164000884f05de 0x14bc1ac89f90dfe 0x1d3436688a110aa 0x11fc30f47158da2) (w 0x1abc2c7860905fe 0x13e426d8505042a 0xefc1c183e50736 0x27743a687150782)) (q (w 0x31a436686d11142 0x1a243aa875d0e0e 0x21440ab815d029a 0x213c66e8191106e) (w 0x34417787f90002 0x1bfc42c86dd116a 0xd644fc81ff04fa 0x8d442a852f09ca))) (q (q (w 0x227447d8e2487cb 0x1d4c14d86a3016e 0x20dc42883e5192e 0x7fc13e86dd19ba) (w 0x442782ef0ff2 0xf961ac89f901a2 0x27e413e86dd052d 0x1bd414bc1ff06b2)) (q (w 0x70c351889d12aa 0x64441b885107ca 0x1fe4000884f03fe 0x27e406a80d105de) (w 0x2dc41443e586b2 0x19cc37583450536 0x3440c8827d12aa 0x6fc351447f81aa))))) (q (q (q (q (w 0x213462089d7192e 0x1fe413e8cdd0322 0xf940c889a0837f 0xd644fc86dd037e) (w 0x1fe40ff8001109e 0x122c2ff41bf85de 0x1f0c11c8383052a 0x228435489dd0386)) (q (w 0x20dc42886cd0da2 0x213c13e8cdd0322 0xa5605880b70002 0xa5415d847f10b5) (w 0x33740c8883710a2 0x9f437f88590dba 0x6fc1ac89f903fe 0xbbc3fc8001109e))) (q (q (w 0x70c2c2893e852b 0x27521f2ccd30d5e 0x1b74239884b052a 0xa560ff835913f2) (w 0x310223fc0b71b69 0x7fc1778297052a 0xa5e07986f6852b 0x5644aa83450da5)) (q (w 0x32943ce450582ba 0x3cc09a8139128a 0x1616000884f0322 0x105c63784931165) (w 0x12fc26286b511ce 0x16043a586cf068a 0x2164425885b0c0a 0x20dc42886390c8a)))) (q (q (q (w 0x442781590322 0x1bdc6358858882f 0x70c11a83710672 0x1b4436a86a90f32) (w 0x3cc41b88510a0a 0x4427819104fa 0x216c14a84170b0a 0x2154321866c882f)) (q (w 0xa543ec84170b0b 0x1f642c2441784fa 0xa5a2c2c27d052a 0x22745c3429784fa) (w 0x1d4c21086a307ca 0x20dc42884731096 0xa6c000884f0322 0x105c2c28cdd192e))) (q (q (w 0x7dc3c243e584fa 0x168c2d48e051b62 0x22b43b582190e66 0x1b1c210889d11f6) (w 0xa5c42586bf0d8a 0x9f441b885108e6 0x442785ed0b02 0x1aa428287528433)) (q (w 0xf9435f86c5113a 0x213c41b88510322 0x8643e242978002 0x105e13e8d888433) (w 0x21543218ac10f8a 0x10e2282c2950fb2 0x1f6414b87f90bee 0x243214bc5ed052a))))))) (q (q (q (q (q (q (w 0xa5c10c44398c0a 0x1f1421c88590a0a 0xb042f6827d052e 0x65411e88e48433) (w 0x2dc1c386ca832b 0x2aac702882911ce 0x131413e889d115a 0xd7a14bc581097e)) (q (w 0x1a5c12382970dbe 0x9f41a08581032a 0x96e12d8c8e832b 0xd8214bc4a709f1) (w 0x10ea039c08900e6 0x12ca044c8ef1142 0x840b4443b826e 0x22843c8827715a2))) (q (q (w 0x12343ab41698aa2 0x187430d84c50926 0x176c15742778c0a 0x2e0c2e58a4a8a0b) (w 0xbc43d645858682 0x26643504295852a 0x1bbc32f83a311d6 0x120c45d8c8885e3)) (q (w 0x372405b80b105e2 0x1b84450827685e3 0x186c1f3856284ef 0x1ccc33245638c3a) (w 0x158c3c3878b1252 0x120c57a86b50eb2 0xbc40ac82771b66 0x6444bf42778c0a)))) (q (q (q (w 0x159434088ea85e3 0x3ec4b480b101be 0x9dc0af84ed1b92 0x20dc42884e705e2) (w 0x131447342f18c2e 0x213c000885689cf 0x18f43f882c689db 0x460088c6a858f)) (q (w 0x158e0c883410e95 0x159642b80f31865 0x1a5a2fbc0f31869 0x30cc42b45ff849e) (w 0x187e2c08ba28c13 0xd7c6d98e031011 0x19961c9857c8c7b 0x2832336c2391a0d))) (q (q (w 0x11240054689892e 0x134027400b8896 0x15b40bd84fc809f 0x6240c88d4682f7) (w 0x143411082cc8d97 0x7bc05780fc8d9f 0x2d82368c9f303df 0x944369c0fd18ae)) (q (w 0x1b566918dbe84a3 0x23bc08b801b053d 0x11bc401401b8d1e 0x34b43c6898c8dbb) (w 0xefa375c6050cde 0x1b7416446ef9742 0x1032164c9630ff6 0x1bd616f86dd893a))))) (q (q (q (q (w 0x384a37fc635107d 0x84465a4707886e 0x87c274421194be 0x3861fe80e0843f) (w 0xe7c26c8411147d 0x215c06c80a910ee 0x11b431f84af08ea 0x11cc616813d08e6)) (q (w 0x3e2274c4750f36 0x369238aca2f0cfa 0x13a418e4723880a 0xd7c1a08dce89d3) (w 0x13a42b8879b18ee 0x262a2b8c4751972 0xe7c4488341124e 0x110c60b472981b2))) (q (q (w 0x36e5bd80db056a 0xad606c85810e35 0x22744568d4112a9 0x197c2414443868e) (w 0x14c421471b92d2 0x91239cc2c900aa 0x354c1674245818e 0x1d6621483be8eab)) (q (w 0x3c40d583571765 0x34406a86528ebb 0x15242e4853c8ca7 0x41c7857d0bce) (w 0x24c41e280051606 0xe3c2be85e30bb2 0x1a04573438f8196 0x20dc15880df11d6)))) (q (q (q (w 0x2134000884f09ba 0x31046e480b1016e 0x1eb429787a70372 0x1a06239884b0aca) (w 0x20523b6c03d01bd 0x6e4620894b0d02 0x2134239884b0f4e 0x213c2b287ad0a5e)) (q (w 0x31fc06146818002 0x2dc407d823f0cfe 0x372405b86810482 0x4427883710a2) (w 0x14bc3d38c41109a 0x1eb4239884b0372 0x2dc6e440c38aca 0x15946e487ac8483))) (q (q (w 0x1ab4475871a8d03 0x66a3bac6e90d0e 0x147c5b383830a9e 0x310442d87750e8a) (w 0x251425c851b109a 0x20dc42880ad0162 0x6e43d68001109e 0x66e34085650c6a)) (q (w 0x146e2b48bd30dfd 0x6e40cd81571882 0x146c3d3419b8186 0x11cc42585650f5a) (w 0x146e061819b0372 0x1f1228fca2b0ea5 0x1b944f884b90b9a 0x147c35586a90d0a)))))) (q (q (q (q (q (w 0x205428d81570ea6 0x66c3d383090dfe 0x20dc42881b90186 0x1eb431a8001109e) (w 0x30e239884b0aca 0x2cc0cdcbff01f5 0x24ac25f8db115d6 0x1b9c47d89f30e66)) (q (w 0x137467586df0dc6 0x6f42f6884d0f8a 0x20dc428833f02ee 0x14d4239884b0c6a) (w 0x30dc40a8001109e 0x15943d680c30592 0x216c1a087168a37 0xb2461b881504fa))) (q (q (w 0x146e0ab851b0186 0xdde59f837710d9 0x23bc3708ceb10b5 0x30c1648c37102a) (w 0x9f428fc9450532 0x12e42b28c37102a 0xcfa2e6c0c30592 0x116c2e6800d0a0a)) (q (w 0x30c16485350c6a 0x684378445b8a36 0x176c680854903aa 0xcfc01f8315081a) (w 0x14d431a87d9001a 0x359c6938956807f 0x245c05689450312 0x17b445f856f02a2)))) (q (q (q (w 0x1f645da8b630bb2 0x9f42b285350c6a 0x205428d845b007e 0x17e406182c9186e) (w 0x58c0fc8772867f 0xd7c38b814d0dbe 0xce442d81639706 0x68404085950466)) (q (w 0x10fc225837f0016 0x7b410782590146 0x138c3ec883710a2 0x8c000884f09ba) (w 0x30dc40a827d109a 0x15943d6851b007e 0xb2419f814b0ade 0x116c31a862f0186))) (q (q (w 0x1f644ab851e8103 0x30dc40a827d0aca 0x30c164851b007e 0x216c1a081628147) (w 0x1c14985e9087e 0x28c0f6820f0102 0x1374271883710a2 0x21340118001109e)) (q (w 0x30dc40a827d067e 0x30c164851b007e 0x1112003c5650f5a 0x1b7c0018773097e) (w 0xd045c1835f01a2 0x8c003860310b6 0x65c41b884d09ba 0x15943d68001109e))))) (q (q (q (q (w 0xfc13e84731096 0xb2461b88150a36 0x18d422d83770186 0x3722001c0c30592) (w 0x86440a40079882 0x25140038c37165a 0x6fc5b1831d0646 0x1eb42ce8003104a)) (q (w 0x86418e403f8aca 0x6fc61b8b2d102a 0xc41285650f5a 0x81400340818b3a) (w 0x18d418e862d128a 0x16740018825037e 0x15943d68081007e 0x16a2001c03f0972))) (q (q (w 0x93421380fd148e 0x16041a6873f0f3a 0x15943d687d910b6 0x4427800310aa) (w 0xc444a282950c72 0x15944258321063a 0x1e65c83230592 0x4fc51186e91485)) (q (w 0x216c2c0824b0842 0x21541648001109e 0x1e00388250006 0x3f42808d7f0d05) (w 0xfe12589e5145a 0x301a003c0070581 0x32040c4884d02ee 0x2c4c10885a3196a)))) (q (q (q (w 0x23ec456876b0c66 0x12fc3958731046a 0xfec2108973139a 0x20dc23981671096) (w 0xc42a885b0b02 0x1c0068001109e 0x1dc2040c3390916 0x212c21085a307c2)) (q (w 0x18bc412854f08e6 0x216c2c08081063a 0x4427800310aa 0xd7c41240818672) (w 0x18cc3cc86e9063a 0xc42a885b0b02 0x180c19c8001109e 0x67c20640818102))) (q (q (w 0x342f78287059e 0x131424a8aa28147 0x182c306896b0d2e 0x20941078a4b0682) (w 0x20dc428831d081a 0x20405188150b02 0x6f43e2885b0fb2 0xc42a8001109e)) (q (w 0x20600384731096 0xb9a051c78f0c65 0x340c061c52d05b2 0x1d9c20f88e681a3) (w 0x30a4527873d048e 0x12fc58984c51902 0x6720a5c4dd0b02 0x108434b83a9048e)))))))) (q (q (q (q (q (q (q (w 0x235c0a541639902 0x12720a5c34106be 0x52c40a85ef0cae 0x21440ab8177109a) (w 0x216c000884f106e 0x83c4258825001a 0x67629984f68297 0x13140ce81631099)) (q (w 0xd04525860b0c1a 0x21441c884a7102a 0x44278581106e 0x5d40a5419d801a) (w 0x183426281628297 0x16041a08a4b0c16 0x14cc22e84fc82c7 0x20dc4288163109a))) (q (q (w 0x52c0ce8001109e 0x18a43ec840d041e 0x18e441286371096 0x2154003885b0102) (w 0x9c3aa41638006 0x20542f7819f01a2 0x52c0ce82a502c6 0x18a4193840d041e)) (q (w 0x18e431b88251096 0x21543ec800d0102 0x20642d80070006 0x1b9c39b8db1045d) (w 0x214407e86850d0e 0x15943d680b5106e 0x21440ca40d190aa 0x2154000884f106e)))) (q (q (q (w 0x1eb4040885b0006 0xd2422f414b8aca 0x195c21084b9018e 0xd5c5f28d6f019e) (w 0x52c40a82e5033e 0x1f6406887c512ae 0xc42a85650f5a 0x1e040885b000e)) (q (w 0x1314473827f0ded 0x168c25f8db103ee 0x23bc3b5873717de 0x214433f86830d0e) (w 0x20442d8581106e 0x1f143ec8a9b041e 0x213c00388250646 0x215421085650002))) (q (q (w 0x1f1404086670006 0x1eb400388250646 0xb22001c2c10aca 0x5dc164400783ba) (w 0x3461a585248103 0x17da0a5c18b11b5 0x58e43388910986 0x217c3cf824d1505)) (q (w 0x58a0bbc86510d6 0x21720b1c47508ee 0x1914435419d95fe 0x7762b685c0837f) (w 0x31d20ecc1d90591 0x145c28c83970312 0x87c63541f981b2 0x23ec4568ca9131a))))) (q (q (q (q (w 0x12343b387651142 0x137458885a30926 0x160421086050aa2 0x155c2498b10840b) (w 0x87e1d580148433 0x2bac26884bf093d 0x1374333842309e2 0xa4e000887a849b)) (q (w 0x7aa054c0f30151 0x3bc32b41eb8c26 0xb662a28812854b 0x36e2188c3c51199) (w 0x190c52943218276 0xd2614385ea867f 0x77a1bbc5931885 0x162c51b40098012))) (q (q (w 0xea629f875683bf 0x84220fca411685 0x2e400d4211842a 0x2e6604825a8037) (w 0x1c7a094c3550251 0xdbc31242158c0a 0xd5609c8cfe84b7 0x27121b7c13916c9)) (q (w 0x924228436b86d6 0x111629a82c8884f 0xb22130c2610591 0x994164426384c6) (w 0x5c60b882c884cb 0xb220b7c16f0591 0x9b4164425584aa 0x9be13782c884db)))) (q (q (q (w 0xb22228c5330591 0x149c164445b8a62 0x13c629582c8893b 0xb22172c2e50591) (w 0xb8416442ef85de 0xba617482c885c3 0xb22138c2710591 0x95c164425984b2)) (q (w 0x7360e682c884af 0xb2202ac0550591 0x5d4164405380a6 0xb6e16d82c882eb) (w 0xb220e7c1cf0591 0x684164419f833e 0x68e0d182c88343 0xb220d4c1a90591))) (q (q (w 0x5cc16441a7834e 0x5e60bc82c882e7 0xb220e8c1d10591 0x3416441a5834a) (w 0x7560ea82c8801b 0xb220e9c1d30591 0x6e40d941d783ae 0x6d60dc81b48367)) (q (w 0x6020c2c1b90309 0x6e417b41818372 0xbde0dc853c8593 0x16228dc1b90a75) (w 0x6e417c40598372 0x6e60dc82f485f3 0x13aa17ac59d0c95 0x20427c44eb8a1a)))))) (q (q (q (q (q (w 0x13e410381808a3f 0x69c28e452589ea 0x33dc3ef829e8a3b 0x122c2e586708a4f) (w 0x13ec2a786210c36 0x149e450852702ae 0x1472295c45b0a3d 0xec61d451d8be6)) (q (w 0x275c1b28c65192e 0xb84166403b82be 0xb340cf898086cb 0xb8407783510fa6) (w 0xb841b845318562 0x29346f2453384de 0x111417786008a6b 0x15844b3453b8c86))) (q (q (w 0x75229ec4190926 0x6242de89af040e 0x8342e042078afe 0x69c27881d6841b) (w 0x9940b981d68a7f 0x152670c8cf08a8b 0xb3433581a507a5 0x15be17285ef1b7e)) (q (w 0x1ed43e680b51781 0x16fe22d85be8b53 0x239a2e5c0791761 0x124c26284cf060a) (w 0x162446043058c0a 0x99412c81f08b13 0x280402687048b9b 0x13628e834b05c2)))) (q (q (q (w 0x17a60568dc90f69 0x9bc323845b0b89 0x17b660688908bd7 0x1d4433780ad053d) (w 0x17e626d88570bda 0x2f2c40f82e10da9 0x1e5c1a6898d1542 0x131c3a4874d1142)) (q (w 0x181460685810992 0x21fc31f888f1122 0x136c43b88410fd6 0x182e51987a28c07) (w 0x742fcc5f9185d 0x11b443b83c9078a 0x17ac44484ad071a 0x183623983f707de))) (q (q (w 0x12b41c6846d0bf1 0xfdc1f785eb1112 0x5cc54b45f988e6 0x17e427d81cf039a) (w 0xfdc1c688770fd6 0x25820e7c60d08e6 0xc0c1e9812b0896 0x19c3bd833500ea)) (q (w 0xc0e1f7838d095a 0x10940918b911411 0xd3418187a300da 0x33b40e681d102e6) (w 0x18fc30687eb09f6 0xfbc2f5888909ae 0x11b442b887707ee 0x11cc0e78891071a))))) (q (q (q (q (w 0x74621287a2839b 0x180c4cb80690c15 0x30bc606802d0e9e 0x73c44881cd09b6) (w 0x215c43b839f07b2 0x2224256838d08da 0x11cc1fb83ef0bd6 0xb841a88dbe839b)) (q (w 0x109451f80d9103e 0x1ac03485b90f46 0x1ae01680ad0f6a 0x265c305814509b1) (w 0x1ac30185ed0e9e 0x13ec26d8c2f005a 0x17ac44481cd02ae 0x11d41ec83f707de))) (q (q (w 0x11b442b8877073e 0x1ae23984ad071a 0x27c3f5834d0255 0x112c22f809f8142) (w 0x154029857707a6 0x9b4219809707f2 0x11cc256838d028a 0x131c108833a8143)) (q (w 0x22443028a830992 0xf642a78573111e 0x207a0e6c84110fe 0x33c06c818906ca) (w 0xe7c2c08a090a12 0x73e1a6889110ee 0xc0e47d84250fd6 0x5cc27d84db0bd9)))) (q (q (q (w 0x1be447d83030aee 0x1e8c43b839f0c16 0x10c42b585ea8607 0x1dc029877a866b) (w 0x30412a806d07a6 0xc642e48c8f1812 0xba427d85e5094e 0x12b41fc806b0102)) (q (w 0x1ae23987eb071a 0xf240358d310605 0x11b442b84750f6a 0x11cc19a8889071a) (w 0x1be447d81ce80d7 0x1fac3d1860b084a 0x15dc0508877073e 0x2224035857309be))) (q (q (w 0x1ed42368857066a 0x6d2035c47308ea 0x2a3c09786cf00ea 0xa1c11085c91a46) (w 0x1ed45d4881f0fd6 0x514239887708ea 0x51404f83d28143 0x73e53d8c9a813f)) (q (w 0x1494617809f019a 0x29e204fc1450fd6 0x186a013c029004e 0x160430285a51162) (w 0x9c04b82351122 0x223c0a280a1013e 0x207c3f5834b0586 0x21dc23a87b51752))))))) (q (q (q (q (q (q (w 0xa6239846d10ae 0x228447d88ad0399 0x1e8c30586fb0df2 0x15dc444851b0052) (w 0x153c2b583ed09be 0x2ea440f82c3073e 0x21dc23a87b500d6 0x12b41c6846d10ae)) (q (w 0x55c70d402988e6 0x146c38184fd0d5a 0x27e3d1859d0c16 0xbc0c08c0900d9) (w 0xb4092806c805f 0x82401784fb185e 0x27c444843107f2 0x215c43b806b073e))) (q (q (w 0x11cc256838d08da 0x12d40da402f8052 0x161c2dc80cd05ae 0x146c2eb85e5185e) (w 0x11cc23a84fd09f6 0x282036c1450586 0x1a41a5806d0302 0x10cc03183f900ce)) (q (w 0x2ea440f8029005e 0x11b442b87eb00d6 0x11d43da84ad071a 0x2c2a014c47310ee) (w 0x146c125801d02c2 0xe341e483c51112 0x12441fe8758805f 0x1a3c4ee811d077e)))) (q (q (q (w 0xe7c07e867f0d06 0x33c0c48dc480d7 0x1a1c35680fb0382 0x198437986a10e06) (w 0xe403580b3015e 0x1764225837f111e 0xab45fe845f1672 0x604143802f0b3a)) (q (w 0x139426683d902ae 0xe7c42087eb10fe 0x2ea440f80291062 0x215c43b84750f6a) (w 0x11cc256838d08da 0x2b4035888e805f 0x146c6178b390b3a 0xbc27e84fb14e6))) (q (q (w 0x16c03380690f9a 0x13341ec806307f2 0x215c43b884110fe 0x1ed4256838d08da) (w 0x10cc043847308ea 0x64c0108ac4805f 0x24f460181c3038a 0x18e708839f0e32)) (q (w 0x222443b8a8b1121 0x18e494806280d7 0x92c031876900d5 0xbc2a7856b1112) (w 0xa4418884109ca 0x215c43b84750f6a 0x25ba017c47308da 0x1ae12480630dc6))))) (q (q (q (q (w 0x2104272802f0f46 0x215c43b84750f6a 0x11cc014883108da 0x55c2f48080805f) (w 0x116c00e84fd185e 0x11d41e483c50ad6 0xbc23984ad071a 0x8f417e8a4880db)) (q (w 0xd8c1af80d7048e 0x1b843e680f7022e 0x23bc03386850d22 0x247c14f87a30d8e) (w 0xe7c3da884110fe 0x2e84713408780b6 0x19c04fc7a30c16 0x20404380b50f9a))) (q (q (w 0x21e1cf87b502ae 0x27cc07b8c110a91 0xe7c36f86e311f6 0x207c16d82d08143) (w 0x17942eb80cf01b2 0x28bc7198988822f 0x19fc33e88a11136 0xd7c19c811701ee)) (q (w 0xf4c01c80a106c6 0x136c1cf88410182 0x19c3e68331015a 0x2b4016891f0f46) (w 0x1ed404384fb185e 0x215c43b839f08ea 0x1b4444802f1062 0xa4256838d08da)))) (q (q (q (w 0x1ca016c473111e 0x1c0c06786e90cea 0x1e8c305824f1032 0xbe20884d51a62) (w 0x3f433f868f0231 0x340c059812b01fe 0x19c034813b0f9a 0x33c6538d7d0f46)) (q (w 0x131c1e1805b0fd6 0xf64420887f0992 0x1b7c32d405b8f6a 0x126c02d8a2f00d3) (w 0x207c35b86690e42 0xad42c084c9098e 0xfe401686171122 0x210443f84cd07b2))) (q (q (w 0x20c40368889005e 0x1ed443b839f0052 0xe34236885708ea 0xb61e48473095a) (w 0xcca017caf51855 0x10040f2805b85f6 0xd7c123823d005e 0x1e1c374892906c6)) (q (w 0x210443f878d0f02 0x2a042d1402f9062 0x16c47383a5082a 0x21fc1b18247047a) (w 0x315202dc8311082 0x2cc35040738b06 0x1cc38486d901fa 0x1b9449489f30ed6)))))) (q (q (q (q (q (w 0x21fc272805b0dc6 0x12443e6839f1082 0x223c3e6802f0c42 0x16e23e8620805f) (w 0x182c40f80cf0a1d 0x226c4948b69182e 0x110402d87810f0e 0xe7c23a87b50fd6)) (q (w 0x16e239846d10ae 0x1b6407e86c90d41 0x24a43b580730e12 0x1e343c387890d0e) (w 0x28f43104087873e 0x13341df84150143 0x45e08a884110fe 0x21fc26680730141))) (q (q (w 0x45a039c1151082 0x21c03987691252 0x1394266802f00b6 0x11d43da884110fe) (w 0x223c2368857073e 0x95c598402f88e6 0x15cc2bb802e80b7 0x21dc1ec802d0a9e)) (q (w 0xa4239806d1112 0xb669182cc8053 0x93c019402f834a 0x12404887a31122) (w 0xf1428e8a01008a 0xce24e888909c2 0x347c2d480ad0155 0x1b61ac87b501b2)))) (q (q (q (w 0x17cc019822713dd 0x15dc447806d103e 0x147c2a7857309be 0xf1424e801d1c1e) (w 0x12b423684e110ae 0x11d401483c90622 0x70a019c38d08e6 0x24f440f85270efa)) (q (w 0x1b8c06780d911de 0x223c5218d5f0dc2 0xd6427082f90152 0x268a036c24b0f6a) (w 0x4c039c81f01b2 0x215c019824b00da 0x11d43da838d08da 0xf2401483111112))) (q (q (w 0x3814615403388e6 0xe5c290857f1122 0x6242ec843f08ce 0x70422f824300db) (w 0x21fc0ab82ad16e2 0x19f4456889b1082 0x36407d86830d52 0x1dc1c78058810f)) (q (w 0x13ec26f80970126 0x323c133820f010e 0x13843f583d9061a 0xcc418814509d2) (w 0x1dac17a87a30866 0x1aa41e483111112 0x36407d868313ba 0x215c0148013103e))))) (q (q (q (q (w 0x1ed4256838d08da 0x148203bc47308ea 0x176463182310456 0xda422f80970126) (w 0x13ec26f82a9191e 0x13a427087eb078a 0x10cc0198831028a 0x22243b582f50f46)) (q (w 0x277435483c90622 0x207c06c80fb0d06 0x11b442b80290026 0x11d43da84ad071a) (w 0x1b2043c07708e6 0x70422f82430472 0x21c0ab82ab16e2 0x210443f83d900ee))) (q (q (w 0xf24188888909c2 0x1aa433e88ad1136 0x207c06c80fb0d06 0x11b442b80290026) (w 0x11d43da84ad071a 0xd14448406d88e6 0x23bc44e809d1156 0x36407d867f0cfa)) (q (w 0x1de3da885710fe 0xd442a6830b0255 0x4245df8128810f 0x115c51680b50f9a) (w 0xf1417d895d19a6 0x5f2050c5f310fe 0x26a405081f10aee 0x6c40d683d30032)))) (q (q (q (w 0x21043f5838d0312 0x19ac1e483111112 0x149a050c4e10be6 0x2b407e867f11de) (w 0x28416b85e708be 0x34c4618351010e 0x138426680cf01ae 0x20c403b881f0be6)) (q (w 0x1b4054888f0066 0x11b442b84750f6a 0xf2401484ad071a 0x118c350407788e6) (w 0x1b64477847f0a86 0x85c4f640878e12 0x9fc3598d130426 0x263426386b7010e))) (q (q (w 0x1a0c45088ad13ba 0x1dc07d867f0cfa 0xf6444886050992 0x13fc420887f09ca) (w 0x223c1e483111112 0x215c23a87b50152 0x1b4239802908da 0x134572881e80db)) (q (w 0x147c27c857702ae 0x20c4036849d003a 0x215c3f583c50066 0x11d43da838d08da) (w 0xa427083c908e6 0x136303845e8067 0x1b60d280f10599 0x1de05882810535))))))))) (q (q (q (q (q (q (q (q (w 0x2542043c271000d 0x28624e84e102f2 0x7c2054c2dd06e5 0x361c1e940ab833e) (w 0x4ac09781070212 0x23ec65988a8822f 0x2042ad41198b02 0x325c5fb83c2824b)) (q (w 0x36a094cc6f0aae 0x339c64c40db8566 0xca20a2c23f163a 0x5d40b78d111a06) (w 0x3041e941618fba 0x1f7468886dc82fb 0x11145da41b18bde 0x6c406583908383))) (q (q (w 0x1a20b0c5ef02c2 0x197c43580698232 0x371c06780d701a6 0x218441d80c70f8e) (w 0x7044328c230f5e 0x442f85ef073e 0x31e20d8c01902c2 0x328465386b51c66)) (q (w 0x1c743b287970aa6 0x71c3a788fb0e9a 0x13242c0839f1a9a 0x13f43138c2e838b) (w 0x11444a883930c02 0x21ac0e2885d02f2 0x218441d80190362 0x442f8c230f5e)))) (q (q (q (w 0x5842f781c110ca 0x4cc54789568363 0x371c70e8068838f 0x2e743cf81c70f8e) (w 0x344408c867d0eca 0x21843ee883b0b02 0x1a61cf8c230f5e 0x21aa08cc0530291)) (q (w 0x21940b081b100d2 0x442f85ef0382 0xb3c11281d480d3 0x21e02a80868293) (w 0x5861a1858b1541 0xa7a034c2e500d1 0xa8c00e41b19aaa 0x2b2427085230cee))) (q (q (w 0x101a00ec5f10ad2 0x67c1a441c78806 0x1a0e6c319191e 0x68402181f102de) (w 0xc5c25b893082df 0x84e0e3846a83cb 0x85e27881a31a5d 0x20820c0c0350301)) (q (w 0x12ca113c8791752 0x5bc0ea423d8286 0x178c23483d2847f 0x221c041807d0bba) (w 0x26042c981ad0466 0xd442f9800f0a26 0x6b60b984f680fb 0x14c0e942478aea))))) (q (q (q (q (w 0x3c42fd424f834a 0xd7a133c2db034a 0x36ec1e1429b8672 0x10cc2168014853f) (w 0xaa60c48a748547 0x74a155c07b0029 0x2602112c2cb044a 0xab60a1837104aa)) (q (w 0x142165cc230f5d 0xec40d4805301da 0x3b61d08a3280a3 0x6d20d4c3f1173d) (w 0xa244da42dd8456 0x194c34a8c1c85f3 0x11c16e42fb9602 0x14c02a83d2808f))) (q (q (w 0xf4c033811885bb 0x75a17ec245002a 0xbf20ebc08108b6 0x237c1da42fd8266) (w 0x31c66d43038816 0xee03b803a8617 0x4cc03bc08d1699 0xc5c498408d979e)) (q (w 0x1b61a8806c8653 0x4cc5d282ab0129 0x2542178014812b 0x2a6a155c271174a) (w 0x108430f4331833e 0x1ec50e8d948667 0x3c09980ef085e 0x12fc20c863c866b)))) (q (q (q (w 0x7cc14680aa8677 0x331a055c2d1059a 0xaaa1a4c6e90cde 0x1b9c17642ab8266) (w 0xd9633f868511de 0x521b8c00f12ad 0x16f42ee85951c1e 0x1ccc389437f8b8a)) (q (w 0xe3e5778743132e 0x1e8c57e83e10e05 0x1c3c2ca85bf085e 0x15a41b882590956) (w 0xf8c1f3838f10e2 0x131425f849f07b2 0x21fc08a861710ee 0xe3e44883411082))) (q (q (w 0x11aa1d0c4c5093d 0x12ac38783ab1202 0xf8c20c83a58be2 0xec625f83a107b2) (w 0x21fc08a8617071e 0x1ed444884471082 0x21fc1d0438f88e2 0xcd417e43c59082)) (q (w 0x224217ec51304e2 0x93443843c9897e 0x1cf447d873119b6 0x1be44ee80c70d0e) (w 0x2bf41e987030df6 0xbf438787a3075a 0x21fc30b84ab0a26 0x11c43da84471082)))))) (q (q (q (q (q (w 0x21da126c8910bea 0xf8c20c824d074a 0x207c1e483c507b2 0x111c08a8617071e) (w 0x122c44884710f6a 0x8d404687a2849b 0x21dc2c086970bfe 0x1ba432d408d801e)) (q (w 0xe5c4948154871f 0xf9c2d18b4d0ed2 0x6542c0881f0742 0x210443f811510ee) (w 0x2e0a0cac421088e 0x541d5846b019e 0xd041d083d90956 0x21fc08a861704fa))) (q (q (w 0x17c444884471082 0x87e10f8b4c874b 0x45430b83d90741 0x12ac10f884110fe) (w 0x185c0ca83a5103e 0x222423887b5088e 0x224425f8891049a 0x1b6c675421f88de)) (q (w 0x7c40cf8bb2849b 0x4c40f988b911ba 0x138c6b183391962 0x207c07785f5016a) (w 0xfec35b83cf0f9a 0xe86007887f1082 0x9c413281471b29 0x15a42df43a5801e)))) (q (q (q (w 0xed46ef84090742 0xe8640f8b4d0816 0x24419c81470605 0x23b41ca83f31ac6) (w 0x1f3405a84cd06b2 0x7ac19643c58816 0xf1422d83290a8a 0xeb40d280451262)) (q (w 0xe941d08005019a 0x3bc2fa84cd0816 0x2d4126881f169a 0x1f34448844706b2) (w 0x2cdc6588d62800b 0x13c40d38d7903e6 0x93440f80ef000a 0x118461a8471016a))) (q (q (w 0x1f34448884110fe 0xa7c6424005801e 0x8bc48980cd84fe 0x118461a80b5098a) (w 0x2224448884110fe 0x125424787cd000a 0x11bc10f848b0f9a 0x131405b8bfe800b)) (q (w 0x141a0f5c15101ba 0x27cc4d484dd0392 0x1b8c38483a911f6 0x7cc05b80b10dbe) (w 0x358c1af84c512f2 0x3c30283391a06 0x71c01c83b4843f 0x2c4384854f1352))))) (q (q (q (q (w 0x358c2628979016e 0x2934273422f8c0a 0xe0c1dd87030dd2 0x8bc19e83431262) (w 0x4cc2e687a30846 0x4c4097811f0212 0x11ac1cb840b043e 0x7ac40f85f501de)) (q (w 0x210443f88770ebe 0x47e007859d088e 0x54406e80b71b21 0x5c466b853e8263) (w 0x9945c483d3018e 0x69c28980ef1af2 0x13c43af8131103e 0x210443f811f0be2))) (q (q (w 0x193408fc00f088e 0x13341ac848b1122 0x125c3e6848d0926 0x1c3a0a8c005111e) (w 0x8041d583d30522 0x111c6d48b4d1712 0x69c07785130bea 0x7ae24e84f682e3)) (q (w 0x154443884e102e6 0xce468189790a9e 0xa7a0b8c00f02e2 0x234646833d098a) (w 0x4c440f817110ee 0x21fc3af88910c0a 0x54444484471082 0x125c249848d0f9a)))) (q (q (q (w 0x16002848b111e 0xb94046c4510c01 0x16237800482a3 0x3c19c80ab1961) (w 0x7c414682d08157 0x4a20b8c00f1a06 0x32f401e8c250162 0x26fc0e180fd0b56)) (q (w 0x24a449e89f30ed6 0x1b8437186e511de 0x92c2108d5f1486 0x19dc188870e8253) (w 0x275c66d887082e7 0x37c01c81c907a6 0x3ec07e80ad0162 0x118449e89f312d2))) (q (q (w 0x2cdc24141c99082 0x207c28981c90dc6 0x210443f88910262 0x124c23787cd0ebe) (w 0x87e2458005092e 0x21fc43b83b11121 0x87c44784471082 0x11402c422f8f9a)) (q (w 0x10bc2ca8095081e 0xca466d825f0106 0x11600784ab12ae 0x2f3c0af89d9103d) (w 0x1141c181e710e2 0x1e8c007893112ae 0x1a1c07e80ad084e 0x22241f183c10e06))))))) (q (q (q (q (q (q (w 0x133c2628195093e 0x142458891097e 0x87c447884110fe 0x8bc27f87cd01e6) (w 0x2244262863c808b 0x21fc07e86850dce 0x125424780b51082 0x11bc3af8005008a)) (q (w 0x2e2c0c084f4800b 0x14bc2b48b3f0bba 0x27d44b740458c6a 0x1dc5e7408381fa) (w 0x1de0078133089a 0xb34123819f02e1 0x11b443340959b7e 0x1623780050303))) (q (q (w 0x65659f856906fd 0xc12051c5810145 0x22b43b58e05195e 0x2d844ea86bf0d8a) (w 0x133c13e8581032e 0x131425f84930786 0xe6c1d18c94843f 0x141918830845f)) (q (w 0xc5c23c8212848f 0x2cfc55b860f0726 0x111c24585691b32 0x2d32132c00f0bea) (w 0x99444489bf072e 0x19fc34188ef13ba 0x111c002883101fa 0x91c3e680b51ba6)))) (q (q (q (w 0x99623787b510ce 0xe4c18b8adb0425 0x2cfc55b88bf0c1e 0x3c22385691b32) (w 0xadc0dd8dc884ff 0xffc2b38bcb0b56 0x9fc4448421137e 0x22744ee876b1986)) (q (w 0x19fc33e868311de 0x210443f84e501fa 0x374c05a827d0c2e 0x1f3424a848f016a) (w 0x122c132881f0646 0x1ed4002883110ce 0x11bc12341bb88de 0x27741c583c084cb))) (q (q (w 0x2c8c0ae86830db2 0x139421087bd01fa 0x9fe05a884110fe 0x125413f87d110e1) (w 0x387c44482650f9a 0x1ed443380050376 0xb8403641bb88de 0x996010838a80db)) (q (w 0xd4407783310599 0xa46007827f85c2 0x3c20b827f103d 0x91c3e680051062) (w 0x224423787b50376 0x290409541bb88de 0x3c09a80e7020e 0x2e2405083d281cf))))) (q (q (q (q (w 0x2752123c4470be2 0x21dc0cb8b611bfe 0x21fc42083c3048e 0xdac560424784fa) (w 0x78c66c427f801e 0x19f447788a1113a 0x8c0a680fb0cfe 0x21c4011c27d0c0a)) (q (w 0x14c4073881f048e 0x1441884c51646 0x1234249884110fe 0x1c220f1c4970f9a) (w 0x53407d40238046 0x18402a8354848f 0x107c09342b7801e 0x3c09a80bf020e))) (q (q (w 0x219c0f1888e817f 0x2e241d6830283c7 0x207c2fa8b4d06a2 0x314c66188e70ce6) (w 0x19fc33e88ef113a 0xf4c01c8b6101fa 0x21041e184470616 0xc0e073813510fe)) (q (w 0x19bc39e80190075 0x1c0c37d83d30d5a 0x4bc1df88190092 0xd440778787072e) (w 0x8c40f81c9169a 0x57c223884110fe 0x4d4073830310e2 0x20c424584cf098a)))) (q (q (q (w 0x1f342468493000a 0x17c45c44005892e 0x2d3201dc4470047 0x19c0e740498f56) (w 0x39e0078135086a 0x6ec447800503c5 0x224423788670f6a 0xb0c40f400588de)) (q (w 0x11b400241bb89d2 0x50c7168092800b 0x1682049c00f14f6 0x34620e7c6a913ba) (w 0xd2a0f1c00f05c2 0x9860078a5104c2 0x14181c0f30ebd 0x222405a81cb000b))) (q (q (w 0xc1643387b50f9a 0x10844a3430b8646 0x2fc1e943118c0a 0xca615b80bf95b6) (w 0x223c44480050621 0xc2e44888670616 0x1f32196c531103d 0x17c08e4331882e)) (q (w 0x1a4c20c84230cd2 0x1e344a384bf098a 0x1444889110c0a 0x640f9884110fe) (w 0xa340cf83d303e2 0xd4425082cd051e 0x3c17080ef00da 0xcc440f8291111e)))))) (q (q (q (q (q (w 0x1ed43e680b510ce 0x2752036c32300bf 0x108c4f3411d921e 0x39c194428d8f46) (w 0x12a419440e7896e 0x181408e4291802a 0x1b444780051122 0x14407382908653)) (q (w 0x2c8a028c7a3162e 0x65c4d489470832 0x251a073c60504fa 0x144148c6050846) (w 0x21fc00280e710ee 0x2dc05888911082 0xc2c43387b50652 0xcb402f806d111e))) (q (q (w 0x33ac448405180be 0x22244b987370dd2 0x14400288671062 0x3c1958bce80bf) (w 0x1b44b2888e80db 0x22244b9872d1142 0xa34448800510ce 0x1cdc34386670f9a)) (q (w 0x14433888912e6 0x3ec01e89ce80db 0x197c32d8890807b 0x1b405b80b1007a) (w 0x1cdc3748687103e 0x219c418888912e6 0x17c002887f1082 0x379a01ec7b500a2)))) (q (q (q (w 0x1cdc18d835f1b62 0x1a1434388ef0dce 0x2d407e805f8cfe 0x210443f889100db) (w 0x1ed402887cd1062 0xd04593430b90ce 0x1ccc20c84d08653 0xd7c0a686e71646)) (q (w 0x2dc196c3411706 0x21fc002832901fa 0x1342194c27d1082 0x2284373873701c2) (w 0x38633f86850d0e 0x219c41883291121 0xcc625582fc8653 0xd2425f84c51ba9))) (q (q (w 0x1e344a38343067a 0x223c4b286051232 0x21fc002828d0662 0x1db41dd43499082) (w 0x1cbc343892901f6 0x1e8c5f984230e6e 0x207c42084610662 0xbf2198c4b915b2)) (q (w 0x108c08f87a30952 0x18144a384bf0832 0x2c4198888f0c9a 0x141a480ad016e) (w 0xca440f88671062 0x14401e830b1122 0x2c343ea403d8f6a 0x1425c84210396))))) (q (q (q (q (w 0x223a028c8670f6a 0x1444880510622 0x14643383051112 0xb1c0dc80ef15a5) (w 0x223c02f88310272 0x3f433f86891122 0x210443f8005051a 0x2d44338051007a)) (q (w 0x17e3e6800f0f6a 0x314c30c84ef0cc5 0x228435487371986 0x19fc341868711de) (w 0x181407e84bf098a 0x91402483d2823f 0x144c19a80ef06a2 0x2242024c135088e))) (q (q (w 0x1674420887f023e 0x14402f8323111e 0x143da8867007a 0xcec448411f9062) (w 0x1b9c39b84d10826 0x1407e86850d0e 0x1ed408f884110fe 0x2fa08fc03d10ce)) (q (w 0x5cc01d82450952 0x110c351403b962e 0x2dc59a86af13ae 0x94c1ea40bf8162) (w 0x26a435c80bf03c2 0xec438808f0d3e 0x39c6c987a310ee 0x21fc002827d0522)))) (q (q (q (w 0x2c405b859d1082 0x2244191888f0c0a 0x144a3403b9062 0x108c02487a2811f) (w 0x181401d881f011e 0x20c44488323111e 0x9f4196403b90ce 0xcea024c84110fe)) (q (w 0x1b8c39784d1098a 0x12440f85130392 0x21fc00284b91122 0x1ba419d40499082) (w 0x25944a3878d0826 0x79400a408f8c0a 0x223c0478890817f 0x210443f80050092))) (q (q (w 0x17c08f80b70076 0x14401e88670f6a 0x11c5d9400588da 0xee2058b4d0bce) (w 0xd3201ec00f03e1 0x3c4d24047801e 0x14600783788093 0x260202fc00f191d)) (q (w 0x3c54b408f801e 0x47e007840c81cf 0x15ea0e4c00f04d1 0x3c68141e1801e) (w 0x7c60078d8483cb 0x143a122c00f1365 0x3c1b74269801e 0xa46007850c851b)))))))) (q (q (q (q (q (q (w 0x2b02163c00f067d 0x3c12d42fd801e 0xc160078a3084b7 0x7ea185c00f1481) (w 0x3c29441fb801e 0xca600785108623 0x1bd2196c00f0d9d 0x3c05c4331801e)) (q (w 0xcee007839c8173 0x13aa068c00f01a1 0x3c08b433f801e 0xab600782ac822f) (w 0x8fa112c00f0449 0x3c0e6423f801e 0x5260078148839b 0x12007c00f02dd))) (q (q (w 0x289c5f740058606 0x4ba0b7c5810322 0x15fc0e743038076 0x8e40c68a26839f) (w 0x3bc18143498cda 0x63410881c28607 0x1623780048423 0x19ec5a28c8b0c41)) (q (w 0x171c36687490f1a 0x275408e8a0d0cde 0xedc588434b84fa 0xd362c085511406) (w 0x50e0a182610559 0x6de0ea81b7000d 0x1de03b826b04d1 0x14130c4cd08f5)))) (q (q (q (w 0xd560aa8a3c855b 0x132435f86f9116a 0x16041cf8a2f08fa 0x9f443f884110ee) (w 0xdae002885701b2 0x233c2ac84c91795 0x2d42488499035e 0x8c45c741af8c0a)) (q (w 0x27bc7158ce10b32 0x23c3e642318e46 0x100c13c8d890346 0xc5a1b7c49d080a) (w 0x8c41b785d5094a 0x1274270800509b2 0x23c2e588988463 0x49e1018127008e))) (q (q (w 0x165c01e820b0359 0x1c3c1d7807f081e 0x41c084810b07a6 0x115411884d3024e) (w 0x1274019893508ba 0x1fe0dd84e10142 0x184c02385cb0079 0x10f4252810b063e)) (q (w 0x1bea083cdb70e1e 0x15443d18a6b15ee 0x42e2638a3c8213 0x215c0d7810907c6) (w 0x1324420887f000a 0x41a084c00510ae 0x136415184330892 0x48c14641078642))))) (q (q (q (q (w 0x41c269830b0126 0xdac03f88710212 0x6bc3e6827d0916 0xab443381bb111e) (w 0x215c3da88891122 0x230c420887f000a 0x199a03fc831055a 0x21dc1cf860b13be)) (q (w 0x2202049c00510ae 0xe7c2c088fb0552 0x42613283bc820f 0x126438486d906ce) (w 0x41c35f86f906aa 0x21dc1cf847d0992 0x1442b887f1082 0x69c01641239122))) (q (q (w 0x223c1a881230142 0x139417088670376 0xb644482ad0f6a 0x181408387810e8d) (w 0x22d43618aba8247 0xac1b681d2824f 0x50c4c2845f006a 0x9ec69181270f9a)) (q (w 0x1a9c1678d6f059a 0x6ec447888906a2 0x21c444887b505c2 0x48c43b81a70be6) (w 0x207c170802d10e2 0x219c0dd888f00fe 0x215c4488889055a 0xae00288310916)))) (q (q (q (w 0x1442b81bb1ae1 0x1c3c0878842805b 0xf1c095801900ea 0x21040678ca7025e) (w 0x126404983c30e2a 0xe7c43f8841016a 0x66002885710ee 0xf9c1ee86fd02a9)) (q (w 0x28f40148018806b 0xd4433887f1082 0x207c23e88c306a2 0x2ea42618581073e) (w 0xb444784c910ee 0x1ed400288571062 0x2284654809c8033 0x1c0c37d86f90cde))) (q (q (w 0xf9c1f183dd0782 0xa626481af0216 0x9944d489dd19a9 0x6c4140868302ba) (w 0x1b6405a8bfb01f2 0xd9c48d8cc080ff 0x1fc06b8ca702ba 0x126438483c30d3a)) (q (w 0x228430d407f8922 0xf8c1ee83c10df6 0x2244302809387ce 0x13fc014807f0216) (w 0x222444884c909ca 0x210443f800510ae 0xb44478019055a 0xac44488911062)))))) (q (q (q (w 0x1c4443840198f6a 0xac016888f0032 0x6641888911112 0x11f426487250935) (w 0x2104261839f006a 0x21dc2c0885710fe 0x1442b888f0242 0x33445a40299122)) (q (w 0x234c32d402b816a 0x1adc51e802b8056 0x210423e84c30126 0x2244302888910fe) (w 0xa43da800510ae 0x224426488890032 0x20c200cc00510ae 0xa6448888f005a))) (q (q (w 0x33ca015c6b70055 0x348c4c2839302f2 0xb628982dd01d6 0xb401ac32b04d1) (w 0x1e8c01587cd005b 0x1604650829f1506 0x132401482b5103e 0x48443b88890f6a)) (w 0x22440028857111e 0x3fc84110fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,139104932773974),(2,1761333),(3,8560118009300698333224),(4,72845455315073572302602373),(5,14161658060),(6,136901613223976),(7,574460400068223072287630721064),(8,4686036006804967432254),(9,127008962437172),(10,14631420108),(11,63475837256996001871011892),(12,1117024659184525365),(13,1878030183618002949),(14,9335137995816192106548),(17,127008023134343),(18,62871669684264296399380622),(19,8560320695475333308549),(20,136347763867701),(21,172882219891435472147105185095741039943705),(22,76473708707110785756831784),(23,74960411407617964272287784),(24,1130524462682316933),(25,15369773261),(26,1139511321575997585),(27,5111761501465224958596606862622853),(29,69521167583577417234636841),(30,12483674284),(31,34155954870277359087591444),(34,626472924403035518565576253481),(35,12953575596),(36,1153027619828400285),(37,1351806),(38,8117450199125244149812),(39,9076694405056833142919),(40,11678228532),(41,79723788034088),(42,79723788017704),(44,684622468900487209),(45,7674633752568625463336),(47,12953436212),(49,1042376646607885932362908114969),(52,626472923775638986301167378472),(53,255045874448309444496335249425),(54,314468810091672001110251642905),(55,8080543185334462185604),(56,515044717463179285298995593348),(57,9150404763525237309465),(59,596756620250823412499443007633),(62,5192893615457531263277437256335517),(63,63475667430591874013946089763158532136),(64,125905154768936),(65,292756517445337105),(67,72846340749784110129520680),(68,1878069771338424340),(70,9445854497301805334568),(71,12953436317),(74,5132058766349348026573252604379176),(76,38388006967746290789048373),(77,1270064574820999191),(79,1116971880008958017),(80,127008962027560),(81,38387896287284599861149758),(82,104464343261326),(83,119687567306504960343580738),(84,9076622327119615262772),(85,67131003715517998240429095559614685224),(92,936860885632294964),(94,118208037281844),(95,8449590688689067106452),(96,10000425012),(97,1121500773101895732),(98,10268876852),(100,10537312308),(101,10000310324),(104,7932969247040047595572),(109,465557787682870943439676275870065471315972),(110,571992890495377430),(111,25994340335139282386731012),(112,10367633172710677823553),(115,9445746381770670342316),(118,1477242806023102471),(128,1603350193599430733),(129,16710983776),(131,1022594089789506736866145919063),(132,12102523333613416136741),(134,9298023798846539391123),(137,1040435979809603719),(139,7010537455117004882052),(140,6493974569610130808872),(141,1265562074772357140),(142,4612235508163153403924),(143,16979968052),(144,1139537709519003701),(146,8449437548705657290792),(148,20771479608897131253217370973187416089),(150,8892267496715846918289),(152,2576128492271345972486854091907097),(159,4169459609948045951017),(160,9445818456959310078097),(162,1000349247404609903721594560550),(164,609136623815170819467102158888),(165,19647332212727235012272150),(166,14647012062339038109700),(167,172884213875453066930966378404622432133164),(168,9445854497301805326376),(169,2150185509078721655943252760641540),(170,180326148710470),(173,262473514794756239832709087236),(176,14093884498193162969135),(177,153),(178,13134568224772871004165),(179,16980353230),(180,69288544861295685473286328869292703784),(181,10773348923201055662084),(182,114858873898898434302484497),(183,38387564200849226280075305),(184,9076626847213527859350),(185,9150670555079096615127),(186,90718635196456),(187,72544035688037144687468585),(188,125905155432488),(189,8892375604548789968948),(190,81922609938484),(191,125905155432500),(192,16644759648),(193,436899745752227857),(194,1026915284114505769),(195,11843850127452715474969),(202,5192923329041046983426479872147631),(203,463901001544572935),(204,10846928735012546469894),(205,5679337159514505195038023350427652),(206,75264524610566625814151264),(207,100617059360808),(208,96218475716648),(209,127005338427432),(210,100616522227752),(212,138554573168837),(217,819750800901324841),(218,1035923583015108649),(219,574473698252265859756737200168),(220,9150418326556760252457),(221,139104865755329),(222,16979828788),(223,1157562006384918624),(224,9335174032860353331240),(226,172882219891467665539855896136627781836804),(227,9445818463005751959728),(228,132504104681649),(229,508960090381033492),(230,1107991623486570536),(231,1052323390853893169956363042857),(232,136349106446417),(233,6789194543930004275240),(234,8560118009300832780328),(235,72846230033291969760231464),(236,8560118003803140194344),(237,4612194978513541079062),(238,77380144857962414540718253),(239,4686022490508392587311),(240,109411407282228),(241,8892344059559316529192),(242,12819292332),(244,1564849),(245,8707903660214080274472),(247,14647975850254232952857),(248,9445872482560236773521),(252,56830784975920724559473047126954926105),(253,1121528811319918749),(254,35738087776278),(255,136902151184436),(256,16779010205),(258,314474553079791145836574679106),(259,42540407629094653199503658337270300711),(262,633901471333153047983961800845),(264,115465624975089177826025513),(265,5192905997880644498999327881298070),(266,14094753694022233497647),(267,9076883578784056729640),(268,38388006967746292936736845),(270,11363649242107861958661),(271,172884213875445638384294623383026963750937),(272,106115288719412),(274,57732997112666570104045608),(275,76170812957718852141391897),(278,563017030140821533),(279,2150190460838805019495259122638869),(286,9445818456958303740061),(287,574460400068223070638363279400),(288,29139474259973),(290,6752292051881597051030),(291,14647975838708622630916),(294,571992890495148052),(295,55617340003327623834951720),(296,58491711198744486762382038505127059481),(298,106114751782952),(299,97318524297256),(300,132503030849576),(301,9482563308721806573620),(304,136353804386401),(305,97318390079528),(307,968374534258720808),(310,106114751537192),(311,132504104607784),(312,132503030603816),(314,572025878327337015),(315,1416267479901497170171933912579450063628345369),(316,1071984270166769830),(319,633901471333126028036807336093),(322,767554863178799545422083964932),(323,12282388532),(324,12550823988),(325,12013690932),(328,106115691372596),(329,16711139430),(330,1121513967912951894),(331,70126147029240944149037108),(333,21476401217),(335,2292174755704676234238833057022001),(336,4612194978515957301277),(338,100615448461398),(339,1261037034399776773),(341,8892312514568165326888),(342,136349643186229),(343,828760198978109492),(346,38387564200843729393082393),(347,869281049477161000),(351,255041944812201889348811350041),(352,136903559741526),(353,139103321989303),(354,138552827412577),(355,9187564022332707307677),(356,9150449853405433364521),(357,15033171992),(358,855785096552431766),(362,20771337609743962153329687757439836180),(364,25502392427),(365,101717106917416),(366,80274080735272),(367,136901614297140),(370,136901614297128),(371,1121500773102043188),(372,106115287646248),(373,5699666615676054014185331002613780),(374,53175367076025051668119190958271537172),(375,136902151184424),(376,291302810114312656897638604193703123034137),(377,3210048756537667018774),(378,911223011752837792163388792849),(379,1117024664621449257),(380,9076816018191838306356),(381,49183464248426962298819205536252354581),(382,1153054008711512221),(383,1878070867561734170),(384,58488567378209362966962027421277470764),(385,8486470652292165271593),(386,132504104607901),(387,114859759342613973703311405),(388,1153058409375260724),(390,12953542708),(391,77379665039929768600109072),(392,1153027619828146228),(393,12550643764),(394,16980074548),(395,125908712800453),(396,12953428020),(397,96725429056282854917644313),(398,16980123700),(402,11611119668),(403,16979959860),(404,1085491218207932468),(406,869295344537747508),(407,1135012671697289269),(408,9335174032856460738612),(409,111225861386503995550867497),(410,8892299031259624218769),(411,136905304703072),(413,77378373727311666556936342),(415,1107991623487373364),(420,508963388110790697),(421,2535581006038571652195110644785172),(422,4686036006804967432284),(423,8523265057949247488175),(429,202326246514785),(430,2576175538829058658273076353245206),(434,5699619569118156865461971273031700),(435,1387137824704405529),(440,16979968157),(441,9076626847211917049908),(442,262474421489161483201370275844),(443,72846304058972241673969799),(445,252565762797351157964002607108),(446,136354543149262),(448,15237582629114357489719),(455,15976699891908501913665),(456,1121496923536261172),(458,125358017388676),(460,180326417227855),(467,463918594066161671),(473,138546787393623),(476,269902968640626434001976442908),(481,15053020595190753755202),(483,1013423728363749521),(485,869299191754662030),(486,828760199582089268),(488,1477237308465479748),(489,9798992004),(491,623979815286658157105034461236),(495,1044961019980455988),(498,6247598716748930789887573974392857),(500,15385147562957692182545),(501,16710901784),(506,1135037413527888044),(532,2271892347914856037619194541916176),(540,38388006895661207953580057),(541,1153054010859167901),(546,136905372803112),(551,986406527840714899),(552,136904835899432),(553,9076816018741862744251),(557,132506789388328),(576,2555893128923655251886275052118038),(577,14906410433264178700329),(578,16710893592),(579,1121502422369714326),(590,128108608659496),(593,9076883578784258318534),(595,1022418281489924148),(605,131956428636247),(630,14362132566),(631,193522435891277),(632,132506789404712),(642,1112490274037334068),(645,123709756571796),(649,12282208403),(650,2398355975300804952081),(655,8560320698773867495464),(661,8892362092100639424552),(662,1121500773101920308),(665,77380144655278989154451496),(666,14906410433264178700305),(667,136897721196568),(668,136895707930648),(669,1121531563320287272),(670,68725986926637),(675,855785096552194183),(677,4685936901221664555049),(689,38387896273771049649627177),(690,14362550358),(695,75567051060247575357587496),(696,139103322161207),(700,1121496923536334900),(702,990907379896852532),(706,572017630178107414),(708,13208440770560342483014),(710,84672462872628),(711,13503584177088541343790),(717,131407076245678),(719,1711436585461579821),(723,35738288857110),(724,9150287705668382531606),(726,9335097462319832473652),(727,77380144862470413355810976),(728,633901773380099974109601497140),(729,10331284667953033150489),(730,16644251744),(733,153937466810393),(740,1031425481684066356),(745,1896082519909613618),(763,1253462),(766,1139528916379344948),(772,14362001432),(776,100616321048628),(778,9187586566722411831348),(785,391842307055493139),(798,6490685541978368007296442444554281),(808,136904230756376),(810,1085494519158644788),(812,7424248318089935559899494610419758),(813,14906410433264648798273),(814,162738928427044),(815,1823994134176776196),(816,1842008532686258180),(818,1031445275040849972),(819,153935184896025),(820,14352044320389790793794),(823,3547445),(827,1085494519158989007),(834,3514649),(835,3547417),(836,15385147560757058314260),(837,3318043),(838,3350811),(847,14499438108649850052614),(848,1477358805372682244),(850,14832746653),(851,869295895434543239),(852,3481897),(854,3547433),(855,1783483730447679532),(856,14794766178158820032578),(857,1819512527466643500),(858,1842030525603495980),(859,14942340130748496445506),(862,8486069775291889557529),(864,2287643989510520619030),(869,74962182511230063470780455),(872,15533946486948693778457),(873,15090697708023262388249),(875,138551351435420),(876,3252549),(884,3547457),(885,6267579042081445970161584059203649),(887,21542600774),(888,963850593599782998),(896,4169459613248728383526),(899,1153054010859290769),(900,14610298737421724516418),(901,1603336996103946245),(902,6247244621162274576897001472032774),(903,136354073264332),(904,563012082606710825),(905,193536058990669),(909,435607955214782188190436114303638191620102),(916,9150048979154675097625),(921,3514721),(922,43985162936340),(924,1116972981668618280),(926,3416421),(928,8892344074404401520668),(933,38387896273771049448300582),(937,1333122118241820708),(940,54500619719529465645080196767239651344),(942,968374537145409671),(943,1761304),(949,3481969),(954,589390163151688957842891360368228628111378),(959,70126146921143557438939268),(961,14020088513050473963612),(969,1860043276791988246),(976,126450683093079),(979,8412152194057900466201),(980,4612172442925433020438),(984,136904230830166),(989,3800484190578844966950),(997,83018497179673),(1002,53332488618052),(1005,9076667380160534036646),(1010,487301963791058876397327453678848872620036),(1014,2398355975300804935697),(1017,85768417239068),(1023,9335174030110970650808),(1030,4169401057655331823641),(1031,16644841496),(1036,43985162936342),(1052,279253416017076246),(1054,4686036006804967432262),(1057,136349240836228),(1060,153933574250501),(1082,10330568524685056909337),(1086,876630),(1101,3383639),(1102,3383607),(1103,2924897),(1104,3416445),(1105,68727060832333),(1110,3383679),(1112,3121521),(1113,37783433377478385121067088),(1114,1387137825643929625),(1115,31133049827252251557806100),(1121,136350247157824),(1122,3121473),(1123,1157562001888608320),(1127,3210012722242485690388),(1128,4612122911576070422557),(1132,4686036006804967432230),(1136,596759340739570269703627743372),(1137,279807698323495988993156718633),(1139,262470492037476332793191841836),(1143,3416373),(1149,3383655),(1150,3948067158065498464297),(1151,76473450493253093336817872),(1154,38388006967746290789105712),(1156,3210026236889792946201),(1162,11437553318590417354790),(1164,572025878327337022),(1166,2629929),(1167,508945242477723665),(1168,25502392411),(1171,15237402456538739040278),(1172,3449161),(1173,28789907476),(1174,53332488618054),(1178,76171182117838041390874820),(1182,3449129),(1187,563017030140919888),(1192,1044961022799282309),(1193,1441221704109449264),(1196,14942159953224739758086),(1199,3121495),(1202,208915733127260),(1203,563009333559525456),(1204,153935184863237),(1206,4612235510912603635741),(1207,175926222856209),(1208,292768064196722708),(1209,193521630584924),(1212,563017030878896190),(1214,3800421130838347137049),(1219,131948912320599),(1221,27649056790),(1222,1711436586065731629),(1223,21476286529),(1225,7674638256168252850309),(1227,3514697),(1229,138555176222816),(1235,18791718937),(1236,1787965337157812228),(1237,27917492244),(1243,153941761531924),(1244,314470321470415540720478142508),(1245,16711139424),(1246,6715182353014013108249),(1247,180327491051590),(1253,79173293711441),(1254,4169459609949858037808),(1255,62128917282886),(1256,1157562001888608368),(1262,3481929),(1267,436899746758729748),(1271,74357719601440902302318798),(1272,153935319080967),(1273,3449113),(1275,292760365736050708),(1284,4685981958110806933526),(1286,1878069770264682516),(1287,1589839394112970772),(1290,105559626539072),(1291,508960088904638486),(1292,131955757547617),(1293,563012082338414621),(1295,117660629868608),(1303,15237506057473788264470),(1306,8892267488468502978696),(1309,1117010917370028164),(1310,262472305979671133941301526556),(1311,360326454774513684),(1313,175929444278313),(1333,180327490813969),(1342,9076874545743393079471),(1346,1612349146651205670),(1350,9076626847213796245567),(1351,828762948495474838),(1353,1612345298226176038),(1359,8560320695473185915013),(1360,1720444885033402430),(1364,1396163717401862163),(1365,1396149973036507155),(1367,828762948495523990),(1368,106115690905654),(1369,71939646596699983966560281),(1370,19949194611138482535448580),(1372,108313439338637),(1373,1711437685778686053),(1377,4612235513111626752041),(1379,29058670640),(1386,855785096551391255),(1387,180333128245335),(1389,136353871487108),(1396,13577366650331427348521),(1398,8892344074404401520797),(1400,1711436586065633325),(1401,968378385771675814),(1402,175930383802427),(1403,1878069771338817604),(1406,180326417072145),(1407,1121528813735911607),(1410,1333121018260430853),(1412,1771072098453726347284),(1416,38388006967749042118557776),(1418,8892262985418631422092),(1420,23689633814),(1422,14905446628855839596585),(1425,14610393321811267387458),(1426,238052790771771),(1427,18858123326),(1428,43985028718614),(1431,180326685523973),(1435,14942434715138039316546),(1437,8892267488468502978700),(1439,9445872513900143747292),(1440,1010196854899879905402200621122),(1444,120960977502356),(1446,118211594469559),(1448,1085497268072390820),(1453,1121502422369714199),(1456,15089733919008555704326),(1462,16710893635),(1464,216195324518277142),(1465,932349588215693462),(1468,1031445275040972933),(1469,67),(1471,72846488539946319787450513),(1474,1441187619047546897),(1476,1108012516356276359),(1477,9335137996365948010660),(1478,14093884496544365289527),(1483,11437553318590417354774),(1487,138554573168844),(1489,13577312605486631624745),(1492,463918594066292761),(1493,1117020816129425449),(1495,16711139352),(1504,247727118241415188),(1507,71939646596776409890603142),(1508,1837528577592639554),(1514,123158187925568),(1515,886453927976544622506294968326),(1519,292768063391318033),(1523,1603411766250586148),(1528,1585335794821365789),(1533,238718269987692566),(1536,9335137996365679403184),(1537,1540287703248216083),(1538,986376289861664908),(1540,12953296948),(1543,1612349146651205719),(1544,1261055728110739476),(1546,38085074459999492914118722),(1547,1540287703248683030),(1550,89471284000410158097547268),(1551,16644751457),(1553,15033639008),(1557,314468809722782156182425813036),(1560,16643702808),(1561,16710811672),(1562,704536),(1571,136905774579814),(1572,262470492037476332790507159556),(1576,626465366845198967127106986009),(1577,169328750534676),(1579,153937466564615),(1581,38388006967746290789048361),(1582,1616862093603905637),(1586,1333121018596032553),(1587,9076870068535266394247),(1589,14093884498193834369086),(1590,14056981996249889415216),(1591,309519165997544756919495245870),(1592,1008911878170796096),(1595,176477455179801),(1598,10773132750418941878293),(1599,2150190453584401461496005454520324),(1601,10367565622014466637846),(1602,35737349333012),(1603,1387164214124494889),(1606,38388006967746292936613936),(1614,2150098845719447346883892655210500),(1615,1333121019401314345),(1619,15089828501747556081668),(1622,391843407708004377),(1624,14905541226988472623148),(1627,1711436584052203597),(1628,15101247574),(1630,202317723459632),(1631,8296352310013454361379438493581316),(1633,1387137825308483604),(1634,1612349146651091027),(1635,11807303351597028188180),(1636,14905446623357811671084),(1637,508945242477740049),(1638,74356059178275094828253334),(1639,16980336797),(1647,124826092322162295106363431),(1649,855785096552431751),(1650,13577312604387119996969),(1651,14905446628856175190060),(1652,2150173129678328833665704181293100),(1653,175930383802423),(1655,13577312605486631723077),(1657,59243416400319521383055493),(1659,1878069770264682532),(1666,1387164214124494893),(1669,1135044003818864727),(1670,1035951066040688711),(1672,1008906931979452512),(1674,4685864843627626668057),(1675,1022627332297936452745198632966),(1677,1044962114592628775),(1679,391843407707971604),(1681,136351724003460),(1685,3062955848824366547401274967998489),(1687,74357830281905344559308966),(1688,1117016417277452433),(1689,1116984526607818884),(1690,9335178533710396661980),(1694,13208377720165357772847),(1695,21104030004188964766217775932282191918),(1698,74961001793504165493973142),(1700,4169256928720676110353),(1702,13208440776058035019863),(1703,1008906380612657206),(1708,13208332681419566661655),(1709,1585329197751697425),(1710,633900262407274882162256085149),(1711,508942494772437014),(1712,1040432131183337622),(1713,35738288857108),(1716,136901412184118),(1725,15053115181229295722562),(1726,4685981958110806810641),(1728,2695441),(1732,29140413816857),(1733,1540287703248429078),(1734,9445818463007429484711),(1742,72845455396146612939227281),(1749,122113314269300151913152556),(1750,508942494772437012),(1751,197369115754501),(1752,193520556679197),(1755,1153045214430625949),(1759,1022421581367271574),(1761,100615448461438),(1763,3800421121490753363990),(1764,29139474259988),(1765,454892702174224404),(1767,1843326),(1772,136901412257846),(1773,1585335795895246877),(1774,136899398918168),(1775,126457864577158),(1780,136904499298400),(1787,136902083346496),(1789,123157516836918),(1790,14906410425567597305911),(1793,175926222889001),(1797,6490650879657268016648745269076023),(1800,180326819881028),(1803,124825649622825273462874167),(1804,10884840047670129270790),(1808,126458870415447),(1821,20771337599841348607198328976205774877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732400 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa403f838f0f31 0x215c44484c90d6e 0x210443f8891000a 0x18c371865a80ff) (w 0x1ed443f88410496 0x215c447812110ee 0x210435b807f000a 0x2224264802910fe)) (q (w 0x21c4448800510ae 0x1d9467783d080ff 0x106c3a788fb132e 0x6643428e188127) (w 0x371c14c80d70d8e 0x215c42087cd016a 0x25c204ec7b5000a 0x1f3404e80b50686))) (q (q (w 0x1e8c15a881f005a 0x222409088771afa 0xb600288570f6a 0x92c5d180630ed1) (w 0x140c2e7802d013b 0x1fc20d80930a12 0xe7c2c0884110e2 0x223c09088770052)) (q (w 0x215c3da88891122 0x36bc0e2402d800a 0x21041cf802d181e 0x21dc2c087b510fe) (w 0x1442b888f0242 0x131c01488911112 0xa600288571122 0x1442b88410da5)))) (q (q (q (w 0x21041e1878d0d0e 0x215c44884c910fe 0x181430e87b5000a 0xb600c88910052) (w 0x106c1df846501f5 0x1a1c00288571112 0x18743c389290f1a 0x1ed401688910c0a)) (q (w 0x1b0200cc0190052 0x8e406c83470316 0x6426388908053 0x11ea00cc00510ae) (w 0x13840f5402d800a 0x108405a873480ff 0xbac07b40cd873e 0x48e1cf88188217))) (q (q (w 0x13041e18b6105a9 0x257c60b4127897a 0x5520a1c4411242 0x1a7c1a580890df6) (w 0x132c60a87270aae 0xe7c1d380d90286 0x50e0b58cf68113 0x36da0aac1bb08f5)) (q (w 0x2bb400c41998856 0x30140188200834f 0xc6218870f00de 0x1ed45e080ad034e) (w 0x6432384b10332 0x191c2d484b10282 0x22dc42b41a78032 0x6b63da80b5000a))))) (q (q (q (q (w 0x131c1df841d1371 0x28bc4ee8c531986 0x19fc33e868311de 0x1d020d7c39f01f2) (w 0xc40d8c7cd0962 0x21043d181af015a 0x21dc3da800510ae 0x191c3e684b10332)) (q (w 0x10dc0d840318032 0x6b43e681e30062 0x219c46181a7103e 0x21dc4188019055a) (w 0x2f0440f40319122 0xbf43e641a78f6a 0x9f400c81b917f6 0x9fa0d6c7b5103e))) (q (q (w 0x1c3a0d7c4f10142 0x66411e814100de 0x1f340d786470962 0x4843da80ad016a) (w 0x64323800510ae 0x6432381ad034e 0x145c1be85ae80df 0x148c27084a316a2)) (q (w 0x57c2338871072e 0x22d41b385d102ae 0x1442b80190f6a 0x19f444d867f11de) (w 0x14182807c8283 0x50407c407d8c8e 0x14cc03e87cd016a 0x191c03783510be6)))) (q (q (q (w 0xc415688671186 0xc63da88310032 0x1f92037c4230e69 0x173c0ae815911f6) (w 0x199c6c48dc90cfa 0x21fc42087cd016a 0x215c43b839f0f6a 0x8f46a24141800a)) (q (w 0x50425881990c8e 0x199a0a0c0190c8e 0x136407f848b0236 0x2d400c842b0256) (w 0x21409740ff8f6a 0x362413d81131ac2 0x3fc1be87070f6a 0x14cc0a0807d0f9a))) (q (q (w 0xab443388c30c8e 0x207c1a880cf0032 0x215c3da803101b2 0x2dc2018c831000a) (w 0x133c070407d819e 0x6a042c0fb1032 0xcf4345865f020a 0xc6c4488cb1098e)) (q (w 0x19fc34288ef0dce 0x199c6b180d701a6 0x21fc42080b51b8e 0x1442b812110ee) (w 0x357200dc0310f6a 0x6c3e68ccf0876 0x64016863b095e 0xc6c71d4019911e)))))) (q (q (q (q (q (w 0x131c2648965042a 0x1b9c33e88ad1142 0x23bc05a8c530d0a 0x2104448801b8cfe) (w 0x1442b87cd10fe 0x3f401880190f6a 0x3fe3da87cd016a 0x207c06c80dd1121)) (q (w 0xc43da800510ae 0x2f240fb86b481bb 0x58457a810586c6 0x22b437389650c36) (w 0x19fc33e86851142 0x824197411b8c0a 0x4861008c050c26 0x25e20a0c35716e5))) (q (q (w 0x7cc65889191792 0x4843878141048a 0x329c32f83c307b2 0x2b405880cf01ae) (w 0x210407e80fb12d2 0x185c3da835910fe 0x181406e802d026e 0x132426380190062)) (q (w 0x412016c00510ae 0x259430d8af5042a 0x1a1445088ad0dce 0x1324016867f0cfa) (w 0x215c43f88410c0a 0x22440188019000a 0x362c14c401981fe 0x19fc33e88ef1136)))) (q (q (q (w 0xee430d402d81f2 0x3272018c60512ca 0x1d8432c40dd867a 0xd8c35b83750476) (w 0x38447d86e70926 0x3e626e867d0d0a 0xb3207fc005183d 0x9540474105836a)) (q (w 0x22c457440498092 0x33dc37d4121931a 0x3fc2da80188283 0x3fe0d282cc8033) (w 0x56644781bb1061 0x1e743d284c30f3d 0x69e1cf8a1a8333 0x22320d6c2b5102d))) (q (q (w 0x130c3dc887b019a 0x1400180010fe6 0x36b403440cd8032 0x108411641af904e) (w 0x130c30288550f8a 0x130c0d8c85b10b2 0x36464141b9800a 0x10940cc41c590ea)) (q (w 0x18e4171873503e2 0x205c0d78019000a 0xe7c2c080b5038a 0x442f82cb10ca) (w 0x64002800310d6 0x2232066c0cd0f8e 0x6e4162887b034e 0x1406681b10fe6))))) (q (q (q (q (w 0x121a0d3c0190002 0x42414e827b136e 0x2aec24c86690dda 0x19f435f86f90c3a) (w 0x2d417181070f02 0x13242638605073e 0x173c70c8bd68213 0x35c20d8093013a)) (q (w 0x6c375883d116a 0x4244138dc70056 0x218441d81c5102e 0x1324263839f0b02) (w 0x1f1c4cd800110be 0xb2c432886b1096 0x6400280cd034e 0x6c23b80188037))) (q (q (w 0xae24b892c8037 0x27605a86891355 0x33609180d7024d 0x62084c15d0481) (w 0x6e00d815d88e6 0x16044568e1718d5 0x13242638030834f 0xe0018858835f)) (q (w 0x266a0d8c2ef0091 0x6e600184c30646 0xbbc0dc88c70091 0x6400d800317aa) (w 0x471041b9800a 0x640028003038b 0x4d43e5833a83c7 0xe7c11388c705c6)))) (q (q (q (w 0xc8c4cd84c30842 0x6e400280030036 0x19440f180190002 0x2f5400280190006) (w 0x6e600280190006 0x6e441783231115 0x43d041b98036 0x130c03481ac83c7)) (q (w 0x36440c41ad838a 0xc0e281eb873e 0x208c2108019000a 0x1400c8003035a) (w 0x108409141f18372 0x1be434d8d168247 0x7de48f83bf0d3e 0x35c0fb80350331))) (q (q (w 0x6c26e8123019e 0x64001839f0562 0xa6a091c421000a 0x33c38180950dd2) (w 0x21cc2288819077e 0x17bc0d688470246 0x7141cf81f105ca 0x6400280030372)) (q (w 0x6e40d6886b0842 0x25600280190006 0x266c00283b30005 0xa04ac0950032) (w 0x48e16580190a72 0xa04ac005012a 0x25400c8005101a 0x1b6435041ad8372))))))) (q (q (q (q (q (q (w 0x1be438482a718ca 0x131c20d867d0d46 0x16042648a09145e 0x218441d886b073e) (w 0xc125800110be 0x5da0e2c019000a 0x205c4cd8001006a 0x6b40e280cf01b2)) (q (w 0x6400280030036 0x1409181b9012a 0x1425d8002806b 0x642398019006a) (w 0x181410f811c806b 0x5ac0a083be812b 0x8bc58886990ab2 0x81425f821f166e))) (q (q (w 0x25405b84210432 0xd4428883710b6 0x1400c8001109e 0x13f40bc82a4812b) (w 0x2c4449a854f1b7e 0x185c24584b708b2 0x4d4547808e823b 0xe4c0138036811f)) (q (w 0x1bc2013c0c702f2 0x47401382a501fe 0x213422883510a26 0xd430b801b040a) (w 0x213c14a8851106e 0x108400280190002 0x209404a881510b6 0x9e002884b000a)))) (q (q (q (w 0x144c1e981a50d4d 0x4261885e806f 0x31e0138019012b 0xefa01bc2b7006d) (w 0x187207fc6f9073e 0x1e0407f841b147a 0x131c1cf8605034e 0x109407f411d8992)) (q (w 0x205c01b81070332 0x218441382ef023a 0x1406384c31076 0x9c00d81150032) (w 0x10840f54037806a 0x9c00c80370526 0x208c3e5808e818f 0xe7c00c82ef0036))) (q (q (w 0x9c00c80370526 0x10840138a15018e 0x209c0df81b0804f 0x6400d8037004e) (w 0x21342f78150804f 0x264102864f102a 0x20dc1ac80350c2e 0x64000884f10a2)) (q (w 0x14013885b000a 0x23e07583d2806f 0x130c063c2930031 0xd6a07fc03701d7) (w 0x33208ec2d91162 0x1084451811d16f6 0x9c01b80ff006a 0x197c36f8dfc806f))))) (q (q (q (q (w 0x160c05b80b11c2e 0x22468f8909074e 0xe7c430883b0132 0xc2044c00110be) (w 0x132408380998f02 0xb9443580cd898e 0x6c08a8089102e 0x218441d8035004e)) (q (w 0xdc42f80051096 0x1aba013c0190002 0x2c44d481270a7a 0x65c15f81fd016e) (w 0xde13e80d91a3e 0x22643280051431 0x12341174027804e 0x26fc38980fd12e6))) (q (q (w 0x1b1c4ee86850e66 0x8bc38640ff8d8a 0xd2430284bf0242 0x228c42d83a30842) (w 0x2144000884f01fe 0x1400c8035106e 0xe45478104823b 0x33c06f813506a2)) (q (w 0x47439a88190162 0xa54210801b0212 0x213c07f83e5102a 0xd441b88510002) (w 0x248207fc0050032 0x92c0948ac70f1a 0x20dc01a80ff104a 0x94207fc00510a2)))) (q (q (q (w 0x1dbc398835b16f6 0x1c0c4cb89dd0d0e 0xd4075839f137e 0x332075c02701fe) (w 0x217c430883b022a 0x205c43582e30002 0x336000885f1752 0x305420d855719c9)) (q (w 0x1da44908cbd035e 0x92c38880630f0e 0x20ec08a80cd104e 0x212c000885f10c2) (w 0xd400d800501d6 0x24b200dc0270032 0x222013c4930832 0x14e4304401b8036))) (q (q (w 0x1400d82cb0032 0xc645080308037 0x6a01ac0630dc5 0x1f1200dc01908e6) (w 0x9f421c808983f6 0x11cc2f7884b102a 0x216c32182950c02 0x11140028003104a)) (q (w 0x1f12066c0190036 0x14428883700da 0x4c4249827480db 0xd944db80aa81d7) (w 0x124c24686b71ac6 0x19bc17640ff898a 0x1e3437084bf0832 0x3fc4b28a0d128e)))))) (q (q (q (q (q (w 0x14d207fc605098a 0xaaa082c4230dde 0x4cc02a8061180a 0xe437881050f3a) (w 0x8bc35b83c316c2 0x144c00d8493091a 0x3fc05684c500da 0x3ac40a85ef05ca)) (q (w 0x44278003019a 0x1441b88510032 0x1adc4d380aa80c3 0x251c07084bf0832) (w 0x181426280611232 0x3ac40a82e50bde 0x20dc4288003019a 0x641608019000a))) (q (q (w 0x186002885b000a 0xa54001809d0111 0x6400d8005104a 0x1b600c80050582) (w 0x20dc00d859d04ed 0x184000884f10a2 0x1b400280190006 0x184000884f05e2)) (q (w 0x1b400280190006 0x64160800510b6 0x1b66a78061800a 0x2762f782e50c01) (w 0x20ca066c2ef03f5 0x1f1a075c6350c86 0x347c05a84c3019a 0x37ec00c801b00c2)))) (q (q (q (w 0x6c222809d00c2 0x3fe0308c710032 0x208c65680cd0f9d 0x20d403080190036) (w 0x6400d8445013a 0x285403040cd81fe 0x640668643104e 0x33600c84730036)) (q (w 0x3fe0668d1500c1 0x65406d821d10e5 0x9646678cc70576 0x23bc44e889b0dce) (w 0x19fc33e868506e2 0x1f3c07b84b9119e 0x6c2228893110a 0x3640638dc704fa))) (q (q (w 0x36e00c80cd00c2 0x41659f85dd1715 0x21cc6828e170d7d 0x163c4848ce7020a) (w 0x13045b0865f0ec6 0x1f3c25c82bf032e 0x224c442804b10d6 0x6400d84450b3a)) (q (w 0x3646e3839f04fa 0x2c405b80cd00c2 0x3fc0638b7b01b6 0x21ac1cf803681b7) (w 0xde5bd887b110a 0x33400c800100c2 0x208a06dc0ff01b6 0x182036c0db00da))))) (q (q (q (q (w 0x283c27740db8986 0x42c06b81270926 0x2740ae806c81ff 0x1b600c801b088a) (w 0x1b43208d151a9d 0x33400c80610036 0x274401b8822813b 0x3342ce8001013a)) (q (w 0x6c00c806d0c82 0x18d4685403780c2 0x64030801b00da 0x132408d80fa813b) (w 0x48641d8861023b 0x48e264811b01f9 0x2ac4bc8d7b1231 0x48c05b8b610cbe))) (q (q (w 0x48406780d301ae 0x25406d883b10c2 0x18400d806d0c82 0x6401b82e50bde) (w 0x25604e8605019a 0x1e9443980f901f5 0x17842b7808712a2 0x17bc22282d11b7e)) (q (w 0x130425e804b05ca 0x21ec08580b1016e 0xdc2d383390002 0x21ac442859d13a2) (w 0x1b404a88470c82 0x18406680190036 0x21cc2458a9e810f 0x167407d848101c2)))) (q (q (q (w 0x221408580ad0096 0x370c043409d908e 0x21ac000887b013a 0xdc04a859d13a2) (w 0x1114066806d0c82 0xde00d80610032 0x1a642ae85610285 0x13bc32f89670e5a)) (q (w 0x49c05b84930832 0xdc06980d701fe 0x2744423886b110a 0x3340368641012a) (w 0x18400d859d0032 0x1b65d48dd8806f 0x36c043c47310bd 0xda04ac0190002))) (q (q (w 0x25400c806100da 0x276063806d81b6 0x18401b806d1379 0x4043406d813a) (w 0x12e41958044813b 0x2172022c01b0032 0x1b41618aff18a2 0x2ae00d8019006e)) (q (w 0x2d43e38135058d 0x2bfc42e80371b96 0x11cc00d801900da 0x36c6fb801901b6) (w 0xf6c35b40b18032 0x27743738e110906 0x206407d86830d0a 0x33626484c7073e)))))))) (q (q (q (q (q (q (q (w 0x321408480dd1ac5 0x11cc3e340db816a 0x37a400c8037008a 0x33406980d701b6) (w 0xdc04a80b10986 0x29a06ec01900c2 0x26a470884c70b12 0x64c05b87030ea2)) (q (w 0x1eec6e586230eea 0xe7c01b80dd02be 0x29e058809500c2 0x1c6c06d80310dc1) (w 0x33408d80d301ae 0xc626184c70992 0x15b403288e10b79 0x266a032c1e704d6))) (q (q (w 0x130c00c80a70062 0x18401b80950162 0x2565b680188063 0x130c04a81030061) (w 0x21ba018c0610032 0x31a04ac82d15fe 0x110465f40a78062 0x1a8437686f30cd2)) (q (w 0x104c44d89dd1806 0x1cd433e86830832 0x2d46e5810901fa 0x2bfc18740b1873e) (w 0x2b5401640b585c6 0x6c03780b50f76 0x2ac400c82e3073e 0x1b41588061006e)))) (q (q (q (w 0x28bc35f402d8062 0x1d6c2608c870b1e 0xb3c34f80cf04f6 0x6240c68193059a) (w 0x2ac401688730f76 0x2c441a82e315fe 0x1b42f782b10b3a 0xdc053839f0062)) (q (w 0x6400d80eb00c2 0x2bfc17e87c8805b 0x1be41a864305c6 0xb8c5588d2b0599) (w 0x20d405ac2b10b3a 0x2c403787bb0312 0x6400d806d0062 0xb40308037014e))) (q (q (w 0xb447e8094805b 0x6c00c80a7073e 0xb6036803700c2 0x672037c031108d) (w 0x266a04acdf708e6 0x1b400d80ab016a 0x1eec0c480310032 0x209a055c061006e)) (q (w 0x27404a80ab02ba 0x1b400d806f005a 0x9c1e1402d8032 0x12f40848085194e) (w 0x2c43e780451126 0xc444288730982 0x29c1cf8037005a 0x31fc643402780c2))))) (q (q (q (q (w 0x116356866f193e 0x1c0c3a883990cb1 0x2dc3308763008a 0x372c311818d0326) (w 0x57c26e87bb11fa 0xc400d859d004e 0x29c1cf8037005a 0x6e018884700c2)) (q (w 0x6400d80311375 0x6c26186088037 0x6c00c8baf000a 0x1600c801b090a) (w 0x2cda00cc02307a5 0xa3c666401b9b62 0x2d32011c5f501d2 0x7945794027838e))) (q (q (w 0xc62498b40805b 0x2a201bc5011719 0x140de404581c6 0x1b623a8c2280c3) (w 0xf4037c00505f1 0x19dc10b852b062e 0x142f884e10caa 0xcd403b80be810b)) (q (w 0x1de00280ef0026 0x127403f81a90a3d 0x256002808109c2 0x9640d0805303ad) (w 0x17240be4053800a 0xa1c16d8267024a 0x1400e409d800a 0x111c1c98018803b)))) (q (q (q (w 0x2ae404881468033 0x1640da80bd0446 0xec0278ddf07a6 0x111c1c98b4d0606) (w 0xb40f280ef0bea 0x223a01dc005050e 0x36c40cd404f88de 0x2cc4f98733097e)) (q (w 0xd7c12686e30dce 0xd0426280610f9a 0x22445bd887f1062 0x1d7c04e846f103e) (w 0x1418e4091809e 0x6040278091014f 0x247417d409188de 0xd0441c824d19d6))) (q (q (w 0x20c442084e50322 0x7443b88910ebe 0x2a60028091009e 0x58c2fe83250075) (w 0x244027801d099a 0x2ae00280a9103e 0x131425f8db10c79 0x1a1434386e70e6e)) (q (w 0x59c31580268163 0xec016845f0446 0x3f40568327023e 0xa1c05587cd0162) (w 0x7444880a9103e 0x13c22381630ad2 0x1334048884110fe 0x76002875f1062)))))) (q (q (q (q (q (w 0x1dc424a86e90c79 0xccc26284bf139a 0x9e210824b0b02 0x254c09f81cf0dc9) (w 0x4c40f80a98682 0x9c43b85f109c2 0x210443f81bd0f9a 0x222421088310496)) (q (w 0x13c00e8891000a 0xc7423781810122 0x41200ec005009e 0x14040863b08b6) (w 0x47c6918a8e804f 0xa1c16d813b0b92 0x35f415a87a3103e 0x12bc013888910ee))) (q (q (w 0x4645e3404f800a 0x68c12b805b0afe 0x1843bf811f0b0a 0x4c40f80a10102) (w 0x4ec270849d0b5a 0xd046a487a3000a 0x9c4448013103e 0x207c06c8005095e)) (q (w 0x130c433804f0026 0x7442b81630f6a 0x307a013c005111e 0x9c448404f803a) (w 0xd41b140279062 0x1704291823510ee 0xc5c215859511fe 0x47c2ef860f0b62)))) (q (q (q (w 0x13942b4863b1a6a 0x215c0b187b51082 0x12bc0138831003a 0x14447804f10ce) (w 0x18c3718a42806b 0x13940098877009f 0x1cc002824b1082 0x58c3da801d10ae)) (q (w 0x9c01a88890496 0x58c44781551062 0x11740bd4027803a 0xa02dc171006b) (w 0x9c4cd801d0986 0x343ff40639126 0x3772039c00508a2 0x9c00e800302c6))) (q (q (w 0x47c11481488123 0x2042f782870186 0x2860028451001a 0x205c15a831d104d) (w 0x284261886510be 0x34228807307be 0x7400180910002 0x14031802708e6)) (q (w 0x172468883308143 0x205c2f7828705be 0x284261885f1752 0x7400180910002) (w 0x14031802708e6 0xc244de887a8143 0x431a852f00e6 0x285c4464073800a))))) (q (q (q (q (w 0x2ae1cf807301b2 0xb7c38186870b65 0x223441189bf0bde 0xe7c03980ab000a) (w 0xc03180910142 0x23200ec027003a 0x744354063801a 0x7601380a108e6)) (q (w 0x21ea031c00500c5 0x9c00080a1003a 0x9e2618c30803b 0x9e013880f0595) (w 0x1b2039c0050651 0x113a036c5f70986 0x6a427c408d8516 0x7430b849d00fe))) (q (q (w 0x2242048c0050102 0x5fc4a840a1804e 0x62c66440ab800a 0x33ca05ac2bd0572) (w 0x14c1e9839300aa 0xc4c0998065007a 0x116c04080c9017a 0x3041574053800a)) (q (w 0x1460440558516 0x2de0578c4880cb 0x2bd418381610d65 0x1ba445088ad0d6e) (w 0x1c0c37d86f90926 0x7c57e87d5097e 0x1e8c21180fd156a 0x21fc5bd80d500a6)))) (q (q (q (w 0x21dc30284c50682 0x1f34050801d010a 0x14e05080fb000a 0x12fc57a83070601) (w 0x22b4373873702c2 0x19f434286871142 0x21fc5bd80530cfe 0x21dc30284c50682)) (q (w 0x19344b6801d010a 0x181430b83590682 0x15a029c867003a 0x3c1158adb0796) (w 0xf7c00381ed06a6 0xba413781b703aa 0x3cc15880531062 0x214040845b0142))) (q (q (w 0x3e4448891000a 0x12fc3cc8b25053d 0x28c4828c6b0aae 0x1314302887f10ee) (w 0x6428f40538842 0x2f402984e1093a 0x2dec1a082a10f9a 0x14433800f003a)) (q (w 0x12fc0a740199122 0x16042628c6b0b46 0x1dac2cf889116f6 0x1cac39888a1115a) (w 0x21dc24b8bf10e5a 0x20c403280950f9a 0x3c2ce84210032 0x21fc00e861710ce))))))) (q (q (q (q (q (q (w 0x152007c85708da 0x34cc0ea4019800a 0x116c13783df000e 0x1404082e90032) (w 0x1561a0889080a7 0x15e0508729001d 0x1fc2a780d90f51 0x7402a805710ee)) (q (w 0x14050800f0102 0x15e270809080ab 0xe7c4c581a71121 0x222402b80d910ee) (w 0x3c02a883100a6 0x2cda007c0a1003a 0x2274399814509de 0x3f417d86a30d56))) (q (q (w 0x6442a58b271072 0x14e002834116f6 0x363442184f30031 0xf42c98d2f18ce) (w 0x1a941ef806f1692 0x17c432a852302e6 0x14c43b84e10cee 0x7430b84e50c9a)) (q (w 0x11b443380c910fe 0x3c15883590592 0x224400280a101e6 0x15e032883080ab) (w 0x224202ac7cd00aa 0x1084054406f98b6 0x13842f888910496 0x74007806f10ee)))) (q (q (q (w 0x11b443380551112 0x20c202ac7cd00ae 0x9d444840579812 0x13bc591406f892e) (w 0xbec0a686ab0e66 0x6445bd80fd1092 0x1aec129407f800a 0x134400d81f50846)) (q (w 0x1cdc10887530386 0x1a1c47d88ad0d52 0x6445bd867d0d06 0x6c03f80fa8037) (w 0x1bc448801b892e 0x15443f801d09ca 0x3072037c00f0142 0x7c4ac86ad0d32))) (q (q (w 0x279c3ea87370746 0x1bc2108973139e 0x3c5bd84e50322 0x15400e84970142) (w 0x2341e9401f800a 0x2b6c5c4846b03c2 0x111c29181730156 0x1be00285f109c2)) (q (w 0x1a1c4f884c506f5 0x72c39b80af0166 0x1bc4448973139e 0x7424b80a116f6) (w 0x215c00f887700aa 0x7e42b81811122 0x16402183af04f1 0x1184079826080ab))))) (q (q (q (q (w 0x1fe050801f00df 0x2acc33e857f0701 0x2161a080d901f6 0x117c02884f316fd) (w 0x148c06485d90a0a 0x28d40d9408d800a 0x27bc63380550a32 0x1542c9805080ab)) (q (w 0x4dc3d18437011a 0xd641a082c90a2a 0x12c406c80f30562 0x224427085230156) (w 0x21dc03f886708c2 0x3c050801f1752 0x1560028057000a 0x36426484c706b9))) (q (q (w 0x15402b88911112 0x3c050801f003a 0x18140424055800a 0xf40e4837680af) (w 0x122408781111086 0x148c055837d0e1e 0x175432a804709c2 0x170a03fc0050bb2)) (q (w 0x1fc215859106d2 0x130c43383290c8e 0x21dc29180571062 0x284007801f1752) (w 0x1c3a02bc005003a 0xf41be800b08a6 0x15c0fc85930b22 0x138433e889d1136)))) (q (q (q (w 0x148c26188670caa 0x7c0078ba910ee 0x36407d80050142 0x219c01980a1003e) (w 0x15e448801f0986 0x2dec35b8ce90169 0x2ca420880b880ff 0x219c0198d5f1062)) (q (w 0x1dac17a87a30986 0x1aa44ee80571112 0x36400780fb0d06 0x21600280a1003e) (w 0x15fc319814f0b45 0x20645748397081e 0x19f4456860516f6 0x23607d86830ed6))) (q (q (w 0x8403f82431611 0x23420d815b0166 0x142c698801500f6 0xbd43d180850706) (w 0x1aa44ee876b098e 0x3ec33e8683113a 0x36443f8b7b09ca 0x130c43380330992)) (q (w 0x1f3402b8889003a 0x284007801f00aa 0xa141c3807e802b 0x18c42d14085898e) (w 0x2ba4042834518de 0x13240148b7b0782 0x2d2014c0d9098e 0x4bc19c804703e6)))))) (q (q (q (q (q (w 0x106c03886b70082 0x1d401980290822 0x1dac26382f50f46 0x1a0c44e86a913ba) (w 0x32c60888430cfa 0x230c00a80ad0182 0x2dec26484c310ce 0x22246af883110fe)) (q (w 0x154007801d00ae 0x14050801f01b2 0x314022400f9122 0xf4a00ac0050bea) (w 0x1c0ea83df0086 0x7640f48546800f 0x140d282db03aa 0x172407883d2803f))) (q (q (w 0x88418c80d10046 0x1414387c50f82 0x1411083288047 0x116c13780068053) (w 0x1e00280810032 0x17c2a3825503a5 0x140d280810522 0x207c00a8c1e8087)) (q (w 0x11d41654045801e 0x93a022c7b5008a 0x222404f802f03d2 0x7c021845b1062) (w 0x172442b8843073e 0x20416d809d0032 0x207c0098877050e 0x60a017c005001e)))) (q (q (q (w 0xec3ae87a3002e 0x3cc189803d00ee 0xd640228447005e 0x4c00e846d10ce) (w 0x3c40f8287064a 0x5e3e680050192 0x9ac0ee82130b35 0x4c0da802d0ada)) (q (w 0x1b5c00285f5050e 0xe41d1892d0822 0x1e8c05780df019e 0x60c07e884901f6) (w 0x5c08a84970162 0x210443f86170c9a 0x111c0098877005e 0x11b44338359008a))) (q (q (w 0x74007881f10ae 0x5e4448891000a 0x5c1258c8d1121 0x4c43b802f003a) (w 0x207c42b846d10ce 0x28ea00bc005001e 0x88418c8ccd0b92 0x215c2fa80171062)) (q (w 0x14007881f050e 0x5c0378044802f 0x45c0058664805b 0xcc09b84b116e6) (w 0x10fc3c94039800a 0x3ec1c9857d0cfa 0x14401c80cf1a46 0x21dc19284b103ca))))) (q (q (q (q (w 0x207c02280170026 0x140168867001e 0xf1c088870e8073 0x32da01dc13b0256) (w 0x131c21488a10932 0x3ec40c867f0992 0x79401d803c8087 0x2c5bc80588077)) (q (w 0x1d403d809706fa 0xec13580250412 0x3c40f80331b3a 0x4ec21b804501e6) (w 0x1d641c38e108017 0x277432f84c707fa 0x1cd4341833d163a 0x2b407e8d63190a))) (q (q (w 0x33c06980d70016 0x1f3403587a30086 0x21fc00e84e50072 0xe7c022802f1082) (w 0x207c0098877002e 0x16740168867001e 0x13a005c891000a 0x139400588890496)) (q (w 0x4c43b802f1082 0x11400b800f103e 0x1974196400b800a 0x348c1ed815b0042) (w 0x1a8c37c8e11077e 0x22242648107098e 0x139426188670052 0xbc420887f003a)))) (q (q (q (w 0x4c43b8017073e 0x2c41882210b92 0x14007881f050e 0x3e619800b9122) (w 0x181402985410ac5 0x5e237800a8027 0x13dc14485b7047d 0x141425382af00c6)) (q (w 0x216c1a08d63015a 0x6422883df07a6 0x14040800b001a 0xe345cf84f68043) (w 0x7430b8297094e 0x8d40db4025800a 0x3243e286d711a2 0x8442a8421004a))) (q (q (w 0x185c040800d08a2 0x20541ac8001003a 0x5c00584731096 0x216a010c005001e) (w 0x11cc42580210026 0x139400b8815109e 0x3c0058001003a 0x3400388248027)) (q (w 0x86002800b08de 0x11cc425801b0111 0x213c412885b03fe 0x8400b881510a2) (w 0x400e84e50b3a 0x14009800f0016 0x17c12a823e8037 0xf7c1e98021861a))))))))) (q (q (q (q (q (q (q (w 0x342288019104a 0x14005808108de 0x1f144ac89e6805b 0x1acc35a8c090062) (w 0x5bc1cd83a30486 0xd1442884210e02 0x6442c0874b068e 0x212c42d80050c0a)) (q (w 0x213c412885508e6 0x6c0168017102a 0x400e800f0026 0x2a009cb7b0016) (w 0x4c3dc80178a6e 0xbca00dc00b08ee 0x3641a084c31a1a 0xc4c12c823e805b))) (q (q (w 0x2342017c00500a2 0x6dc11a82711396 0x21ac01787cf0dae 0x11cc000801d0c2e) (w 0x20400c83d306b2 0x2c006845107be 0x1b9c4c7402f800a 0x3dc36b8685036e)) (q (w 0xbc01280ad0192 0x7430b80d9005a 0x11cc00d80130002 0x3422883590102) (w 0x1efa00dc0050016 0x207406484210056 0xe7c261802f004a 0x11cc00d881b102e)))) (q (q (q (w 0x74040800d08a2 0x1400580010026 0xae5d4885e8037 0xaa00bc0170025) (w 0x400b84c308e6 0x5e00d80130016 0xae00b8baf0015 0x6c00580010d79)) (q (w 0x5e009802b002e 0x5c00dcd690025 0x14e400940178016 0x1c50a402b8016) (w 0x2c0098017001a 0x130c6234007800a 0x1c5d4882b0c2a 0x5c00580010a5e))) (q (q (w 0x1e00280130056 0x130c4468421147d 0x4c01580d9073e 0x340038025015a) (w 0x14005808108a2 0x1e009800b03c6 0x1c0098ba90055 0x4c00580010f42)) (q (w 0x96242800a800f 0x11cc1e98021104d 0x34228801907be 0x86002800b0102) (w 0x840098ba90049 0x1c0438017000e 0x2c00d800b0002 0x4e1f5800a800f))))) (q (q (q (q (w 0x20400c801f07a5 0x2c16f82870b92 0xa941b94017800a 0x16ca00dc0050192) (w 0x216c00d87c50162 0x6e002883710fa 0x15e46e186d700b5 0x185c261804b0722)) (q (w 0x11bc00b80130036 0xa1c2e48aff0a5e 0x2c00385ef05be 0x11bc50f8005003a) (w 0x6e005800715fe 0x5e0058451002d 0x1f200fc52d07a5 0xe44010c37302ae))) (q (q (w 0x2154125803f015a 0x42f7846f109e 0x5c00582df0036 0x960028007001e) (w 0xcfc01180cf03b5 0x11bc42a88251812 0x17bc00e800f004a 0x1400580070036)) (q (w 0x7e072801e801f 0x17bc2bc80c90041 0x23443f9800505be 0x4c4c3824b0842) (w 0x6c0078017003a 0xcfa009c00b000e 0x4c50a8291003e 0xa1c2e485ef001e)))) (q (q (q (w 0x14003800b05be 0xdcc01a81e4801f 0x14bc2398d1105ce 0xb7c14385c90bde) (w 0x1400780070016 0x241419c80c28027 0x1400087b30f72 0x7e0c48a8c8037)) (q (w 0x1aa437381c306c2 0x6c2d986830d0a 0x172419b824b0bde 0x3c00982df050e) (w 0x5c00e800b08ee 0x3c6fb8005000e 0x344419f40138016 0x17242f7801308e6))) (q (q (w 0x1c00782df050e 0xaba003c0050016 0x140ff400b800a 0x4e0028220801f) (w 0xc6200bc0050619 0x14064401b800a 0x8600280c0803b 0x2ea011c0050195)) (q (w 0x141434025800a 0xb600282888057 0xdca017c0050629 0x140284031800a) (w 0xd600283908067 0xf3201cc00500bd 0x141eb403b800a 0x10e002811e807f)))))) (q (q (q (q (q (w 0x1e9a022c0051569 0x142964047800a 0x146002858c809f 0x1842029c0050b65) (w 0x1412d4055800a 0x16e00282de80af 0x5a202fc0050621 0x142824063800a)) (q (w 0x36002800c80d7 0x5d2037c00505d1 0x1416d4071800a 0x1de002832680eb) (w 0x13203dc005047d 0x1463e404d800a 0x206002826680fb 0x1ca002c0050399))) (q (q (w 0x2ea442b407380de 0x1a3404d8b96810b 0x239c1e1828305fe 0x2264cd888e810f) (w 0x23612182390d65 0x2a841cb857f0d95 0x22744568927057a 0x25619c804e8123)) (q (w 0x245403e870b0049 0x19e434a821b01fa 0x13bc3588669010e 0x12fc55084c515e2) (w 0x22844f987331556 0x1b9c44e88ad0e7a 0x33ac36f86e10dc6 0xd04438896d10fe)))) (q (q (q (w 0x223a012c0070c0a 0x91c591407d80c2 0x1ccc4958db10166 0x25c03e87cc812f) (w 0x33ac37186e713e6 0x2dec40f887f004a 0x20c40038c35008e 0x8c1e9402590ce)) (q (w 0x1c4005407d8042 0x8401840238046 0x2040118a3b07a6 0x543da804700ea) (w 0x1c012802b0bea 0xb340cf8042802b 0x8603a807703ca 0x56433801510ad))) (q (q (w 0x96080889f09dd 0x1e40048adb025d 0x104421187a30272 0xe400b822d06a6) (w 0x219c03287cd0c0a 0x12200bc889111e 0x1ccc6ad404980de 0x17c3c187a30f16)) (q (w 0x192402487cd092e 0x181443880170b3a 0x1c0378867111e 0x1ed442b8867008e) (w 0x29c003801502c6 0x22740434015802a 0x25e436f86e10abe 0x5e01281df06be))))) (q (q (q (q (w 0x5a012c46f0029 0x20dc08a84bf098a 0x1374001860510a2 0x1c1a0884d09da) (w 0xa940184017802a 0xac006801d0046 0x209400b88150bde 0x1f200bc015004a)) (q (w 0xc601882d3034a 0x17bc0158023054a 0x1e343748ceb102a 0xc3e2849712ca) (w 0x3400b8025104a 0x5e00a87b1002a 0x17c3ce84230459 0x215432180650f8a))) (q (q (w 0x212c3028017001a 0x12601280150006 0xd3424b80650f89 0x13b4426884b0092) (w 0x5400b80250006 0x11c3d64003800e 0x9442580030aca 0x1c4384003800e)) (q (w 0x5e2618002802b 0x9603a819f155d 0x12603a81a519c5 0xac0118d230041) (w 0x1f202fc0750043 0xe7c179404f809e 0x217c165834101b2 0x5c00188670002)))) (q (q (q (w 0x2cbc0c9815280e3 0x131c54985891c22 0x226c47d89dd1806 0xe7c029867d0d06) (w 0x205c02d80690bde 0x20ec165885d00e2 0x219c000885f10c2 0x1c00b88690006)) (q (w 0x1a4053882680d3 0xaf2034c01710d2 0x22744568927006e 0xc00b82cb01b2) (w 0x16ec16540378682 0xdc33e80170006 0x5c413800110be 0xc201bc0690c0a))) (q (q (w 0x6246ac40318056 0x16c01580cf05a6 0xb2c08e88fb0bde 0x217426e88611076) (w 0x5c000885f0006 0x19f40294071800e 0x205c02d85ef00e2 0xb2c4138867006e)) (q (w 0x34fa01bc01700d2 0x5c43340538932 0x28bc1038a9280e3 0x1de003839f11f6) (w 0xec2e283f508bd 0xef405684110706 0x19f437c80f5077e 0x11142ec85db00ee))))))) (q (q (q (q (q (q (w 0x3645d4853b04de 0x3c03486170596 0xc1cf88650c86 0x5c42e800110be) (w 0x1de003803700e2 0x23ec54981890fb5 0xac001801710ba 0xac5ad4081800e)) (q (w 0x55c5f385c0810f 0xe401a825d14fa 0x104404380f5015a 0x19f437c873b077e) (w 0x205c01585ef0102 0x217c26e839f00ee 0x1c4000800f0c86 0xc1658865006e))) (q (q (w 0x3e003801710ba 0x2a14635846319bd 0x181447d88ad034e 0x217c2c084dd00d2) (w 0x3c42e88670002 0xe0038003002e 0xc01bc7811575 0x3c00b885d00d2)) (q (w 0x7c6354003800e 0x1a447d88ad150a 0x2174000885f0b02 0x17bc02d802b001e) (w 0x5c4338003102e 0x1a40078037000e 0xe003801710ba 0x11cc00a400f88da)))) (q (q (q (w 0x23c01240158006 0xac01180330a26 0x7e2398002802f 0x32e2012c0730005) (w 0x207a007c003001e 0x16e03a80378ae2 0x7f413a805312f1 0x210443f800f0f9a)) (q (w 0x14e00a86050682 0xe7c26389270131 0x77c02981150992 0x210443f8003099a) (w 0x18141a0800f01b2 0x346c5504069802a 0x22744568927057a 0x1a443b84f11316))) (q (q (w 0x223c034c34101b2 0xc007846100b6 0x1d440f806f1062 0x8440f405b804e) (w 0xc26680890ae2 0x16c034802188c2 0x142034c00f004e 0x1f41e9803b021a)) (q (w 0x2b46b1403b8046 0xec0248339007e 0xac01180171a46 0xd6430b8069103e) (w 0x3c013805b0042 0x5c0128830802f 0x14c11b814a802f 0x61402640218682))))) (q (q (q (q (w 0x2cec0048067072a 0xcc0f381ed00f2 0x7428a87a3086e 0x8400381370962) (w 0xd041648571111e 0x5c230800306b2 0x9c40f80d901e6 0x157c0b24009801e)) (q (w 0xae403f86610b9e 0xfa444e83c31552 0x19fc33e818f0e7a 0x7606c80fb1072) (w 0xdf458a85910419 0x1e8c21b82730e0e 0x133426484c7003a 0x223c420887f002a))) (q (q (w 0x21dc03287cd0376 0x20c409e8647010a 0x5c40f80030012 0x1c0078461004e) (w 0x164c1068b3a803b 0x191c21b82730072 0x239a010c007027a 0x22841f486a902da)) (q (w 0x19fc34184c9098e 0xd1401087a301f6 0x1f3443b801d068e 0x5c2308065010a) (w 0x207c06c884110fe 0x223c302800f004e 0x2441880150376 0x1b4438440098006)))) (q (q (q (w 0x1324263855d0dc6 0x1814007897906be 0x2b5c22f401d802a 0xb5c6b085d910ee) (w 0x62405680cf1252 0x2f7c3f685150dc6 0x861ab802b170a 0x300402c81131755)) (q (w 0x1e46ce8a351326 0xac21b813b04be 0x96003835700c2 0xee64f891d1c05) (w 0x1741e08d810115 0xec615841d070a 0x1e8c1248021067a 0x18410787cd004a))) (q (q (w 0x21fc00784af0086 0xa441880f31082 0x9c00a80090006 0x315c0224021802e) (w 0x24f44f98b0501f6 0x9244b780830dc6 0x1e8c21b812c804b 0x1f340198357004a)) (q (w 0x9601488311082 0xe1457b867f03dd 0xcf43578c2b0aba 0x2b0c012801d0686) (w 0x54010888f0c0a 0x210443f8017001e 0xc0148831004e 0x222400184730012)))))) (q (q (q (q (q (w 0x3a004c00308e6 0x11cc01b40178992 0x7600784610006 0x25e2010cc5d1a99) (w 0x1544302881f0682 0xc266801d0112 0x5600f80150012 0x76001847302b1)) (q (w 0xacc47d8cc50ba5 0x4446c87810f0e 0x242c084dd1576 0x21c440f8605001e) (w 0x460038015003a 0x3b41c28389016d 0x1e43d18a6b01ea 0x5c2bf84c70466))) (q (q (w 0x21fc004800f1542 0x5e00381a310e2 0x15c03c80a50e71 0x168c20884250f46) (w 0xd4c07380170c62 0x21c42a880390036 0x1bc03287cd0012 0x16aa00bc0070006)) (q (w 0x5c11a826d03a2 0x1c00488710aa2 0x22b4494876b1186 0x1e043c387890d0e) (w 0x4443b8abb0f1a 0x2dec0048003099a 0x28406c8871003a 0x54418800f103e)))) (q (q (q (w 0x460018473000e 0x22ca00bc0150039 0x2aea00dc4990836 0x6c35b808d18da) (w 0x24426383450c62 0x167417b84c91316 0x242a880d90c0a 0x21c4008800f10fe)) (q (w 0x1c050801716f6 0x5441880650f9a 0x207a008c00308e6 0xc26680111bb2) (w 0x1334044805f0023 0x15546d540158006 0x24c47186b70dd2 0x35341cf84c70ea2))) (q (q (w 0x210443f858109ba 0x5412584c910e2 0x3c001800902b2 0x61c5214017800e) (w 0x4401580090086 0x1ed400a801710ee 0x1334044815900da 0x8400740038006)) (q (w 0x1c00488710006 0x17cc6918030801f 0xac011800f10ee 0x2aea00ac01100ea) (w 0xc4388a43118a 0xe00380150012 0x20c4009834f0071 0x3c43b80110056))))) (q (q (q (q (w 0x2244001c01f0006 0xe7c66584808013 0x36458c400f8006 0x130463b8e0a8023) (w 0x89200ac4bd092a 0x1d400c83d30082 0xc0b187b8802f 0xbc12c807a8037)) (q (w 0x704035807d0086 0x25ca00ec00d088a 0x11bc42d80150022 0x21ac03087cf110a) (w 0x2234001889308e6 0x2dec0048893003a 0x4600188230036 0x27da00ac46f0011))) (q (q (w 0xf4016800b015a 0x74c11a825704c6 0x25f43d2818905ba 0x216c06c839f001e) (w 0x12c00c8011002a 0x4411887b10e6 0x6c5bd8009001a 0x13a007c0070006)) (q (w 0xc40118035002e 0x17bc015800d0096 0x3e0018009001e 0x46450859f00c5) (w 0x3e001800f1069 0x6dc0ea81a100f9 0x111429d826f00d6 0x3c004800d0002)))) (q (q (q (w 0x3c0538892801b 0x23ec69e40158006 0x376c396872b0022 0x344468015092e) (w 0x21cc26e88851046 0x1943e7800110f6 0xc004800f0096 0x17bc002400d800e)) (q (w 0x21ac0078009001a 0x1600484730006 0x11c35e80011121 0xc411886b0036) (w 0x358a000c007000a 0xd4056807d012a 0xc02a87b91122 0x1f40d586a6800b))) (q (w 0x20d4009800b0072 0x12c000802b000a 0x18dcf0006 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h4 h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h94 h106 h108 h122 h127 h188
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732400 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R u47 (R u37 Z1972 37) 47),(R Z3100 u122 122)⟩,⟨⟨Z345,(R Z4157 u60 60),Z345,Z345⟩,(R u57 Z1245 57),(R u47 (R u37 Z2287 37) 47),Z3434⟩,⟨(R (R Z640 u5 5) u15 15),(R u94 (R u85 Z1475 85) 94),Z2613,Z3658⟩,⟨Z930,(R u101 (R u65 Z1704 65) 101),Z2811,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1154,(R u36 Z2028 36),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z437 65),(R u94 Z1315 94),(R u106 Z2356 106),Z3506⟩,⟨(R u94 Z703 94),(R u94 Z1541 94),Z2646,Z3742⟩,⟨Z968,(R u36 Z1774 36),Z2875,Z3910⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4097 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R u57 Z2076 57),Z3307⟩,⟨(R u106 Z495 106),Z1369,(R u47 Z2387 47),Z3564⟩,⟨Z818,Z1560,(R u37 (R u21 Z2716 21) 37),Z3780⟩,⟨(R (R (R Z1013 u4 4) u28 28) u52 52),(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),Z2909,Z3946⟩⟩,⟨⟨⟨Z284,Z4135,Z284,Z284⟩,Z1219,Z2170,Z3327⟩,⟨Z541,Z1425,(R u121 Z2516 121),Z3615⟩,⟨Z899,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2773,Z3824⟩,⟨(R u21 Z1050 21),(R u37 Z1909 37),(R u121 Z2941 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4035,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z1996 101),(R u57 Z3112 57)⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4162 u60 60),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,(R u121 Z1268 121),(R Z2325 u111 111),Z3445⟩,⟨(R u79 Z647 79),(R u85 Z1490 85),(R (R Z2619 u52 52) u59 59),Z3665⟩,⟨Z936,(R u36 Z1728 36),Z2823,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),Z2035,(R u94 Z3199 94)⟩,⟨(R u65 Z450 65),(R u94 Z1326 94),(R u106 Z2362 106),Z3512⟩,⟨(R u79 Z771 79),(R u94 Z1545 94),Z2678,Z3756⟩,⟨Z972,Z1791,(R (R Z2884 u52 52) u64 64),Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4102 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1199,(R u121 (R u106 Z2096 106) 121),(R Z3311 u127 127)⟩,⟨(R u106 Z504 106),Z1375,(R u47 Z2399 47),Z3570⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1579 u15 15),(R u101 (R u85 Z2742 85) 101),Z3786⟩,⟨Z1019,(R u101 Z1891 101),(R u57 Z2924 57),Z3953⟩⟩,⟨⟨⟨Z289,Z4139,Z289,Z289⟩,Z1223,(R u108 Z2205 108),Z3334⟩,⟨Z554,Z1431,(R (R Z2562 u52 52) u58 58),Z3619⟩,⟨Z904,(R u94 Z1643 94),Z2790,Z3828⟩,⟨(R u85 Z1062 85),Z1931,(R (R u121 Z2945 121) u122 122),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4047 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),Z2011,(R u121 Z3138 121)⟩,⟨⟨Z402,(R (R Z4166 u60 60) u127 127),Z402,Z402⟩,(R u121 Z1280 121),Z2339,Z3456⟩,⟨(R u79 Z660 79),(R u94 Z1530 94),Z2630,Z3672⟩,⟨Z945,Z1757,Z2838,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),Z2051,(R u47 Z3231 47)⟩,⟨Z462,Z1341,(R u106 Z2368 106),Z3522⟩,⟨(R (R u79 Z776 79) u111 111),(R u94 Z1549 94),Z2686,Z3761⟩,⟨Z982,Z1811,Z2889,Z3932⟩⟩,⟨⟨⟨Z139,Z4127,Z139,Z139⟩,Z1205,(R u121 Z2109 121),(R Z3315 u127 127)⟩,⟨Z515,Z1390,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3577⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1585 79),Z2764,Z3792⟩,⟨Z1031,(R u101 Z1896 101),(R u57 Z2928 57),Z3982⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4145 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1227,(R u108 (R u106 Z2253 106) 108),Z3341⟩,⟨Z558,Z1439,(R (R Z2567 u52 52) u58 58),Z3639⟩,⟨Z921,Z1657,Z2794,Z3832⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),(R u121 Z3039 121),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4057,Z35,Z35⟩,(R u21 Z1141 21),(R u36 Z2022 36),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u1 Z408 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2349,Z3495⟩,⟨(R Z693 u16 16),(R u94 Z1537 94),Z2642,Z3719⟩,⟨Z957,(R u36 Z1770 36),(R Z2856 u127 127),Z3886⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,Z1189,(R Z2058 u100 100),Z3303⟩,⟨Z476,(R (R Z1364 u28 28) u59 59),(R u106 Z2374 106),Z3546⟩,⟨(R u79 Z811 79),Z1553,(R Z2697 u100 100),Z3773⟩,⟨Z989,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2901,(R Z3939 u127 127)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4131,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1215,(R u108 (R u106 Z2154 106) 108),Z3321⟩,⟨Z522,Z1421,(R Z2485 u111 111),Z3591⟩,⟨Z894,Z1606,Z2768,Z3817⟩,⟨Z1039,Z1905,(R u121 Z2937 121),Z3998⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4152,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1234,(R u108 Z2268 108),Z3417⟩,⟨(R (R (R Z589 u4 4) u28 28) u44 44),Z1446,(R Z2591 u122 122),Z3652⟩,⟨Z925,(R u37 (R u1 Z1678 1) 37),Z2802,Z3854⟩,⟨(R u21 Z1083 21),Z1957,(R u108 Z3088 108),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4031 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u94 (R u85 Z1107 85) 94),(R u101 Z1985 101),Z3105⟩,⟨⟨(R u79 Z346 79),Z4158,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1248 57),(R u47 (R u37 Z2291 37) 47),Z3436⟩,⟨(R (R Z642 u5 5) u15 15),(R u94 (R u85 Z1481 85) 94),(R (R Z2615 u52 52) u59 59),Z3660⟩,⟨Z931,Z1712,Z2812,Z3874⟩⟩,⟨⟨⟨(R Z61 u4 4),(R Z4064 u127 127),(R Z61 u4 4),(R Z61 u4 4)⟩,(R u85 Z1156 85),(R u36 Z2029 36),Z3192⟩,⟨(R u65 Z440 65),(R u94 Z1319 94),Z2358,Z3508⟩,⟨(R u94 Z705 94),(R u94 Z1542 94),Z2674,Z3745⟩,⟨Z969,(R u36 Z1775 36),(R (R Z2880 u52 52) u64 64),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4098 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1195,(R u57 Z2080 57),Z3308⟩,⟨Z499,Z1370,(R u47 Z2388 47),Z3566⟩,⟨Z819,Z1562,(R u37 (R u21 Z2719 21) 37),Z3782⟩,⟨(R (R (R Z1014 u4 4) u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),Z2910,Z3948⟩⟩,⟨⟨⟨Z286,Z4136,Z286,Z286⟩,Z1220,(R u47 Z2181 47),Z3328⟩,⟨Z548,Z1427,Z2537,Z3616⟩,⟨Z901,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2776,Z3825⟩,⟨(R u21 Z1052 21),(R u37 Z1910 37),(R u121 Z2942 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u94 (R u85 Z1111 85) 94),(R u101 Z1997 101),(R u57 Z3117 57)⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z4163,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,(R u121 Z1271 121),Z2329,Z3447⟩,⟨(R u79 Z648 79),(R u85 Z1493 85),(R Z2620 u59 59),Z3666⟩,⟨Z941,(R Z1737 u42 42),Z2824,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),Z2045,(R u94 Z3200 94)⟩,⟨Z455,Z1328,Z2365,Z3514⟩,⟨(R (R u79 Z773 79) u111 111),(R u94 Z1546 94),Z2680,Z3758⟩,⟨Z979,Z1808,(R (R Z2885 u52 52) u64 64),Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,(R u121 (R u106 Z2100 106) 121),(R Z3312 u127 127)⟩,⟨(R u106 Z505 106),Z1384,(R u47 (R Z2406 u15 15) 47),Z3572⟩,⟨(R u21 (R u1 Z842 1) 21),Z1580,(R u101 (R u85 Z2745 85) 101),Z3787⟩,⟨Z1020,(R u101 Z1892 101),(R u57 Z2925 57),Z3954⟩⟩,⟨⟨⟨Z293,(R Z4140 u127 127),Z293,Z293⟩,Z1224,(R Z2222 u111 111),Z3335⟩,⟨(R u79 Z555 79),Z1433,(R (R Z2563 u52 52) u58 58),Z3620⟩,⟨Z906,(R u94 Z1645 94),Z2791,Z3829⟩,⟨(R u85 Z1065 85),(R u101 Z1932 101),(R u121 Z3027 121),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4049 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),(R u36 Z2016 36),(R u121 Z3150 121)⟩,⟨⟨Z403,(R Z4167 u127 127),Z403,Z403⟩,Z1282,Z2343,Z3458⟩,⟨(R Z669 u69 69),(R u94 Z1532 94),Z2636,Z3689⟩,⟨Z946,(R u106 Z1758 106),Z2839,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4077,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,Z2052,(R (R Z3233 u59 59) u64 64)⟩,⟨Z470,Z1352,Z2370,Z3524⟩,⟨(R u79 Z805 79),(R u94 Z1550 94),Z2688,Z3762⟩,⟨Z983,(R Z1813 u100 100),Z2894,Z3933⟩⟩,⟨⟨⟨Z173,Z4128,Z173,Z173⟩,Z1206,(R u108 (R u106 Z2144 106) 108),Z3317⟩,⟨Z516,Z1391,(R u108 Z2478 108),Z3578⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1587 79),Z2765,Z3810⟩,⟨Z1036,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3986⟩⟩,⟨⟨⟨Z300,(R Z4147 u127 127),Z300,Z300⟩,Z1228,(R u108 (R u106 Z2261 106) 108),Z3372⟩,⟨Z565,Z1441,Z2586,Z3641⟩,⟨Z922,(R u37 (R u1 Z1666 1) 37),Z2796,Z3833⟩,⟨Z1076,(R u101 Z1938 101),(R u121 Z3040 121),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4058,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1142 21),(R u36 Z2023 36),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u1 Z417 1),(R (R Z1312 u28 28) u58 58),(R Z2350 u42 42),Z3500⟩,⟨(R (R Z694 u16 16) u30 30),(R u94 Z1538 94),Z2643,Z3721⟩,⟨Z959,(R u36 Z1771 36),(R Z2858 u127 127),Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4085,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1190,(R Z2059 u100 100),Z3304⟩,⟨(R Z484 u42 42),(R (R Z1365 u28 28) u59 59),Z2379,Z3550⟩,⟨(R u79 Z812 79),Z1554,(R Z2698 u100 100),Z3775⟩,⟨Z990,(R (R u36 (R Z1840 u4 4) 36) u44 44),Z2906,Z3942⟩⟩,⟨⟨⟨Z247,(R Z4132 u127 127),Z247,Z247⟩,Z1216,(R u108 (R u106 Z2156 106) 108),Z3322⟩,⟨Z528,Z1422,Z2488,Z3610⟩,⟨Z896,(R (R (R Z1627 u16 16) u28 28) u30 30),Z2769,Z3820⟩,⟨Z1040,(R u37 Z1906 37),(R u121 Z2938 121),Z3999⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4153 u127 127),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1235,(R u108 (R Z2274 u100 100) 108),Z3427⟩,⟨(R (R (R (R Z590 u4 4) u16 16) u28 28) u44 44),Z1447,(R Z2592 u122 122),Z3653⟩,⟨Z927,(R u101 (R u65 Z1692 65) 101),Z2803,Z3861⟩,⟨(R u85 Z1103 85),Z1958,(R u108 Z3095 108),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u101 Z1987 101),(R u57 Z3106 57)⟩,⟨⟨(R Z349 u69 69),(R Z4160 u127 127),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1251 57),(R u101 Z2310 101),Z3437⟩,⟨(R (R Z644 u5 5) u15 15),(R u94 (R u85 Z1482 85) 94),(R (R Z2616 u52 52) u59 59),Z3661⟩,⟨Z932,(R u36 Z1724 36),Z2813,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4069,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),(R u36 Z2030 36),(R u94 Z3193 94)⟩,⟨(R u65 Z443 65),(R u94 Z1320 94),Z2359,Z3509⟩,⟨(R u94 Z714 94),(R u94 Z1543 94),Z2675,Z3746⟩,⟨Z970,Z1782,(R (R Z2881 u52 52) u64 64),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1196,(R Z2086 u42 42),Z3309⟩,⟨(R u106 Z501 106),Z1372,(R u47 Z2390 47),Z3568⟩,⟨Z823,Z1566,(R u37 (R u21 Z2720 21) 37),Z3783⟩,⟨(R (R (R Z1015 u4 4) u28 28) u52 52),(R u101 Z1889 101),Z2911,Z3951⟩⟩,⟨⟨⟨Z287,Z4137,Z287,Z287⟩,Z1221,(R u47 Z2188 47),Z3331⟩,⟨(R u79 Z550 79),Z1429,Z2541,Z3617⟩,⟨Z902,(R u94 Z1633 94),Z2777,Z3826⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u121 Z2943 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R u57 Z3118 57)⟩,⟨⟨Z400,(R Z4164 u127 127),Z400,Z400⟩,(R u121 Z1274 121),Z2332,Z3449⟩,⟨(R u79 Z656 79),(R u94 Z1527 94),Z2626,Z3668⟩,⟨Z943,(R u106 Z1755 106),Z2829,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4073,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),Z2046,(R u94 Z3204 94)⟩,⟨Z459,(R u94 Z1331 94),(R u106 Z2366 106),Z3515⟩,⟨(R (R u79 Z774 79) u111 111),(R u94 Z1547 94),Z2682,Z3759⟩,⟨Z980,Z1809,Z2887,Z3930⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R u121 Z2102 121),(R Z3313 u127 127)⟩,⟨Z506,Z1388,Z2435,Z3574⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1582 79),(R u101 (R u85 Z2746 85) 101),Z3789⟩,⟨Z1028,(R u101 Z1894 101),(R u57 Z2926 57),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4141,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1225,(R u108 (R u106 Z2250 106) 108),Z3337⟩,⟨(R u79 Z556 79),Z1435,(R (R Z2565 u52 52) u58 58),Z3632⟩,⟨Z908,(R u94 Z1647 94),Z2792,Z3830⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R u121 Z3028 121),(R Z4015 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),(R u36 Z2017 36),(R Z3155 u127 127)⟩,⟨Z404,Z1288,Z2344,Z3488⟩,⟨Z671,(R u94 Z1533 94),Z2639,Z3703⟩,⟨Z954,(R Z1761 u100 100),Z2842,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4078 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2053,Z3301⟩,⟨Z471,Z1358,(R u106 Z2372 106),Z3525⟩,⟨(R u79 Z806 79),(R u94 Z1551 94),Z2691,Z3763⟩,⟨Z985,(R Z1814 u100 100),Z2897,(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z179,Z4129,Z179,Z179⟩,Z1213,(R u108 (R u106 Z2145 106) 108),Z3318⟩,⟨Z520,Z1392,(R u108 Z2479 108),Z3579⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1591 79),Z2766,Z3813⟩,⟨Z1037,(R u101 Z1901 101),(R u121 Z2935 121),Z3992⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4148,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1230,(R u108 (R u106 Z2262 106) 108),Z3399⟩,⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z1444,(R Z2588 u122 122),Z3644⟩,⟨Z923,(R u37 (R u1 Z1672 1) 37),Z2797,Z3835⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),(R u121 Z3041 121),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4061,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),(R u36 Z2024 36),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z429,(R (R Z1313 u30 30) u58 58),(R Z2351 u42 42),Z3501⟩,⟨(R (R Z697 u16 16) u30 30),(R u94 Z1539 94),Z2644,Z3722⟩,⟨Z962,(R u36 Z1772 36),Z2859,Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4086,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1191,(R Z2060 u100 100),Z3305⟩,⟨Z491,(R (R Z1366 u28 28) u59 59),(R u47 Z2383 47),Z3551⟩,⟨(R u79 Z813 79),Z1557,(R Z2699 u100 100),Z3776⟩,⟨(R (R Z1010 u4 4) u28 28),(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),Z2907,Z3943⟩⟩,⟨⟨⟨Z262,Z4133,Z262,Z262⟩,Z1217,(R u108 (R u106 Z2158 106) 108),Z3323⟩,⟨Z532,Z1423,(R u57 Z2490 57),Z3613⟩,⟨Z897,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2770,Z3821⟩,⟨Z1041,(R u37 Z1907 37),(R u121 Z2939 121),Z4000⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4154,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1239 57),(R u47 (R u37 Z2278 37) 47),Z3432⟩,⟨(R (R (R (R Z591 u4 4) u16 16) u28 28) u44 44),(R u21 Z1461 21),(R Z2593 u122 122),Z3654⟩,⟨Z928,(R u101 (R u65 Z1698 65) 101),Z2804,Z3866⟩,⟨(R u94 (R u85 Z1104 85) 94),(R u47 (R u37 Z1960 37) 47),(R u108 Z3097 108),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4033 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u101 Z1988 101),(R u57 Z3111 57)⟩,⟨⟨Z353,(R Z4161 u127 127),Z353,Z353⟩,(R u121 Z1265 121),(R u101 Z2322 101),Z3439⟩,⟨(R u79 Z645 79),(R u85 Z1488 85),(R (R Z2618 u52 52) u59 59),Z3663⟩,⟨Z934,(R u36 Z1725 36),Z2815,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),Z2031,Z3198⟩,⟨(R u65 Z449 65),(R u94 Z1325 94),(R u106 Z2361 106),Z3510⟩,⟨Z719,(R u94 Z1544 94),Z2677,Z3752⟩,⟨Z971,Z1785,(R Z2882 u52 52),Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4101 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1197,(R u121 (R u106 Z2093 106) 121),Z3310⟩,⟨(R u106 Z503 106),Z1373,(R u47 Z2394 47),Z3569⟩,⟨Z829,Z1571,(R u101 (R u85 Z2736 85) 101),Z3784⟩,⟨Z1017,(R u101 Z1890 101),(R u57 Z2923 57),Z3952⟩⟩,⟨⟨⟨Z288,(R Z4138 u60 60),Z288,Z288⟩,Z1222,(R (R Z2194 u44 44) u59 59),Z3333⟩,⟨(R u79 Z551 79),Z1430,Z2560,Z3618⟩,⟨Z903,(R u94 Z1636 94),Z2778,Z3827⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z2944 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R Z2009 u111 111),(R u121 Z3137 121)⟩,⟨⟨Z401,(R Z4165 u60 60),Z401,Z401⟩,(R u121 Z1277 121),Z2333,Z3452⟩,⟨(R u79 Z657 79),(R u94 Z1529 94),Z2627,Z3670⟩,⟨Z944,(R u106 Z1756 106),Z2830,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4075,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),Z2047,(R Z3205 u122 122)⟩,⟨Z460,(R Z1338 u122 122),(R u106 Z2367 106),Z3521⟩,⟨(R (R u79 Z775 79) u111 111),(R u94 Z1548 94),Z2684,Z3760⟩,⟨Z981,Z1810,Z2888,Z3931⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1202,(R u121 Z2106 121),(R Z3314 u127 127)⟩,⟨Z512,Z1389,(R u47 Z2437 47),Z3575⟩,⟨(R u85 (R u65 Z862 65) 85),Z1584,Z2753,Z3791⟩,⟨Z1030,(R u101 Z1895 101),(R u57 Z2927 57),(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4142,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1226,(R u108 (R u106 Z2252 106) 108),Z3339⟩,⟨(R u79 Z557 79),Z1438,(R Z2566 u58 58),Z3635⟩,⟨Z920,(R u94 Z1648 94),Z2793,Z3831⟩,⟨(R u85 Z1068 85),(R u101 Z1935 101),(R u121 Z3029 121),(R Z4016 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4056,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1140 21),Z2019,Z3158⟩,⟨Z405,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2345,Z3491⟩,⟨(R (R Z692 u16 16) u30 30),(R u94 Z1536 94),Z2641,Z3716⟩,⟨Z956,Z1765,Z2851,Z3884⟩⟩,⟨⟨⟨Z87,Z4083,Z87,Z87⟩,Z1187,Z2057,Z3302⟩,⟨Z473,(R (R Z1363 u28 28) u59 59),(R u106 Z2373 106),Z3540⟩,⟨(R u79 Z807 79),(R u94 Z1552 94),(R Z2696 u100 100),Z3764⟩,⟨Z988,(R u36 Z1819 36),Z2900,Z3938⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4130 u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1214,(R u108 (R u106 Z2147 106) 108),Z3319⟩,⟨Z521,Z1393,(R u108 Z2480 108),Z3589⟩,⟨Z883,(R u79 Z1596 79),Z2767,Z3816⟩,⟨Z1038,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z3997⟩⟩,⟨⟨⟨Z332,(R Z4151 u60 60),Z332,Z332⟩,Z1233,(R u108 (R u106 Z2265 106) 108),Z3401⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1445,(R Z2589 u122 122),Z3645⟩,⟨Z924,(R u37 (R u1 Z1677 1) 37),Z2798,Z3837⟩,⟨(R u21 Z1080 21),(R u101 Z1941 101),(R u108 Z3084 108),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4062 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),Z2025,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u65 Z434 65),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2354 u42 42),Z3505⟩,⟨Z698,(R u94 Z1540 94),Z2645,Z3724⟩,⟨Z967,(R u36 Z1773 36),Z2863,Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4087,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1193,Z2064,Z3306⟩,⟨(R u106 Z492 106),(R Z1367 u59 59),(R u47 Z2385 47),Z3563⟩,⟨Z817,Z1558,(R u37 (R u21 Z2710 21) 37),Z3778⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),Z2908,Z3945⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4134,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1218,(R (R u106 Z2168 106) u122 122),Z3325⟩,⟨(R Z538 u15 15),Z1424,Z2511,Z3614⟩,⟨Z898,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2771,Z3823⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),(R u121 Z2940 121),Z4001⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z4156 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1242 57),(R u37 Z2285 37),Z3433⟩,⟨Z618,(R Z1470 u30 30),Z2594,Z3656⟩,⟨Z929,(R u101 (R u65 Z1703 65) 101),Z2806,Z3868⟩,⟨(R u85 Z1105 85),(R u47 (R u37 Z1969 37) 47),(R u108 Z3098 108),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
