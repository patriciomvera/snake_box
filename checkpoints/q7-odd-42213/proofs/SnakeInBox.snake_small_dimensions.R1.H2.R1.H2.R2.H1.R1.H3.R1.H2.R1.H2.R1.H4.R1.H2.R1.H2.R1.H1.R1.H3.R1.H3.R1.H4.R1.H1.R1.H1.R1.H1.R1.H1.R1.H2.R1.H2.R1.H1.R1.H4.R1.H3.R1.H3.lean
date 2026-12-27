import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2735113 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 43985364631560) (lf 141304358969585) (lf 141838207991812)) (node (lf 14429905047) (lf 1843415) (lf 1474612) (lf 14429905047)) (node (lf 12685025453) (lf 9076870068535266164902) (lf 12685025453) (lf 12685025453)) (node (lf 9076653869361651826838) (lf 679987) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 2617434119) (lf 15906611405) (lf 3350935) (lf 2617434119)) (node (lf 55528088969221) (lf 16980353229) (lf 125357748158536) (lf 55528088969221)) (node (lf 1450033) (lf 136905372803241) (lf 1450033) (lf 1450033)) (node (lf 499765) (lf 17114783975) (lf 499765) (lf 499765))) (node (node (lf 79791760605864921497911300) (lf 132506252353743) (lf 3195219) (lf 79791760605864921497911300)) (node (lf 1324087979945549830) (lf 6510329948) (lf 1835104) (lf 1324087979945549830)) (node (lf 12148170899) (lf 1135037413527748780) (lf 12148170899) (lf 12148170899)) (node (lf 17114325167) (lf 2072701) (lf 17114325167) (lf 17114325167))) (node (node (lf 172051) (lf 14161584277) (lf 100066832859176) (lf 172051)) (node (lf 22542538801160) (lf 1044961022799544484) (lf 2064508) (lf 22542538801160)) (node (lf 828761849185206420) (lf 7583957040) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1630279) (lf 1040478) (lf 1630279) (lf 1630279)))) (node (node (node (lf 9798992004) (lf 13490512009) (lf 141304224751841) (lf 9798992004)) (node (lf 163848) (lf 2040033) (lf 139650057355316) (lf 163848)) (node (lf 15906218149) (lf 128108608659657) (lf 15906218149) (lf 15906218149)) (node (lf 136901614297257) (lf 2023635) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 11208302727) (lf 14966972615) (lf 3211559) (lf 11208302727)) (node (lf 95119098552453) (lf 192422991355990) (lf 138551887888456) (lf 95119098552453)) (node (lf 7583703057) (lf 9150666052578913616040) (lf 7583703057) (lf 7583703057)) (node (lf 139100906021045) (lf 16577781943) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 900812293645844612) (lf 132505178546321) (lf 3252619) (lf 900812293645844612)) (node (lf 127005338443943) (lf 17248821409) (lf 139653010145376) (lf 127005338443943)) (node (lf 32988906012708) (lf 140203907735759) (lf 32988906012708) (lf 32988906012708)) (node (lf 491568) (lf 8389361724) (lf 491568) (lf 491568))) (node (node (lf 3556941829) (lf 120960373522580) (lf 125355600674856) (lf 3556941829)) (node (lf 101716705222823) (lf 843846) (lf 139654083887216) (lf 101716705222823)) (node (lf 34088551858214) (lf 132507192107185) (lf 34088551858214) (lf 34088551858214)) (node (lf 127007486189767) (lf 140204578824415) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 11074084997) (lf 1794253) (lf 1157564758855909600) (lf 11074084997)) (node (lf 14966595727) (lf 16846135515) (lf 126456051843126) (lf 14966595727)) (node (lf 12819243183) (lf 132506789404841) (lf 12819243183) (lf 12819243183)) (node (lf 136351858458792) (lf 2056371) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 13356032135) (lf 16040714383) (lf 3350935) (lf 13356032135)) (node (lf 125905424130181) (lf 17114603743) (lf 126458199326806) (lf 125905424130181)) (node (lf 132503030833297) (lf 139104396091597) (lf 132503030833297) (lf 132503030833297)) (node (lf 1564735) (lf 1153058410315186360) (lf 1564735) (lf 1564735))) (node (node (lf 7674638247921714299016) (lf 185823237136402) (lf 117657408552976) (lf 7674638247921714299016)) (node (lf 127005875364007) (lf 827460) (lf 139653278580836) (lf 127005875364007)) (node (lf 101716973740181) (lf 140203773452463) (lf 101716973740181) (lf 101716973740181)) (node (lf 178127595151364) (lf 141304224653533) (lf 178127595151364) (lf 178127595151364))) (node (node (lf 5838659603) (lf 52232641372183) (lf 136350717116456) (lf 5838659603)) (node (lf 8560118005452542083208) (lf 131407277777063) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 101717107957927) (lf 132507057856689) (lf 101717107957927) (lf 101717107957927)) (node (lf 127008023109831) (lf 9445881521099734106302) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 13221798021) (lf 15906513101) (lf 3195139) (lf 13221798021)) (node (lf 15100813457) (lf 8389402717) (lf 138550679928886) (lf 15100813457)) (node (lf 16040452263) (lf 132506789388489) (lf 16040452263) (lf 16040452263)) (node (lf 16845889723) (lf 1126035161941164210) (lf 16845889723) (lf 16845889723))) (node (node (lf 2751537157) (lf 62128917192721) (lf 3227975) (lf 2751537157)) (node (lf 810742502202318980) (lf 17114587351) (lf 138552827412566) (lf 810742502202318980)) (node (lf 3557187603) (lf 139104127590573) (lf 3557187603) (lf 3557187603)) (node (lf 17114325179) (lf 17114816731) (lf 17114325179) (lf 17114325179))) (node (node (lf 14161191059) (lf 14698569875) (lf 136349106503696) (lf 14161191059)) (node (lf 1384489) (lf 128108474179749) (lf 138553901154406) (lf 1384489)) (node (lf 101716973625493) (lf 1144046262788145326) (lf 101716973625493) (lf 101716973625493)) (node (lf 15369609413) (lf 1153060609606779068) (lf 15369609413) (lf 15369609413))) (node (node (lf 10256777044238822162438) (lf 51682885550102) (lf 109963242962996) (lf 10256777044238822162438)) (node (lf 1532077) (lf 9076870068535266394310) (lf 1532077) (lf 1532077)) (node (lf 7010591510958326464662) (lf 8892402629997261095088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1035945575865442438) (lf 9408965512754617893054) (lf 1035945575865442438) (lf 1035945575865442438))))) (node (node (node (node (lf 1106053) (lf 13490512069) (lf 141304358969569) (lf 1106053)) (node (lf 118209782145159) (lf 1761481) (lf 131953475846196) (lf 118209782145159)) (node (lf 15906250925) (lf 9076870067985174806694) (lf 15906250925) (lf 15906250925)) (node (lf 9076653868811560468630) (lf 671794) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 4764917767) (lf 15906480269) (lf 3178761) (lf 4764917767)) (node (lf 1315079681179164676) (lf 1135030266232520908) (lf 1638472) (lf 1315079681179164676)) (node (lf 3288670225) (lf 132506789159081) (lf 3288670225) (lf 3288670225)) (node (lf 8389107765) (lf 17114783959) (lf 8389107765) (lf 8389107765))) (node (node (lf 110512261111943) (lf 132505178595473) (lf 3211615) (lf 110512261111943)) (node (lf 1324114368224616454) (lf 6510329936) (lf 131956428636256) (lf 1324114368224616454)) (node (lf 12550856883) (lf 140203907735783) (lf 12550856883) (lf 12550856883)) (node (lf 4228358193) (lf 1024092) (lf 4228358193) (lf 4228358193))) (node (node (lf 3556941843) (lf 1810629) (lf 109962437656616) (lf 3556941843)) (node (lf 26391030841352) (lf 1062975421309026468) (lf 2080894) (lf 26391030841352)) (node (lf 846776247694688404) (lf 7583957040) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 56630687899719) (lf 1040446) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 1409359877) (lf 128106595147913) (lf 141304224686305) (lf 1409359877)) (node (lf 14698373275) (lf 2040009) (lf 109963377180726) (lf 14698373275)) (node (lf 12684992653) (lf 128108608659625) (lf 12684992653) (lf 12684992653)) (node (lf 136901614280873) (lf 2023603) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 13355786375) (lf 16040714439) (lf 3309863) (lf 13355786375)) (node (lf 125905692598437) (lf 140202833862875) (lf 139651399532616) (lf 125905692598437)) (node (lf 132503030849705) (lf 139104396091621) (lf 132503030849705) (lf 132503030849705)) (node (lf 139100905971885) (lf 16577650871) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 13892722831) (lf 8855446076609906966728) (lf 3219847) (lf 13892722831)) (node (lf 100616656707719) (lf 9445746397716005126304) (lf 1867876) (lf 100616656707719)) (node (lf 32988906012692) (lf 140203907735727) (lf 32988906012692) (lf 32988906012692)) (node (lf 1613893) (lf 141304224768237) (lf 1613893) (lf 1613893))) (node (node (lf 12147925139) (lf 1761367) (lf 126455112319016) (lf 12147925139)) (node (lf 101716168319113) (lf 843814) (lf 138555109113976) (lf 101716168319113)) (node (lf 34088551858198) (lf 141303419363505) (lf 34088551858198) (lf 34088551858198)) (node (lf 113812943986823) (lf 140204578824383) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 13221568645) (lf 1794255) (lf 1157563659344281824) (lf 13221568645)) (node (lf 14966513807) (lf 16846119067) (lf 1490998) (lf 14966513807)) (node (lf 16040468655) (lf 136904835915945) (lf 16040468655) (lf 16040468655)) (node (lf 12819341499) (lf 1859795) (lf 12819341499) (lf 12819341499))) (node (node (lf 7305658333200028598407) (lf 1712209) (lf 3195205) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 17114587355) (lf 1753174) (lf 125906229502117)) (node (lf 1080961229026328744) (lf 139104396091565) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8523341879) (lf 17114833147) (lf 8523341879) (lf 8523341879))) (node (node (lf 7674638256168252833928) (lf 1761491) (lf 123154966773776) (lf 7674638256168252833928)) (node (lf 127005875298439) (lf 827428) (lf 1884262) (lf 127005875298439)) (node (lf 99517816152213) (lf 131407143362735) (lf 99517816152213) (lf 99517816152213)) (node (lf 125907840344261) (lf 141304224653501) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 3691175943) (lf 51682885648454) (lf 138549740404776) (lf 3691175943)) (node (lf 8560118009301034123400) (lf 128108608413863) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 105015777091751) (lf 141303419347153) (lf 105015777091751) (lf 105015777091751)) (node (lf 127007486173319) (lf 9445881521099733975230) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 7231862348606289805445) (lf 14832738501) (lf 3260675) (lf 7231862348606289805445)) (node (lf 15033704592) (lf 16980353243) (lf 139650191573046) (lf 15033704592)) (node (lf 16040583343) (lf 132506789388457) (lf 16040583343) (lf 16040583343)) (node (lf 12550824091) (lf 17114800375) (lf 12550824091) (lf 12550824091))) (node (node (lf 4899020805) (lf 1513271052884049936) (lf 3342663) (lf 4899020805)) (node (lf 1026915284316102788) (lf 17114587343) (lf 139652339056726) (lf 1026915284316102788)) (node (lf 1378131176279400466) (lf 130307497500845) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 12819292335) (lf 17114816699) (lf 12819292335) (lf 12819292335))) (node (node (lf 14161207443) (lf 1810643) (lf 138548129792016) (lf 14161207443)) (node (lf 26940786663461) (lf 130307497435301) (lf 139653412798566) (lf 26940786663461)) (node (lf 103915996881045) (lf 1974385) (lf 103915996881045) (lf 103915996881045)) (node (lf 125907840311429) (lf 1139548160517701820) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 12282159251) (lf 14967038151) (lf 117659824472116) (lf 12282159251)) (node (lf 1532079) (lf 9076870068535266394278) (lf 1532079) (lf 1532079)) (node (lf 9076653869361651925158) (lf 9445818464107209818288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1646665) (lf 141304359002361) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 1204357) (lf 110514274869385) (lf 141304358904033) (lf 1204357)) (node (lf 180244) (lf 2040023) (lf 136351522422836) (lf 180244)) (node (lf 12684992677) (lf 132506789404901) (lf 12684992677) (lf 12684992677)) (node (lf 101717107974313) (lf 2056439) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 4765048839) (lf 8707854109071898083468) (lf 3277079) (lf 4765048839)) (node (lf 1315106069458231300) (lf 1826911) (lf 131954818023496) (lf 1315106069458231300)) (node (lf 7583703081) (lf 8855486620552901755048) (lf 7583703081) (lf 7583703081)) (node (lf 1024061) (lf 17114783927) (lf 1024061) (lf 1024061))) (node (node (lf 110512261177481) (lf 132505178579145) (lf 3318163) (lf 110512261177481)) (node (lf 1324114369164140550) (lf 6510313552) (lf 136354475212896) (lf 1324114369164140550)) (node (lf 12282388627) (lf 132507192058063) (lf 12282388627) (lf 12282388627)) (node (lf 507964) (lf 1024060) (lf 507964) (lf 507964))) (node (node (lf 172037) (lf 1810581) (lf 117659019165736) (lf 172037)) (node (lf 26391030824968) (lf 1062977070777794724) (lf 136355548954736) (lf 26391030824968)) (node (lf 846777897163456660) (lf 132507192107241) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 56630687883271) (lf 8523595838) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 2483101701) (lf 8560226109437932765320) (lf 141303956250849) (lf 2483101701)) (node (lf 119859250946194) (lf 16711950537) (lf 117659958689846) (lf 119859250946194)) (node (lf 15906349229) (lf 136905372803303) (lf 15906349229) (lf 15906349229)) (node (lf 101717040857256) (lf 2056419) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 11208417415) (lf 13893165199) (lf 3326247) (lf 11208417415)) (node (lf 99517145063557) (lf 140202833862871) (lf 123159664394326) (lf 99517145063557)) (node (lf 97318390276241) (lf 132507057823949) (lf 97318390276241) (lf 97318390276241)) (node (lf 103916332548268) (lf 2039929) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 11745222791) (lf 1728595) (lf 92368640737296) (lf 11745222791)) (node (lf 127005875314855) (lf 15504023779) (lf 131956697071716) (lf 127005875314855)) (node (lf 29140413874196) (lf 132507191861423) (lf 29140413874196) (lf 29140413874196)) (node (lf 55530236715013) (lf 139105067180253) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 12147925125) (lf 52232641470535) (lf 1376296) (lf 12147925125)) (node (lf 8560118009301034123428) (lf 6912786470) (lf 139654620758136) (lf 8560118009301034123428)) (node (lf 30239925518358) (lf 141303419347177) (lf 30239925518358) (lf 30239925518358)) (node (lf 127008023060679) (lf 140203773386943) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 11074117765) (lf 14631420108) (lf 3162371) (lf 11074117765)) (node (lf 999903581619568790) (lf 9224371956933029675162) (lf 131953610063926) (lf 999903581619568790)) (node (lf 12819226791) (lf 128108608430249) (lf 12819226791) (lf 12819226791)) (node (lf 12685107355) (lf 1859763) (lf 12685107355) (lf 12685107355))) (node (node (lf 1122313) (lf 62128917192777) (lf 3342661) (lf 1122313)) (node (lf 125905692565637) (lf 140202699579599) (lf 131955757547606) (lf 125905692565637)) (node (lf 1466419) (lf 132507057627309) (lf 1466419) (lf 1466419)) (node (lf 12819325111) (lf 16980599003) (lf 12819325111) (lf 12819325111))) (node (node (lf 1543675923) (lf 1794259) (lf 1179664) (lf 1543675923)) (node (lf 819750800968704134) (lf 130307497681061) (lf 131956831289446) (lf 819750800968704134)) (node (lf 103916265447589) (lf 140203773255855) (lf 103916265447589) (lf 103916265447589)) (node (lf 15369576645) (lf 1153060609606910172) (lf 15369576645) (lf 15369576645))) (node (node (lf 5838659591) (lf 51682885648406) (lf 139649252048936) (lf 5838659591)) (node (lf 8560118009301034107016) (lf 127008828350631) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 101717107859607) (lf 9445818464107210014928) (lf 101717107859607) (lf 101717107859607)) (node (lf 127008023044231) (lf 9445881521099197104318) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 2617319431) (lf 15906480325) (lf 3293443) (lf 2617319431)) (node (lf 1351717) (lf 15101305037) (lf 117661166649416) (lf 1351717)) (node (lf 16040452239) (lf 136904835899561) (lf 16040452239) (lf 16040452239)) (node (lf 16845856923) (lf 16712130791) (lf 16845856923) (lf 16845856923))) (node (node (lf 2751602697) (lf 132505178595529) (lf 3211601) (lf 2751602697)) (node (lf 1368103) (lf 1843297) (lf 125359358771296) (lf 1368103)) (node (lf 12282405043) (lf 1080994217999302828) (lf 12282405043) (lf 12282405043)) (node (lf 140200551833775) (lf 16846119099) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 7748434236364146507923) (lf 1728709) (lf 139647641436176) (lf 7748434236364146507923)) (node (lf 26940786647049) (lf 1062977070778040516) (lf 1966192) (lf 26940786647049)) (node (lf 846777897163571364) (lf 925776) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15369543813) (lf 1153060608667254972) (lf 15369543813) (lf 15369543813))) (node (node (lf 118209782145171) (lf 14430036119) (lf 123157382692916) (lf 118209782145171)) (node (lf 12483674284) (lf 8781695141208057757862) (lf 12483674284) (lf 12483674284)) (node (lf 9076653869361651925142) (lf 9445818464106941382832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 44535120453701) (lf 141304359002353) (lf 44535120453701) (lf 44535120453701))))) (node (node (node (node (lf 1204359) (lf 14027399367) (lf 141304224751857) (lf 1204359)) (node (lf 180232) (lf 1843401) (lf 138550545711156) (lf 180232)) (node (lf 11611185293) (lf 136904835916005) (lf 11611185293) (lf 11611185293)) (node (lf 136901614297269) (lf 2023651) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 10134560903) (lf 14027448519) (lf 3309861) (lf 10134560903)) (node (lf 99517413531813) (lf 69825498701911) (lf 136352864600136) (lf 99517413531813)) (node (lf 62125695639569) (lf 9150634525732254580904) (lf 62125695639569) (lf 62125695639569)) (node (lf 8389107765) (lf 16577781975) (lf 8389107765) (lf 8389107765))) (node (node (lf 900799099506311300) (lf 132506252353741) (lf 3285391) (lf 900799099506311300)) (node (lf 100617059377319) (lf 17248821457) (lf 138553498501216) (lf 100617059377319)) (node (lf 1482805) (lf 132507192058031) (lf 1482805) (lf 1482805)) (node (lf 507952) (lf 8389361724) (lf 507952) (lf 507952))) (node (node (lf 434197) (lf 1613973) (lf 123156577386536) (lf 434197)) (node (lf 92919941079177) (lf 1892455) (lf 138554572243056) (lf 92919941079177)) (node (lf 1499191) (lf 141303419363565) (lf 1499191) (lf 1499191)) (node (lf 1468220762355195910) (lf 141304358887615) (lf 1468220762355195910) (lf 1468220762355195910)))) (node (node (node (lf 10000343173) (lf 1695949) (lf 1157564759124345056) (lf 10000343173)) (node (lf 10805764239) (lf 136354475983048) (lf 123157516910646) (lf 10805764239)) (node (lf 11879702695) (lf 132506789404873) (lf 11879702695) (lf 11879702695)) (node (lf 136351858475176) (lf 2056403) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 13355901063) (lf 16040845519) (lf 3195187) (lf 13355901063)) (node (lf 125906229469349) (lf 140202833862863) (lf 125358687682646) (lf 125906229469349)) (node (lf 132503030833321) (lf 132507057823917) (lf 132503030833321) (lf 132503030833321)) (node (lf 138551150198956) (lf 17249018041) (lf 138551150198956) (lf 138551150198956))) (node (node (lf 13892968591) (lf 5839151123) (lf 98965710602256) (lf 13892968591)) (node (lf 100617059360903) (lf 1876069) (lf 136354743648356) (lf 100617059360903)) (node (lf 32988905898004) (lf 140203773452495) (lf 32988905898004) (lf 32988905898004)) (node (lf 178125716103172) (lf 139105067180221) (lf 178125716103172) (lf 178125716103172))) (node (node (lf 1237015) (lf 47834326425623) (lf 131952670539816) (lf 1237015)) (node (lf 8560081976655523119240) (lf 6912786470) (lf 139654889193596) (lf 8560081976655523119240)) (node (lf 34088551759894) (lf 132507057856721) (lf 34088551759894) (lf 34088551759894)) (node (lf 127007083520135) (lf 9445881521099734106334) (lf 127007083520135) (lf 127007083520135)))) (node (node (node (lf 11074183301) (lf 14027432133) (lf 3187075) (lf 11074183301)) (node (lf 999903581216882830) (lf 1810525) (lf 136351656640566) (lf 999903581216882830)) (node (lf 11745419407) (lf 136905372803301) (lf 11745419407) (lf 11745419407)) (node (lf 16845873339) (lf 1728691) (lf 16845873339) (lf 16845873339))) (node (node (lf 4899020807) (lf 62127843385361) (lf 3211591) (lf 4899020807)) (node (lf 125906229436549) (lf 14967038159) (lf 136353804124246) (lf 125906229436549)) (node (lf 3691421747) (lf 139104127590605) (lf 3691421747) (lf 3691421747)) (node (lf 140200551866551) (lf 16980598971) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 10134659219) (lf 1728659) (lf 131951059927056) (lf 10134659219)) (node (lf 1035923583082487942) (lf 130307766132901) (lf 136354877866086) (lf 1035923583082487942)) (node (lf 103916265447573) (lf 1080995317645164718) (lf 103916265447573) (lf 103916265447573)) (node (lf 125907571875973) (lf 1153060609606910140) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 5838921751) (lf 47834259308566) (lf 100067638165556) (lf 5838921751)) (node (lf 1433773) (lf 131407143297191) (lf 1433773) (lf 1433773)) (node (lf 105015642841255) (lf 9445818464107210014896) (lf 105015642841255) (lf 105015642841255)) (node (lf 963883583378350214) (lf 9445881518900173848766) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 4764803079) (lf 13758931085) (lf 3326211) (lf 4764803079)) (node (lf 55528894308389) (lf 16980386013) (lf 123158724870216) (lf 55528894308389)) (node (lf 8781505959783715618958) (lf 128108474212521) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1548349) (lf 16712130743) (lf 1548349) (lf 1548349))) (node (node (lf 4899282953) (lf 114912858284177) (lf 3244369) (lf 4899282953)) (node (lf 56628540153895) (lf 53332690051153) (lf 126458870415456) (lf 56628540153895)) (node (lf 12550840499) (lf 1135039063399170220) (lf 12550840499) (lf 12550840499)) (node (lf 17114325175) (lf 1144052860663316666) (lf 17114325175) (lf 17114325175))) (node (node (lf 1220629) (lf 1728661) (lf 98967321215016) (lf 1220629)) (node (lf 26391030841380) (lf 1062977070778040484) (lf 2031736) (lf 26391030841380)) (node (lf 846777897163571348) (lf 925744) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1026932878649892996) (lf 2089087) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 12282159239) (lf 9076798001593970114710) (lf 126455917625396) (lf 12282159239)) (node (lf 11879686309) (lf 9076843046387410583718) (lf 11879686309) (lf 11879686309)) (node (lf 9076626847213796245654) (lf 9445818463007429755056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 40136872591368) (lf 141304359002337) (lf 40136872591368) (lf 40136872591368))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x602278c1e304e5 0x5f20bcc1790716 0xc541064181827a 0x13d60f1827889e7) (w 0x13de1c5839505f5 0x58c05780a70679 0x13e61cb8261043a 0xf5227dc38104e9)) (q (w 0x19c0a544fd8766 0x14061c084ff8342 0x2360a281430119 0xf52281c3fb09f9) (w 0xa2c23c4505870a 0xcac27e4507890a 0x11bc23a847308d2 0x142e1d983d88a13))) (q (q (w 0x5e2286c1c101f9 0x6fc0be450f837e 0x33417f4511874a 0xf5a1d3c1ed074e) (w 0x6cc1f245138766 0x145e1ff850a8a2b 0x53228cc0a701f9 0xcac1ee451b826e)) (q (w 0x147e1a580fc8a3b 0x1486035814102bd 0x71a291c06b0011 0xa9c16145258362) (w 0x3341d483008a4f 0x14ae06381788a53 0xec20dbc1b701f9 0xec2296c39b07f6)))) (q (q (q (w 0x7a424e452f8316 0x1b4291453183e2 0x14ce09b814a8a47 0x71a1e3c299078d) (w 0x14de0d98535824a 0x5a229cc1210391 0x27c0a4453b8366 0x14fe0ea82e08a7b)) (q (w 0x9542a0c3bd0731 0x151602f814e8a87 0x9ca0d3c1a70291 0x8d41614547854e) (w 0x152e12685468a93 0x14522a6c1a50391 0x6840e4454f854e 0x5a609b81688aa3))) (q (q (w 0xcfa2a9c3b307dd 0x155616e82e10212 0x37a2abc1ab01f9 0x6a42ab4559813e) (w 0x25a2adc15f0aaf 0xefa2aec17d011a 0xa64162455f833a 0x158e0d183c48ac3)) (q (w 0x15522b2c51902c1 0x4dc0a4455583ba 0x15a609e81608acf 0xb722b5c13f01f9) (w 0x67c0af456d866e 0x107e210841e8adf 0x3f2210c14100b9 0x5840af81b5020a))))) (q (q (q (q (w 0xe622b8c13d0302 0x50c07e45738286 0x5a60d981688aeb 0x5ba2bbc2350589) (w 0x40c1ba416f80ee 0x9ec1fb457986fa 0x15ee0d181c484f7 0x5cc06a818b08f6)) (q (w 0x8a41fb81b1022a 0xa141d8828b03ee 0x5bc23b457d8062 0x5cc06a818b0af6) (w 0x8a41fb81b1022a 0x9ac01880bd03ee 0xbdc14583b10afa 0x3f20b7c39d05e6))) (q (q (w 0x68c0e4457d8776 0x3540c3847b0aff 0x16061be812101d2 0x3540c5816908f5) (w 0x38a2c1c0bd091a 0x161e01f8585824a 0x12d42c180cd08ca 0x8022c0c0bd0b02)) (q (w 0x12d42c1c03f046a 0x43c064837d08ca 0x7dc24e82270b02 0xc40f084bb0516) (w 0x8022c0c2f305ee 0x7842c14589807e 0x163603b82788b17 0x11842c5828b0915)))) (q (q (q (w 0x1dc09b816c8b1f 0x164e2a784948b23 0xa2c0fb822706fa 0x16542a7858e8b2b) (w 0x163e01880d5021e 0x4942cbc28b08c5 0xeb428381a30392 0xdf22ccc2a70a92)) (q (w 0x157c1cc459b8a72 0x25c139824d0abf 0x7ec0fb82130452 0x1292139c3c103c2) (w 0xbcc11381e90b36 0xa2c0fb459d85ee 0x141c0d1859d0b3f 0x9ca283c031075a))) (q (q (w 0x141c0fd81f7045a 0x5d40b881870b32 0xc4153858f02e6 0xbdc1ce858105ea) (w 0x19c044427385e6 0x3540c384890a0f 0x1614274837d021e 0x7dc2558227007e)) (q (w 0x2f413984750516 0x9ce17982f70062 0xdf42cac59509d1 0x166614581f7044e) (w 0xa9c2a785490915 0x12222d0c28b0b3b 0x16842c8c49b0b22 0x3340c580e90b32)))))) (q (q (q (q (q (w 0xc405e858104e6 0x9ce14282f305ee 0x9ca2c0c1250afd 0x1bc043416f82de) (w 0xe740b783b084e7 0xa4c02e416f85e6 0x11a42c384cc80bb 0x166601e808688d3)) (q (w 0x2122d0c03f03fd 0x17c2b745a380de 0x169609081c68adf 0x15d6068857502f9) (w 0x222d3c13d02b9 0x32407e45a98282 0x16b60c385688b57 0x16be01f85850905))) (q (q (w 0x5940af80ad0b51 0xe440cb85648b53 0xfec20084e68acb 0x13bc20384e88b63) (w 0xedc2b945b38b62 0x43c07480fd01aa 0x15622dac37d0af2 0x5c0af45b7824a)) (q (w 0x16ee082815e8b73 0x6022dec1870b4d 0xce416f45bf830e 0x105c20a80008b83) (w 0x105e03b8276882b 0x2122e1c2b307f1 0xecc1f845c580be 0x11942c384b48b8f)))) (q (q (q (w 0x89c0f8853106fa 0x1726142859e8a63 0xbdc01880bd0a62 0x161c25545cb85e6) (w 0x2f42c784750b9b 0xdf42ca858f84d6 0x9ac14581f7044e 0x32406885c70b96)) (q (w 0xbdc0188115021e 0x6b22cac2f3073a 0xf641ea8195021a 0x13720cac39904b6) (w 0xa2c0fb822706fa 0xbdc179803104d6 0x172e034808884b7 0xf8201dc03b0111))) (q (q (w 0xa2c2e645cf854e 0x96c2e785d188ea 0x3540b985c7017a 0xbcc1d880310b2a) (w 0x173212dc39d05ee 0x173c2cf847503d2 0x5cc2e3826b017a 0xec4018859501aa)) (q (w 0x17361ce82f705e6 0x3fc2e0855908d1 0x48409984a50906 0xe3c0ca809688d3) (w 0x2f423481958b6a 0x3540b9817102ea 0x11bc2a585b488d3 0x89c114846908ea))))) (q (q (q (q (w 0x9ac0f081f7045a 0xc406a81730b8e 0x3540c382f50516 0xbcc1d880310b2a) (w 0x173412d839d05ee 0xa2c11381f684b7 0xa9c274446986fa 0x7dc114858d0aa6)) (q (w 0x11a40f0828b092a 0x16742c8455984d6 0x9ac0fb82290aa6 0x62c07485590516) (w 0xc405e825b019a 0xbcc1ce83b105ee 0x154c29d84ba81d3 0x123423d8229026e))) (q (q (w 0xc405e82850b3e 0x62c06680e905ee 0x96e179839d0762 0x8a42c381950969) (w 0x167c24e822d044e 0x5cc0b8828508ca 0x96c06a818702ea 0x2f42ca80e90516)) (q (w 0xec417a82f70062 0x1232074c2f3073a 0xa9c05e847b02d2 0x161c24e4169850a) (w 0xa2c0cac4b508ca 0xa9c0b480cd050a 0x128a0b4c407017a 0x152c1cc425b8a92)))) (q (q (q (w 0xa2c12d84dc8ab3 0x5a60748169080e 0xa1425d807702d9 0x122405e849b026e) (w 0x96e074816907f6 0x17422c6c28b0955 0x5a42d9825b019a 0x3a41fd83c1017a)) (q (w 0x62c2ab85a882d3 0x16cc2e8825b8192 0x148c1fd83c1017a 0xa140fb45918062) (w 0x3442c585928b2b 0x35409e855a8b17 0x164e2a7848a8ab7 0xebc2ad80d10b16))) (q (q (w 0xa2c2ca81f1032a 0xc42918407017a 0x36407481690b22 0x7c429381948b17) (w 0xa2c2318595046a 0x96c01880bd08de 0x5a429185910b16 0x3a601880e9080e)) (q (w 0x50413480130011 0x4040b080f5072e 0x5a629185a9014e 0xe6405682570011) (w 0x5a42b5852302c2 0x7dc10782130546 0x16a42b282850516 0xbcc1ce80c90316))))))) (q (q (q (q (q (q (w 0x326018852305ea 0x5a613b838102d9 0x774170419580ee 0x9de2c784e684b7) (w 0x3ec07b80e9035d 0x14c423482768acb 0xe741d7816f07ee 0x3a417b82f3017a)) (q (w 0x9de01881f70452 0x9a4234c0190011 0x57c0b283970282 0x324018852304ee) (w 0x43c08a82bd01d2 0xa142b2828b01a2 0x83c15e80e90546 0xa2c14281f70426))) (q (q (w 0xfc04342778062 0xd0429c83788547 0x103c12b8009016e 0x65c0c983f90732) (w 0x83c113822901fa 0xa14145819f03ee 0x16b41d8815f020a 0x9dc06a8187027a)) (q (w 0xaf41ce85230192 0xbd417b82f30062 0x65c0d740d581d2 0x27c0704227821a) (w 0xd060d881c484ef 0x52a298c2350ac1 0x68c0a54539826a 0x68c1e3456580ce)))) (q (q (q (w 0x15ae0748499078f 0x15ac2b2c1370ac9 0xa140ca84b88b17 0x3a405e81e10b16) (w 0xa5c162456b8ad6 0x163e1c085468b17 0x5f22c8c2a70581 0xfc2834595826a)) (q (w 0x6d41df85588b53 0x12e40f0855d02ee 0x157c0f0854a82ef 0x5dc0b98171012e) (w 0x16c42d9808700de 0x8a42548587007e 0xe74109822d03d2 0x33423982f5017a))) (q (q (w 0x25e07484b90ad6 0x167a0b8c1250391 0x12a204bc031012e 0x11cc04b81ed0b52) (w 0x25e2b580cd01d2 0x167a0bbc03f0111 0x158c04b422d8062 0x11941538474812f)) (q (w 0x95c0a283988a97 0x122414c85908ab3 0x11e422f85af0802 0x2f404b847b090e) (w 0x7a40f880d501d2 0x11ec0ca8476812f 0x2f404b80cd0ad6 0x25e0f880d503c2))))) (q (q (q (q (w 0x12e405e81950931 0x6242d4847288f7 0xec424384a908f6 0x7c40f4809702de) (w 0x3a417981e1073a 0x25e01885c901aa 0x58206ac1a50791 0x66c1cc40e9826a)) (q (w 0x48c0e4416f833a 0x123c0ca84ac8337 0x25c05e81e10512 0xcec16e419d850a) (w 0x11f426185b7097a 0x80c146857908ce 0x8a410a81f7040e 0xfc41fb83b90afa))) (q (q (w 0x3440b9818704f6 0xe7405e819d019a 0xbdc17a82f30062 0xbcc1ce83b1012e) (w 0x67614484c882e7 0xec20b9c09702e6 0xfc0714207830e 0x67604b819c84f7)) (q (w 0x7a4146c27b093d 0x10042618125017a 0x25c0b9819d0806 0x7b4146422d845a) (w 0x10042618125045a 0x5cc0ce8403017a 0xfec064422d812e 0x674201822d08ce)))) (q (q (q (w 0x11f2064c09702e6 0xfec26380c90aca 0x8b423380cd091e 0x25c0b9819d0806) (w 0xc1c16682fe8193 0xd4407e4173873a 0x4f42dc85bc833b 0xa3603e8008845b)) (q (w 0x10ca17ac2b107e5 0xc40bf43c98896 0x8ac1ac4403805e 0x11ee16682fa8867) (w 0x5ea177c0bf05dd 0xa7c1ee448781a2 0x159619583d68abf 0x15ae25a81e30949))) (q (q (w 0xfc22c3c02b05fd 0xe540b0459f871a 0x107e20f80008b5f 0x6da2d8c0d302fd) (w 0x3ec0d741b7837a 0x16d605b81608b67 0xfc42dbc11902f5 0x6f61d283b3037a)) (q (w 0x4f40c0811502fd 0x8de11b83608b73 0x6021b0c5bb02c1 0x78c17645bb836e) (w 0x4ce07f813285db 0x16ea2b8c5b90ae1 0x6f42ab45bb874a 0xb40bd41bd827a)))))) (q (q (q (q (q (w 0xcb40e982dc8b93 0xfcc1a5857c8b9b 0x69425445d187ee 0xf541c682e28ba7) (w 0x3f40dc83f28bab 0xe141fb45d78afa 0xe7c2df43f587ea 0x81e1cf820687ef)) (q (w 0x8b2113c3cf044d 0xea42ba422d830e 0x107620e80008aeb 0x220cc4190001) (w 0x10bc09d40018836 0x94622082508277 0x4ea20cc44b0831 0x112c128413b8896))) (q (q (w 0x106e224843884a3 0x1072000c4470001 0x10c4216441d888a 0x10be2ba8178885b) (w 0xbfa218c09f05a5 0x110606684398752 0x582222c10d07b1 0xf40724447815a)) (q (w 0x67c0e44127824e 0x112e00b815c8893 0xfca2bac1090679 0x42405d45bf8766) (w 0xe440ae815f002e 0x2222ecc3dd07b2 0x2fc17545db80ca 0x1e400084248bbb)))) (q (q (q (w 0x1e615c85be8003 0xf62212c3a30b7d 0x2840e745df876e 0x77a0e7c2d105a6) (w 0xf622f0c21d0032 0x18420e45e38442 0x179e11a83628bcb 0x13822f4c12506bd)) (q (w 0xa0c25045eb878a 0xa36041828c8bdb 0x63a2f7c05f0111 0x17c60b28163027a) (w 0x17ce1fe81bf0849 0x8ec21e83c9039d 0xf261fe8552839f 0x155a21ec1bf0b7d))) (q (q (w 0x60c17584d301a2 0xeac09e81c50362 0x36c2f8819f0926 0x17c03782d3013a) (w 0x73c01f8089010e 0xb4a2fac5e901b2 0x7140cf85f1013a 0xfc044805f0366)) (q (w 0x17a406c85f5039e 0x17de1fe84248beb 0x137427185f30925 0x17d42f485f3854a) (w 0x73420c45f98246 0x1cc154844305a2 0xfc044808700aa 0x48c2fa85f9039e))))) (q (q (q (q (w 0x138416282c10bd2 0x4ee09d838280e7 0x17c2039c3c300e5 0xa0c25141cd813a) (w 0x15400080230402 0x37405080870112 0x63c07442a9857e 0x2240b3853b00be)) (q (w 0x27406e80db0552 0xf8403980d905a6 0x17a42f984e081d3 0x94c13442a981d2) (w 0x8c2d081cb057f 0x15402f82970002 0x37404380890142 0xaa41618123039e))) (q (q (w 0x712000c0730bd2 0x41694023833e 0xe8c1fe80788003 0x6c427084dd09c6) (w 0x17c0b2819f038a 0xb4c04e80dd0112 0x3640008167031e 0x1cc14c80e90bd2)) (q (w 0x1ce01f85ec8003 0x128a000c0010995 0x17c4141805f02ee 0x67c06c82d3013a) (w 0x60a03cc0010392 0x17c0e640a181a6 0x73e04480e981ca 0x73a154c1b107c9)))) (q (q (q (w 0xd242a941cf81b2 0x6ac19985128887 0x142e1fe850a8a77 0x73a2f6c0bd0305) (w 0x40e4819f00e6 0xf0c25c400180f2 0x600084b280e7 0x1e61a380d105f5)) (q (w 0xfe20e7c3fd0a75 0x6dc1f945f3871a 0x14ee1d983fd0a76 0x22fac2a10429) (w 0x8b405d4001850a 0xf5a2fcc1870b4e 0x17ee07e85570666 0x144a2fec29901a9))) (q (q (w 0x55c1ec45ff87f6 0x180e15282c28c03 0x57a302c1a50389 0x178c2ff444b8896) (w 0x181e14883be8bc7 0x13f2000c0010965 0xd8a304c3310542 0xfc2305c235024a)) (q (w 0x17e2306c34b0382 0x121a2fcc187037a 0x4242de44878376 0xecc0de85f907ae) (w 0x77a2fcc18707f6 0x4d41c141df843a 0x1846063817a8c1f 0xbe4064c0c905f5)))))))) (q (q (q (q (q (q (q (w 0x9a2309c39b07be 0x8a40fc42db85b6 0x8a61d285c683f3 0xf5230ac40b07a9) (w 0xea42d846178656 0x161e01485868b63 0x2ea30cc03102f1 0x9a205dc01905b2)) (q (w 0x2cc16f461b84aa 0xc341d8461d865e 0xbe404b82fa8c3f 0x188616682de812f) (w 0x1004311c3170761 0xc1c16682dc8c4b 0x16de08d85b68c4f 0x1ec314c07f0011))) (q (q (w 0x18b606981728c57 0x4f41cf85c907ed 0x18be20386228b93 0x25a016c02d01ad) (w 0x18c61ce8307059a 0x18ce1ce83070761 0x141619585050c5d 0xfd2317c39b0b7d)) (q (w 0x7a417c434b8696 0xe841a183ee83d3 0xd2415783f487df 0x18de08480b88c6b) (w 0xfd231cc2b107e9 0x13fa31dc3490576 0x6840e2463d826e 0x19061d9860c8c7f)))) (q (q (q (w 0xf8a317c3fb0c5d 0x1dc0b546438366 0x191e03b80868c8b 0x5aa324c2cd05c1) (w 0x5ae03b81370366 0xdf2325c10d067d 0xff4320464d847a 0x193e1a683768c83)) (q (w 0xb72328c0d9064d 0x194e1c982e10c6e 0x60a32ac0cd01e1 0x8cc1654657837e) (w 0x196e205851c8cb3 0xf5232ec3ab0305 0x197e1d9832b07fa 0x198614f83ff09f9))) (q (q (w 0x5f2331c0cd02fd 0x6c405045398a72 0x110e15784428ccb 0x195a083c1070171) (w 0x6140af4657874a 0x61405785688ccf 0x13ee27d816c8cd3 0xbe2335c3a902f5)) (q (w 0xea42b9466d8742 0x19be00c80b88ae7 0xb7c338c2dd020a 0xcac28e83d5071a) (w 0xb342204673880e 0x95c03584208ceb 0x19e61ff82f48cef 0x3f2114c1b70451))))) (q (q (q (q (w 0xf641ea810d0326 0x19f619d82e28cf7 0x111a33ac30b0ce9 0xea4243444780da) (w 0x2b400780f0890f 0x61409e84468cff 0x1a0e15282748d03 0xf0a23dc0d108f5)) (q (w 0xf40444685852e 0x1a2605985c08d0f 0x1a2e1a183a10b8d 0xd8e094823906c5) (w 0x7da346c4010761 0x9a2347c2fb0456 0xd24326469183aa 0x13ee03b84fa8c9b))) (q (q (w 0x160a2a2c19f0a89 0x98c313469383c6 0x11ee1d4847a8d2b 0xe9a30fc4010c3d) (w 0x61c2e443a7859a 0x1a2e1fe868a8b93 0x25a30fc3a10c3d 0x101c2824097873a)) (q (w 0xe9e18583a68a0b 0x14ea2f1c3b30bc5 0xe1c180453b874a 0xe6c31242fd85fa) (w 0x178e1fd85e28603 0x1792312c3170ce5 0xffc2a9406580ca 0xe7c0c483b08bcb)))) (q (q (q (w 0xccc098837e8ce7 0x1a5e10e83dc8263 0x57a34cc0bf05d9 0x10f234dc5d904ca) (w 0x78c174443d874a 0xccc0d583dc8d3b 0x148c10182688d3f 0x1a8615384f48407)) (q (w 0xc0a22dc29908b5 0x154a0cec3a1033a 0x4f433346a387f6 0x1a961ff843c8ccf) (w 0xdfa353c39304d1 0x30a354c1210466 0x5fa061c41d0856 0xc2c17d46ab89ee))) (q (q (w 0x1192356c2cd019a 0xde2357c4af013e 0x108a1bcc10901fe 0x109a020c041082a) (w 0xe6c24d4415883a 0x1a8a20ec6730762 0xe7426d44238736 0x86c34b46a38736)) (q (w 0x3cc00880ec8437 0x2d605a82e48d2f 0x6b607b80fb0359 0xfe2358c1850b4d) (w 0xea433146b3836e 0x1ad603682688cc7 0x1ab2322c1370c89 0xac0fb46b78752)))))) (q (q (q (q (q (w 0x1ae618282fa8057 0xb60bd802d02f9 0x19be16f866f05b9 0x169235dc1dd05c5) (w 0x4f40bd45a58362 0x5e409e81908d7b 0x18e60d886388d7f 0x53a360c03f01c9)) (q (w 0x2f417546c3813a 0xbac06d82d28d8b 0x1c403a841e81b7 0x6060c2818080e3) (w 0x5a220fc1b30389 0x7e03b801f003a 0x5a6105820505c9 0x1a9206fc5ed01bd))) (q (q (w 0x10141fa42058562 0x82e1a182b1037e 0x1372062c0c501c1 0x6840a745ed86ba) (w 0x34c17f46a5813e 0xe14154817c8d8f 0x1b2621480c48553 0xc141a182cd0cd9)) (q (w 0x1b2e1d281828cdb 0x1b36195831905c9 0x1752367c3fd0879 0xcac28e819f0d86) (w 0x154c0c9851e8da3 0xb7408283870ba2 0x159419583190d9a 0x5408346d38766)))) (q (q (q (w 0xb341a186b8802b 0x14ec27141078742 0xb7229dc49309ba 0x41c26e46b9871a) (w 0xe841a885e48dab 0x1b5e18282dc8bcb 0x132c27186d509a5 0x1b5e16686d68dab)) (q (w 0x5e236cc3c309c1 0xcbc16f46db80fe 0xb9236ec31b0156 0x1b7e18d80ab065e) (w 0xd2a2ebc60d0bad 0x1b862ab860d8382 0x22324c30b0c91 0x7042df46e380f6))) (q (q (w 0x1b4e1fe86d28dcb 0x1b861fe86e10a15 0x1842373c0af0c91 0x4bc07e4611836e) (w 0x2bc35846e98256 0x6ec0da80fc8d63 0x41608283dc8dd7 0x85217ac39105e9)) (q (w 0xdda376c2b30576 0xc461888343025e 0x1102377c13d0cc5 0x1bc618a8663072a) (w 0x3ca36dc0cb0db5 0x14ac2ab46f38dd2 0x19d421986ac8a57 0x50c37946ad8752))))) (q (q (q (q (w 0x33437886630412 0xcac35c46f18646 0x134a35cc6170636 0x1bce05e80cd05d6) (w 0x2bc37ac2d30995 0x1a3c17f46f7813a 0x29c0db468f8626 0x1bc401580f28df3)) (q (w 0x10cc11580fd025e 0xc4c27b84410236 0x5fc0a1839502f2 0x2ac2e0402b873e) (w 0x1bee1a382fa8de3 0x85237ec0770109 0x102c30b46ff8566 0xcac18d82de8e03))) (q (q (w 0x155c1c586e48e07 0x184a0b0c16502c2 0xcfa372c31306a2 0x14ba10ec2df043a) (w 0x146219fc39b07f6 0x14660af8165027e 0xb921aac35507f1 0x1c0a1fcc32d03a6)) (q (w 0x6e43744703859a 0x1c1e066802a8e0b 0xb82347c0cd0d1d 0xf9c27b4709870e) (w 0x1c2e066866302f2 0xc2c32a470d8626 0x1c3e0dd81828cab 0x832347c39f0d1d)))) (q (q (q (w 0x19ca388c03503c2 0x8240794713863a 0x852104c0cd0882 0xc0a38ac3db066e) (w 0x7042e3471783ee 0x85238cc3a106a2 0x53a123c241048e 0x624383400d801a)) (q (w 0xfc411785be8e0f 0x2f40b943f18766 0x8fc106471b83c2 0x75c05b82e0847f) (w 0x1c7e1a882fa8e3b 0x1922381c0af0e05 0xf6a0ebc1d70162 0xccc1884721867a))) (q (q (w 0x3f42d5871e8623 0x74c2b6471f8742 0x1c8e1a282148adb 0x1e41ee833301f9) (w 0x1c961ec838d076e 0x7a2355c3a90d55 0x43c1bb41e9868a 0x464087837c8e4f)) (q (w 0x43e07e86eb0306 0x10f2393c1190e4d 0xd9411447298dda 0x19bc07f82de8453) (w 0x8a6199822886cb 0x3f2286c1b90a19 0x19be1c683b700f2 0x171a310c3050c41))))))) (q (q (q (q (q (q (w 0xa9421e435786ae 0x1cb6375842e8e57 0x1c3a1abc3f106ad 0x34c0fb470f81a2) (w 0x1cbe1ac82fb05f2 0x41619c81050b81 0x1c3a2e0c35108f5 0x47438b470f8752)) (q (w 0x1bba026c04f009a 0xc641fc404f830a 0xfe61ff8442823b 0x7a203cc3a900f1) (w 0xe9435941e9861e 0x1ace0c4870c8887 0x822114c36d0451 0x45c0264209862a))) (q (q (w 0x45e1c882a8809b 0x19ea154c4030c59 0x175a18ac5bf0bca 0x6e42fd436d8dda) (w 0xe141c881828baf 0x193438283f48bcb 0x5dc238464d8692 0x1c1615886e08ddf)) (q (w 0x1c3604380350419 0x70615d81c106a9 0xb34183834f0c25 0x19ec088837c86ab) (w 0x184e29684aa86fb 0x1bea38bc5570a31 0xe540be46fb870a 0x19c43104731870e)))) (q (q (q (w 0xc440db4621859a 0x3f2188c3fd0d16 0xf622efc5570bbe 0x50c38f4671871a) (w 0x3340db866b072a 0x1ab608d86ac8e67 0x121423886a5099d 0x1a9425044cf8516)) (q (w 0x11b2250c47908c6 0x1284352c089007e 0x129c144849e8943 0x128626784a08e6b) (w 0x1292267c1390299 0x152c161473782ee 0x1cac161473984d6 0x11c414484668e77))) (q (q (w 0xcac34a86248e7b 0x160c38d827a8c4b 0x4942a8427b824a 0x128414586250e6e) (w 0x1a5612a85728aa3 0x137a360c1250d81 0xa6c2fa45518aa2 0x3f434a82148beb)) (q (w 0x17d41ea8105066e 0xecc2e0835507f6 0x189423782350e72 0xc1c39e828b08c6) (w 0xb342a8847108c2 0x9ec24141058942 0xa2423c862508fa 0x414242845f0516))))) (q (q (q (q (w 0x15e439641058942 0x13a2242c723061e 0x154c25544a18e56 0xa842508723090a) (w 0xb1415282330536 0xea414b85910582 0x72406e814e890b 0xea4187872481bb)) (q (w 0x45e15381168943 0x45c25584a109d1 0x3740cf83d90766 0x21401f806f090a) (w 0x4c439644858112 0x214227806f0492 0x1214241830f0d0e 0x17a40bb848508f2))) (q (q (w 0x3760d080dc8263 0x4c423b830f8112 0xb0439584748263 0x111427e444f8b22) (w 0x4341ea44458766 0x111423a811707b2 0x1bc396844f052e 0x6440988461010a)) (q (w 0x252098c105075a 0x1bc152817d011a 0x852046c0850582 0x23404d855d0096) (w 0x21403783a9057a 0x1222025c2c1054a 0x12c0d881bf0c7e 0xb04150829b054e)))) (q (q (q (w 0x12e1d68191052e 0x2360df811709c5 0x17a424184310999 0x120204ac3330672) (w 0x2541ed819f0296 0xea40be81350722 0xccc01183da812b 0x6c40df808d0822)) (q (w 0xaf4025872d012a 0x644042806f0262 0x1652011c105075a 0x6840e2814b0362) (w 0x8c22f808500de 0xea408283ad0322 0x11dc06e84608047 0x60a011c0230112))) (q (q (w 0x34407e404b826a 0x25614384aa811b 0x11e204dc30f08d9 0x117c23e8177050e) (w 0x14fa011c0230136 0xb8a04dc2cd0612 0x12a06ec33703b2 0xc4c339404b8362)) (q (w 0x624359802a820b 0x12c0e2402b819a 0x3341d481a10296 0x1102025c08500de) (w 0x45e189868f005e 0x60a011c04b0045 0x4d42d1804b8682 0x44407e41318296)))))) (q (q (q (q (q (w 0xc3e14484968223 0x96a098c1a10261 0x1ada199c2cd0162 0x7cc10a43d58d5a) (w 0x8e0118480889f 0xe841ff82b10629 0x8c24943158766 0x6dc0a181828047)) (q (w 0xc5614f83148907 0x127a011c6fd0045 0x76410a44858516 0x8e03380228943) (w 0x1b22266c1dd0011 0x8c24044fd8832 0xc4c01586728047 0x9ac0fd828e8057))) (q (q (w 0x15761a784a08aa3 0xd3c2bcc2bb0845 0x168e11a835c8b2b 0x4a609281290899) (w 0x7cc18182310065 0x8c60d0853c8067 0x1882226c0670df9 0xdea29ec32b060a)) (q (w 0x18ea121c45d0486 0x17d407e81b98372 0x73c37686e10c1a 0x9541cc445d8c12) (w 0x18bc31d86fe8c43 0x190430483b30cf6 0xd242bc46258736 0x1824312829b042a)))) (q (q (q (w 0x141413182dc8af3 0xed425045058656 0x185a312c6170d72 0xd1413184a1076a) (w 0x98e19586310c4e 0x73c1cd83b306d9 0x15d41eb41cf8c12 0x1b420b2c1650722)) (q (w 0x1ca21b6c26900be 0xc9c1be45758c12 0xd2414383a107ea 0x90414f83f9055e) (w 0xdf615d860c855f 0xfe614f870508e9 0xaac13485e102c1 0xabc143821504aa))) (q (q (w 0x198430483b3053e 0x2520b0c18f0b8a 0xfe40b08087007e 0x5e204ac16700ee) (w 0x129a0b0c5e50c02 0xaae03b82870546 0x586375862b02c1 0x3f2157c6fd091d)) (q (w 0xedc37886e90c9e 0x189418d832b071a 0x93434185be87f3 0x6c402f82690712) (w 0x14ce03b86450a66 0x177a2e2c699094d 0x191c24745e18e32 0xfc283847d0bf2))))) (q (q (q (q (w 0x70438b460188ce 0x113423e818b04ca 0x17d41cd86010766 0x11f634f85de8383) (w 0xa6c2fd81b90429 0x11fc37686e10c1a 0x11d20dcc6090766 0xd02118c1370462)) (q (w 0xd062fa863b0342 0x67c16881cb0a65 0x8c41d9834107b2 0x11d42ba84608463) (w 0x8c611884310683 0xecc31d837d0bad 0x11d422e845e86fb 0x14ce2ee81b888bb))) (q (q (w 0x67c0e281b10d16 0x175e22e84e30a16 0xecc15283ef0a65 0x175c27182970582) (w 0x36c0dc43ef88ba 0x7140e481b10d16 0x36e1d983d9033e 0x10f423b837d0429)) (q (w 0xa5c14d82c1054a 0xd04271860901b6 0x132c2e7823107de 0x2f42f240db8982) (w 0xbb40d8846100de 0x118c1f2851509ea 0x9ac284854b08d6 0x8c60f185a08373)))) (q (q (q (w 0x6e42e784db0956 0x14f41b681cb03aa 0xb3c1ad83c1028e 0x147430b838f0cbe) (w 0x17540ad82688373 0x484091824285db 0xbb4250834d0392 0xf04284848908fa)) (q (w 0x197c19582cf06b6 0x67c30b83b5071e 0x48e0dc85cf0a3a 0xdec10a834909c5) (w 0x72416281210466 0xa8414d832b033e 0x138a0dcc123052e 0x164419581b90a26))) (q (q (w 0x130406d8123052e 0x48e09284dc81b7 0x11b40dcc5e909b9 0x37a06dc0db0487) (w 0x176a06fc6eb0c56 0xf8427140398072 0xbb415384e285db 0xaf406d83fd0683)) (q (w 0x1c321a6c46d0372 0x1a421b6c1e104e2 0x134a0a9c39902a6 0x134a1bdc4e30d16) (w 0x4841bf437d8d3a 0xb1435481c88783 0xff42b28297033e 0xc6c19583b30cbe))))))))) (q (q (q (q (q (q (q (q (w 0x22c22280fc8637 0x85414d8255052a 0x1824191860d0c9a 0x1bd2191c3b307fa) (w 0x1374213831b0146 0x2c1a680d900ca 0x214043801f010e 0x102051c44d00ee)) (q (w 0xd8c00580610b46 0x214043801f0146 0x2e1a680d900ee 0x2e005854f09c5) (w 0x7e05e860f0d95 0x28e18f81d50419 0x6140d586110aad 0xba218dc3a5027a))) (q (q (w 0x1a4020426d84da 0x214043824f0083 0x93e13c81e504ea 0x1bb4191869d0915) (w 0xd3424a83fd0c12 0xfc437f42758016 0x67c0e281b10b7e 0xe941fe86090a16)) (q (w 0xc8e28084f084f3 0xa5c13a827909b9 0x2c24942758582 0x6fc137801e84f3) (w 0x1bc13c82e905d6 0xc8c13a8363049e 0xbb4240834d01b2 0x137200fc02309a6)))) (q (q (q (w 0xa9400584930d9e 0x7c15384e3003e 0x21c0208084849f 0xe0c13881e50272) (w 0xd8c13682e90d3a 0x93c00f834d01b2 0x7e01184d30902 0x4f40bd86f90b4d)) (q (w 0x1bcc18d83a5030a 0x7c005834d0926 0x7140d8852a8083 0xbb20f2c185033e) (w 0xc7c29f424f8082 0x2437586da84db 0x199c2d3806b014e 0x614340862b03ca))) (q (q (w 0xa9c020849b014f 0x7c005834d049e 0x7e315804e8017 0x92c10c821705b9) (w 0x4fc27c83988083 0xecc1d0871f0352 0x4c6033813083cb 0xe34353854507b5)) (q (w 0x1d420a80a48433 0x52c042814f0272 0x222052c1a100ce 0x68403380a5001a) (w 0x29604e8218801b 0x4e604d80af0045 0x13020a5c05f02ed 0xdf4251414f8016))))) (q (q (q (q (w 0x10d2125c14f050e 0xe404381d100e2 0x1c603f81828073 0x74611e82450429) (w 0x1c02127c0d90019 0x9be205829f07f2 0x132432180a7091d 0x1064032803a814f)) (q (w 0x92a01dc4290856 0xeb404a40658046 0x67c20f814f0816 0xeb40b3818f0bb2) (w 0x1940a7840b053e 0x7dc120859a812b 0x1a9c0cf81df0006 0x1e439282fd0c2a))) (q (q (w 0x102c14f826b0cde 0x77e06883470752 0x1c3c0dd8093023d 0x23c08f409381a2) (w 0x9060e281b10306 0x67c12080930595 0x18541ec836f06e2 0x3441a383a90816)) (q (w 0x724090811e8127 0x3441d481bb009a 0x9a405d85f1033e 0x77c049838d071e) (w 0xeb4135847d068e 0x124c09e824b0d3e 0x53c14f840b012a 0x18ac387404d80ca)))) (q (q (q (w 0x4f40ab84868127 0xc0c22780088177 0xf7433883b50662 0xd1c06880bb07b2) (w 0x25424983a908fa 0x102c026806b00da 0x53c032829f0496 0xcf410d8268809b)) (q (w 0x11d204ac109071e 0x176205dc1b9062a 0x129208fc1250892 0x13412141bb82e2) (w 0x1c60698070809b 0x1360a782870099 0x19e20efc0fb08f9 0x6c427183b30742))) (q (q (w 0x138a10dc19f038a 0xa7c125821b0a2e 0x1af20a7c643029e 0x124c37581850752) (w 0x86e0d581a90b56 0x53c10d86670925 0x53e02680650496 0x214037804f0925)) (q (w 0x92c0a7805f0dfa 0xf6a026c04d00ca 0x53e1c8839705b6 0x1c3c06285570399) (w 0x18403780750076 0xb9c1d68177010e 0x123c01dc13d007e 0x194125803f0c8e)))))) (q (q (q (q (q (w 0x52c005849f08ce 0x186005849f08ce 0x1b9c16f81e5014d 0x1bc40328703015e) (w 0xb3400580610616 0x57a030c24b009a 0x2ea03ac5f1029e 0x1c9c37d40a7883e)) (q (w 0xb3438083050656 0x184053824a8177 0x31620580ba814f 0x92c0cf8557014e) (w 0x184032829f009a 0xeb40b3818f00ea 0x1340308065053e 0xa7c05d824280eb))) (q (q (w 0x1942ab824b009a 0x2dc35d40a780c2 0x118409e80928177 0xf4c05d81b90127) (w 0xb342ab80a70816 0x92c026806100ca 0x28400440a780ea 0xedc0da862b0ab2)) (q (w 0x24c1d4813d01fa 0x92c02682cd08c2 0x49401d84948127 0x2dc049803f01ca) (w 0x196c2f8809d0166 0xa7c1d68075014e 0x92c026806100ca 0x1d602f86fc8077)))) (q (q (q (w 0xee01d805f0d49 0x67c2ab80c50375 0x14dc255409388c6 0x24c32d8517094a) (w 0x37a050c463053e 0x4f404e80b3016e 0x71c0378664814f 0x1ac03680850012)) (q (w 0x49405385f100be 0x4f4049865b094a 0x118c050848b0752 0x92c1d680650076) (w 0xee030829f009a 0x161c27b811301dd 0x138a049c5ab01fa 0x29e24980a18c86))) (q (q (w 0x50409f80930011 0x19a405340938716 0x18413782df03ca 0x1bc403280af0dce) (w 0x134166803b0616 0xea41cc40c58496 0x24c16f83cf014e 0xb3418586f1015e)) (q (w 0x1ac403a84928127 0x79406282610126 0x1b9c378833304de 0xc2c16680af05be) (w 0x134030803b00ca 0x7bc11f403b8496 0x9540048587042a 0xaba030c38904ae))))) (q (q (q (q (w 0x1a440a9805f0752 0xf2c093845300c2 0x36c23384c307a2 0x15b409c809d0016) (w 0xc240ea82dd0656 0x26c03280b7059a 0xa1c026824b0076 0xf8423a400b8076)) (q (w 0x9ac233803b8a96 0x11e434c845e809b 0x126a030c44d08fe 0x8d439d40658b9e) (w 0x11c4230857908de 0x15d424b40758016 0x1392049c5790016 0x29e00581a102e2))) (q (q (w 0xb0c11a80670e6d 0x29c296818d0e56 0x184049832500ea 0x1d62d4846680c3) (w 0x9ac01d406180c2 0x24e2e784da8077 0x18403a85a90075 0x101c2d484708077)) (q (w 0x160c27240618016 0x160c26e407588e2 0x18403a83fb009a 0x134c01d800b03c6) (w 0x13634e84be8077 0xee24084a30076 0x2c34e828909ad 0xa2425340618076)))) (q (q (q (w 0xee01d800b00c2 0x11d2030c00b09bd 0x17e40494075839e 0xfc25f86470922) (w 0xec235800b09ae 0x22049c4a30d3a 0x1ad40b0806b019e 0x8cc087838904d2)) (q (w 0x1bc11885890396 0x11f434f81df010e 0x125c0f1803f027a 0xc9c049829f0b8a) (w 0x129c26b84710076 0x26432c403b8016 0x8dc15284590b12 0x49410284ed07c2))) (q (q (w 0xec27285c5092e 0x129c23884d703c6 0xa24049829f0016 0x1a7426b403b8126) (w 0x24c01d8409094e 0x6840a4403b8016 0x1dc2494093826e 0xfc32340998546)) (q (w 0x1214233848f014f 0xc3401182070b9e 0x31603084070076 0x1d425580a70935) (w 0x8c10380c5039e 0xec0308407061a 0x31630584e880eb 0x33e053860b0929))))))) (q (q (q (q (q (q (w 0x8c06785f90189 0x36e2ca85f4819f 0x36c06fc4450bc1 0x33e01180cf08ea) (w 0xa8410a852507e1 0x129409280df0536 0xe7406784630956 0xec011807500c2)) (q (w 0x37c0e0848e819f 0x33c24284c90bf2 0x33e01d80610046 0x11ba06dc0230075) (w 0x37e15385970a92 0x5c404cc0990949 0x9940b240e581be 0x3be2ec869b0542))) (q (q (w 0x4f4087c4870aad 0xec077819f01ca 0x2662ce809881cb 0x36c072818701be) (w 0x33e0308075019e 0x61c09e810f01dd 0x8c01f8647091e 0x1840678467090a)) (q (w 0x119a067c0750076 0x155c11640db814e 0x5f40bd862b01a2 0x61c09e81c70362) (w 0x49401180db091e 0xe7424f84670986 0x36e03080750076 0x5ec06885230ab5)))) (q (q (q (w 0xe740c3813d0b92 0x26406240df8046 0x11d40d98460818b 0x26406284aa81cb) (w 0xec0d880df01ca 0x118c29a84a48133 0x37e09181c6818b 0x11bc072c54b0a91)) (q (w 0x26413580c501be 0x33c03a80db07f6 0x1d6144806180c2 0x18ac38780330e5d) (w 0xe142c3818f01a6 0x2428b83d90ce2 0x1ac036815702a2 0xce011829f04d6))) (q (q (w 0x157c1ec80950be1 0xcc0928449053e 0x11c419484e500c2 0x1d4005803b0046) (w 0xa7c01d8023023e 0x2c272847100c2 0x9cc387403380ea 0x125a04ac03f027a)) (q (w 0x11f423880950556 0x129c011800b053e 0x18400580750076 0x3a437740338066) (w 0x494253803f0892 0x1394011800b08e2 0x1d4019800b0816 0x17aa019c03b00c2))))) (q (q (q (q (w 0xee1bd84e1034a 0x18637b818501d9 0xffc37881b70849 0x184240856309c2) (w 0x33415682cd0616 0x6e40df803a80c3 0x134c027846d0077 0xec271404f89c6)) (q (w 0x8d42f6403b8926 0x1acc20e407589ba 0x16d204ac3130312 0x184260409980da) (w 0xd741af82350242 0x3341d386d50946 0x134c265803b08da 0x18624984b309c6))) (q (q (w 0x11540f6804509e5 0x8cc11a82390946 0x138418884dd0bda 0x72c14084c10ac6) (w 0x138c01d846d05a2 0x134c03084930966 0x1204040804e8077 0xee25984930076)) (q (w 0x11625980810925 0x169c2fe81ab09c1 0x4c2027c5bb0166 0x13c24082eb017a) (w 0x143a027c4e30756 0xb4c04f846d0de6 0x1b140bf40618926 0x132c0308481027a)))) (q (q (q (w 0x124c1d58045009e 0x138c01d82810982 0x8a419e40458966 0x17fc2f182d70212) (w 0x13e10381bd0b7a 0x1b62030c0750945 0x90a062c4e10532 0x1202067c1850a16)) (q (w 0x124c14b80cf0342 0x159426540cf833e 0x13740fe83fd05a2 0xecc0678577058a) (w 0x138c062819f05d2 0x132a067c03b008a 0xa5c0fe861705a2 0x17dc15282c10586))) (q (q (w 0x7140d8807507fa 0x3141d982e9019e 0x33e01d84b309c6 0x106412880690275) (w 0x1562cc868700aa 0xb0c152853b0321 0x30406c80550476 0x10ec20d842d087e)) (q (w 0xbac01281e7086e 0x12cc14280c505d2 0xd6c06780450076 0x10b40dc80c0808b) (w 0xbac01281e70876 0xec067804505d2 0x9414084c0804b 0xa0425940258966)))))) (q (q (q (q (q (w 0xfc0e180e28077 0x6040c1846d017a 0xe62022c1b1027a 0xb3418286890cde) (w 0x4f4174807509a6 0x9fc15282ec80ab 0xeac129805503c2 0x15604084c107be)) (q (w 0x61409e84470519 0x5fc36284d280eb 0x11b40c280750cc6 0x4f41d580550002) (w 0x17aa02ac4b30982 0x15404083e3008a 0x12ca022c4b30756 0x11425180558506))) (q (q (w 0x197409a84fe808b 0x2041f181b10de6 0x1d42d4846c80eb 0x11424080550946) (w 0x124c01284b30076 0xee2038262804b 0xd1413e840303ed 0x11617d82ff02fe)) (q (w 0xc0a03ac0310305 0x1372040c2cd011a 0xc1c17c408d86be 0x41a060c39d059a) (w 0x96a018c66d0062 0xb82067c0b70b5e 0x46c35540db860e 0x37e07b80d1085e)))) (q (q (q (w 0x3a634b812f0dd5 0x1592077c00108c9 0x15ea084c3b307fa 0x4641ac410f8362) (w 0x852089c2ff05f2 0xb340f883990526 0xb84182864a8233 0x77405b80bb0be2)) (q (w 0xb8a08fc2cd0cd2 0x1c52091c155044e 0x17d4134838f04aa 0x49e011815902aa) (w 0x4c633b825702dd 0x2041a984a1024d 0xea41db83b501fa 0xd3c14f84108273))) (q (q (w 0xb5c09383db07ae 0xc0c17f830505b2 0x4e42ac800901a6 0x55405980b7059a) (w 0x49e057818f0752 0x126a09cc3b90c41 0x27c267413b8d32 0x684361413f80c6)) (q (w 0xcb416e406780ce 0x159a0a4c3170283 0x354277414b8346 0xdc0108086829f) (w 0xde0d283c48043 0x30206dc2cd01b5 0x30616686a30192 0x9f406f84330d55))))) (q (q (q (q (w 0x37e092854c8193 0x5461cd859f012d 0x7da0a9c0b104d9 0x1b5a018c66d0062) (w 0xe8c1e44157865e 0x18220b0c349056a 0x7ac051416587fa 0x77415f40a38086)) (q (w 0x19ec08d85528303 0xff40c6c3b307e6 0x68628f8442831f 0x4420d2c11b06b1) (w 0x16b2088c1930202 0x3340c283130cfe 0x7bc36340ad815a 0x9642a041858752))) (q (q (w 0x57c0ba84208327 0x46c0c14175827a 0xea4068847b0367 0x8542e681f68373) (w 0x60c115843300fa 0xef4003843905f6 0x95c1cc857d0332 0x3ec1d482cd027a)) (q (w 0x1ac0ba41bb81f2 0xe640b781970376 0x4f416683a904ae 0x434035816282df) (w 0x34407e80b305be 0x5d60b7813d059a 0xfac16f832f0349 0x5fc1cc80fd02b2)))) (q (q (q (w 0x15c02c81b90306 0x10e4115816f027a 0xea4166817505f6 0xb7c086816280b3) (w 0xed410a417f8166 0x181c10141bb8ada 0x16c0fb83990376 0x3f42e081b900fa)) (q (w 0xbec115805902fe 0x1c0b781750872 0x16609e82cd0752 0x95425081410429) (w 0xbc0c181990732 0x3f409e82f703ee 0xea416680790c3a 0x2dc004405b868a))) (q (q (w 0x220b7c0d30283 0x34c0b7817584b6 0x16402d82ff02df 0x5d202dc3a9059a) (w 0xbea0bac009016e 0xea402c82cd02de 0x5fc13082e082df 0xfac0db83990166)) (q (w 0xbc0dc81830866 0xb340ba80d30872 0x5bc1d48059027a 0x61438e800882ff) (w 0xb340b7817f00b6 0x1640ba405b80b2 0x7d43634059859a 0xb3402d80590752)))))))) (q (q (q (q (q (q (q (w 0xcdc0db83be80b3 0x16e10881990676 0x1bac0c1802f0dc5 0x5be09e80b70166) (w 0x7840ff82cf0071 0x1294185846f007e 0x12d402c8309060a 0x11ca01cc059060a)) (q (w 0xf120bac00b0c0a 0x2c23981750386 0xc2c183812508e2 0x23201cc03900b2) (w 0x12cc01c8059060a 0x2360b782e28073 0x2ec14882210429 0x16c046416f8302))) (q (q (w 0x19dc32e811903b2 0xe640b7800900fa 0x7d40f882530a46 0xb341d482f30072) (w 0xefa01cc059027a 0x76413482a10572 0x85202dc29304a6 0x9fc149805b056e)) (q (w 0xe403e86770262 0xb3409e82530732 0x884325405b8752 0x2dc05d8163079a) (w 0xfa40d2407d8302 0x9fc181865d045e 0x20e1d4808301a6 0x16a03ec06d00f9)))) (q (q (q (w 0x20c03e800900d6 0xb341d482530732 0xe402c8305027a 0x2cc0d5816280b7) (w 0x20406881b280fb 0xe409e83a901fa 0x23609481c88107 0x234237819b08ad)) (q (w 0x104c16382c900a6 0x6fc1a782bb07ea 0x42c02482e30942 0xefc0cf810d0202) (w 0x20c059807d02c6 0x4f433b81310526 0xc2c18383050612 0x1ac003800500b2))) (q (q (w 0x1616683a90ab2 0x65c07e85b70101 0x1603d8004800f 0xd62024c3bb0339) (w 0x1572035c3bf0426 0x34c181806b0772 0x43409180bb0012 0x3dc07c80b302c6)) (q (w 0xc1409e82cd0752 0x236002803900b2 0xefc108811f0c51 0x4f41cc80050106) (w 0x16418383a9059a 0x42e05b86288203 0x65c0cc81630306 0x1401c80490202))))) (q (q (q (q (w 0xea4166813d0732 0x65c0a081628093 0x12417880d30102 0x1401c8059011a) (w 0xea4166813d0732 0x85415082688093 0x20407e83530942 0x1241da83b700fa)) (q (w 0xb3409e83990072 0x1c0af40498752 0xea41cc804906c2 0x1e01c813d059a) (w 0x5540d780dd0429 0x42c0b1404984aa 0x3f42db83530092 0xb341d480810106))) (q (q (w 0x1c0028039027a 0xc2c06f8470800f 0x164182830709ca 0x13ac09380dc8093) (w 0xc1c16684b70092 0x12602d803900b2 0x2c0b1819f0bd5 0x1c61d4807080fb)) (q (w 0x1f423285850969 0xd41d48183017a 0xc2c05b82230036 0x1c400480bb00b6) (w 0xb341828005027a 0x19f203ec05903b2 0x6dc03840818166 0x34c181808d86b2)))) (q (q (q (w 0x164182813d0752 0x1c07d820f0072 0x37616681d90102 0x6c03e803504e5) (w 0x16d411180490dd6 0x37400480b70176 0x7640408005027a 0x3ec046401b859a)) (q (w 0x1fc0414049827a 0x2406983030092 0xc141d4801b00da 0x83c002803900b2) (w 0x6e16681d90102 0x12610a81390349 0x2c092854d09dd 0xf8c25d847509d2))) (q (q (w 0x1f41f184ec80fb 0x4f40d88049069e 0xc0c00d83050616 0xe416683a901a6) (w 0x1c402c830700b6 0x6a40034039827a 0x2ec08f81630672 0xe4004806d016e)) (q (w 0xc1c09e82cd0036 0xbd2002c00500b2 0x8941638657037e 0x6440bc4007853a) (w 0xa3c129827f07da 0xbfc1848173000e 0x5406983a90606 0x19d400282cd05c6)))))) (q (q (q (q (q (w 0x2403f82150942 0x6dc0a18070800f 0xd44003833b01fa 0x34c16683a90606) (w 0x3f2003c009042a 0x19242e080ab0906 0x143a00ac3a90616 0x1425080150322)) (q (w 0x1c14480d3005e 0x18dc31340158012 0xac00dc4a101b6 0x7d40028015051e) (w 0x24003802f03de 0x88c10f8626800f 0xe635f8182802b 0x302024c1d502ad))) (q (q (w 0x33a02cc2e7060e 0xfec027405b80da 0x1161d48044809f 0x1b60a281d70011) (w 0x1c61d281b70ba1 0x3f203ec0f70b65 0x2061ca81430dba 0x11606682090089)) (q (w 0x20e200834302a1 0x2361dc82b307e5 0x19d2018c3550061 0xf7c0b3809504fa) (w 0x11c00980b4812b 0x1954096810302d2 0xbc39980ab01da 0x11e06686750616)))) (q (q (q (w 0x15ca055c0270dc5 0x17d205ac0fd0afa 0xfca05dc18f02c2 0xf52060c3a10772) (w 0x3343358663008e 0x33e1b48364808f 0x12c202cc34300b1 0x2c25640dd8016)) (q (w 0x40613380da81f7 0x25c1b3826705b9 0x18cc166840d091e 0x122c298848e8207) (w 0x40c24a828b0512 0x2bc01183130932 0x36a080c48d0202 0x40e18382cd043a))) (q (q (w 0x9ec230410b8172 0x149c24d41198316 0x8d408c852d023f 0x1234011803b092a) (w 0x125208cc307050a 0x464245412384f6 0x49e144848e8233 0x49a08cc28b0232)) (q (w 0x4b6142848d00ca 0x4c624c83c70901 0x40a09cc1270232 0x2bc28c82df021a) (w 0x4b430f86e50272 0xc1c16683af0202 0x4c2080c2850232 0x4641ce81010a5e))))) (q (q (q (q (w 0x1232080c307024e 0x164424d4103850a 0xf7c02c8122821b 0x122c0808461024e) (w 0xa1424680650516 0x2040224059824e 0x1e40c4871306d6 0x69a022c2cd060e)) (q (w 0x2740028481026a 0x2061ce82a880cb 0x2403d810f02f9 0xb7c00c80650102) (w 0xe741b383af05ba 0x120418382cd012e 0x1742ac4019800a 0x1ec10a826704ba))) (q (q (w 0xb7c1bf8469042e 0x1140678345073a 0xc1c1668097000a 0x13340c9821480bb) (w 0x174197832d01fa 0x25c1a28079073a 0x12a02ec307059a 0x174069862d005e)) (q (w 0x1424081a3073a 0x150c07e40198032 0x189c0a4832f042a 0xd1403c839d0032) (w 0x6618382cd012e 0xcbc16f809d034d 0x6409a814301fa 0x120418382cd00f2)))) (q (q (q (w 0x119200cc4e1000a 0x45c015404b84f6 0xee41aa801a80bb 0xb341ce855900d6) (w 0x1408580f901ee 0xacc1d780c08037 0x10cc00381bf0a1e 0x34c31681f3005e)) (q (w 0x42c07b801b0012 0xb3404b800500ba 0xa141458019060e 0x6e1d783f2800f) (w 0x15fc239827b0951 0x120406d80b10252 0x19600381db000a 0x11bc22b81a30335))) (q (q (w 0x36c058806509ce 0x640ed80050902 0x6c2884065800e 0x14c028808f0122) (w 0x6dc099839700ca 0x44c06880b50afa 0x4414281f705fe 0x189c06d833b0162)) (q (w 0x83c00a81db0082 0xaf418382cd073a 0x155400380030032 0x1c00c8307059a) (w 0x25406440078516 0x624066867500ba 0x127200ac307059a 0x8c25a80150096))))))) (q (q (q (q (q (q (w 0xa2c1428005000e 0x164003803b00b2 0x12b4011840e800f 0x6e14484c68033) (w 0x127c01f85070901 0xa24002828b08ce 0x1b2003c00700b2 0x11400a8047030a)) (q (w 0x16400381890d6e 0x172003c2cd060e 0x561ca844104fa 0xe7438583e702f6) (w 0xc4c33980cd0312 0x5ec00a81788077 0xc4c0668189073a 0x12d42f3849c802b))) (q (q (w 0x6620780190046 0x57413280ff0e41 0x48420780190e2e 0x19cc0c481110512) (w 0xe541c681a5041e 0x5408d84330882 0xc4c003828b0076 0x2ac0794019850a)) (q (w 0x198c06680190d2e 0x46c2198441072a 0xc4c145803b002a 0x169400a40198312) (w 0x1a5c371403b8516 0xc4c06681890076 0x6429486ab005e 0x661898189019a)))) (q (q (q (w 0x123c01dc5fd0931 0xcfc08f40418032 0x125411a83130046 0xa2c24581030032) (w 0xa2400c848f0082 0x6406f84608033 0xcc2464041892a 0x10424c82850516)) (q (w 0x12a2020c019000e 0x1272022c5810c16 0x120402280230c16 0x1040c384dd008b) (w 0xa14145801908da 0x12e2fe8472808f 0x112028c0010901 0xa2c26e8147050a))) (q (q (w 0x14e0118464808b 0x51c02983c708e5 0x11600c8045050a 0x14e14580e508c5) (w 0x12e02985f90095 0x14e0bb856f02e1 0x4f402985d302e1 0x4025828b0066)) (q (w 0xa1402284810096 0x10400c8007008e 0x11242d3400189ba 0x119c09286c1013a) (w 0x10c42404033890a 0x12f426e80410066 0xa240008467000e 0xa1425640198032))))) (q (q (q (q (w 0x12042b184c70046 0xa240008019030e 0x10c425e40018082 0x3a43154019800e) (w 0x12140fd8015802a 0x33418682850056 0x123c00c84670312 0x2b400f40198002)) (q (w 0xa2c151849e803f 0x120400f846700de 0x148a00fc48f0032 0x61c1ce85710b62) (w 0x64240801f027a 0x124a00cc289091e 0x6fc041401f820a 0x9dc01084fc8047))) (q (q (w 0x18c0348021807e 0x127401f802b8112 0x119425786af0516 0x120400f800705ce) (w 0x41868493040e 0xc340114033850a 0x8e24980190002 0xce00c85cf0065)) (q (w 0x12ac01f85cb0041 0x134404f813f0516 0x7c00382e708ea 0xcc18682070902) (w 0x7e01184930002 0xaa010c2850939 0x1194028803f013e 0x1c1738285095e)))) (q (q (q (w 0x1c1a003c0210032 0x7c200830d002a 0x124c06681890002 0x642e78007050a) (w 0x5620384e0800f 0x1004271828b000d 0x29c000c001003e 0x30c00e8086800f)) (q (w 0x364034806300ee 0xb9c09b807702da 0x403b80850002 0x7614584a28033) (w 0x62c30f84dd0a62 0x120419f84e10902 0x6627183130032 0x85200fc3fb0319))) (q (q (w 0xa242604021811a 0x1e003846c8047 0x9ec25a80310141 0x400380ef08ca) (w 0xa140fd80230902 0xae2fe84b8800f 0x8c14285cf0965 0xa14015403189c6)) (q (w 0xc41ef833f0032 0x8c24080070626 0xa6c10a4007803a 0xc614584a88033) (w 0x6003863d0001 0x1202003c1a3083d 0x112c24040338316 0x1161fb84808083)))))) (q (q (w 0x232023c4010c75 0x2c270404b837e 0x1660c3848080a7 0x120202ec1590901) (w 0x2bc2404063827a 0x1a6059848080cb 0x642035c0b70901 0x51c05c406d828e)) (q (w 0x1ee0ad848080f3 0x1202040c5bd0901 0x155c2404083840e 0x2462dc8480811f) (w 0x194a04ac5c90901 0x19a42404097828e 0x13f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(2,127008962437301),(3,69827377422389),(5,16979533911),(6,54981420294184),(10,141303956250748),(12,139103053660364),(13,138555176222816),(14,2039880),(15,9408979025203304317148),(16,9445881518898026217662),(17,2039904),(18,704566),(21,138552827191382),(22,609136019573626447386241253544),(24,138555176222792),(25,136901614182452),(27,125),(28,74962477469975819721162902),(29,138550679707702),(32,846777896961876020),(34,1121500773102043188),(35,1148554810352066750),(36,1085494519158874285),(37,1153061708849963191),(38,1035951066040688713),(39,9408979025199143248053),(40,1026874047126208553),(41,8322490455),(42,1646678),(44,136901614297140),(45,1044961019980849285),(46,101715899752500),(48,16107765857),(49,12282388532),(50,125905424130100),(51,1351733),(52,125905692565556),(53,125905155432500),(54,136351858360373),(56,9445881516150320717996),(57,138552827150422),(58,74356280566225577106915463),(60,774711505958502453),(61,103914923008052),(62,16912982191),(64,1121499673590530100),(65,1153058409375260724),(70,1153061708849963198),(71,139100905914420),(72,9076626847213594787892),(73,3691421732),(74,1121500773101920308),(75,70126147096801535897665589),(76,1031425481885761669),(77,127008962584740),(79,1031424931324395572),(80,2080823),(81,8449545648294411444359),(82,76473265976266161055375413),(83,47833655205929),(93,9408979023553701331159),(98,2064481),(106,1024092),(110,1139537163924217958),(125,1139533865389334624),(131,1148550411634647206),(132,1148557009375502524),(134,9371765697909122326582),(136,12819341489),(142,1085493418036633764),(157,76773504727881966607212585),(165,68723168157732),(167,139654889193564),(169,1031448572972048517),(178,140204713058509),(181,69824827285557),(188,855785096552431766),(198,9445881522749001416924),(202,47833453879334),(208,77078245457959033134047404),(214,12685050031),(232,132505782591689),(244,9076883578784056991945),(252,1035950524204638342),(261,1148550411634614455),(268,76473265976266161054457892),(291,132506252427473),(295,92915444146229),(337,4899282966),(375,56629546901545),(384,1148554810352246968),(391,123707272921142),(416,17046446167),(421,9445881516150320775343),(427,633902378470275652120437309614),(438,70125372288514438923477063),(444,8892402627796626940069),(480,9445818463007429754929),(483,8389402677),(504,9445881522749001294014),(523,47834259308599),(529,1148557009912447198),(545,9408965508355497320620),(550,5838921781),(557,1134986277444886544),(578,136904230830152),(637,51682885427238),(641,1148557009912430812),(642,76473745654669071571763384),(646,17114325164),(648,1148519072331612310),(653,30240126828564),(656,103366442524819),(657,12147925126),(662,1148557009912398008),(666,7583809577),(668,609123930094064850460490506260),(671,1044961022799585444),(675,572010484829143110),(679,69825498636343),(680,136354474942537),(684,1126035161940942995),(688,8389402704),(689,1024053),(692,828762948898160788),(693,8855401035659521876039),(698,1153061709319905463),(701,8389115957),(705,508960089106333737),(709,14831853648),(710,139654687866952),(711,572010484829044787),(712,69825498677335),(713,7379517354441500713032),(721,7584096329),(724,4899381289),(737,9408965512754617868478),(739,9445881522749001547966),(743,8523620439),(756,925737),(759,1220616),(761,9408947493957323702462),(762,16980353230),(766,1024097),(769,14966071376),(770,1024062),(777,76473745614119079718666312),(780,7342659926432953843847),(781,120960977502356),(785,9445854497302611009720),(789,12282159236),(791,1148557009912316094),(794,9445881516150522241214),(796,1153061708313141311),(801,1040439),(808,9150634525732254580777),(811,1148518522240155798),(815,1148557009375502556),(834,1810557),(835,2751627281),(838,9408961009155191931064),(840,1031445275041407124),(841,4169428084752130842665),(844,463918595274367017),(846,6912925769),(848,4685936918815998287894),(849,136905774579814),(851,124809335308436),(856,1031427681043259561),(866,1368167),(870,9335137994714801275044),(873,77078356138427326098120900),(875,1085497268072390852),(876,2064476),(879,1085493417432424617),(881,100615448477828),(885,12819292332),(886,17114587340),(900,1112516666678870180),(904,8560226109437797523465),(910,8560320698774204096645),(920,1022421581367271574),(922,109959216627784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2735113,get4 s2735113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2735113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1202055c5690901 0x51c0d640ad8a46 0x2c63588480815f 0x1202059c71d0901) (w 0x13c240405b80b6 0x2d62908480809f 0x1202002c0050901 0xc6416e40998132)) (q (w 0xb9205bc1d3065a 0xdda05cc31f00ca 0x12e2060c5c70222 0x8f405140c3878e) (w 0x95c10a80970012 0x11ca04bc31903aa 0x17c22d82990d0e 0xb1414b81d10c36))) (q (q (w 0x28e124823303aa 0xf414d85ef0d21 0x119410a84510726 0x28c195800b05ba) (w 0x924141831903aa 0x158201ec23d048a 0x29416e40a38466 0x75419586cd0172)) (q (w 0xdcc05c40a58632 0x22c07e800d0696 0x13bc1dc850d052a 0x29425c8215054e) (w 0xb141618297054a 0x8f41228233059e 0x75401e86df01b2 0x852006c2830146)))) (q (q (q (w 0x34260403d84aa 0xa1c122823d007a 0x2341b385c2801b 0xa40138182811b) (w 0xbc03a4027841a 0xcbc03482e48053 0xbbc38880e0805f 0xdc2634075817e)) (q (w 0x28e143828301f6 0xcac05182830055 0x2e2015c0a30b9e 0xac172809d0126) (w 0x12c2052c31903aa 0x2942a7846500ea 0xac36b82e5013a 0x34141831903aa))) (q (q (w 0xdb420b402b8146 0x1dc27d816d0702 0x134c05f846c80eb 0x3418c81d500ea) (w 0x41c05e8074814b 0xc640ea80a509c6 0x6203ac02b001a 0xff432f8375045e)) (q (w 0x75419581650da6 0xe1c2f940a58632 0x15603a80548173 0x1d604e814b00c9) (w 0x2fe1a482bb0171 0xb941c6808d042a 0x1d4384811d0a7e 0x12ec05284b90a1a))))) (q (q (q (q (w 0xac00682830632 0x1d60ea80550dbe 0x75402a86df0a19 0x23410a40bf817e) (w 0xc6408e82e5017e 0x1b7c286838d070e 0x24a046c1d500aa 0x1540468065013a)) (q (w 0x2c015814e811b 0x234277829900ea 0x1d4005802b0146 0x23612a80968057) (w 0x1a44049c2970db1 0x274005851b00be 0xc6429f8065011a 0xac05b805502a6))) (q (q (w 0x19c366402b80ea 0x12e202ac09303aa 0x1b401640678b22 0x434246402d87ce) (w 0xa5c01580a30506 0xa5c342806680eb 0x1b1401c406789c6 0x1ac1c3862b0dd6)) (q (w 0xcac36680dd05ba 0x1d4002809f00ce 0x994051828b0506 0x75418c8055005e) (w 0xb041b682e88073 0xa5c039868509b2 0xa0c00281d50632 0xe405280a300aa)))) (q (q (q (w 0xf0c24c4005801a 0xa5c002800d014a 0xea002c0390056 0xac141848d0016) (w 0x1b4398402b8146 0xa2c18c80790a7e 0x93c015862b037e 0x22c0d04039859e)) (q (w 0xee1dc82b3052a 0x8540fc83490171 0x26c08e853f041a 0xe40018017001e) (w 0xa0c18c81d50076 0x6fc12f8005001a 0xb41bf400f8056 0xb941ca80ff06f2))) (q (q (w 0x1b7c024832f05ba 0xa2c18c81d501ee 0xb601583a5001a 0xa0c00785630971) (w 0x3e016800d014a 0x532013c029004d 0xa606181e10b1e 0x3ac07386eb02f1)) (q (w 0x3402b8029041a 0xcac04e828300be 0x1e4051800f09c6 0x5c0ea82dd065e) (w 0x2418c802b0a7e 0xb618c853f002e 0xb402180290419 0x138c195832f00f2)))))) (q (q (q (q (q (w 0x14fc16e809d002e 0x28c006831903aa 0x5e141800f00be 0xa0c05182190185) (w 0xb5400281d5013a 0x3c27185cf002e 0x1bac013400f8146 0xf1c27040178012)) (q (w 0x28c0ea800f0d9a 0x138c2a384b2801f 0x7840fc822b0886 0x7a40018011041a) (w 0x93401e808d065e 0xb7405b8389071e 0x3c35386910a7e 0x34141831903aa))) (q (q (w 0xe01580050146 0x2cc1c48257002d 0x1400686a70d22 0x18c0ea8319005e) (w 0x832002c02b0006 0x1c2401a805d0c32 0x1bac03f80270112 0x75418c802f001a)) (q (w 0x14015805f00c6 0x1400180ad0006 0x162c884ec8007 0xa2c14382990989) (w 0xf6a006c0d50006 0x12007c69100f6 0xa5c2fa823d014a 0xb741c68393001e)))) (q (q (q (w 0x34275832b0d9a 0xa1c262831903aa 0xa0c1458003096e 0xb72007c055000b) (w 0x34275832b0432 0xa2c001831903aa 0x1604e800f000a 0xc366800d09d5)) (q (w 0xe0ea80050516 0x18d2002c059009d 0xe6c00f400d880a 0x3f40348080801f) (w 0x4602c8091011e 0xf6200bc289096d 0x7e1d98357015e 0x112013c0b108d9))) (q (q (w 0x11b2014c0950dc6 0x194236402b81ea 0xbe078846c805b 0x12a01cc00b0919) (w 0xff4060403b874a 0x10e190846c807b 0x11b2024c12f08d9 0xc74236404b8152)) (q (w 0x1560c4846c809f 0x11b202bc12b08d9 0x32c236405d818e 0xce019846c80cb) (w 0x35a033c0ed08d9 0xe6c346406981b2 0x1564032800880d7 0x1541cf873102f2))))) (q (q (q (q (w 0x12402b80fc80db 0x15e14484de8093 0x132039c02d0155 0xa2c24f80758002) (w 0x1ae021806a80f3 0x19e0bd811100cd 0x126203dc06f0a71 0x8203fc4d90d32)) (q (w 0x1302006c405001a 0x2ea010c28300c2 0x17f401084e10746 0xf1c25440218982) (w 0xae4140802080c3 0x20632180248043 0xec2044c28509bd 0xff42ba408b809e))) (q (q (w 0x12e42e784ee811b 0x24e226849a8123 0x1e404483410965 0x25e26f80890966) (w 0x180c11a858b001d 0x113424a400f846a 0x22426f84b3001e 0x7c1f885f4801f)) (q (w 0x4007801f837e 0x137c04b83fb0736 0x113400f848a801f 0xfec1cd8001001e) (w 0x137c04484b3012e 0x137c04484b300f2 0x8d42b084e0801f 0x7c1e384e6803f)))) (q (q (q (w 0x3e0078061001e 0x22424f80750959 0x137a007c00f09be 0x432007c00f0516) (w 0x3a00fc299089a 0x224259400f80ae 0xe7c02a83b080af 0x1e6226805680eb)) (q (w 0x108c0c683490031 0x124a00cc1650736 0x10c03a807980f2 0x126203ac4df001e) (w 0x7c247409782d6 0x103404b8401000e 0x15c0078075080e 0x1d4200809309be))) (q (q (w 0x1e02b800f09be 0x137c007801500e9 0x7e00084d2802b 0xaa03dc07b0109) (w 0x12407e804b0026 0x50c02e806d04d2 0x5f40bc8391072e 0x1ec02f86a100de)) (q (w 0x16442bd82970362 0x68c02a839f0086 0x3c0038015003e 0x1034260805709be) (w 0x7426f800f00ea 0x1d420084e309be 0x1e2d4800f09be 0x15c26f85cf0045))))))) (q (q (q (q (q (q (w 0x4c003858c8027 0x594030401389be 0x6fc01d8047042a 0x1e400984010516) (w 0x3e003800f09be 0x137c003828b0e69 0xe1c2824007801e 0x84147400f8c46)) (q (w 0x5605080248027 0x5600a80210965 0x158c003801f80a6 0x8e2e784c0800f) (w 0x18aa012c0390931 0x1c03185110132 0xe600f80888057 0x2b200fc01f09bd))) (q (q (w 0x9c039806700ca 0xcc016839f00c6 0xba021c007009e 0x65410080bd006a) (w 0xc411a81e3005f 0x153c277830109ce 0xb400d800109b2 0x1264003804f0066)) (q (w 0x7c01c84b30086 0xe41ef8090806b 0x7a00dc01f0036 0x16401540318062) (w 0xe4259803100fe 0x1c01a801f0002 0xac00d84ee8057 0xcc203800e8037)))) (q (q (q (w 0x17d2007c007009e 0x197c00c803d045e 0xe6c19583170212 0x454033401987f6) (w 0x18c0138029011e 0x13c019802d073e 0x164c24f4027800e 0xa42e7804c8053)) (q (w 0x13c02d828b004e 0xe425980010066 0x1c00d801f0512 0xa242e784848053) (w 0x1140da80108057 0x18c02c80990c56 0x12fc34c848f073e 0x4014802b0b9e))) (q (q (w 0x7c14480390966 0x136a008c0070036 0x6425580830276 0xc2038317001e) (w 0x184a001c0070002 0x1c019804f0516 0x17d419b8502801f 0x6c431783f10dda)) (q (w 0x12941fd839b0a6a 0x3c001828b0956 0x13a411a802e801f 0xb4019804f0a5a) (w 0x1c0f180030d32 0x14b4013849a8033 0x1c019804f00b6 0xa62c184e8804f))))) (q (q (q (q (w 0xa400286930929 0x78c0018019004e 0x12cc00d8011001e 0xe003801f0072) (w 0x1a6400cc0330115 0xe6c1fd8005091e 0x3c14480030992 0xe4259801b0022)) (q (w 0x62001c007003e 0x124403b82a3000e 0x136c35183fb000a 0x6c008800f0006) (w 0xe400f80010966 0x18a001c037000e 0x1c0284005800e 0x460038094801f))) (q (q (w 0x2d200cc0070081 0x1c02c401b800e 0x1e0038032804f 0x22014c07d00d1) (w 0x202004c01b0032 0x14c04040198046 0x6414484df006e 0x5ec01480088033)) (q (w 0x9c00280010022 0xdc00f4009873e 0x6600c84e28023 0xba200dc01d0021) (w 0x426a82850ad6 0x64035828b0b46 0x1e00d8011000e 0xa14144804d0959)))) (q (q (q (w 0x44000801b000e 0x3c00580c4800f 0x2e2608003000e 0x4a008c0a7001d) (w 0x1a009c1fb075a 0x125a008c0030022 0xc003800f014e 0x4434e8490803b)) (q (w 0xc007801d0002 0x1a642564011800e 0x13140008285097e 0x6c0098011091e) (w 0x3a000c0070032 0x2400180070aa2 0x3e00381bf011a 0x6fc00780090989))) (q (q (w 0x6c000800b011a 0x626e80070032 0x1812004c0a7000d 0x1a7424883430c72) (w 0x8400a8009004a 0xa0400b400b880a 0x3c004830e801f 0x400c801b0016)) (q (w 0xcd41e080e28013 0x1c40068247017a 0xac40df803b0cae 0xe9400284050ca2) (w 0xfc043806f03f6 0x6c1058003000e 0x400480190512 0x17a4003400189ba)))))) (w 0x2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h52 h53 h58 h59 h64 h78 h79 h96 h106 h108 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u22 := (R u53 (R u21 Z1048 21) 53)
  have u23 := (R u53 (R u21 Z1052 21) 53)
  have u29 := (R u53 (R u21 Z1057 21) 53)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u53 (R u37 Z1876 37) 53)
  have u39 := (R u53 (R u37 Z1880 37) 53)
  have u45 := (R u53 (R u37 Z1885 37) 53)
  have u42 := (R u106 Z2117 106)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u53 (R u37 (R u21 Z2710 21) 37) 53)
  have u55 := (R u53 (R u37 (R u21 Z2716 21) 37) 53)
  have u49 := (R u53 (R u37 (R u21 Z2719 21) 37) 53)
  have u61 := (R u53 (R u37 (R u21 Z2720 21) 37) 53)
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
  have u14 := (R (R u53 Z3955 53) u78 78)
  have u17 := (R u53 Z4005 53)
  have u81 := (R u53 Z4007 53)
  have u33 := (R u53 Z4091 53)
  have u97 := (R u53 Z4093 53)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2735113 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3295,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z557 79),(R u108 (R u106 Z2250 106) 108),(R u53 Z4044 53),(R u79 Z557 79)⟩,⟨(R u85 Z1104 85),Z2645,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1392,(R u57 Z2928 57),Z1392,Z1392⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1939 101),Z3328,(R u1 Z102 1)⟩,⟨Z899,(R u106 Z2372 106),Z4106,Z899⟩,⟨Z1182,Z2691,Z1182,Z1182⟩,⟨(R u32 (R u14 Z1512 14) 32),(R u121 Z3036 121),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩⟩,⟨⟨Z164,Z2045,Z3699,Z164⟩,⟨(R (R Z957 u17 17) u23 23),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R u53 Z4135 53),(R (R Z957 u17 17) u23 23)⟩,⟨(R u121 Z1271 121),(R Z2804 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u79 Z1599 79),Z3158,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u106 Z2152 106),Z4018,(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2591 u122 122),(R u53 Z4158 53),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R Z1338 u122 122),(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z1765,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u108 Z1853 108),Z3302,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u108 (R u106 Z2261 106) 108),Z4049,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1109 85),Z2676,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1429,(R u121 Z2937 121),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1995 101),Z3500,(R u65 Z117 65)⟩,⟨Z921,(R (R (R Z2408 u15 15) u39 39) u45 45),Z4112,Z921⟩,⟨(R u32 Z1202 32),Z2699,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1533,(R u121 Z3040 121),Z1533,Z1533⟩⟩,⟨⟨(R Z191 u76 76),Z2056,Z3854,(R Z191 u76 76)⟩,⟨Z969,(R u108 Z2480 108),Z4140,Z969⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2840,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u12 Z473 12),(R (R u106 Z2168 106) u122 122),Z4026,(R u12 Z473 12)⟩,⟨Z1020,(R (R (R (R (R Z2615 u49 49) u52 52) u55 55) u59 59) u179 179),Z4164,Z1020⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2889,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1797,Z3251,Z1797,Z1797⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1891 101),(R Z3315 u96 96),(R u65 Z64 65)⟩,⟨(R u79 Z759 79),(R u101 Z2310 101),Z4058,(R u79 Z759 79)⟩,⟨(R u85 Z1157 85),Z2680,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R (R Z1446 u76 76) u96 96),(R u121 Z2941 121),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z2000 101),Z3613,(R u65 Z130 65)⟩,⟨Z925,(R u79 Z2418 79),Z4126,Z925⟩,⟨Z1224,Z2793,Z1224,Z1224⟩,⟨Z1553,(R Z3100 u122 122),Z1553,Z1553⟩⟩,⟨⟨Z402,(R (R (R Z2086 u33 33) u42 42) u45 45),Z3908,Z402⟩,⟨Z980,(R (R (R (R (R Z2562 u49 49) u52 52) u54 54) u58 58) u178 178),Z4147,Z980⟩,⟨Z1317,Z2850,Z1317,Z1317⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),Z3198,(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩⟩,⟨⟨(R u12 Z516 12),Z2188,Z4031,(R u12 Z516 12)⟩,⟨Z1039,Z2627,Z1039,Z1039⟩,⟨Z1369,Z2898,Z1369,Z1369⟩,⟨Z1808,Z3259,Z1808,Z1808⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1934 101),Z3319,(R u65 Z71 65)⟩,⟨(R u79 Z812 79),(R u14 Z2345 14),Z4063,(R u79 Z812 79)⟩,⟨(R u85 Z1168 85),Z2685,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u85 Z1488 85),(R (R u121 Z2945 121) u122 122),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u12 Z155 12),Z2031,Z3645,(R u12 Z155 12)⟩,⟨(R Z930 u81 81),(R u79 Z2427 79),Z4131,(R Z930 u81 81)⟩,⟨(R u57 Z1245 57),Z2797,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u79 Z1595 79),(R u121 Z3143 121),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u65 Z441 65),(R u121 Z2109 121),Z3915,(R u65 Z441 65)⟩,⟨Z989,Z2583,Z4152,Z989⟩,⟨Z1328,(R Z2856 u117 117),Z1328,Z1328⟩,⟨(R u106 Z1755 106),(R Z3207 u122 122),(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨(R Z538 u15 15),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4038,(R Z538 u15 15)⟩,⟨(R u85 Z1062 85),Z2641,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1388,Z2908,Z1388,Z1388⟩,⟨(R Z1817 u97 97),Z3263,(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u108 Z1846 108),Z3296,(R u65 Z19 65)⟩,⟨Z558,(R u108 (R u106 Z2251 106) 108),Z4046,Z558⟩,⟨(R u85 Z1106 85),Z2646,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1393,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),Z1393,Z1393⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1941 101),Z3351,(R u1 Z103 1)⟩,⟨(R (R Z904 u17 17) u22 22),(R Z2379 u78 78),(R u53 Z4108 53),(R (R Z904 u17 17) u22 22)⟩,⟨(R u32 Z1199 32),Z2692,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u32 Z1513 32),(R u121 Z3037 121),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z177,Z2047,Z3752,Z177⟩,⟨(R (R Z959 u17 17) u23 23),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4137,(R (R Z959 u17 17) u23 23)⟩,⟨(R u121 Z1274 121),Z2837,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u32 Z1608 32),(R (R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64) u190 190),(R u32 Z1608 32),(R u32 Z1608 32)⟩⟩,⟨⟨(R u12 Z462 12),(R u108 (R u106 Z2154 106) 108),Z4022,(R u12 Z462 12)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2592 u122 122),(R u53 Z4160 53),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R Z1339 u122 122),(R (R (R (R Z2885 u52 52) u54 54) u64 64) u184 184),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z1773,(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1854,Z3304,(R u1 Z37 1)⟩,⟨(R u79 Z660 79),(R u108 (R u106 Z2263 106) 108),Z4053,(R u79 Z660 79)⟩,⟨(R u85 Z1110 85),Z2677,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1435,(R u121 Z2938 121),Z1435,Z1435⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1996 101),Z3505,(R u65 Z118 65)⟩,⟨Z922,Z2411,Z4113,Z922⟩,⟨Z1215,Z2790,Z1215,Z1215⟩,⟨Z1544,(R u121 Z3041 121),Z1544,Z1544⟩⟩,⟨⟨(R u79 Z335 79),Z2058,Z3868,(R u79 Z335 79)⟩,⟨Z970,Z2485,(R u53 Z4142 53),Z970⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2841,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1712,Z3186,Z1712,Z1712⟩⟩,⟨⟨(R u106 Z495 106),Z2170,Z4027,(R u106 Z495 106)⟩,⟨Z1029,(R (R (R (R (R Z2616 u49 49) u52 52) u55 55) u59 59) u179 179),Z4165,Z1029⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2894,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z1798,Z3252,Z1798,Z1798⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1895 101),(R Z3316 u96 96),(R u65 Z65 65)⟩,⟨(R u79 Z768 79),(R u101 Z2322 101),(R u53 Z4059 53),(R u79 Z768 79)⟩,⟨(R u85 Z1159 85),Z2682,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u85 Z1475 85),(R u121 Z2942 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z139,Z2011,Z3633,Z139⟩,⟨Z927,(R u79 Z2424 79),(R u53 Z4127 53),Z927⟩,⟨(R Z1230 u96 96),Z2794,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u32 Z1560 32),(R u121 Z3132 121),(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩,⟨⟨Z405,(R u121 (R u106 Z2093 106) 121),Z3909,Z405⟩,⟨Z982,(R (R (R (R (R Z2563 u49 49) u52 52) u54 54) u58 58) u178 178),(R u53 Z4148 53),Z982⟩,⟨Z1322,Z2851,Z1322,Z1322⟩,⟨Z1750,Z3199,Z1750,Z1750⟩⟩,⟨⟨(R u12 Z520 12),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4032,(R u12 Z520 12)⟩,⟨Z1040,Z2630,Z1040,Z1040⟩,⟨Z1372,Z2899,Z1372,Z1372⟩,⟨Z1810,Z3260,Z1810,Z1810⟩⟩⟩,⟨⟨⟨Z87,(R u101 Z1936 101),Z3323,Z87⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u106 Z2361 106),Z4064,(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R u85 Z1170 85),Z2686,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u85 Z1490 85),(R u121 Z3026 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z2034 u38 38) u39 39),Z3651,(R u12 Z156 12)⟩,⟨(R Z932 u81 81),(R u79 Z2428 79),Z4132,(R Z932 u81 81)⟩,⟨(R (R Z1256 u17 17) u29 29),Z2798,(R (R Z1256 u17 17) u29 29),(R (R Z1256 u17 17) u29 29)⟩,⟨(R u79 Z1596 79),(R u121 Z3144 121),(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R u65 Z447 65),(R u108 (R u106 Z2144 106) 108),Z3916,(R u65 Z447 65)⟩,⟨Z990,Z2586,Z4153,Z990⟩,⟨Z1331,Z2859,Z1331,Z1331⟩,⟨Z1757,(R Z3209 u122 122),Z1757,Z1757⟩⟩,⟨⟨(R u79 Z550 79),(R u108 Z2201 108),Z4040,(R u79 Z550 79)⟩,⟨(R u85 Z1066 85),Z2642,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1389,Z2909,Z1389,Z1389⟩,⟨Z1818,Z3291,Z1818,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1848,Z3298,(R u65 Z21 65)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u108 (R u106 Z2252 106) 108),Z4047,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1107 85),Z2674,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1422,(R u121 Z2935 121),Z1422,Z1422⟩⟩,⟨⟨(R u1 Z104 1),Z1957,Z3427,(R u1 Z104 1)⟩,⟨(R (R Z906 u17 17) u22 22),Z2382,Z4110,(R (R Z906 u17 17) u22 22)⟩,⟨(R u32 Z1200 32),Z2696,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R u121 Z3038 121),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩⟩,⟨⟨Z186,Z2049,Z3756,Z186⟩,⟨(R (R Z962 u17 17) u23 23),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4138,(R (R Z962 u17 17) u23 23)⟩,⟨(R u121 Z1277 121),Z2838,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64) u190 190),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R u108 (R u106 Z2156 106) 108),Z4024,(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2593 u122 122),Z4162,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R Z1340 u122 122),Z2886,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z1785,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1867,Z3307,(R u1 Z38 1)⟩,⟨(R (R Z669 u69 69) u78 78),(R u108 Z2266 108),Z4055,(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1111 85),Z2678,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R (R Z1441 u76 76) u96 96),(R u121 Z2939 121),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1997 101),Z3506,(R u65 Z128 65)⟩,⟨Z923,Z2414,Z4124,Z923⟩,⟨Z1220,Z2791,Z1220,Z1220⟩,⟨(R (R Z1547 u78 78) u96 96),Z3052,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u79 Z343 79),Z2064,Z3900,(R u79 Z343 79)⟩,⟨Z971,(R u121 Z2516 121),Z4144,Z971⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2842,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1728,Z3192,Z1728,Z1728⟩⟩,⟨⟨(R u106 Z505 106),Z2181,(R u53 Z4028 53),(R u106 Z505 106)⟩,⟨Z1037,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4166,Z1037⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2896,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z1799,Z3257,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3317,(R u65 Z67 65)⟩,⟨(R u79 Z773 79),Z2325,Z4061,(R u79 Z773 79)⟩,⟨(R u85 Z1166 85),Z2683,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u85 Z1481 85),(R u121 Z2943 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z141,Z2028,Z3641,Z141⟩,⟨Z928,Z2425,Z4129,Z928⟩,⟨Z1235,Z2795,Z1235,Z1235⟩,⟨(R u79 Z1591 79),(R u121 Z3137 121),(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R u1 Z408 1),(R u121 (R u106 Z2096 106) 121),(R u53 Z3912 53),(R u1 Z408 1)⟩,⟨(R Z983 u81 81),Z2574,Z4150,(R Z983 u81 81)⟩,⟨Z1325,Z2852,Z1325,Z1325⟩,⟨(R u106 Z1752 106),(R Z3205 u122 122),(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩,⟨⟨(R u12 Z521 12),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4033,(R u12 Z521 12)⟩,⟨Z1041,Z2636,Z1041,Z1041⟩,⟨Z1375,Z2906,Z1375,Z1375⟩,⟨Z1811,Z3261,Z1811,Z1811⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u101 Z1937 101),Z3325,(R u1 Z91 1)⟩,⟨Z883,(R u106 Z2366 106),Z4104,Z883⟩,⟨(R u85 Z1171 85),Z2688,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u85 Z1493 85),(R u121 Z3027 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u12 Z158 12),Z2043,Z3690,(R u12 Z158 12)⟩,⟨Z936,Z2435,Z4133,Z936⟩,⟨(R u121 Z1265 121),(R Z2802 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1597,(R u121 Z3150 121),Z1597,Z1597⟩⟩,⟨⟨Z455,(R u108 (R u106 Z2145 106) 108),Z3917,Z455⟩,⟨Z1001,(R Z2588 u122 122),(R u53 Z4154 53),Z1001⟩,⟨(R Z1336 u122 122),(R (R (R (R (R Z2880 u52 52) u54 54) u55 55) u64 64) u184 184),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z1758 106),(R Z3210 u122 122),(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩,⟨⟨Z554,(R u108 Z2205 108),Z4041,Z554⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2643,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1390,Z2910,Z1390,Z1390⟩,⟨Z1819,Z3292,Z1819,Z1819⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u108 Z1849 108),Z3301,(R u65 Z25 65)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u108 (R u106 Z2260 106) 108),Z4048,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1108 85),Z2675,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1424,(R u121 Z2936 121),Z1424,Z1424⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1985 101),Z3495,(R u65 Z116 65)⟩,⟨Z920,Z2388,Z4111,Z920⟩,⟨Z1201,Z2697,Z1201,Z1201⟩,⟨(R u14 Z1519 14),(R u121 Z3039 121),(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨(R Z189 u76 76),Z2051,Z3823,(R Z189 u76 76)⟩,⟨Z967,(R u108 Z2478 108),Z4139,Z967⟩,⟨Z1288,Z2839,Z1288,Z1288⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u108 (R u106 Z2158 106) 108),Z4025,(R u14 (R u12 Z471 12) 14)⟩,⟨Z1018,Z2594,Z4163,Z1018⟩,⟨Z1341,Z2887,Z1341,Z1341⟩,⟨(R (R Z1787 u33 33) u39 39),Z3246,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1889 101),(R Z3314 u96 96),(R u65 Z63 65)⟩,⟨(R u79 Z755 79),(R u108 (R Z2274 u76 76) 108),Z4056,(R u79 Z755 79)⟩,⟨(R u85 Z1156 85),Z2679,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R Z1445 u76 76) u96 96),(R u121 Z2940 121),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1998 101),Z3555,(R u65 Z129 65)⟩,⟨Z924,Z2416,Z4125,Z924⟩,⟨Z1221,Z2792,Z1221,Z1221⟩,⟨(R (R Z1550 u78 78) u96 96),(R u108 Z3097 108),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨(R u79 Z346 79),(R u57 Z2080 57),Z3901,(R u79 Z346 79)⟩,⟨Z979,Z2541,Z4145,Z979⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2849,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1734 u33 33) u38 38) u42 42),Z3193,(R (R (R Z1734 u33 33) u38 38) u42 42),(R (R (R Z1734 u33 33) u38 38) u42 42)⟩⟩,⟨⟨Z512,Z2185,Z4030,Z512⟩,⟨Z1038,(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z4167,Z1038⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2897,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨Z1801,Z3258,Z1801,Z1801⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1932 101),Z3318,(R u65 Z69 65)⟩,⟨(R u79 Z776 79),Z2329,Z4062,(R u79 Z776 79)⟩,⟨(R u85 Z1167 85),Z2684,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u85 Z1482 85),(R u121 Z2944 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u12 Z150 12),Z2030,Z3644,(R u12 Z150 12)⟩,⟨Z929,(R u79 Z2426 79),Z4130,Z929⟩,⟨(R u57 Z1239 57),Z2796,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1592,(R u121 Z3138 121),Z1592,Z1592⟩⟩,⟨⟨(R u65 Z434 65),(R u121 (R u106 Z2100 106) 121),Z3914,(R u65 Z434 65)⟩,⟨(R Z985 u81 81),Z2580,Z4151,(R Z985 u81 81)⟩,⟨Z1326,(R Z2855 u117 117),Z1326,Z1326⟩,⟨Z1754,(R Z3206 u122 122),Z1754,Z1754⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4034,(R u12 Z522 12)⟩,⟨(R u85 Z1060 85),Z2639,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1378,Z2907,Z1378,Z1378⟩,⟨(R Z1813 u97 97),Z3262,(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u101 Z1938 101),Z3327,(R u1 Z92 1)⟩,⟨Z898,(R u106 Z2367 106),Z4105,Z898⟩,⟨Z1180,Z2689,Z1180,Z1180⟩,⟨Z1500,(R u121 Z3029 121),Z1500,Z1500⟩⟩,⟨⟨(R u12 Z161 12),Z2044,Z3691,(R u12 Z161 12)⟩,⟨Z945,Z2437,Z4134,Z945⟩,⟨(R u121 Z1268 121),(R Z2803 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u79 Z1598 79),(R Z3155 u117 117),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨Z459,(R u108 (R u106 Z2147 106) 108),Z4017,Z459⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2589 u122 122),(R u53 Z4156 53),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R Z1337 u122 122),(R (R (R (R (R Z2881 u52 52) u54 54) u55 55) u64 64) u184 184),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z1761 u97 97),Z3211,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u79 Z555 79),Z2222,Z4043,(R u79 Z555 79)⟩,⟨(R u85 Z1103 85),Z2644,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1391,Z2911,Z1391,Z1391⟩,⟨(R (R (R Z1842 u44 44) u52 52) u164 164),Z3293,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z1842 u44 44) u52 52) u164 164)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
