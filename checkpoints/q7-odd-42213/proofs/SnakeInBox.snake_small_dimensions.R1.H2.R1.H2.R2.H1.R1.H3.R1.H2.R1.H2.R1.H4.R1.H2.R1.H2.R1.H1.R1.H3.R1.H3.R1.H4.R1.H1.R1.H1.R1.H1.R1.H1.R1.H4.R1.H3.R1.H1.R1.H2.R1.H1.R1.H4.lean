import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (lf 286725) (lf 7449485359) (lf 123709085573265) (lf 3277117)) (node (lf 918828891648401540) (lf 1107989974220161190) (lf 1144037465621479630) (lf 138548666662936)) (node (lf 981886983818403986) (lf 69823216672815) (lf 16980484269) (lf 125356405981236)) (node (lf 99517413499013) (lf 113812943986823) (lf 563017030879117372) (lf 16913358972))) (node (node (lf 11074084997) (lf 26941055115281) (lf 14832787605) (lf 3178833)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 15504023779) (lf 139648446742556)) (node (lf 1302559) (lf 105015642808479) (lf 140203773452495) (lf 12885450816)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 9445881521099734106334) (lf 127004935774343))) (node (node (lf 1122313) (lf 12953460905) (lf 14967070875) (lf 3252619)) (node (lf 12147925139) (lf 95509714816837451367415836) (lf 1108016365720846534) (lf 12080021539)) (node (lf 106113677910161) (lf 141300197728417) (lf 67076786634802) (lf 15435874371)) (node (lf 96768365985928) (lf 15906513101) (lf 3162371) (lf 96768365985928))) (node (node (lf 92918464454789) (lf 32988906012708) (lf 16980386013) (lf 138548129792016)) (node (lf 450579) (lf 139100905906333) (lf 909419) (lf 11274838056)) (node (lf 417827) (lf 13758963909) (lf 8523849851) (lf 125359358771296)) (node (lf 7315267629) (lf 14966972615) (lf 3211543) (lf 7315267629)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 15101206733) (lf 3309887)) (node (lf 113810124972175) (lf 1107989974220161190) (lf 1144036915530023070) (lf 92369446043676)) (node (lf 51131384569877) (lf 106115691405495) (lf 139104127393965) (lf 138550545711156)) (node (lf 1026919682631073957) (lf 1035941177349128326) (lf 139104127525053) (lf 1026919682631073957))) (node (node (lf 11074183301) (lf 106114751783081) (lf 680007) (lf 3342685)) (node (lf 15944596496403) (lf 33539064504349) (lf 486444291670442020) (lf 100066161770526)) (node (lf 855771900802187406) (lf 9371810785588751483038) (lf 16040960209) (lf 125357211287616)) (node (lf 819750800968704134) (lf 1925325) (lf 9445881518900173848766) (lf 819750800968704134))) (node (node (lf 40133852209157) (lf 1466419) (lf 53332555816989) (lf 85771570872336)) (node (lf 10268876933) (lf 103916399665309) (lf 1108016365720617126) (lf 1597475)) (node (lf 106113677893785) (lf 9445602264933595480224) (lf 2023603) (lf 1597547)) (node (lf 483363) (lf 15906611405) (lf 3252619) (lf 483363))) (node (node (lf 92919001391241) (lf 32988905898004) (lf 16980353229) (lf 10200834072)) (node (lf 1253401) (lf 1564735) (lf 1958123) (lf 125355600674856)) (node (lf 29139809902597) (lf 125907571875973) (lf 8523833403) (lf 138553498501216)) (node (lf 11879686309) (lf 14966972559) (lf 3309861) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 16040452263) (lf 14027399313) (lf 3293511)) (node (lf 927837191354310790) (lf 4228341811) (lf 794704) (lf 10469531676)) (node (lf 121506840682645) (lf 106115691372703) (lf 69826438291503) (lf 109963377180726)) (node (lf 30239724216359) (lf 360328107062231048) (lf 1139548160517701820) (lf 30239724216359))) (node (node (lf 581639) (lf 12953460911) (lf 1646745) (lf 3244397)) (node (lf 29139004497941) (lf 68723839311925) (lf 125909249589412) (lf 109961766567966)) (node (lf 999903581619609742) (lf 4362584124) (lf 140753462198448) (lf 138551351017536)) (node (lf 216195324652584968) (lf 1794243) (lf 141304359002305) (lf 216195324652584968))) (node (node (lf 40134926082057) (lf 3959873587) (lf 68725718491165) (lf 98965710602256)) (node (lf 12147925125) (lf 106115557138589) (lf 843849) (lf 15435874339)) (node (lf 106113677861009) (lf 581699) (lf 1859795) (lf 17047249022)) (node (lf 1925293) (lf 7449747535) (lf 3350935) (lf 1925293))) (node (node (lf 24740957921293) (lf 103366241173652) (lf 9298167940976811278492) (lf 105563317338136)) (node (lf 87421711769747) (lf 35738356211759) (lf 68726792429645) (lf 138549740404776)) (node (lf 55528894275589) (lf 8412634141899923931268) (lf 17114816731) (lf 15772450916)) (node (lf 11611185293) (lf 53331750412361) (lf 3195179) (lf 11611185293)))) (node (node (node (lf 4630683653) (lf 1450033) (lf 745555) (lf 3244363)) (node (lf 114908697043081) (lf 12685107355) (lf 17248821469) (lf 125354795368476)) (node (lf 8117414157133615939732) (lf 140200686117023) (lf 16040911023) (lf 12214689846)) (node (lf 96218610196615) (lf 13490495625) (lf 69827176546366) (lf 96218610196615))) (node (node (lf 11208351879) (lf 106114751766673) (lf 549489738181656602) (lf 3244399)) (node (lf 10182836931262867980292) (lf 33538661785629) (lf 7449927751) (lf 10604077086)) (node (lf 123705863954589) (lf 141300197744829) (lf 140753327751344) (lf 15033172035)) (node (lf 96768366002340) (lf 7315529805) (lf 17249050849) (lf 96768366002340))) (node (node (lf 110510650499207) (lf 12550856883) (lf 16980353243) (lf 109960827043856)) (node (lf 253977) (lf 139101174472861) (lf 827433) (lf 17046683683)) (node (lf 8265006124671624741008) (lf 1630403) (lf 17114783975) (lf 13422649416)) (node (lf 128655344124076) (lf 495439944778039310) (lf 3227925) (lf 128655344124076))) (node (node (lf 112710479126669) (lf 1499191) (lf 123710025097375) (lf 125354526933016)) (node (lf 102815008776339) (lf 69823350956079) (lf 16980484325) (lf 12080144436)) (node (lf 125905692598437) (lf 6912860231) (lf 68727731888189) (lf 15772467302)) (node (lf 15906218125) (lf 53331750363153) (lf 3326251) (lf 15906218125))))) (node (node (node (node (lf 286739) (lf 7449468967) (lf 14027448465) (lf 3162431)) (node (lf 918828892453707908) (lf 135252682399922) (lf 1008928926708908190) (lf 139648178307096)) (node (lf 981886983952621714) (lf 69823216672799) (lf 15906480301) (lf 126455917625396)) (node (lf 125906229502117) (lf 127007083520135) (lf 68726725247036) (lf 17046683755))) (node (node (lf 10000375941) (lf 35737416605713) (lf 1810581) (lf 3293521)) (node (lf 172051) (lf 1548349) (lf 1053968771944571074) (lf 10603487262)) (node (lf 105014166282395) (lf 140200551833775) (lf 140203773452463) (lf 13087801408)) (node (lf 100617059360903) (lf 1695949) (lf 9445881521099734106302) (lf 100617059360903))) (node (node (lf 22541129293831) (lf 11879653521) (lf 9224371956933029675162) (lf 3187075)) (node (lf 99516339658901) (lf 106115557187765) (lf 1108016365720846502) (lf 12214255651)) (node (lf 123705863954577) (lf 869299194305052832) (lf 2056439) (lf 15436636262)) (node (lf 368675) (lf 14832738501) (lf 3187075) (lf 368675))) (node (node (lf 110510650499205) (lf 32988906012692) (lf 15101304989) (lf 139647641436176)) (node (lf 450591) (lf 7084401006900703232156) (lf 876643) (lf 13087604776)) (node (lf 811043) (lf 125907840344261) (lf 8389615707) (lf 126458870415456)) (node (lf 7315234853) (lf 16040714439) (lf 3178789) (lf 7315234853)))) (node (node (node (lf 1597575) (lf 16040468655) (lf 123709085556881) (lf 3326271)) (node (lf 96217938911367) (lf 1531963) (lf 1843297) (lf 98966515908636)) (node (lf 86322065875085) (lf 106115691405471) (lf 9298226494919463764140) (lf 139650057355316)) (node (lf 1026915284316102788) (lf 1646665) (lf 1153060609606910172) (lf 1026915284316102788))) (node (node (lf 13221798021) (lf 97318524493969) (lf 671814) (lf 3318163)) (node (lf 29138736029715) (lf 68723570860085) (lf 130307497435301) (lf 105563719991326)) (node (lf 999887088878043278) (lf 9371806279240076607646) (lf 16040960177) (lf 126456722931776)) (node (lf 1384489) (lf 1695939) (lf 9408965512754617893054) (lf 1384489))) (node (node (lf 22541666230281) (lf 3691421747) (lf 68725718605853) (lf 86871082516496)) (node (lf 12147957909) (lf 139100906021045) (lf 9076870067985174806694) (lf 13422362659)) (node (lf 123705863938201) (lf 1153027620231053472) (lf 2056419) (lf 16912449603)) (node (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 3260675) (lf 10994736881380318609442))) (node (node (lf 110511187435657) (lf 103915996995749) (lf 14832738461) (lf 92369177608216)) (node (lf 1677885448) (lf 35738356244535) (lf 1925347) (lf 126455112319016)) (node (lf 55528894308389) (lf 15369609413) (lf 17114833147) (lf 139653010145376)) (node (lf 12685025453) (lf 16040714383) (lf 3211559) (lf 12685025453)))) (node (node (node (lf 1409359877) (lf 16040583343) (lf 15101206673) (lf 3342663)) (node (lf 1187857) (lf 4501284810151336230938) (lf 6510313552) (lf 13087506460)) (node (lf 103914386137229) (lf 140200686117047) (lf 13503516619794991923246) (lf 123157516910646)) (node (lf 56628540203047) (lf 13490512069) (lf 1153060608667254972) (lf 56628540203047))) (node (node (lf 9597689991) (lf 11879702673) (lf 15034024088) (lf 3309933)) (node (lf 29138736029701) (lf 35738221912093) (lf 1062975421309026468) (lf 123155906297886)) (node (lf 88521357631641) (lf 4362584112) (lf 130857723101360) (lf 139650862661696)) (node (lf 97318121824421) (lf 1925339) (lf 17249067233) (lf 97318121824421))) (node (node (lf 79791760605864921497911300) (lf 12282405043) (lf 12839366271999406604316) (lf 100065222246416)) (node (lf 3691192339) (lf 139101174472885) (lf 843817) (lf 876579)) (node (lf 123708011454617) (lf 680003) (lf 1859763) (lf 123158724870216)) (node (lf 1532079) (lf 7449731143) (lf 3178761) (lf 1532079))) (node (node (lf 86321394720901) (lf 99517749035156) (lf 140202833862875) (lf 13087473688)) (node (lf 102815008792731) (lf 35738356211743) (lf 68726792429613) (lf 139649252048936)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 17114816699) (lf 138553766936676)) (node (lf 15906218149) (lf 53331750412305) (lf 3244331) (lf 15906218149)))) (node (node (node (lf 4630814725) (lf 35737416622121) (lf 1794259) (lf 3260747)) (node (lf 7674566190327676371080) (lf 16845873339) (lf 9445746397716005126304) (lf 126454307012636)) (node (lf 8117414157133615939724) (lf 105015911309471) (lf 17114718415) (lf 15772074038)) (node (lf 127005338443943) (lf 14027399305) (lf 8523825214) (lf 127005338443943))) (node (node (lf 13355835527) (lf 12953460909) (lf 14967087323) (lf 3285391)) (node (lf 99516071190675) (lf 68723570810925) (lf 61029808136231) (lf 138549069316126)) (node (lf 88521357598865) (lf 106115691323553) (lf 1007699) (lf 15033983072)) (node (lf 792726454291169416) (lf 7315628109) (lf 17249050817) (lf 792726454291169416))) (node (node (lf 92919001325703) (lf 12282388627) (lf 14832853149) (lf 123154966773776)) (node (lf 3691192327) (lf 103915996946589) (lf 598057) (lf 98967321215016)) (node (lf 8265006124671490523280) (lf 1728707) (lf 17114783927) (lf 15772221512)) (node (lf 1417261) (lf 14027448519) (lf 3277077) (lf 1417261))) (node (node (lf 95118293049477) (lf 4228309043) (lf 140202833862815) (lf 126454038577176)) (node (lf 120407194820755) (lf 69823350956063) (lf 15906676941) (lf 13087703092)) (node (lf 99517145063557) (lf 6912794631) (lf 68727664902236) (lf 138553901154406)) (node (lf 1433647) (lf 12396576851988690042896) (lf 3178801) (lf 1433647))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449600047) (lf 14027432137) (lf 3211583)) (node (lf 87420906365063) (lf 135252212596902) (lf 1144037465621479582) (lf 86871887822876)) (node (lf 1286173) (lf 96111964126363120197550110) (lf 139104127590605) (lf 12080472116)) (node (lf 125906229436549) (lf 927851487757353094) (lf 141304224653533) (lf 17047576702))) (node (node (lf 11074117765) (lf 35737416572945) (lf 1613973) (lf 3178845)) (node (lf 945853788618653843) (lf 35738222026805) (lf 1876069) (lf 92369580261406)) (node (lf 122606352326811) (lf 140200551833759) (lf 9372022478413690945710) (lf 109964048269376)) (node (lf 127005875364007) (lf 1679555) (lf 9445881521099733975230) (lf 127005875364007))) (node (node (lf 13745036271621) (lf 12953460881) (lf 1810525) (lf 3219847)) (node (lf 10537345173) (lf 106115557187741) (lf 1071983720075411622) (lf 12885426211)) (node (lf 123708011454623) (lf 1153027620231151792) (lf 2023651) (lf 876611)) (node (lf 483373) (lf 15906480325) (lf 3195139) (lf 483373))) (node (node (lf 92919001325701) (lf 29140413874196) (lf 123709890863261) (lf 85772107743256)) (node (lf 450567) (lf 9298023808194401697964) (lf 1007723) (lf 109962437656616)) (node (lf 1351717) (lf 15369576645) (lf 8389615675) (lf 15033262176)) (node (lf 7315365933) (lf 13893165199) (lf 3195173) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 14027432081) (lf 3350935)) (node (lf 113811198828687) (lf 4228358203) (lf 6510313552) (lf 100066027552796)) (node (lf 103914386186381) (lf 140200686117051) (lf 1957999) (lf 105565330604086)) (node (lf 1026919682631049348) (lf 5436416071) (lf 1153060609606910140) (lf 1026919682631049348))) (node (node (lf 73735) (lf 11879702697) (lf 1843401) (lf 3228003)) (node (lf 29139004465171) (lf 35738221977645) (lf 129757741859012) (lf 10603749406)) (node (lf 999903581619609754) (lf 1581121) (lf 15906513073) (lf 12885778496)) (node (lf 26940786663461) (lf 1794255) (lf 17249067261) (lf 26940786663461))) (node (node (lf 40133852274697) (lf 3959857203) (lf 68725987057741) (lf 9663963152)) (node (lf 10537312389) (lf 139100906021021) (lf 843877) (lf 15033172003)) (node (lf 123705863938193) (lf 1153027620096835744) (lf 2056403) (lf 16913031292)) (node (lf 1433773) (lf 1695823) (lf 3293443) (lf 1433773))) (node (node (lf 110512261177481) (lf 103915996881045) (lf 16980353181) (lf 98966247473176)) (node (lf 10805780617) (lf 35738356244511) (lf 2056427) (lf 11275165736)) (node (lf 29140078338053) (lf 13758931077) (lf 16980599003) (lf 126459138850916)) (node (lf 15906250925) (lf 8781650092566125265038) (lf 3227943) (lf 15906250925)))) (node (node (node (lf 2483101701) (lf 16040452239) (lf 8265082710607389065360) (lf 3162443)) (node (lf 44533509398537) (lf 12819341499) (lf 15101321437) (lf 109961632350236)) (node (lf 6936696433977169445004) (lf 106115691307167) (lf 17114718439) (lf 125356540198966)) (node (lf 88859811084653856798556166) (lf 114912455614601) (lf 2089087) (lf 88859811084653856798556166))) (node (node (lf 11208302727) (lf 106114751766697) (lf 1794139) (lf 3342701)) (node (lf 29139004465157) (lf 68723839311917) (lf 129757741613220) (lf 125354929586206)) (node (lf 88521357631633) (lf 4362567728) (lf 1153052362329948336) (lf 13422362691)) (node (lf 92919941079177) (lf 1053962173398220994) (lf 17249067201) (lf 92919941079177))) (node (node (lf 84122371432583) (lf 12550840499) (lf 12839492372788972978204) (lf 105562780467216)) (node (lf 204819) (lf 106115557073053) (lf 6912811049) (lf 1925155)) (node (lf 123708011454609) (lf 811075) (lf 1728691) (lf 125357748158536)) (node (lf 1925295) (lf 5302181903) (lf 3211529) (lf 1925295))) (node (node (lf 112709673787525) (lf 846776247694688404) (lf 123710025195679) (lf 109961363914776)) (node (lf 120407194837147) (lf 69823350956087) (lf 13429788191944845590604) (lf 100067638165556)) (node (lf 99517413531813) (lf 5302198343) (lf 16846119099) (lf 139653278580836)) (node (lf 12684992653) (lf 53331750395977) (lf 3260715) (lf 12684992653)))) (node (node (node (lf 9463472261) (lf 35737416622097) (lf 1728659) (lf 3293515)) (node (lf 7674638256168252850316) (lf 12819325083) (lf 1859683) (lf 10469859356)) (node (lf 8117414155484147122316) (lf 140200551866551) (lf 17114718383) (lf 138550679928886)) (node (lf 100616656707719) (lf 936859236700815496) (lf 8523726910) (lf 100616656707719))) (node (node (lf 13356032135) (lf 11879686289) (lf 16846135515) (lf 3309935)) (node (lf 99516339626131) (lf 68723570810909) (lf 131407143297191) (lf 139648580960286)) (node (lf 106113677910169) (lf 106115557105825) (lf 1007667) (lf 15301640259)) (node (lf 92919873962120) (lf 14027432133) (lf 141304224555201) (lf 92919873962120))) (node (node (lf 110512261111943) (lf 12550824083) (lf 139103053766813) (lf 125353990062096)) (node (lf 204807) (lf 139100905971885) (lf 1925227) (lf 100066832859176)) (node (lf 303139) (lf 1859779) (lf 16577781943) (lf 138551887888456)) (node (lf 3288703013) (lf 14966989007) (lf 3293461) (lf 3288703013))) (node (node (lf 112710479093893) (lf 34088551858214) (lf 140202699612319) (lf 10201423896)) (node (lf 120409073901723) (lf 69823216705591) (lf 15906676909) (lf 109963242962996)) (node (lf 125906229469349) (lf 98531217785703672605851654) (lf 68727664902204) (lf 139653412798566)) (node (lf 3288719399) (lf 14027448521) (lf 3211569) (lf 3288719399))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 114912724066449) (lf 3277119)) (node (lf 96217938927759) (lf 135252682399910) (lf 1144037465621381278) (lf 10469269532)) (node (lf 51129237069845) (lf 96114251522628260181950494) (lf 139104127590573) (lf 15772057652)) (node (lf 810742502202318980) (lf 1035937878814244998) (lf 141304224653501) (lf 139654889193596))) (node (node (lf 13221601413) (lf 11215841098488869093392) (lf 120960373522580) (lf 3277149)) (node (lf 1220629) (lf 68723839311931) (lf 7315693605) (lf 98966650126366)) (node (lf 122608365592731) (lf 140200551768223) (lf 17248936173) (lf 123158187999296)) (node (lf 127005875298439) (lf 1794253) (lf 9445881521099197104318) (lf 127005875298439))) (node (node (lf 22541666164741) (lf 7084346957107568115856) (lf 68725987057755) (lf 83572547584016)) (node (lf 99516071190661) (lf 139101174472891) (lf 1108012517094375590) (lf 548899)) (node (lf 88521223381137) (lf 1153027620231151776) (lf 2023635) (lf 1925187)) (node (lf 876591) (lf 13758931085) (lf 3227907) (lf 876591))) (node (node (lf 110512261111941) (lf 270245118056103956) (lf 139103322218653) (lf 86871619387416)) (node (lf 10256632915856673882118) (lf 9298023808194401632412) (lf 1941739) (lf 123156577386536)) (node (lf 29140078370853) (lf 13490495621) (lf 8523833435) (lf 15772418144)) (node (lf 3984766962290204639244) (lf 16040845519) (lf 3227941) (lf 3984766962290204639244)))) (node (node (node (lf 106662426886276) (lf 11745419407) (lf 15101206729) (lf 3227975)) (node (lf 927837190414786694) (lf 4094124059) (lf 794716) (lf 105563585773596)) (node (lf 121506572230797) (lf 106115691372719) (lf 69826438291535) (lf 13087719478)) (node (lf 1368103) (lf 44535120453641) (lf 1153060609606779068) (lf 1368103))) (node (node (lf 319495) (lf 106114751783057) (lf 1843353) (lf 3178861)) (node (lf 15944596496389) (lf 35738221977629) (lf 129757741858980) (lf 13087522846)) (node (lf 8191210140627843104910) (lf 35738289143856) (lf 140753462198480) (lf 15772155968)) (node (lf 26940786647049) (lf 1925327) (lf 141304359002337) (lf 26940786647049))) (node (node (lf 40134926016521) (lf 3557187603) (lf 68725987057693) (lf 92368640737296)) (node (lf 12147990677) (lf 106115557138605) (lf 6913040457) (lf 15301640227)) (node (lf 123708011454621) (lf 1597507) (lf 2056371) (lf 17046683715)) (node (lf 1532077) (lf 5436465223) (lf 3326211) (lf 1532077))) (node (node (lf 110512261243017) (lf 103366241173668) (lf 139103053652125) (lf 100065759117336)) (node (lf 87971199090824) (lf 69823350956091) (lf 1941613) (lf 15771959336)) (node (lf 55528894341157) (lf 15369543813) (lf 16980598971) (lf 15301697636)) (node (lf 12684992677) (lf 1712209) (lf 3162411) (lf 12684992677)))) (node (node (node (lf 2483200005) (lf 8781505959783715618958) (lf 1728595) (lf 3195211)) (node (lf 97316510998665) (lf 12685107379) (lf 15101321425) (lf 123155772080156)) (node (lf 8117288054694580748428) (lf 140200686117039) (lf 16040911055) (lf 126456051843126)) (node (lf 100617059377319) (lf 13490512009) (lf 8523825262) (lf 100617059377319))) (node (node (lf 13355786375) (lf 11879686313) (lf 6241869907) (lf 3211631)) (node (lf 10182728842672787832836) (lf 68723839311901) (lf 1892455) (lf 126454441230366)) (node (lf 106113677910173) (lf 106115691421873) (lf 140753461969072) (lf 13423370312)) (node (lf 792726454291169416) (lf 6241787981) (lf 141304358772929) (lf 792726454291169416))) (node (node (lf 92918464454791) (lf 12148170899) (lf 15101305051) (lf 13087408144)) (node (lf 3691241497) (lf 139101174472877) (lf 827465) (lf 16912449571)) (node (lf 8264866511433774596240) (lf 1614019) (lf 1126035161941164210) (lf 126457259802696)) (node (lf 1925307) (lf 7449731087) (lf 3178773) (lf 1925307))) (node (node (lf 95118293082253) (lf 103366241058964) (lf 140202833862863) (lf 123155503644696)) (node (lf 102814874558611) (lf 35738356146207) (lf 13429720636300764741676) (lf 105565196386356)) (node (lf 95119098552453) (lf 6912811079) (lf 2072701) (lf 15435915366)) (node (lf 15906349229) (lf 53331750395921) (lf 3309867) (lf 15906349229)))) (node (node (node (lf 10000343173) (lf 35737416605737) (lf 1728661) (lf 3342667)) (node (lf 7674638256168252850312) (lf 16845889723) (lf 106993846205060452603936802) (lf 138548935098396)) (node (lf 8117414157133615890572) (lf 140200551866527) (lf 16040714415) (lf 139650191573046)) (node (lf 127005875314855) (lf 745551) (lf 141304358887615) (lf 127005875314855))) (node (node (lf 891803995215036551) (lf 106114751733905) (lf 14832853147) (lf 3342703)) (node (lf 10537312403) (lf 95509714830349899919622172) (lf 135805189808295) (lf 11274616867)) (node (lf 123705863954585) (lf 141300197728433) (lf 679987) (lf 15302418532)) (node (lf 96768366002312) (lf 14832771277) (lf 17248821441) (lf 96768366002312))) (node (node (lf 84122371432581) (lf 1482805) (lf 15101305037) (lf 126453501706256)) (node (lf 450585) (lf 139100905971869) (lf 893035) (lf 105564391079976)) (node (lf 319523) (lf 1613893) (lf 2056315) (lf 139651399532616)) (node (lf 4094042157) (lf 16040730831) (lf 3326229) (lf 4094042157))) (node (node (lf 112711552966797) (lf 104465887019174) (lf 140202699514015) (lf 15771828248)) (node (lf 981886983952629915) (lf 69823216705567) (lf 16980484301) (lf 123157382692916)) (node (lf 125905424130181) (lf 127007486189767) (lf 68727664771132) (lf 16912449643)) (node (lf 4228259887) (lf 15101206735) (lf 3244349) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10aa3c4c3770855 0x1524143478b86f2 0x94c141427f84fe 0x1e362b0859a850f) (w 0x7c408a478f8606 0xc5c0ec479183de 0x14ec2cd430d861a 0x1e561e380808f27)) (q (w 0x9f23cbc2d104e1 0x5cc0e583010322 0x170c2e485e30be6 0x1e6600285c10b8e) (w 0x1e6e2a485530985 0x45c08f82990205 0x11e423a83b48f3b 0x1e862b5858a8f3f))) (q (q (w 0x98a3d1c5610afd 0x96408047a58162 0x13e4380410184b6 0xc540ec47a78e12) (w 0x10c437e430b8616 0x15ac2d8858e862b 0x1eae27c87a08f53 0x1eb639887330e52)) (q (w 0x1bcc37887ab0dd1 0x1ebe32286168f57 0x1ec60a9813d0d65 0x163a3d9c42f0dcd) (w 0xc9c0ec47b58ad6 0x1ee621887528f6f 0x14542d147bb885e 0x1af42ae856b0626)))) (q (q (q (w 0x1ef635486b70d76 0x1efe2ad83250505 0x1f061b284f90959 0x1c323e1c4310e49) (w 0x165a3e2c7330f7e 0x16323e3c42b0a76 0x1dc40ec47c98ad6 0x1c423e5c17502fa)) (q (w 0xbd42cd47cd8862 0x1f4626687608f9f 0x39a3e9c1490d09 0x4cc09440e78bc2) (w 0x1f56065868a8bc3 0x7623ebc54904e1 0x9041a647d9846a 0x1f7612582648fb7))) (q (q (w 0x14f41268597060d 0x1f8606586da8fbf 0x164a3f1c0cb0df9 0x32c38547e589f2) (w 0x17dc315861c8fcf 0x7623f4c1cb0742 0xb5c3f5c4e90a3a 0x95c13847ed858e)) (q (w 0x3a3f8c0c10fdf 0xf5c3e347f38182 0x9041a243d587aa 0x1f1e174828287af) (w 0x1fd609e83190695 0x17e60e585d10bf1 0x10aa3fbc55b0505 0x67413f47f98f26))))) (q (q (q (q (w 0x163a3fec3110ff7 0x15bc0ec47ff85be 0x1f5606287d49003 0x762401c1330d49) (w 0x13fc2c9480583d2 0x96c007446f88de 0x202616f8270900f 0x762405c19704fd)) (q (w 0x9040e0431d863a 0x4cc359480d82fa 0x159c2cd414b8296 0x204627c8530901f) (w 0x6fa2fbc5f70395 0x201c14248138342 0x201e0cf855d0706 0x14e240ac2410695))) (q (q (w 0x3a40bc501046e 0x94c40446af8d5e 0x206612081be9013 0x15fa3f9c0d10fe5) (w 0xbd413e481b889e 0x8341038342903b 0x20862208480903f 0x208e098812907c2)) (q (w 0x98a412c3650961 0x1ebc31b48278a7e 0xbe43d7c5130742 0x20ae17d83329053) (w 0x191a416c56b0b41 0x19042e3404f809e 0x762417c0050be6 0x123a418c2cb05ba)))) (q (q (q (w 0x92c1304833888e 0x20de1298272906b 0x9f2282c505095d 0xb840ec48398496) (w 0x17442e742cd859a 0x174612b80a48b9f 0x9c418d81ef03b1 0x20ee129828704e6)) (q (w 0x1fba41ec2590aad 0x9640ec40bd817a 0x20fe17a88388fdf 0xed2420c309068d) (w 0x14dc29883db0a06 0x7b4297484386b2 0x14bc28588458a6e 0x21262b981d8908f))) (q (q (w 0x1a9a425c3db0a6d 0xb54185484d81b2 0x213e09b834d0696 0x17242e3c5c70009) (w 0x83410383448b93 0x14dc1e0850a90a3 0x3cc096450b8a62 0x21562fc863e90a7)) (q (w 0x215e0d287ef0505 0x76242cc25304dd 0xba42cc485b8336 0x20be41781ca90bb) (w 0x155a42fc4ef0af5 0x17cc0e5486184ba 0x218e30c83a08be7 0x762432c2c303b1)))))) (q (q (q (q (q (w 0x110a16dc2db0592 0x219e2b8847d01ea 0x12ba434c1ef04e1 0x14f42cd486b8a0e) (w 0x170c2e0800490db 0x13b627688488b83 0xed22e1c47d0b55 0x15ac2d1484981ea)) (q (w 0x21c606c86bc90df 0x2152439c0d90d51 0x166c102851305de 0x12407548558b2e) (w 0x21de06f870c90eb 0x12c243cc0df0db9 0x2cc075487b86de 0x21fe06f871c90fb))) (q (q (w 0x272440c0f10231 0x14f42bf488380ee 0x1ac2443c263110b 0x924141488981b2) (w 0x223611e809c9117 0x155a447c0a7084d 0x171a448c41d04b6 0x186432080d501ba)) (q (w 0x3c405245c78742 0x107412d80bf0c33 0x225618f85aa9127 0x225e386819f0dbd) (w 0x46244cc069013d 0xa64172489b81ea 0x22562b98894913b 0xcd244fc20f011d)))) (q (q (q (w 0x14ec21548a1844a 0x219616788649147 0x196a44cc2431131 0xf9442448a58096) (w 0xd643cf8131025a 0x212615b83348f3f 0x14c2453c2fb0b35 0x9ba1e0c5370782)) (q (w 0x7b42c6854f03d2 0x22ae043809e9153 0x9da456c077023d 0x1962457c34d03d2) (w 0x762028c0510096 0x9ba458c2c505aa 0x22ce0e782550316 0x22d628785110fd1))) (q (q (w 0x130a3f9c3590fe5 0x8c41a548b78942 0xd3418788b09173 0x22c442048bb8696) (w 0x22ec11d823103b2 0xd3411d830a9083 0x8e418548bb868e 0x85a45ec347069a)) (q (w 0x153c13848bf810e 0xc3c11d81d89183 0x230e1a3834d0612 0x14c2462c1a50501) (w 0xc240ec48c78b7e 0xa8607982a09193 0xa02465c4610b25 0x1302466c55b0626))))) (q (q (q (q (w 0x3cc08c48cf8a1a 0x234e269875691a3 0x13e42c648d589b6 0x2016104880491af) (w 0x201246cc037098d 0xd34138827704aa 0x23762a9826e91b7 0x168a46fc55304e5)) (q (w 0x103c29b420b8416 0x173e2e7800491c3 0x2192471c23110c9 0x23961a6834b061e) (w 0xca2473c085013d 0xc8c18e4329852a 0x23a60c28272863b 0xc8c2d182110501))) (q (q (w 0xa12475c55b0ad6 0x23b61298287041a 0xa1a477c55d1189 0x23b419448f18aba) (w 0x21a41394329850e 0x9fc107813090d3 0xc7414348f38642 0x23de012811e91eb)) (q (w 0x9c4476883b0651 0x156c47a432984a6 0xc4c2ad82869077 0x94c475883091eb) (w 0x23e627685a291d7 0x23ee0a2830b0695 0x23f627d83630959 0x23fe16b82c703b1)))) (q (q (q (w 0x1302467c373119d 0x15842cc49018942 0x229e2b088a69207 0x241638e82b70d19) (w 0x16a42d2851d09d9 0x145444a87b7120f 0x38c38e47b78ab2 0x238c46149098d76)) (q (w 0x8ec1a648e391ca 0x152c25948e5859e 0x1692486c58b1217 0x243e27681d9063e) (w 0x236c2a784e70b19 0x236e169834704e2 0x169e2d385430b51 0x16a635b80e30e2d))) (q (q (w 0x244601281f10315 0x227a3cac0270f29 0x13a429240398072 0xe261ac83888a4b) (w 0xe12251c35d0945 0xd5c1b8438586b2 0xe1e1ac838686e3 0x13d23cbc0c30f2d)) (q (w 0x137c27b44f589be 0x6560af819489ef 0x144a1bec35106f9 0x138c24f451389c2) (w 0x5ce0ae8172893f 0x22a2271c05d1025 0x157442b481385ba 0x7460e8884290af))))))) (q (q (q (q (q (q (w 0x22f23cfc1390f3d 0xd6440348438282 0x227e227848e900f 0x1f7a454c4e11169) (w 0x5743cc47df8496 0x17362e680048f33 0x122e2c5c50009 0x17bc0e540058b96)) (q (w 0x17be2f881ca8b97 0xe820e5c5f50395 0x185c1d045f18c2a 0x185630d83a08beb) (w 0xe8230bc61d0741 0x18b424f43a18c3e 0x180e3218602893f 0x17c22e5c6430b95))) (q (q (w 0x19142f245f18c86 0x171632285c48bcb 0x17d22f7c6450bdd 0x19042ec45f58c8a) (w 0x179e32085e68bb3 0x183a2f6c6410bd9 0x190424f460f8c82 0x1631d8004893f)) (q (w 0x18520e5c63b0395 0x18ac2ee46158c76 0x184631586108bbb 0x173230dc62b0c45) (w 0x18ac30b45cd8c56 0x182e306860a8c2f 0x3a2efc60d0bbd 0xd6c00743ab8756)))) (q (q (q (w 0xd5e1ab800e86b7 0x3a306c6c9001d 0xd3c007461d8e92 0xd661ac800e869f) (w 0x3a1aec35d001d 0xec400743a5874a 0x187e371800e8763 0x3a311c73f001d)) (q (w 0x1c8c007462b8e6e 0x18ee3a6800e8c5b 0x3a320c751001d 0x1d0c00746438e1e) (w 0x19ce339800e8c8b 0x3a364c73b001d 0x195c00746e38df6 0x3e349800e8caf))) (q (q (w 0xed2006c00d0769 0x2c1da40098012 0xed60b1849e8017 0x1d5224fc85704fd) (w 0x20ba349c4db09b2 0x5a437dc24f049a 0x62a387c26904c6 0x1c8e13988690042)) (q (w 0x67c39bc55d098d 0x15bc11b82e28e77 0x13e42c9858b0a72 0x95427e82e68e7f) (w 0x237c13b8273095e 0x1024297474382fa 0x7dc2c7474989f6 0x21a417382708e9b))))) (q (q (q (q (w 0x9ca3a8c54f0ae6 0x1fda417c17d04ae 0xbec1984857863a 0x14c245ec2af116b) (w 0x5ec13949138a2a 0x1d7c26b8774922b 0x1ad426b86b0922f 0x1c5426b87109233)) (q (w 0x1bf426b87009237 0x1dcc26b875c923b 0x248628a879a923f 0x130c27e819b09d9) (w 0x156428a89130b46 0x67c26149238942 0xd2a493c515124b 0x8e44644929862e))) (q (q (w 0x23261a68347045e 0x163a495c30f0695 0xa4137492d88da 0x22ce4598255125f) (w 0xd1c409820903b2 0x47a498c8db069a 0x7b440049339222 0x16920f6c5930b1e)) (q (w 0xb4c49848018ad6 0xa40f9818a9263 0x163c2a7826f04e2 0x22cc13849358b26) (w 0x8bc0ec48b384aa 0x34c2e4422f8472 0x8e6174834281a7 0xa8249bc0af01d5)))) (q (q (q (w 0x50432e493984aa 0xc64354493b8d6a 0xc4c35e493d8e3e 0x163a49ec93d0622) (w 0x72c300493f8ade 0x142ed42c18582 0x176e224848e800b 0x1732300c1e90315)) (q (w 0x3431640a98152 0x9f24a0c0090016 0x2c32049438a7a 0x2824a2c7850012) (w 0x239a031c07300c6 0xc641a448e780b2 0x25261888342928f 0x34a17fc2ff0b35))) (q (q (w 0x15f43bf40d381b6 0xdc206dc4df09ca 0x47c21383c7004e 0x13942bd494b819e) (w 0x253e2b2857e929b 0x25460ff82010b31 0x8060ff82010b39 0x25424a9c5b10f91)) (q (w 0x7f60ff81fd1286 0x18824a1c5b5128d 0x9c2310c3fb0be2 0xc8445f494784a6) (w 0x25561928800917f 0x160a4a6c4df1299 0xa9c4a7495783be 0x1600280b892b3)))))) (q (q (q (q (q (w 0x251a05cc1371285 0x145429b494385a6 0x25761f8886292b7 0x1c324afc2d310b1) (w 0xc2a4b0c71d0b76 0x13842cb49638a02 0x15a42cd496589ca 0x16ec399496785de)) (q (w 0x16d43c349698b5a 0x169a4b5c9690e62 0xa8c198496d8a2a 0x12441e8859692df) (w 0x25ce177833092e3 0xcc24bac02b06ad 0x188a4bbc2a705da 0x2c31149798182))) (q (q (w 0x255a4bdc009001a 0x14542d5495783c2 0x25fe068863a92fb 0x166a499c93304ed) (w 0x1cbc4a0498185d2 0x260e23686849283 0x1f224c2c51b1059 0x2724c3c2dd0a02)) (q (w 0x21724c4c0890806 0x16b43da485d8a1a 0x241c11d83489317 0x26362da8319026e) (w 0x18ce30b863309ed 0x14e24c7c63f0a25 0x130a4b1c34912c6 0xa9c4b949918a2a)))) (q (q (q (w 0x86c10f85f692e7 0x265617c83329327 0x265e28c81a50985 0xd124ccc5ad130d) (w 0x181c183499b8622 0x26762a585aa8c0f 0x23e24cfc9670fd1 0x16d411d8231061a)) (q (w 0x2686067894691f3 0x18f428949a385a2 0x10440a08962934b 0xf024b1c5bb048a) (w 0x16d428a88f90a2a 0x26a62b7858c934f 0x13224d5c3d10c41 0x14042c649ad8a32))) (q (q (w 0x25d24d7c1d91062 0x241b849b18016 0x16842a584c09367 0x1e140068944936b) (w 0x26de222848e928b 0x124a4dcc3e30b55 0x8c40ec43f787ee 0x261c18649bb8476)) (q (w 0x26f64dd8344930f 0x30406780d1001d 0x130410881a8937f 0x13ac25149c1898e) (w 0x24be49782708947 0x211a4e1c5610b2d 0x1e408f48478a36 0x13fc23487a0938b))))) (q (q (q (q (w 0x8cc043809c938f 0x147419385a29393 0x231619088c49397 0x273606782db04e1) (w 0x273e488855504e9 0x1b924dec8b31379 0x17b40ca49d189ae 0x274e02081ba8bdb)) (q (w 0x64e178819304f9 0x1ba2069c0d30be5 0x133437549d193a2 0x275e28a853293ab) (w 0xa024ecc2230669 0x135c34c49db832e 0x135c39249dd8d2a 0xac42be49df8e52))) (q (q (w 0x278e1f0838493c3 0x12424f2c62f09ed 0x7404149e787f2 0xe2200ec09d013e) (w 0xb3c457408387c2 0x21ba457c5b7061a 0x16e42c549e98ab6 0x27b627c858a93d7)) (q (w 0xb1c47f89bb1255 0x13f418649ef9186 0x156428a88f893e3 0x27ce27784b491f3) (w 0x14e246cc03511b1 0x14ac4a949f589f6 0x21bc28e88ff068a 0x27de01e827e8a57)))) (q (q (q (w 0x27e622782bd0f45 0x27ba4fdc5b110dd 0x21c09449ef8b76 0x2394186834693fb) (w 0x1b9426886ea93ff 0x280e46f84b09403 0x282502c8690315 0x106c2134a0780ee)) (q (w 0x282e3cd82809413 0x283627e8183095d 0x12b2507c4a1095d 0x261c2954a118942) (w 0xb6423687a88a57 0xf561ea83d89427 0xf6615a89570669 0x255e0af816104f9))) (q (q (w 0x9dc138825712e9 0x14742d34975884e 0x285e10a8130942b 0x28661a983510855) (w 0x16e450dc4130935 0x25f62ac897c943b 0x148450fc37f0981 0x16b42c74a218ab2)) (q (w 0x156428a85a09447 0x289615883308b43 0x146c513c4770b4d 0x28ae0f981869453) (w 0x169a516c17d04ed 0x1642517c51b08fe 0x12844124a3188da 0x28d61b284b49467)))))))) (q (q (q (q (q (q (q (w 0x28de09d806901dd 0xcca117c22f0691 0x15843e74a39844a 0xbce17983329477) (w 0x12b251ec4f9095d 0x92c1314a3f86ca 0x290e18583429483 0x14e2522c4630935)) (q (w 0x15bc4dd4a478482 0x6e4106834a9493 0x26a627c89a89497 0x29361ee83df0b4d) (w 0x282527c2b104c1 0x14da528c40d00f2 0xf7c2984a5387fa 0x295e12587a494ab))) (q (q (w 0x28422ecc5d90bfd 0x147c29845ff86ca 0x296e526853494b3 0x12b252ec25b0509) (w 0x28ae2a884b11456 0x162a52fc5b90fc9 0x29862b584f90b5a 0x1e82531c31304fd)) (q (w 0xa12532c4610b5e 0x32c1394a67833e 0x29ae065894294d3 0x29b60be80bb04e5) (w 0x61a4c2c4771309 0x13f42574a6f83e2 0x156c192828894e3 0x29d625087c094e7)))) (q (q (q (w 0x211a53bc17d106d 0x211e2d983a307fe 0xb6c49cc31f1271 0x8f411981d909da) (w 0x5f412a826e94f3 0x1f6611487d894f7 0xb3428c822d0a61 0x8b40df4a7d8b26)) (q (w 0x15741404a7f8336 0x2a0e2ac84c09503 0x132241ec55d1079 0x1fa2542c5150ab2) (w 0x61a543c2fd0602 0x12b40f78a898056 0x70410381bc9517 0x1cea546c83104da))) (q (q (w 0x343394a8f8942 0x2a4633f80090016 0x2a4e20e80c10ba1 0x7624f4c31d13d1) (w 0x163c2c581f7052a 0x1bee37d8262952b 0x15fa54bc2bd1035 0x3942e64a998576)) (q (w 0x78c2c14a9b8bee 0xdf254ec2bb04c2 0x5845274a9f879e 0x6c435f4aa182ba) (w 0x2a9621886ca9547 0x133435f8a770d9d 0x7ac0db4aa789a6 0x2aae18789da9553))))) (q (q (q (q (w 0x2a9a48ac0d11229 0x2a9e2ae86d10196 0xca2556c25314d1 0x5d441d81d90612) (w 0xa1c47686d5155a 0x31c306483b954e 0xa140ce883b0176 0x183241dc253154e)) (q (w 0xa140ce80c1122a 0x13343674aa784a6 0x15743688aaf82fa 0xc3c4054ab1954e) (w 0x2ac413788651567 0x702558c2530daa 0xcd407582190082 0x1b1441d8669014e))) (q (q (w 0x94c13782a31562 0x2ad610481b89563 0x15743688aaf1561 0x135c3654aa7954e) (w 0x1e8c22786cd085a 0x20c416d86d70d0e 0x9fa557c2a30daa 0x2ade0cb8ab18642)) (q (w 0x1b3c1298271155e 0x1b62553caa714ee 0x2a9e1298aa70f7e 0x2a9c557c0d90d45) (w 0x245241dc83b0cd2 0x103c299491584a6 0x22de0d288b6954f 0x2ae641d84d30d7d)))) (q (q (q (w 0x13643678519116d 0x1afc55c86d10aba 0x183c31c4ab99076 0x1f063e086d69577) (w 0x2af6256844510bd 0x145455fc9c30db1 0x15d40064ac18a1a 0x60c27d860d03b2)) (q (w 0xd9441284ad030a 0x130c0d38ab90daa 0x1b3c25084c106fe 0x136c365855d09b2) (w 0x20ec35f84d30da2 0x2ae620b842a8aeb 0x13041b985750aae 0x1b44250855d1582))) (q (q (w 0x1afc26c86cf09a6 0x12843e082531076 0x134c36884d90d9e 0x20ec35f84db0d96) (w 0x1f0602580ea8aeb 0x5f441dc4f9141d 0x134436786d11583 0x1bc5464ac389ae)) (q (w 0x12bc36588df11ba 0x5f436a84f91586 0x2c006860c951b 0x136c35f4ac38012) (w 0x2b1e1748956958b 0x21ba564c13d068d 0x1b3a565c5150ab2 0x134c35f84cd151a)))))) (q (q (q (q (q (w 0x15d436180df0cd2 0x235c12089bc951b 0x26f636a82d3068a 0x2a343688ac71595) (w 0x2a362ba86c30db2 0x2b360b0815f1039 0x1b544de8a490689 0x2b343628ac705a6)) (q (w 0x26f654685750d86 0x6e2524c2a30b21 0x37c3344a8d82ea 0x15d456686c2958f) (w 0x16ec4de4acd8db2 0x1b142d68acc959f 0x124a4dec9bd159e 0x193434383f9089e))) (q (q (w 0x2b360778a370266 0x1a1c20e80f10ba1 0x19402d844f0c1a 0x19341fc8acd0926) (w 0x19364de86d7146e 0x2b124dec4f70af9 0x37c33480cb0c9a 0x15d436180e30d46)) (q (w 0x37c21886688c9b 0x193436585750d86 0x28de21786cc8c9b 0x15d43618ac70c9a) (w 0x193626b86ce8aeb 0x26b2562c3f90925 0x4f452149ad8336 0x2b1e1618a7a9487)))) (q (q (q (w 0x2394432830d1171 0xaf434349ff93fe 0x58405380c504ce 0x99e2ba86c102ba) (w 0xe12566c3131029 0x3ba567c4c307c6 0x96c3064ad180b6 0x2b44077828500ca)) (q (w 0xe2c1c3855d033e 0x2a3c326438795a2 0xe1e1c384d10da2 0xd0c10c82411545) (w 0x3bc020895705d2 0x1b140a4815d02be 0x136c1c386be8c1b 0x183436186c50292))) (q (q (w 0x98415182bd0d0e 0x5741338aa51542 0x99e0b085750d82 0xe1e2ba8aa10d81) (w 0x1b54235845b1585 0x67c1cc88188c1b 0x133426c86d10d7e 0x193621383650d9e)) (q (w 0x67c1bf85170991 0x133426c86d10d7e 0x16d42868abe9543 0x1afc12085390a66) (w 0x12b425086d109a6 0x13bc55086cf06ca 0x111430683fd0af6 0x58c2a084170c9a))))) (q (q (q (q (w 0x1a1c05383870d8a 0x5740b082650162 0x19a436585750d82 0xd94213460d84ce) (w 0x145c46c83849543 0x2a3c12084c3037e 0x1b3c35f84a1033e 0x134426b84db0da2)) (q (w 0xe1c362860d0716 0x19341b28abc8c1b 0x134436584cd0d9e 0x18342a2855d0da2) (w 0x105c0ae8265014e 0x58c2ba86c10a82 0x18361c386c502c2 0x193649189f11225))) (q (q (w 0x19a430680df0d85 0x15e4247426784ce 0x58421686cd04c2 0x15e62ba86c102ba) (w 0x1932306c51b14a5 0x1b3c36288f90b6a 0x135c1c386d10d7e 0x1b2c36a84d109b6)) (q (w 0x99c2b086d90af2 0xe1e12c828084cf 0x1b040ae816104c9 0x11b434345798aea) (w 0x1b0415182af0b1e 0x15ac130864d8aea 0x1b5c0ae883f0db2 0x57c2ba86c104ce)))) (q (q (q (w 0x147447f46bf82c2 0x9841518ac891b3 0xba42ba86c102ba 0x1a8c35f86c512ae) (w 0x1b5a35fc16101c6 0x22aa491c2670b76 0x255e034822b8456 0x1b1441f85ad0db1)) (q (w 0x1b5c0af86bf1246 0x19a42ba86c104ce 0x123c084868682bf 0xa8c36a88c30292) (w 0x13bc25486ce8d7f 0x109c2c987e506be 0x1934343854d08da 0x57435f86c5055e))) (q (q (w 0xa8c2ba86c102c6 0xd7e05382670dae 0x415f85d9016d 0x70e0e481c30006) (w 0x984132835f0cd1 0x15d4360815d02c2 0x19a451b815f0d86 0x726217866882bf)) (q (w 0x99c0e18109091d 0x10642b385408387 0x115215fc16302c2 0x1244247835f876e) (w 0x18a42d686d9057e 0x70c15780b70bbe 0x724366857904c2 0xc000816102be))))))) (q (q (q (q (q (q (w 0x1b0413386d702ba 0x157448040018aea 0xdc426886d10f3e 0x10b401383c70d96) (w 0x165c21382e90a1a 0x1b5429d84170f26 0x1b0c13386d708da 0x16e4326400381be)) (q (w 0x58c00185410abe 0x1b5c2368139023e 0x98415180a704ce 0x2c4343816102ba) (w 0x1a8c2ba86c10af2 0x1b34001c00101b2 0x8bc3ca4027891e 0x15340fc8311084e))) (q (q (w 0x163c2c980f30d86 0xb6408f811901be 0x15e405380b10d0e 0x42ba86c10daa) (w 0x99c36b84610b7a 0x57e0008aaf028a 0x1b140af848f0d99 0xf3c4514027804e)) (q (w 0x17c40e1c97102c7 0x12441af83b70c4a 0x1b1c2bc80b1057e 0x15d436082670da6) (w 0x22da013c0270002 0xc36241c98aba 0xe01386cd02be 0x1242013c2590541)))) (q (q (q (w 0x11b4511415f87de 0x98405882a30d0e 0xc36c856b04ca 0x1b5c0ae81610002) (w 0x62ba86c104ce 0xe27f84090a71 0x2b2a0aec3550769 0x156449341618b5a)) (q (w 0x99e2ae88c4845f 0x211a15fc56b0ea1 0x25ac3d64355875e 0xf1e2ac89a6876b) (w 0x261a1e7c5b513fd 0x8a452544a98b6a 0x14ae2da852a8aeb 0x121624283ad090d))) (q (q (w 0x121e26285450991 0xf1a262c25714d9 0x13643b643c78752 0x5ac3ee44c989a6) (w 0x17660ba895e8af3 0x2a600080af0151 0x1ffa057c00d1361 0x11b406782df1182)) (q (w 0x193646a8a008bbf 0x13e028804f0ce9 0x286a028c17104c9 0x8f429c46698b66) (w 0xf142c946878a02 0x1afe2ad89548d47 0x84391805b06b5 0x1dc44bd46c18aaa))))) (q (q (q (q (w 0x15ac2ad85568d87 0x140416e85928d8b 0x16c0ce81bc8d8f 0x1b3626c86f28d97) (w 0x16c367c199037d 0x5d432081d90da3 0x95412b878502f6 0x1b4c06582768da7)) (q (w 0x1fcc1c984268da7 0x32c5028a688dab 0xcf619e81c08daf 0x32c0bd827700ca) (w 0x205419f81c08db3 0xcdc0e0433f82f6 0x1b640bd8277067e 0x109a19bc0cb00ca))) (q (q (w 0xec41ab833f88e2 0xdc421346d9874a 0x1d4622785828e47 0x1b6402d833d01dd) (w 0x5f41398555067b 0xb4c19b80cb098a 0x95c19e479585a2 0xcdc06582730aaa)) (q (w 0x1d6a19ec2d105a6 0x1e7e218877109ae 0xd6a3d6c4d10ef5 0x1b4436c47f38da2) (w 0x219416882d30fe6 0xb0c19b879f0fb2 0x1c8a368c0cb0f2a 0x2a4c07f83a7087e)))) (q (q (q (w 0x4f436880ff883a 0x10c419b80cb01de 0x1b463ca82d10586 0x1b0606586c10db1) (w 0x285a19fc371067d 0x1b662da85330902 0xe8c1a583c9077e 0xf141de86d88e47)) (q (w 0xcfc1d18723084e 0x3fc07d830b0696 0x16c360841d1526 0x21943ec86d101da) (w 0xb443ca833d0f3e 0x32c16782d30586 0x1e7a07dc431066e 0x3fe06580fb145a))) (q (q (w 0x247c48d878f1231 0x9c451684310da6 0x16d42dd80cb128e 0x90407f8a430482) (w 0x3ec065827702ea 0x214407681be866f 0x3fc0ec83370fb6 0x9dc12a81750482)) (q (w 0x3ee06580fb04e2 0x126a07fc4d70ec1 0x9fa19bc40908ca 0x159c2cb433d8622) (w 0xef62d786be867f 0x123a232c551084d 0x21521dbc491076e 0x445446c18002)))))) (q (q (q (q (q (w 0x1b4e000870e8da3 0x17122e0c0010b81 0x42e745c58002 0x172600085c88b9f) (w 0x17da2e6c0010b99 0x42fc45f78002 0x17ce00085f28bf3 0x17ba2e5c0010b95)) (q (w 0x40e545ef8002 0x1b66000899e8397 0x264a387c0010fd1 0x416047238002) (w 0x1600080048583 0x171a069c00101a5 0x454345c78002 0x1bee00086fa8f2b))) (q (q (w 0x14e2000c0011535 0x1c3a3cfc21907de 0x133438b47db87e2 0x185431347e98e2a) (w 0x1c3a313c35f0c2b 0xedc3f9c6210446 0x1e6c14247ff8922 0x7cc0f48532902b)) (q (w 0x14c2e085d2908f 0x5cc2e685e88ba7 0x2400586c890a3 0xe8242ac767001a) (w 0x116454848a38b9e 0x22de07186669153 0xc4c18c88c18cde 0x474092811e918b)))) (q (q (q (w 0xf0e1e186a29203 0x6e2351c8d913f5 0x162a46cc1bf0042 0x216c24349238a9e) (w 0x17c43128452924f 0x98c00b885092ab 0x98c385485184c2 0x25ee2bf853d0ac2)) (q (w 0x39a4c3c3750855 0x65c3f740e78b8a 0x16aa3f7c27f10ae 0x15745334993863a) (w 0x269e0688426933f 0x1bba4d8c19f0995 0x27fe26c89f18482 0x139c274840f0a5d))) (q (q (w 0x27c626d89f09403 0x281627584e7147d 0x249250bc0370709 0xf426049258aba) (w 0x13ac2748a1b8986 0x218c307837c9447 0x1dc4502875a945b 0x13045118384946f)) (q (w 0x294e2ac85a29497 0x1b0a533c5610af5 0x27c43ad8a0513fe 0xece1d483af0766) (w 0x67c4f8c0df0e35 0x27fe27484eb0986 0x29b62578a890959 0x1d6a4fdc55913f5))))) (q (q (q (q (w 0x13643b84a8789b6 0x1bbc502ca87140a 0x1b5e12986d6950f 0x7543b887cb095d) (w 0x75627584e703ae 0x75e27584e91249 0x1fe23e5c86d04f9 0x24962ac878505ea)) (q (w 0xf40eb84c30e36 0xecc39784eb09d2 0x1f2a54dc373150e 0x2a6c1c24aa385ea) (w 0x15744d84a9b875e 0x121a4d8c4eb09d2 0x2a8c3c24aa589d2 0x1c6c552818f1506))) (q (q (w 0x1cbc27584e91362 0x19fa4d8ca870766 0x2a6c25f89ff0862 0x130a25fca871362) (w 0x75c38d84bf124a 0x13a454389b106e6 0xece1d9872f09d6 0x10aa25fc2530501)) (q (w 0x134451b49258832 0x8c08c49b1899a 0x152413740238236 0xecc4d8877893ff) (w 0x28062d98a008767 0x1b4251bc5610af9 0x59413446d1888e 0x2a6e174827e950f)))) (q (q (q (w 0x34a551c16b04c1 0xa40c34aa58166 0x7560ea86ee955f 0x13a41d9815f0a65) (w 0x136c3774abd89ce 0x2b0e1268260957f 0x27c2565c50f0b2d 0x27c6268877903ae)) (q (w 0x2afa568c5cb0c5d 0x1d9a33fc67f13e2 0x19fc3ad8abd154e 0x19fe1d984e709d2) (w 0x27c606a80dd0b9d 0x2af62b282ab0af9 0x17da55fc2e90661 0xd2a569c2f905de))) (q (q (w 0x104c29a4ad58622 0x136c26b81d495af 0x2a9e553875a83ab 0xecc27384e909b6) (w 0x13445534ad98ece 0x1d9c1d984e709d2 0x21440ee8260954f 0x16e43c6878095b7)) (q (w 0x139c27482f50a62 0x75c38d87670766 0x2b643778aa70ef2 0x139c27488c68f03) (w 0x1cba463c7670766 0xe123c0c8c70f02 0x288c3b383af1402 0x1e043c285591506))))))))) (q (q (q (q (q (q (q (q (w 0x13a4553877909d6 0xab40b682608ecf 0x6542f585ef0b8a 0x167421582030976) (w 0xbd407080e50f26 0x1d1c26e824b107e 0xf44387416d92ce 0xfde22683f689bb)) (q (w 0x2da3a3c0e50b91 0x292a3c0c5c10bae 0x13ac1d784e90ab2 0x2806218867e918f) (w 0x1c1c463816d0f09 0x1c6c500875b03aa 0x1de450286ef03ae 0x29c077416d9362))) (q (q (w 0x5940a880690fba 0x1dc429984af082a 0x1c1c500875b09ae 0x13a40b6872f01f6) (w 0x13ac27383af0752 0x1d9c245867f0766 0x281437781d70e36 0xef20b6c9b10ef2)) (q (w 0x3942e741d588f6 0xea61e989c283af 0x11ec33443af8856 0xc942d985a68767) (w 0x139e1928160877b 0x1cca274c4f30af9 0x1c9c38686ab03aa 0x13ae2b2857c83ab)))) (q (q (q (w 0x19fe35387bf0e15 0xa142ae855b0ef9 0x263416a89068ddf 0xab40b782688e0f) (w 0x13a615a84e88e37 0xa0a397c0c31011 0x69c263475b8626 0x157c4c082828ecf)) (q (w 0xc3c0ec47718a86 0x1de60b682830612 0x1e160b382ad04d1 0xe8217fc56905fd) (w 0x27bc38a48098ace 0x59c3cc48c782da 0x9141a447998496 0x1e660b58798920f))) (q (q (w 0x166a4c6c085007d 0x2a0a146c569051a 0x1d6a4d8c5150942 0xb64386475b8ab6) (w 0x5b418e4a018d1a 0x281627c84b4863b 0x17ca511c2ab1585 0x12ca525c2ed05ee)) (q (w 0x14f42bd44b38b12 0x1c045308708954f 0x2a1c4864ac38e16 0x2a1e27c87e50546) (w 0x1c9a09fc13f0d09 0x29ba56cc5b90b76 0x29241314025804a 0x59c15c82689493))))) (q (q (q (q (w 0x2b7628a8a5294df 0x26462ac84a11321 0x2b7e2ad83130b49 0x12b2570c5b90dfd) (w 0x16e43894ae38a96 0x1c2c4c8870295cb 0x22bc1a34ae78e02 0x61a457c16d02a6)) (q (w 0x4241984ae98a0e 0x1c0c3d38a1095d7 0x5b41864aed8e02 0x7660b681d8861b) (w 0x127a185c16d0615 0x5b4427449f82da 0x142e0b6850a909f 0xb6a166c16d0599))) (q (q (w 0x5b443242db82da 0x22c60b688b090cb 0x1eda45dc16d1175 0x5b447147b782da) (w 0x20160b6880491c7 0x210a461c16d1185 0x5b447d484382da 0x23fe0b688fe91f7)) (q (w 0x243a418c16d1061 0x5b4194490f82da 0x23ae0b688ea8653 0x2242bc16d10ad) (w 0x5b4498400982da 0x23260b688c89263 0x2a0f6c16d03d9 0x5b4006400b82da)))) (q (q (q (w 0x258e0b68962801b 0x26ca4d7c16d135d 0x5b44e649b382da 0x14ae0b6852a939b) (w 0xf3a4ddc16d1375 0x5b425443cf82da 0x23e60b688f88953 0x21024f7c16d13dd)) (q (w 0x5b454a484182da 0x27a60b689e8952b 0x29f23ecc16d0fb1 0x5b453c4a7d82da) (w 0x290e0b68a4294f3 0x264a057c16d015d 0x5b4493499382da 0x216e0b6885a924f))) (q (q (w 0x1fba351c16d0d45 0x514333416d82da 0x1b8a3f7c7b10cee 0xbc42fb4aef8012) (w 0x2bce28a8a8295e3 0x2bd6004800d0c85 0x18ea50eca1d0ca5 0x2c3224af7801a)) (q (w 0x2b5257cc009001a 0x5f45014ad58482 0x2bee0cb88649407 0x2bbe006800b15dd) (w 0x12d2538c17914e1 0x219257ec17909fa 0x5b22bac17d0aea 0x12a41eb4aff864a)))))) (q (q (q (q (q (w 0x24006861e8953 0x2c0e3ec834a9603 0x12a616985b10951 0x1f623e9c13d0fa5) (w 0x2c161a683470612 0xb1c47f87d91255 0xc9c50a492b960a 0x762583c831160b)) (q (w 0x23ac4a34b09864e 0x9543f585aa91d7 0xac42c147eb8a9e 0x2c3629e82609617) (w 0x2bde004800b15ed 0x2c3e15282ad0bed 0x1a5a588cb0d0afd 0x192209fc14b027e))) (q (q (w 0x192a324c1330276 0x19263248685028e 0x1a22589c2ad0e1d 0x2c1c4c548039006) (w 0x90c0df4b078b5a 0x276e18e89da962b 0x2c5e116823703b1 0x3cc0ec4b198376)) (q (w 0x47c08c80771637 0x5143544b1d859a 0x2c860be8858963f 0xc6e190831b03b1) (w 0xc4c1a2823502d9 0x21bc1f3848282db 0x2c00743219002 0x2152591c009001a)))) (q (q (q (w 0x982592c47d08fe 0x267a593c2ad02de 0x8dc2984b2984b6 0x2c5804b2b8a2a) (w 0x2bd60058af49603 0x267a596c30903b1 0x23440ec4b2f84a6 0x154c39d48d1859a)) (q (w 0x67c5404b31933e 0x2cd62a982809667 0x6fa58fcb1f0e25 0x8d41854b37962e) (w 0x2062564cac9069a 0xc3c5964b39833a 0x23b62ae88ec965b 0x2cda59dc529090d))) (q (q (w 0x2cc44cf839704b2 0x78c1304b37833e 0x2cfe1ff849a967b 0x16fc4204b418b72) (w 0xcbe4a8832e9687 0x2b8e4f684f915c5 0x6e25a2c6810cf2 0x2cc25a3c8d9031a)) (q (w 0x26ec1a44807900e 0x2d2e06e85cc9693 0x94c43487790651 0x5d455489fe969b) (w 0x2aa6174878c93ff 0x2cb44054b4f8502 0x2d4e50b81be96a3 0x2c525aac17910d5))))) (q (q (q (q (w 0x14642614b1580da 0x764276893896af 0x1b3e11686ce9273 0x14d25acc4791681) (w 0x20c42c4822d0a3e 0x2d762dc89ec96b7 0x29ec46e886b03b1 0x6f40e082071062)) (q (w 0x19402d863a90d7 0x30c16d827694f7 0x166428684c28187 0x21ae0be886a96bf) (w 0x7625b0c1fb03b1 0x9c413b825502ea 0x23ec0f7834c96c7 0x1c0c64b65828a))) (q (q (w 0x2da6101859896cf 0x28f4032805b06b9 0x21ae0be84c510d6 0x2dae27d83630969) (w 0x1e6c1f18b1716a5 0x67c4cf8b3104b2 0xcbe17c832e9663 0x12d25a9c50d090d)) (q (w 0x12c25b6c17f06d2 0x2b4427b4b6f8a8a 0x214e18f885295a3 0x14e25b8c3e3142d) (w 0x3d408b4b73880a 0x524458834c96eb 0xdec1bc88a296ef 0x228e1b98b5286f7)))) (q (q (q (w 0x2bc2265c3850995 0xc9c4374af185d6 0x2c0a5a9c5590a46 0x2b2416b82c70616) (w 0x152c51e4ac9827a 0x154c51e4b0396ba 0x2bfe57f87bf02f2 0x7625bcc04513e1)) (q (w 0xa242a9825916ae 0x2ba5bdc55d0636 0x2b8c2b683ff0812 0x1cfe5ae8b030e7e) (w 0xd12581c01504d1 0x2df61208501165a 0x2dfe23e847f15e9 0x12c25c0c2cd0b1d))) (q (q (w 0x5a43cc4b8382ca 0x2e1610481ec8f33 0x20025c3c03b0709 0x20062b585a307ce) (w 0x9a25c4c44503d9 0x29bc3694b8b8546 0x2e3e28b8486971b 0x2dea5c8c5010619)) (q (w 0x14041854b93834a 0x1a925cac58d068a 0x2ba42584b97828a 0xe640774ae9895a) (w 0x5845c885309733 0x12c25cdc8f90a2a 0x2ba1b4c369030a 0x235c298856d0a2e))))))) (q (q (q (q (q (q (w 0xd8c54482d70476 0x128427c84af095a 0x2e7633584d90cf2 0xd8c05783fd0a71) (w 0x12bc256856d1376 0x2e7e26c8760815f 0x13e40c64ba18dce 0x26a42a580ae9747)) (q (w 0x1dd2057c4f911ae 0x148c4fd46cd8d9a 0x2e9629184c293f7 0x1b6a5d3c4d90cf1) (w 0x2eae3808ba989b2 0x19e25d6c4d90ee9 0x1ad25d7c675015e 0x4025d8c6b1015e))) (q (q (w 0x406098812908ea 0x23fc16b830d13f5 0x17662ec8b2c93f7 0x2ece38880af0e29) (w 0x18aa5a4c30b1691 0x2ed600680090016 0x2c7e06f80d9163d 0x5b43ba80af0ebd)) (q (w 0x65c5a34bb39766 0x7ec5c64b478e2a 0x26a64d489ba976f 0x14c42b685171281) (w 0x7bc0f483c311ae 0x12842578a6d095a 0x134c394872b09f2 0x2e3a1e1c1ab09b2)))) (q (q (q (w 0x1404595494186fe 0x76442d8ba49657 0x14040ec4b8f8ab2 0x15bc4cb8593174b) (w 0x14c25dcc58f0a96 0x22aa5ddc50103d6 0x2e4c16648ab8466 0x20562ae8814977b)) (q (w 0x14c250fc517143d 0x2f065ab8bbf840e 0x27a2013c02703b1 0x2f0e16682e10a3a) (w 0xcc2108c211177d 0x11742c84bbf85ea 0x63c451445d8ada 0x2c2618f8b08978b))) (q (q (w 0x4525dec2e11779 0x148c4f441f983f2 0x2f2618d849e978f 0x2c3a5e5c3f30921) (w 0xc6c0134bcd8b9a 0x2ed2013c5910a0e 0x2c025e7c47d08fe 0x1f7c1304bd188fa)) (q (w 0x2f4e23e8af88fbf 0x7225eac29505c5 0x59c13041c98a46 0x22c10a84ca8a47) (w 0x16bc4c2408b811a 0xe2dc8002811b 0x265a0a1c1430765 0x156c4c943b38aba))))) (q (q (q (q (w 0x39e50c80e68997 0x24e22d7c57715d9 0x53c5a1493985b6 0x264e2da8acc930b) (w 0x28b24cbc5ad1785 0x16dc4574a2d86a2 0x1fae2a487ea915f 0x2df21a8c35106f5)) (q (w 0x83c045437b8b76 0x83e2a787708117 0x5b2383c3190e0d 0x7345a347718b62) (w 0x1b064b286c0959b 0xf141b883990d9d 0x7cc0c5825503b2 0x109c2558975000e))) (q (q (w 0x9c42a785910aaa 0xb7c067827708da 0xe662da870686e3 0x9a1e2c2291599) (w 0xc7c4d74027859a 0x164c2b78ba48957 0x1c1e16686cf8b1e 0x152c2b78b5503b1)) (q (w 0xe041ce4027804e 0x28f60be8a3c92eb 0xa22566c04d01d5 0x1642576c5430a9e) (w 0x2aec2894b438a96 0x2d4c25581609577 0x4b25a3c5ad0ad6 0xa341604b7d81ea)))) (q (q (q (w 0xccc198821b043e 0x2e964188b628583 0x1ad25e1c6930dc9 0x2f663528bd789b2) (w 0x2f6e26489d50dd1 0x1b9c5eec4d30ec5 0x19ac269867a97bf 0x2f8e5d3866a97c3)) (q (w 0x2f964cc831d02c1 0x1df24e8c69313a1 0x1ba25f3c6f309a6 0x16725f4c4d709b6) (w 0x2f1621587cb178a 0x1b745f5c4d90e29 0x2fbe17a8bc497db 0xa0a5f8c54316ad))) (q (q (w 0x283a5f9c5450aa6 0xc72545c4a11516 0x2cae2d681611656 0x11f458b81d1171d) (w 0x14542d0831f1506 0x2a0e2b585ad02c2 0x1df207ec0fd0885 0x1c0a221c775099a)) (q (w 0x2fde3808bf5899a 0x16723e8c7d10ec5 0x154c286828905d2 0x10ac1b984c7090e) (w 0xc40734bf98aba 0x244a073cbef0856 0x283c2d689910366 0x201c59841b389f2)))))) (q (q (q (q (q (w 0x13e42338a7c900f 0x12e421544678b72 0x1df44cb869a8973 0x2fee5a386a89227) (w 0x2ff633c84cd0cf5 0x2ffe0378a7f1749 0x762600c4cd0d31 0x1d5a601c831127e)) (q (w 0x1db2602c4d7099a 0x3016602875509a2 0x146453f8a17124d 0x241ae492783a6) (w 0x163a603c00b001a 0x9645c74c098a96 0x67c18e8a810aa6 0x71415288509817))) (q (q (w 0x65c55a8280981b 0x2dbc2c385891806 0xb74129817d096a 0x25c441445879642) (w 0x2ee2414c7930b2e 0x25c43604ab5977a 0x1862608c53d181f 0x5c437d4619883a)) (q (w 0x10aa0b8c71b04d2 0x184430b8a9f086e 0xcc2308c0dd086f 0x2a2c52f4c1395a6) (w 0x11a45804c1589f2 0x1644c64c1788b2 0x200260cc1a70706 0x27ec3d44c1b8626)))) (q (q (q (w 0x307e28c8536983b 0x258c1228c2191fe 0x2ba401488f692c7 0x12842368365104a) (w 0xcd40d7826891ef 0x2ba62ae8bb8835f 0x26dc611c1af0546 0x1a1c5e44c2581d6)) (q (w 0x30943e086510822 0x309437e80d90d4e 0x1ed438f4c2589b6 0x1a3419982f908da) (w 0xa941578723161e 0x6bc06a85cd0546 0x1c6406e80eb008e 0x1ed66128a190dea))) (q (q (w 0x1d362b5874d0f41 0x83c2c781f70b15 0x11143a686f30f43 0x3643528bc9091e) (w 0x258a3dac7b50dba 0x5843af86630822 0x12dc2bb87bd127a 0x83c16b858e8f7b)) (q (w 0x2ee24b1c311093e 0x258c32582451842 0x1ef424883ef0aba 0x11141e184db0f82) (w 0x1ef606c87b5091e 0x2ba416b8b9311fd 0xe3c49285c692c7 0x258a024c04907e2))))) (q (q (q (q (w 0x1b7c352848f088a 0xe3e06c87b50f7a 0xa8c5008bb711fd 0x37432988430f7b) (w 0x1b7437a87190f82 0xe3c3548a190e1a 0xd221c7c7b501b2 0x1ed616c87070462)) (q (w 0xccc2e682a50e45 0x19fc3c1874f0662 0xba42a7820f0f8a 0x14042c8467f864a) (w 0x304a3e2cbc9059a 0x1be437b870b0b9a 0x28062d682630e0a 0x153c28085910546))) (q (q (w 0x76c2ae82830492 0x2804436896a9727 0x14042c882a30662 0x76c5c982e90cfe) (w 0xe3c2bb89b71792 0x3ac02380dd01b2 0x16b435e4a0181aa 0x2c3c10d833315a6)) (q (w 0x1ae43c285cd035e 0x280435586ad0d4e 0x374075804701aa 0x1f12356c0d9071e) (w 0x28065e481cd0a9e 0x1bcc5c9c20f0f89 0x2f240e68a010f7e 0x98c174888a9403)))) (q (q (q (w 0x1a24445c2af0662 0x1b7c35289b71402 0x157406c86ad0db6 0x28060e184908d5b) (w 0x1ab61c785bb0d59 0x1a3409a88f717d9 0x1b740d782a3055e 0x194c4b088f78dea)) (q (w 0x136c38887c101d6 0x36435686dd0d52 0xa221c7c38f0aee 0x16ec36f46ad8492) (w 0x283c0b58678976f 0x164415181ef04d2 0xf4436c4c218a02 0xccc407859d0436))) (q (q (w 0x1114610849f05d2 0x83c2478491076e 0x1e1433e8a190d06 0x26dc3a6420f8ce2) (w 0x1992610c161063a 0x16b4610492d925a 0x19b4335820f1843 0x2cb40d286ac841f)) (q (w 0xa8c16b88ff04c6 0x16ec5744c258aba 0x83c612848f088a 0xc44483420f8cda) (w 0x11642348a90920f 0xe3c107866e984f 0xe3e216875e841f 0x1c9c34b82af035d)))))))) (q (q (q (q (q (q (q (w 0xf0a614c46108da 0xf0e0758c291846 0x1f1a611c5011195 0xa8c0fb83311246) (w 0x1b9c5e484611846 0x3641e186df0d4a 0x16b43b543c38aba 0x1c8c19947c78b72)) (q (w 0x6bc2e682a515a6 0x2b643b287390f0a 0x35402387c70b72 0x6be1e180eb01ba) (w 0xf0c0d785b90dcd 0x10b437e41af841e 0x1b6c37f84db0787 0x194a0d7c20f035e))) (q (q (w 0x136c025871111ee 0x6bc36e86a90e1a 0x47a0d7c0eb01b2 0x4c23c2c073019a) (w 0x1e1436448f78112 0x16ec48347859126 0x1b9c075804b0cb6 0x36435986ff184a)) (q (w 0x4c41ee809e920f 0x69457649238112 0x7b61a4858f03da 0x241e1078907035d) (w 0x1acc0a088a501d5 0x6bc37380d9120e 0x30940f648a5841e 0x232c2838bd6920f)))) (q (q (q (w 0xc3c18488ff03b2 0x118406c89070622 0x10b404545078b7a 0x23fc13385530202) (w 0x1a9c18881ed05b2 0x16f4230855d01b2 0xc4435241018a0e 0x40436d80d9120e)) (q (w 0x192a080c5bd08c2 0x3ac06c86a50096 0x2294080814502aa 0xcb43de4101835e) (w 0xd320f6c7191432 0x2c7c283c347170a 0x37423085bd03da 0x40436e86f50e26))) (q (q (w 0x19e2080c20f035e 0x6be134816b182a 0x6ba0f6c46115d1 0x19b4107867708c2) (w 0x7b20d7c1010cd6 0x6bc0f6c2a30b72 0x40410786770cde 0xcc417486ac8203)) (q (w 0x7cc0c641af84c6 0x181a107c1b911b2 0x8240ec41cb8396 0x2dec20788168c0f) (w 0x1ec5b0464b833e 0x46408f8b0f01e6 0x1ab600880cd0b9a 0x2cb42c681f30371))))) (q (q (q (q (w 0x267c13f854f0676 0x2cc219dc92b033e 0xbe4589458d885a 0x10643c9826312e2) (w 0x259c1db853f0a76 0x11a459147bd97f2 0x123c34b48a588b2 0x2ee446cc44508da)) (q (w 0x2ee2483c55d055e 0x157437f892b936e 0x2c4c48381ae9627 0x1c9a483c19f0aba) (w 0x241e2ae89071256 0xcd4075821913a5 0x67c495c26902ca 0xfbc40b8b7a93a7))) (q (q (w 0x67c4e986ff0922 0x1ccc4138bf89627 0x274c42648278dee 0x241c15188271626) (w 0x245a413c19f1656 0x152c320873b0706 0x9c0dd859102ee 0x224c0e682370a02)) (q (w 0x241e0cf86a116f6 0x25945fc83530f79 0xabc46c890686a7 0xd4c35e80eb0082) (w 0x67c49580d9033e 0x2bb442e84c286a7 0x14042c8854b0abe 0x23643dec55d16f6)))) (q (q (q (w 0x3641a986b3033e 0x6be15781ae920f 0x16b41a989070f8d 0x6be2ae819f035e) (w 0x67c0d782a31255 0x14ec20c8828835f 0x1bfc38583b717f2 0x16b40d787050df2)) (q (w 0x21ea0d7c19f096e 0x209a1a9c4a102fe 0x282a0d7c101035e 0x165c414c2e90a1a) (w 0x241e5fc853b0f26 0x67c4b489d38aba 0x6be0808827035e 0x7b60cf81ed1255))) (q (q (w 0x1cea413c54b1529 0x194239dc35d06b2 0x1bf440b8acd0826 0x16e40cf864b16f6) (w 0x7b60f6884d03da 0x2dec144885d1775 0x98c124853d0aba 0x15742dc8bb90546)) (q (w 0x122c09081d5033e 0x36435541d588c2 0x4040f686f703aa 0x2c3c0b841af835e) (w 0x10642b3843883ab 0xaa415c85f683db 0x16ec612833a8573 0x10e64fd87708677)))))) (q (q (q (q (q (w 0x67c19d89d30e15 0x6be08081af0872 0x1c4219dc46916fd 0x10e638a84d7085a) (w 0x10e42dc84670e7d 0x874199464b88c2 0x17540ea8ad300a6 0x14e38d85c50b9a)) (q (w 0x1c6c0298c1100a1 0x14453a871480a3 0x12441db80490e22 0x3ac38c8a19096e) (w 0x209a028c0dd01aa 0x5844e585a10676 0x15ac2ac85ad1506 0x192c38980510e3e))) (q (q (w 0x6ac38680d90d52 0x14608081af0dea 0x2bd423a8acd1439 0x1c441208b590006) (w 0x2c7c06c86a9085a 0x24fa029c48b08c2 0x205c28c81d911fe 0x11144b082410a6e)) (q (w 0x1c4c248848f07de 0x6bc028832d00a6 0x19d2028c1010aee 0x2cac3414053885a) (w 0x7560cf89d2835f 0x6ba19dc24d04c5 0x144080866f03aa 0x40605f86e280a3)))) (q (q (q (w 0xcd20d7c0bf1101 0x1756156826903ba 0x1a0a325c0df00a1 0x1c6e2af856b0f9e) (w 0x1dc617a879317dd 0x163c3b885ad0d05 0xabc332846d0e36 0x14452082a30ce2)) (q (w 0x141a38dc64b0cda 0x38c52087ef0546 0x122c2de84610cda 0x16f638d864b00a2) (w 0x2a423f7c38b0865 0x130c1bf885b0a12 0x15b42cb850d0982 0x30242a1855f0ade))) (q (q (w 0x19d44db858f0b26 0x19d2284c6770fde 0x19e43238a3313ce 0x142433585791086) (w 0x59438d80e30cce 0x19dc52082a30fba 0x144325866d0b7a 0x30744008c2680a3)) (q (w 0x1a0c2ac8579918a 0x146325871b00a2 0x1422dec7931789 0x24b2028c71b0b76) (w 0x2e02325c2a3055e 0x1c1c346471b88da 0x2d7a40bc19f0336 0x209e2a1854b0abe))))) (q (q (q (q (w 0x14a40dd8a17090d 0x14a624d8b410a5a 0x145c4d98b170005 0x15bc2b684c3084e) (w 0x11842a1854b0a9a 0x14a45b383848007 0x14a624d8b3b1682 0x130c1f1800b0709)) (q (w 0x109c42d836b098e 0x150c2a6856f0ada 0x157455a43e38942 0x1c5434c86b51087) (w 0x22061708b7a90bb 0x11b40cf855d1772 0x2a02496c6b31257 0x24fe2af89810a9e))) (q (q (w 0x24fc2c5850116f5 0x24fe34680d90d0a 0x2bd2001c42d0005 0x2d6429484751256) (w 0x13fc2c782e10272 0x246423080030b16 0x24fc233842d01b2 0x2c40538461102e)) (q (w 0x364496452980a2 0x2c429487130d2e 0x136c34a452980a2 0x109a49fc689125b) (w 0x25862a6856d1366 0x13644b4cbbd0db9 0x2d644b0858f10ba 0x11842168139066e)))) (q (q (q (w 0x21762308c1517b2 0xdac005800d06ad 0x10b449f49fb86de 0x2c044b4846e927f) (w 0x282e1ad842692d3 0x2c00489b3001a 0x11d434989689367 0x29c42e8bd908f2)) (q (w 0x118460a80510162 0x25a60d2870690bb 0x24fc06c842d10b9 0x1aca42ec0510162) (w 0x1a5c23680d91086 0x2c4294885d0e26 0x8b4107452980a2 0x1c1c40b84f9041f))) (q (q (w 0x754346846d14fa 0x1c8a40bc0510162 0x2ba415183351696 0x1a3c34888d912ce) (w 0x2594245868d0d12 0x21764b489d28d23 0xfbc29784f917d9 0x217438384910a32)) (q (w 0x2c440b869108da 0x14a402880ab0166 0x67c44087bc8d23 0x136c3a947bd88da) (w 0x30641708784902f 0x11b432d81351792 0x2f323c2c6b30d2e 0xccc19a82f901ba))))))) (q (q (q (q (q (q (w 0x1b9c40b8785044a 0x1a5c06c86b30f7a 0x16e457287390eca 0x2ac05980b115b2) (w 0x1642348c69100a2 0x2d5c26182cd0a4e 0x10ca3c2c54d0aa2 0x24941af47bd8916)) (q (w 0x27c43098629153e 0x123c3de838b01ba 0x12dc2bb8a190922 0x14434880b30162) (w 0x14341c984c086bf 0x157c21385970866 0x30242c785430a9a 0x69447f469188da))) (q (q (w 0x1a344db8ae913a6 0x1ef416c86908f7b 0x2c405385290916 0xd7c2dd835f00a2) (w 0x27ac0fb8b7a86bf 0x67c39f80031772 0x2eaa001c4610aba 0x29c0018529982a)) (q (w 0x36435386f500a2 0x1184421835f08c2 0xd7c06c86a70dea 0x11143d08bc88007) (w 0x36435386f5091e 0xe1af80030dfe 0x2f2405481db15a5 0x14424780dd15d6)))) (q (q (q (w 0x1a9c37a86f90e0a 0x1bdc0018ae101b2 0x6945c9400386be 0x1b6c16082e904fe) (w 0xc345846d03aa 0x15dc37b80d90d4e 0xe1af86f50e0a 0xb060ea84610a51)) (q (w 0x111406c89630d4d 0xb0437f85bb091e 0xe1af86f50006 0xb062378b5912c1) (w 0x1c1c53e819b041d 0xa107c5b908ce 0xbbc391400381be 0x1c6a1afc3350662))) (q (q (w 0x1c6a233c56b16a6 0x15ac236874d178e 0x13fc2398b2288df 0x156453285a1011a) (w 0x1f1c35086970ad6 0x1a4623688428a53 0x11b410784db0de5 0xc02880b10a52)) (q (w 0x13fc23989b2841f 0x29942d0808d14c2 0x29c107856b0ab2 0x2c4294846d0f8e) (w 0x83e1c5800300a2 0x119c38980d70d65 0x26ca06bc76b08de 0x298427f8473085a))))) (q (q (q (q (w 0x156453285a1011a 0x35c107838f0ad6 0x2c4053852908da 0x23600187c700a2) (w 0x21ca06bc48b0fdd 0x149c22e420f81be 0x26b42438945059a 0x10cc1c983611282)) (q (w 0x67c4958785084e 0xe3e23684e70aba 0x1f142a7867f0505 0x2cc06e8bc9039a) (w 0x4842ae82790156 0x1a841c786f308da 0x29c046848b0162 0xe3e00184e700a2))) (q (q (w 0x16ec49e81370f69 0x139c350846d071e 0x14405880030242 0x26dc54a438f84f2) (w 0x3084438445d8646 0x2360468003071e 0xc1c7c0df0e3d 0x119c346446f811a)) (q (w 0x2c423785ad01be 0x1c32237c08d00a2 0x11b4509858f12de 0x58417480df0d1a) (w 0x11bc438856b0b5a 0x1440588003011a 0x11fc2348aee811b 0x16844e58a9508fa)))) (q (q (q (w 0x15642b585ad02c2 0x213404680030e16 0x1cfc3354003811a 0x1a4426b84db0cf2) (w 0xcb42dc800308c2 0x7f40d68194811b 0x2dc157833304c2 0x17042e285d70bd6)) (q (w 0x20fc17a824b1432 0x4e452f82c0832b 0x98433282a30c96 0x3840ca8017016a) (w 0x234337824b01ca 0x118402880a7096e 0xe2c2dc80030cda 0x14b4185834a811b))) (q (q (w 0x15b42c7858b05ae 0x16e424d84091522 0x6b6230814516b2 0x23fc4dd85190a69) (w 0x13fc4f588cb0ade 0x6b423a84971522 0x234338814516b2 0x14c2dc800308c2)) (q (w 0x14e00186770d06 0x2f8a046ca190f01 0xc230858d182a 0x6b4071866e835b) (w 0x19dc02980030cce 0x28cc33c40538006 0x2c720d6c16502d6 0x176c4ae41fd826a)))))) (q (q (q (q (q (w 0x10da160c3b70922 0x6c41f98b0f0086 0xedc24882f9066a 0x191c51c8225091e) (w 0x25a42dd867103fa 0x19f450c84b708da 0x63c0ea866b035a 0x10e33a89d3034a)) (q (w 0xabc073853f04c1 0x6c62dd8b9c81cf 0x199405a80ad01cd 0x6b405381210086) (w 0x10e0ea866b0cea 0x28e42ce880f1355 0x199c17d8491076e 0x19d40d886710086))) (q (q (w 0x1440ea866b09b6 0xc336867d1432 0x121c1ca8b188087 0x216c28c81650a6e) (w 0xb5c16388ff04c2 0x16ec12085090546 0x8c45c4848e80a3 0x6b413082a3068a)) (q (w 0x19c42dd80510cd6 0x19d42de82e905ea 0x10c337824b01ae 0x19b434180530916) (w 0x228c21540438006 0x20743c9859d031e 0x64441c405185ea 0x16c42bc40538602)))) (q (q (q (w 0x192c55f40d78ab2 0x35c33885ad02c2 0x10c2b580030cda 0x39e26c872881af) (w 0x1bfa0c8c42f01ad 0x21404d41ad885e 0x21b42af8a488137 0xabc34b41b18b36)) (q (w 0xe5605380c51482 0x3943ee80e10f31 0x1a2445e86a488df 0x139e59b8b30892f) (w 0x1b9c27fc4db0f75 0x139e06b84e70a13 0xf4c294c5f9131d 0x16743c9842b0402))) (q (q (w 0xab409f82fb1056 0x127a2bcc2af054a 0x7c45d1458b965a 0x16c41381bb1462) (w 0x3cc3648509162e 0x4640d7811f0d5a 0xa8c157869708da 0x38c35987651432)) (q (w 0xbd407080d7072a 0x1c4c41f818f01ca 0x5c0ca41bb89ce 0x6561258a4104c2) (w 0x3940ca85790375 0x35c07484b701c2 0x65627387130eca 0x164c2b785011691))))) (q (q (q (q (w 0x2d42e641bb8b1e 0xae423781f1815a 0x6ec23686970552 0x38c35987650546) (w 0x1d82029c05301ca 0x98455181651076 0x1ec456486e700a6 0x1acc0ca8ad90e4e)) (q (w 0x139c389824b01c6 0x6443b580d71432 0xae2029c0d7035a 0x1404596419583e2) (w 0x2a8a0d6c3450a72 0x9e410741bb855e 0x254c5c8834483e3 0x11be26986888553))) (q (q (w 0x169a273c2410371 0x305c23e87a90fda 0xc6451789c71602 0x235c22c86c28a13) (w 0x15e64e3856b0f52 0x23fc28e88110789 0x165426684d11766 0x305a1e2c25f0482)) (q (w 0x1b743d5855b1836 0x15dc1e284d3099a 0x296c24143c58b2a 0x120e2d384590b12) (w 0x2dfa2c4c4d30db9 0x23fc3518b050ab6 0x4f44f7458d8632 0x169e27c8a8a8b27)))) (q (q (q (w 0xc2c06f880b0e3d 0xd122f5c2d711fe 0x1a0c2f580df127a 0x17ae0908ac90482) (w 0x1c5a323c1f1116d 0x14744f48647078a 0x3012325c2d711fe 0x122c28e848314c2)) (q (w 0x1f6418688ff0862 0x19fe32582d7058e 0x2be454881f10789 0x122c21982410c1a) (w 0x19fc3d4846908b2 0x10c446b8c0483e3 0x7c62b5867f03e2 0xaa41a3824502ad))) (q (q (w 0x192c4a98501061a 0x1d5a154c48b1426 0x19321e2c65f07f2 0x2e6c0f882a90862) (w 0xaa606f8a9083e3 0x23fc2c68b0508fa 0x2be22c6c319145e 0x16343d4845909a6)) (q (w 0x271c284864d0862 0x2bd2325c319145e 0x1ea40b684590552 0x28bc4e38ac90b1a) (w 0x1d7a0b6c64b0632 0x163621882a989a2 0x1af42c680d90d05 0x2084098458d8efa)))))))))) (q (q (q (q (q (w 0x192e04389230252 0x2fda33fc4d70e51 0x76428e848314c2 0xb5c163830d1376) (w 0x2fda241cb9b05a6 0x120c2b588d71736 0x12a45ed46918916 0x15ac46b8b9b0d22)) (q (w 0x1ca2241c48b0906 0x11f458244a9899a 0xb5c1638aef03b2 0xb1e18c8a2f05a6) (w 0x15e422c84cd15f1 0x2e6c51782c70f52 0x9ba163c319138e 0xc2c2a7826f82ea))) (q (q (w 0xb4c12083d7172a 0x15e609e893085af 0x1a4640989a90315 0x1a42351c31f145d) (w 0x257c129899b125e 0x155a348c2d305ae 0xa5c2ab46ad8836 0x29843a684a305c6)) (q (w 0x58419084590836 0x7ac29a42e38ad6 0x1c6c17145018a02 0x21bc22c851d0b1e) (w 0x1402171c56b0642 0xc9c54a450187ba 0x14fc21547078ad6 0x2b8c2b689fa8e37)))) (q (q (q (w 0x3745c6473f93da 0x1e062048b008e9b 0x1a640fd80b10e99 0x1dbc15182d911fe) (w 0x2c434c42d98e7a 0x1e162d38bde8e9b 0x1e6621380a7150d 0x156c4f485011059)) (q (w 0x11cc2d045018a36 0x257c497818a8f43 0x9c23d4c2d304a6 0x11fc58247ab8196) (w 0x1d8426b87ba8f6b 0x1b3e47f86ce8f7b 0x6b612083fd0359 0x21523e2c319145d))) (q (q (w 0x1cfc3e3c45908d2 0x2c5c52c81d88fdb 0x13e42a5856f16aa 0x90452c88fe9023) (w 0x19e426b86749027 0x1cfa410c42f103b 0x151c21348119022 0x20ee0cb88fe904f)) (q (w 0x17da41fc6c71805 0xb1c241484385fa 0x213623e86c2858f 0x11b434d486f88fe) (w 0x2a8c15182af0b1e 0x260c2c748738dd6 0x1a9455182a3055e 0x22940dd8b009103))))) (q (q (q (q (w 0x119c23f847d0e0e 0x21cc2d081611102 0x16820ddc9c70ad6 0x6ec3b686b510de) (w 0x271c2b5824b01c6 0x119e23f8bd28377 0x11644d786a315f1 0x1c0c2338b07160a)) (q (w 0x2c1a233c9c70ad6 0x172416046a388fa 0x28645208261002e 0x1c1e12580e501c2) (w 0x723b6c15113dd 0x1b1a00ec1cd0466 0x1b7436f87a9136e 0x80c2f647a98db6))) (q (q (w 0x16743e582c10f12 0x1a2417a80e50f26 0xcca160c6ed0de6 0x1e2436045ed8436) (w 0x120a3e5c4190ace 0x1b7c379850903e2 0x188402285ce8907 0x35406e80458742)) (q (w 0xedc2ed80b101d6 0x10c5ed45098922 0x120c021c5950862 0x15e406f866a8907) (w 0x97c3d480e30d4a 0x7c2241c6df0906 0x1364241416d82da 0x2e6c0b641f193a2)))) (w 0x1ca43ba816d858e 0x58f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262463237744594295481530728452),(1,1139537711398584345),(2,19949194611137382822494212),(4,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(14,62871669679760696772010126),(17,8117414157133615939717),(18,98967322140813),(19,626466878998967003452074614941),(28,113260906021007),(33,9335079432525073154175),(34,144294679032498808326202026118998497763334),(36,262472607768341126685332283401),(39,900803498021822473),(40,1040401337273475122),(41,1144053409076641888),(49,62871559003799854209179781),(65,126458804101254),(69,74357461319985226751139983),(70,1033125766064871882756),(77,62870046294216368882516103),(84,14942159953224739758086),(87,9445872502352587006140),(92,9408708775685859303581),(94,103366241001619),(97,815247201072816281),(105,262463237744594295481530785796),(107,139103724535960),(109,16912310332),(115,125357210992681),(125,1008912431551160473),(126,75566055071195379099197599),(127,125359358738505),(128,6641535013599545688116),(159,725163659088871452),(161,1148541614802854033),(165,725165861937872926),(174,218259904036963),(175,1712225),(176,140204712976574),(177,8255053903),(182,1153061709319512161),(184,2150185501824687082370019671310342),(185,10773348923201055662084),(200,139103724904628),(201,463906499438460975),(202,262463237855265752723526688774),(214,633901772310062702199997653161),(215,8117414157133750182035),(216,76473265944689827379585044),(217,1148557008704413865),(221,5192928284427833735054418592063541),(225,69825498587215),(228,1148544913941913775),(229,311992928758686608703401328670),(232,9445804942310728138925),(234,127005875314815),(235,1842008535169384452),(236,12483674284),(246,69825163124762),(248,77380587534750645010309184),(252,71635791567149200395419796),(254,76472675441731484377055377),(256,8523227183),(261,77380661420849018577494191),(263,12215107609),(264,140753327480999),(277,62870599741582824055120008),(279,1148544913740587177),(284,869298093987987519),(307,1040432131183337631),(311,846776247694762153),(319,12752183462),(323,135252682399925),(326,8523325499),(336,75564874335441879278280861),(340,139651399532647),(348,14905446626656480772125),(351,9408969986663605567636),(352,5152148034332410137574866443231272),(355,77380587534727555199017024),(358,139100905914525),(363,9445872482560035332255),(364,626466575771414900722513551385),(365,103915996954781),(369,5192928284428498070092137681551518),(377,35737819283487),(383,8523309087),(389,106115691282591),(390,140200686117036),(394,98966314745908),(397,105015642783903),(398,140200551833772),(400,633902378470275643323538981022),(404,9372053980518184034452),(407,572024227247915055),(411,9445746397714998100125),(413,32989308690452),(414,106115154362527),(415,8523726939),(423,80273342496835),(424,32040334654432609967423492),(425,127008962322565),(426,1148556458747240655),(427,108311694327940),(428,109411205955716),(429,116008275722372),(430,124804368744580),(431,14905541226988472598569),(436,1031448572972146821),(440,16980025501),(445,9335119960524209971369),(446,12027736546106405347334),(450,113263121064070),(451,1107989974488637606),(452,126457663250566),(455,139650191573017),(458,67705491273194914305204277),(460,9408947485158948462749),(464,15053020595190753755202),(466,112709740839044),(468,69827377619015),(469,113809252466820),(471,69827377643599),(472,120406322233476),(473,127008761110703),(474,8117432152838212714560),(475,794701),(478,9408911458013143294111),(480,140753461944496),(481,123707138310196),(482,8486403073003550941265),(483,140203236368577),(487,140200686035104),(490,572017631184937030),(491,1153027620231151785),(492,68725651284013),(497,5132071145447509560589128478040212),(507,68725986926609),(539,67294317474597231671067649541218516998),(540,125359426551862),(545,139653413634174),(558,77380661434362016550019169),(562,124809335308436),(563,77380661434351019285594164),(567,92369446559772),(578,139653010940062),(579,130857387475110),(587,50780714297573082776641576),(591,127006345191596),(593,15436906723),(596,125357211312192),(597,633902378470293639577623445663),(601,76473007717346079250292900),(604,7449927762),(607,1107989974220185766),(610,1031423831812808851),(612,15436906537),(613,9408965508355497320620),(622,2251609936497483573855380341899308),(625,1040442026653720711),(627,106114214838436),(628,563017030409134125),(629,68726724984891),(630,140204578291884),(634,1639378441399468108),(635,1639370194458083372),(639,10268442665),(640,9445881522746383900855),(642,1139536614974398628),(643,9445872497404247769248),(644,262472607657642643995402412057),(645,9445868003702573760684),(649,1648378493358686254),(657,270245118056177705),(658,1144045712428351662),(660,33551602663459632861003820),(661,1148557009710751925),(698,77379701933420670235254944),(700,633901773084789917900367716505),(707,9335083933376122888361),(708,100066833260598),(709,127006546518188),(710,139653413060734),(713,1139516820879040665),(720,1153061709118496990),(723,9335092958717722132648),(724,126456052301926),(727,9334935305786890158132),(734,127002116341815),(736,1751936540138848260),(737,77078245480485829578571935),(738,1769950938648330244),(739,32039854985043497655148548),(740,1787965337157812228),(741,1751958533056086060),(742,1823994134176776196),(743,1842008532686258180),(744,945855437886095507),(745,178283314408939000453610389508),(746,35737685041172),(748,9334921801040758481065),(749,6510305309),(750,3318037),(751,140754468380829),(752,7010478906672380321934),(754,3219749),(755,3252517),(757,77380624540842531572932734),(758,35738289037353),(759,1769972931565568044),(760,14352044320389790793794),(761,1783483730447679532),(762,14499618272979467206722),(763,1819512527466643500),(764,1842030525603495980),(767,129757876101321),(768,1026918033095172228),(769,3187007),(771,105015844151468),(773,3350847),(774,1153061706232570032),(775,3252551),(776,67294317474597231671067649541218517017),(778,12876304794493026664514),(779,14942340130748496445506),(780,801728155383660691),(781,3318097),(782,80273342496875),(783,756685010740740136),(784,262470492148165809933201719312),(785,1026900988382969956),(787,2515281262251981717995589676318748),(789,900800198816596040),(790,864771401797632064),(793,269902968788186869195566759980),(797,1134987379439861884),(800,1143994578694602878),(801,819735405523927094),(802,1035908187637710950),(803,10604445751),(804,725163654659670032),(805,5152286693895594611872494586568840),(806,15436677288),(811,657604719426961424),(820,9408852909568585629841),(825,684627416702812184),(831,125357211066432),(835,1153060606787821713),(840,9445872482560169648287),(841,15302459433),(849,9408979009258573439135),(854,1126035161941237938),(855,711649014467035166),(863,9445881522747390484639),(864,4686022489957093351468),(865,1026940575633997924),(866,9408979012556504359090),(867,1153060607593193645),(868,1008886589873487968),(869,824251651548455047),(870,139653278924926),(871,1153060607593291950),(872,21104030009139818081447655068085469228),(873,2150098844208105591415721020260358),(874,8117513258868225253510),(875,8412539555860442194052),(876,2576128490155799620174094574927916),(881,810728206269186100),(887,824256599484776550),(893,2150098844208105591415719610859524),(899,32040113216933734621028381),(903,262470492037476332793191841836),(909,573491),(913,14905446628855839596585),(919,1139511323186667673),(923,1040455772025577638),(925,8523220013704153186436),(927,1153060608197492942),(929,76170776109298042581254292),(931,1787965339640938500),(932,1153052361860325581),(934,8412417914132563697685),(936,563009333559263261),(941,140200686051506),(947,9076838540037124972679),(950,1139516820878991505),(952,127002116366391),(956,1107991623487602860),(960,8302016732800855900200),(962,76473007708321286735593568),(964,6912884809),(965,6912884815),(966,8523849790),(967,69827377422367),(968,6383316631413488566420),(969,8523505726),(970,2576128490155799620174094440783916),(971,869294245831483545),(972,77380587539282839255679029),(973,130857387319462),(974,544759509646406076895413289100),(975,140753326710833),(976,9445881521098727366875),(977,69827377725500),(978,270245118056046617),(979,1067452076055625780),(981,103366241173657),(982,138553901154377),(983,274854729019115366590001463342),(984,869283249036984350),(985,92369245175848),(986,1153061706232357023),(987,9445881510652762488991),(988,123155570753608),(989,10268442696),(990,125359359205472),(991,140200014921887),(992,22541666254865),(993,105563384512576),(994,1153061706232504479),(995,1139533865859792992),(996,1153061709319864508),(997,4685882865174169788460),(998,100065826373686),(999,69827176177719),(1000,126459139850336),(1001,869283249036443676),(1002,84122639171612),(1003,135802303979668),(1004,106115355779241),(1005,17614238560735380151456110419145769004),(1006,30240126828564),(1007,787363112770101255543338598430),(1008,756688860037414952),(1009,900804048113434676),(1010,1153060608197492924),(1011,1143998427991883828),(1012,126459139506230),(1013,9408839381174900383916),(1014,9445872502354130616416),(1015,15033630793),(1016,12617949331),(1017,144294679032498808326202026140991415001134),(1018,9445881489758954447001),(1019,140200484724914),(1020,8523399230),(1021,104465886945415),(1022,869295344739147911),(1023,17614238560734473309485921110440943662),(1024,9445881522749001294014),(1025,6198831172421740118044),(1026,105015844151461),(1027,127005875314820),(1028,123315119627687931564097602),(1029,104465886994601),(1030,1031430429688012936),(1031,8523571262),(1032,9445872514449094181033),(1033,77380587570800888680784041),(1034,130857387352230),(1035,123158724870185),(1036,106114214838408),(1037,563017030140657693),(1038,125357748584472),(1039,869298093920936096),(1040,125359426699288),(1041,76775054583194764663054478),(1042,125909249630372),(1043,135804451586196),(1044,9076838516395476901951),(1045,69823350833183),(1046,9445881522749001547998),(1047,1031423831812767891),(1048,139100905971886),(1049,8389402715),(1050,32989040255012),(1051,100617461989524),(1052,34088551882790),(1053,9334921799941246754983),(1054,9224412492627606724791),(1055,1153060607593193646),(1056,1153027619761160349),(1057,122106193731488467680346156),(1058,140753461969069),(1059,130855843766437),(1060,68723839205405),(1061,1153052360383717552),(1062,77077433720146201735848036),(1063,1153027619291390109),(1064,2028404386586195586886435954900998),(1065,9408839379524223492253),(1066,1008926177124515936),(1067,140200014921900),(1068,103366375415972),(1069,1040433780048076967),(1070,77380587548290036698161279),(1071,130300517498972),(1072,9224480046622017282195),(1073,14610298737421724516418),(1074,106115557138606),(1075,9408830389920510238877),(1076,99517749108884),(1077,1139536611954204825),(1078,8523333683),(1080,139648580960281),(1082,40133852299269),(1083,105565330604057),(1084,100066832744473),(1085,125909249327237),(1086,29138735923205),(1087,138550679928857),(1089,62870636653085369849487502),(1090,68725651243059),(1091,563000534983155732),(1092,109961766567961),(1093,9076622278734593105940),(1094,7674624745369370738828),(1095,120960373522453),(1096,1126035161940942995),(1097,100615985537171),(1098,9408947493956987871391),(1099,8523260544995784310824),(1100,7674606730971398152334),(1101,66499000599473590939918484),(1102,9298023808193998979227),(1103,8389402653),(1104,35738154770449),(1107,69827377504287),(1108,9335047910078071111704),(1109,7674633752569565028488),(1110,66497856833787026402869393),(1111,77077322904563873509220500),(1112,106115557081245),(1113,1026924081684324520),(1114,69823350931487),(1115,86871619592216),(1116,1153027620231045280),(1117,1153027620096704671),(1118,571992890360979485),(1119,71937838568131166416920721),(1120,100066162573336),(1121,1153027620096893088),(1122,1148524020670595096),(1123,9335079428125683908662),(1124,9445602263833748177041),(1126,1148524020133937318),(1127,1108012517093662791),(1128,626464157218722868461999202452),(1129,126457259556905),(1130,15436677161),(1131,1153060609606852796),(1132,139103255109660),(1133,9445872482560035258516),(1134,124807187701924),(1135,124806717800596),(1136,1153052361591693488),(1137,1153027619761332384),(1138,1153027619627049120),(1139,62871559003799854343397511),(1140,1031423832416747653),(1141,9445881522744773222548),(1142,127005875413167),(1143,1040435979809603759),(1144,127006345191605),(1145,999899734335553695),(1146,140200686051509),(1147,8191286718314249969809),(1148,140203236270257),(1149,9445746381770133438623),(1150,125909249663177),(1151,139101174472878),(1152,67405731857672160349945996),(1153,69827377872958),(1154,9297978754048064987190),(1155,1108012514208432255),(1156,138550680207484),(1157,1130533264211607716),(1158,77380587570812985120686244),(1159,77380661402821424854696095),(1160,125355601207437),(1161,76473044444180145037426716),(1162,100617462030469),(1163,139653279187070),(1164,125357748633630),(1165,125357748830262),(1166,125357748813876),(1167,138553767559292),(1168,140203236155558),(1170,745542),(1171,8523323613539959406761),(1172,9445881489758954578080),(1174,109961632096284),(1175,103366241173637),(1177,564567155771003225575670390932),(1178,77380587534779238151790760),(1179,15944596389893),(1180,9408654724793481027741),(1181,8412584580857035210768),(1182,869299739899117598),(1184,127007486189734),(1185,1139516820879220884),(1186,1144034165945630846),(1187,103366375415956),(1188,7121289989798958989471),(1189,564567156582745544208336289949),(1190,8389484636),(1191,68725651243067),(1192,69827176046639),(1194,262472305979671133941301526556),(1195,62870599741582824055185553),(1196,68725651284027),(1197,1153061707843240112),(1199,1139516820879220900),(1202,1040491),(1203,8523358267),(1205,141295700901952),(1206,1153061707843354814),(1208,69827176439887),(1209,69827377504315),(1210,7674777890300112208007),(1211,68723839295519),(1212,8412530531066719535204),(1213,9371756706103030153236),(1214,1148555359436914878),(1215,9297974246605583335548),(1216,12818833530),(1218,123708011634845),(1219,5503574089),(1220,7637744768021773295756),(1221,140204712886460),(1222,7305658338148032249991),(1224,140203236565158),(1225,1148524020133863584),(1226,69823350833199),(1227,1148557005885464733),(1228,140204712566957),(1229,9445602263833748308127),(1230,9408947493957323702462),(1231,127005875388585),(1232,103366375415965),(1233,106115154485405),(1234,1819515279198765102),(1235,990907379897245829),(1236,9445872502352050094257),(1240,140203236565190),(1242,77380661402830224773333190),(1243,1810529),(1244,77078245480477032680317118),(1245,12953534641),(1246,110016861820443817507520556),(1247,99515802632220),(1248,74357461319984127709347974),(1249,8523849838),(1250,66498484090639526938181777),(1251,140754603188429),(1252,7674633752569565028492),(1254,99517749117085),(1255,68916557090809215412502669),(1256,15302459560),(1257,127005875290239),(1258,126455112310824),(1259,1148547662855405744),(1260,35738154803217),(1261,77078097622773475076047017),(1262,125357748617244),(1263,125357748912192),(1264,563017030878896181),(1265,122608969900166),(1266,1747456585514975276),(1267,6510157841),(1268,9445881522748464226476),(1270,1153060609606852828),(1271,139101174423712),(1272,224854557270020),(1273,125907236061293),(1274,1153047412648550576),(1275,109414159147143),(1276,572025878662783005),(1277,125908712800453),(1278,7010550965916021244049),(1279,9113506819064171118728),(1280,8523620431),(1281,1031432078955454612),(1282,139103590449316),(1283,62870636653085369849487496),(1284,120960977502356),(1285,8117450179332826775684),(1286,125909249466541),(1287,129757876101284),(1288,129757876101316),(1290,1153061707239112879),(1291,113263121064073),(1292,67),(1293,1108016365720846471),(1295,1108012517094449353),(1296,1148544913740783817),(1297,68723436593188),(1298,68723839320117),(1299,9445881514501254799550),(1300,1153061707440578750),(1301,8449559153044570308740),(1302,262474119257666047147497807878),(1303,1153061706232479903),(1304,1139548160517439645),(1305,127008962584740),(1306,129757741654180),(1307,69827377856572),(1308,35738288988177),(1309,69827377504311),(1310,1139536614974202025),(1311,129757741859017),(1312,32989040254996),(1313,7121289985950399848601),(1314,9445746397715199426717),(1315,1153051260939149481),(1317,14610298723676822274079),(1318,1153061706366836926),(1319,562985691106394148),(1320,7563957791726800871560),(1321,9445881521099197178046),(1322,1153051261006373040),(1323,270246217769000985),(1326,135252212498579),(1327,1139536614907412668),(1328,140204712960220),(1329,140200686051494),(1331,69827377856604),(1332,99517749035161),(1333,1139516820879220889),(1334,8707894651362471149736),(1335,238715522013962260),(1336,125909249401001),(1337,1148518522240155807),(1338,139103724937417),(1339,1031424932129874068),(1340,9408654726441876037777),(1341,9297920205609078169724),(1343,127005338443912),(1344,1040435979809603750),(1346,140203236311206),(1348,887308094182588581),(1349,8707903660211597377704),(1350,815248301188522150),(1351,1040457421293019305),(1352,981897982155882520),(1353,12147966099),(1355,563017030140600349),(1356,563017029805056045),(1357,12282282047),(1358,563000534513369133),(1360,1031445275041407124),(1362,2150098843603716500110998375702549),(1363,68726725247027),(1364,12818833533),(1365,9076667379610442653865),(1366,100617461989529),(1367,810742502202318997),(1368,100617059352735),(1369,106115154436265),(1371,100617059377311),(1372,1728582),(1373,1472738107891236910),(1374,68726724976693),(1375,12818325564),(1376,1139537714687156393),(1377,8117378109642684268596),(1378,53332488560657),(1379,1031430430090764457),(1380,9445872482559229943961),(1381,69827176489039),(1382,40133852299281),(1383,74357461319985228361810054),(1384,32947139744644019507281964),(1385,14905541226988472623148),(1386,9445602261084029583519),(1387,9445804952208077619345),(1388,141304223498304),(1389,2028404386586195586889184733970438),(1390,1153061709118496958),(1391,9445881521098123124919),(1395,6641575533349660557364),(1399,981897982156111924),(1400,14905446628856175190060),(1401,140203236540614),(1403,1135026966690889852),(1405,7121294493398921978023),(1406,125907236135081),(1407,9408979014203959746719),(1408,981897982156013608),(1409,270245116042616837),(1410,1153061707238989983),(1411,9408979010358152175775),(1412,140200551743647),(1413,563009333223759925),(1414,67623992074276),(1415,14905446628856040955950),(1416,563000534983155748),(1418,110512261349521),(1419,12483698857),(1421,783720903834050715),(1422,626464157218668824716580651153),(1424,1031427681043259561),(1426,9408848406517640323168),(1427,454899300049502253),(1428,127005875314835),(1429,1148557008704037033),(1430,106115691372716),(1431,127005875413161),(1432,127007016280233),(1433,1040435979809603753),(1434,1108010315655078054),(1436,869295344738959495),(1438,490925348289396781),(1439,9445746397716005118112),(1441,1139540463332327612),(1442,77379369905517797554552856),(1443,1148557008704020639),(1445,1823994134646636548),(1446,1144049557564727444),(1447,9076622340864584179837),(1448,869295345141907625),(1450,1139536614974136489),(1451,1108012517094187174),(1453,633901772826603069157905178793),(1454,1139548160047980764),(1457,846776247426293908),(1458,9445746381770133381279),(1460,572024227046481959),(1461,125907840344228),(1462,1062975419631083653),(1463,135805055565988),(1464,131405062922377),(1465,1153051260737888432),(1466,66499000473372251483439244),(1467,9445602257236074406041),(1468,1842008533156110345),(1469,1040432130780610719),(1470,8191340761509778415773),(1471,9408843892471176093750),(1473,125909249589285),(1475,113263121064079),(1477,103907405889556),(1479,9408879933363091505321),(1483,8301904120267162320926),(1484,905331837735477396),(1487,125359358738473),(1488,125359359328352),(1490,1139510223205376148),(1491,125354526449688),(1492,98967321616436),(1493,125356406538292),(1494,139653278580777),(1495,633901771793495298795079532568),(1496,633901771793495302093614415902),(1498,981897982156275784),(1499,1157564203729944616),(1503,69823350931511),(1504,77380329325407001470845103),(1505,125357748715592),(1508,127005875339423),(1509,6510206993),(1511,9408843892472384053320),(1512,77077249176143169047486504),(1514,7084410015749225414812),(1515,125354929102878),(1517,15436906664),(1518,126458870366249),(1519,126458870956128),(1520,126455112728600),(1521,125355601100824),(1522,1148557008704037045),(1523,139653413142654),(1524,15302197321),(1525,125356539822121),(1528,1130530515231039654),(1529,15235268791),(1530,126455917617204),(1531,126459139489844),(1533,77078356093365488548495390),(1534,126459139260440),(1535,76473081391710391359447188),(1536,125354795393052),(1538,15436906696),(1539,124809201172684),(1541,1148544910854815913),(1542,2028404388097574235847704354897926),(1543,4686022489958368419884),(1545,14905541226988472598572),(1547,1139532215585407016),(1551,1153048512159940783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c241c4310cf1 0x18bc27a81e68f53 0x17c40b3822100e2 0xfcc15185db0e1e) (w 0x19741a2869905fe 0x164c3b681490d6a 0x1cf43b78577118e 0x1c638a8491076e)) (q (w 0x24ec09b874d0f81 0xb6406c83490d6a 0x1c5418780710cf2 0x1b3c0fd82310f52) (w 0x1ca4374848f088a 0x37c33c4071858e 0x59e07186b50af2 0x29ac35a80d90cf1))) (q (q (w 0x1c040b387150d22 0x27440f8872900e2 0x13340dd40719742 0x117417141678d9a) (w 0x79e2ad856b065a 0xc9435f8a2f17a1 0x1bcc36e89c703ce 0x97c0b384d903cf)) (q (w 0x1ed4255416780e2 0x1a8a0f8c56b145e 0x271c0f88b01182e 0x88637986db0d4a) (w 0xc82163c0e309b2 0x48418e84a30d5a 0x26642ad825317ca 0x1b740f382210ad6)))) (q (q (q (w 0x59c16384d90de6 0x2aec1be416780e2 0x10ac25d820307a6 0x1e4c2ce886d04fa) (w 0x10a0f3c2f501ca 0x21745ed404384be 0x886218866a8407 0x188438782b313b1)) (q (w 0x7ec16cc1c3058f 0x123c1db8445107e 0x177c34485db0922 0x259450c838b0db6) (w 0x59c02184d912ce 0x2f6a021c07113a2 0xabc19882e902c2 0x134c0dd416780e2))) (q (q (w 0x11b42c789970e2a 0x10c37481670d32 0x2c1a0b3c0710ad6 0x1ad20ddc1f1109a) (w 0x27a438a81bb01c6 0x6ee4cc883f0a3a 0x27a435a80e30e29 0x1164361851b03e2)) (q (w 0x59c38089990376 0x18820b3c043138e 0xabc2ed8335044a 0x6ec10186988377) (w 0xedc38a84450386 0xe2c0f3848f0922 0x6ee374873d0ede 0x12441db85db05b1))))) (q (q (q (q (w 0x99c5ed41f192ce 0x10c433c80d90d6a 0x79c38a8253107e 0x26dc0dd87010716) (w 0x274402181670eea 0xbe42f6404380e2 0x10e0218ba080e3 0x169c3cc83650c99)) (q (w 0x1f944f6854d04be 0x2434136842682cf 0x80e26d875e8377 0x27ec28f8bc10c99) (w 0xb6641f81bb06ca 0x152c2a184f90db6 0x1f944f6856d0a9a 0x134c381432182ce))) (q (q (w 0xc840b387e50b4e 0x152c2a6856d05b2 0x13e44f687e50a86 0xcd43cf849282cf) (w 0x26dc0b342d98546 0x8cc0ec41678086 0x59c12f87848467 0xd9440b43218086)) (q (w 0x153419086ff0376 0x1b9c02184f913da 0xff43a941bb82ce 0x147c190c4db0a5e) (w 0x6ec3e387851062 0x59c373804309f2 0x2f7c28b83208377 0x6ec3f287c70dce)))) (q (q (q (w 0x10e02184f902ce 0x27ec006835d0965 0x11a422c800b0012 0x6ee21886e482cf) (w 0xfea190c4ef0959 0x70c30d86170f96 0xcc424883b715a6 0xf4e19a821f044a)) (q (w 0x2d321fdc0cb084d 0x2edc021445d8196 0x16b437944938916 0x79a255c48b0086) (w 0xb062ca86e10582 0xac213854708b9 0x1f8412986d714d2 0xae36e85950db6))) (q (q (w 0x135c56982230c41 0xac15783350662 0x12440e186170582 0x1b8425585db076e) (w 0x124c08286e90dda 0x24dc2e3402b936e 0x80419940498092 0x70c02481f105f2)) (q (w 0x1bcc2ed83b70922 0x12637686e10b5a 0x122c021802b0cd6 0x10dc4d2402b8926) (w 0xbe401884d7099a 0x1064407833f0856 0xedc24881c30c4e 0x15dc2d686f3091e)))))) (q (q (q (q (q (w 0x1bb4370848b0086 0xae01584930dd2 0x70e4a589cf023d 0x39a0f8c61508a9) (w 0xac24580430b76 0x115602389f08583 0x75e50c80e103ad 0x21f2255c047126d)) (q (w 0x25943c14047808e 0x12ee30889a48967 0x11b406782df1265 0x14be26c802a89eb) (w 0x1a4a1e9c2af07a5 0x15e6015854d8862 0xccc17782f9058d 0x176c2488621044a))) (q (q (w 0x164e5008be9058f 0x7640d381810c45 0x3cc078828904ce 0x94c488811d0246) (w 0x13d438a82770aba 0x35c0f380cf05be 0x1a642368bdb17d2 0x19e406c86b50b26)) (q (w 0x1dbc160802b0af2 0x10c2d687750e7a 0xcd2015c52f0916 0xaa08ec2b3043e) (w 0x814289402b876e 0x14ec3c981238b2e 0x10ac0188a2c8567 0x1c942ff872a8063)))) (q (q (q (w 0x134c26d85bb09f2 0xac24580430926 0x185c31e82b28583 0x124e218875e85bf) (w 0x20c207ec41b01f9 0x1b74129827111da 0x125c07186db0fc2 0x2efc36e44978d4a)) (q (w 0x2a2c135883104ce 0x9ae27c8a0f0546 0x145c00e884703b1 0x15b44fd80890806) (w 0x4ec13585910ade 0x1284256836b141e 0x11141fc864f09f2 0x193424b848f0922))) (q (q (w 0x16b4379802b0716 0x6ec160848b0086 0x1c442ae8328803b 0xf4c0f387e30dfa) (w 0xcb432687590ebe 0x10c434a84db1432 0x122c02185ad0582 0x249200ec01d09b6)) (q (w 0x12441db8627071a 0x15dc135ca01091e 0x1b9437986ed1432 0x41424580430b5a) (w 0x1b021b5c01d0862 0x29b451881db0abe 0x79c388872f0b4e 0x12dc27c82c11402))))) (q (q (q (q (w 0x124c218864d0942 0x10c2d6836b09b6 0x76015801d0916 0xb0433580490d11) (w 0x1262458043003a 0xb1e1db8a01058d 0x1cd434a87590ebe 0x1a6c3bb82c686d7)) (q (w 0x12b42508be70e82 0x136c269836b06ca 0x10c2d682c10092 0x10e01584f90916) (w 0x33406782e1030d 0x12b42a584651462 0x11b42198365140a 0xac24584f90086))) (q (q (w 0x28fc3af401d803a 0xae5f384db0942 0x111429b85190d9d 0x16ec248848f07de) (w 0x12600b808c8087 0x195406289571639 0x159c3e786ab0d1e 0x28642bb864903e2)) (q (w 0x106416f42c1888a 0x1aa40ea86b6858f 0x203c10087f285bf 0x259417f82fb1056) (w 0xdae2dd8a4685c3 0x2d40d883010571 0xdac1da86f70e0e 0x12cc30b83a103ae)))) (q (q (q (w 0x15dc27c886b14c2 0xfbc1db84a51432 0x1124222849107e2 0x22429241b1891e) (w 0x4ec03488990456 0xdac3e1413b8a66 0x79c3af41d789f2 0x7421881d714c2)) (q (w 0x124c50082e083af 0xedc2488a1914c2 0x9a115c48f088a 0x9e11586b1156e) (w 0x1c92115c0fb0e51 0x1c4215cc6fd01f6 0xb8637e87e314ee 0x1ac21dac0e10e8d))) (q (q (w 0x37c33843d38862 0x2cc05585ce8893 0xb5e2dd82d6892f 0x15dc399896b0bd5) (w 0xd941ce44f5803a 0xb744ed88308a5f 0x190216ec55b04a6 0xbe42894567810a)) (q (w 0xf5a289c80f067e 0xf5e16985d90b76 0x1f322b6c31b0ff5 0x84440c456f89a2) (w 0x1ac427c88ff00de 0x15bc07186b51762 0x1344266801d1592 0x1014454456f8b76))))))) (q (q (q (q (q (q (w 0xd941b58813168a 0x2ff433a8baf09f2 0x12dc2bb85bb0ade 0x15be00e84d1099a) (w 0x13442b787c30ce1 0x5b62d8816c8adf 0x1ada2bcc0d70cf5 0x10c2d4459381c6)) (q (w 0x15e412085bb1592 0x1f0a021c56f003a 0x740d985978cfe 0x1ca40d882c08367) (w 0x1cb400e84d707f2 0xedc2478a0101c6 0x1ccc3e1849107de 0x10c395870d0366))) (q (q (w 0x1632021c56f0af2 0x116457741b189ea 0xdac40984050e7e 0x2fdc3d386fd015e) (w 0x16ec26884cd0aee 0x14dc286833e8367 0xedc28483ef03e2 0x28042598491091e)) (q (w 0x16ec0d881b30583 0xc00e85770482 0x10c50c84d101d2 0x37c38b41b182da) (w 0x3a400181b10367 0x10e02188770086 0x3840728adb0669 0x262c3f482a30496)))) (q (q (q (w 0x2864247844514c2 0x30120d8c4cd096e 0x13d625b84b38862 0x298446b844505b1) (w 0xb662d6856b09f2 0x2ff22b7c04309ea 0x12dc021856f05b2 0x10c16c84b28adf)) (q (w 0x8640af853685b3 0x14540b082e90666 0x58602185ad05b2 0x15e216cc46d11a1) (w 0x1fa20b0c56f02c2 0x134425b844303ce 0x10c40eb87108adf 0x124424783ef088a))) (q (q (w 0x75e26880430ade 0x75c33781e70d05 0x75e0b0804309a2 0x1df4602838b03cd) (w 0x10c448b456f8e2e 0x169e12580510b1b 0x15bc2d384311235 0x10c0eb857902c2)) (q (w 0x12441c687f88adf 0x1c5c3be81e705ea 0x11b41f18a3083cf 0x29c15182af0d42) (w 0x92c3ee805104c2 0x14600e84a116aa 0xedc1c682c70855 0x1c7c3888a010922))))) (q (q (q (q (w 0x283c0b280510e32 0x15bc27c81e70862 0x15e40b080431432 0x1dc4381405183ae) (w 0x10c02886f50e16 0x6c2028c1d702c2 0x586021801d0356 0x2bbc5ea85451001)) (q (w 0x11b422c8afd095a 0x1bf456188d706ca 0x271c0b08bf70f4e 0x15dc2ca856b0b5a) (w 0xc021832d003a 0x1344266805101d2 0x106425c833e8087 0xedc28481f102c3))) (q (q (w 0x1c7c0d8ca01091e 0x28642bb80df0e32 0x10e02184d100a2 0x14402180df0de9) (w 0x14407480030366 0x10e11586788007 0x28f433882d311b9 0x10e021886b02fa)) (q (w 0x19d4028c3651409 0x19e20d9c86b02fa 0x12dc00e81b30966 0x20b20d9c4d1099a) (w 0x15145ad851b07ba 0x28f453088d702ce 0x75e2d6856b02fa 0x6ca115c0df0e29)))) (q (q (q (w 0x1420d9c00301be 0x6cc3f4871102fa 0xc00e84b709a2 0x19ec07d872a80a3) (w 0xae615c86748367 0x2302163c0cb17fd 0xae4163867105ae 0x122c02184d70366)) (q (w 0x144001825f003a 0x1c3416b820e8087 0xc00e804301be 0x16b423385928087) (w 0x199c16389188367 0x75c0d98b4701c6 0x245a0d9c25f003a 0x1dc434141d78ee2))) (q (q (w 0x2b0400e81d7058e 0xc00e81b303ce 0x246a0d9c04300a2 0x19bc38b886b058e) (w 0x144001801d0366 0x1c5c06c8bfa8367 0x14400181b301be 0xacc289803083af)) (q (w 0xedc06e84370c7a 0x280426b848f0922 0x79c560871483cf 0x1c6438b81d70e3e) (w 0x14402181b301be 0xe0018a19003a 0x14c2021c4a90e55 0x23fc1bd81ad0a4a)))))) (q (q (q (q (q (w 0x9042dd816d032e 0x3014021806f1032 0x1052028c003003a 0x14c41ef873f08d2) (w 0x9042dd836b0eda 0x134439241ad89f2 0x10c40d681b38e56 0xc00e848b00a2)) (q (w 0x110c50c82c080a3 0x9042dd816d17ee 0x10c5fe838b07ae 0xc00e8577180a) (w 0x20ec057404380a2 0x5b62dd8b2d0502 0x7c20d6c9b714c1 0x280424783b70a12))) (q (q (w 0x6b40d8873283af 0x1cb439586f70ce2 0x15142a9816d0e42 0xd9457e8587095a) (w 0x10c27c84330716 0x74245857700a2 0x10c459840438006 0x20fc1168c1e80a3)) (q (w 0x14459780d682db 0x10e00e80030086 0xd6a028c353100d 0x300448941ad8012) (w 0x163a0d8c595132e 0x15ac00181b1136e 0x2c444541b18b5a 0x2fdc001855b0362)))) (q (q (q (w 0x6c602184b317fa 0xcfc0b082f90975 0x12441db81d7101e 0x28044b28a19091e) (w 0x15dc5fb81b10886 0x12cc5fe8c050716 0x10842c741b18086 0x16b416e86c511d6)) (q (w 0x23ca0ebc2530ad6 0x2945d2880b024e 0xc6a093c2530182 0x188c3fd805d13fe) (w 0x245458a815b024e 0x2e92093c54706e2 0x24540cb819d12f2 0x56c093828482b7))) (q (q (w 0x79a093c2530d6a 0x49c26687410eee 0x6c40eb844301b2 0x301425184b317fa) (w 0xcb4001801d0916 0x7bc5ea41278086 0x11b4171850102ce 0x16b45308aff0f92)) (q (w 0x1df20adc4f90ab6 0x4ec1e241678552 0xb7c10c849107de 0x1c0c15788bd066a) (w 0x259c0b087fe8277 0x1d6415783350402 0x280409d84d105c2 0x9aa09dc1671432))))) (q (q (q (q (w 0x28642bb84d10eee 0x1a54236802682c3 0x13e413c813b02c2 0xcb4093815b02ce) (w 0x122c00e80030086 0x1c0c26886fc804f 0x77428687de8277 0x804569860b0a66)) (q (w 0xe8430b83ef0432 0x12441db83350662 0xabc45e85db1402 0x19d20adc9651432) (w 0x6c633d816189a2 0x9e24580270865 0x1404006800b06b9 0x29843e489c708b2))) (q (q (w 0x9a20ebc4f90b5a 0x1a0c38580b1055e 0x1a9c18d8bf283cf 0x56c0f8c66d01b2) (w 0x2e2a0adc16503ce 0x152c2328591014e 0x7c424588d903cf 0x12b40b281d702b6)) (q (w 0x10c45b68afd140a 0x10c001802706ca 0x9e00e812709f2 0x20c458b81970371) (w 0x9c0be8b210596 0x9e001801d024e 0x35c21881d5122d 0x7400180271656)))) (q (q (q (w 0x740018027165e 0xc00e802700a2 0x17043a285ca8007 0x93c06e81730bc6) (w 0x175413481ff049a 0x2c419a833104c6 0x2c0c075401d855e 0xabc058801d004f)) (q (w 0x10e0018bde803b 0x10c028c42d0c99 0x49e5cb86de8087 0x1a0a0adc41b10cd) (w 0xc3e841d58fce 0x7c62168c0483af 0x34433941d783ae 0x19042b686bc841f))) (q (q (w 0x11844088b5c84d7 0x10c433b42a98b72 0xc26882a90ea6 0x1fb2159c1d70086) (w 0x2b64120836b14aa 0x79a15cc72709f2 0x1bfc00e869708da 0x12b4502816502fa)) (q (w 0x1d4c27c82b906ca 0x12940d5800309a2 0xb061268c0c83cf 0x75c15982a903cd) (w 0x11e452241e78086 0x10c15481d68567 0x10e00181e70ec6 0x1304261803d0709)))))))) (q (q (q (q (q (q (q (w 0x79e06f871283af 0x1ef433b80d7165e 0xaa602180031742 0x21d42e642c7885e) (w 0xffc49340a98152 0x1184363883f02da 0x157425f416d8b72 0xb1c06b42cb833e)) (q (w 0xaa4021816d0086 0x5b6154842d13a2 0x1b9a046c0a30119 0xc3a9800309b6) (w 0xc15c816c8553 0x148407e88548573 0x2c9448785ab0b0a 0x15ac2508505095e))) (q (q (w 0x3f618f81d30ab2 0xabc34b813f05b1 0x1acc07e816504c2 0x10c1ca824b01c6) (w 0x3f60e9800302da 0x2e3c07e8c0b0e25 0xc06b86ff00a6 0x10c0b684a116aa)) (q (w 0x5b415482b91582 0x64402140038086 0x13e41088bf080a7 0x20c42dc84a116ba) (w 0x14c230816d0086 0xc2308a5f0006 0x5b40218a7502da 0x10e06f87108007)))) (q (q (q (w 0x14e2b482fd0b35 0xecc26081d103b1 0x294c2a585710ae6 0xc4c2da851511f2) (w 0x4fe06888e881fb 0x5b638289e10e59 0x2b520c8c4ef13c1 0xcc04741d38b7e)) (q (w 0x23e09685e107d2 0x130c260803d0351 0x150c2a482a08423 0x23ec16189ba8553) (w 0xa2215cc8e51176 0x11cc56f42c7807a 0x56e22d815a85af 0x17ca16cc2bd14ad))) (q (q (w 0x264216ec3d912b2 0x148a16fc9b1007a 0x237c43d42e18576 0x3e417342e3830a) (w 0xb9a07cca9301e2 0x111c1d042998532 0xcfe247831f876e 0x1814183856112e2)) (q (w 0x1882183c5f90bde 0x84c40a421d843a 0xdae0e681a5093e 0x12d20e9c14503a5) (w 0x98c0b2853d0322 0x1cea0c8c2b104d2 0x67c0de86cb00ca 0x21945b143719652))))) (q (q (q (q (w 0xe361dd895486f7 0x2d2a1cac4450b05 0xd321e2c0b30156 0x109a1ecc347100a) (w 0xf7e222844f137e 0xa540e6831705cd 0xf8e05585c4862f 0x2512210c0590135)) (q (w 0x59a200c4010816 0x2c440b28443146a 0x113c15e858309de 0x129c50787748817) (w 0x160c0b284ef0816 0x102e22782bd1622 0x12b221bc13710e1 0x37c341445989f6))) (q (q (w 0x11ac22d800888c3 0x7940f0833488cf 0x1fc40ce864083cb 0x11b6250873688d3) (w 0x11ce05882bd04d1 0x24f221fc43f0205 0x90421b834301b2 0x1c2c23986a104f2)) (q (w 0x127e0b280030f0e 0x127c0f78b511161 0x1e1c38584730d42 0x15f224fc1650006) (w 0x14f405384650642 0x9a40c48a89088a 0xa8c0f78b1104c2 0x59400187870e16)))) (q (q (q (w 0x118c247876a8313 0xa4190c11f088a 0xc82259c025030e 0x1e1c23986a1086e) (w 0x1bca190c1650006 0x100424044b98f82 0x4a404e844107ba 0x1af449e80850262)) (q (w 0x190425c866301b2 0xc840538029017e 0x62421b84b303d2 0x11cc350849f004a) (w 0xc3c381650e16 0x23c45f3418984f2 0x3640c48279127a 0x9fc43284688643))) (q (q (w 0x5d40bd8b2d1016 0x121a0c4c1890642 0xe3a190c519072e 0xa8c1ca41898312) (w 0x92c527438f9542 0xe5e0be8916872b 0x9ae06080d904d5 0xa8c2218abf0595)) (q (w 0x5d40bd826b128e 0x100625287330e16 0xcc40ff8b4b0bed 0x9a40598437866a) (w 0x1004158824f049a 0x5943a787830de6 0x136439980030f0e 0x624001878709e6)))))) (q (q (q (q (q (w 0xaa200c0df0e3e 0x1dd4277802b8356 0x79421b44418802 0x93c12682690166) (w 0x1bcc0be870b0562 0x1e0c20087750882 0xc3c381650e9e 0x1a82200c1890e66)) (q (w 0xadc38584419342 0x10042be89e10546 0x1ccc00187870a7a 0x100606f871f0312) (w 0x1c7c15182b70881 0x1004527870b01be 0x1ccc001878702ca 0x2adc4e644418312))) (q (q (w 0x1ccc220833488d3 0xac36644418312 0x1bca015c4ef0de6 0x1004527870b072e) (w 0x1ccc001878702ca 0xe5e3af84db0312 0x224c0318567013d 0x120606c86bd026a)) (q (w 0x1202234c25308d1 0x1044031864100b2 0x37c38f8893072e 0x89433181350432) (w 0x62439984410de6 0x11a4438439790e2 0x1004527870b072e 0x1ccc001878702ca)))) (q (q (q (w 0xe5e06f871f0312 0x87c0e5802b09d5 0xcc40ff87830de6 0xc3c380d9056e) (w 0xa6614c8a928057 0x1fec1358641128e 0xba4015817502f6 0xe5c35082b70662)) (q (w 0x1004527870b0882 0x62439980df0e3e 0xae001878702ca 0x5ec4a380f90c81) (w 0xc38581d502ea 0x7942be40f98056 0x293c126853d0396 0x5943c1812101f2))) (q (q (w 0x1fec19a81ff065a 0x1e1c19882e90e3e 0x1e2c38740f98006 0x1df40f083bb0896) (w 0x14fc599857d0afe 0x1d3c3c182490a7a 0x1eac14c86408313 0x1c2c129817502f6)) (q (w 0x1af44bb8189149e 0x59438f87fb01f2 0x414196802b0d06 0xcd419881ff05d2) (w 0x3e60018787056e 0xe54385817d0b19 0x1e1c015868302ca 0x1daa07cc0f90006))))) (q (q (q (q (w 0xc3c3842d113e 0x3e607c86f30406 0x1a403582030de5 0x1bcc26d849280d7) (w 0x10bc4f3876a8313 0x624037875f03ab 0x124a035c06b0cc6 0x756015868303aa)) (q (w 0x754331814701dd 0x3e4350806b018a 0x3ba035c02b0d06 0x62434140f9818a) (w 0x227408f41898056 0x10bc34141d5822e 0x279c33142038056 0x10c43af80ef00d2))) (q (q (w 0x102c35080c50292 0x80c3b580fb0e16 0xac34180030f0e 0xae0c4806b0e66) (w 0x208c32582071319 0x16cc4ad406b810a 0x80e2818b728313 0x9ae1d183ad08e1)) (q (w 0x2722048c2150121 0x1b6a10ac079081a 0x22c41a4429989a6 0x5244948b76872f) (w 0x100644f868a875b 0x2bba205c0df0cd9 0x8c44584441881a 0x213c09b84699176)))) (q (q (q (w 0x270c467842a8903 0x12ce20289f4893f 0x8c611888ff1351 0x1f5212ec25d0149) (w 0x13ec50844b9820a 0x109a25fc9fb0977 0x299c0c384450052 0x12c438484ef09fa)) (q (w 0x12dc25285af1422 0xfac04844f38942 0xfae0bf88248123 0xe12280c2a30afd) (w 0x1682282c9b105be 0xbd42cc45098b6a 0x144e27e8a1085eb 0x8c2291c2fb0b39))) (q (q (w 0x22457742318b76 0x48e091859a8a63 0x14cc29c85b50a49 0x1741c0852e8a4b) (w 0x71414689bc8a5f 0x16fc56b45438ac2 0x3340804567848a 0x1c3c15a83048203)) (q (w 0x166c4e18205051a 0xa3630b86090ac2 0xd0a2b5c45b16e9 0x2724458456d9162) (w 0x50408080791202 0x15be5f984ac8203 0x12422b9c5b512d9 0x2cc1f1458587e2))))))) (q (q (q (q (q (q (w 0xa540f5860687c7 0x2cc00a87dc852b 0x101c210458790fa 0xe141f089b8880f) (w 0xdb403a83ca8843 0xbdc17685ca80eb 0x15741c1876685db 0x10f450f8af685ef)) (q (w 0x224425684270792 0x15741b2841d0182 0x128417b83690c76 0xa6c060894685ef) (w 0x12842ae841d0aae 0x30413a429b84a6 0x60c25781f70793 0x94c25081a503b2))) (q (q (w 0x94c142429b8536 0x2a14dc55d0536 0x155c20d89fb08b2 0x12f41c28289053e) (w 0xecc50681d904a6 0xa7e28b855d0942 0x61431584db0c3d 0x21ec1ab43b3834e)) (q (w 0x2a3c1d944598962 0xa7c26381a708b2 0xa7e2ae84a10536 0x69c1ac818508b1) (w 0xa6c25084c30982 0x270c17b429b8aba 0x28cc01584ad09f2 0x143414f851506ca)))) (q (q (q (w 0x216214dc4a10536 0xa7e59688650306 0x94c43488570651 0xca64fd84ac85ef) (w 0x15ba1d9c0250795 0x117c580445986ca 0x964402445788ae 0x267c13f81bf097b)) (q (w 0x83a1b8c37100de 0x894424420f8182 0x144e1b28512844b 0xdc228bc4d90d31) (w 0x2c40754371833e 0x5360a686688adf 0x123c24884470fb5 0x8144e1458f876e))) (q (q (w 0x16d43e242058f1a 0x83e065820e8b23 0xb8a137c2cf04dd 0x15c416b42e381a2) (w 0xa7e187829e85af 0x3f2057c5bb015d 0x138429440fd8ab6 0xae62df82b88a53)) (q (w 0x8720e6c1cd124d 0x33c0e141c7838e 0x71e0e387f28387 0xa3210ec94d05b9) (w 0x1eb43ae428d92ca 0x1dec266877285bb 0x2cb43ec8a8c8b27 0xb2e0cf82cb0612))))) (q (q (q (q (w 0x1c5a184c40f0311 0x47a2ccc71109a2 0x9601281d503de 0x5f4563885b09cd) (w 0x2daa0eac4a1141a 0x5b20f7c4fb0766 0xd8c25d416d89be 0x16cc2b887a086c7)) (q (w 0x12ee269877a8767 0x2a421c3c31d070d 0x2762273c6830c1a 0x1364378459d856a) (w 0x81c26145a78ee6 0x16b62ac854b09da 0x16be34a84d10d35 0x16c63ae84db0de1))) (q (q (w 0x16e6388829b0df9 0x136c36e829b0db5 0x18fc09145b98b72 0x78c41a45c59012) (w 0xf2a2e3c2bb146e 0x1e9203fc07f0a06 0x31c13b4503857a 0x101e03c8406818f)) (q (w 0x7621e8c3d11385 0x2fcc40585d994e2 0x178e15883348bbf 0x17662a982590bb1) (w 0x17ae14182590bbd 0x1efa2f6c0030de1 0x1f640dc45ff8a9e 0x702303c17d158e)))) (q (q (q (w 0xe144e0460982fe 0x15c423e85a4870b 0x184621780fa8b4b 0x18442188743123d) (w 0x29ec262891e8c23 0x6543ee44c58b62 0x16d44ad4195906a 0x1c745e486ba8c2b)) (q (w 0x169c28980df01b2 0x1bc42d884d30ef6 0x169e2d884310d02 0x2a822d8c0df0d01) (w 0x1b54557461b88b6 0x18442d346279542 0x91e10482468c23 0x10c406584c501dd))) (q (q (w 0x38c35d44c58266 0x13160658611098a 0x1176262845d0e39 0x10c422e855d05b9) (w 0x1eb222ec4c50e3a 0x273422e831d11de 0x94c43484310eba 0x184406584c50e3a)) (q (w 0x1154075445d8196 0x67c490828888ab 0x67453944c58ab6 0x1c0400886e30bb2) (w 0x1c0c06e84cd0b9e 0xbc437a8893098a 0x1c3c19981fb05d2 0x35437c8705038e)))))) (q (q (q (q (q (w 0x18cc4eb8bf48c23 0xa9c58b84eb09de 0x18842ce86110516 0x111c227868b0db6) (w 0xe84382844d0df2 0x113422386f90e0a 0x18461f780030e12 0x2bbc5fb84fb08b1)) (q (w 0x13142488611079a 0x56c18a83250cda 0x113c34586f50db6 0x116637e80030e12) (w 0x8ca262c42d0275 0x79451b4233847a 0xc1c223828d047b 0x25c43c6848f076e))) (q (q (w 0x158406c8973040a 0x18f42b08122860f 0x1be438289710c2e 0x11342238561096e) (w 0x123c07480d70e12 0x14344e146118e16 0x35c384819f0f36 0x15740cf8b4f01d2)) (q (w 0x18fe07480d70e12 0x1b6a325c0771119 0x1bfc1e1863f09b6 0x16e21e1c70b0c22) (w 0x10c42dc46118a26 0x19b40d582791756 0x176448e45b98786 0x1b6c1b8899f06d6)))) (q (q (q (w 0xdae1e1866d0b72 0x165425b89210ddd 0x2ea41b8c19f06d6 0x764276883c8787) (w 0xdcc55c86110b73 0xdac13c89b10392 0xdc41e187010942 0x4ea1b8c4c506d7)) (q (w 0x10c409d43c386d6 0xc1c262c66d06d6 0x1c2438286f904f2 0xdc437f43078006) (w 0x1162183c3070bb3 0x1c0c13c848f09a6 0x1bfc26280d90d4e 0x1344183870b06d6))) (q (q (w 0x1c0a183c36b0e06 0xc1a22cc36b09a2 0xee42bd430786e2 0x19b21b8c44d091a) (w 0xee61e180d90862 0x1a2c001889f0e11 0x1bdc1dc86a7026e 0x104447343c3860e)) (q (w 0x1ff414c44c5848a 0xdac38180110dc6 0x1a2c44983070dee 0xa660018709089e) (w 0x101432884070201 0x56c36d8aef0f82 0x1c2c2ad83991326 0x10ac1e6853b1596))))) (q (q (q (q (w 0x173c1a880050742 0x1c1406e80d50532 0x1bdc1b587030df2 0x113422283c3060e) (w 0x10c4336868b088e 0x1c2422783b90d4e 0x123c22c86fd0006 0x4060338608800b)) (q (w 0x172a002c0050bb1 0x38c37a429985e2 0x11f44be42f1800a 0x2bbc353820d0ae2) (w 0x2b9c51082f10352 0x128426c80050e16 0x28cc0c3800706c6 0x1bf426987030a26))) (q (q (w 0xbc65d586db09b6 0x13cc2a38417093d 0x1bf41b284a105e2 0x134c26d8bab0e06) (w 0xbc636d80030e12 0xc1e002840b0de9 0xdae1c58351862a 0x217a1ccc4030881)) (q (w 0x14343d78533088e 0x16f42b083011386 0x1c141f783f507e2 0x28ec37b82410df2) (w 0x1bd4001870909a2 0xbc437e86ff000a 0x4ea1dcc36b0276 0xdac00286f50b7a)))) (q (q (q (w 0xfc622387ae8787 0x90452181cd1161 0x1ebc34583cd060e 0xdc44e18447089e) (w 0xc0c18086a7091a 0x128453883b90786 0x1bdc48e813b09a2 0xc38485611476)) (q (w 0x1be4382836b0dfa 0xbc437f80050dea 0x27c03c85308277 0x4cc12180690142) (w 0xfbc1fc8651039b 0xc5424882f10dfe 0xc1c09d870b02b6 0x1c2437f844f0d16))) (q (q (w 0x38c35343038006 0xc0e00286f50606 0xbc40ad83990399 0x1944200813b0e16) (w 0x1bd407186a7158a 0x1bfc0018709000a 0x10bc1a88303060e 0x22cc4dd4005860e)) (q (w 0x4ee12082d30462 0x13720e6c7e51269 0xbfc1db849103be 0x22d42918201101e) (w 0x120efc2fb0666 0x11dc59f4201879e 0x15cc47089e28463 0x145447c89b105be))))))))) (q (q (q (q (q (q (q (q (w 0x1454250821085e3 0x219400242118ab2 0xc0e169800485f7 0xd431d80c1105d) (w 0x1f6417186070382 0xb8e001817d158e 0x21941bd87f112fd 0x29fc0cd8320860f)) (q (w 0x247c12084e3060e 0xb8e00182e30b26 0x2832183c0c112fd 0xbf414943158942) (w 0x141a128c56904a2 0xa4e16988db0846 0xbda190c5150779 0x38405b42f78a8e))) (q (q (w 0x5c0b985e90bba 0x106c14b80a48667 0x21436181d90c46 0xa5e0948089010e) (w 0xd460ad847f0d85 0xdae23a84790d85 0x1e403b8135052d 0x44e086811300e6)) (q (w 0xa5e0018a3b0ee5 0x2c2439487150eea 0x1dc089830b0636 0x26604c83ec8227) (w 0x262087c10f0255 0xf6c04f4099806e 0x84c1048099007e 0x3d40058131041a)))) (q (q (q (w 0x43c0d781190c46 0x44c0398079026a 0x824035403f810e 0x116c44d406b826a) (w 0x19e445f822a8133 0x25e02a8097006a 0x21c04b806b013d 0xf741f3836b06a2)) (q (w 0x4d408980990d86 0x1c52035c03f00f2 0x188c4498097852e 0xfc1a8877500d6) (w 0x4ba01fc07300f2 0x25a035cb0908fe 0x1ac3ba81290636 0x1dc01f81d901e6))) (q (q (w 0x44c04c86c30112 0xd0a01fc079026a 0xc2c0898135048a 0xfe03b803f0e52) (w 0x21408581350251 0x1cc01f80bf0c46 0x1ac18d822a80d7 0x1dc01f80c50cf2)) (q (w 0x4344fe88b0807f 0x56c361406b826a 0x1dcc3d1877508d6 0x45c15182cd088a) (w 0x22404380bf022a 0x21e078803f026a 0x2741df83dd0d85 0x45408b82950876))))) (q (q (q (q (w 0x4d4043812b017e 0x1b0a043c0f1007e 0x224096843b08d6 0x25e09a80f10252) (w 0x4d404b80bf022d 0xfe04380f1007e 0xc2043c2bf0009 0x11a44274031875e)) (q (w 0x3d657d8606812f 0x140c15e844f1109 0x43600a85d28217 0x4a2087cbcb0741) (w 0x2792089c12d07d2 0x28dc0b585c10776 0x11cc06e897b14de 0x46600280b1057a))) (q (q (w 0x462095c23b0405 0x5a40028503049e 0x238c002411988e6 0x4be01a827e825b) (w 0x193412089f51809 0x2f0a0b4c4090b7e 0x126c24489930a0a 0x10241d383a30b7e)) (q (w 0x36433a420388be 0x1ac40b4820302a6 0x16fc122853682d3 0x15bc4c286948407) (w 0x270c2868203009e 0x1423d86750ebe 0x1b94471849b085e 0x16fc0b481d3028a)))) (q (q (q (w 0x117c20480030eba 0x222433a4169885a 0x1d7a101c153028a 0x82617483130f1a) (w 0x2ed208cc1190d29 0x8ae2df82d71452 0x13c2b78b7d0d29 0x11d4372849b0826)) (q (w 0x16fc471800503a6 0xffc159404f8cea 0x16fc231804f176a 0x1ac40e986e50232) (w 0x824115875f01b2 0xc3ae87350cea 0x5a410188e3000a 0x122c3dd842d0b7e))) (q (q (w 0x4662b08500809f 0xc445e4823b0685 0x69c104827e82d3 0x5a421f41d38c56) (w 0x1ec16a8115023e 0x27e434a858b039e 0x1d743af804f0ea6 0x1a5203dc0c913de)) (q (w 0x1ec00289a3113e 0x1d74027875303a6 0x824141407b93de 0x15742da807b04b6) (w 0x1d7a03dc9ef0eba 0xa8c22780fd0f46 0x1ec42088c30d2a 0x13c3a989ef0eba)))))) (q (q (q (q (q (w 0xc44f875c80f7 0x1ec064c1490d2a 0x1d4a03dc04f0ea6 0x1ec32640c98192) (w 0x1a5416285de82d3 0xd0c602848f089e 0x26044f7875d0482 0x5a44c9875f0ac2)) (q (w 0x1ec06489ef0eba 0x1203dc04f0ea6 0xb4c0e640c99346 0x10ca0b4c5bb07ae) (w 0x1c3a03dc04f00f6 0x78c13441cd92e2 0x74e15d8a37039f 0x2c8207ec0fd0c99))) (q (q (w 0x4dc4a440f581ea 0xaa4143420385a2 0xc4416882031376 0x80c237869a8407) (w 0x145c34442038536 0x144d1848f089e 0x26fc559837a8413 0x150c182422b8ffa)) (q (w 0x8ac10182088477 0x80e002848f089e 0x1a12104c05d1671 0x113c10189a301b2) (w 0x169a101c005091e 0x80e002820305c6 0x2ff2115c45d0d01 0x2f82127cbe30596)))) (q (q (q (w 0x93c002829b01ea 0x60406340f5800a 0x1ec21880f48303 0x111455040f58406) (w 0x162c5598bde8407 0x2f7a127c2cf10ca 0x15743f886c90412 0x94c13787788413)) (q (w 0x824143829f1742 0x3d4127892f049e 0x14129807b009e 0x55c208868681eb) (w 0x266c088818b14d6 0x4ec0b4892f015e 0xb4c4af89430526 0x94c07a85bb07ae))) (q (q (w 0x1ee03d804f000a 0xc12057c44d0da1 0x7e207ac5ef0c0a 0x4463c884af03ee) (w 0x4ee0388b0f06bd 0x5a613180ab10a1 0x27820c5c1c90b71 0x3740b841c98a7a)) (q (w 0x82615a85f883f3 0x23ba127c1c904c5 0x35c3ae426f861e 0xa5e12b83c88527) (w 0x290214fc2bd0ea1 0x5c2e642a98562 0x98c5938af101ca 0x286441c80e104c2))))) (q (q (q (q (w 0x148451342b38496 0x32e0658004857f 0x6b2067c0cf0009 0xd4c1c241ad8016) (w 0x15f2162c4a1000e 0xa62165c2bb167a 0xb44002429985d6 0x21442788862859b)) (q (w 0x2b405a80e50b92 0x15fc52085830ac6 0x2b612582bd153a 0xaf405681630afd) (w 0x58e44f85ec815b 0x25a168c3df0009 0x38c35281370b6a 0x25e37981630d12))) (q (q (w 0x2f6a0b1c0fd0db9 0x10141e3836103de 0x268c2c8815b1602 0xc378844f0d12) (w 0x7be36e844502c6 0x7bc169c0d90d49 0x2f420b1c1630442 0x58c24741ef88fe)) (q (w 0xb5e23f88f682c7 0x25e379809702c5 0x2644108820d05e1 0x16dc32689d101fa) (w 0x10b437980970dce 0x88204bc0970dce 0x1e5414640fd81b2 0x123c37341638f1a)))) (q (q (q (w 0x25c2146c42d0443 0x10b437380970ac2 0x15ac16a808085c7 0xb561d381370132) (w 0x48c26680df0475 0x1584196878d040a 0x18bc218866b012e 0x17d42f886050c6e)) (q (w 0xa34223844d05c6 0x10b437386ed0dc2 0x2b4a07ec5ed01fa 0x2624580423b847a) (w 0x1e409a809a847b 0x12441f780950c9e 0x25602080d90d4a 0x26e51785a51601))) (q (q (w 0xb2a12bc2570009 0x21430f428d8a7e 0x7ac0fb888300ea 0x3c407988b105ca) (w 0x1e408b811f03fa 0x46c14a812880eb 0x21404e823301e6 0x1d406680bf0c3e)) (q (w 0x2df203ac0791392 0x364352831108ea 0x2c42ea4079829e 0x27840ee8b0c810b) (w 0x45e15681e5066a 0x1208dc1750009 0x9cc002411f8f2e 0x7ae143800482eb))))))) (q (q (q (q (q (q (w 0x120fec2710009 0xb3c00242718586 0x9d613a800484e7 0x1213bc2770009) (w 0x30400240bb8176 0x34606880048183 0x120bdc17b0009 0x954002425384a6)) (q (w 0xa1e164800484ab 0x120bec17d0009 0x61400241838306 0x61e12f8186830b) (w 0x120c6c25f0319 0xb6c002426d84da 0xb2647a80048587 0x12167c8690009))) (q (q (w 0x237c00242db91ba 0xb96459800485c7 0x12178c82f0009 0x14ac002430f939a) (w 0xd4e2e8800486a3 0x121afc25f1455 0x20dc002436b94ee 0xe163eb800486f7)) (q (w 0x121ccca790009 0x3ec00243a78daa 0xee64d3800481f7 0x121dec8af0009) (w 0x23c400243bf969a 0xf263f580048787 0x121e7c80d0009 0x24e400243d79406)))) (q (q (q (w 0xf7e590800487bb 0x121f3c5750009 0x2f400240c38186 0xda61b48004817b) (w 0x15e21f4c7ab0009 0x70c00243f584be 0xae615c80048387 0x1206bc25f01ad)) (q (w 0x1fc400243fb87f6 0xa6e14d80048803 0x5b2012c25f0049 0x754002416d84be) (w 0x101e506800483ab 0x12107c20f0009 0x1174002413f827e 0x31e06380048813))) (q (q (w 0x12205caad0009 0xbdc002422b8456 0xa5e14b800485ef 0x120c0c1810009) (w 0x97c1494307860e 0x1618a80048527 0x15ba03ac25f00e9 0xf04603425f809a)) (q (w 0x2b424643158986 0x2864227857f09ca 0xa8c13a40ad857a 0xb0c45683dc887f) (w 0x95414382748883 0x8261538208850f 0x1722084c1090f81 0xbbc2f980dd01aa))))) (q (q (q (q (w 0xcc408e80710956 0x47609c833680e3 0x218a0a8c1510401 0x5d222cc5c9076e) (w 0xeec27b445d8a92 0xac42bf89e108bf 0x11be0be84b488d3 0x117a23ac2570c31)) (q (w 0x7145118abd02d6 0x7162da853682d7 0x15f215cc1450571 0x113c443445f8a7a) (w 0x9040c34479857a 0x2dac259812b0052 0xff4297412b8b6a 0x10740d6835f06b6))) (q (q (w 0x162438b435f86ca 0x126e067861a8913 0x80e58880a70405 0x127e1b282b10322) (w 0x6b2101c20304d1 0x1c4a255c41d0836 0x59436487dd033a 0x90440c81c10202)) (q (w 0x1a5a080c1910e4e 0x29c0588aa108b6 0x404259c4310cee 0x1da442a839b06ca) (w 0xff4255815f0006 0x70226ec42d080a 0x13740be846f0a5a 0x1c4a26ec39b06ca)))) (q (q (q (w 0x89439380df00f6 0x126e24d8696844b 0x196c42a838b044a 0x1b9c00187690822) (w 0xff4255815f0cee 0x896218842d080a 0x12c11284b301d5 0x215421886770dce)) (q (w 0x12ac0af84110cb6 0x12e216840507fa 0x89622d80bf1541 0x90423981650381) (w 0xd9425981910e4e 0x138e21684310cee 0x30414b84ef071d 0xd94271817d08de))) (q (q (w 0x1a5c1cd80030ed2 0x215402584dd044a 0x10141fe84ab02be 0x174080404b885a) (w 0x89455080cd0d92 0xc3b484b308b6 0x15f2080c42d06ca 0x11cc29e816513e6)) (q (w 0x40434b82bd0a06 0x1da4218867706ca 0x2122080c42d0006 0xf439381bf0432) (w 0x1b2402e839d079e 0xd9455083b90182 0x10fc2c1403d885a 0x12c01e84450846)))))) (q (q (q (q (q (w 0x13bc21680030ed2 0x20942a9836508de 0x40424d810102fa 0x33c1eb403d885a) (w 0x1744ba410186ca 0xee406083ab02bf 0x2154080826b1542 0x12c1b2817d16d6)) (q (w 0x40601e842d0006 0x8963b48a370ed5 0x90411285b50c19 0x1a5c15e801d0e4e) (w 0x1da42188677094a 0x8960d5842d0006 0x89406680bf0755 0x8961b2804b02be))) (q (q (w 0x71639382410389 0x299c3b5851b1616 0x13bc1128aa1088a 0xd945b584b510aa) (w 0xf400187690096 0x712112c42d0202 0x1da4025851b093e 0x59421681010006)) (q (w 0xa8435941c5844a 0x240c06c81d905d2 0x152c2a9850d0a3e 0x299c27784ad0a66) (w 0x90405f8aa1088a 0x11cc15187270d2e 0x1da43b58203093e 0x19dc0808afd0006)))) (q (q (q (w 0xeac0b28431085a 0x5fc1b2804b02be 0x79a0afc1c5044a 0x1c9c12085251556) (w 0x13ec2a28553093e 0x57c42a88fd06c6 0xf4080822502ca 0x1da421886770096)) (q (w 0x5f201ec42d0006 0x209447e83eb06be 0xf601e85510836 0x23f40d68a1f17bd) (w 0x151c2a8841d0836 0x2f72080c42d007a 0x61c010839d06fe 0x1b9c025836509fa))) (q (q (w 0x2f7a0afc42d007a 0xf41b2815f1422 0xd8c5ee415f885a 0x6b6216803d0dce) (w 0x716216803d17bd 0x10f453385090ed5 0xa455084450876 0x284428984ef030e)) (q (w 0x57c0d68855038a 0xd940b2849f0e4e 0x10b401e80030ed2 0x149c2e141018202) (w 0x28cc5ee415f8b4a 0x10b401e86e70202 0xe7401a82888203 0xf414d8bde835b))))) (q (q (q (q (w 0x19dc0f38101085a 0x12d201ec431085a 0x33a080c4fd0306 0x105c55080a704ca) (w 0x28cc018816504f6 0x19943c68be109a6 0x1114227844d088e 0x1a0433e866b14ce)) (q (w 0x13bc01e838b01be 0xd0a018c43109f2 0xc2c09b8a370546 0x199c33886650482) (w 0x38c53380df089e 0xc427e84ef0862 0x13e42d8803d1476 0xc2d840318862))) (q (q (w 0x2b2c1b88162838b 0x150406f867b0832 0x15842e3878f129a 0x2a841308445038a) (w 0x11bc12587dd014e 0x284401e8a190862 0x594256849d0aa2 0x58e1b28031096a)) (q (w 0x58c101c0df17c1 0x10c41b280311422 0x58e21882028063 0x157c21d83c90aad) (w 0x15ec3388a91149e 0x111430a80df154e 0x12ac3138207041a 0x26c410885591322)))) (q (q (q (w 0xac2778a2105be 0x284428985a702ca 0x58c2508a3306c6 0x9e4018804b06ca) (w 0x26720b1c0030862 0x81e23f82038a8a 0x10c4101847f0c8d 0x10c432342118a36)) (q (w 0xd940b18afd1612 0x2c2432342118422 0x8940af8646844b 0x15142a5816315fa) (w 0x8446038365096a 0x11920afc43116d6 0x5f43ee80a7136e 0xd9401e815f02ca))) (q (q (w 0xc4218846102c6 0x57e20d835e8063 0x1f7405389b71541 0x5f40af8165007a) (w 0x23f40b183eb104a 0x123c01e40318062 0x167c1414163888a 0x89644f868c8423)) (q (w 0x9ae001871d019e 0x12ac0be8a1f0911 0x2a8441288fd0a8e 0x58c1b2826b08ca) (w 0x2ae2135c03d0062 0x57c010839d06e6 0x1194550882511fa 0x58c025836502bf)))))))) (q (q (q (q (q (q (w 0x4ac5bf427b84d6 0xc2c01d88230262 0x3f40208afd073a 0x131432987c101d6) (w 0x644321870d026e 0x9ec05380cd017e 0x42c06c868d0d52 0x19bc001871d04d6)) (q (w 0x12c216843106ca 0x2092018c031007a 0x146c101403b97e6 0x84429c40838106) (w 0x12d42a981e9108e 0x12c1b284fd095a 0x6b2095c0310ab6 0x17ac0c34131858e))) (q (q (w 0xc4095831d0ab6 0x20e0418388835b 0x4ac18e81ad0075 0x20c1ce403b8062) (w 0x1c014801f104a 0xc7402583650076 0x62a01dc0310256 0xc4095803b0942)) (q (w 0x3ac339403b883e 0x4ae44f86648107 0x1c6c132418b8d02 0x3ac0c541ad86e6) (w 0x2fc0d6839d0082 0x594053804b0862 0xd94256803d09f2 0x104041418b904a)))) (q (q (q (w 0x10c40c58359073a 0xa41b280a70096 0x6b41ce4083904a 0x13f40c3808300ba) (w 0x209425681650052 0x20e053804b06ca 0x14f42cd82e917e5 0x20c053803104ca)) (q (w 0x62e01d802b02ca 0x166c1ae82e90261 0x29c23c8665017e 0x12c2b085530a8a) (w 0x281434080830062 0x1a0c01e83650316 0x19920d6c4310076 0x1a040d680cd08f2))) (q (q (w 0x2814053803d0862 0x270a0d6c3650316 0x1a6c53381d3015e 0x2be0858abd0d42) (w 0x1a7c2ed80dd08b1 0x3541e680af0efe 0x7c066839d0712 0x1e05380070022)) (q (w 0x28041db80450921 0x7e06a85db01d6 0xc6c022c0d90d75 0x1a7c05f835d0262) (w 0x1dfc3c380dd003e 0x154c2a280a70716 0x2cb43c68732803f 0x2fc05741e985d2))))) (q (q (q (q (w 0x6440f4813106ba 0x28640d68007003e 0x281425a84ef09fa 0x15142a984a10316) (w 0xd94053803b0106 0x57c018803d0096 0x1e0b1804b06ca 0x198434f810900e1)) (q (w 0x1a043bf86f10e62 0x1e742868903091e 0xcc040815907da 0xe74015848500b2) (w 0x2864174831d0636 0x13e41ad81310702 0xda42a3841d0956 0xdac41284ad11fa))) (q (q (w 0x10c42328aa11412 0x58c01e804b085a 0xe2c03d83650202 0x7e018800704a6) (w 0x3ac02089f70739 0xd94080804b0636 0x1c00f8031014e 0x10c43408307008a)) (q (w 0x2d0a01dc01f000e 0x13e450284ad04da 0x7c003816306ca 0xc743c6802a808b) (w 0xad436c405985d2 0x1a6c34782051596 0x111c227844d0d3a 0x13bc2b08a67146e)))) (q (q (q (w 0x15142ad84ad0056 0xd94080805903d6 0x286400f80cf0536 0xe2c003807b007a) (w 0x1c6022803b0062 0xc743c6889f0d41 0x20941ae813105d2 0x11401d807116de)) (q (w 0x7c06780c101a2 0xc4003810104a6 0x1e1b2804b007a 0x27c200fc31d0b45) (w 0xee22a80318166 0x156c55085550505 0x113c110403d864a 0x17b2022c48b0de2))) (q (q (w 0xc8402840718aee 0x1c402286e708f6 0x16cc19b809a80a3 0x144344813908f6) (w 0x2742028c3250ab6 0x17fc4be40718862 0x25430f4083864a 0x33c06680eb0bc6)) (q (w 0x2f6a04ac5ed014e 0x224c04a846b007a 0x7bc00180450d12 0x1b9c2ca80970dbe) (w 0xf6326866b00a2 0x24041e581f71791 0x69c30f807d06da 0x12441f78095007a)))))) (q (q (q (q (q (w 0x114344889308d6 0xc9413f81ef0006 0x1b7c02886e70cd6 0x275201ec595012e) (w 0x9243fb407d8106 0x1b84158811702d2 0x19ac2ca80970dbe 0x25614d88788107)) (q (w 0x26e5ed80070c99 0x2540e140af896e 0x1bac2f682a30562 0x8ec1984101815e) (w 0x193c0a182d28213 0x14435241318b3a 0x17dc57889770dba 0x16cc51484570262))) (q (q (w 0xba405481090de6 0xadc19880dd03fe 0x35437086ed1092 0x1462f6889f0dce) (w 0x37c093812d0db9 0x16fc327825f01b2 0x5541a540a98dbe 0x1e3417480a9048a)) (q (w 0x14436f80970b7e 0x1462f6889f0dce 0x144335889f0f65 0x1a24054c6e50bda) (w 0x5662d98a288263 0x920afc42d0261 0x4e45078a11084a 0x28dc04a86a509de)))) (q (q (q (w 0x10bc3358003114e 0x57c23186df0bda 0x25621689d10136 0x5340c48845048d) (w 0x14541f083db02b2 0x1bcc2d989b10a0a 0x10b404d89d1012a 0xb4a04ac15f08c6)) (q (w 0x40404a414d8272 0x1b7c0af814d08c6 0x256217866b085a 0x2540a285bf1175) (w 0x10bc33582d30546 0x182c06f83048203 0x364196814d8b8a 0xdd437686e1012e))) (q (q (w 0x15842bf83bb06ee 0x19ac04b8101146e 0x1b9404a85ed085e 0xf14131415f885a) (w 0x48c2df812d0c7a 0xa4436e80970dc2 0x158406c812705fa 0x10bc33580970202)) (q (w 0xdd404a832d0bda 0x49e21686e506ee 0x25c093820502bd 0x1892093c0950bda) (w 0x37c22983050c06 0xeec06c820500a2 0x122c217866b146e 0x1b940938925065a))))) (q (q (q (q (w 0x1584080857f085a 0x4b62f68095012e 0x1e41e687810a69 0x143436e89551376) (w 0x14c09880510516 0x24942df812d1386 0x15fc1dd84ef024e 0x25c0808a370ac2)) (q (w 0x10bc335842d0dca 0x1bb4370848b0bda 0x25404b878d012a 0x2bc1f840518bda) (w 0x1b8437683a9091e 0x1b9c1b882051386 0x1e62f6856100a2 0x1bb40578a010f5d))) (q (q (w 0xdc410289c30dc2 0x10ac20c85ed0ac2 0x1e602886e700f2 0x1b74374803d00f9) (w 0x36435280df000e 0x1bcc07485850dca 0x25602886e700f2 0xb0c13a818307b9)) (q (w 0x1ba40d18253019e 0x1f430f827f0106 0x441928893007a 0x37c4f886a50dba) (w 0x3a437080d901ba 0x123c1db84470742 0x1bcc2f686e10dda 0x1b9c03c80450d12)))) (w 0xf604a800300a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262463237744594295481530728452),(1,253),(2,127008962355252),(3,1876169),(4,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(14,3689641577857432133657),(15,77380661420849021798768812),(17,8117414157133615939717),(18,5111711971772144704848539717632053),(19,270245116378251269),(21,17047003262),(24,1842008535035224085),(28,113260906021007),(29,1842008535035355161),(30,11274616857),(31,8412431456273836417124),(33,109963377180697),(34,1134999471583985693),(35,29139809804293),(36,1365185175439622160390),(37,15369642185),(39,123708011634760),(40,15100870696),(41,8523309111),(44,860288145685782653),(49,62871559003799854209179781),(53,58337681410421618593898637),(56,15302197401),(58,36557989132888942947406864569157984296),(61,106115153592372),(63,8117504253867792375965),(66,292763115857354777),(67,9408969986661927780404),(69,74357461319985226751139983),(70,126113985115242500),(71,3854088676190388249236063426576521),(72,131402243891334),(75,106114147401768),(76,8080520668986331078804),(77,1884328),(84,109962437394461),(86,4612122897831369703453),(92,9408708775685859303581),(93,84122639949876),(94,103364630306868),(96,10000425012),(97,783716505653289012),(99,846766900167876660),(100,106115154288692),(101,10268876852),(103,10537312308),(104,10000310324),(105,262463237744594295481530785796),(107,139103724306485),(109,16912310332),(115,125357210992681),(122,262462633466165444101101944862),(124,87971467567240),(125,1008912430745722932),(126,110513871978536),(127,125359358738505),(132,14905541237436584566844),(133,563003283292266521),(134,178283314409024569946511843334),(135,123314344747334449223974929),(136,69219341880469543971930260),(137,932349587209052314),(139,68723839246381),(140,103912372674652),(141,95119098552372),(142,9445746397714998091933),(143,869292595154722868),(145,1648387290794082382),(149,702645113142911000),(151,104465886683271),(157,14905541226988472541225),(159,125906027847732),(161,1148541614802854033),(165,725165861937872926),(166,1416241616779508209789624399831773195847057433),(168,1148524018120400948),(172,140202833731774),(173,140202430685341),(174,218259904036963),(176,109961364168728),(179,139653413404798),(180,2028404386586195586886435954958342),(181,13429792686745225437225),(182,864759856120029237),(184,2150185501824687082370019671310342),(185,10773348923201055662084),(186,97867541938228),(189,92919806599220),(190,125905424130100),(192,846771847970201652),(193,125905692565556),(194,125905155432500),(195,774711505958502453),(196,1148544913673683120),(198,1026915284114505781),(201,463906499438460975),(202,262463237633904823839481896966),(215,8117414157133750182035),(216,126457260212248),(217,126457260539968),(221,92369244979240),(226,10201563191),(227,17614096561584327188257083269163991089),(228,563009331411722291),(229,311992928758686608703401328670),(230,21103969149529793086522174809884180524),(231,490925348289355796),(232,9445804942310728138925),(233,572025875709927444),(234,1040457420957360180),(235,9076870067985174872264),(236,12483674284),(239,4685950429613471047711),(242,7315398701),(243,123157516910617),(246,69825163124762),(247,9408843892470236569640),(248,15436906721),(252,2150185501824687082370019671351316),(254,103366039601204),(256,140200685862964),(257,1148548762098712766),(258,8523849775),(259,9408911459111648346271),(260,15089999660526313381934),(261,77380661420849018577494191),(263,81922609283096),(266,7563953288127307817105),(270,1783494178090000430),(274,819740902477799478),(277,138546787024920),(279,1148544913740587177),(280,9445881507354093674656),(281,12483698833),(284,869298093987987519),(286,4422070426331027477288471005069352),(295,4612172442925298786324),(296,571990141984759834),(297,12282388532),(298,12550823988),(299,12013690932),(302,945858736420978835),(303,328791911802544145),(307,1040432131183337631),(311,1040437629077045423),(312,106115557187636),(313,106115557072948),(314,846774597487591476),(315,103365100077108),(319,12752183462),(323,842263300809064500),(326,563017029201076269),(329,8523296565550492745781),(330,12819341489),(331,103365100068916),(332,14352044306644888641580),(333,127008962437172),(335,563009333559205917),(340,562985691240636436),(345,32040260754857527278477350),(348,123708011438132),(351,9445881510652964102334),(352,247607957531442167461206704134),(354,74357461333499325846044805),(355,9076694405056833142919),(356,140200686051380),(357,563017027187785773),(358,106115556941876),(359,97868145918004),(360,63475837256996001871011892),(362,66195809783272061550067844),(363,9408771827179080376465),(364,562980193548083225),(365,124807187562548),(366,138553901777020),(367,140203236565127),(368,562979093835259945),(369,124805576818740),(370,1026924081684217908),(374,14352044306644888551455),(376,1031417233333706804),(377,35737819283487),(378,572024230267854903),(379,950365086773575732),(381,106115557081140),(383,8523309087),(385,139101174472756),(388,1148544913673625776),(389,106115691282591),(390,140200686117036),(391,97868213100596),(394,633899657833711630902858481830),(395,9408974489714014150812),(398,140200551833772),(399,123315045764145496264917058),(404,1062975421309206734),(407,572024227247915055),(409,247604632210589398945356775445),(413,32989308690452),(414,106115154362527),(415,15053106172381041901634),(423,80273342496835),(424,1148557009710751796),(425,945840594076459060),(426,1148556458747240655),(427,108311694327940),(428,109411205955716),(429,116008275722372),(430,124804368744580),(440,68727664812109),(445,100616321007668),(446,12027736546106405347334),(450,135802303709236),(451,9408947465916823994534),(454,269902968640626434001976442908),(458,562985691240636452),(459,77378373754329416970010781),(460,9408636702147627589684),(464,15053020595190753755202),(466,112709740839044),(467,8117513258868224868404),(468,69827377619015),(469,113809252466820),(470,9445881489758954430617),(471,69827377643599),(472,120406322233476),(473,140203236532443),(474,218257487749124),(475,794701),(478,77077322904563871630131252),(479,1144049557564457012),(480,140753461944496),(481,127006345191476),(482,1823994136525742101),(483,140203236368577),(488,69827377635407),(489,86871686840350),(490,572017631184937030),(492,9445602263833949544608),(494,9408623198495705374772),(495,1031427681043161140),(497,14499438108649850052614),(499,77379701933420669429874740),(500,103366039642164),(506,1139494275453984792),(507,68725986926609),(509,990907379897016372),(512,12617670708),(515,125909249400884),(516,138548733771828),(517,100616321048628),(528,77078245480464937515466886),(539,2150098845719521174394233877053444),(540,125359426551862),(544,5172559195142638352926123196817460),(545,139653413634174),(548,105563317338167),(558,135800693096500),(559,68726724984883),(562,124809335308436),(563,121509860581509),(564,110016861820443816769265708),(566,1040457421293019302),(569,562979092895604761),(570,716158662348005428),(576,140750441668765),(577,125357815267352),(579,130857387475110),(585,139648245416008),(587,15089733919008555704326),(593,15436906723),(596,125357211312192),(604,86321931657268),(605,138553901154345),(606,860288146155643045),(607,1040457422635385037),(610,7416460400330923974791),(612,15436906537),(613,9408965508355497320620),(627,633891194098460600404196442136),(628,563017030409134125),(629,68726724984891),(630,140204578291884),(634,15302074471),(639,10268442665),(641,562979093835128857),(642,1148544913942102216),(645,9445868003702573760684),(651,125354794885148),(660,4095636594410358423596),(678,15302074409),(691,1071986468787331217),(693,8080394567646874599564),(694,7121298993149788815517),(706,6510207049),(707,30240126738437),(710,139653278802046),(711,309517049934562005758138236972),(713,138553902006396),(715,125357211721792),(716,126457260458038),(718,68723839180817),(720,1153061709118496990),(722,9445881518898898518175),(724,126456052301926),(726,9408970011955728621740),(727,126457260245020),(734,127002116341815),(739,572025875844210733),(740,1787965337157812228),(742,1823994134176776196),(743,1842008532686258180),(746,35737685041172),(752,7010478906672380321934),(753,68723839246384),(754,3219749),(755,3252517),(758,11275305000),(759,1769972931565568044),(761,1783483730447679532),(764,1842030525603495980),(768,1026918033095172228),(774,1153061706232570032),(775,3252551),(778,1148544912532709552),(779,14942340130748496445506),(782,80273342496875),(784,262470492148165809933201719312),(785,1026900988382969956),(789,900800198816596040),(790,864771401797632064),(793,269902968788186869195566759980),(797,1134987379439861884),(800,1143994578694602878),(801,819735405523927094),(802,1035908187637710950),(803,10604445751),(804,725163654659670032),(805,7674624745370176069774),(811,657604719426961424),(825,684627416702812184),(831,125357211066432),(841,15302459433),(855,711649014467035166),(864,4686022489957093351468),(868,1008886589873487968),(870,139653278924926),(873,2150098844208105591415721020260358),(876,2576128490155799620174094574927916),(893,2150098844208105591415719610859524),(903,262470492037476332793191841836),(913,14905446628855839596585),(932,1153052361860325581),(941,140200686051506),(952,127002116366391),(964,6912884809),(965,6912884815),(966,8523849790),(967,69827377422367),(973,130857387319462),(977,69827377725500),(983,274854729019115366590001463342),(984,869283249036984350),(987,9445881510652762488991),(988,123155570753608),(989,10268442696),(990,125359359205472),(992,22541666254865),(993,105563384512576),(998,100065826373686),(1000,126459139850336),(1001,869283249036443676),(1006,30240126828564),(1015,15033630793),(1018,9445881489758954447001),(1025,6198831172421740118044),(1034,130857387352230),(1035,123158724870185),(1036,106114214838408),(1037,563017030140657693),(1038,125357748584472),(1039,869298093920936096),(1040,125359426699288),(1041,76775054583194764663054478),(1043,135804451586196),(1044,9076838516395476901951),(1049,8389402715),(1050,32989040255012),(1052,34088551882790),(1057,122106193731488467680346156),(1058,140753461969069),(1060,68723839205405),(1061,1153052360383717552),(1063,1153027619291390109),(1064,2028404386586195586886435954900998),(1065,9408839379524223492253),(1066,1008926177124515936),(1067,140200014921900),(1072,9224480046622017282195),(1085,125909249327237),(1086,29138735923205),(1087,138550679928857),(1089,62870636653085369849487502),(1091,563000534983155732),(1095,120960373522453),(1096,1126035161940942995),(1097,100615985537171),(1098,9408947493956987871391),(1099,8523260544995784310824),(1103,8389402653),(1104,35738154770449),(1107,69827377504287),(1109,7674633752569565028488),(1112,106115557081245),(1115,86871619592216),(1116,1153027620231045280),(1122,1148524020670595096),(1124,9445602263833748177041),(1126,1148524020133937318),(1129,126457259556905),(1130,15436677161),(1136,1153052361591693488),(1143,1040435979809603759),(1148,140203236270257),(1153,69827377872958),(1154,9297978754048064987190),(1155,1108012514208432255),(1156,138550680207484),(1157,1130533264211607716),(1163,139653279187070),(1164,125357748633630),(1165,125357748830262),(1167,138553767559292),(1170,745542),(1174,109961632096284),(1182,869299739899117598),(1184,127007486189734),(1190,8389484636),(1191,68725651243067),(1192,69827176046639),(1196,68725651284027),(1202,1040491),(1203,8523358267),(1205,141295700901952),(1208,69827176439887),(1209,69827377504315),(1211,68723839295519),(1214,1148555359436914878),(1218,123708011634845),(1219,5503574089),(1220,7637744768021773295756),(1224,140203236565158),(1226,69823350833199),(1240,140203236565190),(1242,77380661402830224773333190),(1245,12953534641),(1249,8523849838),(1250,66498484090639526938181777),(1256,15302459560),(1257,127005875290239),(1259,1148547662855405744),(1262,125357748617244),(1263,125357748912192),(1264,563017030878896181),(1267,6510157841),(1276,572025878662783005),(1277,125908712800453),(1280,8523620431),(1283,62870636653085369849487496),(1285,8117450179332826775684),(1287,129757876101284),(1290,1153061707239112879),(1291,113263121064073),(1292,67),(1293,1108016365720846471),(1296,1148544913740783817),(1297,68723436593188),(1298,68723839320117),(1307,69827377856572),(1308,35738288988177),(1309,69827377504311),(1312,32989040254996),(1313,7121289985950399848601),(1317,14610298723676822274079),(1318,1153061706366836926),(1319,562985691106394148),(1320,7563957791726800871560),(1326,135252212498579),(1329,140200686051494),(1331,69827377856604),(1344,1040435979809603750),(1346,140203236311206),(1355,563017030140600349),(1356,563017029805056045),(1357,12282282047),(1362,2150098843603716500110998375702549),(1364,12818833533),(1368,100617059352735),(1374,68726724976693),(1381,69827176489039),(1382,40133852299281),(1383,74357461319985228361810054),(1384,32947139744644019507281964),(1385,14905541226988472623148),(1390,1153061709118496958),(1391,9445881521098123124919),(1401,140203236540614),(1408,981897982156013608),(1410,1153061707238989983),(1412,140200551743647),(1421,783720903834050715),(1427,454899300049502253),(1430,106115691372716),(1434,1108010315655078054),(1451,1108012517094187174),(1458,9445746381770133381279),(1460,572024227046481959),(1463,135805055565988),(1464,131405062922377),(1468,1842008533156110345),(1469,1040432130780610719),(1473,125909249589285),(1475,113263121064079),(1484,905331837735477396),(1487,125359358738473),(1491,125354526449688),(1494,139653278580777),(1509,6510206993),(1511,9408843892472384053320),(1515,125354929102878),(1521,125355601100824),(1525,125356539822121),(1534,126459139260440),(1538,15436906696),(1543,4686022489958368419884),(1545,14905541226988472598572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9416888031731 0x68c26887a303be 0xbdc42b827f0de6 0xfa415186e10dda) (w 0x1a2418788ef0dd6 0x164001832d008a 0x1b9c20580cb059e 0x19ac12985ed00a2)) (q (w 0x1a2202cc6dd007a 0x25c06485611036 0xfa415180590dbe 0x1b9c2f686dd04a6) (w 0x16601e866b00a2 0xd0a03cc0fd0151 0x47c16682551376 0xba409e80790d12))) (q (q (w 0x25c3c7878d0d4a 0xf433585ed0dbe 0x11ac11e407980b2 0x56c1cc844100ee) (w 0x279c0dd407787ba 0x144373803d0cd6 0xb5c10a8b0080fb 0x193c0ad8077064e)) (q (w 0x114344880300fa 0xc01e866b0196 0x1a942f68a3b0de6 0x1b9c02c807901c6) (w 0x1cc4c4405980a2 0xed42f940738732 0xe5452082eb002e 0xac419885e303fe)))) (q (q (q (w 0x1c4252863280ef 0x10c422386e50b0a 0x1dc0e5895909d6 0x45c2f1833103fe) (w 0x1b9c37086ed07ee 0xf4335812100a2 0x165404b86df0562 0x1d203bc5ed00b2)) (q (w 0x220a03ac46b081a 0xb5c4298b090466 0x2c040f780890806 0x16403b864f00ea) (w 0x56c01e866b0266 0x71c24840778d12 0x279c2238a010bc6 0xdc415887a312ce))) (q (q (w 0x13443d740798ac2 0x27ec1b782d480fb 0x261c20b89d1084e 0x1114223807d079a) (w 0x3f437283f9091a 0x1bb404980790dbe 0x19ac06280590dc2 0xdc410289c3007a)) (q (w 0x14437386f30ac2 0x1ac2b540798bda 0x3141e68b010132 0x1ae01e866b0266) (w 0x2a642bf828f0a51 0x106422381ed0f12 0x1bb403a806b00fa 0x19ac09980590dc2))))) (q (q (q (q (w 0xdc410289c3007a 0x1b9c3c682e90ac2 0x3f437285ed00a2 0x1e432786f30dbe) (w 0x1bb403e81ba80d7 0x111c1b8803d0cd6 0x1642b082b10f46 0x14437389c3040a)) (q (w 0x274203ac6e10bda 0x2b2c21886eb141e 0x1114277802500ea 0xcb415887a313c2) (w 0x1dc379856100d6 0x1642f680030266 0xf43358689018a 0x1c3c1f98226804b))) (q (q (w 0x25dc17681ff0bf6 0x178c19883b71066 0xac4035c491022e 0x9140d2856c80eb) (w 0x193c26886eb04fe 0x1e344f386dd05d2 0x25c0a486e50f1e 0x1a9403a86df01fa)) (q (w 0x1b843768689004a 0x19ac02886e70bda 0xc0228059007a 0x732012c0510dce) (w 0x113422381e112e6 0x1e8c4f0832f066a 0x271201ec5610562 0xa9419d404588d6)))) (q (q (q (w 0xbe017883880a3 0x1661808b691071 0xf5203ac00717f9 0x58203bc3d10a1e) (w 0x1e633d807580ea 0x1a0c0018aa90d01 0x12dc03a407d8626 0x20e1ef802480eb)) (q (w 0x8bc08d82a305b5 0x289414d8be30662 0x1f433882e900f2 0x1e65548683063a) (w 0x2d408382510001 0x1e8c2e380591482 0x210a049c2bd0ac2 0x178204ac3010b8e))) (q (q (w 0xe609981130072 0x42410489511329 0xfdc41986170742 0x70401240978ac2) (w 0x940ea86228153 0x134426d84d70c8a 0x941788760815f 0x9da05ac4db09ae)) (q (w 0x154c0fe40c9859a 0x4060be802481fb 0x2ee05d825702e9 0x31a083c2730301) (w 0x2bc31540c7830a 0xe6450383dc815f 0x60c03841099156 0x180413b8a430236)))))) (q (q (q (q (q (w 0x9544dd407184ee 0x1c40c181fd1486 0x26ea038c0fb04ee 0x41c0638a4305ca) (w 0x7f2038c0fb00e2 0x82c1a240c78a9e 0x1a62083c30d03b2 0x9426c8761113e)) (q (w 0x16d408381830236 0x8040a480c704aa 0xd4420483bd07d2 0x1ac2063c277070a) (w 0x16a2083c71101c6 0x1c4a083c10709aa 0x41a089c6b301c6 0xd0c195881f16ae))) (q (q (w 0xefc01282551376 0x3f41c280fb07d2 0x1a12038c071018e 0x123c227868d01c6) (w 0x1c409e81490226 0xc204407184a6 0x10c41f48071018f 0xf6412a83e880e3)) (q (w 0x9dc03881530b7e 0x2934003841480e3 0x147428583c10a6e 0x9cc17d830d02a2) (w 0x26ec21780710606 0x22e207ec07104e2 0x9cc09e82fb0616 0x12c3af410780e2)))) (q (q (q (w 0xf9c01284db0f1a 0xba410985370a16 0x9cc17d89bb0696 0xc0c20480fd04e2) (w 0x38c346404b80e2 0xb34247844f0fa6 0x12c08983030812 0x12e038842f020e)) (q (w 0x12a07ec42f01f5 0x10c449641078b6a 0x3f40128119089e 0x1c41818409059a) (w 0x13bc25786cc8233 0x41c01582e30b06 0xc0c20482a3089e 0x3f608c80fd00e2))) (q (q (w 0xb3407e82010d41 0x1c408c804b0682 0x3ec27f80248097 0x26a025c42f0096) (w 0x1c417d826f01f6 0x12e217804b04a6 0x12a02dc05b0049 0x6f4012404b8196)) (q (w 0x26e40c802480e3 0x145428288f91095 0x44a07dc5b51362 0x215207ec3190626) (w 0x23e41e08615149a 0x156407e85a30ae2 0x1eea07ec5b50a2a 0x7fc37d41078716))))) (q (q (q (q (w 0xcd40168331010a 0xb605882af01d6 0xbc042c0170119 0x2362688644805f) (w 0x44e4b888330db1 0x190a08cc4d70c55 0xc31d411f81be 0x49e26b86228243)) (q (w 0x1312096c4e502d9 0x16cc11841318282 0x54e1d184be82a3 0x2b4200fc55b003d) (w 0x13843d7415f89be 0x58e26f863282c3 0x23a0b6c2b1049d 0x1584197408f81da))) (q (q (w 0x1de1bc807681db 0x920bec2350049 0x5dc0124181846e 0x46e08d802482ef) (w 0x920c1c2290049 0x9040124185847e 0x64612180248317 0x920d1c22d0049)) (q (w 0x1b4012406980d2 0x1be037802480db 0x92032c0650049 0x15c012406180c2) (w 0x17602e802480af 0x920bdc17b0049 0x6640124197832e 0x66e0cd80248333)))) (q (q (q (w 0x920d0c1a10049 0x5e4012419f833e 0x5fe0bf802482f3 0x92033c0670049) (w 0x67401241ad836a 0x6d60dc8024833b 0x920dbc1b70049 0x6ac0d44025837e)) (q (w 0x61e0d581868353 0x12c20d5c0070c55 0x223c3ee41b98202 0x7cc0c341bb888a) (w 0x131a0c3c4ad0962 0xc3c23841bd833e 0x10bc1ca83fb04aa 0x5941ab81210aee))) (q (q (w 0x7641d883a506b6 0x19040dd8a66837f 0x63419489b109de 0x4840df862d0096) (w 0xd6c0b2835d06ae 0x6ee1d583b106b2 0x10c43158179024d 0x49c0cd81ba824f)) (q (w 0x49e218862b011a 0x2320dfc1c9149d 0x18ac0938643033e 0x1334322408d8862) (w 0x10cc003862315e6 0x188a093c35906ba 0x160c09041c18372 0x45414e81028387))))))) (q (q (q (q (q (q (w 0x70c1518a430686 0x3140a48427088a 0x10bc364829f001e 0x62c01280690102) (w 0xd6c1d881bf0c5a 0x2340bc84ef09f6 0xd5c25884ad02ca 0x462040c12106ba)) (q (w 0x20604086230862 0x136426d81ab0c45 0x40e10681a8811b 0x702040c08d0101) (w 0x2341ae835709ae 0x20604084310c56 0x130208ac55d0379 0x19041ae851506b2))) (q (q (w 0x6a60cb88b08233 0x57a0d5c2b1110d 0x50c32080ed03f2 0xeec3578657049a) (w 0x2b34131826903c6 0xac40d5816d01b2 0x19cc090861d069e 0x62c1a541438102)) (q (w 0x19cc188811e837b 0x61c0c5411f8102 0xa8c5c182688383 0x135c31181c10692) (w 0x16fc1ae8357023e 0x18ac0a1862d028a 0x3643574143885a 0x50e04086730286)))) (q (q (q (w 0x50c05383571415 0x50e2ce8c12814f 0x160431184ef1215 0x14f40b284d715be) (w 0xb6428184730c86 0x6ac3d1862d0c82 0x125400780b1057a 0x29c22284630932)) (q (w 0x19cc1ab842d0c56 0x2e2053c1210102 0x16d40de40b98316 0x1abc08f808d026e) (w 0x19cc085800f01b2 0x29c36481210102 0x181406e83e2823f 0x1e3410280df060a))) (q (q (w 0x6ae0e980f4828b 0x81451181450fba 0x47c32080d90f1a 0x48404086730c5a) (w 0x28da0a2c34f0c3a 0x188c1a182a3094e 0xd741ab818b0962 0x1abc09b878d05d2)) (q (w 0x3c08f864101b2 0x29c36481210216 0x2340b280810ce6 0x872007c62d028a) (w 0x17342e4872302d6 0x11c31a86d30156 0xee158803b01ba 0x874113844d021d))))) (q (q (q (q (w 0xf8c2e485cf0bfa 0x20cc0b880b30156 0x11e51281ff0562 0x1902087c5590231) (w 0xd3c007803d024e 0x29c36481210c3a 0x37c339400f8102 0x43c32040818102)) (q (w 0x190c1ac8114814f 0x23426686450102 0x6e2040c62306ba 0xd740078081011a) (w 0xfc32e408186ae 0x2a201fc6990d6a 0x13643b9408d8316 0x6da08cc007021f))) (q (q (w 0x4860c8811f833e 0x49e48f846d05b9 0xe0c54289d30f0d 0x1dcc2c984d9033e) (w 0x6740d384ba828b 0x516003814482d7 0x5c60c08179036d 0x5c40ec82590509)) (q (w 0x1574250803716ae 0x247c16e812709b6 0xde0b581450eba 0x2b3a0a2c4fd141d) (w 0xb74093855d0942 0x5ae0038127923e 0x15740b8ca5d0101 0x119c23284c2834f)))) (q (q (q (w 0xb43c3869f0a2a 0x15743bf874b13a6 0x1cc41b380111282 0xa404d84310d02) (w 0xa12010c02102f6 0x840d340298aba 0x1dcc26c8593024e 0x13640da402182d6)) (q (w 0x86010816b0ee6 0x68c0ec82590051 0x13642c980210302 0x2cb2010c16b0ee6) (w 0x49e0388a8102ee 0x2c415780270059 0x67c01b8020804f 0x6040d181d88043))) (q (q (w 0xde0cf8024805b 0x2720b5c19f1199 0x322019c0a10066 0x67c48340a1819e) (w 0x16c04040c98aba 0x98c00b817282ef 0x17bc155824d1446 0x2fc04041a78bca)) (q (w 0x3f439340bf819a 0x3de07b825c819b 0x121a0dec4d10f71 0x298a0e0c3830342) (w 0x5fc43d41c3833a 0x96409341c78942 0x5f40c1818d03b2 0x49e0cf802500e2)))))) (q (q (q (q (q (w 0x9fc14284bd0049 0x9fc0cb81d8831b 0x72642b831d04b2 0xdea0e6c1810151) (w 0x2a6c3c641d58202 0x1da40de8763033e 0x1940b841e18006 0x10c440b417180b6)) (q (w 0x4a20f0c1e103c7 0x152418581d90116 0x3c407b80a50222 0x3bc02d86c9083a) (w 0x3840498697018a 0x1c9c3d884db038e 0x1acc3b287391476 0x1da40f0871301c6))) (q (q (w 0x6f43b184a10006 0xd5a045c4310ea6 0x6e405d845d1436 0x32c25081c70202) (w 0x1c9c17a850d09b6 0x10c43a9808b0096 0x1c4c0de87630ac2 0x1ef4001876903c2)) (q (w 0x3f40de87628117 0x1d6a049c08b0ed6 0x643ee40a584b6 0xaac19d40198036) (w 0x2a40bc81c88037 0x1f44268875300de 0x9207bc19f0ec6 0x1dac2ad80f702e2)))) (q (q (q (w 0x32c05a40f78116 0x5943a98081072a 0x6d402d806f00ca 0x1c9c0018769004a) (w 0x1be07b87130126 0x1940d680bb0101 0x10741a940b580b6 0x6844be81bb024a)) (q (w 0x1d4c26787630336 0x2c24080876102f6 0x52c04386b30236 0x5941ca80cb01c6) (w 0x24c39380030ed2 0x3bc083808b0ed6 0x2a40b283950196 0x24c39380030ed2))) (q (q (w 0x1a5c078803881fb 0x39442882231092 0x92c41c82b305d2 0x2d4040865b0562) (w 0x3f402d806500d2 0x1acc07087650e72 0xc3b4818f01c6 0x1c4c03780930e4e)) (q (w 0x2c2401c406f81ee 0x38c34b86b301e6 0x1c9c045876b1092 0xe600187690126) (w 0x1dac01c81c90e25 0xe1a01cc2190116 0xbcc35940b58ab6 0x2c24047807081e3))))) (q (q (q (q (w 0xf74079839502ca 0x1c4c424869701e2 0x1c9c045876b016a 0x86400187690126) (w 0xb40c881a30072 0xe60f1806f0302 0x6d2037c18d00e1 0x240a045c281052a)) (q (w 0x1d4a047c2f90a22 0x1d8c3e884d1000e 0x2d628a81c08127 0xd40ec811b0151) (w 0x1c16e40358332 0x66c5ab40f18b26 0x3de42285ac81e7 0x76207ec5150312))) (q (q (w 0x6840da410782fa 0x19ec16c869a8223 0x53c1cb41258ef6 0xd601a81b48253) (w 0x3400580090101 0x18541e083ff0013 0x2e28a83b30316 0x3a006c1790289)) (q (w 0x96c007c05b00ca 0x5cc2f3863080b7 0x52e5288008828b 0x34a0a7c12d0efd) (w 0x19404040d38baa 0xa1c0d180350152 0x40405d84b90186 0x2ee0a28468806b)))) (q (q (q (w 0x16cc0ac85a50011 0x22604480088187 0x5b20a2c18f0369 0x6fa0b6c01b02be) (w 0x292c0af85e702e6 0x288a0b8c11712ee 0x5c40e585650176 0x89c1fb816d0166)) (q (w 0xcc40ff81a70bfa 0x2ee1588117066a 0xaa41ca81170665 0x5c608d81cc82db) (w 0x55a0b9cb7901d5 0x2384004841108fa 0x147450a83c10a6e 0x183410082fb062e))) (q (q (w 0xb34181804b0b6a 0x5e601c867682af 0x62628a819f1029 0x29a0c6c19f14c5) (w 0x26d2053c05d00ce 0x66c012418f8ab2 0xa642eb41a18346 0x28c00b80b7005e)) (q (w 0x742051c16f002f 0x22543db818f005a 0xecc28a855908f6 0xa6c3b0402d8b66) (w 0x2de26984d90ec6 0x145456e80f70611 0x40a07bc40f0b66 0xb82081c99105be)))))))) (q (q (q (q (q (q (q (w 0x12c33c418f8496 0x6e6155894e8347 0x163a0d1c1a30e51 0xad419a41bb83fe) (w 0x86c01d41bd843e 0x1cc02f814a8077 0xcd408b803a80bf 0xecc3a480088077)) (q (w 0x34a039c5150b66 0x2904152824b0326 0x42c34640d38b0e 0x5fc054414b8e26) (w 0x1a34013870c82ff 0x52c33741bf9432 0x227c00b82a88297 0x13b200bc671072a))) (q (q (w 0x14544be820301e6 0x7360a38a508393 0x54e46a81530d25 0x74633a8007174d) (w 0x27a0f0c19f1509 0x22609a8a510112 0x22404fc4030011 0xd0a044c19114a2)) (q (w 0x4d404441918292 0x1a6c062867a8113 0x15e02b8080826b 0x5442d9811d0011) (w 0x116c00441398272 0xaec2f9415188d6 0x2442b341e38556 0x7d40fb8033013a)))) (q (q (q (w 0x23241a58311165a 0xce2df841302aa 0xeb2048c30b068d 0x5f4048409d8b6a) (w 0x132a048c84f026e 0x29c093415589da 0x49e2ca816b04b6 0x5ae250819f0985)) (q (w 0x15740cf8b350229 0x7a609b856c822b 0x10820f5c19f0369 0x130c3cd82c70a96) (w 0x118c0ad813883db 0xc9408e80c28273 0x15f2061c5b30ab6 0x4762b087a3071a))) (q (q (w 0x2a14261839308c9 0x7be2ad8515033e 0x7ce41183e5170d 0x213c04881831161) (w 0x2760c5809c8123 0xb120fac00f01dd 0x27ea0fbc36f104e 0x12840fb818705aa)) (q (w 0x16ac0fd84ec830f 0x15641e685210e1e 0xa1402d806e83ef 0x7d202dc55d033e) (w 0x1be06281331126 0x11dc1ff80fd0b41 0x30e23d80c281fb 0x1a020fac7cd0cdd))))) (q (q (q (q (w 0x10c433d41f98862 0x806218866483f7 0x224c040819d0679 0x6e622381b88407) (w 0x19e033805d0101 0x1dd202bc06100ad 0x1b4a030c75f000e 0x211418e420981da)) (q (w 0x20d20acc1590a36 0x12612582630092 0x82e33a80070cf1 0x1dea0fcc1f90eb9) (w 0x65c140420d8006 0x9640c181068423 0x41e18882810686 0x60e34d825f0cbd))) (q (q (w 0x84e38b8a0f0e29 0x1c7210ac45f04c5 0x32438e40218042 0x86e001820d01be) (w 0x145448f816b10fd 0xe2c10687870ab2 0x86e26d80030436 0x48a10ec3d10245)) (q (w 0x135c0af421f8c72 0xeec07681d30443 0xac43d1856113c2 0x89e2df84808447) (w 0x7cc243819b03d1 0x4dc3c6850d05d2 0x1c3435489c30316 0xe2c06f87170296)))) (q (q (q (w 0x1e32114c5950436 0x3d60e9801b01ea 0x16fc05884810d19 0x3d610280f483a7) (w 0x1c6438686a903a6 0x86c06c822901be 0x1cac44b89d283a7 0x13844e1422984f2)) (q (w 0x2d942398684845b 0x60c0cf81b502ca 0x16fc0c589850066 0x270c414878c8067) (w 0xcc39588970aba 0x86c0e982790fde 0x1c4a0c1c4db01b2 0xcb40968a19007a))) (q (q (w 0x67c0ed8b7a83a7 0x1acc118cad3045f 0x1e3401e83c50ec6 0x37c0e9832d025a) (w 0x8ce08b8ad283a7 0x1e341778223078a 0x60c50c832d025a 0xac0f541838436)) (q (w 0x62c3be80df0e3e 0x7b40f041eb8e66 0x4a4092871683c3 0x2c140c583190066) (w 0xb423d85b30e56 0x86c2bb81eb0fde 0x37c35440338306 0x1adc35586bd031a)))))) (q (q (q (q (q (w 0xce06c81830066 0x9c23d81390d35 0x4963be87410d6e 0xb0202bc0570241) (w 0x2ac06e843709ae 0x134566859d10fa 0x1c7c44980570cc6 0xac01386a101be)) (q (w 0x494158874f0d7a 0x86c196812d0fde 0x7a026c1830066 0xd542a583150302) (w 0x1aa40cf816b0986 0x16cc01683b301be 0x49402685590a2a 0x4b40c185770fde))) (q (q (w 0x36410d8033065a 0xc3b4401f89b6 0x136001871c8067 0x15e15d81cf0429) (w 0x1e6a00fc4d1003d 0xdc540811516e2 0x62c337819f00fa 0x8741c840378ce2)) (q (w 0x6400a85410852 0x6c2f9800102ba 0x38431b824b0fba 0x62b08059034e) (w 0xf4400c80130721 0x48c2f983b50752 0x42b0805900a6 0x135c02c81a70c6e)))) (q (q (q (w 0x1a0433e8a190ac2 0x7c33d803707ea 0x124406640018716 0x16d430a800b07de) (w 0x7c33d86710316 0x1a0c2e380008027 0x19ec1c580370026 0x600f83f50d02)) (q (w 0xeec333822f0441 0x229c076866f05de 0x28ec3c687a3146e 0xfd434082b10cf6) (w 0x19da009c001003e 0x38c00b8667005a 0xfd4340867b0cfa 0x4c3418001065a))) (q (q (w 0x1e40f04015803e 0x6628a8559033e 0x2c240e4847f0a09 0x199c0b781db0cf2) (w 0x19bc0718395002a 0x4c34185590032 0x19ec1fa86810002 0x288a000c01f0716)) (q (w 0x10aa009c2fd005e 0x200ac561051a 0x564081400189a2 0x16cc28283ff057e) (w 0x626d80008033 0x81a00fc06d0111 0x7ba017ca210a42 0x250405a8151017e))))) (q (q (q (q (w 0x37c0104037833e 0x83202cc003041a 0x46402c406d81ae 0x1b4000820d0526) (w 0xab41528aa480b3 0x1b612581931432 0x20d40ee82eb1549 0x34c03683350662)) (q (w 0x1b612581931432 0x12dc2c980070eb9 0x166001800100b2 0x7a403381970049) (w 0x202012c3111126 0x504122813100c6 0x960c5802480c7 0x53203cc01b0355))) (q (q (w 0xdc450081610372 0x36410289c30f1a 0x1642b08a19045a 0x4b450c803c80fb) (w 0x1f602c807d065a 0x242044c007024d 0x1cac35b877d0b6a 0x1a3a048c10b0d36)) (q (w 0x2ae350814b0112 0x56c01783c70011 0x2fe38f870d0632 0x19c01b802b00e1) (w 0x2fe05f819f1126 0x1af435580890d51 0x37c21980ab017e 0x1f4048848b0216)))) (q (q (q (w 0x11a048c0d900b2 0x4b43a080bb01ba 0x45c1588335065a 0x19c0db404781be) (w 0x1af438f819f1126 0xfbc4eb40ab8d42 0xac419a82190922 0xbc0ad8008817f)) (q (w 0x11c05f80aa819b 0x2af40b284ef0866 0x86406f81cb1446 0xcd408b81ff01b2) (w 0xcb41588a25025a 0x42c245807d0122 0x1044031404780b2 0xfc32e86b50d32))) (q (q (w 0x18e003803f8e52 0x1e8a03ec4cd0175 0x17241d081e3088e 0x37c03c80b3092e) (w 0x36406a878d06e2 0x2b2c1168205007a 0xf62b080dd1432 0x1c9434a80b90d61)) (q (w 0x854151806380c6 0x42c18f816302e6 0x99203cc447089a 0x124429f83f3021a) (w 0x1e424740918f16 0x24401e84cd00c2 0x1e607580dd01aa 0x1e2030c06300c1))))))) (q (q (q (q (q (q (w 0xc419f406380ae 0x18615180608063 0x5a2031c03100c5 0x14ec1f982cb00c2) (w 0x1e2c06e84910a7e 0xf408584cd00c6 0x11c00080591432 0x8c0be8b1a80c3)) (q (w 0x41c1018343032e 0x1114151855b026e 0x1e0c35c869d127a 0x4b44a680db0e32) (w 0xf4085857700c2 0x36402c804701be 0x4b4036807c8047 0x11c01e8023065a))) (q (q (w 0x224389402380b2 0x1d8c3a987270ed6 0x1c940278710808f 0x3d2030c42d009f) (w 0x184023406381be 0x1c4a023c0df00c6 0x1c9c3598697004a 0x2c406f80610ea6)) (q (w 0x8c02c8001008e 0x18425b8092804b 0x8c000802501be 0x1d642168764804b) (w 0x3640118001004a 0x10ac06e837c804b 0x114c023c39f0832 0x1e341e2823080c3)))) (q (q (q (w 0x1d5c39a86b10e22 0x229c196812d085a 0x18a4030406381be 0x14402b85f90c26) (w 0x3b4196812d00c6 0xac43d18a370776 0x18e45381d280c3 0x98c29f83af0d81)) (q (w 0x158439c806300ae 0x10408f40638562 0x8643a0816501d6 0x21240138473037e) (w 0x18c03081050162 0x106196812d01be 0x1d5c3af802d0d61 0x79a016c0d9085a))) (q (q (w 0x1dac0138697006e 0xb43b187530e72 0x94196812d0082 0x9e00080590046) (w 0x1cd41e282330f19 0xb6196812d085a 0x14402b84cd02bd 0x1e8c51b83bb011e)) (q (w 0x7c32d40418562 0x4741e284350286 0x1a5c3a987390d66 0x1dc02080b1005a) (w 0xcb409682b1114e 0x1a5423d8138803f 0x364216875f0d62 0x30c388402d8162))))) (q (q (q (q (w 0x10b43af86b10d2a 0x104266801c8083 0x24c01682a901b2 0x401384b7003e) (w 0x7602c80250046 0x82200fc007173d 0x13c06e80570562 0x10b439a875901be)) (q (w 0x961e2813a8047 0x1a5401282270e49 0x1cd43ac80230162 0x402c801d085a) (w 0x364000842d0d62 0x58430780468047 0xf45008371043e 0x962b082051386))) (q (q (w 0x1d4a00fca19003e 0x8c50c801f004a 0x7e00e80590002 0x234a011c4d90039) (w 0x1d7c01187550032 0x7c00e8001085a 0xac439e803a804b 0x7402c84d9000e)) (q (w 0x1f045e58030804f 0x1d8439e810b007e 0x16401380070046 0x1a7200ec025003a) (w 0x1e0c14f85b50902 0x137c3b286b9025a 0x9400f8059003a 0x76012843301b2)))) (q (q (q (w 0x7433a842d0ced 0x4dc0d7401f8002 0x12422282a30c8e 0xf44008848d0102) (w 0x25433885290b9a 0x3842e380e500a6 0x704064866f1476 0x8144e1859b0a1a)) (q (w 0x158400f8a970cca 0x433a867d1432 0x7406b8681096e 0x1a0401b812a8023) (w 0x19d406b842d0cee 0x5a00fc01d0002 0x7433e8671164e 0x15c427340178496))) (q (q (w 0x62c46283c715ba 0x7c33780170b6a 0x1a0c105842d0cee 0x19d406b86810022) (w 0x1d2008c001003a 0x74008867b003a 0x600e800103a2 0x10bc00040118862)) (q (w 0x7600080178072 0x1ca00fc05b0001 0x2182011c5b301fa 0xd640ec84ed083a) (w 0x26c416f80f3001a 0x71c00f871f0ab2 0x1a407c40258942 0x27e432986490d1a)))))) (q (q (q (q (q (w 0x324388804d13ce 0x450c802503be 0xcb4001801d029e 0x4218801f1236) (w 0x3a4056816c804b 0x2c240e440278002 0x26c4282800d07c2 0x1e1c35d802d8ab2)) (q (w 0x9407184a5004e 0x9a018c003003a 0xe5405682a90146 0x247c00e800101d2) (w 0xcb4001814f0062 0x2141314027804a 0xc600080e904c2 0x440128771004d))) (q (q (w 0x1a40c280a8804b 0x23e43fa8908804f 0x1cc43c3827912d6 0xde00180250002) (w 0xc612580e50061 0x277a01dc01d015a 0x1ccc07186ab005a 0x51413e403d804a)) (q (w 0xd0c2da82e90056 0x38c3e9818b069a 0xa8c00e80ad0496 0x401e80370076) (w 0x62438640378022 0xee01280370e66 0x7c38f80fb1235 0x421880370076)))) (q (q (q (w 0x81450c858e806f 0x1f0c02985c712ca 0x7400180010e62 0xa8c0c583428077) (w 0x1e3401887d305d2 0xf600080e3015a 0xa8c0c582390b79 0xf4484813d0062)) (q (w 0x40018279003a 0xfe01280370076 0x16f40b283010329 0x3940008a19004e) (w 0x744f3866112ca 0x9c218875c804f 0x401d803d007e 0xc00e8037004a))) (q (q (w 0x9400f870c804f 0x2aa41a1401f804e 0x40a4818b006e 0xce429b4025803e) (w 0x285c1f283db042e 0x68428c819b090e 0x9c34680251162 0x402d801f0316)) (q (w 0x4218801d113e 0x7e00180270042 0x6cc05682b10061 0xc00f82dd003e) (w 0x1a6a010c001002e 0x1dec3be80ad013a 0xc268801f0002 0x1d7c04e8694804b))))) (q (q (q (q (w 0xb7400080ad004a 0x5c0108003003e 0x5e00084310002 0xcc2010c01f0365) (w 0x25dc08b85e30376 0x227c34d806f0d6e 0x1c5c3bb801d0eae 0xac400f80011432)) (q (w 0x1bc03586b0804b 0x53c2cc84d10b5e 0x7c0008a19113e 0x8401282b10006) (w 0x10bc01c4021802e 0xb740008021004f 0x42188003003e 0x5c00f85988043))) (q (q (w 0x3c0bf8080802f 0x59c0c581c3014a 0x8400f8017180a 0x1662007c0110002) (w 0x3c00f81b31476 0x46001801f05ba 0x7400f803d0b31 0x7c16e8011001e)) (q (w 0x4600084310006 0x9e400f80250e55 0x1bc34a40178022 0x1c940ef889f0d62) (w 0x450c84d10eb2 0x440078017004e 0x5e00084310002 0x760c881a904fd)))) (q (q (q (w 0x7c03489e70cbd 0x4d40a480ef0002 0x3a43ab889f0b5e 0x72010c001003e) (w 0x227c34a818b1552 0x10c4000802109a2 0x3c00b842f0072 0xc07880010022)) (q (w 0x4c00d400f803e 0x22008c00101d2 0x552004c099008a 0x6941f083e50c96) (w 0x14144c889b10806 0x5429440138a2a 0x13040eb8373079a 0x1e3c17f87cd0aba))) (q (q (w 0x10c446a84a109a6 0x7e44e1850d040a 0x3a400784db0006 0x240c340158002) (w 0xa8c53383cd088a 0xc43e1815f0a52 0x1c4451d818f0022 0x8144e188d509a6)) (q (w 0x4cc062856106e2 0x27e434a801507a6 0x3a426c800303f2 0x400784db0862) (w 0x15740f984c08013 0x541e981330012 0x1e34286869505d2 0x122c2ca89c313f2))))))))) (q (q (q (q (q (q (q (w 0x3a426d800303f2 0x421888d50942 0xc43884009801e 0x1a5432c81470026) (w 0x1f0c158889f1142 0x2354004849301f6 0x136c00181f90862 0x153400080e9001e)) (q (w 0x40138001001e 0x2621888d48003 0x3c2007c001018d 0x1a0406f804d0536) (w 0x3e0018001001e 0x4041b28b6f0115 0x46000808304a6 0xb9a009c4a50415))) (q (q (w 0x9540008035080e 0x32c171827702ea 0x56080800f0aee 0x28ec33840178002) (w 0x5e00780170037 0xa8c27782db095d 0x422787a314ce 0x12c15c88b6803b)) (q (w 0x199400e81790002 0x40400b804b0142 0x1f0a00bc001001e 0x423a401d89b6) (w 0x7451d800e803f 0x136c105401d802e 0x5c00e8021894a 0x40258020803b)))) (q (q (q (w 0x5200bc017003a 0x27a00ac0010096 0x20402a8109039a 0x32c1cc805f003e) (w 0x76000815b0266 0x2f3c0fb83731249 0xfdc28280051362 0x54c15a82a705d2)) (q (w 0x19644508a3911aa 0x1a540ad8759003a 0x38c1e98a19113e 0x3c02584310e4a) (w 0x5c00a84930002 0x2352002c01509b6 0x136c24984310032 0x5400b80050072))) (q (q (w 0xe2c01681b0800b 0x1a0c00980e30cce 0x4a00bc005002e 0x1600b84db000a) (w 0x4e12b80c102e9 0x1200bc0010141 0x4009400581be 0x6600388d48027)) (q (w 0x19d4107819d0021 0x4040fa840b03aa 0x13440b040118002 0x123c2c28205088e) (w 0x762b089c306e2 0x54337829b0361 0x4600080110716 0x1400884db03e9))))) (q (q (q (q (w 0x414d8008802b 0x136c00884a50416 0x2600280150022 0x7438f802d0b31) (w 0x1c4406c86a91432 0x24389800f000e 0x1c3884009800a 0x14004800789b6)) (q (w 0x11440f2815e8013 0xa8c3cd82748023 0x76451b819b0a32 0x1c5c109800d09de) (w 0x33c143800f094a 0x442006c0010202 0xa5c38680af0316 0x28dc00682a3120a))) (q (q (w 0x71c01184ef0e3e 0x1c4426885990426 0x15dc2528101085a 0x4004800f000a) (w 0x4ba002c005000e 0x6740da8071052a 0x20c009813f0102 0x6400082530202)) (q (w 0x1600080050536 0x7f2003c00102e9 0x413b40098002 0x3e00080ce801b) (w 0x34200ac0010181 0x412940198002 0x8e00082548043 0x21a012c0010591)))) (q (q (q (w 0x418740278002 0xc600083a6805b 0xf7201ac0010785 0x405e40378002) (w 0xee00084008073 0x8aa01ec001041d 0x403d403f8002 0x11600084b88083)) (q (w 0xae2023c0010599 0x402540498002 0x13e000817a8097 0x55a028c0010235) (w 0x40b840538002 0x15e00081a280ab 0x762000c001016d 0x6404040598046))) (q (q (w 0x13c0034015802a 0x1940bb40078032 0x13c006405b81de 0xec01e8081001b) (w 0x1740cc809a807b 0x20400c800c80bf 0x14402f81d8801b 0x20400780090046)) (q (w 0x11c01c8017009e 0x3e00280fe8013 0x15a006c03b0019 0x135c020401789b2) (w 0x8e001803e8033 0x68402a80590059 0x1451d85968073 0x6e06f80230036)))))) (q (q (q (q (q (w 0x2ac2011c19f0051 0xc0784029832e 0x324106403b896e 0xee00d804d0076) (w 0x1c5426684e9181d 0x11e00285610e1a 0x7404b84470c41 0x8b44b8848f0922)) (q (w 0x762b083711432 0x7411480050951 0x6e01d801b008e 0x760018005021d) (w 0x6f4089403b8036 0x8b42b08371040a 0xec00d80e71432 0x12c0e2401b800a))) (q (q (w 0xec020804c8077 0x12c219801b0716 0x24095403b8036 0x14025881d0096) (w 0x11e00d803b01be 0xe2c00480410449 0x6c02580470866 0xcb400b40098076)) (q (w 0x37c00280090036 0xe2c0208bea802f 0x5c0048693000a 0x1dca004c0050036) (w 0xca00bc0050006 0x37c0bc401b8012 0x1dc3b140338012 0x112c174870f006a)))) (q (q (q (w 0x1e8c19880ed08a2 0xa40168697056e 0x36435987650e72 0x1d842b084e902f2) (w 0x1c9c00d89730042 0x1c4c00080050012 0x1c4a00dc0090066 0x243b080330032)) (q (w 0x10bc004c0050036 0x37c00cc0050cf2 0x1e8c0088a368037 0x4600b8973056e) (w 0xa601080290059 0x5c15b80ed0021 0x1401487148023 0x4434c842d0d26))) (q (q (w 0x2406c86b50036 0x1ad2008c0050032 0x44394804901b2 0x4600280190012) (w 0x207200bc0210045 0x135c3dd8005085a 0x6600880090916 0x1400480df0871)) (q (w 0x6c00b81f08037 0x136400c80050012 0x1427a40098022 0x1c5406f80050cf2) (w 0x16a008c4cd000a 0x660998045003e 0x224200dc42d02f1 0x84200fc081004e))))) (q (q (q (q (w 0x8e2ad80210646 0x110a00ac015003d 0x5200fc0050012 0x67414240158ab6) (w 0x8c00ac02d002a 0xcb4003801f0ab6 0x4401084b70946 0x1c00a4011800a)) (q (w 0x1e011855b0042 0x14004858d0d05 0x56004871f01be 0x2a144a081510061) (w 0x8e00881fa803f 0x107400981ad003d 0x2401c80b5014e 0x8e1008023003f))) (q (q (w 0xfc011889f0035 0x246200dc0150006 0x38c00d80050032 0x2074002801b13ba) (w 0x6c48d80050036 0x20840bc4019800a 0xfc00c801b113e 0x3da00cc0050006)) (q (w 0x227c198871305d2 0x13400f868d120a 0xc00880df0e2e 0x62001c019002a) (w 0x14001891b01be 0x128c003877c8007 0x4400b80050012 0x232001c003065a)))) (q (q (q (w 0x1ccc015801300ce 0x2448b80090006 0xc3e14011800a 0x4e001870d0892) (w 0xd1402e80550619 0x19d4029803d002b 0x5e0c585b50096 0x16d402980150019)) (q (w 0x4c00b80430316 0xc33f400d8022 0x12c2194003800a 0x341c5848b0006) (w 0x3c0058c048027 0x1400885b50716 0xe009800d0006 0x6242518025000d))) (q (q (w 0xe00280110006 0x1400180091759 0x142418754800f 0x2426c80028013) (w 0xc06f8bea8013 0x145c001400b800a 0x2e0058008801b 0x2f5a007c01d0005)) (q (w 0x14001800901b2 0xd84202807e8013 0xbc066803702a2 0x1324192802104ce) (w 0x1400180070012 0x3c44f800c800f 0x4002800b000e 0x1434980030016))))))) (q (w 0xc349842d0006 0x136c0014001800a 0x2 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h28 h43 h44 h47 h52 h58 h59 h60 h64 h81 h92 h106 h107 h108 h120 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1133 21),Z2046,Z3602⟩,⟨(R Z296 u69 69),(R Z1389 u92 92),(R Z2429 u107 107),Z3938⟩,⟨(R Z669 u69 69),Z1571,(R u120 Z2794 120),Z4042⟩,⟨Z926,Z1798,(R (R Z3183 u58 58) u190 190),Z4159⟩⟩,⟨⟨(R u65 Z64 65),Z1194,(R u106 Z2150 106),Z3689⟩,⟨Z405,Z1496,(R u121 Z2516 121),Z3960⟩,⟨Z724,Z1596,Z2849,Z4065⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),Z3258,Z972⟩⟩,⟨⟨Z141,(R u120 Z1226 120),(R u101 Z2317 101),Z3854⟩,⟨(R u106 Z495 106),Z1525,(R Z2641 u116 116),Z3983⟩,⟨Z811,Z1648,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4089⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1934 101),Z3317,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z179,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2367 106),Z3916⟩,⟨(R u43 (R u11 Z528 11) 43),Z1546,(R u37 (R u21 Z2716 21) 37),Z4020⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z1749 106),(R u57 Z3106 57),Z4133⟩,⟨(R u21 Z1080 21),(R u101 Z1995 101),Z3424,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1157 85),(R u120 Z2051 120),Z3611⟩,⟨Z335,(R Z1393 u75 75),(R Z2434 u107 107),Z3943⟩,⟨Z690,Z1580,Z2799,Z4048⟩,⟨(R Z931 u81 81),(R Z1817 u107 107),Z3204,(R Z931 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),Z1213,(R u43 (R u11 Z2185 11) 43),Z3749⟩,⟨Z460,Z1506,(R (R Z2566 u58 58) u178 178),Z3965⟩,⟨(R Z771 u75 75),Z1603,(R u120 Z2888 120),Z4071⟩,⟨(R Z983 u81 81),(R u101 Z1892 101),Z3262,(R Z983 u81 81)⟩⟩,⟨⟨Z156,Z1235,Z2333,Z3896⟩,⟨(R u106 Z500 106),Z1532,(R Z2645 u116 116),Z3990⟩,⟨Z815,Z1656,(R u121 Z2938 121),Z4093⟩,⟨(R u21 Z1053 21),(R u101 Z1939 101),Z3322,(R u21 Z1053 21)⟩⟩,⟨⟨Z184,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2372 106),Z3920⟩,⟨Z565,Z1553,(R u101 (R u85 Z2742 85) 101),Z4026⟩,⟨Z897,Z1754,(R u57 Z3118 57),Z4139⟩,⟨(R u85 Z1103 85),(R u101 Z1999 101),Z3495,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1168 85),(R u120 Z2056 120),Z3649⟩,⟨(R Z352 u69 69),(R u21 Z1458 21),(R (R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64) u176 176),Z3947⟩,⟨Z710,Z1585,Z2824,Z4053⟩,⟨Z941,(R (R Z1840 u44 44) u164 164),(R Z3209 u122 122),Z941⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R u120 Z1217 120),(R u108 (R u106 Z2264 106) 108),Z3813⟩,⟨Z471,Z1513,(R (R Z2591 u116 116) u122 122),Z3969⟩,⟨(R Z775 u75 75),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u120 (R Z2907 u116 116) 120),Z4077⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1898 101),Z3294,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨Z161,(R u57 Z1248 57),Z2349,Z3901⟩,⟨(R u106 Z505 106),Z1538,(R u60 (R u52 Z2655 52) 60),Z4003⟩,⟨Z820,(R u37 (R u1 Z1672 1) 37),(R u121 Z2942 121),Z4102⟩,⟨(R u85 Z1064 85),(R u37 Z1961 37),Z3328,(R u85 Z1064 85)⟩⟩,⟨⟨Z261,(R (R Z1337 u92 92) u122 122),Z2379,Z3925⟩,⟨Z645,Z1558,Z2770,Z4032⟩,⟨Z903,Z1761,(R u121 Z3143 121),Z4143⟩,⟨(R u85 Z1108 85),Z2016,Z3519,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1182,(R u57 (R u43 Z2076 43) 57),Z3665⟩,⟨Z392,(R u85 Z1481 85),(R u108 Z2473 108),Z3953⟩,⟨Z720,Z1589,(R u120 Z2839 120),Z4059⟩,⟨Z968,(R u108 Z1859 108),(R (R (R Z3233 u59 59) u64 64) u191 191),Z968⟩⟩,⟨⟨(R u65 Z126 65),Z1222,(R (R Z2299 u47 47) u173 173),Z3821⟩,⟨(R Z484 u42 42),Z1517,(R u52 Z2600 52),Z3975⟩,⟨Z807,Z1636,(R u120 (R Z2911 u116 116) 120),Z4085⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1908 37),(R u120 Z3304 120),(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨Z174,(R u121 Z1274 121),(R u106 Z2361 106),Z3906⟩,⟨(R u43 (R u11 Z519 11) 43),Z1542,(R u60 (R u52 Z2662 52) 60),Z4015⟩,⟨Z828,(R u101 (R u65 Z1698 65) 101),(R u121 Z3036 121),Z4108⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z1983 u47 47) u167 167),Z3415,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z288,Z1341,Z2417,Z3932⟩,⟨Z656,Z1562,(R u120 Z2790 120),Z4036⟩,⟨Z922,(R u43 Z1782 43),Z3168,Z4149⟩,⟨(R u85 Z1112 85),Z2029,Z3525,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u21 Z1142 21),(R u120 Z2047 120),Z3606⟩,⟨(R Z298 u69 69),(R (R Z1390 u75 75) u92 92),(R Z2430 u107 107),Z3939⟩,⟨(R Z670 u69 69),Z1572,(R u120 Z2795 120),Z4043⟩,⟨Z927,Z1801,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4160⟩⟩,⟨⟨(R u65 Z66 65),Z1196,(R u108 (R u106 Z2156 106) 108),Z3694⟩,⟨(R u11 (R u1 Z408 1) 11),Z1500,(R Z2537 u81 81),Z3961⟩,⟨Z753,Z1597,Z2850,Z4066⟩,⟨Z979,(R u101 Z1889 101),Z3259,Z979⟩⟩,⟨⟨Z147,(R u120 Z1227 120),Z2325,Z3866⟩,⟨Z497,Z1527,(R Z2642 u116 116),Z3985⟩,⟨Z812,(R Z1653 u92 92),(R u121 Z2935 121),Z4090⟩,⟨(R u21 Z1045 21),(R u101 Z1936 101),Z3318,(R u21 Z1045 21)⟩⟩,⟨⟨Z180,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2368 106),Z3917⟩,⟨(R u43 (R u11 Z531 11) 43),Z1547,(R u37 (R u21 Z2719 21) 37),Z4021⟩,⟨(R u21 (R u1 Z849 1) 21),Z1750,(R u57 Z3111 57),Z4134⟩,⟨(R u21 Z1083 21),(R u101 Z1996 101),Z3488,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1159 85),Z2052,Z3612⟩,⟨Z343,Z1447,Z2435,Z3944⟩,⟨Z702,Z1582,Z2804,Z4049⟩,⟨(R Z932 u81 81),Z1818,(R Z3205 u122 122),(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),Z1214,(R (R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59) u171 171),Z3756⟩,⟨Z462,Z1507,Z2586,Z3966⟩,⟨(R Z772 u75 75),Z1605,(R u120 Z2889 120),Z4072⟩,⟨Z989,(R u101 Z1894 101),Z3263,Z989⟩⟩,⟨⟨Z158,(R u57 Z1239 57),Z2339,Z3897⟩,⟨(R u106 Z501 106),Z1533,Z2646,Z3993⟩,⟨Z816,(R Z1657 u92 92),(R u121 Z2939 121),Z4099⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1957,Z3323,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z185,Z1319,(R u106 Z2373 106),Z3922⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1554,(R u101 (R u85 Z2745 85) 101),Z4027⟩,⟨Z898,(R u106 Z1755 106),(R u121 Z3132 121),Z4140⟩,⟨(R u85 Z1104 85),(R u101 Z2000 101),Z3500,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1170 85),(R u120 Z2057 120),Z3651⟩,⟨Z353,(R Z1470 u157 157),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3948⟩,⟨Z714,Z1586,(R Z2829 u56 56),Z4056⟩,⟨Z954,(R u108 Z1846 108),(R Z3210 u122 122),Z954⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1218 120),(R (R u108 (R Z2274 u107 107) 108) u124 124),Z3816⟩,⟨Z473,Z1514,(R Z2592 u122 122),Z3972⟩,⟨Z804,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u120 (R Z2908 u116 116) 120),Z4078⟩,⟨Z1016,(R u101 Z1901 101),(R u120 Z3298 120),Z1016⟩⟩,⟨⟨Z164,(R u121 Z1265 121),(R Z2351 u42 42),Z3902⟩,⟨(R u11 Z515 11),Z1539,(R u60 (R u52 Z2656 52) 60),Z4005⟩,⟨Z822,(R u37 (R u1 Z1677 1) 37),(R u121 Z2943 121),Z4105⟩,⟨(R u85 Z1066 85),(R u37 Z1970 37),Z3351,(R u85 Z1066 85)⟩⟩,⟨⟨Z284,(R (R Z1338 u92 92) u122 122),Z2411,Z3927⟩,⟨Z647,Z1559,Z2771,Z4033⟩,⟨Z906,Z1765,(R u121 Z3144 121),Z4146⟩,⟨(R u85 Z1109 85),Z2020,Z3521,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1187,(R u121 (R u106 Z2096 106) 121),Z3666⟩,⟨Z401,(R u85 Z1482 85),Z2485,Z3954⟩,⟨Z721,Z1591,(R u120 Z2840 120),Z4060⟩,⟨Z969,(R u108 Z1862 108),(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191),Z969⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1223 120),(R u101 Z2304 101),Z3823⟩,⟨Z488,Z1518,Z2613,Z3979⟩,⟨Z808,Z1640,(R u57 Z2924 57),Z4086⟩,⟨(R Z1038 u116 116),(R u37 Z1913 37),(R u120 Z3305 120),(R Z1038 u116 116)⟩⟩,⟨⟨Z175,(R u121 Z1277 121),(R u106 Z2362 106),Z3909⟩,⟨(R u11 Z520 11),Z1543,(R u60 (R u52 Z2667 52) 60),Z4017⟩,⟨Z829,(R u101 (R u65 Z1703 65) 101),(R u121 Z3038 121),Z4109⟩,⟨Z1076,(R u101 Z1985 101),Z3417,Z1076⟩⟩,⟨⟨Z290,(R u11 Z1353 11),Z2418,Z3933⟩,⟨Z657,Z1563,(R u120 Z2791 120),Z4037⟩,⟨Z923,(R u43 Z1785 43),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4152⟩,⟨Z1129,(R Z2034 u56 56),Z3545,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1144 21),(R u120 Z2049 120),Z3608⟩,⟨Z331,(R (R Z1391 u75 75) u92 92),(R Z2431 u107 107),Z3940⟩,⟨Z671,Z1574,Z2796,Z4044⟩,⟨Z929,(R Z1813 u107 107),Z3198,Z4161⟩⟩,⟨⟨(R u65 Z67 65),Z1199,(R u108 (R u106 Z2158 106) 108),Z3742⟩,⟨(R Z455 u75 75),Z1501,Z2541,Z3963⟩,⟨Z754,Z1598,Z2858,Z4067⟩,⟨Z980,(R u101 Z1890 101),Z3260,Z980⟩⟩,⟨⟨Z152,(R u120 Z1228 120),Z2329,Z3868⟩,⟨(R u106 Z498 106),Z1529,(R Z2643 u116 116),Z3987⟩,⟨Z813,(R Z1654 u92 92),(R u121 Z2936 121),Z4091⟩,⟨(R u21 Z1046 21),(R u101 Z1937 101),Z3319,(R u21 Z1046 21)⟩⟩,⟨⟨Z181,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2370,Z3918⟩,⟨(R u43 (R u11 Z532 11) 43),Z1548,(R u37 (R u21 Z2720 21) 37),Z4022⟩,⟨Z883,(R u106 Z1752 106),(R u57 Z3112 57),Z4135⟩,⟨(R u21 Z1085 21),(R u101 Z1997 101),Z3489,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1166 85),(R u120 Z2053 120),Z3613⟩,⟨Z346,(R u21 Z1449 21),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3945⟩,⟨Z705,Z1583,Z2806,Z4050⟩,⟨(R Z934 u81 81),(R u52 Z1824 52),(R Z3206 u122 122),(R Z934 u81 81)⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u120 Z1215 120),(R u108 (R u106 Z2260 106) 108),Z3769⟩,⟨Z465,Z1511,(R (R Z2588 u116 116) u122 122),Z3967⟩,⟨(R Z773 u75 75),Z1606,(R u120 Z2901 120),Z4073⟩,⟨Z990,(R u101 Z1895 101),(R u120 Z3292 120),Z990⟩⟩,⟨⟨Z159,(R u57 Z1242 57),Z2343,Z3898⟩,⟨(R u106 Z503 106),Z1536,(R u60 (R u52 Z2649 52) 60),Z3999⟩,⟨Z818,(R Z1658 u92 92),(R u121 Z2940 121),Z4100⟩,⟨(R u85 Z1060 85),Z1958,Z3325,(R u85 Z1060 85)⟩⟩,⟨⟨Z186,Z1331,(R u106 Z2374 106),Z3923⟩,⟨(R u108 Z609 108),Z1556,(R u101 (R u85 Z2746 85) 101),Z4028⟩,⟨Z900,(R u106 Z1756 106),(R u121 Z3137 121),Z4141⟩,⟨(R u85 Z1106 85),Z2009,Z3501,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1171 85),Z2059,Z3661⟩,⟨Z372,(R u85 Z1475 85),(R u108 Z2462 108),Z3949⟩,⟨Z718,Z1587,(R u120 Z2837 120),Z4057⟩,⟨Z959,Z1851,Z3211,Z959⟩⟩,⟨⟨(R u65 Z117 65),Z1219,Z2276,Z3817⟩,⟨Z476,Z1515,(R (R Z2593 u116 116) u122 122),Z3973⟩,⟨Z805,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u120 Z2909 120),Z4079⟩,⟨Z1018,(R u101 (R Z1904 u69 69) 101),(R u120 Z3299 120),Z1018⟩⟩,⟨⟨Z172,(R u121 Z1268 121),(R Z2354 u42 42),Z3903⟩,⟨(R u43 (R u11 Z516 11) 43),Z1540,(R u52 Z2657 52),Z4006⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),(R u121 Z2944 121),Z4106⟩,⟨(R u85 Z1068 85),(R u37 Z1971 37),Z3352,(R u85 Z1068 85)⟩⟩,⟨⟨Z286,(R Z1339 u122 122),Z2412,Z3928⟩,⟨Z648,Z1560,(R Z2774 u56 56),Z4034⟩,⟨Z920,(R u43 Z1770 43),(R u121 Z3150 121),Z4147⟩,⟨(R u85 Z1110 85),Z2022,Z3522,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1190,(R u121 (R u106 Z2100 106) 121),Z3668⟩,⟨Z403,(R u85 Z1487 85),Z2488,Z3955⟩,⟨Z722,Z1592,(R u120 Z2841 120),Z4063⟩,⟨Z970,(R Z1867 u116 116),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191),Z970⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1224 120),(R u101 Z2310 101),Z3824⟩,⟨Z491,Z1519,Z2639,Z3980⟩,⟨Z809,Z1646,(R u57 Z2925 57),Z4087⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1932 101),Z3306,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨Z177,(R u121 Z1280 121),Z2365,Z3910⟩,⟨(R u43 (R u11 Z521 11) 43),Z1544,Z2700,Z4018⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R u121 Z3040 121),Z4112⟩,⟨(R u21 Z1077 21),(R u101 Z1986 101),Z3418,(R u21 Z1077 21)⟩⟩,⟨⟨Z291,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2424,Z3934⟩,⟨Z660,Z1566,(R u120 Z2792 120),Z4038⟩,⟨Z924,Z1788,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4153⟩,⟨(R u21 Z1130 21),(R u120 Z2043 120),Z3546,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),Z2050,Z3610⟩,⟨Z334,(R (R Z1392 u75 75) u92 92),(R Z2433 u107 107),Z3941⟩,⟨Z678,Z1579,Z2797,Z4045⟩,⟨(R Z930 u81 81),(R Z1815 u107 107),Z3199,Z4167⟩⟩,⟨⟨(R u65 Z68 65),(R Z1205 u56 56),(R (R u106 Z2168 106) u122 122),Z3746⟩,⟨Z459,Z1504,(R u52 Z2554 52),Z3964⟩,⟨Z766,Z1599,(R u120 Z2887 120),Z4070⟩,⟨Z982,(R u101 Z1891 101),Z3261,Z982⟩⟩,⟨⟨Z155,Z1229,Z2332,Z3895⟩,⟨Z499,Z1530,(R Z2644 u116 116),Z3989⟩,⟨Z814,(R Z1655 u92 92),(R u121 Z2937 121),Z4092⟩,⟨(R u21 Z1052 21),(R u101 Z1938 101),Z3321,(R u21 Z1052 21)⟩⟩,⟨⟨Z183,(R (R Z1313 u58 58) u154 154),Z2371,Z3919⟩,⟨(R u11 Z533 11),Z1550,(R u101 (R u85 Z2736 85) 101),Z4025⟩,⟨Z894,(R u106 Z1753 106),(R u57 Z3117 57),Z4136⟩,⟨(R Z1102 u150 150),(R u101 Z1998 101),Z3491,(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1167 85),(R u120 Z2054 120),Z3645⟩,⟨(R Z349 u69 69),(R u21 Z1455 21),(R (R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64) u176 176),Z3946⟩,⟨Z706,Z1584,Z2823,Z4052⟩,⟨Z936,Z1825,(R Z3207 u122 122),Z936⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),Z1216,(R u108 (R u106 Z2262 106) 108),Z3810⟩,⟨Z470,Z1512,(R (R Z2589 u116 116) u122 122),Z3968⟩,⟨Z774,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 (R Z2906 u116 116) 120),Z4074⟩,⟨Z1001,(R u101 Z1896 101),Z3293,Z1001⟩⟩,⟨⟨Z160,(R u57 Z1245 57),Z2345,Z3900⟩,⟨(R u106 Z504 106),Z1537,(R u52 Z2650 52),Z4001⟩,⟨Z819,Z1659,(R u121 Z2941 121),Z4101⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z3327,(R u85 Z1062 85)⟩⟩,⟨⟨Z187,(R (R Z1336 u92 92) u122 122),Z2375,Z3924⟩,⟨(R (R Z612 u75 75) u92 92),Z1557,Z2753,Z4029⟩,⟨Z901,(R u106 Z1758 106),(R u121 Z3138 121),Z4142⟩,⟨(R u85 Z1107 85),Z2011,Z3517,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1180,Z2064,Z3663⟩,⟨Z391,(R u85 Z1478 85),(R u108 Z2466 108),Z3952⟩,⟨Z719,Z1588,(R u120 Z2838 120),Z4058⟩,⟨Z967,(R u108 Z1853 108),(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191),Z967⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1221 120),(R u37 Z2281 37),Z3820⟩,⟨(R Z481 u42 42),Z1516,Z2594,Z3974⟩,⟨Z806,Z1634,(R u120 (R Z2910 u116 116) 120),Z4080⟩,⟨(R Z1036 u92 92),(R u37 Z1907 37),Z3300,(R Z1036 u92 92)⟩⟩,⟨⟨Z173,(R u121 Z1271 121),(R u106 Z2356 106),Z3905⟩,⟨(R u11 Z518 11),Z1541,(R u60 (R u52 Z2661 52) 60),Z4013⟩,⟨Z825,(R u101 (R u65 Z1692 65) 101),(R (R u121 Z2945 121) u122 122),Z4107⟩,⟨(R u85 Z1073 85),(R u37 Z1974 37),Z3412,(R u85 Z1073 85)⟩⟩,⟨⟨Z287,(R (R Z1340 u92 92) u122 122),Z2416,Z3931⟩,⟨Z650,Z1561,(R Z2776 u56 56),Z4035⟩,⟨Z921,(R u43 Z1773 43),Z3158,Z4148⟩,⟨(R u85 Z1111 85),Z2026,Z3524,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1193,(R u108 (R u106 Z2147 106) 108),Z3670⟩,⟨Z404,(R u85 Z1488 85),Z2511,Z3959⟩,⟨Z723,Z1595,(R u120 Z2842 120),Z4064⟩,⟨Z971,(R u37 Z1879 37),Z3246,Z971⟩⟩,⟨⟨(R Z139 u75 75),Z1225,(R u101 Z2311 101),Z3825⟩,⟨(R u106 Z492 106),Z1524,Z2640,Z3981⟩,⟨Z810,Z1647,(R u57 Z2928 57),Z4088⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1933 101),(R u120 Z3310 120),(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨Z178,Z1288,(R u106 Z2366 106),Z3911⟩,⟨(R u43 (R u11 Z522 11) 43),Z1545,(R u37 (R u21 Z2710 21) 37),Z4019⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,Z3105,Z4113⟩,⟨(R u21 Z1078 21),(R u101 Z1987 101),Z3420,(R u21 Z1078 21)⟩⟩,⟨⟨Z293,(R (R Z1388 u75 75) u92 92),Z2428,Z3935⟩,⟨(R Z668 u69 69),Z1569,(R u120 Z2793 120),Z4041⟩,⟨Z925,Z1797,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4158⟩,⟨(R u21 Z1131 21),(R u120 Z2045 120),Z3601,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
