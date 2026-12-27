import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648178307096) (lf 57349) (lf 57349)) (lf 876591) (lf 12101424440460528091144) (lf 17114800375)) (node (node (lf 9887797121270329483268) (lf 109963242962996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460905) (lf 114912724066449) (lf 141304224555201)) (node (node (lf 450585) (lf 126459138850916) (lf 450585) (lf 450585)) (lf 12819341499) (lf 139103053652125) (lf 3424565)) (node (lf 123705863938193) (lf 140200686117047) (lf 909419) (lf 3244397))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 1925327) (lf 17114833147)) (node (node (lf 96217938911367) (lf 12214689846) (lf 96217938911367) (lf 96217938911367)) (lf 1482805) (lf 1728661) (lf 3514795)) (node (node (lf 10404224882845128286226) (lf 17047576702) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221977629) (lf 23623114844) (lf 3375425)) (node (lf 88255274378863047984037892) (lf 175926223028272) (lf 15906480301) (lf 3473785))) (node (node (node (lf 13355786375) (lf 12080021539) (lf 13355786375) (lf 13355786375)) (lf 3154436111) (lf 15906480269) (lf 141304224653533)) (node (node (lf 12013707411) (lf 13422362691) (lf 12013707411) (lf 12013707411)) (lf 12819292327) (lf 6241869907) (lf 3227927)) (node (lf 121506572230797) (lf 106115557073053) (lf 125909316706469) (lf 3162443)) (node (lf 1368103) (lf 1859779) (lf 140203773452463) (lf 3539327))) (node (node (node (lf 79791760605864921497911300) (lf 105564391079976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416605737) (lf 14966972559) (lf 9445881521099733975230)) (node (node (lf 12147925139) (lf 17047249022) (lf 12147925139) (lf 12147925139)) (lf 16711590057) (lf 12839366271999406604316) (lf 3309863)) (node (lf 8191210140627843104910) (lf 35738356211743) (lf 1108012517094375590) (lf 3178845)) (node (lf 819750800968704134) (lf 4899528711) (lf 1007699) (lf 86871619387416)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 14027399365) (lf 17114783927)) (node (node (lf 112710479126669) (lf 12080472116) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 15101206729) (lf 9482770506747171569856)) (node (node (lf 3691241479) (lf 138553766936676) (lf 3691241479) (lf 3691241479)) (lf 12819325083) (lf 140202833862863) (lf 3408183)) (node (lf 8265006124671624741008) (lf 105015911309471) (lf 1958123) (lf 3244399))) (node (node (node (lf 11074117765) (lf 100066161770526) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 1679437) (lf 17114816699)) (node (node (lf 44533509398537) (lf 139650191573046) (lf 44533509398537) (lf 44533509398537)) (lf 1387137825643986964) (lf 120960373522580) (lf 3211529)) (node (lf 102814874558611) (lf 68723839311901) (lf 15101321425) (lf 3506497)) (node (lf 99517145063557) (lf 17248559295) (lf 9298226494919463764140) (lf 3219847))) (node (node (node (lf 891803995215036551) (lf 1597475) (lf 891803995215036551) (lf 891803995215036551)) (lf 91277957943850287122137102) (lf 7449747535) (lf 1153060609606910140)) (node (node (lf 15944596496403) (lf 15301640259) (lf 15944596496403) (lf 15944596496403)) (lf 12282405017) (lf 14832853147) (lf 3490073)) (node (lf 8117288054694580748428) (lf 139100905971885) (lf 125909249589412) (lf 3293515)) (node (lf 56628540203047) (lf 13758963909) (lf 17248936173) (lf 92368640737296))) (node (node (node (lf 92919001325703) (lf 123156577386536) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783081) (lf 53331750412361) (lf 141304359002361)) (node (node (lf 12147957909) (lf 13422649416) (lf 12147957909) (lf 12147957909)) (lf 16711688345) (lf 16980353243) (lf 3195179)) (node (lf 88521357631633) (lf 69823350956063) (lf 6913040457) (lf 3375457)) (node (lf 3288670217) (lf 98531217785703672605851654) (lf 1666398938913718322) (lf 100065759117336)))) (node (node (node (node (lf 1597575) (lf 109961632350236) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 745551) (lf 3080313)) (node (node (lf 918828891648401540) (lf 139650057355316) (lf 918828891648401540) (lf 918828891648401540)) (lf 92484965266054652776169490) (lf 1728595) (lf 3227907)) (node (node (lf 10256632915856673882118) (lf 136354877866086) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 9224227824150620029082) (lf 140202699514015) (lf 3244349)) (node (lf 811043) (lf 140200551833775) (lf 68726792429645) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 123155906297886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992653) (lf 14027432133) (lf 68727731888189)) (node (node (lf 114908697043081) (lf 123158187999296) (lf 114908697043081) (lf 114908697043081)) (lf 12148056213) (lf 2040033) (lf 3457297)) (node (lf 981886983952621714) (lf 95509714830349899919622172) (lf 1859683) (lf 3342661)) (node (lf 125906229502117) (lf 1597507) (lf 13503516619794991923246) (lf 3441021))) (node (node (node (lf 13745036271621) (lf 15435874339) (lf 13745036271621) (lf 13745036271621)) (lf 11745419407) (lf 12322920481182758518798) (lf 2089087)) (node (node (lf 29139004497941) (lf 876611) (lf 29139004497941) (lf 29139004497941)) (lf 16711688375) (lf 16846119067) (lf 3391773)) (node (lf 8117414157133615890572) (lf 9298023808194401697964) (lf 7449927751) (lf 3178833)) (node (lf 127005338443943) (lf 125907571875973) (lf 17248919761) (lf 13087408144))) (node (node (node (lf 110510650499205) (lf 15771959336) (lf 110510650499205) (lf 110510650499205)) (lf 12953460911) (lf 53331750363153) (lf 17249067257)) (node (node (lf 12147925125) (lf 139651399532616) (lf 12147925125) (lf 12147925125)) (lf 1116998272919437464) (lf 16980386013) (lf 3326251)) (node (lf 106113677910169) (lf 69823216672799) (lf 6912811049) (lf 3490145)) (node (lf 11879653543) (lf 127007486173319) (lf 2023603) (lf 109961363914776)))) (node (node (node (node (lf 1409359877) (lf 10469859356) (lf 1409359877) (lf 1409359877)) (lf 3288703013) (lf 1794253) (lf 8389615707)) (node (node (lf 9961593105864873598982) (lf 109963377180726) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12550856883) (lf 1728659) (lf 3326211)) (node (node (lf 1253525) (lf 16644923512) (lf 1253525) (lf 1253525)) (lf 68723839311931) (lf 1144037465621381278) (lf 3277119)) (node (lf 55528894308389) (lf 9371810785588751548590) (lf 15906676941) (lf 3375481))) (node (node (node (lf 319495) (lf 136350046027806) (lf 319495) (lf 319495)) (lf 1433647) (lf 15906480325) (lf 1711436586065559612)) (node (node (lf 7674638256168252850312) (lf 15772155968) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228309043) (lf 2039961) (lf 3277077)) (node (lf 10478164998020038606868) (lf 139100906021045) (lf 1876069) (lf 3375433)) (node (lf 1026919682631073957) (lf 811075) (lf 17114718415) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 16912449571) (lf 22541666230281) (lf 22541666230281)) (lf 8781505959783715618958) (lf 14966972615) (lf 210015244632126)) (node (node (lf 10182836931262867980292) (lf 16644595832) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12953493673) (lf 53332555816989) (lf 3227941)) (node (lf 122606352326811) (lf 35738356244535) (lf 131407143297191) (lf 3424599)) (node (lf 100617059360903) (lf 8412634141899923931268) (lf 130857723101360) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 100067638165556) (lf 110511187435657) (lf 110511187435657)) (lf 11879686313) (lf 15101206735) (lf 17249050873)) (node (node (lf 3691241497) (lf 15772418144) (lf 3691241497) (lf 3691241497)) (lf 1531963) (lf 139103322218653) (lf 3244337)) (node (lf 123708011454623) (lf 106115691405471) (lf 8120770601) (lf 3309923)) (node (lf 792726454291169416) (lf 5436416071) (lf 1859795) (lf 10201423896))))) (node (node (node (node (node (lf 286725) (lf 86871887822876) (lf 286725) (lf 286725)) (lf 483363) (lf 13490512069) (lf 16712130791)) (node (node (lf 86321394720901) (lf 123157382692916) (lf 86321394720901) (lf 86321394720901)) (lf 11879653521) (lf 15101206733) (lf 17249018081)) (node (node (lf 3691241491) (lf 15301697636) (lf 3691241491) (lf 3691241491)) (lf 12685107379) (lf 9298167940976811278492) (lf 3506485)) (node (lf 123708011454621) (lf 106115691307167) (lf 876643) (lf 3309933))) (node (node (node (lf 9463472261) (lf 10603487262) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 1794243) (lf 16980599003)) (node (node (lf 113811198828687) (lf 15772074038) (lf 113811198828687) (lf 113811198828687)) (lf 11363464594523139899412) (lf 1810629) (lf 3547567)) (node (node (lf 87421711769747) (lf 138555109113976) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311925) (lf 23623114832) (lf 3408193)) (node (lf 99517413531813) (lf 175926223011888) (lf 139104127590605) (lf 3506553))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 8707854109071898083468) (lf 141304224522429)) (node (node (lf 12013756563) (lf 13423370312) (lf 12013756563) (lf 12013756563)) (lf 1107989974220161190) (lf 12765696388745191374874) (lf 3375385)) (node (lf 103914386137229) (lf 139101174472877) (lf 130307497435301) (lf 3195211)) (node (lf 30239724216359) (lf 1613893) (lf 131407143362735) (lf 83572547584016))) (node (node (node (lf 84122371432583) (lf 11274838056) (lf 84122371432583) (lf 84122371432583)) (lf 35737416605713) (lf 16040714383) (lf 9445881521099197104318)) (node (node (lf 86321931657349) (lf 123158724870216) (lf 86321931657349) (lf 86321931657349)) (lf 16711590041) (lf 12839492372788972978204) (lf 3326247)) (node (lf 999903581619609742) (lf 69823350956087) (lf 1108016365720617126) (lf 3277149)) (node (lf 1035923583082487942) (lf 6912860231) (lf 1007667) (lf 10200834072)))) (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 14027399305) (lf 16577781943)) (node (node (lf 95118293049477) (lf 15772057652) (lf 95118293049477) (lf 95118293049477)) (lf 3691421747) (lf 14027399313) (lf 3162371)) (node (node (lf 253959) (lf 139653278580836) (lf 253959) (lf 253959)) (lf 16845889723) (lf 123710025097375) (lf 3424567)) (node (lf 303139) (lf 140200551866551) (lf 1925347) (lf 3285391))) (node (node (node (lf 13221601413) (lf 105563719991326) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 6241787981) (lf 16846119099)) (node (node (lf 10035244958226898321416) (lf 12885450816) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1387141674136010772) (lf 680007) (lf 3244301)) (node (lf 120407194820755) (lf 33538661785629) (lf 17248821471) (lf 3522881)) (node (lf 125906229469349) (lf 12953559217) (lf 1957999) (lf 3375485))) (node (node (node (lf 1122313) (lf 13422362659) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 7449731143) (lf 1153060609606779068)) (node (node (lf 29138736029715) (lf 15302418532) (lf 29138736029715) (lf 29138736029715)) (lf 16711606453) (lf 14967070931) (lf 3522841)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 1062975421309026468) (lf 3342667)) (node (lf 88859811084653856798556166) (lf 125907840344261) (lf 16040960209) (lf 98965710602256))) (node (node (node (lf 110512261111943) (lf 125355600674856) (lf 110512261111943) (lf 110512261111943)) (lf 97318524493969) (lf 53331750412305) (lf 17249067261)) (node (node (lf 99516339626117) (lf 15772221512) (lf 99516339626117) (lf 99516339626117)) (lf 16711491737) (lf 14832853149) (lf 3244331)) (node (lf 106113677910173) (lf 69823216705591) (lf 6913040425) (lf 3408225)) (node (lf 10920688686960707141640) (lf 127007486189767) (lf 2056439) (lf 105563317338136)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 1925307) (lf 12175328519692063703106) (lf 2105593)) (node (node (lf 918828892453732493) (lf 105565330604086) (lf 918828892453732493) (lf 918828892453732493)) (lf 12282405043) (lf 745555) (lf 3252619)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 1144037465621479630) (lf 3162431)) (node (lf 1351717) (lf 140200551833759) (lf 68726792429613) (lf 3359091))) (node (node (node (lf 1105927) (lf 125354929586206) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 14832771277) (lf 68726792364093)) (node (node (lf 6493974569610265067656) (lf 125357211287616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996881045) (lf 1843353) (lf 3522833)) (node (lf 1286173) (lf 106115557187741) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 125905692565637) (lf 565315) (lf 17114718439) (lf 3506557))) (node (node (node (lf 22541666164741) (lf 876579) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 14027448519) (lf 210015244730478)) (node (node (lf 29138736029701) (lf 1925187) (lf 29138736029701) (lf 29138736029701)) (lf 12282306713) (lf 9224371956933029675162) (lf 3359007)) (node (lf 1302559) (lf 9298023808194401697948) (lf 7449927719) (lf 3293521)) (node (lf 100616656707719) (lf 15369609413) (lf 15906513073) (lf 109960827043856))) (node (node (node (lf 92919001325701) (lf 136350717116456) (lf 92919001325701) (lf 92919001325701)) (lf 11879702673) (lf 12396576851988690042896) (lf 17249067233)) (node (node (lf 6641530511650192507012) (lf 125359358771296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1116992775226982552) (lf 15101304989) (lf 3457327)) (node (lf 123705863954585) (lf 96111964126363120197550110) (lf 8121000009) (lf 3514795)) (node (lf 11342766217) (lf 927851487757353094) (lf 2056419) (lf 123155503644696)))) (node (node (node (node (lf 2483101701) (lf 15771861020) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 1925325) (lf 8389615675)) (node (node (lf 87420906365063) (lf 123157516910646) (lf 87420906365063) (lf 87420906365063)) (lf 12282388627) (lf 14698569875) (lf 3350935)) (node (node (lf 1319065) (lf 16912449643) (lf 1319065) (lf 1319065)) (lf 33539064504349) (lf 1144036915530023070) (lf 3309887)) (node (lf 29140078338053) (lf 1581121) (lf 15906676909) (lf 3408249))) (node (node (node (lf 581639) (lf 138549069316126) (lf 581639) (lf 581639)) (lf 3288719399) (lf 13758931085) (lf 14020088513050138345532)) (node (node (lf 7674638256168252833928) (lf 136352327729216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228309031) (lf 16711950537) (lf 3293461)) (node (lf 10478164998020038606860) (lf 139100906021021) (lf 7315693605) (lf 3408201)) (node (lf 1026915284316102788) (lf 1614019) (lf 17114718383) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 17046683683) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 16040714439) (lf 141304358756543)) (node (node (lf 10268876947) (lf 16912449603) (lf 10268876947) (lf 10268876947)) (lf 12953493657) (lf 68725987057741) (lf 3309861)) (node (lf 855771900802187406) (lf 35738356244511) (lf 1108016365720846534) (lf 3490135)) (node (lf 127005875364007) (lf 1630279) (lf 1153052362329948336) (lf 138548129792016))) (node (node (node (lf 110512261177481) (lf 105565196386356) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766673) (lf 123709085573265) (lf 141304224751809)) (node (node (lf 253977) (lf 136354475212896) (lf 253977) (lf 253977)) (lf 4228358203) (lf 16980353229) (lf 3309875)) (node (lf 88521223381137) (lf 140200686117051) (lf 1621361843396968488) (lf 3391845)) (node (lf 385069) (lf 44535120453641) (lf 1859763) (lf 15771828248))))) (node (node (node (node (node (lf 286739) (lf 10469269532) (lf 286739) (lf 286739)) (lf 876603) (lf 14027399367) (lf 16712130743)) (node (node (lf 112709673787525) (lf 125356405981236) (lf 112709673787525) (lf 112709673787525)) (lf 12953460881) (lf 123709085556881) (lf 17249018049)) (node (node (lf 253971) (lf 15772450916) (lf 253971) (lf 253971)) (lf 12685107355) (lf 140202833862875) (lf 3522869)) (node (lf 123708011454617) (lf 140200686117039) (lf 1007723) (lf 3342701))) (node (node (node (lf 10000343173) (lf 92369580261406) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 1925339) (lf 16980598971)) (node (node (lf 927837190414786694) (lf 136351656640566) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387141674136125476) (lf 1810581) (lf 3383707)) (node (node (lf 102815008792731) (lf 139654620758136) (lf 102815008792731) (lf 102815008792731)) (lf 35738221912093) (lf 193520556802128) (lf 3440961)) (node (lf 95119098552453) (lf 12953575613) (lf 139104127590573) (lf 3539321))) (node (node (node (lf 13355835527) (lf 12885426211) (lf 13355835527) (lf 13355835527)) (lf 4228243471) (lf 1695823) (lf 139104127525053)) (node (node (lf 945853788618653843) (lf 15033172035) (lf 945853788618653843) (lf 945853788618653843)) (lf 12953510069) (lf 14967087323) (lf 3408153)) (node (lf 121508719730829) (lf 139101174472861) (lf 129757741859012) (lf 3244363)) (node (lf 30239321546759) (lf 11953832472922519257092) (lf 140203773255855) (lf 85771570872336))) (node (node (node (lf 92918464454791) (lf 13087604776) (lf 92918464454791) (lf 92918464454791)) (lf 35737416572945) (lf 8781650092566125265038) (lf 9445881518900173848766)) (node (node (lf 10537345173) (lf 125357748158536) (lf 10537345173) (lf 10537345173)) (lf 12953395353) (lf 15101305051) (lf 3522857)) (node (lf 999903581552459918) (lf 35738356146207) (lf 9076870067985174806694) (lf 3342685)) (node (lf 1384489) (lf 5302181895) (lf 811091) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 936859236700815496) (lf 1144050661371723958)) (node (node (lf 112710479093893) (lf 136351522422836) (lf 112710479093893) (lf 112710479093893)) (lf 3959857203) (lf 15101206673) (lf 3187075)) (node (node (lf 450591) (lf 15435915366) (lf 450591) (lf 450591)) (lf 12550824091) (lf 140202833862815) (lf 3506487)) (node (lf 319523) (lf 140200551866527) (lf 2056427) (lf 3309935))) (node (node (node (lf 11074183301) (lf 13087522846) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 7315529805) (lf 9372081034554964132026)) (node (node (lf 10035389090457605734408) (lf 13087801408) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12148170917) (lf 22951903302) (lf 3211535)) (node (lf 120409073901723) (lf 68723570810925) (lf 17248821469) (lf 3547567)) (node (lf 125905424130181) (lf 17248559293) (lf 69826438291535) (lf 3391869))) (node (node (node (lf 22541129293831) (lf 15033172003) (lf 22541129293831) (lf 22541129293831)) (lf 12819243183) (lf 5302181903) (lf 1139548160517701820)) (node (node (lf 29139004465171) (lf 15435874371) (lf 29139004465171) (lf 29139004465171)) (lf 12953510057) (lf 14967070875) (lf 3293467)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 129757741613220) (lf 3359055)) (node (lf 88859811120685952352403462) (lf 15369576645) (lf 16040960177) (lf 100065222246416))) (node (node (node (lf 84122371432581) (lf 126455112319016) (lf 84122371432581) (lf 84122371432581)) (lf 11879702697) (lf 53331750395977) (lf 141304359002337)) (node (node (lf 10537312389) (lf 136352864600136) (lf 10537312389) (lf 10537312389)) (lf 864791196094234776) (lf 139103053766813) (lf 3260715)) (node (lf 123705863954589) (lf 69823216705567) (lf 8121016393) (lf 3440993)) (node (lf 97318121824421) (lf 113812943986823) (lf 2023651) (lf 10201096216)))) (node (node (node (node (lf 106662426886276) (lf 125354795368476) (lf 106662426886276) (lf 106662426886276)) (lf 128655344124076) (lf 1695949) (lf 2056315)) (node (node (lf 918828892453707908) (lf 12214362166) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550840499) (lf 679955) (lf 3260675)) (node (node (lf 1677893641) (lf 139653412798566) (lf 1677893641) (lf 1677893641)) (lf 35738222026805) (lf 1008928926708908190) (lf 3211583)) (node (lf 29140078370853) (lf 140200551768223) (lf 13429720636300764741676) (lf 3391859))) (node (node (node (lf 73735) (lf 126454441230366) (lf 73735) (lf 73735)) (lf 15906218125) (lf 15906513101) (lf 1711436586065690716)) (node (node (lf 7674566190327676371080) (lf 126456722931776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846776247694688404) (lf 2040009) (lf 3178773)) (node (lf 51129237069845) (lf 139101174472891) (lf 15504023779) (lf 3293511)) (node (lf 125906229436549) (lf 581699) (lf 16040911055) (lf 3539325))) (node (node (node (lf 40133852209157) (lf 1925155) (lf 40133852209157) (lf 40133852209157)) (lf 16040583343) (lf 14966989007) (lf 1720444884832075838)) (node (node (lf 29139004465157) (lf 1597547) (lf 29139004465157) (lf 29139004465157)) (lf 16711606441) (lf 1810525) (lf 3178789)) (node (lf 1288063580369010702) (lf 9298023808193998979228) (lf 61029808136231) (lf 3359063)) (node (lf 127005875314855) (lf 13758931077) (lf 140753462198480) (lf 123154966773776))) (node (node (node (lf 110512261111941) (lf 138549740404776) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766697) (lf 14027448521) (lf 17249067201)) (node (node (lf 3691192339) (lf 126458870415456) (lf 3691192339) (lf 3691192339)) (lf 1116998272919339160) (lf 139103322218701) (lf 3178801)) (node (lf 106113677910161) (lf 96114251522628260181950494) (lf 8120999977) (lf 3539297)) (node (lf 11879653541) (lf 1035941177349128326) (lf 2056403) (lf 125354526933016)))) (node (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 1695939) (lf 8523833435)) (node (node (lf 96217938927759) (lf 125356540198966) (lf 96217938927759) (lf 96217938927759)) (lf 12550824083) (lf 1810643) (lf 3416479)) (node (node (lf 1253513) (lf 16913358972) (lf 1253513) (lf 1253513)) (lf 68723570860085) (lf 1843297) (lf 3326271)) (node (lf 55528894341157) (lf 1441187619047702576) (lf 16980484301) (lf 3424633))) (node (node (node (lf 9597689991) (lf 139648580960286) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 15906611405) (lf 1711436585126035516)) (node (node (lf 172051) (lf 138551351017536) (lf 172051) (lf 172051)) (lf 1396149973036711974) (lf 136354475868312) (lf 3326229)) (node (lf 86322065875085) (lf 106115557138589) (lf 13134568224772871192612) (lf 3424585)) (node (lf 1026919682362613892) (lf 1630403) (lf 16040714415) (lf 3441023))) (node (node (node (lf 40134926016521) (lf 98967321215016) (lf 40134926016521) (lf 40134926016521)) (lf 35737416622121) (lf 13893165199) (lf 9445881521099734106334)) (node (node (lf 99516339626131) (lf 16913031292) (lf 99516339626131) (lf 99516339626131)) (lf 16711688373) (lf 53332555702301) (lf 3211559)) (node (lf 999887088878043278) (lf 69823350956091) (lf 1108016365720846502) (lf 3359067)) (node (lf 127005338427527) (lf 5302198343) (lf 140753461969072) (lf 139647641436176))) (node (node (node (lf 110512261243017) (lf 12080144436) (lf 110512261243017) (lf 110512261243017)) (lf 12953460909) (lf 14027448465) (lf 17249050849)) (node (node (lf 3691192327) (lf 138553498501216) (lf 3691192327) (lf 3691192327)) (lf 4094124059) (lf 14832738461) (lf 3375413)) (node (lf 123705863938201) (lf 106115691372719) (lf 1925227) (lf 3342697)) (node (lf 368675) (lf 4899528713) (lf 1728691) (lf 136349643374616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 114912455614601) (lf 17114783975)) (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 7084346957107568115856) (lf 14027432081) (lf 17248821441)) (node (node (lf 450579) (lf 136354743648356) (lf 450579) (lf 450579)) (lf 12819325107) (lf 123710025195679) (lf 3359031)) (node (lf 123708011454609) (lf 140200686117023) (lf 1941739) (lf 3211631))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (lf 11879686285) (lf 1053962173398220994) (lf 17114816731)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 1387141674136125460) (lf 1613973) (lf 3178761)) (node (node (lf 120407194837147) (lf 139654889193596) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311917) (lf 15101321437) (lf 3473729)) (node (lf 125905692598437) (lf 12953575601) (lf 139104127393965) (lf 3187075))) (node (node (node (lf 13356032135) (lf 548899) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 5436465223) (lf 1153060609606910172)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 12282405033) (lf 16846135515) (lf 3424537)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 129757741858980) (lf 3260747)) (node (lf 56628540153895) (lf 11953940561512599404548) (lf 9372022478413690945710) (lf 86871082516496))) (node (node (node (lf 110510650499207) (lf 109962437656616) (lf 110510650499207) (lf 110510650499207)) (lf 11215841098488869093392) (lf 1712209) (lf 9408965512754617893054)) (node (node (lf 10268876933) (lf 126457259802696) (lf 10268876933) (lf 10268876933)) (lf 16711688361) (lf 139103322218715) (lf 3162411)) (node (lf 88521357631641) (lf 69823350956079) (lf 8121016421) (lf 3318163)) (node (lf 26940786663461) (lf 6912794631) (lf 679987) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 647235) (lf 2039929)) (node (node (lf 112711552966797) (lf 138550545711156) (lf 112711552966797) (lf 112711552966797)) (lf 3557187603) (lf 8265082710607389065360) (lf 3195139)) (node (node (lf 450567) (lf 15772467302) (lf 450567) (lf 450567)) (lf 16845856923) (lf 140202699612319) (lf 3522871)) (node (lf 417827) (lf 105015642808479) (lf 1941613) (lf 3342703))) (node (node (node (lf 13221798021) (lf 109961766567966) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 7315628109) (lf 2072701)) (node (node (lf 97316510998665) (lf 109964048269376) (lf 97316510998665) (lf 97316510998665)) (lf 12685058213) (lf 1843401) (lf 3244303)) (node (lf 981886983818403986) (lf 68723570810909) (lf 9445746397716005126304) (lf 3178821)) (node (lf 99517413499013) (lf 9445602264933595480224) (lf 69826438291503) (lf 3416479))) (node (node (node (lf 40133852209159) (lf 15301640227) (lf 40133852209159) (lf 40133852209159)) (lf 12819226791) (lf 7449731087) (lf 1153060608667254972)) (node (node (lf 15944596496389) (lf 15436636262) (lf 15944596496389) (lf 15944596496389)) (lf 12953510041) (lf 14698569883) (lf 3375389)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 1892455) (lf 3457359)) (node (lf 100617059377319) (lf 13490495621) (lf 17248936145) (lf 105562780467216))) (node (node (node (lf 92918464454789) (lf 11275165736) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783057) (lf 53331750395921) (lf 141304359002305)) (node (node (lf 12147990677) (lf 138551887888456) (lf 12147990677) (lf 12147990677)) (lf 1116998272919437480) (lf 15101305037) (lf 3309867)) (node (lf 88521357598865) (lf 69823216672815) (lf 8121016361) (lf 3473761)) (node (lf 11342766245) (lf 127007083520135) (lf 2023635) (lf 13087473688)))) (node (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 1679555) (lf 8523849851)) (node (node (lf 9961448981879765196806) (lf 13087719478) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 12148170899) (lf 1794259) (lf 3293443)) (node (node (lf 153933305774088) (lf 16643981419) (lf 153933305774088) (lf 153933305774088)) (lf 35738222026781) (lf 1144037465621479582) (lf 3244351)) (node (lf 29139809902597) (lf 7084410014100092207262) (lf 16980484325) (lf 3252619))) (node (node (node (lf 122887) (lf 10604077086) (lf 122887) (lf 122887)) (lf 8707709976289488437388) (lf 14832738501) (lf 1711436586065690684)) (node (node (lf 7674638256168252850316) (lf 12885778496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499191) (lf 1646745) (lf 3227925)) (node (lf 51131384569877) (lf 103916399665309) (lf 1053968771944571074) (lf 3342663)) (node (lf 810742502202318980) (lf 680003) (lf 16040911023) (lf 3359103))) (node (node (node (lf 40134925950981) (lf 16643981347) (lf 40134925950981) (lf 40134925950981)) (lf 16040452239) (lf 16040730831) (lf 210015244730430)) (node (node (lf 10182728842672787832836) (lf 16643981379) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16711606425) (lf 68725987057755) (lf 3195173)) (node (lf 105014166282395) (lf 1564735) (lf 127008828350631) (lf 3408215)) (node (lf 127004935774343) (lf 15369543813) (lf 140753462198448) (lf 125353990062096))) (node (node (node (lf 92919001391241) (lf 139649252048936) (lf 92919001391241) (lf 92919001391241)) (lf 97318390276241) (lf 114912858284177) (lf 141304358772929)) (node (node (lf 204819) (lf 15033262176) (lf 204819) (lf 204819)) (lf 1116998272785121432) (lf 123709890863261) (lf 3211569)) (node (lf 123705863954577) (lf 106115691405495) (lf 6778593321) (lf 3228003)) (node (lf 11342749833) (lf 1646665) (lf 2056371) (lf 126454038577176)))) (node (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 7315234853) (lf 1794255) (lf 8523833403)) (node (node (lf 113810124972175) (lf 126456051843126) (lf 113810124972175) (lf 113810124972175)) (lf 837769598330101906) (lf 1728709) (lf 3449251)) (node (node (lf 1269787) (lf 17046683755) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 193520556802128) (lf 3350935)) (node (lf 55528894275589) (lf 175926223028284) (lf 16980484269) (lf 3449251))) (node (node (node (lf 11208302727) (lf 11274616867) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 14832738445) (lf 139105067180221)) (node (node (lf 10403094675) (lf 139650862661696) (lf 10403094675) (lf 10403094675)) (lf 12282388647) (lf 1794139) (lf 3211543)) (node (lf 103914386186381) (lf 139101174472885) (lf 130307497681061) (lf 3490121)) (node (lf 1026919682631049348) (lf 1728707) (lf 140203773452495) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 100066832859176) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622097) (lf 16040845519) (lf 9445881521099734106302)) (node (node (lf 10537312403) (lf 17046683715) (lf 10537312403) (lf 10537312403)) (lf 12148088985) (lf 68725987057693) (lf 3227943)) (node (lf 999903581619609754) (lf 35738356211759) (lf 1071983720075411622) (lf 3440987)) (node (lf 127005875298439) (lf 6912811079) (lf 140753327751344) (lf 85772107743256))) (node (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (lf 11879686289) (lf 14027432137) (lf 17249050817)) (node (node (lf 204807) (lf 139653010145376) (lf 204807) (lf 204807)) (lf 4228341811) (lf 16980353181) (lf 3391797)) (node (lf 106113677893777) (lf 106115691372703) (lf 893035) (lf 3178861)) (node (lf 483373) (lf 5436416009) (lf 1126035161941164210) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12b2494c3df0959 0x13fc40e492b87c6 0x24b618983210c9a 0x24be363879f0ed9) (w 0x185c32b49318a42 0x8521b8c3711267 0x195a1bdc37b070a 0x1ebc3bd43858bc2)) (q (w 0x24d621d80908ef7 0x1c1a49bc7b90ea9 0x1ebc3d647078f72 0x18d449dc76b1273) (w 0x164426d893d8a42 0xdbc0e182bc927f 0x1b5437581a1040e 0x1a2c348868d0d26))) (q (q (w 0x17ec2ae4941800e 0xc1409849438be2 0x109a4a2c14902a2 0x191a4a3c50b0a0e) (w 0x1ee43db49498c42 0x195c4a6c7ab1297 0xa9a4a7c6170c72 0x179c190895181a2)) (q (w 0xa6c14c812e92a7 0x22ec1758860825f 0x223c2cb888492ab 0xb7c16d886092af) (w 0xde41c1821492b3 0x256e25a888086f3 0x12d4457495d911a 0x23b24b0c8bb12bf)))) (q (q (q (w 0x1fc24b1c4b9096e 0x25964b187fd096a 0x1dac368c7af0da1 0x25a625b888092cf) (w 0x18443db87b90f31 0x1884337864a92d7 0x20e40bc88ba92db 0x1ebc391496f91f6)) (q (w 0x25ce174895492e3 0x22cc4bac5971291 0x21aa4bbc8bd117e 0x25d643b887512ea) (w 0x21ca4bcc7a90e85 0x25564aa897305ca 0x25ce0c281711061 0x192a4bdc4b310d1))) (q (q (w 0x1ee43b4497d8c42 0x148c4c0c7b712ff 0x1a943c985e89307 0xb7c17188728f27) (w 0x261e1ca8214930b 0x12cc4c4c4b711c5 0x1c063cf87009317 0x197a4c6c7070df9)) (q (w 0x182c31083810b66 0x20a441a883b107a 0xf342cb8544931f 0x264e25b88ae9323) (w 0x265643082d31125 0x265416782e510bd 0x1f9416687ea932f 0x1d524cbc9970fd2))))) (q (q (q (q (w 0x1dc24bfc4ad12fe 0x266e39489998ee6 0x25c437f499d8a46 0x1a7437f82a8933f) (w 0x1fac17387fc9343 0x194a4d1c9550fca 0x1daa4d2c4ad0bc2 0xb643f549a78f5e)) (q (w 0x22324d4c9590fca 0x26164c2885d05d6 0x8524d5c6210c91 0x26b60d181ab120a) (w 0x195a4d7c4b71131 0x1ee439049b186c6 0x26d62b388f29367 0x1c8235fc6bf0221))) (q (q (w 0x59c0ad49b78e0e 0x9d613a82149373 0x90612282410579 0xaa24ddc16702b9) (w 0xa2c15149bd8516 0xa3432983748547 0x165c32749bf8bc6 0x21ec172885c9383)) (q (w 0x1a843d1495992b2 0x1d223b8c7710c22 0x81c20986ef0ece 0x27162dd82149387) (w 0xcd41a189c78b12 0x272e07080149393 0x1136226844f1349 0x113e103869b0de1)))) (q (q (q (w 0x1bc637f87af0f35 0x27364de89a58c22 0x192a4e7c3850959 0x189410a49d18696) (w 0x1b063cb86c093a7 0x21e24eac1671049 0x217a4ebc85d05a6 0x275c16f89d98592)) (q (w 0x276e3d786fe93af 0x193a46cc8d90029 0x852280c5010b3a 0x26cc3db438b8716) (w 0x20c24eec3a11367 0x1e724efc17d02ce 0x278e39289e18f3e 0x17524f2c61d0cad))) (q (q (w 0x188c26949e78b2e 0x27ae2cb85d693d3 0x177a377c6ef040d 0x524f6c59f04f2) (w 0x26dc1cf482d905a 0x1c0638087b0936f 0x18e24f7c79f0f61 0x3c44e549f18e02)) (q (w 0x27ce26f86389397 0x27d63f382cb0fd1 0x27d416b82e310f1 0x27de1b182bc93eb) (w 0xaf24fcc721073d 0x1eb24dbc363136e 0x27ee1cf897192e2 0x11644fec4cd0a25)))))) (q (q (q (q (q (w 0x15224ffc16302b6 0x18ac2ff4a01879a 0xa9a502c4971407 0x5943f04a078bce) (w 0x104c4bc87869413 0x282e1b389798b62 0x1a843de875b139d 0xaf4385870d0d3e)) (q (w 0x1e7c3ac469f86c6 0x12b4386c7bd0d43 0x178c2f389b10eb3 0xc841d1469f8d3e) (w 0x1d6e0b181690fbe 0x1f84506c3690741 0xc3c504475b8eb6 0x12441c285ff06d2))) (q (q (w 0x1a943aa87b7095a 0x854143875b0e42 0x17742ea825b0452 0x1cf23adc39b0ff6) (w 0xafc3ad473d8f3e 0x1fa416a81db0582 0x704301869f13ea 0x7840f885dc8eb7)) (q (w 0x200433282c1049e 0x19723adc6030eb6 0x1e7c38547b78c42 0x195c15e870b8f7a) (w 0x78412585dc9413 0x268c3f581e505a2 0x1d6e30786130eb6 0x1a42507c05d0f85)))) (q (q (q (w 0x284600386eb0f2e 0xce619c83490429 0x18da509c4d70a41 0x136c28f4a158b1e) (w 0x2866187862c942f 0x149449dc93b0c71 0x287614582a49437 0x117422984590eb5)) (q (w 0xf6c1de84b507e6 0x1d6e2ab8559008e 0xaf250fc5a30a8d 0xd3410a4a218516) (w 0x260432b433b8676 0x57418483989447 0x1a6c34c4a2582c6 0x1a6e14b80c48d33))) (q (q (w 0x2882513c2990bfd 0x185c31c4a2986c6 0x269e4d386fe9457 0xe7a516c1930551) (w 0x28c62908a2f9336 0x18e2519c97f0a41 0x267c1cf49fb93f6 0x109a51ac2a7133f)) (q (w 0x17742eb84530b42 0x24ec2904a37877a 0x177411485d49277 0x28ee17383969473) (w 0xb9c1cb83070bfd 0x28e42d44307849e 0x132c18343978baa 0x78432e84590a2a))))) (q (q (q (q (w 0x28ea183c047049e 0x93c0f083070c52 0x7c451b4307808e 0x7842c68627042a) (w 0x12d41f944cb808e 0x197451ec4591477 0x93c183838d0996 0xc1e023851d077a)) (q (w 0x132e12581f103c1 0xc1c51eca3d0cc9 0x28f2183c047077a 0xc1c1608a3d877a) (w 0x155c2ac80470c06 0x28fe3148214860f 0xe8c520c9710c6d 0x2262522c3231487))) (q (q (w 0x114c2ee4a47896a 0x292e25a83f31493 0xef416881e10496 0xef45254a4d808e) (w 0x11c0f0824b1497 0x12b449b86ce949f 0x34426f832f0272 0x4942ff880d0922)) (q (w 0x20ac0b2811f061e 0x116451c821501f6 0x12d41f9845d08a6 0xf6c1de88b910f6) (w 0x49451c82148d9f 0x294e12d83a294a3 0x294440483230bba 0x1c843b4852109be)))) (q (q (q (w 0x124450c85fe94a3 0x29443528755095a 0x1084229845902ca 0xef41fb83f3083e) (w 0x290a50cc62f07b6 0x17742ea825b0b1e 0xc8c51d855908a6 0x11c1de860f12ba)) (q (w 0x294607d88269487 0x2916522858f0ba9 0x2944522825b0bb9 0x291422e8a18948b) (w 0x290c1fb83f308a6 0xb0415f82cb0d9e 0xef430b8a4f03b6 0x180c5268557008e))) (q (q (w 0x24e436246cf8ab2 0x137c19481170c7a 0xb2c410889101a2 0x8542c781e1024a) (w 0x177451c85d50496 0x1dcc39f4a199242 0x78416081648e7f 0x20f42ee8a190496)) (q (w 0x114c22c805f01f6 0x12d41f988f108ba 0x29343678877117e 0x1b3e2ac8047077a) (w 0x1b3c50cc1f11495 0x57a367c559008e 0x1a8c3654a4382d2 0xc1c367875a8d97))))))) (q (q (q (q (q (q (w 0x1a4c3488006860f 0x1a4e24785d48d23 0x312367c931022d 0x10d42d444d189a2) (w 0x57a522c5d70bba 0x113c3c74a4d824a 0x29562c785d8949f 0x1b9252bc4670bb1)) (q (w 0x1a8c38746e58d46 0x29660e882148e1f 0x53252dc3570ca9 0x1a8c3824a5d824a) (w 0x1c1650882068d47 0x17fa508c58f0c69 0x1bac103429d853a 0x1d163a284128dd7))) (q (q (w 0xd1e1a383370429 0x289a52fc9710c79 0x7c410a81e10c4a 0x29862ee8a390496) (w 0x143c531c12709a5 0x1ebc3624a658c4e 0x30c14f4a678dfe 0xa7e04181508187)) (q (w 0x29a602f805b0f91 0x151a535c92f0a49 0x178c32b4a6d8b4a 0x1a34345800694df) (w 0x1a3649b86fc8d17 0x199a51fc58d147d 0x29ce3138a718a1e 0x1b1a53ac127084d)))) (q (q (q (w 0x1e7e39286c78f3e 0x197a53bc2990621 0x178c3294a798c42 0x29f607d882894f7) (w 0x292a51dc3bd1475 0x92c53fc559008e 0xc14119834e9503 0x127432586470676)) (q (w 0xd745274a838bfe 0x194c32b82470b62 0x2a1602a8116949f 0xe8a543c5771065) (w 0x1d5418986a50e42 0x17d424e84ad0c96 0x10842298a610922 0x11c1ed83bd07e6))) (q (q (w 0x15642ab84b504b6 0x59253fca7f0c06 0x3ec2fa882b1506 0x1174229845914c2) (w 0x29fc45c84b507e6 0x78416582c1057e 0x155c2ac8047077a 0x286454086030eb6)) (q (w 0x292a2abc559008e 0x11c2ab82d10996 0x14822abc6790ab2 0xf5c2a44a198ed2) (w 0x15643098a489497 0x92c02383bd07e6 0xb2c0f04a61896a 0x298602382e114c2))))) (q (q (q (q (w 0x45a53fc3930ccd 0x4044534a8181a6 0x2a26091814a9507 0x18e2545c087016d) (w 0x1bfc3d682a70bc6 0x22c0a847ad8d3a 0x4e436886c4951b 0x2a3e07d882e8da3)) (q (w 0x148a548c27f016d 0x254c256497f92fe 0x1a9434e87550dfe 0x205234ec6c30d8a) (w 0x17c40346a58aee 0x1d562bb890a8dff 0x17fa549c87711e2 0x28ca54ac4990536))) (q (q (w 0x31254bc4d70926 0xa6c06f8a998246 0xe343334a9b8932 0x224c0ea8860953b) (w 0x34434e8116953f 0x58c0b4881f1543 0x28e407d82871076 0x21d445e805f0bba)) (q (w 0xb540ed82d10582 0xc1c44788ef1506 0x114c22e83eb0c26 0x1d6c2ac83db08b2) (w 0x11c51d8a610aae 0x19e42ee43078972 0x1d6e093814a8aaf 0x24ea4cfc99f0549)))) (q (q (q (w 0xc342ff4a61865e 0xc141a8430f861e 0x2a763148a9c9547 0xe8a552c2510149) (w 0x17842564aa784ca 0xd4c10583549553 0xd5602c87d486a7 0x28f2555c4591475)) (q (w 0x28f602381e1049e 0x28fa556c4b111f9 0x2abe2c68627146e 0x132c5578aab0cb9) (w 0x156451e81d1008e 0x101451c4a3d8c06 0x199451f845907e6 0x28f40ed82c10cbe))) (q (q (w 0x156402383bd0c06 0x2aae25888fe947b 0x29d251ec307147a 0x251c0b1815f08ba) (w 0xc1c5554947877a 0xe8a51eca3d0ce2 0xda432b4a758652 0x177421a85d69557)) (q (w 0x2ac604e80b8955f 0x2ace30185350ac1 0x1f4a55ac08702a1 0x85255bc05f00b2) (w 0x270a199c3330682 0x272a55cc5ad0b5e 0x14d42ae49cb877a 0x2af604e82589577)))))) (q (q (q (q (q (w 0x18e43cec9ef0f39 0xc46092831093df 0x156a55fc4f10c9d 0x4940a54ac18b56) (w 0x2b162b788e69587 0x165c3244ac78af2 0x2b2e2f9865e9593 0x1a566c4890bb9)) (q (w 0x2740b146998d32 0x2b4604d80b8959f 0x19621c5c3910715 0x163c2ed4ad39366) (w 0x1cae396872a95ab 0x197a56bc09f08c9 0xf2c2a24ad9947e 0xcd410a4adb8b32))) (q (q (w 0xf6c5604add8686 0x2b7e29a855a9583 0x2aaa570c6170ca9 0x278c1d04ae38c2e) (w 0x2b9e1b48ae58c22 0x2ba645383291015 0x199433085bb147d 0x2b8c1b489dc95d7)) (q (w 0x2a744c38aea93bb 0x152a4c3c6070b66 0x2bb6323854b8be6 0x28fc10a838d0cc1) (w 0x198c2f5866495df 0xa411681ba8cc7 0x24d601589348ccb 0x18b2021c0431549)))) (q (q (q (w 0x16242e3462d8b1a 0xfd61de83f48b8f 0xfca29bc3c10a6d 0xeec1ec43f3877a) (w 0x16a62c385a887b3 0x1652061c30d0185 0x6340e6430d8afe 0x72e0c681ca839b)) (q (w 0xf1a148c18f0521 0xed41f443c78766 0xf161d983c487d3 0x14ca2cac5810b61) (w 0x62c0d045338b06 0x16c61068a368343 0x29824a3c16d128d 0x160455c4a3789be))) (q (q (w 0x26fe14589be94c3 0x1a4a0c18b1281 0x1a3c00346978d2e 0x1e34a80068d1f) (w 0x81a34ac6e7040d 0x1bb410346e78dd2 0x9263798248840f 0x104a148c6fb0521)) (q (w 0x1d0c20946e98e82 0x1bce3a384128ddb 0x104a37dc7490825 0x1d3422844138e96) (w 0x11463a784508e83 0x130a3a1c75d0985 0x1ddc29944c38ebe 0x14ce3bc85328e8f))))) (q (q (q (q (w 0x1b4a2f4c7950bd1 0x1ee43a046d38f72 0x1d0e3dc87428e83 0x1ac22f4c7af0bd1) (w 0x1e4412446b18f22 0x11463c884508493 0x1aca364c7730d91 0x1e9c38946b38e5a)) (q (w 0x1a563d386948e27 0x1b5a374c7a70dd1 0x1ea434746d78f52 0x1b9e3d486e68d1f) (w 0x1ada376c7a90dd9 0x1e5c36c46b78f2e 0x1b7e3cb86de8db3 0x1d1a396c7970e65))) (q (q (w 0x1e2c00347338f2e 0x81e3c58206800f 0x1aea379c78b0de5 0x1d9c36646bb8ece) (w 0x1cd63b387348d9b 0x1a5a3a3c7670ea5 0x1d9c37d46978ece 0x1c7638f871c8df7)) (q (w 0x1af2371c71f0dc5 0x107400a46bd8e3e 0xefe1df8014883b 0x521ddc3bb0029) (w 0x235400a471f9092 0xec61d880148e93 0x521dec3bd0029 0x105c00a43c18782)))) (q (q (q (w 0x108e2118014882f 0x523a5c8650029 0x230c00a474d9196 0x1d4e45680148e9f) (w 0x523aec8dd0029 0x225c00a475f91c2 0x1dce46780148ecf 0x523bbc7ef0029)) (q (w 0x21fc00a4779918e 0x1e463e880148f17 0x109a00ac80f0029 0x3421340138026) (w 0x460088426801b 0x1cca213c1910a65 0x15d447245338322 0xa3438247338af2))) (q (q (w 0xa9c0cb8705851e 0x4c46c47958556 0x1e5e48c800d0022 0x7543d3c60b0ac1) (w 0x189413c834e8f53 0x165c32786470bbe 0x166424185d48f5f 0x1f46119864a8f73)) (q (w 0x1fbe30889e3073d 0x175a407c32106d2 0x15cc48548498b66 0x15cc44c486591e2) (w 0x15cc442487f913a 0x15cc47748979102 0x16cc4a148ad9212 0x231e4f186109187)))))))) (q (q (q (q (q (q (q (w 0x15742cd81d1147d 0x181c2d988490cbe 0x7542ae48cb8a6a 0x235627f864e919f) (w 0x54246ec4ff0c95 0x8a44e948e18cca 0x1982114c64f0c96 0x9bc10a49d38c42)) (q (w 0x3d4348427b84f6 0x278e067811681eb 0x1f5a552c2950621 0x202a55cc83302ea) (w 0x1482578c7cd02fe 0xe1c4144af39302 0xe0441e4af59152 0x192a57acaf506fe))) (q (q (w 0x1c35c4af78c4a 0x1ae626c8520800f 0x2be63e781691019 0x1d4a064c0c90d2d) (w 0x2bee00680110026 0x1d7a57ec5e30579 0x2bfe490800d0022 0x2c0604180710175)) (q (w 0xeba568c06715a1 0xdb432b4b03870e 0x3d607e80f486db 0x15fc2c286371235) (w 0x10ec01583d881fb 0x2c1607781510952 0x18e2583c5850c69 0x2b4446c4b098c36)))) (q (q (q (w 0x8fc32a4b0b9602 0x8fc32c4b0d847a 0x19bc4d5423f847a 0xad414982f4961f) (w 0x8ec57e8b0c9623 0x19d4581423b847a 0x2c0e34a86f495fb 0x1d4623986e90ea1)) (q (w 0x7c1e286990e61 0xe3c55e43b38766 0x2af61c989d2878b 0x18f2583c57f160d) (w 0xc645844b138436 0x2c5e0ba8afc962b 0x2bf2003c00701b1 0x1b2c3d240d982d6))) (q (q (w 0x1be634886f89633 0x1d1258dc5b30bb9 0x19fc4494b1d88d2 0x167c1bc4b1f914e) (w 0xad42fb864a9643 0x16142c086529647 0xd7430f8656964b 0x19ac33f88be964f)) (q (w 0x22f433a89269653 0x16cc3314b2b9652 0x2cbe189839e965b 0x148c598c4490ca5) (w 0x2cd61ae839e9667 0x45a59bc02f0775 0xd6c1cf4b3980be 0x443a64b3b8632))))) (q (q (q (q (w 0x2c4a59ec00d0026 0x16cc3334b13843a 0x2d06078875c967f 0x2c42098c16b0261) (w 0x22e457d48e191c2 0x2d0e1b283a095f7 0x200a5a2c61f0ca9 0x16e43db4b4789fe)) (q (w 0x2d2e2cf89aa9693 0x11f405b4b4d8692 0x16ac52d4b4f813e 0x25f6335897c94b7) (w 0x1e0e37d87830619 0x177a5a8c78f0b29 0x1572590c3af1642 0xc6459a4b538b66))) (q (q (w 0x97413086ee966b 0x16dc0ed855c96ab 0x2d363358b4c96af 0x2d66390894b0cad) (w 0xdd2585c1691615 0x17cc33347198e32 0x2d76395839e96b7 0xc5c5accb59073d)) (q (w 0x2d8659389c296bf 0x241c5b1c57711d9 0x1e7e3cf811696cb 0xe825b3c94b0cb1) (w 0x18943264ad395a6 0x19d41bd8aea96d3 0x9c41bd8ad896d7 0x1e5a56cc67504fa)))) (q (q (q (w 0x1e342ca4b6d89f6 0x2dc62b5891096df 0xeba5b9c6230f2d 0x2c825bac28502ea) (w 0x19fc142848b02ea 0x2b642d98aae9643 0x194a5bbc6750b66 0x94c10a4b798b56)) (q (w 0x17cc31285610ab6 0x2dee327864b0b3e 0x1e5a5bec3570709 0x2d25bfc47508fe) (w 0x27c23e850302d2 0x18943244b81883e 0x2e1622487509707 0x158a579caf31265))) (q (q (w 0x1e7c1d04b878b6e 0xce42cf86488f3f 0x15dc44e4b89842a 0x2e3630b893a9717) (w 0xf625c7c011166d 0x15dc4784b91801a 0x19742f9855c9727 0x156a5cac6710b66)) (q (w 0xc1c5cbc65d0be6 0x2e563388b950b66 0x27ee26f832913f5 0x22ba520ca41073d) (w 0x2bfa5ccc8b30aee 0x1da257fc9210026 0x266c2904b6796ce 0x2e7626a85209737)))))) (q (q (q (q (q (w 0x14925cfc45b0ccd 0x137c2904ba188de 0x9f413882149747 0x45c4978522974b) (w 0x3bc0788014925f 0x2ea630a8634974f 0xe8a52fca5f0745 0x3845d3497192e2)) (q (w 0x156c12981e0974f 0x162c29b4bab8ac2 0x2eb64cc85208a6f 0x2ebe29089810ca5) (w 0xe5a5d8c6170ca5 0x2240a843978b72 0x2ed62dd865e9767 0x2ede2ce84fb1291))) (q (q (w 0x2ee6139809d016d 0x2eee2dd83950cbd 0x2ef633285fd0569 0x22725dfc57310cd) (w 0x2d0a5e0c86b058e 0x1b7c0e54b4384be 0x2f0e21c83d88dbf 0x99a5e2c3db0801)) (q (w 0x12c0fc4b039606 0xd7c0e482bc978f 0x3d607a86ea9793 0x14825dfcbbf10d5) (w 0x159c4364bcb8ee2 0x2f3e2d985d8979b 0x22ba5e8c2630745 0x15725e9c8b30ae6)))) (q (q (q (w 0x19442ad8a3d947a 0xc8c31b4bd58c02 0x2f6622c83f297af 0xc325edc9990f45) (w 0x11c42914bdd8efe 0x2f862a184a897bf 0x2dc05c80230129 0x2f8e22c83f48047)) (q (w 0x191a5f2c60914f1 0x165c3234be78cfa 0x2fae2cd837a97d3 0x2b6630385b315b1) (w 0x177a5f6c58f0a99 0x2f6c2914bef8b32 0x2fc630b8a3697b7 0x2fce26f832f129d))) (q (q (w 0x78a5fac5e11275 0x2fde02382530ab2 0x56a5fcc66f14f1 0x15b44364bfb813a) (w 0x21c05d4bfd90ce 0x300624b84a897ff 0x300e2cd81b10a8d 0x30162ad83070ab9)) (q (w 0x1512603c5350a8d 0x77c5594c098a6a 0xd1427f896c9817 0x288e5118520981b) (w 0x303e30185351809 0x104c07b80ff0d31 0x113622687409823 0x78a3a0c60113a5))))) (q (q (q (q (w 0x2c4c1d14c138496 0x25ac32a4b13864e 0x63c15e4c158c2e 0x1c1c3cc4c17831a) (w 0x14d42ff4c198c22 0x30762dd86629837 0x1e6460fc9370959 0xedc1da8c218c22)) (q (w 0x30963cc86109847 0x1842613cc2311ad 0x12342974c2993c2 0x2cfa616c67d1857) (w 0xfac2ad4b3f8c0e 0x30c630385bf185f 0x1972619c66b0c95 0xe7a61ac6070b66))) (q (q (w 0x1e943084c378646 0x30ee28486629873 0x8bc0db4c3d8b72 0x31061a2864e987f) (w 0x310e1db83b50959 0xf5c2544c45926e 0x16e42888662988f 0x312e27f864c9893)) (q (w 0x1842626c3430c91 0x14d45004c4f8f36 0x314e1e6854c98a3 0x235a3a0c6690e81) (w 0xeba62acc230972 0x9941d04c5784f6 0x316e30b89b098b3 0x1fb262ec5970a8d)))) (q (q (q (w 0x225644a84b90202 0x151262fc2af0a8d 0xa2c1534c61879a 0x225644a8c2698c7) (w 0x177a632c4f30a5d 0x25ac4d84c678502 0x18945d24c698c2e 0x231e46383a298d7)) (q (w 0x17525c1c5971705 0x14d42a44c6d8b66 0x115422b866298df 0x31ce19182a498e3) (w 0x2ea34fc1c70d3d 0x303a63ac4870112 0x11d42ee4c778b66 0x175a63dc5bd18f3))) (q (q (w 0xa2c4a84c7d88ae 0x1ade35b871098ff 0x2c0a388c16b0295 0x3022581c8d1108e) (w 0x16f42eb4c81879a 0x321663885da9907 0x1512643c32113f1 0x17e461fc549187e)) (q (w 0x322e33e89c09913 0x18842cb866b0c8d 0x13c43368948991b 0x2d262848b48991f) (w 0x151a648c22d036d 0x182453f4c938b36 0x18241c982c294ff 0x325e29a8990992b))))))) (q (q (q (q (q (q (w 0x19cc20a8479072d 0x2a961c68aa4872f 0x9cc10a8a3f068e 0x9a413a4c9984fe) (w 0x16dc13685d684eb 0x156a64dc64f0676 0x182c5134c9d8c0e 0x16cc3038562993f)) (q (w 0xdac1b789c29943 0x329601781b69947 0x151c653c5450456 0x165c4e086470be6) (w 0x14d43d44ca98cf2 0x2b5e23b8ad69957 0x32b61a2867f0c9d 0x2da610a833b16d1))) (q (q (w 0x3400880130eed 0x38434d4caf8ff6 0x2f92658c4990d37 0xc0410a4be58716) (w 0x32ce32586470466 0x27ca382c705054d 0x18e24f9c617065e 0x43c34b4cb5865a)) (q (w 0x87c31e4cb78dde 0x24e44ed832d054a 0x32ee22383e89973 0x31ce0c5818f18e5) (w 0x212a65ecbad0e05 0xca449d4cbf896e 0x9943cf4cc189be 0x2c6408b479f80b2)))) (q (q (q (w 0x330e24485d89633 0x215a55dc1db1575 0xb1c41f82cb0ade 0x213c2db8aba998b) (w 0x3314428860b0aea 0xb1c41f82cb10ae 0x331e3968788998b 0x28424c8c99110b1)) (q (w 0x216a508c54509aa 0x33262d585b31762 0x1c7c10a862b0025 0x15140da81b10b32) (w 0x331442a83cd1402 0x156c1f5855d03be 0x182c2ba884f0a6a 0x15bc42885791096))) (q (q (w 0xb1c41f82cb10ae 0x331624884ac8e3f 0x156c1ed871f0bfe 0x214429a860b1992) (w 0x20fc2ba884f0ade 0xa4c1658857058e 0x1e6449b894b1322 0x15d442785350c22)) (q (w 0x15e4425856f10a2 0xb2c42b82c7107e 0x264602c81168e3f 0x6ac664c597180d) (w 0x33362bc883e9997 0x1f8a667c1b114d9 0x1c7c42182e30202 0x16cc3038a7899a3))))) (q (q (q (q (w 0x3356308885699a7 0x18da66bc3130c99 0xb7c6664cd9861a 0x334442b81010fc6) (w 0x1f8a668c71f1086 0x1c7c4218101096e 0x149238fccd11096 0x7445c34cd188e2)) (q (w 0x336e22d83f2970f 0x333442b4cdd8aba 0x31cc42282e905ca 0x1c7c42089db197e) (w 0x1c7c639884085d3 0x33361e684a8997f 0x284266fccdd0f51 0x213c1e68ccd0a6a))) (q (q (w 0x15bc2ba884b10a2 0x20fc42b80c70af2 0x62c16682d10552 0x21042f484911272) (w 0x21140c781910e3e 0x2122508c9db197e 0x215a465c8cb17d6 0x4044214beb896a)) (q (w 0xba43f18a1119c3 0x1e8c3188bac85d3 0x12bc4268611054a 0x1c7c420818b031e) (w 0x28462dc8c788c63 0x232a318c63117d5 0x213c4228ad90cea 0x15cc65f8851107e)))) (q (q (q (w 0x232e42a856d0af2 0x15c44278c7710a1 0xb9c41f8beb8aee 0x211263bc4b1109a) (w 0x232c42b8c7718e6 0x1c7c42086311096 0x276c174861710b6 0x18c61688cd485d3)) (q (w 0x12d44268beb1095 0x2cc420048cb8962 0x302437483c307ba 0x213c18688510efe) (w 0x212c02f85770ae2 0x214c42381fd096a 0x18dc260842f0b1e 0x216c30b8a2b0f26))) (q (q (w 0x1cec0c8818f1196 0x1ed437e83230f76 0x184442b8c730d46 0x1c7c42082e90f36) (w 0x184442b82d5107e 0xba43cd8631108a 0x12e466a463199c2 0xba431887e30f36)) (q (w 0x18c62d98bd485d3 0x63c30886f10551 0x1cee38f88410316 0x232e2ba8ac9109d) (w 0xc8432584ff1009 0x128c6044b318626 0x21445f5cca90b2e 0x1c7c2bb8571109e)))))) (q (q (q (q (q (w 0xb5425a884b107e 0x12e43f181011086 0x12a2639c2e910b2 0xf6c2564c778bea) (w 0x26864d0870898f3 0x2cc638f8b311081 0x2cc465fc9a50549 0x62c514885b0c42)) (q (w 0x31cc42b82e910b2 0x63c0c6871f1082 0x338e2dd8adc99c3 0xebc41f8c6b1195) (w 0x1a8c152831305ca 0x62c42a86110f4a 0x305c1ab871f1082 0x208c670884502e2))) (q (q (w 0xba442c818f021a 0x216241fcc7310ae 0x2ac2465c2e90cfe 0x216a60bc07704d6) (w 0x232c4228a290cd6 0xba442c818d107e 0x6363f1871f1082 0x63241fcc7319a9)) (q (w 0x63663988571832 0xf0c2c7853d109d 0x13fc254864f1382 0xc8459888050bea) (w 0x6440c582cf108a 0x2164189871f1082 0x35a427c0c705d2 0x1400183310d6e)))) (q (q (q (w 0x1f8a0fec20303fa 0x1dec15282a9109e 0x20fc3d2879b0d46 0x1c7c420818b031e) (w 0xe7a0c6c18d1086 0x12cc3f1420386d2 0x1ade09b85208663 0x17a20fec2e903fa)) (q (w 0x6440c784930c3a 0x20fe21584e28fc7 0x216c3f185230a42 0x35c35e87650cd6) (w 0x266415281fd0642 0x1e943cd87a30d46 0xcc4426873b0c22 0x14001818f031a))) (q (q (w 0x215c17488590316 0xe38f884118e6 0x21444a3860b15bd 0x10ec42583d90ada) (w 0xd5c2d584af0056 0x12441c286530952 0x31cc42b88550bc2 0x216427f87991296)) (q (w 0x16080884305d2 0x17a430a867d1661 0x5443cd8191000a 0xba442c84ff02da) (w 0x1a8c1528313018e 0x63c0c586110f4a 0x210439d80d1100a 0x215c07d88230e3e))))) (q (q (q (q (w 0x2134002c00318e6 0x18443d189990a42 0x24d2015cc7310ae 0x8d41bf84a918ae) (w 0x193c09288430bea 0x5440a581010c96 0x31c0688805068a 0x1c7c42088550e76)) (q (w 0x1a0463988570006 0x5e4174885909e2 0x63407d8822831b 0x2f2c426418d8006) (w 0x215c0158845031a 0x111c554402b98e6 0x1ba40fecb330323 0x148c41f842b0ec2))) (q (q (w 0x1f8c49b894b1332 0x3443cd87990f46 0x214c423873b0c22 0xc38f884105d2) (w 0xae0158c7310ae 0x2112198c60b1575 0xac426818d000a 0x31cc4d28856800b)) (q (w 0x63614c83108057 0x30ca21dc4670a45 0x344189880509fe 0x188401582a9054a) (w 0x63c001800510b6 0x210417488590316 0x115c2e340038e3e 0x177a002c5d70bbe)))) (q (q (q (w 0x17fa015c59d0906 0xc3c06181270c5a 0x62e2d58a568187 0x109a0c7cc550fd9) (w 0xee429942e98772 0x115e3358cd2884f 0x2e52299c285162d 0x180c60246bd8c0e)) (q (w 0x1cee080818e8e3f 0x25da1cbc421072d 0x181c5bb47e39656 0x201620a8b808fdb) (w 0x145e28b841f0a31 0x14662af85ed0ac5 0x24022afc41b0fd9 0x1f622b1c56f0aea))) (q (q (w 0x3223f6c87300f6 0x2f82064c003019e 0x192c3278b230bea 0x208e077834b09fe) (w 0x16f4420c013171d 0xf640fa84090bba 0x85401784390376 0x1894311822f0952)) (q (w 0x2c8c327858d0bea 0x13fc077834b13a2 0x210e5638bfc83eb 0x211655b8a0f0fe1) (w 0x30aa423c19f0551 0x9fc2ef484b8ce6 0x10e4327484d8b3e 0x213e08088928873))))))))) (q (q (q (q (q (q (q (q (w 0x214625c87eb0596 0x1be2429c6091579 0x1be600182671606 0x17fa42ac9051679) (w 0x216631088578c12 0xd262cf83490c9d 0xc08b80bd0765 0x216e2ba88768767)) (q (w 0x272c465c4030951 0xc421f8092928f 0x15b448940938946 0x25de2b988f2887f) (w 0x14ba4d2c6690f6d 0x184227bc48309ee 0x187432949cb93de 0x27be336885293a3))) (q (q (w 0x1482507c5f90951 0x293a215c5230856 0xc5304a4f8006 0x1e56001879494af) (w 0x1a3a345c0030d15 0xc34c468f8006 0x1a4600186908d33 0x1bba34bc0030d2d)) (q (w 0xc22746ef8006 0x1bae00186ea889f 0x1b9a34ac0030d29 0xc10346e78006) (w 0x29860018b60840f 0x2d524e1c0031385 0xc0034aa98006 0x3d600180f4800f)))) (q (q (q (w 0x328a55dc0031821 0xc3824abd8006 0xe0018cb68e0b 0x2c0e12d84670bbd) (w 0x28d258bc4691385 0x72a591c36914de 0x227a370c6970dc2 0x1d8a595c89d0ace)) (q (w 0x1d8e41f86f38de6 0x3340aa80370d31 0x1d8441f80d5026a 0x10ac22484130dd2) (w 0x1b4c2c085210a46 0xde39489990e42 0x4d63a882631385 0xe7c3908c45006d))) (q (q (w 0x196449989e51646 0x2d743e0403786d2 0x176201bc369006e 0x1a9a0aac22f0446) (w 0x1b6a353c0610d16 0x2692369c1a10d2e 0x22a445389a58c02 0x180430189149647)) (q (w 0x3400887789663 0x104a59ec8f90026 0x13a46574b558d32 0x2d860bf83ae96bb) (w 0x1fa45bbc10d0fc1 0x5425c0c381070e 0x10e20acc14f02b2 0x338c5fc4437886e))))) (q (q (q (q (w 0x8d411981508873 0x1ba43b084e0971f 0xa9c00e86d2972b 0xa9c44846d3854a) (w 0x2f8631c85e30c2e 0x1afa5fec3dd0959 0x83c1a746bf8d1e 0xe2c3334c058412)) (q (w 0x306607884a89823 0x21c2615c1d50ac9 0x31162ba8c338502 0x318262ac5791865) (w 0xfca62bc58b0b0e 0x182c4674c6b8082 0x1574023855a919f 0x31ca651cb3718e7))) (q (q (w 0xfa2639c58b0b12 0x30ca65bc7450e5a 0x15bc48c4c338ade 0x33560e38a2099a7) (w 0x106c2c482850d25 0x2462349c5870842 0x12c43494c339866 0x1a142a285d50812)) (q (w 0x30cc2c585870b12 0x1a4e62b88ea8813 0x21c2204c4091209 0x2412204c4090ad6) (w 0xa0420446938d26 0x156c63983f28813 0x162c21085891867 0x31ce204890f0c06)))) (q (q (q (w 0x31cc38f84bb11f1 0x1024487858b0b12 0x12ee303865e8813 0x206a639c6170c69) (w 0x246240dc91d1896 0x215262ac40918aa 0x31544758c57188a 0x108421284091232)) (q (w 0x32942a244098836 0xf5c018441b8a8e 0x181c5fc44258106 0x1a0c24685d497f3) (w 0x161c2c4871f11f2 0x15e44754c458b16 0x315c2ba890498ab 0x24644388c5598aa))) (q (q (w 0x8441068287188a 0x26b42a3420d8812 0x161c1098211120a 0x162446742118b16) (w 0x29bc15e42138b16 0x1e943cc870f1296 0x8324d6c611119f 0xc8440d4c4583e2)) (q (w 0xc4c2c3858d0646 0x24dc4a589ce9037 0x24641b186110f32 0x315e30386031242) (w 0x30aa4d6c3631359 0x30ae2c585890c16 0x2462670c5890a31 0x32743018921135a)))))) (q (q (q (q (q (w 0x228c67081c10ab6 0x22e42c585891856 0x15724d6c20d0812 0x84c4518c4518ae) (w 0x162410689ad07b6 0x83620488b90b16 0x26b62048a531171 0x83448785670421)) (q (w 0x1cac40d89ac94a7 0x222c3d284091172 0x12b2204c61114a6 0x15b4349481b8926) (w 0x40445146938ace 0x12e416a87fb135b 0x113a204c4091232 0x24a2529c315063e))) (q (q (w 0x30ae49b894b070a 0x834622c571121d 0x12d4204887111d6 0x33860cb82a498af) (w 0x8344878c5719a5 0xb0a106c40910e2 0x161c2a3440986ae 0x8342eb4c578b16)) (q (w 0x18da669c5890b0e 0x1a146694ce38c2e 0x334e33c8cd299cb 0x23ac38f8569121d) (w 0x162425884b511f2 0x1c7c6224ce78b16 0x12c425a88f911d6 0x844438858b0b12)))) (q (q (q (w 0x269c1524c4599ce 0x176414484670a46 0x12c424f88f90bfe 0xc8c10685890b1a) (w 0x339445c8cd3123a 0x64c2c3858b0a8a 0x222c673890518ae 0x18144d6458d988a)) (q (w 0x163625c87fb0b1a 0xaaa302c4d714ad 0x2e6c1d149058326 0x26364c682a4923b) (w 0x3d25cdc1990549 0xb40db4c4581a6 0x846108887098af 0x1842669c9990a45))) (q (q (w 0x163448c8bdb97b6 0x162410685d908ce 0x15e44384ce58b0e 0x33a614682a499cf) (w 0x2462675c5ad0ca5 0x26b2676c58d0ada 0x26b6676890f0426 0x2aa2676c6950efd)) (q (w 0x26b46734cef8d2e 0x1fee2c689190ff6 0x23e24d6c46717b5 0x1fec4758ce51986) (w 0x83610685870b12 0x1a422c3c35d1689 0x1a420e2c6eb038a 0x3fc34c4495892a))))) (q (q (q (q (w 0xc7431b47fb81ee 0x1b9c36e48f98c36 0x330e1ab839e968b 0x1bba5a2cb450395) (w 0x3102672c36706ba 0x842673c68109f2 0x163448c85790ae6 0x1b4c10c82a48423)) (q (w 0x1e644a5893299e3 0xa9267ac61119e7 0x1b9c347831f0336 0x90c2aa81cb0dba) (w 0x43c1c28659095a 0xa2c5148363020e 0x2c9c49b88d30afa 0x11244e1419b9296))) (q (q (w 0x234e26a814a8afb 0x1a425d0c4db1741 0x1ad406b4cf7821e 0x181c6194cf98d16) (w 0x10862c584210b12 0xe7451081e70549 0x1626395870f0d46 0x24622c5c46b1385)) (q (w 0x832619c58d18aa 0x66c4904c55896e 0x23ac108888b0842 0x1e6438786a318aa) (w 0x84c45186110f4a 0x1a4c4878c3310e2 0x22e20cdc58d1232 0x21c4106819b05ca)))) (q (q (q (w 0x14344f7419b9866 0x8460878698841b 0x12b4109c44b1761 0x16cc30387b68843) (w 0x1a4e286884a8b1b 0x21c61c986730cc5 0x115a445c5b30a1a 0x164c31b48a38726)) (q (w 0x20ac10688be9173 0x3052475c8b11126 0x1854329490f86ae 0x186c31b49198c9a) (w 0x5ac0c188309243 0x30ce162889c93df 0xa4262ac3210555 0x67415542918d2e))) (q (q (w 0xc9c45c4cfb863e 0x33f618c89209173 0x1e4a67fc1df0ac1 0xaaa680c5850b06) (w 0xdb2681c195063e 0x1874209436d8c3e 0x341e167889c9a0b 0x250614581951281)) (q (w 0x2502684c285075d 0x26c02449418332 0x187c17d86569a17 0x16cc29a8c9c85f7) (w 0xf7c37d82e89a1b 0x182416142e987ba 0x202c1a288929a1f 0xe2e0cd838a9a23))))))) (q (q (q (q (q (q (w 0x165c2a64d139a1e 0x33a618e8ce89a2b 0x345e1ad83650dd5 0x18d204cc2450131) (w 0x323444742458bc6 0x2bb268cc891110a 0x165c4e08313120a 0x1edc18089c4920b)) (q (w 0x151411585ed15d6 0x188456485971a2a 0x5cc40149c58336 0x19f433f88b082e7) (w 0x32460148c909a37 0xaaa66bccd7054d 0x12ea68ec1950656 0x14d45a94d1f8b66))) (q (q (w 0xe043304b538c0e 0x17cc2a24d218c12 0x349633e889a9a47 0x22144488b53110d) (w 0x221c4ab8c089a4f 0x66c1bd4d29910a 0x8560cd821486f7 0x29121bcc19b06f1)) (q (w 0x66c19d4a458336 0xd1e0cd83468677 0x261a199c19b0665 0x66c56e49878336) (w 0xce60cd833895bb 0x32577c19b15dd 0x66c114400d8336 0x9ee0cd827a8453)))) (q (q (q (w 0x4a008c19b0021 0x66c59040138336 0x2dee0cd8b7a9643 0x2daa5c4c19b1711) (w 0x66c5c84b6b8336 0x2e960cd8ba49723 0x32ca56cc19b15b1 0x66c5f24cb38336)) (q (w 0x9d60cd827497cb 0x326264dc19b1935 0x66c5b44c998336 0x21060cd884096d3) (w 0x2962608c19b1821 0x66c21c4a598336 0x63c05e86be8337 0x1fcc0bc87e08873))) (q (q (w 0x343c54d2b92e6 0x34be1af86ee9a5b 0x1d9a698c5b31939 0xf12699c00d0026) (w 0x34d60ed82730b6e 0x1d7269bcc2d0f99 0x443b94d398026 0x1f1269dc00d0026)) (q (w 0x2be657c817502d6 0x200a69ec5ab0bb9 0x27be4f7881302f2 0x34b600980111a59) (w 0x153269fc1a71925 0x1d2a6a0c1a70b36 0x30726a1c00d0026 0x351619c8c1d872a))))) (q (q (q (q (w 0x199a6a3c3950429 0x35262fb8295138e 0xa926a5c3230c79 0x4469c4d4d8bc6) (w 0xc7c3774d39801a 0xca44034d4f862a 0x354e6a686389aa3 0x204a4e2c66b1389)) (q (w 0x1f120b9c9df02e6 0x1f1a3e2c16702de 0x1f163e2880302f6 0x201a401c31f1385) (w 0x35144be49d593aa 0x27405949df8cd6 0x9b413c82148167 0x8526aac1f91a8b))) (q (q (w 0x5440a58087024a 0x5e44144d578676 0xe3c1c482149ab3 0x116422d865c9ab7) (w 0x117c28a4d5d87ea 0x526afc9d314f2 0x358600680130022 0x220a6b1c22b0c9d)) (q (w 0x144459e4d65858e 0x6741524d678a1e 0x9e42eb4d69863e 0x446a14d6b8b66) (w 0x34ce0088d329a87 0x8526b6c3770429 0x226a6b7c33b1586 0xdf46b64d599ab2)))) (q (q (q (w 0x35966b2889a9adb 0x14ba6b8c21f0549 0x35d633e8d7388f2 0x35de6ad8a4d0429) (w 0x348a586cb0d0739 0x1fd4691cbe90b2e 0x11d42e34d798ffe 0x35f65d283ae9af7)) (q (w 0x1a5a6bfc3911965 0x69c5364d81802e 0x36162db855c9b07 0x2a9610a8a3f1549) (w 0x35d26c3c50b0f2d 0x143c3cb4d898a16 0x363633e8be89b17 0x15726c7c24d02c5))) (q (q (w 0x8526c8c6550b56 0x90c32a4d938472 0x365e28c89109b2b 0x199a6ccc5b90f2d) (w 0xf2c2a645c58b8a 0x14446c54d9b8b32 0x2c361b38b0c9b17 0x15326cec5ab0a31)) (q (w 0x15226cfc1ad07a2 0x33b41864da18bda 0x29361c68a4c99db 0xb0a6d1c6911a2d) (w 0x11fc2ef4da5871e 0x36a609381489b4f 0xf9e1f383e316a9 0x2e26cec3db1b39)))))) (q (q (q (q (q (w 0x97c5694dab813e 0x36b61f9856495a7 0x29e2697c3591a5d 0x36be30385c1072a) (w 0x36c66c685f318b9 0x1fea134c2690451 0x361410a4db380a2 0x356c16185fb0532)) (q (w 0x120c4204db58c16 0x1ebc691862308f2 0xaaa6d8cd8d1b62 0xcec5bd4db78036) (w 0xb5444f4db9970e 0xb542c688a89b77 0x1444699458d9b76 0xcec3254dbb8a1e))) (q (q (w 0x36fe0c985489b7b 0x25026e0cb790e3d 0x170c6574941832e 0x1141f94dc3842a) (w 0x117c2318a249b8b 0x117c4e945c38b86 0x2eaa6e3c6210cbe 0x122c69e4cdb99b6)) (q (w 0xc4c1554d3d850a 0x372e68e87949b93 0x373616e82d110f1 0x14626e7c6a30555) (w 0x167c1bd4dd18b6a 0x37560ed8db49ba7 0x21ea6ebc22b036d 0x16d42ee485190a2)))) (q (q (q (w 0x18943cb8b7f174a 0x28410a4dd98c46 0x32946ec8c4c9bb7 0x165c2a285470796) (w 0x374c2eb4c4d8a6a 0x374e56c85b308ae 0x15226ecc577120d 0x21021e8c3d1036a)) (q (w 0x2b242eb86230b6a 0xf2c652834304fa 0x14d42cb85470a8a 0x37763f285750fea) (w 0xf2c42084750bbd 0x151c2a28623174a 0x37862ba88f29bbf 0x165c0df4de390d2))) (q (q (w 0x2e0c2f98dde9bcb 0x242a6efc5971592 0x17045fc485b90b6 0x379e2e0855c97f3) (w 0x21726f4c5750fe9 0x37b64428deb8aea 0x1fd26f7c5751215 0x22926f8c7f11bbe)) (q (w 0x3ec41c4df39ada 0x56c283812e9beb 0xdec5fc412f82c6 0x22725fccadd0686) (w 0x35f26fbc8991bbe 0x443a74d7d86f2 0xeba6fcc013001a 0x3ec6ac426984d2))))) (q (q (q (q (w 0xb346fb4d598202 0x37ee6e787a49bef 0xaaa6fec2cd1139 0x2e0c5d24dff94ce) (w 0x188c2da8afa9707 0x88c21b8ac90bae 0x151c20d85450456 0x22cc45a85970a6a)) (q (w 0x38060f285750ade 0x35aa6e8c3eb1ba1 0x29646f34d6b8b3e 0x8526f3c607042a) (w 0x17cc312871f0b6e 0x16d457f4e038b3e 0x167c10a4e058b66 0x18945ab864f1c0f))) (q (q (w 0x852704c64b0be6 0x10146504e0b871a 0x175a160ca390582 0x2ac2202c59f044a) (w 0xf6c60f4e0d84e6 0x49c04787969c1f 0x30ba708c14b02a2 0x92c2eb4c2f8b6a)) (q (w 0x85270acd851c27 0x16ec5f24e17831a 0x175270cc33b069a 0x94c7094e1b8b7a) (w 0x384e4d98a6e84a7 0x26de1b189b7073e 0x177a70ecd8b10a5 0x387e20d85470446)))) (q (q (q (w 0x388620d82230a8d 0x13b631184ed0c99 0x1c7a711c1c11b39 0xe346a34e259c0a) (w 0x1a7e1ef869e9a8f 0x17cc3128b570429 0x17cc30a8dc09c4f 0x38a62e08be49b83)) (q (w 0x148a715c6a318a9 0x8e44e14e2d88d6 0x356c70b4e2f888a 0x37e270bc64d0b4a) (w 0x350a718c50f0a22 0x1bec6724e338a1e 0x191c2f9841a9c6b 0x26fe4df82a49c6f))) (q (q (w 0x34ea71cc05f125d 0xa344e14e3b8a1e 0x38fe180834e9c7b 0x29b26d2c1db1b49) (w 0xcc2536c5a51ac6 0x65415245c18b82 0x38e071829e9ac7 0x369214fce131469)) (q (w 0x18c46c4da58c16 0x28412b8dac9c27 0x19b45a440a18146 0xae33e802a8147) (w 0x2d5a336c1770d25 0x182460846938c16 0x1afe0c786be9693 0x2a925abc62f1a51)))))))) (q (q (q (q (q (q (q (w 0x19d46e94aa5868e 0x34a63358e189823 0xba265bc3b5196d 0x17c46a442e98772) (w 0x170e2df85c28773 0x2821f3c3b507cd 0x129404940a184a2 0x9465928a4e8127)) (q (w 0xba20fac82303e9 0xcec70b42e98b06 0x208e1c68b888b07 0x293e2cb8c5f1591) (w 0x192c32786251c0d 0x8526d6c33b1a93 0x160c2f986251b06 0x381e1f6840c8b07))) (q (q (w 0x1ea270bc05b022d 0x17dc1614c7998f2 0x141c6c345f78bd6 0x386660e8dac9b0f) (w 0x21ca720c5f30c99 0x2b3c6bb4b399672 0x331c2ca4acf9ab6 0x36bc4118456998f)) (q (w 0x2b5a6bbc66b0c42 0x57a56bc5110b7e 0xa7c1cf4e43824e 0x391601f840c853f) (w 0x1712723caa903d5 0x2f522e2c511072a 0x14ba5eac5350b7e 0x363c5124e4988f6)))) (q (q (q (w 0x5b46c3852e9b1f 0x393639988669c97 0x21aa727c5751065 0x23d25e6c563179a) (w 0x394e4348e518ade 0x39563f2856f0fed 0x115a72bcde90fc9 0x2efa72ccb4d0716)) (q (w 0x15bc48a4bbf8e66 0x10143244e5b90ee 0x115c2d9838b0b3e 0x21aa324c6210cd6) (w 0x196272ec5730af2 0x24dc25688cf1c46 0x2272711c7991296 0xd8c7114e5f8aea))) (q (q (w 0x398e2f58d849cc3 0x329e29a8ca7180d 0x19ac22b8d6b0715 0x35142d88de69ad7) (w 0x30d41c68c9d0a1e 0x188433584570b66 0x399609684d2993b 0x399e48585671229)) (q (w 0x2214734c567110d 0x39b62238cb69cd7 0x19624dac9b511e9 0x17ec2d582c306ae) (w 0x12b41ed85610a32 0x39be30589371296 0x3984256803b0d7d 0x212235fc799126e))))) (q (q (q (q (w 0x301c3358b5303da 0x13e464d41ed8b2e 0x12b227cc67d0b2e 0x34a440b45518aa2) (w 0x35dc4144849922a 0x1fd42b387f69ce3 0x39d62b388149ce7 0x39de19c8af70429)) (q (w 0x39e62b9856711cd 0x39e4472856d1201 0x4c00683c09cf3 0x17cc3254e7b8022) (w 0x17ec14c8de69cfb 0x7fc18a86d29cff 0x182c27f8e089d03 0x3a1625a88fa9d07))) (q (q (w 0x12d4743c39b05ed 0x10ac3a885229d13 0x1b244cc8b331322 0xaa437e87031296) (w 0x3a36204839e9d17 0x1bf2747c0590fb1 0xc4c0ed82ab1cde 0x182c27f8e091b5a)) (q (w 0x148c35c8e6c9d23 0x266407f84ad0856 0xaac37e8703126e 0x153c74888110642) (w 0x124c7454e6d91d2 0x66473685e70bc2 0x230443388e511d2 0x15dc4424e6d9102)))) (q (q (q (w 0x25fa748c85d1d17 0x148a1fec3fd07fe 0x24dc3ba84ad07f2 0xff408b86c30d96) (w 0xa7c2fd840887fb 0x36b4189869303b6 0xffe30584ff1c12 0x1a8c08b89530dfd)) (q (w 0x2ccc50544098d96 0x2c9437fc3850ca6 0x25fe3ba87c10856 0xedc24983ff0812) (w 0x153c74883fd0bc2 0xedc2f0897e87fb 0x2a4c1fe8e6c87ff 0x2d9443943fd8c92))) (q (q (w 0xff61fe86790813 0x23b44bfc4b111c5 0x21a42bb88f29417 0x6644ed8dc89527) (w 0x21cc48386c51c12 0x182c2588b3909e2 0x12c44414a939526 0x282e5058a93111a)) (q (w 0x282c33c867d11f5 0x1fc21fece8907fa 0x1f943fa8a0b8aee 0xe6c1768e8907fa) (w 0x2a4e599825087fb 0x126454c4b398bc6 0xaac0cf87049533 0x13042564b6599f6)))))) (q (q (q (q (q (w 0x130639a86fb1976 0x33941cf473581fe 0x241c25888f29cdb 0x3a4e25888689d13) (w 0x11a471a4e9590e6 0x274471c86590856 0x1b2c3ba86c31296 0xff274bc05f022e)) (q (w 0x62c71c4e9997d6 0x192471089251d2e 0x235c48b85350b2e 0x45c36289db1a06) (w 0x229464b88ed00be 0x165c6538c8a8317 0x62c47d84f11d2f 0x350a0c5c3fd1d32))) (q (q (w 0x21ca74cc4e909f6 0x62e1fe818b17d6 0xff40c58beb1119 0x62c5f587fc8317) (w 0x29ec154418b87fa 0x1dd43b486a31296 0x29ee3118a9487fb 0x77c1f780671a15)) (q (w 0x3a762bb88b29d37 0xb4444e85771131 0xe046e34b999732 0x62c25a8b989d3f) (w 0x226c16888b09733 0xb444304ea18962 0x2fac5cc4ea390be 0x31025ccc18b1d46)))) (q (q (q (w 0x2fe44b64c4189fe 0xff469e87d897f3 0x664497852300b2 0x34f62db85dc87fb) (w 0x2c86590828515ba 0x148418984d51c11 0x1b2c4ed87750556 0x20e2751c60b0d8a)) (q (w 0x26443ec80fb1642 0x24941fe84671d46 0x15dc0cc88ed1ba6 0x313662684bc87fb) (w 0x223462683fd120d 0x19fc28e88730ffa 0x2e64452818b1176 0xff62578b628317))) (q (q (w 0x13c44398e97120e 0x3a8e25788ec989b 0x3a961d7826f0451 0x23ea626cc4d11f5) (w 0x62c6264ea7895e 0x182c704418b9732 0x18843e889489733 0x62c3078e868fa3)) (q (w 0x31365d687a29293 0x23c43ee848b1641 0x18bc4c78af508ae 0x178c5bc498f8a9e) (w 0xc4c1d582a70bba 0x2ac456e4b799732 0xdfc14281751d4a 0x1f2a558c82f0fa6))))) (q (q (q (q (w 0x2ac45bc88271642 0x12c4c7852308ce 0x252c4cc8991022e 0x1e643d186cb0d46) (w 0x38042bc86110f4a 0x3ec4a48bcb09aa 0x375456e498f8316 0x2aea558cb990686)) (q (w 0x15423483fb1036 0x148426a8ab087f7 0x209430887a31332 0x3ec4a4898f10c2) (w 0x62c30782f30316 0x36b413883ae9293 0x26645ce498f868a 0x2de630887a31643))) (q (q (w 0x62c6eac60f05ed 0x3a1e0fe85229c03 0x25264a4867f1c01 0x2182754c2890585) (w 0x2e743e84eab8cfe 0x1f7a756c4570716 0x19ac75648dd91ba 0x35b40ed8ea89d5b)) (q (w 0xc4c1a18add054e 0x19fc5cc4eaf8c16 0x1e8c4cc852109aa 0x1e943518dd51d5e) (w 0x34226eac7e70c22 0x13ec6574d0986fe 0x37540c54eb189d2 0x23c24a4c9490fd2)))) (q (q (q (w 0x19ac47f4dd5895e 0x12bc4404eb38cfa 0x20c07681509d6b 0x3ae604f81629d6f) (w 0x19fc6844ebb8a16 0x1b2c08b80590faa 0x1e943518eaf10d2 0x3ec41888830c22)) (q (w 0x3af622a80b89a13 0x17da75fc09f02c6 0xebc325822903b6 0x25246848e008453) (w 0xd5408b4d098316 0x3ec684883102ea 0x18443d286cb10d2 0xd560c589491c02))) (q (q (w 0x393a684ceaf0451 0x2b7410a8abf0b4a 0x34241bf837d06ee 0xdde34084f101f6) (w 0x17ec09784af0141 0x8a41a28add1b4a 0x182c07d882706fe 0x4be1bb868109e2)) (q (w 0x3ec684837f1049 0x1e94351812f10ba 0x4be34084f10c22 0x3ec41280590f8d) (w 0x4bc0bc8187022e 0x18443d286cb06aa 0x183c1798e010316 0x3a5c3fa412f8316))))))) (q (q (q (q (q (q (w 0x2e62114c2ab0332 0x13c4114435589e2 0x1fcc30887a50d46 0x1f943f3818b1292) (w 0x19f41aa418b825e 0x1fa40c582298626 0x4be09789490fe6 0x28c415383571d51)) (q (w 0xb5445d881d0642 0x13fc26a81d50c16 0x67c2cb89068317 0x85411c8d4f0d2e) (w 0x193415482a70b3e 0xb0c2fb82890532 0x22ec46b89170c16 0x8dc2f38a2c86ab))) (q (q (w 0x1e5c350808f18f2 0x157432b845b0f7a 0x17cc30a86230f52 0x3514190864d103a) (w 0xe24492829f0b3e 0xd541ab83931ab6 0x3ec07b80ff1072 0x8de45d81d50c16)) (q (w 0x1c621aac49307fd 0xb5411b4207840e 0x2db20c5c12f0316 0xa7c492423789d2) (w 0x20e41618c9506ae 0xdde153828901f6 0xdda1ffc24d0429 0xb5445d81d50c16)))) (q (q (q (w 0x62e097818b0626 0x153c49283551cdd 0xb546b588bb03aa 0x4bc0c586fd0d46) (w 0x62c16a88fa8317 0xb54446418b825e 0x2d920c5c12f0316 0x1cac4a583a3047e)) (q (w 0x1dd43b48321113a 0x128c290880b1a2a 0x22545bd84d509fe 0x135465e43559142) (w 0x22721aacb7b06aa 0x104c3d78699033e 0x1ae4233846909aa 0x225421585230a42))) (q (q (w 0xdde40588a110f2 0x8641ae80550df1 0xe7c70b8117047e 0x1cac365894b0746) (w 0x7941bb87750ed2 0x11a455d43779126 0x10ac29186b900aa 0x1c0c3648999022e)) (q (w 0xcec40583770556 0x21e444a83550626 0x3fc07b88931142 0x16cc5578dba86ab) (w 0x1636454854f0b1a 0x32cc27484fb1a65 0x18bc59189d30b7e 0x1be645486210c06))))) (q (q (q (q (w 0x132c0f783550b19 0x22640e881d7060e 0x3ec4148603096a 0x13ec2ce8646860f) (w 0x18846d786f91b76 0x380c32543559152 0x135414185df0997 0x148c29087cd08ce)) (q (w 0x38ac405458d97be 0xa0c0fc84ff0326 0x37043e6804b0c96 0x1b2c4a58e17022e) (w 0x22642c687750ed2 0x2d9444e458d896a 0x326c6d685970472 0x224c155837709fe))) (q (q (w 0xdde44a88791142 0x45c21583fb0a45 0x1c0c49b86c91332 0x163418983770dfa) (w 0x3fc414830706aa 0x21e444a80fb01ee 0x12d444c88931142 0x13546598456860f)) (q (w 0x19e418343558a42 0x4bc0c588a51136 0x36d424489ec8317 0x11e45b9430783aa) (w 0x9e44f686470056 0x182c7048db50466 0x20e427882d503aa 0x337a1bbc2d501f6)))) (q (q (q (w 0x24922c6c1d50c16 0x38246b583130406 0x22c6c946f98c16 0x52c0a88d4f024a) (w 0x22e00b80ed0d2e 0x22921bbc67d06ed 0x4bc0c583770962 0xb3417388a48317)) (q (w 0x200a0c5c12f0316 0xe141538b3306ce 0x10ac2f385e10926 0x1e943518e6f164e) (w 0x1e8c4cc87991296 0x13ec6b043778c22 0x1484409471989d2 0x38243d7c4d509fe))) (q (q (w 0x184419087a31332 0x2de470447c78c16 0x252630588831007 0x274e15382891d19) (w 0x1f1c3d2872b0d46 0x75430589490c22 0x1f1c40188b08f8f 0x96c5e347c78c16)) (q (w 0xaac0c983a3022e 0x1cac36586a31007 0x25260ea86110f4a 0x148c23389ed1b69) (w 0x7544a488830ee2 0x1a8c5038e6e945b 0x22fc30887a50f32 0x25245284a0790f6)))))) (q (q (q (q (q (w 0x1f1c1898a07145a 0x21923e3c1d51ad6 0x17cc3af87a907de 0x160c0fc864d034a) (w 0x2a6c10482790b3e 0x160e0ea88211b6a 0x2c9473783b706ed 0xdde30887991296)) (q (w 0x266419087af0b05 0x20f408b804b0f46 0x1b2c07d81d506ee 0x75440186110f4a) (w 0x1e9435186cb0e56 0x296c2ae43778c22 0x19342f986150bee 0xede3058db50b3e))) (q (q (w 0x26643cc894b0f5e 0xddc41881d50f46 0x274a2c1c61101f6 0x160c75945f78642) (w 0x1a8c2fb866b06ee 0x75430887a50e56 0xc4c40143778c16 0x1cac36586a306ee)) (q (w 0xdde0ea86110f4a 0x39bc2f084930dfd 0x10ac30887991296 0x21f444188910ee2) (w 0x153c33583771112 0x6b4525437783aa 0xddc3e345838a6a 0xb0a1bbc12f0316)))) (q (q (q (w 0x1bfe1ab85ab1286 0x39bc2f083850ca6 0x2ca44a4c94b0c16 0xddc0ea86110f32) (w 0xdde097818b0f8e 0x1cac36582291005 0x75430887a50d46 0x1f1e2f98cb28453)) (q (w 0x27b470b848d0f95 0x7541838db51102 0x18443d286cb0cfa 0x8a61148a510452) (w 0x36d41618a5b0809 0xa9c14485e30c16 0x182c33e8e090626 0x14740a988eb03aa))) (q (q (w 0x252c3d286a309e2 0x20aa183c6110f32 0x21ec183840581f6 0xddc097818b0452) (w 0xc1e6a78b648453 0xdde249861d0985 0xcae18d832b0ddd 0x8a2261c9491849)) (q (w 0x36ea114c12f059a 0x12bc44c480389f6 0x36c2475c89d0ae6 0x13c4475867d09f2) (w 0x18412f83a093a7 0x1a5c354830719ca 0x211a030ccfb0d1e 0x18667d80611672))))) (q (q (q (q (w 0x22640308c971139 0x153c291842b07f6 0x1a8c39588a1112a 0x26643cc894b126e) (w 0x3fc07b81170f46 0x18630887a50d96 0x2eec61a88030f8d 0x181c3358c9d08ae)) (q (w 0x226c03088a90c42 0x224c07d882913a6 0x62c114887903ca 0x385c69b4061825e) (w 0x36240158d330a0e 0x20a425788990502 0x14742788d5901f6 0xc1e30887a50d96))) (q (q (w 0x16dc10a8add15ed 0x2c7c14085dd13da 0x148c290846709aa 0x1841cd83071136) (w 0x8a430887a31332 0x186097862f0316 0x20020c5c4af0fe1 0x7544a442299ad6)) (q (w 0x1aa614682a6860f 0x1e643f483070451 0xc1c3cc42298c22 0x8a409747c78c22) (w 0xb543fe422980c2 0x4bc03087e90452 0x4be06f8a8880c3 0xc7c15582190745)))) (q (q (q (w 0x200e25a88e28453 0x20024e9c10100c1 0x27b630a86211362 0x252c1b183851cc1) (w 0x19ac4004a078f32 0x252c4f6864b140e 0x13fc3fe86110f32 0xc4c3f583210fbe)) (q (w 0x18443d286a318c6 0x274c3f380610ffa 0x1fd442386e0940f 0x19542d280390486) (w 0xd5c1bc8a21020e 0xbcc30a81e504d2 0x34ac189864b0c9e 0x252c0868c630fc2))) (q (q (w 0x1e943cc870f0d46 0x1f9c14582b7112a 0x13c45fc88010c22 0x1842a7851d0d02) (w 0x9a650389d30ffa 0x32ba2d2c3f70979 0x15741f58a590b4e 0x188c32985ab0ab6)) (q (w 0x39f42f586150c4a 0x1fc45ce864b0c9e 0xbcc2d3c7f30b4a 0x26643cc894b056e) (w 0x1a8c63183130f46 0x1ff413486110f4a 0x9a603089d30fce 0x2e045fc8dc71d61)))))))))) (q (q (q (q (q (w 0x9a44008607145b 0x388a134c9d3140e 0x296e3cc894b070a 0x9a6503867f04d1) (w 0xf6c423868d0959 0x70412185190dc2 0x153c5148107021e 0x16ac14582b7112a)) (q (w 0xc4c19088dc8d1b 0x1c244ed82a70dc3 0x16ac60787f50d1a 0xa2c4f683850cb2) (w 0x193a346c1e506c6 0xa9c189864b1c06 0x1a343e0828b0d46 0x1efc4cc8b9d0fd6))) (q (q (w 0xadc17687eb0d1a 0x1f9c13484b10fe6 0x9a433c806113a6 0x1c262bb87f48d1b) (w 0x211e3f284b51415 0x2fac3fa48dd85ce 0x274c134868d05ce 0x274c134868d11ba)) (q (w 0x23765368e368d1b 0xd524f6c4ff1b79 0x266408687e11b5e 0x1b8415386210e06) (w 0x18843f3828b0fd6 0x1fcc34688010cd2 0x274c13480610962 0x1a3440086691ba6)))) (q (q (q (w 0x202a030c9d304d2 0x9a60ea81d11b5a 0x17ac2f986151b21 0x7e4635851886ab) (w 0x14bc6ba85d30b96 0x2e446a2802a8ba7 0x188c2ae84a90b6a 0x17ac2f985f50c4a)) (q (w 0x441f9468d89e2 0xf4c2b0855d08b6 0x189431184a914b2 0x116e29a85eb0bea) (w 0x17cc2fa88cb0f51 0x232e1a68db48f53 0x13fc0ea860b1c12 0x1a36257868c93a7))) (q (q (w 0x12a2503c1771859 0x29b62fa86231722 0xf4c00880130775 0xefc2544a8987ae) (w 0x345c8801315ef 0x76c6d64b1f8022 0x274c37c88389647 0x184440e88bb09fe)) (q (w 0xbc418387210f32 0x252237cc06101a2 0x1be417b4b299646 0x2ce61eb83ba8df3) (w 0x13fc0ea88cb076d 0x2db62bc88e2876f 0x20c44a583b705ed 0x204c30880fb0f32))))) (q (q (q (q (w 0x34433e8d2511f6 0x19321dbc6f900c2 0x15745b9c33b0b92 0x2dee2fa85f91b0a) (w 0x100c5c38b730a31 0x2dec25484bd0f52 0x1e64308881d09fe 0x1474305830703aa)) (q (w 0x2dce28e84bc8f53 0x1d9465d881b107d 0xfdc07f87fb0e6e 0x2664291852116e6) (w 0x18443cc87a3126e 0x18bc3d48895114a 0x34c06880c70a9e 0x18437c83b705ee))) (q (q (w 0x192c134868c876f 0x226c68884ff09f2 0x1be61cd82cd1016 0x13c42578e970e65) (w 0x3a0a3d4c8071026 0xedc37c87a9068a 0xbcc03080c701a2 0x18406880c70df2)) (q (w 0x100c2ad46f9876e 0x12a432984bd0b56 0x192c2f585f50c2a 0x2b723d4c4ff1cfa) (w 0x2e745cc894903b6 0x1e643d189991016 0xd143d4483f8c22 0x31c37c851d107e)))) (q (q (q (w 0x252c1db806101a2 0x3a9237cc6110f32 0x5445c789351ada 0x30bc25e47a9868a) (w 0x10dc3cb87a90306 0x192c2fa86230952 0xd1427f8c411cfa 0x1be4452881d0c16)) (q (w 0xedc03080d1018e 0x2b435987748df3 0xedc33f86f88d67 0x1be674b8dec876f) (w 0xbda41fc9d305ed 0xedc44688790f8e 0x192c3d48c76926b 0xd14340818319ce))) (q (q (w 0x13c437c47a989fe 0x2ac441346f9859a 0x19fc29084d501f6 0x1e8c4cc86f91106) (w 0x223443c89350c22 0x125c53143b7876e 0x29b237cc4ff0c46 0xeda280c5011b12)) (w 0x65400143b78202 0x126b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,262463237744594295481530728452),(2,9445877009802451091630),(3,19949194611137382822494212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(17,515044718053547161499015979150),(21,139103322087600),(27,4685909879624235917343),(33,113260906021007),(48,1139537711398584340),(69,20097744001155713424360444489631882873664211927046),(73,66799497952345728448790661),(76,9961593115210722435078),(80,74357461319985226751139983),(81,1148557009711014095),(89,53199193144132843315757192),(97,42208100642526010571310295726876237979),(100,14942159953224739758086),(108,9408708775685859303581),(113,66497856775238581711151237),(122,262463237744594295481530785796),(126,208924121587772),(151,8117414157133750182035),(152,65893578449967793822720146),(154,144294679032498808326202026140991415001134),(170,130855843766437),(172,67405731857672160349945996),(185,725163659088871452),(197,123705259261976),(198,75564874335441879613825181),(199,548888),(200,188024743403599),(205,9408979023550479843517),(208,10773348923201055662084),(226,17613609726801645310645872814238875652),(229,10847144907794660253702),(230,10847144912193109417990),(246,1148557008704413865),(250,140754468380829),(254,115465403821325875768074319),(257,1441221704109490207),(259,311992928758686608703401328670),(262,1148557008301383839),(264,1842008535169384452),(265,1720444885033148487),(266,12483674284),(276,11807303351597028188180),(283,1139547059999326328),(285,14094708658021262041135),(287,210015244132399),(288,1396146124410445839),(290,1711436585126035507),(292,128452426897000134244352014),(296,115457101795687043277791276),(297,140753327480999),(308,633901773195591972935426293788),(314,106115355779241),(317,106115355779217),(328,163425616602537183589726994436),(334,9224480046622017282195),(335,4685765762786892619796),(337,11363464595622852853780),(352,633902377916805754471646159021),(372,3689794720588144123975),(381,210015244230715),(387,1860113651979329663),(390,1639370194458083372),(391,1108009767241474203),(392,75564874335441879278280861),(405,14905446626656480772125),(408,1071983720276615343),(409,106115557081245),(412,139100905971886),(413,139100905914525),(419,103915996954781),(420,1153060607593193645),(425,1135012671898681500),(426,14094443002825301549118),(438,210015244214303),(440,1720444885032951839),(443,1891581668658733082),(444,106115691282591),(445,140200686117036),(450,210015244410942),(453,140200551833772),(459,1148556458747240655),(472,80273342496835),(473,84627611602420354080899078),(475,76473708716116335408439321),(476,9408839381174900383916),(477,108311694327940),(478,109411205955716),(479,116008275722372),(480,124804368744580),(482,71937838568131166416920721),(483,1459221259950268420),(488,1031448572972146821),(492,1026932878649892996),(499,32040334654432609967423492),(500,12027736546106405347334),(505,113263121064070),(506,126457663250566),(509,6936846557056639626116645272100873),(510,1117016410699898921),(511,105015844151468),(514,105563719991321),(516,1117018065336598648),(521,15053020595190753755202),(523,112709740839044),(525,8707894651362471149736),(526,113809252466820),(528,14094852773214035787855),(529,120406322233476),(530,69217054412140212074381445),(531,218259904036963),(533,23623114829),(539,1153060606586691772),(540,1992383481145001558020),(541,23624032353),(543,1135033558257049673),(550,1022653937483642268201379291206),(551,1842030525603495980),(552,15680227902597896912910),(555,140204712976574),(557,5132071145447509560589128478040212),(586,1787974686227873796),(605,9445881521099197178046),(608,551314261058928101829838814208406013362182),(609,1040432130377638009),(613,633901773859751354871053779041),(616,9261251928781256556691),(630,1139540462795194525),(635,9445746397714998100125),(636,9335092958720137961629),(640,2854839792876397066122480945259640206367367316),(651,139653010940062),(652,130857387475110),(665,1148524020469325969),(667,15436906723),(677,1130533264211607716),(680,188023938277458),(683,1139547610896007344),(687,140203236368577),(689,126459139006505),(702,2251609936497483573855380341899308),(705,127008962322565),(707,1720444884026400827),(708,1072075721353374567144484126761),(709,17614238560735380151424580822902341649),(710,8523413685533043662982),(714,1648378493358686254),(722,136354475475017),(723,4259921493032401630224993643681661416394186776),(724,1135037413527748780),(728,9445804942310728138925),(736,1148544913941913775),(737,72241841050086835198623903),(738,9408965512752537133215),(739,1144045712428351662),(745,2854839790550308920728294323522868099400630432),(756,1878068121400131634),(763,6491133718588424492176406040780820),(770,21104030009139818081447655068085469228),(790,1144052860663316666),(792,140204444541154),(804,140204712976567),(817,1153061708313116862),(818,125355601207437),(822,1148541614802854033),(837,1751936540138848260),(838,626473528497005943554923872404),(839,1769950938648330244),(840,1787965337157812228),(841,127008761110703),(842,1751958533056086060),(843,1823994134176776196),(844,1842008532686258180),(845,115460868882579),(846,10367385457136368853017),(847,4685936905620382212137),(848,3449175),(849,3547445),(850,1026906481846722588),(851,178283314408939000453610389508),(852,1387141674538803220),(856,3481873),(857,13023761630398553096200),(859,1585320399242240021),(860,193520556793885),(861,3318037),(862,1148554809681100897),(863,7647040387261249927058151857864708),(864,3252503),(867,3449113),(868,3514649),(869,3547417),(870,3318043),(871,436899743067701256),(872,10367484533577781297172),(873,51177306242105847302383458256748167174),(875,3219749),(876,3252517),(879,14647174186978827886598),(880,633901773896261945780009869336),(881,3350823),(882,3547433),(883,1769972931565568044),(884,14352044320389790793794),(885,1783483730447679532),(886,14499618272979467206722),(887,1819512527466643500),(888,3088693),(889,12876304794493026664514),(892,1139532766213562525),(893,14942340130748496445506),(895,9076838516395476901951),(896,3121461),(898,51177427936563469212387987540404125700),(899,3383607),(900,1026904282823467032),(901,3137847),(902,3137879),(903,3547447),(904,66498041368781208153178260),(905,3187007),(908,1139532215585308700),(910,3350847),(911,1121527164602957921),(917,3547457),(918,3252551),(921,125357748330537),(922,551314261058928101829838814208406013362201),(925,548919),(926,3449161),(927,3514697),(928,1148557009912316094),(929,15237560094622271291418),(930,14610298737421724516418),(931,3318097),(932,80273342496875),(933,756685010740740136),(934,1026900988382969956),(935,900800198816596040),(936,262470492148165809933201719312),(937,864771401797632064),(938,1144039658133987369),(940,25703366726),(941,66499000599473590939918484),(942,1134987379439861884),(943,1143994578694602878),(945,2515281262251981717995589676318748),(947,819735405523927094),(952,2891897),(953,1035908187637710950),(955,684627416702812184),(956,1008886589873487968),(957,3416421),(961,269902968788186869195566759980),(965,810728206269186100),(968,657604719426961424),(969,1860053722890649650),(970,51177427936563469212387987541813526534),(971,1117012568181407864),(974,3121529),(975,2398355975300804935697),(979,1040455772025577638),(980,9335065917328345768084),(982,15385147558008749203476),(983,1585406172089524252),(987,9445881522749001547998),(988,1153052361860325581),(994,725163654659670032),(995,1040432130578964601),(1000,1153061709319733421),(1009,8117432152838212714560),(1014,9150490359409638965264),(1015,66524816064572),(1021,224854557270020),(1025,136904230830152),(1026,623989487800123290906336002184),(1031,4686017966014822866973),(1037,22951977030),(1041,633902378470293639577623445663),(1046,711649014467035166),(1055,42540427928835113841544427771346002072),(1056,981897982156251301),(1057,126457260343417),(1058,900803498021822473),(1059,1121488676393361432),(1060,76473044444180145037426716),(1061,9408852909568585629841),(1062,1153060606787821713),(1063,105565330604057),(1064,136902083084340),(1065,9445881522747390484639),(1066,1026940575633997924),(1067,9408965501757622247602),(1068,9408979012556504359090),(1069,1144039660952993913),(1074,1144039663100477561),(1080,9408911458013143294111),(1087,1026930678418055222),(1093,1148544913673478303),(1098,1491011),(1099,1026930678283837492),(1105,1148557008704037023),(1110,1135032463845720185),(1116,14020088513049668362285),(1121,140203236155558),(1123,66524816048176),(1125,76473081337668295141351581),(1127,1697926882668240934),(1129,6936696433977169444957),(1130,1153060608666992797),(1132,1116972980930379896),(1134,633901773380099977408807338152),(1136,337597995446056364462690448302451536887956),(1141,1026944422313402422),(1148,1711436585125765173),(1154,762648444787333532176175505428),(1159,860257356205727854),(1164,115461750888668854173556846),(1166,436899745752383536),(1168,1711436585125773371),(1172,188023401234505),(1173,188023401234511),(1174,626473226892776309469433274421),(1175,436893145997934600),(1176,18858385500),(1177,210015244755006),(1178,17613609726801645568909297045293121540),(1179,3383639),(1180,3416445),(1181,563017030140919868),(1182,563017030879158364),(1183,563017030409396301),(1184,421971238626495623837783361260723659489286),(1185,130857387319462),(1186,544759509646406076895413289100),(1187,8117513258868225253510),(1188,1860113651979305087),(1189,3383679),(1190,3137917),(1191,572025878327312444),(1192,11363464594523139842073),(1193,11363568183911840456729),(1194,84120693112872),(1195,1067452076055625780),(1196,84116934918184),(1197,136901277843508),(1198,98964100153396),(1199,136902083149888),(1200,105561169920064),(1201,10268639304),(1202,8053653528),(1203,2892061),(1204,98966314745908),(1205,3137657),(1206,1148557007965921468),(1207,9150310206077084893214),(1208,209461327659056),(1209,869283249036984350),(1210,77379369779402714337017896),(1211,1026943868463743049),(1212,274854729019115366590001463342),(1213,92369245175848),(1214,140204712886460),(1215,136902620217416),(1216,3137889),(1217,25703489616),(1218,84120693014568),(1219,9445881510652762488991),(1220,123155570753608),(1221,10268442696),(1222,1400652473018236964),(1223,77380587498735597859897501),(1224,1261030437329993745),(1225,105563384512576),(1226,864775245390069800),(1227,35187996295192),(1228,3514721),(1229,2892097),(1230,21542740048),(1231,2398355985748044693540),(1232,1400648624526098452),(1233,65974992961560),(1234,1148557009912447198),(1235,2892085),(1236,99510097608728),(1237,1153061709319864508),(1238,14026743905),(1239,100065826373686),(1240,1720444884831707191),(1241,3137857),(1242,1035953273654157408),(1243,571992890830938150),(1244,7010478906672380321934),(1245,8191070527389791625358),(1246,1387138925356941332),(1247,63477087367588006146745252399651520542),(1248,1153060608197492924),(1249,262470492037476332793191841836),(1250,1148557008570138820),(1251,140203773083820),(1252,1148557009240989885),(1253,563017031751532604),(1254,544965795038658580),(1255,1720563082667278398),(1256,210015244632155),(1257,77380587548269694793539741),(1258,6198831172421740118044),(1259,84116263829544),(1260,815243901798891560),(1261,3416373),(1262,572025876515258399),(1263,9408979010358152175775),(1264,3449209),(1265,1261023840260128773),(1266,210015244476478),(1267,1153060608801546448),(1268,9335052421375286984858),(1269,1153060608801546416),(1270,1153060609606402205),(1271,869283245211238428),(1272,1391681012522254396),(1273,14020097521897922011165),(1274,136892821962776),(1275,11437553318590417354790),(1276,226503757905980),(1277,4612235510912603635741),(1278,1144037465621381275),(1279,76775054583194764663054478),(1280,125909249630372),(1281,9076816018191502762162),(1282,1108009767845454002),(1283,9335065933273747415185),(1284,4686022467965317169190),(1285,900803495136141336),(1286,1441221704109391903),(1287,124809335308436),(1288,1153061706232570032),(1289,193522435891291),(1290,1711498158918287420),(1291,1585335794821365837),(1292,27649646684),(1293,4612235510914415722556),(1294,1387141674270367780),(1295,1139536614974398628),(1296,1396149973036736550),(1297,572024229395660862),(1298,628940642424331266672850886798),(1299,9224480046622017282231),(1300,11437553318590417379366),(1301,1711437685778513980),(1302,633902378470275647170151645208),(1303,194068164886588),(1304,436899745752399932),(1305,53332488634438),(1306,2398355985748044693524),(1307,563017030140600349),(1308,140753461969069),(1309,136903023714438),(1310,75264709141078651300274302),(1311,140204578291884),(1312,4612235516959917588540),(1313,8191210140077953073297),(1314,9445868003702573760684),(1315,136901412061238),(1316,1153052360383717552),(1317,125909249327237),(1318,9408839379524223492253),(1319,9445872513899338416309),(1320,98966650126361),(1321,15089914069593136472110),(1322,130855843790957),(1323,314470321470415540720478142508),(1324,1040433780048076967),(1325,1697984061635018807),(1326,66497856896837421320347788),(1327,4612172457769041362992),(1328,63473212927219888730776961222961381420),(1329,75566055071195379098968221),(1330,9408830389920510238877),(1331,2531609),(1332,756683907134595081),(1333,154487894016080),(1335,210015244238899),(1336,77078245480485829578571935),(1337,9408947493956786569375),(1338,1441220604597764125),(1339,9224227824150620070042),(1340,9445881522749001547966),(1341,9335160511064878538899),(1342,100066161770521),(1343,9408965508355497320607),(1344,1261037034399662085),(1345,138550679928857),(1346,1261048029516038149),(1347,1026907581358350366),(1348,125908712800453),(1349,62870636653085369849487502),(1350,66497856833787026402869381),(1351,109961766567961),(1352,7674624745369370738828),(1353,945892580172179107348673470508),(1354,1126035161940942995),(1355,68725987041350),(1356,801728155383660691),(1357,100615985537171),(1358,9408947493956987871391),(1359,8523260544995784310824),(1360,2582836933434120806408),(1361,9298023808193998979227),(1362,9408654724793481027741),(1363,1441187618913329169),(1364,14905446628855839596585),(1365,1720444884831707167),(1366,138555176222816),(1367,140753461944496),(1369,1121523316177813670),(1370,66497856833787026402869393),(1371,900799093062967305),(1372,8412584580857035210768),(1373,32039854985043497655148548),(1374,2576128490155799620174094440783916),(1375,1153060608667295932),(1376,1108012517093662791),(1377,66497856896837421320347796),(1378,1035937873578754089),(1379,126457259958313),(1380,1153060609606852796),(1381,9445881518900173889726),(1382,1153052361591693488),(1383,67102135271650004401627281),(1384,62871559003799854343397511),(1385,4685968426419525902353),(1386,1153052360450637933),(1387,77077544328550300773507217),(1388,140203236270257),(1389,125909249663177),(1390,139101174472878),(1391,1108016365720871110),(1392,1720444885033402430),(1393,1720444885033033759),(1394,66524816064560),(1395,572023677492002847),(1396,9297978754048064987190),(1397,9445881518899099844780),(1398,77380587570812985120686244),(1399,77380661402821424854696095),(1400,7121262956098378498064),(1401,572025878663102526),(1402,869299739899117598),(1403,8117450179332826775684),(1404,725166955476254736),(1405,981897982156210240),(1406,9408708775685859311775),(1407,1144034165945630846),(1408,62871559003799854209179781),(1409,140753326710833),(1410,564567156582745544208336289949),(1411,208915598762076),(1412,1711436584052031547),(1413,5030552625516973389041000359534712),(1414,115464222261428487545389103),(1415,1148557009039663292),(1416,614076294861681134167680811156),(1417,14020966716625669070893),(1418,1711436584052072507),(1419,17614238560735380151456110419145769004),(1420,207259619721224),(1421,1153061707843240112),(1422,980480551227314684194674253890),(1423,68916889267324277317238932),(1424,28791513185),(1425,77380587548290036698243229),(1426,25636626539),(1427,210015244263483),(1428,1022615853037272397103374770303),(1429,1035953270835585078),(1430,1153061707843354814),(1431,175934544551998),(1432,136905774579814),(1433,14094897809210108289103),(1434,1441221708136063035),(1435,108312969494662),(1436,125907303022726),(1437,1441220604597854239),(1438,1008926177124515936),(1439,1148555359436914878),(1440,9297974246605583335548),(1441,1441187618040832017),(1442,262474118076930293647676858374),(1443,1139532212363051036),(1444,9408965508355497320620),(1445,1153061709319471277),(1446,140204712566957),(1447,7637744768021773295756),(1448,1837529677708247086),(1449,140203236565158),(1450,262470492037476332790507159556),(1451,9334935305786890158132),(1452,572024227247931452),(1453,9408947493957323702462),(1454,9335047910078071111704),(1455,4686022469615054446621),(1456,77378373754336014173970577),(1457,1117002666804551721),(1458,51177428023221085793878941840464576518),(1459,194072326029374),(1460,9335115471767049961629),(1461,1148553159809441964),(1462,1008916275814727721),(1463,1819515279198765102),(1464,1117019159478968361),(1465,136352864862305),(1466,9445602264933595340945),(1467,86871619592216),(1468,14832050273),(1469,636377653827614623332912382109),(1470,210019539738707),(1471,1117012568382709880),(1472,1148524020670595096),(1473,9445872502352050094257),(1474,274854728576352975324545826832),(1475,1108012515215138985),(1476,9445872513896452366510),(1477,1026920775497990185),(1478,572025878663102524),(1481,1144024264971427881),(1482,262472305979671133941301526556),(1483,77380661402830224773333190),(1485,11363649245956354228265),(1486,23624130657),(1487,77078245480477032680317118),(1488,1585335794821341201),(1489,193522435891229),(1490,12953534641),(1491,99515802632220),(1492,1711505855499567196),(1493,74357461319984127709347974),(1494,28790497372),(1495,572024230268117084),(1496,210015244755054),(1497,66498484090639526938181777),(1498,9445881521099733713071),(1499,140754603188429),(1500,7674633752569565028492),(1501,9445881521099733590175),(1502,68916557090809215412502669),(1503,125357748715641),(1504,1026920227554115624),(1505,1067478469435760772),(1506,12101960372664677203976),(1508,11437445232199360462895),(1509,8120967260),(1510,126459139391609),(1511,1148547662855405744),(1512,1441187618913361937),(1513,1026930679089143872),(1514,1148554809681158351),(1515,14020088513050138124341),(1516,122608969900166),(1517,8120967248),(1518,1747456585514975276),(1519,193520556646417),(1520,940927526516756041472816939028),(1521,126458804101254),(1522,9445881522748464226476),(1523,1139548160517742812),(1524,1153060609606852828),(1525,9335174024613210783912),(1526,125907236061293),(1527,1153047412648550576),(1528,572025878662783005),(1529,4686035998006122553373),(1530,563003285909954620),(1531,131404995559591),(1533,7010550965916021244049),(1534,188021991923785),(1535,62870636653085369849487496),(1536,120960977502356),(1537,125909249466541),(1538,864795044384989340),(1539,129757876101284),(1540,129757876101316),(1541,9187519006128649724039),(1542,140204712665245),(1543,1121527164602982497),(1544,140204712976577),(1545,1035925232349929606),(1546,572025880273862718),(1547,62870599741582824055185553),(1548,990907379897245829),(1549,9224480049372071608498),(1550,1153061707238989983),(1551,27716632646),(1552,8120844358),(1553,991299),(1554,3375225),(1555,2031683),(1556,3448953),(1557,1860056472005189694),(1559,1108012517094449353),(1560,1148544913740783817),(1561,1026926830060077110),(1562,1153061709118496990),(1563,1441220604597878837),(1564,3539065),(1565,9445881514501254799550),(1566,1153061707440578750),(1567,8449626707038980866180),(1569,2801731),(1570,2150098843603716500110998375702549),(1571,1031445275040972933),(1572,1153061706232479903),(1573,1139548160517439645),(1574,25300836444),(1575,3407993),(1576,127008962584740),(1577,129757741654180),(1578,11363487112520337170452),(1579,810742502202318997),(1580,1441187619047546897),(1581,1720444885033033783),(1582,139103590695076),(1583,1062975421308969141),(1584,129757741859017),(1585,1387141674270367764),(1586,9445746397715199426717),(1587,1153051260939149481),(1588,572025880273494071),(1589,113263121064073),(1590,1153061708178972880),(1591,127008962543780),(1592,1153061706366836926),(1593,1711437685778645084),(1594,7563957791726800871560),(1597,1153035317550645423),(1598,1153051261006373040),(1599,11363464595622852796441),(1600,129757876101321),(1601,1153051260871901359),(1602,77380661366800326631866544),(1603,1855518784765730845),(1604,8449559153044570308740),(1605,1139536614907412668),(1606,140204712960220),(1607,140204713017569),(1608,98967322140813),(1609,125909249400996),(1610,1148518522240155807),(1611,139103724937417),(1612,9408654726441876037777),(1613,77380587570814084632092829),(1615,9224412492627606724791),(1616,140203236311206),(1617,74357719596934551949320338),(1618,887308094182588581),(1619,8707903660211597377704),(1620,9335174023513095176360),(1621,1040457421293019305),(1622,1139540462862344349),(1623,981897982155882520),(1624,12147966099),(1625,9445872513898734149806),(1626,14020088513049064284205),(1627,262474119257666047147497807878),(1628,15385147558008279416877),(1631,544968543817842724),(1632,563017030140698653),(1633,175934678769724),(1634,22952960070),(1635,1472738107891236910),(1636,139103724937380),(1637,1139537714687156393),(1638,1031445275041407124),(1639,1139536614974202029),(1640,1585320401322975249),(1641,28790497360),(1642,11437445230550093045801),(1643,762647537982319881949832167444),(1644,940944446718709452740841930796),(1645,609138741169542754876534358150),(1646,74357461319985228361810054),(1648,11363464594523139940357),(1649,1711437685778645052),(1650,14905541226988472623148),(1652,1387177408666705956),(1653,1720444884832018511),(1654,32947139744644019507281964),(1655,2150098845719447346883892655210500),(1656,51177306242105847302383461005527236614),(1657,207266465685566),(1658,69827377963070),(1659,1787965339640938500),(1660,19948309149407446254534660),(1661,11363649248705133256724),(1662,1711436585125814331),(1663,9076838540037124972679),(1664,227056332455986),(1665,11363487112520941248532),(1666,123315119627687931564097602),(1667,1026926828181028918),(1669,7305658338148032249991),(1670,140203236565190),(1671,1148522370866495654),(1672,9334903781686459678748),(1673,1148518522240204966),(1674,139103590449316),(1675,14610298723676822274079),(1676,8117378109642684268596),(1677,141304223498304),(1678,11363433064927097757716),(1679,1153061709118496958),(1680,9445881521098123124919),(1681,1153060608197492932),(1683,6641575533349660557364),(1684,1148557005885464733),(1686,981897982156111924),(1687,14905446628856175190060),(1688,140203236540614),(1689,981897982156128310),(1690,1040432130981879953),(1692,1135026966690889852),(1693,1035947774888738918),(1694,1153048512159940783),(1695,125909249401001),(1696,125907236135081),(1697,981897982156013608),(1698,12483698857),(1699,140200551743647),(1700,1153060607593250990),(1701,14020088505352482988085),(1702,1387176309222187044),(1703,14905446628856040955950),(1704,6198808639032118452264),(1705,114859316620739711664037924),(1706,837762450564874376),(1707,626464157218668824716580651153),(1709,105015642783903),(1710,77380661420849021262028934),(1711,633902378470275643323538981022),(1712,981897982155915292),(1713,11363464594523139973161),(1714,1008899231706431540),(1715,9408848406517640323168),(1716,11363649248705133297709),(1717,1148557008704037033),(1718,106115691372716),(1719,626464157218722868461999202452),(1720,11363685274753373192237),(1721,9445746397716005118112),(1723,1148557008704020639),(1724,77379369905517797554552856),(1725,9372022476213258363054),(1726,77378373745327715139190943),(1727,77380661434362018496241847),(1728,1824030971037630470),(1729,1139536614974136489),(1730,1108012517094187174),(1731,9150598493085333971064),(1732,9335065932173363380383),(1733,9408956492908697215096),(1734,1139548160047980764),(1735,628940642424331268322118328462),(1738,14093884496541143916583),(1739,9150657026134043983974),(1740,9408956501705730130040),(1741,125907840344228),(1742,127004733988935),(1743,1062975419631083653),(1744,135805055565988),(1745,2150098845719631791801134055735300),(1746,1040432131183337631),(1747,1153051260737888432),(1748,66499000473372251483439244),(1749,62871780364728738858016904),(1750,1153060607593136285),(1751,9445881522747994398879),(1752,5192923325414011229617768054988956),(1753,1842008533156110345),(1754,1040432130780610719),(1755,11363464594521126412293),(1756,633901773749043862782241743005),(1757,9408843892471176093750),(1759,125909249589285),(1760,14094443012725268275297),(1761,591805162288193768964094099480),(1762,113263121064079),(1763,9445881522749001294014),(1764,1387212592636002324),(1765,51177427936563469212387985891740778502),(1766,136902150111284),(1767,1950091627557322772),(1768,127007486189734),(1769,1153061709319823553),(1770,139653077254216),(1771,851279296895164548),(1772,1117018059967111209),(1773,837764099362381959),(1774,42540427886736085599074359456962650136),(1775,9445872502352587006140),(1776,1026943868463743017),(1777,1026943871618064480),(1778,9335119953376310501508),(1779,9408879933363091505321),(1780,1026904286044692504),(1781,810740300024422452),(1782,1026919682362253364),(1783,1144039658134380585),(1784,633901771793495298795079532568),(1785,9150454360302924267574),(1786,136350046027801),(1787,633901771793495308140928368694),(1788,981897982156275784),(1789,1697890048424574996),(1790,1026926829254770742),(1791,1265544484197007380),(1794,1076487319165960318),(1795,7674777890300112208007),(1796,77380587615850080905953463),(1797,1148522920018280607),(1798,7674633752569565028488),(1799,27717591122),(1800,41210530509533317509903960959219826808),(1801,74959046177398833338679416),(1802,77380329325407001470845103),(1803,1261048029516038161),(1804,77380661434346625333190813),(1805,1153051260939264175),(1806,633902378470284639525328380024),(1807,77379960349987631531458728),(1808,8707894651362471190696),(1810,75264155684706096182706273),(1811,9335183040058936975532),(1812,77380661434351570652618924),(1814,193520556695569),(1815,512560070679870683213390626860),(1816,9408843892472384053320),(1817,77077249176143169047486504),(1818,2576128490155799620174094575067180),(1819,633901773380099974107588034728),(1820,3579028678404768735252),(1821,77077507507122496574054502),(1822,2150158270771006118239079124811820),(1823,7084410015749225414812),(1824,1139540463332327612),(1825,8191340761509778415773),(1826,7674750867053080797319),(1827,8194826372417464354146006098804744),(1828,77379554490089513927573649),(1829,5192910944804508034723052925460600),(1830,1026930677478531144),(1831,1026907584579575838),(1832,1035951067718484009),(1833,1035951070872805472),(1834,1035920283473485848),(1835,1026913084218744856),(1836,1148557008704037045),(1837,1144040760464621689),(1838,125355600846921),(1839,1026920778719215657),(1841,1130530515231039654),(1842,75566055071195379099197599),(1843,1144040764491153529),(1844,1035926878462713908),(1845,1035953270701367348),(1846,122113314269300151913250860),(1848,77078356093365488548495390),(1849,1035953268822319128),(1850,1026906485068455964),(1851,9445872497403442348204),(1852,126459139653753),(1853,124809201172684),(1855,9408879909723121746089),(1856,51177306242107358681032419525148164102),(1858,123158792175712),(1859,14094897927407943819343),(1860,125352379449440),(1861,1026919675986346025),(1863,9150233644879728287753),(1864,1026919682361860148),(1865,136900472733736),(1866,92367030583336),(1867,76473081517835373604405416),(1868,1139532215585407016),(1869,8523301086194899755143),(1870,1026926273056210985),(1871,77380661434359818600587447),(1872,136895640633398),(1873,136354542321736),(1875,136352931709024),(1877,1157564203729944616),(1878,12987656384900228374625),(1881,141304223744096),(1882,123707138310196),(1883,8117414157133615865989),(1884,8191286718314249969809),(1885,8301967182756507279505),(1886,67405252188283597323616392),(1887,62568921720526575439585416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e432581d10d19 0x13c433f83451b5a 0x2864183880a89f3 0x1a3626a84ff1026) (w 0x114c1ec80091475 0x16742cb8557141e 0x16dc2abc26d1b0a 0x202c6d68c9b1b72)) (q (w 0x19e416a84b504d2 0x180c06384b10d1a 0x9a61db806101a2 0x3a545f585771d11) (w 0xedc30784b11006 0x1a94408468d84d2 0x37040ed89ed100e 0x1a96068894b1292))) (q (q (w 0x2136591884d1b69 0x286640387c9104a 0x2054419884d0fad 0x21365ef8a190aee) (w 0x20bc7048b231195 0x119c07d884d1022 0x1da4290852309aa 0x12d41768beb0d4a)) (q (w 0xedc301868d0cf2 0x9a6134806101a2 0x13fc265c4cb1959 0xb44750880b1a22) (w 0xedc134839b0cf6 0x155a134c06101a2 0x180c64d8db903a2 0x13fc6d685b7096a)))) (q (q (q (w 0xd1426545578cf2 0x9a2265c67909fe 0x2fac74542698202 0xd74554467b90ba) (w 0x19ea346c3a3073e 0x183c4ae887905aa 0x9a60808269076e 0xede15b88951269)) (q (w 0x19ee3108daf13d9 0x13fc3e88e2913d9 0x14146b046a58c42 0x323c61a80a30b3a) (w 0x208440986210c0e 0x20fc178484d9d66 0xbca465c0fb107a 0x31c46587a909f2))) (q (q (w 0x184068884d1d66 0x141458f44f984d2 0x30d40518c8d0b3a 0x13e43108607191e) (w 0x213427f8eb3018e 0xfdc134806101a2 0x226c07c883089f3 0x1ea647f86a50cf6)) (q (w 0x167428284af163d 0x323c61a80a3191a 0x13e46ea86210c0e 0x31c42684ff0f52) (w 0x9a4759806101a2 0x13e628e85a48147 0x29f22d2c3c90951 0x172427647a98202))))) (q (q (q (q (w 0x2e1c28c8aff0676 0x12f420183c91ba2 0x7544e98b7b0952 0xbdc27f88a30c16) (w 0x28c28e80d11042 0x9a44518061018e 0x2bd40b5898e909b 0x208427f884d0cfe)) (q (w 0x34413481531146 0x20f2426c2b700c2 0x2e7465948a381f6 0x3ab445143918722) (w 0x26640518269109a 0x22a2051c6110f46 0x28c134884d8202 0x40433d880a9197))) (q (q (w 0x18406888cb0cd6 0x2cbc44948cb8146 0x202c27f8c0d0c96 0x19ac22b83570202) (w 0x28c46588a30c42 0x9a430887a50e56 0x2292051c06101a2 0x19ac35288cb8202)) (q (w 0x9a40518925103a 0x1d52051c06101a2 0x23c416a887717d6 0x1a9613480a3096a) (w 0x132e265855705d9 0x9a447f88210d4a 0x31c05184b101a2 0x14444d2455780c2)))) (q (q (q (w 0x1c6249ac5bf0d4b 0x24d422b8cb30cf6 0x19a431080d11b5e 0x263e080889a926b) (w 0x155c32489350f51 0x34b2051c0a300c2 0x32cc287851109f6 0x19ac22b8c351776)) (q (w 0x9a444886070c42 0x28e0518a510146 0x1f92134c10110f1 0x15cc2bc87f51b62) (w 0x28c3fe84f1107e 0x72a2abc39b0cfa 0x2b94152823b03ce 0x1ad436e80d70642))) (q (q (w 0x1a8c0c7868b0d1e 0xd8c14587991296 0x18443d2870f1452 0x5b4645850083cf) (w 0xa943ef83130dc2 0x41c0f3801d01aa 0x155c3f4828b021e 0x13c403080c70a9e)) (q (w 0x1ff430887a50d46 0xfdc33e80a30fce 0xb342bc87e48a03 0x29642e945578146) (w 0xd0c5e1802f05e6 0x191c6c684a9025a 0x188c24b84d30c96 0x19f42978483195e)))))) (q (q (q (q (q (w 0x4b627881791b12 0x2b745d285b70bb5 0x16745f38abf0c4a 0x4b42838529195e) (w 0x1fac0bc8d890aae 0x18406383f70a02 0x19f405187fd09e2 0x28c3f988010316)) (q (w 0x62e0c78cf8825b 0xa92269c10b0d21 0x42c370818b003a 0x2aac5378615017a) (w 0x1e943cc86a31296 0x1f9c308880f06d2 0xb3474b8e568a03 0x19f428087eb09e2))) (q (q (w 0x28c03088010fc2 0x140408687e88a03 0x1fcc09680a30fc2 0x62a096c0a30ffa) (w 0x31443fa45018032 0x355a294c1930332 0x1ae458e455782d2 0x1ff22e9c42b0a46)) (q (w 0x13426046478af2 0x231c0f5846b1a9e 0x1484215852306ce 0x155c3e18c5904ca) (w 0x13fc591867f0fd6 0x1cac3fc818f0a9e 0x266449b87a50dca 0xc1c3f285290f46)))) (q (q (q (w 0x1fc44a481db0382 0xa92026c6110f32 0x1a8c19086bf0bce 0x19fc6ee46bf8f4a) (w 0x35406686be8dbb 0x31c0a9804d0fbe 0xc1c3f287f10a52 0x2e12026c6110f32)) (q (w 0x10ac62c865913ca 0x1343f083690a46 0x191c3f886dd0fd6 0x252c18389990fca) (w 0x1e943cc87a30e56 0x1fe40c780610c22 0x13605187e70ffa 0x177428c84071aa9))) (q (q (w 0xa9452c85b70326 0xc4c1a1833515ba 0xbcc33f82810b4e 0x1fc452d83630fd6) (w 0x1a8c4a5899909f2 0x18443d287990f46 0x147402687e90516 0x1f9c3fe8801025a)) (q (w 0x3674256404d8146 0x27dc1c286590382 0xd8c38389371296 0x1f945f58708825b) (w 0x28c307896505aa 0x4b46434307809a 0x2882203c28b06c6 0xcac27cc36f0386))))) (q (q (q (q (w 0x174c3ba86a31736 0x1c1c08786970d22 0x14a606680d50516 0x1bf43b486b71735) (w 0xb9c5f587f50a52 0x1f7c20387eb1346 0xc1c3f484cb0516 0x1fe43f3818f12ca)) (q (w 0x13425887f30c1e 0x28c4008061018e 0x181c3378a2c809b 0x115c3708cc2860f) (w 0x1cac18387eb0cd6 0x1f9c3fe86110f4a 0xc1e02686210146 0x13543258c051965))) (q (q (w 0x1f7c3f583211462 0x115c2658c1106ae 0x1fcc32486690c42 0xc1c03080c70962) (w 0x18605187e7009a 0xfc42b284630091 0x101e2ba88b2860f 0x220a231c4b300c1)) (q (w 0x26c05a44cb8966 0x29bc30a8cd68a53 0xc8440945658cae 0x169e06380e518c6) (w 0x1e9438781071281 0x191e08789cd0c22 0x1926403880f1049 0x1ade43485791315)))) (q (q (q (w 0x1b7603086bf85a6 0x112c370c44f16a1 0x19641c284ad047e 0xc7c0b9836915ce) (w 0x252c49b8321062a 0x379241fc6110f32 0xd540fc8c4b045a 0x1de435b8d4500d2)) (q (w 0x4bc0a8808b024a 0xc8440984ff0296 0x23dc089818f0626 0x43441887991296) (w 0x41c03086a30b4e 0x28a40e0810f06c6 0x226c30887a50e1e 0x79a045c8fb0dba))) (q (q (w 0x1a8c63182a5003a 0x79e14586110f4a 0x43c0f3883f0115 0x184089854f020e) (w 0x23ec36e889b11ee 0x18942cf8d7c8117 0x1a5a0f3c64b0c9e 0xcac32380cd01aa)) (q (w 0x79c27f88130636 0x43441888f70626 0x1e9438784f9021e 0x332447941e78c22) (w 0x79c1528b9b0326 0x22c44b982e510d2 0xa2c086808b1a36 0x1e9435186dd1136))))))) (q (q (q (q (q (q (w 0x184089818f0c22 0x132c23188ff11f6 0x22e03084b900c2 0x2e6a0f3c28b1735) (w 0xadc3d4431b8642 0x25b44e4866286ab 0x2edc6a18e990a1e 0x2152265c3871892)) (q (w 0x18844b68ac909d2 0x27ac6fe4647976e 0x15b46fb8add0b76 0x3a6235bc2810ace) (w 0x217c4ba86091d3e 0x18bc35b856f0ace 0x321428a46b78ca2 0x145633184e90c8a))) (q (q (w 0x36ea322c56f10bd 0x2b740cd8c1d0c12 0x15c4476419b870e 0x20fe2b589068dbb) (w 0x22a249ac597194d 0xb944008101059a 0x25d61aa8b7692e7 0x2f944ba86b7113d)) (q (w 0x27261a18add0b76 0x16ec28a8c8d1cf1 0xdec56e84b70a3a 0x27241a1833504ea) (w 0x32bc1aa86b684eb 0x12f41408a111a76 0x25b427d84e90a3a 0x2b2473c435584ea)))) (q (q (q (w 0x188413a8355096e 0x357c30482f284eb 0x2c3c274859f06f6 0x147415089c912da) (w 0x12dc421435584ea 0x9d66e9827506aa 0x143c1aac101195d 0x312456e819b183a)) (q (w 0x15bc69d419b870e 0x12dc0cd896d09d2 0x31245db84cb1086 0xd5469946b7870e) (w 0x66c4b682cd09d2 0xe1c6248bb705ca 0x27f40b1419b8d6e 0xd5604e8ebf02b6))) (q (q (w 0x39aa35bc5731165 0x8542dd8515191a 0xd0c19a837b174a 0x15c442e4515867e) (w 0x14566e985149393 0x18845648dd31cd5 0x2f324e9c51d0a2a 0x2b246e989d305b2)) (q (w 0x145628e85150c42 0x30724e9c5671165 0xcd469682150a1e 0xe1c624833f0686) (w 0x13a42b38d3a866b 0x312419a896d0c8e 0xcd61c38bb71ba6 0x23b2323c38d1891))))) (q (q (q (q (w 0x17fa4b6c7d900b6 0xc0c2ff49eb892e 0x32343e88537069e 0x115c6af84e9092e) (w 0x8942ed434f8c42 0x27b41a749fd8b3e 0x29e427485bb0c96 0x27f21a7c6211abe)) (q (w 0x16e435249ed88aa 0x18841ca8cb28d4b 0x28662f384ac93fb 0x344516cdff022d) (w 0x128c2a24a3b8642 0x348c3118a8894a3 0x188c5f44a6d97d2 0x30242da84a31512))) (q (q (w 0x1f92555c597181e 0x15a44354ab18972 0x227c07d8e70957f 0x2c3e07f8dca95cf) (w 0x2c3a58ec4831a85 0x2b7440a823901a2 0x23244818313068a 0x2c3e0688814868b)) (q (w 0x241258fc9351ca5 0x1eda482c4a9018e 0x16e43048be513da 0x2c8e2828c3493db) (w 0x262a597c5111839 0x35225a8c8f30ae6 0xb3444d4b7b95ba 0xe1c6244b858202)))) (q (q (q (w 0x13a427d8b3c970f 0x8525c8ca6d171f 0x18946c18d451906 0x2b725ccc5970be6) (w 0x1fc25ddc2811906 0x29b25e1c7f50ae6 0x17bc2544b999732 0x32a42f98c5e978f)) (q (w 0x2fae2cb8be91382 0x39da5fcc56b10cd 0xdac3774c058692 0xcd619a8514981b) (w 0x30466248b2f1c15 0x1444616c50f10a9 0x192c27f88169883 0x21b45cd83130642))) (q (q (w 0xc845a3864a98bf 0x2d1e4128b9b0626 0x27f438c831b1a85 0x2d1c33d85110a1e) (w 0x188462f8c3508ae 0x310461a431b976e 0x43418d89011066 0xc6e5db86210516)) (q (w 0x34ea33dc5111c75 0x30742748b890c8e 0x1884443867b13be 0x143c4ef4647976e) (w 0x7434885d28cf7 0x26643518c63054a 0x43c083873b0f46 0x1c6630887a50516)))))) (q (q (q (q (q (w 0x8e10482730045 0x217442f82c510c1 0x24a412186de8e77 0xe1432c88cf0ba6) (w 0x21dc4038363021e 0x1e644a5893710de 0x149236fc7a31332 0xe82467c46d09ba)) (q (w 0x24a412849fd84ba 0x1fea5a3c4930c3a 0x9d428a40cf819e 0x218430788770996) (w 0x1d4402886988997 0x3dc07f85158826 0x10ac35c80d1022e 0x1345e64b898a46))) (q (q (w 0x132c026c651096e 0x310608087e48997 0x132c150873b05b6 0x66c13a44cb90c2) (w 0x2efc2ba84ca8337 0x33e067899084eb 0x404265c4b70fe9 0x5ac58789908e77)) (q (w 0x3ec1d788331572 0xdf468387f5068a 0x2dec138873b113a 0x1a8c365852109aa) (w 0x18443d189990f4a 0x1fd21a2c8b310d6 0x30cc16d837d8202 0x9d44598345110a)))) (q (q (q (w 0xc6a13acde3177e 0x1e94351885b0ace 0xe441a743458c22 0xd3e30486210736) (w 0xe4c4298c491c65 0x21dc42f8bb7069e 0xa841a28575069f 0x9d430887a31332)) (q (w 0x31245978822868b 0x3a6433d43918c42 0x20945db83911a86 0x15d433dc87710ba) (w 0x27ac6af473b821a 0x39640a9838b0a6e 0x18845a686090526 0x21dc42f834f0cf6))) (q (q (w 0x26641a2873b0aea 0xd1613a86110f46 0x90c2258cc707d1 0x29bc15e84ad0aaa) (w 0xd8c08783850cb2 0x136150804c8487 0x1f9215ecb291799 0xc945e8434f896e)) (q (w 0x7f4225c7511386 0x135460282390aab 0x1ae429185210856 0xfdc42e81f5100e) (w 0x15d45938b251886 0x252c3d18999009a 0x1e943958799126e 0x9d45df83450c22))))) (q (q (q (q (w 0xd5c22b8bcc809b 0x1e943958321073e 0xc6a1a2c2750c22 0x192c694889d0ade) (w 0x21ac1a2881509fe 0x1e943518621009a 0x277a18dc2750c22 0x20ca1a2c391185a)) (q (w 0x2f9444e8345021a 0xd165a68c050b76 0x2f94419810d1139 0x13a442a85b90722) (w 0xc6c4428b4d068a 0x1d4218dc04d176e 0xc8435c88c704ca 0xd1630887a31332))) (q (q (w 0x7f41a282bd1029 0x148c215889d09aa 0x252c4cc82430a42 0x1e643d1870f126e) (w 0x240c1fb86110f4a 0x90a15ec86b1192 0xd1638389371296 0x1ae42aa4391984a)) (q (w 0x1cac4cc85230856 0x2c9c49b87a50f46 0x36945e645559296 0x12dc3fa80fb1066) (w 0xe4444e8293180a 0x2de415e888507ee 0x2efc026831b1216 0xf3c60c404d84ea)))) (q (q (q (w 0xaf61b389fc84eb 0x38da026c04d1bc5 0xc6e4e08343067e 0xc6a0cdc60f0335) (w 0xf34421431b8b2e 0x24d43d286a3120a 0x2fa42fa82a10c22 0xacc254467b9382)) (q (w 0x15e4478473b95da 0x16f470a88429047 0x301439d83cd1512 0x17ac2cb885d10a7) (w 0x2fa431185f50be6 0x221a482c67b1382 0x19ec4e089350ade 0x17d43118853120a))) (q (q (w 0x2fa44e085eb0be6 0x2c0c292467b8b2e 0x19ea429c3130746 0xf042a2467b96f2) (w 0x2a24008800d0026 0x19ec02649058b2e 0x277e13982148cf7 0x13433d82a1163d)) (q (w 0x1cec1e68b6c93d7 0x2fa42fa89eb1106 0x19ec434804d0b2e 0x175423a88e293d7) (w 0xce42de89fd8af2 0x165c4f58b8f163e 0x27ae33d8869009a 0x21a472985b513f9)))))))) (q (q (q (q (q (q (q (w 0x19ec4f589c1171e 0x62a026c04d0b2e 0x12dc433467b820e 0x27ae2c785449383) (w 0x1d1c37d8b4708e5 0x148c2158ce503fa 0x24dc4a58999073e 0x1e8c13082650e56)) (q (w 0x184446387a50f32 0x1474755804c88e7 0x13433588768e8f 0x1b7c1a249fd8a3a) (w 0x1b7e328879910c6 0x15cc67282630ea1 0x275c19083a3073e 0x148c0fe86fb0dbe))) (q (q (w 0x218c4fe86b90856 0x24dc3d2872b10de 0x1e8c4cc87991296 0x1d1c099886b0c22) (w 0xfec4f18aba8dbf 0xd9c11f83a087f7 0x148c0fe83fb0aaa 0x19ac43b86b90856)) (q (w 0x1b2c395886f10c6 0x1e644a589370f4a 0x1f942aac7a31332 0x184428e804d0dbe) (w 0x13045b746df8e8e 0xd9c01d85730ace 0x124c4f289d1095a 0x10ac29181fd0ec6)))) (q (q (q (w 0x18bc33588770a42 0x21bc431851d009a 0x26643cc894b126e 0x1d1c43586110f46) (w 0x2b443a546df8dbe 0x134a4fec1691602 0x2ef40a844d3820a 0x1bcc2714a6f960a)) (q (w 0x104c067875089c7 0x10ac29181fd07f6 0x19fc20340cf8d72 0x7f636f851d009a) (w 0x8421fdc0530ff5 0x1e6449b8c43020e 0x101e02989e28423 0x3a1a379c0531501))) (q (q (w 0x1e644f1c94b126e 0x247a55cc7a31332 0x1cd45b74aed964a 0x3bc1a588e08e6b) (w 0x15d436f48e189fe 0x11ce19084729607 0x1b7c582c4b70e65 0x252c36380ce961f)) (q (w 0x112c3908725126e 0x994572835d06ce 0x1dc435c85230ea2 0x2ccc2238758819f) (w 0x2ae4308444b8a46 0x1d6472e80ce8eb3 0x77c0d7874c963f 0x48c1618da5042a))))) (q (q (q (q (w 0x19940a78157024a 0x2274588860b0526 0xe44077834b11c2 0x13fc5e68e5d00c2) (w 0x3ec4198b1f102a 0x1b7c3078b0f0fea 0x232448181fd0736 0x1474026866b1216)) (q (w 0x9841d141579606 0x1dc421541fd864a 0x17620abc1570dbf 0x24d471089190b56) (w 0x1652470c5970a6a 0xe1448cc653048e 0xec65b43858bc2 0x320445a403b895a))) (q (q (w 0x15e433f8597115e 0x147402687470ade 0x1e341c2474782ae 0x11dc6a14b038df6) (w 0x12dc47844778902 0x26c44ec88e08903 0x3992470c87710da 0x9cc1aa49d9892e)) (q (w 0x192408689d684e7 0xabc6534649904a 0x852587c597180e 0x11f42da802302aa) (w 0x18943118a89013e 0x301c0b78b0f0c9a 0x165c29a854507a6 0x148c26a84710f92)))) (q (q (q (w 0x210c32487710a42 0x19ac43b815707ee 0x27043a3851d009a 0x220416488988047) (w 0x23a447884730722 0x20442bc8113031e 0x1343358747096e 0x8e01185790a3a)) (q (w 0x1874256870d11c1 0x119c3b183f90926 0x1d6429085230856 0x21bc089818f0c5e) (w 0x1d1c433877110ee 0x4cc28e804d0cd6 0x13fc25b88430a9e 0x942239c1570046))) (q (q (w 0x312c10b894b0c2a 0x184449a841b0f32 0x1d641c888990592 0x14d42a785970e8e) (w 0x15e424084b71086 0x1474026866b08e6 0x1842011c1570046 0x1d1c3f288070aaa)) (q (w 0x11ce28e804d0046 0x33e36f8759019d 0x1fc440888e911e2 0x243406745559182) (w 0x396c46687f7102e 0x15541e685450a6a 0x1d1c23985790ade 0x1474026866b0046)))))) (q (q (q (q (q (w 0x12f2026c1570b2e 0xd340db40cf8c1e 0x283c62580ed01de 0xf3468a85450be6) (w 0x165c02684ff019e 0x8e01181570a3a 0x15e429a8c6111e1 0x19fc0cd404d9cb6)) (q (w 0x66e00e818a82af 0x1f3c0728c171aad 0x18744d8882b101a 0x63c31787c509c6) (w 0x2c0a239c4d50226 0x19fc63345558926 0x15941b7832a8c93 0x1f8c43d871901aa))) (q (q (w 0x1bec20982110c92 0x165c16f8c8d15da 0x1a8c089818f0c5e 0x14e43cc894b0f4a) (w 0x148c23484670856 0x266429084d909aa 0x19244c942118f46 0x90c478432b8b2e)) (q (w 0x8c25b832b191a 0xcae0838cf68487 0x1faa2b2c4b7105d 0x32c34c46df8202) (w 0x19ac70c470d81a6 0x8c4b988be8e33 0x1d8e1e6840c8e8f 0x1d7a3b8ca810d2d)))) (q (q (q (w 0xd9c2ca47e38136 0x224a2cac9e513a2 0x55c19a48e185b2 0xcd6172802282af) (w 0x2eec6bc847f16b9 0x37c42cb83cd0c92 0x19fc19a8e730fe2 0x15b42b3854f0c5e)) (q (w 0x264c3f543358046 0x55a19ac56d066a 0x1fda0abc66f1ba6 0x8c172866f80c2) (w 0x1adc4c94935866a 0x11ca0f6c02303da 0x15cc23888b30422 0x1e644a588b70046))) (q (q (w 0x10ac2908ab9021a 0x1e8c4cc852308ce 0x18440f688bf1326 0x19bc49a88b51126) (w 0x13a469641ed866a 0x19245dd847f14da 0x39ac4ab88811bbe 0x19fc2b685670c5e)) (q (w 0x17742d589d08423 0x10ac5c4846709c6 0x2ae457685230a42 0x1e644a587a50d96) (w 0xcd630887a31332 0xa0433f87470422 0x44c05180230c5e 0x55c0f688950ada))))) (q (q (q (q (w 0x11ce080889e8423 0x7b408980a30422 0xe8a0f6c1ed109e 0xa2c083810f19e2) (w 0x32344be8b2b0626 0x153c44a852109aa 0x1e94351872b0ace 0x84630887a31332)) (q (w 0x153c3a3c4b71cf1 0x2b2426a8852909f 0x19ac3108597191a 0x1e8c4cc87a50e56) (w 0x7b4308884f10a7 0x39cc4298610926b 0x24d62a781ed126a 0x7b430888530e8d))) (q (q (w 0x266421d85dc90a7 0x184457287a304b6 0x214c2d9845706ae 0x151221dc1ed0cd6) (w 0x35ba21ac4350862 0x10ec337485389fe 0xd14595443b926a 0x24d62b6854f1cce)) (q (w 0x135425b82431131 0x24d4291852108ce 0x1c3c49b894b1332 0x18443d287990f46) (w 0x2002121c56d03da 0x15b412187e90722 0xd12121c43b03da 0x227c48a8e7907ee)))) (q (q (q (w 0x24d625b88648723 0x18443cc828b025a 0x25cc25b887e92e7 0x90c337843b0722) (w 0xe460f686110f32 0xd8c29183f9139d 0x24dc44f8915068a 0x1e8c4cc87991296)) (q (w 0x13fc22d8c4a868b 0x31c18983211042 0xa2c4e6812d054a 0x18443d286a30f32) (w 0x4b601185351b06 0x10ac1fc85550959 0x22a444c87590a46 0x301c0c9812d1142))) (q (q (w 0xe442cb8345096e 0x1e8c49b894b1332 0x7b444a86110f32 0x4b6121866f0876) (w 0xe461b18a5b0c21 0x4b443c8891110e 0x4b6121843b03da 0x7b401181e50421)) (q (w 0x38fc2f68dc68423 0x13a46a085451a5a 0x346456483cd09fe 0x84473589571102) (w 0x1944310866b176e 0x7b41cd80230c5e 0x159c09681130146 0x283c2a241ed8ada))))))) (q (q (q (q (q (q (w 0x124c2a889d08423 0x2e2421dc4e30487 0x22a43ac85210856 0x252c4cc81011142) (w 0x1e643d186cb126e 0x225431786110f4a 0x9a40f6856d025a 0x44c0518473025a)) (q (w 0x7944d440a3825a 0x7b61e68d14825b 0x116e16f81ab0fe2 0x8c22d87470fe9) (w 0x116e2b685670a9e 0x116a2a8c1011139 0x7b222dc0a30202 0x116c59588990356))) (q (q (w 0x28c011854f0ada 0x28c096802283db 0x4b408088e0825b 0x20d2096c0a30046) (w 0x116e3358647021a 0x35dc08682df0fc1 0x116e150802308b6 0x20021a2c3450c21)) (q (w 0xd1401182df0722 0x4b40f680a308b6 0xd1416f87e8868b 0x2b9a1a2c0a30046) (w 0x7b405183450202 0xe142ca803a88b7 0x10ac07f84c10f1a 0x252c4cc85210a46)))) (q (q (q (w 0x18443cc87a3126e 0x2272260c7590ae6 0x116c45484c11996 0xd1408088a1113e) (w 0x225401181ed025a 0x274c45a40a38146 0x28c1698022825b 0x22d42b688ae83db)) (q (w 0x399c6118334868b 0xa0433f81571cd6 0x4b473983f705b2 0x7b4011862f1cf2) (w 0x55e5ce8c8c825b 0x14842158b8909c5 0x26643d286cb1572 0x90c19ac6110f46))) (q (q (w 0x252c4cc8157117e 0x18443cc87a3126e 0x22dc45a887b0fd6 0xfdc16382cd1156) (w 0x18bc0f6812d019e 0x4b605180230a3a 0x55e602826d1a79 0x4b416982c700c1)) (q (w 0x182096c0230146 0xefa22dcccb05a6 0x284424b84c1801a 0x74c15f81f110b2) (w 0x2edc3048621152a 0x3442fb41f18cd6 0x34a473a88488aab 0x2e7432545958ca2))))) (q (q (q (q (w 0x1e8c4cc80a30b2a 0x165633586210c22 0x18242ca81f10aa9 0x14dc73c80a30046) (w 0x1e94351872b1cd6 0x4b43a38e730c22 0x90c1b3873483e3 0x10ac19a89e513a2)) (q (w 0x2c9462185210a46 0x26640f88e670eb2 0x1e643d189371296 0xfdc3178e6b0c22) (w 0x4b43a38e731cf2 0x7c60518023058e 0xcd6443856d1101 0x176410c85ab137d))) (q (q (w 0x96c11f8ce50e3a 0xe7c20986fb08ce 0x1d64291842b118e 0x1cac190880f0d72) (w 0x1e8c4cc87a50d46 0x252c59289371886 0x1fc22cac6110f32 0x191e3fb85f78ada)) (q (w 0x147430781ed0979 0x4c00883c083db 0x26ac5db84e913da 0x1cd62cb866b191a) (w 0x34430883211bf5 0xb0a3a3c8011122 0x1d662fd85ed03de 0x1f9c07d88271ab6)))) (q (q (q (w 0x64c3a38595101f 0x19340638dc88b2b 0x1ebc3a3c5f3141e 0x1e943d186a31332) (w 0x1654407851d0c22 0x34542a281930e6a 0xf3425b8d9f1a82 0x165c09680a303da)) (q (w 0x8c163802303e2 0x1f1c432412d8146 0x4b46b58061096e 0x28c16380230146) (w 0x8c096845b0046 0x234434a40238146 0x3fc0d086d50d16 0xaac11e828d051e))) (q (q (w 0x231c1cf82a70452 0x1a8c395832101a2 0x45a051c6110f4a 0xc8406880a31b6e) (w 0x18443d286a30d96 0x4b60118e528147 0x4b40f6c4af1085 0x7c60bb852e825b)) (q (w 0x26d222dc49714c9 0x12bc73c45958046 0x11fc00645958b2a 0x2e646c646d588ea) (w 0x1fca39ac67d09e2 0x15b439a88e3096e 0x1ebe2ca812d0046 0xa043248c7d1721)))))) (q (q (q (q (q (w 0x192645885971a36 0x1e9427f86a30e8d 0x220c05186111026 0x151468a81930356) (w 0x238c2cb8649079a 0x14e40f280230ada 0x203e1468e808f8f 0x16543d787350f8d)) (q (w 0x142c63247af825a 0x4b439a85948f8f 0x4b601187af11ea 0x156c2ae804707e5) (w 0x184163898e8b2b 0x8c6f18b510fe6 0x212625987af825a 0x3260648a850d2d))) (q (q (w 0x301242cc1df0585 0xabc0fc48d1841e 0x16dc23c851918d6 0x192c60281571a8a) (w 0x13c41a488d114b2 0x361473b41578cfa 0x29640ab85eb0be6 0x19f4278834911a2)) (q (w 0x4b4424806082af 0x2efc3d7812d02ae 0x62a0abc7af095e 0x15e44344349817a) (w 0x192e01188e30046 0x1926011864902ad 0x19042df89d91679 0x151c6b38aef0cce)))) (q (q (q (w 0x181c3108535143e 0x214a320c38d041e 0xa94190881302e6 0x43441886410326) (w 0x55c09685a70516 0x226a0b9c20f0046 0x1e94351817305a6 0x220c04586111bce)) (q (w 0x14d46c1802300c2 0x1924665812d02ae 0x8e09681570c96 0x398a045c4630259) (w 0x14d46c6859704a6 0x55c09683390cfa 0x322c011808b09e2 0x325c0ab802309e2))) (q (q (w 0x22ea011c157025a 0x2392045c6790cfe 0x2262096c8e717f2 0x2afc43641578ae2) (w 0x83e2bb890082e7 0x4b40b982538ae2 0x5ce5588872825b 0x1fd2231c569120d)) (q (w 0xd744e145a78ad2 0x102601184088c83 0x2e2a324cd350aad 0x18416587090202) (w 0x1c26080885e8c97 0x40444c417382e6 0x5cc32587f10f5f 0x12e403082cb0046))))) (q (q (q (q (w 0x1820b9c409025a 0xd8c42f44098972 0x17ac713464b90ee 0x187c1b586569093) (w 0x156c2d8821490a7 0x17cc31386290d26 0x19d42d98ad90976 0x1e745eb44bb8702)) (q (w 0x22245eb88b691a3 0x23862da8ade916f 0x2aaa4a6c94d17ad 0x70c0e249578cf2) (w 0x25ce2c78bd6838b 0xa2c35183b70549 0x156c02381e09357 0x17c418849b18aba))) (q (q (w 0x11c16143118bd6 0x167c1a1864e8be3 0x14162828d208687 0xb1403084af0259) (w 0x2fa24dfc2cd025b 0x26fe34089bf09e2 0x17cc166863f11b9 0x322c2788681058a)) (q (w 0xb3409689bf09e2 0x18fe2b488ec825b 0x1a062a3822d0835 0x116a096c4b30259) (w 0xcbc63f445b89d6 0x2c4c58a86ea91bb 0x273e3018ade937f 0x2746686804716a5)))) (q (q (q (w 0x10e24e9c32d1ac5 0x135c209467b8cf6 0x2966290842b13b3 0x1c541ba86171666) (w 0x1d4252dc44f0dce 0xc8401b4a6584be 0x2a1626f8a3094db 0x64c2f189730a99)) (q (w 0x25ce19182ab054e 0x1d32555c323197d 0x10bc5ca4ab98ad6 0x18843358ac895bf) (w 0x2bb607f869695cf 0x12a2577c0d30196 0x2c0e26a84df174e 0x272a42bc29310ad))) (q (q (w 0x32c3474b0f8bc6 0x276c49c8d528d1f 0x11ec2428afe9627 0x12162b888f088f7) (w 0x249458fc4b51725 0x2004165884c9653 0x285e2368a169657 0x824111822f0009)) (q (w 0x224425c8b2a800b 0xc8c5894b2b924a 0x28ec41084ff124e 0xc8c5164b4789aa) (w 0x2d462b88914969b 0x6dc1178b5d9812 0xa8401684a7037a 0x2dbe43b84b511e2))))))))) (q (q (q (q (q (q (q (q (w 0x8bc25a8b5d11e1 0x381409388a296bb 0x23fc24289150e3e 0x22fc51d88211002) (w 0x53c40088f100be 0x2d74251854107a6 0xa840db822b045a 0x28ec4108b6f0962)) (q (w 0x23c402f8193117e 0x121643b8801096a 0x15142cc8e2516a1 0x23c42548a0f092e) (w 0x201441e4b5d87ae 0x3455380fb0fba 0x2d1c27584fd0e46 0x23fc317832316ba))) (q (q (w 0x23c402f8a3b1042 0x13fc6544b479002 0x9c0148b47124e 0x2dbc25882a1090a) (w 0x64c45f8a3b1042 0x200425a88f100be 0x12d4478875510ee 0x38142eb448590ee)) (q (w 0x1a141178223000a 0x28b2002c4eb09fa 0x1441080d1065e 0x64c0b981b9124e) (w 0x12d4478805f0542 0x1624288771002 0xcbc493806116a1 0x45c36289db0556)))) (q (q (q (w 0x200402f82a101a2 0x1d56589876a8d0b 0x2d1e5a88e05181d 0x1a1441084eb09fa) (w 0x12c447f8193000a 0x1643b84b511e2 0x21dc2548497168d 0x228a5a3c4b511e2)) (q (w 0x8b40a88b5182d6 0x23fc5a38ca50456 0x16642a24b479002 0xf4c5bcca0f16bb) (w 0x133c0984b47968e 0xbc0a781510952 0x6f4105822b0016 0x20845a386650372))) (q (q (w 0x21dc15081930d0a 0x2dbc25a88f10962 0x164928005090a 0x12098c323133d) (w 0x2492002c9250972 0x13ac57f414f8972 0x12160808800837b 0x53c24282d51151)) (q (w 0x165958925000a 0x53e27e84eb0019 0x886110821d118d 0xaaa267c5350f4d) (w 0x18da342c0d1065e 0x31c50787a793d6 0x6e465284d50bc6 0x8ac58982a50556))))) (q (q (q (q (w 0x1a8c3cd89390626 0x249c44886110f4a 0x23fa0dcc1930046 0x54426a84f30a42) (w 0x32440db802d133f 0x1e8c4cc899e93d7 0x1a8c342882116a2 0x1e940c98023124e)) (q (w 0x264443b499f8c22 0x115423d85129657 0x58c0ad80b7099a 0x3ec41e8af50136) (w 0x37c3af8b2b0fba 0x88c4cf80c7005a 0x32440dc8b5113d6 0x26643428821059a))) (q (q (w 0x1e943d186cb0d46 0x249c0c988910c22 0x1416282b70046 0xc740e241b9909a) (w 0x11ee1458aaa838b 0x2242432c1ab10c9 0x2bb4377499f858e 0x27ae1d1839f047a)) (q (w 0xa3457ac2ab01a6 0x21dc4cf8323051e 0x1cac0c988df123e 0x249c30887a50d46) (w 0x164c2ba88bf0046 0x140dc8023124e 0x1324cfc1011152 0x163c002804d83ca)))) (q (q (q (w 0x27aa595c99f1216 0xa3415580d30442 0x6ac4488323051e 0x267c4858b2b10ee) (w 0x1cac0c988df123e 0x249c30887a50d46 0x140dc88bf0046 0x16646008afe933f)) (q (w 0x1341e68b2b985e 0x216c305853511e2 0xb1c43b8e5b0af2 0xca4448882101de) (w 0x91431b8bd709aa 0x1e6c49c85e3133e 0x22fc01189270c22 0x40445480050372))) (q (q (w 0x23c42a18b2a933f 0x15e4026860b0a6a 0x6f22a1c8771cb6 0x14d44788c2f0b32) (w 0x15e402685430c16 0xb1c43b885b1cb6 0x22a4194882101de 0x267c55588910202)) (q (w 0x22fc01189270326 0x22fc46380050372 0x216a0dec0050372 0x1362c78877009a) (w 0x2aac448886510ed 0x8c4938193133e 0x15e400281b9117e 0x2e22a1c00511e2)))))) (q (q (q (q (q (w 0x5a454d8b010fc6 0x1d7c03380fb107a 0x2a6c2a1848b1602 0x5a412d81011152) (w 0x6f443b82650fba 0xb1c45181b9117e 0x64c4cf8aab1122 0x6e445f8023124e)) (q (w 0x150e08088a9000a 0x984103804d1241 0x1e6c49c891f10ee 0x1cac194839f047a) (w 0x249c07d86110f4a 0x150c41082c70046 0x267c5558891037a 0x6e445f81011152))) (q (q (w 0x1401189270326 0x6e649589c2809b 0x13440082d31151 0x22440d58934837b) (w 0x134400819308f6 0x6f40028023124e 0x1e8c4cc8ba2837b 0x12bc47f86110a87)) (q (w 0x21dc4118023124e 0x21da3f1c005037a 0x208e03b80791046 0x216e43b85790901) (w 0x26642598bdf11fd 0x1f447886110f46 0x208e41187dd10b6 0x1462432c4b311fd)))) (q (q (q (w 0x18341f881dd0b86 0x127c2a08a890bfe 0x24423e8e0c8a83 0x842306c59915fe) (w 0x18b410a860d0a82 0x48c09381250ebe 0xab4454810d107a 0x3244116839b0592)) (q (w 0xabc0a580e50cca 0xd42108c0e51922 0x544182822b055e 0x3941cd82110292) (w 0x84625988ff173a 0x2d0c19384d70b15 0x2cec29085230856 0x23fc41e87dd154e))) (q (q (w 0x247c0be816702f6 0x30044a2417d91be 0x8b60a9852109aa 0x85412d80b30fb9) (w 0xc4c11588c7154e 0x1cac0a48151060a 0x20f45ce86110f4a 0x18443d18999045a)) (q (w 0x2194014802f0016 0x1cac4cc817d0422 0x21dc30887a50f46 0x20840728823037a) (w 0x2004493860f0fc6 0x2e0028023009a 0xa6026885b1001 0x5f60a48aa302a1))))) (q (q (q (q (w 0x22fc02682e51001 0x1600280290016 0x1e6c351893912e5 0x92c685400b8f4a) (w 0xa604d89ff06aa 0x13610d82190555 0x14d45988a3d139d 0xb406083bc837b)) (q (w 0x8463398b1a8183 0x140a116c5a11b4d 0x5ca156c415083e 0x1024443441f896a) (w 0x150608087e68813 0x162e0f2860f130a 0x223c20489c912b5 0xb542c588788813))) (q (q (w 0x121c5dc44098812 0x29ac70b458b8112 0x24079460d88e2 0x19962b7885c8c5b) (w 0x1f8e3008acb0e3d 0x3732411c333075d 0x223425c87e70202 0x21965d1880890b7)) (q (w 0xccc1a085b71489 0x256e2438d2c9147 0x26165d88ac10959 0x2e0a4cfc47f17dd) (w 0x30224e7c27115ba 0x29165448a3d8b32 0x12a2551cb190c21 0x31cc0db84d5005a)))) (q (q (q (w 0x1524447858f0b36 0x153c29c8b571812 0x13c3484ac18a6a 0x6b45004acb80aa) (w 0x34344e883f295ff 0x2cae3048b6a9633 0x21e2598c6751869 0x3ec08088270726)) (q (w 0x2d1e2cd8c089687 0x19625a8c4b51119 0x8c446465986d2 0x273a5abc62f0812) (w 0x27c69649cf8cfe 0x2d861428b6096df 0x2eda48cc9190cad 0xfb43b14b838cd6))) (q (q (w 0x37c254476380d6 0x33625c4c3cd0932 0x2e3e30b81ff05f6 0x16b449484950e89) (w 0x270c1938372892b 0x195c5d8824705f6 0x1c6e37d871b0c2e 0x18b2531c4eb14c5)) (q (w 0x13ac6d4400f801e 0x2e463ac85448c5b 0x9bc13d833314b9 0x297633a8b2c84df) (w 0x2cb654485990885 0x198465982550f6d 0x11a429147b78c42 0x2e6633587b69727))))))) (q (q (q (q (q (q (w 0x31624e3c9c71691 0xbac3ff4ba786c6 0x34c3474bb790ea 0xc0411283fe8d1f) (w 0x34c00d89cc87ff 0x10c0ad4bbb9502 0x10e14c81250586 0x2ef62b4856712c9)) (q (w 0x2e7e1f98459173d 0x2161ea80850885 0xd6e1b2835b0d29 0xd9630583ef19fd) (w 0x10f42638c2f1a71 0x38454a85450952 0x1d7430583cd0932 0xf5629a836507a2))) (q (q (w 0xb0a21ec49b1405 0x182c0ed833104aa 0x1264187869a8663 0xad224dc5350c16) (w 0xac4649469b81c2 0x126c1498331042a 0x8cc15a4a038a6a 0x8525f2c1b10a8e)) (q (w 0x126c5018be50662 0x42198c2930a6a 0x17fc24b8a8916ba 0x15641f982c30616) (w 0x1a4c60182150526 0xc2e2da860b0a6a 0x1d3c3a5857911b1 0xeea24dc1df036a)))) (q (q (q (w 0x126a2acc5491496 0x77c2ac8cab0596 0x14d4198830b0ac2 0x6d42ac430b8c16) (w 0x15742ad81df077a 0x126e30583310a6a 0xb2c46c896b1761 0x142a2859707aa)) (q (w 0xd941e883cd18a2 0x126c2d5830b0b66 0xc2185c3310a6a 0x3ec3ff403181d6) (w 0xcc612e820681d7 0x15121b2c60b10b1 0x324422143d59512 0xb0c14982f68937))) (q (q (w 0xf345c88c528ab3 0x13942778d4290b3 0x280e1328a7492d7 0x20525a3c3cd168d) (w 0x34408b4b918aea 0x105420c851297cb 0x101c07f869097f3 0x6060c0884a982f)) (q (w 0x148429184d7162d 0x91c5d8484b8856 0x13bc3cb4b179266 0x19d45c344e589ca) (w 0x6f62a781bc970f 0x3aea071c17b01c5 0x19ac5a54c2582ee 0x141631385049697))))) (q (q (q (q (w 0x2dea531c49714c5 0x19ac4f64b7b8cfe 0x12ee30484ba93db 0x1b82212c0ed0849) (w 0x5a456746e18b02 0xc6e33f831a959f 0x134a0bfc17f04dd 0x1cec327426f9886)) (q (w 0x193e1948a8489a7 0x29ba100c20114c9 0x80409a473b81de 0x80658389be826b) (w 0x23ba38dcb250e35 0x159c484443f887e 0x122410849bf9226 0x22642b6889e94cb))) (q (q (w 0x5f4115815094df 0x126c6cd4a859922 0x27bc297449b8b32 0x22da4f7c51d0d0e) (w 0xf2c51e48b78afe 0x19cc3138b228797 0x2c8e2b78912947b 0x32ba575c38b15d5)) (q (w 0x2f42616c8011422 0x18245754c33864e 0xa44680841295d7 0x3fc07b81010ff6) (w 0x15fc2c2820517ae 0x21d2102c7fb0826 0x1572148c9090aea 0x181c2f98a3f0496)))) (q (q (q (w 0x23bc2bc887498a7 0x2264185888098bf 0x217c185885c98c3 0x2462630cc610af2) (w 0x2872632cd050f1e 0x1a8c1968ce3043e 0x319e3cd89390f4a 0x31ae57189b30405)) (q (w 0x168604785a10885 0x2ec24a8c32f12a1 0x319c3084c778892 0x31f669f821498f3) (w 0x231a3f7c3230fdd 0xa6463e4c7f8646 0x8c43a4c7d8bf6 0x143c0b38e429903))) (q (q (w 0x32162bb89089907 0x321e489857111dd 0x278a647c56b1211 0x324e36186cb0eea) (w 0xb062d982c10715 0x1f8a1f9c3f31755 0x19823f1c6710b66 0x78a330c6270a1e)) (q (w 0x2c6a5d5cbf71c8a 0x125c60d4b1b8cea 0x85469c82990c56 0x14d43058693185e) (w 0x1ffa5fbc3cb168e 0x229c25b8c978202 0x21d42b7891317ee 0x3332148c29118be)))))) (q (q (q (q (q (w 0x251c62b4c5f89d6 0xb7c1484c57999a 0xa1a171c2e31246 0x17c3674287849a) (w 0xfee1fd81169937 0x984193859314bd 0x75446182c28b27 0x74c64a48c38c12)) (q (w 0x221400b878b18fa 0x221c07f85670d32 0xd7c43c8a9b1186 0x270c1d0823906ae) (w 0x3dc43e8889026a 0x1e0c5e78e6894bf 0xc646a289210b1e 0x1d446198a5f05f2))) (q (q (w 0x1cac26f880910ba 0x18443cd89390f4a 0x222426d887d09ae 0x135c43e88890826) (w 0x119c5ab888f09b6 0x39ac2cc88588ea3 0x148c3a884451a5a 0x18443d189991186)) (q (w 0x116c4b483930fce 0x137c404887910ba 0x25744408b57111e 0x8d422085a88ea3) (w 0x11062578334846b 0x2e9a2d4c27f13bd 0x298242cc7c10e56 0x252c15e88b90842)))) (q (q (q (w 0x1da43958939126e 0x230e30b87750ed6 0xc9c13089711171 0xaf44d98b1692bb) (w 0x1ca44cc89e292e3 0x216462d49df8e42 0x297e2cd85d690b3 0x2c625d3c363073d)) (q (w 0x7347234bd597aa 0xfec4b88b35003a 0x600086e30202 0x2b2c00082d510b9) (w 0x104c37d87451576 0x266407b852308d2 0x136c39586cb0dca 0x2ebc3e087bf09ae))) (q (q (w 0x21e438f85ab1762 0x18c444886170202 0x2204204887d1112 0x21ec25888830fce) (w 0x7362a7860f10b6 0x1f9c13482d51d21 0x12e444081cd0a6a 0x21e416a89c8839b)) (q (w 0x12e43f388810202 0x183c5a881cd110e 0x9a61108ce2839b 0x10ac52d84d70e36) (w 0x2c5c59989330a42 0x24e44a58999166a 0x1e6c3cc87a30e56 0x185c07d86110f4a))))) (q (q (q (q (w 0x216e30b89188813 0x27260e686111119 0x2ccc37d878d10b5 0x1e643d1894b1332) (w 0x153c43e88891392 0x223c26d84d70c2e 0x22345e5811300c2 0x2ec242dc891039a)) (q (w 0x252c0ea89430b56 0x18444789c90f32 0x12bc2c64a5b8226 0x16ac32a835706ca) (w 0x16360ea860b0aba 0x73444684af112d 0x195429a858c8cab 0x27243cc894b0c2e))) (q (q (w 0x296c0898061111e 0x19560438a908b1b 0x220c2c6857910b9 0x220c75a81cd111a) (w 0x31822c6c89110b6 0x216e0e6888d168e 0x73444684b718c1 0x1f9c0f282b71bda)) (q (w 0x275c0e6888d0b1a 0x163615b858d0fce 0x163414d8b431a1d 0xadc4eb87e703aa) (w 0xfbc65049c983ca 0x355252dc1d50b1a 0x296c3c581a500ea 0x6960ea820b1392)))) (q (q (q (w 0xe2c0ea8e7f1a1d 0x225a0d2c58d034a 0x6940e6888d16a6 0x37ac0d2c58d03aa) (w 0x327a105c1cd111a 0x216c3c5c215147e 0x34342e083db198a 0x221429a858d056e)) (q (w 0x18443cc89370416 0x6960d281cd111a 0x6940e684411119 0x69425b83348417) (w 0x21f415b84090fce 0x2234011888f1112 0x82c4414335839a 0x15b44464335866a))) (q (q (w 0x221c3f38969039a 0x15bc3a84409834a 0x1e8c4cc82b70a42 0x73444688870c22) (w 0x220c20480fb104e 0x15b419a8891034a 0x69444381cd111a 0x10b431a420b8416)) (q (w 0x2b4219ac4db0a3e 0x1992204c2850916 0x21ec0d28887059a 0x6960e6888d0416) (w 0x21e2105c35f0d29 0x2cfa216c1a5021a 0x209c12786270a1e 0x30c421681e11a5a)))))))) (q (q (q (q (q (q (w 0x15d40d288911a4e 0x6dc00483cb0a6a 0x15bc4438b4718a2 0x37b442e85791102) (w 0x2612216c1cd111a 0x10b456085ef0922 0x221c44083cd0a6a 0x37b449c89371296)) (q (w 0x1e6c3cc856f0af2 0x21745ab888f0c22 0x21e2216c1cd111a 0x25a4220c1a50a82) (w 0x163623e895a8a83 0x2562332c4d712f1 0x223c634844103ca 0x22340d288790046))) (q (q (w 0x2dba34ac42d039a 0x1dc05d80b90112 0x1f2c3a8c1670506 0x10b4441846708e2) (w 0x224422d896917b6 0x137c40484410d2a 0x2234011888f1106 0x43441347e7839a)) (q (w 0x1f9e0d288790fce 0x10b422d858d0ea1 0x1f2c43286951122 0x1e8c413899919a2) (w 0x69443c8611021a 0x7344468023111e 0x15043f384411106 0x243a0d2c4410966)))) (q (q (q (w 0x19f44f341cd8b56 0x148c10d857c885b 0x8fc4f2836d0856 0x252c4cc82030cb2) (w 0x1e943cc87a30e56 0x692101c36915ca 0x14246b9421b85b6 0x29745668bd8847f)) (q (w 0x16cc56c8d0d13a2 0x16cc29a89b085b7 0xcfc0d244418c0e 0x15060708b40867f) (w 0x21c22bec5351805 0x4240c5458d8b66 0x4c451a801d0206 0x35a081c3610516))) (q (q (w 0x68436d86bb020e 0x5fc0594109803a 0xc0c062417f8666 0x215410a874d092e) (w 0x56c04f809d0136 0x12a425a83d88317 0x116c28888548607 0x141c285885486c3)) (q (w 0x21c0b4818a8cb3 0x4fc0a180830112 0x8c63489088317 0x2e4031837c8d2b) (w 0x12641df885508aa 0x1a544838303092e 0x242c04e815d013a 0xc04459889d0732))))) (q (q (q (q (w 0xde46ad8d4707fe 0x50c09f81450316 0x20c044808702d2 0x2c605884648287) (w 0x2c20a2c14102b9 0x114c05c40b18082 0x95412680b10092 0x49c0088163049e)) (q (w 0x514097814b0e9a 0x50c041808902d2 0x9340144049813a 0x13ac3ad40b182d2) (w 0x1fd41e28550828b 0x2be03180af007e 0x27405780b10171 0x115422f865906c2))) (q (q (w 0x5a40a1814510aa 0x1fd2057c0490112 0x1a5448381010972 0x1d3454d80b1913a) (w 0x1241b0890b015e 0x582024c0830112 0x2c2057cd470a22 0x2bc485815b1ab6)) (q (w 0x21c0248215024a 0x50c0a28855013e 0x56a024c08902d2 0x56a057c169024a) (w 0x96401f874d0246 0x2bc10a827b0172 0x27c041845f08aa 0x5a40a1814510aa)))) (q (q (q (w 0x12445983790112 0x22cc1bc8163010e 0x51442a809f0092 0x50c044808702d2) (w 0x4f40b4815a8093 0x12406f874d0136 0x356c2a840af8106 0x12407287f5015e)) (q (w 0x2fec1994049810e 0x253a057c169027e 0x116c42a40b186ae 0x2424058890b09fa) (w 0x524189833b09aa 0x27c04e80df028e 0x276091804902d2 0x2dc219845510a9))) (q (q (w 0x51c0a483ff098a 0x5a404e815d01be 0xcca04ec1230092 0x13f442a40b18706) (w 0x56c04f815f098a 0x52209ec1690246 0x1240b4813d01be 0x2bea024c09d0246)) (q (w 0x108401d409d948a 0x4f616e81a48077 0x175c2ef82551af5 0xb443d7413f874e) (w 0xeac4514143896a 0x5762e68e20828f 0x2f920b0c5b30379 0x25920c5c95114ce)))))) (q (q (q (q (q (w 0x25fa0a1c1430c1e 0x15ac47241bd896a 0x9ee52b86e0849b 0x16bc0e4823b0491) (w 0x19ea0e4c36f0482 0x33ac4e1423b803a 0x1e9438787a10392 0x2c3a0e4c7991296)) (q (w 0x9064a8832f09be 0x104a124c01b0d4d 0x1bc412043019c5a 0x11840ad42418c22) (w 0x10bc5ee430382be 0x347467181990d16 0xcbc34280ff17c2 0x69219dc1a501a2))) (q (q (w 0x9f41164361858a 0x2544147833a845b 0x9f63428197034a 0x39e2147c3110085) (w 0x1a1c421828117de 0x2c6472643118906 0x1a1c297851b059a 0x13bc2418419082a)) (q (w 0x61407d87f08677 0xc4641783110676 0xcee34382850bb9 0x17745d283ab051d) (w 0xcec4228be51022 0x1b2c4a58bb10b56 0x23c430887a50f32 0x12cc0d2850d0fe2)))) (q (q (q (w 0x5e443382c50a5e 0x1a1c18882cd06fe 0x120c20a812d11de 0x1fc2188c4af09de) (w 0x6140bc833b951e 0xb6616c81a4830b 0xd5c1c08cf511e1 0x9f613e881086fb)) (q (w 0x1a1c2828c3d1bf1 0x2f9472188108707 0x219c297848d108a 0xb140d282cd0a0e) (w 0x1f1a1ccc7f10d0e 0x13cc1cc8df908f2 0xb34433827d0d0e 0x1a8c49c80fb105e))) (q (q (w 0x18443d2879b0d96 0x1fc41be838311e2 0x69409688ef1182 0x12bc1888185058a) (w 0x272a0c2c51d1316 0x2ccc4e1427d8c2e 0xdf610f82aa8623 0x2b0a1c1c32d19c6)) (q (w 0x5ac1388ba50666 0xe6625d884284e3 0x1ffa1d3cb8f06e5 0x135466643c585c6) (w 0x146e21584e28a0b 0xdca2a8c4db0c09 0xdd22e6c6e70e2a 0x33f4565823d0e2e))))) (q (q (w 0x2ec408b8c370746 0x1b2439187b501f6 0x1c0c4ed86a31296 0xc8c07b82ab0dfa) (w 0x6dc0d282e71126 0x64c158802d0b56 0x31bc38f858f045e 0x129c44c889b1812)) (w 0x14d406384b50962 0x46608c87e9112a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2507465042780606432925876209964666656033194364486992068613),(1,262463237744594295481530728452),(2,17047003262),(3,19949194611137382822494212),(5,113949707990238809494560788),(6,119860593524869),(7,810733705035423879),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(17,2072697),(20,5152286693895557650829802061496455),(21,139103322087600),(24,59244043621148172366184581),(27,4685909879624235917343),(29,63477573697288734623960484346356924488),(33,4989982851225372839189438837006480),(36,8412431456273836417124),(38,1387137825576951828),(48,139103724535960),(66,8707854109071897665669),(69,141304223694912),(73,66799497952345728448790661),(76,9961593115210722435078),(78,8523427206229074116672),(80,74357461319985226751139983),(81,36573695684920389966995481),(87,58337681410421618593898637),(88,869299744127836317),(89,53199193144132843315757192),(96,896314743211597958),(97,42208100642526010571310295726876237979),(100,1002816059322052934992117514246),(103,123158725329017),(108,9408708775685859303581),(113,8117414155484079988869),(117,138548666662943),(122,262463237744594295481530785796),(126,208924121587772),(129,309504657079770822412660342808),(132,247604632210589398945356775445),(140,75264155698197100164522038),(150,139103321989303),(151,8117414157133750182035),(152,4611978786491584626724),(154,17614096561584327188257083269163991089),(158,16711688244),(159,77380624464301681020510399),(161,16711688264),(162,8080520668986331078804),(163,77380550654806287996919965),(167,121509860581509),(170,130855843766437),(171,900819987944882217),(172,67405731857672160349945996),(174,8818575115804728500392),(176,1148554809681158270),(185,139103523373224),(190,5111711971772587458231506138464396),(191,4462608014786180301107984052879496),(192,9408852909568585605265),(194,1013416031312355400),(197,4611924736697375596552),(198,75564874335441879613825181),(199,548888),(200,188024743403599),(205,1365185175439622160390),(208,10773348923201055662084),(210,1474612),(220,56826647010265992593040693969094557740),(222,16710893640),(226,170158797070203461017491916287379673071620),(228,4203863353638295425099728155474822014477680684),(229,10847144907794660253702),(230,1076465322825851001),(243,11363649245956488470569),(246,126458938065017),(248,77379554490089513994674321),(250,140754468380829),(254,1441187617906696221),(256,119697677108564913964982318),(257,933445177480538992479193014303),(258,562209611018714179594845290240789352488964),(259,311992928758686608703401328670),(261,117571946960034927953240108),(262,1148557008301383839),(263,1035953265466482729),(264,1148544913673683120),(265,1720444885033148487),(266,12483674284),(269,12953264180),(272,66527768879149),(276,11807303351597028188180),(278,1153034218039156909),(282,138554371768461),(283,1139547059999326328),(285,1365194184838101508102),(287,9445881507354093674656),(288,4612231007312170688537),(289,1720563082667548763),(290,1711436585126035507),(292,178283314409024569946511843334),(294,1026930673116053545),(296,115457101795687043277791276),(297,126459138613289),(308,114852638899400972060557357),(311,218276009598980),(312,8117436684477735870612),(313,628941246813422564798559821960),(314,990907380232790149),(317,2576140869556192473976843096408108),(318,572025880273715260),(323,7084410009151618744464),(327,4178646852393585980255437426237584),(328,138549740404857),(334,9224480046622017282195),(335,4685765762786892619796),(337,11363464595622852853780),(342,1135030266232430748),(350,1441221704109383721),(352,9445881510651353358519),(364,12953395252),(365,77380661335271282157559998),(369,138550613057660),(372,3689794720588144123975),(381,210015244230715),(384,1010265461440143033958463455249),(385,932349587209052314),(387,74357461319989074437668999),(389,127008962437301),(390,1639370194458083372),(391,1108009767241474203),(392,4259921471595942850919671708045275787168170028),(397,1139536614571647144),(405,218257487749124),(408,20937491029981659904123799625613516830),(409,106115557081245),(410,14021110831815758454861),(412,139100905971886),(413,109961767223368),(415,139101174472756),(417,1153060607593291949),(418,1035937878343884864),(419,103915996954781),(420,126113985115242500),(423,110512193208344),(425,1135012671898681500),(426,5152286693895594611872494586568840),(429,14352044306644888551455),(432,12953509940),(434,1040435979809603719),(438,210015244214303),(440,1720444885032951839),(443,1891581668658733082),(444,106115691282591),(445,140200686117036),(446,11363685274753373151252),(449,114859316629765052390809620),(450,14094960859603549184078),(453,140200551833772),(456,1040401341031653431),(459,1148556458747240655),(460,9408740303632499802233),(467,34897589228366993616404255275727587674245491441694),(472,80273342496835),(473,84627611602420354080899078),(475,2150079035656319750811386629996548),(476,9408839381174900383916),(477,108311694327940),(478,109411205955716),(479,116008275722372),(480,124804368744580),(482,138550612819992),(483,1459221259950268420),(485,127008962617545),(488,1031448572972146821),(490,1062975421309206734),(492,1026932878649892996),(499,32040334654432609967423492),(500,12027736546106405347334),(505,609136323133346012888542019718),(506,126457663250566),(509,15090697696476712345620),(510,1117016410699898921),(511,12819341489),(514,105563719991321),(515,1261030437598470149),(516,7416460400330923974791),(521,15053020595190753755202),(523,112709740839044),(525,8707894651362471149736),(526,113809252466820),(527,139104932888744),(528,14094852773214035787855),(529,120406322233476),(530,8449347462419258081413),(531,218259904036963),(533,23623114829),(534,1139541562978214096),(538,125909249695949),(539,1153060606586691772),(540,1992383481145001558020),(541,520008283728186838159442624001553405067292),(542,9076816018189959184531),(543,1135033563357347961),(544,9408879935012090527912),(549,12987079852120919916623),(550,1022653937483642268201379291206),(551,1842030525603495980),(552,15680227902597896912910),(555,140204712976574),(557,140202430685341),(561,1117018059967357001),(569,126456051843097),(571,8043721778971679006760),(573,4612230989720119058468),(576,139648245416008),(578,139648178307127),(586,465527381693886843984203339903841622605828),(589,567043036587551853609265561768),(605,140203236270263),(608,8043730788922128744582),(609,1040432130377638009),(613,125357815267352),(615,1040457421293019302),(616,9261251928781256556691),(617,633901773380099974109601497269),(625,307041169708493860410606764060),(626,1117016417478754424),(630,1139540462795194525),(635,9445746397714998100125),(636,11437553313092724973609),(640,1033125766064871907334),(642,1031439776878854237),(650,144294679032498808326202026118998497763334),(651,139653010940062),(652,130857387475110),(653,7139715221655244070559828821950492),(660,62870046294216368882516103),(665,1148524020469325969),(667,15436906723),(672,1135006621899997308),(673,207266331238429),(677,1130533264211607716),(680,2576175538225075449395465035399212),(682,6491133718588424492176406040780825),(683,76472675441731484377055377),(684,614092615507860424894467850392),(687,140203236368577),(689,126459139006505),(690,86871686840350),(702,127008962420909),(705,127008962322565),(707,1720444884026400827),(708,1072075721353374567144484126761),(709,7563953288127307817105),(710,9408879932815751700639),(713,4612140932571649646633),(714,9076870067985174872264),(720,8117504253867792375965),(722,990907380501389460),(723,1026904284836995096),(724,12483698833),(728,9445804942310728138925),(736,1148544913941913775),(737,72241841050086835198623903),(738,9408965512752537133215),(739,1144045712428351662),(742,262462633466165444101101944862),(745,119696643127111071534956573),(756,1878068121400131634),(760,9076694405056833142919),(763,900803496478826520),(774,3579082721599223398417),(790,8080394567646874599564),(792,140204444541154),(799,1117002666804568165),(800,21103644591356310488466182758950354988),(802,819747499279179830),(803,1035937875659530264),(804,626467483461876802519519363217),(805,9371765736939972976680),(807,563003284097843229),(810,7674624745370176069774),(816,9445881518898898518175),(817,1153061708313116862),(818,20771439044079435365527062735395242030),(822,1148541614802854033),(823,1139509671972618264),(832,8707894651362471116941),(834,11363757328497979400217),(837,1751936540138848260),(838,122113314269300151913250857),(839,14499438108649850052614),(840,1787965337157812228),(841,127008761110703),(843,1823994134176776196),(844,1842008532686258180),(845,846776247694688403),(846,10367385457136368853017),(847,4685936905620382212137),(848,3449175),(849,3547445),(850,1148557009912193183),(852,1387141674538803220),(856,3481873),(857,13023761630398553096200),(859,1026926276277510208),(860,193520556793885),(862,1148554809681100897),(863,1008906932113580128),(864,3252503),(867,3449113),(868,3514649),(869,3547417),(870,3318043),(871,436899743067701256),(872,10367484533577781297172),(873,51177306242105847302383458256748167174),(874,119860794826885),(875,3219749),(876,3252517),(878,1117002666804568105),(879,105563317338167),(880,4095636594410358423596),(881,3350823),(882,3547433),(883,1769972931565568044),(884,14352044320389790793794),(885,1783483730447679532),(886,14499618272979467206722),(887,1819512527466643500),(889,1261037035473543173),(892,1139532766213562525),(893,14942340130748496445506),(895,9076838516395476901951),(896,3121461),(898,51177427936563469212387987540404125700),(899,3383607),(900,100066832744473),(901,3137847),(902,15089733919008555704326),(903,3547447),(904,66498041368781208153178260),(905,3187007),(908,9408979010358151995549),(909,63473212974261610223621411668859731998),(910,3350847),(911,1121527164602957921),(917,3547457),(918,3252551),(921,125357748330537),(922,139103590686889),(925,564567156213756615689453699229),(926,3449161),(927,3514697),(928,1148557009912316094),(929,15237560094622271291418),(930,14610298737421724516418),(931,762647537465770515498914979876),(932,80273342496875),(933,756685010740740136),(934,1026900988382969956),(935,900800198816596040),(937,864771401797632064),(938,13023964316573926596644),(940,1022421581300048037),(942,1134987379439861884),(943,1143994578694602878),(945,8449545648294411444359),(947,819735405523927094),(952,1002816059063739968965534875654),(953,1035908187637710950),(955,684627416702812184),(956,1008886589873487968),(957,3416421),(961,269902968788186869195566759980),(965,77077544414123640489361580),(968,657604719426961424),(969,1860053722890649650),(970,51177427936563469212387987541813526534),(971,1117012568181407864),(974,3121529),(975,2398355975300804935697),(979,114856402490096806886588476),(980,12215107609),(982,15385147558008749203476),(983,109963377180697),(987,9445881522749001416924),(988,1153052361860325581),(994,725163654659670032),(1000,1153061709319733421),(1009,1148554809680838753),(1014,9150490359409638965264),(1015,563016478237376565),(1021,224854557270020),(1025,136904230830152),(1026,623989487800123290906336002184),(1031,6247229765882245932743214602797062),(1037,22951977030),(1041,77378373754329416970010781),(1046,711649014467035166),(1055,1117018059967356969),(1056,981897982156251301),(1057,126457260343417),(1059,1121488676393361432),(1060,1139548709937668268),(1061,7139717697535322551235190590914604),(1062,139650191573017),(1063,125354594213991),(1064,136902083084340),(1065,210015244214327),(1067,9408965501757622247605),(1068,4686035980413466648593),(1087,1026930678418055222),(1093,1148544913673478303),(1098,1491011),(1110,1135032463845720185),(1115,14020390286112150470763),(1116,14020088513049668362285),(1121,480499806122361870223252325782033386709033),(1123,66524816048176),(1125,136351656640537),(1127,1585320400316342301),(1128,13909408048607880814645),(1129,6936696433977169444957),(1130,1153060608666992797),(1132,1116972980930379896),(1134,11363757329598631878681),(1136,1108012517295775942),(1141,1026944422313402422),(1148,1711436585125765173),(1154,1139536614437535948),(1164,14094960859604891517006),(1166,436899745752383536),(1168,1711436585125773371),(1172,188023401234505),(1173,188023401234511),(1174,626473226892776309469433274421),(1175,436893145997934600),(1176,18858385500),(1177,210015244755006),(1178,1144039659946360953),(1179,3383639),(1180,3416445),(1181,563017030140919868),(1182,563017030879158364),(1183,563017030409396301),(1184,421971238626495623837783361260723659489286),(1185,130857387319462),(1186,544759509646406076895413289100),(1187,8117513258868225253510),(1188,1860113651979305087),(1189,3383679),(1190,14130768977492395434037),(1192,11363757328498918924313),(1193,11363568183911840456729),(1194,84120693112872),(1195,1139547610426417249),(1198,4612235513111626752041),(1199,136902083149888),(1200,105561169920064),(1201,10268639304),(1202,8053653528),(1203,2892061),(1205,1013431426019033128),(1206,9150485859658302169097),(1207,9150310206077084893214),(1208,572025876515250217),(1209,940927525594490895379565289492),(1210,10604445751),(1211,1026943868463743049),(1212,274854729019115366590001463342),(1213,92369245175848),(1214,140204712886460),(1216,3137889),(1217,25703489616),(1219,9445881510652762488991),(1220,123155570753608),(1221,10268442696),(1222,1400652473018236964),(1223,123157516910617),(1224,1261030437329993745),(1225,105563384512576),(1226,864775245390069800),(1227,35187996295192),(1228,3514721),(1229,2892097),(1230,21542740048),(1231,1153047412447191216),(1232,1400648624526098452),(1233,65974992961560),(1234,1148557009912447198),(1235,2892085),(1236,99510097608728),(1237,71946615355846894865994104837058478084),(1238,14026743905),(1239,100065826373686),(1241,3137857),(1242,1035953273654157408),(1243,571992890830938150),(1244,7010478906672380321934),(1245,8191070527389791625358),(1246,1387138925356941332),(1247,1135033565236396153),(1248,92369244979240),(1249,262470492037476332793191841836),(1250,1148557008570138820),(1251,9408965499556988379308),(1253,563017031751532604),(1254,544965795038658580),(1255,139103590424753),(1256,140203236565127),(1257,11363757328498919055401),(1258,6198831172421740118044),(1259,84116263829544),(1260,1010196854899879905402200621122),(1261,3416373),(1262,572025876515258399),(1263,176480139878479),(1264,3449209),(1265,1860180168674123855),(1266,210015244476478),(1268,9335052421375286984858),(1269,53171269930242354437326676645090836484),(1270,1148557007093473463),(1271,68010268698597898301194268),(1272,1391681012522254396),(1273,14020097521897922011165),(1274,136892821962776),(1275,11437553318590417354790),(1276,226503757905980),(1277,4612235510912603635741),(1278,4219238902654275056262650025615400),(1279,76775054583194764663054478),(1280,125909249630372),(1281,11806479192864413949969),(1282,1108009767845454002),(1283,9335065933273747415185),(1284,4686022467965317169190),(1285,900803495136141336),(1286,1441221704109391903),(1287,124809335308436),(1288,1153061706232570032),(1289,193522435891291),(1290,1711498158918287420),(1291,1585335794821341257),(1292,22951804979),(1293,4612235510914415722556),(1294,1387141674270367780),(1295,1139536614974398628),(1296,1396149973036736550),(1297,572024229395660862),(1298,628940642424331266672850886798),(1299,9224480046622017282231),(1300,11437553318590417379366),(1301,1711437685778513980),(1302,2213847999418284015624),(1303,194068164886588),(1304,436899745752399932),(1305,53332488634438),(1306,2398355985748044693524),(1307,563017030140600349),(1308,140753461969069),(1309,2398315440155648008200),(1310,140203236532443),(1311,140204578291884),(1312,4612235516959917588540),(1313,8191210140077953073297),(1314,1040457422635385037),(1315,136901412061238),(1316,1153052360383717552),(1317,125909249327237),(1318,9408839379524223492253),(1319,9445872513899338416309),(1320,129757741859037),(1321,15089914069593136472110),(1322,130855843790957),(1323,314470321470415540720478142508),(1324,123323420671528301392150594),(1326,1148544913472233662),(1327,1153052361859924141),(1328,63473212927219888730776961222961381420),(1329,1126021967331451037),(1330,1148544913673625776),(1332,756683907134595081),(1333,154487894016080),(1334,4685909879623765975069),(1335,1035937877672796214),(1336,77078245480485829578571935),(1337,9408947493956786569375),(1338,1441220604597764125),(1339,9224227824150620070042),(1340,9445881522749001547966),(1341,9335160511064878538899),(1342,100066161770521),(1343,9408965508355497320607),(1344,1261037034399662085),(1345,138550679928857),(1346,5111711971772587440219856609452180),(1347,1026907581358350366),(1348,125908712800453),(1349,62870636653085369849487502),(1350,66497856833787026402869381),(1353,945892580172179107348673470508),(1354,1126035161940942995),(1355,68725987041350),(1356,801728155383660691),(1357,100615985537171),(1358,9408947493956987871391),(1359,8523260544995784310824),(1360,2582836933434120806408),(1361,66522131365896),(1362,9408654724793481027741),(1363,1441187618913329169),(1364,14905446628855839596585),(1365,4612230989719984816164),(1366,138555176222816),(1367,140753461944496),(1368,136900472274968),(1369,1121523316177813670),(1370,66497856833787026402869393),(1371,900799093062967305),(1372,8412372896833289904169),(1373,32039854985043497655148548),(1374,2576128490155799620174094440783916),(1375,1026913080930017320),(1378,1035937873578754089),(1379,126457259958313),(1380,1153060609606852796),(1381,14647043593583743614985),(1383,8191178622027521302673),(1385,4685968426419525902353),(1386,1153052360450637933),(1387,77077544328550300773507217),(1388,140203236270257),(1389,125909249663177),(1390,139101174472878),(1391,269902968640626434001976442908),(1392,1720444885033402430),(1393,1720444885033033759),(1395,140204712960188),(1396,9297978754048064987190),(1397,1153061707239055532),(1398,1823994134646636548),(1399,1823994136525742101),(1400,7121262956098378498064),(1401,572025878663102526),(1402,3568538477254556042967019261818200543430123538),(1403,8117450179332826775684),(1404,725166955476254736),(1406,9408708775685859311775),(1407,1031448572972048517),(1408,62871559003799854209179781),(1409,63475837468670134038831197),(1410,125354594213929),(1411,208915598762076),(1412,1711436584052031547),(1413,5030552625516973389041000359534712),(1414,115464222261428487545389103),(1416,614076294861681134167680811156),(1417,15385147558008749203492),(1418,1711436584052072507),(1419,210015244754991),(1420,1148544913942102216),(1421,1148544912532709552),(1422,8302016732800855900200),(1423,1144051203006308393),(1424,28791513185),(1425,1135033558257049641),(1426,25636626539),(1427,210015244263483),(1428,1143983582638546985),(1429,1148539963723669676),(1430,69219120722229034256801932),(1431,1153061706232357023),(1432,1148555359436914881),(1433,14094897809210108289103),(1434,1441221708136063035),(1435,108312969494662),(1436,125907303022726),(1437,1441220604597854239),(1438,1008926177124515936),(1439,1148555359436914878),(1442,262474118076930293647676858374),(1443,127008962584749),(1444,9408965508355497320620),(1445,140204712624301),(1446,37781330178397317089099784),(1447,7637744768021773295756),(1449,140203236565158),(1450,262470492037476332790507159556),(1452,572024227247931452),(1453,9408947493957323702462),(1454,125909249663172),(1455,4686022469615054446621),(1456,9445602264933595324561),(1457,1117002666804551721),(1458,51177428023221085793878941840464576518),(1459,194072326029374),(1460,9335115471767049961629),(1461,1148553159809441964),(1462,1008916275814727721),(1464,1117019159478968361),(1465,136352864862305),(1466,9445602264933595340945),(1467,86871619592216),(1468,1031445274705821844),(1469,139102986444974),(1470,210019539738707),(1471,1117012568382709880),(1472,1148524020670595096),(1473,17114833101),(1474,1008912430745255961),(1475,140201625657503),(1476,1031445274437066899),(1477,1026920775497990185),(1478,572025878663102524),(1480,1026906485067948060),(1481,193520556695625),(1482,262472305979671133941301526556),(1483,77380661402830224773333190),(1484,1148557009710989532),(1485,11363649245956354228265),(1486,23624130657),(1487,77078245480464937515466886),(1488,1585335794821341201),(1489,193522435891229),(1490,12953534641),(1491,1441221704109490231),(1492,1711505855499567196),(1493,591804859687790478531419766951),(1494,28790497372),(1495,572024230268117084),(1496,210015244755054),(1497,66498484090639526938181777),(1498,9445881521099733713071),(1499,1135044003616849944),(1500,7674633752569565028492),(1501,10330721647072387473413),(1502,6913040408),(1503,125357748715641),(1504,1026920227554115624),(1505,1026930676404789272),(1506,12101960372664677203976),(1507,135804451586196),(1508,11437445232199360462895),(1509,8120967260),(1510,126459139391609),(1511,1148547662855405744),(1512,1441187618913361937),(1513,1026930679089143872),(1514,1148554809681158344),(1515,14020088513050138124341),(1519,193520556646417),(1521,126458804101254),(1522,1261037034668236808),(1523,1139548160517742812),(1524,1153060609606852828),(1525,9445872513349582553256),(1526,125907236061293),(1528,572025878662783005),(1529,4686035998006122553373),(1530,563003285909954620),(1531,9298199470571108360316),(1532,139653010940109),(1534,188021991923785),(1535,62870636653085369849487496),(1536,120960977502356),(1538,1153060607593193646),(1539,129757876101284),(1540,129757876101316),(1541,9187519006128649724039),(1542,122106193731488467680346156),(1543,1121527164602982497),(1544,1153061706232332447),(1545,1035925232349929606),(1546,572025880273862718),(1547,119996218070693340279676946),(1548,990907379897245829),(1549,9224480049372071608498),(1550,1153061707238989983),(1551,27716632646),(1552,8120844358),(1553,991299),(1554,1013423728363823249),(1555,2031683),(1556,3448953),(1557,1860056472005189694),(1558,633891194098460600404196442136),(1559,1108012517094449353),(1560,1148544913740783817),(1561,1441220604597739537),(1562,1153061709118496990),(1563,1441220604597878837),(1564,3539065),(1565,9445881514501254799550),(1566,1153061707440578750),(1567,8449626707038980866180),(1568,92369177731112),(1569,2801731),(1570,2150098843603716500110998375702549),(1571,1031445275040972933),(1572,1153061706232479903),(1573,1139548160517439645),(1574,25300836444),(1575,3407993),(1576,127008962584740),(1577,9408970011955728621740),(1578,11363487112520337170452),(1579,4645216556329540111601434193338502),(1580,1441187619047546897),(1581,1720444885033033783),(1582,139103590695076),(1583,8449595189539579863188),(1585,1387141674270367764),(1586,1010274529158593933766925320258),(1587,13909417057452846129197),(1588,572025880273494071),(1589,572025876515356703),(1590,1153061708178972880),(1591,127008962543780),(1592,1153061706366836926),(1593,1711437685778645084),(1594,7563957791726800871560),(1595,1720444885033164879),(1596,4686036011199792324653),(1597,1153035317550645423),(1599,563016478237302832),(1600,92367299223592),(1601,9408825870374541697177),(1602,1135032458745028649),(1603,1135033563357347881),(1604,8449559153044570308740),(1605,1139536614907412668),(1606,140204712960220),(1607,1135032458745274409),(1608,98967322140813),(1609,154489907322959),(1610,1148518522240155807),(1611,138548666662967),(1612,9408654726441876037777),(1613,3579082721600297181204),(1616,140203236311206),(1617,74357719596934551949320338),(1619,8707903660211597377704),(1623,981897982155882520),(1624,12147966099),(1625,9445872513898734149806),(1626,14020088513049064284205),(1628,15385147558008279416877),(1632,563017030140698653),(1634,22952960070),(1636,139103724937380),(1638,1031445275041407124),(1639,1139536614974202029),(1641,28790497360),(1642,11437445230550093045801),(1645,609138741169542754876534358150),(1646,74357461319985228361810054),(1648,11363464594523139940357),(1649,1711437685778645052),(1650,14905541226988472623148),(1652,1387177408666705956),(1653,1720444884832018511),(1654,32947139744644019507281964),(1655,2150098845719447346883892655210500),(1657,207266465685566),(1661,11363649248705133256724),(1662,1711436585125814331),(1665,11363487112520941248532),(1669,7305658338148032249991),(1670,140203236565190),(1673,1148518522240204966),(1674,139103590449316),(1675,14610298723676822274079),(1679,1153061709118496958),(1680,9445881521098123124919),(1681,1153060608197492932),(1684,1148557005885464733),(1687,14905446628856175190060),(1688,140203236540614),(1693,1035947774888738918),(1694,1153048512159940783),(1695,125909249401001),(1696,125907236135081),(1697,981897982156013608),(1698,12483698857),(1699,140200551743647),(1701,14020088505352482988085),(1702,1387176309222187044),(1703,14905446628856040955950),(1704,6198808639032118452264),(1709,105015642783903),(1710,77380661420849021262028934),(1714,1008899231706431540),(1716,11363649248705133297709),(1718,106115691372716),(1720,11363685274753373192237),(1723,1148557008704020639),(1727,77380661434362018496241847),(1728,1824030971037630470),(1730,1108012517094187174),(1731,9150598493085333971064),(1732,9335065932173363380383),(1733,9408956492908697215096),(1734,1139548160047980764),(1735,628940642424331268322118328462),(1738,14093884496541143916583),(1739,9150657026134043983974),(1740,9408956501705730130040),(1741,125907840344228),(1744,135805055565988),(1745,2150098845719631791801134055735300),(1746,1040432131183337631),(1749,62871780364728738858016904),(1750,1153060607593136285),(1753,1842008533156110345),(1754,1040432130780610719),(1757,9408843892471176093750),(1759,125909249589285),(1761,591805162288193768964094099480),(1762,113263121064079),(1763,9445881522749001294014),(1764,1387212592636002324),(1765,51177427936563469212387985891740778502),(1767,1950091627557322772),(1768,127007486189734),(1771,851279296895164548),(1772,1117018059967111209),(1773,837764099362381959),(1776,1026943868463743017),(1780,1026904286044692504),(1783,1144039658134380585),(1785,9150454360302924267574),(1786,136350046027801),(1795,7674777890300112208007),(1798,7674633752569565028488),(1799,27717591122),(1800,41210530509533317509903960959219826808),(1801,74959046177398833338679416),(1803,1261048029516038161),(1805,1153051260939264175),(1806,633902378470284639525328380024),(1807,77379960349987631531458728),(1808,8707894651362471190696),(1814,193520556695569),(1815,512560070679870683213390626860),(1816,9408843892472384053320),(1817,77077249176143169047486504),(1818,2576128490155799620174094575067180),(1820,3579028678404768735252),(1822,2150158270771006118239079124811820),(1824,1139540463332327612),(1825,8191340761509778415773),(1828,77379554490089513927573649),(1829,5192910944804508034723052925460600),(1831,1026907584579575838),(1832,1035951067718484009),(1833,1035951070872805472),(1834,1035920283473485848),(1835,1026913084218744856),(1839,1026920778719215657),(1846,122113314269300151913250860),(1849,1035953268822319128),(1852,126459139653753),(1853,124809201172684),(1858,123158792175712),(1863,9150233644879728287753),(1865,136900472733736),(1868,1139532215585407016),(1869,8523301086194899755143),(1870,1026926273056210985),(1873,136354542321736),(1875,136352931709024),(1883,8117414157133615865989),(1884,8191286718314249969809),(1886,67405252188283597323616392),(1887,62568921720526575439585416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255c1bac4b11135 0x185c4a68bb08c0b 0x224c2c786311152 0xa9232cc1a5114e) (w 0x1ef435186a11432 0x22a233dcbb10f82 0xf6c33d869582c2 0x151c0c981ef1566)) (q (w 0xb840d283230cb2 0x181445382e71126 0x14d41ba871f0b56 0x1a9e25c82ec8cb3) (w 0x2a120b0c65102c1 0x2f7c57846bb82d2 0x129c11581511132 0x151c20d8681096a))) (q (q (w 0x18dc26a858f0a8a 0x387a115c80b0c72 0x147c31a84670b1e 0x24e43df89990c2e) (w 0x22a42d58bb10f76 0x21c18482148837 0x2bc45b081510296 0x50c2db8bdf0f9a)) (q (w 0x8ac189841b09aa 0x1efc4cc86170cb2 0x1eec49c89f31016 0x14d438f85ab1762) (w 0xdd40b088a9034a 0x181445386130232 0x22a208cc6590d4e 0x1c7c2d58631175e)))) (q (q (q (w 0x1a52115c53506ea 0x1814453822b0c2e 0x1bec00084128457 0x148c08b8469000e) (w 0xfcc01982dd1126 0x1b944cc80f70b6a 0x1f043df872b0d96 0x17c0b088a91762)) (q (w 0x12e425a87e91132 0x8ac26f84d709b6 0x228444a86030a9e 0x1c7c2d58605114e) (w 0x196442f853506ea 0x113a000c1190542 0x31946818587057a 0x11b44ed894b0e52))) (q (q (w 0x1b1436186c91926 0x1e02f81171c72 0x46615e8d4f0d19 0x252c4cc842b18c9) (w 0x464390872913be 0x34c06586970d32 0x246c46d80ff000e 0x1c5fb88ee800f)) (q (w 0xb5443a82d70ffe 0x16ac18581a50a9e 0x14d431889270e3e 0x127c2688a94800f) (w 0x2cdc2188841094e 0x16d430185470bbe 0x1c7c18582d502ba 0x10f4009415d8a6a))))) (q (q (q (q (w 0x166c2cc82151672 0x16d4349860302ba 0x120aec5350e3e 0x5862a381930cf6) (w 0x306c30a8a410b1e 0xb0c1ed8357093e 0x180c0ae81df1816 0x1c7c19186310b56)) (q (w 0x184c18581a50a6a 0x34502821482bb 0x302461f8b5d0b36 0x16d4349860302ba) (w 0xc2c29a871f05aa 0x166c1ed816082bb 0xa6415f82151566 0x1a4c31885ab02ba))) (q (q (w 0x69429a871f0646 0x1b4a003c0070616 0x1ffa0aec2a70196 0x1d5429041618972) (w 0xafe2e0878a8457 0x1e0008957000d 0x852184caf90809 0x5440a58087061e)) (q (w 0xdd675b8c3f094e 0xdd41898a15194d 0x2f7c27587cf0612 0x28dc49c8999101a) (w 0x180c5d887bb0f7e 0x16d404e84970b56 0x22f430b81a50e3e 0x14d431888bf12ae)))) (q (q (q (w 0x1a4c45784b90fd6 0x1c29a82d50616 0x1e25a800105a2 0x2faa04ec5e317ad) (w 0x14d433c859714a2 0x28ec35d88128613 0x387c2da8193091e 0x14d471085d70a8e)) (q (w 0x238c02f88b1034a 0x3141dd437590d2 0x36d414c830f03be 0xdd2187c693042a) (w 0xf5c187859b0c26 0xf4c25384a3093e 0x31ac41884b50c06 0x1fcc29a863111fe))) (q (q (w 0xc2455688b10646 0xc2c0d282d10972 0x20140a7430f8962 0x2a9c3ea816902fa) (w 0x28ec3da88130e56 0x3244016802717ae 0x30fc2c7859b0326 0x20c41878c0918de)) (q (w 0xc8c30b8c6b00be 0x22c43f988ff11c6 0x12e425884b510d2 0x18c4168830b034a) (w 0xc261848aad0a6a 0x2187c70117ad 0x416a80070612 0x1e25c87e88003)))))) (q (q (q (q (q (w 0x305a184c0ff16c9 0xc3c153437581ee 0xc3e19185e70bc2 0x212a04ec09d054d) (w 0x2cec1d1826104ba 0x106e4ce8a0c880b 0x447985771005 0x10c416a88688863)) (q (w 0xb2c0d244319136 0x10c62588430887b 0x2e2a225c8c30895 0xb9c42f448f8002) (w 0x269c42544d1891e 0xa7c1b3835d16ca 0x277c61b45878646 0x1a6434b841319ca))) (q (q (w 0x24fc2c380d30196 0x2e3426b80ff0c2e 0x2ccc4bc45878646 0x1ecc4a589991762) (w 0x161c0fd88b90f56 0xc8c5c6893f09ae 0x148c2338c6c83f7 0x2904394858f1332)) (q (w 0x19c43f18357186e 0x22542a781fb1152 0x1c000889d1142 0xb840d283230862) (w 0x1344449848f10be 0x26645c98aba8b0f 0x4c439484db033e 0x1f8c1ab8c371462)))) (q (q (q (w 0x178c30b86191152 0x227445088950b0e 0xc8c21880070002 0x123c42f82e1034a) (w 0x123e52384d11126 0x5cc25c82e100c1 0x229c268c4b50002 0x161e16a848f891e)) (q (w 0x32122e0c06111dd 0x13442c388750002 0x123c16b82cb0b82 0xe4c3f144d1896a) (w 0x1f92302c48f0862 0x1fd42c386598aee 0x259424782d70002 0x1eec54942d78c1e))) (q (q (w 0xf9434b46818ed6 0x22dc37789c301a6 0x276c49c8ce90556 0x25c449f84d70d02) (w 0xc8c07b893b12ba 0xed40d281990c2e 0x179c207844a876b 0x276c6748b9b0dc2)) (q (w 0x257449f85810d02 0x25c40cc83b50cf6 0x185c191893b09ae 0x12d447243b5834a) (w 0x153c3078961076a 0xb4426882d70002 0xf96218848f0596 0x25e408c89b31761))))) (q (q (q (q (w 0x462207c9710df6 0x324c71c80bd0ee2 0x135c207846913be 0x3fc464890309b6) (w 0x69419183b51276 0xf9474e805f0c2e 0x134416b80010a9e 0x10c424782cb05a2)) (q (w 0x12d40fd8866876b 0x21bc431886b10c2 0x185c2c380010a9e 0x69416884d105ae) (w 0xed4218848f0596 0x21dc58f890a83f7 0x7ee0fd85870002 0xb044178a871049))) (q (q (w 0x40fd87e30c0a 0x3ec24785870862 0x91c370400185ae 0x30dc4d9893283f7) (w 0x630980008583 0x121216bc2970d35 0x318a1dac0010972 0xb840d243e58646)) (q (w 0x32bc6a28aae881f 0xe362878511071a 0xe343f0864f0205 0xbac1ab81a50646) (w 0x1af43f182e11346 0x79430786710b66 0x7419541038002 0xadc44a8131146a)))) (q (q (q (w 0x286a098c3230516 0x8ea1c6c4d70c32 0x1a8c15282a7021e 0x316c01b8bf30f82) (w 0x40c1da83630863 0x69419180010516 0x79430789a305c2 0x40c0308bb68207)) (q (w 0x40e17582e103ca 0xbac08184b10fe5 0x43c00e86968207 0xa941538d691a5e) (w 0x1c3c3518a21020e 0xb8614582b7112a 0xbae25884b90fe5 0x1622225c5bf1875))) (q (q (w 0x1f0462d448f8516 0x712247c323091e 0x71615b8895065a 0x1c42268c2dd00c1) (w 0x27cc3ef80c30666 0x4343dd87e11272 0x128c253849f1762 0x30fc2db81a5076a)) (q (w 0x13443ff82dd17aa 0x303c2d58cdb0012 0x415b86030a6a 0xfdc25c87eb0206) (w 0x40c32c40c385d6 0x259425c80c30fea 0xfac56b40c38c1e 0x127e081884685bb))))))) (q (q (q (q (q (q (w 0x4343e181690fc1 0x27ec3ef44d190b2 0x13461b1861709a2 0x1f840a28a45195d) (w 0x1f9407784d1021a 0x27ec3ef83470b6a 0x18c41da83630c2e 0x30c08180010a6a)) (q (w 0x6941758c0f0b6e 0x18c41da8363091e 0x1f9424f87f50a6a 0x12e406181030002) (w 0x123e65881a4876b 0x1ffa074c0e90349 0xbb429a83b5149e 0xe6c0818001056e))) (q (q (w 0x18946e1449f8186 0xbac607849f0c46 0x415b82ed199e 0x1ffc061839b0206) (w 0x10da24fc535076a 0x168c50f8c09055e 0x415b82ed093e 0x1ffc061839b0206)) (q (w 0x1ffc33c8535076a 0x30e25c83b50fea 0x40c0618a0b0fc9 0x21d2061c4b50972) (w 0x252081c8611aa2 0x25605c80b5044e 0x600081010185 0x130205ac0ef0349)))) (q (q (q (w 0x2d9c29040c38022 0x242c183f281df 0x1c0463142278a6a 0x35c431b42ed8c6e) (w 0xd8c51a43b5865a 0xd6410543f38516 0x10de23c8d428417 0x2ac408082d110bd)) (q (w 0x13065c68876893f 0x1d12268c4b91881 0x43c34886d30b22 0x18f430c80cd01aa) (w 0xcbc65c89cb18c6 0x24e43d286a30516 0x6444e545878f36 0x1e6449b832f0b0e))) (q (q (w 0x127c30888728323 0x127c4398c810a86 0x16262b388728b0f 0xd3a2c8cb030349) (w 0x44c11d45a38202 0xbcc1458c63054a 0xadc189833d034a 0x14cc5ef87c88477)) (q (w 0x26643d286a30476 0x43c08688250f46 0x127c43988070c22 0x21dc2c385a310ce) (w 0x21cc1cc885e8477 0x8c439433d893e 0x126c5e64533893e 0x350c23f855f0792))))) (q (q (q (q (w 0x201c1628b8708b6 0xcf4299887509be 0x127c439885f09aa 0x126e07d8824858b) (w 0xb1619e834f058a 0x148219ec5111c65 0x18443d18999058a 0x14ce2d284bc858b)) (q (w 0x3ae22c3cba501b1 0x8ec16245a38a22 0x8ee43b849f10e6 0x2d4c220824f05b5) (w 0x19dc4218bbf0732 0x8ec434849f10e6 0x8ec43484af10ee 0xb1607d834e8477))) (q (q (w 0x1c6a16dc9a90349 0x21a21a7c933157a 0x18442578399989a 0x2cca2d2c49f10e6) (w 0x26643cc894b0c2e 0x127c43986110f46 0x180e25788690476 0x51431683410121)) (q (w 0xe9a1a0c41902d6 0x2c5c48c85670202 0x24e430b839b1266 0x18443cc894b0f36) (w 0x1f9411d849f10e6 0x1c543c3877f096e 0x136c30186ed0dd2 0x21bc43185a509ae)))) (q (q (q (w 0x320416284af10d2 0x2952162c49f10e6 0x9a467243a78b56 0x1696258887284d3) (w 0x1baa301cb4f1a85 0xb2c42f46059792 0x2ac4165c1a50202 0x12a41e98abe8c27)) (q (w 0xf4c4b946318922 0x1b140cf89db10d6 0x2b2c0698a81145a 0x218c20987450ff6) (w 0x67e191842910de 0x21840cf86311255 0x219c07b84fd093e 0x18c6000886d096a))) (q (q (w 0x1d143fd8acb1501 0x1b2c4cc8b930826 0x3dc31887b50f66 0x2a5c214886f10c6) (w 0x21b425a886707be 0x3dc0cf46318002 0x24dc49c87691726 0xf7c54b86310eae)) (q (w 0x443684b510ce 0x2e8a0cfc49f10c2 0x19663d686318ed6 0x27f233bc4df01a2) (w 0x219c02887c908ee 0x11de4318acb0d22 0x1f2404481690a51 0x209429184670152)))))) (q (q (q (q (q (w 0x812294c04b01f6 0x135c2f3801b1256 0x24e43d682a70556 0x1c84391893713b6) (w 0xa3437542058646 0x1dd435182a7009a 0x96c11e852908ee 0x21b41028c370746)) (q (w 0x19dc40384190002 0x10a424f88610646 0x3dc019886310de 0x6e2019c0fb104a) (w 0xe8c2f3828d047a 0xa9c11484d7186e 0x276c3d689370e52 0xc8c36286c30d92))) (q (q (w 0x1340198116809b 0x31c07680df0e96 0x218c33b8807033e 0x10a4000886d10de) (w 0xce24f88610646 0x2ac20cfc4df0cb1 0xce43a86130066 0x1b1402684db0f59)) (q (w 0x31243308d428373 0xa5e14b81a488ef 0x45a32ccbf51465 0xf1c200404d809a) (w 0x2e4c3b685690e7a 0x1cbc1e3c41308d2 0x134069868b0d32 0x196426d80f701fe)))) (q (q (q (w 0x19de19183df152e 0x143c49b849510ed 0x350c3b4876f08a2 0x11142348b93012e) (w 0xe8c3578745047a 0x81402d8acb186e 0x3dc33b8055022a 0x3fc26d80fb104a)) (q (w 0x1f941ef8a970cb2 0x218c25a84b910ce 0xc8c000886d10de 0xa9a04bc49f10c2) (w 0xe8c11e82291c7a 0x135c49d4205873e 0x25c30944518c32 0x2ac204bc03310ea))) (q (q (w 0x217a24ac82501f6 0x198c1ab83930262 0x11143a286710b72 0x21bc431845b1a86) (w 0x135c24a849f10c2 0x198e26f880709b6 0xed2340cc2b13f1 0x24e4494868b8bce)) (q (w 0x1c84391893713b6 0x98c56787c88d1b 0x339410b868d0746 0x21bc43184450df6) (w 0x137c40384db09ae 0x127c43086810c2e 0x29a2346c00110da 0x12e43f286771486))))) (q (q (q (q (w 0x192c3468d43024e 0x198c43b868106ae 0x127c430886f10c6 0x219c26f8807092a) (w 0xcc309800110da 0x25e25a8875012e 0x218404b83230c25 0x130204bc875093e)) (q (w 0x218422d86130646 0x192e24a8d43093e 0xe4c331c6711891 0x2e3443b84d110be) (w 0x192c24f88610646 0x21d424a80970066 0xb2e25c87e50596 0x186c09887070c09))) (q (q (w 0x217c10b87210bc6 0xe4c6a3839f13f6 0x1804338847706ae 0x2184000886d10de) (w 0x125430984c1093e 0x25c1658103100e 0xce24f88750066 0x2a2c042809b0e95)) (q (w 0xccc1a882250466 0x5442ab8123024a 0x56a042c0890292 0x16a4092814d07fe) (w 0x37c3a5809b016e 0x2245dc808501da 0x25e1c98660810b 0xdfc05bc5071c85)))) (q (q (q (w 0x40e0c180fb104a 0x1a1c4f784f7086d 0xd0a098c1830266 0x34411442258cfe) (w 0x2f5c10c8d4c8467 0x88618f82210746 0x692165c2b103f1 0x68c0d241af835e)) (q (w 0xad615a81a48347 0x692079c2a101e5 0x3840d240dd81ba 0x3c607881a481c3) (w 0x692158c2b10349 0x6a40d242df85be 0xb1e16381a48353 0x692164c2c90349))) (q (q (w 0xa540d242938526 0xcde19b81a4852b 0x6920d5c1ab0349 0x6d40d241b18362) (w 0xbde15082f6836b 0xbc2179c2a105e5 0xa8417742f18542 0x6de15081b685df)) (q (w 0xd4a0dfc2a1037d 0xa841a843438542 0xabe15781a486a3 0x692159c2b30349) (w 0xd1c0d2434b8696 0xce619c81a4868f 0x6921a9cb110349 0xa8464444379782)))))))) (q (q (q (q (q (q (q (w 0x130664c81a4892b 0x692268c9470349 0x30640d241f583ea 0xee61dc81a48c0b) (w 0x692309caa50349 0xf440d2464b9aee 0x19be150866e87a3 0x692269c4d30349)) (q (w 0x30140d246778e76 0x1a361508c3e8d03 0x5f2030c2a100c1 0x215c0d2417d8542) (w 0x1a561508dd68d27 0x69234dc2a11921 0xa84542430b8616 0x1abe15088b68d4f))) (q (q (w 0x3a018c0310349 0xb8c0d2400f8542 0xf161e281a485c7 0x69216bc2d70349) (w 0x15040d2427584ea 0x170615085c08a83 0x2122bec57d0349 0xb2c0d240858542)) (q (w 0xa8624380ba834b 0xc4c1d58ad519c5 0xeae02d8be48597 0x1aee2ae8aaf1cf5) (w 0x16144cc81910a3d 0x137c30889cb0f46 0x64619782b7112a 0x184a35ec3130569)))) (q (q (q (w 0xad236dc347156a 0x1e5a14ac295066e 0x38d219bc4c50866 0x4dc4c8879f1926) (w 0x4de26e84d9064a 0xdd639286c706e9 0xdd41cf81fd19c9 0x137426c86fb0e8a)) (q (w 0x1ba607b86908867 0x101c1ae86eb01fe 0x324c1cf81fd057a 0x2982219c43313be) (w 0x252c3ba86b90856 0x7f436186cb1926 0x115c48846f1857a 0xc4c1cf83570ad6))) (q (q (w 0x1354646897d120e 0x24945d189230a42 0x305c36586f10eea 0x3dc46b891706ea) (w 0x1bc62f08cc086eb 0x2764ed89390139 0x13da380c7ad0f35 0x10ac3a2471182da)) (q (w 0x1c5e06987158d22 0x2f5c186c42f0619 0x153238dc3230c72 0xffc2eb471f8356) (w 0x7f432043ff94f2 0x2a62320c39f057a 0x80c308472f852e 0x23e40cc830c8407))))) (q (q (q (q (w 0x1e9435181ff19d2 0x1772186c79b1272 0x137c4e5473b8cea 0x1d562f186368ea3) (w 0x1d6e19784df0f59 0x1ec23b6c9050a05 0x313a3b7cc731852 0xa040db47718eb6)) (q (w 0x366c4cf822d005a 0x11d43b1422d8cea 0x12640618495077e 0x191444f4763879a) (w 0x1ff453589908c8b 0x1dfe47d87d910e6 0x14123c5c0b518bd 0x14161558b13018e))) (q (q (w 0x1e7e27f84e90ed9 0x1e8624c84970185 0x34466684eb1025 0x1ec625b87f3018e) (w 0x2c3e3cb851161 0x12dc3f983cd0f62 0x8c47e8611167a 0x11fc23a87a1135a)) (q (w 0xb1c4c747cb895e 0x26b425b87f30f96 0xd8444d47cb895e 0x1cac50188b10202) (w 0x204a3e7c6110f4a 0x2cf43e7878b8f16 0x8c47e848b0faa 0x1e844d687f310d2)))) (q (q (q (w 0x12dc257847f08ea 0x1f3c3d88aa28f9f 0x12dc3f9886900b2 0x26b424587d5167a) (w 0x12bc23f84750f42 0x13ac06f8ccc8f9f 0x1f2e3e587ce8fc7 0x7e444d81931399)) (q (w 0x1ac2068047059a 0x1f8c66680ed0ef2 0x22c414087cb09d6 0x23f430887b10016) (w 0x1ec625783cd0046 0x178c0c98bed0c6d 0x204c19789510d0a 0x1e6c35189390f62))) (q (q (w 0x1fcc1e686110f4a 0x12bc01188fd096e 0x69412d8a748f63 0x103416c80471162) (w 0x1814070877900d6 0x11e25783cd199a 0x135425286bd0c79 0x1e6c3958939008e)) (q (w 0x23f43e586110f4a 0x1c7c2c784af0046 0x6ac50085fb079a 0x12bc3d8878b0f62) (w 0x1a242e28830808f 0x351410a8c7b01f2 0x2d46b2829505b2 0x8c25b87f3096a)))))) (q (q (q (q (q (w 0xf346d08d41095e 0x3e60d58a010be6 0x10740d2c06b1c0d 0xab4666860501c2) (w 0x6ac6cd8b3d01f2 0x12bc01187cb079a 0x185c17640f9808e 0x2842156c8fd11fe)) (q (w 0xb3444d82ad0cea 0xcbc05188b10502 0x12dc3f985391026 0x794257802311fa) (w 0x37c20e42ad818e 0x1f2c0d282ad01da 0xa0439d41a5879a 0x1e6c49c8d4b1162))) (q (q (w 0x1dbc47f85b90c22 0x163c0d28ccd09aa 0xf346cd854d167a 0x11c01188fd0f96) (w 0x267a023c4af01f2 0x14120d2c2810cea 0x18443d2879b0d46 0x64c3e382ad8646)) (q (w 0x12dc3f980f9008e 0x11e257802311fa 0x2b6c57f87630355 0x11c2fc84971402) (w 0x30c6178e52808f 0x17e424c849715b6 0x3e625780470bde 0x9c20683eb1ca1)))) (q (q (q (w 0x1f2c1e6859b036e 0xbb6257804710d2 0xf341768c091ca5 0x3942176c4af008e) (w 0x12bc02388690796 0x12bc0238e5287d7 0x1dbc59888fe894b 0x333426a84c5098e)) (q (w 0x2d1c2c781b7005a 0xfac59e84a51812 0x64c15688b105da 0x11c01188fd079a) (w 0x29c207cc0f9095e 0x3942156c6610b92 0x11c43480f918a2 0xfc16140f9895e))) (q (q (w 0xc2c729403f881a 0x263c07c84af008e 0x11e25b84af0fe6 0x3e62cd81b10a99) (w 0x333406382a90169 0xec0c982b90922 0x24cc72a856f18a2 0x1a8c49b894b0fbe)) (q (w 0x135426f84db09ae 0x18443b787a50f32 0x4043ff87f90fca 0x165c2c7804707ee) (w 0x23e40e4403b896e 0xadc44a828b18f2 0x1dbc26b84db0c2e 0x726308879b1272))))) (q (q (q (q (w 0x7dc3bb83ef0819 0x1fdc0978c510b06 0x5ac67181c90626 0x1fac49c87df05b2) (w 0x135426f87f90fc2 0x18443b781010f36 0x1f2c25b83cd021a 0x11c634803b0b1e)) (q (w 0xee25b8597192e 0xd3a0e4c023192d 0x1fdc2498ceb066a 0xdc458387930202) (w 0x13540e4861718f2 0x252c4cc8ccd054a 0x1e8c06386a31272 0x27343d2879b0f32))) (q (q (w 0x12dc38f828b0c22 0x302402382b7112a 0x64c2a285310bf2 0x7261e6803b0a9a) (w 0x72415cc1011ca9 0x12dc1e6803b1812 0x72625b82b88077 0x185426283b90bfd)) (q (w 0x18d43f58caf1556 0x135458d8101048a 0x315c125824f1272 0x181c5a9879b0f42) (w 0x30c44e88d0d0882 0x64c002858f0c22 0xf2c6048b470522 0xf340e4853518a2)))) (q (q (q (w 0x12dc15b803b0f96 0x117c3cf41c98046 0x27143358c8d0baa 0x12bc1e685971706) (w 0xa462f68b5a8497 0x14444ba42b98a22 0xbb62dc84b70522 0x35046a384b712e9)) (q (w 0xbb617683cd0392 0x25d21a7cd4712e9 0x7246a0834f055a 0xf342a685ed0be6) (w 0x12dc6cd82ed1cf6 0x1e8c5908a0e855b 0x6ac4e68611018e 0xf3402382ad0326))) (q (q (w 0xec25b84850392 0xab624b87628077 0x31c4cc8b9d1999 0x11c30889cd0f46) (w 0x28040d582ad0326 0xec56d81c915fe 0x271c1a18a768077 0x13ac26284c91656)) (q (w 0x24f20e4c38b0c4e 0xbb630b8baf074e 0xd0e26a8bcb008d 0x202a1a7c67505ed) (w 0x1e8c4cc80b51746 0xee601188a70c22 0x1e840d58c2f0c89 0x33345008adb0bde))))))) (q (q (q (q (q (q (w 0xd0c1e683b9141e 0x33121dcc0470076 0xab4013840d07b6 0x283c6668a0115b6) (w 0x24dc1a187cb079a 0xf2e1dc86110f32 0x27fc0b1822d1b75 0x35042068379008a)) (q (w 0x264455182c50096 0x224c0b584090f9a 0x3b406f800b0ece 0x20a436583cb018e) (w 0x184407d880b0f4a 0x8c45383b90482 0x12bc25b83cd0fd2 0xee01d80470f96))) (q (q (w 0x8b65f185b90521 0x1534111834f0bbd 0x12dc1e68d410b36 0x18421a7c7cb096a) (w 0x17c401f43b98016 0x964022840c807f 0x16ec13681cf00d6 0xa645008215036e)) (q (w 0x1f2c1e6803f0bf6 0xec1a7838b0c12 0x103406082c2808b 0xf340db81f703de) (w 0xd3c1c586090f96 0xfd2060c0450076 0x19d45da41cf845a 0x10340f982f703c6)))) (q (q (q (w 0x17cc2fd82c3039e 0xf3402280c11402 0x18243e584b5096e 0x11601d834f0716) (w 0x9450081cf0819 0xf340228009005a 0xec1a7838b0f96 0x11429a82be808b)) (q (w 0x116250803b069e 0x1f7a060caa30eed 0xaa20e7c7ff17e2 0x1e6435189371432) (w 0x8b61ed86110f4a 0x10340258aa3039d 0x1f2c25b80df045a 0x142cb8193018e))) (q (q (w 0xf342a28047008a 0x12c06041cf9402 0x12dc0e783bd081a 0xb41e680c70f96) (w 0x8b420640c19402 0x166c0db80c100d6 0x28042a28193005a 0x30606387cb079a)) (q (w 0xd5c0aa8759036d 0x178c32986570b56 0x1e64351894b0552 0xec3e586110f4a) (w 0xb40c980c1018e 0xfa0aac045000a 0x37c32b83c106ae 0x1dc43cc87df1296))))) (q (q (q (q (w 0x17ec2f680c70c22 0x30401d87cb0c2e 0xf340aa8d150ffe 0x12dc0228801008e) (w 0x3b43b887de839f 0x11c25b87ff039e 0xf340aa8d15018e 0xe0c2a88bb0839f)) (q (w 0x23e441088170ede 0x24e43d286a30482 0x18443cc894b0f36 0x1ae407f8714845b) (w 0x1114116891b103e 0x3b420683f501ee 0x31c0048017004a 0xafe30887a31332))) (q (q (w 0x278c21585150a45 0x1e8c4cc86b91546 0xd3e308879901ee 0x356c1e5c0fb1075) (w 0x207c06f83c1007e 0x246c49380ff069e 0x17ec2f680c707ee 0x35b449988be869f)) (q (w 0x37c11643eb86ae 0x2c1f5803f0782 0x1e644a582bf069e 0x166c61381cf0c22) (w 0x55468a854d0b1e 0x3042f685fb0a6a 0x12d41e680c7008a 0x11601d80470f96)))) (q (q (q (w 0x9c20683db1841 0x280456d8491055a 0xf340228a0f199a 0x10ca022c3430f96) (w 0x22f43ed881f026e 0x3bc3ff891b10ea 0x11944a285ab182a 0x19c01e80910312)) (q (w 0x356c20680050a2e 0xfb461383570716 0x1e842cb83bf007e 0x2b6c1e885ef0932) (w 0x30041638a010a8a 0x12d425b8a0f199a 0xd0c02387cb095e 0xa4c1b083cd01f2))) (q (q (w 0x368201ec03b008a 0x1f2c6ad803f0562 0xec14983cd01f2 0x15041e58045007a) (w 0xf402284b70ffe 0x15141598e408123 0xd0c1e685971a2a 0x12060c03d008a)) (q (w 0x4de1ab838b1266 0x55602282b10079 0x26644998ba31041 0x18443cc87a31296) (w 0xf0401f83570716 0x2440aa8da11402 0x2d407080f10182 0x11407c8293007a)))))) (q (q (q (q (q (w 0xf343e580470076 0xfc6ad8df48077 0x3e41fb8965007b 0x12d401d83cd1b42) (w 0x232a022ca010bf6 0xec023c965096a 0x114465409187ee 0x12d401d83f712ca)) (q (w 0x3065d687b2808b 0xb5c070c3130c7a 0x5562fc859111b2 0x55407880e10569) (w 0x16442a6858f0bf6 0x12d401d88fb008a 0x28042fc83cd095e 0x9d40a78092808b))) (q (q (w 0x31c14a881c8127 0x25844c882151406 0xd5c161836103b2 0x1cac365894b1266) (w 0x259429187750ed2 0x3c61c5865e81c3 0x55416380e110e5 0x24c04880f1124a)) (q (w 0x102c2e585d10fb2 0x114233848b08ea 0x17cc2fd85f90b1e 0xfdc6d08a010a9a) (w 0x12d401d84af11f6 0x22ea022c3cd01f2 0x154c0f5409186c2 0x2ec41b0896104ca)))) (q (q (q (w 0x1dd43b486e51296 0xc2c48881930a46 0x16425788fb08ce 0x6ac439848b0fb2) (w 0xec4b284b5008a 0x173c575409387ee 0xac450740e19692 0x24c49280e1066e)) (q (w 0x1141e680f90be6 0x24e25a803b08ea 0x2d440e84df0efd 0x242070c8fb018e) (w 0x1dac49c863d0652 0x1354275881d0a4a 0x15142c780e1199a 0x11d45bf87a10126))) (q (q (w 0x12dc233848b08fe 0x12d401d84af11f6 0x24602281ab079a 0x1a4a049c6171279) (w 0x24e404989251752 0x127429080e18ed6 0x12d425788fb09aa 0xec29088fa82ab)) (q (w 0x3820c4c4af096a 0x182401f88d90932 0x24c4a58925026e 0x163c14981890ed2) (w 0x1140da80910a8a 0xec47d83cd01f2 0x2362070c4af096a 0x33342f78499007a))))) (q (q (q (q (w 0x38426f881d016a 0x12bc47d83f712ca 0x15142c781550526 0x1140da84b50122) (w 0xf61e6803b01f2 0x1764070cc130ab1 0x4de25a85ed096e 0x1562070c5ed01c1)) (q (w 0x177c34485bb03c6 0x12dc01f813701c2 0x18bc1e684af096a 0x14fc1b082930616) (w 0x6ac048803d0bda 0x96c4ee40e1808a 0x249434488390bbe 0x2584070838b1ab6))) (q (q (w 0x24401e853f06c2 0xf3407c84af07ee 0xec25a80450c5e 0xec1fb89651196) (w 0x71c6cb403d896a 0xacc32640458382 0x386c19c4091999a 0xbec1cf40e18c86)) (q (w 0xdd415e86eb06ba 0x384564808b03fa 0x1dd43b4872b1296 0x207412589250a42) (w 0x135411b84ff08ea 0x17cc2fc88730122 0x165c68a85450e3e 0x25941e6803d1246)))) (q (q (q (w 0x12bc47d891707ee 0x22a01ec4b50076 0x37240688ac918aa 0x34429087750d46) (w 0x15140c9881d0be6 0xf342cb8d1509fe 0x12bc47d83f712ca 0x135401e84b50076)) (q (w 0x163c0608d4a8123 0x197c2628d988183 0x3861bd867516d6 0x22ec07080931249) (w 0x17cc2c7859b0182 0x36846cd8a010a9a 0x135425788fb079a 0x12d401d80911246))) (q (q (w 0x3dc6c04093807a 0x91c37781b701fe 0x2ebc18e832d0502 0x235c5c682ed1446) (w 0x3865bf8617122e 0x2dfc070822305d9 0x185c51b881d09d6 0x232a07cc4d5124a)) (q (w 0x28442f983371a42 0x166c11185450bbe 0x24c07c8675079a 0x23ec01e80911246) (w 0xec1fb8965095e 0x7244654137896a 0xa147478a2c82ab 0x3440d2899f10e6))))))))) (q (q (q (q (q (q (q (q (w 0x248c40e8503065e 0x2e1c6fa41898cea 0x5540c484fd0f2e 0xfdc4b280f9026e) (w 0x248c01e84af11f6 0x64c25a803b0122 0xc8c11540f98126 0x64c07c8961026f)) (q (w 0x135404889230126 0xec25788fb07ee 0x1e0a048c03d096a 0x1ed42918cfd08d6) (w 0x33a438186a31332 0x4d41d1409383fe 0x2664391852301f3 0x1fea0aac70313b6))) (q (q (w 0x554155818981a6 0x2bd20aac3230826 0x1dd439586a317a2 0x24c0aa846b0a46) (w 0x1e82049c0f70646 0xf346668a0f15b6 0x2c2c6fa41558122 0x2bfc17b41a581be)) (q (w 0x33345078adb055a 0x136c04987d9034a 0xf3429c813709ae 0x24448b88d7096e) (w 0x12bc25a88fb12ca 0xfdc01d8961007a 0xaac66987028127 0x119c23a8155018e)))) (q (q (q (w 0x23ec1fb89610646 0xf425a803b095e 0x178c2fc87a6826f 0x276c49c82a50a0a) (w 0x20720d2c03d079a 0xe8c12d80931746 0x4dc0d287230ed6 0xfdc4b0803d0646)) (q (w 0x12bc25a803b11f6 0xe7c1ab87588127 0xb439188a50d2a 0x276c080864d125a) (w 0x15143a385f3141e 0x258404989230b2e 0xec1fb8965079a 0x64c048803d096a))) (q (q (w 0x69633f8d22826f 0xfdc4b282cd1195 0x71e09b84b50076 0x5360a681271be9) (w 0x2dfc0a6816b1be9 0xea409f414d807e 0x4fe179814d0702 0x33520a6c37f1be9)) (q (w 0x534452828b1342 0x4fc46c414d86ae 0x17b434a869b1712 0x2d1c2cd85450bf6) (w 0x24425b81c7036e 0x259401e8137079a 0x4fe25a803b07ee 0x78c08082c31149))))) (q (q (q (q (w 0x17ec0a6813f001e 0x31c48885450bda 0x33341048b470b36 0xfdc4b28495036e) (w 0xf3404881370326 0x71c439803d096e 0x2aea09fc03b096a 0x249407084d709b6)) (q (w 0x30bc2068be316d6 0x17bc24b844508ea 0x9c6668a0f02aa 0x2400b802d0366) (w 0x4dc0d28923027e 0x235c1fb8965079a 0xec25788fb122e 0x26048803d096a))) (q (q (w 0x119c2458e8f125d 0x404452803f004f 0x344c2dd8baa807f 0x229433a837b0cbe) (w 0xcbc5c68101124a 0x38606f881d09be 0x103449286751ab9 0x137c1978025171a)) (q (w 0x3e40e800f01e6 0x236401f81011be5 0x31c070800f01da 0xfdc4b2802710e6) (w 0x31446d084af11f6 0x17ec2f98d151246 0x283c063854d0b36 0x2441e680091402)))) (q (q (q (w 0x12d4439803d096e 0xfec209400f8076 0x136c0dc87571256 0xc8c04e830f09ae) (w 0x21cc00789610182 0x245c46b83f712ca 0x244401e84af11f6 0xec68a892318a2)) (q (w 0x31c2a6858f096a 0xf340048a01141e 0x6c3fd400f8122 0x1d5c495804d0826) (w 0x27418784d709b6 0x258404980c10646 0x245c46b83f712ca 0x244401e84af11f6))) (q (q (w 0xec68a892318a2 0x31c2a6858f096a 0xf340048a01141e 0xb3400740098122) (w 0xfdc4b280091196 0xfea004c4b50076 0x259c09c400f8312 0x7bc50040258a42)) (q (w 0x283c2fe8c9505ee 0x9e25b83cd199a 0xf6310865b1afd 0xcc43983990c21) (w 0x147443a84df10d2 0x1d045c1833c807f 0xe4c3178c8110e6 0x24401f8e928123)))))) (q (q (q (q (q (w 0x24c0f688728127 0xfc434850d0b1a 0x13dc23b40918122 0x201c0b6850d0ce6) (w 0x2461c986090122 0x24e43984b7177d 0xbdc1a381af06a5 0x2cfc51f874b01da)) (q (w 0x201c54d81db03be 0x21a44398023007e 0x18241c985590122 0x2d2060c6510476) (w 0x13f42fa853305ee 0x31fc294874a81c3 0x31c05a80ed1546 0x18443d189991902))) (q (q (w 0x13f40138bcc826f 0xfc4038a9b026e 0x8ec430833d0046 0x24443488730ca2) (w 0x184c0478158804f 0x5c3a581d9068e 0x1a4c24884ad07ce 0x21bc1e48a0f004e)) (q (w 0x10a430483930ab2 0x1e6449b80f709fa 0x1e8c4cc852109ae 0x4dc0708c810c22) (w 0x8c01f88071536 0x24443487e5067a 0x194411d886110e6 0x9e439884310da)))) (q (q (q (w 0x2340ac82f7068d 0x9c0ed81df0e96 0x201c54d84fd026e 0x21cc19e8023007e) (w 0x1f9430483930ab2 0x8ec430809110d2 0x162443640278ca2 0x8ec17b408f8182)) (q (w 0xc2c38440c18ca2 0x2f3401d884281c3 0x19da09cc54f026f 0x3204189832301c2) (w 0x9a209fc13910da 0x1cac1cf879b1272 0x126a0a6c6110f4a 0x55661987c90cda))) (q (q (w 0x2cec42f80911049 0x25ac0aa86ef1a5e 0x53443b8673187a 0x3fc11e83570192) (w 0x21bc53a8329073e 0x1e94365872b10c6 0x26645d1886901ee 0x24664086110f46)) (q (w 0xeac080836110bd 0xeba0a6c8610f92 0xa140c3848d0596 0x24cc2d58357029a) (w 0x218411d86871762 0x1b2c5d188690122 0x252c3cd89390f4a 0x18443d189990f32))))) (q (q (q (q (w 0x2e8c4bd40919902 0x1e8c4cc80910fca 0x201c4338c810c22 0x5563398c3c829b) (w 0x1a9a0acc4af0299 0x5b46038c09094e 0x338c07088250b1e 0x12cc3f2802315c6)) (q (w 0x1e644a5879b1272 0x13cc4308c810c22 0x12bc5df813702b2 0x84451c828681c3) (w 0x116422981550302 0x19cc6868b190b66 0x4dc5df80e110ee 0x3860ac84f3095e))) (q (q (w 0x38209bc16d0935 0x56409b84f3027e 0x12cc3f284af10c2 0x12cc38487e481c3) (w 0x142c1478ba4826f 0x1a1c0988b61075e 0x5e40a984f3016e 0xd8205bc0e106fe)) (q (w 0x4dc05b8807065e 0x126c18980e11902 0xdca05bc4b30fca 0x4c6632871d0202) (w 0x252c11d80fb0736 0x21bc43186110f32 0x18e421783df07ba 0x8ec05b8ce30c2e)))) (q (q (q (w 0x1f94308879b1272 0x219c0708c810966 0x2bbc1534137895e 0x218c48c83610f1a) (w 0xdac17f885f0476 0x2dc30b87a50d46 0x18443cc894b0476 0x38464084b30fca)) (q (w 0x12bc43383df07ba 0x4fc58b8136827f 0x18443cc894b0476 0x1d8209bc0e11902) (w 0x40427083730e26 0x10bc07d8b170122 0x12cc3f2894b19c6 0x4dc40d839b0a3a))) (q (q (w 0x1e6449b84af10ce 0x8ec30b80b70c72 0x18443cd893901c2 0x2c742ed413f9902) (w 0x2e545d28103088a 0x24417c85ab10be 0x4fc5d88853029a 0x163c09b881b0d0e)) (q (w 0x338c30b8639085e 0x24dc4a5823b016e 0x18443cd89390f32 0x12cc3f284af10ce) (w 0x21bc431851d1902 0x38411d893301c2 0x320430887991296 0x148409c86648123))))))) (q (q (q (q (q (q (w 0x2ec4431886f0426 0xcd43cc894b162e 0x1e8c4cc879b1272 0x185c04888690c22) (w 0x278c4bc40b79902 0x2ec4431886f0272 0xcd43cc894b162e 0x1e8c4cc879b1272)) (q (w 0x124c64086170c22 0x1e6449b80b7095a 0x2de04888690c22 0x217c4358027011d) (w 0x3ec41281010012 0x26643078b9310ce 0x21dc08986110f46 0x3860488869016e))) (q (q (w 0xd1c15a81b10c25 0x21ac0ec8293016a 0x23c3a585590182 0x18241c98a9b004e) (w 0x1fec412885f002e 0x44c43180fb0202 0x148421584d70826 0x3204307886310de)) (q (w 0x21dc30887a31332 0x2dc11d803f100e 0x384011809110d2 0x9c4eb87e4804f) (w 0x2de01382da811f 0x1b6c04384fd0c05 0x306309845b0982 0x1e8c4cc8bdf1381)))) (q (q (q (w 0x21a430880270fca 0x162c6a140e18122 0x116c06083950b46 0x201c4ea80e10f92) (w 0x9c3f280e9007e 0x320463488770046 0x23c05b810d104a 0x2d3a047c09110d2)) (q (w 0x1baa05bc4c10106 0x318c1ac801d0656 0xe7c63f823d08f6 0x14e43c140c18646) (w 0x135c4338b930126 0x81c58a8921096e 0x31fc1cf823d0182 0x218c4378ba10442))) (q (q (w 0x1e94351872b0c1e 0x1e8c4cc879b1272 0x54c04888690c22 0x218419180270fca) (w 0x320404786510476 0x13f424380848127 0x351c2d48a8a810b 0x27c23e85a3149a)) (q (w 0x1f240428d43067a 0x1f940b3808f0126 0x24e403845b004e 0x278c63f81350a45) (w 0x28ac5938bdf09ae 0x185c19a894b0646 0x3862b689788183 0x12a454483d70681))))) (q (q (q (q (w 0x11145fe8491177e 0x147c26a84d701c2 0x2184162886708e2 0x218c43780a70182) (w 0x1f94072808f126e 0x252c58b8bb1004e 0x21dc30b83350f32 0x1e8c4cc879b1272)) (q (w 0x320404888690c22 0x514057862c8183 0x59c07284451a86 0x1b82081c0270fca) (w 0x24a465a863905fa 0x38424984d706ee 0x218c43780850206 0x59c047893713c2))) (q (q (w 0x2c5c5d880270fca 0x1e6c49c8617066a 0x24cc1ab87a31332 0x21a430887991296) (w 0xb144338c810122 0x3043e4887710c2 0x21bc07089c0810b 0x266419a80270fca)) (q (w 0xc8c51584d70f46 0x23c30b879b1272 0x1e644a58bb1162e 0x320404888690c22) (w 0x301c5df40c190c6 0x30467584b710da 0x2f5c26a858f0d4e 0x2141cd83231456)))) (q (q (q (w 0x59c04988770c2e 0x1e6c49c8c810046 0x23c30887991296 0x9c3f2880701ca) (w 0x270c2358266810b 0x2cec1ad823d0dea 0x31fc1cf842b08a2 0x24e19185230442)) (q (w 0x218411d8371132d 0x21bc04288250126 0x1a8c3958c8110c6 0x252c3cd89390f4a) (w 0x18443d189990f32 0x23c013809110d2 0x2444348023007e 0x87459a8310804f))) (q (q (w 0x2c3446384db09ae 0x185c1918a2b17ae 0x1e644a587a50e56 0xfe30887a31332) (w 0x1692042c4fd1765 0x16e474c408f804e 0x180433489a50f6e 0x21cc04788690066)) (q (w 0x27c0b24091804e 0x28c408f87c906ae 0x3a6441280250c1a 0x29b4068832109aa) (w 0x217c33c843d17d6 0x1f9443381730202 0x218401984b9096a 0x21dc0138873093e)))))) (q (q (q (q (q (w 0x9604788690122 0x201c27f8beb083d 0x23c4348033004a 0xcc33c802710e6) (w 0x9c439808f10d2 0x115422f85d4804b 0x942cb8beb1d32 0x107c01388730cf2)) (q (w 0x3a4a012c02710e6 0x9c43980250066 0x9e18a86a8804b 0x7c2019c67917d5) (w 0xe4510408f891a 0x24605483a28073 0x24e15b81790f51 0x13c40868d891071))) (q (q (w 0x3922049c0930962 0x8c04940a98a16 0x12c401187fc8127 0x92049c4b30126) (w 0x12c447640c185ca 0x34ea070c4af0046 0x182081c7970002 0x40a09ac9110966)) (q (w 0xc6c2b884f509ce 0x4d2081c735004a 0x40c25889070ad2 0x24e04980e10046) (w 0x12bc16c8c8b02e5 0x24e2788093067e 0x176a070c5790049 0x12cc47d41038b3a)))) (q (q (q (w 0x1dc03c8172826b 0x252c6ca8a2080f3 0x46209bc36f0e0e 0x236209cc6f30d2e) (w 0x4fe012806f00ca 0x113201dc03b1ce5 0x252c49b8c770b5a 0xee01d85f6829b)) (q (w 0x395c3fe41598fee 0x1fda0c0c2d1059a 0x3843f84187977a 0x1ff429a80091a7e) (w 0x17dc3fe40e18002 0x3843fb82d10012 0xea070cd6d0302 0xb1c72b403b8a9e))) (q (q (w 0xd5c0ac87ef0616 0x33ca070c0e10fd6 0x31e4606415986c6 0x14c516418186de) (w 0xb6401241a581a6 0x6ae0d58024835f 0x184a0d8c47d0f2d 0x6ce70684c117fe)) (q (w 0x18f2034c0690049 0x29220e3c32f09be 0x34342d98b1915b2 0x43441841c98cea) (w 0x73e1c383811136 0x2abc58d8c711679 0x73c32f862715b2 0x73e33a85b30c0e))))) (q (q (q (q (w 0xe8c1ae8261089d 0x76615e8a53073e 0xe7c119823d0e09 0x1e9401a872b0d46) (w 0xc843088aa3118e 0x741a4403581a2 0x52a01cc03903c7 0x298206ec12301ba)) (q (w 0x23620f5cb331426 0x15cc3a741ed8046 0x1d7425c81ec83e3 0x5cc3b6803283db) (w 0x7d425884b5081e 0x108c01187970cf2 0xce3ae8417083a 0x1d9a0b9c68d083d))) (q (q (w 0x5cc16a81f58202 0xf0401187970066 0x105c211841d0776 0xce0f687770eba) (w 0x30a0b9c2e70049 0x182404b40c38026 0x7b62c286ae812f 0x8fa0fec1750811)) (q (w 0x105452241ff8ce6 0x2a60bb80a8843b 0x33b2078c60901e1 0x16044bc42238afe) (w 0x8ce2bf8782845b 0x272057c0b1015d 0xe24021409d8646 0x2c630b8b0c8087)))) (q (q (q (w 0xffa0bfc17502fd 0xf8c0a6423b8cd6 0x8fe0cb83b6829b 0x920a3c3ad028d) (w 0x9e4012424784ee 0x68e0d180248497 0x92134c2810049 0xb34012427785aa)) (q (w 0xa06141802484f3 0x92136c26d0049 0x1dc012426b84d6 0x1ee03d802480ef) (w 0x9203ec07d0049 0x1bc012407380e6 0x196032802480df 0x92035c06b0049))) (q (q (w 0xb4c01241a98352 0xa1e16380248507 0x920e8c1d10049 0x75401241d783ae) (w 0x69e0d3802483ab 0x920d6c1ad0049 0x7cc012407580ea 0x7be0f7802483e7)) (q (w 0x920fbc1f70049 0xb7c01241d383a6 0xab62078024851f 0x782012c1f90049) (w 0x7940dd41e183ca 0x6de0f281b68377 0xbda0fcc1e505e9 0x79417942b183ca)))))))) (q (q (q (q (q (w 0x7960f282ee8567 0x1d3a0dcc3230371 0x6ac2a442bf8012 0x152411781b6858b) (w 0x7542b0422f8a8a 0x18442f188d0858f 0x12e446c42cb9556 0x34c42b38772859b)) (q (w 0xf0425e80090e9a 0x1d32169c8d9077a 0x3043a942d5858a 0x15140c9858f0596) (w 0xcc1e083bb0a92 0x1d3425b81f085af 0xafc3a641f185ae 0x78215fc5750af2))) (q (q (w 0xafc0f841e1849e 0xeec2b982d483e3 0x12dc3a782bf0782 0x182c16341f183e2) (w 0x7c60f882cc858f 0xfa166c22f1571 0x184216ac6110f3a 0x88a16bc3230e02)) (q (w 0x19b43af80b10612 0x10bc4168791051a 0x385c15382ab043e 0x1a8c04e894b01f6) (w 0x1e6c3cc872b0d96 0xc8c16b86110f4a 0x1ddc01987490762 0xdfc0fa421f83e2)))) (q (q (q (w 0x9a216cc1f10eee 0x36fc15542df845e 0x1d3416f83af0626 0xeec35182d90ae6) (w 0x1d4c0bc86870782 0x1d3c25888d9043e 0x12c446c8c39095e 0x5e407d882c82f3)) (q (w 0x2bda0bcc1f10eee 0x5e60bc80c70776 0x152a10fcc331cd9 0x348431d874d0b1e) (w 0x1d9c2f181930ae6 0x24e446e89510d0a 0x18443d2879b0d46 0xb5c13e87530ebe))) (q (q (w 0x149c00a80d1065e 0x5e426a84f30a5a 0x12bc258874f11b2 0xcc0f887770776) (w 0x5e613c81f4802b 0x173206cc26901b1 0x5e43bb42d78706 0x5e63a982bf03e2)) (q (w 0x5cc11785690e99 0x236400081430ee6 0xf041dd875302f2 0x1ddc13b81f482f3) (w 0x1dcc16681f583e2 0xb361e083bb0002 0x1a44554830d0401 0x1e143ca80cb0d2e))))) (q (q (q (q (w 0xc8c00780ff0de6 0x1e9435186cb0e56 0xc02007c79b1272 0x1bdc100826709b6) (w 0x32c34786910d32 0xc8c2288b6501a6 0x1d7a100cc37047a 0xb3446c82d505a6)) (q (w 0xcc3a483b102f2 0x560f880150ef2 0x7d42b884b50e9d 0xce46c80010ee6) (w 0x5e60f881010eed 0x5e43b383bd058d 0xf0415f85670ee6 0xb120bcc74d0066))) (q (q (w 0xf0400a8179057e 0x1f5a0bcc0330776 0x12640a88330092 0x24220f8c009191d) (w 0xafe00481f58aea 0xa04162c1d50049 0x22b4267843e858f 0x32844a48926859b)) (q (w 0x155440f42d387de 0x1844169879885b3 0x24244df857503aa 0x74c0ef8b2285a7) (w 0xb4e00482d283a7 0xb7e12581a70049 0x36d441d828301d5 0xb342bc804105be)))) (q (q (w 0xb4c47788ad087e 0x166c603404183a6 0x182c29a8cdc81d7 0x74e456843f059a) (w 0x6fc14342cd8012 0x53c507855c837f 0xd4493881f0b66 0x182c48d88db0986)) (w 0x22f41e780171ba2 0xb413c84b70ffe 0x2d8352 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,262463237744594295481530728452),(2,17047003262),(3,136901411913752),(4,1876169),(5,113949707990238809494560788),(6,119860593524869),(7,513166580654308187932545909438329427140633),(8,119860593524871),(9,119860593524883),(10,80273342496821),(17,2072697),(18,792724804889280552),(19,1387144423317872660),(20,5152286693895557650829802061496455),(21,139103322087600),(22,41875367601550503806370293544001675304),(24,59243416400315122732539956),(25,80273342496888),(26,299613528476544795043162169348),(27,4685909879624235917343),(28,767541564736520356420810637333),(29,83571004727320),(30,9408979010907908071607),(31,7707630123941009700147670532235317),(32,1135007720472019065),(33,609128765908023778923649409168),(34,74962182358064795186700327),(35,110513133387848),(36,8412377381734373883920),(38,170158797820741754382772532258128628187144),(48,139103724306485),(50,79723788034088),(52,84121834545192),(53,110510113611816),(55,79723788017704),(57,84121834528808),(58,110510113595432),(59,84122371432488),(60,1139536060319146121),(61,110510650499112),(62,110511187370024),(66,7564011834922329342097),(69,141304223694912),(71,9445746397716004724881),(72,11806281034482084618249),(73,139103321989175),(74,515044717463179285298995593348),(75,1153061707037728927),(76,9961593115210722435078),(78,15385147566805177770004),(80,74357461319985226751139983),(81,36573695684920389966995481),(84,9445746396615620681873),(87,7121294480203171635341),(88,115464222261430136812830767),(89,53199193144132843315757192),(90,10537312308),(91,631411987850383259507547480116),(96,12953264168),(97,119860929085644),(100,1002816059322052934992117514246),(103,123158725329017),(108,9408708775684718436392),(110,66497856775239681491230772),(112,7047480478460130828312),(113,8117414155484079988869),(116,10268876852),(117,127008962355364),(119,572017632325894206),(120,9445881521099196784812),(121,5756068780064155664437),(122,262463237744594295481530785796),(124,435579043755362817560307754595932474671162),(126,208924121587772),(129,9445872507300859191472),(132,247604632210589398945356775445),(140,122113314269300151913193513),(150,139103321989303),(151,8117414157133750182035),(152,34894767832892086680322765005501088867481236520985),(154,136349710483552),(155,15237582629110666403887),(156,435607955214782188190436114303638191620102),(158,16711688244),(159,9150242665829321605160),(161,16711688264),(162,8080520668986331078804),(163,9298199470020815724701),(166,1860056473481830479),(170,140202833731774),(171,900819987944882217),(172,1697926886896181303),(174,51177306242105847302383458256748224518),(176,138555176222744),(185,16711688232),(188,9798992004),(190,5111711971772292256281481385705525),(191,544751954929949145337651363976),(192,1000293939749591038855433609269),(194,1013416031312355400),(195,126454038568984),(196,1842008535035224085),(197,4611924736697375596552),(198,75564874335441879613825181),(199,548888),(200,37783396411902403402858525),(205,1365185175439622160390),(207,4612122900580148682772),(208,10773348923201055662084),(209,95118829191208),(210,2213848002167801323525),(211,125905692565544),(212,90718635196456),(213,125905154768936),(214,125905155432488),(215,12952436776),(216,9150566960191360868472),(217,631412290081838163164841181236),(218,125905155432500),(219,774709854475821097),(220,5699666615676275420150211790938132),(221,1026915284114505769),(222,16710893640),(223,8412539550912438370344),(226,2535563662182935433296210846433284),(227,14020088505352818434077),(228,1148544913942053057),(229,10847144907794660253702),(230,1076465322825851001),(231,1148544913606451296),(232,127005338427432),(233,76169706157601122094645369),(234,127005875298344),(235,127004801294376),(236,123624471543818438381576233),(240,860287595594170409),(241,166648580986281990),(242,1116998272918396969),(243,11363649245956488470569),(245,4259921471596003737765284261537266373740576812),(246,1711473419906539573),(247,11208532008),(248,1135017615338299433),(249,11208302632),(250,1135032458745421865),(251,11074084904),(252,1116998272919207977),(253,4095636594410694066220),(254,905329638645047431),(255,1148541614803247264),(256,19084547268777612254327993814042105663887450254678144900603910),(257,38387859362265205253349407),(258,435612607086797223265232412330160902545428),(259,311992928758686608703401328670),(261,14352044306644888641580),(262,1148557008301383839),(263,1035953265466482729),(264,1148544913673683120),(265,1720444885033148487),(266,12483674284),(269,12953264180),(270,127008962724045),(271,1000352270494192435406595129361),(272,940931155286215545140632002605),(273,4021840609816753848364),(274,139102986444973),(275,74357461333499325846044805),(276,11807303351597028188180),(277,4612122918172804685860),(278,33551455035463848864268334),(279,8449626707035758698537),(281,32946918338680239438708780),(282,138554371768461),(283,1139547059999326328),(285,9408979023553500119229),(287,262460819782265594581468094482),(288,4612231007312170688537),(289,1720563082667548763),(290,1711436585126035507),(291,97318390079528),(292,178283314409024569946511843334),(293,11879686184),(294,1026930673116053545),(296,115457101795687043277791276),(297,126459138613289),(308,12953460776),(309,97318524297256),(310,11879702568),(311,218276009598980),(312,8117436684477735870612),(313,628941246813422564798559821960),(314,990907380232396852),(315,16711606312),(316,12953509928),(317,2576140869556192473976843096408108),(318,572025880273715260),(320,11879456808),(321,12282175528),(323,12281348136),(327,10268082216),(328,1148548762098712766),(329,12282388532),(330,842263300809064500),(331,12013690932),(334,9224480046622017282195),(335,4685765762786892619796),(336,7563957791725995524232),(337,11363464595622852853780),(342,16710533160),(343,12684927028),(344,1116998270905131049),(345,1116992773346992169),(346,846774597487591476),(348,9408911459111648346271),(350,1441221704109383721),(351,1135017615338446889),(352,572025876515373109),(354,8523220017553651859496),(355,8523220010955307024424),(356,12282175540),(357,4612231013360290144292),(358,76170776068757397248639097),(362,314474553374939047715043549237),(363,34714098374253731756666083382361450205231007907860),(364,435612610048415294428256917045914064298009),(365,35187862077464),(366,9408879922918737567889),(368,1072088114281894175589920055334),(369,138548733771828),(372,3689794720588144123975),(373,16710893592),(376,1116998272919207989),(385,932349587209052314),(387,74357461319989074437668999),(389,127008962437172),(405,218257487749124),(408,20937491029981659904123799625613516830),(409,106115557081245),(410,14021110831815758454861),(412,139100905914420),(413,109961767223368),(416,66195809783272061550067844),(418,1035937878343884864),(419,103915527053364),(421,139100905775156),(424,9298023808194401632309),(426,5152286693895594611872494586568840),(432,12953509940),(434,1040435979809603719),(438,210015244214303),(440,1720444885032951839),(442,982999349021063507869763346457),(444,106115691282591),(446,11363685274753373151252),(449,114859316629765052390809620),(450,14094960859603549184078),(453,140200551833772),(454,563003285842821180),(456,1040401341031653431),(459,1148556458747240655),(467,114361021358189),(469,10330505473189151449105),(473,84627611602420354080899078),(474,114859316620756203868667949),(476,69218234859630892633464852),(478,109411205955716),(479,116008275722372),(482,138546787024920),(483,4549793044062136929648817755679610385266180100),(490,1062975421309206734),(492,1026932878649892996),(498,11363757335096324431892),(499,32040334654432609967423492),(500,12027736546106405347334),(505,4685765761687045447700),(510,1117016410699898921),(514,479170744280076426255279550720858522984479),(515,1261030437598470149),(521,15053020595190753755202),(525,4685909887870908629023),(528,14094852773214035787855),(530,8449347462419258081413),(531,218259904036963),(533,23623114829),(534,1139541562978214096),(536,21104029974466010894749952900633870360),(537,21103644608692004141345673642869235737),(538,125909249695949),(539,1026875694246166568),(540,1992383481145001558020),(541,520008283728186838159442624001553405067292),(542,16711606324),(543,1135033563357347961),(549,9445881510652964102334),(551,1842030525603495980),(552,68725987041340),(555,140204712976574),(557,140202430685341),(561,1117018059967357001),(569,126456051843097),(573,4612230989720119058468),(576,139648245416008),(583,10335969332),(605,140203236270263),(608,9408636702147627589684),(609,1040432130377638009),(613,125357815267352),(616,8117513258868224868404),(617,633901773380099974109601497140),(625,307041169708493860410606764060),(626,1117016417478754424),(630,1139540462795194525),(636,11437553313092724973609),(640,1033125766064871907334),(652,130857387475110),(653,7139715221655244070559828821950492),(665,74961665948359411211894932),(667,15436906723),(673,207266331238429),(680,2576175538225075449395465035399212),(683,76472675441731484377055377),(687,140203236368577),(689,126459139006505),(690,86871686840350),(702,127008962355252),(707,9408708775686530392221),(713,4612140932571649646633),(714,9076870067985174872264),(720,8117504253867792375965),(721,9408771827179080376465),(723,1026904284836995096),(724,12483698833),(728,9445804942310728138925),(736,8523296565550492745781),(737,72241841050086835198623903),(739,1144045712428351662),(742,262462633466165444101101944862),(745,119696643127111071534956573),(756,1878068121400131634),(760,9076694405056833142919),(777,9408623198495705374772),(790,8080394567646874599564),(792,228706807980061),(799,1117002666804568165),(800,435582533303392589543607963695422059651101),(803,1035937875659530264),(804,626467483461876802519519363217),(805,1148557008703840308),(807,563003284097843229),(810,7674624745370176069774),(812,563003285909848124),(816,9445881518898898518175),(817,1148554808070226079),(822,1148541614802854033),(823,1139494275453984792),(829,38388006954217349629517860),(832,1153060607593136180),(834,11363757328497979400217),(837,114859316620756205881958445),(839,14499438108649850052614),(840,1787965337157812228),(843,1823994134176776196),(846,10367385457136368853017),(847,4685936905620382212137),(848,3449175),(849,3547445),(850,1148557009912193183),(852,1387141674538803220),(856,3481873),(857,13023761630398553096200),(859,1026926276277510208),(860,193520556793885),(861,633899657833711630902858481830),(863,1008906932113580128),(864,3252503),(867,3449113),(868,3514649),(869,3547417),(870,3318043),(871,436899743067701256),(872,10367484533577781297172),(873,51177306242105847302383458256748167174),(874,119860794826885),(875,3219749),(876,3252517),(878,1117002666804568105),(879,105563317338167),(880,4095636594410358423596),(881,3350823),(883,1769972931565568044),(884,1787965337627574276),(885,1783483730447679532),(886,14499618272979467206722),(887,1819512527466643500),(888,563003285305827357),(892,1139532766213562525),(893,14942340130748496445506),(895,9076838516395476901951),(901,3137847),(902,15089733919008555704326),(903,3547447),(904,9445746397714998091933),(907,479135186863242091029519513687367696400390),(908,9408979010358151995549),(909,940944446718709452740103675948),(917,3547457),(918,3252551),(919,716158662348005428),(921,125357748330537),(926,3449161),(927,3514697),(929,15237560094622271291418),(930,14610298737421724516418),(936,4612235524108890636317),(938,1711436585125773363),(941,15385147560757058314260),(957,3416421),(970,51177427936563469212387987541813526534),(971,1117012568181407864),(976,14161658060),(980,12215107609),(982,15385147558008749203476),(983,109963377180697),(987,9445881522749001416924),(988,1153052361860325581),(994,725163654659670032),(1000,1153061709319733421),(1014,9150490359409638965264),(1021,224854557270020),(1026,623989487800123290906336002184),(1031,6247229765882245932743214602797062),(1037,22951977030),(1041,77378373754329416970010781),(1055,1117018059967356969),(1060,1139548709937668268),(1061,7139717697535322551235190590914604),(1062,139650191573017),(1063,125354594213991),(1064,136902083084340),(1065,210015244214327),(1068,4686035980413466648593),(1087,1026930678418055222),(1093,1148544913673478303),(1098,1491011),(1110,1135032463845720185),(1116,14020088513049668362285),(1123,66524816048176),(1125,136351656640537),(1127,1585320400316342301),(1129,6936696433977169444957),(1130,1153060608666992797),(1132,1116972980930379896),(1134,11363757329598631878681),(1136,1108012517295775942),(1141,1026944422313402422),(1148,1711436585125765173),(1164,14094960859604891517006),(1166,436899745752383536),(1172,188023401234505),(1173,188023401234511),(1175,436893145997934600),(1176,18858385500),(1177,210015244755006),(1178,1144039659946360953),(1179,3383639),(1180,3416445),(1181,563017030140919868),(1183,563017030409396301),(1184,421971238626495623837783361260723659489286),(1185,130857387319462),(1188,1860113651979305087),(1189,3383679),(1192,11363757328498918924313),(1193,11363568183911840456729),(1194,84120693112872),(1198,4612235513111626752041),(1199,136902083149888),(1201,10268639304),(1202,8053653528),(1203,2892061),(1206,9150485859658302169097),(1207,9150310206077084893214),(1208,572025876515250217),(1210,10604445751),(1211,1026943868463743049),(1214,140204712886460),(1216,3137889),(1217,25703489616),(1219,9445881510652762488991),(1220,123155570753608),(1221,10268442696),(1222,1400652473018236964),(1223,123157516910617),(1224,1261030437329993745),(1225,105563384512576),(1226,864775245390069800),(1227,35187996295192),(1228,3514721),(1229,2892097),(1230,21542740048),(1233,65974992961560),(1234,1148557009912447198),(1237,71946615355846894865994104837058478084),(1239,100065826373686),(1242,1035953273654157408),(1243,571992890830938150),(1244,7010478906672380321934),(1245,8191070527389791625358),(1246,1387138925356941332),(1247,1135033565236396153),(1249,262470492037476332793191841836),(1254,544965795038658580),(1255,139103590424753),(1256,140203236565127),(1257,11363757328498919055401),(1259,84116263829544),(1260,1010196854899879905402200621122),(1261,3416373),(1263,176480139878479),(1265,1860180168674123855),(1266,210015244476478),(1268,9335052421375286984858),(1269,53171269930242354437326676645090836484),(1270,1148557007093473463),(1272,1391681012522254396),(1273,14020097521897922011165),(1274,136892821962776),(1275,11437553318590417354790),(1279,76775054583194764663054478),(1283,9335065933273747415185),(1284,4686022467965317169190),(1287,124809335308436),(1291,1585335794821341257),(1293,4612235510914415722556),(1294,1387141674270367780),(1297,572024229395660862),(1298,628940642424331266672850886798),(1299,9224480046622017282231),(1300,11437553318590417379366),(1301,1711437685778513980),(1302,2213847999418284015624),(1303,194068164886588),(1304,436899745752399932),(1305,53332488634438),(1307,563017030140600349),(1308,140753461969069),(1310,140203236532443),(1311,140204578291884),(1315,136901412061238),(1317,125909249327237),(1323,314470321470415540720478142508),(1324,123323420671528301392150594),(1326,1148544913472233662),(1327,1153052361859924141),(1329,1126021967331451037),(1330,1148544913673625776),(1334,4685909879623765975069),(1335,1035937877672796214),(1337,9408947493956786569375),(1338,1441220604597764125),(1340,9445881522749001547966),(1341,9335160511064878538899),(1342,100066161770521),(1343,9408965508355497320607),(1344,1261037034399662085),(1345,138550679928857),(1348,125908712800453),(1350,66497856833787026402869381),(1353,945892580172179107348673470508),(1355,68725987041350),(1357,100615985537171),(1358,9408947493956987871391),(1359,8523260544995784310824),(1360,2582836933434120806408),(1361,66522131365896),(1363,1441187618913329169),(1367,140753461944496),(1370,66497856833787026402869393),(1371,900799093062967305),(1374,2576128490155799620174094440783916),(1378,1035937873578754089),(1379,126457259958313),(1381,14647043593583743614985),(1383,8191178622027521302673),(1385,4685968426419525902353),(1390,139101174472878),(1391,269902968640626434001976442908),(1392,1720444885033402430),(1393,1720444885033033759),(1395,140204712960188),(1396,9297978754048064987190),(1398,1823994134646636548),(1399,1823994136525742101),(1401,572025878663102526),(1406,9408708775685859311775),(1408,62871559003799854209179781),(1410,125354594213929),(1412,1711436584052031547),(1413,5030552625516973389041000359534712),(1418,1711436584052072507),(1419,210015244754991),(1420,1148544913942102216),(1421,1148544912532709552),(1426,25636626539),(1428,1143983582638546985),(1430,69219120722229034256801932),(1431,1153061706232357023),(1437,1441220604597854239),(1439,1148555359436914878),(1442,262474118076930293647676858374),(1444,9408965508355497320620),(1445,140204712624301),(1446,37781330178397317089099784),(1447,7637744768021773295756),(1449,140203236565158),(1450,262470492037476332790507159556),(1452,572024227247931452),(1454,125909249663172),(1455,4686022469615054446621),(1457,1117002666804551721),(1458,51177428023221085793878941840464576518),(1460,9335115471767049961629),(1462,1008916275814727721),(1464,1117019159478968361),(1465,136352864862305),(1466,9445602264933595340945),(1467,86871619592216),(1468,1031445274705821844),(1469,139102986444974),(1470,210019539738707),(1471,1117012568382709880),(1472,1148524020670595096),(1473,17114833101),(1475,140201625657503),(1478,572025878663102524),(1480,1026906485067948060),(1481,193520556695625),(1483,77380661402830224773333190),(1484,1148557009710989532),(1487,77078245480464937515466886),(1488,1585335794821341201),(1489,193522435891229),(1490,12953534641),(1491,1441221704109490231),(1495,572024230268117084),(1496,210015244755054),(1501,10330721647072387473413),(1505,1026930676404789272),(1506,12101960372664677203976),(1507,135804451586196),(1508,11437445232199360462895),(1511,1148547662855405744),(1512,1441187618913361937),(1513,1026930679089143872),(1515,14020088513050138124341),(1519,193520556646417),(1523,1139548160517742812),(1524,1153060609606852828),(1528,572025878662783005),(1532,139653010940109),(1536,120960977502356),(1539,129757876101284),(1540,129757876101316),(1544,1153061706232332447),(1547,119996218070693340279676946),(1550,1153061707238989983),(1551,27716632646),(1553,991299),(1554,1013423728363823249),(1555,2031683),(1557,1860056472005189694),(1558,633891194098460600404196442136),(1559,1108012517094449353),(1560,1148544913740783817),(1561,1441220604597739537),(1562,1153061709118496990),(1563,1441220604597878837),(1569,2801731),(1570,2150098843603716500110998375702549),(1571,1031445275040972933),(1572,1153061706232479903),(1573,1139548160517439645),(1577,9408970011955728621740),(1580,1441187619047546897),(1581,1720444885033033783),(1582,139103590695076),(1585,1387141674270367764),(1587,13909417057452846129197),(1588,572025880273494071),(1589,572025876515356703),(1593,1711437685778645084),(1594,7563957791726800871560),(1595,1720444885033164879),(1596,4686036011199792324653),(1599,563016478237302832),(1601,9408825870374541697177),(1603,1135033563357347881),(1606,140204712960220),(1610,1148518522240155807),(1613,3579082721600297181204),(1616,140203236311206),(1617,74357719596934551949320338),(1625,9445872513898734149806),(1632,563017030140698653),(1636,139103724937380),(1648,11363464594523139940357),(1649,1711437685778645052),(1650,14905541226988472623148),(1652,1387177408666705956),(1653,1720444884832018511),(1655,2150098845719447346883892655210500),(1657,207266465685566),(1661,11363649248705133256724),(1662,1711436585125814331),(1669,7305658338148032249991),(1670,140203236565190),(1675,14610298723676822274079),(1679,1153061709118496958),(1684,1148557005885464733),(1694,1153048512159940783),(1699,140200551743647),(1709,105015642783903),(1716,11363649248705133297709),(1730,1108012517094187174),(1731,9150598493085333971064),(1733,9408956492908697215096),(1734,1139548160047980764),(1735,628940642424331268322118328462),(1745,2150098845719631791801134055735300),(1746,1040432131183337631),(1749,62871780364728738858016904),(1750,1153060607593136285),(1753,1842008533156110345),(1754,1040432130780610719),(1757,9408843892471176093750),(1762,113263121064079),(1763,9445881522749001294014),(1765,51177427936563469212387985891740778502),(1767,1950091627557322772),(1768,127007486189734),(1772,1117018059967111209),(1773,837764099362381959),(1776,1026943868463743017),(1780,1026904286044692504),(1783,1144039658134380585),(1786,136350046027801),(1798,7674633752569565028488),(1799,27717591122),(1800,41210530509533317509903960959219826808),(1801,74959046177398833338679416),(1803,1261048029516038161),(1806,633902378470284639525328380024),(1814,193520556695569),(1815,512560070679870683213390626860),(1816,9408843892472384053320),(1829,5192910944804508034723052925460600),(1831,1026907584579575838),(1839,1026920778719215657),(1852,126459139653753),(1858,123158792175712),(1869,8523301086194899755143),(1873,136354542321736),(1875,136352931709024),(1883,8117414157133615865989),(1886,67405252188283597323616392),(1887,62568921720526575439585416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a6c39586a305b1 0x3ec308883b0f4a 0x182c13c814f917a 0xa0c3ff41a38346) (w 0xb40bc81bf0346 0x24242ba89bf03a6 0x53c0bc402d859a 0x1d413c82870ffe)) (q (w 0x15d40e9802500fa 0xb344df860b1212 0xe2c161402d805a 0x53e10a82990c16) (w 0x92c0a784c3124d 0x15d44df802d04da 0x373a016c2cd1212 0xd455187a50036))) (q (q (w 0xd606883210c22 0xb60ea80410059 0x2432020c2810541 0x1fda0a7c9170002) (w 0x8520d1c0010972 0x15320dfc24b04da 0x29ba0e9c59907a6 0x2c4e688af030a)) (q (w 0x6ac50780c70c22 0x16640c98ac707aa 0x8c47781d3043a 0x13bc1e98419082a) (w 0x1a1c2ef400b895e 0xee445a829984d2 0x10fc1ea8a0f018e 0x8742cc81ab0046)))) (q (q (q (w 0x106420a848303a6 0x15b425784ef07a6 0x872005c00b0af2 0x9540b242a18832) (w 0x171c05f852b04ae 0x19b407985d90bbe 0x20e43ec80890502 0x1c0c36480fb1c2e)) (q (w 0x105445d83230556 0xa6406384830ffa 0x17cc5078be71246 0x64c0d681ab07aa) (w 0x120c0e985990886 0x23b415089110ae2 0xf4c20c84150016 0x12c425784b309de))) (q (q (w 0x85409481788017 0x1ffa05fc1db03be 0x740d040f38046 0xc741468ce9054e) (w 0x5e2094c6d70dce 0x22c2076c0ed01be 0x15b44c44165839e 0xfbc0eb851884ab)) (q (w 0x14d40d68a4a84af 0x4946ed8032835b 0xce0af81630246 0x57e25c825511f5) (w 0x23ea12ac4b716d9 0x23ea14cc4b90d7e 0x22c406084b90af2 0xa6444d861102b2))))) (q (q (q (q (w 0x12e447d802311fa 0x23d214cc4b711c6 0xa6447f81cf02be 0x8400f89bc82bf) (w 0x73e18e86a88043 0x15cc47a8b5311e5 0x9403e88e30ada 0x23f4147847b0326)) (q (w 0x23fc25c88fb0046 0x226c0af88b10532 0x884369407d8506 0xc8c14582e1021e) (w 0x1f40e08107051e 0x1e6c39586a31272 0xa0c44d86110f4a 0x57c45888f7118a))) (q (q (w 0x12e447d802311fa 0x96c63f828e80fb 0x23f40af88b100fa 0x95425c88fb0046) (w 0x88a03ec4b911f6 0x16bc570415f885e 0x2447141c186ce 0x95647a89b50ada)) (q (w 0x10fa150c5b304ad 0x3612155c9bf0012 0xbc0db42cd83a2 0xb6651c8c5285a7) (w 0x205a108c5b30422 0xb7e48987f711ba 0x5e20c1c1831045 0x360098011001a)))) (q (q (q (w 0x9a458d8aaf08f2 0x2aba008c5b3147a 0x69c07540138b76 0x2842fd82c281d7) (w 0x60c2db81db04b2 0x52050c37f0c16 0x1e02034c06900e6 0x32039c1a10db2)) (q (w 0x7b448d41a798ea 0x3d611480f484b3 0x32039c0730e35 0xb0e33981550cc2) (w 0x272172c09f0019 0xb2a173c1cf0446 0x345c11186d90342 0x24e435182211676))) (q (q (w 0x18443d2872b0f36 0x186c0398ce88343 0xb9c06981a1040e 0x4a437b82671742) (w 0x2664463839f047a 0x24e435182210f46 0x18443d2872b0f36 0x168c00640738646)) (q (w 0x8820d0c16f1906 0x24e43d286a30e56 0xf9423d81090f36 0x42630887a50d46) (w 0x1fca133cdb31545 0x91c05d42cb80fa 0x2e5a05dc169010e 0x82c35a42478c0e)))))) (q (q (q (q (q (w 0x1e9438780d70072 0x7605e801d0c22 0x42c6d140bd833a 0x91c0df85b081af) (w 0x181c2868a9d130e 0x42e3398a3d0b66 0x23ca105c50f0019 0x15bc2ba88f50616)) (q (w 0x347c16c8a64848f 0xb6624486730b66 0x7865a989d103c1 0x1fd2173c28b13a5) (w 0xc7458442ed8436 0xbb617688b285df 0xbce1308327118d 0x69a007c25d001d))) (q (q (w 0x3a05bc0b700da 0x32007c8c70442 0x16cc3398a3d0f72 0xa2c5e480f4834f) (w 0xbd6274800c81eb 0x1bc0a481230029 0x31d427e808900ca 0xc5407a40158502)) (q (w 0x202a07acbbb18c6 0x224a17bc89b0482 0xbe644a880b006a 0x1fa2020c0890081) (w 0xcbc3a842f785ee 0x150c00e83e485f7 0x1e9435187eb08f6 0xa441668a3e803b)))) (q (q (q (w 0x1f7a148c5b3167e 0x5ec63a42fd8a86 0x2b1c10e873285ff 0x1fc40048de8843b) (w 0xc260ea8ca08603 0x5a463a82e50171 0x1dc172c2810173 0xc3e23e800c861b)) (q (w 0x2e61408c750172 0xc4639586a30451 0x12c05cc1690171 0x5a670b81170f9a) (w 0x1b244ed87290409 0xc343ec42058d8a 0x1f62186c46708e2 0xb965bf87ed05ca))) (q (q (w 0x17cc2de84350019 0xfca18dc5df0bae 0x15c448843378642 0xcfe004883e867b) (w 0x17cc62e82d30a89 0xb4e33c859717d2 0x32032c06502f1 0x5b40ff86730e22)) (q (w 0x10603b804083ff 0xc6e5f485970635 0x2ca0fbc1f70a99 0x15ac44e40b384d6) (w 0x2fa4311831a84d7 0xebc54683788637 0x33aa1a1c16b028e 0x5fa1a4c4691306))))) (q (q (q (q (w 0x5ac75b808300de 0x4bc057814882ff 0x2be0b580df0246 0x229206fc4611d79) (w 0x5e2049c093025a 0x13ac0064123815e 0xcb4375412d89fa 0x2d3c3cb4149863a)) (q (w 0xd4e1918b8c869f 0x23b2112c2370449 0x28fc5a4435b867a 0xdde1908ba686e7) (w 0xd4e48a83531225 0x3ec4998b170b99 0x2c6ec437b9296 0x14d40ea855c8703))) (q (q (w 0x105423c8e4a8713 0x9a40d68342872b 0x2e941ca80428687 0x1a1c05084f3050a) (w 0xc0c02140a18c16 0xdfc1428ba5024a 0x1b441d5404382d6 0x14bc3ec811f09aa)) (q (w 0x11e42858c250606 0x361a181c7fd01a2 0x241c052816303a6 0x64c0cc83651b4a) (w 0x3440c58a2d0512 0x361a052c32f0ffa 0x1394052808f0702 0x28440e832f0606)))) (q (q (q (w 0x248c13c805f06b6 0x23ec4b780930d0e 0xdfc476815316e6 0x22ec3fe8101114a) (w 0x24e46587fc811f 0x22ea050c48b1615 0x1f62052c09304f2 0xcfc04740a18142)) (q (w 0xeba052c0a51222 0x182c1bf81470086 0xdea0c5c00902d6 0x28b4361831d065a) (w 0x16602c81991322 0x16d42db8e110429 0x2dfc09282350bb2 0x240a2814b02a2))) (q (q (w 0xc7419681fa8333 0x2e345798baf088a 0x31c0cc84d5025a 0x153c15b891700b2) (w 0x24483827902d6 0x28dc40e818b075a 0x248c25d89250c2e 0x29404787fd00c2)) (q (w 0x2a6c05088bb0126 0x249430b8a37103a 0x22ec049808f0976 0x10c05280611246) (w 0x185c51b881d0c16 0x18449184bb124a 0x10e45d8093014a 0x1663438d3d0305))))))) (q (q (q (q (q (q (w 0x10e04780431d4d 0x2442047c1c91bb1 0x10c6fa40a5867e 0x2c23140438ffa) (w 0x24dc4a989288017 0x62e36286c313b6 0x1da41888ce51855 0x32456585d30eea)) (q (w 0x3fc068818b022e 0x2e0c70e40c981ee 0x1c620c5c9250cd6 0x6e454041fb9b16) (w 0x104c3fd870d00aa 0x2e341a480ff09b6 0x2e2181c3230c2e 0x17cc5cf413f827e))) (q (q (w 0xcfe2ae89430be2 0x1b3a1a4cd2912f9 0x361a1adc0d109be 0x281c70685c70206) (w 0x5dc24680a90502 0xeac08b87d90096 0x404452820d0d3a 0x1ff4021881d01a2)) (q (w 0xf7c25e867d09e2 0x23b449180611222 0x361c37c87968153 0xe54136802b0207) (w 0x19f427880a91b5a 0x1ff46fa8923097a 0x10c550881c8057 0x2c08140a98ffa)))) (q (q (q (w 0x37d433e84f1072a 0xf7c015805f0152 0x23b449180611222 0x7fa005c4bd0ffa) (w 0xd42015c4f308b6 0x18b40a2862b0462 0x1c44161410394c6 0x7fe33986090726)) (q (w 0x31c54d8103027d 0x18da081c0430736 0x4fe30b8a2b15be 0x942049c1ff0125) (w 0xf746da8925042e 0x244405481d51116 0x254c4a889290bc6 0x1b0c4ed89371296))) (q (q (w 0x45c41c88a50d8a 0x207406880fb0202 0x2c25e87fd11da 0x2d940af40a98086) (w 0x1eb404e87290452 0x45c36286c913b6 0x112404c409d8646 0x1ac45d880ab015a)) (q (w 0x98c39087271296 0xd741b386ef043e 0x361a04cc61716b2 0x2643ec8103002a) (w 0x1bbc10b817d00fe 0x1a3c34b86ad09e6 0x27406380d30196 0x3fc5ac836706ba))))) (q (q (q (q (w 0x18bc1cd891711ae 0x2a40b681530646 0x4044528617097a 0x5602187fd0016) (w 0x54492850d0125 0x1ff46fa80a9097a 0x24e1ae8cee802b 0x10c1cd82b10029)) (q (w 0x18dc1d38bb0802b 0x339418887b50f82 0x34407b8b590d2e 0xc8c48b88d7103a) (w 0x12f42468055009e 0x5402f896d0502 0x10c30b87fd11da 0x141c567404f8016))) (q (q (w 0x229402780b90176 0xc8c63581011072 0x17c02580430016 0x544b6848d11da) (w 0x1392005c4bd0ffa 0x5dc33683930b46 0x3ec0808839114a 0x24943fe801512da)) (q (w 0x12bc005c4bd0016 0xc8c102401591f6 0x33a2027c93109b6 0x1ae407c40558a76) (w 0x1c8c291842b13c6 0x1bf438189db1332 0xa7c1b3835d16ca 0x24483818b0642)))) (q (q (q (w 0x2c1fb891711ae 0x40445280ff01a2 0x10c40e80fb1072 0x67c49140998ffa) (w 0x34402183210132 0x5600a87fd103a 0x24427184bf05c9 0x10ac29089e30272)) (q (w 0x266439181170a46 0x1bf438189db0d92 0x3fc41c836716ca 0x245c46b8037053e) (w 0x2448380150266 0x1ff402180f70016 0x1dd421d85208133 0x1b0c36589371296))) (q (q (w 0x24bc08b846b08de 0x2a61408b0a813b 0x24bc04e84670fb2 0x3ec41c8a9b0016) (w 0x5446b89170266 0x1844888101114a 0x2b4a04ec7fd1246 0x1a5c3758ce50b5e)) (q (w 0x2a2055c0510d22 0x2ac3ec80a98916 0x3dc005809d01fe 0x2a6c04c8315063e) (w 0x235c48b80fb1072 0x244408088a5002a 0x1ff4021892300c2 0x2448389110ad6)))))) (q (q (q (q (q (w 0x26649180610016 0x2764be8d291195 0x13fc3fe8099124a 0x2c75380151246) (w 0x278c45c827a8133 0x252c4cc87b51762 0x2d9437e87030d46 0x185c1b3835d127e)) (q (w 0x245c46b89250582 0x241c19180ff08a2 0x1ff404c80430012 0x11ac02740ab8016) (w 0xc8c228892f022e 0x1c841f38c1e809f 0x178c2f389eb127e 0x3dc22882a7039e))) (q (q (w 0x24429140ad8646 0x1c0c4ed89990e46 0x14405689108123 0x245c027809119f6) (w 0x2ac22d82e511ae 0xc8c00a80fb1072 0x1ff404c8009120e 0x3252028c0430016)) (q (w 0xa9c028828903aa 0x235c172804f0122 0x404452800b122e 0x20e400a80ab08b6) (w 0x10c04c832301f6 0x10c1cd82b10ffa 0x3392027c00b1d4e 0x1c5a028c39f17a2)))) (q (q (q (w 0x24dc4a589990486 0x32c390872913be 0x96c050409181fe 0x1a5c04883a300a2) (w 0x34c48b88d701fe 0x5454d800b0196 0x1844888101114a 0x1ff40278043124a)) (q (w 0x155c12f87d880a3 0x1bac67282390742 0x3fc04886910d2e 0x235c028831f062a) (w 0x32c06980c7122e 0x244400a804f09fe 0x1ff4021892500c2 0x87a028c7fd1bea))) (q (q (w 0x1fec34b841313be 0x235c05487d901fe 0x114406580d3122e 0x244838617127e) (w 0x31ac41c8a9b0016 0x40445280150646 0x10c49280511246 0x3392048c7fd009e)) (q (w 0xb04048895d15da 0x235c02889230c2e 0x32c0698043122e 0x1ff40278009120e) (w 0x2c75389250016 0x5427f809c80a3 0x24fa048c0510ffa 0x16e42098a7f0c2a))))) (q (q (q (q (w 0x235c6c58797088a 0x15467e4099922e 0xe8c5e8823d0dd6 0x1cac3518939186e) (w 0x11ac29187750ed6 0x1a4404c84290826 0x40407f87fb114a 0x34c48b88d705ca)) (q (w 0x2448384510196 0x24449183230016 0x1ff4027845b0086 0xe6c1588051002a) (w 0x100c50740158086 0x16cc0ea8ca10aba 0x546fa40438c12 0x2e0058ea70ffa))) (q (q (w 0x564ff845d1b89 0x2dea027c9550015 0x30242eb85b70946 0x3764028c9cf0b2e) (w 0x15647685711222 0x2ad2048c4b70015 0x362c52e4099874a 0x258a04ec3870abe)) (q (w 0xd542ab40a187ee 0x244402889068153 0x1dd4351857103ce 0x2b72028c8ed1246) (w 0x2ae1428b7506aa 0xde4112847d1b55 0x1f6408e82850156 0xb3c452805117be)))) (q (q (q (w 0x1474476800b02e2 0x30745bd40519246 0x2e0c5c38d8b046e 0x20e4027808b00a2) (w 0x22ec16788a5021a 0x2c25b89230016 0x1e343dd891880a3 0x12ac17486fb0bd2)) (q (w 0x8b433d40ab87ba 0xcac504819706de 0x11142da8745008a 0x185c145891711ae) (w 0x2f1c11340ad9222 0xd0454440bb87ae 0x3e629a80bb045e 0x5422983a90bb9))) (q (q (w 0x2ac07c85b5015a 0x136c1388577120e 0xa2c48b88d709aa 0x185c086883902e2) (w 0x394238838d014e 0x15c44888bf1103a 0x2294476851d124a 0x11c450d800b059e)) (q (w 0x29e492861711da 0x1e3437e894b1231 0xf7405586fb03ce 0x49c4dc40ab8516) (w 0x8bc0bc8a890136 0x20e400a80ad0176 0x2c072851d021a 0x235c48b86170156)))))))) (q (q (q (q (q (q (q (w 0x14d445288ed124a 0x2641bc40ab9222 0x2640558dd88133 0x137c40e80e5015e) (w 0x5c426a84d709b6 0x29c3ec810d1072 0xb3c45288ed0ae2 0x214c4a040a78016)) (q (w 0x1c3c351894b143a 0x29c31c87b50f56 0x245c46b89250c2e 0xb3c452810f020e) (w 0x4c19940a78016 0x116c138879715fa 0x135426f881d01ca 0x4e5c3867502e2))) (q (q (w 0x241c30a89f103cd 0xcf433a81c91a3e 0x20e405383870026 0x2c16788a5021a) (w 0x14445d804f11da 0x24440a381988027 0x39413889070ad6 0x135426f881d0012)) (q (w 0x29e317800b02e2 0x4dc50e8853047d 0x1ed43d586a31296 0x245c30b80a70c72) (w 0x29e00582cf114a 0x29c492809d0149 0x22940868839020e 0x144009800b059e)))) (q (q (q (w 0x152009c04f1176 0x2c45d89550116 0x1e5c0468032809f 0x2af422285131c22) (w 0x249448b88d706ae 0x7c200405182a2 0x65c15483dd08d2 0x1a8c39e89c300ae)) (q (w 0x1f043de81c3038a 0x1444998a09020e 0x235c26a84d709b6 0xc7430b828b122e) (w 0x20740728145065a 0x23b4189800b065e 0x249428e810d1072 0x147c4c08918803f))) (q (q (w 0x852028c4710ae2 0x26404380630052 0x5c0bc80510fb2 0x113c377878f0d2e) (w 0x5c428e891711ae 0xa649288ed01ca 0x15658b870b09f1 0x144c70883790065)) (q (w 0x52c0928029088a 0x51428e812f02a2 0x1a5c00b817101ca 0xa646b89170dde) (w 0x27c0a0837902b5 0x1f641428b4f010e 0xa4096844500a2 0x43c02a844f0f1e))))) (q (q (q (q (w 0xcb440e801f020e 0x248c30b832f063a 0x43441c8171009e 0x245c4aa82cf114a) (w 0x4c18988bb0016 0x28fa009c92511da 0x16fc4e186670472 0x244200fc607088a)) (q (w 0x4c06086dd011e 0x24445d800b11da 0xa64ce83768027 0x11b406a861d16a9) (w 0xa419b8b5913be 0x41c1b1832106ee 0x28bc5ef4029821e 0xa8c28084008067))) (q (q (w 0xf7c61586fd0e72 0x2634514404f86c6 0x1df42bd40518516 0x13c02881cb0dc6) (w 0xf6429c80250326 0x119c24b84a90786 0x383405c824f0106 0x1dc05482390166)) (q (w 0x1f6414085570082 0x41c1b181130066 0x248c07284ff021e 0x23b4014881d02ce) (w 0x43441c88d7122e 0x2c49280130a3a 0x28a412f8b448067 0x1cac3878c2b0742)))) (q (q (q (w 0x1f645ef87750ed2 0x4bc0a280690172 0xcc189831f062a 0x39427f810f06c6) (w 0xa440e81671246 0x20e446b891711da 0x2c4928013021a 0x4c15b839b03ca)) (q (w 0x10c2019c00b096e 0xa2c1b180330646 0x2494009800b0226 0x2294141800a8067) (w 0x252027c0330083 0x56c5fc84cd0362 0x39c46c809b02c6 0x13a028c16f01b6))) (q (q (w 0x104a02ac8ed0ae2 0x76446786b91726 0x2a9a02bc7210ed2 0x442034cbdf1336) (w 0x178c1f082a7019a 0xe1448c89db095a 0x1b0432087870e46 0x174c35c8b930dda)) (q (w 0x24dc5368321119e 0x372a03bc0571296 0x311c483408b8872 0xf8425685770922) (w 0xaf435180170116 0x8dc0998051126e 0x96c1cf83571d7e 0x1dc3ba872b0746)))))) (q (q (q (q (q (w 0x44c019805700aa 0x1f640b788d7122e 0x23b4027832100d2 0x248c0058a6d1072) (w 0x249428e801317e2 0x22e0ef8d0a80af 0x12a40958a891bb1 0x5e424c829b018a)) (q (w 0x3afc11b80570116 0x2fc4491813300a2 0x541d1825b1222 0x1dd4395839f06ae) (w 0x245c089805500ee 0x5bc01988a511ae 0x13c19080690fb2 0x4c536883911da))) (q (q (w 0x14628e800b124a 0x23845448a7b02f1 0x18c2cb8c090a6a 0x54028807900da) (w 0x1dd4395839f06ae 0x1a43ec816f00ee 0x248c02a89110c16 0xc845368bf11072)) (q (w 0x2c089891711ae 0x23b401988a5124a 0x146009804f0a3a 0xf6c00a8b7d0959) (w 0x384a02ac94b126e 0x2014096405780da 0x9fc63a834e80db 0x2c072862d02fa)))) (q (q (q (w 0x22e1c7827280ef 0x1da046c4ff0aad 0x4c1cd851d00da 0x26c09289b880db) (w 0x21c46c8d5b042a 0x22c046806d0106 0x1f140728a9b00ae 0xdc03488390fb2)) (q (w 0xcc45289250016 0x4c027851d11da 0x1aca01bc051103a 0x1742388bdf04ca) (w 0x19240a887d900fe 0x99420d405d82ce 0xc1c1df407788e2 0x12a450784990f42))) (q (q (w 0x2fc664807907b2 0x52c0a88087036e 0x1f640bd808501c6 0x182c02e883900ee) (w 0x23b401988a5124a 0x39427f8313009e 0x4c01b83231246 0xcf40058051103a)) (q (w 0x2c05088ed009e 0x1e5c18289e88067 0x1f442f78c49042a 0x18844be8b991966) (w 0xde3358c1d1706 0x3122027c9670275 0x135411b8a3106ae 0x19ac5c18d8b006e))))) (q (q (q (q (w 0x1a8c17086d2806f 0x41c08782bb0432 0x28c448e822b0eea 0xdc49184df1746) (w 0xc84019891711ae 0x14600988a50516 0x41c1af81971355 0x28c4115861b0eea)) (q (w 0x248c26f8cc11746 0x245c4528051006e 0x14600983210066 0x17604b85cf14e5) (w 0x186c11e8261040d 0x137c6608a31123a 0xadc14180371246 0x2c48b815300a2))) (q (q (w 0x4c19080330ca2 0x137c3788a32806f 0x19742dc823680a3 0x1de33586211732) (w 0xdc41c810d0081 0x9840cb80d68083 0x193c48e822b020a 0x85203cc32109be)) (q (w 0x32343e88537144e 0x29e411b87a10b76 0x188430484571b8e 0x28c203fcb830cd6) (w 0x1dc1ab803d09aa 0x10403c892300fe 0x20e408688a50c12 0x245c46b8321006e)))) (q (q (q (w 0x20e201bc0130066 0x13fc5c181fb021a 0x41c087819a8083 0x1dd435183e5143a) (w 0x44c22d830d0a46 0x207447680330016 0x43441c8323006e 0x10449181e50026)) (q (w 0x22940198037103a 0xd22020c0130736 0xa0c020407989fe 0x22403640838016) (w 0x1a43ec81a100ae 0x2c0b383931536 0x1e4491832311da 0xcc01b881d0082))) (q (q (w 0x9ba034c0130106 0xa944e98d17032e 0x1cac3518937073e 0x1b619187750ed2) (w 0x24dc4ed8ce104dd 0x2e4c39087230e8a 0x11440368405142e 0xfe4256406d8646)) (q (w 0x10142918721126e 0xf744e140878646 0xe8c256825d04c2 0x1dd43b4872b126e) (w 0xa3449d84db010e 0x114403685e30bce 0xc8c04180691072 0x245c46b80791246))))))) (q (q (q (q (q (q (w 0x207447680130066 0x4e0488041006e 0xf45a589ed046d 0x182403b807f0716) (w 0x2c00981348067 0x11e41088c348017 0x14340ff40138a12 0x423981a2806f)) (q (w 0x1060cb81a4807b 0x1fa2034c4b91001 0x12dc3ff406d935e 0x247407f809280ef) (w 0x15c444f40799462 0x12c4005407f9132 0x21e25a88e68107 0xbba045c51b0a41))) (q (q (w 0x1ac0bc408d89ae 0x2a245bc406b80ea 0x25c1c98663001a 0x5cc44940758ce2) (w 0x2c13b81010016 0x2460a1895e811f 0x3042032c06f00c9 0x1be54485b914be)) (q (w 0x9b42b4831b1139 0x32440584ff1b5a 0x2284000889f112a 0x291c44d800b011e) (w 0x16e417a40938016 0x2e0c30089a50f6e 0x2546dd87a8812b 0x229c04988a91706)))) (q (q (q (w 0x291a049c1010016 0x227c44a84510606 0xc8c00588a10002 0x6e40b44099811e) (w 0xf1a04ec8a1112a 0x34c38681150e62 0x202c3d4845b013a 0x196407f805109b6)) (q (w 0x12d444c83df152e 0x24c19180991152 0x40444d889f1142 0x2c0008895011e) (w 0x20e00582770106 0x24e005800108e5 0x291c1ef8a970605 0x225408088a11136))) (q (q (w 0x20c33c86831506 0x2134049808f0016 0x20e00580830ce2 0x20a047c001010d) (w 0x2a041c00b04ee 0x15c4041403d807a 0x23d201ec03d0127 0x23c00540998962)) (q (w 0x2264004826a813b 0x20c01e809d0202 0x15ac00488f2807b 0x2d7204ec4b111c6) (w 0x242a04fc00d1512 0x22d2050c8f10012 0x2c000803d05a2 0xc842198c9a814b))))) (q (q (q (q (w 0xb4c10740a781a2 0x19e427f8dad0412 0x243405280a7102e 0x2c0008083119a) (w 0x1a5c4ef8118814f 0x1fec07b80a98826 0xc8c26d84d70082 0x3fc053891306a6)) (q (w 0x243446686510106 0x264052800b0002 0x4043800b0002 0xd3416940878016) (w 0x2c33c84ff11aa 0x24c04340a78b2e 0x2b605887948157 0x24459856b0105))) (q (q (w 0x2ac0a188af010e 0x10403c40af8016 0x1e619080f70866 0x12d447280a71021) (w 0x19ea053c00b0106 0xf9c20981950b5a 0x136c3fd86970dde 0x3dc07f836706ba)) (q (w 0xb045c684510082 0x2a2059c8ef0646 0x3dc07f84db0ff6 0xc8c5c684510082) (w 0x21c2b580a68083 0x20c05780790156 0x1e40f880b280f3 0x2ac04380830082)))) (q (q (q (w 0x15ac4644041815e 0x23a203cc8c10012 0x20c03c8041096a 0x27400580ab010e) (w 0x2c04180870156 0x20c2b880a48083 0x21e596800c80f3 0x1e600580790121)) (q (w 0x205c063812d141d 0x244c0c9835b169a 0x27c5448b8303a6 0xe4c3318097001a) (w 0x24543388079007a 0x2c00089010082 0x24407d88348123 0x2c000808300be))) (q (q (w 0x20c2b880830aee 0x2c000809880bf 0xe2a02fc09300be 0x2460aa85b91472) (w 0x23c041856b0141 0x106005804100be 0x24e068875b0c61 0x23c06380750499)) (q (w 0x20c0498811025a 0x198c0068b8311de 0x19c425a80970726 0x17c005803d0082) (w 0x224043824c80eb 0x1d40268ab7090e 0x23bc0498811025a 0x198c00684291706)))))) (q (q (q (q (q (w 0x23c0418393012e 0x12d446088e900f2 0x2c01e80410ce2 0x44c25a833b00be) (w 0x20a01ec00b00be 0x2c02f808f013a 0x2c0d1803d807a 0x13601e89a28083)) (q (w 0xa2c153819b1439 0x9b418d85a680bf 0x12e43ef84ff1b5a 0x17a03ac03d0016) (w 0x1bf403a87ff0646 0xa46158107021e 0x200413b87e906c6 0x2c0c784b90ff2))) (q (q (w 0xa601e804d0082 0x2c33c803d02c1 0x43c37e805e80eb 0xc8c1b18c2b020e) (w 0x1c01e83df00a2 0x2c034803d0016 0x104026802900ea 0x1e0058277007a)) (q (w 0xa625c82770fd1 0xf400585710345 0x1fda003c0070083 0x1a94105404d8ae2) (w 0x2e0c04a810d0fc2 0x1a60058671007a 0x2e42c7806f03ed 0x17843e186370502)))) (q (q (q (w 0x26643da892917be 0x1bf438186a3126e 0x1fd4083810f00be 0x1443ef845b0ad2) (w 0xa403487ff0646 0x19c425c81a307be 0x2c01e80071346 0x12e401e802916ee)) (q (w 0x1fd2003c0410016 0x23ba014c7f10012 0x1c4b2404180ee 0x2c01e82eb007a) (w 0x2e1fb80ce800f 0x227201ec0231225 0xa9a034c89f180e 0xbe4003406f8eaa))) (q (q (w 0xd601a800680eb 0x229a03bc573000d 0x7544a4402d805a 0xf408088a700f3) (w 0x8c00386110f32 0xe245414083800e 0x249c30385b3115a 0x20c00383f7007a)) (q (w 0x1c2bc80070046 0x21e63b89188107 0x88a044c7891231 0x73402c40938ae6) (w 0x24a02cc6870bba 0x1cac05886a30706 0x10bc3cc894b0f4a 0x1e6c49c861717ae))))) (q (q (q (q (w 0x1c191827d0c22 0x13ac0bf8122812f 0x14640eb81f30172 0x16ac3e68357002a) (w 0x2ec40b58bdf1266 0xbdc44d88931052 0x20c1fb8101113e 0x26643cc894b0ca2)) (q (w 0x26600386110f46 0xe0c0e785cd1265 0x1e6c49c87a50d46 0x1c30887991296) (w 0x120c1a0800c813b 0x1641a1848d08f2 0x31c068880b09e6 0x9a4343862f000e))) (q (q (w 0x16458b809c80b3 0x227c45088931052 0x20c07d80990202 0x1c30887991296) (w 0x2662c08bb080b3 0x24ca005c00b000d 0x1e644a58bb10dfe 0x2a7c30580070c22)) (q (w 0x16415b8279116a 0x16600385790106 0x7b444a803f1135 0x18443cd89390736) (w 0x85c6da409d800e 0x296672809f83aa 0xfc57788f51062 0x24e41cd81ed19e6)))) (q (q (q (w 0x1844080809d0f36 0x884672403f800e 0xd7404b8aef013b 0x1e94351872b19e6) (w 0x1e6c49c839b03da 0x183c61380070c22 0x1660418059000e 0x22fc08082791151)) (q (w 0x29e19f8308812f 0x9e40c182df113d 0x22d460e8269070e 0x2c085850d0ce6) (w 0x164041862f012e 0x1c30887a50d46 0x9e40808828812f 0x25e07d80971056))) (q (q (w 0xd4286802b102d 0x2a648a88cd106a 0x1c30782b705e1 0xb1a055c0970736) (w 0x1dc407406580ca 0x2a0406580ff13d6 0x1f7402d8e171866 0x2ac4548a9b00ca)) (q (w 0x20f400280351042 0x1a8c365872b11be 0x2c05483230f4a 0x1e6c49c839b03da) (w 0x16404b80830c22 0x92c0784005800e 0x15741cb85f30d76 0x40441481d50712))))))))) (q (q (q (q (q (q (q (q (w 0x16cc339810b147a 0x2c05480050c0e 0xe6c0f680590c5e 0x18443cd8939012e) (w 0x15e407d80070106 0x8c4534005800e 0x16601188bc8017 0x16e196837d00dd)) (q (w 0x16003856d0009 0x17a425580870801 0xc21380210036 0xa2c4e681cf0dd6) (w 0x1e8c39f894b0f36 0x1a8c09481070f0e 0x1e9430b8799026e 0x1002001c0070c22))) (q (q (w 0x84c63b80210032 0x214c48c86eb0656 0x1cfc4a587a50d46 0x18443cc81370f46) (w 0x1e1c0018617000e 0x185c2b981370252 0x19bc3ff87f9031e 0x18443cc87a50d46)) (q (w 0xe0038005132e 0x44233852302c9 0x1fac13486751636 0x1fdc30887a31332) (w 0xa00cc007000a 0x265c00c880118f2 0x1433787ff000e 0x1f8404f80928007)))) (q (q (q (w 0x2c43f4835d085e 0x33cc13e8ce315c6 0x1ffc19187f702b2 0x1e9439580050cde) (w 0x1e644a5879b1272 0x6600380030c22 0x743f0810b0fe5 0x1ffc3fb87f9021a)) (q (w 0xc308839b0cde 0x1c00280191002 0x75407080a68037 0x2c62010c5b30c0e) (w 0x1fd46a382910a22 0x6c3f0819d042e 0x843f4810d08f6 0xc00c88010c0e))) (q (q (w 0x1c3fb866f0ffe 0x33a2001c00507ee 0x12b2002c36b0072 0xa00cc6170d16) (w 0xbd2001c0070ada 0x2440f0401b89f6 0x19cc58c84790896 0x1c2bc80028043)) (q (w 0xe603d80b88007 0xae2032cc23000d 0x1a03bcc310b7e 0x3b4021402d805a) (w 0x7546e882a1025a 0xf4080802c8087 0xf2016c0070046 0x1a03dc00700c2))))) (q (q (q (q (w 0xf42e0802d057e 0xb603d80070006 0x311201ec023000d 0xadc44a831f062a) (w 0x311203dc28b1792 0xe7c50e821906b2 0x1cac07a807b118e 0xadc44a86a30d96)) (q (w 0x1e94387828b1792 0x23ba03dc0070c22 0xb42a789bf0012 0xb601e8003000e) (w 0xa140fe8b0102f1 0x73c16b408382ea 0x8b40468130810f 0x2ec4499833513c6))) (q (q (w 0x310c04c80fb162e 0x24dc3cd89390c2e 0x1e8c4cc87991296 0x236003802d0c22) (w 0xe6c0f6806505a9 0x18443cd8939011a 0x227a032c007005a 0x23608088b504f2)) (q (w 0x1c17b82791019 0x1dc2af800c8123 0x22a4449838708b6 0x10c13c88be8127) (w 0x9e441440938126 0x12f404880931056 0x183c28e82410202 0xb4032808d000e)))) (q (q (q (w 0x7b413c88a0811b 0x23607d808c8123 0x233403980ff0401 0xe6c0f687a31332) (w 0x24e41108323118e 0x1e9439586a30f36 0x24e08080070c22 0x75454d806b0049)) (q (w 0x96410883d1152 0x26642918467179d 0x231c12d86110f46 0x3204bc0070646) (w 0x9204fc07708b6 0x163c25e8093012e 0x81c67488f90326 0x8f407d825b0202))) (q (q (w 0x30dc0f688c70442 0x24e4046839b0646 0x1e943cd872b0d46 0x147430780650c22) (w 0x96003802d0482 0x20cc40a848b0105 0x12645980490fae 0x159c03940658012)) (q (w 0x52426b827c80e7 0x34c38686910826 0x24cc19a8101010e 0x2c5c16a80fb01ee) (w 0x3fc6218ceb0132 0x24e43d286a30c2e 0x1e644a589370f36 0x1c30887a31332)))))) (q (q (q (q (q (w 0x21e26d89d88107 0x18643a180f70241 0x364417408d8926 0x19603288af1022) (w 0x8cc133806f0626 0x1e943518241010e 0x1c308879b1272 0xaa2037c4d709b6)) (q (w 0x148c2f3846b0492 0x1bc29040939256 0x24c04185670142 0x266455180ff01ee) (w 0x1a8c3cc89370f46 0x1be00386110f4a 0x24e43d286a300b5 0x194050405b8f36))) (q (q (w 0x184402d806e80cb 0x62452c406f800e 0x19618980648127 0x18443d189990125) (w 0x572037c00700de 0x178423583b500ca 0x24ac07f85230bce 0x1a8c120856700de)) (q (w 0x1e6449b89390f4a 0x1e6c04187a31332 0x22aa032c0070c22 0xb4032889504f2) (w 0x24e404880250006 0x40400386110f36 0x1ca032c0fb005a 0x24e41cd81ed00f6)))) (q (q (q (w 0x19400386110f36 0x9601680250106 0x19645882791135 0x1be45781851131) (w 0x1c0808065095e 0xfa2032c0250006 0x104424984ad01fe 0x29203dc4e100e7)) (q (w 0x20bc44c8cf315de 0x7b425788e71182 0x24e40808c6b0736 0x1c19186110f36) (w 0x1cdc3b2807a8123 0x244013805b089e 0xe6c0f689370d46 0x1cac3cc894b0162))) (q (q (w 0x24e4671842f0f4a 0xc8c13e86110f36 0x31ac01f407b800e 0x1084128403f8646) (w 0xfc02d82a70bce 0x185c49b86a3118a 0x18443d287991296 0xb1201fc0070646)) (q (w 0x23340c98aa30096 0xd4342807504b6 0x1ec09980d114ea 0x1a8c3958101007e) (w 0x1e6c49c81ed0f4a 0xfe003839b0c22 0x239c478810b105d 0x263a025c0fb095e))))) (q (q (q (q (w 0x23fc01a88130086 0x12c47a88e3118a 0x1e6c49c81ed007e 0x194003839b0c22) (w 0xd6001802d004a 0x2304577809d1265 0x1e94351872b095e 0x1e641cd81ed1296)) (q (w 0x1c308879b1272 0x16c2b38222807f 0x252c0e086a3004e 0x338c21787990f4a) (w 0x9f4308879b1272 0x1f52013c0070646 0x2bbc25f821f0072 0x238c4628831027e))) (q (q (w 0x9c068803f1026 0x1cac1918c6b029a 0x24e40f687990f4a 0x1c1cd86110f36) (w 0x2044286802a804f 0x3ec25788f1105e 0xdc44c402b81a2 0x12bc478882f1022)) (q (w 0xdc2b380a2806f 0x1a8c01583e501f6 0x95400386110f4a 0xc01a854f004e) (w 0xb40328025000e 0x1c0048de0804b 0xae2ba8006804f 0x3fc02d83230159)))) (q (q (q (w 0x252c3d286a30e56 0x1bc00386110f32 0x230447480070202 0x2bbc08c4035895e) (w 0x1c30887a50e56 0x22bc0c282b2806f 0x1c3078035006e 0x9425788c111d2)) (q (w 0x1ca01ac003005a 0xcd4044822d0e5a 0x2c5c5d8808313c6 0x24dc3cd89390c2e) (w 0x1e8c4cc87991296 0x9c01bc0070c22 0x18443cc89371886 0xdc4714027800e))) (q (q (w 0x24dc01a8c43004e 0x1c00186110f32 0x92013c025005a 0x8456240358056) (w 0x12bc478803511ca 0x1c01380250006 0x1cac464800e806f 0x1e6c49c87a50d46)) (q (w 0x2419180070c22 0x3e012802d0056 0xae2c386290319 0x1244c88e2d0125) (w 0xd447988c90482 0x94016800f0012 0x1e8c4cc87a50d96 0x3e01b80070c22))))))) (q (q (q (q (q (q (w 0xc4c40c802b0565 0x3f448f81c7070e 0x15fc47b883703da 0xb4317860f001e) (w 0x1e6c49c8027004a 0x3ec01b80070c22 0xdc003860f097a 0x1fc425787f2801f)) (q (w 0x4ba012c003001e 0x1354189897502d6 0x5c28f817900be 0x1fac370869718ee) (w 0x319c08788530302 0x1e43f48c69020e 0x2ec432b85ab04ae 0x252c4cc87df162e))) (q (q (w 0x1e643d182fb0d46 0x185c01286110f4a 0x1fc400387f9031e 0x1843ff854f0006) (w 0x10c17e4025801e 0x18425787f30ffe 0x9e00780030fe2 0x1fe43f58d690039)) (q (w 0x18443d286a3001e 0x30b200ec28b000e 0x2e042af8d1f0c4e 0x1fa400e867504d2) (w 0x12bc3f98611004e 0x1ffc01288010052 0x3c3f8800700c2 0x3c01d401d8006)))) (q (q (q (w 0x3c00e87f7000e 0x3c00180070602 0xa007c4b70007 0xc00ec07d0966) (w 0x9e1418002804b 0x4e3398013034d 0x85451f84990539 0x274416680eb077a)) (q (w 0x9c45486071a1a 0x151a015c535035a 0x1542c7851903de 0x2ec43e28ce30b56) (w 0x2c5ef832313e6 0x80c03c88291132 0x63c29a802b0ca2 0x252c28e80030226))) (q (q (w 0x9643d189990f32 0x94308879b1272 0x21fc003839b0046 0xc25b8027000e) (w 0x44c0c881088057 0xa42016c0070006 0x2c6407584591a8e 0x20ec01ac6071a1a)) (q (w 0x43429c802d124e 0x1c01180250056 0xf9405e802c806f 0xc089847b0322) (w 0x9430887a50d46 0x96401b88ad000e 0x1844011879b1272 0xb601580070736))))) (q (q (q (q (w 0x44c15281e3054d 0xe4401640378006 0xae007802b000e 0xb6145810f006d) (w 0x1c30887a50d46 0x20ac01a8bd2806f 0xac45f8007021a 0x3e00780030182)) (q (w 0xe6001802b132a 0x9c45481c910fd 0x12dc0078039000e 0x63c425400f8006) (w 0x1e8c4cc80030226 0x214c63c8b25162e 0x1c30887991296 0x8c00188bd1326))) (q (q (w 0xa012c007004a 0x3c01280278182 0x44c01589970056 0xc8c01b400f8006) (w 0x3c1a280070322 0x8c007843f000e 0x9c001801d000e 0x29ba00ec003096e)) (q (w 0x1c00780030506 0x12cc03e400f803a 0xc25b800e803b 0x44c00281ce801f) (w 0x21400640058006 0x19541b94025828a 0x11f40ed845908ba 0x16cc58c8b531a1a)))) (q (q (q (w 0x111400c86e0804f 0x182c2ad859507b6 0x15bc1b8836d135e 0x1e6c49c87a50d46) (w 0x12dc5638535126e 0x252c5d885ab162e 0xf402086110f32 0x44c00780070af2)) (q (w 0x9407c40198006 0xc4c639844509aa 0xdc4c982230dc2 0x22640ac82e7000a) (w 0x1e94351870f0ade 0x252c58b8bb1158e 0x1e8c4cc83350f32 0x15940b380e50c2e))) (q (q (w 0x24e44f988110032 0xf402086110f36 0x15e425b81130aea 0x160018007001e) (w 0x1430580150ab5 0xd5c00c856502ce 0x27cc49985ab1022 0x24e428e86511762)) (q (w 0x18443cc894b0f36 0x44c2bc803d0082 0xc25b8ac70a6a 0x2262002c00f000e) (w 0x1f4c0bd8027005a 0xc8c2a18aa71022 0x1424081c91326 0x1a8c39584b7158e)))))) (q (q (q (q (q (w 0xf402086110f4a 0x44c00780070af2 0x3c0038b050006 0xe001801d0006) (w 0x12dc5634005851e 0xc1a58c4a800f 0xc01182e2801f 0x17ac2db8ca2802b)) (q (w 0xd2c5b4816701ba 0x66001800f09fe 0x1dd4370872b0579 0x14842228325062e) (w 0x135400d8a3101de 0x1142f08e0e804f 0x26dc5ac85b70e42 0xd8c1898339174e))) (q (q (w 0xc5c717402b8006 0x85426e84d9064a 0x18945118b590f2e 0xac32686150c46) (w 0xf4c00c881d004e 0x14d42be8cc91812 0x44c0c789111072 0x53c08683630b2e)) (q (w 0xc00289630d3e 0xc185833c8033 0x258c25c8019114a 0x2cbc41c4019800a) (w 0x229419c801b021a 0xb243358ae7191a 0xc00c84b9124a 0x214445d4019803a)))) (q (q (q (w 0x86c17180150032 0xc2c15540158006 0x543ff81010016 0xc0d740198006) (w 0x660118018803b 0x2dca013c5390051 0x10b2015c0150012 0x134c54484790b7a)) (q (w 0x363434085f50c46 0x23ec27885970cfa 0xc00c89230056 0xae00182ac8033) (w 0x24643402d8032 0xde01680190002 0x27d409e869f0fd5 0x43fb85390052))) (q (q (w 0x6400a80030056 0x8ec22f801a8073 0x165c5738c8d012a 0xe440086690c02) (w 0x5601b8019002a 0x10f43d7857108e5 0xb400180010012 0x1faa00ac019002a)) (q (w 0x5400287fd18d2 0x264a00cc003035e 0x1cba00dc8bb0af2 0xbfc0d8402d8006) (w 0x28946c781271c1a 0x109201bc16f1376 0x91201cc003036a 0x163c09289f711a6))))) (q (q (q (q (w 0xfc42ea85a9008a 0x9423e85c301be 0x194428e8689056e 0x119c5e240258c5e) (w 0x38340f483c30a32 0xe742a485b703ba 0x9418982af068e 0x5432882b7006e)) (q (w 0x5bc25b88ed06c6 0xe40bc809b0a6a 0xc074802d00ae 0x1a7c5d18911103a) (w 0x1c3c49c873d1332 0x23b441c87d90e56 0x1f043dd87bd0f7e 0x43462d8c6910b2))) (q (q (w 0x6e00d8015096e 0x6400d84b30531 0x14e42bc80288037 0x6400d87fd004b) (w 0xc10d80248037 0x6400d821b0ffa 0xbfc18740198006 0xb40bc80630366)) (q (w 0x59c07484c1016e 0x206a00dc00308b6 0x3434718801f07b6 0xd5c5d08b190afa) (w 0x2b1c10e83270632 0x6c3e98aa718b2 0x266449b87a50e56 0x204422d88e90f46)))) (q (q (q (w 0x159415b88950a86 0x86c25b88af021a 0xc00a86110f32 0x15e400c80050902) (w 0x84563401b800a 0x1f42bc8481096e 0x6e00280190036 0x116422e811b02c5)) (q (w 0x244468681e11632 0x249447682b70ae2 0x6c25b810d1072 0x191a00dc019000a) (w 0x4343f083f7006a 0x1ff400c8801004e 0x6c01340198036 0x6400d87fd0af2))) (q (q (w 0x7445d40198202 0x7e0048ac68037 0x86001828700d9 0x2c5c26b856d0459) (w 0x2ec419a85211726 0x1e644a5879b1272 0x9630b87a31332 0x191a013c00313ad)) (q (w 0xfdc01387e90616 0x1b2010c0030042 0x9e00c80210af2 0xa4001830b000d) (w 0x842bc80210a72 0x29ba003c019004e 0x225401288a9006a 0x2444c80fb1052)))))))) (q (q (q (q (q (w 0x1c44d80150c22 0x2444c40078032 0x6400380218af2 0xc4c4a182b4800f) (w 0x85467181d10b6e 0x227c03480eb0b1e 0x2d414a80150a72 0x224a012c0030356)) (q (w 0x338c0128ae9035e 0x1a4009858f1152 0x12bc44c856d14de 0x6ac308879b1272) (w 0x5400c862f0a72 0x640108003000e 0x4e0018286800f 0xc003830b003e))) (q (q (w 0x6414388a4800f 0x23b42b88003000e 0x229418589110012 0x1e00180070032) (w 0x259200ac003055a 0x430784b9009a 0x660808015000e 0x227c00a800902ad)) (q (w 0x2600380010032 0xc004843d000d 0x2663480f2800f 0x56033807102f1) (w 0xd8200cc0030279 0xc15a401f8006 0x9600180b48043 0xa4a013c003052d)))) (q (q (q (w 0xc1a540298006 0xd600182da805b 0x10f201bc003068d 0xc21b40398006) (w 0xf6001848e8077 0x184a01fc00309a1 0xc01840418006 0x10e00183c48063)) (q (w 0x192a022c00304e9 0xc14a40498006 0x136001821a8097 0xbb202ac0030351) (w 0xc12340578006 0x182402e8b7e8007 0x1c4bb405b8726 0x15e2ba805680bb))) (q (q (w 0x1401a80090ff9 0x143fe40098202 0x17e009800a806b 0x17c030c0131149) (w 0x22e4549405f8012 0x1e8c49c894b1332 0x159c308879b0f32 0x1c30b8893113a)) (q (w 0x18402f80090026 0x1fd2004c02b0012 0x17e00084b9030e 0x8c48384b716c5) (w 0x10c01187fd000e 0xadc0fc40618012 0x305c3a240638226 0x248a032c42b0116))))) (q (q (w 0x20fa033c00703ea 0x2472034c0070046 0x1be13083250866 0x1c61b3835d0dd5) (w 0x30042ce8c2f0185 0xbc022800f141e 0x13fc30581bb1092 0x1c014802d0042)) (w 0x5f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1008906929965891625),(2,1253416),(3,229),(4,105561639886888),(5,100063880618038),(6,14631420108),(7,139105000063133),(8,9445881510652963987496),(9,1499176),(10,110510717673609),(12,2040001),(13,136347495432232),(14,1581096),(15,1581239),(16,103366039732372),(17,2072697),(18,1286293),(19,1466515),(20,1499315),(21,2039848),(22,16980091037),(23,626467482760900534865381982249),(24,7231862353554092130437),(25,1148557009844887672),(26,136347495235608),(27,12685000861),(28,2039991),(29,125351036895272),(30,1261715),(31,990907380232937606),(32,1148513574035120285),(33,16912449560),(35,110513133387848),(36,140204712976543),(37,102815344337044),(38,1581209),(39,13023815680191956729868),(40,563003284433412125),(42,11074052136),(43,1026887239789256728),(44,105561438756928),(45,77078171526856005146370168),(46,123153423269961),(47,16711974936),(48,9150449821515703394328),(49,1116998264395472921),(50,479164098119815092072890604603860003790866),(51,138555109113897),(52,139104864755753),(53,110510717607976),(54,100060390408216),(55,2576128492270977033090784217505817),(56,14610393321809119797292),(59,9408879922918737821855),(63,1035937877672247337),(67,123315045764145496264917058),(70,8377333402272623313291436095668249),(71,16710942792),(76,210015244755051),(79,77077544315039501354524829),(150,14832746653),(188,9798992004),(199,548888),(222,16710893640),(223,12483698728),(232,127005338427432),(245,4259921471596003737765284261537266373740576812),(247,11208532008),(282,138554371768461),(294,1026930673116053545),(297,126459138613289),(336,1148544912062472232),(350,1441221704109383721),(357,15033171992),(364,1148544913673625790),(366,9408879922918737567889),(377,563016478237237289),(408,20937491029981659904123799625613516830),(410,14021110831815758454861),(434,1040435979809603719),(442,982999349021063507869763346457),(473,84627611602420354080899078),(510,1117016410699898921),(515,1261030437598470149),(551,1842030525603495980),(557,140202430685341),(613,125357815267352),(630,1139540462795194525),(665,74961665948359411211894932),(673,207266331238429),(680,2576175538225075449395465035399212),(689,126459139006505),(713,4612140932571649646633),(720,8117504253867792375965),(799,1117002666804568165),(840,1787965337157812228),(843,1823994134176776196),(848,3449175),(859,1026926276277510208),(867,3449113),(868,3514649),(869,3547417),(870,3318043),(874,119860794826885),(879,105563317338167),(884,1787965337627574276),(885,1783483730447679532),(917,3547457),(921,125357748330537),(957,3416421),(1063,125354594213991),(1087,1026930678418055222),(1125,136351656640537),(1141,1026944422313402422),(1166,436899745752383536),(1177,210015244755006),(1178,1144039659946360953),(1179,3383639),(1180,3416445),(1183,563017030409396301),(1189,3383679),(1198,4612235513111626752041),(1202,8053653528),(1208,572025876515250217),(1221,10268442696),(1225,105563384512576),(1228,3514721),(1249,262470492037476332793191841836),(1263,176480139878479),(1266,210015244476478),(1323,314470321470415540720478142508),(1337,9408947493956786569375),(1342,100066161770521),(1357,100615985537171),(1396,9297978754048064987190),(1401,572025878663102526),(1418,1711436584052072507),(1419,210015244754991),(1428,1143983582638546985),(1452,572024227247931452),(1455,4686022469615054446621),(1457,1117002666804551721),(1464,1117019159478968361),(1480,1026906485067948060),(1496,210015244755054),(1505,1026930676404789272),(1511,1148547662855405744),(1547,119996218070693340279676946),(1559,1108012517094449353),(1569,2801731),(1616,140203236311206),(1632,563017030140698653),(1650,14905541226988472623148),(1746,1040432131183337631),(1768,127007486189734),(1772,1117018059967111209),(1783,1144039658134380585),(1831,1026907584579575838),(1839,1026920778719215657),(1852,126459139653753),(1858,123158792175712),(1869,8523301086194899755143),(1873,136354542321736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2730340 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x17d461785330019 0x167c276800f0be6 0x182c01684ff005e 0xb630f8b5e801f) (w 0x1b1c4cc89e500c9 0x1c9439489df1296 0xb437582bd0e42 0x1bc038806f01ee)) (q (w 0xb648b88d706ea 0x44c034800f1221 0x8c016881d004a 0x19c01188a5097a) (w 0x16445d400f8226 0x240308063001e 0x2c5c17981ea801f 0x266419a87991296))) (q (q (w 0x1e6c49c86170f46 0x252c016c0990c22 0xbe0c786110f32 0x1c483857712c9) (w 0x15d445d402f805e 0x2401780459166 0xb2017c007001e 0x1e6449b894b1886)) (q (w 0xecc29e402d8c22 0x1a4425680530bca 0x3dc29184470326 0x270c01086eb01fe) (w 0x1b2c3bd86a11332 0x135c18983190c66 0x1f043dd87bd0f7e 0x24fc4998af316b2)))) (q (q (q (w 0x1da2029c61712ba 0x295c2a88521011a 0x3fc00b86e880b3 0x164488836502f2) (w 0x257449f88d71762 0x330408088a50052 0x1660038617120e 0x1f640bc8e9b1221)) (q (w 0x21c23580170ad6 0x3dc29085230d2e 0x1643df899901fe 0x1bac22786cd1536) (w 0xda41ae8ce51072 0x245c46b805306ae 0x404452802912ba 0x241c660881d004a))) (q (q (w 0x2d8c00383f70c2e 0x1c016890712e2 0x3c004802f008a 0x1c02f800f800e) (w 0x401c807e802f 0x2400b84b50202 0x2c4524009801e 0x3e00e80088017)) (q (w 0x1341cd80570ff9 0x404003800f0012 0x1c00f8e5e802f 0x3e0048017001e) (w 0x5c007801f1149 0x2600480190012 0x1c48380231211 0x23cc2b481bc801f))))) (q (q (q (q (w 0xb2a00bc00111ea 0x4a00cc0090202 0x2400c889b0006 0x1c00480168033) (w 0x26004801911f6 0x1c3fa80178966 0x1c01d40198202 0x2400c84af0e66)) (q (w 0x12c40044019800e 0x660038019120e 0x262c00384af1785 0x64004851d0ae6) (w 0xb400b87fc805b 0x2408088ea802f 0xb600b8013000e 0x232a017c5691d45))) (q (q (w 0x5e00b802d0026 0x5a016c0190aea 0x24016801907fa 0xd2004c0090962) (w 0x213c48340178056 0x40400387f5000e 0x159c00cc007113a 0xb425b87fc805b)) (q (w 0xe625782ca806b 0x6401680350c7d 0x4c01688a50202 0x2449a88008033) (w 0x244548101000e 0x3744096803e805b 0xdc01040359942 0x126401a81ef03a2)))) (q (q (q (w 0x861508025004e 0xc40df8235179d 0x1541e786d50096 0xa84010806b02f2) (w 0x116c010c007004a 0x1fdc011810d0fc2 0x6400287df000a 0x18442a18038804b)) (q (w 0x1b40118043004a 0x2f0a012c02d07ee 0x160038025000a 0x29f422d80490041) (w 0x226c1ab82d88043 0x202c5748543073e 0x40444f800b0042 0x18443d2872b0032))) (q (q (w 0x2e002802d0046 0x2c43f81010009 0x40400b8005800e 0xac0098005114a) (w 0x1400e88be800b 0x144c9400b8012 0x7400288930dbe 0x1c00286b6802f)) (q (w 0x6402684bc8033 0x1400d83f70a3a 0x4473c401b802e 0x2c33a83f700ba) (w 0x6c00b8019000e 0x440178910802f 0x241c45d88fb0cea 0x6c0058005002e)))))) (q (q (q (q (w 0x160158013000e 0x1c00280091bdd 0x462b580048017 0x4e00384cb11c9) (w 0x4c4b285750009 0x242c0058b288027 0x2e0038009000a 0x1c00281011cbd)) (q (w 0x665c88004802f 0x5e02380170025 0x143078575001d 0x4c07d8e4e801f) (w 0x168200dc007000a 0x10409683c908fe 0xa46d28077013e 0x6c2b1801d8726))) (q (q (w 0x6e00380050016 0x184400785430031 0xc00380170036 0x248a001c005002e) (w 0x4a007c4b50066 0x745b8401981f6 0x1c00284b5120e 0x2c25a80191072)) (q (w 0x14132891c8033 0x10341ed80508037 0xb74539800d0792 0x47c027401d8b66) (w 0x10a401e85210102 0x74539800d002a 0x4448885b305ba 0x305c355801b0fb2)))) (q (q (q (w 0x20e42c988d701ee 0x241c26f832901f6 0x1c0028407096a 0xe8c198839e801b) (w 0x1b2449c8729162a 0xe4c02d800d0d8a 0xca42c980fb1072 0x241c00c881d09be)) (q (w 0x182415b84b5122e 0x14005800f0026 0x5c00180070012 0x12d400f88ba8013) (w 0x2c0048e848017 0x1ccc001c0170006 0x23a004c005000e 0xc00488ed049a))) (q (q (w 0x12bc001c007000a 0x12c439988ec8013 0x1c00280030012 0x262bc80048007) (w 0x400382530009 0x1c6ec80048003 0x180090002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h11 h16 h28 h43 h44 h47 h52 h58 h59 h64 h81 h92 h106 h107 h108 h120 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3939,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1052 21),(R Z1840 u44 44),(R u121 Z3026 121)⟩,⟨⟨(R Z270 u5 5),Z4038,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1226 120),Z2050,Z3306⟩,⟨⟨(R u43 (R u11 Z522 11) 43),Z4141,(R u43 (R u11 Z522 11) 43),(R u43 (R u11 Z522 11) 43)⟩,(R u85 Z1475 85),Z2375,Z3566⟩,⟨Z818,Z1586,(R u37 (R u21 Z2716 21) 37),Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),(R u101 Z1896 101),(R u121 Z3132 121)⟩,⟨⟨Z343,Z4059,Z343,Z343⟩,Z1288,(R u108 (R u106 Z2147 106) 108),Z3337⟩,⟨⟨(R Z639 u5 5),Z4161,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1512,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3614⟩,⟨Z906,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u120 Z2795 120),Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1141 21),(R u101 Z1941 101),Z3198⟩,⟨⟨(R u65 Z440 65),Z4079,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1372 92),(R u37 Z2281 37),Z3425⟩,⟨Z706,Z1540,Z2577,Z3661⟩,⟨Z936,(R u101 (R u65 Z1704 65) 101),Z2850,Z3886⟩⟩,⟨⟨⟨Z164,Z4019,Z164,Z164⟩,Z1193,(R u101 Z1999 101),Z3260⟩,⟨⟨(R u106 Z495 106),Z4102,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u92 Z1435 92),(R Z2351 u42 42),Z3505⟩,⟨Z774,Z1559,(R Z2644 u116 116),Z3742⟩,⟨(R Z983 u81 81),(R u43 Z1774 43),(R u57 Z2924 57),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u108 Z1855 108),(R u121 Z3038 121)⟩,⟨⟨Z288,Z4044,Z288,Z288⟩,Z1235,(R u120 Z2054 120),Z3313⟩,⟨⟨(R u11 Z529 11),Z4146,(R u11 Z529 11),(R u11 Z529 11)⟩,(R u85 Z1487 85),Z2416,Z3574⟩,⟨Z828,Z1591,(R u101 (R u85 Z2742 85) 101),Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3965,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),Z1905,(R u121 Z3144 121)⟩,⟨⟨Z372,Z4064,Z372,Z372⟩,(R (R Z1312 u28 28) u58 58),(R (R u106 Z2168 106) u122 122),Z3352⟩,⟨Z650,Z1516,(R u108 Z2466 108),Z3618⟩,⟨Z923,(R u92 Z1639 92),Z2804,Z3868⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3990,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1154,(R u37 Z1961 37),(R Z3206 u122 122)⟩,⟨⟨Z460,Z4087,Z460,Z460⟩,(R u92 Z1423 92),(R u101 Z2311 101),Z3437⟩,⟨Z719,Z1544,(R (R Z2591 u116 116) u122 122),Z3668⟩,⟨Z954,(R u106 Z1749 106),(R u120 Z2887 120),Z3900⟩⟩,⟨⟨⟨Z175,Z4025,Z175,Z175⟩,Z1213,Z2016,Z3291⟩,⟨⟨(R u106 Z501 106),Z4108,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u92 Z1439 92),(R u106 Z2361 106),Z3519⟩,⟨Z805,Z1563,(R u52 Z2650 52),Z3758⟩,⟨(R u52 Z1008 52),Z1788,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3949,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),(R u37 Z1879 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4049,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1256,Z2064,Z3321⟩,⟨⟨(R u11 Z533 11),Z4151,(R u11 Z533 11),(R u11 Z533 11)⟩,Z1496,Z2428,Z3601⟩,⟨(R u21 (R u1 Z849 1) 21),Z1597,Z2770,Z3830⟩⟩,⟨⟨⟨Z87,Z3972,Z87,Z87⟩,(R u85 Z1110 85),(R u101 Z1932 101),Z3168⟩,⟨⟨Z392,Z4070,Z392,Z392⟩,(R u92 Z1328 92),(R u108 (R u106 Z2261 106) 108),Z3395⟩,⟨(R Z670 u69 69),Z1524,Z2488,Z3641⟩,⟨Z927,Z1659,(R Z2829 u56 56),Z3876⟩⟩,⟨⟨⟨Z152,Z4003,Z152,Z152⟩,(R u85 Z1167 85),(R Z1983 u47 47),Z3211⟩,⟨⟨Z471,Z4091,Z471,Z471⟩,(R u92 Z1427 92),(R u101 Z2322 101),Z3452⟩,⟨Z723,Z1548,(R u52 Z2600 52),Z3689⟩,⟨Z969,Z1754,(R u120 Z2899 120),Z3905⟩⟩,⟨⟨⟨Z180,Z4029,Z180,Z180⟩,(R u120 Z1217 120),Z2029,(R u120 Z3295 120)⟩,⟨⟨(R u106 Z505 106),Z4113,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u92 Z1443 92),(R u106 Z2367 106),Z3525⟩,⟨Z809,Z1572,(R u52 Z2657 52),Z3762⟩,⟨(R u92 Z1020 92),Z1810,(R u121 Z2938 121),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R u57 Z3111 57)⟩,⟨⟨(R Z326 u5 5),Z4053,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u121 Z1274 121),(R u121 (R u106 Z2100 106) 121),Z3327⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4157,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,Z1504,(R Z2433 u107 107),Z3610⟩,⟨Z898,Z1601,(R u120 Z2791 120),Z3858⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3978,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1129,(R u101 Z1937 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z404,Z4074,Z404,Z404⟩,(R u11 Z1353 11),(R u108 (R u106 Z2265 106) 108),Z3417⟩,⟨(R Z694 u16 16),Z1533,Z2541,Z3652⟩,⟨(R Z931 u81 81),(R u37 (R u1 Z1678 1) 37),(R u120 Z2840 120),Z3881⟩⟩,⟨⟨⟨Z158,Z4013,Z158,Z158⟩,Z1180,(R u101 Z1995 101),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z484 u42 42),Z4098,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u92 Z1431 92),Z2333,Z3491⟩,⟨Z754,Z1554,Z2639,Z3719⟩,⟨Z979,Z1761,(R u120 (R Z2908 u116 116) 120),Z3915⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,(R u120 Z1221 120),(R u120 Z2045 120),(R u120 Z3301 120)⟩,⟨⟨(R u11 Z518 11),Z4136,(R u11 Z518 11),(R u11 Z518 11)⟩,Z1447,Z2371,Z3547⟩,⟨Z813,Z1582,(R u52 Z2667 52),Z3773⟩,⟨(R Z1038 u116 116),(R u52 Z1824 52),(R u121 Z2942 121),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3940,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1053 21),(R u108 Z1846 108),(R u121 Z3027 121)⟩,⟨⟨Z284,Z4041,Z284,Z284⟩,(R u120 Z1227 120),(R u120 Z2051 120),(R u120 Z3307 120)⟩,⟨⟨(R u11 Z524 11),Z4142,(R u11 Z524 11),(R u11 Z524 11)⟩,(R u85 Z1478 85),Z2379,Z3569⟩,⟨Z819,Z1587,(R u37 (R u21 Z2719 21) 37),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3961,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),(R u101 Z1898 101),(R u121 Z3137 121)⟩,⟨⟨Z346,Z4060,Z346,Z346⟩,(R Z1309 u28 28),(R u108 (R u106 Z2154 106) 108),Z3339⟩,⟨⟨Z645,Z4165,Z645,Z645⟩,Z1513,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3615⟩,⟨Z920,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2796,Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3985,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),Z1957,Z3200⟩,⟨⟨(R u65 Z449 65),Z4080,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1393 u75 75),(R Z2299 u47 47),Z3432⟩,⟨Z714,Z1541,Z2586,Z3663⟩,⟨Z941,Z1712,Z2851,Z3895⟩⟩,⟨⟨⟨Z172,Z4020,Z172,Z172⟩,Z1196,(R u101 Z2000 101),Z3261⟩,⟨⟨Z496,Z4105,Z496,Z496⟩,(R u92 Z1436 92),(R Z2354 u42 42),Z3506⟩,⟨(R Z775 u75 75),Z1560,(R Z2645 u116 116),Z3746⟩,⟨(R Z985 u81 81),(R u43 Z1782 43),(R u57 Z2925 57),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u108 Z1862 108),(R u121 Z3040 121)⟩,⟨⟨Z290,Z4045,Z290,Z290⟩,(R u57 Z1239 57),(R u120 Z2056 120),Z3317⟩,⟨⟨(R u43 (R u11 Z530 11) 43),Z4147,(R u43 (R u11 Z530 11) 43),(R u43 (R u11 Z530 11) 43)⟩,(R u85 Z1488 85),Z2417,Z3575⟩,⟨(R u21 (R u1 Z836 1) 21),Z1592,(R u101 (R u85 Z2745 85) 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3966,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u37 Z1907 37),(R u121 Z3150 121)⟩,⟨⟨(R Z374 u16 16),Z4065,(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R Z1314 u28 28) u58 58),(R u43 (R u11 Z2185 11) 43),Z3375⟩,⟨Z657,Z1517,(R u108 Z2467 108),Z3619⟩,⟨Z924,(R u92 Z1643 92),Z2806,Z3873⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,(R u85 Z1156 85),(R u37 Z1970 37),(R Z3207 u122 122)⟩,⟨⟨Z462,Z4088,Z462,Z462⟩,(R u92 Z1424 92),(R u101 Z2313 101),Z3439⟩,⟨Z720,Z1545,(R Z2592 u122 122),Z3670⟩,⟨Z959,Z1750,(R u120 Z2888 120),Z3901⟩⟩,⟨⟨⟨Z177,Z4026,Z177,Z177⟩,Z1214,Z2020,(R u120 Z3292 120)⟩,⟨⟨Z502,Z4109,Z502,Z502⟩,(R u92 Z1440 92),(R u106 Z2362 106),Z3521⟩,⟨Z806,Z1566,(R u52 Z2651 52),Z3759⟩,⟨(R Z1010 u28 28),Z1797,(R u121 Z2935 121),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1073 85),(R u37 (R Z1888 u5 5) 37),(R u108 (R u92 Z3097 92) 108)⟩,⟨⟨(R Z297 u69 69),Z4050,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1265 121),(R u57 (R u43 Z2076 43) 57),Z3322⟩,⟨⟨Z565,Z4152,Z565,Z565⟩,Z1500,(R Z2429 u107 107),Z3606⟩,⟨Z883,Z1598,Z2771,Z3833⟩⟩,⟨⟨⟨Z88,Z3973,Z88,Z88⟩,(R u85 Z1111 85),(R u101 Z1933 101),Z3178⟩,⟨⟨Z400,Z4071,Z400,Z400⟩,Z1331,(R u108 (R u106 Z2262 106) 108),Z3399⟩,⟨Z671,Z1529,Z2511,Z3645⟩,⟨Z928,(R u37 (R u1 Z1666 1) 37),(R u120 Z2837 120),Z3878⟩⟩,⟨⟨⟨Z155,Z4005,Z155,Z155⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z473,Z4092,Z473,Z473⟩,(R u92 Z1428 92),Z2325,Z3460⟩,⟨Z724,Z1549,(R u52 Z2601 52),Z3694⟩,⟨Z970,(R u106 Z1755 106),(R u120 Z2901 120),Z3906⟩⟩,⟨⟨⟨Z181,Z4031,Z181,Z181⟩,(R u120 Z1218 120),(R Z2034 u56 56),(R u120 Z3298 120)⟩,⟨⟨Z506,Z4133,Z506,Z506⟩,(R u92 Z1444 92),(R u106 Z2368 106),Z3540⟩,⟨Z810,Z1574,(R u52 Z2661 52),Z3763⟩,⟨(R u92 Z1023 92),(R Z1813 u107 107),(R u121 Z2939 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),(R u101 Z1892 101),(R u57 Z3112 57)⟩,⟨⟨Z331,Z4056,Z331,Z331⟩,(R u121 Z1277 121),(R u121 Z2109 121),Z3328⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4158,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,Z1506,(R Z2434 u107 107),Z3611⟩,⟨Z900,Z1606,(R u120 Z2792 120),Z3859⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3979,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u21 Z1130 21),(R u101 Z1938 101),(R Z3183 u58 58)⟩,⟨⟨Z405,Z4076,Z405,Z405⟩,(R u11 Z1358 11),(R u108 Z2266 108),Z3418⟩,⟨(R Z695 u16 16),Z1536,(R u52 Z2554 52),Z3653⟩,⟨(R Z932 u81 81),(R u101 (R u65 Z1692 65) 101),(R u120 Z2841 120),Z3882⟩⟩,⟨⟨⟨Z159,Z4015,Z159,Z159⟩,Z1182,(R u101 Z1996 101),Z3247⟩,⟨⟨(R u106 Z489 106),Z4099,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u92 Z1432 92),Z2343,Z3495⟩,⟨(R Z771 u75 75),Z1556,(R Z2641 u116 116),Z3722⟩,⟨Z980,Z1765,(R u120 Z2909 120),Z3916⟩⟩,⟨⟨⟨Z186,Z4035,Z186,Z186⟩,Z1222,Z2046,Z3303⟩,⟨⟨(R u43 (R u11 Z519 11) 43),Z4138,(R u43 (R u11 Z519 11) 43),(R u43 (R u11 Z519 11) 43)⟩,(R u21 Z1449 21),(R u106 Z2372 106),Z3560⟩,⟨Z814,Z1583,(R (R u52 Z2669 52) u56 56),Z3776⟩,⟨(R u21 Z1044 21),Z1825,(R u121 Z2943 121),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3941,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1057 21),(R u108 Z1849 108),(R u121 Z3029 121)⟩,⟨⟨Z286,Z4042,Z286,Z286⟩,(R u120 Z1228 120),Z2052,(R u120 Z3308 120)⟩,⟨⟨(R u43 (R u11 Z525 11) 43),Z4143,(R u43 (R u11 Z525 11) 43),(R u43 (R u11 Z525 11) 43)⟩,(R u85 Z1481 85),Z2411,Z3570⟩,⟨Z822,Z1588,(R u37 (R u21 Z2720 21) 37),Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),(R u101 Z1901 101),(R u121 Z3138 121)⟩,⟨⟨(R Z349 u69 69),Z4062,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1310 u28 28) u58 58),(R u108 (R u106 Z2156 106) 108),Z3341⟩,⟨⟨Z647,Z4166,Z647,Z647⟩,Z1514,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3616⟩,⟨Z921,(R u92 Z1633 92),Z2797,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3987,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1143 21),Z1958,Z3204⟩,⟨⟨(R Z455 u75 75),Z4085,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u92 Z1421 92),(R u101 Z2304 101),Z3433⟩,⟨Z717,Z1542,(R (R Z2588 u116 116) u122 122),Z3665⟩,⟨Z944,(R Z1734 u42 42),Z2852,Z3896⟩⟩,⟨⟨⟨Z173,Z4021,Z173,Z173⟩,Z1199,Z2009,Z3262⟩,⟨⟨(R u106 Z498 106),Z4106,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u92 Z1437 92),(R u106 Z2356 106),Z3515⟩,⟨(R Z776 u75 75),Z1561,Z2646,Z3749⟩,⟨Z989,(R u43 Z1783 43),(R u57 Z2926 57),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3946,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R Z1867 u116 116),(R Z3050 u107 107)⟩,⟨⟨Z291,Z4047,Z291,Z291⟩,(R u57 Z1242 57),(R u120 Z2057 120),Z3318⟩,⟨⟨(R u43 (R u11 Z531 11) 43),Z4148,(R u43 (R u11 Z531 11) 43),(R u43 (R u11 Z531 11) 43)⟩,(R u85 Z1490 85),Z2418,Z3578⟩,⟨(R u21 (R u1 Z842 1) 21),Z1595,(R u101 (R u85 Z2746 85) 101),Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3968,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R u37 Z1908 37),Z3155⟩,⟨⟨(R Z379 u16 16),Z4066,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u92 Z1316 92),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3384⟩,⟨Z660,Z1518,(R u108 Z2473 108),Z3620⟩,⟨Z925,(R u92 Z1645 92),Z2823,Z3874⟩⟩,⟨⟨⟨Z147,Z3999,Z147,Z147⟩,(R u85 Z1157 85),(R u37 Z1971 37),(R Z3209 u122 122)⟩,⟨⟨Z465,Z4089,Z465,Z465⟩,(R u92 Z1425 92),(R u101 Z2317 101),Z3447⟩,⟨Z721,Z1546,(R (R Z2593 u116 116) u122 122),Z3680⟩,⟨Z962,(R u106 Z1752 106),(R u120 Z2889 120),Z3902⟩⟩,⟨⟨⟨Z178,Z4027,Z178,Z178⟩,(R u120 Z1215 120),Z2022,Z3293⟩,⟨⟨(R u106 Z503 106),Z4111,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u92 Z1441 92),Z2365,Z3522⟩,⟨Z807,Z1569,(R u52 Z2655 52),Z3760⟩,⟨Z1016,Z1798,(R u121 Z2936 121),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3953,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1889 101),Z3105⟩,⟨⟨(R Z298 u69 69),Z4051,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1268 121),(R u57 (R u43 Z2080 43) 57),Z3323⟩,⟨⟨(R u11 Z567 11),Z4153,(R u11 Z567 11),(R u11 Z567 11)⟩,Z1501,(R Z2430 u107 107),Z3608⟩,⟨Z894,Z1599,(R Z2776 u56 56),Z3835⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3974,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z401,Z4072,Z401,Z401⟩,(R Z1339 u122 122),(R u108 (R u106 Z2263 106) 108),Z3412⟩,⟨Z678,Z1530,(R u121 Z2516 121),Z3649⟩,⟨Z929,(R u37 (R u1 Z1672 1) 37),(R u120 Z2838 120),Z3879⟩⟩,⟨⟨⟨Z156,Z4006,Z156,Z156⟩,(R u85 Z1170 85),(R u101 Z1986 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z476,Z4093,Z476,Z476⟩,(R u92 Z1429 92),Z2329,Z3488⟩,⟨(R (R Z748 u16 16) u47 47),Z1552,Z2613,Z3716⟩,⟨Z971,(R u106 Z1756 106),(R u120 (R Z2906 u116 116) 120),Z3909⟩⟩,⟨⟨⟨Z183,Z4032,Z183,Z183⟩,Z1219,(R u120 Z2043 120),(R u120 Z3299 120)⟩,⟨⟨(R u11 Z515 11),Z4134,(R u11 Z515 11),(R u11 Z515 11)⟩,(R u92 Z1445 92),Z2369,Z3545⟩,⟨Z811,Z1579,(R u52 Z2662 52),Z3764⟩,⟨(R u92 Z1026 92),(R Z1817 u107 107),(R u121 Z2940 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3958,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R u57 Z3117 57)⟩,⟨⟨Z334,Z4057,Z334,Z334⟩,(R u121 Z1280 121),(R u108 (R u106 Z2144 106) 108),Z3331⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4159,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,Z1507,Z2435,Z3612⟩,⟨Z901,(R (R Z1628 u28 28) u64 64),(R u120 Z2793 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3980,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),(R u101 Z1939 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4077,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R (R Z1363 u28 28) u59 59),(R u108 (R Z2274 u107 107) 108),Z3420⟩,⟨Z702,Z1538,(R Z2566 u58 58),Z3654⟩,⟨(R Z933 u81 81),(R u101 (R u65 Z1698 65) 101),(R u120 Z2842 120),Z3883⟩⟩,⟨⟨⟨Z160,Z4017,Z160,Z160⟩,Z1187,(R u101 Z1997 101),Z3258⟩,⟨⟨Z491,Z4100,Z491,Z491⟩,(R u92 Z1433 92),Z2344,Z3500⟩,⟨(R Z772 u75 75),Z1557,(R Z2642 u116 116),Z3733⟩,⟨Z981,(R u43 Z1770 43),(R u120 (R Z2910 u116 116) 120),Z3917⟩⟩,⟨⟨⟨Z187,Z4036,Z187,Z187⟩,(R u120 Z1223 120),(R u120 Z2047 120),(R u120 Z3304 120)⟩,⟨⟨(R u11 Z520 11),Z4139,(R u11 Z520 11),(R u11 Z520 11)⟩,(R u21 Z1455 21),(R u106 Z2373 106),Z3563⟩,⟨Z816,Z1584,Z2700,Z3800⟩,⟨(R u21 Z1045 21),(R u52 Z1828 52),(R u121 Z2944 121),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),Z1851,(R u121 Z3036 121)⟩,⟨⟨Z287,Z4043,Z287,Z287⟩,Z1229,(R u120 Z2053 120),(R u120 Z3310 120)⟩,⟨⟨(R u43 (R u11 Z528 11) 43),Z4145,(R u43 (R u11 Z528 11) 43),(R u43 (R u11 Z528 11) 43)⟩,(R u85 Z1484 85),Z2412,Z3572⟩,⟨Z823,Z1589,(R u101 (R u85 Z2736 85) 101),Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3964,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1105 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121)⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,(R (R Z1311 u28 28) u58 58),(R u108 (R u106 Z2158 106) 108),Z3351⟩,⟨⟨Z648,Z4167,Z648,Z648⟩,Z1515,(R u108 Z2462 108),Z3617⟩,⟨Z922,(R u92 Z1637 92),Z2799,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3989,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),(R u37 Z1959 37),(R Z3205 u122 122)⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,(R u92 Z1422 92),(R u101 Z2310 101),Z3434⟩,⟨Z718,Z1543,(R (R Z2589 u116 116) u122 122),Z3666⟩,⟨Z945,(R Z1737 u42 42),Z2858,Z3897⟩⟩,⟨⟨⟨Z174,Z4022,Z174,Z174⟩,(R Z1205 u56 56),Z2011,Z3263⟩,⟨⟨(R u106 Z500 106),Z4107,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u92 Z1438 92),Z2358,Z3517⟩,⟨Z804,Z1562,(R u52 Z2649 52),Z3756⟩,⟨Z990,(R u43 Z1785 43),(R u57 Z2928 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u37 Z1878 37),Z3052⟩,⟨⟨Z293,Z4048,Z293,Z293⟩,(R u57 Z1245 57),Z2059,Z3319⟩,⟨⟨(R u43 (R u11 Z532 11) 43),Z4149,(R u43 (R u11 Z532 11) 43),(R u43 (R u11 Z532 11) 43)⟩,(R u85 Z1493 85),Z2424,Z3579⟩,⟨(R u21 (R u1 Z847 1) 21),Z1596,Z2753,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3969,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R u37 Z1913 37),Z3158⟩,⟨⟨Z391,Z4067,Z391,Z391⟩,(R u92 Z1325 92),(R u108 (R u106 Z2260 106) 108),Z3385⟩,⟨(R Z669 u69 69),Z1519,Z2485,Z3632⟩,⟨Z926,Z1656,Z2824,Z3875⟩⟩,⟨⟨⟨Z150,Z4001,Z150,Z150⟩,(R u85 Z1166 85),(R u37 Z1974 37),(R Z3210 u122 122)⟩,⟨⟨Z470,Z4090,Z470,Z470⟩,(R u92 Z1426 92),(R u101 Z2320 101),Z3451⟩,⟨Z722,Z1547,Z2594,Z3684⟩,⟨Z967,(R u106 Z1753 106),(R u120 Z2893 120),Z3903⟩⟩,⟨⟨⟨Z179,Z4028,Z179,Z179⟩,Z1216,Z2026,Z3294⟩,⟨⟨(R u106 Z504 106),Z4112,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u92 Z1442 92),(R u106 Z2366 106),Z3524⟩,⟨Z808,Z1571,(R u52 Z2656 52),Z3761⟩,⟨(R u92 Z1017 92),Z1801,(R u121 Z2937 121),Z3927⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,Z1076,(R u101 Z1890 101),(R u57 Z3106 57)⟩,⟨⟨(R Z321 u5 5),Z4052,(R Z321 u5 5),(R Z321 u5 5)⟩,(R u121 Z1271 121),(R u121 (R u106 Z2096 106) 121),Z3325⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4156,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1503,(R Z2431 u107 107),Z3609⟩,⟨Z897,Z1600,(R u120 Z2790 120),Z3854⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3975,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,Z1128,(R u101 Z1936 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z403,Z4073,Z403,Z403⟩,Z1341,(R u108 (R u106 Z2264 106) 108),Z3415⟩,⟨Z690,Z1532,(R Z2537 u81 81),Z3651⟩,⟨(R Z930 u81 81),(R u37 (R u1 Z1677 1) 37),(R u120 Z2839 120),Z3880⟩⟩,⟨⟨⟨Z157,Z4011,Z157,Z157⟩,(R u85 Z1171 85),(R u101 Z1987 101),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z481 u42 42),Z4097,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u92 Z1430 92),Z2332,Z3489⟩,⟨Z753,Z1553,Z2636,Z3718⟩,⟨Z972,(R u106 Z1758 106),(R u120 (R Z2907 u116 116) 120),Z3910⟩⟩,⟨⟨⟨Z184,Z4033,Z184,Z184⟩,Z1220,Z2044,Z3300⟩,⟨⟨(R u43 (R u11 Z516 11) 43),Z4135,(R u43 (R u11 Z516 11) 43),(R u43 (R u11 Z516 11) 43)⟩,(R u92 Z1446 92),Z2370,Z3546⟩,⟨Z812,Z1580,(R u52 Z2663 52),Z3769⟩,⟨(R u92 Z1029 92),Z1818,(R u121 Z2941 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R u57 Z3118 57)⟩,⟨⟨Z335,Z4058,Z335,Z335⟩,(R Z1282 u81 81),(R u108 (R u106 Z2145 106) 108),Z3333⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,Z1511,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3613⟩,⟨Z903,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u120 Z2794 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),(R u101 Z1940 101),Z3193⟩,⟨⟨(R u65 Z437 65),Z4078,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1369 92),Z2276,Z3424⟩,⟨Z705,Z1539,Z2574,Z3658⟩,⟨(R Z934 u81 81),(R u101 (R u65 Z1703 65) 101),Z2849,Z3885⟩⟩,⟨⟨⟨Z161,Z4018,Z161,Z161⟩,Z1190,(R u101 Z1998 101),Z3259⟩,⟨⟨(R u106 Z492 106),Z4101,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u92 Z1434 92),Z2345,Z3501⟩,⟨(R Z773 u75 75),Z1558,(R Z2643 u116 116),Z3737⟩,⟨Z982,(R u43 Z1773 43),(R u120 (R Z2911 u116 116) 120),Z3918⟩⟩,⟨⟨⟨Z247,Z4037,Z247,Z247⟩,(R u120 Z1224 120),(R u120 Z2049 120),(R u120 Z3305 120)⟩,⟨⟨(R u43 (R u11 Z521 11) 43),Z4140,(R u43 (R u11 Z521 11) 43),(R u43 (R u11 Z521 11) 43)⟩,(R u21 Z1458 21),(R u106 Z2374 106),Z3564⟩,⟨Z817,Z1585,(R u37 (R u21 Z2710 21) 37),Z3810⟩,⟨(R u21 Z1046 21),(R u52 Z1837 52),(R (R u121 Z2945 121) u122 122),Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
