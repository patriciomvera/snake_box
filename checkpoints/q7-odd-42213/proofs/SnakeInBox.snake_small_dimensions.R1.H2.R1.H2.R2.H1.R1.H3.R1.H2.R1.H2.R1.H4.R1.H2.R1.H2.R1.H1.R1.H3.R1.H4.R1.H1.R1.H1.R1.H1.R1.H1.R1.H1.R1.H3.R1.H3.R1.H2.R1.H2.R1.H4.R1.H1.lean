import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139653010145376) (lf 155653) (lf 155653)) (lf 1433647) (lf 712787) (lf 1148555360443678942)) (node (lf 1187857) (lf 170428463464486) (lf 140202833862875) (lf 3342663)) (node (lf 102265051635858) (lf 8523358271) (lf 136904835915945) (lf 3449251)) (node (lf 3154452519) (lf 7047012421) (lf 2007251) (lf 13087604776))) (node (node (node (lf 4630683653) (lf 17046683755) (lf 4630683653) (lf 4630683653)) (lf 8781505959783715618958) (lf 122610110881943) (lf 3514795)) (node (lf 7748434236364146507923) (lf 8254890043) (lf 1013431976446263456) (lf 3473749)) (node (lf 10551960982613844508686) (lf 35738221944865) (lf 13429788191944845393964) (lf 117657408552976)) (node (lf 26940786663461) (lf 1794253) (lf 16980549861) (lf 126455917625396))) (node (node (lf 79187223900077411688054791) (lf 106114751733905) (lf 14698569883) (lf 3457321)) (node (lf 810733704834072708) (lf 68723839311917) (lf 9003074085041039229124) (lf 3473761)) (node (lf 12953329809) (lf 581699) (lf 17114718439) (lf 10469859356)) (node (lf 8560118005452542083208) (lf 15906480269) (lf 9187586568371679461560) (lf 139650862661696))) (node (node (lf 9731907717) (lf 33538661720085) (lf 1826911) (lf 3408183)) (node (lf 12416458889) (lf 139101174472877) (lf 9076870068535266394310) (lf 3342697)) (node (lf 55528088969221) (lf 112163408068740) (lf 130857723298000) (lf 15033720928)) (node (lf 1417261) (lf 13893165199) (lf 8389615725) (lf 17046683715)))) (node (node (node (node (lf 1335429) (lf 16644866148) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 5839151123) (lf 1148553160883421374)) (node (lf 7674638256168252850312) (lf 1396149972701069334) (lf 140202699612375) (lf 3457353)) (node (lf 1286173) (lf 516143) (lf 16712016041) (lf 3391869)) (node (lf 56627600613383) (lf 7047094281) (lf 2023635) (lf 126455112319016))) (node (node (node (lf 11074117765) (lf 139654889193596) (lf 11074117765) (lf 11074117765)) (lf 35737416572945) (lf 9076798002144061571222) (lf 3522835)) (node (lf 3556941843) (lf 12685107355) (lf 123709555343520) (lf 3408215)) (node (lf 6509830173) (lf 1441187619047604256) (lf 16980484301) (lf 138548129792016)) (node (lf 10920940888539839889416) (lf 1925327) (lf 16712130791) (lf 138550545711156))) (node (node (lf 11208351879) (lf 7084346957107568115856) (lf 8389402715) (lf 3244331)) (node (lf 188423) (lf 95509714830349899919622172) (lf 9003074083391570215076) (lf 3375461)) (node (lf 319523) (lf 1630403) (lf 17114718383) (lf 139648446742556)) (node (lf 483373) (lf 6376005711) (lf 8523849851) (lf 15033983072))) (node (node (lf 86321394720901) (lf 11363464594523139899412) (lf 69825498701911) (lf 3522871)) (node (lf 828750302433935496) (lf 139100905971869) (lf 9076870068535266164902) (lf 3342701)) (node (lf 88255274378863047984037892) (lf 6912860231) (lf 130857454665904) (lf 15436374118)) (node (lf 4094009381) (lf 6510223439) (lf 1139548161054703804) (lf 126458199326806)))) (node (node (node (node (lf 1597575) (lf 15772467302) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 565269) (lf 3227907)) (node (lf 1812127763) (lf 12416622761) (lf 1144036915530088654) (lf 3195211)) (node (lf 103914386186389) (lf 140200686117051) (lf 1007723) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 1477237857080344584) (lf 2056371) (lf 138549740404776))) (node (node (lf 7231862348606289805445) (lf 106114751783057) (lf 136904298930391) (lf 3440927)) (node (lf 3556941829) (lf 9224227824150620029082) (lf 8634112179769926238370) (lf 3539287)) (node (lf 35736342732817) (lf 106115691323553) (lf 139104127590573) (lf 92369446043676)) (node (lf 92919941079177) (lf 663629) (lf 16577781975) (lf 117660629778496))) (node (node (lf 13356032135) (lf 3557187603) (lf 1024097) (lf 3178801)) (node (lf 14429642899) (lf 139101174472891) (lf 61029808136231) (lf 3539301)) (node (lf 1368227) (lf 630853) (lf 16040960233) (lf 12080930868)) (node (lf 1417379) (lf 7449862223) (lf 114248139091603012690067514) (lf 15436636262))) (node (node (lf 112710479093893) (lf 103915996881045) (lf 8523620447) (lf 3350935)) (node (lf 972878685320429704) (lf 9298010295745849426076) (lf 57731273498665) (lf 3309935)) (node (lf 125906229469349) (lf 56630687948871) (lf 1007667) (lf 2031779)) (node (lf 12685025453) (lf 12396644407632502292496) (lf 139104597409980) (lf 138552827412566)))) (node (node (node (node (lf 1089541) (lf 2031723) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 1540282755446358038) (lf 3350935)) (node (lf 10403111059) (lf 136902151184553) (lf 1585320401457250336) (lf 3342667)) (node (lf 846764701413228684) (lf 139650863194286) (lf 2056427) (lf 3506559)) (node (lf 783718705347707014) (lf 745551) (lf 9224480056518695862450) (lf 13087703092))) (node (node (lf 1543626759) (lf 11879686313) (lf 136354476007638) (lf 3211559)) (node (lf 10537312389) (lf 68723570860085) (lf 13134550210374361710628) (lf 3318163)) (node (lf 12953329821) (lf 869299194036617376) (lf 69826438291503) (lf 117658213859356)) (node (lf 128104984289417) (lf 14027432133) (lf 136905641238713) (lf 12885778496))) (node (node (lf 2751602697) (lf 12148170899) (lf 1024077) (lf 3473717)) (node (lf 12416458903) (lf 106115557138605) (lf 13208364209916567142438) (lf 3457383)) (node (lf 29140078370853) (lf 6778560517) (lf 16040927409) (lf 1597603)) (node (lf 1925295) (lf 16040730831) (lf 17114816731) (lf 2031683))) (node (node (lf 5301739535) (lf 9002839869819446395028) (lf 6376054863) (lf 3473729)) (node (lf 3959660571) (lf 4362592303) (lf 15638257893) (lf 3391859)) (node (lf 8412526040113757855906) (lf 118211393151111) (lf 1666398938913718322) (lf 17046986878)) (node (lf 15906218149) (lf 123709085556881) (lf 1720444884831944766) (lf 15033262176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126459138850916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 745555) (lf 1148555360443678910)) (node (lf 79724190736521) (lf 170428463464470) (lf 123710025162959) (lf 3375433)) (node (lf 119857237680274) (lf 516155) (lf 16712016101) (lf 3187075)) (node (lf 56628003282983) (lf 4765294601) (lf 2007219) (lf 117659019165736))) (node (node (node (lf 9463472261) (lf 17047576702) (lf 9463472261) (lf 9463472261)) (lf 1450033) (lf 122609976533143) (lf 3547567)) (node (lf 1220629) (lf 8254906427) (lf 123709958062240) (lf 3490133)) (node (lf 10551960982613844475918) (lf 11806208975238779502624) (lf 16980484325) (lf 126453501706256)) (node (lf 22542605918217) (lf 1925325) (lf 16980549813) (lf 12080472116))) (node (node (lf 10134560903) (lf 12953460905) (lf 16846119067) (lf 3522857)) (node (lf 1237015) (lf 68723839311901) (lf 9003074085041039229092) (lf 3490145)) (node (lf 15100813457) (lf 680003) (lf 16040911055) (lf 15771861020)) (node (lf 8560118009301034123400) (lf 1062963875027648652) (lf 1121531562716496056) (lf 14362001475))) (node (node (lf 11342520453) (lf 1387141674136125476) (lf 53332690034775) (lf 3424567)) (node (lf 14563942537) (lf 139101174472861) (lf 9076870068535266394278) (lf 3178861)) (node (lf 55528894341157) (lf 125357547602052) (lf 130857723297968) (lf 15301640227)) (node (lf 3288703013) (lf 14966972559) (lf 68727732019261) (lf 17047249022)))) (node (node (node (node (lf 1597573) (lf 138553766936676) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 14698602707) (lf 3162371)) (node (lf 7674638256168252833928) (lf 106115288703145) (lf 140202699579599) (lf 3490121)) (node (lf 1946378261) (lf 8523341871) (lf 893035) (lf 3416479)) (node (lf 3154436103) (lf 1477237857751449668) (lf 2023603) (lf 11275165736))) (node (node (lf 11074183301) (lf 11215841098488869093392) (lf 9076770979996205891734) (lf 3178773)) (node (lf 29139004465157) (lf 12819325083) (lf 1859683) (lf 3424599)) (node (lf 4362346513) (lf 1441187618913386528) (lf 16980484269) (lf 139647641436176)) (node (lf 10920940892388331929608) (lf 1794243) (lf 16712130775) (lf 139650057355316))) (node (node (lf 13355835527) (lf 1466419) (lf 1024091) (lf 3260715)) (node (lf 5838659591) (lf 95509714816837451367415836) (lf 9003074085041038983332) (lf 3391845)) (node (lf 417827) (lf 1728707) (lf 140203773452495) (lf 11274616867)) (node (lf 483375) (lf 7449747535) (lf 8389615675) (lf 15301640259))) (node (node (lf 95117487743109) (lf 1387141674136010772) (lf 6510338135) (lf 3391803)) (node (lf 972865490509791368) (lf 139100905906333) (lf 9076870067985174806694) (lf 3211631)) (node (lf 99517413531813) (lf 6912925767) (lf 129757943038128) (lf 1335403)) (node (lf 7315234853) (lf 53331750412305) (lf 139105000128700) (lf 14362173526)))) (node (node (node (node (lf 1335443) (lf 16644882534) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 186922480205844) (lf 3252619)) (node (lf 82814444134824463330082835) (lf 136901614280873) (lf 1843297) (lf 3244363)) (node (lf 103914654638229) (lf 140200686117039) (lf 1941739) (lf 3408255)) (node (lf 96218610196615) (lf 1477237857751449608) (lf 1859795) (lf 139649252048936))) (node (node (lf 1543577607) (lf 12953460911) (lf 15101272279) (lf 3522847)) (node (lf 10182836931262867980292) (lf 1548349) (lf 1876069) (lf 3178845)) (node (lf 53330676293661) (lf 869299194305118384) (lf 9298226494919463764140) (lf 98966515908636)) (node (lf 101716705222823) (lf 7315529805) (lf 136905775456473) (lf 123158187999296))) (node (node (lf 1122313) (lf 483379) (lf 794653) (lf 3375413)) (node (lf 14429642887) (lf 103916399665309) (lf 13208364209916567371846) (lf 3359079)) (node (lf 1466531) (lf 6778626117) (lf 16040960209) (lf 12885426211)) (node (lf 1532077) (lf 7449731087) (lf 17114833147) (lf 1925187))) (node (node (lf 774704907479523460) (lf 6936804533563976614036) (lf 69825364451415) (lf 3375425)) (node (lf 972878685320413320) (lf 1564735) (lf 7047274537) (lf 3342703)) (node (lf 125906229502117) (lf 56630687883271) (lf 811091) (lf 16912449571)) (node (lf 15906250925) (lf 15101206735) (lf 2089087) (lf 139652339056726)))) (node (node (node (node (lf 1409359877) (lf 2031851) (lf 1409359877) (lf 1409359877)) (lf 12819226767) (lf 1540278906820018198) (lf 3416479)) (node (lf 12013723795) (lf 16711688377) (lf 123710025179297) (lf 3342673)) (node (lf 846763051944411276) (lf 139650796044462) (lf 1941613) (lf 3539327)) (node (lf 1035920284480454790) (lf 12175328519692063703106) (lf 16980582645) (lf 117659824472116))) (node (node (lf 2617434119) (lf 106114751766673) (lf 778331) (lf 3375401)) (node (lf 12147990677) (lf 35738221977645) (lf 13134568224772871192612) (lf 3375457)) (node (lf 15100813469) (lf 869298094524989600) (lf 69826438094895) (lf 123155772080156)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 1121531563521933528) (lf 15772155968))) (node (node (lf 9731907719) (lf 837768498751226002) (lf 630813) (lf 3506485)) (node (lf 12416458901) (lf 106115557138589) (lf 13208364209366475784230) (lf 3506535)) (node (lf 55528357437477) (lf 6778626117) (lf 15906709713) (lf 14362001443)) (node (lf 1532067) (lf 14027448463) (lf 17114816699) (lf 2031811))) (node (node (lf 113809185431687) (lf 9002857884217955877012) (lf 8523604055) (lf 3506497)) (node (lf 10404369013426366930962) (lf 532543) (lf 136904835916005) (lf 3424627)) (node (lf 8412490009117514285188) (lf 127008023044231) (lf 2023669) (lf 98967321215016)) (node (lf 12684992653) (lf 15101206673) (lf 1720444884026638398) (lf 15772418144))))) (node (node (node (node (node (lf 1106053) (lf 15301697636) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 679955) (lf 1148555360443547838)) (node (lf 6493974569610265067656) (lf 170427658059798) (lf 140202833862871) (lf 3408201)) (node (lf 119859250954395) (lf 8523341883) (lf 15638241449) (lf 3219847)) (node (lf 2751782919) (lf 5436399625) (lf 2056439) (lf 123156577386536))) (node (node (node (lf 10000343173) (lf 16913465468) (lf 10000343173) (lf 10000343173)) (lf 35737416622121) (lf 9076798002144061571270) (lf 3383707)) (node (lf 29139004465171) (lf 94905178124558541550665754) (lf 123709957996704) (lf 3539285)) (node (lf 1318945) (lf 1441187619047702576) (lf 15906676941) (lf 15771762704)) (node (lf 26940786663433) (lf 1695939) (lf 16443547829) (lf 15772057652))) (node (node (lf 11208302727) (lf 11879653521) (lf 1126021967331868826) (lf 3162411)) (node (lf 188435) (lf 68723570810925) (lf 8707908163813707907236) (lf 3514795)) (node (lf 15101075617) (lf 811075) (lf 16040911023) (lf 16644276252)) (node (lf 8560118009301034107016) (lf 1695823) (lf 1121530463204868280) (lf 14362894422))) (node (node (lf 11342585993) (lf 1387141674136125460) (lf 69825498701915) (lf 3473719)) (node (lf 14564139169) (lf 103915996946589) (lf 8781695141208057757862) (lf 3244397)) (node (lf 55528894275589) (lf 1630279) (lf 1071986469257216176) (lf 15302156388)) (node (lf 4094042157) (lf 16040714383) (lf 1711436586065690684) (lf 123159664394326)))) (node (node (node (node (lf 1204359) (lf 139653278580836) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 14430134419) (lf 3187075)) (node (lf 1204243) (lf 12953526453) (lf 1008928926708973774) (lf 3539273)) (node (lf 88521223397525) (lf 1040447) (lf 909419) (lf 3539325)) (node (lf 6912598055) (lf 1477224662940811272) (lf 2056419) (lf 15771959336))) (node (node (lf 13221666949) (lf 106114751783081) (lf 9076798002144061472918) (lf 3326235)) (node (lf 1946329093) (lf 12550824091) (lf 6913040483) (lf 3473751)) (node (lf 6509830161) (lf 106115691421873) (lf 15906480301) (lf 10469269532)) (node (lf 10920940892388331913224) (lf 1925339) (lf 17114783975) (lf 12885450816))) (node (node (lf 11208417415) (lf 434227) (lf 745501) (lf 3309867)) (node (lf 712727) (lf 106115557187765) (lf 1892455) (lf 3457381)) (node (lf 811043) (lf 1859779) (lf 140203773452463) (lf 11275624488)) (node (lf 10994736881380318609442) (lf 6375989319) (lf 8523833435) (lf 15302418532))) (node (node (lf 95118293082253) (lf 103916265447589) (lf 69825498701903) (lf 3178813)) (node (lf 972878685320429716) (lf 7084401006900703232156) (lf 1908841) (lf 3244399)) (node (lf 125905692598437) (lf 5839052807) (lf 1007715) (lf 1925283)) (node (lf 7315365933) (lf 6510223437) (lf 139105000063164) (lf 15772336214)))) (node (node (node (node (lf 1597587) (lf 138553901154406) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 1761367) (lf 3293443)) (node (lf 10134659219) (lf 16711622837) (lf 6510338129) (lf 3260747)) (node (lf 720662262378037388) (lf 105565935583406) (lf 1958123) (lf 3441023)) (node (lf 127005338443943) (lf 1477237857751433224) (lf 1859763) (lf 105565196386356))) (node (node (lf 2617319431) (lf 11879702673) (lf 16711885015) (lf 3178789)) (node (lf 12147925139) (lf 35738222026805) (lf 13134568226422340206660) (lf 3277149)) (node (lf 53330676293649) (lf 869299194305118368) (lf 1957999) (lf 105563585773596)) (node (lf 97318121808009) (lf 630853) (lf 136905775456441) (lf 125357211287616))) (node (node (lf 2751537159) (lf 417811) (lf 8389402701) (lf 3391797)) (node (lf 117657878806662) (lf 139100906021045) (lf 13208364209916567371814) (lf 3408231)) (node (lf 1859747) (lf 827461) (lf 16040960177) (lf 12886237248)) (node (lf 1925293) (lf 14027448519) (lf 16980599003) (lf 1597547))) (node (node (lf 918828891648401540) (lf 9002857885867424759972) (lf 6376087639) (lf 3408193)) (node (lf 1269787) (lf 4362592315) (lf 7047258153) (lf 3482023)) (node (lf 125906229436549) (lf 98531217821735768159698950) (lf 811059) (lf 16912769148)) (node (lf 12684992677) (lf 14027448465) (lf 1720444884832075870) (lf 125359358771296)))) (node (node (node (node (lf 2483101701) (lf 16912449643) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 1540282755446259734) (lf 3449251)) (node (lf 12013756563) (lf 16711622825) (lf 123710025113761) (lf 3375445)) (node (lf 846764701413179532) (lf 1581121) (lf 68726792429613) (lf 98965710602256)) (node (lf 1035923583015338118) (lf 1695949) (lf 16712114405) (lf 123157382692916))) (node (node (lf 4764917767) (lf 12953460909) (lf 14967070931) (lf 3408169)) (node (lf 12147925125) (lf 35738221977629) (lf 13134568226422339960868) (lf 3408225)) (node (lf 123705863938193) (lf 1597507) (lf 13503516619794991923246) (lf 125354795368476)) (node (lf 8560118009301034123428) (lf 14027432077) (lf 1121531563521933496) (lf 16644571200))) (node (node (lf 92918464454791) (lf 1482805) (lf 1024029) (lf 3522869)) (node (lf 14563942549) (lf 139101174472885) (lf 128108608413863) (lf 3539303)) (node (lf 29139809902597) (lf 6778560517) (lf 15906709681) (lf 14362632278)) (node (lf 1925307) (lf 14966972615) (lf 9372081034554964132026) (lf 16912449603))) (node (node (lf 113811198713999) (lf 9002857885867424645268) (lf 8523604047) (lf 3522881)) (node (lf 102814874558611) (lf 8523358271) (lf 16712016103) (lf 3506547)) (node (lf 8412526040113556504708) (lf 963883583311200390) (lf 2056437) (lf 105564391079976)) (node (lf 15906349229) (lf 1008921229322190992) (lf 14093884496544365527102) (lf 16644833376))))) (node (node (node (node (node (lf 1204357) (lf 15772450916) (lf 1204357) (lf 1204357)) (lf 3288719375) (lf 6107619411) (lf 1148555359906676926)) (node (lf 7674638247921714299016) (lf 170428463366166) (lf 140202833862863) (lf 3424585)) (node (lf 119859250946194) (lf 8523341883) (lf 136904835899561) (lf 3277179)) (node (lf 6912548903) (lf 7047094341) (lf 2023651) (lf 125355600674856))) (node (node (node (lf 11074084997) (lf 17047683198) (lf 11074084997) (lf 11074084997)) (lf 35737416605737) (lf 8191327264458147414166) (lf 3457287)) (node (lf 1946329107) (lf 12819341499) (lf 1013431976446263456) (lf 3359063)) (node (lf 4362346525) (lf 1441187619047702560) (lf 15906676909) (lf 16644177936)) (node (lf 10920940892388331929636) (lf 1794255) (lf 17114800375) (lf 16644472884))) (node (node (lf 13355786375) (lf 12953460881) (lf 794715) (lf 3195179)) (node (lf 5838659603) (lf 68723570810909) (lf 9003056068993060733092) (lf 3539297)) (node (lf 303139) (lf 1614019) (lf 17114718415) (lf 138548935098396)) (node (lf 385069) (lf 5436465223) (lf 2056315) (lf 15033172035))) (node (node (lf 756683911430455428) (lf 1387137825643986964) (lf 53332690001999) (lf 3506487)) (node (lf 14564139145) (lf 139100905971885) (lf 9076843046387410583718) (lf 3309933)) (node (lf 88253503491431971867082756) (lf 5839118407) (lf 130857723101360) (lf 15435874339)) (node (lf 7315267629) (lf 1712209) (lf 139105000128748) (lf 125358687682646)))) (node (node (node (node (lf 1335431) (lf 15435915366) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 981902380672499858) (lf 3195139)) (node (lf 1543675923) (lf 136902151184565) (lf 1144037465621479630) (lf 3162443)) (node (lf 103914654638235) (lf 8523341871) (lf 876643) (lf 3359103)) (node (lf 6912532487) (lf 12101532530699875680264) (lf 2056403) (lf 16644374568))) (node (node (lf 13221798021) (lf 11879702697) (lf 9076798001593970114710) (lf 3359007)) (node (lf 3557007381) (lf 16845856923) (lf 15504023779) (lf 3490135)) (node (lf 6510092321) (lf 106115691389105) (lf 139104127590605) (lf 10940022812)) (node (lf 97318121824421) (lf 1053962173398220994) (lf 17114783959) (lf 13087801408))) (node (node (lf 13355901063) (lf 3959857203) (lf 794701) (lf 3326251)) (node (lf 5838659591) (lf 106115557187741) (lf 61029808365607) (lf 3506533)) (node (lf 1351843) (lf 1613893) (lf 9372022478413690945710) (lf 12080021539)) (node (lf 1433773) (lf 7449731143) (lf 8523833403) (lf 15435874371))) (node (node (lf 112710479126669) (lf 101716973625493) (lf 6510338127) (lf 3277117)) (node (lf 972878684649324680) (lf 9298023808194401632412) (lf 7047274597) (lf 3285391)) (node (lf 99517145063557) (lf 6912794631) (lf 1007699) (lf 2031651)) (node (lf 11879686309) (lf 6510223377) (lf 1139548161054703804) (lf 16644751446)))) (node (node (node (node (lf 873787397950718084) (lf 139653412798566) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419407) (lf 1540282755446358086) (lf 3326211)) (node (lf 10403094675) (lf 12953526441) (lf 6510338081) (lf 3293515)) (node (lf 846764701413228692) (lf 139650863194298) (lf 1925347) (lf 3473791)) (node (lf 127004935774343) (lf 647245) (lf 1728691) (lf 12080144436))) (node (node (lf 4764803079) (lf 106114751766697) (lf 16711950553) (lf 3309861)) (node (lf 99516339626131) (lf 68723839311931) (lf 13134568226422340206628) (lf 3342685)) (node (lf 10805813393) (lf 869299194305052832) (lf 69826438291535) (lf 10469531676)) (node (lf 128104447385737) (lf 893005) (lf 136905775325369) (lf 126456722931776))) (node (node (lf 2751537157) (lf 12550840499) (lf 8389402653) (lf 3424565)) (node (lf 10805764245) (lf 139100906021021) (lf 13208337187768711561254) (lf 3424615)) (node (lf 1351717) (lf 565253) (lf 16040927441) (lf 1335363)) (node (lf 1532079) (lf 14966989007) (lf 16980598971) (lf 1925315))) (node (node (lf 1171471) (lf 9002857885867424759956) (lf 69825364418639) (lf 3440961)) (node (lf 1946378259) (lf 69823350956091) (lf 1621353597059760168) (lf 3359091)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 679987) (lf 17046683683)) (node (lf 11611185293) (lf 15101206733) (lf 1720444884832075838) (lf 126458870415456)))) (node (node (node (node (lf 2483200005) (lf 16913358972) (lf 2483200005) (lf 2483200005)) (lf 16040452239) (lf 12617996332616565440534) (lf 3482023)) (node (lf 14161240211) (lf 4228358203) (lf 123709958062288) (lf 3391829)) (node (lf 10551960982613844508694) (lf 35738356260913) (lf 13429720636300764741676) (lf 9664225296)) (node (lf 1384489) (lf 1679555) (lf 16712114357) (lf 125356405981236))) (node (node (lf 4765048839) (lf 11879686289) (lf 14967070875) (lf 3424553)) (node (lf 99516339626117) (lf 68723839311925) (lf 130307766132901) (lf 3440993)) (node (lf 123708011454621) (lf 565315) (lf 13503584176538449985582) (lf 126454307012636)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 1121531563521802424) (lf 138551351017536))) (node (node (lf 11342520455) (lf 29140480991253) (lf 12839492374438240419868) (lf 3359031)) (node (lf 14563844233) (lf 106115557073053) (lf 131407143297191) (lf 3309929)) (node (lf 55528894308389) (lf 125907840311429) (lf 15638077617) (lf 15033172003)) (node (lf 1053944579064430754) (lf 16040714439) (lf 2072701) (lf 16913031292))) (node (node (lf 113261375774854) (lf 4228177943) (lf 123710025195735) (lf 3547567)) (node (lf 120409073885339) (lf 69823350956079) (lf 15638257833) (lf 3252619)) (node (lf 1368103) (lf 1035941177349128326) (lf 2007267) (lf 11274838056)) (node (lf 15906218125) (lf 1728595) (lf 140203773386943) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc9a2e8c5110ba1 0x105a415c12705f6 0x119c20b482d86d6 0x160c13e482f86e2) (w 0x2fc0b7827384e6 0x20c62e485f8817f 0x100420c4833861a 0xc4418981de906b)) (q (w 0xc4e2b785f88623 0x17b2365c70b0d95 0x9da2f6c5f10afa 0x10922f8c2db051a) (w 0x1a9a41bc5af0916 0x20ee34188398e22 0x199c26b85750509 0x1abc30f86210db2))) (q (q (w 0x13cc0c3841d0d5a 0x1c4432f461f86d6 0x20fe3858708907b 0x1316262857f0995) (w 0x73418581810501 0x184c31a864902d2 0xc30586110c1a 0x16242c786008997)) (q (w 0x210e15481069083 0xa0a422c115023a 0x199c423c5f90ae2 0x1abc30e86210e2a) (w 0x15dc20c48498d56 0x33412682829097 0x213e2e985e6909b 0x1c3a428c5af0851)))) (q (q (q (w 0x33420d48538e22 0x106242bc40110ab 0x1004066847b1092 0x109c2c4842c90b3) (w 0x1ef414e877c884f 0x213e2cd884e885b 0x216e3d387a90f56 0x21763d485230f3d)) (q (w 0x217e2cf85a31049 0x179a430c2950b89 0x174c2f548638b0a 0x1a9c388869c90cb) (w 0x21a6385867490cf 0x170a435c29b0859 0x21ac2e2c5c50af6 0x21be382869090db))) (q (q (w 0x10b443582970f1d 0x21ae2d18864885b 0x1c3c438c7110d75 0x104a43ac49910e7) (w 0x1bdc2bc486790ce 0xa543c746f78c4a 0x1c0432b48778522 0x1b6437a86ac8caf)) (q (w 0x21ee41e865290f3 0x1a7a43ec5410c05 0x21c4353487f8e16 0x2206312865290e3) (w 0x19ec361c6c50d85 0x21a432a48838932 0x16fa443c323110b 0x188438c48898b36))))) (q (q (q (q (w 0x1dec14e87a69117 0x174c2f4488d90ee 0x224617e85f8911f 0x19ca449c7110ce5) (w 0x195c1354895907a 0x1cc232bc3230cee 0x9da44bc745053a 0x8dc0ef48998b16)) (q (w 0x2276121833a9137 0x17ba44fc65f0501 0x16ac3f948a18a36 0x166c3d448a38b4e) (w 0x148c2f648a58b3e 0x22a62c885e8914f 0x1ae434b48ab8b06 0x22b60e6839b0c9a))) (q (q (w 0x1e9a457c5ab0b7d 0x9da458c5a30b36 0x90c19948b384b2 0x168c16e85ea916b) (w 0x22e615985ea916f 0x193e0e686190c9d 0x12e245dc313082d 0x168c2f548bd8aea)) (q (w 0x175c0ef48bf85d2 0x230e0f781de9183 0x5a462c70b0ca9 0x17b23edc7710fb6) (w 0x1b1432d48c78a52 0x104c133865b8d46 0x1a82465c24d1193 0x104c466c6cd0dea)))) (q (q (q (w 0x11a424c48cf8972 0x224e449870e91a3 0x1b1435148d38652 0x23562d385bc8d47) (w 0x1e5246bc2930b79 0x1ec246cc79d028a 0x1eca46dc7e5028a 0x70246ec13b0272)) (q (w 0x17b246fc14f02a2 0x1c4436948e18a36 0x17e2472c6c911c7 0x175422248e78b9a) (w 0x23ae291856291d3 0x732476c5770825 0x169c2df464d8c9a 0x160e2c185e691df))) (q (q (w 0xcea478c3130831 0xc9a479c13905c6 0x221413248f5912a 0x23e617e828091ef) (w 0x23ee17e88f50501 0x19da434c8690e11 0x1ac231fc63f0e02 0x23f6334841f0c46)) (q (w 0x4ce15e813311f5 0x14f41cd886f0dd5 0x1c5435788ba90df 0x198c333861d0c42) (w 0x187617e84690502 0x188638a87010d55 0x15c42bb8891082e 0x16ea30ec4690c3a)))))) (q (q (q (q (q (w 0xc0419448bb8b52 0x1c0434348ff825e 0x12641c986bf0d0f 0x6640d985688d7f) (w 0x240e2e986009203 0x198e38a87010cc5 0x15a2482c5f90502 0x1bfc3084907841e)) (q (w 0x242600186490dff 0x242e16a82e703bd 0x1a4a486c3011061 0x1bfe1cd80030dfe) (w 0x1792487c24d04c5 0x11a420b47098e12 0x1a7c38586849223 0x245629784c29227))) (q (q (w 0x77a48bc24d0501 0x12e248cc2d705d6 0x21cc2fc491b82be 0x21ce18084710932) (w 0x28230bc6190c2d 0x5440cc461984b2 0x1aba48fc051123b 0x248e33389218d8a)) (q (w 0x2dc4594925882e 0x249e2e385f89167 0x245a494c15f034d 0x17542cc492b85fa) (w 0x11c41868904925b 0x13d425c492f8b92 0xd241be493182be 0x24d620084169267)))) (q (q (q (w 0x99449bc885064d 0x15a40f985609273 0x24f6491841c9277 0x24fe2b0893b0a65) (w 0x6ce10781b30331 0x24024a0c5db03bd 0xdf41ea890702a2 0x241e49182849203)) (q (w 0xdf44a1c3d50ad1 0x1c224a3c349128b 0x1b14345461b8c36 0x24be126892e8e13) (w 0xa46bc59f11ad 0x227a308c6130c22 0x167426046138c4a 0x227e1fe85608c4b))) (q (q (w 0x158c2b483bb0a65 0x252e06182869293 0xd8a4a6c3550f3d 0x188c321494f805e) (w 0x19a631186688c87 0x19724a8c19503bd 0x24240e646238c46 0x192632481cc8cbb)) (q (w 0x12d2484c5750501 0x1a4c1cd49538ada 0x255616681de8d27 0x255e17282d303bd) (w 0x130a4acc1d30629 0x1b2c342495b8a46 0x9b40fa817892bb 0x1a7c476826692bf))))) (q (q (q (q (w 0x1b2c31e49618caa 0x2586385896092c7 0x17aa4b2c1f504ed 0x114c39949678b36) (w 0x1a2637a868892d3 0x104a12dc09d04b5 0x15c4448496b9226 0x25be034811c92db)) (q (w 0x16f24b8c5310985 0x15c42fc49738b52 0x1834305800292eb 0x22940af880a8c17) (w 0x114c3a3460d8b3a 0x25e641c865292ef 0x106a320c6f50c81 0x14644a0497b920e))) (q (q (w 0x25f617d82869283 0x6ca4bfc5d30c05 0x100448841b382a2 0x260e17982869303) (w 0x6a24c2c5770835 0x10a24c3c15f09ea 0x21c424c498988c2 0x16f421a890090e3)) (q (w 0x1441a485a90b76 0x2294480c4df09ba 0x263606180e89317 0x197c4c7c7110c75) (w 0x264603280888cbf 0x23da42cc30d10b1 0x3344bd48f7815e 0x9341b2817f1327)))) (q (q (q (w 0x1fc4200898b0fe2 0x17124c5c9010b36 0x73c4a44995853a 0x171414e81b30332) (w 0x1440a8898b086a 0x167440f84df09ba 0xa12480c9010b36 0x14c1c9498b8186)) (q (w 0x266617d8916932f 0x16624cdc93704c5 0x1cd24cec2af055a 0x248c20d499f858e) (w 0x4bc47a49a18512 0xa542cf85c091eb 0x255616c89549347 0x24fa4c8c2451321))) (q (q (w 0xdf41d4839d07aa 0x16f42e1859d086a 0x16a40a88199053a 0x137c26e80510692) (w 0x25220ccc9010bbe 0x25121bec5bb0b3a 0x177c1be8349086a 0x73c0ec820f00a2)) (q (w 0x16a426e84df0332 0x21ec13241999202 0xca444a828686fb 0x1c2c330899889bb) (w 0xefc26144df8caa 0x10dc4d145c3898e 0x240632181a68cab 0x22424a2c7110d91))))))) (q (q (q (q (q (q (w 0x15d425b49a588f6 0x3344d049a784ce 0xeec2b149a9861a 0x85c03f49ab8ad2) (w 0x134c2b685fc842f 0x17a425f8274935b 0x17142df85850b16 0x140c2de49af8b3e)) (q (w 0x22be21888ae9363 0x17a42c881ef04e9 0x8cc19c49b383e6 0x26de3808714936b) (w 0x16f2418c88b1061 0x22ba445c5a909fa 0x120c21249b98b3e 0x102c23f84249377))) (q (q (w 0xcec0f78272937b 0x10bc24d842a937f 0x270623d88268937 0x270e16e881f12a9) (w 0x77a4e2c45d0e65 0xcea4e3c2cf05be 0x21e420d49c9847a 0x95c0bd82749397)) (q (w 0x1c2c36a49cd83a6 0x14dc29c88ac939f 0x274e2b984d693a3 0xe424eac4fd0b89) (w 0x11ec41949d79076 0xa242bb841e93b3 0x1bd44edc6650d5a 0xdac25684d70db2)))) (q (q (q (w 0x11ec27685030f6a 0x135a4eec30d019a 0x1abc2ba86c50db6 0x27224d0c41b1342) (w 0x11ec4ed49c985b2 0x12d24edc30d019a 0x220438749df919a 0x22064db86d68e1f)) (q (w 0x1b624dbc6ad082d 0x273c34f46d98dea 0x10044a684128d3f 0xfcc24184a6939f) (w 0x278e1fb84a893c3 0x1b4a4f2c47f0945 0x25e413446d3931e 0x263e1b284ea92f3))) (q (q (w 0x279e3f8847b1051 0x3b2366c6f50d99 0x9ca4f4c0f1004a 0x10dc4ea49eb8176) (w 0x27be107833893db 0x17ac4f8c59104ed 0x12f24f9c4130146 0x55c2c889f59142)) (q (w 0x20d24fbc27d04ee 0x9c13949f98c42 0x148c2f44025804a 0x27f62f4881e93f7) (w 0x106c25c89450d4d 0x2516256836b06aa 0x2762461c2111185 0x2766066847b13f2))))) (q (q (q (q (w 0x139a4ffc45d0e89 0x95c4614a01808e 0x9f619d827704fa 0x1a2e362868b0725) (w 0x16b4275858d0c05 0x26d618889b48d8b 0x280e2bf859504e9 0x9e2502c5410c01)) (q (w 0x180a503c57f0b2a 0x185c0014a098426 0x282e02c83948c2f 0x47a506c36b1341) (w 0x1a7431884130216 0x1a9c35587110e02 0x18c620083550832 0x9e2353c4ad09a9))) (q (q (w 0x121442846ab92ca 0x1c00280d490a3 0x1c64490841e92cb 0x25ae4b58390941f) (w 0x135a33ec67f0cf9 0x180a508c36b095a 0x20c43574a139282 0x1b5e38086d68d5f)) (q (w 0x77a418c4610945 0xbc250ac2e105a2 0x1382178c1cf03ae 0x19fc3194a17895e) (w 0x28662e489a48c67 0x182430285491281 0x286418088d29437 0x179c2c684c8943b)))) (q (q (q (w 0x164428985e88993 0xb7419a827704fa 0x181c2c2860884fb 0x18261aa880a8c0f) (w 0x287e01481f702f5 0x287a024c049042d 0x5440cd4217829e 0x177628c85dc8337)) (q (w 0xdfa2a7c5150a9d 0xd34258437f8692 0x103e1a5840e8963 0xd8a1b0c34706c1) (w 0x5440ce4363868e 0x14ce2898532833b 0x5da0bdc14f02f5 0x53c0be4177829e))) (q (q (w 0x5e60a7817882fb 0x253a4afc14f12bd 0x166c306494f868e 0x96e156825a8c1b) (w 0x17c2461c14f1185 0x142c29045f18176 0x147e285851e8a43 0xdd20c8c1490321)) (q (w 0x51c0b343758682 0x14fe286853e82cf 0x5a229ec50d0a79 0x168448a4169828e) (w 0x25c62d08970922b 0x25f2508c4ef1421 0x1684264497d819a 0x26ce17389b28993)))))) (q (q (q (q (q (w 0x2732430c59f10c1 0x14344e849cd83b6 0x27ce2d189f293a3 0x132a4fbc5a313ed) (w 0x185400144cb828e 0xe30780028c2b 0x24a020c6270081 0x19140e640938c52)) (q (w 0x189e32381cc8c1f 0xa920e6c64b0399 0x1a3c1cd42a58cd6 0x1916348839a8c53) (w 0xe6a323c6950735 0x1a641cd464b8d2e 0x19ae37c85788737 0x15e2347c6fb0af1))) (q (q (w 0x1c1c2e845798dfa 0x18be388862e8ba3 0x19aa152c70b0549 0x1bd4020466b8e16) (w 0x1a3e380868e8083 0x183a049c67f0125 0x1c0c314460f8e06 0xe38280028c53)) (q (w 0x1912313c7050c4d 0x1bbc0e646458e0a 0x191e3778646839b 0x192a30ac6b90c29) (w 0x19c4316464b8d72 0x19c63eb80168c5b 0x5a1d2c3a5002d 0xd1c00b434b8696)))) (q (q (q (w 0x19fe3ea8016868f 0x5a19ec33d002d 0xd3400b43498692 0xe7e1cf8016869b) (w 0x5a1d5c3ab002d 0x1f3400b46918f02 0x1a5e3d780168d2b 0x5a34cc7df002d)) (q (w 0x1f1400b46b98fc6 0x1bd63e880168ddf 0x5a37cc7c9002d 0x541d740178f32) (w 0x1bee3ac83ae802b 0xeba005c00b075d 0x1db437d40118022 0x19c63b68670875f))) (q (q (w 0x96a258c1550961 0x1dac33f425b82a6 0xcf63ab833c8cff 0x1a421a6c1550699) (w 0x1d9434a46918e9a 0x1a5e3aa86968d2b 0x1ae234cc7750d31 0x1d7437746b98ef2)) (q (w 0x1bd63b486f48ddf 0x5a37cc7610df1 0x168c4d940178ea2 0x1bf609788728df7) (w 0x269a380c4ef1289 0x2254191470382be 0x12f2382c2fb109a 0x22f4131470782be))))) (q (q (q (q (w 0xafc3a3470b82be 0x93c32e4711857a 0x9940ae875984a2 0x61c4ee476d84d6) (w 0x16a42d387b70f82 0x1aac013817a8f03 0x1b2c385479984f2 0x543ed470b918a)) (q (w 0x1ebe40d800b0022 0x1f1617d80cd0505 0x15823e4c6690505 0x423e6c52507ee) (w 0x21323e8c481090e 0xdac3d047d5861a 0x181410e83148faf 0x192a3efc5d31206))) (q (q (w 0x20323f1c47908ea 0xfcc24f487386aa 0x1c1245ec487112b 0xdf44264705857a) (w 0x20d21bec2fb049a 0xac13a49459092 0x26ce4e68257134f 0xcd437d821103be)) (q (w 0x47237dc27d0676 0x1bfa4e6c273042e 0x992201c4050806 0x1016462887f11da) (w 0x17b42f581f31181 0x60c0c4865c8dff 0x6262e986048307 0x1bee16e85a30df5)))) (q (q (q (w 0x9dc01581f902f5 0x17b42f5859104ea 0x95c4d982768057 0x8ec11881de9183) (w 0x8ee23288e68463 0x1a9a473c58f0855 0x51c0d348ed830e 0x111c1cd49b38292)) (q (w 0x287e12a828293bb 0x1eba510c5af0311 0x175c2f54a238912 0xb2c0e6866e944b) (w 0xb2e0c384d6839b 0x1ae2337c5710501 0x289e411800b0022 0x1d8a183c3070bf1))) (q (q (w 0x28a60a3814d096e 0x211a515c633023d 0x1b1c35d866910a6 0x14442f2881c908f) (w 0x8242fb4a2d8a16 0x8242fd4a2f840a 0x1b8c2904a31840a 0x79c1d98a338c52)) (q (w 0x142c5194a358a16 0x145410c890a9467 0x15d426b4a3782a2 0x28ee10282809473) (w 0x1a9a51ec03d09ad 0x134a51fc2090406 0x28f2520c3cd07a2 0xbcc1404a3d8076)))))))) (q (q (q (q (q (q (q (w 0x29162a085689487 0x12f2523c4ad0969 0x17aa524c3b5076e 0x17d2525c27b0b22) (w 0x12d2526c5110a1a 0x168c5254a4f876e 0x294628d85e69497 0x5ea4a9c9530bc9)) (q (w 0x4434a4a538a56 0x270a52ac00b002a 0x41a4e1c2dd0eea 0x85c0bd811b000e) (w 0x85e23685f88237 0x12d252bc2470e55 0x240a52cc50b0a1e 0x14ac4474a5b8a8e))) (q (q (w 0x147a52ec5a305ce 0x14f252fc64b0dce 0x89c3264a618de6 0x443774a63844a) (w 0x29963f680150016 0x299e33988530bf1 0x29a6194863f0355 0xc9a535c67d064d)) (q (w 0x14a42f34a6794ce 0xca444985fa94db 0x29c62eb85ee94df 0xa0a539c30114dd) (w 0x25b641e885312da 0x6aa53ac3111435 0xc4450946d38da6 0x6a2509c23d0466)))) (q (q (q (w 0x61c25c896392c6 0x8640ef4a77895a 0x16342eb84e709c2 0x29e62f685eb0a56) (w 0x77c485852b0bd1 0x18042c684e294f7 0x138253ec4fd0a82 0x15040cc86010b1a)) (q (w 0x1b7253ec4fd14fa 0x11943254a7f8cd2 0x94c482446588da 0x184c31d4a818b9e) (w 0x18fe31f83228c27 0x545134a838356 0x11443df4a279046 0x2a1e38d85fa950b))) (q (q (w 0x135a544c6cb14b1 0x13c425681870da6 0x8f411981de8da7 0x14643008822847b) (w 0x54c0a782749517 0x2a2e28a8a8a951b 0x10ba547ca5d0621 0xb6c546442f86ca)) (q (w 0x20f41414a918e5e 0x21a41954a938ce6 0x25b617e896c90d3 0x139c27082191239) (w 0x30c42384988433 0x2476212842b08c2 0x29a2258c5170961 0x269c13b4a95830e))))) (q (q (q (q (w 0x2a5e0c381a6934f 0xd2a450c2b31141 0x151c49f4a99881a 0x2a76037811c9537) (w 0x29ca54fc5490c05 0x169c2dd4a7388e2 0x269c52982749543 0x294e2c2858b0bd2)) (q (w 0xfa41c583cd0931 0xfa423784989547 0x2a96520849888df 0x2a9e17c818d0501) (w 0x134a554c18f0509 0x2a941e3c3cb078e 0x1a9e29f86a6954b 0xe2a555c6eb0a7d))) (q (q (w 0x1092556c341067e 0x6642714aaf8912 0x169c558c4e10333 0x2ad61ef837e9567) (w 0x13c1ee84231265 0x16ac21a85be956f 0x2aee28187869573 0x1c4a55ec0bb04ed)) (q (w 0x75c18c4abf8cd6 0xb644df4317862e 0x168c13e43198622 0x26fe230841684fb) (w 0x1684560c5230bcd 0x2b162ad85e69587 0x284a563c79901e5 0xdfa564c5ad0a82)))) (q (q (q (w 0x2c0334acb808e 0x19e1fd83f70022 0x1312500c0451401 0x146c25a4acd8a4a) (w 0xccc2aa888e959f 0x2b464bf8549142a 0xdfa569c52b0bd9 0x1034215842907ba)) (q (w 0x140c2e24ad58b56 0x2724188833495af 0x2b6e066883495b3 0x2b76076804301e5) (w 0x2b7e13c86ab02f5 0x130a4e9c9d31059 0x130a293c52702e6 0x20e420c4ae1895e))) (q (q (w 0x126437e86bb0ade 0x2b8e4718a108adf 0x26c2572ca8f15a1 0x2ba62d38ae78b3a) (w 0x16a427d84af1561 0x16a427d85bc95d7 0x2bbe0f58a3295db 0x167429188631361)) (q (w 0x2bc62d381889363 0x13bc579c355119d 0x84c3034af5895a 0x2bde281817a8427) (w 0x104a440c8810bed 0x52c14049df93be 0xa2c44e4af98292 0xcd415588c295f7)))))) (q (q (q (q (q (w 0x12bc2cc4afd8676 0x6941944aff8b3a 0x19a438482870722 0x13d436886cf0cfa) (w 0xdfc57f87cb1262 0x16ac14e84250efe 0xd1419f83410fb2 0x9920d2c2fb025e)) (q (w 0x128c3e34aff849a 0x10a406c80c3034a 0x110422183a70b56 0x10d412e825b087e) (w 0x69414d87ac834b 0x96e14a8796834b 0x11443ee41a5834a 0x2c0622987368883))) (q (q (w 0x128a581c1450945 0x117439b8b058276 0x2224584c7dd160f 0x22242204b0b887e) (w 0x10d458587c70b56 0x1f120d2c1a50b56 0x212420f4b0b849a 0xbf44244b0d88f6)) (q (w 0xb2c3bf484988d2 0x13b427e85090f9e 0x2c3e36c83450682 0xa543d68b0b0f2d) (w 0x2c3c2de4b118536 0x1ac435686691622 0xd0c1a088550b36 0xd0c1a088549623)))) (q (q (q (w 0x1f0c588844090ab 0x1c12589c1a51623 0x50c39b871f0452 0x1e5c3bf81250276) (w 0xa5414e84a30f5a 0x2c4c2df87c70536 0x2c560d287c3087e 0x17ec3e5853515d5)) (q (w 0x10dc58987c6962f 0x2c2258acb151633 0x2c4c3e38b150b36 0x283a584c43f1632) (w 0xd040668a1908f6 0x10dc2514a0f8686 0x47c092812f0f8e 0x11ec20f86b10c66))) (q (q (w 0x3d41a18341019a 0x2c0a589c2fd087e 0xb8c5804b15886e 0x1f1c22887dd0bd6) (w 0x1f8458987ad162a 0x1f0c584857b0b4e 0x69621f8443034a 0x181a580c65b04c9)) (q (w 0x6943ec4b098a92 0x2c4e22e8736834b 0x281258cc4510f8d 0x28ac3584a058b5a) (w 0x1c603888449457 0x2c3258dc13b0205 0x2c3606683430682 0xd0c1a08a2b083d))))) (q (q (q (q (w 0x54005833c9457 0x27ea58fc3f3163b 0x2bc13249fb8b42 0x2c8e09c81029643) (w 0x1292592c1f902ed 0xb8c2f64b2788c2 0x2cae12188f29653 0x2cb61a283410595)) (q (w 0x1684597c2e30bd5 0x2c7e1fb8b1e9663 0x17a257ecafd04e5 0x14c42d085d305c2) (w 0x1f263e486b09667 0x2cd61a2833f1235 0x1f12480c9010da1 0x171c37b4b378cd2))) (q (q (w 0x2ce62f583450686 0x2e408e802301d5 0x17ac2eb81068047 0x210c3ec859b034a) (w 0x188c3684843834a 0x10a41ee842a9677 0x10dc0a280ec967b 0xa5413b4b3f8536)) (q (w 0x2d0e21b84a89683 0x494095871f07f6 0x3d4066847b1456 0x231c00a4a2b85fa) (w 0x1f0c21884290906 0x26404f87d31456 0x10ac1ee848e9457 0x1f0c21a848f8852)))) (q (q (q (w 0xbf451587e1161a 0x27e3f08099013e 0x2ae2515c28f04ed 0x19ac3304b0d8536) (w 0x2d1e2cd8b0c968b 0x107c35886691099 0x2d1c3e180cd08f6 0x1eb45158797061a)) (q (w 0x16142e987e1013e 0x166c1a1834112ce 0x41204ec09d012e 0x215204fc2a905c6) (w 0x1f143338b499242 0x4141748797049a 0x2b525a5c7ad0552 0x10d42cd85bb09fa))) (q (q (w 0x2d2c3e180990b56 0x694421809d013e 0x9140e1409d8fb2 0x210e2798b2c813f) (w 0x2d2e335824d0f2d 0x1f72549ca93064d 0x18125a6c09d1632 0xca25a7c2af0556)) (q (w 0x61c4cc4b518452 0xa543bf87ad0f2e 0x2d025a9c29d0536 0xa745734b418b3e) (w 0x210c277877f0f96 0x1f4c58f4b558b4e 0x74c1558a1a963f 0x2c7c253813b020a))))))) (q (q (q (q (q (q (w 0x2ab25abc4370eae 0x2c4c09d84a907ce 0x1f0c42a86ad0d12 0x10dc3ee8b57090a) (w 0x20cc1268abe955b 0x26407682950f2e 0x10dc1a28343012e 0x30c0114b138b92)) (q (w 0x93433586610506 0xab41548b410f2e 0x2c4c19e81070172 0x172421b83450686) (w 0x20aa011c13b061a 0x93416386f70ce6 0x2d0459f87970f5a 0xab415480970132))) (q (q (w 0x8c39b81050206 0x11842e483450686 0x10dc58f849e8047 0x40e3448390812f) (w 0x2ab43f08023012d 0x283c3d641058fba 0x1f843e18023162a 0x1f7408285a70b56)) (q (w 0x10dc14d85c4820b 0xbec492884c855b 0x19543e187971057 0x8c3f085a7090a) (w 0xab43d6809708c2 0xd0c1a0810509da 0x20ac3e140238fba 0x11841a18341090a)))) (q (q (q (w 0x172455f890c812f 0xd0c23080970fc2 0x8a082c24d068a 0x2d3404e87d9034a) (w 0x276126866a8047 0x24343d6828f1695 0xd0c36a86d90e2e 0x1eb20d2c5c9068a)) (q (w 0xa4c14c8797020a 0x11840d28b2d0efe 0x1c5e27e85ba834b 0x13ec45d482b8b52) (w 0xd0c1268578924b 0x2cb22bcc5c9068a 0x140c2dd4aad91ca 0x2c4e27e87ce957f))) (q (q (w 0x13e212804f0851 0x127c1fb83f30021 0x2c6c2514b4b8fa6 0x13c20584510f8e) (w 0x2d3621a85ab001a 0x3c402f80670951 0x2c6c24187e1034a 0x34c00687d3090a)) (q (w 0x13b458c843f086a 0x8c58987dd169a 0xde61bc8426834b 0x10d42d58b531111) (w 0x1dfc59686dd0cd2 0x13f43e7850909da 0x10d42dd41a5834a 0x166c5a6c5ab1627))))) (q (q (q (q (w 0x2c4e2cd8b1296af 0x2c625acc4311631 0x16ac027840b1696 0x2c665ab87dd16b2) (w 0x1f1c5a982fb11e9 0x17043cb8105057e 0x23d62d584351346 0x1f2c2788aad1669)) (q (w 0x268c47a87970b3a 0x30247ac5ab086a 0x17c07780f1021a 0x34c21a89a3053a) (w 0x1400688f50efe 0x10aa086cb190b56 0x17040788581008e 0x34c21a829b1646))) (q (q (w 0x4343d685ab001a 0x16ea086cb19087e 0x2ab62cd88f58b56 0x8c0868b130fb9) (w 0xd82086c1a50b56 0x10c42dd4b13918e 0x15fc47a4b198b56 0x16042dd48f5886a)) (q (w 0x2c8e21a85ab0856 0x245648a8361098d 0x23d4273804d1645 0x69408687cf06f6) (w 0xc52086c5ab0046 0x1814251854d027e 0x41c08084430c02 0x16a4011800d169e)))) (q (q (q (w 0xabc155887c834b 0x16a4006843f020e 0x29f20d2c023034a 0x2c3c4db42af8b52) (w 0x110243ec3430682 0x21f455084418b36 0x6943e382af08c2 0x215a0d2c10d0f86)) (q (w 0x1e5c3ee85791242 0x13f42dd859f0b36 0x1f0c1a081a50fc2 0x1f1a0d2c5a9021a) (w 0x1f742288579886e 0x24c458b48f58b36 0x1e5c3d6877f05fa 0x1c6414a829b053a))) (q (q (w 0x1aa449085bd0d96 0xd04234898110fa 0x23d42d48345067e 0x215243ec5790f86) (w 0xa542de8b0f0d5a 0x23d62d487c30b3e 0x15fc4dbc5411565 0x24d424a838a94fb)) (q (w 0x1b2436788390e12 0xcfc1a0893109ea 0x15045754b17868a 0x1dfc58b87cb1647) (w 0x13f453e85bd053a 0x1e5c2d484370f8e 0x1f0c43e87e111ea 0x130a0d2c10d034a)))))) (q (q (q (q (q (w 0x161c2f4887d84da 0x148c2dd85c50b0a 0x127a47ac59b0a06 0xe2c49a83e708c2) (w 0x2cb436d87091242 0xd0443085090efe 0x23d43e584ef067e 0x1a7247ac7c70af2)) (q (w 0x30420981111672 0x93419f83430146 0xfdc00841118f2e 0x128c254843f07ae) (w 0x17c09d80f2965b 0x2bc3bf8737053a 0x21fc36c84131086 0x44442a86a90d5a))) (q (q (w 0x14006833f0686 0x1e5c2cd87c70af2 0x286a088c7cf11ea 0xaac50787e10b4e) (w 0x10fc08087ad03a6 0x1d5c58d813b028a 0x1f4c08887dd165a 0x1f0c2bc87c7001a)) (q (w 0x15e62cf8a2a8223 0x69408681110045 0x23d60c3861c8223 0x283e4218b490db5) (w 0x14d438f82450ad1 0xe2c26983e707de 0x28ae1a2833f0682 0x136c0bf829d0385)))) (q (q (q (w 0x91402e85690a6a 0xd041f383ef0e3e 0x1ab436c8b0f068a 0x23443f0405d90aa) (w 0x1c7c3d6813516aa 0x1eb226dc2450486 0xaa4155892b0666 0x5c40b681df0f2e)) (q (w 0x7143f0817f0326 0x1d5c14e8b550386 0x136c27787cb0fa6 0x28ac02e838d00a6) (w 0x1a2436c8b0f0d76 0x1ac435688390cd2 0xd04507877f10aa 0x4343e18023067e))) (q (q (w 0x8e08881a50f9e 0xcda02ec2c704c9 0x163c027410d8aaa 0x8c3ec41118b0a) (w 0x69616e8afa8047 0x2821c6c011163d 0x34405a8259081a 0x136e242849e8143)) (q (w 0xce2468c0111639 0x283e11781bd042a 0xe32587c52314e1 0x23421c6c3f30fa6) (w 0x8442b348d18fa6 0x120c06983789637 0x23a623f88e886f3 0x2342580cb010825))))) (q (q (q (q (w 0x111258ec47f0906 0x181a58fc4810bb2 0x1f52596c3d707b2 0x17123eac0cd11fa) (w 0x22bc24848fd8a12 0x167c47783a1073a 0xc8a59ac49f052a 0xa743bf822911ee)) (q (w 0x1f74248859b115e 0xbec15e8105012e 0x4ec3d6871f0e6e 0x12a409281450286) (w 0x127c59a8797049a 0x25e3ec83a1073a 0x41627e88430f9d 0x17f2248c2fd0505))) (q (q (w 0x1c5424f8461061a 0x15043f085c90d1e 0x1f7449f824d0a6a 0x167c2cd859d0f2e) (w 0x1f4c2d484fd0b76 0x1f82347c3450686 0xd04240871f8faa 0x1c7a39bc4610686)) (q (w 0xd0439b88d1090e 0x2c743e184610686 0x1f6404b849f04b6 0x1f0c4ed87e084b7) (w 0x1e5c2cf88af11de 0x1b5436c86cb1262 0x1f2c3bf8843030e 0x96c2e285030a12)))) (q (q (q (w 0xcfc1a0868f0f9e 0x25e04b87d9068a 0x111212dc40b009d 0x2b12347c57d0b02) (w 0x25c2dd838d0baa 0x1f6458387dd0b36 0x8c222838c8e3f 0x25c38f85850b12)) (q (w 0x16a408285ba8b13 0x1b6414381870f9e 0x107c35886ad0cd2 0x1f842cf80cd061a) (w 0x234439b84810f2e 0x118458e83d70f86 0x1f641a183410b12 0x1cdc3cb441f812e))) (q (q (w 0x1f0c38fc8fd0526 0x1a3c2dd4737963a 0x8e3ec80230a12 0x8a2e0c5010b81) (w 0x107c3bf87d90e6e 0x2342011c097071a 0x1f0c2c483d70e3e 0x107c3bf80230b56)) (q (w 0x19da011c0970fb2 0x8a1c6c38f0d0e 0x1f6421b809707ee 0x25e14e8ab88047) (w 0x2a1a1c7c2bf04c5 0x21d42fd441f8cd2 0x19de2e989fa8b13 0x1f0c3f084691059))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c2cf8b0d11de 0x1b6c36589211262 0x1f3c3e581050daa 0x142427e85030efe) (w 0xcfc1a1829b0b8a 0x1a1e01187c7068a 0x1f0c2d3861d0fc1 0x1f1c1a08ab90b7e)) (q (w 0x61c34387ad0046 0xa542cf84fd0f9e 0x1b5436589310f2e 0x14243bf8345020a) (w 0x41619f85030f96 0x16ec2ce8b170f95 0xa743bf82950f2e 0x8c3e381050b8a))) (q (q (w 0x1f8447a87ce868b 0xd041a285a70b52 0x1a1c3d680230f8e 0x4142e2829d0efe) (w 0x16ac22085ba868b 0x1f1c08283450f86 0x10d458841058046 0xd1608280230f8e)) (q (w 0x28ac27789b10f95 0x114442187dd0efe 0x244435686890db2 0x16cc2db87e10f9e) (w 0x1f0c1a285a70b52 0xd0c1a08105086a 0x16f2011c0230f8e 0x229a082c59f051e)))) (q (q (q (w 0xdfc212434185d2 0x11065968566868b 0xc9a011c0230fb1 0x102c2144687825e) (w 0x1c7e23d84168d1f 0x1cde2d085d31581 0x19aa3d6ca510969 0x166c2de47cb84be)) (q (w 0x1f5653e85bc8fa7 0xc8a3f0c4fd0fa5 0x2d413c48438452 0x296a43ac5a502e2) (w 0xfcc54d48d1890e 0x212c14248f7873a 0x10a41bd8a9893b7 0x1972214c5b1084e))) (q (q (w 0x2a9c14282f5011e 0x95c13a4a2b8502 0x8b444d4a5182e2 0x65411781c29137) (w 0x29f62d684e094b7 0x28441b581a30721 0x15042d684e8950f 0x2a6e01781769533)) (q (w 0x1634261862503ea 0x2b0629188a70bce 0x702562c2e90e69 0x29c2583c1c5041e) (w 0x185a588c1df1232 0x23a258bc0a90162 0xa9c0ef48e98816 0x2c762f585e703fa))))) (q (q (q (q (w 0x2aba3acc75904c9 0x1872557c5af0816 0x16a43bb876706d6 0x1d7a30ec1490b4e) (w 0xe3a30ec61d086e 0x20d21c7c1470296 0x334596c6671242 0xbcc2358b35909a)) (q (w 0xe3a59cc2b3066a 0x24de3a782bf126e 0x1c025a4c6730649 0x21e420e47018802) (w 0x135a5a5c36b1422 0xdac26b49cb9396 0x23ba5a9c14d0292 0xd5425c4b55886e))) (q (q (w 0x2d6e0a6814716b3 0x2225aec127064d 0x23e25afc3fb0286 0x14a44474b618cbe) (w 0x2d9655c876e96c7 0x6225b3c2950edd 0x2d920c4c5af090a 0x2d4a5b2c5a316ce)) (q (w 0x2d6c3b14b6989da 0x1b2c5b5c4ed0a06 0x16a43b38b690daa 0x2d943ad88890b8a) (w 0xfec2544b658ede 0x2d9c5b24b6d8286 0x2d9421b876e96cb 0x16f430e875a96cb)))) (q (q (q (w 0x16f25b3c8af0b8a 0x241c20c4b6f8a12 0x1d8c0b8895a920f 0x24d435686d91422) (w 0x1ddc3b3846906d6 0x235c2c385a70b52 0xa4c55c875b0a12 0x2d943af85a30292)) (q (w 0x1b6c490898096e3 0x1d9c279836b16a6 0x16ac2d487770eb6 0x1d2c14a85bd0b4e) (w 0x168c5b2875f16e2 0x13f45a9876696cb 0x2d9427686650db2 0x2dc6066828496cb))) (q (q (w 0x2d960a5814916ca 0x2d943ad85a31571 0x16b44bf4b65852a 0x1dba5bac54116e7) (w 0xa5455c4b6596ca 0x198c2fb4b778b3e 0x2dee1df836096f3 0xbcc11181450671)) (q (w 0x19a43218af91366 0x14245a9874b0dba 0x222c3b382ad09da 0x2df65bb875b0b3e) (w 0x10dc47788f90eed 0x1d4c2cf814b0292 0x2da43b34b7f96fa 0x199436c8b6709fa)))))) (q (q (q (q (q (w 0x167c5be875316fe 0x19aa5b3cb770eb6 0x2da60a6814b0802 0x2dc25b3c29516cd) (w 0x1d7a5b8c14b0292 0x1dcc5b38b7d88a2 0x14941b04b6596ca 0x2942292c4c3098e)) (q (w 0x2d9e14585a5059a 0x2b644e489b512a9 0x27265b2876e936b 0x2b6627183df1265) (w 0x28445b2c8e516b5 0x140c27e87630ece 0x2b9a5bfc4ed0292 0x178c3a98a290536))) (q (q (w 0x51c0a58263071e 0x1b2c46289c90e9e 0x17243bb85a70cc2 0x2dc43308b690ede) (w 0x4e459c875e8bc7 0x1d4c396829b055a 0x99c131838f015e 0x27243a781470296)) (q (w 0x13b45b88661118a 0x17122f1c76f0bc6 0x4e419a472d886e 0x2ce615988e09453) (w 0xbcc11182b30665 0x188c57c89b304c6 0x51c0a586690c86 0x1dba5b4c9c90e9e)))) (q (q (q (w 0xdac4d44b7196fe 0x16a43bb876716ff 0x5245b885bd0b4e 0x1dbc2cd84010296) (w 0x1dbc14d85e30ee6 0x26cc18f826296e3 0x19a4321862315f2 0x52c2798b530dba)) (q (w 0x2e064e4874f028e 0x24ac1798b750eed 0x27243a7814915f2 0x231445c826295f3) (w 0x51c0a58af90cc2 0x24aa57cc9c90e9e 0x174c33587770cc2 0x5340a581490b8e))) (q (q (w 0x1d9a0a6c9c90e9e 0x1dbc2cd8b8115f2 0x10045b88753029a 0x1d2c0a6c5e30ee6) (w 0x2d4a57cc76f053a 0x141c3b3876316ca 0x17123b3c4ed0a02 0x1d2c3b385bd0c3a)) (q (w 0x1dbc2cd8af9029a 0x2dc43a985e30ee6 0x178e2a48a14829b 0x19aa30ec3d70951) (w 0x13f43ea47678b9a 0x26de27e89b68fab 0x2df249bc9c9126d 0x24dc1798605090a))))) (q (q (q (q (w 0x15f40a6875b0b56 0x260a49bc59b0ee6 0x121442886050186 0x1d6c2d581490862) (w 0x21462c0857d029a 0x21443af812f126d 0x1d3c1c78653107a 0x1d7e2cd87731392)) (q (w 0x24aa428c4f516b5 0x5241c78653107a 0x1d7c3bb89c90e9e 0x1d6a1c7c59b0ee6) (w 0x1d7e1c7814d012e 0x1dde0a684350eb5 0x1b343bb8b6b0b75 0x5343ad85ab0cb2))) (q (q (w 0xc7c4d94777871e 0x1b443348643122e 0x13b4281876310a2 0x1ddc13184350b76) (w 0x16ac0a3814b0292 0x1d2c1c7814d0eb6 0x51e4e4874f0ebe 0x1f4c2188b7d0ee5)) (q (w 0x16ac28482990b8a 0x51c3a9814d0eb6 0x52e21a85c48293 0x1d4c14d814d0eb6) (w 0xa6c3a9414d828e 0x21443688b69028e 0x53427685030ec6 0x5243a581470ea6)))) (q (q (q (w 0x52614d8888828f 0x158c2b583d90a9d 0xe3e0178360829b 0x15aa0a3c1470edd) (w 0x129a3a5c52907ee 0x231a3a7c14307f6 0xacc19d475385c6 0x1d7e2cd888e8eb7)) (q (w 0x4123b1c5a71111 0x16b43ea476f8b4e 0x1dde2d48ab08ee7 0x296a3eac5a1161d) (w 0x1694528485189fe 0x21d61488874926f 0x2b52382c1270e09 0xea447b4983801a))) (q (q (w 0x19e1f9806691ef 0xaa4d9c57b14a5 0x4bc539402b8b46 0x29462ce8ac09393) (w 0x29da529c5a314f5 0x11a42b74a5b89e2 0x13942c384e88adf 0x13a612c887489cb)) (q (w 0x294243ac4f111d9 0x168c57248ed8a06 0x29ce2cd886494a3 0xfa402a8b1713b9) (w 0x51c1c5839107da 0x111c227839a93bb 0x246e256891a94ef 0x197253dc7cb0825))))))) (q (q (q (q (q (q (w 0x81414f808f147a 0xa140d3826704c6 0x19a43218623122e 0x8160a38187049a) (w 0x8140d381e504c5 0x61c12686430c46 0x83430981a6840b 0x21d40c384f1147e)) (q (w 0x28f40478614853f 0x99c25c82850042 0x18ec46286cb107a 0x12b4011824d0c7a) (w 0x51c0c384f102be 0x81400d82668043 0x816011824d0c46 0x81436883830971))) (q (q (w 0x193401081a90707 0x12b40c384f109ae 0x14340af824d053e 0xe0a010c14710ea) (w 0x135c0d488750a1a 0xa7e256818709e2 0x1ec428487810ef9 0xa545bb88610b7e)) (q (w 0xe0e2cd87b3086e 0x1f4a309c5d5117d 0xa54015865d8a12 0xba445f88a70b0a) (w 0x1a7e34f8a108f03 0xe0a430ca870971 0xe0e3c0873508a6 0x276a3c0c3bf0bd9)))) (q (q (q (w 0x29da4edc83d1072 0x28fe0a38413162e 0x2ac61338b3b0971 0x134a484c90909a9) (w 0x2b0625684d386d6 0x17b252ac80714a9 0x286a56ac52b05ce 0x240c2a481fd163a)) (q (w 0x179c2948a550902 0x1d9440388d110ca 0x10cc3a748d18ba6 0xa4455e4a1b890a) (w 0x3400280c0957b 0x2be61b5841a95cb 0x2c3e06382550509 0x51c305862b0165))) (q (q (w 0x34405a80ec8167 0x12d40f585208c57 0x128a5a9c5730972 0x33c059461d8c3a) (w 0x11c2134b5b818e 0x33414340438086 0xec424c4b65861a 0x27460a389d096d3)) (q (w 0x60a3b6c1470ed9 0x51c3054183828e 0xe0a380028c17 0x185a201c1470805) (w 0x51c3084617828e 0x18560a386148c23 0x193a326c1470c99 0x51c324464f828e))))) (q (q (q (q (w 0x183e0a3860e8c93 0x22b2313c1470c4d 0x51c53148ad828e 0x7360a381cc94c7) (w 0x1d62515c1471455 0x51c58b4759828e 0x25d40978938828f 0x185a58bc30108e2)) (q (w 0x29408f81210072 0x4825b5c0ab0216 0x3ec01cc11f0072 0x18b45b580a9028e) (w 0x12645b483cb0736 0x1b0c339862f0a1a 0x1854326411f8cf6 0xc9c011811e8797))) (q (q (w 0x8ec2fc85cf162e 0x11c418085fb025e 0x19ee1f78728823f 0x1b0e20981470735) (w 0xc0408f8a6b0e35 0x7bc2b2411f825e 0x185431b4a6b83f2 0x22220b4c1690c6f)) (q (w 0x11a42fd4b178862 0x2bce2568af296d3 0x2dae2d385a9102d 0x5400580110df1) (w 0x185c1cd4b718ff6 0xfa41b3838a96fb 0xc2c5bc89169703 0x99a5bcc18d0a72)))) (q (q (q (w 0x178c4bf4b8382be 0x70c01381bc8bc7 0x160e2c88582970b 0x2e1e0a284330951) (w 0x13944a8c15112a1 0x34c02180ea9713 0x10a41bf84269717 0x99400f81688853)) (q (w 0x1ac042416984c6 0xbb2035c0610462 0x139a042c1cf03ae 0x65e2d8819706f6) (w 0x2c82104c2090a79 0xd445be4231857a 0x16342ca82b086f7 0x263e0bf898e8563))) (q (q (w 0x145c28a84fd0eed 0x17a25c6c81b1643 0x2e3e28985190b42 0xe8c260838f0985) (w 0x207a28bc5170a26 0x2e4628984510bda 0x138a023c0471265 0xd542094b9389f2)) (q (w 0x2e5e22e8742972b 0x269e2bd858b134d 0x5d452a81570e01 0x9cc1d483a3075a) (w 0x180418d4b99817a 0x269c5cc8a650842 0x2f407480f30186 0x76428a8519004a)))))) (q (q (q (q (q (w 0xeb41d483a303ba 0x269e1968b908843 0x144c28c85a30bd1 0x10cc4d38b709733) (w 0x269e1d683a90746 0x2e6e2c585f1172d 0x26825cbc0bb172d 0x12345454b9d819a)) (q (w 0x2602545c3ad0752 0xdac54584690d5e 0x2e6c40d843716e2 0xbcc1d683a90746) (w 0x1fb41968b99103e 0x1abe5c68811134e 0x5ec38081b51319 0x29545cb827302ae))) (q (q (w 0x269c3f686af0b4a 0xeb41d483a303aa 0xcc45c688110842 0xcb45cc881f065e) (w 0x3cc0da817a8d5f 0x10840ea8b9704e6 0x2e344088b99103e 0xcbc198832d0d5e)) (q (w 0x9dc04d8670836b 0x16945cb8add01da 0x2e6440f8421036a 0xcbc198832d0d5e) (w 0x3ca04dcb8d1022 0x6aa04ac0f1012a 0x1e340c389170cbe 0x13b411180530372)))) (q (q (q (w 0x90403a8118836b 0xcb419883a303aa 0xa0c43d826680eb 0x295403a878d02be) (w 0x41c477859d0182 0x25406180a30636 0x9340da80f101e6 0xea41d181dd03b2)) (q (w 0x204419882f3075a 0x171404d87a5171a 0x17a203ac32f1036 0x17440f40c18b36) (w 0x2e44038743171e 0x69c079815f0146 0x61c11184ed036a 0x19943208661118a))) (q (q (w 0x27a4061824d0506 0x1742e2881a80bb 0xbcc03a82430f1a 0x20441968331065e) (w 0x17604d87a5171a 0x2df203ac187122d 0x2dc204dc0c7019e 0xe8c40d84371722)) (q (w 0x17419683ad0752 0x144c28c80c080bb 0x167428185168183 0x2a6c26141079036) (w 0x41e08388068233 0x17440d85a70c05 0x8202ec5190a2a 0x1d4131830503da))))) (q (q (q (q (w 0x238c41e88c5049a 0x18f436584b70c76 0x6d627884ad02be 0x41c3c6805d1046) (w 0x13c4111815f152e 0x12da120c78d020e 0x114c5b8432d9202 0x1d0c1d683a90746)) (q (w 0x5142af84a8865f 0x162c2e285f1065e 0x302197c59f0b7e 0x3060ec881f1386) (w 0xcbc21b845116e1 0xeb41d483a30182 0x6d40d340c19036 0x1e94197c15f030e))) (q (q (w 0x41c27882230182 0x17602e88230f1a 0x174120828d0f49 0x16b4301405d8486) (w 0x41e3278a608183 0x144c28c859b0bcd 0x1745c688108483 0x130c54d84c080bb)) (q (w 0x108606384188663 0x144c28a83fb0ac1 0x113422d86928a2f 0xa02059c6110166) (w 0x22b22afc85312ea 0x7b425b467185f2 0xc5430141e983d2 0x1d0e21b881a8d5f)))) (q (q (q (w 0xe8c28a8245113d 0x193a44fc5130752 0x227a480c2b50576 0xc4c41647438e86) (w 0xc9244fc83910a6 0x90440f4885910a 0x9e405d82ee8483 0x1d0c4ca42ef84ea)) (q (w 0x13c419747439036 0x207e0278344865f 0x274a4c6c3551235 0x114412049a786d6) (w 0x145c3fd881b0483 0x7640ea87430492 0x28e4140451780ba 0x206c2d386ae8e87))) (q (q (w 0x7740ec85150a32 0xa543d241dd80ba 0x2e344088223065e 0x201c3c681dd1046) (w 0x3c2357c5170a06 0x19a421b81431296 0x1b4c50880530dba 0x88c357818705fa)) (q (w 0x1e340ee88230f76 0xdac28188070492 0x145c0ec805d03aa 0x1fea0eacb8d1022) (w 0x1eec1b581d511ea 0x7744118b8d1022 0x1e9202ec05d0f1a 0x20441118b77065e)))))))) (q (q (q (q (q (q (q (w 0x1e340ee8823171a 0x1fb428b8503100e 0x17628b850900ba 0x7562bd858b04e9) (w 0x146415982bf13f9 0x2b2c07541d98a26 0x17440d41dd8856 0x20e447189a680bb)) (q (w 0x144c28a856284eb 0x55c135451780ba 0x1fec21b85be8d5f 0x16452d494b8482) (w 0xfec0af8725134f 0x14242b383550f1a 0x145c02e85130a2a 0x1e9459088111387))) (q (q (w 0x9043fd894b0b3e 0x1a0c4cb80f09297 0x187c13a80c30282 0x1e341f383fd030e) (w 0x1454284856706d6 0x17428983a90746 0x204428b85b309da 0x1fb423484930b52)) (q (w 0x252c2d388230b56 0x16434586da84eb 0xfec0c3872509ae 0x159c1b5878d07ce) (w 0x17428985150a12 0x1fec256851709da 0x16ac40887ed04ea 0x201a13ac94b0b52)))) (q (q (q (w 0x9d628b82750a06 0xe8e25a895d0715 0x16ce28b85090f19 0x14642d3848d0c01) (w 0x124c1d683a90a2a 0xea447a88228753 0xdac2d982750f76 0x145c27e88110fda)) (q (w 0x16411486d28753 0xea43fd83fb0e4a 0x9d43dd87ed06d6 0x201c27e88110b66) (w 0x14542b385170a06 0x1e9202ec05d0a26 0x1fec457859f1386 0x13f4408805d0482))) (q (q (w 0x17628b8503100e 0xc92120c36b11e9 0x17213ac67d0566 0x21ec13143a98536) (w 0x144e1268075075b 0xa543d2815f03b2 0x204440383a90f76 0x142427e85030f1a)) (q (w 0x208c30182f30b72 0x146428b805d0b6a 0x57c13143a98a2a 0x146617e8a948a2b) (w 0xeb2025c04b06fd 0x201c03a83ad82be 0x1e3427e85031022 0x7641d482fd053a))))) (q (q (q (q (w 0xa6c3dd85170b72 0x17414a87a5049a 0x766127826280bb 0x298a1d4c60f0dc5) (w 0x89c0d645178c2a 0xd7425c45b382b6 0xd4c52745b982c2 0x19240c286108d17)) (q (w 0x172c15c85e48e4b 0x189e31386388f1b 0x6423d2c2f3064d 0x17440d46278c4e) (w 0x1eee3348b0a80bb 0x1f123f6c56d09a9 0x20e423580cd1096 0x33c30847fb8cd2))) (q (q (w 0xc940d08916900f 0x5fc0ab81ba9023 0x184437285209037 0x10444ee4823896a) (w 0x12b410281a89097 0x4d45a8420582be 0x252e058861091eb 0x1ad632386b508bd)) (q (w 0xe6a1ccc39908bd 0x14742f2495d8896 0x274e2008b949387 0x17da4eec2dd1589) (w 0x58c13549e985fa 0xb044e149fd8576 0x28e6129864c9387 0x293e1ab836716f9)))) (q (q (q (w 0x2df2530c2dd0675 0x2b6056844d08b6 0x2986146814514c1 0x298e0ac82bb04d5) (w 0xe6a183c5cf060d 0x7b416445cd8b9a 0xb2636584bd0e16 0x57c12681590995)) (q (w 0x15042578a7c8997 0xd9c3144a8b89f2 0xed61da845f0d66 0x18a622c844b0d25) (w 0xe620ecc2b903b1 0xa8c37b4399872e 0xa3413942a38502 0xacc35784c88d67))) (q (q (w 0x293a357c523114e 0x51a527c35106da 0x293c1cd841b0196 0x2a5e054840106a2) (w 0xc92562c5d5144d 0x32c20d4b218576 0x2e362a080c096fb 0x174c302857b0bd5)) (q (w 0x292421d845e971f 0x12bc2a08b9288bf 0x1541c84a498b5a 0x61c26c4b9186da) (w 0x2df61b68b7c89b3 0x2b25c9c58d0981 0x153448140a7814e 0x13e426040ad8b5a)))))) (q (q (q (q (q (w 0x287e0638a1e972f 0xa340a283190669 0x290c303431980ba 0x136426b85350aea) (w 0x12bc5cb4a43830e 0xc4602e8310972f 0x25220efc05d03bd 0x17448c494980ba)) (q (w 0x255e02e89569233 0x271a4aac05d12a9 0x17449f49c780ba 0x230e02e88c2927f) (w 0x242a50ac05d1429 0x174005490b80ba 0x1bee02e86fa8017 0x4237fc05d0dfd))) (q (q (w 0x17400a401180ba 0x1f4602e87d0802b 0x284a53cc05d14f1 0x1745294a1380ba) (w 0x29d602e8a7494a7 0x2942033c05d00cd 0x1745684a5180ba 0x8f602e823c95a3)) (q (w 0x2a3a4dac05d1369 0x1745644a8f80ba 0x2bf602e8afc9593 0x226a58ec05d1639) (w 0x174588489b80ba 0x2e2602e8b889623 0x2542035c05d00d5 0x1742f1495180ba)))) (q (q (q (w 0x178e12986f680bb 0x178a151c2530545 0x51439d45cb8b96 0x8c52745e38272) (w 0x293e00580168def 0x296217cc2f90c99 0x2a3437d4b9986aa 0x2e7e00a86989737)) (q (w 0x2c00a80110de9 0x24e07b80929743 0x3de16d813f15f5 0xf261e683c90715) (w 0xce419d82d90621 0x255418883349747 0x2e8e5d1822d046e 0xce419d82df0621))) (q (q (w 0x293a5d3c243174b 0xc42527c0150022 0x2ea619a833b046e 0x2eae46c80af0bc5) (w 0x22d20cec05f0339 0x168c16e8a8d151e 0x2c00a8690916b 0xc4444d8338975b)) (q (w 0x2ebe5d482e105a2 0x1f7a5d8c4ad096d 0x240a5d9c58b04ae 0x17ac2f6857b0aa6) (w 0x22625dac4a50ba6 0x150449f48998af6 0x2c0088b9e976f 0x5a40f18324973f))))) (q (q (q (q (w 0xaec326416984c6 0x148c2624bb9856a 0x9e25ddc34f0a0a 0x12e25dec153029e) (w 0x2ecc13c4bbf895a 0x265a5e0c1710b46 0x24642f6499787ce 0x2ed648c8bb49787)) (q (w 0x8e6117823903bd 0x1cd25e2c1470825 0x18025e3c1450276 0x94404943df87be) (w 0xaec0b182628127 0x2b60568bb49793 0x1d225d6c0111759 0x27c445b4bb588a6))) (q (q (w 0x6424f8c5a305ba 0xd5c1bd41918416 0x242c10881ba86f7 0x836106853c9797) (w 0x2f3636584ad0d15 0x2f3e2fb82090649 0x18a2517ca2f0649 0x2a40588bd18c22)) (q (w 0x2c41e54bd38826 0x275c20b43cb8152 0x16845c94bd586d6 0x2e4e56185050a46) (w 0x64648b81910bf5 0x28425ebc1b701e5 0x139a43ccaf910f2 0x167446a4ad995b2)))) (q (q (q (w 0x9c45e54bd98a0e 0x11ec4fc89a49797 0xdec20949a58b8e 0x1a7c4e749f990fe) (w 0x14044b94bdb8f3e 0x2f762a284e292e7 0x1a245efc0530721 0x55c0bf86ad0376)) (q (w 0xdac380887915f2 0x8bc4a484ff1026 0xd5425984010a92 0x1dc44ab82e517c3) (w 0x2adc2724be38bbe 0x25044a48a05035e 0x1dc45f0854109fe 0x55c38088130966))) (q (q (w 0x2f8c139816b0186 0x30c41385df0176 0x3f40ef41af93b2 0x16040b5861917c2) (w 0x9645f18abd04e6 0x18c02f87db019a 0x177c05d813b01d2 0x27640d788270ee2)) (q (w 0x8bc0c981c2835f 0x2ade22887fc8c33 0x1ad20d7c9ff035e 0x206c43c435b86b6) (w 0x100442888130e02 0x251c5c4481b845e 0x6dc38088130a8a 0x96405a827902ae))))))) (q (q (q (q (q (q (w 0x206c031805f0fb6 0x105448582d5045e 0x17c3ed481b8ee2 0x11a44248834928f) (w 0x114c45f8744957b 0x17ac4d2882697c3 0x33456a881b10ca 0x18c24d2c82510be)) (q (w 0x22d4413830d08f6 0x69409f8745024a 0x2f8e3de87fd019a 0x24845f08719124d) (w 0xccc23482f3106a 0xb7445a8243104e 0x3344128be30f7a 0x28320d7c1af134a))) (q (q (w 0x5fc4a8881305f6 0xb4c172822f037a 0x1f6a493c77112ae 0x2dc0e281bd008a) (w 0x24dc13980bf0472 0x5c43b88505124e 0x334404840113fe 0x3dc4ff40b7835e)) (q (w 0x2de05b87bd156e 0x2b0a07bc2e913d5 0x5c42d282790b22 0x2eec20949279012) (w 0x11ec41a86a910fe 0x5c420089270146 0x160a493c809104a 0x121c24087af0a5e)))) (q (q (q (w 0x5c42d282791782 0x6ec5e582128b07 0x242c29781930fa2 0x5c42d288650bce) (w 0x2f43ed805f0ba6 0xc7449388270b06 0x202427488250ee2 0x2d9c44d8a608427)) (q (w 0x20243b882130f7a 0x114c3a24213904a 0x1ff40b880f70a5f 0x84e41288090426) (w 0x84a2c1c97103bd 0x2de0d780b7019a 0x160a0d2c1450349 0x83c48589371406))) (q (q (w 0xdea0d7c1c1038a 0x10dc47e4213818e 0x2c1a3e8c0b70b07 0x162c5b749278a12) (w 0x2dba49bc59f04f2 0x114440089518b4e 0x1f444ec80b70b3e 0x18c02f869892e3)) (q (w 0x255c12c8927134b 0x1dd42cf827304f2 0x6c5ad49eb8176 0x10043808af317aa) (w 0x2c1c4b98814960f 0x8c23489eb02ae 0x1ffc25986090b3e 0x7c5ad49eb8212))))) (q (q (q (q (w 0x27ac4a88828960f 0x25c43ff89770b3e 0x20023e8c0b70fa2 0x162c2de497195d2) (w 0x5c4283859f04f2 0x2d9e4ec880c93d7 0x141c32a85870a49 0x14962cf8b5516ce)) (q (w 0x20025ddc4510fe9 0x1144283859f11aa 0x2f42928bbb13b2 0x149605b87d1126e) (w 0x2eec2cf8b5516cd 0x1f4405b852502e2 0x2ec4ab82728a4b 0x2d9e283872c926f))) (q (q (w 0x1d1c5b384530ffd 0x7140e0820f126e 0x141c0b884e9134a 0x1f4429287751016) (w 0x10dc4444525816e 0x9e42c5865c8fa3 0x249c4854b678b3e 0x14242e280df11be)) (q (w 0x37e5b3865d03aa 0x2be41c584630425 0x2df41b5882d105e 0x23344f941d58802) (w 0x6c059421393ee 0x1c2449a83910792 0x33c36486cf1072 0x2bcc38084b9018e)))) (q (q (q (w 0xd5420084ad06d6 0x2dc32e85248167 0x233622987f6905f 0x8c059873f0b06) (w 0xba405b85a902ae 0x37c41785251132 0x1cfa417c0b70a4a 0x100457988cd919a)) (q (w 0x2ec2c1865d0b52 0x37c0ab882f0146 0x1fd206fc0b70a4a 0x20be39e858308a6) (w 0x20ba4fbc89905d2 0x37c32e89f70176 0x6ba06fc525016e 0x24520d7c17111be))) (q (q (w 0x6bc031805f069a 0x141c0b884e9035f 0x149405b859f01be 0x37e0bf81c0816f) (w 0x84a292c6610505 0x16a42e0482f85d2 0x130c0168b7a8b83 0x161c5b74915898e)) (q (w 0x268248ac9eb122a 0x19724d0c373031e 0x169c46b49eb8b52 0x95c0b581de91af) (w 0x255c4fbc27704e6 0x1e9c2c1879c92af 0x2be25b3c0b708a2 0x2dbe3d087d713ae)))))) (q (q (q (q (q (w 0x1c0443c815701bd 0x2d9c3d440df8802 0x14240e04b67816e 0x2dbc0ab817f00a6) (w 0x1e7c4a6870110f2 0x7063d087a70802 0x2dbe05b85830f4d 0x1e9c5b389eb0381)) (q (w 0x2e0453b41c1816e 0x7435686170d12 0x1004059882d17aa 0x2dec4f587a096f7) (w 0x11a40e080c7019e 0x1e743d38b670046 0x2dc4a6879f16de 0x7044a887aa8383))) (q (q (w 0x2dc3d38b670b36 0x27ae4d887a68383 0x7025b7c59b11a9 0x2de05b8b6713d6) (w 0x70639982e30f29 0x2de0cf888d016d 0x275e5be836d13ad 0x240c4f5c21d1639)) (q (w 0x2d9e2d385d315e2 0x1d7a5c0c6890725 0x1c644d6475f8a56 0x105c35689210db2) (w 0xdc61b884770a6e 0x245628381711229 0x27cc173c2e71035 0x11ec41a86a910fe)))) (q (q (q (w 0x14140d7481b8802 0x21aa0d7c17109d2 0xb9e0d7880905ce 0x21ae24084870f5d) (w 0x27ca417c0bb105d 0x2f7c06f49ad86aa 0x1a241b5880b0c12 0x37e2008af90d5a)) (q (w 0x24562cf82931229 0x29ea4cbc9970ad1 0x2be438086a910fe 0x1c0625683550802) (w 0x19ac209825f0971 0x2f4a4f9c87f0d96 0x188449a4a7b96fa 0x188623b8367121a))) (q (q (w 0x277a517c2ff145d 0x188c0b44bbb8146 0x219c41641698cfa 0x2cd25e0c40106aa) (w 0x2f4e2358bcb85f6 0x1a8441c868903a9 0x2f4c3ff41d58d3a 0xea61d4851e97ab)) (q (w 0xd5438085e10969 0x2be435486cb095a 0x2a5c53d4be38802 0x11e423a887f1242) (w 0x213459a86610cce 0xafc200837d05f6 0x29ee3de87d906fb 0x1eba54bc0b7104a))))) (q (q (q (q (w 0xfcc0234be587ee 0x13fc4288b890ad2 0xa242fe84cf1026 0x2484334866b0e32) (w 0x87441a86b10d52 0xc6c12680cd039e 0x105441385c908f6 0xbcc19d82a70802)) (q (w 0x27fa023c2430672 0x1dc40a28047174e 0x2adc18e819f085a 0x11e54b8825016e) (w 0x8c2267c29d0b05 0x133c0234583918a 0x215c49187c4952f 0xdf6011837c9713))) (q (q (w 0x16742de4be7816e 0x16745504be98a0e 0x2f9c22887b297d7 0x2a5c5ea4be7952e) (w 0x2a5e5f380b70f7e 0x2e9a5f3c4cf0fed 0x14041564bed827e 0x271c10e894897df)) (q (w 0x237419c833b05be 0x117439d42df863a 0x12cc12182df17e3 0x14045f782990ec2) (w 0x14c4b542df97ce 0x51459f80f10146 0x3345f14bef886e 0x11c54b80b705be)))) (q (q (q (w 0x4e44e3833a85bf 0xb7e22882de97c7 0x2fce0a781510379 0x2e025fac4cf0fe9) (w 0x15a4356805307ce 0x85410e88570386 0x2eac39d833917c6 0x2fcc18e825d015e)) (q (w 0x25e442b4b818486 0xcec50782b302ae 0x2fcc18e88dd17c6 0xdac5c08bf1049a) (w 0x25cc12184cf0fee 0x2fd414c85090b3a 0x11c54b80b708a2 0xab43fa42df85be))) (q (q (w 0x12cc06680de91bb 0x15145f1897681bf 0x20544b9857f0eee 0xa64284824301be) (w 0x37e26787ff0eea 0x85410e89970385 0x1a2409c8be30672 0x20b422986ad0e8e)) (q (w 0x16744b9881506d6 0x142412180df1016 0x100426787ff08d2 0x1dd40238a970532) (w 0x93458040df85be 0x2ea43a382b3015e 0x2f640a28bed0c12 0x25e63ba82990802)))))))))) (q (q (q (q (w 0x25dc4cbc139174d 0x25e43ff82990eea 0x2a5c16f80df1052 0x26da023c047016e) (w 0xd41c940df8afe 0xa662c18660806b 0xad44d0814704c9 0xe6c32385d105ea)) (q (w 0x10044628bcd0cd6 0x2dc12680470bbe 0x2cb43e242df895a 0x14922c1c46b0727) (w 0xb7e05b824d05be 0xd22c1c0cd0b05 0xdb4356897b0d12 0xd6c209403596fa))) (q (q (w 0xd6e462887f0462 0x8c420983b50835 0x199c462887f1242 0x93420082830cc2) (w 0x17463b38712876b 0x642323c7c91069 0x214c4c085fb09a2 0xc49586391072)) (q (w 0x1a9434e81650cd2 0xbf420084131196 0xe55e80c7019e 0x10ec1cc82fb05bd) (w 0x2b440980470bbe 0x1dc43ec8047104e 0x6463a287fd08c2 0x117c2b68261179d)))) (q (w 0x2f34339871b0d16 0x198441e86690d96 0x11cc17e839b0506 0x1adc379819108ee) (w 0xf9c1268035028e 0x2bc3a2813b094a 0x11c2ef80b70802 0xd63fe84610fb2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,172880225866910014580533024839560841199636),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,810728206269186100),(16,108202661339683947062591529),(17,67),(18,846777897163235461),(21,9335079425378516115624),(26,337588190077174852147650275553386755702805),(28,10551960982613844508679),(32,128450951049373550557331463),(33,999917878961578119),(35,1135000021944303703),(36,13825794191),(37,126457663250575),(39,9076798002144061571207),(46,77078356160925530878091426),(51,1013429776952918153),(53,477901076598071986981486837893),(56,65894021054729772913016965),(58,1396172513494868009),(66,864795044384989340),(73,130869245478018421174206483),(74,972878685320405128),(75,136905573982377),(77,262470492369526738817313333252),(78,1878068121400131637),(79,8560118005452541927560),(80,118209647952019),(83,3911061060683189886982),(86,631425893117043759520488358045),(89,262474724200294789216874168356),(91,761166618121920564),(95,6936804533563372576901),(96,1148555359906750654),(111,140204444655847),(123,1139511872942538909),(129,1914087020935282696),(130,1121531562716307637),(131,33551602663459632861003820),(134,8818611126460476784800),(136,1130525566757953671),(140,4949492321115697447288962570092712),(141,4624929188316085767854326434472084),(143,572010483352567861),(153,38386973733877892142907421),(163,1842008535035191302),(164,1139547611432943809),(165,136904768676024),(166,9372008966515296960686),(179,10773132750418941878276),(180,589385676195812714953657517110199597547526),(187,810742502202318980),(188,1026919682631073957),(189,1026915284316102788),(190,1026919682631049348),(193,2150190453584585897409895756611588),(196,1148557008301646014),(203,8560329705974398263431),(204,75264709141079201391853767),(205,126455112851590),(206,1035923583149596809),(210,1139534413736353961),(215,9335151505512542412969),(217,101716705206406),(218,10957937993567776972841),(224,9334903780586948034588),(230,307041168527758110209454997532),(234,844307147164235826579691405378),(236,1387177408666705956),(238,4990042280206309504228330138943636),(239,102266259734690),(244,13134550210374361653293),(258,71951727107389222547481934289145503782),(260,1648378493358686257),(262,1648378493358686271),(265,5131915150795910010459567774384196),(267,14093884496543492988990),(268,74357498236005667501834374),(280,1387144422915194909),(284,102266461036706),(285,1720444883154198590),(286,106115355779234),(288,4685936918815998222377),(301,9076798003793396162695),(313,846777897163456660),(314,1950162546862833712),(318,76471679362599595298521236),(332,1400655221797306397),(335,108209781791927237704228900),(337,15238406774650147659814),(338,126035017979635242799349786),(342,136904768757953),(343,140204444541150),(344,1022421581635739802),(356,4650135511410566546577432805108820656108371996),(357,13208337187768711561257),(371,5172640921553458016502475708358678),(375,5111771392894694571468327621066916),(376,1135011022027219100),(380,14905446628856175214636),(387,210015244501051),(392,1148524020670759074),(393,1720444882952806462),(395,17047224511),(396,77077322904563873509294228),(406,267426484283635801780595769380),(407,4685936921012739637289),(408,604186074354943536044875022504),(414,80273342496835),(416,139103590326429),(418,609136020754362200886062203014),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(429,38091769213435473229577180182056295110529702576148),(432,13691822212),(433,15302434948),(440,38387232159450403762200638),(442,12027736550504854511622),(444,1013428677844263047),(445,32039854985039649364393990),(446,563008233376587829),(447,126457663250566),(449,1139547607808778304),(454,11843278113667941957640),(455,13691822245),(457,423386198091120662),(460,1567320846488952860),(461,15053020595190753755202),(463,923326993851793540),(465,32644834507279763107266628),(466,932334193106534532),(468,32947139744644019507281964),(469,986377388634980484),(470,11474329710398611537961),(471,119860593524899),(474,168797668211063805467353349482102120431636),(483,13208337187768711651407),(484,1477237858758156356),(485,262463237744585288282276012038),(495,9408965512753544028359),(513,32039596730626465721270276),(514,1878038432035807252),(519,119861130453138),(527,1400689310483333182),(528,1540282755446358035),(531,999917878962077846),(532,549710667369995814319500083332),(534,12415664168),(535,9076798001593969721415),(544,9408911464059450671280),(562,122408425186410819356295234),(567,193520556695584),(583,628947897160002727845331353750),(584,1396185707835703318),(589,74357239909522245437104278),(600,15436906723),(610,1062977070777794724),(612,1139540463466348708),(613,421971238626495623837709520239032994414596),(615,16711950505),(617,13208364209916567371863),(620,13208364209916567142441),(621,1148541614534877392),(622,2398355979149968146454),(623,169878909001766),(626,1071984270166769830),(628,125906229469331),(649,3800308535349970542628),(650,11363649245956354228265),(651,2150098845719447346883892655210500),(652,314468205850118609733897420808),(655,1639370194458083372),(656,1639378441399271468),(658,228702579736598),(659,9003056068993060610221),(663,16644276321),(665,1135037413527748780),(670,1648378493358686254),(671,1648386740299874350),(679,1144045712428351662),(687,15238406790593871593510),(695,38386973832971928358617110),(700,9187347846801680384148),(705,53332152950834),(708,38387453493361538668937248),(729,89464348029149190027550728),(732,13134550210374361489413),(736,9187577554024525136041),(737,9003056068993060806820),(738,136904768684216),(741,1860055372158091323),(742,123315119627687931564097602),(744,14130777971496369930290),(750,1144052860663316666),(753,106113677393948),(758,16980476092),(760,1098984424098644125),(771,140203706269886),(772,138553766936645),(773,1751936540138848260),(774,1121531005711491109),(775,1751958533056086060),(776,1787965337157812228),(777,139102919237789),(778,1823994134176776196),(779,1842008532686258180),(780,8560118008751278063751),(781,1878069772278399036),(782,123709555335328),(783,463922444504473622),(784,572025877991907393),(785,3547445),(786,9187541525778134745284),(787,262474118076930293647676858374),(788,1783494179029631042),(789,7969961814929628725395),(790,3350811),(791,3383583),(792,30528845325002498646450198),(793,3547423),(795,1319590975911280644),(799,10957658747848140128288),(800,3481897),(801,3547433),(802,14499618272979467206722),(803,423386197889794070),(804,1783483730447679532),(805,14942340130748496445506),(806,1819512527466643500),(807,1842030525603495980),(810,1121531562716569781),(811,160950945671151468505186172948),(813,2793781),(814,1139547611432681641),(815,2548009),(817,3137847),(820,3547447),(821,1878068121400131634),(823,170432557203494),(824,2150158270771006118245676999983148),(827,140204712960188),(829,1134986279256858705),(830,3547457),(831,80273342496875),(835,1441205211435089980),(836,3481929),(837,1603338648727339085),(839,9076798003793396162710),(840,756685010740740136),(841,14610298737421724516418),(842,1026900988382969956),(843,864771401797632064),(844,1134987379439861884),(847,1535784104560877606),(849,3514709),(851,7424248318089640411995964524838950),(853,9002839869819446468756),(855,11364333886018043682836),(857,869298094323564692),(858,307041169819174324852864073756),(860,1143994578694602878),(863,31435650401713008331194376),(865,56494339979130904604181674308669972486),(866,9408911461310067622054),(869,3416421),(870,3481957),(873,3800484181232660586504),(875,3449191),(876,3481959),(887,963850593599782998),(890,1035908187637710950),(891,3911115115426409390098),(892,1008886589873487968),(893,626466575771392427262316134560),(894,572024229395562561),(895,9335151482972084224162),(896,4501469480277925863446),(897,881506399244266231986032812052),(898,391848905266298909),(899,107598382910851808959569961),(900,3514697),(901,126034354072493372836585513),(903,3137845),(904,1134992872366907445),(907,1121531563521925336),(911,1540300897388216390),(914,2150098843603384418182525842767876),(918,136904768757944),(923,17114833125),(929,108210298305266001851695142),(933,1139538264174731440),(935,123709958062225),(937,139101979811997),(940,51177427936563469212387987540404125700),(941,869295894964731965),(943,1148557009912037549),(945,1148557009912266936),(950,51177427936563469212387987541813526534),(951,1148554809747972277),(953,140204444541112),(955,1121527164670107874),(960,139101979844796),(966,1711436585125765173),(972,604183654732200676539210301577),(978,1441256888481579040),(982,881489781753752353368714264644),(983,136354073264332),(989,238050106417205),(994,170430141308978),(997,126035018141776923609833493),(998,1071984270032773325),(1000,1139547611433017528),(1001,1139547611433074872),(1002,139103590383803),(1003,1035926876180766772),(1005,136349240836228),(1007,9408979023552426016954),(1008,1139547611433066680),(1009,14942340133497879494722),(1014,13208422760010325221414),(1021,1950285694312833089),(1027,14647106643978392584196),(1032,792375319292019495444523851813),(1037,344406966341222617352588633195678148362262),(1039,74357424408491479600349390),(1041,3969701442674456415904330652360672586038820868),(1045,136905574113496),(1046,1540287703718486098),(1047,626453277144533169046731505732),(1048,123709554950239),(1049,210015244755038),(1050,188022797295638),(1051,9408812373322977894598),(1052,3383639),(1053,2810185),(1054,3383607),(1055,3416445),(1056,140203706269907),(1057,96716463925156081215733777),(1058,8043501078399339872396),(1059,1589840493758890006),(1060,12655038445049581412374),(1061,6652892824721726693291896588279829),(1062,170430141284405),(1063,140204713124076),(1064,1040432680737775752),(1065,3383679),(1066,22951944259),(1067,22951944262),(1068,1040471),(1069,1062948476562669620),(1070,1067452076055625780),(1071,16443154556),(1072,59490174161313986950119928489811935273),(1073,139104798802156),(1074,140204713083068),(1075,188571747647508),(1076,1715907196182986784),(1077,1148554259522642124),(1078,1121523865060114472),(1079,274854729019115366590001463342),(1080,1544788004810915872),(1081,139653278580805),(1082,1612349146651205673),(1083,12416622632),(1084,3800484190580791099414),(1085,2548021),(1086,604186074354943536045479108789),(1087,3416405),(1088,1616862093402554430),(1089,1445708813008764960),(1090,1391648023146627120),(1091,11400380605617169367072),(1092,1139547611432943800),(1093,136905574113464),(1094,12415565864),(1095,1148557009576886460),(1096,1720444884831944769),(1097,3137857),(1098,123709958062287),(1099,101715294879772),(1100,1112492474403037332),(1101,869296994543542434),(1102,869298094524932256),(1103,15237582618667923464254),(1104,1139548161053663293),(1105,136905774579798),(1106,136905640345652),(1107,16980418748),(1108,1139544861982556339),(1109,139104060145843),(1110,262470492037476332793191841836),(1111,1121530462735098040),(1112,16980549684),(1113,9002857885867424587923),(1114,9408978994412817653929),(1115,139104999710901),(1116,139105000128573),(1117,1121530463204991192),(1118,140202833805519),(1119,139104999612573),(1120,73752887558569537844977832),(1121,105015844151461),(1122,3416373),(1123,16980222140),(1124,3025572302003441532948),(1126,126458870857830),(1127,31435797993681095894532116),(1128,77078356160953570975031396),(1129,1724914395571945504),(1130,1148554810553598136),(1131,1148554809747873961),(1132,810736450055700532),(1133,963858837386477632),(1134,9187523509178185056352),(1135,1044936279962443912),(1136,16980082797),(1137,3383655),(1138,2941285),(1139,9261373529272213880982),(1140,1139534415481462938),(1141,1139541563179573424),(1142,1139547610291798184),(1143,1148554810553467064),(1144,115465033918152339079282710),(1145,1139516820946288797),(1146,11806353092076256960529),(1147,9408974512256620175567),(1148,1396185707835703334),(1149,4685765761686709780512),(1150,136903694680233),(1151,1441221706257014832),(1152,15089914069593136472110),(1153,1148557009711120606),(1154,4686022485557972975654),(1155,3468379744108309430294),(1156,108210298332288151586324518),(1157,1139514621721690274),(1158,1720444885033271361),(1159,169328817643556),(1160,12618144956902162448454),(1161,2793801),(1162,136904567070889),(1163,170428463489062),(1164,1139514621251829917),(1165,107598235332395619655786537),(1166,40878142403238244656329589621535522848),(1167,109413085282471),(1168,3514711),(1169,2810167),(1170,1121530463137865944),(1171,9187307307257403048072),(1172,89464348029142593159110694),(1173,1396185707835727910),(1174,76473634987712128990462130),(1175,572025878662783014),(1176,13134536697924198768681),(1177,117661570228358),(1178,188022797295686),(1179,6789217066326187851933),(1180,19647332235247982129446932),(1181,130857454665901),(1182,1400671166997774358),(1183,9298230997419579539660),(1184,1148555905367113890),(1185,1071984268556165296),(1186,572008835561537558),(1187,1116985626119446660),(1188,9298230997419579277484),(1189,14647012061239258005510),(1190,125356405727284),(1191,15302434981),(1192,1148554810553204905),(1193,940942028867007175288410374204),(1194,869298644079460514),(1195,604170356437472921030434726036),(1196,105565935485101),(1197,9335151507164830122148),(1198,15053106172379766816834),(1199,1026924631305814181),(1200,1878038431565905940),(1201,13171443665532405186568),(1202,14362534021),(1203,139105000169660),(1204,98966516277300),(1205,3837292100988501655560),(1206,1860056471401144342),(1207,6936696433976766767237),(1208,9187509996179675922528),(1209,1121530463137497257),(1210,1720444882952634419),(1211,138548935098465),(1213,3210102802481169088534),(1214,170430141308966),(1215,1148557009711120574),(1216,1540300898059345990),(1217,9187514495383337353363),(1218,1540278906014556182),(1219,10920927384338228887560),(1220,9076770979996205498463),(1221,170434436153382),(1222,13134550211474074542121),(1223,9076870067985173766183),(1224,936841641964216462),(1225,391858252256002086),(1226,136904768684201),(1227,9408708773486366310557),(1228,170428664815654),(1229,19647332235247982129479712),(1230,9076897086833086128283),(1231,7084252354570109820981),(1232,31435871731117794428895239),(1233,1121531562716496053),(1234,1135000024628928636),(1235,3800484180132679155729),(1236,4685864852974482112550),(1237,130857454641328),(1238,102768029566522674046083154),(1239,76473745600617077198487733),(1240,139104932896952),(1241,76473671809121789301661864),(1242,9408708773487171616928),(1243,140204444541154),(1244,1121520016703291573),(1245,74357239914028594649227462),(1246,9076811514592278274246),(1247,1540353673946349638),(1248,139654620504151),(1249,14020088513049668362285),(1250,98966516506676),(1251,869298643609600157),(1252,572017632325673008),(1253,257522661627167870579594543126),(1254,564557484216872355952596328596),(1255,12544812889799420968980),(1256,314470321470415540720478142508),(1257,186923755429908),(1258,136904701575352),(1259,3837314625583708176391),(1260,8523849815),(1261,1860038328989302806),(1262,1139514621720789020),(1263,32644834507279763241467924),(1264,1013428677844263072),(1265,123709555318944),(1266,1013430327178879136),(1267,1144052858179518559),(1268,1720444884832075841),(1269,9335178535360334913698),(1270,136904701649080),(1271,7121298997547902492832),(1272,1139516820946329748),(1273,1032478868838883080231222542389),(1274,7221164292126739657100525423853604),(1275,604171565474004528048507207828),(1276,8458027275214931626078583358898182),(1277,139105000005820),(1278,11363649248705133256724),(1279,16644276349),(1280,9076843046387410083975),(1281,1022420481855627428),(1282,140204511650014),(1283,1022418282630906004),(1284,9408965512751396298927),(1285,12101532530699741241361),(1286,31435871731117794429026326),(1287,70124818809619494066225312),(1288,1612345298226176038),(1289,9408947493955041632418),(1290,1139516821281816738),(1291,9076870068535266418886),(1292,1720444885033214017),(1293,140202833797265),(1294,4686035992508765700128),(1295,170430141284371),(1296,1148557008100319422),(1297,9408956492909435797708),(1298,139104597016763),(1299,1144034165945630846),(1300,869299194305118365),(1301,421967749342159461738097653846165642330116),(1302,208924121587772),(1303,115464222261428487545389103),(1304,1720444882952527919),(1305,37480722203628425615786028),(1306,37480722203630075017445425),(1307,1139542110049312935),(1308,1819512526996881452),(1309,1396143375564267558),(1310,13208337187768711176199),(1311,6896281737849373187761348664532998),(1312,13208337187768711766095),(1313,886458769288191744479477678121),(1314,1148545463832150192),(1315,13134568226422474448964),(1316,140203236565158),(1317,1139514071965794452),(1318,210015244607582),(1319,981897982156111924),(1320,77078356160925530475372706),(1321,9335178503470605254818),(1322,1026940575633997924),(1323,1144020420103487504),(1324,1603340298196131908),(1325,3800484180132679155720),(1326,140204712566957),(1327,269902968788186869195566759980),(1328,1139534413736353968),(1329,11363487112520941248532),(1330,981902380337037398),(1331,38387896201692564689485856),(1332,257511175503540295367743766536),(1333,1071984268623061157),(1334,139105000128717),(1335,38387453479834795660148768),(1336,1139544861982556347),(1337,140204713124028),(1338,9408947485158948569250),(1339,1837526928593633346),(1340,626472017819364788883894534306),(1341,9150449820414983725109),(1342,9408911461862038323398),(1343,2941239),(1344,572008833883791398),(1345,2109531549725444853037173026586632),(1346,138551350796352),(1347,7261914758208941015404388179845157),(1348,1878059875465732164),(1349,140203236565190),(1350,1098981675520925859),(1351,9408978994413287415970),(1352,9002880403865561489436),(1353,2398355985747843219478),(1354,257522660409570153030435995656),(1356,1148545463832068262),(1357,887308094182588581),(1358,7564011834922329342097),(1359,1148555360443285679),(1360,1148554810553598168),(1361,106397573658627413702639648),(1362,886471457437845056170932953120),(1363,1396172513696170031),(1364,1396172512689307655),(1365,1765480330611507246),(1366,1139547610493419735),(1367,1148538315999994054),(1368,257522057164172478927826354196),(1369,9408961004756541432034),(1370,131407076188294),(1371,16644833405),(1372,136905573982392),(1373,1121524411594997800),(1374,572010484829003798),(1375,1121531563521908952),(1376,13208364209916567396439),(1377,16980590821),(1378,9372085538152712339582),(1379,4949472509237705193106984228094100),(1380,1148544911525945506),(1381,126457663250569),(1382,1044961021390258340),(1383,13135149190774271000644),(1384,631425893670531634183655588002),(1385,16980082861),(1386,16980025517),(1387,136904567357624),(1388,74357498236005668575559814),(1389,22952001623),(1390,972878685320413319),(1391,604183654732200676539210301572),(1392,9003074085041173471396),(1393,1860043277731553318),(1394,98966516703367),(1395,136905708314808),(1396,140204444524728),(1397,136905171460325),(1398,1121530463137865912),(1399,37480722203628425615786021),(1400,1148557009912316094),(1401,3837386693624046321684),(1402,463926292459585556),(1403,9187527981989809660036),(1404,1540287703248683030),(1405,869298094323605664),(1406,58337607600939420448153748),(1407,169328817643540),(1408,3025572305851933671444),(1409,123709958062273),(1410,123709958062237),(1411,26296571781043437678288917),(1412,140202632265903),(1413,170430141308981),(1414,136905573982401),(1415,170430141087763),(1416,76473561164678446676459677),(1417,139101442900100),(1418,136904298971329),(1419,9335174032859279843512),(1420,1121530463204942039),(1421,1071986467646464175),(1422,9335178535357113548962),(1423,1148541614736162970),(1424,11806208975238309740589),(1425,140204444541157),(1426,1067452079008948356),(1427,123709018079327),(1428,139104060186781),(1429,1139516820946231453),(1431,1139548161054351517),(1432,1139548160047718557),(1433,1148557008569901229),(1434,51682885484597),(1435,238050106417202),(1436,16979435581),(1437,2924853),(1438,9076770979996205965462),(1439,1121520015226618004),(1440,1121499673456427156),(1441,136904298856608),(1442,1400686560898859058),(1443,139104932782273),(1444,1855518784765788208),(1445,3800484194429417340950),(1446,136905574121687),(1447,1148553159809392795),(1448,11806208975237504303121),(1449,901327947572963502295234478148),(1450,1148554810553540792),(1451,139104932921559),(1452,1603338648727339044),(1453,26296571781038489540403204),(1454,1441187619047702557),(1455,1013406682913554568),(1456,1337638912679886886),(1457,1148557009576632508),(1458,170432825843750),(1459,9408979025203170099362),(1460,14093884489946423287870),(1461,136905774579814),(1462,15101264017),(1463,1148557009912398008),(1464,1008926177124515936),(1465,1148557009174192318),(1466,140204712976574),(1467,16711868597),(1468,572024229797994543),(1469,1182081070102621346191735102800856352414646278),(1470,188022327492615),(1471,4685936913318104416294),(1473,11363649242107862130708),(1474,8560118009301034123397),(1475,123709488234689),(1476,47833453961266),(1477,8191327264454791561351),(1478,140204511649982),(1479,1148557008100114620),(1480,12101532534548031938567),(1481,139103590449321),(1482,186923755388948),(1483,1099008066954502340),(1484,195720251244645),(1485,5132053813378936890857017356648608),(1486,31435871731117794966093862),(1487,1135026966690889852),(1488,1035947774888738918),(1489,77076142272406910355652768),(1490,77076142272404161106804893),(1494,981897982156013608),(1495,77078355922229801415622816),(1496,13134568226422474448932),(1497,9408979010356273127603),(1498,139648446742625),(1499,77078319204407881947021516),(1500,14905446628856040955950),(1501,45036471745794751182028868),(1502,1098979476296196244),(1503,13134550211474074664996),(1504,463926293265309716),(1505,1139540459775082653),(1506,123625209210898512878149638),(1507,123705863176220),(1508,11363649248705133297709),(1509,51682885509173),(1510,1878058226131181645),(1512,37782842924017844161134596),(1513,53332152950837),(1514,9298167887641704931381),(1515,70427898814747243195924628),(1517,68915413009818992261775380),(1518,9076843046387410395302),(1519,1477256001303920708),(1520,1139548161322688609),(1521,7121271971552024608925),(1522,1117016417277452494),(1523,1121522762394681440),(1524,1121531562514907305),(1525,1148554809748267224),(1527,5050877122664404230508677184405572),(1528,123155772317792),(1529,1044936280432255139),(1530,1121521662883037280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x646467857504d1 0x11cc17e835b0a49 0x9a6126840108ee 0x19a414182f3171d) (w 0x104c58086a50566 0x209c126840106aa 0x177c05b803504d2 0xd623087d9008e)) (q (w 0x10b40a28baf1381 0x9a63b8819f0f7a 0x646209865b0321 0x1ff413480cd0069) (w 0xdcc4bd4035808e 0x11ac01a42df831e 0xd6e1268490806b 0xd405b824d0725))) (q (q (w 0x117e59587448727 0x1aa443f8b95015e 0xe4c3de842d106a 0x11c05b819f0802) (w 0x77a01ac0cd006a 0x51c53b43938a56 0x117e229845e8923 0x209a17cc2f505f1)) (q (w 0xd4404847b0e6e 0xbec1da44d1808e 0xd3c5c943b588ea 0x2dc2688bca88eb) (w 0xb8c11686fe89a3 0x11d4209452591e6 0x10042928745015e 0x2dc01a88090b42)))) (q (q (q (w 0x33441a86a910fe 0x1ef40cf842d0ee2 0x11c3fe84d104d2 0x1ef4216845e806b) (w 0x11c0cf803509a2 0x171421b87f6806b 0x129a134c29d12e6 0x334323445f886e)) (q (w 0x11ec05b824d05fa 0x1346284826888eb 0xe23483550005 0x1eb2292c29d12e5) (w 0x1c0435485c70d96 0x12b41aa840115f2 0x27cc2e387ac8c73 0xa743e8465b8d96))) (q (q (w 0x25cc3fb46679002 0x199c380c29d16aa 0x2002333c59b16d6 0x14d44814767899e) (w 0x1b5449a8ac108c2 0x12b41aa865b0d52 0xdac2d3859b0802 0x2d545f487f48f93)) (q (w 0x2e22465c5a7053a 0x934333897986d6 0x149629288168ccf 0x30c3428bdf01d1) (w 0x12b41aa86390cb6 0x199a4e0c36b0802 0x11d401a80470b06 0x196a023c0b7049a))))) (q (q (q (q (w 0x1cf223ac4ad06aa 0x26c42c1c7b51656 0x114c48886a908ea 0x67c216836b016e) (w 0x2b0a32dc59b0802 0x1ed2333cbe90b0a 0x27ce4068765132e 0x166c54bc0cd0c71)) (q (w 0x2e06229873c965b 0x196c3338b2d13e6 0x196e0cf842d016e 0x1edc2298b2b0e7d) (w 0x67c21689730cb6 0x24c4fc465b8b36 0xdc435886a9089a 0x33418688571342))) (q (q (w 0x166c54b8bf48127 0x1cec0578092889b 0x10042268507055a 0x24e1b58023016e) (w 0x24c226c4cf0f65 0x2cac22640938cb6 0x196c0cf842d0126 0x67c216897317ce)) (q (w 0x1d9a049c65b0b36 0x11362cd8b2d1196 0x24c2268701102d 0x166c21689730cb6) (w 0x1812049c0b7033e 0xa7a226c60113d6 0x574265465b91c6 0x199e2c28b308997)))) (q (q (q (w 0xbcc0d5865f00e9 0x215e06689068e03 0x2b9a16fc0cf05bd 0x199e39887870cce) (w 0xc14265884b04cd 0x61c03a8b0f05be 0x188c23a86890cce 0x1ac435486ad0cd2)) (q (w 0x166c20084531222 0x2fba23ac36b049a 0x100431c83550186 0xab455d836b0b36) (w 0x10dc3b044cb8f0a 0x8442c286ff1112 0xacc19d83350bd6 0x1bfa31cc59b04ca))) (q (q (w 0x61c4d446678422 0x10041b584750996 0x11d612680230126 0x1e243c285a90fa1) (w 0x57c1aa88c88997 0x1fdc57687f48dff 0x20e441884189097 0x33431c84010ca6)) (q (w 0x212c1268145086e 0x9342cd84010dfe 0x2cbc39f44cb8996 0x166c3e885850b52) (w 0x18e444587f68c73 0x132e26580af0b36 0x33431cc30d0c8d 0x24c26584691097)))))) (q (q (q (q (q (w 0x212a23ac475049a 0x25ea265c469049a 0x25ea425c18506da 0x138c270817f06ca) (w 0xf741ea84a49197 0x11d614d847487bb 0xc14354866d0591 0x212c32388350c16)) (q (w 0x2c4057824d0802 0xb261aa815f0152 0x132c3d984370e2d 0x132e2cd87b70b52) (w 0x1df4265818716fd 0x24c200824d08ea 0x132e0af8af288eb 0x200a305c3ef1415))) (q (q (w 0x196a336c4fd0a06 0x12dc36886c90c86 0x2cd225bc4ad02be 0x240c32dc2f308c2) (w 0x156450947178c06 0x27ae573880c8ab3 0x4e427e88171382 0x16f405780a30e92)) (q (w 0x180a4e0c29b0b36 0x1cbc50a83110a9a 0x174c17082e30e7e 0x2b9c39e472f94e6) (w 0x1cbc3e48a7305c6 0x1cbe057829b1382 0x9344c9c1871325 0x2dac3c9836b1383)))) (q (q (q (w 0x100439789f38b4e 0xc44568472f8126 0x205c26589ea93f3 0x16f4200879309fa) (w 0x642265c29b0b36 0x27e20c8c35502be 0x10040c88ae70eca 0xb84159829b0b36)) (q (w 0x114c398419194e6 0x29cc17181910f0a 0x1cbc14d87d10996 0x24c20089f30126) (w 0x20f4151419188ea 0x174c2a687168547 0x1edc1b589928997 0x1df42d3824d0996))) (q (q (w 0x29cc48c84010126 0x1c5e3aa80af0e6a 0x29cc48c84530e69 0x13ec2dd84370f66) (w 0x93426586ff0f6a 0x169c3aa859b0802 0x238c4df8a428997 0x994329883d1072)) (q (w 0xdac43282b3049a 0x1f0438b84cb0f6e 0x100423a81910efa 0x84a0c8c0930b36) (w 0x19b43d0821386aa 0x1b64430447589fa 0x1aa435686cb0d12 0x1e7c4a68911095a))))) (q (q (q (q (w 0xdac200877b0f3a 0x26a40c387868997 0x132c5a0824b0426 0x16f4200847506d6) (w 0x1c5e14d87d10b36 0x9cc5a084bf1151 0x2b9c38b44bf8b36 0x12fc40647178536)) (q (w 0x100438b87ab0426 0x12fe14d859b0b7a 0x1c5e26584fd0f41 0x1cbe16e87ab15ce) (w 0x166c2de87d1097e 0x30c59f44bf8536 0x1d562c289668e6b 0x1cd443c4861897e))) (q (q (w 0x1cd6200879f0996 0x12cc42e81190c49 0x61c39a81198a06 0xb743bd87ab0f42) (w 0x161c2d4886105c2 0x12fe2cd85df097e 0x166c5cd87170f55 0x1cbc2cd85bd15ce)) (q (w 0x5242de87d101ba 0x1d5438bc29b0b36 0x61c08c8bda8e5f 0xb8416e877b0f42) (w 0x1c5c2c385a90e5e 0x166c2ef84bf0146 0x27e2049c1910126 0x29cc17082dd0ea2)))) (q (q (q (w 0x166c04985a70536 0xe0c3ca40938322 0x233a049c1910126 0xd5437f81198aea) (w 0xcfc1bd419182be 0xdee23d8638867f 0x188c365851b0e05 0x106435886a90bda)) (q (w 0x13f440744bf8802 0x20d435686d909a6 0x134e287850d08d2 0x223c19a81f30621) (w 0x7ce171813911e6 0x7ce0f984530e81 0xa6c2de84d31042 0x24c3dc876b0b36))) (q (q (w 0x19ac12f81ac89a7 0x1e2c38d87130c86 0xbcc02981b90bfa 0x23cc19a80e90446) (w 0x2bc3a082e30272 0x143c28685110146 0x6e61aa89de81d3 0x3a4573825f900a)) (q (w 0x166c200829b0b7a 0x1ee4234850f0a16 0x3a626980c30126 0x201410983551775) (w 0x143c285840115ce 0x3a43d1828f05ba 0x7ca074c0930f72 0x1ee43b5859b0536))))))) (q (q (q (q (q (q (w 0x24c07488210126 0x52621b814881d3 0x24c3dc80e90ff2 0x135413f85fc81d3) (w 0x1aa436a87130832 0x27445b87a283e7 0x161420085110a1e 0x1444200846903e6)) (q (w 0x169c410850f0a1a 0x7ca13fc5a9101e 0x1444200809d08f6 0x2e6a04ec50f0a1a) (w 0x51421b81a5135e 0x7ce16e828f0b36 0x9fc3fc809d0f46 0x169c2d48821101e))) (q (q (w 0x24e04987b901d2 0x16f204ec52b0621 0x24c276859b0536 0x13d447687b481d3) (w 0x166c2de829d085a 0x3a41c1809309da 0x9fe2ea85ea81d3 0x18c21c1c4f30859)) (q (w 0x23cc186873f0252 0x13d43c48243019a 0x16a45b584690536 0x1356066841889a7) (w 0x3a404984ef09a5 0x13bc15687f689a7 0x16a404984ed09a6 0xa6c4d844d381d2)))) (q (q (q (w 0x18e62d488030a23 0x160a381c9b10f0d 0x13cc38189b108a6 0x3a404986390536) (w 0x144446e458389a6 0x24c27684d30b06 0x16a41c187b689a7 0x24c27787b51362)) (q (w 0x3a426985a90f6e 0x17a42aa88ca8127 0x19340f485d70956 0xcdc30a8263047a) (w 0x2c405486230d96 0xbcc182830b030a 0x241c25f86b10d52 0x100423488350c8e))) (q (q (w 0x223a074c15f049a 0x24d21c1cb75013a 0x29e225fc3911076 0x3ac02984bf06ca) (w 0x11a407484390186 0x28c1aa84150926 0xb8c1c188270272 0x1e3c0c880af0e8a)) (q (w 0xa343d38401006a 0xf743d740e98ee2 0x1ff42f58a790baa 0xb8c09c875301d2) (w 0x10040c880af0e8a 0xd43c787710046 0x432074c28d0f4e 0x11a43238b2905e6))))) (q (q (q (q (w 0x10044658541104e 0x244c51f410d85c6 0x24cc1b283c50722 0x3ac0298a010432) (w 0x43421c80c3019e 0xd5412684150926 0x2bc3a281390146 0x100401a878f0322)) (q (w 0x2c9a086c28d0f4e 0x33446584190aa6 0x146c38386c91072 0x4e408687fd1652) (w 0x6441aa80af0e8a 0x8c20080e90afe 0x1e3c14687a7049a 0xd9c53b40e9806a))) (q (q (w 0x3ac0a38053097e 0x10e416480c3019e 0xd5420a849308d2 0xd43c781910146) (w 0x196c252410d8802 0x2ca42ae855b066e 0x196c50242c985c6 0x43441385d316ea)) (q (w 0x1d1409c82c90ffa 0x10040748191015e 0xd43c780230bbe 0x204c049828d0f4e) (w 0x285443240e98126 0x2ccc1888b730a9a 0xdea086c5a10ee2 0xb843c042c9819a)))) (q (q (q (w 0x130c0178a9b06c2 0x168429184f90982 0xb24413437b895e 0x3a4404810d0707) (w 0xa343d3824d1026 0x93416440e98126 0x3a42d6838287bb 0xa343d3824d1026)) (q (w 0x197c14140e98126 0xbcc02980c3035a 0xcd407980ed0446 0x1d14171813911e6) (w 0x93437f84530146 0x105424984390802 0x4e4297438382be 0xd41c1878e8873))) (q (q (w 0x1c9c344860a8707 0x1bec4d681410d42 0xd541c187a705ba 0xd43c787710802) (w 0xe0e25980e90126 0xcd408b82ab0479 0x2bc3a282e311e6 0x1bec3d381910146)) (q (w 0x12cc1c187fd028a 0xd43c787710802 0x9f2155c0e90126 0xdea1c1c1390176) (w 0xe0c297437b84ba 0xdec3d384a58ee2 0xaac40480e9006a 0xcd21bdc0931026)))))) (q (q (q (q (q (w 0x134e16e8a610cce 0x16843b883dd0f4e 0x1ff40a2810d104e 0x204c155880906f6) (w 0x158a074c0e90126 0x2b242a08b75013a 0x3a427683dd104e 0x27604988130ee2)) (q (w 0x2c4a026c04d09cd 0x148c26184c102ea 0x13b427a8809095e 0x69422987fc821b) (w 0xe0c3a2810d0f1e 0x1e9c14682dd0ee2 0x24c409809d1162 0x16844ad409d81d2))) (q (q (w 0x237c44d81c281d3 0x6965c087f4821b 0x27604988190139 0x199432086d9053d) (w 0x10044e041c382be 0x10e43fe42ab86d6 0x10b444e437b828a 0x2741bd82ab0f1e)) (q (w 0x12cc01543838126 0x12943fe4439833e 0x1dc43ea823d14c2 0xa3421c8809051a) (w 0x13bc0d788088873 0xa3421c878f016e 0x2741c188b10f4e 0x1e9a1c1c0931032)))) (q (q (q (w 0x87447544398556 0x13b427783391012 0x1e3c21680351136 0xb7450a837b0872) (w 0x206404e838305a2 0x202204ec0930ee2 0xa2c45a437b8b42 0x10e63ea823c8707)) (q (w 0x24e04e80930f79 0x15142a183af03bd 0x16342ea85d70eee 0x17b42f585290a56) (w 0x14ac0f88562813b 0x1296159811e875f 0x16042be80ff0889 0x139e0e1807481ff))) (q (q (w 0x13c425b451185fa 0x153643d8074896f 0x146c36684f11761 0x57c13585e70cb2) (w 0x89c32081a68aa7 0xb7c1318a2b0cb2 0x9340c381c30162 0x2a842c288210aa6)) (q (w 0x24c2cd84010b76 0x154e278815f0046 0xc9c2aac89312e9 0x130a2aec2fd11f6) (w 0x161c4fd833103ea 0x140c29185a10b0a 0x17a62ea85ee8b07 0x139231ccbd30125))))) (q (q (q (q (w 0xd9447c853502fe 0x214c48889750bf6 0x1a9434e86691072 0x27232dc2fd08d2) (w 0x1eac26587a109fa 0x276249859b14e6 0xf9c28d83650745 0x8542b485631532)) (q (w 0xebc15381df0422 0x26dc2a08b750956 0x2c1c43c43a389fa 0x61c059845317b6) (w 0x1e8c01184010f42 0x1eb21d7c79f09ea 0x1634255817f12c6 0x15141b2877709ca))) (q (q (w 0x6c0b08919097e 0x273c2298b5b0e66 0x1eac2348abd0cb6 0x2741d784fd0746) (w 0x1d443cf894d09ea 0x24c20080230c72 0x1874562409d8b36 0x10dc09d85eb118e)) (q (w 0xf742cd88010e92 0x13d40c880af14e6 0xe8c3fb41918802 0xd543b088010f92) (w 0x22ec2a988168747 0xebe2cd84371542 0x12fe0af829f102d 0x12a44bf81250f49)))) (q (q (q (w 0x169c2f3855b0aa2 0x13f421b84bf0ba6 0x19d42cd83a3075e 0xacc38586d50c7a) (w 0x13d404e83550322 0x23420c8c3dd0126 0x20321d1c59b0b4e 0x6443fa83a307ba)) (q (w 0x10dc45d4191813a 0x1b2c41143a389fa 0x1b5406780c708b6 0x2f6c508887916b6) (w 0x12b40c3815b02c2 0x13d41d187a10166 0x1e5c3cf894d0f3a 0x100404e81910f46))) (q (q (w 0xe3a04ec59b0bbe 0x163431284c30f02 0x140c291859b13f6 0x276476809c8167) (w 0x1e141d189790f11 0x166c049824d0c72 0x1f1204ec09d0ef6 0x13d4159870b0cc2)) (q (w 0x646126809306aa 0x146c3838b370da1 0x13d412681910bda 0x1e9a0c8c09306aa) (w 0x2741c7c7fd0c72 0x6444538808875f 0x10ec23b86b488b7 0x1abc3298839082e)))))))) (q (q (q (q (q (q (q (w 0x177c200834f06a2 0x298c3b643518926 0x25ac35280550c46 0x24c20083510826) (w 0x1c014884486a3 0x175429184c902ee 0xdac38f44179586 0x1adc1cc83f0897f)) (q (w 0x51c02c83b10d36 0x1a245c883910716 0x105c1a784bf0d5a 0xdac1a880a30276) (w 0xcc427684f91026 0x2b0c10088270b1a 0x42417589190e6e 0x1f6440c85df0802))) (q (q (w 0x202429185a10ee2 0x116c15984930322 0x2743d3878f075e 0xd4627c8ae085d7) (w 0x135c4b580570305 0x1b542ba8251049e 0x13b42028b0106d6 0xd44261834f1026)) (q (w 0xbb40f081f50992 0x1004561858d0bae 0x24c3ec8819063a 0x64440485230b42) (w 0x1d14057845b0566 0x2743c782eb0f4e 0x64630a8bb8813b 0x12a20f0c9230831)))) (q (q (q (w 0x98a0fac4370276 0x2e44b7415982b2 0xbae2aa893884a3 0x212a176c05b0fb5) (w 0x166c5b14399819e 0xec62d58b16875f 0x246a1f8c59d1249 0xd0c201440589e2)) (q (w 0x100e27a898c8687 0x255a145c28b1745 0xa5c4cb4417977a 0x6be14881ae88b7) (w 0x15ba148ca8d13ed 0x2403544bf825e 0x132606789a080d7 0xa7a265c4ef150d))) (q (q (w 0xba4459429f82be 0x13bc56045518b46 0x6be2d081ae8aa7 0x1f82035c14100d5) (w 0x15be14a85558b52 0x27232dc2950ee5 0x68c571465f8ade 0x2e5457a896b0d3a)) (q (w 0xdac200880d10e6 0x2ec44c469b89e6 0xa544d846af85d2 0x205c3c9869b0d6b) (w 0x1a943fd869c8d37 0x24c2008803172a 0xa545aa87f715d2 0x1a7c5ca46b78b36))))) (q (q (q (q (w 0xbec5ce469f8802 0x61c1b584f30df7 0x24c20086b70dff 0xfb451946b78d36) (w 0x6e40f5846708c6 0x12b457a8bc103aa 0x1e1a0eac401172a 0x1e1427681d515d2)) (q (w 0x1e2414a8b5516de 0x8c34d86b70f16 0x2742cd85df0cbe 0x197e092883083ab) (w 0x1fd234dc4530e7d 0x13b423a82130482 0xba405d86af0fa6 0x26c412e80930802))) (q (q (w 0x1a7c0d24213852a 0x155410988cd030e 0x23e223ac2951362 0x6e425e85750346) (w 0x15c30b839b0766 0x13d41aa896b0716 0x1b3434486a50cd2 0x195234fcb950d42)) (q (w 0x24a32ac5a909fa 0xdac39146b7864a 0x11cc23b874f0d3e 0x1adc11484d508c2) (w 0x1b3450f8b7d14b2 0x1a8433e86691072 0xd545ca86a50d3a 0xacc04982fd0802)))) (q (q (q (w 0x61c1b586fa88ef 0x13b423b866d09ab 0x1f4421b89b30b8a 0x24c0118401052a) (w 0x2b0a23ac4750caa 0x2cc13684c30b1a 0x11d44d885030a46 0x2e543c344758b36)) (q (w 0x20b4354887f1362 0x1e2414a840108d2 0x59a23bc4750ade 0x19a40f58a1f0c6e) (w 0x25ac352801d0372 0xd545ca8af5095a 0x1c0c20084c906d6 0xa5421b85c509da))) (q (q (w 0x15bc3c484770f0a 0x75423a877f05fa 0x76049809d04ba 0x17ac2f685d70725) (w 0x1abc32e41b99232 0x142c287825e83ab 0x2964023425f808e 0x11a23ac4ed0727)) (q (w 0x13bc0234477900a 0xa745b788210a4a 0x11d400e80930b36 0xd545ca86a10d9a) (w 0x11d600e80930802 0xa745b789b11019 0x11da287c475003a 0x11d428784ed0a0e)))))) (q (q (q (q (q (w 0x97a23ac01d0126 0x97e20084ed0a0e 0x134223bc5550f41 0x166c27784770006) (w 0x24c0cf829d0046 0x2e5435086cd0726 0xe049840106aa 0x200a268c29d0039)) (q (w 0x5a2287c5551362 0x1ac416f80c71172 0x11a44c0824d0c8e 0x19745fa879f0b0a) (w 0x67c2cd84011362 0xdac04982fd0046 0x11d426880030a1e 0xa743964003803a))) (q (q (w 0x13bc5b5865c85bf 0x20340498821008e 0x3dc2aa88cc88eb 0x71c51984bb02ae) (w 0x113c32286eb0a7a 0x22442fd83670ada 0x11a4488823b149a 0x1b3442983550bbe)) (q (w 0x24c17e84ef0d42 0x2e5434e883910aa 0x15543fb44bb8802 0x245423a84ef0976) (w 0x24c12f88d70526 0x2e5435086cd0726 0xe4e049840106aa 0x24541c981d50349)))) (q (q (q (w 0x97c00182df0526 0xa7a001c093003a 0xe3a00ec8e30c82 0xed45e541a58006) (w 0x1e9c0d28493019a 0xc3ec88190bbe 0x216441341a58126 0x1f6a12fc00303ab)) (q (w 0x2fc45982910c32 0x1514485429185d2 0xd841fb87810ac2 0x12bc1a884c102ea) (w 0xe3e29185a309f2 0x135a1c9c0cd1035 0xd541c943b594fe 0x6be2d181af1012))) (q (q (w 0x97c1c9c5d317c1 0x202225dc003034a 0x204c43f838f172a 0x106430f87fd0d52) (w 0x1dc420080cd0976 0x204a25dc003034a 0x12ec2308a050dfe 0x97c2e980930802)) (q (w 0x21dc17344bb8006 0x12ec3c780cd0b46 0xe00181a504be 0x2ed20d2c2eb064d) (w 0x21cc40684f3105e 0x10042aa89b1102e 0x1a6a12fc793052a 0x155404982130482))))) (q (q (q (q (w 0x13bc5bd4241852a 0x1e243c380cf06aa 0x8c04782410f16 0x26c42aa846904ba) (w 0x97c0498abd052a 0x13241b880a6811f 0x84c3fb873b09e6 0xa5401184010aaa)) (q (w 0x200404982fd0ff2 0xc04e808f0f0a 0x20f42af408f83aa 0x906003840e8427) (w 0x97e2d182d51181 0x16640bd843d0481 0x334323824b04f2 0x1f7c301846105e6))) (q (q (w 0x15542588a530a92 0xc742e9841514ba 0x168c5de85a70126 0x2ba414a825f0146) (w 0x23c04e8003052a 0x23c1c9809c8483 0x18407542418482 0x13b426a87f685d7)) (q (w 0x100414a85bd0aaa 0x24c2d3859b0f0a 0x23c04e82410ffa 0x13ec2a58ab2811f) (w 0x7e408d4241895e 0x184c2f68a4b0bae 0x5ea08dc8bf05d2 0x9e435580ef12ca)))) (q (q (q (w 0x10dc444858b0f32 0x275a1c9c59b052a 0x7845b2440f80aa 0x7860c3847b019a) (w 0xc05184150725 0x28321c9c09d011e 0x27221ec18709e6 0x46a1c9c3930d6a)) (q (w 0x46e04e80030146 0xbec3188479014d 0xd542078127019a 0x1f6440c840109ea) (w 0x24c3a288090f1e 0x29e1c980030236 0x1ab433486d90e85 0x784409411b8d62))) (q (q (w 0x100439b8827071e 0x29c3c78771011e 0x2a9a047c09d0726 0x27617e8539083e) (w 0x11d2053c59b1541 0x20120f0c29d1362 0x13b4023880f0f92 0x7842d38b6f17d2)) (q (w 0xa74049859b12e6 0x1e7a0f0c3dd011e 0x2dc4d8847709de 0x23c14e81e10f46) (w 0xe3e27780b683c3 0x114c3a0873f0e7a 0x9a41c787f48727 0x1f4c35783930ff2))))))) (q (q (q (q (q (q (w 0xa4c12e859b0aaa 0x142404781e1122a 0x9a604782df011e 0x154c1aa8a890da9) (w 0x11c286880f100a 0x24544b9826909da 0x784149859b0126 0x18e43fe41e1811e)) (q (w 0x168c148426983c2 0xe3e17e85fa8523 0xe4e047819f10ed 0x103e0f082690f4e) (w 0xa442a880bf128d 0xc051852f05d2 0x2064047803509da 0x78413487a70ffa))) (q (q (w 0x118405640bf881e 0x20242778bcb1026 0xd404987711586 0x2bc3a2813b1032) (w 0x174c001808f017e 0x1e9c0f083dd104e 0xd61c9800383c2 0x23c01a81af104d)) (q (w 0xb9a049c1e10006 0x168c0478093019a 0xe0f080350006 0x64201ac3b906c1) (w 0x28940ef408f8162 0x47a049c5a31216 0x13d43cf40ad857a 0x5943ac40bf8ef6)))) (q (q (q (w 0x22b20c8c9fd04d6 0x199c19d41af844a 0x7e40be41e1866a 0x77a134c1bd170a) (w 0x2ee40c8426b8422 0xa46168823c8323 0x23c2168c6c70931 0xbf41ad88490cc6)) (q (w 0xb8c0f042e788d2 0xe741d0848c83c3 0x103e20484208727 0x107e1858181122d) (w 0xd42210c29d0b81 0x221428a44758b42 0x11e62cd83a288ef 0x213225dc24d0a29))) (q (q (w 0x239401043ad875a 0xcec10a8a1489a3 0xa6c3e044d58672 0xa6c14a87948a1f) (w 0x1106220848c8a4b 0xc34066893d1099 0x73c0e9831a891b 0xb84188805c8637)) (q (w 0x1743af831080bb 0x33421e405d8b4e 0x14ac0f885668a7b 0x157e0e789588a57) (w 0x93425b88a10a29 0x184e2c185ba8b83 0x25ec14285730769 0x5544db8768876b))))) (q (q (q (q (w 0x18de2408a048c33 0x16e231cc1871421 0x11ec246464789ea 0x19561fb849e891b) (w 0x229c476858d10f9 0x140c2918ac31362 0x19b611487048ccf 0x1a6e11486750645)) (q (w 0x24a1d6c24d0759 0x61c102409395aa 0xbec1d642058c86 0x15362a685c0875b) (w 0x251234ec2250651 0x11a434fc30d019a 0xbfe17f869c8d43 0x70234ec23503bd))) (q (q (w 0x2a343a841c193ba 0x83610685f48d6b 0x201a187c30f0bf5 0x154c40745f5818e) (w 0x82c55546b78a1a 0x1adc2a98a110c8a 0xeec1dc84c08417 0x19160a184a08773)) (q (w 0x291c1c583b31465 0x1ade15e8b5c8767 0x1bae23d80cd12d9 0x138427180511265) (w 0x1bfe50080ea8df7 0x8ee20385d10475 0x1942203c05d15a1 0x1e4a115c22b0c1e)))) (q (q (q (w 0xd4c1d945d185fa 0xc4c2fd837113a2 0x1a0c277836b060e 0x26a328c89f0d92) (w 0x14dc1d9835306b2 0x194438a86d70aa6 0x194c34186c91792 0xbf4173823b113e)) (q (w 0x12b41b5824d08d2 0x13f4550409b89de 0x15dc46740df81be 0x57c27a83551562) (w 0xb9e2cd8ab88477 0x10921a9c543142d 0x4fc25143598b02 0x19460c087248aa7))) (q (q (w 0x1382381c02317a1 0x2b6a382c4e3123e 0xb3411e447b88f6 0x5741ab88c8859b) (w 0x85610a89ee82bb 0x264154810f0201 0x109c006837e821f 0xaa6154810f0202)) (q (w 0x207a1abc04f06fd 0xaa615485eb0af6 0x12dc2e282950f35 0x1e0c3f4851b0ab6) (w 0x166c267882b0bce 0x1c5e56187ef0fce 0x209c126829906b5 0x275445887bd0e8a)))))) (q (q (q (q (q (w 0x30c08780d90bd6 0xaa42d88a050d1e 0x4ec38b840b11d2 0x17541d380031606) (w 0x2b4a087c49f0946 0xc3cd429985c2 0xb8600187ee8553 0x299238bc355148d)) (q (w 0x16bc481471f8006 0xf54008837e8e47 0x2e1c5a38be48e4b 0x10cc251847f0c3a) (w 0x15ec431472d828a 0x1cd61fb8b868e5f 0xd623a0c47f021d 0x161447343598af6))) (q (q (w 0x152c1bb8a7c8e87 0x12bc27d84e08a97 0x14943d347558b52 0x2a2c0288a488eb3) (w 0x56616281588ebf 0x17da3b6c4490735 0xbf40af82630e1e 0xafc14e8691049a)) (q (w 0x172400b829b0d2e 0x1a642cf86950a6a 0x20ac4ea83f109c6 0x16c41a684fd155a) (w 0x13ec263470f8862 0x16431f81ac8f03 0x271c19a41ad8452 0xabc414463f827e)))) (q (q (q (w 0x8ec2b98b94855f 0x122c2448a4e8f33 0x131c59286248f4b 0x2fca3d6c5030b3a) (w 0x90c5f947c58a12 0x7442cf82ee8f93 0x54e0ed814f02a6 0x57c28a8b3b16b1)) (q (w 0x1a540e8c4ad09e2 0x23f457486190d22 0xafc00780090026 0x54c3ba8017049a) (w 0x2421a86970ec6 0x1d920edc013001e 0xbec2a682ef8a06 0x1a5c2e9859b014e))) (q (q (w 0x5c14e8691086a 0x3c00481db052a 0xbba3e8c6190026 0x266433088c50a2a) (w 0xa7434882bf049a 0x3c0048295002e 0x2fac3b242ef8026 0x266433088c50a2a)) (q (w 0x1f443ba82bf05de 0x5c1268619030e 0x76c14e82950d22 0x3c00480130d2e) (w 0x144434a41db886a 0x2c64267859d0d22 0x10d42d589a3002e 0xbbe0098009001e))))) (q (q (q (q (w 0x1d84177870f0ed1 0x76c3bc8151023e 0x16ac4d18017057e 0x240098697086a) (w 0xbf428942ef801e 0x142434a869102be 0x3c00480130a06 0x13f43b44513857e)) (q (w 0xa540a945138a26 0x177c17785130ea2 0x3c00480130d2e 0x2222177c1db0ef2) (w 0x144e21a85ab052a 0x140c37a84e70d29 0xa743488aad1056 0x166c289801705ce))) (q (q (w 0x1de417e82ef0eea 0x4c34b843503b6 0x18e20edc00f0012 0x144e03a82ef94fe) (w 0x26c44f82bf1691 0x1f143b0822308d2 0x144c3a6829d099e 0x26e3b5875705fa)) (q (w 0x1d7414a800302a5 0x26c3bc415383b6 0x5c0ed875d0d2e 0x4c004800f02a6) (w 0x82c520882c8137 0x116422586a90daa 0x100402386910e16 0x1dd415f84ef06aa)))) (q (q (q (w 0x5c3b587570006 0x13340098009001e 0x1a5c04d85f3095a 0x3c0a981db0eba) (w 0x2b6200bc0130012 0x5c3b485a909fa 0x1dc40ed815502a2 0x241b04017801e)) (q (w 0x140c26384c3077e 0x1d940aa859d029e 0x11d200bc771002e 0x10cc582409b8a46) (w 0xe2a0edc48502a7 0x252a105c3c706d2 0x1f2400b43c78152 0xdac4bd44758a12))) (q (q (w 0x18660c38401049a 0x3c00480130d22 0x5c14d80cd08ea 0x1c3e14d88fc88eb) (w 0x11d43778435002e 0x1d5e00780130012 0x13423b0cb0d002d 0x147427384030606)) (q (w 0x1d842ce8695096e 0x22243ba87570d22 0x11d437785ab086a 0xa6c00780090026) (w 0x4c00487db002e 0x168c35a4475801e 0x2a42268c75105ba 0x1dc42cf877508ba))))))))) (q (q (q (q (q (q (q (q (w 0x11d43a8828d09a2 0x53c2e14475802e 0xa34268415582aa 0x7432c44d18ea2) (w 0x10c4212401d8ca6 0xafc54945c38b56 0x230c19d4691849a 0x12142e146b5866a)) (q (w 0xd9c1e489348eaf 0x13e23f804e8793 0x1a9a3b0c12b1439 0x1bcc31a81670346) (w 0x734327860f0b92 0x2a92000c2a10002 0x20a20b3c4ad09e2 0xa8600181a388a2))) (q (q (w 0xd4a31ac83d12f9 0x7e40a6435386ee 0xcb20a6c1cf03de 0x266a0f7c187095a) (w 0xdac1da432d857e 0x13410c43b5830e 0x16c41bb89ba809b 0x14fe1e8853e8d4f)) (q (w 0x8f215cc2b90ca1 0x11fc34747659182 0x167425787808ed7 0x1e0621a89a28ef3) (w 0x184a0e8c24d03a1 0x166c1bd46138a06 0x2dac0cc875486f7 0xf442fb4199895e)))) (q (q (q (w 0xec4298703121a 0x2a4c339801f014a 0x23ec193832d1272 0xb0c17e85c9049a) (w 0xee0958b50803f 0x2d92196c50705bd 0x1eac3cd8a190cc6 0x61c2818aa11632)) (q (w 0x1e842ce832d0ef6 0xaa2283c43707e2 0x109a173c7a905ce 0x187424f80d907aa) (w 0x16428c46638906 0xab428387948eab 0x184c3d445078a06 0x167421b832d0a0e))) (q (q (w 0x1c61d08070865b 0xf9c01d80590719 0x1d3c22f80bf0e3a 0x3541b28423129a) (w 0x1dec06c82fb0432 0xcb421b84cf13da 0xab43ca8005000e 0x2fe1d1857f0b52)) (q (w 0x1bac48689890f35 0x2db438e40d590a6 0xbec06a86730076 0x133c4db877b0f56) (w 0x16a41568795086e 0xe8c45285810afe 0xbbc4be40bf817e 0x3563d081870f36))))) (q (q (q (q (w 0x1fa1c6c37f0ead 0xe3406a421f843e 0x17142c0888d11ee 0xcb43cf84371542) (w 0x2fc1568795000a 0xf8c10f40d58bbe 0x1d3c0308b5f0ad2 0x88c114871d07f6)) (q (w 0x220443a421f800a 0xc606d8030871b 0x5e41df83c10952 0x36e49f893b0ac2) (w 0xfec38e812b0ea9 0x36c07084a882f3 0x177c21b821f02f2 0xe3429a84f1053a))) (q (q (w 0xab43ca888d05fa 0x1e8406a87ab0b92 0x1714196879f017e 0x16ac15440bf886e) (w 0x2fc3d488a50b76 0x38401840bf886e 0xefc1e083bb0952 0xc62f585e712be)) (q (w 0x36424d84fd06fd 0x2fc2da80050952 0x1d0452780310b1e 0xb9c14e82a90cc6) (w 0x22943d48437065a 0x198c3a08a4f07ee 0x1ea421b82e70552 0x13f454a87a08063)))) (q (q (q (w 0x13b411480590256 0x7d44e240d585f6 0x120c23f8a4f07ee 0xc601888590f36) (w 0x1e5406ac0d50e39 0x10dc0188b150e9e 0xc6267877b017e 0x155c52785d90c01)) (q (w 0x36e45e849f07ee 0x12a446c814301a9 0x36c2408a4f07ee 0xc43d585a7117a) (w 0x124c05f84cf0ef6 0x1643694031886e 0x1e7c27e87a10fae 0x2fe267877b065a))) (q (q (w 0xc8c0c386350ce5 0xb0c4db82fb0f42 0x29c55087a90afe 0x50c38e8229017e) (w 0x12a4399812511b2 0x133c1fb877b03ea 0x1e6c3d584370926 0x12042428487149e)) (q (w 0xbbc5b240a78f56 0x8a43b040bf830e 0x27b405f87a081ab 0x11fc3cd80d50eb2) (w 0x12a430e83f7149e 0x1dec053832d0f3e 0x10dc5b6871d099e 0x2434449803a817f)))))) (q (q (q (q (q (w 0x124c18680bf11b2 0x133c3bd80a708c2 0x29e21b8b6d0e3a 0x7d42f681fb00e5) (w 0xd8c1fb85290786 0xaa43a08483149e 0x1ea45b68031065a 0x1ea2018c437014e)) (q (w 0x1ccc527810f08ba 0x127c44a813b07ee 0xc621b80310946 0x95458784091689) (w 0x29e10e81de80e7 0x22943a885d31639 0x14a442d40bf8f52 0x2fc0eb87df0f4a))) (q (q (w 0x1ea415485a70be6 0x2fc3a8805c817f 0x24644b4405d8f52 0x169c4bf87510a92) (w 0x1e7457887a5075e 0x1ea4154805d0312 0x61c337838c80bb 0x2fe43a86dd0cd2)) (q (w 0x25a06ac0030f51 0x36e06a879b114a 0x1e6c27e88a51699 0x1b5c48440e181aa) (w 0x36c476410f8cd2 0x1a2c51941798f52 0x16cc223871702ce 0x190c36588e30d82)))) (q (q (q (w 0x1a3434286830d12 0x2e520b3c4ad09e6 0x62643f86cb16a6 0x75e06a84350f35) (w 0x22b425a82a30d91 0xfb451a836f0686 0x78c1ca839102c2 0x13cc534816714b6)) (q (w 0x20b3c187095a 0x19ac36c8b5903d2 0x23ec33086650d96 0x6256825511f2) (w 0xffc000861714ed 0x1e5c1b28385123a 0xeca000c2fd0f46 0x1b2c384832703d2))) (q (q (w 0x1b7436a86db0cfa 0x15c02a800109ae 0x1e8c3cb844702ce 0x14e40c384ad09e6) (w 0x4bc17e80bf0a6e 0x1eac4b48109129a 0x1e7c06d877b00ba 0x75c07087a102f2)) (q (w 0x1d6406a879b0b56 0x1e6c2d581d71112 0x1e72000c7a901aa 0x2a82000c0010062) (w 0x1762ce80578a06 0x16ac06ac59d157d 0x7f405340db8862 0x29e153856b0ad2))))) (q (q (q (q (w 0x13f42de857f0eed 0x11443ce40e18b52 0x94c32841678002 0x75e09c8ba482f3) (w 0x17dc38d810f0e29 0x138c02881b2821f 0x110c2ee405189c2 0x10e20d9c99d0b32)) (q (w 0xd4a0f1c233142a 0x96c1bf41e98b62 0x1d7c49941fd955e 0x210441b421f9516) (w 0x2aa212dc3d907aa 0x11c41c742a3947a 0x151c24587228553 0x1c5c5e68aee85cf))) (q (q (w 0x7a2177c6cb16b2 0x8342fc41e989f2 0xe5401b8374841b 0x16bc53a432d8716) (w 0x504123808a8687 0xdbe2be860086a7 0x1fa1c2c5d30899 0xbf447a407f8436)) (q (w 0x1b2c41f8952871b 0x1c05c8070871f 0xa743c840078276 0xa9c0f8826a80e3) (w 0x2cf4565842a83e3 0x19414e809e84d7 0xe862b98ab0813f 0x149a1d1c4130aee)))) (q (q (q (w 0x102c49643af8b4a 0xf5600187828767 0x6621ecc45d0e71 0x79c2f2419989f6) (w 0xb820f3c2c1064a 0x166c41543258b36 0xffe2d5878087c7 0x26e20ccc4cd0331)) (q (w 0x74c0354409851e 0x74e09b825080d7 0x96a027c40b009d 0x142404f42518916) (w 0x5460a884d4813f 0x198a12dc59d0ccd 0x7c405344238866 0x41e2868106814f))) (q (q (w 0x7ba203c59b080d 0x13cc1da41ef89e2 0x77659e81dc876b 0x572102c4f10409) (w 0xf743d4415d8162 0x138c10787048873 0x176431b44438aca 0x250410784e2889b)) (q (w 0x832107c5ad0b1a 0x1734379839b08e6 0x11ce42c8828841b 0x162224dc5090209) (w 0x295225ac471061a 0x1f9a26ac3f707e6 0x28ec0d344d78006 0xc22e87fe834f))))))) (q (q (q (q (q (q (w 0x4e40a284e38e76 0x5c401a844289f7 0xd4425785b102ea 0xd62d284f9172e) (w 0x170a221c0030fd1 0x2e84241849f0e4a 0x259c2f6858f0a52 0x110c21887410226)) (q (w 0x18741fb8ba08227 0x10c43a081130952 0x2644c141138886 0x10c424e8845022a) (w 0x4441bf85c2822b 0xef42f3858f022a 0x10c43a0859b0776 0x120c44a4115873a))) (q (q (w 0x7d408a8ba10777 0x44c22184310e82 0xe7408883448227 0x299a08ac58f0b0a) (w 0x44c40943458602 0xe7614a85be8227 0x2e7a1dec001114a 0x133c3c8450787ee)) (q (w 0x77c2a9855e8a1b 0x2d3c04c821d0202 0x176458f86010c0a 0x1dd45cf868f0816) (w 0x121424f82510b56 0x10c432a40998862 0x2be204cc099090a 0xd62128c40110ce)))) (q (q (q (w 0x2cd41de435786ae 0x11842d382fb086e 0x23bc239452788e6 0x154e42f8437052a) (w 0xcfe344833f0721 0x1c4221cc5530871 0xef4251870b0276 0x169c2938661086e)) (q (w 0x143427a84391052 0x2c2c1de452786aa 0x10e441485a7086e 0x90410f45278a4e) (w 0x167421b80568483 0x10e441485271016 0x1ca433687be80af 0x4ec0a181450e8e))) (q (q (w 0x149c1fb8b428a4f 0x14342438481173e 0x1fc421b85a7077a 0x155c22f44818132) (w 0x23bc2be86010b8a 0x143429385a7086e 0x1fc421b85a7077a 0x15c3df445f8132)) (q (w 0x2643f8845f0536 0x13f440a40578902 0x1fc44f3869e8133 0xc34273809888bf) (w 0x22bc1de859d1016 0x15c414850d0b56 0x20a422f84370b8a 0x10e43f8409980ae))))) (q (q (q (q (w 0x1a6a21cc0571052 0x50c1188729118a 0x12a43a38711024a 0x1efc21b850d03ea) (w 0x15c414830d0536 0x26414a87a9049a 0x3643b5850680af 0x128c23f850681b3)) (q (w 0x26421b842301b2 0x15e02b84390b56 0x204204cc1191191 0x209206cc6690cfa) (w 0xa5c19c411980ae 0x2c8c41242978486 0x108c27a880a8847 0x13cc40a44238f22))) (q (q (w 0x108e23987910846 0xd8400289330431 0x8662488798800b 0x9343c880cd0769) (w 0x2a6441444398f52 0x106c0bf846906ca 0x20f441c8b0f081e 0x31c05482670ca6)) (q (w 0x93408c87ff0802 0xaba207c82509fa 0x4643ff846108d2 0x1bdc49a42af904a) (w 0x99c3298839088e 0x1ffc200881d1192 0x103c157824d0232 0x14d45b4445f902a)))) (q (q (q (w 0xd9454c84e51052 0x1ffc41c8853126a 0xabc41284fd0232 0x1efc14d8a2888e7) (w 0x98c17982b31772 0x1ac433486230506 0x1d1c30a80cd106a 0x60422f80af0162)) (q (w 0x20943ee881d030a 0x205420782af049a 0x93420088570f52 0x1ea421c8815055e) (w 0xefc00242af8f22 0x12bc1a887790a86 0x18340af880b15d6 0x16a427e82af02ae))) (q (q (w 0x10543d48439102a 0x222a002c791104a 0x2094002885f052a 0x56c0f742af902a) (w 0xd4605d897683df 0xdce1b980cf1395 0xd4608c83510ffd 0x1e421dfc22914d1)) (q (w 0x103e15780cd0c3e 0x12b450882ef0da9 0x108c3ee8ae91016 0xa543c882af030e) (w 0x118c2338005104a 0x1ffc20784691052 0x2f1410640058232 0x260441683670702)))))) (q (q (q (q (q (w 0x21fc41c8853089e 0xfbc24c86bd0d76 0xcfa106c4690802 0x2341b583710992) (w 0x14c4d288150d5a 0x87408680e108f6 0x114c3a38be3042a 0x14242008775088e)) (q (w 0x90c19d82a705e6 0xa5c412819f00e2 0x1ffc40e80470f7e 0x102029c0050232) (w 0x1dc0a3817f019e 0x26441cd8413013e 0xfa41c483870cf6 0x1f7440e887107ce))) (q (q (w 0x14c22784470802 0x1ffc412800508d2 0x1aa443f86ad0232 0xd9c1c086c28083) (w 0x1aa443f804106da 0x111c20087dd103a 0x4643ff8053089e 0x4643ff846915b6)) (q (w 0x33423586308083 0xa5c22d82f30e8e 0x205427780470f7e 0x20a457487731016) (w 0x1ffc3ba881d0082 0x140cf80710232 0x4e44bb4041904a 0x13bc023c0470f7e)))) (q (q (q (w 0x2ba43b9880b102a 0x1c408c87ff103a 0x1044128005033e 0x1440e804680a7) (w 0x11e08c87ff0082 0x19ec25f80cb0419 0x4e409b87bf0e52 0x1f7440e84530e8e)) (q (w 0x20a402381190ffe 0x4a4020c04100a6 0x2f52023c1190ffe 0x27c39440538232) (w 0x90c5f18215025a 0x1ffc3ba80530f7e 0x140cf80710232 0x1d1c0208125104a))) (q (q (w 0x13bc4054041808e 0x16a440a8915008f 0x2dc41280010936 0x14e40e80050082) (w 0x13bc35d84731029 0x202c09a84990362 0x13a4394867b04f2 0x269403280b504b2)) (q (w 0x1efc40e80b705fa 0x2544414846900a6 0x229400280010526 0x4643ff88250082) (w 0x1041a8800080a7 0x11c40a4077904a 0xa4c493885102e2 0x11c20b8976808f))))) (q (q (q (q (w 0x2dc149805300ee 0x140208001114a 0x207408c87ff104a 0x10614689b48003) (w 0x43f88b771049 0x14e2298738808f 0xcea03bc4510fe1 0xf04299408d847a)) (q (w 0x2614141409f83fe 0x1a72065c83d1072 0x16041ab40cf847e 0xc6018816681c3) (w 0xb0411388691385 0x2e605c82ea821b 0x1c12018c0310f4d 0x12a08cc1070402))) (q (q (w 0xb3419c404b87c2 0x78c3b24129866a 0xa342d184d2825b 0x168c0964135828a) (w 0xaa096c24305ba 0x23cc029402b914e 0x1d7409a812d0fca 0x115c39c4135851a)) (q (w 0xc7457d813911b6 0xf620b3c135008e 0x4d4023816705b6 0x19a432181a682cf) (w 0x10401841a78302 0x6c64aa80308083 0x93415e888704c9 0xb7401841e3815e)))) (q (q (q (w 0x12bc27c83ae83ff 0x94c18282a4841b 0x36448742158b9e 0x122c51140d98c46) (w 0x5e612a8178843b 0xcbc111875b03a1 0x95600087f0847f 0x4b616e812d0675)) (q (w 0x996126801d1705 0xc20ccc5410331 0xc3f2429394a6 0xa962188740852f) (w 0x1ffa157c35f0015 0xfe425442cd80ae 0x109c2c9804c85bb 0x1361bb84830d4e))) (q (q (w 0x2b1a175c2c10c9d 0x23fa177c13b0176 0x11da182c4711106 0xcbe12782b505ee) (w 0x26611d85730131 0x26dc2a0858d0181 0x8ee1fb81f48183 0xd5427a815f0131)) (q (w 0x10dc15088008133 0x26521a8c7f3067f 0x140416f43578a02 0xd461a8835685bf) (w 0xcfc1abc59f1055 0x1144000433f8fe6 0x10dc1f8435f8006 0xdb6228880086cf)))))))) (q (q (q (q (q (q (w 0x404c880d06ce 0xd443c987f30006 0x1fca1b8c33f0062 0x143c4ea42a18542) (w 0x172c0ac864c86ef 0x1b443648623034e 0x57c27a824d16b2 0x145415f83768703)) (q (w 0xf243494377849a 0x20e434484590896 0x13d41bb86530cb2 0xe644068873078e) (w 0xa84400843706ce 0xcfc018824d06e2 0x420083510f26 0x208401187f30006))) (q (q (w 0x279411d8a26867f 0x200409d84fd009a 0xcfc21a85a908a2 0x1360cf845d0e92) (w 0xf8a1a8c43507e1 0xcfc0268829086a 0xa742aa81a2809b 0x1e4c3b3804d0f26)) (q (w 0x16c1a5404d809a 0x2bfa0d1c0eb0172 0x2764026433f857e 0xb7c3f2829d0ee6) (w 0x1f9421b842085bf 0xb7c166859b0006 0x155412a42df88a2 0xb7e14e82df06cf)))) (q (q (q (w 0xdc647d865f1209 0x1a1a1bbc0df0099 0x32404743878cfa 0x188c1ad826304ce) (w 0x23e12680230cd2 0xb7c280829d0295 0xb7e14d89d484cf 0xf74026435b886a)) (q (w 0x13f408287730062 0xd6c3f2829b0b52 0x41421b82de820b 0x5245a38296820b) (w 0xa0c0bc82868293 0xc3402641798046 0xe262cf839c85bf 0x30616f82f30181))) (q (q (w 0x1e1428a82410fe9 0xe043fa4241849a 0x18544db81990956 0x904329883d143e) (w 0x8c126815d0732 0x10042f987850ff2 0x6663f28003059a 0x664120c65b0061)) (q (w 0x66415f82408333 0x10d43f28003059a 0x4143d980c101be 0x27643f2419984ce) (w 0x9060cc804d086a 0x71c11284770a3d 0xf44325886f0dce 0x24342fb843b076e))))) (q (q (q (q (w 0x1c3438d82df8bca 0x268c018824d01b2 0x8c2d484cd0482 0x99c3c287f90182) (w 0x13408287b30b92 0x462120c4fd0332 0x193a08cc4cd0a6a 0x11644ae88f90302)) (q (w 0x4644f4871b0cd2 0x2d04310824b0b2a 0x1cec1ff80bb0fca 0xb0c16082b70062) (w 0x13f412082b3057e 0x1fe401185a90b92 0x99c3c281050f66 0xa5a08cc199009a))) (q (q (w 0xf2a0ccc3e3086a 0x6641664241830a 0x28b416f41198232 0x172406c870d0e36) (w 0x36615f824d0046 0x30423c82cd06ee 0x66608c8437099a 0x11fc38d87bb0f05)) (q (w 0xfdc2308bad121a 0x4ec0fa861d0946 0x37c026845d112e 0xb3421b819913da) (w 0x666133811908f2 0x10dc0cc83570061 0x73c4a441998232 0x902028c0510e0a)))) (q (q (q (w 0x245c5c1815903b2 0x8c3348623083e 0x128a0ecc15f049a 0x17f4230845d178e) (w 0x14429a81d90e36 0x37c415804d0afe 0x16a425984fd13da 0x177c3dc84370182)) (q (w 0x46413381990efa 0xfc43da4051820a 0x4640cc843700a2 0x17241bb4051820a) (w 0x14608c843700a2 0x10dc028852513a9 0x1efa028c1990232 0x10dc0cc805107c6))) (q (q (w 0xae2028c1050232 0x4161318023058a 0x46621a83e31509 0x1ec400184510009) (w 0x1613380510232 0x141ad829b06cd 0x4662288050800b 0xbf406c4005800a)) (q (w 0x6665a0803081b3 0x135a06cc5df01b1 0x9061f181d9886a 0x202a14bc12f0609) (w 0x23b2120c1190482 0x46413382550ade 0x90612083510482 0x2a40d3c1a7011d)))))) (q (q (q (q (q (w 0x20745ac80990da2 0xae60af824d09ea 0x69c38d42c58956 0x2642b680a90bee) (w 0x93427a881d0572 0xb143bb853502be 0x1406f804d09fa 0x99c3c882410182)) (q (w 0x46402380310232 0x85c10c40df87c6 0xe545ac80550ada 0x1a3435286d10e36) (w 0x8c14b8225011e 0x57c1aa84f505fa 0x1b4438341a78152 0x8942b5808f0a36))) (q (q (w 0x24a210bc15f0446 0x11dc15d865116c2 0x69c1f38217065e 0x93404c80a90162) (w 0x13f42aa82950062 0x8c3f584f506aa 0x10d412a83d50482 0xbf4133811901be)) (q (w 0x14642c8051000a 0x37c21a800304a9 0x194414041a78232 0x188c25d8bc9056a) (w 0x12ac5ac86d10cd2 0x1401180c1136e 0x9040af824d09ea 0x13404c80a90162)))) (q (q (q (w 0x9541ea87eb00a2 0x69c12082670232 0xc2002c0df086a 0x10d412a80050ade) (w 0xb72002c11901be 0xd94362404d827a 0x306228879080a3 0x232206fc45112ed)) (q (w 0x24e208cc1650742 0x189c4954165856a 0x188c0828284834f 0x1a42082c24d0cd2) (w 0xf7c070421785f6 0x866242857d06b2 0x24e2112c59b0b75 0x2120c24d05fa))) (q (q (w 0x26f2133c00308ba 0x12343c942b98b56 0x10b42ac81d6858b 0x169c5c4877d10da) (w 0x1e241b584370e9a 0xdac162824d000a 0xbba162c0050f12 0x167c1c4858b15ae)) (q (w 0x10dc1628031111a 0xb1422e8730858b 0xb762498003059a 0x1e1216dc2db0061) (w 0xa3c4da42df88a2 0xcc40a684c2851f 0x167457385030b0e 0x2c341ea414d800a))))) (q (q (q (q (w 0xb7e16f87910b36 0xb7a182c31d0859 0x278c5d6432f828a 0x2784070847f0663) (w 0xb743c185ab115e 0xb7c182832f000a 0x245a070c2df086e 0x3843c742df8cd2)) (q (w 0xce41488334865f 0xd46002878e8523 0x278419843578f12 0xb9c32a8bac8663) (w 0x2c6c3014359890a 0x2ec018435b8a92 0xe9c24481fc8177 0x96612c803083fb))) (q (q (w 0xc2146c28d0061 0x5ac01842e585ca 0xa5614a803082d7 0xc21b3c5f10061) (w 0x9dc018427984f2 0xb6616c803084ef 0xc213dc27b0061 0x2d4018427384e6)) (q (w 0x2f605e8030816b 0xc2137c26f0061 0x169401843778b3e 0x5be0b780308703) (w 0xc212bc2570061 0xb5401842d385a6 0x5c60b8803085ab 0xc20b9c1730061)))) (q (w 0x9740bb417582ea 0x5f612e817c82ef 0xc2136c26d0061 0xba4018427184e2) (w 0xe7642f803085d3 0xc2012c0250061 0x242c01843a18d56 0x75f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16912449623),(1,2072663),(2,2040039),(3,123708816728197),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1573027),(14,1391668916484743209),(15,38388006936200201871032349),(16,108202661339683947062591529),(17,67),(18,846777894210412596),(21,1139514072167260328),(24,1474612),(26,8781713155606768705717),(28,10551960982613844508679),(29,1441187619047546897),(32,1148524018724503604),(33,999917878961578119),(35,16912916604),(36,13825794191),(37,15436669071),(38,1013428677172764817),(39,9076811514592278274183),(40,9408911461309530554439),(41,117658213949526),(43,138555177050236),(46,140204444524760),(51,1013429776952918153),(53,869289845570257029),(56,1135044007711178792),(57,549493036447744019),(58,1396172513494868009),(59,138552827191382),(63,113262516625542),(66,864795044384989340),(70,7121289991448763318432),(71,1072094461326914589281287962642),(73,139100369043618),(74,972878685320405128),(75,136905573982377),(76,55528894308372),(77,139103724937380),(78,4685936917165254262831),(79,138554371768461),(80,118209647952019),(83,1044949475578585250),(86,572010483352510493),(89,139104932896956),(90,10000425012),(91,761166618121920564),(92,7969714102104635875461),(93,10537312308),(94,10000310324),(95,4685968447312864198697),(96,138549740183592),(101,1860034479557951510),(103,102266460979345),(106,136905708314840),(108,4686036000755102949417),(109,136904567431383),(111,16912711777),(112,136902151045160),(116,1139538264443338916),(123,1139511872942538909),(127,1103503969194827933),(129,1914087020935282696),(130,8782592875429484397964748338118660),(131,4095636594410358423596),(134,37783433323410446352719904),(135,38387896273771601955635238),(136,1130525566757953671),(137,1139537164662710374),(138,9261301474976778084557),(140,31435797858557162946723845),(141,12654934865555545899046),(143,572010483352567861),(148,7121298997548305105056),(150,9334921797192333410464),(153,38386973733877892142907421),(154,1139528366422401110),(163,1842008535035191302),(164,1139547611432755296),(165,136904768676024),(166,76775977087053078440870056),(168,9334921797191997907104),(169,123709958054045),(170,1099005867796832419),(172,11363757328498919055401),(174,369324309858295813),(178,19647332230744382502076436),(179,963876435277455446),(180,589385676195812714953657517110199597547526),(181,95119098552372),(183,92919806599220),(184,125905424130100),(185,125905692565556),(186,125905155432500),(187,774711505958502453),(188,93695662009124756369096708),(189,1026915284316102788),(190,1026915284114505781),(193,2150190453584585897409895756611588),(196,1032552009588853040692421230612),(200,67132261031769992436841700808414363654),(203,8560329705974398263431),(204,1121499673254854708),(205,126455112851590),(206,1035923583149596809),(209,4381522934052738601692297142878353),(210,314465182133603519358027694100),(211,421971238626584757636342773433308958490630),(214,257511175503594338563137994769),(215,17614096554156082120668583234478899241),(216,869298643609600052),(217,628949711360505988119847649435),(218,10957937993567776972841),(220,1139544857821593757),(224,1139514613868953628),(225,1400676115739484201),(230,307041168527758110209454997532),(232,463926290983329833),(233,103364630290565),(234,17047683159),(235,9408708773486836072605),(236,1139547610224992356),(237,140202833797277),(238,609136020532996765649785241748),(239,102266259734690),(240,76473560971029159586562205),(241,2398355981899418304541),(243,114859759342613973703311405),(244,127008962699471),(247,3984960646211441106985),(248,105016045478050),(249,1139547610023469237),(250,136904298856605),(254,9408947489558740271319),(255,139101174472756),(258,130879428319478576329433129),(260,1648378493358686257),(261,108210962388052657274740804),(262,127008962420909),(263,631425288912419899384035377314),(265,1860056471401119782),(266,1878070867628875802),(267,562985691106246678),(268,77078097902025242631143639),(270,1148554259388358860),(271,1148544913942167758),(274,1139547611433074904),(277,32038674262801896899411984),(280,1387144422915194909),(284,102266461036706),(285,136904298832029),(286,106115355779234),(287,477900471655389176424458264617),(288,4685765761686911057940),(296,463918594938552340),(298,16913186940),(299,12550823988),(300,12013690932),(301,139104932896936),(303,9335079424828760301736),(306,463926290513469460),(307,712733),(308,586853704731351957705168593062),(309,74357424381469331744276617),(310,103916265316404),(311,101715899752500),(312,103914923008052),(313,846777896022474804),(314,1950162546862833712),(315,9002857885867223187508),(316,9002839868169239298100),(317,9002857882567748780084),(318,76471679362599595298521236),(319,139104597270716),(325,9408708771837098868896),(326,12953526324),(327,9408960980014106689696),(328,9334921800491069620384),(329,9335178503470135394356),(330,16711622708),(331,572010484359241776),(332,16980123821),(335,13209201878897367883817),(336,139652339056737),(337,108210298305266003730644999),(338,1139547610023682263),(340,1720444884026662977),(341,56630687735849),(342,136904768757953),(343,1031444175261311109),(344,1022421581635739802),(348,9187491979034535583942),(354,9187491950993028603944),(356,8523538482),(357,13208337187768711561257),(358,138555176222816),(360,1945608371646890016),(361,103916399468596),(362,139100906020916),(364,106115557072948),(365,106115556941876),(366,1121520013548380200),(367,238048428597286),(368,16980574422),(370,103915459944500),(371,140204712845519),(372,139100905775156),(373,123617277219031559224901678),(374,1116972981668618372),(375,4949472511958968892373066103193757),(376,1135011022027219100),(380,1819512527936544812),(383,11806488200064071442464),(386,12953526312),(387,210015244501051),(391,1720444884026638383),(392,1148524020670759074),(393,1720444882952806462),(395,17047224511),(396,77077322904563873509294228),(397,17047216301),(402,16980549846),(406,812187197062890234389511913540),(407,12953387048),(408,68010121106634756729339944),(414,80273342496835),(415,1387177409069359124),(416,139103590326429),(417,9408839394919600980130),(418,4686022485558174384160),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(424,15503523880),(425,936854835097075848),(427,11275124776),(428,631425892895651302143604097064),(429,9408965512754483560623),(431,794711),(432,13691822212),(433,15302434948),(435,1098984423897145396),(438,139653010145405),(439,1148553161353314526),(440,4564076989306493200753414055018534),(441,31435871780660140451348487),(442,12027736550504854511622),(443,16712114228),(444,1013428677844263047),(445,16980549732),(446,563008233376587829),(447,126457663250566),(448,16443547700),(449,1148557006153883817),(450,9408979023553902657698),(451,1950111969327956028),(452,136905708208309),(454,11806488217657465446417),(455,126035128867289459990233148),(457,123160269340877),(460,391858250913751047),(461,15053020595190753755202),(462,16442687540),(463,923326993851793540),(464,9002839868169843277876),(465,102762532044911760753590292),(466,932334193106534532),(468,32947139744644019507281964),(469,986377388634980484),(470,3726634151795065528361),(471,1139514621251829812),(472,1139547610023649464),(473,76473634987712128990503090),(474,463918593730748438),(476,9003056068993060839629),(477,123709555400911),(478,1121531561642000436),(479,257511175503508768520681955336),(483,1787965339506745350),(485,262463237744585288282276012038),(490,139102583586856),(492,117658214178902),(511,136904768676021),(513,1603338098971156521),(514,13134545706772720951337),(515,77078356174465467019624610),(516,1121520016703365301),(531,999917878962077846),(532,549710667369995814319500083332),(534,12415664168),(535,9076798001593969721415),(542,3800421137435886690326),(544,5172603779724764302148122281754800),(545,139103657705574),(550,140203236532443),(557,1148524019194282141),(562,122408425186410819356295234),(567,193520556695584),(570,1335399),(583,628947897160002727845331353750),(589,1121531560098963625),(594,851250155071479861),(600,15436906723),(602,572017632325795872),(603,486445391383273513),(605,1387164214594281513),(610,1062977070777794724),(613,886464203846024866999950450725),(615,16711950505),(616,139101174259764),(618,1026944424730042468),(620,13208364209916567142441),(621,1148541614534877392),(622,2398355979149968146454),(623,169878909001766),(625,123155772080215),(627,463926291117547561),(637,106113677394007),(648,4685936921013544984617),(649,3800484190579449045033),(650,11363649245956354228265),(651,2150098845719447346883892655210500),(652,314468205850118609733897420808),(656,1639378441399271468),(661,1139541561568633005),(663,16644276321),(665,1135037413527748780),(670,463918595878404137),(671,1648386740300013614),(677,9408884439714182652111),(678,626473226744603367683754729513),(679,1144045712428351662),(680,1139511872942481555),(684,9408947491206262562978),(686,4685896368825353682976),(700,9187347846801680384148),(705,9335174033409303806120),(708,38387453493361538668937248),(732,13134550210374361489413),(736,762647537982355846428642156585),(738,136904768684216),(744,1144006668691431464),(753,106113677393948),(756,1139544861982810300),(758,16980476092),(762,1787976885251268612),(771,140203706269886),(772,138553766936645),(773,12101532540045590077457),(775,1751958533056086060),(776,1787965337157812228),(778,1823994134176776196),(779,1842008532686258180),(780,463918593932075030),(781,1878069772278399036),(785,3547445),(786,9187541525778134745284),(788,1783494179029631042),(789,7969961814929628725395),(790,3350811),(791,3383583),(792,30528845325002498646450198),(793,3547423),(796,1612345298226176041),(799,68009198652320438912565405),(800,3481897),(801,3547433),(802,1013431976446263441),(803,1603336999258103813),(804,1783483730447679532),(805,14942340130748496445506),(807,1842030525603495980),(810,123709958062285),(811,160950945671151468505186172948),(814,1139547611432681641),(820,3547447),(824,2150158270771006118245676999983148),(827,140204712960188),(830,3547457),(831,80273342496875),(836,3481929),(841,14610298737421724516418),(842,1026900988382969956),(843,864771401797632064),(844,1134987379439861884),(848,8523620439),(849,3514709),(855,1139546507760279709),(857,869298094323564692),(858,7121289991448763343008),(859,1441187619047645213),(860,1143994578694602878),(863,31435650401713008331194376),(869,3416421),(870,3481957),(876,3481959),(887,963850593599782998),(890,1035908187637710950),(892,1008886589873487968),(893,74357719601440902302318798),(894,572024229395562561),(895,4990047236500344324670219076403335),(896,472924530878593241725456924680),(897,4612163442870050668548),(899,107598382910851808959569961),(900,3514697),(901,126034354072493372836585513),(903,136903694753961),(904,1134992872366907445),(907,1603340847951962213),(911,1139530566855147724),(914,1035947775090065607),(918,139103322169537),(919,16980566252),(922,123709488210113),(923,17114833125),(928,1139534415481471191),(929,1130522268155822230),(933,1139538264174731440),(937,139101979811997),(945,1148557009912266936),(950,123315045764145495258267714),(951,1148554809747972277),(966,1711436585125765173),(982,75264081897717705106325636),(983,136354073264332),(997,126035018141776923609833493),(998,1071984270032773325),(1002,139103590383803),(1005,136349240836228),(1007,9408979023552426016954),(1009,14942340133497879494722),(1014,13208422760010325221414),(1046,1540287703718486098),(1049,210015244755038),(1050,188022797295638),(1052,3383639),(1054,3383607),(1055,3416445),(1057,96716463925156081215733777),(1059,1589840493758890006),(1062,170430141284405),(1063,140204713124076),(1065,3383679),(1068,1040471),(1074,140204713083068),(1077,1148554259522642124),(1081,139653278580805),(1082,1612349146651205673),(1087,3416405),(1094,12415565864),(1096,1720444884831944769),(1098,123709958062287),(1100,1112492474403037332),(1105,136905774579798),(1107,16980418748),(1109,139104060145843),(1110,262470492037476332793191841836),(1111,1121530462735098040),(1112,16980549684),(1115,139104999710901),(1118,140202833805519),(1122,3416373),(1123,16980222140),(1129,1724914395571945504),(1130,1148554810553598136),(1133,963858837386477632),(1136,16980082797),(1137,3383655),(1138,2941285),(1143,1148554810553467064),(1145,1139516820946288797),(1147,9408974512256620175567),(1150,136903694680233),(1151,1441221706257014832),(1152,15089914069593136472110),(1154,4686022485557972975654),(1158,1720444885033271361),(1163,170428463489062),(1164,1139514621251829917),(1168,3514711),(1172,89464348029142593159110694),(1173,1396185707835727910),(1175,572025878662783014),(1176,13134536697924198768681),(1178,188022797295686),(1179,6789217066326187851933),(1181,130857454665901),(1185,1071984268556165296),(1191,15302434981),(1200,1878038431565905940),(1208,9187509996179675922528),(1215,1148557009711120574),(1219,10920927384338228887560),(1221,170434436153382),(1223,9076870067985173766183),(1228,170428664815654),(1231,7084252354570109820981),(1235,3800484180132679155729),(1237,130857454641328),(1240,139104932896952),(1241,76473671809121789301661864),(1252,572017632325673008),(1253,257522661627167870579594543126),(1254,564557484216872355952596328596),(1256,314470321470415540720478142508),(1257,186923755429908),(1260,8523849815),(1261,1860038328989302806),(1264,1013428677844263072),(1266,1013430327178879136),(1272,1139516820946329748),(1274,7221164292126739657100525423853604),(1277,139105000005820),(1279,16644276349),(1281,1022420481855627428),(1282,140204511650014),(1283,1022418282630906004),(1284,9408965512751396298927),(1287,70124818809619494066225312),(1288,1612345298226176038),(1292,1720444885033214017),(1293,140202833797265),(1295,170430141284371),(1296,1148557008100319422),(1301,421967749342159461738097653846165642330116),(1303,115464222261428487545389103),(1304,1720444882952527919),(1306,37480722203630075017445425),(1307,1139542110049312935),(1308,1819512526996881452),(1314,1148545463832150192),(1320,77078356160925530475372706),(1323,1144020420103487504),(1327,269902968788186869195566759980),(1331,38387896201692564689485856),(1333,1071984268623061157),(1334,139105000128717),(1335,38387453479834795660148768),(1336,1139544861982556347),(1339,1837526928593633346),(1341,9150449820414983725109),(1343,2941239),(1344,572008833883791398),(1345,2109531549725444853037173026586632),(1346,138551350796352),(1349,140203236565190),(1351,9408978994413287415970),(1353,2398355985747843219478),(1358,7564011834922329342097),(1359,1148555360443285679),(1360,1148554810553598168),(1361,106397573658627413702639648),(1363,1396172513696170031),(1366,1139547610493419735),(1370,131407076188294),(1371,16644833405),(1377,16980590821),(1380,1148544911525945506),(1382,1044961021390258340),(1383,13135149190774271000644),(1387,136904567357624),(1390,972878685320413319),(1391,604183654732200676539210301572),(1394,98966516703367),(1395,136905708314808),(1396,140204444524728),(1403,9187527981989809660036),(1404,1540287703248683030),(1406,58337607600939420448153748),(1412,140202632265903),(1414,136905573982401),(1416,76473561164678446676459677),(1418,136904298971329),(1424,11806208975238309740589),(1428,139104060186781),(1434,51682885484597),(1436,16979435581),(1443,139104932782273),(1445,3800484194429417340950),(1450,1148554810553540792),(1451,139104932921559),(1452,1603338648727339044),(1453,26296571781038489540403204),(1455,1013406682913554568),(1459,9408979025203170099362),(1461,136905774579814),(1462,15101264017),(1463,1148557009912398008),(1464,1008926177124515936),(1467,16711868597),(1468,572024229797994543),(1474,8560118009301034123397),(1477,8191327264454791561351),(1478,140204511649982),(1482,186923755388948),(1483,1099008066954502340),(1484,195720251244645),(1488,1035947774888738918),(1494,981897982156013608),(1497,9408979010356273127603),(1498,139648446742625),(1499,77078319204407881947021516),(1500,14905446628856040955950),(1503,13134550211474074664996),(1505,1139540459775082653),(1515,70427898814747243195924628),(1518,9076843046387410395302),(1528,123155772317792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc21dbca030061 0x97417843c1940e 0x9f613e803085e3 0xc21e4ca370061) (w 0x26cc01843dd94a2 0xf8e4e6803087bf 0xc21f8ca8f0061 0x2bf401843f98af2)) (q (w 0x104e45b8030881f 0xc2050c0a10061 0xd04018441796ee 0x107e31580308683) (w 0x2b92210c76f0061 0x974042442384ba 0xc6618c8030810b 0xc221ccbb30061))) (q (q (w 0x27c4018428b8516 0x117e44c80308877 0xc21c1c3830061 0x3dc0184463926e) (w 0x7ce0f9803081ef 0xc2233c6af0061 0x97c01844698aa2 0x11ce12e858284bf)) (q (w 0xc2134c25d04d1 0x9743d640938126 0x11e6359803088ef 0xc21ffc3ff0061) (w 0x2b7c01844098812 0x120624d803088f7 0xc201ac0350061 0x4b40184047808e)))) (q (q (q (w 0x4a60948030825b 0xc209ac1350061 0xac018416782ce 0x83610680308057) (w 0xc2177c2ef0061 0xa3c01843898712 0x53612e814c8063 0x85a12ec43303f9)) (q (w 0x7543f74217819a 0x108e2118adc851f 0x1cba245c45d0fe1 0x9ea134c5b704d2) (w 0xbaa169c25705a6 0x140c11242eb856e 0x504020422588e6 0x1764244860088e7))) (q (q (w 0x11ac5a5448d8b5e 0xc0004491819a 0x15ec2c582788003 0x61406482848937) (w 0x7140ce81bc830b 0x2a8c22381ae833b 0x19d434286bd0652 0x126c1c441af825e)) (q (w 0x1743f94285852a 0x12fe14d8ad68937 0xacc15f85ed0fe1 0x12dc00e851b0976) (w 0x93426f82308993 0x10dc56b4231830e 0x1fa4264878289a7 0x1fbc26787e7000a))))) (q (q (q (q (w 0x10dc2c583888993 0x1c8433e884289af 0x12a45b686d1024a 0x13c428d855b0e2e) (w 0xbf41ef85e70566 0x122c3f387830b0a 0xbbc39c85c50b7e 0x143f484cf09ae)) (q (w 0xddc5aa87f3086e 0xbbe3f784c9052a 0x1fc42c5836707b1 0x10dc1bb81f30712) (w 0x133c11f878283e7 0x1f9c00287e903e6 0xbbc3d8829b11b6 0xf2a0f9c7ef0926))) (q (q (w 0x99428e83030612 0x12dc0e184e7030a 0x1fc412684cf0f06 0x1fcc45187630712) (w 0xbbc3d8829b03e6 0x1fa43e187eb0fce 0x6163f78437000a 0x1fbc0c28437097d)) (q (w 0x8fe36c87ec83e7 0xdc2177c4370935 0xafc17782fd0b92 0xa5412682250fe2) (w 0x143f4818709a6 0x8963d88783086e 0x43e0c382fd021d 0x1fbc0c281f30449)))) (q (q (q (w 0x1f920c2c7ef099e 0x24aa0f9c18508a2 0x9a4368817f0cd2 0xb5c28d82390e2e) (w 0x114c2f585e70e72 0x228c2c285090eba 0x143f487e709de 0x19740c287e5064a)) (q (w 0x1fbc14e88fd1362 0x8942338052844b 0xa740c287e50cba 0x7cc3f887b10fde) (w 0x676507819c844b 0x114c39c813903c1 0x19743f841e18eba 0x8e63f7829d03e6))) (q (q (w 0x5440ce8b8502f9 0x90c28489b10636 0x143ae81670522 0x8e42d38225053a) (w 0x7cc3f841518fde 0x7843f8415182a2 0x54409c873908ae 0xa7411282390af6)) (q (w 0x5460c287e50fde 0x70c3f385230299 0x143f4813500ea 0x1fbc14d81510f06) (w 0xe341098672826b 0x6143f281350f62 0x5443c181870be6 0x4d63f780050fd2)))))) (q (q (q (q (q (w 0x157414a82b30055 0x4dc3d88739015a 0xc3409a87210282 0x1fbc00287e9030e) (w 0x11c409281510f06 0x1f9a056c1850fca 0x2a8428182fb0a9a 0x1e0c00287e9077a)) (q (w 0x1fc42e9832502a2 0xa404341358fde 0x92c390847b04f2 0x19a438482810c16) (w 0x156c38b86d10d9e 0x84410d884f0a36 0x97c149854912fe 0x1d740c382fb0a9a))) (q (q (w 0x1e0c27985d30fca 0x2dbc3d880050fd2 0x38c4d887e706aa 0x1ec409a80e501ba) (w 0x2b43f988a3030a 0x1fbc0a887f1064a 0xa414d84068053 0x1fc405687f31146)) (q (w 0xa60f987ef0eba 0x21e4bf81f10ac5 0x96c3f3801d0b81 0x143f487f30ba6) (w 0xc940a887830fde 0x1f9c25280b2803b 0x199432086d9053e 0x1fa40c3801d1256)))) (q (q (q (w 0x6143f287ef000a 0x8200ec1510f06 0x20f4471891705ea 0x12dc25d851d0ca6) (w 0x7403b4021830e 0xf8a00ec1850fca 0xa5401482e90176 0x14c3f78151003a)) (q (w 0x1fc44d881850fca 0x7cc3f7801d052a 0xba405d8276803b 0x1de12b86b480a7) (w 0x1f92056c23f0cc9 0x232059c18508a6 0xddc1b382db04ae 0x1643808334811b))) (q (q (w 0x91c11e8721059e 0x61c279875d0446 0x1fc449787f281c7 0x23407188f303ae) (w 0x143f4875d030e 0x5443c181850fca 0x743d8829b0052 0x7605987390fde)) (q (w 0x3ca014c25904ed 0x21ac253408d8176 0xde01b86168167 0xc1a071c17304f5) (w 0x287c0b440e588e2 0x241438d818f0cd2 0x174415f824d121a 0x36c56b8783052a))))) (q (q (q (q (w 0x3042e48785086e 0x12cc3bf825b0f22 0x4941a241358be6 0x4d609a878e829b) (w 0x1df20a8c0c10f09 0x30209ac135065e 0x4d40b3c7930e6e 0x16bc242838482d3)) (q (w 0xfdc219849e833b 0x22f45d641e1890a 0x13342d7843304ba 0x4d43c981e183c2) (w 0x1e3a09ac1690f0a 0x4d40f8c78305ba 0x4d61ab81690f0a 0x54c398416988e2))) (q (q (w 0x54e09a846108ba 0xdfa0f9c4330c89 0x16ac21882b9009e 0x127c08a8724809f) (w 0x1754219858f084a 0x5a43c28ac30e5e 0xd4409a84610a46 0x4540a98790822b)) (q (w 0x4543c884510f0a 0x1e1209ac167022b 0x4543c9813503c2 0x1e1208ac3510f12) (w 0x4541ea80c103e2 0x141d3804e822b 0x4d615e8240809f 0x54e185818b122d)))) (q (q (q (w 0x12245d68529109d 0x166c43282d70fbe 0xcbc2d780c105ce 0x2b3c2f741678f1e) (w 0x23a0b4c5c70ada 0xe8c054824d154e 0x19a4070877d0f16 0x12e436786a30da2)) (q (w 0x1e1c0028789095a 0x13bc1aa8417022a 0x143c481150f0e 0x7860b387930f1e) (w 0x1c6a0f8c4170f1d 0x24043078307070e 0x1ba43738465013a 0x113c12685210dc6))) (q (q (w 0x1dfc3c582118ba2 0x1e24070877d0bbe 0x642109c793000a 0x113c1cd864b028e) (w 0x1e2c1268aa70546 0x12b4070877d0efe 0x1e1c002878909de 0x238c1058447022a)) (q (w 0x1b4436486690c46 0x7c40b182130e2e 0x12b4060835503c2 0x1e2408a878709de) (w 0x58e0b3878f000a 0x2efc0f5821103e1 0x58c34286cb0e2e 0x3843c4877d09de))))))) (q (q (q (q (q (q (w 0x3042ef878f000a 0x1dfc3c581670f26 0x30608a878706aa 0xcc208ac7410661) (w 0x3043c28431009e 0x1e3c06087850276 0x1e0c162878e8183 0x3041ea81510182)) (q (w 0x30413387308183 0x1cc409a841682a3 0x494070877d0182 0x5443c18431022a) (w 0x11743c883590f26 0x13c21880c10e62 0x105a070c1510f06 0x30439880e1015e))) (q (q (w 0x1e12070c1510f06 0x30439880e108a6 0xc0c240c18f1e 0x2e8208ac72d01c3) (w 0x1eba09ac7af000a 0x2e64402415188fe 0x13d40cb80c082c7 0x1641df416789da)) (q (w 0x6462778716830b 0xe541c5801b006d 0xde22888248037 0x142974197800a) (w 0x2c1578acc83c3 0xfe01f839083d7 0x1e409041f180aa 0x2d1c3fe407988fa)))) (q (q (q (w 0x3cc2f1845d008e 0x302105c0bd051a 0x2fc402341c5838a 0x82c01281ff05b6) (w 0xb6c5f8420b851a 0x84e22e85e28423 0x7410584350ff9 0xb6c20489fe8417)) (q (w 0x10cc0798047004a 0x2f4105814504fa 0x9600e828d0012 0x51420f84090fb5) (w 0x9da105c433051a 0x282112c8b103fe 0x82c37c80b5081e 0x844146801d004a))) (q (q (w 0x2d412c8225008e 0x94105828d0df2 0x8940238213003a 0xa3437c80b504b2) (w 0x9600e80250416 0x82e2bf859504ed 0x84600e84170ff9 0x302109c2430181)) (q (w 0x19c254417182e2 0x3c402f804308fe 0xa340a2843301a6 0x9600e80250422) (w 0x92021c4750ed1 0x96413c406788a2 0xa3401540f1816a 0xae033804703fe))))) (q (q (q (q (w 0xe0c033c451008d 0x123a015c0250056 0x35c2c2858f0baa 0xa3421d841301ba) (w 0x19c14684d1025a 0xac0128493003a 0xa605a8028804b 0xa22015c4570e89)) (q (w 0x34c3ed40d794fe 0x146c1e140d381a2 0x19d42b8861a825b 0x9da108c3271526) (w 0xcca11cc57d0b22 0x8fe18881df1412 0x664121cab7008d 0x53c18c828d044a))) (q (q (w 0x35c43a419988f2 0x14d42a08813030e 0xe4c1eb83fc81af 0x35c112c6010ace) (w 0x5ac17988090182 0x8fc199817303f2 0x1054239823d019a 0xa3411c845f004a)) (q (w 0x92c23c814f0632 0x2dc206bc19904ae 0x155c22283c301be 0x40411285ff0a8e) (w 0x75c19981f903ee 0x2b9c1ee8473129e 0x35c2108559047e 0x6642cb825704b2)))) (q (q (q (w 0x8e422f8025082a 0x11e40a78319051a 0x4060ea802481af 0x4020a7c4510df1) (w 0x1dc1fc40d781ae 0x11e4146807781ae 0x66642c802481af 0x35c09c802b0ff9)) (q (w 0xac00180468057 0x61c248402b804a 0x10540ec81490886 0x13ea0a4c0c1000a) (w 0x2b9c1c4814901be 0x35c09c802b0902 0xae146845f004a 0x1da06bc8591001))) (q (q (w 0xa3423c802b028a 0xa140138af68057 0xa34156843701e6 0x9e0a2802b05b2) (w 0x5143b88041051d 0x9e0128415004e 0xab421b8bd70509 0x40403bc145051a)) (q (w 0x1dc414540f3804e 0x514013807701e6 0xac0ff8242804f 0x8cc0d84077804e) (w 0x1764299844081e7 0x2c242a48a9f0726 0xa3407985a715ce 0x9c0ff8025082a)))))) (q (q (q (q (q (w 0x1402183110362 0x1de01582d900ee 0x7fc02389d906d9 0x9403b80270056) (w 0x2ec22e8748804f 0x10401280270002 0x14f2015c14508ea 0x1c3c17980c10802)) (q (w 0xa3401284370252 0x940ea814508ea 0x138a015c02b0be6 0xac01380bb06be) (w 0x17c060402b804a 0x2ec13387448083 0xc2012c025004e 0x2dac40b838901ba))) (q (q (w 0x9400280430332 0x302012c0270056 0x156415640278a12 0xae2d380050086) (w 0x75c01584510fed 0x10c14d845d0e7e 0xed40604031800a 0x33422d805f849a)) (q (w 0x2c5403bc0250e76 0x30206ec0050086 0x1d403b80f3899e 0x14021802505e6) (w 0x118441686b10cd2 0xc4228845d01ba 0xac03b40758802 0x10c14d80750672)))) (q (q (q (w 0x11742f18031000a 0x133c02f402b88a2 0x944008817019a 0xb24228802b000a) (w 0x252015c025049a 0x139a018c0d104d6 0x1cfc39e805f85e6 0x91c06081d70672)) (q (w 0x1402180250e1e 0xa6c477859d0282 0x1d6015801d086a 0xce4060805f1019) (w 0x205c52b870f01aa 0xa6c002802500ea 0xac00e85ab086a 0x1fa02fc1410102))) (q (q (w 0x184035835307b6 0x1a5413286f480d7 0xc40ef81fb00d6 0x160417882a70846) (w 0xcec19c8109015e 0x91c02f8b0d0182 0xa6c012870f01aa 0x10d42ef80050086)) (q (w 0x504015801d0b56 0x15640eb8bf08063 0x17142d580430432 0xa6c2288b0d000a) (w 0x10e015801d086a 0x21cc395815f134d 0x3040218817101a 0x2c342ce870f0062))))) (q (q (q (q (w 0x7421a8025000a 0x238c14f40318056 0x10e20181b50d92 0x13c4f087350269) (w 0x11742f180430fee 0x3040188025000a 0xac00e84350e1e 0x13c26a84a88063)) (q (w 0x35401887f5028a 0xac00e84350b56 0x238c102402b88a2 0x202c20286d10d92) (w 0x1c3c06a86090182 0x16ac5a38815103a 0xac000801d086a 0x250a015c005004a))) (q (q (w 0x2a2c2a0821f1592 0x89c327403189f2 0x2404193832b05ee 0x5541b0404385fe) (w 0xd1c3b885030b3a 0xac3ed405f86c6 0x70c4c54017802e 0x10ac0c38695049a)) (q (w 0x25c21a80c108ee 0xd2c1a4805f069a 0x1ebc2d5859b026a 0xe7c34c83ab0e3e) (w 0x1c7a035c017074a 0xe7c34c83ab082e 0x5e0358017074a 0x7f2035c1370171)))) (q (q (q (w 0x10dc1c440758b5e 0x1fe2cd8b6680ef 0xea2029c8b100a5 0x63c1b940818a16) (w 0x25e2858a5e812b 0x68a05cc5c9145d 0xa7406040d5826e 0x6442f087ca81bb)) (q (w 0x132c06080b7095a 0x58c35686d90d12 0x1b2c5df82510966 0x13bc2008af90d52) (w 0x30205bc3550002 0x5ac0604101846e 0x4d611680c08253 0x3020a0c5050181))) (q (q (w 0x914060414989fe 0x58e11780c082ab 0x302032c0650181 0x5bc060406380c6) (w 0x5be0c980c082d7 0x3020c7c1950181 0x6dc060416d82da 0x64e0de80c08323)) (q (w 0x3020cac1bb0181 0x67c0cd40c1837e 0x5ee0cf817a8333 0x9220bbc19f02ed) (w 0x5c3ed419b833e 0x131c0fc8176802f 0x75a0cfc59d0c4a 0x23945ac41a3860a)))))))) (q (q (q (q (q (q (q (w 0x145a0d8c4ad1422 0x9c2e241b580aa 0x3cc0a741b781ba 0x53a0ddc7db002e) (w 0x53e3ed8017086e 0x67c15f80210d29 0xd3402f8017052a 0xac34b80050dea)) (q (w 0x1f6c2e281bb0fb6 0x105c3ed4021829e 0x18a40b0861080bf 0x10040d88073012a) (w 0x43c29b805f0dde 0x13b433f833d0b92 0x140c34a84ad002e 0x61c01586970042))) (q (q (w 0x1f6c00286f50376 0x1ce2d3838880bf 0x53c039805f0d71 0x74437a405f8fb6) (w 0x842818695000a 0x6ec02f8017057e 0x5e3ed802b0d2e 0x8624c846d14ed)) (q (w 0x17e002802b0f6d 0x1c1c15988e11049 0x1ff4365870b08a2 0x19c2039c4f506aa) (w 0x13d41aa81af08de 0x25640c812f0d7a 0x13d44c381b51251 0xaec2238094829f)))) (q (q (q (w 0xfb41964095856a 0x51c3408095072e 0x60c34284f506aa 0xad415d863d029e) (w 0x26405888190152 0x206415a814f03e2 0x2c405484f506aa 0x256342863d0132)) (q (w 0x18f402a803f0351 0xe5c290403f8d0a 0x1b34201870706ea 0x93c131865908a2) (w 0x13d40af83550392 0x13ac2a28bc280ab 0x24c438384ab0a36 0x196422886cd104a))) (q (q (w 0x12ec27a83550ee2 0x741b488130b62 0x5fc1b280af0e8a 0x51c3408055029e) (w 0x13d401f83c70dca 0x18f404a835502be 0x206404c80a90162 0x2640a38a770046)) (q (w 0xd540af84f5007e 0x29da02ac0231032 0x51c02a838b07d2 0x20640118685007e) (w 0x26427a815f06aa 0x120c0a8405580e6 0x25621883ba80e7 0x9ca058c05d0fe9))))) (q (q (q (q (w 0x17da05ec0bd02d6 0x33405b414f91a6 0x1c6450c897082a3 0x2dc57c87f51242) (w 0x37401587b3019a 0x100400080050fee 0x1b7432189288307 0x144c31c81d1063e)) (q (w 0xac3d984f3030e 0x67e00287f70306 0x274c2dc845d16b5 0x12b42798001016e) (w 0x18e436a86cb10fe 0x143fb87c7033e 0xf44314419f8306 0x46c36c893509b2))) (q (q (w 0x56451582f90cca 0x41268187067e 0x24d429f84d88237 0x20f441c88e3154e) (w 0x185408d824d0ca6 0xe642fa80c70dda 0x1f1c126815d076a 0x1fdc1b584f30ff2)) (q (w 0x2ba2063c401000a 0xac3d980c7052a 0x67c3fa85f30306 0xf3420c40c781ae) (w 0x3c400b40d78836 0x10602080630322 0x2352063c0c70ff9 0xc14479411b804e)))) (q (q (q (w 0xc1419941838426 0x174c53641918426 0x2643fa419f9162 0x1f7c07f83848353) (w 0x12ea07fc5af0912 0x4a40e241af8c46 0x1160b7804503be 0x5be0a4818f17b9)) (q (w 0x153c295819b0acd 0x66e0178176831f 0x13120dac5230069 0xdba0ddc14102e2) (w 0x13e43e641bd8af6 0x291449d820e837f 0x1140c941d78a82 0x440058016808b))) (q (q (w 0x461f9800b802a 0x561fb852d0acd 0x4c004800f002d 0x279439a800a8013) (w 0x130a007c14513c2 0x4e2d0853102da 0x1f920a2c063002d 0x104400d40c7818e)) (q (w 0x2ad4212401b8152 0x1814303858f0222 0x5140e241118b5e 0x118c1698163008a) (w 0xe0407881410176 0x2a078c171111a 0x38412a41458a52 0x23609d808c81c3)))))) (q (q (q (q (q (w 0x18fa0b6c4890015 0x4d609f8339026a 0x31a024c0490181 0xfdc00540c188a2) (w 0x16340eb854b027f 0x64e2268485140a 0xb9c0cf848d0015 0x76609b8a9c838b)) (q (w 0x38e1c082e501c5 0x2884173819f02d9 0x179422c808082db 0x56612681588103) (w 0x19dc0e28549075d 0x11340df800a83e3 0xf1400541bf8a82 0x72404b878c83ef))) (q (q (w 0x240a48192812f 0x72615f899e8327 0x48c090809101f5 0x4e0098b108123) (w 0x3ee40b84031019 0x11b424b804314ed 0x274418788ac8087 0x59612781648247)) (q (w 0x27453783eb0455 0x27617e846d0b12 0xaec46381f71159 0xacc15a827f0566) (w 0x7de00481b90402 0x9c5ab41f9823e 0x4661ae811883f7 0x29bc38d820305bd)))) (q (q (q (w 0xbf4236853b0bf6 0x19a401981a683fb 0xf3c36388470d7e 0xfa42c4802113a2) (w 0x24045dc88ad08ca 0x90415d82fd02ca 0x6340568b78834f 0x2b612689d1154e)) (q (w 0x52429184af0025 0x31430840138012 0x19920c6c7d9018b 0x54c019803d0206) (w 0x4641aa818d0067 0x624330403d849a 0x177c1aa803d0506 0x4a01ec2fd049a))) (q (q (w 0x204c01e880906f6 0x192c34986e7015a 0xaec0d3820103fa 0x1f6440c824102ca) (w 0xbf4223844f03f6 0xfa436380208027 0xaec48088ad011e 0x12545184021856a)) (q (w 0x1374344871b0036 0x62c01986650cd2 0x7f453b814702a6 0x104408f82610042) (w 0x1f6440c80130152 0xbf4223844f03f6 0x6e4e8809c8027 0xb42009c12f0025))))) (q (q (q (q (w 0x4bc17d8461070e 0xb5c1ad87df07ce 0x14a446382b31232 0x174c17380ff0f5e) (w 0xc7400988270b5e 0x242009c00903f6 0x29bc38d82070c66 0xce0e385390246)) (q (w 0x162201ec62d08e2 0x23e23683e90a6e 0x246404385451025 0x1ebc29488c709de) (w 0x1cdc17380ff1012 0x21e00484ed0b5e 0x21fc42983131729 0x126427b86bd0d76))) (q (q (w 0x1b8423283e90036 0xaec4808bb9115a 0x1f6440c824102ca 0x8200dc2fd049a) (w 0x6c054811f04c2 0xa5a00dc7d91032 0xac2010c4b50412 0x1ec270801701fa)) (q (w 0x12427683e507c2 0x22403681df02fa 0x19409b81d30116 0xf9c1f7872702aa) (w 0x204c25985b10042 0xc5c238803309ee 0xbf42768109063a 0x1bc436f81cb0402)))) (q (q (q (w 0x1f6441381fd0c96 0x29dc31680091032 0x6c10081fd1232 0x1f6440c844f088e) (w 0x4c0438827025e 0x14bc0fd8009063a 0x1fc24481448027 0x6e00482e7109e)) (q (w 0x2ab2009c1fb0025 0x4c01b4021804e 0x9c038814a8093 0x29dc01e88ac80cb) (w 0xc0415d82b5011e 0xf62278447023e 0x4c024845100c9 0x12604d88088027))) (q (q (w 0x156249841500a9 0x1c9c29a82291391 0xacc0ec83b914d6 0xbc08f836102ee) (w 0x1cdc2918b97104e 0xdec257809b09f2 0x28c41280551012 0x114c3a284510026)) (q (w 0x29ac29a82a880ab 0xd840bb87130772 0x209c1a7802f12c2 0x1cdc2918b9702ae) (w 0xdec257809b09f2 0x209400980991012 0xbe409805508a2 0x202402ac2fb09cd))))))) (q (q (q (q (q (q (w 0x4bc01e88270e6e 0x114441287d91032 0xbe017801308a6 0x111c22981f90e7d) (w 0x203c2cd844f0f9e 0x2054002801b102e 0xf6017800508a2 0x17ec4e882271641)) (q (w 0x19cc38d8043060e 0xbf4495883d0cd2 0x66c2604043830e 0x196561858d01d2) (w 0x203412681870265 0x6c55685030e7a 0x148c032406d886a 0x7e2032c59b0a06))) (q (q (w 0x113c223880d100a 0x7dc0d786d080e3 0x1c4288882101f6 0x166c00d8aad0a06) (w 0x10d42278447000a 0x10c41440718046 0x10d4227844700ba 0x10e038881d0046)) (q (w 0x1c402180551015 0x2ed4288806c8087 0xf402180df0036 0x4e0098451005e) (w 0x2002017c1130fed 0x13c09f403d8162 0x15604a81f50087 0x8403285110fe9)))) (q (q (q (w 0x140178801086a 0x166c0dc81cf0036 0x8ec005402f8012 0x4c0178095054a) (w 0x11f404b8080805f 0x56448680b90b92 0x20fc339871b007a 0x20f433481c3118a)) (q (w 0xafc0c389990cc2 0x10d400287f70f8e 0x19621a81b6807b 0xb3422c844b007a) (w 0xbe02a8013005e 0x77c2a780cf0029 0x179c042818f0bae 0x2c29483f7118e))) (q (q (w 0x6c2cd8005012a 0x10a00ac009054a 0x10c4242849f112a 0x12a4230814c8037) (w 0x140c0d4403d893e 0xb340578435155a 0x1cec22e82cd0042 0x172401e4021886a)) (q (w 0x2c166871107ee 0xc7404a804f002a 0x205a01ec021086a 0x1401e87490462) (w 0x8407980210036 0x1ca00dc013005e 0x8625484a307ee 0x4c3fe84330276))))) (q (q (q (q (w 0xeec005402f8036 0x12201ec6550e82 0x63c32b815702be 0x10e393831d0452) (w 0x159c024c22303c5 0x1242b5404f8a9e 0x126294804f0292 0x21402480af0085)) (q (w 0x127429488c70602 0x120c03981250286 0xaf418e803d0042 0xbc2f984330e8a) (w 0x10e009801b0ffa 0xe42fd83d30e05 0x19cc31788530242 0x1adc05280ab0216))) (q (q (w 0x11840938301034a 0x10c41282bd1032 0xe600d802f0e8a 0x4c425083fb0e4d) (w 0x206401c801f024a 0x209400987fd0866 0x6c01787450086 0x2c2268074803f)) (q (w 0x209c26d88bd07ee 0x6c3fe8433003e 0x2a143d940138026 0x12dc59c81d08037) (w 0x1d4c10e8342803f 0x2092017c0090532 0x34a01cc11513fe 0x60c297404380c6)))) (q (q (q (w 0x229c171852e8093 0x10fc217404f8f7a 0xfa43d7838b0816 0x51c0618a77078a) (w 0x19a4384803f0506 0x1b4436786cb022e 0xd5404c84bd0146 0x57c40c802309ea)) (q (w 0x1ef422987450272 0x204c2d8824d0026 0x146c413830d096e 0xb8c3a98b29005e) (w 0x13c40484530e8a 0x4c3de88250092 0xbe3fe84510ffa 0x1ef40178433001d))) (q (q (w 0xbe032800f8026 0x2ab4281801f0f69 0xac21a802f0036 0x6e009800f00be) (w 0x1ed402b81c903a1 0xac02f80db002a 0x3c00d805501e6 0x24188400f8026)) (q (w 0x5600481de8027 0xfc200dc009075d 0x24564401f8012 0xbe0048b108057) (w 0x24a01fc0090851 0x2405340498012 0x15600480ce809f 0xc202bc00901a9)))))) (q (q (q (q (q (w 0x2407840318012 0x196004813480c7 0x68a036c0090339 0x2402240718012) (w 0x1d600481d6808b 0x15a004c00903e1 0x17a202bc1dd081a 0x324062407b8a46)) (q (w 0x20241bd807a80ff 0x216219837880f7 0x2ca043c0d91029 0xb84412404d809a) (w 0x1c2049c00f0123 0x1a8441340958426 0x1fbc22b8745012a 0x25e04987bd001e))) (q (q (w 0x10740bf82f300a1 0x20f441c89db109a 0x150440485150ca6 0x9341da88130062) (w 0x11ac0ea800f0fde 0xa3a028c00f0fde 0x18643f7409d801e 0x14404b40a3801e)) (q (w 0x3c3f780cd0f7a 0xcdc1798b3480a3 0x33405188130056 0x1d1409c809508d6) (w 0x1fbc04e8093058e 0x14415987bd001e 0x14603082ec8057 0x24e1f78229052d)))) (q (q (q (w 0x3c3f782170121 0xae015812f0056 0x1c403281010025 0x1ff2032c1d50027) (w 0x1943de802b0072 0x3c3f787bd085a 0x2015c02b0ffa 0x3c3f7881906fa)) (q (w 0x1164349402b8056 0x414358844b01ae 0x57c04c80a9078e 0xed440980311012) (w 0x57400088190fb2 0x1fbc200824d0732 0x33404e802b001e 0x453d800f0fde))) (q (q (w 0xae00787ef1032 0xc641281150f79 0xe6561858d01d1 0x205a032c2ab0039) (w 0x1c60158005010e 0x21e007835f0039 0x3c04380f3018d 0x3c03280918056)) (q (w 0x200a02fc02b00be 0xac002807100ba 0x10dc00e80030556 0x31c015809100be) (w 0x2441d6800f010e 0x74000805f057e 0xfdc0084003801e 0x4622a876c801f))))) (q (q (q (q (w 0x2812015c0e1018d 0x6fc1f9848700ea 0x278409f84a880bb 0x5a02fc13b0e82) (w 0xc20b406580b6 0x5c40a0803880e3 0xb543ea40398006 0x263c14340878006)) (q (w 0x60451c40918196 0xd1204ac2870506 0xcc175409788e2 0x112400882b70c5a) (w 0x11c4180809708aa 0x15dc4e540118b92 0xdac0c383b50aea 0x2232019c4f3019a))) (q (q (w 0x2d400b40978006 0xb540168163008a 0x6ec1db83c10036 0x5040b8852301d2) (w 0xc04b80670006 0x1160018066805b 0x15141368a710029 0xe040da809b041a)) (q (w 0x9ea04cc0030a46 0xe0405d82e91156 0x26e29780030a46 0xfd402b80e70111) (w 0x2c11a807d0b0a 0x4dc0ec802f0bde 0x12cc03d80930e4e 0x9bc0b985230702)))) (q (q (q (w 0x26c0ba80d304da 0x14bc00188270132 0x19a016c02d008a 0xb6001802d0012) (w 0x148c17488ab00a5 0xb4022852f0006 0x94542402d8fde 0x704453402f8006)) (q (w 0xbe017800308a6 0x11600180250f61 0xb61af802d005d 0xb400080710039) (w 0x400e402d88a2 0x15e0018278805f 0xdda033c00304b1 0xc458407b8006))) (q (q (w 0x226001838080fb 0x5d2049c00304ad 0xc13840998006 0x27600181fe8137) (w 0xe72051c00305d1 0xc1d040a58006 0x6e001801a814f 0xf22054c0030399)) (q (w 0xc00f40ab8006 0x28600180a0803f 0x2d6a056c0030681 0xc01240af8006) (w 0x2c60018438804b 0x11a2059c00301ed 0xc02440b58006 0x2e600183fe8093))))))))) (q (q (q (q (q (q (w 0x11a01ac0030069 0xc10640478006 0x1de0018076818b 0x2ea064c0030529) (w 0xc16940bb8006 0x14e00180528197 0x82a014c0030051 0xc11c40cf8006)) (q (w 0x35e001816a81ab 0x18a06cc0030251 0xc02040638006 0x37e001819e8083) (w 0x23205ec0030179 0xc0b6408d8006 0x26001800881c3 0x38a074c0030389))) (q (q (w 0xe402340038006 0x2b605680468073 0x1d0a071c43316d9 0xacc16589fb06ca) (w 0xa0419180c30aea 0x20f44718679050e 0x1640d5863b0c82 0x49c07187270452)) (q (w 0x1ff4219874509e6 0x1c4056818705fa 0xe4023802d0056 0x9401580710f7a) (w 0x244134039805a 0x11c016802b00e2 0x169c03b40098072 0x2fc407989fe8057)))) (q (q (q (w 0xe6004802d00c6 0x31c3fe85030171 0x1ac032402d805a 0x612031c0bb01d6) (w 0x15404540658256 0x34c04c80690196 0x2ec044805100c6 0x20fc0f3808080a3)) (q (w 0x1c6c38982530cfa 0x47441989050566 0x12c041842708c2 0x3ac00a80550442) (w 0x3440cc800301fa 0x14400680670142 0xc5c032872707f6 0x17242f984330966))) (q (q (w 0x9403887bd05fa 0x14e44ff80bb0276 0x13342e4810f0a6a 0x13cc01287bd030e) (w 0xb0c541400380e2 0xbcc114813100b2 0x76c08887270e8a 0xc4138a1b090a)) (q (w 0x1c421987bd09e6 0xe0128187099a 0xb400180330039 0x134a001c0090072) (w 0x151400a40098192 0x36c40980c5006a 0x4291801d010e 0x34c37f4001808e))))) (q (q (q (q (w 0x7aa006c5b1002e 0x13e4219809913ca 0x6ca019c1e90276 0x3403380a1081a) (w 0x1d1409d80bb0066 0x13e42d8805d08ba 0x36c2198813095e 0x752006c5df0112)) (q (w 0x2440984f900ba 0xc000800d003a 0x1fc0bc4001805a 0x2606e83b08007) (w 0x5a006c0f90429 0x10c076402d80ce 0x10cc05d813b011a 0x55c4fa4033812e))) (q (q (w 0x2ec05180b301aa 0x2a201ac07d0d96 0x23fc19380e503ca 0x19d43308713154e) (w 0x11c02980350496 0xd5417e808f0022 0x5201ac109025e 0x33c06c809302de)) (q (w 0x65c05180b300a6 0x2ec01a88130b62 0x25c40488190046 0x7ba00ac52f0002) (w 0x2a04054822703da 0x23c29c855d0022 0x11c417e80bf030e 0x28d436584bc8023)))) (q (q (q (w 0x1bf438981a107d2 0x2a42e780e51502 0x23fc19382ff044e 0x224201ac47105fa) (w 0x19d442986cb02d2 0x1f405180350ce6 0x4440981970bbe 0x202440c80230212)) (q (w 0xd54297800108e2 0x5400084471012 0x59c00b4011825e 0x28c05a80bd019e) (w 0x65c05d84f5012e 0x440484ef1026 0x44277881303c2 0x1ef43fe80011012))) (q (q (w 0x2740c840118fde 0x1c40128010802b 0x5ea008c859003a 0x1c44044035814e) (w 0xe642c80010fce 0xa40058085002d 0x25c03e88c7017a 0x17a00bc4330e82)) (q (w 0xc32440298866 0x26c06980ee8087 0x104055819501ae 0x1274294874b0ace) (w 0x58c010803d00e6 0x2404b80170036 0x10cc01e40098866 0x20f40068042802f)))))) (q (q (q (q (q (w 0x56c0b086730cea 0xacc10081ad0646 0x5c03988c70092 0x1c9c3a2812b0452) (w 0x1c407180291032 0x2427a82fd0022 0xe40088047014a 0xcc4ff40098046)) (q (w 0x22ba00bc011001b 0x4404b801700f6 0x1cc0f940178012 0x2ec03883fb03b2) (w 0x41c31780788037 0x53c33985190302 0x8a401d805900ca 0x45c07a801b0e4e))) (q (q (w 0x4ec05d807105fa 0x43415982b70022 0x11743a280390b92 0x6401f402180e2) (w 0x25400183f30186 0x1a4c41e8b8b0942 0x19cc230847d0c96 0xc9c533844b08b2)) (q (w 0x1724219810d0042 0x2ec40c82fd0072 0x1c422e87450276 0x4b41c740038022) (w 0x1c037871306c6 0xacc23080731066 0xd541fd801b03e6 0x1c9c000801100e2)))) (q (q (q (w 0x1d1401c80030256 0x8c27a807108ba 0x7400b80390012 0x9403887bc8007) (w 0xe42c8003008a 0x1e000803500ad 0x58443f80af13a5 0x2dc0d886d508ba)) (q (w 0x440440098c72 0x2c05883b28023 0x38417380df0bfe 0x2e2d7807d01d2) (w 0x209c26684b1063a 0x11c01780030002 0x1ff200cc451002f 0x5c3f78019001a))) (q (q (w 0x14741608210801b 0x340a88010802f 0x3c4d58bb6801b 0x40a48541089a) (w 0x64c0cb87fc8023 0x34409854101d2 0x6600188270fde 0x2ec3a2401b86be)) (q (w 0x4ac37d8631019e 0x2e343938461009e 0x55406682fb140a 0x3c00888f700ea) (w 0x20240a48541089a 0x1ff441388130b5a 0x1054170800d0036 0xc00080970032))))) (q (q (q (q (w 0x200405c82a0801b 0xc00680f3004e 0x3406e807b0236 0x3401287c0801b) (w 0x7c00a40118006 0x343fe87bd006e 0x27fc01840158022 0x1ef418280150026)) (q (w 0x1f02008c011001a 0x4403d80dd0236 0x360128003001a 0x18402d802d000d) (w 0x242003c00d01ce 0xc4134011907a 0x12c400580368027 0x65a005c0010026))) (q (q (w 0x4c005854101d2 0x1ff41af87fd0fde 0x5609e804c8017 0x6600981db0015) (w 0x6e41280a500d9 0x2c00d801913fd 0x12ac32340198026 0x20f400886cb02f2)) (q (w 0x4600686730cea 0xacc2b3809f0239 0x4419483270446 0xbc4048819002e) (w 0x16b405d813b05c2 0x204c226800f0a82 0x100417d80cd087a 0x4600680010fde)))) (q (q (q (w 0x116404a87e31069 0x146c1c786610d52 0x88c11383210ace 0x33417d84f506aa) (w 0x86c5af4017801a 0x176c18a800700aa 0x2c5028607037a 0x1ac2003c0130a82)) (q (w 0x21ac41a81d904ea 0x5400b800708c2 0x3c008812b0e4e 0x10f4409844d0a82) (w 0x20643de82fb019a 0x100401787d91012 0x2c00980190fde 0x27fc000800d0176))) (q (q (w 0x1c4003c019005e 0x2c060802e8017 0x46005801c801f 0x3c003802b1019) (w 0x22000c0030002 0x3427881870046 0x2c01780110002 0x3c01588168003)) (q (w 0xc00380050002 0x4a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h15 h27 h28 h36 h42 h44 h46 h58 h59 h60 h64 h76 h91 h100 h106 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R u57 (R u42 Z2067 42) 57),(R Z3258 u128 128)⟩,⟨Z353,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2411,Z3651⟩,⟨(R (R Z665 u69 69) u79 79),(R u15 Z1563 15),Z2682,Z3861⟩,⟨(R u27 Z941 27),(R u36 Z1821 36),(R u121 Z2933 121),Z4021⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4160,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1180,Z2203,Z3337⟩,⟨Z455,(R u21 Z1456 21),(R Z2483 u110 110),Z3712⟩,⟨(R u15 Z748 15),Z1620,(R Z2777 u56 56),Z3908⟩,⟨Z990,(R u101 Z1891 101),(R u121 Z2977 121),Z4043⟩⟩,⟨⟨Z113,Z1225,(R u101 Z2320 101),Z3512⟩,⟨(R Z510 u106 106),Z1515,Z2588,Z3761⟩,⟨(R u76 Z820 76),(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z3955⟩,⟨Z1039,(R u101 Z1941 101),Z3102,Z4078⟩⟩,⟨⟨(R u76 Z178 76),Z1305,Z2382,Z3574⟩,⟨(R u76 Z608 76),Z1541,Z2641,Z3800⟩,⟨Z899,(R (R Z1760 u100 100) u106 106),(R (R u120 Z2906 120) u128 128),Z4000⟩,⟨Z1076,(R u101 Z1997 101),(R u46 Z3166 46),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4145 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),(R u57 Z2080 57),(R Z3262 u128 128)⟩,⟨Z404,(R (R u27 Z1367 27) u59 59),Z2420,Z3656⟩,⟨Z671,(R u27 (R u15 Z1570 15) 27),(R u120 Z2691 120),Z3874⟩,⟨Z946,(R u36 Z1837 36),(R u121 Z2937 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4167,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1199,Z2219,Z3410⟩,⟨(R u42 Z469 42),(R u85 Z1481 85),(R (R Z2487 u110 110) u128 128),Z3718⟩,⟨(R u15 Z781 15),(R (R Z1631 u28 28) u64 64),(R u120 Z2793 120),Z3916⟩,⟨(R Z1013 u28 28),(R u101 Z1896 101),(R u121 Z3027 121),Z4048⟩⟩,⟨⟨(R u65 Z126 65),Z1229,(R u46 Z2332 46),Z3521⟩,⟨(R u27 (R u15 Z529 15) 27),Z1524,Z2592,Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),(R u120 Z2841 120),Z3960⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),(R u57 Z3106 57),Z4086⟩⟩,⟨⟨Z284,(R Z1313 u58 58),Z2388,Z3579⟩,⟨(R u76 Z612 76),Z1545,Z2645,Z3817⟩,⟨Z906,(R u36 Z1771 36),(R (R u120 Z2910 120) u128 128),Z4004⟩,⟨(R u21 Z1081 21),(R u36 Z2016 36),(R Z3206 u128 128),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1157 85),(R u46 (R u42 Z2135 42) 46),Z3321⟩,⟨(R u1 Z417 1),(R u76 Z1434 76),(R Z2434 u79 79),Z3663⟩,⟨Z703,Z1583,(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨Z959,(R (R u36 Z1842 36) u44 44),(R u121 Z2941 121),Z4032⟩⟩,⟨⟨Z87,Z1216,Z2255,Z3463⟩,⟨(R u42 Z479 42),Z1496,Z2537,Z3724⟩,⟨Z791,Z1640,Z2797,Z3943⟩,⟨Z1018,(R u46 (R u37 Z1907 37) 46),(R u121 Z3039 121),Z4069⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),(R u46 (R u42 Z2341 42) 46),Z3545⟩,⟨(R u76 Z542 76),Z1530,Z2613,Z3783⟩,⟨(R u85 (R u65 Z868 65) 85),(R u42 (R u36 Z1723 36) 42),(R u120 Z2886 120),Z3984⟩,⟨(R u85 Z1061 85),(R u37 Z1972 37),Z3129,Z4090⟩⟩,⟨⟨Z291,Z1331,(R u15 Z2392 15),Z3613⟩,⟨(R u76 Z616 76),Z1551,Z2651,Z3824⟩,⟨Z924,Z1782,(R u57 Z2925 57),(R Z4012 u60 60)⟩,⟨(R u85 Z1104 85),(R Z2035 u56 56),(R (R Z3210 u110 110) u128 128),Z4131⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4156 u60 60),Z35,Z35⟩,(R u85 Z1168 85),(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨(R u65 Z443 65),Z1438,(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨(R Z721 u110 110),(R (R Z1604 u79 79) u91 91),(R u101 (R u85 Z2746 85) 101),Z3885⟩,⟨(R Z983 u91 91),(R u37 Z1879 37),(R u121 Z2945 121),Z4037⟩⟩,⟨⟨(R u1 Z99 1),(R u120 Z1221 120),(R (R Z2270 u100 100) u106 106),Z3500⟩,⟨(R u76 Z496 76),Z1507,(R Z2565 u58 58),Z3756⟩,⟨(R u76 Z815 76),(R Z1657 u128 128),Z2824,Z3951⟩,⟨Z1034,(R u101 Z1932 101),Z3093,Z4073⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1271 121),(R u46 (R u42 Z2346 42) 46),Z3568⟩,⟨(R u76 Z597 76),Z1537,(R Z2619 u59 59),Z3789⟩,⟨Z894,(R u36 Z1728 36),(R u120 Z2892 120),Z3992⟩,⟨(R u85 Z1068 85),(R u101 Z1987 101),(R u121 Z3143 121),(R Z4097 u60 60)⟩⟩,⟨⟨(R u15 Z309 15),Z1338,(R u15 Z2400 15),Z3617⟩,⟨(R u15 Z621 15),(R u27 Z1558 27),(R u120 Z2674 120),Z3835⟩,⟨Z931,Z1809,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4016⟩,⟨(R u85 Z1109 85),Z2052,(R (R Z3234 u59 59) u64 64),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4141,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1130 21),(R u57 (R u42 Z2070 42) 57),(R Z3259 u128 128)⟩,⟨Z380,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2413,Z3652⟩,⟨(R (R Z666 u69 69) u79 79),(R u27 (R u15 Z1565 15) 27),(R u120 Z2684 120),Z3866⟩,⟨Z943,(R u36 Z1822 36),(R u121 Z2934 121),Z4024⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4161,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,Z2214,Z3339⟩,⟨Z459,(R u21 Z1462 21),(R (R Z2484 u110 110) u128 128),Z3713⟩,⟨(R u15 Z749 15),(R Z1627 u28 28),(R u120 Z2790 120),Z3911⟩,⟨Z992,(R u101 Z1892 101),(R u121 Z2979 121),Z4044⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1226 120),(R u101 Z2322 101),Z3515⟩,⟨Z512,Z1516,Z2589,Z3762⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1677 1) 37),(R u120 Z2838 120),Z3956⟩,⟨Z1040,(R Z1957 u110 110),(R Z3103 u128 128),Z4083⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1310 u28 28) u58 58),Z2383,Z3575⟩,⟨(R u76 Z609 76),Z1542,Z2642,Z3810⟩,⟨Z901,(R (R Z1762 u100 100) u106 106),(R (R u120 Z2907 120) u128 128),Z4001⟩,⟨(R u21 Z1077 21),(R u101 Z1999 101),Z3167,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1142 21),(R u121 Z2102 121),Z3317⟩,⟨Z405,Z1431,Z2425,Z3658⟩,⟨(R u46 Z678 46),(R u27 Z1571 27),(R u37 (R u21 Z2710 21) 37),Z3875⟩,⟨(R u27 Z953 27),(R (R u36 Z1839 36) u44 44),(R u121 Z2938 121),Z4028⟩⟩,⟨⟨(R u65 Z69 65),(R Z1205 u56 56),Z2220,Z3412⟩,⟨Z476,(R u85 Z1487 85),Z2488,Z3719⟩,⟨(R u15 Z785 15),(R (R Z1632 u28 28) u64 64),(R u120 Z2794 120),Z3917⟩,⟨(R Z1014 u28 28),(R u101 Z1898 101),(R u121 Z3028 121),Z4049⟩⟩,⟨⟨(R u65 Z127 65),Z1235,(R u46 (R u42 Z2335 42) 46),Z3522⟩,⟨(R u15 Z530 15),Z1525,Z2593,Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2849,Z3981⟩,⟨(R u21 Z1050 21),(R u37 Z1961 37),(R u57 Z3112 57),Z4087⟩⟩,⟨⟨Z285,(R (R Z1314 u28 28) u58 58),(R u15 Z2389 15),Z3591⟩,⟨(R u76 Z613 76),Z1546,Z2646,Z3820⟩,⟨Z920,(R u36 Z1773 36),(R (R u120 Z2911 120) u128 128),Z4007⟩,⟨(R u21 Z1083 21),Z2020,(R (R Z3207 u110 110) u128 128),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4151 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1159 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3322⟩,⟨Z429,Z1435,Z2435,Z3665⟩,⟨Z709,Z1588,(R u101 (R u85 Z2736 85) 101),Z3882⟩,⟨Z968,(R (R u36 Z1843 36) u44 44),(R u121 Z2942 121),Z4033⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1217 120),(R u76 Z2256 76),Z3467⟩,⟨(R Z480 u12 12),Z1500,Z2541,Z3742⟩,⟨Z793,(R Z1654 u128 128),Z2804,Z3944⟩,⟨Z1020,(R u37 Z1908 37),Z3086,Z4070⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1248 27) 57),(R u46 (R u42 Z2342 42) 46),Z3563⟩,⟨(R u76 Z547 76),Z1532,(R Z2615 u59 59),Z3784⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1724 36),(R u120 Z2888 120),Z3987⟩,⟨(R u85 Z1062 85),(R u37 Z1974 37),(R u121 Z3132 121),Z4092⟩⟩,⟨⟨(R Z294 u69 69),Z1335,Z2394,Z3614⟩,⟨(R u76 Z617 76),Z1553,(R u36 Z2657 36),Z3825⟩,⟨Z927,Z1785,(R u57 Z2926 57),Z4013⟩,⟨(R u85 Z1106 85),(R u120 Z2045 120),Z3211,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4157 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1169 85),(R (R Z2194 u44 44) u59 59),Z3331⟩,⟨(R u65 Z446 65),(R u76 Z1439 76),Z2468,Z3696⟩,⟨(R Z722 u110 110),(R (R Z1605 u79 79) u91 91),Z2753,Z3886⟩,⟨(R Z986 u91 91),(R u37 (R Z1888 u5 5) 37),(R u121 Z2973 121),Z4040⟩⟩,⟨⟨(R u1 Z102 1),Z1222,(R u46 (R u37 Z2278 37) 46),Z3508⟩,⟨(R u76 Z497 76),Z1511,(R Z2566 u58 58),Z3758⟩,⟨(R u76 Z816 76),(R Z1658 u128 128),Z2826,Z3952⟩,⟨Z1036,(R u101 Z1934 101),(R Z3099 u128 128),Z4074⟩⟩,⟨⟨(R u76 Z172 76),(R Z1282 u91 91),(R u46 (R u42 Z2347 42) 46),Z3569⟩,⟨(R u76 Z603 76),Z1538,(R Z2620 u59 59),Z3791⟩,⟨Z896,(R u42 Z1729 42),(R u120 Z2897 120),Z3997⟩,⟨(R u85 Z1069 85),(R u101 Z1988 101),(R u121 Z3144 121),(R Z4098 u60 60)⟩⟩,⟨⟨Z333,Z1339,(R u15 Z2401 15),Z3618⟩,⟨(R Z643 u5 5),(R u27 (R u15 Z1559 15) 27),Z2675,Z3837⟩,⟨Z932,Z1811,(R u121 Z2930 121),Z4017⟩,⟨(R u85 Z1110 85),(R u120 Z2057 120),(R (R Z3236 u59 59) u64 64),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),(R u57 (R u42 Z2074 42) 57),(R Z3260 u128 128)⟩,⟨Z400,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2414,Z3653⟩,⟨(R (R Z668 u69 69) u79 79),(R u27 Z1566 27),(R u120 Z2686 120),Z3868⟩,⟨(R u27 Z944 27),(R u36 Z1825 36),(R u121 Z2935 121),Z4025⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4165 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1187,Z2217,Z3341⟩,⟨Z465,Z1470,(R (R Z2485 u110 110) u128 128),Z3715⟩,⟨Z777,(R (R Z1628 u28 28) u64 64),(R u120 Z2791 120),Z3913⟩,⟨Z995,(R u101 Z1894 101),(R u121 Z2981 121),Z4045⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1227 120),(R Z2325 u110 110),Z3517⟩,⟨(R u27 (R u15 Z524 15) 27),Z1518,Z2590,Z3763⟩,⟨(R u76 Z822 76),(R u37 (R u1 Z1678 1) 37),(R u120 Z2839 120),(R Z3958 u60 60)⟩,⟨Z1041,Z1958,(R Z3104 u128 128),Z4084⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1311 u28 28) u58 58),Z2385,Z3577⟩,⟨(R u76 Z610 76),Z1543,Z2643,Z3813⟩,⟨Z903,Z1765,(R u120 Z2908 120),Z4002⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),(R (R Z3180 u58 58) u64 64),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),(R u121 Z2106 121),Z3318⟩,⟨Z406,(R u76 Z1432 76),(R Z2430 u79 79),Z3660⟩,⟨Z698,(R u27 (R u15 Z1572 15) 27),(R u37 (R u21 Z2716 21) 37),Z3879⟩,⟨(R u27 Z954 27),(R (R u36 Z1840 36) u44 44),(R u121 Z2939 121),Z4029⟩⟩,⟨⟨(R u65 Z70 65),Z1213,Z2221,Z3449⟩,⟨(R u42 Z477 42),(R u85 Z1490 85),(R u57 Z2490 57),Z3721⟩,⟨(R u15 Z786 15),Z1634,(R u120 Z2795 120),Z3941⟩,⟨(R Z1015 u28 28),(R u101 Z1901 101),(R u121 Z3036 121),Z4065⟩⟩,⟨⟨(R u65 Z128 65),(R u57 (R u27 Z1239 27) 57),(R u46 (R u42 Z2336 42) 46),Z3524⟩,⟨(R u27 (R u15 Z531 15) 27),Z1527,Z2594,Z3780⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2850,Z3982⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R u57 Z3117 57),Z4088⟩⟩,⟨⟨Z287,Z1325,Z2390,Z3598⟩,⟨(R u76 Z614 76),Z1547,Z2647,Z3821⟩,⟨Z922,(R u36 Z1774 36),(R u57 Z2923 57),Z4008⟩,⟨(R u21 Z1085 21),(R u36 Z2022 36),(R (R Z3208 u110 110) u128 128),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4152,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1166 85),Z2170,Z3325⟩,⟨(R u65 Z434 65),(R u76 Z1436 76),(R u46 Z2437 46),Z3666⟩,⟨(R Z719 u110 110),(R (R Z1600 u79 79) u91 91),(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨Z969,(R (R u36 Z1844 36) u44 44),(R u121 Z2943 121),Z4035⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1218 120),(R u76 Z2259 76),Z3488⟩,⟨(R u76 Z488 76),Z1501,(R Z2562 u58 58),Z3746⟩,⟨Z797,(R Z1655 u128 128),Z2806,Z3946⟩,⟨Z1027,(R u46 (R u37 Z1910 37) 46),Z3087,Z4071⟩⟩,⟨⟨(R u36 Z151 36),(R u57 (R u27 Z1251 27) 57),(R u46 Z2343 46),Z3564⟩,⟨(R (R Z564 u79 79) u91 91),Z1533,(R Z2616 u59 59),Z3786⟩,⟨(R u85 (R u65 Z875 65) 85),(R u42 (R u36 Z1726 36) 42),(R u120 Z2889 120),Z3988⟩,⟨(R u85 Z1064 85),(R u101 Z1985 101),(R u121 Z3137 121),Z4093⟩⟩,⟨⟨(R Z296 u69 69),Z1336,(R u15 Z2395 15),Z3615⟩,⟨Z618,(R u27 Z1554 27),(R u36 Z2663 36),Z3830⟩,⟨Z929,Z1791,(R u57 Z2927 57),Z4014⟩,⟨(R u85 Z1107 85),(R u120 Z2047 120),(R (R Z3232 u59 59) u64 64),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4158,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨(R u65 Z449 65),(R u76 Z1440 76),Z2470,Z3707⟩,⟨(R Z723 u110 110),Z1606,Z2771,Z3901⟩,⟨(R Z988 u91 91),(R u101 Z1889 101),(R u121 Z2974 121),Z4041⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1223 120),(R u101 Z2313 101),Z3509⟩,⟨(R u76 Z499 76),Z1512,(R Z2567 u58 58),Z3759⟩,⟨Z818,Z1659,(R Z2829 u56 56),Z3953⟩,⟨Z1037,(R u101 Z1935 101),(R Z3100 u128 128),(R Z4076 u60 60)⟩⟩,⟨⟨Z173,Z1288,(R u46 (R u42 Z2348 42) 46),Z3570⟩,⟨(R u76 Z604 76),Z1539,Z2630,Z3792⟩,⟨Z897,(R u42 Z1732 42),(R u120 Z2898 120),Z3998⟩,⟨(R u85 Z1073 85),(R u101 Z1995 101),Z3155,Z4099⟩⟩,⟨⟨Z336,Z1340,(R u15 Z2402 15),Z3619⟩,⟨Z650,(R u27 Z1560 27),(R u120 Z2678 120),Z3840⟩,⟨Z934,(R Z1813 u100 100),(R u121 Z2931 121),Z4019⟩,⟨(R u85 Z1111 85),(R Z2059 u100 100),(R Z3237 u59 59),(R Z4138 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4143,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1132 21),(R u57 Z2076 57),(R Z3261 u128 128)⟩,⟨Z402,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2416,Z3654⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1569 15),Z2688,Z3870⟩,⟨(R u27 Z945 27),(R u36 Z1830 36),(R u121 Z2936 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4166 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1193,Z2218,Z3345⟩,⟨(R u42 Z466 42),(R u85 Z1475 85),(R Z2486 u128 128),Z3716⟩,⟨(R u15 Z780 15),(R (R Z1629 u28 28) u64 64),(R u120 Z2792 120),(R Z3915 u60 60)⟩,⟨(R Z1011 u28 28),(R u101 Z1895 101),(R u121 Z3026 121),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1228 120),(R u46 (R u42 Z2330 42) 46),Z3519⟩,⟨(R u27 Z528 27),Z1519,Z2591,Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R u120 Z2840 120),Z3959⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),Z3105,Z4085⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1312 u28 28) u58 58),Z2387,Z3578⟩,⟨(R u76 Z611 76),Z1544,Z2644,Z3816⟩,⟨Z904,(R u36 Z1770 36),(R (R u120 Z2909 120) u128 128),Z4003⟩,⟨(R u21 Z1080 21),Z2011,(R (R Z3205 u110 110) u128 128),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),(R Z2112 u106 106),Z3319⟩,⟨(R u1 Z408 1),Z1433,(R Z2432 u79 79),Z3661⟩,⟨Z700,(R u15 Z1573 15),(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨(R u27 Z956 27),(R u36 Z1841 36),(R u121 Z2940 121),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1215 120),Z2222,Z3460⟩,⟨(R u42 Z478 42),(R u85 Z1493 85),(R u121 Z2516 121),Z3722⟩,⟨(R u15 Z787 15),Z1637,Z2796,Z3942⟩,⟨Z1016,(R u101 (R Z1904 u69 69) 101),(R u121 Z3037 121),Z4066⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),(R u46 (R u42 Z2340 42) 46),Z3525⟩,⟨(R u27 Z532 27),Z1529,Z2607,Z3782⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,Z2858,Z3983⟩,⟨(R u85 Z1060 85),(R u37 Z1970 37),(R u57 Z3118 57),Z4089⟩⟩,⟨⟨Z288,Z1328,(R u15 Z2391 15),Z3602⟩,⟨(R u76 Z615 76),Z1550,(R u36 Z2650 36),Z3823⟩,⟨Z923,(R u36 Z1775 36),(R u57 Z2924 57),(R Z4011 u60 60)⟩,⟨(R u85 Z1103 85),(R u36 Z2029 36),(R Z3209 u110 110),(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4153,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1167 85),(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨(R u65 Z437 65),(R u76 Z1437 76),(R u46 Z2439 46),Z3668⟩,⟨(R Z720 u110 110),(R (R Z1602 u79 79) u91 91),(R u101 (R u85 Z2745 85) 101),Z3884⟩,⟨Z972,(R u37 Z1873 37),(R u121 Z2944 121),Z4036⟩⟩,⟨⟨(R u1 Z92 1),Z1219,(R u76 Z2268 76),Z3495⟩,⟨Z491,Z1504,(R Z2563 u58 58),Z3749⟩,⟨(R u76 Z814 76),(R Z1656 u128 128),Z2823,Z3947⟩,⟨Z1031,(R u46 (R u37 Z1913 37) 46),Z3088,Z4072⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1268 121),(R u46 Z2345 46),Z3566⟩,⟨(R u76 Z592 76),Z1536,(R Z2618 u59 59),Z3787⟩,⟨Z883,(R u42 (R u36 Z1727 36) 42),(R u120 Z2891 120),Z3991⟩,⟨(R u85 Z1066 85),(R u101 Z1986 101),(R u121 Z3138 121),Z4094⟩⟩,⟨⟨Z300,Z1337,Z2399,Z3616⟩,⟨(R u15 Z619 15),Z1557,(R (R Z2669 u56 56) u60 60),Z3833⟩,⟨Z930,Z1808,(R u57 Z2928 57),Z4015⟩,⟨(R u85 Z1108 85),(R u120 Z2051 120),(R (R Z3233 u59 59) u64 64),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4159,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1171 85),(R Z2196 u59 59),Z3335⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),(R (R Z2482 u110 110) u128 128),Z3708⟩,⟨(R u15 Z747 15),Z1608,(R Z2776 u56 56),Z3904⟩,⟨Z989,(R u101 Z1890 101),(R u121 Z2976 121),Z4042⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1224 120),(R u101 Z2317 101),Z3510⟩,⟨Z502,Z1513,Z2580,Z3760⟩,⟨Z819,(R u37 (R u1 Z1666 1) 37),(R Z2830 u56 56),Z3954⟩,⟨Z1038,(R u101 Z1937 101),(R Z3101 u128 128),Z4077⟩⟩,⟨⟨(R u76 Z175 76),Z1296,(R u46 Z2353 46),Z3572⟩,⟨(R u76 Z606 76),Z1540,Z2639,Z3799⟩,⟨Z898,Z1757,(R u120 Z2904 120),Z3999⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),Z3158,Z4100⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u27 Z1358 27),Z2409,Z3620⟩,⟨Z654,Z1562,(R u120 Z2680 120),Z3854⟩,⟨Z936,(R Z1814 u100 100),(R u121 Z2932 121),Z4020⟩,⟨(R u85 Z1112 85),Z2064,Z3257,Z4139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
