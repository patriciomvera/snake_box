import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2755261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117661971955796) (lf 57349) (lf 57349)) (lf 468400752277372936) (lf 1925325) (lf 16980549861)) (node (lf 10268778629) (lf 35737416622097) (lf 51682885648454) (lf 3326211)) (node (lf 117108257235077) (lf 4501284810151336230938) (lf 1818784) (lf 3293515)) (node (lf 4362346521) (lf 106115691323553) (lf 909419) (lf 1597475))) (node (node (node (lf 2483101701) (lf 15301697636) (lf 2483101701) (lf 2483101701)) (lf 483375) (lf 13758931085) (lf 8389615675)) (node (lf 113811198713999) (lf 11879686289) (lf 4501428942933745877018) (lf 3244321)) (node (lf 10268893319) (lf 11658630518499585720364) (lf 486444291670442020) (lf 3178861)) (node (lf 811043) (lf 1613893) (lf 16980484301) (lf 125355600674856))) (node (node (node (lf 2617319431) (lf 138555109113976) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 16040714439) (lf 68726792364093)) (node (lf 1204243) (lf 1482805) (lf 16980353243) (lf 3260715)) (node (lf 88520954912905) (lf 139100905971885) (lf 495453140528185382) (lf 92368640737296)) (node (lf 125906229469349) (lf 56630687948871) (lf 16040714415) (lf 136351522422836))) (node (node (lf 13745036271623) (lf 3154436111) (lf 14430134419) (lf 69827176546398)) (node (lf 29138736029701) (lf 1098981675319459988) (lf 6376054863) (lf 3350935)) (node (lf 990895282853200020) (lf 17114341567) (lf 15638257893) (lf 105563317338136)) (node (lf 11342766215) (lf 15570878660) (lf 67076786634802) (lf 14362001475)))) (node (node (node (node (lf 286727) (lf 15772319828) (lf 286727) (lf 286727)) (lf 128104984289447) (lf 1925339) (lf 16443547829)) (node (lf 11342585993) (lf 35737416572945) (lf 118211661586583) (lf 3227913)) (node (lf 14295670933) (lf 16845873339) (lf 15504023779) (lf 3178845)) (node (lf 10805780625) (lf 869299194305052832) (lf 1958123) (lf 15435874339))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 1062970472097415308) (lf 114248139091603012690067514)) (node (lf 18143082815497) (lf 7084346957107568115856) (lf 14967070931) (lf 3260709)) (node (lf 14429642887) (lf 12953559227) (lf 9003074085041039229092) (lf 3211631)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 139104127590573) (lf 136350717116456))) (node (node (lf 4764917767) (lf 15906250925) (lf 1071978770998018190) (lf 563017030879117372)) (node (lf 5570224147) (lf 33538661720085) (lf 16980353229) (lf 3244337)) (node (lf 84122707067016) (lf 1564735) (lf 1071984270166999238) (lf 13087408144)) (node (lf 810742502202318980) (lf 14430101703) (lf 15973843176) (lf 13087801408))) (node (node (lf 22541666230281) (lf 4058562945784431820814) (lf 50583239802948) (lf 140204511707358)) (node (lf 10182836929063844724740) (lf 12752142486) (lf 17114587355) (lf 3293509)) (node (lf 6375612443) (lf 1144019871287689390) (lf 15638257833) (lf 117657945423896)) (node (lf 15503581351) (lf 15570878600) (lf 2007219) (lf 15435874371)))) (node (node (node (node (lf 1204357) (lf 125358687682646) (lf 1204357) (lf 1204357)) (lf 1044931881915957412) (lf 6241787981) (lf 16712106216)) (node (lf 9731940485) (lf 97318524493969) (lf 122060220711062) (lf 3244303)) (node (lf 47830433718291) (lf 1548349) (lf 59930162520101) (lf 3293533)) (node (lf 1319057) (lf 565315) (lf 68726792429645) (lf 16912449571))) (node (node (node (lf 13221568645) (lf 138553901154406) (lf 13221568645) (lf 13221568645)) (lf 1925307) (lf 7449747535) (lf 17114816731)) (node (lf 2951695242168969052172) (lf 3959840787) (lf 68725718605909) (lf 3211559)) (node (lf 13745439023113) (lf 16980091067) (lf 1892455) (lf 3342703)) (node (lf 55528894275589) (lf 15369674949) (lf 69826438291503) (lf 12080144436))) (node (node (lf 11208302727) (lf 12684992653) (lf 6107603027) (lf 1139548161054703836)) (node (lf 10403111059) (lf 32988905898004) (lf 14832804045) (lf 3309875)) (node (lf 1270064576834265106) (lf 69823350956079) (lf 1071983720075411622) (lf 126453501706256)) (node (lf 1368103) (lf 14430036103) (lf 15973810352) (lf 126456722931776))) (node (node (lf 92918464454791) (lf 12819226791) (lf 1098999269653364932) (lf 1148555359906676926)) (node (lf 117108257235091) (lf 1531963) (lf 140202699612375) (lf 3227975)) (node (lf 6375858209) (lf 35738221944865) (lf 15638241449) (lf 15771828248)) (node (lf 1384489) (lf 876621) (lf 1859795) (lf 1597547)))) (node (node (node (node (lf 1597587) (lf 136353804124246) (lf 1597587) (lf 1597587)) (lf 1044931881915941000) (lf 7315628109) (lf 16712106216)) (node (lf 13758734477) (lf 106114751766697) (lf 8255152219) (lf 3277077)) (node (lf 5838659603) (lf 35738221977645) (lf 59930162274341) (lf 3228003)) (node (lf 12953329809) (lf 1614019) (lf 13429788191944845393964) (lf 11274838056))) (node (node (node (lf 13221798021) (lf 16912449643) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 7449862223) (lf 2072701)) (node (lf 792713258540826760) (lf 12148170899) (lf 14832853205) (lf 3326247)) (node (lf 17593863946248) (lf 12953559213) (lf 61029808136231) (lf 3309947)) (node (lf 99517413531813) (lf 125907840311429) (lf 16040911055) (lf 125356405981236))) (node (node (lf 11208417415) (lf 4228259887) (lf 14430150867) (lf 9335178535360133824700)) (node (lf 1220629) (lf 1098981675319574692) (lf 69825364451415) (lf 3277117)) (node (lf 10805747853) (lf 11732696719620923932718) (lf 66527500754985) (lf 139647641436176)) (node (lf 10846892702916925472774) (lf 127008023044231) (lf 1007667) (lf 138551351017536))) (node (node (lf 11342520455) (lf 16040452239) (lf 9003002017000365523092) (lf 3227907)) (node (lf 10268876933) (lf 8254890043) (lf 1818844) (lf 3162443)) (node (lf 279240770828025870) (lf 292768064666468384) (lf 16712016041) (lf 11274616867)) (node (lf 26940786647049) (lf 12175328519692063703106) (lf 16980582645) (lf 16912449603))))) (node (node (node (node (node (lf 155653) (lf 125358553464916) (lf 155653) (lf 155653)) (lf 468400752277356552) (lf 1695939) (lf 16980549845)) (node (lf 11342520453) (lf 35737416605737) (lf 51682885648406) (lf 3350935)) (node (lf 117110136316053) (lf 12819341499) (lf 1802400) (lf 3342667)) (node (lf 4362346513) (lf 869299194305052832) (lf 876643) (lf 14227767331))) (node (node (node (lf 4630585349) (lf 15772450916) (lf 4630585349) (lf 4630585349)) (lf 876591) (lf 15906611405) (lf 8523833435)) (node (lf 113261375774854) (lf 12953460905) (lf 14967087323) (lf 3326241)) (node (lf 118207768879239) (lf 11658900736126696767532) (lf 486445941139210276) (lf 3195245)) (node (lf 1351717) (lf 55531042086981) (lf 16980484269) (lf 126455112319016))) (node (node (node (lf 4764803079) (lf 139654620758136) (lf 4764803079) (lf 4764803079)) (lf 3984766962290204639244) (lf 16040845519) (lf 68727664902236)) (node (lf 1543675923) (lf 33538661834789) (lf 14832804045) (lf 3309867)) (node (lf 720660063086346376) (lf 16980091061) (lf 495452590436827174) (lf 98965710602256)) (node (lf 125905424130181) (lf 56630687883271) (lf 140203773452495) (lf 138550545711156))) (node (node (lf 22541666164743) (lf 7449468967) (lf 14698569875) (lf 69827176546366)) (node (lf 46730922074117) (lf 12819259543) (lf 8523604055) (lf 3178821)) (node (lf 990895282853200012) (lf 140200686117039) (lf 128108608659625) (lf 10201096216)) (node (lf 15503532199) (lf 13289160840) (lf 2056437) (lf 14362894422)))) (node (node (node (node (lf 548883) (lf 136353669906516) (lf 548883) (lf 548883)) (lf 97318121808009) (lf 1053962173398220994) (lf 16443416757)) (node (lf 11342651529) (lf 11215841098488869093392) (lf 122060220809414) (lf 3326217)) (node (lf 117110136283269) (lf 12819325083) (lf 1053968771944571074) (lf 3195229)) (node (lf 12953329817) (lf 106115624206496) (lf 1925347) (lf 876579))) (node (node (node (lf 9463472261) (lf 15435915366) (lf 9463472261) (lf 9463472261)) (lf 1532077) (lf 1695823) (lf 17114833147)) (node (lf 26940249612297) (lf 1466419) (lf 14967070875) (lf 3309861)) (node (lf 963853893275631750) (lf 139101174472891) (lf 8707908163813707907236) (lf 3244399)) (node (lf 55528894308389) (lf 14295867589) (lf 9298226494919463764140) (lf 138549740404776))) (node (node (lf 4765048839) (lf 12684992677) (lf 184723389923404) (lf 68726725247036)) (node (lf 3025491222364862709779) (lf 32988906012708) (lf 1810637) (lf 3162419)) (node (lf 87971199107208) (lf 4362592315) (lf 1071984270166999206) (lf 116557896908816)) (node (lf 1026915284316102788) (lf 15503843527) (lf 130857723297968) (lf 116561118134336))) (node (node (lf 9739988966106397196292) (lf 11879702695) (lf 50583239802900) (lf 140204511707326)) (node (lf 10182981059645083369476) (lf 11946737814) (lf 14967038159) (lf 3342661)) (node (lf 2214780943) (lf 1581121) (lf 15638257833) (lf 125354526933016)) (node (lf 127005338427527) (lf 15570862216) (lf 2056419) (lf 15436636262)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 6241755205) (lf 2040052)) (node (lf 11611021453) (lf 11879702697) (lf 999917328870719638) (lf 3293455)) (node (lf 1677910023) (lf 35738222026805) (lf 55531981545509) (lf 3342685)) (node (lf 1581217) (lf 581699) (lf 68726792429613) (lf 17046683683))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 128655344124076) (lf 6375989319) (lf 17114816699)) (node (lf 2951695242168969035784) (lf 11289668610479358230546) (lf 68725718556749) (lf 3227943)) (node (lf 18143619751945) (lf 106115557138605) (lf 61029942616135) (lf 3252619)) (node (lf 88253503491431971867082756) (lf 14295801989) (lf 13503516619794991923246) (lf 13087703092))) (node (node (lf 13355786375) (lf 15906349229) (lf 5704933395) (lf 1139548161054703804)) (node (lf 12013723795) (lf 103915996881045) (lf 16980353237) (lf 3326259)) (node (lf 12550627475) (lf 8523358271) (lf 1908841) (lf 15771762704)) (node (lf 25841275035655) (lf 15503777927) (lf 15839592624) (lf 12885778496))) (node (node (lf 9731907719) (lf 11745419407) (lf 990909030104334484) (lf 3162371)) (node (lf 12147925139) (lf 4228358203) (lf 140202699579599) (lf 3260743)) (node (lf 1812127759) (lf 292768064666468384) (lf 136904835899561) (lf 136349643374616)) (node (lf 26940786663461) (lf 745551) (lf 1859763) (lf 1925315)))) (node (node (node (node (lf 106662426886276) (lf 138552827412566) (lf 106662426886276) (lf 106662426886276)) (lf 385069) (lf 6241755149) (lf 2056315)) (node (lf 918828891648401540) (lf 97318390276241) (lf 6241869851) (lf 3293461)) (node (lf 5838659591) (lf 68723839311925) (lf 486445941139456068) (lf 3309923)) (node (lf 303139) (lf 1630403) (lf 16980484325) (lf 13087604776))) (node (node (node (lf 7231862348606289805445) (lf 16913358972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 7449731087) (lf 68727732019293)) (node (lf 792721505079378060) (lf 1532083) (lf 16980353243) (lf 3162411)) (node (lf 17593863929864) (lf 139101174472877) (lf 495453140528414790) (lf 3342715)) (node (lf 95119098552453) (lf 125908377182341) (lf 16040911023) (lf 126455917625396))) (node (node (lf 13355901063) (lf 3288719375) (lf 14698586323) (lf 1139544861982818492)) (node (lf 29138736029715) (lf 1098981675319574676) (lf 6376087639) (lf 3326269)) (node (lf 14832378005) (lf 12953575611) (lf 66527500738601) (lf 10200834072)) (node (lf 10847144907794593103878) (lf 8486466157489704943750) (lf 811091) (lf 139650862661696))) (node (node (lf 84122371432581) (lf 1450033) (lf 1098999269653250196) (lf 3252619)) (node (lf 12147957909) (lf 4228341811) (lf 14899970208) (lf 3195211)) (node (lf 423372451980984334) (lf 35738289045536) (lf 1908905) (lf 12080021539)) (node (lf 216195324652584968) (lf 1695949) (lf 16712114405) (lf 16913031292))))) (node (node (node (node (node (lf 286725) (lf 126458065109076) (lf 286725) (lf 286725)) (lf 97318121824421) (lf 1925327) (lf 16980549813)) (node (lf 92919001391241) (lf 26941055115281) (lf 47834259308566) (lf 3178761)) (node (lf 12147925125) (lf 12685107379) (lf 6913040483) (lf 3178833)) (node (lf 35736342700049) (lf 106115624304816) (lf 1007723) (lf 14362001443))) (node (node (node (lf 2483200005) (lf 136354743648356) (lf 2483200005) (lf 2483200005)) (lf 876603) (lf 14832738445) (lf 8523833403)) (node (lf 9346855575561) (lf 11879653521) (lf 16846135515) (lf 3178789)) (node (lf 14429659287) (lf 11658900734477227950124) (lf 130307497435301) (lf 3309933)) (node (lf 29140078370853) (lf 55531042021381) (lf 15906480301) (lf 11275165736))) (node (node (node (lf 4764852231) (lf 139654889193596) (lf 4764852231) (lf 4764852231)) (lf 11879686309) (lf 14966972559) (lf 68727664902204)) (node (lf 3422724115) (lf 33538661834773) (lf 16980353237) (lf 3326251)) (node (lf 720660063086346376) (lf 16980091053) (lf 131407277777063) (lf 105562780467216)) (node (lf 125906229502117) (lf 12027664488512300269574) (lf 140203773452463) (lf 139650057355316))) (node (node (lf 13745036271621) (lf 7449600047) (lf 1744981) (lf 69827176415294)) (node (lf 46732801155093) (lf 12819161239) (lf 8523604047) (lf 3227973)) (node (lf 990895282853150860) (lf 17114325179) (lf 16712016103) (lf 13087473688)) (node (lf 127004935774343) (lf 127556637982856) (lf 2007267) (lf 15301640259)))) (node (node (node (node (lf 9518817198302440767492) (lf 138552693194836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289417) (lf 1679437) (lf 9298276040562678857908)) (node (lf 6198790635083801870468) (lf 11215908654132681342992) (lf 122060220809366) (lf 3244301)) (node (lf 1237015) (lf 16845889723) (lf 1876069) (lf 3244381)) (node (lf 1319065) (lf 106115489988768) (lf 2056427) (lf 1925155))) (node (node (node (lf 10000343173) (lf 15772467302) (lf 10000343173) (lf 10000343173)) (lf 1925293) (lf 5436465223) (lf 16980599003)) (node (lf 2951623176328392572936) (lf 3959857203) (lf 9224371956933029675162) (lf 3326245)) (node (lf 1253401) (lf 12685107381) (lf 9003056068993060733092) (lf 3285391)) (node (lf 55528088969221) (lf 15369609413) (lf 1957999) (lf 139649252048936))) (node (node (lf 9597689991) (lf 11611185293) (lf 1728595) (lf 139105067180221)) (node (lf 10134659219) (lf 32988906012692) (lf 2072797) (lf 3227955)) (node (lf 87971199090824) (lf 69823350956091) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 1026919682362613892) (lf 13893165191) (lf 130857723297968) (lf 117660629778496))) (node (node (lf 9740061023700435124228) (lf 12819243183) (lf 46734747664404) (lf 140204511576254)) (node (lf 10268876947) (lf 12752044182) (lf 17114587351) (lf 3162439)) (node (lf 4228128791) (lf 35738356260913) (lf 16712016101) (lf 126454038577176)) (node (lf 15503515783) (lf 647245) (lf 2056403) (lf 876611)))) (node (node (node (node (lf 1204359) (lf 14362173526) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 7315497029) (lf 16712106216)) (node (lf 13758505101) (lf 12953460911) (lf 1794139) (lf 3178773)) (node (lf 5838675991) (lf 68723839311931) (lf 59930430971973) (lf 3318163)) (node (lf 10805780625) (lf 680003) (lf 13429788191944845590604) (lf 98967321215016))) (node (node (node (lf 13221601413) (lf 16643981419) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 7449731143) (lf 16846119099)) (node (lf 6493974569610265067656) (lf 1482931) (lf 1567303803656110156) (lf 3260711)) (node (lf 17593863946260) (lf 12953559221) (lf 61029808365639) (lf 3187075)) (node (lf 88255274378863047984037892) (lf 15369543813) (lf 13503584176538449985582) (lf 116560312827956))) (node (node (lf 10134610055) (lf 1433647) (lf 6107619411) (lf 1139548161054572732)) (node (lf 14161207443) (lf 134702322458773) (lf 16980353229) (lf 3178813)) (node (lf 14698373275) (lf 8523341883) (lf 66527500755045) (lf 136349106503696)) (node (lf 56628003282983) (lf 127008023109831) (lf 1007715) (lf 15772155968))) (node (node (lf 92919001325703) (lf 16040452263) (lf 1098999269653364884) (lf 3187075)) (node (lf 14295408787) (lf 4094124083) (lf 1144036915530088654) (lf 3293511)) (node (lf 4228079639) (lf 35738289143856) (lf 15638241449) (lf 138548666662936)) (node (lf 22542605918217) (lf 876623) (lf 1728691) (lf 16643981379)))) (node (node (node (node (lf 1089541) (lf 139652339056726) (lf 1089541) (lf 1089541)) (lf 483373) (lf 14832738501) (lf 8523849851)) (node (lf 3154255887) (lf 11879686313) (lf 6376087635) (lf 3244315)) (node (lf 10268893331) (lf 68723839311917) (lf 486445941139456036) (lf 3342691)) (node (lf 319523) (lf 1728707) (lf 15906676941) (lf 116559507521576))) (node (node (node (lf 1105927) (lf 17046683755) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 4058707078566841466894) (lf 68727732019261)) (node (lf 792721505079378056) (lf 1466515) (lf 1810651) (lf 3195179)) (node (lf 88520954929301) (lf 16980123837) (lf 495453140528414758) (lf 83572547584016)) (node (lf 125905692598437) (lf 8412670172895966150788) (lf 17114718415) (lf 12080472116))) (node (node (lf 13356032135) (lf 7449485359) (lf 14295916691) (lf 2089087)) (node (lf 46730922074131) (lf 1098977826827436180) (lf 8523604059) (lf 3244351)) (node (lf 846764701211852940) (lf 140200686117051) (lf 1621353597059760168) (lf 92369177608216)) (node (lf 11745435815) (lf 13356277897) (lf 811059) (lf 14227767363))) (node (node (lf 9731907717) (lf 35737416622121) (lf 1761367) (lf 3260675)) (node (lf 14295441557) (lf 8254906427) (lf 14899970208) (lf 3244363)) (node (lf 1318945) (lf 35738154827808) (lf 16712016041) (lf 12885426211)) (node (lf 468400752277372964) (lf 1679555) (lf 16712114389) (lf 17046683715))))) (node (node (node (node (node (lf 155655) (lf 14227955796) (lf 155655) (lf 155655)) (lf 97318121824393) (lf 1794243) (lf 16443547861)) (node (lf 10268844169) (lf 35737416605713) (lf 51682885550102) (lf 3211529)) (node (lf 14295408773) (lf 12685107355) (lf 106993846205060452603936802) (lf 3342673)) (node (lf 1297071879269580816) (lf 106115624304800) (lf 1941739) (lf 15301640227))) (node (node (node (lf 4630683653) (lf 138553766936676) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 15906480269) (lf 8255135803)) (node (lf 26939175854089) (lf 12953460881) (lf 14832853147) (lf 3227941)) (node (lf 14429642899) (lf 106115557187765) (lf 9003074085041039229124) (lf 3342701)) (node (lf 55528357437477) (lf 11953868503918561476612) (lf 139104127590605) (lf 15771959336))) (node (node (lf 2617434119) (lf 12685025453) (lf 16040714383) (lf 68727664771132)) (node (lf 3422740499) (lf 29140480991253) (lf 1810645) (lf 3211569)) (node (lf 87971199107220) (lf 9298023808194401697964) (lf 131407143297191) (lf 9664225296)) (node (lf 125906229436549) (lf 12027736546106338197510) (lf 9372022478413690945710) (lf 12885450816))) (node (node (lf 22541666164741) (lf 7449468943) (lf 51132995510293) (lf 69826371108926)) (node (lf 46732801122309) (lf 12752142502) (lf 14967070935) (lf 3260741)) (node (lf 2214813719) (lf 17114325167) (lf 1908967) (lf 116558433779736)) (node (lf 11745419399) (lf 127556637982856) (lf 2007251) (lf 15302418532)))) (node (node (node (node (lf 1106053) (lf 139652204838996) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 5436448837) (lf 2039929)) (node (lf 1207006484530044932) (lf 106114751783081) (lf 118211594469526) (lf 3326221)) (node (lf 1677910035) (lf 9224227824150620029082) (lf 59930162520133) (lf 3277149)) (node (lf 12953329809) (lf 1597507) (lf 1941613) (lf 16643981347))) (node (node (node (lf 11074084997) (lf 136354877866086) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 6376005711) (lf 16980598971)) (node (lf 2951695233922430500872) (lf 3557187603) (lf 1810525) (lf 3162407)) (node (lf 18143619768341) (lf 139100906021045) (lf 9003074085041038983332) (lf 3309935)) (node (lf 55528894341157) (lf 13758931077) (lf 69826438291535) (lf 105565196386356))) (node (node (lf 10134560903) (lf 15906218149) (lf 5839167571) (lf 139104127525053)) (node (lf 14161191059) (lf 29140413874196) (lf 139103053717709) (lf 3277107)) (node (lf 6107389979) (lf 4362592303) (lf 1071984270166769830) (lf 125353990062096)) (node (lf 1026919682631049348) (lf 15503909063) (lf 15973843120) (lf 125357211287616))) (node (node (lf 84122371432583) (lf 16040468655) (lf 50583239688212) (lf 140203706269886)) (node (lf 99516071190675) (lf 104465551376534) (lf 17114587343) (lf 3211591)) (node (lf 6375612439) (lf 35738356260897) (lf 1908965) (lf 10201423896)) (node (lf 1035923583082487942) (lf 745549) (lf 2056371) (lf 1925187)))) (node (node (node (node (lf 1597575) (lf 15772336214) (lf 1597575) (lf 1597575)) (lf 1044931881915957384) (lf 5167947789) (lf 2040040)) (node (lf 13758472325) (lf 11879702673) (lf 6376104027) (lf 3227925)) (node (lf 47830433718279) (lf 68723570860085) (lf 57731139018789) (lf 3162467)) (node (lf 12953329817) (lf 811075) (lf 13429720636300764741676) (lf 105564391079976))) (node (node (node (lf 11074183301) (lf 16644923512) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 5302181903) (lf 9372081034554964132026)) (node (lf 720655664502898824) (lf 12550840499) (lf 1567320846287716428) (lf 3309863)) (node (lf 13745371906056) (lf 139101174472885) (lf 56631493189671) (lf 3219847)) (node (lf 88255274414894044026257412) (lf 125908377247941) (lf 17114718439) (lf 117659824472116))) (node (node (lf 11208351879) (lf 3288719399) (lf 5839151123) (lf 1139548160517701820)) (node (lf 7748434236364146507923) (lf 846776247694688404) (lf 1826911) (lf 3244349)) (node (lf 119859250946194) (lf 8523341871) (lf 57731273498665) (lf 138548129792016)) (node (lf 56627600613383) (lf 118211393151111) (lf 1007699) (lf 136352327729216))) (node (node (lf 10268778631) (lf 16040583343) (lf 1098995421161226388) (lf 3195139)) (node (lf 117110136283283) (lf 4094124059) (lf 14967087265) (lf 3342663)) (node (lf 4228046863) (lf 35738289143840) (lf 2040041) (lf 139648178307096)) (node (lf 57727112241161) (lf 876635) (lf 1126034062429536434) (lf 16644595832)))) (node (node (node (node (lf 1409359877) (lf 126459138850916) (lf 1409359877) (lf 1409359877)) (lf 876589) (lf 15906480325) (lf 8389615707)) (node (lf 9961593105863934074886) (lf 12953460909) (lf 8255168603) (lf 3326235)) (node (lf 118207768879251) (lf 68723570810925) (lf 468429893160960036) (lf 3211625)) (node (lf 417827) (lf 1859779) (lf 15906676909) (lf 117659019165736))) (node (node (node (lf 1543577607) (lf 17047576702) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 14966972615) (lf 68727731888189)) (node (lf 792721505079361672) (lf 12550824083) (lf 14832853205) (lf 3244331)) (node (lf 88520954929289) (lf 12685058221) (lf 468430992672604198) (lf 9663963152)) (node (lf 99517145063557) (lf 1630279) (lf 17114718383) (lf 15772057652))) (node (node (lf 1122313) (lf 4228243495) (lf 14698602707) (lf 69827243663455)) (node (lf 46732801122323) (lf 9002857884217955877012) (lf 69825364418639) (lf 3277119)) (node (lf 990879889287708812) (lf 12953575599) (lf 15638257893) (lf 98966247473176)) (node (lf 127005338443943) (lf 15637995657) (lf 679987) (lf 14228676692))) (node (node (lf 92919001325701) (lf 26941189333009) (lf 52232641372183) (lf 3293443)) (node (lf 99516071190661) (lf 8254873627) (lf 14899970208) (lf 3260747)) (node (lf 2214797329) (lf 106115691421873) (lf 893035) (lf 548899)) (node (lf 468396903785332744) (lf 1794253) (lf 16712114357) (lf 17047249022))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb82314c5850c51 0xba216bc2d70bd2 0x6fc16b42e1856a 0x18743324847820a) (w 0x212e22784829093 0x2136125824d02b9 0x213e32185d708d1 0xd761ae83630465)) (q (w 0x26a1b1c5d70cc9 0x178c32b44218842 0x39416646578cb6 0x2146279848a8cb7) (w 0xd9c335827505dd 0x195c19883450466 0x14ac2f2852e90a7 0x14be2f9854a8a57))) (q (q (w 0x55a42ac5ed0cd1 0x215e0af8165060e 0x11ca42cc5df0905 0x11d2239c47b0bce) (w 0x180c328847b8bda 0x180c315865090b7 0x217e227846a90bb 0x1242430c61d0c8d)) (q (w 0x11da431c4eb0792 0x1ad2432c10b0766 0x166c3dc46b58e5a 0x166c40148678f86) (w 0x18144204869901a 0x141429d486b8bfe 0x21be315865490db 0x1202438c10308e9)))) (q (q (q (w 0x15dc30c4873889e 0x21d639b86fa8c33 0x21de31583410ca9 0x149a2bec57d0c2d) (w 0x21ee1d888798b36 0x184a43ec3cf091d 0x175c330487f8bf2 0x11c2441c4811103)) (q (w 0x18ac32948858756 0x21c63058870910f 0x8ca444c5770c2d 0xeac239488b8532) (w 0x223e151838c911b 0x1f0a04cc09902c5 0x195a0b1c5ff0bf2 0x180c40548918b36))) (q (q (w 0x1c5438045f98bf2 0x224e11383f90d86 0xbaa44ac5bf0465 0xae416d489783c2) (w 0x10ec441489981ee 0xa8c1c24437886e 0x220e0dc82d68877 0x195244dc5bf0b95)) (q (w 0x1b1244ec605066e 0x123a362c2270d06 0xd84174489f8bce 0x228e02e82149143) (w 0x1952452c5dd0a3d 0x8ca453c3430c0a 0xd241bd48a98c5e 0x3ec07e87b49157))))) (q (q (q (q (w 0x134c3018474915b 0x22c615a82da915f 0x91411948b38c16 0x1fde3fb801a916b) (w 0x22de26a85a10cad 0xeac26880f508e5 0x22ee15e801a9173 0xbb245ec34305b5)) (q (w 0xd9411948bf83ba 0x230e0cb87ae9183 0x11b2462c58f0cad 0x6340a248c7889e) (w 0x232e2cd85c89193 0x12b2466c5f505d5 0x177c23648cf8c5a 0x1b0e361822691a3))) (q (q (w 0x234e2b581e5042d 0x171a46ac4cd114d 0x107c2e448d78882 0xf4c45d82ea91b3) (w 0x107420548bb83c6 0x1404281843f0946 0x214c2f4865091b7 0x2376151838a90a7)) (q (w 0x237e2d1829d0ba5 0x22f2470c3630905 0x6a45ec2b50c0a 0x85a471c121023a) (w 0x239e2bd88e58546 0x17da471c7ff11c5 0x134444644a5894a 0x23a60438144911b)))) (q (q (q (w 0x532475c4af0c8d 0xec429648ed81f2 0x23c631a85f691df 0xb32479c3ab07d5) (w 0x21d439448f58bbe 0x23de2d9887587f2 0xdea47cc1a303f9 0x18ac33448fb86a6)) (q (w 0x23fe399867891fb 0x8ca480c00d0d7e 0x2122481c32f0682 0x23fc37e490586a6) (w 0x1bf247fc3f9001a 0x175428e49078e66 0x169e2d385269213 0x2da485c31105b5))) (q (q (w 0xd14119490d812a 0x6ac28f490f8662 0x1a0634186809223 0x1a0e23485db0a35) (w 0x244e23483a10a4d 0x8ca48ac1ab03f9 0x135c48249178576 0x246e31685f69233)) (q (w 0x191a48ec5ff0c21 0x248630e891f8636 0x1722491c35b070d 0x16ac492c5d10492) (w 0x18cc11949278b92 0x24ae18d837c9253 0x190a496c58f0c89 0x19e4006492f8b1e)))))) (q (q (q (q (q (w 0x177c23546798cf6 0xa9c0c7838c8cf7 0x9c41358384831f 0x19ee33d82ce9263) (w 0x190a478c45f11e1 0x245c1744933882a 0xad416c493583d2 0x24e615a87be926f)) (q (w 0x89a49dc1df0465 0x71449b49019202 0x3942ec82cc927b 0x89a49fc91f0636) (w 0x175428d46bf8d7e 0x1bf637e83f89283 0x8ca193c3270465 0x1f544a1c33f065a))) (q (q (w 0x251e46882ce928b 0xb6a4a4c03705b5 0x394167494b8496 0x253e2d48528929b) (w 0x324a8c5d90cc9 0x4d2339c6750ce6 0x16344944675822a 0x66c0cf894c9253)) (q (w 0x255615d830e92a7 0x19aa4abc0d90269 0x5f433a49598c56 0x2576070813a92b7) (w 0x2ea496c31b1259 0x1764323495f8126 0x258e1dd847292c3 0x2da4b2c1e30f2d)))) (q (q (q (w 0x17f430a496780f6 0x25ae269847492d3 0x11aa4b6c0d9028d 0xc6c165496f81b2) (w 0x25ce22c848c92e3 0x259a4bac2730169 0xc1c1a349678122 0x18cc1b28670868f)) (q (w 0x25e6045814c92ef 0xdf24bdc10d0909 0xccc193497d8512 0x25fe0be84fe864f) (w 0xe842394981895e 0x261622c84769307 0x138c4c3c3530cc9 0xb3c2ee851c9313))) (q (q (w 0x263613980a29317 0x263e24285db0a75 0xb622b6c56d0c21 0x92432985ef048a) (w 0x264614a838a8c23 0x264e114822b06d1 0x2656008800f0255 0xe1c12383290465)) (q (w 0x252449b49978716 0x117c273848a9293 0x49c230848e9333 0x26626580989337) (w 0x174a4cec1270fed 0x19b22a2c5cf0a8a 0xc9a4cfc36109da 0x8ca4d0c3371076))))) (q (q (q (q (w 0x8ca194c3290672 0x72c16c49a3853e 0xbaa4d2c22b056e 0x224a4d3c05b00ba) (w 0x13e24d4c5af0b62 0x159430b49ab895e 0x26b6284854a8acb 0x52a4d7c27103dd)) (q (w 0x269c4d749b180a2 0x49424782eb05d2 0x53401782dc935f 0xd7c19449b381fe) (w 0x248a4dac38b071a 0xa7c14a82330652 0xa541934923936a 0x26e62648502936f))) (q (q (w 0x23b24ddc4eb0a01 0xefc2a848ed8102 0xd2442449bd8b5a 0x206c2718844937f) (w 0x52c01681469383 0x18562fd86149387 0xe2a4e2c0fb05ad 0x43417449c784d6)) (q (w 0x272e2f782da9393 0xe341ad835f1345 0x7a417349a3870e 0x273e1df853e939b) (w 0xb5a4e8c36105cd 0x15224e9c02d005e 0x166c32949d58b5a 0x2766329883a93af)))) (q (q (q (w 0x22d24edc4e31091 0x14c2a648b584da 0x277e271884a93bb 0x27862a885eb0cd5) (w 0x19aa4f1c5b70cd1 0x27961ae838b04de 0x324f3c56f0ba1 0x13b424846818d02)) (q (w 0x14242af854c93d3 0xd7c4e382e693d7 0x27b60f682ea938f 0x4944e0884b1035) (w 0xd7c19349ef821a 0xda24f8c38d0716 0x16dc0f749f38606 0x27d633582e70b7e))) (q (q (w 0xb72460c3671181 0xb9a4fbc609038e 0x9c417549f984ea 0x8cc4fdc2b505c2) (w 0xefc1f149fd8c5e 0x2806282853c93ff 0x280e17089fb13e5 0x12324a5c94b05b9)) (q (w 0xd241734a0589da 0x282613582ec940f 0x14fa505c8c105c1 0x18744c44a0d8a0a) (w 0xad450182da941f 0x28461b082e09407 0x72a509c9290cd5 0x17fc30c4a158762))))))) (q (q (q (q (q (q (w 0x28662b383e8942f 0x286e02880570169 0xcac119835f1321 0xcac11949918676) (w 0xefc4ea4a1d8676 0x287e284854893ab 0x28261af8a090715 0x198a510c03108ed)) (q (w 0xf4c50c4a238c3a 0x19b42df8928944b 0x241c3724a278cde 0x268a483c3a907f2) (w 0x72a4dbc9f1136e 0x10824f8c033049a 0x15c4c64035806a 0x18de2c686368843))) (q (q (w 0xf6a2e3c5890b8d 0xe7c28543db8736 0xef61cc83bc8a17 0x235a2d5c5870b55) (w 0x17fc49b48d78b12 0x16562bf8594931b 0x165a2ccc57f0b31 0x6740ec45978afe)) (q (w 0x76e0ce81da83b3 0xea2159c19f0565 0xe4c1e243a98722 0xf1e1c983c6878b) (w 0x16d20d9c19b0365 0xe441d345b58b02 0x16ce2c085b2874f 0x6d2283c5830a0d)))) (q (q (q (w 0x66c0db41b58336 0x21de3028876836f 0x23ba469c07911a5 0x18044a748ef8c0e) (w 0x259e0c48966929f 0x236a308c3410c21 0xe6c45d48db8732 0x10de26f84369177)) (q (w 0x214a4d4c5811351 0x19fc00648538c56 0x19de33b800c8cff 0x89a006c67d0019) (w 0x1af4113467d8d76 0x89e36082268d77 0xaca35ec6cd0565 0x1b4415946c18d9e))) (q (q (w 0x1b2e36582b28d9b 0xfe2159c6d30565 0x1bec1fc46cf8df2 0x1b4e37f83f88da3) (w 0xfe237cc70107f1 0x1c6428343f98e06 0x1bfe38e85068df7 0x141a380c71b0a0d)) (q (w 0x1cec31445078e2e 0x18a639c86288e07 0x1bb2357c7350d5d 0x1cd433e46ed8e6a) (w 0x1b2e39a86ca8cfb 0x141a367c7350d9d 0x1cdc38545078e6a 0x1c5e39b87228e17))))) (q (q (q (q (w 0x1aea33bc7370ced 0x1cdc36846bb8e6e 0x1a2639986888da3 0x1a9a34bc7330d2d) (w 0x1ccc35946a78e66 0x1b9639986e48d67 0x1af2378c7330de1 0x1ccc37d46bd8e66)) (q (w 0x1aa639686a88df7 0x1bca373c72d0dcd 0x1cb400646f38e5a 0x89e3968226801b) (w 0x1a4a369c72d0da5 0x1c5434d46938e2a 0x1ba638a86e88d37 0x1c4237ac7150de9))) (q (q (w 0x1c5433f47118e2a 0x1be638a86f88cff 0x1a7a356c6e10d59 0x1b8435c469f8dc2) (w 0x1a2e370868a8d73 0x1a3a36dc6e10db5 0x1b84351468f8dc2 0xace37082b28d47)) (q (w 0x6a370c7f30035 0xe7400d44038806 0xe661cc801a873b 0x6a38ac7810035) (w 0xe3c00d47198fe2 0xe6e1cd801a871f 0x6a1cfc39f0035 0x101c00d43fd87fa)))) (q (q (q (w 0x1c6e3cd801a880f 0x6a38ec7e70035 0x1f2400d47238fbe 0x1cce3fd801a8e5b) (w 0x6a39ac7ff0035 0x1fac00d47378fc6 0x1cee3b2801a8e73 0x6a3b2c7b30035)) (q (w 0x64205401b8e92 0x4e009840a8033 0x1bfa00bc0170815 0x684380440b8342) (w 0x141e0d085068dff 0x184237dc1a10df5 0x24d417646118c0a 0x1d260d5898a8e03))) (q (q (w 0x1e0600b80130739 0x1e6e22e88550b7a 0x1ece090811d0e59 0xb2a3e4c1ab0a45) (w 0x1e023efc1ab114a 0x161c2d0879b09de 0x11d442d845d08b6 0x28923c0c603098a)) (q (w 0xecc1ce479b80ee 0x131423a847308ba 0xab448047e38c06 0xb340d487e7855e) (w 0xec41f547eb85a2 0x1fda3f9c56f0fe3 0x20dc00980170032 0x15bc1da83ea8ff7)))))) (q (q (q (q (q (w 0x48408e83988fff 0x48408e87f690b7 0x24d60f1854c914b 0x5a4c5c59d0b91) (w 0x1952514c4e909de 0x9140e74a2b84a6 0x7942b588d3042a 0x28be46082e8945b)) (q (w 0xfa2518c35306ed 0x10544494a338af6 0x147428f857f0476 0x28de2db85ca946b) (w 0x28e627084db0df1 0x48442d839b07cd 0x6fc16e4a3b823a 0x181451fc2b5147b))) (q (q (w 0x23340f0839c9483 0x291627784f89487 0x22d2523c45d0731 0x85c10a82e706ca) (w 0x78c2db85690a5e 0x16dc2b4852e9493 0x48408e871a9497 0x48408e8764949b)) (q (w 0x16dc0f1854a949f 0x294e1af838a94a3 0xbaa52ac3a108f1 0x16b43314a1b9436) (w 0x17ac30d855114af 0x296e188837c94b3 0x269415b803705b1 0xb5c4f88164934b)))) (q (q (q (w 0x14742ea864294bb 0x114c22888fe94bf 0x298e46882cc94c3 0x195c32a82491151) (w 0x17f62fe86129153 0x29960ea81d71201 0x72a533c62b0cd9 0xb6416d8037049e)) (q (w 0xb6632b86550bde 0x269615b89a505b5 0x198a534c3490705 0x3cc3914a6b9212) (w 0x29be2f6848e94db 0x29c62d684d70cd1 0x29ce0ce819b03f9 0x4d253ac4af1189))) (q (q (w 0x178253bc0dd021e 0x18bc32a4a798a1e 0xc9411386d894f7 0x29f60068698864b) (w 0x221253fc10908e9 0x643964a81899e 0x1cd2541c013002e 0x2a1641f8013002e)) (q (w 0x2a1e048807d017d 0x1992544c4af08d5 0x44c09c4a8b86aa 0x14743c34a8d80c6) (w 0x1cd2547c19b0342 0x191441c4a918252 0xc82549c57f0b0a 0x16143214a958daa))))) (q (q (q (q (w 0x2a6603383a6952f 0x219254dc6210c8d 0x4a44ce48658c16 0x96412e8662933b) (w 0xe541c88468953b 0x96412e8666953f 0x2a8e15a82de9543 0x1662552c0270a45)) (q (w 0x1a043754aa78476 0x2aa61c88027074e 0x289a555c5830a39 0x2ab61b083850666) (w 0x1cca557c5dd0a7d 0x2a5a558c129024e 0x8e43254a978afe 0x16441d186829567))) (q (q (w 0x2ad618a8a9a8d07 0x3aa55bc5110bc1 0x12429f40eb94fa 0x97412b8a0094fb) (w 0x19c071813a9573 0x2af6282851c9577 0x22c255fc4390a75 0x29f2560c605066e)) (q (w 0x16dc2e84a7d808e 0x2b16282851a9587 0x2a92563c15102f5 0xcdc49b4aa5835a) (w 0x10642914ac98c0a 0x17bc32a4acb8826 0x1b143934acd85be 0x1982567c57f154e)))) (q (q (q (w 0x1992568c5850b02 0xb5a569c34d0c4a 0x106428d4ad5866a 0x2b363028acc95af) (w 0x203256cc5b70cdd 0xf3c2a44adb8c16 0x2b7e2db856715bb 0x2aaa570c50514f9)) (q (w 0x8e43224aab8afe 0xd341bb4ae38b26 0x182c22c8a7e95cb 0x2ade31d8ab695cf) (w 0x3aa4a0c9410c89 0xe41cc4ae98186 0x2bb628285e095d7 0x2bbe18a834b06ed))) (q (q (w 0x2b8a563c25b158d 0x1c72484c5931212 0x2b8e0098019002e 0x80a559c23b1565) (w 0x21f2578c1ad00ce 0xd3c1bd4af388b2 0x2b6e3028ada95eb 0x212257bc5b70a9d)) (q (w 0x1f545414af989ae 0x15fc2c1851a9507 0x2bf6312866295f7 0x221a57fc5bd11f9) (w 0x2c0630283410b46 0xe6a581c1d105dd 0x1c942cb4b058032 0x1cc42d94b078df2)))))))) (q (q (q (q (q (q (q (w 0x240618e89009613 0x191a585c35d0cd5 0x16dc2a54b0d8c3e 0xc545724b0f8ace) (w 0x9f414186c295cb 0x16ec0f4854a9623 0x2c5608488b09627 0x289a58bc60b066a)) (q (w 0x2ab61b08aad053e 0x6400980170e6d 0x17c42a44b19902e 0x159c1e785b70926) (w 0xb942f586709637 0x16dc57b8b1b0a92 0x4a42474b1b879e 0x23043364b1d87a2))) (q (q (w 0x7fa58fc62b1602 0x11442344b2183a2 0xa541ae8a1288a3 0x159c58d4a13853e) (w 0x2c8e2b38ac29637 0x15342a482750465 0x19542d185eb0c5e 0xf3c1f44b258cae)) (q (w 0xdda594c567164f 0x18bc3294b2b8622 0x2cbe09481ee965b 0x153a598c36905cd) (w 0x168c3294b338b76 0x19e259ac2331206 0x2a365468a771576 0x153a59bc01715d5)))) (q (q (q (w 0x2a1259cc5b90796 0x147a542c83f0032 0x7bc1754b3b83e6 0xa7c14a8232967b) (w 0xa9e1538752852b 0x2c161e483d11609 0x2cfe16f89f102b9 0xe6a5a0c2970175)) (q (w 0xf3c2484b4381ee 0x142e2c5850a968b 0x2d1e1f4803107c1 0x11da5a4c3bd07c1) (w 0x13c1f14b4b81ee 0x2d3e1d783e2969b 0x2d461e881290921 0xf8a5a9c4610739))) (q (q (w 0x18743304b55877a 0x2d662de892696af 0x21725adc09502c9 0xb6a267c5a1099e) (w 0xb7a5aec1091286 0xa0457a4b5f8572 0x2bd618e837c8503 0xdea5b0c51508d1)) (q (w 0x2a7c3ee4b639572 0x2d9e02583c496cb 0x165c1d486e90e49 0x2da62358241004e) (w 0x213e2c883a3109d 0x85a5b5c5b51401 0xd9c1734b6d84f6 0xd3c5b14b6f83ba))))) (q (q (q (q (w 0x2dc6143837c96c7 0x6ca5b9c1dd05cd 0x15a45284b75847e 0xe94071846e94a3) (w 0x2de618d864496ef 0x165a5bdc0d102ad 0x1540514b7d8e42 0x1dc38d4445888a)) (q (w 0x2dfe0a3814b01de 0x2045c0c0ff0299 0x2e1626b86649707 0x11ca5c3c4d70901) (w 0x166c3284b89898a 0x268a5c6c6011717 0x12bc43049919322 0xd845048996971f))) (q (q (w 0x284e2db8a12932f 0x2772475c31111d5 0x16742e949dd80a2 0xbac02881489723) (w 0x2e56092848c9727 0x7ba5cbc5a30cad 0x151e02e82750a8e 0x123a5ccc07b0299)) (q (w 0xca25cdc125119a 0x53219cc33913ca 0x28524f2c147009e 0x1b8c1d44a158766) (w 0x252c0e54b9d8ce6 0x2e8604980be973f 0x14a25d1c60b05b5 0x14a25d2c59f038a)))) (q (q (q (w 0x11342414ba78a12 0x27e613b89f89753 0x1c6a5d5c459091d 0x28542394bad81e6) (w 0x2ebe02c81ee942b 0x10f22b6c5fb0ad9 0x11642384437886e 0x19b44fc8928887b)) (q (w 0x11c22fdc8c10cde 0x285416e4bb18762 0x2ed61ad88b49767 0x24da5dbc26b03dd) (w 0x131432b4bb5976a 0x24f619f893c9773 0x2eaa5ddc10513ed 0x4145d64bab8252))) (q (q (w 0xc74559837c975b 0x125c24e846a9567 0x231c0988484977b 0x2efe1c883950726) (w 0xe441ca80e508d9 0xe1c18588b49783 0x18742f04bc3871a 0x2f1e23687dc978b)) (q (w 0x2f2608383b308e5 0x1ffa5e5c3b10fc9 0xe4c4bd4bcd8102 0xf2c2a44bcf872a) (w 0x147a5e9c5c317a3 0x25c42b4bd58ab6 0xe541c98484812f 0x16f4277866e90af)))))) (q (q (q (q (q (w 0x64009838e97af 0x275e30089d697b3 0xe5c1c881ab17a9 0x2f6e12781c897ab) (w 0x5225eec33d0cad 0x12143f04bdf8116 0x2f0e5e182d697c3 0x2d1a5f1c3b108ed)) (q (w 0x28343f44be5879e 0x2d265a38b4897cf 0x23525f4c5d30b42 0xe444884beb8c56) (w 0xac0a24bed872e 0xe1a015c0f902ca 0x65c0a34bef832e 0x2fce144837a97e3))) (q (q (w 0x11ca5fac19309fd 0x15e43cc4bf78986 0x2fee0c0813897f3 0x2ff6245805b0919) (w 0x149a1ebc3d70921 0xa942e84bff8762 0x2f8e3038be29803 0x25aa540c6031501)) (q (w 0x300e22c860301fa 0x1402602c5ed0ca9 0x131c5b24c0789da 0x6041bb4c09895e) (w 0x303619b88909817 0x11ca607c337111d 0x118406b4c118762 0x304e08f80ef0572)))) (q (q (q (w 0x11d260ac4ed09f1 0x5c5ec4c1788ba 0x2cb62cd8b2c97b3 0x173a5ecc7ef17b1) (w 0x3640a24c1984da 0x307622e8be29837 0x2f62467c4e7119d 0xe545e24bd989de)) (q (w 0x17b43284c1f872e 0x308e078838e9843 0x308a612c46110f9 0x25405f4c238202) (w 0x30a61a18890984f 0x172a615c1a30a55 0x155428d4c2d8b82 0x10f2617c3970722))) (q (q (w 0xd24177443d8762 0x118443e89ae9863 0x22c03b838f057a 0x1232619c12507d6) (w 0x2041f54c3588be 0x40c5e34c339866 0x14b4017838e978f 0x17a42f982bd00a2)) (q (w 0x149a61bc2e905da 0x179c2f8852d17b6 0x30e603b838e97b7 0x1f845e7818d0295) (w 0x30244374bcf9866 0xc4418d87f90c02 0x30dc1a4816f06ee 0x302427187fc9813))))) (q (q (q (q (w 0x1f841c98481090a 0x30265e783951866 0xe441ca80d9178d 0x1e641448746978f) (w 0x7040be819506fa 0xb6c16e81470622 0x1ec415a8609178e 0x3c461c4c099812)) (q (w 0x270c06c846d0fba 0x30243e38197028e 0x30265e78391072a 0x13c08e8081071d) (w 0x8525e7cbcf1812 0x3c460e4c0983c6 0x2e4e0908b92983b 0x2f3a619c18d028d))) (q (q (w 0x4945f04bcf8ade 0x2f861ca8393021a 0x120261bc59f0a55 0x2e2a61cc7e109c6) (w 0x2f9a5c5c6010c56 0xbb25f3c1d103c6 0x2f543cc4c3b86c2 0x78c3cc4c3d8116)) (q (w 0x30fe2aa855b0fd2 0x154c3f28bed17f1 0x17fc3d88bcf17db 0xfaa5fcc6170c32) (w 0x1f942ad87990116 0x31065fc87f5179e 0x1f945fc8c3d0fe9 0x2f840a54bf9979e)))) (q (q (q (w 0x31025fccbf9031a 0x180c2384c3d8aa6 0x131442e4c41898a 0x31160f182ea9887) (w 0x311e081860b05b9 0xb5c4a18be113f5 0x1fbc5e3851f0346 0x2f3c3f283970722)) (q (w 0x2f1e61e8bf90f62 0x51c50581971405 0x311c4a5803910b6 0x2f1c3f781030c16) (w 0x14c5cd4bcf856a 0x2fb44b44bf980a2 0x2fb62868bd50fea 0x2f9a61ec57912d1))) (q (q (w 0x9ec1ba4be78726 0x2f9c17682110692 0xe5c1c8851f0346 0x24d42f982ea97cf) (w 0x15543f483b31176 0x1fd42bd8be7187e 0x2f1c5f68799187a 0x22ec5e787b09177)) (q (w 0x308a45dc1970f8e 0x22ec0a3814b00ee 0x1ec445688b29177 0x22ce18884650636) (w 0x1fbc5e7c1971345 0x22ec18888b30f8e 0x2f62459cbc71796 0x2174336841f09d2))))))) (q (q (q (q (q (q (w 0x30e245dc4c50c56 0x1fe41ca83931806 0x230445d4bcb9166 0x1ff4437885d04a6) (w 0x2f1c3f784c51796 0x2f8445987f90c06 0x22ce25786588fdf 0xb7245dc0d91865)) (q (w 0xdca5e3c2b50c12 0x22ec2364bcb8512 0x1f741c8839517c2 0x3bc16e47ef8fde) (w 0x52a5ecc6090382 0x91c10c4be18116 0xad430282dc97cf 0x300e26b84f897db))) (q (q (w 0x2bfa611c4ed0cd1 0x9340e44aff89de 0x30ce2cf8528849b 0x2f1a61cc1150909) (w 0xe4c61c4c3d8382 0x20c10a4c3f872a 0x107c1de4c498ad6 0x2d62625c3e1168e)) (q (w 0x643914b5987f6 0x313640480170026 0x313e07780ff0e45 0x124424683d916a5) (w 0x132c04a815e96a7 0x222e147888a98a3 0x314e0ef8293042d 0xf6a62ac44f0909)))) (q (q (q (w 0xf841f5844100a6 0x106424b83f898af 0x316e01c81c898b3 0x14ec29f826303b1) (w 0x317e284893498bb 0x318606f80e70d01 0x4c00b80190e75 0x117c4674c638ee2)) (q (w 0x23044ac48cf8976 0x319e181823298cb 0x31a632a865104a6 0x31ae01b802d041d) (w 0x10f23f3c7e70599 0xc7c323443d8c0e 0x31be08a848298db 0x4942484c71889e))) (q (q (w 0x317e2b18c5e8923 0x271a442c4c31109 0xe1c19483390bde 0x67c4b8433986c2) (w 0x23824e3c77b0336 0x1e1a639c4e306a6 0x15642aa8779187a 0x31de0f182e698eb)) (q (w 0x31e616d80cd0e29 0x1c5463dc0ff13ed 0x31f615a8121023a 0xdda63fc1810269) (w 0xd7c5b94c818692 0x320e092848e96e7 0x16bc36784550789 0x1bb43c4853d0a7e))))) (q (q (q (q (w 0x16441d386e30ace 0x17843c38a8f0a3e 0x140cf819d0ade 0x1dfc0d0819b0012) (w 0x321630e85530f16 0x28f6305810b1479 0x282a643c129112d 0x16b42e74c899296)) (q (w 0x2a3c3c4858f0a7a 0x29cc13d856f0ace 0x322e2a981a1033a 0x1de2646c4ed0921) (w 0x1c52645cc8b0af6 0x252463c4c8f83c2 0x2fbe1b08bee98f3 0x2902648c3111461))) (q (q (w 0x47438a4a4181fe 0x7744a14c938242 0x6fc03f82d7042a 0x322c3c68c9301fe) (w 0x8641238c66992b 0x1e340df807f05ae 0x325e4a182d698cf 0x326664a89fb0f1a)) (q (w 0xc2c50185e701ad 0x6e4505823306b6 0x1e3463387151932 0x78417089fb1916) (w 0x319e15a8c9505d6 0x326607780ff0e29 0x325417581e118ce 0x41438a4c67856a)))) (q (q (q (w 0xbac0f080f3192b 0xb410a4c9b856a 0x31cc3c94c9d837e 0x6e45da88c10efa) (w 0x85410b82d505a6 0x1c54094804f0f0a 0x322c3c682e5193a 0x3252169c0cd021a)) (q (w 0x33416982e700b2 0x31ca169c2b51936 0x113c5e242d5822a 0x182c30287830f22) (w 0x250a5dac1a1033e 0x3440954bc58f1a 0x326e173830f03c2 0x6e450588c10466))) (q (q (w 0x2f1416d82d70bc6 0x11f416982b50f1a 0x319c3ad82d50f26 0xad416a879316de) (w 0x8425b7cc670eb6 0x49c1368715037e 0x322c0ee89fb05ce 0x325a5e2c2b5190e)) (q (w 0x49c38a8c67837e 0x2f1415a8c870f1a 0x327e1698b6f0f0a 0x2f14169878d18cd) (w 0x325a633cb6f0f0a 0x35c18582330372 0xb84633871508c2 0x1e146438bc5193e)))))) (q (q (q (q (q (w 0xb4c15a878d16de 0xb9c0688c8e96df 0x8cc1ad830f05c2 0xb5c2f181bf0372) (w 0xad43c6832705b6 0x2dcc5b7877d05a6 0xb4e15a8b6f0efa 0x17341f2852513e1)) (q (w 0x17c1df873f0172 0x29cc0ff853f0512 0x1de40d0819b033a 0x2e419a877c8173) (w 0x1e3c63a82d31916 0x138c47040b9942e 0x14961a483670f26 0x23864ef88650f05))) (q (q (w 0x324c432884b0f05 0x27ec08681250f0a 0x277c26b866e93bf 0x1494470879313f2) (w 0x324c0928785056a 0x23863ad89fb021a 0x19c44efc4d70905 0x1e4c271848296df)) (q (w 0x23842f6844d16de 0x43415a89f90a4a 0x27ec3ad81250f0a 0x17c1d083ea91c3) (w 0x6840cd81390a3e 0x17325b9c55b0302 0x1e2455e8bc58b1e 0xd7c17381e904d6)))) (q (q (q (w 0x322c0cd8b730efa 0x1e1c2ad810d13f2 0x4a4093871513ee 0x1de415a89fb0f0a) (w 0x238450b878f05a6 0x26b60f489ac91c3 0x27e416d80b905b9 0x1de4539827b056a)) (q (w 0x2dba05cc27305a6 0x2ed43c18793089e 0x9c405c85e30c16 0x27ec08682b513f2) (w 0x149417340b991c2 0x7a405c87888a4b 0x27ec08682b50a4a 0x26b43c340b991c2))) (q (q (w 0x2e42ac855b0f12 0x285c3c782b513f2 0x2e616987791916 0x1d6c292c1811461) (w 0x1e4c63c80ff0622 0x16c2f287150efa 0x152c066835f06ce 0x27e44fd82e70a9e)) (q (w 0x2e464582b503d2 0x9b45e28a8e91c3 0x32524d6c50d0ab2 0x26b41738b6f83ce) (w 0x1e3c47087891916 0x27e41698779142e 0x2e44fd80cd056a 0x2e40668b6e91c3))))) (q (q (q (q (w 0x31fc3be49ad93f6 0x1d6c4d682e706be 0x434470878718fa 0x2e406c82b513f6) (w 0x23862c7851c8173 0x1e1c4d6c3cf13d5 0x16b42e849eb8ab6 0x674539853d04f6)) (q (w 0x246c00c4b6f8342 0x149c57583ad08c2 0x122a5b9c59b0a52 0x1784330844d09ae) (w 0x16e45b987910c3a 0x7b42a487930b5a 0x67c4f583cf15be 0x1e1c28481a10f1a))) (q (q (w 0x27ae2ac87890ab6 0x2ec429384af125d 0x113422787830762 0x16dc3c9861d0bc2) (w 0x2dce28481a1033e 0x1c5411986350031 0x149c0e381c50b3a 0x113c3c183b111de)) (q (w 0x1e340cf861b0bc2 0x7b430480b90342 0x14242a483cb0a96 0x1e24645855b0f0e) (w 0x1de450b878f0ab2 0x21543c94bb185a6 0x1784240861d09ae 0xefc5d885f7089a)))) (q (q (q (w 0x6840cf8b730a92 0x1e142ac87890a12 0x156c3c3860913d6 0x1e3c64582d30ef2) (w 0x11a25d8c2b5142e 0x1e0c317844f1166 0x7141d083b10466 0x240c2cd85290a4e)) (q (w 0x27ac3c28bb10f22 0x182405c82b50f1a 0x156c3c385091916 0xb4c3bc85590f12) (w 0x2f3a4f5ca170f1e 0x2ec605c878d064e 0x1cfc5e2c1950179 0x15c5d8877d0512))) (q (q (w 0x17c539827b1932 0x27ac0cd819d03fe 0xad417582d30ef2 0x6740ff805f0292) (w 0xb4c3bc89eb0336 0x14f42d685cc9763 0x1e225e7c1a1033a 0x31cc3c98bcf146e)) (q (w 0x2fbc3c94bcf84f6 0x1df419388b1176a 0x1e1428e858f179e 0x48409287871932) (w 0x1e345d8810d18fa 0x2e464581a10336 0xb4c3bc89eb14e6 0x220644084829763))))))))) (q (q (q (q (q (q (q (q (w 0xe841d8851f0f0d 0x66c227878307d6 0x322c2e94bb58342 0x1de44f58a7304f6) (w 0x166c3c84bcf85a6 0x2fbe2c7861d151e 0x187426b89770f25 0xefc5da85e10902)) (q (w 0x8cc3c88b730a92 0x18242cf859b0a12 0x163c5b78789151e 0x6843c6819f179e) (w 0x7fc02f80b91916 0x1de44f5819b033a 0x142456f497785a6 0xb8459782e696df))) (q (q (w 0x167c3c988c116de 0x2e415a878d17de 0x2a3c4bb878505a6 0x2c1205cc9eb0b1e) (w 0x1ffc1f484fb09ce 0x1e4432184af0322 0x2e4547859b0b3a 0x17c645878d0b1e)) (q (w 0x2ec43ad80690e7e 0x27ac0cd819d03fe 0x25dc3c282d30ef2 0x2ca429e87888173) (w 0x6840ce85cd0b5a 0x2e44f58c8b04f6 0x7fc02f89770f0a 0x1de40cd819d14e6)))) (q (q (q (w 0x1e2205cc9eb05a6 0x6741df83cf141a 0x25de5fc814a85a7 0x1c524f5c5a1110d) (w 0x2cbe00980170032 0x25625b7c1c5129d 0x6e41084b738b6e 0x2ed62cb86449763)) (q (w 0xe9a599c1df1665 0x1428f851d0b22 0x1e3a002c1a10336 0xd8446e4bcf92d2) (w 0x271e05c89c691bb 0x1de41c2827b14e5 0x32143c983610af6 0xc444e3877d0aa6))) (q (q (w 0x66c05c877b0596 0x11345f14bef833e 0x1c5600b871498cf 0x1e3426884bf165d) (w 0x1b8c367842b08e6 0x147c2c880050742 0x1dfc6338787151e 0x6842f084550f16)) (q (w 0x66c0cf82cf01b2 0x163c180b90ef6 0xf7449a85e508e9 0x1e243bc81e311ce) (w 0xec43c385550ab6 0x113400284c708e6 0x271c3be81a10bc2 0x66c0cf82cf01b2))))) (q (q (q (q (w 0x1e3c5f780b90ef6 0x1e22002c7831112 0x2f8c3c385551586 0x18743c982a30aa6) (w 0x17423bfc9c70efa 0x70c38a478b8b7a 0x15543c388ef0b3a 0x17442e985b70f12)) (q (w 0x117422d85f10f1a 0x1c5615185530f16 0x1c543bf80d9059d 0x66c0cf89c70efa) (w 0x18743c980b90ef6 0x2c2a38ac553179e 0xec428485270b3e 0x1e243c385b70c0e))) (q (q (w 0x25a43c785590ab6 0x1c543bc89c70efa 0x18743c9861b0f1a 0x29cc3bc47158aa6) (w 0xd841c1827b12f2 0x18743c9875b0316 0xb3c06c89c70efa 0x67c0cd82cb0622)) (q (w 0x1438a80b90ef6 0x135c33643838f06 0xe0c08a83610906 0x18743c985d70c36) (w 0x1600289c70efa 0x25ea1c1c1bb0431 0x276c3c94715877e 0xb9a3bfc34906c2)))) (q (q (q (w 0x1dfc1c3478b8576 0xb2c3be83110316 0x1dec0cd819f138e 0x254c3bd477f8172) (w 0x1dfc3ad88e78172 0x6342814005800a 0x231618888c48eff 0x1e44477c4cd0efd)) (q (w 0x239c4b4c75b000a 0x25ee045814291cf 0xb3a539c6ef078d 0x2e43bd819b033e) (w 0x260e06c89829617 0x180c2628c0512d5 0x25a616a896892d7 0x143c8878d1321))) (q (q (w 0x25a43be4bcf8326 0x134c32a4969979e 0x1e4c31582cb0622 0x180c0cd819f12d2) (w 0x143c888e70f06 0x1e22002c0b90ef6 0x1e12473c55510fa 0x123c473800505a6)) (q (w 0x179c0028785024a 0x22243c786010f0e 0x1e3e092814685a7 0x29d2473c78d165d) (w 0x47c61249698622 0x14092878494eb 0x1e340c58990965f 0x2f8e4b68b0a979f)))))) (q (q (q (q (q (w 0x1cfc1448bdf0ef1 0x2f8c0be818906f6 0x2f3c3be8b0b01b2 0x2f8e18882ca8e7f) (w 0x13c447385a1110e 0x1e140cd819f09e6 0x239e05c877b000a 0x239c3c9c3530f25)) (q (w 0x2f3c3be873f05a6 0xd24533879285a7 0xb4c39f8bcf0efa 0x254c3c142d3965e) (w 0x1cfe05c877b09a6 0x7243c9c2930ba5 0x243c29485270072 0x2e3444885eb068a))) (q (q (w 0x180405c878d0b36 0x1e36169875b0e7e 0x1dec0cd819f17c5 0xe84290419f8172) (w 0x1e0c22c860308f2 0x66c58580d901ca 0x1dec00287850342 0x67c32b858f0172)) (q (w 0x1d6c39f878d0f0e 0x16842e9419f85a6 0x14860ca850085a7 0xf1239fc459115d) (w 0x14f439084350dda 0x147c20a8aa70a7e 0x1e1c547878903fa 0x15ec2b785670ef2)))) (q (q (q (w 0x6840cd8009033a 0x1e440cf8553000a 0x2cbc0a34005938e 0x131c28140098326) (w 0x1d6c4a987830337 0x143be81930012 0x2c2c06c80b90ef6 0x260c88a86800b)) (q (w 0x1bfa05cc7ef0ec5 0xe5c37d419d872e 0x6861cb840a833f 0x2e2205c3970a0d) (w 0x40c62745079782 0x1bfe2aa8a0c8df7 0x2b823adc5551401 0x2efc05c47638aaa))) (q (q (w 0x1dee304893c8ef3 0x314a3bec6011659 0x64462847838ad2 0x1e1e2bf8c588f0b) (w 0x2af23c4c5691665 0x12cc427478d8aaa 0xa060c182808f23 0x28b23f7c40516b1)) (q (w 0x182c5ae484f801e 0xb6630282d891cf 0x2cd20c5c18b0671 0x8dc48443398c0a) (w 0x24f60c989969213 0x2f624a9c94b1765 0x1e442749978572 0x1a0e2598682909f))))) (q (q (q (q (w 0x207a4a9c60b12a5 0x1d424e3c5590ab6 0x2b22506c74f0aaa 0x14144884a2d8372) (w 0x2a3e2668c289223 0x229a585c019166d 0x134c08483431396 0x155448849cb8c06)) (q (w 0x170c2778668965b 0x6c41674b2f8bc6 0x75c03181fe8363 0x2cd60028b9c9667) (w 0x229e31684c1114d 0x195a59bc50b0bed 0x444242441f883e 0x208c5714b5988ae))) (q (q (w 0x2d7631585f695c7 0x2e762d183410cad 0x2ece25d84c915c5 0x16fc1298c69144d) (w 0x168457184e911fa 0x2bfc5d9886f0ca2 0x14825d9c62b1046 0x1040ec4bbf89da)) (q (w 0x2f3e08884829783 0x131c5ecc1930a05 0x53c0bb830097c7 0x78410a414f8c4e) (w 0x156c3d6462780ea 0x4441e088fe97df 0x23fe002884b0902 0x11a25a1c10b1685)))) (q (q (q (w 0x2402602c4b31266 0x11ac2348647004e 0x1a540744901800a 0x6da612c0050ce6) (w 0x3fc5cc4c29846e 0x47c07781469733 0x182c5cf8c46989f 0x65c0a64b9f8206)) (q (w 0x28f615a8a3c98a3 0x13fa629c08b042d 0x13bc27f4c598996 0x2dc60c28b7098cf) (w 0x2d524ccc3cf1331 0x19825aac00f00e6 0x2202639c62309b2 0x120a63ac11509c6))) (q (q (w 0xf1a63cc11509b6 0x2a2427d4c7d8dee 0x136426f889298ff 0xab432d4c85800a) (w 0x322e08a8bfa8cb7 0x1faa4d4c0051351 0x1453247eb800a 0x28d60028a3494cb)) (q (w 0x32339c0050ce5 0x1433b400d800a 0x29860028a608cef 0x19e2340c0050d01) (w 0x1433f4679800a 0x1b0e00286c28cff 0x1afa362c0050d89 0x1433e46bf800a))))))) (q (q (q (q (q (q (w 0x1aee00286ba8cfb 0x224a113c005044d 0x145884893800a 0xc9600283249623) (w 0x3aa546c0051519 0x1457440eb800a 0x2aa60028aa895d3 0x1f9a567c005159d)) (q (w 0x1463047e7800a 0x3b407c87f6800b 0x323e086848298c3 0x5ea649c67f0d85) (w 0x14bc1754c95813e 0x147420a85989933 0x327e0d585051222 0x18bc17581dd0465))) (q (q (w 0x9142e64ca18bde 0x19cc3424ca3849e 0x1aaa653c06d194b 0x2b1a654c1b50cfe) (w 0x19fc33c86c30d3a 0x1afc35981d8958f 0x32b626f86669957 0xfe2657c5a10b91)) (q (w 0x13bc6314cb18d02 0x1184093848c9967 0x32de2cd85d2996b 0xb3a20fc41d083d) (w 0x20c39d4cb98356 0x234e2b588d3042e 0x32ee10b802f0421 0x32f636787090969)))) (q (q (q (w 0xb2c16680251951 0x19d60c086749953 0x309265fc1130cf1 0x9742d94cc18186) (w 0x28bc0ee89169987 0x2304338491785da 0xecc0808472998b 0x31be2718c6e998f)) (q (w 0x205a664c2a30f4d 0x16242b58add10be 0x6ac33d4ccb8b16 0x332e66587a7199b) (w 0x572667c55b1991 0x1b8404380d10136 0x23b44f2814d028e 0x8b406c80e50ee2))) (q (q (w 0x12bc281409b8802 0xe041bf809b1996 0x161c2c485c88137 0x26c41185611997) (w 0x163430086528137 0xd8441f4cd18b0e 0x181c2b08bfe99a7 0x194a5ffc58b0b0e)) (q (w 0x33562c3858d0c06 0x20fc57c84c709f9 0x20ec1c0834906c2 0xdfc04d880919aa) (w 0x149c1518c5a8137 0x161c11686070a52 0x333c41185530b16 0x335633e86e289fb))))) (q (q (q (q (w 0x152266bc55f0a95 0x162c2c4854b00ba 0x7b44d3855099b3 0x1b8266dc58b0b12) (w 0x252416d85f7019e 0x140266ec58b0b1a 0x20fc66fc84909ae 0x3374302883b06c2)) (q (w 0xdfc1c0834919b6 0xf1a66dc09b0f7e 0x336a66ec6fd0de2 0x26e04d87bf056a) (w 0xbaa5c0c9d31701 0x18143294cdb824a 0x72a670c5870b1a 0x3ec16b814d0416))) (q (q (w 0xe041bf8b81045a 0xb6c06986e08417 0x182407d89e5028e 0xe041bf8b810416) (w 0x82e091897681a7 0x334410181ab15c5 0x205c27188491076 0x20fc0a5805f17f2)) (q (w 0x10042ac83610242 0x33241a48409080a 0x20b41bf838104f6 0x34e06987bf0136) (w 0x25de08e82bd05d5 0x2e060a580cd0299 0x1b8415181ef12ed 0x34e04d822f01a6)))) (q (q (q (w 0x25de08e81210dc1 0xbac028820d03dd 0x184c2f489770296 0x8bc06988370c2e) (w 0x53204dc09b0702 0x212c40481010102 0x205c27189c3021a 0x270c1b08125107e)) (q (w 0x20da04dc3810136 0xd2466f40d38aee 0x3334571420d8702 0x100432b8cd1095e) (w 0xe062c38409080a 0xa9a106c20d19a5 0x83441d42a780d2 0x3941c08cc8841b))) (q (q (w 0x180c67088090f7e 0xdfc2c3858d0ca6 0x1014204809b18c6 0x26a204dc20d0802) (w 0x836331884909ba 0x332a1bfc17f0271 0x39409b43818ade 0x25de0e882e69077)) (q (w 0x19aa1c0c3811045 0x33262c685890136 0x6ac3df82b512ed 0x155c666c2030402) (w 0x334e15387a699a3 0x1dc40cb81250295 0x9ec668805f19a6 0x102458c87a70136)))))) (q (q (q (q (q (w 0x33461c08401080a 0x334e1738baf05d1 0xad41708baf05cd 0x2ebe298809b045e) (w 0x120c16784571551 0x434271884b10b2 0x7f40e881d705da 0x9ec596878d082a)) (q (w 0x332441f85570136 0x1e9c1c081ab19a2 0x31425d7cbaf0f7e 0x17a430c4cc98202) (w 0x8bc5d7883719a6 0x5325d7c5310136 0xa8c5d74cd18202 0x2ebc2b2882c975f))) (q (q (w 0x33861df854e99bf 0x190a63ec68118f9 0x1b145844ce38c3a 0x2ebc2b3882c9613) (w 0x25340d1852899cb 0xba43df82ab0bd2 0x202462a810d05c2 0x2b7440b858717fe)) (q (w 0x162c2c48549077e 0x333c1538ccc97ff 0x9ec3d38bff15c6 0x2ebc4168ce50136) (w 0x10246318cdf106e 0xa9e1518401080a 0x10162948c5b0a4d 0x10262c58587045a)))) (q (q (q (w 0x20b42c4858b0a95 0x4741744bff975e 0x17a41da8cd90dc2 0x6ac41185290a56) (w 0x2ffc0e881fd0346 0x1e9c04d858704f6 0x2ebc41682a70546 0x272462a46e18b16)) (q (w 0x10242f48549077e 0x333c27e88231012 0xa8c56e88170dc2 0x185c41b82c10136) (w 0x16242c58baf105a 0x138c338883e8813 0x102227ec48709ae 0xefc27e440999ca))) (q (q (w 0x49440b8ce50a92 0x16242c682e1021a 0x2ebc416809b0b16 0x26e20487bf054e) (w 0x26c2153c0f10735 0x3c40a4440980b2 0xd4c1ba44fd823e 0x3e4076839a8dc3)) (q (w 0x23ea41bc189028a 0xad45cf49b18302 0x2e7e2b38cca9393 0x12325d7c4591881) (w 0x46434048cd919a 0x310615a82e697ff 0x1472666c18106f5 0x308a667c23d0482))))) (q (q (q (q (w 0xdd2611c5890b1a 0x39433a4cd98636 0xab41578a6499bf 0x339e26b898699cb) (w 0xdf2652cca500d5 0x1a9c35f4ce9847a 0x12c43214ceb8366 0xd243354ced8c3e)) (q (w 0x66a677c5890b1a 0x33bc13d837b02fa 0x31c2677c09b0faa 0x20243348cf189ae) (w 0x205c2c4858d19de 0x43460d4cef9846 0x306e227884b08d6 0x135c60d84c71011))) (q (q (w 0x21c2818521095e 0x205c6778771032a 0x8bc11682a91846 0x332c2bd88098136) (w 0xc4418d89d89837 0x1dc22c6c5870b1a 0x8bc598477185aa 0x8c660d809b0462)) (q (w 0x208a4ecca6503f9 0x163416581ab0ade 0x332c3d382b50f7e 0x17a4155809b0faa) (w 0x60c1be4b318462 0x26c3ea827b1837 0x1d4e59882a50ea6 0x17a43a9858d1271)))) (q (q (q (w 0x8c604d87d50462 0x81e028820703dd 0x16360f7805d1755 0x161c10482050a51) (w 0x82630382310b16 0x1dc22c5c6410649 0x208c59687bf1392 0x81c1f183a10762)) (q (w 0x205c0f7805d001e 0x1f54118822f0b1a 0x2e7c41687a70136 0x174404883e80bb) (w 0x1bfc1df8a3280bb 0x74402e82091046 0x20b41178231040e 0x2d540f7405d973e))) (q (q (w 0x1bfc1df8a330552 0x26c200822d0a1a 0x8c410381d1105a 0xe0402e822f173e) (w 0x26e072846a80bb 0x16242e4805d01a5 0x1874322405d8b0e 0x81e0728a6281a7)) (q (w 0x146a104c1ab0595 0xb2a116c51f16ea 0x9c574422f855a 0xe0618d85248463) (w 0x7fa200c67d0e41 0xa0c101458d8a72 0x3941684753834e 0x44406e81368ee3)))))))) (q (q (q (q (q (q (q (w 0x6b41d2851e8f4f 0x75c1e186fe8f7f 0x202626f83f88fab 0x173a40bc3110a49) (w 0x17602e85870b12 0x190a2c3c2f31445 0x1a022c4c61f092e 0x191230fc111022e)) (q (w 0xb2a411c621062e 0xe84463482d8a32 0xd441a686c2907f 0x2ba62278c049273) (w 0x11ca596c34913b5 0x10d41fc4b318062 0x2dd62668bdc96ab 0x14aa4b1c10712c5))) (q (q (w 0x28ca1eec3df07ba 0x60c1bb43df8116 0x2eae2ea853c973f 0x2f7612f82650a79) (w 0x22c2611c571039d 0x39c33c4ccb8c12 0x18c08b813699df 0x33d6025820099e7)) (q (w 0x1cf267bc3c70086 0x2e860be81831742 0x120467cc0491981 0x33ee05c844f1096) (w 0x33f642584330909 0x97c179823d0d85 0xdf410082030cfe 0x4bc098811706f6)))) (q (q (q (w 0x4cc67481b699ff 0x1212099c20103fa 0x33a630f86810786 0xf0c100803f18a9) (w 0xbd41ba4d0183ae 0x146a681c6cd05f6 0x1bf41d184690f0e 0x212c2428433093e)) (q (w 0x374071844f19fe 0x19e468185e10b0a 0x38c2278ce90cfe 0x34062828d0101ba) (w 0xdec1be82f30b15 0x1bfc097875303aa 0x2a7c42b8779185e 0x162e68083930fda))) (q (q (w 0x1d4e1d18ad708d1 0x894360c6c10bc1 0x18145d947798b0a 0x16d256bc8271052) (w 0x7cc50086ff086a 0x1c9c3988aa70f1a 0xd0c32b4d019572 0x30bc3fc84af0b1e)) (q (w 0x13645694c2f953e 0x16042d786c307f2 0x2a9c3c681f31402 0x33a433f87271a02) (w 0x30bc3ea827d0506 0x14143a980dd01c6 0x10e45004aa7889e 0x147c37e88ff03e6))))) (q (q (q (q (w 0x1b0c55a84670962 0x141413e8283089e 0x37407186790cfe 0x38c227800d0ef2) (w 0x1bfa617c50501ba 0x30bc1c983911676 0x14143ea8753154e 0x33f2553c2c1089e)) (q (w 0xbec37e8377025e 0x2ad418a85e10962 0x19fc33c86c30c42 0x2cee06e80e3089e) (w 0x2afa67ec5b50a79 0x2d5a47fc8ff0782 0x137c2408abf886a 0x1de447f86fc9a03))) (q (q (w 0x23fe227800d0cf2 0x1b4e369870f096d 0xf1a682c3f3096d 0x1bdc38984b707e6) (w 0x17c09b81170c3e 0x19d2683c3bf07ca 0x19d455382c10b16 0x12140318cf48b17)) (q (w 0xf1a553c61f0d02 0x33da67ac4850866 0x212c684c4850866 0x88c67f4d0b889e) (w 0x80433b86b103b6 0x1bdc6858131022e 0x374071844f154e 0x160c3bc4c3f987e)))) (q (q (q (w 0x31c408a8cf49a17 0x38c22786810dee 0x18c6454cf581ba 0x191267accf51a1b) (w 0x7fc2ea8511062a 0x342c0ed8b3b0d7e 0x19e433b800d0d62 0x38c2278131022e)) (q (w 0x144613e828301ba 0x13ea586c4b11619 0x1204257819109ae 0x33d41c98a9f0e8e) (w 0x1d1e2278c3f0512 0x14440068d0b19fd 0x374071844f022e 0x162c3a345118d06))) (q (q (w 0x31e41fc458b8cea 0x1d4c08a84850782 0x1e64227850519d2 0xb543d647478f4a) (w 0x164c3224b3b90de 0x33d60218c8a987f 0x212c242843318fa 0x38c2278747022a)) (q (w 0x162c33a879901ba 0x38c2198c7c8b17 0xbec366474781ba 0x80c12b81da9a1f) (w 0x132c5414d1183fe 0x12bc27f4d13897a 0x31fe2278c7e9a2b 0x23fc088813502fa)))))) (q (q (q (q (q (w 0x31c426b82c1177a 0x14143a987bf0faa 0x31e447f4d17889e 0x1efc3a98d1701ba) (w 0xb0422785050faa 0x1a0403181369a2f 0x1c1e34d198c3e 0x187c68c86ef090a)) (q (w 0x346627083f90da2 0x11b42098bbd0fa6 0x2b2268dc44f08d6 0x346c68c8aab0346) (w 0xe942358413177a 0x288a68ec44f08da 0x2744173883d0692 0x414079871903da))) (q (q (w 0x68c15a833505ae 0x160455588391056 0xe9468e8d1b1a32 0x11ac2368bbd0826) (w 0x12c0ff4d19889e 0x45c03184851a37 0x1ac40988d109a3b 0x34743a38677090a)) (q (w 0x4c606e80e3089e 0x178417a86cb1529 0x11a428c85130c92 0x325a365c497093e) (w 0x2a0c2e184490142 0x1d1427f84cb097a 0x146467187db02fe 0x68c06c84d708ce)))) (q (q (q (w 0x5f42278485077e 0x112602e81f90272 0x343c1798ab70c89 0x2a7436185b315fa) (w 0x11a264bc1a70c3a 0x5f42248d159a2a 0x187c55381f90272 0x1f4c07184d707f2)) (q (w 0x69c36586830fa2 0xb0468c80dd0262 0x2fb43ec84e1089e 0x346409881a301b2) (w 0x11266388d170b16 0x1c243948c97096d 0x1b3c36886f9154e 0x2bec26c84df07f2))) (q (q (w 0x374071844f08ce 0x146467146cb8262 0x4c422786cb08d2 0x68c56a46cb8d06) (w 0x34640988ad581b2 0x162c6388d170892 0x11b456a851e8263 0x4c41c883970f8e)) (q (w 0x1b2098c58b089e 0x10cc1fc868b02fe 0x4443d38485026a 0x29745d6803d11fe) (w 0x143416083350326 0x12bc5de858b0f2e 0x11b41d2846b0826 0x1e6463887a5089e))))) (q (q (q (q (w 0xb62224c5050262 0x29cc242468b866e 0x2eb408a86d1007a 0x64c2248a5d09c2) (w 0x2ef42578413066a 0x1434227846b08da 0x4c43cb87a50f32 0x572224cc710b16)) (q (w 0xb5c4f881931786 0x36402e850d066a 0x4c42c587970892 0x64c26684fe8263) (w 0x162e38484b68893 0x20a23d3c56f196d 0x18845da48ff951e 0x1b3c449872114e7))) (q (q (w 0x18843224a8f8962 0x80410d81da95ab 0x2bee6888c29036e 0x162a5d6c6b91a21) (w 0xf922c5c6cf151e 0x241c4108bc38ade 0xefc219805f00ce 0x104c08a8485026e)) (q (w 0x11b45de83a10722 0x31c4098844f08d6 0x29ce18a8a7297db 0x347264bc4cd0fb1) (w 0x1ab455386811852 0x340db8d1c9a2f 0x346610f8d0b0d52 0x21ba68fc2f50bc1)))) (q (q (q (w 0x1f6c3048d218686 0x5e2691c7cf0fb2 0x27c1a5837705ee 0x1782692c27d1622) (w 0x340c17985370c52 0x34941be837b0266 0x1a4433f8c7d0d56 0x322c546806300d2)) (q (w 0xfe42598d230302 0x215c68b84851a32 0x113c16080e301ba 0x10cc24b84e3095e) (w 0x2fb408a8c71090a 0x80a314c44f0262 0x1884190823d0472 0x33da68ccc050c96))) (q (q (w 0x1aa41e18d1d1852 0x1bdc36a86d90ce6 0x325c6914d279a2e 0x11a420a8d18992f) (w 0x17c5e14d19889e 0x349c64b8d191787 0xefc3e787d307f2 0xb0442b8d17090a)) (q (w 0x113c63c84690742 0x23fe47f8844992f 0x29942f08ab30e05 0x4cc68182f30a6e) (w 0x31e4692837d06f6 0x604546869100d2 0x1bac23483a907e2 0x31f433f86ab1a2e))))))) (q (q (q (q (q (q (w 0x38c227848500c6 0x322c160885701ba 0x4c431484e3192e 0x10cc5f680dd01c6) (w 0x31c42278115090a 0x64c1b083868c53 0x8021c3c829066a 0x22c264bc1ff1852)) (q (w 0x348e3048d19866a 0x18a406c84e3070e 0x18a60988c7117da 0x241a5f6c0231669) (w 0x121409b84330046 0x11b4209884b177a 0x1e6408a844f08d6 0x349e31481310f4a))) (q (q (w 0x1e841d08bc31915 0x45424283bf0262 0x2f0e3148797089e 0x1e641fc8cf50d01) (w 0x1e5c24284330f4a 0xd0c59d4cf5892e 0x12bc67a84b30f56 0x1e843048bc308d2)) (q (w 0x349c06e80e30262 0x1e5c22781151096 0x36468c4b3b8c52 0x4c43d086091a4e) (w 0xb42098c6291676 0x2de43e946298c82 0x1b6259dc57f0b0a 0x199a36cc323044e)))) (q (q (q (w 0x643b24bc38a72 0xb44120859899eb 0xfde1fb84b69a33 0x2d5c56884351125) (w 0xf044494d278726 0x4544bf81349a53 0x113c23584af09ae 0x34b639385989a57)) (q (w 0x1a02695cd2b18e1 0x1ec4686c3f91a1a 0x4e2697cc790f7a 0x14143a3806312fe) (w 0x12142198d2f0ea6 0x113c3e184cd022a 0x3943d880dd09ae 0x14446178cfe8e8f))) (q (q (w 0x1a0c06e80e5022e 0x30be33f86cc8a23 0x143c28c85e11a3a 0x127c2c48469156a) (w 0x10cc686844f092e 0x1d1c3418511090a 0x1ef43d880dd089e 0x113c63c451181ca)) (q (w 0xe242e283288e8f 0x9ec3e283610cde 0x33a455386cb0f76 0x1214219874707f2) (w 0x11243e18683022a 0x113c28887af0326 0x1ef43d880dd09ae 0x1942288c05d01ca))))) (q (q (q (q (w 0x138c3e2862b10ce 0x1ee43e18601099a 0xfe2365c0e50a22 0x136426f861d15d2) (w 0x1aac53281328e8f 0x19fc1e38d251566 0x18c03484b30d22 0x2bbc24283f9151a)) (q (w 0x138463c81811916 0x39468b86f7022a 0x1ebc365844f01ba 0x1ec463885110f7a) (w 0x4ce695813101ca 0x1b2e009801719e9 0xe24433c2450391 0x16f4188852d0026))) (q (q (w 0xe8420a86490ade 0xfe420684b308d2 0x186c31884e118f2 0x19b433785e30bd6) (w 0x1d1c3e2819306c2 0x135c3dc84490f86 0x113c06e85111a2e 0x4cc63887b10f7a)) (q (w 0x1740988d2b01ca 0x1ac429d8d108267 0x95c44986bb0872 0x4da1c4c1ff0406) (w 0x38c0338abb02de 0xb42099cc710266 0x2d52288c319035e 0x24e433286670932)))) (q (q (q (w 0x159c1f24aa78cfe 0x9946934b5580be 0x1e5a67acb571092 0x4cc3ca80e50cea) (w 0x12bc5fa4cff8262 0x113c3ca80e508d6 0x31c426b81330262 0x86c191413199fe)) (q (w 0x34364c4876099ff 0x1dc4f88b5f0e59 0xd0c015814502ca 0x1f640c680fb0c0a) (w 0x12c468689890f5e 0x212c08681310932 0x30fa015c50d095e 0xd246564b5f863a))) (q (q (w 0x113c240843505c2 0x2e408c868107f2 0x1204024810d0262 0x1b4a61fc3a5089e) (w 0xd4c6564d0d8172 0x30fa656cd0d086a 0xf1a61fc84b0826 0x1a0437880c715da)) (q (w 0x187421a83f90dfa 0x1eba68bc04916ae 0xac68b8c3f195a 0x11ac20981310172) (w 0x11b41d2884b0902 0x2fac3ba402b889e 0x1dfc5f5c75f0eee 0x30fe25781310962)))))) (q (q (q (q (q (w 0x2e45ffcbff07f1 0x23043354cad8092 0x16dc2a489250bd6 0xf0402e876d0ace) (w 0x212c0988777195a 0xe9424083bf0826 0x11ac236802b187e 0x174505402b889e)) (q (w 0x32b62b383e0987f 0x297268ec3a11066 0x12bc3bf4d25867e 0xae227846b0056) (w 0x1dd2693c5a118c5 0x34ae286875f0d16 0x52c07780770e65 0x65c3458b83028e))) (q (q (w 0x1a2e286884b021a 0x1a2c697c8c30a05 0x1a2e1b581311a56 0x1d7c695ca110eed) (w 0x3ec19a8a5c9a63 0x62c3e24a5d832e 0x12c468b8d3114ba 0x4c405c802b0d16)) (q (w 0x12bc240884b021a 0xe94286846b0826 0xae02e844f08da 0x1784063800d0ef1) (w 0xe9401585850b06 0x12423681310172 0x36425844f0902 0x31cc1e385350bc1)))) (q (q (q (w 0x12dc015c3f30932 0x1b8c37286ed0e1a 0x2e459a83a9018e 0x113c24080490826) (w 0x15bc2e9468b9096 0x80c13d87a68e1b 0x1dd434580230052 0x14e40ed468b8ed6)) (q (w 0xfe411f86b903fa 0xa0c18e84350c8a 0x33d45ab861d0436 0x2e4569868b0962) (w 0x113c24080490826 0x46459a468b9096 0x297602480b90ef3 0x167468bc4e918c5))) (q (q (w 0x15bc2e98c6709fe 0x9ec144873d0322 0x297401180290406 0x1204425868b0eee) (w 0x11ac2368413095e 0x3372345c76b089e 0x241c01180290b1a 0x1dd42588b57086a)) (q (w 0x104c25780b9181a 0x212c22784810092 0x1d84695876b0ebe 0x212c086875f0d16) (w 0x1a2e227846b08da 0x1de252ec0fb1179 0x2e43bcc0490826 0x113c240884b181b))))) (q (q (q (q (w 0x34c615a82ea9a57 0x34ce08687af03a2 0x1af40ed802b1a51 0x1bd435d86b10d7e) (w 0x34cc56982831622 0xa410181ff04ae 0x2e469580030046 0x113c24080490826)) (q (w 0x2e2c3dc402b9096 0xbaa694c7c30f8a 0x12642f08d2b8556 0x14dc5d681a09a67) (w 0x1c2c25b41a183fe 0x34341e08d110d62 0x43422781a11a66 0xa40ff81d10092))) (q (q (w 0x104c4258c0d0046 0x3222385c44f0902 0x1f6c30480fb056a 0x2eb602e87af0f9e) (w 0x12c444983150b15 0x303618a8ad48b17 0x1ac438b8a730d75 0xa0c2c583c11a22)) (q (w 0xa410181ff04ae 0x2eb43bc84130046 0xac3858049021a 0x1204235846d0172) (w 0x34345884b089e 0x14dc64b402b8262 0x126437585e10d5a 0x2cd448383a9018e)))) (q (q (q (w 0x2682385c0490826 0x34bc0cb838d1412 0x1c5e014820304f6 0x212c257810d0e16) (w 0x113c24083c106d6 0x178429a8c728e17 0x2fb448380c70932 0x104c1e0870b0046)) (q (w 0x212c22784810092 0x1abc3568afa8e17 0x1c5c1d486e30dd6 0x104c257810d06d6) (w 0x4645f646ad8092 0x104c38586ad0d5f 0x212c22784810092 0x34c461d87c48d5b))) (q (q (w 0x1a9408c86728e17 0x8040ff80291852 0x74435780490172 0x104c08680b90e16) (w 0x120405c86ad0092 0xf1a356c84b089e 0x241c37880290b1a 0x1245ab84350dfa)) (q (w 0x1636425844f0902 0xe1e1c380fb1a45 0x1741c3893d0f89 0x43405c858d070f) (w 0x1ab4258884b0826 0x2d5c1c3458d8262 0x16340118907086a 0x1a2c01586ad0962)))))))))) (q (q (q (w 0x104c08681310172 0x113c240846b08da 0x242a015c00d1096 0x20e4322838781f6) (w 0x12bc568883d1716 0xaac304857f08d6 0x161422785830bc2 0xac3b787bd1042)) (q (w 0x2a9a006c131001a 0x754449402b8d02 0x1744fe458d8782 0x1ab60f6854c8d17) (w 0xba41ad835f0465 0x9410146af80ba 0xd4c5e1470b803e 0xa0c35f86b31a22))) (w 0x9438581ff04fa 0x1c5e6608049003e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,11812348037),(6,3407744426338527382975780057587732),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(21,1416241615450584450150274533054819426436694020),(26,108313439240333),(46,235),(75,66498963782546636447826053),(76,923341289315106970),(77,414377900465627161),(92,548888),(105,69827377856572),(117,25389877416323669033009156),(152,6198651001501764984857),(153,50779349004302458756079641),(167,3357577669831729274895),(177,136905640345652),(197,140203437596825),(199,12953550993),(205,1745056),(206,222108194734179),(207,218259904036963),(208,257521754969624567618824372230),(216,454892702778163205),(217,10773132750418941878276),(218,10773348923201055662084),(219,10773348927599370608644),(236,1324083581899038726),(237,1324114368627269638),(259,382843355748802585),(260,454896551270432809),(261,118208238657671),(262,2576175541549621358745259415650348),(275,1806001728584532012),(278,722988418740655753939327975428),(279,32989308690468),(280,25389988159855548839403526),(294,810740302977540228),(320,4362461201),(330,128655813984433),(339,7859209275848755560580),(345,1842004136921817106),(361,139103791849648),(362,69824827367449),(363,103366241058964),(364,9335079442970970595496),(368,12752167062),(402,37480611392548597437677612),(403,1053948428361834670),(404,128655814009006),(412,9335178529859219923118),(419,9298023808193998979227),(430,1148546560793501868),(433,69825297276990),(447,13745371881480),(448,572025876515299353),(449,8560081978854747472005),(451,1098977826827345981),(452,79328117714731251028505786785693058710411083075616774),(455,80273342496835),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(467,1459212463857246212),(468,1459221259950268420),(478,1026937276964839556),(482,1468220762757849094),(483,1468229558850871302),(491,999917328668999815),(493,1035945575865442438),(494,1062975419496824969),(495,13288939673),(507,1567320847227265100),(508,15053020595190753755202),(510,112709740839044),(512,1643872141999194156),(513,113809252466820),(514,604186074354943536044875022504),(515,120406322233476),(516,91819959591047),(517,213861857525859),(527,139101979844796),(528,13825794191),(539,38387453479846891496267846),(541,106115624304809),(542,125908847091925),(546,122607224676495),(548,16980361409),(552,50583642480708),(569,120960574849172),(573,1130537661654278292),(584,122060220711065),(594,9003029042996780351666),(615,140204712829133),(638,968391028141875336),(643,5704802357),(645,15436906723),(648,454899300049461268),(656,14899421329),(658,69823350931481),(661,1062977070777794724),(663,1071984270166614182),(674,129757875667111),(675,131404995559591),(690,2040039),(694,2040037),(702,2039977),(707,572025879535263803),(708,68726725271643),(709,170158797759884624772029103481517764886572),(710,144296839210555928168030771995941166981159),(714,1639378441399468108),(715,1639370194458083372),(716,1639378441399271468),(723,76473561146694288360972484),(725,1135037413527748780),(729,1648378493358686254),(730,1648386740299874350),(739,1144045712428351662),(764,139104663568468),(765,1148546562739552428),(766,2040021),(776,139100369068205),(778,16712007909),(780,2040052),(783,15089828501747556081668),(787,1044928033289609351),(788,4612176961917619044372),(795,1144052860663316666),(811,139104060407996),(813,382838957635182617),(825,1751936540138848260),(826,47833118089236),(827,1769950938648330244),(828,1787965337157812228),(829,414377898519330836),(830,1751958533056086060),(831,1823994134176776196),(832,1842008532686258180),(833,563007134804648013),(836,3252489),(837,1139548706582134934),(839,3350797),(841,3318031),(843,3252501),(845,3318037),(847,3350811),(849,3350817),(851,3252517),(852,3285285),(854,1044962122311188615),(855,106114818867350),(857,3252519),(858,3285287),(860,3350823),(861,1769972931565568044),(862,1787960941393371154),(863,1783483730447679532),(864,120897083408414749952999442),(865,1819512527466643500),(866,1842030525603495980),(869,8634058124478226268212),(870,1819486138784964626),(871,14352044320389790793794),(872,14499618272979467206722),(873,37480611536681379444654146),(876,37480611406061045989883948),(877,3350845),(880,69823350931504),(882,3252549),(883,3285317),(884,3318085),(886,3187015),(888,3252551),(889,3285319),(890,3318087),(892,14942340130748496445506),(893,815235655193903188),(894,14610298737421724516418),(895,544992186539229222),(896,1053969319149797526),(897,15053110685878018850874),(901,468400752277233669),(902,15839568048),(904,3318109),(906,109411541114962),(907,95042366073918656876901440771385743874382206077149190),(908,80273342496875),(909,756685010740740136),(910,1026900988382969956),(913,954843394345042004),(918,864771401797632064),(921,1134987379439861884),(922,1143994578694602878),(923,963850593599782998),(924,1035908187637710950),(925,684627416702812184),(927,139102651064468),(931,1010197460063806521014512951362),(932,3984965149811403989012),(937,3837377684775725842509),(941,544996034964398118),(945,544992186538844167),(946,810728206269186100),(952,382838957232390169),(957,15369412781),(958,139103590383803),(959,1802393),(960,140204712829076),(961,127005338443912),(962,112710277824657),(963,15053034108739421585474),(964,127006881996969),(965,12752216230),(966,544994935452770340),(967,118208238657684),(968,68726255427661),(969,129757942767785),(973,15503401095),(979,16980418736),(985,864775251229179968),(991,3837377684775725506565),(996,3984965149812410720297),(1002,4464575992130506661895),(1007,3837377668281373466665),(1009,139102516314246),(1011,2150098844208105591415719610859524),(1013,2150098844208105591415721020260358),(1015,1148556459015700687),(1016,127558718496904),(1017,15369674888),(1019,1116972980930379896),(1021,1117012568181407864),(1023,15369044101),(1028,1010197459362780703868869771330),(1035,103912372183065),(1041,68726724976693),(1046,4021845109568224796722),(1051,7342493274552493211782),(1053,382835107062530056),(1055,108307734503444),(1059,103366241099909),(1060,69827377741886),(1061,51682885672982),(1062,779213455983067284),(1063,1040456870329131143),(1064,1148536116574019782),(1065,9408979018055673413782),(1066,140203706269907),(1067,5839020054),(1068,51682885394454),(1069,108312164229252),(1070,1148557009039884501),(1071,50583374045204),(1072,69827377725500),(1073,14430101654),(1074,117112082702469),(1075,810745250981388420),(1076,1067469668241670228),(1077,134702322122872),(1078,495453140528439366),(1079,1148557009576755388),(1080,990909030104211609),(1081,51682885673030),(1082,13540387581146570522690),(1083,1148557007965823149),(1084,9335151507164830122180),(1085,9335151507164830122197),(1086,127008023134358),(1087,2072825),(1088,572017632124526614),(1089,846776247359185044),(1090,134154714497229),(1091,1148557009576886460),(1092,249),(1093,1053948428160475305),(1094,14295867540),(1095,106115489931424),(1096,139103590645948),(1097,262470492037476332793191841836),(1098,1148549312323993772),(1099,97867877499015),(1100,1098995419684708499),(1101,1148547662922252463),(1102,1139548159443738805),(1103,134704604430486),(1104,140200686010518),(1105,8560185559446818193543),(1106,1116976830361927800),(1107,16980336821),(1108,76473561155696537263022254),(1109,105007722922016),(1110,84122639433780),(1111,139102516822164),(1112,134153036538004),(1113,9335178535360133562461),(1114,1053947328648847525),(1115,16980222140),(1116,14295867539),(1117,10268885013),(1118,16980025492),(1119,104465350074518),(1120,140203437580460),(1121,810736453880905780),(1122,139102985756733),(1123,47834460618772),(1124,84122707067016),(1125,139104194724069),(1126,122060220448918),(1127,139102919516314),(1128,46733808001044),(1129,69821960097858387293913112),(1130,16980590773),(1131,1144045712428294318),(1132,130857454641349),(1133,128656216727712),(1134,140200685936800),(1135,139103791587497),(1136,1067410293070250020),(1137,1143998428126150782),(1138,1044941227764793480),(1139,1053959422941216942),(1140,720660063086346385),(1141,121508719468666),(1142,10738671749),(1143,2072729),(1144,9003029041897000100018),(1145,127557644689544),(1146,45633759518740),(1147,274854729019115366590001463342),(1148,743151116342337574),(1149,69823350833184),(1150,140204713033950),(1151,1144013819611152484),(1152,1393962650317358500624415881583126218140696582),(1153,1139539361270243502),(1154,69827377741889),(1155,262473514794756239832709087236),(1156,563007134804353069),(1157,1098977826827305021),(1158,923325894273122440),(1159,139103925936302),(1160,3837386693623106936873),(1161,604186074354943536038968729682),(1162,3837377660034230853670),(1163,9408893424369824768150),(1164,122604070346817),(1165,9335151503865624019122),(1166,16712007861),(1167,563017029805154357),(1168,572025878327337013),(1169,15705055392),(1170,15973810349),(1171,9298230998519359766732),(1172,140204578291884),(1173,562985691106377760),(1174,1067421839351357493),(1175,130300517498972),(1176,106115489980583),(1177,563017029805252677),(1178,1044962122311188649),(1179,134153036538020),(1180,14905541226988472623148),(1181,8634116660276118233255),(1183,4612100396326712680473),(1184,4612172464368527114300),(1185,128655545508014),(1186,864795044452089920),(1187,382843355278901268),(1188,1098981675319574661),(1189,1098977826827509908),(1190,382835108740366361),(1191,9335097462319832473764),(1192,69825297104947),(1193,8117526758670581694612),(1194,1126004373065261210),(1195,81915763957782),(1196,140204713033918),(1197,88516524711956),(1198,238708374114467845),(1199,792728652911616142),(1200,68725651243059),(1201,125908847075461),(1202,1040437078246555688),(1203,84122371473541),(1204,139095536541757),(1205,139102516641940),(1206,87971199107093),(1207,81919790981202),(1208,562985691106394148),(1209,122060220833942),(1210,53199193175658590463164552),(1211,12752142375),(1212,92919471218836),(1213,761196308224721044),(1214,292766963879641105),(1215,14899970081),(1216,14898929697),(1217,120960573808661),(1218,1098996520874180756),(1219,69827176415297),(1220,69827176357953),(1221,130857454837965),(1222,136901815607460),(1223,4058752127208035762198),(1224,139103925969056),(1225,139650863194285),(1226,117657945956485),(1227,1031423831812808851),(1228,15503941847),(1229,14430027923),(1230,1117010915222388856),(1231,140204511518913),(1233,128655814000800),(1234,9003038032051945513128),(1235,13356122247),(1236,314470321470415540720478142508),(1237,1818717),(1238,127008962699430),(1239,8486470663286946070681),(1240,69823350833177),(1241,9002826357370088792197),(1242,128655813902496),(1243,128655813943456),(1244,16980222112),(1245,14430101664),(1246,1040455769877504071),(1247,105011884302430),(1248,1144052858179518559),(1249,87971199107205),(1250,103366241058969),(1251,1035953266741813289),(1252,8412674663849263308932),(1253,16980287669),(1254,127006345150639),(1255,896273507364388902),(1256,140200686010534),(1257,103366240837765),(1258,1044962122310475847),(1259,139105000005820),(1260,144297005627674727207321776929832091926532),(1261,69827377684542),(1262,1044962122310688903),(1263,122601385639958),(1264,9408911461310067622054),(1265,140204511650014),(1266,87971199090823),(1267,15973785776),(1268,140202162569366),(1269,1148557009576632508),(1270,127005539614855),(1271,9372080980673323565141),(1272,125355601207437),(1273,1144019871287713966),(1274,9408965481964265341062),(1275,1031423832416747653),(1276,16040476847),(1277,12148138134),(1279,13154451527),(1280,495453140528439334),(1281,9372044973318794821780),(1282,140202162667670),(1283,11946737727),(1285,1148546559988039830),(1286,8486529173794392449040),(1287,69827377684545),(1288,140200686035094),(1289,1148546563343655089),(1290,8117526753722108256404),(1291,2039989),(1292,15503769736),(1293,53803692947423357519888519),(1294,1139539361538744494),(1295,1071984270167023814),(1296,9002970490149545255045),(1297,69827377872958),(1298,15503261831),(1299,140202632265900),(1300,1148546562806874247),(1301,9335178535360200933549),(1302,1139516820744937641),(1303,1148546559786713238),(1304,69823350931488),(1305,13288939656),(1306,17282012711237326575327518455906025508),(1307,1148547662922703024),(1308,14942340133497879494722),(1309,1044919236324032644),(1310,117110136447109),(1311,1098977826223325317),(1312,1139510222869700741),(1313,950352440175247492),(1314,17114562767),(1315,959382732328190084),(1316,1148546563343458440),(1317,1148544910586355878),(1318,756688860172288040),(1319,810732055700734004),(1320,140203236540585),(1321,106114684674208),(1322,9003002017000365129797),(1323,131400163344446),(1324,9261305965378909757502),(1325,103908211294240),(1326,16980025497),(1327,4612172464368527310884),(1328,262468981064678267941168398340),(1329,382843355748802580),(1330,2150190453584585897409895756611588),(1331,140204712902846),(1332,869298093987987519),(1333,38387453542906633537437732),(1334,7822234720708013883476),(1335,138003139313814),(1336,140204510666847),(1338,127008022667411),(1339,46731391868947),(1340,4501496501875354673202),(1341,1139544860908814523),(1342,468430992672219143),(1343,1098999269653364917),(1344,139102516822221),(1345,981897982156210240),(1346,1144034165945630846),(1347,96767761850501),(1348,121501739794452),(1349,69827176415291),(1350,14647097636780345917465),(1351,170158797759884624772029103481517429342252),(1352,9371914346387263750270),(1353,16912310332),(1354,14314961665113761153068),(1355,8389484636),(1356,97926090784100853938855945),(1357,68725651243067),(1358,69827176046639),(1359,6174711875),(1360,69825296998447),(1361,1098981675319459988),(1362,3984965149810598518789),(1364,3099395315889445421062),(1365,58830852235300),(1366,140202632290485),(1367,468430990793400358),(1368,1135025313731870844),(1369,563000535318634528),(1370,68725651284027),(1371,37782953708079925550268453),(1372,468430992873758767),(1373,382828510462550021),(1374,486445941273698340),(1375,572025878461669447),(1376,139101174407316),(1377,140203303690416),(1378,486445941273698372),(1379,1182067456647239044499895981469228862462279684),(1380,139101174407332),(1381,468429892825489444),(1382,9335043396581295685780),(1383,37480722140567033904218156),(1384,8523702366),(1385,69825297129531),(1386,68726724984891),(1387,1026920229299519588),(1388,140203236507838),(1389,134702322122836),(1390,1071984270166999255),(1391,140203236540631),(1392,468430992873545735),(1393,1026940575633997924),(1394,572025876515348512),(1395,120960709206197),(1396,563017029469773901),(1397,108312969494662),(1398,549495786166698034),(1399,68723839295520),(1400,3837377657284981891077),(1401,127008023158934),(1402,562985690770808864),(1403,1148545463832068262),(1404,122604070346814),(1406,69826370846779),(1407,17114833103),(1408,140204712566957),(1409,104465551245351),(1410,8634058129426028748932),(1411,269902968788186869195566759980),(1412,33551602663459632861003820),(1413,8634058124478226407589),(1414,68725584339004),(1415,140203236540582),(1416,14905446628855839596585),(1417,127558852821167),(1418,134154714316981),(1419,14295769269),(1420,981902380337037398),(1421,140203236507863),(1422,14430126215),(1423,1148557008905683125),(1424,752158315127275528),(1425,17114652848),(1426,626471412987520100096592625852),(1427,127558852731016),(1428,15503909000),(1429,103908211408928),(1430,105011884302423),(1431,140204176105679),(1432,990909025943101573),(1433,3837386660635610390535),(1434,30225949706249592599789572),(1435,9224471041622993944754),(1436,127558852665510),(1437,105561505751093),(1438,8486304010308852826246),(1439,4949472500775113761823840770670740),(1440,788217905452007564),(1441,959376134184804486),(1442,127008492937366),(1443,15570878597),(1444,1044960472104272070),(1445,9002970490152766840979),(1446,108864805724295),(1447,112713230516357),(1448,14899929223),(1449,1040453574142902404),(1450,127006882168841),(1451,69827377872990),(1452,47833453633555),(1453,8117490733720645304465),(1454,9408979022453182972082),(1455,563017030409134125),(1456,4021863141561068068946),(1457,3837386693622905561120),(1458,14227832899),(1459,1468220762757849127),(1460,269901155104287026273338302525),(1461,906210193757602915668940144678),(1462,1044928033423687729),(1463,9335097462319832539309),(1464,292766964148019217),(1465,140204712976574),(1466,16980476097),(1467,454914145603756037),(1468,563017030878896181),(1469,119859250946199),(1470,1747456585514975276),(1471,54710092164230799651012648),(1472,87971199082632),(1473,99516540985477),(1474,122604070322238),(1475,122601385640006),(1476,139102516707476),(1477,140204712960220),(1478,139105000005852),(1479,121504558719036),(1480,127558718431408),(1481,97866803740807),(1482,122060220809369),(1483,139102986404013),(1484,815239503753126021),(1485,118210788901017),(1486,139102986346669),(1487,35738289143825),(1488,53199119321115101705281560),(1489,959370086871089300),(1490,9003056068993060610221),(1491,9003074085041173471396),(1492,116004785676310),(1493,554003234286264358),(1494,58034084720797975558225972),(1495,139102651064516),(1496,8560104498502420471974),(1497,1148557009576820836),(1498,110016861820443817507520556),(1499,1035925232349929606),(1500,139104060350652),(1501,125906229543045),(1502,52232909922324),(1503,140202162200721),(1504,1324083581899038729),(1506,792717656788680840),(1507,125906229428372),(1508,14765695109),(1509,2398355985747239239697),(1510,15369183365),(1511,423386199231766547),(1512,1071984270166999247),(1513,1148545463832297679),(1514,544991084745760809),(1515,17114456254),(1516,1802433),(1517,70126147096801536703266948),(1518,468430992672546863),(1519,92919001432212),(1520,92919471218838),(1521,1745089),(1522,127558852731013),(1523,8560140525649903517832),(1524,9335097461769137340592),(1525,684616420914790424),(1526,30225949706249592599814150),(1527,9371702663459204046949),(1528,106113140965524),(1529,292768063391268881),(1530,14899970241),(1531,117111747281044),(1532,118207768764551),(1533,35735805804552),(1534,122060220809351),(1535,2150158273491163044391430826016772),(1536,130857454346385),(1537,1802335),(1538,563017029335531597),(1539,17114521760),(1540,1044962118485704840),(1541,35738289143833),(1542,68726725025851),(1543,1139516820744904864),(1544,125908847075476),(1545,968373436022988947),(1546,17114562775),(1547,1098999269652856979),(1548,130857722962095),(1549,35738154827793),(1550,125908376821907),(1551,69827377520690),(1552,1139544861982818515),(1553,8596993480850920480900),(1554,19949194593122984313012228),(1555,923334691372802184),(1557,1062977070777794597),(1558,1062977069301235887),(1559,19949416080169151068422148),(1560,97867676172351),(1561,9003056068993060544676),(1562,122060489285782),(1563,1044961020786090148),(1564,47834259308569),(1566,125906229469332),(1567,140199880654998),(1568,12752167078),(1569,140204713017557),(1570,127005539770518),(1571,959366238378950809),(1572,1040424433796546693),(1573,1067480670338187462),(1574,981901280825409620),(1575,968373436425642131),(1576,106113140949128),(1577,1044931881915957401),(1578,47834460635158),(1579,1076487869727162564),(1580,14899847328),(1581,887308094182588581),(1582,88859885128367218314510342),(1583,127008962560169),(1584,1116976830227726456),(1585,981897982155882520),(1586,1148557009174216876),(1587,140202498187424),(1588,76473782561669116780339374),(1589,792726454291046533),(1590,563017029805056045),(1591,69824827506713),(1592,51682885672985),(1593,69826371084375),(1594,69826371051545),(1595,127006345150633),(1596,50033618206745),(1597,1031423832416788613),(1598,30830486412040401280090116),(1599,999887084045639700),(1600,105007723020320),(1601,118211594469529),(1602,2576128491667288936085707345477676),(1603,118209446748295),(1605,47833118089224),(1606,140202162569369),(1607,83019436843090),(1608,103912372183072),(1609,262463237744553761983627837444),(1610,5476483349289677751891024563798022),(1611,722988418703555085364703068164),(1612,1071984270166507670),(1613,5071132296680644998482068432421015),(1614,8560104494653659848837),(1615,901257829137551587253078556713),(1616,9335183033457907671190),(1617,130857454379173),(1618,19948161548430509430849540),(1619,19948751844240868136501252),(1620,2028404386586195586886435954900998),(1621,32038674249289998237229062),(1622,15503769796),(1623,139104194724045),(1624,262470492037476332790507159556),(1625,9408843900169233825816),(1626,14899929235),(1627,139103792046256),(1628,454892702778335252),(1629,1044931881915957381),(1630,32039965719555534293139522),(1631,14647012045846229434372),(1632,19949194593124084025966596),(1633,1648378493358686257),(1634,9408965508356302946476),(1635,120960574496901),(1636,959372833770766469),(1637,125906699329684),(1638,35738289045529),(1639,468429893160902701),(1640,959354691828908165),(1641,1035932379846656168),(1642,1463728156904374316),(1643,1071983720276967590),(1644,562985691710398512),(1645,118209446723737),(1646,262474119257666047147430658054),(1647,391859901187923993),(1648,1071984270166507591),(1649,69827377856604),(1650,2150190453584401461496005454520324),(1651,122604070322241),(1652,1012666085185398941849200246788),(1653,262460819671553603842240454660),(1654,68726725238869),(1655,119989023840511190087385094),(1656,122601385664537),(1657,391835709247488007),(1658,314474552378742798596153229356),(1659,98531291680769657035685929),(1660,21460868502577773818322948),(1661,28412966877247168307175428),(1662,906210193757602914019672703014),(1663,11658900736126696767535),(1664,572025877991931983),(1665,14905261974123822055442),(1666,1567320846287626316),(1667,2587153245010321270902411353593928873691742212),(1668,6612323053149729590709282486427670),(1669,1801498680323637266),(1670,37480611536681379444654104),(1671,1819488887564034066),(1672,88859885123832280323784710),(1673,121509860868160),(1674,999887083911397444),(1675,9408843893572164059160),(1676,110016824868395679249367060),(1677,3837242545447534395399),(1678,1144023165459808325),(1679,549493036112388155),(1680,1148557009576755381),(1681,125907034874004),(1682,68916889100672946746425492),(1683,9335119974269313024024),(1684,8117378109642684268596),(1685,11141300275),(1686,1837536825003573292),(1688,12148064406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755261,get4 s2755261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac00f80251641 0x212c08682b519f6 0x16142c185e08ef3 0x26862b38af6927b) (w 0x27f600681310ef1 0x27f2504ca5d0eed 0x2fc43ba49fd8582 0x2a9e13f86be94e7)) (q (w 0x2bee2bf8ce31071 0x11a4240802719f1 0x2c8605c844f1096 0x2f0e0d2831905a1) (w 0xb44101836d12a1 0x2fc60118029059e 0x30a618888910ed5 0xabc16782cd0356))) (q (q (w 0x104c5e18bf10056 0x120402480b908da 0x1d7c3b7884b089e 0x98c35f4c3b895e) (w 0x199c164831903fa 0x19fc588835306ea 0x2e407380df0cf2 0x322461d846a9913)) (q (w 0x212c22784810092 0x30ee569875f0ede 0x2f0c2098bf10055 0x30ec3b0402b88da) (w 0x1c5a5f8c9fd0262 0x1ebc56980490172 0x27f4098800d0f7a 0x1c5e425844f0902)))) (q (q (q (w 0x30ee0d2823905a1 0x1afa545c6251515 0xfe2550cc3b1542 0x199c33284350c46) (w 0x17746678bec99f3 0x69416782d10406 0x2a8467c83570d7e 0x11ac23684131516)) (q (w 0x120402486810cf2 0x2a8605c884b089e 0x199c31184350da5 0x1ba41d44d2f8cca) (w 0x2fc2699cd2f1272 0x4340a34bf191de 0x34d642580d90ebe 0x34d269bc56f07c1))) (q (q (w 0x4c4006875f1186 0x2fc41b58d3593fa 0x6ac68c87489a73 0x1bac39383a91a33) (w 0x120402480b90d02 0x11b420986391096 0xb4269dc44f08d6 0x34ec0d483a51852)) (q (w 0x12bc236884b0232 0x3442614c44f08d6 0x6ac3c6876d16aa 0x1dac0d585230742) (w 0x1ac4266833d1122 0x2e406f80e70cee 0x4c46148b750b1e 0x113c2408049077e))))) (q (q (q (q (w 0x1744d145239096 0x1f244b487de9347 0x1744c8496988d2 0x2c46524991832e) (w 0x2fc44c8852296ab 0x65c4b645239a72 0x4c4006875f0e2e 0x1c5e425810d13fa)) (q (w 0x104c2408d330fb1 0x2b44227846b08da 0x12c418b8cf492db 0x2a8415782cd12da) (w 0x2e40d481ab034a 0x11ac23684130902 0x33d24b6cad1089e 0xac3ec84b1063e))) (q (q (w 0xb3c16882af055a 0x12405c8ad112da 0x11b4209884b0902 0x212a015c44f08d6) (w 0x2d5c41c496d8232 0x2d5c19149fd8b02 0x1acc36a8d110a72 0x95c61d86bf0cfa)) (q (w 0xb440ff8203055a 0x1240d48023059e 0x113c236884b0902 0x14e44b68aa08a73) (w 0xae4fe802b06d6 0x10d437e84b10941 0x21245ab8c0502ea 0x32243ec81758c3a)))) (q (q (q (w 0x37c33c89fd1516 0x128605c804901ce 0x19e4250817514e5 0xac06c80e701be) (w 0x1204024810d0172 0x1c5c4fe884b089e 0x1d7a015c1310a46 0x10d437c41759582)) (q (w 0x17644a886611a1e 0x1acc68844a195a2 0x148e0ff86bf0b1a 0x14e631282f30cc9) (w 0x18962af85b7143d 0x2e40d481ab1669 0x25b602487178826 0x2c441408ca50405))) (q (q (w 0x2e433c867f0d7e 0x126c64a49fd8092 0xdc4291869307e6 0x95c588828906da) (w 0x27f401181ff0406 0x25b416782d1055a 0x12420980b91786 0x333c320859887e7)) (q (w 0x1a043938b350e92 0x124235846d0826 0xb44425844f0902 0xc8a349c2cf0bba) (w 0x19f429186d50962 0x7fc1018c3b04ae 0xb4415686930046 0x2e41f98717059e)))))) (q (q (q (q (q (w 0x124235846d0826 0xfce425844f0902 0x12dc38786e70751 0x1be40ce46938826) (w 0x1b8c1e0840a8dab 0x18fc2f083a9120e 0x2c2205c4130d26 0x1a4e100806b0896)) (q (w 0xfce425811907e5 0x2e2c549831b1071 0xaac41088a10fa6 0x15fc41e893d0e92) (w 0x43423584af07e6 0x4c4227800d1096 0x60c1b9400d8056 0x1afc100834f194a))) (q (q (w 0x2e433f86791622 0xdcc1a5830086e7 0x126c2f0819d0a6e 0x37c33f844f0932) (w 0x6940d580e70172 0xdca1f9c2c9058e 0x1daa1b9c0b914ca 0x1dfc3bb46e78efe)) (q (w 0xfda373c6e71716 0x17463243f787e2 0x1c5e02e88c08e1f 0x230625984b10df9) (w 0x1f4a142c285154d 0x1743b7883d0316 0x166c2b7852a92db 0x2c44121837294e7)))) (q (q (q (w 0x2e433f82ad058a 0x1dac0c587ce9543 0x34ac1654aa780ba 0x7f40e8884b021a) (w 0x95c65281fe97e3 0x2e433c86bf050a 0x8be18b822e9853 0x88417c8aed03b5)) (q (w 0xd2c1a786be95db 0x319669b87ce9877 0x76a644ccad0fa1 0x2c440fe8375069e) (w 0xc0267ac2ad058a 0x31f4687c5b51756 0x7cc13e8b1102ce 0x12dc1ba837707da))) (q (q (w 0xb1c16483f31876 0x39c33f8679034a 0x1c4c1fb87310186 0xfce02480b9000a) (w 0xdf2682c3ed1a09 0x14dc0c185e1058a 0x2e410181fd194a 0xc4c15683009a57)) (q (w 0x34ac1418b111876 0x19fc33c84990936 0x2c444ec4d338172 0x2a8416583190626) (w 0x34cc25b841b0832 0x341463e83f70cfe 0x1c4c22783f30172 0x30c02480e7000a))))) (q (q (q (q (w 0x2b5458843f38172 0x2a4c61d859706ea 0x33d416543f78c72 0xfe41e083f7034a) (w 0xc6c58684b31526 0x19fc33c83f30c72 0x19dc35880050e4e 0x2e4061804901ce)) (q (w 0xc6c18c859887e7 0x6ac3e487df1596 0x14393846707e6 0x343a1f9c0b90092) (w 0xddc11081f302ce 0xb2461d837306ea 0x30c33c81a5058e 0xc4c4fe43738172))) (q (q (w 0x2a8416583f78632 0x105420b8c7d06e6 0x39c59a83ed07e2 0x2e400287310186) (w 0x2c4469543738092 0xb2c2ec82ad19ea 0xdcc0d58aab07ee 0x19fc22783f308d2)) (q (w 0x12407386770d62 0x5ea1b9c0b90186 0x5ea1f8c25f04c2 0xfc40fe825b04b2) (w 0xfcc1ac8c9487e7 0x1a4c0b6826887e7 0x1a1c1008ca5013a 0x5ea1fbc0b90cee)))) (q (q (q (w 0xa1412d8259030e 0x1a8435f83f704b7 0x2e433c868d011e 0x112c056828c87ef) (w 0xc040b6869303f2 0x14d41fb8221029e 0x126424d85e10a6e 0x1b2434684b7011e)) (q (w 0x31f433b86870cf2 0x53e05c80491a0a 0x274134816d0161 0x27605c8201194a) (w 0x5442f0853504b6 0x1a743818a650d7e 0x2e402486790d42 0x59c5aa820084b7))) (q (q (w 0x1784180853702e6 0x2ba134c0490172 0x27a057c18702d6 0x7d4057817b0166) (w 0x9a42ea82ff0a7a 0x31f433c86a10d22 0x27e11080b90092 0x178465285370401)) (q (w 0x5b40bb82fd0162 0x12463e85b5013e 0x33f204fc2210172 0x59c18040b38442) (w 0x5cc180416782da 0xa340b380ad02ee 0x7cc0fc80b30baa 0x27e12d8221013e))))))) (q (q (q (q (q (q (w 0x53c1f7841b0822 0x1c1c0d282c70592 0x31f433c86c90e62 0x2e402487131a0a) (w 0x30a40fe40ad8186 0x90a059c0b914ca 0x2a6054814f8b2a 0x2a40bd80a5029d)) (q (w 0x29605c8203194a 0x2a6142818707e5 0x2cc10d8359014a 0x1a4436e82ad058a) (w 0x31f44b686790d42 0xbcc0bd40a58172 0x7f405580a7050a 0x17840d08537194a))) (q (q (w 0x126424d80a50596 0x31f44b68679096e 0x90a052c0b91a0a 0xb140a880b30152) (w 0x1a7434886dd055a 0x25b405c86790d42 0x178429b81fc8153 0x53e19187030472)) (q (w 0x29e05580a702f5 0x68429b8ca503fa 0xbe417982f70bc2 0x2a4165814f0157) (w 0x2941f7841b0832 0x1c4c6828c7d015a 0x30c33c86d70e4e 0x2964b680b90092)))) (q (q (q (w 0x2740fa80af07e1 0x27605c86790d42 0xa1412c8187158d 0x18840a886bf013a) (w 0x694163808f0bc2 0x19e4350869d0d1a 0x140a04ec0b90186 0x7f40ed83f102fa)) (q (w 0x19e434e8151050a 0x1ac46888ca512da 0x113c24080490cee 0x27411780b91096) (w 0x10b421a83c1033a 0x29425984b11182 0x19fc33c8005095e 0x12405c80c301ce))) (q (q (w 0x113c240837312da 0x192c04f409d9096 0x1cc40d282c70592 0x12463e86790d92) (w 0x53a04fc0c30172 0x19e436b80b3063e 0x2a416580ab0172 0x105420b8c7d013e)) (q (w 0x2cd41f683ef081e 0x39c002809d08d2 0x25b405c80c30092 0x212c227848106e6) (w 0x31f43208d04813b 0x119c3e489110fbe 0x27e002871301ce 0x7f45f88cff03b5))))) (q (q (q (q (w 0x1b5c6888ca5050a 0x1ac41b9896d0356 0x27407386790cee 0x30c24080490056) (w 0x4c405c800d1096 0x8ec5f840a5889e 0x6ac3c680b30482 0x274073837312da)) (q (w 0x30c24080490056 0x113c098800d1096 0xb1431e85e08153 0x297c142850f17e2) (w 0x2a468880a5194a 0x25b404f84690356 0x19e433b86b106e6 0x124015809d01ce))) (q (q (w 0x3442580c30902 0x27e22781310172 0x24540ff80a71949 0xb2c57682f305ee) (w 0x2740d5809f055a 0x2e407386770d62 0x34061802b0262 0x212c22784810092)) (q (w 0x2760ca88e88057 0xa243bc875f0e86 0x3640988cfb0e16 0xac425800d021a) (w 0x340158d34801b 0x11b42098b34801b 0xbe4381402b88d6 0x1054325409f8932)))) (q (q (q (w 0x1f645c587ce814b 0x1a043938d18814f 0x13fa054c3a5055e 0x2ae3b584cd031a) (w 0x289c47e83031129 0x18ac4eb8a730496 0x63428040ad80ba 0x1dd40a7c4d7015f)) (q (w 0x12140218d1a82cf 0xfe4002816b8236 0x5ce22784e109b6 0x25a40d580b90746) (w 0x59c0d58aab089e 0x5ee271800c82ef 0x1b9a0d0c1970a01 0x2aa0b3c167099a))) (q (q (w 0x138c0b340ab9716 0xb3c56580a882cf 0x5dc0d5846b08da 0x340b381ab02d6) (w 0x2a622781310172 0x299a019c0330499 0x299429e416786c2 0x86e553882882ef)) (q (w 0xe943c382af0d01 0x11ac2368749059e 0x2e422784e10356 0x9362db866a8487) (w 0x2df212dc4d91011 0xb440d48bc30ce6 0x19f2134c2cd055e 0x165c100872104fa)))))) (q (q (q (q (q (w 0x10cc242803f008e 0xab43228269120e 0xb3454981a90bb2 0x18e418d8bc305a2) (w 0xa16271896c84d3 0xa14146c4e107f1 0xa1605c82af0d02 0x102c24284e117fd)) (q (w 0x9a4142893d059a 0x11b45de846b0966 0x2ed2142c44f0172 0xb0c1d486e90e4a) (w 0xb0e0b581a50bb2 0x15041d486e90339 0x17842428439008e 0xb3431f840b120e))) (q (q (w 0x12cc14282c3127a 0x2e42368bbd08d6 0x29a45114285889e 0x1dbc3e9896d032e) (w 0x148c1c442c38b02 0xc7c13d82570586 0x80c2ee82ad0622 0x8c16782d103fe)) (q (w 0x9a414280010352 0x11ac2368bbd0966 0x5ca134c44f0172 0x119c324857f082a) (w 0x2e416382c50bb2 0x12cc05c8172850b 0xa142348a930587 0x113c31c82c7058a)))) (q (q (q (w 0x16dc66b428584d2 0xd8433642c58a12 0xbde164864a858f 0x1214130816f0161) (w 0x34441e381fd00d6 0xc7c36180b31852 0x19fc17b82cb062e 0x19dc35886730d0a)) (q (w 0x103c20a84170172 0x1bac37b83a907da 0x37c07380b9000a 0x119c2278285127a) (w 0x39c48340b384d2 0x1c942cb864a84c3 0x119c07383a90dd2 0x113c0b582c9034a))) (q (q (w 0x2cc0b582c9014a 0x2a4134844f08ce 0xa32052c131001a 0x2a3a059c0b9000a) (w 0xdf2146c4b304fa 0xa340b8c37502e2 0x24f405c84e1051b 0x61c0bc42f7889e)) (q (w 0x224c0a8827f04b2 0x8040cf85e10c42 0x10c02583c3008a 0x1a8c34f811b090a) (w 0x230449e80b907f2 0x125c227893d0172 0x2cc17b84e10966 0x12cc16181a50592))))) (q (q (q (q (w 0x24f40528469092e 0x4c413480df050a 0x11622780a9001a 0x2aac0b581730485) (w 0x113c02281ab0d06 0x2a400681310172 0x29627088c0808b 0x11b42098bbd1a19)) (q (w 0x4c4270844f08d6 0x138c41e40a9801a 0x20e402e84d7163e 0x54658f883c8167) (w 0x11400680b30f79 0x104c36940a98152 0xea437486aa8167 0x2ce059846a82e7))) (q (q (w 0x23fa0bcc4af1a51 0x5e425784d70156 0x47409087328157 0xad44fb894b1416) (w 0x1dd441388450c12 0x1b2a0bcc05d0f86 0x34a425d84c915fe 0x5420c3c05d0f8a)) (q (w 0x9c483415180ba 0x2b5a121c4db09c2 0x11042e440ad815a 0x166c2b78d37150a) (w 0x103405688290976 0x2e40a88c030486 0xe8406c817909ae 0x5e40558469030e)))) (q (q (q (w 0x5aa055c44f01b2 0x3146178bc70346 0x2e4112893d1042 0x17ac29340ad81b2) (w 0x4c427180aa82f3 0x2a60548045001a 0x2ae284855f0a4d 0x8ca0c3c05d06b9)) (q (w 0x174429423380ba 0x9fe02e88da84d3 0x243a142c05d0e01 0x1744a142c380ba) (w 0xbfe02e832685ef 0x249a191c05d0651 0x1744da432780ba 0xd7602e89b68653))) (q (q (w 0x28721b9c05d1169 0x174481438980ba 0xfc602e8a2e87db 0x4a1f9c05d1491) (w 0x174454401380ba 0x5e02e801687ef 0x28a200cc05d0031 0x17458f440b80ba)) (q (w 0x104602e8b24881f 0x239a19cc05d0671 0x17414a441780ba 0x106e02e8a12852b) (w 0x2c12216c05d1245 0x1742fd449980ba 0x62e02e818a8937 0x222a25bc05d18d1)))))))) (q (q (q (q (q (q (q (w 0x174585452380ba 0x166602e8cc48b2b 0x245a2fdc05d1275 0x174650464980ba) (w 0x7c431c80a880bb 0x1a6435481b68d0f 0x2b605687bc8d1b 0x1214023803f192d)) (q (w 0x1a6436786a90866 0x407480ad0d2a 0x1eca056c0b9000e 0x1d8415a8bad1776) (w 0xaac304890a8d23 0x1a4634887ce8d27 0x1a663af88c30a01 0x1a7610d8d230d21))) (q (q (w 0x1143d781330d21 0x7c400684e303e2 0xad43bd849a8d23 0x86c34e80fb0eee) (w 0x1d7c0c587c48437 0x135c02281330436 0x86e34881f1001a 0x86a348c0130ec9)) (q (w 0x86e0f8800d09c6 0x1a7605c811b1981 0x1c0b5868d01d1 0x23b44f2871c8d1b) (w 0x1c5a34fc18d1996 0x182416f866d038a 0x1a7c3bb876b056a 0x1ee234fc0d909ae)))) (q (q (q (w 0x3094060869f1a6e 0x1a7424283bf0d1a 0x192c30d8311063a 0x34121841515d2) (w 0xe8409980b9008a 0x7c410d8469004e 0xa0c0b84243889e 0x14dc0ce4171851a)) (q (w 0x2c440db85e103fa 0x5c418a831d0c7e 0x10cc46086f90d4e 0x309466080c5090a) (w 0x4cc05c8045089e 0x7c400684970436 0x13842c541718966 0x1c2c146c27d0506))) (q (q (w 0x125c25980ad02e2 0x114006844f0486 0x86c0f881330172 0x20843498a92815b) (w 0x113c05687bd127a 0x3640f88687008a 0x241a056c1f102f6 0x11b409980b909c2)) (q (w 0x11ac259800d177a 0x5c60f8844f015a 0xa4011828d0405 0x2b423584b308da) (w 0x4cc05c800d0436 0x2b60b8844f03e2 0x2a4c1558609070d 0x1dbc3de893d1042))))) (q (q (q (q (w 0x114099844f015a 0x7c405481f10d0e 0x80401f84848153 0x5c66678320815b) (w 0x224c0bdcab903f9 0x16340bd421b8b1a 0x10cc10d8cdc82f7 0x164c0b58cc1090a)) (q (w 0x191c32586210a32 0x2e4022800d161a 0xe9434181f10266 0x86e054844f08d2) (w 0x14142f0862102e1 0x3a400380c519ba 0x1a7434b86db090a 0x90e05c86fd07f2))) (q (q (w 0x5ac2f080c51849 0x127c2c485190a1e 0x1384121428d8172 0x114099821b051a) (w 0xe9434181f1001a 0x11ac054844f08d2 0x141466e4243889e 0x3a400380c50bc2)) (q (w 0x1bf434e8697090a 0x138431d84970172 0x344451c86b68643 0x7c01287bf0a0a) (w 0x113c4a083210002 0x2a4259800d0172 0x119c0f88133008a 0x10cc66e43218486)))) (q (q (q (w 0x113c00380c3090a 0x12cc00684970172 0x119c320851b0a0a 0x2a40f881330486) (w 0x1a5427086ce870f 0x1904552838701d2 0x3424b80b90642 0x4cc02280a90966)) (q (w 0x288a190c24303e2 0x2a740fe826304be 0x141468843878c3a 0x400f80250f7e) (w 0x5ec361402581d2 0x18ec2c985e10562 0x2c20bdc5050a3a 0x176422580cb02d2))) (q (q (w 0x2804322806b04ce 0x2ae40ea81710402 0x2c628280070442 0x224c3108d1f15a9) (w 0x69c28c808f0162 0x121466e850502f6 0x1a2436d868f0e0a 0xfe437c86cf0232)) (q (w 0x1c24b80b90dfa 0x2c631d8a78811f 0x23a065c67d1529 0xe94259800d09c2) (w 0x90c227832108da 0x2a40f88133008a 0x32245568698811f 0x12141df83a11a3a)))))) (q (q (q (q (q (w 0x1bf433c87d50236 0x3426b80b9089e 0xe940f88133008a 0x125c04784e10152) (w 0xc8423684b3001a 0x23e0f88243089e 0x1214322851902f5 0x178415880c702e2)) (q (w 0x161c36141718a0a 0x76c0fe89091986 0x17843228513070e 0x337424280c70162) (w 0x1cbc30e800702e2 0xaca0b8c0b90df2 0x14642f0864505ea 0x5c4340816b0a26))) (q (q (w 0x18743a386b90db6 0x11b41d2808f09be 0x90c24b84b30642 0x2e4022800d089e) (w 0x23e05481f10266 0xcd416b81a31555 0x1dbc3de87d301f6 0x7c40228133011e)) (q (w 0x1ac100408f8152 0x224c3448b110502 0x33742c686fd0df2 0x30c242843300d7) (w 0x2b20b8c0b9000e 0x19f4588843303a6 0x309434a869b0d9e 0xa340b880b901d2)))) (q (q (q (w 0x2ad410d83a5063a 0x4cc227885f08d2 0x2a43418045001a 0x2e403540ad83e2) (w 0x5ec0d38519181a 0x1be408c848519ba 0x138400384970172 0x1a0c0068133089e)) (q (w 0xe9404780ad03e2 0x3034588406b8152 0x5ac242851919ee 0x1bc433c811b0faa) (w 0x1ac27086fd0df2 0x4cc05c844f074a 0x2b424b80a90d06 0x1ae0f8800d011e))) (q (q (w 0x14140bd8ab70a35 0x121421986f919ba 0x125c00380c3018a 0x1a5c359802481d3) (w 0x11b407480a5004b 0x2e4022844f00d6 0x2b405486830266 0x1ae0f8800d011e)) (q (w 0x2a4c0d183111389 0x1ac3b787bd1556 0x2a40f880450266 0x1764322406b8c72) (w 0x6344768732811f 0x2e4c3ba80250182 0x138426d82b50dfa 0x11400687c30eea))))) (q (q (q (q (w 0x36403581330172 0x7c423483a308d6 0xfb2012c0a9089e 0x252c16d859913f2) (w 0x3426b82b50c56 0x7c4227846b01b2 0x7c40998a090c0a 0x2bc3af4025804a)) (q (w 0x135c0998045004a 0x3427181f1001a 0x1c5c336402583e2 0x300a052c62b10ee) (w 0x3401280a9895e 0x64399402583e2 0x6400b8738815b 0x135c0a840e98026))) (q (q (w 0x7c402287bd001a 0x138c03580251072 0x1d72006c1f1001a 0x223a012c00d0262) (w 0xb5a022c3350326 0x2bda035c0d9128a 0x1ac235411b8ad2 0x113c24d82290372)) (q (w 0x9426b8aad056a 0x4c402287da8263 0x26c3b04045804a 0x26c3bb41318f5e) (w 0xa3c19141338f8a 0x5c60c988dc82a3 0x9402281310266 0x3644bc4045889e)))) (q (q (q (w 0x4c6235800d0f5a 0x4c20bdc18b0089 0x114227817b032e 0x22c2bd83ea8263) (w 0x69e23483a102f7 0x22c51987150291 0x86e22781a683a7 0x217a110c00d0f2e)) (q (w 0x4c4110424381b2 0x5c3484045808a 0x6f461941318032 0x6f461b42218ae2) (w 0x113c0e942678ae2 0xa3638b8a2683a7 0xace00980190e35 0xcac1c4852314a5))) (q (q (w 0xaec64d4321911e 0xea1c3c6490466 0x14640da444b8122 0x14de18d864a8a1f) (w 0x161e34080430909 0x1d7a2c4c5d90595 0x322a2c5c775123e 0x113c06e81150b0e)) (q (w 0x4c00b80ac8b0f 0x32a411b8374815b 0xc64361458d8596 0x94c2e946218626) (w 0x126c0dc829d05ae 0x18ee15a87770af6 0x13842c3c58707f1 0x9c54f80450c7f))))))) (q (q (q (q (q (q (w 0x1a1e42f844f08d2 0xc4416b81b90935 0xe8c20a88290c96 0x9461e863b0d0e) (w 0x11a442f80d909ae 0x53e0a782b5089e 0x53a31dc18d12f1 0xc6c416414f89b6)) (q (w 0x162c3af85d90a6e 0x2a7c1d1863f0d0f 0x11442f8469004e 0x1db231fc44f029e) (w 0x68c29d852b0ac6 0x163c16584330872 0x175429b831b04c2 0x162c3af876b0bb2))) (q (q (w 0x11a41d08a9f10be 0x940a7844f008a 0x45c59a458b8c7e 0x3742c38433090a) (w 0x11a40138a9f0b16 0x18fc022885f089e 0x1a14140806c8b17 0x19e43398c8b0d7e)) (q (w 0xefc62f87bb0786 0xc7461c875f01ba 0x14dc325875f0f72 0x3431f858b082a) (w 0x11a40138ab5153e 0x53c022885f089e 0x191a2c5c4db004a 0xc6c28c863f8b12)))) (q (q (q (w 0x74e0e987950a6e 0x14ec29585610f45 0xb2c21984390346 0x2c342ec85d504c2) (w 0xc6c2c784150c8e 0x2a7c3ca87a10a6e 0x53c2c581d30742 0x217c06c844f08d2)) (q (w 0x162c10d800d008a 0x5ce0b981b4829f 0xe8c27084db0b0d 0x113c235846916ee) (w 0x1160a787f9008a 0xec16b82510935 0x52408e8733037e 0x90c04582b51726))) (q (q (w 0xee00687ab0742 0x74e0e886ff1061 0x1143ba803b08d1 0x53c42284d7089e) (w 0x209c4b78c3c8077 0x53c3d5844f0076 0x18ec3ba403b801a 0x1f0c23580d901ca)) (q (w 0x113c0a787ab0076 0x36445e403b801a 0xec227846b008b 0x86e282851e829f) (w 0x90e3dc80e50ed5 0x133438b82c3172d 0x174a128ca6706ce 0x94401d42618af6))))) (q (q (q (q (w 0x69c099403b89ae 0x113c0a7803b0f5a 0x15ec10b403b801a 0xc541bb4133854a) (w 0x69e06c8674829f 0x9465c18a4d028d 0x220a26dc77b1a49 0x161e1b3871705ee)) (q (w 0x34822c5c1830e79 0xefc1ef464b8c0a 0x18603081388d0b 0x293c3b280750295) (w 0x1a360c680ed01f2 0x1a3e149829d0465 0x146411f86a50369 0x176401486450ce6))) (q (q (w 0x44410382cd05a2 0x1a4e00680e5022e 0x1e5a0b8c1710ec1 0x4345f0418b8316) (w 0xee054803a8d2b 0x1a5e3d581670f2d 0x1a6630481c1126d 0xc8234dc50518b9)) (q (w 0x3645ef469f8326 0x1a8e086884a8d43 0xe141478299070d 0x1104334428f86c2) (w 0x19221c3c3db087e 0x130454144418e2e 0x1ade2d182688c93 0x1a04289809f0bc1)))) (q (q (q (w 0x144e2d6886c813f 0xfb434785bf0b9d 0x18ac2d08653065e 0x6c404f46b98c0a) (w 0x27e23682cf059a 0x8cc50082bb1605 0x2dcc2d685bf0f46 0x1adc3d087170e1e)) (q (w 0x249438b46c99716 0x5c608a81708d97 0xde2369c1150ec1 0x4543ba43799572) (w 0x3cc082873a8daf 0x78408a85870db7 0x9415a82e105d6 0x1b7601d884b021a))) (q (q (w 0x1b74373cc710ebd 0x2c8423546dd8076 0x136a378c44f025a 0x2f7c61f80fb031a) (w 0x1c0e15a88968e03 0x12bc08680fb0e01 0x1c1613d88aa8e03 0x1bc637887011095)) (q (w 0x1bc43ca868d17bd 0x1a36006884b021a 0x1b72378c10d17bd 0x1742346c03b0d1a) (w 0xc6c34946dd8af6 0x191428c802a8d27 0x11b42ec82af0052 0x1c0622782cd05a2)))))) (q (q (q (q (q (w 0x1c1e18c81af0595 0x1c4e65483130d85 0x9401d81711095 0x1cf40448ba082e3) (w 0xddc1ba818304f6 0x19e401282351876 0x141c18d870101ce 0x14dc20a83a88e2b)) (q (w 0xb0422784690d0e 0x17cc17746878c72 0x1db40f1856b126a 0x1c5c34388c10782) (w 0x1433c86eb0e2a 0x1a4c38080c301ce 0x141c08680250636 0x349a343c049077e))) (q (q (w 0x1ada349c4ef09d2 0x1a4c5334715899a 0x133413487150e2e 0x1a1c08680e50eea) (w 0xec425844f0902 0x1db2134c68d02e2 0x16b40e881e30a7a 0xaac38b870f05de)) (q (w 0x21ba349c6b70bba 0x27c188876b0c02 0x11ac2578507059a 0x1dd408c86930eea) (w 0x1a1c024810d004a 0x12bc01d884b0902 0x5c4227826908d6 0x27e01d8c710d1a)))) (q (q (q (w 0x2f820b8c2bd1889 0x6340c582698d46 0x62e04f803b001a 0xdf41bb82871875) (w 0x2743a042878306 0x364086828717be 0x1c0406f80e70cf2 0x4b405c800d0636)) (q (w 0x1334364409d8092 0x188414346878f56 0x2f7c34342878502 0x36404e810d001a) (w 0x16dc14e85ca8d0f 0x1a1c24046938ad2 0x62c01d884b089e 0xaca343c68d013e))) (q (q (w 0x43436442b3802e 0x1eac343846b095e 0x113c240809d001a 0x27c0c5803b1096) (w 0x212c0c686950d1a 0x8ca04ec09f0076 0x31c43bb409f86b6 0x31120c5c09d0076)) (q (w 0x1a142404687856a 0xf7c3d64685889e 0x12041df818b001a 0xee04e803b089e) (w 0x1e54012819704a1 0x31fa04ec0d9001a 0x2dfa0c5c025032e 0x62c26b884b021a))))) (q (q (q (q (w 0x9404e81971706 0xea04ec00d0f2a 0x2743cb418b89c6 0x5d43ba409d801a) (w 0x68c47041758ec2 0x21241a482e08d1b 0x1a5601d884b021a 0x1a5406c8c7102e9)) (q (w 0x14d40ce41758316 0x2b5417d80b10bc2 0x2c630e86610a72 0x12842f0853519b9) (w 0x10d41c880490232 0x11b422784810cc2 0x217c42584b30962 0x67601d844f0c3a))) (q (q (w 0x274638869f0ee9 0x5d60c58175033a 0x62c0ba8c710ec1 0x27a0bac18b0dce) (w 0x1bc4425409f86be 0x12041d089fe833b 0x3640a0844f08da 0x62c0ba809d033a)) (q (w 0x62c0ba809d04d2 0x83c6118216813b 0x6760be8a3082eb 0x181416d831104a2) (w 0x3ec15a8a0f0f56 0xec04e800d004a 0x374071868084a3 0x1dac0e08a7284d3)))) (q (q (q (w 0x9c34083f90746 0x283c01d435f8742 0x1a8e13285b28d2b 0x1ade0c5868504a1) (w 0x1d4a364c6870ed9 0x1db43b58d2f0a0a 0x30f434382d506a6 0x12041c9810d04a2)) (q (w 0x11b406c84690d6e 0x1a5401d884b089e 0x240234ac09d0316 0x1282373c0c308ce) (w 0x337429a85e1018e 0x10d4373885f0962 0x21245ab8ae906a2 0x1241c98ad30c3a))) (q (q (w 0x274425844f0902 0xf041af40c78076 0x26243ba86c90c46 0x30c1c9803b05aa) (w 0x1204024810d04a2 0x1adc04e884b089e 0x30e0c58695018e 0x1a041d28b8d0ed5)) (q (w 0xd4c3ba861b19f2 0x1241c982d51312 0x1adc425844f0902 0x104c257818b018e) (w 0xec04e80c310be 0x62c42581190d2a 0x31e16a875e8187 0x30c00686850f29))))))))) (q (q (q (q (q (q (q (q (w 0xec04e80c70316 0x8fc165409d8186 0x198c66183748187 0x46654e8374818f) (w 0xb4411f80290a1d 0x2302128c31b0c8a 0x11a406f80e70cf2 0xc8c4d1435f88da)) (q (w 0x164c63288bf0326 0x944361831f0c8a 0x230437c86a70162 0x4341a484670962) (w 0x9941df861d15d2 0x2d5c21a835f0742 0x113c28384810092 0x37c0738c928163))) (q (q (w 0x21842358c6d0a72 0x2d5c02482650162 0x2124283884b0902 0xec006844f0c3a) (w 0x11b2058c18b013a 0x113c425810d0d42 0x16c438942518316 0x1d4c2c683c70632)) (q (w 0x17642ea866719f2 0x1d84682898906a6 0x1a0434f86ef0e12 0x1dd433b86730cfe) (w 0x39406f80e70092 0x141c425846d0902 0x27401d800d089e 0x94612880b10316)))) (q (q (q (w 0x3943ba869f0ec1 0xe441a98d2e86bf 0x62c34244a18826 0x166c30081788a1f) (w 0xea0bccb8d0ae2 0x62c22784810942 0x1b4c34f86d68943 0x2c40c584a11096)) (q (w 0x842128c50f04a2 0xf92250ccbb039e 0xe8c04482430aea 0xd4c1438cf90e7a) (w 0xe8405c82c106be 0x1433c867f077e 0x39c23484810092 0xec425885f01be))) (q (q (w 0x26c05c80b10316 0x143c227809d04a2 0x12bc3bf8024800b 0x22ec235403b800a) (w 0x113c08680250076 0x160c580051096 0x96166823d0369 0x30428d83a5185d)) (q (w 0x211c34c87191042 0x16142bf86450622 0x1ef43f68583044a 0x208462f882a8077) (w 0x121455583bf0786 0x27627186608137 0x2c600285810b0a 0x7440f1853d1055))))) (q (q (q (q (w 0xf1a060c5830b02 0x1ad437981d90a7a 0x48401d88388317 0x19d4257876f014a) (w 0x62c68580c510be 0xbac3e9810d090a 0x113c2f080c113a2 0x160411183f50b0a)) (q (w 0x20f400687a50b06 0x143de82b50162 0x43404d403b89ae 0x30435482eb0366) (w 0xec00380011a16 0x343d2821f089e 0x600287bd056a 0x212c08680c105d5))) (q (q (w 0x400680050f4a 0x600287bd056a 0x1f4c01dc1930859 0x16142bf86450636) (w 0x39431d876e8137 0x400687a501b2 0x19d43b740a5800a 0x2c61d087a502f6)) (q (w 0x11b4058869f0fa5 0x1e9404d8839014a 0x142278001001a 0x223c0a883288003) (w 0x364d3854c800b 0xb9c10782470e2d 0x29650788408137 0x30fa058c9bf05d1)))) (q (q (q (w 0x1abc50140c1914a 0x120a8c2b51296 0x90406540058326 0x7662718c708317) (w 0xb9a10fc61b1311 0x6f44a74223965a 0x4ce04481328487 0x1fea128c5bb0a95)) (q (w 0x132c3fd4287897a 0x173a194c4ef09d2 0xfb432782930b82 0x166c2b8852886bf) (w 0xfd62d48232878f 0x22c1ef857b1145 0x14d60cb8c0e8a1f 0xef421f83ff09e9))) (q (q (w 0x14e60bd83df09f2 0x5ec29c84c90779 0x3ec17b82d6877b 0xadc0dc82328a73) (w 0x622c6c2db05ae 0x1eba2d4c4bd0996 0x64427f463b867a 0x1a1613b82c28c9f)) (q (w 0x1a561e084df0901 0xa1a34fc5c311f9 0xa4c4f342878996 0xeb429546a98b7e) (w 0x13bc3fd46af8b3a 0x132409846b589d2 0xd4408c46b78976 0x1b262d6854e8233)))))) (q (q (q (q (q (w 0x15d40e183b50a55 0x1b4e0148a628aeb 0x302236bc9a70735 0x12c444946e78ac6) (w 0x15cc30a46f18966 0x100620085968ae7 0x9fe1ef827f02f5 0x4d230ac6791875)) (q (w 0x132c63146f3830a 0x1c2650787608e03 0x174a389cc4b0ba5 0xf0465847158b3e) (w 0xefc364471b8786 0xb3c18c81b48d93 0x2cc2364727859a 0x12ec26487fa8167))) (q (q (w 0x1a8608686a08e5f 0x195c3a0c5a30465 0x1d4e5258c448e8f 0x21ba25bca89096d) (w 0xf1a3bcc4cd0586 0x1dee3008b8d0bd6 0x8ca3eac10d0881 0x256c190425184a2)) (q (w 0x8f611e86d88643 0xa8c2d1809f0709 0xa3e315828e9013 0x299a26ac4d50c91) (w 0x1926315866b0886 0x334a416c0cd05d5 0x1d22429c2e71262 0x61a43bc2d1118a)))) (q (q (q (w 0x18b432a48838b46 0x1c5a445c4d51506 0x1742447cb730b46 0x26443b948958b72) (w 0x228e43f8001112f 0x172a44bc87f112d 0x106c2db8b731106 0xed40e3852c9107)) (q (w 0x18b42dc85949153 0xcec14f89d70b96 0x14a429383ad18b6 0x1dac30085090b36) (w 0x22d62a9875d0ab6 0x1b742dd83891011 0x22d42a982a30ba6 0x228c44b82c10eda))) (q (q (w 0x22d614a85d29013 0xe3245dc5530ba1 0x2644404438d832e 0xa542dd88ba9013) (w 0x22fe0f18c529177 0x22d2462c523042d 0x22d246dc59b0efa 0x271c2cd88db0656)) (q (w 0x20a245ac5530f46 0x236c44188dd97de 0x17144ac48e78aa6 0x24062e2854a91ff) (w 0xcac1c482951135 0x154c4e3859b13ae 0x156c3b5489b8c56 0x154c3ae88db1207))))) (q (q (q (q (w 0x1ee42ad87949213 0x269414a838c9217 0x242446d890b0c0a 0x202444b88a30aa6) (w 0xa542dd85ca9213 0xcdc48583890b36 0x228c2a989090656 0x1d7a484c809112e)) (q (w 0x2272487c2a3117e 0x8cc631862f0976 0x1b7446f85b90b76 0x243c45f82a305a6) (w 0xa8c40488a30aa6 0x236c4e3489d9212 0x14d43d149098aa6 0x1db43dd83371212))) (q (q (w 0x202444b88a3113a 0x20cc44d87a28a6b 0x226e46d876a9013 0xe3244ec8db0f41) (w 0x154c44d889d0546 0x42ac85550002 0x32da1c6c535112e 0x154c3ae876b0a46)) (q (w 0x32dc3d0489b8002 0x231413a86dc913b 0x154c14a889d0116 0x226c19583890002) (w 0x15542ac838d0656 0xe3629a88970002 0x275c25785eb1225 0x14d6300859b1122)))) (q (q (q (w 0x23fa44bc1d90719 0x61e1c4833b030e 0x225c4218cf102cd 0x236a0b3c87f071a) (w 0x28b404f433b8ade 0xaa44dc385112f 0x2022015c507055e 0x15640f881d911ce)) (q (w 0x22ec45a48098002 0xe24000855903e2 0x1f12195c8090656 0xc82404c7bb1106) (w 0x154c2aa880901ca 0xcec41448098002 0x4b423e8809051e 0x1eb219dc2a31136))) (q (q (w 0x135c19586390d2e 0xe340b381d918e2 0x59c0ec833a8657 0x12820b3c32b071a) (w 0x2a240bc41d983ba 0xcae22788c70742 0x2a0a0b3c33d02cd 0x275c2e5862d0b72)) (q (w 0x149c1258245083e 0x166c2848529080a 0x15643e787d10c02 0xcee2a981f10ab6) (w 0xa740e7803902f5 0x1f440f18c09042e 0x42a9850d0aaa 0x1a3c3d3438d8116))))))) (q (q (q (q (q (q (w 0x1e5c1c687cf0efa 0x1f5c000833b0ec2 0x222a1c6c16710fe 0x133445b84110796) (w 0x21fc3eb80010aa6 0xefc439441182ce 0x154c20885e50a9a 0x1f5c00085550fa2)) (q (w 0x2594271887f02ce 0x419d85550fa2 0x10460b3887f0fae 0x1e5c208832b0f9d) (w 0x21fc3eb80010676 0x59c3d7838d01ca 0xc1418182e6871b 0x259410b83058d1e))) (q (q (w 0x1e5c2a987610116 0x15543e8838d0676 0x59c43f87d70002 0x16842568a828823) (w 0x17c41198651060e 0x24d43c485eb0bca 0x121442583bf09ae 0x2ce426a88df022a)) (q (w 0x15543e8841112ca 0xcec3cb8553089e 0xe3443f87d70002 0x7740ba441182ce) (w 0x15d416183450526 0x10443e7838d0b36 0xcec3cb87610116 0x59c43f87d70002)))) (q (q (q (w 0x5d4072832a82eb 0x1e5c3d784110f9e 0x21fc3eb80010676 0xfcc3ed417582ce) (w 0x1e5c3b0808b02ea 0x21fc3eb80010676 0x92c5f3432b82ce 0x275c2ba87b30882)) (q (w 0x1f442aa87cf0b36 0x154c3b0808b0656 0x1f6c315833b0f2e 0x21fc3eb800102ea) (w 0x168c349432b82ce 0x1f441c6c5b70e1e 0x1f6c19d87970aaa 0x21fc3eb800102ea))) (q (q (w 0x2a24053433b82ce 0x113c19580e50676 0x5d43ed87af0c72 0x17ec48040a782ce) (w 0xeb42d341758466 0x77c102806a8657 0x2a0c2dc8b390ba2 0x2a0a035c8a7116e)) (q (w 0x18bc347889505a6 0x12bc42f41df8c5a 0x77c302806b0caa 0x156c3cb85550fa2) (w 0x1f5c00080a70aa6 0x1b72035c16710fe 0x1ac1f685bb0526 0x1f442ad8797014e))))) (q (q (q (q (w 0x21fc3eb80010aaa 0x16ec2e4406b82ce 0x166c3be823303bf 0xcec0ef83ec8677) (w 0x15643e8850916de 0xfb20efc59b0aa6 0x14a42f589d70f26 0x166c0ef87970382)) (q (w 0x42a9806b0f9e 0x181443f81670fae 0x16e4542406b814e 0x2c4c3a340a78b6e) (w 0x59e32a85eb0c5e 0x12b20efc67500d5 0xcee2f385e302aa 0x1dca1f9c5b917a1))) (q (q (w 0x104603588ef19be 0xd1420fc5bf0e1d 0x155c55e43458586 0x128615782ce8883) (w 0x104643f84110f81 0x135620282450a51 0x15d631684c10cb1 0x17ac3178b130465)) (q (w 0x172e2af8ba68b4f 0x4ea2fdc5c50e1d 0xfd2349c069030a 0x18c09c43f58c5e) (w 0x19541fa86568d2f 0x1d1e26683f58586 0x31ea3c9c1a50595 0x15bc3574809856a)))) (q (q (q (w 0x217e2b38b388d5f 0xf1a439c5571221 0x182445443c78c02 0xfce2b383f29107) (w 0x2b3a445c39514c1 0x115463c48958476 0x22761c98c7c9137 0x1a72451c39317d9)) (q (w 0x18041fa469d822a 0x1d1e300874687eb 0x3372453c391120d 0xe4c38d48a98726) (w 0x22d63d38be88e37 0x228a2abc557193d 0x18bc3a048a38086 0xb0c45dc6550cae))) (q (q (w 0x236e62b85c8918b 0x77e43f81df0ee5 0x1dca43cc56f10f1 0x1dc1f448e78302) (w 0xc445e5875491ff 0x104452e81de9203 0x241e0d482ce83bf 0x199a484cc61028d)) (q (w 0x17c1f2490f93aa 0x302489c1391223 0x30615a88091296 0x1a4248bc07b0289) (w 0x13bc274840b0032 0x77e02281de8d23 0x10422c6c3ed0b19 0x15543d141df83be)))))) (q (q (q (q (q (w 0x1db2208c9c70f42 0x1d7248fc75d0ab2 0x156441949039206 0x15d454249238f5a) (w 0x101412583f30656 0x14240ef80010aa6 0x15d6300859b0b96 0x249e31683f31509)) (q (w 0x275c1f685bf0b91 0xaca498c59b0c56 0x2bfc2748ae30ab6 0x18ac2db89e3195e) (w 0x77c00084110aa6 0x156c16a876a9277 0x1ac000893b11ba 0xb543ae494183be))) (q (q (w 0x449d88dd1282 0x24ee47781df00d6 0x154c26a8a370ae9 0x166c30081df0002) (w 0xaca26ac93b0a12 0x13242de80e90ab2 0x248c5c585c90976 0x29a2bac59b0aa6)) (q (w 0x249c2e486510976 0x135429383ad1262 0x42a985750a12 0x24ec2cd860103be) (w 0x172c1258404814f 0x9ec37044058a12 0x29c29a83110f4e 0x1ac2a9844f1276)))) (q (q (q (w 0x1202053c1df0002 0x13561a984e3121e 0x1dda29ac68f0ba1 0x15d63e280e511de) (w 0x19d41d0817b0eed 0x29c0358575118e 0xefc0f18af68aeb 0x18ac4f184d70902)) (q (w 0x42a9844f0aea 0x9fa2bac0a703be 0x1554419427f831a 0x15543dd490f9052) (w 0x1f5424149278f72 0x237c38b8a2709ae 0x243c0538553089e 0x15d62ba81df0002))) (q (q (w 0x3154240861f04b5 0xe8420983a51a0e 0x113c07288c708d6 0x96e28380010aa6) (w 0x120c2f9810d1889 0x154c22784e309aa 0x1ac2ba80a70002 0x9fc3b6461f83be)) (q (w 0x18e42aa882b04b6 0x96e0ef80a70002 0x96c16a827f0ed5 0x42ba861f124e) (w 0x96e05381df00d6 0x1e9a13fc5330901 0x29c26683f50526 0x2904471425b84b6))))) (q (q (q (q (w 0x110c25480e887eb 0x2c0420786b90e1e 0x15d6302858c8953 0x16363b585550ed9) (w 0x43409986f30eb1 0xe3434381e30eee 0x1ae12d80a700d6 0x142c48784a916b9)) (q (w 0x1aa254c2b50c0a 0x2b5c2aa84a9008a 0x77c000825b0c72 0xe3434383f5014e) (w 0x18e456b85550952 0x96c05381df0002 0x1e2452c84b680d7 0x18142278c55077e))) (q (q (w 0xb9c1a48687021a 0x29c12d81e3056a 0x3643c48574871b 0x43462a838d077e) (w 0x1ac053825b0d0e 0xfb453d8232871b 0x17446a43f58c0a 0x85c02f8137021a)) (q (w 0x154c1fa81dd0526 0x11423584af173a 0x4227838d0b1a 0x1160ef80a704b6) (w 0x19740228a410779 0x29c232847d00d6 0x13a4659404584b6 0x64009839e80bb)))) (q (q (q (w 0x17ac4eb835f002e 0x1dec1e384bb0992 0x29c12d80450382 0x17ac2f28654808b) (w 0x17cc15d817480d7 0x29e0f1871705ce 0x6720efc18d17c1 0xc4c44a425b8622)) (q (w 0xe360d5887686bf 0x76a1dec1170905 0x101444841db8082 0x22ba1e3c55f0b36) (w 0x1742202c0f508ba 0xdc23944a98b76 0x12de2b38166806f 0x180c3158a2b10b9))) (q (q (w 0xaae15582ee8aeb 0x1f2a30fc55b0e91 0x41c0b246b98cea 0x10cc44e46f38122) (w 0x177c1578859090a 0x12ec2648c4c8ef7 0x158443485288f13 0x6ac40186010a12)) (q (w 0x19c3bd82cf0346 0x1e746798115026e 0x11429886390f6a 0x1f5626285028ef7) (w 0x1daa3bdc77b12b6 0xf1e16881ab078e 0x1d9c2628603096d 0x180c1e344b7808a)))))))) (q (q (q (q (q (q (w 0x1d7c0228767098a 0x12da1e3c77b0eba 0xf1e3bd83c70622 0x24d225bc26d0465) (w 0x17ea3bdc39f0736 0x17ee26287790aea 0x138c2d68ce1090d 0x4542fd87db18ea)) (q (w 0x78c02286750f96 0x180c35c4779878e 0x1f9a35cc0450ef2 0x1ae23bcc2d1035e) (w 0xa3a35cc3c70ad2 0xc8435c4187830e 0x3084540428f878e 0x17644c443218b42))) (q (q (w 0x15a40b38311059a 0x13143af8603078e 0x1ae6022828f0ece 0x180c35c85fb0eed) (w 0xa3c3b080450ece 0x1ae615682cc8bf7 0xd242a885f305cd 0x22041b183bf0b5a)) (q (w 0x138c43bc483090e 0x11f40c3877703c6 0xaf429188d2830f 0x43417682eb06b6) (w 0xa3c0f185fb030e 0x3d43b24187878e 0xb4411b837c851f 0x116c27a43c78632)))) (q (q (q (w 0x131427c885f115e 0x5c00c83988bf7 0x2312440c3bb076e 0x180c08a887703d2) (w 0x1f2a44ac4e3098a 0x234e022889505aa 0x12ac21383f31899 0x1124035816102ca)) (q (w 0xcf4266819316ea 0x61c06c8045112a 0x45c34b406b91a6 0x112616a87ae884f) (w 0xdf41bb834d1621 0x23140f585fa869b 0x7ae26986030fc6 0x168427480170fc5))) (q (q (w 0x18ac62189e315fe 0x61c06c847d03d6 0x7ae1a288b6830f 0x278c57f84e9189a) (w 0x1140c3880f0c56 0x1154241406b80d6 0x17c44ee44d389b2 0x61c3b345fb944a)) (q (w 0x1202035c06b008a 0x4740b84187937a 0xd8c0c3866682e3 0xc4410f8654830f) (w 0xd8e0be821f9462 0x78c0b38305117d 0x59e26286030ad2 0xe343ef80d914a9))))) (q (q (q (q (w 0x260c16843058c06 0xa1234bc1ab0fbe 0x18042e54285813e 0xb441578aa88b97) (w 0x22fe2aa8820912b 0x2e340bc862d1101 0x22060cb87d482f3 0x163c23c83a10f91)) (q (w 0x238432844798bda 0xc1410485ed0bba 0xc160d584c50c06 0xc445dc84790ca9) (w 0x180c1c680d9060a 0x11e62ad8305898a 0x20a23e4c3450f59 0x180c3e483051766))) (q (q (w 0x234e27489e28f93 0x19343e488dd0822 0x2b8c23c82b28c9b 0x1f262628a4488f3) (w 0x20a446e83050f59 0x193423c87c911c3 0x217447044798b42 0x72a23cc479098a)) (q (w 0xcdc15a8ac91292 0x22bc0be89568397 0x311a326c4c50a06 0x2e242fa89c90072) (w 0x1f26262810310e2 0x1f243bb841f07e9 0x192a20fc4c5173a 0x300c241464b898a)))) (q (q (q (w 0x1f26262844d022a 0x1f6c3e481a7115d 0x17d44a9464b8c96 0x22ea3e4c4c5115e) (w 0x30b411943898712 0x17ac31782430d1e 0x762121c5710b36 0x76611482a30af6)) (q (w 0xa9e3c0840b054d 0x1c5c63184e914cd 0x13143bb84cf0aea 0x59c31383da8aeb) (w 0xf7c66388df039e 0x131423e85750af6 0x11d40d3877682cf 0x2a143ed845b10e2))) (q (q (w 0x15ec36e82d30b7e 0x2e7430183f50526 0x143c1cd4575898a 0x73c22d847501e2) (w 0x143e1ef8cc709ea 0x1b7414982c307ed 0x131430184f90886 0x5e6121817887ef)) (q (w 0xfd2121c4ef0d3d 0x10541d343f5973a 0xd4413e837a8887 0xa5e14b823286a3) (w 0x323a317c3430c75 0x89c36f463b889a 0x82444a87de8d3f 0x19c4ae46df8356)))))) (q (q (q (q (q (w 0x2256568883c90bb 0x22a2330c6a30cc1 0x1a8e24084830092 0x11fe1df847f1225) (w 0x199a0ecc1d90711 0x225c21d438986ae 0x15543e74897866e 0x9fc63948bb8fa2)) (q (w 0xa4c25448e188aa 0x4c1ce44a987ea 0x1e5c18287ce9227 0x22063ea88811186) (w 0x1d743b583050ebd 0x193249dc881126b 0x131427c84d71752 0x24ee49d864d822a))) (q (q (w 0x116c47f83cd09e9 0x40c43887e30f02 0x1f2227ac4c509f2 0x11e443747818206) (w 0xc143a744798f5a 0x104449d43058e86 0xec42b788da8f93 0x19343b048db8b36)) (q (w 0x1f245ce87810396 0x11f446d84c50c06 0x131430184788397 0x140c30183630f2a) (w 0x4f41744363898a 0xd2432a896b0bde 0xa241be837b0622 0x13143018195060a)))) (q (q (q (w 0x193449a413d82fa 0x13142818363027a 0x13143018320827b 0x180c10f841e860b) (w 0xb543254321898a 0x72c1b5813d0642 0x140c0be88db0822 0xf820e5c47d098a)) (q (w 0x143a029c3eb00a6 0x13d446f843f054e 0xc1427c83df198e 0x1314301847d0af6) (w 0x131430181d8854f 0x72c1538761112e 0xfdc0b341d98c9a 0x59c1fb857482cf))) (q (q (w 0x1314301821e82cf 0x59c0ec87d502fa 0x19340ec836b0396 0x76622b8bce82cf) (w 0x72c26281791719 0xd6c4aa416782ce 0x59c440806a82f3 0xa9c035413d827a)) (q (w 0x4f64e5813d02ce 0x17c45668b1307d9 0x2e742b388af142a 0x15ac25441cb898a) (w 0xa9e0f18c40843f 0x286210fc4c5043d 0x3c40a083058736 0x331c281879b0fc6))))) (q (q (q (w 0x5060b3806b098a 0x9ac2a783d31685 0xfd42dd81cb0ba2 0x50410f8553098a) (w 0x21ea09ec167027a 0x59c28485610c06 0x744618413d827a 0xa444ba820e8283)) (q (w 0x62404881bf0a72 0x106c2e84167810a 0x2c6c41541cb8b6e 0x87e40a883d09da) (w 0x1e9465d829d0e2d 0x7440fb855305ce 0x160409c85430a76 0x19b417181f78b06))) (q (q (w 0x267c3e98181021a 0x2ff438c848b077e 0xa4650284ed196a 0xb8e2f7818103ed) (w 0xa64041857b0705 0x2744337849b0a8e 0xb8c3e9429986c2 0x43414885ef0532)) (w 0x2ff438c848b077e 0xa4650284ed196a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,1581225),(4,11812348037),(6,8560329705971915210887),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,657604719426961424),(18,722987208043732520057752944644),(21,247613700556247612757293187076),(25,98967322140813),(26,108313439240333),(27,990909029164556421),(29,193),(34,16979255381),(41,15570862215),(46,1148540514217426968),(48,144128933447737351),(53,1139537711398584407),(71,68726724984883),(75,66498963782546636447826053),(76,923341289315106970),(77,77075994671426125643939976),(78,69827176546391),(79,12953575596),(82,9298275975684244037697),(83,1148545463831855273),(84,778333),(85,1099008066954502340),(86,1135026966690889852),(87,1818777),(88,801723205567881310),(89,307041169597790880169370075156),(92,548888),(96,631424382439402579008385351800),(97,490925348289396781),(99,906210496653136089734894305340),(101,32038895677780574549164076),(105,69827377856572),(116,1035947774888738918),(117,25389877416323669033009156),(140,572024227247915055),(141,1148544911861424294),(152,981897982156111924),(153,11342758033),(158,139102516093015),(160,97866601717799),(167,562985691710447648),(168,1144048457918627988),(177,136905640345652),(179,815244451555451013),(181,3837314625581896466439),(184,127004935659667),(185,30225949706237499448532996),(186,77077581330138582339649705),(187,149741855825782718108185127149784916967428),(188,1126006022332702874),(189,13154721945),(195,69823804758733514997424190),(197,32947139582506186584784942),(199,12953550993),(205,1745056),(206,88519209394236),(207,218259904036963),(208,14899749017),(211,81919455272985),(216,454892702778163205),(217,10773132750418941878276),(218,10773348923201055662084),(219,10773348927599370608644),(229,140203303690433),(233,76170812890164860013027398),(236,51682885181459),(237,1324114368627269641),(239,11342651542),(245,17114833101),(251,5172455195785893122811853743005718),(259,382843355748802585),(260,454896551270432809),(261,118208238657671),(262,2576175541549621358745259415650348),(269,468430992873914404),(271,69276414034006),(272,1099004218327802025),(273,801732001660903511),(275,1806001728584532012),(278,722988418740655753939327975428),(279,68723436593188),(280,25389988159855548839403526),(281,12483674284),(286,37480611406061045989883941),(289,140204712976591),(294,140204511649982),(296,8560329705972452130982),(301,103914654392385),(304,15839133865),(307,125907236135081),(308,15089819494548301324294),(319,4095650118955552137298),(320,4362461201),(322,127006546428054),(323,136354274590840),(326,17114579116),(327,7859123705255805616180),(328,9408807866967658389529),(330,12953534641),(331,102266461061265),(339,127006345175209),(341,104464745938995),(345,981897982156013608),(353,16980091054),(354,140203236565158),(355,140204511576257),(361,139103791849648),(362,69824827367449),(363,103366241058964),(364,9335079442970970595496),(368,12752167062),(379,12685058222),(383,106115557138606),(386,1040411787399315588),(401,12953559214),(402,37480611392548597437677612),(403,1135037963552194764),(404,1148554259388407928),(405,9335151507164830122189),(412,1139548157161939118),(413,1103503969262198971),(418,17114833085),(419,9298023808193998979227),(422,122106193731489567527477280),(424,571992889958408224),(430,12953493664),(431,307042075775556673538286297134),(441,105015844151461),(444,257522661737749244834262409248),(447,13745371881480),(448,572025876515299353),(451,9408965503956914069638),(452,69826371108911),(454,76472675126447617643716628),(455,80273342496835),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(467,1459212463857246212),(468,1459221259950268420),(478,423386199231766535),(482,1468220762757849094),(483,292763115857379348),(491,999917328668999815),(493,1035945575865442438),(494,1062975419496824969),(495,13288939673),(502,139100905971886),(504,140199679328406),(505,15503999183),(506,139102986346670),(508,15053020595190753755202),(510,112709740839044),(512,32947139744644019507281964),(513,113809252466820),(514,16980287635),(515,120406322233476),(516,91819959591047),(517,140202699489415),(519,140204712902837),(520,1035953269896061033),(523,117110136520878),(525,140203236270257),(528,13825794191),(531,391835709717291015),(534,1581216),(539,38387453479846891496267846),(541,106115624304809),(542,125908847091925),(544,486445391383175204),(545,1459226208289464324),(546,122607224676495),(548,7084360442062221770777),(549,7231862348606625349765),(552,50583642480708),(569,120960574849172),(573,1130537661654278292),(575,70124929089215184398188569),(584,122060220711065),(588,981902929958592644),(592,29139474219027),(594,9003029042996780351666),(603,105015844151468),(615,140204712829133),(617,69825095983126),(618,70126220951293886559043649),(621,8117382639083788173460),(638,968391028141875336),(643,5704802357),(645,15436906723),(648,454899300049461268),(649,1076417492459233350),(656,14899421329),(657,106115355779241),(658,69823350931481),(661,1062977070777794724),(663,1071984270166614182),(666,130857454485673),(667,563009333223759925),(668,99517480599705),(674,129757875667111),(683,110016824841387825380556841),(690,2040039),(694,2040037),(697,16711983273),(702,2039977),(707,1148522920488018068),(708,67623992074276),(709,684626312559861784),(710,8486529178192438960152),(714,981897982156251301),(715,1639370194458083372),(716,1148555359906676908),(723,1139548710005170348),(724,14832746643),(725,1135037413527748780),(729,1648378493358686254),(730,1648386740299874350),(739,1144045712428351662),(741,1139540463600836772),(764,139104663568468),(765,127558852698247),(766,2040021),(776,139100369068205),(778,262463238002884740209226858500),(780,2040052),(783,4464598510126361813012),(784,14905446628856040955950),(786,140203236565190),(787,1044928033289609351),(788,4612176961917619044372),(791,139100905013300),(795,1144052860663316666),(797,116008610938967),(799,563000534983155748),(804,140204712779966),(807,14899970193),(811,139104060407996),(813,382838957635182617),(816,110621398517228527652814911),(825,1751936540138848260),(826,47833118089236),(827,1769950938648330244),(828,1787965337157812228),(829,414377898519330836),(830,1751958533056086060),(831,1823994134176776196),(832,1842008532686258180),(833,563007134804648013),(834,139104261497021),(835,127005741097110),(836,3252489),(837,1139548706582134934),(838,1067443828376248418),(839,12483698857),(840,1148540514217656372),(841,292756517445337105),(842,572013783364026447),(843,66498778860209895488528425),(844,125906699329705),(845,88859885128368867581952006),(846,391841756427231236),(847,1436706559140151340),(848,92919000391701),(849,262474119405294048980687765580),(851,3252517),(852,140203101905065),(854,1044962122311188615),(855,15369609380),(857,3252519),(858,1148554259388268664),(859,1139532215585505332),(860,32989308690452),(861,1769972931565568044),(862,1787960941393371154),(863,1783483730447679532),(864,120897083408414749952999442),(865,1819512527466643500),(866,1842030525603495980),(868,1044962118283944007),(869,140203706351807),(870,1819486138784964626),(871,14352044320389790793794),(872,14499618272979467206722),(873,3136216737647807332357),(874,262474119626695511910847709250),(875,109413353537668),(876,37480611406061045989883948),(877,815235105438089240),(878,15973351593),(879,257522056647699677509469937670),(880,69823350931504),(882,3252549),(883,1040457419346706568),(884,3318085),(886,3187015),(888,2535563671855448907461402672087084),(889,8117526762517664243845),(890,3318087),(892,14942340130748496445506),(893,815235655193903188),(894,14610298737421724516418),(895,544992186539229222),(896,995415378241978392),(897,99517144940679),(898,105015239254048),(899,454899300049502253),(900,7084234341275205820440),(901,468400752277233669),(902,15839568048),(903,140204713033900),(904,3318109),(905,1044960472104222896),(906,127558718193837),(907,17114325164),(908,80273342496875),(909,262474421489161483201370275844),(910,1026900988382969956),(913,954843394345042004),(915,722987208486467894123423760388),(918,864771401797632064),(919,1139547059999326328),(921,1134987379439861884),(922,1143994578694602878),(923,963850593599782998),(924,1035908187637710950),(925,684627416702812184),(927,139102651064468),(928,139104127238318),(931,16980418734),(932,3984965149811403989012),(937,1148544909915242646),(941,544996034964398118),(945,544992186538844167),(946,810728206269186100),(952,382838957232390169),(956,2150185501824502583400235148558340),(957,8560329674633686073476),(958,139103590383803),(959,1802393),(961,127005338443912),(962,112710277824657),(963,15053034108739421585474),(964,1139532215988371540),(965,12752216230),(966,544994935452770340),(967,118208238657684),(968,68726255427661),(969,270245118056177705),(973,15503401095),(979,16980418736),(985,864775251229179968),(991,3837377684775725506565),(1007,3837377668281373466665),(1009,139102516314246),(1011,2150098844208105591415719610859524),(1013,2150098844208105591415721020260358),(1015,1148556459015700687),(1016,127558718496904),(1017,15369674888),(1019,1116972980930379896),(1021,1117012568181407864),(1023,15369044101),(1028,125906229338245),(1035,103912372183065),(1041,68726724976693),(1046,97867676164243),(1051,7342493274552493211782),(1053,382835107062530056),(1055,108307734503444),(1059,103366241099909),(1060,69827377741886),(1061,51682885672982),(1062,779213455983067284),(1063,1040456870329131143),(1064,1148536116574019782),(1065,8486371573100698812584),(1066,140203706269907),(1067,5839020054),(1068,51682885394454),(1069,108312164229252),(1070,238713322386694149),(1071,15503843494),(1072,69827377725500),(1073,14430101654),(1074,117112082702469),(1075,810745250981388420),(1076,1067469668241670228),(1077,134702322122872),(1078,495453140528439366),(1079,1148557009576755388),(1080,990909030104211609),(1081,463926291520200745),(1082,13540387581146570522690),(1083,8523143429417253658646),(1084,1139544861513105604),(1086,127008023134358),(1087,2072825),(1089,1044961022799421573),(1090,134154714497229),(1091,1148557009576886460),(1092,249),(1093,32039670540121858879045636),(1094,14295867540),(1095,140204713025767),(1096,139103590645948),(1097,262470492037476332793191841836),(1098,17046528094),(1099,139101174407337),(1100,1098995419684708499),(1101,6107619353),(1102,3763487110841554223108),(1103,134704604430486),(1104,140200686010518),(1105,3689691127350883926025),(1106,1116976830361927800),(1107,32040223973969267557703684),(1108,32040297760945562395926534),(1109,105007722922016),(1110,84122639433780),(1111,139102516822164),(1112,134153036538004),(1113,9335178535360133562461),(1114,1139538263302258864),(1115,16980222140),(1116,14295867539),(1117,8486529200182671515712),(1118,16980025492),(1119,1026887242675462247),(1120,119688268305299409180672066),(1121,810736453880905780),(1122,139104597278894),(1123,47834460618772),(1124,84122707067016),(1125,139104194724069),(1126,122060220448918),(1127,139102919516314),(1128,46733808001044),(1129,140204511650011),(1130,16980590773),(1131,1144045712428294318),(1132,130857454641349),(1134,9371972902526926135401),(1136,4685945929314257821783),(1137,1143998428126150782),(1138,1044941227764793480),(1139,1116976278525190177),(1140,720660063086346385),(1141,121508719468666),(1142,10738671749),(1143,2072729),(1144,9003029041897000100018),(1145,127557644689544),(1146,45633759518740),(1147,274854729019115366590001463342),(1148,743151116342337574),(1149,69823350833184),(1150,140204713033950),(1152,614075386543728168500394795040),(1153,8412471985919958523928),(1154,69827377741889),(1155,238718270792957957),(1156,9150305720623023833208),(1157,8412526037911579992116),(1158,923325894273122440),(1159,9371981942711529709673),(1160,127556637982729),(1161,8043730788922128744582),(1162,3837377660034230853670),(1163,5903647236803349586053),(1164,122604070346817),(1165,9335151503865624019122),(1166,16712007861),(1167,8486258962214796730392),(1168,572025878327337013),(1169,9371981909726180876393),(1170,15973810349),(1171,8486529193585601749044),(1172,140204578291884),(1173,562985691106377760),(1174,1067421839351357493),(1175,130300517498972),(1176,1148557008771522741),(1177,563017029805252677),(1179,134153036538020),(1180,14905541226988472623148),(1182,7181320242),(1183,4612100396326712680473),(1187,382843355278901268),(1188,1098981675319574661),(1189,1098977826827509908),(1190,382835108740366361),(1192,69825297104947),(1194,1126004373065261210),(1199,792728652911616142),(1200,68725651243059),(1201,125908847075461),(1203,84122371473541),(1208,562985691106394148),(1209,122060220833942),(1211,12752142375),(1213,761196308224721044),(1214,292766963879641105),(1215,14899970081),(1216,14898929697),(1218,1098996520874180756),(1219,69827176415297),(1220,69827176357953),(1221,130857454837965),(1222,136901815607460),(1223,4058752127208035762198),(1225,139650863194285),(1226,117657945956485),(1227,1031423831812808851),(1228,15503941847),(1229,14430027923),(1230,1117010915222388856),(1231,140204511518913),(1232,140203236311206),(1233,12953551008),(1236,314470321470415540720478142508),(1237,1818717),(1238,127008962699430),(1239,8486470663286946070681),(1240,69823350833177),(1241,9002826357370088792197),(1244,16980222112),(1245,14430101664),(1247,105011884302430),(1248,1144052858179518559),(1249,87971199107205),(1251,1035953266741813289),(1253,16980287669),(1254,127006345150639),(1255,896273507364388902),(1256,140200686010534),(1257,103366240837765),(1258,1044962122310475847),(1259,139105000005820),(1261,69827377684542),(1263,122601385639958),(1264,9408911461310067622054),(1265,140204511650014),(1266,87971199090823),(1268,140202162569366),(1269,1148557009576632508),(1270,127005539614855),(1271,9372080980673323565141),(1272,125355601207437),(1273,1144019871287713966),(1274,9408965481964265341062),(1277,12148138134),(1280,495453140528439334),(1281,9372044973318794821780),(1282,140202162667670),(1283,11946737727),(1286,8486529173794392449040),(1287,69827377684545),(1288,140200686035094),(1291,2039989),(1292,15503769736),(1293,53803692947423357519888519),(1295,1071984270167023814),(1296,9002970490149545255045),(1297,69827377872958),(1298,15503261831),(1299,140202632265900),(1304,69823350931488),(1306,17282012711237326575327518455906025508),(1308,14942340133497879494722),(1309,1044919236324032644),(1310,117110136447109),(1311,1098977826223325317),(1313,950352440175247492),(1314,17114562767),(1315,959382732328190084),(1319,810732055700734004),(1320,140203236540585),(1323,131400163344446),(1325,103908211294240),(1329,382843355748802580),(1330,2150190453584585897409895756611588),(1331,140204712902846),(1333,38387453542906633537437732),(1334,7822234720708013883476),(1335,138003139313814),(1336,140204510666847),(1338,127008022667411),(1339,46731391868947),(1342,468430992672219143),(1343,1098999269653364917),(1346,1144034165945630846),(1347,96767761850501),(1349,8523595835),(1350,14647097636780345917465),(1352,9371914346387263750270),(1353,16912310332),(1355,8389484636),(1356,97926090784100853938855945),(1357,68725651243067),(1358,69827176046639),(1361,1098981675319459988),(1367,468430990793400358),(1368,1135025313731870844),(1369,563000535318634528),(1370,68725651284027),(1372,468430992873758767),(1373,382828510462550021),(1375,572025878461669447),(1376,139101174407316),(1377,140203303690416),(1378,486445941273698372),(1384,8523702366),(1385,69825297129531),(1388,140203236507838),(1389,134702322122836),(1390,1071984270166999255),(1391,140203236540631),(1392,468430992873545735),(1393,1026940575633997924),(1394,572025876515348512),(1395,120960709206197),(1396,563017029469773901),(1397,108312969494662),(1399,68723839295520),(1400,3837377657284981891077),(1401,127008023158934),(1402,562985690770808864),(1404,122604070346814),(1405,138546988802140),(1406,69826370846779),(1407,17114833103),(1408,140204712566957),(1411,269902968788186869195566759980),(1412,33551602663459632861003820),(1414,68725584339004),(1415,140203236540582),(1416,14905446628855839596585),(1417,127558852821167),(1418,134154714316981),(1419,14295769269),(1420,981902380337037398),(1421,140203236507863),(1422,14430126215),(1425,17114652848),(1427,127558852731016),(1428,15503909000),(1429,103908211408928),(1431,140204176105679),(1432,990909025943101573),(1433,3837386660635610390535),(1435,9224471041622993944754),(1436,127558852665510),(1437,105561505751093),(1438,8486304010308852826246),(1439,4949472500775113761823840770670740),(1440,788217905452007564),(1441,959376134184804486),(1442,127008492937366),(1443,15570878597),(1444,1044960472104272070),(1445,9002970490152766840979),(1446,108864805724295),(1447,112713230516357),(1448,14899929223),(1449,1040453574142902404),(1451,69827377872990),(1452,47833453633555),(1453,8117490733720645304465),(1454,9408979022453182972082),(1455,563017030409134125),(1456,4021863141561068068946),(1457,3837386693622905561120),(1458,14227832899),(1459,1468220762757849127),(1460,269901155104287026273338302525),(1461,906210193757602915668940144678),(1462,1044928033423687729),(1464,292766964148019217),(1465,140204712976574),(1467,454914145603756037),(1468,563017030878896181),(1469,119859250946199),(1472,87971199082632),(1474,122604070322238),(1475,122601385640006),(1477,140204712960220),(1478,139105000005852),(1479,121504558719036),(1480,127558718431408),(1482,122060220809369),(1483,139102986404013),(1484,815239503753126021),(1485,118210788901017),(1487,35738289143825),(1489,959370086871089300),(1490,9003056068993060610221),(1493,554003234286264358),(1495,139102651064516),(1496,8560104498502420471974),(1499,1035925232349929606),(1501,125906229543045),(1503,140202162200721),(1504,1324083581899038729),(1505,292763115857453076),(1506,792717656788680840),(1507,125906229428372),(1508,14765695109),(1510,15369183365),(1513,1148545463832297679),(1514,544991084745760809),(1515,17114456254),(1516,1802433),(1517,70126147096801536703266948),(1518,468430992672546863),(1519,92919001432212),(1520,92919471218838),(1521,1745089),(1522,127558852731013),(1525,684616420914790424),(1529,292768063391268881),(1530,14899970241),(1531,117111747281044),(1532,118207768764551),(1533,35735805804552),(1534,122060220809351),(1536,130857454346385),(1537,1802335),(1538,563017029335531597),(1539,17114521760),(1541,35738289143833),(1544,125908847075476),(1545,968373436022988947),(1546,17114562775),(1547,1098999269652856979),(1548,130857722962095),(1549,35738154827793),(1550,125908376821907),(1551,69827377520690),(1555,923334691372802184),(1557,1062977070777794597),(1559,19949416080169151068422148),(1562,122060489285782),(1565,1783483730917580844),(1566,125906229469332),(1567,140199880654998),(1570,127005539770518),(1571,959366238378950809),(1572,1040424433796546693),(1573,1067480670338187462),(1574,981901280825409620),(1575,968373436425642131),(1576,106113140949128),(1578,47834460635158),(1580,14899847328),(1582,88859885128367218314510342),(1583,127008962560169),(1585,981897982155882520),(1587,140202498187424),(1589,792726454291046533),(1591,69824827506713),(1592,51682885672985),(1593,69826371084375),(1594,69826371051545),(1595,127006345150633),(1600,105007723020320),(1601,118211594469529),(1602,2576128491667288936085707345477676),(1603,118209446748295),(1605,47833118089224),(1606,140202162569369),(1608,103912372183072),(1609,262463237744553761983627837444),(1612,1071984270166507670),(1614,8560104494653659848837),(1617,130857454379173),(1619,19948751844240868136501252),(1621,32038674249289998237229062),(1622,15503769796),(1623,139104194724045),(1626,14899929235),(1628,454892702778335252),(1630,32039965719555534293139522),(1631,14647012045846229434372),(1635,120960574496901),(1636,959372833770766469),(1638,35738289045529),(1639,468429893160902701),(1640,959354691828908165),(1641,1035932379846656168),(1642,1463728156904374316),(1644,562985691710398512),(1645,118209446723737),(1649,69827377856604),(1650,2150190453584401461496005454520324),(1651,122604070322241),(1652,1012666085185398941849200246788),(1653,262460819671553603842240454660),(1654,68726725238869),(1655,119989023840511190087385094),(1656,122601385664537),(1657,391835709247488007),(1664,572025877991931983),(1665,14905261974123822055442),(1666,191323345494095),(1668,6612323053149729590709282486427670),(1673,121509860868160),(1674,999887083911397444),(1675,9408843893572164059160),(1686,1837536825003573292),(1688,12148064406),(1691,15369552068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122446681d10a85 0x13b42c18581077e 0x3940218c2e8533 0x178453b81350272) (w 0x4a438c801d03ee 0x60414c89e9021a 0x11644cf88070fa6 0xa442f685f5089a)) (q (w 0x160c1128585196a 0x20f440a84ed0fda 0x156429d41f7843e 0xa4622c848a844b) (w 0x28120fbc1f70edd 0x7dc0928c8d0532 0x7de40a883d043e 0x287a10fc4cd09f1))) (q (q (w 0xd4c3e942998b72 0x2bec33184af17ea 0x122a171c5810b0a 0x87c17143218bce) (w 0x135c568421f83ee 0x11aa0fbc1f7043e 0x12bc188821f91ea 0xfec2e38ca285c7)) (q (w 0x264c177435b8452 0x1f2c09e87cc86c7 0xfde25d84f88707 0x107e0c0817f0e89) (w 0x1eda1fbc4e707ed 0xb1a21fc7b5008a 0xf2424542c789d2 0x122627584f888f3)))) (q (q (q (w 0x198a24dc17d0275 0x13ac23c44a99756 0x32d45a3839c88f3 0x13ac1e4847916a2) (w 0x143e45b8ae289eb 0x32b21bfc06906fd 0x4c07483990932 0x12222a1c0170032)) (q (w 0x1146264547899a 0x17c424545759632 0x29bc44f86508b0b 0x4a409383988c97) (w 0x2d5c36484808c9b 0x4e400f81348ca3 0x1b261418af4803f 0x1e065598ab50d7d))) (q (q (w 0x1f261d8856f08fd 0x9b415d852306d1 0x299a291c2ed05d6 0x21c3a147d389da) (w 0x1e4e18f87928fab 0x4e402080430a7d 0xc7441347ed8ec6 0x19143d5487b999e)) (q (w 0x21ec1ba82830476 0xe6c1ce848a90f7 0x227e00087cc9103 0xaec14a43838706) (w 0x7bc0c68408919b 0x17a417482eb04e2 0x121a138c57d0c32 0x4aa2bec98f14e2))))) (q (q (q (q (w 0x6144be48db819a 0x1764496852a91bf 0xc6c16882cd0346 0x189c03f877a91eb) (w 0x189e0b881e3042a 0x10fe3db813d087d 0x32f22e5c59b0b95 0x13b447e477b8832)) (q (w 0x24d60c1801a91ff 0x33ba49dc4331125 0x114c235494181be 0x140a06fc0df1287) (w 0xc445c749458986 0x14f45b3853a929f 0x1bae37583a692a7 0x2b9a4abc4c708e5))) (q (q (w 0x13641de4959898e 0x36c25a867f08aa 0xef638880e101ca 0x1a6225ac041026d) (w 0x18145ae495b8622 0x38c33f495d856a 0x182c238496581ba 0x25ae2738bfc92d3)) (q (w 0x16dc2b486330a69 0x8c409d453593c6 0x78410742318272 0x284402c89d092db) (w 0x3fc39b496f856a 0x484381497581de 0x47409087368e07 0x25f60818ba292f3)))) (q (q (q (w 0x1cda4c1c0fb1191 0x19da4c7c07500fe 0x2f741bc499181b6 0x8dc67543798a0a) (w 0xddc17e8a3503f2 0xc005837906fa 0x7d45b542fd8a0a 0x187439886a50366)) (q (w 0xc19286c50cfa 0x18f428e41b385f2 0x333c5b183250366 0x24f424f82fd05f2) (w 0x4d406d80c50bc2 0x8220d9c5050272 0xa2460d42f992c2 0xa661ea829885fb))) (q (q (w 0xda192c8891085 0x11e454240378072 0x181c22c88850972 0x2a421bcc80f087a) (w 0x12e4009443d824e 0x11e424fc0370986 0x123231ec459087a 0x127e22c849f09d6)) (q (w 0x2a1439a84eb07ad 0x11dc26184b901ee 0x127c0e6860b12d2 0x22142ca43d788b2) (w 0x116424684eb09ce 0xf5c01c81cd0c16 0x73640783790c7a 0xf5e419890f0435)))))) (q (q (q (q (q (w 0x20a422c81a310fa 0xde401c864d0742 0x20a224fc80f064a 0x235c65143d787ae) (w 0x182c5a545958452 0xf3c2ca81cf0c7b 0xbc03c873507c2 0x15ec1f5857b08b2)) (q (w 0x203c1bc81cd093e 0x90411d837c839b 0x127e284854c86f3 0x165606680d102b9) (w 0x594253c4a702ad 0x18fc3c3864491af 0x3842428ce90866 0x17642ef82af10b2))) (q (q (w 0xdfa3c3c2cb05a2 0x117431e493d822a 0x1cd422e84768c7b 0xfac1f080791686) (w 0xe843e2857b0c16 0x25a62ee851f12c3 0xd24099841f06ed 0x25a448782a703c6)) (q (w 0x6fc0d388b10622 0x20740d187c50c16 0xa2a099c50d0fb6 0x19fc363811700c2) (w 0xddc12c86c30d76 0x3840c0896986fa 0xc6c15782ad05a2 0x1ff441e87ad0266)))) (q (q (q (w 0x207409e88450346 0xc6c36f41338fb6 0xbec66a499f8ab6 0xdd457883a704be) (w 0xac433949a583fa 0xac61d386e30cfa 0x19c01381810275 0x5ac3fe883d0562)) (q (w 0x1f6c0d181cd103a 0x269413e85df0076 0x156c2ee851f107a 0x68c192803b0fb6) (w 0x8c43748a98934b 0x3422118c3711622 0x75408881d90dda 0xe9c1588c2f0dc6))) (q (q (w 0xc5411881fd15e2 0x147c0b5899f134a 0x164c2c881330ab6 0x21140d187fd107a) (w 0x73440e880f027a 0x1774192803b0fb6 0x31433a41338bbe 0xbec12f86c30cfe)) (q (w 0x80c0fe8067199a 0x68c3fe883d02d6 0xec405542318bbe 0xac60f886071246) (w 0x19f418a82fb1815 0x211441e85970e42 0x73440e880f027a 0x4cc192803b0fb6))))) (q (q (q (q (w 0x76423f848485f7 0x1af41d8856f0222 0x191c35f831b06e2 0x9f417d8419156a) (w 0x4f4422883d0462 0xec3ed81cd103a 0x20a415885df0bb2 0x203c192858f0266)) (q (w 0x80c02f87f28223 0x68c15881110506 0xc9401d87db101e 0x44609988290b1e) (w 0x19fc08b8a3910b1 0xdf41bb82590d86 0x38420c818106f2 0xabc15682d10c7e))) (q (q (w 0x1eb40e087c50636 0x20f409988290222 0x4f442281a30ffa 0x1f6c0e6881d101e) (w 0x2c52088c3250076 0x4ce18887c50c16 0x1764088864516f2 0x2074407813d108a)) (q (w 0xc9401d87db039a 0x68c4b881328223 0x1f6c088813d108a 0xc940e6881d0076) (w 0x6041be4133901e 0x8c601d87db0266 0xac63d682b111b9 0x6cc2c8889b1151)))) (q (q (q (w 0x12143e484331052 0x4d407581d908ae 0x322c0318067022a 0x1ff441e81f10562) (w 0x163c0d1811112e2 0x2074407813d108a 0xec3ed8325039a 0xa9c4b083d68563)) (q (w 0xac43d681c1037e 0x25c43e283770692 0x4f442281a30222 0x207401d87db101e) (w 0x6040998325039a 0x193a099c03b0fb6 0x76426b82b1898e 0x19d4031806701d6))) (q (q (w 0x1eb414487591916 0x68c08889710ffa 0x1f6c407813d108a 0xc940e6881d0076) (w 0x17c3c142318462 0x105c3c68c8b1066 0x4cc11881c11052 0x4444b887c5056a)) (q (w 0x203c09e88450346 0x73440e803b0fb6 0x1dc39a4111864a 0xa2410188dd183a) (w 0x1d64045805f0f5a 0x4ce0d1802f010e 0x73607e88e30289 0x734118c4c7006d))))))) (q (q (q (q (q (q (w 0x4443bb8133031a 0x592099c325101e 0x51a0e6c15f068e 0x3f4118819711c6) (w 0x4443bb81330fb6 0x139c61a4111901e 0x23d428b88288267 0x231c2a983a105a2)) (q (w 0xc6c07288430002 0xbee1e78cac8463 0x11d2192c0fd12ad 0xd1e305845d01ee) (w 0xdc611c823705a1 0x53423a8031148d 0x634263832513ca 0xf2c0518966874f))) (q (q (w 0xfac50c883710b6 0x1d5c2b3879b010e 0x16c441888fb0306 0x9f41a982550cce) (w 0x197c43d855684ab 0x1be42828725044a 0x2f342068559104e 0xf3c44080ad1062)) (q (w 0x2d4465a8863077e 0x270409281330922 0x20e41a984e509ba 0x135c3d5865d0ff2) (w 0x206c22784d4844b 0x1e6c284873314ea 0x17321ebcbcd0ade 0x167435785ad10ce)))) (q (q (q (w 0x4cc43180ad0cce 0x156400089ef1036 0x15bc5e683d71062 0x8941a9865d0582) (w 0x1b1469643d78f56 0x10342ea87070a3a 0x954569866512a2 0x206c0998863015a)) (q (w 0x156c0d5800113de 0x8941a983d7104e 0x8963d5865d1072 0x174a12ac18317e5) (w 0x56423943d78aee 0x130c1d585030852 0xf5c3e080010f6a 0x4a0acc5d30aa6))) (q (q (w 0x2fda1ebc4990792 0x132c04b43b7876e 0x9e4051409787fe 0xffe0ca850284f3) (w 0x1266091811f0ec9 0x186213bc2770465 0x1adc281416382c6 0x64428145179376)) (q (w 0x18665a387648aaf 0x6643af893d0e85 0x94c13b465f832e 0x9de18185d30ba2) (w 0xe120b7c16f1091 0x275424046e3919a 0x35a376c4e316ae 0xeac09842bf857e))))) (q (q (q (q (w 0xc4451887ae8e0f 0x9e622382788f07 0x10fa223c85510a1 0x18e40b187c107ee) (w 0x1f2601388a68f1b 0x195a35bc6b709f1 0x15ec60047838f06 0xec26487828fe7)) (q (w 0x10fc28b817d0b42 0x145e31c81630f82 0x1e3428b85470261 0x18e40b187c1087e) (w 0x2bfc27686b68a2f 0x1f0421f85170f8a 0x1d020b1c63902c6 0x130446286570676))) (q (q (w 0x145e16188b70262 0x151e2de84f311f9 0x199214cc55f0531 0x49c17546618cc2) (w 0x116458e46b7857a 0x1e0e0808a208e83 0x12623c6c1011661 0xaf44d744998102)) (q (w 0x22c040887d0eca 0x126624c84590e82 0xe6a41bc0fd1191 0x13f40a481010e82) (w 0x1164092848f0932 0xa3e083828e891f 0x13ac24cc4c30261 0x13ac38344fd8946)))) (q (q (q (w 0x13f627e847309ce 0x11cc24683b30c99 0x101a383c4fd08b2 0xf5c1d984ad01a2) (w 0x12345fe84ad88b2 0x11d423985e30642 0x13f627e8459098e 0x13f627e84c30e0d)) (q (w 0xa3a058c4d70161 0x58c3e147078e82 0x13f638384fc90a3 0x12b2383c23906f5) (w 0x11d423985e30756 0x25cc3a0848b051e 0x12e424c428f88b2 0xecc3268af28933))) (q (q (w 0x4407c8096895b 0x1fb46494741831a 0x264242ac5051572 0x18cc347486781c2) (w 0x1c8a43dc5d10cd2 0x12da462c121023a 0x2c3a123c303048e 0x44c30a44b78bca)) (q (w 0x43c65f4615821e 0x66e0c8819a821f 0x23263fc813d0fb9 0x1292466c3d30d59) (w 0x14245d2446388c6 0xc0c16d44a58c12 0x3541704303856a 0x33e30480cf0606)))))) (q (q (q (q (q (w 0xc3445880cd05c1 0x142406785f70612 0x8ca067c609056a 0x182428481e9174a) (w 0xad441640d5819e 0x94c16f430381aa 0x94430481c50a52 0x142406780d50606)) (q (w 0x142446640cf856a 0x166c1cc852681ab 0x1824284888301aa 0xb543ec40d5819e) (w 0xe6a129c84504a3 0x152c2a481ed1106 0x16dc181c0cf0a12 0x14240f6800c861b))) (q (q (w 0x187404e400d856a 0x3439b87350e66 0x35418185ad019e 0x362848883061a) (w 0x4a04ec3d90d59 0x3561cc83b90b72 0x71c1fe84030a85 0x8cc47880d50a5a)) (q (w 0x15342a481e9094a 0x33c30482b50a62 0xf3c284800d013a 0x117c48d400d801a) (w 0x362af800c819f 0x27b206ac2d50ee9 0xfc450143038242 0x1da2186c2b51296)))) (q (q (q (w 0x1eda252c767008a 0x14b63da87c10002 0x1ab640580451031 0x1942019c0330851) (w 0x2d5c299876d03c6 0x422785530902 0x10e424b88f68a67 0xdd4332866304ba)) (q (w 0x2de420c86391526 0x194618d88610c3a 0x20b625c84c30565 0xbb410b82bb06e5) (w 0x15ac313808b188a 0xbcc0c5437383c6 0x31c20c88748317 0x125c30e88610c8a))) (q (q (w 0x212421c861d0c8e 0x18cc0ba40c79446 0x9b449441758bd6 0x1eba136cac313c6) (w 0x8ec322487597f6 0x2d5a471c31d06ea 0x1e22132c84904ca 0x4944bc4789898a)) (q (w 0x2266305889891e3 0x193a195c6010655 0x18c416348f7899a 0x117e22f896a858f) (w 0x25a47ec56f1721 0x91c13b40978022 0x111e279844684ef 0x2c220c5c57f0315))))) (q (q (q (q (w 0x182406044f38b02 0x246e2b789308183 0x1e02250c0db0941 0x15543f64781952e) (w 0x21562aa88548fdb 0x24c64188555104d 0x104c09b88a318a9 0x228e463844f08d6)) (q (w 0x212c0018433114d 0x1f0a451cc551146 0x23d24a8c77501ca 0x42a980e5107e) (w 0x18fc2c78c2a907f 0xc6c1d084670a6e 0xd601a81cc8a6f 0x125431fc4df0da1))) (q (q (w 0x1874631853315d2 0x317c3ba876f0796 0x157438f80450c4e 0x2e4298850d03e2) (w 0x1b4635780010aa6 0x1ddc29a8bd31a2d 0x142435786d10c4e 0x18fa29ac0010aa6)) (q (w 0x1dbc30e853315d2 0x2e402287750eee 0x22c3cd83048c4f 0xc14466873a860b) (w 0x14ca182c0010aa6 0x1dd43bb862709b2 0xc16022830502e2 0xc1456182050589)))) (q (q (q (w 0x14242a985350386 0x40f8855d0e3e 0x3152162c5310a1a 0xc1662f83bf022a) (w 0xd2408682ab0bc1 0x113c30e8a2318aa 0xb1618282c48557 0x2ba42c183970da9)) (q (w 0x137c639861d0556 0x12044e0844f0902 0x1434227804508fa 0x127c1df865d0a62) (w 0x154c284854b0b5a 0xcc35742ab8002 0xa7c38a40338b3a 0xa7c0868284860b))) (q (q (w 0x14d627185451096 0x113c29a84d50fb1 0xaac28480010aa6 0x89406a42ab808a) (w 0x35602287c30fb2 0x18d4191815502f1 0x3416280d502f3 0xfcc022859d015a)) (q (w 0x2c4c155859f0466 0x35600085530a12 0x11a42358a970f91 0x113c37680d4844b) (w 0x35628480010aa6 0x231a155c4e30d45 0xe00180c5114e 0x138c26ac8950d45)))))))) (q (q (q (q (q (q (q (w 0x33b45b484508a6b 0x113c1f784b1161a 0x4c1cd862487df 0x15165428019002e) (w 0x15141d684cb0065 0xb14284800d07e6 0x18c4469403381aa 0x8cc14a8714858b)) (q (w 0x1ddc11887db02f2 0x211430784bd0efe 0x154c2848b13008a 0xcc16287c50002) (w 0x140a019c00d01aa 0x156441840d58946 0x1564057876c82f3 0xdec0be8d14852b))) (q (q (w 0x1f442ac87968a8b 0x14ac1d085450abb 0x174c13d829d048a 0x19b41a487170b3e) (w 0xb1e163863109d2 0x216c0ef45458aa6 0x15645e687ab02f6 0x1dda2c1c8310eea)) (q (w 0x189e0c681930e12 0x14ce3bb84e30a65 0xed4299885b17c1 0xcc2a285830c4e) (w 0x14ce0008045089e 0x1ddc313c03b0e11 0x113c2a2853302f6 0x402280330b06)))) (q (q (q (w 0xec507855c8a67 0x113c2a285331246 0x402280330b06 0x2ba468085348a67) (w 0x113c41985458c3a 0x2d5a2c1c4950066 0x4271827f84fe 0x228a2c1c583089e)) (q (w 0x364235846d0966 0x1f6c11887c5187a 0x45442584d717ea 0x1434227860f097a) (w 0x44918533092a 0x12562c1883d0066 0xb5402280050fb1 0x211441885590f56))) (q (q (w 0xcc0008045092a 0x154c22782c70a66 0xa32163c0330002 0x16f405683ad04ce) (w 0x1c5c3c5449590f6 0x99c34782050a67 0x2b41d686af11fa 0x77a24ac49509de)) (q (w 0x77e5e6808b1476 0x254226cc4d911c1 0x2ca2c1c0d9187a 0x77c26c85830d2a) (w 0x154c2278495108a 0x1eac3fc8839058e 0x401988310ab2 0xc143e841df808a))))) (q (q (q (q (w 0x1abc0744305851a 0xa3449281c50b7a 0x33c4182883f0f76 0x42a9876d1066) (w 0xc160ef82c70066 0xa7412286af0565 0x167c49285d30b7a 0x15642a9828d092b)) (q (w 0xdf44ad87c489b3 0x1d643ed81850462 0x1b743f9827b0546 0x1a622c1c1df0c1e) (w 0x183c11887c505ee 0x18d400287da8c6b 0x23f4542463583be 0x18d42c182930b82))) (q (q (w 0x156416387ad0eee 0xba22c1c001060a 0x64119812b0576 0x1a3a2e0c4ef0816) (w 0x1abc47e82050f16 0x154c2ac84950b82 0x1d722e0c6a909b2 0x135c38b85c118e2)) (q (w 0x11f42c1849509b2 0xc142ac82c70aa6 0x9fc26a43058002 0xfbc5748d0109c6) (w 0x4182865d0c3a 0xc160ef850d089e 0x11a41df83a11a6d 0x140c26b84af0902)))) (q (q (q (w 0x68622781970342 0x11a415984af1489 0x34dc49183a1075a 0x120413f83bf07be) (w 0x77c1638033089e 0x9fe0008559060a 0xefc29b869d18a9 0x9c0bd8d370aba)) (q (w 0x2a423584690742 0x154c22781a104fe 0x418281df0066 0x315435088c6804f) (w 0xf7c0bd83bf0742 0xa520bdc3050153 0xc14096800109ae 0xcc013817b0f46))) (q (q (w 0x12cc21586a282f7 0xe841d6846901d2 0x5ec24083bf1a6e 0xb1c286844f07de) (w 0xcc013882b03be 0x40028410804f 0xe844884033804e 0x42a988c7026e)) (q (w 0x28320bdcc55077e 0x11fc1f281850112 0x6861df84110aa6 0x9a444e88bf07f1) (w 0x12cc0c081390086 0x6841d084690962 0x10cc0bd80e301ba 0x113c62a884b0726)))))) (q (q (q (q (q (w 0x9c49880331176 0x1142019c001008a 0x12c467683ef0a2a 0x454019417b8002) (w 0xcc054858c8067 0xce00080270822 0xefc62a810d06e5 0x19aa054c03307be)) (q (w 0x5d43b081831156 0x249413d841b0e7a 0x5d62db8ac30fe6 0x5ec3b785310555) (w 0x3404013876b0f22 0x1dd401981750eee 0x154c054844f008a 0x2d8467140a98002))) (q (q (w 0x5ec2a24175844a 0xcc298844f0343 0x156c3d541df8cba 0x2e1c27c4225904e) (w 0x17246258423077e 0x77c46e85b7064e 0x11423280a9044a 0x9c0008553089e)) (q (w 0x236419340a98066 0x9a62d68c7483bf 0x9fe05482a30dba 0x413f81a10449) (w 0x14c4013844f008a 0x1b320d0c65d0066 0x18740698b79062a 0x8fc3b88d02844b)))) (q (q (q (w 0x89432085970476 0x67c39085e10006 0x208446086cf0df2 0x187457481750f9e) (w 0x4227817b1a02 0x34043c885348007 0xcc298844f02f6 0x2a402282510cba)) (q (w 0x1f9400141758342 0x1140d08175104e 0x2a40198531004e 0x24a4135854a8007) (w 0x1c5c33541758bd6 0x2b0c4928175033f 0x42a988290b6e 0x6860198003004e))) (q (q (w 0x2b0c0ba8cf113c5 0x2a400085530b6e 0x138445442258066 0x322c62a884b0086) (w 0x20f42988687021a 0x211430782310f8a 0x2a400287db008a 0x9c00088dd0066)) (q (w 0x894422879102f6 0x5ee0d080450006 0x1f6c1188bb10f89 0x211414e81e3000a) (w 0x154c022860f11ba 0x2a401980270002 0x2492001c17b0006 0xcc0bd80030b6e))))) (q (q (q (q (w 0x150a001c0010aa6 0xbec14c8999075a 0xe7464140058a62 0x11440140278736) (w 0x5ee11b851c8067 0x1f3204fc09f05cd 0x6863eb87cb0006 0x305a112c56504e1)) (q (w 0xee4055423181ea 0x11409e88048157 0x9c6266855684a3 0x20ba13fc1831461) (w 0xa56409825110fe 0xc4419e827f0fa1 0x1d442768833116e 0x133427c829504e2))) (q (q (w 0x9fc24480e884ff 0x3a614a84cd07ee 0x2d5a13fc433157d 0x8ca14ac431085e) (w 0xc6c5cf42998442 0x17cc15d82988557 0x1eac09e879c8533 0xc1621280be858f)) (q (w 0xcf61f0841d1691 0xf5a1c9c4c71791 0xb5440d43b998b2 0xc092881a87cb) (w 0x2224001884087df 0x3fc07787328823 0x24c02880b4883b 0xf6a05ac0570542)))) (q (q (q (w 0x17d44d944258ace 0x12e4438442f8f06 0x40c1d3443188b6 0xd4c12a444f8c16) (w 0x3fc07786d688a3 0x4945ef4469856a 0x113c40684111036 0x1ccc1e883de88ff)) (q (w 0x104440d80ff01de 0xf7e23f844f101a 0x2034208820b1035 0x10743c7447f889e) (w 0x2034208881b08fe 0x1184502441d889e 0x120650b884088ff 0x120422783ef1019))) (q (q (w 0xa240ca875687df 0x12060be884511f6 0x27a42f384690619 0x1f6424083ef140a) (w 0x113c40684111036 0x65c1ef841d0f56 0x155456243df883a 0x10760f188e487df)) (q (w 0x113e3da85fd0f81 0xa2412a81410401 0x17a452788a10f5e 0x1e543ea805f08ea) (w 0x113c0458c1d1216 0x1dc3b2845d01e2 0x1ed20a0c7b50102 0x34a0a0c141098e))))))) (q (q (q (q (q (q (w 0x1402227c593199e 0x9b2240c9450d22 0x9b62db866f124a 0x30ea057c4ed015d) (w 0x4542434495951a 0xa5e150829689ab 0xfaa26cca0f0f89 0x1afa270c3b50106)) (q (w 0x14d61a88515951a 0x312229bcb5901d5 0x62c32341bb8376 0x14ba0c5c61d19c6) (w 0x88c0f1856904d2 0x4b403587c303c6 0x1e5432f85028447 0xc9a111c2230892))) (q (q (w 0x1ac2b383f30a12 0x130c24c85b9025a 0x1f0400187b50446 0xa62111c7c51112) (w 0x2d4430c42698bd2 0x266c30c42999336 0x2d5c2d6854f03da 0xf3c2b3829909ae)) (q (w 0x1f1411188510f6e 0xa6627584908447 0x179c055432787aa 0x16740928b9516a6) (w 0x2d5c2d6898a8157 0x1f142af80ab09ae 0x49409983270262 0x2c2055c2230ebe)))) (q (q (q (w 0x270c3b28b53057a 0x4943e288c30416 0x1f0a058c2230ebe 0x1f0a055c1630156) (w 0xbb2193c16309b2 0x3c43b281ed137e 0x1d7c3e28a4f028e 0x18ec23b44498446)) (q (w 0x112408083bb1386 0x181c19388c309c6 0x2ac3db80030f6a 0x58c3e182230ebe) (w 0x2ae3e288890f82 0x12bc527878d1991 0xc4414f8647050a 0x230c1a489a30716))) (q (q (w 0x187450789db0f5e 0x1d7c24787b70f8a 0xa160b187c30446 0x49405889191689) (w 0x2ac48582850a5a 0x1f043e281630f86 0x7c4111875f1112 0x1fc63581488157)) (q (w 0x2e6c29183d90eca 0x1e540f18171024a 0x2c6111875f0156 0x1e5411183730ebd) (w 0x283c3d741718156 0x1fc0808c51050b 0x14b43e18171149e 0x1f1405887b7087e))))) (q (q (q (q (w 0x2ac3ca88890f82 0xa12058c2230ebe 0x10fc03f87c3083a 0x1f140928a4f0f6e) (w 0x2c42a988890f82 0x2ac3ca82230ebe 0x1d7c055879506e6 0x78c3a980ab8446)) (q (w 0x1b9c12483dc8163 0x158c05381bd0422 0x2db2080c1e318be 0x60443a837b00be) (w 0x274463b87af0692 0x293c3b2875f057a 0x15ac42780a70376 0x2ac058810d0202))) (q (q (w 0x17cc4fa40a783c6 0x26842a481ed0bd6 0x29c05585670b6e 0x121c26b826c8163) (w 0x3ac33a4101822e 0x1edc2ad80010f62 0x29c3ca88890f82 0x7fc15e8976822f)) (q (w 0x7403381ad0eca 0xf4c5ac8101022e 0x1d7c2b380b1077e 0x1edc3ca855b0156) (w 0x2c605388890f82 0x1f0400081411431 0x19c2080c7b71112 0x3c431880d70956)))) (q (q (q (w 0x1d9409882bd08ba 0xfac1d983ab149e 0x50408083cb07a6 0x16dc000852d0ace) (w 0x1edc3ca855b0156 0x2c405388890f82 0x1ebc2b381ca8163 0x4c2058c0ab0162)) (q (w 0x2f4c2db82c51316 0x1ee428480ab0ac2 0x13b458d40b18162 0x2c605880d78156) (w 0xa4427c83d50931 0x159c13640f189da 0xa8412a87428203 0x13bc09885a502b2))) (q (q (w 0x3c43db82c50202 0x1eda078c7950f6a 0x1ebc078800301ae 0x22243e0871706c2) (w 0x2ac05380b10692 0x1f0c2a38516814f 0x1fb465540ab8452 0x1ee449385051402)) (q (w 0x16b42f185eb0442 0xd3c337866d0f2a 0x1ec43de8349092a 0x1eec0c0828d046a) (w 0x2c644487c1014e 0x2ddc1d2864107dd 0x167c13040d790aa 0x40613e86be81e3)))))) (q (q (q (q (q (w 0x1ee40788795151a 0xdec1bb827b01ae 0x6045778a770162 0x1eec3d887bd0ebe) (w 0x8d444487c1014e 0xa3405580af051a 0x163c2b885cc8157 0x2a3467187b90f2a)) (q (w 0x2c635f86f101ae 0x12bc55a8c051351 0x9543a1819509f6 0x288c42484dd11c6) (w 0x18741a987b10f2a 0x290c0c689c281af 0x1f1405387bb01ae 0x12342268cb50156))) (q (q (w 0x2c206bc851024a 0x2bbc54e85ad0b5e 0x58c3e1861d1446 0x9ec2928a770472) (w 0x35c3af818111f6 0x1ef405587c506a6 0x1f0405387bb0f62 0x246442840ab9112)) (q (w 0x77a058c4ed0f8a 0x2aa06bc3bf0a26 0xc3db40ab8162 0x2ae44487c10156) (w 0x245a058c0c50bc1 0x283c3db40f181f2 0x1ed427e843f0f86 0x45e05588890f82)))) (q (q (q (w 0x135c0a0c4c709f1 0x58e05587b502b3 0x1ed40b8c18d0901 0x11e424c828e835b) (w 0x1f1405587b509da 0x5043da41bb822e 0x7c38d41cb8156 0x226c20681df890e)) (q (w 0x13bc0988181022a 0x1edc0ec81cb09d2 0x1eec3de875f0376 0x58c08b87c5014e) (w 0x45c0b887c4814f 0x29e05587b5014e 0x2ac08b81ad0f89 0x4540ac8482822f))) (q (q (w 0x11643db875f089a 0x2ac3da8117014e 0x2ae04a80ba814f 0x29e053803b0f5d) (w 0xa601180290405 0xb6208bc58515b9 0x91c2e741319122 0x13bc2de866f02b3)) (q (w 0x275c25d84c91632 0x58e3158b8d0b36 0x5662d081590cad 0x5620b8c2ff014d) (w 0x90c4f18b1909ee 0x18ac5b982c50b6e 0x12ec2648b1882b3 0x6ee2098932835b))))) (q (q (q (q (w 0x72e27484ef1631 0xc3208bc3cf022d 0x4f401941ff8bce 0x88618482328067) (w 0x4fe305813f085d 0x2032111c2b5188d 0x21ca11cc81b0822 0xb240fd42438742)) (q (w 0x98618b8a9a83f7 0xf8a142c1031119 0x13b4146428f805e 0xa7e37188528523) (w 0x2f9216cc4230b55 0x2a43b442ff8ace 0x10945a740a98ece 0xfec007808107d6))) (q (q (w 0x274c0534309875e 0x35606a8500864f 0x203a1b9c0e50cf5 0x30aa1c5c81d0006) (w 0xc62643af8742 0xd7405343d59632 0x14402782ec86bb 0xfee1cd83e087b3)) (q (w 0x107609481270c9a 0x64212c39907c1 0x107409983d7002e 0x4cc1eb442f89ea) (w 0x5a21fc1271336 0x1126094845f10c6 0x117e40980031009 0x29a23bc8d702b9)))) (q (q (q (w 0xcdc09843398672 0x8fc1684131912e 0x120658b8238866f 0x2eda1efc3df0ee9) (w 0x27441c2843b0836 0x9461288812870b 0x196a019c0331021 0x18841a6441b8626)) (q (w 0x121e33f834d86a2 0x195a246c5d916f1 0xc74362448f899a 0x123624682cc8933) (w 0x12ae34b84af05f1 0x4a26cc3671399 0x140a27bc4cb097a 0x13ca06ac0d50e02))) (q (q (w 0x4145364435886a 0x144e20e887c89fb 0x145e03e80730e69 0x514078806f0739) (w 0x13dc2d4839a81e3 0x14b600b89128a47 0x30e18f80c30c89 0x155a2a2c4c70461)) (q (w 0xcd405345498996 0x173c30d892e866b 0x2524053455d8cd2 0x159621583c48ac7) (w 0x29a2b5c959014d 0x19d43cf41098212 0x26ec4dc82b28b07 0x16fc60c866a8b0b))))))))) (q (q (q (q (q (q (q (q (w 0x77e0ec81de8b57 0x29a07dc0fb014d 0x13b42c142b98572 0x160e01d84f90f2e) (w 0x170641c813d100d 0xdf45bc82370b11 0x29a11bc31906f2 0x6e4053433f867e)) (q (w 0xb7616e80a68373 0x29a170c2e1014d 0xccc05342db85b6 0x40e08180a68667) (w 0x29a16fc2df014d 0x211c05342d785ae 0x41608280a686f3 0x29a079c0f3014d))) (q (q (w 0x3dc05340ef81de 0x3fe07f80a681ef 0x29a085c10b014d 0x181405345898bfe) (w 0x1766160860c8b93 0x29a2f3c60b014d 0x6fc05345e98c12 0xad615a80a6837f)) (q (w 0x29a15bc2b7014d 0xcbc053432d865a 0x7060e080a6865f 0x29a0e2c1c5014d) (w 0xb040e441c7838e 0x73e16081ce8393 0x29a1a1c343014d 0x21c405343418682)))) (q (q (q (w 0x17fe43580a68bfb 0x29a302c8bd014d 0x26340534609926e 0xbde17b80a68c17) (w 0x29a306ca11014d 0x252c05346118c22 0xfb61f680a68c33 0x29a31acc3f014d)) (q (w 0x2b6c053463b93f6 0x190656080a68c7f 0x29a207c40f014d 0x2a8c053465b9602) (w 0x19ee45880a68cbf 0x29a348c865014d 0x23540534417882e 0x1a5e59f80a68d2b))) (q (q (w 0x29a34ecc13014d 0x285c05346a19776 0x1aa637d80a68d47 0x2f6a366cc9d014d) (w 0x30f405346cf8582 0x1b565e380a68da3 0x29a36ec997014d 0x2e6405346e3989e)) (q (w 0x1bb64e580a68dcf 0x29a37dca3d014d 0x1a2c05347019012 0x1c5669880a68d17) (w 0x29a0a8c151014d 0x1a1c05346db8db6 0x1a6634c80a68d0f 0x29a26dc4db014d))))) (q (q (q (q (w 0x14e405345878b0e 0x30606080a68a73 0x29a38dc883014d 0x246c053471f92fa) (w 0xa9e15380a68e43 0x29a1fac3f5014d 0xb04035416782ce 0x1d0e4c180a680d7)) (q (w 0x7321a3c347014d 0x1c0c05341cd8582 0x18f631e80a68e07 0x29a3a8c899014d) (w 0x2574053475392de 0x3600680a68ebf 0xd2186c30d014d 0x10c405340358582))) (q (q (w 0x10c651f80a68583 0x29a234c469014d 0xf7c05342238446 0x1d9648e80a687bf) (w 0x29a3b8c975014d 0x7fc05344818902 0x4fe09f80a683ff 0x29a27ec4fd014d)) (q (w 0xa1405341318262 0x29e53f80a6850b 0x6c61d288d10361 0xe9623685df1299) (w 0x202a011c0230042 0x1b4c16847839112 0xeb421446d381ce 0x3844834429812a)))) (q (q (q (w 0x1e3644488188f17 0x1e0e3c180451025 0xa9a3cac1a305ad 0x9cc05e42a78b0e) (w 0x2f617b819104d6 0x1e6e4dd82870a05 0xff224cc3150931 0x223458e8bc901ea)) (q (w 0x1ebe21f87a388b2 0x13e23d8c3810ee5 0x116423c801309ce 0x135c44047a38f46) (w 0x1cea3dac3531092 0xe645d747b7804e 0x1cd43da87b98e66 0x2c743d1872d182a))) (q (q (w 0x11663d7803b08b2 0x1162106c61d0419 0x4cc0094459898e 0x1e8e3ff802f0d5e) (w 0x5ea3d7c0ff05ad 0x114208417b8476 0x1ed600287ce8823 0x266c28985fb0e59)) (q (w 0xbfe1e7856705fe 0xf8a2fdc1950dcd 0x17a433d47bb8742 0x65e0cb835c8cf7) (w 0x1cbe4dd872f0a05 0xeb42ce856f0a4d 0x165e20c85968f7b 0xfaa3e0c0630405)))))) (q (q (q (q (q (w 0xec3e647c38ade 0x1f260c6814c8f8b 0xc4418d848f1035 0x20407c87c8891f) (w 0x1f2447882248f93 0x1c0447842259032 0x1f2643f88188e03 0x19ee18880fb0cf5)) (q (w 0x1f560be80fb0285 0xddc3f9c34905c1 0x1b744c7867b0faa 0x4843b886d48dbb) (w 0x80236ac1c10dba 0xbb40e8874300be 0x1b7614483750692 0x1d34037877111d1))) (q (q (w 0x3440985590dba 0x19ec36a879f0e02 0x654380814b044a 0x204c2ac86dd0e9a) (w 0x1b543cf8701001a 0x1be3e282250cf6 0x8bc41181ab0b2d 0x10ec14f421d843a)) (q (w 0xe7403c83ea845f 0x11c44b182310d9e 0x131c2b783b10c0e 0x18f42b783fa8463) (w 0x1a4214fc3b10462 0xa7a1fdc71b0be2 0x8c41fd83b100a6 0x116c29642318ade)))) (q (q (q (w 0xfee1f9829f88ba 0x167c29582450ba5 0x12321d8c56f0762 0x3394167443b8636) (w 0x104416341f583ea 0x116e01d8796858f 0x1e5a22eca450f59 0x131c5f1845d141e)) (q (w 0x117622c879f058e 0x187401d89890f2d 0xb1e22c879f058e 0x3642c180fd0eb9) (w 0x13e427482b3111a 0x117441682c70f5a 0x7160e282de858f 0xb1c22ec8890f51))) (q (q (w 0x12e0258caa858f 0x1612189c3130d71 0x22441fb8311033a 0x241420887ab0f3e) (w 0x22420cec2c70f3a 0x67422d4471902e 0x67460a87ac833b 0xc2b687a8833b)) (q (w 0x1e740ce879f08b7 0x4140b2419d858e 0x18a41b9448d8122 0x68c1d2437381ca) (w 0x39429385290742 0x149e3838376874b 0xfe626e84e507f1 0x95e54e82571755))))) (q (q (q (q (w 0x1e720cecc030339 0x10ba22dc2c708b6 0x15bc27a84f70996 0x67622d879f033a) (w 0x12f4159812510c5 0x254a22dc77f0996 0x14a637787290b6a 0x1eb41598817116d)) (q (w 0x13e427384ed09d6 0x1e5c22d875d099a 0x12641fc452b8076 0x9743c883770cca) (w 0x60430e88fb1446 0x1e843cc87a506a6 0x1d74163879d033a 0x1eac01d879708b6))) (q (q (w 0x111a0cec7ad0a56 0xacc223c3d70b7a 0x13b427c84cb097a 0x1a1432b419d833a) (w 0xace26688ff0fa6 0x195a0d8c0e70361 0xc22e445b8686 0x6743cf82c70f3a)) (q (w 0x26ec4dc8a84833b 0x139c3fd42c787ee 0x11cc42d81fe88bb 0x88c08185fd006e) (w 0x126634086ea806f 0x266a243c85d090d 0x49c39d43dd87ba 0x161c173452b990e)))) (q (q (q (w 0x1c243ba452d856a 0x16bc26f84368b07 0x160c3bb4295852a 0x10dc09e84a4886f) (w 0x8c42c6443788fa 0x1a1c37d852a89bf 0x137c00689030a57 0xad42954583856a)) (q (w 0xb601689848a57 0x16b408bc567022d 0x16164248a2309ae 0x165e1a480030ed2) (w 0x178435e80c508d5 0xc5435f89a9093a 0x16c42c885930636 0x21245118ce310c2))) (q (q (w 0x2e42cb876d0a0a 0xec3b083490ede 0x25fc57240c58c3a 0x16bc2d8844f0de2) (w 0x14144248a2309ae 0x1dbc05c876d0b1a 0x12bc28687610692 0x31400187690b0a)) (q (w 0x1cf2062c03b0692 0x138403e819d04aa 0x32d45a8873b0ffe 0x1da433284d70ade) (w 0x3143b5861d0006 0x31601d87610692 0xad42f3810905b5 0x1d8432383110636))))))) (q (q (q (q (q (q (w 0x3143b3861d0076 0x137e29884de893b 0xc6c21b856b0ed1 0x34a270c65d0ec2) (w 0x127424b84e10ef6 0x2e44248a230b5e 0x1d9c01d83490ede 0x23e40ce4497818a)) (q (w 0x2a74131852b0cbe 0x179c27987690212 0xc4418a831d086e 0x288c06384390ca2) (w 0x1d843b780b91092 0x98e3b6861d0cba 0x194421b85830ed1 0x3143b3849704c6))) (q (q (w 0xec3b083490172 0x1a640ce40c58cba 0x142456f80a884c7 0x240c3478b22892f) (w 0x127224bc497093b 0x1cea1d8c4970762 0xed4643821907ba 0x6f4133859f0152)) (q (w 0x163426f82690d1e 0x154c1d8876d123e 0x1ddc38b836506ce 0x12bc2ae41bd818a) (w 0x319c134c4ef04cf 0x2fc02680a304f2 0x9ec39e809312be 0xddc1ba817d0306)))) (q (q (q (w 0x9e413481648763 0x2fc02686db0146 0x1cf4049819112be 0x1c5c1d8831b0622) (w 0xd24062877706ce 0x1da2051c03b0ec2 0x1b6c3b38c870002 0xad41b38587082e)) (q (w 0x1cf414b80a282cb 0xc6c0b2819d04aa 0xec3b083490762 0x1ddc38b836506ce) (w 0x2072051c1bd018a 0x261a022c80f008a 0x58c40e8b8d0c36 0x135c266803b0f9a))) (q (q (w 0x1f3412d84cd09fe 0x3160b1881d0076 0x22420b1ca570b9d 0x672062c0c5099a) (w 0xa8c0ce41658432 0x7060e0819c837b 0x86607782b905b9 0x18ea12dc6e70ea9)) (q (w 0x48c3fb4269824a 0xadc187411f823e 0x178c2f782da8247 0xa8e2b9819c852f) (w 0x67215bc5590001 0x15e40ce407580ea 0xe9e07e83a68763 0x174210ac2150339))))) (q (q (q (q (w 0x333a1eec66b0e0a 0x8f436c82cf0bba 0x125e21c84f2847b 0x108e25184231631) (w 0xad417381dd05ed 0x13bc0558c62893b 0x9d4139866f09d2 0xad41778bb703de)) (q (w 0x2ac1b38b3c8157 0x91450d40ab856a 0xcfc04987730c16 0x91615a87170146) (w 0x5545eb890d002d 0x2d449482330246 0x14402b81e705ee 0xad4055824505de))) (q (q (w 0x254205864e80af 0x1dca055c4c7016e 0x2ac3b380030d46 0x4a402a804f0ed2) (w 0x2fac0c1873d00ae 0x11da027c17d0cba 0x8ac19f80930b2a 0xb9c05e82da80ab)) (q (w 0x1d9a055c717056a 0x16242f387730006 0x1cec09387690156 0x1dca055c0b70122) (w 0x2d62c485e70152 0x151405486130ee5 0x2d639d8127016a 0x55616f8b4105ed)))) (q (q (q (w 0x13b40aa85e30cd9 0x2d44ca8091005e 0x15438b82b50156 0x24a40508c628157) (w 0x13b42cc80a18c62 0x166204bc995012e 0x3443c280a100ba 0x2ac13c80970e76)) (q (w 0x15c02786db00aa 0x1cf432e8beb02fa 0x344091404f8306 0xde414b82330e76) (w 0xb8424e81dd00aa 0x15636d85870a5a 0x1c5c14d81b912d9 0x1540f0807105ce))) (q (q (w 0xad40c1873d009e 0x6e429c404f82fa 0x10845e240558452 0x59c0428403054a) (w 0x1c5c31a82e7023a 0x13c38182b500aa 0x26c172849c80ab 0x6fc03f87af0286)) (q (w 0x15e0be82b501fe 0x24d408e80ef12f5 0x154381817d00ae 0x96c3fb4055809e) (w 0x216c19288c480af 0x1b9c09f874a80bb 0x1c6456814d00ba 0xc3a686e70e6d)))))) (q (q (q (q (q (w 0x494351805700e2 0x5f40c1811d0242 0x10240f74071809e 0x154038863b0e2a) (w 0x13e0c0817d009e 0xa5c5bd822b033d 0x14e417b89f102ba 0x3415a80fb09b2)) (q (w 0x2dec04c840a80ab 0x1c5c1b28669067e 0x16c2a889e10bd6 0xb1402a812b00b2) (w 0x156027817d0b6e 0x179436b86cd0861 0xad4528811b0ad2 0x156027805503c6))) (q (q (w 0x1c5c17b884d05ad 0x13bc338405986ce 0x5842f185a90b86 0x107c2c5405b8d2e) (w 0x13a427780190f0a 0x16c17b85c50cde 0x47406882a700b2 0xdac15a8055019a)) (q (w 0x156027800d02fa 0x129c2e186330ce1 0x244246815d09ee 0xbdc2e2866e80b3) (w 0x1b6c39e80a300b2 0x60c3b9873b17d6 0x222432e817d0302 0x4a409384ed009e)))) (q (q (q (w 0x1cea02ac055024a 0x131c2f386f30a8a 0x1da42768ad880b3 0xbdc02c87670006) (w 0x1cf417781ed03d2 0x1dcc5f581830146 0x19740be82b50302 0x16602780551112)) (q (w 0x12f40ab8b2f0b51 0x14e426d830d109a 0x8ac31d868701f6 0x13c02a80590c6a) (w 0x1d2a02ac17d06d6 0x1663a687550006 0x5f40a3405b8306 0x60c02b407181f6))) (q (q (w 0xc02e405782fa 0x4fc02d408591e2 0x1a8c02b808500f6 0x1c40928121023a) (w 0x15e07d817d029a 0xc9c17b82731681 0x45c669405b8122 0x9ac13c844506f2)) (q (w 0x16c54380b7017a 0x49c094873b0122 0xf7c05182e105ce 0x1cf40be82b50c0a) (w 0x15421b87690306 0x16e0c0805706d6 0x264c1ef868b0d29 0x1b6c09482e10146))))) (q (q (q (q (w 0x60421b876900b6 0x15602b805506d6 0x15c02a888911cd 0x16440dd83ee80ab) (w 0x139c2758c6280af 0x16e1a188f7116e 0x103c44386490845 0x196c2e4871710de)) (q (w 0x1ee2b788ca80e3 0x672042c60110f1 0x21fc3fd40978da2 0xff42038403027a) (w 0x1ee439b40998e66 0x133439940998132 0x26401385748137 0x1ccc20183fd080e))) (q (q (w 0x2ae2bd819c8143 0x150c2aa842f071a 0xe7c1cc80850e3a 0x1fdc39d872301ca) (w 0x1ccc04c857510fe 0xff420180a10136 0x1044464409b880e 0x2de20885c0816b)) (q (w 0x72a05ec10909f9 0x9443c140cd89da 0x46e0cb81fe822f 0x193a053c5e7014d) (w 0x133422d41238996 0x27e15a809e827f 0x22d20a1c57f0801 0x97412b414d88b2)))) (q (q (q (w 0xde0cb803682ab 0x3c208cc61d0231 0xf0414a40f18312 0x57611d8b0682af) (w 0x1fb2011c0e30045 0x88414b41618a0a 0x59e2f785e30c32 0x6720ddc29d0339)) (q (w 0x15c40ce41b98372 0x79e2b4819c8397 0x6720f4c2a50339 0xa4c0ce41ff840a) (w 0x226044819c840b 0x672045c08b0339 0x1e40ce407f80fe 0x6fe0df819c80f3))) (q (q (w 0x6720eec1dd0339 0x78c0ce41e583ca 0x70e0e1819c83c7 0x672041c0830339) (w 0x8440ce41e183c2 0x83e107819c8423 0x67210bc2170339 0x7c40f7419d8426)) (q (w 0x7260f881c883df 0x232109c1f10551 0x364302408d83e2 0xe6c249810d026a) (w 0x26420184070aea 0xe74050873b07fa 0x339c04d80550e66 0x172415a85f70c36)))))))) (q (q (q (q (q (q (q (w 0xe741cf875f0e6a 0x4c204cc7330136 0x1cb4320835d02b6 0x26604d87330132) (w 0x109204dc1bd042d 0xf82050c56f0736 0x4c61cd83990156 0xc920adc361045d)) (q (w 0xad438f41f18732 0x100c01383d48443 0x7c60f883fd080e 0x15dc0f886170fed) (w 0x1c720f8c1f10fee 0xdcc3a442298142 0x39404c81ab0ab6 0x7c439d88890fee))) (q (q (w 0x1c8a114c1310452 0x11ca114c22908b2 0x2f8c39684c7034e 0x1cdc0f8873b0732) (w 0x177c0b541a78452 0x1cda0b5c2cb0dbe 0x69c39182290006 0x8a644487f6834f)) (q (w 0x60439641a7834e 0x18743f986648457 0x69c26b84ed0e6a 0xe74249422f8132) (w 0x4e4086839b045e 0xf8a117c1f10e76 0x8bc02f83990736 0x6c19a818e845f)))) (q (q (q (w 0x69c0f8873b02fe 0x7c439d822b045e 0x19e43c0401b845e 0x1cb20bfc16116c6) (w 0x69c095860d1916 0x7c439d801b0e6e 0x1cd41cd83e300be 0x764360418f8732)) (q (w 0x15c37c8c8508aa 0x1b0c30e850502ae 0xe6c6564227844e 0x2d7c11387390732) (w 0x1cb402a835115ca 0x69c38c838f0076 0x6c39b81f10e76 0x26430e81310452))) (q (q (w 0x266050871d031e 0x2440f48191017d 0x2863ad88268123 0x38409b8021059d) (w 0x78c0f3819c8263 0xaec175418f83d2 0x85c10281bb0466 0x8e42ac812900f2)) (q (w 0x67624f82311062 0x6f43ec812907c9 0xc0c10b89ed0eea 0x1e42f9884503c6) (w 0x78c1e9854d1342 0x7c641389310ab6 0x5e60f081ed02f1 0x8c40ce83d10471))))) (q (q (q (q (w 0x6a0bcc17903e2 0x8e40cec0830d6e 0x24421741ed8462 0x6143ab81e9184e) (w 0x177c015409182fa 0x7c620983a88057 0x114c4a1822788da 0x1a9435586730dd2)) (q (w 0x8c01f802b0e4e 0x1fe4048813b026a 0x246072809b0fb2 0x1adc10a81c3004d) (w 0x2440e08214804f 0x15640f680270eea 0x203411c89ad1062 0x2112013c50d0462))) (q (q (w 0x1f64173871705aa 0x73c15e83df0076 0xecc1f540918132 0xec129402f805e) (w 0x26e0dd881b1646 0x26c3ba808b042d 0x24c401780910376 0x206c01388270ab6)) (q (w 0x209c2ad8210805f 0xc3a048c02f004e 0x24a417780d114b6 0x206c0c282530e2e) (w 0x1d5c0de87d904f6 0x81411982bb03d2 0x22c10a409b8376 0x1ccc04182148387)))) (q (q (q (w 0x2440e187750136 0x9c413855b005e 0xf9c0418ab0805f 0xbc1e784ad15e6) (w 0x9c413855b1262 0x6745938238805f 0x156c01780918472 0x9e01388271262)) (q (w 0xbe3b180411075 0x188c33384e50165 0x5e4013409b8bae 0x25944a1867e804f) (w 0x5e60dd81648167 0x6760dd82050465 0x7a604580ab07d1 0x2ea0f6c4eb08b9))) (q (q (w 0x262026c0bf009a 0x2ee5c0814b0242 0x2fe3ba813d0ecd 0x11f4035813d022d) (w 0xd242f98186822f 0x21dc08682ed05d6 0x3b404c418783c6 0x1e3c4e1820b01db)) (q (w 0x41c07a80988417 0x12e42618c6281eb 0x8a61a98650820f 0x52c0a38bf901d9) (w 0x2bc424c40ed824a 0x12409b41478ab6 0x47404c40498086 0xc6c255414b8242)))))) (q (q (q (q (q (w 0x54c15f422b8ab6 0x7be5a881ee82a7 0x7961e981e50a9d 0x179c23a88eb05b5) (w 0x8ee1ad81c8845f 0x2ea122c3ad0f85 0x6fc16b425399a2 0xc4016425781fe)) (q (w 0xbb40ee8232805b 0xc61f887170576 0x85e0f181e7042d 0x1ae212dc55b1229) (w 0x10cc241425d862e 0x2abc165426b890a 0x1c06d87e684e7 0x2d5c5ee893a84eb))) (q (q (w 0x14144d4866310da 0x6bc28e42798c3a 0x142404241af8b26 0xad43a98384810b) (w 0x77404f429386c2 0xfb204fc33302e2 0x18ac2d089eb0b56 0x14cc0ce41718b92)) (q (w 0x16dc0f2429583fe 0x6e410841e58156 0xa6e1188930852f 0x6a14ec0ab0ba5) (w 0x12ec00980170032 0xec3e5401b8992 0xa9e5cb828c854b 0x72c2cf81bb0ba5)))) (q (q (q (w 0x12f422380ac8553 0x2b627684f90996 0x5d215dc55f1315 0x5c0d34175924a) (w 0x19b431880130032 0x13fa15fc4ed17ae 0x262165c4b909d2 0x4e00c80170026)) (q (w 0x5e0f381bd1585 0x4a00cc5a50b9d 0x2514165850109de 0x13bc27480128597) (w 0x22142f6866a85b7 0x2f5c33784e90026 0x1d403f81a685db 0x924127816480eb))) (q (q (w 0x9260dc8608834f 0x93e08e80ef0619 0x4a60f081290e29 0x9262e483410491) (w 0xdf2181c89f0f95 0x1a7c1ac417b82f6 0xc9e64082e8861f 0xa443ba85a30565)) (q (w 0xcce2d080128567 0x151c2d1801b0cad 0x8cc18588ce866b 0x22dc19a85bf0026) (w 0xcd63e988ff0a8e 0x2f5c336863107a9 0x18ac08a857c8683 0x329c14086be86b3))))) (q (q (q (q (w 0x8c53b8113021e 0x13c426082a686b7 0x151c0f583450026 0x106c283835a854f) (w 0x4ec09a80e5078e 0x5ca1adc18101ca 0x298c259823f0a32 0x24fc21d86d305a2)) (q (w 0x6a0b9c0e50636 0x13dc3db423f8a8e 0xd765a88cb509ea 0x2ac1ae81730159) (w 0x2b627684f9047e 0x344c235844d08f1 0x1d8407284f9095e 0x2b627680ad015e))) (q (q (w 0x4d4010811300d9 0x9ca010c13b05a2 0x4e40da8bc10086 0x38433f810f10aa) (w 0x1a9c359802101b6 0xd2c61d86c30d12 0x18433c402184b2 0x8661d80210c2a)) (q (w 0xddc1a484cb057d 0x5f411f880d0636 0x2b43e58c15180e 0x22c47680ba8087) (w 0xd6c3b44061831a 0x10c001881500c2 0x1b6021860f0342 0x112a056c8c50061)))) (q (q (q (w 0x2dc461d40af876a 0xa0431080bb86ee 0x36c65386790cfe 0x45433a8c8b003e) (w 0x201c1ac83c30302 0x36c010410f8fba 0x8dc495801f06ee 0xc6c0c081150cea)) (q (w 0x43c40687dd100e 0x1843b388051002 0x86021806d0f96 0xf5447e82950d5d) (w 0x1c5c1468bd709d2 0x1554401810f8552 0x10c03688050042 0x4c15a80ce8043))) (q (q (w 0x151c39081710a16 0x6e40bc40438b92 0x17c086863500db 0x8b2089c13b026a) (w 0x25940bf86ab08ce 0xfa425e83b882e3 0x5ce044864f0322 0xcf2021c0210085)) (q (w 0xaa405587ef0a46 0x13b427c81290522 0x4a021c0210086 0x13e426584bd088e) (w 0x35c1f4417989da 0x204405588ef07d6 0x35e000808b00de 0x5c20bfc62b0d29))))))) (q (q (q (q (q (w 0x58406e80e30a0a 0x43c02a81131022 0x8e405580010fc2 0x204c06b876902fe) (w 0x8400080430606 0x9ec02f816481af 0xc4406c837d0276 0x3760e08263012e)) (q (w 0x117c2aa810f1021 0x35e06b81790006 0x3ac22b81b303b1 0x58408a8675003e) (w 0x6e40df80ac81c7 0xb94123820e815b 0x59c1c381e8821f 0x59409082050d52))) (q (q (w 0x22c03680ad0062 0x2ac02180d70042 0x15405580dc80db 0x7c1e08536815b) (w 0x15543ee811501c6 0x44c401880102c2 0x1b43b38055015a 0x1f2c40280430156)) (q (w 0x8601d802101ae 0xd9403a819d042d 0x14bc64c82e7023a 0x10e2db81e703c6) (w 0x62036c4ed04d9 0x19a40cf80cd0376 0x16dc0f1854b0bd6 0x84001807583ce)))) (q (q (q (w 0x17ac0c083dc815b 0x78c021854b0ece 0x5c3e581e70b6e 0xa5a021c0ad0042) (w 0xb9c1b28717033a 0x2b60f382b503c6 0x11ba010c0210086 0x2d6a021c2cf075e)) (q (w 0x25043f340d78312 0x19e413086be81bb 0xcaa06fc50701be 0x712089c5090ac2) (w 0x2ba08ec5e9067e 0x7f2057c1c700fa 0x4840e887710f2a 0x48615a82e105ce))) (q (q (w 0x251a0b8c0630cf1 0x39e0d480e70052 0x30ea0c4c3a908d9 0x4a0cfc34f01ba) (w 0x49417041b38f7a 0x80c12f81da838b 0x11ba0e3c1ab122a 0x50a014c0290e16)) (q (w 0x76e32386450966 0x7f62f585e30f79 0x20c40fe89770141 0x18c42d685b70026) (w 0x13b4336866f0bde 0x2861a48bd70fa6 0x1da461d81811519 0x28411c87e111de))))) (q (q (w 0x28600181f70042 0xd3c0a189ab0c85 0x191a0fec40d0696 0x282116c37d1302) (w 0x18c4009861b03fa 0xd245eb84ed0cda 0x114c058894283fb 0x2c6282875b14ca)) (q (w 0x2c212ccb950ed9 0x2d9454682590052 0xc0fb8c3b1356 0x7f4116836f062a) (w 0x17b430d85ad0b6e 0x84276866d0cde 0x14c0a10692 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,8120885333),(2,15504023767),(4,11812348037),(6,15504023604),(9,14631420108),(11,140203236270120),(12,130855642464429),(13,139103053734094),(15,17593863946245),(16,140201960611880),(17,382835107062423557),(18,722987208043732520057752944644),(19,9298203939530951565417),(20,42373503608632129058300186833495392300),(21,30226281675577079130800132),(22,1098996520873697413),(23,299612623073542241224168251399),(24,140199276494888),(25,1139536064412590180),(26,5111711973284187454607561032073269),(27,120960574496820),(29,193),(33,584377824689260301902013677588),(34,1144053407936053374),(36,39034340671495),(37,32039153918680209994088487),(38,792721505079361671),(39,1148544353179172897),(41,15570862215),(42,4362502177),(43,4612235524109293625421),(44,1117010369560313872),(45,9335020858789532696600),(46,84122774044756),(48,1253416),(53,1139537709519003701),(54,140203303690455),(55,1031441972680376372),(56,9408979005957957402676),(58,140203235393576),(60,9195020328),(61,16980492517),(63,84121834528808),(65,9195003944),(66,139103724937412),(68,9731907624),(69,10268778536),(70,5608458792079585214505),(71,68726724984883),(72,623991906020719923484565667880),(75,125904013918248),(76,9798992004),(77,2576173065972032632423833294848020),(78,1044962122311327879),(79,106115556081704),(80,631413497679321028113300185132),(81,860271100101074968),(82,9298275975684244037697),(83,120960574963764),(84,963886878691368984),(85,1908776),(86,140203235115048),(87,1031405688260173876),(89,122407133819733020384477188),(90,68177841807427),(91,68177841971287),(92,548888),(93,119687567144358877996458001),(94,81922609545268),(95,5608368711287790272536),(96,77078171616901607065583668),(97,563017027187785773),(98,139103590596694),(99,314474552821518694062750154812),(101,32038895677780574549164076),(102,140202699489366),(103,9335151503865624060082),(105,69827377856572),(106,113260436324376),(107,8117490733720175542417),(110,65965089436714193438302656806399295492),(111,2535563671553217339956758638018564),(113,1349336659091600994991429557538675917007880217),(115,3837305602440192925701),(116,16980426854),(117,25389877416323669033009156),(118,118208238657668),(119,84122639949876),(120,7785215132321723859089),(121,10000425012),(122,14295408774),(123,117107988783156),(125,10268876852),(127,84122639835188),(128,119687567144357779625836585),(129,117108257234996),(130,10000310324),(131,995412629462908952),(132,14295408692),(133,117107988668468),(135,7047507506656709771304),(136,139649050722388),(137,139103724937421),(139,9334737114967692730421),(140,572025876515356719),(141,950343644082241588),(142,1031422182813761588),(143,9150553418602596302968),(144,4340906129221544609224943512977449),(145,14899847313),(148,118206560108584),(152,238718269719232517),(153,14698602646),(158,139102516093015),(159,16980475956),(160,1818837),(161,4021840609816753848364),(163,164713448797091595328285988739872333119494),(165,10268893316),(166,1139538263503585456),(167,562985691710447648),(168,1144048455838236724),(169,945858736152543379),(170,572014334193311791),(171,572025879065714767),(172,9408979015305551683670),(173,140203169161404),(174,269902968788186869195566759985),(176,4464575992126815543303),(177,1062946277606506558),(178,1044931881580167208),(179,138000387440692),(181,2109620688964945342835172097466404),(183,572025876313808919),(184,119988322751631005075972100),(185,1044957173770231848),(186,9408970011955796172977),(187,149741855825782718108185127149784916967428),(188,2089175),(189,31435797993671749508898848),(191,17114832948),(195,1040401339219894312),(196,97926681120450758465191940),(197,38388006873149258003284014),(199,1040421683607961640),(203,12953264180),(205,1745041),(206,12483698728),(207,17613995112394178262760411480903958532),(208,1117010369560707136),(211,1067480666646577192),(214,1139532216122589270),(215,4612154448320548741165),(216,55531041890309),(217,1099004218328170702),(218,10773348923201055662084),(219,10773348927599370608644),(220,95118829191208),(221,11879686184),(222,12953460776),(223,90718635196456),(224,125905154768936),(225,1044926384022167592),(226,118210251923508),(227,727940178934704271236513792041),(228,774709854475821097),(229,15638241320),(230,623988277804234894565006475317),(231,1026915284114505781),(233,76170812890164860013027398),(236,51682885181459),(237,309521885748574968614087933996),(238,11745419304),(239,2150190462048247420007042351570966),(240,11208286248),(241,15503515688),(242,140203235794984),(243,15638257704),(244,13288808488),(245,17114833101),(246,1117015317564457080),(247,8486502191232848289833),(248,1459221261091119108),(250,17614360195763416514307347751828004868),(251,876630),(253,18438074320190232779202568),(255,97317987590184),(258,11879702568),(259,382843355748802585),(260,454896551270432809),(261,118208238657686),(262,314474552710721136029979852844),(263,792724804889280552),(264,1044931881714614312),(265,7084346957107567919145),(266,1044926384022028328),(267,127005405282344),(268,1098968479300739124),(269,468430992873914404),(270,13429792686745225437225),(271,414377898989232148),(272,117110606078004),(273,117108995465268),(274,117658012811350),(275,97926681156481205154250756),(276,4686036000755170156597),(277,64379912125488515552550953),(279,64383048328712067486793780),(280,1876181),(281,12483674284),(283,562985691106353184),(284,138552828133500),(285,628943666140936430689460854825),(286,20605184127606239016836307310147387412),(287,140204712894679),(289,887265758219247657),(290,15369609352),(291,12819341489),(292,139099831173160),(294,140204511649982),(295,1098983872463527988),(296,1139537163924217958),(297,117108727029896),(298,35738288988177),(299,846760851511083048),(301,4464566958540355608614),(302,68723436593172),(305,125906698272808),(306,69827377741871),(307,9408911456363808686205),(308,118209245290548),(309,47834259382294),(312,2072721),(314,2150098844208105591415719946510340),(315,15570821309),(316,172884213733463819398723349341585698930732),(319,69827377619015),(322,117111746928692),(323,136354274590840),(326,17114579116),(327,108864805838981),(328,17114521772),(329,140200686092340),(332,118211393142937),(333,9298194958170220077161),(334,15839133736),(335,117112150016204),(337,16711983144),(338,14227767360),(339,17114833111),(341,562985691710398481),(344,14899912849),(345,1148536112681025560),(346,1466420),(347,544992185599828009),(348,12013690932),(349,130857387729101),(352,120410818682932),(353,16980091054),(354,17114652891),(355,1144053408002736254),(357,17114505376),(361,139103791849648),(362,69824827367449),(363,103365100077108),(364,1135037413527888044),(365,17114587340),(366,1098976176620339252),(367,9002857882567748780084),(368,12751913012),(369,995399427202392084),(374,1148552061371719870),(379,12685000756),(380,4612140932571314167849),(381,15503909060),(382,35738154770449),(383,127008022986816),(385,7896161332229927927872),(386,8154384215270994616456),(388,117661502742661),(390,1098983872262209588),(391,38085074315869460088864812),(393,35738087759892),(400,134705074331846),(401,12953559214),(402,14295793817),(403,801723201406599200),(404,1148554259388407928),(406,12685107252),(407,139100906020916),(409,139104127500494),(410,140204712845500),(411,490925348289355796),(412,1139548157161881652),(413,1103503969262198971),(414,1044960472708317382),(416,77077212318688219110031481),(417,16980090932),(418,17114833085),(419,120960574447668),(422,122106193731489567057715232),(424,571992889958408224),(431,307042075775556673538286297134),(433,9371810778441053421718),(440,29140346839060),(447,22541666271249),(448,572025876515299353),(449,9335016377178527694912),(452,69826371108911),(453,1144031967324389497),(457,1745029),(466,604186074354943536038498705433),(467,16376307865),(472,16712015912),(475,125908377247892),(478,8214690354359640390107274043138069),(482,1468220762757849094),(483,292763115857379348),(490,8043744303019680432249),(491,119861197504711),(492,12751806599),(493,1035945575865442438),(495,138546787024920),(503,544994935452770372),(505,15503999183),(506,139102986289204),(507,16980336855),(508,15053115179580162408514),(509,1040455773032440012),(511,14765203601),(514,16980287635),(516,91819959591047),(520,8322211925),(523,117109935161396),(525,382841706414252057),(526,127557778464900),(531,391835709717291015),(532,1062975420906446993),(534,1581216),(535,127557778899076),(538,4095636590562067726380),(542,1144032512986611838),(543,14430077075),(544,486445391383175204),(545,1459226208289464324),(548,14430077063),(551,4686036001857030864941),(552,69823350775825),(556,1761493),(559,1035945576267456614),(561,9003029042996780089491),(564,109411675840564),(568,9335083946566503374873),(569,120960574849172),(572,14430126287),(573,1130537661654278292),(575,140202162176147),(576,1135024766794563636),(579,21103644531931258745191346493158735878),(580,14765711567),(583,8707827020394528219189),(584,122060220711065),(586,2150145887743429963707073643675673),(587,4095636603756207259692),(589,88512363921416),(592,29139474259987),(594,1139528367697231896),(596,4685968447862754230310),(597,64379912048927321551708201),(598,127008023158981),(602,175654130839355399),(603,140204176105638),(615,140204712829133),(617,69825095983126),(618,51682885550105),(634,15571017935),(643,5704802357),(645,15436906723),(647,9335079441872666984548),(648,454899300049461268),(649,1044962121573089412),(650,2150145887743171632728848044654617),(651,1143994579432841342),(656,14899421329),(658,69823350931481),(659,35738289020960),(660,970583075800442688314964295726),(666,21103644578973282912289126157457293337),(674,16376307859),(676,1679505),(683,1802385),(689,1098981675117879348),(690,1468287283748200454),(694,2040037),(698,9335034403677772824780),(710,8486529178192438960152),(723,1139548710005170348),(729,1648378493358686254),(730,1648386740299874350),(739,1144045712428351662),(740,16980549684),(741,139103724937380),(748,9298276040562678857781),(755,16443416628),(756,16443547700),(764,139104663568468),(765,84122371399732),(766,990909030103982132),(767,134698496884788),(772,134153036398644),(776,139100100599860),(778,262463238002884740209696759812),(780,1098976177224319028),(783,4464598510126361813012),(784,14905446628856040955950),(786,140203236565190),(787,684616970737999896),(791,139100905013300),(794,140199276494900),(795,1144052860663316666),(797,11745280052),(799,134698496589876),(805,9335115471769801638038),(806,118210721669252),(807,14899970193),(811,139104060407996),(816,13503588686185123004494),(825,1751936540138848260),(826,47833118089236),(827,1769950938648330244),(828,1787965337157812228),(830,1751958533056086060),(831,1823994134176776196),(832,1842008532686258180),(833,563007134804648013),(837,1139548705977974836),(838,1067443828376248418),(841,292756517445337105),(845,88859885128368867581952006),(846,968358592548855860),(848,125906027847732),(851,3252517),(852,689132665597231156),(854,1139547059529613432),(855,15369609380),(857,3252519),(858,1148554259388268664),(859,14429765779),(861,1769972931565568044),(862,1787960941393371154),(863,1783483730447679532),(865,1819512527466643500),(866,1842030525603495980),(868,562985690569449504),(869,140203706351807),(873,46733271146501),(875,109413353537668),(876,37480611406061045989883948),(877,684629065969598488),(879,257522056647699677509469937670),(880,69823350931504),(881,968361891083739188),(882,3252549),(884,3318085),(886,16980287540),(888,2535563671855448907461402672087084),(890,3318087),(894,14610298737421724516418),(895,544992186539229222),(901,468400752277233669),(902,15839568048),(903,140204713033900),(904,3318109),(905,1044960472104222896),(906,11141300276),(907,17114325164),(915,722987208486467894123423760388),(919,1139547059596296312),(923,963850593599782998),(927,139102651064468),(928,13758570629),(931,16980418734),(936,117110606028852),(941,544996034964398118),(946,16712007732),(956,2150185501824502583400235148558340),(957,32947139713126520442175554),(958,139103590383803),(959,1802393),(962,112710277824657),(963,2535556242401123408411066957504534),(964,139103053660244),(965,238718270792998917),(966,14362280022),(969,562979093835259945),(973,136353871560824),(977,1031442525993484421),(979,16980418736),(984,74959009198331296741859381),(985,864775251229179968),(986,1040449724308291648),(987,968354193227153432),(989,13288669253),(990,134155788370125),(991,3837377684775725506565),(992,3837138962656105013255),(994,14362001472),(996,139102583193686),(1001,140204712845502),(1007,3837377668281373466665),(1009,139102516314246),(1013,2150098844208105591415721020260358),(1015,1148556459015700687),(1016,127558718496904),(1021,1117012568181407864),(1041,68726724976693),(1051,117108257243272),(1060,69827377741886),(1067,5839020054),(1068,51682885394454),(1070,238713322386694149),(1071,15503843494),(1072,69827377725500),(1073,14430101654),(1075,14499438108649850052614),(1076,1067469668241670228),(1081,463926291520200745),(1087,2072825),(1092,249),(1093,32039670540121858879045636),(1094,14295867540),(1095,140204713025767),(1096,139103590645948),(1097,262470492037476332793191841836),(1101,6107619353),(1106,1116976830361927800),(1111,139102516822164),(1113,9335178535360133562461),(1115,16980222140),(1116,14295867539),(1117,8486529200182671515712),(1120,119688268305299409180672066),(1122,954847243776589908),(1125,139104194724069),(1126,127558852821127),(1133,963853893275656326),(1135,292766963879583761),(1137,563017027993190445),(1139,1116976278525190177),(1143,2072729),(1144,84122774044758),(1145,127557644689544),(1149,69823350833184),(1150,15369609392),(1152,614075386543728168500394795040),(1156,9150305720623023833208),(1159,9371981942711529709673),(1162,3837377660034230853670),(1164,122604070346817),(1168,572025878327337013),(1173,562985691106377760),(1174,1067421839351357493),(1176,9298194966416557285481),(1180,14905541226988472623148),(1182,47831507476497),(1187,382843355278901268),(1190,382835108740366361),(1191,121508719485053),(1194,1126004373065261210),(1202,14942245541958624911366),(1204,1182057924753260983506807394971399410128404484),(1215,14899970081),(1220,69827176357953),(1221,130857454837965),(1229,14430027923),(1230,1117010915222388856),(1236,314470321470415540720478142508),(1237,1818717),(1240,69823350833177),(1245,14430101664),(1249,87971199107205),(1251,1035953266741813289),(1255,896273507364388902),(1259,139105000005820),(1261,69827377684542),(1263,122601385639958),(1265,140204511650014),(1273,1144019871287713966),(1283,11946737727),(1287,69827377684545),(1292,15503769736),(1297,69827377872958),(1298,15503261831),(1299,140202632265900),(1304,69823350931488),(1314,17114562767),(1331,140204712902846),(1333,38387453542906633537437732),(1335,138003139313814),(1338,127008022667411),(1339,46731391868947),(1342,468430992672219143),(1349,8523595835),(1350,14647097636780345917465),(1358,69827176046639),(1373,382828510462550021),(1384,8523702366),(1385,69825297129531),(1392,468430992873545735),(1394,572025876515348512),(1397,108312969494662),(1399,68723839295520),(1401,127008023158934),(1404,122604070346814),(1406,69826370846779),(1407,17114833103),(1425,17114652848),(1427,127558852731016),(1428,15503909000),(1429,103908211408928),(1433,3837386660635610390535),(1435,9224471041622993944754),(1436,127558852665510),(1437,105561505751093),(1442,127008492937366),(1446,108864805724295),(1448,14899929223),(1455,563017030409134125),(1457,3837386693622905561120),(1464,292766964148019217),(1465,140204712976574),(1468,563017030878896181),(1469,119859250946199),(1474,122604070322238),(1477,140204712960220),(1478,139105000005852),(1487,35738289143825),(1503,140202162200721),(1504,1324083581899038729),(1505,292763115857453076),(1510,15369183365),(1514,544991084745760809),(1515,17114456254),(1516,1802433),(1521,1745089),(1522,127558852731013),(1529,292768063391268881),(1544,125908847075476),(1551,69827377520690),(1565,1783483730917580844),(1573,1067480670338187462),(1580,14899847328),(1582,88859885128367218314510342),(1591,69824827506713),(1594,69826371051545),(1605,47833118089224),(1608,103912372183072),(1619,19948751844240868136501252),(1623,139104194724045),(1626,14899929235),(1628,454892702778335252),(1635,120960574496901),(1638,35738289045529),(1644,562985691710398512),(1645,118209446723737),(1657,391835709247488007),(1664,572025877991931983),(1666,191323345494095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755261 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c22f85ad02ed 0x39c06e824d0cd6 0x76c02a861b0baa 0xc3f0834906fa) (w 0x30ec1a7834b0042 0x4845468768800f 0x2c6188831b06de 0x1f841a48c3b000e)) (q (w 0x2c2003c0210006 0x67a058c7e10692 0x6c448a81c703ae 0x1acc058837d00aa) (w 0x843f081f71876 0x7dc0508029000e 0x159c0ba40078006 0xa62db824d1646))) (q (q (w 0x1f3a050c03b0fb1 0x17ac2f1803b0f7a 0x2f5c33686310026 0xc3e2834909da) (w 0xa4c3e840b1800e 0xc3c12f825b0eb6 0x26ac323831105e6 0x7dc010865d0162)) (q (w 0x284336861b0b5a 0x1f4c276866f0b6e 0x1c00187c50692 0x17ac31881b2800f) (w 0x1b433689c70bc6 0x154c5eb802109da 0x1b4014845e80db 0x289a036c0210ab2)))) (q (q (q (w 0x7ac06640b189da 0x73206ec235051a 0x2f0c265809501b2 0xbf40be805500b2) (w 0x37411c831d06fa 0xec3e280210c1e 0x8d4058828d019a 0xd24001806d000e)) (q (w 0x2c618d8054800f 0xdd206ec3610fb1 0xaca058c37b0162 0x9540c08757177e) (w 0xdec1ba8311066a 0x1da2073c021000e 0x39c11c88ef199a 0x1c0588001000e))) (q (q (w 0x13b453380a0800f 0x1f12058c2a701ba 0x1c00080dd82f2 0x15640bc845e800f) (w 0x1b2a073c0070042 0x1b42a980e70b6e 0x2bbc28a4007800e 0x1f7c23382d080db)) (q (w 0x39e18d81ab05f2 0x1c2090c59f0e19 0x1afc1bb841b0622 0x12940c08a8d092a) (w 0x5e43f0823911de 0x84003827d0506 0x1f12038c00303ee 0x2e2a058c0030162))))) (q (q (q (q (w 0x1c40584175847e 0x1b60c0806c80e3 0x140404383050199 0xc13d81950a06) (w 0x84144860f00b2 0x1da2043c179000e 0x9f4038808700da 0x1f8440a80070506)) (q (w 0x37401081790006 0x5c409c40078006 0x1852036c6151876 0x6ac0b540718e16) (w 0x163c1a28656810f 0x2e2c40181ab0882 0x1c4068aff0f12 0x9d403640b18042))) (q (q (w 0x24ac1bb885d04fa 0x1d2c5df87670302 0x1c3ee880705fa 0xa4411a831b0042) (w 0x1b600388050162 0x8417e85210e95 0x7e449540dd800e 0x45464581810f0e)) (q (w 0x132c1ff416b8636 0x37427784e907aa 0xbf43a5816b0ece 0x2c418d80210fba) (w 0x201403680071002 0x1c41bf406d800e 0x1c614482550d26 0x1d9c0c68c590681)))) (q (q (q (w 0x201c12a80710692 0x2c601080070fba 0x19e422b826b01c5 0x4844018b630d7e) (w 0x1d9c08a8427003e 0x2c43a582a10a42 0x1b243ee880715de 0x1c4008021100a)) (q (w 0x2034027828d02f2 0x2c6003806d02fe 0x1d9c3a0805d05c1 0x201c12a80710692) (w 0x18ec17b405d8fba 0x1e1406b830716f6 0x77a038c4cb01f6 0x1c43b381151136))) (q (q (w 0xf54206805d0e96 0x13bc27684e91002 0x203436480b109ae 0x2014036804f02fe) (w 0x13e0108007100e 0x4c00c82470cad 0x2dcc447870f0f12 0x6616285b715fe)) (q (w 0xa8430d892d0b9d 0x1b62db828d13c6 0x103415d80871005 0x13bc27680131002) (w 0xc6c17e874b00da 0x203416285b70042 0x1b6003804f0032 0x1d2c13d82670c9d)))))) (q (q (q (q (q (w 0x19bc1a4825506f6 0x6440685b70042 0x1c0368055009e 0x76400f80ea810f) (w 0x1d9c08a8675084e 0x1b2402e874b00e2 0x13bc27680131002 0x1b402a808709ae)) (q (w 0x13c1628019101a 0x6601080070fba 0x16dc16282bb0025 0x201440186250796) (w 0x8400c85590ab6 0x1e00382a5000e 0x22c479401988b2 0xe2444940218156))) (q (q (w 0x8240a1404f9352 0x166c1d2405d8f26 0x1b82036c5090abe 0x1ec442040718636) (w 0x22dc2a48900810f 0x122447387fb06a6 0x67414e40b187ee 0x1fec45b85a10662)) (q (w 0x2c605883f70912 0x22240438889095e 0x35e0bc8842810f 0x1d52043c889010e) (w 0x9ec03840dd973e 0x1c4026890880e3 0x47c06e8841012a 0x7b4421874106a6)))) (q (q (q (w 0x1cbc420831b09da 0x21c0c684fb031a 0x82a026c889095e 0x12bc5ec4071824a) (w 0x136444804d0fae 0x21e26884bf0025 0x25643181330025 0x20c0b28aeb07d5)) (q (w 0x1e6a06ec0ab0132 0x532071c7d70326 0x3ae1fb82d307ae 0x171a08fc9211081) (w 0x14465826f09ea 0x2c20a1c7a70ade 0x5e442180e3099a 0x38c0bc8843023e))) (q (q (w 0x20411d404d809a 0x2062b782450d5e 0x134038c18d00e1 0x7540aa8200809b) (w 0x136444804c8163 0x1f5a08fc5e308f5 0x1dec322414d8076 0x174a0b2c61d10c2)) (q (w 0xa3405581bb034e 0x1dcc33a814c82d7 0x10a20b8c04d1032 0x2dc449c41778b3a) (w 0x19fc3aa831106ee 0x1f8c01e819b0caa 0x47c41a87f50bf2 0x239c052880b098e))))) (q (q (q (q (w 0x53402688191086 0x39406d80e101b2 0x11d2052c77302e2 0x78c25b854b0be2) (w 0x50208fc0ab0b6e 0x202c052888d0d6a 0x1dcc0b880d901ca 0x5c650787d6814b)) (q (w 0x5320bfc4c50d59 0x2944778841141e 0x13602688191086 0x6343bf83290a01) (w 0x136052804d029b 0x262052c2250ed1 0x1faa0cfc08300f2 0x16f436541a78232))) (q (q (w 0x8c43b541b397ae 0x136444804c8377 0x71e1f0805307b5 0x1f720e6c2511061) (w 0x5a418041d98a0e 0xc5c1568a8b06aa 0x12c29e41698c3a 0x774173404b8a76)) (q (w 0x39439f880e83bf 0x23c16641eb81b2 0x5b60b6816e811f 0x87420c83bd0e49) (w 0x5b409b416f9046 0x26c331416d8276 0x20cc00c88128137 0x1b6300806c83f3)))) (q (q (q (w 0x206a0fec4e70025 0x1f32100c8450032 0x288a104c7db0032 0xca105c5b106ae) (w 0x6441e421d818a 0x643fe4225902a 0x640f5422d8fc2 0xcdc04741eb809a)) (q (w 0xdc436c408f863e 0x1340f58200846b 0x27604e809883d7 0x20c2114c0b90451) (w 0xfc09d40e981d2 0x64408423b826a 0xec3e8423f9052 0x140de8712849b))) (q (q (w 0x79c1e7845905fe 0x3aa002c7c5049a 0x79c126c9b104f6 0x78c03c809084a3) (w 0x79c1288459164e 0x32bc2dd82c28123 0x135c19d4251916e 0x16b42dd82330cce)) (q (w 0x123c2e886550b46 0x14941a9827b0622 0x944009862d1362 0x206c26681e31672) (w 0x1407481e70122 0xb1c02f849a800b 0x80400c81eb164e 0x5641654091809a))))))) (q (q (q (q (q (q (w 0x2440acc81d000e 0x140fc820103ce 0xb540504005809a 0x21c07a811e8123) (w 0x3d60f1885f03ca 0x73411c8091108a 0x134002847d022e 0x11e02381fa800b)) (q (w 0x60453b823b090d 0xbfa08fc0e5022f 0x9c43a541e58076 0x7ae0c0853483cf) (w 0x7dc349831303ce 0x7ee22c81d908fa 0x237c09c8047090d 0x79c03481850512))) (q (q (w 0x7640fd80e501b6 0x1407481e508b2 0x79a023c47d03ee 0x1f6a034c35304aa) (w 0x13400c81858076 0x10f401683e283cb 0x645798603095a 0x2862016c3cf009a)) (q (w 0x1a4c3ac899b0a2e 0x794016880f01ca 0x1402381f9079e 0xb623e804d0032) (w 0x187c023c03b0f9d 0x39403682d10482 0x6940268459054a 0x2dc407281e680db)))) (q (q (q (w 0x1b418c8bc308b2 0xb6016800501d2 0x203407281170142 0x1fe441c820108b2) (w 0x14026847d005a 0x73403587c4805b 0x1d32036c04d005a 0xfea074c69304e2)) (q (w 0x364457888d0be2 0x47c40040e981d2 0x1f84002806d01d2 0xb40e6806b102a) (w 0x1ac0ac406d809a 0xb40e6806d009a 0x3a6050806d809a 0xb4036881b05aa))) (q (q (w 0x223416d82b082b3 0x19d41bf80d90eae 0x56442280e9022a 0xb4036881b0472) (w 0xc444594005800a 0x17ac07282cd0086 0x7da016c601074a 0x2dc40a4043816e)) (q (w 0x116003804480db 0x39401580251299 0x275c1718b8c804b 0x18042cd83a50bd6) (w 0x154c2aa8047016f 0x89a074c04d01ca 0x19cc37480b30192 0x39401286a50d56))))) (q (q (q (q (w 0x11c05580b6804b 0xbc37f40b781ca 0xbe02680e50092 0x8f4178819d01d5) (w 0x26a064c0ab0ef2 0xbc06485b106ae 0x39407480b70362 0x11f40fb8459054a)) (q (w 0xc09e82a48137 0x141c15240b78f8a 0x13405b84590136 0x80c15682348137) (w 0x6a43c586d30162 0x134072855900ce 0x81c37481f08163 0x39436c86c3043e))) (q (q (w 0x2ccc015894c8193 0xae02680e50ab2 0x16c40ea83570951 0x166c01640e98ab2) (w 0x32415680470ade 0x2c4074802b034a 0x2dc22c82a50086 0x8f2015c09b009a)) (q (w 0x6ac65c82d1055a 0xa9407280430056 0x156407480b708b2 0x822015c04d0136) (w 0x11f4015802d8076 0x26c2015c04d016e 0x19609d80650516 0x12c62e85af0789)))) (q (q (q (w 0x1b1c0c080648137 0x1960fb83130d76 0x12453e84b50a7d 0x1c9c2ee82af0cfe) (w 0x1b0c33e86a500ca 0x26c2032c31303ee 0x26a032c06506e2 0x1aec35886c30dea)) (q (w 0xac23e80648137 0x1cfc23888028163 0xac05880d9099a 0x4dc02086fe8163) (w 0x144404d8ae10092 0xac23e81f70626 0x1472020c505009a 0xb24374821b0886))) (q (q (w 0x1494024c5050c42 0x7dc058804101c2 0x106002802b08fa 0x26a058c1551361) (w 0x1414017809b8a22 0x394032c41b00ca 0x11f40fb80b10082 0x1fc2020c0050056)) (q (w 0xc4c04d40c98396 0x159434d409b8a0a 0x223435886ef053e 0x26c06c8867115e) (w 0x26401e80c91022 0x20042028393033e 0xb54015804d00da 0xf601580b10056)))))) (q (q (q (q (q (w 0x19607280b100c9 0x104036803d0006 0xf6002802b009a 0x3ac020c2050e8d) (w 0x15542a984591006 0x1b6002804d007a 0x4ec011803f0049 0x604012c0e5026a)) (q (w 0x1554015806d007f 0x1b6002804d007a 0x1b401980410f4d 0x14026803d0aaa) (w 0x1f8422c87dc807b 0x10602680b50a0e 0x47c015845900d1 0x13401580410086))) (q (q (w 0xbc250867e80d3 0x1b60d585050f7e 0xcc04dc2d50189 0x2c6026802b00d2) (w 0x105436f835f028d 0x21cc59984a10882 0x10401580b10356 0x2c6026855901d2)) (q (w 0x2f0c361806d0439 0x2c400180e50836 0x1564074804300d2 0x14020802b007a) (w 0x1164407403d809a 0x133c06640438032 0x4f4262881d09f2 0x1a60268043008a)))) (q (q (q (w 0x1c443988d050b69 0x1b0c362804b0166 0x14140d8802f16c6 0x60401283c70aaa) (w 0xc4c20882250082 0xac03480e5009a 0x13342ab8758804b 0x39401280070d26)) (q (w 0xac01e806908ca 0x206a012c04d000a 0x9440684590122 0x1942aa803e8057) (w 0x104441c87f90142 0x45c050402f809a 0x1401580e5005e 0xae01288390ff2))) (q (q (w 0x1c3ec81930595 0x2ec653402f809a 0x5845b180490cf2 0x17c06d80c9104e) (w 0x322c0c08675003e 0x20e43fc802f022a 0x2114003829b0822 0x9401582010a62)) (q (w 0x209a00fc04d000a 0x36460884730486 0x7c01784c70cea 0xac1008845000e) (w 0x160268005004a 0x4c200fc007101d 0xbfc3e6402590b2 0x1f2a015c03b0fa2))))) (q (q (q (q (w 0xbe01d87cd08b2 0xefc4a386ff0369 0x2f041f583e90742 0x394055805f0046) (w 0x1a9c359816d009a 0x23c105825d0d7e 0x14015802f01ca 0x8e0fb804d005a)) (q (w 0x1cc433f83c30cc1 0xf636286c304fe 0x2b4426a80250186 0xe5422b835506ae) (w 0x31bc4ed84e30bbe 0x1f6a01fc1150c3a 0xa9401d87d101ea 0x4a020c04d0006))) (q (q (w 0x1260e384e90756 0xec3ed87ef0282 0x11f400182a50462 0x13405580410a62) (w 0x1431c8023007e 0x8dc42b89688047 0xc6c0c08aef022a 0x36c070836b1676)) (q (w 0x8c33a80050046 0x223406684f8807f 0x10c00f84c7103a 0x8c1c080048083) (w 0xfc02680410097 0x21a020c0e501b2 0x2ac11884f90fde 0x71c1d580cc80cb)))) (q (q (q (w 0x8c43f7806500ea 0x116440e84590156 0x18541bb40698c72 0xc6c09a808f0da6) (w 0x1b6003880f0302 0x12c112822d00d2 0x134011803f0082 0xe040174023800a)) (q (w 0x156c3da87d0807f 0x16bc2a040418ab2 0x7d406f86f104fe 0x18c59487d10416) (w 0x1040b6805f00ce 0x39412e808f0a0e 0xfc0fb803b009a 0x1401183810f8a))) (q (q (w 0x10618d81a6807f 0x1345ea82310fc9 0x13543c9803c8097 0x115c1aa835715a2) (w 0x276c271802510b2 0x1874025811518de 0x33cc0478040804b 0x134c6808164807b)) (q (w 0xd3402e812f0bbe 0x106401e83bd02de 0xc6c4308b790232 0x201c0ec861d054a) (w 0x14012804d0006 0x12aa012c03f0046 0x134118823f0ab6 0x89418d806d007b)))))))) (q (q (q (q (q (q (q (w 0x134016804d045a 0x1f1418d803c805b 0xb40728043003e 0x1340128023000a) (w 0xec0cd8744805b 0x7c115811506fe 0x1d3a01ec04d0006 0x4541bf82310336)) (q (w 0xf40268003003e 0x940168023000a 0x2c9c4cd819e800b 0x14055876d079e) (w 0x12c40b489a88047 0x21845188a230966 0x8c2828555035e 0xd4c22c87670172))) (q (q (w 0x1402680190eee 0x91427581fc8047 0x96055808902e6 0x1dac01282ab0e79) (w 0x643bb83530046 0x352011c005009a 0x963b081931376 0x92011c0050046)) (q (w 0x1da400280230636 0x22dc0094023800a 0x133416180258912 0xb6075820507ee) (w 0xf600287750156 0xf201fc03b0ec1 0x8e00287690046 0xfac51283b30131)))) (q (q (q (w 0x63a01ec0ab033e 0x1cf40498089039e 0x3440be818302be 0xc6c1bb810711b6) (w 0x1d8442f82ef06a6 0xec0f180a3057a 0x8c401e8011002a 0x1dd4026847d0152)) (q (w 0x56002802300d6 0xf43f788b90025 0x1c11880ab058a 0x1ddc011804d00d6) (w 0x2fa00ac005002a 0x13400280030c4e 0x1943f780488083 0x4f411880410eee))) (q (q (w 0x8c23e804d0152 0x5600280150156 0x39a011c411017d 0x572020c04d0ab6) (w 0x336420c84b109ca 0xd4c06988611092 0x1dbc05c831b0082 0x1ddc22c8767002a)) (q (w 0x10602680050032 0x5413884510e79 0x13400280190eee 0xec3b080410eea) (w 0x2f8c3b04041800a 0x8c00a81bb0456 0x13402080a90ed2 0x23bc40d4005800a))))) (q (q (q (q (w 0x1060968228802b 0x10e03f818d04a5 0x12024c0150009 0x238c362404b80c2) (w 0xd4c51883f902d2 0x1874002812d0172 0x10641a988490636 0x187418d8b7910c2)) (q (w 0xba40ee836880bb 0xaf423086b702a6 0x142c2ec85f680c3 0x183c00286370102) (w 0x54c477804b009a 0x1edc53a82bd08c2 0x4b404a80771386 0x6340a281330032))) (q (q (w 0x140928459009a 0x3e40c680ec80c7 0x124031c00500c6 0xd402883628093) (w 0x1cdc0788837148a 0x151447885f5053e 0x181c1db83bb08ea 0x3f4031803b031a)) (q (w 0xd600284c7064a 0x146026822b0095 0x18e402880351021 0x18c01d87cd0092) (w 0xc6c08c805c806b 0xec3e688150092 0x13401a80070716 0x1dfc002403580c6)))) (q (q (q (w 0x23bc0024051898e 0xd40008051101a 0x1c4078a0f009a 0x13401a800100a2) (w 0x1340008051054a 0x118c32c4035806a 0x15d412582bd0c5a 0xfcc1da81c915d6)) (q (w 0x104443480850b96 0x8e408986010ab6 0x73428488cd00a2 0x134025855900c6) (w 0x12602480350aa6 0x68400380410715 0x14024860f0076 0x1342ac806300a2))) (q (q (w 0x2042002c0350096 0x14400288030006 0x12c03180350ab6 0xcbc3be4005809a) (w 0x1bc3b44035800a 0x3dc16e4041800a 0x277a024c0050572 0x91c1ec404b889a)) (q (w 0x72c0f08211042a 0x1426380a6809b 0x1da40cb87cc80a3 0x14057405d800a) (w 0x1cc03e809880c7 0x19e00282dc80cb 0xb5a034c00505bd 0x14084406b800a)))))) (q (q (q (q (q (w 0x1be00280ee80db 0x3fa039c00501ed 0x140854075800a 0x1f600282b880ef) (w 0x179a040c0050b91 0x142f44085800a 0x22600282b4810f 0x6da047c0050659)) (q (w 0x141a14091800a 0x28600285fc8127 0x1822053c0050bfd 0x1417b40a9800a) (w 0x2c60028610815f 0x1af205ac0050c31 0x1431f40bb800a 0x30e0028338817f))) (q (q (w 0x158a062c005082d 0x1434e40c9800a 0x34e00286a0819b 0x1bb206ac0050dc5) (w 0x1434540db800a 0x386002862e81bf 0x542072c0050e29 0x1436d40e7800a)) (q (w 0x32e00280ca81d3 0xfd2060c0050181 0x141a340ed800a 0x3c6002875081df) (w 0x3207ac0050619 0x140c5400d800a 0x3e6002846881ef 0xf7a07ec0050445)))) (q (q (q (w 0x143b240ff800a 0x42e00284808213 0x2f2089c0050235 0x1414240bd800a) (w 0x46600282c0822f 0x1aa2079c00501e5 0x1407d411b800a 0x40e002810281f7)) (q (w 0x17ea082c0050209 0x140e0411f800a 0x4c60028196825f 0x4fa099c00502cd) (w 0x1402d4137800a 0x4ee00281be80b7 0xda02ac00500a9 0x1431a4037800a))) (q (q (w 0x50600281b8827f 0x8620a2c00504d1 0x141314147800a 0x25e002809682a3) (w 0x95a0a9c0050441 0x141274155800a 0x576002824882b3 0x4a20afc005045d)) (q (w 0x1404f4129800a 0x476002811c813f 0x712056c0050159 0xc7424b4005800a) (w 0x31c4248a23062a 0x2c41378232818f 0x1ee01a807b0f4e 0x262058c1050131))))) (q (q (q (q (w 0x2bbc0f541658012 0x18741a9818111c6 0x5a6444884082cf 0x1ab20b6c8890ee5) (w 0x202a0b7c2391112 0x1c40e401f803e 0x1c3bb41739032 0x8243eb417d8ee6)) (q (w 0x1d9c026811a8307 0x25c0a8812f0462 0x4d408683268237 0x3640a883110112) (w 0x26209ac055012e 0x4bc0438bcd028e 0x25c09480e9028f 0x62e001804081d3))) (q (q (w 0x4bc3b9804d028d 0x3a40c5856d02a2 0x262026c1350236 0x25c04480d301e6) (w 0xc8c0ee8210812f 0x4a404b40d3837a 0xa8c06981a0812f 0x54409782310396)) (q (w 0x30a026c097009a 0x5640a286d714de 0x2240438bcd11e2 0x11e201ac03508fa) (w 0x2244329801b0bda 0x21a402a8c91010e 0x20340ba880f0a1a 0x18c3a540978462)))) (q (q (q (w 0xd4c12a80bd0132 0x7c48c8b51196a 0x15b4118804d012e 0x21040ba8842812f) (w 0x48c004842e817b 0x7ac3ab8ad309ae 0x23ec293825504f6 0x11f40fb805506a6)) (q (w 0x25c02680ff0ff2 0x186c0b140098ade 0x2432e81428187 0x1c0a182008013) (w 0x2f4004847d0462 0x12cc0c440098012 0x259433f80b308a6 0x2f3436b84908167))) (q (q (w 0x5641a48af90112 0x59205ec087000a 0x103439e843f0892 0x23ec106825504f6) (w 0x1b243b680b906a6 0x2f402a800d15ca 0x2ca069c36b009a 0xdb406340b38a1a)) (q (w 0x1b0c0598b330f82 0x1afc35380910dca 0x76c55d847d03ee 0x2b94364861d0a1a) (w 0x15404b80d306a2 0x2ec60f4091809a 0x1afc048800b8016 0x15457286c906a2))))))) (q (q (q (q (q (q (w 0x24623e81f7009a 0x2442ac87e91519 0x3436483510d7e 0x15404b80d315ca) (w 0x24623e81f7009a 0x23c4059c0fb01e9 0x11f41b58087179a 0x2bbc080837a8177)) (q (w 0x34e3648495151a 0x25c11680bb02fa 0x13402a847d03ee 0x24600480910462) (w 0x21c5e688a50165 0x832043c09106d6 0x20bc3fa8055029e 0x1341418091001a))) (q (q (w 0x2ce04b80090966 0xc5435f8a8d0099 0x9f414180b310c2 0x25c23e81f700aa) (w 0x21c3b980090fea 0x2302004c091009a 0x241bd4087951a 0x472004c35300aa)) (q (w 0x35a04bc08901b2 0x262b680910012 0x2460048a0f0081 0x3441982b71085) (w 0x2ce118801f009a 0x24118807b0471 0x8c4507801e80f7 0x30205dc0090082)))) (q (q (q (w 0x1dcc048884301f6 0x10403d80bb0006 0x8e203dc8890012 0x1ec00482310136) (w 0x1ec0fb81668123 0xb54400409b809a 0x2ec3f0809a8177 0x283c118800900f6)) (q (w 0x1140b740918122 0x1ad4146409b8472 0x8c4003812111fa 0x5dc2df82128177) (w 0x13414686b51316 0x1c2b781b3050e 0x19d205dc0bb0462 0x5cc05980bb012e))) (q (q (w 0x241b582310122 0x1dca004c88900f6 0x134006876d056e 0x246098876680f7) (w 0x25e00482310f96 0x4c401a80bd0fb1 0x104004803f0012 0x1f5c2ac8302806b)) (q (w 0x11f403d81310fa2 0x24026800d0462 0x4c40be400d812e 0x3400482310306) (w 0x232006c00d006a 0xeb4122817700a6 0x1342b780950996 0xd62b784f50f46))))) (q (q (q (q (w 0xdfc08280630e89 0x2401a810d083a 0xec2b7804d025a 0x1061aa8afc806b) (w 0x3400480350f89 0x11f401d81a0801b 0x15b40048231001a 0x1dc09d80668013)) (q (w 0x49c07a400d810a 0x4a4006809900e6 0x26201ac0850112 0x22c0a4806f00ea) (w 0x8ca026c129024a 0x334035830b0282 0x14e0aa809900de 0x5145a281ef01c9))) (q (q (w 0xd4c29381ea80c7 0x1bfa03dcad300eb 0x1a040f986f7078a 0xe8c28281610a3e) (w 0x1cac37e80410b66 0x2a3403a84e509ba 0xd4455d89b114ee 0x14e4f9805280eb)) (q (w 0x26403b813b00d5 0x3cc058407781e2 0x2561d88108811b 0x26204bc12501cd) (w 0x284077829f079a 0x860108cc703d2 0x1f42050c13b1189 0xb0c03b40b1830e)))) (q (q (q (w 0x1f6203bc1dd03c2 0xc0a059c7d7027a 0x243e787d70ab6 0x2f601187728177) (w 0x244128033104d 0x3e414c801a8067 0x19740a2809701da 0x9ec4d8401b8102)) (q (w 0x306055824c812f 0x133424480930a1d 0x33c00488110012 0x22404085310a16) (w 0x33600488271022 0x312c19e864d0c95 0xf3c17d856717ca 0x33440f80d78012))) (q (q (w 0x24413881108b2 0x11f443f8032819b 0xce0048827019a 0x4940268af900c5) (w 0x1dac026c0050692 0x18e00488110066 0x9ec26b8cb501b9 0x1541a988fb1092)) (q (w 0x59c00488110252 0x20843f284591006 0x18c01980091022 0xca031c009008e) (w 0x240238063141e 0x5600a87688067 0x22dc064843f0131 0x15464880890102)))))) (q (q (q (q (q (w 0x102404c40478252 0x204061865280c7 0x95402d873c8187 0x54023801b06a6) (w 0x15c449401581fe 0x2a7421c84dd018e 0xd4c47d8a231092 0xcc30e8b5f15ca)) (q (w 0x5405c8055008f 0x6c07f401583ee 0x294038816c8037 0x13400d4015802a) (w 0x5401f801500ba 0x6e2c780c2802b 0x13622c80c11019 0xf5c1f780650f75))) (q (q (w 0x30c45b858f087e 0x149413d874b0622 0x20141a989b104aa 0x1341fb845901ae) (w 0x74a026c459101a 0x266c35b8513077e 0x4a406e801108c2 0x4604b80ab01d6)) (q (w 0x16e0c0807500f5 0xe5c3fc801b0a35 0x9ec188805b0722 0x441a989b10a4a) (w 0x2cda008c1f7009a 0x49c35b80df03c6 0x574064809908c2 0x2404080890252)))) (q (q (q (w 0x1360ee82c28037 0x4601980110029 0x154c01381e31261 0x154c2ad802d0012) (w 0x1afa008c0330022 0x2bbc0238a9d0016 0x18745af81811362 0x23c035400b8066)) (q (w 0x37404c819d0276 0x49c0304027811a 0x272013c08d004e 0xf3c289899b0be2) (w 0x52016c56717ca 0x440fb800b8016 0x92017c02f0023 0x1f641fb80e1099a))) (q (q (w 0x9a012c0110076 0x21a013c1290cba 0x2a2c2d784d712fe 0x12bc25882790082) (w 0x106282844f0d06 0x222c24581d7139d 0x17842d784d7089a 0x32c17a8a231092)) (q (w 0x82c020864701ee 0x1efc22786830c3a 0x1f443e381f70a0a 0x940088027005a) (w 0xec0178033002a 0x942aa802a804b 0x29aa008c0330022 0x2a42c785ad0346))))) (q (q (q (q (w 0x9ec18885d30ba2 0x2041a989b10a4a 0x16c40040258156 0x206c40a87e101b6) (w 0x1952012c81b004a 0xb9c59c8277035a 0x7340ae81e30b4e 0x942a985550ab6)) (q (w 0x5440d80810112 0x4a012c0110066 0x205400540278796 0x2e00887cd004a) (w 0xdec02f827b042d 0xbac08680550272 0x2240f182e70692 0x2e01d800a8023))) (q (q (w 0x24c45b81ed09f1 0x5a40538613099a 0x2c0b487c90016 0xae0308098804b) (w 0xbe094808d133a 0xbc09d8b2b00d5 0x4a43eb8353011a 0x1d52017c65d0076)) (q (w 0xe4147404184aa 0xf24188832100d2 0xe6257828710c2 0x26401c864f0081) (w 0x2245a88cb5011a 0x18741a98b8506a6 0x1f5c473802f01c6 0x9400a812d0076)))) (q (q (q (w 0x1e3200ac8890016 0x14a005c0150016 0x4c40948005028a 0x54c4a780fe802b) (w 0x2a2012c13d006e 0x175418886530d1a 0x28c411c80bf0c36 0x1540128a0f1312)) (q (w 0x2c019800308fa 0x945078022804b 0x1ecc089402f8016 0x1874044804302be) (w 0xe0c0d080ff0206 0xbc01f847d0262 0x45c013402f8016 0x283c07f402783d2))) (q (q (w 0x70a01fc13d0073 0x78c04482eb0142 0xc23e803f08be 0x7fc2e6403f8aa6) (w 0x41c16c85b910be 0x1cc0778049016a 0x18e4042803d00fa 0xc01187670b1a)) (q (w 0x9a01ec0090aa6 0xfc0d088bb0232 0xbc2aa803d0262 0x24005847d0066) (w 0xe40bf8020804f 0x1dcc09887d708fa 0x1dcc09881708043 0x202c0058411005f))))))))) (q (q (q (q (q (q (w 0x86013800b0042 0x2ca013c2d50015 0x11f415280b70216 0x2a2c02740398006) (w 0xf600584e31136 0x31d201fc39518dd 0x113c01e40418b02 0x1874282805702ae)) (q (w 0x2c0198041007e 0x2a2c1328434807b 0x2c2718c7509aa 0xfc2ed844e807f) (w 0xcc005803d18de 0xec27180b0807b 0xcc005803d0aaa 0x2c0138039004e))) (q (q (w 0xb543eb40278042 0x84013803b007f 0x9401140218016 0xb5400580330ab6) (w 0x2c0108a0f0016 0x8c01c800a8047 0xec1d38760804b 0x2ea013c023010a)) (q (w 0x8423e80270122 0xe011800b0006 0xc019855b0079 0x1ab2001c021004a) (w 0x8e23e817f006e 0x8c07f802f0015 0x8e001800b0ee6 0x10b40cc837f0ea9)))) (q (q (q (w 0x840058115007e 0xe44480230006 0x1dda005c13b021d 0x6600187690032) (w 0xa7a010c0030a51 0x1b4028888d148a 0x23c40724023898e 0x960448077001a)) (q (w 0x26c00d804d19b5 0x3fc0448019004a 0x4f402240258006 0xc07f802508fa) (w 0x20744788030804b 0xd4081800d016a 0x9e0018089010a 0x9c003801502e5))) (q (q (w 0x56001836b0032 0x28c17381dd0189 0x52c07a40198112 0x21400680190206) (w 0x243c000400d8112 0x54006801f000e 0x24298836b004a 0xd9c0ef40158006)) (q (w 0x1b403340198112 0x21423280890222 0x6406240278006 0x281a013c089004e) (w 0xc44161837703ba 0x6e02a80890036 0x4a4046843d0055 0xc440bd402b8006))))) (q (q (q (q (w 0x4ec33c806b0d7e 0x29dc577802b003a 0x2d8c00d8845011a 0x440e812902c2) (w 0x1ff4414890f0a0a 0x9c00f8007107a 0x154298836b002a 0x31200ac0090006)) (q (w 0x1aa00dc0190112 0x26200ec08d015e 0x5cc094899d08fe 0xc00a88430036) (w 0x20c276816a804f 0x210c013801b02e6 0x522013c003002a 0x78404c806f0116))) (q (q (w 0x1ad2015c8a501ca 0x1fc421816b0612 0x1dcc015847d0006 0x72015c015004e) (w 0x4fc175814103c2 0x83a017c0190112 0xd9438b8141033a 0x2240f0807905ce)) (q (w 0xc600180151086 0x50438b89550465 0x26400e813301a2 0x2bc017803111b6) (w 0x210c096847d0032 0xc013802b002a 0x3c09d801c804f 0x544218019004e)))) (q (q (q (w 0x34003400f8006 0x552006c0031066 0x28c0a5807f0016 0x340f182eb05ce) (w 0x1a005c089004a 0x4400188330036 0x2e1b5800f0016 0x2c42180ad105d)) (q (w 0x2e04a8003001e 0xac2006c003030a 0x7a007c0510096 0x46001800d0036) (w 0x1f5c00b809f02b5 0x340088465000e 0x3f2005c0950016 0x222400f400d8222))) (q (q (w 0x1dda00ac0030023 0xb2a006c003001a 0x4aa00bc00d031a 0x4c17783ab169a) (w 0x14ec27481d1077e 0x3bc27c85050eb6 0xbb4083876d0b5a 0x2240518bd70052)) (q (w 0x1da43b980bd0ab6 0x5c3b584590c26 0x240058085001a 0x3c3ac400d802a) (w 0x116440e811506fe 0x8c006800b0006 0x1194006c0030022 0x47c06a8062801f)))))) (q (q (q (w 0xd245f98759032a 0x154092800501ca 0x156c00081730fb6 0x2c00188431052) (w 0x16004800d001e 0x20409b80cf0665 0x4406988448023 0x29dc33b80210856)) (q (w 0x2aec04487fd107a 0x2d8c0b085050a16 0x401680551066 0x3400588290ab6) (w 0x140be80090006 0x210c2ad800102e6 0x3400588290fb6 0x60048003001e))) (q (q (w 0x1ad4280400582f2 0x3c00381910a92 0x2e49e800a8013 0x5cc005800900b1) (w 0x3c003814d0ee6 0x222400080050006 0x76 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h15 h28 h44 h58 h59 h64 h78 h81 h91 h92 h100 h108 h112 h120 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4114,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1892 101),(R u121 Z2977 121)⟩,⟨(R u100 Z182 100),Z1190,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨Z500,(R Z1470 u157 157),(R (R u112 (R (R Z2486 u104 104) u108 108) 112) u128 128),Z3668⟩,⟨(R u15 Z783 15),Z1640,(R u37 (R u21 Z2716 21) 37),Z3990⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1050 21),(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨Z336,(R u120 Z1224 120),(R Z2299 u173 173),Z3471⟩,⟨(R u91 Z546 91),(R Z1521 u14 14),(R (R Z2566 u58 58) u178 178),Z3810⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,(R u120 Z2793 120),Z4026⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4165,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u101 Z1996 101),Z3178⟩,⟨Z406,Z1288,(R u78 Z2365 78),Z3522⟩,⟨Z602,Z1544,(R (R Z2619 u59 59) u179 179),Z3900⟩,⟨Z924,Z1782,(R u120 Z2842 120),Z4047⟩⟩,⟨⟨Z146,(R u21 Z1141 21),(R u121 Z2106 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z473,(R Z1340 u92 92),(R u15 Z2400 15),Z3613⟩,⟨(R u78 Z720 78),(R u91 Z1586 91),(R u100 Z2676 100),Z3925⟩,⟨(R u91 Z970 91),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4119,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1022,(R u101 Z1901 101),(R u121 Z2981 121)⟩,⟨(R u100 Z186 100),Z1199,Z2211,Z3353⟩,⟨(R u78 Z504 78),(R u85 Z1482 85),(R u121 Z2516 121),Z3742⟩,⟨(R u78 Z814 78),(R Z1656 u128 128),(R u101 (R u85 Z2742 85) 101),Z4003⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R Z1957 u104 104),Z3129⟩,⟨Z364,Z1229,(R u101 Z2313 101),Z3493⟩,⟨(R u91 Z558 91),(R u78 Z1529 78),Z2589,Z3820⟩,⟨Z897,(R Z1735 u36 36),Z2797,Z4031⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1106 85),(R Z2009 u104 104),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u1 Z421 1),Z1305,(R u112 Z2369 112),Z3547⟩,⟨(R (R Z615 u92 92) u108 108),Z1553,(R Z2641 u123 123),Z3905⟩,⟨(R Z930 u81 81),(R u100 Z1796 100),(R (R u120 (R Z2906 u104 104) 120) u128 128),Z4066⟩⟩,⟨⟨Z158,(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u128 128)⟩,⟨(R Z480 u14 14),(R (R (R u91 Z1390 91) u92 92) u123 123),(R u112 Z2411 112),Z3639⟩,⟨(R u15 Z728 15),(R Z1603 u79 79),(R u120 Z2680 120),Z3930⟩,⟨(R u91 Z980 91),(R (R (R u100 Z1869 100) u104 104) u108 108),(R u121 Z2934 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4125,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1037 u92 92),(R u37 Z1907 37),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨(R u78 Z284 78),Z1214,(R (R Z2221 u108 108) u123 123),Z3385⟩,⟨Z516,Z1500,Z2548,Z3747⟩,⟨(R u112 (R u78 Z818 78) 112),(R u37 (R u1 Z1666 1) 37),Z2770,Z4013⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R u121 Z3143 121)⟩,⟨(R Z377 u136 136),(R u57 Z1254 57),Z2335,Z3500⟩,⟨Z567,(R u78 Z1536 78),Z2594,Z3825⟩,⟨Z903,(R u100 Z1752 100),Z2824,Z4036⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1110 85),(R u57 Z2070 57),(R Z3205 u128 128)⟩,⟨(R u65 Z443 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2373 78),Z3560⟩,⟨(R (R Z643 u5 5) u14 14),Z1562,(R Z2646 u123 123),Z3911⟩,⟨Z936,(R u100 Z1800 100),(R (R u120 (R Z2910 u104 104) 120) u128 128),Z4072⟩⟩,⟨⟨Z173,(R u85 Z1166 85),(R Z2164 u108 108),(R Z3263 u123 123)⟩,⟨Z489,Z1447,Z2420,Z3645⟩,⟨(R u15 Z734 15),Z1620,(R u120 Z2686 120),Z3935⟩,⟨Z989,(R u37 Z1876 37),(R u121 Z2942 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1041 u92 92),(R u37 Z1913 37),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨(R u78 Z293 78),Z1219,(R u37 Z2284 37),Z3417⟩,⟨(R u15 Z525 15),Z1511,Z2560,Z3769⟩,⟨(R u112 Z823 112),(R u101 (R u65 Z1692 65) 101),(R Z2777 u56 56),Z4020⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4158,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u37 Z1972 37),Z3158⟩,⟨(R Z402 u104 104),(R u121 Z1271 121),(R u112 Z2356 112),Z3506⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1540 78),Z2613,Z3871⟩,⟨Z920,Z1757,(R u120 Z2838 120),Z4042⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1131 21),(R u121 Z2093 121),Z3209⟩,⟨Z459,(R Z1336 u92 92),Z2394,Z3602⟩,⟨(R u78 Z708 78),(R Z1575 u27 27),Z2656,Z3917⟩,⟨(R Z957 u27 27),Z1811,(R u57 Z2925 57),Z4077⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1171 85),Z2168,Z3321⟩,⟨(R u78 Z496 78),(R u21 Z1456 21),(R (R u112 (R (R Z2482 u104 104) u108 108) 112) u128 128),Z3661⟩,⟨(R (R u15 Z745 15) u143 143),(R (R Z1630 u64 64) u160 160),(R u120 Z2691 120),Z3981⟩,⟨Z1001,(R u37 (R Z1888 u5 5) 37),(R u121 Z2973 121),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4116,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1894 101),(R u121 Z2978 121)⟩,⟨(R u100 Z183 100),Z1193,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨Z501,(R u85 Z1475 85),(R (R u112 (R (R Z2487 u104 104) u108 108) 112) u128 128),Z3670⟩,⟨(R u15 Z785 15),(R Z1653 u92 92),(R u37 (R u21 Z2719 21) 37),Z3995⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1052 21),(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R u120 Z1226 120),(R u101 Z2304 101),Z3475⟩,⟨Z547,(R Z1524 u14 14),(R (R Z2567 u58 58) u178 178),Z3811⟩,⟨Z883,Z1729,(R u120 Z2794 120),Z4027⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4166,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1102 u150 150),(R u101 Z1998 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z408 1),Z1293,(R u112 Z2366 112),Z3524⟩,⟨(R Z612 u92 92),(R u78 Z1545 78),(R (R Z2620 u59 59) u179 179),Z3901⟩,⟨Z925,Z1785,Z2849,Z4048⟩⟩,⟨⟨Z149,(R u21 Z1142 21),(R u121 Z2109 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z474,(R u91 Z1379 91),(R u15 Z2401 15),Z3632⟩,⟨(R u78 Z721 78),Z1588,Z2677,Z3926⟩,⟨(R u91 Z971 91),(R (R (R u100 Z1866 100) u104 104) u108 108),(R u121 Z2931 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4121,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1027,(R u101 (R Z1904 u69 69) 101),(R u121 Z2982 121)⟩,⟨(R u100 Z187 100),(R Z1205 u56 56),(R (R Z2217 u108 108) u123 123),Z3359⟩,⟨Z505,(R u85 Z1487 85),(R Z2537 u81 81),Z3743⟩,⟨(R u78 Z815 78),(R (R Z1657 u92 92) u128 128),(R u101 (R u85 Z2745 85) 101),Z4005⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4148,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1062 85),Z1958,(R u121 Z3132 121)⟩,⟨Z370,Z1235,(R u101 Z2317 101),Z3495⟩,⟨(R Z560 u79 79),Z1530,Z2590,Z3821⟩,⟨Z898,(R u100 Z1749 100),Z2804,Z4032⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1107 85),(R (R (R Z2032 u36 36) u48 48) u56 56),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z429 u137 137),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u112 (R u78 Z2370 78) 112),Z3553⟩,⟨(R (R Z616 u92 92) u108 108),(R u15 Z1556 15),(R Z2642 u123 123),Z3907⟩,⟨(R Z932 u81 81),(R u100 Z1797 100),(R (R u120 Z2907 120) u128 128),Z4068⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z484 u14 14),(R (R (R u91 Z1391 91) u92 92) u123 123),(R u112 Z2413 112),Z3641⟩,⟨(R u15 Z729 15),Z1606,(R u100 Z2683 100),Z3932⟩,⟨Z981,(R (R (R u100 Z1870 100) u104 104) u108 108),(R u121 Z2939 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4126,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R u37 Z1910 37),(R (R (R (R Z3101 u92 92) u108 108) u123 123) u128 128)⟩,⟨(R u78 Z287 78),(R u120 Z1215 120),(R Z2222 u123 123),Z3388⟩,⟨(R u15 Z517 15),Z1501,Z2551,Z3749⟩,⟨(R u112 (R u78 Z819 78) 112),(R u37 (R u1 Z1672 1) 37),Z2771,Z4015⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1969 37),(R u121 Z3144 121)⟩,⟨(R Z379 u136 136),(R Z1256 u27 27),Z2346,Z3501⟩,⟨Z576,Z1537,Z2600,Z3854⟩,⟨Z904,(R u100 Z1753 100),(R Z2829 u56 56),Z4037⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1111 85),(R u57 Z2074 57),(R Z3206 u128 128)⟩,⟨(R u65 Z446 65),Z1331,(R u78 Z2374 78),Z3561⟩,⟨(R u78 Z650 78),(R u15 Z1563 15),Z2647,Z3913⟩,⟨Z942,(R u100 Z1801 100),(R (R u120 (R Z2911 u104 104) 120) u128 128),Z4073⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1167 85),(R Z2165 u108 108),Z3317⟩,⟨(R u78 Z491 78),(R u21 Z1449 21),Z2425,Z3647⟩,⟨(R u15 Z735 15),(R (R Z1627 u28 28) u160 160),Z2688,Z3937⟩,⟨Z990,(R u37 Z1879 37),(R u121 Z2943 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4131,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1044 21),(R u37 Z1914 37),Z3105⟩,⟨(R Z296 u69 69),Z1220,(R u37 Z2285 37),Z3418⟩,⟨(R u15 Z530 15),Z1513,(R (R Z2562 u58 58) u178 178),Z3773⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),(R u120 Z2790 120),Z4021⟩⟩,⟨⟨⟨Z87,Z4159,Z87,Z87⟩,(R u21 Z1080 21),(R u37 Z1974 37),Z3166⟩,⟨(R Z403 u104 104),(R u121 (R u91 Z1274 91) 121),(R u112 Z2358 112),Z3517⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1541,(R (R Z2615 u59 59) u179 179),Z3872⟩,⟨Z921,Z1758,(R u120 Z2839 120),Z4043⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1132 21),(R u121 Z2096 121),(R Z3210 u128 128)⟩,⟨Z462,(R Z1337 u92 92),(R u15 Z2395 15),Z3604⟩,⟨(R u78 Z710 78),(R u91 Z1580 91),Z2662,Z3920⟩,⟨(R Z962 u27 27),Z1817,(R u57 Z2926 57),Z4078⟩⟩,⟨⟨Z178,Z1182,(R Z2169 u108 108),Z3322⟩,⟨(R u78 Z497 78),(R u21 Z1458 21),(R u112 (R (R Z2483 u104 104) u108 108) 112),Z3663⟩,⟨(R (R u15 Z748 15) u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 (R u100 Z2692 100) 120),Z3983⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1889 101),(R u121 Z2974 121),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4117,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1016,(R u101 Z1896 101),(R u121 Z2979 121)⟩,⟨Z184,Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u78 Z502 78),(R u85 Z1478 85),(R u57 Z2490 57),Z3689⟩,⟨Z794,(R (R Z1654 u92 92) u128 128),(R u37 (R u21 Z2720 21) 37),Z3997⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4145,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1057 21),(R u101 Z1940 101),(R u57 Z3118 57)⟩,⟨Z354,(R u120 Z1227 120),(R u101 Z2310 101),Z3488⟩,⟨(R u91 Z548 91),(R Z1525 u14 14),Z2586,Z3816⟩,⟨Z894,Z1732,(R u120 Z2795 120),Z4028⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4167,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1103 85),(R u101 Z1999 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),Z1294,(R u112 Z2367 112),Z3525⟩,⟨(R Z613 u108 108),(R u78 Z1546 78),Z2627,Z3903⟩,⟨Z927,(R Z1787 u36 36),Z2850,Z4049⟩⟩,⟨⟨Z152,(R u21 Z1144 21),Z2117,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z475,(R u91 Z1384 91),(R u15 Z2402 15),Z3635⟩,⟨(R u78 Z723 78),(R u91 Z1592 91),(R u120 Z2678 120),Z3927⟩,⟨Z972,(R (R u100 Z1867 100) u104 104),(R u121 Z2932 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4122,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,Z1905,Z2998⟩,⟨Z188,(R Z1206 u56 56),(R (R Z2219 u108 108) u123 123),Z3375⟩,⟨Z512,(R u85 Z1488 85),Z2541,Z3745⟩,⟨(R u112 (R u78 Z816 78) 112),(R (R Z1658 u92 92) u128 128),(R u101 (R u85 Z2746 85) 101),Z4006⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4149,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1064 85),(R u37 Z1959 37),(R u121 Z3137 121)⟩,⟨(R Z375 u136 136),(R u57 Z1242 57),Z2325,Z3496⟩,⟨Z565,(R u78 Z1532 78),Z2591,Z3823⟩,⟨Z899,(R u100 Z1750 100),Z2806,Z4033⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1108 85),Z2064,Z3193⟩,⟨(R u65 Z434 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u112 (R u78 Z2371 78) 112),Z3557⟩,⟨(R (R Z617 u92 92) u108 108),Z1557,(R Z2644 u123 123),Z3908⟩,⟨(R Z933 u81 81),(R u100 Z1798 100),(R u120 (R Z2908 u104 104) 120),Z4069⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u78 Z486 78),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u112 Z2414 112),Z3642⟩,⟨(R u15 Z730 15),Z1608,(R u120 Z2684 120),Z3933⟩,⟨(R u91 Z982 91),(R u37 Z1873 37),(R u121 Z2940 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u92 92),(R u37 Z1911 37),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨(R u78 Z288 78),(R u120 Z1217 120),Z2276,Z3412⟩,⟨(R u15 Z519 15),Z1504,Z2553,Z3756⟩,⟨(R u112 Z821 112),(R u37 (R u1 Z1677 1) 37),(R Z2774 u56 56),Z4017⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4156,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u37 Z1970 37),(R u121 Z3150 121)⟩,⟨Z400,(R u121 (R u91 Z1265 91) 121),(R (R Z2351 u14 14) u48 48),Z3503⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1538 78),Z2606,Z3866⟩,⟨Z906,(R u100 Z1754 100),(R Z2830 u56 56),Z4039⟩⟩,⟨⟨(R u65 Z125 65),Z1129,(R u57 Z2076 57),(R Z3207 u128 128)⟩,⟨(R u65 Z447 65),Z1334,(R u78 Z2375 78),Z3598⟩,⟨(R u78 Z654 78),(R u15 Z1569 15),Z2649,Z3915⟩,⟨Z943,Z1808,(R u57 Z2923 57),Z4074⟩⟩,⟨⟨Z175,(R u85 Z1168 85),(R Z2166 u108 108),Z3318⟩,⟨(R u78 Z492 78),(R u21 Z1452 21),(R Z2434 u79 79),Z3649⟩,⟨(R u15 Z736 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u100 Z2689 100),Z3938⟩,⟨Z992,(R u37 Z1880 37),(R u121 Z2944 121),Z4097⟩⟩⟩,⟨⟨⟨⟨Z35,Z4132,Z35,Z35⟩,(R u21 Z1046 21),(R u101 Z1936 101),(R u57 Z3106 57)⟩,⟨(R u15 Z308 15),(R u120 Z1221 120),(R u37 Z2287 37),Z3445⟩,⟨(R u91 Z541 91),Z1515,(R (R Z2563 u58 58) u178 178),Z3774⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R u120 Z2791 120),Z4023⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,(R u21 Z1081 21),(R Z1983 u167 167),Z3167⟩,⟨(R Z404 u104 104),(R u121 (R u91 Z1277 91) 121),(R u112 (R u78 Z2359 78) 112),Z3519⟩,⟨Z592,(R u78 Z1542 78),(R (R Z2616 u59 59) u179 179),Z3895⟩,⟨Z922,Z1763,(R u120 Z2840 120),Z4044⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1133 21),(R u121 Z2100 121),Z3211⟩,⟨Z463,(R Z1338 u92 92),(R u15 Z2398 15),Z3609⟩,⟨(R u78 Z718 78),Z1583,(R (R Z2670 u36 36) u56 56),Z3922⟩,⟨(R u91 Z967 91),(R u100 Z1848 100),(R u57 Z2927 57),Z4081⟩⟩,⟨⟨(R u100 Z180 100),Z1187,Z2170,Z3323⟩,⟨(R u78 Z498 78),(R u21 Z1462 21),(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3665⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u100 Z2693 100),Z3987⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1890 101),(R u121 Z2975 121),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4118,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R u101 Z1898 101),(R u121 Z2980 121)⟩,⟨(R u100 Z185 100),Z1196,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352⟩,⟨(R u78 Z503 78),(R u85 Z1481 85),Z2511,Z3696⟩,⟨(R (R Z803 u14 14) u48 48),(R (R Z1655 u92 92) u128 128),(R u101 (R u85 Z2736 85) 101),Z4001⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R u57 Z3124 57)⟩,⟨Z359,(R u120 Z1228 120),(R u101 Z2311 101),Z3491⟩,⟨(R u91 Z554 91),Z1527,Z2588,Z3817⟩,⟨Z896,(R Z1734 u36 36),Z2796,Z4029⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1104 85),(R u101 Z2000 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),Z1296,(R u112 (R u78 Z2368 78) 112),Z3546⟩,⟨(R (R Z614 u92 92) u108 108),Z1548,Z2639,Z3904⟩,⟨Z929,(R Z1788 u36 36),Z2858,Z4065⟩⟩,⟨⟨Z155,(R u21 Z1145 21),Z2135,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z479,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u112 Z2409 112),Z3637⟩,⟨(R u15 Z725 15),(R u91 Z1597 91),(R u120 (R u100 Z2679 100) 120),Z3929⟩,⟨(R u91 Z979 91),(R (R u100 Z1868 100) u108 108),(R u121 Z2933 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4123,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u92 92),(R u37 Z1906 37),Z3052⟩,⟨(R (R Z272 u5 5) u14 14),Z1213,(R (R Z2220 u108 108) u123 123),Z3380⟩,⟨(R u15 Z513 15),Z1496,Z2547,Z3746⟩,⟨(R u78 Z817 78),Z1659,Z2753,Z4011⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4151,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u37 Z1960 37),(R u121 Z3138 121)⟩,⟨(R Z376 u136 136),(R u57 Z1245 57),Z2329,Z3498⟩,⟨Z566,Z1533,Z2593,Z3824⟩,⟨Z901,(R u100 Z1751 100),Z2823,Z4035⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1109 85),(R u57 Z2067 57),Z3204⟩,⟨(R u65 Z441 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2372,Z3559⟩,⟨(R u15 Z634 15),(R u15 Z1561 15),(R Z2645 u123 123),Z3910⟩,⟨(R Z934 u81 81),(R u100 Z1799 100),(R (R u120 (R Z2909 u104 104) 120) u128 128),Z4071⟩⟩,⟨⟨Z172,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3262 u123 123) u128 128)⟩,⟨Z488,(R (R u91 Z1393 91) u123 123),(R u112 Z2416 112),Z3644⟩,⟨(R u15 Z731 15),Z1609,(R u120 (R u100 Z2685 100) 120),Z3934⟩,⟨(R Z985 u81 81),(R u37 Z1875 37),(R u121 Z2941 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1040 u92 92),(R u37 Z1912 37),(R (R (R (R Z3103 u92 92) u108 108) u123 123) u128 128)⟩,⟨(R u78 Z291 78),(R u120 Z1218 120),(R u37 Z2278 37),Z3415⟩,⟨Z521,Z1507,Z2557,Z3765⟩,⟨(R u112 Z822 112),(R u37 (R u1 Z1678 1) 37),(R Z2776 u56 56),Z4019⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4157,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u37 Z1971 37),Z3155⟩,⟨(R Z401 u104 104),(R u121 Z1268 121),(R (R Z2353 u14 14) u48 48),Z3505⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1539,Z2610,Z3868⟩,⟨Z908,Z1755,(R u120 Z2837 120),Z4040⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1130 21),(R u57 Z2080 57),(R Z3208 u128 128)⟩,⟨Z455,(R Z1335 u92 92),Z2382,Z3601⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1573 15),Z2651,Z3916⟩,⟨Z946,Z1809,(R u57 Z2924 57),Z4076⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1170 85),(R Z2167 u108 108),Z3319⟩,⟨Z495,(R u21 Z1455 21),(R u112 Z2465 112),Z3651⟩,⟨(R u15 Z741 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 (R u100 Z2690 100) 120),Z3939⟩,⟨Z999,(R u37 Z1885 37),(R (R u121 Z2945 121) u123 123),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4141,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1048 21),(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨(R Z323 u5 5),(R u120 Z1223 120),(R u37 Z2290 37),Z3449⟩,⟨Z542,Z1518,(R (R Z2565 u58 58) u178 178),Z3794⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),(R u120 Z2792 120),Z4024⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4161,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z3168⟩,⟨(R Z405 u104 104),(R u121 Z1280 121),(R u78 Z2362 78),Z3521⟩,⟨Z596,(R u78 Z1543 78),(R (R Z2618 u59 59) u179 179),Z3898⟩,⟨Z923,Z1765,(R u120 Z2841 120),Z4045⟩⟩,⟨⟨Z141,(R u21 Z1140 21),(R u121 Z2102 121),Z3225⟩,⟨Z469,Z1339,Z2399,Z3610⟩,⟨(R u78 Z719 78),(R u91 Z1584 91),(R u120 Z2674 120),Z3923⟩,⟨Z969,(R u100 Z1854 100),(R u57 Z2928 57),Z4082⟩⟩,⟨⟨Z181,Z1188,Z2188,Z3325⟩,⟨Z499,(R u21 Z1467 21),(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3666⟩,⟨(R u15 Z782 15),Z1634,(R u37 (R u21 Z2710 21) 37),Z3989⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1891 101),(R u121 Z2976 121),Z4102⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
