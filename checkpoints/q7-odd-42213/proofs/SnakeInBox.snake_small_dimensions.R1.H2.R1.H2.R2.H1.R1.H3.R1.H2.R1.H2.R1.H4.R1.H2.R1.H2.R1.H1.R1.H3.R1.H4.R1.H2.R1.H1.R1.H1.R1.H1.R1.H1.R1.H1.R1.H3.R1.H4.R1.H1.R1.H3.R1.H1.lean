import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2695507 : Store4 := (node (node (node (node (node (lf 155653) (lf 385069) (lf 1695823) (lf 1711436586065559612)) (node (lf 9731956871) (lf 106114751783057) (lf 9076798001593970114710) (lf 3244315)) (node (lf 14429642887) (lf 864792845361676440) (lf 1603340847750348836) (lf 3424597)) (node (lf 29140078370853) (lf 141300197695665) (lf 132507192058063) (lf 3506557))) (node (node (lf 13221601413) (lf 11879686309) (lf 62128917192781) (lf 210014909087806)) (node (lf 7674638256168252850316) (lf 3959857203) (lf 1810525) (lf 3195179)) (node (lf 1269907) (lf 35738221977645) (lf 9076843046387410583718) (lf 3342685)) (node (lf 99517413499013) (lf 15369674949) (lf 132507192107217) (lf 1736788))) (node (node (lf 13355901063) (lf 91277957943850287122137102) (lf 132505178579089) (lf 3252619)) (node (lf 46730922074131) (lf 1387141674136010772) (lf 15101305037) (lf 3277117)) (node (lf 10403111055) (lf 12953559213) (lf 62129722662989) (lf 3359079)) (node (lf 96218610196615) (lf 127008023109831) (lf 811059) (lf 96218610196615))) (node (node (lf 92918464454789) (lf 62126769446959) (lf 981902380739747986) (lf 3391763)) (node (lf 14295408773) (lf 16577454247) (lf 193520556703776) (lf 3342661)) (node (lf 53330676293649) (lf 1564859) (lf 139104127590573) (lf 3482023)) (node (lf 1333091880732508168) (lf 1695949) (lf 2023639) (lf 1333091880732508168)))) (node (node (node (lf 9798992004) (lf 1433773) (lf 5302181903) (lf 141304224768237)) (node (lf 113811198713999) (lf 97318390276241) (lf 1843413) (lf 3309861)) (node (lf 18143619768341) (lf 4228341811) (lf 1062977070778040484) (lf 3359063)) (node (lf 55528088969221) (lf 9445602264933595545760) (lf 131957436039342) (lf 3408255))) (node (node (lf 1105927) (lf 11611185293) (lf 12396716465226540220432) (lf 141304224686305)) (node (lf 1543675923) (lf 12550840499) (lf 53332555767885) (lf 3522863)) (node (lf 12550627475) (lf 11658630518499585720364) (lf 15638257893) (lf 3440993)) (node (lf 810742502202318980) (lf 1026937276964839556) (lf 141303419347121) (lf 1884262))) (node (node (lf 13745036271623) (lf 12819226791) (lf 132506252353681) (lf 3326211)) (node (lf 46732801155093) (lf 103915996881045) (lf 16980353237) (lf 3326271)) (node (lf 14966841499) (lf 139100905971885) (lf 68726792429645) (lf 3506535)) (node (lf 127004935774343) (lf 1908935) (lf 2023651) (lf 127004935774343))) (node (node (lf 11342520453) (lf 62125695672361) (lf 1531274456545771540) (lf 3227927)) (node (lf 1237015) (lf 1107986675349635222) (lf 9445746397716005126304) (lf 3162443)) (node (lf 1581217) (lf 35738356260897) (lf 1135037413527748780) (lf 3391859)) (node (lf 97318121824393) (lf 6241787981) (lf 8389615675) (lf 97318121824393)))) (node (node (node (lf 4630585349) (lf 1417261) (lf 13893165199) (lf 141304224522429)) (node (lf 927837190414786694) (lf 132503030833297) (lf 1794139) (lf 3326247)) (node (lf 1261025489527685140) (lf 16845889723) (lf 1892455) (lf 3490135)) (node (lf 10773348923201055662084) (lf 1613893) (lf 62129856946225) (lf 3539327))) (node (node (lf 1543626759) (lf 8707709976289488437388) (lf 132506252353743) (lf 141304157569248)) (node (lf 10403094675) (lf 12550824083) (lf 12839366271999406669900) (lf 3375413)) (node (lf 14832607387) (lf 12953559227) (lf 15638257833) (lf 3539297)) (node (lf 1368103) (lf 56630687883271) (lf 8892402629997261095088) (lf 1368103))) (node (node (lf 22541666230281) (lf 16040583343) (lf 5704933395) (lf 3514795)) (node (lf 12147925139) (lf 846776247694688404) (lf 15101321423) (lf 3440961)) (node (lf 999903581619568790) (lf 4362592315) (lf 13429788191944442740780) (lf 3342701)) (node (lf 1035923583082487942) (lf 1613961) (lf 2056403) (lf 1035923583082487942))) (node (node (lf 11342651529) (lf 62126769446953) (lf 14295916693) (lf 3375385)) (node (lf 1252047976952643590) (lf 12416622761) (lf 15504023779) (lf 3293515)) (node (lf 12953329809) (lf 1441187619047604256) (lf 62129856897071) (lf 3449251)) (node (lf 128105521160357) (lf 7315628109) (lf 16980598971) (lf 128105521160357)))) (node (node (node (lf 10000343173) (lf 4094009381) (lf 8781650092566125265038) (lf 1153060609606779068)) (node (lf 82209907429036952849055752) (lf 132504104607889) (lf 12765696388745191374874) (lf 3457321)) (node (lf 12416393365) (lf 1548349) (lf 1612345298024710182) (lf 3178845)) (node (lf 125905692598437) (lf 1459221259950268420) (lf 13577312605488510795824) (lf 1245208))) (node (node (lf 10134560903) (lf 7449485359) (lf 16174948557) (lf 3162371)) (node (lf 14161240211) (lf 33538661720085) (lf 12839492374438441812044) (lf 3506485)) (node (lf 990895282853200020) (lf 16980091067) (lf 16175145129) (lf 3424613)) (node (lf 1324083581899038726) (lf 13893165191) (lf 1007715) (lf 1324083581899038726))) (node (node (lf 9731907719) (lf 35737416622121) (lf 14295916691) (lf 3293449)) (node (lf 12147957909) (lf 12819308695) (lf 1843297) (lf 3547567)) (node (lf 1318945) (lf 12953575611) (lf 139104396091597) (lf 3375473)) (node (lf 26940786647049) (lf 647245) (lf 1728691) (lf 26940786647049))) (node (node (lf 13758505101) (lf 91882494649641645491191824) (lf 188022327492678) (lf 3490073)) (node (lf 10268893319) (lf 12416524441) (lf 1603340847750594628) (lf 3293521)) (node (lf 12953329809) (lf 106115557171377) (lf 7449927759) (lf 3391869)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 68727732019293) (lf 8560081976655523119240))))) (node (node (node (node (lf 141838207991812) (lf 483373) (lf 5436465223) (lf 14020088513050138345532)) (node (lf 113809185431687) (lf 132504104607919) (lf 1761493) (lf 3293467)) (node (lf 1761431) (lf 4228358203) (lf 130307497681061) (lf 3473749)) (node (lf 55528357437477) (lf 141300197695649) (lf 132507192058031) (lf 3539325))) (node (node (lf 11074183301) (lf 11879686285) (lf 53331750395921) (lf 25636585534)) (node (lf 7674638256168252850312) (lf 3557187603) (lf 53332555817045) (lf 3244331)) (node (lf 1532059) (lf 68723839311925) (lf 9076870068535266164902) (lf 3318163)) (node (lf 125906229502117) (lf 14295801989) (lf 141303419363537) (lf 1753174))) (node (node (lf 13356032135) (lf 11879702695) (lf 16175079633) (lf 3260675)) (node (lf 46732801122323) (lf 101716973740197) (lf 16980386013) (lf 3211583)) (node (lf 12819062935) (lf 139101174472877) (lf 62129722662957) (lf 3408231)) (node (lf 127005338443943) (lf 1035945575865442438) (lf 679987) (lf 127005338443943))) (node (node (lf 9731907717) (lf 62125695688721) (lf 1744981) (lf 3522835)) (node (lf 14295670933) (lf 855785096216887446) (lf 1585320401323032608) (lf 3227975)) (node (lf 1297089473536073744) (lf 1564847) (lf 139104127393965) (lf 3506545)) (node (lf 1333091880732491784) (lf 1794253) (lf 2056315) (lf 1333091880732491784)))) (node (node (node (lf 1089541) (lf 1532077) (lf 16040730831) (lf 141304224768221)) (node (lf 11745222791) (lf 132503030833321) (lf 1745049) (lf 3211559)) (node (lf 13745439023113) (lf 4228341787) (lf 1044961022799544484) (lf 3408215)) (node (lf 29140078338053) (lf 9445602264933595480224) (lf 131407076245678) (lf 3441023))) (node (node (lf 1543577607) (lf 15906218149) (lf 15101206735) (lf 141304224686273)) (node (lf 5570224147) (lf 12148170899) (lf 68725987057749) (lf 3178801)) (node (lf 10403094669) (lf 11658900736126696767532) (lf 128108608659625) (lf 3473761)) (node (lf 1026915284316102788) (lf 1630279) (lf 132507057660081) (lf 1966192))) (node (node (lf 22541666164743) (lf 11745419407) (lf 1728595) (lf 3350935)) (node (lf 46732801122309) (lf 846777897163571364) (lf 16980353229) (lf 3350935)) (node (lf 14966513807) (lf 16980091061) (lf 68726792429613) (lf 3539303)) (node (lf 11745419399) (lf 1630345) (lf 2023635) (lf 11745419399))) (node (node (lf 92919001391241) (lf 35737416605713) (lf 1531270608053633044) (lf 3277079)) (node (lf 47830433718291) (lf 1107989974287171734) (lf 1859683) (lf 3195211)) (node (lf 1843361) (lf 35738356162593) (lf 1957999) (lf 3424627)) (node (lf 128104984289447) (lf 7315529805) (lf 1007707) (lf 128104984289447)))) (node (node (node (lf 2483200005) (lf 3288703013) (lf 16040845519) (lf 139104127525053)) (node (lf 44532435656713) (lf 106114751733905) (lf 6241869907) (lf 3375401)) (node (lf 1261021641035644936) (lf 12550824091) (lf 61029808365639) (lf 3539287)) (node (lf 10773348927599370608644) (lf 55531042086981) (lf 62129722499121) (lf 105562780467216))) (node (node (lf 2617434119) (lf 1433647) (lf 123709085573265) (lf 141304157569216)) (node (lf 14161191059) (lf 1482805) (lf 12839492374438441861204) (lf 3391797)) (node (lf 12684894357) (lf 139101174472891) (lf 16175145189) (lf 3228003)) (node (lf 25841275035655) (lf 1468229558850871302) (lf 9445818464107209818288) (lf 25841275035655))) (node (node (lf 9739988966106397196292) (lf 16040452239) (lf 6107619411) (lf 3547567)) (node (lf 14295408787) (lf 846777897163456660) (lf 14967070935) (lf 3473729)) (node (lf 999903581619568782) (lf 4362592303) (lf 139104396091621) (lf 3211631)) (node (lf 1384489) (lf 1712265) (lf 2056371) (lf 1384489))) (node (node (lf 1155085) (lf 62125695639569) (lf 14832803989) (lf 3408153)) (node (lf 10268893331) (lf 12416622745) (lf 1876069) (lf 3342667)) (node (lf 15100813457) (lf 1441187618913386528) (lf 7584211023) (lf 3187075)) (node (lf 101716705222793) (lf 15906513101) (lf 16846119099) (lf 101716705222793)))) (node (node (node (lf 11074084997) (lf 7315234853) (lf 1712209) (lf 1139548160517701820)) (node (lf 6493974569610265067656) (lf 8855301943827497320616) (lf 14967070875) (lf 3506473)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 1612349146650951718) (lf 3195229)) (node (lf 99517145063557) (lf 14295867589) (lf 1657386792661942320) (lf 1376296))) (node (node (lf 11208302727) (lf 4228243495) (lf 14027432081) (lf 3187075)) (node (lf 7748434236364146507923) (lf 1387141674136125476) (lf 15101305051) (lf 3522869)) (node (lf 990895282853200012) (lf 106115557138605) (lf 1080992019110461608) (lf 3457381)) (node (lf 1324114368224616454) (lf 15503909063) (lf 1007699) (lf 1324114368224616454))) (node (node (lf 92919001325703) (lf 26941189333009) (lf 14698602707) (lf 3326217)) (node (lf 99516071190661) (lf 16577454265) (lf 53332555735073) (lf 3178821)) (node (lf 35736342700049) (lf 12953575599) (lf 139104396091565) (lf 3408241)) (node (lf 10920688686960707141640) (lf 745549) (lf 1126035161941164210) (lf 10920688686960707141640))) (node (node (lf 13758472325) (lf 106114751783081) (lf 188022327492630) (lf 3522841)) (node (lf 1237139) (lf 106115288703145) (lf 1603340847750594596) (lf 3342673)) (node (lf 15100813457) (lf 141300197728441) (lf 7449927727) (lf 3416479)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 68726792364093) (lf 8560118005452542083208))))) (node (node (node (node (lf 1106053) (lf 483375) (lf 7449747535) (lf 14020088513050138345532)) (node (lf 11745239183) (lf 132503030849681) (lf 1843415) (lf 3277089)) (node (lf 14429642887) (lf 4094124059) (lf 130307497435301) (lf 3490133)) (node (lf 29139809902597) (lf 7121298999747529801888) (lf 132507191861423) (lf 3359103))) (node (node (lf 13221798021) (lf 15906250925) (lf 62128917192721) (lf 25636487230)) (node (lf 7674638256168252833928) (lf 1378133375302656018) (lf 68725987057755) (lf 3309867)) (node (lf 1794203) (lf 68723839311917) (lf 9076870067985174806694) (lf 3375457)) (node (lf 125905692565637) (lf 15369543813) (lf 141303419363505) (lf 1835104))) (node (node (lf 7305658333200028598407) (lf 12819243183) (lf 15101206673) (lf 3293443)) (node (lf 29138736029701) (lf 103916265447589) (lf 139103053717709) (lf 3244351)) (node (lf 12819062927) (lf 16980123837) (lf 68727060930637) (lf 3424615)) (node (lf 11342766215) (lf 1630405) (lf 1666398938913718322) (lf 11342766215))) (node (node (lf 92919001325701) (lf 35737416605737) (lf 51132995510293) (lf 3277077)) (node (lf 117110136283269) (lf 1107989974287270054) (lf 17248821471) (lf 3293511)) (node (lf 1319065) (lf 1581121) (lf 1080994217999302828) (lf 3539313)) (node (lf 97318121824421) (lf 14631420108) (lf 1024123) (lf 97318121824421)))) (node (node (node (lf 1409359877) (lf 1532079) (lf 14966972615) (lf 139105067180253)) (node (lf 13892706439) (lf 106114751766673) (lf 1843353) (lf 3227943)) (node (lf 18143619768329) (lf 12819341499) (lf 1062975421309026468) (lf 3424599)) (node (lf 55528894341157) (lf 9445602264933327044768) (lf 1974385) (lf 3473791))) (node (node (lf 2617319431) (lf 15906349229) (lf 16174948559) (lf 141304224555201)) (node (lf 82814444134824463330082835) (lf 1532083) (lf 68725987057741) (lf 3211569)) (node (lf 12684845197) (lf 11658900734477227950124) (lf 16175145191) (lf 3490145)) (node (lf 1026919682362613892) (lf 56630687948871) (lf 9445818464107210014928) (lf 2064508))) (node (node (lf 13745036271621) (lf 16040452263) (lf 5839167571) (lf 3416479)) (node (lf 10182981059645083369476) (lf 846777897163571348) (lf 15101321435) (lf 3375425)) (node (lf 855771900466610318) (lf 16980091053) (lf 13429734148748914294828) (lf 3178861)) (node (lf 15503581351) (lf 1712325) (lf 2023603) (lf 15503581351))) (node (node (lf 10268844169) (lf 62126769446957) (lf 12544200348022960848916) (lf 3293463)) (node (lf 47830433718279) (lf 1107989973884518550) (lf 6913040483) (lf 3244363)) (node (lf 12953329817) (lf 1441187619047702576) (lf 7584211047) (lf 3506547)) (node (lf 101716705222821) (lf 6241755205) (lf 1007675) (lf 101716705222821)))) (node (node (node (lf 4630683653) (lf 4094042157) (lf 14966972559) (lf 1153060609606910172)) (node (lf 44533509398537) (lf 132504104607913) (lf 8255152219) (lf 3408169)) (node (lf 1261025489527685128) (lf 16845856923) (lf 1612349146651181126) (lf 3359067)) (node (lf 99517413531813) (lf 55531042021381) (lf 1657386792662171728) (lf 1179664))) (node (node (lf 4764917767) (lf 3288719399) (lf 132505178595473) (lf 141304157438144)) (node (lf 10403111059) (lf 33538661834789) (lf 12839492374438441861196) (lf 3424565)) (node (lf 846764701211852940) (lf 12685107381) (lf 132506789388457) (lf 3375461)) (node (lf 56628003282983) (lf 14430101703) (lf 9445818464106941382832) (lf 56628003282983))) (node (node (lf 9740061023700435124228) (lf 8781505959783715618958) (lf 5839151123) (lf 3383707)) (node (lf 117110136283283) (lf 12416606375) (lf 14967038159) (lf 3506497)) (node (lf 999903581619536014) (lf 1432179870104240174) (lf 132507057823949) (lf 3285391)) (node (lf 26940786663461) (lf 1908873) (lf 1859795) (lf 26940786663461))) (node (node (lf 9731940485) (lf 62126769446929) (lf 990909030104334484) (lf 3424537)) (node (lf 10268893319) (lf 12953526441) (lf 55531981545509) (lf 3178833)) (node (lf 15101075617) (lf 106115691389105) (lf 7584210991) (lf 3219847)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 138555311210682) (lf 6789194545579406164104)))) (node (node (node (lf 10000375941) (lf 4094009357) (lf 62128917192783) (lf 1153060608667254972)) (node (lf 7674566190327676371080) (lf 8855234388183685070992) (lf 14698569883) (lf 3522857)) (node (lf 155035032051730) (lf 68723839311931) (lf 9076870068535266394310) (lf 3277149)) (node (lf 125906229469349) (lf 15369609413) (lf 1657386792527724592) (lf 1474612))) (node (node (lf 11208351879) (lf 7449468967) (lf 132506252353741) (lf 3195139)) (node (lf 1220629) (lf 1387141674136125460) (lf 14832853205) (lf 3178813)) (node (lf 990895282853150860) (lf 12953559221) (lf 1941613) (lf 3506533)) (node (lf 1324114368627269638) (lf 14430036103) (lf 1007667) (lf 1324114368627269638))) (node (node (lf 10268778631) (lf 62125695688745) (lf 14430134419) (lf 3490065)) (node (lf 117110136316053) (lf 12416508055) (lf 193520556802128) (lf 3227973)) (node (lf 53328528744465) (lf 1581247) (lf 132507057627309) (lf 3441009)) (node (lf 1333091880732508196) (lf 745551) (lf 16577781975) (lf 1333091880732508196))) (node (node (lf 13758734477) (lf 97318524493969) (lf 1540278906820018198) (lf 3162395)) (node (lf 14429642899) (lf 106115288703129) (lf 1603336999258325028) (lf 3375445)) (node (lf 15101075617) (lf 141300197728433) (lf 7449731119) (lf 3441021)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 1711436586065690716) (lf 8560118009301034123400))))) (node (node (node (node (lf 1204359) (lf 163831125229612) (lf 7449731143) (lf 1711436585126035516)) (node (lf 13892722831) (lf 106114751766697) (lf 1761433) (lf 3227941)) (node (lf 1253401) (lf 8254890043) (lf 1062977070778040516) (lf 3539285)) (node (lf 55528894308389) (lf 9445602264933595545776) (lf 131407143362735) (lf 3383707))) (node (node (lf 7231862348606289805445) (lf 12684992677) (lf 12396644407632502292496) (lf 210014909087806)) (node (lf 1204243) (lf 1482931) (lf 68725718605909) (lf 3326251)) (node (lf 14698111123) (lf 68723570810925) (lf 132506789404901) (lf 3408225)) (node (lf 125906229436549) (lf 125908377182341) (lf 141303419347177) (lf 1867876))) (node (node (lf 1122313) (lf 16040468655) (lf 16174948497) (lf 3318163)) (node (lf 46730922074117) (lf 101716973625493) (lf 14832804045) (lf 3277119)) (node (lf 14966546575) (lf 12685058221) (lf 68727060930605) (lf 3457383)) (node (lf 15503532199) (lf 1712327) (lf 2056439) (lf 15503532199))) (node (node (lf 10268778629) (lf 26941055115281) (lf 1531274456545771588) (lf 3211543)) (node (lf 7822230218758660702340) (lf 1107989974287270038) (lf 17248821469) (lf 3342663)) (node (lf 1319057) (lf 35738356260913) (lf 1135039063399170220) (lf 3359091)) (node (lf 101716168335525) (lf 5436448837) (lf 8389615707) (lf 101716168335525)))) (node (node (node (lf 2483101701) (lf 12483674284) (lf 16040714439) (lf 141304224653533)) (node (lf 13892968591) (lf 132504104607917) (lf 123159665344664) (lf 3309863)) (node (lf 18143619751945) (lf 16845873339) (lf 1062977070777794724) (lf 3473751)) (node (lf 55528894275589) (lf 9445602263833815416992) (lf 62129856946257) (lf 3506559))) (node (node (lf 4764803079) (lf 15906218125) (lf 14027448465) (lf 141303419248833)) (node (lf 10134659219) (lf 1466515) (lf 68725718556749) (lf 3227955)) (node (lf 14832328845) (lf 106115557187765) (lf 132506789404841) (lf 3514795)) (node (lf 1026919682631049348) (lf 47834057990151) (lf 9445818464107210014896) (lf 1026919682631049348))) (node (node (lf 22541666164741) (lf 12819226767) (lf 6107603027) (lf 3449251)) (node (lf 10268876947) (lf 828761849185206420) (lf 15101321431) (lf 3408193)) (node (lf 999887088542466190) (lf 1564735) (lf 13429788193594314162220) (lf 3309933)) (node (lf 15503515783) (lf 1908933) (lf 2056419) (lf 15503515783))) (node (node (lf 11342585993) (lf 35737416572945) (lf 1531274456545656852) (lf 3326231)) (node (lf 1252013892092182534) (lf 12953526453) (lf 194620404039779) (lf 3260747)) (node (lf 15100813465) (lf 1441187619047702560) (lf 62129856897103) (lf 3252619)) (node (lf 101716168319113) (lf 7315497029) (lf 16980599003) (lf 101716168319113)))) (node (node (node (lf 4630814725) (lf 7315267629) (lf 16040714383) (lf 1153060609606910140)) (node (lf 82208726765350394861289480) (lf 132503030800529) (lf 6241869851) (lf 3424553)) (node (lf 1261025489527668744) (lf 9224227824150620029082) (lf 1612349146651181094) (lf 3391835)) (node (lf 95119098552453) (lf 1459212463857246212) (lf 1657386792662171696) (lf 116558433779736))) (node (node (lf 4765048839) (lf 4228259887) (lf 15101206733) (lf 141303352131776)) (node (lf 14161207443) (lf 29140480991253) (lf 12839492372788973043788) (lf 3473717)) (node (lf 990879889287708812) (lf 139100906021045) (lf 15638241449) (lf 3391845)) (node (lf 56627600613383) (lf 15503843527) (lf 9445818463007429755056) (lf 56627600613383))) (node (node (lf 92918464454791) (lf 1450033) (lf 14698586323) (lf 3178761)) (node (lf 10268876933) (lf 12819308711) (lf 1008928926708973774) (lf 3522881)) (node (lf 999903581216882830) (lf 12953575611) (lf 132507057823917) (lf 3342703)) (node (lf 26940786663433) (lf 1044949476048404616) (lf 1859763) (lf 26940786663433))) (node (node (lf 11611021453) (lf 91882494582086001678942224) (lf 1761367) (lf 3473689)) (node (lf 1253527) (lf 12953526425) (lf 59930162274341) (lf 3211601)) (node (lf 12953329817) (lf 141300197744825) (lf 62129856700463) (lf 3375485)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 2072701) (lf 8560118009301034123428)))) (node (node (node (lf 11074117765) (lf 7315365933) (lf 53331750412305) (lf 25636585582)) (node (lf 7674638247921714299016) (lf 1466419) (lf 9224371956933029675162) (lf 3162411)) (node (lf 155037179789339) (lf 68723570860085) (lf 9076870068535266394278) (lf 3293533)) (node (lf 125905424130181) (lf 13758931077) (lf 141303419363565) (lf 1572928))) (node (node (lf 11208417415) (lf 7449600047) (lf 123709085556881) (lf 3227907)) (node (lf 29138736029715) (lf 1387137825643986964) (lf 16980353243) (lf 3244349)) (node (lf 14966595727) (lf 139101174472885) (lf 68727060930661) (lf 3539301)) (node (lf 11745435815) (lf 15503777927) (lf 811091) (lf 11745435815))) (node (node (lf 11342520455) (lf 35737416622097) (lf 14698569875) (lf 3522833)) (node (lf 12147925125) (lf 16577405079) (lf 193520556802080) (lf 3293509)) (node (lf 53330676293657) (lf 12953575599) (lf 139104127590605) (lf 3457393)) (node (lf 1333088032240467976) (lf 181425459019852) (lf 2023655) (lf 1333088032240467976))) (node (node (lf 918828891648401540) (lf 132503030849705) (lf 188022327394326) (lf 3195163)) (node (lf 1237127) (lf 106115288604825) (lf 13134568224772871192612) (lf 3391829)) (node (lf 1351717) (lf 106115288670369) (lf 13503521126143398363182) (lf 3473789)) (node (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 1711436586065690684) (lf 8560118009301034107016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186a3d7c3ad08f1 0x1ece18c87b18992 0xb8e17185cd05d5 0xbae33a87710e51) (w 0x37c0d0834705a5 0x1ed615382e68e53 0x1ede06f819b05a5 0x11ea3dcc5e50c45)) (q (w 0x8a409a47bb889a 0x16ec31147bd844e 0x1f0629883d68f7f 0x1d6c39bc77b0e6d) (w 0x1954384847e8f87 0x1f1e08a87c58ce2 0xaf23e4c3f900fd 0x1e1c38447cb8192))) (q (q (w 0x1f3e3bd87788f9b 0x1f4e2fe87d18e4e 0x152425687d589be 0x17342eb851e8faf) (w 0x1f6e2b686208fb3 0x11ec3eec7cd0ce1 0x1f862e1847a8fbf 0x1e123f1c44d08d1)) (q (w 0x1f9e3bb87e58f0e 0x7be16881ef0599 0x83a313c5b90c4d 0x1e821afc35906be) (w 0x1fae3cc87e98916 0x1e643f6c48d0f49 0x1fc63c386fc8fdf 0x5d43cf47f38e12)))) (q (q (q (w 0x189c28a47f58f4a 0x1fde3f984788c4f 0x1baa3fcc77b0d9d 0xbfc3cd47fb8eea) (w 0x1e1c39247fd8f3e 0x1384400c7850fff 0x19543b385c49007 0x19543c286228ecf)) (q (w 0x1dc435a48058d9a 0x20263ba86a0900f 0x202e3a387610e1d 0x203632a87850c3d) (w 0x1c9c407c77b0dfd 0x204e29b85069023 0x11e43ffc7ff0e11 0x205e397872c902b))) (q (q (w 0xb9a40cc7f90d65 0x1ff43cc481b8bc2 0x20762f2861e8ffb 0xafa40fc7710e01) (w 0x208638286510d72 0x1882411c5bb0c3d 0x1e1c36648258bca 0x19fe3ba867e904f)) (q (w 0x1e1432a86cd06e1 0x199e33380ee9053 0xb02415c1650299 0xb32416c6d1100e) (w 0xa1c107482f8b9a 0x20ce0b2814e9063 0x1d6241ac5bd0c3d 0x3743d048378f0e))))) (q (q (q (q (w 0x154c30e48398f3a 0x191e323866c9077 0x1bc2336c77b0eb5 0x81c1ef86a50e46) (w 0x20fe15582cc907b 0x1a9a1dec3bd0011 0xb8a353c2070c96 0x210e1ae8841838a)) (q (w 0x1862422c5c109f9 0xeac23c48478696 0x212e2f8820e9093 0x2136328872d09c1) (w 0x1892334c76f0cd1 0x192c337484f8ada 0x2146110820e8cdf 0x1872429c77b0d65))) (q (q (w 0x1ae242ac4cb0ab2 0x11aa42bc7050e5e 0x121c3d148599042 0x1cec3b0870290b7) (w 0x148a42ec4fd08d6 0xd2c166485f8bbe 0x218e0df82e290c3 0x38c430c2a710c1)) (q (w 0x209e413878490cb 0xdca433c8290c49 0x1cbc38248699032 0x21b629e861c90d7) (w 0x188a437c7870e81 0x176417448718bd6 0x16f431148738b96 0x21de2e1846a90eb)))) (q (q (q (w 0x1e12352c6a5040d 0x21e62cd8837906e 0x7240fe487b8c4a 0x130c423487d8a62) (w 0x2206207858a90ff 0x49e22f8127093d 0x1acc31185bd057d 0x1b3c32a864d0f0a)) (q (w 0xa2c0ff48838d9a 0x20a641487da910b 0x1df2443c5e105d1 0x1dc43be4807900e) (w 0x9c443482c09113 0x1794300488b830e 0x223e3f385fe911b 0x224612482430709))) (q (q (w 0x1a52449c7f90ef1 0x1dc436848958ef6 0x126c26b48978d2e 0x126e0aa814d081a) (w 0xaf244cc3a10a15 0x1fec3a9489b8b86 0xd4c3a9c57f07be 0x22763b8870c8ff7)) (q (w 0x18fa44fc4790f16 0xc35188a18ede 0x142c11585669147 0x8ac0ff48a58a0e) (w 0x1a5a453c567044a 0x22a63ae86978ee2 0xf7c00188a10dd9 0x1f4e3e984dc9143)))))) (q (q (q (q (q (w 0x1bb2455c7d10c01 0xa9c16748ad8ede 0x22c625f849e915f 0x22c2459c125093d) (w 0x157c28348b1824a 0xce41a6820e916b 0x22de0c384fc8673 0x192245cc8010c45)) (q (w 0xaac05d46498c96 0xd84113820e8c97 0xa9c3da82cf059a 0x22f615685da9177) (w 0x1dda45fc81709b9 0x1cbc38848c18f9a 0x20fe068883e9187 0x772462c5e30c45))) (q (q (w 0xab410748c7830e 0x18041b487b89193 0x1c943bb878b09be 0x1c2438686550c9e) (w 0x12ac2f2844d08f2 0x1c362f285fc8cab 0x1402465c17f057d 0x1f4427148cd830e)) (q (w 0x233e1ab83888fa3 0xdba40ac81509bd 0x137a468c2bd1032 0x224c2ff48ab9156) (w 0x2356191837311a7 0x19ea46bc5470bfd 0xd041af467b8ca6 0x5a446cc38f071a)))) (q (q (q (w 0x237621284e091b7 0x11a246fc81f0ef9 0x1df438286010b76 0x1ad435c864f0ca2) (w 0x190431f80028d6b 0x193c38084688c7f 0xaf43be85c30c83 0x11a2327c6b50c02)) (q (w 0x1bfa380c44d0fee 0x170c2344705912a 0x924121838a912b 0x16d41f9856891c3) (w 0x48c0a848e38b5e 0x239e028811491cb 0x23a606483230c9d 0x16c2475c6a70ead))) (q (q (w 0x232417348ed8a7a 0xb2a477c1cd1193 0x194c34e48f1854e 0x4ea479c1e10d3b) (w 0x48c10748f58246 0x194e32986ba91ef 0x23c2451c8a3040d 0x1ad415e48f98346)) (q (w 0xc8c06486b58b7a 0x1a8c10348e991d2 0x17f446f84688d47 0x11a42dd85fc91f7) (w 0x23ea47ec6fd0eee 0xf7a47fc5bd0b86 0xcbc10746ed8dda 0xd1c19a820e865f))))) (q (q (q (q (w 0x240e44986069203 0x1cac3afc7610ebd 0x241e271859d120b 0x242642385d305a1) (w 0x19ca485c047022d 0x231a486c6b30ef6 0x1cdc34a490f84e2 0x244e11382cc9223)) (q (w 0x142248ac0c9057d 0x203c33949178ac2 0xa48dc46b1233 0x54231cc63b0c72) (w 0x1bfc234463b8242 0x247e339891d8c9a 0x19dc34cc7610d31 0x248e3ee847c9243))) (q (q (w 0x11fa492c44d08f1 0x194c48a492781d2 0x11a448c81109253 0x24ae36183549233) (w 0x19d2496c72709bd 0x24be36886758ee2 0x5fc0ed49318222 0x1fe63fc86fe9267)) (q (w 0x8fc2bf835111d5 0x141a475c61f0c46 0x1f7408a4935873a 0x24e61d3850a926f) (w 0x1946328872d09bd 0x45a396c3730daa 0x48409c493b818a 0x24fe03b80a0927b)))) (q (q (q (w 0x1de415e85bd0c01 0xdba326c64d0d66 0x1dcc33e46b38d9e 0x11fc3ff84e08cfb) (w 0x250e14880a09283 0x34c4a2c1210175 0x180e2f28602928f 0x4e24a4c7870d25)) (q (w 0x14fc2fe494b824a 0xc5418985da929b 0x151c19385fe8627 0x253e1258090862b) (w 0xcba4a8c26f06e5 0xd04107432f8676 0x20dc2cb49538662 0x15d412e89558c3e))) (q (q (w 0x256634e81dc92af 0x13ea4adc93106e5 0x257e15f895d8b82 0x1b643b886bb0e72) (w 0xafa35dc7830efa 0x13ec28085c108ca 0x1ddc35887350bfa 0x1452280c53f030e)) (q (w 0x258e23e89618b7e 0x185c2e982210595 0x2140514965844a 0x25a62b6861e92cf) (w 0x1e2a43cc8790c3d 0x2024345496b8ee2 0x1ce2404c1bd040e 0x17f2444c5ff1112))))))) (q (q (q (q (q (q (w 0x2524384496d8b72 0x1eec3f984688e13 0x146c397874892df 0x6ac165451b8e22) (w 0x1622388c20b0552 0x15ec41e4971881e 0x13c428f49738af2 0x165c3b8875c92eb)) (q (w 0x165a3aec5170e8a 0x15b428a49778f86 0x83c4a988ce92f3 0x2364467c28f0506) (w 0x25f62b6859692f7 0x146e2b6851b08f1 0x18124bfc5b90a29 0xe4c2a4846d11be))) (q (q (w 0x18163b8873888db 0x1e1239cc96b0e89 0x179443c47858fe2 0x1d1e3b087468fe3) (w 0x17fa3a0c9490e81 0xeac29248798a7e 0x1cea4b5c56b1293 0x3a4173473b8ec2)) (q (w 0x26060e682e48ec3 0xc5a4c1c357041d 0x6c16949858246 0x15ac28e49878032) (w 0x262e09181389313 0x21424c6c5530c2d 0xb4c1548851848a 0xb2a4c7c38f059a)))) (q (q (q (w 0x175c16749918bae 0x192632480029327 0x28a4cac08502a9 0x69c16749978102) (w 0x266e12682e49333 0xa9c3da824905d1 0x267627685168493 0x1ed24cfc5df1301)) (q (w 0x19b437f49a18bbe 0x244c16746ff8b2e 0x6c41a782e29227 0x1de433685969347) (w 0x1b5e36c86d68cdb 0xd8c171824b02a9 0x269612182e28ef3 0x4f24d3c4490149))) (q (q (w 0x92445d49a9803e 0x26ae13787949177 0x1d124d6c7390c49 0x155449a47458ee2) (w 0xd0c199820e926b 0x187c1d58988935f 0x26c6278851c9313 0x26961ad89a50719)) (q (w 0x1ee24b7c44d12dd 0x22b436e488f911e 0x1432456c39907be 0x26d630a89b38b9e) (w 0x263e19f898f0711 0x6aa4dbc84b0c31 0x1f224dcc01f0452 0xf44a747c98042))))) (q (q (q (q (w 0x210e07f8842929f 0x259243ec05f10f9 0x177c47743498692 0x11b6257846c91df) (w 0xa322c6450005 0x190c001463d8c7a 0x190e33080ac8007 0x81a056c6630159)) (q (w 0x1a8410346618d3e 0x9063548240840f 0xf7a152c6af0549 0x1bac1ef46638dd2) (w 0x1a8637783de8d3f 0xf7a354c6f107bd 0x1c5424c43df8de6 0x126638b84988d5f))) (q (q (w 0x1712277c73309dd 0x1dac2e246e98ed2 0x17163b685c48dd7 0x190a357c7870d5d) (w 0x1dec24c46438ef6 0x1ba63bd86e88933 0x1972375c7710dd5 0x1cbc33c465d8e5e)) (q (w 0x197e36c865e8cf3 0x902056c6d90159 0x1dcc33042418db2 0x198e3b986628cc3) (w 0x18f236cc7750e35 0x1dd4103463d8eea 0x1a7e3ba869e840f 0x1a32343c76f0d0d)))) (q (q (q (w 0x1dbc36e468d8ede 0x1b8e3b786e28dbb 0x13ba152c76f0549 0x1d5400144ef8ede) (w 0x1a863aa86a08007 0x1a0a32cc7230cb1 0x1c8c36f46838e46 0x1b9639186e48dbf)) (q (w 0x1c7a377c7230df1 0x1c8c32246f18e46 0x1aa639186a88c8b 0x1a42364c6cb0d91) (w 0x1b2c32d46918d96 0x1b2e17a88428cb7 0x257a379c8ef05c5 0x211415d46f9830e))) (q (q (w 0xa844514715830e 0xaf40c287178546 0x6c0d5471b8582 0x1c5238fc2cf1226) (w 0x2238ac8530e6e 0x1c8e07c80f381e6 0x194c302895d0575 0x14fc2ff87830efa)) (q (w 0x177c290472f830e 0x18623aac1c70e67 0x6ba3b4c565045a 0x14c443e81fb0442) (w 0x66c16741c98392 0x1da63b486148ed7 0x10940f188a90b39 0x13ea3b6c27300a2)))))) (q (q (q (q (q (w 0x16e43b7c6b70e76 0x14fc0c3872f0576 0xa0414689828ee3 0xe323b9c38f0712) (w 0x128426f477586b6 0x1cbc2de87708ef7 0x1dc601182ca8e5f 0x83c388c7110552)) (q (w 0xe3c1c48349048a 0x1b6c1cb4245931e 0x13ec27c86630312 0x179c25584ad083a) (w 0x21e4303859d0b72 0x1b4c39b87cf0ebe 0x9c429f83730d9e 0xb427688088f0f))) (q (q (w 0x7740f184fb06a6 0x1b5c34e860506e2 0x4f2404c7830efa 0x20242fe48439372) (w 0x25b427d48098bca 0x2022422c7370f9e 0xc7419282710a7e 0x22823c3c15f0f0e)) (q (w 0x1a9a404c451089e 0xf7c1b88597047e 0x1c0c2f386d70ebe 0x1084483487d8e0e) (w 0xc0c41e48a98a82 0xdc422781830476 0x11a40f181e106e6 0x19d440786990da2)))) (q (q (q (w 0x113e08b86730cee 0x2024234887d0ecd 0x23fc227804f0096 0x113e29f827111fa) (w 0x214c40788770579 0x1864112884a90ef 0x1ad4327487d8c3a 0x6d40db88a28c9f)) (q (w 0x91619f82448d6b 0xb34011822b0355 0x187430c85d30596 0xaa438882cc91df) (w 0xa34140820e8e23 0x23fe1a7838491fb 0x257620e842107bd 0x15944afc5d30c35))) (q (q (w 0x26e403b807905a2 0x15042ca4965827a 0x260e154898492db 0xcb633086bd0659) (w 0xdca4ddc1dd0306 0x17bc18b49bd84e2 0xf9410781210556 0x20404380850012)) (q (w 0x28c03a807900ee 0x116c45849bf814a 0xf9222dc5ef09a6 0x26fc458c42f0876) (w 0x3f405d49bf808e 0x34409082ab08ba 0x270602c80088177 0x165a4e1c8fd0f29))))) (q (q (q (q (w 0xc33549c58eca 0x304019866b81e2 0x45c08a81e1018e 0xe124e3c69d0cf6) (w 0x1d3c2a849c985de 0x257427049cb8d52 0x273e40084de939b 0xbbc081835d05cd)) (q (w 0x137a4e8c5e1054e 0x6f40ee49d38946 0x275e250886c93ab 0x15924ecc2ef11e1) (w 0x11a24edc61707f6 0x1c9440787e50f7e 0x1e8a4eec4df0e4e 0x150c2cb49df93a2))) (q (q (w 0x73425089b693c3 0x27142b687a909be 0x273435382110a86 0xdca4dbc73113a6) (w 0x26dc36b869d1376 0xd4c08182ed0362 0x17dc159834f06a2 0xa9c3d185e102be)) (q (w 0x1dec4628618936f 0x1b543f2881702be 0x18dc4db83710d9a 0x1e7c0af858d09b2) (w 0x22a625488a88ef7 0x1e844ef877b0f4d 0xe00186648ef7 0x12da332c2210355)))) (q (q (q (w 0x1e4a462c6630e32 0x134c1f2479382ce 0x120c3d144d389aa 0x25e23bdc77b136f) (w 0x13dc2ce497989da 0x1dee1a5877a9377 0x271603a80630149 0x2924cbc059132d)) (q (w 0x1d403183e5085e 0x278c265896493c7 0x1dc04d496581be 0xb9a4f3c08113cb) (w 0xd744e449e985de 0x27ae21084e29393 0x28a0ecc1d9022d 0x2402c80811162))) (q (q (w 0x5c422d80bb12ca 0x1e5412b858d03a6 0x9c43cf833f04e6 0x21e23bdc77b0f46) (w 0x1af419448b18bca 0xc1c353895c8653 0x181c2fe84e30bce 0x14fc255884492cb)) (q (w 0xc1c3318328908b 0x17f420e84210bce 0x14fc0c1859d0c0e 0xca625587cf108a) (w 0x165c1b8823f12c9 0x211429f83290306 0x1802194c4ab0f9e 0x277c3cf48458bd2)))))))) (q (q (q (q (q (q (q (w 0x265c004496584e2 0x14fc38649ed938a 0x57c4e8879e8e1b 0x1d94369832893a3) (w 0x271c34a86990e62 0x192402581b303c2 0x113c0c486a70182 0x277c3cf8787064a)) (q (w 0x16e42f3830712ba 0x22a415986070bfa 0x1e8c4e88907083a 0x1e020d9c7ad0a7e) (w 0x27440d983078ca2 0x40400441b38f46 0x120c3d0410181fa 0x1e9c3d181b30653))) (q (q (w 0xca20d9c9650ef6 0x1eb40d9844f8956 0x18820d9c77b0f46 0x18923bdc2370472) (w 0x21823c3c2370472 0xb42454c0bd05de 0x1d342a74965854e 0x274610b89c78cc6)) (q (w 0x9e613c86610d55 0x1aae21486630de9 0x1b824f7c2170a9d 0x544f8c3970c92) (w 0xa9c17782cc93e7 0xc2415286a293eb 0xc2618e8844854b 0x1462001c0030199)))) (q (q (q (w 0x8d44ce40cd806a 0x31c08b42398472 0xcc06649f7809e 0x27e61f38396819b) (w 0x23c24fdc3eb13dd 0x10a24fec2ef067e 0x12da4ffc3dd07b6 0x1a8431f871d0182)) (q (w 0x156c1af4a018dda 0x28162e986189407 0x188a4e8c3f113a1 0x13e2503c3510bda) (w 0xeec28e4a0987e2 0x1384202861e9417 0x27a615389e8941b 0xbb2507c0a90005))) (q (q (w 0x2ac2344a11839a 0x13c0f140ab8182 0x19e408841898312 0x19dc34c81e09427) (w 0x45c49081e2942b 0x28662dc8a0c942f 0x259250dc0e308e9 0xd3c31148439086)) (q (w 0x287e08182ec943b 0x8ec351866901e1 0xcc36b83710612 0x45c054869d03c2) (w 0x1882184c67b022a 0x10d405046698bda 0xf0420c4a21810e 0x135404384350b02))))) (q (q (q (q (w 0x1aa43a7854c8783 0x15fe3ab857e9447 0x26123abc3251145 0x280c2db4a258be2) (w 0x9943524a038716 0x73428f4a2784b2 0x38c4fa4a298b06 0xd741c349f5867a)) (q (w 0x113c3d1438785de 0x28b60b389ec9457 0xa1447b4a2f8176 0x59c4f681510522) (w 0x40c0288795088e 0x1f3c3d183090176 0xdc41a783250e4e 0x28c639886d706e6))) (q (q (w 0x27b40a8829111ed 0xc644464a3382ce 0x28de1b387b8946b 0x51c00480df0269) (w 0x134c03c809d0102 0x1e54518844702ce 0xc2405d804700a2 0xc943e787e5146e)) (q (w 0x1cc439387250632 0x28ac2f284df1156 0x1e7c0d987ab0f46 0x2016402836e8613) (w 0x83a503ca071079 0xa145198a2b86c2 0x111c0b389ed0522 0xb4401989329463)))) (q (q (q (w 0x45c4fb80bd1402 0x24ce33a8697022a 0x28c608180bb1461 0x28ba519c92f022d) (w 0x212c30d4a3784ae 0x156451cc2851097 0x59c10884d3137e 0xd4c1968a3108b6)) (q (w 0xdc41b9834f06a2 0xacc39886d7146e 0xd2c0288795088e 0x28dc3ca4a3b8f5a) (w 0xa4451c4a3780a2 0x59c26989bf0ab2 0x1e541a78a3108b6 0x219a4dfc34b00a2))) (q (q (w 0x28ec2708405146e 0x26fc0288795088e 0x281a51bc7ad0942 0x1f941b8825904ca) (w 0x138439887250dae 0x12a44df8a370d56 0x1eb43d584a10946 0x28de02884830f42)) (q (w 0x11a408884510cd5 0x1c9c40787310cf6 0x12fc1f24a3989be 0x29251ec4cb1477) (w 0x28fe3ca825702ce 0x26fc26584d31461 0xb444dc8a3f06e2 0x1b5c51c80bd0696)))))) (q (q (q (q (q (w 0x111c51b84df0e62 0x13c02580510f2a 0x1eac15387ad008e 0x6cc3cf830903a6) (w 0x26fe3d184830f42 0x9bc3ca8447145d 0x60c0ed4a3184ae 0x3a4176832d0362)) (q (w 0x4541a7835106a6 0x19ec34e837106e6 0x17c430d4a378dae 0x21f42d4884a9473) (w 0x1e545178291050a 0x1cc4270841b083e 0x12841a58a31146e 0xa9c2f087ad0566))) (q (q (w 0x1cc45188a369097 0xacc4258a2f89be 0x281a425c2a70bc2 0x96413286ab1006) (w 0xc404b4a0784de 0x27dc1b98a01043a 0x19e43698115022e 0x76c34d86990cba)) (q (w 0xbb435381b10306 0xf7c1a7835106a6 0x24cc36883710206 0x28dc39884e10d56) (w 0x128c254834b140e 0xa9c2f087ad0566 0x1e844df884b145e 0xacc2f082a70906)))) (q (q (q (w 0x6cc3d583090f4e 0x77a018c79f0f46 0x280a04bc4fd1222 0x18ac14c844702e2) (w 0xc64ef8030843b 0x83a184c56b0c3d 0x17c4290851d049a 0x187430c855b0b9e)) (q (w 0x10b421c83e48cbb 0x212e03a80a08da7 0x27b2488c85507c9 0x1e5405d8299088e) (w 0x5640af815d0f3e 0x6cc3d187ab0062 0x6ce18787108063 0x1ee2388c5f10c2d))) (q (q (w 0x160c2914933939e 0x26fe51983708a47 0xdba4e7c5e51155 0x248408a49df91a6) (w 0x27b625584de9243 0x280e1478283041d 0x281e08b82eb09c1 0x2821dac3b507c9)) (q (w 0x240c1b94a2f850a 0x224e44983729207 0x204626f881108d1 0x20a23b8c7710599) (w 0x200430f48298bca 0x17942b6880189be 0xa1404280a09463 0x26061b189809467))))) (q (q (q (q (w 0x28de07189010599 0x1d3a11cc23906e1 0x1d3e2a683990dbe 0x28fe20284030a29) (w 0x9ac1b94a4189c2 0x291619185fe9487 0x5440a7824f0121 0x15b42f289548123)) (q (w 0x291e2a9861492ab 0x166a524c78f0c49 0x15542db4a4b8ebe 0x1c943e6847a949b) (w 0x106c1eb4a4f89be 0x18e436d839894a3 0x181e3e8860694a7 0x20f23e8c5610c35))) (q (q (w 0x188c20385750bda 0x1f343f284790c4a 0x295e22b847494ab 0x29662ab81a30a11) (w 0x292252dc7cd0f75 0x9444cd4a499186 0x297639c85169337 0x16ce29e841b0b65)) (q (w 0xb8a01fc03f03a1 0x22e426f4a5f8362 0x29862b9861e9173 0x11fc28ac80b0a29) (w 0x20de41b85949017 0x258a531c56d12d2 0x7424b1c7cd10de 0x110c2db4a658486)))) (q (q (q (w 0x23e61a388f894cf 0x13ea534c0df1331 0x284c35c4a6b89da 0x29b6191872e9427) (w 0xb42537c8570579 0xedc28e4a71834e 0x29d6047815494e7 0x11d253bc3450c39)) (q (w 0x134453a45058a0a 0x29e61a1861694eb 0xdca4acc9590e7d 0x1ac415e4a7b8dae) (w 0x37c5384a7d8ece 0x29fe137837094e3 0x13e627c87c30b29 0x1f0e3a488c308f1))) (q (q (w 0xe12540c15d11b9 0x110c2744a8386be 0x1c462a98710950b 0x11aa543c22f0acd) (w 0xc9446b4a6f94de 0x2a26116856691af 0x166224fc4bb093d 0x200c31245998ebe)) (q (w 0x2a3603c80a49517 0x102c2d74a8f8882 0xd3c176440b8b6e 0x2a4e2f082ec9523) (w 0xb3a54ac1c705d1 0x175c1744a9781ba 0x2a6e1e8811a9533 0xc5a54ec2290351))))))) (q (q (q (q (q (q (w 0xbc416641298252 0xbc40ce88ae953f 0x2a8e191836e9543 0x2a960ce82a90595) (w 0x20c2553c3ad1249 0x177c172483184f6 0x22f62ef88bc9553 0x12ac555c5e50fa9)) (q (w 0x2abe01281a8955b 0x2002558c4f10ea9 0x28e2559c4ab0bca 0x192251cc20f0672) (w 0x192a55ac0c30196 0x7d255bc45901aa 0xaf200cc0230032 0x14ac55847178e2e))) (q (q (w 0x2ae620183b29563 0x1bae375878b0c45 0x26fe028826f137d 0x11ea4bac1cd12e9) (w 0x5e41c248239046 0x2af602881169577 0x245a55fc5d9059d 0x5b41c44ac18346)) (q (w 0x282e2788a0a9587 0x25a24d6c9ad0a2d 0x12ac3f14ac58bca 0x70e0e185228fc7) (w 0x11d2291c16d1505 0xc644364a838742 0xff41178564958f 0x2b2e038811a9593)))) (q (q (q (w 0xfe41d485530c35 0x119c250813d0042 0x27aa010c4630722 0x174423a43a98952) (w 0x2b0a4f5c7b107f3 0x9f44b34ac385fe 0x12de1f484b684fb 0x283420185bb08f1)) (q (w 0x25d62ef8974959b 0x1382567c2ad1309 0x25ac4114ad18836 0x12ac327496b88fe) (w 0x156421e85b68c9f 0x2b4e1a28854887b 0x25a256ac2f50709 0xff454347398e72))) (q (q (w 0x27ee2c989fa950f 0x2602569c62b15a5 0x14bc0e149818bbe 0x72600281c88387) (w 0x7224dfc15b137d 0x1bc3ca41c980be 0x17c0044ad78f36 0x6544fe4ad98f36)) (q (w 0x128c25483de95b7 0x22de27688b695bb 0x187448485d10a09 0x38c1a584c90c32) (w 0x16d42c283e48a0b 0x15940f881ed079a 0x83c01283f70356 0x17bc1158475059a))))) (q (q (q (q (w 0x18742e885d30be2 0x38c1a588471212 0x2b2409e41f18992 0xafa56fc61d079b) (w 0x12c0ef4ae1831e 0x215c1604ae3836e 0x17bc25f884690af 0x2b961fb861c908f)) (q (w 0x444573c7dd0f75 0x19142ba86a495d3 0x16f415182a10c3e 0x2bae2a184f7057e) (w 0x45c08a80a913e5 0x2bbe075847a95db 0x2bc602d81c503f5 0x3ac579c3ad1141))) (q (q (w 0x11d257ac7bb08f2 0x543ab4af7878a 0x203c23484670c02 0x1ffc3dd40158f9e) (w 0x186a3abc4ab09ba 0xbd417147ff8986 0x8f42cd4af986ba 0x16ec5304afb846a)) (q (w 0x2bf639b86f894c3 0x16542cd82171395 0x200e4018968842f 0x18024e5c2a7153d) (w 0x56c5214a9f864a 0xfbc2a1883c9487 0x187a57fc4fd09f6 0x5cc0a74b018bd6)))) (q (q (q (w 0x2c1637383b29607 0x2c1e3c186d706d9 0xf92584c2a10f95 0x11d2585c43f0866) (w 0xfa426f4b0d8baa 0x7140fe4b0f89c2 0x22589c05b1623 0xf7a58ac0cf01ae)) (q (w 0x1a8438e4b17961e 0x14a45054b19896e 0x1aac135883c9417 0x71c295851e9637) (w 0x105c04f4b1d89e2 0x2c7e2ad82290b62 0x22dc27d83ef0a9d 0x18da590c18709da))) (q (q (w 0x8842d84b238aa6 0x15b44d64b258456 0x18e432b49ad89da 0x64432286888caf) (w 0x1a8c34681b88323 0x2c9e25188108d13 0x2ca62ac84390b59 0x2b92595c5c10a2d)) (q (w 0x61c15f43f587ea 0x7f400d81f695cb 0x2cb62e9861483ef 0x2cbe117822d0279) (w 0x12c2598c2f30491 0xe2a258c6630e32 0x199a599c22d044a 0xbc447846678c7a)))))) (q (q (q (q (q (w 0x36c179899891e3 0x2a562ef8a94966b 0xc5a59bc0e508e9 0x2c7259cc5cf0bae) (w 0x14b43ec4b3b8bbe 0x1bb437183b2967b 0x1f6e2f287da8dc7 0x14cc2834b3f8fca)) (q (w 0x2d0e33d81129683 0x1d8a5a2c5471079 0xeac5284763917e 0xfc17348bf8b36) (w 0x256427d4a5185ca 0x27a401f82e492b3 0x20d415e403f854e 0x22b400b82c0968f))) (q (q (w 0x2c163248b049693 0x249e17683ab124d 0x165a5a5c5df0a4a 0x2abc2834b4d8a7e) (w 0x11543744b4f8a12 0x2d4e06b811a96a3 0x4e25aac0e91521 0xc8435341498292)) (q (w 0x7409c4b578636 0x20641b64b598276 0xa8415186b49033 0x2d7625588e896b7) (w 0x1125afc3251079 0x2d8602c808101fe 0x14a5b1c18503c5 0x57c1b846578cae)))) (q (q (q (w 0x2d9e2e682ca96cb 0x7425b4c0c30ccd 0x20f20f4c03b03d2 0x57c4084b6b8ae2) (w 0x231c3a0899c96db 0x2dbe1ca8af48e83 0x200439885bd1251 0x12944b94b7189be)) (q (w 0x29ac0ea851696e7 0x25a20eac7370e8a 0x61c15d489f913e 0x1f6c413836c96eb) (w 0xfe177803e96ef 0xe5a5bcc2a10575 0x19843a64b7b818a 0x60c13281e296fb))) (q (q (w 0xabc07d89468307 0xd44334494788b2 0x100c530847896ff 0x2e06055866a94c3) (w 0x24aa505c5dd1415 0x12944ae492b840e 0x19225c1c4df09c2 0x17fa5c2c0eb01da)) (q (w 0x20f45c3c5e9063e 0x2a8e0af8aa29713 0x12d25c5c2f50719 0xfb438ec6a10e3a) (w 0x2e3e22284e8971b 0x2e461a983510d49 0x29da5c5c35d1715 0x145a5c9c62d0986))))) (q (q (q (q (w 0x2e562b689690b72 0x2e5e33086bd0655 0x145a5ccc06516a5 0x20f25cdc23b047e) (w 0xabc4a24b9d883e 0x29fe0b08a7e973f 0x2e8602580ed0225 0x11f25d1c6451721)) (q (w 0x2e965c286490762 0x21fa5d3cb910c49 0x2824233487f8c52 0x12543b34a098726) (w 0x11e4203881c9753 0x2eb622283d69757 0x123a5d7c7210969 0x12d25d8c3d70886))) (q (q (w 0xf741d94bb387ba 0x2e143738721096a 0x2ec4023811301da 0x2ed608384770756) (w 0x210a5dbc25312e1 0x17fa421c34b0986 0x160c42f4bb98a96 0x8d40de4bbb839a)) (q (w 0x78a5dec1df03c6 0x2e1456e4bbf80a2 0x2f0e01b81de9783 0x2f1607680eb14a5) (w 0x2f1e30d85e30c3d 0x78a2f4c5e90bfd 0xfb45294bc98432 0x2f360088a529797)))) (q (q (q (w 0xe2a5e7c1230299 0x6341604bd1868a 0xda443a4bd38642 0x2ec62968bb097ab) (w 0x171c43e88e105d9 0x238631686190716 0xd525ebc2010655 0xc945dc46c98d92)) (q (w 0x2f6617989a09773 0x2c041d985130ecd 0xece3f283dd092a 0x125606c82f310c1) (w 0x20f25edc31d0bd1 0x3ba5eec3ad036a 0x2b74456866f0002 0x213a077c4a307da))) (q (q (w 0x14824d1cb951346 0x28741734bdf839e 0xb9a5f0c5c70bc6 0x4c0f14be386be) (w 0x96c3514013801a 0x60419082c084b7 0x2da60658b6897cb 0x188c20385eb07bd)) (q (w 0x27ec0f14be78c4a 0xb0410f854e93f7 0x23825f4c1870df2 0xd741c448e1940a) (w 0x2fae0408044940b 0x2fb62f683030c45 0x1a8a5f7c40309c1 0x15425f8c26904ba))))))))) (q (q (q (q (q (q (q (q (w 0x129c376455187e2 0x99c12d4bf3895e 0x154c299850e84b7 0x8d432b81de84cf) (w 0x8d631f86a304b6 0x2eca12dc31f16f1 0x8d40ee4b7987b2 0x2f2c23542358d6a)) (q (w 0xbf41694bb388d2 0x2f0e0178bc29797 0x11f4019802b03bd 0x7c54e40339786) (w 0x2a7615a876688fb 0x141a5e1c2a10469 0x149c2834bf58b9e 0x2fe62b081a897ef))) (q (q (w 0x27525fbc4f117ed 0x2a433349d58432 0x2ff607f82e297f7 0x18da5ffc16b1085) (w 0x5a43c94c018ab6 0x2e2e14a8b8a8f27 0x143a601c56b0b69 0x301629a81990aae)) (q (w 0xd7c603c8310709 0xd5e1ab88309813 0x1dd2605c38f0712 0x302c19989af1062) (w 0x303603a80268eeb 0x1a92607c5bd0575 0x1802608c31b0642 0xa7c3744c0f981e)))) (q (q (q (w 0x305627684fc9827 0x186c03b80790ac9 0x21404d4c17827a 0x306602481148137) (w 0x83a07cc0f91081 0x23da420c27f0516 0xce409e813900ee 0x306e0ce88f091ef)) (q (w 0xb4c417819517c5 0x28ae1b18a2a97c7 0x1eba603c123180d 0x6544784c1d8f9a) (w 0x704045804491e3 0x307e597861a8383 0xf5a610c2270c39 0x179c24c4c2387e6))) (q (q (w 0x309e00b8bb2984b 0x642614c26106d9 0x22820c8c0170642 0x15c42cd48a1872a) (w 0x30b61538a949857 0x262e19c898b041d 0x14c454a85d70ea9 0x2e1420183de985f)) (q (w 0x31c27089d3161e 0x48c6044c318212 0xe1414381391813 0x30d60e28bfc9867) (w 0x7f261bca2b10c5 0x3d408d4c399082 0xd5c1c740f580b6 0xa9c3b543579586))))) (q (q (q (q (w 0x2b0e29b850e871f 0x218a61dc34b1835 0x13b45044c3d86c6 0x2c72504c737101e) (w 0x2c762ef8ab112e2 0x2a541e582ad1871 0x13a21e5c1c7185e 0x25ea218c6290862)) (q (w 0x2394107497b8c5e 0x254c60348e59456 0x301e3bd836c952b 0x30140908a2b02a1) (w 0x30e62ba8596985f 0xd8c5158339183d 0x307e2e785d705da 0x291c29a855317e9))) (q (q (w 0x10f41238b28987f 0xd84428443d8672 0x214607c8af11626 0x162a578cb9b06a9) (w 0x13d45294b13885a 0x11ac15f83ed002e 0x294e501838a89eb 0x302c46c827b12a5)) (q (w 0x302e07b88ba9653 0x310607f80fb0011 0x6544178a2b0f69 0x31043bc890105a6) (w 0x25c428f4c43871e 0x311e1c883d6988b 0x166a013ca87004d 0x5ac6214a87920a)))) (q (q (q (w 0x1ed448081489887 0x30dc48041498492 0x13040a4882f1226 0x310426884cd07ca) (w 0xa9c0b5838f1886 0x2a418e80148293 0x293c455857b0e4e 0x17942268ab313da)) (q (w 0x5632a83b10956 0x5640af8acb0f31 0x310461687a9002a 0x1eb40a487a5071e) (w 0x191200ac0bd10c2 0x30c423c424981da 0x113446188170f76 0x5600a879c9863))) (q (q (w 0x2f43cf833d1395 0x2b2a00ac0150f3a 0x2d7a4e5c0f702ca 0x22ac3eb835306a2) (w 0x1ea41d68b2713ba 0x30b432a815f0956 0x5241c78c410f4a 0x1eb42f289cb0f32)) (q (w 0x113455088610f4e 0x24044784015802a 0x310417183631456 0x34406f8009038a) (w 0x1edc6204015802a 0xa9c5f14149867a 0x2d9c0ca835e871f 0x240e282e905c6)))))) (q (q (q (q (q (w 0x1edc0a4838f01a2 0x54153879f067a 0x1d1c3c78b94802b 0x19120a4c70f1186) (w 0x543ce438f8016 0x1eb461d87a6802b 0x2186178879c8f6f 0x160c28f4015802a)) (q (w 0x484045800891e3 0x24424e5c15102aa 0xf92488c5ef09a2 0x244454249dd89a2) (w 0x1eb41a5887f0c52 0xe4c38e487f82d6 0x10c626884308e3b 0x1e52488ca6b0f51))) (q (q (w 0x28c3ca4aa182ba 0x279e02b89e696bf 0x83a4bfc56d12fd 0x245c1074be38ac2) (w 0x90c1a58aa51322 0xb4a4c8c1fb03fe 0x2642552c0d91202 0x1dec61c4991833a)) (q (w 0x2d0e5a18712985b 0x279a61bc2130b2d 0xeb44a049e78512 0x15145a24c3b883a) (w 0x12ec26083e4968b 0x21fe261887e9887 0x230c3a3878f0c4d 0xeb42bc84790e1e)))) (q (q (q (w 0x2ca60be8b288c4f 0x143a624c1c50011 0x13f2625c555073a 0x1cdc374846b056e) (w 0x1c2c3dd4c4d901e 0x17942268c4d189f 0x13dc5224c5189da 0x194c3e784f78582)) (q (w 0x314e19187130e16 0x1e640648c510f76 0x13643f685e5002a 0x129c0c78af498a3) (w 0x324474846d10ba 0x1d0c066848d0f32 0xc8c2268c4d0e16 0x313627685e5002a))) (q (q (w 0x3b462984a715e9 0x12343cc80c911d2 0x314462683950726 0x31362f28015089a) (w 0x21da628c4d90fd9 0x313c42987cf09ee 0x314427bc7990192 0xf2a62ac5e50646)) (q (w 0x31343d48c5501d2 0x14e41e5c7a7002a 0x301e1a98c06989b 0xb045e9818f0e2e) (w 0x1b3c3c487070ca6 0xc8c17c84f698ab 0x315227bc5e5002a 0x24262ac46b10ee))))) (q (q (q (q (w 0x1a403780090242 0x1ea43e084e500be 0x100423c8af50756 0xe546298b8507be) (w 0x129c0b58c550722 0x32447480ed08da 0x13dc07482f90f32 0x110c2f28323089a)) (q (w 0x2463d38c4d002a 0x9841ef85770b2d 0x63c0c68717170a 0x1dfc35d86530ebe) (w 0x18ca236c0ed0f06 0x2461b287ad0122 0x11e22bbc2611871 0x15dc38b883d075e))) (q (q (w 0x313a1d7c2bd0542 0x2a7437e47c190ee 0x202a54ec46b10ba 0x194c5844c39875a) (w 0x8441308791107a 0x28ac5bb87db0c4e 0x12bc191844d069e 0x143a313c8e9094e)) (q (w 0x67c1d281ff0b52 0x1e52626c53500d2 0xa5c4ad8c4f82b6 0xf444424c5784ae) (w 0x1de44728c050332 0x31040b5853509ca 0x2441b28633189a 0x67c1d2850e8a6b)))) (q (q (q (w 0x67c0fc47798a6e 0xb746208c5700d2 0x14dc17c879901d2 0xb5c31d8008910b) (w 0xa2c472463b838a 0x30bc56c428b84fe 0x74c31d81f907a2 0x239231dc28b0a6e)) (q (w 0xe940fc8c05037e 0xa2c29b863b00d2 0xa2e090800883f3 0x28ac31dc9cb11c9) (w 0x13940fc819f0332 0xd94319888502d6 0x14d417c87990192 0x543d683230122))) (q (q (w 0xe9401387788123 0x296c3584027833e 0x11ac46f8a448333 0x142c28483910a7a) (w 0x21dc339811283f3 0x2b12272c017001e 0x221635885358fca 0x142a46fc3530d11)) (q (w 0xd9431a49cb8b92 0x23043dd40918122 0x30be255888d1183 0xd43be8b690c81) (w 0xc8c2268655111a 0x19061918c2f0956 0x254c1c24c4d96ba 0x30cc0a1813898b3))))))) (q (q (q (q (q (q (w 0x30ce2b9883c8287 0x18140bf85311221 0x6fc3be81f503ee 0xc641be89530bfe) (w 0x14fc47d84a10286 0x1a43d580270f4e 0x302409d41439882 0x254a1bec28706fa)) (q (w 0x6600c8385037e 0x7400c84e706f9 0x18bc1ae8c410286 0x1fd42f287990192) (w 0x24400a844d0f3e 0x129c41e40198fda 0xbd43cf401d895e 0x663d280910032))) (q (q (w 0x53414984d1129d 0x254c54a838502a2 0x5f41ae8af910c6 0x1e94048879f05ea) (w 0x23fa00cc7ad0032 0x50e30087b90632 0x3243e7878f0ffa 0xa540ac870b1186)) (q (w 0x18c452787bb12de 0x13640e9844d0bca 0x3a43d684ab0f3e 0xdf600c8091002a) (w 0x21ac3f287810285 0x2b2c05e84690dfa 0xa540bb85e5089a 0x1eb425584d90c62)))) (q (q (q (w 0x640e987fd0f32 0x50e1be80910f3e 0xd3c18c815915a9 0x1ee414a860113da) (w 0x1e7c26c86310bca 0x203c39386fd0fca 0x324234886b0f02 0x50c22687ad0956)) (q (w 0x6600c8091002a 0x23ea048cb7d0a99 0x11342f2881d0b1e 0x1f9439384dd0956) (w 0x113423486fd101e 0x109427141438956 0x1e3c4d1437d82ba 0x139e38788c30e8e))) (q (q (w 0x1eb43cf86410fdd 0x212c627454d802a 0x52c6208ae918ae 0x1574515414b81d2) (w 0x175c0f982ed14ce 0x177c0e387551762 0x2bd423c87a90756 0x31541c88c53072a)) (q (w 0x13cc1e584f701da 0x14e425384af0bca 0x52c26884cd07ca 0x12842218107150a) (w 0x5ac231847711d2 0x5419180c9089a 0x7b40f282e283e7 0x15546028a671456))))) (q (q (q (q (w 0x7cc3d3839d1896 0x133426883e50296 0x5ac29c8443150a 0xc8c06488e90942) (w 0x6341d7414b802a 0x1aec62986530ebe 0x21e43e087830efe 0x324191844d0a7e)) (q (w 0x23a425384af0bca 0x14f44608a4483cb 0x2c0f287a70ef2 0x542f280e91882) (w 0x1aec27281e483db 0xc8c29f887908da 0x129c25785e50192 0x17240fc41e591d2))) (q (q (w 0xebe1b182ec83e7 0x221e5c1c7163a 0xefc15781f9033e 0x177c55884f10796) (w 0x25a20fcc5370bca 0x7cc17681b114ba 0xaf40bf829f0b82 0x15b431388850582)) (q (w 0x32419181f90f52 0x1eac00a844d0bca 0x7b40f287a70a6e 0x1e9400a814b0f56) (w 0x1e7c2a687ad0032 0x543cf854d16ba 0x1ff446d414b8f5a 0xa540f2c36503a6)))) (q (q (q (w 0x2b2c074875683db 0xa4c3ca8177084a 0x1ff40a181e5017a 0x1fbc3cc836503a6) (w 0x1eb400c81ed0f56 0x15ac2d941e58296 0x179440e85fd09ba 0x203c393886b0f02)) (q (w 0x32423486fd0fca 0x7b63d284ab089a 0x1eb40f6817d1715 0x7940a58019052a) (w 0xbd459441ed802a 0x1e9200cc14b0032 0x7b43d580190286 0x1eb400a81e50192))) (q (q (w 0x52e52d86fc8033 0x14920f2c3b115e5 0x214400441ed8bae 0x5945658b99019e) (w 0x7e629c81f381ee 0x11b662883650c6e 0x26bc1c281eb03e5 0x5b41ae8af910c6)) (q (w 0x64236879f01ee 0x119c3698c4683d7 0x11aa233c4a1097e 0x203c15f8bb3002e) (w 0x7ac3cc446d90a6 0x139604380a283d7 0x203c235871d08d1 0x15361c988a089ef)))))) (q (q (q (q (q (w 0x7ae3cc82f903d5 0xda43538b271399 0x31522d9c44d0642 0x189e2e085bd153a) (w 0x15da320c2a30a9a 0x18fc1ef86a30a82 0xc6c3298ae10c92 0x11ac53787070642)) (q (w 0x2e34234454d8a9a 0x1345d146bb88d6 0xaf40c889148e3b 0x177c1e541918192) (w 0x1aee40786ba8797 0x11ac23483951781 0x1bc45d34757889a 0x12d65c684b50ae6))) (q (q (w 0x1bbc16084271375 0x188c5c8836906d6 0xe4c25a83dd0bd6 0x1d7c3c78bd308d6) (w 0x230c0ad8653101e 0x2ba4389870b0e1e 0x17dc22687bb12de 0xdae00a80c90032)) (q (w 0x190427b875b0a99 0xe545c28bae89ef 0x324226846b08d2 0x18941b3859a8a9b) (w 0x1f943af82bd14c2 0x1bf438186530f9a 0x15cc1ec854d0e0e 0xdac07580ed09ee)))) (q (q (q (w 0x5400c85f70192 0x984120454d889a 0x1a945c884090376 0x1a2c5e9847915ea) (w 0x18f43228653113a 0x187c1ca87910f16 0x15342de82a10c4e 0x113427b83d90ae6)) (q (w 0x32400c85f703a6 0xdac07680eb002a 0x13d45c886ea8377 0xe54322846917a6) (w 0xecc23c424188d6 0x1b9c12086b10f9a 0x11ac2348395170a 0x3b407580c9089a))) (q (q (w 0x2e8c31142418bd6 0x194c3f28bd315c2 0x32412087070dfa 0x9062f580ed01d6) (w 0x21ec1d9c15b084d 0x2e44130857510ce 0x150c3b744098d4a 0x1bec2048bd3031a)) (q (w 0x189c1ca8b850c8a 0xf6c12085c10542 0x3ac07681bb07ba 0x54064844d06d6) (w 0x15cc1908b468377 0x11ac1f68b8d096a 0x1c2c461880f0f1e 0x11343dd896f0332))))) (q (q (q (q (w 0x237c5ca42418192 0xeac55887a9109e 0x1f3443787e508f2 0x11ac190831b0dfa) (w 0x74c2268191057a 0x6ec3d380150192 0x18b43cf86290f56 0x3b407580190f4a)) (q (w 0xeb43d4419183d6 0x11a41d58ab1171a 0x1f34435847908d6 0x32422686b10d72) (w 0x1aec3c4436b8f4e 0x1ea444f8969075a 0x64414f85bd0796 0x113412080e906d6))) (q (q (w 0x1e9c00a80c90bee 0x1e7c31487ab0376 0x7ac00c87a50c5a 0x15ac59d87a88323) (w 0xdae2f58b0112d2 0x1e5429b8ad71759 0xeac5e6811702b6 0x11e41c880eb01da)) (q (w 0x203c44e846b0f76 0x1e443c4878b0cf6 0x1e9c0c883db06d6 0x18a43cf87ab0376) (w 0x74c22687a50c5a 0x540f580c90032 0xf2e12f88668323 0x41c23b84d9091d)))) (q (q (q (w 0x7ac0c883dd88c6 0x3b40758bcc8323 0x102619c8ade83d7 0x1eaa25ac0f71595) (w 0x72429c87a909ce 0x35c391800903e6 0xbe40b284b5019e 0x13cc00a82b30f76)) (q (w 0x5dc1a28356896b 0x1e621abc79f0ffa 0xbe456544b5896a 0x13d607480bd02ca) (w 0x1a4429e85770371 0x11a42508add0c3a 0x1e3419c880f0ebe 0x213c4d6824f0f12))) (q (q (w 0xf241a787af008a 0x7cc07c81c509ce 0x64400c81d3089a 0x16c0e487a90052) (w 0x2e6456580cf0012 0x1eac27980150566 0x13d417c816503f2 0x14543d7401581d2)) (q (w 0x128c56e81e50ade 0xd5a02dc44d0952 0x74c3f784b5002a 0x563cc81910032) (w 0x1e9c17c853703e5 0x215200ac799002a 0x133429c83e5087a 0x5ac2618431150a)))))))) (q (q (q (q (q (q (q (w 0x33c0dd87aa819f 0x1e9400a81910032 0xab4478820e81f3 0x177c51582ed0bae) (w 0x541ee80f88377 0xc6453d876481f3 0x17bc2b686190b36 0x9d455883e50f52)) (q (w 0xf1c215843702b6 0x2e3c27487950836 0x33c3d5816b0986 0xbb43bc8c40819f) (w 0xce42e38a2b037e 0x18745968615069a 0x134426683e50abe 0x1e9c00a8191019e))) (q (q (w 0x1e9400c84c301f2 0x21dc61382c0819f 0x1b3c07cc853101e 0x18fc34041c986e6) (w 0xe745fa861483e7 0x128440841f98abe 0x541ee80ce849f 0xbd40b48774802b)) (q (w 0x640c880150f3e 0x70c19c865c8033 0x64619c8618819f 0x9d62ca890509c1) (w 0x23321abc82108d1 0x1284232861d0a7a 0xf265f6832a878f 0x282437485eb03c9)))) (q (q (q (w 0x11343dd880b0e16 0x3a44d1442b89da 0x21bc3f2847b0863 0x79444f44378f9a) (w 0x11e221ec5bd0546 0x57447344b58e26 0x1be42c984dc89eb 0x194c39d872703c6)) (q (w 0x1c1c381880f0d3a 0x3245b88469021a 0x276c43e44f7830e 0x23f4140828d0be2) (w 0x1cdc5f445158716 0x57455e454d90a6 0x57446e82eb0aef 0x2ecc3f98af48b83))) (q (q (w 0x2c9c40889f70952 0x2572313c0c9089a 0x13740da85ed0d92 0x2e544b4884f1602) (w 0x203c43787e50e4e 0x15b422684690dfa 0xa642238c028c83 0x1a465a187ba8d03)) (q (w 0x78c48a82a117e1 0xb0235dc69d0ca6 0xccc47e46c98632 0xd740b88773071a) (w 0x194c39d86f88dcf 0x1be2375c7070e06 0x187432987370a7a 0x11ec25087130e16))))) (q (q (q (q (w 0x1be2378c44d12de 0x1cdc3c7846b15d6 0x13c0258653101e 0x1a44389870b1186) (w 0x1bee064844d08f6 0xe54195863f0d7d 0x11ac37c821f0542 0x203c39b82c1122a)) (q (w 0x3243c887890ca6 0x16440f1432b830e 0x1c1c375810d0d3a 0x324234881109ee) (w 0x24a43b2410d830e 0x107430f85950b7a 0x32437587570ae6 0x47a27bc6fb030e))) (q (q (w 0x1b6c15e83050cfa 0x2ecc1cc82a3015a 0x13c025880f08d6 0x12a425187130e16) (w 0x25bc23d86910332 0x2ef2056c0c9089a 0x1a3426d85bd14c6 0x194c35d8117122a)) (q (w 0x47e064867b0d3a 0xc6438986530581 0x19f60c386f10f76 0x1afe1608ac70df1) (w 0x274c025841d1401 0x45452784e10752 0x1c4c33d80c7089a 0xea63dd87cd0e4a)))) (q (q (q (w 0x83a3bac58110bd 0x7340dd47c1930a 0x162420988e48fe7 0x202e11381a88ffb) (w 0x280c410c5810b69 0x17bc2f883e50da6 0x1b4c2c085ac90a3 0x214453c486387ca)) (q (w 0x141c284839d155e 0x214629484f10aa6 0x141c00f860f0279 0x94c24d460f8a16) (w 0x228617b879884a7 0x2d4a460c16d1409 0x73c157800900ce 0x237e2ef82e305ce))) (q (q (w 0x239e3d4835d01ee 0x183e1d280d70c1d 0x22843cc817711cd 0x1c8c02e811a91cf) (w 0x2fe428548ff8012 0x17400449058a0e 0xe940d3850a9223 0xe7420583e49253)) (q (w 0x173c28385ef1406 0x102e2a9898d0e22 0x1e62388c72709b9 0x22fa4c6c8a11182) (w 0x224423c825703d2 0xd7417184e7070a 0x1d642b6851101ee 0x1e9c45b8391086e)))))) (q (q (q (q (q (w 0x643cd85110a76 0x1eac21b873502ee 0x3bc23541e9889a 0x11ec1d88b6908d2) (w 0x3dc2738aa708f2 0x113421b86fd0f32 0x1e943cc81e909e6 0x18ac3d588a10c5a)) (q (w 0x21bc3f28b9481df 0x139e24a879c83d3 0x239c4c6879901de 0x5b407b89a481df) (w 0x3be1a280ee8a77 0x2b3a448c0190f35 0xdd450188a18be2 0xd740b4838a917f))) (q (q (w 0x270a4c6c8bf11cf 0x12d2450c5c11142 0x1445bc86bb160a 0x2e144e1863f0e42) (w 0x1bc409180ed01d6 0x11ac1fe83950276 0x2ccc375856508d2 0x1e942618b930a7a)) (q (w 0x3242fb844d1142 0x12d60c384f30f56 0x1cdc23489d70df1 0x12d22b2c853101e) (w 0x3bc473837506fe 0x91c4ba437f931a 0x228426187a4896b 0xdd425a887d0d77)))) (q (q (q (w 0x1482390c5290192 0xd6c16b88e7988a 0x13c439081690716 0x1eac1bf87a70a52) (w 0x1ea407785df131a 0x1c860b48a0486ff 0x1e721bfc89106fe 0x268e1bf898d85de)) (q (w 0x263e05e8169131d 0x2464074835d1341 0x91447781590942 0xe22122c0ef089a) (w 0x13c4560835f02d2 0xe1a122c2450a52 0xd264fe81ab0692 0x1ea44d1898f0489))) (q (q (w 0x9160e9837f0f3a 0x71c56d835f1551 0x9143cd82fb054e 0xd143d4837f0f3a) (w 0x1d5c37187f6848b 0x13dc29e8bc70ae6 0xcac25084a90946 0x1bec07680eb021a)) (q (w 0x113406485f70f4e 0xbb40e687c0821b 0x94c29042fb8bbe 0xab416a87d9041e) (w 0x2d3c30482fb04a7 0x2622195c4f10bbe 0x1f9448a84790b7a 0x1c1c37e86530f9a))))) (q (q (q (q (w 0x141c0bf839108d6 0x3a41958561122e 0x13cc29484f1015a 0x74c2ef8477021a) (w 0x1e74064844d0f52 0x10bc516410d8f4a 0x494090807907ca 0x432195c139027a)) (q (w 0x3bc1bb838305de 0x914316862b0f56 0xd744508384821b 0x3bc3ce80c902d2) (w 0x18b43d2862b0f56 0x5c44e189c886ff 0xd644c143838f2a 0x17041c185f1070f))) (q (q (w 0xdfc27bc8a90707 0x1e9431587ab021a 0xd1412280ef0c5a 0x22843d5410d9122) (w 0x3241ae838b117e 0x270c1c542458f3a 0x18642b085f106be 0x1e9c02884a10c3a)) (q (w 0x324378869112de 0x1aec47046f18f3a 0xd741c588bf0f56 0x9143d286f101d2) (w 0x1e7439081690192 0x14cc205424581de 0xe0c3fa83888817 0x102c0d187ab06be)))) (q (q (q (w 0x263c4fe81d30692 0xbbc153877101de 0x2b2122c891048a 0x192402d40ad8df6) (w 0x13b40c3885d072a 0x1d14595405b889a 0x6c43c4878b08da 0x174c2f182ed0c3e)) (q (w 0x136c2ca42ef8b8e 0x16c339875b0c4e 0x47c3c843498192 0xad42de81eb0c3e) (w 0x203c07c846d08d6 0xbbc30d853d0692 0x3a407680eb00b6 0xddc25084a9015a))) (q (q (w 0x15b4226837f0c82 0x1e74064862b0f56 0x91431687a501de 0x224202dc891021a) (w 0x1eac077805b09ee 0x91431687a50c56 0xd7c529405b868a 0x3be48682c0815b)) (q (w 0x1dd207cc4a1123d 0xe7445a410d876e 0x9162168820823f 0x197202dc05b0f3d) (w 0x17bc30683e5076e 0x95c275895885df 0xedc122851d0362 0x12fc1f28581021a))))))) (q (q (q (q (q (q (w 0x215429e82ef0c32 0x187425f8862848b 0x61c2ef8855048a 0x156c10742458f3a) (w 0x17c4514861d05df 0x1e9a1a4c6190b9e 0x1d5a122c52d048a 0x21ac40b847917de)) (q (w 0x2ba435886b90f9a 0x11340c380c90582 0x2ed423c437f82be 0xe441ca839306fe) (w 0x19e4435846b08d2 0xb0435886b90f9a 0x17dc22684630192 0x61c02d852d0a22))) (q (q (w 0xd3407b87f28707 0xa144b3440b8672 0xe0c205879888db 0x1e9c18c852d0f3a) (w 0x17c417d4245848a 0x6ec0e682d5041e 0xf743cc80f71456 0x237a16ac6290f4a)) (q (w 0xb5407b81651456 0x18a43d283dd0f32 0x49403e83e485ab 0x28f417dc139027a) (w 0x4f40b0824e8707 0x16c414882230f2a 0x5941c1842d0b02 0x93e02d844d0ab6)))) (q (q (q (w 0x205452780351609 0x1e5409e81610942 0x16042d882910446 0x5941c18401085a) (w 0x113412780cb0186 0x14b41ee87990a22 0x1482111c55b00b6 0x1c8c1df81cf1532)) (q (w 0x88c08c80d7162a 0xf743cc85df05aa 0x35e29686290f4a 0x484033c0671221) (w 0x91406b879c8233 0x1e941ee87990816 0x35e29682450c52 0x83a111c58114e5))) (q (q (w 0x3245b64245959e 0x1eec5fd8468849f 0x1a743e6886b0066 0x93c39f87350e7a) (w 0x1d445f442d5889a 0xa8c329873b174a 0x11a41ab87070e06 0x13b442e8393072a)) (q (w 0xf76064844d030e 0x12a425181e508f1 0x113439a82d50f9a 0x16b216ac0c30196) (w 0xcc333440b8b0a 0xe5415187cd0d32 0x217453e86b10d6e 0x61c22682c10cfa))))) (q (q (q (q (w 0x21d227bc05b06fe 0x1c2c5b74595904e 0x217459380ed0952 0x57c574824f0aca) (w 0x61c02d844d0192 0x271c535460d89da 0xd5c35b84a30e76 0xc6c11a82a3057e)) (q (w 0x21741c983950642 0x29aa11ac4ed030e 0xd5c39d84a110da 0x13dc16085bd0d6e) (w 0x1d0c06687af046a 0x159433e86950e16 0x13b40c385f7089a 0x33227bc05b0c1a))) (q (q (w 0x189e5fd80350f86 0x1dc0978a2b1055 0x1e540368087013a 0xf943138a4f02c2) (w 0x59430e84bf0da6 0xf1c535853d01ee 0x1e6427b80cb05aa 0x16c22688550c1a)) (q (w 0xf1e27681870b1a 0x191435a8a2712b1 0x2f9448a831b0546 0x29ac39f86530582) (w 0xf74250861d0a7a 0x13b442e83950bee 0x1a540c3870b0066 0xf76226805b0aca)))) (q (q (q (w 0xf7427bc48d0f31 0x13da1eec7a50b1a 0x1e941ee84f78192 0x289c3a043c7878e) (w 0x3ac4b986b50c8a 0x2c9c190831b01da 0xe540af837f15d2 0x11340c3885d0726)) (q (w 0x128c4e343dd89da 0x203c39b86f908d2 0xd411a869510a6 0xe4c2fb84790f5e) (w 0x13b4226818710ba 0x18e211ac05b0642 0xafc3a680cd0546 0x1c3c329854d0e8e))) (q (q (w 0x13b40c387130e16 0xdcc0b08052819b 0x271c4e8865b0306 0xd5c53585eb15ba) (w 0x1a6439d86cf14fa 0x199c35b88530546 0x1ebc11a80350582 0xe542fb80cd08f2)) (q (w 0x11340c3885d0726 0x14e02d83dd09da 0xc6c4b98c39138d 0x1cdc1608be50df2) (w 0x1c4c38584a30ca6 0xe4c02987bb12de 0x16c2fb844d10ba 0x472029c4ed030e)))))) (q (q (q (q (q (w 0x1bdc1a880cd8cfe 0x10a42f5849910e2 0x1e3c26e8a3f0d56 0x230c0b087470e4a) (w 0x293c385870f0f9a 0x189c1c984650f76 0x32c06182d5116e 0x18a43d280530192)) (q (w 0x61c2c6805b089a 0x1b4236423589da 0x58426e87950836 0x11943e68a4f0e4a) (w 0xce445b81650f76 0x32c16a86270f32 0x16c226805306fe 0xc6427681870b1a))) (q (q (w 0x7745158a5e80a7 0x1d4459089ef0422 0x1eec0c380e9170a 0xd942fb81070602) (w 0xe4c1ca805b0b1a 0x29ac276844d10ba 0x1cec3f7879d030e 0x1ac435b87cd0d32)) (q (w 0x14c18c81870582 0x35c3d48235078e 0x1e9427b879d0f4e 0x1e7411a83c700a6) (w 0x14e06b87a90f4e 0x2d3c28482210b6d 0x185c25f85cf0da6 0x35e29985530c3a)))) (q (q (q (w 0x8d65a782210a11 0x12fc369840b07c9 0x2d3c2e78a470996 0x154c06b834d0672) (w 0x186a06bc0530a66 0xc5a16ac5ef097e 0x4bc2eb820f1456 0x27411a82850522)) (q (w 0x1e54043806d0146 0xf940ac81610f32 0x182c2658811049e 0x1e94299879d0942) (w 0x154c16a86d30c52 0x15ac40686fc80db 0x14241c88b2508d6 0x173c2f18b4f0a0e))) (q (q (w 0xb54369806d0c36 0x1d82036c5330aa6 0x41c0af8ae90602 0x494369423586ca) (w 0x92c126882b0b62 0x3dc176837f8486 0x175c51582350f32 0xd3419c8b4f0b92)) (q (w 0x14cc2a9844d00da 0x1b631487a500b6 0x2416b805d0089 0x105c209812102aa) (w 0x2a6c59287bd081e 0x141c284860f0706 0x59407b8533169e 0x8d62a982d50da6))))) (q (q (q (w 0x83c2c282430b61 0xe0e51582ed130a 0x10c5fd814b08cd 0x11340e8802900ba) (w 0x1e14233405d8f32 0x52e2b588810c4a 0x1e5401087f914fd 0x16c459282910a1e)) (q (w 0x46441940218aa6 0x8420b84130296 0x82402e82ed069e 0x186c26583e50706) (w 0x17242e785d709e2 0x113416a86d3046a 0x32c05e85330aa6 0x3243cc816501ee))) (q (q (w 0x1e7431487a500da 0xdfc60f402180b6 0xce45a78a2b0b92 0x5940108611069a) (w 0x2f4064879901ee 0x1e74299855300da 0x863cd805301ae 0x173c2f88a29041d)) (q (w 0x1761d587c680a7 0x1c6a036ca2b02a9 0x2f5440840d797ca 0x113423486fd0fca) (w 0x78c01686568233 0x1c4c0b0869d121e 0x9c40c38479102a 0x297)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3099287203109908037636),(9,1333091880732368901),(10,92914571714625),(12,11342110805),(14,37782363340203724858834988),(16,9335137967774550909013),(19,76171182104294251924881541),(24,8412530502476195242009),(25,103374078441400680801665031),(31,74357424277872794473447592),(41,76473819464168312550514860),(45,139094060081216),(46,7342195972097846722568),(51,10268852361),(54,999893686014886030),(72,33853944789819433645621292),(75,30528992813375150933442568),(77,6494042131851214160008),(85,12544200348019135275027),(86,77380144655277889844248736),(93,14429888659),(102,216057927393298),(103,5192923330552536312854939442921641),(107,762590711458210991978865393670),(119,1265544484197007380),(121,84122774061188),(122,6789163015433339699335),(124,1265632997030903828),(128,14429642884),(134,1085495069048955046),(140,240188176125331220333458776084),(143,1139538264443338957),(147,1126021967399051411),(148,9224227824150620029075),(161,4612194978517433884692),(164,188573828309030),(165,10322981633326873908330500883897546980704332693508),(193,10920927390935567114248),(196,10920927381589449711621),(200,1153060609606779054),(204,169880385658902),(217,9261292448533922095272),(221,8892375605646690926742),(224,7305698876042572267655),(225,9076883578782177681577),(228,136127071479149137956886385403760730062854),(234,8539926918379562255679575762018345),(236,84626615338611193600483348),(242,31133160660864922755940356),(244,227056735281190),(245,30226355566146061338861577),(246,9076870067983295602854),(247,6936791021115222950025),(248,1153060608130326709),(249,155582103339012),(251,8560118009301034123397),(252,9445872504003733717197),(259,216057927548972),(267,7464233777429770628539699872514124),(270,9335137996363531780241),(273,9076883579334148505807),(284,886461785994385625646570528800),(288,20605326084663100252617567942276751382),(290,1126004373065154732),(292,14942254526617757040644),(295,29319845709415372709863449),(297,2743307479841812034824680608580444264703721622),(301,1387177408666705956),(307,1139543212245418148),(314,4169459615997507534880),(316,33852284393686771224117264),(318,7674633757517434462344),(325,10402971780),(338,2324523968508660645906),(362,139104060399804),(369,104465954029718),(373,2892057),(375,1139543212782207150),(381,8117495237321145188500),(387,209463475404832),(388,25637544058),(393,1108009767241474203),(394,14020088513050473570349),(404,1761364),(405,8117414165929910239377),(406,4575067281746565644332),(407,106115557138606),(412,16980091054),(420,633901773749088905377800224956),(427,27808430166953311500271636),(431,12953575596),(437,1720500963079233627),(446,12987016787981905371153),(451,1126006022332702901),(455,222660030251014),(468,20605326087138073562838464697930530837),(471,1107983376613425302),(473,831924723608170158330090889241),(474,119861197504711),(478,118210855846020),(480,1085494518219399313),(484,14094735677970362900524),(485,4058576464279895277585),(486,72544293960510362747142292),(495,224306412503116),(506,1153060606586691772),(508,1130524467044843668),(516,633901773527669423097234325652),(533,2231320102578363596542496578093060),(536,14094924862143349973015),(539,15237839329344845701202),(542,2292167328064772590377604951203844),(551,118205889388637),(557,16980336855),(566,8892267488468502978696),(574,98967322140813),(586,16980025497),(589,67707742001203571661652110),(591,9224385468831423414426),(600,3542193746401240399948),(602,1044962122512343215),(603,12839492372788973043793),(617,14967038156),(626,7674777876553801015432),(627,16979796020),(631,218259904036963),(634,10330613552982870114321),(636,34156213174253781957345348),(640,1020100375804530819952653279273),(642,1153060608197435573),(650,5192923328738667792424151628906641),(653,4169428079254237134886),(657,7121289990348714901657),(666,227057540669543),(669,1153027619828392089),(680,13429788191944442880044),(690,69291202203601757821288934124799991828),(699,10330613552982870097937),(703,15053047628335000698926),(714,21542453299),(716,15680241429891399680048),(729,3925084978689892166092848563242104012052742164),(736,4169401032363879858193),(738,1927607717301207090),(756,1711436585125773371),(769,1711436585126035516),(770,3449189),(771,37782916796576829731733536),(796,213856219611140),(797,8191210147224979947652),(798,216055242866692),(799,218254266122244),(801,126033542186047456325828627),(802,222652312633348),(803,3318039),(804,224851335888900),(805,7748447747163028619411),(806,15385147558008749203476),(807,4612122914324513988628),(808,235851754471456),(809,3547445),(810,4612122915425703477313),(812,3318025),(815,3547409),(816,213858904293420),(817,213861052039244),(818,1026918033095172228),(820,210014103388219),(821,387322213545590788),(822,1715933587817988144),(823,3350807),(826,3449113),(828,3514649),(829,3547417),(832,9445818460805788737647),(833,3318043),(835,3252517),(836,2140029502325107515398),(838,3252519),(840,3210116288539160379400),(843,3449129),(844,3481897),(846,3547433),(847,216060075294796),(848,220458121805900),(849,217707194990636),(850,222105241501740),(851,224854020571180),(852,222657145061452),(853,4132476041012858945552),(855,15237560094622271291418),(857,1873533183275270176),(858,31131979875570177766735876),(863,59156893428488453847937601113900220436),(868,1387212592636002324),(869,12953395335),(873,16175022289),(875,3547457),(876,3219805),(878,3252549),(879,3318085),(881,3763541157889266212870),(882,3318087),(883,1153060605781278865),(884,1878068121400131634),(885,12581165902558564524052),(886,217709342736460),(887,3318097),(889,1040435979876663446),(892,107605761626495690282967060),(893,279804977465557515447461683222),(895,1535789602723168304),(896,414379000178720788),(898,2793769),(900,2810153),(902,1711436585461653596),(904,228704928890960),(906,15385039458423552778281),(907,762589200042650530362150666244),(909,762589200042650530363560067078),(910,160951247312184444520258150406),(911,68915560935102388437680265),(913,10268893316),(916,101167217877125),(918,3579082717203525926944),(919,4612194980714644938793),(921,1044962122311188646),(923,3416421),(924,197370525392999),(925,3481957),(928,33249260523574189116170278),(930,3449191),(935,33853944789819434383802372),(937,33854018585810625662386222),(938,1044962122311188649),(942,34156213174254881468710950),(943,3481969),(945,202866405638224),(947,1860053722890649650),(948,77380587633869427754893516),(949,6789217068525546537093),(950,34156139337704901708029969),(951,1391671665264181284),(952,846777897163571333),(953,9445602263833815285905),(956,129757741392005),(957,210014908588079),(963,25635987503),(969,10805051408),(983,1540287703248683087),(984,1139548160517644476),(985,1139548160517644349),(986,1107989974287294614),(987,99517144727652),(988,25636610110),(989,188022327517206),(991,25636266046),(994,154487222747158),(995,3210048738393241862152),(996,108313439240333),(997,11363577188362316300313),(998,3383639),(999,3416445),(1000,9335178527112722612397),(1001,4612235516962065317968),(1002,4612235516962065317920),(1003,4612235513113774497824),(1004,1071984270166614182),(1005,1720443784716410942),(1006,2810137),(1007,154487222845462),(1008,188022327238678),(1009,12544348973408069525524),(1010,3383679),(1011,3137917),(1012,1253460),(1013,688152),(1014,1253472),(1015,786456),(1016,563012083210911792),(1018,10805313600),(1021,277332120254960645426268086335),(1022,8855513611360581976214),(1023,1139548160517742780),(1024,549499634189041696),(1025,4501514517374382506016),(1026,549474892828344352),(1027,3121461),(1028,3136320334185749331972),(1029,851279296895164548),(1031,3416405),(1032,3579082728200118468628),(1033,1062975421309026473),(1035,3514721),(1036,1391648023146627120),(1037,968378385838784662),(1038,25636610158),(1039,3449173),(1041,1720563081526566934),(1042,210015110414398),(1043,3137857),(1044,37783101291024319976439840),(1045,855768601864618126),(1046,1445688469291827220),(1047,1112492474403037332),(1048,106115355779241),(1050,25636487219),(1051,1724940787072729168),(1052,84122639433780),(1053,9445872508951536042172),(1054,3320765255823988736044),(1055,103366442524819),(1056,132503634845865),(1057,76472970819332340091977876),(1058,1711436584052031547),(1059,140754468692149),(1060,188029843726418),(1061,7674638256168252850309),(1062,235851754373152),(1063,210014305050686),(1064,633901773564576426992613097640),(1065,3416373),(1066,1153060609002676412),(1067,1535760461839237140),(1068,25692699239112873404039188),(1069,1253462),(1070,30528992889958886600376340),(1071,1071984270166769830),(1072,12416524340),(1074,139102516609205),(1075,495431697299800096),(1076,1391648023012311072),(1077,3514709),(1079,3383655),(1080,25636331582),(1081,116010826121366),(1082,25636094003),(1083,15384967400829514850324),(1084,14020088513050473963580),(1085,508967236401610800),(1086,9445872497403912134830),(1087,1139543211976859772),(1089,1445689568803454996),(1090,169882936025191),(1091,968375086901149846),(1092,1607853794636169276),(1093,279804976653788186213557207060),(1094,208915598639164),(1095,563017030878871612),(1097,1715907196182986784),(1098,1531274456545517588),(1099,2629929),(1100,1044961022799683748),(1101,1387154318989631508),(1102,3449175),(1103,4501514517373711433798),(1105,2140029502323630850052),(1106,76171182117838041390874820),(1107,623994324093810174514053849224),(1109,4612235510914415558688),(1110,3689754181594427990020),(1111,101167217803412),(1112,1711436585461653564),(1113,1126021967399051474),(1115,13134545706772720951337),(1116,549492487027671072),(1117,1107986675550830740),(1118,1126026915603955899),(1120,1153027620096901273),(1121,3514711),(1122,4575211414528975290444),(1123,10920927384338698674214),(1124,9076653869361047896214),(1125,1387199398496583700),(1126,13134568224770857803817),(1127,9445818439364708278432),(1128,19647332235247982129446932),(1129,1445724208050831420),(1130,37783433354935644281241632),(1131,14020088513050473668653),(1132,1153027619828400288),(1133,140750441873584),(1134,1585329197751205905),(1137,633901471333153050184327233708),(1138,999894786331902102),(1139,74357793388417197140197542),(1140,4612100396326712680473),(1141,115456917283210309908570156),(1142,8892402627796626964589),(1144,74357830281905344559308966),(1145,1950085029682266120),(1146,990895284665188492),(1147,9335043388883304874129),(1148,125906430894253),(1149,37783433354950489835978772),(1150,106115355779217),(1151,6789122479188067106948),(1152,12685058222),(1153,37782916774043986845630496),(1154,626467786025566774630070681732),(1155,34156139337732942207516704),(1156,77380587498732848476881044),(1157,1261083214357930004),(1159,89464680070542517336350758),(1161,828761849185280148),(1162,11363577184513824161817),(1163,9335097462319832473764),(1165,1265558230038773780),(1166,1878051627853299732),(1168,1337586683192983560),(1169,1265559329550417942),(1170,188022327517254),(1171,103372234271455850934878295),(1172,1044961022799421573),(1173,288265014660677676),(1174,228704928890912),(1175,2629913),(1176,1445673074249875476),(1177,563003285909782560),(1178,1085495068914893005),(1179,1544752266052026376),(1180,8560320698775009263749),(1181,10330415389651463372805),(1182,990895282853150867),(1183,7674638263316085088398),(1184,3579060207452397240342),(1185,72845455256526777146785932),(1186,945853788350218387),(1187,1745043),(1188,9076870067985174544455),(1189,990912327162527892),(1190,14020088513050473963612),(1191,113260906021007),(1192,11806208974137992675345),(1193,12953559214),(1194,563012083076882480),(1195,549501284194312233),(1197,19647258394216945212899348),(1198,1837530776884428881),(1199,1139540462862303411),(1200,1612349146651058246),(1201,15237506057473788264470),(1202,103366241058964),(1204,210014909112423),(1205,945889562248446120852344987670),(1206,13577312605488041033805),(1207,414379000178327572),(1208,131957435981998),(1209,4095641104608263618604),(1210,1071984270167023791),(1211,1607847196761096240),(1212,1612350795918647366),(1213,1085491218207932576),(1214,1657386792527913008),(1215,1612356294147891270),(1216,127005942497455),(1218,1126004373065261234),(1219,846777897163235461),(1221,9335043388884110278804),(1222,12953526324),(1224,76473118411300978417803400),(1225,1022418282630906004),(1226,8191210148874247389329),(1227,936845490254913671),(1228,8449437547608159715461),(1229,1108016912322150575),(1230,1612349146651205670),(1231,1040435979876712623),(1232,1040435979876737174),(1235,72846082459336082153635976),(1236,8117414159882596286597),(1237,79169199677481),(1239,139101174472878),(1240,9076870068535266418886),(1241,1130533264211607716),(1242,77380587570812985120686244),(1243,1744982),(1244,125355601207437),(1246,11806425149670160670752),(1247,2398355975300804935697),(1248,80274080735364),(1249,106115355779088),(1250,936845490254913669),(1252,869298094323663008),(1253,1112516666678870180),(1254,15054128493344745799712),(1255,563003285909766176),(1257,1585320401255964704),(1258,6004321182253853368238137487466502),(1260,106115490029732),(1262,123710025187532),(1263,37783433354935644885319712),(1264,13577312605488040771629),(1265,8043699247229109936261),(1266,6494033124651959435400),(1267,779215655006249095),(1268,1107991623957389462),(1269,76473265944737115373273236),(1270,1585335794821406752),(1272,3099395315889243996164),(1273,3099395315889445421062),(1274,14295769269),(1275,10330559509787811454981),(1276,1459212464192790532),(1277,901309813685691789857815560200),(1279,1513271053555212304),(1281,132504104681649),(1283,3579028655863706583048),(1285,130857387729111),(1286,14094897806459651350560),(1287,3099287204209620992004),(1288,9076838520244573429910),(1289,1391629878721429524),(1290,1265537886321950728),(1291,14508622630536774728974344),(1292,14094897793815267631136),(1293,990909030104334517),(1294,25637150842),(1295,1108003718585270438),(1296,8892262985418631422092),(1297,33853944789827131569438764),(1298,1139515171947372722),(1299,1819489987478298665),(1300,9076883579334148505775),(1301,1564844),(1302,114361021644945),(1303,72845455265533976401526924),(1304,4612194981816639914016),(1305,8892267488468502978700),(1306,208919893876828),(1307,959367887847833774),(1308,1139540462862188716),(1309,139103053660364),(1310,16980353230),(1312,108211847827261846859669536),(1313,11806208974138261053457),(1314,14020088513050138124341),(1315,9445872513900143747292),(1316,23019241534),(1317,1914091971422060592),(1318,77380144830940816776732848),(1319,3579082729299630096406),(1320,74357424264358696855126184),(1321,77380144655278989490208928),(1322,1022572627924934011861240102956),(1323,990912328840544404),(1324,8892375604550803300525),(1329,549501284194771024),(1330,1035925232349929606),(1332,1031425481885761669),(1333,1603340847884836900),(1334,4612194980714980483113),(1336,1031427680909017221),(1338,8301967182757513920662),(1339,1153060608667254977),(1342,36875853429412795251048468),(1343,11806353092076256960529),(1344,1585329197751148561),(1345,1031445275242807444),(1347,1589832798251384880),(1348,1135039063399170237),(1349,495449290693918752),(1350,7674768869354546274440),(1351,8892253978219376681096),(1352,1107983376009314367),(1353,968378385436033174),(1355,7859141737249454194841),(1357,7268845915344198615188),(1359,14020088513049064382509),(1360,79171347030041),(1361,96718677692073663508422681),(1362,828761848916770969),(1363,1540287703248707663),(1364,1040435979876712614),(1365,563009333559525408),(1366,563009333559468064),(1369,563010433071095840),(1370,1842018980395655174),(1371,959366236768223379),(1372,1468229559052197894),(1373,7121298999747529801873),(1374,10330361346455935025169),(1375,950360688592978068),(1376,9335097462319832539309),(1377,1062975419295539364),(1378,210015110439015),(1380,131957302001805),(1381,6789163015433339715732),(1382,945892588104166460805685567520),(1383,137451705696443),(1384,193528073035808),(1385,139104395829441),(1387,9194242064),(1388,80273543823400),(1390,1837521980522930254),(1393,10920936384940078211079),(1394,11363649242107862130708),(1395,154487222870038),(1396,3210116292387652419604),(1398,693271812246240726328182636550),(1399,1540278906819649555),(1400,108210593448664832395436090),(1403,990909030104359060),(1404,106114214838422),(1405,1657386790648406055),(1406,126041880375618785197236244),(1407,7220817623877866079342033702862884),(1408,25636487259),(1409,8302034716959037333646),(1410,3763487110841554223108),(1411,1715907196317302832),(1412,11363577188362718978073),(1413,123709689569425),(1414,1022438075987951764),(1415,193520556679200),(1416,8560118009301033877639),(1417,1085498917272559790),(1419,15054128484548182917152),(1420,37480131907821365780660300),(1421,2271852729299684337512623165022254),(1423,42041724001879494541936253008205717640),(1425,9482765994899931922624),(1426,8892402627796626940069),(1427,3579078224600491098132),(1430,1153060608667254963),(1431,1067474069577007252),(1432,1107985025880760470),(1434,1031423832416788613),(1435,8117526774614708363397),(1436,1022421581635739802),(1438,1085498367583608998),(1439,1860055373164896318),(1440,1085497267938148548),(1442,37783101318059662709833774),(1444,6247229773136280542346897200160788),(1445,846822926480880858502045941847),(1446,13577366650333441073200),(1447,71335183677961894102401192),(1448,15385134050510213890067),(1450,1107983376008601623),(1451,1842007985816510510),(1452,990895282853200005),(1453,31131795439656287464644612),(1454,4612122914324849532953),(1455,7674638256168051474448),(1456,108862792409223),(1457,10920711208807335788549),(1458,11806353092076257017881),(1459,1112492474403037348),(1460,3136185196506557620230),(1461,279808000370424894123485380652),(1465,309518561313305554164793163820),(1466,11363649245956354228265),(1467,37783101291024319976538160),(1469,97926090784100854744162325),(1471,210014103412795),(1472,841827035181132523794230984708),(1473,15054128499942889365536),(1474,1842020078028251140),(1475,1711436585125765173),(1476,7707625167041774001019491640000556),(1480,222105711403052),(1483,4575080794195117850668),(1485,1612345298024652847),(1486,240187571441019947888413081617),(1487,115458788458643),(1488,10330568516986596392967),(1489,2398360480549229871108),(1490,1012738319093439253095324467204),(1492,15237452008780970213426),(1493,14094852772111974023247),(1497,841829452995864751357164568580),(1499,131957435981967),(1500,14020088513049668362285),(1501,1085495069048881327),(1503,10920688686960572833809),(1505,402911437319930863709741623890105738510340),(1506,30226355566146061338861572),(1507,14094452012776959737966),(1508,10920747237604623458312),(1509,7121289988698641997972),(1510,3689691126247949672454),(1511,855786744276238478),(1512,9445872482560639369376),(1513,11363649248705133256724),(1515,11658900736126696767535),(1516,1040435979675181206),(1517,1711436585125814331),(1518,2089311044680134223620899460161575),(1519,9076843046387410583687),(1520,1720513058714304662),(1521,1139541013222080686),(1522,11363487112520941248532),(1523,1837678659788922942),(1525,7305658333200229924999),(1526,25636085819),(1528,1783487578738401321),(1529,1783494178157273166),(1531,1085497268072390852),(1534,104465954029703),(1535,9335079445719279796372),(1536,9482765994899596116141),(1539,14094753691269427855407),(1541,1107986675550855316),(1542,7231862348606625349765),(1543,114859316620739711664037924),(1544,1819489987679658030),(1545,1878099459092267090),(1546,1603338098971279396),(1547,5132068672287477190466749028532369),(1548,10330320810210796642311),(1549,125906699329705),(1550,1860043276791988303),(1552,9445872506202152607909),(1553,8744801638765108428936),(1554,15385147558010829815834),(1556,11806425149670295044143),(1557,13577312601638340788271),(1558,14094969864054763257903),(1559,4612122915425703395350),(1560,15827743312241110491157),(1561,34156249986663389503799340),(1562,104465954054279),(1563,13577312605488510509093),(1565,34155954870289456265691158),(1566,101166815191190),(1567,77380587593330983257538729),(1568,1237124),(1569,15101305038),(1572,92919940923524),(1573,1085495068914720932),(1574,4612122915425703436341),(1575,79169199546393),(1580,7121298997547969659040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695507,get4 s2695507 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695507 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4463870908f5 0x9c40a58b05006e 0xb0408c8356846b 0x113423487070ca6) (w 0xd5e217809c8233 0x165a1bfca2b1421 0x194c38d43838eb6 0x25bc3838181006a)) (q (w 0x113423481190e02 0x15cc3b1859a878f 0x8d61388235083a 0x18742b2853d0705) (w 0x102e4bb8a6a87bb 0x1bca214c1b10eb9 0x175c12944679456 0x39a129c4671456))) (q (q (w 0x4ec058812513c6 0x59c2b18225045e 0x166c2b986e28163 0x1a643af84790066) (w 0x136c35886b70f9a 0x61c138888b0582 0x2a9c1a88afe844b 0x1adc3e68a550e76)) (q (w 0x150c21e82bf0d62 0x1d042058395036a 0x1134276856d10ba 0x46425184a904e2) (w 0x1a74487443d830e 0x2f8417487910362 0x56c50b44998ba6 0x1c1423544bf80a2)))) (q (q (q (w 0x2f0a0c4c3950312 0x1a4c35882bf0546 0x15cc525870e89ef 0x2da456e895d08f6) (w 0x128c064844d156a 0x1a5438580328a9b 0x1a7444e80328acb 0x30ca019c7910f16)) (q (w 0xcc30f859b8aea 0x13f4190831b0b72 0x15342b287370e2a 0x113423284a90946) (w 0x1a92019c18704e2 0x6d42a1842b0542 0x1d04205864516d2 0x8d40a5856d0762))) (q (q (w 0x30c065844d0066 0xce13881870192 0x7220a5c5f117c5 0x11344ad80ed01d6) (w 0x158451582448393 0x27dc5d142358c36 0x19ec36b827106e2 0x3b40258690848b)) (q (w 0x125c321870a8857 0x3ac4b7824108f6 0xec428d42418546 0x2e445244465836e) (w 0x11345b4864508f6 0x125e06480c30196 0x194c3c788350575 0x11ec0c087131186))))) (q (q (q (q (w 0x3242268b69092e 0x7ac0c28a168a37 0x914383846b1766 0x72425480eb0642) (w 0x57c127842b15d2 0x16620f5c271089a 0x1d344ae872b0aa2 0x1a9c2d98b271022)) (q (w 0x11341a983690cc2 0x16c18d83210bee 0x1e2426d891c849f 0x15b4427887b10ce) (w 0x2b74408454d84e2 0x93c1b486a70ae6 0xda635389cc849f 0xd442268321049d))) (q (q (w 0x902127c05b06a6 0x90602d85f7089a 0x125a214c42905d9 0x32c3228c110aea) (w 0x452061c3210186 0x2f245c840cb8096 0x42c1b883730c8a 0xea436a869b01da)) (q (w 0x57c61880c1018e 0xea602d82710bee 0xce430c814b0c39 0xebe0e683ae8297) (w 0x125e2b08c21122d 0x52a2a8c2611821 0x15bc5b545998986 0x21dc3d78b488b67)))) (q (q (q (w 0x1b3436787cd10a6 0x182e2268b2706e6 0x132c21d807907fd 0xf72306c55f073a) (w 0xc64190831b0b36 0x128425484a3044a 0x9c422681870232 0x94c1bf422580b6)) (q (w 0x177c27884970296 0x245c2c387fc84a7 0x4641db817f0a3a 0x3dc12984a1147a) (w 0x136431b847702ca 0x14a4278805b06ca 0x1e9c0f587990bbe 0x18dc3d58511044a))) (q (q (w 0x46602d836509b2 0x1d7c26d8aa7042d 0x1ac435b860b0f9a 0xf1c06b84a90946) (w 0x11942a68353049e 0x4643d4856d087a 0x1eac13885f7089a 0x2c43ff40d780b6)) (q (w 0x12641a68077027a 0x130c37d80e908ce 0x5cc2ef805b08c6 0x1e6418084bf0f2a) (w 0x61c06b87a506ca 0x843d5879b04e2 0x35c3f6805b0f3a 0x2c6010879d0f36)))))) (q (q (q (q (q (w 0x18644ba85d31335 0x4662ef84c30b32 0x4f409d812101cd 0x39e48b81a50452) (w 0x266c0bf829f1229 0xe9411a850b12ea 0x3a462086090332 0x4640738467169e)) (q (w 0x118c3cc83010bbe 0x1e9c29484f106ca 0x5ac26183190162 0x1e6c02d80d70f4a) (w 0x35c3f680210f3a 0x466010879d0f36 0xa6a073c34d01cd 0x119c62089c5096a))) (q (q (w 0x1e54261844501ce 0xc040e4815902b6 0x9c41b284630f32 0x16c06b87a50f56) (w 0x13c4010879d0f36 0x46405887a70a52 0x1e743cd80d70fda 0x165446840b18042)) (q (w 0x191460882c081cf 0x1bec21b80eb0d62 0x15b43a081b5036e 0x13b442e839504e2) (w 0x1e641808187089a 0x1e6c3ce805b06ca 0x2f7208cc0210f56 0x1f944bc8b0116fe)))) (q (q (q (w 0x46408384f710de 0x6dc2a18541072a 0x13b43a0840b10ba 0x16c138844d030e) (w 0x1ea42b6879b0f3a 0x41e01087ab0162 0x1bf45d9804f16c5 0x90421584370d26)) (q (w 0xd9422687990602 0x1e7402d80d704e2 0x1eac05887a90f36 0x10a2058c1070042) (w 0x8d43ff83630a7a 0x17242e785d709d6 0x1fb405841078986 0x843ce879b01ae))) (q (q (w 0xb5c54d85068163 0x105c3fe81550ac2 0x148428e81cd0826 0x3dc1298a3d076e) (w 0x59429484f10bbe 0x3243cc80bd08ee 0x1e9c1b284d90c6e 0x1eac3cd80b10066)) (q (w 0xce02d879d0042 0x15b423280c30a35 0x1e6c22680330f52 0x2c402d80210f56) (w 0x2c406487ef0f3a 0x177c1d740218f3a 0x2e424e84608067 0x214c43a82bc8163))))) (q (q (q (q (w 0xdb436686cf0fca 0x22f405883168173 0xa9c59a40b1855a 0x35e2998c4a8187) (w 0x28a2086c52d0219 0x14b411141198bbe 0x7260be897a8333 0x9a0f5c0c916d1)) (q (w 0xa4458f402780d2 0x88e2e98be0842f 0x33a112c1670655 0x14140f840cf8a5e) (w 0xbe0178bcc83e3 0x85a120c16713cd 0xce411a4217886a 0x18742f882ee846b))) (q (q (w 0x16d2127c3390c32 0x1462129c42d0b0a 0x21243aa42ef83ca 0x171c2e982ec862f) (w 0xdfe26689dc8657 0xebe02d80150041 0xf1e2318477091d 0xf1e1e38495075d)) (q (w 0xf1c1d785f710fd 0xdcc10089d487bb 0x9c436b869d048a 0x8642b6840a8853) (w 0x91421483730a86 0x2c12214c2710dae 0x278421ec5730ada 0x11e41c98be71722)))) (q (q (q (w 0x1c4c3b2879108d6 0x191434784290e0e 0x62457480eb170a 0x626215844d04e2) (w 0x28ac1bf8c4102ad 0x27403b80790256 0x37c00480590102 0x1e545ff80d1088a)) (q (w 0xebc0c4815902b6 0x1e6c27983dd0f56 0x543cc805b078e 0x17c4058401580b6) (w 0x2b041a58a2b041e 0xce15384f10066 0x27dc10f86ff1765 0x1b5c33d824506e6))) (q (q (w 0x285a0abc56d04e2 0x11ac5d980170022 0x55e13881570e0e 0x1ea2019c5290065) (w 0x3a4075803302ae 0x1134231847715d2 0x16c1ee87ab0f4e 0x543db879b0856)) (q (w 0x55e3cc83af0bee 0x626515899511c9 0x158456083cf0a19 0x15b408381890346) (w 0xdfc1a580330f52 0x29c462041078c1a 0x56c3ca834b020e 0x55c13882a702b2))))))) (q (q (q (q (q (q (w 0x17dc23b87b70f36 0xf1c1d7805b08c6 0x1e9c3cc83dd0f56 0x561d78495002a) (w 0x2faa0abc7510a9d 0x61415f4245877e 0x39e073836e875f 0x9641328bed0659)) (q (w 0xf1e0af8b6506de 0x4f427a81670f29 0x293c38984a10cf6 0x60c35143dd88f6) (w 0xf7408580ed0c7e 0x57c05e87a71372 0x15e435541838f36 0x1c945e384f509c2))) (q (q (w 0x128425184a90cf6 0x11ec52787130f9a 0xf7602d815f089a 0x3b43228a2703c5) (w 0xcc3d483dd0216 0x304063846308ee 0x1e3c1e383510d36 0x1e742fb8c310daa)) (q (w 0xea43d585530192 0x69c620801500b6 0xf1c1a883530306 0x1e3c1a5896502fe) (w 0x30c43ce86d50d36 0x1e6406380c90182 0x5405e844d0bee 0x82019c05b0f36)))) (q (q (q (w 0x1e94019805b892a 0x60e04383568067 0x13a21abc16b09d1 0x15d443343a98866) (w 0x5405e8bfe878f 0x5521eec0210066 0x28ac1bf808f1882 0x69c2af83e502d6)) (q (w 0xd2c42389090c3a 0x130c2cc879d0412 0x5405e87990192 0x16e02d83dd0066) (w 0xcac03f855f0ffd 0x310451581cb020e 0x24107816b0696 0x4e409e81210246))) (q (q (w 0x130c138847702d6 0x25940d181a70696 0x5405e84630696 0x1e6c316879f07ba) (w 0xcc02d86290f56 0x98435340158042 0x6400a402184da 0x664248520802b)) (q (w 0xce2e485d705cd 0x15ac176834f0c49 0x3a4290885f0bae 0x1f9423c847b0756) (w 0x186202dc5df0f9a 0x168c30b407f8b9e 0x45c02383d70b42 0x200439885e30cf6))))) (q (q (q (q (w 0x1e82083c56b09be 0x1284127859f13d6 0x28ea083c339020e 0xf762ef834910aa) (w 0xb54214c39b07c9 0x66428e81070b3e 0x21d2083c7a10672 0x2f94075804f1746)) (q (w 0x44408b8ba1057e 0x230c33d86530f1e 0x41c1d584790e26 0x1e743cd87a7030e) (w 0x4640cc833907ba 0x41e0af85df002a 0x1e843d8855b08cd 0x2eec19c442b8602))) (q (q (w 0x11e407483ab0856 0x2a42219c01508f6 0xc6419c836f039a 0x19ec08880e90856) (w 0x175c21987130dae 0xd9400a81070b9e 0x1382083c15f0bbe 0x28342bb8b0f0d56)) (q (w 0x1ae43f28679102e 0x1e9c0c382bf0d62 0x10aa219c79d0f36 0x12842e78a4f01d2) (w 0x177c1ee83490332 0x2d5408843dd802a 0x16c366867106de 0xce408c81cd0bae)))) (q (q (q (w 0x57c1b283dd0632 0xce430d43dd8bbe 0x14842c1859f0b9e 0x240e783bf10be) (w 0x177c26480d301c2 0xf743f5442b8a5a 0x10ca1eec0150a5a 0x10ce2e185bb08a6)) (q (w 0x16343f5815f07ba 0x1443ca43dd802a 0x119624487a088c3 0x541ee848f8f4a) (w 0x1fac215810687bb 0x14b431487a50f42 0x57c21983dd002a 0x1fac1ee86290f4a))) (q (q (w 0x1fea083c58d002a 0x2c3c3df861f141a 0xf762dd87310f22 0x61c42987370d7d) (w 0x10ce00a87a08857 0x19cc08880e90931 0xc64264842b0c32 0x1e9c3d5879d1116)) (q (w 0xd9421983010f36 0x442215c15f0bbe 0x125e07484958fbe 0x2d9224cc95d1099) (w 0x284c15f449d9106 0x2f9225ac2a301d6 0xd4c5c88c1110d2 0x57c25a849d0c8a)))))) (q (q (q (q (q (w 0x1a9224ec04f0096 0x12521e3cb91078e 0x2e224ac45501d6 0x19145c883c70636) (w 0x12c027849d0302 0x12760af849504e2 0xf1e18d8321078d 0x1c5a275c7c50221)) (q (w 0x13de5e982c1031e 0x1aa455c849308f1 0x15441e345058dca 0x124c076847a878f) (w 0x2bf2282c6a90a0a 0xd9431b451990a6 0x41e083842b09b2 0xe0a215cb9106dd))) (q (q (w 0x12243d243838a32 0x123e00a848e8a37 0xb40de4107820e 0x41e0838798805b) (w 0x1cc45f28b0106d1 0x19c433d88530fca 0x45c1a883530ce6 0x9c40af849d10ce)) (q (w 0xda622b83e4837b 0x83c1db85f1117a 0x47c2ef89750a3a 0xe8428388990456) (w 0x6f21dbc52909e2 0x154c3d583b70ad6 0x13c429483a10a0e 0x1e8428d80150f42)))) (q (q (q (w 0x1e743cd8107002a 0x2a1c27041078f32 0x1f9441a82be837b 0x127639887250ca6) (w 0x15360e783bf16c1 0x1e522a7c4c914ed 0x1384028849d0d02 0x16d22b0c187140e)) (q (w 0xa644d785858b06 0x12841a4421d843a 0x1cc416084df0632 0x177c339867b10a6) (w 0x15dc10e87948693 0x14b42b0841b0692 0x2f4210ec7ab030e 0x5743ca835d0532))) (q (q (w 0x21443d3821d02b2 0x1e6c3cc879d0f56 0x5c43648514843b 0x14439887950ca6) (w 0x1e9c0c38a0709c2 0x28c33c890a8693 0xde416080850d72 0x5c428a8319135e)) (q (w 0x106c21287950dce 0x61c2c6835d0692 0x2edc04e43498f4e 0x1274270841b07ae) (w 0x15ac0bf801b003e 0xe841db8899120a 0x5c4278879d0a52 0xd242e08795076f))))) (q (q (q (q (w 0x1e6c3ce80150f42 0x87610e858d0f32 0xe2c1a4c5f11385 0xd7426483450c32) (w 0x1e8410e815902ba 0x231a10ec799002a 0x16442ba868b005a 0x127431e869d0a32)) (q (w 0x12c02787310e4e 0xb60c38a0709c2 0x1c543c785430791 0x11e438588c30a32) (w 0x1b6c4ae89f908a6 0x18e43248b050d7a 0x542fb804b009e 0x14621e4c41d092a))) (q (q (w 0x45c50b86730b26 0x1e9c0c3802d0792 0x1e8428883b7092a 0x17043ca879d002a) (w 0x87431587ab0f36 0xb63cc81070f3e 0x310400481cf0489 0x892122c0e101a6)) (q (w 0xd143ca8c170692 0x34c4e08244844b 0x13243ca822501c2 0x91600a87a1044b) (w 0x226448280231351 0x13c426485290742 0x5641a282450693 0x18ac3d585c1005a)))) (q (q (q (w 0x1e6400a87a1043a 0xb6083879f0f36 0x41e1c5828110f9 0x123a10ec53d1369) (w 0xa0c1c5402d805a 0x186a122c345049e 0xede23383390ab6 0xdc21e4cacd09c1)) (q (w 0x12765c8836f0aa2 0x145603a80e10279 0x4940a08b0b0139 0x154604381548283) (w 0x14a444c456189a2 0x1414270459189e2 0x10041e384df161e 0xf943d5889d102e))) (q (q (w 0x158c2ad878b0f1e 0x57c515862301ce 0x3a4195834f0f3e 0x17bc2f181c70a22) (w 0x1f343f2896a8ac7 0x1e7c0af81110ce2 0x1fc30e86190ac6 0x1e9a2b1c1c70bbe)) (q (w 0x3044322818f1646 0xaf4600820f0466 0xa7c156861b057e 0x1e7c2ef82ed0656) (w 0x8c42e188ca8b27 0xf9444e807d062e 0x147c311840f0f16 0x173c2f185ef0eaa)))))))) (q (q (q (q (q (q (q (w 0x156c29788410c36 0xd3c51583610c6e 0x3a407580ed0b26 0xc5e2b181c70bbe) (w 0x16341eec45307b9 0x164e3cf863708f6 0x444338867b0f9a 0x158c3cf815f062e)) (q (w 0xb421985110992 0xbb41a780e6862f 0xaf414f85c3092e 0x1e7c0af81c70bbe) (w 0xa7e01683170632 0x8b4107816704f9 0x1e5417682ad165a 0xdcc1b78095069e))) (q (q (w 0x128420d85630632 0x137c270804701d2 0x1e7c0af81170222 0x16a18bc1c70bbe) (w 0x18dc2c6852f07ba 0x57c3cf81c70a22 0x205c36783170f3e 0x1ae442986530cf2)) (q (w 0x1e94016829f0d62 0x54232429f8f3a 0x14c40fb429f853e 0xb9462082ad1062) (w 0x177c17a835d15f2 0xb414f81f7838e 0xa7e1368b90805b 0x15ac42f87d9124d)))) (q (q (q (w 0x16ec3df861f069e 0x1f943e685df00b6 0x1d40b5814080b7 0xdbc14f83728283) (w 0xf7600884fc862f 0x127418b82011821 0xaf2219c645062f 0x175c55444978542)) (q (w 0xeac2b5834f0a4a 0x11ec23f88230f7e 0x12762ef87cd0fca 0x1efc2b5894908f1) (w 0xb43cc45258c4a 0x158e069893c805b 0xc84160821306e5 0x1be03784e48b2b))) (q (q (w 0x1d520c8c4c90321 0x14c42e785d115ee 0x4641e28b0c89cb 0x177c29780cf049e) (w 0xc245a540cf8992 0x28742e785d30bc6 0x4662f187cd0fca 0x2c34298844b0031)) (q (w 0x18543b483f708ea 0x73412740198992 0x43c02584328613 0x62087c0bf018a) (w 0x71c08c805b0a56 0x102200cc7cd0bbe 0x1e3c1b5816704fa 0x1aa42828ad71186))))) (q (q (q (q (w 0xc5c3ca841b083a 0x137c46e8b0f09c2 0x640af86cd0e4a 0x14443cf87ab0992) (w 0xb405e80cf03a6 0xd342334019891e 0x46424e861901d2 0x11d41d18c40819f)) (q (w 0x7340c885d10446 0x33e26487e5019e 0x43c18b82490229 0x2fc06286cd0ce2) (w 0x1eac3cd815f019e 0x2602067c0bd0f3e 0xc241278583167a 0x6418080cf0992))) (q (q (w 0x543d0848f005a 0x6424486368033 0x1e92067c0150f42 0x33e00c80cf0c52) (w 0x43e19c859f0c35 0x17442ea88f10a3e 0x70c087885e8233 0x46423a84e5078a)) (q (w 0x14bc2ef81c70992 0x1e8426c8637017a 0x12c582410f802a 0x208c33d8407022a) (w 0x1f343f2859308fe 0x4663cf815f09b2 0x1bd438c89ff096d 0x137c270804b0c72)))) (q (q (q (w 0x19c4392811509ea 0x163400a85f70232 0x1e7c0af84d90c6e 0x66421484748233) (w 0xb540c8c5cf0ba2 0x8242ad834d076e 0x3a426485df08ce 0x2f4288879b0232)) (q (w 0x136431b80bf018a 0x43c18087a1021e 0xb400a8019019e 0x1f241af81068033) (w 0x33e1a2813d165e 0x1eac3d381870ed9 0x13940cc8a830f36 0x5f40bc87a50f2a))) (q (q (w 0x11d41fa83e5019e 0x186429e85d10bde 0xd14264854f00fe 0x2f400a87a10bbe) (w 0x25a03fc019005a 0x1e9c0258037030e 0x11d41c88a83087a 0x11fc411844b0b7e)) (q (w 0x543d084c908f6 0x1cc201bc7e50f9a 0x9cc21280990cbe 0x1cc1a4822511ba) (w 0x42c0848169027a 0x1e84264802d017a 0x7dc3cd87a5002a 0x952039c7ab068a)))))) (q (q (q (q (q (w 0x7342c382810112 0xf3416a8a3907ca 0x1e403b835f0692 0x13d43ca8179027a) (w 0x1e6c03980370ce2 0x1eac1a284c903ee 0x18b431587a10f4a 0x31405f801900fe)) (q (w 0x6601680bd002a 0x1e72016c0ed0195 0x115c45940198032 0x289a01bc4c90bde) (w 0x1ce1b9836f06a2 0x11ea03fc12707c9 0x643cc408988a6 0x2660b388f6812f))) (q (q (w 0x3d2065c0810139 0x1a9c2bf40cf85fe 0x17c42ad80ac81eb 0x2dd2056c6190c3a) (w 0xa8c4f941079032 0x1f8415e410b8582 0x19cc33888530f9a 0x5a4056410f8222)) (q (w 0x176417240ad8992 0xd1405641198b96 0x49e2e18478815b 0xdc2077c0ef022d) (w 0xe8c59b41c384b2 0x70e1a981c283ef 0x173c1a1833f169d 0x8962a98a471076)))) (q (q (q (w 0x14ea124c285041d 0x16ec21b424f85ee 0x14f4283425592d2 0x3741798c0a84fb) (w 0x2dd4085871481bb 0x13c5c2410b830e 0xc26027893a850b 0xcfe3f287cd0791)) (q (w 0x11e423d80350dc5 0xdae17988ba8693 0x19221dbc56d1601 0x2b21e4c0c5017e) (w 0xe841eb40ad8c56 0xad453543cd8a6e 0x102629b899087eb 0xf7212ac7e504a9))) (q (q (w 0x22621eec93b031e 0x79c17644298a6e 0x79e2eb85c90066 0x2c3430d80bd0d91) (w 0x3fc17644338b9e 0x3b41d8847e886f 0x115622a8aee887b 0x11fe07683b112c5)) (q (w 0x10da247c273177d 0xec43e34437839e 0x2aa225bc0ed0096 0x16044d844e5869e) (w 0x141644d846889eb 0x2c92295c0c90221 0x8241f084390b16 0x153e29e8a448a77))))) (q (q (q (q (w 0x15fe2e385cd1309 0xbb22c3c5c91149 0xd0c30e40438086 0x1dbc57243438ab6) (w 0x164e00a87a28b17 0x11ba232c48508ca 0x19ec06381170022 0x1666393880f0e62)) (q (w 0x4422cfc3a11585 0x292006c115001a 0x18722d0c4470522 0x7543c545a38c6e) (w 0x2b142b689550f12 0x206a0eac53f09da 0xccc09445b586ba 0x264c49c41298be2))) (q (q (w 0x12941ef4333834e 0x97c13086aa8c13 0x183e31a85b68c17 0x2f62308c42112d9) (w 0x20e4166461581ee 0xdb2311c2b30632 0x56c4a8436d8646 0x16f42a7850e8c4f)) (q (w 0xc8c16082bd02fe 0x57c1388a168a9f 0x18b60ad8abc8c53 0x1784081835d05d9) (w 0x18f608181888c73 0x190606080c70c89 0x148428e824d0b11 0x190e2508a1a849b)))) (q (q (q (w 0x195e17881c503e9 0x8e62768b9b0471 0x254232dc0590195 0x1f3c607465d82c2) (w 0x13b4520465f90a6 0x19f649081e28ccf 0xf9233fc28112a5 0x9da340c4c7097a)) (q (w 0x191435680ed1832 0xdbc11b86a5040e 0x84c160468b86e6 0x15cc00e4213842a) (w 0x1a3e2208a32842b 0x1a46255844d1021 0x238a355c9530715 0xd064a983410b06))) (q (q (w 0x1aee46d8169119d 0x19fe46c867f0ee5 0x2fda35ec4391499 0x34c23a46bf8aaa) (w 0x40c0b481508d93 0x1b962ab8bf68dc7 0xffa373c7af1079 0x18f203dc39f00f6)) (q (w 0x1164364439f82ce 0x254c47a463d8742 0x1622364c28111fa 0x5b456546f184a2) (w 0x1f9440e42ff85fe 0x196a37ac6b10de7 0xd645e746fb8876 0x53237fc16711fa))))))) (q (q (q (q (q (q (w 0xab409182ed129e 0x12e41ed84b28e03 0x177c1df8bde8967 0xb5c378851e8973) (w 0xa9c2ef80b1059a 0xb3416e864a8e07 0x944176464b854e 0x1c162ef81cd12ea)) (q (w 0xc341f289350e05 0x177c39982ed081e 0x11642e882a709e2 0x117c05b80b308ba) (w 0xc3416b82cc8e07 0x6641f242d7854e 0x14241fb8567061b 0xcdc16283f78a16))) (q (q (w 0x13c42ef80b11342 0x117422c85d10416 0x147a058c45f016e 0x2cc05882d70e06) (w 0xf92058c4f10bbe 0x147c2078971126a 0x2c42ed85f30e66 0x8342ef84f1054e)) (q (w 0x268416383f68167 0xc44059864b015e 0xc4c2f8830f0be6 0x177c10580b10bb6) (w 0xb42058c2a709e2 0x68c284822d01a2 0xa9c27881cd041e 0x155c37840b38162)))) (q (q (q (w 0xba410782c70a12 0xa9c057870505da 0x147c399840f0162 0x2be2ef84f10166) (w 0x68c284822d05a1 0x47c2f783e4841b 0xf8c1e288a4823f 0x2dc2ed811f0bea)) (q (w 0x83410788f10e0a 0x1ccc28f840f015e 0x13c42ef80b10166 0x13c425c40af854e) (w 0x13c449480af0012 0x2c649c8008815f 0x2c605881a70011 0x2c0a057c529015d))) (q (q (w 0x186a059c125099a 0x177c21b40b7898a 0xcbc0d189d8823f 0x37c004420d86be) (w 0x164c3d042c781a2 0xb8c153830085af 0xe84372430f85da 0xc4e016863e8623)) (q (w 0x69c16682ab0011 0x14cc284432f85a6 0x8fc40e43378aa6 0x215c23543e38f72) (w 0x103e091815287ef 0x158221bc2f71181 0x5b4067417382e6 0xcce0728332819f))))) (q (q (q (q (w 0x4a222ec1030b69 0x149c27a412986b2 0x117e29986bc86b3 0x83225cc5e1143d) (w 0xd74371420d86b6 0x14e2e38052898b 0x8920c4c1670311 0x5e436442258c56)) (q (w 0x12fe13784be89eb 0x91225ac0bf0969 0xfa458c42458c56 0x42e429810a8a3f) (w 0x1afa293c60b1635 0x13341ab4561873a 0xa5c03743578976 0x12ee1928a4280df))) (q (q (w 0x1e2c084889d08f5 0x164e2b689691002 0x1f603e855d07fd 0x1576261834b0279) (w 0x1bea2dac0db1795 0x112451745db80f2 0xe9c586850a8bdf 0xbc43b543a7833e)) (q (w 0x49424f42f1854e 0x19ec398833e893f 0x67c0ff450b8ce2 0x17ce25e8a8283ff) (w 0x17d61ce8c230a0d 0x221a305c6d714fd 0x1cc44f6464b854e 0x44414281168d7b)))) (q (q (q (w 0xc942a58902850b 0xff42b446bf84ca 0x2c1c2f4422f845e 0x19022b4c31d06a2) (w 0x6d428b45e981da 0x72c10745718ae2 0x11e41d5824c8d93 0x1b8e4cd8a50849b)) (q (w 0x2ee2124c2910491 0x1b9619282651126 0x1bc60e1882707c5 0x1b3436a8817067d) (w 0x1c0e03b89428df7 0x12b426e83eb0bf9 0x1c163158a5287d7 0x1c2614c8447132d))) (q (q (w 0x6f20ffc06903fd 0x1e1c13c41bd8ada 0x54c0968a328e1f 0xdaa38ac08502ce) (w 0x13d404d436b8b96 0x12f44a5409b92a6 0x1c5e0b385da89eb 0x23ec407858f0e21)) (q (w 0x27a2c7c4ab08d2 0x25fc4b4409f80ea 0xa9c1798a968e23 0x1c8619e879c8e33) (w 0x193a399c5e5111d 0x944589464f8192 0xdd61ba85af0b6e 0x3d21a0c3790681)))))) (q (q (q (q (q (w 0x133424f45af92e6 0xfbe1f7874e893f 0x66c17f80cf01e5 0x1d404d40cf9796) (w 0x10540a6409b80c6 0xa8c5a840f382a2 0xec01c82e285ff 0x16de4fa879c882b)) (q (w 0x16d210dc21b0581 0x128454141a18342 0x1cf62568b728e6b 0x194c44e81270575) (w 0x49e40e87910f16 0x1ca3a1c31b1611 0x1e5a039c1c31822 0x197c39347478fd2))) (q (q (w 0x179446a474f89be 0x1d5606487e28ea3 0x29123abc5bd1489 0x24c45b2475b900e) (w 0x14542b180088ec3 0x1dae4ab883c8ed3 0xaf23b7c5e70fa9 0xc8c2e185bb0eb6)) (q (w 0x1d5e3ab82bc8eb7 0x823b9c35b133d 0x1e0c5c18373170e 0x214c32988170d9e) (w 0x1dd6191815f0d72 0x1e723c2c2851705 0xd4408340318062 0x2ff2083c2a10636)))) (q (q (q (w 0x163c379478786ba 0x11343aa80c90dfa 0x113447d458f8bca 0x32441686268de7) (w 0x1ede11f80f48f2f 0x1ef655188270f71 0x273a01ac03503d5 0x1f8c3d641eb8646)) (q (w 0x35416847bf802a 0xc545c447c18556 0x166e190859a8f87 0x1e7206cc0d90f39) (w 0xc6c46847c59202 0x23341f3859c8f93 0x15dc175837c87cf 0x2b143f388b085d7))) (q (q (w 0x16741f485b28fbf 0x164c0a145978b2e 0x50e2f284ab089a 0x9b42a1818d0815) (w 0x102e124884a84db 0x164e0d1833b0595 0x2a3219ec33d070d 0x1e721c3c1790532)) (q (w 0x1dc43ce459d8c86 0x47c0e781ec8b67 0x13ea0e7c5df077e 0x23b20f6c543186e) (w 0x38c3ce45438ad6 0xa8411b86e681c7 0x129455183730b86 0x1f3436a82bd0b2a))))) (q (q (q (q (w 0x19c433c88530c9a 0x190e0af83230ce6 0x19cc32184ad0c99 0xaae155879c8dcf) (w 0x190e0af8643022d 0x1dc62f384a51155 0x15262a484230c0d 0x1e721a1c62b0685)) (q (w 0xd1c3ce42fd85fa 0x6560ca879c868f 0x1e72165c2cb0f39 0x1ca43ce42cf859e) (w 0x1ca63da879c8c0f 0x1e72166c2cd0f39 0xb443ce433b8676 0xb4e169879c85a3))) (q (q (w 0x1e7206fc0df0f39 0x3543ce40d181a2 0x36e06d879c81ab 0x1e72072c0e50f39) (w 0x7bc3ce419b8336 0xbce179879c83df 0x1e72153c2a70f39 0xaa43ce42c38586)) (q (w 0xcd619a879c8553 0x1e720cec19d0f39 0x69c3ce41a38346 0xc061598300834f) (w 0x6b20d4c2b30351 0xacc0d741ad8566 0xb16162879c835f 0x1e72164c2c90f39)))) (q (q (q (w 0x261c3ce434b8696 0x1f86489879c8f6b 0x1e723f1c8bb0f39 0x2ec3ce47e79332) (w 0x1c7e38f879c8177 0x1e723f6c9e90f39 0x27243ce47ef92ca 0x1fde51b879c8fe7)) (q (w 0x1e723fcc8f90f39 0x2adc3ce47fb94d2 0x1ffe457879c8ffb 0x1e720f8c1f10f39) (w 0x2d9c3ce403f807e 0x2036598879c900f 0x1e72061c0c30f39 0x20fc3ce48119342))) (q (q (w 0x206660d879c902b 0x1e7240dc82f0f39 0x21943ce4821954a 0x20be421879c905b) (w 0x62418c9290f39 0x10243ce40198566 0x188e311879c8813 0x1e72199c3330f39)) (q (w 0xacc04b46158c2a 0x202e159880a812f 0x11f232bc6570f39 0x6cc3ce42b38566) (w 0x836106879c8367 0x1e7206ec0dd0f39 0x29643ce40b18162 0xb1e163879c88fb))))))))) (q (q (q (q (q (q (q (q (w 0x1e72197c32f0f39 0x15743ce40af815e 0x192e325879c8abb 0x1e72419cabf0f39) (w 0xbc43ce45b58b6a 0x1c6638c879c85e3 0x1e72067c0cf0f39 0x1f043ce436b86d6)) (q (w 0x6860d0879c8f83 0x1e720fbc1f70f39 0xcf43ce45938b26 0x11ac2e18914867b) (w 0x1f0a3cec011001e 0xe741ff4835985a 0x60416043ff80f2 0x20fe586850c9077))) (q (q (w 0x2721d7c0c5075d 0xcd4168484180c6 0x92c05148438552 0x211e3e2817b0486) (w 0x212620d842516bd 0x109442486ff0f29 0x1f3c3ab485182d2 0x2c3c376475790a6)) (q (w 0x42606281090c7e 0xb3a42ac0150f59 0x270c4f248578b9a 0x1412105c20b0f2a) (w 0x2d02282c853101e 0x143a42fc39d0aaa 0x30aa431c537033a 0x38c2f9486584ba)))) (q (q (q (w 0x197c05e87348be7 0x38c54147358582 0x4ce0998a8290d3 0xbb21c0c38105c9) (w 0x21b61eb803b0072 0x143a020c0410085 0x1f52021c5570346 0x150e2f288010a86)) (q (w 0x299431a835f0701 0x16c42d685c90bae 0x10443643818a0e 0x16b61a787b88083) (w 0x10c436ca2b0081 0x22642eb83a11396 0x31043fe48758a66 0x1f0406a8b0d0262))) (q (q (w 0xc1c30140d58012 0x35407282d10632 0x118c3f5879f02be 0x1674287853d0bae) (w 0xe8424487a510ea 0x39629988990baa 0x26343f683331881 0xe844e580e5041a)) (q (w 0x1a040fb40e58a66 0x83c05e88428263 0x3a417681cb0aee 0x1f943dc834f022a) (w 0x138439887250cf6 0x1e6c3f5805102ba 0x1e5409880d50cae 0x111c21683d30b56))))) (q (q (q (q (w 0x175c2ea80e50836 0x118c4e588990a1e 0x14cc02184890f4a 0xda42f940d58742) (w 0x39621c842d0da6 0x16dc3cf815f1555 0x1e9423187eb0942 0x21b400441318912)) (q (w 0x2a0c2e58459060f 0x14f409882a701c6 0x3540d380e50a0e 0x4c61d085330086) (w 0xfc37182830b61 0xa9c057820d131a 0xb9453285b0807f 0xe841c042838dc6))) (q (q (w 0x2ce2199c4890a66 0x2994107830f016a 0xccc30785c9048e 0x1040048283058a) (w 0xe8402184890916 0xa9c05781a70bee 0x4c42e48503007e 0x14cc06a819d01ca)) (q (w 0xe8429980431456 0x2a0c164861a807f 0x141c2e785d50992 0xfc3d6855304ce) (w 0x273a01fc5330742 0x28b2021c32302be 0x5743ca8299128e 0x17943e987d50836)))) (q (q (q (w 0x143c29e80430f3e 0x118c3f585330742 0x1eb425084890f4a 0x6a205ac03f0992) (w 0x1e54037829913c6 0xf94369815902ba 0x10f425a838e80df 0x3d435281a90f9a)) (q (w 0xc9c14a8725047e 0x137c45c8801063e 0x163403789cf0a86 0x100436985e502fe) (w 0x2843ca40d587ca 0x150c20b815902ba 0x3541108b250452 0x12f426386d307ca))) (q (q (w 0x118c3f585330942 0x120c3d184890f4a 0x2d426487ad007e 0xc8c0af874e8143) (w 0x2d40bf80a10f3e 0x1fac25084c90f5a 0xfc24487a508c6 0x2d6191874e8143)) (q (w 0x13845ed841f1445 0x1ae432988170f06 0xdca072c20304b6 0x205c36784e10a4e) (w 0x24da07ac6b910a6 0x2e14324847b0092 0xaec16085c3018a 0x12d419183df01ea)))))) (q (q (q (q (q (w 0x31434540f582be 0x194c3138a430582 0x138439886d70cf6 0xc8c07280f5083e) (w 0xda2072c15f096a 0xe845418b0d10be 0x34c51640f58142 0x2a0c22c8a2c8263)) (q (w 0x3943ca81318262 0x13cc05a84a5095a 0x28424187a30b1a 0x12243d287eb02be) (w 0x2d6231879f007e 0x2f4160884d0d71 0xc8c20d842d01ea 0x118c3f5879f02be))) (q (q (w 0x39601f84890f4a 0x16f42ea827d0bfd 0x214c3e782bb0e6a 0x80e01f85330742) (w 0x1b3c1b982570169 0xfc19180e50406 0x118c3f5879f02be 0x79a05ac4890f4a)) (q (w 0x202c620836f069e 0x186c3d980230d9e 0x10cc2e78b0d10a6 0x2d43d685530a0e) (w 0x14cc1d0879f02be 0x12243d284630fd6 0x3960bf80a1007e 0x80e112862b187d)))) (q (q (q (w 0x74c0048ad91621 0x67c14a863d05ea 0x67e29980a101ca 0x1b4c0b481250275) (w 0xddc1ba42258082 0x5a41c24225844a 0xacc31e8009044a 0x175c2e482211016)) (q (w 0xc441ae85570a0e 0x14cc050819f0352 0x89601f80e50742 0x1bb433d84b50625) (w 0x1294256871300de 0xf5c1d580d508f2 0x115c42f8401085a 0x2a0c58680f50896))) (q (q (w 0x2c01181a50036 0x1eb40cf879b044a 0xe840bf80e50406 0x1e9423187eb0a66) (w 0xfc24187a30912 0x118450340238142 0x1be020841b088e 0x1e5422382990261)) (q (w 0x1e9423187eb02ba 0x1ba06ac0a10912 0x34c070800906be 0x1fac06a879b017a) (w 0x272c24487a508c6 0x2c3428785570bae 0xe8429980231132 0xa141ef406f8142))))) (q (q (q (q (w 0x12b4373870b0f5e 0xc8c3ab875b094a 0x1bc3cf815f0086 0x1e9423187eb0f36) (w 0xfc24187a30912 0x99c3d685910f52 0x2c3405e850f0a7a 0xe8429980231132)) (q (w 0x3c5c2406f8142 0x190c08883df01a7 0x12b4373870b0f5e 0xc8c3ab875b094a) (w 0x1fac3cf80b50086 0x1e8c24487a508c6 0x16443d4803f0906 0x143c29e82670f5a))) (q (q (w 0x8c44c8b0d017a 0xfe05083a10a66 0xb940ff863d1891 0x175c4e5835f05ea) (w 0x143c2ab80a11132 0xa5429983a10046 0x1e7a011c03f00de 0x1e94011815f01aa)) (q (w 0x8e23184890fd6 0x1e643cf815f0a35 0x1f94411403f8916 0x3fc0a640438f9a) (w 0xf94105812506be 0x56404085db00b2 0x146c0ae8795007e 0x1da2037c48b0f32)))) (q (q (q (w 0x1bfa04dc0090136 0x1bc2178a2d01fe 0xfc0ac809b0102 0x1e6428d815d0f2a) (w 0xacc2db406f8916 0x48c59c850d026a 0xa4c1af85670662 0x10bc516828d11fa)) (q (w 0x1a0423984c70992 0x56401183a100de 0x146c0ae8795007e 0xfe4a3848b0f32) (w 0x164037c9470011 0x1094503409b80c6 0x109454540a18f4a 0x5543d2856b069e))) (q (q (w 0x2d63d584890832 0x73c06ac1bd0f51 0x104c3d2842506ba 0x2b6413980b509a2) (w 0x1404683b90072 0x352003c7ab000e 0x6c3cd859104e6 0x1eac212803f00d2)) (q (w 0x1e943ca806f0046 0xfc01180070912 0x1e1e9809b0f2a 0x4f402f880b0e41) (w 0x141c00d83fd0012 0x2c341ea83691132 0x1a0431e83a11506 0x12240504007800e))))))) (q (q (q (q (q (q (w 0x26c3ca8007017a 0x122c3cc80230f56 0xba2003c047007e 0xe402f803b0602) (w 0x13240f587ac8073 0x2204dc79f0942 0x18f458680e10072 0xe8424487a50136)) (q (w 0x175c2e4803f0916 0x131c26488a48073 0x6a40e98ad90c7a 0x2264283801b0456) (w 0x8c1d0803907aa 0x218c54481ee8073 0x1fba04dc0230742 0x1ff2050c5031512))) (q (q (w 0x5fc33e80e90242 0x1e6c13880a10a1e 0x131c26488a50136 0x1eac1d0863d0556) (w 0xfc24587990046 0xe4071879f008e 0x6c183409b87aa 0x175c050850f0346)) (q (w 0x131c26488a50b0e 0xe407180230742 0x28604d83d307aa 0x14f456c876d0f29) (w 0x141c418805902fe 0x28458680b11132 0x12241ea87a50136 0x122c3cc87ab0742)))) (q (q (q (w 0xe6011803901c6 0x1e01c8169000d 0x6c443980e908f5 0x1b443e6869703ba) (w 0x1e6c13889bd0d9a 0xb340bf819d0632 0x176422584711066 0x1e7c01187ab007e)) (q (w 0x21a424187a30b6e 0xb3418c872c8073 0xe4250803f054e 0x1eac2db879f04e2) (w 0x38c24487a50046 0x10241fd88a680b3 0x1643cd853710c6 0x1c01183a10072))) (q (q (w 0x184c23982d08073 0x2a2407182d080b3 0x1661fd802300b2 0x1640d184c90acd) (w 0x226202cc3fb0046 0x18da04dc5d70586 0x1c92050c617131a 0x128420d84e30a6a)) (q (w 0x1eb43d587a50f52 0x1a041dc806e8163 0xb1405080b107ae 0x143c2e784f1034e) (w 0xe8404d80590a0e 0xe4003803f0046 0x28c43d240598912 0xfc3d687ab0942))))) (q (q (q (q (w 0x14a401184890f52 0xc3a02cc4c900b2 0x774037c1b11882 0xc64168817f034e) (w 0x9c41b889bd069e 0x19dc34c879b0f3e 0x26e4c686790daa 0xdc40ee834f00dd)) (q (w 0x11ec38986d70d3a 0x112c4c6879f04e2 0xe424187a30b96 0x1eac3cd848b007e) (w 0xb440d3817f0046 0x1640718a830bb2 0xbb44c286c880df 0x2403780e91456))) (q (q (w 0x174416881a70346 0x2a0c2e585d908b2 0xa037c05901c6 0x205c3c2801308aa) (w 0x1b4436a87cd0d2e 0xd2c4de87ad0d9a 0x1e7c138806f0632 0x118c04d802d131a)) (q (w 0x122c3cc8039007e 0x8c3d584830f46 0x38c54185d90b96 0x10a2001c79b00b2) (w 0x38c5868003033a 0xe28d80590742 0x4e142802d0791 0x13c401cca310f51)))) (q (q (q (w 0xfc3d583a1114a 0x8c25087ad0a36 0x14a401c4059898e 0xfc01187ab00b2) (w 0xe625087ad0a36 0x1663ca87930ed1 0x19ec39280131705 0x112c23c87130f9a)) (q (w 0x3841d38a830f36 0xeac1df863d0012 0x13c429488a50bea 0x1eac003803f0742) (w 0x1e8c00187ad0046 0x1e6428d80390906 0x1f745d2406f8916 0x3074392409b8026))) (q (q (w 0x112c04d8b8307be 0x12b425280e11506 0x8c3d587ad007e 0x146c01c84830f46) (w 0x1e6c03787a90f32 0x26e00580030916 0x96c19388651145 0x194c32f875f005a)) (q (w 0x1cc4393872b0cf6 0x28625a8b8312ba 0x192433b869915c5 0xc8c02c40b18026) (w 0x1a7432f848f0632 0x2c45c187310e4e 0x1e6c002800b0136 0x1bc3d480230f56)))))) (q (q (q (q (q (w 0x122c3cc851b096a 0xe424187a30f5a 0x28c202cc03f0006 0x146c3d6803f094a) (w 0x1bc3d480230f56 0x4c18480a08137 0x19ec39884de8143 0x1eb401f80a10163)) (q (w 0x1e6428d84830f46 0x1eac3cd80030916 0x26c03787a90046 0xc9c12e86a68143) (w 0x1a6416081e304b6 0x19dc062804f10a6 0x12d400986490ce6 0x21bc4b08478816b))) (q (q (w 0x3562b783ad0f9a 0x2d45c183df0e4a 0x12b431e80090052 0xfc02c809b0142) (w 0x1e8c3cc851b0f5a 0xc24580390906 0x1ea401187ab0f36 0xae40ec405980de)) (q (w 0x12b42a28603120e 0x47204dc95d07be 0x180422a830503e6 0x114c25285e7184a) (w 0xb400980d50136 0x1c9433d87cf0f9a 0x26e0c287310e4e 0xaf429e80bd107d)))) (q (q (q (w 0x11ea050c2a1170e 0x28205ac5710b7e 0x21bc05a86a7063e 0x19c442987cf0f9a) (w 0x2e0c0098b850ce6 0x5fc0c081850136 0xfc1d0879b00b2 0x8c3d587ad0006)) (q (w 0x1ea424587990a36 0xe424187a300de 0x384365800880b3 0x1f3c2a7879f0c7a) (w 0x14dc00187ad10a6 0xe8458680bd00b2 0x34c5c1409b8072 0x19cc39381170222))) (q (q (w 0x1eac3d6803f0136 0x146c24187a30046 0x2c3405e848b0f32 0xe8402c817f0852) (w 0xf0c1e640a18072 0x8c45383e107e6 0x310401940b58a6e 0xbd405a88130ef2)) (q (w 0x120c00383a106ba 0x79a037c05900de 0x26c62087890b5a 0xe84409859f0ef2) (w 0x2204dc0590f5a 0xb0405e863d004e 0x1bc3cf83230eea 0x122c3cc80230f56))))) (q (q (q (q (w 0xe43d6851b0006 0x26c29e80a100b2 0x277c14f88d4804f 0xaec06285bd0c8a) (w 0x1e7c19187750582 0x14f401380290d96 0x16401187ab0136 0x122c3cc851b096a)) (q (w 0x120c3d187ad0142 0x13aa013c03f0006 0x16ec4014029818a 0x138439287cd08f6) (w 0xa41d583cd0836 0x1eac28d8007007e 0xc00c87a90046 0xa6013848b0f32))) (q (q (w 0x30f436586370295 0x1364011802901d2 0x132431e80090a36 0x1862014c00b004e) (w 0x126c19583690266 0x70404583630772 0x8c31b81f90296 0x132428d84d9000e)) (q (w 0xbd40e28537004e 0xf3201cc47701d2 0x19ec1d5873115a2 0xa401c800d09d6) (w 0xc0628007007e 0x2428d848b0f32 0x2c01384c90c7a 0x1f945f68b96801b)))) (q (q (q (w 0x18a4338825d04d2 0x614077893b142e 0xfc006879b009e 0x1eac28d80c50bee) (w 0x1e6401380030046 0x9a006c9b70916 0x15b441140298992 0x19c401cc7cd0fca)) (q (w 0x8c3d5803f0222 0x120c3d180190f52 0x122c3cc80270006 0x2c04462405981d2) (w 0x1c944618b0f0f1e 0x15b4021847b149e 0x2a0c225806f9876 0x3a40148059017a))) (q (q (w 0x146c2fb803f08c6 0x643d480230f56 0x122c3cc80270006 0x1e52014c4830f46) (w 0x52c54082090312 0x1eac28d84d90c6e 0xa424587990046 0x16601384c90e4a)) (q (w 0x1454004808310a1 0x18340bc849107ca 0x13843ca841d0a3e 0x18f41a284df1502) (w 0x118c39280590992 0x146c2fb8007007e 0x1e6401380230f56 0x8d202cc0290916)))))))) (q (q (q (q (q (q (w 0x5a40aa83e5011e 0x178c1a7855f006e 0x15b44b48625178e 0x1f943d584c9068a) (w 0xc00c87a90046 0x1e8c2458799004e 0xa602c80290906 0x1ea401180390f55)) (q (w 0x120c3d180270032 0x122c3cc800300b2 0x2c0424c86d48073 0x1914041c56d062e) (w 0xe407680eb170a 0x1643f280290f3e 0x1eac28d800d007e 0x1e8c00c87a90046))) (q (q (w 0x1e6401380030906 0x20c3cf40298916 0x1f9401187ab007e 0x3422a86450c92) (w 0x643d487cd087a 0x120c3d180270006 0xe624587990a36 0x18942dc85ed15e1)) (q (w 0x21bc3d5856d12d2 0x1b1401c83650fca 0x1f3421e84550c7e 0x643d48023001a) (w 0x122c3cc80270006 0xf92006c4830f46 0x118c30688c50922 0x16620680398bee)))) (q (q (q (w 0xacc4be86370439 0x27412b80e910a2 0x59c516806f010e 0x2574229863d0072) (w 0x1641e6879b0026 0x12843ca841b083a 0x137c5878a8109c2 0x3433887250eb2)) (q (w 0x1e8c00c87a90052 0x136401385f70906 0xfc00380030a36 0xe8423187ab0f32) (w 0xb42001c0230916 0x1f2c1a540078346 0x187c5e385bd0632 0x1d406f813c801b))) (q (q (w 0x6604680448027 0xa6049809506e5 0x27c201cc4d10751 0x13f427d80110a82) (w 0xfe39c89788023 0x48c02ccac90275 0x1be2f884c90f62 0x20e184864500e5)) (q (w 0x1f1440a85b30011 0x218461a82a7187a 0x310406f82f0811b 0x15c004408d811a) (w 0x2a4a02bc79b00c2 0x18608281cb06c6 0x2c92047c8190f35 0x20aa049c52d088e))))) (q (q (q (q (w 0x2560b280f3129e 0x26e062804f01dd 0x19ec34e8ae30105 0x26741cc40a18dae) (w 0x1b7c254885912e6 0x11441a8826503ae 0x1cc4e982a30156 0x26c041836f06e6)) (q (w 0x1ac443780ef0096 0x214c367881710d6 0xb0435c86790222 0x20dc310407382be) (w 0x2d60ce879a8137 0x16d2069c33b0341 0x20b416b40d5834e 0x38642d82fd08ee))) (q (q (w 0x39617e816d11fd 0x18c450181b30679 0x3541af85230712 0x33c17e816d01a6) (w 0x205407240cf81c2 0x1c8424682fd019e 0x7ec3cd40cf81b2 0x356181866881a7)) (q (w 0xdcc1a882650d4d 0x3860e18b5706de 0x5540a880810515 0x10543f08a2a81cb) (w 0x203441040f5854e 0x36c08d801b10ae 0x36e07b82f302b2 0xdac07a8b9f0011)))) (q (q (q (w 0x56417980d90236 0x32a06dc0db01ee 0x5341f2812b087e 0x127c170803b02e6) (w 0x3d604085cb0b8e 0x4d2092c4450cb5 0x4c603a87b50282 0x1e6201dc03b0195)) (q (w 0x4ce06d87a502be 0x4d604284451095 0x2720a0c2431882 0x37c3f380750e3e) (w 0x127c6208b0b011a 0x50417281190b8e 0x4661538363010a 0x1f1462080df0261))) (q (q (w 0x4660ac81330232 0x313c06dc0db0f31 0x32a08cc1190263 0x62420a837f00f2) (w 0x112404087031456 0x181c40a80088197 0x5061b18a2b0f8a 0x29945cf81350011)) (q (w 0xb8c04685cb03a2 0xb1c0a087291022 0x3d4423881a811b 0x3d639482e3082a) (w 0x90449f86650595 0xd8c51587c50ff2 0x2040598b0b01ea 0x464098808d000a)))))) (q (q (q (q (q (w 0x160ac82a70266 0x8c2046c4550c7d 0xb1a059c5a30522 0x1e5404c8077024a) (w 0x82426180db02b6 0x157c05b40f582b2 0x29d40e583e50656 0xb5c07184f51316)) (q (w 0x28ac07f84c30696 0x5340958124816f 0x2dc41787950102 0xa2a05bca2b01fe) (w 0x15743f78139003e 0x7e261834b058e 0x2dc267806111c9 0x3d4153801f01fe))) (q (q (w 0x56c002886102b2 0xd1c009401f81b6 0x2205bc0e50312 0x28cc3e280130076) (w 0x310c05b837f00f2 0x112415382ed02e6 0x514621813a8077 0x1dc14887031442)) (q (w 0x11241b18a2b0f8a 0x1e4519820e816f 0xec1bf87030afe 0x2462080e50102) (w 0x4e05b84490026 0x2142f7807906fd 0xee22487c50e2a 0x21c620840f0815)))) (q (q (q (w 0x1304621837f02e6 0x34409c40e58892 0x39400980f58242 0x4e3ca80b70076) (w 0xee0a982d9029d 0x56406d815b0025 0x1ea40ea87a68027 0x2205bc7ab0f5a)) (q (w 0x4bc04e865b00c6 0x21c01c803b0242 0x2201cc44509a2 0x4dc09081471082) (w 0x13a403c85db058e 0xd5c01c8c4307ca 0x4c3198159088a 0x1e541b2801f000a))) (q (q (w 0x57c3d280db02b6 0x14e43cd400581b6 0x7e15881288027 0x1c2201cc65510a9) (w 0x3ec5cf403b82e2 0x36e3aa8854813b 0xe1a072c69110a9 0x27b442a41198882)) (q (w 0x4a60bc867e824b 0x188a095c58f10a9 0xc8c3ab412f8646 0x4ce1b087008263) (w 0x301a09ac4a50edd 0x57c3b041378bca 0x5161bd83408283 0x1e720a3c54107cd))))) (q (q (q (w 0xa1c3cd40c7818e 0x53e144879a8297 0x1e6a0a9c1970f35 0x9ec3cd416d832a) (w 0x656149879a8303 0x1e6a0cbc2950f35 0x14c43cd419d8a5e 0x68617a879a833f)) (q (w 0x1e6a0d2c2970f35 0x1ac3cd41b384fe 0x1c6038879a80d7 0x1e6a032c0650f35) (w 0x66c3cd405f80be 0x6f617c879a8337 0x1e6a0e0c8610f35 0x71c3cd41bf837e))) (q (q (w 0x1a6034879a8387 0x1e6a0e2c1c50f35 0x7f43cd41c783ea 0x7460e981d0839f) (w 0x6a20d5c1d30355 0x74c0d641a983a6 0x75e0e9829c835b 0xc020ecc1d30535)) (q (w 0x65c0e741d383a6 0x7ae0e1852083cf 0x7aa0f7c35f18b1 0x68417141eb8bbe) (w 0x254a0fac1c303e7 0xd741718385037e 0xfcc1a10206 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1876181),(2,4362502177),(3,8449455560357066211380),(6,945879286637256328232137564185),(8,7220817623877866052297343509798918),(9,16175145000),(10,16979255381),(12,7637843850511506276487),(14,37782363340203724858834988),(15,139101174456467),(16,1842034374364053553),(17,16175112405),(19,16913309909),(20,11806281034482084618249),(22,10330568516987066195975),(23,3689691127350883926025),(24,8412152194057900466201),(25,124807321944214),(26,382845004546236437),(27,139103120875733),(28,436896998315573313),(29,132504104345735),(31,549501283859210310),(32,74357498132406382861107335),(33,227056533823510),(41,9335183037310225408172),(43,80274080735272),(44,72544293960510362747142298),(45,1860114204956344407),(46,7342195972097846722568),(47,9195020328),(48,118209446797447),(50,84121834528808),(51,10268852361),(52,9195003944),(53,84122371432488),(54,999893686014886030),(55,76473413554718501531771040),(56,10268778536),(57,17115778049931800012599025409225596948),(61,1062970472298815621),(62,8892321549808993599661),(63,9224371956932157210771),(65,6491064339237534456891779808641030),(68,188022595969046),(70,14648255073428378271748),(71,125906698272808),(72,33853944789819433645621292),(73,8892402627244522250385),(74,7010514933820064710800),(75,1139537709519003701),(76,1139531663681945745),(77,4501514521223411400766),(78,14094074003),(79,7674638247921714266245),(80,8782538393676266190182704407060498),(85,12544200348019135275027),(86,139104395894977),(87,15504023604),(88,154487894016032),(89,42041622570028061879128613745262207116),(90,125905154768936),(91,1135039062929604649),(92,2398355985748044677140),(93,14429610036),(97,125904350126132),(99,102770058244427991996243973),(101,72846082495364879508185223),(102,216057927393298),(103,12953264180),(104,10000425012),(105,8560118003803140194344),(106,210014103380027),(107,132506520756388),(108,10268876852),(109,12544222867120810532889),(110,135254225657908),(111,10000310324),(112,15090877839912856789024),(113,14295408692),(114,436896998315261972),(115,2398355985748044546068),(119,18135842811238431282331656),(121,932349587209011350),(122,990895282853142580),(124,1265632997030903828),(128,14429642884),(131,3726535069304258691113),(132,58487999431120635700117042736148922374),(133,1032472521240347729596321701894),(134,132506654990502),(135,26296350424615403810635796),(140,1085480223091335304),(143,127006345150599),(146,1585320400987529248),(147,37782990538505032326094884),(148,140750441873553),(149,4169401057656674099225),(151,55617155432282650738958397),(152,15385147566805177770004),(153,9076725928603413561488),(154,563009333559517216),(155,14094753692918695297071),(160,29318849481633906582274068),(161,37783101291041913840508953),(162,623994626140793147029368316089),(163,911231467481404650877782196265),(164,188573828309030),(165,106114751766568),(167,97318390079528),(169,95118829854760),(171,15053101672080754704428),(182,95118829191208),(185,1013423728363749521),(192,106114751782952),(193,932333093527847048),(196,122057334636689),(200,621520257551538293696441786516),(202,106114751537192),(203,132504104607784),(204,1108018014988288207),(205,90718635196456),(206,132506789404712),(207,15638257704),(208,12953526312),(209,125905692565556),(210,132503030603816),(211,125905155432500),(212,774709854475821097),(213,1026915284114505769),(214,1026911433608568873),(215,1026915284114505781),(217,132503030849576),(221,8892375605646690926742),(222,12416393256),(223,11745419304),(224,12415565864),(225,15503515688),(226,11208286248),(227,6789194543930004275240),(228,132506252222648),(231,8560118009300832550952),(232,1035923583015108649),(233,864792843481686057),(234,563012082741321769),(235,8855234388183684874281),(236,8855301943827497320489),(242,31133160660864922755940356),(243,72846340790327503301443624),(244,227056735281190),(245,1044962122311188520),(246,111234309995293603084910637),(247,7121271971552024690848),(248,140754468642868),(249,869299192828444712),(250,1040437629546577960),(251,990909030103818292),(252,968380034569207848),(259,216057927548972),(262,125907034955828),(265,1387137825576951828),(266,309519166071345247860969291820),(267,626470506219255790949660500104),(269,11363685274753373151252),(273,210023566737558),(279,138554371768461),(284,108210667235642776568061984),(290,9335137989766462029984),(292,132503634845841),(294,6937193223492309198668934584918098),(295,140750441799833),(297,9445818460806728515759),(298,1860087808757915735),(310,34156213151735781605679149),(314,4169459615997507534880),(316,33852284393686771224117264),(322,123622995624112820179902484),(325,10402971780),(338,2324523968508660645906),(339,1466420),(340,12550823988),(354,103916265316404),(355,10000318516),(357,846777896962129972),(358,846777896961998900),(359,828760198978109492),(360,846774597487591476),(361,846777896022474804),(362,139104060399804),(363,16980295892),(369,104465954029718),(373,34155733486817281222803473),(375,7261357683377394186456379252948996),(377,12416393268),(381,8117495237321145188500),(383,15385134050510213914643),(390,9076883578784057082060),(394,14020088513050473570349),(395,14906410425564845744160),(404,1761364),(405,138001461330070),(406,4575067281746565644332),(407,8449455563653923258420),(410,12685107252),(411,1139543212245663908),(412,16980091054),(415,15238595925285077114912),(417,1139543211641413805),(419,12684992564),(420,103366921118213631908626508),(421,16980090932),(427,140752589643984),(428,9076883578784258318534),(431,12953575596),(437,950343644082241588),(438,11806479192865823432752),(446,12987016787981905371153),(447,15101321420),(449,279807698323486957053413761044),(463,122060220498065),(471,11363433067675876794373),(473,831924723608170158330090889241),(474,119861197504711),(475,210014305050715),(478,118210855846020),(480,1085494518219399313),(483,14905478154053432549408),(484,1842001386330562566),(485,4058576464279895277585),(494,881497936505247464562423439365),(495,224306412503116),(497,25636610095),(501,14021110831815758454861),(503,4132561619850535206916),(506,107598382906348208862437427),(507,25692699239116721896062996),(508,1130524467044843668),(511,8707894648065815584913),(522,104465953792135),(533,14906410399176231059488),(536,14094924862143349973015),(539,140750441906329),(542,1540287703248216071),(551,118205889388637),(554,188022327025683),(557,16980336855),(558,118210453504178),(559,1153054011127603376),(562,2072801),(563,127005942448278),(566,8892267488468502978696),(574,8892375604550803234868),(575,15237506057473787895815),(583,10920981420936351916049),(586,391830761445163027),(587,1387141674538803220),(590,15238051037564222758934),(600,3542193746401240399948),(601,1567320846489067604),(602,3209972179399069605907),(603,3800421114893884923911),(604,118210252128422),(605,11806479192864682352657),(607,2398261396959851085841),(610,122060220670106),(617,14967038156),(626,1040432680939077695),(627,16979796020),(631,218259904036963),(634,986405429000274068),(635,762601591975086493424551100422),(636,34156213174253781957345348),(640,1020100375804530819952653279273),(642,15384998935372755279892),(645,1265564827444174880),(650,8117526762517664243845),(652,15385071001762416369684),(653,1744992),(655,4575211414528975315022),(658,945889562248446120852344987710),(661,10330559516384881221654),(666,227057540669543),(669,8892375605099149762725),(676,309515538777373061912037949457),(678,15503335559),(680,8191286718314249896081),(688,132506655170765),(689,990909028627644563),(690,15348082927576656674823),(692,563009331411771440),(696,13208377720165357707305),(699,10330613552982870097937),(703,135802438254779),(706,77380144830941916288123055),(709,267425577478387965482737369108),(713,8449478081654073696308),(714,96725429056282854917668884),(715,7464206541237490789713134821441580),(716,13023815693936053395461),(717,279807999890746490664421638197),(718,959382182504931380),(720,8892109854234201129096),(721,76473413590753348012212412),(727,277332119812184743360990658604),(729,846777896961876020),(731,14295769140),(736,4169401032363879858193),(738,1927607717301207090),(756,14942254559603240132629),(770,3449189),(771,101166680678452),(772,15053106167432971141196),(773,15975317252734615625745),(774,139103590523025),(776,13577312605488041173069),(778,127006344945716),(787,11806208974137992618001),(790,10330469437794794242065),(796,118210453455014),(797,8191210147224979947652),(799,218254266122244),(800,1824004580007124998),(802,222652312633348),(803,3318039),(804,224851335888900),(805,968375086095712308),(806,15385147558008749203476),(807,4612122914324513988633),(808,235851754471456),(809,3547445),(812,3318025),(814,11806353092076122742801),(816,213858904293420),(817,213861052039244),(819,108211847827263496127111200),(821,387322213545590788),(822,1715933587817988144),(823,3350807),(826,3449113),(828,3514649),(829,3547417),(832,14832804046),(833,3318043),(835,3252517),(836,2140029502325107515398),(838,3252519),(839,8892253977669620867212),(844,3481897),(846,3547433),(847,216060075294796),(848,220458121805900),(849,217707194990636),(851,224854020571180),(852,222657145061452),(853,9445602264932790157472),(855,15237560094622271291418),(857,1873533183275270176),(858,31131979875570177766735876),(861,140753663172792),(862,1945623765011046432),(863,37782658519626953905217568),(873,16175022289),(875,3547457),(876,3219805),(878,3252549),(882,37783433323410446352719904),(884,1878068121400131634),(885,12581165902558564524052),(886,217709342736460),(887,3318097),(888,562985690703667232),(889,37783433354950489970221076),(890,20737663086),(892,107605761626495690282967060),(893,1445708812538994720),(895,869292044929081486),(897,8892267487368991350926),(898,76473450290568017609179296),(902,1711436585461653596),(903,115456548132131862401613840),(904,1720571877821046854),(907,13758505095),(908,117108995465268),(909,762589200042650530363560067078),(910,160951247312184444520258150406),(912,12953559092),(913,10268893316),(916,1107989974287040564),(919,4612194980714644938793),(921,68726725001276),(923,3416421),(925,3481957),(926,37783027504065619404734508),(928,33249260523574189116170278),(929,11363577191111498047513),(930,3449191),(931,14227767320),(936,4612172442924828983328),(937,33854018585810625662386222),(942,34156213174254881468710950),(943,3481969),(945,202866405638224),(947,1860053722890649650),(949,2474733778738700182514503564754985),(950,34156139337704901708029969),(952,563003285842657312),(953,1040437629144154287),(957,210014908588079),(963,106115221471367),(971,210469453936931386624741416977),(983,1540287703248683087),(984,1139548160517644476),(987,33854018585804027585839148),(988,25636610110),(989,188022327517206),(990,4612122903329531928601),(991,1531277205459083284),(993,63140865403075486146672815893079564334),(994,12685000756),(995,3210048738393241862152),(996,19647332230744382502076436),(998,3383639),(999,3416445),(1000,9335178527112722612397),(1003,4612235513113774497824),(1004,1071984270166614182),(1005,1720443784716410942),(1007,563012082741321788),(1008,828760199582089268),(1009,1107986673470439476),(1010,3383679),(1012,1253460),(1014,1107991623957135412),(1016,563012083210911792),(1017,869298093987987508),(1018,10805313600),(1019,959367887646474292),(1020,125906430828596),(1021,1031425481684066356),(1023,101166076821556),(1024,549499634189041696),(1026,549474892828344352),(1027,1112492474402897972),(1028,3136320334185749331972),(1031,3416405),(1035,3514721),(1037,1112492474402766900),(1038,25636610158),(1039,3449173),(1042,210015110414398),(1043,3137857),(1044,37783101291024319976439840),(1046,139102516609076),(1048,1044961022799028276),(1050,520014602449230011706042340917509599363125),(1052,84122639433780),(1053,11363464594522804396052),(1054,3320765255823988736044),(1058,1711436584052031547),(1060,53198639660733192204984401),(1063,210014305050686),(1065,3416373),(1066,8322211925),(1069,1253462),(1070,30528992889958886600376340),(1071,132506520928461),(1075,495431697299800096),(1077,3514709),(1079,3383655),(1080,25636331582),(1083,15384967400829514850324),(1084,14020088513050473963580),(1085,508967236401610800),(1090,169882936025191),(1092,1607853794636169276),(1094,208915598639164),(1097,1715907196182986784),(1098,1531274456545517588),(1099,2629929),(1102,3449175),(1103,4501514517373711433798),(1109,4612235510914415558688),(1110,3689754181594427990020),(1112,1711436585461653564),(1115,13134545706772720951337),(1116,549492487027671072),(1121,3514711),(1122,4575211414528975290444),(1123,10920927384338698674214),(1124,9076653869361047896214),(1126,13134568224770857803817),(1129,1445724208050831420),(1131,14020088513050473668653),(1137,633901471333153050184327233708),(1139,74357793388417197140197542),(1140,4612100396326712680473),(1141,115456917283210309908570156),(1145,1950085029682266120),(1149,37783433354950489835978772),(1150,106115355779217),(1162,11363577184513824161817),(1165,1265558230038773780),(1169,1265559329550417942),(1170,188022327517254),(1173,288265014660677676),(1174,228704928890912),(1175,2629913),(1177,563003285909782560),(1184,3579060207452397240342),(1186,945853788350218387),(1187,1745043),(1190,14020088513050473963612),(1193,12953559214),(1195,549501284194312233),(1198,1837530776884428881),(1199,1139540462862303411),(1204,210014909112423),(1209,4095641104608263618604),(1222,12953526324),(1229,1108016912322150575),(1230,1612349146651205670),(1231,1040435979876712623),(1235,72846082459336082153635976),(1236,8117414159882596286597),(1237,79169199677481),(1239,139101174472878),(1241,1130533264211607716),(1246,11806425149670160670752),(1247,2398355975300804935697),(1249,106115355779088),(1250,936845490254913669),(1255,563003285909766176),(1270,1585335794821406752),(1273,3099395315889445421062),(1275,10330559509787811454981),(1276,1459212464192790532),(1277,901309813685691789857815560200),(1281,132504104681649),(1283,3579028655863706583048),(1285,130857387729111),(1287,3099287204209620992004),(1290,1265537886321950728),(1292,14094897793815267631136),(1296,8892262985418631422092),(1298,1139515171947372722),(1301,1564844),(1302,114361021644945),(1304,4612194981816639914016),(1305,8892267488468502978700),(1306,208919893876828),(1308,1139540462862188716),(1310,16980353230),(1312,108211847827261846859669536),(1313,11806208974138261053457),(1319,3579082729299630096406),(1323,990912328840544404),(1329,549501284194771024),(1333,1603340847884836900),(1334,4612194980714980483113),(1342,36875853429412795251048468),(1344,1585329197751148561),(1349,495449290693918752),(1351,8892253978219376681096),(1359,14020088513049064382509),(1360,79171347030041),(1364,1040435979876712614),(1366,563009333559468064),(1369,563010433071095840),(1373,7121298999747529801873),(1378,210015110439015),(1383,137451705696443),(1385,139104395829441),(1387,9194242064),(1388,80273543823400),(1390,1837521980522930254),(1393,10920936384940078211079),(1394,11363649242107862130708),(1395,154487222870038),(1396,3210116292387652419604),(1398,693271812246240726328182636550),(1405,1657386790648406055),(1408,25636487259),(1412,11363577188362718978073),(1414,1022438075987951764),(1415,193520556679200),(1419,15054128484548182917152),(1426,8892402627796626940069),(1436,1022421581635739802),(1439,1860055373164896318),(1442,37783101318059662709833774),(1446,13577366650333441073200),(1451,1842007985816510510),(1452,990895282853200005),(1453,31131795439656287464644612),(1454,4612122914324849532953),(1458,11806353092076257017881),(1466,11363649245956354228265),(1467,37783101291024319976538160),(1469,97926090784100854744162325),(1472,841827035181132523794230984708),(1474,1842020078028251140),(1480,222105711403052),(1483,4575080794195117850668),(1485,1612345298024652847),(1486,240187571441019947888413081617),(1488,10330568516986596392967),(1490,1012738319093439253095324467204),(1492,15237452008780970213426),(1493,14094852772111974023247),(1500,14020088513049668362285),(1506,30226355566146061338861572),(1513,11363649248705133256724),(1515,11658900736126696767535),(1517,1711436585125814331),(1522,11363487112520941248532),(1526,25636085819),(1528,1783487578738401321),(1529,1783494178157273166),(1534,104465954029703),(1542,7231862348606625349765),(1545,1878099459092267090),(1546,1603338098971279396),(1548,10330320810210796642311),(1556,11806425149670295044143),(1559,4612122915425703395350),(1560,15827743312241110491157),(1568,1237124),(1569,15101305038),(1574,4612122915425703436341),(1580,7121298997547969659040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695507 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ee0cb81a10719 0x7f60ad84bb0855 0x1d40d2817b134d 0x5ee0d081e680eb) (w 0xd7a038c071039d 0x6840698aa902a6 0x134c1e2848082a7 0x143c284839d0b92)) (q (w 0x79e28783a50202 0xa8c015800f0cd5 0x14ac16082bd022e 0x5418c834b0192) (w 0x162a00ac6530cf6 0x1bac23485c30b7e 0x1d2438841ff830e 0x2040e842038f1e))) (q (q (w 0x71462082e28417 0x6fc03b81ee843b 0x71e0ca81c7014a 0xba41a785d70a49) (w 0x70c24e80e905c6 0x7be3f287cd0bbe 0x89605f82a3057d 0x6bc10782ad02a5)) (q (w 0x73c069814b0302 0x1ffa0a9c19f0386 0x6740e740b5816a 0x8f446341af8386) (w 0x125a115c25d169a 0xfc40484231863e 0xa8c5ad82ee846b 0x152c25385f914fa)))) (q (q (q (w 0x1cec4358a6b08d2 0x1ac435b86b910de 0x21741608393072a 0x215422684ed030e) (w 0xec44918ba0847b 0x63427d423f81da 0xc9c2a588890a96 0x4c0e2817a831b)) (q (w 0x5f4355405f80be 0x82e042820a82fb 0x7040e281050c95 0x8601083de820b) (w 0xf92120c4931751 0x2440984243810e 0xe9460640918462 0x129c2fd8596848f))) (q (q (w 0x9960ca8aba84b7 0x292133c2a90595 0x53e0b38077029e 0x9a606f89a905a1) (w 0xcba003c347000d 0x18c1234273858e 0x1c841394063834e 0x9ce18f8844848f)) (q (w 0xd7a13dc07b0351 0x71c13280a50452 0x90c05141c7832a 0x694114c167151e) (w 0x8a421a83e48487 0x1f213ec1a5151e 0x6540fc427f8722 0xa1e5f68b088507))))) (q (q (q (q (w 0xf9204ac1230129 0x53426a812d0d1e 0xd341b18085073e 0x116c0b381030672) (w 0x1c0c26a806c825b 0x59c0818435010e 0xf9409180f280db 0xd1422d8ad30e0a)) (q (w 0xa843e4428982d2 0x9d62b98274851b 0x2a2c433841d0041 0x128c14680e70b36) (w 0xa4e0af80c90952 0x1874354853d04e9 0x1cc436b8015062e 0x1e9a13ac15f09c2))) (q (q (w 0x214c2698bd30c1a 0xc5c10886cf073e 0x1094354883d0f2a 0xd4c31b8275083a) (w 0xd94250829306a2 0x12a4251827589b2 0x1e62149c15f0192 0x1eac1498295890e)) (q (w 0xa5e00b88ac8527 0xa6e36b86530b29 0x1e54035845b04f9 0x57c3cc815902c2) (w 0xb045e9829680d7 0x1e520b0c85310ee 0x95c114cad70452 0x58436783731486)))) (q (q (q (w 0x128c56e883d16ae 0x9f636980c90952 0x1d2c3c88a191481 0x53c0dd42978e62) (w 0x107c0e18ad70f2a 0x1cc414b84e10f52 0x29c00441bb8026 0x12e432380f1038a)) (q (w 0x14ac4af8b910056 0x19ec00a829b022e 0xf942ac807b0376 0x116c369827d0802) (w 0xd3c1a883530206 0x1ac14a80c908ee 0x1aca00ac2930942 0x2b7441e8b5702c2))) (q (q (w 0x9f614684a90946 0x16c420f856b1515 0x1b5c1b8825704ee 0x1b4c1f281bb0ab2) (w 0x1ac2c6810308b6 0x81c35684010026 0xa3413e80e70642 0x1ac14a80c9002a)) (q (w 0x97c11441bb8526 0x1ea103c6d304ae 0xf5c1da83bd0ab2 0x2024053846b0722) (w 0x11c01580c701e2 0x214c4078675022e 0x2d940a086cf0da2 0x11dc22d86d3040e)))))) (q (q (q (q (q (w 0x19bc064801300d6 0xa5425484a115ba 0x219c22d8206814f 0x540dd80a70afa) (w 0x1e5200ac29300d6 0x1ae3698ad70486 0x1eb200ac0150651 0x5600a80a7889e)) (q (w 0x9ea0a0ca2b1191 0x6b405941bb80fa 0x1eb2059c3391472 0x128c0af844f04ea) (w 0x120c3d080c90952 0x28cc05941ad8f56 0xf942ac807900f6 0x12fc3ca81670782))) (q (q (w 0x1b4c1b284f3030e 0xd641f240b388b6 0x116c05987a70ac2 0x32426c83bb0bba) (w 0x1ec145813a8167 0xf942ac80790e2e 0x1ee223845b02ce 0xc8450383531739)) (q (w 0x1e5c02889bf020e 0x61c064815f04de 0x6b405987a8820f 0x113c3d684830f42) (w 0x1ea059c4a1002a 0x1cc3ca831900da 0x1ce0648187020e 0x41e1ce81bb01ad)))) (q (q (q (w 0xa1c5f289730019 0x1b3436787e510a6 0xf942008add01c2 0x1cc3d38553020e) (w 0x1b4c064815f0942 0x2cc25184a908b6 0x113c3d684830f42 0x3614a81ad002a)) (q (w 0x189a00ac47710b5 0x1e92039c62d125e 0x912006c00d090a 0x2ce1a1816906be) (w 0x20ea04dc56d0135 0x84c33640e1864e 0x18ea083c547062a 0x83a0d6c35f09a6))) (q (q (w 0x1f4200fc085003e 0xab40df820f135e 0x40c22e82e30ba6 0x1e7c25081a106ba) (w 0x16430d41bb801a 0x7a02cc5f10246 0x6545168849029e 0x106c212879515ae)) (q (w 0x1dc0d6401f82d2 0x14ac21887a8832b 0x19ec43787e502a6 0x281c3988725008e) (w 0x1eac3d080c909c2 0x5e40e341ad8342 0x106c212879515ae 0x6b60d087ab035a))))) (q (q (q (q (w 0x5640ae82830f29 0x1e7c3d28345035a 0x120c3cc81bb001a 0x134c2a883e4835b) (w 0x5e422d835d0206 0x17043ca860d0377 0x1e643d587a10192 0x48451641c78f4a)) (q (w 0x16403c89c30276 0x1e540bc83450376 0x71c0dd843b00b3 0x1eac0d685c10f2a) (w 0x324006879f0942 0x1e9424187a10f32 0x343cf84a10166 0x1e60b481f8801b))) (q (q (w 0x12143d2800d014d 0x29e2ba8214801b 0x502006c0150019 0x1e4081814b0302) (w 0xba200ac1a10bc2 0xc9c3514079838a 0x1c9c1be40b3863e 0x40558055101e)) (q (w 0xac32c864701e2 0x203c0638b808003 0x418b86cf10a6 0x2c408b852b0056) (w 0x2e02000c0c902be 0xae3938599101e 0x1eac24180010f41 0x543cf800d08ee)))) (q (q (q (w 0x2c2000c7a50f32 0xac26f405582be 0x15429581170092 0x3423b845b00d6) (w 0x2d743d680c902be 0x43cf84830f42 0x600a87a50f32 0x214c407889515c9)) (q (w 0x324282892c802b 0x10ec30680588057 0xbac3ca81bb0996 0x1eac00687a10192) (w 0x43cf84830f4a 0x14fc0ff40558f32 0x282c0e840598f4e 0x21c04085890c72))) (q (q (w 0x23f437f8281055a 0x5e4081835d0716 0x18c4327831900b2 0xbac3ca80550f5a) (w 0x1eac00687a10192 0x43cf84830f4a 0x9440ec40558f32 0x60c0aa80a300ee)) (q (w 0xed4043842f0832 0x1660b383e509a6 0x18743d3853d03fd 0x162040c4cb0c1a) (w 0x3a4023808108b6 0xac29581170632 0x1eb41b286370162 0x324175879516ba))))))) (q (q (q (q (q (q (w 0x343d587a502be 0x1e6424187a10002 0x40c144402b80aa 0x19ec35e405586ba) (w 0x2944e2819480b3 0x11c22382990232 0x15dc08b80e90f2a 0x1640b480c90a56)) (q (w 0x170c1d783ee80b3 0x1f3c234846f0bfa 0x2060648853101e 0x15ac13c82370c49) (w 0x5fc0d4809303b6 0x35c0d881d1008e 0x134c31c80850232 0xd7426282af029a))) (q (q (w 0x1e9c04086950f12 0x17942c68799001a 0x271401d80550f5a 0x28b407e812102d2) (w 0x1e54223879f0532 0x11c38781da8077 0x134c31c81190362 0x1a543c484c5055e)) (q (w 0x48401d8187002a 0x1e542238299145a 0xc7c193805902ba 0x3402a87ad0c9e) (w 0x1e94015858d0002 0x1e6424187a10192 0x28f403d403b8f3e 0x1e54096805580da)))) (q (q (q (w 0x5fc0f3405980e6 0x11a42e1844b122a 0x3240068853101e 0x15dc02a879480db) (w 0x1eb402c83190ce6 0x1b202ac0c916ba 0x543d385330aa6 0x2d743d680c900aa)) (q (w 0x120c3d0803b001a 0x43d287990056 0x552000c487090a 0x1daa006c2dd0416) (w 0x562f284a5095a 0x147c1f883ed09f1 0xd740f9402b918a 0x2244ce80e90362))) (q (q (w 0xedc3c5889d0e8a 0xee00087a30ada 0x1e8c02ac8550055 0x166276856d0002) (w 0x80c2dd88c30f5d 0x162036c3ad007e 0x43d1806d0076 0x1eb416b80030f4e)) (q (w 0x15c45cb403b8002 0x1d7c08581ed0542 0xec439b86e90e8a 0xfc3c4878b0f1a) (w 0xf6c2f58493076e 0x13b4036803b00aa 0x1ea4001856d0f4e 0x1eb442a809705ae))))) (q (q (q (q (w 0xee3cf80010f46 0x1cdc17f83dd0c91 0xec426d895d0cf6 0x13b453187910f12) (w 0x17943d48969007e 0x14fc00087a3094a 0x1c945408ad680ab 0xc0d081ef02a6)) (q (w 0x43d1812b0f42 0x1e8400187a700aa 0x1eac00087a30256 0x1f943af883480ab) (w 0x19cc33886770f9e 0x6e428b40598bca 0x1f0c3bb886f08fe 0x2cfa039c6ed0d1a))) (q (q (w 0x165c3ae87590476 0x1cc102820104c6 0x129c257856d0bca 0x8c4083883c80f7) (w 0x2063e187830ca6 0xb040b1826304b5 0x22b40178017022e 0x8c42358455107a)) (q (w 0x1bf43ac889d062a 0x1e2c3bb86710d62 0x1794562889f04aa 0x1a84342844d0192) (w 0x1e8425784a70342 0x1e8c27985f7004e 0x1f6a017c79f0002 0x194c3f2823106aa)))) (q (q (q (w 0x17943e187830eee 0x227a042c6a10d8e 0x11340178087875a 0x43d180270f42) (w 0x13e2017c5e50bee 0x26a049c3ed07d2 0x1e542138265069e 0x8cc4a9807b0342)) (q (w 0x12c437b80c90102 0x179400087a30d3e 0x15b429f84ed0126 0x17941d6803e80f7) (w 0x1cdc1fa86e88103 0x124c1db87df0f12 0x14fc276808100f6 0x43d1802f0f4e))) (q (q (w 0x1c2a017c5e50f3e 0xd241ad899f1826 0x6840e185df11ce 0x67c2f286ed09de) (w 0x11343d484f109e6 0x1e8c2fb80270f42 0xeac0f5407b8002 0x20743c5889d08f2)) (q (w 0x1134257807b0ae6 0x1e8c01384f10f42 0x67c3d585f70002 0xd74554407b8f52) (w 0x54c0348ad9055e 0x1ec040c1a10386 0x1e7c02a802f0f52 0x1ee3cc87ab0076)))))) (q (q (q (q (q (w 0x129c3d080030101 0x15401787a900f6 0x1eac01d879f0f32 0x1d9402888f2805f) (w 0x6d4142859702c6 0x164102820104ba 0x1a8434283df010a 0x22b40c2848e80ab)) (q (w 0x21ac142846b02c6 0x1adc35c86990cf2 0x1a141ef844d0192 0x61431f40598d42) (w 0x16415e82c10546 0x8fc09580550bf6 0x129c376844d0192 0x1e842268087095e))) (q (q (w 0x43d184f3004e 0x1ea405b85e50bee 0x7202ac7ab0bee 0x1e3c11880e107c6) (w 0xd2438988c30ca6 0x1e8c22680c90a22 0x1e8425384af0002 0x93202cc5f7004e)) (q (w 0x20743c5889d0bbe 0x113402c84010ae6 0x9c29484f10f42 0x1eac2fb80010f46) (w 0xc9c00a851a80b3 0x5629f872f063e 0x29c00e825d0705 0x14fc00a87a10192)))) (q (q (q (w 0x563978327063e 0x14642808b7b1199 0x1e243f286db0e6e 0x15cc4ab881d0cc2) (w 0xc7c193801507b2 0x1643d3853f0e5e 0xec2f2802f00aa 0x24a00ac7ab0f32)) (q (w 0x1b6437b402f87e2 0x2d940ad84270966 0xd4c130823915f6 0x1d7c150899d0d12) (w 0xec436b86e90e8a 0x1e443c4878b0f1a 0x17ac24983b7007e 0xbc13688550056))) (q (q (w 0x78a01dc56d09da 0x1a7439b82ff0022 0x1d043c88789036e 0x9c40c385eb076e) (w 0x13b4036803b0056 0x1ea42b680030f4e 0x1eb442a809705ae 0xae3cc80010f46)) (q (w 0x13b41db802f00e5 0x43d187a90ada 0x1ddc3f2853f0bca 0x70c02d402f9162) (w 0x4dc017803b833e 0x1e0c3bb86d70fca 0x9c3d38a6d1162 0x43d183230bee))))) (q (q (q (q (w 0x62c3858ba4805f 0xa8c5bb8b9102c2 0x1d0c15e82c10042 0x11340648323110a) (w 0xd2202ac3df0d52 0x113406481310e16 0x1e643d080010f46 0x1ee4413836c80b3)) (q (w 0x2e4453e82a10042 0x16429f854709de 0x129c5f986a900aa 0x1e84064844d095e) (w 0x1e8c19185e5005e 0x5401587990002 0x5c5e2402f8f56 0x3243dd88770582))) (q (q (w 0x21e43d380270f42 0x1e243c587cf113a 0xf642b986f5103a 0x17dc19185e5005e) (w 0x1eac3cc80150056 0xaf200ac0010f46 0x524358843d0792 0xd540d0823b04aa)) (q (w 0x25a442785bd0bda 0x5e00087a30f3e 0xf2431f818f0581 0x194c44e843d08aa) (w 0x2e6a015c7910f16 0x2dd41aa86b110de 0x213c00b85bd0bda 0x43d1802b12d2)))) (q (q (q (w 0x2f5c1aa401789da 0x1b042b6884f01aa 0xbe03686a10d8e 0x1e3c40b801f09b9) (w 0x1e7c23287a5005e 0x8ec3a0401f8f5a 0x213c06a835504ba 0x444fd402f8ada)) (q (w 0x2b8c1128a6b09ba 0x1a743298737102e 0xbc3c887890f1e 0x1d3400b801f030e) (w 0x1a8433183df0d8e 0x1b427688550dda 0x1e9416b80030f4e 0x43d187ad08ca))) (q (q (w 0x10843b186108023 0x158c47e8a2c802f 0xd14264806f0836 0x57440b879509ba) (w 0xedc400878f02b2 0x1e943d5856d0bd6 0x5c008800308ca 0x11943d280030f4e)) (q (w 0xb5c00a87990f3e 0x1eb404b87a90ada 0x463d580010f46 0xf7c5c8802b109d) (w 0x1e9c13686ed0d52 0x1e8c2b682d70006 0x57c1d9401f8002 0xc6c01083c710f6)))))))) (q (q (q (q (q (q (q (w 0x1aa400f86f71722 0x1b42b6826d0d3e 0x1e8c16b80030f4e 0x5c28d401f8002) (w 0x1e6400f80030f4e 0x25c3d4856d05ae 0x1eb400a80010f46 0x30a200bc0110f56)) (q (w 0x7e085868906a6 0x132429e84890b45 0x7c18c82b514d6 0x267437483b10542) (w 0x1e9c276826d007e 0x1b5c39b87450006 0xedc3c887890f16 0x5c1ed85eb08a6))) (q (q (w 0x1ea42b6801106ca 0x1eb442a809705ae 0x4600087a30f56 0x5e2fb80270101) (w 0x17dc01387a70e5e 0xe5c36e80b2803f 0x1be4466822b018a 0x18143af801f0102)) (q (w 0x1df43bf869d0ca6 0x1e9c29f894d0f06 0x17dc3cc8463004e 0x13c324401f8bca) (w 0x239c0e18ba103b6 0x1d9c2ef82a3056a 0x8cc3bd84ef0476 0x20f437683df0f72)))) (q (q (q (w 0x14a45d582730c02 0x1f343f2878109e2 0x21ac3d3867b0d3a 0x14fc2a387070dfa) (w 0x32422688fb08d2 0x1e8c3cc801f0f42 0x17943d580150002 0x4200fc7a90022)) (q (w 0x1eac3978017802e 0x442fb80270f4e 0x16fc2b2863e8043 0x13ec1128bf1018a) (w 0x5c0c381470df2 0x9c3d38021063e 0x17dc00087a30f32 0x1e0c32987cf0f52))) (q (q (w 0x1dfc3af877d0c0a 0x1e7c00f85450bfa 0x5400885e50f56 0x1e8406486f2802f) (w 0x1e8c00f8545002e 0x1eac00a87990002 0x5e3cf80110bca 0xc2c1aa80cd0d85)) (q (w 0x1abc22a87b907c6 0x17943bb87cd0fca 0x7e00087a308a6 0x1f943dc83e31255) (w 0x1e6400f86008043 0x7c4a6402b8bca 0x17942fb80270f4e 0x11a401086fc803f))))) (q (q (q (q (w 0xc9c00f87a10192 0x5c229802b063e 0x5400087a30f32 0x1dda00bc7ab0022) (w 0x14d437e401f8a6a 0x1e84064844d08d2 0x7c38687a7004e 0x4400b85f70f32)) (q (w 0x1eac00087a3002a 0x1e9c536803a802f 0x17dc00087a3004e 0x9c00f87a8804f) (w 0x22343bb88e90f42 0x5400880170646 0x3162008c7ab0f32 0x3cc099401582d2))) (q (q (w 0xd7414c8a030246 0x111c516401782d2 0xae0ae8c18804f 0x5ea017c2990709) (w 0x5400481bf00d2 0x65c009835d128e 0x1e7c008805f0342 0x5a451a8384802b)) (q (w 0x12ac06d886b0f02 0x68400a87a110aa 0x1e6400087a3032e 0x563cf835d0022) (w 0x49c5c2857907bd 0x1f5c3b881e50f8e 0x17940c3815d00a2 0x9e01387948077)))) (q (q (q (w 0x3bc338831f0041 0xfe028815d0aee 0x1ad40ef80210d25 0xfc062803b063e) (w 0x61c0ae8051096a 0xee27685e5031a 0x1e5422382991459 0x2b44a387ad0076)) (q (w 0x443cc80230f4e 0x43d187a90f3e 0xfac4b9403b802a 0x135c2f2881d0922) (w 0x310409080f302a2 0xa640b889c5145a 0x3841188795088e 0x1f9439387810aee))) (q (q (w 0x203c435867b0ca6 0x215406d87070dfa 0x5401d87a10192 0x1e7c1ae80110f52) (w 0x43d1879909b2 0x6bc0348c40802b 0xd740cb81a103ea 0x6643408b588077)) (q (w 0x5c0918b391882 0x1aec0a2838b1406 0x5a42ef852d06ba 0xc9c010403f8046) (w 0x3bc3388021863e 0x57402881870aee 0x160c17d820e80ab 0x48c11785b10b02)))))) (q (q (q (q (q (w 0x13d409c813d0da6 0x1dca02cc0230a5a 0x254c2c181cd0fb2 0xc9c3db405f86f6) (w 0x24cc4008401063e 0x1642508681139e 0x16340ae8055017a 0x1e9c01d81690a22)) (q (w 0x179401f805f0046 0x1e8c3cc80970f5a 0x1e7c00a852d0002 0x444a380270022) (w 0x574028805c80ab 0x48c59c851d01d2 0x280c2d280170f2a 0xfc02f80550532))) (q (q (w 0x25c29685df06ba 0xec00087a30f32 0xee008879f002a 0x36c32780210df9) (w 0x25c3d6803b0f42 0x1e6400087a3002a 0x117c12983e4802b 0xc6411e87a70a66)) (q (w 0x43d1838b02fa 0x3e45ac40218c5e 0x5c0748c410226 0x1e54091857f00a2) (w 0x8414c8a0306f2 0x7ec22181c906ae 0x1134064835d0c5e 0x1e8c00884890f42)))) (q (q (q (w 0x5f2010c7990002 0x310a01dc62f0b0a 0x310416e8b59021a 0x280c00b83790246) (w 0x14b42ef81c90076 0x1fd422180210f52 0x441ae80150f4a 0xf8c3a940158f3e)) (q (w 0x19c428587e50086 0x861b08ace802f 0x1b542ca84f70469 0x19e4429864d0262) (w 0xee19181170ce6 0x3ec620805700e9 0xf8c0c38090807f 0x1f9407082c107e2))) (q (q (w 0x19c4429864d0262 0x622021c3230ce6 0x12b42a44055899a 0x15e02483c907be) (w 0xa4462849100d5 0x2c3c26f833f0106 0x205c367811709c2 0x1ac435c88530cf2)) (q (w 0x39c076835309ee 0x8c3d38855021e 0x57c24a801105ae 0x1e8c3d68799002a) (w 0x55c27d40598002 0x2c0415a857b16ae 0x1cc426f88c50482 0x19c433d87370fca))))) (q (q (q (q (w 0x45c20f84230ce6 0x57c2768855140e 0x694516405d8642 0x17420d879500bf) (w 0x8c3d3858d140e 0x251c02c815f0022 0x1eb404b87a905ae 0x1e6400a80010f46)) (q (w 0x21c438e806a80bb 0x2c3c26f88c50922 0x1f343f28731087a 0x2154338867b0a16) (w 0x15ec1e5406982be 0x18fc32286a31722 0x111c02f406d809a 0x3b4036879500bf))) (q (q (w 0x4402e80690222 0xc6c190815f092a 0x1ea416b894700b2 0x43d187ad012e) (w 0x8202ec799002a 0x28b462082490446 0x1e4422381670a2a 0x61c25f80a10f2a)) (q (w 0xc644a3805d03a6 0x1ea4264836500b2 0x4416b80230f4e 0x1e6400a815f092a) (w 0x43d187ad012e 0x43d682d70a36 0xcfc5dc85ae8043 0x1f9440b8783103a)))) (q (q (q (w 0x13dc35886b90ca6 0x17941a983510fae 0x3b43b8858d0f7a 0x1e8c191815f021e) (w 0x1e8401187a70002 0x1e64010801516ba 0x214c10d40598022 0x7f413586cf0ea2)) (q (w 0x13431f86450d46 0x53c02a404d8646 0x1563ca844300d6 0x744351821108cd) (w 0x13c17180cb0c7e 0x1e54236805503a6 0x3b401d8047009a 0x1634087849501d2))) (q (q (w 0x1e8c008844306ca 0x1643d2816b0002 0x39c1a88353069e 0x5401083230f32) (w 0x2b5c01f80548077 0x194c27b403f8f2a 0x2e43d3879104b2 0x8b411389b30446)) (q (w 0x54409d807f069e 0x28841e8812100fa 0x1dc14885a1145a 0x2e8422183230312) (w 0x23a4250858d0086 0x74c0b584890f42 0x56c3ca8365007e 0x43d180110076))))))) (q (q (q (q (q (q (w 0x543cc80590f4a 0x15541ff404d8042 0xfdc13f846680ab 0x1e9c11e81870f52) (w 0x1284026837f00aa 0x12243d0844d11d2 0x74c3ca84430646 0x56c00087a3007e)) (q (w 0x1e9401087990076 0x541b2801100b2 0x194c070871a809b 0x2e43dd83530e26) (w 0x28b424482570f42 0x2e8402680e901f6 0xc8c2c6803f0086 0x4402c87a50886))) (q (q (w 0x1e5401080010f46 0x543cc803b02b6 0xf240448b168043 0x142c1d887cd0e62) (w 0x4543e386710cf6 0x1c4c36b80288077 0x112c1d5847b1282 0xa6023847507ae)) (q (w 0x13d200cc3b90031 0x11409f808b0672 0x641f28037078a 0xe8c0048c41038a) (w 0x1aa00cc9470736 0x11d422b86d30052 0x2f401d80470032 0x3243d084c902be)))) (q (q (q (w 0x1e8c04b87a90042 0x4c3cc80150002 0x290c5c840298022 0xadc60a403786de) (w 0x137c08489f90482 0x1bec39b881709c2 0x32436686cf0daa 0x1b8407684ed017e)) (q (w 0x9a01fc0c5170a 0xfc1b9803704ae 0x31401480ed0c8a 0x4401187a7017e) (w 0x25c3d4894702be 0x1e8400a80010f46 0x9e3cc80210192 0x115c035804900d9))) (q (q (w 0x1324023801908ea 0x26412f87948033 0x1a8c5c8823316ca 0x3b401f863f0c8a) (w 0xc8418d80190076 0x2fc06280bd004e 0x57c00880230f4e 0x8406487a10992)) (q (w 0x43d180970f52 0x22da00cc799002a 0x1cfc21e8b0f13e6 0x61c05087130e62) (w 0x640af80bf0192 0x8c3d380970f52 0x4401080c90f42 0x543cc80010f46))))) (q (q (q (q (w 0x191436681fc8033 0x5c0e1802b00b6 0x15a00bc15f0f52 0x79401d8941083e) (w 0x2fc062858d002e 0x17943eb83230ee2 0x540af80010f46 0x3243d080230f4e)) (q (w 0x643d687990042 0x7f200bc0110026 0x2e1432283df0df6 0x17c3ca801701da) (w 0x1f5c3b880bf018a 0x8c3d3815f0bca 0x1eb419189470022 0x43d180150032))) (q (q (w 0x1e6401080c90f42 0x1914285802c802f 0x5c3728b91107a 0x1dc43eb835306a2) (w 0x1eb419185e50f7a 0x31400a815f0032 0x1e8401187a7017e 0x443cc80210192)) (q (w 0x1e8428d80010f46 0x463cc80210192 0x1eb416b80158916 0x93c4a940178002) (w 0x30bc3f44019886e 0x5c00880010f46 0x8e25587e88043 0x1e843df80351249)))) (q (q (q (w 0x1df43e6881f002a 0x179401186010eee 0x4400087a3002e 0x25450140158042) (w 0x3dc17183850532 0x62010c17706ba 0x443cf84d90c62 0x8200bc0170bee)) (q (w 0x5400b831905ee 0x215200ac0110f3e 0x43d187e9189a 0x42000c0150022) (w 0x600087a5091a 0x179422680870039 0x5625686088023 0x179c35784550239))) (q (q (w 0x18fa00bc7cd08a6 0xd2c3d8401981d6 0x40f840218002 0xcdc2ea81e68047) (w 0xcd413340278aa6 0xa942e240298002 0x30c4192851306a6 0xe44998ab30182)) (q (w 0x57c2f280e5139e 0x18a015c001089a 0x439040358002 0xe60008346806f) (w 0xb3a01dc0010595 0x4303403f8002 0x11600087288087 0x2632023c0010599)))))) (q (q (q (q (q (w 0x416840498002 0x15600082d2809b 0xa9a02bc00101c5 0x415440598002) (w 0x176000819280b7 0x69a02fc0010345 0x416240638002 0x1ae000834a80d3)) (q (w 0x1f12036c0011071 0x43f0406f8002 0x1d600080ba80e7 0xa9203bc0010fd9) (w 0x4196407b8002 0x1fe00087f280fb 0xc2040c001141d 0x43fb40318002))) (q (q (w 0x21600085b28107 0x1fea044c0010ff1 0x4403408b8002 0x24e00080c28123) (w 0x206a04ac00109cd 0x441840978002 0x28600086148137 0x832051c0010b39)) (q (w 0x43f140a58002 0x2b600080dc8157 0x2ba058c00108f9 0x438c40af8002) (w 0x2de000836a8167 0xb1a05cc00103ed 0x42db40bb8002 0x306000882c817f)))) (q (q (q (w 0x164a061c00101a1 0x417940c58002 0x32600080d8818f 0x33a065c00101bd) (w 0x40cd40cd8002 0x34600080f4819f 0x702002c0010009 0x40b640d58002)) (q (w 0x23e000808e81b3 0x41205ac0010169 0x412340db8002 0x1e000800681bb) (w 0x22000c00104d1 0x172c0648723128a 0xb5c3d640df8b9a 0x38e068800881c3))) (q (q (w 0x1e44320867b0c59 0x17f45a283b7096e 0x7c46b8b91003a 0x56c414835306a2) (w 0x11342f2808704e2 0x151421387f0803b 0xd8c10e40e78bfa 0x164045806f0176)) (q (w 0x23e04780d5016a 0x1e8205ac1430f49 0x285431640e98006 0x14cc01340ef80a2) (w 0x184512820e804f 0x18602c80750012 0x18c51582e700d2 0x164081802700be))))) (q (q (q (q (w 0x9e3d587ad0bc2 0x15b4138800510cd 0x17e04780af0f52 0x1db406580350f29) (w 0x84410f821900c2 0x18604787ad00fa 0x1e62078c1e90d99 0xd3c3d2809500c2)) (q (w 0x1eb402f835106a6 0x3c44de8319004e 0x17c1a784b90362 0x1ea4047800500b2) (w 0x9e2428027015e 0x12ac2f280051171 0x17e3d280e9004e 0x179400283671155))) (q (q (w 0x3a401384ab00be 0x194434d40618f4a 0x784007805c81e3 0x1a8c34380f103ba) (w 0x2a7a007c08f09e6 0x18400783251126 0xd4c1a884b90362 0x1e94255805f069e)) (q (w 0x1794074800500b2 0x1a007c485004e 0x132013c059017a 0x11a02ec0630196) (w 0x1e8a02fc0bd0632 0xc3a3400f801e 0x12ac02f88aa80c3 0x21542f2805901ca)))) (q (q (q (w 0x105406f80aa80bf 0x324039811b1456 0x17c3d2872302de 0x31c049800500b2) (w 0x18600780610f32 0x1ea43d284ab0055 0x3a442a8061015e 0x5ac31d4093801e)) (q (w 0x2c41bf863a8157 0xb6c16f809b10be 0x26e299816b0b92 0x5cc5168c4301a1) (w 0x5ac12b826f0f2a 0x130402080e28163 0x1060b58059073a 0x2ac3ca802701dd))) (q (q (w 0x2bc020837f001a 0x16417681b102d6 0x172006c08f0162 0xa44516404180b2) (w 0x1c4df80c30f2a 0x1641a78a2b004e 0x1040064007811e 0x92c1bf8154801b)) (q (w 0x34034806f01ae 0x14cc0b5805905da 0x189a006c09b0886 0x1e5418c853d11a6) (w 0x32c01a80410a1e 0x346208063074a 0x23c2998443000e 0xcc42f837e801b))))))))) (q (q (q (q (q (q (w 0x22c0448c410156 0x164221800d000e 0x215404987ab0bca 0x1e03080e9001e) (w 0x3642a84ab1461 0x74043801101cd 0x235c5c886ef00c2 0x20a41a98351003e)) (q (w 0x142b685e5001a 0x1ea442a844d04e2 0x1c057800f01d2 0x3343cf4007811e) (w 0x402006c0070f32 0x1242f080770116 0x1643cf87a3014a 0x1c3cf400f800e))) (q (q (w 0x1e5401b802e800f 0x1e9402f815902ba 0x294007800d0392 0xc3d080070092) (w 0xf437f81d68023 0xe143c380ff0396 0x294047803701ba 0x5d40248059018a)) (q (w 0x38400887ab016a 0x3400187a108ee 0x1c00780af0f52 0x1e04281aa8007) (w 0xa2006c0cf007d 0x1e001805b000e 0xb9c00480431455 0x178402c810300ea)))) (q (q (q (w 0x1e62007c0db01aa 0xc4007401190b6 0x1e8c00187a50022 0x4611081aa801f) (w 0x763d680950f31 0x6fc0d9801300e1 0x7e0de80590106 0x15ec2a5807b0dd1)) (q (w 0x24cc52780a90e4e 0x3940928ab3155a 0x7c3d0844d0956 0x1e9c3cc85e509da) (w 0x7e001879f000a 0x1c8c067806501a5 0x70c2ef819d05d2 0x6f402c801f0f52))) (q (q (w 0x3c00e87ab0f32 0x6fc1b182e2803b 0x7145fe401f81aa 0x354060402781aa) (w 0x1eb4007847705ae 0x172c1e880a28053 0x4c47181cf1336 0x35402c80730bee)) (q (w 0x273c00181b3037e 0x15c04180470632 0x1ea2009c0d500b2 0x27b4015872503de) (w 0x35400987a10956 0x18d43d5879f02be 0x3c00e80290bee 0x7624587988027))))) (q (q (q (q (w 0x15ac10b89ab10cd 0x1b4c1fc8b2507a2 0x14ec16a802107ca 0xa6264806b0ab6) (w 0x27c389860b0f29 0xf941d5841108f2 0x1b4c2ac85a907ae 0xfe452b844b0042)) (q (w 0x6ac012801b0172 0xc26480230052 0x6c444b81de8053 0x1e5419580510cba) (w 0x156c04c807d0042 0x6ac62082090422 0x1ac026817f0992 0x1f1a015c00300b2))) (q (q (w 0x14425f83ab0102 0x59c369879507ae 0x94000801b14ae 0xd4c1a8802b0016) (w 0x144442a8029069e 0x5fc264815f096e 0x602c806b009a 0x169c1e783f90041)) (q (w 0x15c01184c90002 0x295c2ac830c8003 0x14c0128021161a 0x132429685df0356) (w 0xc02c806b009a 0xb540c880208037 0x1ac264801b0ab6 0x15c00087a90bbe)))) (q (q (q (w 0x1e7c3d587ad001e 0x21543d08013003a 0x172c0564001801e 0x6ac4e780250146) (w 0x31c0598073025e 0x1e640368059000a 0x4c3cf800308c6 0x2bb427f401b8002)) (q (w 0x18fc23c804f0b7e 0x1154270840302fe 0x20f402686a3005a 0x19ec39b889d102e) (w 0x129418c831d0bf6 0x1e443c4878b0f1e 0x118c3dc8933100a 0x17940af86e50fae))) (q (q (w 0x137c00b8724803b 0x6200bc9730e7a 0x2401689410016 0x47c2858407080a) (w 0x207400b87a911d6 0x1640af86e50fae 0x5e00185e50f4e 0x1e54004854d0f51)) (q (w 0x5420f800b0cce 0x115426f84e10c8a 0x22743a28817005a 0x1e443c5878f0cf6) (w 0x1a9c3418947002e 0xd3c1a88b910d46 0x1640af86e5003a 0xc2f287a700ae)))))) (q (q (q (q (q (w 0x1e7c007815f0de2 0x2600080130036 0x2dc08d809d00cd 0x324063816501ee) (w 0x17a45c8400b8f32 0x1afc0728a4f1266 0x1e840af844d0956 0x243cf800b0f4e)) (q (w 0xc009800f0002 0x280c14780068003 0xdc0b4807f032e 0x600087ab0092) (w 0x1eb2003c0030f4d 0x42c686370046 0x2600788550f42 0x1f7c39984e50f51))) (q (q (w 0x15c0df80470632 0x14fc02c80d50106 0x4e0048001000e 0x20f42b9841d0fe1) (w 0x1f5c09a86e50ad2 0x255c3cf800504e2 0x400980070a7e 0x2ab2009c0090bca)) (q (w 0x14fc3cf87a1000a 0x40048013000e 0x1e82009c0bf0013 0x3e009800f10aa) (w 0x2a8200ac0cd0f31 0x1e8455680490252 0x163431880070a7e 0x4c00780150bee)))) (q (q (q (w 0x63d280010012 0x2004c7a3090a 0x33c620400f8912 0x2ec04b8055008a) (w 0x346204013804e 0x4c05d806f003e 0x2ea006c059004e 0x24402a8c4100f2)) (q (w 0x28ac06c80390086 0x3606a8059001a 0x232009c0490391 0x227435189f7005a) (w 0x1e443c5831d0cf6 0x179437887b9100a 0x4c3cf800510aa 0x2b9c08a40158002))) (q (q (w 0xe5448d89f6802f 0x3b407586410c8a 0x12c3204019889a 0x5e00c801715d2) (w 0x21542f286e51722 0x1b9400a80070012 0x3c3d088550bca 0x2c009879f000a)) (q (w 0x240038001001a 0x2f6c05340078f56 0x1f3c41288d70e1a 0x179436686cf0fca) (w 0x1fa005c0070a7e 0x164042803b0022 0x1eb2008c0030092 0x32009c00108ca))))) (q (q (w 0x1e9c009800703aa 0x2c1b840158006 0x3c3d080130f4e 0x1c0068271000a) (w 0x5c3cc40078006 0x1c1a78b910142 0x1437280150f52 0x343d380130bca)) (q (w 0xc004800f0f42 0x1fd401b80108007 0x136400680030f3e 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h100 h108 h122 h124 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3978 u15 15) u60 60) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2695507 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1044 21),Z1958,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u79 Z331 79),Z1216,Z2222,Z3445⟩,⟨(R u79 Z556 79),(R Z1446 u124 124),(R (R Z2567 u52 52) u58 58),Z3710⟩,⟨Z894,Z1650,Z2838,Z3878⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1103 85),Z2025,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z403,(R u57 Z1242 57),Z2329,Z3519⟩,⟨(R u79 (R u78 Z645 78) 79),Z1511,Z2644,Z3749⟩,⟨Z926,(R u100 Z1752 100),Z2888,(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),Z1154,Z2053,Z3322⟩,⟨Z463,(R (R Z1314 u28 28) u58 58),(R u78 Z2370 78),Z3602⟩,⟨(R u79 Z761 79),(R u78 Z1540 78),Z2765,Z3784⟩,⟨Z968,Z1808,(R u57 Z2927 57),Z968⟩⟩,⟨⟨Z179,Z1191,(R Z2112 u97 97),Z3403⟩,⟨(R u78 Z503 78),(R u91 Z1385 91),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3641⟩,⟨Z797,(R u91 (R u79 Z1591 79) 91),Z2797,Z3830⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1889 101),(R u121 (R u91 Z3041 91) 121),(R (R Z1014 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1060 85),(R u37 Z1971 37),Z3186⟩,⟨Z336,Z1220,(R u108 (R u100 Z2260 100) 108),Z3495⟩,⟨Z566,(R u21 Z1458 21),(R Z2589 u122 122),Z3716⟩,⟨Z899,Z1655,(R (R Z2856 u117 117) u127 127),Z3882⟩⟩,⟨⟨Z88,(R u85 Z1108 85),(R Z2034 u36 36),Z3304⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),Z2340,Z3543⟩,⟨(R u79 Z656 79),(R Z1521 u14 14),(R u100 Z2676 100),Z3760⟩,⟨(R Z930 u81 81),(R Z1763 u97 97),Z2900,(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨Z146,(R u85 Z1166 85),Z2057,Z3327⟩,⟨Z475,Z1331,(R u78 Z2374 78),Z3612⟩,⟨(R u79 Z766 79),Z1544,Z2770,Z3791⟩,⟨Z972,(R u108 (R u100 Z1852 100) 108),(R u121 Z2936 121),Z972⟩⟩,⟨⟨(R u100 Z183 100),Z1195,(R (R Z2140 u44 44) u58 58),Z3425⟩,⟨Z512,(R u91 Z1391 91),Z2485,Z3661⟩,⟨(R u79 (R u78 Z806 78) 79),Z1609,(R Z2804 u117 117),Z3835⟩,⟨Z1021,(R u37 Z1907 37),(R u57 Z3112 57),Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1076,(R u101 Z1997 101),Z3200⟩,⟨(R Z349 u69 69),Z1224,Z2276,Z3506⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1488 85),Z2594,Z3722⟩,⟨(R Z906 u17 17),Z1712,Z2863,Z3886⟩⟩,⟨⟨(R u1 Z99 1),Z1128,Z2045,(R (R Z3311 u124 124) u127 127)⟩,⟨(R u65 Z437 65),(R u121 Z1280 121),(R Z2351 u14 14),Z3563⟩,⟨(R u78 Z707 78),(R u78 Z1529 78),(R u100 Z2683 100),Z3764⟩,⟨Z936,Z1785,Z2908,Z936⟩⟩,⟨⟨Z158,(R u85 Z1170 85),(R u57 Z2074 57),Z3337⟩,⟨(R u78 Z491 78),(R Z1339 u122 122),(R u79 Z2417 79),Z3616⟩,⟨(R u79 Z773 79),(R u63 Z1557 63),(R Z2778 u53 53),Z3817⟩,⟨(R Z985 u81 81),(R u108 (R u100 Z1859 100) 108),(R u121 Z2940 121),(R Z985 u81 81)⟩⟩,⟨⟨(R u100 Z187 100),Z1200,(R u108 Z2147 108),Z3432⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1422 91),(R u121 Z2516 121),Z3668⟩,⟨(R u79 Z811 79),(R (R Z1631 u28 28) u64 64),Z2813,Z3861⟩,⟨Z1030,(R u37 Z1913 37),(R u121 Z3138 121),Z1030⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1081 21),Z2009,(R Z3207 u122 122)⟩,⟨Z379,Z1228,(R Z2299 u47 47),Z3512⟩,⟨(R u108 Z607 108),Z1500,(R (R Z2618 u52 52) u59 59),Z3742⟩,⟨Z922,(R (R Z1735 u33 33) u36 36),(R Z2883 u64 64),(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1133 21),(R u100 Z2049 100),Z3317⟩,⟨(R u65 Z450 65),Z1305,(R Z2355 u14 14),Z3569⟩,⟨(R u78 Z720 78),(R u78 Z1536 78),(R u100 Z2692 100),Z3778⟩,⟨(R (R Z957 u17 17) u27 27),(R u100 Z1798 100),(R u57 Z2923 57),(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨(R u100 Z174 100),Z1187,(R u121 Z2100 121),Z3357⟩,⟨(R u78 Z497 78),(R u91 Z1373 91),Z2435,Z3620⟩,⟨Z777,(R u79 Z1582 79),Z2793,Z3826⟩,⟨Z1001,(R u37 Z1873 37),(R u121 Z2944 121),Z1001⟩⟩,⟨⟨(R u78 Z288 78),Z1206,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3437⟩,⟨(R u91 Z546 91),(R u91 Z1428 91),(R (R Z2562 u52 52) u58 58),Z3694⟩,⟨(R u78 Z817 78),Z1643,(R u63 Z2823 63),Z3874⟩,⟨Z1038,(R u101 Z1938 101),Z3166,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1046 21),(R u37 Z1959 37),(R Z3182 u64 64)⟩,⟨Z333,Z1217,(R u108 (R u100 Z2251 100) 108),Z3447⟩,⟨(R u91 (R u79 Z557 79) 91),(R u21 Z1449 21),Z2574,Z3712⟩,⟨Z896,Z1651,Z2839,Z3879⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1105 85),Z2026,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨Z404,(R u57 Z1245 57),Z2330,Z3521⟩,⟨(R u79 (R u78 Z647 78) 79),Z1513,Z2645,Z3756⟩,⟨Z927,(R u100 Z1753 100),Z2893,(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),(R u100 Z2054 100),Z3323⟩,⟨Z469,Z1316,(R u78 Z2371 78),Z3608⟩,⟨(R u79 Z762 79),Z1541,Z2766,Z3786⟩,⟨Z969,(R Z1817 u97 97),(R u57 Z2928 57),Z969⟩⟩,⟨⟨(R u100 Z180 100),Z1192,Z2117,Z3410⟩,⟨(R u78 Z504 78),(R u91 Z1388 91),(R (R Z2461 u44 44) u64 64),Z3645⟩,⟨(R (R Z801 u14 14) u15 15),(R u91 (R u79 Z1596 79) 91),Z2799,Z3831⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1891 101),Z3105,(R (R Z1015 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1062 85),(R u101 Z1987 101),Z3187⟩,⟨(R u79 Z343 79),Z1221,(R u108 (R u100 Z2264 100) 108),Z3500⟩,⟨Z567,(R u21 Z1461 21),(R Z2591 u122 122),Z3718⟩,⟨Z900,Z1656,(R (R Z2858 u117 117) u127 127),Z3883⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1109 85),(R u100 Z2042 100),Z3305⟩,⟨(R u1 Z421 1),(R u121 Z1271 121),Z2341,Z3545⟩,⟨(R u78 Z702 78),(R Z1524 u14 14),Z2677,Z3761⟩,⟨(R Z932 u81 81),Z1765,Z2901,(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨Z149,(R u85 Z1167 85),Z2064,Z3328⟩,⟨Z479,(R Z1336 u122 122),(R u78 Z2375 78),Z3613⟩,⟨(R u79 Z768 79),(R u78 Z1545 78),Z2771,Z3792⟩,⟨(R u91 Z979 91),(R u108 (R u100 Z1853 100) 108),(R u121 Z2937 121),(R u91 Z979 91)⟩⟩,⟨⟨Z184,Z1196,(R (R Z2141 u44 44) u58 58),Z3427⟩,⟨Z516,(R u91 Z1392 91),Z2488,Z3663⟩,⟨(R u79 (R u78 Z807 78) 79),Z1614,Z2806,Z3837⟩,⟨Z1022,(R u37 Z1908 37),(R u63 (R u57 Z3117 57) 63),Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1077 21),(R u101 Z1998 101),Z3204⟩,⟨Z371,Z1225,(R u37 Z2281 37),Z3508⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1490 85),Z2606,Z3724⟩,⟨(R Z908 u17 17),Z1729,Z2875,Z3903⟩⟩,⟨⟨(R u1 Z102 1),Z1129,Z2046,(R (R Z3312 u124 124) u127 127)⟩,⟨(R u65 Z441 65),Z1288,(R Z2352 u14 14),Z3564⟩,⟨(R u78 Z709 78),Z1530,(R u100 Z2685 100),Z3769⟩,⟨Z942,(R (R Z1788 u33 33) u36 36),Z2909,Z942⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1171 85),(R u57 Z2076 57),Z3339⟩,⟨(R u78 Z492 78),(R Z1340 u122 122),(R u79 Z2421 79),Z3617⟩,⟨(R u79 Z774 79),(R u63 Z1562 63),Z2790,Z3820⟩,⟨Z989,(R u108 (R u100 Z1862 100) 108),(R u121 Z2941 121),Z989⟩⟩,⟨⟨Z247,Z1201,(R u108 Z2156 108),Z3433⟩,⟨(R u91 Z541 91),(R u91 Z1423 91),Z2541,Z3670⟩,⟨(R u79 Z812 79),(R (R Z1632 u28 28) u64 64),(R u63 Z2814 63),Z3866⟩,⟨Z1032,(R u101 Z1934 101),(R u121 Z3150 121),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1083 21),Z2011,(R Z3209 u122 122)⟩,⟨Z400,Z1230,(R u101 Z2317 101),Z3514⟩,⟨Z612,Z1501,(R (R Z2619 u52 52) u59 59),Z3743⟩,⟨Z923,(R u100 Z1749 100),(R (R Z2884 u52 52) u64 64),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1140 21),(R u100 Z2050 100),Z3318⟩,⟨Z455,(R (R Z1310 u28 28) u58 58),(R u78 Z2359 78),Z3570⟩,⟨(R u78 Z721 78),Z1537,(R Z2695 u124 124),Z3780⟩,⟨(R (R Z960 u17 17) u27 27),(R u100 Z1799 100),(R u57 Z2924 57),(R (R Z960 u17 17) u27 27)⟩⟩,⟨⟨Z175,Z1188,(R u121 Z2102 121),Z3359⟩,⟨Z499,(R u91 Z1374 91),Z2450,Z3632⟩,⟨Z794,(R u91 Z1584 91),Z2794,Z3827⟩,⟨(R Z1010 u28 28),(R u37 Z1875 37),(R (R u121 Z2945 121) u122 122),(R Z1010 u28 28)⟩⟩,⟨⟨(R u78 Z291 78),Z1213,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3439⟩,⟨(R u91 (R u79 Z550 79) 91),Z1431,(R (R Z2563 u52 52) u58 58),Z3696⟩,⟨(R u78 Z818 78),Z1645,(R u63 Z2824 63),Z3875⟩,⟨Z1039,(R u101 Z1939 101),Z3178,Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1050 21),(R u37 Z1961 37),(R Z3183 u58 58)⟩,⟨(R u79 Z334 79),Z1218,(R u108 (R u100 Z2254 100) 108),Z3472⟩,⟨(R u91 Z558 91),(R u21 Z1455 21),Z2586,Z3713⟩,⟨Z897,Z1653,Z2842,Z3880⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1106 85),Z2031,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨Z405,(R (R Z1256 u17 17) u27 27),Z2332,Z3524⟩,⟨(R u79 (R u78 Z648 78) 79),Z1515,Z2646,Z3758⟩,⟨Z928,(R u100 Z1754 100),Z2894,(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨Z139,(R u85 Z1157 85),(R u100 Z2055 100),Z3325⟩,⟨Z473,Z1325,Z2372,Z3609⟩,⟨(R u79 Z764 79),(R u78 Z1542 78),Z2767,Z3787⟩,⟨(R u91 Z970 91),(R u108 (R u100 Z1846 100) 108),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u91 Z970 91)⟩⟩,⟨⟨Z181,Z1193,Z2135,Z3417⟩,⟨Z505,(R u91 Z1389 91),(R u108 Z2467 108),Z3649⟩,⟨(R u79 (R u78 Z804 78) 79),Z1606,(R Z2802 u117 117),Z3832⟩,⟨Z1016,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u63 (R u57 Z3106 57) 63),Z1016⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1066 85),(R u101 Z1995 101),Z3192⟩,⟨(R u79 Z344 79),Z1222,(R u108 (R u100 Z2267 100) 108),Z3501⟩,⟨Z570,(R u85 Z1475 85),(R Z2592 u122 122),Z3719⟩,⟨Z901,Z1657,Z2859,Z3884⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1111 85),(R u100 Z2043 100),Z3306⟩,⟨Z429,(R u121 (R u91 Z1274 91) 121),Z2343,Z3546⟩,⟨(R u78 Z705 78),(R Z1525 u14 14),(R u100 Z2679 100),Z3762⟩,⟨(R Z933 u81 81),Z1782,Z2906,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z152,(R u85 Z1168 85),(R u57 Z2067 57),Z3331⟩,⟨(R Z484 u14 14),(R Z1337 u122 122),(R u79 Z2412 79),Z3614⟩,⟨(R u79 Z771 79),(R u78 Z1546 78),(R Z2776 u53 53),Z3810⟩,⟨(R u91 Z980 91),(R u108 (R u100 Z1855 100) 108),(R u121 Z2938 121),(R u91 Z980 91)⟩⟩,⟨⟨(R u100 Z185 100),Z1197,(R Z2142 u58 58),Z3428⟩,⟨Z521,(R u91 Z1393 91),(R u57 Z2490 57),Z3665⟩,⟨(R u79 Z809 79),(R (R Z1628 u28 28) u64 64),(R u63 Z2811 63),Z3840⟩,⟨Z1026,(R u37 Z1910 37),(R u63 (R u57 Z3118 57) 63),Z1026⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1078 21),(R u101 Z1999 101),(R Z3205 u122 122)⟩,⟨Z372,Z1226,(R u37 Z2284 37),Z3509⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1493 85),(R (R Z2615 u52 52) u59 59),Z3733⟩,⟨Z920,Z1732,(R (R Z2880 u52 52) u64 64),(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),Z2047,(R (R Z3313 u124 124) u127 127)⟩,⟨(R u65 Z443 65),Z1293,(R Z2353 u14 14),Z3566⟩,⟨(R u78 Z718 78),(R u78 Z1532 78),Z2686,Z3775⟩,⟨Z943,(R u100 Z1796 100),Z2910,Z943⟩⟩,⟨⟨(R Z164 u36 36),Z1180,(R u57 Z2080 57),Z3341⟩,⟨Z495,(R u91 Z1369 91),(R u79 Z2426 79),Z3618⟩,⟨(R u79 Z775 79),(R (R Z1574 u15 15) u27 27),Z2791,Z3823⟩,⟨Z990,(R u108 (R u100 Z1864 100) 108),(R u121 Z2942 121),Z990⟩⟩,⟨⟨(R u78 Z284 78),Z1202,(R Z2168 u122 122),Z3434⟩,⟨(R u79 Z543 79),(R u91 Z1425 91),Z2551,Z3689⟩,⟨(R u79 Z813 79),Z1637,(R u63 Z2815 63),Z3868⟩,⟨Z1036,(R u101 Z1936 101),(R (R Z3155 u117 117) u127 127),Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u21 Z1084 21),Z2019,(R Z3210 u122 122)⟩,⟨Z401,Z1231,(R u101 Z2320 101),Z3515⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1504,Z2641,Z3746⟩,⟨Z924,(R u100 Z1750 100),(R (R Z2885 u52 52) u64 64),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1142 21),Z2051,Z3319⟩,⟨Z459,(R (R Z1311 u28 28) u58 58),(R u78 Z2362 78),Z3598⟩,⟨(R u78 Z723 78),(R u78 Z1538 78),Z2753,Z3782⟩,⟨(R (R Z962 u17 17) u27 27),(R u100 Z1800 100),(R u57 Z2925 57),(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u100 Z176 100),Z1189,(R u121 Z2106 121),Z3397⟩,⟨Z501,(R u91 Z1375 91),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3635⟩,⟨Z795,(R u91 (R u79 Z1585 79) 91),Z2795,Z3828⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1879 37),(R u121 Z3039 121),(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u78 Z293 78),Z1214,(R (R Z2194 u44 44) u59 59),Z3441⟩,⟨(R u79 Z551 79),Z1432,(R (R Z2565 u52 52) u58 58),Z3707⟩,⟨(R u78 Z819 78),Z1647,(R u63 Z2826 63),Z3876⟩,⟨Z1040,(R u101 Z1941 101),(R (R Z3179 u58 58) u64 64),Z1040⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1970 37),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u79 Z335 79),Z1219,(R u108 (R u100 Z2258 100) 108),Z3491⟩,⟨Z565,(R u21 Z1456 21),(R Z2588 u122 122),Z3715⟩,⟨Z898,Z1654,Z2851,Z3881⟩⟩,⟨⟨Z87,(R u85 Z1107 85),(R Z2033 u36 36),(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨Z406,(R u121 (R u91 Z1265 91) 121),Z2335,Z3525⟩,⟨(R u78 Z651 78),Z1518,Z2674,Z3759⟩,⟨Z929,Z1758,Z2896,(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨Z141,(R u85 Z1159 85),(R u100 Z2056 100),Z3326⟩,⟨Z474,Z1328,(R u78 Z2373 78),Z3610⟩,⟨(R u79 Z765 79),(R u78 Z1543 78),Z2768,Z3789⟩,⟨(R u91 Z971 91),(R u108 (R u100 Z1849 100) 108),(R u121 Z2935 121),(R u91 Z971 91)⟩⟩,⟨⟨(R u100 Z182 100),Z1194,(R (R Z2138 u44 44) u58 58),Z3424⟩,⟨Z509,(R u91 Z1390 91),(R u108 Z2473 108),Z3651⟩,⟨(R u79 (R u78 Z805 78) 79),Z1608,(R Z2803 u117 117),Z3833⟩,⟨Z1017,(R u37 Z1906 37),(R u57 Z3111 57),Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1996 101),Z3198⟩,⟨(R u79 Z346 79),Z1223,(R (R u108 Z2272 108) u124 124),Z3505⟩,⟨Z576,(R u85 Z1482 85),(R Z2593 u122 122),Z3721⟩,⟨Z903,Z1658,Z2862,Z3885⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1112 85),(R u100 Z2044 100),Z3310⟩,⟨(R u65 Z434 65),(R u121 (R u91 Z1277 91) 121),Z2346,Z3557⟩,⟨(R u78 Z706 78),Z1527,Z2680,Z3763⟩,⟨(R Z934 u81 81),Z1783,Z2907,(R Z934 u81 81)⟩⟩,⟨⟨Z155,(R u85 Z1169 85),(R u57 Z2070 57),Z3333⟩,⟨(R u78 Z486 78),(R Z1338 u122 122),(R u79 Z2415 79),Z3615⟩,⟨(R u79 Z772 79),Z1553,(R Z2777 u53 53),Z3816⟩,⟨(R u91 Z982 91),(R u108 (R u100 Z1858 100) 108),(R u121 Z2939 121),(R u91 Z982 91)⟩⟩,⟨⟨(R u100 Z186 100),Z1199,(R (R Z2143 u44 44) u58 58),Z3430⟩,⟨(R (R Z533 u15 15) u27 27),(R u91 Z1421 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3666⟩,⟨(R u79 Z810 79),(R (R Z1629 u28 28) u64 64),Z2812,Z3854⟩,⟨Z1029,(R u37 Z1911 37),(R u121 Z3137 121),Z1029⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1080 21),(R u101 Z2000 101),(R Z3206 u122 122)⟩,⟨Z374,Z1227,(R u37 Z2285 37),Z3510⟩,⟨(R (R Z591 u28 28) u44 44),Z1496,(R (R Z2616 u52 52) u59 59),Z3735⟩,⟨Z921,(R (R Z1734 u33 33) u36 36),(R (R Z2881 u52 52) u64 64),Z3929⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),(R u100 Z2048 100),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u65 Z447 65),Z1296,(R Z2354 u14 14),Z3568⟩,⟨(R u78 Z719 78),Z1533,(R u100 Z2689 100),Z3776⟩,⟨Z946,(R u100 Z1797 100),Z2911,Z946⟩⟩,⟨⟨Z173,Z1182,(R u121 Z2096 121),Z3351⟩,⟨(R u78 Z496 78),(R u91 Z1372 91),(R Z2429 u127 127),Z3619⟩,⟨(R u79 Z776 79),(R u91 Z1580 91),Z2792,Z3825⟩,⟨Z995,(R u100 Z1867 100),(R u121 Z2943 121),Z995⟩⟩,⟨⟨(R u78 Z287 78),Z1205,Z2170,Z3436⟩,⟨(R u91 (R u79 Z544 79) 91),(R u91 Z1426 91),Z2560,Z3690⟩,⟨(R u78 Z815 78),Z1639,Z2816,Z3873⟩,⟨Z1037,(R u101 Z1937 101),Z3158,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1085 21),Z2020,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨Z402,Z1235,Z2325,Z3517⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1507,Z2642,Z3747⟩,⟨Z925,(R u100 Z1751 100),Z2887,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1144 21),Z2052,Z3321⟩,⟨Z462,(R (R Z1312 u28 28) u58 58),(R u78 Z2365 78),Z3601⟩,⟨(R u79 Z759 79),Z1539,Z2764,Z3783⟩,⟨(R u91 Z967 91),(R u100 Z1801 100),(R u57 Z2926 57),(R u91 Z967 91)⟩⟩,⟨⟨(R u100 Z177 100),Z1190,(R u121 Z2109 121),Z3399⟩,⟨(R u78 Z502 78),(R u91 Z1377 91),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3639⟩,⟨Z796,(R u79 Z1587 79),Z2796,Z3829⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 (R u91 Z3040 91) 121),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R Z296 u69 69),Z1215,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3443⟩,⟨(R u91 (R u79 Z555 79) 91),Z1437,(R Z2566 u58 58),Z3708⟩,⟨Z883,Z1649,(R Z2829 u53 53),Z3877⟩,⟨Z1041,Z1957,(R (R Z3180 u58 58) u64 64),Z1041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
