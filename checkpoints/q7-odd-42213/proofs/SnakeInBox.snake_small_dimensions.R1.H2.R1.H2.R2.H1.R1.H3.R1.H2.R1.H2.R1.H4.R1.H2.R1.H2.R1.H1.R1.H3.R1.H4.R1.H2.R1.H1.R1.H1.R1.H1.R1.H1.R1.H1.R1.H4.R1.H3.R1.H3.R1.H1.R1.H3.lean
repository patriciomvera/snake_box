import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s2676430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (lf 11745435815) (lf 1794253) (lf 68726792429645)) (node (node (lf 92918464454789) (lf 1925283) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 14698586323) (lf 136905708339416)) (node (node (lf 14295408773) (lf 16644735060) (lf 14295408773) (lf 14295408773)) (lf 104465551376534) (lf 16846119067) (lf 3522833)) (node (lf 10551960982613844508686) (lf 106115691421873) (lf 9445746397716005191888) (lf 3342667))) (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (lf 1333091880732491784) (lf 14832771277) (lf 13503516619794991923246)) (node (node (lf 9961593105863934074886) (lf 16644374568) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416605737) (lf 990910679573217428) (lf 1711436586065690684)) (node (node (lf 14429642899) (lf 15301697636) (lf 14429642899) (lf 14429642899)) (lf 16845856923) (lf 139103322218715) (lf 3211559)) (node (lf 12953329809) (lf 1728707) (lf 128108474425541) (lf 3490139))) (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 14027448519) (lf 1153052362329948336)) (node (node (lf 5570224147) (lf 116561118134336) (lf 5570224147) (lf 5570224147)) (lf 12953460905) (lf 8191327264458147414166) (lf 141304224751841)) (node (lf 119307817394325) (lf 16980091067) (lf 1826911) (lf 3211569)) (node (lf 1351717) (lf 954875284410613892) (lf 1612345298024710182) (lf 3457381))) (node (node (node (lf 13356032135) (lf 1597475) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 12396644407632502292496) (lf 2056371)) (node (node (lf 10182836929063844724740) (lf 15302418532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 29140480991253) (lf 1008925627905638552) (lf 3260675)) (node (lf 10805747853) (lf 4362592303) (lf 123710025195735) (lf 3522881)) (node (lf 125906229469349) (lf 963883583311200390) (lf 136904835915945) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (lf 11745419399) (lf 1925327) (lf 13429788191944845393964)) (node (node (lf 756688309476966532) (lf 16912769148) (lf 756688309476966532) (lf 756688309476966532)) (lf 7449468943) (lf 14698569875) (lf 8389615707)) (node (node (lf 1677910035) (lf 126458199326806) (lf 1677910035) (lf 1677910035)) (lf 135252682260630) (lf 68725987057755) (lf 3375385)) (node (lf 4362346521) (lf 1153027620231151792) (lf 9445746397715736690848) (lf 3391829))) (node (node (node (lf 4630683653) (lf 125353990062096) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 13758931085) (lf 1076488969238724782)) (node (node (lf 44531361898505) (lf 13087703092) (lf 44531361898505) (lf 44531361898505)) (lf 106114751783081) (lf 1761367) (lf 1153060609606910172)) (node (node (lf 18143619768341) (lf 15435915366) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860085) (lf 16980353243) (lf 3375401)) (node (lf 123705863905425) (lf 6778626117) (lf 128108474179749) (lf 3342685))) (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 1925293) (lf 14966972615) (lf 1007699)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 9076798001593970114710) (lf 141304224555201)) (node (lf 972865490711134356) (lf 12953559213) (lf 53332690001999) (lf 3391797)) (node (lf 29139809902597) (lf 5839118407) (lf 127008828350631) (lf 3408231))) (node (node (node (lf 1677795335) (lf 14228414548) (lf 1677795335) (lf 1677795335)) (lf 15906250925) (lf 15101206733) (lf 1126035161941164210)) (node (node (lf 99516071190675) (lf 1597547) (lf 99516071190675) (lf 99516071190675)) (lf 1387137825643986964) (lf 6376104027) (lf 3416479)) (node (lf 14832377997) (lf 12953575611) (lf 1843297) (lf 3342663)) (node (lf 125906229436549) (lf 5436399625) (lf 16712016041) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 5436448837) (lf 16980484301)) (node (node (lf 9731940485) (lf 13087604776) (lf 9731940485) (lf 9731940485)) (lf 12819226791) (lf 1531274456545771588) (lf 16980599003)) (node (node (lf 47830433718279) (lf 138552827412566) (lf 47830433718279) (lf 47830433718279)) (lf 4228341811) (lf 68725987057741) (lf 3490073)) (node (lf 6510092321) (lf 1153027620096835744) (lf 15504023779) (lf 3539285))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957412) (lf 6376005711) (lf 17248936113)) (node (node (lf 7674638247921714299016) (lf 125356405981236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702673) (lf 1540278906820018198) (lf 1153060608667254972)) (node (node (lf 1261021641035644936) (lf 2031723) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570810925) (lf 139103322218701) (lf 3506473)) (node (lf 303139) (lf 6778560517) (lf 1044961022799544484) (lf 3440993))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (lf 1532067) (lf 14966972559) (lf 679987)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 1482931) (lf 136904298930391) (lf 17248821441)) (node (lf 1269787) (lf 139100905971885) (lf 6510338127) (lf 3522869)) (node (lf 55528894275589) (lf 6912794631) (lf 9076843046387410583718) (lf 3539303))) (node (node (node (lf 2751537157) (lf 15033720928) (lf 2751537157) (lf 2751537157)) (lf 15906349229) (lf 1008921229322190992) (lf 16577781975)) (node (node (lf 117110136283283) (lf 16912449603) (lf 117110136283283) (lf 117110136283283)) (lf 103366241173668) (lf 14967087323) (lf 3522821)) (node (lf 990895282853200020) (lf 35738356260913) (lf 12986944728738600452128) (lf 3457353)) (node (lf 8412526037914533249156) (lf 180325276237832) (lf 909419) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 92368640737296) (lf 1597587) (lf 1597587)) (lf 1333091880732508196) (lf 7315497029) (lf 1957999)) (node (node (lf 112711552868493) (lf 125355600674856) (lf 112711552868493) (lf 112711552868493)) (lf 16040583343) (lf 119311307530437) (lf 2072701)) (node (node (lf 118207768879251) (lf 15772418144) (lf 118207768879251) (lf 118207768879251)) (lf 16845873339) (lf 12839492374438441861196) (lf 3326235)) (node (lf 53330676293649) (lf 680003) (lf 1603340847750594628) (lf 3473751))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 7449731143) (lf 17248886961)) (node (node (lf 1204243) (lf 16644472884) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 122610110881991) (lf 210014908956734)) (node (node (lf 88520954929289) (lf 16913465468) (lf 88520954929289) (lf 88520954929289)) (lf 12953559227) (lf 14832804045) (lf 3244331)) (node (lf 1351843) (lf 125908377247941) (lf 61029808365639) (lf 3539297))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 5436465169) (lf 2023635)) (node (node (lf 29138736029701) (lf 14362894422) (lf 29138736029701) (lf 29138736029701)) (lf 1466515) (lf 123709622493337) (lf 3195139)) (node (lf 119859250946194) (lf 1564735) (lf 778331) (lf 3408193)) (node (lf 99517413531813) (lf 127008023109831) (lf 136904835916005) (lf 3309933))) (node (node (node (lf 2751668233) (lf 15436374118) (lf 2751668233) (lf 2751668233)) (lf 3288719399) (lf 5704933395) (lf 141303956185305)) (node (node (lf 99516071190661) (lf 125358553464916) (lf 99516071190661) (lf 99516071190661)) (lf 103366241058964) (lf 14967070931) (lf 3244301)) (node (lf 4228128791) (lf 1441187619047702560) (lf 123710025113761) (lf 3195211)) (node (lf 56627600613383) (lf 745551) (lf 1958123) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (lf 127005338443943) (lf 1925325) (lf 68726792429613)) (node (node (lf 92919001325701) (lf 2031651) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 14295916691) (lf 140754200363224)) (node (node (lf 14295670933) (lf 138552693194836) (lf 14295670933) (lf 14295670933)) (lf 135252682358950) (lf 9224371956933029675162) (lf 3178773)) (node (lf 10551960982613844475918) (lf 106115691421857) (lf 8302034753247350751392) (lf 3178833))) (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (lf 97318121824421) (lf 15906513101) (lf 16040911055)) (node (node (lf 113811198713999) (lf 138549740404776) (lf 113811198713999) (lf 113811198713999)) (lf 35737416572945) (lf 972894631594852500) (lf 1711436586065559612)) (node (node (lf 14429642887) (lf 15772450916) (lf 14429642887) (lf 14429642887)) (lf 1548349) (lf 15101305051) (lf 3227943)) (node (lf 15100813457) (lf 1859779) (lf 130307497681093) (lf 3178845))) (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 14966989007) (lf 1153052362061512880)) (node (node (lf 10134659219) (lf 117660629778496) (lf 10134659219) (lf 10134659219)) (lf 11879653521) (lf 9076798002144061571222) (lf 141304224751809)) (node (lf 119307280490633) (lf 106115557138605) (lf 53332690034775) (lf 3326257)) (node (lf 29140078370853) (lf 1026932878448541828) (lf 1612349146650951718) (lf 3506533))) (node (node (node (lf 7305658333200028598407) (lf 1335363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 15101206735) (lf 1859795)) (node (node (lf 10182981044251920580612) (lf 15435874371) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 33538661720085) (lf 1117012018962530456) (lf 3293443)) (node (lf 12684894357) (lf 532543) (lf 123710025162959) (lf 3547567)) (node (lf 125905424130181) (lf 1035941177349128326) (lf 16712016101) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 1794243) (lf 16980484325)) (node (node (lf 1155085) (lf 98967321215016) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 8043744303020015894674) (lf 8389615675)) (node (node (lf 47830433718291) (lf 14362173526) (lf 47830433718291) (lf 47830433718291)) (lf 1107989973884518550) (lf 68725718605909) (lf 3408153)) (node (lf 6509830169) (lf 1153027620231151776) (lf 9445746396616225063072) (lf 3424597))) (node (node (node (lf 4630814725) (lf 126453501706256) (lf 4630814725) (lf 4630814725)) (lf 128104447402121) (lf 8707854109071898083468) (lf 16040960233)) (node (node (lf 82209907356971112272592904) (lf 116560312827956) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879702697) (lf 52232641372183) (lf 1153060609606910140)) (node (node (lf 10330320810210796666888) (lf 15772467302) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738221977645) (lf 123709890928845) (lf 3408169)) (node (lf 123708011454617) (lf 5167947781) (lf 130307497435301) (lf 3318163))) (node (node (node (lf 4764917767) (lf 10201423896) (lf 4764917767) (lf 4764917767)) (lf 1433763) (lf 16040714439) (lf 1007667)) (node (node (lf 14161207443) (lf 12885778496) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 123709622509781) (lf 17249018081)) (node (lf 972861642219094152) (lf 139101174472877) (lf 6510338135) (lf 3424565)) (node (lf 55528894308389) (lf 6912860231) (lf 131407143297191) (lf 3424615))) (node (node (node (lf 2751537159) (lf 14362001443) (lf 2751537159) (lf 2751537159)) (lf 12684992677) (lf 123709085556881) (lf 16712130791)) (node (node (lf 117108257235091) (lf 1925315) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 6241869851) (lf 3449251)) (node (lf 14832607393) (lf 12953575599) (lf 53332690051153) (lf 3375433)) (node (lf 6641602578041397330052) (lf 5436383241) (lf 1117020816129425576) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 83572547584016) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 6241787981) (lf 16980484269)) (node (node (lf 95117487743109) (lf 116559507521576) (lf 95117487743109) (lf 95117487743109)) (lf 11745419407) (lf 1531274456545771540) (lf 16980598971)) (node (node (lf 5838659603) (lf 125359358771296) (lf 5838659603) (lf 5838659603)) (lf 4228341787) (lf 68725718556749) (lf 3522841)) (node (lf 35736342700049) (lf 1597507) (lf 8634112179769926238370) (lf 3359063))) (node (node (node (lf 11074084997) (lf 10200834072) (lf 11074084997) (lf 11074084997)) (lf 1044928033423917192) (lf 7449747535) (lf 15906709713)) (node (node (lf 7674638256168252850316) (lf 126455917625396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766697) (lf 1540282755446259734) (lf 7449862207)) (node (node (lf 1261025489527685128) (lf 2031851) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11658630518499585720364) (lf 15101305037) (lf 3522857)) (node (lf 319523) (lf 55531042086981) (lf 1062975421309026468) (lf 3473761))) (node (node (node (lf 11208302727) (lf 11274616867) (lf 11208302727) (lf 11208302727)) (lf 1925307) (lf 16040714383) (lf 1666398938913718322)) (node (node (lf 29138736029715) (lf 14227767363) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 123709622509721) (lf 1157563659344150720)) (node (lf 1270064576834265106) (lf 16980091061) (lf 794719) (lf 3178813)) (node (lf 88253503491431971867082756) (lf 56630687948871) (lf 9076870068535266164902) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 15301640227) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 1728595) (lf 2023655)) (node (node (lf 10268876933) (lf 16913031292) (lf 10268876933) (lf 10268876933)) (lf 103366241173652) (lf 14832853203) (lf 3547567)) (node (lf 990895282853200012) (lf 35738356260897) (lf 1585320401457348640) (lf 3490121)) (node (lf 8412526040113556504708) (lf 180325276221448) (lf 876643) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 98965710602256) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920688686960707141640) (lf 7315628109) (lf 7449927759)) (node (node (lf 11610988677) (lf 126455112319016) (lf 11610988677) (lf 11610988677)) (lf 1450033) (lf 121510599237829) (lf 68727732019293)) (node (node (lf 10268893319) (lf 16644833376) (lf 10268893319) (lf 10268893319)) (lf 12819325083) (lf 12839492372788973043788) (lf 3359007)) (node (lf 10805780625) (lf 811075) (lf 1603340847750594596) (lf 3490135))) (node (node (node (lf 11074183301) (lf 105563317338136) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 5302181903) (lf 1153052362330144976)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 12953460909) (lf 122610110881943) (lf 210014103650366)) (node (lf 119307817394327) (lf 139101174472891) (lf 16980353237) (lf 3309867)) (node (lf 1368227) (lf 117111747289221) (lf 1612349146651181126) (lf 3375461))) (node (node (node (lf 13355835527) (lf 12885426211) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 6510223437) (lf 2023603)) (node (node (lf 46730922074117) (lf 15033172035) (lf 46730922074117) (lf 46730922074117)) (lf 12550824083) (lf 136903762026649) (lf 3219847)) (node (lf 10805797013) (lf 4362592315) (lf 6376054863) (lf 3440961)) (node (lf 95119098552453) (lf 118211393151111) (lf 128108608659625) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 876579) (lf 84122371432583) (lf 84122371432583)) (lf 4228259887) (lf 6107619411) (lf 1153058410315186392)) (node (node (lf 117108257235077) (lf 126458065109076) (lf 117108257235077) (lf 117108257235077)) (lf 12819259559) (lf 16846151899) (lf 3326221)) (node (lf 4228046863) (lf 11806208975238779502624) (lf 123709890961569) (lf 3244363)) (node (lf 56628003266567) (lf 12175328519692063703106) (lf 1925347) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (lf 11342766215) (lf 1695939) (lf 68726792233005)) (node (node (lf 92919001391241) (lf 2031779) (lf 92919001391241) (lf 92919001391241)) (lf 4228243471) (lf 14698602707) (lf 2056315)) (node (node (lf 117110136283269) (lf 123159664394326) (lf 117110136283269) (lf 117110136283269)) (lf 135252682358934) (lf 1810525) (lf 3277077)) (node (lf 1318945) (lf 141300197744817) (lf 9445746397716005191840) (lf 3342673))) (node (node (node (lf 1409392645) (lf 117657408552976) (lf 1409392645) (lf 1409392645)) (lf 128104447402149) (lf 14832738501) (lf 16040911023)) (node (node (lf 113261375774854) (lf 105565196386356) (lf 113261375774854) (lf 113261375774854)) (lf 11215841098488869093392) (lf 990909030104334484) (lf 1711436585126035516)) (node (node (lf 963853893275631750) (lf 16644866148) (lf 963853893275631750) (lf 963853893275631750)) (lf 35738222026805) (lf 139103053766869) (lf 3309863)) (node (lf 15101075617) (lf 1613893) (lf 130307766132933) (lf 3277149))) (node (node (node (lf 4764803079) (lf 123155503644696) (lf 4764803079) (lf 4764803079)) (lf 1417379) (lf 16040730831) (lf 1153051262549885104)) (node (node (lf 14161191059) (lf 123158187999296) (lf 14161191059) (lf 14161191059)) (lf 12953460881) (lf 9076770979996205891734) (lf 17249050849)) (node (lf 720660063086346376) (lf 12953559221) (lf 6510338139) (lf 3227955)) (node (lf 24741763391493) (lf 1026937276495052932) (lf 128108608643271) (lf 3539301))) (node (node (node (lf 1122313) (lf 1597603) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 123709085573265) (lf 1859763)) (node (node (lf 10182981059645083369476) (lf 15436636262) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1387141674136125476) (lf 1117015867454570648) (lf 3326211)) (node (lf 14832378005) (lf 516155) (lf 123160269373646) (lf 3293509)) (node (lf 99517413499013) (lf 5436399685) (lf 15638241449) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (lf 15503515783) (lf 1925339) (lf 15906676941)) (node (node (lf 1207006484530069517) (lf 105564391079976) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12819243183) (lf 1744981) (lf 1007707)) (node (node (lf 1677910023) (lf 15772336214) (lf 1677910023) (lf 1677910023)) (lf 4228358203) (lf 53332555767885) (lf 3424537)) (node (lf 4362346513) (lf 9445602264933595480224) (lf 1859683) (lf 3473749))) (node (node (node (lf 78582687194285503361908741) (lf 15771762704) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128104984289445) (lf 1695823) (lf 17248936173)) (node (node (lf 6493974569610265067656) (lf 117659824472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783057) (lf 1540282755446358086) (lf 1153060609606779068)) (node (node (lf 10330320810210796666888) (lf 16644882534) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723839311925) (lf 139103322218709) (lf 3424553)) (node (lf 123708011454609) (lf 6778691653) (lf 1062977070778040516) (lf 3375457))) (node (node (node (lf 4765048839) (lf 15771828248) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 13893165199) (lf 811091)) (node (node (lf 14161240211) (lf 15772155968) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 136903762043093) (lf 17249018049)) (node (lf 972865490711134344) (lf 16980123837) (lf 6510338135) (lf 3473717)) (node (lf 55528088969221) (lf 6912925767) (lf 9076870068535266394310) (lf 3457383))) (node (node (node (lf 22541666164741) (lf 14362632278) (lf 22541666164741) (lf 22541666164741)) (lf 11611185293) (lf 14027432081) (lf 16712130775)) (node (node (lf 12147925139) (lf 2031683) (lf 12147925139) (lf 12147925139)) (lf 1387141674136010772) (lf 6376087635) (lf 3482023)) (node (lf 846764701211852940) (lf 105565935583406) (lf 53332689952801) (lf 3408201)) (node (lf 8412526040113757855906) (lf 180325276237892) (lf 1925227) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 9663963152) (lf 1597575) (lf 1597575)) (lf 22542605918217) (lf 7315529805) (lf 139104127590573)) (node (node (lf 11611021453) (lf 117659019165736) (lf 11611021453) (lf 11611021453)) (lf 16040452263) (lf 1531270608053633044) (lf 16846119099)) (node (node (lf 5838659591) (lf 126458870415456) (lf 5838659591) (lf 5838659591)) (lf 12819341499) (lf 12839366271999406669900) (lf 3244315)) (node (lf 53328528744465) (lf 565315) (lf 1876069) (lf 3408215))) (node (node (node (lf 13221568645) (lf 10939990040) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957384) (lf 5436465167) (lf 17248919729)) (node (node (lf 7674638256168252850312) (lf 12080472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 119311441748167) (lf 210014909087838)) (node (node (lf 1261025489527668744) (lf 16912449643) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11658900734477227950124) (lf 16980386013) (lf 3162411)) (node (lf 417827) (lf 55531042021381) (lf 1062977070777794724) (lf 3490145))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430754) (lf 1712209) (lf 2056439)) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (lf 12148170899) (lf 136903762043033) (lf 3162371)) (node (lf 12550627475) (lf 16980091053) (lf 6376087639) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 9076870067985174806694) (lf 3195245))) (node (node (node (lf 1677860873) (lf 15302156388) (lf 1677860873) (lf 1677860873)) (lf 8707709976289488437388) (lf 5839167571) (lf 2023639)) (node (node (lf 12147957909) (lf 117661971955796) (lf 12147957909) (lf 12147957909)) (lf 99517749035156) (lf 16846135515) (lf 3358983)) (node (lf 990895282450497676) (lf 11806208975238779502624) (lf 1585320401457250336) (lf 3539273)) (node (lf 1368103) (lf 647245) (lf 1007723) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 105562780467216) (lf 1089541) (lf 1089541)) (lf 1333088032240467976) (lf 7315496973) (lf 7449927727)) (node (node (lf 918828891648401540) (lf 11275165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622121) (lf 119311307415701) (lf 68726792364093)) (node (node (lf 118207768879239) (lf 138553498501216) (lf 118207768879239) (lf 118207768879239)) (lf 16845889723) (lf 12839492374438441812044) (lf 3522847)) (node (lf 12953329817) (lf 1614019) (lf 1603336999258325028) (lf 3539287))) (node (node (node (lf 13221666949) (lf 10201096216) (lf 13221666949) (lf 13221666949)) (lf 483375) (lf 7449862223) (lf 1153052362330144944)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 119311441649815) (lf 1720442135247568958)) (node (lf 119307280507017) (lf 12685107381) (lf 16980353229) (lf 3326251)) (node (lf 1466531) (lf 125907840311429) (lf 1612349146651181094) (lf 3391845))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (lf 3288702989) (lf 5436448785) (lf 2056419)) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 136904298930329) (lf 3227907)) (node (lf 12684894363) (lf 4362592315) (lf 778327) (lf 3473729)) (node (lf 125905692598437) (lf 127007486173319) (lf 16712016103) (lf 3211631))) (node (node (node (lf 92919001325703) (lf 1925155) (lf 92919001325703) (lf 92919001325703)) (lf 3288719375) (lf 5839151123) (lf 140754200477928)) (node (node (lf 117110136316053) (lf 14227955796) (lf 117110136316053) (lf 117110136316053)) (lf 12819259543) (lf 14967070875) (lf 3211535)) (node (lf 10551960966120767406094) (lf 1441187619047604256) (lf 141302345441489) (lf 3260747)) (node (lf 10846892702916925472774) (lf 1695949) (lf 2056427) (lf 3441021))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503532199) (lf 1794255) (lf 13429720636300764741676)) (node (node (lf 756683911430455428) (lf 16912449571) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449600047) (lf 14430134419) (lf 1024123)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 135251876954262) (lf 53332555817045) (lf 3326229)) (node (lf 2214797329) (lf 869299194305052832) (lf 9445746397716005126304) (lf 3375445))) (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (lf 97318121824393) (lf 15906480325) (lf 16040714415)) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 11215908654132681342992) (lf 990910679573102740) (lf 141304224522429)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (lf 68723839311931) (lf 14832853205) (lf 3326247)) (node (lf 106113677861009) (lf 5704884293) (lf 130307766132901) (lf 3293533))) (node (node (node (lf 1543626759) (lf 125354526933016) (lf 1543626759) (lf 1543626759)) (lf 1532077) (lf 14027448463) (lf 1007715)) (node (node (lf 10403111059) (lf 125357211287616) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 9076798002144061472918) (lf 17249050817)) (node (lf 7969714099905612644488) (lf 139101174472885) (lf 6510338139) (lf 3375413)) (node (lf 55528357437477) (lf 1630279) (lf 128108608413863) (lf 3359079))) (node (node (node (lf 22541666164743) (lf 14227767331) (lf 22541666164743) (lf 22541666164743)) (lf 12685025453) (lf 14027448465) (lf 1728691)) (node (node (lf 10268876947) (lf 1925187) (lf 10268876947) (lf 10268876947)) (lf 1387141674136125460) (lf 1794139) (lf 3350935)) (node (lf 12684894349) (lf 516143) (lf 122610177982670) (lf 3342661)) (node (lf 125906229502117) (lf 4765294601) (lf 136904835899561) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 15906676909)) (node (node (lf 1207006484530044932) (lf 11274838056) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11879702671) (lf 51132995510293) (lf 1007675)) (node (node (lf 5838675991) (lf 16644751446) (lf 5838675991) (lf 5838675991)) (lf 4094124059) (lf 68725987057749) (lf 3473689)) (node (lf 6509830161) (lf 1153027620231053472) (lf 6913040483) (lf 3490133))) (node (node (node (lf 9463472261) (lf 16644177936) (lf 9463472261) (lf 9463472261)) (lf 792726454291169416) (lf 5436465223) (lf 17248936145)) (node (node (lf 7674566190327676371080) (lf 123157382692916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460911) (lf 1540282755446358038) (lf 1139548160517701820)) (node (node (lf 1261025489527685140) (lf 138553901154406) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68723839311917) (lf 15101305045) (lf 3457321)) (node (lf 1335331) (lf 5704818693) (lf 1062977070778040484) (lf 3408225))) (node (node (node (lf 79187223900077411688054791) (lf 16644243480) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1925295) (lf 16040845519) (lf 811059)) (node (node (lf 7748434236364146507923) (lf 16644571200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11289668610479358230546) (lf 119311441764505) (lf 141303956119745)) (node (lf 972865490711117960) (lf 12685058221) (lf 6510338127) (lf 3506485)) (node (lf 55528894341157) (lf 5839052807) (lf 9076870068535266394278) (lf 3506535))) (node (node (node (lf 1677795333) (lf 15033172003) (lf 1677795333) (lf 1677795333)) (lf 15906218149) (lf 15101206673) (lf 2040055)) (node (node (lf 14295408787) (lf 2031811) (lf 14295408787) (lf 14295408787)) (lf 103915996881045) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 990879889287708812) (lf 1581121) (lf 1585320401457348688) (lf 3424585)) (node (lf 8412490009117514285188) (lf 180324605132808) (lf 893035) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 13758505101) (lf 123156577386536) (lf 13758505101) (lf 13758505101)) (lf 12819226767) (lf 1531274456545656852) (lf 1135045110511911098)) (node (node (lf 10268893331) (lf 15033262176) (lf 10268893331) (lf 10268893331)) (lf 12685107355) (lf 12839492374438441861204) (lf 3277083)) (node (lf 53330676293657) (lf 581699) (lf 59930162274341) (lf 3424599))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 1044931881915941000) (lf 6375989319) (lf 17248886993)) (node (node (lf 7674638256168252833928) (lf 15772057652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686313) (lf 119311441748119) (lf 210014909087806)) (node (node (lf 119307280507029) (lf 16913358972) (lf 119307280507029) (lf 119307280507029)) (lf 106115557187765) (lf 139103053717709) (lf 3195179)) (node (lf 811043) (lf 97926681115943859833552900) (lf 1892455) (lf 3514795))) (node (node (node (lf 10134610055) (lf 12080021539) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 6510223439) (lf 2023651)) (node (node (lf 46732801122323) (lf 14362001475) (lf 46732801122323) (lf 46732801122323)) (lf 1532083) (lf 136904298930389) (lf 3187075)) (node (lf 14698111123) (lf 9298023808194401697964) (lf 6376087639) (lf 3375425)) (node (lf 88255274414894044026257412) (lf 98531217821735768159698950) (lf 15638257893) (lf 3244397))) (node (node (node (lf 2751602697) (lf 15435874339) (lf 2751602697) (lf 2751602697)) (lf 1433647) (lf 6107603027) (lf 141303956299993)) (node (node (lf 14295441557) (lf 123159530176596) (lf 14295441557) (lf 14295441557)) (lf 846776247694688404) (lf 14832853147) (lf 3383707)) (node (lf 990895282853150860) (lf 1441187619047702576) (lf 1585320401323032608) (lf 3162443)) (node (lf 56628003282983) (lf 745549) (lf 1941739) (lf 3375485)))) (node (node (node (node (lf 1409359877) (lf 9664225296) (lf 1409359877) (lf 1409359877)) (lf 1333091880732508168) (lf 14027432133) (lf 7449731119)) (node (node (lf 3154255887) (lf 15771959336) (lf 3154255887) (lf 3154255887)) (lf 35737416622097) (lf 990910679573217476) (lf 1711436586065690716)) (node (node (lf 14429659287) (lf 126459138850916) (lf 14429659287) (lf 14429659287)) (lf 12550824091) (lf 123709890978005) (lf 3227941)) (node (lf 15100813465) (lf 1630403) (lf 1603340847750348836) (lf 3359067))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (lf 483363) (lf 7449731087) (lf 1071986469257216176)) (node (node (lf 3422740499) (lf 13087801408) (lf 3422740499) (lf 3422740499)) (lf 106114751733905) (lf 9076798002144061571270) (lf 17249050873)) (node (lf 88520954912905) (lf 139100906021045) (lf 9298167940976811344076) (lf 3178801)) (node (lf 1859747) (lf 125908377182341) (lf 13208364209366475784230) (lf 3424613))) (node (node (node (lf 13355901063) (lf 548899) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 6510223377) (lf 2056403)) (node (node (lf 46732801122309) (lf 15301640259) (lf 46732801122309) (lf 46732801122309)) (lf 33538661834773) (lf 1117015867454570708) (lf 3252619)) (node (lf 14832378011) (lf 4362592303) (lf 778319) (lf 3506497)) (node (lf 99517145063557) (lf 127008023044231) (lf 15638257833) (lf 3244399))) (node (node (node (lf 84122371432581) (lf 1335403) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 14430150867) (lf 140754200477912)) (node (node (lf 12147925125) (lf 15772319828) (lf 12147925125) (lf 12147925125)) (lf 12819161239) (lf 14698569883) (lf 3326223)) (node (lf 10551960982613844508694) (lf 1441187618913386528) (lf 123709622460577) (lf 3293515)) (node (lf 10847144907794593103878) (lf 1679555) (lf 1941613) (lf 3473789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12b249dc3cd0959 0x1aba49ec3d30a92 0x2506191893f8a76 0xc06180865b0611) (w 0x1c34184c7f10f61 0xbe24a2c5731287 0x79607f81e5069e 0xbe24a3c2d10609)) (q (w 0x1ae24a4c0ff03be 0x11d4257494b8d0e 0x9ac136816c929b 0x1a7c3248490929f) (w 0x254e32486b892a3 0x12ca4aac7fb0f79 0x255e38486f70f26 0x256e2a689598266))) (q (q (w 0x12ca04ec4290139 0x374173495d8a9a 0x25861a282f292bf 0x1dac4b1c8070f25) (w 0xf341f784b312cb 0x25a63fd87f892cf 0x25b634f896b8f5e 0x1804288896f8ae6)) (q (w 0x10a4212817492e3 0x196c33285ce92e7 0x182c01e83c292eb 0x1a44354849f0942) (w 0xc5c0ac49778902 0x1c224bcc16f02ee 0x25f6257897b92c6 0x6a4bfc651095d)))) (q (q (q (w 0x127c250803d01de 0x260e32f84a09303 0x11d424949858d52 0x3a407c801a930f) (w 0x262e40388049313 0x1a8c35c898d8fee 0x131a4c7c6870aba 0x2572260c4c10cb2)) (q (w 0x201435d44c7821e 0x1b04462495d8dee 0x1b3c46849918d86 0x1aa24c8c991123a) (w 0x163c2dd49938caa 0x265e07e84a0932b 0x26663c988070f0d 0x1de24cdc7fb0eb1))) (q (q (w 0x201c3d6499d8fea 0x15d44d0c805133f 0x26964cc84949347 0x1fa637b87e90ca5) (w 0x269e37b88050d71 0x1fc43a549a98eae 0x1f343f387989357 0x26be326859c935b)) (q (w 0x1ebc4d8c7fb0f11 0x26d630585ac9367 0x12b44cfc99f0f25 0x26e64ae87ac936f) (w 0x1ed24ddc6f70e8d 0x26fe3af89bd8f6e 0x266c3a449c18aea 0x1ba43a482e89387))))) (q (q (q (q (w 0x271e34386b4938b 0xba24e4c7f10f15 0x272e3c786ef0e9e 0x15da4e6c6490d69) (w 0x273e3c486e90f5e 0x1eba4e8c9a30d71 0x1a1c35b49d38ff6 0x275e3ac837e93ab)) (q (w 0x7640f0892304a9 0x201c3ab49d98372 0x1bdc3ab837c93b7 0x277e35b89dd900a) (w 0x9524f0c8070fed 0x196c17949e383b2 0x279e07a814493cb 0x24024f4c2b304a9))) (q (q (w 0x1ac24f5c8b901fa 0x198435549ed8c16 0x1cec3d5877e93df 0x19fa4f8c24107f6) (w 0x81418349f38cda 0x27de337867e93eb 0x3c44fcc2d505e5 0x27f61ac830493f7)) (q (w 0x1cf24ffc3470d59 0x128239ec2410dce 0x8141804a0188fe 0x2816327859c9407) (w 0x952503c3530d59 0x152c2ba4a098d26 0x3d407b88aa9417 0x283e29d84a0941b)))) (q (q (q (w 0x28462938539081d 0x952509c2d105e5 0x1fec3a44a1584ca 0x2214477801a942f) (w 0x286630886b091df 0x1edc3a74a1b8a7a 0x272c24a4a1d8f1e 0x1f043f3878c9397)) (q (w 0x28862ce8495143f 0x81c511c6730ba5 0x289e1a982f2944b 0x8041804a298206) (w 0x289e1688a269457 0x276c4024a2d8206 0x28c64ee86ba945f 0x125a519c9dd1295))) (q (q (w 0x1edc3c749cf939e 0x28de2878850946b 0x28e60dc81bb0465 0x1f1a51dc5ff0d61) (w 0x28fe3dd8a3d900e 0xc1a520c68d0d71 0x1ae2521c6590cce 0x1a442814a458c96)) (q (w 0x29263288494948f 0x281a39dc73b0481 0x112c3144a4b8a6a 0x293e33a8306949b) (w 0xe42528c1bb037a 0x1ff2529c19d069a 0x26024d5c2e71356 0x1fc43fe49819422)))))) (q (q (q (q (q (w 0x295623f89809423 0x1a8252bc6870d45 0x1a8a52cc5ff0d0e 0x16bc47c4a5b8a0a) (w 0x26364c686a094bb 0xe1a52fc75706f1 0x1fe2530c2910516 0x298e1bc899b9336)) (q (w 0x29963a487fb0e55 0x53a533c0d10295 0x1fc43ad4a6981e6 0x1a543344a6b8e5a) (w 0x29be2a584ac94db 0xb9a538c6f70f26 0x30c00d4a738ca2 0x127c25084c3007a))) (q (q (w 0x13d623f84f509f6 0x29d62a581910ae5 0x18841fd899d0fb9 0xf8253bc361133b) (w 0x1840dd839f14aa 0x29e63f8879694ab 0x19ac3404a7b9016 0xd8c1be4a7d8b8e)) (q (w 0x254a540c19114ff 0x1fc43b74a8386c6 0xfc4543c7b1150b 0x902545c5751513) (w 0x204a546c36506ce 0x1fbc36e4a8f80ee 0x2a4e00387391523 0x1cb254ac35104a9)))) (q (q (q (w 0xcfc54a4a978fe2 0x2a561b1894a867f 0xfb43b586f7100a 0x2a66421854b078e) (w 0x2a6e2a5880b1529 0xfec0038a910ef5 0x1c423d80c11523 0xfbc25684b300d6)) (q (w 0x2a6c375876f0f2e 0x20cc1e38a9908b6 0x210c2a5883d1096 0x1ad41b0862080e3) (w 0x1a54cc6871296 0x2a7641e8833022a 0x87254fc5ff0d41 0x1b7c36e8a9d0056))) (q (q (w 0x11ec06083fb0ef6 0x1cb43cb84ad0966 0x116c1f58a9b0dd6 0x152c41e884b03ea) (w 0x2a1454d4aa190a2 0x1a7a011c02307e2 0x105c20c86f70fee 0x1dec54c83fb100a)) (q (w 0x1b7436d86df0fba 0x11ec0608a9d0db2 0x2144343883d1096 0x1e5c3758a9a8183) (w 0x12b406084b29537 0x1c455080231536 0x2144421854b078e 0xc1418e86968047))))) (q (q (q (q (w 0x20da038c2d90cd2 0xe7c1f0842d0046 0x1afc41d820700c2 0x133433e85b70d9a) (w 0x8e2e3866b14fa 0x1a8a060c96d0add 0x25b62bb896b92d6 0x166a4f1c9e305e9)) (q (w 0xb4417a4a7d8c8e 0x2a7653887869537 0x1db2550c3ad0922 0x1a02551c7890ff6) (w 0x2a9e2548aa589c2 0x2aa62e385690cd6 0x154c2ba4aab8046 0xd041aa8254955b))) (q (q (w 0xa4e14980a4955f 0x1ae2558c1cb0b39 0x154c4e84ab39342 0x1b924e8c3630322) (w 0x19342cc46e58dce 0x1e243de84910dcf 0x154c54c4ab58dd2 0xfec3bc86db0fba)) (q (w 0x212c2db849108ee 0x1b3441d850f107a 0x3b400d46db9012 0xb4454cc2f301fe) (w 0xc8c1968839156f 0x2aee16b86689573 0x103c12a84850d2a 0x211c2d6860d0c1e)))) (q (q (q (w 0x2af642683a5075a 0x1ba422d84570db5 0x1ff4375878b0ff2 0x1b3441d8ab90d46) (w 0x2af41f6850f0d0e 0x1a8c3fc86e90eda 0x19ac1e3839f1572 0x17242e380610376)) (q (w 0x2104287884307b2 0x1b3441d8aab0046 0x82c35f88510d0e 0x1b6e4b187f68047) (w 0x27e2555c7b70f35 0x2af600d89f981da 0x86255fc0ed144d 0xb5c12a4ac18396))) (q (q (w 0x2b1607f8a269587 0x15cc35183731295 0x1bac3d687f71016 0x12b43c987970dee) (w 0xdce287868708ea 0x1bdc40285530d71 0x274e4e98748958f 0x19f2564c1cb0b3d)) (q (w 0x2b362e38acb8cd6 0xda41c540238046 0x26de4db8572959f 0xde2568c3ad118d) (w 0x2b561738ad39386 0x15ca56bc96b0ae5 0x133433d4ad9933e 0x2b764cd86a095b7))))))) (q (q (q (q (q (q (w 0x256a56fc32d06fe 0x2b860c5895b821e 0x2b8e321829b06fd 0x222c4adc07912b5) (w 0x2b9e3db877295cb 0x2bae1f88ae98e62 0xfc2389c6f30e25 0x81c4494aed80f2)) (q (w 0x2bc603c821c95df 0x1242575caeb0439 0x27243fe4af3875a 0xe9434f849715eb) (w 0x2bde2d785b10bfe 0x1e3c35186490925 0x1d3c37586ef0ffa 0x1b74003474b8e96))) (q (q (w 0x1e2c24946df8dbe 0xb9c3fe86510dd6 0x124a57cc74b0d46 0xe2254ec475153a) (w 0x18ea57dc2910516 0x7d410e4afd88e2 0x25164a2813495ff 0x2c0603c818b0aa6)) (q (w 0x15ca581c4550c85 0x107c1e04b058aa6 0x2c1e2d7863f007e 0x103c536c48514d9) (w 0x17dc307860d04aa 0x2c2e03c83ee9613 0xeb44584b0d9116 0x3741968af8961f)))) (q (q (q (w 0x2c4e39e87e49623 0x1a7c22a85ff0c7d 0x1ebc3fe8b158aee 0x1e243c586e90dd6) (w 0x41c0974b178a1e 0x2c6e20c869e9633 0x1b5c3e983ad0c0d 0x15142a783fb0eee)) (q (w 0x15cc19785ef0832 0x1fe43da86a30d3e 0x1d643af86e90dde 0xe54287868706fa) (w 0x2c7e22a863e963b 0x1bbc3fc87b51629 0x143c3ac875f0dd2 0x2ade55b8b0e962b))) (q (q (w 0x2c861d281bb0b5a 0x2af255bc1bb156d 0x8744454abd83d2 0x70455e820707d6) (w 0x1ebc2bb8ab70b62 0x1a7c3fc86e90e56 0xde41918b210bfe 0x6ec58e829b162a)) (q (w 0x2c441d2819703ea 0xc1255bc6870a1e 0x2af60dd820b1586 0x183c34085f7097a) (w 0x17242e3866b0b5a 0x12f43404b15874a 0xd6458a8b0f128e 0x19ac1cf8b11156e))))) (q (q (q (q (w 0x17242e585c700c2 0x2c2255bc50f0d0e 0x6ec1058abd05f6 0x16b2584c5f70c1e) (w 0x100c0384b07960e 0xfc00d83c10802 0x2c2458ac5ad0b5e 0x1a0425e84b5163b)) (q (w 0x1840dd866b073e 0x12341ec85c90b8e 0x1dbc1f64b218d32 0x1dbe2bb87b10dd6) (w 0x2c8e287863f08aa 0x251c2fe831d04a9 0x7b60f682d10cd2 0x7b2592c0d1092d))) (q (q (w 0xb4417841ed84ca 0xcb422f881a964f 0x1e2c37587fd0d46 0x2ca628789cf092e) (w 0x15dc184c3090e59 0x206c03c845f043e 0x2c9c59480dd1116 0x65c28782bd04ce)) (q (w 0xc743344b298536 0x95455e82d71657 0x22da596c20b0376 0x17f43348b1105a2) (w 0x2c8c0f68b29165a 0x19ac1e384bd096a 0x172c2e381f50376 0x81c0cb850f0b92)))) (q (q (q (w 0x1bcc39941ed8416 0x252416a801a8e67 0x7b43404b2385e6 0x2adc34385c70cd6) (w 0x80c12a41ed9642 0x19a418e836c9653 0x12f410582d1128e 0x17242e3866b0d02)) (q (w 0x2cbc2cc88b0965f 0x1bac239864d0f7e 0x1a7c58b87fd0922 0x2c440f685ff0c6a) (w 0xdbc0cb8ab71642 0x2b3401185cb0b8e 0x22920f6c50f0d0e 0x2ac44464ab78d9a))) (q (q (w 0x2c2c44c4b178d9a 0x1bb43b687c1162e 0x125c3c4878d0dd2 0x2c3258bcab701ba) (w 0x2bdc37480dd0eda 0x2cb434f826f0ff2 0x12f458a85f70bfe 0x11cc3268b170d02)) (q (w 0x6ec33583c7073e 0x1a642e485c700c2 0x2c36103848d0d0e 0x1a0425e84b51629) (w 0x1b344464b15873e 0x1e24374876d1616 0x81c1e38b0d0922 0x2c5e3668ad0961b)))))) (q (q (q (q (q (w 0x9bc25e84b51659 0x16b42d886810bee 0x19ac58683a5162e 0x2c3628785c90b8e) (w 0x902379c6f30ea1 0x2c3401147519526 0x1a7a549c1ed159a 0x79c5934b0d8bfe)) (q (w 0x1840dd8b14962f 0x121c0908b2c962b 0x16c40f381e90036 0x2a6a590c1bb0cd6) (w 0xe942d5849701a2 0x1ff4375878b1642 0xe7c2fb85ff0d3e 0x143c2e485c700c2))) (q (q (w 0x19ac58a8a930d0e 0x1a6424685c90b8e 0x2c5654385768f17 0x2c86325874b05cd) (w 0x2c46588832d01ba 0x902597c88d1116 0x192434f47398e72 0x2cc63c387f70926)) (q (w 0x1db41038b0b1119 0x2b4424b87890dd2 0x2cce28783c70d9a 0x95259ac77b07f5) (w 0x7b45994337866e 0x2cce3c58acd0046 0x2a6a59bc3451425 0x193459cc59d0382)))) (q (q (q (w 0x1ba43c487bd0922 0x223403c83ef0eda 0x231c068850f078e 0x9523dec6cd15a2) (w 0x2c8c19ec34f067a 0x1b3446687bd0406 0x6ec1cf81ed1526 0x3443c58acd00c2)) (q (w 0x1a920f6c0231666 0xc644f1478b9336 0x1a8a3dec5fd0cc2 0x1e243fc84910c92) (w 0x198417b49e38dd2 0x19409a4a93940e 0x1d243fd870a9647 0x2cee4aa876c9667))) (q (q (w 0x1d243c48a4905d1 0x25543954b3d8dd2 0x2d0601d82f2967f 0xbca5a1c0330111) (w 0x1afc5664b4584d6 0x2d2606e82e8968f 0x1c3c5a5c7e70ee1 0x2c25a7c135169b)) (q (w 0x2a8c24a4b51814a 0x2d56048817696a7 0x2ab25abc75b06f9 0x1d440c4aad8316) (w 0x18542d74b5980f2 0x2d7635f867c96b7 0x12425afc9b10e15 0x1b540034b618a1a))))) (q (q (q (q (w 0x19ac58e46d58dae 0x2a6c45d46d78376 0x87406880dd0382 0x1bbc3878731026a) (w 0x2c2c3b887730dda 0x12d436b8927075a 0x228c03c8681097a 0xf1c1cf8197040e)) (q (w 0x171c03081f50cd6 0x12d61ec848d0b92 0x12d446886cd1599 0x7b601181ed168e) (w 0x82c168833d1531 0x1b5e0658668896b 0x1c3c376c7e70e5d 0x72c2d889268ddf))) (q (q (w 0x11d4537472f8382 0x15a43358aa48ee7 0x7b60f6848d0b8e 0x12ca1b9c54b06e5) (w 0x1bcc5a44a99820e 0x124c5af812e954b 0x6c40da8b48963b 0x6ec1cf84b496c7)) (q (w 0x6ec25a4b6580c2 0x2d9e0c58132896b 0x1d6c386c7f10e19 0x29fa5b5c12f16d3) (w 0x152c4db4b6d8eb6 0x2dc61cf83e096df 0xa1c310835d1625 0xba25b9c6b50d72)))) (q (q (q (w 0x1ac25bac1351666 0x276c3c94b778a76 0x72c57549db86fe 0x34428284a095d7) (w 0x2dee1df85b096f3 0x4ca5becb690265 0x102425a4b7f80f2 0xe7c34084cd07c2)) (q (w 0x12d62e380610cd6 0x2d925c0c54b0ae5 0x12d60f684b511fe 0x4d252ec1c114b9) (w 0x2bac47c4b6581b2 0xe7c31f8b0708aa 0x72c10e4aeb878e 0x2c1c58488f8960f))) (q (q (w 0x1c2c3958133020e 0x17fc35087f90dd2 0xcb403c81f50cd6 0x2c2634386cd1182) (w 0x1cb45838a5d042d 0xa6c1bf875b0dd6 0x65c1968b0915d6 0xe7c03c86cd1182)) (q (w 0x17242e585c703ea 0x2b3425a88ab0046 0x23d41ec8b471206 0x7b457781ed1552) (w 0x1bae466898083db 0x2ca396c06116e1 0x192c3514981812a 0x1d243fc82e714bb)))))))) (q (q (q (q (q (q (q (w 0x133452a46e98dd2 0x1e44ac472d8e5a 0x12cc4cf85748e93 0x29565a681328ff3) (w 0x8c4adc3c712b5 0x1b344618207111a 0x1baa554c0230316 0x2aa41ec84cd08fe)) (q (w 0x1840dd839f0d9a 0x65c4ad46eb83da 0x81c45180230dd6 0x1cb24adcb471222) (w 0x2d1c49b895b07b2 0x1334340472d83da 0x7b42e3866b12b7 0x2aa61b1837883db))) (q (q (w 0x20141b185531295 0xa6c52c863e95d7 0x1bdc3ab87f706fe 0x65c2e585c715d6) (w 0x4d22e5c441065a 0x172c01146f780f2 0x1e458345cb8e5a 0x29662a588948e5b)) (q (w 0x2bae24182d90cd1 0x2bbe284847b16dd 0x65c2e58ae51159 0xf6425a8023078e) (w 0x2232011c2070dd6 0x8c33e44b5840e 0xf82011c5c70cd6 0xf822e5c39f15b6)))) (q (q (q (w 0x184011839f03da 0x7b626d86808047 0x1bae01185c70cd6 0x22ea4dfc9bf0aed) (w 0x45c2454ae58d7e 0xc5418c89470cd2 0x2a6c179826b04aa 0x2b944c482d10416)) (q (w 0x13541f08409080e 0xe7c33581bb0d02 0x8c2e485c700c2 0x171c335867d0dd6) (w 0x2b96403876a8dd7 0xc64190853f02e1 0x52229fc5690d26 0x167a584c0d10336))) (q (q (w 0x1a025a3c7b70f86 0x171c3358b4d89aa 0x1e643b94b838046 0x1dc61f687710fce) (w 0x4ec29f4b85875a 0xec2458669165a 0x9540f582d70016 0xe942d685b10c1e)) (q (w 0x6ec5c289270ee2 0xb742e4839f078e 0x19ac340820b0dd6 0x81c48880230b8e) (w 0xfac397821c8a7f 0x1fc0f5472f874a 0x16c431a860f016a 0x1fc05747718b5a))))) (q (q (q (q (w 0x249c3b883c10072 0x1b74003806b160e 0x37c1fd877b0fde 0x124424a850701ae) (w 0x1ca43c3819b0e5e 0x20c43b98793100e 0x11d429f845f08b6 0x23c449a89111146)) (q (w 0xff416e81bb110e 0x10b42268441080e 0x2e0c030839f07c2 0x8c10385c70b92) (w 0x14fe37581f5078e 0x2dba375c15506d9 0x1afc29f472f8322 0x1dc635f89028a7f))) (q (q (w 0x171c335867d0a7e 0x10245a683e08a7f 0xe7c33581ed0a7e 0x14fe01185c700c2) (w 0x190a596c8070e51 0x1d5c5404b858d7e 0x2b5a5c3c793100e 0xb925c4c32d0322)) (q (w 0x1d2c1754b8b95a6 0x219c1d68ab08e97 0x1f541208607036e 0x18843ee87f50e6e) (w 0x98c19483670866 0x1ae435a85ef082a 0x202c34f86a30ade 0x1fc43fb87ad0f76)))) (q (q (q (w 0x12cc3c98797100e 0x2c4a3eac5530d0e 0xa1c3298621036e 0x98c19482df0866) (w 0x15bc35a894b0bde 0x202c3f6869f0d46 0x1fc43db87f70f5a 0x1e4c3cb879b100e)) (q (w 0x1a1c23a8773153a 0x11fc26142df8a1e 0xc8418f86688f37 0x2c4e2a582de863f) (w 0x2e361cf840907c1 0x2a3408382571579 0x1e4c4a584b306b2 0x1eb43db8807101e))) (q (q (w 0x1f743104a8d8f6a 0x1ad44a587f506ce 0xfec4058779171f 0x1e5c28885090fe2) (w 0x23f434384b30faa 0x1de62a982df11a6 0x1f561b186cd1181 0xfec288845b0add)) (q (w 0x1c36e87ef0ef6 0x11ec038801b003a 0x1fc43cb8a6f08e6 0x1a643ea86b91016) (w 0x234c47e85530d0e 0x454089810710ce 0x1cdc4078b8e80e3 0x1c43da8a8d0f6e)))))) (q (q (q (q (q (w 0x23f443388930ef2 0xf1c2db81bb05be 0x154c29f86870b92 0x101c0f68207171a) (w 0x171c33583e1085a 0x1c6030839f0046 0x143c5c486cd1185 0x19ac0f6807111ea)) (q (w 0x14fc34380230b8e 0x171c3358b4d0aa6 0x29e425640718046 0xc5e18b835685bf) (w 0xdfa2e4c1070961 0x254c24846dd8546 0x14fc1e383728ef3 0x171c01181ed1156))) (q (q (w 0x1c45c188ad0cd6 0xcda038c071156e 0x82c19e43378686 0xe7c1f084090376) (w 0x284c0388b8300c2 0x1c401181bb1312 0x122a011c39f00c2 0xd2412a40718196)) (q (w 0x8c56643e18672 0x14fe26d867a8047 0x1dee2d884270b5d 0xdfa3cbc3a5094d) (w 0x11fc25147b596d6 0x262640387ba8fab 0x1ae2546c18506f1 0x2b362ae8ab786c6)))) (q (q (q (w 0xba45c1c64f0b35 0x2e3603c821e9713 0xe4407f826503dd 0x6941a282f305e2) (w 0x23ac0388668971f 0x1c62fe840d0bf6 0x2e4600b80130249 0x2e4e1e6855d0965)) (q (w 0xbc24f9c4d113e5 0x9a4355866104ca 0x2e5e4c48804972b 0x19fa5ccc7f11015) (w 0x1b2c33e4b9b89ae 0xdb25cec66b0bba 0x17425cfc243048e 0x2e8633585d90b22))) (q (q (w 0x2e8e00580090249 0x7c40f7826b1425 0xfca5d2cba31722 0x28443df4ba79546) (w 0x1ccc10d4a118d42 0x2d065a08b269753 0x158425f4bab85a2 0x121c2624bad890a)) (q (w 0x12525d7c6750242 0x4844774bb1935e 0x25344cc84929767 0x2ede1d285b2976b) (w 0x1f1a5dccad10929 0x26b425849e193c2 0xb4c0f782f09777 0x1fec3e44bbd848e))))) (q (q (q (q (w 0x27864f085ba977f 0x2f0602f8061060d 0x23ba5e1c1c105f1 0xbcc59380c30076) (w 0x2cec1f74bc585a2 0x186c30e89f09677 0x2f2632685c0978f 0x173a5e5c96507dd)) (q (w 0xcc17a4bcd8b22 0xf825e7c0f9029e 0x2f461c7839106d6 0xabc12a83e1159d) (w 0x1efa567cbd10576 0x1edc3e147bf8fe2 0x20164dd880497a7 0x1f2a4ddc5ff0d55))) (q (q (w 0x1f9c3e64b999732 0x1e265df87888f9b 0x1622528c11f14a1 0x16125dfc4630ac6) (w 0x1f1a5eac5610a46 0xf1c2ea4b2d965a 0x2f661ac894a97af 0x1e3a5edc55d1221)) (q (w 0x171c183478f968e 0x41c1834b47898a 0x191c35c4bdd83ea 0x1f063f387c097bf) (w 0x1f9e0a680310291 0x2f8633585d90d01 0x1b2c5f1c5dd0d05 0xa2e145838e97cb)))) (q (q (q (w 0x1ab45f3c66105e5 0x124424a850501a2 0x19844dd859e97d3 0x26ee17c82f30382) (w 0xda41b582bb04a9 0xc0a5f5c38b0722 0x14d43564bed8416 0x2fc61b4825497df)) (q (w 0x16725f9c4cb0f35 0x18642e64bf5874a 0x2fe60688bc297ef 0x1e4a5fdc60b0d55) (w 0x12c42ce87939312 0x26262c783cd075a 0x28525fec6c91495 0xbe41698a15851a))) (q (q (w 0x128a5ffc39105e6 0x108c2c54c0181fa 0x1b9637280069807 0x16442eb86710ba1) (w 0x301e03b83f2980b 0xc0a604c2af066d 0xc1a145c36b0516 0xdac19b4c0b841a)) (q (w 0xdb2606c391071e 0xd8c4c74c0f862a 0x304e0f482f49823 0xc1a60ac2950605) (w 0x305e16889470522 0x163c2de4c1984aa 0x2fb63398bec9837 0x303a60ec673128d))))))) (q (q (q (q (q (q (w 0xbd2607c947182e 0x2d4c1f74b45968a 0x307e18c866896a7 0xdec3b0c7630ec1) (w 0x11bc05b4c219022 0xf342c785c09847 0x2b3453d84ae984b 0x30a63438c278aba)) (q (w 0x303c1794c2b820e 0x1b3c4fb4c2d85a2 0x2f4e5e98710985f 0xfba618c0c50cd1) (w 0x30941d687c715ca 0x2b9602e83028f8f 0x1f2a619cb990d75 0x14b425047cb8fe2))) (q (q (w 0xd2c19d82548fe3 0x2fde1e38bf6986b 0x173261bc5d51259 0x11d45da4c398b22) (w 0x30ee30c85d4976b 0x30f625683cd1259 0xb7a61fc0350945 0x1c7216fc80b0aba)) (q (w 0x26344a5471d8ec6 0x1e3e3c78490931b 0x2772620c6871599 0x2faa4eecc4106c6) (w 0x16ca604cc0d1812 0x310e3548c0d8cba 0x2ffc33085f70d55 0x2ffe1a3838b05e6)))) (q (q (q (w 0x252a622c3ad124d 0x9b40f74c478aba 0xe404e4c49806e 0xa4e02c8292813b) (w 0x1a5a624c1b91891 0x17e431446978bfa 0xf8e1cf83e28c53 0x122a2c9c3a30b25)) (q (w 0xe741e0448b8742 0xf0e1ce83c28783 0x83a1e2c39d0789 0x17dc30b420f8376) (w 0x7be0dc81ee8c2f 0x7c20f5c1b903d5 0x6e40f941f18372 0x29362fc8a4c83e7))) (q (q (w 0x2b6a625c66f128d 0x19bc33e4adb8cda 0x256e336895a989b 0x258250ac1b91429) (w 0x17bc304496181ea 0x181e2f786068c13 0x7fa0fec1b303f9 0x6d416741ff8366)) (q (w 0xede1ca83b6859f 0x74a1ebc39707ad 0x17c431041d38362 0x7560d881d48c43) (w 0x2e4a0ebc1b103ad 0xd445ca4b93821e 0x2af63398abc972b 0x25da5dec2511779))))) (q (q (q (q (w 0x102c27a49778816 0x2f1e2f88bc689eb 0x1a55cc83f1571 0x1b6400346e38dc6) (w 0x1e37080068db3 0x13a016c6f10059 0x1cd4120404f8dea 0x90639b82408dc3)) (q (w 0xfea167c745059d 0x1df41fd46f18eee 0x1cd63bf83fa8deb 0x13ba1fdc78107f5) (w 0x1e8427747378f3e 0x1d163f5865289df 0x1c6a329c7ed0ca5 0x201c027471b900e))) (q (q (w 0x1cde4038736809f 0x1c423a2c7fb0e89 0x1edc27747118f6e 0x1c063b1870089df) (w 0x1b82016c7630059 0x1fcc37846e18fe6 0x1b663fa86d88de3 0x1c7a120c7f50481)) (q (w 0x1fbc391471f8fde 0xb3e3f782ce8e47 0x1bd2003c7e1000d 0x1eac3b246f58fc2) (w 0x1d963d587a68ec7 0x1cd2371c7ab0dc5 0x1d5437f47358f56 0x1c663aa87188dff)))) (q (q (q (w 0x1c1a393c7550e4d 0x1d5437d47078eaa 0x1d0e3aa87428df7 0x6a3aac8eb0035) (w 0xe8400d4405880a 0xe761ce801a8743 0x6a3bbc8610035 0xe4c00d477d91d2)) (q (w 0xe7e1cf801a8727 0x6a1d1c3a30035 0x102c00d43ff87fe 0x1dfe448801a8817) (w 0x6a3c0c8e10035 0x22fc00d479f91aa 0x1e9e479801a8f43 0x6a3d5c8d90035))) (q (q (w 0x20fc00d47b791ca 0x1fae46e801a8fc3 0x6a3f6c8a90035 0x64207401b9042) (w 0x1fbe432840e8033 0x103a007c00f081d 0x22043f74015802a 0x1d564408754881f)) (q (w 0x1dda2c9c1bf0b25 0x21fc3be4777835e 0xe4e43183928efb 0x1dfa1d1c1bf0745) (w 0x21d43c0477f90aa 0x1e7e434879e8f03 0x1e9a3d0c85d0f41 0x21b43d547a79112)))))) (q (q (q (q (q (w 0x1ede43c87b68f57 0x1faa3f0c8350fc1 0x21643f647eb90e2 0x6e40b801a8fdb) (w 0x25da3f7cabd0601 0x195427a47f38802 0x1fd641a8ab889eb 0x1e823fdc1cb1711)) (q (w 0xb92403c11b022e 0x1d4240bc1cb140a 0x724410c2cd0596 0x7ba41fc2ed05ce) (w 0x218617a8b450066 0x205e50b8955102d 0x3c00a801911dd 0x45c1ce48659266))) (q (q (w 0x45c47748818236 0x2e0c17248918236 0x22fe33985d09153 0xb5417a48d5840e) (w 0x10644f848d983c2 0x166c2ce85ef04be 0x23861e688b291bb 0x12cc23e83cf0dbd)) (q (w 0x77c17a48e5895e 0xe82475c2d111d3 0x1602479ca43040a 0x120c1ce497788c6) (w 0x46c08b87ec940b 0x2af610385ce9573 0xe2c15682b917e1 0xdac1c74b838722)))) (q (q (q (w 0x2e0c61a82ad1713 0x313e1d284a497e3 0x2b2628c32306fd 0xbc214bc28d052e) (w 0x2ef65de82d30076 0xe2c5ca828d04aa 0x2a425cacbff0722 0x125a548c47908ee)) (q (w 0xfca5afc13516be 0x7042ce4b15962a 0x34432682f918a7 0x26c44aa84970922) (w 0x26c452482e698ab 0x9a45044a49942e 0x2be2134c6b10d5a 0x133433f4a099642))) (q (q (w 0x7e43a84af98cda 0xd1c5ca4b2183ee 0xec13781ee972b 0x1ab433082f105e6) (w 0x2ef41794c578d62 0xab412a4c5985a6 0xd641c34c5b8572 0x29062a28a4098bb)) (q (w 0x15ca62fc65f0989 0x1d4c19a4c618a8e 0x6c410c43358dc2 0x316c4174c638366) (w 0x2f12632c8851266 0x26842b94bc58246 0x141c2a28a4118cf 0x354084812e98d3))))) (q (q (q (q (w 0x31b6283849098d7 0x124a630c50718c1 0x1eb44d8898b12a6 0xbda637c5730f5e) (w 0x1ab2638c0d10382 0x31c41104c738d26 0x31d654b870d026a 0x7ba382c0070e09)) (q (w 0x1e8c28d4c7784ca 0xfc1e14c798de2 0x31f603c822098f7 0x40c2504c7f8382) (w 0x4142504c818a76 0x5400c87a09907 0xeb41f94c85801e 0x2540564c8780f2))) (q (q (w 0xd961b286b89913 0x4ca645c68f0aa6 0x21ca646c067021a 0x323e0d881b70b36) (w 0x5fa648c98b0e11 0x15da649c8110e3a 0x1d4c1994c958a1e 0x1d4e16882f68667)) (q (w 0x129421480390785 0xdf264bc10302ee 0x1a2c3514c9986be 0xbdc3338c969937) (w 0x2eca64bc1771892 0x9fc35b4bb38246 0xe542484c9d84f6 0x9fc35d4c9f8732)))) (q (q (q (w 0x34409a4ca184f6 0x4cc024821c9947 0x3296399871300ce 0x1822653c18b1609) (w 0x2bca654c6f10fa6 0x17bc6544cab88ee 0x32b60e0821c9953 0x1cfa657c6210d69)) (q (w 0x1e0a658c2a70dc2 0x97c30447838de2 0x32d601481349967 0x32de1cb83951615) (w 0x1ce265cc5f30b35 0x1e9a167c311059e 0x1d12188c1230242 0x6c410e4cbb8b1e))) (q (q (w 0x96c3524cbd8366 0x18041d98ab4997f 0x330e1938c9a9983 0x1702382c70501c9) (w 0x9e460d4cc58096 0x36c09a4cc784fe 0x13c3844cc980da 0x10dc21e85ba809f)) (q (w 0x32d60368cb4887b 0x1662662c0491989 0x54c0c04ccb8b1e 0x333e1a38b26999b) (w 0x1b7c3d280d50a35 0x1ab2668cb350dea 0x1cf43ed4cd38cc2 0x1ad266ac5ef1966))))))))) (q (q (q (q (q (q (q (q (w 0x1ae266bc5f50be2 0x166266cc35d0d1e 0x54c0bf4cdb8836 0x32ce3eb8cb299bb) (w 0x129266fc58f1989 0xc3c0c04ce188fe 0x1b7c39c835b06f2 0xc8c1bc4ce3991a)) (q (w 0x339e2ff86a899cb 0x153c2ba84330d69 0x32e62f78cb899d3 0x33ae301825b0d41) (w 0xfc2676c35d06f1 0x2ec3824cef88ae 0x33ce01f839c99e3 0x90267ac69d0b3d))) (q (q (w 0x7fc1bc872106b6 0x16742cf858f0d3a 0x32e40368cb5043a 0x32d61938cec8b3f) (w 0xfca65cc27d1999 0x29f46754ccd88be 0x34417b4ceb8c06 0x3294638813499db)) (q (w 0x1e02638c71300ce 0x32960078019002a 0x88265fc25f197d 0x33c267bc1cd00da) (w 0x87c09981350092 0x1c440974c6398c6 0x33ee08287a699f3 0x33f609a86ef0441)))) (q (q (q (w 0x88267fc64719d1 0x12925fcc13517f2 0x340e23f8d018206 0x33ca682c3590d71) (w 0x33dc6314cf38372 0x1c4c3998bf898c7 0x32164668c8497f3 0x1662683c7df0c41)) (q (w 0x1ada684c5ef0be6 0x316412a4d0b8d1e 0x104420a89509a1b 0x1cd43ec86069a1f) (w 0x344e3f286209a23 0x33246468c6b0ea1 0xa743b08713196a 0x10c44f84d158542))) (q (q (w 0x15cc6308cc31a1e 0x1e443dc88030aee 0x143c150829d1a2a 0x34562ff86449a1f) (w 0x31ac1af832f0ea1 0xdfc65a8cc9191a 0x1ee43b0871306fa 0x4ca3a8c50f0ae6)) (q (w 0x34662b98d179286 0x346e14e82a10e75 0x3476312820b0b9d 0x6400780150f55) (w 0x40c5094d1f921a 0xdac1c44d21868a 0x1c140e0859e9a47 0x31c43a9829d0542))))) (q (q (q (q (w 0x1ccc3b082dd17f2 0x4d405d876d12aa 0x167e3ba87130266 0x564008808916a1) (w 0x9941fe8401105e 0x115422f8243048e 0xfcc0ba81ef0786 0x1d4c2cf8c49007e)) (q (w 0x23b44418211024e 0xe9416888cf124a 0x141408180791a06 0x167e2878901121e) (w 0x15d43a9ca8707e5 0x1c3454b8c62950f 0x32d25a8c37f0eb6 0x27c43ba8c638ec2))) (q (q (w 0x14442b5854f07e6 0x26a465a4d258a12 0x2a1c22b89f106ba 0x2d4415086871a4a) (w 0x167c191833d04ee 0x240468183a500f2 0x141428785110a12 0x24c4441888505ba)) (q (w 0x243c49288ed1266 0x266c65a459f919e 0x29ac10f4b519986 0xc8c52b4d2586fa) (w 0x29fc1b8894a9a4f 0x1ee43d687611316 0x1a1c2a9857315ae 0xde21b8c8cf0b3e)))) (q (q (q (w 0x31445fc459f8ec2 0x2a242bb4a7f8ec2 0x2fe60fc85c09513 0xc2a628c9a906f1) (w 0x1dd45cf873315fe 0x70401f83ef03de 0x40c68182f7074a 0x84426483c706a6)) (q (w 0x141416886751272 0xc3c19a4d2988fe 0x1c6c3ad817f06f2 0x4cc384870d06c6) (w 0x34ae4988883020e 0xe943898ca319c1 0x328e2ba8a870f72 0x159417b83fd18f5))) (q (q (w 0x139c1a981031a06 0x328c209845718f2 0x24c42b4848d1a52 0x1414168893911da) (w 0x1e414e82a11a56 0x334263dc2dd119e 0x1c4c63881351992 0x31c440886b898e3)) (q (w 0x115c4f8835d0d1e 0x141c1d68a8706a6 0xa8463d89010a1a 0x23b44988883053a) (w 0xb4403c89251272 0x31d45b64c71919e 0x31c403c893906a6 0x2825b6c8cf05a2)))))) (q (q (q (q (q (w 0x1b6467186fd0876 0x2c5454483b10096 0x4d405d871d0ec2 0x15cc3dc87130266) (w 0x33644f8443b80f2 0x5d40a8873698e3 0xbdc1b18c4912a6 0x1a344c583530a76)) (q (w 0x31d623b84908e6f 0x31c439b8cab1201 0x34421d845708b6 0x4d4151829d0542) (w 0x1c4c53f89b11316 0x15cc3dc87af0f5a 0x844168855316da 0x243c47689311106))) (q (q (w 0x24941b88939119e 0xcfc686437180f2 0x1c343ad83788877 0x29fe5b481348e6f) (w 0x2db629e852910c9 0x1aba63dc7131991 0x2d2c1f94cab8d26 0xec41f74cd98e1e)) (q (w 0x143c690890099c7 0xc1c0e08afe9a1b 0x4cc068810705f2 0xc8c3898733026a) (w 0x34342b98ad70f72 0x1a1c2a9867505a2 0x343603c8371121e 0x8740fa8bc5060d)))) (q (q (q (w 0x70409a870f0dda 0xb445138ccf01a2 0x343449c83470cea 0xdc61b8890f00f2) (w 0x9525e2c6190d69 0x1a4c2e885cd052a 0x1ac435686130cba 0x34363118864852b)) (q (w 0x34a619183590711 0x2ca695c3fd0ac9 0x62c1b84d2d8122 0x154c687875086e3) (w 0x1a5c18c8baa8ea3 0x48c09084f5073e 0x1afc26184bf0cd2 0x19b457c847f099a))) (q (q (w 0xc6462c44f585a2 0x164c33484fb0d2e 0x11fc4ad86bf0bba 0xf0a687c66d15f2) (w 0x34be25084a3084a 0x295a698c00b01e2 0x1a4c3554a6394c6 0x319e633894a9a67)) (q (w 0x343c2ee859309e9 0xc0a69ac2d112b6 0x6ec125825106da 0x34d42fd84f49a6f) (w 0x34d65e9813489eb 0x2b141a981ef164d 0x2eac3ad8ce49a73 0x484099879f0e1a))))) (q (q (q (q (w 0xdb269dc1070246 0x305c6168c0f177a 0xd8c69d8bbd9896 0x19b469b84f51a77) (w 0x31c269bc21105a2 0x15cc14e82a10a0e 0x342465e821f196e 0x262c3768b4b0f62)) (q (w 0x1c24387870d12aa 0x41c0fa81330e16 0x115c16889470606 0x34f61d68a8708b6) (w 0x34fe5938bab03dd 0x12f42e9c6250ba5 0x350633685dd0d02 0xde46a1c10716f9))) (q (q (w 0x2e7c69f8323181e 0x303e1088d3d06b2 0x34de33685531a6e 0x248435f8751124d) (w 0xdf269ec8df10e6 0x1a144d34d4594fe 0x12dc09986690e12 0xd8c5de89a7820e)) (q (w 0x19fc2ee85930aa6 0x13d447c8d3d189a 0x84469b88751246 0x87269bc2d10cda) (w 0x3440e081350dde 0x31ac66486de9a8f 0x1e469b4c8d991a 0x32b454d4d3786e2)))) (q (q (q (w 0x1e8438780ff0dda 0x48c09081f50266 0x19b44a38303020e 0x1a1c56b4cad85a2) (w 0xc8c6a5c5531a93 0x143c5af80d105e6 0x2e7c69c4d4d85a2 0x351a6a6cd4d11a2)) (q (w 0x35346564d4783ea 0x13d44608cad95a2 0x1e41088d3710ba 0x17ec33444f586e2) (w 0x19b423f8d0f0bfa 0x19b469d4d0f85a2 0x343e1088d0f1182 0x343c2a0866d181d))) (q (q (w 0x19fc25d8bbc981f 0x19b41088c0f1a7a 0x8446878cad1a1e 0x303e00783c28977) (w 0x32b625084a3084a 0x1e41b884bb09e9 0x13d656e83788977 0x2b762a785450e69)) (q (w 0x343e2a785451669 0xdd2636c47718d9 0xd4c549437594d6 0x32f459f859c9a6f) (w 0x2c5269dc1b1036e 0x13342504d3d8a0a 0x1bbc0994d4d88fe 0x7d4083821f0ddf))))))) (q (q (q (q (q (q (w 0x353e1688303128e 0x15ca6a8c0d1144d 0x143c6374d538a1e 0xa6c1a283889aab) (w 0x351c1834d4f9a9e 0xe0c4d38b271426 0x154c1688d4f06b2 0x21a447f8c090b26)) (q (w 0x19f42ee867f15f2 0x35221c1c66d0d9a 0x25545d84d478a1e 0x34409a870b1362) (w 0xd145938a130382 0x9525d8c079075a 0xc1a6a7c2bb055e 0x1c3c4d386ed15fe))) (q (q (w 0x3441c4813506b2 0x2c9c5098d4f0382 0x269e168821118b2 0xc8c1a38d47124d) (w 0x154c4918875134e 0xe0c5d889230b26 0x1b3433e85dd0cfe 0xbc21c1c0790cda)) (q (w 0x12ea4d3c1bd0372 0x15d21c1c3710706 0x15ba25dc1351286 0xb141c847538ea6) (w 0x2ec61a289a695ff 0xdfa1c1c18b0705 0x266c1bf478b8f16 0x2d5e3868b569337)))) (q (q (q (w 0x164a6a3c35305ed 0x154c51845938bf6 0x26cc2494d5786c6 0x48c2604d598ae6) (w 0x15cc4d086b49ab7 0x357e04b81769abb 0x2ef40818ba51535 0xcf41794ba58cde)) (q (w 0x65c3a84d618206 0x1d445d288f48ea3 0x235c4358211024e 0xdc41c188c31216) (w 0x19fc51484e08ea3 0xb443a889110d7e 0xdc42b481270cde 0x348427047518706))) (q (q (w 0x15a4093866f0cfe 0xe0c1b887510d9a 0xe0e03a8ccc86e3 0x115c1f684370ae9) (w 0xa7e14f8c988ea3 0x28a6097832319d9 0xdf25d2c10305ed 0x18042cc4cc7998e)) (q (w 0xf1c25f4ccd8752 0x358e21383c299db 0x16ea21ec43d0ae9 0x10f46b2c433085e) (w 0xf0c0f28616887b 0x15442ba41e5884e 0x359e10083028aa3 0x35a61da80db092d))))) (q (q (q (q (w 0x5626b5c32d0d41 0xc7434b40c7818e 0x19b426a867e9adb 0x35c636686829adf) (w 0x35ce0ca845f0ae9 0x35d60fa81070601 0x19fa6bbc0f505e5 0x1b143544d798d82)) (q (w 0x35f63378d789af7 0x14b42534d7f89ba 0x360e30586a89b03 0xcec61a8d4f1711) (w 0x19cc6054beb97d6 0x3616282898e9817 0x2a2a6c3c11f0291 0x30ec35d4d89879a))) (q (q (w 0x362e4b184ae9877 0x14c0a54d8d8f5a 0x19242574d8f860e 0x36366c685729b23) (w 0x53a5f5c6c717d5 0x1b0c33f4d9380fe 0x365e35f867e9b2b 0x366608f8a430989)) (q (w 0xf8a6cdc50f1a95 0x13142618d9d8892 0x2e026cfc66d090e 0x2e0624989b10f5e) (w 0x7ba6d0c5051b19 0x53a6d1c03f0b52 0x7ba6d2c14900a2 0x36a617a8da7968a)))) (q (q (q (w 0xc0a6d5c4810949 0x2f2449d4dad92ea 0x36be22a80b49793 0x36c633585dd0cf9) (w 0x173a3c7c3ad0f1d 0x282a6d9c5cd0046 0x26645794a0b8322 0x16442d74db59276)) (q (w 0x1e343e0859c9b6f 0x1c1e38383fa9b73 0x5126ddc5e30cf9 0x16b26dec0f300fe) (w 0x30526dfc5d90b22 0x11fc2624c158532 0x370e076877e9b83 0x312a5d0c20d1741))) (q (q (w 0x2b96168866f15ca 0x362a6e2c6bf1b75 0x15d44e887ad0c92 0x371e22a86409b17) (w 0xf342594dc98bfe 0x373602e820e9b97 0xc0c061805d0efd 0x2acc2b94dcf860a)) (q (w 0x1aac28286851567 0x17642c88db29ba3 0x176433e4dd38cd6 0x9846544dd58cd6) (w 0x42c08886e49baf 0x376659a83fb11ca 0x264e30589931b89 0x7d425989ad0b81)))))) (q (q (q (q (q (w 0x376e1828303020e 0x127a6e3c6191b8d 0x31543b64ddd874a 0x163c1d68a209bbf) (w 0x28062658a009bc3 0x1954349826f1831 0x306659386ad0d62 0x378e59383691429)) (q (w 0x1ada6f2c52d0d61 0x6b45f84de79732 0x2fc607f8c12835b 0x125a6e0c1231b81) (w 0x163c2cd4de9875a 0x370e07f8dc29bd7 0x14242a1847b1b19 0xcbc65f837e9bdb))) (q (q (w 0x13a42768492997f 0x37be2c8866889db 0x1d1267cccf90e9d 0x2d2c1f74df18d0e) (w 0x127c01e84a09be7 0x37de4d884909beb 0x327a534c08314d1 0x1b0c4ff4df98a1e)) (q (w 0x37f607c83929bf7 0x161a2c1c1a30b05 0xfba6ffc6c508de 0x3c1c94e0180ca) (w 0x1a1c3f44e038032 0x381e70081449c0b 0x38261cd83951561 0x1ac2705c26f03d5)))) (q (q (q (w 0x16ac2524e0d869a 0x383e1a586aa8b57 0x235c3c389630ee5 0xe641cb84d50922) (w 0x178c46f4e11872a 0x12443c687c11c12 0xdfa709c3950732 0x11942c44e158ec2)) (q (w 0x386637987c49c2f 0x386e26184490989 0x387626e81ab0291 0x387e33684cd0985) (w 0x38863f4874705cd 0x388e26284490ac9 0x128a712c4d70fe1 0x295a713c4a1084a))) (q (q (w 0xa8c1be4e299006 0x38b65cc85ba9c57 0x38be3e78ae71615 0x2cea718c18906f9) (w 0x17c2614e3380f2 0x11fc2668e35897e 0x1b2c33d4e378cda 0x16ba71cc66d09a2)) (q (w 0xf042d84e3b8c16 0x38fe02e84c49c7b 0x3842720c9991bf1 0x37424a4e118a1e) (w 0x23c2721c3950732 0x169433d4e419c82 0x39164c28d810cb2 0x391e30586110785))))) (q (q (q (q (w 0x29ba724c0750265 0x283a725c399072e 0x11fc2678e4d81ee 0x394632f86ac9c9f) (w 0x1ac2729c4550add 0x14bc2504c039806 0x395e0c483789cab 0x33a72cc19f0b15)) (q (w 0x46407482d5090e 0x396e24184a08233 0x34ca701c0151c05 0x239c7014d338c16) (w 0x291e2b08a469c07 0x108c24f865f0d51 0x14cc2c04e5d883e 0x398607583929cbf))) (q (q (w 0x1aea731c32d05c9 0x3ec7304e659346 0x399e07b8d4c9cc3 0x11b4734c097016d) (w 0x39b61a989ec9cd7 0x18f2737c53b093d 0xf8c25f4e718c4e 0x34ae2008d2a9ce7)) (q (w 0x130a73ac3590615 0x3cc0a54e77890a 0x39ee07b84a29cf3 0x16b273ec2d9060d) (w 0x198c705c5b11c16 0x3a062a688da9cff 0x8ca741c55d0959 0x19bc3404e85840e)))) (q (q (q (w 0x363a744c8ed1d0f 0x67c0a44d8f8236 0x23b42f18e889d17 0x6a60d48e809d13) (w 0x3a062a084550b0d 0xc2a746c6c513d9 0x39047254e8f8cea 0x235c469866f1b8a)) (q (w 0x137426a84db11b6 0x19fa720ce8911da 0x14146734e8989b6 0xb843a24e918b32) (w 0x1aa445386851d27 0x23c42ff81c11536 0x16642ce850501a2 0x234c64f84951bf2))) (q (q (w 0xe6c1ca83991d12 0xb246ed4c9f8cde 0x252c34383590e8a 0x203c64f86bf11e2) (w 0x152c53787951556 0xe641cb87870f76 0xe5c538866f0736 0x17743404a718732)) (q (w 0x376e33788e3193f 0x376c5ae8e1111e1 0x238c2ee81ed11a6 0x237c476866f14e2) (w 0x13c42b24ddb9c82 0x1314224849f1c23 0x15a4267847f0986 0x376c46b811f0cea)))))))) (q (q (q (q (q (q (q (w 0x171c03083e29d2b 0x1a0426184c50892 0x23c274bc3050cce 0x223c7098d970a1e) (w 0x367c73c83929c27 0x177470982050456 0x135408f86750d02 0x39e66ed88d711da)) (q (w 0x8946cf8dfd1535 0x135408f8207040a 0x19d43668bbc9bfb 0x229c6fe8bbd823e) (w 0x19d433f86811cf2 0x390447688d309aa 0x384a6fecddb11ae 0xb4434088a70bd2))) (q (q (w 0x19d44698dfd060e 0x235c47684d5023e 0x19fa6edce951bb6 0x13746fec66f0d96) (w 0x376e6ed88db1c27 0x223a720c98b1881 0x39e646f8e090bd2 0xe5c0cf8e01029d)) (q (w 0x376c4764e01872a 0x3a560308e609bb7 0xc1a74cc52d093d 0x3f417a4e9b840e) (w 0xd401e814a9d3b 0x14c02a8d989d3f 0x19bc0f64d998cea 0x39842418e269d43)))) (q (q (q (w 0x238c10683c30726 0xe6c1cb81f50b82 0x299c1764ea39bb6 0x1db41f786f300ca) (w 0x7b473c88170f8a 0x72c476866f09b6 0x39e62ca8395072e 0x3a9633785e903d9)) (q (w 0x3a9e46a8665060d 0x223c752cea511d9 0x3a940f74e799cf2 0x3f474e8b45007e) (w 0x376c73c88a705a2 0x19d43cd4e798b2a 0x19bc3668e888f37 0x284a755c8ed1d53))) (q (q (w 0x123419688a7141a 0x3aac45e4ead8646 0x7b273cce791d5a 0x23b4755c66f0bc6) (w 0x380a73cce7911be 0x128471384490a4a 0x133c23f84c3098a 0x380e73c88f10cea)) (q (w 0x17047518be111c5 0xe5c53787990f9a 0x7d426d839b0732 0x131474a8e029d47) (w 0x3a7c75188d708fe 0x136c6bf88db1bb6 0x23b473c88f10cde 0x380c5218e4c9c07))))) (q (q (q (q (w 0x39e447888ed09b6 0x6a403b881e9c07 0x258c57384b307de 0x223c70487bb0f86) (w 0x2a6c0a788a71d4a 0xd446f88ed09b6 0x235c6798e61077e 0x47c08d81171102)) (q (w 0x218c1cb8e03020e 0x1a020d4cddb072a 0x207e74f83c50bc6 0x380e33781a91bb6) (w 0x392c46d84dd0b92 0x2f922e4c399072e 0x17745ae4e6189ba 0x236c6fc88f11cf3))) (q (q (w 0x19bc0d488d31cc2 0x237a74ac7951362 0x37e44788dc514e2 0x29c633781a911a6) (w 0x380c440803d1c01 0x238c53888db09ba 0x1e644d88b4b1d2a 0x376c43185c90f2a)) (q (w 0x47c26a881e8b93 0x6a46ed85c911ae 0x25e20d4c8ed0cde 0x172601c803d0016) (w 0x7aa40fc72303fd 0x55c067486384da 0x2a6a244c48902af 0xcb41bc4a7183c2)))) (q (q (q (w 0x3c00c879e9bb7 0x2d326fcc8ff002a 0x27a25a6c6750bc6 0xaac31e49e98552) (w 0x38063588aaf0c4a 0x380e10182ab0469 0xfba74ac6730605 0x3a8e61283cd042a)) (q (w 0x13a620d84e907f5 0x19ea55dc6731575 0x1a1c4b74ea589ae 0xfc0f54ead8a1e) (w 0x3ac62d6826b1d5f 0x1aa432e8eb38b5e 0x3ad635f860b13da 0x16ec2e0828303f9))) (q (q (w 0x3ade2c888d483fb 0xb4475cc10305e9 0x143c3438d5c9d77 0xd3436386b09d7b) (w 0x9545578caa9d7f 0x35c06f86e49957 0x3b0e28789e29d83 0x3c00a80190fc1)) (q (w 0x12145234ec5909a 0xc41174a478a42 0x20841734ec78076 0x3b2619886a29043) (w 0x3b2e22f818f0ae9 0x3ada766c4df0291 0xd343554eb78bb6 0x6d47314ecf8cba)))))) (q (q (q (q (q (w 0x2aac4a64e638362 0x6d423a854b0ca6 0x19bc6164ed1836e 0xcb45698e629da7) (w 0x6441b18ed310ae 0x1afc4434ad390b6 0x2b4e06886cd15a6 0x3a2a047c41d011d)) (q (w 0x2b4c437841d89ba 0x2a6c42b4ad381a2 0x1ddc1bc8033065a 0x2b3440881170ec2) (w 0x1a1c028819106c6 0x221c437811f10d6 0x1b3442d86bf0d96 0x3b5672087469d17))) (q (q (w 0x21ac35f88871cc6 0x3b5e366885b023e 0xb443b08ce505e5 0x21ac1b18c411022) (w 0x215c366885b023e 0x61435f88871dae 0x11d42878d8c9daf 0x21bc433854d0322)) (q (w 0x135426e84db10d6 0x1afc4438ed7029e 0x216c56981071d16 0x27ca569c0d10d9a) (w 0x11d44c44e8b8d96 0x30944d684b29313 0x35440974ed7879a 0x25343ce8713032e)))) (q (q (q (w 0x14145da4ed98a96 0x216c5138dfb01a2 0x1a1434388871db2 0x3b4a6fdc54b1da2) (w 0x4cc0688ed3820e 0x1cc43888ed9826a 0x17a44298079043a 0x32f276dc1b10366)) (q (w 0x3b6476ec70f0dda 0x3b7e0cb836f00f2 0x4bc674870701c9 0x2aac38987ad101e) (w 0x12bc288879d12c6 0x217c00280031b1a 0x37b4343854b10f6 0x107c31f4003832e))) (q (q (w 0xaac0f280e58786 0x3b6c76f885314e2 0x2b5c28284a5007e 0x3aec60a82f30646) (w 0x21f40d78d610206 0xdbc2a5866f05a2 0x11cc4438687032e 0x219c16e88870006)) (q (w 0x3b6c5ae40039bf6 0x7960cb836f0cde 0x26f46a98d6110cd 0x305c1ac894b101e) (w 0x221c00181071896 0xb4443e81af03ca 0xe0cb854b0cde 0x262c25786491599))))) (q (q (q (q (w 0x30c3bb41e592c6 0xcfc383cbab05e6 0x312c57283030402 0x19bc168887d035e) (w 0x1c5c38e8cdc9bf7 0x10cc25786f50f3a 0x1435d89531482 0xd6443d885f047e)) (q (w 0x15cc2ba84131bf6 0x7962a581e50f5a 0x13ac37a871702a5 0x15d42b98413086a) (w 0x21ec42f823f000a 0x1c744de818302fe 0x154c0c88811101e 0x8fe76388ea800b))) (q (q (w 0x21cc42fced710ed 0x21ac2f385e10aba 0x6cc0288123046a 0x178442f487b820e) (w 0x140f2485f8366 0x217c33e86c110de 0x624002c55d0cde 0x2364435883310e6)) (q (w 0x1ddc09081170186 0x796083823f10f6 0x371211fc0f91825 0xc1b8485f8cde) (w 0x79442f8d388007 0x305c148828d10b6 0xd64337824306d6 0xdb40028c5883cb)))) (q (q (q (w 0x21cc1ac836f0312 0x21ac08d8833020e 0xbcc06187770246 0x79419f8bab05a2) (w 0x315a002c1af10fa 0x378c1c8887b02ca 0xbfc002885b0d86 0xb4417980c30eee)) (q (w 0x21f40f2833f1756 0xc746184005835e 0x81c12a87770b26 0x21f40d781d9040a) (w 0x306217fc66f05a2 0x6bc361839102ca 0x30c616882f310fa 0x21bc36085351831))) (q (q (w 0x216c07a88330006 0x214c21d82651862 0x19bc002830705fe 0xcfc17882f31756) (w 0xb440d7887d03ca 0x1dda001c66f1b8a 0x312c57280c3158a 0x30a2001ca270006)) (q (w 0x48c435800588ea 0x40c07f88670eee 0x30c0838003110e 0xcfe39b812e83cb) (w 0x8b602e822d10f5 0x21cc03c83ad1a75 0x10ee2f085d910a6 0x21dc1e68bbb0b81))))))) (q (q (q (q (q (q (w 0x21ac43384750876 0x1b2c62689f31736 0x10ee33781b70366 0x1cde03c86ef1979) (w 0x21bc0cb85e910a6 0x21bc0cb873690f7 0x3b6239bc1070876 0x1d6c11a870d00ca)) (q (w 0xd6418a8379142a 0x19bc168887d0606 0x1b5a5ddc32306de 0x81c3bb87bd0b26) (w 0x77c5dd805d0402 0x6bc39b885314e2 0x21ec43781970cde 0x79454d82f30876))) (q (q (w 0x2b820f2c2d1020e 0x216a21dc079079a 0x17438381e5068a 0x40c43346d785a2) (w 0x2e3a383c6871da2 0x21ac383886f0d9e 0x30c0f387770246 0x9545d582f305e2)) (q (w 0xc0c1b58369066e 0x21f40d782110dae 0xc443866f05a2 0x1b5e0f2885b020e) (w 0x1741168de30469 0x30c3bb8ae500a2 0x21f45d582f305e2 0xdac6b3405d85a2)))) (q (q (q (w 0x1b5c429805d066e 0x21f40d781e510b6 0x4d202ec66f05a2 0xcf20f2c0791dba) (w 0x19bc60b887d035e 0x3440f2422d80ba 0xbfa0f2c22510a6 0x2744437422583c2)) (q (w 0x351217fc4550afa 0x2c22bec0730546 0x21ba058c0b502c2 0xdf43658757158e) (w 0x16417f80b10536 0x2054076877700a6 0x794340867d0afa 0xc1c11288530312))) (q (q (w 0xbcc0688bab05e2 0x1a1c1ac82d1045a 0x19bc60b8003110e 0x216a0b0c05d1896) (w 0x15d20f2c1610d9a 0x26f42ce85c107ca 0x202c40789550f96 0x6cc2a986b91012)) (q (w 0x21ba17fc1b70362 0x177443b82ff171e 0x2eac183822506b2 0x79c439868705e6) (w 0x305c0d7836904aa 0xc44382d105e2 0xe440c2866f189a 0x1746258de303ca))))) (q (q (q (q (w 0x58442d887d045a 0x6cc1e685c080bb 0x384c4194161836e 0x136c60041e580ba) (w 0xe941d68867044b 0x25543a2859d08e6 0x8b60db81b1036a 0x5844358bbd1add)) (q (w 0x178c439822d0f92 0x1a1c02e88330bd2 0x8b643b8003110e 0xf34366837310b5) (w 0x7b426a886710d6 0x21dc11686810cfa 0x20cc00188870cde 0x8b60f2886f00ba))) (q (q (w 0x30b43c380d1130d 0x11d436681070fd2 0x219c435850f1da2 0x1a0433e81ed09aa) (w 0x20cc33781b7036a 0xc443868700ba 0x8b42ee81e510de 0x17608f84c48007)) (q (w 0x7960d881b315e1 0x23a2116c3ad0b39 0x48c4fa42ff820a 0x6dc0d8822c8daf) (w 0x23aa39bc8730e0f 0xc4119477781f2 0x43c098403183be 0x21ee23a8df08f7b)))) (q (q (q (w 0x220a474cbf50949 0x262c4a940038006 0x2bc61058bcc958f 0x8742ce83e70b81) (w 0x2eee2ff859a971f 0x12ba5dec16110ed 0x6841c349cd939a 0x30060398134979b)) (q (w 0xbd260ccd990299 0x30cc2de4c318cce 0x32f621383c09867 0x33760f6865b1d39) (w 0x34e6343854b0d69 0x2a2a6a2c50f130d 0x80c2e94d6788be 0x173c2258b708ba7))) (q (q (w 0x46c03e81449bc7 0x37ee36689f69be3 0x398c42d8ea91105 0xc42b8a1710ce) (w 0x3b1e366867e9d53 0x153403a8d171ae5 0x6140d08815021e 0x1b3443e81af159e)) (q (w 0x19bc76384d710de 0xc7318856835f 0x20540d7885a902b 0x20cc4338883142e) (w 0x285c40a41af9d52 0x3aa639581e490fb 0x3b4633585dd03d9 0x220c0d787c9177a)))))) (q (q (q (q (q (w 0xd646d64bbd90ce 0x214c1bc8619040e 0xcb475481971a72 0x19f443786cd10b6) (w 0x21dc33585dd173a 0x1d64001885702c2 0x220c0d788090f92 0x1c1a0b0cbbd1066)) (q (w 0x21cc43b8c25147e 0x6be0d985e30bba 0x215c0d881b50e95 0x1b3433e474b8006) (w 0x220c6d6c66f177b 0x3aa64418161035e 0x5840d7c1af0cf9 0x1d2a76cc8830cde))) (q (q (w 0x1b2c437850f15a6 0x216c0018857065a 0x3b640b088831d52 0x215c3a38b628e97) (w 0x6dc0da8e050006 0x5843a5883308ea 0x1d2e37982e482c3 0x15ba702c3231475)) (q (w 0x19bc0d74ea98a96 0x2b4c41941af9106 0x6c40da8b6305d2 0x3a1a569c00310ae) (w 0x1afc0d74ed989c2 0x6be0b088871106 0x1ab276dc66f1d49 0x3b7e1918edd8a76)))) (q (q (q (w 0x1292770c49b1b7d 0x14ec49f8ee38cbe 0xe942ff832301a2 0x3b9e35f8c4c9dcb) (w 0x1e5a774c161110e 0x136c6cb479781a2 0x58444381af10ce 0x178c7744eeb8cde)) (q (w 0x7945968c249ddb 0x3bb443985dd10ee 0x3bac4198ee90366 0x323c772859c9dd7) (w 0x1bcc4aa82e905ca 0x21dc61287d10f92 0x6cc2f385e110e6 0x215c0db81b1036a))) (q (q (w 0x221c0d788670006 0x214a0b0cee902c2 0x162a0b0c1611dd6 0x104c28d41af8886) (w 0x5860b08882991f 0x33a4217864914dd 0x2bc63398af09dcb 0x1a8c40186f31029)) (q (w 0x221c196850f0d0e 0x21bc00188570d7e 0x58443585e91c72 0x21ac33685e90cfa) (w 0x65c37b481582c2 0x21bc41980dd1dd3 0x58443584d109aa 0x1cda775c00310ae))))) (q (q (q (q (w 0x1c44775867b0bc6 0x19b43a6874f0f82 0x2054429816110d6 0x20566b788328e6f) (w 0x584435873716c6 0x38a239bc00310ae 0x21bc379832d0a1e 0x1afc3658ad3110e)) (q (w 0x1cde00188570e6e 0x353407b81e51065 0x1cac4018a570a0a 0xcb4731887d0de6) (w 0x1cdc43386bf110e 0xc42b816110d6 0x1bb43e08b8e83cb 0x6cc3a3874d147a))) (q (q (w 0x283a0d9c1b70362 0x398c174888701a2 0x177443988770366 0x6d40f28adb0bc6) (w 0x11fc00188570362 0x21ac39b8867099a 0x17a474341b782c2 0x13340db885303cb)) (q (w 0x584435873710ce 0x19b42f4867c836f 0x216c366816110d6 0x19b433e4737836e) (w 0x216c366816110d6 0x2d8c42b486f836e 0x1f1437988150006 0x21bc2f188730e0e)))) (q (q (q (w 0x216c366816110d6 0x3442514707836e 0x6cc69d82e9074a 0x20cc439887700f2) (w 0x2b6c6b785e30bba 0x1c1c433847f099a 0x216c366873710a6 0x215c0d881b5036e)) (q (w 0xe0b0886b0006 0x299a0b0c4450c51 0xfc1e041b180ca 0x16bc2d6853d0367) (w 0x6d65fd865d0d62 0x6de30884690c89 0x1fc2383c5311805 0x286a39bc47f0996))) (q (q (w 0x186458f4815869a 0xe00188829067 0x387a0d4c1a91079 0x390c0d4483d88fe) (w 0x2056363881490a7 0x36ca42bccb70351 0x108472e485b8cd6 0x21ae3358dee90cf)) (q (w 0x264a437c6751b81 0x19d436b48738d7e 0x21de2ef8e028daf 0x174a274c5ef09d1) (w 0x14943f945d38bbe 0x21f62898cc08fe7 0xa7a441c0111b3d 0x6446ab429f831a)))))))))) (q (q (w 0x6b636481ac910f 0x2d1a2bec1930af9 0x96467549938ce6 0x2b4e2a58d8a94cf) (w 0x34c258fc5df1c01 0x178c75a4b478906 0x2e3e0ec8cce96c7 0x300e283850d07f5)) (q (w 0x39b265bc58f1561 0x197c2d54cc18a6a 0x14ec35686b11526 0x358a2d5c10306a6) (w 0x1ac432f84a5007e 0x40c1a98a071526 0x1e45474ceb8a76 0x151f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,562997787881906198),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(17,1121523314164293729),(22,130868728892618215167950853),(24,8560104494653659848837),(39,84929621543246900267909127),(46,9076770979996205891737),(56,9076856547839504171159),(71,1207024626471903236),(78,108313439240333),(88,7674638250120938897544),(96,37783433354953239219109968),(99,119859250946199),(114,71939794175233697900789892),(140,968373436022988947),(171,8080619758073133826195),(176,131407076270254),(212,548888),(214,9335106467317849276561),(215,77379554494593114159308960),(216,972861642218053641),(217,116561924366501),(218,77380587570814634992238780),(219,9445872504003465158832),(233,10773132750418941878276),(234,10773348923201055662084),(235,10773348927599370608644),(242,16711876777),(245,810742502202318980),(246,1121531562716471449),(247,1026915284316102788),(248,1026919682362613892),(249,1026919682631049348),(254,108209708004949294739423238),(255,1324114368627269638),(263,1035923583082487942),(274,9187437930889862357145),(278,1603336999258464292),(287,1031423832416788613),(288,14499618255385133416482),(308,633901773306272447823716139170),(325,9445840957362442461344),(329,13825794191),(330,42540427923884261854723338315358503074),(331,7047444454062500708488),(335,175926222905361),(359,262462330828850641226625728530),(367,210562315862086),(383,959366238378991749),(384,12752044182),(388,2892073),(392,1135025313731870844),(395,9298023808193998979227),(399,1108009767241474203),(409,14314961665113761153068),(410,307041168527758110209454997538),(411,8633945525140149616802),(414,1053946228801650850),(415,19647332235236435579551764),(434,210014908956731),(440,8412530502476195242009),(441,4612122915425703477313),(442,10957658747848140128288),(449,1477234008655077393),(457,80273342496835),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(475,11953940565911115702276),(480,116561924366468),(481,125358017388676),(482,125358554259588),(491,12027736550504854511622),(496,1053948428361777314),(497,126457663250566),(509,15053020595190753755202),(511,923326993851793540),(514,932334193106534532),(517,986377388634980484),(519,119860593524899),(526,1121520012542263444),(541,463924093771915289),(542,108211847827261846859669536),(580,986386184996552851),(581,981902380739747986),(602,1040437078246555688),(605,29319919473846178935898120),(608,999917878962077846),(611,1540284404713701401),(628,15053034108739421585474),(630,1531276106215890964),(631,129661795582611912733114394),(634,37783433354935644885319712),(671,9445854497302006898841),(680,1585320400517718048),(702,2398355975300804935697),(705,8302034753247350751377),(713,15436906723),(719,1950094376940568608),(725,1153060608197435573),(740,990911778010693765),(741,633900564823228747904940826758),(745,1108012515215138985),(771,1639370194458083372),(772,1639378441399271468),(779,1135037413527748780),(784,1648378493358686254),(788,131407076245678),(809,1927607717301207090),(843,138555311210682),(874,14351864145614343290884),(875,118209446748295),(876,14499438098204019703812),(877,3121495),(878,11806208974137992675345),(879,14647012050793696116740),(880,14352044302795457003554),(881,14942159955973048942596),(882,15089733908562725355524),(883,1603340847750471748),(884,15385147558008749203476),(885,864796143493800083),(886,3481897),(887,1337586683192983560),(888,14352044320389790793794),(889,3547445),(890,14794766178158820032578),(891,1261030437799796756),(893,3350797),(895,3350799),(896,3547409),(898,207993875794582045163639586820),(899,77380587521266241387331744),(902,3449113),(904,3514649),(905,3547417),(908,3350811),(909,3383583),(910,3547423),(911,3252517),(913,3252519),(915,3350823),(918,10920927384338228887577),(919,3579082729299630407745),(921,3547433),(922,14942340130748496445506),(923,1139534415213011092),(924,14610298719827390726178),(925,14905446625006743552034),(926,15089914065743839068194),(929,3350833),(930,1878068121400131634),(932,28412966809687127119568918),(933,1950091627557437476),(936,12987985061900917964832),(937,3579091739247529984008),(938,129202415255684),(944,3547457),(945,3318085),(946,3318109),(951,3579082725450534387744),(952,1157562007659970644),(953,1540284404713824326),(955,99517144965253),(956,115464959982556156892053566),(957,1044961022799618212),(958,80273342496875),(959,756685010740740136),(960,1026900988382969956),(961,12433582936723997425730),(964,2941269),(965,37782916774043986845630496),(967,3984951634066867372068),(969,2924887),(971,990910679572062229),(973,999917878962200726),(975,954843394345042004),(976,864771401797632064),(979,1134987379439861884),(981,963850593599782998),(986,19647258394216945212899348),(987,1035908187637710950),(990,1261055726097432584),(991,3449189),(992,3481957),(995,31133566489239492101455880),(997,3449191),(998,3481959),(1002,972895731307806868),(1008,684627416702812184),(1011,972865490711134341),(1012,1860053722890649650),(1013,1008886589873487968),(1014,810728206269186100),(1015,1053969319149797526),(1016,9335065929974743187604),(1017,1153060607526371541),(1018,5608413749481610649624),(1020,29319919505397767626555414),(1021,107605761626495690282967060),(1026,3137845),(1027,864775251229179968),(1034,16980222145),(1035,15385039458423552778281),(1039,1787985130246430726),(1040,419245489656327939787882393938688118669316),(1049,1062977067220328529),(1054,1121518367436087446),(1055,419245489656327939787882393942537349005318),(1065,186922681524277),(1067,22012256297),(1069,9187550532977523703905),(1071,16980582629),(1072,8412530547011919970441),(1073,810740302977540228),(1074,136354073264332),(1075,9445872495206566863053),(1077,9224493560170953719986),(1079,972895731307823239),(1081,139104932896988),(1083,127005338443912),(1085,15385147561309096288306),(1086,1878069770868924493),(1088,887298197302730884),(1089,9187514495383337353363),(1091,60479649620016),(1096,136349710737540),(1108,107605761626495690752827428),(1119,1044962122311188646),(1130,1044962122311188649),(1132,1031423831812767891),(1134,484578873986762150476164635482004518109218),(1136,1035926876180766772),(1138,983027757818548724375484547076),(1140,881479806750528373025441333284),(1141,99517144924293),(1143,136349240836228),(1145,7785287196512965771396),(1181,1540287703718486098),(1182,12618036870511105556559),(1183,1139548160517644476),(1184,1139548160517644349),(1185,2892057),(1186,29319919527889374464344072),(1187,135252682383510),(1188,103366241099909),(1189,210015110283326),(1190,1540282755446382614),(1191,779213455983067284),(1192,114860497212369227316109380),(1193,210013029818430),(1194,3416421),(1195,1265563178176659478),(1196,28412966809682178847457288),(1197,136904768676053),(1198,227056533880894),(1199,11363577188362316300313),(1200,106115020243097),(1201,3383639),(1202,2810185),(1203,3800452665382459850760),(1204,3416445),(1205,1589839396126556220),(1206,37783433305410893599178784),(1207,37783433354953239219109920),(1208,37783433323428041827393568),(1209,923346238124015764),(1210,1071984270166614182),(1211,9445746397716005191887),(1212,8117549265121833009292),(1213,2810137),(1214,1265563178176757782),(1215,1540282755446104086),(1216,7674638263316085088398),(1217,1130524467246309524),(1218,77380587570808037050065044),(1219,1531274456680013844),(1220,3800484190580992409622),(1221,3383679),(1222,4612235516961863745596),(1223,563000536795168828),(1224,1157562001754161216),(1225,70428452361209934345814166),(1226,1612349146651205702),(1227,8117540287063797440665),(1228,2810197),(1229,1715907196182986784),(1230,274854729019115366590001463342),(1231,2892119),(1232,3137889),(1233,1724931989905735712),(1234,1544781406935744532),(1235,12617949347),(1236,176479804309566),(1237,1715904446934171668),(1238,2941271),(1239,1603336998251692068),(1240,3416405),(1241,2892117),(1242,1139538264443338948),(1243,29319919527919614859722784),(1244,194071185047614),(1245,881490688558545369538071666756),(1246,3514721),(1247,1445708812874547232),(1248,1445708813008764960),(1249,2629941),(1250,1878030185027371028),(1251,210015110414430),(1252,3449173),(1253,25692699239112873404039188),(1254,14094852763866106617878),(1255,29319845709414273399390228),(1256,67076719509569),(1257,2892085),(1258,210015110414398),(1259,1873533183140954144),(1260,6863004042621361627236),(1261,1544770410342907936),(1262,562997786539589664),(1263,4501500985682430394400),(1264,1715931938080702534),(1265,15385147558010427047996),(1266,135802303979668),(1267,815239503753166984),(1268,8633945523490613698722),(1269,1116976830227316788),(1270,1153060608197492924),(1271,1153060608666992819),(1272,2150158270771006118241827568320546),(1273,140754200305879),(1274,1107983376210641031),(1275,17181909208),(1276,12617949331),(1277,117110606307475),(1278,135251876823103),(1279,9445872513898734166197),(1280,1013430876867567764),(1281,104464947265671),(1282,7859263343234412232836),(1283,1153060609606779061),(1284,4612100396326377136148),(1285,1585320400987488321),(1286,84122639433780),(1287,1139529467276443796),(1288,1607853794636169276),(1289,12617949332),(1290,1053947328648847525),(1291,3416373),(1292,1153060607593390268),(1293,140754468577468),(1294,2793781),(1295,2924885),(1296,30528992889958886600376340),(1297,1071984270166769830),(1298,1071984270166769833),(1299,16980025492),(1300,693301132460930030030406492182),(1301,104465350074518),(1302,16980287669),(1303,3137857),(1304,4058707070319363227680),(1305,4612109392530649776160),(1306,3514709),(1307,9297843613625530097688),(1308,127554691555464),(1309,1153060607593250925),(1310,3383655),(1311,2941285),(1312,210013231210558),(1313,14161330326),(1314,210013029646387),(1315,1139534415481462938),(1316,15384967400829514850324),(1317,1153060609606820021),(1318,131407076188334),(1319,118209446723734),(1320,14429741209),(1321,1153060605781213337),(1322,1481701871268839432),(1323,208915598639164),(1324,963862685744357416),(1325,1711489362825265212),(1326,1711436584052031539),(1327,1855518784765788192),(1328,869298093920936096),(1329,4612100385331395133472),(1330,2531625),(1331,14021128846212858257453),(1332,972870438983245957),(1333,2629929),(1334,9076816018191838306482),(1335,1540284404713799750),(1336,125906229469332),(1337,1387154318989631508),(1338,1585320401323089985),(1339,2251609940124593083105291987853375),(1340,3449175),(1341,3137879),(1342,1603349094557589540),(1343,1445673074249859080),(1344,175928370536496),(1345,210013029818433),(1346,3449161),(1347,3579091732649654616072),(1348,3579082725450534092808),(1349,3579091732649788833800),(1350,1441240395807178812),(1351,83572547723273),(1352,2150145892881844370974053398265860),(1353,77380587498732848476881044),(1354,210015110283329),(1355,3449129),(1356,1540314091997552710),(1357,12148048020),(1358,3579082729299831734292),(1359,1711498158918287420),(1360,30528956027998686493163590),(1361,2793801),(1362,15975263202941212065817),(1363,75264709114053204305444951),(1364,175926223011872),(1365,3514711),(1366,193520556703769),(1367,1139539361270186146),(1368,13134536697924198768681),(1369,4501442454832206561312),(1370,15385071001765033975876),(1371,210014908956737),(1372,810732055700734004),(1373,1126026915603955899),(1374,9076870068535266394281),(1375,16980025491),(1376,10920927384338698674214),(1377,1053940730773733538),(1378,16980025477),(1379,227055460048958),(1380,13134568224770857803817),(1381,140754200363239),(1382,210014908899393),(1383,1153050160420634784),(1384,1026926273861558336),(1385,3579060207452061696022),(1386,19647332235247982129446932),(1387,37783433305411993916112928),(1388,1544788004811014176),(1389,1153058409375523029),(1390,14942340134597927993410),(1391,37783433354935644281241632),(1392,436896997308571656),(1393,792359005176793840755489079328),(1394,136901949825159),(1395,3514697),(1396,2695465),(1397,1126035161941188755),(1398,1477224662940590105),(1399,4612122917624860950560),(1400,1071984270167023791),(1401,1531279404817883218),(1402,3121493),(1403,4706086072895540145821421006397460),(1404,140754200223957),(1405,1153027620096827559),(1406,633897239908289932247833346192),(1407,1153027620096704657),(1408,436899744141484052),(1409,1153052362061250641),(1410,193520556802080),(1411,10920927384338228887560),(1412,972861642219069461),(1413,1477219165248233497),(1414,1711498158918287452),(1415,1026919676791791668),(1416,4612100396326712680473),(1417,37782695435645196773670965),(1418,3579082725450399875080),(1419,125906699329709),(1420,1261090910939324436),(1421,14020088513049064480837),(1422,27808430166941764950343700),(1423,633901773380122498155723169954),(1424,17614360195764927671581866039235985412),(1425,1261083214357930004),(1426,1531305793096949828),(1427,12617949348),(1428,70730683680981960566825122),(1429,9076816013242425368754),(1430,2941225),(1431,475423382946137693177195593753),(1432,15200680126069894455316),(1433,2531609),(1434,14610298737421724516418),(1435,12953493652),(1436,13134897013384394063940),(1437,196267523735560),(1438,15384967400829044949012),(1439,2924841),(1440,103366241173637),(1441,756695457309204614),(1442,99517749108884),(1443,1026939476591943827),(1444,11363577184513824161817),(1445,3481929),(1446,136904567349401),(1447,1481701871268823048),(1448,563000535318749216),(1449,3136315826187538694152),(1450,8117414157133011886213),(1451,1265547233580154912),(1452,92368640614409),(1453,9335097462319832473764),(1454,139104933036264),(1455,27808430103891370167140360),(1456,12544222866021097775172),(1457,9335174023513095176360),(1458,10330415389651463372805),(1459,1261061223655587848),(1460,2629913),(1461,1445673074249875476),(1462,139104865722574),(1463,3579082729299630407712),(1464,117661570228358),(1465,7748182558004821513694885544558626),(1466,16020111946448387969286152),(1467,1153060608667197628),(1468,972894631594008597),(1469,8560320698775009263749),(1470,1445673074249875464),(1471,1261030437799796758),(1472,29319845718424222372724756),(1473,77379886400860856299815057),(1474,9335174028461703037104),(1475,188572754255920),(1476,1153027619291521184),(1477,19647332235247982129479712),(1478,1333091880732508185),(1479,1139516820744937641),(1480,117658684162199),(1481,188023401275417),(1482,5192923326925279062997258722361504),(1483,3137893),(1484,3137895),(1485,1153058410315129045),(1486,16711999713),(1487,12886466733),(1488,1121523316177813639),(1489,117657945956485),(1490,959370086871089316),(1491,187472101801992),(1492,15975096563157124284424),(1493,12617949317),(1494,9076811514592278274246),(1495,118761685827731),(1496,12953493667),(1497,136353871487108),(1498,3468402264857574031380),(1499,1062975421308764229),(1500,102767107247278954608328724),(1501,1603411766250586148),(1502,136905708339393),(1503,9445746394417134690464),(1504,135253286338695),(1505,103366240927781),(1506,210022760923230),(1507,274853821881965740856030101538),(1508,108211478892378172974219302),(1509,188570942341128),(1510,869299194305052817),(1511,7969808689242353901701),(1512,9445786914166779691168),(1513,2924825),(1514,9445746396066469306528),(1515,9076870067985174544455),(1516,210019539722334),(1517,138552827412575),(1518,135251875913751),(1519,210013365452862),(1520,136904701681880),(1521,140754200355032),(1522,136904701649112),(1523,138001327235220),(1524,841876607301413200737071677508),(1525,1139539361538523296),(1526,127006345150639),(1527,1153060609606820028),(1528,125906229543045),(1529,9076811516241478590614),(1530,1603389776018030628),(1531,9076843046387409870919),(1532,13208332681418425835527),(1533,1153060609606852796),(1534,1139548159779283125),(1535,77380587377131808972079252),(1536,10330361346455935025169),(1537,123314344747336099095494722),(1538,1040457422433992870),(1539,1477224662806372369),(1540,9445786914167115235488),(1541,127005539614855),(1542,1130533264211607716),(1543,8634103167071704154309),(1544,563000536795193404),(1545,1031423832416747653),(1546,135255970693295),(1547,135252078354582),(1548,7969961801733610061959),(1549,1612349146651205670),(1550,127006345175190),(1551,9076816013242291151026),(1552,14130498728526183006240),(1553,8301827554674377588872),(1554,1612345298226176038),(1555,549486988798468118),(1556,562997787680579606),(1557,680112269048823873),(1558,1107991073597341844),(1559,136904298922177),(1560,116010624778388),(1561,4058747620860099018790),(1562,9335106449725394895010),(1563,74962477686172243348209766),(1564,9076870068535266418886),(1565,945860547475350514149565907006),(1566,12618689965575067328594),(1567,7969952822021810364549),(1568,210015110225985),(1569,77380587570812985120686244),(1570,1135032458745126981),(1571,210015110225982),(1572,125355601207437),(1573,136901949825174),(1574,17181909224),(1575,990909030103941189),(1576,4501428928088392564768),(1577,1603372183831986244),(1578,126037453485803870320500804),(1579,77380587534779238151790760),(1580,1026924081684324520),(1581,8633945523490613641361),(1582,869298093987987519),(1583,9261373529272213880982),(1584,1585320401255964704),(1585,1950127362490720288),(1586,1116998822943662096),(1587,4612122919274463871008),(1588,436899197338763296),(1589,1261054627055607827),(1590,1531277205727518788),(1591,29319919527918514005606420),(1592,519969070832907477834538448757599385255970),(1593,1153060607593251003),(1594,1531274456948449348),(1595,1026918033095172228),(1596,307041169708493863709275947074),(1597,15975263196342934249477),(1598,1333091880732491801),(1599,1333156202632519705),(1600,1139529467276443829),(1601,8117540287063797440645),(1602,981897982156210240),(1603,12101519022650443505689),(1604,6494033124651959435400),(1605,25636380731),(1606,983009019136208714960434626585),(1607,12839492372788973043793),(1608,3137817),(1609,14130629332913497522198),(1610,12987070831176964505632),(1611,564567156693371961605902041236),(1612,1441187618108071968),(1613,1711436584052031547),(1614,210014908588079),(1615,136905708331224),(1616,210013029539887),(1617,4462662491399139192998252698083336),(1618,8634103167071704154212),(1619,193520556802073),(1620,37480722203628425615786028),(1621,76473266007791356970631330),(1622,579424855201029313284707827860),(1623,115465919339354277517312046),(1624,262462633281657466569179283472),(1625,1783493629475127345),(1626,1441220604597854240),(1627,13134545706772720951337),(1628,47525620721578902731620977226912366610),(1629,15385134053259932745778),(1630,130306356584580),(1631,114859759342597481028755488),(1632,1153060608197533877),(1633,1711436584052072507),(1634,1612345298024325127),(1635,886461785994385625646570528800),(1636,10330559509787811454981),(1637,1603340847884836932),(1638,1603350193599430733),(1639,139101174407332),(1640,1382790497486574173689316830798016512346079236),(1641,1153060607593250995),(1642,307042075775525141743355133986),(1643,25636462686),(1644,154486752968712),(1645,13134536697925876686916),(1646,9187523500931043066009),(1647,1612345298225651719),(1648,990910129817288852),(1649,1477236207812411397),(1650,1441255788969967648),(1651,1153060609606778989),(1652,14094897806459651350560),(1653,1153060608130326709),(1654,9076798002144061571143),(1655,1477234009393643528),(1656,207993875794582046263352541188),(1657,108312969494662),(1658,107599010086635118155767844),(1659,10920927381589449711621),(1660,1391629878721429524),(1661,76170185763930494244798588),(1662,14508622630536774728974344),(1663,14094897793815267631136),(1664,990909030104334517),(1665,990910129817288885),(1666,210019539697758),(1667,1783486482179801134),(1668,195720251220036),(1669,210014103388219),(1670,1117024114731335884),(1671,14610298741271156064322),(1672,269902968788186869195566759980),(1673,1837529677708247086),(1674,1153049061915754605),(1675,1589788262325731336),(1676,29319919527889374464360456),(1677,122105418783587037975224354),(1678,1108013067185963183),(1679,981902380337037398),(1680,14295769269),(1681,1153027620096835759),(1682,19647332181198188725927944),(1683,208919893876828),(1684,1153027619290603581),(1685,15034212557),(1686,7674638256168252850309),(1687,8412688192243149996164),(1689,1153060608197230779),(1690,1607802660835196936),(1691,9445872497403442266260),(1692,1720443784515035223),(1694,8153897773728505528328),(1695,1026924081281597608),(1696,9187518998430524686487),(1697,1445738495661514760),(1698,12544348973408069525524),(1699,1139510223473770644),(1700,4612122919274463854624),(1701,563003285909766176),(1702,1121517267924459668),(1703,1053948428160475298),(1704,16980025365),(1705,12987070831177568526368),(1706,37782510954692559740600340),(1708,29319919527918515347783700),(1709,999917878962077831),(1710,4501501003276764282912),(1711,8117490733720645304465),(1712,8634035592734449189026),(1713,130307430326404),(1714,1612345298024800335),(1715,3579091727149680435208),(1716,12544240884268098854917),(1717,14020088513050138124341),(1718,138555311210687),(1719,140754200223897),(1720,136904768684225),(1721,1585320401456799761),(1722,12751003671),(1723,103366241173657),(1724,1139547611433017560),(1725,1139548160517742812),(1726,139104932864216),(1727,139104932864153),(1728,9335065929974743072916),(1729,1153060609606852828),(1730,995364242964594748),(1731,972895727750684820),(1732,31133418946813199999303688),(1734,29319919527919614859411478),(1735,9076770959651415163015),(1736,1540298698834763798),(1737,7969714099905478402181),(1738,1139547611432943809),(1739,139104933036248),(1740,972895727280791687),(1741,563003285440004128),(1742,126458804101254),(1744,66796730625444760787353622),(1745,1049447026616762533),(1746,972865490711117959),(1747,68915450241121649538793604),(1748,8412530547011919970436),(1749,990912328840544404),(1750,16712007873),(1751,6493974569610265034833),(1752,17181909223),(1754,31133566520768538924982354),(1755,1062977070912282788),(1756,1535783004847767588),(1757,140754200477925),(1758,720660063086321797),(1759,1121526065091354820),(1761,815243901531111464),(1762,139104933036261),(1763,1153051258790994001),(1764,1153052358302605393),(1765,1540287703718486038),(1766,1035923583082487959),(1767,74355948470780806523027496),(1768,5192923327529483695823358783897632),(1769,1121527164602982497),(1770,140754200355045),(1771,37480722203628425615786021),(1772,465523892125557326400555437714272176775172),(1773,11806479192865823432736),(1774,990910679573217349),(1775,99441085454282028476964932),(1776,3800484189481279455252),(1777,609136625549358436973200851078),(1778,9445872506202488479932),(1779,197370525368382),(1780,1531279404817883156),(1781,1603340847884836900),(1782,4612122917624860639254),(1784,761196308224704647),(1785,233650919079944),(1786,990910679573217413),(1787,1878051627853299780),(1788,981901280825409620),(1789,16711876801),(1790,16711950552),(1791,9335065933273747423377),(1794,1153060607592603709),(1795,99137820855636395674878020),(1796,1603336997177827369),(1797,70126147164355531113824388),(1798,1153060608667254977),(1799,9445872513899807908013),(1800,123160269398222),(1801,16711950489),(1802,1950094376806252576),(1803,77379554490087314904318097),(1804,2924853),(1805,9076770979996205965462),(1806,9187491964736656031892),(1808,36875853429412795251048468),(1809,609134207402535274839065378966),(1810,9335174021313602404500),(1811,972894631594926228),(1813,11806208975237504303121),(1814,1724939137335443526),(1815,1616830753696718873),(1816,1441187619047604249),(1817,1607823554441977881),(1818,9076798002144061571207),(1819,1121518367436087431),(1820,136904768757975),(1821,1139538264443338916),(1822,70126147164364328817426564),(1823,74356907868128918665224327),(1824,227057540456513),(1826,42540427931310390674857142852433633428),(1827,139104127328388),(1828,1261025489527685137),(1829,188022998622275),(1830,1139529467276443801),(1831,139102651064473),(1832,1153060607593439420),(1833,1585381974309847132),(1834,1013428677710069908),(1835,1441187619047702553),(1836,9445746396616225063065),(1837,990910679572709523),(1839,9445746397715736690893),(1840,136904701649049),(1842,4058720597062372016160),(1843,1121517267924459673),(1844,7674768869354546274440),(1845,923334691372802184),(1847,1139529467276443844),(1848,9445795942808591663279),(1849,609136020754362200886062203014),(1850,1107983376009314367),(1851,9076798003793396162710),(1852,139104933036263),(1853,972894631594852505),(1854,135251071516819),(1855,70126147096801536703266948),(1856,9445746396612466040913),(1857,188022327492678),(1858,1044962118485704840),(1859,16712007896),(1860,1153058410315030681),(1861,16711950551),(1862,1139536614907412668),(1863,968378385436033174),(1864,881490688558824548731148017732),(1865,126035018141776923609833493),(1866,127006345150630),(1867,75264709041990660988919958),(1868,9335065929974743187652),(1869,1108012513872912534),(1870,959366238378950809),(1871,972885831676248197),(1872,136904768659609),(1873,886464203846024866999950450725),(1874,9445854497302006997205),(1875,74357498235990272392872086),(1876,1585320401323090000),(1877,136904567333017),(1878,4612172460519766794272),(1879,887308094182588581),(1880,584377824689863841435209760933),(1881,71335183677961894706446504),(1883,127008962560169),(1884,117110136520868),(1885,14295670948),(1886,4612181467719021535264),(1887,139104060408001),(1888,123615801299355078483943430),(1889,15385147560759206117436),(1890,981897982155882520),(1891,136905708208321),(1892,14020088513049064284205),(1893,193520556818449),(1894,614085967227608350223638904980),(1895,1153060608667312321),(1896,136904701550745),(1897,1121501872479436823),(1898,169882935812161),(1899,3800484194429417340950),(1900,9187523506980572004504),(1901,1153058409375604949),(1902,1153060609606721724),(1903,1153060609606721597),(1904,75264340174670879870623957),(1905,1130524467044843668),(1906,945892588104166460805685567520),(1907,16980582632),(1908,10330613566178083414036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676430,get4 s2676430 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676430 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1242698ce930929 0x11d41d68ba7974e 0x7e4033821c9a77 0x287650e82ec9aaf) (w 0x362e3488529140d 0x315c6cfc5e916b9 0x1afc50389ed0caa 0x36e424b4db386a6)) (q (w 0x289c59380d10382 0x23244638ad10b1e 0x31341a985dd0bc6 0x141429d88c10d7e) (w 0x1e246124db39b66 0x36e6751859c8f13 0x1e3451e8b4b0f82 0x163c23a8af30f0e))) (q (q (w 0x37be21386b09b83 0x6ca581c6191605 0x380e2d78e01884a 0x387e30588730b5a) (w 0x2bcc24a8ec11805 0x42c2584e298006 0x39761e68e4388fa 0x1672731c5e91899)) (q (w 0x2532736c2e91c32 0x8c275ac12f12f6 0x16a41e14eeb8bce 0x16ea776ce27007e) (w 0x3bc62c78eef879a 0x1ac2652c9231949 0x12ba1a8c61306a2 0xf342584ef38216)))) (q (q (q (w 0x144c58d84909deb 0x38277bc9691362 0x38600186d50e06 0x3a726c9c0f91b25) (w 0x12ca6d3c0fd1b4e 0x984304499f933e 0x3be6326859d0b32 0x5400780190035)) (q (w 0x6bc2c24efb905a 0x3bf62658e98835f 0x1a8a77fc9550ff5 0x23645a34f01865e) (w 0x15426048d981e2 0x155435a4b4780a2 0x15744e64f038d1a 0x155c2574f05821e))) (q (q (w 0xb2c4af4557821e 0x11ac232800e92bf 0x3c2633184a49e0f 0x3c2e08781890265) (w 0x3c362ba84130ae5 0x3c3e33686bf0cf5 0x2f1a5b9c00316e5 0xc41f4bc78006)) (q (w 0x2c860018b20907f 0x1b5246ec00311b9 0xc00346d58006 0x1b6600186d8800f) (w 0x1b92548c0031521 0xc36f46e58006 0x1b8e00186e28dbf 0x1cf239dc0030e75))))) (q (q (q (q (w 0xc39c473d8006 0x1b8600186e08e73 0x2392120c0030481 0xc63848e58006) (w 0x27c600189f098e3 0x346a167c003059d 0xc6584d1b8006 0xcd600183349963)) (q (w 0x3342646c0031919 0xc3824cd18006 0x33c60018cf08e0b 0x376266ac00319a9) (w 0xc4104dd98006 0xe0018ec09043 0x27c2760c4550c89 0xd8c72b4f1188ae))) (q (q (w 0x3c4e077877e9caf 0x365a78ac5e71d0d 0x133c4874f178cda 0x136c4214f19909e) (w 0x7ca78ccf19099a 0x13544204f1b973e 0x1afc7314f1d91ea 0x39c07988ee9e3f)) (q (w 0x29140c88ad49e43 0x1e92791c3630aa6 0x602792cc8f0dea 0x54c023c17f008e) (w 0x1e8c64780d70006 0x10cc1fd86f10e32 0x17c42b985751e1a 0x1d7c4de87570e36)))) (q (q (q (w 0x6441bc88ed191f 0x1a3c520894b0d76 0x3c8c1b185530d72 0x3ca6371873a9e4f) (w 0xf3c31086df0fbd 0x1f7e49d8a6f0872 0x3c72795cee710a1 0x14146a64f1d9e32)) (q (w 0x214c2b988d711a6 0x258c4d889bd1c96 0x1d5c3ac875f191e 0x3c8c0688f2706f2) (w 0x252c52086b90d1e 0x154c1b186bb0322 0x323e2f08e8690a7 0x173a791c975060d))) (q (q (w 0x176e2c882070bb6 0x3c9e48381cb1129 0x1702796c45f1061 0x25542c7859d07ca) (w 0x3cbe40587cb1012 0x2042314c6290c7d 0xd8c429859f8b3e 0x106430448538322)) (q (w 0x72c2c78cb70b36 0x198410083069e63 0x3cce3578cab0caa 0x1a4c183820104a9) (w 0x5d279ac6550cc2 0xec01b8f3782b2 0x99431f4f398016 0x1c5465c4f3b84de)))))) (q (q (q (q (q (w 0x32e637186df0e76 0x31ba79ec4d11af1 0x1f40a64f3f8a96 0x3d06534889111de) (w 0x6400780150fd5 0x1b941fd4f439232 0x115c1e483ec9e8b 0x3d260d0838c9e8f)) (q (w 0x121c33a81210985 0x10962128dee9e97 0x8c26f7c1cb05d1 0x5da7a6c2350066) (w 0x2ca27a7c27304e2 0x1662594ca230376 0x47c3cd4b3b9676 0x1bc43d185148f37))) (q (q (w 0x316c04980ac8f47 0x43c75a4f5180fe 0x3827aac1891ea7 0x150c59a40e18176) (w 0x9fc3104f578a92 0xc141008ac29eb3 0x3d12561c66f0602 0x19cc74d4f5b874e)) (q (w 0x3d763378d969d37 0x3d0a7afc1050949 0x12ba7b0cec506e2 0xe146d84f63821e) (w 0x3d9e3278ab09ecb 0x3da62fb85fd0d55 0x100c2d681b30b5d 0x176a7b5c5fb0bee)))) (q (q (q (w 0x1ac449b45db8ce6 0x3db62fb85050a1e 0x2af27b7c05516e1 0x2af62fd85f90ce6) (w 0x24ca7b8c1cb0441 0x1842e64f659eca 0x3dce2fd85f90b9e 0xbcc33480c50ea9)) (q (w 0x3dd62fd85fd1682 0x23fa7bbc0791d89 0x3dee26d8f799312 0xc1a7bec65b1681) (w 0x30c0a74f7f823e 0x27dc4994f81829a 0x2f1c35b4f83870a 0x17e41628afc9f0b))) (q (q (w 0x3e1e2fb84090806 0x24cc7c1838509ba 0x3db422f8d3a9f13 0x3d0c4868077194a) (w 0x137426a85e311fe 0x3bec44f893309b6 0x102420182c50582 0x3e0c1c08385081a)) (q (w 0x2be447f4ca59f12 0x32dc5c983ad1a3e 0x1cac394895512c6 0x34fc45b81cb0442) (w 0x103420484030492 0x34ee44f80730b2a 0x1adc4a58559178d 0xb0469d8efa9edb))))) (q (q (q (q (w 0x3294762829b058a 0x24ac2018409081a 0xe141c089331eca 0x32964f989188703) (w 0x11c469dc4d71ed5 0xb142f1863b0d06 0xe1449983811246 0x17dc20484030bf2)) (q (w 0x1a0c69d8f868703 0xe1649986cd0bc6 0x4c2238c0dd0261 0xe144914d3b8e26) (w 0x3d964ad8f6a870b 0x19b471b847f1ce5 0x3da63618f689ce7 0x67476280dd1801))) (q (q (w 0x2be41c588ff030a 0xc8c16286cd1df6 0xe0420684090806 0xc0c6e683049f07) (w 0x3e0c17282c91f0f 0x1cac3988a170e22 0x19b42db8381049e 0x100c204840d1a3e)) (q (w 0xe1444f81cb1266 0xc0408f8f769f07 0x3e0c110821903ea 0xe141c0829b0396) (w 0x10242068d1f113e 0x27cc7b042198806 0x347c2ca86cd1ade 0x3d862018409081a)))) (q (q (q (w 0x227c7b08219116d 0x370210cc933070a 0xd141784f61875a 0x251c6e683029eef) (w 0xd147be4dcd85a2 0x3df40f78f769efb 0x93c12482d11b9a 0xe142ca85b70702)) (q (w 0x62c1e687489b9b 0x2e6c7bc47498aba 0x72c36687491232 0x3da61a68f688e93) (w 0x100c08d87491d89 0x41c337840d0812 0x1d247bd81248e93 0x1d260e584a9020e))) (q (q (w 0x3bec3e880771751 0x100c14d82c5184a 0x227c1c2840d0812 0x1d2418081f50432) (w 0x19bc7c382d91d8e 0x16dc1c0824f1266 0x373445b81cb0432 0x8661608385113e)) (q (w 0x24aa015c02b05d9 0x1a0a1c0c2190bba 0x1d26367838589a2 0x3dcc42d8b711232) (w 0x10242fc83810b9a 0x864495866b0bf6 0xe061e38a228433 0x2ea618583c71531))))))) (q (q (q (q (q (q (w 0x24ca6e6c6730baa 0x3fc3aa42198432 0x3bee49f89369d8f 0x1aa27b9c03d0781) (w 0x19fa7bbc5f70bfa 0x3abc2d64f7989ba 0x3cc3aa4f7b8b5e 0x3df623e87448eab)) (q (w 0x18ea7c1c0f30289 0x3e2648c86cb08de 0x17ec2fb85f910b6 0x93c12482c71266) (w 0x1bac0674f8b8432 0x369e1688da68dd7 0x3e2e7c585dd1265 0x24ca7c6c1911199))) (q (q (w 0x16ba7c7cf8b0bc2 0x94c127892313b2 0x2af24ecc5fb0bee 0x3bf255ecf8b1f1e) (w 0x11fc6fa4efd88fe 0xd8c7184f8b8a5a 0x3e3e52184c29c63 0x17f4191832d1df5)) (q (w 0x2c641854efb8bee 0x3e4616883029633 0x19bc1688071060d 0x3e4e3658c4c80e3) (w 0x1afc57e4f959266 0xf341b989370586 0x100c2fc84d5121a 0x86446685f70812)))) (q (q (q (w 0x2bf648c8abd1256 0xe0c7cbc2c31059 0xeb4540875b150a 0xa6c2708f651246) (w 0x2334093893311fe 0x3e667ca89190432 0x3e6e192832b0e79 0x23fc7cc8afd1099)) (q (w 0x276a57ecf951266 0x41c45b84b31df6 0xa6c181830105a2 0x24ea4edc219119a) (w 0x3e664b1898b12a6 0x276c1ac837d0eae 0x152c1e681970cde 0x133426d890d109a))) (q (q (w 0xa6c7ca891915fa 0x2af44958219119a 0x270c1bb4afd9266 0x3e567bb89369387) (w 0x2bf64998afd1d0d 0x3e7616582cd1641 0x343a7cfc50f1621 0x1e46924d0f8dbe)) (q (w 0x14147294fa1832e 0x1eb435f8f770c76 0x24ec1b98963126e 0x24342a58475079a) (w 0x17e426d84d511fe 0x233455e892b0bee 0x152c6c44e538432 0xcb440b876c9eef))))) (q (q (q (q (w 0x24dc64383ad116e 0x2d7447f892306e2 0x243433684cd1eca 0x86446681971eee) (w 0x213403c8abd1256 0x2c4445b4fa39ca6 0x3d9447f83710a1e 0x28ca7b2c90d099a)) (q (w 0xf3427089db06b2 0x24dc7b284a90a96 0x115431d86770d7e 0xa6c2fb85f91f46) (w 0x227c2b48abd1256 0x3a1c729884d032e 0x3e2410c88cd15fa 0x2bf416385f70bf2))) (q (q (w 0x24cc12782190492 0x19de1d68cb6858f 0x3e524edc3cd1791 0xdf2519c5050a1e) (w 0x1e4c33b4afd832e 0x1c423a88b7095a 0x24341e68b9b11fe 0x62408789588f27)) (q (w 0x19bc2ae87929793 0x248c31c889f0952 0x2af449582c70bc6 0x3bec3a588108f27) (w 0x1dcc53788ff12a6 0x3bec47f474b8a96 0x1d844aa83770cee 0x72c3a5879d0f2a)))) (q (q (q (w 0xd6416482d1116e 0xf3414d8301060e 0x8644668abd1256 0x41c5c384b28e97) (w 0xf342a5829b0e96 0x8644668abd1256 0x246433785e31246 0x1d2e44f82c70f26)) (q (w 0x1e445b80dd16bd 0x248c1d6819706e2 0x1e4c6b7884c8f27 0x2be447f87939466) (w 0xb1c2f18639113e 0x864466874b121a 0x2464268867e970f 0x1d2c486866d170e))) (q (q (w 0xb1c2f482c70c72 0x1d2e32d82f0858f 0x24ca5c3c6751f1d 0x89c10742c7858e) (w 0x184437422780a6 0x18471f4e53841e 0x258c51e89da80c3 0x8a411185ae93b7)) (q (w 0x38fe16385fb0bee 0x2a6c33480c51d8d 0x17ec2fe866f05a2 0x81416389330446) (w 0x38543e84223858e 0x6647cb4e15984a 0x86446684dd1232 0x3e043aa4ec79266)))))) (q (q (q (q (q (w 0x2af41138ec7029e 0x6141638205049e 0x1d5626a8e86844f 0x3b1e49982c70452) (w 0x24cc16382291d0d 0x3e26171837e9f03 0x26c44aa84950b3a 0x163c3e887c90ec2)) (q (w 0x38fc49183ad184a 0x89c763890d08ea 0xa6c33781ed11fe 0x2af44958219119a) (w 0xb1c114893303ea 0x24ca113c223116e 0xb1c1148ec7989a 0x3e5678f89369f1f))) (q (q (w 0x23fc11188b71622 0x24cc163822912b6 0x89c4268219119a 0x3e5c2878f949f2f) (w 0x256c47f84d11232 0x8a649982c70452 0x86446681971701 0x213411188b701ba)) (q (w 0x8a44868475044e 0x143c35f89369703 0x2e067c789331702 0x2e0447f8efb1c29) (w 0x2af4495829b032e 0x89c42682c703ea 0x88c45b8219119a 0x8a44868e3f1246)))) (q (q (q (w 0x89e36589188447 0x3e047c789330446 0x19dc59f8ac08447 0x24ac14d85e31246) (w 0x24cc16381f5157a 0x2462114c223113e 0x24dc19686cb10a6 0x2334499866f16ba)) (q (w 0x19bc114867d0432 0x3e8448c42299266 0xa6c6b789f3109a 0x86444f81f5119a) (w 0x19a42458ae506b2 0x19bc2fd85fd05a2 0x444998229116e 0xb1c1278223041e))) (q (q (w 0x2d76246840d157a 0x24dc26a8f651099 0x1b2c35f86811232 0x122c2548b5d0c72) (w 0x8a445b82d10cd2 0x17ec20685fd091a 0x4410c889f119a 0x93c111866f041e)) (q (w 0x8a64998abd058e 0x152c10f89db0e51 0xa6c3408f6500f2 0x1b2c48c866f03ea) (w 0x213449586bf126e 0x8a447f86391d42 0x227c4998abd058e 0x86610c88cd0446))))) (q (q (q (q (w 0x13347294b5d9d8e 0x3856744884c9703 0x30943e88733171a 0x178c4918b81121a) (w 0x8a447f821916ba 0x227c0fa892b0536 0xb1c12782230cde 0x16ba10cc933157a)) (q (w 0x3932111c5fb0bee 0xf341b942298cb2 0x24dc4668ea111fe 0x3b9c2fd885b1256) (w 0x1d5448685f91b5a 0xb1e1968852849f 0x246455ec4dd1d0d 0x1b8c392424f849e))) (q (q (w 0x28f40858b5d83fa 0x1fe4034806f00f2 0x163c1e68f770f5a 0x152c49584550aea) (w 0x243442d81970c7e 0x17e426b895b1232 0x86447385fb0bee 0x93c4268dad119a)) (q (w 0x38fe6348f84971b 0xd641688ae51ee9 0x295c65f83231c7e 0x1d844b4887d1316) (w 0x15dc3dc87af0f5a 0x24ac5a8863f08aa 0x17e442d81970a1e 0x86447385fb0bee)))) (q (q (q (w 0x93c4268dad119a 0x23fc77389370d0e 0x31341138681171a 0x1e422a8a8696a3) (w 0x24340cb863f0a96 0x17e426b895b1232 0x36b446682190bee 0xe947b5824f109a)) (q (w 0x248c4ec85ad113e 0x1a042fd85f716a2 0x23fc7cf822693b3 0x93c4268c4d171a) (w 0x36b44668ee7126e 0x15d44e982e4844f 0x18fc2a582c908aa 0x24644868669032e))) (q (q (w 0x17f426b895b0932 0x93c42682190bf2 0x23347738937065a 0x17dc2fd85ad1b5a) (w 0x89c49182230382 0x3dac34089d9116e 0x276445b82271246 0x2f1a111c66f0d02)) (q (w 0x385447f42278a12 0x12660e082ec849f 0x88a2fdc3c3093d 0x11d455045fd8bba) (w 0x243447f83cd1466 0xe3a4e9cd6f1d12 0x1dac0c2898b17b2 0x115457680791eee)))))))) (q (q (q (q (q (q (q (w 0x17a432083cd113e 0x88c10c85f70bf2 0x255433b49d98a96 0x321c1b8876d116e) (w 0x17a4320889f08aa 0x276448684cd11fe 0x17e433f89d3109a 0x24dc11182190bee)) (q (w 0x17f449585951ed2 0xd1445b49d38d9a 0xe443b68323102e 0x190444f857f1616) (w 0x8642fb85f90bd2 0xeb426e884d0446 0x24ac1e68b9b11fe 0x19fc4f9890d0bfa))) (q (q (w 0x19bc4e989190d9e 0x24ec3268eee8aff 0x34e44058a790f96 0x159473945fd8a96) (w 0x248a204c40d0812 0x15fe111857f0bc6 0x1aea4e9c0dd1491 0x17a444f49d986c6)) (q (w 0x2bb4127489f8446 0x1ec44b18a850ee6 0x93a550c89f0f5a 0x15d42b781971466) (w 0x23342a5866f1542 0x17e432084550afe 0x24341e682190bee 0x93e11185dd1256)))) (q (q (q (w 0x19dc0fa8071116d 0x1db43998955043e 0x23fc1d683ed0eea 0x1dc151866f1736) (w 0x93c48c846f105a 0x15fc466890d079a 0x248c2ee892b113e 0x190422a82230bc6)) (q (w 0x1c610c85f70bf2 0x233444f84a90f25 0x1c457c88ff0afe 0x1c465282230bc6) (w 0xcb469f88b680e3 0x15fc46682490646 0x88c2f1889f0422 0x86603886bf126e))) (q (q (w 0x7341d88e330b39 0x2b5c2848b350dbe 0x25644b881110216 0x239c2f68079032e) (w 0xd5c0638174849f 0xf0c75d8e9f0072 0x141407b84a71b46 0x103420182530492)) (q (w 0xdcc47f86790422 0x186c10c824f109a 0x1a1c1e6854b0bfa 0x1b2c48c86bf126e) (w 0x1774495858f00e2 0x233444f85e31246 0x522063c2230afe 0x31c608424981ee))))) (q (q (q (q (w 0x24dc2bf88cd0432 0x1022063c0710d7e 0x88c2ee86cb0cf2 0x31e063890d00e2) (w 0xcb43d78c55116d 0x143c56b85730646 0x24642bf8f8c8433 0x862127c0710d96)) (q (w 0x233406388ff075a 0x24dc34385e31246 0x1b2c48c85530d7e 0x93c2bf822300e2) (w 0x31e79c81ee80e3 0x1a7c10ccaf515e5 0x93e3e58eee8447 0x882129c1cb05c9))) (q (q (w 0xf8a1abc37f14d6 0xeb424a440380b6 0x103616582e48813 0x15fe2a7861b0d69) (w 0x29222f6c02919e1 0x3ca22fbc0dd075a 0x142c63a45f994ce 0x15542564793875a)) (q (w 0x1f4a416c3cd08f6 0x1b8c68d47d38dc2 0x71c1508220909b 0x1e0e3c18460838f) (w 0x227e0e683b50b39 0x116c1f984170aed 0x23361918e56916f 0x15da473cd1b1931)))) (q (q (q (w 0x23fe22d83a919b6 0x1bc03486d90e81 0xd74685490d854a 0x248e64687389233) (w 0x1b7a495c07907e5 0x444372493788fa 0xd341c44a338216 0x2bd60cb8dda9543)) (q (w 0x1462038c0711265 0x156c37ac6f50f4a 0x24ce20b86f48f4b 0x1c825a8c50d0aed) (w 0xd7439d4b8d8482 0x11d477b4bd986c2 0x32966308ca89933 0x16f2685c0831f05))) (q (q (w 0x1baa2dec281050e 0x67412446eb85b2 0x26be1d689ae8493 0x14142bb4da395e6) (w 0x385606f86de9bb7 0x38ce07f80ed0f01 0x28cc37283d50961 0x292e3628a4a9c7f)) (q (w 0xece1d98cdb0921 0x336e36285351a6d 0x156c2568439138d 0x14661fc85189a6f) (w 0x394e372879307f5 0x7fa74fc6030d41 0x3b1e10e822104f2 0x315a77dc04d0439)))))) (q (q (q (q (q (w 0x1ad27b2c3470d92 0x33027b4c6af0d0a 0x289c4934cc18d8a 0xcac0e782ec9ed7) (w 0x3a7e1978e9e9eeb 0x289a7bbc9b10811 0xf247a24f8181ea 0x207c39c4f83875e)) (q (w 0x3e160ce8386903f 0x17427c6c6e51805 0x34141824f8f841a 0x9527cac6550d0a) (w 0xc1c1b4836b0376 0x3b1a7cbc071060a 0xcac1764fa38e42 0x1a3c1b24fa58386))) (q (q (w 0x3e9e34683fa86cb 0x3827d4c25f0441 0x21d45f54fab8352 0xc3435c4fad80e2) (w 0x142c59a4faf8d1e 0x14d44894fb18a26 0x1036194840c9f67 0xd6e1ad835f0e71)) (q (w 0x7fa28cc3f50a31 0xf241e683fb0e4e 0x3eb67d688c69f6b 0x1b1419184991885) (w 0x3e0a24cc60b1d1a 0x3bea7c1c3a7079e 0x3bee08a84b1008a 0xc0a431c03710c5)))) (q (q (q (w 0xfba7dbc1bd0376 0x1e9a7dcc3cf00d6 0x19742d64fbb8236 0x16442eb85ac9f7b) (w 0x95603882549f7f 0x2aba3f7c0710fdd 0x1c419e4aaf80e2 0xcde0388336867b)) (q (w 0x2f421f0c07107c1 0x1c46044bd180e2 0x28560388a149813 0x3a61ac0711869) (w 0x1c45ca400f80e2 0x2e0e0388b82972b 0x316a134c07104d1 0x1c400a4c5b80e2))) (q (q (w 0x660388018802b 0x32b214ac0710529 0x1c46074cad80e2 0x35860388d60981f) (w 0x2faa6a7c0711a9d 0x1c45674beb80e2 0x6b603881ac959f 0x2c7a4f4c07113d1)) (q (w 0x1c46554b1f80e2 0x3c1e0388f069957 0x3cca561c0711585 0x1c45944f3380e2) (w 0x3d460388f509653 0x75a038c0711e69 0x3c3f641d784c2 0x6a408a80e09e6b))))) (q (q (q (q (w 0xcce370833281c3 0x1eda4d3c9a71729 0x3f060078019002a 0x3cd24ccc9991de9) (w 0x16ba79ac019002a 0x3f0e2f281dd0c1e 0x17940ee860f0b69 0x3c00c877e9f8b)) (q (w 0xe2c1b489e89f8f 0x27a45c44fc98722 0xcee7e4833b186a 0x1a920feccc503f9) (w 0x192c17246a5865a 0xc94195873a9713 0x211406e88ae9f97 0x2e265c486a29f9b))) (q (q (w 0x12c27e7c60b0b69 0x6e417a44b1879e 0x163c2ce4fd1837a 0x3f5606e88469fa7) (w 0x2e441834fd79162 0x3adc4704b918376 0x46c5014eb7878e 0xaac15b82549407)) (q (w 0xd7e1af89f09fb3 0x2c9a258c1150961 0x7647cb4fdb83c2 0xcea7eec2f913ca) (w 0x9ac358433b834a 0x3b407f87e09fbf 0xcac0e782e49fc3 0x3f96028822e9fc7)))) (q (q (q (w 0x9527e3c0151f8d 0xb4474d4fe786d2 0x3a6c33288d49fd3 0x28cc21783fa9fd7) (w 0x36c2ba8c611e1a 0x3fb61cb854b0252 0x27fa7f7c2071d29 0xcea4ffc34717ce)) (q (w 0xdac7f3433b8d92 0x3f9e2ff8b3a97cf 0x3fc603e84df0299 0x1b927adc3af1eb5) (w 0xeca7f9c0d501b6 0xece4aa89b10b1e 0xdda7fac6d1159d 0x30d41c54c9d993a))) (q (q (w 0x37c36f8fb09fef 0x3fe624a849101ae 0x21e27fdcbcb0959 0x3fea7fec1bd1d36) (w 0x177c7f54ffb879a 0x17943058fbc9fd7 0x43c4284fbd9b06 0x40060ce8bea9fff)) (q (w 0x3f245e882a907c1 0x2162801c19d1f93 0x3092802c1b91536 0x3e4a803cef5135a) (w 0x401c45850098bce 0x1742804c8b32012 0x402e2f08de39bc6 0x2ae2806c76d07dd))))))) (q (q (q (q (q (q (w 0x403e0cf84dd14d2 0x9c4aa8fd31259 0x3844048fe9076a 0x30a45668107021e) (w 0x1a1c538892508ea 0x3860688a271272 0x16721dac7771121 0x1ae44938647188a)) (q (w 0x80418183591296 0x29c48028a27067a 0x70416882f30cde 0x1e9a3bbc0d11536) (w 0x404608d81171afe 0x2aac4aa880f0eed 0x30b4083894d0f2a 0xdbc06880e10cde))) (q (q (w 0x11d461540e18aba 0x29e447084ac8eef 0x44437150139016 0x7d4103873b2012) (w 0xd74561830104ae 0x4026453835906c2 0x3adc1e48e531161 0x29e44a684ad0222)) (q (w 0x202440589b11932 0x35406d90091296 0x1a1c3bb841d1072 0x1574068900508ea) (w 0x394e07088b9114e 0x394c75bcf1f1175 0xdca729c0e11172 0x81c753500991c2)))) (q (q (q (w 0xf1c61590090bc2 0x3a9e337847506e6 0x26f44a68fed0959 0x3ada7f6c4751556) (w 0x22e472988af1d4e 0x2cdc46740e181c2 0x203c35c4e5381a2 0xc0c4a683591556)) (q (w 0x30b41008687020e 0x289c1a2833d11a2 0x30b2753c2d105e6 0x40261688b451f2e) (w 0x1574729866f1d4d 0x3872729c0d1200a 0xa4c7a64e1da01e 0x2f4405b84470cf2))) (q (q (w 0x206c15f8091015a 0x29a44b187ad1d96 0x41c55c894d0106 0x1b345e84a69833a) (w 0x1fb416c8f970566 0x22bc53481450106 0x19bc0ce8df11c3a 0x1b3c7e44a698aba)) (q (w 0x98c1994ab9834a 0x1a7c18682870667 0x143c4a589c70d46 0x13846ca4e1d8d0e) (w 0x203c70e88bb201f 0x2ae44578fed1002 0x12342ae8a691072 0x19bc45280d10952))))) (q (q (q (q (w 0x3448028e531172 0xeb47fd40e181c2 0x67c0a2855d00ca 0x24b4538892508ea) (w 0xd8c79f4a699fd2 0x246c766850f030a 0x12a424683b514d2 0x30a21daca271272)) (q (w 0xed44278a69821e 0x38423a8a271272 0x10fc2758932876b 0x60c0bf84950d76) (w 0x62438e89b1101e 0x1e545558c2906c6 0x41c5da894d0f3a 0x24e2499c8ed08ea))) (q (q (w 0xc1c32a8a691496 0x11d42b4855d1266 0x1252499c20505a2 0x1c4c4d8812d07d6) (w 0x25343ce879515a6 0x65c2a58475020e 0x7044aa8dea9497 0x2c9c2ff8795124a)) (q (w 0xd4c799894d1fb6 0x2e7c49c8505021e 0x24b41ac8d551e7e 0x65c5258fe90602) (w 0x814499891b0a96 0x3b407f884f11de 0xdbc07083b501ea 0x191c46e43b5910a)))) (q (q (q (w 0x30a47dd48dd887e 0x77c60b8107022e 0x35dc8028a9b067a 0x19bc16880f51f02) (w 0x1aec27588dc9267 0x5fc0c18acd06ca 0x1c744aa880f06f6 0x1e743ca8aab0ec2)) (q (w 0x2f6c5da894d0312 0x14428892711e2 0x9dc100830306b2 0xbcc0e08323067a) (w 0x40145388a271536 0x24cc33782d10952 0x3f94092437b88ea 0xcf41008303051a))) (q (q (w 0x214246ec66f05a2 0x2a40504a4b9e3e 0xfec37a86ff15a6 0xa2421f8395082e) (w 0x60c24a86bb09d6 0x26c4407812d02fe 0x1e5455587130e3a 0x6245da894d0f3a)) (q (w 0xd6452584750aba 0x1ddc092804115ca 0x12a4083837b01da 0x11d41da893301c2) (w 0x23cc1d18b2a8153 0x402407680ff06da 0x305c18381bb040a 0xdbc16880a91896)))))) (q (q (q (q (q (w 0x2372054c3b50cde 0x398a177c0ed05de 0x3ddc3ca437b8d96 0x11d4083855d129a) (w 0xed61a28fdb124a 0x2f9a21fc2d11fb9 0xc043a586ff83b2 0x3b44778205060e)) (q (w 0xd144a483b5087e 0xed61688885119e 0x19bc802855d1d4d 0x1e544d88bb8887f) (w 0x41c23a855d129a 0x2f9c57281248e97 0x3f6c0ec84a90e96 0x3d425482ef164e))) (q (q (w 0x2ec442e42ef81da 0x2c9c37f87a08e97 0x305c183833d040a 0x3fc3a582ef1896) (w 0xed4337843f01da 0x2a605482d101c2 0x1ddc177ceb71171 0x1b045f743b58152)) (q (w 0x1bfe7b78234887f 0xa642258255056e 0xc042f0897511aa 0x19bc18382d70cca) (w 0x31042ae90128e97 0x21641da874b08ea 0xed625480a91172 0x22ea16fc2df1881)))) (q (q (q (w 0x2a445c8f1f076a 0xdcc1bd88ae876b 0x2a410388b911c2 0xbbe05483b505de) (w 0x28d44c588011c39 0x3adc28784930f0e 0x11d455c855d115e 0x22e417788a510b2)) (q (w 0x2b2a054c0e10152 0x1d441740e18bc2 0xed631285ce85df 0x23762a681911b19) (w 0x1b14479c46f0b15 0x252603e88ee9267 0x266623a899915e5 0x360a525c18b1b19))) (q (q (w 0x17942d74a718d8a 0x185412a4ab98c16 0x86610c86a29657 0x17a45edc6cb0d05) (w 0x20c03e87a697df 0x3d419e82f89aab 0x387636f8f569aef 0x2fa26bcc4dd1af1)) (q (w 0x2bca4ddc9bb143e 0x7d41194a1f9366 0x26b64d68ef09ca7 0x1a0a69dcd3b0f39) (w 0x32f2753c5e90d7e 0xf62d885af007a 0xbe416981d904a9 0x2c72169c33d05e6))))) (q (q (q (q (w 0x3b43f54b1d8a1e 0x23845e58ef4997b 0x7047294bcb9166 0x394e23a8989200e) (w 0x1242525c54d1495 0xd344524e919d22 0x2d5e5ab81329e67 0x3f2266cccd90265)) (q (w 0x28d45794f77834a 0x3f760a8817e9f93 0x26243ca89b11a61 0x163c1d684751dea) (w 0x1254170859c9313 0xb864d889550e8a 0xfec0e080031bc1 0x35940fa822f1a63))) (q (q (w 0xfb46128cc500ca 0xb843b687c907de 0x163c289850b1312 0x24b41d683cd0432) (w 0x2a423a85df0c72 0x34c4119463991da 0x33140328d6503ea 0x1f241f783ed184a)) (q (w 0x26241e682e10eda 0xeb405484750b1e 0x112c7ec86fe998b 0x3a6c7f582d712ea) (w 0x1408386ff840e 0x144c2858cc5125a 0x23b423a84a90432 0xcb43438639110a)))) (q (q (q (w 0x202462042198152 0x86610c89248c73 0x24e264ec3611939 0x39043fb42198432) (w 0x86636582189a63 0xfea720c2070e95 0x29e461e4fe59466 0x3104083880b0dfe)) (q (w 0x22142548c290aba 0x24e410c85e508ea 0x30f623a8a688433 0x202a7f5c2072015) (w 0x1b2c10c424f849e 0x81c612892c8433 0xdbc369500783ea 0x1b6c4a6500b8432))) (q (q (w 0x1b6e287855314ae 0x6a4289850b1989 0x1a1c48a8c11024e 0x12a443889131c82) (w 0x2a416380a9065a 0xb1c0544cc58bd2 0x402c10c8cc4a027 0x30f44224cc58eee)) (q (w 0x33168098cc50432 0x1aec219828913e1 0x14342838ad30306 0x1c74407832b064a) (w 0x214c46e819106c6 0x41c4a6879d1556 0x404e2a588f108ea 0xe7a4d6c9ad1275))))))))) (q (q (q (q (q (q (q (q (w 0x2f1c4d650159782 0x141c429832b064a 0x249c47884750a1a 0x11d46da50178a96) (w 0x390449790171b6b 0x2a4254854b2026 0x249c4448219123a 0x24ea662d00b198a)) (q (w 0x405e23a83ad134a 0xb7a80cc4ab0b81 0x40761e6901b88ea 0x21c42548e41122a) (w 0x40864b283eca03f 0x8648058777203d 0x3fea3bbc0a9058e 0x7741d2823700ca))) (q (q (w 0x2f1a7e2c2b71f8a 0xd94786901f8656 0x290435d819110a6 0x203c7e28ac306b2) (w 0x29bc4b18aab0f5a 0x222448e85e70a96 0x24ba561c3cd11e2 0x12a48098ac31c82)) (q (w 0x247466280a908ea 0x402c3bb88890432 0x1dde6fb88088433 0x2b0e48d86d1119d) (w 0x2b0c36586cd1189 0x142c4f84ac38432 0x179c3404cc58a26 0x252c1918c5c9bef)))) (q (q (q (w 0x25a44078c5d8d46 0xb040c287951556 0x1a1c2a58d8d129a 0x24e428788cf08ea) (w 0x402e22688649f8b 0x2b0c10c81071f89 0x262c4008c5c9f8b 0x3442498787146a)) (q (w 0x11d4254848d1d9a 0x152c160819d0d0e 0x317649c850f0ad2 0x213a809c2d911dd) (w 0x8644678ac318ba 0x6141c34c5d9f8a 0x1a8c6a983590646 0x1a1c2a5894b0582))) (q (q (w 0x1ebc3c3898b119e 0x124c51a88011362 0x11d449c850f01ba 0x2b0c10c80a918ba) (w 0x1f4e3e9860698bb 0x252c1d68329050e 0x1a8c34f8ec91a72 0x25a464c880f0922)) (q (w 0x25343ca8aab1362 0x152c343850f08ea 0x352c0bc898e9f8b 0x252c0bc8572a047) (w 0x1e1c4d8898b0f5e 0x1cec37180df0926 0xca419885fd0c3a 0x232408981152046))))) (q (q (q (q (w 0x2a423a84a91c82 0x152c287885d117a 0x5e60548fc5020e 0x31727e2c10f1769) (w 0x2b0c10c88d102f2 0x3fe20bccc5d0d9a 0x29e425683c91f06 0x2024405850b1362)) (q (w 0x15746088113022a 0x11d410ccc291882 0x2a449c832d11da 0x317623483c09587) (w 0x400a561cac3119d 0x2b0c4278f83910a 0x11a42c54ff982f2 0x3ad40c3882ea047))) (q (q (w 0x14140d2858b08de 0x374087855d176a 0x123409384a909c6 0x15bc30c8dc8a04b) (w 0x1a1c2a58d390d3e 0x26c43d78a351002 0x37424987871316 0x409448d850f08ea)) (q (w 0x24e40bc80a90582 0x3faa561cff91586 0x29fc1bc4dc98cde 0x3fe62998ec49fd7) (w 0x5e656181791cc5 0x3132561c189025d 0x152c5da50258bce 0x3de63378f78a04f)))) (q (q (q (w 0x40a60ce83e10721 0x3d5a760c5ff1d81 0x6ec1184f578e46 0x62c75a502b8372) (w 0xf541e98f44a05b 0x342c8098e9a87a7 0x40be362891aa027 0x6c47fd503182f2)) (q (w 0x152c1d68475202e 0x31c43258fe28363 0x233c37982e1101e 0x1e54555861d0c36) (w 0x1b1c28685070f3a 0x163c6da893b135a 0x5e40548475125a 0x15342ef83ad11da))) (q (q (w 0x41c7295017a062 0x11d47fd81b100ca 0x20ba0d8c54b075a 0x3d04569819b08be) (w 0x233c08381170322 0x221425486c70dfe 0x137c0d8892d0dff 0x405c24684a90ad2)) (q (w 0x6c642781792062 0x14344078bc71ed1 0x24ec4db8aab0a0a 0x179437f892d079a) (w 0xcac1928c690c16 0x64442983630646 0x123425484df11da 0x1bfe48d84750a96)))))) (q (q (q (q (q (w 0x1bfc729c6c7119d 0xfba37fc84f0d8a 0x1bfc49240218042 0x6c60d880a902f2) (w 0x1aec21a828918e1 0x2aac38e880f0306 0x23744a684130f3a 0x31a42a5847515a6)) (q (w 0x246a37fc3630322 0x3d0646786c90a96 0x394c06e81971d69 0x6c42ae9031021e) (w 0x24b20d8c1790152 0x404e03290131ff6 0x2b3434286471d21 0x11d41d681b102f2))) (q (q (w 0x2aac4d88955101e 0x405e2ae894d0f2a 0x405c46782c114a5 0x405e42781b102f2) (w 0x404e6f890130289 0x67c068855d08ea 0x246c80b8107075a 0x199461d5031909e)) (q (w 0x24b41ac86731d36 0x401c1e383cd0602 0x258c51e898b095a 0x11d41d684950f0e) (w 0x40c480b855d020e 0x214c19586fe9877 0x401e0018c028dff 0x54c3ab871b0301)))) (q (q (q (w 0x1c5404f829f0e37 0x31a437186df0e76 0xd8c08a832b064a 0x6140cd882f10a6) (w 0x3b3406f80d711da 0x12a4246829f81a2 0x1c5605481070ad2 0x3b340738ff111dd)) (q (w 0x123425485691a16 0xc14121836c9a17 0x1954330869300e2 0xc8c63785050d5a) (w 0x342c0c2885306c6 0x22140bc80a90e2a 0x1c561b781070362 0x1c54685cf83119d))) (q (q (w 0x6c42ae8c3b202e 0x197455c4715909e 0x246c29a8a7194e2 0x78e427889103c6) (w 0x404c61dc3a51f79 0x11d40688535033e 0x12542828c3a9d9b 0x1e544d88ecd176a)) (q (w 0x246c0f18475129a 0x77403841e3909e 0x14d43058d7b14e2 0x246c0f18107110a) (w 0x6c438a89250aba 0x78e2a5807182f2 0x363479f8107053d 0xd8c19189ed0a0a))))) (q (q (q (q (w 0x12a4246819110a6 0x6c40bc80a908ea 0x1c42b48715124a 0x213c685884f03c6) (w 0x15747aa40718362 0x2a403880dd03c7 0x1c56442833a853f 0x246c0bc829f119e)) (q (w 0x30ee5f3838894e3 0x1ac4685c2c10c26 0x22141a68bb50a0a 0x29c406e810f0a96) (w 0x6c4038829f119e 0xa52038c1790152 0x24520d8c5d3155e 0x255474842959afe))) (q (q (w 0x26243ca86851362 0x163c1d684751dea 0xb843428e909313 0x2b0a170c9b112aa) (w 0x2abc3564a71821e 0x41c3b68e069587 0x163c1d6898905c2 0xb82703c3cd08ea)) (q (w 0x3d5a170c58f075a 0xfb449d81fd08b6 0xb843b687950f92 0x2ae60dc8ab89d23) (w 0x9a2766cbc510b5 0x272a79fc38b051a 0x8827aac1cb075a 0x177442443098612)))) (q (q (q (w 0x13827abc66f0cfa 0x3e0e254848d0ad2 0x14d479fcf3f17a1 0xd347c18fcd034a) (w 0x19bc6ca883505ba 0x3ef60e58de09f07 0x3e0c7de8dc5108d 0x11d441b866f1eae)) (q (w 0x287e50f856e9eaf 0x31342ee88792001 0x301a7c1cf1f1eae 0x19847ca4c0788be) (w 0x17742f1891e9f2b 0x24ec17087949fe3 0x6747d6501388ea 0x404c337867d0bc6))) (q (q (w 0x3e0c78f8f570a96 0x3b3c5db8ffa9f5b 0x285430a80770aba 0x2e0c1b48be7104e) (w 0x294c4898bb78716 0x21c444b8e07069a 0x3eb40ce866f1af2 0x3c7c7ab847501a2)) (q (w 0x2edc5294e079f06 0x244c438819d069a 0x3eb46bf88971f7a 0x11d47ab8f831c0e) (w 0x178c4634a539e3e 0x11d449d879505c2 0x17744644bb78a96 0x19bc462867d176e))))))) (q (q (q (q (q (q (w 0x294e529883b1afe 0x27946ca857b09c1 0x20e41a38bff13fe 0xeb44dd49e5906a) (w 0x17747f888b31377 0x2d2c3e68db893ff 0x163c3ca879912aa 0x22bc4588b0f14de)) (q (w 0x2ede1e684751116 0x27fc5db89bb1ed5 0x35e433e869908ea 0x177445949bb9b8a) (w 0x26ea5ffcbb713ff 0x2c3c6e049bb869a 0x19bc4dd4db99162 0x26ee254848d13ca))) (q (q (w 0xd1c5ca857b18ad 0x36542708dc513cb 0x20e433788350952 0x37144d38bfe972b) (w 0x35e40a0834d0cfa 0x26ec5ca866f1b2a 0x269e5298f1f091a 0x269c4ddcdb31149)) (q (w 0x40b24d3c6bf14a6 0x2e5606e8a53821e 0x49c254848d201d 0x30025ffc569134e) (w 0x152c5294c01832a 0x36ce3278a209af3 0x381e0e58dc19eaa 0x370269dcd3b1299)))) (q (q (q (w 0xbb26e0c1cb075a 0x157469d4f558646 0x3edc7fb4f57821e 0x3d6e1ca8f5a9ed7) (w 0x3747c1c0791ead 0x206403a8f569f5b 0x3eb442a8897035a 0xa2c1344f5781ba)) (q (w 0x14d40d28bd10cc2 0x344802834d087e 0x2f9a145cf830d86 0x27945d58dcf03ce) (w 0xd1c1688a27199e 0x1b0c33f888b10aa 0x2ffc7ab900f0516 0x49c78f84a9091a))) (q (q (w 0x3e1a145c66f134e 0x1fea4f2c30315f6 0x1ac437989550bfe 0x12bc282879d0f2a) (w 0x216a5ffc475176a 0x38143fd4dcf8c32 0x3e0c4464e0585da 0xa2c4d380dd1e3e)) (q (w 0x1a4c13780c6934f 0x26ea063ca930d62 0x1ab2145c28b134e 0x221480049a78d22) (w 0x3d5e145884f1527 0x28e651c89e90469 0x246a7c1c0711141 0x35e606e81a51af2))))) (q (q (q (q (w 0x3e1e62b85051f89 0x3d047ab8b951171 0x294a5cac6c91236 0x31941c64a539aa2) (w 0x1ab430a869317ce 0x249403985050d62 0x22145ff8d3b176a 0x35e408788b901ba)) (q (w 0x15741458f571172 0xe2c0c28f52976b 0x22147c381e717ce 0x3d5c6a88ccf0422) (w 0x2ed65da855d0516 0x3e0a5c7cb8f17cd 0x2ed61458931176a 0x3d5c529828b172a))) (q (q (w 0x2ed4364891b1e82 0xbb2529c34d0516 0x34cc6a74b339666 0xa2c52988ce972b) (w 0x188c20782548517 0x1a44349885b0c4a 0x294e30886130cba 0x1ac45dac61304a9)) (q (w 0x2ffe32e86931a3a 0x78c1454d338d5a 0x3f5c0f188469a77 0x3d0630f8a309af3) (w 0x1c6a791c6731e45 0x1c5c4438a810512 0x1b8c0038d1b0e76 0xcac1928c69022a)))) (q (q (q (w 0xd8c42981910dfe 0x1e06b80df0a96 0x2912144c32310a5 0x99432246ff945e) (w 0x16447018dbe8e2f 0x3acc5fd471b8bc6 0x1afc30586550cae 0x1c5c2d74e038bc6)) (q (w 0x9942d747179ef6 0x14a43574eb39ef6 0xd745e34f578d22 0x3bba7c1c6b90d6a) (w 0x3e0c323868f178e 0x1bcc3e6880f1f4a 0x1e64555850d0a0e 0xf3449d8a9d0f3a))) (q (q (w 0x11d46e088df1fe2 0x72c3c74eef8a96 0x1e3c49080068f1f 0x3740d484750a0a) (w 0xa2c35f8c4d1dde 0x24a4003478f8bfe 0x2b327c3c0dd0352 0x3e1c49d8aab101e)) (q (w 0x11d43c786ad0d0a 0x3134777854b0bba 0x1cba3c7c28b0d7e 0x1ac42828f87079a) (w 0x3bbc2ee84750f1e 0x1cbe14586bf189a 0x1cba3c7c1f5160d 0x22ca397c28b0512)))))) (q (q (q (q (q (w 0x31342ee872f176e 0x2122397c5690d7e 0x1e547414295852a 0x177414a83cd05c2) (w 0x11d46e080dd1dce 0x347412a42e18d7e 0x3bbe32e8693176f 0xb844898d7f1af1)) (q (w 0xf1c74142e18516 0x1cbc1704d799446 0x14d45ff843e85c3 0x19bc42c86bf0bba) (w 0x141451d8b3a887f 0x22cc4708db90b1e 0x22c458786bf087e 0x10fe6bf883900f2))) (q (q (w 0x43c0c483c712b1 0x82c3128a230aba 0x216414585dd155e 0x13a25ffcd7f1072) (w 0x2cec088855b1fe6 0x36e42c78ffb16a6 0x2ffc45988e11796 0x35fc41c8079087e)) (q (w 0x22bc58788a708ea 0xb8639782e11162 0x178c30586bf0369 0xb8642f82e0836b) (w 0xf344c4858f1d21 0x11d462685dd1136 0xeb4447889d0d7e 0x1e443898a70887f)))) (q (q (q (w 0xeb406e84950516 0x225c6bf883708ea 0x226221fc88b087e 0xb86170843f10be) (w 0x28d47a38fb91c51 0x10fe1d6847515ce 0x187c3ef89651e8d 0x3f8c2a586b516e6)) (q (w 0x2ac433b864f0c8e 0x10fc407874f0f86 0x37c1d688ed1262 0x11d41458dc101ae) (w 0x18943ca8d78887f 0xc8c55788170416 0x1b144428d33110a 0x1752397c6730a6a))) (q (q (w 0x219412a84490416 0x197434886930b0e 0x1ab430986330c56 0x1b144428a1b0d62) (w 0x1882224c6730a6a 0x150435e84ad0792 0x346c6ff8bd90d1e 0x1dc560882f0542)) (q (w 0x1f943928ec703fe 0x20247dc80030dc6 0x9dc395876d0f2a 0x24c41918aaf102e) (w 0xeb40e5888511da 0x67c29a80d701be 0x374427843f1236 0x112423a828b1b82))))) (q (q (q (q (w 0x246c0cf83ad0e5e 0x370406e884f087e 0xfb2224c5b708ea 0x258c57384ad1d02) (w 0xf3433b87bb0f86 0x14d40cf8449125a 0x213c21f891b0d8a 0x11d41d68dc101ba)) (q (w 0xf3c1e48f8c887f 0x124453780df01ae 0x202c4d88a79092a 0x18fc30c8f691012) (w 0xfc1e0841f0a7a 0x16bc7598355074a 0x175c2c88f7b0b5a 0x152c3058475091a))) (q (q (w 0x14140038a9c8893 0x1e14588ed1262 0x1c35786851599 0x2aac40783cd0c16) (w 0xa2c224892d1276 0x22e4450843f124a 0x246c2a5893111da 0x246c144847505c2)) (q (w 0x1e17088b90516 0x10fc492853513d9 0x13b43d244498d8a 0x258c51a84ad130e) (w 0xe9c24c87470e9e 0x15a434c8475074a 0x1bcc7d2883e8933 0x12545a9879100d6)))) (q (q (q (w 0x126614584750932 0x7ac005803712f1 0x360c348860b1886 0x3a0a315c6c50a6a) (w 0x1464230472f879a 0x1dc20987850f52 0x3ee41f783ed0006 0x1e644d88b4b0922)) (q (w 0x18ac1d2872f0f2a 0x34406e884f033e 0x175c49683cd0932 0x360c13b865d1ef6) (w 0x11d429a8355155e 0x221447689310d32 0x15a421f89250c16 0x1c22483230d8a))) (q (q (w 0x1e17088b91142 0x3b32170c5d71b6d 0x33f221fc65d0d0a 0x2caa224c0730326) (w 0x1c2c60044618d26 0x146639a8bd88933 0x12ea315c0670265 0x39623c2c19700f2)) (q (w 0x118435847a589ba 0x2d6a230caaf0d5a 0xb9242fc6151fbe 0x3cc5aa49898386) (w 0x1bfe37f8ad49657 0x122a27ec4fd02b1 0x213a066c0cd09fe 0x19b479e41e383c6)))))))) (q (q (q (q (q (q (q (w 0x1e6e267879a89ff 0x3e2a11fc2d1047d 0x1b140db4b558996 0x2ae60df8ab8836f) (w 0x2a425adc6731a39 0x97c66a4a918732 0x155e23d85569797 0x2e425ffc4cd1ce5)) (q (w 0x6947fa4b91837a 0xb4e7e882d299ab 0x2b4a529c5dd14a5 0x347a84ad38322) (w 0xf4e1cb83d29a3b 0x387a685c6c71a15 0xf3c7da4d798bc6 0x2dce66b8b729b6f))) (q (q (w 0xf0a0d8c5df0361 0x109c34185a51bea 0x1aa426b8659093e 0x36e65cd86550a5a) (w 0x16ac6754dc18d82 0x33ae0d38d1c8b57 0x36da525c10f1495 0x19ac73c4d1d872e)) (q (w 0x371432b8d789b6f 0x11d43c484088caf 0xd4c29a8c568f13 0x1ac270fc6c11af3) (w 0xd4c29a8b270b4e 0x35e62ec8d788b4f 0x11d46f082150f11 0x3d747c084e08f13)))) (q (q (q (w 0x2d4a714c48d0952 0xa541d68789079a 0x123432b8db7108e 0x35e4626429588ea) (w 0xa523c4ce290d82 0x38a42b48d3b1afe 0x195c2048898852b 0x152c49d87951362)) (q (w 0x387a5a9c475091a 0x225c360867d0b4e 0x19bc3c4889b16a6 0x2ed214ac007052a) (w 0x169e35686b10d26 0x1d409a4789955e 0x3c7c14a4b538326 0x1954330830a852b))) (q (q (w 0xa2c14f8006976b 0x78a14fc2951262 0xa7a0f1c28b052a 0x213a0f1c1e31f02) (w 0x1bdc450428b8312 0xa7e0e482e8852b 0xde269dcf210291 0x2fdc35d46ff8dfe)) (q (w 0x1cc0c98b5697ef 0x78c6a8800696af 0x78e68d8216800f 0x31a10bc07f028d) (w 0x2f7c2ce40c79b16 0x1cac39489551316 0x14d40638a0697bf 0x309a063c6c506a6))))) (q (q (q (q (w 0x1afc5f14a07821e 0x1afc731800697c7 0x24c40388006984f 0x107c1e04007984e) (w 0x164475882e080e3 0x15745fb84ac984f 0xd6435d4bf786c6 0x288c33286190616)) (q (w 0x12bc1e381070ba2 0x19cc4b1898b14de 0x14d458f4d518a96 0x2ae63628ab90c16) (w 0x9526bccfe1144d 0x2ca2639c35318e6 0x93431288771ede 0x38a632e86ac90ef))) (q (q (w 0x25f272cc54b1ec5 0x1bfa731ca71021e 0xc945e54e7386c6 0xbb46a887469cf3) (w 0x34cc3c483230416 0x2c62740c6730a76 0x19946a883590e12 0xc8c5ad820b0dfe)) (q (w 0x65c3398d330f12 0x31344804b198a96 0x2c6629d8b189d07 0xc2c1e389631531) (w 0x199451183590e8e 0x189410586ff05ce 0x34cc3c4832316b6 0x29da54cc6730a76)))) (q (q (q (w 0x335c4a986b519d2 0x29de3dc88111e1a 0x1e46a887090269 0x2c643c4888b0416) (w 0x206a58cc1970a76 0x115422f86430562 0x1e2444586250f0a 0x152c0cb853b1532)) (q (w 0xe643248a769533 0x2c643288a9894ef 0x2dca54cc0071d06 0x285c4c582e90c96) (w 0x33f438587090542 0x1e140e5813508ae 0x22e4450892500f2 0x65c2a58a990d7e))) (q (q (w 0x34543fd4a998b6e 0x208c50b895508de 0x4d414d82a30e16 0x23dc0e5807919fa) (w 0x2c6647c88ab1126 0x2c1c77d82cb103d 0x285c4b186ed05d2 0x1c24387829d0542)) (q (w 0x72c09a8cfd0e16 0x225c489891700f2 0x72c50b8f549a2b 0x2284492870b1a66) (w 0x19cc75282950a5a 0x34562db8d15052b 0x345445c8ea5115d 0x345633980071632)))))) (q (q (q (q (q (w 0x1e45bac1cb16e9 0x225c48988af1d07 0x3a9414a88b89d23 0x2c6468a86511d22) (w 0xa5633980070312 0x2a6414a86bf205d 0x22dc1658bca852b 0x2d2c3dc82e90ff6)) (q (w 0x1c4c14e8a1712aa 0x4d467e870b0e1e 0x1fee0e58079032e 0x72c50b89551c09) (w 0x2a643858a709533 0x1fec48d86c50a5a 0x240445c88a1124a 0x1c34c82950bba))) (q (q (w 0x3a943fd8870852b 0x21643cf85dd0d7e 0x4c442885510ea 0x1a6414a8017001a) (w 0x3a0214ac673000e 0x72c0038841106a 0xba43798a7690eb 0x16dc43a865108f6)) (q (w 0x21140c8854b0396 0x21042ee86bf1d4a 0x213c41c8837108e 0xa560038673052a) (w 0xb340858cf905d1 0x255e4ab812e90eb 0x3dd417681d11041 0x2c6650b8efe9043)))) (q (q (q (w 0x244c67cc6c11d49 0x225a68ac92511f2 0x3816450889319f2 0x1382021c04303fd) (w 0x2f8c3058b631dc2 0x3c3422b85189d03 0x152c78187850d76 0x1c4c3dc87091316)) (q (w 0x14660cb8079026a 0x1c6a748c29d13e1 0x182c5b18e811d4a 0x1c6e2ec866b0d7e) (w 0x1e12740c2950952 0x3acc2a585191066 0x24c42c885d70c16 0x1c2c50b8fa511da))) (q (q (w 0x14660cb8079026a 0x175c3058c271d19 0x146448d852d1067 0xa5474080071202) (w 0x149429b8fc68a33 0x146438d88a08a4b 0x22e228cc2950952 0xa5425485190e36)) (q (w 0x146438d884e8a33 0x283a14ac4a9052a 0x2f2a28cc0ef0906 0x2c1c45b82cb04f2) (w 0x1bb45a587b905d2 0x1c3c3898a171632 0x1e409a8cfd0e16 0x264456542e98396))))) (q (q (q (q (w 0x250c09745378d32 0x62c2a6810f0aea 0x204c1a68b829323 0x2b2e41a8185031e) (w 0xba2706c53b1c19 0xee46864e818d32 0x16b4759863d0fe6 0x16442eb860b09ca)) (q (w 0x24940c58e809a1b 0x1c48084a91a1a 0x15a4450884f1172 0x36dc14a88cf0d8e) (w 0x3a0601d84a69a1b 0xe361c682ad04d1 0x1e454c870b0f79 0x228445c8833124a))) (q (q (w 0x1b2400389010a5a 0x213c4678d0d1236 0x1e7a14ac2951b6e 0x5c00680130a76) (w 0x6f40dd83069067 0x3ac677285749a1b 0xdf262dcc5b0165 0x5da759cbd91a36)) (q (w 0x2d2766c0910202 0x15746c84ee18886 0x178476c4d91959a 0x3b9600384a91202) (w 0x81c2db8ffd0e95 0x372402f88d49df7 0x9bc0f94dc98bc2 0x29da77fc2311e9a)))) (q (q (q (w 0x29de2a584af08f6 0x1c243898963119e 0x233c0cb810f025e 0x3cf614a85b71e3e) (w 0xc547a3c28d04a9 0x99c33281bf1d2a 0x178477d82311b92 0xa6c77f4f51840e)) (q (w 0x1c443af837d127e 0x6240f98f51025e 0xc0c1ac8ba3173e 0x41c32e86650b22) (w 0x23142f0874b1b92 0x3b9479e891b10e2 0xa5410386730952 0x262c30c89cc83e7))) (q (q (w 0xf1c3d68a2312c6 0x1d2e2a587f90aea 0x1ab2772cf1f119d 0x258c53b4a5394a6) (w 0x38253bc7090e26 0x4042524eff8d82 0x233469943bb8776 0x1c22466c8850ce6)) (q (w 0x15745388e63158e 0x7cc77f88cf06c6 0x1b0c07041f3852a 0xb046858644958f) (w 0x2214103874b08aa 0x2b1c48d834d158e 0x43c0c585df0d8e 0x221419d8ac71236))))))) (q (q (q (w 0x7ce14a81f3158e 0x186451189751751 0x19244a986b506b2 0x258c339854b1aa2) (w 0xe7c46a433b9316 0x107c1e14ba98746 0x398e16b830a9aa3 0x3a5277fc2cb05cd)) (q (w 0x18641ac85d50cca 0x12cc4e68953078e 0x19cc4b1898b095e 0x18645eb84ac9e7b) (w 0x213a5ebc6bb12a6 0x7ce14a81f31e3e 0xdfa14ac0ef0fd9 0x96619582ed04b2))) (q (q (w 0x1e22561c53b1585 0x6da7aac1bb0406 0x2dc460780131fb2 0x173c2e884a50c46) (w 0x197432f86930d22 0x303e2ef852d0caa 0x19843428bc51b99 0x258c4c58d050cba)) (q (w 0xf1c5944bc58d0a 0x262c78284b30c32 0x233a594c10f12c6 0xd0459487571cae) (w 0x303c356832306aa 0x2ae425485df0a5a 0x7cc068852d1eaa 0x1a0c55d1236)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,562997787881906198),(3,16979255381),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(16,1477219165248200709),(17,1121523314164293729),(21,11363505130768278126597),(22,130868728892618215167950853),(24,8560104494653659848837),(30,8560320698774942154901),(33,1324114368627269641),(35,10551960982613844508679),(39,84929621543246900267909127),(46,9076770979996205891737),(48,9076770979996205637767),(56,116562259910788),(71,1207024626471903236),(78,108313439240333),(84,761166616981053492),(88,7674638250120938897544),(96,37783433354953239219109968),(99,9335079445719279796372),(102,117661972979867),(112,140754200354985),(114,71939794175233697900789892),(140,968373436022988947),(171,8080619758073133826195),(176,131407076270254),(188,1135000021944164437),(212,548888),(214,1139534413736198289),(215,9445746396616225054880),(216,633901773749043862782241743010),(217,116561924366501),(218,1139547610292060348),(219,1139538264174731440),(227,10920927390935567114248),(233,10773132750418941878276),(234,10773348923201055662084),(235,10773389486384832880644),(241,8194826372417464354146006098804744),(242,16711876777),(245,810742502202318980),(246,1121531562716471449),(247,1026915284316102788),(248,1026919682362613892),(249,9335092931777203462164),(254,108209708004949294739423255),(255,1324114368627269638),(263,1035923583082487942),(267,65287897906426778783719557),(268,2535563670042060196053857889386549),(273,37783433354955438108090450),(274,9187437930889862357145),(275,2535576054278599099717986134999084),(276,1139546509908025497),(278,1603336999258464292),(287,125906229338245),(288,1769972931565568044),(292,972894630453649558),(295,1724939137335443543),(297,11363649245956354228265),(298,102266259734690),(300,96725429056282854917668884),(308,77380587498732848208527522),(324,103910358917173),(325,136349642924065),(329,13825794191),(330,7859123705255805616180),(331,7047444454062500708488),(335,11363433067675876753413),(355,68725986828341),(359,32038858743756181790359570),(361,99517480640660),(367,562997787680620609),(368,129757876101284),(372,307039658698626641183683846164),(375,136349105725449),(383,959366238378991749),(384,12752044182),(388,1589797059492610056),(392,1135025313731870844),(395,9298023808193998979227),(399,1108009767241474203),(409,32947139582506186584784942),(410,37480611392548597437677612),(411,869298644079460514),(413,15238055567002373464151),(414,103915996954786),(415,19647332235236435579551764),(416,2854839792377997385212924286390219655137124377),(424,1153060607593193645),(427,19647258394221893753503752),(429,1783483730917580844),(431,2150158270771006118245676999983148),(434,25636356155),(440,8412530502476195242009),(441,4612122915425703477313),(442,10957658747848140128288),(445,16711950505),(448,1071984270166507591),(449,1477234008655077393),(450,1153058409375604951),(454,5192923322692747408753945948192913),(457,80273342496835),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(473,15385048483766427336781),(474,9076843046387410395302),(475,11953940565911115702276),(477,990909030104408197),(480,116561924366468),(481,125358017388676),(482,125358554259588),(489,262474421489161483201370275844),(491,12027736550504854511622),(496,106115557081250),(497,126457663250566),(509,15053020595190753755202),(511,923326993851793540),(513,126457663250575),(514,932334193106534532),(516,1531279404348096532),(517,986377388634980484),(518,1387177408666705956),(519,119860593524899),(526,1121520012542263444),(530,1153060606586691772),(541,463924093771915289),(542,108211847827261846859669536),(543,115461677160245954446368862),(548,19646815640836177815306257),(560,9445872502353861918882),(568,10330559516384411435016),(580,986386184996552851),(581,981902380739747986),(588,15348127941031868137489),(600,188022327492615),(602,1040437078246555688),(605,29319919473846178935898120),(608,999917878962077846),(611,1540284404713701401),(628,15053034108739421585474),(630,1531276106215890964),(631,129661795582611912733114394),(634,37783433354935644885319712),(638,122608030015634),(639,139104932864215),(652,139102718173331),(658,9335047913926496157736),(667,9335174025163100127296),(671,9445854497302006898841),(680,1585320400517718048),(683,188022595969049),(702,2398355975300804935697),(703,1720442134777831503),(705,8302034753247350751377),(713,15436906723),(719,1724914395572043808),(723,9445872497403912110242),(725,140754468642997),(734,1612345298024652847),(740,990911778010693765),(741,633900564823228747904940826758),(745,1108012515215138985),(749,130857387729065),(758,25389988159855548839403526),(763,15385039467769401614361),(764,4237626170582651432904893260144566382616428548),(765,68916889258320926755881092),(766,563010433473847383),(771,1639370194458083372),(772,1639378441399271468),(779,1135037413527748780),(784,1648378493358686254),(788,71335183682455599869984942),(789,10330361346455935041543),(796,228706807898177),(809,1927607717301207090),(811,139104932896980),(827,13134545706773861802025),(843,138555311210682),(850,14020088505352482988085),(874,1751936540138848260),(875,118209446748295),(876,1769950938648330244),(877,4612122915425703395350),(878,11806208974137992675345),(879,1787965337157812228),(880,1751958533056086060),(881,1823994134176776196),(882,1842008532686258180),(883,1603340847750471748),(884,15385147558008749203476),(885,63475689939775532546818195),(886,3481897),(887,1337586683192983560),(888,14352044320389790793794),(889,3547445),(890,307041169819187842248950251586),(891,1261030437799796756),(893,3350797),(895,28412155116929533650141204),(896,3547409),(898,25389877416323669033009156),(899,77380587521266241387331744),(902,3449113),(904,3514649),(905,3547417),(906,1139547060267655337),(907,633896635297792662644333117608),(908,3350811),(909,626472924034100633793388150936),(910,3547423),(911,3252517),(913,3252519),(915,3350823),(918,10920927384338228887577),(919,188023401275474),(921,3547433),(922,14942340130748496445506),(923,1139534415213011092),(924,1783483730447679532),(925,1819512527466643500),(926,1842030525603495980),(929,3350833),(930,1878068121400131634),(932,1121523865665331393),(933,574473999819255121857583775766),(936,12987985061900917964832),(937,3579091739247529984008),(938,136904768675993),(944,3547457),(945,3318085),(946,3318109),(951,3579082725450534387744),(952,1157562007659970644),(953,1540284404713824326),(955,1724929240522702916),(956,115464959982556156892053566),(957,1044961022799618212),(958,80273342496875),(959,756685010740740136),(960,1026900988382969956),(961,262472305868950137102397882384),(962,29319919473864321951539220),(964,1153060607593136290),(965,37782916774043986845630496),(967,10921224648302719737864),(969,1531292599561445461),(971,990910679572062229),(973,122060220833945),(975,954843394345042004),(976,864771401797632064),(977,262472305979671137239970709570),(978,9445854485756329459865),(979,1134987379439861884),(981,963850593599782998),(986,19647258394216945212899348),(987,1035908187637710950),(990,1261055726097432584),(991,3449189),(992,3481957),(995,31133566489239492101455880),(997,3449191),(998,3481959),(1001,32947139744644019507281964),(1002,972895731307806868),(1007,56826748407459939490282327369790406660),(1008,684627416702812184),(1011,972865490711134341),(1012,1860053722890649650),(1013,1008886589873487968),(1014,810728206269186100),(1015,127006345101462),(1016,9335065929974743187604),(1017,1153060607526371541),(1018,5608413749481610649624),(1020,29319919505397767626555414),(1021,307039658698680690976886038548),(1026,3137845),(1027,864775251229179968),(1034,16980222145),(1035,15385039458423552778281),(1039,32040297616812779986280454),(1040,51177428023221085793878941840464576518),(1046,188023401308247),(1049,139103053307988),(1054,1121518367436087446),(1055,51177427936563469212387987541813526534),(1062,2150098845719447346883892655210500),(1065,53330676514869),(1067,22012256297),(1069,9187550532977523703905),(1071,77380587552798587014054061),(1072,8412530547011919970441),(1073,98967322140813),(1074,136354073264332),(1075,9445872495206566863053),(1077,9224493560170953719986),(1079,972895731307823239),(1081,139104932896988),(1082,26296092093637178211598355),(1083,70126220897294127646212265),(1085,15385147561309096288306),(1086,1878069770868924493),(1088,887298197302730884),(1089,9187514495383337353363),(1091,60479649620016),(1096,136349710737540),(1103,13134536697925339521029),(1108,107605761626495690752827428),(1115,12987985061900783452168),(1119,1044962122311188646),(1126,6491004974942357371011845908340761),(1130,1044962122311188649),(1132,972894629648474259),(1134,3579082729299630366742),(1136,1035926876180766772),(1138,119998505593084561080893444),(1139,1000352269719158941943664549920),(1140,881479806750528373025441333284),(1141,99517144924293),(1143,136349240836228),(1145,9445746396616224669841),(1151,107607384908447333017559072),(1158,1338760365869130634451910846971913),(1164,210014103412795),(1169,46525129998359798723265975957856714777),(1173,1477224662806372377),(1177,9335065932173967360145),(1179,14647106653327127003140),(1181,1540287703718486098),(1182,12618036870511105556559),(1183,1139548160517644476),(1184,1139548160517644349),(1185,2892057),(1186,29319919527889374464344072),(1187,135252682383510),(1188,9150346253019401756804),(1189,210015110283326),(1190,1540282755446382614),(1191,779213455983067284),(1192,114860497212369227316109380),(1193,210013029818430),(1194,3416421),(1195,28412966809682178847457300),(1196,28412966809682178847457288),(1197,136904768676053),(1198,227056533880894),(1199,11363577188362718978073),(1200,106115020243097),(1201,3383639),(1202,2810185),(1203,3800452665382459850760),(1204,3416445),(1205,1589839396126556220),(1206,37783433305410893599178784),(1207,37783433354953239219109920),(1208,37783433323428041827393568),(1209,923346238124015764),(1210,1071984270166614182),(1211,9445746397716005191887),(1212,8117549265121833009292),(1213,2810137),(1214,1265563178176757782),(1215,1540282755446104086),(1216,7674638263316085088398),(1217,1130524467246309524),(1218,77380587570808037050065044),(1219,1531274456680013844),(1220,11363464594523139973161),(1221,3383679),(1222,4612235516961863745596),(1223,563000536795168828),(1224,436896997979660308),(1225,70428452361209934345814166),(1226,1612349146651205702),(1227,8117540287063797440665),(1228,3800484193329906098198),(1229,1715907196182986784),(1230,274854729019115366590001463342),(1231,1589822351347335190),(1232,3137889),(1233,1724931989905735712),(1234,1544781406935744532),(1235,1153060607593504956),(1236,176479804309566),(1237,1715904446934171668),(1238,4058747622509366665298),(1239,1603336998386032676),(1240,3416405),(1241,2892117),(1242,1139538264443338948),(1243,29319919527919614859722784),(1244,194071185047614),(1245,1139547607807819828),(1246,3514721),(1247,1445708812874547232),(1248,1445708813008764960),(1249,1391648023146627120),(1250,1878030185027371028),(1251,210015110414430),(1252,3449173),(1253,25692699239112873404039188),(1254,14094852763866106617878),(1255,29319845709414273399390228),(1256,67076719509569),(1257,15384967400829514850329),(1258,210015110414398),(1259,1873533183140954144),(1260,210014103650369),(1261,1860043277261791270),(1262,562997786539589664),(1263,4501500985682430394400),(1264,1715931938080702534),(1265,15385147558010427047996),(1266,633899657538392573543294845096),(1267,815239503753166984),(1268,869296994543542434),(1269,1116976830227316788),(1270,1153060608197492924),(1271,1153060608666992819),(1272,262470492037476332793191841836),(1273,140754200305879),(1274,1107983376210641031),(1275,17181909208),(1276,12617949331),(1277,117110606307475),(1278,135251876823103),(1279,1121524412400320564),(1280,1013430876867567764),(1281,104464947290247),(1282,7859263343234412232836),(1283,549486988798468121),(1284,4612100396326377136148),(1285,1585320400987488321),(1286,84122639433780),(1287,1139529467276443796),(1288,1607853794636169276),(1289,12617949332),(1290,105015844151461),(1291,3416373),(1292,1153060607593390268),(1293,140754468577468),(1294,1535760461839237140),(1295,30528956037008634526974032),(1296,30528992889958886600376340),(1297,1071984270166769830),(1298,1071984270166769833),(1299,16980025492),(1300,693301132460930030030406492182),(1301,104465350074518),(1302,16980287669),(1303,3137857),(1304,4058707070319363227680),(1305,15089828501747556081668),(1306,3514709),(1307,9297843613625530097688),(1308,8560158547195238596744),(1309,1153060607593250925),(1310,3383655),(1311,2941285),(1312,210013231210558),(1313,14161330326),(1314,210013029646387),(1315,1139534415481462938),(1316,15384967400829514850324),(1317,436899747228958745),(1318,131407076188334),(1319,118209446723734),(1320,14429741209),(1321,633901773859751354871053779041),(1322,1481701871268839432),(1323,208915598639164),(1324,963862685744357416),(1325,1711489362825265212),(1326,1711436584052031539),(1327,1855518784765788192),(1328,869298093920936096),(1329,4612100385331395133472),(1330,2531625),(1331,14021128846212858257453),(1332,562997787680579609),(1333,2629929),(1334,9076816018191838306482),(1335,1540284404713799750),(1336,1261055728781828116),(1337,1387154318989631508),(1338,1585320401323089985),(1339,84930802400615733244723222),(1340,3449175),(1341,3137879),(1342,1603349094557589540),(1343,1445673074249859080),(1344,175928370536496),(1345,210013029818433),(1346,3449161),(1347,3579091732649654616072),(1348,3579082725450534092808),(1349,3579091732649788833800),(1350,1441240395807178812),(1351,83572547723273),(1352,32039670540121858879045636),(1353,139104865493145),(1354,210015110283329),(1355,3449129),(1356,1032519373351505834276999733268),(1357,12148048020),(1358,3579082729299831734292),(1359,1711498158918287420),(1360,1153060605781328048),(1361,2793801),(1362,15975263202941212065817),(1363,75264709114053204305444951),(1364,175926223011872),(1365,3514711),(1366,193520556703769),(1367,139100905914530),(1368,13134536697924198768681),(1369,4501442454832206561312),(1370,15385071001765033975876),(1371,210014908956737),(1373,1126026915603955899),(1374,136904768757913),(1375,16980025491),(1376,10920927384338698674214),(1377,9445872513898264248482),(1378,16980025477),(1379,1139547610426122409),(1380,13134568224770857803817),(1381,77380587377115861690359832),(1382,210014908899393),(1383,140750441693344),(1384,1026926273861558336),(1385,436896997979987990),(1386,19647332235247982129446932),(1387,37783433305411993916112928),(1388,1544788004811014176),(1389,1153058409375523029),(1390,14942340134597927993410),(1391,37783433354935644281241632),(1392,436896997308571656),(1393,792359005176793840755489079328),(1394,136901949825159),(1395,3514697),(1396,2695465),(1397,1126035161941188755),(1398,1477224662940590105),(1399,4612122917624860950560),(1400,1071984270167023791),(1401,1531279404817883218),(1402,96718677692073663508422681),(1403,4706086072895540145821421006397460),(1404,140754200223957),(1405,1153027620096827559),(1406,11806353092076257017881),(1407,1153027620096704657),(1408,436899744141484052),(1409,1153049059767738449),(1410,193520556802080),(1411,10920927384338228887560),(1412,972861642219069461),(1413,1477219165248233497),(1414,1711498158918287452),(1415,1026919676791791668),(1416,4612100396326712680473),(1417,37782695435645196773670965),(1418,3579082725450399875080),(1419,125906699329709),(1420,15385071001762416369684),(1421,14020088513049064480837),(1422,309514329408786528776199782420),(1423,77380587570814084632092834),(1424,2150190453584585897409895756611588),(1425,1261083214357930004),(1426,1531305793096949828),(1427,12617949348),(1429,8117414157133347430533),(1430,2941225),(1431,475423382946137693177195593753),(1432,15200680126069894455316),(1433,1265544484197007380),(1434,14610298737421724516418),(1435,12953493652),(1436,13134897013384394063940),(1437,3984951637364395507720),(1438,15384967400829044949012),(1439,2924841),(1440,103366241173637),(1441,756695457309204614),(1442,99517749108884),(1443,999917878961578119),(1444,11363577184513824161817),(1445,3481929),(1446,136904567349401),(1447,1481701871268823048),(1448,12986944723789992796192),(1449,1261043631469527057),(1450,1139534415213011077),(1451,19647332181198187853430801),(1452,92368640614409),(1453,127558852821167),(1454,7261357683376656222098046144528388),(1455,27808430103891370167140360),(1456,12544222866021097775172),(1457,9335174023513095176360),(1458,10330415389651463372805),(1459,1261061223655587848),(1460,2629913),(1461,1445673074249875476),(1462,139104865722574),(1463,3579082729299630407712),(1464,117661570228358),(1465,115456917238169915588354092),(1466,250079908047615781915729231880),(1467,1153060608667197628),(1468,972894631594008597),(1469,8560320698775009263749),(1470,1445673074249875464),(1471,1261030437799796758),(1472,75264118741675602070536359),(1473,9445602263832338890897),(1474,9335174028461703037104),(1475,999917878961815702),(1476,114859316620739711664037924),(1477,19647332235247982129479712),(1478,1328620168083259436),(1479,9334921801040624165026),(1480,135254292848792),(1481,188023401275417),(1482,77380587539267994372153506),(1483,3137893),(1484,3137895),(1485,1153058410315129045),(1486,16711999713),(1487,12886466733),(1488,1121523316177813639),(1489,117657945956485),(1490,959370086871089316),(1491,3394583760616229994504),(1492,70126220694607953212260484),(1493,12617949317),(1494,9076811514592278274246),(1495,118761685827731),(1496,12953493667),(1497,136353871487108),(1498,138001461330070),(1499,74357498236005666696560802),(1500,102767107247278954608328724),(1501,1603411766250586148),(1502,136905708339393),(1503,9445746394417134690464),(1504,135253286338695),(1505,103366240927781),(1506,15238141135395293478999),(1507,33551491928950896100589612),(1508,3468379737512246190088),(1509,4575283464424686755886),(1510,869299194305052817),(1511,7969808689242353901701),(1512,1153027619291414688),(1513,2924825),(1514,9445746396066469306528),(1515,7748727293939270622022410609287230),(1516,1819512527936544812),(1517,136904768757976),(1518,135251875913751),(1519,10957820895027448496164),(1520,136904701681880),(1521,139104932913368),(1522,136904701649112),(1523,106115691282594),(1524,841876607301413200737071677508),(1525,139101174251680),(1526,127006345150639),(1527,136904298922153),(1528,125906229543045),(1529,9076811516241478590614),(1530,1603389776018030628),(1531,7748727293939307538061541044273217),(1532,13208332681418425835527),(1533,1153060609606852796),(1534,1139548159779283125),(1535,9187514498681872752846),(1536,10330613552982870097937),(1537,123314344747336099095494722),(1538,1040457422433992870),(1539,1477234008655208465),(1540,1153027619626959008),(1541,127005539614855),(1542,1130533264211607716),(1544,563000536795193404),(1545,1031423832416747653),(1546,135255970693295),(1547,135252078354582),(1548,7969961801733610061959),(1549,1612349146651205670),(1550,127006345175190),(1551,9076816013242291151026),(1552,14130498728526183006240),(1553,8301827554674377588872),(1554,1612345298226176038),(1555,71335183686970743228629160),(1556,562997787680579606),(1557,680112269048823873),(1558,1107991073597341844),(1559,136904298922177),(1560,116010624778388),(1561,4058747620860099018790),(1562,1139516821281816738),(1563,74962477686172243348209766),(1564,9076870068535266418886),(1565,9445602263833278513314),(1566,562997787881906201),(1567,7969952822021810364549),(1568,210015110225985),(1569,77380587570812985120686244),(1570,1135032458745126981),(1571,210015110225982),(1572,125355601207437),(1573,136901949825174),(1574,17181909224),(1575,990909030103941189),(1576,4501428928088392564768),(1577,1603372183831986244),(1578,126037453485803870320500804),(1579,77380587534779238151790760),(1580,1026924081684324520),(1581,515041393876433066745964642444),(1582,1013426478418272388),(1583,9261373529272213880982),(1584,1585320401255964704),(1585,1950127362490720288),(1586,1116998822943662096),(1587,4612122919274463871008),(1588,436899197338763296),(1589,1261054627055607827),(1590,1531277205727518788),(1591,29319919527918514005606420),(1592,63472786966907651102848931733105393708),(1593,77380587498728999716487330),(1594,1531274456948449348),(1595,1026918033095172228),(1596,307041169708493863709275947074),(1597,15975263196342934249477),(1598,1333091880732491801),(1599,1333156202632519705),(1600,1139529467276443829),(1601,8117540287063797440645),(1602,981897982156210240),(1603,12101519022650443505689),(1604,6494033124651959435400),(1605,25636380731),(1606,119996218156275477900427289),(1607,136904701575337),(1608,3137817),(1609,14130629332913497522198),(1610,12987070831176964505632),(1611,564567156693371961605902041236),(1612,15385147574503235821645),(1613,1711436584052031547),(1614,14094753691269427855407),(1615,136905708331224),(1616,210013029539887),(1617,4462662491399139192998252698083336),(1618,58488547103227399366536449884420407328),(1619,193520556802073),(1620,37480722203628425615786028),(1621,9335115471767049961634),(1622,68916815471344631917691028),(1623,115465919339354277517312046),(1624,32038895664264827462058000),(1625,1783493629475127345),(1626,1441220604597854240),(1627,13134545706772720951337),(1628,26125523834746536901935366280785028205212256485380),(1629,15385134053259932745778),(1630,8264956578477043122272),(1631,114859759342597481028755488),(1632,139103590686901),(1633,1711436584052072507),(1634,2535563671855448907461402672087084),(1635,886461785994385625646570528800),(1636,10330559509787811454981),(1637,1603340847884836932),(1638,1603350193599430733),(1639,139101174407332),(1640,168797668150216573936684183442075429158916),(1641,1153060607593250995),(1642,15101075618),(1643,25636462686),(1644,2951785314162053398536),(1645,1139534412930908308),(1646,9187523500931043066009),(1647,1612345298225651719),(1648,990910129817288852),(1649,1477236207812411397),(1650,1441255788969967648),(1651,1153060609606778989),(1652,14094897806459651350560),(1653,58337533764408135539343493),(1654,9076798002144061571143),(1655,1477234009393643528),(1656,25389877416324768745963524),(1657,108312969494662),(1658,107599010086635118155767844),(1659,10920927381589449711621),(1660,9335174032859749687509),(1661,76170185763930494244798588),(1662,14508622630536774728974344),(1663,14094897793815267631136),(1664,990909030104334517),(1665,990910129817288885),(1667,1783486482179801134),(1668,195720251220036),(1669,9335119960524209856674),(1670,16510115990),(1671,262472608284849956897687650308),(1672,269902968788186869195566759980),(1673,1837529677708247086),(1674,76473634933670024986755156),(1675,1589788262325731336),(1676,29319919527889374464360456),(1677,14905446628855839596585),(1678,32039855025575894637199399),(1679,981902380337037398),(1680,14295769269),(1681,1153027620096835759),(1682,19647332181198188725927944),(1683,208919893876828),(1684,1153027619290603581),(1685,15034212557),(1686,7674638256168252850309),(1687,8412688192243149996164),(1688,209465354412097),(1689,633901773749048372430659616930),(1690,1607802660835196936),(1691,14094852772111974023247),(1692,1720443784515035223),(1693,9150557926050648735878),(1694,8153897773728505528328),(1695,1026924081281597608),(1696,9187518998430524686487),(1697,1445738495661514760),(1698,12544348973408069525524),(1699,1139510223473770644),(1700,4612122919274463854624),(1701,563003285909766176),(1702,1121517267924459668),(1703,106115355779234),(1704,125358352932996),(1705,12987070831177568526368),(1706,9297920205609078169724),(1707,10920936384940078211079),(1708,29319919527918515347783700),(1709,999917878962077831),(1710,4501501003276764282912),(1711,8117490733720645304465),(1712,959366238379032738),(1713,130307430326404),(1714,1612345298024800335),(1715,3579091727149680435208),(1716,12544240884268098854917),(1717,14020088513050138124341),(1718,138555311210687),(1719,140754200223897),(1720,136904768684225),(1721,1585320401456799761),(1722,12751003671),(1723,815247201072857241),(1724,1139510221728694296),(1725,1139548160517742812),(1726,139104932864216),(1727,139104932864153),(1728,9335065929974743072916),(1729,1153060609606852828),(1730,995364242964594748),(1731,972895727750684820),(1732,31133418946813199999303688),(1733,140754468692149),(1734,29319919527919614859411478),(1735,9076770959651415163015),(1736,1720563079982882838),(1737,7969808679346279424133),(1738,1139547611432943809),(1739,139104933036248),(1740,972895727280791687),(1741,563003285440004128),(1742,126458804101254),(1743,139104933036201),(1744,66796730625444760787353622),(1745,13135613059886018633764),(1746,972865490711117959),(1747,8412674663849263308932),(1748,8412530547011919970436),(1749,990912328840544404),(1750,16712007873),(1751,6493974569610265034833),(1752,17181909223),(1753,30528513261094473547677716),(1754,3800484194429753286741),(1755,16980582631),(1756,1153060609539711189),(1757,140754200477925),(1758,720660063086321797),(1759,1121526065091354820),(1760,139104932864213),(1761,815243901531111464),(1762,139104933036261),(1763,1153051258790994001),(1764,9187519004480455909527),(1765,1540287703718486038),(1767,9187523510829667180641),(1768,5192923327529483695823358783897632),(1769,1121527164602982497),(1770,140754200355045),(1771,37480722203628425615786021),(1772,56826646987983072070380302455355416580),(1773,1585388571379499040),(1774,990910679573217349),(1775,99441085454282028476964932),(1776,3800484189481279455252),(1777,74357498236005668575559814),(1778,9445872506202488479932),(1779,197370525368382),(1780,1531279404817883156),(1781,1603340847884836900),(1782,4612122917624860639254),(1783,11363649242107862130708),(1784,761196308224704647),(1785,233650919079944),(1786,990910679573217413),(1787,1121531562515169449),(1788,981901280825409620),(1789,16711876801),(1790,16711950552),(1791,9335065933273747423377),(1792,121510263562405),(1793,9335174033409303806120),(1794,76473634933637039369388072),(1795,30528513261094473681936404),(1796,1603336997177827369),(1797,70126147164355531113824388),(1798,1153060608667197633),(1799,9445872513899807908013),(1800,123160269398222),(1801,16711950489),(1802,119989023840511190087385094),(1803,77379554490087314904318097),(1804,2924853),(1805,9076770979996205965462),(1806,2150175607069896720337864199553028),(1807,9335174022963674914984),(1808,36875853429412795251048468),(1809,609134207402535274839065378966),(1810,9335174021313602404500),(1811,972894631594926228),(1812,1153060608063275196),(1813,11806208975237504303121),(1814,1724939137335443526),(1815,1616830753696718873),(1816,175926222913561),(1817,1026920230843105380),(1818,9076798002144061571207),(1819,1121518367436087431),(1820,136904768757975),(1821,1139538264443338916),(1822,70126147164364328817426564),(1823,8296352310013454361379438493581316),(1824,9187518997880366186646),(1825,1540278906014343187),(1826,42540427931310390674857142852433633428),(1827,139104127328388),(1828,1261025489527685137),(1829,188022998622275),(1830,1139529467276443801),(1831,139102651064473),(1832,1153060607593439420),(1833,141304224743488),(1834,1013428677710069908),(1835,175926223011865),(1836,1540284404713799705),(1837,990910679572709523),(1838,1540287703248216083),(1839,9445746397715736690893),(1840,136904701649049),(1841,1107989974488498326),(1842,4058720597062372016160),(1843,1121517267924459673),(1844,7674768869354546274440),(1845,923334691372802184),(1846,30528992813381748808515604),(1847,1139529467276443844),(1848,9445795942808591663279),(1849,3468280652822080651284),(1850,1107983376009314367),(1851,9076798003793396162710),(1852,307042075775556673538286297134),(1853,972894631594852505),(1854,135251071516819),(1855,70126147096801536703266948),(1856,8117540287062857785477),(1857,30527332525343723378384916),(1858,1044962118485704840),(1859,16712007896),(1860,1153058410315030681),(1861,16711950551),(1862,1139536614907412668),(1863,968378385436033174),(1864,17614096554156082120668583234478899241),(1865,126035018141776923609833493),(1866,127006345150630),(1867,75264709041990660988919958),(1868,9335065929974743187652),(1869,127005539770518),(1870,959366238378950809),(1871,14020088513049668362285),(1872,136904768659609),(1873,886464203846024866999950450725),(1874,9445854497302006997205),(1875,139104932790441),(1876,1585320401323090000),(1877,136904567333017),(1878,4612172460519766794272),(1879,887308094182588581),(1880,945892588104166464654378917920),(1881,1000352269719158941943463223328),(1882,28412966877236173258014740),(1883,1121495274604167220),(1884,117110136520868),(1885,14295670948),(1886,4612181467719021535264),(1887,139104060408001),(1888,1153049059767722065),(1889,15385147560759206117436),(1890,981897982155882520),(1891,89471357796387604540751878),(1892,14020088513049064284205),(1893,193520556818449),(1894,8117526762517664243845),(1895,1153060608667312321),(1896,136904701550745),(1897,1121501872479436823),(1898,169882935812161),(1899,3800484194429417340950),(1900,9187523506980572004504),(1901,1153058409375604949),(1902,1153060609606721724),(1903,1153060609606721597),(1904,67405252188283597323616392),(1905,1130524467044843668),(1906,139101107200064),(1907,16980582632),(1908,10330613566178083414036),(1909,9187509969790390550692),(1910,70427898945374174525563028),(1911,76473819464163364680597666),(1912,1612349146651205719),(1913,12617996332616565071891),(1914,1540287703248683030),(1915,15385147574503101579341),(1916,110025384225213620800815172),(1917,1121523315170943126),(1918,1139534415213011140),(1919,1387141674538803220),(1920,14020088513049064382509),(1921,210014103625815),(1923,1013429776952729733),(1924,1022438075987951764),(1925,1261055728781828104),(1926,1585320401457225760),(1927,1139547610493419735),(1928,2150175605558518084890695901233196),(1929,7859069662060277170216),(1930,136904567357609),(1931,139104932790487),(1932,119311306506264),(1933,8412580093755452072068),(1934,1121515609998917656),(1935,16980582569),(1936,136349710721158),(1937,1071984270166507670),(1938,2515281262251981731508037960171586),(1939,8412679160296561352741),(1940,262463237744553761983627837444),(1941,1121523860765638680),(1942,1134986279256858705),(1943,14130669886753909030948),(1944,901327947572958998693593579561),(1945,1139514621653680180),(1946,981897982156111924),(1947,66498963705999736433688716),(1948,8117549280517546090629),(1949,1071984268623061157),(1950,15238051027663786270742),(1951,77380587498735597725696160),(1952,28412671639275495575904288),(1953,1008926177124515936),(1954,262470492037476332790507159556),(1955,860289795288826018),(1956,9445602264933595480209),(1957,122060287959187),(1958,1044931881915957381),(1959,1067474069577007252),(1960,9187518997881708421284),(1961,3468379745756368805908),(1963,139104060399804),(1964,1648378493358686257),(1965,32039855016569794759639046),(1966,16980582616),(1967,8117526774614708363397),(1968,3800484193329906098217),(1970,76472970819353782246613160),(1971,13134536681430517702697),(1973,77380587615829188171645088),(1974,7748189990480797316851808493584428),(1976,10920927384338698674184),(1977,116561924366485),(1979,1153045212618367138),(1980,140754200305817),(1981,71335183677961894102401192),(1982,15385134050510213890067),(1983,1108003717779865753),(1984,16980025497),(1985,7748182557097831983063236356874284),(1986,869299194305052825),(1988,96716463884617087231197205),(1991,9076843046387410583687),(1992,135252682383526),(1993,16712007905),(1994,210023566458974),(1995,1107991623152009366),(1996,1860043277261791294),(1997,15089914069593136472110),(1998,2150190453584401461496005454520324),(1999,4612122914324849532953),(2000,29318849481633907656146969),(2001,118485651254114999571906566),(2002,11363487112520941248532),(2003,15053097165180512075842),(2004,10920963408737201324040),(2005,1918569482702643314692),(2006,391859900382519321),(2007,210013029638203),(2008,119688268305299409180672066),(2009,1139536064882180192),(2011,16510337187),(2012,1477228511097069575),(2013,9297848146915528573052),(2015,129757876101316),(2016,1035947774888738918),(2017,125909249401001),(2019,981897982156013608),(2020,1932099771653857362),(2021,14905446628856040955950),(2022,8264952076524132671509),(2023,1139538264443093156),(2025,1603338098971279396),(2026,8412399899736201928725),(2029,125906699329705),(2030,10552235719785313468438),(2032,815235105438089240),(2034,2150158273491163044391430960373764),(2035,8744211608381459824648),(2036,127005741097110),(2037,19647332235236435579535368),(2038,1062184593820167800035664404501),(2039,127006345150633),(2041,15089819494548301324294),(2044,8302030248547540205592),(2047,1134990677303287831),(2049,1153027618821652633),(2051,2150175606465360032561456377667590),(2052,135252078149780),(2053,1117012568047149199),(2054,228703116754952),(2055,626472924587480438008685535384),(2056,9187491942746289111164),(2058,9076694398458353827972),(2060,108202661326193491427246103),(2061,562997787881947201),(2062,563006584109310017),(2063,2251602508857063349096448023543861),(2064,188571613446212),(2065,9445746396616225038496),(2066,140754200338601),(2067,3579082729299831341076),(2068,9445602257236074447001),(2069,127555161366691),(2071,141304224743520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676430 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37fa454c1cb1151 0xa8c1104ab98346 0x5400c839c9653 0x303e1df83b9081e) (w 0x43c7858f3d0e11 0x373603c820b1a0b 0x34126ffc20b0f11 0x37343c44d0580f2)) (q (w 0x14b444288cf1142 0x24041a0891b0aba 0x1a345034341800e 0x81c19d4dcd88f6) (w 0x233c29d88cc9e0b 0xd042ef8f050eae 0x37fe0dd8dfe919b 0x233c450853b1a0a))) (q (q (w 0xd061a0854b119a 0x2402466c5df1e09 0x12b21a0c0070682 0x341a1ccc3970732) (w 0x12cc4e688e50872 0x341e02f83009a0b 0xf3e03483cf12b1 0xd027aac1cb1d8d)) (q (w 0x18b43574f63a05e 0x198c1da85cf155e 0x139450746638cbe 0x81c442853b0cc6) (w 0x177c2b484a90ce6 0x198e003890101a2 0x3c0c52083610fbd 0x1f7e22b8dd908f6)))) (q (q (q (w 0x11cc087897d1e15 0x12a427284a100f2 0x233c450853b0ad2 0x198e331854b01a2) (w 0x24023efc54b0fbd 0x1c1a08f630cc6 0x69479f434183e6 0x25f636c8fa28cc7)) (q (w 0x3d3c04e8be70719 0x139204ec34d02ee 0x1294507809d034a 0x14ec70686ad0cbe) (w 0x12a44428901069a 0xd040f980d1000e 0x18aa04ec3410d8e 0x4441e743418222))) (q (q (w 0x12bc1438952871b 0x198a315cd05139a 0x14da331c34d0d92 0x262c4b185e11b22) (w 0x14de08785e11e0a 0x17fc0e08f51127d 0x34541d285990b3a 0x19742c685911e12)) (q (w 0x17843358efb1b92 0x3a145d18f1a9a0b 0x19942c880651d2a 0x3bec0cb8dc90266) (w 0x17842548ee5040e 0x3bec083809d158e 0x14dc38487bb1a0a 0x7cc06880070952))))) (q (q (q (q (w 0x242e54537813a 0x2e1478484410786 0xaac1da86110c16 0x14de29d8536876b) (w 0x1a6429b87711899 0x14de04e85e1000e 0x1bb43af8f890441 0x172e099870f0e22)) (q (w 0x1aa41e383a51fcd 0x3bbc511858d1e12 0x37fc121862516b6 0x1e429d87891a2a) (w 0x135c70288710e36 0x12a45f186bf0bba 0x27433580d1000e 0x15d2563c53703e6))) (q (q (w 0x2b9c4de88b70fbe 0x2b0a5c2c54b19ae 0xcec21f81bb0416 0x32ba21fc54b1316) (w 0x1f743468277101e 0x1b6466887891556 0x223c44e88550966 0x1e41f483cf08ae)) (q (w 0x152c06980d90d32 0x15d478681330a0a 0x43c2a585b70ae6 0x10fc38487ad0316) (w 0x27456386bf0bba 0x198a1e7c53703e6 0x2304807843f8a6a 0xe02331c8690cd6)))) (q (q (q (w 0x43c2ae89590c4a 0x14d403c87891bfe 0x1c43488f70312 0x262c5418e588703) (w 0x2b8a541c54b12c6 0x1e2469986250646 0x15d42b984550a0a 0x65c54187570f5a)) (q (w 0x1afc2ee83810a96 0xf3c43488930cc6 0x27433580070952 0x262c31543818a6e) (w 0x80c1da43cf92c6 0x17743358b1f0362 0x1afc29d87890c4a 0xd345298e0c8363))) (q (q (w 0x2f8a101c6bf0a76 0xe9458543b589ae 0x1dac5118f09078e 0x2a0c105862516b6) (w 0x6c43c488a51116 0x22bc42c853b0406 0x177435f80d1076a 0xe04455809d03e6)) (q (w 0x1c24099409d800e 0xd7468d41b1879e 0x2ba1c0c37f06f2 0x14de1e18039006a) (w 0x1554315c47b095d 0x1b5438180e28cc7 0x45447240e38352 0x27442746d58dbe)))))) (q (q (q (q (q (w 0x294e32882e48e07 0x2fd2541c7ad1415 0xcec2c68f090f76 0x14ec3c48dff16b6) (w 0x20dc38d88470396 0x20d441c84a91e3e 0x7cc06883b5108a 0x27442085dd0d7e)) (q (w 0x18a04ec703000e 0x18e1ee85d508a6 0x3a620f9c0831291 0x6420783a1073a) (w 0x1fcc2348015001e 0x1364296858b035e 0xf760cf83b58d8a 0x34462745d5813a))) (q (q (w 0xbb2381ca99102e 0x344a38dc8170f2e 0x2f9c3f747978e7a 0x17562ea891a9293) (w 0xbb2561c3c31d31 0x136c5f14a6594ca 0x94a2eac09d0baa 0xb041c449c39386)) (q (w 0x258c4bf82e6958f 0x2b8e3858709142e 0x2c7e4ed8d750965 0x197c24f8df51ac5) (w 0x14ec75f86ad13da 0x2b8c0974bf5869a 0x2a6424c882e95c7 0x309e2eb8c268933)))) (q (q (q (w 0x1392627c64d0959 0x2a4e2b484a91526 0x23a6239864d11d1 0x358a657c4db1b29) (w 0x2c643854cd18016 0x136c1148cae9633 0x32be1a68edc8453 0x19445374d058caa)) (q (w 0x1bcc4b182531a27 0x3b5a68ac7c50f76 0xc0c18281f5020e 0x2e445f389e49a67) (w 0x3afc35686130cc2 0x341429d8203069a 0x32c2114c2290952 0x380c33d4b9184f2))) (q (q (w 0x30945968b069963 0x2cce5998134965b 0x3a9a682c49b0b59 0x29541f84d7589b6) (w 0x303c3488d8294ab 0x374c6df86230936 0x2b2224dcbe30c16 0x197c2ff84a5074a)) (q (w 0x193c5dd8d7a9b23 0x14b438182530cbe 0x1ab25ddc1cb12aa 0x2eec1918de51b22) (w 0x25542968a9901a2 0x3bc45818aec9777 0x35ee32f849e9607 0x2eea6c8ce1905d9))))) (q (q (q (q (w 0x58c4c24bbb942e 0x380e2338826930b 0x369c6c0803f1d39 0x360607e84d905a2) (w 0x369e0e683b10b39 0x30922d3cc350b4d 0x258c51e84b317ba 0x11ec49d4e05879a)) (q (w 0x6f41a382f09c33 0x43c5714e598372 0x14b46fa8ac29d0b 0x3a9e3488cae9587) (w 0x3b7626c81ab035d 0x162c4338ea710c9 0x14b426c81ab1dba 0x90c5f38aa09d4f))) (q (q (w 0x3b7643885a7055e 0x1a0a772c4db13ed 0x197c5614eef89b6 0x3a6632f8e989587) (w 0x1e45dd870b1e15 0x33e632a8cf89e07 0x3d3e29685e31b06 0x135c2968e451c49)) (q (w 0x1ab42d28e989c8b 0xe8274cc52d1bca 0x3a6467c4f51881e 0x33e626b852d0d5a) (w 0x2f22639c35118e5 0xb0c11a4bc98aba 0x116c22b83fa9d33 0x3da60d38bea9ec7)))) (q (q (q (w 0xdf27b7c7351a35 0x1dc5944f75853a 0x3e1e2ff8dea9653 0x2a6435480d11dc5) (w 0x3e2e1a38c569f13 0x9527bac3611ee9 0x16ac04e4f8d8562 0x3cce1a98f329f47)) (q (w 0x339a6bdcd7b0d59 0x255438188a90cbe 0x22a6516809c8e07 0x1b5647281130da9) (w 0x2d92673c06d1465 0x258c7584fb580da 0x29e45374eb19316 0x15d4674842f1016))) (q (q (w 0xa1c3104ce98a96 0x37741f74fbd8d6a 0x377649d83cd08e6 0xf3432681fd0965) (w 0x8345114fc59276 0x3f5e0c2838e9fa3 0x2cd27ecc3670d75 0x192423d87230afe)) (q (w 0x28f44b1893b1f8a 0x24a2391c98b19ae 0x1b927e2c5f11de2 0x2b1a7efc0d901a6) (w 0x2b1e1a38b8f0d8e 0x108e211841f0b59 0x24ea5c7c3cd1615 0x258c566855d0c92))))))) (q (q (q (q (q (q (w 0xe946214fe39316 0x338e0378ce29887 0x12ca7f3c0d90dc5 0x3bca1eac11107aa) (w 0x39745ae4ef388fa 0x9346394b5d879a 0x19cc7c84c7384a2 0x1afc7294e5d840e)) (q (w 0x2a4e5498bf49ca7 0x394c772891b119e 0x1a144048acc97eb 0x1eea7c4c6a91f12) (w 0x7e40714f919fc6 0x94c1768c25059a 0x1e644a086f30f9a 0x1294537865f0f3a))) (q (q (w 0x17fc29d80f711d2 0x16746d38deb074a 0x163c0e583cd1f22 0x2494450892d1172) (w 0x23a609380071236 0xe942ff853b1f11 0x2fd475088e89f13 0x2fd635f8ee491d3)) (q (w 0x37aa474c8e90bd6 0x72c7c88cb71f12 0x2284114888c9f13 0x213a7f8ce53112e) (w 0x10ec41d4ff58876 0x394c4748ff50452 0x14ec76e4ff19fe2 0x3b767298ff1118a)))) (q (q (q (w 0x24b448a82291191 0x222a114ce531dba 0x22cc41c88af0876 0x258c51e8b5c9dbb) (w 0x1a403787ad16bb 0x3fc61e68a8b0aea 0x1b8615286e10e7d 0xdfc0e7835d06c2)) (q (w 0x17fc191859b06f2 0x38627fac6a90d5a 0x1ae44058c7914f2 0x19843428d3306b2) (w 0x1eec2b985051fea 0x117c39187570f5a 0x19bc7f8845708b6 0x20dc52c858f032e))) (q (q (w 0x226c44e8899111e 0x1c25486991142 0x29667c488468e47 0xde457e8e791bd5) (w 0x72c7cc87570f76 0x2a2c22d8b2d03ee 0x386603c8197079a 0x1c0a52cc43b14b1)) (q (w 0x3f2c7aa872b142e 0x44413b86e30e4a 0x3640d8853b0f12 0x152c0cb807901a6) (w 0x21e448f88490ff6 0x1c8c52c88e31252 0x1e45e441b18d32 0x2114392c3cd0e47))))) (q (q (q (q (w 0x8a40d88915112e 0x1afc42741b191d2 0x41c5218a0e8ff7 0x2cb4068895903ea) (w 0x139403c82e90a96 0x1a6435f89251142 0x1fec0cb83cd0952 0x8a60d888e90452)) (q (w 0x6c411486bf1259 0x8a435f891a8453 0x255479841b18362 0x172c09982a10e16) (w 0x23a40d88edc8453 0xf746dc884e8363 0x22821eec1b10d8a 0xabc58145cb9b82))) (q (q (w 0x2eec2d3876d0f92 0x221449285eb119e 0x3c0c36283cd0a5a 0x1b142e58dc1124a) (w 0x24b21eec3dd0362 0xf760d883dd1b82 0x6c41ee8dc11171 0x262c6d387de87bb)) (q (w 0x28b41ee45cb92c6 0x1dc184857487bb 0x1ebc37987028613 0x2f1476f45eb8f72) (w 0x12922f5c7ad0bd6 0x3b7c051865f0a6e 0x1904308885310ca 0x20bc27382b10336)))) (q (q (q (w 0x115422b845f1e4a 0x17ac2ba8f0d0ae6 0x3dc6ff87890c4a 0x23b400386990a76) (w 0x22e42a588851262 0x233c0c88925013a 0x28e45083dd1526 0x28a29bca770265)) (q (w 0x38a051c91b0b56 0x1bcc4aa8def1b4e 0x454089864b0c8e 0x2b4c4e887b90f5e) (w 0x1ec03145eb9416 0x12041d08865041a 0xf0c2528f090906 0x3b340bb8891012e))) (q (q (w 0x17ac22f882f0336 0x249444288530646 0x25e07b8673024e 0x664151845f0611) (w 0x10c1958b8c8613 0x884560837f06ba 0x3dd439981cb06fa 0x1a3463840438ec2)) (q (w 0x262c7ba82a116e6 0x1ee43d687610086 0x15cc28280968087 0x17ac22b845b0086) (w 0x23b44988007024e 0x24942a581910b6e 0x2e2a021c2dd013a 0xa8468d8bd90596)))))) (q (q (q (q (q (w 0x228402183dc812f 0x1e408785368087 0x14de0c2819b109e 0x14dc4178bc30611) (w 0x14ec0818353192e 0x152c45083dd0b6e 0x28c72980431172 0x14fc7d140439236)) (q (w 0x1afc1ee85dd0cd6 0xf72021c0430147 0x205c4eb45379152 0x10c6c085368a7f) (w 0xf7402185690baa 0x14de0d1858687bb 0xeb473686511441 0x12dc52145878396))) (q (q (w 0x17560828c12896f 0x14142878e6711f9 0x39c6cc877c8e07 0x67c0a487e7029a) (w 0x1aea3efc4d3023e 0xc045c383590a82 0x22a626a8f168ff7 0x135408f86751d2d)) (q (w 0x34241d688fc91d3 0x2f844c9892108fe 0x25542f98c331252 0x1a042f886bb1012) (w 0x7d426a811f0cea 0xbee47482fb06b2 0x171c4948de70b7d 0x150426083c71d0e)))) (q (q (q (w 0x17cc2f885f505f6 0xd640fa84d5023e 0x1c0c48b42fb91d2 0x20244b4869f0fbe) (w 0x22a449a82fb0ff6 0x17c42fa85ef09aa 0x190217dc931023e 0xeb468444c1982a)) (q (w 0x171e3118c388b7f 0x190640187611cad 0x1df2381cd6b065a 0xd4c16881211682) (w 0x37f449847df8246 0x1fec26889308ff7 0x48c3be47fb9216 0x154c66b48e98242))) (q (q (w 0x275e08390089327 0xc1c5f085e71701 0x19d4266895b182e 0x290e4988a2185a2) (w 0x290e52186571261 0x1d843898a291cad 0x232c1b186bb1022 0x7a40c58553199e)) (q (w 0x17c4521810711d2 0x28a648b884b05a2 0x7d460d8b991325 0x290e74d83071252) (w 0x24841b8889d0fbe 0xb4433a85f11452 0x1f7e425890b122e 0x28a633a85f11485))))) (q (q (q (q (w 0x62c2a98ead11f9 0x227451488e905fe 0x242c2f7892106e2 0xefc7af42ff85a2) (w 0x25bc47e850508fe 0x23a40c585531d5a 0x2cc2474c5f50bde 0x23f4068898b0a1e)) (q (w 0x17bc51090091326 0xbfc47489310cea 0x242c48b87df126a 0x62c68c42ff9096) (w 0x41c2a08df50a0a 0x21bc26284bf0efa 0x19d423f84cd175e 0x3ab478f89348fbf))) (q (q (w 0x17bc2f4895b11fa 0x2d8a474c5530316 0x3ab42b989350a0a 0x1c4c3dc85530bde) (w 0x161c490818b026a 0x1e43ef88fd01ba 0x22d42f988e9113a 0x29cc24947df9262)) (q (w 0x26c4282832311d3 0x1c2c5b181b5142e 0x1e42c381351242 0x3742f98f1f113a) (w 0x367a4c9c8b511fa 0x1afc24d4a218cea 0x2d8c2828d5c8937 0x28862f885f51442)))) (q (q (q (w 0x24a4514ce2d19ad 0x127c077839d07be 0x11fc2668d4d1bea 0x25bc756850511fa) (w 0x21fc2f78a21126a 0xf1c2f985f10bea 0x335c5cb8cca9443 0xe941ce83df1252)) (q (w 0x35346fa849f01de 0x141447e847f099a 0x21fc2f7896f1d5a 0x17c451445f58bea) (w 0x13345f1487f8be6 0x24d443f89291326 0x154c51089210bea 0x24c43ef818b078e))) (q (q (w 0x1f7e06e812e8beb 0x1fec48b82ff0be9 0xbee48582fb1096 0x38a17fc5ff1ad5) (w 0x38e0d486df1f62 0x181a3fdc6cb1239 0x10c462744198832 0x6642ba44319aca)) (q (w 0x12f45e08b7090ff 0x173c2e883070c46 0x291c0ae86ac9327 0x288629086910b0a) (w 0x140c31986590cf5 0x1aa42c0858502ba 0x1a44510890f0d5a 0x140a0aec0070a42)))))))) (q (q (q (q (q (q (q (w 0x1a4424087f102b6 0x35f4480415b8a42 0x574290858502b6 0x42408686e482b7) (w 0x6fc334415d87f6 0x61c40e4503837a 0xd2c35845218312 0x1c456434b8c26)) (q (w 0x3a9c48046339156 0x21a23f8c6c9109e 0x2212510c86d000e 0x28a621f88691b82) (w 0x1e458382790441 0xeb46654a438396 0x1c5627f8714948f 0x1b2438a886d1eed))) (q (q (w 0x334a38aca29000e 0x2bec1c583030af6 0x9a252cc6c906d6 0x1b241c48f6b0af6) (w 0x1854483426994b2 0x2faa52cc6b11532 0x29ce003886d0af6 0x296430a8f651159)) (q (w 0x29cc44a86c90d62 0x9a45f381350e16 0x210c44a8079069a 0x19bc36489f70e2a) (w 0x9a6514800710da 0x34406e8a271159 0x9a44874715800e 0x28a400388430e2a)))) (q (q (q (w 0x6b40c3882484d3 0x1c436884304d2 0x1b244f941879452 0x6b4442843e835b) (w 0x17fc3734187830e 0x26c44aa86b1092a 0x17633a805c835b 0x9a668f80071bf1)) (q (w 0x2882373c007121d 0x10fe0c3843f14a2 0x49c21f848d0fe1 0xf8a0c3c1871afe) (w 0x3bf221fc441002a 0x5400c840f073a 0x103e2358f071bf2 0x56a38ac5631c2d))) (q (q (w 0x195462f47f18ac2 0x48c090839c8cab 0x4cc00f812e93e7 0xa841978356803f) (w 0x27a41b64357832e 0xc04183828d05ae 0x2626198898893d3 0x2802514c50907f5)) (q (w 0x4840674a018206 0x395a52cc48705b2 0x29de2fb8a738eb2 0x14142878d030f3d) (w 0x258c4c58b849527 0xb2412987470e9e 0x3f2c11481070616 0x36437286e30fb6))))) (q (q (q (q (w 0x7d40fc81f701a6 0x234c03c8b2d05d2 0x65c337869911fa 0xcf20fbc8fb11f2) (w 0xbcc4308c49052e 0x208c506819b05ea 0x34cc70287ad1d96 0xb7433788690a9a)) (q (w 0x23da114c8f905a2 0x8a647d82291c26 0xb741918a0d05e5 0x47c07a9008852f) (w 0x8a2174c66f11ea 0x8fc0ef82e90bba 0x363c80481170f3e 0x19bc34082d105ea))) (q (q (w 0x402257dc2dd141a 0x30220a0c13b0282 0x275c2594b038d9a 0x31044058a79141a) (w 0x275e1e6854b05ba 0x240c32b8f1f0451 0x23dc58188c113ae 0x2bec0a082e91c26)) (q (w 0x8a647d88690cde 0x46c08b801d0f3d 0x283459a90090daa 0x29e44de85730a12) (w 0x202c407845708b6 0x1a1c0c88c4113a2 0x2c0c6db88c11206 0x152c16e88fd11a6)))) (q (q (q (w 0x5041748e1311ee 0x19bc114886915f6 0x8a62ec85b08283 0x82c3f782991e45) (w 0x373c4e342e98486 0x1fbe16388c08dab 0x50445585dd1ae2 0x398447b8db71206)) (q (w 0x36dc163890293af 0x5044558e6111ee 0x252415d902895f7 0xba457d88c10d9a) (w 0x2b3a174c5dd10d2 0x4ec3f78afb8d9a 0x398447b89d705d2 0x22ac4348db71206))) (q (q (w 0x3c944db42e98282 0x29044a9845708b6 0x6441b18c4115a6 0x15342598aab101e) (w 0x1dc1ba822093af 0x67457d43758546 0x2cc616b8d4e9607 0x154c41180771acd)) (q (w 0x21a45f58f69030a 0xfac590821c96e7 0x32dc6d387290226 0x275c2f5832b064a) (w 0x234c4298f911fc6 0x23e42c781cb11fa 0xf345b988c11b8a 0x19bc78e82e911f6)))))) (q (q (q (q (q (w 0x23dc7ae81271126 0x3c7c0a088ab1afe 0x21a458142e99206 0x50445582e90fde) (w 0x3e720a0ce1311ee 0x1eec0e382531b4e 0xba62c787290e8e 0xfae0d283e10715)) (q (w 0x163c1748d150b95 0x25640858a8b08b6 0x65c2a583cd00f2 0xcb40fb890285d3) (w 0x41c62588ab05d2 0x23f4469807912b2 0xf342db854b11f2 0x2cb40a08841032e))) (q (q (w 0x41c47c8c4b1156 0x1e42a5819712b2 0x23040f28893079a 0x15a427088411bf6) (w 0x38620fbc1410952 0x2e3c014870515ea 0x1d5c384876b026a 0x4440fb83591f32)) (q (w 0x23040cb89590216 0x79444980791bf6 0x15a4270854b11a6 0x21041e688f90952) (w 0x19bc64f41f78282 0x12a42b484e111f6 0x37ec46042e98282 0x7de0fb82e88b97)))) (q (q (q (w 0x271a174c1930db9 0x23da2f5c6190a82 0x3352382c1f7173a 0x1fbe0fb88f710d2) (w 0xf343f78bc91181 0x210403c870511f6 0xdec47b47058282 0x7de382889303ee)) (q (w 0x7f43e78ae719c5 0x1f3e2688bee8e0b 0x18a61fe841f0c51 0x285430bc6170c7d) (w 0xbcc17a86a7062a 0x1eb44b184b3115a 0x14145cf85530ae6 0x19e66e986791d2a))) (q (q (w 0x19f42e28d6d15d5 0x19ac02183030cd6 0x374c01180c9080e 0x38402f8b710896) (w 0x22b41b888948087 0x19e407080431086 0x110426b8107078e 0xf0c25280230192)) (q (w 0xff4005844b1ba6 0x32c061805f16e2 0x10e26d819106de 0x22ac587892b1115) (w 0x161c326840880bf 0x6ec0df85d08193 0x17162f18e0a81c3 0x19e66e084ff1441))))) (q (q (q (q (w 0x3eda3f7c2c12055 0x944125866f06da 0x1e7c6ba81b084a3 0x3400b80070cf2) (w 0x94444241b18026 0xb8630582e084a3 0x6fc0dd80131bc5 0x2886297849e8cf3)) (q (w 0x16ba575c41b0f45 0x13125b9c1bf0372 0x19d408f879b1b3a 0xfb25c0c4cf08fe) (w 0xf0a5c2cd650796 0x182c2d94b879c4e 0x27c25c6c1bf0372 0x35c70a4437886e))) (q (q (w 0x2e662a08cec972f 0x40425cfc44107c5 0x3edc1ac800d1296 0x41c2598aab101e) (w 0x6f4122866f1f2e 0x944528886d079a 0x143c4444bbb906a 0x1e040d888691332)) (q (w 0x21c43668dbb1d12 0x4c00680171776 0x294443682dd0b6e 0x9143378f97020e) (w 0x157441a8251037a 0x23bc41a8a5110da 0x6c6009800d002e 0x9440d88bb110b1)))) (q (q (q (w 0x6fc0dc877a8363 0x6e40de8eb8837f 0x1dee5d28858848b 0x2162064c0dd0191) (w 0x6f406880dd1a8e 0x19bc5cd4ba58372 0x2eee29784a69763 0x2da122c24510b1)) (q (w 0x107e1e08429083e 0x6f4191832d0ef5 0x147c2c2477b8372 0x14bc5004bc38ac2) (w 0x28ee51d85989403 0x1b8a5e2c64d0a0a 0x128a5f7c0d501b6 0x1e42384c09899a))) (q (q (w 0x306e2828d0088e3 0x39ea510c4d71441 0x13645dd4c3389b6 0x30e62b08e349777) (w 0x4d2627c18d13b9 0x1eaa2f6c1330bda 0x1eaa62fc0e901f2 0x1b6264bc1170236)) (q (w 0x16f46634ccf81a6 0x3747424cc78b1e 0x33b6225863e99a7 0x285c4b48a5d04a5) (w 0x1b760cc86dc94bb 0x2e2650b89691711 0x3406151818d06fd 0x1242684c58f0879))))))) (q (q (q (q (q (q (w 0x26be4d88955135e 0x2e1e26d8b870449 0x2d7268ac5e91d31 0x8825aec06f00d2) (w 0x14442bb4d198dde 0xf642e34d4788b6 0x35c677684a29acb 0x3a02441c5d91105)) (q (w 0xcb45994d75807e 0x111c0564d7d832e 0x36ea6bfc1a1016e 0x36663378d818d9a) (w 0x2e2a156c2ad07c1 0x26fc36e4b8b865a 0x115c3fc46dd88be 0x11fc60449bf8a92))) (q (q (w 0xfc01d8c089b3b 0xb5c12a403b88fe 0x1240994c099f2e 0x1bbc5834db980d2) (w 0x35fc00746ef80f2 0x3a6e7c5390a4e 0x39b26f1c5390a4e 0x14ac8114de78b1e)) (q (w 0x37e62c888be9bdf 0x5da0acc4f702b1 0xeda18bc16f062e 0x72c6f344f78822) (w 0xc8c3268a3a9bcf 0x26c44aa89d3092a 0x37f62b08e769477 0x381623186cb0b01)))) (q (q (q (w 0x1282114c5910451 0x1afc6584e0b8a4e 0x3dc5dd4cb18bc6 0x120c07884a09777) (w 0x253e4a781ea9c2b 0x53c25080351409 0x67c2978bbb1b4a 0x258c4c58bf6806b)) (q (w 0x2fde0c68e2a940b 0x115c39a88e713e1 0x32fc2bb8c6108b6 0x25a43af87b91986) (w 0x143c38587110e26 0x1a7c780860691cf 0x115c59a87930d12 0x26c43eb850f08b6))) (q (q (w 0xd6c1be4da592d2 0x15dc3dc8761197e 0x25a46618d1b1b4a 0x31847b1435b8a1e) (w 0x1b941ad87af0aee 0x33245bf810d0dc6 0x65c4738c8d18d6 0x2b7439d435b8a1e)) (q (w 0x152c6a4473b9eea 0x15d44a18b7e91cf 0x11ac2328f349287 0x35261b18a629993) (w 0x313a6d2c5331e69 0x1dc58a4c4f8546 0x385e3288af2962b 0x206a70cc5291e69))))) (q (q (q (q (w 0x371445d4e2b8342 0x28e78f80a29c5b 0x12a4319866f1c5a 0x13546474e2d9176) (w 0x166459f821e991f 0x17fc2c6829b03ea 0x18ec42d86431446 0x14f470c421f8bba)) (q (w 0x216431186250f12 0x115469e8dfe967f 0x177435f821f1446 0x1d8467286aa9a7b) (w 0x3a3c3ba85ff06b2 0x12f40118b0b1676 0x22c45878d3d078e 0x222c03c84cd1156))) (q (q (w 0x135441c81971d6e 0x1634332865d17c6 0x177435f8b3f10b6 0x374c45d8e2d115a) (w 0x8e45d86bf167e 0x1db410f845500bd 0x141459d8ab5078e 0x16347678e290bfe)) (q (w 0x22ac4588b0f10b6 0x80c2ee81b5167e 0x35bc41c80791e66 0x22ec01188a50d86) (w 0x3adc4458e2d115a 0x37d46b18e0c8047 0x133423f853b093e 0xd340da42038d86)))) (q (q (q (w 0x1694706421f9176 0x11fc29d849f15b6 0x22ec361821f099a 0x22ea10fce2d115a) (w 0x39c479a45a58c16 0x14f440d85290562 0xc8c55785050dba 0x65c0da8b630bc6)) (q (w 0x216426684d51072 0x38b44568eb71116 0x169410f88a51176 0x1afc45d8eb71962) (w 0x68457f421f9176 0x17fc6ed86b08563 0x2d2c4aa87b3148e 0x65422f8c070eda))) (q (q (w 0x229479982b11036 0x3adc44580231166 0x135441c88bb0d7e 0x22b426688ab161e) (w 0x169610f88b11c5a 0x291c68488ff1951 0x28f43d981c718da 0x2d2c39989b112aa)) (q (w 0x163c3ba876d0ed6 0x255477c8408838f 0x3fcc09a870b1362 0x1b7639a83fb0fb2) (w 0x1b7463089b318d9 0x2c2c22b845b07a2 0x16940cb81c700be 0x22ac41c8b0f00f2)))))) (q (q (q (q (q (w 0x22d445384cd09aa 0x8c4598e2d115a 0x87c4588eb71116 0x163c71785c08047) (w 0x19b40118d9680bf 0x8e45d8e2d115a 0x71e23184691e69 0x8c45784ff1175)) (q (w 0x87c6e08632843f 0x8e01188af1176 0x16142c585611991 0x148c38a8da4843f) (w 0x206c10fc1a3043e 0x1b7642c8cd48b4b 0xfca4d9c3d107dd 0x6145674ab580de))) (q (q (w 0x25ae4b5856e95ff 0xe2259dc0cd063d 0x178c33d4b319662 0x1b346d84b3f8d9a) (w 0x32c66fd88b896c7 0x22e4664c5e91b59 0x36c421d88b299cb 0x20e4672888b0d9a)) (q (w 0x32c426688ad09b6 0x38ac57d4d099172 0x216403c875308be 0x3394011850f1116) (w 0x22e43378d81161e 0x1d4e2a98d091156 0x22b47b08b631165 0x22c43a9883909aa)))) (q (q (q (w 0x22ac287866f1b02 0x32c445c80231a12 0x292a3a9cce51116 0xab45c14a4b88ea) (w 0x1b7445742ad97a2 0x140434b46dd8ea6 0x398a3a9c31f0cd2 0x2e52587c67506d2)) (q (w 0x252a5cac2af186a 0xb6c0674c219842 0xb6e3388d64819f 0x19c6607860d1f7d) (w 0x30161ef820d1809 0x1b7a658ca0d0295 0x71a034c06f00d2 0x27420e3c8af0a46))) (q (q (w 0x1b7445281c708aa 0x71e45c80230d0e 0x19b4266847f097d 0xd042f6892a897f) (w 0x1a1c64c45ed80f2 0x24f649e89f09933 0x2e524ecc55313b1 0x41c5b34b958d8e)) (q (w 0xb147a44b6780ca 0x291c1d98dd699cb 0x2d821d9c955045a 0x175c16d4b61874e) (w 0x34267de86b885b7 0xfb41f9804507ad 0x153c22b856e808b 0x16240e385849a7b))))) (q (q (q (q (w 0x36c5488490838f 0xb6409083069acb 0x143c5254da58cea 0x24ec49b8b349497) (w 0x395249bc54b0c36 0x30fa6ebc7ed01d6 0x11fc6eb80fb81f6 0x1544374c3f899e)) (q (w 0x30fe2678c3f1baf 0x1e6c5d783d91c21 0x12842b484cf1702 0x133c23f87ed01d6) (w 0x375e2678dd6975f 0x130c1e385411515 0x3ec5d74ddb898a 0x2ebe267847f1bae))) (q (q (w 0x2ebe5d78c3f115d 0x2da2a3c54713e1 0x32c261fc1a7058a 0x47c2678baf091a) (w 0x32c638e8fdc975f 0x127c6ebcd2b0785 0x11fc2b985051bea 0x150436e88a5032e)) (q (w 0x37fe5d78839115e 0x1eb455bc98b156d 0x8c3438dff1c33 0x1b744528af90d96) (w 0x40414a4dff8a82 0x167458581d2852b 0x1ce44aa8a850e3e 0x18743d787b1064e)))) (q (q (q (w 0x35742b98ad704c6 0x163c0cb868712de 0x22d4697801d0aa6 0x2be436588af0046) (w 0x1b744528baf1072 0x128c1d283c71162 0x22cc23f84a10a0a 0x38dc14a8dff097e)) (q (w 0x30c1cf41d39bfe 0x12fe25f8e37107a 0x1e46ffc1e51115 0x15cc3dc8713026a) (w 0x38a636e88a5032e 0x38a42a08e370529 0x22bc5d7883901a2 0x38ae2828af90d96))) (q (q (w 0x20f642c89f31079 0x20f42a08e190ae5 0x141471584a3077e 0x65c011868708fe) (w 0x22bc0e986dd114a 0x2ebc41c8af90d96 0x4240378cb883a7 0x395c097813504b6)) (q (w 0x1c4c38e8cb51c62 0xa5440880410ec2 0x38a428483630d72 0x353425f80d10a82) (w 0x22d445381d31bea 0x8c343847f10b2 0x2be436588af032e 0x1b744528baf1072))))))))) (q (q (q (q (q (q (q (q (w 0xa562938f3483a7 0x22e43368c9f03a5 0x20f63688dee83a7 0x2ebe2b085631e69) (w 0x22e264fc1951c91 0x33820e9c1d3099a 0x12fc6a64cb9877e 0x12fe23f84cd1bea)) (q (w 0x12822a8c4570aa1 0x10a41e04e199e32 0x36466744298072 0x10c62178430999f) (w 0x1e7a714c54b1d61 0x3d1a715c11b022e 0x2a6a133c31504ce 0x77c10385e10062))) (q (q (w 0x7de0fb88f48063 0x21dc1fe84410c2d 0x19946b082ab0ba6 0x19ac2f4895b10b6) (w 0x11ec66f89368883 0x167449d84b30762 0x255453c87cb199a 0x163c2a588091016)) (q (w 0x8230bc5fd079a 0x12423d89370762 0x24ec77884b3199a 0x152c1e68617184a) (w 0x2a1453c880912aa 0x862c7880b0f96 0x1f2c0d485b71f8a 0x19340fe46179016)))) (q (q (q (w 0x28f44b184b3095a 0x42408686de83fb 0x19443268e6c90ef 0xfdc28b4cdf892a) (w 0xa6418543f78a3a 0xa66339820b15e2 0xc2e168831505e5 0x31418580cb1839)) (q (w 0x32e0908b70818b 0xc7450980c31839 0x19cc06286690632 0xbda062c2d10b22) (w 0x79c2d7827101da 0xb442c8820b04aa 0xc1a185c0c5002e 0x19cc18582d10186))) (q (q (w 0x16bc13882f6862b 0x3104482427183ce 0x9540658298863b 0x173c225831504e2) (w 0x5c062830b117e 0xb442c886730022 0x7a401e8c12818b 0x9542458c1e8197)) (q (w 0xf4307840705ee 0x240f485af16e2 0xc2e0dc82e08533 0x222218ac35b1209) (w 0xa641cf430b8616 0x173457881bb041a 0xb442c886730b9e 0xf41384299818a))))) (q (q (q (q (w 0x9c6168859103ce 0x19cc1068bc1117d 0x23ba225c2d10b22 0x16b428bc62d189a) (w 0x3142c8844b073a 0xb442c880cb0532 0x18b462688848197 0x32c0dc85af0897)) (q (w 0xe72065c5910532 0x358214cc5b116f6 0x19e42c88b5b05a2 0x1732065c6730196) (w 0x33cc1cf85ad0a2e 0x1644062829903d2 0x112c2e742998ce6 0x164414c81bb16e6))) (q (q (w 0xf7c7c742998ce6 0x188c00743df8ce6 0x145a225c39d077a 0x112c2d885ad03d2) (w 0x82c138825514da 0x19cc2e885cd01c2 0xf7c14c80c505a2 0x2eda070c5910196)) (q (w 0x16c41de800f14da 0x19cc138839f03d2 0xf7c14c80c505a2 0x32c07083d90b22) (w 0x6e40df8e3c818b 0xf7c14c80c5001a 0x31f2062c5910196 0x175c06240cb94d6)))) (q (q (q (w 0x2f9c19b8b16818b 0x7a608d8c0a81c3 0x302a138c1890269 0x6245be42998246) (w 0x210a19bc1071c62 0x2252225c841000e 0x209a28bc893000e 0x25a452d451d831a)) (q (w 0x174660785ac8b9f 0x1a5a373c6e71201 0x14ac7e348bf849a 0xb5c50a451f8a3e) (w 0xcce18683328a57 0x182c7df8e0105c1 0x14de237853694b7 0x15cc2ba85091e21))) (q (q (w 0xf8c2624a6b9e1a 0x131636b86751d36 0x271a536cd65092d 0x1252578c94b050e) (w 0x19bc6ca4a1d943a 0x2dc608f8c96962f 0x33aa515c36b1455 0x66c5954b73848e)) (q (w 0x2ae629a8ab89657 0x33e25bdc6c11c89 0x39645634b7d8d82 0x171e2eb85c6958f) (w 0x382242c4851871 0x1b1c2d340e186d6 0x103e232840e8b4f 0xcca5dbc11b1831)))))) (q (q (q (q (q (w 0x17c43cb43338bde 0x109e21386288f2f 0x26fa314c0fd170d 0xeb44d749bf8792) (w 0xe661cc88e4935f 0x2d5a224c2a30891 0x34c43a48e58546 0x2d5e2098f2490eb)) (q (w 0x264a4f4cd0d13d1 0x1e45ae49938ce6 0x28ee06e8a3a96bb 0x2dc057828f0149) (w 0x214406e88ba815f 0xc5c1358176851f 0xb64244426b90c6 0x19cc2e982d28913))) (q (q (w 0xfec2aa8d0885a7 0x1723f2cfa70fca 0x245202ec39f0742 0x23e2431c913196e) (w 0x395a45dc907000e 0x23ca5c3cc41145e 0x116c5a848f38d96 0x1d5426a888296a3)) (q (w 0x182c6068bfa9107 0x2540b94bc18d8e 0x30363628de497f7 0x38e2609c0ef1cb5) (w 0x1b3c1c54c198bc6 0x11ac7e0438b868a 0x162c5ea840e983b 0x24b2207c1a30a6a)))) (q (q (q (w 0x24245ea8c1f8d82 0x30725eac1a3000e 0x307c2c5446588ca 0x68c29a8bd508ca) (w 0x1194268892c88cb 0x24ca232c0071212 0x119447d892d09ae 0x39ca232c5350346)) (q (w 0x2324191818d01a2 0x13e465786ad1c4a 0x16147e085410d22 0x11944158535035e) (w 0x1b042d588b309ae 0x242400388fb125a 0x56c2318fc088cb 0x1b0443384650af2))) (q (q (w 0x1c47d892d09ae 0x10941e1415b9212 0x4040b18d7b16fa 0x14d4360815b0b16) (w 0x1c47d892d09ae 0x17a4752415b9212 0x12845bd865907ba 0x24b436084d702b6)) (q (w 0x14d4484800711f6 0xd8c628415b89fe 0x13e651d870a88cb 0x24b22bcc3231435) (w 0xeac39a415b82b6 0x12bc1e787e308f6 0x262c4b183951a12 0x12be7e182548757))))) (q (q (q (q (w 0x12ba433c1231d1d 0x1e5a257c66505ae 0x13dc1f7430d861a 0x1a44d944f787e2) (w 0x11e45c28b351522 0x269477a49b388ee 0x11d420449a588ea 0x2dee1bd88a29477)) (q (w 0x3de25bec52f097d 0xbe25eac5690ff6 0xe2c1c88c59142a 0x28560928c2c8717) (w 0xbcc0058009068a 0xb4433780d11b52 0x1c4c3de4c1d8046 0x249c60e8a3b0f22))) (q (q (w 0x21445bd80790422 0x240c268891117aa 0x3c2c46847bd89ae 0x4c406882f3068a) (w 0x3ffc77a89630e12 0xb443de80c5125e 0x21445bd80790046 0x1344488847517aa)) (q (w 0x11c23dec4d71206 0x11c623a8ef512f6 0x19bc2b487fb1b75 0x249c6228e0692f7) (w 0x11d43de80dd12f6 0x134426b89111206 0x1ef65ea885116f6 0x161c3c8864f1549)))) (q (q (q (w 0x32606e81cb0192 0x15a43fd87bd13ed 0x1ef66d989ca8c9f 0x41c0c48b6b1c61) (w 0x264e103899292f7 0x1c2438987b91c51 0x152c22b8574954b 0x1dcc1f3849496d7)) (q (w 0x1ebc3d689b112c6 0x24e21f3c47516d6 0x3a43d34b6b8c9e 0x31ec3c84b7b81f2) (w 0x192c55b4bd59466 0x272e24a89cb0f0e 0x247455283e70269 0x152c48e43e796d6))) (q (q (w 0xa8c6924ab796d6 0x307e06e8f52983b 0x234449c88891605 0x30e4270867e9873) (w 0x123425488d10d9a 0x19fe49c866f16d6 0x1e5430d85070765 0x163c49d89ad1ec2)) (q (w 0x17742f1892f124e 0x228c49c847511e2 0xece5b5891d0a96 0x5bc3ce81911961) (w 0x3eec09d8037129a 0x30b454d8107022e 0x2dac48e850501ea 0x24e433f836f0cde))))))) (q (q (q (q (q (q (w 0x30b408388dc935b 0x13841b189ad01ea 0x123425483b30d02 0x19fc1b7866f08ea) (w 0x247449c854b0046 0x2adc75a43b396d6 0x2474428828f032e 0x19fc1d982dd16d6)) (q (w 0x3cb42828b2a935b 0x214c56988dd0646 0x41c4d681171f76 0x19fc5b5891d08ea) (w 0x26fc7b74ab78766 0x6445408c6106ca 0x258c3d6879d0ec2 0x152c4a68aab101e))) (q (q (w 0x25343ca89b116c2 0x11d447889350a96 0x228c33f8b6b123a 0x1dcc4b18a8295a7) (w 0x247433f84570792 0x64448e4a8396d6 0x1e3a61cc67f16d6 0xb641b1830717be)) (q (w 0x514032807b0f4e 0x20c4068819b1b7a 0x31140e583090f7a 0x2e9a3c7c66f124e) (w 0x300c1fd806508b6 0x2e9e0688003028a 0x272c60181c90dc9 0x31a47ad8ba71ab2)))) (q (q (q (w 0x24d41b181150226 0x228c1d9847511e2 0x2dac48e867f0a96 0x8a449749cb9506) (w 0x2a1c0e083cd074a 0x3cb403b83091516 0x24e45b5891d1062 0x272a184c8a30cfe)) (q (w 0x1e3c1848ad30336 0x24e445183b3156e 0x152c33f8c3908ea 0x3d6a184cb6b123a) (w 0x12544c383e70a0e 0x42c088870b1362 0x26b40cb8079026a 0x24d41848851051e))) (q (q (w 0xb745b5891d08ea 0xa3e451867f0766 0x30b20bcc93502f2 0x3eea184c13d0286) (w 0x402447583b3822e 0x3ec3338bce87cf 0x1fc03d87a681f7 0x3f444480348cff)) (q (w 0xeca3c7c91d09b2 0x3f40a4814f01f6 0x38540b589fa81f7 0x26b60ce80fa930f) (w 0x3f446c8d550295 0x3cb46c4891091b3 0x19fc33a8553125e 0x1944c38c2d018a))))) (q (q (q (q (w 0xb440a589ad10c2 0x6143c780fd11b2 0x5ac6ba478f81f6 0xecc1688b411d3a) (w 0x24e207dc0fb0f1e 0xf9a07dc0fb09b6 0x5e448889390cda 0x3d6a0b5c0fb1206)) (q (w 0x5aa1d9c47708f2 0xecc249416b81ea 0xb4452743b3892e 0x4744f3805307cf) (w 0x3ec48181791222 0x218601987a68f1f 0x2dec08f86752011 0x240c0bc89110f1e))) (q (q (w 0x2184618478f81f6 0x21862618b47090e 0x3cb454385e31889 0x1d54327891d030a) (w 0x4fc430854100ca 0x19b426a878f0272 0x3ec48181791222 0xb544418da890c3)) (q (w 0x4fc430867f00fe 0x240c0bc89110272 0x24e43c7816b01f6 0x135407a814a8273) (w 0x3ec48181791222 0x244449c8139023e 0x3ee07d890302f2 0x26ca09cc53b1a05)))) (q (q (q (w 0x321c24b84090826 0x1f0c51e8ae7146a 0x4fe1d6858f0f76 0x125c204841b1521) (w 0x3ec452b416b875a 0x2fc17886df0646 0x1fa440081310592 0x1e443c38a350e26)) (q (w 0x242c46b816b1522 0x265205fc6870b1e 0x4c630d83cb1c5e 0x4fc5238ccd017d) (w 0x22b403c890b11ae 0xeb4098858f0192 0x31646a78390817f 0x165443681a5068a))) (q (q (w 0x227c0e080be8263 0x2c2c1e8858f1fa6 0x1bec04640bf875a 0x1ccc67b844904ba) (w 0x1e4c016851307f6 0x4fc51a81cd092e 0x10bc05f87c50f86 0x1e41d68c871616)) (q (w 0x235c4858b9d1212 0x123409384e309c2 0x1dd43898270805b 0x4c2016c079005a) (w 0x22b401688c30d9e 0x138c10884e10192 0x2442016c48d024e 0x138c2ca802d1c3e)))))) (q (q (q (q (q (w 0x49c27080c9115a 0x1e0a016c211091a 0xe2a046c50b0a26 0x243c0d283450d9e) (w 0x16541088371120a 0x230c06e88ad01a2 0x30b45d18da8817f 0x165410882d10cde)) (q (w 0x22b4093836f121e 0x9c4098c0d10192 0x347a09fc71300f2 0x24120b5c1af0e0e) (w 0x3744568371018e 0x31e2ca821101a2 0x11dc217845d0de9 0x2d2c2048c871616))) (q (q (w 0x2d7c385870f1362 0x15a403c83ad026a 0x1b24348816a839b 0x6140c988c317fa) (w 0xb448588d7039a 0x22b41a98535018e 0x24ca0b5c9110192 0x14d40b588250346)) (q (w 0x241448880c7005a 0x324456859506e2 0x1a7402587b4818f 0x166437281930546) (w 0x11e41fd808d113e 0x1e4c21784130c9a 0x321c5858409092e 0x4fc3ba87910f8a)))) (q (q (q (w 0x31c1d6890b11ae 0x324456859506e2 0x230c617890e818f 0xdc4482802d018e) (w 0xb606488ad0b2a 0xb60168131017d 0x241c22f83ad1629 0x1e44a240bf8332)) (q (w 0x19c0278340818f 0x13e06d8ff31466 0x13c2498bd51639 0x346c57e8281050a) (w 0x65c1fd873513e2 0x13e2a1854908ea 0x1ebc033c54b1aa5 0x1eba098c1971362))) (q (q (w 0x12442088c951932 0x5e423a81970262 0x4c645588ad0c66 0x32fc1a08bef1d65) (w 0x229c45a87610e26 0x330c23a8493032e 0x22b431988ab02f2 0x4fc3dc8066827f)) (q (w 0x22b43198179032e 0x38746a940679156 0x200438989bd0682 0x35406d80671006) (w 0x65c45388b50926 0x22b4319817908ea 0x4ba033c1311156 0x150c25583fb1fe6))))) (q (q (q (q (w 0x354c661804f0a92 0x1ebc4008cbf0682 0x26c451a87610e26 0x5e409880670f22) (w 0x229c45a88ab0c66 0x4d2027c8ad032e 0x1e2a033c12f19ce 0x4c6150832f0c06)) (q (w 0x53a09fc1d31155 0x152c578416b81ee 0x3cd41f18bac8333 0x1234287804e839b) (w 0x4fe287813e809f 0x88a0e9c4d117c9 0x33ba12ec6010a26 0x30f445542718792))) (q (q (w 0xaf615e8f8c8717 0xe2a1c8c475140d 0x229401185dd1d4a 0x1b2c70988390dba) (w 0x2f24452438b8cde 0x384c41c80790dba 0xe2c470837b1116 0x1f64579841886f7)) (q (w 0x25a45f784910d3e 0x1d64086832f1362 0x2fdc472857d14c6 0x1a1c7098839114e) (w 0x1b7445283630046 0x41c23984c28717 0x384c41c88e50716 0x13440e381850cda)))) (q (q (q (w 0xd8c365837b115a 0x1f3c44586dd114a 0x87c297881b1156 0x1b2c5d785810a0a) (w 0x71e1bd88ad09a2 0x3cd424281d30399 0xdec45684d10cda 0xdec3e788ac839b)) (q (w 0x13445fb85a483a7 0x1b74452837b115a 0x1a1c2a083631352 0x397c36e88a50046) (w 0x13440e381d31116 0x71e365837b115a 0x71c23484630399 0x6442a98ab2838f))) (q (q (w 0x22bc09f8022839b 0xd8c0e6413f838e 0x22bc10fc68703a7 0x4fc36e88a5038e) (w 0x248a1c5c02306f7 0x65c5b744139eea 0xe2c36e88a5115a 0x17b220cc1c7115e)) (q (w 0x1ee43d88713150a 0x65c45383e50aee 0x1b7445281c7115e 0x3442a580c68893) (w 0x22b420c84730946 0x229402788ab032e 0x22bc011838b0dba 0x22b41d28449038e)))))))) (q (q (q (q (q (q (w 0xe2c36e88a5009e 0x10660e388af0046 0xfc42b58ddd13fd 0x1414011804f1156) (w 0x1c3c5a5870912c6 0xe2c4568079026a 0x22940e388af032e 0x177447043f18dba)) (q (w 0x141425380d107e2 0x13c45583a50832 0x22bc1c588ad0046 0xfc636e88a5038e) (w 0x3bd4343854b0755 0xec413883fb1466 0x2d2c1f88e7f1162 0x4d4384870f12c6))) (q (q (w 0x129c23980d10202 0x14142848511093e 0x229c45a80790832 0x8441d288ad032e) (w 0x1b74452804f1156 0x71c45780230716 0xb3c65d42719bfe 0x42c3d784390f2e)) (q (w 0x15cc4db832706c2 0x4c44738ab31b1a 0x152c34381971aba 0x3a7c69b8c708263) (w 0x25a44b1898b1eea 0x1ee43d787ad0ec2 0x318c40843ab8d0e 0x3a7a1f8cc7113e2)))) (q (q (q (w 0x106619782a11336 0x252c21cca2f1ee9 0x33a439a8bd907e2 0x22d409885090756) (w 0x10642a58971114e 0x71c45781970d0e 0x4c601186dd114a 0xeae7ba8a2f0331)) (q (w 0x1d5c3af89bd1c51 0x128471382948893 0x1b7c036813501a2 0xd042248cb50e72) (w 0xeac1f8842d154a 0x4c4239847b08fa 0x1a1c2a589710832 0x22b40cb88a7116a))) (q (q (w 0x794445804f1156 0x22bc1c586dd114a 0xd5a14ac023038e 0x27c449b81c5838a) (w 0xf540cb8a8b08b6 0x22d4537847b0a96 0x258c0cb83ab114e 0x22cc2bf894b06ba)) (q (w 0x152c4e386191ba6 0x22c44c58687115a 0x22940f2888b052a 0x22bc011838b0dba) (w 0x18646e988e1038e 0x22c42a5898b138e 0x71c4578023052a 0x374a1eac38b115a))))) (q (q (q (q (w 0x545c788b30c46 0x12841dc87ed0902 0x1414253801d1826 0x4d42b980d119e2) (w 0x1dac3d683410266 0x65c45383d50e12 0xa54458854b04e2 0x794445804f1156)) (q (w 0x22bc01186dd114a 0x1e41c588ad038e 0x2292027c1e51116 0x8c28786dd043e) (w 0x71c45788ab04e3 0x71c13888ae852b 0x13c750883884e3 0x2b32027c2711156))) (q (q (w 0x22c445986870042 0x22d402785e30bba 0x1b744528023114e 0x71c457838b115a) (w 0x13e2f18e868043 0x9c62a6899f14e9 0xa5601084db0529 0x32d401381ff03c5)) (q (w 0x1c9c0cb80670756 0x372472040018002 0x376403480011116 0x115c1fd8735166a) (w 0x29e44de8ef30aea 0x14443b087130e66 0x2044405880f0a12 0x216c30c8d391aba)))) (q (q (q (w 0x22b4343854b0bba 0x8c45388b510b2 0x71c4578839032e 0x62db86dd114a) (w 0x1eb42ee898b0da9 0x71c45781971aa6 0x8c45586dd114a 0x20e401084cd0aa6)) (q (w 0x600081c7115e 0xb0c1d88c530461 0x2cd440d8a790732 0x25c43dd845f1016) (w 0x3c143a5894b1bda 0xd644df86870a96 0x81c7208fef020e 0x22bc45388b510b2))) (q (q (w 0x22b42ee8023038e 0x115c1e48a8a83c7 0x11ec1eac3f10717 0x4c41d5841912e2) (w 0x229c45a86870a96 0x71c45781970046 0x222c03c86dd114a 0x22bc41c819703c6)) (q (w 0x22c436e88a5038e 0x65c5594131915a 0x1b7445281c7115e 0x154c0118687027e) (w 0x22941b181c7115e 0x16342c881310dba 0xa5441c80010cca 0x4c628781d28003)))))) (q (q (q (q (q (w 0x4fe22b83cb0edd 0x1384246810f13ad 0x229c45a84a911c2 0x22bc14a88390042) (w 0x436e88a5038e 0x41bd88ac8003 0x12ca000c8b90046 0x4347f94021821e)) (q (w 0x2cd403481350266 0x2d442a88c6b07f6 0x3cc10b402398c2 0x9e413f85c281e7) (w 0x7e00f83d2838f 0x14442b784150d3d 0x43c779801e83c7 0x7e2a6818b098e))) (q (q (w 0x8a10bc50f1609 0xe9c49540238316 0x14bc2c1429588b6 0xf4e226840286f7) (w 0x32ba1f8c9ed18ad 0x105c58d44039dc6 0xb601688f4882b 0x2f0a226c0f119f5)) (q (w 0x1964616445d8996 0x98c012808e88c7 0x23e3388c84804b 0x252a23ec2d11d39) (w 0x12ae2a584a38c2e 0x240a1a2c3450001 0x329a261c91102f2 0x15ae4d884e38f5e)))) (q (q (q (w 0x2c822b7c6871319 0x154c637458381a6 0x26c43d782168b33 0x19444e242179a8a) (w 0x3743ef8b1d0e16 0xa1c0258f288b4b 0x37c55983310652 0x239c75e8d8d01ae)) (q (w 0x152c10b8b6f0d0e 0x2aca025c50f08ea 0x17b62a58d8d0c92 0x2792319c2cd1ef9) (w 0x13c42c5467f9662 0x14418045898b12 0x5640bb469180a6 0x20acc34902da))) (q (q (w 0xd1c1f846c99a42 0x3cda1a3c6c7158e 0x140419084a519a2 0x55a190c1750cbe) (w 0xd9c4f8415785b2 0x120c092900887e3 0x3ec42845018cb2 0x89e28882268cbf)) (q (w 0x1c0a36ac98b1a71 0x296c43946dd8d0e 0x1bee01f8c5c8deb 0x1b566a286d50f0d) (w 0x1bcc53c8d1305c9 0x1c0e69c88111016 0x1bd2383caa3092d 0x115c3c2474b8936))))) (q (q (q (q (w 0x65c7ba873b13e2 0x1cec192895e8e77 0x1ee47d28b5118c2 0x1c443898a170ebe) (w 0x65c06e81350e16 0x3dd439e473b80f2 0x1d7c3f28fa51232 0x2a9422d8a171316)) (q (w 0x1e1438587090e22 0x152c03c8197026a 0x3dd47e583808edf 0x26f478687e48703) (w 0x1d5c3af84491316 0x34c37186e50702 0x152c1c6876f01b2 0x1cec48184cd1222))) (q (q (w 0x1e2e0cb893511e2 0x33cc3b783df1221 0x149c2508c1301a2 0x1cec48185d10902) (w 0x188c30c85b70f16 0x16b42d7893511e2 0x164442d8dd50c5a 0x228c06280010bb2)) (q (w 0x3a8426a84c28ba3 0x12bc4c9473b9d0e 0x21442e88f15095f 0x17645ad830b0e76) (w 0x40ac257430b8b22 0x17645ad90250c62 0x341c5d044af8b22 0x2e2c6798359041a)))) (q (q (q (w 0x31400082c905b2 0xb1c00045d18382 0x21023c7c0c50edf 0x1e3c18547938282) (w 0x13ee27d86968617 0x3bea39dc73b10a1 0x1a1c56f478f9b92 0x1f3e3898c8c8f6b)) (q (w 0x21aa185c74b0615 0xf7c67982d9090e 0x34e23a5c5d90b22 0x1d2c46184750eee) (w 0xf0412384010d2e 0x16bc7bd83a5007e 0x18646ea862d0b5a 0x3142c885d910b6))) (w 0x230437a88d10a1e 0x62d9b32 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,15089819494550180372486),(2,562997787881906198),(3,16979255381),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,6937277362911205783909408464011289),(16,1540282755446259737),(17,106395802780203537243062297),(18,1207024627612819469),(21,11363505130768278126597),(22,7896161282199799537689),(24,1121523312956350597),(26,8302007727797671501972),(29,1121514519010779269),(30,8560320698774942154901),(33,338959623313445785767220209929821390118964),(34,99143944944950097314693188),(35,10551960982613844508679),(37,309517049934625066598818816032),(39,16711983320),(46,65289927088808932613865604),(47,31133566412668950641164313),(48,9076770979996205637767),(49,609136323133350497794323972231),(51,1012719580152844817852717539348),(52,1787965337627672585),(56,116562259910788),(70,2535563672762438451610998977085456),(71,69823915673432424395046976),(75,8194355942810861768637258406330400),(78,1139537711398584407),(81,1139547610224959575),(84,761166616981053492),(87,62871743399174749788635270),(88,7674638250120938897544),(95,4624919257289240713338251722956817),(96,37783433354953239219109968),(98,15504023733),(99,29319919527894322736472084),(100,454910295165706265),(101,1445681871416754201),(102,117661972979867),(103,7748474768760792842387),(112,1031430430359199906),(113,2535563671855190409825249164050436),(114,71939794175233697900789892),(121,7969714099905612619909),(125,138550613057660),(140,968373436022988947),(152,563017030140862529),(156,1139528917520515253),(159,3800466178930859606048),(160,136903425990740),(171,986403777182597267),(172,58337533764411984031400076),(173,139103657795686),(174,262470492037476332790977060868),(176,131407076270254),(181,972894628239057032),(188,138546787311701),(195,16980385985),(204,1720443783642538031),(212,548888),(214,8458398706495536186236740628414484),(215,9445746396616225054880),(216,10939588632),(217,116561924366501),(218,1139547610292060348),(219,1139538264174731440),(223,127558718431395),(226,309514328670750137589407219717),(227,1612345296145489967),(230,549492487027695678),(233,67076719607873),(234,10773348923201055662084),(235,10773389486384832880644),(241,114860939934234693262360653),(242,16711876777),(244,127005539639431),(245,810742502202318980),(246,1121531562716471449),(247,1026915284316102788),(248,1026919682362613892),(249,1116985626589282441),(251,1121521665903853652),(254,124832438024648248009474088),(255,1324114368627269638),(257,9335174022963004088513),(263,1035923583082487942),(267,4612122915425703165972),(268,2535563670042060196053857889386549),(271,68725987049537),(273,37783433354955438108090450),(274,9187437930889862357145),(275,309518561313305554164122075180),(276,1121523316177797284),(278,1603336999258464292),(287,125906229338245),(288,1769972931565568044),(290,14295523380),(292,972894630453649558),(295,1724939137335443543),(296,1573027),(297,11363649245956354228265),(298,102266259734690),(300,96725429056282854917668884),(302,4612235513112969232461),(307,105016045478050),(308,9335034403677772824780),(309,623988277804270927761212965012),(312,3579082729298825060374),(324,103910358917173),(325,136349642924065),(327,1134999473396310101),(329,13825794191),(330,12101501008251732697113),(331,815249399357276221),(332,127008022872199),(335,11363433067675876753413),(342,1153027618351874193),(344,140750441906321),(350,102266460979345),(355,68725986828341),(359,32038858743756181790359570),(361,1040440377721823380),(365,127008962699471),(367,562997787680620609),(368,139103724937380),(372,11806208974137992618001),(375,136349105725449),(381,876630),(383,14020592917858610585653),(384,12752044182),(388,9076775470949503017097),(389,1121523316176986177),(390,33551454981412405991817260),(392,1135025313731870844),(394,37222724627149875427565001732151123993),(395,623988277804270929959900577932),(398,14094321396286761992257),(399,1108009767241474203),(400,621517536988779271418144784524),(409,4021678473083544305710),(410,37480611392548597437677612),(411,680079281082277896),(413,15238055567002373464151),(414,103915996954786),(415,19647332235236435579551764),(416,10330568516987066195975),(418,12953559092),(419,139102986444981),(421,1153060607593291949),(424,1153060607593193645),(427,309514328670750137590145556488),(429,309517049934616048954136403993),(431,2150158270771006118245676999983148),(434,25636356155),(440,8412530502476195242009),(441,4612122915425703477313),(442,19647332235241384120156177),(445,8302034751048126169233),(448,122113314174702018944639008),(449,1477234008655077393),(450,1153058409375604951),(453,3579091736498683510792),(454,423386195876323335),(456,549486988999794713),(457,80273342496835),(460,14648255077280829849604),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(469,37782510923156366226169888),(473,102762605791365006471888902),(474,1139534415078359193),(475,11953940565911115702276),(477,990909030104408197),(480,116561924366468),(481,125358017388676),(482,125358554259588),(487,124825354434387697194942468),(489,15436669071),(490,11419163613188379791399674601472208848742693208072),(491,12027736550504854511622),(494,1139536064345866327),(495,1044962122311327879),(496,106115557081250),(497,126457663250566),(499,118209648050326),(501,9445746381771072979106),(504,262470492037476332793527484460),(507,1567320846489067604),(509,15053020595190753755202),(511,923326993851793540),(513,77380587498746593379098772),(514,932334193106534532),(516,1531279404348096532),(517,986377388634980484),(518,1387177408666705956),(519,77380587521266242058068052),(521,435607954788799593032101071948848629547033),(522,1711436586065436741),(524,37783433323410446352719904),(526,1121520012542263444),(527,64080337249461892902092932),(529,1044961022799651021),(530,1153060606586691772),(531,8560325190828690899118),(532,14228693133),(536,13209409044479287631951),(539,2150170653798176453410861072367660),(540,1724914394565255200),(541,463924093771915289),(542,108211847827261846859669536),(543,1035947775090065607),(544,343046002905460259561503988127787908350049),(548,1445708812538994720),(549,1139528367697231896),(550,9298118379386046562428),(558,9445746396066402181280),(560,9445872502353861918882),(561,950365086639374484),(562,549490835948273696),(568,31133049971380634846961686),(574,117110136406169),(578,9076811514592278274183),(580,120406590783635),(581,981902380739747986),(588,348491185592990003398932198676129231609876),(589,9335174024613211054177),(593,309516143387879349162099589144),(597,37782732347153240394547224),(599,9187555036027260969129),(600,188022327492615),(602,1040437078246555688),(603,119311441748134),(605,29319919473846178935898120),(607,9187478468785342161058),(608,77380329316384405496135855),(609,138552828133500),(610,65289927305010853933555862),(611,1540284404713701401),(625,228704928890905),(628,15053034108739421585474),(630,1531276106215890964),(631,129661795582611912733114394),(634,37783433354935644885319712),(635,99143871148965503038455812),(636,5699991000398908616757949638287385),(637,138555311251642),(638,122608030015634),(639,139104932864215),(640,64685390612717098495017094),(641,137455463973027),(651,1139528367697362984),(652,139102718173331),(654,1008885487811174433),(655,8302030245798761267240),(656,105562780213273),(658,9335047913926496157736),(661,105015374389413),(667,1153045214564941969),(671,250084442072927238925756735520),(675,2150175607069564678944540112306220),(680,193520556695584),(683,188022595969049),(693,187473242849305),(695,563009333357953084),(700,140754468577341),(702,2398355975300804935697),(703,1720442134777831503),(705,144296838723706290205792430200727596605444),(707,3726683702385613021204),(708,9445746396066469249184),(713,15436906723),(716,3579082728198776291348),(719,1724914395572043808),(722,309514329408655926586499080214),(723,1139531664957227170),(725,140754468642997),(734,1612345298024652847),(735,195720251220053),(738,75264081897717705106325636),(739,1108012517295775942),(740,990911778010693765),(741,1121515068698820672),(743,1878122549037973564),(744,5050891988825687777587482178625568),(745,1108012515215138985),(746,1031441424804364421),(749,130857387729065),(757,210022761750653),(758,3579082729298287919126),(762,968372883112599577),(763,15385039467769401614361),(764,4237626170582651432904893260144566382616428548),(765,68916889258320926755881092),(766,563010433473847383),(771,1639370194458083372),(772,1639378441399271468),(779,115759259378045464332656664),(784,1648378493358686254),(788,75264044945690459179786372),(789,1540282755714834454),(790,75264155698213594113777728),(793,15385134050510213914643),(796,228706807898177),(800,209461327659033),(807,138555177050236),(809,1927607717301207090),(810,1130522268155822230),(811,139104932896980),(815,138550612819992),(817,188022595969046),(824,8523427206229543993549),(827,13134545706773861802025),(828,1108013067185864867),(831,633899657538392573543294763170),(840,12751806599),(843,138555311210682),(850,14020088505352482988085),(868,14295769140),(874,4612181467718551773204),(875,118209446748295),(876,1769950938648330244),(877,4612122915425703395350),(878,563009331411722265),(879,1787965337157812228),(880,32038674262801896899411984),(881,1823994134176776196),(882,1842008532686258180),(883,139104865665236),(884,15385147558008749203476),(885,63475689939775532546818195),(886,3481897),(887,30527332484809677464608790),(888,14352044320389790793794),(889,3547445),(890,1139547610426417364),(891,1261030437799796756),(893,1013426478418272421),(895,28412155116929533650141204),(896,3547409),(897,309518258860444672981253660708),(898,5963283469650676715358920657526789),(899,1481734860644581396),(902,3449113),(904,3514649),(905,3547417),(906,77379554463065167384281233),(907,633896635297792662644333117608),(908,3350811),(909,69292256807205571728195901653097193508),(910,3547423),(911,3252517),(913,391851654850617369),(914,463918594737381401),(915,3350823),(918,10920927384338228887577),(919,188023401275474),(921,3547433),(922,14942340130748496445506),(923,1139534415213011092),(924,1783483730447679532),(925,1135044010865295384),(926,1842030525603495980),(929,3350833),(930,1878068121400131634),(932,1121523865665331393),(936,12987985061900917964832),(937,9298267022916855414939),(938,136904768675993),(944,3547457),(945,3318085),(946,3318109),(951,98964435902529),(952,1157562007659970644),(953,1540284404713824326),(956,115464959982556156892053566),(957,959356339216719933),(958,80273342496875),(959,756685010740740136),(960,1026900988382969956),(961,262472305868950137102397882384),(962,29319919473864321951539220),(964,1153060607593136290),(965,343046002479264703049004603668942687641625),(967,1121523315976618153),(969,136903425425432),(971,4095636594410358423596),(973,122060220833945),(975,954843394345042004),(976,864771401797632064),(977,262472305979671137239970709570),(978,9445854485756329459865),(979,1134987379439861884),(981,963850593599782998),(986,4612172442924828983328),(987,1035908187637710950),(990,30528513261094473681895444),(991,3449189),(992,3481957),(995,31133566489239492101455880),(997,3449191),(998,3481959),(999,130880867070920388507861017),(1001,32947139744644019507281964),(1002,972895731307806868),(1008,684627416702812184),(1010,1010274528383812660026277462082),(1011,972865490711134341),(1012,1860053722890649650),(1013,1008886589873487968),(1015,127556302217379),(1016,9445872500154771898583),(1017,1153060607526371541),(1018,5608413749481610649624),(1020,29319919505397767626555414),(1021,1157563659410440288),(1026,3137845),(1027,864775251229179968),(1034,16980222145),(1035,15385039458423552778281),(1039,32040297616812779986280454),(1040,51177428023221085793878941840464576518),(1046,188023401308247),(1049,139103053307988),(1054,8302007727800557510816),(1055,51177427936563469212387987541813526534),(1062,2150098845719447346883892655210500),(1065,53330676514869),(1067,22012256297),(1069,9187550532977523703905),(1071,77380587552798587014054061),(1073,881482829618542753614930550825),(1074,136354073264332),(1075,968378385436033159),(1077,9224493560170953719986),(1079,972895731307823239),(1081,139104932896988),(1082,3209972179399069605907),(1083,1787965337627713540),(1085,15385147561309096288306),(1086,1878069770868924493),(1087,12986944728737795022865),(1088,887298197302730884),(1091,60479649620016),(1096,136349710737540),(1108,139104932782233),(1115,12987985061900783452168),(1117,1139536064413335652),(1119,138555311210671),(1126,1860113651039215703),(1130,1044962122311188649),(1134,3579082729299630366742),(1138,2398355975300804952081),(1139,4612122918174616682528),(1140,102770058275970783923052564),(1141,99517144924293),(1143,136349240836228),(1145,9187491979584290947217),(1151,107607384908447333017559072),(1158,1338760365869130634451910846971913),(1169,46525129998359798723265975957856714777),(1177,9335065932173967360145),(1181,1540287703718486098),(1182,3813571725788089097428966604677465285943738412),(1183,1139548160517644476),(1184,1139548160517644349),(1185,29319919473851127208026134),(1187,135252682383510),(1188,1040437628338716822),(1189,210015110283326),(1190,1540282755446382614),(1191,54407860731848989053452420),(1192,114860497212369227316109380),(1193,210013029818430),(1194,3416421),(1195,28412966809682178847457300),(1196,28412966809682178847457288),(1197,136904768676053),(1198,227056533880894),(1200,106115020243097),(1201,3383639),(1202,2810185),(1203,3800452665382459850760),(1204,3416445),(1205,37783433305411993916276796),(1206,37783433305410893599178784),(1207,37783433354953239219109920),(1208,37783433323428041827393568),(1209,923346238124015764),(1210,1071984270166614182),(1211,9445746397716005191887),(1212,8117549265121833009292),(1213,680079281082277908),(1214,6003845802397697481859374094794756),(1215,1540282755446104086),(1216,7674638263316085088398),(1217,1130524467246309524),(1218,633901773380059439514133176481),(1220,11363757328498919055401),(1221,3383679),(1223,563000536795168828),(1224,436896997979660308),(1225,8560329705974532554921),(1226,1612349146651205702),(1227,8117540287063797440665),(1228,3800484193329906098198),(1230,274854729019115366590001463342),(1232,3137889),(1233,1724931989905735712),(1234,3800421139085556629524),(1235,1153060607593504956),(1237,1715904446934171668),(1239,1878056576125411364),(1240,3416405),(1241,3992279858616742088600209392421289250542264324),(1242,1139538264443338948),(1244,194071185047614),(1245,1139547607807819828),(1246,3514721),(1247,436896997912608790),(1248,1445708813008764960),(1249,250083535267882063511752671273),(1251,210015110414430),(1252,3449173),(1254,14094852763866106617878),(1255,29319845709414273399390228),(1256,67076719509569),(1257,15384967400829514850329),(1258,210015110414398),(1260,210014103674945),(1261,1860043277261791270),(1262,562997786539589664),(1263,4501500985682430394400),(1264,1715931938080702534),(1265,15385147558010427047996),(1268,1107982826454958230),(1269,1116976830227316788),(1270,1153060608197492924),(1271,1153060608666992819),(1272,262470492037476332793191841836),(1273,968382232652865668),(1274,1107983376210641031),(1275,17181909208),(1276,12617949331),(1278,135251876823103),(1280,123709488275637),(1281,104464947290247),(1282,1022612829947960112726728654913),(1284,4612100396326377136148),(1285,1585320400987488321),(1286,84122639433780),(1287,1139529467276443796),(1288,1607853794636169276),(1289,12617949332),(1290,609131183944121437321054797958),(1291,3416373),(1292,1153060607593390268),(1293,140754468577468),(1294,25692699239116721896062996),(1295,30528956037008634526974032),(1296,1121520016569286852),(1297,1071984270166769830),(1298,1071984270166769833),(1299,16980025492),(1300,1010196854899879905402200621122),(1301,106114617516182),(1302,16980287669),(1303,3137857),(1304,4058707070319363227680),(1305,15089828501747556081668),(1306,3514709),(1307,9297843613625530097688),(1308,8560158547195238596744),(1309,1531279404482338836),(1310,3383655),(1311,2941285),(1312,210013231210558),(1313,10920927384338631565337),(1314,210013029646387),(1315,1603340847884836949),(1316,15384967400829514850324),(1317,563003285574426649),(1318,131407076188334),(1320,14429741209),(1321,1387154318989631524),(1322,2951794321361308139528),(1323,208915598639164),(1324,118207835963539),(1325,1139537714687484116),(1326,126035128835757662777286697),(1327,1855518784765788192),(1328,869298093920936096),(1329,4612100385331395133472),(1330,1337602078234935316),(1331,14021128846212858257453),(1332,562997787680579609),(1333,58488567378209363114481932416573603872),(1334,6896281736338326593711902633959430),(1336,1261055728781828116),(1337,228702781145113),(1339,3726625144595810787353),(1340,3449175),(1341,3137879),(1342,1603349094557589540),(1343,1445673074249859080),(1344,175928370536496),(1346,3449161),(1347,3579091732649654616072),(1348,3579082725450534092808),(1349,3579091732649788833800),(1350,1441240395807178812),(1351,83572547723273),(1352,32039670540121858879045636),(1353,4361203391989789400602839052197981),(1354,210015110283329),(1355,3449129),(1356,1032519373351505834276999733268),(1357,12148048020),(1358,3579082729299831734292),(1359,1711498158918287420),(1360,1153060605781328048),(1362,1265564827444174880),(1363,75264709114053204305444951),(1364,175926223011872),(1365,3514711),(1366,193520556703769),(1367,139100905914530),(1368,13134536697924198768681),(1369,4501442454832206561312),(1370,1477224662806241285),(1372,139103322226833),(1373,1126026915603955899),(1374,136904768757913),(1375,16980025491),(1376,10920927384338698674214),(1377,76473819383094722090934476),(1378,16980025477),(1380,13134568224770857803817),(1381,77380587377115861690359832),(1383,140750441693344),(1384,1026926273861558336),(1386,19647332235247982129446932),(1387,37783433305411993916112928),(1388,1544788004811014176),(1389,1153058409375523029),(1390,14942340134597927993410),(1392,436896997308571656),(1393,232759023736076107084845989908),(1394,136901949825159),(1395,3514697),(1396,2695465),(1397,269902968640626434002379194434),(1398,1477224662940590105),(1399,4612122917624860950560),(1400,210015110283311),(1401,1531279404817883218),(1402,96718677692073663508422681),(1403,4706086072895540145821421006397460),(1404,140754200223957),(1405,136902150996128),(1406,11806353092076257017881),(1407,140750441693217),(1408,436899744141484052),(1409,136902150996121),(1410,193520556802080),(1411,10920927384338228887560),(1412,972861642219069461),(1414,1711498158918287452),(1415,968380035307454614),(1416,4612100396326712680473),(1417,37782695435645196773670965),(1419,139104932790465),(1420,10367556613713418330132),(1423,124834209303897439979888710),(1424,2150190453584585897409895756611588),(1425,1261083214357930004),(1426,1531305793096949828),(1427,12617949348),(1428,1333101226581327889),(1429,990895282383364229),(1430,31133566489221897969254408),(1431,475423382946137693177195593753),(1433,18135842811238431282331656),(1434,14610298737421724516418),(1435,12953493652),(1436,13134897013384394063940),(1437,9076816015442857910427),(1438,15384967400829044949012),(1439,1121531562515169473),(1441,756695457309204614),(1442,99517749108884),(1444,11363577184513824161817),(1445,3481929),(1446,136904567349401),(1447,1481701871268823048),(1448,1585320400853245984),(1449,1261043631469527057),(1450,1139534415213011077),(1451,307041169708493863709477290050),(1452,92368640614409),(1453,127558852821167),(1454,124825391345890243123552265),(1455,27808430103891370167140360),(1456,1531277205324841037),(1457,16711999681),(1458,10330415389651463372805),(1459,1261090917986344985),(1460,2629913),(1462,139104865722574),(1464,84122774044758),(1465,7121222419309793493125),(1466,250079908047615781915729231880),(1467,1153060608667197628),(1468,972894631594008597),(1470,9187491980683735900322),(1471,1261030437799796758),(1472,1035946126090641542),(1473,9445602263832338890897),(1474,13209345994085242626116),(1475,562997786539687961),(1476,15385147558008749203492),(1478,139103590449315),(1479,12101528030948404568089),(1480,32038895664264827327799312),(1481,188023401275417),(1482,1139536612759576738),(1483,14647097636781151133702),(1484,9076770979996205047879),(1485,1153058410315129045),(1486,16711999713),(1487,126457864577158),(1489,117657945956485),(1490,1139500321626857493),(1492,70126220694607953212260484),(1493,12617949317),(1494,9076811514592278274246),(1496,140754200305877),(1497,136353871487108),(1498,138001461330070),(1499,972895727750684807),(1500,102767107247278954608328724),(1501,123709353918617),(1502,136905708339393),(1503,9445746394417134690464),(1504,9335083933376794034340),(1506,881490688558545325553915420740),(1507,33551491928950896100589612),(1509,4575283464424686755886),(1510,869299194305052817),(1511,7969808689242353901701),(1512,1153027619291414688),(1513,2924825),(1515,7748727293939270622022410609287230),(1516,1819512527936544812),(1517,136904768757976),(1518,135251875913751),(1520,136904701681880),(1521,139104932913368),(1523,106115691282594),(1524,841876607301413200737071677508),(1525,139101174251680),(1526,127006345150639),(1527,14942245541958624911366),(1528,125906229543045),(1529,9076811516241478590614),(1530,139104932765849),(1531,1441187619047546897),(1532,13208332681418425835527),(1533,8117414164280642846865),(1535,9187514498681872752846),(1536,10330613552982870097937),(1537,123314344747336099095494722),(1538,127008962699399),(1539,1477234008655208465),(1540,9076667374662237569174),(1541,127005539614855),(1542,1139540463198052540),(1543,1031444175731146949),(1544,563000536795193404),(1545,120960776315027),(1546,135255970693295),(1547,135252078354582),(1548,136904567431383),(1549,959382182505652317),(1550,19647332149671341664116744),(1551,3468379745757778149401),(1552,37782400143611083771740192),(1553,8301827554674377588872),(1554,1612345298226176038),(1555,8707903660211597377704),(1556,562997787680579606),(1557,680112269048823873),(1558,1107991073597341844),(1559,136904298922177),(1560,116010624778388),(1561,1121513419298078873),(1562,1139516821281816738),(1563,74962477686172243348209766),(1565,9445602263833278513314),(1566,562997787881906201),(1567,7674714813513627435144),(1568,210015110225985),(1569,77380587570812985120424005),(1571,210015110225982),(1572,125355601207437),(1573,136901949825174),(1574,17181909224),(1575,562997786539532305),(1576,4501428928088392564768),(1578,126037453485803870320500804),(1581,515041393876433066745964642444),(1583,7896021699202881994838),(1584,1585320401255964704),(1586,1116998822943662096),(1587,4612122919274463871008),(1588,436899197338763296),(1590,1531277205727518788),(1591,29319919527918514005606420),(1592,63472786966907651102848931733105393708),(1593,1153060607593242805),(1594,1531274456948449348),(1595,1026918033095172228),(1596,307041169708493863709275947074),(1598,1333091880732491801),(1599,1333156202632519705),(1600,1139529467276443829),(1601,8117540287063797440645),(1603,12101519022650443505689),(1604,6494033124651959435400),(1605,25636380731),(1606,119996218156275477900427289),(1607,1121523315238051993),(1608,3137817),(1609,14130629332913497522198),(1610,12987070831176964505632),(1613,1711436584052031547),(1614,14094753691269427855407),(1615,1261061223655587857),(1616,210013029539887),(1617,4462662491399139192998252698083336),(1618,58488547103227399366536449884420407328),(1619,193520556802073),(1620,37480722203628425615786028),(1621,9335115471767049961634),(1622,68916815471344631917691028),(1623,1153060609606721729),(1625,1783493629475127345),(1626,1441220604597854240),(1627,13134545706772720951337),(1628,8449599695888791535749),(1630,8264956578477043122272),(1632,139103590686901),(1633,1711436584052072507),(1634,2535563671855448907461402672087084),(1635,108210667235642776568061984),(1636,16711688361),(1637,1603340847884836932),(1639,14499438108649850052614),(1641,28412966877251568299933721),(1642,15101075618),(1643,25636462686),(1644,2951785314162053398536),(1645,1139534412930908308),(1646,9187523500931043066009),(1647,102762421292389724458352660),(1648,990910129817288852),(1649,1477236207812550661),(1650,1153027620231151761),(1654,8707908152267560771760),(1657,108312969494662),(1658,107599010086635118155767844),(1662,14508622630536774728974344),(1663,14094897793815267631136),(1664,1441187618913329169),(1666,71335183677961896854233301),(1668,14094960856854770204750),(1669,9335119960524209856674),(1670,16510115990),(1671,262472608284849956897687650308),(1672,269902968788186869195566759980),(1674,1121489227089059976),(1675,1589788262325731336),(1676,14508622630536774728990728),(1677,14905446628855839596585),(1678,32039855025575894637199399),(1681,1153027620096835759),(1682,19647332181198188725927944),(1683,208919893876828),(1684,1153027619290603581),(1685,15034212557),(1686,7674638256168252850309),(1687,8412688192243149996164),(1688,209465354412097),(1689,74355948470745069173588055),(1690,1607802660835196936),(1691,14094852772111974023247),(1692,1720443784515035223),(1693,9150557926050648735878),(1694,193520556802127),(1695,1026924081281597608),(1696,9187518998430524686487),(1697,1445738495661514760),(1698,12544348973408069525524),(1699,1585335794821341216),(1700,563000535318757408),(1701,563003285909766176),(1702,1121517267924459668),(1703,106115355779234),(1704,125358352932996),(1705,12987070831177568526368),(1707,10920936384940078211079),(1708,29319919527918515347783700),(1709,999917878962077831),(1710,4501501003276764282912),(1711,8117490733720645304465),(1712,959366238379032738),(1713,130307430326404),(1715,3579091727149680435208),(1716,12544240884268098854917),(1717,14020088513050138124341),(1718,138555311210687),(1719,140754200223897),(1720,8597155632980245651604),(1721,1585320401456799761),(1722,990910679572848773),(1723,815247201072857241),(1724,1139510221728694296),(1725,77380587498748243787415740),(1726,309514328670786163637647212552),(1727,7637821338010592051336),(1728,136905708314817),(1729,1153060609606852828),(1730,995364242964594748),(1731,972895727750684820),(1732,31133418946813199999303688),(1733,140754468692149),(1734,29319919527919614859411478),(1735,9076770959651415163015),(1736,1607818055877165076),(1737,7969808679346279424133),(1739,139104933036248),(1740,16711983297),(1741,563003285440004128),(1742,1121514519011033236),(1743,139104933036201),(1744,66796730625444760787353622),(1745,13135613059886018633764),(1746,14429765779),(1747,1603336999258103813),(1748,8412530547011919970436),(1749,990912328840544404),(1750,16712007873),(1751,6493974569610265034833),(1752,17181909223),(1754,3800484194429753286741),(1755,16980582631),(1756,1261029338288168967),(1757,140754200477925),(1758,720660063086321797),(1759,1121526065091354820),(1760,139104932864213),(1761,815243901531111464),(1762,139104933036261),(1763,1153051258790994001),(1765,1540287703718486038),(1766,50033618067481),(1767,547233879785268486219259510917),(1768,5192923327529483695823358783897632),(1771,1026943875309674628),(1773,4990007617582793320960332178653192),(1775,99441085454282028476964932),(1776,3800484189481279455252),(1777,121510330744965),(1779,31133566403653505653219348),(1780,1531279404817883156),(1781,1603340847884836900),(1782,4612122917624860639254),(1783,9445746394417000456352),(1784,761196308224704647),(1785,233650919079944),(1786,990910679573217413),(1787,1121531562515169449),(1788,1044962122512515238),(1789,16711876801),(1790,9076811514592278274198),(1793,1008921229388414992),(1794,9187491980684071469263),(1796,1603336997177827369),(1797,986407079945846932),(1798,1153060608667197633),(1799,9445872513899807908013),(1800,123160269398222),(1801,16711950489),(1803,1531279404817883187),(1804,8117526774611486359576),(1805,9076770979996205965462),(1808,36875853429412795251048468),(1809,609134207402535274839065378966),(1813,954847243776589908),(1816,175926222913561),(1817,1026920230843105380),(1818,9076798002144061571207),(1819,1121518367436087431),(1820,136904768757975),(1821,1139538264443338916),(1823,8296352310013454361379438493581316),(1824,9187518997880366186646),(1825,1540278906014343187),(1827,139104127328388),(1829,188022998622275),(1830,1139529467276443801),(1831,139102651064473),(1832,1153060607593439420),(1833,17249050688),(1835,175926223011865),(1838,127006345175209),(1842,4058720597062372016160),(1843,1121517267924459673),(1844,7674768869354546274440),(1845,923334691372802184),(1847,1139529467276443844),(1849,3468280652822080651284),(1850,1107983376009314367),(1854,135251071516819),(1857,30527332525343723378384916),(1859,16712007896),(1861,16711950551),(1862,1139536614907412668),(1864,17614096554156082120668583234478899241),(1865,126035018141776923609833493),(1869,127005539770518),(1872,136904768659609),(1873,886464203846024866999950450725),(1874,9445854497302006997205),(1876,1585320401323090000),(1877,136904567333017),(1878,4612172460519766794272),(1879,887308094182588581),(1885,14295670948),(1886,4612181467719021535264),(1887,139104060408001),(1888,1153049059767722065),(1889,15385147560759206117436),(1890,981897982155882520),(1891,89471357796387604540751878),(1892,14020088513049064284205),(1893,193520556818449),(1894,8117526762517664243845),(1896,136904701550745),(1897,1121501872479436823),(1898,169882935812161),(1899,3800484194429417340950),(1900,9187523506980572004504),(1901,1153058409375604949),(1904,67405252188283597323616392),(1906,140754200207513),(1907,16980582632),(1908,10330613566178083414036),(1909,9187509969790390550692),(1911,1153058409375506585),(1914,1540287703248683030),(1915,15385147574503101579341),(1918,1139534415213011140),(1919,1387141674538803220),(1920,14020088513049064382509),(1924,1022438075987951764),(1926,1585320401457225760),(1927,1139547610493419735),(1929,7859069662060277170216),(1930,136904567357609),(1931,139104932790487),(1932,119311306506264),(1933,8412580093755452072068),(1934,1121515609998917656),(1935,16980582569),(1936,136349710721158),(1939,8412679160296561352741),(1941,1121523860765638680),(1943,14130669886753909030948),(1948,8117549280517546090629),(1949,1071984268623061157),(1950,15238051027663786270742),(1951,77380587498735597725696160),(1952,28412671639275495575904288),(1953,1008926177124515936),(1954,262470492037476332790507159556),(1957,122060287959187),(1958,1044931881915957381),(1959,9445872513349582594261),(1960,65894242622850078675615876),(1963,139104060399804),(1964,1648378493358686257),(1965,32039855016569794759639046),(1968,3800484193329906098217),(1971,13134536681430517702697),(1972,1139516819469705361),(1974,7748189990480797316851808493584428),(1976,10920927384338698674184),(1977,116561924366485),(1978,1441187618040913952),(1980,140754200305817),(1981,71335183677961894102401192),(1983,1108003717779865753),(1984,16980025497),(1985,7748182557097831983063236356874284),(1986,869299194305052825),(1987,1603411766384828452),(1989,77380587534779238487335080),(1993,16712007905),(1994,210023566458974),(1995,1107991623152009366),(1996,1860043277261791294),(1997,15089914069593136472110),(1998,2150190453584401461496005454520324),(1999,4612122914324849532953),(2000,29318849481633907656146969),(2004,10920963408737201324040),(2005,1918569482702643314692),(2006,391859900382519321),(2007,210013029638203),(2008,119688268305299409180672066),(2009,1139536064882180192),(2010,10330415394599735599109),(2012,1477228511097069575),(2015,129757876101316),(2016,1035947774888738918),(2019,981897982156013608),(2020,1932099771653857362),(2021,14905446628856040955950),(2022,8264952076524132671509),(2023,1139538264443093156),(2024,1071984270166769799),(2025,1603338098971279396),(2026,8412399899736201928725),(2027,1153027620231053345),(2028,210014103650351),(2029,125906699329705),(2031,15089733919008555704326),(2032,815235105438089240),(2033,227056064061505),(2034,2150158273491163044391430960373764),(2035,122406174444903459155230726),(2036,127005741097110),(2037,19647332235236435579535368),(2038,1062184593820167800035664404501),(2040,17115798362060730315556572929991114777),(2041,15089819494548301324294),(2044,8302030248547540205592),(2049,1153027618821652633),(2051,2150175606465360032561456377667590),(2052,135252078149780),(2053,1117012568047149199),(2054,228703116754952),(2058,9076694398458353827972),(2060,108202661326193491427246103),(2061,562997787881947201),(2062,563006584109310017),(2063,2251602508857063349096448023543861),(2064,188571613446212),(2065,9445746396616225038496),(2066,140754200338601),(2067,3579082729299831341076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676430 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dfa257c4af1e29 0x9523a5c185021e 0x5dc0b88095063e 0xc7e76685c5093a) (w 0xc7c1918a9f184d 0x35cc293881d0e96 0x203c3898969137a 0x34e42a588111012)) (q (w 0x186433584cd1186 0x23c240888d10ba 0x1a1c2ec885b0c46 0x2f842c8849b11a2) (w 0x2d6c3168ea11076 0x164442d84af018a 0x23e6cc830b0bb2 0x1fc2185c0dd1a89))) (q (q (w 0x3a18fc6c109a2 0x192c6b543bd877a 0x1276327891c8937 0x1bd2316c0071209) (w 0x182c5f188731a0a 0x2e1a360c5d90b22 0x211448286f5865a 0x3a8426b84cd118a)) (q (w 0x366406280010bb2 0xc723a5c6c1093a 0x262c1768fcd09aa 0x35ac40187f70de6) (w 0x231447b832d0d0e 0x28143fb431d8002 0xb9432586511ad6 0x210a325ced5065a)))) (q (q (q (w 0x192e000864b0dba 0x20ec4608fad1185 0x1344000864b111a 0x17fc0e0831d09ba) (w 0x3143358dbf0452 0x12742c885d91b32 0x1c5a114c74b0d82 0xc5a18ec5af0df6)) (q (w 0x2e1c47a464b818a 0x2d6409a46fb9082 0x1c5e06e8a490e16 0x20dc4218c4f1025) (w 0x334a37dc6fb0e2e 0x20ec46088c30aba 0x419181a30df6 0x1b043258175030a))) (q (q (w 0x3dcc21484dd074a 0x183c12a8b3b0c1a 0x2d6c06286cb063a 0x164426885d90cf2) (w 0x13cc43541758cd6 0xc640b644f38d2a 0x15ec279848b1576 0xb5c0058b3b02ea)) (q (w 0x183412a8f730782 0x10a433c831d0c1e 0x31433584d10d96 0x5d62c885d916b6) (w 0x135424884751209 0x2c443fe88451392 0x231218ec32d14ae 0x1b0424e81751a62))))) (q (q (q (q (w 0x122e114874b1b32 0x3340c285d10cd1 0x10044b9826b0d2e 0x91c50e83c101a2) (w 0x3dec61381c1007e 0x122c6b585ff0b5e 0x1764335890508ea 0xc742828687065a)) (q (w 0x5d4462859111ee 0x8a41d28d990e96 0x31400086c1093a 0xf43078316819b) (w 0x2d0c20f403d8b5e 0xf4757803f04ca 0xba409a8827030a 0x292403c87590e16))) (q (q (w 0xf7c4228fcd0852 0xc7428280cd169a 0x225c46288f7065a 0x1d2c11483a502ea) (w 0x366406280010bb2 0x3a1c360849d0b22 0x176a01ec08f0bb2 0x15ca01ec03d095e)) (q (w 0x12f43c7408f9372 0xc0c180866511aa 0x178474382070cd6 0x5d656c84b2819b) (w 0x162a114c61913b1 0x14140d6426588d6 0x6b609a8b5f0e16 0xb9a135c32f0e79)))) (q (q (q (w 0x135c61743178936 0x112c06488f4863b 0x2302200c517120e 0x1c6a20fc8c70192) (w 0x2972214c1cb142e 0x2fb2245c4290a0a 0xc8c5c3449b86d6 0x25c428483d4895f)) (q (w 0x152c34388e70756 0x25c413c8d1c8757 0x13ce7e4874e87ab 0x1d343e0850f1b45) (w 0x34ba2bdc74f146a 0x14ec6a645d181de 0x250c5cc8a548bb3 0x176e03c8ddb020e))) (q (q (w 0x2a022f0c0c9124d 0x18360c885531382 0x2307cd790001 0xd744e1464b86e2) (w 0x1ef234ac2cb064a 0x36a22c3c5870c9a 0x2852360c2d10206 0x1b040058009020a)) (q (w 0x1bee06489128d83 0x6244224717908a 0x1d2e06488f68e37 0x177406487551089) (w 0x1dde2458a728e9f 0x1fec1968ea1108a 0x23dc2668f0f15b6 0x177401e89130e9e)))))) (q (q (q (q (q (w 0x34dc12e87e48e9f 0x20247dc80030d0e 0x287440b876d0f2a 0xa3c23a83ad065a) (w 0x245c46d85b7000e 0x2112147c2110396 0x177475087bd970e 0x23dc1ee849d065a)) (q (w 0x1d3c4828913051e 0x2312147c211007a 0x2112147c28f16c6 0x256c47b8c8f14ee) (w 0x3c7c24e832d0bba 0x7b400281408e9f 0x390448287bd020e 0x1774335832d0e9e))) (q (q (w 0x127401e891310e2 0x1d3e14788971e3e 0x225c3a78cc91189 0x30c80a428f851e) (w 0x18c41338a251426 0x1d3e7f48e5d05a2 0xf1c4058a790965 0x24141698c410aba)) (q (w 0x1441d180c30242 0x41c4c9874f046a 0x21c410380311fd2 0x1a046db87fb05a2) (w 0x313436688c50cd6 0x2c441347bd8bba 0x15c511857d0c5e 0x21141b1820d00a2)))) (q (q (q (w 0x30c09b87eb202a 0x21c401e8da901a2 0x2314335868105a2 0x225c2ee8c4d0d9a) (w 0x4de14780010f7a 0x30a476884750281 0x82c6a08905024a 0x2c0048bab067a)) (q (w 0x23144388107026e 0x177462687fb0d9a 0x49614780011b6e 0x30b460580ff1979) (w 0x3f4209bc2d10cd6 0x36a406187eb202a 0xcf2061c2d110e2 0x30c5d5826717da))) (q (q (w 0x1ef409b81250c62 0x41688c4d0d9a 0xf43358871051e 0x107c41d40c38bba) (w 0x4de1b18374824b 0x2232147c0c90fc1 0x2e74061441f824a 0x1ef60c48e728187)) (q (w 0x16262c48ff90b15 0x2ac23ecc5410f79 0x287a3efc7fd0f7e 0x125a3f6c4750a96) (w 0x15ae1d680dd0ad6 0x230a220c6250881 0x1b567cf80dd0daa 0x22544838e1704a5))))) (q (q (q (q (w 0x1bcc4c589c91a72 0x295c40187f70ffa 0x2b723f8c32d0a1e 0x3dd43fdca6b116e) (w 0x1e40cb83570702 0xeb40e585869037 0x1b9447f87e48b0f 0x3644aa898b137a)) (q (w 0x33f439587290e62 0xe340e5887518fa 0x1f9603c854b0716 0x1d7c3dc840d1035) (w 0x1c443898a171696 0x25f241cc70b0e1e 0x216603c8b071b72 0x1bba3efc7df0d45))) (q (q (w 0x62c68c8ded07aa 0x152c0e58079021e 0x37d21eac6871196 0xf6451148619bc6) (w 0x17443d0486b8c46 0xf5457045d190c2 0x256c46186c10002 0x1afc46885dd0cd6)) (q (w 0x1e410880c3024e 0xf46d886cd118e 0x4553837087ab 0xf433583d5083e) (w 0x1b3406185690bba 0xf5610881271b62 0x3c6a20fc2870f2d 0x8c47a685d31ac2)))) (q (q (q (w 0x207425982c3078e 0x1eb44058d7314f2 0x41c466854b1296 0x3904461835905fa) (w 0xf4335895b019a 0x1afc468885d0bba 0xf5444684b50186 0x3b62066cdb10d9a)) (q (w 0xbf606185690bba 0xf7c3188f4d073d 0x30c2ee885b11aa 0x3d321efcda51b62) (w 0x12f45d48a250c62 0x19947438e9b0dae 0x33417e8da507be 0x17741ea888d096a))) (q (q (w 0x49c6d886cd10ba 0x2bc418686a2819b 0x262c400894b1a72 0x2bcc3018787146a) (w 0x1fb423a84570446 0x88e28786870a96 0x50411187551185 0x2344066883b1da2)) (q (w 0x177401e85b7118e 0x36c436686bf0186 0xc362ee8754819b 0x1a1c18183590399) (w 0x18643f841cd8a1e 0xb4442d878f0002 0x3342ee803d0cca 0x312405743d58186))))))) (q (q (q (q (q (q (w 0x317c6168a9b0276 0x418480bf104a 0x1864311862f0fe2 0x143c6d886cd007a) (w 0xc3410388950186 0x2be2ee866b0d02 0x2fe62f833d05e5 0x2fc000832d0fbd)) (q (w 0x1774057885b0b1a 0x36c436682510a1e 0x82c1d681e90186 0x7341868207112a) (w 0x30c34380cd0cd6 0xc34483830d07aa 0x123417e40af807a 0x7367cf864a817f))) (q (q (w 0x1ff417289c91c2d 0xcb40e586a30af6 0x2ce217ec50f0002 0x2bcc6f4864d01a2) (w 0x1a8c3fe89c90f7e 0xbf416882990fea 0x30c287803d039a 0x370c17942fd875a)) (q (w 0xb4414c8d4b0646 0xbf441b8b2f032e 0x1a1c0668db10d9a 0x264a17ec0c30a1e) (w 0xc474382990746 0x81c6d285dd05a2 0x334061876f0533 0x22640e688468613)))) (q (q (q (w 0x2bc05f830905fa 0x2be01e80c3019a 0x1cac3b6885710b1 0x206a05fc1cb0e16) (w 0x1bb457389bd0eba 0x382441c88590e62 0x2fc50b8955081a 0x72c59980d301b2)) (q (w 0x2fe1968079032e 0x33401e83710edd 0x256c44941cd8186 0x73605785dd039a) (w 0x17740e6895b0f25 0x2fc32541cd815e 0x7344838843112a 0x334061803d0b6e))) (q (q (w 0x10c16940bf85f6 0x8d40288ba901e2 0x1a0443681f70e9e 0x40188fe90532) (w 0x30c2ee803d0cd6 0x30c16382071b62 0x502018c0af019a 0x2bc01880bf1da2)) (q (w 0x3244ad89028063 0x249c2ee83710002 0x24441868851007a 0x10e0618db10d7e) (w 0x2ea44bd829b1e99 0x240c36b8e9b01ba 0x256c6d286650002 0x228c10383df0532))))) (q (q (q (q (w 0x244418688510086 0x1afc2ee80311112 0x3452018c0cd1b62 0x1eb46b9883116ce) (w 0x81c4668e410e12 0x1cec33586790a96 0x1afc2ee80310952 0x1b02021c0c31b62)) (q (w 0x3a8433586cd007a 0xc425484c30086 0x2be6d886bf0bba 0xc941ae8ccf15a9) (w 0x3d643cb87dd0596 0x16343f282a1053a 0x43c5861910b6 0x19ac2db8681015e))) (q (q (w 0xe2c1c6893511e2 0x3340cb803d124e 0x1cec02188a300f2 0x1afc018854b0bba) (w 0x30a021c0c31b62 0x2be0668043058e 0x3aec6b081d90881 0x15a401e84e10d82)) (q (w 0x36c436686bf0186 0x19ac34082d10cf2 0x38cc61640bf8bba 0x1e4c23a82231856) (w 0x16dc0938ed103d2 0x3346d886cd007a 0xb4402180c30062 0x2fc33580af0002)))) (q (q (q (w 0xc425480af0002 0xf6517894a8063 0x2142021c2c71221 0x1ec1d040af858e) (w 0x128205fc14701e6 0x18aa061c4db1862 0x133424f40cd8a86 0x1a244b540f388fe)) (q (w 0x143c10f41478a12 0x23da0f4c845039b 0x26bc3b642998c5a 0x1b0c7c542d3980e) (w 0xc262408e0a85fb 0x2186c0f71125 0x29f46b5437181ea 0xf7e1d6889287ab))) (q (q (w 0x30c2220c00f1ea1 0x12d664181051aea 0x992016c02d120d 0x115c73242658346) (w 0x231426888c2897b 0xcf619e80008a87 0x2bf2220c0150881 0x187c73245d38ec2)) (q (w 0x2b5230fc4570bbb 0x3e7c47a4623864a 0x1f0440183d48c57 0xcb4172874d0de6) (w 0x18b62978c1287ab 0x21ca318c66d1759 0x193c28b83dd0a76 0x2e4c555880f1882)))))) (q (q (q (q (q (w 0x19ae018889b0952 0xe0a132c53304c9 0x68440c8b59169e 0x1b3442a818b159e) (w 0x1ac4451467981ba 0xc8c28285ff0d3a 0x25542fb8497148e 0x1a5a344c0dd1362)) (q (w 0x80c44a46c18632 0x80e2ca88a307ba 0xbf41c185051bbd 0x19e415880011032) (w 0xf7c6b78837069a 0x165410188930a2e 0x80e45188970d9a 0x108422285291f8d))) (q (q (w 0x182c5ca86450c7a 0x80c44c85e310e6 0x80e36688551146 0x2b8217ecd991131) (w 0x2b3c41b81a116b2 0x2be444a83cd1dca 0x1b34018889b10aa 0x19e41994383912e)) (q (w 0x352c4b7883706ce 0xdbc0c2819d1566 0x143c17e83df0d0e 0x80c2a983831126) (w 0x1b3442a8acf112e 0x80c42a8cd48407 0xbf6607849e8407 0xd0c17843338a3e)))) (q (q (q (w 0x19246ae42f183ce 0x6841628e688687 0xe0e60d800086cf 0x3c4a222cb370001) (w 0x40c000451f8202 0x19e650080008207 0x1d3e446832d0205 0x2efc7e385312045)) (q (w 0x1e2e2b18e048edf 0x143c101821f1119 0x1efe449878f9146 0x24f23efc2031da5) (w 0xdfc32882cb04f6 0xb9c12c850915ea 0x285c37489630ebe 0xcb438587090e22))) (q (q (w 0x3b4c46e427b832e 0x28223f2c203111a 0x143c07a8001065a 0x344101888d1146) (w 0x154c01e40f5861a 0x1d3c4468e5706c6 0x228c3c788930406 0x201ec0f5106e)) (q (w 0x144437440f59896 0x228a186c70b04f6 0x1414101888d043e 0x1e3e01e87bf1a9a) (w 0x5d216ac2d50001 0xc444d83cd0fbe 0x16a46d447bf8002 0x196433386818d02))))) (q (q (q (q (w 0x30c25a8997094e 0x30c2061c00109b6 0x196425384b50d02 0x4d2340c4a10cce) (w 0x1f9213dc19704f6 0x1f7e00084750a1e 0x64406185050f7d 0x224c2a68203111a)) (q (w 0x12bc17940c38fbe 0x4061883705a2 0x22341638203111a 0x3e6452f40c38406) (w 0x1e3c06188948f7f 0x2d8201ec8a3007a 0x2eac00040c39362 0xd2e363834a8fbf))) (q (q (w 0x21a7c34f0001 0xbd400041d983b2 0x1f964a3800085eb 0x2179c2f30001) (w 0xbdc00040fd81fa 0xbe617c800085ef 0x207fc0ff0001 0x3a400040ed81da)) (q (w 0x3c6078800081d3 0x207cc0f90001 0x77c0004105820a 0xb46168800083bf) (w 0x20f0c1e10001 0xb740f541e783ce 0x7c616e81f083d7 0x21a9c3530001)))) (q (q (q (w 0x2c9c00047ed944e 0x1fd616e8b2e8fe3 0x240ccac50001 0x2fa4000481b9536) (w 0x215e5a280009073 0x242ccc2d0001 0x2f3c000485b982e 0x21c6640800090c3)) (q (w 0x2441cc550001 0x284c000488b9a7e 0x22966b08000913f 0x2453cae50001) (w 0x2fc400041198232 0x22b675d80009157 0x21a8c3510001 0x362c00048af9982))) (q (q (w 0x22ce66e80009163 0x245acd930001 0x8fc00045ab8b56 0x22de7c08000847f) (w 0x245cccdb0001 0xb747e648cda012 0x23664b0800091ab 0x246ecfe10001)) (q (w 0x35dc00048e19fb6 0x24664fc800091ff 0x2495ca2d0001 0x31cc0004937957e) (w 0xa5e14b8000927b 0x17124a2ca930001 0xb742fa45c585ba 0x27616e809c8beb)))))))) (q (q (q (q (q (q (q (w 0x2314c6290001 0xb744a74225844a 0x386070800085bb 0x22eac5d50001) (w 0xf9c00040c5818a 0x3ee07d800087cf 0x209cc1390001 0x11f400048eb91d6)) (q (w 0x197e32f800088fb 0x24a3cc5f0001 0x1134000446388c6 0xd1e1a38000889b) (w 0x2280c5010001 0xbc400044b5896a 0x6340800085e3 0x1a0624a86511691))) (q (q (w 0x253e480803111f5 0x27c24afc1c305d9 0xa7a4b0cd111486 0x1c484429f81b2) (w 0x11fc17e496b929e 0x136401a42fd8996 0x9ae193826a806b 0x13c4210c42110c9)) (q (w 0x285c4b4831689e3 0x25ce3de884e862f 0x34424bdc6871ed9 0x1a842bf85110a12) (w 0x3bf24c3c6870d46 0x26366068b551c8e 0x1b7c4c9cf0d1669 0x5e24cbc0d90252)))) (q (q (q (w 0x22440a44179800e 0xb14790862f1a5a 0x20bc10682931706 0x171c6fc85cd07c2) (w 0xf1c0c2818f109e 0x2d6c589804b1496 0x5e42c885d7018a 0x19cc44288ed1262)) (q (w 0x88c0bc404b925a 0x15a426f804b124a 0x1112025c48d0952 0x3440bc884f0616) (w 0x3b2c03f882e8447 0x6740a4814f1122 0x1eb46a280d10446 0x24ec3ca89631362))) (q (q (w 0x15a42a684df0096 0x5e423a84a9091a 0x246c4428cd48097 0x316a025c04b0447) (w 0x2194043846b0132 0x53470d80a5098a 0x22140d584d31bfa 0x3e5c1238243090e)) (q (w 0x47c33a88ef05b2 0x6ae08f8d3a8133 0x90c05284211301 0x110c22889808527) (w 0x5dc14983d90992 0x50c0438157012a 0x23bc243811f0cea 0xa4e790814482af))))) (q (q (q (q (w 0x83c0d5834902ae 0xb647cb82431b4a 0x55e08f867511de 0x55c15c80870525) (w 0x23bc16c86751f2e 0x1b1c49c4157823e 0x3b2c3d6898b1296 0x3c840a28085105e)) (q (w 0xd6444281572006 0x246c2a98675060a 0x47c47782d90132 0x72c4d74099833a) (w 0x16cc2b889250f5e 0x5b41e0850504e6 0x13f469582dd02e2 0x20bc264845f031e))) (q (q (w 0x12340a1807b00aa 0x246c2a988a10022 0x1854492414389a6 0x24e44a986af0812) (w 0x141428789b11316 0x3b2c63787af0f5a 0x5ca0abc553031e 0x16c26484fd09e2)) (q (w 0x25405680b71afe 0x3440ab882f18ca 0x19941a48143028a 0xc1c1ac8be70cc2) (w 0x19d458784b70602 0x134c48d8011023e 0x50e4428099176e 0x91c4178c651911)))) (q (q (q (w 0x143c5f5893882db 0x1ebc4d883cb0766 0x63c03b8ecb1516 0x3024068816d08be) (w 0x14c104892d028a 0x154c0a18059041a 0x246c0208675110a 0x2640ce8bb709a6)) (q (w 0x2da0a1c8a1023e 0x55c136882f0c6e 0x28e40688359045e 0xb5c60483e113d2) (w 0x37c450190030cc2 0x1b5c515820503e6 0x2edc269891b0286 0x221404c8011033a))) (q (q (w 0x56204cc11f0cea 0x366c49c4143848e 0xc045308323069a 0x63c0a18be71812) (w 0x36f40a2882f005e 0x2400588851e42 0x19d43f384d31236 0xbe0ce8099023e)) (q (w 0x26650b89b111d1 0x24c4025802f121d 0x12e0e18fa8805f 0xeb44aa8cf5135d) (w 0x1d446308e908287 0x1d643b687af06fa 0x2ba427b41578322 0x1d8c37183d11aae)))))) (q (q (q (q (q (w 0x25c065415980f2 0x36406981590702 0x261a04bc0791666 0x1d5c3ac898b12d2) (w 0x35ac20d86068197 0x1fea0acc32d0d46 0x1ff44008a85137a 0x32d439e87db02b2)) (q (w 0x70c0658f750702 0x1a1c0cb8079012e 0x3f444f4097865a 0x5b6709890e8197) (w 0x24120b9c1cd11e9 0x6ae461816d058e 0x243c0d58f1f1221 0x251c5b889f48357))) (q (q (w 0x21620f9c2d101f2 0x6ac0f988eb16e2 0x243c664890f0cde 0x7ce3e08fd28357) (w 0x10f46368b510e69 0x28f451a89bd0702 0x1f143dd87c30ec2 0x3c742c783ad0cee)) (q (w 0x242c6e28d97120e 0x5b4482812711ae 0x242433781ab112a 0x24140c8890f0062) (w 0xa240da420982da 0x2414104804284e7 0xd4c3f8404382da 0x23d478e80008413)))) (q (q (q (w 0x49c282850f141a 0x243c0d5816d120a 0x5b44828043043e 0x244402188b68003) (w 0xdc417940018002 0x21b4581404386a6 0x5b648780011186 0x11020d5c2d111b1)) (q (w 0x233a149c4830902 0xd047ef42dd8d92 0x155c00f406780ce 0x1c3c3768d56803f) (w 0x2732033c0670dca 0xd064c589630a96 0x132c5df8def1f8d 0x15642af87a287b3))) (q (q (w 0x110614187968843 0x21fa0f3c1e705ed 0x21dc099446b88be 0x131629c8d5e896f) (w 0x137e28f85d91141 0x15a42b281231c35 0x11fc33684df1c6a 0x228426686bf0fe6)) (q (w 0x26340b1876e89e3 0x1fcc69784f1112e 0x11fc35f8f0f0bc6 0x137c00488a1099a) (w 0x225c42a8b7c89bf 0x13c626f88a10f1e 0x1b2c3b08a8d07b1 0x32b44a5874f1022))))) (q (q (q (q (w 0x158c1b185610666 0x80c44684f10a82 0x225c45184cd08fe 0xcce45084df0f1e) (w 0x2254101866b1119 0x20da1ecc8a10666 0x16121ecc3d9033e 0x228426b83d90d96)) (q (w 0x31041b1859e87b3 0xf6629783d889bf 0xccc44a887307b9 0xf6444b803d0a76) (w 0x113c31d43d99142 0x182c43985250886 0x228435f83d90bc6 0xcce199889507ba))) (q (q (w 0xccc01e8bb1112d 0xf444b86cb1142 0x2282199c8a10666 0x1e3c44b43d98406) (w 0x11d449d44f19832 0x228443984f1112a 0x13de199889314f2 0x13dc4058a951145)) (q (w 0x13dc43988a089ef 0xf661ec888c89ef 0x3745a944f789ee 0x226c01888a08a3f) (w 0x70434044f789ee 0x3742d685af074a 0x1ec08e81448a4b 0x18c424283e28aaf)))) (q (q (q (w 0x13c2242c66d09a2 0x116c1f644f190e6 0x13c44504585874e 0x15642af83fa89e3) (w 0x13c42ae88948b3f 0x101c24244f189ee 0x384c45044858062 0x13441ed8d5a89ef)) (q (w 0x30f444a43db8ac6 0x14cc2918fc707b6 0x20dc27885351146 0x228a1edc3331126) (w 0x20dc278853514d2 0x2254199889308ea 0x22ac3bf45b389ee 0x158c26882d11e96))) (q (q (w 0x1fd445083db0b66 0x224c1b784f7106e 0x14d445185050666 0x13c429985231f8e) (w 0xf445043d987b2 0xf6444b8699007b 0x6d4144888c87b7 0xf6444b88a10406)) (q (w 0xa261ed88a30666 0xa2445083530369 0xa2619983db1146 0x2e221eccb2505ed) (w 0xcb43528ec30b2e 0x167a1edc9690a1e 0x2d444d944f184d6 0x65c6b48af309ef))))))) (q (q (q (q (q (q (w 0x35bc35888370a0a 0xf7c447889d06a6 0xf435f83331126 0x226c2c78203111a) (w 0xa2444c88a10062 0x26f451a87bb147a 0x35bc41b45238f86 0x28d466f80dd0a67)) (q (w 0x226c2c7859d0f86 0x224c14488990062 0x184c44545978666 0x16742cb83530a46) (w 0xf435f833307be 0x226c14488990b1e 0xf2291c8a10062 0x32a2104c1c10412))) (q (q (w 0x1f2421e8c6116a2 0x223c34481970f5e 0x22642c783331126 0x1afc34c85330512) (w 0xc444d8203111a 0x65c27b84948b2f 0x26f46b7883701ba 0x1eec3e18a3d146a)) (q (w 0x7440e78597148e 0x223c44e85230412 0x1afc199889307be 0x163c101888d007a) (w 0xc444d82891132 0x1a2429942039142 0x1db44aa8fd30412 0xc435f889b0406)))) (q (q (q (w 0xf7c449803d1142 0x80e14488990666 0x80c44b8e8b1141 0x1b141a986b08407) (w 0x125634e84968413 0x2e1406a80691f61 0x1f3451d849107de 0x1e543cc89b11696)) (q (w 0xf342c7847502f2 0x1c9c3828e3e89ef 0x15542ad825d07f6 0x12b477a8e430d0e) (w 0x384c1e6883709ee 0x5e4447889d07be 0xc444d858f08ea 0x225419988931142))) (q (q (w 0x97614488990406 0x145c12e803d112d 0x286201ec3330406 0x372c48742038a62) (w 0x21940188fc084bb 0xcce1da86e68513 0x24821efc56110c9 0x2f1441c44ad8b7e)) (q (w 0x25544d883ad1106 0x1ab42128ac289ef 0xf72212c52d1af6 0x7cc3c64517810a) (w 0xe020f9cde9075a 0x213a291cfb50dc6 0x2b2c55945318d86 0x14143428187108a))))) (q (q (q (q (w 0xd6429884610d56 0x21142a9836b186a 0x20d45f38615030e 0x255465b84f688c3) (w 0x371c35e44f7875a 0x13dc3d788090ae2 0x1414355803d0d0a 0x353c1a586131b3e)) (q (w 0x213c01888491596 0x20d4420844b0cea 0x211c0c388450aa6 0x2c5c0518f1c8897) (w 0x14c4225884f091a 0xdac1ac8c3508c2 0x28e41a8be706d2 0x212442184ab1089))) (q (q (w 0x213c0188af9063a 0x211c051885106b2 0x112c366884e8897 0x112c6cc884e8897) (w 0x118641a8cd48897 0x2bfc55944ab908a 0x213c2a988350d9a 0x210423088450a1e)) (q (w 0x28c42886870896 0x238401e40a386b2 0x29ac2a885468897 0x14c603b8c1c89ef) (w 0x11bc26887150b11 0x2102299c1a30d96 0x23cc26b893b08ea 0x263c405850514f2)))) (q (q (q (w 0x14cc421855d188e 0xc442488450346 0x14146084533909e 0x26c44b489508b13) (w 0x243c00289008b2f 0x8622cec4d309b2 0xb210cc475065a 0xf477385e31b82)) (q (w 0x167e0b688431e3e 0x210c2f188530c95 0x16ce2cf890502da 0x4d47da8583160d) (w 0x166c3e287130e66 0xc9419586b10bfe 0x1e429d85b30646 0x192c2c784011e4e))) (q (q (w 0x235c48585e3120e 0x65c35f80311212 0x210c108859f120a 0x1b4599440182da) (w 0x1004773406d81b2 0x160e35f85aa8803 0x10042cfcf1f0079 0xd2c35f8c3a8803)) (q (w 0x230c43685a7055e 0x1004461834d0802 0x14ec32b802c8803 0x210c2008f1f007a) (w 0xd0c6ac440182da 0x13602683ee8687 0x324c35c45b380d6 0x47608e82488b7f)))))) (q (q (q (q (q (w 0xf211bc2370079 0x6c443c41e183c2 0x92645a882e8363 0xb4a2e3c11f10b5) (w 0x37dc01e42d3875a 0x181e3c989008b9b 0xf2317c35918cd 0x6c4581407d80fa)) (q (w 0xb4a318c1270062 0x111c05246578396 0x90c15c8b73016e 0xbaa052c07f034e) (w 0x3dc20d3c6a316f2 0xd215cc1cb14ca 0x294402e403581ee 0x111e119803c85d7))) (q (q (w 0xdfc1ae82a10e79 0x19ae7ba8f9b06f2 0x19fa340c6131c1d 0x169c6858be70936) (w 0xc4484467f8696 0x92612488ee8d13 0x1a764408bbb1c55 0x2162352c1910e35)) (q (w 0x407449646ab86e2 0x13640b681270c0e 0x524355867309a6 0xdc40c2836f083a) (w 0x92220ec8b701f6 0x4f47098185031a 0x4f620e811b022e 0x53c08384dd0b39)))) (q (q (q (w 0xdc407d813d028a 0x23da09ec185116e 0x127426d8c2908ea 0x4f40c8891b116e) (w 0x608f8001020e 0x14720a7c1910fd5 0x445a42498322 0x46c08b814f0492)) (q (w 0x2332000c185027a 0xdc448d814f8cde 0x609e80010322 0x62441a413d8d4a) (w 0x210c00281788493 0x181c17988dd0246 0xb4445281070312 0x160008249067a))) (q (q (w 0xbcc32783230a65 0x15a416888dd0c1e 0xa3405a424986c6 0x144453800508de) (w 0x624145824900ae 0x160c28001027a 0x402bc18d1025 0x15a002c189000a)) (q (w 0x31da02bc0010312 0x11bc36580b51b76 0x14c02c82050fe2 0x216c07f88dd067a) (w 0x213c337814f060e 0x6141b782d104a2 0x15c002813d0002 0x184c10440018312))))) (q (q (q (q (w 0x1b1410140058a6a 0x4f62f289b480af 0xe7444286cb1761 0x80e2f188ee829f) (w 0xf02104cd9911dd 0x53c44285e3037e 0x53e0a783c5073a 0x346a0dfc4cd03c9)) (q (w 0x14fc17682cd1fce 0x10340cb877b034e 0x1bcc3ff885d1aae 0x1f143e08dfb0e66) (w 0xf43258cb70396 0xe941c9877d037e 0x13343c0814f0fd6 0x140c34280310f6e))) (q (q (w 0x221433683c508fe 0x22220d3c39d0f56 0x221426681a71e2e 0x69e3d583c5073a) (w 0x69c41a84cf05d5 0x69e1e2839d0f56 0x20d40dfc63111dd 0x9120f2c39d04a2)) (q (w 0x2e3c3b68955196e 0xe741d280310f6e 0x7940d383c50f02 0x194119424991de) (w 0xf42f481bb19e6 0x8ce1ce88850492 0x2d2c00d87b31ae5 0xf3421383ef0586)))) (q (q (q (w 0x79412583a50786 0x1edc124803d0bd2 0x8cc1ce88850062 0x69c0a787eb0a96) (w 0x409431a8eea834f 0x34406e82f483cb 0x6f401881b115ee 0x1e7c2878687073a)) (q (w 0x38ec3d3814f0fd6 0x6f61d18cf3034e 0x16bc1ce81bb03c9 0x33cc1d181a70bc6) (w 0x366404b885c8377 0x53c3f583930efa 0xc43db81b10b2a 0xe8c2f18e3b0f4e))) (q (q (w 0x69c1ce848d19e6 0xe7412281bb007a 0x25e0d385e3037a 0x23ba0a7c6751ce9) (w 0x17a43f74097812e 0x6ee12881a791de 0x6f6363834d0561 0x3dc3f08b191801)) (q (w 0x383420185ff01a2 0x2e343c088330b56 0x61c3f586c7012e 0x6f400d803d10d2) (w 0x6ee12887a70376 0x6f65d285870c95 0x1f840de81a70079 0x1e040dd8179037e))))))))) (q (q (q (q (q (q (q (q (w 0x61c3f58097171a 0x21920d3c7a704a2 0xffc202840b0b06 0xf720ddc7a7034e) (w 0x21940dd8f1f0b8a 0x102c20280970746 0x6ee3d381a707fe 0x1eac47784cd1cdd)) (q (w 0x1e9c0d383a10376 0x26f401141bb812e 0x219426a805c8047 0x1e9c20581bb04d2) (w 0x6f60d3840507fe 0x102c43280c90b3d 0x69c20283ff0f4e 0x6f43f081bb0f3e))) (q (q (w 0x4f609e85c4837b 0x1e020dfcd9f0079 0xe8c432813d037a 0xffc3d3840b012e) (w 0x1faa09ec1a7080a 0x5e427f81bd8c96 0x1afc6b787e10f3e 0x9a43368d9f007a)) (q (w 0x10141ff840b0376 0x4f63d3813d034e 0x5e20d3c017034d 0xc45ff41bb86e6) (w 0x8ce0cd8dbc83cb 0x5e2124c30b02f1 0x6ac2314217842e 0x9461fe86708497)))) (q (q (q (w 0x5e2134c46d06cd 0x684156428d9aa6 0xb365258178855b 0x363a185cd0d1811) (w 0x17bc3e943678cde 0x29600480a486e7 0x251214bc32d052d 0x17c44ce439d812e)) (q (w 0x100e2f78d1087bb 0xe2a20ec0911b9d 0xcb418b438b8a92 0x109e2a58fec862f) (w 0x3272046c50f0119 0x66c05f44638d0e 0x140623f8500817f 0x2664523869b1d25))) (q (q (w 0x3a8c01e80a90b1e 0x12b43cc87cd1696 0x25547e989a50b2a 0x5e423a8ef50f2a) (w 0x17a401e40a9875a 0xace159803c895b 0xf215ac2b50079 0x76c01e42b7856e)) (q (w 0x7660ec803c83b7 0xf2154c2a90079 0xb0401e42bf857e 0x140e2f3803c8583) (w 0xf228ec5e50079 0xb0c01e45338bbe 0xaae155803c8587 0xf2042c0850079))))) (q (q (q (q (w 0x20401e40838106 0x77e0ef803c8103 0xf2115c22b0079 0x81c01e42018402) (w 0x7760ee803c840f 0xf2102c2050079 0x8bc01e42318462 0xf611a803c845f)) (q (w 0x7ba107c211041d 0x8440f541ef8422 0x7c610881f083d7 0x222043c211010d) (w 0xcb418640898422 0x4f609e88ee8423 0x4f430582030b59 0x4f63d380970746))) (q (q (w 0x87a11ac1e10b61 0xe7609e830d873a 0xe743f58e3911dd 0x8243d0439d8406) (w 0x9bc0f54209873a 0x824137c5ad0b62 0x82610180970746 0x1e7a1cec2c10079)) (q (w 0x13240f281070b4a 0x10141d0839f027a 0x16c40e085650cda 0x102c3f0818b11de) (w 0x80c11a8569080a 0x3d0c10483a3012e 0xffc202840b1832 0x80c477875511de)))) (q (q (q (w 0x80e28e85b083cb 0x163c6128a3f0459 0x8d62568c4c8413 0xb44452439f91de) (w 0x1a413d453f8372 0x186c2528b3501a2 0x239c38185050a22 0x14fc034c32d10ea)) (q (w 0x65c10083cd15de 0x1b2c36687eb0f42 0xe4c4ad87ab073e 0x70404b813d0efa) (w 0x101420582890742 0x23bc25681b907fe 0xf34577806884f7 0x22fc3344069832e))) (q (q (w 0x19bc03482d10a7e 0x1edc76287a10f56 0x12b461986cd12b6 0x25c3be83930062) (w 0x70409e86990746 0x101420583ff0742 0x2132034c7eb0372 0xb8c6f4428980d6)) (q (w 0x143c4d889af1d86 0x12b455e42e3875a 0x18c410f87a0873f 0xe84619879f0a1e) (w 0x49c01881b1012e 0x4f4477839f0fd6 0x1e7c1e681ba873f 0x137426d87ab0fd6)))))) (q (q (q (q (q (w 0x1e8401887b709aa 0x23ba1ffc8ef0c62 0xbaa202c3ff1d0e 0x143c3f542eb87fe) (w 0xbac3d58f611c26 0x25c09e82250f3e 0xc40d883a10f6e 0x178c3c0839f024e)) (q (w 0x1e7a112c8ef080a 0x1743d582191866 0xe8404b877d0726 0xffc09380310362) (w 0x18c43d08225027a 0x6c6147805d91de 0x23bc112c5e304dd 0xe8c04b81b10f02))) (q (q (w 0x6e60dc85b08363 0xe8c04b851d03ca 0x12542fb426f8362 0x26c406e83ad148e) (w 0x3b041f9428f92aa 0x8dc3e08065148e 0x37a43b681c10f1a 0x1b341d6828f03e6)) (q (w 0x3e7c28787a10582 0x1743f080dd027a 0x8de01887b7095a 0x1e0411b8e390fd5) (w 0x23bc0d884ad04de 0x8de256895a8363 0x1e82137c1b10f3e 0x72c03c8d7d1bf6)))) (q (q (q (w 0x1fac13782250f02 0x13346ce80d11442 0x1f841d18097027a 0x6c43cf847f00ba) (w 0x103402485f88363 0x72c3968a431ee2 0x6c4477404980f2 0xbae4de855084df)) (q (w 0x88410e8a671721 0x6bc149849e873f 0x25c29781a5107a 0x1a2c71041af8da2) (w 0x390c6718f9d1642 0x2cb42c7876d0f2a 0x10a415c82a1079a 0x178c256878100f2))) (q (q (w 0x1edc32c84730cf6 0xe4c01886cb1442 0xcb413787ab0efa 0x1f840d787a1027a) (w 0x14bc25380d100ba 0x23ba0d7c8ef012e 0x1f820d7c1af09ae 0x1edc1e6805d098e)) (q (w 0x6841c742b98062 0x252c00d8359058a 0x2aac3d6880f1ae6 0x4f42a582b912c6) (w 0x1eac366805d0fc2 0x1fac3d088ef04de 0x18041ea42b9835e 0x2cb41c583fb1f3a))))) (q (q (q (q (w 0xf3403c8aef06ae 0x72c036887500ce 0x8943c08197065a 0xe8c04b877d0726) (w 0x6bc3f5826f0f56 0x4f415c805d0fc2 0xbfa033c0310f6e 0xb0c0fe863f0fee)) (q (w 0x18641fd801b0e4e 0x17f422a845708be 0x80c3c0858f1fe2 0x1444337867d00d2) (w 0x2bbc343854b11ce 0xe4c03384ad079a 0x65c1d180970efa 0xae4196805d0fc2))) (q (q (w 0x1edc09e81af0fd6 0x23bc13787ab0062 0x1e0408780a88037 0x1eac02e87e11b32) (w 0x1edc00d879f04de 0x2d7480640678062 0xeb414783cd0f0e 0x36ec3c08a3b0b1e)) (q (w 0x3e7c3f586cb0cde 0xc43db80670f42 0x1e7c06e813d0726 0x1f8413787ab0036) (w 0x17a00dc8ef00ba 0x1e041d680a917ba 0x6c168866f1b76 0xf34365805d0fc2)))) (q (q (q (w 0x1b2c11a80310f6e 0x13842568e8680cf 0x19c24684a900ba 0x3d84027878080d3) (w 0x1edc02e84e100d2 0x143c24684a90062 0x13e09e80670fd6 0x9ea033c6cb1735)) (q (w 0xc0c12687f1041e 0x19a46b686970d82 0x19bc12283a10816 0xe8c027879f05a2) (w 0x1743f0813d0d32 0x13e00d88ef0062 0x2ef43f5830d0f41 0x6c09e84ad1c72))) (q (q (w 0x23bc02787ab0cda 0x7942f181b880d3 0x1eac47783a3012e 0x3a2c0de4097809e) (w 0x6c02e87e10f56 0x23bc04b8069009e 0xb0c0d18c22809f 0x19d47bf405d8122)) (q (w 0x25e28e863e80d3 0xc442486311191 0xadc1558254827b 0x32a422b89d0835f) (w 0x2b24286832b0c8e 0x205c1ed8c6d1562 0x6a44d88955135e 0x72c1d6891b024e))))))) (q (q (q (q (q (q (w 0x55c2a8835e8373 0x24c40c887af075a 0x2c1c1448ac082af 0xcac2838156837b) (w 0xcac0ab41e5864a 0x18245644157864a 0x55c63a878d0f82 0xcac19683ad03ca)) (q (w 0x55e2c38b970fae 0x55c1fa845b0089 0x1db41d680030ed2 0xcac39581bd1642) (w 0x37c49880d7064a 0xc940de85b30b0e 0x37c06b83ad1262 0x55e3b6872b0b0e))) (q (q (w 0x1cac035804d0439 0x13cc172404d8eda 0x10bc1658a911806 0xfcc1f78d1b08b6) (w 0xc0e583ad1ee2 0x161c06b80df0dc6 0xf5c1fa860880d7 0x15ec3e086771592)) (q (w 0x8ec16582e50e9a 0xdda0f2c1cb075a 0x1d641e581ff0502 0x1b8c68d86d90e42) (w 0xc3b481e5037a 0x72c0268b970fae 0x37c3958157075a 0x6a4498858701ae)))) (q (q (q (w 0x294c57941bd824e 0x32dc3e0878d0e9a 0xfa40de8c03008a 0x1ac2c380030ed2) (w 0x55c1d681cb009a 0x6a4498872b0eda 0x3d9c1724045824e 0x1e443c686f30f82)) (q (w 0x115c5488c030922 0xc02283ed0b0a 0x6a43b68157009a 0x72c1d68931024e) (w 0x1160dc858701be 0x13a035ce5313d9 0x20c03e822b1cfa 0x243c1e6802082af))) (q (q (w 0x6e62b183de8043 0x2db4480847f0775 0x13443c541bd87fa 0x9540aa804e83cb) (w 0x2f5a0fec20b041a 0xc0418383590cca 0x19cc1038f3d020e 0x13a0ffc98b12c6)) (q (w 0x361c3f38bb701ce 0x87608f819d0407 0x89610281230601 0x13a067c155019d) (w 0x556333848306ce 0x1f52115c1df08f9 0xb5c0d7423b877e 0x1a0a122c069007a))))) (q (q (q (q (w 0x140c743424d895a 0x3e40ef82f884df 0x11f40aa8d7084f7 0x13a0aace8701fa) (w 0x206a140d01510de 0x38da01dc1050076 0x11fc33681231c46 0x13a144c6bf0fe6)) (q (w 0x176428c828f8202 0xc14148820e856f 0x83e16c81211b4a 0x3a840fa87c711ed) (w 0x45c16c8157060e 0x19403e80830fd6 0xc448a866f079a 0x7d4256844682af))) (q (q (w 0x7043c38a3d184a 0x52c0688de10812 0x24540548475020e 0x9bc48981570062) (w 0x23dc2568ea08297 0x14ac01e414b8296 0x9520abc301060e 0xb7c462426f8402)) (q (w 0xc448a83cd0c62 0x136c47b847502f2 0x2e14071414b8296 0x13a071ca3d15ce) (w 0x247208dc11b022e 0x41c35384731852 0x32c46684b51ae2 0x136c07e815508fa)))) (q (q (q (w 0x18c44628ee51d42 0x406c0bc42918cde 0x18c4462829111ee 0xa460188915079a) (w 0x37142d782ff1239 0x19bc2c686470bc6 0xae631888c50522 0x3a8448e887b11ed)) (q (w 0x25a415c85e31b8a 0x35c7ad42b98cde 0x186c75083ef11ee 0x16ec2f181f9042a) (w 0x24541e689170b82 0x856148814b0062 0x1cba17fc4110f05 0x1f2441682150c9a))) (q (q (w 0x70415c876d0f2a 0x245412982e51226 0x52e0a582910062 0x85648e8bf50531) (w 0x52c31888c5065a 0x8520a5c4a90522 0x24541e6865105be 0x12a431888c50062)) (q (w 0xc47f189148533 0xa640a582b98e8e 0xb7a0a5c631118a 0x24541e682e70ca2) (w 0x2314196814b0062 0x231415c82910c62 0x52e25482150c62 0x246a10ac1e11035)))))) (q (q (q (q (q (w 0x14cc01e414b8296 0x24c0524291840e 0x2961948efe8127 0x111a14cc41b06e5) (w 0x99c118415782ae 0x18744ea42b98606 0x16f421b42e586c2 0x2f1c35b8995138e)) (q (w 0x166a186c6870b1e 0x180c5088603039e 0x4c0d343578662 0xe419041a7801a) (w 0xc862ff8ebe8073 0x16b471d81b70365 0x360c18c865d035e 0x182c34c81a713da))) (q (q (w 0x158c4bb41a78a3a 0x6ce01f81ea835f 0x6de48185e110a1 0x6400a800f009d) (w 0x3a00acdef001f 0x117400a4019977e 0x9d200ac4cb177e 0xad60ee8095056a)) (q (w 0x6e03e80830035 0x48c1f3407d85b2 0x52c4824319840a 0x75438f87d68297) (w 0x61c428415982b2 0xad630a82b483ab 0x16bc1d2866507b1 0x62c428435f8b6a)))) (q (q (q (w 0xafe15f8bcc86cf 0x6941c782a907d5 0x231c17188d086ef 0x52e0a58844871f) (w 0x1a6103897500d1 0x357a1c9c469001d 0xd3c0f343a38336 0xd3e08f87e483cf)) (q (w 0xbb21ddc3291935 0x218c0e58a5d091e 0xefe4898955065a 0x13a1eac0751219) (w 0x3600b800d0026 0x32e2009c42d001d 0x303c67040178202 0x60405e815287af))) (q (q (w 0x369400d40bd8306 0x54e2998207048a 0x60e363834d19c9 0x2912122c2c30521) (w 0x20a20a7c2c9029e 0x300a1ecc8130192 0x19ac1fd43db8cd6 0xf7e2a2845b0ada)) (q (w 0xfae5e38fd913e1 0x8a165c2cb0c45 0xfb63ad875f0e1a 0xc0412b82d704dd) (w 0xfa40e3426f860a 0x27c438987cb026a 0x1aec22b88111016 0xcac5e38e651462))))) (q (q (q (q (w 0x71e0cb82cb0dfe 0xcac50d801313e1 0xc8c19289a70646 0x214c006878904ee) (w 0xfa633681be8027 0x3f3a1f9c54f0c3d 0x24941d281c10a3a 0x3742fb8a4905da)) (q (w 0xff61bc8759142e 0x1d43dc82a50ba5 0x115c3a084bb0aea 0x3f2c4f8824115ba) (w 0xd8c16583fd0656 0xff606e88ed1262 0x204440787130045 0xfb41be8f590d76))) (q (q (w 0xd8406e8553038e 0x23b439a87e307fa 0x141c28683e91262 0xfa41fe836107e6) (w 0x1a2011c5070a1a 0x18645e3892d0a66 0x27c456e84571cca 0x24c4429832b1f96)) (q (w 0x2f2034c2cb11da 0x28c4408827d0e3a 0x2f611c861d07d6 0x2f20a9c00d02a5) (w 0x300c0e3c7190aa6 0x54c49688ed1262 0xfa41b180690596 0x12f213ec5070a1a)))) (q (q (q (w 0x1a430e827d0a9e 0xfa40a9892d06c6 0x214a034c5070a1a 0x399213ec9311f36) (w 0xb2e2a784570c36 0x1f34406855307d5 0x8f411c861d0b86 0xc13e81fb07a2)) (q (w 0x24b41658c0300d2 0x23b4498836302a6 0xe283850d07d2 0x249430582b51955) (w 0xc4274069801a 0x10f2001c3e90046 0x1ee43e8881119fe 0xe0c880028047))) (q (q (w 0x26c44c589530811 0x3e6c5ec85dc83f7 0x1ea43b288530656 0x31e428d854f08ae) (w 0x1b8211cc8ed1262 0xdf4235832b064a 0x203c3b089bd06f2 0x8f62a28a411022)) (q (w 0x20bc177845f1945 0x1f2c663806884fb 0x204440582770ec2 0x1a64988a41047a) (w 0x1a4c312836d1769 0x6f44a0863f1766 0x21ac432861108da 0x1a44968533040e)))))))) (q (q (q (q (q (q (w 0xb0c1b188530646 0x65c273854504fa 0x2404727884f06de 0x29c30e86e080d3) (w 0x9f4732832b064a 0x24c42a988530c1a 0x393c4278363032e 0x9fc3cb41bd9202)) (q (w 0x39941958325047b 0x154c1b188530c1a 0x8e41fa845b037a 0x213c0cb869900d2) (w 0x141400189011c9e 0x12b4787400387d2 0x6f6163893880d3 0x140c33e42398006))) (q (q (w 0xd641378bd8856b 0x71c4f8426f801a 0xcac19282cb1806 0x1434283885306c6) (w 0x256c48181c78322 0x24bc49a88f1095a 0xc11c82c70062 0xb6c12888648007)) (q (w 0x72c6c88cb68473 0x1d9468d860c84a3 0xfce63c851b08ae 0xfd620b845b150d) (w 0xd8c44384411f41 0x1c740238ec687fb 0x72c39088110e66 0x8f4492824113b2)))) (q (q (q (w 0x13ac1fe8239053a 0xfd41f983f909ce 0x214c1b1832b064a 0x23b449882c70aa6) (w 0x24b403c848d032e 0x105c54340478006 0x148a11ec3f316ae 0x4241f9c7610e26)) (q (w 0x29042df8811021a 0xb2c11e868d09d6 0x65c4298363064a 0xc11ec55300f2) (w 0x123416388ed1262 0x182c2924047808e 0x285c4d885910bae 0x1bdc064870b124a))) (q (q (w 0x11c48080dd032e 0xc49682c71272 0x20443e7873887eb 0x2f1c44389d9053a) (w 0x65c429832b064a 0x23b4498800307fb 0x11c480850d0a0e 0x393c49c404787ea)) (q (w 0x11c42782c71202 0x15a4254804487eb 0x18641518886808b 0xe8c2118f3b105e) (w 0x214c1e081eb0646 0x175c3058fbf007e 0x114492859105c2 0x1414068848d1272))))) (q (q (q (q (w 0x11c42782c70006 0x8a479d404787ea 0xf040f588090846 0x7041d2803f167a) (w 0xb842eb860b1f7e 0xc2c389250b22 0xfd424682c71272 0x71a023c92d008e)) (q (w 0x11c1fa88ed1262 0x71e26a8202808f 0x37d456d85e31bad 0x11fc25f80f3099a) (w 0x4a114c00d0d7e 0x1afc28688e30a0e 0x253c01885051252 0x15a4282892f0452))) (q (q (w 0x8a60238031058e 0xf6a1d1c11f038d 0x1c44389875f0046 0x141c1fe4023832e) (w 0x8f442043c18a1a 0x1dc46b788d311fa 0xf6e28280d11a9a 0x197471d81b30b59)) (q (w 0x262c0a741b39b06 0x48c03083f58f76 0xe940d88de7196e 0x13346fa8c130a82) (w 0x240c23f84bf01e6 0xada1fec00d0cda 0x1c2c77442898512 0xf6c1fe86bf1532)))) (q (q (q (w 0xc16380470452 0xa2442042b78a0a 0xff415b84a91e3a 0x11c1ed85050ad2) (w 0xade1148003058e 0xadc1edce670281 0x214215bc0470a0a 0x8f64788935047a)) (q (w 0x23e2144c4cd0511 0x15a411e828904e6 0xc16380470452 0x178c787423d856e) (w 0x1354733890311f2 0xb1c28282b7047a 0x182c0d9423d808e 0x4d20d9c6bf0bc6))) (q (q (w 0x211c03c81970046 0x6cc7ea892111be 0x141435f87890486 0x23c41e04023801a) (w 0x8e0118851126a 0x2b9c0268b85200d 0x1eec3e18955147a 0x37424781a9196e)) (q (w 0x163c0e582fb0b0e 0x4a011c0230952 0x1afc09381a905f6 0x143428385050952) (w 0x2d3401140138046 0x221c34a901e809b 0x66c41882a310a6 0x249c09381a90746)))))) (q (q (q (q (q (w 0x141c0118013009a 0x11c114823d0a1a 0x2632001c003058e 0x23e439b801502c6) (w 0x15e412840139226 0x37d41d283c301a2 0x11fc07984cd1a9a 0x1afc3c482430366)) (q (w 0x64c09b4023801a 0x3f2c268840f1046 0x8c47e88f71082 0x6cc00981cb04ee) (w 0x3435f87890486 0x8e0ad89148027 0x2b6c023ce3911ed 0x1afc1ed8013095a))) (q (q (w 0xfdc3b280310046 0x4e00185050d32 0x150419687bd1089 0x30643de8846809b) (w 0x1362a0832d009a 0x1bb40d18b291055 0x24543a686cb002a 0x1340e5825105da)) (q (w 0x3cc6a683a501a2 0x341968031097e 0x1bb43ae8e30809b 0x208c15180730442) (w 0x72c242800f04ca 0x13440f286cb11f2 0x13447b88411832 0x1e942428392809b)))) (q (q (q (w 0x399c47b81e50d96 0x12b411b804682b7 0x13624e815b009a 0x4e00185050026) (w 0x6fc0adc1b30df5 0x1afc3c482430cda 0x35bc4224221801a 0x1c2a110c6bf0442)) (q (w 0x4ae06e812b13a6 0x211c40981cb026d 0xf8c32a81070256 0x10ac1d283c50012) (w 0x162c547818502ce 0x99435483230f4a 0x3c3088a1b08d2 0x13440f2831f00d2))) (q (q (w 0x123435f82211832 0xc009812b8062 0x2da417441378a0a 0x4410741678a3e) (w 0x562008c66d0062 0xac3724159875e 0x4242748a171492 0xcfc2af8759021a)) (q (w 0x1b741b187bd1cae 0x236c24e832d0d4a 0x4c09b884511aa 0x285c1df402b8006) (w 0xcb46808759169a 0xe8c0cd88270062 0x8862568754841f 0x4dc24e802b041e))))) (w 0x9c0130006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4362502177),(1,968327252440260661),(2,139103321825332),(3,16979255381),(6,163),(7,14631420108),(8,136903627268137),(9,9187487473227629338677),(10,1153045214095122592),(11,1031445275377049733),(12,77379554472072916932067488),(13,689131016530862120),(15,846835615589746799793427546137),(16,12618689956779578343449),(17,139103656788064),(18,1207024627612819469),(22,8412679184485817065497),(23,1116998820728315957),(24,2040039),(26,123709353640089),(28,5091471663012079791462392561565829),(29,1121514519010517044),(30,1044931881714384936),(33,139100167544884),(34,5030569942167646258115477665914921),(35,9187523502032634511444),(36,284382280405248760023126927619183969521406245439946756),(37,10920963413135516311560),(38,623997043549638388349567246389),(39,9798992004),(43,139103322087612),(46,1013389639879270440),(47,31133566412668950641164313),(48,9076770979996205637767),(49,609136323133350497794323972231),(51,136905708282069),(52,1139547609419669544),(53,1139536614571606080),(54,18135842833758628912242693),(56,116562259910788),(62,806228455133192232),(64,79723788017704),(65,84121834528808),(66,84122371432488),(67,648593671881523241),(68,684622468900487209),(70,309517049787042104611669819408),(71,4058720597063177322528),(73,869289846107152517),(75,8781713154505847472168),(76,15384998935372755279892),(78,1139537709519003701),(81,106115691118616),(82,1387177408666705940),(84,463926292795531286),(87,9297843613623650787352),(88,7674638250120938897544),(94,25760148437664641482353572224914589721327816794144),(95,534853873785703163543575216273),(96,37783433354953239219109968),(97,1878054376632369229),(98,15504023604),(99,29319919527894322736472084),(100,454910295165706265),(101,117110606078004),(102,1540284404982276118),(103,945858736152543379),(112,1031430430359044148),(113,39191117924977128888759262103888079043145555296260),(114,71939794175233697900789892),(116,84122639949876),(118,10000425012),(120,117107988783156),(121,1121517267924459716),(122,136901949571124),(124,84122639835188),(125,138548733771828),(126,117108257234996),(127,10000310324),(129,14295408692),(130,117107988668468),(140,968358592548855860),(141,10268893316),(142,7969961830873352577159),(146,68916594002295811442384937),(149,626472923628209148899432603701),(152,563017030140862529),(155,9335174015807990014005),(156,1139528917520515124),(158,136896043286552),(159,3800466178930859606048),(160,136903425990740),(161,15385147562958229315620),(163,4612122919274396909628),(165,123159664394264),(167,14094280837503514296371),(169,1040449721690660904),(170,9187451443335125827636),(171,9076843010648181899304),(172,517249969381962189120424003314306714501157),(173,42041886241352908612559982559467216921),(174,262470492037476332790977060868),(176,131407076270254),(179,25692072013785569656250385),(181,972894628239057032),(182,14362550358),(185,7896161295394677637185),(186,29319919527919614054105110),(188,8322211925),(193,139101174481041),(195,16980385985),(204,1720443783642538031),(211,77380587539285588705968168),(212,548888),(213,12953264180),(214,42540427780243015090040092231427325960),(215,9445746396616225120463),(216,9187446902900583858229),(217,76473745600619275146928169),(218,1139547610292060348),(219,76170739305865941770215465),(220,1117016417613045964),(221,436896998315573313),(222,1135043452049301557),(223,139104933036072),(226,309514328670750137589407219717),(227,1121514515453911190),(230,68725986992193),(233,67076719607873),(234,1013416029232005144),(235,10773389486384832880644),(236,95118829191208),(237,95118829854760),(238,125905692565544),(239,90718635196456),(240,125905154768936),(241,114860939934234693262360653),(242,1121520017039089871),(243,1031422182813761588),(244,8264825960890420961304),(245,774709854475821097),(246,1121531562716471449),(247,1026915284114505769),(248,1026911433608568873),(249,3800484193329771479060),(251,1121521665903853652),(253,126045754160345220668440596),(254,8523170473009814397060),(255,1860113646005968936),(256,11745419304),(257,972895727750684822),(258,11208286248),(259,15503515688),(260,3800484190580992426020),(264,382498151756759435198178190410558245904404),(266,125904013918248),(267,436896998315261972),(268,37782842964560689389641781),(270,118761685786777),(271,68725987049537),(272,136903627317288),(273,16644579424),(274,118210251776040),(275,309518561313305554164122075180),(277,959350842195345448),(278,1603336999258464292),(279,792724804889280552),(280,1044931881714614312),(281,84122707042437),(282,17181909032),(283,136903627808808),(284,9150625517982573060309),(285,8449581681490282053765),(287,125904350126132),(288,1769972931565568044),(290,127003324907560),(292,12544222867120810532889),(293,950343644082241588),(294,140754200231976),(295,1724939137335443543),(297,11363649245956354228265),(298,102266259734690),(300,96725429056282854917668884),(302,12618689956779578343446),(306,1153045214162165905),(307,105016045478050),(308,112712895045768),(309,15089999660526313381934),(311,122110584254760034329157672),(312,3579082729298825060374),(313,76473745600614872067350581),(317,846760851511083048),(318,5030582340310521598293271306829849),(320,609131789255725601508948066436),(324,1139547609956540629),(325,136349642924065),(326,12986944728738264948768),(327,117107988775046),(328,127005405282344),(329,117112150016204),(330,12101501008251732697113),(331,6567730009708702474301),(332,4021840619162602684460),(335,11363433067675876794373),(340,106114751782952),(341,11879702568),(342,140750441693329),(344,140750441906321),(345,106114751766568),(346,1153058410315161640),(348,609136623999615735608856821800),(350,102266460979345),(351,869299194304798760),(352,12953460776),(353,11879456808),(355,68725986828341),(357,463924093235216416),(358,53332153114649),(359,32038858743756181790359570),(360,1466420),(361,30528956027997584028368913),(362,12013690932),(365,127008962699471),(366,136353736556596),(367,562997787680620609),(368,139103724937380),(369,15385147562959034818613),(370,1720443784045010991),(373,235851754364960),(375,136349105725449),(376,1031430429486719028),(377,103366039601204),(378,97867541938228),(379,846774597487591476),(380,103365100077108),(381,876630),(382,69219305198682468769243342),(383,262472305868950137101928120336),(384,12752044182),(388,120411020501140),(389,1107991622883573910),(390,520010942143569022035702651878717310582828),(392,1135025313731870844),(394,37222724627149875427565001732151123993),(395,15385147566805177770004),(396,118206560108584),(398,136904298897601),(400,139102986444909),(409,9335169517714041733273),(410,37480611392548597437677612),(411,680079281082277896),(413,15238055567002373464151),(414,103915527094324),(416,1860047125753815062),(417,33249039131141550169653268),(418,12953559092),(419,139102986444852),(421,139102986444973),(423,1108003718585065524),(424,1153060607593127988),(425,16980090932),(427,4612235513113841410093),(429,309517049934616048954136403993),(431,6896603643066257636832965005320244),(434,25636356155),(435,1134990677303369761),(440,10268876852),(441,4021840609816753848364),(442,19647332235241384120156177),(443,9445746381771072880680),(445,8302034751048126169233),(448,122113314174702018944639008),(449,959382182504931380),(450,1153058409375604951),(453,436896997912608776),(454,423386195876323335),(455,1032518163503222912975905488949),(456,549486988999794713),(460,14648255077280829849604),(462,1044941227563221032),(463,4237626198995285220979918140378386581743075336),(464,950348591616016516),(465,136903627374745),(469,1393940871415209480192124480342539648981270536),(473,102762605791365006471888902),(474,1139534415078359193),(475,11953940565911115702276),(477,1711436584052023349),(478,1031444175261311109),(481,125358017388676),(487,124825354434387697194942468),(489,15436669071),(490,163422896224259110650868023305),(491,69219120722232883017269396),(492,68914380176797349804580880),(494,33551455035463848864268334),(495,53171270007003704591520698593307959337),(496,106115557081250),(499,118208641286196),(500,139104932782120),(501,63472786989191781178536261776373661740),(502,11843287130214052151321),(504,262470492037476332793527484460),(505,71946615370704290883761966548881915910),(506,13171943633818036715571),(509,15053020595190753755202),(512,139104932773974),(513,32946918338680239438708780),(518,1387177408666705956),(519,77380587521266242058068052),(521,435607954788799593032101071948848629547033),(522,1711436586065436741),(524,37783433323410446352719904),(526,66801010715975157009154181),(527,4095636594410694066220),(528,32040076422542922892279874),(530,77380587534781988810170556),(531,129661205300309603727384597),(532,1032508491654038715962998825001),(536,13209409044479287631951),(540,1724914394565255200),(541,463924093771915289),(543,1035947775090065607),(546,12953223220),(547,1044926384022028328),(548,1445708812538994720),(549,125906698272808),(550,9298118361792853803060),(560,123708011380760),(561,14094753692918695297071),(562,549490835948273696),(565,1585320401457127441),(568,31133049971380634846961686),(574,117108995465268),(578,136904298946775),(580,120406590783635),(581,1032507282617142320124358205481),(588,348491185592990003398932198676129231609876),(589,127006546477231),(590,138555176222816),(593,309516143387879349162099589144),(597,106113073414168),(598,16712015912),(599,851249054888763417),(600,188022327492615),(602,990910679572586548),(603,119996218070688392208777220),(605,29319919473846178935898120),(607,9187478468785342161058),(608,77380329316384405496135855),(609,138552828133500),(610,7859236316688711581841),(611,1540284404713701401),(623,562997786539687968),(625,228704928890905),(628,15053034108739421585474),(630,1531276106215890964),(631,129661795582611912733114394),(632,309517049860788540262652026926),(634,37783433354935644885319712),(635,58488567378209362450399145763029745696),(636,5699991000398908616757949638287385),(637,138555311251642),(638,122608030015634),(639,139104932864215),(640,7859263318494461083700),(641,136904835899432),(651,76472970765273749857050711),(654,15638241320),(655,10330559522983360274449),(656,105562780213273),(657,435607954788752551007933974169184330989574),(664,2398355975301677449233),(665,15638257704),(667,1153045214564941969),(673,9187455935386055524416),(675,2150175607069564678944540112306220),(683,7932820611758059298951),(693,3726679202636423929881),(695,563009333357953084),(702,2398355975300804935697),(703,1720442134777831503),(707,454910295165706260),(708,995364242964619324),(713,15436906723),(715,15385147566806989971524),(716,3579082728198776291348),(719,16980582440),(723,1139531664957227170),(725,140754468642868),(735,4501428926437111578646),(739,1108003717578432564),(740,990911778010693765),(741,1121515068698820672),(742,1121531562515169320),(743,1878122549037973564),(744,564565947767651439914035232832),(746,1031441424602669108),(749,4990007617582793082260203461935129),(757,210022761750653),(758,3579082729298287919126),(762,968332750266736665),(763,15385039467769401614361),(765,68916889258320926755881092),(766,563010433473847383),(774,53331683188784),(779,115759259378045464332656664),(784,1648378493358686254),(788,75264044945690457300566068),(789,529902414494705247877689942041),(790,123709555384467),(791,7047219239443092963360),(792,16711688345),(793,15385134050510213914643),(796,228706807898177),(800,209461327659033),(805,8412152194057900466201),(809,1927607717301207090),(811,30528956027997584833716241),(815,138546787024920),(817,188022595969046),(827,13134545706773861802025),(828,123709488275508),(831,5192923330552388684838261369487522),(832,1153060609606557869),(836,136903559790678),(840,12751806599),(846,8301764500431706292308),(868,14295769140),(874,529896369865665727575628357657),(877,4612122915425703395350),(878,563009331411722265),(879,1787965337157812228),(881,1823994134176776196),(882,1842008532686258180),(883,139104865665236),(884,15385147558008749203476),(885,63475689939775532546818195),(886,3481897),(887,30527332484809677464608790),(888,14352044320389790793794),(889,3547445),(890,562997786539630617),(891,1261030437799796756),(896,3547409),(899,1481734860644581396),(902,3449113),(904,3514649),(905,3547417),(907,68917036543978810460512297),(908,3350811),(910,3547423),(911,3252517),(913,391851654850617369),(914,463918594737381401),(918,10920927384338228887577),(921,3547433),(922,14942340130748496445506),(923,1139534415213011092),(924,1783483730447679532),(925,1135044010865295384),(926,1842030525603495980),(929,3350833),(930,1878068121400131634),(932,1121523865665331393),(933,67707667772822829113090073),(937,9298267022916855414939),(944,3547457),(952,1157562007659970644),(953,1540284404713824326),(955,4381527874628154781596729028714521),(956,115464959982556156892053566),(961,262472305868950137102397882384),(962,29319919473864321951539220),(964,1153060607593136290),(969,136903425425432),(971,4095636594410358423596),(973,122060220833945),(986,4612172442924828983328),(991,31133308234811464514764832),(992,3481957),(997,3449191),(1004,8227540623839144910868),(1007,12617556020),(1010,135252682129460),(1012,1860053722890649650),(1014,16979755060),(1016,12617809972),(1020,29319919505397767626555414),(1026,3137845),(1027,864775251229179968),(1034,16980222145),(1036,16979632180),(1037,11007066164),(1039,32040297616812779986280454),(1040,51177428023221085793878941840464576518),(1046,188023401308247),(1055,51177427936563469212387987541813526534),(1065,53330676514869),(1067,97868145918004),(1068,1107991071516950580),(1069,135251675496500),(1071,77380587552798587014054061),(1072,7969795168547397214260),(1074,136354073264332),(1075,968378385436033159),(1079,972895731307823239),(1080,1139529467276443700),(1083,1787965337627713540),(1086,1878069770868924493),(1089,126037453125510951858634804),(1091,60479649620016),(1096,136349710737540),(1106,959364588843057204),(1107,136901949448244),(1108,139104932782233),(1109,125906027847732),(1110,14295531572),(1111,139103590686772),(1112,140754468692020),(1113,9187523500929902125108),(1115,16979796020),(1116,1139534411789926452),(1117,1139536064413335652),(1126,135249997758516),(1130,8264825944947502260245),(1138,2398355975300804952081),(1139,4612122918174616682528),(1143,136349240836228),(1145,9187491979584290947217),(1151,783716505988833332),(1164,12617670708),(1169,46525129998359798723265975957856714777),(1173,16980287540),(1177,9335065932173967360145),(1179,16979746868),(1181,1540287703718486098),(1182,1153060607593242676),(1183,1139548160517644476),(1185,29319919473851127208026134),(1188,1040437628338716822),(1189,210015110283326),(1190,1540282755446382614),(1191,14227914836),(1194,3416421),(1195,28412966809682178847457300),(1196,28412966809682178847457288),(1197,136904768676053),(1198,227056533880894),(1199,11363464594522804396052),(1200,3300658670108606308273438456317853041797963801),(1201,3383639),(1202,2810185),(1203,3800452665382459850760),(1204,3416445),(1205,1139537163924963430),(1206,37783433305410893599178784),(1207,37783433354953239219109920),(1208,37783433323428041827393568),(1209,74959009049679519663169556),(1210,1071984270166614182),(1212,8117549265121833009292),(1213,945823972746265076228533207084),(1214,6003845802397697481859374094794756),(1215,1540282755446104086),(1217,1130524467246309524),(1218,633901773380059439514133176481),(1220,11363757328498919055401),(1221,3383679),(1222,1139534415213011132),(1224,436896997979660308),(1225,8032705744873831707122461506551840),(1227,32154218092820564943392167222132992806042644660230),(1232,3137889),(1233,1724931989905735712),(1237,1715904446934171668),(1240,3416405),(1245,1139547607807819828),(1246,3514721),(1247,436896997912608790),(1251,210015110414430),(1255,29319845709414273399390228),(1256,67076719509569),(1257,15384967400829514850329),(1261,1860043277261791270),(1262,562997786539589664),(1263,4501500985682430394400),(1264,1715931938080702534),(1265,15385147558010427047996),(1269,1116976830227316788),(1271,1153060608666992819),(1272,262470492037476332793191841836),(1273,968382232652865668),(1275,17181909208),(1278,135251876823103),(1285,1585320400987488321),(1287,1139529467276443796),(1291,3416373),(1296,1121520016569286852),(1300,1010196854899879905402200621122),(1304,4058707070319363227680),(1305,15089828501747556081668),(1307,9297843613625530097688),(1309,1531279404482338836),(1310,3383655),(1312,210013231210558),(1314,210013029646387),(1315,1603340847884836949),(1316,15384967400829514850324),(1317,563003285574426649),(1318,131407076188334),(1322,2951794321361308139528),(1323,208915598639164),(1324,118207835963539),(1325,1139537714687484116),(1329,4612100385331395133472),(1332,562997787680579609),(1334,6896281736338326593711902633959430),(1336,1261055728781828116),(1340,3449175),(1341,3137879),(1343,1445673074249859080),(1344,175928370536496),(1346,3449161),(1347,3579091732649654616072),(1348,3579082725450534092808),(1349,3579091732649788833800),(1355,3449129),(1358,3579082729299831734292),(1359,1711498158918287420),(1360,1153060605781328048),(1362,1265564827444174880),(1364,175926223011872),(1365,3514711),(1366,193520556703769),(1367,139100905914530),(1368,13134536697924198768681),(1369,4501442454832206561312),(1370,1477224662806241285),(1372,139103322226833),(1383,140750441693344),(1384,1026926273861558336),(1387,37783433305411993916112928),(1389,1153058409375523029),(1392,436896997308571656),(1393,232759023736076107084845989908),(1397,269902968640626434002379194434),(1398,1477224662940590105),(1399,4612122917624860950560),(1400,210015110283311),(1404,140754200223957),(1405,136902150996128),(1408,436899744141484052),(1410,193520556802080),(1412,972861642219069461),(1414,1711498158918287452),(1416,4612100396326712680473),(1423,124834209303897439979888710),(1424,2150190453584585897409895756611588),(1425,1261083214357930004),(1428,1333101226581327889),(1429,990895282383364229),(1433,18135842811238431282331656),(1434,14610298737421724516418),(1439,1121531562515169473),(1444,11363577184513824161817),(1445,3481929),(1446,136904567349401),(1451,307041169708493863709477290050),(1453,127558852821167),(1454,124825391345890243123552265),(1455,27808430103891370167140360),(1458,10330415389651463372805),(1460,2629913),(1466,250079908047615781915729231880),(1467,1153060608667197628),(1471,1261030437799796758),(1472,1035946126090641542),(1476,15385147558008749203492),(1479,12101528030948404568089),(1481,188023401275417),(1485,1153058410315129045),(1487,126457864577158),(1489,117657945956485),(1497,136353871487108),(1500,102767107247278954608328724),(1501,123709353918617),(1504,9335083933376794034340),(1509,4575283464424686755886),(1512,1153027619291414688),(1513,2924825),(1516,1819512527936544812),(1517,136904768757976),(1523,106115691282594),(1525,139101174251680),(1527,14942245541958624911366),(1529,9076811516241478590614),(1531,1441187619047546897),(1532,13208332681418425835527),(1533,8117414164280642846865),(1537,123314344747336099095494722),(1538,127008962699399),(1539,1477234008655208465),(1545,120960776315027),(1546,135255970693295),(1548,136904567431383),(1551,3468379745757778149401),(1552,37782400143611083771740192),(1557,680112269048823873),(1563,74962477686172243348209766),(1565,9445602263833278513314),(1566,562997787881906201),(1567,7674714813513627435144),(1568,210015110225985),(1569,77380587570812985120424005),(1571,210015110225982),(1574,17181909224),(1575,562997786539532305),(1576,4501428928088392564768),(1587,4612122919274463871008),(1588,436899197338763296),(1592,63472786966907651102848931733105393708),(1596,307041169708493863709275947074),(1598,1333091880732491801),(1599,1333156202632519705),(1603,12101519022650443505689),(1605,25636380731),(1606,119996218156275477900427289),(1608,3137817),(1610,12987070831176964505632),(1615,1261061223655587857),(1616,210013029539887),(1618,58488547103227399366536449884420407328),(1619,193520556802073),(1621,9335115471767049961634),(1623,1153060609606721729),(1625,1783493629475127345),(1626,1441220604597854240),(1627,13134545706772720951337),(1633,1711436584052072507),(1634,2535563671855448907461402672087084),(1637,1603340847884836932),(1639,14499438108649850052614),(1642,15101075618),(1643,25636462686),(1644,2951785314162053398536),(1648,990910129817288852),(1649,1477236207812550661),(1654,8707908152267560771760),(1662,14508622630536774728974344),(1668,14094960856854770204750),(1671,262472608284849956897687650308),(1675,1589788262325731336),(1676,14508622630536774728990728),(1677,14905446628855839596585),(1681,1153027620096835759),(1682,19647332181198188725927944),(1683,208919893876828),(1684,1153027619290603581),(1685,15034212557),(1686,7674638256168252850309),(1687,8412688192243149996164),(1689,74355948470745069173588055),(1690,1607802660835196936),(1692,1720443784515035223),(1694,193520556802127),(1697,1445738495661514760),(1699,1585335794821341216),(1700,563000535318757408),(1701,563003285909766176),(1702,1121517267924459668),(1703,106115355779234),(1704,125358352932996),(1705,12987070831177568526368),(1707,10920936384940078211079),(1710,4501501003276764282912),(1713,130307430326404),(1715,3579091727149680435208),(1717,14020088513050138124341),(1718,138555311210687),(1720,8597155632980245651604),(1721,1585320401456799761),(1727,7637821338010592051336),(1728,136905708314817),(1730,995364242964594748),(1732,31133418946813199999303688),(1734,29319919527919614859411478),(1740,16711983297),(1744,66796730625444760787353622),(1746,14429765779),(1747,1603336999258103813),(1749,990912328840544404),(1750,16712007873),(1751,6493974569610265034833),(1754,3800484194429753286741),(1757,140754200477925),(1760,139104932864213),(1762,139104933036261),(1766,50033618067481),(1768,5192923327529483695823358783897632),(1776,3800484189481279455252),(1779,31133566403653505653219348),(1780,1531279404817883156),(1781,1603340847884836900),(1782,4612122917624860639254),(1785,233650919079944),(1786,990910679573217413),(1789,16711876801),(1793,1008921229388414992),(1800,123160269398222),(1801,16711950489),(1804,8117526774611486359576),(1805,9076770979996205965462),(1816,175926222913561),(1820,136904768757975),(1829,188022998622275),(1830,1139529467276443801),(1831,139102651064473),(1832,1153060607593439420),(1833,17249050688),(1835,175926223011865),(1842,4058720597062372016160),(1843,1121517267924459673),(1845,923334691372802184),(1854,135251071516819),(1857,30527332525343723378384916),(1859,16712007896),(1861,16711950551),(1862,1139536614907412668),(1872,136904768659609),(1874,9445854497302006997205),(1876,1585320401323090000),(1877,136904567333017),(1878,4612172460519766794272),(1886,4612181467719021535264),(1887,139104060408001),(1888,1153049059767722065),(1892,14020088513049064284205),(1893,193520556818449),(1894,8117526762517664243845),(1899,3800484194429417340950),(1901,1153058409375604949),(1904,67405252188283597323616392),(1906,140754200207513),(1911,1153058409375506585),(1915,15385147574503101579341),(1920,14020088513049064382509),(1924,1022438075987951764),(1926,1585320401457225760),(1927,1139547610493419735),(1932,119311306506264),(1934,1121515609998917656),(1941,1121523860765638680),(1943,14130669886753909030948),(1948,8117549280517546090629),(1949,1071984268623061157),(1951,77380587498735597725696160),(1952,28412671639275495575904288),(1954,262470492037476332790507159556),(1959,9445872513349582594261),(1963,139104060399804),(1968,3800484193329906098217),(1972,1139516819469705361),(1978,1441187618040913952),(1980,140754200305817),(1985,7748182557097831983063236356874284),(1986,869299194305052825),(1987,1603411766384828452),(1993,16712007905),(1994,210023566458974),(1995,1107991623152009366),(1996,1860043277261791294),(1998,2150190453584401461496005454520324),(1999,4612122914324849532953),(2005,1918569482702643314692),(2007,210013029638203),(2008,119688268305299409180672066),(2009,1139536064882180192),(2015,129757876101316),(2021,14905446628856040955950),(2025,1603338098971279396),(2026,8412399899736201928725),(2027,1153027620231053345),(2031,15089733919008555704326),(2033,227056064061505),(2034,2150158273491163044391430960373764),(2037,19647332235236435579535368),(2040,17115798362060730315556572929991114777),(2041,15089819494548301324294),(2053,1117012568047149199),(2058,9076694398458353827972),(2060,108202661326193491427246103),(2064,188571613446212),(2067,3579082729299831341076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676430 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1504196868708c9 0x11a42c0858b030a 0x7943658485001e 0x29fa015c4d10a0a) (w 0xac24e420f80f2 0x4e0098003026e 0x217a015c19f0745 0x244c35485e30cba)) (q (w 0x1afc0ad80c90c26 0x1b140b18014826f 0x108200ac737131a 0xd8c36e8c510836) (w 0x213c47689310516 0x24020adc687065a 0x4c001891b002a 0x24e4001815a82c7))) (q (q (w 0x274a0adc01302c6 0x2ccc38581c11886 0x182c191828b026a 0x1e406489251d1a) (w 0x58e362884f01ba 0x6e4735828b1645 0x20bc55c81a30586 0x13e442780dd0a3e)) (q (w 0x58c0d38925075a 0x58e246884f0d8a 0x58a0d3c20f06f9 0x56c001891b0a0a) (w 0x17dc20141b98026 0x1d6450b82ed04c2 0x25cc36e8e570abe 0xcb442780dd11da)))) (q (q (q (w 0x24e40ad85130a16 0x80a0adc0130372 0x6e6269819f023e 0x4c0ad80031236) (w 0x4e14488c08007 0xc0adce5313ed 0x1ad44c482268407 0x1bcc4c580a5029e)) (q (w 0x1e41f787750ed6 0x23241e382370d0e 0x231445e88d11076 0xc46fd89f310de) (w 0x353406880f3074a 0x37d460981b100c2 0x3423f866d0a0a 0x80c00185cb0a82))) (q (q (w 0x231428788d08363 0x8a6366824c841f 0x8f60db850f0e2d 0x12341078b3f0452) (w 0x19b400182030362 0x6fc0d981248363 0x19b428287890486 0x198433f4243801a)) (q (w 0x19b41a68ebf0d5a 0x14140018e53001a 0x13340018e530486 0x83c46042518362) (w 0x25544b48048856f 0x36406987330de6 0x12ec4a187b90f5e 0x208c024c45f1ae6))))) (q (q (q (q (w 0x23e457d82ad030a 0x23f446980791b32 0x15042548f1d1206 0xba600684cd0d9a) (w 0xba42878d99036d 0x366448942e9899a 0xba442288f70192 0x6c42668251056e)) (q (w 0x12b433e42e98006 0xadc36682e9063f 0xc0d884cd04a2 0x37ec15b41b18cda) (w 0x6c425f82030006 0x2a82101c00d0a0a 0x169c1578e5306d6 0x12fc0018e530486))) (q (q (w 0x90e00685050362 0xf4405d80291e89 0x250c54384bb0796 0x208c22f85531516) (w 0x142456782ad030a 0x234c47b80790a22 0x3c74481894f11fa 0xa600682b70d9a)) (q (w 0xadc0148d990479 0x191410081608053 0x7042ff82310c7a 0x1b3418f4161948e) (w 0xadc014866d047b 0x6c425f82030486 0x3400185050952 0x6c651b88408053)))) (q (q (q (w 0x34d2101c33112bd 0x348a121ccb700f2 0x154c13e42518552 0xd3479f82ad030a) (w 0xc4678505001a 0x213c001891b1ca6 0xb0461d42a98052 0xabe006834b069a)) (q (w 0xabc5f381830931 0x394c1a5806b124a 0xd3442780dd0a0a 0x233c48d82a91202) (w 0x60e00680030052 0xaa622b89a30afd 0xabe10280550739 0xee4526843f012d))) (q (q (w 0x8042d18489040e 0x369452c8ce10ea6 0xabc02780ef05b2 0x147433a82c108fe) (w 0x7745f342af802e 0x3410282250462 0x113c221809683bb 0x33843a988650b46)) (q (w 0x3bc16c8a590912 0x132469581dd009e 0x147400b8bb3055e 0x776160867508fe) (w 0xabe41782ef1acd 0x2e7c15781a11a59 0xba600483c707a6 0x2dc10086370739)))))) (q (q (q (q (q (w 0x3b34048808107c2 0x3416081a1055a 0xd941ab830c816f 0x262c51e86870b1e) (w 0xa440198230861b 0xc344968533040e 0x2dc4178d730f5a 0xce16088ed1262)) (q (w 0x9b415781a10159 0x16c02a822f17ce 0x13241028225078e 0x11fc0198bb3009e) (w 0x34160818b0cea 0xd240d08bfa815b 0x18641868c36816f 0x117c6b98e650f5a))) (q (q (w 0x127c25c80b7105e 0x2f9c1b4866509fa 0x814112830706b2 0xcc5d9804f0786) (w 0x19d423f88ed1262 0x3449280ad0316 0x249448d80ad1a56 0x1b940e88f2e8067)) (q (w 0x604556843507f6 0x203c086871d137a 0x24b44a585bf1022 0x7d4103815106b2) (w 0xb646d28a59060a 0xcc05c80ef0242 0x19d40c581dd124a 0x1a1c48088ed1262)))) (q (q (q (w 0x14142a989391236 0x14242888003119e 0xce48d89390a1e 0x12603981950091) (w 0x2a2c0d082c51b5d 0x1e402d8055055e 0x2e7c6764055878e 0x8e41eb85a10b46)) (q (w 0x122467087531a9e 0x3bc16c8a59019e 0x2ecc2648055009e 0x3433a847f002e) (w 0x13244a482e880b7 0x1ce00683490cea 0x25a4376840d073d 0x1c2c3878a1712aa))) (q (q (w 0x3b34039810716fe 0x12441781a1058a 0xc467850500f2 0x62c23f88ed1262) (w 0x143c48089250396 0x402c05a40739272 0x1154077848904d2 0x13c04481a1058a)) (q (w 0x15403c82af1516 0x1cc5d984c9078e 0xc467850500b6 0x154c287890108fe) (w 0x213c33a818b0066 0xa40c189391236 0x29410183ea80ab 0x1c2c3848a171316))))) (q (q (q (q (w 0xaa41fd8fdf026a 0x16e03c818b0d0e 0x10402d8c051259 0x18fa039c8ed1262) (w 0x16842d1844f0886 0x33843a98d4f07ae 0xb6452c80cf0912 0x2ecc039804f01de)) (q (w 0x24e433a847f002e 0x13f40b74017801a 0x68476680910672 0x20ba039c1010016) (w 0x23b449880730092 0x4d4648814e80e7 0xbac39840ad96ea 0x34c7ef897d07f6))) (q (q (w 0x24b410680ad01b2 0x23b4498804100b6 0x16e03c81cb0316 0x12242b284511dc1) (w 0x16c027808901de 0x12441781a1058a 0x213c5d988ed1262 0x5c49280731236)) (q (w 0xc467850500aa 0x143c48085090a22 0x60c49c80330aa6 0x5e014891b109e) (w 0xa62b0856305f9 0x3352019c3af1569 0x16e00b8055801a 0x2f9a039c003119e)))) (q (q (q (w 0x2260068bd10566 0x15c30889850249 0x11a42c58c1900d2 0x13440f28485001e) (w 0xfd455840698d96 0x3444f980611bce 0x35346fa85d1074a 0x1344336847f01e6)) (q (w 0x2324463858f0a0a 0x934092800d0062 0x11a42c0854100b6 0x7943658485001e) (w 0x5c03984d11832 0x13a00bc0030a0a 0x38646fa80eb023a 0x12a4480847f1e32))) (q (q (w 0x233c00b81270a0a 0xbc00b405b8006 0x16e00188cf00b6 0x1414733815b056d) (w 0x5c02d863109aa 0x3b9446040038006 0x16c015800280e7 0x8141834003802e)) (q (w 0x29640ed8bb3009e 0x5a40af89ef04ea 0x2f9c1a5861302ca 0x394c33a8beb0712) (w 0x34160836f069a 0x14e4293800e802f 0xca419887388057 0x26c0ed827480b7))))))) (q (q (q (q (q (q (w 0x80416c830b009e 0x19d41128301060a 0x1c4c09681070c5e 0x15d419185ff0f72) (w 0x154c3438d4b0182 0xbbc22f818b0582 0x18bc15f409b905e 0xc8c04d80ad8aa6)) (q (w 0x26e001818b1a96 0x16c012809f0155 0x117c64f88770df2 0x62c476893105de) (w 0x2b404d80d9105e 0xc8c3dc87130e02 0xc6a58ca712de 0x24e434385530316))) (q (q (w 0x5e48d884f002e 0x960cb83630b31 0x4d413f810907a9 0x1d84389837d025e) (w 0x329c195808f0f72 0x65c42983630aa6 0x1ce204dc8ed0006 0x38c413f83d5096e)) (q (w 0x23c3dc87610e26 0x154c653832b064a 0x34c0cb885306c6 0x24c4001809b01b2) (w 0x5c48d88cf11da 0x351c4b04017909e 0x1ee410180a50d3e 0x1c4c50b89690dda)))) (q (q (q (w 0x15142a7870b0e1e 0x1a1c03c80c7026a 0x213c0018b008137 0xf7a04fc0171236) (w 0x1d7c3dc857708ae 0x31c09a87110e26 0x32bc01c83c2814b 0xd340358ebf19c2)) (q (w 0xe640a853b1ca6 0x2dfc43b8af100b5 0x1ee43d687131316 0x3642a98ca71a96) (w 0xe449c805b8316 0x34447689310006 0x345c6534039919e 0xe448d406b8316))) (q (q (w 0x115c3b083de8073 0x295c4b68ad71006 0xfca056c32d0d0e 0x329c03587b9021a) (w 0xc03c806b832e 0x34c01c88ed1262 0x5c48d884f013e 0x100c34f89388073)) (q (w 0x2d240e081c31782 0x15dc328864908ae 0x1ee424984ed0646 0x285c4d889690132) (w 0x1c2c38983a5074e 0x23b437b80c716be 0x324492807901ba 0x11dc1d38402813f))))) (q (q (q (q (w 0x25a424984970d3e 0x62c04f40b59362 0x240448d80170006 0x94467884f0072) (w 0xc01c890101ba 0xca00bc91b109e 0x952012c3af0e0e 0x345574033801a)) (q (w 0x27e006833c8073 0xe8205bc00d07c1 0x3445240b9801a 0x3ae0068d4e8183) (w 0x32aa077c00d17d5 0x345f340f3801a 0x47600688fe8213 0x169a0a7c00d0f11))) (q (q (w 0x347b4415b801a 0x5a6006894882bf 0x3820b7c00d0559 0x3413340e1801a) (w 0x60e00690148303 0xaf20d0c00d15f5 0x3405f41d1801a 0xd60068034817f)) (q (w 0xdda0edc00d0d39 0x3414041dd801a 0x80e0068ace83cb 0xae20fec00d03f9) (w 0x154467400d801a 0x295a112c017041b 0x213c001822f8c82 0x8e649c8225065a)))) (q (q (q (w 0x14d400a81631201 0x5e11c8225002e 0x29120b1c32d045d 0x332a112c2c913fa) (w 0x1f043d7845b194a 0x1e344d889cf027e 0x7cc6f483ad039e 0x73e0178900827f)) (q (w 0x5340a480e70035 0x15fc4d08d3c81cf 0x233c26781ce829b 0x233c00b821d002e) (w 0x187406189f0839f 0xc9416586490f5e 0x31a42b9808f0656 0x154c429836303a6))) (q (q (w 0x87648080c38322 0x6f600b8e4f0379 0x24c44768003043a 0x87648d81cf125a) (w 0x8be492860b1ead 0x87600b81b90439 0x54e10e8153002d 0x246c0a98045002d)) (q (w 0x54e0ce80ee808b 0x6f60e781bd1235 0x3cc1de80711e75 0x182c1178b5b1f7e) (w 0xc8c30c8a5b05c2 0xb1c429808f1272 0x175c0c8855306c6 0x249416d89250b22)))))) (q (q (q (q (q (w 0xc0de8901008a 0x6e40e7891b043a 0x62c1a14017802e 0xcc405a40458aa6) (w 0x273c4b687af075a 0x2da41ef4071992a 0x11e41e88d0e811f 0x1ee42498aed0ae2)) (q (w 0x1c3c38989b11696 0x2d7c09a83a70e16 0x2fe2012c02500f2 0x28f424983b30c9a) (w 0x1c2c38484571362 0x2d7c09a802507ca 0x8ea012c18b00f2 0x37401240b58202))) (q (q (w 0x23dc46a8de88203 0x69404481dc837b 0x30a0d2c6cf0113 0x6140e341cf8352) (w 0x116c1b941c79a92 0x3ab419483310c3a 0x352c2a9804500e2 0x1a1c06e814d0316)) (q (w 0x256c46888c1008b 0x22f42ca84ad037e 0xc43368d811192 0x30646c0883b118a) (w 0x6fc49740718cda 0x15c210ec03103bb 0x1f043d78a471d82 0xd9c2a9878d1362)))) (q (q (q (w 0x249c48180dd1bd2 0x1b340df8f2b12b6 0x8be256866d0582 0x87411781bf11a1) (w 0x15ac47d421d8cda 0xc409e891f12b6 0x11447c422f895a 0x319a022c84711be)) (q (w 0x62c2a98d4b1a52 0x1ebc7eb85728473 0x3c7417185530146 0x1b344ad80450472) (w 0x12b425482c10452 0x23041c784e2808b 0x8bc022883b12b6 0x1c4256821d0d32))) (q (q (w 0x3f4a022c003002e 0xeb43c687c102c2 0x244c48a88f7037a 0x8a4366895b09a2) (w 0x58625680310582 0x5842a18bdb1189 0xc2548071008a 0x23ea022c017095a)) (q (w 0x4f4038c91f0192 0x13346fd41618062 0x9210ec017037b 0x211c46f88f91faa) (w 0x3e74376872c804b 0x3a0c1d8825b0e1e 0x90c5998cfd026a 0x32ca117c0790396))))) (q (q (q (q (w 0x2ac46f588770752 0x1ccc4aa8b7f18fa 0x15c43dc87af0e26 0x5bc411855308be) (w 0x3bc0c2822f01b2 0x234c2c781cb036e 0x16c04d41b78192 0x6dc0d0818500b7)) (q (w 0xbec01280c911a6 0x5bc1ec409b8d9a 0x9404d88410cae 0xbec10e802582c2) (w 0x11400184a90bc6 0x9204dc0170d9a 0x26c56d82fb1b32 0x1b3402280030952))) (q (q (w 0x1d2c4894025802e 0x178c0de80550137 0x1d2404d41618956 0x6de3668adb1b32) (w 0x5840db83851089 0x11400b86cd004a 0x23440c5805a804b 0x232c45e80030026)) (q (w 0x9441d8569008a 0x2302009c017091a 0x22f400180130202 0x2324022883b1196) (w 0x4e00b8031004a 0x353202dc52d00d1 0x219a034c0d10a5e 0x18416486691ada)))) (q (q (q (w 0x6bc1d285d11bce 0x16c034852f1442 0x164c463812508fe 0x23142428c190d96) (w 0x9446480130a86 0x5c33680310952 0x178c4ad4013808a 0x240c49a80c2804b)) (q (w 0x23ec7cf81dc808b 0x94139405b8062 0x23c4061890280c3 0x18416384a905f6) (w 0x186012866d00b6 0x6fc034cb110939 0x19b4012806111ee 0x30c42040619832))) (q (q (w 0x212442280250187 0x184012c1a91096 0x24ba030cc190062 0x4d2080c8e3015a) (w 0x1e40cb80c7011e 0x34c035408f88ae 0x23e478808f00d7 0x49603c84a905f6)) (q (w 0xe6c56b86b313c1 0x1a1c5318a57072e 0x494056c32d015a 0x19b401881010bb6) (w 0x178c2668f0f08fe 0x1840cb84a905f6 0x5860b1849c824b 0x178c2668f0f024a)))))))) (q (q (q (q (q (q (q (w 0x23ec06e80a4824b 0x58e03c819711c6 0x29603c81970149 0x2920dbc12504e5) (w 0x2b4478890301ba 0xbec0db819702c6 0x49403080310952 0x147c701863a82c7)) (q (w 0x264007870b0c4e 0xc8c01c853d0a52 0x1afc0da860b026e 0x1a460c88f70bc6) (w 0x4940b188f711aa 0x306401280611832 0x116c2a340258062 0x2b5c1ab835d06c2))) (q (q (w 0x1a1c531814d12da 0x23e4481858f065a 0x23c409f403991a6 0xe47cf80dd124e) (w 0xfa40cb82fb00b6 0x9433684a9046e 0x2c4425680468073 0xe411b83e9093a)) (q (w 0x6a411b80c28073 0x11e01888491096 0xe40238e391089 0x15a41444039895a) (w 0x23c2ed4047802e 0x1e42fa8101015a 0x65c33680310006 0x11c00b84cd08fe)))) (q (q (q (w 0x4c00180170072 0x1e403580a480b7 0x234c06488de80c3 0xe401285f500c2) (w 0x5c009805b0006 0x54144801680b7 0x4c00b800302c2 0x14bc026406180b6)) (q (w 0x4aa026c48d002e 0xdd2034c8f91f66 0x3c1b180570646 0x103c0d788230312) (w 0x1a40e580c90a6a 0x9404d84d1090a 0x1840b086bf0072 0x4c001801700b6))) (q (q (w 0x3c02380ae801f 0x5402640478026 0x4c0078047108a 0x212442581ce808f) (w 0x68c00c404d9082 0x134424286cb04ca 0x2ca4409804d108a 0x210433b87c50e66)) (q (w 0x212442381cb008e 0xc0128039001e 0x3e00980170062 0x4e47d8f9f125d) (w 0x246958e110bf5 0x11fc5c0879b1c36 0x47c26a866d0062 0x7cc584881c8013))))) (q (q (q (q (w 0x72c00481410cae 0x88408f8b4d118e 0x18c426a80311192 0x11449740198ad2) (w 0x2d340044025858e 0xc401240098ad2 0x2400c81270352 0x384c46240099152)) (q (w 0x47c0e340198c62 0x64454849d065a 0xc00b800f0012 0x1c4c53c801e8007) (w 0xc2ae890e8013 0xc37a890e801f 0x3f7c5714017909e 0x661c689bf07f6))) (q (q (w 0x189410589750935 0x9440a7401f816e 0x96729834d0a76 0x17fc30180971249) (w 0x89c22a83310d42 0x1fe43438c8b0c32 0x9449c8b05138e 0x43c46788ed0582)) (q (w 0xf342a6884f0316 0x10ec4808003121e 0x25a43d6880f0492 0x1e544b18aab1362) (w 0x1534427892d0042 0x3422012c003121e 0x3643f1839914f6 0x78c0968735166a)))) (q (q (q (w 0x37b43fb87090f5a 0x194343833b137e 0xb0429982070522 0x43c467893111da) (w 0x16dc2a6884f0316 0x243c012809d1272 0xa7c1e740398006 0x1c2450b896312fe)) (q (w 0x16dc01c8b7f0e16 0x62c08788ed004a 0xc487854d109e 0x2d92012c8cf0446) (w 0x28cc7ef806f0422 0xe3428883fb0032 0x1a1c2a588e70552 0xe6577832d032e))) (q (q (w 0x5f40bf82850141 0x9c47868c7909d6 0x153449888ed137e 0x37b47868018808b) (w 0x1eb437e8045065a 0x258c03a8ccf0e3a 0xe3460f89570f3a 0x43c2a684c715c2)) (q (w 0x24c4476892d079a 0x246c0cb8003121e 0x137a022c84f004a 0x11404e8939065a) (w 0x246c0cb8003121e 0x31a022c84f004a 0x116c5ab83fb1fbe 0x20b41f9879c808f)))))) (q (q (q (q (q (w 0x2564545810b008e 0xf340bc854b071a 0x1360cb80790716 0x1b8c13b8fcb1cad) (w 0x1bc069814f0ec2 0xe344ac89570f3a 0x23b4145810f0042 0x14b442780251262)) (q (w 0xf3402286c50dce 0x243c49c809d125a 0x1cf2007c00f0006 0x32d41bf84e904be) (w 0x1d7c52b86a105ca 0x1c2438889691316 0x1a82010c6870e16 0x1163438a5715d6))) (q (q (w 0x3e0128017001d 0x1d7c12c88210531 0x1c4450b86e9062e 0x5e19681350e16) (w 0x17dc176826102b1 0x285c4b483171492 0xfe43104025865a 0x2e2428a89c7171e)) (q (w 0x18144c58a85076e 0x1d643ad84190386 0xe045ec87b50eae 0x1f743b387a91a36) (w 0x34c6678fdf0dc6 0xd7400b80dd01b2 0xcb41c68c5106c2 0x258c33140178d0e)))) (q (q (q (w 0x17b43848aa516ae 0x43c4c8836314e2 0x94a02bc19702f2 0x1c2450b896312fe) (w 0x22440a2405b8e16 0x1a60428b2b00c3 0x233c49c8153001d 0x1be4d08eca80d7)) (q (w 0x262c1a08af107b9 0x1fe43d68511079a 0x3b2c0a3896d137e 0x1a1c2a6845f031e) (w 0x9741d29020811f 0x7c49684a5079a 0x5dc22a86370902 0x24420e8c3f12f2))) (q (q (w 0xb140a28891022e 0x20bc0ce80f70406 0x23b436d808f1202 0xc487854d001e) (w 0xe942e784a4803f 0x24b412e89670f2a 0x36140bb4091921e 0xc141a4809506b2)) (q (w 0xb64048867302d2 0x1fc44888ef0906 0x20bc0ce80f700f6 0x1b6c343808f1202) (w 0x1534032800f11da 0x1ac00f8003121e 0x63c545401f919e 0x194042882f08be))))) (q (q (q (q (w 0x41c0ce80f7028a 0x3c01789010a9a 0xc487892d079a 0x19cc73e801a80d7) (w 0xb040358291040e 0x3c00f8107119e 0x24b4340816880d7 0x1eb44c58f951b12)) (q (w 0x20bc03b845f1d96 0x394c077815f030a 0x1ee2a588cf1272 0x1a8410d825f054d) (w 0x276c05387f70e52 0xc0434881f5010e 0x185c201406580ca 0x4244a5856f04ae))) (q (q (w 0x740e4806506b2 0x2cd437886df0e7e 0x152c2fe861b0c3a 0x1bc417401d8d0e) (w 0x5dc1ac80951296 0x5a415d8349070e 0x44c08a801d125a 0x24040ce80f7028a)) (q (w 0x141428485110a1e 0x152c093893111da 0x41c03588cf00f6 0xc487800f003e) (w 0x95c1898240803b 0x5a423d84ef0fba 0x276c49683dd0c42 0xd6422d830103ea)))) (q (q (q (w 0x271c5788ea91a7a 0x20044c589bd1296 0x1a1c00e86a30fee 0x24c4476854b00f6) (w 0xc4878107001e 0x76467801f00d6 0x374200fc7971ab9 0xd64084815b0c26)) (q (w 0x3bc1c48251030a 0xb042a589391ca6 0x24c0304065919e 0x3b2c07b882f010a) (w 0x203c01789bd1202 0x3e141ac81091296 0x3c1608065033a 0x152c00e8323119e))) (q (q (w 0x24e2030c003121e 0xe1a032c8cf02a6 0x1ae16280950212 0x152c4df83f10b7d) (w 0x2ac0bd894a80df 0x1eb403787011316 0x117c0c78ecb0f72 0x22c035882f00ee)) (q (w 0x3dc0b8817702a2 0x143c28485111202 0x152c49888ed0a0a 0x16fa037c19d0d0e) (w 0x1ee2a589bf083e 0x319c380817b0155 0x36246ae87b900f6 0x1dc22f818f1d96))))))) (q (q (q (q (q (q (w 0x544045806b105e 0x240407b817102ee 0x674343854b005e 0x194194833100de) (w 0x233c00e832300c2 0x1ee001890f001e 0x36246ae841f18cd 0x152c03b845f031e)) (q (w 0x20b449640858d0e 0x7c42ca85d70806 0x1a7c2ff82750c7e 0x25a453c89bd03c6) (w 0x252c404880b101e 0xd64084807f08a6 0x119c1c38d7f0166 0x21441782c500d6))) (q (q (w 0xbc480802b085a 0xcc40ce806f00f6 0x18403286870652 0x233c00788ed0a96) (w 0xc487801d0646 0xc1c03e8156803b 0xae3398533040e 0x11ac417819b00d1)) (q (w 0x24e419187ad0a76 0x3dc16388531fc6 0x741e681bb1202 0x3c001890f0a96) (w 0x20c122882e80c3 0xac3d6889108d6 0x3c030892d03fe 0xc487854b003a)))) (q (q (q (w 0x1dc22f8d8880c3 0x1a6429801c80cb 0x1ae22f82a30c19 0x120c14980630171) (w 0x145c1e184a51e12 0x2540f581fd05c2 0x2cac0b881771122 0x1ac417819b098a)) (q (w 0x243c19180610ce6 0x24e437380f70a76 0xc00e8069065a 0x29ec5204061801e) (w 0x2c145058b57105a 0xd8c7f182cb0f5a 0x5e4030892d0322 0x24c44768069065a))) (q (q (w 0x76001890f003a 0x39c0b581170035 0x240400dc4d9033e 0x186007801d1236) (w 0x186030802f001d 0x3c00e801b1235 0x18416f88ce8037 0x6c480817908ea)) (q (w 0x3c015892d079a 0x233c6158003121e 0x24040bc847500c2 0x6e001890f0036) (w 0x23b40178219119d 0x243c0bc800f1262 0x313c49c402b8006 0x67c001890f076a))))) (q (q (q (q (w 0x246c02a88cf0036 0x240200dc00f003a 0x6e00d802b8056 0x76c31680bf0941) (w 0x12340cf84070b92 0xbe07b8bbb09b2 0x3dc01783090acd 0xc00784d906f6)) (q (w 0xac00e891b08de 0x243c2c4801b105e 0x67c1998939065a 0x246c02a88cf0006) (w 0x502007c00f003a 0x724036401b9dca 0x212c31888ca803b 0x211c31888c68057))) (q (q (w 0x18631881d4805f 0x2442031c16d1085 0x258c06640698802 0x144422d8a8880db) (w 0x1de18e88c280df 0x1ee018831d1191 0x241203ec9690089 0x4c48a407f8c56)) (q (w 0x21608784708027 0x12b40018dad1185 0x153c1544087801e 0x1a416380868117) (w 0x3b6a043c003001e 0x12b404389050d96 0x21e00188f5001e 0x5bc48380491049)))) (q (q (q (w 0x242c46b85531b32 0xc46186cd00d2 0x1dc482408f801e 0x3c00188f5011e) (w 0xb1c0344077810e 0x23e03b8003001e 0x3a942f18777120d 0x1a419684d70cde)) (q (w 0x2414365808700ee 0xc00788f5011e 0x8a40d284e080ef 0x123400181271186) (w 0x190a043c00f00ee 0x11bc16185370bd6 0x1c2c404851f104a 0x1a1c58880250a0a))) (q (q (w 0x1fc36584ad01ba 0xc034848d010e 0xb2012c077001e 0xc00788c31b32) (w 0x21e0128077091a 0x141441287d90a6d 0xcb406e8b1102ce 0x1a4043807f0d96)) (q (w 0x1dc2468003004a 0x8d40074025801e 0x1afc36688d080ef 0x21e007807700ff) (w 0x152c03a81951acd 0x1d601888c9079a 0x13dc31f8331153d 0x34e40cc8c8b0c32)))))) (q (q (q (q (q (w 0x116c4b487ad101e 0x1e544b18aab08aa 0x43c0c58b930ff2 0xf3403a881d0586) (w 0x232446588bd095a 0x152c343800f0062 0x1dc36688c5004a 0x7da03ac087001e)) (q (w 0x8a426b80879b32 0x2302047c00f0006 0x1d4365808f1db6 0x138203ac00f095a) (w 0x123409382290112 0x37ca044c00f0006 0x1e1c3c683cd16ba 0x231c5688bb90b1e))) (q (q (w 0x22f4464866f056a 0x11d400780310112 0x226012807501ba 0x262c3f4866f0449) (w 0x1b543c381070b72 0x124c8138a9d0a96 0x83c46288c90d0e 0x37404486cb0d9a)) (q (w 0x1d4003817908ea 0x9400780310006 0xe61e68038800f 0x15e478893500ad) (w 0x265c6508a7b1059 0x1d5c3d68fcb06fa 0x9bc7cc82cb0f7e 0x34c06c86e3020e)))) (q (q (q (w 0x1d62a58197071a 0x1fe4044cdcd16ad 0x15c03a89bf02ea 0x23c40cb854b079a) (w 0x5e424e892f126a 0x1dc35f80070062 0x15e007866f004a 0x15c00386f50049)) (q (w 0x15e2ae8958800f 0x13203ac52f11e5 0x3ebc40f40398072 0x1c2402d825b1316) (w 0x1bbc5bf8d1904f2 0x152c1c681cb00f2 0x16e0878024809b 0x9407781850099))) (q (q (w 0x366448f8929000e 0x13602d800f0062 0x24bc024816f1055 0x245448f854b009a) (w 0x232403d86cd1b32 0xc449488e3000e 0x11a024c025001e 0x2dfc4a1870900da)) (q (w 0x43c0cb838d137e 0x1242a5848d0d32 0x9400388e31252 0xe02023c00f0062) (w 0x42c1fd86e30892 0x142400e80191466 0x24bc080832d0a22 0x65c2a5838d008e))))) (q (q (q (q (w 0xc449488e3000e 0x660248025001e 0x6401186f5125d 0x3c01280310092) (w 0x76020804e8033 0x2ddc011c3550365 0x182c00786bf0a76 0x11e0c281a08083)) (q (w 0x126012843b000d 0x43c02b404d8032 0xf34003805780f2 0x3c00c8047004a) (w 0x15e1e68056808f 0x15c0c280750a41 0x13402388c509ae 0x640078007004a))) (q (q (w 0x392c4b28b8e808f 0x93c66b404d872a 0x13401c85f10be6 0x1cd201cc1970a96) (w 0x1d7c5c783810822 0x4cc38787111696 0x15541e6807914aa 0x1c94023404d8ab6)) (q (w 0x6601280070032 0x444291807d0eb1 0x156c02680210216 0x5c19680390aaa) (w 0x2bb200bc03900f2 0x1ff45428b8f05fe 0xf342aa855b008a 0x12c1ae83728043)))) (q (q (q (w 0x35ac20a84631296 0x1d843998969101e 0x12cc3ce87951556 0x1a1c19683cd12ce) (w 0x11432889aa808f 0x116196882d1276 0x203c0258463107d 0x1d8439986f3062e)) (q (w 0xcb43ce87951556 0xb9c40289c68097 0x24ec02286510c36 0x1e408881290096) (w 0x2322022c32d0072 0x3c01880711b32 0x64024804b800e 0xe44b580128093))) (q (q (w 0x3c01880030092 0x15a400c8007004a 0x21404388c08027 0x94003800f0096) (w 0x8a01cc0190006 0x1c0da800f0a6a 0x23dc007800303ee 0x11a011c0190026)) (q (w 0x5c0c98021008a 0x165401184c3065a 0x23ec47e88d303ee 0x6400780310006) (w 0x1e401280390026 0x30f40bc4007800e 0x1e01c8025000e 0x31343668ea11075))))))))) (q (q (q (q (q (q (q (q (w 0x3c25680070f26 0x1afc75080ae8027 0x3c256800700ee 0x1c00787930026) (w 0x10346d38b208027 0x1e5437989550c66 0x6a42598ed70f3a 0xc0038063079a)) (q (w 0x2c7a00bc58f0396 0xc8c129874712c6 0xb2416b80eb0712 0x28c6cc802f1a66) (w 0xf3441d86cd0cde 0x1c031800f027a 0x19440e40198006 0x41c0a481850336))) (q (q (w 0x163c07b8357002e 0x1fc2f18687005e 0x18c426d8ee51d42 0x4f42a5802b0032) (w 0xc0038063001e 0x4c003800f0f26 0x1afc29d8e50802f 0x3dc4978323141e)) (q (w 0x212426d82c710a6 0x66003800f0062 0x211c5bb81cb1f0d 0x1afc02083230f76) (w 0x3c05788531fc6 0x64001800700c6 0x14ec7288e4c8043 0x136c35f88530646)))) (q (q (q (w 0x2f2c6f54023801e 0x72c5408f751e1a 0xc943ab87ad0f76 0x6444298fe3124e) (w 0x152c007873b0bc6 0xb1c001800700c6 0x1e4c00c80210046 0x1c00b8013001e)) (q (w 0x5e03f80728027 0x52c36584ad1db5 0x660078003000e 0x20ea010c6cb1e9d) (w 0x6145544017802e 0x1cac59488131266 0x211c0e584290eb2 0x842128323000e))) (q (q (w 0x3c26b86cb0a5a 0x127403080170036 0x1c0a5800f0d96 0x3b9441d40178006) (w 0x211c24586388043 0x18c337867b0bc6 0x8419684d70006 0x3c00386cb063a)) (q (w 0x3c36580170036 0x1c009814b0032 0x1c00787930006 0x1a7c0cc83728027) (w 0x3bdc40783bb1d92 0x1a1c3ca8aab12d2 0x5e428784750ee6 0x4c001800700c6))))) (q (q (q (q (w 0x5c2a58db4802f 0x143c007813d079a 0xc003806302f2 0xb1c0bc40178026) (w 0x5c00180630026 0x366441d4017800e 0x6e2568f928033 0x3c00180170296)) (q (w 0x3de400c4021800e 0x1c00b814b0d96 0x38a011c00f0006 0x8243dd87c303f2) (w 0x19dc2c780d701be 0x3d842c383ad0396 0xac09e8023005e 0x18c0098179001e))) (q (q (w 0x8600180070042 0x5e401081a90431 0xc031884b0026 0x52c3658f79000e) (w 0x3c0018007002e 0x2fcc29780288007 0x48416c8f96800f 0x157c201400f8cea)) (q (w 0x5e289850b0027 0x28a2010c1890825 0x10c42ba40238a22 0x48402740258a92) (w 0x9601289f08053 0x33c182820106d9 0x19d416c84871b4a 0xbe08f88cc8057)))) (q (q (q (w 0xe60018353127d 0x3ec020c003116d 0x199c17b40458006 0xc081835310e2) (w 0x12600186c8808f 0x12e29d89830071 0xb4401d801103c9 0x24e4266866d0b9a)) (q (w 0xc2d5404d8006 0x16e33c891a80af 0x11fc2548f1910e1 0x18fa030c003009a) (w 0x274413e845503a2 0x219407986270aa6 0xee42d486850d26 0xe47ab81e705ee))) (q (q (w 0x14ec08183530272 0x182c03088cf032e 0x16c00182d1009a 0x133443840398006) (w 0xc026847f0072 0xdbc72985aa8073 0xe602680390006 0x12e00181030095)) (q (w 0x1142b484e50c16 0x246a026c9390072 0xc49c804d115e 0x34102844c809b) (w 0x19bc168844b042a 0x134001850303c2 0x24bc01c80690876 0x114428849d0062)))))) (q (q (q (q (q (w 0xc495400d809a 0xbd2006c00d0073 0x11600182d501e2 0xc33a80fd005d) (w 0x111c0c08690805f 0x852026c2050462 0x13a02dc0030206 0x1c05a81210246)) (q (w 0x32003c6750996 0x4065832309be 0xbc48781ab119e 0x132030c003109e) (w 0x1142ea88ef0a3a 0xc16881e10896 0x1b62a9846480cb 0xc9c38c80bd04d5))) (q (q (w 0x1b428885090046 0x1a1c2a9836303a6 0x22c476893100db 0x4062892d0d0e) (w 0xc003891b001a 0x17545d94007921e 0x1c46782f11f2e 0xc168890f0cea)) (q (w 0x1843918064800f 0x3144968007079a 0x1e00182dd0006 0x9ac62881c517b1) (w 0x187439a83fb1466 0x22c577806f12b2 0x1e40cb854b0bfa 0x1b2030c687079a)))) (q (q (q (w 0x2124032c6870116 0xc400681a91096 0xc00080071d56 0x114026804e80df) (w 0xb442ea81e10896 0x403640458006 0x22c00182fb11ae 0xc00089090d0e)) (q (w 0x40c25782f280db 0x1b4038c00305a2 0xc42f1895b00de 0x2322006c00d000e) (w 0x3446180190876 0x178c6cc895b008a 0x360038eab0062 0x23140a587251229))) (q (q (w 0x3664033895b120a 0x1c33780310bc6 0xeca003c00d00b6 0x34407c80e9003a) (w 0x2c341af400d8006 0x6600189b112d2 0x16e41b082cf0ca5 0x3af406a8427065e)) (q (w 0x85c47381bb18ce 0x11d40cb86870a96 0x5e4034401d8006 0x16e0018344808b) (w 0xbca036c00305e9 0xc17c406f8006 0x1d6001810280e7 0x3c203bc00301d1))))) (q (q (q (q (w 0xc082407b8006 0x1fe00182d080fb 0x27aa042c00306a5 0xc3f640878006) (w 0x24600187f0811f 0x2062049c00301e9 0xc04f40958006 0x266001881a812f)) (q (w 0x215a04dc0030fbd 0xc42d409d8006 0x2860018860813f 0x1f92051c0031105) (w 0xc16740a58006 0x2ae0018334814f 0x302056c0030c95 0xc45340af8006))) (q (q (w 0x2d600181188167 0x22b205bc0031155 0xc1a840b98006 0x2fe00188ae817b) (w 0x22ca060c0031161 0xc4dd40c38006 0x326001823e818f 0x22e2066c0031f55)) (q (w 0xc46640cf8006 0x35e00181d681a7 0x47206cc0030889 0xc48c40dd8006) (w 0x38e001893681bf 0x19e2073c0031279 0xc31440e98006 0x3c6001838281d7)))) (q (q (q (w 0x2162070c00301c1 0xc06240f38006 0x3d600183e6818b 0x197a07bc00308f9) (w 0xc12540f98006 0x406001834681f7 0x3b2081c0030a01 0xc1b840ed8006)) (q (w 0x3f600180fc820b 0x3fa084c0030969 0xc02140ff8006 0x42e00181e08087) (w 0x12088c0030355 0xc0ef40058006 0x600180008227 0x55208ac00303b1))) (q (q (w 0xc2e341178006 0x476001844a8233 0x32a090c0030429 0xc13d40cb8006) (w 0x4a60018318824b 0x8aa01dc0030075 0xc1a7412b8006 0x4b60c685308007)) (q (w 0x1a1c4b48d270031 0x2fe05f89388033 0x17207fc0ff009d 0x32d4010405d8102) (w 0x20602d806e8043 0x1b9a09ac49d1271 0x243a09bc4c3008a 0x3b402741398d12))))))) (q (q (q (q (q (q (w 0x134090807f016e 0x13608e810b0a3a 0x2402085c0071201 0x1c48186751b8a) (w 0x306403288f6823b 0x234c25482fb0002 0x42c08e80c511f6 0x32344c94065800e)) (q (w 0x1d7c30d870d137a 0x154c71888870eb6 0x1bda085c36318d2 0x300c389810d1fe6) (w 0xc3c0e988110b7e 0xde42a9868f1916 0x2ac1b188ed07da 0xb2c7ba83790542))) (q (q (w 0x23b41b183ed0216 0x12a417d8001009a 0x213c48d80c5125a 0x2fc03289390082) (w 0x2fe08280f28157 0x19d41b780c91122 0x25ec6488c8c823b 0x4c62841218e72)) (q (w 0x1654090832709ea 0x23b425482fb0002 0x213c062892d0d0e 0x134150829d023a) (w 0x194055850b0a26 0x2fbc06b8d568027 0x2d7c2cb86ed01b6 0x32341d3870b0e1e)))) (q (q (q (w 0x13403c85950242 0x346c06bc7390e3e 0xa840098a63064e 0x12a417d8001053a) (w 0x31449688ed00ca 0x13408e884f0156 0x4fe6468fb08027 0x4fc7808cc31245)) (q (w 0x187430d89690e1a 0xdf44ef87590eb6 0x12a417d80010026 0x2ac34388ed00ca) (w 0x47442780c5125a 0x3712009c363009a 0x2d340f440ab8cea 0x2ac07c801300ca))) (q (q (w 0x11543c240ab8026 0x3d402c80530162 0x1bc188804f01a2 0x395c41883230136) (w 0x42c1f6806b0536 0x23c4497849d0aa6 0x4062807f1b8a 0x4425482fb0cea)) (q (w 0x13405580650026 0x48428980d68023 0x4062835b122a 0xa7400880ab00ca) (w 0x12a417d8d1b0542 0x73446d4053809a 0x314400b84f480b3 0xd8c029832714c6))))) (q (q (q (q (w 0x42ca82a10d0e 0x1940088059009a 0x186c34389de802f 0x14e2878fb1122a) (w 0x1340328c7f0031 0x2a5c3868c8d00a6 0xd8c71887590eb6 0x3142f18059002e)) (q (w 0x4c25482fb0002 0x4402680ab00ca 0x130a008c0131832 0x4e00880070dce) (w 0x137c191810500dd 0x18c427800100fe 0x3200bc0130022 0x1bc4948849198a))) (q (q (w 0xa741e683c91362 0x2024191832f064e 0x310426f89dd05be 0x6a400080c500fe) (w 0x18c0bc8475009a 0x5c00387930022 0x30f4008890e801b 0x3400380131202)) (q (w 0x202c28880088027 0x311c47b8ab31022 0x36ec3b886cb0d0e 0x23f447d88f50aba) (w 0x4400080c5000e 0xd8c009866f001a 0x36ec36583148013 0x13400682fb11ae)))) (q (q (q (w 0x4400480450cde 0x240228c3d0026 0x26009800d0022 0x72006c32300dd) (w 0x44446740118a1e 0x2eca009c84f0012 0x38433a80a5016e 0x2403f88cf121e)) (q (w 0x4dc525891a802f 0x12a400980071202 0x4e004820d002e 0x98c143829506e5) (w 0x2acc4c58a851f5e 0x1ec46a58ebd1d5a 0x329c0c585530f5a 0xadc462883b0d0e))) (q (q (w 0x31c60c8b4d11a2 0x4c00388c10b2a 0x244618009009a 0x32440380be802f) (w 0x1b2c46282cd1076 0x5c009866f1b76 0x366400480071182 0x1ec14740078026)) (q (w 0x1f4089806c8013 0x13c03d80f28027 0x2b409480131766 0x19d4480802f109e) (w 0x246c487800700fe 0x66056883a802f 0xca017c3230145 0x2d4039831b022a)))))) (q (q (q (q (q (w 0x25c092804f00ee 0xce08c80030252 0x3ec2ab86eb009d 0x47c082819b0466) (w 0xe33a81190006 0x1360718095009d 0xce33a8033109d 0x704417850f05a5)) (q (w 0x10c06e800301f2 0x213c08c892500fe 0xe00380330cea 0xd8c2a9850f18cd) (w 0x4a4000804d1272 0x233c48d8003015a 0xe4878007002e 0x13a00bc1290099))) (q (q (w 0x4a408a8113001e 0xce03a8080801f 0x34a021c03f03dd 0x3fa026c0d1020e) (w 0x3c039805381da 0x246c056805b0252 0xc088884f121e 0x5940804003800e)) (q (w 0x87a007c08f01de 0x8b202cc0f90362 0x44c014406597a6 0x4a4029809901a6) (w 0x1ae00180298cda 0x117c3a1825f0549 0x27440118c210ade 0xc0c2a98ad706b2)))) (q (q (q (w 0x9dc100808b0646 0x235c03a80af00de 0x5b442181971216 0x1fc09c80690d0e) (w 0x14c037406d8cde 0x2b5c1ac83230166 0x1de03f86871566 0x230c034806d02e5)) (q (w 0x22034c00300d6 0x278a004c307040a 0xa4482402f805e 0x34ba014c0690006) (w 0x1c23f84cd00ea 0x138432d803280d3 0xa40888229047a 0x1a2014c06b0006))) (q (q (w 0x34a019c0030076 0x1e4a01dc105023e 0x19b401d4069839a 0x141405e403b8006) (w 0x3440e081ef03e6 0x1afc04780950122 0x211c4248059010a 0xc01880ad1082)) (q (w 0x1c019803b0052 0x1c014803b0032 0x141419081b08033 0x1db44aa80a3148e) (w 0xac41d68813180e 0x210442388490d9a 0x1c02d81110062 0x19a427d84c880b3))))) (q (q (q (q (w 0x48c6f0824708e6 0x1c056805880d7 0xc01480330032 0x4cc10980648033) (w 0x7d407a8107066e 0x1c03c80011226 0xc9c7f98fea80b3 0x144c2858cc507f6)) (q (w 0x1d64385802080cb 0x349414e8065005e 0xf44343841906c6 0x236c02c805f0796) (w 0xc448a858f122e 0xa403c80010006 0x860038913075a 0x1afc04780d10359))) (q (q (w 0xeb4010891d010a 0xec422800100f2 0xc489803311ee 0x1c00c88c50052) (w 0x70403581ee8043 0x24406880530306 0x36403f800f0136 0x19b42c9805b01be)) (q (w 0xa401889151226 0x843668af911ee 0xe00380190006 0xa40b680ad1085) (w 0xe0038003120a 0x3e07c8041109d 0xc0400cc3590945 0x46c057854b0402)))) (q (q (q (w 0x1d12010c07f0256 0x1ebc30e8603014e 0x3ab46338d8d0176 0x143c10b828d1d7a) (w 0x163c010890108ea 0x213c49886870a96 0x1c4678001124a 0x44c04184468043)) (q (w 0x19cc29983071122 0x1fc010892d040e 0x3e001800f109e 0xc25480390dcd) (w 0x354426040219272 0x128425386591ac6 0xc8c473850509ca 0x1d4057806f0556))) (q (q (w 0x1fc00184a90026 0x7fc4964029800e 0x143c6a9801d0f5a 0x233c0cb80291202) (w 0x8434c86d31262 0xc2a5800f024e 0x1afc7778f2a801f 0x763c980f9095a)) (q (w 0x3e643d680890ae5 0x34cc7f8835908ae 0x65c03f866f0b1e 0x249c49a88f1125e) (w 0x114018854b11a2 0xc01c80070952 0x3c2548045003a 0x167c261401d8006)))))))) (q (q (q (q (q (w 0x3c00184a9003a 0x196408980ea803b 0x8600381ed0186 0x1fc33780191a65) (w 0xc42a588471092 0x662568021000e 0x40c07885ff01c9 0xf41ac80510ade)) (q (w 0x34c1008c150606 0x1bc155832311ce 0x1d40938013015e 0x19bc03f80070a96) (w 0x4e00c8197095a 0x338c259882d1fc9 0x1dac3d68a7903c6 0x252c7cc880b0fee))) (q (q (w 0x34cc2fe83590c36 0x232403f866f079a 0x4c46388bd1196 0xc4001854b0032) (w 0x7400780070d0e 0x231c6da813c8027 0x152c3c9850f00d2 0x4447c4019800e)) (q (w 0x460038921123e 0x143c10b804d1b19 0x7dc010c54b08ea 0x6425481970cde) (w 0x2302014c0070006 0xc00c8029059a 0x3e007801d0026 0x11c25386130085)))) (q (q (q (w 0x4e003853b0096 0x3e442780850195 0x1d427280128033 0xc09384a91272) (w 0x5e4480800f0032 0x4ec4bc40138006 0x3c42538dab01f6 0x2c01f80370a0a)) (q (w 0x27414b81ef11ce 0x21c03f800101ee 0x1c2468003109e 0x2e009800f119e) (w 0x7a00cc43915e1 0xe2c193826b0046 0x6403c80610756 0x23b449889250832))) (q (q (w 0xc343854b032e 0x3c00588cf000e 0x4c4480400b8026 0x4c00588cf0d0e) (w 0x11cc6d081088017 0x34c6b881ef020e 0x19bc03f8099013a 0x7ba009c0071d0e)) (q (w 0x2e404e80d31746 0x7603f866f00ea 0x45c00981850141 0x152c26d80fd00fe) (w 0x3c00184a9003a 0x7da009c0070016 0x7600384a9008a 0xc005801300d2))))) (q (q (w 0x26f465a8024803f 0x203c3b08a790f96 0x14247c188111016 0x23f4469894f00ee) (w 0x106400c866f0042 0x152c0cb801112e2 0x7c34380310006 0x2c0078003003a)) (w 0xf8026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,532513),(1,1835094),(2,16980385965),(3,229),(4,9076757448852331733032),(5,136354475802721),(6,11946590269),(7,123158188007489),(9,123159598071905),(10,139103322169557),(11,16980303912),(13,16711950376),(21,7932964725296867729448),(22,8412679184485817065497),(24,2040039),(26,15101239449),(36,1745089),(39,9798992004),(41,1220742),(42,1843393),(43,17181941973),(46,123704789999656),(49,14362001432),(50,93545788274625464694607782752563231339853118682759174),(51,136905708282069),(56,959335445945655321),(57,12617810068),(63,179),(66,2072765),(70,309517049787042104611669819408),(73,16711663766),(75,1548462),(79,16510214294),(84,463926292795531286),(96,17181941979),(99,139104932593728),(102,108099036849946628),(103,139103321751700),(105,16510009492),(115,140754468700347),(116,15101255893),(121,135252816347284),(136,1581209),(137,11074052136),(148,14429511720),(150,292768063391318033),(154,16912449632),(161,15385147562958229315620),(165,123159664394264),(174,262470492037476332790977060868),(188,8322211925),(195,16980385985),(211,19647332181198188323217428),(214,42540427780243015090040092231427325960),(220,15101255833),(247,1026915284114505769),(251,1121521665903853652),(253,126045754160345220668440596),(262,16644841536),(325,136349642924065),(347,9298167936027263213632),(358,53332153114649),(375,136349105725449),(381,876630),(456,549486988999794713),(512,139104932773974),(524,37783433323410446352719904),(560,123708011380760),(598,16712015912),(600,188022327492615),(623,562997786539687968),(632,309517049860788540262652026926),(639,139104932864215),(702,2398355975300804935697),(881,1823994134176776196),(883,139104865665236),(891,1261030437799796756),(914,463918594737381401),(924,1783483730447679532),(956,115464959982556156892053566),(961,262472305868950137102397882384),(1083,1787965337627713540),(1086,1878069770868924493),(1117,1139536064413335652),(1138,2398355975300804952081),(1189,210015110283326),(1190,1540282755446382614),(1198,227056533880894),(1221,3383679),(1240,3416405),(1304,4058707070319363227680),(1309,1531279404482338836),(1310,3383655),(1329,4612100385331395133472),(1332,562997787680579609),(1334,6896281736338326593711902633959430),(1340,3449175),(1346,3449161),(1455,27808430103891370167140360),(1479,12101528030948404568089),(1485,1153058410315129045),(1497,136353871487108),(1531,1441187619047546897),(1568,210015110225985),(1574,17181909224),(1592,63472786966907651102848931733105393708),(1603,12101519022650443505689),(1626,1441220604597854240),(1644,2951785314162053398536),(1677,14905446628855839596585),(1682,19647332181198188725927944),(1697,1445738495661514760),(1754,3800484194429753286741),(1760,139104932864213),(1789,16711876801),(1801,16711950489),(1835,175926223011865),(1861,16711950551),(1948,8117549280517546090629),(1952,28412671639275495575904288),(1978,1441187618040913952),(2008,119688268305299409180672066),(2033,227056064061505),(2037,19647332235236435579535368),(2060,108202661326193491427246103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2676430 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x230415b8db51191 0x4c00788c7018e 0xc2a5800b0062 0x3e024800b800e) (w 0x2402008c111109d 0xc0078011059a 0x13846fd400f8016 0x3c02484a90222)) (q (w 0x2492005c0030016 0x3f8c001400f800e 0x1fc00480d28023 0x3440068e568013) (w 0x1c240048107025e 0x12a40a580110eae 0x2c01889150006 0x26337800100fe))) (q (q (w 0xd640fa90191295 0x1fc0838093060e 0x364c58a3d0cde 0xc448a87250011) (w 0x12a40a588c51236 0x26024800b0006 0x2a4254810f0295 0xc48d8031122a)) (q (w 0x2c00488f71226 0x3ce40f74003800e 0x3a2c4924009819e 0x2e0038003120e) (w 0x12a40078dc11175 0x1c00189270016 0x4602a88c6801f 0x211a009c0350005)))) (q (q (q (w 0x6600380031c26 0x19bc5cd839111f1 0x6400186cb0d0e 0x1c007800b124a) (w 0x2e00380030022 0x213a007c1b90005 0xc031800f1d16 0x46230883a801f)) (q (w 0x4d200cc0c7119d 0x5e0018569002e 0x1e40d680d10011 0x2404073828b075a) (w 0x21400284ff0182 0x1b1409380150a6a 0x15a409a800b000e 0x62002c003002e))) (q (q (w 0x4d40078005030e 0x243a002c0030ad2 0x15a409a80050802 0x21f453640058006) (w 0xac02740099362 0x5609480531766 0x25c1bc8d43013d 0x17403982ef0646)) (q (w 0xd8c02980150226 0x19d402a8129119e 0x116464340158006 0x4345428009002f) (w 0x2fdc47287590eb6 0x5c6384019875a 0x1d6c141898b150a 0x4b45fb8a310eae))))) (q (q (q (q (w 0x5e1b1800b0546 0x1bdc38581fb0e11 0x36c2af815c803b 0x3c472857d002e) (w 0xa74278401786c6 0x23b47f581a7003a 0x321a00ec36300f2 0x262c54286bb0866)) (q (w 0x1ce465a87570eb6 0x1e4086887700ca 0x7e1b186870832 0x1c24046843312b9) (w 0x2c1d6813319b2 0x3ec414e8f408043 0x2c0108877003e 0x336200fc36300f2))) (q (q (w 0x7c2af808d02ba 0x144c00b801d01b6 0x3c03c88ed0a16 0x2c3438419075a) (w 0x34941418a30802f 0x21dc37187391a36 0x1de200ec363021a 0x1c2c38489b11316)) (q (w 0x36c1b1801d0266 0x3dd200ecb5f01aa 0x21dc00487390eb2 0xc9c3438419021a) (w 0x1e0a004c36314c6 0x4cc66c870b10fa 0x742af85590012 0x2d7c00c832701b6)))) (q (q (q (w 0x10641b1801714c6 0x23b434380030ad2 0x2c1d6800f00f2 0x154467828b002a) (w 0x49c00180e91202 0x3a2c17d8005001e 0xb425640058006 0x1b2c3378c4d1736)) (q (w 0x3c002890f000e 0x4c42740058006 0x33401381428013 0x28ec4a684df0962) (w 0x202c4d88a790002 0x2c2ae8c411012 0x5e44278111119e 0x24480800508ea))) (q (q (w 0x1b1402b86e68003 0x12a40018569026a 0x1400080710013 0x3c1c88900801f) (w 0x1400080090d0e 0xa000c003041a 0x28ea004c0010036 0x34079878701a2)) (q (w 0x21242c780a9020e 0xdbc33780310016 0x1daa007c00502f2 0x163c0548b8f001a) (w 0x2c1d6800502f2 0x384c534800e8017 0x19c0fb817908ea 0x4254866f0006)))))) (q (w 0x2322006c007000a 0x34008800b00aa 0x19bc709806703ee 0xc00080310012) (w 0x380050952 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h60 h63 h64 h78 h91 h92 h100 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z967 91),(R u101 Z1891 101),Z2770⟩,⟨⟨Z179,Z4008,Z179,Z179⟩,(R u21 Z1140 21),(R u121 Z2096 121),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u78 Z503 78),(R Z4121 u60 60),(R u78 Z503 78),(R u78 Z503 78)⟩,(R (R u91 Z1388 91) u92 92),(R u101 Z2322 101),Z3399⟩,⟨(R u15 Z748 15),Z1634,Z2482,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3905,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1933 101),(R Z2829 u56 56)⟩,⟨⟨(R Z323 u5 5),(R Z4031 u60 60),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1193,(R Z2166 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u91 Z554 91),Z4142,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1493 85),Z2358,Z3500⟩,⟨(R u78 Z817 78),(R u101 (R u65 Z1703 65) 101),Z2570,Z3739⟩⟩,⟨⟨⟨Z88,Z3929,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z421 1),Z4068,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1226 120),Z2218,Z3302⟩,⟨Z604,(R u78 Z1536 78),Z2382,Z3546⟩,⟨Z883,(R Z1760 u100 100),(R (R Z2618 u52 52) u59 59),Z3780⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R Z2035 u56 56),(R u121 Z2941 121)⟩,⟨⟨(R Z480 u14 14),Z4088,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1296,(R Z2271 u100 100),Z3323⟩,⟨(R u78 Z708 78),(R u63 Z1562 63),Z2409,Z3619⟩,⟨Z924,(R Z1813 u100 100),Z2682,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z979 91),(R u101 Z1896 101),(R Z2777 u56 56)⟩,⟨⟨(R Z191 u100 100),Z4014,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1145 21),(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨⟨(R u15 Z513 15),Z4126,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R u91 Z1392 91) u92 92),Z2332,Z3432⟩,⟨(R u15 Z783 15),(R Z1654 u92 92),Z2486,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3910,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u101 Z1938 101),(R Z2858 u127 127)⟩,⟨⟨Z360,Z4037,Z360,Z360⟩,Z1213,Z2170,(R Z3205 u122 122)⟩,⟨⟨Z566,Z4148,Z566,Z566⟩,Z1507,(R u78 Z2365 78),Z3508⟩,⟨Z821,(R u36 Z1724 36),Z2583,Z3749⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3933,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z446 65),Z4072,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,Z2222,Z3306⟩,⟨(R Z614 u92 92),(R u78 Z1540 78),Z2387,Z3564⟩,⟨Z897,(R u36 Z1770 36),Z2636,Z3786⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3996,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1106 85),(R u120 Z2051 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z488,Z4093,Z488,Z488⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2278 37),Z3331⟩,⟨(R u78 Z712 78),(R u91 Z1580 91),Z2435,Z3651⟩,⟨Z929,(R u36 Z1825 36),(R u120 Z2691 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u37 Z1906 37),(R u120 Z2793 120)⟩,⟨⟨(R u78 Z284 78),Z4021,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨Z521,Z4131,Z521,Z521⟩,(R u21 Z1458 21),Z2343,Z3437⟩,⟨(R u15 Z787 15),(R Z1658 u92 92),(R u121 Z2516 121),Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1037 u92 92),(R u37 Z1960 37),(R u120 Z2894 120)⟩,⟨⟨Z402,Z4042,Z402,Z402⟩,(R u120 Z1218 120),(R (R Z2194 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4156 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1518,Z2369,Z3514⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1728 36),(R Z2591 u122 122),Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3938,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1069 85),(R u101 Z1999 101),(R u57 Z2928 57)⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,(R u121 (R u91 Z1265 91) 121),Z2255,(R u120 Z3310 120)⟩,⟨Z618,Z1544,(R u15 Z2391 15),Z3570⟩,⟨Z903,(R u36 Z1775 36),Z2644,Z3792⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4000,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1111 85),(R Z2059 u100 100),(R u121 Z3039 121)⟩,⟨⟨Z495,Z4099,Z495,Z495⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2304 101),Z3338⟩,⟨(R u78 Z720 78),Z1608,(R Z2457 u44 44),Z3656⟩,⟨Z933,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1911 37),Z2806⟩,⟨⟨Z289,Z4026,Z289,Z289⟩,(R u85 Z1170 85),Z2145,Z3158⟩,⟨⟨Z542,Z4136,Z542,Z542⟩,(R u85 Z1482 85),(R Z2353 u14 14),Z3449⟩,⟨Z797,(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u52 52) u58 58),Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),(R u37 Z1970 37),(R u120 Z2903 120)⟩,⟨⟨Z406,(R Z4047 u60 60),Z406,Z406⟩,Z1222,Z2201,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z596,(R Z4165 u60 60),Z596,Z596⟩,(R u78 Z1529 78),(R u78 Z2373 78),Z3521⟩,⟨(R u85 (R u65 Z862 65) 85),Z1755,Z2606,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R u36 Z2018 36),(R u121 Z2937 121)⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,(R u121 (R u91 Z1277 91) 121),Z2262,Z3319⟩,⟨(R (R Z670 u69 69) u79 79),Z1553,(R u63 (R u15 Z2398 15) 63),Z3615⟩,⟨Z920,Z1808,Z2675,Z3816⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4004,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1130 21),(R u57 Z2074 57),Z3095⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2313 101),Z3375⟩,⟨(R u15 Z730 15),(R (R Z1629 u28 28) u64 64),Z2470,Z3663⟩,⟨Z946,(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,Z969,(R u101 Z1892 101),Z2771⟩,⟨⟨Z181,(R Z4011 u60 60),Z181,Z181⟩,(R u21 Z1142 21),(R u121 Z2100 121),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u78 Z504 78),Z4122,(R u78 Z504 78),(R u78 Z504 78)⟩,(R (R u91 Z1389 91) u92 92),Z2325,Z3412⟩,⟨(R u15 Z749 15),Z1635,Z2483,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1016,(R u101 Z1934 101),(R u120 Z2838 120)⟩,⟨⟨Z336,Z4032,Z336,Z336⟩,Z1199,(R Z2167 u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u91 Z558 91),Z4143,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1500,(R u78 Z2359 78),Z3501⟩,⟨(R u78 Z818 78),(R u101 (R u65 Z1704 65) 101),Z2573,Z3742⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u120 Z2910 120)⟩,⟨⟨(R u65 Z434 65),Z4069,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1227 120),Z2219,Z3303⟩,⟨Z606,Z1537,Z2383,Z3551⟩,⟨Z894,(R Z1761 u100 100),(R (R Z2619 u52 52) u59 59),Z3782⟩⟩,⟨⟨⟨Z139,Z3991,Z139,Z139⟩,(R u21 Z1085 21),(R u120 Z2045 120),(R u121 Z2942 121)⟩,⟨⟨(R Z481 u14 14),Z4089,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1305,(R Z2273 u100 100),Z3325⟩,⟨(R u78 Z709 78),(R u63 (R u15 Z1563 15) 63),Z2413,Z3620⟩,⟨Z925,(R Z1814 u100 100),(R u120 Z2684 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z980 91),(R u101 Z1898 101),(R u120 Z2790 120)⟩,⟨⟨Z247,Z4017,Z247,Z247⟩,(R u85 Z1156 85),Z2112,(R u57 Z3112 57)⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,(R u91 Z1393 91),Z2335,Z3433⟩,⟨(R u15 Z784 15),(R Z1655 u92 92),Z2487,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3911,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,Z1957,(R u120 Z2886 120)⟩,⟨⟨Z375,Z4039,Z375,Z375⟩,(R u120 Z1215 120),Z2188,(R Z3206 u122 122)⟩,⟨⟨(R Z586 u28 28),Z4149,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1511,Z2366,Z3509⟩,⟨Z822,(R u36 Z1725 36),Z2586,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1065 85),(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z447 65),Z4073,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1242 57),Z2250,(R u120 Z3307 120)⟩,⟨(R Z615 u92 92),Z1541,(R u63 Z2388 63),Z3566⟩,⟨Z898,(R u36 Z1771 36),Z2639,Z3787⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3997,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1107 85),Z2052,(R u121 Z3027 121)⟩,⟨⟨Z489,Z4094,Z489,Z489⟩,(R Z1313 u58 58),(R u37 Z2285 37),Z3333⟩,⟨(R u78 Z713 78),(R u91 Z1584 91),Z2437,Z3652⟩,⟨Z930,(R u36 Z1831 36),(R Z2697 u100 100),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,(R u37 Z1907 37),(R u120 Z2794 120)⟩,⟨⟨Z285,Z4023,Z285,Z285⟩,(R u85 Z1167 85),(R (R Z2140 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨(R u15 Z525 15),Z4133,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u21 Z1461 21),Z2346,Z3439⟩,⟨Z794,Z1659,Z2537,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3920,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1039 u92 92),(R u37 Z1961 37),(R u120 Z2897 120)⟩,⟨⟨Z403,Z4043,Z403,Z403⟩,Z1219,(R (R Z2195 u44 44) u59 59),(R u63 Z3231 63)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4157 u60 60),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1521 u14 14),(R u78 Z2370 78),Z3515⟩,⟨(R u21 (R u1 Z842 1) 21),Z1729,(R Z2592 u122 122),Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1073 85),(R u101 Z2000 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z462,Z4081,Z462,Z462⟩,(R u121 Z1268 121),Z2256,(R Z3313 u127 127)⟩,⟨(R (R Z643 u5 5) u14 14),(R u78 Z1545 78),(R u63 (R u15 Z2392 15) 63),Z3598⟩,⟨Z904,Z1782,Z2645,Z3810⟩⟩,⟨⟨⟨Z158,Z4001,Z158,Z158⟩,(R u85 Z1112 85),Z2064,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z496 78),Z4100,(R u78 Z496 78),(R u78 Z496 78)⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2307 101),Z3339⟩,⟨(R u78 Z721 78),Z1609,(R (R Z2458 u44 44) u64 64),Z3658⟩,⟨Z934,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u37 (R u21 Z2719 21) 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3901,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1012 u52 52),(R u37 Z1913 37),(R u63 Z2823 63)⟩,⟨⟨(R u78 Z290 78),Z4027,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1182,Z2154,Z3166⟩,⟨⟨(R u91 Z546 91),(R Z4138 u60 60),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u85 Z1487 85),(R Z2354 u14 14),Z3460⟩,⟨(R u78 Z814 78),(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u52 52) u58 58),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3925,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),(R u37 Z1971 37),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z408 1),Z4048,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1223 120),Z2203,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z598,Z1530,(R u78 Z2374 78),Z3524⟩,⟨(R u85 (R u65 Z868 65) 85),Z1756,(R (R Z2615 u52 52) u59 59),Z3775⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3987,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R u36 Z2022 36),(R u121 Z2938 121)⟩,⟨⟨Z474,Z4085,Z474,Z474⟩,(R u121 Z1280 121),Z2265,Z3320⟩,⟨(R u78 Z698 78),(R u15 Z1556 15),(R u63 Z2399 63),Z3616⟩,⟨Z921,Z1809,Z2677,Z3817⟩⟩,⟨⟨⟨Z172,Z4005,Z172,Z172⟩,(R u21 Z1131 21),(R u57 Z2076 57),(R Z3099 u122 122)⟩,⟨⟨Z500,Z4117,Z500,Z500⟩,(R u91 Z1378 91),(R u101 Z2316 101),Z3380⟩,⟨(R u15 Z741 15),(R Z1630 u64 64),Z2474,Z3665⟩,⟨Z955,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z970 91),(R u101 Z1894 101),Z2773⟩,⟨⟨Z184,(R Z4012 u60 60),Z184,Z184⟩,(R u21 Z1143 21),(R u121 Z2102 121),Z3105⟩,⟨⟨Z505,Z4124,Z505,Z505⟩,(R (R u91 Z1390 91) u92 92),Z2329,Z3417⟩,⟨Z777,Z1641,Z2484,Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3908,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1019,(R u101 Z1936 101),(R u120 Z2839 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4035,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1205 u56 56),(R Z2168 u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z560 u79 79),(R Z4145 u60 60),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1501,Z2361,Z3505⟩,⟨(R u78 Z819 78),Z1712,Z2579,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3931,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1061 85),(R u101 Z1987 101),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z441 65),Z4070,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1228 120),Z2220,(R u120 Z3304 120)⟩,⟨(R Z612 u92 92),(R u78 Z1538 78),(R u63 Z2385 63),Z3557⟩,⟨Z895,(R Z1762 u100 100),Z2623,Z3783⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,(R u85 Z1103 85),Z2046,(R u121 Z2943 121)⟩,⟨⟨(R Z484 u14 14),Z4090,(R Z484 u14 14),(R Z484 u14 14)⟩,(R (R Z1310 u28 28) u58 58),(R Z2274 u100 100),Z3327⟩,⟨(R u78 Z710 78),(R u63 (R u15 Z1569 15) 63),(R (R Z2432 u79 79) u127 127),Z3639⟩,⟨Z926,(R u36 Z1819 36),(R u120 Z2686 120),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z982 91),(R u101 Z1901 101),(R u120 Z2791 120)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4019,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u85 Z1157 85),Z2117,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u15 Z517 15),Z4128,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u21 Z1449 21),Z2340,Z3434⟩,⟨(R u15 Z785 15),Z1656,Z2488,Z3712⟩⟩,⟨⟨⟨Z61,Z3913,Z61,Z61⟩,Z1028,Z1958,(R u120 Z2887 120)⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,Z1216,(R (R Z2191 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨⟨(R Z587 u44 44),(R Z4151 u60 60),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1513,Z2367,Z3510⟩,⟨Z823,(R u36 Z1726 36),(R Z2588 u122 122),Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z450 65),Z4074,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1245 57),Z2252,(R u120 Z3308 120)⟩,⟨(R Z616 u92 92),(R u78 Z1542 78),(R u15 Z2389 15),Z3568⟩,⟨Z899,(R u36 Z1773 36),Z2641,Z3789⟩⟩,⟨⟨⟨Z155,Z3998,Z155,Z155⟩,(R u85 Z1108 85),(R u120 Z2053 120),(R u121 Z3028 121)⟩,⟨⟨(R u78 Z491 78),(R Z4097 u60 60),(R u78 Z491 78),(R u78 Z491 78)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2287 37),Z3335⟩,⟨(R u78 Z718 78),(R (R Z1603 u79 79) u127 127),Z2444,Z3653⟩,⟨Z931,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2700,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,(R u37 Z1908 37),Z2797⟩,⟨⟨(R u78 Z287 78),Z4024,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1168 85),(R (R Z2141 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨(R u15 Z530 15),Z4134,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u85 Z1475 85),(R Z2351 u14 14),Z3445⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),Z2541,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3921,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1040 u92 92),(R u37 Z1962 37),(R u120 Z2900 120)⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,Z1220,Z2198,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4158,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1525 u14 14),(R u78 Z2371 78),Z3517⟩,⟨(R u21 (R u1 Z847 1) 21),Z1732,(R Z2593 u122 122),Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2011,(R u121 Z2935 121)⟩,⟨⟨Z463,Z4082,Z463,Z463⟩,(R u121 Z1271 121),Z2259,Z3317⟩,⟨(R u78 Z650 78),(R u78 Z1546 78),(R u63 Z2394 63),Z3613⟩,⟨Z906,Z1785,Z2646,Z3811⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4002,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1128,(R u57 Z2067 57),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z497 78),Z4114,(R u78 Z497 78),(R u78 Z497 78)⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2310 101),Z3340⟩,⟨(R u78 Z722 78),(R Z1627 u28 28),(R (R Z2460 u44 44) u64 64),Z3660⟩,⟨Z936,(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37),Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3903,Z35,Z35⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1915 37),(R u63 Z2824 63)⟩,⟨⟨(R Z296 u69 69),Z4028,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1187,Z2158,Z3178⟩,⟨⟨Z547,Z4139,Z547,Z547⟩,(R u85 Z1488 85),(R Z2355 u14 14),Z3467⟩,⟨(R u78 Z815 78),(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u52 52) u58 58),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3926,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1050 21),(R u37 Z1972 37),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z417 1),Z4065,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1224 120),Z2205,(R u63 (R Z3237 u59 59) 63)⟩,⟨Z600,(R u78 Z1532 78),(R u78 Z2375 78),Z3525⟩,⟨(R u85 (R u65 Z873 65) 85),Z1757,(R (R Z2616 u52 52) u59 59),Z3776⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3988,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1079 21),(R u36 Z2024 36),(R u121 Z2939 121)⟩,⟨⟨Z475,Z4086,Z475,Z475⟩,Z1288,Z2268,Z3321⟩,⟨(R u78 Z700 78),(R u63 Z1557 63),(R u63 (R u15 Z2401 15) 63),Z3617⟩,⟨Z922,Z1810,(R u120 Z2678 120),Z3820⟩⟩,⟨⟨⟨Z175,Z4006,Z175,Z175⟩,(R u21 Z1132 21),(R u57 Z2080 57),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z501,Z4118,Z501,Z501⟩,(R u91 Z1379 91),(R u101 Z2317 101),Z3384⟩,⟨(R u15 Z746 15),(R (R Z1631 u28 28) u64 64),Z2478,Z3666⟩,⟨(R Z957 u27 27),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z971 91),(R u101 Z1895 101),(R Z2776 u56 56)⟩,⟨⟨(R Z190 u100 100),Z4013,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1144 21),(R u121 Z2106 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,(R (R u91 Z1391 91) u92 92),Z2330,Z3420⟩,⟨(R u15 Z782 15),(R Z1653 u92 92),Z2485,Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,(R u101 Z1937 101),(R u120 Z2842 120)⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,(R Z1206 u56 56),(R Z2169 u122 122),Z3200⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,Z1504,(R u78 Z2362 78),Z3506⟩,⟨Z820,(R u36 Z1723 36),Z2580,Z3747⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3932,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1062 85),(R u101 Z1988 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z443 65),Z4071,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1229,Z2221,(R u120 Z3305 120)⟩,⟨Z613,Z1539,(R u15 Z2386 15),Z3563⟩,⟨Z896,Z1765,Z2630,Z3784⟩⟩,⟨⟨⟨Z149,Z3995,Z149,Z149⟩,(R u85 Z1104 85),(R u120 Z2047 120),(R u121 Z2944 121)⟩,⟨⟨(R u78 Z486 78),Z4092,(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R Z1311 u28 28) u58 58),Z2276,Z3328⟩,⟨(R u78 Z711 78),(R u63 (R u15 Z1573 15) 63),(R (R Z2434 u79 79) u127 127),Z3641⟩,⟨Z927,(R u36 Z1822 36),Z2688,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u101 (R Z1904 u69 69) 101),(R u120 Z2792 120)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4020,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1158 85),Z2135,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u15 Z519 15),(R Z4130 u60 60),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u21 Z1455 21),Z2341,Z3436⟩,⟨(R u15 Z786 15),(R Z1657 u92 92),(R u57 Z2490 57),Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3915 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1036 u92 92),(R u37 Z1959 37),(R u120 Z2893 120)⟩,⟨⟨Z401,Z4041,Z401,Z401⟩,(R u120 Z1217 120),(R (R Z2193 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4152,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1515,(R u78 Z2368 78),Z3512⟩,⟨Z830,(R u36 Z1727 36),(R Z2589 u122 122),Z3759⟩⟩,⟨⟨⟨Z113,(R Z3937 u60 60),Z113,Z113⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨⟨Z455,(R Z4076 u60 60),Z455,Z455⟩,(R Z1256 u27 27),Z2253,Z3309⟩,⟨(R Z617 u92 92),(R u78 Z1543 78),(R u63 Z2390 63),Z3569⟩,⟨Z901,(R u36 Z1774 36),Z2642,Z3791⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3999,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1109 85),(R u120 Z2057 120),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u78 Z492 78),(R Z4098 u60 60),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1331,Z2299,Z3337⟩,⟨(R u78 Z719 78),Z1606,(R (R Z2456 u44 44) u64 64),Z3654⟩,⟨Z932,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u37 (R u21 Z2710 21) 37),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1010 u28 28),(R u37 Z1910 37),Z2804⟩,⟨⟨(R u78 Z288 78),Z4025,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1169 85),(R (R Z2143 u44 44) u58 58),(R Z3155 u127 127)⟩,⟨⟨(R u91 Z541 91),Z4135,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1481 85),(R Z2352 u14 14),Z3446⟩,⟨Z796,(R u37 (R u1 Z1672 1) 37),Z2560,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3922,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1041 u92 92),(R u37 Z1969 37),(R u120 Z2902 120)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,(R u120 Z1221 120),Z2200,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z595,Z4159,Z595,Z595⟩,Z1527,Z2372,Z3519⟩,⟨(R u21 (R u1 Z849 1) 21),Z1737,Z2594,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u36 Z2016 36),(R u121 Z2936 121)⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,(R u121 (R u91 Z1274 91) 121),Z2261,Z3318⟩,⟨(R u78 Z651 78),Z1548,(R u15 Z2395 15),Z3614⟩,⟨Z908,Z1791,(R u120 Z2674 120),Z3813⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4003,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1129,(R u57 Z2070 57),Z3084⟩,⟨⟨(R u78 Z498 78),Z4115,(R u78 Z498 78),(R u78 Z498 78)⟩,(R Z1339 u122 122),(R u101 Z2311 101),Z3341⟩,⟨(R u78 Z723 78),(R (R Z1628 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨Z943,(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3904,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1932 101),(R u63 Z2826 63)⟩,⟨⟨(R u15 Z308 15),Z4029,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1190,(R Z2164 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u91 Z548 91),Z4141,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u85 Z1490 85),Z2356,Z3491⟩,⟨(R u78 Z816 78),(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u52 52) u58 58),Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3927,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1053 21),(R u37 Z1974 37),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z420 1),Z4066,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1225,Z2217,(R u120 Z3301 120)⟩,⟨Z602,Z1533,Z2376,Z3545⟩,⟨(R u85 (R u65 Z875 65) 85),Z1758,(R Z2617 u52 52),Z3778⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3989,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u36 Z2029 36),(R u121 Z2940 121)⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,Z1294,(R Z2270 u100 100),Z3322⟩,⟨(R u78 Z701 78),(R u15 Z1561 15),(R u63 (R u15 Z2402 15) 63),Z3618⟩,⟨Z923,Z1811,(R u120 Z2680 120),Z3821⟩⟩,⟨⟨⟨Z178,Z4007,Z178,Z178⟩,(R u21 Z1133 21),(R u121 Z2093 121),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R u78 Z502 78),Z4119,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u91 Z1384 91),(R u101 Z2320 101),Z3390⟩,⟨(R u15 Z747 15),(R (R Z1632 u28 28) u64 64),Z2479,Z3668⟩,⟨(R Z962 u27 27),(R u101 Z1890 101),Z2753,Z3877⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
