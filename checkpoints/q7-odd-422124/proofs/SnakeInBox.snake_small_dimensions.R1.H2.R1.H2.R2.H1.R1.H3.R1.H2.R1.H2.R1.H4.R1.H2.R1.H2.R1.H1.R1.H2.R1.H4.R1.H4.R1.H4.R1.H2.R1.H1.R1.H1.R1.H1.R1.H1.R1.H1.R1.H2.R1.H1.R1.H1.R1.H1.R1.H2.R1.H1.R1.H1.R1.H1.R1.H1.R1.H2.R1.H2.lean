import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2027611 : Store4 := (node (node (node (node (node (lf 57349) (lf 139101174472891) (lf 141304224653533) (lf 57349)) (node (lf 10403111059) (lf 1794255) (lf 3342701) (lf 10403111059)) (node (lf 1297089471455625232) (lf 16846135515) (lf 123157382692916) (lf 1297089471455625232)) (node (lf 11745419407) (lf 139104127590573) (lf 11745419407) (lf 11745419407))) (node (node (lf 13221568645) (lf 1564735) (lf 17249050817) (lf 13221568645)) (node (lf 99516339626117) (lf 5436465223) (lf 105563317338136) (lf 99516339626117)) (node (lf 125906229436549) (lf 139103053652125) (lf 138551351017536) (lf 125906229436549)) (node (lf 106114751733905) (lf 141303419363537) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 13356032135) (lf 9445602264933595545776) (lf 3178773) (lf 13356032135)) (node (lf 14429642899) (lf 1080987069898670284) (lf 1867932) (lf 14429642899)) (node (lf 828759099802173576) (lf 140752589652184) (lf 15436791894) (lf 828759099802173576)) (node (lf 32988905898004) (lf 2007219) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 9731956871) (lf 1630279) (lf 3309867) (lf 9731956871)) (node (lf 120409073885339) (lf 51682885648454) (lf 12080971828) (lf 120409073885339)) (node (lf 11879686309) (lf 893035) (lf 1925350) (lf 11879686309)) (node (lf 1531963) (lf 2023639) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1161947396767268868) (lf 106115557138605) (lf 9445872513900345000124) (lf 1161947396767268868)) (node (lf 46730922074131) (lf 5436448837) (lf 3219847) (lf 46730922074131)) (node (lf 811043) (lf 53332555817045) (lf 15772057652) (lf 811043)) (node (lf 16040452239) (lf 9298226494919463764140) (lf 16040452239) (lf 16040452239))) (node (node (lf 13221798021) (lf 12953575611) (lf 141304224686305) (lf 13221798021)) (node (lf 47830433718291) (lf 14027448463) (lf 15302066200) (lf 47830433718291)) (node (lf 96218610196615) (lf 1135030266232406172) (lf 1884355) (lf 96218610196615)) (node (lf 1466419) (lf 1085498367919390896) (lf 1466419) (lf 1466419))) (node (node (lf 92918464454791) (lf 1153027620096901296) (lf 3211553) (lf 92918464454791)) (node (lf 13745371906056) (lf 5704933395) (lf 1376291) (lf 13745371906056)) (node (lf 1925293) (lf 15504023779) (lf 138552827412566) (lf 1925293)) (node (lf 9002839869819446395028) (lf 2023603) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 11745222791) (lf 127008023044231) (lf 3244363) (lf 11745222791)) (node (lf 846763051944411276) (lf 135804250415303) (lf 14362673238) (lf 846763051944411276)) (node (lf 12684992653) (lf 1958123) (lf 16912449643) (lf 12684992653)) (node (lf 12819325083) (lf 8389615675) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 1597587) (lf 139101174472877) (lf 140754267586798) (lf 1597587)) (node (lf 46732801122309) (lf 14832771277) (lf 98965710602256) (lf 46732801122309)) (node (lf 95119098552453) (lf 68725718556749) (lf 12885590080) (lf 95119098552453)) (node (lf 132503030849705) (lf 16175194319) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 4764803079) (lf 1564847) (lf 3187075) (lf 4764803079)) (node (lf 5838659603) (lf 1712209) (lf 138548666662936) (lf 5838659603)) (node (lf 126455515504774) (lf 1843297) (lf 15033172052) (lf 126455515504774)) (node (lf 12148170899) (lf 1007699) (lf 12148170899) (lf 12148170899))) (node (node (lf 92919001325701) (lf 1859779) (lf 3162407) (lf 92919001325701)) (node (lf 828746454143238280) (lf 981902380672499858) (lf 688163) (lf 828746454143238280)) (node (lf 128655344124076) (lf 1099004218327990436) (lf 15772418144) (lf 128655344124076)) (node (lf 4161159190) (lf 1859795) (lf 4161159190) (lf 4161159190))) (node (node (lf 1187857) (lf 5436399625) (lf 3277149) (lf 1187857)) (node (lf 990895282651824268) (lf 1108004270018969750) (lf 1376363) (lf 990895282651824268)) (node (lf 1433647) (lf 1639370194860736556) (lf 1433647) (lf 1433647)) (node (lf 35738222026805) (lf 16980598971) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 2483200005) (lf 139100905971869) (lf 140753999085758) (lf 2483200005)) (node (lf 99516071190675) (lf 13758931085) (lf 10470227992) (lf 99516071190675)) (node (lf 125905424130181) (lf 139103053766813) (lf 15436611648) (lf 125905424130181)) (node (lf 97318390276241) (lf 16040911023) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 11208302727) (lf 35738289143840) (lf 3260675) (lf 11208302727)) (node (lf 118207768879251) (lf 132506252353743) (lf 12886179904) (lf 118207768879251)) (node (lf 6789194545579406164104) (lf 53332622835744) (lf 1966164) (lf 6789194545579406164104)) (node (lf 33538661720085) (lf 2023669) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 112710479126669) (lf 125907840311429) (lf 3162411) (lf 112710479126669)) (node (lf 972878684850651272) (lf 46734747664404) (lf 1884195) (lf 972878684850651272)) (node (lf 7315267629) (lf 1108016365720846534) (lf 1867883) (lf 7315267629)) (node (lf 101716973658265) (lf 16980549861) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 936845489248256136) (lf 1486246157188972620) (lf 3309923) (lf 936845489248256136)) (node (lf 12751913102) (lf 15034163352) (lf 105565196386356) (lf 12751913102)) (node (lf 11879702695) (lf 139104396091597) (lf 11879702695) (lf 11879702695)) (node (lf 68723839311917) (lf 68727664902236) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 155655) (lf 103916399665309) (lf 139104127525053) (lf 155655)) (node (lf 12013756563) (lf 1925327) (lf 3285391) (lf 12013756563)) (node (lf 303139) (lf 14832853147) (lf 15302295604) (lf 303139)) (node (lf 16040452263) (lf 130307497500845) (lf 16040452263) (lf 16040452263))) (node (node (lf 13221601413) (lf 4362592315) (lf 17248952545) (lf 13221601413)) (node (lf 810731505810817156) (lf 6376005711) (lf 10201235480) (lf 810731505810817156)) (node (lf 810742502202318980) (lf 1135030266232520908) (lf 14362894422) (lf 810742502202318980)) (node (lf 132504104607913) (lf 141303419117745) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 1677795335) (lf 1153027620231151800) (lf 3293461) (lf 1677795335)) (node (lf 14429642887) (lf 1008921229322190992) (lf 1884316) (lf 14429642887)) (node (lf 828759099802157192) (lf 140752589652176) (lf 14362173526) (lf 828759099802157192)) (node (lf 6936804533563976614036) (lf 2056439) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 113809185431687) (lf 127008023109831) (lf 3326251) (lf 113809185431687)) (node (lf 14698111123) (lf 51682885648406) (lf 12886278208) (lf 14698111123)) (node (lf 12685025453) (lf 876643) (lf 1966310) (lf 12685025453)) (node (lf 4228358203) (lf 16577781975) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1106053) (lf 106115557138589) (lf 9445872513899808129212) (lf 1106053)) (node (lf 46732801122323) (lf 6241787981) (lf 3342715) (lf 46732801122323)) (node (lf 1351717) (lf 68725718605909) (lf 16107601972) (lf 1351717)) (node (lf 1450033) (lf 16175194343) (lf 1450033) (lf 1450033))) (node (node (lf 7231862348606289805445) (lf 12953575599) (lf 141304224555201) (lf 7231862348606289805445)) (node (lf 1677910023) (lf 16040714439) (lf 15436283928) (lf 1677910023)) (node (lf 127005338443943) (lf 53332690034775) (lf 1966275) (lf 127005338443943)) (node (lf 434227) (lf 9445818464107209818288) (lf 434227) (lf 434227))) (node (node (lf 92919001325703) (lf 1614019) (lf 3178789) (lf 92919001325703)) (node (lf 17593863946248) (lf 5839151123) (lf 12080021539) (lf 17593863946248)) (node (lf 1532079) (lf 1099008066820260036) (lf 15302656096) (lf 1532079)) (node (lf 9002857884217955877012) (lf 2056419) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 13892706439) (lf 963883583311200390) (lf 3260747) (lf 13892706439)) (node (lf 990878240020267148) (lf 1108004270019068102) (lf 15033761888) (lf 990878240020267148)) (node (lf 15906349229) (lf 1925347) (lf 16913399932) (lf 15906349229)) (node (lf 12550824091) (lf 13946297033705294348346) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 106662426886276) (lf 139101174472861) (lf 1153058960071049406) (lf 106662426886276)) (node (lf 10182836929063844724740) (lf 15906513101) (lf 105562780467216) (lf 10182836929063844724740)) (node (lf 125905692598437) (lf 12839492372788973043788) (lf 117660629778496) (lf 125905692598437)) (node (lf 132504104607919) (lf 16175194287) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 2617434119) (lf 1581121) (lf 3195139) (lf 2617434119)) (node (lf 5838659591) (lf 6510223439) (lf 1277987) (lf 5838659591)) (node (lf 97318121824421) (lf 53332690051105) (lf 1867860) (lf 97318121824421)) (node (lf 12550824083) (lf 1007667) (lf 12550824083) (lf 12550824083))) (node (node (lf 92919001391241) (lf 1613893) (lf 3211559) (lf 92919001391241)) (node (lf 972861642219094152) (lf 51132995510293) (lf 14362001443) (lf 972861642219094152)) (node (lf 1417261) (lf 9003074083391570215076) (lf 16107962464) (lf 1417261)) (node (lf 3355754518) (lf 1859763) (lf 3355754518) (lf 3355754518))) (node (node (lf 114908697059469) (lf 581641) (lf 3211615) (lf 114908697059469)) (node (lf 10335993998) (lf 1108003719927611542) (lf 1925288) (lf 10335993998)) (node (lf 3288719399) (lf 139104396091621) (lf 3288719399) (lf 3288719399)) (node (lf 68723839311931) (lf 2056411) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 4630683653) (lf 139100905906333) (lf 137455464202430) (lf 4630683653)) (node (lf 99516339626131) (lf 15906611405) (lf 10200834072) (lf 99516339626131)) (node (lf 99517413499013) (lf 139103322218701) (lf 12885778496) (lf 99517413499013)) (node (lf 132503030833321) (lf 16040714415) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 11208351879) (lf 35738289045536) (lf 3293443) (lf 11208351879)) (node (lf 10268893319) (lf 132505178595473) (lf 1278036) (lf 10268893319)) (node (lf 828759099802173604) (lf 53332488618016) (lf 16912449620) (lf 828759099802173604)) (node (lf 32988906012708) (lf 2056437) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 95118293049477) (lf 125358017388738) (lf 3195179) (lf 95118293049477)) (node (lf 10537361555) (lf 50583239688212) (lf 1925155) (lf 10537361555)) (node (lf 4094009381) (lf 1108016365720846502) (lf 1925348) (lf 4094009381)) (node (lf 106115288604825) (lf 16980549813) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 936845489248239752) (lf 1695949) (lf 3342691) (lf 936845489248239752)) (node (lf 53328528744465) (lf 1794139) (lf 13087703092) (lf 53328528744465)) (node (lf 12819243183) (lf 139104396091565) (lf 12819243183) (lf 12819243183)) (node (lf 68723570810925) (lf 68727664902204) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 286727) (lf 139100906021045) (lf 9445872513900345131228) (lf 286727)) (node (lf 7748434236364146507923) (lf 1794243) (lf 3252619) (lf 7748434236364146507923)) (node (lf 319523) (lf 1126020867820241050) (lf 15436513332) (lf 319523)) (node (lf 12819226767) (lf 8855504637150434525356) (lf 12819226767) (lf 12819226767))) (node (node (lf 11074183301) (lf 4362592303) (lf 17248952513) (lf 11074183301)) (node (lf 1237015) (lf 14027448519) (lf 117657945423896) (lf 1237015)) (node (lf 1368103) (lf 1135030266232520860) (lf 15033983072) (lf 1368103)) (node (lf 132503030800529) (lf 1153054011731837136) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1677795333) (lf 1153027620231151792) (lf 3277079) (lf 1677795333)) (node (lf 1253401) (lf 5839167571) (lf 1966236) (lf 1253401)) (node (lf 10994736881380318609442) (lf 140752589619408) (lf 15772336214) (lf 10994736881380318609442)) (node (lf 9002857885867424759972) (lf 2023651) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 11745239183) (lf 118211393151111) (lf 3277119) (lf 11745239183)) (node (lf 14698373275) (lf 47834259308566) (lf 1597608) (lf 14698373275)) (node (lf 15906250925) (lf 1007723) (lf 16913318012) (lf 15906250925)) (node (lf 12819341499) (lf 2056315) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 1597573) (lf 139101174472885) (lf 9335178535360133824700) (lf 1597573)) (node (lf 46730922074117) (lf 7315529805) (lf 10470162448) (lf 46730922074117)) (node (lf 1315075282931302404) (lf 53332555767885) (lf 138550545711156) (lf 1315075282931302404)) (node (lf 106114751783081) (lf 132507192058063) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 1105927) (lf 1581247) (lf 1157563658807279808) (lf 1105927)) (node (lf 47830433718279) (lf 13893165199) (lf 10201423896) (lf 47830433718279)) (node (lf 127004935774343) (lf 53332690001999) (lf 16913031292) (lf 127004935774343)) (node (lf 417811) (lf 1153054011731607728) (lf 417811) (lf 417811))) (node (node (lf 84122371432581) (lf 1630403) (lf 3227941) (lf 84122371432581)) (node (lf 17593863929864) (lf 14698602707) (lf 12885426211) (lf 17593863929864)) (node (lf 1925295) (lf 1099008066820260004) (lf 15436873824) (lf 1925295)) (node (lf 9002857885867424645268) (lf 2056403) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 13892968591) (lf 1035941177349128326) (lf 3293515) (lf 13892968591)) (node (lf 990895282651873428) (lf 972895731106496662) (lf 1867944) (lf 990895282651873428)) (node (lf 15906218125) (lf 2056427) (lf 15906218125) (lf 15906218125)) (node (lf 9224227824150620029082) (lf 2072827) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 1089541) (lf 103915996946589) (lf 140754267586750) (lf 1089541)) (node (lf 10182981044251920580612) (lf 14832738501) (lf 15302000656) (lf 10182981044251920580612)) (node (lf 99517145063557) (lf 139103322218715) (lf 123158187999296) (lf 99517145063557)) (node (lf 132503030849681) (lf 132507191861423) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 4764917767) (lf 35738356260897) (lf 3227907) (lf 4764917767)) (node (lf 10256777027746147745798) (lf 6510223437) (lf 1376412) (lf 10256777027746147745798)) (node (lf 101716168335525) (lf 53332622934096) (lf 1884244) (lf 101716168335525)) (node (lf 102266662445202) (lf 679987) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 86321394720901) (lf 5704884293) (lf 3227943) (lf 86321394720901)) (node (lf 972878684850667668) (lf 50583239802948) (lf 15033172003) (lf 972878684850667668)) (node (lf 3288703013) (lf 1099008066820014244) (lf 138553498501216) (lf 3288703013)) (node (lf 4161060886) (lf 1728691) (lf 4161060886) (lf 4161060886))) (node (node (lf 114908697059465) (lf 663621) (lf 3318163) (lf 114908697059465)) (node (lf 12751945878) (lf 123709622509721) (lf 1966248) (lf 12751945878)) (node (lf 4228259887) (lf 132507057823949) (lf 4228259887) (lf 4228259887)) (node (lf 35738221977645) (lf 2056379) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 4630814725) (lf 7084401006900703232156) (lf 17249050865) (lf 4630814725)) (node (lf 86321931657349) (lf 15906480269) (lf 11275534360) (lf 86321931657349)) (node (lf 125906229502117) (lf 123709890863261) (lf 15772155968) (lf 125906229502117)) (node (lf 132504104607917) (lf 8855513644349823500462) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 13355835527) (lf 35738154827808) (lf 3326211) (lf 13355835527)) (node (lf 14429659287) (lf 132506252353741) (lf 14362574934) (lf 14429659287)) (node (lf 792726454291169416) (lf 123709890961617) (lf 123159664394326) (lf 792726454291169416)) (node (lf 32988906012692) (lf 2007267) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 112710479093893) (lf 112163408068740) (lf 3244331) (lf 112710479093893)) (node (lf 12550643867) (lf 1761367) (lf 1966115) (lf 12550643867)) (node (lf 7315234853) (lf 1108012517094375590) (lf 1966308) (lf 7315234853)) (node (lf 105565532881048) (lf 16443547829) (lf 105565532881048) (lf 105565532881048))) (node (node (lf 1543675923) (lf 1679555) (lf 3178861) (lf 1543675923)) (node (lf 53330676293657) (lf 6376104027) (lf 12080283700) (lf 53330676293657)) (node (lf 16040468655) (lf 132507057627309) (lf 16040468655) (lf 16040468655)) (node (lf 106115557187765) (lf 68727664771132) (lf 106115557187765) (lf 106115557187765))))) (node (node (node (node (lf 286739) (lf 139100906021021) (lf 9445872513900345131196) (lf 286739)) (node (lf 1220629) (lf 1053962173398220994) (lf 3187075) (lf 1220629)) (node (lf 417827) (lf 1810525) (lf 12080472116) (lf 417827)) (node (lf 16040583343) (lf 9298240007368015970476) (lf 16040583343) (lf 16040583343))) (node (node (lf 13221666949) (lf 1432179870104240174) (lf 17248821441) (lf 13221666949)) (node (lf 1677910035) (lf 16040730831) (lf 123155503644696) (lf 1677910035)) (node (lf 1324083581831888902) (lf 9298167940976811278492) (lf 1867971) (lf 1324083581831888902)) (node (lf 132504104607889) (lf 1153054011731837104) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 84122371432583) (lf 1153027620231119024) (lf 3326231) (lf 84122371432583)) (node (lf 17593863946260) (lf 6107603027) (lf 16912711804) (lf 17593863946260)) (node (lf 1433773) (lf 194620672466978) (lf 16107880534) (lf 1433773)) (node (lf 9002857885867424759956) (lf 2023635) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13892722831) (lf 127007486173319) (lf 3195211) (lf 13892722831)) (node (lf 121508719730843) (lf 51682885550102) (lf 1376340) (lf 121508719730843)) (node (lf 12684992677) (lf 1941739) (lf 1966187) (lf 12684992677)) (node (lf 12685107355) (lf 8389615707) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 1597575) (lf 106115557073053) (lf 9445872510601273245884) (lf 1597575)) (node (lf 46732801155093) (lf 14027432133) (lf 11275468816) (lf 46732801155093)) (node (lf 99517413531813) (lf 68725987057749) (lf 13087801408) (lf 99517413531813)) (node (lf 97318524493969) (lf 132507192058031) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 2617319431) (lf 1564859) (lf 3162371) (lf 2617319431)) (node (lf 5838675991) (lf 16040714383) (lf 16107372568) (lf 5838675991)) (node (lf 95668787273862) (lf 1576312102422495310) (lf 14362001492) (lf 95668787273862)) (node (lf 12550840499) (lf 1153054011597390000) (lf 12550840499) (lf 12550840499))) (node (node (lf 92918464454789) (lf 1728707) (lf 3309861) (lf 92918464454789)) (node (lf 119307280490633) (lf 14430134419) (lf 1597475) (lf 119307280490633)) (node (lf 1925307) (lf 1062975421309026468) (lf 15033262176) (lf 1925307)) (node (lf 4161159206) (lf 2056371) (lf 4161159206) (lf 4161159206))) (node (node (lf 927837190414786694) (lf 581701) (lf 3342667) (lf 927837190414786694)) (node (lf 990895282651873420) (lf 1108004270019068054) (lf 1884328) (lf 990895282651873420)) (node (lf 8707709976289488437388) (lf 1941613) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1548349) (lf 16980599003) (lf 1548349) (lf 1548349)))) (node (node (node (lf 2483101701) (lf 139100905971885) (lf 140754267521214) (lf 2483101701)) (node (lf 86321931657363) (lf 15906480325) (lf 138548129792016) (lf 86321931657363)) (node (lf 125906229469349) (lf 123709890977949) (lf 15302393920) (lf 125906229469349)) (node (lf 106114751766697) (lf 16040911055) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 4765048839) (lf 35738289143856) (lf 3252619) (lf 4765048839)) (node (lf 10268893331) (lf 6510223377) (lf 12080873524) (lf 10268893331)) (node (lf 101716705222823) (lf 53332622934048) (lf 876628) (lf 101716705222823)) (node (lf 1482805) (lf 67076786634802) (lf 1482805) (lf 1482805))) (node (node (lf 95118293082253) (lf 5704818693) (lf 3309863) (lf 95118293082253)) (node (lf 972878684850667656) (lf 50583239802900) (lf 1867811) (lf 972878684850667656)) (node (lf 4094042157) (lf 131407143297191) (lf 1884388) (lf 4094042157)) (node (lf 106115288703145) (lf 9224480056518695862450) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 936828446616682632) (lf 565257) (lf 3342687) (lf 936828446616682632)) (node (lf 12751945870) (lf 15034163414) (lf 16912810108) (lf 12751945870)) (node (lf 4228243495) (lf 132507057823917) (lf 4228243495) (lf 4228243495)) (node (lf 68723839311925) (lf 2072701) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 10000343173) (lf 9298023808194401697964) (lf 17249050849) (lf 10000343173)) (node (lf 99516339658901) (lf 1695823) (lf 98966247473176) (lf 99516339658901)) (node (lf 125905692565637) (lf 139103322218653) (lf 16107700288) (lf 125905692565637)) (node (lf 132503030833297) (lf 141303419363565) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 13355901063) (lf 869299194305118384) (lf 3350935) (lf 13355901063)) (node (lf 118207768879239) (lf 132505178579089) (lf 15033663584) (lf 118207768879239)) (node (lf 828755251310133384) (lf 141302345474265) (lf 15302574166) (lf 828755251310133384)) (node (lf 29140413874196) (lf 2007251) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 918828891648401540) (lf 125357547602052) (lf 3260715) (lf 918828891648401540)) (node (lf 14698127515) (lf 52232641372183) (lf 16912449571) (lf 14698127515)) (node (lf 7315365933) (lf 1108016365720617126) (lf 16913301628) (lf 7315365933)) (node (lf 105565532782744) (lf 2023655) (lf 105565532782744) (lf 105565532782744))) (node (node (lf 10134659219) (lf 1794253) (lf 3244397) (lf 10134659219)) (node (lf 53330676293649) (lf 14832853203) (lf 117659824472116) (lf 53330676293649)) (node (lf 12819226791) (lf 139104127590605) (lf 12819226791) (lf 12819226791)) (node (lf 106115557187741) (lf 68726725247036) (lf 106115557187741) (lf 106115557187741))))))
set_option maxRecDepth 65536 in
private def p2027611 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7321f5c36507d5 0x8540e1c1c30782 0x70a0e6c0a10236 0xb8a1e0c0a1022a) (w 0xec416a456d858a 0x8ac0a8456f87f2 0xa6402f42298452 0x103c1dd840a80bf)) (q (w 0x6ac04781bc8457 0x103e1f082ea8817 0xd3e1a783bd06a9 0xd561e383cd0821) (w 0xb5a2b8c1ab03a1 0xf841774573858a 0xbb41e382f08aeb 0x14341b9850285db))) (q (q (w 0x108420442f18a16 0x1224233457787da 0x15e61f6840888cf 0x5421a0c4270681) (w 0xfb4203457b8462 0x45c2ad81508afb 0x4a40a8457f821e 0x160e0cb81508b03)) (q (w 0x8aa2c2c1ab037d 0x11d4236458786e6 0x11b60a2827908c2 0x9022c4c1b1038d) (w 0x8b412342418346 0x51421f84628b17 0x111e21f844688c7 0x163619083790455)))) (q (q (q (w 0xb622c7c2c505b1 0x11840a242d9876a 0x164606f80f288c3 0x5422c9c3ed0821) (w 0x6ea2cac205042e 0x3fc19d45978356 0x37c18c83048b33 0x16761bf834c8b37)) (q (w 0x5422cfc1ab039d 0x10f210dc2070436 0x94c1a5443d887e 0x26c2c4443f85aa) (w 0x168616282e08b13 0xe9c152837d050d 0xe921bec24d075a 0xe242d1c3ad02ca))) (q (q (w 0xfd40a845a5874a 0x91c10782288b4f 0xac419d45a98492 0x10dc21a80088b57) (w 0x10de06e80f4886b 0xb6a2d6c1f707f9 0x4ac0a845af810e 0x16ce04785848b63)) (q (w 0x23c2dac3b30379 0x13842dbc5ad03ee 0x7dc2da45b989c6 0x11740a245ad8b5a) (w 0xb5c1d883f888bb 0x11a623482788b6b 0x5422ddc1fd02a1 0xff2101c2150406))))) (q (q (q (q (w 0xc121d8c2d50762 0x6fa2dec3f301be 0x20c0da45bf811e 0x6d61c0834c8107) (w 0xb5225cc0fd0971 0x10bc00445c1861a 0x36c07a442f8862 0x170e05782e48863)) (q (w 0xa1a2d3c36d0b4d 0xfb420945c581be 0x17260d581d28b8f 0x172e0de83b307f9) (w 0x1e22e6c22f0835 0x119c23945cf80a6 0x87a233c32f04f2 0xfd42e6421f83ce))) (q (q (w 0x6060c0806e88e7 0x173a2ddc2090b75 0xab42e245cd834a 0x171612680f901ea) (w 0xa4e1d68293074d 0xbaa2e7c06500f1 0x83c0a845d1859a 0x64c12345d383fe)) (q (w 0x35c00f80d48bab 0x35e06e81ec803f 0x101a0f6c3570835 0x1a407c435786e6) (w 0xef41e981c480d3 0x17661ef835c8baf 0xef61de83d30391 0xd721e9c43d0011)))) (q (q (q (w 0x1e221ec34907c6 0x4840e445db80c2 0x169c20945dd87ba 0x84410081508bbf) (w 0x178e1a483588bc3 0x106420a83930b4d 0xe2c239857b0bcb 0x674124457b87be)) (q (w 0xf2c1a942098412 0x544117841486a7 0xf0c20c45e78b4e 0x8c02f4417882e) (w 0x60601d818080bf 0x9b21cec3690739 0x934135426d849a 0x96e125825a84d7))) (q (q (w 0x972168c24f05a1 0x92c12f425d8496 0x97e1b383848497 0xe221c2c367070d) (w 0x7ac041438786ce 0x7ae1b083708107 0xd1a093c105024d 0x40c086434786c6)) (q (w 0xdc61ec859c821b 0xdf20dac3d90369 0x10ec00441498292 0xe26219800886fb) (w 0x512004c4390011 0x116c0a2441988b2 0x51622f81448867 0x9e221cc46b04f1)))))) (q (q (q (q (q (w 0x11ec1a3427988de 0xd1e23c83468877 0x11421f5c48b07d5 0x121c20c4451890e) (w 0xe2624483888833 0x1132219c4890865 0x121422a444d890a 0x26241800888ab)) (q (w 0x10e20a2c4830289 0x11d422144398906 0xdf623a837c8887 0x4a127c24f0025) (w 0x9340094459899e 0x9461288012849b 0x4a13ec27d0025 0x13940094285850a))) (q (q (w 0x117e293801288b7 0x4a235c50f0025 0x14ac009446f8a5a 0x11e6291801288eb) (w 0x4a23dc5290025 0x13ec00944838a4a 0x4600882868027 0xa1a006c00d050d)) (q (w 0x42421d400f801e 0xd1e0848346850f 0xebc1f8819b0439 0xf641b9822b080a) (w 0xdd415e83a4843b 0x12160d581bc8877 0x121e08b81b10391 0x169a244c38b074d)))) (q (q (q (w 0x104c1ad83770256 0xd241ef838b0912 0xb6616c81bc8917 0x10d2267c3ed0829) (w 0x6bc06b44e5814e 0x143e116824489f7 0xfbe1f782cd0b35 0x6c416780c10109)) (q (w 0x117c291c09b01b6 0x6b40e8452580aa 0x14a61f084ce8a4f 0x7416d452b8442) (w 0x166e1da81d08a5b 0x14a22cec06101f1 0x10222f4c421045a 0x4423545eb8536))) (q (q (w 0x1ea2f6c00d001e 0x108426745ef80aa 0x139605584e48be3 0x5ba2f9c30f0675) (w 0x284078811b0536 0x117c2928151001a 0x19c03280df01ba 0x156c07c80f500c2)) (q (w 0x514232411b8a46 0xfe20a2c1e3044e 0xfa41fe416f86ca 0xfa61f0841a844f) (w 0x143a232c1df0385 0x10742c9450f884a 0x14a22fac38b0a4b 0x5cc0ea45f7883a))))) (q (q (q (q (w 0xf8417945f982ea 0x5be1b0816e8bf7 0x89a0abc15707fd 0xe2c1d641f383e6) (w 0x11c40448312844f 0xc4e2348439086a 0x10e620e84210a3d 0x10e42b584250a41)) (q (w 0x17f61c5841688e3 0x117a2ffc0870395 0x18060068011001e 0x15d20abc15902ad) (w 0x10b2301c3cd05f2 0x181620a841b0716 0x106a2f6c51d0bd9 0xe442c9460787ca))) (q (q (w 0x85c1bd857c8c13 0x10742bc421787b6 0xa342b7457987b6 0x674122460b8512) (w 0x1836212822d0bca 0x11e2307c30f066d 0x1514008800d001e 0x18461e5841a8a8b)) (q (w 0x1792206c3f10819 0x177a309c4250452 0x10940ce81930452 0x185611684168bbf) (w 0xcda0d3c1a70489 0x61c2f346178546 0x186610b85290b26 0x5442ca837b080d)))) (q (q (q (w 0x10441e583588c37 0x187e11885e48c3b 0x64e0ce819302a1 0x7220cec2170451) (w 0xb3c1274217879e 0x16961c885a48c43 0x188e1c982310825 0x74a312c5f90475)) (q (w 0x32a313c105020e 0x6440a8427184e2 0x18a61d484730336 0x8bc066857f0bfd) (w 0x73c08d80450352 0x17e40b980a509ca 0x10640b882250476 0x7ac260847d08fe))) (q (q (w 0xfe41fe815f03de 0x119c24a83e7034a 0xcdc15a82b70566 0x135c28b81f30676) (w 0x77c198842d0ab2 0xe2c314411b818a 0x11f6187853282e3 0x185c19d411b8236)) (q (w 0x18402a846a88ff 0x11aa2fcc07900f6 0x145a235c049009e 0x176a08dc11b01fa) (w 0x7bc1e0845f0092 0x12541f381a507fa 0xad415b84670a46 0x11fc19d83370562))))))) (q (q (q (q (q (q (w 0xffa024c47d0ab2 0x12426043c186de 0xcc4216811b09da 0x4542c082848093) (w 0x50c23985ed021e 0xe8415f82bb0282 0x148c0d2846b0bf2 0x12e4271851d0926)) (q (w 0x46c02480fd01f6 0x12619883e1085a 0x9b208dc1f707f5 0x9fc19242858556) (w 0xadc19c427f8652 0xb4616883d68557 0x8a2192c3730809 0xe2c2ef432986ee))) (q (q (w 0xdd41a743fb87be 0x11f6026845a88d7 0x11fe10482290485 0xd32249c05700f5) (w 0xd3225cc377023a 0x26c22d451d8692 0x55c11e45598142 0x41c0e7415783f2)) (q (w 0x3f406341f9820a 0x176e1c984168b03 0x177e20b818901f1 0x70a2f6c41d0809) (w 0x10422fcc1d9022e 0x5c22ffc3df0716 0xf74243417187be 0x15de1dc8576890f)))) (q (q (q (w 0x185e08b81d70385 0xf641f68211080d 0xfb431142118702 0xbac01f82ee880f) (w 0x30c13282ec8c47 0x18ae0fb840a8c53 0xeda316c3730699 0xf64192462f8356)) (q (w 0xf0c1e68622864b 0x6c416780848c63 0xeaa319c0b90132 0x5b41c2463582f6) (w 0x18e61a483508c6f 0xc121abc3d906ad 0x5ac1c2463b87e6 0x188e16686228c7b))) (q (q (w 0x1ea31fc1f70375 0x101a320c2bf00b2 0x107430c4407883a 0x190e1c883ac8c33) (w 0xbba322c30f05a9 0xdcc2f64647859a 0x7222f6c3d907da 0x2661ee81170132)) (q (w 0x1692324c1f70471 0x1696211827b0572 0x188227dc22f09f5 0xf8c17682ef04d2) (w 0x45c0d781c484d3 0x160e0c68582838b 0x86c1c78191074d 0xb1417246218456))))) (q (q (q (q (w 0x19361ef83588c97 0xd7e1c583df06bd 0x1032091c0290245 0xf4a206c1510436) (w 0xec2327c08b0122 0x7940a84651861e 0x1024202816b0ca7 0x17461f085d08cab)) (q (w 0xffa32bc2f701a9 0xabc1ce415d82ba 0x5740dd41898312 0xdc172415d83f6) (w 0x18fa172c0b303a6 0x12ca081c103020e 0x27c259439d8432 0x14ae29581f88cb3))) (q (q (w 0x14ac0e980af09a5 0x14ae08381050936 0x196e1c583df0b8d 0x21c183857309a1) (w 0x134c1ce85f90812 0x132411083db0a52 0x14ac26b81f907da 0x126c0578626873b)) (q (w 0xe7420e84dc8a53 0x14ae14b825c873b 0x189e20d83cd05e5 0x116232ec30f0ae5) (w 0x76406880510096 0x116406d84b288b3 0x29411080f50992 0x41c08281d303f2)))) (q (q (q (w 0x17f222cc5290cb2 0x12ce26c84dd0846 0x4ac1a683770b4d 0x13241e583bb022e) (w 0xeec1e5804906b6 0x8cc1c5841b082e 0x134c1f0839d09be 0x88425984d508b2)) (q (w 0x180c20a404983f2 0x8cc1ce8049085a 0x12cc22c84d307c2 0x29424d81f90442) (w 0x1364083810503a6 0xcec151832e8093 0xff41638235066e 0xc3c30283e5076e))) (q (q (w 0x2d422384d108ee 0x13540e981f90442 0x1c0028107020a 0xe7426f82330212) (w 0x13641f18049018a 0x1322002c45909a6 0x2f4134801f03b2 0x116426982f509b2)) (q (w 0x542002c0050092 0x4ac1bb85bb038a 0x75c08b813b069a 0x13240d183dd0692) (w 0x133426d84dd09ae 0x8a42ea4005800a 0x1e23f82090b76 0x1222002c00509b1)))))) (q (q (q (q (q (w 0x132a00fc48b0652 0x7a002c0050206 0x135c26683fb084a 0x1426c84c909ba) (w 0x29432b400589b6 0x107432d84d8803f 0x137c0fc822109ba 0x63c2e74005800a)) (q (w 0x40e07e823c8093 0x18da014c02904b9 0x10841084105853a 0x42620e865a820f) (w 0x169204cc1d90131 0x109400341c58506 0x676212819c800f 0x18120fcc3db0c35))) (q (q (w 0x6c404c420987be 0x6c6188860a8133 0x9e2108c3e10c31 0x164a11ac309061a) (w 0xa5c1154283883e 0xa614a80288653 0x1802197c0af0191 0x6b40e9439d8ab6)) (q (w 0x110404941ad8162 0x106a049c005085e 0x2dc24144478732 0x2cc04944598176) (w 0x194a049c0af0162 0x3ac076818502d2 0x2d20b4c0f501e6 0x2d60e881cf0066)))) (q (q (q (w 0x61619c828b066d 0x22145c005085d 0x141c44009800a 0xf4e00283d28713) (w 0xdf2217c0050869 0x14230437d800a 0x11860028462886b 0x106222ec00508b9)) (q (w 0x142194419800a 0x118e002846c8867 0x512189c0050625 0x142724145800a) (w 0x16002864e88db 0x115e1be8457024d 0x113a23bc2b7092d 0x120a23fc10d06fa))) (q (q (w 0x1544008800d001e 0x122e1e982788907 0x3c2194c2950651 0xbb224dc16d02d6) (w 0x11fa176c26904da 0x11fe0dd81bd0032 0x12ce196832b08d1 0x742245c2550915)) (q (w 0xd62264c1ab015e 0x322265c35b0082 0xf7c20940c9811e 0x74c1da85c2899b) (w 0xd34091834a89a3 0x134e1ef841a8247 0x3e2171c0b105c5 0xd3201fc03f007a))))) (q (q (q (q (w 0x53c0a6855b0afe 0x170a0a6c36b06ce 0x134a0a7c0af0b36 0xd9e1b4836d0442) (w 0x5362ad83dd0299 0x11721b6c0fd0475 0xc2c1fc44d3889a 0x7dc24244d587ce)) (q (w 0x136608581ba89af 0xb6226dc30f0b6d 0x29c06344dd811e 0x5360a684f2818f) (w 0x2a605480ad07a5 0x1922056c2530b1d 0xc3419d44df81fa 0xc401784d089cb))) (q (q (w 0xd9c2cf4031815e 0xd6c092814d0a12 0xda42b0836b07be 0xd9e059842e829b) (w 0x11121b4c22308b9 0x1612004c0b50012 0xa2419d40b58216 0x8d613c823505aa)) (q (w 0xd841b2811b0a35 0x183410785e48513 0xe6411885c686c3 0xd242ec436b87be) (w 0xd941b183b6885f 0xe2c1a4864c86c7 0xc44185846886cb 0xc461d983f88617)))) (q (q (q (w 0x13321dbc1ab06c5 0xe2c1ad44458716 0x149a266c3df0692 0xd241a544f38162) (w 0x8a60a682288a13 0x16a20a8c14d02a1 0x53410d4527829a 0x80e0a682028437)) (q (w 0x1712294c14d0ba5 0x5342bd4551829a 0x15860a685e08ab7 0x179a2bdc14d0b29) (w 0x5340064595829a 0x3e0a6800e801b 0x842008c14d0021 0x5340fc4211829a))) (q (q (w 0x166e0a6861283f3 0x64a0b8c14d02e1 0x5340034193829a 0x6760a6819c800f) (w 0x19521fdc14d07f5 0x5342c145a5829a 0x16a60a686208b07 0x5a2206c14d0819)) (q (w 0x5342d84169829a 0x16c61ef85f4829b 0x11ba2dbc16f0ad1 0x3400945bb816e) (w 0x10d611284348b8b 0x11ea2e3c01108dd 0x173e0068011001e 0x91c12181fd0b05)))))))) (q (q (q (q (q (q (q (w 0x154a0fec22d084e 0xb922e9c427084a 0x176600285d58356 0x1716008800f0b89) (w 0x90c12481970451 0x44c1bb834e8487 0x90c10085828493 0x67412042018b16)) (q (w 0x34008845a833b 0x8a42c182468483 0x834210819c8b07 0x176e11885da833b) (w 0x101c2ca45e18af6 0xf24087829b04be 0x71c0e1857d0812 0x97e1ed83ed0bf2))) (q (q (w 0xd3a203c2c50bb1 0xff41b783b309b2 0x17660fb83fe89b3 0x171a2f3c3b30375) (w 0x8da2e3c00d001e 0x6ee0dd847f02aa 0x17d6253808f0a01 0xd3a300c5e707f9)) (q (w 0x62407c460386e6 0x5441ef822f082e 0x8c42ef41898b2a 0x12bc047850a8bbf) (w 0xf7c11884468c0b 0x8c41178150888f 0x622306c4170c17 0x17842bc41898bbe)))) (q (q (q (w 0x8c40344579883a 0x45c31c406982a2 0x83c2c145df87ba 0x109c0ffc24303fe) (w 0x6440cd81508487 0x1786225810c8b07 0x5a2309c08b08fd 0x108c2b5416981b6)) (q (w 0x27c2634619883e 0x90600782408c37 0x13cc310c177024d 0x2dc0b44637835a) (w 0x142c17883a682d3 0x122e12b848a8c93 0x226044808d07a5 0x432327c2030395))) (q (q (w 0x44c0da465382b6 0x19561c7835a836b 0x13ee0a885a709f5 0x3f42e182710675) (w 0xe541d54271815e 0xe562bd84030322 0x542201c4290649 0x12c23745c38702)) (q (w 0x80c0e1465980a2 0x9c295465b813e 0x15fa013c351069a 0x14ae0e381c3035e) (w 0x2dc009457f8406 0xc5c18e80108cbf 0x198e1cd841a8cc3 0xe522cac61f0b29))))) (q (q (q (q (w 0xf7c14143958572 0x5fc20b4283872e 0x15ec2c183930282 0x5060ec825f040a) (w 0x81630b85d7004d 0x97e0a8814d0ca9 0x86c2c183930c91 0x16ea2ebc3f7040e)) (q (w 0x7416c45bb8176 0x4fc0bc813085b3 0x4940e9413f8286 0x74c0bb81448c2f) (w 0x10de1178436828b 0x15ca30fc1ef0815 0x11542594573811e 0x6fc0fa810c88ab))) (q (q (w 0x63c0a841bf837a 0x134c086418f8332 0x10d611184348333 0xf6420183cb0c59) (w 0x20c06d82d08c93 0xb4615283428107 0x4241d3837b0451 0x9721fdc3fb0716)) (q (w 0x8a426743298652 0xfec2574107820e 0xf6431643fb8956 0x13b41ef81068ccb) (w 0x8060ed8200820f 0x41a333c39906b5 0x7fc26142018402 0xfec10084ef03b6)))) (q (q (q (w 0x41e08384ee83ff 0xdcc08c83290695 0x8061ec83490c5a 0x10fa0ffc42103fd) (w 0x161c1ab83070796 0x102a194c3d906e6 0x10521fdc5b30ca6 0x15cc11083070aee)) (q (w 0x1582210c3ed0992 0x68c10083a7071e 0x140c285850505e2 0x45c102420187ee) (w 0x1084100420583ae 0x7fc1fb8471020e 0x41c0ff82010c3e 0x15720ffc3f708e2))) (q (q (w 0x8340eb8205033a 0x11c408381ff07b6 0x16a410e410787ee 0x46412e828f052a) (w 0xf641a4862d0696 0x147c28b851906e6 0x534333419d89c6 0x6720a6c3df02a2)) (q (w 0xd2428c419d820e 0xdcc2718117069a 0x6741ed81070a2e 0x41e21c81070a3e) (w 0xc120cec37b02a1 0x3861df83bb01c2 0x60e0c18179074d 0x48e09181610699)))))) (q (q (q (q (q (w 0x10120b0c3f10b85 0x8aa0ffc37f0642 0x58610d840902c2 0x7fa100c41f0c11) (w 0x80c27d41ff87b2 0x7f60eb81fc840b 0xd820b0c3d902c1 0xc31b421d845a)) (q (w 0xbc620e85d68007 0x5a2182c4290729 0x109410e4169812e 0x86610c82f0843b) (w 0x6720fcc22f03f1 0x86c204822b07e2 0x20e06f808285e3 0xfb41b581f90211))) (q (q (w 0x17ac2be4109883a 0xd8606f80f483f3 0x198a1bdc0fd0931 0x5fc266438f8462) (w 0xe9e2bd852a872b 0x10fa1f8c28f04b9 0x10061ec83070802 0xdcc1ec81230911)) (q (w 0x48e20e84ed0692 0x60c19283c30ca9 0xca416a857b060e 0xf641a4834b04a6) (w 0xb14091841d06e6 0x48e27a84ef09da 0x60e2c181490299 0x17b2192c5b10aad)))) (q (q (q (w 0xca616282d5060e 0x7bc2cb4409864a 0x180c085841d0afa 0xdcc1ec840904a6) (w 0x86425b4409864a 0xf64204841d0afa 0x866091832506e6 0xe9a204c09f0afd)) (q (w 0xc1c2bc43a787b6 0x9c616282708843 0x3fc24a80530281 0xe4c1d682b10676) (w 0x12a40ec83a70322 0x108416b808704e2 0xb142d8841d0a9a 0x41e10c8123020e))) (q (q (w 0x45c30182530651 0x41e09181070432 0x3c008800d04a1 0xc6c1e58357060a) (w 0x45c3248665062a 0x8640838429064a 0x5062ae81078246 0x163c12980b50c71)) (q (w 0x41c285814107b2 0x3b420084ce8433 0x534041822f040e 0x6d41ec84c507be) (w 0xa1c31783e50692 0x48c16282dd080e 0x86404381070282 0x20c083850a8107))))) (q (q (q (q (w 0x197a041c1070ac6 0x52c10240ed8176 0x6d408384c5029a 0x50404181230692) (w 0x542041c1070ac6 0xd8c219410782f6 0x49c22b84530596 0x5c018815b03c6)) (q (w 0x74c197848502ee 0x2bc0d585850992 0x74c01b82e68063 0xdac0b040378166) (w 0xa2c22080948247 0x50616582e2824f 0x1472030c06100ed 0x185c1ae407787b2))) (q (q (w 0x56e0ca81508297 0xd9a0b0c141024d 0xb7c0a541778162 0xf14267414b84c2) (w 0x65607e84aa82f7 0xd641ad804104d5 0x1f603e8126836b 0xc8a093c0ff0919)) (q (w 0xa4419e81e38606 0x81e03d80f101d2 0x46a10cc38d0bc5 0x640cc422f86de) (w 0xd64020812e8333 0x20c27f412f86b6 0x93c175425189fa 0xbd41a2424f849a)))) (q (q (q (w 0xa9c1d082c084e3 0x1932143c41b082a 0x1332165c39704c6 0xd3a020c3650082) (w 0x6f408583b3045e 0x14c20dec1f70382 0xdcc03b422f8106 0xfb420e835680ef)) (q (w 0x22c048800885bf 0xabc31340098356 0xb8e07c83e1055a 0x16d2138c42704e1) (w 0xb4413542e7861e 0xfd40c1864c85a3 0x17fc1c583cb07e6 0x14423c41838846))) (q (q (w 0x11540a043058096 0x98c10c40038006 0x5160a285708433 0x5660af81590479) (w 0x1fe03f808101d1 0x3c2040c1ab0c7d 0x18f20afc0eb043e 0x108c113420d841a)) (q (w 0xc3c0d8833a843f 0x2fc05c80128363 0x30c060824e864b 0xc3c27e424f84d2) (w 0xa64010807a8653 0x1712125c25b0496 0x87425b425b857e 0x86215fc4ff07c2))))))) (q (q (q (q (q (q (w 0xdd4284421987c6 0x1744311826c865f 0x38c06d832684db 0x11c00980ed01e6) (w 0x1361488075009a 0xa9c2c9841d0a15 0x12da071c25107c2 0x38c14885c50632)) (q (w 0x140418385aa81c7 0x4f41da861681db 0x28c043802505ae 0x294294807f01d2) (w 0x3d4039807500ca 0x13e40d0822d01ee 0x127c07d849101fa 0xa44191830301da))) (q (q (w 0x38c18384fd04fe 0x542012c4e10a02 0x92404b80850366 0x81a039c25d0026) (w 0xff404e805503de 0x2941d9857500e6 0x49409581d5039e 0x10411084e10746)) (q (w 0x13414385ff099a 0xb0c16085050a06 0xc0c286830707c2 0xa0418082ff004a) (w 0x38c13f82910646 0xd94020826a804b 0xb042828503009b 0xa441918281004a)))) (q (q (q (w 0x60c285402581c6 0x96012850509c2 0x17fa039c2810645 0xd542074075884a) (w 0x8ea03fc2a7054a 0x304009408581fe 0x19e03385c48147 0x672060c3e10a49)) (q (w 0xc64178822b01c2 0x12dc10d858d0b8a 0x9442fb80c1030e 0xe4406040e1883a) (w 0x3b612a85c081c7 0x17ba023c04700c1 0xf842cd404f809e 0x30c116859c80c3))) (q (q (w 0x28a07bc0fb0922 0x10942fe40a38186 0x16940c38592833b 0x9720c3c3ed082a) (w 0x41a011c0230532 0x12e2083c1e502c6 0x28423a416387ba 0xa34231409b8136)) (q (w 0x8f411c83ff02ea 0x1da0bac15703e6 0xa61b985090052 0x1de1e583f50299) (w 0x6ce0e8862103a5 0xc7c1ec841f030d 0x86e1678012840f 0x1892115c3e3049d))))) (q (q (q (q (w 0x5bc0ba4239844a 0x2b605681bc82eb 0x94c16984d90bb1 0x126c0af424f83ee) (w 0x17c0af4105820a 0x34126836480bf 0x4ba143c011001e 0xa361d4835b02f2)) (q (w 0xa6621183f30bfd 0xf2c2d3817906b5 0xa1c1ce417987be 0xa642d182b9057a) (w 0x4f2143c4230716 0x97400580210262 0x92408983af057a 0x13bc2ab819b06ee))) (q (q (w 0x4c62118147050e 0x105c27683950b4d 0x108c1c581830bfe 0x4c4211860c850f) (w 0xa9e098860a854b 0x39431d83170985 0xe442e7839302a2 0x17941e38287054a)) (q (w 0x3962118131054e 0x39421182bd0685 0xa9418e84c2854b 0x396098828701ca) (w 0x1052143c31d0989 0x147c152c5d30452 0x42c08983bb0c7e 0x412153c34f0696)))) (q (q (q (w 0xa9428f80ad010e 0xcc4153838300ee 0xa1c2b583df0692 0x177c28581ab098a) (w 0x39427a855d0ac6 0x175430940778106 0x54c10a850b0356 0x3c40f781e7029a)) (q (w 0x163c04384c501d6 0x15741a484f5058a 0x8c14a80e50ac6 0x164203bc07704a6) (w 0xf6135800f007a 0x6a405083dd0c9d 0x167c0e784750a16 0xd6c079812501b6))) (q (q (w 0xf41cb82ad04ce 0x88430582310226 0x98432580a50aa2 0x1dc26283df0692) (w 0xb7427a855d0ac6 0x3423a403d81ca 0x2b606f80db0143 0xf7404dc09b0c9d)) (q (w 0x167c0e7850b0352 0x44c05680f50442 0xd2427a8437029a 0x26a056c5630aba) (w 0x6ac28583dd022e 0x26e2ae84f50352 0x26c0e980a50159 0x494096812b072e)))))) (q (q (q (q (q (w 0x131401e835d0c9a 0x158c1a483df00ee 0xf607284f50aba 0x1de1f382fd07f9) (w 0x26e29f80830a65 0x33406580ab0111 0x37e15a84e4815b 0x10c23683130b01)) (q (w 0x11a413c80ad008a 0xc34184830f01fa 0xf4c04480c681cb 0x10e05680450086) (w 0x57c07881670055 0x144a022c291051e 0xa32044c511007a 0xf8c090811707e2))) (q (q (w 0xf74284851d0692 0x15040418534815b 0x11dc1838598818f 0x51c032815f092e) (w 0x63c12540658a42 0x9ec022825900de 0x16c088802b0016 0xddc1d4400b82a2)) (q (w 0xaa42b5855f0b06 0x3e400585c7055e 0x3440ec81db06c2 0x3740a880db0cb2) (w 0x1942aa400b81ea 0x171c02e815f063a 0x3e4005814700da 0x3440ec81db06c2)))) (q (q (q (w 0x2e07a80db0cb2 0xbd429d803d0a91 0x157c21e82f68057 0xfc01d802b0aca) (w 0x3e4069800b08de 0x2e07a80db0cb2 0x15ac2c180b50279 0x3e401d80870cb2)) (q (w 0x36c04e846f01ba 0x2c04f850d01ea 0xae03f83448017 0xee2c782770199) (w 0xd415083090625 0x61419c856d066e 0x1554162856905c2 0x192a01ac08d007a))) (q (q (w 0x8d405480cb04e6 0x23401a832d0656 0x155416285690076 0x176c2944035807a) (w 0x125c2b5822d034e 0x131c07e852101f6 0xee01e8555006a 0x148401d84250ad5)) (q (w 0xf42aa803501fa 0x68c0ed8246806b 0x143405a81428077 0x21c04b809f0cb2) (w 0xfe01a84b1098e 0x8940df81f509a5 0x3fc042801d047a 0x125c0f085850b1e))))) (q (q (q (q (w 0x68c0d285830a42 0x15542b481ab0ad6 0x1432022c18b007a 0x12c401f80450c36) (w 0x50201fc087006a 0x1134186828b0966 0x740df82d70896 0x16142c781ab0baa)) (q (w 0x76c0ec85210a1a 0xb142b48087007e 0xd4258803d0aaa 0x116137858e807f) (w 0x14840dd82210015 0x14340dc850d0356 0x1594092842e8017 0x165c0fa84350b3e))) (q (q (w 0x2441be855f0016 0x50413080a5008a 0x17542b482e10ada 0x76c29084c7058a) (w 0xd425881d90a1a 0xfac1a3862e8017 0x24400281f106fa 0x162c285970116)) (q (w 0x15a41e980ed04f1 0x1754005832d0656 0xd425881d90a1a 0x116162803d0aaa) (w 0x76048801d0b1d 0x11416280ed0005 0x2c1958005003a 0x764290850d0baa)))) (q (q (q (w 0x1554162856903b6 0xe01a84b1007a 0xd425882dd003d 0x1601e8003007e) (w 0xd425882dd0cad 0x2e01e8003007e 0x46409f83650ad5 0x2c2dd80bb00a2)) (q (w 0x157c002864b04c2 0x13dc00180350962 0x1602b81508007 0x89a005c3f30829) (w 0xc29d401d884a 0xeec10b401f8a92 0xb1c164848a806b 0xe1a01fc2db05ae))) (q (q (w 0x17ca022c16d053a 0xca4280405b81fa 0x1960cf815a80bb 0x1ca036c0fd0c1d) (w 0x7ac26a406f84f6 0xbca039c48104f2 0xfb4216408583da 0x25e07180e0811b)) (q (w 0xcea04ec0ff0555 0x24c32540a982ea 0x2ee1128418816b 0xea065c2bb04b5) (w 0x164033403b884a 0x694029807b00f2 0x17428640678196 0x97a02ec2dd04a2))))))))) (q (q (q (q (q (q (q (q (w 0xe2c1ef824908e6 0x140c28282530692 0x138427e82c505aa 0x10c4009405d80ba) (w 0x17602e850a8027 0x13841f780670a15 0x140425b809d0922 0x1203cc05d09fe)) (q (w 0xcd4158807b0092 0x63c03c850d061e 0x138402980bd086e 0x13f425b809d0922) (w 0x16280805d09fe 0x13e4116803b0a15 0x13fa002c4e1000a 0x4a024c05d0bd2))) (q (q (w 0x8b40d0804f0146 0x3dc1588491096e 0xc3c307833501f6 0x140427e80490a1a) (w 0x127c02e84ff09c2 0xacc0724013800a 0x3f428383370672 0x127c00984f909fa)) (q (w 0x1412002c501000a 0x13541b7850b02e2 0x16c15882a308ce 0x17427085070362) (w 0x13f424f80fd000a 0x13fa009c50109f2 0x142c024c05d012e 0xafa009c0130a1a)))) (q (q (q (w 0x142c009807980ba 0x18c10d82f28027 0x13fc19283e1055a 0x119a031c01300ba) (w 0x16403185c505f6 0x6942e6804f00f6 0xa8c15b849100a6 0xc3c0d8833b0562)) (q (w 0x12dc28580490a1a 0x1427085010a0e 0x1602e801309fa 0x124a024c0790a15) (w 0xd842de860b004a 0x69403380bd059a 0x3fc24884b700a6 0x14285804909f2))) (q (q (w 0x138402e84ff0026 0x60c28240058a02 0x182002c00509c2 0x1428540138262) (w 0x105c08383aa800b 0xc6c2a283910572 0x100c1b98357062a 0x14a425e402587da)) (q (w 0x13e1a481628093 0xda2005c3df0015 0x110c04a84f3044a 0x64086844f089a) (w 0xde01b816080b3 0x197202ec4650009 0xf843234061811e 0x19e2f4856a80c7))))) (q (q (q (q (w 0x12ea03cc29b070d 0x14d204ac4bd007a 0x14f204bc541007a 0x96400640a3845e) (w 0x20c32e80028197 0x3860f180e881a7 0x7440e780330011 0x2fc23a40098356)) (q (w 0x2e413440bf84d2 0x7bc32840b9817e 0x28600780a0817f 0x39618e8661062e) (w 0x144a050c0110141 0x282074c5110106 0xd7a075c3190642 0x94c0de40ed824a))) (q (q (w 0x3ee162864481ef 0x1205dc2230175 0x64c28740ff8416 0xf0c1e4852901ae) (w 0x13d4212821d0bb6 0x139a06bc4b5045a 0x35c2714107807a 0xe4c31a8412821b)) (q (w 0x27e04f80048223 0xd4a096c28104d9 0x5542f3413f8776 0x7d40ac823d0236) (w 0x9c4213807e8237 0x43e087800480ff 0x120a0c1c90009 0x71c0024147839a)))) (q (q (q (w 0x5560e58004829b 0x120acc1c30009 0xf74002415b87b6 0x58e0eb800482c3) (w 0x120b3c1d90009 0x6bc0024115822a 0x45e08b800482db 0x1208ec11d0009)) (q (w 0x6dc0ee41218242 0x5d60db85b882e3 0x120c1c2030009 0x177400241858af6) (w 0x64e1de8004831f 0x120cfc5230009 0x84400241a1890e 0x1e0038004834b))) (q (q (w 0x120d3c5590009 0x18cc00241af8bf2 0x26604c80048373 0x120dec1b70be9) (w 0x6dc30241bf840a 0x71e0fe80048387 0x120e4c65b0009 0x42400241cb8b12)) (q (w 0x57e0db815e8213 0x17a0e6c20d0009 0x6dc082405f836e 0x2b60568004820b) (w 0x1201ac0350009 0x13c00241b78812 0x13e18f8094800b 0x10ac04d85870a8d)))))) (q (q (q (q (q (w 0x84c04a404f809e 0x90c25e404f809e 0x2940c441d183b6 0x9140d18197028a) (w 0x7bc0fd8427045a 0x150c11981ab0816 0x1294297804f003e 0x13e27481c703a2)) (q (w 0x51604882d90381 0xdd41d7828f069d 0x106c04684168313 0x5b41eb408d87be) (w 0x36c13e41c187ea 0x64e0c9835081b7 0x71e1f083f30821 0x502001c0830005))) (q (q (w 0xd020e8c3b90792 0xbca0ebc2710522 0x2ec2f041d9817a 0x24400485970177) (w 0x7dc127865083bb 0x151a0f0c30f0b5a 0xee274822d0076 0x6bc0f1c09f0979)) (q (w 0x50a0d7c1ef09d2 0x45c04c83050316 0x6dc0be841a83cf 0x88409284bd0272) (w 0x6bc052823703a6 0x74401a8099060a 0x5840f181410352 0x78c06881e7022e)))) (q (q (q (w 0xd62748099060a 0xd601a803b0a25 0x91204cc22d0339 0x68c212822d0092) (w 0x151c1c985130a8e 0x151c28984250c2a 0x4741a7404989d2 0xf14308411d86ee)) (q (w 0x5f61e0834e8273 0x11e023847d00f5 0x15402b806908b5 0x5a421b8065008e) (w 0x72c22d4047817a 0x3dc26e405583be 0x13d202bc1f7011e 0x1b427340658bda))) (q (q (w 0x10ec1204069821a 0x8641c582990846 0x1b6273803d09d2 0x19427b806909d6) (w 0x196277849d09ea 0xcd427482b1008d 0x139c18784b50b42 0x984275809d091e)) (q (w 0xd9403684e309ee 0x19427780d70bda 0xa8c039404789ea 0x16c06f81570086) (w 0x13d2021c30f01fa 0x181c1fc40658716 0xdbc05684f480d3 0x4bc0bf81e100d2))))) (q (q (q (q (w 0xd24271806506b6 0x139c27b830f07c6 0x5fc097406981ae 0xd6c06b85ed011a) (w 0xcc403480650692 0x1b427a406987c6 0x1a6277806909d6 0x192a036c42309e9)) (q (w 0xdbc04983110296 0x13bc1a483df0696 0x784129801b02c2 0x35c27180fb01a6) (w 0x11c01e84eb061e 0x139c03484e90006 0x904036802a8037 0xbd400d831d062e))) (q (q (w 0xae25a810709d2 0x39c0a683d50bf5 0x1ac01f80f3010e 0xa7c183802d0186) (w 0x5b41c78150808f 0x63c0a383c9079e 0x11c0d3806988b6 0x90427881df033e)) (q (w 0x5d40b0831d062e 0x6c183831f09ee 0x127401e84e90466 0xe6c208404789ce) (w 0x7bc0c183fd07ca 0x69c016803e80d7 0xb627384f1010e 0x1ac02e812100a9)))) (q (q (q (w 0xcfc02382e904ca 0xb401e84e902c2 0xac24e823302ea 0xc7418b8241053e) (w 0x12d4273831f09ee 0x1a2023c01b060e 0x12740ba81df033e 0x139c119801b060e)) (q (w 0x13a401680470c52 0xc5c120829f007a 0xc7c27b8175063a 0x127400d8307096a) (w 0xae27382330056 0xb62cf80330ae1 0x772015c02b0219 0x7dc2d681ab02ba))) (q (q (w 0x35c0f084e28067 0x11e01584eb09ce 0xffc129836f0695 0xc1c27381610ca2) (w 0xd24015801b09d6 0x6e422d4055808e 0x4840da84cb0606 0xcbc1a880650646)) (q (w 0x6c1fb806f09ea 0x11c0b0849d0056 0xa54070405d8692 0x172032c27f0046) (w 0x1540f7806507be 0xfdc13f8047013e 0x13bc24e802b0036 0x3f4021860e808f))))))) (q (q (q (q (q (q (w 0x13c402380d709c6 0xae273802b09d6 0xc8412080e309e9 0x13dc00d84b50632) (w 0x139c015800309d2 0xae2d781548037 0x28200dc01b09d9 0xc6c18a803f053e)) (q (w 0x76c00d403f860e 0x172c0cc86008087 0x1282023c1f703e6 0x83c0a285970176) (w 0x1560a984ad03de 0x17605380ab0515 0x1724064802f0365 0xfec225845100ba))) (q (q (w 0x167c1128046805f 0x3c2023c1ab02ba 0x32c235405d80ca 0x6ac0174065801a) (w 0x26c2148024805f 0x1a60a1801a804b 0x1ae00d81a10a95 0x12fa025c04b0035)) (q (w 0x45c00d406d813e 0x1ee07d800280df 0x1d616583cb00e9 0xd6c130812509a1) (w 0x3b2049c0af06b2 0x8840a781d504c2 0xe2c05780930272 0xbd403f409387be)))) (q (q (q (w 0x1f600c807c80ff 0x12fa04dc571005a 0xfb40fc409d86f6 0x19440f7802a813f) (w 0xf840ec402b861e 0x2ae1f0812c814f 0xa2056c2f503ad 0xf842ca402987b2)) (q (w 0x30e0b08192815f 0x6a042c3df0109 0x66c00d40c9832e 0x37e087801a81af) (w 0x6a070c18d0035 0x58c00d40e78346 0x3ce099801a81db 0x6a07bc1910035))) (q (q (w 0x14c00d40fb826e 0x146028801a80a7 0x6a083c1150035 0x4ac00d410d8252) (w 0x44e089801a821f 0x6a08ac1190035 0x59c00d4117826a 0x48609d801a8233)) (q (w 0xd4200dc13d0035 0x11ea094c16100de 0x4ae126847506ca 0x117a096c0430a4d) (w 0x1dc054412b8256 0x23203bc33b0546 0x542046c2310732 0x1032054c0d701ee))))) (q (q (q (q (w 0xf641bf83710226 0x4ce1108208825f 0x54209ac0d700d1 0x2642a9413781c2) (w 0x13342a5413b8a9a 0x1ac095413d8a9a 0x1ae036804b00a2 0x1b4083845901a1)) (q (w 0x1554034810b0102 0x4ec28a82dd0146 0x88421884be80db 0x1ac09584590b3e) (w 0x494036804b00a2 0xa7c1ba848280d7 0x17c1b0830b069e 0x40425f807d00e2))) (q (q (w 0x54c08d83070892 0x11fc023838902ee 0x88405280b30a96 0x167c2e480870032) (w 0x7dc0d5808109ae 0x6b40358119022e 0x3142a7813d024a 0x28c2aa813b0a2a)) (q (w 0x29407a404785ba 0x72406e860b0b92 0x3ec0798125097e 0x35c05480f7027a) (w 0x1722023c553008e 0xa44088405f824a 0xde404f8405030a 0x1a2035c15b07da)))) (q (q (q (w 0x43401c815101be 0x1a608786548073 0x3400780110255 0x3e18d8315001b) (w 0x5e2008c06f069d 0x1b61c5821f0b46 0x2b4050822d0015 0x96409f400b80fe)) (q (w 0x482038c383023e 0xae400640398072 0xa64073801d0526 0x44c1a6401d8716) (w 0x4aa03ec3d90702 0x14f2025c04b00a2 0xc3c0194047808e 0x1fe06f81c88067))) (q (q (w 0xf34318828505d5 0x27e1f08415082e 0x28e17183610019 0x30c0ac8253017d) (w 0x94c00840ad80de 0x8840bd40b386de 0x121408580090cca 0x7bc20e80830b2e)) (q (w 0xd2004c55705be 0x20c0048119034a 0xb6a004c557018a 0x2b404382e70166) (w 0x159418781e10232 0x262b185570012 0x2ac01ac06b0019 0x20e20e83e101c6)))))) (q (q (q (q (q (w 0x2bc305839f07d1 0x4a4008811d0796 0x7bc043805c8023 0x94c011865105b6) (w 0x7fc261405d861e 0xfb420e80e3001a 0xc2a080ab0aae 0x2ae2ab81e10aca)) (q (w 0xf541e8802702a9 0x118411c80a505de 0xa8c03b807303de 0xcdc0d881570676) (w 0xc3c0b781f302c2 0x27402e8010815b 0xf840418565015a 0x155c17c80ab00de))) (q (q (w 0x6a413a802a8023 0x89411d8173039e 0xcec151807308c2 0x7cc19b81b102ae) (w 0x15940ca830f02de 0x1bc0b08011018e 0x2417c85570156 0x153428c85350ac6)) (q (w 0x3415c86428013 0x46211806f0312 0x158c2118131015d 0x2600480970012) (w 0x6fa007c00f030d 0x482015c11900fe 0x3840df405d824a 0x1fe116823f0192)))) (q (q (q (w 0x109407380430b15 0x27a041c0090ac6 0x109404182f9045a 0x4da041c0090ac6) (w 0x105412283f50192 0x27620581ef045a 0x2404180130ac5 0x39c09684c28027)) (q (w 0x34c2a64083884a 0x12404184ab011e 0x4c00482330ac6 0x4e00980970a6a) (w 0x4c07680070ac5 0x78400140078012 0x572004c5530a8e 0x16401b811b0666))) (q (q (w 0x135c04080190356 0xde06f81348027 0x1261d8825302f9 0x1fa027c03d009d) (w 0x29a02cc0ff01da 0x4bc050407f87a2 0x13142b580eb07de 0xb2c046851f03c2)) (q (w 0x20e2ae80070692 0x1fe165826300fd 0x8aa041c0830aa5 0x31417c802f002a) (w 0x260418008802b 0x1572041c047094d 0xd42004c51f0012 0x15d403183bf0196))))) (q (q (q (q (w 0xbd405c8115017a 0x154016847e80c7 0x8c0af80f102a6 0x22c0858105069e) (w 0x135c04081f7010e 0x126410380e50962 0x1c00483df0356 0xd24165800900c6)) (q (w 0x48a011c55d000e 0x18642b584c5007e 0x159c01780570002 0x1c011855d011e) (w 0xf42a3851f0012 0x5c06640018012 0x15542c2802f01fa 0xa42f64009811e))) (q (q (w 0x3d403880da802f 0x8241b085a7001a 0x167c0528221098e 0x19413e40238b92) (w 0x8841b080a302d2 0x17242cf8307014a 0x78408584bf0092 0x10401181f70102)) (q (w 0xf7c1a480690432 0x400b84cd024a 0x12b40194023800e 0x5c01184b1094e) (w 0x8e16e8001000e 0x1c1c580c10abd 0xa24019854a8053 0x40118029005b)))) (q (q (q (w 0x18ac004402385ba 0x8a004c007002e 0x147200ac007002a 0xeec2d3811306ee) (w 0x6ac0e7822107d2 0xd242668069024a 0x1c000838b07be 0x7a00ac0150a2e)) (q (w 0x1c1c583df0a4a 0x20c004854a802f 0x6ec0ae80ba8013 0x24416282e5076e) (w 0xb40d580810116 0x136c18781e10b5a 0x400b81f70012 0xf4c0394009802a))) (q (q (w 0x95c12a80b102ba 0x6ac2ea82d50c96 0xd940268261053e 0x144c162851b0a2e) (w 0x14540748521061e 0x400380150012 0xb2c15e800c8013 0x108c2ff83cb00da)) (q (w 0xc1c16840158532 0x108c02083650092 0x7dc040810b0a7e 0x5401e8025003e) (w 0x22400380010012 0x1c0008009002a 0x3242d3841a8003 0x43c2948043047e)))))))) (q (q (q (q (q (w 0x2004c3df06b6 0x2f421b401780ce 0x14a411f80c902a2 0x2602180090732) (w 0x167c064811300b9 0x10c00482210452 0x14b401740098692 0x2425781c30b7e)) (q (w 0x400384c50aba 0x154c00b830f0356 0x7c11685f08013 0x24000800707be) (w 0x36405b804a802f 0xec069808701aa 0x8e023804305ee 0x962a38061095d))) (q (q (w 0x129c0de80310a79 0x2400b8023004a 0x1d400640098002 0x5e1c58425038e) (w 0x400380990011 0x109c00e800a8013 0x274213801d095e 0x2402783df084e)) (q (w 0x15ba000c0070002 0xd341a8836f04a6 0x261a4806f02c2 0x107403581c70019) (w 0x5b40a0400b81c6 0x584034802702a2 0x761a4800500de 0xb340e0808d02a1)))) (q (q (q (w 0x1f416583710142 0x56c1ef834900de 0x15ac00380010aba 0x96004855c8047) (w 0x8c1878001000e 0xf7c30e40238aa6 0x1403481be8053 0x157c016c3df0692)) (q (w 0xf7c1c5800b098e 0x1a41e58446805f 0x7bc03b403187be 0x49c067833702b2) (w 0xe4029805105da 0xac0a880df006e 0x1fc23980310152 0xe2c1878119017a))) (q (q (w 0x169c099402b87be 0x62c06b80f706da 0x119c26a836f0752 0xcdc0d882b10546) (w 0x16dc1c580fd00b6 0xac2544031861e 0xb74018830f0012 0xbc1ef838b0016)) (q (w 0xc3c00485168017 0x8c000802f0016 0x11cc0a8400b800e 0xe2c1a4800500d2) (w 0x152c00383df0002 0x151a002c00b0046 0x92001c0050006 0x40038003061e))))) (q (q (q (q (w 0x42400f40038aa6 0x1c00180050002 0x95c13780b48017 0x2429f807b01a6) (w 0x1c0028001061e 0x24c04140098016 0x1400180090a7a 0x7340ac4003800e)) (q (w 0xd341a88027052e 0x3b41a4806f02c2 0x1402c84c0800b 0x1600380010006) (w 0x10941c58293002d 0x264002400981ce 0x3a001c0070006 0xf7c20f815b0506))) (q (q (w 0x8840528084800b 0xf5409281cf03a6 0x55400d81a9079e 0x5940b5825d0042) (w 0xd440138297070a 0xd240378161069a 0x1c002855d000e 0xf42a380030002)) (q (w 0x80401a40058006 0x3ec00e400b8846 0xa641ef84cd0022 0x7940778094801f) (w 0x1e4222804503d2 0x168c03683a50152 0x71400682bd0526 0x108c00a800b001e)))) (q (q (q (w 0xf7c002838b0532 0x60018001000e 0x14c32040038a72 0x3e4054835b0302) (w 0x1fc23981390146 0x31405e809b0442 0x12ec29d84d70102 0x14441ef838b0182)) (q (w 0x1c00180090002 0x484236805e800b 0x894111818b08ba 0x3f426f81030236) (w 0x6400284a302e2 0x7dc04084d70216 0x2428880c10a76 0xe2c00085310a6e))) (q (q (w 0x14ea002c0070006 0x14dc00385b10026 0x1429780030a62 0x4b425d40098002) (w 0x2428880e7084a 0x260008003018a 0x14bc00480930945 0x1c0018001000a)) (q (w 0xa40548148800b 0xe2c1ef84730ab6 0x1400184230532 0xb42994005800e) (w 0x1c00280030976 0x2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2027611 : (runProg 5 (evenMask 217) (s2027611,get4 s2027611 0) p2027611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h33 h36 h44 h52 h58 h59 h60 h64 h79 h80 h81 h91 h106 h111 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2661 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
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
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2027611 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1530,Z3198,(R u1 Z3 1)⟩,⟨(R u65 Z443 65),(R u101 Z1895 101),Z3817,(R u65 Z443 65)⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z2310 101),Z4041,(R (R Z799 u14 14) u15 15)⟩,⟨(R u85 Z1167 85),Z2797,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1553,(R u127 Z3294 127),(R u65 Z65 65)⟩,⟨Z502,(R u37 Z1959 37),Z3925,Z502⟩,⟨Z929,Z2375,Z4077,Z929⟩,⟨Z1225,Z2893,Z1225,Z1225⟩⟩,⟨⟨(R u65 Z130 65),Z1654,Z3412,(R u65 Z130 65)⟩,⟨(R u79 Z551 79),(R Z2058 u100 100),(R (R Z3953 u14 14) u50 50),(R u79 Z551 79)⟩,⟨(R Z1040 u116 116),(R (R Z2484 u80 80) u111 111),(R Z4126 u51 51),(R Z1040 u116 116)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2934 121),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z331 79),Z1765,Z3524,(R u79 Z331 79)⟩,⟨Z654,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z4017 u20 20),Z654⟩,⟨(R u85 Z1103 85),(R u37 (R u21 Z2710 21) 37),(R Z4149 u51 51),(R u85 Z1103 85)⟩,⟨Z1447,(R u127 (R u121 Z3037 121) 127),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1537,Z3207,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z463,(R u37 Z1906 37),Z3868,Z463⟩,⟨(R u21 (R u1 Z849 1) 21),Z2330,Z4045,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1171 85),Z2804,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u127 Z1583 127),Z3304,(R u65 Z71 65)⟩,⟨Z516,(R u101 Z1988 101),(R Z3932 u50 50),Z516⟩,⟨Z968,(R Z2381 u106 106),(R Z4090 u51 51),Z968⟩,⟨Z1235,(R Z2908 u116 116),Z1235,Z1235⟩⟩,⟨⟨Z173,(R Z1658 u80 80),Z3470,Z173⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u57 Z2074 57),(R Z3981 u20 20),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1064 85),(R u121 Z2516 121),Z4131,(R u85 Z1064 85)⟩,⟨Z1338,(R u121 Z2938 121),Z1338,Z1338⟩⟩,⟨⟨(R u79 Z343 79),Z1811,Z3665,(R u79 Z343 79)⟩,⟨(R Z718 u80 80),Z2204,(R Z4024 u20 20),(R Z718 u80 80)⟩,⟨(R u85 Z1110 85),(R u101 (R u85 Z2742 85) 101),Z4158,(R u85 Z1110 85)⟩,⟨(R u85 Z1487 85),(R u57 Z3112 57),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1541,(R u127 (R Z3258 u111 111) 127),(R u65 Z32 65)⟩,⟨Z479,(R u101 Z1933 101),Z3901,Z479⟩,⟨Z921,Z2346,(R Z4068 u106 106),Z921⟩,⟨Z1215,(R u127 Z2840 127),Z1215,Z1215⟩⟩,⟨⟨(R u1 Z92 1),(R u127 (R u79 Z1599 79) 127),Z3318,(R u1 Z92 1)⟩,⟨(R u27 Z528 27),Z2011,Z3938,(R u27 Z528 27)⟩,⟨(R (R Z988 u81 81) u91 91),Z2435,(R Z4115 u106 106),(R (R Z988 u81 81) u91 91)⟩,⟨(R u121 Z1271 121),(R u57 Z2924 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z181,(R u101 (R u65 Z1704 65) 101),Z3498,Z181⟩,⟨(R Z612 u80 80),(R Z2112 u106 106),(R Z3995 u106 106),(R Z612 u80 80)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2591 u116 116),Z4136,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u121 Z2942 121),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z353,(R u36 Z1825 36),Z3746,Z353⟩,⟨(R Z723 u80 80),(R Z2221 u111 111),(R Z4028 u20 20),(R Z723 u80 80)⟩,⟨Z1129,(R (R Z2776 u50 50) u56 56),Z1129,Z1129⟩,⟨Z1501,(R u121 Z3138 121),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1545,(R u127 (R Z3262 u111 111) 127),(R u1 Z43 1)⟩,⟨Z488,(R u101 Z1938 101),(R Z3918 u14 14),Z488⟩,⟨Z925,Z2365,(R Z4072 u51 51),Z925⟩,⟨Z1220,(R u127 Z2850 127),Z1220,Z1220⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3323,(R u65 Z117 65)⟩,⟨Z542,Z2045,(R Z3946 u14 14),Z542⟩,⟨Z1036,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4120 u56 56) u106 106),Z1036⟩,⟨Z1305,(R u121 Z2930 121),Z1305,Z1305⟩⟩,⟨⟨Z288,Z1757,Z3517,Z288⟩,⟨(R Z617 u80 80),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z4003 u51 51),(R Z617 u80 80)⟩,⟨(R u21 Z1080 21),(R Z2641 u116 116),(R Z4142 u50 50),(R u21 Z1080 21)⟩,⟨Z1434,(R u121 Z2977 121),Z1434,Z1434⟩⟩,⟨⟨(R Z404 u80 80),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3773,(R Z404 u80 80)⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R (R (R Z2275 u100 100) u106 106) u124 124),Z4035,(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨(R u85 Z1156 85),Z2793,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1515,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1532,Z3204,(R u1 Z9 1)⟩,⟨(R u65 Z449 65),(R u101 Z1896 101),Z3823,(R u65 Z449 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2311 101),(R Z4042 u50 50),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1168 85),Z2798,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u27 Z1554 27),(R u127 Z3298 127),(R u65 Z68 65)⟩,⟨(R Z509 u106 106),(R u37 Z1960 37),(R Z3929 u106 106),(R Z509 u106 106)⟩,⟨(R Z930 u81 81),(R Z2376 u106 106),Z4084,(R Z930 u81 81)⟩,⟨Z1226,Z2905,Z1226,Z1226⟩⟩,⟨⟨(R u36 Z150 36),(R Z1655 u80 80),Z3418,(R u36 Z150 36)⟩,⟨(R u79 Z556 79),(R Z2059 u100 100),(R (R Z3954 u14 14) u51 51),(R u79 Z556 79)⟩,⟨(R Z1041 u116 116),(R (R Z2485 u80 80) u111 111),Z4127,(R Z1041 u116 116)⟩,⟨Z1335,(R u121 Z2935 121),Z1335,Z1335⟩⟩,⟨⟨Z333,Z1808,Z3525,Z333⟩,⟨(R u79 Z657 79),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z4019 u20 20),(R u79 Z657 79)⟩,⟨(R u85 Z1104 85),(R u37 (R u21 Z2719 21) 37),(R (R Z4150 u51 51) u56 56),(R u85 Z1104 85)⟩,⟨(R u21 Z1449 21),(R u121 Z3039 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1538,Z3208,(R u65 Z19 65)⟩,⟨Z469,(R u37 Z1907 37),Z3872,Z469⟩,⟨Z883,Z2335,(R Z4046 u56 56),Z883⟩,⟨Z1182,(R u127 Z2837 127),Z1182,Z1182⟩⟩,⟨⟨Z87,(R u127 Z1588 127),Z3306,Z87⟩,⟨(R u27 Z520 27),(R u101 Z1996 101),(R Z3933 u51 51),(R u27 Z520 27)⟩,⟨Z969,Z2383,(R Z4096 u56 56),Z969⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2909,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z175,(R u101 (R u65 Z1692 65) 101),Z3488,Z175⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u57 Z2080 57),Z3983,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1066 85),(R Z2588 u116 116),(R Z4133 u50 50),(R u85 Z1066 85)⟩,⟨Z1339,(R u121 Z2939 121),Z1339,Z1339⟩⟩,⟨⟨(R u79 Z344 79),(R Z1813 u100 100),Z3666,(R u79 Z344 79)⟩,⟨(R Z719 u80 80),(R Z2217 u111 111),(R Z4025 u20 20),(R Z719 u80 80)⟩,⟨(R u85 Z1111 85),(R u101 (R u85 Z2745 85) 101),(R Z4163 u56 56),(R u85 Z1111 85)⟩,⟨(R u85 Z1490 85),(R Z3129 u63 63),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1542,(R u127 Z3259 127),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z480 u14 14),(R u101 Z1934 101),Z3903,(R Z480 u14 14)⟩,⟨Z922,(R Z2354 u14 14),Z4069,Z922⟩,⟨Z1217,(R u127 Z2841 127),Z1217,Z1217⟩⟩,⟨⟨(R u1 Z102 1),Z1606,Z3319,(R u1 Z102 1)⟩,⟨(R u27 Z532 27),(R u36 Z2016 36),(R Z3941 u14 14),(R u27 Z532 27)⟩,⟨Z1016,Z2439,(R (R Z4116 u50 50) u106 106),Z1016⟩,⟨(R u121 Z1280 121),(R u57 Z2925 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z184,Z1712,Z3500,Z184⟩,⟨(R Z613 u80 80),Z2135,Z3997,(R Z613 u80 80)⟩,⟨Z1076,Z2592,(R Z4137 u56 56),Z1076⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u121 Z2943 121),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z383,(R u52 (R u36 Z1828 36) 52),Z3752,Z383⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z2222 u111 111),(R Z4029 u20 20),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u21 Z1130 21),Z2790,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1504,(R u127 (R u121 Z3143 121) 127),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1546,(R u127 (R Z3263 u111 111) 127),(R u1 Z44 1)⟩,⟨Z491,(R u101 Z1939 101),Z3920,Z491⟩,⟨Z926,Z2369,Z4073,Z926⟩,⟨Z1221,(R u127 Z2852 127),Z1221,Z1221⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3325,(R u65 Z126 65)⟩,⟨(R u79 Z543 79),Z2047,(R (R Z3950 u14 14) u106 106),(R u79 Z543 79)⟩,⟨(R Z1037 u116 116),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4122 u106 106),(R Z1037 u116 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2931 121),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z290,(R (R Z1759 u100 100) u106 106),Z3519,Z290⟩,⟨(R u79 Z645 79),(R (R (R Z2143 u44 44) u58 58) u170 170),Z4006,(R u79 Z645 79)⟩,⟨(R u21 Z1081 21),(R Z2642 u116 116),(R Z4143 u50 50),(R u21 Z1081 21)⟩,⟨Z1437,(R u121 Z2979 121),Z1437,Z1437⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1889 101),Z3774,(R Z405 u80 80)⟩,⟨Z795,Z2276,Z4037,Z795⟩,⟨(R u85 Z1157 85),Z2794,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1518,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1533,Z3205,(R u1 Z10 1)⟩,⟨Z455,(R u101 Z1898 101),Z3854,Z455⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2325 u111 111),(R Z4043 u51 51),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1169 85),Z2802,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u27 Z1558 27),(R u127 Z3299 127),(R u65 Z69 65)⟩,⟨Z512,(R u101 Z1985 101),Z3930,Z512⟩,⟨Z936,(R Z2378 u106 106),Z4086,Z936⟩,⟨Z1227,(R Z2906 u116 116),Z1227,Z1227⟩⟩,⟨⟨(R u36 Z156 36),(R Z1656 u80 80),Z3427,(R u36 Z156 36)⟩,⟨Z565,(R u57 Z2067 57),(R (R Z3957 u14 14) u56 56),Z565⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2486 u80 80) u111 111),Z4128,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1336,(R u121 Z2936 121),Z1336,Z1336⟩⟩,⟨⟨(R u79 Z334 79),Z1809,Z3610,(R u79 Z334 79)⟩,⟨(R u79 Z660 79),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z4021 u20 20),(R u79 Z660 79)⟩,⟨(R u85 Z1106 85),(R u37 (R u21 Z2720 21) 37),(R Z4152 u51 51),(R u85 Z1106 85)⟩,⟨(R u85 Z1475 85),Z3105,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1539,Z3209,(R u65 Z23 65)⟩,⟨Z474,(R u37 Z1908 37),(R Z3896 u14 14),Z474⟩,⟨(R (R Z906 u20 20) u50 50),Z2340,Z4048,(R (R Z906 u20 20) u50 50)⟩,⟨Z1213,Z2838,Z1213,Z1213⟩⟩,⟨⟨Z88,(R u127 (R u79 Z1589 79) 127),(R Z3316 u124 124),Z88⟩,⟨Z521,(R u101 Z1997 101),Z3934,Z521⟩,⟨Z972,Z2387,Z4100,Z972⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2910 u116 116),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z178,(R u101 (R u65 Z1698 65) 101),Z3491,Z178⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u121 Z2102 121),Z3987,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1068 85),(R Z2589 u116 116),(R Z4134 u51 51),(R u85 Z1068 85)⟩,⟨Z1340,(R u121 Z2940 121),Z1340,Z1340⟩⟩,⟨⟨(R u79 Z346 79),(R Z1814 u100 100),Z3668,(R u79 Z346 79)⟩,⟨(R Z720 u80 80),(R Z2218 u111 111),(R (R Z4026 u20 20) u50 50),(R Z720 u80 80)⟩,⟨(R u85 Z1112 85),(R u101 (R u85 Z2746 85) 101),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1496,(R u127 (R u121 Z3132 121) 127),Z1496,Z1496⟩⟩⟩,⟨⟨⟨Z35,Z1543,(R u127 (R Z3260 u111 111) 127),Z35⟩,⟨(R Z481 u14 14),(R u101 Z1936 101),(R Z3910 u50 50),(R Z481 u14 14)⟩,⟨Z923,Z2358,Z4070,Z923⟩,⟨Z1218,Z2842,Z1218,Z1218⟩⟩,⟨⟨(R u1 Z103 1),Z1609,Z3321,(R u1 Z103 1)⟩,⟨(R Z534 u15 15),(R u36 Z2022 36),(R (R Z3943 u14 14) u20 20),(R Z534 u15 15)⟩,⟨Z1017,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4117 u51 51) u106 106),Z1017⟩,⟨(R (R Z1282 u81 81) u91 91),(R u57 Z2928 57),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z284,(R u36 Z1723 36),Z3501,Z284⟩,⟨(R Z614 u80 80),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3999,(R Z614 u80 80)⟩,⟨(R u21 Z1077 21),(R Z2593 u116 116),Z4139,(R u21 Z1077 21)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u121 Z2944 121),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z386,(R u52 (R u36 Z1830 36) 52),Z3756,Z386⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),Z2256,(R (R Z4030 u20 20) u56 56),(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨(R u21 Z1131 21),Z2791,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1511,(R u127 (R u121 Z3144 121) 127),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1547,(R u127 Z3292 127),(R u1 Z45 1)⟩,⟨Z496,(R u101 Z1941 101),(R Z3922 u20 20),Z496⟩,⟨Z927,Z2370,Z4074,Z927⟩,⟨Z1223,Z2855,Z1223,Z1223⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3327,(R u65 Z127 65)⟩,⟨(R u79 Z545 79),Z2051,(R Z3951 u14 14),(R u79 Z545 79)⟩,⟨(R Z1038 u116 116),Z2472,Z4124,(R Z1038 u116 116)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2932 121),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z291,(R (R Z1760 u100 100) u106 106),Z3521,Z291⟩,⟨(R u79 Z647 79),Z2170,(R Z4009 u56 56),(R u79 Z647 79)⟩,⟨(R u21 Z1083 21),(R Z2644 u116 116),(R (R Z4144 u50 50) u56 56),(R u21 Z1083 21)⟩,⟨(R (R Z1443 u91 91) u124 124),(R u121 Z2981 121),(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1890 101),Z3810,(R u1 Z408 1)⟩,⟨Z796,(R u37 Z2278 37),(R Z4039 u106 106),Z796⟩,⟨(R u85 Z1159 85),Z2795,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1527,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1527,Z1527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1536,Z3206,(R u1 Z15 1)⟩,⟨Z459,(R u101 (R Z1904 u69 69) 101),Z3866,Z459⟩,⟨(R u21 (R u1 Z847 1) 21),Z2329,Z4044,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1170 85),Z2803,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1577 u15 15) u63 63),(R u127 Z3300 127),(R u65 Z70 65)⟩,⟨(R u27 Z515 27),(R u101 Z1987 101),Z3931,(R u27 Z515 27)⟩,⟨(R (R Z959 u20 20) u51 51),Z2379,(R Z4088 u50 50),(R (R Z959 u20 20) u51 51)⟩,⟨Z1228,(R Z2907 u116 116),Z1228,Z1228⟩⟩,⟨⟨Z172,(R Z1657 u80 80),Z3430,Z172⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u57 Z2070 57),(R Z3959 u14 14),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),(R (R (R Z2511 u33 33) u50 50) u51 51),(R Z4129 u56 56),(R u85 Z1060 85)⟩,⟨Z1337,(R u121 Z2937 121),Z1337,Z1337⟩⟩,⟨⟨(R u79 Z335 79),Z1810,Z3663,(R u79 Z335 79)⟩,⟨Z707,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z4023 u20 20) u106 106),Z707⟩,⟨(R u85 Z1107 85),(R u101 (R u85 Z2736 85) 101),(R Z4154 u56 56),(R u85 Z1107 85)⟩,⟨(R u85 Z1481 85),(R u57 Z3111 57),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1540,Z3210,(R u65 Z27 65)⟩,⟨Z475,(R u101 Z1932 101),(R Z3900 u20 20),Z475⟩,⟨Z920,Z2341,Z4066,Z920⟩,⟨Z1214,Z2839,Z1214,Z1214⟩⟩,⟨⟨(R u1 Z91 1),(R u127 (R u79 Z1595 79) 127),Z3317,(R u1 Z91 1)⟩,⟨(R u27 Z522 27),(R u101 Z2000 101),(R Z3936 u56 56),(R u27 Z522 27)⟩,⟨(R (R Z983 u81 81) u91 91),(R (R Z2408 u15 15) u63 63),(R Z4114 u106 106),(R (R Z983 u81 81) u91 91)⟩,⟨(R u121 Z1268 121),(R Z2911 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z179,(R u101 (R u65 Z1703 65) 101),Z3495,Z179⟩,⟨Z606,(R u121 Z2106 121),Z3990,Z606⟩,⟨(R u85 Z1073 85),(R Z2590 u116 116),Z4135,(R u85 Z1073 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u121 Z2941 121),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z349 u69 69),(R u52 (R u36 Z1821 36) 52),Z3670,(R Z349 u69 69)⟩,⟨(R Z721 u80 80),(R Z2219 u111 111),(R (R Z4027 u20 20) u51 51),(R Z721 u80 80)⟩,⟨Z1128,Z2753,Z1128,Z1128⟩,⟨Z1500,(R u121 Z3137 121),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1544,(R u127 (R Z3261 u111 111) 127),(R u1 Z38 1)⟩,⟨Z486,(R u101 Z1937 101),Z3916,Z486⟩,⟨Z924,Z2359,(R Z4071 u50 50),Z924⟩,⟨Z1219,(R u127 Z2849 127),Z1219,Z1219⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3322,(R u1 Z104 1)⟩,⟨(R u79 Z539 79),(R u36 Z2029 36),(R Z3944 u14 14),(R u79 Z539 79)⟩,⟨Z1020,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4118 u106 106),Z1020⟩,⟨Z1288,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1288,Z1288⟩⟩,⟨⟨Z287,(R u36 Z1727 36),Z3505,Z287⟩,⟨(R Z616 u80 80),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z4001 u50 50),(R Z616 u80 80)⟩,⟨(R u21 Z1078 21),Z2639,(R (R Z4141 u50 50) u51 51),(R u21 Z1078 21)⟩,⟨Z1431,(R u121 Z2945 121),Z1431,Z1431⟩⟩,⟨⟨(R Z401 u80 80),(R u52 (R u36 Z1834 36) 52),Z3757,(R Z401 u80 80)⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R Z2270 u100 100) u106 106) u124 124),(R Z4032 u20 20),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨(R u21 Z1140 21),Z2792,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1513,Z3158,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1548,(R u127 Z3293 127),(R u65 Z63 65)⟩,⟨Z497,Z1958,Z3923,Z497⟩,⟨Z928,Z2371,(R Z4075 u56 56),Z928⟩,⟨Z1224,Z2887,Z1224,Z1224⟩⟩,⟨⟨(R u65 Z129 65),(R Z1653 u80 80),Z3328,(R u65 Z129 65)⟩,⟨Z547,Z2053,(R Z3952 u14 14),Z547⟩,⟨(R Z1039 u116 116),Z2473,(R Z4125 u50 50),(R Z1039 u116 116)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2933 121),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1762 u100 100) u106 106),Z3522,(R Z296 u69 69)⟩,⟨(R u79 Z648 79),Z2188,Z4013,(R u79 Z648 79)⟩,⟨(R u21 Z1085 21),(R Z2645 u116 116),(R Z4146 u50 50),(R u21 Z1085 21)⟩,⟨(R (R Z1445 u91 91) u124 124),(R u127 (R u121 Z3036 121) 127),(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1891 101),Z3813,(R u65 Z434 65)⟩,⟨Z797,(R u101 Z2307 101),Z4040,Z797⟩,⟨(R u85 Z1166 85),Z2796,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1529,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1529,Z1529⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2027611 ok2027611)
