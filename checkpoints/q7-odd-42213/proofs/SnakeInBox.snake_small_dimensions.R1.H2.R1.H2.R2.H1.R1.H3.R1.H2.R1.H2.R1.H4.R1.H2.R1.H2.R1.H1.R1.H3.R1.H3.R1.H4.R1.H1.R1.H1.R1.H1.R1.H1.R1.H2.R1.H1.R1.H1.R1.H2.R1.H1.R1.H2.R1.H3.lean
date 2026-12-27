import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2739508 : Store4 := (node (node (node (node (node (lf 155655) (lf 1532077) (lf 114912858284177) (lf 8389492828)) (node (lf 900803498022609028) (lf 1499191) (lf 12839492372788972978204) (lf 3293509)) (node (lf 118207768879251) (lf 811075) (lf 1859683) (lf 10469859356)) (node (lf 855771900466610318) (lf 1044949476249747592) (lf 8389500973) (lf 17046683715))) (node (node (lf 2483200005) (lf 15906218149) (lf 1728659) (lf 69826438225983)) (node (lf 11745239183) (lf 101717107974297) (lf 9298167940976811278492) (lf 3211631)) (node (lf 13745439023113) (lf 13758931077) (lf 128108474179749) (lf 1335403)) (node (lf 1008894837687255184) (lf 6241755205) (lf 140203773452495) (lf 16644751446))) (node (node (lf 10134560903) (lf 8781505959783715618958) (lf 423386199232135190) (lf 1148555359906676926)) (node (lf 7674638256168252850316) (lf 16845856923) (lf 15101321431) (lf 125353990062096)) (node (lf 14698127515) (lf 127007486189767) (lf 131407277777063) (lf 15772057652)) (node (lf 125906229502117) (lf 6376005711) (lf 811059) (lf 15435915366))) (node (node (lf 4899020805) (lf 6863008549520194945170) (lf 14832853147) (lf 3326211)) (node (lf 29139004497941) (lf 8523341879) (lf 53332622934096) (lf 126454038577176)) (node (lf 990879889489084556) (lf 360328107062231048) (lf 136355080093896) (lf 13422362691)) (node (lf 127005875364007) (lf 14966972559) (lf 8523849851) (lf 127005875364007)))) (node (node (node (lf 1335429) (lf 1925295) (lf 123709085556881) (lf 139105067180221)) (node (lf 112709673787525) (lf 34088551759894) (lf 16980353243) (lf 3342663)) (node (lf 100615582834823) (lf 1859779) (lf 1876069) (lf 139648446742556)) (node (lf 999903581619536014) (lf 1794253) (lf 139104127590573) (lf 125357748158536))) (node (node (lf 13221568645) (lf 1433647) (lf 14832787653) (lf 69826371108926)) (node (lf 13892706439) (lf 101717040857240) (lf 53332690001999) (lf 3187075)) (node (lf 88520954929289) (lf 1630279) (lf 1044961022799544484) (lf 16912769148)) (node (lf 1368227) (lf 14832771277) (lf 1076488969238724782) (lf 126458870415456))) (node (node (lf 13355835527) (lf 1466419) (lf 122060220809366) (lf 141304224751841)) (node (lf 1543675923) (lf 139100906021021) (lf 140202699612375) (lf 138548129792016)) (node (lf 51129237069845) (lf 127007083520135) (lf 131407143297191) (lf 12214362166)) (node (lf 1026915284114751620) (lf 5302181903) (lf 2056403) (lf 139653412798566))) (node (node (lf 4899151881) (lf 3557179412) (lf 16846119067) (lf 3277077)) (node (lf 10182836931262867980292) (lf 12819325111) (lf 141302345490653) (lf 138548666662936)) (node (lf 12819112091) (lf 114912455614661) (lf 909419) (lf 15033172035)) (node (lf 1035927981531652258) (lf 53331750412361) (lf 8523833403) (lf 1035927981531652258)))) (node (node (node (lf 1597575) (lf 1417261) (lf 1008921229322190992) (lf 139104127525053)) (node (lf 112710479093893) (lf 105015777091735) (lf 15101304989) (lf 3260747)) (node (lf 14429642899) (lf 11953940561512599404548) (lf 59380406698020) (lf 1597603)) (node (lf 15100813469) (lf 1925327) (lf 1957999) (lf 16644636744))) (node (node (lf 882795696314450053) (lf 11879702671) (lf 14765670596) (lf 141304358887647)) (node (lf 43981606076424) (lf 549473243359494170) (lf 69825364418639) (lf 10939924496)) (node (lf 87971199107208) (lf 47833655336967) (lf 61029808365607) (lf 12080144436)) (node (lf 3557138469) (lf 15906480325) (lf 901228) (lf 138553498501216))) (node (node (lf 7305658333200028598407) (lf 3959873587) (lf 1794139) (lf 141304157634784)) (node (lf 14161207443) (lf 139100905906333) (lf 14967038159) (lf 98966247473176)) (node (lf 50579481198604) (lf 127008023044231) (lf 1071984270166769830) (lf 123157516910646)) (node (lf 6912598055) (lf 14027448519) (lf 1728691) (lf 16913358972))) (node (node (lf 84122371432581) (lf 101716973740197) (lf 53332555816989) (lf 3211559)) (node (lf 30238247673863) (lf 140200551833775) (lf 141302345474209) (lf 100066027552796)) (node (lf 10403111055) (lf 128106595147913) (lf 1958123) (lf 15435874371)) (node (lf 311332) (lf 5436448841) (lf 17114816731) (lf 311332)))) (node (node (node (lf 1089541) (lf 11879686285) (lf 6107619411) (lf 1139548160517701820)) (node (lf 918828892453707908) (lf 855785096552530070) (lf 16980353229) (lf 3277149)) (node (lf 14429905047) (lf 15369576645) (lf 130307497681061) (lf 14362632278)) (node (lf 88521223381137) (lf 5436448837) (lf 8523735119) (lf 125358687682646))) (node (node (lf 2617434119) (lf 16040452263) (lf 51682885648454) (lf 1153061709118554334)) (node (lf 114910844559501) (lf 16845873339) (lf 140202833862875) (lf 13087408144)) (node (lf 101165808427144) (lf 98530627489893313900199942) (lf 56631426072614) (lf 123157382692916)) (node (lf 6778298373) (lf 15906480269) (lf 1007715) (lf 15772450916))) (node (node (lf 40133852209159) (lf 12148170899) (lf 6376087579) (lf 3227907)) (node (lf 15944596496403) (lf 1564735) (lf 1843297) (lf 109961363914776)) (node (lf 121506840682637) (lf 8486466157489704943750) (lf 136904835915977) (lf 15772074038)) (node (lf 56628540203047) (lf 14966972615) (lf 140754200363192) (lf 17047683198))) (node (node (lf 684626317392527492) (lf 103366442524850) (lf 68725987057693) (lf 3309867)) (node (lf 47832446984199) (lf 1597507) (lf 1153045214564941984) (lf 117658213859356)) (node (lf 14966841499) (lf 1044949476249747652) (lf 8389501029) (lf 2031683)) (node (lf 385069) (lf 53331750363153) (lf 2072701) (lf 385069))))) (node (node (node (node (lf 9518817198302440767492) (lf 1925293) (lf 123709085573265) (lf 141304224768237)) (node (lf 1155085) (lf 34088551858214) (lf 15101305051) (lf 3342661)) (node (lf 10268893319) (lf 1614019) (lf 6913040483) (lf 15771861020)) (node (lf 999887088542466190) (lf 1044949476249731208) (lf 68726792429613) (lf 17047249022))) (node (node (lf 4630683653) (lf 12684992653) (lf 14698602707) (lf 69827176546398)) (node (lf 13892722831) (lf 136901614297269) (lf 1826911) (lf 3285391)) (node (lf 1677901844) (lf 125907840311429) (lf 130307497435301) (lf 1925283)) (node (lf 303139) (lf 7315497029) (lf 140203773452463) (lf 138552827412566))) (node (node (lf 11208302727) (lf 11879694508) (lf 122609976631495) (lf 141304359002361)) (node (lf 7674638256168252850312) (lf 9224227824150620029082) (lf 140202833862863) (lf 126453501706256)) (node (lf 12550627475) (lf 113812943986823) (lf 128108608413863) (lf 16644472884)) (node (lf 125905692565637) (lf 7449747535) (lf 679987) (lf 15772467302))) (node (node (lf 1677860873) (lf 1482805) (lf 16846151899) (lf 3350935)) (node (lf 29138736029701) (lf 8523341871) (lf 6510329936) (lf 10201423896)) (node (lf 990895282853224602) (lf 40136872591368) (lf 136355080077512) (lf 13423370312)) (node (lf 127005338427527) (lf 16040714383) (lf 8389615707) (lf 127005338427527)))) (node (node (node (lf 1597573) (lf 1532067) (lf 123709085524113) (lf 141304224653533)) (node (lf 95118293082253) (lf 105015777091763) (lf 14832853149) (lf 3162443)) (node (lf 118207768879239) (lf 1613893) (lf 59930162520133) (lf 12080930868)) (node (lf 999903581216882830) (lf 1925325) (lf 130307497500845) (lf 126457259802696))) (node (node (lf 11074117765) (lf 7449468967) (lf 14765670596) (lf 141304358985967)) (node (lf 13892968591) (lf 136351858475188) (lf 69825498701911) (lf 3219847)) (node (lf 101715631349911) (lf 47834058006599) (lf 1062975421309026468) (lf 17046683683)) (node (lf 1466531) (lf 15906513101) (lf 1144045712696787118) (lf 15033262176))) (node (node (lf 11208417415) (lf 3691421747) (lf 118211594469526) (lf 141304291885304)) (node (lf 1812127763) (lf 103915996946589) (lf 14967070935) (lf 139647641436176)) (node (lf 51129237020685) (lf 127008023109831) (lf 1071984270166999238) (lf 13087719478)) (node (lf 1026919682161262724) (lf 7449862223) (lf 2056371) (lf 2031723))) (node (node (lf 84122371432583) (lf 29140413874196) (lf 9224371956933029675162) (lf 3211543)) (node (lf 1237015) (lf 140200551866551) (lf 141302345490641) (lf 139648178307096)) (node (lf 14966595739) (lf 128106595147973) (lf 876643) (lf 15033983072)) (node (lf 1035923583015338118) (lf 5436465225) (lf 17114833147) (lf 1035923583015338118)))) (node (node (node (lf 1335443) (lf 7315234853) (lf 1008921229322158224) (lf 1153060609606910172)) (node (lf 112711552966797) (lf 101717107859607) (lf 139103322218701) (lf 3293515)) (node (lf 118209782145171) (lf 13758963909) (lf 55531914428452) (lf 13422362659)) (node (lf 10805780625) (lf 1925339) (lf 8523735143) (lf 138551887888456))) (node (node (lf 1105927) (lf 16040468655) (lf 1802436) (lf 141304358887615)) (node (lf 43981606060040) (lf 12819341499) (lf 12913153249393756520526) (lf 98965710602256)) (node (lf 101165808427158) (lf 56629748359175) (lf 61029808136231) (lf 13087703092)) (node (lf 6778363941) (lf 13758931085) (lf 7382859856) (lf 139653010145376))) (node (node (lf 1122313) (lf 3691405331) (lf 6376104027) (lf 3162371)) (node (lf 12013756563) (lf 851282596235411612) (lf 17114587351) (lf 100065759117336)) (node (lf 103914386186381) (lf 7896134315035445444742) (lf 1071983720075411622) (lf 125356540198966)) (node (lf 3691307015) (lf 14966989007) (lf 137454121795762) (lf 17046683755))) (node (node (lf 110510650499205) (lf 103915996995749) (lf 68725718605853) (lf 3309863)) (node (lf 47830433718279) (lf 17114325175) (lf 141302345375905) (lf 10469531676)) (node (lf 12819062935) (lf 114912455598217) (lf 1925347) (lf 15436636262)) (node (lf 2550431752) (lf 6510223437) (lf 17114816699) (lf 2550431752)))) (node (node (node (lf 1409359877) (lf 15906250925) (lf 5839151123) (lf 1153060608667254972)) (node (lf 1216014783430647814) (lf 828762948696850582) (lf 14832738461) (lf 3211615)) (node (lf 118209782145159) (lf 13490495621) (lf 125909316706469) (lf 15033720928)) (node (lf 123705863938201) (lf 6241787981) (lf 8523735087) (lf 126458199326806))) (node (node (lf 4764917767) (lf 12819226767) (lf 51682885648406) (lf 1153061709118554302)) (node (lf 6493974569610265067656) (lf 12819325083) (lf 15101321435) (lf 109960827043856)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 60480052314150) (lf 125356405981236)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 1007699) (lf 16644866148))) (node (node (lf 4899020807) (lf 12550856883) (lf 14967087323) (lf 3252619)) (node (lf 29138736029715) (lf 4228341815) (lf 53332690051153) (lf 117657945423896)) (node (lf 121508719763613) (lf 1646665) (lf 136904835899593) (lf 16644489270)) (node (lf 56628540137479) (lf 16040714439) (lf 17181909176) (lf 139654889193596))) (node (node (lf 900799099506311300) (lf 101167217918116) (lf 68725718491165) (lf 3326251)) (node (lf 10256777027746147745798) (lf 565315) (lf 9445746397716005126304) (lf 123155772080156)) (node (lf 12819030159) (lf 936859236700815496) (lf 7315693645) (lf 2031811)) (node (lf 10994736881380318609442) (lf 5436416017) (lf 68727664902236) (lf 10994736881380318609442))))) (node (node (node (node (lf 1106053) (lf 1433763) (lf 123709085556937) (lf 141304224768221)) (node (lf 86321394720901) (lf 34088551858198) (lf 139103322218715) (lf 3211591)) (node (lf 12282175639) (lf 1630403) (lf 15504023779) (lf 16644276252)) (node (lf 999903581619568790) (lf 12175328519692063703106) (lf 110016824868412175078228012) (lf 117661166649416))) (node (node (lf 4630814725) (lf 15906349229) (lf 14430134419) (lf 69827176546366)) (node (lf 113811198713999) (lf 136901614297241) (lf 53332690034775) (lf 3309935)) (node (lf 1677901832) (lf 15369543813) (lf 1062977070778040516) (lf 2031651)) (node (lf 319523) (lf 7315628109) (lf 131407143362735) (lf 139652339056726))) (node (node (lf 13355786375) (lf 11879694480) (lf 122609976533143) (lf 141304359002337)) (node (lf 7674638256168252833928) (lf 103916399665309) (lf 15101321423) (lf 9664552976)) (node (lf 981886983818403986) (lf 127008023060679) (lf 131407143526599) (lf 138550545711156)) (node (lf 125906229436549) (lf 6375989319) (lf 67076786634802) (lf 16644882534))) (node (node (lf 40133852274697) (lf 29140480991253) (lf 14967070875) (lf 3293455)) (node (lf 29139004465157) (lf 69823216705591) (lf 6510313552) (lf 15771828248)) (node (lf 990895282651873420) (lf 43985364631560) (lf 1925227) (lf 14362001475)) (node (lf 127005875298439) (lf 8781650092566125265038) (lf 8389615675) (lf 127005875298439)))) (node (node (node (lf 1204359) (lf 1925307) (lf 1008921229322191048) (lf 141304224653501)) (node (lf 112710479126669) (lf 101717107957927) (lf 15101305037) (lf 3195211)) (node (lf 118209782161559) (lf 55530236715013) (lf 59930162274341) (lf 12215148598)) (node (lf 10805813401) (lf 1695939) (lf 1067481769849749676) (lf 13422649416))) (node (node (lf 13221601413) (lf 11879702695) (lf 1802450) (lf 141304358985951)) (node (lf 927837190414786694) (lf 136351858475160) (lf 69825498701903) (lf 83572547584016)) (node (lf 101715094462601) (lf 56630151028807) (lf 1062977070777794724) (lf 17046986878)) (node (lf 1859747) (lf 14027432077) (lf 7449976913) (lf 15772418144))) (node (node (lf 13355901063) (lf 3959857203) (lf 122060220711062) (lf 141304291885280)) (node (lf 10403111059) (lf 139100905971885) (lf 17114587355) (lf 85772107743256)) (node (lf 50579481247764) (lf 118211393151111) (lf 1071984270166999206) (lf 109963377180726)) (node (lf 1368103) (lf 7449731087) (lf 1859795) (lf 2031851))) (node (node (lf 110510650499207) (lf 3557064724) (lf 1810525) (lf 3178789)) (node (lf 30238247673875) (lf 17114325179) (lf 141302345490593) (lf 10940022812)) (node (lf 12819112087) (lf 110514274869385) (lf 1007723) (lf 15301640259)) (node (lf 2617548809) (lf 6510223439) (lf 16980599003) (lf 2617548809)))) (node (node (node (lf 1597587) (lf 11879686309) (lf 1008921229187940496) (lf 1153060609606910140)) (node (lf 918828891648401540) (lf 105015642742935) (lf 123709890863261) (lf 3342667)) (node (lf 12282159239) (lf 125907840344261) (lf 59380406452260) (lf 13423108168)) (node (lf 15100813465) (lf 1053962173398220994) (lf 7449927759) (lf 139651399532616))) (node (node (lf 2617319431) (lf 12819226791) (lf 1761367) (lf 141304358756543)) (node (lf 97316510998665) (lf 12685107379) (lf 12913288357932669026382) (lf 100065222246416)) (node (lf 101165338640520) (lf 56630687948871) (lf 60480052543558) (lf 109963242962996)) (node (lf 3557072901) (lf 15906611405) (lf 901200) (lf 126459138850916))) (node (node (lf 1140924423) (lf 12282405043) (lf 6241869907) (lf 3187075)) (node (lf 14161240211) (lf 1135011022429913260) (lf 17114587343) (lf 10201096216)) (node (lf 121506572230797) (lf 8486430125394151096454) (lf 136904835916005) (lf 126456051843126)) (node (lf 6912663591) (lf 16040730831) (lf 141303956185273) (lf 17047576702))) (node (node (lf 110511187370117) (lf 103916265447589) (lf 68725987057741) (lf 3195179)) (node (lf 47832447000599) (lf 17114325167) (lf 1153045214564942032) (lf 13087506460)) (node (lf 14966546583) (lf 128106595131529) (lf 2056427) (lf 1925187)) (node (lf 311304) (lf 5436448785) (lf 16846119099) (lf 311304)))) (node (node (node (lf 2483101701) (lf 12684992677) (lf 1761491) (lf 2089087)) (node (lf 9731956871) (lf 855785096552431766) (lf 16980353181) (lf 3318163)) (node (lf 7896026202252887867526) (lf 125907571875973) (lf 130307766132933) (lf 15302156388)) (node (lf 123705863938193) (lf 7315529805) (lf 69826438291535) (lf 14362173526))) (node (node (lf 4765048839) (lf 16040583343) (lf 47834259308566) (lf 1153061709118423230)) (node (lf 7674566190327676371080) (lf 16845889723) (lf 123710025162959) (lf 117657408552976)) (node (lf 10537361555) (lf 98531217821735768159698950) (lf 128108608643271) (lf 126455917625396)) (node (lf 55528894275589) (lf 1695823) (lf 1007667) (lf 138553766936676))) (node (node (lf 1677795333) (lf 12282388627) (lf 14832853203) (lf 3260675)) (node (lf 29139004465171) (lf 8523341883) (lf 53332622934096) (lf 123155503644696)) (node (lf 121508719730829) (lf 44535120453701) (lf 136355080093924) (lf 138550679928886)) (node (lf 88859811120685952352403462) (lf 13893165199) (lf 16712007864) (lf 88859811120685952352403462))) (node (node (lf 900803497552822404) (lf 103366241173668) (lf 12839492374438441861196) (lf 3178821)) (node (lf 10268893331) (lf 581699) (lf 1153045214564843680) (lf 125354795368476)) (node (lf 14966513807) (lf 8560226109437932765320) (lf 7315693613) (lf 16912449603)) (node (lf 1433773) (lf 6510223377) (lf 8389607532) (lf 1433773))))) (node (node (node (node (lf 1204357) (lf 1532079) (lf 114912724066449) (lf 139105067180253)) (node (lf 95117487743109) (lf 30239925518358) (lf 123709890977949) (lf 3227975)) (node (lf 14429659287) (lf 1728707) (lf 8634112179769926238370) (lf 138548935098396)) (node (lf 999903581619568782) (lf 1695949) (lf 139104127590605) (lf 123158724870216))) (node (node (lf 11074084997) (lf 15906218125) (lf 14698569875) (lf 69827176415294)) (node (lf 11745222791) (lf 136901614280857) (lf 69825498701915) (lf 3252619)) (node (lf 1677885448) (lf 8412634141899923931268) (lf 1062977070778040484) (lf 2031779)) (node (lf 1351843) (lf 14027432133) (lf 140203773255855) (lf 125359358771296))) (node (node (lf 11208351879) (lf 11879678096) (lf 122060220809414) (lf 141304358969569)) (node (lf 1204243) (lf 139100906021045) (lf 17114603743) (lf 16644177936)) (node (lf 1286173) (lf 118210990497927) (lf 127008828350631) (lf 139650057355316)) (node (lf 810742502000967812) (lf 7449731143) (lf 2056419) (lf 138553901154406))) (node (node (lf 4899086345) (lf 3557179428) (lf 14698569883) (lf 3178773)) (node (lf 10182728842672787832836) (lf 69823216672815) (lf 123710025212113) (lf 16644243480)) (node (lf 990895282853224588) (lf 43985364615176) (lf 893035) (lf 14362894422)) (node (lf 819750800901554310) (lf 1712209) (lf 8523833435) (lf 819750800901554310)))) (node (node (node (lf 1335431) (lf 1053944579064430754) (lf 941365585509941392) (lf 141304224522429)) (node (lf 95118293049477) (lf 105015777091751) (lf 16980386013) (lf 3244363)) (node (lf 12282159251) (lf 11953832472922519257092) (lf 59380406698052) (lf 1335363)) (node (lf 10805813393) (lf 1794255) (lf 1135037413930401964) (lf 15772221512))) (node (node (lf 13221798021) (lf 12819243183) (lf 1720516) (lf 141304358985919)) (node (lf 1187857) (lf 136351858458776) (lf 69825364451415) (lf 85771570872336)) (node (lf 828750302635278472) (lf 56630687899719) (lf 1892455) (lf 100067638165556)) (node (lf 1351717) (lf 14832738501) (lf 7382859856) (lf 16644833376))) (node (node (lf 13356032135) (lf 3557187603) (lf 999917328870719638) (lf 141304291852512)) (node (lf 12013723795) (lf 139100905971869) (lf 140202699579599) (lf 10939990040)) (node (lf 50579481247756) (lf 127007486173319) (lf 1044962122311188646) (lf 117659958689846)) (node (lf 3691372583) (lf 4058707078566841466894) (lf 1859763) (lf 16912449643))) (node (node (lf 110511187370119) (lf 103916265447603) (lf 68725987057755) (lf 3309861)) (node (lf 47830433718291) (lf 12819292335) (lf 141302345474257) (lf 98966515908636)) (node (lf 14966595735) (lf 128107132035271) (lf 1941739) (lf 15302418532)) (node (lf 2550431752) (lf 53331750395977) (lf 16980598971) (lf 2550431752)))) (node (node (node (lf 873787397950718084) (lf 12685025453) (lf 1728595) (lf 1153060609606779068)) (node (lf 918828892453732493) (lf 855785096552530086) (lf 139103322218653) (lf 3178845)) (node (lf 14429642887) (lf 112713432342661) (lf 128108474425509) (lf 14362001443)) (node (lf 15100813457) (lf 1679437) (lf 7449927727) (lf 123159664394326))) (node (node (lf 4764803079) (lf 11745419407) (lf 52232641372183) (lf 140204578824415)) (node (lf 114908697043081) (lf 12685107355) (lf 123710025195735) (lf 9664225296)) (node (lf 828750302635278472) (lf 56630687883271) (lf 60480052543526) (lf 117659824472116)) (node (lf 6778429477) (lf 14832738445) (lf 884816) (lf 15301697636))) (node (node (lf 1677795335) (lf 12550840499) (lf 6376087635) (lf 3195139)) (node (lf 945853788618670227) (lf 1135011022429847708) (lf 9371954918371161194702) (lf 13087473688)) (node (lf 121508719730843) (lf 8486466154191170060422) (lf 128108608659657) (lf 12214689846)) (node (lf 6912532487) (lf 14027448463) (lf 17181909224) (lf 16913465468))) (node (node (lf 110511187435657) (lf 846777897163571364) (lf 53332555702301) (lf 3244331)) (node (lf 47832446984211) (lf 1144019321196298414) (lf 1013431976714698912) (lf 109961632350236)) (node (lf 14966546575) (lf 128107132035209) (lf 1941613) (lf 1597547)) (node (lf 294920) (lf 6510223433) (lf 9372081034554964132026) (lf 294920)))) (node (node (node (lf 4630585349) (lf 11611185293) (lf 1794259) (lf 69827243663455)) (node (lf 113809185431687) (lf 855784546461073558) (lf 139103053652125) (lf 3309933)) (node (lf 1253401) (lf 15369609413) (lf 130307766132901) (lf 15436374118)) (node (lf 123705863905425) (lf 5436448781) (lf 110621361574202983892762670) (lf 15772336214))) (node (node (lf 9597689991) (lf 16040452239) (lf 51682885550102) (lf 1153061708313116862)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 140202833862871) (lf 123154966773776)) (node (lf 12550643867) (lf 118211393167559) (lf 131407277777095) (lf 12080472116)) (node (lf 88255274414894044026257412) (lf 5436465223) (lf 811091) (lf 139653278580836))) (node (node (lf 40133852209157) (lf 12550824083) (lf 16846135515) (lf 3293443)) (node (lf 15944596496389) (lf 4228309039) (lf 6510329948) (lf 125354526933016)) (node (lf 846764701413228684) (lf 43985364631620) (lf 128108541542600) (lf 139650191573046)) (node (lf 100617059360903) (lf 16040845519) (lf 2056315) (lf 100617059360903))) (node (node (lf 900803498022609030) (lf 103366442524836) (lf 12839366271999406604316) (lf 3227973)) (node (lf 100615582834835) (lf 680003) (lf 1153045214430625952) (lf 126454307012636)) (node (lf 14966841495) (lf 1044945627757707400) (lf 8389501005) (lf 16913031292)) (node (lf 1417379) (lf 123709085573321) (lf 8389607516) (lf 1417379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10e23eec32f0871 0xa623efc3350952 0x178431347e184aa 0x87410f815e8fc7) (w 0x1f9e2dd86268fcb 0x13140c4804d07c9 0x5a3f4c22f0466 0x2523f5c06f00ea)) (q (w 0x133c22340958766 0x1fbe197843e8fdb 0xa3f8c47509bd 0xa0a3f9c05700ba) (w 0x8fc05647f5839e 0x1fe62e7854c8fef 0x18e23fdc5930c49 0x16f414247fd8b92))) (q (q (w 0x12ec1ca47ff8c4e 0x170c21d4801898a 0x20162e4842c9007 0x92c14248078c26) (w 0x202e2f586129013 0x5a406c1070891 0x1132407c0fd0206 0x10ba408c4bd067e)) (q (w 0x20562e488138636 0x51240bc0e104d1 0x202a40cc25d04b6 0x1d143a3881b8c86) (w 0x140c29a481d8e86 0x2086355868c903f 0x175a411c1950261 0x134c22448258c86)))) (q (q (q (w 0xbcc14e4827883a 0x20ae17982989053 0x1b6436f855b0dcd 0x20be1a2844a905b) (w 0x188a418c4c10891 0x20d621c88338b76 0x185241bc3130855 0x95441548398bd6)) (q (w 0x20f61a3844c9077 0xb84313483f89a6 0x210e0c681809083 0x60a422c3130865) (w 0x15dc30c4847831a 0xc6439d484988da 0x19e434e86929097 0x20d2426c1fb070a))) (q (q (w 0x19ea1e4c3c9079a 0x10b21e6c1fb0cc6 0x1f9c21c467b883a 0x213e2e08512906b) (w 0x2032428c2cf0c2d 0x634098480d89a6 0x215624e842c90a7 0x215e245849b0729)) (q (w 0x21661bf83a70701 0x1dee393877b002d 0x83a42dc3470895 0x190c2ec485d85d6) (w 0x21862bb861a90bf 0x189a431c4c10899 0x174414d48658bce 0x21a62f6846a90cf))))) (q (q (q (q (w 0x7ea435c2490535 0x131c27e46798cf2 0x118427c486d832a 0x116c1d7839490df) (w 0x42c080801690e3 0x1c643b3880e90e7 0xa6c386480f820e 0x5a43ac1a90356)) (q (w 0x1e0c3af810901fe 0xd2c1a0878490ef 0x174c124828690f3 0x10bc1d7839508be) (w 0x3ac3c781cd085a 0x9a243dc2930e9a 0x21ec224487d8496 0x17fa43dc5dd083a))) (q (q (w 0x215c216487f88f2 0x2206269879490af 0x10ba441c1b704d9 0x116c1ca8885875e) (w 0x21ec216878f083a 0x13c1828353083a 0x180243dc5470a86 0x178443f48878af2)) (q (w 0x107c1da83949113 0xc64292842f0866 0x1cdc07088830f32 0x9c13e488b8f3e) (w 0x12641d482d70706 0xe5400b83130866 0x22362e8841f0842 0x964447c45f0ba5)))) (q (q (q (w 0xc6c1898017072a 0x2236446842f085a 0xa8c0f381fd040e 0x1e7c0d481471116) (w 0x126c42248918bba 0x215c20f83951127 0x224644886f9112b 0xc4c1c183a90865)) (q (w 0x10841ca87eb112f 0x190432647eb883e 0x116c244845f1133 0x10bc2168313072a) (w 0x1e623f5c3050fd6 0x1dc098489b9106 0x227e1708282913b 0x17fa450c6430f4a))) (q (q (w 0x117c25048a388da 0x10bc21688570642 0x229e20e8448914b 0x21c621788710859) (w 0x44400b88a51131 0x22a620e8305088a 0x22ae20e88710891 0x2034456c5c90c81)) (q (w 0x17842ff48af89a6 0x107445288729163 0x1b4415186d290e7 0xa94153872e914b) (w 0x18142e948a5914a 0x22ac080842d04c2 0x81c10488b3883a 0x128c42048b583ce)))))) (q (q (q (q (q (w 0xa0c07585bd0892 0x1b7a45bc2e10512 0x22e62bb85790a4e 0x135a45dc1b704cd) (w 0x6041ec88bd88ca 0xd0444a48bf8312 0x174c302842c9183 0x6a41a087ea9187)) (q (w 0x14a23f5c5490a86 0x107c1ca48c58632 0x232644186de918f 0x232e18984990865) (w 0x7f410388951119 0xa04154488d83ce 0x190c44f86ea919b 0x231445d86de919f))) (q (q (w 0x1baa44bc897004e 0x17fa468c4ab0c82 0x11e444b88d38b7a 0x225e36888cb0dd2) (w 0x17740d482a31119 0x2356210842e911b 0xc141898897002e 0x1ba244bc04f0352)) (q (w 0x177c2f688d790fe 0x190416c828291b3 0x1ba445886eb11b7 0x21c4216846d0912) (w 0x107c2e982490dca 0x23642e9828d0da6 0x223444b8395083e 0xd042ee88950d9a)))) (q (q (q (w 0x150c02781cd060a 0x225e37285470a92 0x1b4c46784a10859 0x13642e98249051a) (w 0x2342467c147039a 0x2346141843905b2 0x10e245cc1af1171 0x190437588d98956)) (q (w 0x92c46848dd851e 0x233c20b88dd0da6 0x175c2ee81cd0652 0x23460d7826c919f) (w 0x12ac46ec3f709c5 0x190c470c6eb11bf 0x235c2eb86d911c7 0xe3c1ec88cf0bbe))) (q (q (w 0x13c182843506a6 0x107422f842c919f 0x174c14682a891af 0xd2c20e839511ae) (w 0x152418288cf0db6 0x177444b86e50a8e 0x21c2467c6d10a86 0x239620e83870dca)) (q (w 0x239422482930551 0x233c1c38353083a 0x177444b804f060a 0xfdc27248cf8a86) (w 0x239e2ef85fe91cb 0x22e42db48e98dd2 0x23a245cc3f703e2 0x1724216846d093a))))) (q (q (q (q (w 0x7c2474c8cf0d9a 0x107442b48eb835e 0x23b6027830506a6 0x150c477c2a90bb9) (w 0x23ce185835e91e3 0x174c375841711b1 0x23c4147828d0c82 0x17742a385490652)) (q (w 0x1b6c1ec88e90a86 0x233c36688ed0696 0x10aa467c6e5112e 0x22e437448e988da) (w 0x175c36c81cd0c86 0xd4c20e88b69173 0x22de02781cd060a 0x23d644f85bd1081))) (q (q (w 0xd2c45b48f78956 0x22e437588f70db6 0x17744678263114a 0x225c2a38543039a) (w 0x22de2f58638912f 0x196245cc0670d59 0xc33b88cf8d4e 0x14a4110858e91f3)) (q (w 0xb3410748fb8a4a 0x233c34748fd858e 0x23fe2bb85fc919f 0x23ea480c5cb0c81) (w 0x92c1334903864a 0x241e353868e920b 0x1442467c8cf0709 0x95413d49098b72)))) (q (q (q (w 0x24362c385249217 0xa0a487c5870a4d 0xb4410749118496 0x6dc28942c98592) (w 0x60c15d82f69227 0x198c33049158312 0x198e12c80d68cc3 0x9e4174821d041d)) (q (w 0x245e12a87e104f6 0x7c248cc25b0ba5 0x96c107491b836e 0x247e1708910923b) (w 0x1d4a490c5ed0ba5 0x150c2eb49238af2 0x249e11681e6924b 0x10fa494c5f3041d))) (q (q (w 0x16042fe492b81ea 0x24be2bc85fc925b 0x138a498c0eb0249 0x1964001493387fa) (w 0x1a40fa46598cb6 0x24d609f81848cb7 0x49249bc5790f11 0xbc0e3493980c6)) (q (w 0x24f603483629277 0x6a40f0891d0531 0x24fe12a8276923b 0x1a44a0c3f706c9) (w 0x23e647c81fa9287 0x7ba485c2a31215 0x251632d86bb00c6 0x7ea4a3c3f706bd))))))) (q (q (q (q (q (q (w 0xb6432046778cee 0x252e2dc850e9293 0x83a347c68f0709 0x19024a6c2cb058a) (w 0x190c3df494f8946 0x50423549518f7a 0x25562f884cd12a7 0x1f24abc89f0e99)) (q (w 0x87413c407d804e 0x34e069826092b3 0x256e1fb83fd0d75 0x24fa4aec08502cd) (w 0xa8c3f0493f8546 0x25862c4852692bf 0xa4b1c5bd0c4d 0x10f2329c6550ca6))) (q (q (w 0x3ac21f465581ea 0x24a62ba892892cb 0x17fc26f85df129d 0x259e0a08394929f) (w 0x249a4b4c5eb0c75 0x17c09349278352 0x25b6125828692d7 0x73439b891f0e9d)) (q (w 0x11b4216496f8956 0x984106839492e3 0x10b41d780cf0912 0x1074224842f1186) (w 0x151c0d483050696 0x25be251896f12e7 0x196c43c88910f09 0x13c0e683050f3e)))) (q (q (q (w 0x229c43cc5470a86 0x22462a185dd0526 0x25ba4bac65b0f09 0x25be25184ab1122) (w 0xca446c84171185 0xf6446e887a92ef 0x25bc2a389771122 0x17741468897124a)) (q (w 0x20dc1ca487b8a86 0x22462e985ed0c0a 0x15d444848c7918e 0x21e446c84170ba6) (w 0xa3443d83450682 0x150c19483050bba 0x23c444b89250a8e 0xd1446e879490f3))) (q (q (w 0x21ee194892b0f4a 0x25cc3d280f5050d 0x1d7c125887b0946 0x21e43218747039a) (w 0x231a43dc897124a 0xd042ee828d1196 0x1f5443d865b0f2a 0x150c0e6830510f2)) (q (w 0x249432188970a8e 0x21ee1a0888c90f3 0x7343ea865b0f2a 0x13c32185470a86) (w 0xc1443d488d860a 0x21ee2a38543009e 0x10b41d784890729 0xc141a9841d085e))))) (q (q (q (q (w 0x170c46f89569123 0xa8c194897511b2 0x22441a581cd0bba 0x2234027854310f6) (w 0x223644b892510f2 0x79c463c2a30bb9 0x6a444682091197 0x21e643c8543009e)) (q (w 0x223621e85c3050d 0x10b40ad8157030d 0xc141a983d90b92 0xc942944957809e) (w 0x190432685d692df 0x15242a182d712ae 0x81c0fe84d910f2 0xd4c1ec8235046e))) (q (q (w 0x13c104887b060a 0x22662e5889892af 0xb5a4b9c5c30879 0x255c1a5841d10ae) (w 0x81c0fe8879060a 0x22a422448578412 0xd2c2eb841d10e2 0x21e42a4854309b2)) (q (w 0x8d418281a9009e 0xbc00b48a98412 0x10cc2e8842104fa 0xc140d4804f085a) (w 0x56405f495790ae 0x6bc03e89450186 0x12842eb889904fa 0x15242a181cd12ae)))) (q (q (q (w 0x8dc26c8879112e 0xe1c42b822d046a 0xd4c1ec83d1071e 0x82443d83051152) (w 0x1a4092407d809e 0x6a403e88ca82b3 0xb5a03ec543009e 0x190242bc2250572)) (q (w 0x22541a9489985e6 0x58a44ac04f060a 0x73448f48a9827a 0x251626c864c9197) (w 0x13924abc8d304d1 0x924134497788f2 0x25e620f85f10ba6 0x11e4469c8d3102d))) (q (q (w 0x22541a288ec92f7 0x23b607a888c912b 0xa1a478c07d11e1 0xc94219497d81d6) (w 0xd0432d879292ff 0x260643c8897039a 0x220c3de88d11189 0x22541a9870701c2)) (q (w 0x150c02783051302 0x21e43e888970a8e 0x260e07081269303 0x22544c2c0690e0e) (w 0x26041a2834b0f26 0x260644b88790fa2 0x21c24c3c069024d 0xa3422485d30aea)))))) (q (q (q (q (q (w 0xd2c20e85dd0526 0x23c42a38543060a 0x18b423184d69313 0x228c216446387b2) (w 0x26042ef85c909af 0x136444c864c9317 0xf6443c85491316 0x9742e9498d91e2)) (q (w 0x12ac26f498f8842 0x264e09e80d69323 0x7344c6865b0e69 0x26361a0807d112e) (w 0x24924cac2ed0c81 0x128c26f498d931a 0x266623c88e4932f 0x2634182898906a5))) (q (q (w 0x253c3a34989809e 0x1bbc23c84df0956 0x152439b8741112a 0xa3c1a2898d00fa) (w 0x150c4c485dd11e2 0x1e0446787f29337 0xe544bc87d30e56 0xf9c25483830626)) (q (w 0x14c0778459073e 0x5340a884e509be 0x222c44481270246 0x151c18280e108f2) (w 0x263444b834500fa 0x5364cd85431312 0x54646c894f0e11 0x5441cfc46d0865)))) (q (q (q (w 0x174c00b84170636 0x5344c586f9131e 0xc1419481a9112a 0xa341a285490a8e) (w 0x13c4c688f1051e 0x266c2a189890bba 0x23644a787d4829b 0x5c20b831b073e)) (q (w 0x15d43cf898f0ba6 0xc1419481a9029a 0xd1402785490a8e 0x1774478828f051a) (w 0x1d120a6c5431312 0x21e403e814d1302 0x1cdc1a588b280fb 0x190c103874711ee))) (q (q (w 0xa9c3a2874103ce 0x17742eb82a5114a 0x13c18281a9039a 0x1f408f85470a86) (w 0x30c046840c829b 0x2f20a8c1990176 0x19c0fa472b80e2 0x21e615285dc8fe7)) (q (w 0x225e03e888b8a86 0x30c05d83ad0819 0xd2c45a85d69167 0x150c02783050352) (w 0x534131807d0a8e 0x64c06148b5912e 0x14c03386b5119f 0x23c647b874d03ea))))) (q (q (q (q (w 0x1d3c12588a10bad 0x8b41ee83d111e2 0x150c0d481cd03ce 0xd4c44b814d00fa) (w 0x22860278305116a 0x1b2a478c42110a9 0x7d40298067119e 0x190c3ca81e7045a)) (q (w 0x225c03e81a9039a 0xc141a983dd07a2 0x22d445085d7009e 0x5040b148a18a86) (w 0x233e11a87ea916b 0x22842eb81e70412 0x13642a1804f0352 0x1d72450c89700fa))) (q (q (w 0x54436448cb9196 0x8dc0fa805300ce 0xd2c3c9892703ce 0x13c0d481cd068a) (w 0x225c450807d09b2 0xc143e888c082a3 0x14c06186c89183 0xd4c0fa87f307a2)) (q (w 0x79c11b88c10f26 0xc140d481cd124e 0x22840a88897009e 0x22b20a8c07d031a) (w 0x12840f3842d046a 0xd4c1c3838f07b2 0x136402783050352 0x22b446781e6915b)))) (q (q (q (w 0x13642a4804f0352 0x232c0a887db0fa2 0x1f40a688971142 0x177409588aa915b) (w 0x1f4418288ad0696 0x22b62a1807d1142 0x1fcc02988b30d91 0x249c0f3823703ea)) (q (w 0x7341a2834b0f26 0x228426c804f0352 0x174a459c8ad112e 0x1334069814501aa) (w 0x3ac0c4818108c6 0x81c11b8235111a 0xca40d481cd03ce 0x22cc3d1875d009e))) (q (q (w 0x232c3ed8151115a 0x53413184d90a8e 0x150c2eb88971142 0x5360c6813281a7) (w 0x22aa0a8c5790bf5 0x2512231c3050696 0x174a446c0d30bf2 0x1a6a15fc2c1057e)) (q (w 0x1caa160c3851042 0xadc16a4821810a 0x79c1758640856f 0xb560d482070be6) (w 0x2b2175c5f31329 0x11b44a74897846e 0x8d432085c9085a 0x6a42ee82a503ce)))))))) (q (q (q (q (q (q (q (w 0x1f42a48543009e 0x1faa450c0d3111a 0x6a415281e70412 0xd4c446863509b2) (w 0x13c18288a107b2 0x18d62a185dd00fa 0x118c43888730c81 0xa940f38209046a)) (q (w 0xc140d485dd083a 0x13642a48543009e 0xd2c03e80d30bf2 0x177203ec88d0c6a) (w 0x87416b40d3854e 0x18d62cd862288c7 0x1f62a1807d0bad 0x259a3f5c2a30bb1))) (q (q (w 0x20040c4818507ba 0x196c3ca4871860a 0x71a446c1cd10e7 0x149429480270b16) (w 0x228620283150706 0x2234450831911f5 0x6a40e6891b0f7e 0x98c3ea85470a86)) (q (w 0x249403e87b30c92 0x228626088a6911b 0x14a4455c3b10a4d 0x92c13381af115b) (w 0x22ce2ee82a50ebe 0x163c47d893b0a4d 0x246c3df88b31183 0x177415281e703fa)))) (q (q (q (w 0x1f5402781a9039a 0x223437582630c92 0x1f43d985470a86 0xc2c219488d924a) (w 0x232e24887089167 0x12441ec83d109ed 0x73443d8872919f 0x150c06986eb0faa)) (q (w 0x16c2439c88d0e8e 0x1d41c1488d8aee 0x14a429281c70756 0x22bc1a94927862a) (w 0x1e9c4608387124e 0x6a40e687391236 0x34c3d6804f060a 0x222c0f381fd046a))) (q (q (w 0x151c2a1804f0352 0x191c03e86430a92 0x1e1a445c92510e6 0x7341a088af8cb6) (w 0x21cc323888b0dba 0xd4a460c07d124a 0x162c2248525062a 0x83c2e485f1072a)) (q (w 0xc140d482d50c82 0x15242a38543009e 0x249443986470f5a 0xb560f088c100fa) (w 0x162c0e380270705 0xc5429485250756 0x6a41a984cd072a 0x151c2a1804f060a))))) (q (q (q (q (w 0x1e9c16a88c10f5a 0x191c0e687391236 0x3ac03e892510e6 0x177414685d2924f) (w 0xb5431689270886 0x1e9c07585470a86 0x191c0e687391236 0xbcc03e892510e6)) (q (w 0xa8c41d42d590e6 0xb5643980eb05aa 0x1eb407088950df5 0x222c36e812300fa) (w 0x1f449288730c8e 0xd4a16ac2d51182 0x231c39c444390f6 0x21cc323854305aa))) (q (q (w 0x23ba16ac07d124a 0x222c2a1854784c6 0xc1422142d585aa 0x1ce446087ad009e) (w 0x2494439864705aa 0x107421742d580fa 0xb541a288ae8887 0x191c0e6888b0dba)) (q (w 0xb5603e892510e6 0x18b615281050531 0x14d241dc5c10a21 0x21ee21e88738b7e) (w 0x61a445c3fb06c9 0x164c31148958156 0x1554282854e915f 0x24962d1820e9183)))) (q (q (q (w 0x9e2493c4bd088d 0x1094225493b84aa 0x1074225494f8226 0x25e6089877a92cf) (w 0x1aea4c0c41f0289 0x18f24c4c06900c6 0x140c29b498b898e 0x26562ad85dc931b)) (q (w 0x266e026804f0535 0x59a4cec3db0b55 0x16fc29c499f843e 0x268e282854c9343) (w 0x7aa4d2c5590bb9 0x17444338299046a 0x26a60ea853a934f 0x164c4c649ab8b26))) (q (q (w 0x4e4013827a935b 0x26c62dc8534935f 0x188a4d9c40509fd 0x1d0440049b58bc2) (w 0x130427e48018e66 0x26e603a8138936f 0xa6a4ddc3290aa5 0x10ba4dec44b0a86)) (q (w 0xa421949bf8052 0x270e2aa85dc9383 0x9ec13c82b308c5 0x19c1fd836688c7) (w 0x271e0508240938b 0x10f24e4c1e1052d 0x4fc16149cb9342 0x2736247861a8587)))))) (q (q (q (q (q (w 0x79a4e7c13f02c5 0xa5611a82950096 0x6224e8c0450a9d 0x164c4da49d38946) (w 0x275e185836693ab 0x17ea330c6610005 0x12fc22649d98bc2 0x2776033836693b7)) (q (w 0x6224efc1e50535 0xbc442e49e18142 0x278e10382d690bb 0xa5a4f2c1c504f5) (w 0xbc431d89e78472 0x8d414d49e98bd6 0x18a24f5c2550fc2 0x164c2da49ed8b26))) (q (q (w 0xe024f8c3fb13df 0x256413d49f38692 0x27d625f844892b3 0x27de0e682d90539) (w 0x4e24fcc5930b61 0xb6414b49fb89e2 0xa7411b818893fb 0xfec2db49ff85de)) (q (w 0x1f8642e87e09403 0x14e2501c02b02cd 0x1862502c32f0a06 0x8541214a078bbe) (w 0x245e4f589169413 0x23f2505c0a307c9 0x722506c25513d2 0x283e13d842f0632)))) (q (q (q (w 0x1ab2508c04b052d 0x123c2164a1387f6 0x285e2a987c4942b 0x4ca50cc5910aa5) (w 0x14743094a1b820a 0xe14483867e943b 0x954082882a920f 0x83c176863c943f)) (q (w 0x87c0e44a219252 0xf8c3fb4a238056 0x25601680948fef 0xa5244bc047112d) (w 0x69c51142958352 0x7a60d481e89447 0x17da130c1ab04c1 0xc141ac45f78aea))) (q (q (w 0x16a62b885a886b3 0x141a1aac30506a9 0xc141a945078612 0xc9e181832686a7) (w 0x7aa0f3c1a903cd 0xc141ab41eb8352 0x16ae2b885aa86af 0x163a2c6c56f0b19)) (q (w 0x69c0e4458f8ade 0x71e0d381c68393 0x215a0e5c1a70395 0xa8450f46098c12) (w 0x26762b8899c90af 0x7722c2c5670b09 0xbec18841dd834a 0xce617e83388623))))) (q (q (q (q (w 0xcea19ec2fd0679 0xbec187433b85fa 0x167e2b4859e861f 0x20fa0dfc1a3037d) (w 0x1cb443b483f822e 0x24ee151893a90ef 0x176a410c1991041 0x6444384a1f8c92)) (q (w 0xf2625883c890e3 0xa3f4c2310fd1 0x195c001465f8cbe 0xe32e80028caf) (w 0xe120fdc67503f5 0x1a341c2465d8d16 0x1a2e34883848ceb 0xe12346c6930709))) (q (q (w 0x1aa432e43858d2a 0x195e35586568cbb 0x19d20fdc6ab03f5 0x1a9c33f46758d56) (w 0x1a1e35386868cff 0x1a2a001c6a30005 0x1a74332468b8d46 0x1a0634e86808ccb)) (q (w 0x1a3232fc69d0cbd 0xe3400b468d8d3a 0xc1e1838016871b 0x5a181c303002d) (w 0xbe400b46918eee 0xc16182801685f3 0x5a184c309002d 0x1d8c00b46938ede)))) (q (q (q (w 0x1a763bf80168d2b 0x5a351c783002d 0x1d2c00b46a78ece 0x1aae3b980168d53) (w 0x5a36bc6d7002d 0x1ccc00b474b8ed6 0x1ae635c80168e67 0xe5200bc6f5002d)) (q (w 0x1c441ca4015802a 0x2e00583948deb 0x1bd2008c0110729 0x6b428343958e46) (w 0x1a4639086908a0f 0xc2217cc70f05f1 0x1c743494309835a 0x1a5638a86948d27))) (q (q (w 0x1a8a34ec7290d39 0x1c6435346a38e5a 0x1aa638686a88d4f 0x1b5a355c71f0d55) (w 0x1c6c3a546d78d9e 0x1c4638587328deb 0x5a358c6b10d71 0x247414e40178dda)) (q (w 0x18042bb852a8d73 0x10cc217846d0b9a 0x6dc42782668e67 0x108418d83068e97) (w 0x1d8e247842d0866 0x1d9e127824d11f1 0x1dae1368269036a 0x9ec4ac80270391))))))) (q (q (q (q (q (q (w 0x4400a877a8edf 0x24ba3b9c7cd0016 0x6dc3bbc5791212 0x42407f83028eff) (w 0x42407f877a8f07 0x20ee41d8266909f 0x1634484c2250c2d 0x28961d885c9123b)) (q (w 0x123c403842d0866 0x256416b8278944f 0x2802514c5cb0be6 0xcbc39e4a018af2) (w 0xcc432c4a2b8e6a 0x28b621d843f0836 0xdfa517c5930e79 0x3fc0848783060a))) (q (q (w 0x247648e86129463 0x10b4519c4210605 0xec448e4a358866 0x18c0fb4a378856) (w 0x28ee18584309473 0x1e4251ec0eb0895 0x28fe19483451286 0x2906117823b0175)) (q (w 0x19740dc867d061d 0xfdc1f685110a1e 0x16dc2dc85e308ea 0x290e2bc892f0c02) (w 0x23e2522c2210b19 0x18f247cc1d103ae 0x8840e44a478bd6 0x185c2e582789493)))) (q (q (q (w 0x293612b82789497 0x14da527c0ed0cb1 0x2946281859303aa 0xe12432c4a710c9) (w 0xe12529c3ed07e6 0x138c2db84ad0af6 0x16ba52ac86514a6 0x17242254a578af6)) (q (w 0x296e06f812694b3 0x16da52ec1d51319 0xb0a424c4e51092 0x128c31c4a5f84ae) (w 0x18842714a618b22 0x15a42d84a638b6a 0x68c0f84a658ace 0x44406b41a3834a))) (q (q (w 0x4f412c81a5884a 0x1a3434f858494cf 0x17402b86608b0b 0x94407682848d3f) (w 0x74c0e783cd0cc2 0x7dc0fa81b90366 0x3b4129828494d3 0x29ac34f8a6894d7)) (q (w 0x29a625384de8d3f 0x2182536c4d3148d 0x218627285b708da 0x9f2537c4c90ee5) (w 0x14c0fb4a71835e 0x185a53ac1af14e7 0x2740c44a778bde 0x29c653881f694f3))))) (q (q (q (q (w 0x19a252ac69f14a9 0x11c453440038006 0x29ee1d980988cd3 0x111a53ec02f064d) (w 0x75429c4a7f89a6 0x2a0e1a1837a9503 0x1884542c97109bd 0xb941e6857d0b62)) (q (w 0x10743e5872505ce 0x19a434f8a5285cf 0x1de43e587250c43 0x1f2c3348a5305ce) (w 0x28fc22342e78ef2 0x1f1420e84e30946 0xb9e17385b50b26 0x215438247258f76))) (q (q (w 0x1c963ec8725083a 0x1fb2543c3b50c2d 0x126441b4a89867e 0x2a36244842c9517) (w 0x10745448a8b0ee6 0x1e441fb8848951f 0x1c9639285eb151e 0x28fc22384a31509)) (q (w 0x28fe20e87cd0a0e 0x253c225811b0ef5 0x17b440a8773067e 0x1e445458a3f0ba6) (w 0x1d6c12a841d07ee 0x132c3b94a858e4a 0x2a4e2248a9189a2 0x1364542864f10c1)))) (q (q (q (w 0x1a453848618f42 0x9544308a8f0f22 0x1c963d087250eb6 0x14d2430c0d90cbd) (w 0x2a162818a718b26 0x2a5619483450f8a 0xd9c0fb850d0b6d 0x2a660348a9787ee)) (q (w 0x174c08d88150ef5 0x95451f894f0896 0x1f6454a82e70eb6 0x2a643c8841d151e) (w 0xb3c3d087050f76 0x74c14342e78e4a 0x2c00886a28e4b 0x1cc06248158faa))) (q (q (w 0x3c4527494f810a 0x10744b884e4947f 0x20f608b883c949f 0x1df4547c5790a1d) (w 0x2a5617d83010eda 0x159c2b685fd0f9d 0x2a762f0892e9537 0x113242dc11710b5)) (q (w 0x17942ff4a9f89a2 0x2a8e18d83829543 0x1dca552c46d0cf5 0x46c4bc4aa78936) (w 0x1f5c44387ba92f3 0xb9e3d08aa505ce 0x9fc13e82550559 0x2aae08c844a9553)))))) (q (q (q (q (q (w 0x1a0a556c345088d 0xbec011830f0cc2 0x271e17789c68047 0x229a557c2f3148d) (w 0x15ac2884ab18232 0xe00180e88ad7 0x1f6a074c399061d 0x140c2874ab389a6)) (q (w 0x2ade1f4868e956b 0x14561d083a50a29 0x196434c80d90901 0xa7a55cc68f0d16) (w 0x15a43114abb8232 0x164452e4abd8ada 0x2b0620e8430957f 0xd92561c5770c25))) (q (q (w 0xf0c3114ac580d2 0x15aa1e1c4ad09c6 0x160c2fe456b8ace 0x2b264a585fc958f) (w 0xc0a565c0c90005 0x443494acd805e 0x18f2567c00b002a 0x1740fb4ad18ca2)) (q (w 0x10744174ad38372 0x2ac62698ab095ab 0x1132566c1a71599 0x189256bc3290946) (w 0xebc2504ad98bd2 0x45c3494adb885e 0x2b7e00a830495bb 0xe02570c6870d1d)))) (q (q (q (w 0x443534ae387ce 0x2b963cf80150016 0x283a573c5c70c81 0x283e409825912b2) (w 0x2ba61a3811b0895 0x2bae194841d089d 0x2ab2576c4990ee5 0xcfc2234aad883a)) (q (w 0x2bc62c8862295df 0x2932579c6890671 0xc9a57ac5f70572 0x2bde216842f075e) (w 0xc2c1b14af9800e 0x2bf623684de95f7 0xc9a57fc47909bd 0x10bc1d78b018016))) (q (q (w 0x129c3464b03885a 0x129c3474b05895a 0x5440a44a7895a 0x140c54048158faa) (w 0x174c46b8b02960f 0x111c2af853d0696 0x9543c7841d0bba 0x190c41c48d78546)) (q (w 0x1a446b874c9613 0x1074498844891af 0x734498829a9617 0x9541518b0d83ea) (w 0x2c2a588c74d161f 0x10ba46bc2e711ae 0x26f408d890b159a 0x10742ee8af90abe))))) (q (q (q (q (w 0x1a43a682a304aa 0x2c4c46e8b109627 0x235e17388d70946 0x1d843c68a430f25) (w 0xd2c583878a9623 0xca40268b111122 0x1e243c784470892 0x2c0a448c41d00d2)) (q (w 0x1a43c784cb09a2 0x2c2c448c891083a 0x293c3108aca960f 0x2b4c3b0878d0e26) (w 0x7d40e98125024e 0x1e24583888105c2 0x16da310c89104c6 0x2c1c46b47138af2))) (q (q (w 0x224625184e29103 0x18844408a4f87ee 0xf6c320462191ae 0x235e1e8840c9103) (w 0x2c1e0bd816d0179 0x15c42ba86390fa9 0x2c462e5827a9617 0x2c4e22785cd0a9d)) (q (w 0x45c58ac3510895 0xcfc1a38ade962f 0x2c66008830295bf 0x204a58dca530b69) (w 0xc5c1c14b1d883a 0x290c3494b1f880e 0x44417c86910d3a 0x1802348c8a7163a)))) (q (q (q (w 0x11e43004b218b02 0x1a42592c5791647 0x13442234b278c86 0xc4c56f4b29867e) (w 0x10bc453844b08ca 0x107412c811101ae 0x216c3544b2b963a 0x1d6420e8b1d1656)) (q (w 0x1b41c04b2d8e1a 0xc4c1ca8302965f 0x112c2658111085e 0x10745948b1d088e) (w 0xc1424583949663 0x1c0c5954b33802e 0x2cca59ac01314ce 0x2cc4217867b0626))) (q (q (w 0x2cd420e8b29163a 0x1ffe17087fe9663 0x128c07581110d46 0x1a72599c4470896) (w 0x128259ac6a31112 0x19ec45384650716 0x96408880d71656 0x2c7426c8b350026)) (q (w 0x107442d8b31028e 0x6ac49083948717 0x230a598c309060a 0x4c12c8b2b0ae6) (w 0x2ccc1c58a8b1662 0x107458e8b2910b6 0x152c11c81e69657 0x1cc58f4b338a9e))))))))) (q (q (q (q (q (q (q (q (w 0xe0442c8410963f 0x2cd41e98380966b 0x141e2b98506966b 0x2cde1c0802906f1) (w 0x2cac42d84d3164d 0xa8c593c41d165a 0xc12595c2e70c42 0x4642258875141e)) (q (w 0x10745958b2710b6 0x2cae31082e7163a 0x7d259cc1d50511 0xa045934b3b83aa) (w 0x2c9e31082e71656 0x2c24217856f1631 0x12240d5825904de 0x17ac545891d0ba6))) (q (q (w 0x175c2ac85070bb6 0x134c41f869084df 0x10741b5842e8d23 0x2a24137869086d7) (w 0x16a2137c41d163a 0x2a1c5844691847a 0xc5c203837a907f 0x2c9c137431780e6)) (q (w 0x1fea137c62105ce 0xe2c3104a878bc2 0xa8c596438b84de 0x18841738b270bb6) (w 0x111c0888b309633 0x216c5948a8b114e 0xdac51e485b883a 0x128c26588150ffe)))) (q (q (q (w 0x2a2c58e8b2910b6 0x9bc1c58b19083a 0xb9c3108b270bae 0xe2e22f85f684df) (w 0x59a310c425060d 0xbd431d485b811a 0xa8c506893a947b 0x1e6454c87849633)) (q (w 0x2722595c26f164f 0x253413c4b2d85de 0x1e743b28a42967b 0x2cfe13787990f46) (w 0x2c625a0c64d0bb5 0x2b342194b198c86 0x9e421081150c1e 0x954461890b122e))) (q (q (w 0x26325a1c2a30bb6 0x2d0a5a2c29b039a 0x1c6459585590a0e 0x177413782e70f3e) (w 0x9bc3a782a3167e 0x20941734b4385ce 0xb8452a4b47967e 0x1d9438b8b470f4a)) (q (w 0x2d0c13787990f3a 0x14e434f8af294ab 0x25a416c81f500ae 0x190c52e85910b2a) (w 0x1e9234fc1d50a06 0x15643cd869f14a2 0xd6c5a18b3f14aa 0x1d9438b82e71656))))) (q (q (q (q (w 0xb9e13787990f3a 0x111a34fc3d50b55 0xc9a1b5c41d06d6 0xf419c47178762) (w 0xb7c0ec828294ab 0x28fc0ed828695e7 0x2cae33c86770cbe 0x111a59fc3a70ee5)) (q (w 0x4443494b438992 0xb5616a854c968f 0xd525a4c61d0a96 0x2d3629f8b4b87b6) (w 0x1341ec844506a5 0x2d3e18c81c8888b 0x13f25a8c3f909c5 0x16ba5a9c4c507fe))) (q (q (w 0x191c2ed4b558b26 0x2d662bc85b096af 0x10ca5adc4f10865 0x147448e4b5d891e) (w 0x2d862e8842e96bf 0x18e25b1c9af0052 0x41c4184b65969a 0x274602189d096cf)) (q (w 0x2da614d80430269 0x16da5b5c0710271 0x1bc1834b6d87fa 0x2dc61fe84e496df) (w 0x112c22483d906a9 0x4da5bac42516e7 0x2dde03581930206 0xcb62ca832d0a69)))) (q (q (q (w 0x2de601785210391 0x2dee09980410271 0x7225a7c31b169d 0x18625bec27b12b2) (w 0x107c2184b7f8b12 0x26864d087dc9703 0x1f62a5807d0a99 0x14925c1c071025d)) (q (w 0x2ea5c2c5550a0a 0x2e1e0f380a1045a 0x10ca4f3c23d13cd 0x7944604b4f969e) (w 0x954508895e9713 0x2e2e02581ea9423 0x1f25c6c1cd0539 0xf3a5c7c5550a0a))) (q (q (w 0xf262cc832b0792 0xde21e7c503151d 0xc642154a8f868a 0x2e4e5a7827a9723) (w 0x14425cac11b12cd 0x5d40b04b978a06 0x129426f4b9982de 0x23925cec46f1737)) (q (w 0x14142e94b9f88ea 0x9e412c8acc9743 0x3840914ba384fe 0x1184233842c974b) (w 0xbec17e894688cf 0xbfc12585c4928f 0x6225d3c5e10602 0x10ca5d4c63f047e)))))) (q (q (q (q (q (w 0xc643b04bab8636 0x2ebe0cb84f6975b 0x2ec62d083410a95 0x18fa5d9c41d1019) (w 0x2c17c4bb58986 0xf5c0c442f9802a 0x244a5dcc4fd176f 0x71a5ddc30105f6)) (q (w 0x16842a94bbd8442 0xc0417e8a80977f 0x2f0e18c842e9783 0x18625e2c4c70c7d) (w 0xbf446c4bc7893a 0x244c3984bc985fe 0x2f3615382789797 0x112a5e7c55b0bad))) (q (q (w 0x19ea5e8c44907b2 0x64c44e4bd38932 0x2f5624e867a913b 0x1e025ebc643148d) (w 0x15642eb4bd99792 0x2f765e4876897b7 0x10b25efc24b102d 0x2b6c2164885910a)) (q (w 0x2f865e0877095b7 0x21625f1c4cf0891 0x14d25f2c3450ab2 0x17844204be78b22) (w 0x2fae20e8b6697d3 0x1fec3b889c31529 0x22c25f6c77d0bc2 0xb843124bef88da)))) (q (q (q (w 0x2fce2aa85d697e3 0x11025fac5551529 0x2fa43be4bf781ea 0xbfc17e8bf697f3) (w 0x2fee260876497ef 0x175a5fec48d0865 0x124433d4bff8c8e 0x300e0cb84fc9803)) (q (w 0x1122602c41d088d 0x1132603c447009a 0x301a604c117069a 0x29c43c04c0b883a) (w 0xb843fd4a718c86 0xc0417e8a70981b 0x303e5e0874894e3 0x152c0f183df0b55))) (q (q (w 0x108c0084c118a9e 0x2164225844d07a6 0x2166021804b0702 0x12c4ed8c110899) (w 0x143a608c3510a9e 0x304e2bc830105f6 0x71a60ac05306c5 0x30662948c178b16)) (q (w 0x1d82609cc130ed9 0x306e2ac8947928e 0x1b5260ec69f0701 0xbec17e82a7127a) (w 0x30860c884f8983f 0x1e02611c5e11819 0x131427a4c258b26 0x2d7428e85d6984f))))) (q (q (q (q (w 0x1a4431e4c29900e 0x156c54a4c2b8c72 0x2f865f08748985b 0x2fa2617c3190a49) (w 0x183c13c4c318956 0x30ce21784330ba2 0x1dc261ac41d1515 0x17246034c378a72)) (q (w 0x30ee260883c9873 0x13da232c46510dd 0xc64219486f880a 0x30fe210842c987b) (w 0xbe63ba801105f1 0x2f0a620c2270b1d 0x131427b4c438842 0xf4c1ea863e988b))) (q (q (w 0x312620e8926988f 0x10ac625c5c90c25 0x2fb2626c3a70756 0xb845d38731054e) (w 0x191c32487810efa 0x13fa5f6c48d09ea 0x128c5fc4c4f832a 0xa9c5ab878117da)) (q (w 0x2fb62468c4f0c92 0x19243c08ba70ef9 0x1cc46278ba78c8e 0x1b525f6c48d17da) (w 0x128c5fd8bed17ee 0x12540c884f697ef 0x2a9407a876497f3 0x15340e688b10512)))) (q (q (q (w 0x16443b685050aaa 0x1fec312892f0ee2 0x1e043be82e10bc2 0x2fb436a86470c92) (w 0x13d25f6c7490ef2 0x1d245fb8bed091a 0x307c3b04bed8ef2 0x2f2c5e087710ab2)) (q (w 0x2f043b885550eda 0x1de43a4830105f6 0xa125e0c7790bb6 0x2fde1258bcb85c2) (w 0x1de45e0cbc10bad 0x31462638c0297f7 0x163a629c3fb0b69 0x2a1c3be4c55844a))) (q (q (w 0x23ec60f8bac98af 0x177454a87750a0a 0xb8462b877117ea 0x191c3c08ba70e62) (w 0x2fec324874917da 0x108c6034ba78ef2 0x2fb620f842c975b 0x19c1b04bf58906)) (q (w 0x100c3b086b717f7 0xbf45fa82f907fe 0x307e5d383e705f6 0x2fea626c3a91899) (w 0x1d841f382fb05fa 0x307c20486b7080a 0xa9c2ed4ba7974e 0x29c6538877097f7))))))) (q (q (q (q (q (q (w 0x2d3a5eecba717b9 0x2e1447d8221076a 0x14143ba8319118a 0x2f743c08643152a) (w 0x30b460787711782 0x2f743c08bc10c86 0x2e9c4a3876897bb 0x23925eecbdd128f)) (q (w 0x1d943b08c0f954a 0x307e5d3876917ba 0x10ac62bc46d09c9 0x1da420e831918b3) (w 0x307c5ee8765174e 0x15e45528600983f 0x2f743b28c1f0eda 0x2ccc282826e983f))) (q (q (w 0x1dc03686d50552 0x17745f083450702 0xfdc35b8761185a 0x17e460f83e707fa) (w 0x2f743b28ba70ed2 0x128c07587fe84df 0x1e0420e8aad105e 0x1d943a48bc10c86)) (q (w 0x1ade137877d17ba 0x153a3a4c425105d 0x15641a28b3310b2 0x2f0435b8a70905f) (w 0x9be4a3826f0efa 0x23da35bc107114d 0x9bc3bc485983aa 0x23de1aa844684df)))) (q (q (q (w 0x11224a3c3191581 0x4344534a718846 0x14a45de8524974f 0xa943bc4bbd8b9a) (w 0x2da60848b689783 0x17445b48105134d 0x270c137870f085e 0xbcc14f4bdd8ef2)) (q (w 0x9bc5e08bdc97c3 0x307e32185da97bb 0xbf45424c2d952a 0x2f7461687810eda) (w 0x30b460d8770985b 0x9bc5e087790bba 0x287c5ee8a949837 0x9bc1528c1b0ed2))) (q (q (w 0x2f76247842a952b 0x306e24786451015 0x4ca54aca950ef1 0xa409a4c2d832a) (w 0xbf460a813498b7 0x2a5418c876105f6 0x2f06609826f1782 0x22141ec848905f1)) (q (w 0x1074224844b085a 0x2f243b28bc10efa 0x307c3c08a1f0ed2 0x1de41528bc10efa) (w 0x2eec39842f984de 0xc943b687791216 0x42407f8783159a 0x2a54137870f05f2))))) (q (q (q (q (w 0x2a562ad887885f3 0x71a5ddc76f0269 0x22643c04bc1843e 0x128c13785df0c3e) (w 0x24045f0461f8b22 0x14e429a81cd0b22 0x304e039837a9203 0x297a60ac803050d)) (q (w 0xd443104a5f85da 0xe12310c44d0892 0x71a62ec3a508a6 0x149410e8c5f805e) (w 0x10045054c618a4e 0x4400a86d69417 0x198a631c6e50016 0xaec0a24c658842))) (q (q (w 0xffc20280108577 0x31a642e896898cf 0x3d4401c8030509 0x31b6159820e98d7) (w 0x31be30b8613044a 0x17f4010866118b9 0x31c613385ff04d2 0x9a2639c1050539)) (q (w 0x108c5a147678ece 0x214e08188529687 0x14aa63ac2bb0305 0x123441b4c778b16) (w 0x1c9263cc5cd106f 0x19e432f872581f2 0x8fc1f185a898f7 0x31fe2bc851098fb)))) (q (q (q (w 0x49a640c2a30bb5 0x7844d14c8380c6 0x32160868ad49347 0x184a419c8330875) (w 0x174413d4c87891e 0x322e0e089609913 0x2312646c41d1785 0xfdc2da4c8f8b9a)) (q (w 0x324e1fc84e49923 0xd4a507c421141d 0xeac2924c9587b6 0x326620b842c992f) (w 0x326e1dc82270b19 0x24aa64ec6490bad 0x10c264fc4ab065e 0xbcc5eb4ca18b92))) (q (q (w 0xf4c27f4ca38946 0x329e1cd8480994b 0xf0c1df85bb11b1 0xb0e12d82c2877f) (w 0x184a1e1c1010e91 0x107450a47498932 0xbe617c86d49953 0x284236ac3b91881)) (q (w 0x10745f14a118546 0x31062b38c5c97c7 0x283a514c5eb1451 0x345ba4a0f8026) (w 0x20fe2f5883e96eb 0xf222c2c5670b09 0x25645c943c98962 0x1fc00280809727)))))) (q (q (q (q (q (w 0x9140fe824680ff 0x10541c384128103 0x91e2108af8848b 0xf22209c643107d) (w 0x140c48943c987d6 0x68c06f8860882b 0x12744028850907f 0x262445c86d890a3)) (q (w 0x22e664d816690c3 0x244e347867f061d 0x186a57cc645116d 0x3bc21e4c5d8762) (w 0x32ae1978c9b8836 0x32b60178521064d 0x140c657c32f0a69 0x2b3e3dc8ace9963))) (q (q (w 0x10ea659c5eb0ba5 0x1a6c25a4cb581de 0xcbc21e44b58cea 0x62c0c681448d37) (w 0x94c1434cb78312 0x8ac2cf4cb981ee 0x135426687729977 0x32fe31585d2997b)) (q (w 0x1bd2660c5a30c81 0x2492661c10301fa 0x13e2492c5530ae2 0x190c45b4ca5994a) (w 0x331e24b8618998b 0x2252115c22b0b69 0x88c636489585ea 0x211c0b081630476)))) (q (q (q (w 0xe407d4223830a 0x113207dc2850506 0x213211dc04b009e 0x144c28883a30afa) (w 0xc6c60948478346 0x179c25786229827 0x33260cb818298db 0x2132344c6890675)) (q (w 0x332e0d184af0962 0x333620484030015 0x10c2667c645155d 0xe6c26f4cd18b9a) (w 0x68c3b54cd389c6 0x23e60d188f88ed7 0x195a329c1a30ca5 0x68c33046578346))) (q (q (w 0x19660d186588cc3 0x19e232fc1a30cbd 0x68c1e646798346 0x19de0d18676879b) (w 0x28b20fdc1a303f5 0x68c4264a2d8346 0x8e0d18022909b 0xa55cc1a31571)) (q (w 0x68c56540038346 0x28fe0d18a3e9597 0x1d9a595c1a31655 0x68c63847678346) (w 0x68e0d18c7a98e3 0x329c345c68b0d31 0xcce19985388d33 0x154263dc2a51349))))) (q (q (q (q (w 0x329e56a83450526 0x269266ac1b70f31 0x1b22653c559194e 0x19ba66bc79307f2) (w 0x12c4314466f8cbe 0x336e255862899b3 0x5400580110de9 0x19841c24cdd8f5a)) (q (w 0x33862e0853699bf 0x44c2244ce3850e 0x5ac0b34ce5884a 0xebc62e416b82ca) (w 0x339e0db826a98bb 0x184a674c3a906f5 0x284c36c4ceb8b96 0x89c11281669427))) (q (q (w 0x35606a898099db 0x11fe32e869708fd 0x16f42f082690e8d 0x81c169465d8bfe) (w 0x1294347469783fa 0xa844f249818952 0x33c642e864099df 0xa124ddc1cd1375)) (q (w 0x1852679c24b01ea 0xd4a67ac56f0aea 0x6dc0fb4cf7808a 0x9e45d18b6099f3) (w 0x13c2a54b6196f6 0x33ee2b985710a9a 0x33f634786870675 0x30ba67fc1d51221)))) (q (q (q (w 0x2d62617c5730ade 0x156c2934d018b26 0x7c432d81af0f1e 0x23da681c5730ade) (w 0x14ea47bcc0b083a 0x16044264aeb95d6 0x341e2c9853a9a0b 0x321e2ba856f190d)) (q (w 0x8a684c1eb052d 0x2e2c14c4d0b81b6 0x46414e4b8b852e 0x9546844d0d8eb2) (w 0x3843814d0f9422 0x3446197835e8e07 0x275a689c0f51829 0xb9c3a04d1580d2))) (q (q (w 0x1a2633086889a2f 0x259614f832912c9 0x346614385c30ca9 0x149268dc06719f1) (w 0x80c62fc52718be 0x171268ec5730ade 0xc940184d1f8836 0xc942954d21810a)) (q (w 0x349624884f69a47 0x349e25580f50ffd 0x9ea694c4ab087d 0x2df2695c2550542) (w 0x1e7a696c2550542 0x219c2244d2f8d6e 0x34ce3f387dc9a63 0xe0269ac1d51235)))))))) (q (q (q (q (q (q (q (w 0x93c47c4d3780ee 0x6dc3dc4d39849a 0xcbc4d04d3b84ce 0xcdc07c89ca9343) (w 0x2c1e58386409397 0x18e269ec2f31315 0xb846864d3f898e 0x19246434d0d85b2)) (q (w 0x350603481f6990f 0x21326a1c04f06a9 0xa942ed4d458b2e 0x15cc2b785269a8f) (w 0x153467d81e69a93 0x33ee2b982090ae2 0x1d0468e877f0f71 0x353607a82e69a97))) (q (q (w 0x34fe2b885751a7d 0x34743a08d350f71 0x177415282a70eb2 0x19243d6807d0f86) (w 0x353e2b985710bae 0x354625582e10c51 0xb7447c857d172d 0x27b448d80db01c6)) (q (w 0x1ee40db88831aa7 0x1e3c1518c2f0e82 0x12ac6a888df0eb2 0x1f0c2c987750aca) (w 0x1f542b9857100fa 0x1eb46a786e50c86 0x30be2ee85d70c92 0x1eb41388d4905cd)))) (q (q (q (w 0x174c6a786e50c92 0x15d4617879f083a 0x35262eb85dd0ae6 0x92442a870304d1) (w 0x10742e98d4f0dca 0x15cc2ba8c2f0f3e 0x1e3a381cd490e82 0xa9c6a54c2f91ba)) (q (w 0x352638187d10bba 0x352e3ba85651485 0x1f442eb86470f5a 0x1dfc3a04d4f8e06) (w 0x1d640ea8d029aab 0x17746a486e50546 0x15cc2b88b490f86 0x1ee468e8d4f0f72))) (q (q (w 0x34043e14d039a9e 0x1c0c3e882a319f6 0x355468187d50bba 0x1f0a6a4c7030fa2) (w 0x1d6467d82e1150e 0x177438187d10546 0x1ee468e8d030faa 0x174421647039a92)) (q (w 0x340e25188f699f7 0x34761fb84ab09b9 0x263431481cd1a19 0x190c6a587d09a93) (w 0x156c3dc8d4b8bb6 0x22ec3a04d4f8e06 0xb645c58d0f0492 0x8246a886290eb2))))) (q (q (q (q (w 0x1f0c2c9855b0f72 0x1f5425587030ab2 0x345a5c5c79f1a9e 0x18a2687c7b90efe) (w 0x34346988d178946 0x246c3ac81cd0232 0x1ee417387411a6a 0x35243dc4d51886a)) (q (w 0x1f0c6a787d50b26 0x2e2c381855b0ab2 0x64c0568cb69a93 0x10944d3813305ee) (w 0x128c083883d0892 0x164c6a886e51a92 0x1c8c5c58d4f0faa 0xe4c1c8820d0412))) (q (q (w 0x1c0c2ac87c30ab6 0x1c8e16c8c728727 0x32425c5c8911989 0x1f0c32d8ac50a66) (w 0x1f4438987b90aaa 0xfdc38185711716 0xb9a5c5c3930f1e 0x14240db874111be)) (q (w 0x31ce3c7806903ee 0x31cc3dc89d70a55 0x2e2c3ea81f7035e 0xfdc2b9856f00d2) (w 0x10ca2b9c3930f1e 0x2a943cf832f11e6 0x1e3c1fb84e508da 0x1ee42aa87c30726)))) (q (q (q (w 0x34ba479c7031a96 0x1b9427184a30956 0xfdc47987d50ae6 0x32421c9c3930f1e) (w 0x15ec42645738b26 0x2d5c3d648f38afa 0x2a743e849d78726 0x1eb44eb8a1f0faa)) (q (w 0x1f425c5c7b90726 0x2d5c3ea8a1f13aa 0x15543e183930f5a 0x30aa639c7031716) (w 0x1eb41c885750c8e 0x24c414e4d2f8726 0x287c3e88a8705b2 0x341c0e681d50eb2))) (q (q (w 0x1a41c987ad065e 0x34bc3ea855b0f1e 0x128c5c585550f86 0x7aa498c70318e6) (w 0x1f445438d0d0476 0x824498879f143e 0x1f543e183930f5a 0x1c0c5c585551a5e)) (q (w 0x34fa104cc730946 0x125c309423b8c8e 0x286a498c56f0aea 0x26ac3ac8d07832a) (w 0x31ca4d5c7c3065e 0x15542ad83911a06 0x1e3a1c8c7031716 0x1c0c2aa855b1356)))))) (q (q (q (q (q (w 0x82437283910f3e 0x275c3ea83930f5a 0x8ec3d642099716 0x11b44cb8b0a8477) (w 0x17542ba856f0c26 0x1f5411d87030412 0xe4e15187588723 0x343c3bf874118d6)) (q (w 0x1f4458584a30f72 0x1f5431d82d90722 0x15c42ba87030baa 0x156c61743918412) (w 0x175458584a30722 0x1f5411d87030412 0x1f0c2aa8d3a8477 0x1d041c8c24b19fe))) (q (q (w 0x1b9415282a70eb2 0x1f5431d82d90476 0x8242ea85710aea 0x342c3a5423b8e06) (w 0x15ec15187411106 0x14dc2d88759007a 0x140c2c98a51150a 0x23943c785590f86)) (q (w 0x184c23686e50476 0x8242ea85750ade 0x321c3d645718e06 0x2cec3ac45718ae2) (w 0x1eb449882d30546 0x1f0c3c7806911ca 0x15c43dc85550ab6 0x80c67a861308da)))) (q (q (q (w 0x17542b7820d0aea 0x80e37287030412 0x1c0c2aa892f0f71 0x8ec10187d10bc2) (w 0x29441c98740841b 0x1f4411d82090efe 0xe4e10687c30406 0x15be1fb8a63150d)) (q (w 0x22c42da83eb1881 0x17f42c083cd115e 0x164c2f087750aca 0x1e3c54382e305ba) (w 0x1c0c1c987b90ab6 0x80c3e8820d0f86 0xb841c842038476 0xa9415387590e82))) (q (q (w 0x1c0c104823b0406 0x140c0db8c7e8407 0x836255892a8413 0x188a11dc24d04cd) (w 0x7da1c8c4ad0b3a 0x43c4c943938366 0x2b622b2c42104ba 0x1a41b3457185ba)) (q (w 0x19dc0e986588aeb 0x138c2378a528b3b 0x3cc33046e589be 0x17942fe470381de) (w 0x1d6608c88a08e83 0x3d401b80351a31 0xb8c16e86788eeb 0x80e10187cc8f1f))))) (q (q (q (q (w 0x4e23cfc9b10ff5 0x1ac42947ad8052 0x1f0e2dc85368f73 0x19623e6c593115e) (w 0x199c07347d181f2 0x76c4e547d58ca6 0x1a340d986789143 0xf2c1e085b49257)) (q (w 0x24c62638cce8783 0x10f24cbc645148d 0x26ae3818661066e 0x1a720fcc1f903b9) (w 0x27dc4f649cb80de 0x7942a749d78f9a 0x298e0d8826c93ef 0x14aa56cc59b0c51))) (q (q (w 0x2740284b0b8b12 0x30be308852a9717 0x31060c483e30c81 0x2f021d1c3a30b6d) (w 0x31ce2958bc18056 0xe8e52983a30709 0xa5a63fc8f90a6d 0x2be2643c1ab0352)) (q (w 0x16240e34af98b46 0xcee0ea833a999f 0x240a107c203041d 0x80c35c49038406) (w 0x245e10189168d73 0x2532164c2030591 0x80c47d494d8406 0x21c6101887091f7)))) (q (q (q (w 0x23f242ec20310b9 0x80c51048fd8406 0x28361018a0c9443 0x2a3f0c2030fc1) (w 0x80c008400b8406 0x5610180148023 0x2c02581c2031605 0x80c59e4b018406)) (q (w 0x2c661018b18967b 0x31ba56fc20315bd 0x80c4174c6f8406 0x31a61018c68905f) (w 0x3332633c20318cd 0x80c1114ccd8406 0x80e1018cf08447 0x1a72678c213037d))) (q (q (w 0x2c3884cf581fa 0x342e16f86789a07 0x18641dc8ced0b19 0x543544d0d82ce) (w 0x5434e4d0f8016 0xffc633800b1a33 0xffc40a4d2f880a 0x443554d3b880a)) (q (w 0x18e269fc00b002a 0x446814d498b8e 0xbd41074d03802a 0x2a463a81889a97) (w 0x16f41334c758206 0x2c0088d189a9f 0x353e6a785fe9a33 0x35460d581a704f5))))))) (q (q (q (q (q (q (w 0x2ea26aacc7d0311 0xbd431f4ba985ea 0xffc20283949aaf 0x330617a8cc09ab3) (w 0x1aba6adc5910c7d 0x83a357c18d0326 0x59c0b1808b027e 0xe3c65b4d5d8592)) (q (w 0xba41074d5f8b52 0x4f41114d6185de 0x358e47e86168447 0x33726b2c3ab06f9) (w 0x24426b3c4cd09aa 0x167e2cf8cbb05be 0x16d2687c0111a1d 0x273c1074d698b2e))) (q (q (w 0x3f411149cf8592 0x43c08a86f48447 0x35b62cd86249ad7 0x1fea111c0130445) (w 0x24d41074d6f8b72 0x8841074d719ac2 0x35d61cd835e9ae7 0x35de08a810f0ef5)) (q (w 0xc26bcc99d0a99 0x1f826bdc52d0daa 0x31f40c347e1909e 0x3f4081877a9afb) (w 0x8dc11a81889aff 0x100c20487729b03 0x83c4948a5e9b07 0x361607a812294bf)))) (q (q (q (w 0x13ea6c3c4c50ee5 0x131c48e86130756 0x26c227dc5eb0c8a 0x16241074d898b26) (w 0x363607e86a89b17 0x19824a5c94b02a1 0x1f7e3ef83851142 0x163a450c0fd0d25)) (q (w 0x14a46c7c5270762 0x364e4a6827e9b23 0x10fa6cac5910a99 0x34126cbc4a9066a) (w 0x3f43884d058afe 0x121c24a80149b33 0x367603281249b37 0x1dca6cfc5a70c81))) (q (q (w 0x83a6d0c4b90986 0xd0c0084da384ae 0x33d60818cf49b4b 0xdfc1c183d106b1) (w 0x36a62c885509b4f 0x19026d5c32f1509 0x36326d6c18918fa 0x3f43514d8d8206)) (q (w 0x266c1824daf8206 0x43c08a869c9b63 0x164c197887a9b67 0x24d617689349b6b) (w 0xa7a6dbc065024d 0x14c5714db985de 0x36ee07f829a95c7 0x18b2610c4c71841))))) (q (q (q (q (w 0xcd466f4dbd85e6 0xca46d44cdf866e 0x36fe02981349b53 0x370630c85870ee5) (w 0x154a6e1c0a30185 0xb6c6854dc586a6 0x168c17a89689a17 0x37262c488389b8f)) (q (w 0x128c2558aaf0fb1 0x37364ce8b8e9b97 0x1f26e7c2c90c2d 0xcc421e4af195e2) (w 0xf7c1f189149ba3 0x22fc4604dd38b4a 0x16ac11c823d047e 0x10ec07589d69bab))) (q (q (w 0x1d545ed874c9baf 0x1d342ad87529bb3 0x377603389409bb7 0x18ec6efc3df148d) (w 0x374c6ea4de18bd6 0x325664a8b329bab 0x378e19481cd1181 0x71a3b5ca630ed5)) (q (w 0x29c1074de5843a 0x37a607c843a9bcf 0x333e2928ccf0a51 0x153a6f5c04b0a9d) (w 0x28c05e4ded9af2 0x2c00886949bdf 0x13145dc4df1802a 0x243618a890c9773)))) (q (q (q (w 0x83a6f9c96304d5 0x140e342c38586 0x317c10a85269beb 0x36a60e68da89bef) (w 0x2f26a5c2ed1a95 0x177c5784df98802 0x16a44b44af18b8e 0x37f62518aae9bf7)) (q (w 0x90a613c3ff184d 0x8c606280bd0462 0x83c2d5808b1bdd 0x1ae26f7c18f0d3e) (w 0x41409b46b99ac2 0x286a700c2a51bff 0x17bc6c54a1b854a 0x16246b082c29b17))) (q (q (w 0x127c30942c38c32 0x13546f8449f8b0e 0x80417b4e03899a 0x164c5c786e09c0b) (w 0xe742c24e078b22 0xa40138528873b 0x382e02b81249c13 0x34fa706cdc70591)) (q (w 0x383430b4e0f899a 0x38461d5891c9c1b 0xb2430b8d8b0c35 0x37ee6f08dfa9b17) (w 0x16d2708ce110c25 0x7846dc439d873a 0x333e1858cce9b73 0x200224bc4971b15)))))) (q (q (q (q (q (w 0x192427f84fd0926 0x168c4d14d8b832a 0x38562d088989c27 0x16d26a2c5951a89) (w 0x355444c45338a66 0xeea6aac2f3020a 0x6c41334e17811a 0x386e4b182689c33)) (q (w 0x1ff270eccbd1981 0x3e46e84e1f8b42 0x29c11f8dc49ba3 0xb453d40a78156) (w 0x33be12a8cee94f7 0x22526c6c1051b19 0xbf4344489589aa 0x297e4a68a5e8d13))) (q (q (w 0x33f26e2cd51122d 0x3463a4cfd85fa 0x374e2d08dd298eb 0x23ca682c5671a09) (w 0xbf466f48f38ace 0x35162b48d4499bf 0xe8a053c237014d 0x15ac42343a385f6)) (q (w 0x127467d82788ad7 0xe3c63a4847859e 0xb0e16482c298eb 0x2f6a1d1ca650745) (w 0xa9c4d24cfb8c92 0x291c57c8c6e9c43 0x388e0cc813895f3 0x2ffa5a9c19516a5)))) (q (q (q (w 0x1efa712c6eb105a 0x1532713c7950ab6 0x247c07581cd1baa 0x3756282861d17ee) (w 0x361a714c5cb053d 0x164c3444d878976 0x27846b84e2b8b32 0x168450549e19ac2)) (q (w 0x29346b94d7189aa 0x27a450682771072 0x5040c242778542 0x9de12a82769073) (w 0x48414f81cd03dd 0x32f46ab41ef81d6 0x367a4f4c72714be 0x1f82526c4d505ea))) (q (q (w 0xa8412a8cef12b2 0x1c409847e18e4e 0x35ce0518df89aaf 0x14142aa85a11691) (w 0x1f0e3e187fa9b3f 0xd4a3bac7750249 0xffc6224df98b4a 0x38b62e78298988b)) (q (w 0x164414f82d90c51 0x3ac2a785510b9e 0x12ac46c843b0652 0x23f453b820e9c5f) (w 0x36660818d9894ef 0x1e42718c0eb17ed 0x220c3a14e338bae 0x138a71ac5d70f76))))) (q (q (q (q (w 0x220c3df4e3794a6 0x9ae127826a9c73 0x37cc32f8a630f1d 0x17402b84ab04d6) (w 0x38ee07781229be7 0x197c71ec78f1c35 0x15c02e8df30362 0x37ce09384ab1c76)) (q (w 0x38e4441876d0f6e 0x264e21089929c73 0x38e222ac4550871 0x220c3dd4e398c86) (w 0x20d271cce391c7f 0x20d625586291c56 0xfb4529868908a9 0x3cc56984e30e06))) (q (q (w 0x12ac71d812309be 0x1cec39886430e8e 0x14bc71c87430e7e 0x1e2222ace3506b6) (w 0x1e42715c883130e 0x261c39a4e35930e 0x115622a8e2b1c73 0x38ee3dd8cfb0f4d)) (q (w 0x38ea720c9310f5d 0x19247194e3b9106 0x390e4c38e338f0e 0x32743d34e459c6a) (w 0x38ec7224e478f76 0x1d0c64e87389c77 0x38aa22ac4551c76 0x38e271dce3f0ab2)))) (q (q (q (w 0x38e671d87430ab2 0x38ee27c8c4d1001 0x1b4222ace3908a9 0x2d3a22ac4551192) (w 0x175c29282210c16 0x1414464c319118a 0x378c32d4e398aaa 0x6bc4874de39286)) (q (w 0x190c557826d1c06 0x1d843c68df30f2a 0x141471c8de30e9a 0xca457d490f8aaa) (w 0x243c71c8e42955f 0x1dca487c4550aaa 0x2ec41078919083e 0x37cc3ec85eb1c26))) (q (q (w 0xc6446285250442 0x1f2c2828557121a 0x1d6c71a87270ef2 0x2bee18c8b5c9233) (w 0x10c44e785d11659 0x1c9c35c8d77064a 0x390e20184f69c7f 0x24643d78afb1c69)) (q (w 0x1ce2487c455121e 0x232464e87351bc6 0x141448787430aaa 0x16442da490f88aa) (w 0x2e3c57dc3f71233 0x327436c86dd1bc7 0x243c37385551192 0x2e2a22ac4550a0a)))))))))) (q (q (q (q (q (q (w 0x7941a4811500da 0x17ac484880a921f 0x38d63308a529213 0x39160d581a90535) (w 0x1a221dfc3bf09c5 0x78410743c7878e 0x122424c8c629c93 0x1ae672286b89c97)) (q (w 0x622435c1cd10d5 0x393e2628e4d8146 0x394628285571189 0x28c0c483d30185) (w 0x161c18f852a9ca7 0x2bb62448aec9cab 0x328272bc22f041d 0x22e40b38619005a))) (q (q (w 0x340a72cc48f0322 0x1fe44b24e5b899a 0x188c16c85910aa2 0x12ac71785bb0fce) (w 0x174451b8cea8c47 0x5dc05e47e78b96 0x25961d3832682ef 0x17ac32284c715f1)) (q (w 0x217412d829e946f 0x33ae126826895f3 0x20ca72ec48f146d 0x36a61068c151b52) (w 0x28de3938a370fb1 0x383272fcd8508a9 0x3d46d44e0d893a 0x2fdc51b4da98956)))) (q (q (q (w 0x146674e61891e 0xca41ed835306c6 0x14142aa88c10a9a 0x1e1a667c35b0f4e) (w 0x397c3734e6397b6 0xa041548a1e9ccb 0x381c67386de9ccf 0x1b44170824b0c52)) (q (w 0x399473386dd0956 0x31ba703ce5f08aa 0x331417a85a11c96 0x17ac36784a317ae) (w 0x12746e74e4b8c86 0x2f6c46e86d89b9f 0x381c3758e4b0c86 0x399422a8e670dba))) (q (q (w 0x333419344559cbe 0x381e1d383d1081e 0x21542198a25100d 0x3843824a25893a) (w 0x20ee0db883a9cbf 0xe5400880150605 0x38fa732c325063e 0x125c0fe848f0322)) (q (w 0x397c513875b0e4e 0x38fe1838430892f 0x440058b01002a 0xabc24b4e67872a) (w 0xb0a24bc7af08aa 0x14745968e2f0352 0x201c2e485d1082e 0x289424e88550866))))) (q (q (q (q (w 0xabc07087050eb6 0x328224bc49708aa 0x59c0498cc7064e 0xb244e78e591172) (w 0xbfc21c451d8322 0x37e42a742ff85fa 0x27fc2e787f9022a 0x142512c1e1165a)) (q (w 0xd3c05481e5022a 0x22c732830300fe 0x59c4548431011e 0xb244e785c90bda) (w 0xc94181407f8586 0x174412e81150862 0x1fe03f8b2d13fe 0x1fc2b18a250a39))) (q (q (w 0x2cb428e407f8322 0x215421985d11cca 0x10d403f84c50976 0x3843828727091e) (w 0x79408a886680ff 0x1c9c03f8763142a 0x187432782af0eb6 0x1a2203fc455092e)) (q (w 0x15c1e34037806e 0x49421f883300d2 0x2a60798e0a811f 0x254a03fc07f0e85) (w 0xf1e24e85ed083e 0x1d0c24bc0f517ed 0x6c40d1407f80fe 0x147664c843a8347)))) (q (q (q (w 0x273e3248bf3144d 0x27fe4e781590f0d 0x10f437a80330d11 0x23c421984170636) (w 0x12c44ff835b10aa 0x38437d849d0a5e 0x147407180db139e 0x273c07086fb093a)) (q (w 0x7dc0db87a68d13 0x6dc66749ff8aaa 0x289632d81f7039a 0x38cc71c8cf91c8d) (w 0x10d409089ff144a 0x273c344807f08aa 0x23a344c07f08aa 0x14bc25580db01c6))) (q (q (w 0x197c1c9878e811f 0x237c3b088350f12 0x3cc06d80e30aaa 0xe4c3c44a258242) (w 0x197c24e82c30f1e 0x237c3b086f7106a 0x188c57881a903c2 0x36c07180e1144a)) (q (w 0x48407984ab157a 0x6c40f74121811e 0x38c32f88350f1e 0xa3c5e480db01e6) (w 0x15642ee8623051a 0x2af4047812106b6 0xe54182408f8956 0xc6c1898421083e)))))) (q (q (w 0xe0c21683410692 0xc1a090c5590702 0x10842a789d10352 0x10cc014836d0b9a) (w 0x4862ac8121085a 0x1d320f7c5d110a9 0x23c15488df134a 0x125c344807f08aa)) (q (w 0x273c46f8738811f 0xda44fb8306851f 0x48418d85cd0842 0xe4e2ac8433085a) (w 0xa3c39a862395fa 0x273c39c84ab0e16 0x51f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,2804229396311583113222),(27,30830486416546749686554628),(62,9187550532977523703905),(63,626472621802425019665935425561),(64,1450128),(71,626467481985997647437422305305),(74,108313439240333),(83,8523413693230765957263),(84,5838675975),(105,136904768397465),(106,116010960257179),(116,1459210814321369092),(125,84023517582450822507331602),(144,1121523315573915849),(166,101165607100566),(168,68727664844892),(172,4899151894),(181,1004423675800428684),(187,67405289009711401925705864),(209,144294180267714720978841614323494137511940),(210,118209446625427),(223,10773348927599370608644),(227,98967590576260),(228,125355869642884),(229,125356406513796),(238,10847144912193109417990),(243,100067236438150),(244,126456052433063),(245,126455515504774),(247,16980009117),(252,10847144912193042309126),(253,1769972931565568044),(257,77078245444448234050519202),(260,68726389776437),(262,4685909891719534927897),(263,102266259734690),(273,8191345248616529993875),(277,5369094183),(280,7674620241769743351944),(285,3959857188),(290,123159329702032),(291,15302459539),(304,837769598330101906),(309,29139474219027),(311,1491011),(315,77380661434325182239228057),(327,626472924033893449515274002484),(330,12819161239),(347,1135011022027194523),(349,981889732597473426),(351,124258908332187),(352,12950091770787864870978),(353,626473226191728011716364353693),(356,1139514621251829917),(362,75264413966151874183225470),(371,1026920227353051161),(373,140203706269883),(380,548888),(383,6308945987),(385,887298196832829572),(386,896305396087570564),(387,950348591616016516),(388,124804368744580),(391,1459208065542299652),(392,1459221259950268420),(395,923348437818286213),(403,1026932878649892996),(406,56631426146377),(409,463924642588180487),(412,12027664488512367419398),(413,98530332314965985953374214),(414,12027736550504854511622),(425,963883583378350214),(426,1035941177416278150),(427,1035945575462789254),(428,1035945575865442438),(437,128108004565193),(450,15053020595190753755202),(453,1144052860663341242),(454,932334193106534532),(456,572024229798355023),(457,9187519001181048725666),(458,119860593524899),(462,307042379224654327991964811308),(463,1605725),(465,1837521980321546309),(479,572010485298946127),(480,778319),(481,1040449724912705683),(483,139103120875677),(484,69824827482185),(486,1842030525603495980),(487,68726389776452),(521,1148557009912176828),(522,56631627382837),(545,1761476),(546,122608969900183),(554,9335092931777203462164),(561,9298019301845659697308),(562,1153045214363123867),(563,1794203),(575,262472305979671133941301526556),(587,572004985123282969),(591,9445872513899338244253),(595,119688342092277903713206338),(602,311992929976338370547801489474),(619,14093885562),(637,9408979013657022922912),(643,15436906723),(650,55531578957860),(654,120952588001302),(665,56630218121255),(675,1121523862779134005),(690,12282208403),(693,250093509938992624270833991716),(695,572025879065796681),(696,8523726907),(697,69825901371465),(698,43985364615193),(706,307042076661112988414421516332),(710,130307430383788),(711,138554371571884),(718,2150098843603716468584701136879620),(719,110621361574200783258705973),(724,131407076245678),(725,139654017433774),(763,1144052860663316666),(772,138004615635100),(783,67627414970435),(784,8523395679379461947524),(785,75264155572096861226147934),(790,1121500773102272665),(794,69827176415279),(809,1751936540138848260),(810,391858252256043033),(811,1769950938648330244),(812,1787965337157812228),(813,4899258393),(814,1144013269787967508),(815,1823994134176776196),(816,1842008532686258180),(817,945855437886111891),(818,3318031),(820,69825498669085),(823,1319590975911280644),(826,14499618272979467206722),(827,1783483730447679532),(828,1819512527466643500),(829,1802455),(831,3252549),(832,3318085),(835,3252551),(837,12876304794493026664514),(838,14942340130748496445506),(839,14610298737421724516418),(840,131407076245695),(841,1026900988382969956),(842,900800198816596040),(843,103915929854108),(844,2515281262251981717995589676318748),(845,463918595878494230),(846,1134987379439861884),(847,139654017458350),(849,1143994578694602878),(851,963850593599782998),(852,819735405523927094),(853,1035908187637710950),(855,88520953921552),(856,657604719426961424),(859,14899929241),(860,1040432681274671254),(874,16913375373),(875,684627416702812184),(882,15053106172381042032706),(890,1008886589873487968),(897,15089828501747556081668),(904,810728206269186100),(905,8389435472),(907,1067478469435760772),(913,828762947891437631),(914,47832447205383),(917,62870046267194771252543621),(921,125907236061309),(928,8389492795),(932,1153060609606910157),(933,6778552373),(940,15101255863),(945,1139534414273069190),(947,262463237560086321246666539012),(949,3911007010341976702982),(951,1026921882258391177),(953,136354073264332),(954,391843405828898823),(955,8389435428),(957,136349240836228),(959,8389435445),(961,7268841412844082880644),(967,1819524075560099884),(975,572017632728367166),(982,887310292400414853),(988,86321931624583),(993,572017632728301606),(998,69825901346854),(1000,119989097627488584571437060),(1002,19948309149407446254534660),(1006,463922444504809545),(1007,144296839352540226358780054595468219531268),(1008,9408956496205822992537),(1009,69827377741886),(1010,779213455983091866),(1011,1153060608130384051),(1012,68009752131199995640807559),(1013,1153058409375260853),(1014,1148536116574019782),(1015,463922444504735766),(1016,68725987065933),(1017,4899258385),(1018,34088551858223),(1019,131401304367238),(1020,1071984270166614182),(1021,69827176489022),(1022,1153061708313116883),(1023,69825297047574),(1024,1013432525396541492),(1025,423386197889835030),(1026,2056412),(1027,140754468831452),(1028,34088551882774),(1029,1153061709319864540),(1030,140202162667673),(1031,84122774044758),(1032,1013428127551529110),(1033,14094508165),(1034,1144034165945630846),(1035,29140413816857),(1036,981885336094474395),(1037,1148557009912430812),(1038,8707854093673433104436),(1039,60480052568134),(1040,7674552683927042113669),(1041,123705327009928),(1042,140204713124072),(1043,17114521750),(1044,1148519072331514006),(1045,1148519072331612310),(1046,1049422282772512792),(1047,9187519004480523280566),(1048,123709488251030),(1049,572017632124526614),(1051,123709152665801),(1052,8191340761509778399382),(1053,7248584757),(1054,122060220735623),(1055,14942159953224739758086),(1056,69827176415287),(1057,7010469897823791005838),(1058,14765629641),(1059,139100570427549),(1060,1139548157295468624),(1061,905331839077220404),(1062,262470492037476332793191841836),(1063,1116993323170717828),(1064,140754468380829),(1065,86321931550855),(1066,16980263069),(1067,140200014946457),(1068,572013784035156023),(1069,8117490733720645378193),(1070,1148522920622260386),(1071,1148557009912398008),(1072,109961364504585),(1073,123709488152726),(1074,69825498669118),(1075,950360688727212182),(1076,9335052421375286984858),(1077,828762946816860199),(1078,1153061707440586905),(1079,8302034753246612496544),(1080,8301953676907440742550),(1081,60480052420678),(1082,101166009729078),(1083,9371635123209427206198),(1084,136904768413849),(1085,495452589698629654),(1086,3691421716),(1087,68727664812061),(1088,9408965499558397796542),(1089,6778429460),(1090,1720525),(1091,8389435484),(1092,69827377766429),(1093,40136872173576),(1094,1941614),(1095,1017935026519163058),(1096,14966071376),(1097,13758963869),(1098,1148531716178313370),(1099,113260906021007),(1100,1148555359906676919),(1101,1026938368556441620),(1102,110511187476625),(1103,69822679760934),(1104,8412404431376664789092),(1105,14832083066),(1106,1121498015665127448),(1107,14899929238),(1108,990895282853224595),(1109,8560320698774472663204),(1110,1044961022799618212),(1111,69827176489054),(1112,8523849820),(1113,1802309),(1114,990912327162527901),(1115,1153061709319880926),(1116,8744783632612264771741),(1117,6778429490),(1118,9371954918370892693659),(1119,628941247698974383220416757902),(1120,1121523316177813670),(1121,1157564207623454898),(1122,1044961022799585444),(1123,136904768413877),(1124,9335174025162966974665),(1125,1144038015242321948),(1126,101716906410039),(1127,1013423728967811229),(1128,11073396756),(1129,563000534513197081),(1130,1605779),(1131,1008921229187940551),(1132,572010484829143110),(1133,77078245444448225459585062),(1134,6510329929),(1135,69825498636361),(1136,9371630589919965552664),(1137,636377653937939235776320053272),(1138,6510313545),(1139,16845348956),(1140,14094467165),(1141,1351718),(1142,391851654179504153),(1143,1121523862779363480),(1144,16979828883),(1145,32946955232168386186657838),(1146,69825297047590),(1147,1035949974515990728),(1148,262474420603587145679784525828),(1149,9298203974172413624516),(1150,1139514621721690274),(1151,15905824890),(1152,631416522429119541329473060934),(1153,9298203974172413624453),(1154,3691421732),(1155,11990861078954968186946),(1156,1153061709319733421),(1157,136901480063140),(1158,9335097462319832735945),(1159,1040442027123286151),(1160,34088551882790),(1161,262470492037476336092465086468),(1162,76774980719648480066453646),(1163,828762948898144406),(1164,1957968),(1165,6778429478),(1166,9445872513899271258316),(1167,69822679785510),(1168,1139534965237235890),(1169,1026920778988101686),(1170,631419243840446821342454792354),(1171,1013428127752904902),(1172,1148555905367113890),(1173,2150185509078721687468452836917285),(1174,8389607469),(1175,8389607525),(1176,140204712927415),(1177,6510329873),(1178,9408839379524223475862),(1179,1026930674592751688),(1180,1677901841),(1181,136901815623861),(1182,40136872591385),(1183,1121499673590669476),(1184,53331213467656),(1185,53331213467673),(1186,141304291885153),(1187,125908847091913),(1188,1148555359906676799),(1189,563009333827960900),(1190,851279847053607069),(1191,62871559003799854209179781),(1192,9482747975546707083364),(1193,9224371956933029675165),(1194,1148538865957093533),(1195,68725651185684),(1196,101167217918125),(1197,109960827248721),(1198,8117414157133615865989),(1199,1121500773102297238),(1200,9335097462319832473764),(1201,69825297104947),(1202,1026935627428962436),(1203,14430027926),(1204,1153061709319880894),(1205,40133852299269),(1206,30240126844950),(1207,1044961022799282309),(1208,1720413),(1209,47833453846550),(1210,963880277191737369),(1211,68725986951197),(1212,1117010917370028164),(1213,563003283292266521),(1214,83016819294246),(1215,15369732229),(1216,119687567288493311217205314),(1217,29139004497928),(1218,9297861642866104115225),(1219,4899151892),(1220,109960826658825),(1221,1153061709118447806),(1222,60480052568102),(1223,137454121574547),(1224,69825498677335),(1225,97867072192659),(1226,136904567234744),(1227,1148557008301703358),(1228,68725986893853),(1229,896317493198864519),(1230,139654017376430),(1231,8117414164280978440349),(1232,463922444504735782),(1233,8781695141208258961583),(1234,136904701452472),(1235,69521019982603230599364742),(1236,60480052314167),(1237,1012666085185398941849200246788),(1238,69825901404198),(1239,6789217068524942598277),(1240,67627347927110),(1241,9445746396615486808224),(1242,69827377872990),(1243,1153045214095081632),(1244,905324690909896837),(1245,1071983720074371111),(1246,576949881706115761722038304918),(1247,14093983877),(1248,14765072517),(1249,136904701681848),(1250,4899504145),(1251,8781474434586324025489),(1252,8523251547150365376687),(1253,76169742915970285777748092),(1254,1153060608667295932),(1255,139104932913377),(1256,1044962122310688903),(1257,855771900198109279),(1258,69827377815646),(1259,6789226060328819548254),(1260,69827377856604),(1261,1148541614467629206),(1262,43985364615185),(1263,8523224525002509566087),(1264,549700692145365843807141281937),(1265,1135011021691650204),(1266,1031425481885761669),(1267,1076461478293684399),(1268,633902378285772162791825047709),(1269,828762948898250902),(1270,69825901346878),(1271,8523669584),(1272,69825901174801),(1273,8560329696077853819015),(1274,1148541614467727510),(1275,8560329705973257527431),(1276,8523710567),(1277,9482639885311252045960),(1278,828762948696850495),(1279,75264229494203680444293128),(1280,68726255329297),(1281,8117414159882596360325),(1282,463926292795432998),(1283,1139540462862303355),(1284,11879694501),(1285,8781650092015966797969),(1286,633902378470018916152197423266),(1287,110513268105363),(1288,1121500773102297223),(1289,900803498022150168),(1290,16980386002),(1291,9150657041529354633318),(1292,1040455772025438319),(1293,136901479891097),(1294,77380587633865579531305157),(1295,139104932864184),(1296,9445881505701738938530),(1297,15302172813),(1299,140754468765921),(1300,1148555906038276252),(1301,8486403092793753395252),(1302,119989355976491107170304004),(1303,1035926878865449012),(1304,574464933503090080909326614660),(1305,950367834143244420),(1306,120957151789188),(1307,9335169521013315305598),(1308,2416123921),(1309,14765670469),(1310,1153061709118554287),(1311,14647012062339038109700),(1312,7047444454062500708488),(1313,563008234316374082),(1314,130307430383781),(1315,1153061709319749822),(1316,130307430064260),(1317,9445872497403912192181),(1318,140204511453359),(1319,14966071369),(1320,69825901404215),(1321,15053020599039849799746),(1322,12027664488512367419431),(1323,60479918178381),(1324,138003139313814),(1325,15944596389893),(1326,60480052568119),(1327,9408654724793481052317),(1328,1153061709117513823),(1329,3557138452),(1330,107),(1331,118209647976595),(1332,69825498677339),(1333,34088551653395),(1334,1153061709319692478),(1335,9408956492909435797708),(1336,122060489285782),(1337,1122340),(1338,1351817),(1339,77380587498728999716487330),(1340,8191210140627239051399),(1341,108313439338637),(1342,1026932878649893029),(1343,140202162667718),(1344,56631426072631),(1345,7674777890300112208007),(1346,69825901404230),(1347,69827377815614),(1348,1148536116574019785),(1349,139102315454665),(1350,16980336850),(1351,8560329699926614810820),(1352,136354408882380),(1353,1117010919182401686),(1354,1121522214787014809),(1355,55531847360520),(1356,55531847360537),(1357,2064491),(1358,8523849829),(1359,118211393142934),(1360,8389361723),(1361,1044949476249239685),(1362,1761373),(1363,1117014218254172317),(1364,1116996073828941976),(1365,118211594469559),(1366,127008492937417),(1367,109414628007944),(1368,17114521783),(1369,1135029716073300092),(1370,59380540940356),(1371,980480551227314684194674253890),(1372,168797668150216573936684183442075429158916),(1373,968378385771675814),(1374,8523702366),(1375,131398552559671),(1376,14765711556),(1377,1153060609606778989),(1378,43985364631577),(1379,68727664844845),(1380,68726725320772),(1381,19949194611138482535448580),(1382,108312969494662),(1383,1026940575633997924),(1384,77078319285482020820205758),(1385,6778200069),(1386,127008023060630),(1387,118207567093831),(1388,69825297104943),(1389,1135030266031128732),(1390,8412683654554367066212),(1391,65894390187793823386845316),(1392,12064648055249806393410),(1393,1044945627756765193),(1394,981902380337037398),(1395,1148548762098712766),(1396,968389382095954055),(1397,8191322725117680476198),(1398,139104865722574),(1399,999917328870793417),(1401,56628540227631),(1402,9372081034553890111669),(1403,125358420066436),(1404,77075920906969478210011286),(1405,16039813193),(1406,14831853662),(1407,68725987065885),(1408,8412697195593711812805),(1409,1026940575902449864),(1410,122408425186410819356295234),(1411,5172633490890096206514906928873608),(1412,1148557009912430780),(1413,9335083949869669654692),(1414,828762948695695368),(1415,1121496924676104200),(1416,138001058799780),(1417,70126220933327874010955926),(1418,1040449725516660871),(1419,127008023134343),(1420,9408979025199076122786),(1421,15053038618386631442498),(1422,14430052485),(1423,1044947826981871749),(1424,8389361709),(1425,68726725287965),(1426,68726255525917),(1427,8412679177889485864985),(1428,118211594543305),(1429,144296838723706290810476723457673614475268),(1430,1040432681274720431),(1431,8560226109437932347527),(1432,626461136084909589234153734276),(1433,8560329705973257519238),(1434,70125962683406745123029128),(1435,1044949476249747589),(1436,56629010030614),(1437,6912663560),(1438,6789217068525882196125),(1439,1117012568382750917),(1440,1144052860529148088),(1441,140202431144134),(1442,55617340012327124159225957),(1443,8412683654553561759844),(1444,9408961004756541432034),(1445,1076486768202145926),(1446,1076488417469587590),(1447,120959769346213),(1448,53332622778385),(1449,1153045213558153369),(1450,69826236964944),(1451,140204444491960),(1452,8389509221),(1453,141302345269409),(1454,16980385988),(1455,633901773896644844117984641221),(1456,846777897163423897),(1457,6789217058628868055173),(1458,633902378359536630985406341254),(1459,123709488251033),(1460,828762948696744071),(1461,828750302635237509),(1462,7248551953),(1463,63778253305456582278062212),(1464,6510313489),(1465,8486470663288422318214),(1466,1035946125218201747),(1467,101165338599559),(1468,128106326491301),(1469,101165808427143),(1470,1026921882258391172),(1471,9335178527112722612397),(1472,14765744324),(1473,6789122479188201316485),(1474,1121526065091354820),(1475,55012286725641910808019078),(1476,9187519006128649724039),(1477,7305658333200229924999),(1478,855785096552300583),(1479,1121527164602982497),(1480,125908847050953),(1481,990902431289614514),(1482,118210789040263),(1483,59380540940324),(1484,1004423673720004748),(1485,53332488708183),(1486,68725987041367),(1487,68725986926665),(1488,1126026915805282482),(1489,887312493034512518),(1490,29139004497942),(1491,122060220588185),(1492,9445881505701805949078),(1493,14765596805),(1494,122060489285767),(1495,1013431976714698897),(1496,9408884439714182586569),(1497,17114521753),(1498,9445881514501254799550),(1499,8191295734861366821014),(1500,9445746389467654258838),(1501,8412544059460740653206),(1502,8560320690527531335812),(1503,9408879933364501004454),(1504,12080947341),(1505,15369650377),(1506,1153061708313141438),(1507,1139548160517439645),(1508,69825498636355),(1509,69822679760918),(1510,1121499673456427161),(1511,140754200338633),(1512,118211594543254),(1513,16980304077),(1514,16980304029),(1515,1148557009912316094),(1516,139644487000131),(1517,140754200355017),(1518,139103322128580),(1519,30240126771225),(1520,1148518522240155798),(1521,140202162643094),(1522,9187518998432538239112),(1523,131398552535110),(1524,69827377741879),(1525,15101255833),(1526,1802459),(1527,14832099453),(1528,69827176546359),(1529,140754200355045),(1530,1843419),(1531,69822679785494),(1532,1013431975909367965),(1533,140754199945369),(1534,15101173956),(1535,140204444549345),(1536,15101255837),(1537,1153045214564843665),(1538,14899929286),(1539,122060220809351),(1540,122060220784775),(1541,14899929223),(1542,69827176489015),(1543,14429200457),(1544,8560329705975069728903),(1545,936859236700397701),(1546,423386197419933718),(1547,8744788127965018103940),(1548,586853704768434610782174871684),(1549,140204713017569),(1550,76775608134141813517041800),(1551,140204713124024),(1552,1153061707440685213),(1553,69827377815607),(1554,139645426655299),(1555,1153045214430617801),(1556,9445872513349582594268),(1557,9445881521098660233422),(1558,123707407409302),(1559,76473007717346079250292900),(1560,572025878663061559),(1561,1157564205609975989),(1562,139102650998985),(1563,1035881795063144486),(1564,138003609215111),(1565,123709488177287),(1566,15369732297),(1567,1802387),(1568,77078245372382394145046678),(1569,15369576595),(1570,1013430876330598560),(1571,1153061706366836926),(1572,123709488226502),(1573,1153060608667254995),(1574,140754468610253),(1575,1153045214430625945),(1576,1153061707440586897),(1577,7382573073),(1578,138554371571901),(1579,14831853648),(1580,115461875048528),(1581,887310291930628229),(1582,1153060606586691772),(1583,8707908163813707776172),(1584,8707908163813707849908),(1585,981897982155882520),(1586,99516138307731),(1587,1013429776953188487),(1588,77380661434355418943291554),(1589,423386197889835033),(1590,69826371084375),(1591,77380587633858430155210914),(1592,20771662150582959212619514817561116678),(1593,8707894651363544957069),(1594,8191286701821307068551),(1595,8449626711987856973988),(1596,124809670926537),(1597,1121523314298642585),(1598,16040902799),(1599,2231327530823467961437088773193732),(1600,140754199961781),(1601,1677885457),(1602,1040449724912951449),(1603,104465954168995),(1604,116010826244260),(1605,9335097462319832539309),(1606,15369691337),(1607,1044961021792952484),(1608,7382769737),(1609,53332488560657),(1610,591805464999363113124680351878),(1611,8560320698774741164228),(1613,47833453633555),(1614,139104932921569),(1615,38387195238940657974698009),(1616,16846127300),(1617,1148557009911996511),(1618,1153045214430617760),(1619,9187550532426693943479),(1620,16980386007),(1621,463918595274121235),(1622,1049450876786745509),(1623,495452590436966473),(1624,495452590638293065),(1625,1148557008368713906),(1626,423386199231766547),(1627,549711270910478341008260219022),(1628,47832447107091),(1629,13503584176538181550119),(1630,140204377366732),(1631,9482775003198496850098),(1632,1148555359436914863),(1633,1008890439305035872),(1634,1148557009912447198),(1636,8302034716959037333646),(1637,2576128491667288936085707345477676),(1638,1013429776952729733),(1640,15235514564),(1641,6510329933),(1642,1026938368556441637),(1643,9298059812248247607377),(1644,572017631654699070),(1645,572017632325853246),(1646,1008926177124515936),(1647,262474421489161483201370275844),(1648,60480052158502),(1649,495452587550883862),(1650,122060220588179),(1651,55528894382100),(1652,8154384229017440518280),(1653,3959857172),(1654,1067474069577007261),(1655,1031424932129742981),(1656,10773389486384832880644),(1657,391847256133115929),(1658,1134991228871409788),(1659,963883583378350217),(1660,6778429448),(1661,1139547610426384585),(1662,262474119257666047147497807878),(1663,56629010030645),(1664,69827377815653),(1665,981897982156111924),(1666,37782953658532082238308398),(1667,123707407655065),(1668,69520245219352135872135302),(1669,1819512527802261548),(1670,76473782489603824013279389),(1671,981897982156128310),(1672,463918595744276548),(1673,423386197419933721),(1674,108307264643097),(1675,122604070223934),(1676,1135026966690889852),(1677,55530236583953),(1678,572010485164728393),(1679,549493036447842323),(1680,8449347462419258081413),(1681,1062975421308764293),(1682,1013431975908999325),(1683,572010484828921881),(1684,572010484829044758),(1685,100617461989529),(1686,1026921332502372484),(1687,9298172442926567202940),(1688,8191322743814277611670),(1689,4685936917166730846270),(1690,56631627276341),(1691,8560226109437932413073),(1692,262474420603564631530274086916),(1693,9371959419221405409406),(1694,1153061709118447799),(1695,1035947774888738918),(1696,4899242009),(1697,1035941177416278183),(1698,33551491928950896100589612),(1699,140754199961753),(1700,1153061708313157854),(1701,140200551743650),(1702,8412530502474114736151),(1703,68725651185700),(1704,12349513891),(1705,21103644623549703497431634078744125461),(1706,77078245408419437031456921),(1707,720660063086321797),(1708,1013429776953188515),(1709,1153061707239112815),(1710,76472675441733133845897361),(1711,39715351877986009869311786612503494798),(1712,105015642783906),(1713,77380587633858429484122274),(1714,71637415024765417651994760),(1715,1148541065248735328),(1716,6912868399),(1717,1008906931979452512),(1718,69827176153135),(1719,69825901387838),(1720,9408879922918737887377),(1721,7637857358011517993096),(1722,418877101442646084),(1723,136351724003460),(1724,76775349875234925918404774),(1725,76170886956403917052772485),(1726,8818579617206003564698),(1727,136349710737540),(1728,999895335752171670),(1729,1117016417277452433),(1730,47832447000596),(1731,136354543165644),(1732,69827243597894),(1733,76473745582598280105369652),(1734,84122774044726),(1735,76170886956420411942076580),(1736,9298203974172413362340),(1737,6789217066326187851933),(1738,1044962122310926447),(1739,463924093772226582),(1740,810732055700734004),(1741,1013431426018943123),(1742,40133852315665),(1743,1148554809681158351),(1744,1148554259522642124),(1745,815249950523097250),(1746,981896882443313287),(1747,70126184003803232857030790),(1748,70126220505421030774726681),(1749,572013784303591497),(1750,77078245408419437501218966),(1751,1143998428126150782),(1752,60150848751903525773131908),(1753,1135007721545826428),(1754,572013783363952662),(1755,40133852299281),(1756,1040432131183337622),(1757,6789226075724599992467),(1758,1148554806459515033),(1759,101165338640393),(1760,626473226892744839257891913916),(1761,7674777876553801015432),(1762,101167352160406),(1763,1153061709319823535),(1764,9445881522747860287661),(1765,77380587624830883626475607),(1766,76775977064535081310601313),(1767,9445872513895646904477),(1768,391858252457369607),(1769,8818584112558756855958),(1770,338959789750936134859105816130391221133365),(1771,55617339782617703566205010),(1772,9445854462108909502518),(1773,9187527987482803634230),(1774,53331213467665),(1775,9445881522748531531966),(1776,1153061709319626942),(1777,1121523316176986185),(1778,103915929772164),(1779,837764099563708551),(1780,423386199232012295),(1781,8560329705973257265287),(1782,9371990951566763212966),(1783,628945780137667664568038596744),(1784,981897982156275784),(1785,314468810091766577252182204436),(1786,98967590576263),(1787,8707908163813707776177),(1789,9445881522747927412910),(1790,1153061709319430239),(1791,828762947488784520),(1792,1121496923267866760),(1793,1148540514217820232),(1794,1144019320927797421),(1795,68917073734766663411753157),(1796,1044961022799061125),(1798,77380661434362019234201757),(1799,9408875428115539132518),(1800,9445872513899271258321),(1801,9408884439714383716527),(1802,9408965504507206820023),(1803,71334740861516989099909265),(1804,3557179437),(1805,572008833883742228),(1806,9408965513853659611311),(1807,9445881510652762808527),(1808,1121523314298626201),(1809,828748653367795848),(1810,75263933990460254728028184),(1811,9372067513853228646472),(1812,1130507972356915350),(1813,1026930669760225300),(1814,1022421581367271574),(1816,83021651173429),(1817,9335174025161019752520),(1818,262472608100405034158728986628),(1819,15053020599040118308930),(1821,633901772974231066042017513524),(1822,122106193731505509976342548),(1823,8117450187029408170116),(1824,1148557009844887648),(1825,8302034753246746378385),(1826,101167352012950),(1828,8523233532201361793186),(1829,77078356174457217930223640),(1830,8191286718314249896081),(1831,8301967182756507205777),(1832,127008962584740),(1833,62568921720526574835605640),(1834,1139536614974398628),(1835,860289795288826018),(1837,9408843893572164288564),(1838,1148557008704381090),(1839,1116978473051824149),(1840,76473708716141067909898262),(1841,9445854489055131861064),(1842,125908712800453),(1843,8412706209390170570952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739508,get4 s2739508 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739508 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237c39a85591b51 0x273c39c828f0e5e 0x1a26185893c851f 0x1fe047828f00fd) (w 0x3992047c49d146d 0x397437d428f883e 0x68a41ac7090dda 0x68e140826f0496)) (q (w 0x1fc41a808f0f5d 0x289a047c45501c2 0x20d6322848f187a 0x1f62512c5eb1c19) (w 0x38547334a3780fe 0xb44bf83211732 0xa62578c4331aee 0x17ac1798af1055e))) (q (q (w 0xd6c42a841f0ba2 0x115451b8e5f093a 0x32662d08e6495e3 0x1d6c663c0f502b1) (w 0xda578caf1199f 0xde21d843d0952 0x7be17981ef0531 0x63c6fcca390d8d)) (q (w 0x2f1c3dd88b9036e 0x174459682c90586 0x7bc6bb831b0862 0xabc393849d0bd6) (w 0x115472f8af10f22 0xc4c70e41ef946e 0x105c0c784311aba 0x14bc03180370d8e)))) (q (q (q (w 0x1e44393849d0bd6 0x3d406d80e3024a 0x397c57881ef0eb6 0xde0478455146e) (w 0x5644a1843709c5 0x7be3d9808f87ee 0x12741c98795139e 0xdc39680e10e12)) (q (w 0x1e521c9c07f08aa 0x1ecc04782a9134a 0x1fc1c98037139e 0x38404786f68727) (w 0x28de04787149173 0x2bc637d871b1449 0x1684705c4d51989 0x22e451b8a249c1b))) (q (q (w 0x273c3218af117b6 0xdc22a839301c2 0xe4e2c88898806f 0x1d0a22ac4991a05) (w 0x16442d748b9806e 0x31bc2bb8969144b 0x17ac38585f9103a 0x115251bc3f70e8e)) (q (w 0x371c51b8af18912 0x190c5ed87351c1a 0x22e44e787390e8e 0x2f245cc07f006e) (w 0x10ea51bc02d0052 0xbe43ea4e158832 0x35760c78d5c8fab 0x334c2718669156d))))) (q (q (q (q (w 0x2ade45c86e68cd3 0x22e44e788e10db9 0x1b3c3114e1d956e 0x177415489cf0dba) (w 0x12ac70e86d90ab2 0x1bac55b89cf0dba 0x392c27146239172 0x273c36e8e1d87ee)) (q (w 0x188c3218bdb0db2 0x13da311c8b9156e 0x154c1f38e6507be 0x274402283670ac6) (w 0x4240f2813100a6 0xd9e219830b06b6 0x27141b3819f0d8d 0xd9e219830b0ef6))) (q (q (w 0xd9c192874b0f75 0x1734210841f0616 0x1ebc247842d0866 0xf8c02843678c46) (w 0x4240f285530022 0x1d8c1a4831300de 0x173420f87270f22 0x188c1b38a1516ba)) (q (w 0x2f21b3c7430f5e 0xd9c15548b9813a 0x1d6a55bc623185a 0x42717c0eb1cc2) (w 0x38ba71cc3a707aa 0x1ebc3a18ab706ce 0x28ee51d874a86cf 0x4da55bc8b30e95)))) (q (q (q (w 0x6dc0828a7394e6 0x21e415285550f4e 0x1e9c2aa8dd49c5f 0x38bc3a8824b1176) (w 0x36fc4ff4dd5886a 0x27fe43c82a5020a 0x15343c3859118a5 0x1e9c28285551192)) (q (w 0x7340c986bf1176 0x27fc3a8824b123e 0x273c39c87b31baa 0x22ea1b3c62306ce) (w 0x93c01149ff8496 0x12245c04dbf84da 0x38be07a8ba49bab 0x622723c5d1052d))) (q (q (w 0x2847298181117a 0x392e07a8938917b 0x19636380650f21 0xe54729c41f0ba5) (w 0x98272cc1ab035a 0x38fa176c2ed05e6 0xe5400a800b0022 0x31ba71fc5871cca)) (q (w 0x10aa72ec5eb05ea 0x28143ca47178e2e 0x1efc64f86de9cbf 0x1a6a64fc7530f12) (w 0x170e0ea82870b86 0x202c48e83b10865 0xb64144469b8bd6 0x2812405c1d517ae)))))) (q (q (q (q (q (w 0xbc13d4a0583aa 0x9541508d2d16ba 0x6e418685129a5b 0x122424c8cdc8373) (w 0x39860ea88ec861b 0x399e0ea832f11d9 0x13d2734c3ff09e9 0x371c53b4e6b880a)) (q (w 0x11062dd844094ef 0x371e2eb8e0d0abd 0x1d44706c0f50249 0x1a44c187391632) (w 0x39b624e86fb0e36 0x123c70885c91429 0x30a62478c289cdf 0x28762f68a1d1ba9))) (q (q (w 0x399471f8c4b17b9 0xe541834bdd891e 0x38fe26184fc9897 0x1392707c4d51c1d) (w 0xfbe1f78e7188ee 0x2dba739c06703ed 0x2eac21681310842 0x40c07e83029ceb)) (q (w 0x39d65d58e750866 0x3ac6dc4e77831a 0x39ee24e8e749cf3 0xe0a55cc0df1571) (w 0x16ec6eb4e7d80ee 0x16ec3ee4dd7915e 0x17245614e7f915e 0x245a41dca3b1076)))) (q (q (q (w 0x39c248bc2a1020a 0x1a2c2404a3b87e6 0x22ec6df874a8903 0x93445d4ac3836e) (w 0x343624e8d0c9b7f 0x296a738c05d0e05 0xcd440f4a5b80ba 0x36fc4794e818b2a)) (q (w 0x3a0e2db891b0456 0x1c0c330841b0879 0x3a1e2ab83829d0b 0x14ac29685050ac1) (w 0x7dc1858577035e 0xd6c03389dd0b6e 0x19f6329867c9d13 0x3a2e20384011029))) (q (q (w 0x39ea746c5cd0a55 0x9546594e7b831a 0x3a3e00883069967 0x138c26f847114a5) (w 0x3a4e2c98c6c9d23 0x1f4274ac1930d69 0x7c18847d181ee 0x198274bc36506be)) (q (w 0x370a74cc0e301b6 0x942874dc38802 0x3a7631186e09d37 0x10341d583a70a49) (w 0x3a8600583069d3f 0x1b4c3708a050dbd 0xcbc49e4ea38db2 0x1a2619786889d4b))))) (q (q (q (q (w 0x49418887030d05 0x191434d4ea794b6 0x107c4aa4ea9891e 0x3aae08a829e92ab) (w 0x3ab60798337087d 0x21ea65ac41b1969 0x32ba757c0f3066e 0x25aa6b7c5931ade)) (q (w 0x19c43398657107e 0x20fe522827c8ce3 0x3174218496b8c32 0x163611085c90b1a) (w 0x318262ec1e51d55 0x3243ea460d8c1a 0x3aae26a864098c3 0x348a291c52304f9))) (q (q (w 0x21643a34d23838a 0x1eec50287c49d63 0xb8467f4eb38f22 0x1e2c39a87951d6b) (w 0x3ae62eb8eb29d6f 0x1e9a75dca050f7d 0x75475d88591236 0x3af646f87c89d77)) (q (w 0x1ce275dcebb0f52 0x3adc75d873d1d62 0x3ac675c8eb30c86 0x237425484a51d05) (w 0x47c17c8e8387ee 0x1ebc3a187bb0f22 0x1d3446f875e9d73 0x3ae443c88250ea2)))) (q (q (q (w 0x1cd2758c55f1d62 0x1cf43688eb99cce 0x3afe73387869d77 0xa04154855f10bd) (w 0x327a759ceb11d66 0xa040ea88591cbe 0x1f2424b86e0993f 0x399c36e4497993e)) (q (w 0x3acc75b84970f52 0x125e7588ebb1d62 0x327e3ad8dcb11b9 0x217c1548dfd11b9) (w 0x125c758855f193e 0x1bec24e869a993f 0x327c36e80691306 0x23c4704c9f9d62))) (q (q (w 0x37f66d587b291c3 0x23843d48e5f8f4e 0x1b9a470ceb1193e 0x3ac404788e391c6) (w 0x190c6fe4c9f91c2 0x327c3d487a70f5e 0x127441d48e191c2 0x1e2471580e10dee)) (q (w 0x12ac6a98df29077 0x20ec36c4c9f8f2a 0x327a41dc8e11d62 0x1b640db883b0c86) (w 0x1e1c3c4878d0ec2 0x3ac447087910f16 0x138c65187469077 0x1cd439783f711be))))))) (q (q (q (q (q (q (w 0x125c41d87430e72 0x123c7378c4e892f 0x23866d587d89077 0x20ec3248c4f8f76) (w 0x32743734c9f9d52 0x327e24b855f193e 0x175c0348cf90f75 0x19243228c4e9947)) (q (w 0x125c64f855f1946 0x327e2af8c9c989f 0x313e24b8c4f0f8a 0x125c6278c9f0f21) (w 0x313c64f8742989f 0x32043a84497892e 0x328e502875a989f 0x1c9c46f87d904ee))) (q (q (w 0x372c3ad42778f76 0x9dc3738e6109c6 0x9de19787af07ee 0x125c3f58bfb1d45) (w 0x250c3a84d538abe 0x9dc3f58d531cc2 0x9de19784970abe 0x328c42b8ac50dcd)) (q (w 0x1ebc3dd864f07ee 0x328e13b832f092e 0x250a471c8e30db9 0x238c72f8d53865e) (w 0x157c651864301a6 0x1d5213bc49704ee 0x1a42af87eb1c1a 0x1f1424b8bfb0dc2)))) (q (q (q (w 0x190c75e48e384ee 0x9dc3e287a911c6 0x202c2518c1484ef 0x75407a8d270f2a) (w 0x1b642af87eb0e9a 0x1e1c3c8849717f6 0x375a471c2770f16 0x1b64693874d0546)) (q (w 0x1e542af84ab01a6 0x1e2c3c388e30c86 0x9de24b82770f22 0x23843e24497944e) (w 0x192432287910f76 0x291a13bc277092e 0x315c72e44979122 0x1f6224bc727092e))) (q (q (w 0x1ebc1fb849711be 0x23f442444978f22 0x1c9c27184a31982 0x1ebc3ec85eb07ee) (w 0x238430e864e91c3 0x1d0c3bc8e8291c3 0x1eec3d7827711c2 0x1efa24bc4970f22)) (q (w 0x2a5c3a948e1952e 0x2c62471c069198e 0x238c4708a970e3a 0x387437548e380d2) (w 0x29da471c62311c6 0x128c6354a479212 0x16846f088b705b2 0x291c24484991be2))))) (q (q (q (q (w 0x1b643ca8b190e9a 0x188c24b88e30e2a 0x39b452348e384ee 0x398c38d86dd0f66) (w 0x9dc24b862311c6 0x1a6c6e3830c91c7 0x3a0c6f84a47892e 0x12646e38acf1a06)) (q (w 0x47c17c8bfb0912 0x291e24b8a470d36 0x1d1c3df89ff0ebd 0x238c5fd8d47148e) (w 0x237c6ec48e3892e 0x1cd2523c8bb0496 0x1e22523ca4711be 0x351c2558a4711ba))) (q (q (w 0x9dc24b852f0c46 0x349c3a64a4791c6 0x237c36c4a778db2 0x29de46f8a76982b) (w 0x291c5fd85db0546 0x313a471c49711c6 0x188c36e80691c1a 0x27fc3a84a479cc6)) (q (w 0x2fec6a38c4f8e72 0x125c47187a7148e 0x221453e48e384ee 0x9fc5e685d1085e) (w 0x17445bc827a948f 0xb34307842d0866 0x17741b38a47948e 0x125c471864304ee)))) (q (q (q (w 0xa9c1528c4e94fb 0x29f624b87a714fa 0x1d42627c2551619 0x1b740348cc7161e) (w 0x9dc3c38a7d0c46 0x29dc4704a7d892e 0x2f1c1d8896a91c3 0x215421985c90ba2)) (q (w 0x23824b5c49d059e 0x29dc3ca86eb00d2 0x32d43308e9091c3 0x12ac586805d00ae) (w 0x1d8437b86d90f2a 0x1a45864a778f1a 0x1baa587cc15161b 0xa8c53b8b0f161a))) (q (q (w 0x188c4b588e104aa 0x4e2470c64304ee 0x34a357c0530d5e 0x1d1a523c2a7148e) (w 0x17e446f89511d06 0x29de08f82f90c86 0x29da586c2a50265 0x238c53e88e1148e)) (q (w 0xb644b14a77892e 0x924125874d0c5a 0x1cd43ca84ab1176 0x23845238a770f12) (w 0x125c471864314fa 0x125c4e78276892f 0x185c2c68aa88c5b 0x7722c6c48f139a)))))) (q (q (q (q (q (w 0x49432d80f30ce2 0x23f44c3822901b2 0x14bc15682810b1a 0x1a43938779092e) (w 0x214438287910dce 0x77631682770c46 0x3ac07a86b90eb5 0x77452582cd024a)) (q (w 0x9dc31186e700d2 0x18b43c88497091e 0x1d6a0eec4971076 0x163637382299c1a) (w 0x1c9c47e8e790249 0x19c612a879100d2 0x2aa435cc1af03ed 0x1b9c034858d0ce2))) (q (q (w 0x9dc31686230f22 0xa44e88a348b1b 0x13da338c42d0b9a 0x1ffc59984a31c0e) (w 0x19c409880eb0206 0x173420f875b032a 0x9dc2168d2d16ba 0x1f642b18727091e)) (q (w 0x163431681dd0c8a 0x7743228367092e 0x77613b849709b2 0x9de2f482e50c4d) (w 0x8e42a483db0b51 0x18fc2e48e29089e 0x18cc2ec42e58c7a 0x2f6a2a4c7f9053a)))) (q (q (q (w 0x16365568ca70c62 0x27d22d4cd430539 0x147c52246718232 0x283449f8b090826) (w 0x159c2fe47eb8fd6 0xb6468b456d8ada 0x17f23fcc29d1a62 0xf04270483b9a0a)) (q (w 0xbe41e68d0514a6 0x1fd2470c73f023e 0x16f42f188e105be 0x2c842ff86011542) (w 0xa9c08f88a508f2 0x79c0758d808feb 0x15340e6804f0512 0x164439d85050a96))) (q (q (w 0x2fa4312892f0946 0x17841708a870e7a 0x1ce432381950e8e 0x1bbc3a288a50fea) (w 0xa9c15285d5023e 0x16760e7859c8feb 0x17fc0a482b10506 0x99c0da81b105f2)) (q (w 0x2386125826901ba 0x23842f2859d1221 0x6c413482f901ba 0x23861258267036a) (w 0x1c2429385e111fd 0x1bf437f86470a0a 0x2a6c0d788e10df6 0x92c45d85d504ce))))) (q (q (q (q (w 0x8fc4e948e199fe 0x16444ce8629047a 0x3ac0e688c10a9a 0x6543ed8bf7123e) (w 0x1ec43e385050c8e 0x175408f88e10f7a 0x1fd467f824b1176 0x1a3c23987d4847f)) (q (w 0x1c22470c2f90cb2 0x99a471c6fb0c8e 0x374072824b0346 0x2ecc3cb82df05b6) (w 0x92c5ff82690f56 0x8fc17088e30fea 0x2fd473249638baa 0x274e0d78266939b))) (q (q (w 0x13da506c24b0a5a 0x283251ac4bb0906 0x178c68283bd139a 0x1efc08f82f90bfe) (w 0x39924e6c5770efe 0x33442924a0d97da 0x11cc68283bd141a 0x15dc08f82f908da)) (q (w 0x1efc16d82df139a 0x28324e6c2e10efe 0x6c44268733077a 0x47c17c8267035e) (w 0x13147214a458fa6 0x11ec2398a449497 0x1efc4e6860108da 0x258c3d987db0efe)))) (q (q (q (w 0xb8416f82db11c6 0x1fd42ea824b047e 0x13145db84f6847f 0x38124b1ca0d11c7) (w 0x17f42bb8c5f03fa 0xb6454387550a0a 0x1dfc3a9875f0bc2 0x6544b18432939b)) (q (w 0x258c1928d8c92c7 0x1dfc3a98bef0866 0x191c3af89cd0eba 0x175411f875d0ea2) (w 0x8fe3fa82a7054a 0x79a4b1cd4518fd 0x27362a6854b009e 0x29161c4838f081d))) (q (q (w 0x17b45228b911c21 0x65c27a841f090a 0x174a53bc48509f2 0xa7a53ec1ab035a) (w 0x14f42834a9b809e 0x2c3e22385d30a7b 0x2ede293821f18bd 0x3922577c4bd15dd)) (q (w 0x31fe28285530352 0x18a2651c4b714ed 0x1032256c4ad0b32 0x2552653c64107aa) (w 0x44c18149558916 0x6c0914d178236 0xcdc476401b824a 0x35dc14f41db83b6)))))))) (q (q (q (q (q (q (q (w 0x6c330433784aa 0x342c1424d2d94d6 0x265e25f89969a17 0x186c30c85eb0c9d) (w 0x14142aa854a8c37 0x10bc22e84a09a63 0x12342154d818866 0x124415d4dc79cca)) (q (w 0x221215dc4f908ca 0xc1c22344658ba2 0xfec7444dcb860a 0x295e1f98a569bb3) (w 0x34126f8c5550a51 0x10fa6fec5e50bc6 0x14b2530c87b14c2 0x9a40d785bd11fe))) (q (q (w 0x6b42a748ff84da 0x381638c83450352 0x14a429383150b1d 0x2094394877f0e3a) (w 0x381e0d681a703fe 0x1aaa706c77f0e21 0xb6467f4e1199fe 0x381e2ad8e069c3b)) (q (w 0x1dfc38e85551b21 0x6b40d381ff0bf2 0x38ae20e8a7c9b23 0x4c35482a510e9) (w 0x1aa4086800f0012 0x21d600780090026 0x390e6118d910e3d 0x1c2c724c2a71aa1)))) (q (q (q (w 0x21d45d9872d1c86 0x39244ff87109c87 0x4c007800910ea 0x6a46e688c09cbf) (w 0x240098e11040a 0x373639682e1001e 0x1c6c3248bf31c21 0xb8472f871d1b9a)) (q (w 0x21d472487110e5a 0x1ca4009800f0012 0x391243acbb31c86 0x4c35482a51b1a) (w 0x1c4475a800f0012 0x4c004800f1c92 0x128c4d04dcd8e4e 0x392467f87109c23))) (q (q (w 0x3c00480130e4e 0x39163218dfa9c87 0x14ec2c88e110c7d 0x11d42fd4e11865e) (w 0x12940308d050fbe 0x16fc38d87dd03ea 0x14e432385950b72 0xcbc7088cb90a76)) (q (w 0x1dfc38e8e070d2a 0xb7c16d8e450e52 0x8140ea8e4305b2 0x1c6429787210e1e) (w 0x1c446e686a310ea 0x4c36787271c92 0x1aa22dfc00f0012 0x373435185bf1b7a))))) (q (q (q (q (w 0x2400787270356 0x37b22dfc6cf0026 0x6a45ed85590c86 0x35e23eec205035a) (w 0x18b42aa88c1104a 0x1c7c6c887290fba 0x1c6472487110b7e 0x6b40d4872710ea)) (q (w 0x2400986cf040a 0x17ac71545bf801e 0x1c7e2048bf88d9f 0x12ca3eec3a11ae9) (w 0xea41ca42c18582 0x17c472c44b389f2 0x21d623686008fbf 0xc2c2868bf98866))) (q (q (w 0x35d62c3852a8a1b 0x2a7a6bcc4230729 0x12544374d91867e 0x26ce24689b290df) (w 0x22b26e6c55b1189 0x149c2c781ad034e 0x1a9c367872c9c0f 0x3846582878e8d9f)) (q (w 0x3c00980090ef5 0xd2c6bc8b309c57 0x3c00480130aa6 0x250a598c1ad0352) (w 0x23c2df49438652 0x35e433d86a69af3 0x4c00488e508da 0x2aec3544d79801e)))) (q (q (q (w 0x240d5801305c2 0x2aee16c81a9001e 0x4c1518e670d51 0x381a721c00f0012) (w 0x381e0d681a703fe 0x1f7e1c783890fbd 0x23dc53e838f0bed 0xce2724c41d0416)) (q (w 0x2b86390870f15c2 0x295629b8a550a69 0x381a72fc683061d 0x1c3c5214e638ab6) (w 0x6f41364e6d8e42 0x6b40d38dcc9cdf 0x38ac6bc87151b9b 0xa8c69386a89cf3))) (q (q (w 0x2441285dd0e5a 0x3a0e715800f0026 0x4c73c8ad30d25 0x49a73cc00f0012) (w 0x3812744c0e300ba 0x1ca2751c5590c46 0x38ac73186931cda 0x240098d790e2a)) (q (w 0x39143964e6d801e 0x3ac610282d905c2 0x3a444c084a70d9d 0x92c32c80031476) (w 0xd41428d2d14d6 0x4c1448123024a 0x1c84387800f0012 0x3a8c7418e048d9f)))))) (q (q (q (q (q (w 0x38ac6bc87150ab2 0x164c58d4d2d823e 0x2c6e390870f10ca 0x17ac2698d911855) (w 0x1a9c58d872d0c86 0x3b407a80f10cc2 0x1c3c75886cf01d6 0x39e47158d790e2a)) (q (w 0x4c7368d2d0d56 0x3912076c00f0012 0x34b4715820505e6 0xfcc01e8ae081e3) (w 0x336c2da85350a6e 0x12b43fd85930b72 0x35e4078872d10ca 0x1aa47368d2d0d56))) (q (q (w 0x3c004801301da 0x28c2e48e58807b 0x3140618855011a 0xf9c3768053031e) (w 0x138c07081250d62 0x1c642558df31266 0x1cb438882431576 0xa7c72282a301d6)) (q (w 0x1aa401e82d9190e 0x7fc7368d2d01da 0x3c00481ab0026 0x1c8438782050352) (w 0x10ca01ec5bf1c56 0x12dc2fb40ed8922 0x107453e820b1c92 0x1b3e5ff899c81e3)))) (q (q (q (w 0x1bb62aa88c10a9a 0x6a42a686cf0a9d 0xf438d8205035a 0x1c861d484f88d9f) (w 0x17c40b684b3136d 0x18fc3fe86390892 0x1cb2259c647097e 0xf438d84b3153a)) (q (w 0x1ca45e98b308967 0x15645a6834b0966 0x1c6c37686930d9e 0x6a40d68205007a) (w 0x12ce00780090026 0x1b3e1028c490b55 0xe540b6849309f5 0x1b3c4cb85a113b6))) (q (q (w 0x81437686491946 0xe560d481ad0aa6 0x1ca427dc59116b1 0x1a4c2598553072a) (w 0x8140d681a90dda 0x24009803d0e36 0x13ec3494395801e 0x81401e871b0dda)) (q (w 0x2400981a9035a 0x33ec31644b3801e 0x6a437684b30e52 0xf438d8205035a) (w 0x1c2a102c3950e32 0x21d427a44b39aa2 0x15e43bf84b30baa 0x1a4c31683d90e52))))) (q (q (q (q (w 0x15542ac835307a2 0x1c64102854d0aa6 0x1c6c0d681a9072a 0x3c0048013007a) (w 0x356426384f48353 0x2ffc3ef855f10ea 0x7544d6872d0c8e 0x1c6c25982a30d52)) (q (w 0x4c0d486ab007a 0x15e4284800f0012 0x1ca470682630e52 0x6b600780090026) (w 0x9f43538c0105ad 0x6ac00981ff1c86 0x82c0d3800f0012 0x124461041a78b7e))) (q (q (w 0xf438d81ab8c8e 0x816070898683ff 0x69c38881ff002e 0x398c34a81a90d56) (w 0x4c0d6871d0b7e 0x191c2ed800f0012 0x196a00bc03d0e36 0x21d427c41a783aa)) (q (w 0x341464381970baa 0x1ac41e484a3095e 0xb6416e82e30d52 0x2a1c61189f11cfe) (w 0x5c078872d0e32 0x1c747318e070d2a 0x1c6c3878729035a 0x4c0d486ab007a)))) (q (q (q (w 0x157a00bc00f0012 0x3c63248c9d1852 0x19240d6cc29144d 0x6a41ad80f083ff) (w 0x3c601e871b002e 0x3c438a8dcd144d 0xf438d80170c92 0xf624184f8802f)) (q (w 0x4c00480170ef5 0x154c3554009801e 0x41c4314017839a 0xc1c1828a7e81e3) (w 0x2aaa105c0090353 0xe560048307060a 0x23d44f68591002d 0x2418283090c52))) (q (q (w 0x128c6e5401785c2 0x82c3518009002e 0x16aa00bc3950d52 0x82e2a7854b0472) (w 0x2cca1cac4bf088d 0x22c0af44b38ab2 0x1a562ad88fa89f7 0x241838303085d)) (q (w 0x1ac610e899e8d57 0x31d2367cced0a56 0x301a387c4c5032a 0x12dc60347df897a) (w 0x265e2dd843c90c7 0xd2c2e984690029 0x3154554499f8a0a 0x29f628281c51a46))))))) (q (q (q (q (q (q (w 0x182613a86090a55 0x10c42e4841f1b81 0x29fe311827515da 0x2aa66328421057d) (w 0x31fc2d28e6514fd 0x1c9c2f785ed041e 0x1684247864e9557 0x147c53f86190c2a)) (q (w 0x7942a9854f0a42 0x1414555898f0ef6 0xab413a81c1038a 0x1c9c6b083368a3f) (w 0x7143bd81e5066f 0x2aae2f88e5294ff 0x23ea53bc64514ed 0x2b861bc8abb992e))) (q (q (w 0x19b433981f9037d 0x3d407786530cbe 0x49c09280390042 0x6fe034865b03ee) (w 0x7e63c78ad90cf1 0x19b607f81090d4d 0x54339c00b0d55 0x12e458dc40518ce)) (q (w 0x191c27c8ca509fe 0x308603688b89663 0xc641c18a750a59 0x18042bb85790f7e) (w 0x29d44438e2694eb 0x11b41ad84831a76 0x2214656842e94eb 0x1f263ac27f1893)))) (q (q (q (w 0x107c1b484b31c72 0x10b421981210b9a 0x11b42ac85dd0546 0x1f6c26c84970fb2) (w 0xec45af85d686d3 0x10b421988070b92 0xdd46d78134900f 0x30cc0178521148e)) (q (w 0x14861538bfb01a6 0x10b4523c4f10c99 0xa9c5b082790ba2 0x26ba5afcbfb0a42) (w 0x14841538b7d148e 0x2d865af827317f6 0x10843518a4716f5 0x30ce5bc85dc948f))) (q (q (w 0x2d840e28a47085e 0x8745fd8521054e 0x30cc219452196be 0xa9c5af821d0a42) (w 0x29d45c945218e8e 0x1f6c0fb80690f2a 0x291e37581af143e 0x30cc219860f0c99)) (q (w 0x87413a8273148e 0x1f6413a85db0fb2 0x291e23a84e484e7 0x299c2688c0b0d45) (w 0x230c22f8adb1cca 0x2de428d85d70ba6 0x10740e081c5085e 0x13643d282e70cf6))))) (q (q (q (q (w 0x1f2473387948a37 0x1f4c52187be96bf 0x399c3e44b618f02 0x2d842848bf31c4e) (w 0x1d7c3ed89450bae 0x2516138851b0546 0x14145a7860b0a49 0x15645ed81c10632)) (q (w 0x137c51d8980969f 0x17409180d90cb2 0xda438481f700ae 0x1e043e98b4f12d6) (w 0x1e542fc80f5035e 0x7540f84369998e 0x25141b487c9169f 0xa8c138875f0a36))) (q (q (w 0x1d1c29086eb035e 0x26940ac879486d3 0x1f6407a8b4f0f92 0x10744ca8c748a37) (w 0x25163d282e70bba 0x146c3ec893b0ebd 0xda437581af128a 0x1f643a3852104e6)) (q (w 0x15e45cb87c884e7 0x35043ca8e27134a 0x146e6a0879486d3 0xda650f83690fb5) (w 0x2e5a4a2c1af1a81 0x6b43ed8b618af2 0x1e547138bdb0f92 0x6bc1b485d5128a)))) (q (q (q (w 0x48420f8d3a835b 0x2e5c3e48875085a 0x29d461e43698af2 0x32743ed83690f7e) (w 0x146c37581ad035e 0x148437582730f66 0x72a0d6c7d9035e 0x9ce2198c3d005e)) (q (w 0x9cc2478a750fb5 0x98c37589450f2a 0x1c2407088d086d3 0x7544b6451b8dd6) (w 0x12746a787da8a43 0x146e23681af0a36 0x7be375836903dd 0x1f640f7867b0f49))) (q (q (w 0xbc21941ef8a36 0x234618c8bbc86d3 0x146c13981ef0f29 0xf5c05d41ef84c6) (w 0x167c2da451b818a 0x1d7c36581d507fa 0x195c35081050326 0x7c40fb80dd006a)) (q (w 0x1c2400583bd04da 0x1e04326849d0932 0x107c2ed801909b2 0xda42178139026a) (w 0x195e0d78027005e 0x389c468c8d11785 0x7ca4a2c5090f2a 0x2da44d341f383aa)))))) (q (q (q (q (q (w 0x1d7c43c8c490ba2 0x36bc09a805303e6 0x6bc396894506b6 0x195c0e589c30f92) (w 0x6bc48241cb84c6 0x195e2658a7083e7 0x72c15281f30ebd 0x1cb60ea82868397)) (q (w 0xda24a2c77f0fb5 0x29ca4b6c02713f6 0xa944b68877032a 0x1ecc0d7875f1a8e) (w 0x1f640f781f30396 0x7be254843e8397 0x7ce20e802f085d 0x39920d6c1cb0359))) (q (q (w 0x1884225845b07b2 0xf7c22341cb883a 0xf7c22648778a96 0x37ac59949a787b6) (w 0x126c245800a93f7 0x249e1a5892694eb 0xda424684830015 0x30ce066815e9727)) (q (w 0x2e02643c0e104d9 0x6341114c978906 0x58415b81668447 0x7b44be8130856f) (w 0xe641884ca380a6 0xe6625b8a708623 0x3992656c5051be1 0x122c2164cdb8996)))) (q (q (q (w 0x2f0c2e685289a5b 0x2e2a6a8c3190ab6 0x27445f88bd045a 0x141416a8d30917b) (w 0x1d4743835885ab 0xf2c31248bf800a 0x37401c88e117d2 0x9a4142847b0042)) (q (w 0x92c44f88b104ce 0x35661708bdf0bc2 0x1ec23f2c7e5038d 0x1f6a6bccc1f16ae) (w 0x36466bc87b3143e 0x10b421784f10f59 0x36be67f87c68f5b 0x92c45d87bd1386))) (q (q (w 0x10b40148a329b83 0x12440768b7b0272 0xb846e04a338336 0x364650f84d91b22) (w 0x287c6c88d070eb9 0x37060ca81389b23 0xdd40678c4904f5 0x4cc5bd81390606)) (q (w 0xdd6216842f09e2 0x9ec5bd8b7916b5 0x1744210830712b2 0x32243d6437586ea) (w 0x17741bac37512da 0x1d144b6cbfb0f5b 0x2d6e50f87291b22 0x18e4148853f13b5))))) (q (q (q (q (w 0x18fa4edc4bf0c7a 0x27d41ca8b4d0522 0x2f6c4ed85c91872 0xe565ab84bf0c8e) (w 0x229a338c5c90ce1 0x2d5c338863d0522 0x1282338c4bf0c8e 0x2a4edc387071e)) (q (w 0x340a4facadf067e 0x2b7e22d83d30752 0x1aca5fec31f17f9 0x120c68184030fe6) (w 0x2f3c27c8735091a 0x308c3a384c710da 0x1cf46c8c1d5032a 0x120c6814dcd97e6))) (q (q (w 0x17e43fa8dcc9bd7 0x123c71d8d8a9b9b 0x13e26c5c1950c92 0x37342488bfd1002) (w 0x1d1408f88a5032a 0xf9c2db48019b16 0x15e454e874710da 0x362c3a288010e76)) (q (w 0x100c68148018bb6 0x36443974dcd8812 0x36465f9873d1a8e 0x362e6c88d8b0e89) (w 0x164c0ea8ce1113d 0x192461187449b23 0x37c66c586470e8e 0x14ec0e68723150d)))) (q (q (q (w 0x37ce2c9852f1456 0xb6414c85d116cd 0x37cc39b8a87021a 0x37c439788a5152a) (w 0x1d143238747023e 0x2fa25b3cd8b0c92 0xada6f8c6210946 0x37ce04883230d9e)) (q (w 0xe6468184951be2 0x66c28287450e16 0x3044599834b020e 0x21e428286470e8e) (w 0x1fd408f88a50aaa 0x19245b3873d1386 0x7f44e64c119b16 0xd4c29383db0b1e))) (q (q (w 0x13447d831d159a 0x37c6003850513f6 0x14146f884951be5 0x1b5462a8c32892b) (w 0x1f9465685270762 0x13424a8711019a 0x155443c850513f6 0x1cf44e187f50336)) (q (w 0x30446c5864916ce 0xdb44678352819b 0x23ec09889d11666 0x66c2aa88790a0a) (w 0x2d9c39e89c30fea 0x3346088d8b0c92 0x13c0fe86ec86db 0xc541d8835318be))))))))) (q (q (q (q (q (q (q (q (w 0x12561c385050aaa 0x82c24a8c191709 0x362c323836d070e 0x2d9c39e85050aaa) (w 0x3824098436d9822 0x1fd40cd80cd06da 0x1cf42aa85051386 0x3366c5864916ce)) (q (w 0x19241b6ca9d0e89 0x2ffc2eb84958e8e 0x233e3238e1e8fcb 0x12525b3ca9d0e8d) (w 0x2004066873b0c8e 0x122424587f4819b 0x1cac6ee86b2892b 0x1fd619483dd07a2))) (q (q (w 0x2e1c32685a10aa1 0x1acc1fc89dc9003 0x1ce439b862d1002 0x1cd43fa81070e6a) (w 0xc94016831b1a06 0x10bc44284950616 0x140668739085a 0x4b42eb88791b32)) (q (w 0xe0a24ac5dd0256 0xd4c1908bab0752 0x27ec03e83db1a06 0x12542e6841d083e) (w 0x1ce42ee8879025a 0x12566cc8005019a 0x20843facb710d65 0xf741e889db1003)))) (q (q (q (w 0x1564236800506a6 0x20024eec0cd0e72 0x154c14a864107c2 0x329a1f0c0cd0e72) (w 0x154c1f0829515be 0x3341c389db0b42 0x1cac3fa43e188da 0xa54320817d02de)) (q (w 0x289406687390aa6 0xf8468183b70752 0x15e44ee8d1d0e8e 0x173420f862d0e8a) (w 0x110c21787370b92 0xfdc2aa873b1b32 0x1ce424a85590e6a 0x16ba1f0c46d019a))) (q (q (w 0x116c58347f58af2 0xc84581840d08be 0x1d1c214802d0052 0x27143598d991a3a) (w 0x18b43a287f50b22 0xfdc23683e10616 0x33439c85590e6a 0x200624a85550e76)) (q (w 0x2e1c26a8d490aa5 0x66409c82a50baa 0xa4002880113b6 0x366468e8747005a) (w 0x1fd42c889c50d66 0xc2c39b862d0e8a 0x1cd41fb846d07c2 0x1cec06687390ab2))))) (q (q (q (q (w 0x276a016c4950aaa 0xd4c46b83dd1042 0x18b44e286b3005a 0x155400280cd0e6e) (w 0xc2c24a85590e6a 0x41c6cc83e10642 0xf86255843a805b 0xa542a9832906bd)) (q (w 0xf843a385a11d56 0x1cdc18583211a06 0x172420b85cd083e 0xb4216867b0866) (w 0x12542ac873507ee 0x3ac06687391b32 0xa561ac8ce8805b 0x18a417081050e5d))) (q (q (w 0x230a24ac5930956 0x1c44397842104ba 0x14c03a806f1676 0x33439c8495026a) (w 0x1d1c284852f0a0e 0x12563a285db183e 0x12ac24a8e7f0e69 0x33439c8c1f0e8e)) (q (w 0x2afc31c44958e8a 0x12642448d0309aa 0x18b62f58643100e 0x75431689ad0e8d) (w 0x1d1408f8495114a 0x9dc4798b6c892b 0x18a42cd859910ca 0x12ac170889d0d66)))) (q (q (q (w 0x156439788250e8e 0x1cf4016849718f6 0x33439c8731092a 0x233424ac5090e8a) (w 0x77224bc745183e 0x115472e462d97b6 0x33144b484cd09aa 0x156c39a8c910b22)) (q (w 0x1c2c06688250e72 0x1d1432184970e76 0x2f3c75c873c88ab 0x1cec5f984550da2) (w 0x11563a28643092e 0x399468184990855 0x190c5eb8de10992 0x112a24bc41d0e8a))) (q (q (w 0x19c414887391286 0x125c5d986d10552 0x175c20e855b0e6a 0x125e3a286430bb6) (w 0x1d1432182a90bb5 0x14f422548019766 0x200414582910ba6 0x190c2ed85d70bd6)) (q (w 0x125e24b841d0e8a 0x132468184990859 0x107424b8bd71bc2 0x1a6a24bc7450c86) (w 0x1d143218de115e2 0x1a6e22a872e8a7b 0x125440580f50da1 0xbcc39748018e8a)))))) (q (q (q (q (q (w 0x168439e88011187 0x1cec24b873707be 0x382c3a28af10a7a 0x1a6a400c74515e2) (w 0x14f4400890910ba 0x1cdc3a286430e16 0x115439b453d892e 0xbcc6f04455892e)) (q (w 0x1a6e3218af1092f 0x21745eb8de11cb5 0x1a6c40e89090b0e 0x1c2c29e84550e5e) (w 0x11563a286430c3a 0x19d425385e7115d 0x1d1229ec6850d0e 0x7343e6469b83fe))) (q (q (w 0x18a416c87e7053e 0x200625187e795fa 0x229c39b84ab0fcd 0x11543a387451002) (w 0xf9c60986b28fcf 0x10fc27189330652 0x43c39b86ab0956 0x1cd40758119022a)) (q (w 0xc6c0398da69003 0x177c457481d800a 0x2bc45f68d02919b 0xe041c183430626) (w 0x1acc40e871100da 0x1ce4271893307ce 0x132c4fa844a903b 0x26b620e8c35114e)))) (q (q (q (w 0x12ac466898f1039 0x1f9c2ea89ad0e6e 0x141c34d87391002 0xaa439a87450e16) (w 0x1cf422a8747145e 0x20762e68bc28fcf 0x1d143f3855b1192 0x4644d647e78e6a)) (q (w 0x1f9c03f8737119b 0xaa436887470e16 0x1fe22a87450e6a 0x128c25586b70e6d) (w 0x33439c82e113da 0x229422a87470e7a 0x1cea35bc07f023e 0x18a42c88b8f092a))) (q (q (w 0x47c45282e10956 0x11543a380cd0e72 0x1cdc0168ad4892b 0x1cd403f86b7092a) (w 0x125617089ec80ff 0xa7235bc4ab0f99 0x7344f682d91002 0x1cf424a872f0d6e)) (q (w 0x1d1c2558735134a 0x1fc50f873908aa 0x1c2c46647e78e8a 0x200452e872e9003) (w 0x1f9c39b89950e76 0x1fc4d2873d145e 0x1cd422a87470e8a 0x115446f874680ff))))) (q (q (q (q (w 0x4446e5445580fe 0xd923f3c621022e 0x224420e84470652 0x26b603483f71003) (w 0x1fe22a873700fe 0x1cdc03f81070da1 0x2bc433d407f88aa 0x1d1420e807f17a2)) (q (w 0xaa203fc4550e6e 0x1ce222ac1070232 0x17f203fc07f0d36 0xe543a3869b8bc2) (w 0xd6c066855f0552 0x175c03f873b0af2 0xf9c60186b2872b 0x28bc2da8c530982))) (q (q (w 0x2fcc15486710e8e 0x340a1cac0cd072a 0x19c620e883715de 0x1cf44eec9d500fd) (w 0xa7c4378d42944b 0x6242e8887107ba 0x1cbc08c8449089a 0x2a1c0c882d905c2)) (q (w 0x22c2437c73d00fe 0xf042bf82c108e6 0x1cc443786ef0b62 0x10d403f84d90e7e) (w 0x1672437ca25145e 0x32e466f487184a2 0x2bbe1858442944b 0x174a29ec53d14a9)))) (q (q (q (w 0x10bc22f81cb019e 0x72e282841d085a 0xd565a18bad06a9 0x16602f80590cb1) (w 0x190252ac10714e1 0x1ff43f64af19afa 0x2fcc0a8873a960f 0x1acc39a89f10e7a)) (q (w 0x11b46818dcd07fe 0x1fc2f084ef0752 0x1cea5c3c4830e86 0x1fc2368bcf110e) (w 0x1ce25f6c74309de 0x3d44614c038906 0x311c35987351b3a 0x300c6818dcd07fe))) (q (q (w 0x33436884ef0752 0x1d0c39c8b870e8e 0xf541e88b069187 0xd6c5a68bfe9807) (w 0x30445f687349823 0x117c5d68b430c72 0x230c39b8c031a06 0x1ce42778b870e8e)) (q (w 0x230e3a183a915be 0x230c56fc3e718ad 0xc642e686949187 0xf9c27246959786) (w 0x2fb633f8e96970f 0x23de1c784b711ed 0x1d0a3cfc5930f3d 0x27d41bc4c1180fe))))))) (q (q (q (q (q (q (w 0x314260ccc350632 0x1d45b74c338816 0x311e2fc8c1096df 0xa6a63dc06b1171) (w 0x1d1a653c25d0226 0x2fa43974ce99766 0x128c2fc864d1a8e 0x18740668107114e)) (q (w 0x1cbe3a1807f19d2 0x2f6c33884b710dd 0x19c62ed83950e6a 0x1cf4517881f0e75) (w 0x1cd2517cbdb0ab6 0x1b442eb8a2f02b2 0x3ac60283290e5e 0x237439a4a2f914e))) (q (q (w 0x128c4ee873d0ab2 0x175c3388739145e 0x19ec1d78dea8ce3 0x193420e8927085e) (w 0x187403f85f90ce2 0x19c4437864c875f 0xebc30e807f0bf2 0x19c425189d48ce3)) (q (w 0xebe03f83af0e7a 0x692338c41d162d 0x122c4a941438286 0xebe1d78742834b) (w 0x302253c4a70cd1 0x17c46154669813a 0x27761928ac092a7 0x28be1d784d30e8d)))) (q (q (q (w 0x18f4637823d116d 0x191c1ca4b178bd6 0x303c39c439596ae 0xebc3a38743072a) (w 0x66404c4c0f8e6a 0x16aa615c0bf0186 0x345c56a4c6f847a 0x12ac1df4ce98636)) (q (w 0xacc10b8e56877f 0x30862038c209a07 0x1be2639cc730775 0x1cdc68ec6db01c2) (w 0xc3e00f830e9a87 0x22061a983d91101 0x1ba436480631675 0x32043ae8bfb032e))) (q (q (w 0x35262788bdb0f8e 0x1ba26bec0e11105 0x35243a28d7d16a6 0x3464248870709e2) (w 0x27da6a4c48d0906 0x109c4474d8b8692 0x9e41498662884f 0x8f414f429384aa)) (q (w 0x223e0f089a30cc7 0x10842e989291bd9 0x81c009850504aa 0xafc15c82930402) (w 0x95428284210ba6 0x149c112827c8527 0x78410782bf8382 0xa4c00982550a0a))))) (q (q (q (q (w 0x24342f680149253 0x268c1c5842c9347 0x44c06883530ba6 0xafc1078e13111e) (w 0x24a42a7854d07b6 0x141400680130526 0x25bc18140d184aa 0xc140e282938a52)) (q (w 0x14142a6854b03ca 0x1aaa1c5c00901a2 0x2172149c293038a 0x223c14f899d057e) (w 0xa4c0f2854f009a 0x2406882550a0a 0xd444fb40d18716 0x161c42e85f68717))) (q (q (w 0xaf61c482bd0b16 0x35d2490c4231241 0x24a60e2800b0646 0x33bc1508dbb1b61) (w 0x12ec66449a384aa 0x43c18249f78282 0x358414f804d1993 0x35d612a81c50382)) (q (w 0xc9453e8c2f0865 0xd4c1c3810f060a 0xa5c14f8275009a 0x155c12a850505de) (w 0x242a189a30aaa 0x29f466442ef81a2 0xa7c0268353070e 0x268c2aa855704aa)))) (q (q (q (w 0x2417788fd0a86 0x24f43c84c2f81a2 0x894295830b0dce 0x30bc159820f0382) (w 0x15542ab850505de 0x242a189a30652 0x26411842ef81a2 0x242a18d748133)) (q (w 0x954177827d01a2 0x30be6ba852a85df 0x348c22f83b50015 0xaf46174cc993ba) (w 0x319414f899f063e 0x174c66483050226 0xbbc1a8834b083a 0x2412a85050a86))) (q (q (w 0x134c2fb42bd81a2 0x107418f84310932 0x134400a42ef88d2 0x2aa4227846905de) (w 0x174c15e811318ca 0xbbe2828255083a 0x9f430383b518a9 0x150e4ee81c51a46)) (q (w 0xa7c1ef863718dd 0x46c0f2844f0aa6 0x150c17780168c0f 0x141420e85d30c0e) (w 0x9f2177c2bd04aa 0x198a2a1c1c1059a 0x9541078c7f03c2 0x1e420f0c2bd0012)))))) (q (q (q (q (q (w 0x2f840e686e70cb6 0x25642a182a10bee 0x3194554846903c2 0x3442aa855704aa) (w 0x31fa234c505131e 0x181e15c820f13ce 0x16aa234c10f08d1 0x326231bc5f7071e)) (q (w 0x7942a986370be2 0x8943048d230606 0x8040e0827d0596 0x2412a850503fa) (w 0x1dca112c469057a 0x31fc1078e550b4a 0x17b42f785430a3e 0xaf400482550a0a))) (q (q (w 0x155417787a10542 0x29f419b430381a2 0x15042d185f70712 0xaf40048c7f041e) (w 0x9f219bc0d10aaa 0x89419b82b914fe 0x3442aa82a10606 0x141412a85d308d2)) (q (w 0x25643038278844b 0x95428285d3044a 0x10ca112c2bd0012 0xb5e16b8c550936) (w 0xb5c4948e551d1d 0x399400482750a56 0x126430c42d7883e 0x71408a83068607)))) (q (q (q (w 0x279c2d282d704fa 0x141463f81e1041e 0x11a415e800904aa 0x14240df41e1844a) (w 0x1e443bc82630a5e 0x1b9c06885550aae 0xbbc06885550f42 0xcde0e08c7685af)) (q (w 0x154c2d5885d18b9 0xaf4004825503ca 0xcdc0f08207070e 0xb5a19bc505063e) (w 0x89419b830719de 0x31ba112c4690012 0x9f216bc0111556 0x954627851f11fa))) (q (q (w 0xbbc3d08009057a 0x15542ab879100d2 0x178431242ef81a2 0x16843ec82ef0fae) (w 0x95416c823d05ae 0x7942a98591044a 0x3442aa82bd0a0a 0x4215ec25518ba)) (q (w 0x1b9a16bc5a11556 0xaf60688555057a 0xa84177c10913bd 0x78215ec255057a) (w 0x29f413e8589058e 0x1aac67781c51a46 0x9542828225057a 0x34623480d10aaa))))) (q (q (q (q (w 0x2fa0f0c1c11615 0xc0a112c0a30806 0x149215ece551bca 0x11a62c583379cca) (w 0x266a28fcaf9041d 0x79415285550a92 0x11a40084541809a 0x384c28f85050d56)) (q (w 0x1aac02681e50012 0x2f41d984308a3f 0x152627684eb09d2 0x2042a48e550ca1) (w 0x174412d820f0482 0x38a414f86410c76 0x34428281c710ba 0x150402480450022))) (q (q (w 0x1aac0f2804d0012 0xaf2040c51f0a7e 0x2042c580d10a0a 0x1340f28e290022) (w 0xc7c63942bd8d56 0xaf432884eb09d2 0x141471486410c76 0x794026854101a2)) (q (w 0x2042c5851f0a7e 0x20617986ab0022 0xee41d983ad18e5 0x162c5c242bd876e) (w 0xa7c6d8885d055e 0x240688e6508ca 0x1aac026801103ca 0xd3c5df40818102)))) (q (q (q (w 0x305c65643ad83ca 0x15542828e65066e 0xc546b28b84876f 0x14142aa89d10692) (w 0x147e3238c808773 0x196229fc8bf038d 0x152652d85418152 0x190216ac55505a9)) (q (w 0x16262ef85b917ce 0x1dca2f7c1951c01 0x61a303c483091a 0x123c1864609827e) (w 0x198e2638d66861b 0x29da336c10d0cd9 0x132c52a49298972 0x50e12f81429337))) (q (q (w 0x393a12fc19912b9 0x1234735499f832e 0x279e3248c2893bb 0x233a211c42310c5) (w 0x133c60148638986 0x69620f81a4919f 0x1faa50ec4891439 0xd2c43b47eb8c86)) (q (w 0x29562678b0690ef 0x1bb24f0c18f13c1 0xcac0f746ed8a0a 0xcae17f8a2c83df) (w 0x37ba516ce250dcd 0x36c1354a778012 0x1a661cd869884d7 0x19e253ec2fb1d4d)))))))) (q (q (q (q (q (q (w 0x8740b34a7f9ada 0xada554cbc1056e 0x19ca555c6d519da 0x278a57cc141027a) (w 0x114c2ff49e383fa 0x10245674b078bc6 0xde2585c4ff194a 0x1f41a085a50d3e)) (q (w 0x874018469f8ab2 0xea41d382b702ce 0x5462f08150977f 0x35443cb8ebf0f51) (w 0x7141928443195a 0x2f9e1da88fa9783 0x3082601c5050866 0x1c543d64c17811a))) (q (q (w 0x1cd45fd8735054e 0x130439089b68e2b 0x1eb666885288e43 0x61a610c2c9178d) (w 0x30a609e815f1a06 0xc461b2831106c5 0x3ac08285210eb9 0x13340c6883886c7)) (q (w 0x17c41d48d189073 0x131c436898b09f2 0xb641708bb90fb6 0x154c3e34c2f832a) (w 0x34641ea83d119fe 0x3462637c5c70be2 0x31bc31c83d50906 0x131c43684f90752)))) (q (q (q (w 0x30bc48881cd032a 0x31be5fd807e985f 0x1ef201ec4bb0079 0x12543e388bb170a) (w 0x34643ed83ab074e 0x13e465284a3098e 0x1c03d4c738496 0x1c3c0c181310576)) (q (w 0x34641eb84031772 0x34bc63984e70752 0x351c3ae8195007a 0x1e5ad82a70e8a) (w 0x18fc467816d09f9 0x12342418b4d1a32 0x30144538c0b06d6 0x2ffc25f86470cf6))) (q (q (w 0x13e41d484fc8577 0x139e2de8bf086d7 0x1ef2467c97f076d 0xa9c3a289ff17fa) (w 0x12ec2628d1916b6 0x2d3463586e8969b 0x128c26387db05c2 0x2ee666386e8969b)) (q (w 0x2ee65dc82a716b5 0x27fc3de8bf31b5d 0x1d1417084d9047e 0x152c6d74c6b854e) (w 0x175468c83d107aa 0x13e41d385cd083e 0x1244076842d09ee 0xa9c3a28c6b0336))))) (q (q (q (q (w 0xaa21d3c2e1169a 0xa041d38b4d9772 0x1ba46798744874f 0xb841d38b5b1772) (w 0x31bc1b18c2e874f 0x6ac00343638c8e 0x123468c400790da 0x19c67c87bc9773)) (q (w 0x1e4c3e386c917e6 0x1a746978363199a 0x21b408180fd007a 0x351c2ed875d0256) (w 0x3462003c00718de 0x266c39089b707a2 0x1d72078c19501e2 0x1e4c5ad82a5074e))) (q (q (w 0x1e8c00387db1a5e 0x1e0ca803d01e2 0x13f425d84c51771 0x1e0ca800709fe) (w 0x482078c0750261 0x34d43c987c71a5e 0x149c3d187bd074e 0x2aa433d85cd083e)) (q (w 0x66c248842d1556 0x8fc2ea875d0e8a 0x1f6c5ad82a5054e 0x1e26c80070c8e) (w 0x484216841f1a5d 0xa142c884e686c7 0xd0414481cd0aa2 0xb84241848d1a32)))) (q (q (q (w 0x156400386e901ea 0x1e4c1b183a70f26 0x2ce43e34721874e 0x1c37480f50e42) (w 0x3ac418472185c2 0x19ec2418bb89063 0x10746c887c7124e 0x2d32390c7210f46)) (q (w 0x1f6c15d87a30502 0x34624dbc0070e42 0x120c2468d2f1c7e 0x191c4db87931662) (w 0x1ef24dbc7210fb6 0x1f1c2c98a5d132a 0x29765ab87db134a 0x19ec587848315e9))) (q (q (w 0xa14251807f0492 0x1f1c4e187ff17ee 0x1774418865b03aa 0x1e4c1d387a3083a) (w 0x2d5c3ed82e114ba 0xe9e00386e9136e 0xaec6bc8b4d0f45 0x1c26c87210fb6)) (q (w 0x17c468c48318502 0x131c613898b13ba 0x35240ea828905b2 0x2f3c5ed87bd0f8e) (w 0xe9c39087db0c8e 0x1ba407a88310f26 0x1c843ed43a7800e 0xaee1d387a30576)))))) (q (q (q (q (q (w 0x242a1d3c06303e9 0x1a415d875d0d72 0x1c863c980070dd2 0x1a43908cf90e89) (w 0x1e4c3de80070dd2 0x262e08a89de9063 0xa644dbc2d91add 0x2744db818893bb)) (q (w 0x277412e869d13bf 0x39fc36484a3032e 0x270c3ed87c713e2 0x36cc3c9883116ae) (w 0x29e24eec2bb0eba 0x27c425186c9032e 0x22b42c74a5d9cfe 0x1bb40fe8c5f038e))) (q (q (w 0x1a7452e87c70aaa 0x173c12e828b051a 0x27746d987930e42 0xa2e15d875d1062) (w 0x155444781e50dd9 0x1f1c4db8a5c8ddb 0x26142b2869d0dda 0x1c843a288310516)) (q (w 0x36cc00386e90f26 0x196a145c2bb0eba 0x34f41798e29039a 0x36cc14587db0c8e) (w 0x1ba43c982bb0eba 0x12444bf428b800e 0x1d14418828b130a 0x1c37487930e42)))) (q (q (q (w 0xc4633e83108517 0x1d7414587590f45 0xa8c6e2428b8576 0x1a763238c328cfb) (w 0x1f1c376c57713f1 0x9b40d78e510a5a 0x156c5ff87db0632 0x1c8644187bd0516)) (q (w 0x95409180eb1689 0x1ef44d287c70b26 0x147c3ed82a3132a 0x1c8400386e900fe) (w 0x1c8615d875d0516 0x242c3b7802f06f5 0x2cdc2ad82a304aa 0x1c1c2488baa9063))) (q (q (w 0x1c374874501c2 0x20c4447c7210516 0x20c614582bb0eba 0xffc4478b931215) (w 0xa2c15d875d1062 0x20c615d875d1b66 0x10cc3de830b0829 0x3843838491187a)) (q (w 0xa2c00386e90e8a 0x20c433e888f8e42 0x269233ec2bb0eba 0x12441b148318546) (w 0x20c43a280e10e0e 0xaec3ae80070dd2 0x1f1a003c7210516 0x1ef21b1c007111e))))) (q (q (q (q (w 0x1f6c4ca8593103e 0xca41b1851f0546 0xa2c00387c70cfa 0x11aa003c2bb0eba) (w 0x2e42145c141090e 0x2cca1b1c41f0906 0x2cca235c5cd0aaa 0x504578448786a6)) (q (w 0x1d44e5467d8be2 0x2dac67a81368e43 0x14c03386c90326 0x18f209bc2a703ea) (w 0x1982418c5f1099a 0x237c3c9488f836a 0x26165b18cf4915b 0x3a424dbc1330272))) (q (q (w 0x196433089cb9302 0x17445be40038006 0x26944e189dd95ee 0x29e615387d694bb) (w 0x6546e089850265 0x26da4c2ca790f62 0x283c39049b794f2 0x24643204721826a)) (q (w 0x138c25587db1452 0xa546c04a0f99ae 0x2eac18d89a513b6 0x64c4c284d9141e) (w 0x4a40b7812b0206 0x41c3d1816d19ea 0x4ae3eb89b7031a 0xa564df80271911)))) (w 0x29743e381d5026d 0x1c843c987d7052a 0x4ae53c812b026a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614238553306228389439828675220520964),(3,138555177050236),(4,163),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,118207298977924),(13,1677901829),(17,2804229396311583113222),(22,9187518979187594682420),(27,76473081297118850762317849),(30,140752589643936),(44,14647043593583743614985),(50,1117002668414541833),(62,9187550532977523703905),(63,136901278269492),(64,5172586446448372684998147017162884),(71,53332153016345),(74,108313439240333),(76,515044717905919163514049593476),(83,8523413693230765957263),(84,5838675975),(102,1121520014354227252),(104,127008962437301),(105,136904768397465),(106,116010960257179),(116,1459210814321369092),(118,15101100189),(120,905311496300576901),(125,84023517582450822507331602),(144,1121523315573915849),(149,1135006622168350775),(161,14429937811),(166,101165607100566),(168,69827377799260),(172,4899151894),(181,1004423675800428684),(187,67405289009711401925705864),(209,2150150837085366486082543669100548),(210,137453853434013),(211,56629748228121),(212,9408807840581996822660),(213,140204444491933),(214,17047003262),(220,55531914469381),(223,30831298140841090050588697),(227,98967590576260),(228,125355869642884),(229,69823915677937120580886660),(237,463918594066161671),(238,139103523373143),(240,9335083949869669720237),(243,100067236438150),(244,126456052433063),(245,126455515504774),(247,436896997912944662),(249,14429757573),(252,14905541226990418739244),(253,1769972931565568044),(255,16980582625),(257,77078245444448234050519202),(258,40135731421209),(260,68726389776437),(261,9371990951566763475142),(262,4685909891719534927897),(263,102266259734690),(273,999920074092650643),(274,8301967175058919096456),(276,1116992768984686600),(277,5369094183),(280,7674620241769743351944),(285,3959857188),(287,77682782190751096599945312),(290,123159329702032),(291,15302459539),(303,8117414155484079988869),(304,837769598330101906),(309,29139474259987),(311,1491011),(313,120959769411749),(315,69825297080375),(325,9224385468831423414429),(327,125908243038405),(329,70126147164347283568476294),(330,101167217582213),(347,76170444013856571874582668),(349,1135044010395533367),(350,1031448573240574093),(351,8560320698772861894829),(352,262472306053458114634320543810),(353,626473226191728011716364353693),(356,1139514621251829917),(362,1121527164602982526),(363,77077839584555615481380999),(370,77380661294731186580938902),(371,1026920227353051161),(373,140203706269883),(374,1148522920420991122),(375,8523224525002509590663),(380,548888),(383,6308945987),(385,1139548160517578940),(386,896305396087570564),(387,950348591616016516),(388,124804368744580),(390,139103053660256),(391,1459208065542299657),(392,247610073336125439753148481540),(395,923348437818286213),(403,1026932878649892996),(405,14647138180724011745284),(406,56631426146377),(409,463924642588180487),(411,8707908163813708087502),(412,12027664488512367419398),(413,98530332314965985953374214),(414,12027736550504854511622),(425,963883583378350214),(426,77077507502626044510847176),(427,1035945575462789254),(428,1035945575865442438),(433,125909182669001),(435,9372085527155850346583),(436,14765301893),(437,1153045214564819104),(438,1135006070667518004),(442,77682081106389356502073497),(450,15053020595190753755202),(453,8560329705974398378119),(454,932334193106534532),(456,572024229798355023),(457,1148555358832615535),(458,77078208492409442982764596),(460,123709756727446),(462,307042379224654327991964811308),(463,1605725),(465,1837521980321546309),(467,2550341649),(470,9408879933364500881543),(471,118209580621876),(475,616563963479792805475801006212),(476,9187519006129119633543),(479,69825498636367),(480,778319),(481,1040449724912705683),(483,139103120875677),(484,69824827482185),(486,1842030525603495980),(487,68726389776452),(496,572010484829143062),(503,53331481927709),(521,1148557009912176828),(522,56631627382837),(529,123709756727431),(531,1017935026518900883),(544,553994437052121110),(545,1761476),(546,122608969900183),(554,118209916600471),(561,9298019301845659697308),(562,1679539),(563,1794203),(564,70126147164367627486863533),(565,75264155698213046371926150),(575,262472305979671133941301526556),(576,307041169708493860410606764060),(579,574474002033391397288128462982),(586,69825901346871),(587,1153061709319626935),(591,9445872513899338244253),(595,980486898419940576773024530461),(598,69825498570814),(601,75264155684696749931675782),(602,311992929976338370547801489474),(619,14093885562),(627,69826370789427),(637,6936754982421794078865),(643,15436906723),(646,68726255296549),(650,55531578957860),(653,7637744768020833730696),(654,120952588001302),(655,1148554809278128309),(656,56628540252182),(657,8744788123567508594866),(665,56630218121255),(670,172881721430969245290078217458623403589698),(671,311734209167718168643649464681595873304729),(672,14647106643978526801924),(673,1139536611954278573),(675,1121523862779134005),(676,14647106643978795294738),(690,12282208403),(693,250093509938992624270833991716),(694,1024107),(695,572025879065796681),(696,8523726907),(697,69825901371465),(698,43985364615193),(706,307042076661112988414421516332),(708,9408839381171007447110),(710,9408961000907109638327),(711,138554371571884),(718,262463237744594294381683556356),(719,110621361574200783258705973),(724,569514685130579030131716055190),(725,139654017433774),(735,1335320),(737,463918595274366998),(759,1121520014555553928),(763,1144052860663316666),(771,136354543149262),(772,8191210155471317213326),(774,77682819007702244307476660),(781,9335169523762027266236),(783,67627414970435),(784,8523395679379461947524),(785,1139537711398584407),(790,9445872513349716836439),(794,69827176415279),(795,9372081034555299414190),(809,1751936540138848260),(810,391858252256043033),(811,14698602646),(812,1787965337157812228),(813,4899258393),(814,1144013269787967508),(815,1823994134176776196),(816,1842008532686258180),(817,140202699489376),(818,3318031),(820,7674638256168252833927),(822,824242854582845526),(823,1319590975911280644),(824,15503908999),(825,981897982155833478),(826,14499618272979467206722),(827,1783483730447679532),(828,1819512527466643500),(829,1802455),(830,77077507502626042832748701),(831,3252549),(832,3318085),(835,3252551),(836,887265757279887385),(837,12876304794493026664514),(838,14942340130748496445506),(839,14610298737421724516418),(840,131407076245695),(841,1026900988382969956),(842,1135044010664624329),(843,103915929854108),(844,307041169708493862060008423452),(845,8523849836),(846,1148554809278275729),(847,628948804112657879697423106145),(849,1143994578694602878),(851,963850593599782998),(852,819735405523927094),(853,9798992004),(855,828746445954875401),(856,990887036851585181),(859,572013784035156006),(860,1351688),(871,69219342092158518741434525),(874,16913375373),(875,684627416702812184),(882,15053106172381042032706),(886,15905841255),(890,1008886589873487968),(897,15089828501747556081668),(903,1013423726082072711),(904,810728206269186100),(905,8389435472),(906,9187491968584946090036),(907,8744783632613741494404),(911,1013431975707648145),(913,828762947891437631),(914,47832447205383),(917,62870046267194771252543621),(918,56628540227606),(919,118209580834868),(921,125907236061309),(928,8389492795),(932,1153060609606910157),(933,6778552373),(940,15101255863),(945,1139534414273069190),(947,262463237560086321246666539012),(949,3911007010341976702982),(951,1026921882258391177),(953,136354073264332),(954,391843405828898823),(955,8389435428),(957,136349240836228),(959,8389435445),(961,7268841412844082880644),(967,1819524075560099884),(975,69825901150270),(982,1044961022396891300),(988,86321931624583),(993,572017632728301606),(998,69825901346854),(1000,14647106643980540108804),(1002,1033125766064871882756),(1006,51132458672198),(1007,1013428127752904839),(1008,9408956496205822992537),(1009,69827377741886),(1010,9187523507528045207604),(1011,1040453574143000708),(1012,68009752131199995640807559),(1013,77078356174431381488050338),(1014,1148536116574019782),(1015,463922444504735766),(1016,68725987065933),(1017,4899258385),(1018,68726859538512),(1019,131401304367238),(1020,64986552030355444596727918),(1021,69827176489022),(1022,1153061708313116883),(1023,69825297047574),(1024,968327251567910920),(1025,423386197889835030),(1026,2056412),(1027,140754468937948),(1028,34088551882774),(1029,77078356174452266839236630),(1030,140202162667673),(1031,84122774044758),(1032,1013428127551529110),(1033,14094508165),(1034,1144034165945630846),(1035,29140413816857),(1036,981885336094474395),(1037,1148557009912430812),(1038,15369789641),(1039,60480052568134),(1040,7674552683927042113669),(1041,123705327009928),(1042,140204713124072),(1043,17114521750),(1044,1148519072331514006),(1045,1148519072331612310),(1046,1049422282772512792),(1047,9187519004480523280566),(1048,140754602909886),(1049,572017632124526614),(1050,140204712927433),(1051,123709152665801),(1052,9408825870374407446678),(1053,37783433273877998686650414),(1054,122060220735623),(1055,8744783623816171921586),(1056,69827176415287),(1057,7010469897823791005838),(1058,14765629641),(1059,139100570427549),(1060,1139548157295468624),(1061,905331839077220404),(1062,262470492037476332793191841836),(1063,1116993323170717828),(1064,140754468380829),(1065,86321931550855),(1066,16980263069),(1067,140200014946457),(1068,572013784035156023),(1069,8117490733720645378193),(1070,1148522920622260386),(1071,1148557009912398008),(1072,109961364504585),(1073,9408961000907780808911),(1074,69825498669118),(1075,950360688727212182),(1076,9335052421375286984858),(1077,828762946816860199),(1078,1153061707440586905),(1079,616563661100781968573464567860),(1080,262463237633895815540916764676),(1081,60480052420678),(1082,14832083052),(1083,8560329705974398599375),(1084,136904768413849),(1085,495452589698629654),(1086,3691421716),(1087,68727664812061),(1088,77078245336349749439611014),(1089,6778429460),(1090,1720525),(1091,8389435484),(1092,69827377766429),(1093,40136872173576),(1094,1941614),(1095,15089733919009360986118),(1096,14966071376),(1097,13758963869),(1098,1148531716178313370),(1099,113260906021007),(1100,1148555359906676919),(1101,1026938368556441620),(1102,110511187476625),(1103,69822679760934),(1104,8412404431376664789092),(1105,14832083066),(1106,1121498015665127448),(1107,14899929238),(1108,990895282853224595),(1109,8560320698774472663204),(1110,9298059802902398771287),(1111,69827176489054),(1112,8523849820),(1113,1802309),(1114,990912327162527901),(1115,1153061709319880926),(1116,7674566190327542120583),(1117,6778429490),(1118,42207532655818064186526375102639046791),(1119,4645201700444790253693602452676741),(1120,1121523316177813670),(1121,121510062096436),(1122,1044961022799585444),(1123,136904768413877),(1124,9335174025162966974665),(1125,1144038015242321948),(1126,1139528916715102370),(1127,616563963479801819272192827572),(1128,1044961021121691780),(1129,563000534513197081),(1130,1605779),(1131,1008921229187940551),(1132,572010484829143110),(1133,77078245444448225459585062),(1134,6510329929),(1135,69825498636361),(1136,20771337599837721755763337266649415684),(1137,8302025738899525206166),(1138,6510313545),(1139,16845348956),(1140,14094467165),(1141,1351718),(1142,391851654179504153),(1143,1121523862779363480),(1144,16979828883),(1145,32946955232168386186657838),(1146,69825297047590),(1147,1035951624051941576),(1148,262474420603587145679784525828),(1149,9298203974172413624516),(1150,1139514621721690274),(1151,8560320682276428357652),(1152,631416522429119541329473060934),(1153,9298203974172413624453),(1154,3691421732),(1155,11990861078954968186946),(1156,1153061709319733421),(1157,136901480063140),(1158,9335097462319832735945),(1159,1040442027123286151),(1160,34088551882790),(1161,262470492037476336092465086468),(1162,76774980719648480066453646),(1163,100617461973145),(1164,1957968),(1165,6778429478),(1166,9445872513899271258316),(1167,69822679785510),(1168,1139534965237276850),(1169,1026920778988101686),(1170,631419243840446821342454792354),(1171,1040455223410835663),(1172,140204712927451),(1173,2150185509078721687468452836917285),(1174,8389607469),(1175,8389607525),(1176,140204712927415),(1177,6510329873),(1178,9408839379524223475862),(1179,1026930674592751688),(1180,1677901841),(1181,136901815623861),(1182,40136872591385),(1183,1121499673590669476),(1184,53331213467656),(1185,109407917121561),(1186,1144052852273750069),(1187,125908847091913),(1188,1148555359906676799),(1189,563009333827960900),(1190,851279847053607069),(1191,62871559003799854209179781),(1192,9482747975546707083364),(1193,9445881510103007060174),(1194,17114554525),(1195,68725651185684),(1196,101167217918125),(1197,109960827248721),(1198,8117414157133615865989),(1199,1121500773102297238),(1200,9335097462319832473764),(1201,17614360275002762773107341820304703492),(1202,1026935627428962436),(1203,14430027926),(1204,1153061709319880894),(1205,139103523217565),(1206,9187491959790732853401),(1207,1044961022799282309),(1208,1720413),(1209,47833453846550),(1210,963880277191737369),(1211,68725986951197),(1212,1117010917370028164),(1213,563003283292266521),(1214,83016819294246),(1215,15369732229),(1216,119687567288493311217205314),(1217,29139004497928),(1219,4899151892),(1220,109960826658825),(1221,1040432681274720391),(1222,60480052568102),(1223,137454121574547),(1224,69825498677335),(1225,97867072192659),(1226,136904567234744),(1227,67625804152854),(1228,68725986893853),(1229,14698602649),(1230,139654017376430),(1231,1013423728363749521),(1232,463922444504735782),(1233,69218345801337105405984921),(1234,136904701452472),(1235,131406069620886),(1236,60480052314167),(1237,1012666085185398941849200246788),(1238,118204010143769),(1239,6789217068524942598277),(1240,67627347927110),(1241,1153045213423935648),(1242,69827377872990),(1244,905324690909896837),(1245,1071983720074371111),(1246,576949881706115761722038304918),(1247,14093983877),(1248,14765072517),(1249,136904701681848),(1250,4899504145),(1251,8781474434586324025489),(1252,8523251547150365376687),(1253,1010278759624158793230117781533),(1254,8781695141208057626798),(1255,139104932913377),(1256,1044962122310688903),(1257,11073396786),(1258,69827377815646),(1259,6789226060328819548254),(1260,69827377856604),(1261,1135030266232430748),(1262,1026930678552764548),(1263,4503091118163310555190002923003977),(1264,67102135271651103778979985),(1265,138551150108828),(1266,1031425481885761669),(1267,139104932896993),(1268,633902378285772162791825047709),(1269,828762948898250902),(1270,69825901346878),(1271,8523669584),(1272,69825901174801),(1273,8560329696077853819015),(1274,8043748802220925706402),(1275,8302021207809422663822),(1276,8523710567),(1277,8560329705973257519255),(1278,828762948696850495),(1279,6778445877),(1280,68726255329297),(1281,8117414159882596360325),(1282,463926292795433015),(1283,1139540462862303355),(1284,11879694501),(1285,8781650092015966797969),(1286,125908847018181),(1288,1121500773102297223),(1289,900803498022150168),(1290,16980386002),(1291,9150657041529354633318),(1292,1040455772025438319),(1293,136901479891097),(1294,1153060608466002139),(1295,139104932864184),(1296,9445881505701738938530),(1297,15302172813),(1298,2150190460839210870385627783020548),(1299,140754468765921),(1301,8486403092793753395252),(1302,8301719449588602568728),(1303,122609976377396),(1304,574464933503090080909326614660),(1305,1013411082101039257),(1306,123709756670112),(1307,7674732831760427630725),(1308,2416123921),(1309,6510190621),(1310,1153061709118554287),(1311,14647012062339038109700),(1312,7047444454062500708488),(1313,563008234316374082),(1314,120410550632592),(1315,68725986951245),(1316,130307430064260),(1317,1013430876330262673),(1318,140204511453359),(1319,14966071369),(1320,69825901404215),(1321,15053020599039849799746),(1322,9445881514500583710918),(1323,60479918317645),(1324,138003139313814),(1325,1946361861),(1326,1121523313157775492),(1327,9408654724793481052317),(1328,77380661420770396583018518),(1329,3557138452),(1330,107),(1331,118209647976595),(1332,69825498677339),(1333,34088551653395),(1334,1153061709319692478),(1335,9408956492909435797708),(1336,122060489285782),(1337,828750302635278372),(1338,121509860581509),(1339,76775607926961384499323016),(1341,108313439338637),(1342,30226355566146061607313416),(1343,122106193803569701688131628),(1344,56631426072631),(1345,7674777890300112208007),(1346,69825901404230),(1347,69827377815614),(1348,1148536116574019785),(1349,139102315454665),(1350,16980336850),(1351,8560329699926614810820),(1352,136354408882380),(1353,1117010919182401686),(1354,1121522214787014809),(1355,55531847360520),(1356,55531847360537),(1357,7342659925882862485639),(1358,8523849829),(1359,118211393142934),(1360,8389361723),(1361,1044949476249239685),(1362,1761373),(1363,1117014218254172317),(1364,9298149904034756296861),(1365,9298226487219660783773),(1366,127008492937417),(1367,109414628007944),(1368,17114521783),(1369,1135029716073300092),(1370,59380540940356),(1371,14764777525),(1372,168797668150216573936684183444274720972806),(1373,9298203974172413665476),(1374,8523702366),(1375,131398552559671),(1376,14765711556),(1377,454905348638547974),(1378,43985364631577),(1379,68727664844845),(1380,68726725320772),(1381,19949194611138482535448580),(1382,108312969494662),(1383,1026940575633997924),(1384,77078319285482020820205758),(1385,6778200069),(1386,127008023060630),(1387,118207567093831),(1388,69825297104943),(1389,1135030266031128732),(1390,8412683654554367066212),(1391,14832771169),(1392,76170886956420412210725060),(1393,1044945627756765193),(1394,981902380337037398),(1395,1148548762098712766),(1396,968389382095954055),(1397,8191322725117680476198),(1398,139104865722574),(1399,1761349),(1401,56628540227631),(1403,125358420066436),(1404,927853683961716870),(1405,16039813193),(1406,14831853662),(1407,68725987065885),(1408,8412697195593711812805),(1409,1026940575902449864),(1410,122408425186410819356295234),(1411,8389386331),(1412,1148557009912430780),(1413,633894217187858479556135624804),(1414,1121496923267866774),(1416,138001058799780),(1417,70126220933327874010955926),(1418,1040449725516660871),(1419,9445881522747390787746),(1420,9408979025199076122786),(1421,1013429776953229513),(1422,14430052485),(1423,1044947826981871749),(1424,8389361709),(1425,68726725287965),(1426,68726255525917),(1427,8412679177889485864985),(1428,118211594543305),(1429,144296838723706290810476723457673614475268),(1430,1040432681274720431),(1431,8560226109437932347527),(1432,9408960997608910299296),(1433,8560329705973257519238),(1434,70125962683406745123029128),(1436,56629010030614),(1437,6912663560),(1438,6789217068525882196125),(1439,1117012568382750917),(1440,1144052860529148088),(1441,140202431144134),(1443,8412683654553561759844),(1444,9408961004756541432034),(1445,1076486768202145926),(1447,6912663588),(1448,53332622778385),(1449,1153045213558153369),(1450,69826236964944),(1451,140204444491960),(1452,8389509221),(1454,16980385988),(1455,76775275948592059533156377),(1456,68726389776420),(1457,6789217058628868055173),(1458,633902378359536630985406341254),(1459,1144013269788041268),(1460,828762948696744071),(1461,828750302635237509),(1462,7248551953),(1463,7785431311701242953865),(1464,6510313489),(1465,8486470663288422318214),(1466,1035946125218201747),(1467,101165338599559),(1468,128106326491301),(1469,101165808427143),(1470,1026921882258391172),(1471,9335178527112722612397),(1472,14765744324),(1473,6789122479188201316485),(1474,1121526065091354820),(1475,14026547292),(1476,9187519006128649724039),(1477,7305658333200229924999),(1478,855785096552300583),(1479,1121527164602982497),(1480,125908847050953),(1481,123708883902597),(1482,118210789040263),(1483,59380540940324),(1484,1004423673720004748),(1485,53332488708183),(1486,68725987041367),(1487,68725986926665),(1488,1126026915805282482),(1489,887312493034512518),(1490,29139004497942),(1491,122060220588185),(1492,9445881505701805949078),(1493,14765596805),(1494,122060489285767),(1495,1013431976714698897),(1496,9408884439714182586569),(1497,17114521753),(1498,9445881514501254799550),(1499,8707908163813707776141),(1501,8412544059460740653206),(1502,8560320690527531335812),(1503,5111684741020732039568157238689925),(1504,616563358832248884098415124505),(1505,15369650377),(1506,1153061708313141438),(1507,1139548160517439645),(1508,69825498636355),(1509,69822679760918),(1510,1121499673456427161),(1511,140754200338633),(1512,118211594543254),(1513,16980304077),(1514,16980304029),(1515,1148557009912316094),(1516,139644487000131),(1517,140754200355017),(1518,9445872502354197823694),(1519,30240126771225),(1520,1148518522240155798),(1521,140202162643094),(1522,9187518998432538239112),(1523,76171071437373599133704388),(1524,69827377741879),(1525,15101255833),(1526,14647165198473687015494),(1527,14832099453),(1528,69827176546359),(1529,140754200355045),(1530,1843419),(1531,69822679785494),(1532,13154361452),(1533,140754199945369),(1534,15369773261),(1535,140204444549345),(1536,15101255837),(1537,9298226493820153667780),(1538,14899929286),(1539,122060220809351),(1540,122060220784775),(1541,14899929223),(1542,69827176489015),(1543,118210923233332),(1544,12080611380),(1545,936859236700397701),(1546,7379382246452679598104),(1547,7564070381717485133959),(1548,626467786025530756280291500194),(1549,140204713017569),(1550,76775608134141813517041800),(1551,140204713124024),(1552,9335178530957926088861),(1553,69827377815607),(1554,139645426655299),(1556,549698878387692531539994853516),(1557,4219246330294658315468693994274948),(1558,123707407409302),(1560,572025878663061559),(1562,139102650998985),(1563,1035881795063144486),(1564,138003609215111),(1565,123709488177287),(1566,15369732297),(1567,1802387),(1568,77078245372382394145046678),(1569,15369576595),(1570,1013430876330598560),(1571,16980017204),(1572,128107199135909),(1573,65894242622850078675615876),(1574,140754468610253),(1575,828762948897021960),(1576,1153061707440586897),(1577,7382573073),(1578,138554371571901),(1579,14831853648),(1580,115461875048528),(1581,887310291930628229),(1582,1040435979809603719),(1583,8707908163813707776172),(1584,1033125767164584837124),(1585,981897982155882520),(1586,99516138307731),(1587,1013429776953188487),(1588,77380661434355418943291554),(1590,69826371084375),(1591,1153058404073177140),(1592,20771662150582959212619514817561116678),(1594,8597128604234179608757),(1596,124809670926537),(1597,7674566194725924208775),(1598,16040902799),(1600,140754199961781),(1601,1677885457),(1602,1040449724912951449),(1603,29139474292761),(1604,116010826244260),(1605,9335097462319832539309),(1606,15369691337),(1607,1044961021792952484),(1608,7382769737),(1609,53332488560657),(1610,591805464999363113124680351878),(1611,15101288644),(1613,47833453633555),(1614,139104932921569),(1615,9335174024063388229832),(1616,16846127300),(1617,5903647184569969713161),(1618,1153045214430617760),(1619,968375087236694163),(1620,16980386007),(1621,463918595274121235),(1622,1121523316177797284),(1623,495452590436966473),(1624,495452590638293065),(1625,9408979012556504359093),(1626,51682885181459),(1627,549711270910478341008260219022),(1628,47832447107091),(1629,13503584176538181550119),(1630,140204377366732),(1631,9482775003198496850098),(1632,1148555359436914863),(1633,1008890439305035872),(1634,1148557009912447198),(1635,47833655205913),(1637,2576128491667288936085707345477676),(1638,1013429776952729733),(1639,1116992768985079833),(1640,15235514564),(1641,6510329933),(1642,1026938368556441637),(1644,572017631654699070),(1645,1031446924644434117),(1646,1008926177124515936),(1647,262474421489161483201370275844),(1648,60480052158502),(1649,495452587550883862),(1650,122060220588179),(1651,55528894382100),(1652,8523364146487838040226),(1653,3959857172),(1654,1067474069577007261),(1655,1031424932129742981),(1656,10773389486384832880644),(1657,391847256133115929),(1659,963883583378350217),(1660,6778429448),(1661,1139547610426384585),(1662,262474119257666047147497807878),(1663,56629010030645),(1664,69827377815653),(1665,105016045478050),(1666,37782953658532082238308398),(1667,123707407655065),(1668,69520245219352135872135302),(1669,14905446623357744545814),(1670,9335178526560819085469),(1671,981897982156128310),(1672,463918595744276548),(1673,423386197419933721),(1674,108307264643097),(1675,7932987261437885997188),(1676,1135026966690889852),(1677,55530236583953),(1678,7895909108658213396501),(1679,549493036447842323),(1680,8449347462419258081413),(1681,1062975421308903557),(1682,1013431975908999325),(1683,572010484828921881),(1684,572010484829044758),(1685,100617461989529),(1686,14698561693),(1688,1121527164602982598),(1689,4685936917166730846270),(1690,56631627276341),(1691,8560226109437932413073),(1692,262474420603564631530274086916),(1693,9371959419221405409406),(1694,1153061709118447799),(1695,1035947774888738918),(1696,4899242009),(1697,7896017197252722999317),(1698,33551491928950896100589612),(1699,140754199961753),(1701,140200551743650),(1702,8412530502474114736151),(1703,68725651185700),(1704,136904567234724),(1705,463924093772177433),(1706,77078245408419437031456921),(1707,720660063086321797),(1708,4686036002953455116317),(1709,1153061707239112815),(1710,9335043388883439165585),(1711,39715351877986009869311786612503494798),(1712,105015642783906),(1713,77380587633858429484122274),(1716,6912868399),(1717,1008906931979452512),(1718,69827176153135),(1719,572013783363952702),(1720,9408879922918737887377),(1721,7637857358011517993096),(1723,136351724003460),(1724,1148554806526181472),(1725,76170886956403917052772485),(1726,55528894210073),(1727,136349710737540),(1729,1117016417277452433),(1730,47832447000596),(1731,136354543165644),(1732,69827243597894),(1733,8560329705973458854023),(1734,84122774044726),(1735,76170886956420411942076580),(1736,8523669559),(1737,6789217066326187851933),(1738,1044962122310926447),(1739,463924093772226582),(1741,1013431426018943123),(1743,1148554809681158351),(1744,1148554259522642124),(1745,815249950523097250),(1746,981896882443313287),(1747,70126184003803232857030790),(1748,70126220505421030774726681),(1749,572013784303591497),(1750,77078245408419437501218966),(1752,60150848751903525773131908),(1753,1135007721545826428),(1754,572013783363952662),(1755,40133852299281),(1756,1040432131183337622),(1758,1148554806459515033),(1759,6778478645),(1760,123707407409288),(1761,7637857366808617689224),(1762,101167352160406),(1763,8449622215535994978509),(1764,9445881522747860287661),(1767,9445872513895646904477),(1768,391858252457369607),(1769,8818584112558756855958),(1770,16980336836),(1771,6789226047682825142359),(1772,136354810372113),(1773,9187527987482803634230),(1774,53331213467665),(1775,9445881522748531531966),(1776,1153061709319626942),(1777,1121523316176986185),(1779,837764099563708551),(1780,423386199232012295),(1782,9371990951566763212966),(1784,5111741694122365018695336990007429),(1786,98967590576263),(1787,8707908163813707776177),(1788,136349105815577),(1789,9445881522747927412910),(1790,4612240021110173220910),(1791,828762947488784520),(1793,1148540514217820232),(1799,1148544363783618662),(1800,314468810091802611547632033836),(1802,51683154124822),(1803,71334740861516989099909265),(1804,3557179437),(1805,572008833883742228),(1806,105010273116213),(1808,1121523314298626201),(1809,828748653367795848),(1812,1130507972356915350),(1814,1022421581367271574),(1815,391843407708004377),(1816,83021651173429),(1817,9335174025161019752520),(1818,262472608100405034158728986628),(1819,15053020599040118308930),(1820,1076480171736342663),(1822,122106193731505509976342548),(1824,1148557009844887648),(1826,9408979025202230313134),(1827,950363987329343654),(1829,47832447000593),(1830,8191286718314249896081),(1832,127008962584740),(1839,1837510434241421316),(1840,463918595073040409),(1842,125908712800453),(1843,463918595274367001),(1844,9445746397716005118153),(1847,55528894136325),(1848,15089828501747556081673),(1849,4899242001),(1850,990902429813047449),(1851,990902429813022873),(1853,1139521217516249241),(1854,8560226109437798195345),(1855,572013783833829449),(1856,56631627538511),(1858,123615875104352918053109764),(1860,3556974597),(1861,9371927889075674161278),(1862,1062975420302393508),(1864,15053020599040118112285),(1865,69825901322327),(1866,819743653135564816),(1867,11953940563712092479558),(1868,15089733919008555704326),(1869,486444291670188037),(1870,9334863232799689334808),(1871,70126147164370926223081672),(1872,65894242622850079749456006),(1874,463918595274473497),(1876,140204712952033),(1878,463922444504342535),(1879,495452589698260999),(1882,69825901027381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739508 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca409589170eb9 0x4de26a88bc8257 0x17242e8883f178d 0x1274167842d1126) (w 0x48c73881268e43 0x160e2c186008e53 0x12941c28a53148d 0x1d1a372c6e50952)) (q (w 0x1e3c6b643af875e 0x1784346892d1076 0x2e4241fc47308f6 0x24bc39d855b191e) (w 0x311c3a285e104e6 0xdb6623836c930b 0x18042bc86950e75 0x1d1c4c2846d091a))) (q (q (w 0x1d0c623874517fe 0x26165b38c108e8b 0x17442e682d700f9 0x1c442ac89711126) (w 0x1bbc2368bab187e 0x16da4dbcc1108f2 0x26dc39a8a0f87ee 0x1aca4dbcc110af2)) (q (w 0x16dc50083e718a2 0x1ce43238bdb0e6a 0x1cf42bc8985136e 0x2cba4c2c7431822) (w 0x261430049b78692 0x2a3a4c2cc110af2 0x165c1e64a298ab2 0x17942f183a316b2)))) (q (q (q (w 0x1cfc5cb81b30bfa 0x15e42db83ed130a 0x1d0c06687391822 0x30442bc8985156a) (w 0x19e434080e88747 0x74429b40e98e82 0x3a42db43cd8b2e 0xf3460885790e7e)) (q (w 0x1442074c9850a06 0x1b4456980e90366 0x15e44c285030746 0x26142bc8ab51822) (w 0x15e450740e99822 0xaba340c0e91822 0xd6c2af83a30fca 0x14244c2852f01d2))) (q (q (w 0x1d0a074c6810e72 0xdb43a380e916ae 0x3a4521873881d3 0x3a660887310e7e) (w 0x1a062ad836d8e76 0x1dd239fc2510509 0x1244598477581ea 0x25ce4b982848fcb)) (q (w 0x1cd24c2c3210865 0x15540df8a0f8e8a 0x3a4543873b0e7a 0x2b2a0dfc07f0e62) (w 0x49c01283f114fa 0x35040548ac5024a 0x28ac39a8ea500d2 0x1cec5f98bcf0e7a))))) (q (q (q (q (w 0x6fc3a3864701d2 0x2abc65641bf8e62 0x35040e681af1182 0x1b42523c06903ea) (w 0x20ea0dfc0cd037e 0x1cc41e48e7f095e 0xb74171807f0bc2 0x156c3a243c9837e)) (q (w 0x3a439d83c90e6a 0x1a2421743c98e7a 0x1cd4263863d0b92 0xf243a38647179e) (w 0x1b440df82d90e7a 0x6fe074873b019a 0x1cec0668a470da1 0x6fc2aa8a0f01d2))) (q (q (w 0x21ba066c0e90e76 0x1cd41ca87470982 0x3a439d8bcf17e6 0xeba0dfc0cd0e6e) (w 0x33439b81bf0c8e 0x6fe2ea8b64819b 0x1c421cac41d15ed 0x265418e82a919ca)) (q (w 0x28bc1a380e90e76 0xc741b643478e5e 0x11342ee82a91a2e 0x1cbc517870b068e) (w 0xd1e60786810886 0x1a406689410e71 0x1ce41ae84e4875f 0xc2c1cf83af019a)))) (q (q (q (w 0x10ac1398c8e86bb 0x2ef401388c484e7 0x230c1c1842f0b9a 0x1a04074873b04e6) (w 0xc2c1ae873504e7 0x33439c83f70aea 0x3a4425827286bb 0x9ce1ae80e98e6a)) (q (w 0xc641c188c30865 0xd76029836d0ab6 0x1fc4bb8e230ddd 0x33439c83f700a6) (w 0xd7439a80670d66 0x2a021b6c2730da2 0x1cf4515872d0b82 0x66409880eb005a))) (q (q (w 0xdb445289770dde 0x1cd41fb80670d66 0x1ce403f805306ba 0x1b441a38737019a) (w 0x2cec39e402d84e6 0x9cc1aec8a5005a 0x33dc4e88b3286db 0x1ce46f1836c873f)) (q (w 0x1b441d1873b019a 0xe8c425436d84e6 0x14fa1d7c2730da2 0x23ec57082210756) (w 0xebc1e4ccad170a 0x14145c7864d0b42 0x1ce403f85f917e6 0xe8c39d8347019a)))))) (q (q (q (q (q (w 0xd7413986d10d02 0x1fe139836d0e6a 0x4141aec18d1619 0x9cc1d186d086db) (w 0xb44a042738e76 0x270c51580cd0e72 0xd1c39b807f04e6 0x2cca016c0e906b6)) (q (w 0xfa4271407f9102 0x3a62f58650819b 0x3492139c2df1a09 0x254a1a3c4c70322) (w 0xb43a143a3871e 0x12142498ae4805b 0x3ec06582b0875f 0xa140e788f30bd2))) (q (q (w 0x19ac28482e7113e 0x1e743b288650cea 0x32e2bd82e1095a 0x32c2de825114fd) (w 0x1e7443284ad0d1a 0xb842be857b0eca 0x197c02d81f48197 0x33ec3c281b90b3a)) (q (w 0x9446b687a10cf2 0x1e742de85c104a6 0x15f4528879b0eca 0x3ee17085790f46) (w 0x115c2e2850b06bd 0xf2c2d6884d067a 0x15ec3b286270c4a 0x15f43ce86770d0e)))) (q (q (q (w 0x23cc1de83ae8373 0x6e42ef85e70c26 0x1e1432485770eca 0x1e8c3cd87a119f6) (w 0x1e7416041b98af2 0xac2160c57b0eca 0x9dc2cc82c108b2 0x73c0dc85e90ae2)) (q (w 0x136407d889f03a6 0xb207dc2e114a2 0x1e5c06581b993fe 0x1f7c00840cb81f6) (w 0x33f464d40fb8846 0x17c431e40018002 0xcf61508dc48583 0x2eac44e88531141))) (q (q (w 0xadc15387ba86bf 0x5c405d821703ba 0x1e64042895d02c2 0x4e442981071142) (w 0x85e1af818d0262 0x1a4a1afc1031141 0x4f41078acf026e 0x210c0c4813f0282)) (q (w 0x22c1af818f0e3a 0xad406b4137811a 0x2b3c1078693083e 0x60405180a1013a) (w 0xae410740d78e3a 0x28456781a5056b 0x22c38e80a302fa 0x45434941a5811a))))) (q (q (q (q (w 0x135456742b98aca 0x14721e5c955075f 0x61c25180eb02ba 0x22c04280d7034a) (w 0x6960468153031e 0xfa625d84c5159d 0x1e64211c117168d 0x63c06b81a508af)) (q (w 0x54c042808d0116 0x13442658ace81af 0x1ac69386de834b 0xc1c56783d30186) (w 0x1e64216841f0842 0x1c741f487a7034a 0x12ac40144598142 0x2b3c1938c96890b))) (q (q (w 0x1e9c69284030816 0x3ac042808d090a 0x28422c818308ae 0xacc3a982f70f7e) (w 0xb646b08d4b1a06 0x1c740a9815d01ae 0x214046808b031e 0x2de05b83e481af)) (q (w 0xd3411a823d00a2 0x50408b80110312 0x63c45481630d26 0x69405080d7010a) (w 0x108c0c14117811a 0x63c0d2811702aa 0x45e0508085011a 0x1efc0a9cc310ea5)))) (q (q (q (w 0x1e9c0c188950572 0x12440aa87bd159e 0x30a0aec49d0916 0xf92159c4030fd2) (w 0x1efc2d382410172 0x1d4c15987a71a4e 0x104026804b0dbe 0x440b9835f0572)) (q (w 0x2840ae88a90d26 0x23404280d7031e 0x1ac10b40b98282 0x2de02280b682e7) (w 0x2dc02883d10185 0x62411a823d045e 0x1a4c0a080110172 0x63c0ae88a902c6))) (q (q (w 0x28406b8085011a 0x1d4a05bc1170f32 0x4dc15c86df1a4e 0x2140c7822f117a) (w 0x1e9c3df87990142 0x4de24588b48173 0x22f405a80430481 0x576050817902ea)) (q (w 0x2d402189c702a5 0x2d405c80c2816b 0x5740b1849d0f7a 0x1efc08b87990142) (w 0xf7c1f487a70796 0x35c09b8acf07a6 0x2d605b808d031e 0x1d4c24e8c310f79))))))) (q (q (q (q (q (q (w 0x2d434985651152 0xf2c1f487bf0f4e 0x63c08b8799016e 0x2d606b8085011a) (w 0x2de6a584d5030d 0x30c43cc814315b9 0x18240c18d610ea6 0x54a05cc13f0e3a)) (q (w 0x54a08bc71d1ac2 0x1e6408b81810572 0x2dc3df80b9034a 0x127424887bd0f4e) (w 0x2d4107813f02c6 0x28c042808b0e3a 0x63c06b8137159e 0x255456740b5811a))) (q (q (w 0x22c43df849b016f 0x584164846d0f7a 0x1c7405180a102be 0x2e609e80b5031e) (w 0xea406bc3d3159d 0x584681845b0182 0x2e40c1871d02be 0x2e609e80b5031e)) (q (w 0x30a405d80530249 0xd7c0bd817f0dbe 0x63c38e80b901d6 0x116c1d740b9816a) (w 0x61c05180b68183 0x1efc24d818f0182 0x2da060c485016f 0x61a05bc0c105c2)))) (q (q (q (w 0x1e9c6cd80a3098a 0x1d4c0b08799016e 0x63c075810f0222 0x2de05c813d016a) (w 0x61422d849b159d 0x63c09e81810146 0x2d40c780b702c2 0x29ba05bc0b9027a)) (q (w 0x2c5435540b9899e 0x45e6c488ae8183 0x2d8a0a1c48d1309 0x94c43841298252) (w 0x5765fd802c82a7 0xa2a0b1c0fd0d55 0x44445341758976 0x5e440986aa82f3))) (q (q (w 0x21120bdc41d107a 0x444408417f891a 0x8be5d18442834b 0xdea11ec24f1a3d) (w 0x1aaa027c04f0086 0x1aaa08dc11b0226 0x10414e4241821e 0x245c01642538086)) (q (w 0x30fc1b483068517 0x4ac37442b3885a 0x14146c78cac8573 0xd360e382f78aaa) (w 0xe1c1c483b5119d 0x343a1d7cc5f0b1e 0x3403f43cb88d2 0x23ec65f831904c2))))) (q (q (q (q (w 0x8041e58389083e 0xebc319862b0a0a 0x1f45f9864d1b3e 0x1fe3a885550a0a) (w 0x12445558aa90a4d 0xebe154823f0336 0x1554282807f09b2 0x2e1203fc9c317e6)) (q (w 0xf2e2aa83191806 0x270c1318a471149 0x1fe03f83cb0e9a 0xd461a889fb1629) (w 0x1aa40e58e6511a9 0x10741a888770e1a 0x25ba0e5c5050aaa 0x155428281cb03e6))) (q (q (w 0x3754687407f80fe 0x141418c890d0d3e 0x19243a88555104a 0x1d320e5cbf300fe) (w 0x19243a881cb1bc6 0x317a03fcbf300fe 0x2e120e5c5ab03fa 0x25fc4818325076a)) (q (w 0x1aac211c5550a0a 0x204233818a88af 0x1aac5c48049009a 0x18cc3188423131e) (w 0x1554282807d0c56 0x13645f9864d1b3e 0x14144c784568093 0x115e2c78c5e8103)))) (q (q (q (w 0x1e1222ccde30f25 0x25fc35544859bc6 0x317c301860b131e 0x107443b85ab03fa) (w 0x155406885d70716 0x188c24244938a0a 0x124a256c0d10092 0x21e446484ad104a)) (q (w 0x1242aa850500fa 0x10945d0404980fe 0x14141c58acd04ba 0x18ac326438b8aaa) (w 0x14146c58bdb0102 0x7cc0e344938aaa 0x3445c28cad0442 0x12b4192811a895b))) (q (q (w 0x24841cc864c8a17 0xc8e191800a8a3b 0x270c146851d1cc9 0x153428584ad17e6) (w 0x15542a5834b1692 0x18ac4ce428d8a0a 0x317c1c581fd14b2 0x3442aa85050a4e)) (q (w 0x195c66e438b97e6 0x82c0fe899c8a3b 0x14743248bff08ae 0x2fcc4d3838b0762) (w 0x1414256850b051a 0x1fc02480d10aaa 0x17f42de82688417 0x18dc5c48080851b)))))) (q (q (q (q (q (w 0xe2e0fe8201133a 0x1554282864908ae 0x1932256cbf301a2 0x12b2285c7970c46) (w 0xe2c62f43b18762 0x141428586490762 0x3442aa887917e6 0x124c52387868717)) (q (w 0xe2c41286470dba 0xe2e5f9855510f2 0x2e141108423038d 0x1e5a1d8ccad01a2) (w 0x202249c6230c92 0xe3c22b82010bee 0x3442828353070e 0x7941d883190aaa))) (q (q (w 0xe2c2a6854b1692 0x21e45f984930762 0x20606885550a0a 0xb021c5c0070f61) (w 0x82c04042c18972 0x2e82024c07f0092 0x1aaa03fc5f508ba 0x143a040c95d1152)) (q (w 0x21d43a985791166 0x1d4a105c7530af2 0x82c2dc8049125e 0x30fc355420b8092) (w 0x290a22bcbab0763 0x1d4c3ab845d84de 0x12b654e875e8927 0x11dc34780010a91)))) (q (q (q (w 0x12ac26f83bf08e2 0x142e65a85488003 0x1c8417380010de1 0x20943a8875f0552) (w 0x14bc1ad855919f6 0x47c024875704de 0x1d42000c20b0eba 0x77415482e703fe)) (q (w 0x1d7408f80490002 0x15ec28840018416 0xd445d8ac30b82 0xd60db891b03ee) (w 0x1dfc3ae81dd06b6 0x343a105c0490ea6 0x11544cd8bd317a2 0x1dfc3ae841d054e))) (q (q (w 0x295228ec0490ea6 0x1d3a29fc5a10696 0x1b4c452820b0a3a 0x102427f40018002) (w 0x112c0968b348417 0x20bc1a285cd088e 0xe5462d84428a3b 0xe5608389a50092)) (q (w 0x3a5409c45758002 0x2bdc18589bf138a 0xda22e2c74d085e 0x9ec13c89af02b6) (w 0x2c9401686f114ba 0x1d742e285d10efe 0x1d4c2ba874f03ba 0x44d287510092))))) (q (q (q (q (w 0x1d3454c87528aeb 0x26943a885750da6 0x12b22bac0490002 0x15d450f875d16ae) (w 0x602487530002 0x2df41b4846d13b1 0x95415185791216 0x17741ba851f0dd6)) (q (w 0x12400482a31902 0x1dfc01643758002 0x341a1bac375095b 0x1b7c0008575854a) (w 0x421bac04906ea 0x31e40c88175188a 0x115c6c585c70b9a 0x10b20bac4910ab2))) (q (q (w 0x29dc2a645c58922 0x36e417485d513a2 0x79408a8c5d10ce 0x13da2f4c5cd0ba2) (w 0x1a4c0a18ccd07d2 0x124461f8b0b0bd2 0x10ca1f4c1ab0322 0x1b022f4c3fb1a2a)) (q (w 0x17142f4841f07d2 0x1dfc24881750f12 0x5d61ba80010092 0x242c248836916f9) (w 0x5d401682550546 0x262a0bac0010092 0x4921f4c2550546 0x2e4c075822510c2)))) (q (q (q (w 0x1dbc6e28a091446 0x1aac49d89e31216 0x47c2fc824707d2 0x12415189a504aa) (w 0x896000817506ea 0x26d425887590f31 0x1974126883f0b32 0x15645ff87bf04d2)) (q (w 0x1dfc3b687b70f12 0x1bf21f4c02d01c2 0xb41f485c58efe 0xfa410285c487d3) (w 0x5d41ba80010092 0x1a0bac225005a 0x5d60ba822583fe 0x7721bac2f11391))) (q (q (w 0x46c06043e9934a 0x30412e89bc8183 0x17346c545f58236 0x180e2b286aa8bef) (w 0x1dfc3c4808f0f31 0x1e8c04787928c13 0x188c59346098c12 0xa94309c02d0c12)) (q (w 0x189e02480010546 0x1b6c3bf86230dd1 0x12431386378dbe 0x4151802d054a) (w 0x198402b81f68c4f 0x11b41f381208cbb 0x1392335c4df09c6 0x12a452983850a2a)))))))) (q (q (q (q (q (q (q (w 0x1f3c32e866b094a 0x6dc06d80e3006e 0x10b228ac02d0efe 0x350c24e84570bee) (w 0xa943bf85150f46 0x1456151802d0ab2 0x2a42fbc6610dc9 0x1edc3cc80370f7a)) (q (w 0x36c07182a50a2a 0x1df228ac2a3005a 0x1db43b2877f006e 0x220c3de465d805a) (w 0xa8c152802d006e 0x1edc39486e48cd7 0x1974016866b0efe 0x145444d82a50546))) (q (q (w 0xb415280490cba 0x18dc31380010546 0xa8c01682a50092 0x2bbc3a545158002) (w 0xa8c01685150c4f 0x415280490dbe 0x112c4a187888c6f 0xb44418455119a)) (q (w 0xa8c0048049083a 0x115631b80010a2a 0x33a432eca990ded 0x115407084430dfa) (w 0xa8c01680090092 0x2f5431b85150002 0x1dfc3c944558a2a 0x2a9447286378f12)))) (q (q (q (w 0x145422a858d0cd7 0x12400082a3005a 0x1a0603488008b1b 0xb40248bdb0cd5) (w 0x163432685150546 0x1156000845502ea 0x30435581e510cd 0x30421285f48183)) (q (w 0x2f4424c800a8183 0x1774060841d085a 0x229c269864c8183 0xb9c01644258bb6) (w 0x195c06084248a2b 0x30622a81750002 0x302212c1f31215 0x184a060c0010232))) (q (q (w 0x12413180c1023e 0x1e140ee86368b1b 0x64c68d86bc8c27 0x1b6c0db810514e6) (w 0x1dfc3d1463783ba 0x1a262e88dbc8cd7 0x2d0445d82491b79 0x184c31b877f0dd2)) (q (w 0x1240ba84550182 0x10b231bc0010b1a 0x1c435546898d12 0x1a4e09c8b7b01fe) (w 0x1a22354c199161a 0x1aa43608c9308da 0x19343de89770dfa 0x1b7c3cc8d4703ba))))) (q (q (q (q (w 0x163430983f70c6e 0x40ba84550182 0x1a4c099458d8092 0x11544d2858c8c27) (w 0x26940ee8b408b1b 0x2d0430782b28c6f 0xbbc69582791a8e 0x18dc12a82e70db6)) (q (w 0x1bf2159c02d0012 0x1972177c7891332 0x1b3231bc5791646 0xbbc31b865d964a) (w 0x269459e891705df 0xdd6004825506ea 0xae44d28a990f25 0x2458c83750f7a))) (q (q (w 0x3042c6802d0566 0x5d4000804908aa 0xace0d787768183 0x1ec21bac7a71216) (w 0xdd63cb837507d2 0x10742ee84250be9 0x1dfc1c5437586ea 0xb41ca879703ba)) (q (w 0x44d287a706ea 0xe5606081750092 0x1e9c00083750959 0xfa60ba80490182) (w 0x1e5c5ea8d7d0df5 0x1b741f487b10c46 0x41ba802d072a 0x5d406080490f4e)))) (q (q (q (w 0x1e5c313802c86eb 0xb43bf87b10c46 0x1e9c1ba82a50546 0x12400081750182) (w 0x12653a842c8003 0x3072060c9d10d45 0x230425982390086 0x5d628280010502)) (q (w 0x19321bac87d0001 0x120c326439589de 0xe541c08341102a 0x96413e88850c1e) (w 0x1efc61f84210372 0x2f6c2ac81ad1ca2 0x221c3df43e98002 0x11b43ed81ad1ca2))) (q (q (w 0x10965ed8c3f0c1e 0x1efa22ac25904f9 0xfa40298e5119f2 0x6b42128455005a) (w 0x1cc03686a287d3 0x12b61258ce6884b 0x102c20f8a8d0c99 0x15645ed89b71d16)) (q (w 0x102c6ea864c8b1b 0x1aac18d83831d16 0xfa45ed85590b1a 0xf9c4bb87b28b1b) (w 0x20546ea87db09de 0x10cc53a83a90e12 0xdfc1a483410d56 0x9f40dc45f58706)))))) (q (q (q (q (q (w 0x183c71c807d0b9e 0x13bc3d983950912 0xe040d68e510f7e 0x17d418d86ab0692) (w 0x15641f4800117b6 0x1f42e6842c872b 0xe04189841107aa 0x17d418d86ab0692)) (q (w 0xe542ac83e917b6 0xaea1cac58d0f66 0xf9c1ca8cfb0e26 0xc6c35583490702) (w 0x2f6c2ac80010bea 0xfa40d68e510f7e 0x13bc5c08d3a8577 0x13be2e6842e872b))) (q (q (w 0x10cc1d484110d3e 0x2f6c1b983950f66 0xdce1f482bb084a 0x1a8c03a8e4b0dd5) (w 0x28a41bc87a50692 0x109436585590002 0xdce1b983e90576 0x3d421289390d95)) (q (w 0x1bac0208ad50f4a 0xdcc18d86a300de 0xaee00082bb07d2 0x3021b9c9ff0001) (w 0x331c37540c18052 0xca446087be872b 0xa1c21e88bb039a 0x2bfa1f4c0010496)))) (q (q (q (w 0x1f5432c83ef1302 0x9bc1ba82670042 0xaec3ca87d30502 0xfa407b80010496) (w 0xaec3ca8dd1023e 0x1ac18343758002 0x1f6a1f4c1311aae 0x10b420b802d06ea)) (q (w 0x1ecc33d87a5072a 0xdd600082bb0f2a 0x27141218c2b0d95 0x325471c85a507c6) (w 0xc7c4b08e650182 0x7742aa82d512de 0x1734210841f06ea 0x41408395085a))) (q (q (w 0x19ec3d2830b035a 0x10b2060c2bb0f2a 0x3852121c2a71912 0x90c1ca4375894a) (w 0x433d87a50182 0x30615d8795035a 0x19ec12183950f49 0xaec3ca81ad0002)) (q (w 0x1efc0ee89448487 0x270c1d78bf2872b 0x1e942e683950aaa 0xb433d842d03fe) (w 0xa0406084d90486 0x2f42060c2bb0002 0x19342448b03020e 0x30421482bb09b2))))) (q (q (q (q (w 0x120c4938b028487 0x90c34086ea875f 0xebc3ca87b307ee 0x90e06082bb0852) (w 0xebe1a584d11809 0x1f6c1f1c5791295 0x1efc12187a503ba 0x304236830b0576)) (q (w 0x182c43a87da8487 0x14142aa85270aee 0x90e06081ad0486 0x304236830b07c5) (w 0xf8e4ff8c6e8183 0x1e941fb86810dd6 0x1f6c0ff81dd0f66 0x90c5f987bf0182))) (q (q (w 0x30615d87950002 0x7743ed857917f1 0x30465682bb0f7e 0x110c3d24243835a) (w 0x10aa060c0c10486 0x12457b424390ea 0x2c53a89848577 0x59c0b481648823)) (q (w 0x1cfa0b2c49b0126 0x58c099416985b6 0x3e4198843e884b 0x10fe2bf86008663) (w 0x1f9a26ec46f09b9 0x734589458d89a6 0x17d65fb891f01d6 0x284a313c10b0d55)))) (q (q (q (w 0x1a062bc85b7032e 0x30434084c709f1 0x15e443a86df153a 0x2a7406046818dbe) (w 0x1b7c34086470d13 0x15645ff86888d03 0xbda340c6df0d02 0x15340fe81cd11d6)) (q (w 0xa043128591139a 0x178400085550a0a 0x15545ff80c105c2 0x40ff86e90d02) (w 0xa140a9828885ef 0x1b720a9c28104de 0xb8406042f785ee 0x16845da454d8002))) (q (q (w 0xdac3bf8ace8d03 0x131c5eb838b032a 0x2fcc3408bfb005a 0xb0616c86470582) (w 0x29b45ed81dd0f2d 0x1e9c016877f0716 0xb0416c8bf317f6 0x121a340c2f70a9a)) (q (w 0x1fda1cfc39f10a6 0x16340c480051aae 0x3c4468458d820e 0x2445df88be81e3) (w 0x3f4355831d1be2 0x270c25980f1025a 0xa042828555073e 0x20e466e40918002))))))) (q (q (q (q (q (q (w 0xe7c04883b90206 0x8fc318818d0b1a 0x15544e18d9f05aa 0x98c3bf87a70a0a) (w 0xe2c000861d0502 0x9645be40918c86 0x280435f40f18dea 0x28043d3439f8326)) (q (w 0x2ddc07843b98f0e 0x3c61dc86bf16d6 0x26943d38787073e 0x24401682a71386) (w 0xb0434086430716 0xbdc2df82d90a9a 0x1dfc078802c8123 0xe2c4e189a50f4e))) (q (q (w 0x26943c3839f183e 0x270c60f87a70716 0x92c45d87a681e3 0x3c4153802d0583) (w 0x2234293439f8002 0xb542c88267035e 0x92c1cf85050aaa 0x407882a7005a)) (q (w 0x1e9a078c2f70c3a 0x17e43268a9d17e6 0x2f3216ac0f10182 0x2fdc142802d0492) (w 0x161c5c2439f81d6 0x29c4310832319ba 0x18342fa839f0696 0x406985d7005a)))) (q (q (q (w 0x18a2191c5550a0a 0xd9a1cfc1cd1b2a 0x247a1dcc55501a6 0xc8c01684a3073e) (w 0x15541dc879701a6 0xc8e00080c10a0a 0x10741cfc60f18e9 0xee65fd82a70cf6)) (q (w 0x1e5a2a6c5d11775 0x388406981dd0772 0xc8c3d389ff005a 0x3c416a838b0002) (w 0x3c604882f70b7e 0x25b216ac6270c41 0xc8e17b80f10b7e 0x247c2cc81d318e1))) (q (q (w 0x3241dccbe917e2 0x21f454e87b717ee 0x270c191802d0496 0x1784000828104de) (w 0xc8e07889cf0716 0x17f406485670771 0x1784140826f17ee 0xb41dcc87d0496)) (q (w 0xe2c0008323054e 0xc8e17b80f1139e 0x244414280c90b39 0x92c140826f0bca) (w 0x199c0a480e68b1b 0x3242ce86530562 0x9bc488828503a6 0x99c0da858d0502))))) (q (q (q (q (w 0x17fc1258e1904d2 0x99c13481b50b1a 0x92c3bf87b71c32 0x191c5f98bfb005a) (w 0x273c1c583230182 0xbdc07880910002 0x326117802c8123 0x14142ac80d30791)) (q (w 0x3c66cf80e78632 0x37d20a4c20104c1 0x23ec24380d30b16 0x15546cf8b85195a) (w 0x80600082810a0a 0x8be16a81010c41 0x112a158c6310846 0xd145f285cd025a))) (q (q (w 0xb560008281105e 0x2a7a130c2611741 0xc8e1a582f7820e 0x122424c83af18c5) (w 0xf2615489c28697 0x16442c6cc910db1 0x17e41e58091171e 0x179620f8d2c8b3b)) (q (w 0x35c22faca4d1299 0x14343bb460d8682 0xaea286c5791592 0x173c2e88b490b42) (w 0x1b7c140845c8577 0x437180910b3a 0x1676236812088bb 0x1aaa310c19318f5)))) (q (q (q (w 0x86c6fb40b7816e 0x1dc06980c50462 0x14142aa8b8f192a 0x86e04880010502) (w 0x1dc18d835f0261 0x8c60c985591cfa 0x179441080a30821 0xfdc4bb86fd016e)) (q (w 0x8c604882310f12 0x11740c986210436 0x34c36a8bb68437 0x53a310c5550a0a) (w 0x8646a581810276 0x40c04e806b0186 0x30411880830326 0x2d437e84791162))) (q (q (w 0x17e42df821b0c42 0xb5a035c45d0122 0x19341a680838292 0x414080d30bae) (w 0x2e3c2aa850509b2 0x71a05ac00d0122 0x17e405a413b81a6 0x168c6d18cbe816b)) (q (w 0x11a42aa813a8293 0xe241c385550a0a 0x4ec4558cac8277 0x41408c95016a) (w 0x2e3c2aa850508ba 0x27444f940b58122 0x92c4e98e508277 0x405a80d3005a)))))) (q (q (q (q (q (w 0x22fa05ac55508ba 0x2ccc64a8341063a 0x15545c780b5000a 0x24400082810a0a) (w 0x1d455140b588ba 0x32545a4414f8ab2 0x18e210cc0010502 0x4e42e484a30baa)) (q (w 0x11b421684e31382 0x32442c88c9307fa 0x25dc37e818d0432 0x11741fe814f0f12) (w 0x2d43608c310182 0x14048800100d6 0x324c0a787888437 0x117410d85cd12e2))) (q (q (w 0x24403580b50d82 0xff42ce84e4829f 0x2864648421b8122 0x173435580450086) (w 0x11b42168c3f0262 0x63464980910f12 0x1e241fc89770dfa 0x1b040a7835f0436)) (q (w 0x1174048806b016a 0x11e473b86fc80d7 0x2bc12284e508da 0xf9c04885bf09b2) (w 0x85c03880b6815f 0x1bf41f38c5702e6 0x1b041f3809112ee 0x177c2fd40af815e)))) (q (q (q (w 0x1174057806a816b 0xf540738e9e815f 0x2bc2828555171e 0x17e404884d900d6) (w 0x12143cc406b88ba 0x1932057c06b0122 0x13640578bdb01e2 0x2443cc845d0bf2)) (q (w 0x34c016406b80d6 0x9bc3808a42815f 0x2de592818d0502 0x3f42e889bf0d55) (w 0x4e40998b7b0ede 0x1dfc284802d016e 0x1ac22e80910002 0x2ddc5b58424816f))) (q (q (w 0x1dfc03540e78326 0x117405b82a7005a 0x19342a6880c80d7 0x13641538bfb1386) (w 0x1ac08385f90122 0x1ae5d9806a816f 0xb403583b90181 0x1ae22e8001016e)) (q (w 0x17ac2db85770e91 0x13245d681be816f 0x2dc567414f9686 0x1e241fb814f0a7e) (w 0x307c41285eb17b6 0x1ac04887bd12a2 0x209415840b78c3a 0x2dc2aa8b8f17e6))))) (q (q (q (q (w 0x20a05bc5bf0122 0x8641a6831f001a 0x209407884230402 0x1414000828101a6) (w 0x20e0488b8f0aaa 0x1ef43cc89510c59 0x187403580b70106 0x95c03f8c628107)) (q (w 0x23f46b1820f0826 0x217c2d182a91916 0x2e3c6cf85eb0c86 0x1b7c37485050aaa) (w 0x24400082810106 0xcda03fc06b0b7e 0x14141c383890b0e 0x20e03586e90aaa))) (q (q (w 0x2e3c2c883190b19 0x107c5c840b78122 0x2e3c2c88c910db2 0x2e145f9860b0122) (w 0x3c603586e9016e 0x2ccc021837d0b19 0x16941ed83d51bda 0x20c05b80f118c6)) (q (w 0x14142aa8b8f0b22 0x1fc04882810dbe 0x324404840838002 0x1f9c3c240b78b22) (w 0x2ccc00286290956 0x2dc3c485050aaa 0x417085bf0502 0x1644048807f0182)))) (q (q (q (w 0x1e6205bc3db07be 0x2e3c3de81dd0646 0x20c048806b016e 0x7745e98798816f) (w 0x2dc03587bd159e 0x2dc732844281e3 0x34c1db414f81e2 0x53c24380050022)) (q (w 0x2dc04180010502 0x2de07885550a0a 0x155428280d30395 0x53e4648d1881e3) (w 0xf6c0a7890d0c99 0x14145c78bf302ea 0x1564035809109b2 0xd045458ace829f))) (q (q (w 0x73403e85510b9a 0x12ac31488f50b22 0x244060800105c2 0x15640a7806b0f7a) (w 0x111a0b9c07f016e 0x14742e68d3701ae 0x1e64417834505aa 0x15640a789a502e6)) (q (w 0x13640008281016e 0x2de041807f0122 0x1ac3de841f1519 0x232447d40d7816e) (w 0x141405b83890632 0x9820a7c0d70aaa 0x17b42d5841f040e 0x19341c780010502))))))))) (q (q (q (q (q (q (q (q (w 0x1fc26c8bf301a6 0x340488b8f0106 0x14142aa814f090e 0xa0405b838f01ae) (w 0x182c33d414f8002 0x2dc1c7807f01e2 0x53c5f98091171e 0x2fcc32680d70106)) (q (w 0x24426c807f01ae 0x20e09581b880ff 0x2de000806b00fe 0x2c5a06bc1e31249) (w 0xc8c58040f18c86 0x110c33d8bd30912 0x53e05b807f0a12 0x16dc28883f31255))) (q (q (w 0x210413b88f30b72 0x15a42cd859910ca 0xb84140826f0c52 0x1ac1f1800082e7) (w 0x32c2db41cb80fe 0xfdc0e586430182 0x2dc0a781dd0f0a 0x1fc28480010122)) (q (w 0x77433d86da816f 0x1ac374807f0a12 0x77436d834b016e 0x1ac374807f0a12) (w 0x2ab436d40b7816e 0x2440b984a30956 0x190c060807f0002 0x7e2048c0b717b6)))) (q (q (q (w 0x37401c865f04ee 0x227c14281bd0376 0x6e2065c2671c36 0x1fc000809101a6) (w 0x1ba2048c0b70ab2 0x1ac00080910106 0xbd40c3406b80fe 0x253427d407f8142)) (q (w 0x20e09e807f14be 0x1fc0af808b14bd 0x15640ba8d308123 0x1aac51a8010816f) (w 0x13a427584ed187e 0xa220a7c813106e 0x13cc48a415f85c2 0x10c0f180470702))) (q (q (w 0x2fc2025c3490096 0x6e62c881758bc2 0xd2402581cb8aa2 0x2ffc060814f0502) (w 0x15645ed8cfb000e 0x120c00a404b8002 0x20dc02586ab187e 0x2940f3404b9026)) (q (w 0x13a40dc855107ca 0xa043558079187e 0x2f6c035811f0002 0x2ffc0608cfb000e) (w 0xd042ac83ff0702 0x1e402181ca80f3 0x12c1ff83410702 0x30467d80071026))))) (q (q (q (q (w 0x12e000855917fe 0x10141ff8c671d41 0x12341a0800a80f3 0x4ec09083070966) (w 0x173420f842100f2 0x414080090096 0x1fdc0c4404b8ab2 0x6845a486330c62)) (q (w 0x2c24c8b1f0c9a 0x12cc08e83410822 0x47c0008281060e 0x17342ac8bdb00d6) (w 0x24210841d083e 0xd244e8837e814b 0x53e0058c4a8277 0x1734214813b0149))) (q (q (w 0x2418240a58ab2 0x190416c89728277 0x3ac0008d290182 0x1e9a0e5c06b05ce) (w 0x8061c581f9910e 0x11842a28c650396 0x109c244845b08be 0xc6409d8259002a)) (q (w 0xd041a4842f0626 0x294409846d0652 0x1224443838a8397 0x6bc289421788da) (w 0x2f6c4ed860f08aa 0x3425985010616 0x540e580010502 0xc4c18c87a7042e)))) (q (q (q (w 0xc64100421991aa 0x11b410c849d11aa 0xc64173806a8433 0x2b8c272421b91aa) (w 0x2c8c3804231824a 0x8c2122c5670f9e 0x1ac07a846d0ab2 0x72c10c821b0002)) (q (w 0x86e5c383808433 0x8c62d085510086 0xe040d0803f0305 0x118427283e7136e) (w 0x2214008848b08b6 0x36a40608231023e 0x42ac846d00d6 0x8c4020821a8463))) (q (q (w 0x294409846d0d56 0x12c10c85590396 0xf2c173421b805a 0x8c65ed806b0c86) (w 0x1ac11880b705cd 0xb402581cb0436 0xa244a480c0816f 0x171c0e680f502be)) (q (w 0x2ab42a585510f2e 0xea400883d307aa 0x57e2ac806b0002 0x193424e81a11ba5) (w 0x10c00885510b42 0x26dc1c083130082 0x4140815f06f2 0x57e2ac806b023e)))))) (q (q (q (q (q (w 0x122410b83cb0f4d 0x86405b86f502be 0x2f6c05288130396 0x152a025c04b005a) (w 0x10cc2e6841f1c72 0x4842ac80a5885a 0x2dc18484b2816f 0x41408bab187e)) (q (w 0x2dc1a4813a816f 0x12e0258c3f1756 0xb9a05bc93d0f0d 0x1f40df80c1041a) (w 0xc941ec83db016e 0x10cc64483530616 0xda42e485cd083a 0x419486ab085a))) (q (q (w 0x79a03ecc3f00d6 0x168431d8553046a 0xb9c07a83e08243 0x57e54e838a8277) (w 0x484060813b0f4e 0xc842ea800b100e 0x11ac2198c891666 0x172420b85cd083e)) (q (w 0x4140842d06d2 0x30fc355807d00d6 0x486663879680fb 0x7740af41bf8f0e) (w 0x57e2aa87970f4e 0x1ac20b841d0276 0x2bdc00080c10aaa 0x4ee2aa807d000a)))) (q (q (q (w 0x1e4a0e5c11f05dd 0x72e6a681cb02b2 0x155403e800515ed 0x1ac0df800083cf) (w 0x8360f3841d037f 0x253416582c501ad 0x5ac31e40d7801e 0x35c13e8b7902ca)) (q (w 0x1421983270766 0x72c0ee82e681af 0x174410680d702cb 0x409d81e70b92) (w 0x35e2aa807d00d6 0x4ee03581650001 0x1406b85d513b9 0x2bda06bc55500fa))) (q (q (w 0x1f400280d70b9a 0x262409240d78aaa 0x9f40e48215017e 0x27440f18047129a) (w 0x173419383b30a9e 0x2bdc21980a50ba2 0x6fc17380f50276 0x14007806b0002)) (q (w 0x1f433880d700fa 0x2fe2e88522814b 0x83c32682c70c32 0x10cc18f82bf05ae) (w 0x78c21685c90ba2 0x2942828d311182 0x1f400780d70bae 0x2967328432801f))))) (q (q (q (q (w 0xc2c05b865505cd 0x105c194806b0002 0x3c1a7841f014a 0x3e216843300fa) (w 0x1414149834f1419 0x15542198009187e 0x1f40dc8d3080fb 0x32745ff838b0182)) (q (w 0x3c26c80010aaa 0x1e24663879880fb 0x1ac00085e1125e 0x107406084d90716) (w 0x3c0ff807d085a 0x10b2052c02d0096 0x10ca05bc00f10c6 0x191c03e84f512ca))) (q (q (w 0x35e00784c7001e 0x107c21981431601 0x29405b80d7085a 0xb4025807d001e) (w 0x10b41b48c88801f 0x2962148c7480fb 0xe2c3238bef0181 0x30205bc4d9091e)) (q (w 0x42c885a102ea 0x18e206bc4d90716 0x35c26c838b11ce 0x35c45880c081af) (w 0x11b426284d90716 0x19ca06bc0b7091e 0x91c06b813b8022 0x123424180b717e6)))) (q (q (q (w 0x35e1738796816f 0x2dc30e839f0c99 0x35e20b2c5dd0bb6 0x270c47287a7110e) (w 0x12c00780b708da 0x77420e80d682d7 0x5ac060864d02ca 0x12c00780b700d6)) (q (w 0x59601685db1386 0xb9c31b81dd0f25 0x270c0b287870f12 0x12c00780b700d6) (w 0x18dc3c94165805a 0x8020b5c7870f12 0x5ae035816b11ca 0x126406b83af0275))) (q (q (w 0x91c0b581dd0912 0x5ae03580b708da 0x193412c8cbf1691 0x21dc1a8830d0dea) (w 0x4840008281083a 0x1ac05b87871782 0x2fcc2aa85050002 0x9c45d0412182d6)) (q (w 0x182c5c285270852 0x5d62aa85050c0a 0xb5c20f83b5066d 0x14140e082710292) (w 0x116459186f68293 0x52429385771bc6 0x240008281192a 0x2e3c0ba85550a0a))))))) (q (q (q (q (q (q (w 0x1aac12c8ba08293 0x18ac0a48c0b083a 0x276c0908b8f0c62 0x5d421180b70c9a) (w 0x3c0b2816b17e6 0x3992090c02d0096 0x2fcc47d864d1b3e 0x9f20a4c5050aaa)) (q (w 0x2bdc217802f0bea 0x16845a485c70b9a 0x242eb864d0576 0x29458885f482cb) (w 0x17544ee8009005e 0x524123813b02ca 0x1274245849b0c9a 0x293459e402f816e))) (q (q (w 0xbc21785c90ba2 0x59400485d50c9a 0x126c0a482470276 0xbe05b849d0916) (w 0x9f40ab815b1129 0x29342e485cb1892 0x524123813b02ca 0x2dc24e848b0936)) (q (w 0x172c624827c814b 0x253426a86390ffa 0x16840b28009014a 0x524123813b005e) (w 0x2dc24e848b0936 0x35c4c8815e805f 0xbc06083af00d6 0x524123813b02ca)))) (q (q (q (w 0x48424e848b0936 0xb4007846d016e 0x5409d400f8096 0x12e0ce820a805f) (w 0x137a052c011029d 0x341205bc4a508e2 0xb645eb40c18b32 0x116c01740d78946)) (q (w 0x17ac32184130c2e 0x4ee1b9800e8243 0x5262448499005d 0x1ac0008bdf001d) (w 0x53c5ea86fc829f 0x3c13180370f32 0xa041e4806b023e 0x98c035811f0002))) (q (q (w 0x23ba09dc13b001e 0x3c131811f0502 0x55e2ac806b0002 0x120c2468e651601) (w 0x249c0ab867b085e 0x33c00b415f883a 0x32fc3188c0b114e 0x14142118b8f17e6)) (q (w 0x229a00bc41d0276 0x122067c0eb1566 0x2bda024c41d075e 0x596024841d02ae) (w 0x5945f980170c99 0x4ec38384d90276 0x47c14083c8802f 0x1ac000800f04c6))))) (q (q (q (q (w 0x18042bc86fc82d7 0x19ec57b846d0092 0x5c0ab816b083a 0x59437d4017829e) (w 0x53c00b816b02be 0x4ec335800e802f 0xf243cc4049802e 0x98c08f82810092)) (q (w 0x3c00b806b0002 0x1262bb85b2802f 0x1e220a7c77f001d 0x5640a7815702d6) (w 0x4035801701ea 0x53e25c802e8003 0x12e02584f9194a 0x41c5816b0c11))) (q (q (w 0x10d40ab813b001e 0x3512000c06b002e 0x3e2d885b70736 0x5e5c88a8b1239) (w 0x30fa035c7590e99 0x11d429e413b8922 0x1784281839102a2 0x6ec5cb41578b26)) (q (w 0x14468415f8afa 0x10bc5b780d31b4e 0x310c18c855b0002 0x59618d8da681a7) (w 0x10aa0b5c49d1755 0x12e41d141759cca 0x15fc74b41b98002 0x126c56041bb8af2)))) (q (q (q (w 0x72e7328ac0837f 0xf6c45b41e38292 0xb20f3c4cf0fda 0x1354620420184f2) (w 0x83626a8e4c8417 0xbda10ac5c9085d 0x15f42d84217867e 0x86e3238bfa8433)) (q (w 0x355a118c95f0059 0x13241aa42478326 0x9640164261871e 0x9de1528b6884b3) (w 0x25da13cc46f09bd 0x27457c42b187fa 0x267c0c281890e3e 0x25411386188577))) (q (q (w 0x3b40b385c907d2 0x123c0ca822310aa 0xafe165802c812b 0xb2153c2a70059) (w 0xa8c016427b84f6 0x9f613e802c8547 0xb213fc27f0059 0x95401642a18542)) (q (w 0xb1613182d284ab 0xb2138c2710059 0x704016425784ae 0x7160e2802c8383) (w 0xaa2157c263055d 0x98c15542a984c6 0x71e13181c68557 0xb213ac2750059)))))) (q (q (q (q (q (w 0xb3401642c7859e 0xb3649f802c8597 0xb2167cdc50059 0x242c01642d3929a) (w 0xb5e42b802c85ab 0xb2173c9590059 0x23f401642ef88c6 0xc264f5802c85ef)) (q (w 0xb2186c9af0059 0x2cf4016432394ce 0xcde508802c864f 0x2ef21a0cbbb0059) (w 0x2144016434584c6 0xd2e677802c8693 0xb21a6c2630d2d 0x364c016434f94be))) (q (q (w 0xd4e423802c86a3 0xb21aac7e10059 0x98c01b435f93d2 0xbb613182ec806f) (w 0x3a721b3c26306cd 0x348c016437384c6 0xe7e627802c8723 0xb21d7c7eb0059)) (q (w 0x98c31143b39902 0xee64b5802c876f 0xb215bc263056d 0x34401643c99966) (w 0xf2e28f802c81a3 0xaf2149c2930059 0x150c01642bd84c6 0xf864d1802c87bf)))) (q (q (q (w 0xb21f1c9e50059 0x98c55541e183c2 0x4ae095802c87f3 0xb2202cb110059) (w 0xa5401644119912 0x104e695802c852b 0xb2211c8c70059 0xcf401642b98572)) (q (w 0x109622a802c867b 0x2342094c1290059 0x20c016426384c6 0x246048802c8107) (w 0xb205fc0bf0059 0x86c016407d80fa 0x7d44dd8364805b 0x45408786a68437))) (q (q (w 0x122c24d802e884f 0x1904074863e8853 0x11562bc887481d3 0x318c37484c31cd2) (w 0x1b7c0dc817f03fe 0x11663738647179e 0x116e11288350fad 0x11760368c130ef5)) (q (w 0x7d469e81d50eb5 0x18e41ed837b00a6 0x310c03c85c9005e 0x1f146d083630012) (w 0x2f0c2e688fb0aae 0x116c2fc86950632 0x264363445f82fe 0x28e40e0839100a6))))) (q (q (q (q (w 0x14ac0d78d4f03ee 0x117c27886010aee 0x11b424885cd00f2 0x30f45e18c430d2a) (w 0x116400483630632 0x2660bf845b0bf2 0x26422fc50d0f75 0x95c2e9446188b6)) (q (w 0x221c36042578be6 0x11a6491860088c7 0x11a2235c8870f69 0x118c23580631676) (w 0x39a423680010d3a 0x191c0dc802f0986 0x234c2e2446382fe 0x124423183b308da))) (q (q (w 0x6e401784c31cd2 0x5fc04c84610c8e 0x2c6a04cc45b08b2 0x2074149417f87fe) (w 0x23541bc8383008a 0x10bc36a8e8c86f3 0x23543bd81c50062 0x24403f82d287ff)) (q (w 0x24623a843e80ff 0x239222cc41d1511 0x1a3a22dc7af08da 0x11dc23884ab0a16) (w 0x30ec35543bf877e 0x120c0d2801488c3 0x118200ac67b091a 0x5420e842f0636)))) (q (q (q (w 0xb842738284802b 0x11864ab87a2834b 0x354400280271b4d 0xc642ad800104c6) (w 0x127468e888284c7 0x1e6c00087a088c7 0x15d459d874e88d3 0x1e5c02980010f36)) (q (w 0xa1c075882288d7 0x6bc39944858496 0x1e6c0ea8484890f 0xa9c6e044858002) (w 0x122c242874e8917 0x14c0fa44858bde 0x1212259c1d50917 0x11ae3d084d908d6))) (q (q (w 0x3312242c42115ed 0x8e46af44e7949e 0x96c12e864118fa 0x1be212dc8290b96) (w 0x64c35e818d0562 0x1e12274c46b0f2e 0x1e643218bcf0fe6 0x92c44f88bb0f4a)) (q (w 0x1d3c000879b03aa 0x1af43d082a5054e 0x13ae27487a30326 0x27ba276cc1f0f49) (w 0x13ac60f87a507fa 0x64c35e84e90f46 0x1e5c3d080010f36 0xbcc4b4446b88d6)))))))) (q (q (q (q (q (q (w 0x328c0fa44e98c86 0x1e6c235890503aa 0x13ae12587a10002 0x1d3c3d0846b1435) (w 0x9244be44eb89d6 0xa9c235830d0266 0x43cd81d509d6 0x203c09944f18f42)) (q (w 0x13ac153846b09e2 0xc32278c74f0f42 0x9543d082a708d6 0xb3a186c4eb09e2) (w 0xa9c278830d0cda 0x264a167c7a109d6 0x18442c7430d84b2 0x13ae155813488d7))) (q (q (w 0x13ac0b682ab0271 0x14ac113803089d7 0x80c27541c38386 0x2d7432542278c82) (w 0x3ad43ad44eb8c9e 0x25c01881ad0f8a 0xaac09c8193031a 0x17340e18227070e)) (q (w 0xf6c1a183d9060a 0xdec1c1855b0aae 0x17246218b6f0632 0x4fc25040978012) (w 0x4145a98cb70316 0xe1c3eb8a8705b2 0xa7c0e686b689e3 0x12ac31482d9020a)))) (q (q (q (w 0x164c27887630f5e 0x13ac3d087c50fb2 0x30f41ee841f0ba2 0xc142e681c3044e) (w 0x155c1ed834307b2 0xc641bd83830ab6 0x172420e8c4316de 0x9f204bc0970012)) (q (w 0x25c0e2839108d6 0xd0c1828c3d0386 0xdec2e685d1070e 0xc64621800916de) (w 0x1f145a7875a812f 0x30f41da852b035e 0x2942ad85cd07c2 0x25c1ac804f083e))) (q (q (w 0xdec1c18557083a 0x310c0048b6f0632 0x1e8c46c87b0860b 0xa7c17981ad1a9e) (w 0x4d429581af0556 0x11b424c848d076a 0xca42ad84170ba2 0x10741ac804d009e)) (q (w 0xc641bd83830aae 0x294182800916de 0x1734621841f012e 0xea4250404f987a) (w 0x107c0278079187a 0xc1a04bc0091886 0x14ac2c781c310a6 0x11b43eb8d4f035e))))) (q (q (q (q (w 0x25c219889301a6 0x245b785cd0632 0x2a04bc41d1886 0xf343b3430587a2) (w 0x9a40d881b50b82 0x243418243cd84da 0xc162e6837f068a 0x1421eec1490865)) (q (w 0x7c43ad81cd0212 0x13ac32082d919fe 0x1f62028c5c9060e 0x1440e189ef044e) (w 0x173429581af0f8a 0x27bc3e240518b92 0x14445b81ad0213 0x16da028c5cd0a56))) (q (q (w 0xf4c02881c38aee 0xdbc1ee83d507ae 0x25c182855b0aae 0x13c1f38b6f0632) (w 0x146621841f0012 0x4243ec8d4b0c81 0x27bc3ec409783c2 0xf9c04b86510c72)) (q (w 0xf4c1bf85570f8a 0x34c05283d507a2 0x1e40288c3d0752 0x107c20e8b6f009e) (w 0xc6400485c90b9a 0x2a0c017404f9886 0xc641b1848d18ce 0x310c355806f1722)))) (q (q (q (w 0x2a0a028c04f1026 0x13c5e140798802 0x108420f80a4809f 0x10c020829e812f) (w 0x13454d404186fa 0x1e2020c0410087 0x255c3eb404d80da 0x11745b886c6814b)) (q (w 0x1ebc47d837706e2 0x11b4248849d0b9a 0x310c2198bc31126 0x14c4c140d38632) (w 0x13c37380d30e0a 0x2cc0a58b7083c3 0xa059c3fd1906 0x1ae421240039476))) (q (q (w 0x49c05480028297 0x1b43bd80c714b6 0x1de405986c700e6 0x34c38280530f96) (w 0xe0f0804f0dce 0xc059cc8d0f41 0x34e376852a8007 0x1b1c06981af1471)) (q (w 0x155c1b887c508ba 0x2f0c3ec85cd11f6 0xc645fe8b5d0132 0xd8c0bf804f0dce) (w 0xc6446a80030f5e 0x181c1a183fe8007 0xd8c0bf837b091e 0x30f4069c0030632)))))) (q (q (q (q (w 0x1f646bb882a83c3 0x9541f184df0956 0x13941f98cde83e3 0x75426f84a51972) (w 0x39840ea81f500ba 0x14940a48be6844f 0x1f6428285571762 0x1d6c1138d270f8a)) (q (w 0x11b43e5831903e2 0x1b9c0f087af187a 0x9f2059c0b3009e 0x18043eb41e18c22) (w 0x7c62bb846d03c2 0xd0c1be84011bf1 0x15c02e8e34844f 0x31c5cd814b09ca))) (q (q (w 0x2bb43d082270526 0x9d428c858f191a 0x240f881af0382 0x13c37387790632) (w 0x11b405980030f96 0x15e1da80d30f5e 0x31e2e782711189 0x39843ad82030c9d)) (q (w 0x52e19483d907b6 0x18540a58b8706f9 0x7c63d7846d15da 0x1f62101cadf0f5d) (w 0x10416c885d0f3e 0x10619487c506b2 0x1044ed83430c05 0xdf41948e610eb6)))) (q (w 0x32343d081f10406 0x7140e082750f8a 0x149429685c70a0a 0xc6400480c700ae) (w 0x2cc001804f0dce 0x4181a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,136354811420809),(3,138555177050236),(4,163),(5,119860593524869),(7,32644797577758419683065900),(8,119860593524871),(10,15101255881),(11,9445872513898734305481),(13,1677901829),(17,2804229396311583113222),(22,1148554809277882420),(23,14631420108),(26,6778585141),(27,9335092916379678318617),(30,140752589643936),(32,9150630021582401642548),(33,896320791733747847),(36,15905701968),(37,77380661308244732228640913),(38,932355636938809479),(39,15369576601),(40,125909182521497),(44,14647043593583743614985),(50,1117002668414541833),(53,1013428127080710198),(60,7637857377802727260295),(62,120958628175924),(63,631416521395998294262022283316),(64,8117414157133615865990),(65,631416521395998294261552521268),(71,53332153016345),(72,8389402701),(74,626465670146956876517999845526),(75,14161658060),(76,140202833682584),(82,1135043451713658900),(83,8523413693230765957263),(84,5838675975),(87,136904768167988),(89,1117018615159652404),(90,137997098778716),(91,53332421566493),(92,1148554259388358860),(95,8744788131264694026292),(96,314474553006017673191443873838),(100,968377286326796340),(101,21103644618595826687070105952500203549),(102,53332622827593),(103,1135025312054083607),(104,127008962437172),(105,9150616508584496275508),(106,116010960257179),(107,1148557009911275583),(115,12349284497),(116,9408956501156377116862),(118,15101100189),(120,9408979025201693687970),(125,1013428127752880263),(132,136354877923408),(139,69825901346886),(141,118209782145156),(144,9408979025201760682172),(148,6789090952890425581620),(149,138548733771828),(155,120409141018781),(157,15100780691),(161,15101173893),(164,16980353230),(165,349851816600185260473845199819164063817753),(166,101165607100566),(167,1148541615004565708),(168,69827377799260),(169,3910988997042844647428),(171,2576175536713918192893777442046018),(172,4899151894),(174,140754199715892),(175,56631627259949),(177,84122774061188),(178,70126184003803228830482565),(180,3959873558),(181,139101711081605),(185,572012684523585591),(186,1031445275578351822),(187,67405289009711401925705864),(188,14899929235),(189,14899929289),(191,123709689569481),(209,2150150837085366486082543669100548),(210,69826370789398),(211,56629748228121),(212,9408807840581996822660),(213,140204444491933),(214,17047003262),(220,1153061709051338971),(221,11954053169645963780166),(223,118211258908829),(224,125905692565556),(225,1941584),(226,125905155432500),(227,94569074032693),(228,125355869642884),(229,1031445275578392782),(237,463918594066161671),(238,139103523373143),(240,9335119975916701515828),(241,1139536614437609678),(243,9445881522746920943823),(244,126456052433063),(245,126455515504774),(247,436896997912944662),(249,14429757573),(252,1026943868732178524),(253,1769972931565568044),(255,16980582625),(256,103366442500148),(257,136354476040401),(258,40135731421209),(260,68726389776437),(261,9408965491310919418006),(262,9408771827179080302737),(263,102266259734690),(266,2056388),(267,118211393167513),(268,7382802477),(269,8781690634849852399624),(273,999920074092650643),(274,16711950460),(276,1116992768984686600),(277,5369094183),(279,8523395679379461972100),(280,1121500773102043188),(285,3959857188),(286,549493036447866899),(287,77682782190751096599945312),(288,100615448477828),(289,115461875277932),(290,138548934959201),(291,84122707042437),(297,855785096552194183),(298,12282388532),(299,1148542163887808564),(300,12013690932),(301,5172583968451640813155880264736918),(303,8117414155484079988869),(304,1148544363515273416),(305,1121522215659577397),(309,29139474259987),(311,1491011),(313,309517956370694817696558039095),(314,103916265316404),(315,1121496924475826311),(316,68725987065947),(317,101167016476724),(318,103366039732276),(319,103366442385460),(325,100616186830900),(326,68726724927508),(327,125908243038405),(330,101164264759348),(336,101717107744820),(337,136901614297140),(339,136901614051380),(340,101717040627765),(341,136351858475061),(343,136351858229301),(344,68725986533393),(345,11073986661),(346,1130507421997170850),(347,76170443977821177584386101),(348,138546787024920),(349,68010268563463518786076817),(350,1031448573240254517),(351,103915459944500),(352,1026943866785685557),(353,626473226191728011716364353693),(354,851282595698409525),(355,139100905775156),(356,1139514621251829917),(357,139100905906228),(358,1121499673590530100),(359,14362550358),(361,851275997957562420),(362,136901479923764),(363,140200014716980),(370,77380661294731186580938902),(371,101167016550452),(373,140203706269883),(374,1148522920353611829),(375,9298019301845458190388),(379,1139514621251829812),(380,548888),(383,6308945987),(385,1139548160517578940),(387,950348591616016516),(388,828762948495392820),(390,86321730314292),(391,1459208065542299657),(392,247610073336125439753148481540),(395,923348437818286213),(401,118208037281844),(403,6789203555527171481652),(405,14647138180724011745284),(406,56631426146377),(408,423386198628032519),(409,463924642588180487),(411,1121500773101920308),(412,12027664488512367419398),(413,98530332314965985953374214),(414,100615582826548),(416,8412544057809795465268),(418,8560320690527530942517),(419,140202833739933),(420,140754468184116),(421,1031424930250530868),(422,103915594154037),(423,9408623198495906701364),(424,6789185535631103860788),(425,139100570230836),(426,9408956496205822763060),(427,1035945575462789254),(428,1035945575865442438),(430,1121496923066540182),(431,633902378285772162791220944948),(433,125909182669001),(435,9372085527150213128245),(436,14765301893),(437,1153045214564819104),(438,136901479866521),(441,9334737104521325355032),(442,53332421566486),(444,70126147083293487673917492),(450,15053020595190753755202),(453,138555176222816),(454,932334193106534532),(456,1062975421308510260),(457,1148555358832615535),(458,9371972920119111901237),(460,123709756727446),(462,307042379224654327991964811308),(463,828762940239978504),(465,1153061707776245979),(467,2550341649),(470,9408879933364500881543),(471,77078356174431381487894580),(472,14765047940),(473,140754199961652),(475,1139537709519003701),(476,139103523020852),(479,314468810091793610395690967065),(480,778319),(481,1040449724912705683),(483,139103120875677),(484,9408979012556504358964),(485,1148554809278128180),(486,3911173650675484753926),(487,68726389776452),(495,1139536611752910900),(497,1031425481684066356),(500,63776814450411633946804369),(503,53331481927709),(508,9298226487218318581813),(514,138001058660404),(520,116010826104884),(521,100616321048628),(522,56631627382837),(529,136904768413748),(531,963870935705747542),(532,14832746653),(543,8389361741),(544,553994437052121110),(545,1761476),(546,122608969900183),(554,14832083045),(555,14765596806),(556,140202162643145),(557,136354476040265),(559,16644866173),(560,9298122834053177974804),(561,76472712515359764841676853),(562,1679539),(563,1794203),(564,14362132566),(575,262472305979671133941301526556),(576,307041169708493860410606764060),(578,125357748543620),(579,125907235741733),(581,1122342),(585,1026920778988003382),(586,69825901346871),(587,1153061709319626935),(591,9445872513899338244253),(595,980486898419940576773024530461),(598,55529028624404),(601,9194758199),(602,311992929976338370547801489474),(619,14093885562),(622,563003286044237904),(627,9408979025202766422089),(628,1148557009912447159),(630,9335174015264341606486),(631,1859780),(643,15436906723),(646,1024101),(650,1026874047126208537),(653,7637744768020833730696),(656,56628540252182),(665,56630218121255),(672,14647106643978526801924),(675,1121523862779134005),(676,14647106643978795294738),(690,12282208403),(693,250093509938992624270833991716),(694,1024107),(695,572025879065796681),(696,8523726907),(697,69825901371465),(698,136904298651801),(705,68726255484973),(706,307042076661112988414421516332),(708,9408839381171007447110),(719,110621361574200783258705973),(724,569514685130579030131716055190),(737,463918595274366998),(738,1026906485336481820),(754,1794205),(756,120951178207249),(763,309517049934625056150236741636),(771,136354543149262),(774,1148544912465666193),(777,828762947488784529),(781,9335169523762027266236),(783,67627414970435),(794,69827176415279),(811,14698602646),(812,1787965337157812228),(813,4899258393),(814,5756068766866995945496),(815,1823994134176776196),(816,1842008532686258180),(817,140202699489376),(818,3318031),(820,7674638256168252833927),(821,1135024760620236853),(823,1319590975911280644),(826,14499618272979467206722),(827,1783483730447679532),(828,1819512527466643500),(829,1802455),(830,77077507502626042832748701),(831,3252549),(835,3252551),(837,12876304794493026664514),(838,14942340130748496445506),(839,14610298737421724516418),(840,131407076245695),(842,1135044010664624329),(844,307041169708493862060008423452),(845,8523849836),(852,9187307311654644162705),(853,9798992004),(855,828746445954875401),(856,990887036851585181),(860,1351688),(871,69219342092158518741434525),(874,16913375373),(875,684627416702812184),(882,15053106172381041975362),(886,15905841255),(890,1008886589873487968),(897,15089828501747556081668),(903,1013423726082072711),(905,8389435472),(906,9187491968584946090036),(907,8744783632613741494404),(913,828762947891437631),(914,47832447205383),(916,1842020080779730964),(917,62870046267194771252543621),(918,56628540227606),(921,125907236061309),(928,8389492795),(933,6778552373),(940,15101255863),(945,1139534414273069190),(947,262463237560086321246666539012),(949,3911007010341976702982),(953,136354073264332),(954,47832447000583),(955,8389435428),(957,136349240836228),(959,8389435445),(961,7268841412844082880644),(967,1819524075560099884),(975,69825901150270),(982,1044961022396891300),(988,86321931624583),(993,572017632728301606),(998,69825901346854),(1000,14647106643980540108804),(1002,1033125766064871882756),(1006,51132458672198),(1009,69827377741886),(1010,9408960997607634895005),(1015,463922444504735766),(1016,68725987065933),(1017,4899258385),(1018,68726859538512),(1020,64986552030355444596727918),(1021,69827176489022),(1022,1153061708313116883),(1023,69825297047574),(1026,2056412),(1027,140754468937948),(1028,34088551882774),(1029,77078356174452266839236630),(1035,29140413816857),(1036,981885336094474395),(1037,1148557009912430812),(1038,15369789641),(1039,60480052568134),(1042,140204713124072),(1043,17114521750),(1045,1148519072331612310),(1046,1049422282772512792),(1048,140754602909886),(1049,572017632124526614),(1060,1139548157295468624),(1062,262470492037476332793191841836),(1063,1116993323170717828),(1066,16980263069),(1068,572013784035156023),(1069,8117490733720645378193),(1070,1148522920622260386),(1071,1148557009912398008),(1072,109961364504585),(1076,9335052421375286984858),(1077,828762946816860199),(1078,1153061707440586905),(1081,60480052420678),(1084,136904768413849),(1085,495452589698629654),(1086,3691421716),(1087,68727664812061),(1090,1720525),(1091,8389435484),(1092,69827377766429),(1093,40136872173576),(1094,1941614),(1095,15089733919009360986118),(1096,14966071376),(1097,13758963869),(1099,113260906021007),(1100,1148555359906676919),(1102,110511187476625),(1105,14832083066),(1106,1121498015665127448),(1107,14899929238),(1110,9298059802902398771287),(1111,69827176489054),(1112,8523849820),(1116,7674566190327542120583),(1117,6778429490),(1125,1144038015242321948),(1126,1139528916715102370),(1129,563000534513197081),(1131,1008921229187940551),(1133,77078245444448225459585062),(1134,6510329929),(1135,69825498636361),(1136,20771337599837721755763337266649415684),(1137,8302025738899525206166),(1138,6510313545),(1140,14094467165),(1141,1351718),(1142,391851654179504153),(1144,16979828883),(1145,32946955232168386186657838),(1147,1035951624051941576),(1148,262474420603587145679784525828),(1151,8560320682276428357652),(1152,631416522429119541329473060934),(1154,3691421732),(1155,11990861078954968186946),(1156,1153061709319733421),(1159,1040442027123286151),(1160,34088551882790),(1161,262470492037476336092465086468),(1164,1957968),(1165,6778429478),(1171,1040455223410835663),(1172,140204712927451),(1174,8389607469),(1175,8389607525),(1176,140204712927415),(1177,6510329873),(1178,9408839379524223475862),(1179,1026930674592751688),(1180,1677901841),(1184,53331213467656),(1187,125908847091913),(1191,62871559003799854209179781),(1192,9482747975546707083364),(1194,17114554525),(1195,68725651185684),(1197,109960827248721),(1201,17614360275002762773107341820304703492),(1203,14430027926),(1204,1153061709319880894),(1208,1720413),(1209,391851654649405462),(1210,963880277191737369),(1211,68725986951197),(1212,1117010917370028164),(1213,563003283292266521),(1215,15369732229),(1216,119687567288493311217205314),(1219,4899151892),(1222,60480052568102),(1223,137454121574547),(1224,69825498677335),(1226,136904567234744),(1227,67625804152854),(1228,68725986893853),(1229,14698602649),(1231,1013423728363749521),(1232,463922444504735782),(1235,131406069620886),(1236,60480052314167),(1237,1012666085185398941849200246788),(1238,118204010143769),(1240,67627347927110),(1241,1153045213423935648),(1242,69827377872990),(1244,905324690909896837),(1247,14093983877),(1253,1010278759624158793230117781533),(1258,69827377815646),(1259,6789226060328819548254),(1261,1135030266232430748),(1263,4503091118163310555190002923003977),(1264,67102135271651103778979985),(1265,138551150108828),(1267,139104932896993),(1270,69825901346878),(1271,8523669584),(1272,69825901174801),(1274,8043748802220925706402),(1275,8302021207809422663822),(1276,8523710567),(1278,828762948696850495),(1279,6778445877),(1281,8117414159882596360325),(1282,463926292795433015),(1283,1139540462862303355),(1284,11879694501),(1285,8781650092015966797969),(1290,16980386002),(1291,9150657041529354633318),(1293,136901479891097),(1294,1153060608466002139),(1295,139104932864184),(1296,9445881505701738938530),(1298,2150190460839210870385627783020548),(1299,140754468765921),(1302,8301719449588602568728),(1304,574464933503090080909326614660),(1305,1013411082101039257),(1307,7674732831760427630725),(1308,2416123921),(1309,6510190621),(1310,1153061709118554287),(1311,14647012062339038109700),(1312,7047444454062500708488),(1314,120410550632592),(1316,130307430064260),(1317,1013430876330262673),(1318,140204511453359),(1319,14966071369),(1320,69825901404215),(1321,15053020599039849799746),(1323,60479918317645),(1328,77380661420770396583018518),(1329,3557138452),(1330,107),(1332,69825498677339),(1333,34088551653395),(1338,121509860581509),(1341,108313439338637),(1344,56631426072631),(1346,69825901404230),(1347,69827377815614),(1349,139102315454665),(1350,16980336850),(1352,136354408882380),(1353,1117010919182401686),(1354,1121522214787014809),(1355,55531847360520),(1356,55531847360537),(1358,8523849829),(1360,8389361723),(1362,1761373),(1363,1117014218254172317),(1368,17114521783),(1369,1135029716073300092),(1371,14764777525),(1372,168797668150216573936684183444274720972806),(1373,9298203974172413665476),(1374,8523702366),(1375,131398552559671),(1379,68727664844845),(1384,77078319285482020820205758),(1385,6778200069),(1387,118207567093831),(1388,69825297104943),(1389,1135030266031128732),(1395,1148548762098712766),(1396,968389382095954055),(1397,8191322725117680476198),(1398,139104865722574),(1401,56628540227631),(1403,125358420066436),(1405,16039813193),(1406,14831853662),(1407,68725987065885),(1409,1026940575902449864),(1410,122408425186410819356295234),(1411,8389386331),(1412,1148557009912430780),(1414,1121496923267866774),(1419,9445881522747390787746),(1422,14430052485),(1424,8389361709),(1425,68726725287965),(1428,118211594543305),(1429,144296838723706290810476723457673614475268),(1430,1040432681274720431),(1436,56629010030614),(1437,6912663560),(1439,1117012568382750917),(1440,1144052860529148088),(1445,1076486768202145926),(1447,6912663588),(1448,53332622778385),(1450,69826236964944),(1451,140204444491960),(1454,16980385988),(1455,76775275948592059533156377),(1456,68726389776420),(1460,828762948696744071),(1462,7248551953),(1463,7785431311701242953865),(1465,8486470663288422318214),(1466,1035946125218201747),(1467,101165338599559),(1469,101165808427143),(1471,9335178527112722612397),(1473,6789122479188201316485),(1477,7305658333200229924999),(1478,855785096552300583),(1480,125908847050953),(1482,118210789040263),(1483,59380540940324),(1484,1004423673720004748),(1486,68725987041367),(1487,68725986926665),(1488,1126026915805282482),(1490,29139004497942),(1491,122060220588185),(1492,9445881505701805949078),(1493,14765596805),(1495,1013431976714698897),(1497,17114521753),(1505,15369650377),(1506,1153061708313141438),(1507,1139548160517439645),(1508,69825498636355),(1509,69822679760918),(1511,140754200338633),(1512,118211594543254),(1514,16980304029),(1515,1148557009912316094),(1516,139644487000131),(1518,9445872502354197823694),(1520,1148518522240155798),(1521,140202162643094),(1524,69827377741879),(1525,15101255833),(1526,14647165198473687015494),(1527,14832099453),(1530,1843419),(1531,69822679785494),(1534,15369773261),(1536,15101255837),(1538,14899929286),(1539,122060220809351),(1540,122060220784775),(1541,14899929223),(1542,69827176489015),(1545,936859236700397701),(1546,7379382246452679598104),(1547,7564070381717485133959),(1548,626467786025530756280291500194),(1549,140204713017569),(1551,140204713124024),(1552,9335178530957926088861),(1553,69827377815607),(1554,139645426655299),(1558,123707407409302),(1560,572025878663061559),(1562,139102650998985),(1563,1035881795063144486),(1564,138003609215111),(1566,15369732297),(1567,1802387),(1572,128107199135909),(1574,140754468610253),(1576,1153061707440586897),(1577,7382573073),(1578,138554371571901),(1579,14831853648),(1580,115461875048528),(1581,887310291930628229),(1582,1040435979809603719),(1584,1033125767164584837124),(1588,77380661434355418943291554),(1590,69826371084375),(1598,16040902799),(1601,1677885457),(1602,1040449724912951449),(1603,29139474292761),(1606,15369691337),(1608,7382769737),(1609,53332488560657),(1613,47833453633555),(1614,139104932921569),(1615,9335174024063388229832),(1616,16846127300),(1618,1153045214430617760),(1619,968375087236694163),(1620,16980386007),(1621,463918595274121235),(1623,495452590436966473),(1624,495452590638293065),(1626,51682885181459),(1628,47832447107091),(1629,13503584176538181550119),(1630,140204377366732),(1632,1148555359436914863),(1633,1008890439305035872),(1634,1148557009912447198),(1635,47833655205913),(1637,2576128491667288936085707345477676),(1639,1116992768985079833),(1640,15235514564),(1641,6510329933),(1642,1026938368556441637),(1644,572017631654699070),(1645,1031446924644434117),(1646,1008926177124515936),(1647,262474421489161483201370275844),(1648,60480052158502),(1649,495452587550883862),(1651,55528894382100),(1653,3959857172),(1654,1067474069577007261),(1656,10773389486384832880644),(1657,391847256133115929),(1660,6778429448),(1662,262474119257666047147497807878),(1664,69827377815653),(1666,37782953658532082238308398),(1667,123707407655065),(1668,69520245219352135872135302),(1669,14905446623357744545814),(1670,9335178526560819085469),(1672,463918595744276548),(1673,423386197419933721),(1678,7895909108658213396501),(1680,8449347462419258081413),(1683,572010484828921881),(1689,4685936917166730846270),(1690,56631627276341),(1692,262474420603564631530274086916),(1695,1035947774888738918),(1698,33551491928950896100589612),(1699,140754199961753),(1701,140200551743650),(1703,68725651185700),(1705,463924093772177433),(1706,77078245408419437031456921),(1708,4686036002953455116317),(1709,1153061707239112815),(1710,9335043388883439165585),(1712,105015642783906),(1716,6912868399),(1717,1008906931979452512),(1719,572013783363952702),(1721,7637857358011517993096),(1723,136351724003460),(1724,1148554806526181472),(1725,76170886956403917052772485),(1726,55528894210073),(1727,136349710737540),(1729,1117016417277452433),(1730,47832447000596),(1731,136354543165644),(1734,84122774044726),(1736,8523669559),(1739,463924093772226582),(1744,1148554259522642124),(1746,981896882443313287),(1749,572013784303591497),(1750,77078245408419437501218966),(1752,60150848751903525773131908),(1753,1135007721545826428),(1754,572013783363952662),(1755,40133852299281),(1756,1040432131183337622),(1758,1148554806459515033),(1759,6778478645),(1761,7637857366808617689224),(1763,8449622215535994978509),(1764,9445881522747860287661),(1767,9445872513895646904477),(1770,16980336836),(1771,6789226047682825142359),(1772,136354810372113),(1773,9187527987482803634230),(1774,53331213467665),(1775,9445881522748531531966),(1776,1153061709319626942),(1779,837764099563708551),(1780,423386199232012295),(1782,9371990951566763212966),(1789,9445881522747927412910),(1790,4612240021110173220910),(1791,828762947488784520),(1793,1148540514217820232),(1799,1148544363783618662),(1800,314468810091802611547632033836),(1803,71334740861516989099909265),(1804,3557179437),(1806,105010273116213),(1812,1130507972356915350),(1814,1022421581367271574),(1815,391843407708004377),(1816,83021651173429),(1817,9335174025161019752520),(1819,15053020599040118308930),(1822,122106193731505509976342548),(1824,1148557009844887648),(1826,9408979025202230313134),(1827,950363987329343654),(1829,47832447000593),(1830,8191286718314249896081),(1839,1837510434241421316),(1840,463918595073040409),(1842,125908712800453),(1843,463918595274367001),(1847,55528894136325),(1849,4899242001),(1850,990902429813047449),(1853,1139521217516249241),(1855,572013783833829449),(1856,56631627538511),(1858,123615875104352918053109764),(1860,3556974597),(1861,9371927889075674161278),(1864,15053020599040118112285),(1865,69825901322327),(1868,15089733919008555704326),(1869,486444291670188037),(1874,463918595274473497),(1876,140204712952033),(1878,463922444504342535),(1879,495452589698260999),(1882,69825901027381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739508 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e21080790ef5 0x2ac31f814b07c9 0x128c6a5834f0b4e 0x1f6410a87af15fa) (w 0x276c23687af1322 0x152406c872880f3 0x12944c083850157 0x25dc2bf84df07da)) (q (w 0x1e421487051646 0xc6400487d70406 0x1f1423687cb0ef2 0x1ebc02786e70382) (w 0x155c64687a101a6 0x15c0d040798082 0x35dc2f583c90416 0x1ebc25587d91a96))) (q (q (w 0xab426f849d15da 0x145c64687a100f2 0xc6400481c50382 0x11b40598003009e) (w 0x10602080d30f5e 0xed40f08c5504f9 0x15c40e852a80af 0xab4020831904aa)) (q (w 0x272a020c0b3009e 0x15e07787030a92 0x1f5a020c0411879 0x1244247870511a6) (w 0x1b9c3d78c3d08da 0x26c203cc041009e 0x2ce30085ff0b5a 0x13c373897b0fad)))) (q (q (q (w 0x2602063c0790082 0x137c07180db0a82 0x1de43e5843f12ae 0x1c1421484590f42) (w 0x1e402786e7018e 0x31e23680410fae 0x34e39480a91d31 0x26443d08a9102f5)) (q (w 0x1f6423680790936 0x222438240d9818e 0x1e406387d901b2 0x34c37240c78fae) (w 0x1f5c3e5877901b3 0x1e406389470f42 0x31e020804f0dce 0x165419a88730871))) (q (q (w 0x178c2ff414b8952 0x6c2fb417b88de 0x3a24020401b9d5a 0x30f20f0c04f0dce) (w 0x4220f8c0c7093a 0xdfc1bd855707ce 0x2bb422c833f0fb2 0x31c0018319128e)) (q (w 0x4265d287048007 0x1b9c02080c7093a 0xabc7234203809e 0xbcc44c82391722) (w 0x10402780090586 0x31c2f580eb0406 0x13c09186e6844f 0x164c419427181d6))))) (q (q (q (q (w 0x12461042938956 0x294c1cb802f149a 0xdd421e89ab19be 0x172406d81e10012) (w 0x105c14987d9083e 0x1f1407582031722 0x1e400187a1006e 0x38438287790f96)) (q (w 0x10402786e704e2 0x89c3ad4049818e 0x190416c870519e6 0xa4c3ec80490b22) (w 0x10401b87c501c2 0xc3d0804f0dce 0x2e442e48079018e 0x126075820304e2))) (q (q (w 0x1045d281f10e09 0xa620f8c04f0dce 0x2e442e88203855e 0x80a113c2f3009e) (w 0x89c244849d1032 0x22641798c7d0316 0x31c02080370bd6 0x7c407a875b0092)) (q (w 0x13c37380030f42 0x164c6368e368093 0x1243ec84ab0407 0x1f2c3bc81f10e06) (w 0xdc3e2807903c2 0x31c02080030f42 0x38da024c04f0dce 0x78465a86610f96)))) (q (q (q (w 0xdc3e28ead0ef2 0x1e8402484a3018e 0x1b9c02080790006 0x38b415e41f1809e) (w 0x138c1f383bb055e 0x32f417984990b0e 0xdd407580f50eb6 0xc6410187d903e2)) (q (w 0x78465a86610f96 0xdc3e28ead0ef2 0x12425180c70082 0x1b9c03c80030f42) (w 0xa8c1d74003809e 0x1260e0827c806f 0x78a03cc49b10b5 0x84c2d841e183ce))) (q (q (w 0x70416641e784ce 0xa8c18482f7041e 0x7c61718ad88383 0x1e82101c00111ed) (w 0x34fa109c7910fde 0x327a113c7730002 0xd6c0ee87a10002 0x161c6d08b1684e3)) (q (w 0xaf624786451836 0xda421987830679 0xaf451342c38826 0xf9c2da42bd8c8a) (w 0xb362c984a309ee 0xd9c3e283059cfe 0x123c26c87270586 0xaac16343098fb2)))))) (q (q (q (q (q (w 0x35fc6c3870f012a 0x2ff4732830716f6 0x1c9c184827112fe 0x107c210848f0866) (w 0x1c9c15e8435142a 0x172466087c4812b 0x2fdc218872d0fb2 0x2e6416383250496)) (q (w 0x3574042825f03ba 0x3ac393835b093a 0x97e082875b1afe 0xe3c1c4840d146d) (w 0x81c06a81450862 0xaf653d8432828b 0x1c40c981871482 0x61e05081fd1afe))) (q (q (w 0x264423b832b0d1d 0x285a183c0b703de 0x2ec3f78233045a 0x32f4190808919a2) (w 0x128c22283070fb2 0x1de41ad8145030e 0x6407e80eb0f96 0x2543d78d7f00e2)) (q (w 0x28412f87050326 0x2260c9809508b6 0x5160c9809508b5 0x21e6bf80870579) (w 0x2824018832503b9 0x1c40c980a30176 0x5c40be88688177 0xc84005840d0e56)))) (q (q (q (w 0xbaa005c1930862 0xbdc10e82c515f6 0xeac62683030c9e 0xc43938a09018a) (w 0x25c44887af0642 0x21c05d800b0b92 0x97c044814507ee 0x64c03880950f5e)) (q (w 0x185a005cd7f06b6 0xc62f58dfb069a 0x7c2bd86611cbd 0x377a00fc5130a22) (w 0x1e82038cc6910ba 0x1e42005c1070016 0x2e393800b1cf6 0xcca043c5930f85))) (q (q (w 0x93c0da83cd11f2 0x9a413685c1049a 0xa443fe84488113 0x2563238b57097e) (w 0x17f42ff857f11c1 0x269c34840bb847a 0x45ab80950522 0x1f6473f87c4812b)) (q (w 0x21c3cd40c58f42 0x129a0a2c2e10002 0x48c1f7805f147e 0x36c673405f824e) (w 0x109c124801911f2 0x18a416c829d052e 0x7442bd8679160a 0x57c48d8b97039a))))) (q (q (q (q (w 0x1d943ce85931b7e 0x1e6428a8cd509da 0xb3c36d80010f36 0x5c657d84e68033) (w 0x6442f855b0f0a 0x32444ca878482fb 0x640be87a50b26 0x213200cc0010f36)) (q (w 0x246c0af81d114d2 0x1e1413187991b7e 0x16d41fb83f307da 0x1e6c2c987650f3a) (w 0xce4542417d8002 0x57c0eb81fb0d0a 0x1e1413187991236 0xb7417183f707da))) (q (q (w 0x1e6c2c9862909c6 0x16d20c3c79d0002 0x164c0be818709b6 0x201a0bec0010f36) (w 0x1e14131879908c6 0x13a20c3c643059e 0x1e940c383f71232 0x6600c82a302fa)) (q (w 0x6600c81ff0f2d 0x1e9438c84c701e1 0x43cd81d5028a 0x5f624780190e9e) (w 0x1b6c3cc891b0a29 0x43cd81d5059e 0x5f43cb80190e9e 0x17642ad897482fb)))) (q (q (q (w 0x190c16786db0552 0x1e6c0ea81450f4a 0x5f400c874f0002 0xc5413a852c830f) (w 0x20c401781210b0e 0x156c2ec8de117ae 0xbdc6e441dd8c86 0x190c0ee82f51a96)) (q (w 0x5f40c3865b0f0a 0x1d3c0ea81450f4a 0x43cd87190032 0xb1200cc2cf0db6) (w 0x81c090802f093e 0x37845eb883103fa 0x190c2f580011c8a 0xcdc1208230828b))) (q (q (w 0x61e00c87a082fb 0x8020eec1931c99 0x42c3bd41fb8ba2 0x7ec22541fd8202) (w 0x1160858135008a 0x1aaa085c5cb0401 0x7ee5bd8139004e 0x1ea43c389f10d7d)) (q (w 0x13c3d342078f66 0x40808b74843b 0x1d4c027874c8203 0x89e6e38226847b) (w 0x90626884cb19b9 0x107461a8a8d13e9 0x9362bf8b548493 0xba010c02118c1))))))) (q (q (q (q (q (q (w 0x6e212fc4c9099e 0x134460441b98c8e 0xa4608c842684c7 0x2e0a120c4c10481) (w 0x63c60b42bd8332 0x4a60968128858b 0x1aa2181c1971495 0x241174307854a)) (q (w 0xc260008ad0845f 0x244a18ac0091831 0x63c04042fb85f6 0x33625480cc8103) (w 0x20a025c19d0095 0x407440138026 0x3062cd80c08107 0xfa2074c4cd0cf9))) (q (q (w 0x63c03f419d8332 0x68e0da81a280ff 0x42a190c24b1a15 0x42e2e582e7056a) (w 0x14942948221038d 0xad64748d4e8443 0x6bc29585770485 0xa841004243856a)) (q (w 0x42437342b584aa 0xbd42d180828213 0x1f2c00087c08657 0xce6083844c8667) (w 0x222a0b2c00502c9 0x1963c886c700ca 0x7dc0eb80250621 0x1a41978cab0cb6)))) (q (q (q (w 0x104421843119d4a 0xd36241802e867f 0x10744b38bd10b51 0xdbe53a8baa86d3) (w 0x7aa0b1c10302c5 0x974653829905e2 0x1d403786ab0786 0x175a178c10d026a)) (q (w 0x7e21bbc0010abe 0x110c08881a9064a 0x134c603867b08da 0x6a6413841d0e36) (w 0xe2c321849d100d 0x1a343e8832083f3 0x178c2bf83218d1e 0x68a1bec5ff0c02))) (q (q (w 0xc2c24341a385b6 0xfec03383611ce6 0x1d4418386bf06c3 0x3f419286aa86ff) (w 0x2dec09981af0e66 0xcbc1bf818d120a 0xdfe3d780010f52 0x2dec09c829500f5)) (q (w 0x10ca14ac18d01ce 0x17721c4c49b063e 0x8fe41285d7047e 0xe3e07280dd11c1) (w 0x11ec04483eb03ae 0x17fc49685b50a76 0xcbc32085890b22 0x75c1c782688753))))) (q (q (q (q (w 0x17041f883eb0166 0xcbc65785b50a76 0x39422080ba8167 0x14c414e876b01d6) (w 0x16542cb81cd03ae 0x37423d88e08177 0x16c03082690bfe 0x14e40fa85c10b72)) (q (w 0x128c05985950176 0xda202dc32f0752 0xc943c140b3821a 0x17242e582430532) (w 0x2cc3cb805b0b8e 0x47c3d5871b0ed2 0x13c3c380010f52 0xa946bc877f0f4e))) (q (q (w 0x9dc355405b8ea2 0x16a059c5d10842 0x1ebc37d875105e6 0x4d40c9807a80b7) (w 0x2b6c1d185d50266 0x4355842101fa 0x4d401f818a8177 0xe8c2e985d505da)) (q (w 0x456d85f108ce 0xea201fc103001a 0xfc2e4891105b2 0x17e40ea811f0176) (w 0x2bcc0d18b4e807f 0xfa05dc2831972 0x140418f8663064a 0x24140d78a810e66)))) (q (q (q (w 0x1e1c5d98797065e 0x1bec3d58769009e 0x1ebc00087a900b6 0x16e70e8144807f) (w 0x43d488bb0f4e 0x10740f041038496 0x13c0338786828b 0x1afc28687a703ea)) (q (w 0x34220c5c1d501ce 0x9dc0d1c2ef13c6 0x62c3a88255056a 0xa9c3d486431af2) (w 0x68a0c5c00102ba 0xa8412a82b516d2 0x16442e088da8347 0x75e0ea89a91502))) (q (q (w 0x1e9c18c855b11fd 0x7863c380e10efe 0x190c5e78d7d0f4d 0x7863c381e10f62) (w 0x1d042f181b3001d 0x15e449787770c02 0x90e1928442801f 0x6fa13bc55f0bb9)) (q (w 0x205c37d8241063e 0x73457541bf8496 0x164c4eb87f90946 0x26fc0ee807a8507) (w 0x27b456b879e80f7 0x104c0598c4883bb 0x10b2176c34b0846 0x2e5435543698c1e)))))) (q (q (q (q (q (w 0x7cc16a438f9b62 0xa8c08c828283e7 0xea620e8b728747 0x8d614c823503d5) (w 0x44e12e8113194e 0x3fc12e82350535 0x403780750dea 0x379c35540ff854a)) (q (w 0x6140c4813d027e 0x5b42028640827f 0x164466189b902de 0x15e45cb8537035e) (w 0x1ecc60f87b10efe 0x1e9c28181d514a2 0x5b600087a90ab6 0x17740b681050ea1))) (q (q (w 0x9641a0416d826a 0x330c10e85091a6a 0x3fc03a87510d56 0x43d4816d00de) (w 0x1d4402782c080df 0x1be03782a5054e 0x1d44000855f10f1 0x14240378787140a)) (q (w 0x62a03ac0010f52 0x3fe03782a7052a 0x17746bc837f007d 0x1d43d3806f0f0e) (w 0x5be0a3802082db 0x47c43e803f120a 0x40e08187b0807f 0xfc482816f047d)))) (q (q (q (w 0x1cb407c810310fa 0x1ea408f80ff0496 0xfe03a87a70002 0x1d44152816d05d9) (w 0x1bc03a87a7007e 0x1d638d828a807f 0x170a07fc4b30269 0x1d43a880ff01d6)) (q (w 0x1ea40378787054e 0x3ad43d440758002 0x64c10340ff8002 0x1d440008105161a) (w 0xfc3d9807501fe 0x1d63d7806f80de 0x3fe21e83c50875 0x15fc11d888f0709))) (q (q (w 0x15c447c41039a0a 0x298c2c9878f010e 0x1aaa043ce890cbe 0xd14215416d86de) (w 0x3ab20b7c55b0632 0x399c3ae418b8956 0x22141a6421d8f8e 0x13140174235885a)) (q (w 0x6cc0a9423b807a 0x13e4241817e82a7 0xa2e261802e847f 0x53a11fc23f09f9) (w 0x53e4d9823f0986 0xb9211fc0750f2d 0xa5626982f30232 0x172461c8b4b088d))))) (q (q (q (q (w 0xba14cc63d0c7e 0x19a4061808d013e 0x1024201802e813f 0xa6e11f86dc8187) (w 0x36b2160c3eb0709 0x2840f542e58946 0x172419481d6869b 0x7aa0ebc449089a)) (q (w 0x10c320829f0472 0xdbe11b81ea8473 0x9f20ccc19910b5 0xafc024437f9406) (w 0xafe31c85cb0093 0x4f45f0834d0301 0xd6418b86ab04ba 0x3a4106802f058a))) (q (q (w 0xbc1ac8316827b 0x1aac03980851ae6 0x3a409e8115021e 0x13340a0807e81d3) (w 0x294c67e8e84827b 0xdba0a0c3ed07e6 0x6246aa8e29008e 0xbcc3ae4047820a)) (q (w 0x9761258e188303 0x19ec30780450191 0x97c1248c04808b 0x18fa064c009186a) (w 0x177c26b424995f6 0x10744938234862f 0xd3620e8884846b 0x2140458d4b027d)))) (q (q (q (w 0x168404140858012 0x93c02c8126827f 0x1fd43dd43598d1e 0x8ac06d810286df) (w 0x49c2db83c10076 0x49446e89410cb6 0x1eea01dc06907ee 0x31e063822b8efe)) (q (w 0x336a1d5c77f0f11 0x23743c843af89a2 0xf06269832a876b 0x24d41648b7f041d) (w 0xf0e00485eb0656 0x36fc0af88f91235 0x157c43c8752878b 0x8b40f443cd8002))) (q (q (w 0x78c1ec8b94845b 0x176c2af8a1d0552 0x1e9a0f1c0010bae 0x7721d7c649075e) (w 0x44a0eec2e11c62 0x222006c001001a 0x3ad4378408994c6 0xf4665487ae8227)) (q (w 0x4921ebcbb30fb1 0x72a1ecc059147e 0x14b20e5c4b7097a 0xc741c18027111a) (w 0xf760fe8bd0863b 0x1e421f0c3f31099 0x12b43dd43e991ca 0x2c744bc43eb8006)))))))) (q (q (q (q (q (q (q (w 0x1d6c33d814917a2 0x1eec3bf87d707d6 0x1c1407083e90006 0x10743d786e7154a) (w 0x1eec3bf87d687d7 0xfac0018bd507e3 0xfae55287af07d2 0x15945748b2902d9)) (q (w 0x195c017416d883a 0x83e004820e87ff 0xb4a164c0090591 0x2442e42d38012) (w 0xbde00482f68807 0x28c2204c0091441 0x243b1440d8012 0xe36004838c882f))) (q (q (w 0x27d2193c009064d 0x246b044218012 0xd3e004834e884b 0x27821a8c00906a1) (w 0x246e744278012 0x10e60048e7a8857 0xda21ec0091ce9 0x246a540378012)) (q (w 0x11060048b6e887f 0x2332222c0091841 0x240ce44478012 0x1fe004807e833b) (w 0x28ca1bcc00906f1 0x24078444b8012 0x70600481c081e3 0x1c2085c0090215)))) (q (q (q (w 0x2416140718012 0xe3e004838e8587 0xfaa004c0090279 0x30041f5413d9952) (w 0x38409e80a487d7 0xfac3738aa50e0a 0x195c0a48174814b 0x1eea09ec41d17a2)) (q (w 0x15cc1eb4175809e 0x1ebc3c880a50f8a 0x1d6c4ff87ba87d7 0x128c1178ba70486) (w 0x1e441fb83eb09c2 0x8be3d780a5154a 0x1f1405281dd07ad 0x222422387d683bb))) (q (q (w 0xc06483f087af 0x7743ad83d70fb2 0x77611787af0e0a 0x1d6a0bac9ff02e9) (w 0x8bc0ee8175190a 0x2fac0524175814a 0x41c549417582ea 0xaf43bd41dd883a)) (q (w 0x164410d422f96ee 0x19ec5e88aa68437 0x41c0ba8657083a 0x44436b40a5814a) (w 0x399412f8bd11816 0x1074121842f110a 0x5d6131838c8223 0x9840a2c6430289))))) (q (q (q (q (w 0xaf608c813c84c7 0x43708eb50da6 0xe3413186ea871b 0x15cc375438d8002) (w 0x1b841c6855f104a 0x2a1a1c6c9ad0002 0x2d542c089d51c22 0x1b8c17c86eb049a)) (q (w 0x1ba41fb80010dc2 0xba126c9ad071a 0x98420e8be3110a 0x98408843d78002) (w 0x4464d6824d0002 0x1ba4088877f0dbd 0x44605289ad071a 0x1482126c3bd1bf9))) (q (q (w 0x43c5813d01d6 0x1d321c6c111014a 0xaf6088838d057a 0x1e246be8bd50ded) (w 0xaf608886d9057a 0x98441281450abd 0x1e4c4588794828b 0x23e4143874c871b)) (q (w 0x90c55082650236 0x255c06d80e31a9e 0x1d841eb80eb1642 0x1b64000878b0f1a) (w 0x1e4c1d5838d0f26 0x2945528111057a 0x384465867a8223 0xe2a132c8b110fa)))) (q (q (q (w 0x1bea0d4c0a50352 0x10ba143c0e117aa 0x229c1d481e3075e 0x1ecc75a87510232) (w 0x142420e80010f52 0x1bd20f1c41d142a 0x6fc60581790486 0x10c2328240837f)) (q (w 0xb644b388a70752 0x6fc3a88a870232 0xe2c00087a90f66 0x1234017404383c6) (w 0x99208cc4bd0396 0x234c37841bf954a 0x19ec24881bf0eb2 0x2a940f1838b0086))) (q (q (w 0x49a021c0a50222 0x1e9c0a887b1050e 0xaa20a8c0690f66 0x157c2ee81510eb2) (w 0x40888aa50086 0x22c41c54043814a 0x1b7433d848f02a3 0x44455280430dd6)) (q (w 0x3ad40354043814a 0x43c587950f0e 0x10e05281110086 0x10c0d480010289) (w 0xaa2035c0a50222 0x191c14c85db012a 0x10c0358001097e 0x22140084043814a)))))) (q (q (q (q (q (w 0x41c4cd8b7317a2 0x294021841d0002 0x9bc0ab87528023 0xf4c602404394ca) (w 0x37540a483150842 0x10745458319128e 0x2ca40a4867a80d7 0x4460088095883a)) (q (w 0x1eca0a2c0950dd1 0x22ec3da4157802a 0x1efa0d4c24b1d6a 0x6a412581bf9176) (w 0x414082a9132a 0x22c404a875c8353 0x156c035864c8397 0x1ef2035c4d9179e))) (q (q (w 0x5b438341e3812a 0x22c40f18d7d012a 0x1b7c3bf814482db 0x6a40e5806b02da) (w 0x5160528011154a 0x35f43ed8bd50e11 0x1bac03587bf0efe 0x1ae0528011028a)) (q (w 0x294552811102a1 0x44035815700d6 0x265455882a880d7 0x1f1c06785208223) (w 0x1ba2067c0010eba 0x10a437e41458192 0x1dfc4ab80e10cf6 0x307c30e8459019e)))) (q (q (q (w 0x33e55881110552 0x323436f877f0289 0x44552806b019e 0x44027806b814a) (w 0x27fc2238754819f 0x43da877f0f8e 0x92c75a81be8223 0x10c61a875c828b)) (q (w 0x51421a835b0ebe 0x1efc1048ab28087 0xa941418ba7088e 0x85c4cd802f0086) (w 0x246a021c111020e 0xa0c3df88bb10d6 0x51400a875082a3 0x1ac06780430222))) (q (q (w 0x542021c0a50022 0x444021810d054a 0x294008806b019e 0x1dfc06487c68087) (w 0x75a088c0010f6a 0x446088810709a6 0x1d4c3bf80c90eb9 0xa9417841118222)) (q (w 0x1ac06780430222 0x143a008c0a50022 0x1204021c3a50742 0x296345847c80d7) (w 0x39fc3ee84530962 0x1de43c888df065e 0x292067c7a10f96 0x38f2052c4530956))))) (q (q (q (q (w 0x10c035868d01c2 0x44619a8a8480d7 0x4440528e9300d5 0x1eec281815f0086) (w 0xedc3e280cf0006 0x1e843e587790fae 0x10e3ec86e70022 0x11fc0708359102d)) (q (w 0x39fc3ee845300d7 0x1de43e288df065e 0x443c887a10f96 0xe942fe40a58dce) (w 0x114c255806b019f 0x1f642f087cb0ef2 0x54600887910f42 0x33a035c8dd00d5))) (q (q (w 0xac15b40cf8bc2 0xfe4192852b0d9e 0xb643f1402b8d56 0xac0f28115053a) (w 0xabc3bf87bb0a0a 0x1ebc38281910aca 0x33c035846f08e6 0x1de40a88be90eb6)) (q (w 0x1b9c3c8846d0f96 0x1f6402185f9014a 0x2962fc80c680d7 0x26d2035c04300d6) (w 0x10c03585990962 0x10e00887a10fb2 0x1b9c3c887790621 0x1e843eb83b70f8a)))) (q (q (q (w 0x164c3c88cb10022 0x1e843eb83b70f8a 0x9a2035c7d90022 0x18942de8eaf1d32) (w 0x1a341c2878f0b26 0x1eec0af87cb0ef2 0x443d087d90006 0x1f6400187bb0222)) (q (w 0x16ca063c0110f42 0x361c5d740cf87ea 0x123c06786c70816 0x15ec1cb8a570f5e) (w 0x1b9c06380030f76 0xedc3e287d90b26 0x1f5c03580110f42 0x1f5c1db87c51d26))) (q (q (w 0x1ae00887a10fb2 0x1aa012c02505f5 0x10e3ec80431162 0x1ae049858b0775) (w 0x6e09180db0035 0x7bc34780590249 0x102202cc0f5173e 0x12a4195884d0422)) (q (w 0x385a049c4d90946 0x1dcc1fc84070626 0x24cc363860d031e 0x1de423684750126) (w 0x194400887a10f96 0x18044aa87d709b2 0x1e4400187bb0af2 0x48c16f80db00b2))))))) (q (q (q (q (q (q (w 0x20240848169173a 0x1f2c3bc83b70fae 0x1b9c3ad80f50086 0x1f1202cc0110f42) (w 0x1b9c3ad80f50a42 0x16602c80110f42 0x1f2c3bc846f0075 0xedc3eb879107d2)) (q (w 0x29437380110f42 0x1e843e283b70fae 0x23c3c840938022 0x207a063c0110f42) (w 0x48c07180db19be 0x1eec00887a10f96 0x22642c88a570006 0x17ac3dd84a3094a))) (q (q (w 0x1e8406380030fae 0xdd424040cf8022 0x334c26f8ba51b2e 0x1e843e58779019e) (w 0x10dc48040cf8022 0xbcc07585030946 0xe14737870282a3 0x5da0abc48101c2)) (q (w 0x234355816100e6 0x8346d68773058a 0x24cc1f386c7031e 0x1144238870509c6) (w 0x1f2c3bc846d02ae 0x1f5c2f580030f76 0x1e84297814b01d6 0x16ba0abc4df0022)))) (q (q (q (w 0x15ec1f98cbd0726 0xbcc0a88157072e 0x1f5c2f5898f019e 0x141c3dd80110f42) (w 0x33e29780c70006 0xbcc31e85df0bf9 0x1de400d85790946 0x6e00887a10f96)) (q (w 0x6f400d87030dc9 0x33c2fc8b610ca2 0x1de406380030f76 0x443d084d90f96) (w 0x10c37380590126 0x4466787a08037 0x1e440bf834680b3 0x10c084895500b2))) (q (q (w 0x1b9c07a801b0f5e 0x16600887a10eb6 0x3902049c0c309ed 0x31e02180590036) (w 0x2ff401583ad0ee5 0x8ac015c4910a0a 0x1c142b2819112aa 0x1b9c021812301c2)) (q (w 0x1f5c02c801b0f5e 0x196a067c7c5018e 0x1e4437382af171a 0x3ac021805905e6) (w 0x31c3eb80a5019e 0x2c1c3ee84b4819f 0x1de410989970bfe 0x1e843c8832f0f96))))) (q (q (q (q (w 0x1ebc5fe8773077a 0x2e9438289550022 0x24a084c7d70c3a 0x267c6d686070be2) (w 0x42407584c7032e 0x194021805905e6 0x14bc3d08791065e 0x1b9c00880c7019e)) (q (w 0x1f5c115801b0f5e 0x31c3eb80a5018e 0x334c01184148037 0x29a011c0db0316) (w 0x241a021ccc10b8e 0x16dc2da81bb0b2a 0x196214819880b3 0x1e843ec84ab0769))) (q (q (w 0x92c06540938022 0x12ac69940a585c2 0x137c2368ab6814f 0x1f6400187bb0956) (w 0x24e04980110f42 0x1a840d88b4f0b3d 0x32441f786750b0a 0xfdc45d89770b6e)) (q (w 0x31e25284a90496 0x24c30e87cb0ef2 0x443d087910eb6 0xe4a065c79111ba) (w 0x25dc3eb8c910bd6 0x1e4404980cb07ee 0x1f12065c791149e 0xe843b98d11027e)))) (q (q (q (w 0x1de42728481072e 0x128c1fb84d90f96 0xf1c2fc84a9094a 0x24c3d087910946) (w 0x33e06587050022 0x10fc17a8ced0889 0x24c24e85eb019e 0x6c0658705031a)) (q (w 0x624075887a819f 0x6343e28c7d065e 0x6c06587050f22 0x164400887a10946) (w 0x10c418f836e8213 0x17244aa84290ee6 0x164408483090b42 0x32c38280930c7e))) (q (q (w 0x1944251879107ee 0x82084c7d709b2 0x99c40482690072 0x33c08482d91222) (w 0x92c065801b023e 0x1eea01cc3b50eb6 0x1e440338a971bb2 0x1b1c005822e819f)) (q (w 0x23742518223019e 0x6c0658705093a 0x3432005c7910556 0x355419583c30592) (w 0x1364251818d020a 0x2c46e85eb093a 0x1c143c880930036 0x84482400b8196)))))) (q (q (q (q (q (w 0x92c198828510fa 0x128c17982488197 0x194401c879111ba 0x2e26c80930016) (w 0x21f448280211a15 0xe6125872504ba 0xd6c00180350f75 0x103a005c00b0007)) (q (w 0x13fc6528c4d1b06 0x35643eb4093891e 0x6543e5803d0126 0x6c00587af0e0a) (w 0xd9c6b787c4819f 0x1e843c880cf0c96 0x1f64170800b0022 0x426072837c819f))) (q (q (w 0x1f5c1de82691642 0x13e4049877308da 0x1f2c3bc803d06d6 0x1e8426381950496) (w 0x6c00587af0022 0x13fc6528b3e82a3 0x9342ff4157807a 0x35403d877282c3)) (q (w 0x1ee098818508ce 0x6c0058c2d0f5d 0x112c06741318556 0x1d6c00587af0036) (w 0xa439940cf8556 0x1dfc09c81fb0f76 0x65407e8d7f0fae 0x4c43ad81510c8a)))) (q (q (q (w 0x2c3d780cf0556 0x112c38240298036 0x2c3d7801b0052 0x65400d40298556) (w 0x312067c00b0f5e 0x1e841b387c5059a 0x44067800b0f5e 0x10ca062c7910fb2)) (q (w 0x1ebc062864b02ae 0x1f5a062c0cf0016 0x314236848f1162 0x3163ec800b0f5e) (w 0x27462e8a451031 0x2b42338d82819f 0x62427b88e3019e 0x2b60828195030a))) (q (q (w 0x1c3c10585f300f5 0x10c0568607091a 0x131c17980470312 0x3140088195020a) (w 0xa400587af0036 0x191449480928087 0x13fc25c80c280f7 0xac6aa409389f2)) (q (w 0xe2409d85e51b42 0x20143eb877f0f76 0x10c0cd849100f6 0x2c3d7801b018a) (w 0x1bda001c0030052 0x1aea005c70911be 0x1af436586bf11be 0x1e9444486f88037))))) (q (q (q (q (w 0xae717875e8053 0x1d843c680870f15 0x2e9407780f311be 0x10e60a800101c2) (w 0x440148aff0015 0x1bac102879480f7 0x640058043015b 0x1bea021c0030022)) (q (w 0x31614d8787040a 0x1e8a021c0110086 0x1ec45640298052 0x1ee00880290956) (w 0xa403d80ad0015 0x3cc04340298022 0x3845d2807b81de 0x1eac3cb86fb010f))) (q (q (w 0xa6c3d987a90ed2 0x400880430052 0x24cc00d40298006 0x1d425581930087) (w 0x2b60148011059e 0x1f241978ddd0035 0x416780750f2a 0xc0148011015a)) (q (w 0xb3a00dc0290326 0x31a056c01111be 0x23743e9811f05f2 0x37fc0298364819f) (w 0xfdc067875f054a 0x2c05687c9065e 0x4416780030002 0x3ad450d874c8017)))) (q (q (q (w 0x4005878b0f2a 0xa416780750006 0xa005c0110036 0x37840a4401b82e2) (w 0x2a014c2f30062 0x190c530401b8036 0xa43a640318bd6 0x6c36c86f71c5e)) (q (w 0x6400586430002 0xdda014c0030022 0x6c3a6878b00b6 0x190c00080291a8e) (w 0x4406280030016 0x444cc87a28037 0x16e4bb86e88053 0x187446e8a65018d))) (q (q (w 0x6c014826f0016 0x2b44cc875c815b 0x26643e340ad8036 0x23c02d40c78002) (w 0x16e00d802907ee 0x11c6ee81930d91 0x446e84a30302 0xa400580c7065e)) (q (w 0x2b4140805b0036 0xa61fb89770006 0x36f4179810504b5 0x23c37c40478946) (w 0xb7c081405b8022 0x244407b80f90952 0x75439688dd0b6e 0xfdc38086f3173a))))))))) (q (q (q (q (q (q (q (q (w 0x92c38380010dfe 0xa940008046815b 0x2b437888dd008f 0xa437c805b0d9a) (w 0x6c00580030022 0x12a408489568053 0x11e4590878d0ec2 0x1bdc008878515fe)) (q (w 0x16e014801b0f26 0x2bfa056c97b0db1 0x1d340568003008e 0xa43c986f700b6) (w 0x312005c01b0016 0x1182005c00b0022 0x11e400180110032 0xb3c68e80190f46))) (q (q (w 0x51200dc0030022 0xac014c6eb009e 0x425587c90ebe 0x3a243818e908057) (w 0x38bc3ab80e10246 0x2943da404784de 0x1f041b987c9009e 0x16e001800104de)) (q (w 0x16c014ceb50051 0x16c01487c680b7 0xa6001802b0002 0x16e36980350479) (w 0xac023835b0052 0xa6005801b0006 0x1d74015c2a9183d 0x11e08f80031c5e)))) (q (q (q (w 0x29943da81d50175 0x92c0008643179e 0x1ba402787bc814b 0xc4ff80a5015b) (w 0xa41ad804700b6 0x15a014c01b0016 0x29945ec80479476 0x15e74480e10246)) (q (w 0x16e3df8a950dd5 0x296370804f0f69 0xcd41f981e71099 0x45c2da82dd0b7a) (w 0x27b42c98e93115e 0x12ac55e81f1014a 0xd6c000803500b6 0x15e001805705f2))) (q (q (w 0x11c17e8301186d 0x9b409381ed14ca 0x474480e10246 0x20b202dc003008f) (w 0x2b432188251a8e 0x15c02d803506b6 0x2c014835b0006 0x178c4b140298036)) (q (w 0x2942ff8aa10b72 0x37407285670afe 0x255c300877f1642 0x11c17c84790002) (w 0xa400d800b0006 0x26ac2dd85fc8037 0x36c16f86e51a0a 0x20245ce816901c6))))) (q (q (q (q (w 0x1c2401587070246 0x1bc407a8d271b2e 0x437f87010de6 0x1ec0914029823e) (w 0x2f0c18e8344806b 0x8c37e855b0632 0x164c27183e7006a 0x1c04379835b0956)) (q (w 0x522011c0010dfe 0x11e3218807092e 0xa438380230e12 0x8e38086f301b2) (w 0x1b3402788bb0df9 0x73439140298496 0x12ac2c9891b0c52 0x1bfc3838c1f0e12))) (q (q (w 0x2a5437e82a50002 0xa43788a950b8a 0x2c00180230d9a 0x6e00d80110df2) (w 0x784091807b0f65 0x1ea43d5876906b6 0xa6c3cb80e10002 0x6c37d80030022)) (q (w 0x123411d400b8016 0xf406184fd09fe 0x8e0618c508037 0x1b6a014c6470372) (w 0x21f43a7403d859e 0x1d5202bc0e10022 0xa43af405b9b0a 0x36dc3ab86b5010e)))) (q (q (q (w 0xc13780e11b0a 0xa46c2874c8053 0xc000805700b6 0x1e12014c0e10016) (w 0x1d943ce879b0112 0x38400180010022 0x3a4c1ce89f880af 0x2424038405b8b26)) (q (w 0x2f741de805b0f2a 0x38cc3c4848f143a 0x298c4c387610f16 0x41c586491afa) (w 0x15c00180e109b2 0x34e46a28ce080af 0x11ec531881719d6 0x16e4ab8e8908e6))) (q (q (w 0x8143b0878d0f16 0x384001800100ae 0xe2a014c00b0052 0x15e26c800303fe) (w 0x1ab2038cd590f91 0xc5c31c40238046 0xdac01783d50ffa 0x191c0dc84c710da)) (q (w 0x1d540ca8d590f92 0x45a03dc0010dc2 0x17f42c0857f1996 0x2a1c17182dd0bc2) (w 0x6e0ca801a810f 0x2442044c2f9010d 0x17f42398d0505b6 0x16e42ca85970bfe)))))) (q (q (q (q (q (w 0x2ee0ea8a811352 0x11b42db8d6902c1 0xdac27c83e7081e 0x654263886d0036) (w 0xa2c27e401b8c8e 0x67c04980c3091a 0xd8435a40938c8e 0x1d7c3a981b90126)) (q (w 0xcbc04480bb0da6 0x29943bf82f900f6 0xf4005800300ae 0x1e5203dc0110052) (w 0x1b6402b8c230036 0x403d878b0e9a 0xa417c800b0006 0x42ba86e080f7))) (q (q (w 0x24e19780868113 0x191c0dc83610045 0xcbc3bf86df0dd6 0xf40018a650126) (w 0x184a05dc2f90022 0x2d5c1b086cb033e 0x24c05d82a5079a 0xbe4044832f14ca)) (q (w 0xc1408011007a 0x1b6202bc0570efe 0xc03d80570aea 0x2a014c0290016) (w 0x1d5202bc003044a 0x1efa038c7c100e2 0x14da03dc7531846 0x17040da8d390182)))) (q (q (q (w 0x298c675856d0ebe 0x1c443e8817190e 0x255c5ab8473051a 0x408f80e10552) (w 0x1442a3407184de 0x6540a740518ab6 0x29403d86df0c8e 0xc000877f00e2)) (q (w 0xa4005800300a2 0x11b461e407180ae 0x34743cc808992ae 0x24e3bf8011059e) (w 0x2943da80e10111 0x34e2044c77f0002 0x337c29c8535184a 0x298c2b685c1049e))) (q (q (w 0x255c239847b102e 0x1a5205dc0e11d12 0x17e4060cc3d091a 0x3142ba86de818b) (w 0x2ee044877f0176 0x1db451680e100b5 0x191c5e78d470f6e 0x24c04480bb0c3a)) (q (w 0x2c001802906b6 0xa602b877f00e2 0xaa202dc5090621 0x1443848b570036) (w 0x1bcc00086ff0226 0x2c01480570b8a 0x1bcc188401b8006 0x1c22028c0010dfe))))) (q (q (q (q (w 0x1b341528b57010e 0x1c04379832f00a2 0x14600086ff0efe 0x6c02880c10ded) (w 0x17142fc80110df2 0xc01480570016 0x6600c87a28017 0x6e6ea804d005d)) (q (w 0xba014c30b058a 0x293c078404d8802 0x14600088df0f92 0x5ac0b78ab70f69) (w 0x424e80510f16 0x16dc1ba869880a3 0x206c251857709be 0x1e343b0879501e2))) (q (q (w 0xc3c1cb801a80af 0x19843a586830616 0x7dc031805d0d96 0x1e043df81b704d6) (w 0x201a00dc033011e 0x5bc00d80718c86 0xa4c02b816b08ae 0x23c24e81471b2e)) (q (w 0x3a4c529401b80a2 0x138c07980351d32 0x12ac55e8bc90956 0x15e2c885b0806b) (w 0x206c17989690aee 0x1e543a680898c86 0x1b2c014874a8127 0xd43df8cf900c6)))) (q (q (q (w 0x17440ef8be08053 0x190c01580170856 0x115c0b780290bd6 0x3d401a809302d6) (w 0x144047801b01d6 0x4400c800b093a 0x7da00bc11f0006 0x140c0db826b003e)) (q (w 0x2eac019816f0f7a 0x23c3c9877d08ae 0x3a200dc0010f8e 0x40088181031e) (w 0x7e3ae800b0006 0x14840fb80630d92 0x126c34a87bd036e 0x2c14987db0036))) (q (q (w 0x43e3808f0f26 0x6e00180110032 0x1a52014cbab02dd 0x1ef4015c0290936) (w 0x7c364806319f2 0x6c07a80350fb6 0x5c3e3808f0f26 0xc00c800b0002)) (q (w 0xc43d940178022 0x43d4832f1b6a 0x74474988f28037 0x36fc088891b172e) (w 0xa43d987a7036e 0x1da400d878703f2 0x4400087a90032 0x6e001838b093a))))))) (q (q (q (q (q (q (w 0x109c16889df0101 0x39fc10384a3031e 0xd6c24e87a90c3a 0x7c04487b2803f) (w 0x7e1c5849d0002 0xa43d38ad30789 0x3bc3a8801f0f0e 0x127400d80eb01ea)) (q (w 0x1ea43b487ab0716 0x640058001002e 0x1d5200bc0030022 0x6e0008bf706da) (w 0x6c075819d0085 0x190c3e484ab0872 0x1b8442a880711e2 0x4414d80030002))) (q (q (w 0x2ca00dc00b093a 0xe543af885512fe 0x7e24e80030dd6 0xcbc46f85210062) (w 0x1d32018c00306b6 0x1052019c6d906da 0x19dc33f81f7061e 0x246c5cb81d10af6)) (q (w 0x1b7c0db8dbf02be 0xcc0148abd0872 0xc005849d1d6a 0x10e0598854806b) (w 0x6c14d84ab0069 0x5c00880030032 0x12740388794806b 0xa4038814480a3)))) (q (q (q (w 0x10c3af4063893a 0x5ac03180710dd6 0x2c24e803500a2 0xc00c80170036) (w 0x298c3b340358022 0x324403085970faa 0xbe407c8b3b01ee 0x7c0e1881a8087)) (q (w 0xfdc53280310086 0x6c01a835b11be 0x640058147093a 0x4400b829b0006) (w 0x14841b6875c8037 0x1d7200fc0010f8e 0x7c075804306ba 0x1f3c00087c7028e))) (q (q (w 0x2eac059401f8dd2 0xdb40014031885a 0xd44ff875c806b 0x1ba400f8793015a) (w 0x2c00b829b0036 0x5e00880030032 0xc4059897f0abd 0x5a00dc00110f2)) (q (w 0xea00bc003044a 0x1d9400b878502f6 0x1e6200fc0110f3a 0x4400f866b0056) (w 0x5c2fc800b0006 0x4047878a803f 0x34c1c240358006 0x129425480910077))))) (q (q (q (q (w 0x23c3b0878d00a3 0x24413c803a80c3 0x1e343b080610296 0x7c00b8035011e) (w 0x1f043b88050806b 0x11b4014403b8002 0xec3bf84df0f6a 0x187c451403b8002)) (q (w 0x1db417f85350052 0x15b406c82fd0602 0x7c01a803b0efe 0xc4200fc0170006) (w 0x43d487690efe 0xac3d340358f0e 0x1e5c01a85f90efe 0x2c00b801f0022))) (q (q (w 0x2db4356401f8006 0x92c021872c806b 0x2445f689808077 0x10e3bf832f07ee) (w 0x11d419783f700b1 0xbe402184dd09be 0xe2028c6e307ee 0x1d5401cc0910d1a)) (q (w 0xbe40a384a506da 0x9ca02cc0010dc2 0x1d5406585b705b6 0x2d4426e86c3060e) (w 0xe2401783bd00b2 0x1e2c3da85e507ee 0xbe40a380010dc2 0x14436c40598efe)))) (q (q (q (w 0x14600b8011007a 0x6c35587b90d69 0x11b461f842d12fe 0xf340218b5109be) (w 0x1dfc17c81470076 0xf42b6805900a2 0x4414d8003002e 0xe201dc00b003e)) (q (w 0x51c252803305f2 0x37a4010843a8067 0x10643f883208043 0x21f448281b50042) (w 0x1aec183874d04ba 0xbc1de80331266 0x51c01d87890712 0x1442f2877f05f2))) (q (q (w 0x5c01e856d00b2 0xc00f80110536 0x6c21640218016 0xaa441685dc8037) (w 0x1b7a019c35b0006 0x6d41be402b8056 0xef4236825d120a 0x1edc017818d087a)) (q (w 0xcc02788930bca 0x1dfc17c800b0502 0x7c01e8021002e 0x8f436940338022) (w 0x1dfc2fc802a8073 0x1dfc019803906da 0x2c001802106b6 0x1e9200fc01f002e)))))) (q (q (q (q (q (w 0x443cd8c230356 0x2c00f80030002 0x6ac3754021802e 0x43708c230057) (w 0x2d5c5fb8b5e8067 0xa0401082a901ea 0x47c001801f0002 0xee232829e8043)) (q (w 0x12ec3e6802f039a 0xec20740438946 0x62415d84f7112e 0x64414888e30086) (w 0x1e644bf8a8705b2 0x196a01dc4910efe 0x1af41fd83610a66 0xec3d286470096))) (q (q (w 0x1e6c3c2874f0f32 0x7c00584910022 0x1dfc01080030002 0x1754129403b802e) (w 0x1ac11088b9084a 0x39942e684ff011a 0x27dc11380c3005e 0x17a43618303013a)) (q (w 0x25fc3558191022a 0x12443c587550f6a 0x400f800b0276 0x5c3bf80210006) (w 0xc143c083108097 0x6ac248877f0322 0x160447c87cc80a3 0x49474480db086e)))) (q (q (q (w 0x218464180870d36 0x1d843c6811f0d76 0xaea02cca8705ba 0x124408a88e30086) (w 0xb6402c80438322 0x6ac3ca4059950e 0x1e244bf86ab00b2 0xec02580510e9a)) (q (w 0x124400b80210efe 0xc00f800b0276 0x149c35881c68043 0x25fc7328ca50baa) (w 0x124421685cd0bca 0x12e32383768077 0xfe401d87b5028a 0xcc0cd80ed0896))) (q (q (w 0x43bf84910bf2 0x1b8400d87548067 0x314c356401b8002 0x164c54382d90086) (w 0x1b7c4bf86ab0056 0x1dfc09d84910da6 0xfe401d402b8066 0x66c076844b079a)) (q (w 0xac36c403b8922 0x1dfc019801b0076 0xc00b85f90042 0x6e005801f0922) (w 0x1a6c19a8e931a09 0x2a1c16e82e3010e 0x863bf876d0f6e 0x1ed401080990f7d))))) (q (q (q (q (w 0x47c014877f0f32 0x6c00b80010022 0x2c00f84910006 0xc43f2807a8023) (w 0x29401486df0336 0x400d80110efe 0x7c2488003002e 0x287c1c540038016)) (q (w 0x4624286aa8017 0x5e140826f00bd 0x1aaa00dc1870f45 0x101c026401f81f6) (w 0x1aac036809e8043 0xffa014c021129e 0x2852015c107042e 0x35ca018cb5d051e))) (q (q (w 0x1e4017403382aa 0x43419e403b826e 0x57415380448087 0x90c0a483dd0006) (w 0xc095841d0cf6 0xc1638bc6808b 0x13416380be809b 0x2682028c70f0006)) (q (w 0x29c16c829d039a 0x1f141a5884f0542 0x16600184ab01a2 0x17e255804f0769) (w 0x216449980e70d85 0x13c17640618956 0x237c11e40638006 0x4153806100c6)))) (q (q (q (w 0x17e001850900be 0x2b9c0c483911afd 0xb2c17b843f0142 0x136446e84a30c36) (w 0xc0c9804f0f22 0x1b1c2db857718ae 0x2cec64880670b22 0x1d6c027879107ee)) (q (w 0xc02f87d906aa 0x95c2d0809680c3 0x161c21f820f0106 0xcac17b861b16fe) (w 0x17ac26c88dd0946 0x1f1462b80030a0a 0x1e443ec83f700c2 0x186167805f009e))) (q (q (w 0x6b4208836904fd 0x184153815d183e 0x17e00182cf00be 0x20144bf80510761) (w 0x123c0188b5d142a 0x4ac022805f047e 0xf8c6d940318006 0x11600182551056)) (q (w 0x17445268049069d 0x21542e8827c8093 0x1ba2028c003058e 0x1e4c1c58031135a) (w 0xe3a02fc7d7191a 0x95415181f3001a 0x3234000826280c3 0x42b986e080d7)))))))) (q (q (q (q (q (q (w 0x1c465486dc80e3 0x323436c806b0dd6 0x1c602f80310dce 0x141403dc21b1921) (w 0xfdc03485730f8a 0x20600180410f22 0x128c0758239089d 0xf7c20188dd02b2)) (q (w 0x1f140d3875b04aa 0x17ac0208791083a 0x1ae413f40838006 0xf0417b40878006) (w 0x20c06882ad010e 0xc426c80810fb2 0x1043c8806900be 0x17c1e8800300e2))) (q (q (w 0x3ac1708b388103 0x1e2c1d1813d0e9a 0x1ac64680010f2a 0x1d42035c9ad0006) (w 0x1ea40348b3b00c2 0x32340358ca90f0e 0x17c03880810002 0xc443e2405f8006)) (q (w 0xc3bc850901a2 0x1a402f87a10452 0xc437380410f22 0xa8c5a040618006) (w 0x6430e8d270eba 0xe2c01886e900be 0x1ae0018061000e 0x1c61bc84ef1575)))) (q (q (q (w 0x1e4c040c3190ab6 0x112041c00300c2 0x64041821d0546 0x401886e900be) (w 0x1f6a022c00300c2 0xe2022c04500d6 0x237c24a882d0846 0xc00086e10956)) (q (w 0xa6c01880190a12 0x17c022806113ce 0x20e416882480d7 0x11b431d8909087d) (w 0xfdc64884e50b22 0x1bac32185eb0106 0xc4284829b00d6 0x11403089e700be))) (q (q (w 0xde41f384e28063 0x108c001874d0632 0x1ae0018d270956 0x1ac6ed82a31bad) (w 0xc25585091a4e 0x3d449c86c280d7 0x108c6ea87550042 0x1e2c18c855b06f2)) (q (w 0x1ae001800100d6 0x840ea83a70d7d 0xde42118dd50ea2 0x1e1c3d483190ab6) (w 0xc4f3800100d6 0x8c417481c080d7 0x95415183e31ad6 0x237c3d48e670ea2))))) (q (q (q (q (w 0x64018800100d6 0x11403089e700be 0xe9c365406b8006 0xde46ea88251d16) (w 0x20e00183190ab6 0x380c0a485871035 0x2ce416c8bd71bc2 0x75404187950c86)) (q (w 0x20943af408381ea 0x21e001855b0846 0x21c3ca80370e99 0x190c5e740878006) (w 0x21c041878b0f92 0x1ac6a980838002 0x17c00c80450062 0x399c3a8408780c2))) (q (q (w 0x279c04387b3006e 0x114018806b0106 0xc030805f0032 0xdc6638754810f) (w 0x1ac04180870f92 0x400c80450062 0x66001805f00c2 0xb3c00c8bef0cf5)) (q (w 0xde001830c8063 0x11600181c51a41 0x6202fcc310031 0x654652846d1162) (w 0x6430e85f90c96 0x1d45fe8bf5005e 0xc6373803100be 0x293473284290861)))) (q (q (q (w 0x1014208895506a2 0x168c51e405f8006 0x399421482d31942 0xee00189550076) (w 0x2e82030c3251af5 0x1aac31780d504b2 0x28c123820d0306 0x1ae00185a105d6)) (q (w 0x90c05c81fd0891 0x1d601e841d069a 0x2e2a041c0671675 0x22e403c808791ae) (w 0x2ea404282d303d2 0x9d43d640798006 0x1354032831f0936 0x4bc3558079197a))) (q (q (w 0x14c0228d7f006e 0x20c59d85610d8e 0x17e432882810a5e 0xfdc4bb8705031a) (w 0x10d411f804f0f22 0x7d2032c0030032 0x1a3435285b51976 0x324c066847508de)) (q (w 0xfdc140826f00ce 0x168415f835e80f3 0x1b1c01d838709aa 0x63403287c500f2) (w 0x19441fb89770e0a 0x1f2c00c85f9047e 0x10d43ec804f0f22 0x2014024403b8006)))))) (q (q (w 0x1260018491085a 0x35fc09681c500c1 0x21b41f28633133e 0x1b1c6c180e70146) (w 0x7542b083570fe6 0x1e4400c85f90a5e 0x1243878d87009e 0xc5fa8bfd0ee6)) (w 0xc3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,53),(3,138555177050236),(4,1148538312039997492),(5,1121520014622425184),(6,1121514517064769683),(7,68726389776450),(8,125357748437124),(9,77077212075463598836686900),(10,15101255881),(11,314468810091703520808474451988),(12,1876092),(13,14362312790),(15,8302003222551595204740),(16,119860794826897),(17,77380661308243632179052560),(18,32039854985043498058162213),(20,65893873552836427145953425),(21,118211191840921),(22,1148554809277882420),(23,14631420108),(24,1117018610192539672),(25,547232066691614918458888822920),(26,684626315446067224),(27,10537320595),(28,819710112595099672),(29,74961850433783205433368631),(30,14362001432),(31,9408960997054657331287),(32,136354811420724),(33,118209782161460),(34,1031410636062523525),(35,140204713124023),(36,1148543814162047133),(37,1148554809479798984),(38,139105000063133),(39,15369576601),(40,16979886237),(43,1957996),(44,614087477240919005416399757385),(45,8449072704354249097241),(47,1148543811410231453),(48,631424381885982260540530810935),(49,136904567087257),(53,2865992884411548030716699760294056009869172870),(55,1121519462786007127),(56,9298203974170735837236),(58,9408956496203808948248),(61,8523413628901281832968),(62,120958628175924),(63,9408839363031146307636),(64,1135044010664599604),(65,56629748228113),(66,77077212075463599038013581),(67,4543777271816991709574675100139655),(72,8389402701),(74,16980304073),(75,14161658060),(76,140202833682584),(82,1035938422059728920),(84,5838675975),(85,15091224629179664539673),(87,136904768167988),(90,137997098778716),(91,53332421566493),(100,140204712845513),(104,127008962437172),(107,1148557009911275583),(115,12349284497),(127,47834259382294),(128,1121514518138265747),(133,138001058742324),(140,1031448024693031127),(141,118209782145156),(144,9408979025201760682172),(148,689133765310586932),(149,138548733771828),(159,9408879932265996083390),(160,144296673199040753244259030117037742538756),(161,15101173893),(164,16980353230),(166,101165607100566),(169,32040260741343978409082884),(172,4899151894),(174,140754199715892),(177,10268893316),(178,8560325195776761331845),(180,3959873558),(181,139101711081605),(185,572012684523585591),(186,118211392716932),(188,14899929235),(190,1121500773101895732),(191,123709689569481),(192,1148556456263385142),(209,9298194941679693406260),(210,69826370789398),(211,56629748228121),(214,17047003262),(220,140204444491995),(226,125905155432500),(228,125355869642884),(237,463918594066161671),(238,136353871921305),(245,126455515504774),(249,1121514516997251124),(253,828753051884134546),(255,16980582625),(256,103366442500148),(257,1121520016971981000),(262,9408771827179080302737),(266,2056388),(268,7382802477),(274,16711950460),(278,126456052457639),(282,15503990999),(289,15369691269),(290,138548934959201),(298,12282388532),(303,140202699579596),(304,1148544363515273416),(311,1491011),(312,1139536065151549513),(315,1121522766354907320),(317,101167016476724),(318,103366039732276),(319,103366442385460),(330,140754602877111),(333,123159664394264),(336,101717107744820),(337,136901614297140),(339,136901614051380),(344,68725986533393),(345,11073986661),(346,103366375186484),(348,138546787024920),(352,123314344715804304030113858),(353,120958561230900),(354,923348435066822791),(357,139100905906228),(359,14362550358),(361,103915527053364),(362,136901479923764),(363,140200014716980),(370,77078245408401843301826655),(371,101167016550452),(375,9298019301845458190388),(379,139100905914420),(385,123709823770769),(392,3800479686980559978521),(401,118208037281844),(403,828760199649271860),(405,1148544913606688943),(406,56631426146377),(409,876646),(411,1121500773101920308),(412,122060220711065),(413,98530332314965985953374214),(415,990899682510405684),(416,8412544057809795465268),(420,140754468184116),(422,1761485),(423,1148513574035103796),(425,139100570230836),(426,9408956496205822763060),(433,125909182669001),(444,8560320688878599569460),(447,66497856856305024539598900),(452,15369609373),(453,138555176222816),(455,7932928714643803881604),(456,1062975421308510260),(460,123709756727446),(463,828762940239978504),(465,9187446923241078972468),(467,2550341649),(473,140754199961652),(476,139103523020852),(479,314468810091793610395690967065),(484,9408979012556504358964),(485,1148554809278128180),(487,68726389776452),(492,119988581118654520838209540),(496,2150175605558518093897895155974188),(497,1031425481684066356),(500,136352864411740),(503,53331481927709),(518,70125113953008977955586180),(520,116010826104884),(521,100616321048628),(523,139103322054790),(529,136904768413748),(530,12819292332),(532,14832746653),(542,120959769247897),(543,17114325164),(544,950370032562618505),(545,1761476),(554,14832083045),(555,14765596806),(559,16644866173),(564,14362132566),(581,1122342),(585,1026920778988003382),(586,69825901346871),(595,980486898419940576773024530461),(643,15436906723),(646,1024101),(650,1026874047126208537),(653,7637744768020833730696),(693,250093509938992624270833991716),(695,572025879065796681),(696,8523726907),(698,136904298651801),(705,68726255484973),(737,463918595274366998),(754,1794205),(756,120951178207249),(771,136354543149262),(774,1148544912465666193),(794,69827176415279),(811,14698602646),(812,1787965337157812228),(813,4899258393),(814,5756068766866995945496),(818,3318031),(823,1319590975911280644),(835,3252551),(839,14610298737421724516418),(853,9798992004),(855,828746445954875401),(874,16913375373),(886,15905841255),(897,15089828501747556081668),(903,1013423726082072711),(905,8389435472),(906,9187491968584946090036),(907,8744783632613741494404),(917,62870046267194771252543621),(928,8389492795),(940,15101255863),(953,136354073264332),(954,47832447000583),(993,572017632728301606),(1016,68725987065933),(1017,4899258385),(1021,69827176489022),(1023,69825297047574),(1026,2056412),(1027,140754468937948),(1029,77078356174452266839236630),(1042,140204713124072),(1045,1148519072331612310),(1048,140754602909886),(1060,1139548157295468624),(1062,262470492037476332793191841836),(1078,1153061707440586905),(1087,68727664812061),(1091,8389435484),(1092,69827377766429),(1094,1941614),(1097,13758963869),(1102,110511187476625),(1106,1121498015665127448),(1107,14899929238),(1116,7674566190327542120583),(1134,6510329929),(1135,69825498636361),(1141,1351718),(1142,391851654179504153),(1145,32946955232168386186657838),(1159,1040442027123286151),(1171,1040455223410835663),(1176,140204712927415),(1177,6510329873),(1179,1026930674592751688),(1180,1677901841),(1192,9482747975546707083364),(1194,17114554525),(1197,109960827248721),(1208,1720413),(1209,391851654649405462),(1210,963880277191737369),(1211,68725986951197),(1216,119687567288493311217205314),(1219,4899151892),(1222,60480052568102),(1223,137454121574547),(1226,136904567234744),(1228,68725986893853),(1238,118204010143769),(1242,69827377872990),(1244,905324690909896837),(1258,69827377815646),(1265,138551150108828),(1271,8523669584),(1278,828762948696850495),(1282,463926292795433015),(1283,1139540462862303355),(1285,8781650092015966797969),(1290,16980386002),(1295,139104932864184),(1298,2150190460839210870385627783020548),(1302,8301719449588602568728),(1308,2416123921),(1309,6510190621),(1316,130307430064260),(1318,140204511453359),(1320,69825901404215),(1321,15053020599039849799746),(1333,34088551653395),(1346,69825901404230),(1347,69827377815614),(1356,55531847360537),(1358,8523849829),(1372,168797668150216573936684183444274720972806),(1373,9298203974172413665476),(1374,8523702366),(1375,131398552559671),(1379,68727664844845),(1385,6778200069),(1389,1135030266031128732),(1398,139104865722574),(1403,125358420066436),(1409,1026940575902449864),(1412,1148557009912430780),(1422,14430052485),(1425,68726725287965),(1429,144296838723706290810476723457673614475268),(1430,1040432681274720431),(1436,56629010030614),(1437,6912663560),(1447,6912663588),(1451,140204444491960),(1455,76775275948592059533156377),(1462,7248551953),(1469,101165808427143),(1483,59380540940324),(1486,68725987041367),(1493,14765596805),(1497,17114521753),(1506,1153061708313141438),(1509,69822679760918),(1520,1148518522240155798),(1525,15101255833),(1530,1843419),(1534,15369773261),(1536,15101255837),(1541,14899929223),(1542,69827176489015),(1545,936859236700397701),(1551,140204713124024),(1553,69827377815607),(1560,572025878663061559),(1574,140754468610253),(1580,115461875048528),(1581,887310291930628229),(1606,15369691337),(1613,47833453633555),(1614,139104932921569),(1620,16980386007),(1628,47832447107091),(1629,13503584176538181550119),(1630,140204377366732),(1634,1148557009912447198),(1635,47833655205913),(1639,1116992768985079833),(1644,572017631654699070),(1649,495452587550883862),(1656,10773389486384832880644),(1662,262474119257666047147497807878),(1664,69827377815653),(1666,37782953658532082238308398),(1667,123707407655065),(1673,423386197419933721),(1705,463924093772177433),(1709,1153061707239112815),(1727,136349710737540),(1729,1117016417277452433),(1730,47832447000596),(1731,136354543165644),(1734,84122774044726),(1736,8523669559),(1739,463924093772226582),(1746,981896882443313287),(1749,572013784303591497),(1756,1040432131183337622),(1761,7637857366808617689224),(1773,9187527987482803634230),(1776,1153061709319626942),(1782,9371990951566763212966),(1799,1148544363783618662),(1829,47832447000593),(1840,463918595073040409),(1843,463918595274367001),(1856,56631627538511),(1869,486444291670188037),(1876,140204712952033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739508 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26c65d86650d49 0x74c0e780b10b6a 0x1961fd80670fe6 0x35fc1c886d50e55) (w 0x360c051886d00d6 0x1f1428280650d8e 0xef4024870f00c2 0x2ff40ca8d870ee6)) (q (w 0x1d421a803b17ea 0x17e402787910fb2 0x1b9c00180310032 0x326c07f833a8063) (w 0x1a1c32c841b1972 0xee07a828104de 0x12645383990231 0x14141fb806900f5))) (q (q (w 0x1e4401881a70f8a 0x1c1460087af0082 0x1041f4404f8006 0x1e84027801908f2) (w 0x69c3c8404f8006 0x18600180410062 0x1f1449386070859 0x107402787af00c2)) (q (w 0x1043c88cc70f42 0x10a018c0030062 0x90c08d40438006 0x1643c840498092) (w 0x10c3d087d90082 0xc018875b06aa 0x13c683829a809f 0xc43ad80430542)))) (q (q (q (w 0x1f62027c0030dce 0x17e4328856f052a 0x3443e287910032 0x1d6c3d080490f5e) (w 0x12600180410062 0x1f143c8877900b5 0x124018875b01a2 0xc6001804f0082)) (q (w 0xc375864d02b9 0x302c19186aa8083 0xc121838904be 0x10742fc8ada8093) (w 0x1b4c60686e0809f 0xd3400f864c80b3 0x178402c815d0202 0x400c85f90c3a))) (q (q (w 0xc4646841d0486 0x124027401f8006 0x642fc804104c2 0xc400f8c8d0002) (w 0x302c0bc86aa803f 0x7c024c2030232 0xc401e8243191a 0xc8c0ba8428803f)) (q (w 0x13e001841d085a 0x1e1c02788890ded 0x13c43f86fe80b7 0x1ea2030c5e1034e) (w 0x16c03480611676 0x3ac32b8ada80b7 0x16c3a6804f02b2 0x323420e80010bf2))))) (q (q (q (q (w 0x12400c80310486 0x16e0188243191a 0x1e54130804f15b5 0x196c20e80010bf2) (w 0x26b43d4406183aa 0x26b43a840658f16 0x403280610e9a 0x3234121805b0092)) (q (w 0x202024c0310032 0xc01880190bf2 0x1d3c0ea897500b7 0x400f80490f36) (w 0x3d459c401f8062 0xde41b1817e8093 0xc01883190ab6 0x196611801880c3))) (q (q (w 0x4cc09c812902c5 0x30c403782a7032a 0x400c80650dc2 0x196001801f0062) (w 0x184033c1590f15 0x4024806b8f52 0x6461880f50062 0x19600f806505c2)) (q (w 0x7467880550cdd 0x16dc65c8b4f03ea 0xa9c07386bb12b6 0x7600181d50db2) (w 0x75415386af03e9 0x21a02ac0030106 0x21428d80bd045a 0x28c0c784d50002)))) (q (q (q (w 0xdc02980450d56 0xbc37586ad03ea 0x51c1c485e500aa 0x3ac04184d903aa) (w 0x1424137801d0b86 0x7c018806500b6 0xa9c2458134806f 0x1b32022c00303aa)) (q (w 0x3ac01b80451332 0x142402d801d0b86 0xc400f826f0032 0xc38a8a2c803b) (w 0x1fcc07386ca806f 0x75401882a716ae 0x1fcc01140458006 0x11437586470372))) (q (q (w 0x7414d8061006e 0x10d4018850903aa 0x7ea00ec065003e 0x63402f813301fa) (w 0xfc1fb89770dfe 0x1f243c582a716ae 0x142400e80a50dc2 0x7c01880010032)) (q (w 0x316200ec00300ca 0xde41f38abb0b9a 0x642fc83190ab6 0x344a011c0030062) (w 0x136c2db403783aa 0x341401b8601007f 0x5a46cb8b3905be 0x3d41378019173a)))))) (q (q (q (q (q (w 0x338a022c01f003a 0x12416c8bc50b22 0x16c5af87870c8e 0x1940188001008a) (w 0x7c00e8e6701ea 0x8c033404583aa 0x11400f801d01ea 0x3d403580310002)) (q (w 0x4022801f003a 0x71402f401d8062 0x25dc378814d1b1a 0x17e426c83f70c9a) (w 0x142401c88a50032 0x7401886d302ba 0x4a46c640238006 0xa6c0ca81330272))) (q (q (w 0x10d436988a50046 0xc018801d003e 0x376c18c80708047 0x642fc85090e9a) (w 0x354c001801d0062 0xc40008755003e 0x1d3201cc01d0046 0xe43a880610622)) (q (w 0x142400e87550046 0x7c13780310002 0x7e4ca8030803b 0x20ac08783370d55) (w 0xc151825505e6 0x2a1c16c817c8047 0x43c587950073 0xe437540458006)))) (q (q (q (w 0xe600180010dc2 0xe7a024c1cd13f9 0xf8c022803900d2 0x18c151801f04aa) (w 0xc00e80190062 0xa8c12a83e30046 0x660018031003a 0x190c4188de1005d)) (q (w 0x1b403986aa803b 0x282c119834e803f 0x22e4017808b0686 0x63c009801f058a) (w 0xc13d40238006 0xe600182008063 0x9fa022c00304f9 0xc12a40558006))) (q (q (w 0x17e00182ca80b7 0xb4a030c0031149 0xc16a40638006 0x19e00180ae80cb) (w 0xb9a035c00305ad 0xc177406d8006 0x1c600182f680df 0xc9a039c0030a29)) (q (w 0xc19b40758006 0x1ee001815c80f3 0xd22040c0030681 0xc1d940838006) (w 0x21e00183b8810b 0xf2a044c0030791 0xc38a408b8006 0x23e001812a811b))))) (q (q (q (q (w 0x104a049c0030821 0xc211409b8006 0x27e00182b8813b 0xd4a050c0030251) (w 0xc15040a38006 0x29e00182a2814b 0xa9a016c0030059 0xc03f40ad8006)) (q (w 0x1f6001807c80ff 0x42a009c0030025 0xc16140af8006 0x2ce00182b48163) (w 0xe8a05cc0030345 0xc19f40bb8006 0x2fe00181f2817b 0x22060c00306fd))) (q (q (w 0x2b450f40038006 0x26e40b181328013 0x1b6404687908187 0x3161c587d6811b) (w 0x2bda063c9e303d5 0xd340838c5b0056 0xae00c841d0886 0x772027cb1d009d)) (q (w 0x1f5a065c6e7069a 0x13c04a87051112 0x37c1ec84a6809f 0xb84535801707de) (w 0x20c54e87d6802f 0x13c3c880170e0a 0x1d6c3e587bb0196 0x64137861d0c9e)))) (q (q (q (w 0x1b9a00bc7af0f42 0x5c02187af00e6 0xe3a00bc7a10032 0xaa021c05b017e) (w 0x10a015c017015a 0x2944370400d801a 0x1b4a021c0190dbe 0xdc409a404f801a)) (q (w 0x5cc25181070672 0x2b42af8d910f6a 0x64000804300ce 0x184015804e812b) (w 0x640398017012a 0x294405d87508057 0x401587a90f4e 0x1b6a00bc019002e))) (q (q (w 0x5c3cb82cf00e6 0x643dd40178032 0x13e0c680c28057 0x137a04acb2d0f89) (w 0x1de405dc4ab077e 0x56c03e40bf8f96 0x1b40e440cb9372 0x10b42e88093019b)) (q (w 0x1f2049c0191756 0x1b401c81c90c1e 0x214053805b00ca 0x354c3aa407d8032) (w 0x12ac0b9802a819f 0x5943c840d1802e 0x10d429788df0aba 0x72401380950032))))))) (q (q (q (q (q (q (w 0x26c052806d00e2 0x16c373809f0166 0x2fc38240278032 0x193c01387d70106) (w 0x5c068875b0c3a 0x21342cc89b4804f 0x1fc45ce8ac70e82 0x15e431a87790f96)) (q (w 0x178400b84ab0056 0x12543da4027804e 0x5cc25580190002 0x1b601380170956) (w 0x27bc1fe80e70d69 0x20e000807d0eaa 0x184041807d0da5 0x2143ae4083813e))) (q (q (w 0x1f43a940958c9a 0x1f437840bf8032 0x21c2558abd0176 0x2fc54282fd0032) (w 0x2ec03e87548177 0x1b404a80830002 0x20e01380170c3a 0x12ac04289d50ea9)) (q (w 0x17e4326806d0002 0x5c01380830c3a 0xa6c07a81a4804f 0x43d48593086a) (w 0x5e01380170f5e 0x1ec400b807d0ea1 0x2a1a036c0270f5e 0x1b4024c98d0092)))) (q (q (q (w 0x1e9c00087a90b26 0x5c3a880a700b6 0x5e00c80270f5e 0x1d6400b4027802a) (w 0x5600a855e80db 0x249c21684831605 0x4203ec019083a 0x2dec06181330142)) (q (w 0x20e00c81950272 0x304022821f0391 0xc2042c01902ce 0x20a018c019019a) (w 0x31c01c4095815a 0x16c0008079052e 0x123c21e4039814e 0x2fac00b4079832a))) (q (q (w 0x1ed201ec6e7007a 0x28600c87531b22 0x23c05dc001153a 0x2601e80170012) (w 0x400480430da5 0x15d400b4009807a 0x1b842c98048811f 0x287c003808f0dbe)) (q (w 0x4004805b014e 0x2600c8017007a 0x2caa01ec07d002d 0x8642b588f31d36) (w 0x1fec2b885bd0bce 0x1f0c0ec8a6b065a 0x1eec13785930a06 0x1e443ad82e10f96))))) (q (q (q (q (w 0xf43e240498032 0x1b400480270092 0x1c00a8c9c8013 0x2ec00c80170002) (w 0x29c00640078012 0x6c003c009000e 0x2468084688013 0x1e00c80070f32)) (q (w 0x26003859919b1 0x643dd80010141 0x9c403c808c801b 0x5c00384350dce) (w 0x10c03040158032 0x31200dc001015a 0x136400a8027953a 0x16200ac017001a))) (q (q (w 0x287c06285e10106 0x136400a80010036 0x7fc1564015802e 0x54c2b5401b802e) (w 0x12bc56985c104a2 0x73c3ff8bcb0012 0x1d6c17080f50512 0x1c00d8a1f0f96)) (q (w 0x47c006801704de 0x13640134009802a 0x26004800d002e 0x22006ccfd12e5) (w 0x77c14f40158162 0x16c402861900e2 0x5c20b848f0012 0x189402f8a068037)))) (q (q (q (w 0x1bb400d82d9084a 0x1f1420b81150b26 0x1364062848f0012 0x6bc022401b802e) (w 0x36e436380711472 0x105c00d8115121e 0x54373800900b6 0x5c26c80c5091e)) (q (w 0x1e446d587ba8037 0x1e00c80070036 0x171c2e687170c31 0x7946dc80711bda) (w 0x16c30e8005022a 0x640048017091e 0xc0c2f486c6800b 0x4450a8143012e))) (q (q (w 0x1e4400387c5000a 0x54373801b0ac6 0x5c26c80c5091e 0x2a743dd40058032) (w 0x2a002c019000a 0x14053801709b2 0x23ac03240078012 0x2a1c16c8297039a)) (q (w 0x1c00280a700b6 0x2a743da40098012 0x1c00280010012 0xc4c04b40058032) (w 0x2bb4003c42d0866 0x2e3ba8ab88013 0x2dc27183ed0246 0x3612008c47701ea)))))) (q (q (q (q (q (w 0x11dc00884a90016 0x1dd4006400b816e 0x3d405b84e507e6 0x10a2006c4df0952) (w 0x4610a8433149a 0x2e5a00ac0050fb1 0x15e41e78e81004a 0x6e03586e6802f)) (q (w 0x2cc05c80cb0061 0xa401186aa804b 0xc418d8010804f 0x1ca008c05b00ea) (w 0x1ca014c019198e 0x9da018c0191cce 0x1baa01ec001015a 0x10e00281ad0136))) (q (q (w 0x102022c0190095 0x24c02a807b0c1e 0x140d686eb015a 0x26040558a528083) (w 0x2dc26f84e51476 0x1f6c04387090016 0x6400280730fa6 0x43e48041001e)) (q (w 0x1e543d9875f0fb2 0x64002826f0f7e 0x1260b281628083 0x27c36f8971110d) (w 0x6420e80c91766 0x1b6401e87908097 0x12e025803d8032 0x12603b80491139)))) (q (q (q (w 0xff44248a4d00e1 0x157402480558d8e 0x16600c80090bd6 0x2402c860d00a9) (w 0x2db436340098bd6 0x1eec2bc855d0092 0x2d431c40498032 0x32f421e85a108da)) (q (w 0x1794449818d005e 0x643dd85790ca2 0x154591870480ab 0x2404f85790092) (w 0x2600c829b0f76 0x6437e82b10d81 0x11b4073804f110e 0x2b43218093013e))) (q (q (w 0x2614d800900f6 0xd0c00f803308ad 0x63c505807f0026 0x1794449802f09aa) (w 0x1b7c2bc80348067 0x2c8c36640358032 0x14dc2c880350066 0x1b7c28181d50af2)) (q (w 0x17c09040358032 0x331431d84d5087e 0x2afc024c6430bd6 0x43708035013e) (w 0xa6c00486df0dce 0x115404f40098032 0x1d6c0308c1f0126 0x6402580090ea6))))) (q (q (q (q (w 0x15a004c041007a 0xb7c16d864111e6 0x2dc3dd800d05b2 0x1f2c26f84a90946) (w 0x1a3a01ac01900e6 0x7d402e8a3b0076 0x12a401a81d503b6 0x1c1400580b709be)) (q (w 0xab43eb85eb0146 0x1cc08f826f0f96 0x8c08e40358032 0x13541068dc30026) (w 0x63c4498021005e 0x28ec51240038006 0x1b240018707016e 0x75421a811f0f9e))) (q (q (w 0x1cc07a8b3905b2 0x52440340238032 0x8c3218de10077 0x7d416c805300ba) (w 0x7544768b39074e 0x8e00c807301ea 0x2c26f80d70019 0xccc3e380870dfe)) (q (w 0x9bc01a80010046 0x14da006c01900e6 0x140c16c84a31ab6 0x3d40ea8b39006e) (w 0x18e2011c01900e6 0xbc19585a1015e 0xacc05e4035997a 0x1f1401a83130936)))) (q (q (q (w 0x2c8c38289550046 0x1eec15686510af2 0x8e00c85f9023e 0x160c01ac3e109c9) (w 0x1b04362804b807e 0xa027c0191a0a 0x2ce416c8435023e 0xe00c807301ea)) (q (w 0xc122804b0df9 0x14c6828b23009e 0xdc1d381f505be 0x9bc0ea8d971672) (w 0x3d45ce81690bf2 0x1ca001c01900e6 0x9a025c0191c96 0x8400983db1826))) (q (q (w 0x12c361818f0066 0x17944498e0f005e 0x1ed42bc8b230dfe 0x3401180010006) (w 0xe00c80090082 0x1bdc251800b09bd 0x3d43c980871016 0x43c5878d00e6)) (q (w 0x6cc01a400b8032 0x2e7401b8b97007e 0xb7c16d800b126e 0x43c58d971672) (w 0xc3c4878d0f22 0x1cc07a804104de 0x1032001c0190012 0x1104052808102ca)))))))) (q (q (q (q (q (q (w 0x224373855d131e 0x16c02385eb0192 0x92006c0190a0e 0x1972009c05b014a) (w 0x1b7437380a70022 0x3404f80130dbe 0x400d400d8032 0x24021803d001a)) (q (w 0x1bac04a87d88013 0x3aa404f400d800a 0xb422f40138032 0x3400980990032) (w 0x1f62004c009011a 0x140d6804100ca 0x1e5c06487b0801b 0x4e00c80730f0e))) (q (q (w 0x8e3d880030eb9 0x29c00881810071 0x343eb80230502 0x1c44468b088047) (w 0x1242c885eb149a 0xc3ad86430076 0xdea012c00d0046 0x740298313189a)) (q (w 0x398416c81f50652 0x3d43d48b3903aa 0x1ebc3a880010c86 0x340098023004a) (w 0x369435540138012 0xe041c1831b0626 0x263c20f801f0042 0x17ac283855d0112)))) (q (q (q (w 0x13200ec019008e 0x64028816b1492 0x1e0a48006803f 0x24e449980eb05c9) (w 0x14bc00e86c70342 0x17ac00f87af023e 0x4fa00ec04705e6 0x743e2800709aa)) (q (w 0x8c009804705e6 0x1d32003c009001a 0x1e443c9800b008e 0x2400387610f0e) (w 0xc2494007801a 0x1ea2001c019000e 0x1ebc000800b801e 0x9bc00187a70027))) (q (q (w 0x502001c019000e 0x2a43898091002e 0x640398b9d15a6 0x1f2c3dd8779002f) (w 0x7600c8009000e 0x29c008806f0071 0x1c2fc800d003a 0x4a001c00300b6)) (q (w 0x1c00187a70ed2 0x5c3c340038032 0xc3c4878d0ec2 0xe00c8009000e) (w 0x13643ec8ea90189 0x1e11280050032 0x363ca80450f21 0x1f62003c0070005))))) (q (q (q (q (w 0xc004811f0132 0x3c3e44011800a 0x1413780138f7e 0x4400080990032) (w 0x1c0018009023e 0x1e0400787be8013 0x44000808b0f92 0x1400380030012)) (q (w 0x14001800d0032 0x1b9c5d987a08007 0xcac0388848800f 0x28143e288dd0946) (w 0xac004c5eb07ee 0x1ebc00a80070eb6 0x1baa003c09f0006 0x157c412800500ce))) (q (q (w 0xd6c04f80070002 0x1ca003c0190006 0x1eec3eb875b0012 0x2600c80150f5e) (w 0x1ecc3af80310f91 0x20943d8400d800a 0x1d42008c01900e6 0x340088cc7019e)) (q (w 0x1c00480010abe 0x1e00c800306b6 0x27c02180470035 0x2a640014009800e) (w 0x1ec2006c02b0f5e 0x254454c87b3008e 0x4053855f0bb2 0xd6c0038009001a)))) (q (q (q (w 0x1e00c80050006 0xfdc00387130f75 0x2600c80030f5e 0x641fb87130dbd) (w 0x42af80670dba 0x1c001835b0012 0xa4067400d8032 0x1e9a008c01900e6)) (q (w 0x413780110016 0x42af809d0032 0xd6c003800d0012 0x9c2003c0190006) (w 0x27c65480098032 0x2c286802a8017 0x1e82005c0070006 0x312006c7d71952))) (q (q (w 0x136400684350012 0x8d400787c48013 0x9bc015800f8f42 0xc0058ccf0012) (w 0x1de40074009800e 0x36003802b001a 0x143ec89310fad 0x21411b8062801f)) (q (w 0x131c0c88be10312 0x124409280eb05e6 0x4600287d900b6 0x11cc1cd87030581) (w 0x5644c380df0b6e 0x15e400887050c02 0x3c3e587bb0ef2 0x240058069001a)))))) (q (q (w 0x2600c80070006 0x2e26c8c9d0715 0x157c00580450025 0x1e0400c80050002) (w 0x1c001835b008a 0x50012 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h20 h28 h30 h32 h44 h52 h56 h58 h59 h64 h74 h79 h96 h106 h108 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u160 := (R (R u32 (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) 32) u64 64)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3510 u209 209)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2739508 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1062 85),Z2044,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z193 u84 84),Z1341,(R Z2354 u42 42),Z3639⟩,⟨Z542,(R u37 (R u1 Z1678 1) 37),Z2488,Z3955⟩,⟨(R u79 Z771 79),(R Z1869 u108 108),(R u56 Z2768 56),Z4101⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1109 85),(R u121 (R u106 Z2100 106) 121),Z3231⟩,⟨(R u79 Z334 79),Z1423,Z2379,Z3820⟩,⟨Z567,(R u106 Z1756 106),Z2583,Z4007⟩,⟨(R Z829 u96 96),(R u37 Z1910 37),Z2849,(R Z4130 u60 60)⟩⟩,⟨⟨(R u65 Z116 65),Z1180,(R (R Z2196 u59 59) u171 171),(R Z3263 u123 123)⟩,⟨Z403,(R u85 Z1493 85),(R u79 Z2415 79),Z3910⟩,⟨(R u79 Z648 79),Z1797,Z2627,Z4045⟩,⟨Z927,(R u37 Z1960 37),(R u57 Z2927 57),Z4148⟩⟩,⟨⟨(R u20 Z157 20),Z1282,(R u101 Z2311 101),Z3327⟩,⟨Z471,(R u32 Z1560 32),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3933⟩,⟨(R Z719 u74 74),(R (R Z1841 u52 52) u164 164),(R (R Z2698 u84 84) u120 120),Z4079⟩,⟨Z980,(R u101 Z1999 101),(R u57 Z3106 57),Z980⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1068 85),Z2052,Z3193⟩,⟨Z286,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2361 106),Z3651⟩,⟨Z546,(R u101 (R u65 Z1704 65) 101),Z2541,Z3960⟩,⟨(R u79 Z775 79),(R u101 Z1891 101),Z2797,Z4106⟩⟩,⟨⟨(R u65 Z65 65),Z1129,(R u106 Z2148 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z344 79),(R (R Z1441 u84 84) u96 96),Z2387,Z3866⟩,⟨Z596,Z1765,(R Z2591 u122 122),Z4014⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),(R Z2855 u120 120),Z4134⟩⟩,⟨⟨(R u65 Z127 65),Z1235,(R (R Z2219 u108 108) u123 123),Z3302⟩,⟨(R u1 Z408 1),Z1536,Z2420,Z3916⟩,⟨Z678,Z1801,Z2639,Z4051⟩,⟨(R Z932 u84 84),(R u37 Z1971 37),(R u121 Z2940 121),Z4153⟩⟩,⟨⟨(R u20 Z161 20),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u101 Z2322 101),Z3417⟩,⟨(R Z484 u42 42),(R u79 Z1591 79),Z2464,Z3938⟩,⟨(R u79 Z753 79),Z1845,(R u37 (R u21 Z2716 21) 37),Z4085⟩,⟨(R Z984 u84 84),Z2016,(R u57 Z3118 57),(R Z984 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1076,(R Z2061 u120 120),Z3204⟩,⟨Z291,Z1373,(R u106 Z2368 106),Z3666⟩,⟨(R u79 Z551 79),(R Z1737 u42 42),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3992⟩,⟨(R u79 Z807 79),(R u101 Z1896 101),Z2806,(R Z4111 u60 60)⟩⟩,⟨⟨(R Z87 u74 74),(R u85 Z1158 85),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3245⟩,⟨(R (R (R Z378 u16 16) u24 24) u136 136),(R (R Z1470 u30 30) u157 157),Z2399,Z3899⟩,⟨(R (R Z613 u74 74) u108 108),Z1774,Z2607,Z4036⟩,⟨(R u20 Z894 20),(R u101 Z1937 101),(R (R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64) u184 184),Z4139⟩⟩,⟨⟨Z139,(R u57 Z1248 57),Z2276,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u65 Z447 65),Z1546,(R u79 Z2426 79),Z3923⟩,⟨(R (R (R Z697 u16 16) u30 30) u142 142),Z1811,(R Z2645 u123 123),Z4056⟩,⟨(R u20 Z943 20),(R u101 Z1985 101),(R u121 Z2944 121),Z4159⟩⟩,⟨⟨Z178,Z1316,Z2333,Z3500⟩,⟨Z520,Z1597,Z2477,Z3945⟩,⟨(R u79 Z761 79),Z1854,(R u101 (R u85 Z2742 85) 101),Z4089⟩,⟨(R (R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52) u148 148),(R u56 Z2023 56),(R u121 Z3143 121),(R (R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1105 85),(R u57 Z2076 57),(R Z3209 u122 122)⟩,⟨(R Z298 u69 69),(R Z1390 u123 123),(R u106 Z2372 106),Z3746⟩,⟨(R u79 Z557 79),(R u106 Z1752 106),Z2574,Z3998⟩,⟨Z814,(R u37 Z1906 37),(R u56 Z2814 56),Z4125⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3258 u123 123)⟩,⟨Z395,(R u85 Z1482 85),Z2411,Z3905⟩,⟨(R (R Z617 u74 74) u108 108),Z1787,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4041⟩,⟨(R u20 Z899 20),(R u101 Z1941 101),(R u57 Z2923 57),Z4143⟩⟩,⟨⟨Z150,(R u121 Z1271 121),(R u37 Z2291 37),Z3321⟩,⟨Z460,Z1553,Z2435,Z3928⟩,⟨Z712,Z1817,Z2681,Z4060⟩,⟨Z954,(R u101 Z1995 101),(R (R Z3100 u122 122) u123 123),(R Z4166 u60 60)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z1337 u74 74) u122 122),Z2345,Z3524⟩,⟨Z532,Z1659,(R Z2484 u108 108),Z3951⟩,⟨(R u79 Z766 79),(R Z1865 u108 108),(R u56 Z2764 56),(R Z4097 u60 60)⟩,⟨(R u21 Z1044 21),Z2029,Z3158,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1064 85),Z2046,Z3186⟩,⟨Z247,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2356 106),Z3641⟩,⟨(R u79 Z543 79),(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3956⟩,⟨(R u79 Z772 79),(R Z1870 u108 108),Z2771,Z4102⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1110 85),(R u121 Z2102 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z335 79),Z1424,Z2382,Z3823⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1757,Z2586,Z4008⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z2850,Z4131⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1230 u84 84) u96 96) u120 120),Z2207,Z3291⟩,⟨Z404,Z1496,Z2416,Z3911⟩,⟨(R u79 Z656 79),Z1798,Z2630,(R Z4047 u60 60)⟩,⟨Z928,(R u37 Z1961 37),(R u57 Z2928 57),Z4149⟩⟩,⟨⟨(R u20 Z158 20),Z1288,(R u101 Z2316 101),Z3328⟩,⟨Z473,(R u32 Z1562 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3934⟩,⟨(R Z720 u74 74),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2699 u84 84) u120 120),Z4080⟩,⟨Z981,(R u101 Z2000 101),(R u57 Z3111 57),Z981⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1069 85),Z2055,Z3198⟩,⟨Z287,Z1368,(R u106 Z2362 106),Z3661⟩,⟨Z547,Z1712,Z2547,Z3984⟩,⟨(R u79 Z776 79),(R u101 Z1892 101),Z2798,Z4107⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1142 21),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3239⟩,⟨(R u79 Z346 79),(R (R Z1442 u84 84) u96 96),Z2388,Z3868⟩,⟨Z597,Z1770,(R Z2592 u122 122),Z4015⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),(R Z2856 u120 120),Z4135⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1239 57),(R (R Z2220 u108 108) u123 123),(R (R Z3312 u96 96) u120 120)⟩,⟨(R u1 Z417 1),Z1543,(R u79 Z2421 79),Z3917⟩,⟨Z689,Z1808,(R Z2641 u123 123),Z4052⟩,⟨(R Z933 u84 84),(R u37 Z1972 37),(R u121 Z2941 121),(R Z4156 u60 60)⟩⟩,⟨⟨Z172,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3424⟩,⟨Z512,Z1592,Z2469,Z3939⟩,⟨(R u79 Z754 79),Z1847,(R u37 (R u21 Z2719 21) 37),Z4086⟩,⟨(R Z985 u84 84),(R u56 Z2017 56),(R u121 Z3132 121),(R Z985 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1083 21),(R Z2062 u120 120),(R Z3205 u122 122)⟩,⟨Z293,Z1375,Z2369,Z3668⟩,⟨Z554,(R u106 Z1749 106),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3993⟩,⟨(R u79 Z808 79),(R u101 Z1901 101),(R u56 Z2811 56),Z4112⟩⟩,⟨⟨Z88,(R u85 Z1159 85),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3246⟩,⟨(R (R (R Z379 u16 16) u24 24) u136 136),(R u85 Z1475 85),(R Z2404 u15 15),Z3901⟩,⟨(R (R Z614 u74 74) u108 108),Z1775,Z2613,Z4037⟩,⟨(R u20 Z896 20),(R u101 Z1938 101),(R (R (R u56 (R Z2883 u24 24) 56) u64 64) u184 184),Z4140⟩⟩,⟨⟨Z141,(R u57 Z1251 57),(R u37 Z2278 37),Z3317⟩,⟨(R u65 Z449 65),(R Z1547 u96 96),(R u79 Z2427 79),Z3924⟩,⟨Z705,Z1813,(R Z2646 u123 123),Z4057⟩,⟨(R u20 Z944 20),(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4160⟩⟩,⟨⟨Z180,Z1319,Z2339,Z3505⟩,⟨Z521,(R u79 Z1598 79),Z2481,Z3947⟩,⟨(R u79 Z762 79),Z1857,(R u101 (R u85 Z2745 85) 101),Z4090⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u56 Z2025 56),(R u121 Z3144 121),(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1106 85),(R u57 Z2080 57),(R Z3210 u122 122)⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1391 u123 123),(R u106 Z2373 106),Z3752⟩,⟨Z558,(R u106 Z1753 106),Z2577,Z4000⟩,⟨Z816,(R u37 Z1907 37),(R u56 Z2815 56),Z4126⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3259 u123 123)⟩,⟨Z400,(R u85 Z1487 85),(R u79 Z2412 79),Z3906⟩,⟨Z618,Z1788,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4042⟩,⟨Z901,Z1957,(R u57 Z2924 57),(R Z4145 u60 60)⟩⟩,⟨⟨(R u20 Z151 20),(R u121 Z1274 121),(R u101 Z2304 101),Z3322⟩,⟨Z462,(R u32 Z1554 32),Z2437,Z3930⟩,⟨Z713,Z1818,Z2687,(R Z4062 u60 60)⟩,⟨Z956,(R u101 Z1996 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4167⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z1338 u74 74) u122 122),Z2349,Z3525⟩,⟨(R Z534 u15 15),(R u37 (R u1 Z1666 1) 37),Z2485,Z3952⟩,⟨(R u79 Z767 79),(R Z1866 u108 108),(R u56 Z2765 56),(R Z4098 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 Z2030 56),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1065 85),Z2048,Z3187⟩,⟨Z284,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2358,Z3644⟩,⟨(R u79 Z544 79),(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),(R Z3958 u60 60)⟩,⟨(R u79 Z773 79),(R u37 (R Z1888 u5 5) 37),Z2778,Z4104⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1111 85),(R u121 Z2106 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z336,Z1430,Z2383,Z3824⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u106 Z1758 106),(R Z2588 u122 122),(R Z4011 u60 60)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),Z2851,Z4132⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1233 u84 84) u96 96) u120 120),Z2214,Z3293⟩,⟨Z405,Z1532,(R u79 Z2417 79),Z3912⟩,⟨(R Z669 u69 69),Z1799,Z2632,Z4048⟩,⟨Z929,(R u37 Z1969 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4151 u60 60)⟩⟩,⟨⟨Z159,Z1296,(R u101 Z2317 101),Z3388⟩,⟨Z476,Z1566,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3935⟩,⟨(R Z722 u74 74),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2700,Z4083⟩,⟨Z982,Z2009,(R u57 Z3112 57),Z982⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1073 85),(R Z2058 u120 120),Z3199⟩,⟨Z288,Z1369,(R u106 Z2366 106),Z3663⟩,⟨Z548,Z1728,Z2560,Z3986⟩,⟨(R u79 Z804 79),(R u101 Z1894 101),(R Z2802 u120 120),Z4108⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1156 85),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3240⟩,⟨(R Z349 u69 69),(R (R Z1445 u84 84) u96 96),Z2390,Z3895⟩,⟨Z599,Z1771,(R Z2593 u122 122),Z4016⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1935 101),(R u56 Z2862 56),Z4136⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),(R (R Z2221 u108 108) u123 123),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u65 Z443 65),Z1544,(R u79 Z2424 79),Z3918⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),Z1809,(R Z2642 u123 123),Z4053⟩,⟨Z936,(R u37 Z1974 37),(R u121 Z2942 121),(R Z4157 u60 60)⟩⟩,⟨⟨Z174,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2329,Z3488⟩,⟨Z515,(R u79 Z1595 79),Z2471,Z3942⟩,⟨(R u79 Z756 79),Z1848,(R u37 (R u21 Z2720 21) 37),Z4087⟩,⟨(R u20 Z992 20),(R u56 Z2019 56),(R u121 Z3137 121),(R u20 Z992 20)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1103 85),(R Z2063 u120 120),(R Z3206 u122 122)⟩,⟨(R Z296 u69 69),Z1384,Z2370,Z3670⟩,⟨(R u79 Z555 79),Z1750,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3994⟩,⟨(R u79 Z810 79),(R u101 (R Z1904 u69 69) 101),(R u56 Z2812 56),Z4113⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1166 85),Z2170,Z3247⟩,⟨Z391,(R u85 Z1478 85),(R Z2406 u15 15),Z3902⟩,⟨(R (R Z615 u74 74) u108 108),Z1782,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4038⟩,⟨(R u20 Z897 20),(R u101 Z1939 101),(R (R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64) u184 184),Z4141⟩⟩,⟨⟨(R u20 Z147 20),(R u121 Z1265 121),(R u37 Z2281 37),Z3318⟩,⟨(R u65 Z450 65),(R Z1548 u96 96),(R u79 Z2428 79),Z3926⟩,⟨Z706,Z1814,Z2675,Z4058⟩,⟨(R u20 Z945 20),(R u101 Z1987 101),Z3096,Z4161⟩⟩,⟨⟨Z182,Z1325,Z2343,Z3519⟩,⟨Z522,(R u79 Z1599 79),(R Z2482 u108 108),Z3948⟩,⟨(R u79 Z763 79),Z1860,(R u101 (R u85 Z2746 85) 101),Z4092⟩,⟨(R (R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52) u148 148),(R u56 Z2027 56),(R u121 Z3150 121),(R (R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1107 85),(R u121 (R u106 Z2093 106) 121),Z3211⟩,⟨(R u79 Z331 79),(R Z1392 u123 123),(R u106 Z2374 106),Z3756⟩,⟨Z562,Z1754,Z2579,Z4002⟩,⟨Z818,(R u37 Z1908 37),Z2823,Z4127⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3260 u123 123)⟩,⟨Z401,(R u85 Z1488 85),Z2413,Z3908⟩,⟨(R u79 Z645 79),Z1791,Z2623,Z4043⟩,⟨Z903,Z1958,(R u57 Z2925 57),Z4146⟩⟩,⟨⟨(R u20 Z155 20),(R u121 Z1277 121),(R u101 Z2307 101),Z3323⟩,⟨Z465,(R u32 Z1557 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3931⟩,⟨Z717,Z1819,(R (R Z2695 u84 84) u120 120),Z4063⟩,⟨Z962,(R u101 Z1997 101),(R (R (R Z3102 u108 108) u122 122) u123 123),Z962⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z1339 u74 74) u122 122),(R Z2350 u42 42),Z3632⟩,⟨(R u79 Z539 79),(R u37 (R u1 Z1672 1) 37),(R Z2486 u108 108),Z3953⟩,⟨(R u79 Z768 79),Z1867,(R u56 Z2766 56),Z4099⟩,⟨(R u85 Z1060 85),(R u56 Z2031 56),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1066 85),Z2050,Z3192⟩,⟨Z285,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2359,Z3645⟩,⟨(R u79 Z545 79),(R u101 (R u65 Z1703 65) 101),Z2537,Z3959⟩,⟨(R u79 Z774 79),(R u101 Z1889 101),Z2796,Z4105⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1112 85),(R u121 Z2109 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z343 79),Z1436,Z2385,Z3854⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1761,(R Z2589 u122 122),(R Z4012 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),Z2852,Z4133⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z2217 u108 108) u123 123),Z3296⟩,⟨Z406,Z1533,(R u79 Z2418 79),(R Z3915 u60 60)⟩,⟨Z671,Z1800,Z2636,Z4049⟩,⟨(R Z930 u84 84),(R u37 Z1970 37),(R u121 Z2939 121),Z4152⟩⟩,⟨⟨(R u20 Z160 20),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2320 101),Z3412⟩,⟨(R Z481 u42 42),Z1571,Z2463,(R Z3937 u60 60)⟩,⟨(R Z723 u74 74),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 (R u21 Z2710 21) 37),Z4084⟩,⟨(R Z983 u84 84),Z2011,(R u57 Z3117 57),(R Z983 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 (R Z1075 u69 69) 85),(R Z2060 u120 120),Z3200⟩,⟨Z290,Z1372,(R u106 Z2367 106),Z3665⟩,⟨(R u79 Z550 79),(R Z1734 u42 42),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3991⟩,⟨(R u79 Z805 79),(R u101 Z1895 101),(R Z2803 u120 120),Z4109⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1157 85),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3241⟩,⟨Z353,(R (R Z1446 u84 84) u96 96),Z2394,Z3896⟩,⟨(R Z612 u74 74),Z1773,Z2594,Z4034⟩,⟨Z883,(R u101 Z1936 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z4138 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),(R Z2222 u123 123),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u65 Z446 65),Z1545,Z2425,Z3921⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),Z1810,(R Z2644 u123 123),Z4055⟩,⟨(R u20 Z941 20),(R Z1983 u167 167),(R u121 Z2943 121),Z4158⟩⟩,⟨⟨Z176,Z1315,Z2332,Z3495⟩,⟨Z516,(R u79 Z1596 79),Z2475,Z3944⟩,⟨(R u79 Z757 79),Z1850,(R u101 (R u85 Z2736 85) 101),Z4088⟩,⟨(R (R (R (R u20 Z1010 20) u24 24) u28 28) u148 148),Z2022,(R u121 Z3138 121),(R (R (R (R u20 Z1010 20) u24 24) u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1104 85),Z2064,(R Z3207 u122 122)⟩,⟨(R Z297 u69 69),(R Z1389 u123 123),Z2371,Z3742⟩,⟨(R u79 Z556 79),Z1751,Z2571,Z3997⟩,⟨(R u79 Z812 79),Z1905,(R u56 Z2813 56),Z4124⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1167 85),Z2188,Z3251⟩,⟨Z392,(R u85 Z1481 85),Z2409,Z3904⟩,⟨(R Z616 u108 108),Z1785,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4040⟩,⟨(R u20 Z898 20),(R u101 Z1940 101),(R (R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64) u184 184),Z4142⟩⟩,⟨⟨(R u20 Z149 20),(R u121 Z1268 121),(R u37 Z2287 37),Z3319⟩,⟨(R Z455 u74 74),(R Z1550 u96 96),Z2429,Z3927⟩,⟨Z707,Z1815,Z2676,Z4059⟩,⟨(R u20 Z946 20),(R u101 Z1988 101),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4165 u60 60)⟩⟩,⟨⟨Z185,(R Z1336 u122 122),Z2344,Z3521⟩,⟨Z528,(R Z1601 u96 96),(R Z2483 u108 108),Z3949⟩,⟨(R u79 Z765 79),Z1863,Z2753,Z4093⟩,⟨(R (R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52) u148 148),(R u56 Z2028 56),Z3155,(R (R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1108 85),(R u121 (R u106 Z2096 106) 121),Z3225⟩,⟨Z333,(R Z1393 u123 123),Z2375,Z3816⟩,⟨Z565,(R u106 Z1755 106),Z2580,Z4004⟩,⟨Z821,(R u37 Z1909 37),Z2832,Z4128⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3262 u123 123)⟩,⟨Z402,(R u85 Z1490 85),Z2414,Z3909⟩,⟨(R u79 Z647 79),Z1796,Z2626,Z4044⟩,⟨Z908,(R u37 Z1959 37),(R u57 Z2926 57),Z4147⟩⟩,⟨⟨Z156,(R u121 Z1280 121),(R u101 Z2310 101),Z3325⟩,⟨Z470,(R u32 Z1558 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3932⟩,⟨(R Z718 u74 74),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2696 u84 84) u120 120),Z4064⟩,⟨Z979,(R u101 Z1998 101),Z3105,Z979⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z1340 u74 74) u122 122),(R Z2351 u42 42),Z3635⟩,⟨Z541,(R u37 (R u1 Z1677 1) 37),(R Z2487 u108 108),Z3954⟩,⟨(R u79 Z769 79),(R Z1868 u108 108),(R u56 Z2767 56),Z4100⟩,⟨(R u85 Z1061 85),Z2042,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u85 Z1061 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
