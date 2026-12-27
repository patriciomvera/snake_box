import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955623329876) (lf 57349) (lf 57349)) (lf 100617059360903) (lf 13758931085) (lf 130307497500845)) (node (lf 11611021453) (lf 16040468655) (lf 1744981) (lf 8389615707)) (node (lf 10256632912558071889926) (lf 101717107957927) (lf 14698569883) (lf 3211553)) (node (lf 855771900466610318) (lf 12819292335) (lf 123709622460577) (lf 3293535))) (node (node (node (lf 10000375941) (lf 131956831289446) (lf 10000375941) (lf 10000375941)) (lf 101716168335525) (lf 16040730831) (lf 132507191861423)) (node (lf 44533509529617) (lf 97318524493969) (lf 990910679573102740) (lf 141304224768237)) (node (lf 12282159239) (lf 101717107875993) (lf 15101305051) (lf 3162411)) (node (lf 10805780625) (lf 125908377182341) (lf 55531981545509) (lf 3187075))) (node (node (lf 10134560903) (lf 1532077) (lf 7584096337) (lf 141303419363505)) (node (lf 14161191059) (lf 12282405043) (lf 122609976533143) (lf 8188182622)) (node (lf 101715094446217) (lf 8254890043) (lf 53332690034775) (lf 3326269)) (node (lf 99517413531813) (lf 117661570228358) (lf 61029808136231) (lf 1376296))) (node (node (lf 2751537157) (lf 12684992653) (lf 1080987069898653840) (lf 2056419)) (node (lf 99516071190661) (lf 101716973740181) (lf 1008925627905638552) (lf 3252619)) (node (lf 10403094669) (lf 1423171021246464044) (lf 53332690051153) (lf 3162443)) (node (lf 56628003282983) (lf 1794255) (lf 62129722662957) (lf 126456051843126)))) (node (node (node (node (lf 1106053) (lf 125358687682646) (lf 1106053) (lf 1106053)) (lf 819750800968704134) (lf 1695823) (lf 1135037413527748780)) (node (lf 13758734477) (lf 12819226767) (lf 5704925252) (lf 16980599003)) (node (lf 10268893331) (lf 101717107859607) (lf 53332555817045) (lf 3326241)) (node (lf 999903581619536014) (lf 6778626117) (lf 9445746397716005191840) (lf 3309923))) (node (node (lf 13221666949) (lf 101716168319113) (lf 13893165199) (lf 1974385)) (node (lf 6493974569610265067656) (lf 132503030833321) (lf 52232641372183) (lf 139105067180221)) (node (lf 7896026202252887867526) (lf 136901614280873) (lf 123709890928845) (lf 3309867)) (node (lf 1351717) (lf 5839118407) (lf 55531914428452) (lf 100065222246416))) (node (node (lf 13355835527) (lf 3288703013) (lf 101553901350691461298487312) (lf 1153054011731837136)) (node (lf 12013756563) (lf 12282388627) (lf 999917878962077846) (lf 141304224751857)) (node (lf 7969822190145161576596) (lf 12685107379) (lf 6376087639) (lf 3309887)) (node (lf 125906229469349) (lf 5436399625) (lf 60480052314150) (lf 125355600674856))) (node (node (lf 2751668233) (lf 1433647) (lf 5704933395) (lf 1859763)) (node (lf 14295408773) (lf 846777897163571348) (lf 6376104027) (lf 3350935)) (node (lf 14832378005) (lf 139100906021045) (lf 53332622934096) (lf 3293515)) (node (lf 30239724199943) (lf 6241787981) (lf 68726792429613) (lf 1736788)))) (node (node (node (node (lf 1089541) (lf 125359358771296) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 6375989319) (lf 62129856897071)) (node (lf 113809185431687) (lf 1450033) (lf 117112149942421) (lf 2072701)) (node (lf 12282175639) (lf 855785096552530086) (lf 68725987057749) (lf 3309861)) (node (lf 158331889188880) (lf 6778560517) (lf 1859683) (lf 3309933))) (node (node (lf 1543577607) (lf 828755251310133384) (lf 1712209) (lf 62129789829200)) (node (lf 7674638256168252833928) (lf 1466419) (lf 51682885550102) (lf 1153060609606910172)) (node (lf 1677901832) (lf 1116994424628740264) (lf 15101305037) (lf 3244337)) (node (lf 29139809902597) (lf 6912794631) (lf 129757741858980) (lf 126453501706256))) (node (node (lf 7305658333200028598407) (lf 7315234853) (lf 132506252353741) (lf 1153054011597390000)) (node (lf 99516071190675) (lf 33538661834789) (lf 119311441764505) (lf 141304157634800)) (node (lf 155037179789339) (lf 12819325083) (lf 15101321435) (lf 3227973)) (node (lf 125905692565637) (lf 4698177544) (lf 130857387704518) (lf 116560312827956))) (node (node (lf 84122371432581) (lf 4228243495) (lf 12470404365078758055954) (lf 141303956054201)) (node (lf 1237015) (lf 1499191) (lf 8255168603) (lf 3162391)) (node (lf 990895282853200012) (lf 16980091061) (lf 123710025212121) (lf 3162451)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 139104396091621) (lf 1884262)))) (node (node (node (node (lf 9463472261) (lf 138553498501216) (lf 9463472261) (lf 9463472261)) (lf 26391030841380) (lf 7449731087) (lf 7449927727)) (node (lf 13892968591) (lf 62125695672361) (lf 990910679573217476) (lf 68727664902236)) (node (lf 118209782161559) (lf 855784546461073558) (lf 12839492374438441861196) (lf 3227943)) (node (lf 1843361) (lf 11953940565911115702276) (lf 15436906723) (lf 3285391))) (node (node (lf 2617434119) (lf 483373) (lf 6510223437) (lf 141303419363565)) (node (lf 369322658980085779) (lf 3959873587) (lf 122610110881943) (lf 1153060608667254972)) (node (lf 101715631349911) (lf 1531963) (lf 16980353237) (lf 3309875)) (node (lf 55528894275589) (lf 127008023109831) (lf 1892455) (lf 1245208))) (node (node (lf 2751537159) (lf 15906250925) (lf 1080987069898670284) (lf 811091)) (node (lf 117110136283283) (lf 32988906012708) (lf 136904298930389) (lf 3162371)) (node (lf 14698111123) (lf 9224227824150620029082) (lf 14967070935) (lf 3211591)) (node (lf 1026915284316102788) (lf 745551) (lf 1071983720075411622) (lf 116560447045686))) (node (node (lf 756688309946753158) (lf 7449600047) (lf 14698602707) (lf 16711876792)) (node (lf 47830433718279) (lf 34088551858214) (lf 16846135515) (lf 3326231)) (node (lf 14966841505) (lf 4228341815) (lf 123709890961617) (lf 3244381)) (node (lf 127005338443943) (lf 15906513101) (lf 139104396091565) (lf 117661971955796))))) (node (node (node (node (node (lf 155653) (lf 136353669906516) (lf 155653) (lf 155653)) (lf 127005875364007) (lf 15906611405) (lf 139104127393965)) (node (lf 13758505101) (lf 12819226791) (lf 51132995625029) (lf 8389615675)) (node (lf 10256777027746147745798) (lf 101717107957911) (lf 16846119067) (lf 3244321)) (node (lf 999887088542466190) (lf 105015844192430) (lf 141302345441441) (lf 3318163))) (node (node (node (lf 11074117765) (lf 138553901154406) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 14027448463) (lf 131407143362735)) (node (lf 2951623176328392572936) (lf 132503030849705) (lf 1761367) (lf 141304224768221)) (node (lf 14429642887) (lf 136901614297257) (lf 139103053766869) (lf 3195179)) (node (lf 15100813465) (lf 116561924366468) (lf 59930162274341) (lf 3219847))) (node (node (lf 11208302727) (lf 1532079) (lf 6510223377) (lf 132507191877809)) (node (lf 10403111059) (lf 12550840499) (lf 999917878962176198) (lf 8188182590)) (node (lf 119309428007049) (lf 4228341811) (lf 6510338139) (lf 3162431)) (node (lf 95119098552453) (lf 126457663250566) (lf 60480052543558) (lf 116559507521576))) (node (node (lf 22541666230281) (lf 15906349229) (lf 1728595) (lf 2056403)) (node (lf 117108257235077) (lf 103916265447589) (lf 1117012018962530456) (lf 3260675)) (node (lf 14832328853) (lf 1423205656064114740) (lf 53332690051105) (lf 3195211)) (node (lf 30239321546759) (lf 14631420108) (lf 68727060930637) (lf 131953610063926)))) (node (node (node (node (lf 1204357) (lf 126458199326806) (lf 1204357) (lf 1204357)) (lf 1035923583082487942) (lf 5436465223) (lf 1957999)) (node (lf 918828891648401540) (lf 16040583343) (lf 6174711876) (lf 16980598971)) (node (lf 100615582834835) (lf 105015642841255) (lf 68725987057755) (lf 3178789)) (node (lf 999903581216882830) (lf 5167947781) (lf 9445746397716005126304) (lf 3342691))) (node (node (lf 13221798021) (lf 6789194545579406164104) (lf 16040845519) (lf 62129856946257)) (node (lf 7674566190327676371080) (lf 132503030833297) (lf 51682885648454) (lf 139105067049149)) (node (lf 1253401) (lf 136901614280857) (lf 139103322218709) (lf 3326251)) (node (lf 29140078370853) (lf 6912860231) (lf 59380406452260) (lf 1179664))) (node (node (lf 11208417415) (lf 4094042157) (lf 132506252353743) (lf 1153054011731837104)) (node (lf 14161240211) (lf 12550824083) (lf 999917328870719638) (lf 141304224751841)) (node (lf 7969822186296669536392) (lf 12685107355) (lf 6376054863) (lf 3326271)) (node (lf 125905424130181) (lf 5436383241) (lf 131407143526599) (lf 131952670539816))) (node (node (lf 84122371432583) (lf 3288719399) (lf 6107619411) (lf 1728691)) (node (lf 14295670933) (lf 828761849185206420) (lf 6241869907) (lf 3178765)) (node (lf 846764701211852940) (lf 16980091067) (lf 53332622934048) (lf 3342667)) (node (lf 56628540203047) (lf 7315529805) (lf 13429734148748914294828) (lf 1753174)))) (node (node (node (node (lf 2483101701) (lf 126458870415456) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 7449731143) (lf 7584211023)) (node (lf 11745239183) (lf 26941189333009) (lf 121510599237829) (lf 68727732019293)) (node (lf 14429659287) (lf 855785096552530070) (lf 68725987057741) (lf 3326245)) (node (lf 158336117121040) (lf 55531042086981) (lf 6913040483) (lf 3342701))) (node (node (lf 2617319431) (lf 828759099802173576) (lf 6510223439) (lf 62129789829168)) (node (lf 1204243) (lf 3691421747) (lf 119311441748167) (lf 1153060609606910140)) (node (lf 17593863946248) (lf 1116994424628740248) (lf 16980386013) (lf 3260721)) (node (lf 55528894308389) (lf 56630687948871) (lf 125909249589412) (lf 138548129792016))) (node (node (lf 1122313) (lf 7315365933) (lf 123709085556881) (lf 1007715)) (node (lf 117108257235091) (lf 32988906012708) (lf 136904298930391) (lf 141304157634784)) (node (lf 1269907) (lf 16845889723) (lf 123710025162959) (lf 3293509)) (node (lf 125906229436549) (lf 5369282568) (lf 130857387704486) (lf 123157382692916))) (node (node (lf 92918464454789) (lf 3154436111) (lf 14430150867) (lf 17181909208)) (node (lf 30238247673875) (lf 34638307680279) (lf 4501428942933745877018) (lf 3211543)) (node (lf 990895282450497676) (lf 16980091053) (lf 123710025212065) (lf 3227987)) (node (lf 10847144912193109417990) (lf 6241755149) (lf 132507057823949) (lf 1966192)))) (node (node (node (node (lf 10000343173) (lf 126459138850916) (lf 10000343173) (lf 10000343173)) (lf 22542538801160) (lf 4058707078566841466894) (lf 13503521126143398363182)) (node (lf 927837190414786694) (lf 62125695639569) (lf 990910679573217428) (lf 68727664902204)) (node (lf 12282159251) (lf 101717107974313) (lf 12839492372788973043788) (lf 3260711)) (node (lf 10805780625) (lf 125908377247941) (lf 1876069) (lf 3309935))) (node (node (lf 4764917767) (lf 483375) (lf 7583965261) (lf 132507192107217)) (node (lf 10134659219) (lf 3691405331) (lf 119311441649815) (lf 8255299679)) (node (lf 119307817394327) (lf 4228358203) (lf 16980353229) (lf 3178813)) (node (lf 10773132750418941878276) (lf 118211393151111) (lf 61029808365639) (lf 123155503644696))) (node (node (lf 1140924421) (lf 12684992677) (lf 1008921229322190992) (lf 811059)) (node (lf 10268876933) (lf 4026966052) (lf 123709622493337) (lf 3187075)) (node (lf 14698373275) (lf 1548349) (lf 14967038159) (lf 3227975)) (node (lf 1368103) (lf 181425459019852) (lf 1941613) (lf 117659958689846))) (node (node (lf 756688309946753156) (lf 4058562945784431820814) (lf 14430134419) (lf 140754200232120)) (node (lf 47832447000599) (lf 34088551858198) (lf 14967070931) (lf 3277083)) (node (lf 12819062935) (lf 4228309039) (lf 141302345474265) (lf 3277149)) (node (lf 100616656707719) (lf 14027432077) (lf 132507057627309) (lf 123159530176596))))) (node (node (node (node (node (lf 155655) (lf 138552693194836) (lf 155655) (lf 155655)) (lf 127005338427527) (lf 15906480269) (lf 1080994217999302828)) (node (lf 112711552868493) (lf 11745419407) (lf 50583239802948) (lf 1007707)) (node (lf 10256777044238889312262) (lf 105015777091751) (lf 9224371956933029675162) (lf 3277089)) (node (lf 999903581619568790) (lf 1613893) (lf 9445746397716005191888) (lf 3162467))) (node (node (node (lf 13221601413) (lf 136355548954736) (lf 13221601413) (lf 13221601413)) (lf 101716705222823) (lf 14966972615) (lf 131957436039342)) (node (lf 97317584773263) (lf 132503030849681) (lf 52232641470487) (lf 141304224768189)) (node (lf 14429905047) (lf 136901614297241) (lf 14832853205) (lf 3244331)) (node (lf 15100813457) (lf 125358017388676) (lf 59380406698052) (lf 83572547584016))) (node (node (lf 13355786375) (lf 12483674284) (lf 7583965201) (lf 141303419347153)) (node (lf 12013723795) (lf 12148170899) (lf 999917878962176150) (lf 8188051518)) (node (lf 6789122479188201341064) (lf 4228341787) (lf 6510338135) (lf 3211583)) (node (lf 125905692598437) (lf 5436399685) (lf 60480052543526) (lf 117659019165736))) (node (node (lf 1677860873) (lf 15906218125) (lf 5839167571) (lf 2056371)) (node (lf 117110136316053) (lf 101716973625493) (lf 1117015867454570648) (lf 3293443)) (node (lf 12684845197) (lf 1423205656064114732) (lf 53332689952801) (lf 3244363)) (node (lf 56628540153895) (lf 1679437) (lf 68727060930605) (lf 136351656640566)))) (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 1035927981531652230) (lf 6376005711) (lf 7584211047)) (node (lf 1216014783430647814) (lf 16040452239) (lf 121510599237843) (lf 16846119099)) (node (lf 118207768879251) (lf 100617327796375) (lf 68725718605909) (lf 3195173)) (node (lf 1318945) (lf 6778691653) (lf 9445746397715736690848) (lf 3178861))) (node (node (lf 7231862348606289805445) (lf 828759099802173604) (lf 16040714383) (lf 62129856946225)) (node (lf 7674638256168252850316) (lf 132503030800529) (lf 51682885648406) (lf 141304224653533)) (node (lf 18143619768329) (lf 136901614182553) (lf 15101305045) (lf 3178801)) (node (lf 24741763391493) (lf 6912925767) (lf 130307497435301) (lf 116557896908816))) (node (node (lf 13355901063) (lf 7315267629) (lf 123709085573265) (lf 1085498367919390896)) (node (lf 7748434236364146507923) (lf 837769598330101906) (lf 123709622509781) (lf 141304224686305)) (node (lf 7969822190145161576584) (lf 16845873339) (lf 12913153249393756520526) (lf 3350935)) (node (lf 99517413499013) (lf 5369282628) (lf 127008828350631) (lf 138549740404776))) (node (node (lf 92918464454791) (lf 4228259887) (lf 5839151123) (lf 137454121795762)) (node (lf 117110136283269) (lf 846776247694688404) (lf 8255152219) (lf 3326221)) (node (lf 990879889287708812) (lf 12685058221) (lf 53332622835744) (lf 3178833)) (node (lf 56628540137479) (lf 6241755205) (lf 13429788193594314162220) (lf 1835104)))) (node (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 5302181903) (lf 7584210991)) (node (lf 13892722831) (lf 62125695688745) (lf 121510599237781) (lf 68727731888189)) (node (lf 100615582834823) (lf 828762948696850582) (lf 68725718556749) (lf 3162407)) (node (lf 1319065) (lf 46734412128261) (lf 194620404039779) (lf 3211631))) (node (node (lf 4764803079) (lf 828759099802157192) (lf 7583965263) (lf 62129789599792)) (node (lf 3422740499) (lf 3959857203) (lf 119311441748119) (lf 1153060609606779068)) (node (lf 2147688456) (lf 1116994424628641944) (lf 139103053717709) (lf 3309873)) (node (lf 55528088969221) (lf 56630687883271) (lf 1062975421309026468) (lf 98966247473176))) (node (node (lf 22541666164743) (lf 11879686309) (lf 132505178579089) (lf 1007699)) (node (lf 12147925139) (lf 4026966066) (lf 123709622509721) (lf 141304157569248)) (node (lf 1532059) (lf 12550824091) (lf 15101321431) (lf 3342661)) (node (lf 810742502202318980) (lf 5369266184) (lf 127008761233574) (lf 136351522422836))) (node (node (lf 92919001325701) (lf 7449468967) (lf 14698586323) (lf 17181909176)) (node (lf 47830433718291) (lf 30239992635415) (lf 14967087323) (lf 3227927)) (node (lf 990895282853150860) (lf 1135011022429913260) (lf 141302345490649) (lf 3277139)) (node (lf 100617059377319) (lf 14027432133) (lf 132507057823917) (lf 2031736)))) (node (node (node (node (lf 11074084997) (lf 131956697071716) (lf 11074084997) (lf 11074084997)) (lf 26391030841352) (lf 14027448519) (lf 132507192058063)) (node (lf 1187857) (lf 11215841098488869093392) (lf 972894631594852500) (lf 68727664771132)) (node (lf 14429642899) (lf 101717107974297) (lf 123709890978005) (lf 3309863)) (node (lf 15100813465) (lf 117111747289221) (lf 59930162520133) (lf 3342703))) (node (node (lf 4765048839) (lf 163831125229612) (lf 5436448785) (lf 132507192107185)) (node (lf 10403094675) (lf 3959840787) (lf 122609976631495) (lf 8255168575)) (node (lf 119307280507017) (lf 4094124083) (lf 9298167940976811344076) (lf 3195197)) (node (lf 10773348923201055662084) (lf 127007486173319) (lf 61029808365607) (lf 136349643374616))) (node (node (lf 22541666164741) (lf 11611185293) (lf 1080978823360118928) (lf 679987)) (node (lf 12147957909) (lf 103916265447603) (lf 136903762026649) (lf 3195139)) (node (lf 12550627475) (lf 68723570860085) (lf 1008928926708973774) (lf 3293511)) (node (lf 30239724216359) (lf 1695949) (lf 68727060930661) (lf 123157516910646))) (node (node (lf 1207006484530044932) (lf 11879702695) (lf 14698569875) (lf 2056315)) (node (lf 47832446984211) (lf 30239925518358) (lf 16846151899) (lf 3326235)) (node (lf 14966546575) (lf 1432179320012849198) (lf 123709890961569) (lf 3342685)) (node (lf 127005875314855) (lf 14832738501) (lf 139104127590605) (lf 125358553464916))))) (node (node (node (node (node (lf 141838207991812) (lf 123159664394326) (lf 141838207991812) (lf 141838207991812)) (lf 127005875298439) (lf 8707854109071898083468) (lf 1135039063399170220)) (node (lf 11610988677) (lf 16040452263) (lf 6174711890) (lf 1007675)) (node (lf 10256777044238822162438) (lf 105015777091735) (lf 1810525) (lf 3293473)) (node (lf 999903581619568782) (lf 5704884293) (lf 8302034753247350751392) (lf 3228003))) (node (node (node (lf 11074183301) (lf 138555109113976) (lf 11074183301) (lf 11074183301)) (lf 101716168335497) (lf 16040714439) (lf 131407076245678)) (node (lf 114910844559503) (lf 97318390276241) (lf 47834326425623) (lf 139105067180253)) (node (lf 118209782145159) (lf 101716973658265) (lf 16980353243) (lf 3260715)) (node (lf 123705863905425) (lf 1630279) (lf 59380406698020) (lf 92368640737296))) (node (node (lf 11208351879) (lf 1417261) (lf 62128917192721) (lf 141303419347121)) (node (lf 14161207443) (lf 12550856883) (lf 972895731106496662) (lf 7382745150)) (node (lf 7969714099905612644488) (lf 12819341499) (lf 6510338127) (lf 3277119)) (node (lf 99517145063557) (lf 4765294601) (lf 56631426072614) (lf 123156577386536))) (node (node (lf 2751602697) (lf 8707709976289488437388) (lf 6107603027) (lf 1859795)) (node (lf 12147925125) (lf 846777897163571364) (lf 1117015867454554264) (lf 3326211)) (node (lf 12684894357) (lf 12685107381) (lf 53332555735073) (lf 3260747)) (node (lf 56627600613383) (lf 5436448837) (lf 68726792429645) (lf 138550679928886)))) (node (node (node (node (lf 9798992004) (lf 138552827412566) (lf 9798992004) (lf 9798992004)) (lf 1384489) (lf 7449747535) (lf 62129856897103)) (node (lf 9731956871) (lf 8781505959783715618958) (lf 119311307530437) (lf 138555311210682)) (node (lf 10268893319) (lf 105015642742935) (lf 53332555767885) (lf 3227941)) (node (lf 53328528744465) (lf 5704818693) (lf 9445746396616225063072) (lf 3195245))) (node (node (lf 1105927) (lf 792726454291169416) (lf 8781650092566125265038) (lf 62129722499121)) (node (lf 7674638256168252850312) (lf 1080961229026328744) (lf 47834259308566) (lf 141304224653501)) (node (lf 2147688470) (lf 833265998702641304) (lf 139103322218701) (lf 3211569)) (node (lf 55528357437477) (lf 5839052807) (lf 129757741859012) (lf 123154966773776))) (node (node (lf 13356032135) (lf 4094009381) (lf 132505178595473) (lf 1153054011731607728)) (node (lf 10268876947) (lf 1482805) (lf 136903762043093) (lf 141303956250849)) (node (lf 7969822190145161560200) (lf 12819325107) (lf 123710025195735) (lf 3178821)) (node (lf 125906229502117) (lf 43985163288584) (lf 131407143297191) (lf 1474612))) (node (node (lf 92919001325703) (lf 7449485359) (lf 6107586579) (lf 2039929)) (node (lf 7822230218758660702340) (lf 846777897163456660) (lf 6376087635) (lf 3211535)) (node (lf 990895282853200020) (lf 139100905971885) (lf 53332488618016) (lf 3211601)) (node (lf 10846928735012546469894) (lf 7315497029) (lf 13429788191944442740780) (lf 1867876)))) (node (node (node (node (lf 4630814725) (lf 136354475212896) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 7449862223) (lf 7449927759)) (node (lf 11745222791) (lf 26941055115281) (lf 119311307415701) (lf 68726792364093)) (node (lf 118207768879239) (lf 855785096552431766) (lf 12839366271999406669900) (lf 3211559)) (node (lf 1319057) (lf 55531042021381) (lf 15504023779) (lf 3244399))) (node (node (lf 4764852231) (lf 385069) (lf 62128917192783) (lf 62129655382064)) (node (lf 5570224147) (lf 3557187603) (lf 122610110881991) (lf 1139548160517701820)) (node (lf 101715094462613) (lf 1116994424494424216) (lf 14832804045) (lf 3326257)) (node (lf 55528894341157) (lf 12027736550504854511622) (lf 129757741613220) (lf 100065759117336))) (node (node (lf 1677795335) (lf 12685025453) (lf 132506252353681) (lf 1007667)) (node (lf 14295408787) (lf 3557179428) (lf 136903762043033) (lf 141303889133792)) (node (lf 1794203) (lf 16845856923) (lf 15101321423) (lf 3162439)) (node (lf 1026919682631073957) (lf 745549) (lf 130857387475110) (lf 1490998))) (node (node (lf 92919001391241) (lf 4228243471) (lf 14295916691) (lf 140754200232120)) (node (lf 30238247673863) (lf 34638307581975) (lf 14832853203) (lf 3277079)) (node (lf 12819112087) (lf 1564735) (lf 141302345490593) (lf 3178845)) (node (lf 96218610196615) (lf 14832771277) (lf 139104396091597) (lf 2064508)))) (node (node (node (node (lf 13221568645) (lf 138553766936676) (lf 13221568645) (lf 13221568645)) (lf 26391030824968) (lf 14966989007) (lf 132507192058031)) (node (lf 26940249612297) (lf 11216124826914795126800) (lf 990909030104334484) (lf 68726725247036)) (node (lf 118209782145171) (lf 136901614297269) (lf 139103322218715) (lf 3326247)) (node (lf 15100813457) (lf 125907840311429) (lf 59930162520101) (lf 3252619))) (node (node (lf 9597689991) (lf 1433773) (lf 62128917192781) (lf 141303419363537)) (node (lf 12013707411) (lf 11289668611578937106450) (lf 118211661586583) (lf 7449862207)) (node (lf 119309428007063) (lf 4094124059) (lf 1826911) (lf 3309885)) (node (lf 10773348927599370608644) (lf 127008023044231) (lf 56631493189671) (lf 98967321215016))) (node (node (lf 1677795333) (lf 15906218149) (lf 1080987069898670224) (lf 67076786634802)) (node (lf 14295441557) (lf 101716973740197) (lf 136904298930329) (lf 3227907)) (node (lf 14698373275) (lf 68723570810925) (lf 1843297) (lf 3342663)) (node (lf 25841275035655) (lf 1794253) (lf 62129722662989) (lf 125356540198966))) (node (node (lf 9731940485) (lf 12819243183) (lf 981902380739747986) (lf 1024123)) (node (lf 47832446984199) (lf 34088551759894) (lf 14967070875) (lf 3178785)) (node (lf 14966841499) (lf 12819325111) (lf 141302345441489) (lf 3211615)) (node (lf 127004935774343) (lf 15906480325) (lf 139104127590573) (lf 126458065109076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ada414c3ad0955 0x1c4007482b8a72 0xdb4177482d80d6 0xc4a0e6c0e7039a) (w 0x71c177482f8582 0x19fc362483181ce 0x20d623284ac9067 0x20de34c86550909)) (q (w 0x20e62ee838d0b55 0xb5241dc6550d89 0xeb4258483d8566 0x10041fe8172907f) (w 0xdec0ee82f89083 0x1c2c39281bd047a 0x1b6436f86db0dc2 0x19a42e94843800e))) (q (q (w 0x211e30686c2908b 0x126c2f880290749 0x11d434486b10932 0x155c2a883e29093) (w 0x213632e84ac9097 0xa4427c0d7001d 0x126a428c4990936 0xbea429c6b10cc6)) (q (w 0x119424348558566 0x2166087800e90af 0x1e6438d485b8212 0x217619687c08e37) (w 0x1b2c3f6485f8fea 0x532431c7f710c3 0xc9c3e04865833a 0x21a62c985c290cf)))) (q (q (q (w 0x19ea435c0e50935 0x1e8c3b1486d90be 0x21c60ce87ec90df 0x19642d44873829a) (w 0x1f0419087d690eb 0x1ee243cc7b910ef 0x19fc360487b90be 0x21fe2aa84c490fb)) (q (w 0x12ac440c6550d81 0x221643387b89107 0x402443c67f0d85 0x6540c041018de6) (w 0x222e15982d69113 0x9cc17c488d8026 0x6540c1427384ee 0x223e20286b684ef))) (q (q (w 0x1ada448c08902e1 0x1ae2449c5070bb6 0x199435948958be2 0x219e43387ce912f) (w 0xf6c39487830ed1 0x7ec18a4899847a 0x227616282e89137 0x105620a84191105)) (q (w 0x1caa20cc3770625 0x126a395c23d0dd2 0x7ec18b489f88e6 0x228e32d85a89143) (w 0x51a452c3710d69 0x1e7c37a48a7832a 0x37406f87d08deb 0x22a630686c68fa3))))) (q (q (q (q (w 0xf8a455c5390935 0x22be29288ad8a6e 0x91237cc6e90df1 0x17dc35c48b184aa) (w 0x54c00748b38a76 0x22de0fe85d6916b 0x22e6160837105d1 0xca433a48bb81d6)) (q (w 0x15de2bb86b4917b 0x51a45fc5db0d71 0x155426448c18346 0x231634286c49187) (w 0x1b12463c66b0629 0x33c00748c98cae 0x233629785849197 0x1222467c52707c5))) (q (q (w 0x1ca411e48d18cba 0x13d41fe83e28e53 0x11f40ac850491a7 0x17e4154865082b3) (w 0x454085800e88fb 0x235e457885091ab 0x236607180d3001d 0x1a6a46dc0db1195)) (q (w 0x44c0c448dd8cfe 0x1274469849a91bf 0x13f434748d391b2 0x234c26248e18486) (w 0x11cc46b48d388e6 0xb34351866c91c7 0x234c09b810d0936 0x36c0a7413788e6)))) (q (q (q (w 0x239e1ff860691cb 0x109427fc4ff0ab9 0x19b2474c1890302 0x151425548eb8d1a) (w 0x23be32e82d491db 0x1e52478c2430d1d 0x23ce30d83db10de 0x62247ac3850799)) (q (w 0x19c3d248f7832e 0x23e63cf86de8f4b 0x181a47dc0070e4a 0x23f62d785b304be) (w 0x181c12c825f0469 0x2406347866c91ff 0x240e1b4836f0489 0xf6c00388f90ec9))) (q (q (w 0x24161d088fc91f3 0x169a483c2b305a5 0xd6c34d49098ca6 0x243616082ea9217) (w 0x1412487c5270a09 0x55c487491182ae 0x244e2fe85b0921f 0x2456165868b0cd9)) (q (w 0xe7c0e2800f048a 0x245e2fe85af0b62 0xbe248cc65b05f1 0xdcc122491b8566) (w 0x14ec467436b86d6 0x180c0148406919f 0x2f41f18245001e 0x5d40b8815702aa)))))) (q (q (q (q (q (w 0x56248ec8cf06d6 0x1fc1f1800f0d12 0x566467891d0106 0x914007802704cd) (w 0x5d40b8868b017a 0xfe41fd80a70d6e 0x26c1b5815908b2 0x16a2053c8cf050a)) (q (w 0xd441c141598366 0x1b9a1c1c1890306 0xb1406646e78dd2 0x96432388e68dd3) (w 0x7242d882350b66 0x19642d246478652 0x91248ec48511cf 0xbac174837f04b6))) (q (q (w 0x3a48fc2c1105e 0xb1c336492181aa 0xb7c180832e9247 0x227606a889c924b) (w 0x862493c0d51171 0xb1c12249298366 0x24b607388b89257 0x19b2497c67f0d31)) (q (w 0x180c12249318d12 0x1ad4344868b07c6 0x24ce467836b0d72 0x1fba49ac1b30b55) (w 0x11942554937871a 0x24ee220856e9273 0x192c20e85fb07c5 0x96432445fb8c9e)))) (q (q (q (w 0x133c339493d8c9e 0x192449e8608927f 0x9f411282088c93 0x250e0c688e89283) (w 0x11044a2c06907a5 0x12c24a4c3a7128f 0x25362a2894b81f6 0xf0420e864f0fe5)) (q (w 0x25464a487c0929f 0x82413e894f929e 0x157c4a14953809e 0x9140aa818a9287) (w 0x10a420e8425127a 0xc244a887f30782 0x13c4a98203060a 0x252c3eb49558b9e))) (q (q (w 0x7f44abc5451297 0x25561d387eb12aa 0x1ee44aa893f0fd1 0x2566223856c92ab) (w 0x122a4aac9550ce9 0xe34242495b871a 0x257e19487ce92bb 0x16c44b0c5db0d31)) (q (w 0x177432587f292c7 0x258c3f786990bb6 0x14442e685cf0cfe 0x259633a82250442) (w 0x1a4b3c95b0fbd 0x8f236fc6e10dbe 0x197424346e191f6 0x86a4b4c2d711f7))))) (q (q (q (q (w 0x3324b5c06903b6 0x19b4007868f0a06 0x90c16f82e503a6 0x19d43488209065e) (w 0x25b618f87ce8a07 0x192c32783f90c11 0x25c61c683d092df 0x1f044b9c06907a1)) (q (w 0x25de3f7838d12eb 0xf7c4bcc2410d1d 0xc7c1d1866d03aa 0x16bc281802b0602) (w 0x19fc34c85db0b62 0x140e28884810d22 0x140a4bdc1550309 0x19cc27084b30976))) (q (q (w 0xe9c4bb855f0902 0x17344aa87b912ca 0xe8a281c675009e 0x11e4475495587ea) (w 0x7524b2c3e311d7 0x1cac3ce497d8056 0x26061c687de92ff 0xc4a4c1c3ef0d31)) (q (w 0x2616101892b9256 0x19b24c3c2c105cd 0x2614163898986a6 0x3a4c5c203048a) (w 0xba4418898d858a 0x26460fc8244931f 0xf4a4c9c3770d85 0x25842d749958882)))) (q (q (q (w 0x122a4cbc5110cfe 0x265c1c289998a22 0x266e49b848a932f 0x17344cb899d8a22) (w 0x267e0e78986932f 0x7c4d0c3ff0745 0x269618f890c9347 0x8f24d3c65705a9)) (q (w 0x194c2d247258e4a 0x1d963b283da9353 0x9124bac3a712e9 0x1a724d5c36d06ce) (w 0xf324d6c4850caa 0x1a2c49149af871a 0x9f411282450412 0xbb249ec64f127a))) (q (q (w 0x24524d8c8a50cca 0x714007824508f6 0xac1d149158396 0xb8c12d81d49367) (w 0xac1d183fd0d72 0x88449249b58b5e 0xb8c12d81d6924b 0x75c46786b883af)) (q (w 0x75e1108481136a 0x19b24bbc22112ed 0x17f41f18689124a 0x19d41d381d712ee) (w 0xee42e686730966 0x251c3f941d78f72 0x234416b49258f82 0x26d601382e892ef))))))) (q (q (q (q (q (q (w 0x249636483a71249 0xba24dbc7b903ae 0xe344b949b984b6 0x26bc3f749bb8fde) (w 0x1fcc48a89bd8882 0x7e42e6804f074e 0x75e0eb86c9136e 0x7e43f986c91265)) (q (w 0x1b243f949158772 0x29e0538382936f 0x29a4dfc55f031a 0x2940c240a7832e) (w 0x19b41aa834f0316 0x1eac15382450d16 0x4d40298065046a 0x32606482cc814b))) (q (q (w 0x9124e0c08104cd 0x17fc282866d06aa 0x16c41f186ad0d42 0x26fc05246ad922e) (w 0x19e425b84bb0966 0x7f41dc85cd009e 0x26ba052c62903f2 0x1ab44de49178882)) (q (w 0x29c3d546ad874e 0x26fc2af813500ca 0x1ab425f804f0c52 0x7f41dc85cd009e) (w 0x5f405440a783f2 0x1eac1b5808302e2 0x15b4283818d031e 0xf8c220853f0ad2)))) (q (q (q (w 0x89c05383b90ab2 0x7e40eb80a5044a 0x7e449987b9122a 0x1fc0ba40a58772) (w 0x5f618f8986814f 0x1ab605289510f71 0x1e9e03480650f4d 0x16c248ac31f105d)) (q (w 0x95c35c49518bfe 0x13c49e83f70bf6 0x26ec3e545fb8c06 0xf8c12289130bf6) (w 0xc0433686890d16 0x26ea2fdc3a70ce2 0x1b243e5898b12a2 0xe9c26285fb0cea))) (q (q (w 0x80c1dc85cd0b9e 0xf8c48989ba8bf7 0x12cc33986c90f96 0x26ea301c3a708f2) (w 0x1f2c33686a10b62 0x19cc33c86c90602 0x12dc25d85fa9377 0x17341d386031376)) (q (w 0x26dc33a45fb8772 0xb7446786b48c07 0xf8c344866d065e 0x19c43f9864b0bee) (w 0x82413e83b90b9e 0x1ab42fd8603009e 0x17343dc81d7014a 0x75e4db8672814b))))) (q (q (q (q (w 0x75a052c6ad014a 0x29635680a50966 0x75e36d86d9000d 0x1fda16ec0690435) (w 0x23b2052c997014a 0x144442b45fb88ca 0x1ab607884b08c07 0x1fac23283a711d9)) (q (w 0x4ca052c0a50db3 0x17ec3f546db81ee 0x6cc2d987ee932f 0x1d141be49b78352) (w 0xf6c3b187a30e8b 0x26f60ab83e29377 0x80c3f484cf12a5 0x2943dc85cf03f2))) (q (q (w 0xdac35a49538ce6 0x253c3dc448d891a 0x253e2e7804f0946 0x9644dfc5390d71) (w 0x1232157c2af04ae 0x1074157893d0cc6 0x128c2af84e10782 0x254c33985cd009e)) (q (w 0xabe4a785cf0cea 0xabc0fe83a712ad 0xee449942af8f72 0x19cc4a9855f09c2) (w 0x123426787ea891b 0xbf2157c673055e 0x2943f4448d8566 0x24ce2a287ea814b)))) (q (q (q (w 0xff44a7c52307c5 0x253a4a9c49d0936 0xa424c85358a6a 0x13144a980bb001e) (w 0x13c1dc84cf08e6 0xaba499c53f1266 0xabe0fe87b9124a 0x1faa492c4410ad9)) (q (w 0x13c29c885108e6 0x29449983a71296 0x1faa428c7b9055e 0x133c499c7d7129a) (w 0x1ee41d382af10a2 0xee447142af814a 0x252e1d085b290a3 0x238e1dc84cf11c5))) (q (q (w 0xac007494f809e 0x255e25184e092a7 0x235a4e1c1b30435 0x235e23984cf009e) (w 0xf024a7c94f0149 0x54c0b749c5809e 0xe9c4a78932938f 0x20405649338f72)) (q (w 0x235e46b89c4929f 0x21c4e2c2ab0159 0xdfc0a98245001e 0x65c47b89c98306) (w 0x3c42b684430f56 0x10a420e84250266 0x1ee402783c100d2 0x24cc0fe87c10406)))))) (q (q (q (q (q (w 0x15142af82af0daa 0x110c2b648f78fd6 0x13c4e489429397 0x250e0c787ab031a) (w 0x55403f89c50489 0xc3c08d8187001e 0x10a420e84251286 0x6340c787ab11ae)) (q (w 0x13c2af86d511ee 0x80c05282af0f72 0x29402788e31266 0x198c4bc898a814b) (w 0x235e03489c2861f 0x238e23b82c90cd9 0x35c47bc1530199 0x250e23b82c91267))) (q (q (w 0x1f5c4c5c1fd0f81 0x29428187f69393 0x24fc1e040a5855e 0x140e19587ce855f) (w 0x29426e89cd8cf2 0x2bc0418458939f 0x140c05249d18152 0x27564cb87e893a7)) (q (w 0x29433c84d7074e 0x11fa4e7c9cf13a6 0x14f40b749d78196 0x157c345834d06ae) (w 0x276e26b867893b3 0x277e05289dd864a 0xe9c4ef85fb101d 0x278e23f866c93c3)))) (q (q (q (w 0x9124f2c1950149 0xc3433689d9010e 0xc9400c8021028a 0xc2c18688e893b3) (w 0x236c0ba86a30cda 0x27944ec804f06d6 0x10a42af800b08fe 0xf041f089e107ba)) (q (w 0x80c05289df009e 0x54c13b46a38b9a 0x109435188d5001e 0x277c02783c10852) (w 0xc9433a87e9014a 0x137433c46a3814a 0x29419286a313b3 0x245e48b87f28d47))) (q (q (w 0x244c4efc97d0b5d 0xe8c2d949e18bfa 0x19b4166800b03aa 0x27964f083e30d12) (w 0xe9c25e89170fde 0x824121823f059e 0x11e41f14917809e 0x13124f0c9e113ca)) (q (w 0x12fc0c449e58226 0x4dc141891713ca 0x82414282cf0486 0xcb433986c9009e) (w 0x1fa40ca84d70cf2 0x8241218673026e 0x135c33c832d009e 0x2942e683b9059e))))) (q (q (q (q (w 0x193a09bc6a3139e 0x11dc45549178d92 0x2bc0a0882d139f 0x20b6214841d0336) (w 0x1eac033829b0439 0x275426e89d9105a 0xf041d381db0fe6 0x13c107820904fa)) (q (w 0x83c104827d122e 0x20b602783c1083a 0x20b442f89d913a9 0x2942e783a70cde) (w 0x4de3fb81370d46 0x1a8e46d81950291 0x1a8a416c05307a5 0x177434c46a38226))) (q (q (w 0x54c18589e2922f 0xc3c0ca827711d2 0xf041f0830f8852 0x13c192867909ae) (w 0x1a44052855f0b9a 0x19b24eac1370902 0xd44064868f13ae 0x1faa1a8c8e90306)) (q (w 0x6540c449d789ae 0xcb410482850506 0x13c4eb867913cb 0x19b4064888893af) (w 0xa0c4eb84bd11c2 0xcb41048243050a 0x1a4402784d70cf2 0x10941e049e7859e)))) (q (q (q (w 0x13c4f389d713d3 0x25fe4bf861a93af 0x19e421284d70781 0x17ec4eb832513aa) (w 0x2942e6804f074e 0x109418745fb826e 0x19e426b83c107c2 0x1734027832513b2)) (q (w 0x4dc34880a50abe 0x10a40ca8350861f 0x19e426b83c107c2 0xb3c2af804f13b2) (w 0x1fa21a8c04f13ca 0x13c1e084d711a6 0xcb44ec48d3884a 0xc3c469835093ab))) (q (q (w 0x4dc34880a50b9a 0x11cc262430f8bf6 0x17ee166890086a3 0x3c41d385450961) (w 0x13c26e88510fd6 0x278a428c30f014a 0x61c16681570d1e 0xa1414181130212)) (q (w 0xcb409c82090486 0x4e61678691064a 0xd561ab83550cd9 0xd540c3834f1311) (w 0x444084847f0bf6 0x4ec1e083e10852 0x214409c867909ae 0x1a4405285cd009e)))))))) (q (q (q (q (q (q (q (w 0x4e618782cf026e 0x4e402784c113d1 0xd7c34d4139861e 0x2384336413b8bca) (w 0x6040c480c9097a 0x1dfa064c2430226 0xdd2187c3db10de 0xcac33c434b8696)) (q (w 0xa0c0ca80c8869f 0xc941968209050a 0x13c3518691009e 0x2942e684d7069e) (w 0x4e44e940c9826e 0x1fa406486d8826f 0x296052813713b2 0xc4a064c6150d81))) (q (q (w 0x137433941378222 0xd5e4d985b08273 0x26f21bac31f0ce9 0x212c0c481850852) (w 0x17361ff85b08983 0x8722fdc4df069d 0xe1425046a380d2 0x214620e85868db3)) (q (w 0x1272437c5db0b61 0xc9409b48d388e6 0xb5c32d85a6826f 0x274e26786789313) (w 0x170a4ebc3b909c1 0xf4a4f1c4af0cb2 0x24c05749e5888a 0x27a630686c093cf)))) (q (q (q (w 0x19d24f5c4d90ced 0x165c2ea49ed8d9e 0x27c62a984c293df 0x26d616089b502f9) (w 0x27ce23c854f0985 0x47c4fac47b098d 0xe3443a848893ef 0x27ee329869893f3)) (q (w 0x24dc24449fd8b4a 0xb0c0ec82e693ff 0x13c18a4a018482 0x109c3124a03809a) (w 0x281e12e8174940b 0x282630b86191131 0x174a505c6590b8d 0x7942e44a0d8b2e))) (q (q (w 0x532508c60d141f 0x18342e24a138086 0x18342e14a158b26 0x28663068632942f) (w 0x163250dc5550b19 0x1a6a50ec44b0aa6 0xe9c2ec4a1f8bba 0x16aa511c60b1443)) (q (w 0x6c0a44a258bba 0x1b3c33d4a27829a 0x28ae06e82ee9453 0x19c516c44507a9) (w 0x28c6049828e945f 0x28ce0ed83a70ba9 0x1a7251ac2030621 0x282c2574a378cfe))))) (q (q (q (q (w 0x28ee0aa83589473 0x16a251ec4cd06a1 0x5540b74a3f870a 0x290e2f886b29483) (w 0x2916400860d0ffd 0x22c2523c3ad095d 0x1142ea48b184fe 0x292e072849c9493)) (q (w 0xf52526c66905cd 0x19a41754a4f870a 0x292e2398a4a94a3 0xf52373c6e7000d) (w 0x81c18a4a5380ce 0x295e049818894ab 0xc5252cc1d305d5 0x296e160882f0506))) (q (q (w 0x18d252ec68b048a 0x171252fc4450c1a 0x26e41754a618b26 0x298e1bb83169373) (w 0x69c3d54a6583b6 0x29a61a6866c94cf 0x622535c3ad0fe1 0x29b61c08317050a)) (q (w 0x5d2537c4570161 0x164c2e34a718046 0x1ada53ac3ad14e7 0x247a53bc5db0cfa) (w 0xeb41e8491f94b6 0x18341d685c894f3 0x10c02380a894f7 0x29fe025831094fb)))) (q (q (q (w 0x1742540c52b0935 0xa6c3f94a838b2e 0x4440a44a858f56 0x2a2633085b4950f) (w 0x9740ec4a8b8d62 0x13445254a8d8046 0x26d618f89b49497 0x1302436c66f10d9)) (q (w 0x152c20a44c18332 0x2a3e00488da882b 0x1a372c6e5000d 0x1b8c00346dd8dba) (w 0x1b8e390823c800f 0x8f2390c7230479 0x1ce415f423d8e4e 0x1c8e3b083da857f))) (q (q (w 0xf6a393c76307b5 0x1da41ed47398ece 0xf6e3b583da8ec3 0x11c23b1c77308e1) (w 0x1dc423847678eea 0x1da63c3859488e3 0x16523b5c78b0b29 0x1e142ca47718f12)) (q (w 0x1d0e3d087428b2b 0x1c52378c7a10de1 0x1e843ab47158f42 0x1b8e3d086e28eaf) (w 0x11c2391c7a10e45 0x1e842ca44718f42 0x1c363d1870c8b2b 0x1e3a39ec7a30e79)))))) (q (q (q (q (q (w 0x1e8c36e47738f46 0x1c863d187208dbb 0x1c3a393c7a30e4d 0x1e7c38c470f8f3e) (w 0x1d463cf87508e33 0x1d8a3adc79f0eb5 0x1e7c3b447638f3e 0x1cce3cc87328ed3)) (q (w 0x8f2003c799000d 0x1e6439c423d8f32 0x1c1e3c187068e73 0x1d723a9c7830ea5) (w 0x1e0c3c0475d8f06 0x1b963c186e48eeb 0x1d2a3b0c7830ec1 0x1d34389474b8e9a))) (q (q (w 0x1bf63a686fc8e27 0x1d0238fc74d0e3d 0x1d3437647418e9a 0x1c263a687088ddb) (w 0xc5a39bc74d0e6d 0xf7c424474d930a 0x1e0e0d989888f03 0x1e160d988a305a5)) (q (w 0x1e1e15b82b50dc1 0x1e2616d82d50362 0x1ad23c5c1fd0ba9 0x198c3c7c60504c6) (w 0x214c24d84a107fe 0x22623cfc52b0f33 0x169c2d4824d07de 0x11b41d786de8f43)))) (q (q (q (w 0xbaa3d1c4ad0962 0x1e3c3584849838e 0x214e22585848f1f 0xb4a4c2c477001d) (w 0xe1424f49898366 0x287c32b89889523 0x2a5630586c29527 0x2a5e330867d0bb2)) (q (w 0x2a6613f82890151 0xb0c54dc02705cd 0x2a340ba4a019402 0x27ee4fd85a6953b) (w 0x2a7e234846711f1 0x1812550c44107a9 0x234416a4aa384be 0x2a964d3869c91a3))) (q (q (w 0x1b82553c4cf0ced 0x762554c1e103ce 0xb9c174802704be 0x2aae35c86b50cca) (w 0x28061618a0105d1 0x2a3410f80530161 0x1b7a556c20f0352 0x2041224aaf81e6)) (q (w 0x18340f285c49563 0x150c4624ab38b26 0x10dc21f83da956b 0x2ae633286b6956f) (w 0x131a55dc5df0c61 0x3cc47c4abd8cc6 0x156423c890e957f 0x474066490f8d12))))) (q (q (q (q (w 0x54c1628ac188f6 0x58453e4ac381aa 0x41c00386f6958b 0x1d843c885ee800f) (w 0x2b1e54f84848def 0xbea564c0f3025d 0x2b360798acb8576 0x15aa567c5090909)) (q (w 0x22fa568c5090a86 0x168432f4ad38a0e 0x2b5e32e82fa95ab 0x197a56cc60b0c69) (w 0x2a7c244459d8b3a 0x2b7634586b495b7 0x146a56fc0950159 0x13a4570c7230eee))) (q (q (w 0x2b960cb87aa95c7 0xffc176802b0749 0x1ad435c849f0cca 0x1b5c239853901d6) (w 0x171a573c6290abe 0x1a410f4ae983ca 0x2bb6075849a95d7 0x3b424d4aef8a72)) (q (w 0x285e2c98a1695e3 0x87c579c5a30c6d 0x2bd6034844107aa 0xbe253bca770d81) (w 0xe341ea4af78cae 0x78c17e4af980d2 0x2bf6343837c95f7 0x2bfe04780810151)))) (q (q (q (w 0x1fba580c43f0add 0x1fa4581c44115f2 0x2abe07b8aae960b 0x18c2583c0690269) (w 0x2b9c3f54b098c1a 0xeda573c371160a 0x14444974b0583c6 0x2c362ee85a49617)) (q (w 0x2c2a587c67f143d 0x1fbc3f48b0b8bba 0x1cec1b04b118fee 0x2c561a08b138dc6) (w 0x1a62588cae71621 0xf5258ac69f162a 0x127c1c285ab042e 0x2c5e2ee847301d6))) (q (q (w 0x2c6620080250749 0x2c6e0758175093e 0x2c542838567162d 0xb3c14a82990bba) (w 0x2b9c3f78b070fee 0x1a0c34e4ae79622 0x2b9c57a87ee9623 0xbb43358b1a95cf)) (q (w 0x1faa546c175151a 0x17744974ae795ce 0x9b413786c295eb 0x9b413786c6962b) (w 0xbb41608334962f 0xe410d4b1d85de 0x1cba58fc0550266 0x1dce14f85ed0ee6))))))) (q (q (q (q (q (q (w 0x2472590c24d07d6 0x2c5c5908b23871a 0x2c9657c8565031e 0x17b6391878d0bd9) (w 0x2572593c24d07d6 0x15ac2068b2708ce 0x2b9c5928b230ade 0x14e41b88b1a964b)) (q (w 0x2c9e0c687e908e6 0x2c52594c24d0bd9 0x2bde136826b15ee 0x194c2c9861b0d81) (w 0xa7c11c82490f42 0x1e86393872f0f2a 0xa7c595c6e30e59 0x2c9459387f6965b))) (q (q (w 0x1db6391876c964b 0x2c9e15c837905f1 0xbf2518c3811461 0x2c1a597c133042a) (w 0x1cdc1ed4b25964a 0x2c5412585e7053e 0x28dc2a185470d32 0x9ac17f4b318cfe)) (q (w 0x63c5984b3384da 0x2b9c2218b30966b 0x92c34f4b318ade 0xe4c48e4b378bd2) (w 0xf9c4fe43938bce 0x2cd459849fd8bce 0x2cb2598cb2515ce 0x28dc4198b170676)))) (q (q (q (w 0x2cdc598856b031e 0x171a592cae7164a 0x17409a4b318076 0x2cde2c985a6966b) (w 0x169a598c0391661 0x2ccc10b865b1642 0x1692599c133165e 0x7cc16e4b398b26)) (q (w 0x1fdc48182ec9677 0x2cf610b81349207 0x16aa59fc3f10bd9 0x1b0a5a0c3ed07e2) (w 0xa7c30d823906fa 0x1d1c39b879b162a 0x1ce41ed87610ca6 0x2d045948b370b4e))) (q (q (w 0x151c2748563167a 0x2d1603181349687 0x29f25a1c5631686 0x39c00782011562) (w 0x1eac1b88ac3163a 0x4c407883190fee 0xce434386c506ee 0x6a41248217165a)) (q (w 0xb04148820f0256 0x9343b94a7d962e 0x2ac609283188ee7 0x1b141bb896b0582) (w 0x2d043b985a70ca6 0x2b9c0c6818f14fa 0x1c7c59d496b962e 0x1b04207861b0f3a))))) (q (q (q (q (w 0x2c7c59b85a70ca6 0x15b458b8b21167a 0x1f5c5a1896b168a 0x1b724b5cae7164a) (w 0x1cbc53ec0f701e6 0x85c0da829f0266 0x2afc5974b3b8492 0x2ca42d3865b166a)) (q (w 0x1f255fcb1f1682 0x1bac04680a307e6 0x3cc36e81d70dde 0x6d459d813301ee) (w 0x151c55f8249042e 0x2362b1856109d2 0x1cbc53e82170261 0x85e12481b5053e))) (q (q (w 0x1e6c3ae83b707a5 0x104c1e943f38c36 0xbf410a81e307e6 0x4b417b821a87e7) (w 0x194c36286c107e6 0x1dcc59b85a70cb6 0x63c2b382171682 0x103c30d421795ee)) (q (w 0x2cd436f86c10f2e 0x169c58f80f30ca6 0x2c8459d8b33166e 0x85c2b6844315ee) (w 0x2b9c4b58af7011a 0x1a1c362408d964a 0xfce239849e842f 0x2512375c5db0d61)))) (q (q (q (w 0x158c36087a10826 0x142c289818f0ace 0x1b02377c67f162a 0x1dce2a3856d081e) (w 0x1e862f4824b0d35 0x1c8c3968b45053d 0x142c28986ef0ee6 0x1bbe33f87a1162a)) (q (w 0x1cb623980eb1521 0x167e349859f0cbd 0xf4a4b5c9a90d35 0x24243d04a7d8866) (w 0x1bbc04647a18bd2 0xc62046cae7164a 0x2343f746ef8406 0x6d402e821e811b))) (q (q (w 0x2afe10982fc9213 0x3ac58e81a9043d 0x83c3fb87e906e2 0x1a439683d4963f) (w 0x3ac24f472d8fd2 0x141c3964b2188e6 0x2c72396cb070ace 0xddc3624a9d953a)) (q (w 0x159c57c872c964b 0xd6c51b472d960e 0xf9c1f5891c9653 0x3ac5948a9c965f) (w 0x83c09587e9163e 0x186a58fc18d00d2 0x2c7c58347978f2e 0x23e258fc08d0e5a)))))) (q (q (q (q (q (w 0x11a45978433007a 0x121457c83d108ce 0x2ca61c68069043a 0x2ca2599c5470d89) (w 0x2c7c034821f036a 0x1b0a58fc72d011a 0x22c45564b3b8d0e 0xd6c0c48b1d06fe)) (q (w 0x28dc2ad8095089e 0x149429b87f707c6 0x494107853901d6 0x2ca659487e8967b) (w 0x1fcc0c6812b167a 0x2cf6484818f0f56 0x9545a1c2a50489 0xd6c5008b1d155a))) (q (q (w 0x1fdc1f18a37089e 0x14e407585250a6e 0x2cf419a8b29041e 0x234107812b1212) (w 0x1fcc0c68b1f0e5a 0x2c1c0c787ab15ce 0x25422780ac811b 0x242630589928e5b)) (q (w 0x113c30e83b9085d 0xc62217c55b012a 0x1fba500c0f103b6 0x1e442f5408d811a) (w 0x2b9e1298aad8ec2 0x174a58ec68b1475 0x1faa58fc61f0406 0xde41b0408d811a)))) (q (q (q (w 0x2cf623384849653 0x1ada5a3c37f0489 0x164c2d44b498d16 0x2d3634483e29697) (w 0x1b025a7c4630909 0xe9c2644b518c16 0x1744143824496a7 0x17e4330868b0baa)) (q (w 0xe925aac6b90d6a 0x2d5e24d849d07fa 0x175a5acc00b01b2 0xe141e84b5b8c3e) (w 0x2d7e43a848496bb 0x2d862a385430ec1 0x2d8e2a385430ec9 0x132a567c467159d))) (q (q (w 0x133c24d4b658cce 0xdc44594b6788e6 0x14442b54b698d92 0x15642ad83e296d7) (w 0x2dbe4d582e896db 0x132a5b8c5dd0c6d 0x2dd60788b73874e 0x2dde26586670ba9)) (q (w 0x7c04a841d0155 0xe941f184c300fe 0x2d9c1fe852516da 0x11cc26780eb093a) (w 0x1a42b283d496f3 0x1d0459486c496f7 0x12142f4846707b6 0x24764d6891d0866))))) (q (q (q (q (w 0x1b244ccc9990fed 0x26b455087f2935b 0x1a45bc87e9126e 0x2340c7818d0f56) (w 0x2de43d549ad960e 0x2472594c18f031a 0x19fc5bd85690726 0x2be248ec38d0a22)) (q (w 0xec45634b798ace 0x2de457c89730872 0x10bc3f88b4b036a 0x243c5b483e30812) (w 0x1eac167891d0fee 0x1fda217c38d031e 0x26ac28385111556 0xc7c0928a5b12b6))) (q (q (w 0x2be248ec7ef041e 0x1f5c21787f30882 0x2ca43f787e9123a 0x2360468b07135a) (w 0x822217c6810d31 0x24762ea85d1050e 0xba24d6c37105d9 0x13e43474a9b9536)) (q (w 0x2ca623d800e958f 0x2b25bcc08302e9 0x2df61528b7b8126 0x2dba51ac3811469) (w 0x2343f54b6f81d6 0x2dfe04780a8811b 0x15b25c0c4210c49 0x2e0e21983cd0822)))) (q (q (q (w 0x2e161c485e70b49 0x170a5c3c3ff0749 0x3a5c4c40f0816 0x2bc058808f00fe) (w 0x1b4039800e9717 0x2e3e0b280ac971b 0x122a5c8c1f50621 0x14741f14b93872e)) (q (w 0x63c4e54b958a52 0x2e5e07883169397 0x26a5ccc0dd05d1 0x26e0c281830512) (w 0x15da5cdc6cb0ced 0x1b3435845738ae6 0x2e7626f8b9a8aef 0x1ac25cfc52b0941))) (q (q (w 0x44c43f4ba18be2 0x10c5244ba389aa 0x2e962f985b69493 0x2e9e18a80430295) (w 0x13125d4c5db0b49 0x1c40a74bab8232 0x46446384c6975b 0x131421283c2975f)) (q (w 0x170a5d9c4c71763 0x53a307c60f0756 0x7625dac1490082 0x1ada5dbc2eb1372) (w 0x11d424f4bb98bfe 0x282e50588289777 0xddc078831703b6 0xeb44198bbd907e))))))))) (q (q (q (q (q (q (q (q (w 0x17d40e785b0977f 0x174405285d29783 0x2f162cb85b09787 0x2f1e06d80710289) (w 0x3a5e4c5970b5d 0x2f3608d8bcb8242 0x27ba5e7c473098d 0x29fc48a4bd1840e)) (q (w 0x1b2433a4a7f8582 0x2f560ed831697a7 0x1b025ebc5971785 0x9442f64bd98c26) (w 0x3d407c86e697b7 0x1d941ed87a317bb 0x105620a841a97bf 0x1d9220dc6130752))) (q (q (w 0xe1424c4be18e1e 0x2f961c685a897c7 0x133444f4be78b26 0x2fae0328a2c97d3) (w 0x27925f6c52b0d71 0xdb44cf49e580ca 0x2fbe0738a58933f 0x12225f8c127179d)) (q (w 0x39c4904bf391ce 0x13a427784869243 0x2fde07d84ae97eb 0x126a5fcc5970cd9) (w 0x23925fdc4990052 0xb144a94bfd80ea 0x2ffe24f82ef05d2 0x161a435c4db10d5)))) (q (q (q (w 0x2640c44c01834a 0xc9c0e482ee9807 0x301e29f8832980b 0xf42428c55310a1) (w 0x108c0c44c0980a6 0x303612f81d49817 0x300a607c5ad093d 0x640a34c038aae)) (q (w 0x131a608c0db02ea 0x1312609c4c5084a 0x6340ba4c15899e 0x21fe269887e982f) (w 0x306624d83fd0939 0x131260dc5290941 0x306260ec4c3009a 0xeec2644c1f81be))) (q (q (w 0x133c60e4c218246 0x10ac3124c2388e6 0x30962ea85d1040a 0x19ca613c1230995) (w 0x30ae2698c298d9e 0x12c26984c9184a 0x16c2616c3bf0baa 0x6642c44c2f8be2)) (q (w 0x30ce17185b09863 0x30d62f885f70749 0xbea61bc0650265 0xeec2654c398cae) (w 0x30f606f88aa9877 0x1ad261fc47309a2 0x198c60e4c418cc6 0x3116296849a9887))))) (q (q (q (q (w 0x126a623c60d110d 0x9943034c4988ee 0x31362cb85b29897 0xfe424c86630d61) (w 0x6642c34c4f87ea 0x314e131860698a3 0x307262ac5210a09 0xa41774c5788f2)) (q (w 0x16c448983a30d5e 0xca40e489d30b66 0x316e06f8b6698b3 0x2c262ec49705d5) (w 0x225262fc4550106 0x18843254c6186e2 0x31961e184c298c7 0x227e07284d1113d))) (q (q (w 0x1312633c3250cf1 0x7f41184c6988f2 0x2e9e08a8ba698d7 0x2252636c1a30291) (w 0x13c1e14c6f8d9a 0x31ce295849898e3 0xbaa63ac1fd0629 0xa40a54c7781ca)) (q (w 0x1145d74c79803e 0xc944ec4baf8086 0x31f628386b698f7 0x31fe0e480d105d5) (w 0x752640c71903e5 0xc6c1744c8384ba 0xc6c0e4890c990b 0x125e24b85b2990f)))) (q (q (q (w 0x32263eb80fb10f5 0x2ca2645c84d05f9 0x2ca626484c5077e 0x1892646c0db001d) (w 0xb0c1734c8f8502 0xa8c3254c918392 0x324e35c836b0c3e 0x32560fc82a30465)) (q (w 0x325e1f884e907b5 0x32661bc837b1131 0x25f264dc4d90ce5 0x16c44bec5af04b6) (w 0x17c444a86b10cc2 0x9d40f74c9d8d92 0x1e2a64fc5c30b8e 0xfb41e64ca18b2e))) (q (q (w 0x328e2f1843b0d32 0xb0418f80eb05d5 0x9141b58b48994b 0x3ec42682fa994f) (w 0x32ae1a382449953 0x32b635a86b104c6 0x229a3c3c78705a9 0xd7c34e4caf821e)) (q (w 0x46426a84c89963 0x3fc57d81bc9967 0x1ca439286e50e1e 0xbf401e84ae996b) (w 0x11945234cb781fe 0x2efe2a28bbe9973 0x212265dc507146d 0x49c44d484981da)))))) (q (q (q (q (q (w 0x22ee18d88ba9137 0x283251fca3f093d 0x22042564a0d8406 0x32f6295889e9103) (w 0xe8a65fc66b05d5 0x73c4a84cc183a6 0x33161ad86b69987 0x172e33685cb0995)) (q (w 0x27a2663c3ef0799 0x1b02664c67f0a8a 0x1a6a665c67f0a8a 0x17cc1d14ccd8bd6) (w 0x2d6e0fc8b5a999f 0x174c668c4270781 0x454037814499a7 0x335e26f867a99ab))) (q (q (w 0x22fa66cc3230cf1 0x9943024cdb86b6 0x143c5804cdd880a 0x337e2a285689603) (w 0x2e72670c4e119b1 0x124c5e44ce3864a 0x339e331849e99cb 0x1dc674c2a113cd)) (q (w 0x33b620f858e99d7 0x146a677c6850cbd 0x1954476451b87d2 0x28ea678c7730816) (w 0x288c4404cf3858e 0xc4407886690962 0x2a92511c545062e 0xd6c5694cf58a22)))) (q (q (q (w 0x16bc29d89b295a7 0x290c33086b90b62 0x17dc228865099ef 0x11cc2668a8099f3) (w 0x24060ab890099f7 0x29fa625c4051895 0x11cc60a4a7f863e 0x313e1fb8c4e982b)) (q (w 0x335263fc32718fd 0x148c3c04cd58642 0xe4e28a83928a47 0x2e2a3c0c2490f41) (w 0x152c20d47a1832e 0x1e4004807a8837 0x11841ee845e80f3 0x117e1628c7e80f7))) (q (q (w 0x2cba230c47716b1 0xfa44fe4b2f87d2 0x106e21a841a93fb 0x222a4fac0bb13e9) (w 0x10040b84b598366 0x143c1ed4b8b87fa 0x164c0ac4c7f8a12 0x31862998c6099fb)) (q (w 0x1ae44d88663181d 0xdc429c8c0f8d6a 0xac5c34cff81d6 0x26c435c8663093e) (w 0x14e40758371114a 0x1e9603487a49a03 0x24d2681c1250fad 0x24d63c2895d15a6))))) (q (q (q (q (w 0x1ae4569ccdd02e9 0x34163b5865e99bb 0xeb407e82f30dce 0x12ac2568833075e) (w 0x1214232838d071e 0x6e416b4d0788ca 0x342e19186749a13 0x2292686c0fb1069)) (q (w 0x2ce2687c6890a4e 0x1fbc49b86b90bb6 0x10741de893c9a23 0x34443f88b550ba6) (w 0x2f4c31086c9112a 0x34042fc82450fd2 0x1ae433086630d16 0xdc436488a5112a))) (q (q (w 0x24f62f88cf6914b 0xca43e08371011a 0x14e45e9832b0f72 0xf8c45285330fda) (w 0x2d563648d0f16d2 0x19b249ec6c91279 0x151468645998b32 0x1ee418f87d716aa)) (q (w 0x14e43f48bd30656 0xf8c45285330fda 0x22963648d0f16d2 0x2d562a280fb107d) (w 0xf4a5b4c46512b9 0xff44d94cf78862 0x12ba689c5b11a23 0x34561d6846d01ea)))) (q (q (q (w 0x345e19d833d05f1 0x9bc13689190b89 0x34661d685c29233 0x118c5484d1b8b26) (w 0x4c2548c4ab079a 0xa045c04d1d81f6 0x17e41b786b89a3f 0x348e32c84869a43)) (q (w 0x16925ccc3271731 0x349632c83890bbe 0x349e07e82bb05f9 0x34a628a89830909) (w 0x2eb2695c249037d 0x33b42c44bad81c2 0x34b629986b699db 0x34be22885310b15))) (q (q (w 0x34c627584ef0ad1 0x34ce13582750c69 0x31ca5ecc65517b1 0x93437b4d35899a) (w 0x1d9a69bc6310c6a 0xb04642476789de 0xa241308caa990b 0x61413b816d02de)) (q (w 0xbe401c810284c3 0x114264410385f6 0x47459442898082 0x1b02655c00b0aaa) (w 0x60a69cc6850a92 0x30e43614d3b833e 0xe561ca84889a7b 0x34fe2a4854b1131))))))) (q (q (q (q (q (q (w 0xf8a6a0c2b505a9 0x15aa6a1c453089a 0x19ca6a2c56d07d2 0x10cc44c4d478d92) (w 0x352e3648d0a9a93 0x1c76372871d03e1 0x146e28d87390ef5 0x174a6a6c8450629)) (q (w 0x19326a7c59703fa 0x7d41224d518c4e 0x354e332868b062a 0x355612f82550c99) (w 0x355e0de86e50e21 0x18d25cdc4d31735 0xea41e64d598882 0x196c2e24d5b8866))) (q (q (w 0xdec48d4d5d85fa 0x47c2624d5f83d6 0x6cc16b4d6188f6 0x8cc00e822c9ac7) (w 0x359e33286b09acb 0x35a6132826302e9 0x296a6b5c9910bad 0xa240a34d6d863a)) (q (w 0x4641a84d6f822e 0x1c8c3bb85169ae3 0x2ca41e184c89ae7 0x1b0420686309aeb) (w 0xe342444d778c26 0x152c1d484aa9af3 0x40636e81009af7 0x17526bec31b130d)))) (q (q (q (w 0x29626bfc1ff077e 0x161a6c0c0e1063a 0x23e26c1c40307f2 0xc6c4244d85870e) (w 0x3626076849e9b0f 0x28826c5c1b31071 0x3ec17d4d8d83b6 0x15144194d8f8566)) (q (w 0x364e02283c09b23 0x36562e9804f0ba1 0x1762613c3bf184d 0x46418a4d978782) (w 0x366e2de82f89b33 0x341e33f85451a0d 0x36760a680bb029d 0x31926cfc1e51235))) (q (q (w 0x1722632cc2308e6 0x179444c4da196a6 0x36960f2821c9b47 0x53a6d3c1e514e9) (w 0xe9c2eb4da981c6 0x36b607d8c8a9b57 0x36be18c83a70d59 0xa41d14db18bb2)) (q (w 0x36d62ee86329b67 0x36de17e865d17ed 0x197a4efc9df0b61 0x36c0a24db988da) (w 0x36f607e84ac9b77 0x532509c04b1425 0x4042574dbf8232 0x370e296858a9b83))))) (q (q (q (q (w 0x2fda6e2c8c905f1 0xf026e3c0fb15ae 0x11cc69a4dc989a6 0x14ac2398bfa9a6b) (w 0x373646384c49b97 0x373e38b824f0e41 0x183442386531a31 0xc8408883169ba3)) (q (w 0x375616083109ba7 0x169a6ebc0f1148d 0x20a26ecc24f04a6 0xadc5544ddb9076) (w 0xe3467e4aa9856a 0x282e1d68a0a9bbb 0x28e61da80ff1471 0x20ea6efc70f0e49))) (q (q (w 0x132a531c0f114c6 0x2e5a6f0c125118e 0x11942444b9786ee 0x24926f2c38d1bc7) (w 0x142c5044de78a8a 0x37ae0d482da9bd3 0x29ea6f6c3ad142d 0x289c5944a7b83ca)) (q (w 0xf0a6f7c19d0226 0x14444ad4df18092 0x37d615a82d29be7 0x2cb26fbc75b076d) (w 0x185c3604b27964e 0xe344684df98a8e 0x155426685869bf7 0x143459e4dfd8a5a)))) (q (q (q (w 0x12aa6ffc38d167b 0x38061d6846b0a92 0x1a701c6e30f19 0x1db42244e05856e) (w 0xb2408d89328edb 0xe5c2d4493388ee 0xed45394e07836a 0xfb42b74a7383ce)) (q (w 0x4ba704c43907aa 0x1c1c0c94e0b955e 0xf6c38481929c1b 0x38461ae8d409c1f) (w 0x18d216ec1e505b9 0x1a41ea4e138c26 0x385e22085689c2b 0x1b7a70cc2710439))) (q (q (w 0x226270dc72503c6 0x1a6270ec6850d0e 0x1a6a70fc68109d2 0x2264710c68306ba) (w 0x38961ad86b89c47 0x2262713c31b105d 0x1341e04e298496 0x38b633f89e89c57)) (q (w 0x38be31a824d0c61 0x1ce639c877b0a31 0xe241e6477b8a96 0x38ce1f687389c63) (w 0x36da71ac50f0add 0x38de07d80350066 0x35ca71cc7210e2d 0xfa43184e3b8bc6)))))) (q (q (q (q (q (w 0x38fe2f186991c7b 0x34a271cce3903e1 0xe3c3734d2988ca 0x390e00583a29c83) (w 0xbfa722c4451a65 0x194c2e24e4783b6 0x392e30689e91c93 0x3936371873b06c9)) (q (w 0x36ea727c1e51415 0x3fc36f4dbb80ea 0x28e60f68a389ca3 0x394e13882790b89) (w 0x1b8a72ac01f0745 0x395e1b2873b06f6 0x21d272cc2530c6d 0x3e40984875871a))) (q (q (w 0xed42574e5b80aa 0x197a72ecbdd0dce 0x104c43e4e5f89da 0x398e2a584ab1cc3) (w 0x3982066c0d50199 0x2c5c70c4e618822 0x87c13581f29ccb 0x14c41f14e678436)) (q (w 0x18c10f4e698a42 0x1b9c02a813080c7 0xf410d405597ba 0x1a4469c87389cd7) (w 0x6fc11c82be9cdb 0x1c442768e670cbe 0x1a41d48bdf0e2e 0x2f7436e86e50ed6)))) (q (q (q (w 0x12ac07c80f501f6 0x19f436042bf87da 0x1b346304e6f8d6e 0x1e343418ccc98c3) (w 0x333628687231132 0xafa738c6830d35 0x121c24483ad071e 0x20d423284ab059e)) (q (w 0x1fcc71e8e6c9ce7 0x31fc73785db0be2 0x11944144e3d8a0e 0x87411b81f29cdb) (w 0x6fe7338d2b037e 0xafa11bcde51ce5 0x399a15fc4ab075a 0xf6a739c3db0e3e))) (q (q (w 0x12a45ee8945081a 0x158c348877a9ceb 0x2cec2de865e8ef7 0x333469f833b067a) (w 0x1c240c9829b052e 0x1fdc2a5867f07b6 0x1dec135856308ca 0x5400b821f0436)) (q (w 0x2fd41f68e75166a 0x11942438de50912 0x152c3934297846e 0x3ec14b8e670e2e) (w 0xfb473a8015002e 0x8dc5fa8e5b090e 0x4c211bc4650912 0x8de11b829780d2))))) (q (q (q (q (w 0x1b9438b8711037d 0x34ac10e477b8dba 0xf1c0984ccd8436 0x34ae2328489095e) (w 0xb6a11bc2370f81 0x9d410e4e778d2e 0x64c1b582931c7a 0x1ca413487ef0fee)) (q (w 0x1464276865f056a 0x4d438080550efa 0x6ac37287710752 0x1b7438b83ad1cce) (w 0x12ac07c80f5078e 0x121c15f80fb07da 0x15623288350912 0xea402a850d17bd))) (q (q (w 0x12241f684ab1bca 0x2c9202ac465090e 0x1f5c16b83170cae 0x5c10d81db0f9e) (w 0x11942448055002a 0xcdc41a80fb01e2 0x156337812b046e 0xafe43e84131131)) (q (w 0xfb45fa8e751a55 0x15423284870912 0x19fc69483da8efb 0x1f3a71ec5490a96) (w 0x170c7334e75846e 0x226439084170e2e 0x39e610d821f04d6 0xb6c15a824b1a7d)))) (q (q (q (w 0x87c1358e7505ae 0x12241f680170436 0x1543be805d090e 0xea41ed405588ca) (w 0x9ac726477d97ba 0x86c10f82b50496 0x1df400b82d705b6 0x14242878511078e)) (q (w 0x12ac3e784870912 0x1542a28465106a 0x8de3e08055846e 0x21f44198279057d) (w 0x1df6286835f057f 0x26ee20982791375 0x6fa73ac2b90e51 0x1c8c3b2870b0e32))) (q (q (w 0x37418e88b89cf7 0x197c17a8ccc9173 0x1c2c38f81be9cfb 0x39ea0dfc5950ed6) (w 0x2d40df865f09da 0x13b473e40b58ef6 0x23e20dfc76b0e22 0x2d2276c38f0752)) (q (w 0xfb4232838f0752 0x12ac73683c70076 0x6fa05ac83508ca 0xe3c27686e70dca) (w 0x3f41d683c708ca 0x12ac05a83ed0076 0x121c244883508ca 0x1f5a05acde508ca)))))))) (q (q (q (q (q (q (q (w 0x22620dfc7f71172 0x1c923bdc3b303c2 0xd0432f48b99902 0x392c53288a89903) (w 0x39ee0df87b894cb 0x175273ec6e718fd 0x2c941894e7f840e 0x10c41ea4e818cfa)) (q (w 0x399a741c7ed0b16 0x104c3184e858e2e 0x8dc3dc4e878816 0x6ac12582da9d13) (w 0x3a3634283da9d17 0x3a3e36386c50826 0x402748c24d043d 0x20d423284ab0076))) (q (q (w 0x248c0af847e8203 0x80c122868b06b2 0x182c2ec83050602 0x176c2ff83c50c62) (w 0xe141d385970b6a 0x2d1e1c08b4682bf 0x16d42ff8e938e9a 0xeb43f8859702be)) (q (w 0x1f5c3f78c6f0fe6 0x6cc1ad83850946 0xadc16b82d50352 0x3c424081010166) (w 0x122428388350956 0x23120afc465090e 0x6ac42184ed06f2 0xacc07e888b0366)))) (q (q (q (w 0xfb441a84ab0076 0x231623284870912 0x57e462815f0fd9 0x1c6474ac9e91ccd) (w 0x9ac63787250fe6 0x195c15a835b0496 0x87c10d87ed0fde 0x5444582d705b6)) (q (w 0x141c0af81b1072e 0x12ac01d84870912 0x8dc05a883508ca 0x222c0d888c482bf) (w 0x24d61c68934918b 0x210a74bc379042d 0x210e0d982b30356 0x1fdc286835d057d))) (q (q (w 0x6ac08082b705aa 0x12241f684ab0362 0x1fda15fc465090e 0xb5c16d82b50efa) (w 0x12241f684ab057e 0xd9215fc465090e 0x1cec73385c110fa 0x3a2c39286e30e32)) (q (w 0x86c10f82b504d6 0x6c400a82d705b6 0x122441a84ab0076 0x23c028477d88ca) (w 0x2d446282be80a3 0x1f3a0afc23702be 0x1c6473342bf9cf6 0x1dee10d87250ef6))))) (q (q (q (q (w 0x39ee343833b0d89 0x144463f874106c9 0xadc16a83a91cf6 0x12ac0d881ab0202) (w 0x402745c465090e 0x3a2c16b82b70efa 0x57c11b80b5118a 0x1ddc1d48722816b)) (q (w 0x1dc2080c3ed0a32 0xea41d6815f8ec2 0x40434a877d8cbe 0x1dc432f410187da) (w 0xa6414a8724918b 0x145428687649d17 0x3a6e29987ec9d33 0x7ca6fac35d1be9))) (q (q (w 0xea41d683db0e3e 0x3a760d8888a83e7 0x2a2a481c9030f9d 0x17c444a835b1bd6) (w 0xe1c1d784ec9517 0x39ae01a8e6a9bd7 0x12bc01c80310435 0x1b343f64e6b9cd6)) (q (w 0x3a861f786369d3f 0x16d4641c0231905 0x2adc75083da9d47 0x121c7198488956f) (w 0x15142a4854b08ca 0x1ac0074ea1816a 0x3a9e15b86e69d4b 0x1e0c16b8397192e)))) (q (q (q (w 0x3aa60d984870912 0xe5c15b84111b81 0x119424482d71d52 0x3aa60d98e6b0366) (w 0xbec0f286bd1a09 0x13b46e04d0585fa 0x1722276c465056e 0x22643b481e11412)) (q (w 0x84c1e94dc18eca 0x3702755c76b0b92 0x1a54080865f0a96 0xb5c16a81ab06ba) (w 0x121c28a851109da 0x13b6232848917ea 0x87414a82930891 0x1643b781df07a6))) (q (q (w 0x77e3938899075e 0x39ac0d582b50a96 0x103401883d28527 0x4040ef8449895e) (w 0x6ac14982d506ba 0x145428884ed1cd6 0x11942448bf5090e 0x9ac3bd8e7883bf)) (q (w 0x87c32d82b506be 0x5416b82db0436 0x14540ef80010362 0x1194243848917ea) (w 0x3aa475080b5046e 0x77e05a823708ca 0x103420b86e71d55 0x197c2578dc101fa)))))) (q (q (q (q (q (w 0x6ac1ae86950202 0x2fd416a85110a2a 0x3a7424384891116 0x2d423282b3196e) (w 0x77c5ac81df1d42 0x1aec30688c48203 0xa4e3a9871083bf 0x12ba224c4110891)) (q (w 0xebc02c8ccd0072 0x422487610e22 0x112633085ae8003 0x13b63ee86cd0fc5) (w 0x8de0808237057d 0x2b2a35dc6bd0cbd 0xaec35d876f81fa 0x1aee23287711c82))) (q (q (w 0x1b9c00b80150435 0x79435d477b9a4e 0x1d841ed86bb8ef6 0x2fd42a584650002) (w 0x1194243848907da 0x23162ff81d48ef7 0x197a565c3e90799 0x1dec05a4dc18572)) (q (w 0x83c34882370202 0x3fc1d784ae846f 0x3906084800e8ef7 0x29e26e0c6831b81) (w 0x4440ce814500a6 0x1f5c3dc87ed063a 0x375e6eb814494f3 0x14c1c08bd50435)))) (q (q (q (w 0xba40a281a91356 0x1fb40ce80dd121a 0xc746c088d50a8a 0x1ee405a87d70582) (w 0x4043e787ef00aa 0x20b40a24055841e 0x38f43b086ba905b 0x2fd428a80010a96)) (q (w 0x1fdc02a84870912 0x83c08080b508ca 0x48418b4001846e 0x9d4138888680ab) (w 0x406349859c816b 0x28c2000cde50001 0x8de10182a50c3e 0x16c22cec2b3196d))) (q (q (w 0x16da349c1c50bea 0x327a35dc1c50bea 0x1fc0164bd59662 0x32de32b82d2993f) (w 0x39e618e831b1d11 0x1812744c5bf03e1 0x5d435b80810106 0x21e043800e9d43)) (q (w 0x5bc0aa8153048a 0x3c44164ea982ea 0x6a4512482d895e 0x3ab60e48c4c9d57) (w 0x2a2757c385126e 0x4544504eb18126 0xa8c15482449143 0x3ad607d8d2a9d67))))) (q (q (q (q (w 0x912754c36b1d51 0x5bc0408eb782aa 0x1fc275cc36b02ea 0x24dc1d68ebb9942) (w 0x3a2432f4ebd874e 0x3afe0e48d7c9d13 0x3a82760c3ed0911 0xba417786650392)) (q (w 0x39e43eb4ea186e2 0x63c3d54e798f9e 0x15b422387aa9d87 0x1ada762c18d0342) (w 0x96c35c4ec79ad2 0x12ac7578a6a9d93 0x9860a9826094d7 0x31d2765c6110c69))) (q (q (w 0x29041224ecd8582 0x9c40f84a4186d6 0x3b46693876f1d9f 0x1f02769c38f07a1) (w 0x2f7c3dc4ed58002 0xfb42a28d7b071e 0x119424385090912 0x22c332888e9daf)) (q (w 0x5d41748ea10382 0x37aa447c83105de 0x2f7471e4ea181fa 0x3c0908a5a9db3) (w 0x7040aa8153048a 0x20c6177883102de 0x34fc3f882bd1cb9 0x9a451a81010bd2)))) (q (q (q (w 0x20c41ad89ab0d36 0x119464387ef072e 0xaf616085070cfe 0x3c0fd81210629) (w 0xaf41cbc0d501ce 0x3ad40cc87d70582 0x121c71e87ed0f72 0x3b5c76a84650912)) (q (w 0x3a15ec67f1a52 0xaf43e748318176 0x475a8884857b 0x38f475a87b49c7b) (w 0x321215ec2bd1cf2 0x7ec02a47b586e2 0x2ec05e8184990b 0x7045a38c85001e))) (q (q (w 0xdc41608d7d1536 0x3ad43eb87b50332 0x3b543f687b90fee 0x1f3c15e853f1dae) (w 0x1af41bd8e88857b 0x1f3a72ec2fb05fa 0xaf615e8e791c7a 0x40432f85bb0ee1)) (q (w 0x1b0473d8e710686 0x26ec36041018cfe 0x40475084650956 0x12ac36084130ec2) (w 0x20d428a850d0912 0x119433f883310ae 0x2f41ac82448203 0x321418b800f03ea))))))) (q (q (q (q (q (q (w 0x2a6c0e08b471aa6 0xdc43da82c11afa 0x4043fb883501e2 0x1ee46868e790fae) (w 0x2f63e782bd1daa 0x29e2080c7711b81 0x1fc406e8c87126e 0x4ac3eb81111d9a)) (q (w 0x182c4c885d2857b 0x1fc40b786c302aa 0x17a42c885931932 0x25742d585a90a0e) (w 0x6a40e087ef126e 0xd0e33f82ef180a 0x14c69f8dd70201 0x1fcc74185dd0bca))) (q (q (w 0x1fb40ce853f0da2 0x15243b086910a8a 0x43c0a241018a96 0x42413049bb80de) (w 0x3abc64a810084c3 0x3c03a8dd70fe2 0x141c13489bb04c2 0xd6c51b869b1356)) (q (w 0x14fc33784650686 0x1fb40ce854b0a92 0x151415e867f1a52 0xdc44c7410181ba) (w 0x15143f6819d1376 0x3b5406e81010fee 0x1f3c05e800110ce 0x11945358488817b)))) (q (q (q (w 0x2f63e780bd1daa 0x1222080c0110dcd 0xe3c6c242bd871e 0x29ae30a86c28687) (w 0x1df21f4c3e907a9 0x1df6232867f0a1a 0x353a53cc76b19dd 0x3aa2677cca1140a)) (q (w 0xb4a6a9c1f903fe 0x112c2c54d7d84a2 0x25ec1224d858d9a 0x27fc35d897b968e) (w 0xddc45046bb94da 0x33c3f8800f188e 0x2e044168d4f151e 0x1b4475e858b0862))) (q (q (w 0x1a4435d87f313fe 0x141c1c2866f08ca 0xc840ce811114da 0x20b636687f68d77) (w 0xfb42a286bb0e71 0x14fc6f1854b0a92 0x1aee2a287ed10ae 0x15142a585491c65)) (q (w 0x37ac15b877c9143 0x1aec3eb477d871a 0x12bc76c87b88d77 0x34a42a4838f0efa) (w 0x18ca3bec4650cfe 0x1aec3be4d298c2a 0x1aee42b80bd1bc6 0x215c35d88a11bc5))))) (q (q (q (q (w 0x2d1c1b58ec68d77 0x198433483190702 0x435d87c08efb 0x2e842f884488d77) (w 0xeb475d89fe8893 0x1aec23284ab074e 0xad41be46bb8fae 0x1aec3e048a18e96)) (q (w 0x93c0de46bb8002 0x197c6bc876a9baf 0x397417d871f0d7a 0xacc23284a9075a) (w 0xd0c56583da8d7b 0x12bc15e80fd0dce 0x11942ce80010d7a 0x152c2a480bd0d76))) (q (q (w 0xd0c3738a788003 0xeb46f1838f071a 0x11942ce82b31af6 0x2f441a80fd1272) (w 0xd0a000c0010d76 0x121a05ec5490a96 0x31b2000c4650002 0x2d1c5c8459d8222)) (q (w 0xb0417489b91356 0x1af608d800e8d77 0x174a3b5ccd30ba9 0x137c0a44939940a) (w 0x94c5894a798346 0x1fd2669c2791723 0xe5c35d4de38002 0x65466a43978582)))) (q (q (q (w 0xaa46c982328d77 0xa2c5028427048a 0x19a418b88450f16 0x1f3a66ac315058e) (w 0x7144a84397872e 0xc8c18d87d49c67 0x174a1cbc001072e 0xa0c0c447d58c3e)) (q (w 0x397615182349c7b 0x2bfa738c3eb0799 0x1b345d04aff80da 0x28ae1b88a2a9cf3) (w 0x622741c5ff0489 0x25441224e8984fe 0x3aa61fe83a29d43 0xdc46488a4d1d41))) (q (q (w 0x3246118823504fa 0x37453c89bb1c81 0x137c0ce8bfd033a 0x245a750cde314f3) (w 0x14445b449179352 0xe5c3f387dd1353 0x287c40a4b699d42 0x26ec00780751cba)) (q (w 0xd6c34e8511032a 0xbac16282ef1356 0x20a272ec67f01ba 0x141c40982610a7e) (w 0x88c333869d0faa 0x514374835b1356 0x3c0848153113a 0x37423281951376)))))) (q (q (q (q (q (w 0x14446834223838e 0x20e411188149a0f 0x39740d4867f1a0e 0x3a111cb691d42) (w 0x2e625b4c07500de 0x39764d582450586 0x1a7a111c2230fed 0x1f742d885110bb6)) (q (w 0x301453c8a5106b6 0x1a7e06e87df0392 0x19d25fecbfd1c81 0x294400780750c8e) (w 0x6540e4845f1376 0x29e468380dd1022 0x88c6f183970d3e 0x29e64d085b08d3f))) (q (q (w 0x26ac1774e418b66 0x8c413e8ea181ba 0x72422f8b69046a 0x88e111869f103e) (w 0x122234fc43917b5 0x1bc1194eaf9302 0x19a42e9876b0502 0xdc472e8b9903f2)) (q (w 0x3ad62f085aa9cbb 0x28ac0d48be70fe1 0x70472e4be78446 0x88c51584a317ce) (w 0x379c0c689ba97cf 0xdc45cc82c5001e 0x20745ce8811038e 0x28ac5f380dd17a6)))) (q (q (q (w 0x324240ec2231bc6 0x207422f8b690392 0x37943f742238446 0x207658a8d2888bf) (w 0x1b0c02f86150e39 0x2da607d8cb89377 0x16c25ccc5451069 0x3ab433a86471346)) (q (w 0x181a4d1c1c90b2e 0x16c413183ff13da 0x72452882ef0b66 0x16c401489a0973b) (w 0x183468c49a18b66 0xeb45fb87e317cf 0x27b423287b90fe2 0x7245ce89a10b22))) (q (q (w 0x138436584811346 0x120422f8679117a 0x88c6f183970946 0xb0c0e082448447) (w 0x26ac1cbc2e905de 0x2bfe1538afe9347 0x184630881eb0b89 0x1f3a5cec5e31b45)) (q (w 0x9d436142238446 0x34a6699871c9923 0x411183290fe9 0x368e1d188fc8447) (w 0x1f3a72ec5331861 0x137c51442238446 0x9144c887d49d7b 0x3b56330868b1d8f))))) (q (q (q (q (w 0x3b5e28f852f07c5 0x175a76cc0570261 0x7f466a4edb8c16 0x3b760fe876a99ab) (w 0x5c4684edf8b2e 0x3b8e501800e9dc3 0x2fe2106c27d0419 0x76c17e4ee588fe)) (q (w 0x6740878bfc9dcf 0x217c6f187ed09be 0x5225fec001041e 0x67403a806f1196) (w 0x2ff43f684df10e6 0x4107885f1bc6 0x4a400480ee90bf 0x3b7c4ff40ef8176))) (q (q (w 0x11942518cb90fe2 0x5d2439c0f10242 0xd6c0d485b11896 0x165c41e888b0af6) (w 0x1fc46f287ef0cf2 0x21cc07787d71972 0xb3c25184810332 0x3be11180f10d9e)) (q (w 0x21ce28a850d1131 0x3be42f80ef1bc5 0x76c3b5804d13dd 0x1fc43f7859705fa) (w 0x3c42518cb91bca 0xc8c3eb82230566 0x3be3f680ef1bc6 0x12222d0c5a10911)))) (q (q (q (w 0x1b8c38581bd002e 0xd0c2444bfd86f6 0x152c2a480f501f2 0x33543f889e9148e) (w 0x1fcc23284a30646 0x130276fc67f0d9e 0x16cc2d889ef07fe 0x165c1bb81db0352)) (q (w 0x1fc46c782fd1116 0xacc6f28cb90fde 0x1ee476f87d701f6 0x3bc3f682231bc6) (w 0x218c41340ef90be 0x17aa077c00101de 0x341c3eb44c19c06 0x3bc30187f690bf))) (q (q (w 0x380e2a2882881df 0x3b7e0c784470add 0xc62774c4510745 0x7f46778eeb8702) (w 0x3bbe228858e9ddb 0xd7c4458bfd05f5 0x3bc6854bfd86ba 0x48476e4ef19bc6)) (q (w 0x21ec66b87b89de7 0x378c077820f0002 0x3bd60ab816c81df 0x3ec6f28bfd1079) (w 0x119477887d70566 0x1fdc11180ef041e 0x1fb4778885e81df 0x189a077c7f701de)))))))))) (q (q (q (q (q (w 0x7b4370485f8896 0x2ff61d38eda8dc3 0x1b5a223c4470c69 0x377c0de4edb8c52) (w 0x3bc61e384aa9bbf 0x19a416387d50489 0x393277bcb470632 0x3bee19d8ef9849e)) (q (w 0x3bf607788611bc5 0x3c0641a8eff8a8a 0x1fc266ac32319a9 0x1f5c66a8f039052) (w 0x11942518f0101e2 0xd0a77fceff1bc6 0x122424385090836 0x3fc07e87f308ca))) (q (q (w 0x3bc6f186c91e02 0x1ce2077ceff1dfa 0x2d445e14efd8876 0x3c0607786749dff) (w 0x19bc1078c891971 0x7c2782cf010646 0x241d14dcf9b9e 0x76c62689130ed6)) (q (w 0x165c44582fd0352 0x3c143f88de50fde 0x83c64484a30902 0xc8c3eb82b30cde) (w 0x210a111c2231e02 0x37ac25548438362 0x3f424384890a12 0x151441a84650a8a)))) (q (q (q (w 0x109420e858a9913 0x3c061ad87849bd7 0x188c215842d0705 0xa3447489ee9e0b) (w 0x1894143828b1e0f 0x3c2e26f86729e13 0x3c363dc8c890fda 0x3c3e25680f114c9)) (q (w 0x19d2788c44314a5 0x3c4e3dc87d7064a 0x6cc2d34f0d9e1a 0x29ec3eb4f158b26) (w 0x3c267828f089e2f 0x43c78cccd11239 0x165c5eb8f099e12 0x20a43f88de50fde))) (q (q (w 0x11942518325032a 0x88c3dc86c90d96 0x3c6e78688610a8a 0x165c25181951e11) (w 0x254c2d74f0997ae 0x25ec0a985ff12a2 0x188c216842b04ee 0x27ba13bc1110b2e)) (q (w 0x3c7631283c1050e 0xe04502427784ee 0x9dc1038bd1062e 0x3c2478d84a30222) (w 0x1fc422f8bd70d96 0x119443085451052 0x88c78686c90f72 0x1ee436487f31d8a))))) (q (q (q (q (w 0x9de78688610a8a 0x2d1222fce030fe1 0x63c4ac4b45831e 0x87c38c8e8a92b3) (w 0x380e16b82b51cce 0x20d407c8d0d0b72 0x3ec14b4ec580d2 0xb5c15a8e8a9e13)) (q (w 0x3c243e04f0d843e 0x1fc278dc22304ee 0x141c42b4f1f93d2 0xc641018f1e90af) (w 0x17fc3f98b47048a 0x1a2c42b86b9193a 0x151416786650cfa 0x1ad278fcb9901e2))) (q (q (w 0x3c6c3eb8f1f10ae 0x3c7e6f287ef0446 0x9f42ae841f171d 0x3c418c81890302) (w 0xdac1c08093106a 0x1fcc4ac87ab15ca 0x199434486ab193a 0x15142af82cf0946)) (q (w 0x9a41b546ab8fde 0x10ac5eb845e971f 0x6240c0815707c6 0xdac049883501e2) (w 0x25645a387ab15ca 0x1ac43f985ff0bfa 0x3c7c3558857193a 0xb3c2328de50fde)))) (w 0x88c2a28f1b0fae 0x45f84ee 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(3,3173083187703512612868),(40,7305658333200229924999),(42,855785096552431751),(49,216195324518277137),(60,92369178460297),(61,131956429430928),(67,95117554851974),(70,8412530502476195242009),(77,67102983767830900373586054),(82,1121523314164293729),(83,8117414157133011886213),(90,8388993063),(94,3505273233906270879750),(100,67077793366063),(102,7748447760357436604563),(119,141298586280021),(128,224859053506566),(129,84023517582450822507331602),(155,1121500773102272665),(156,140754200207513),(157,563017031214342189),(172,454917442998018089),(175,3763586205431351590988),(190,1121499673590669476),(223,99516070985782),(230,101167217877125),(235,213856219611140),(239,122105677245192745599516722),(249,222855504012169952133688647686),(262,1035927981732978822),(267,6308741179),(273,1139547606264504405),(283,1085494516071653521),(286,220455974060076),(304,8191345248616261517459),(313,30239925592079),(315,1139547600761561112),(324,999917878961578119),(329,2662693),(331,2751668246),(343,9445854479158320095366),(350,5704925189),(351,68173345226776),(366,463901000940683289),(391,192970331111500),(417,3320796782121629925382),(421,1135011022027194523),(423,136903694655641),(424,999917878962200726),(426,124258908332187),(427,8707894651364618895557),(437,16980091054),(442,140754199961781),(449,8191174119527472611470),(457,68726255427661),(458,46734747738117),(459,6936804533563708219540),(493,224306412503116),(500,51132458631176),(505,990910129817288852),(522,4058707082415199346758),(524,828762948696719423),(525,7584014415),(535,68726725247067),(547,508967237542346769),(548,9445872508951536042180),(559,77380587629287203582681141),(560,1026939476591943827),(568,14351972260597132320786),(574,9445872508950126370985),(582,30240126844950),(587,8449626718586067517589),(608,33853944789819433645621292),(630,9482765964655509372982),(639,1008928926440472731),(641,136901614051380),(653,37480131907821365780660300),(657,9445872508950864920789),(666,139103053717710),(697,9335178524913900683425),(699,9335178533710866424028),(714,213861857525859),(716,1126026365982359730),(718,8302007711856162185364),(719,37782953708079925550268453),(720,454917993894920229),(741,619042261483807790925434208406),(742,1031448573240713380),(758,37480832969667857997201452),(765,136904298635417),(769,68725987008597),(775,62129319985231),(776,508963389318815791),(803,636377351706831180215142916232),(804,77380550699847784177729740),(841,1085493419445690537),(847,307042983687550624507871477797),(849,26391030841369),(854,83019436843078),(861,824251650810216583),(862,100615448477828),(876,990910679572709445),(877,247715573369208839),(878,216055242866692),(879,218254266122244),(880,255033179546521786635035754500),(881,213858904293420),(882,222652312633348),(883,224851335888900),(884,7748447747163028619411),(885,1153060609606778989),(886,3350797),(887,8523251546600273993878),(888,3186967),(890,3252503),(891,37480722248671019093557292),(892,3350807),(894,3350811),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(906,3186983),(908,3252519),(909,3285287),(910,30829305680793252013326340),(911,3350823),(912,216057927548972),(913,213861052039244),(914,217707194990636),(915,216060075294796),(916,222105241501740),(917,224854020571180),(918,8892262985418631422092),(921,3285297),(923,3350833),(924,4575224926977527496780),(926,3219773),(928,3350845),(929,3187007),(930,1765445692438265902),(933,3350847),(934,8523251547150365327510),(936,3252549),(937,3318085),(939,3187015),(941,3252551),(942,3318087),(944,222657145061452),(945,14647120165776485146642),(946,217709342736460),(947,14757823148216879308818),(948,218259904036963),(949,1040455773099180166),(950,33853465129440271045066768),(951,47832917008403),(952,222108194734179),(953,67076719501344),(954,3318111),(957,47834259185671),(958,626466274536057191738836697236),(960,68726255132717),(961,59380406329385),(962,454900949786730537),(963,2213848004917117108228),(964,2213848004917117394950),(965,1040455772025577641),(967,77380587633869427754893516),(971,14610325770565971460142),(972,633901773527669423100053332116),(975,633901773527669425848832401556),(976,936845489315389576),(977,1787980734951243780),(978,83572547723273),(979,92368640614409),(986,1139511323186765972),(1000,84122639433780),(1002,1085494518957334694),(1038,67077793480751),(1044,56631157776466),(1045,1139548160517644476),(1046,141303419248764),(1047,855785096552554646),(1048,83023128215684),(1049,8389378110),(1051,563009333223923780),(1052,563012082606972964),(1053,6308913214),(1054,4026982453),(1055,56631157776406),(1056,923346238124015764),(1057,17531453764973553806098438),(1058,130857387319462),(1059,67077793439806),(1060,7859141737249454235781),(1061,15101321420),(1062,51682885394454),(1063,117107988676740),(1064,68010194893611054185111712),(1065,77380144799411771899838671),(1066,34088551882774),(1068,84122774159492),(1069,10268893316),(1070,136901614051368),(1071,8892407130297883828398),(1072,141304224751712),(1073,141303955292256),(1074,8302007711854148894856),(1075,101715093651496),(1076,60480052568134),(1077,8302025742199402438809),(1078,1153058408301273128),(1079,125909249327213),(1080,10805780576),(1081,37782363340203724858834988),(1082,55531042136100),(1083,101715093667880),(1084,101708449775640),(1085,101712878960664),(1086,8389509214),(1087,1121520016703504534),(1088,60479448473622),(1089,60479448473670),(1090,101716972601368),(1091,8389509182),(1092,855768601864618126),(1093,3691421732),(1094,30240126607365),(1095,5132043907440586483128774136430740),(1096,8117490733721517818010),(1097,1139548157295566941),(1098,9445872508951536042172),(1099,1153060608666992819),(1100,3320765255823988736044),(1101,7932928714643804070023),(1102,103366442524819),(1103,990910129817165977),(1104,15089720408761308700718),(1105,55529901023268),(1106,139104932995253),(1107,972861642219094152),(1108,62129319952446),(1109,1139529467276443796),(1110,121510666346702),(1111,14832804046),(1112,105015844151461),(1113,1153060609002676412),(1114,10402971780),(1115,1071983718196240553),(1116,30829748465705265861550086),(1117,1139527815995498665),(1118,140754199945385),(1119,1153060607593250925),(1120,8302007694811517321352),(1121,1013428677844189334),(1122,76473302878739515617616004),(1123,950360688727212182),(1124,6308741171),(1125,84122639843460),(1126,77380587521269540660576461),(1127,16980353230),(1128,46733808074805),(1129,972895731307806868),(1130,100615582834820),(1131,454892702174330905),(1132,117108257235078),(1133,10268876934),(1134,8389492796),(1135,8191322747111268884622),(1136,138555311251631),(1137,1126024165952250003),(1138,7969822190145161461893),(1139,59380406575172),(1140,67707742001203571661652110),(1141,1017933926738911410),(1142,53332153090118),(1143,5570527285),(1144,138555311210671),(1145,33854018585810625662386222),(1146,13221101638),(1147,945853788350218387),(1148,3320765255821304053764),(1149,6174711859),(1150,9298240002969432588484),(1151,76171182140342292813521032),(1152,9298176942126604370075),(1153,6567824606745649446964),(1154,76171182104325592368906373),(1155,32989040255012),(1156,16040583290),(1157,103912238432364),(1158,828762948898160788),(1159,16980336855),(1160,1126021967399051474),(1161,1139536614974398628),(1162,1121500773102297238),(1163,4612194984565687418948),(1164,463901001477644326),(1165,34088551882790),(1166,8523413684433464918150),(1167,828762948898046100),(1168,12147925126),(1169,1126024165750956215),(1170,62128917299232),(1171,1139511873076895891),(1172,454892702644117542),(1173,7010591510958058078358),(1174,1139511873076895877),(1175,8389492828),(1176,1139534965237235890),(1177,14295687315),(1178,77380586962747861326274601),(1179,15301517381),(1180,8855477611152677388454),(1181,62128917282848),(1182,9335174030110769184956),(1183,140754200223957),(1184,833265998501306502),(1185,117110270509203),(1186,43985163067417),(1187,508960088904769561),(1188,896278454763593753),(1189,1031448573777313925),(1190,436896997308817433),(1191,7674638263316085088398),(1192,1139536614974136484),(1193,108312969494662),(1194,116562259910788),(1195,1008925627770929239),(1196,508960090515251217),(1197,6778749013),(1198,55531511914578),(1199,136901614182452),(1200,130300517498972),(1201,8449626689443103457372),(1202,8338896708499991388338),(1203,1026920776773312566),(1204,50583239565348),(1205,563009333827764284),(1206,136901614297140),(1207,77380550699847784177467564),(1208,55531042029576),(1209,38487470710809),(1210,109412681809945),(1211,46733808017444),(1212,138555311210669),(1213,8191178623127905370262),(1214,71335072983966311997833381),(1215,33854018585804027250196524),(1216,1026920776303419446),(1217,563017029805252677),(1218,117112149426308),(1219,846777897297813668),(1220,454896551270432809),(1221,127005875298344),(1222,99517815898244),(1223,6936804533563372503174),(1224,1040433780048076967),(1225,12818792558),(1226,62128917102600),(1227,117654254428230),(1228,138544975355972),(1229,15301574741),(1230,125352714969173),(1231,1031425482020004013),(1232,1031448573710205077),(1233,828761848916811924),(1234,1121496924677243028),(1235,8254881845),(1236,563005485268787285),(1237,12685058222),(1238,1139510223473770644),(1239,55531042111558),(1240,77380587498732848476881044),(1241,116561924366501),(1242,1121499673590669445),(1243,1017921271482359845),(1244,828761849185280148),(1245,20273019100563687540877746567634821126),(1246,13826097307),(1247,1153060608667197628),(1248,8707709976289488437393),(1249,454892702174330888),(1250,72845455256526777146785932),(1251,990895282853150867),(1252,127004800630824),(1253,53332622385169),(1254,136903694426164),(1255,1139529467275935891),(1256,594278926303732231058777817224),(1257,136903627808952),(1258,136903493230745),(1259,69823731201487537983512728),(1260,136903493353625),(1261,136903627571353),(1262,136903627563161),(1263,8707894651362471149736),(1264,344403809059726016964636539431648293650600),(1265,495452589698629654),(1266,62127104794641),(1267,7674638264415596716168),(1268,67077793439838),(1269,1153058408905744568),(1270,136905372737720),(1271,127008962560166),(1272,8302007728900404797638),(1273,1013430327178879174),(1274,972895730300788883),(1275,972895730301067411),(1276,6778691620),(1277,563009333827960868),(1278,68726255394893),(1279,15301517394),(1280,855784546460033047),(1281,896317493198864519),(1282,131957435981998),(1283,8117414164280978440340),(1284,4095641104608263618604),(1285,56631157776422),(1286,1071983720276615343),(1287,495452588557656105),(1288,508963387439767593),(1289,7969822193993922060423),(1290,62129320009766),(1291,62129320009798),(1292,62129655570480),(1293,9445746394417134698656),(1294,77380144799408473029337248),(1295,563017031214735420),(1296,1071983720075149383),(1297,69822476674255792359874647),(1298,563012082606833700),(1299,7969822190145161576581),(1300,1121528813467664568),(1301,1139511872942538905),(1302,62126970511368),(1303,62126970707985),(1304,8781474434586324025489),(1305,127008760193063),(1306,1040432681274720431),(1307,8389361724),(1308,56630687752199),(1309,1126004373065261234),(1310,1013431976379195542),(1311,66498779337617297264885796),(1312,9335043388884110278804),(1313,9445872513900143747260),(1314,1080990368634101844),(1315,56630687973398),(1316,127008760733831),(1317,968391031027835033),(1318,1022420481855627428),(1319,13221101576),(1320,1022418282630906004),(1321,43985028849681),(1322,8523224525002509566087),(1323,8191210148874247389329),(1324,8449437547608159715461),(1325,828762948898250902),(1326,76473819184913246393303190),(1327,62129319575569),(1328,60480052568102),(1329,6789226069122697814039),(1330,6789226060327880024158),(1331,123705863905296),(1332,1017928977191755954),(1333,67077793103919),(1334,8191183131675536392342),(1335,72846082459336082153635976),(1336,8117414159882596286597),(1337,463926292795170823),(1338,56631627538470),(1339,9335043396576530505822),(1340,8449626715836214706308),(1341,508963388580618281),(1342,53331616120840),(1343,1121500773102297223),(1344,9335065929974743187604),(1345,130857387729094),(1346,131951059410985),(1347,7969822202790015082644),(1348,1130533264211607716),(1349,77380587593330983257538613),(1350,564567156693371961605902041236),(1351,10268876933),(1352,66498779058364432614293574),(1353,4612194980714644938793),(1354,16040017982),(1355,1130530513351917630),(1356,7047444454062500708488),(1357,846777897163571333),(1358,5030602148861385268364493989281940),(1359,3136320334185749331972),(1360,62128917086216),(1361,1080994217999302821),(1362,68725651243061),(1363,1153058408234655928),(1364,31131795439656287464644612),(1365,633901773084911518939671339176),(1366,33853944789827131569438764),(1367,1787959290313760772),(1368,968378385771675814),(1369,508963389520142377),(1370,6510305342),(1371,123314603001751481291939888),(1372,1139540462862303411),(1373,508967237811044429),(1374,1130522268155822230),(1375,2029367050631890780169),(1376,968371786755506323),(1377,14429888659),(1378,53198897996225465208152199),(1379,138555311235258),(1380,30238717452307),(1381,51132458647620),(1382,34088551653395),(1383,53332421550148),(1384,53332421550112),(1385,72544293960510362747142292),(1386,4501460462632102674469),(1387,45633893752854),(1388,131399223476272),(1389,3136297815087563980804),(1390,1153060607593251003),(1391,7674777876553801015436),(1392,4575211414528975290444),(1393,4575220423377497473100),(1394,1318928),(1395,33853944789827131569438781),(1396,463924642386993193),(1397,26391030824985),(1398,990910679573217461),(1399,1139529467276443829),(1400,8117540287063797440645),(1401,4169419068205819101221),(1402,68727060865116),(1403,3691388975),(1404,454910296977645593),(1405,247725470047715335),(1406,1432212305697226798),(1407,779215655006249095),(1408,508960089911697440),(1409,8412224257701466939417),(1410,807167736395659412763515887655),(1411,2751725593),(1412,62129655570512),(1413,563012082607071317),(1414,563012082607079492),(1415,68727060865084),(1416,68725651243067),(1417,274751466596843564),(1418,8187682863),(1419,6308634671),(1420,15302434957),(1421,68916889244808477129744544),(1422,1139515171947372722),(1423,1085494518957400239),(1424,990910129817288885),(1425,59380406648917),(1426,12818792542),(1427,33851952311759398404145168),(1428,8523395679932774531204),(1429,167679415926828),(1430,4132331908230449299472),(1431,55531042119757),(1432,56631425687559),(1433,67076719501374),(1434,22542136057861),(1435,59380540940324),(1436,59380540940356),(1437,7382483003),(1438,68725584339012),(1439,37480832969669508069965868),(1440,55531578957860),(1441,1085469776657350801),(1442,53329065615377),(1443,12819292332),(1444,1139540462862303419),(1445,56631627382820),(1446,139105066926284),(1447,116004651442244),(1448,16040018014),(1449,999917878961684551),(1450,463924093772029977),(1451,8412688192243149996164),(1452,55529028624425),(1453,1085494517078286505),(1454,13221019656),(1455,454914145604108324),(1456,222657614962764),(1457,217709812637772),(1458,1022439175633813654),(1459,1121517267924459668),(1460,463918596079673369),(1461,563003286044188704),(1462,14967038156),(1463,959367887847833774),(1464,563012082606932016),(1465,999917328870326343),(1466,999917328869679127),(1467,8523395679381877997718),(1468,8117490733720645304465),(1469,7674638264415596716172),(1470,8892267488468502978700),(1471,6493974569610130817159),(1472,131957436063918),(1473,53331616104480),(1474,68726255534157),(1475,130307430326404),(1476,56631426162767),(1477,923346238124064922),(1478,92918531629193),(1479,16980090927),(1480,490925898380771374),(1481,55531511914501),(1482,123709890928846),(1483,828762947890700311),(1484,53332153114646),(1485,1139547610023649464),(1486,37783101318059662709833774),(1487,9335065929974743072916),(1488,9445872513900143747292),(1489,123709488251033),(1490,1085493418036592804),(1491,65288783485265699161669767),(1492,130298906689604),(1493,8191327264458147291289),(1494,65288783476248604302254213),(1495,65289927187904617560219783),(1496,69521204589670402033369222),(1497,8486475169637499846790),(1498,7969822190145161560199),(1499,68915560935102388437680260),(1500,9335178527112722612397),(1501,990912328840544404),(1502,55617339674526364237086783),(1503,6789226046583313539159),(1504,1085493419445756077),(1505,1121527164602957921),(1506,129757876101284),(1507,6789122479188201316485),(1508,129757876101316),(1509,100615448576132),(1510,12282159236),(1511,972895731307823254),(1512,1040457421293019271),(1513,139104932995256),(1514,88859848212345678522023959),(1515,1121527164602982497),(1516,62128715882575),(1517,37480832969667857997201445),(1518,1842020078028251140),(1519,28413077566733106960080900),(1520,161084493905996),(1521,990910679573217349),(1522,55531914567716),(1523,62129319985239),(1524,1013430876867567764),(1525,62126970576913),(1526,9445872506202488479932),(1527,1031425481885761669),(1528,7969961830873688367239),(1529,59380406591556),(1530,6376087637),(1531,391858252256043033),(1532,1126026915805282482),(1533,990910679573217413),(1534,127004733988935),(1535,544758000333941088814342766726),(1536,8302034753247350751377),(1537,8301967182757513920662),(1538,8449455562006065258644),(1539,14966300734),(1540,9194487876),(1541,8191295734861366821014),(1542,1067452079008948356),(1543,633901773121805020831254225044),(1544,66498889919009148279898245),(1545,972895731106570390),(1546,1121518367436087446),(1547,990895282047778849),(1548,972894631594926228),(1549,8302007727800557535380),(1550,999917878962176135),(1551,972894631594926233),(1552,999917878962151559),(1553,1121518367436087431),(1554,8855477611154288197767),(1555,1040453574143393927),(1556,136905372737752),(1557,136905372737751),(1558,9187519004481194483847),(1559,1139543212245663908),(1560,1153045214564942040),(1561,8707894651363075236021),(1562,1139543212782297220),(1563,17593863946257),(1564,67624126308374),(1565,8191322758109539254407),(1566,1139529467276443801),(1567,139102651064473),(1568,1153060607593439420),(1569,1130525566757953671),(1570,1013428677710069908),(1571,68727060881470),(1572,990910679572709523),(1573,138554573168781),(1574,127008962543780),(1575,9445872495206566863053),(1576,1013431976714764496),(1577,1135039063399170237),(1578,9224385468831423414426),(1579,999919528296767623),(1580,636377653938286083874718392489),(1581,1121517267924459673),(1582,65592084914379326806704292),(1583,8892253978219376681096),(1584,1139543212245655733),(1585,9445818463005751771311),(1586,75264118773202451481403598),(1587,136903694672025),(1588,999919528296767638),(1589,8523224525001905701000),(1590,8302007711854148894868),(1591,9335137994716412084412),(1592,126457663250599),(1593,9335065929974743187652),(1594,8523224525002509721750),(1595,7859141737249454194841),(1596,7969880750134456926341),(1597,136903493345433),(1598,1139548160517439581),(1599,1837521980522930254),(1600,441397847553171506),(1601,98967322140813),(1602,855785096552456327),(1603,1031424932129874068),(1604,53332153114679),(1605,423386197419933718),(1606,84122639941766),(1607,131957436039345),(1608,67074370428967),(1609,77380587593334832286630057),(1610,8892371076208741654664),(1611,1837528577726980174),(1612,3320765255824324354092),(1613,140754200305877),(1614,76473745654667421699965096),(1615,7231862348606625349765),(1616,1040457421293019305),(1617,563017031214538822),(1618,1121513417486016676),(1619,1139540462862188716),(1620,423386197889835033),(1621,1040455223477985427),(1622,9445872513898734149806),(1623,972861642084778119),(1624,563017029805056045),(1625,8302034750497363517593),(1626,16617114660564635238629881849370001412),(1627,67623992074276),(1628,56630687997974),(1629,14832083004),(1630,9335065929424987136153),(1631,950360688592978068),(1632,8449563661043385147557),(1633,1139536614974202029),(1634,1139548160517701693),(1635,59928753053766),(1636,563012082741289047),(1637,68726859505751),(1638,88255274414892394825711620),(1639,8892398122548000759940),(1640,131406002446470),(1641,4095668111361614233652),(1642,9187518997881305768086),(1643,1153058408905506969),(1644,136903694672041),(1645,1153060607592603709),(1646,633901773527669423098173849748),(1647,53332488675408),(1648,75263897376242568776720536),(1649,1139547610023387289),(1650,8707903660213745164501),(1651,1130524467044843668),(1652,7674633757517434462344),(1653,7674633757517434527889),(1654,9445746396616225054880),(1655,8855477612800871088297),(1656,436896998047211552),(1657,1126004373065261239),(1658,563003285440004149),(1659,14026326024),(1660,9445872508951267483824),(1661,1139534415213011092),(1662,463926291520200745),(1663,1153060608197435573),(1664,1153060608130326709),(1665,14429642806),(1666,1010189298707611369461237751830),(1667,563003285574426679),(1668,55528894382085),(1669,140754199961769),(1670,423386199433338905),(1671,140754468692149),(1672,121510263562405),(1673,8707894651365222940869),(1674,56630687506451),(1675,33539064520742),(1676,60480052543575),(1677,60480052568151),(1678,47832447000584),(1679,131957436063921),(1680,9445872508950931742893),(1681,6644531285),(1682,62129185644621),(1683,47832447107091),(1684,279805279438555332391464910852),(1685,47834460266518),(1686,1139548160517742780),(1687,9445818456959444689056),(1688,53332421533776),(1689,62127776063527),(1690,1139534415213011140),(1691,307043285955912527111399260236),(1692,7382720599),(1693,8302034716959037333646),(1694,60477300727830),(1695,3505273228957730586668),(1696,4027015221),(1697,123709689569425),(1698,53332622811168),(1699,139104932995288),(1700,29319771904421380357472300),(1701,1139547611097129129),(1702,8781690611767021191318),(1703,1071983720276615337),(1704,72846488530926476014780590),(1705,76473081477272187075559572),(1706,1085498366040055973),(1707,30224768984008543076139012),(1708,62129789739056),(1709,53332153065540),(1710,495452587550883862),(1711,56628540252207),(1712,999917878961954963),(1713,55528894382121),(1714,828759099802173573),(1715,1153060608667254963),(1716,1067474069577007252),(1717,8781690619463803961513),(1718,824258249356419222),(1719,67103352950413652806238343),(1720,8191327264458348617881),(1721,3542193746401240399948),(1722,67103352950438941372235908),(1723,67077793480783),(1724,6778691666),(1725,5839142991),(1726,490925348289396781),(1727,1040455773166313607),(1728,8449433044008532385925),(1729,8744770122914773704864),(1730,76473450434700800018735264),(1731,7859137233649826865285),(1732,8117526774614708363397),(1733,4612194980716322660393),(1734,1071983720074371111),(1735,391847256133115929),(1736,68725987008574),(1737,117661570228361),(1738,130857387704455),(1739,71939609680763667063554182),(1740,7932928714643804045465),(1741,4095641109555126394930),(1742,7969822190145161552008),(1743,463904850171043881),(1744,67103352950408152362049574),(1745,76171182104325592301797508),(1746,463901001410486280),(1747,463926292795285545),(1748,65289853400915678338285701),(1749,130857387212871),(1750,423386197419933721),(1751,60151070112832410555760727),(1752,4827785482278566801817606686490711),(1753,116561924366485),(1754,563012083211083824),(1755,3210048751038498021398),(1756,549493036447842323),(1757,6789163015433339715717),(1758,423386199232012307),(1759,65289927187904618030112904),(1760,563003834994483255),(1761,9445746397715535364256),(1762,51681207705638),(1763,391851654649405465),(1764,9187491977934352736390),(1765,9335065929974877429893),(1766,67103352950426848959185046),(1767,252558206272996199300352745478),(1768,62129319895102),(1769,855784545857093785),(1770,855785096552554662),(1771,10773348932546904498180),(1772,55531914371117),(1773,56631157776446),(1774,463926292661051433),(1775,30225285519868054475153412),(1776,8191322751510926254246),(1777,16643711061),(1778,6778708053),(1779,62128917241888),(1780,309518561313305554164793163820),(1781,9445746396615621009568),(1782,62129320009815),(1783,69823768117495883099472025),(1784,126457663250575),(1785,68726255525973),(1786,68723436593188),(1787,14647174208971610841094),(1788,67077122302031),(1789,55531041947701),(1790,1013428127954239648),(1791,68726255476821),(1792,6912958551),(1793,279805278479383188454443646982),(1794,25993897608793307228454916),(1795,454917444138770437),(1796,53331481591816),(1797,1787959290783539204),(1798,222657547345936),(1799,3542180229004751282192),(1800,8389091381),(1801,62127776325680),(1802,43985028849689),(1803,62128917299292),(1804,283753167957860360),(1805,143617668984422448746939432964),(1806,553985640220704812),(1807,68726725271643),(1808,68726724976693),(1809,309517654139239919536151314476),(1810,1153060608667254845),(1811,855784546662424726),(1812,27203708975711765798461486),(1813,117661570228375),(1814,68727060881502),(1815,62129789599789),(1816,55530706542662),(1817,1139536614974136489),(1818,436895898468458528),(1819,391843405828792327),(1820,30829748429675369062522886),(1821,309519165997571786765207502926),(1822,8191142590481790320782),(1823,563017031214809165),(1824,1031448573710205060),(1825,116561924366483),(1826,62125561405457),(1827,91813382119446),(1828,67627347927078),(1829,62129319952422),(1830,558479892791279660),(1831,463922444504588329),(1832,14647106637931078631428),(1833,56631426015279),(1834,116561924366473),(1835,4575076290595490553900),(1836,508950742452011053),(1837,47831507476487),(1838,1153060607929073880),(1839,441403896880578610),(1840,8389255239),(1841,68725315878991),(1842,423373002743554056),(1843,88859811120683203371794438),(1844,15101305038),(1845,391858250309730311),(1846,56631157776469),(1847,9335115471767988977758),(1848,59928551669828),(1849,2069028632356399382493496514510854),(1850,1819484489450373164),(1851,563009883046584356),(1852,9335178533710396661980),(1853,6308732987),(1854,29319882602901317951209476),(1855,1040455772025577607),(1856,9261094287950891630686),(1857,1139541013222080686),(1858,118478493701241618152095750),(1859,62129655373895),(1860,8191151602079091572878),(1861,1783487578738401321),(1862,224308627095628),(1863,1837520330114523198),(1864,490917101146767368),(1865,1040432681274671254),(1866,5963330514998799372643621127913478),(1867,6308716599),(1868,1783494178157273166),(1869,16980353120),(1870,30240126869509),(1871,141304224686176),(1872,828761848916770969),(1873,71335072983970160288530573),(1874,689131017068421252),(1875,1842001388075270148),(1876,121510263562372),(1877,743162665576996932),(1878,1040457421158785193),(1879,1026920776303525942),(1880,6494042131851214160008),(1881,132503634845865),(1882,508962287793840164),(1883,11678351515),(1884,9335043388883304874129),(1885,1031433178601300070),(1886,1121528813467402393),(1887,1031427681043259561),(1888,51132995616845),(1889,79171347030041),(1890,4685516421305381241121661453107225),(1891,8892371099299224060073),(1892,9445872506202152607909),(1893,508963388110798895),(1894,8523224525002711048342),(1895,10847144917140509089798),(1896,88859811269309687924940806),(1897,46733941866501),(1898,9335183037310157815977),(1899,139103322218702),(1900,1677901831),(1901,141303889002609),(1902,8523413693229625057414),(1903,508960090381033489),(1904,382838957232398341),(1905,7342632904285098229892),(1906,619039843558363570424115511442),(1907,91812912316438),(1908,8892344070006422151300),(1909,824256600089084054),(1910,72544072604064736223764630),(1911,77380144799410672119685280),(1912,423386199232126985),(1913,8523413693229625057431),(1914,990912325283381388),(1915,8892371075658784489622),(1916,558479892791279653),(1917,558480992504234021),(1918,37480869804610860333277262),(1919,9187519004474281304158),(1920,851235859474063401),(1921,126450146140242),(1922,8818584112558756855958),(1923,39715372177737050973533996573802102934),(1924,47832447131673),(1925,140754200305817),(1926,14610330242275667640328),(1927,55617339719567308783018066),(1928,53330877685777),(1929,140754198904856),(1930,486445391383273513),(1931,819717261501325353),(1932,72241841135667322746634374),(1933,1139547600761561143),(1934,72544367761002406014992518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c38c86571d29 0x106c63f46ab9e1a 0x3bc435581b117ba 0x2e6407c84870912) (w 0x1b243f984650a8a 0x88c13b87c108be 0x336c3c1445f9e36 0x26dc76246ab85b6)) (q (w 0x12241c287f30b2e 0x1f041678e9b193a 0x88c22f8de50fde 0x1194781846504ee) (w 0x12a41a183d088bf 0x3d422f854b0a92 0x1f04034829701f2 0x9da22fc22304ee))) (q (q (w 0x88e11187c1052e 0x1fc41038927001d 0x26d40e787ef142a 0x2d1c1b881db02fa) (w 0xc7c1608915062a 0x88c07880fb0fae 0x1f3c45287f304ee 0x10ac4bd422388be)) (q (w 0x117e1018f0684ef 0x2d1c22f82770c49 0x117e45287ce84ef 0x16ca41ac28d11d1) (w 0x175242bc5af118a 0x24e42ea404b8096 0x91441a85d4918b 0x20d61638301108a)))) (q (q (q (w 0x20f2302c6050d6d 0x174a493c88b1bae 0xf8c12289910c46 0x378a4dbc6890d16) (w 0x17e412242238446 0x1a2c58f86b91733 0x192a66dc6b50cc2 0x279a6f1c5f904ae)) (q (w 0x198458f49e7854a 0x192a74ac6b7194e 0x33cc1224ec584fa 0x3b161438ec499e7) (w 0x2f22778c2550ca1 0x16c2689c5971a26 0x16c2778c9df1de2 0x1ada781c9df04aa))) (q (q (w 0x2ff2293c6890a4e 0x2c7c1224bfd83b6 0x622783c6610d16 0x4440a34f0d968e) (w 0x3c7e19286769e37 0x3bfa377cb470ddd 0xb4a77fc6610cfa 0x19a441a4f2186b6)) (q (w 0x2a1a41ace93168e 0x1a2c7414a87864a 0x17fc5a38cf29d07 0x210c1694cf38d6e) (w 0x3c960048f189e47 0x1ae23c7c3f90f1d 0x3a0e1b586b51d06 0x3baa3c7c78f0d61))))) (q (q (q (q (w 0x48478e4f278406 0xe0450683190c46 0xe8c42b4f298406 0xf02796c0091e57) (w 0x18942e985d1040e 0x17fc76489509e5f 0x3cc602c89949d93 0xb4a4a8c1d112a1)) (q (w 0x20d43774f338356 0x1bbe2cb8ec91d06 0x11fa053c0db014d 0x3c9a280c0cb0a02) (w 0x14041ac48358cca 0x872764c2c71246 0xa346cb4f3580b2 0x361a6cbc099012e))) (q (q (w 0x13446b84d878582 0x36061608d809ae3 0x3b326e5c4cd1b95 0x1b3467c4ecd8636) (w 0x37f60cc8dfc99f3 0x37ba632c4cf18c9 0xa146cb4def8aaa 0x24660f589189b2f)) (q (w 0x223a740c6651d01 0x14768488f86e2 0x3cde1bc8b3a9da3 0x7ca4dbc661136d) (w 0xdc444e41f3875e 0x2ffc0048b869e73 0x1adc335849f0b5a 0xbbc29c82e90cca)))) (q (q (q (w 0x27aa5ffc37101d6 0x33fc6804f3b8d96 0x2bfe0cb8afe99ff 0x982680c4d51bdd) (w 0xdac6794261819e 0xdc42998aaa99e7 0x1ce627487389557 0x2e62555c31f1555)) (q (w 0xdac35a86b90d16 0x37be2a483429733 0xc62196c32d19ad 0x94c3194cd78cca) (w 0x2d1c52b897a9e7b 0x3cfe19f815094af 0xb5a7a0c1570309 0x1c40a34f438362))) (q (q (w 0x3d16226858a80e3 0xe5a744ce890705 0x17dc649439786e2 0x37145fe86c69e8f) (w 0xc4a6e2c54511da 0x25f45e24f498cd2 0xddc363497d8b2e 0x175c334860b0632)) (q (w 0x12b41d380f10baa 0x9127a5c54511da 0x35aa56ec37115ba 0x90c30f8c951b26) (w 0x33be1458cee992b 0x1aaa6b5c36b0d6d 0xadc16b46ab8366 0x23de23b88f69e9b)))))) (q (q (q (q (q (w 0x13827a7c6cb1935 0x351c2f88c9d19ca 0x339464d8d1299cb 0x339636485f1193a) (w 0x3a0c37783031e51 0x25f463746ef8cea 0x35c4e74c6f8be2 0x20ac2a28efe939f)) (q (w 0x1e0c16d85db06b6 0x88c3f487ef0366 0x326c3f64d138f9e 0x3bfe34888630fd2) (w 0x1fbc794c52b0d55 0x218c11187e90fda 0x344e68987cf0d22 0x4d40c685390ddd))) (q (q (w 0x1f5c3f48f4f0946 0x3c0c56f46ef8446 0x17fc0408f2f1702 0x3c7256fc597047e) (w 0x1a840908cf30c46 0x14e456f89df04ee 0x256409a87ab031a 0x1f5c03486ef0a8a)) (q (w 0x3d3c3e084a30fe6 0x3bfc5eb85970fd2 0x1f046898ce50446 0x193a13bc7b90946) (w 0x9c25046ef8c3e 0x2b7e1d0894b12b3 0x3a0213bc2770fe9 0xe045114b818a8a)))) (q (q (q (w 0x1aac3f78e830406 0x1fa43e783370a72 0xa5a511c66f0446 0x288c3e04ce581e2) (w 0x1ada511c2770fae 0x1b5c749836b0bf2 0x33c42b64b819702 0x3a4c11f8b809a27)) (q (w 0x1fa429c83370abe 0x9dc672866f0446 0x1ee43eb87c11446 0x2e0658387c09447) (w 0x1ae43fe85db0f05 0x8fc29983731d06 0x29aa3fec7fb1d26 0xc4c33e878906ee))) (q (q (w 0x2fb46b386b106b6 0x1fbc63785ff0fe6 0x14ac74986ab048e 0x19bc19b87fd0fda) (w 0x1ff60d88e668d63 0xe1474084a907a1 0x165c2ff85b50d6e 0x3c40d481b30fde)) (q (w 0x10645354c6f8a56 0xb543c482b10cae 0x91c7018c6f06b6 0x1fb474f8e930fe6) (w 0x396c51186b10fd2 0x2e0409682230b72 0x9dc337833701e2 0x3a40ba42778f9e))))) (q (q (q (q (w 0x9dc14b441980fe 0x62213bc7d70f82 0x2ba358c557012a 0x288e04a8189083e) (w 0x2e062fe839b0b69 0x31be12882490c6d 0x8ba13bc2770f71 0x9fc1224ce5991e)) (q (w 0x380e21d863084ff 0x5d435b802519cd 0x14ac0cc80e915a6 0x165c0e5894a9dff) (w 0x175c4228dae9e3b 0x20ec36083770c16 0x36be2a28f4b0caa 0x3cbe13b81fd0fda))) (q (q (w 0x1e2c0d4842719c9 0xac4334884505ae 0x190c68f4ce583fa 0xe9c117858b0bae) (w 0x213425780530a7e 0x34fa321c65d0262 0x29ac2d485a707de 0x195c32d82d11192)) (q (w 0x33945248edc85a3 0x70c635484d8cd2 0x46c0078307168e 0x33bc6a74c6b8242) (w 0xc644848de299cb 0x63432149099dee 0x6a448480f1025e 0xb5416d82b10cae)))) (q (q (q (w 0x7f43668cdb06b6 0x242649c8a968c87 0xb6c16b82b505a1 0x2426330890885a3) (w 0x175c30584450c61 0x250c77f800f008a 0x1fcc2af81fd0326 0x3d407c86dd0e02)) (q (w 0x8bc02981350262 0x7f435b85db04b2 0x96611187e90a56 0x29ac09880f90f0d) (w 0xb54117865700a6 0x242412c835b04ae 0x91c16881a90372 0x3c9c3f78377168e))) (q (q (w 0x1fcc0fe8eed0632 0x1fa42958643109a 0x175a12cc4a30446 0xe9c1e4829115b2) (w 0x19740d484af045e 0x3bfc1ad82d505b6 0x4c400780531e3a 0x96407881210236)) (q (w 0x14ac0fe86430fe6 0x9dc3e782230fd2 0x177c70142599e5e 0x228a13bcd3907b6) (w 0x6e60dc8d090722 0x9663dc82590fad 0xddc2ec86690621 0x220441d83a70c16))))))) (q (q (q (q (q (q (w 0x12aa148c4ad0962 0x1b1c41d860b1442 0xde471b8dce85a3 0xbf468e883d06f6) (w 0x3ec159888b05f6 0x1dbc4dd8d1c8c87 0x30e46e383af05fe 0x36ac6e3484d81f6)) (q (w 0x391c07d8d3d0c16 0x190c3e748a381f6 0x242612c820f0b72 0x22024ddc46d0e39) (w 0x25346458a2197fa 0x222c55f8642952f 0x1efa55fc0fb0566 0x242468e8abf1e12))) (q (q (w 0x271a12cc2590b72 0x24e44f747bf81ae 0x12b41bd89ba9213 0x24e607d8ca91916) (w 0x26ee2a280fb152d 0x1ee24e3cf3b0fd1 0x34cc13d425984b2 0xdec1398af70c2a)) (q (w 0x11041b2873b0dc6 0x371254bc5451cf6 0x12c255fc5451076 0x3fc17e8ad9807a) (w 0x30e67598cf895ef 0xf8a66dc4210bb1 0x14e43cc4cef883a 0x19f45a88db08f33)))) (q (q (q (w 0x19f459286610cca 0xe9c3058882964b 0xf8a441cca11a9e 0x7f46d74b518736) (w 0x36ae1b98e929a3f 0x22469683a519cd 0x290477f8ad302ea 0x1e5a673c19906d6)) (q (w 0x12c444087a30826 0xdac31c86b68f2f 0x198c33387d50ba6 0x1ea40cb8d528f47) (w 0x139445589cb0f46 0x3a123d1c5390abe 0x139436c47a98dba 0x2c9236cc0691542))) (q (q (w 0x9e441d48ab8406 0x2c963cb8881095a 0x14e434484751221 0x6cc0d58cb49223) (w 0x322c56c8938996b 0x3d3c3f6493981f6 0x34b611187e895b3 0x114c03f83a50941)) (q (w 0x24c67480a90afe 0x69429c8ce70542 0x32d61598cb48aff 0x339e012801f0155) (w 0x11ac2564ce9874a 0x11b46de4d538a92 0x36f60cb8eb89b63 0x37161bd81dd1235))))) (q (q (q (q (w 0x51a6e7c0df04b1 0x378e26d81151492 0x335a701c01f1e35 0x337435a8e830702) (w 0x55c215855c9c8f 0x23a444481890bb2 0xdcc1b58b471b2e 0x378a2aec77d1c8e)) (q (w 0x21dc3f98a2f14ce 0x1df626d82f1174e 0x69c3f98a2f0f55 0x7c63c814710ee) (w 0x19ac178877d001e 0xe1454084770cce 0x373c08884db173e 0x2aa3bec7ed04b2))) (q (q (w 0x1d44604889811e 0x1bc45348e989b6 0x2a0423b88e9001e 0xcc46e7825909b6) (w 0x37c63648a78efa 0x229e12c84db114e 0x216606980e310b1 0xbf41f181db19b5)) (q (w 0x161c3eb83f50566 0x12b4257853f074e 0x2e7c295819d01e2 0x2a0423a866708c6) (w 0x9643be885909b6 0x1caa3bec7cf114e 0x1dbc6d88d0504e2 0x210c23680fd1a4e)))) (q (q (q (w 0x20f412782b316b2 0x3fc57d446d9116 0x11b6159846d01ff 0x78c25286e503bd) (w 0x2cec73d82fb0ede 0x6c423683791a2e 0x2166159888b16b2 0xf8a3bec77d0fd9)) (q (w 0x163c676852308a2 0x148e36684db0a56 0x1df612c877d0346 0x20d635a88351731) (w 0x1fb2453c1b305b5 0xe94639477d8efa 0x1fa456c877c91d3 0x80c2ae477d8446))) (q (q (w 0xacc0f282fc8abb 0x2b662f8897c94cf 0x12aa57dc66b0621 0x10e47184ba78cb2) (w 0x118c32c8a3e98db 0x60427f8188947f 0x29d227fc0931446 0x290a511c31103b6)) (q (w 0x3c8435a4a438cc2 0x31e618c8cd70562 0x2d4266bc4930b5d 0x11265d084490d12) (w 0x124c5a886891741 0x17c45eb8bc90c3a 0x3c5440944939a8e 0x336e3e987c71022)))))) (q (q (q (q (q (w 0x16a60da83910b51 0x38cc7598c630489 0x318e2f886610d16 0x30e2488c5511221) (w 0xf8c2fb85770d16 0x3a2bbc52b1222 0xe92488cb47190a 0xc9c5cf866b1092)) (q (w 0x14ac26d886b01ca 0x14ac5fd88e8864f 0x155c0cc8d849093 0x318c22448e98a56) (w 0xeb407d8db68893 0xef42ec4c3983ca 0x3c7a631c623040a 0x19846194c8589ba))) (q (q (w 0x2e845e98895193a 0x3ca43e74c338be2 0x321664287d699db 0x31ca424c6631091) (w 0x2fb435a8b870cc6 0x31ce2318828970f 0x14ac3c78c4f1091 0xe246ec85ec8f1f)) (q (w 0x6cc67e8989166e 0x348456e45ed8b26 0x88611089ee9093 0x20ea627c3790e51) (w 0x282c41f882905ee 0x34865ac87c09a0b 0x197423586170bd9 0x151468dc8291a36)))) (q (q (q (w 0x349e3e086290d22 0x229c1ad85391069 0x1fc43eb82590222 0x20d669382cf0f82) (w 0x15241ed8ea70bd9 0x29cc68d83ef0722 0x10244098cdb19fa 0x1f1c35585350efa)) (q (w 0x18a43488d21106a 0x1f3a1c8c7ef059e 0xe461c8853599fe 0x3c8a2f6ccff0fa5) (w 0xacc07f8db106f2 0x282c500883e8fa7 0x2b643e987d70fe2 0xd6c2f88d67059e))) (q (q (w 0x19f43628377112a 0x1f3a41ac5451742 0x225441a8a0186e2 0x3fc10b8842906b) (w 0xacc6d887d305a6 0x1f0429c883481ff 0x95c5a142178722 0x1ebc04a819b015e)) (q (w 0x14c03480670f76 0xeb41e683d10862 0x204c545838516a2 0x85c3e382cf15b2) (w 0xe445d086890d16 0x85e29c82170bda 0xe4410b85391129 0x1fbc3558534842f))))) (q (q (q (q (w 0x27a2169c7c10a72 0x1baa1c8c8a915fa 0x195478746898cfa 0x96419b87f113d2) (w 0x19bc16780ff0fae 0xeb42ae87f08d57 0x14e406f84411522 0xdac08887f30946)) (q (w 0x151407f86ab0fae 0x1fcc6f3818d06b6 0x157650082170f82 0x1aae4f486551051) (w 0x1bae2a2885901fd 0x151407f8e7b08d9 0x11b60f28e4a81ff 0x22ac3eb86eb0a69))) (q (q (w 0x1a2c4f482450fe2 0x1ae435a85ff0cfa 0x1f043f985390a8a 0x85e16982170aba) (w 0x2862169c1e51ab9 0x1fb22aec9e90d12 0x18341694217842e 0x280454687ce85a7)) (q (w 0x1eac3c281a10d13 0x14e43f78443078a 0x3fc73343c581be 0x1c8438f8363036e) (w 0x186c3ca879d0e7a 0x23b401d88290792 0xf142a28e7b095a 0x2ad469c88ed04f2)))) (q (q (q (w 0x15b4678851b08d6 0x15141118d450ad6 0x1fbc3e086910c52 0x37c29c868886c7) (w 0xdf43a5879c878b 0x2ad469c82790c36 0x1bae5a08ae08d13 0x15a421c83c91ce5)) (q (w 0x20a46bd86890dd6 0x28fc7358e7b11da 0xf140d980ff114e 0x14e406f8363031a) (w 0x1a4431485450446 0x1ee207fc7ef0f82 0xd8e3e080ff160e 0x28043e780eb1539))) (q (q (w 0x3a0441543c58a72 0x3c3eb85db0242 0x1efc20c8b59166e 0x96419b835b0fe2) (w 0xf1416781b3114e 0xd8c0c6818f0f56 0x151407f87b90a72 0x3fe3e0866f0fde)) (q (w 0x20aa1b1c06b0289 0x19bc36b43c595a6 0x3fc2af82170d13 0xf1629c83c481ff) (w 0x1fc202ec05d17b9 0x14e454646eb84b2 0xdc454e473d86e2 0xe423c2c53901d6)))))))) (q (q (q (q (q (q (q (w 0xe4672588a904e2 0x3c0c737860b0c99 0x1ebe2f8859715b2 0x19346aa82a5194d) (w 0x20a43d587f1178a 0x11ac69c860b0886 0x3fc2f882230a36 0x10c42b585071a26)) (q (w 0x146e34885450ada 0x186e36082790c35 0x1a223ddc6551076 0x146e2af82170a36) (w 0x146e28d85451a89 0x1a2636f87030321 0xe142ed81a90b6d 0x19c5298637043e))) (q (q (w 0x1e6c3dd47d38536 0x129c3cb48358ec2 0xf545488061075a 0x20ec32a86c104f2) (w 0x129e231849f070a 0x1e5e39186ff0321 0x356c78884a70872 0x118c235849f070a)) (q (w 0x1a266d88688894f 0x6fc3d7863f0ba1 0x6fe2cb87f30d22 0xbdc34480610435) (w 0xe1478881bf157e 0x165c5e285af0352 0x12b41d383af0fe2 0x37c25384ab1052)))) (q (q (q (w 0x85c3f985f10a72 0x4ac28d80ff0abe 0x85c3378edb0f82 0xf420dfc5450abe) (w 0x20a41d6846317c6 0xdc474a87d6894f 0x165c12c89bb1986 0x15142f884a70fe2)) (q (w 0x146e29c87b90fe6 0x1b641d680eb0dd5 0x1a429c851b128e 0x6fc27287c10f72) (w 0x3fc2af866f0946 0x19645ea84b081ff 0x13fa0dfc829075a 0xc7448f44ff854a))) (q (q (w 0x20f40db8a968a37 0x3ae231fc2b31116 0x6543d580df19d6 0x15ac07f84430a0e) (w 0x116a344c56d0862 0xa3c32780930132 0xa8c0fc861f0bee 0xddc29c8b991926)) (q (w 0x3fc2af87f1157e 0x1efc04340999a0a 0x7e41b58a4102ea 0x39ba043c53903fe) (w 0x182c31c861f06d6 0x10cc235883488b7 0xe9c54884ab0872 0x37c043845b0bae))))) (q (q (q (q (w 0x34143f880990a72 0x1a240c6862901fe 0x2665ff87ce810f 0x20a441f81db14c5) (w 0x1f5c68f87f11416 0x1d9222dc20f10ee 0x195423587191bf2 0x3fa0dfc829037e)) (q (w 0x18fa22dc08708b6 0x1f3a31fc7ef0d22 0x37c31f8867111e 0x15a4283818d041e) (w 0x116c34487f30882 0x250c007463f81fe 0x37c35d81111b76 0x18fc10788770fae))) (q (q (w 0x18fe344818d01fe 0x20f4445824f152d 0x21c34882b30fe6 0x280460287ce810f) (w 0x18fc11180870fa2 0x10e4548408781fe 0x220c41083ad037e 0x83c3f1853901be)) (q (w 0x116c043863f01fe 0x1a2675d87d688b7 0x37c54883a7075a 0x116c22085690a0e) (w 0x21e07f80870c7e 0xe6222dc0fd1ca1 0x18fe1e983cd002a 0x3472043c545010d)))) (q (q (q (w 0xf41d6871d00be 0x1b6604387b88d77 0x36c425882710d75 0x3fc1078ca91916) (w 0x1aee2a286d901f6 0x1aec07f820f037d 0x21c37541bf9a8a 0x6fa375c545037e)) (q (w 0x3ac3d141bf8a8a 0x19bc25187e319fe 0x1f84375808701fe 0x6fe36c86bb037e) (w 0x6fc31486d719fd 0x6fe375855f0cde 0x1c7629c80eb1b79 0x1bac45d8545037d))) (q (q (w 0x1aec3eb41bf81fe 0x220409684a68dd7 0x7d4518860b09ca 0x329a253c2ad0946) (w 0x2e343d08aff0c8a 0x2e6407480d7001e 0x14e415684a71d72 0x157c33787ab0fe6)) (q (w 0x63c0c6808701fe 0x6fe37586d9037e 0x1d1c01c871b03dd 0xe447258881162e) (w 0x1b5c29c860d0aba 0x157c33781bf0c52 0x1fc435d80ff041e 0x22ec04382590a8a)))))) (q (q (q (q (q (w 0x16ba043c0ff0dd6 0x116407fc3f907ea 0x212415186ee837f 0x129e67687ee8723) (w 0x33fa2aecc390fe1 0x3a7c10b46458d9a 0x30e43dc46bb810e 0xeb44b946d98fe2)) (q (w 0x148e43885228dd7 0x1aec3e086cd094d 0x1a45ae8a8a894f 0x1f0425387cf075a) (w 0x14ac04385230f72 0x1aec32286bb0d9a 0x21c3f644a78fe2 0x129c36b82168a47))) (q (q (w 0x37b43f742178cde 0x40442b46bb8fe6 0x17242c881e707b6 0xe141f3841b1a32) (w 0xeb43758d15128a 0x215a080c60d1a72 0x161c56f843111ea 0x4043dc84db033a)) (q (w 0x37b468c87ef0b22 0x18341d686ab0a7e 0x129c3e087f10fe6 0xc62080c2170a56) (w 0x194c0ed86c306ee 0x278c68c85c901e2 0xeb450787d70582 0x1f043f887f30c1a)))) (q (q (q (w 0xc62080c4a70202 0x10c18c42178242 0x4044748576894f 0x291a35dc6bb0a46) (w 0xed44f146ef95ae 0x112473c43b581f2 0xbdc2e444498a56 0x3a7c224471b93c6)) (q (w 0x1fcc306871a8e8f 0x40435d8747075a 0x374a3d1c523010e 0x1f5c30685c903b6) (w 0x1aec3a383ad0fe6 0x1e8c3dc80870202 0x1fca3d1c52306ee 0x40435d87471ba2))) (q (q (w 0x1d1e29187a3010e 0x278a224c6cd0891 0x363c3d1c83f0d7e 0xf4a3d7c3ad01f6) (w 0x1c9c36e843b00be 0x1b0c13881ef0e2e 0x34e468c85c90ca6 0x1fcc306841b076a)) (q (w 0x83c1d68d150f5e 0x371a0f7c5230892 0x24421dac0fb0f46 0x3afc18d80d906de) (w 0x1f3c3eb8c871b0e 0x1d1c0f783ad076a 0x4063f881010d76 0x7be1e286631635))))) (q (q (q (q (w 0x402031c29b00c5 0x1cf2043c0870efa 0x112604380e5032a 0x1aee35b8aa305d9) (w 0x191604386450a45 0x1e1239ec33517fd 0x21c3378cff0b06 0x1ada224c5230892)) (q (w 0x19ac1b886bb07fe 0x14ac5408b9f0cc6 0x148c3228449010e 0x85a224c08701d6) (w 0x6745da4217840e 0x11845cf839d001e 0x148c26d80e5064e 0x11241078087110a))) (q (q (w 0x112c1c843278f72 0x1124043852b0aee 0xe4629186cd0202 0x14c032857f0f55) (w 0xe4467f80fb0266 0x148c0438449064e 0x1c7c76886e68aef 0x17c49c86bf04ee)) (q (w 0x106c42681311c6e 0xdc40f7427781f6 0x21c2958cff0b06 0x1f5a0f7c3910a46) (w 0x198c1e2457f8f6a 0x7bc0c68a8106e2 0x21c291857f0aee 0x3b320f7c3910892)))) (q (q (q (w 0x3c13b87d70242 0x36407687ef0fe6 0x16e4193839103de 0x112410780870202) (w 0x7f418d8dd483df 0xc9e2d682ec84ef 0x16b435b43918d6e 0xf8c63183711206)) (q (w 0x11d41cd83a1001e 0x2e7c331866b08ee 0x1a4426d80e510d6 0x1126167852b0b2e) (w 0x21c224866f0e79 0xbc408081ef0a46 0x14ac1b88c0e8aef 0x15fe291808703de))) (q (q (w 0x1c743df8bcb1e4d 0x74c03187ab034a 0xb041b882ed0352 0x1b343e087d70fe6) (w 0x112429587b90afe 0x4040f78523010e 0x112604380eb0aee 0x8ba1c8c3710721)) (q (w 0x91452488450502 0xb14161800f1322 0x3ac1c88eac8aef 0x38cc78e89b70aee) (w 0x165c0e48b810a56 0x7bc2918449010e 0x1b243fa40878202 0x7be35587f28203))))))) (q (q (q (q (q (q (w 0x1fba1c8c0870fe9 0x137443687f11b4e 0x7bc3f844498722 0x1fd443081ef8a8a) (w 0x21c22485238202 0x112464287f48893 0x1f02224c0870a46 0x31e2224c4490db2)) (q (w 0x14e45cc83810d5a 0x6cc2a28a7503b6 0x15de1d687ef0fae 0x15dc3f985450d55) (w 0x11243e080870a46 0x11263e787f10fda 0x21c2918c9b0721 0x21c2918cff0892))) (q (q (w 0x148e26e834e8893 0x1e6211bc2371b79 0x33fc12c84dd01be 0x20ac1ff86ba8aef) (w 0x2bbc25086630cd6 0x3ac5ff83710ce2 0xf122bfc2590a72 0xe1406f81951e02)) (q (w 0x37c61e84a10cc6 0x1f3c26e87ef0a72 0x15fc1c887c10a46 0xe442bb83910892) (w 0x4e412c43c58892 0xe441e286c919fe 0x6942c543918892 0x11260d98be4878b)))) (q (q (q (w 0x231a291cc71062d 0x3b452c44b5896a 0x11cc26684c28aef 0xddc29f86c68aff) (w 0x4c22d6c3171b9a 0x1874541464581e2 0x1aee23184ca8d5b 0x121a36cc47309cd)) (q (w 0x1b24249471d91de 0x1cf60ee8e1a8927 0x1d1e2ab8c0b0b0d 0x1df65c4840d174d) (w 0x187425d8a030781 0x1e162e985d5062a 0x1faa3ccc1eb14c1 0x13c10447a39a0e))) (q (q (w 0x4d23d7c5d30ba2 0x147c61847b580ca 0x1f8e04387ea8fa3 0x2dd41e948218fd2) (w 0xacc70248358266 0x4d416a803100be 0x13c18c483f825e 0x1eb603287ac9093)) (q (w 0x1a44e1826b043d 0xe3459c484d8366 0x216658a821c90af 0x5c40b780210115) (w 0x16cc33384c28043 0x1f462a787d08117 0x1b1a436c5551cb9 0x47c00748778c26))))) (q (q (q (q (w 0xc4a447c1271107 0x2d1c0928319044a 0x22ae36b86b8844b 0x72c2d9801f045d) (w 0x23a61af8f329177 0x23be0e98a511295 0x2a7a47ac50b07b5 0x122c2438031002a)) (q (w 0x2fa2018c12f026a 0x88c3ec491181d6 0x43f549398fb6 0x1f4a4dbc8211287) (w 0x1e4c2f749c3888a 0x10fc55d45ef8e56 0x1d341458d4c887f 0x3c7a3a6c23f0406))) (q (q (w 0x23fa3c9c4df0d9e 0xfd46a848ff803e 0x21c3fd4a0b87ba 0x18243264a3f8446) (w 0x294e04687c49483 0x112622486591af1 0x298e2d98c0d0b5d 0x161a540c5f11789)) (q (w 0x14b424c4a8d8a5a 0x2a761f68aca952f 0xf32187c30f0a99 0x16d2551cb890756) (w 0x104444c4abb8bfa 0x7b41d885c8957f 0x2b2e234848683db 0x132404d84290305)))) (q (q (q (w 0x2b4e21481888137 0x14c56bc44307a5 0x2bfe20e83c295fb 0x18346238b9713c5) (w 0x2e061ad8cba93c7 0x20da595cb2b0539 0x10ba5c4c3870bc6 0x1b54339442f8a16)) (q (w 0x2e7e29684a0972f 0x2e1a5d3c3f70b11 0x1e7c3c7858f02ce 0xf74312458f8a56) (w 0x153c28e85888f1f 0x244629689108f3f 0x163a5c3cdeb0781 0x22fc2d2458f899a))) (q (q (w 0x49452b48bf8a0e 0x135408988c297ab 0x2e2628a8b889187 0x17542e882870c49) (w 0x2f96267849c97c7 0x32da5f4c5110ad1 0x301609d835f036e 0x35a42da825b140d)) (q (w 0x302e26f8f1e940f 0x12aa54bc4d9152d 0x15a2255c46b1c3e 0x2e7a606c4410a82) (w 0x153c60e4b9f89b6 0x12be32a84ae981f 0x30c634c865512b9 0xba208ac115001d)))))) (q (q (q (q (q (w 0x23ec16c4c3d81ca 0x199435282e885b3 0x10e4289856e8d4b 0x318e1dc86ac91f7) (w 0x2a24acc02b12b1 0x16ba211c0b10846 0x15646344c718be6 0x2f962398be498f3)) (q (w 0x131c27a842516a1 0x130a642c4731652 0x1322643c5d10856 0x4ca649c4270856) (w 0x20d265bc0570072 0x247265dc53f00d2 0xee44f8404b8096 0x336e2948eee93e3))) (q (q (w 0x1cf236dc0570db5 0x654130473d86ba 0x5b41a5817484c3 0x33ae1f383988697) (w 0x31a2676c4351df9 0x1b3c2c24cf18a9e 0x135c1a74cfd8896 0x344e292849a9a0b)) (q (w 0x126a5cfc0df173d 0xb6a68cc47701b2 0x35d268dc24b0492 0x7c4c24d1d8aaa) (w 0x2e7c5da814f0936 0x131a4c2c1a30a5a 0x28cc2584bb5821a 0x306a519c0fb1b5a)))) (q (q (q (w 0x36c0a34c1b8736 0x2df622a8b7c9a43 0x3532313c72d0c4d 0x1cb625d874d140a) (w 0x1d36091811d001d 0x372c2c74d279652 0x10c44a2458f8d96 0x17240ed89e29aa3)) (q (w 0x2e7428b869893c7 0x356e0928a3c9aab 0x2cda6c3c4291be1 0x365e2f08a190492) (w 0x16c42d983ff11fd 0x17c1ea48ff8396 0x36de1df8bf09b5b 0x2c4a280c50106a9))) (q (q (w 0x32626ddc37906f6 0x11043184dc78bd2 0x25be30f896e9b9f 0x2e1a6e8c2990c6d) (w 0x165c54185d3009e 0x174c0278940970f 0xd544804dd38ba2 0x37560aa816a9203)) (q (w 0x2fc26284fd0cd9 0x31433640bf8176 0x126c24e84f9190a 0x2fe2cb8473017e) (w 0x2d4427cc5f31791 0x378e00580be990b 0x1b7a6f3c1250995 0x31a26f5c05f00ae))))) (q (q (q (q (w 0x130a634c4d70226 0x14f46f6c4cf08e6 0xfde1fb83e1083a 0x1ad229ec7510c7d) (w 0x1b1231fc6b70c72 0x104c1e6461b8c36 0x37c62a384330d82 0xeda035c06b1111)) (q (w 0x38161e683d5006a 0x15a25eac19717a9 0x21f270dc5470866 0x28dc19d869919a6) (w 0x35fa669c67f1066 0xefc2634e318b2e 0xb2408f83149c6f 0x230606f88c09c8f))) (q (q (w 0x3052427c0e9109d 0x213a418cc231062 0xe6c5b64c239846 0x39760918e369ca3) (w 0x5745604e6788e6 0x39ae12785aa82bb 0x21f413c8e7b06f9 0x1d843a4867f0d8a)) (q (w 0x39ce55787648e93 0x30da73cc5251de9 0x20c45b34c37831e 0x20c623984cf17f6) (w 0x1892742c0670321 0x165c7194e958516 0x9420083a29c67 0xe342ee8bf29d3f)))) (q (q (q (w 0x131c061816c97e7 0x1df2061c47b13ea 0x95c13f477d8816 0x223409a4257868e) (w 0x27d6751840684ff 0x2902255c4ab1ae5 0x2d6c64a83dd083a 0x2f0c3348b6f0546)) (q (w 0x1ba2520c32913a6 0x1ba616082e90612 0x80c506828b0631 0x165c66885d496b7) (w 0xba264ac47b001a 0xc161608347060a 0x3b2441782e31c81 0x11dc331800b0b2e))) (q (q (w 0x174a063c0c708f6 0x3040638305192a 0x47c1e040c18b2e 0x174c18c8427018f) (w 0x19b41a9800d0baa 0xc162cb82c10182 0x20bc1a3c2e51341 0xc1437480d90176)) (q (w 0x19b41aa834d06a6 0x30616085970182 0x16c413180d505d9 0x165c1018245039e) (w 0x3a52182c0c10582 0x91417285b10bea 0x2ec5ad8319062a 0x175421380c10582))))))))) (q (q (q (q (q (q (q (q (w 0x2ee2cb83050ba6 0x73c2d8826305d9 0x9140638b5a84c7 0x174c21380bb04c6) (w 0x3406083050baa 0x296205dc2c10b2e 0x29a2060c1d31342 0xf84176824508fe)) (q (w 0x16c41e089a10bea 0x16ba063c00903a6 0x17c4783863f1d52 0xef45ad862506e2) (w 0x81c2ea85d3009a 0x3c2cb8cc30582 0x26844d643058176 0xb042cb830503a6))) (q (q (w 0x332c00087fa860b 0x1fda374c7eb0fea 0x912374c6e9060a 0x98c176860706d2) (w 0x16cc2d889a1073e 0x81c00781d3018e 0x165c2e985d1141a 0x98a063c0bb0582)) (q (w 0xb042cb81cf1342 0x18e431d8584905f 0x13dc1ef83a30b5e 0xd4c336847f09f6) (w 0xc7418c84e30dd2 0x280c0268a05063e 0xb042cb82070baa 0x3c063860b0176)))) (q (q (q (w 0x26b641782450176 0xf8c27d84f70b09 0x187431c863b0cda 0x1ba42718607069a) (w 0x268418f839f05da 0x74c06085b30b62 0x165c12289ad1b02 0xc14063860b0582)) (q (w 0x38ac2ea40c1905e 0x304101862316b6 0x30606382c10b2e 0x11d45a88c7107c5) (w 0x13418c83530cda 0x91416085cf0782 0x3042cb8b1f1782 0x74c00740c78c3a))) (q (q (w 0x3a1a9c207060b 0x81c1a984e39296 0x2ec06385d506a7 0x138a063c0c10b2e) (w 0x174a271c00f03a6 0x30405d859706a6 0x1345ad8a0486a7 0x165c27182070baa)) (q (w 0xd4c06080bb0582 0x138a060c353018e 0x39fa063c5970176 0x18743034353877e) (w 0xbb42d883e306d2 0x3c0148953073e 0xc142d944fb8b2e 0x20bc12288eb09f6))))) (q (q (q (q (w 0xb042ea85d10406 0x3041a980c70176 0x1aa430343058b2e 0x91433682030faa) (w 0xbb41f188eb08f2 0x16cc2d889a1073e 0xb04417800f03a6 0x165c1a980c70176)) (q (w 0x2ee06083050772 0x2aea060c4791261 0x31e0e983e3073e 0x3a016c0e70059) (w 0x154469d43059c8e 0xdbc17644fb82ae 0xf8431245cf839e 0x88c3e2463b8d1e))) (q (q (w 0x2a1410e46a98f86 0x2d442d746e98f4a 0x200c111880c8f4b 0x10142008bc88f8b) (w 0x20be4788a04901b 0x2e42458c2c71161 0x344454048f18676 0xd8a498c5f11792)) (q (w 0x26341744363821e 0x35224c6c2ef03a6 0x35142b5856d0a16 0xbec76782fc935b) (w 0x1c9c23384889407 0x33c46a14a0d8eb2 0x24bc1c58e7094b3 0x28243948a9d0dca)))) (q (q (q (w 0x366c6e0438b8c32 0x15241c584a50572 0xeb4419876f0dde 0x11ac1c544a59472) (w 0xde435f8db11052 0xe2e1d68a39094a 0x2a7449783eb198d 0x1bbe13c887c894b)) (q (w 0x5540c3476f9066 0x29a62aa8d5a9473 0x57255dc55918d1 0x684053415d8596) (w 0x1ac60cf86b0814f 0x303a477c0ed11dd 0x11ec5da4b5b88f2 0x230626d88c09723))) (q (q (w 0xfda5dac3b9190d 0x65c52b43f7883e 0x24262cb8908883f 0x2d7a505c3ff1415) (w 0xa47014a57871a 0xd2c12d817496bf 0x35a41a5425b9906 0x9f43d74c0f9896)) (q (w 0x197a13ec64d0ba6 0x72453c415f82be 0x186a53cc5971d5a 0x3a343ce83db0a92) (w 0x237412889069897 0x19fc6aa4c6986be 0x1a72391c7230eee 0x13a434e4c878a22)))))) (q (q (q (q (q (w 0x10e471a46818d02 0x15c56486e6992b 0x5d2564c13500be 0x1fa2663c53306e2) (w 0x33463fa89439286 0x344619e833b05f5 0x31344038c391025 0x74c1d080ed17ca)) (q (w 0xf8c1de86ac9a77 0x2fb26a2c59718e2 0x35c6244bed8d9a 0x7244aa827c9893) (w 0x2f245e2859703a6 0x3526194867884fb 0x2e9e2aa8ba71435 0x289c0a680451a39))) (q (q (w 0x44c46184d5033a 0x88c04387fe9a3b 0x356e2aa85869aab 0x161a6b4cbf5061d) (w 0x21f26c0c44d0aa6 0x912206c40f081a 0x103e33482c70d26 0x172613882790b91)) (q (w 0x19da349c1951e81 0x20c2195c7cf0656 0x33bc50d46778a5a 0x12c7824ba7974e) (w 0x283650683b69b37 0x2f8a673c09519cd 0x55c62a4dc18782 0x380e333891c98ab)))) (q (q (q (w 0x368a3c2c1fd0f09 0x2f8c48e83dd0012 0xf0448e4e2b8b2e 0x390618f86789c6b) (w 0x16c474f81c50695 0x303e2cb8c0f1792 0x8142eb8049051d 0x11d428e886a9ce3)) (q (w 0x15145de8dda8a3b 0x3447714bbd875a 0xd8a73fc2c101c2 0x11a41a143638336) (w 0x3a36245848708ce 0x2c82751c2c10629 0xfc454f4b218a72 0x3a9e1c6848b1af2))) (q (q (w 0xf6c64c86f90205 0x3aa632e846708d2 0x176097805d0269 0x99613284050c11) (w 0x10162f48dd911b9 0xf52304c5450edd 0x29f21c4c38913fa 0xe7425049fd8752)) (q (w 0x2d0e1558b4294fb 0x1a62425ccdb1095 0x16c460785db0a0e 0x66469381cb1342) (w 0x303e2cb84d30d22 0x2472574c65b15d1 0xf6a6eccd931492 0x23c434e4ac99592))))) (q (q (q (q (w 0x2712478c67f125e 0x383438849c58102 0x3ae674f82669c1b 0x1a62038c0db00e1) (w 0x3aee289856907d6 0x3b2621c83871c29 0x196417e8b750b8d 0x87a2e3c65d08c6)) (q (w 0x37425bac015002e 0x3b3e64c8dd18bca 0x1aea76dc5431739 0x1aee4d78d79074e) (w 0x348276cc0f71db1 0x44c693833100ea 0x9345954d219a02 0x3b5a595c6310c6a))) (q (q (w 0xd62569c11315a6 0xfb44c143598d1a 0xed61d683b49307 0x1e7a76ec5971781) (w 0x125c177479f899a 0x1b344664497949a 0x52403b8330919b 0x260c44c4eed828e)) (q (w 0xb2408f83189ddf 0xf8a77ace31001e 0x38dc0074c85990a 0x3bfe2948a7c9dfb) (w 0x31da71bc1171c6d 0x3a63bc2c1063a 0x2532780cd1917f6 0x18f47814f058b82)))) (q (q (q (w 0x3c0e5578b628c7b 0x222a42fc85f0c95 0x210e07980f71086 0x79448d8a6706f2) (w 0x15462a88c549e0f 0x18640f5891904f5 0x2aba0f5c37b04e6 0xd74588427384fe)) (q (w 0x34441388ef884f7 0x1b8248cc2fd05f6 0xacc42a82fd04e2 0x2c4615b8db88dc3) (w 0xc5a62ac873090d 0xb6a6dcc0430082 0x3c3e1af88dd04a2 0x37a26aacd551015))) (q (q (w 0x1c843a24de98a26 0x16c41cd86068e8b 0x75478ac597189a 0x1ebc5028e2a9e37) (w 0x3c7e33986cf0b2e 0x8fc790c6250f5d 0x302794c6071e47 0x24c45d04f2f859a)) (q (w 0x30ca76ace331daa 0x374c3274f339262 0x3ba60158ee89ba7 0x277a2c0c5811ba5) (w 0x181c1d185b103a6 0x8141e083dd11fa 0x1ebc2e985d1047e 0x1340c44f418b2e))))))) (q (q (q (q (q (q (w 0x3a546e4828d1e97 0x1e127a8c427140a 0x165c58f8323081e 0xe842018bc8881f) (w 0x1e162cb8adf120a 0x238e2cb88e3001e 0x3352482c6d50ce9 0x181c4ef4adf9de6)) (q (w 0x32843968ade9de7 0x165c19181fd19b2 0x3d4e1848c928e5b 0x2ec6a58ad91279) (w 0x17cc163896495b3 0x3bc24b2c9df048a 0x17d40e885af12aa 0xc94270896312ca))) (q (q (w 0x2c7c05d86750ce6 0x165c56c87f70cfe 0xb2423d8bf892ab 0x25962cb835312a6) (w 0x25946a5cccb0fd5 0xe8c12083df0d1e 0x16bc2d889df0056 0x182c2af89550c72)) (q (w 0x2ec2cb8bc30c3a 0x1fa456c87f70a22 0x103e2078cd892ab 0x2f0c30584cf1a95) (w 0x352e2cb84930fee 0x1fac1a980bf12a5 0x16bc2d883a11996 0x1fdc6a586730c72)))) (q (q (q (w 0x182c4aa8493190a 0x165c5e1840f0c3a 0xc2426344938fae 0x25563058cca92a7) (w 0x9643fb85971786 0x1b526a5c0bb0256 0x31ec3f486750446 0x157c6a587b9064a)) (q (w 0x165c3c78bc29a97 0x121432a89628f1f 0x368c288838503a2 0x7463f487f711fa) (w 0x7460e889511e55 0x25464ef85db0c61 0x2f0c305878f03a2 0x1fcc05d84410b2e))) (q (q (w 0x8fc4a841d18e5a 0x2ec396844103a2 0x1fcc2cb8bc30c16 0x277c2ed8dce83a3) (w 0x1fcc3058597047e 0x1f5c24981d08f1f 0x2ed43c7862483a3 0x744267847319b2)) (q (w 0x1f5c05d8d4b0fd6 0x74624985971786 0x7541ee80091b81 0x2f2462688fd04be) (w 0x134c3f644938b2e 0xd2c0c681348f1f 0x9c64187b900d2 0x7542cb88fd0806))))) (q (q (q (q (w 0x27745e48c4d04be 0x1f4212fc7c10176 0xf8c3f686cb09a6 0x97c1dc8bc90bfa) (w 0x1e3c7a9867884bf 0x97c2ea85d117c6 0x33c436a425f8b2e 0xe7c1f140c18182)) (q (w 0x904430868e873f 0x11ec1ff866d13be 0x2d441cf800f0746 0x19cc33c83010182) (w 0x49412f80bb06a6 0x165c2e883b90ba6 0x281455e40c18f1e 0x16c44ef8965047e))) (q (q (w 0xf8a47ec0bb0b2e 0x23f41ff895198f2 0x494060878f1926 0x3063eb81d104be) (w 0x19b423f800b1b45 0xc041f0825f91c6 0x2424312863b17a2 0x3bcc11f8241140a)) (q (w 0x2ec33c85970d96 0x96436a48fd8ce6 0xffc47e4965900e 0xf744718da291fb) (w 0x2814312863b17a2 0x277c015823f0482 0x259436588fd0b62 0x2ec63386730b2e)))) (q (q (q (w 0x23f605d849291c7 0x259612c86cb100d 0x3bcc120868f04bd 0xc041e083dd07c2) (w 0x238c2e985d1040e 0x19cc33c896511fa 0x97e05d859718ce 0xc2c33a85830311)) (q (w 0x19b4185c301061a 0x2c120847f0d1e 0x10a421283a31de6 0x372424983dd07c2) (w 0x81c2e880bb09b2 0x2fe2186c5970ba6 0xf842478ef312f2 0x165c157849307ba))) (q (q (w 0x1b5433a830109c2 0x174405d825f061a 0xabe2cb85d3040e 0x2fe2180c4271b91) (w 0x2c31d847f0616 0x10b47798da30482 0x80c1ee83e10856 0x2ec2cb85d517c6)) (q (w 0xffc779420389b2 0x80c502823f13be 0x80e05d85970926 0x277c77983ff0925) (w 0x80c3f6430b847e 0x744060825f055e 0x137c48242038fae 0x30412f8203064a)))))) (q (q (q (q (q (w 0x201a101c7d703a2 0x137c63d87e90446 0xc3612c87ea855f 0x30412f8203055e) (w 0x3063eb81d10176 0x351c6198cd715b1 0x80e2cb86c90be2 0x1ab212fc4d90fd9)) (q (w 0x148451c83e30852 0xd2a157c57d0ae2 0x1fb45a382af0332 0x17d46418027048a) (w 0x2f246268a6318e2 0x80c2cb8b1f0176 0x16c47748ef0855f 0x66405d834a884b))) (q (q (w 0x17cc6d98e9f0406 0x2ec36784250bea 0x13dc5fc42038b2e 0xd340b5434b8d1a) (w 0x15f41a5847f1246 0xb1c00585010406 0x17cc1228db30746 0x1b3c74f84250bea)) (q (w 0x165c58f80bb09a6 0x80e12f82af0fda 0x80c157cc290fd9 0x3060e887d70182) (w 0x1f5c060840f0e59 0x1e2c25d8ade8183 0xc8c18883170cd2 0x37820e8ccd903fa)))) (q (q (q (w 0x281474a842b03fa 0x80e19181d10516 0x1812188c30d0da9 0xe5c173849504aa) (w 0x95627086d50622 0x5ba077c0ef0fd5 0x5ec635800f0036 0x19a463a81210236)) (q (w 0x160c0e882570646 0x9546858cd90af6 0x3364685832304ae 0x19a43308e9507ba) (w 0x7441458a050f16 0x1af2101c2030182 0x80c6b282330082 0x1e2c3348c7503fa))) (q (q (w 0xc8c0e8828b140a 0x1e2c3348c750222 0x744191828b140a 0x6c00c816a8407) (w 0x5ec0bb8c6b1dc6 0xc8c0e882570236 0x6c6b286bc8037 0x211402681fd0646)) (q (w 0x7f410188b71a9a 0x1efc007401b8646 0x6c3eb416b8832 0x26044738eae8037) (w 0x3ac25041778fbe 0x1514064889882f7 0x14c46ad40c98836 0x12a0e8c1a508a6))))) (q (q (q (q (w 0x154c4f884c90cce 0x397400742038772 0xc4619287b884ab 0x15540928a590b0d) (w 0x1fbc2ee8782872f 0x18c3d5440f8182 0x6c20787c080c7 0x3ac4ac8bb6881f)) (q (w 0xc7c26c8ca50a5a 0x48452a44198582 0x1fa2213c921084b 0x26940d487ef1072) (w 0xc7c16084270832 0x1f5c060840f0f9e 0x11243f4440f8036 0x21b2213c7cf0833))) (q (q (w 0x1b2c213880909a6 0x3043e08ce304b2 0x103c3fb87d70036 0x1f5c00d80c11556) (w 0x109e20787f70d96 0x1faa20cc4190fdd 0x1fdc21383910b1e 0x103e00d80c1081e)) (q (w 0x26d444e8425001d 0xc7c1608a351356 0x103e20787f2884b 0x2a9a213c88f1df9) (w 0x2fec213448f8daa 0x133c2398539139e 0x125606b8b568927 0x10bc28986950191)))) (q (q (q (w 0x17741ae835f13f6 0x6cc12c87f71526 0xc943f987ef0fd6 0x3043eb831f0f9e) (w 0x2d9a064c01b0f82 0x10643e044f78a72 0x6c298c0c10a43 0x124c3eb831f0f9e)) (q (w 0x109a2b8c7d70192 0x15ee5b38bfb01ae 0x1fdc0d985dd13f5 0x141c2bd457d8fde) (w 0x106426784730afa 0xc7c3e787f30182 0x1f043eb85710192 0x29426340c98036))) (q (q (w 0x135c09b83170cd6 0x6c3e041378232 0x2e440528e468ae3 0x3c10388c68af7) (w 0x2942644427884e 0x15f608c84d71b9a 0x289c2be8179026d 0x135c08c857b084e)) (q (w 0x4de3dc87d70192 0x1f3a213c4930fd1 0x123c20c8493811a 0x1f5c58184270946) (w 0x32409b87f3081e 0x22e209bc5710182 0x235c10f826b007a 0x6cc220806907a6)))))))) (q (q (q (q (q (q (q (w 0x123e06087ee884f 0x2a4c1ae835f084d 0x1fda213c7f30b72 0x1fac09582cf04b2) (w 0x109e09b848f084e 0x1ee21c8c3910fd5 0x1fa4064848f93b2 0x88c3f540c9884e)) (q (w 0x1fbc6c584278fee 0x3043f981370192 0x4de1c28a248193 0x6e00d80c90f81) (w 0x1f5c00d84250f9d 0x6c20787ec8037 0xf7422586488037 0x27b400d40c99b92))) (q (q (w 0x326c0608418881f 0x6c36783750f9e 0x34bc29f887c884b 0x1984333855107c6) (w 0x175c2ea860b0c3a 0xc0406445718332 0x4fc09440c98d9e 0x1b3c33a86731856)) (q (w 0x1094094c0090016 0xc8c35443018036 0x326c5e98c2b0252 0x3242b841298d9e) (w 0xc2400480c10ce6 0xc0409487f70d9e 0x3263eb840f0036 0xc0c0648217001d)))) (q (q (q (w 0x1f5c4f6811b060e 0x1482064c7ed0036 0x32451484d319aa 0x1b3c1ba87cf1936) (w 0x326060801b0fda 0xdd43e78c9b0a61 0xc8c00d87ed0d9e 0x2902064c7d70192)) (q (w 0x342c3eb41298c3e 0x3240528952842f 0x133c29043018fae 0x1f3c10b86730607) (w 0xc1e06087d706ea 0x19d419283750619 0xc1e18387f70fae 0x1faa207ccb70f51))) (q (q (w 0x19cc10b80c10606 0xc0e3eb83750f9e 0x3c0088bdd1649 0x36bc30d82070f3a) (w 0x27f4212c5450b72 0x1fa403485319266 0x3c4c301867f0c52 0x3243eb83070606)) (q (w 0x85c3e043038036 0x24cc21242178606 0xc1e4578bfa8607 0x109630e83b90bad) (w 0x12561838495001d 0x81c6db8daf0fd5 0x30420c8671092a 0x85c3eb831f0f9e))))) (q (q (q (q (w 0x25543f542078192 0x1fdc33384731786 0x1f3c20c80c90d92 0x6c10b87d7063e) (w 0xc0421244958182 0x81c20483030fd6 0x19c43e78419092a 0x3043eb8629063e)) (q (w 0x85c36487f70cfe 0x1faa103c0c90036 0x1f5c31489d30a62 0x32436487f70cfe) (w 0x81c00d821700d2 0x2344ab86788603 0x81c18085210f9e 0x4ac064855f0182))) (q (q (w 0x347c3f54207841e 0x1f0419180c913a6 0x3382180c7d7040e 0xc0e3eb80c90abe) (w 0xd4c3208d65001d 0x85c064801b1786 0xc7e3eb83231c8e 0x3c45b86411ac9)) (q (w 0x336463a889b0976 0xc0c723831f0cd2 0x1f044e483230602 0x6c10b87d7040e) (w 0x27743f542078256 0x1ee44ec87e91352 0x1fbc3fb82070622 0x1b243eb80c90182)))) (q (q (q (w 0x247a00dc01b042e 0x210466040c181d6 0x26ac2d785b10a02 0x2f0430f8639048a) (w 0x30a418540c98b2e 0x6c17884df1e3e 0x2c79742078b2e 0x24741ee8f2c8017)) (q (w 0x85e2cb8a050c4a 0x191a180c6cb0ce5 0x29e47568c59003e 0xbb2181c597117a) (w 0x3a92185c2c501b2 0x245a18fc14700e2 0x133c24c44958bba 0x22bc53e452188e6))) (q (q (w 0x23fc53c453187c6 0x142c2b445718b2e 0x15f60e484968af7 0x13dc4e780e9001d) (w 0x181609d8e228b1f 0x144c66586150c26 0x19fc22085690a16 0x1ee231dc5dd0a8a)) (q (w 0x6a320c7e913aa 0xcb2323c6411a0e 0x19043f687b901de 0xcb63d187f681df) (w 0x109c3f5864701dd 0xb2c5fc40ef8c82 0x276c3dc42cb8d16 0x83c337887b01de)))))) (q (q (q (q (q (w 0x190608b800e81df 0xbc46e98579170d 0x19cc33a85970036 0x191e43086728af3) (w 0x2e7a324c7ed09be 0x273209bc1b3026e 0x1d1c791466d89be 0x165c3c2885b1e36)) (q (w 0x6c17881370fde 0x1f04167819d09be 0x19b429686cf0fe6 0x81e2fd82068d1b) (w 0x2eb406e885b0291 0x28bc3e785030f56 0x81c3f789371b16 0x1b3c3f9868d0fd2))) (q (q (w 0x67426f87c11e16 0x1fbc1cf8bc8840f 0xf8c3f98d8b1b06 0xee40078c290fd2) (w 0x15542818473077e 0x2e8c55d88c31956 0x19243fb82071a02 0x1f043f684df033a)) (q (w 0x81e3dc80ef06ee 0x1fa22fdc6411651 0x1f0409b87c11b16 0x4de3dc87ed01de) (w 0x137c09b8c290fe5 0x96a09bc7b90fda 0x31340d181d5004e 0x277c77983ff0806)))) (q (q (q (w 0xbc42408f1f047e 0x165c00d82cf0d22 0x246a201c4df1852 0x3c6c11f890903b6) (w 0x30a420187e90f0a 0x81c00d81370fde 0x3bc167869109be 0x137c4e687b90fda)) (q (w 0x19ca09bc7b90fda 0x1fb426f813710c6 0x38dc00741378f72 0x11cc5b38bfb01a6) (w 0x131a103c0ef0722 0x6420343918226 0x1abc03d83e3003e 0x304403883b9028e))) (q (q (w 0x662fd84c901b6 0x6425e855b17c5 0x11ec333855f032a 0x1fdc11187eb08f2) (w 0x88c3f581370226 0x1fdc33982070fd2 0x131c1d389ae8033 0x1fac3f784410226)) (q (w 0x643fb87e90446 0x1fdc3f98137040e 0x121423183908033 0x88c49b87eb0772) (w 0x141c29c88cf0fd2 0xf8a00cc7f70032 0x2782005cf2b0016 0x85c11f82430c46))))) (q (q (q (q (w 0x165c00d82f1187e 0x1ee5248cae80e3 0x88c3f480df1e32 0x6c17880710fd6) (w 0x4dc5eb859701de 0x6600c834f0fee 0x642af8691172d 0xd7c39e4019826e)) (q (w 0x17ec0868b2880e3 0x81e64487e8821b 0x6426b84dd0fd6 0xcb200cc1370036) (w 0x19e2196c8a51a0a 0x135c058825b0282 0x1fdc68387eb0342 0xff4196863d193a))) (q (q (w 0x13e440687e90b62 0x165c5eb8c850be6 0xf7409b80ef0036 0x50600c845507be) (w 0x351c3fb851114ad 0x1fda12dc1b309ae 0x96c3f582231352 0x3bc00c87c1026e)) (q (w 0x3124035800e84b7 0x13740d085370106 0x6422a825b0fd2 0x1fa21c8c1410fde) (w 0x27643fb87eb1352 0x1f3c28188a51a0a 0x38d2201c019026e 0x137424e8be50cce)))) (q (q (q (w 0x1fa400480e3073a 0x1fbc201825b0722 0x3bc00d82f10282 0x199c03d40e387ba) (w 0x312424d8531001e 0xf7426e853701be 0x24dc788407b87be 0x1ec3f480e30f56)) (q (w 0x3bc3e0859b026e 0x96e29f85688283 0x341c3f584d71a4e 0x110c49e87f70a22) (w 0x17cc27c839f12fa 0x6c16781410fde 0x38c3d583df07ba 0x3bc00c807b0fd2))) (q (q (w 0xcb43e740e3826e 0x6c03d87e901c6 0x6a03dc019026e 0x20cc3fb40e39912) (w 0x1fa426e85451a8e 0x6409b87eb01c6 0x9041668bf88283 0x344ef84fd08ea)) (q (w 0x187478c863907c6 0x6c178859717ae 0x32ba120c13701de 0x2f0c30e8f191bb2) (w 0x4dc077801b05e2 0x12741c28158859b 0xb34333859102b3 0x1f0412087ef01be))))))) (q (q (q (q (q (w 0x140c1a7813901de 0x38c3f489d909ba 0x6409b807b0fd6 0x1fbc06f81588273) (w 0x56633385910b2e 0x3c641f1810f0d25 0x4e40ac8bc30c3a 0x2764281814106ee)) (q (w 0xbc407187e909ba 0x3bc3e081370036 0x38e3f5807b0032 0xf8a077cb6d0985) (w 0x3bc1dc810f9576 0x38c26b807b0cce 0x2f0c30e810e81df 0x6403d80e301de))) (q (q (w 0x156c6f64019826e 0x188c10b407b8772 0x1ee2071c01b05e2 0x11d468940198032) (w 0x1ae0cd806a81df 0x3132087c6390da9 0x3743e741378b9a 0x4e6571856c81bb)) (q (w 0x5062398e5d0b1d 0x2b20acc1530315 0x62e6478625051a 0x294a10bc9730f8d) (w 0xe141d08217129a 0x2bc407684730942 0x6400d83a7001e 0x2bc2120cd191a92)))) (q (q (q (w 0x352400d82f11c06 0x90668c800f0482 0xb363f689bb14a5 0x399c6a480190036) (w 0x1a84087432d8482 0xb841728bf90b62 0x165c33c86730936 0x18745a88d44821f)) (q (w 0x19ac248832685c3 0x12841728c4c864f 0xda419386b6869f 0x124413182450daa) (w 0x19ac23a82e1069e 0x27bc102810f0cc6 0x19cc19685971506 0xd3a087c2410cf2))) (q (q (w 0x294a102c67916a2 0x8141c2821717ee 0x9041df83bd08ea 0x3524231810f074e) (w 0x2bb40bd80190036 0x126c1728f14821f 0x2d444848475047e 0x165c27183bd009e)) (q (w 0x19e41a78c291a32 0x1084628404f8602 0x13c5f18a83184a 0x30a468c859709c6) (w 0x25d45f1404f821e 0xe141d283dd0032 0x3ac5ab84a10cce 0x43c6a4804f1852))))) (q (q (w 0xefc2eb404f8012 0x13e02787ce82f7 0x81620e84210ba1 0x28bc3d5819f19cd) (w 0xf8c10287c10fe6 0x11d42508eff070a 0x3c57880ed0cce 0x35246148d19009e)) (w 0x27c7cf021e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(3,3173083187703512612868),(5,344403809059726016964636620498640743858344),(12,16711999512),(13,16711999542),(16,66498447197157976790220944),(22,7231938918596048126085),(24,3394583758416938008601),(37,8523413684433464918167),(39,9187519001182055604276),(40,7305658333200229924999),(42,855785096552431751),(46,1842020079102066713),(49,648580471500079129),(53,936832844864520327),(56,309503447969474753250602401796),(60,92369178460297),(61,1121523315238412495),(67,139102516093015),(69,69219194500201977594020004),(70,8412530502476195242009),(76,139102516609076),(77,549710667369788644338594611334),(82,1121523314164293729),(83,990895282383364229),(90,8388993063),(93,127008962437301),(94,3505273233906270879750),(95,571997517233665424539738333316),(96,959367887982076054),(97,66498890040627229409566860),(99,76473007717344430653874309),(100,5213176027479256001425068600500372),(102,7748447760357436604563),(110,10268876852),(113,42041886280972734444650170122310680744),(119,120411020501140),(127,125909249695949),(128,141304224686200),(129,84023517582450822507331602),(134,8523395679932774555780),(138,824242854582960260),(148,343046002966307488372458999401279131033697),(155,1040457423172247716),(156,307038449625372706996845379616),(157,563017031214342189),(160,9335174024612338655445),(172,999903580948422798),(174,118210050556051),(175,302088200883787143912926838834),(181,8117526762517664243846),(187,1026920777847054390),(189,1071983719336951943),(190,1121499673590669476),(197,72544367657406966577373324),(220,6778429445),(223,8855468603955100655822),(230,101167217877125),(232,1013428677844246673),(235,213856219611140),(239,122105677245192745599516722),(245,56628540227631),(246,60480052191239),(247,131956831166551),(249,27204041017110589860069415),(257,69823768090473735042547880),(259,116554742816823),(262,1035927981732978822),(272,8523427195232548364453),(273,16979255381),(274,7932924208295330545833),(283,76473450461721295787819153),(286,220455974060076),(298,8523368657784918917252),(299,12819341489),(300,1139537711398584407),(301,122602056810576),(303,136903762026592),(304,122060555886739),(305,8449626698792509481108),(306,138554371768461),(313,14646962521644095184919),(315,1040435979809628329),(317,68725651234869),(318,596759038729724023150413791413),(319,247727118711201797),(324,999917878961578119),(328,69822255308813957537128470),(329,2662693),(331,2751668246),(343,136905372663904),(350,5704925189),(351,68173345226776),(357,9335092958719131476115),(358,571997215186668935725567107097),(360,8523413666835372630078),(361,508963386433019926),(364,414377898989232164),(366,463901000940683289),(368,72846599215906063577161863),(385,75264155698215246334697641),(386,7932928714642998476932),(387,972894631594934405),(389,959370086870974611),(390,1139537713680515224),(391,3542202753600629358668),(392,136901614297112),(399,65287897906426778783727761),(405,1153058408301273140),(417,3320796782121629925382),(419,8449626715835409539221),(421,8523427207879213932722),(424,999917878962200726),(425,1040455773166428295),(426,124258908332187),(427,8707894651364618895557),(428,8080529691580627828890),(433,828746454008995975),(437,16980091054),(442,140754199961781),(449,8191174119527472611470),(452,68726255362056),(453,4612185974616713781292),(457,68726255427661),(458,46734747738117),(459,68010194893611052574179473),(463,1031444175261311109),(474,56630687752217),(482,9445746397716005126289),(493,224306412503116),(500,51132458631176),(505,990910129817288852),(507,76171514123198172359172303),(514,68726255534125),(518,8389271631),(519,16948752297899146146178560586592354308),(522,4058707082415199346758),(524,125358553079849),(525,7584014415),(527,999899734134145169),(529,7637744768020833730696),(530,1085494518219399334),(531,14362312789),(535,68726725288027),(543,508967237811183693),(547,508967237542346769),(548,55531041890345),(557,1787976884513071108),(559,139104932995124),(560,1026939476591943827),(566,508963389050380329),(568,14351972260597132320786),(574,9445872508950126370985),(582,30240126844950),(583,136903493353496),(585,8412152194057900466201),(586,563012082607030340),(587,69219010019235597269770404),(594,8389238854),(595,7010587004608040738951),(597,2535568624522595602140947095846982),(599,67625804152854),(602,8006855317920656318630),(608,33853944789819433645621292),(630,9482765964655509372982),(635,1139547609352544404),(636,1085494519158907076),(637,1013430322749120654),(639,4888615376302194322883018631553160),(640,1017931177758515355),(641,136901614051380),(653,824258247879999636),(654,1013430326977274009),(656,1121517267924459716),(657,69520835582720337681768598),(659,139104060399804),(664,8043753310768690528389),(666,140754468642868),(670,14647165200672978731078),(680,137454054760658),(686,1035875746742345753),(696,623994323872435739228703727785),(697,9335178524913900683425),(699,8449568153646822473861),(700,5192913425520954070325312720912544),(701,563003286044237904),(702,69219010019235597269770409),(703,1013431976379195590),(704,42540184515161070490359503445657305249),(714,213861857525859),(716,1126026365982359730),(718,8302007711856162185364),(719,37782953708079925550268453),(720,454917993894920229),(724,55531914207237),(726,65289927187904618432741486),(739,8191322699277344890918),(740,56629546967087),(741,619042261483807790925434208406),(743,9335083925129450070164),(758,9445872499604612448308),(759,37480722248663321169739820),(769,68725987008597),(770,2535603291982183741980529763196974),(772,68725987008559),(775,62129319985231),(776,508963389318815791),(781,13503566162689428013134),(787,596759340739570269703627743372),(797,4612194980717128245301),(799,9335178533711067709628),(801,3763527634444456624153),(802,10133643272),(803,139104932790368),(822,136904298405940),(827,1121520017173307605),(832,68725852823612),(836,1031433177661227062),(847,307042983687550624507871477797),(849,26391030841369),(850,9482766002593493065876),(853,62129319952471),(856,1013423728363749521),(861,8191322725117076349008),(876,9150593986187910340760),(877,30238717452295),(878,216055242866692),(879,218254266122244),(880,255033179546553311831286497284),(881,213858904293420),(882,222652312633348),(883,224851335888900),(884,1080947483116642342),(885,463918594938707993),(886,3350797),(887,68725785485359),(888,3186967),(890,3252503),(891,37480722248671019093557292),(892,3350807),(894,3350811),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(906,3186983),(908,3252519),(909,4058747614811174461495),(910,50583239622709),(911,3350823),(912,216057927548972),(913,2535581003922877761965156278419502),(914,217707194990636),(915,216060075294796),(916,222105241501740),(917,224854020571180),(921,3285297),(923,3350833),(924,4575224928077240451148),(928,3350845),(929,3187007),(930,283758665985802284),(932,37782400256209871622873142),(933,3350847),(934,14429642884),(936,3252549),(937,3318085),(939,3187015),(941,3252551),(942,3318087),(944,222657145061452),(945,14647120165776485146642),(946,217709342736460),(947,14757823148216879308818),(948,218259904036963),(949,1040455773099180166),(950,33853465129440271045066768),(951,8389378095),(952,222108194734179),(953,67076719501344),(954,3318111),(957,47834259185671),(958,56630687965263),(960,68726255132717),(963,2213848004917117108228),(964,2213848004917117394950),(967,136903762042976),(969,1121528813467394201),(971,3320765255822310834192),(972,495452590638030895),(975,9445746396066402181280),(976,936845489315389576),(978,8707894651365021622478),(979,92368640614409),(980,252556090025577527100190015492),(982,954842291477094409),(983,8781690634856698331304),(986,2147688465),(989,13503521121195059208270),(994,1139547059529613432),(1000,9445872500154771898583),(1001,1031386442443857937),(1002,1085494518957334694),(1009,139102583955577),(1022,727939572700690847966047551493),(1030,127008962617485),(1038,67077793480751),(1040,139102583201876),(1044,56631157776466),(1045,1139548160517644476),(1046,141303419248764),(1047,9298289548613520146631),(1048,1121518367771648213),(1049,8389378110),(1050,67103316034363518663991304),(1051,563009333223923780),(1052,563012082606972964),(1053,6308913214),(1054,4026982453),(1055,387342556859727897),(1057,2140070039669623169047),(1059,67077793439806),(1060,7342659925882862485639),(1061,77380144799412321387192480),(1062,454892702577008665),(1063,14295408774),(1064,68010194893611054185111712),(1065,77380144799411771899838671),(1066,34088551882774),(1067,59380540940373),(1068,549464995814227976),(1069,10268893316),(1070,136901614051368),(1071,633898146602645636570416545966),(1072,141304224751712),(1073,141303955292256),(1074,8302007711854148894856),(1075,101715093651496),(1076,60480052568134),(1077,8302025742199402438809),(1078,1153060607929024727),(1079,125909249327213),(1080,10805780576),(1081,37782363340203724858834988),(1082,55531042136100),(1083,62128715849790),(1084,101708449775640),(1085,101712878960664),(1086,8389509214),(1087,1121520016703504534),(1088,60479448473622),(1089,968374535333134468),(1090,101716972601368),(1091,8389509182),(1092,7674566190327542120583),(1093,3691421732),(1094,30240126607365),(1095,118209782145156),(1096,8117490733721517818010),(1097,1139548157295566941),(1098,9445872508951536042172),(1099,1153060608666992819),(1100,3320765255823988736044),(1103,990910129817165977),(1104,15089720408761308700718),(1105,1040379346839592985),(1106,139104932995253),(1107,55529364168745),(1108,62129319952446),(1109,76473708756679523212951740),(1110,121510666346702),(1111,14832804046),(1112,860288146155643045),(1113,1153060609002676412),(1114,10402971780),(1117,8449626696043126374533),(1118,140754199945385),(1119,77380587354569826074599492),(1120,1013427024415604872),(1121,123709488152729),(1122,1080990919329956006),(1123,950360688727212182),(1124,6308741171),(1125,84122639843460),(1126,76473450434700799750308045),(1127,16980353230),(1128,46733808074805),(1129,972895731307806868),(1130,100615582834820),(1131,454892702174330905),(1132,117108257235078),(1133,10268876934),(1134,8389492796),(1135,8191322747111268884622),(1136,138555311251631),(1138,7969822190145161461893),(1140,562979093835259945),(1141,1017933926738911410),(1142,53332153090118),(1143,1031441425005715589),(1144,563000535184474158),(1145,33854018585810625662386222),(1146,15053106167432971141196),(1147,959364587232329875),(1148,3320765255821304053764),(1149,68725986926624),(1152,1135031365005623451),(1153,6567824606745649446964),(1155,32989040255012),(1157,103912238432364),(1158,828762948898160788),(1159,16980336855),(1160,123709488275637),(1161,1139536614974398628),(1162,1121500773102297238),(1164,4575067280097163911190),(1165,34088551882790),(1166,8523413684433464918150),(1167,828762948898046100),(1168,12147925126),(1170,62128917299232),(1171,10773348929249242054660),(1172,454892702644117542),(1173,7010591510958058078358),(1174,1139511873076895877),(1175,8389492828),(1176,9335137995816192155860),(1177,14295687315),(1178,77380586962747861326274601),(1179,15301517381),(1180,1139528367697477686),(1181,62128917282848),(1182,9335174030110769184956),(1183,140754200223957),(1184,833265998501306502),(1185,14363033721),(1186,43985163067417),(1187,508960088904769561),(1188,896278454763593753),(1189,1031448573777313925),(1190,436896997308817433),(1191,7674638263316085088398),(1192,972895730838110358),(1196,990910679572848773),(1197,6778749013),(1198,55531511914578),(1199,136901614182452),(1200,130300517498972),(1201,8449626689443103457372),(1203,1026920776773312566),(1204,50583239565348),(1205,563009333827764284),(1206,136901614297140),(1207,633901471333121522784422715564),(1208,55531042029576),(1209,38487470710809),(1211,46733808017444),(1213,8191178623127905370262),(1215,33854018585804027250196524),(1217,68727664648261),(1218,8302007727799147896980),(1219,846777897297813668),(1220,454896551270432809),(1221,127005875298344),(1222,8449455563656137965702),(1223,6936804533563372503174),(1224,1040433780048076967),(1225,12818792558),(1226,62128917102600),(1227,117654254428230),(1228,138544975355972),(1229,15301574741),(1230,125352714969173),(1231,1031425482020004013),(1232,1031448573710205077),(1233,828761848916811924),(1234,1121496924677243028),(1235,8254881845),(1237,12685058222),(1238,37782510954677715259981856),(1240,77380587498732848476881044),(1241,116561924366501),(1243,16980295801),(1244,828761849185280148),(1245,1040384846075453465),(1246,13826097307),(1247,1153060608667197628),(1248,8707709976289488437393),(1249,125901665017873),(1250,8892267487368991350926),(1251,1139547610023395412),(1252,127004800630824),(1253,53332622385169),(1256,594278926303732231058777817224),(1257,136903627808952),(1259,69823731201487537983512728),(1261,136903627571353),(1262,136903627563161),(1263,8707894651362471149736),(1265,455617247425462296112953745478),(1266,62127104794641),(1267,8892267488468502978696),(1268,67077793439838),(1269,1153058408905744568),(1270,136905372737720),(1271,127008962560166),(1272,8523409190731657134287),(1273,1013430327178879174),(1274,4787215711312213236697871265726632),(1275,972895730301067411),(1276,6778691620),(1278,53332153065480),(1279,15301517394),(1280,16980090932),(1281,88859811125191751070040070),(1283,69219342092158518741434516),(1284,4095641104608263618604),(1285,8892366584155462828206),(1286,252565763055637105694443339782),(1287,495452588557656105),(1288,508963387439767593),(1289,7969822193993922060423),(1290,62129320009766),(1291,62129320009798),(1292,62129655570480),(1293,9445746394417134698656),(1294,77380144799408473029337248),(1295,563017031214735420),(1296,8522819148252306530326),(1297,57430765657770606170251351),(1299,7969822190145161576581),(1301,1139511872942538905),(1302,62126970511368),(1304,8781474434586324025489),(1305,8523413627252484005913),(1307,8389361724),(1309,1126004373065261234),(1310,1013431976379195542),(1311,1139533859148005463),(1313,9445872508951536099516),(1314,1080990368634101844),(1315,56630687973398),(1317,968391031027835033),(1318,1022420481855627428),(1319,13221101576),(1320,1022418282630906004),(1321,68916667739741308687400985),(1323,55531511914532),(1324,8302007728900337221777),(1325,828762948898250902),(1326,76473819184913246393303190),(1327,62129319575569),(1328,60480052568102),(1330,6789226060327880024158),(1331,463901001746030614),(1332,123709488275639),(1333,67077793103919),(1334,8191183131675536392342),(1335,72846082459336082153635976),(1336,8117414159882596286597),(1337,463926292795170823),(1338,56631627538470),(1339,9335043396576530505822),(1341,508963388580618281),(1343,1121500773102297223),(1344,1139543212379906212),(1346,131951059410985),(1347,9187451426842921345172),(1348,1130533264211607716),(1349,77380587593330983257538613),(1350,8302034751048126169248),(1351,10268876933),(1352,66498779058364432614293574),(1353,4612194980714644938793),(1354,16040017982),(1355,1121520016569286852),(1356,7047444454062500708488),(1357,846777897163571333),(1358,6241755206),(1359,3136320334185749331972),(1360,62128917086216),(1361,56631426146372),(1362,68725651243061),(1364,31131795439656287464644612),(1366,33853944789827131569438764),(1367,1787959290313760772),(1368,968378385771675814),(1369,508963389520142377),(1370,6510305342),(1371,123314603001751481291939888),(1372,1139540462862303411),(1373,136903896260761),(1374,1130522268155822230),(1375,28715308972093318854197292),(1376,968371786755506323),(1377,14429888659),(1378,53198897996225465208152199),(1379,138555311235258),(1380,3320765255823787294745),(1381,6174711827),(1382,34088551653395),(1383,53332421550148),(1384,53332421550112),(1385,5132006769845088456258192042885273),(1386,4501460462632102674469),(1387,53331011706888),(1389,3136297815087563980804),(1390,9445872497403442348204),(1392,4575211414528975290444),(1394,1318928),(1395,33853944789827131569438781),(1396,463909248217538601),(1397,26391030824985),(1398,990910679573217461),(1399,1139529467276443829),(1401,4169419068205819101221),(1402,68727060865116),(1403,423386197420032007),(1404,454910296977645593),(1405,950363987329343654),(1406,75323056635921),(1407,126457864577158),(1408,508960089911697440),(1410,807167736395659412763515887655),(1411,2751725593),(1412,62129655570512),(1413,563012082607071317),(1414,563012082607079492),(1415,68727060865084),(1416,549493036447866899),(1417,274751466596843564),(1418,8187682863),(1419,6308634671),(1420,15302434957),(1421,68916889244808477129744544),(1422,1139515171947372722),(1423,1085494518957400239),(1424,1139528917520515253),(1425,59380406648917),(1427,33851952311759398404145168),(1429,34156213048129349400985616),(1430,4132331908230449299472),(1431,55531042119757),(1432,56631425687559),(1433,67076719501374),(1434,22542136057861),(1435,59380540940324),(1436,59380540940356),(1437,7382483003),(1438,68725584339012),(1439,37480832969669508069965868),(1440,55531578957860),(1441,132503634845841),(1442,53329065615377),(1443,12819292332),(1444,1139540462862303419),(1445,56631627382820),(1446,139105066926284),(1447,116004651442244),(1448,1031444175731146949),(1449,999917878961684551),(1450,463924093772029977),(1451,8412688192243149996164),(1452,55529028624425),(1453,1013430327178879111),(1454,13221019656),(1455,7969880749585170899077),(1456,222657614962764),(1457,217709812637772),(1458,1022439175633813654),(1460,463918596079673369),(1461,563003286044188704),(1462,14967038156),(1463,959367887847833774),(1464,563012082606932016),(1465,999917328870326343),(1466,37936372719621),(1467,8523395679381877997718),(1468,8117490733720645304465),(1469,7674638264415596716172),(1470,8892253977669620867212),(1471,6493974569610130817159),(1472,14832607357),(1473,53331616104480),(1474,68726255534157),(1476,68727060734029),(1477,923346238124064922),(1478,92918531629193),(1479,16980090927),(1480,972895730300821651),(1481,55531511914501),(1482,123709890928846),(1483,1135044011402985688),(1484,1153060609002799278),(1485,1139547610023649464),(1486,37783101318059662709833774),(1487,123709353918617),(1488,9445872513900143747292),(1490,1085493418036592804),(1491,77379554472072916932026528),(1492,130298906689604),(1493,8191327264458147291289),(1495,65289927187904617560219783),(1496,69521204589670402033369222),(1497,8486475169637499846790),(1498,8523413694331284504783),(1500,9335178527112722612397),(1501,990912328840544404),(1502,828762943663120471),(1503,6789226046583313539159),(1505,1121527164602957921),(1506,129757876101284),(1507,6789122479188201316485),(1508,129757876101316),(1509,100615448576132),(1510,12282159236),(1511,972895731307823254),(1513,139104932995256),(1514,999917327058567313),(1515,1121527164602982497),(1516,62128715882575),(1517,37480832969667857997201445),(1519,28413077566733106960080900),(1520,161084493905996),(1521,1080990919330218182),(1522,1121514519011033236),(1523,62129319985239),(1524,563003286044188752),(1525,62126970576913),(1526,9335137998564702724284),(1527,1031425481885761669),(1528,7969961830873688367239),(1529,68727060865109),(1530,6376087637),(1531,391858252256043033),(1532,1126026915805282482),(1533,990910679573217413),(1534,127001042673703),(1535,139102516609205),(1536,8302034753247350751377),(1537,8301967182757513920662),(1538,563012082606710829),(1539,14966300734),(1540,9194487876),(1541,1153058408905498777),(1542,508960090381574231),(1543,2776769486675410289274924821656917698417762426),(1545,972895731106570390),(1546,1121518367436087446),(1547,990895282047778849),(1548,972894631594926228),(1549,8449622214436684669076),(1550,999917878962176135),(1551,972894631594926233),(1552,999917878962151559),(1553,1121518367436087445),(1555,1040453574143393927),(1556,136905372737752),(1557,136905372737751),(1558,9187519004481194483847),(1559,1139543212245663908),(1560,563009333827960917),(1562,1139543212782297220),(1563,53327991848977),(1564,463918594066292761),(1565,8191322758109539254407),(1566,7859159753297432559769),(1568,1153060607593439420),(1569,1130525566757953671),(1570,1013428677710069908),(1571,68727060881470),(1572,120960776315027),(1573,15053047623386191741004),(1574,127008962543780),(1575,1819488887765319724),(1577,1135039063399170237),(1578,37782068178787746623897644),(1579,999919528296767623),(1581,1121517267924459673),(1582,65592084914379326806704292),(1583,8892253978219376681096),(1584,1139543212245655733),(1585,1085494519158989007),(1586,9187514498681872752846),(1588,68723168157741),(1590,55531847393350),(1591,62127776047141),(1593,116005389713495),(1595,959367338091905177),(1596,120411020517526),(1598,1139548160517439581),(1599,1837521980522930254),(1600,441397847553171506),(1602,8892371100950639321294),(1603,563017030140862524),(1604,53332153114679),(1605,423386197419933718),(1606,84122639941766),(1607,131957436039345),(1608,67074370428967),(1609,1076479072627450006),(1610,53332018831392),(1611,1837528577726980174),(1612,3320765255824324354092),(1613,140754200305877),(1615,7231862348606625349765),(1616,1040457421293019305),(1617,563017031214538822),(1619,1139540462862188716),(1620,423386197889835033),(1621,1040455223477985427),(1622,9445872513898734149806),(1623,972861642084778119),(1624,563017029805056045),(1625,8302034750497363517593),(1626,1764713253186938012756388855562244),(1628,56630687997974),(1629,64987510864683223969169433),(1630,9335065929424987136153),(1631,950360688592978068),(1633,1139536614974202029),(1634,1139548160517701693),(1635,9335065910729732423820),(1636,563012082741289047),(1637,68726859505751),(1638,88255274414892394825711620),(1639,8892398122548000759940),(1640,16644751572),(1641,68725785722932),(1645,77380144799408472895103136),(1646,633901773527669423098173849748),(1647,53332488675408),(1650,8855477612801408032937),(1652,68916446482411162749247630),(1653,11953940565911451246596),(1654,4575301489820661661777),(1655,119860794851527),(1656,1013430327178879126),(1657,9335178527112722571438),(1658,563003285440004149),(1659,14026326024),(1660,1139543211977056432),(1661,1139534415213011092),(1662,75264524615086170844102863),(1663,140754468642997),(1664,1040455223410622617),(1665,14429642806),(1666,136903627546777),(1668,55528894382085),(1670,423386199433338905),(1671,140754468692149),(1672,33539064520726),(1674,56630687506451),(1675,33539064520742),(1677,3557171245),(1678,1013428127484280985),(1680,41210753663090956627257500137589833881),(1681,6644531285),(1682,62129185644621),(1683,1040453574210543748),(1684,279805279438555332391464910852),(1685,47834460266518),(1686,16980279383),(1687,9445818456959444689056),(1688,53332421533776),(1689,62127776063527),(1690,1139534415213011140),(1691,307043285955912527111399260236),(1692,7382720599),(1693,41376866595266262354723307043678396441),(1694,60477300727830),(1695,3505273228957730586668),(1696,4027015221),(1697,123709689569425),(1698,8892371100950639181959),(1699,139104932995288),(1700,136903694655657),(1703,1071983720276615337),(1704,114903663058969),(1705,6107619350),(1706,1139537163924217958),(1707,30224768984008543076139012),(1708,62129789739056),(1710,495452587550883862),(1711,56628540252207),(1712,999917878961954963),(1713,55528894382121),(1714,828759099802173573),(1715,1153060608667254963),(1716,3542202751401538994252),(1717,1139548160517701806),(1718,824258249356419222),(1719,67103352950413652806238343),(1720,999917329071923353),(1721,3542193746401240399948),(1722,67103352950438941372235908),(1723,67077793480783),(1724,6778691666),(1725,5839142991),(1726,490925348289396781),(1727,1040455773166313607),(1728,68010194893611054184792209),(1730,76473450434700800018735264),(1731,15436669071),(1732,8117526774614708363397),(1734,1071983720074371111),(1735,391847256133115929),(1736,68725987008574),(1737,117661570228361),(1738,130857387704455),(1739,62129320009773),(1740,7932928714643804045465),(1741,591805162583355191540070023328),(1742,7969822190145161552008),(1743,463904850171043881),(1744,67103352950408152362049574),(1745,76171182104325592301797508),(1746,463901001410486280),(1747,463926292795285545),(1748,65289853400915678338285701),(1749,9335092936727154057366),(1750,43985028718597),(1751,1040432130377392215),(1752,51682885427219),(1754,563012083211083824),(1755,8523368657785120546951),(1756,855785096552194183),(1757,283760315320401964),(1758,1139531663681945745),(1759,65289927187904618030112904),(1761,9445746397715535364256),(1762,30240126918697),(1763,309517956776577237111638843447),(1765,1139534415213011077),(1767,62129789829217),(1768,563012081197359145),(1770,846779545021481100),(1771,10773348932546904498180),(1773,56631157776446),(1774,463926292661051433),(1775,30225285519868054475153412),(1777,69823915677937673894011027),(1778,6778708053),(1779,999917328870719671),(1780,37783027504065619404734508),(1781,218254735982601),(1783,28715198332165122271887366),(1784,67076719501380),(1785,68726255525973),(1786,68723436593188),(1787,14647174208971610841094),(1788,67077122302031),(1789,55531041947701),(1790,123709488275664),(1791,68726255476821),(1792,6912958551),(1794,12027736550504988786756),(1795,454917444138770437),(1796,53331481591816),(1797,1787959290783539204),(1798,161084896190480),(1799,3542180229004751282192),(1800,8389091381),(1801,62127776325680),(1802,43985028849689),(1803,62128917299292),(1804,283753167957860360),(1805,6510313551),(1806,553985640220704812),(1807,68726725271643),(1808,68726724976693),(1810,1153060608667254845),(1811,855784546662424726),(1812,27203708975711765798461486),(1813,623994323872435739229643260072),(1814,68727060881502),(1815,62129789599789),(1816,1040457422433755271),(1817,1139537714687090857),(1819,8523368657784918974599),(1820,30829748429675369062522886),(1821,309519165997571786765207502926),(1822,8191142590481790320782),(1823,563017031214809165),(1824,136903694672053),(1825,116561924366483),(1826,62125561405457),(1827,968375087236694163),(1828,67627347927078),(1829,62129319952422),(1830,558479892791279660),(1831,463922444504588329),(1832,1031446924644491461),(1833,56631426015279),(1834,116561924366473),(1835,4575076290595490553900),(1836,508950742452011053),(1837,47831507476487),(1839,441403896880578610),(1840,8389255239),(1841,68725315878991),(1842,423373002743554056),(1844,15101305038),(1845,486444289657118765),(1846,56631157776469),(1847,9335115471767988977758),(1848,8781690615065086386311),(1849,27203708975708465048772612),(1850,1819484489450373164),(1851,563009883046584356),(1852,986405427121127564),(1853,6308732987),(1854,29319882602901317951209476),(1855,7342632904285299613845),(1856,1130504673821900894),(1857,1153060608197492910),(1858,1297059234885861385),(1859,62129655373895),(1860,8191174121176740053134),(1861,1783487578738401321),(1862,50583239770118),(1863,1837520330114523198),(1864,490917101146767368),(1865,1040432681274671254),(1866,131957436039359),(1867,6308716599),(1868,1783494178157273166),(1869,16980353120),(1870,30240126869509),(1871,14228693133),(1872,828761848916770969),(1873,828762948898177174),(1875,4021845118365525393412),(1876,212951379493263056944465543192),(1877,743162665576996932),(1878,1040457421158785193),(1880,6494042131851214160008),(1881,132503634845865),(1882,508962287793840164),(1883,11678351515),(1884,71334445664062866655125668),(1885,563017030140936269),(1886,1121528813467402393),(1887,1031427681043259561),(1888,51132995616845),(1889,79171347030041),(1890,1153054011597119655),(1891,8892371099299224060073),(1892,436895898266837017),(1893,508963388110798895),(1894,1040432131384615062),(1895,2535581002109120070639040177037353),(1896,10847144930335655264275),(1897,46733941866501),(1898,77380587593332083373277353),(1899,139103322218702),(1900,3691192327),(1901,309519165997576291463540981806),(1902,1085494519158710445),(1903,508960090381033489),(1904,382838957232398341),(1906,619039843558363570424115511442),(1907,91812912316438),(1909,824256600089084054),(1910,5030572426815351890409900714655889),(1911,309521885379608566890307633196),(1914,571997517085974360764611608708),(1915,8892371075658784489622),(1916,558479892791279653),(1917,558480992504234021),(1920,8117540287063797440646),(1921,29319956349332572229263364),(1922,33551491960482140067782681),(1923,463901001746030617),(1924,47832447131673),(1926,8191178622027588354190),(1927,8389042221),(1928,53330877685777),(1931,819717261501325353),(1932,72241841135667322746634374),(1934,1040457422299537541),(1936,72544072590566581993849000),(1937,72544072590566581993840808),(1938,72241841135667322746634373),(1939,1040432131183337622),(1940,5111761502976456155222270492983464),(1944,508960088904769543),(1945,633901773859769369270167437480),(1946,26391030841351),(1947,7382458423),(1948,139100570427539),(1949,1139547610023633080),(1950,508967235126427693),(1951,155037179813915),(1952,5111761503278687623641125252153512),(1953,29140413915141),(1954,77379554490089513927573649),(1955,77380587593332082769240233),(1956,1022421581367271574),(1957,8191250689517230866567),(1958,3557064723),(1959,139104932864213),(1960,616566683931853353859925205152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9412282df0695 0x165c30f8639178a 0x26ec046410f9dba 0x6c6a480190f82) (w 0x2fe2102c52d0fda 0x90c1628477158e 0x18746ca87af001e 0xbc43e38d3b07c6)) (q (w 0x85e2cb80190036 0x85c5eb861d021d 0x35243398679040a 0x149429b8b970a5a) (w 0x1f3c027852d0a72 0x1f3458587ca809f 0x128c04687c30f92 0x81604687c0821f))) (q (q (w 0x128c3e782178fda 0xc062298c008483 0x1fcc193cbeb0f55 0x3c946d1432d8032) (w 0x1faa1a5c5971e82 0x3c2400d434f9a5a 0x643e78d490f82 0xe7c62643698fd6)) (q (w 0x20bc3d7439183a6 0xb1423d8bf911c2 0x33c41c8800f1aea 0x352400d82f10406) (w 0x1eba1dec597185a 0x2fe4417868f0486 0x3c6d182c507be 0x6c1788e2b0b2e)))) (q (q (q (w 0x16c41ef8f288807 0x12fc20181d30722 0x38ac1018c2d077a 0x6c17885970daa) (w 0x11721dec6731a92 0x100e4de816d00fe 0x1e40ba82e30059 0x100c18083f507f6)) (q (w 0x39a449081990b0e 0x6c17882030aaa 0x19e46a480190256 0x32ac091800f0012) (w 0x35241de810f0fda 0x1f3c02783690032 0xcb40e883e2805b 0x1fa449b820319e2))) (q (q (w 0x6c178810f0fda 0xb46a483bd0032 0xb61b487cf009e 0x1e65b188770ec9) (w 0xda46a482410031 0xb43e786730d96 0x746342830e821f 0x6fc1f1880d0315)) (q (w 0x12c649418b8b2e 0x54c560404b8772 0x244c00782e505be 0x31c5f183e3077e) (w 0x1fb45eb890f0096 0xb4365810f0b2e 0xbc433c867306d2 0xb63e78d490036))))) (q (q (q (q (w 0xc3a025c2cd0f9d 0x128c10b40c7882e 0x352400c8c290096 0x12e00d87cf005a) (w 0x18e45e281d31a4d 0x1fb429f867317ae 0x305c5b5410f9852 0xff474f87e90fee)) (q (w 0x74c17282e30746 0x2f5c31c8bc9178a 0x19e46a3810f055e 0xb94064410f8ce6) (w 0x19e45eb8639178a 0x1f3c025810f0ce6 0x30a43f6802d009e 0x6640b7402d805a))) (q (q (w 0x187c12285011cd2 0x27b41a38edd0c3a 0xb400c812b09c2 0x15e2025c7cf0b2e) (w 0x165c00d82f10b02 0x333c626404f8d9e 0x12c00482e30b62 0x27b4194804f1e32)) (q (w 0x165c3e7801b05e2 0xb400c812b09c2 0x13e2cb81368097 0xb7c5fc882f1c55) (w 0xd2c1ef847f009e 0x165c1948f19001a 0x1ae2064c01b05e2 0x244c2fe852f05c6)))) (q (q (q (w 0x1ad43118b4c821f 0x1a9c772413795ba 0xb7c17181370a3e 0x43c1d18c4d1792) (w 0x3400480c91986 0x165c00d82f11e32 0xd3c7a040098652 0x4ac27086710012)) (q (w 0xbc4194802d0032 0x3d02004c7cf0036 0x15d42b88e2b1ea2 0x2433a86cb0b06) (w 0x6c17884e10096 0xb43e780190256 0xb2004c02d0f1e 0x37943f5400d8f1e))) (q (q (w 0x1fa400680090fde 0x1fb426987ea8013 0x3b1c1a48c5c801b 0x3b742be8ead0392) (w 0x26ac3e7404b8b2e 0x43e3388cfe8193 0x26016825f0011 0x2409bc9bb0035)) (q (w 0x43c5ff41bf8032 0x1b540258128821f 0xca445e89a3047e 0x128c270810f01d6) (w 0x242af80190256 0xd62025c7cf005a 0x91423a82c306aa 0x3c6430f82e11356)))))) (q (q (q (q (q (w 0x294c2cb8edd17ae 0x6400d82f1099e 0x4a6004802d0f9e 0x6340cb87a70269) (w 0x35144d583551716 0xb0c4758c6307c6 0x187c3e78edd048a 0x6409584e117ae)) (q (w 0x165c004855f005a 0x80c3318a3a8407 0x6fc09482c31356 0x187c3e78edd048a) (w 0x332101c00917ae 0x12cc25d800f06aa 0x23ac1c88203123a 0x6c17882450586))) (q (q (w 0x318c3e78edd0b2e 0x4ac0df812909c2 0x187c2af802d0032 0x1f3c102800917ae) (w 0x3360df80190012 0x245eb860b1ab1 0x62c4eb8d9a8253 0x4a414d8ae50f56)) (q (w 0x2342cb8bd7121e 0x43c27087c10fe6 0x157c01687cf0256 0x2400d82f10032) (w 0x1ca42f18b608317 0xa6443e8f370c62 0x2f5c094860b052a 0x1fdc3f9808d0882)))) (q (q (q (w 0x6c00c87cf0f82 0x334094c18b0012 0x26743f440cd837e 0x1fac3fb84cf0606) (w 0xca45e981bf005a 0x62e00480cd0f9e 0x5ee00781ff02f5 0x3ac4908d7f09c1)) (q (w 0x85e1b886d48407 0x242af87cf05de 0xefc79c800e8483 0x17541198d930daa) (w 0x7e414086231aca 0xba2140c2031346 0x5ec2704217842e 0x4ac07580e701aa))) (q (q (w 0x157c01687cf0032 0x19a46bf417b8012 0x1fdc1b8898f05d2 0xca412081a91072) (w 0x1fcc06687cf117a 0x1fac26787e90316 0x61a157c02d037e 0x58c0b48b6d085a)) (q (w 0xdc435b853b119e 0x16942ed85dd0fee 0x80c0bd86610b22 0x133c3f48937055e) (w 0x4ac3f587f30fde 0x242af802d0032 0x62c06687cf037e 0x165c1408bd682c7))))) (q (q (q (q (w 0x157c01680190256 0x1f3c45e83290012 0x3360b1818b019a 0x248421581230b95) (w 0x198414582170c4a 0x1fda0b1c6670cd2 0xba40d48a011072 0x19a40b1817b0482)) (q (w 0xca406680090abe 0xc0c3f787e9117a 0x1fac3e7802d099e 0x2f0a0b1c7f30096) (w 0x6409581630502 0xca4004855f005a 0x26620b1c7cf117a 0xc0c49b816317a6))) (q (q (w 0xb43f584cf0fd2 0x1f3c02583290012 0x138425182048097 0x157c01687cf0256) (w 0x58e00c804b0012 0x43c5298d910fed 0x1f3c5eb8163099e 0x3341bb8009005a)) (q (w 0x18c20b4c0190096 0x1fbc3fb84410bba 0xb40b1810f0fe6 0xb63e7860b0012) (w 0x76c17f80fb0251 0xa2c0168597118a 0x12c066837702d2 0x2a52016c01b0032)))) (q (q (q (w 0x2343fb8bd70cfe 0x243e787c1114a 0x12c016801906ee 0x1514654402d819a) (w 0x6c0668377005a 0x15a2004c0090032 0x2d945e1402d8a8e 0x24167830c8097)) (q (w 0x2f22046c0190256 0x3a066c59706ae 0x43e25d84b702b2 0x133c3648ed51e65) (w 0x22ec0874129811a 0x323c74a8be3051a 0x38c44c882450ba6 0x23409485971c66))) (q (q (w 0x17f479189de821f 0x6c178810f0016 0x2342678009059e 0x3c82005c1290b2e) (w 0x90c2cb801b05e2 0x12dc4678504821f 0x165c23c835517c6 0x234094800b0d16)) (q (w 0x3c23d82ca82b3 0x5641f1804f0396 0x234005810f1c62 0x5540b9400b8252) (w 0x17fc143824506d6 0x3a7c4d083dd019a 0x11ec00781cb189a 0x174407189ef1c62))))))) (q (q (q (q (q (q (w 0x6409584d313ae 0xb3c04684cf0b2e 0x336094800b0012 0x334283848b0fd1) (w 0x3c0e58c4d070a 0x17440718e3108f6 0x6409584d313ae 0xb3c26781290b2e)) (q (w 0x336046800b0012 0x33426580f105f9 0x27bc2e881db0856 0x4ac2cb800b13ae) (w 0x6400d80090566 0x2e04684cf09a6 0x33604684cf0fd1 0x12a071c53b1e8d))) (q (q (w 0x2db41f189d70c3a 0x133c26980190256 0x43e0788ee68097 0x38c1f1804b084a) (w 0x1b2404682b3121e 0xb3c00d82f1065e 0x640958bd30012 0x12e04684d30fda)) (q (w 0x143c097827300f1 0x4d203cc95b0a12 0x178431840e380be 0x382c3b287250c26) (w 0x1e41bc837b01c6 0x11044ad850f0a12 0xdec77c8dfa80f3 0x4b41ea40e386f2)))) (q (q (q (w 0x1e422080e305f6 0x24dc3f982b305ae 0x33402580798fde 0x6400486910016) (w 0x23426987ed0036 0x1faa025c6730017 0x2416782590282 0x1fa400580190256)) (q (w 0x324c08789ee811b 0x2400d82b30772 0x6a444540cd8016 0x1204721804f01c7) (w 0x29464788bb001e 0x2345eb80cd17c6 0xbc41978e310b2e 0x19e400482cf0036))) (q (q (w 0x2c6a380190256 0x2fe40628c78809f 0x2f242fe86a107c6 0x22ec007847b009e) (w 0x3345f18c8f014a 0x2f5c2cb8d471c62 0x6c1788673065e 0x2c33c8009059e)) (q (w 0x2312027c0190256 0x16e40ed8e3904d2 0x96402787ea814b 0x64004812b059e) (w 0x2403c801a809f 0x2340058d470d22 0x12a005c04f0032 0x2e005869110c6))))) (q (q (q (q (w 0x20c2025c52907c5 0x13e23989f1172a 0x11cc267807b060d 0x2d5c06b825480f3) (w 0x1ee03c8473099e 0xb5a046c00b0fed 0x165c33f89630352 0x24288801b0566)) (q (w 0x3122046c08d133a 0x38c400780bf115a 0x165c33c8bb5065e 0x133c239807900f6) (w 0x4ac00d82f10fd2 0x23400482cf0032 0x1fa45f987f280f3 0x2c3fb8c2b0fde))) (q (q (w 0x1ec2aa804e80f7 0x3a027c7ed09a6 0x303a03dcf1d1892 0x19e41978c290aaa) (w 0xb3c00d82f109a6 0x19fc00c812b0012 0x234296807a811b 0x134c6168679065e)) (q (w 0x1fdc02785970fda 0x4ac00d82f100f2 0x2c00482cf0032 0x3ec097404f8fd6) (w 0x1e600d8019009e 0x1ee02781370031 0x28ca046c02f0ed5 0x12414581890a7e)))) (q (q (q (w 0x23142e9876b009a 0x128c1598ee713de 0x13c004801b01f6 0x18a43f785970032) (w 0x22024c079031a 0x12203cc04f0c76 0x23405240bf961e 0xbf402784a303b6)) (q (w 0xacc05f835f06ba 0x18a400d80fb0012 0x2a5a046c019009e 0x199c0248b0d070a) (w 0x37943f4808d0b22 0x1e43f6804f0092 0xacc0248d630092 0x2c3fb80090036))) (q (q (w 0xd7c6be869a8013 0x19d41108c4c8093 0x3a7c132808f0782 0x194405880af0c3a) (w 0x1eb415684570c9e 0x128c00580190f86 0x14c3678c9b009e 0x4c4097818d1a56)) (q (w 0x13c00d80fb1e12 0x1fcc03d87ed0032 0x14b462440098012 0x11ec08e84c48017) (w 0x6e5a884988033 0x1b94027c711124d 0x1ee29b852080f3 0x522046c6d90991)))))) (q (q (q (q (q (w 0x1f3a052c0df09a2 0x17c09840bf9536 0x33644287ce818b 0x1c8a016c40d0059) (w 0x3cdc71f854b06f6 0x19fc69c887d110e 0x19642d082d6821f 0x2c5c31a41298cb6)) (q (w 0x11457f41378c2a 0x361c040894f0152 0x321c573892e8283 0x150c33f8511094a) (w 0x39e41f141598a8e 0x22bc03f83f3073a 0x1a0c5884163832e 0x3ae07587ce82d3))) (q (q (w 0x33f20b9c9110f9d 0x1144466417b8aa6 0x62e48a87ce830f 0x1f3a0dfc08f1d11) (w 0x19740244203858a 0x185458a86348093 0x85e1288a18840b 0xf52110c4411ba1)) (q (w 0x1f3a120c9830876 0x7043e7424386da 0x95617387ce8383 0x1f3a140c2eb0f9d) (w 0xba43e741cd839a 0x39607287ce850f 0x1f3a145c2ed0f9d 0x39c3e7428d85de)))) (q (q (q (w 0x35606a87ce81cf 0x1f3a068c0d10f9d 0x3843e740d981b2 0x3b607687ce81c3) (w 0x1f3a0e3c1c70f9d 0xc743e742af8636 0xb0616087ce858b 0x1f3a161c2c30f9d)) (q (w 0x7243e742cb86ce 0x73e0e787ce8393 0xcda0e9c1d30f9d 0xb3c19742cd859e) (w 0xb86167833285bf 0x752172c2cf0661 0xb8c3e741d5859e 0xb9e1b787ce85c7))) (q (q (w 0x1f3a174c9870f9d 0x24b43e7417d82fa 0xbb64d287ce85d7 0x1f3a177c3750f9d) (w 0x26e43e743019496 0xc1e48f87ce8607 0x1f3a186ca5b0f9d 0x29443e7431b949a)) (q (w 0xca657787ce863b 0x1f3a196cac30f9d 0x11843e7432f9636 0xcce4d887ce8663) (w 0x1f3a19bcb6f0f9d 0x24843e7434794fe 0xd2e4cf87ce8693 0x1f3a1aac86b0f9d))))) (q (q (q (q (w 0x32f43e7435797de 0xd9e48687ce86b3 0x1f3a1b4c89f0f9d 0x343c3e7436d98c2) (w 0xdc66c487ce86df 0x1f3a1bacd6d0f9d 0x29743e743919c4e 0xef676687ce873b)) (q (w 0x1f3a1e0cebf0f9d 0x28ac3e743fb9d42 0x100e79c87ce87fb 0x1f3a13bc2770f9d) (w 0xb3c12c442191de 0x10b668287ce84b3 0x1f3a229cc3d0f9d 0x98c3e7445d8d4a))) (q (q (w 0x118616789f484c7 0x1f3a23ac5cf0f9d 0x15dc3e7447f931a 0x2ee05d87ce8923) (w 0x1f3a259c51d0f9d 0x331c3e7427d84fa 0x12ee75187ce896f 0x1f3a25ecb210f9d)) (q (w 0x39fc3e744bf997e 0x138e63b87ce898f 0x1f3a27ece410f9d 0xb3c69045019e02) (w 0x30606087ce8a0b 0x3bb228dc51b0f9d 0x125c3e742cf859e 0xc2e18587ce892f)))) (q (q (q (w 0x1f3a28ecedd0f9d 0x4c4bb451f95da 0x11540584015802a 0x200c00487fe8a4b) (w 0x1b0c06388328a53 0x39841e940c78cfe 0x2abc098452f881a 0x15d677082da8ae3)) (q (w 0x15de10e8d8d07a5 0x38a22bcc1ab05b5 0x18cc70f833b162a 0x21f444388dd1aee) (w 0x202a2bec67f1c7e 0xa2a294c5290446 0x6a2c0c2c30596 0x16ca00dc4cd08e6))) (q (q (w 0x136c4c24583863a 0x16860cc8d2e8b1f 0x1afc6458a210961 0x43a258c0fb1146) (w 0x2ba417c410f9996 0x173664c88868b97 0xd7c10c824d11b9 0x30d469a424d8356)) (q (w 0x20822e7cbed1b96 0x29a43f345d58946 0x175e4028819101e 0x1f5c3f48a691041) (w 0x1fda2fdc5d70fda 0x17ee2fd85d58baa 0x3b5a311c2230fed 0x11142c587ab0d62)))))))) (q (q (q (q (q (q (q (w 0x18963f986350862 0xaa475982c70449 0x1554092897a844b 0x217c23e42c7869e) (w 0x83c3eb83191392 0x10a476b447d8bf2 0x11f43358d670996 0x189411282c70bf2)) (q (w 0xd3c09285550312 0x331416a42258fae 0x392a163c2b10cca 0xc644e487f11ad2) (w 0x1eac3588ed7058e 0x176c21a83eb088a 0x20b43f986330c6a 0x83c3f68623044a))) (q (q (w 0x1fdc1a781250722 0x1fb40cc87d70902 0x13545698396844b 0x1ee43d5819d1186) (w 0x1f0410e806900ce 0xd3c3f68555044a 0x17ec3eb84810fee 0xdec136827104f2)) (q (w 0x349a112c37704d2 0x15c67b426d899a 0xdec1bc8e391bfa 0x1fdc6348855091a) (w 0x16e43eb826d1b96 0xe9c51e80f1041e 0x9b651e81250afe 0x634138cd510b0d)))) (q (q (q (w 0x9b43e080690266 0x3c41d38b950a02 0x155451e857f183a 0x9b623984cd13e2) (w 0x169401e862f0d45 0x2cbc21a8591141a 0x24dc57c897117c6 0x1a43f985b90fde)) (q (w 0x17f436843918f82 0xe146a184610b16 0x11e4734848907c6 0x3c40c684cb08c6) (w 0x270c14b87ab026a 0x128c1c885970176 0x1fcc13687e90aaa 0xe463e080690012))) (q (q (w 0x2143008e69080d 0xf8c23c8550810b 0x35a47408e93010a 0x1eac166829701e2) (w 0x10c421a84450176 0x25143f78385070e 0xe441d3897107a2 0x157c25187c100d2)) (q (w 0x1fcc13687e90256 0x22ec77a40858012 0x165c6a78ce5191e 0x1de428c439183fa) (w 0xe5e07881311bd6 0x1aec18c862b1325 0x141c2ed82c7072e 0x195423484671a4a))))) (q (q (q (q (w 0x27fc24585a50fee 0x24dc3f7812917e6 0x8ac12b80be858f 0x47c4478b8d038e) (w 0xb0413b83bd055e 0x24dc5f587ab058e 0x157c04281fd0722 0x1fcc13687e90aaa)) (q (w 0xabc50080be810b 0xa5c3e041fd8582 0x141c1e2422b83fa 0x1fcc3fb86d115ea) (w 0x283401d822a84ef 0x1f0457c8973165e 0x1fbc2dc84a303fa 0x9b43f480bb126e))) (q (q (w 0x11ec1a9800e83fb 0x7f444784cb0cce 0x2fac3d5844d04ee 0x155405d87ef126e) (w 0x243f9826d0fd2 0x7f604283b90812 0x1b1430a82991c39 0x76c1bb86c70d46)) (q (w 0xb3446383131ad2 0x122465083ed0f82 0x19ac23189ff090e 0x2409584a30996) (w 0x272434482c68457 0x8ac07882970f82 0x21420483b903fa 0x9b43f4855f0b72)))) (q (q (q (w 0x2163f982f10aaa 0x135400485550a09 0x8ae0f285ca83fb 0x3a4213bc1b314ad) (w 0x107450d42c78356 0x122c1f78ea88723 0xfc42f54397890e 0xf165b089ac877b)) (q (w 0x30c2203c2051db5 0x11dc5ab44298bba 0x9d413c891a88c3 0x11f614a863508ef) (w 0xef2280c20311ed 0x8e46fa8e210366 0x141654f8d78877b 0x212228cc2951d95))) (q (q (w 0x3aec3a4404d809a 0x15fe73d8e4c8aa3 0xdf22c5c5451101 0x11ac3a584ad01f6) (w 0xa2a256c8f31896 0x1bbc55a45cb839e 0x1e4455686e316c2 0x1a5c2f58e1b0f1a)) (q (w 0xb1408c80c08bd7 0x272c29f88348183 0x18062ed8b088bf7 0x280412281cf02f9) (w 0x2802186c96d061a 0x39bc32b835b05aa 0x94c2f546258d82 0x14444978ebb0676)))))) (q (q (q (q (q (w 0x17ae33f8833190e 0x18be03f80e702e9 0x359a319c44117d1 0x22ac1b58f270dae) (w 0x13545d546398012 0x18f673b89688c77 0xf0a320c7591c09 0x192626989f316b6)) (q (w 0x18341028d331c91 0xe1c21c83cc8c9f 0x5641d88e8c8d13 0x1232346c5470a22) (w 0x9ac724468f8076 0xf84324426b962a 0x47c26543e18012 0xe1c5f0464988f6))) (q (q (w 0x122c00b81bd08ce 0x2c4a349c969090e 0x3dc68882ff03d2 0x246c01c885483d3) (w 0x1a6e1c3848a8d2b 0xc624583e70061 0x33b2320c7270c81 0x37c43b246a18882)) (q (w 0x194c5d486b68d4b 0x94c73546a78cfa 0xf5420589708d53 0x398420683cc8817) (w 0x1ac634b848a8d5b 0x153235ec5571e89 0x153c1f144f189e2 0xcc01e89708db3)))) (q (q (q (w 0x1cb611188208ddf 0x3944ac88d50a35 0x4fc265451b89c6 0x324448d413f8986) (w 0x3a40b1473d86f6 0x1d943b6853c82c7 0x185c2a584148a7b 0x8047754415881a)) (q (w 0xf043e04201824e 0x3cc07b81d68783 0x4c40198a028e8f 0x1c2c38a8747091a) (w 0x31a46274033924e 0x43ed471586f6 0xe7c5d247498fb2 0xacc019439f87c6))) (q (q (w 0x1dae36485348067 0x16aa11ac2350f81 0x7243e0476d9126 0x34410182808393) (w 0xb60168ea88ef3 0x1e0e4008a451ab1 0x2a42332c665050d 0x1f023c2c54b081a)) (q (w 0x37c2c7406f80de 0x8c611887c08f17 0x25fa3c6c33b1675 0x8945354417882e) (w 0x1e962f18b088f47 0x2cf23d3c0831111 0xea43c247ad870a 0x1e165fa854c8753))))) (q (q (q (q (w 0x1ebe3ed80871271 0x3a346f58b310261 0x183c23483870eca 0x348c243848b17ea) (w 0x1f0e54486b68f7f 0x8aa3e3c6951d19 0x3a9c42b422b874e 0x1f2e2ad8c208f93)) (q (w 0x3192294cd550a51 0x6845e347cd8012 0x14c607485308f9f 0x131a35ec19f0d79) (w 0x187c73844c7858a 0x1e6630c87989007 0x9aa0b5c19702d5 0x68418f426b84de))) (q (q (w 0xece1d98414900f 0x188a20ac1b11969 0xa9c3e046038c06 0xaa615487c0854f) (w 0x1f020e1c1c30f81 0xc8c3e041c18382 0xab615687c08647 0x1f02151c2a30f81)) (q (w 0x1dc3e042a18542 0x1d603a87c080ef 0x1f02039c0730f81 0x71c3e0406d80da) (w 0xc8619087c0838f 0x1f02157c2af0f81 0x7dc3e041f583ea 0x7e60fc87c083ef)))) (q (q (q (w 0x1f020ffc1ff0f81 0x72c3e041c5838a 0x89e11387c08397 0x1f02114c2290f81) (w 0x257c3e041fb83f6 0x8b611687c09013 0x1f02119c2330f81 0x83c104422f845e)) (q (w 0x82e107820a8413 0x7520ecc20f03b1 0x83c19a41d5841e 0xb3610782cc866b) (w 0xb9216fc20f05bd 0x4087420f841e 0xd7c16388dc821f 0xb960e485b2858f))) (q (q (w 0x1f0626b885d0cf1 0x114e16082c508a5 0x37ea406c85d1d79 0x203e1c688570d62) (w 0x18f42d186b111a1 0x1ac636789ea8c7b 0x16a670085a911f1 0x3aec74b84130959)) (q (w 0x36443048ccb129a 0x1cb2256c67f0a8a 0x694537472d8946 0xb5a41ac2ad105f) (w 0x8ba41cc1310026 0x71411748419316 0x1d418248458552 0xc846cc43058642))))))) (q (q (q (q (q (q (w 0x1f261d587c89093 0x246242ec0151da5 0x7ec007485f8e8e 0x1496156852490d7) (w 0x15bc2b6854718fd 0x1584102889890ef 0x220633f85130a8e 0x912442c0090fe1)) (q (w 0x5ea444c2a90546 0x23c105417b89a6 0x224e1508b7a911f 0xfe058803f0159) (w 0x1232011c02303a9 0x196407d8bf70b7e 0x226e00087e88b7f 0xe9432f859b0ed1))) (q (q (w 0x1c94200802508c6 0xd6c1ae81750936 0x367408a814c804b 0x9640438528822b) (w 0x19a416842598946 0x3c418b831506ee 0x3a148c98b0522 0x384439042d180de)) (q (w 0x7ec0938316874b 0x2f3c60985228803 0x2ebc465452388e6 0x289c08c814d0292) (w 0x227613687f08a53 0xadc55480390f51 0x6cc6b181b90262 0x4c23d4c8d700d2)))) (q (q (q (w 0x148a44fc0350076 0x2ec45e745238232 0x165c0e5894a914b 0x22de1d088d2915b) (w 0x1ee5b6839b00f5 0x16b429f81db1b41 0x6222d6c60d14ca 0xc0245cc4c91b0e)) (q (w 0x83c07048bb8742 0x34fa070c147029a 0x36a408a48bd87e2 0x233622a87a6822b) (w 0x2f3a452c4731149 0x11cc5d98045808a 0x10402248d38012 0x1164c583048083))) (q (q (w 0xcc410181c90501 0x1bc46d430590ce 0x8c2198c149029a 0x8ca106c235041a) (w 0x22c618b83151162 0xd9a470c2a90469 0x9d449443678392 0x222a13ac2951b6a)) (q (w 0xd7420a48e3802e 0x130220ac88b107a 0x1b45bf48e787e2 0x21f47298abe91df) (w 0x164c50486c310d2 0x6dc2d348f78cfe 0x2a8c5ed41b78bd2 0x169e2c988571696))))) (q (q (q (q (w 0x8d247cc38f1aad 0x7dc02182450382 0x2d4429b83f28087 0x6cc43a893491fb) (w 0x23fe0fc87d490eb 0x16bc6178cf91365 0x2e841a686611112 0x214a1a6c5f1112a)) (q (w 0xe1446848538aa6 0x241644a8a8b06b6 0x119c55186a9167d 0x164c6fd88570916) (w 0x24143f7893713fe 0x37ea484c6290d22 0x5dc3ef85db1c4a 0x290c6174177920a))) (q (q (w 0x7523efc1c91402 0x2ec13e49058056 0x10c116490d8be2 0x244666d83e28087) (w 0x2442447c093111d 0x1e7e2668a1d0f3e 0x19742358f4317bd 0x17d45e249119052)) (q (w 0x141c6b54913838a 0x2041538266922b 0x7142d84917838a 0x1d4007491d8bfe) (w 0x21aa490c06f123f 0xba2435c8b10386 0x34418342e98382 0x49c25d40d18216)))) (q (q (q (w 0xba2085c2af03f6 0x3962093c2af05ce 0x1a841ea42e78496 0x122c244801308ce) (w 0x1c2a009c8e31116 0x397a174c92710be 0x247c11a448989d6 0xfec2c082a30086)) (q (w 0x724433877901ba 0x3c45a98ad687f7 0x272c61b80650a7e 0x1a861908dbe89d7) (w 0x2bc041809107c5 0x2541f1403f807e 0x22c60ed822c8123 0x222c41e82b305d1))) (q (q (w 0x247e02d8a2c85d3 0x2236471888d1541 0x245a139c273025d 0x70447049238bfe) (w 0x16dc1c2848a8383 0x21ba494c5db11c3 0xd7c6ef486f8b22 0x24b641e888b1c22)) (q (w 0x108c13383f908b1 0x1fda1fcc0810162 0x1ee222cc7ef1be6 0x11046944085810a) (w 0x4244904935911a 0x314c1464109829e 0x16c42d989a107fe 0x20da0a7c5970392)))))) (q (q (q (q (q (w 0x16c42d985db070a 0x95241bc5970392 0xa9c05849398586 0x8ca058c1970102) (w 0x1420fcc2a303f2 0xefc0ff806d0246 0x18c4137829c8467 0xe642ee8b71180a)) (q (w 0x1d443ad87351c0a 0x9be22087650ec2 0x252e38c8ed10dbd 0x3cd24a7c3ff18a5) (w 0xec4798495383ce 0x82e142820a92ab 0x321a0d0c1a116f1 0x1c92341c35d0d06))) (q (q (w 0x255e56586df04f6 0xa5c35180f300e1 0x25645578e8a92b3 0x29c41454959852e) (w 0x139c60e495f81ce 0x90c2e54963801e 0x21604287d68487 0x11fa18dc31b1341)) (q (w 0xb0c475447f8692 0x25145fe86348b97 0x23ae14d84450d46 0x28040e785ff1381) (w 0xaec234865e92cb 0x7cc2a0857a92e3 0x75a2a0c4411a66 0x1d3c371859502d2)))) (q (q (q (w 0x86c14a81b10732 0x1a42a088d70d46 0xebc1d684411ba2 0x11e023820a82d3) (w 0x82e7438d730d31 0xebe0d88b7512ed 0x23a22a0c0590685 0x94c34c457b8566)) (q (w 0x15c439242538d3a 0x1a760918c3a8ae3 0x1d3e0368073001d 0x148e26883210a45) (w 0x1b403988b502d9 0xab462f85370106 0x3c04188ee82db 0x8ba0b1c16307c6))) (q (q (w 0x65c0b145378392 0x361c7a583c2916b 0x246c34a893492eb 0x4e42b74935959a) (w 0x2b9404185248273 0x2abc24645258f56 0x8e45568e2092f3 0xe9c68184ca92fb)) (q (w 0x5046f34981928e 0x13440728c188283 0x243c3fb498588e6 0x1fcc288893a930f) (w 0x2ab24c3c9870fd2 0x132a4c6c92f1962 0xeee1dd81fb096a 0x24841e983a70c91))))) (q (q (q (q (w 0x1aec69b44b580a6 0x11043f881130c1a 0x1024288850f0c93 0x11042b784e90a7e) (w 0x17624c7c7e9124a 0x231c33484cb0856 0xc8408c898b1092 0x182c2e845d98772)) (q (w 0x1aec2658d370cce 0x1104288850f0226 0x246a424c4e90a7e 0x185435f871f03e2) (w 0x381401a8dcf0ebe 0xfb454e8e0907e2 0x177430240358882 0x2b8433f815f040a))) (q (q (w 0xacc2658463006a 0x13a442487d90226 0x1764492856f0a7e 0x128c4c785b90772) (w 0xd63dc84410812 0x20f46bc838f1bad 0x1fca1f8ce051116 0xd64c383e3006a)) (q (w 0x37ac28281bd1e99 0x1c4c00a805705ce 0x21dc09a883f16c6 0x24942a384411602) (w 0x4ec70888808813 0x13a448788050cfe 0x128c204893b124a 0x1cdc275829c8bb3)))) (q (q (q (w 0x9ac6e78e2f192e 0x11043c187ff148a 0x102449285471276 0x3c4097471f8946) (w 0xf8c38f83b90992 0x139c492853f0bb2 0xd42af866f0256 0x37ac6eb8f4c8bb3)) (q (w 0x151c5b185050e1e 0x2b6a282c057002a 0xf2e2b684330796 0x20fc00a80570a0a) (w 0x200464a8015826a 0xd601a84a30bb2 0x236a2ecc3e50c91 0xadc0a286e7005e))) (q (q (w 0x34dc1f881df10f2 0x381435d838f0906 0x98449085d90b72 0x14fc25181950226) (w 0x1d6c3878b610a0e 0x11042b7851116c6 0x151c1f2854307b6 0x1fa401a87b9124a)) (q (w 0xfc62de897083bf 0x9ba0efc1df0fe5 0x4e469384eb0022 0x1c7c20485470b72) (w 0x249449d853f09d2 0xd41f284a30882 0x157c337812b09ce 0x54400426f83be))))))))) (q (q (q (q (q (q (q (q (w 0xf9425181df04de 0xeec6464015806a 0xfc40f84035828a 0x345c79b81030d2a) (w 0xd9464c823b0d0e 0xacc445883d049e 0x21e401a86a083bf 0x9841f181df0fae)) (q (w 0x128c3fb8113121e 0x144428385470a7e 0x1cfc5b187190dea 0x1fba01ac19516c2) (w 0x99c0d481c513f2 0xdac4bd82a90112 0x1f5c68185f714da 0x65429f87f7006a))) (q (q (w 0x2d8439f81df10f2 0x14445b186f50e32 0x1f5c25a84a30a8e 0x1bd438c873f03be) (w 0x2b442518b6316c2 0x14442a3853f192a 0x4640a240358ade 0x33c0ae40898642)) (q (w 0x2c43d089e7048a 0x6543d58077055a 0x110c058c43100ef 0x543dc803502bb) (w 0x222c77c883c806b 0x1ee4058856c83bf 0x5401a856d0886 0xd604880ae802b)))) (q (q (q (w 0x20fa00ac0150fd1 0x4d464a84a30a0a 0x4d402f80570796 0xd2058c7e9192a) (w 0x5201ac19718be 0x37cc4c640158162 0x2c62a185470cfe 0xd4130c44f07c5)) (q (w 0x22201ac2ad18be 0xb24490800f01b6 0x99e19084010626 0x36c746802f001d) (w 0xe9c4fb402f819e 0x1b403983d3001e 0x1b1a067c03500a6 0x9be0ef837b08ee))) (q (q (w 0xe04679883b13fd 0x1f5c1338e8106ee 0x63443c81130fee 0x144400a85630a0e) (w 0x9be74b826e84cf 0x542b1851104ce 0x1f5c25a808884cf 0x2260c6853f0aca)) (q (w 0x110c22080770fe5 0xbc04485690862 0xe1c550402f9c36 0x18d45958c99013e) (w 0x1fcc1bc837b1c5e 0x15942a187c70d7e 0x11043f940779c36 0x1de01780770ad2))))) (q (q (q (q (w 0x1a341c3875d1c09 0x386c0588df30e2a 0x1f1c1bd837903be 0x18a470d84a30aca) (w 0x2240ae85688113 0x54133802f00ee 0x238c36e402f8f72 0x1a5408186f30916)) (q (w 0x350203bcacb0566 0x232416a40899cf6 0x1d2c44c837d05ce 0x224287850918fe) (w 0x2cac3098103826e 0x1fca0aec089026e 0x159c2b1815d019e 0x31e40c787ab031a))) (q (q (w 0x1a4a067cd030fae 0x25a438e895b049e 0x139c00a80cf1c36 0xbc2af866f0256) (w 0xe3c1c682e8819f 0x144448c812d07aa 0x222c41e82b30ace 0x122c4ad88f882bb)) (q (w 0x93c0ae82679596 0x33c41e888b1db2 0x9ba00ac02f002a 0x1fa2017c5630a22) (w 0x183449a4015802a 0x2f52067cf3706f2 0x18456d415d8ab6 0xf341ea83e50756)))) (q (q (q (w 0x16bc01583850746 0x142427940618b62 0x1a1c59d83450a86 0xe3c2f786f7153e) (w 0x171410a83d5070e 0x176c03085910c1e 0x14646ac8dcf1c5e 0x11042cd89550c1a)) (q (w 0xf8a030c0150fe2 0x17f42ff890f02ba 0x18603087f282bb 0x19fc22084070c65) (w 0x24bc70d87f3042b 0x184137c5110d06 0xb263c68e4c80c3 0x21d2174cddd0fdd))) (q (q (w 0x19bc174881b0dae 0x377440f42e98abe 0x184174826f1046 0x29dc6e74061802a) (w 0x1eac0ae863885d3 0x1e5a1a2c55f0a0e 0x15bc2b4869b0a86 0xd121ddc4411c36)) (q (w 0x3a321a2c4410fa6 0xeec14b89470076 0x1f4c09283451c36 0x1843eb80150882) (w 0xec13787f68077 0x21d43f7403b8fe6 0xec2af866f0dae 0x112440f4061802a)))))) (q (q (q (q (q (w 0xec00a806104de 0x5945be83e28077 0x24c5ea81810ab6 0x4941b583730702) (w 0x3c32030c90f032e 0x113c04a89c50ab6 0x1f0a0b2c197024a 0x198474f8a070046)) (q (w 0x4fa011c6b702ea 0xa146c383190cd6 0xd1608c83810312 0xeee1e6854107a5) (w 0x236a1e5c343169d 0x11540d083f180d6 0x243c1f1853b0106 0x208c3d8816500c2))) (q (q (w 0xdac46d81748803 0x2f2458f83531d3e 0x2f221a9c5f70b2e 0x2a042f883531366) (w 0x20c22a806a86a7 0x243c11b83e311b6 0x2e2035c50702ca 0x24c41a94237820a)) (q (w 0x1f0c5c7889886a7 0x752203c1a90356 0xd9405387c3048e 0x75620382db06b6) (w 0x2344203c1ab06c9 0x1d040ea838512ee 0x1424288850718fe 0x194c2e141d58a1e)))) (q (q (q (w 0x11566fc86170756 0x86a0eac5f103a9 0xb5202cc05903ce 0x41415b80b91e7e) (w 0xe3c24183b10dce 0x14240338f1107a6 0x8da082c6f90dfa 0x254c19f86e7153e)) (q (w 0xad414f82d5075e 0x1cdc37c82390476 0x8dc0ea87f6846f 0x143c2b081050f56) (w 0x37743f784a318fe 0x756288812b0c52 0x1e1a082c4430209 0x39ec14f857512a6))) (q (q (w 0xfc211bc2390476 0x243c1f180230106 0x6542f8816500c2 0x6442b684310fee) (w 0x1fbc0ea81050f56 0x141c2888c7f0e12 0x1f5c095803b0946 0x8e00a84551bba)) (q (w 0xe9c1d883cb0995 0x924135829e820b 0x1cd4746895300b2 0x1a241dd8b610886) (w 0x115429f8543020a 0x17241be41059596 0x3a3455a82370762 0x1c1439387430e66))))) (q (q (q (q (w 0x10e40c887010dfe 0x4142b4856b0886 0x18a400a84550046 0x1f5c08c812b0076) (w 0x28c0d5807c8047 0xedc01e80370436 0x1fda01bc06707a6 0xdc3d5840100d6)) (q (w 0x15842b18e05071e 0x1d6463f86ed0a22 0x128c284850f0e4e 0xb5420382d6806f) (w 0x186c32b868700d7 0x1d843a0879b006e 0x1424288862918fe 0xd4c3f840378a1e))) (q (q (w 0x112403ec7ef0fee 0x151c219856d031a 0xec00a8511006e 0x121a01bc0230fae) (w 0xe9c26580a388c6 0x150c29f8e1b0776 0x10e4058807c820b 0xec3148195020a)) (q (w 0x2b2c01187d70232 0x2c600a803704ee 0x17ac2b5818d00f9 0x8c01b82770162) (w 0x1f5c01d8629002a 0x3be47328e8e8047 0x3d3403582d50e82 0x227c1c78007056e)))) (q (q (q (w 0x158c4a28e150112 0x1a414b8b070ace 0xde288850f0f72 0x14fc09280a30989) (w 0x195442c8ef880d7 0x121c38e8e8d0072 0x1a414b89690112 0x9dc03585eb0f72)) (q (w 0x8c27380371c36 0x542af866f0fae 0x8e01d86290946 0x356431b84130ded) (w 0x345c1098211132a 0x20f444581df05ce 0x57a01bc44108fa 0x1dcc6cf8695153e))) (q (q (w 0x77c017868706f2 0x14242888e9d0566 0x545ac8dc50a1e 0xe1c01b402f8046) (w 0x15a413b848b17ea 0x9ec10a40378882 0xde70d8037125e 0x77c74681e31a2d)) (q (w 0xdc3f94039907a 0x255c038868e806f 0x28dc63485eb02b2 0x2db404a88de8077) (w 0x386c01c406b8f56 0x2b2c74e803b1b8a 0xdc3148dc504ee 0x8e0118015005e))))))) (q (q (q (q (q (q (w 0xbe30a82951ab1 0xde16a8efb05ad 0x2ab43a983991be1 0x37d44c487910362) (w 0xad4710835d077a 0x142c289867f0472 0x8e01187e88073 0xee2a384370ad9)) (q (w 0x2aba01ac1970069 0x1c6159812f1a12 0x198431080ff07c5 0x22d203ec6510c96) (w 0x22649982ad02ca 0x17d40e28eb90b6d 0x2d1c49540b18552 0xd8c3e7800e820b))) (q (q (w 0x135c192852882b3 0x24142d7415f8232 0x17c45d08661185e 0x198c5dc41d58d92) (w 0x4945ea84c506e6 0x84e1b989228423 0x1fc20e8051001d 0x1d3c54c89d1015e)) (q (w 0x65c0c1818902a6 0x8ba028c0930542 0x48c3a7800f0396 0x2be1508051023a) (w 0x1d3c007802707f1 0x36f40b888ef02a6 0xa9c1b9823f032e 0x5045ea40278102)))) (q (q (q (w 0x5060cb84790ab2 0x132433380ff19dd 0x161c092887f19e2 0x41207fc55509a6) (w 0x3d2418b891d03ea 0x1341008cac82e3 0x1324331866b15fe 0x15540928585098a)) (q (w 0x85636584d30012 0x173c36681670f3d 0x36141f1416799f6 0x1b342aa81990b42) (w 0x1f4442983e2845f 0x274a0c3c6cd030e 0x1ee41d389730646 0x3c290838517e2))) (q (q (w 0x11cc2838bfb1892 0x8e60c787b4846f 0x2db43f78d630a4a 0x1ee43eb82b31ca2) (w 0x3c11b80410fda 0x11cc2908bfb1892 0x1fda11bc7e90a0e 0x8dc13bc7ed0a22)) (q (w 0x75420c42379a8e 0x22cc1ad82d4853f 0xc8c3eb82b316da 0x2e6411f829f17a6) (w 0x8dc26781010a0e 0xd8e13b87e886a7 0x8de11b84cf06a6 0x1f65d085f100f9))))) (q (q (q (q (w 0xd6c35c85db10ad 0x243c03e87ef05aa 0xa8c19187d70566 0x2e6411f829f17a6) (w 0x2428387e90fe2 0x141c11b88310202 0x141c11b883106c6 0x2f3c1d383cc80fb)) (q (w 0x1fb41c284410e9a 0x2fec29087f30203 0x1f4267850708e6 0x251c1d58d36846f) (w 0x166c220860d0d22 0x2a411485b6853f 0x224c04982a107ea 0x1eac1098083194e))) (q (q (w 0x17f4492818d031e 0x14fc14f867916da 0x297a114c0090fe2 0x1fcc10887ab150a) (w 0x367c1bd80368423 0x8441a9c7d70566 0xec69b42118d22 0x183428785090d22)) (q (w 0xa0c028437d8882 0x361c1c180518312 0x2aa141c0090992 0x5d2055cd8715fe) (w 0x199c01485b10d5e 0x72c05584c30116 0xa0c3a6812300fe 0x6340c787ab0e9e)))) (q (q (q (w 0x19cc191801906fa 0x166c11482110cf2 0x243f887f30a0e 0xa63f6850f0a12) (w 0x2d1c08281f5062d 0x22e17883231a06 0x2a457f80c30e9d 0xa84049889311de)) (q (w 0x2db40138083194e 0x24940c6818f0f56 0x243f987ed0a7e 0x131433189148157) (w 0x30e0458125047e 0x2d8c06180710fad 0x16942ed850f124a 0x1c600487f10b26))) (q (q (w 0x24c03f842313a1 0x1d3c653874d0542 0x1eac00c80270506 0x1c40c6818f0186) (w 0x164c2d285db0156 0xa449b87ef0832 0x243f887b90a0e 0x663f487ed0fe6)) (q (w 0x243f9829f0fe1 0x5e41b988908053 0x2db40b8808b02fe 0x38c2db40718646) (w 0x20c653889307ea 0x6340c787ab0426 0x1c42fe87d7124a 0x1c629f84b916da)))))) (q (q (q (q (q (w 0x17fc48e86611229 0x4940b8808b0702 0x38f405740ab8646 0x17f404840af8126) (w 0x243c0578ca70706 0xa8475840918426 0x8343388e83015f 0x48c0e5807f00e6)) (q (w 0x63c3d580910e9a 0x1c4055837d031a 0x1fc4283859b0052 0x1fcc004850f0a12) (w 0xec473e40298fda 0x1d3c1e980b30756 0xacc0548d0900a6 0x329c3eb82a10126))) (q (q (w 0x1eac01380830116 0x2db4492818d031e 0x16942ed85070a7e 0x1fc43f684410b26) (w 0xc9a038c7f30012 0x1fcc283808b004e 0x1b6c01d8ea68107 0xacc68485930b4a)) (q (w 0x24c0cb80508077 0x1fc03980a880a3 0xa8404980510e9a 0x3b0c0138197194e) (w 0x1c404187d70076 0x164c2d285db0a0e 0x1fcc00487f10fda 0xa449b87ef0832)))) (q (q (q (w 0x8dc3f487b90032 0x14fc4f4401980fa 0xd8c013c67f1062 0x141c3fb87f30fe2) (w 0xd7c2bc40298012 0x1f400c80288077 0xa600b83988033 0xb5a00cc0190fe9)) (q (w 0x154c00d40518052 0x361c265401b8a9e 0x11e40ab818300e3 0x20e3068e0480fb) (w 0x36b2038c0710311 0x2abc5334091871e 0x15ec7a183790e4a 0x24e1598d5f1b3e))) (q (q (w 0x157c3fb886310d9 0x2a600c87f509a6 0x10d4318869705a9 0x1f5c1598e2d061e) (w 0x157c25186790646 0x243f8860d09a6 0x20c43f485150a1a 0x2a42aa87f30a0e)) (q (w 0xb7a054c0190fea 0x2ae3fb8b9b042a 0x9e00480270fe1 0x1f5c09a818d01fd) (w 0x1fc420c80690126 0x1ee428380270012 0x1fd405487f30156 0x1612013c5070032))))) (q (q (q (q (w 0xf841f184510aaa 0x134c013817b0d9e 0x6628380190fea 0xee42e8842b027d) (w 0x24e3e087f4804f 0x57c1a940a98032 0xd8c3488885032a 0x1fd428380a918b6)) (q (w 0x21444ba40a98032 0x367c1bb85551186 0x1f04438815f0fae 0x135c44280a90abe) (w 0x141c00c87f50012 0x8675b80208033 0x2a61ae835f0e49 0xf8a055c90f0111))) (q (q (w 0xe1c55640b391fa 0x121c245869908ce 0x38e0b289508187 0x20e40978e0d124d) (w 0xe3c24540ff8566 0x3b6407f80f300f2 0xd74421829680f3 0x11c18c40ff954a)) (q (w 0x11e6c38de70cd6 0x1334295801b030d 0x5c63068d58827f 0x2482023c0470311) (w 0xa6c0b840d381a6 0x2d841c38f1082f7 0x9120bfc4430ad2 0x72e057836b1baa)))) (q (q (q (w 0xdac15381c307f1 0x72e03f80af0396 0x83613d8b891131 0x13a108c35d1739) (w 0x13e2b4869b16c2 0x110404883230fae 0x1104048804e842b 0x16dc0328a4e809f)) (q (w 0x84c2ff81c50f56 0x84c04587d68427 0x266c220859b009e 0x133c3dc87e90fe6) (w 0x1fd400c84d30fda 0x1fbc48b87aa809f 0x249c2ed87d70116 0x1c440de82d906b6))) (q (q (w 0x1e9458485e516c2 0x63c3fb84291c5a 0x1104442893b0122 0x1fcc26787e90f72) (w 0x13e02787f50032 0x249c6af870f0151 0x134c02787ec8427 0xdc423404f8fea)) (q (w 0x1464243865d0caa 0x1fa42208691110a 0x150c1084229899e 0x38b45848aa51bf2) (w 0x221428c87f70cfe 0x11a114c4410452 0x9ac10e4047824a 0x8a43f941e183c2)))))))) (q (q (q (q (q (q (q (w 0x196459842298f1e 0x13a11bc4871d1a 0x13e3fa80190452 0x14e407481010931) (w 0x406239855f09ee 0x8a602787f50fd2 0x266c2cd82150cf1 0x643fa804f0452)) (q (w 0x13c3fa8b970fe6 0x3a10ac7b90abe 0x19546fc42298f96 0x1fc40988487046e) (w 0x40403480090fd2 0x25245e741018fe6 0x251a11bc0690c8a 0x6ac233820d0756))) (q (q (w 0x1fdc243865d05ae 0x4043f488850a32 0x1ee43f982370882 0x13c3fa8019042a) (w 0x1fd402786470203 0x1b542aa8676841b 0x2bd43f742158ce6 0x13c10a87f4846f)) (q (w 0x11140484215841a 0x1fa441e821300f2 0x19e419187f10fae 0x1fdc11b80090b36) (w 0x1e443d867880f3 0x404106804f0032 0x13e3f982150fea 0x6e2a9804b0035)))) (q (q (q (w 0x21fa025c0ff0fad 0x12c3f481250146 0x643f6820d0fee 0x8543fa804f0202) (w 0x1fd43e0804b8f72 0x66c12d88b8809f 0x5ec1bb87ab0226 0xc943eb80799b3e)) (q (w 0x243f8844109ae 0x3c08b8c128147 0x1fc4220807881ff 0x1f5c08c85ac80f3) (w 0x135c3f880a300f2 0x22e203cc7ed0012 0xddc0898555033a 0x57a051c7f11b3e))) (q (q (w 0x135c05187d70346 0x2e9c46140a38012 0x28c03c4101833a 0x643fa804b009e) (w 0x2a14223404b8fe6 0xd6c38e404f8f56 0x351c26787e9127a 0x1fa476c8e8c80f3)) (q (w 0x3052051c67f1bf2 0x22dc5f2874d1ca2 0x1ec6114117899e 0x1fdc051807b822e) (w 0x1e600487f100f2 0x8d42db8a0b1ca9 0x8fc15485f5038a 0x1f5c19189d30116))))) (q (q (q (q (w 0x1ee43f6800900f2 0x256c3f440799856 0x22e6a387ef099e 0x2a2051c0790fee) (w 0x45e6af883d04e6 0xfdc04a8ce917c9 0x2db43e688311846 0x5b406b816282bf)) (q (w 0xab40af83dd07be 0x45c0c6818f0f56 0x157c43d8df30fd2 0x35e3fa804b110a) (w 0x35c4e98df30fd1 0x1e405187ef0116 0x22e3fa804b0032 0x1fdc3eb832317a5))) (q (q (w 0x274c22c87e88147 0x1a443eb832301af 0x12c03c808b0146 0x351a045c0190fea) (w 0x1fa2051c4a3001a 0x1fbc367893f101e 0x1e400487f10fda 0x6404580a30fee)) (q (w 0x38a03cc7f50096 0x1eac5d988d3119a 0x240c6818f1a06 0x2c1c17884cf08e6) (w 0x12c3fa89d305be 0x24f2045c7b900f2 0xd7c06140a380c2 0x1fdc33f8cf51bf2)))) (q (q (q (w 0x1f5c0c787ab0146 0x1fa42cd8f07160e 0x18a400c808b0832 0x1fc403c87b90096) (w 0x1fb203cc7f50012 0x12c3fa80791856 0x504155841e80f3 0x307c5b6408b8ab2)) (q (w 0x44c26b8473182a 0x5fc0c88b6a8147 0x22e4394853f0e0e 0x6546cf837706f2) (w 0x351c3fb88e91abe 0x1f0409584d70566 0x1fa408980090fe2 0x27743eb40a38146))) (q (q (w 0x1b3c08040a38146 0x28c3f68abb09ae 0x643fa804b00f2 0xeb430689e28033) (w 0xc2444781888097 0x28e2a589e880f3 0x1d12071c9c30325 0x4062a488330ede)) (q (w 0x21f208bc5db1789 0x262c77b415f91e6 0x5b6490814482c7 0x5ee24d85070ad1) (w 0x5b20bfc2e71c99 0xc8408881951266 0xe0427f411181be 0x1674069811482db)))))) (q (q (q (q (q (w 0x45626d8321033a 0x11942428e010685 0x23540058806841b 0x2e7c26d81a316be) (w 0x136433c421381be 0x311a10ac7f50646 0x1fb211bc60d0e36 0xa0e004825b83de)) (q (w 0xa5e00c87f50fd6 0x654084c1090661 0x37c0ca8a868537 0x1fa47a787f6853f) (w 0x643f58623052e 0x84441e42a18fea 0x1e942a185470c0a 0x38b433f8d5f0882))) (q (q (w 0xa9e00c87ea8423 0x8da16cc8850fe9 0x4ec3c44237875a 0xec422085190cfe) (w 0x1fac11b87f085bf 0x1fd415080090032 0x85614b82150fae 0x1aac29f819904e1)) (q (w 0x22141d684d90a5a 0x85414b80190fd6 0x29ec44242378fea 0x1ee4188878a84e3) (w 0x8dc3f582710fae 0xa5c3fa8019042a 0x1f5a10ac7e90fe6 0x1fd4442823796d2)))) (q (q (q (w 0xc9610a8309854e 0x221419283230095 0xc963fa82a1054e 0xcc414d80db10b5) (w 0x21ec0cc87b909be 0xa5e19287f5052e 0x19fc35580a31bdd 0x396c65c86eb01ea)) (q (w 0xa843fa82a7110a 0x2212051c297042a 0x12c44242159e2e 0x28c3f582150622) (w 0xa5c15087f50032 0x39e401a404b8fe6 0x322a03fc07300fe 0x28e2a2858b1e0a))) (q (q (w 0x8d40b6886b0209 0x3a0b6c74f055a 0x2b940b6812100fe 0x5b203fc9330f56) (w 0x1fc57280e91796 0x272a03fc9330f56 0x1f5c191807f0a8a 0x12c00c83ad129a)) (q (w 0xa9c3fa80090fe2 0x162203fc7e90fda 0x13640cc852d1096 0x1fc36787e901d3) (w 0xc2403fc7f50096 0x5b4191867482db 0x9dc243416d8fea 0x88c232816d0d9e))))) (q (q (q (q (w 0xa9c02587f500fe 0x46008800e80ff 0x1fc16c8c390fad 0x1d146ed416d854e) (w 0x85616a835d06be 0x3a205ec0bd1051 0xdcc0ea40e98d9e 0x1fd43648539137e)) (q (w 0x75603f804b0be2 0xa94518860b10d1 0x2e64583818f0f56 0x1fbc53a853903b6) (w 0x5b402586c903aa 0xa9c03f83ad0fea 0x197447641d585b2 0x332c30c8214852f))) (q (q (w 0xeb417882970a8a 0xa9c0b681d50fee 0x3a43f6416d85b2 0x5b63fa804b02da) (w 0x17d404086270c95 0x2f20eac23f0556 0x32e407a84651cb6 0x1fc16c87e90dd6)) (q (w 0xa6a03fc16d054e 0x1fd43dc84dd01be 0x2f63f4807f10f6 0x15143fa8e4f1109) (w 0x1ee20b6c0190fd6 0xa7c3eb421580fe 0x8543fa84dd02da 0x3a05ec0bd0fd2)))) (q (q (q (w 0x3a4025416d88c2 0x1fa405e87f50fda 0x2f400c8996817b 0x1fac3fa8885075a) (w 0x20343dc40e98032 0x12c07487ed042b 0x20a214bc07f0fea 0x3a64106429b8a96)) (q (w 0x3f422d86230536 0xaf43fa888514ce 0x1fac05e84650ef6 0x1f5a00cc2970032) (w 0x1b3c00c87b91816 0x1fd403f80e90fda 0xdec6ef40198096 0x1fe08b88dc8097))) (q (q (w 0x167c2d187630d49 0x237433f85130a16 0x2f648382b3146e 0x24d444680cf0095) (w 0xacc16b824f0fe6 0x7c468b404b8fda 0x1b741b287170476 0x24643a380f30e76)) (q (w 0x38e44bc40e9849e 0xd7439e80a901fb 0x342412780e90cfe 0x7c61598ed905ae) (w 0x3f4392404b8096 0x142c6bb876081fb 0x2bd42ee87290a26 0x1ee2106c67f06ba))))))) (w 0x5fa025c83d0096 0x7ac1088441019e 0x33e41e87f30566 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(3,3173083187703512612868),(4,2040039),(5,123709555384467),(6,136903761068118),(8,9798991877),(9,4575301483770797268997),(10,7933054781343073214504),(12,983093),(13,8449622218285310992597),(16,66498447197159077107204240),(17,968390476238168117),(18,164643277076354404632065895226710651935256398306590764),(19,69823804979455534055235737),(20,11953940565911115702309),(22,20771155055677826996105126393778896920),(23,62128916914217),(24,3394583760066339667993),(25,30831297996714905113403396),(26,1085487366695616552),(27,558480991967395886),(28,309518863323381509590119522345),(29,68723033874473),(31,65894131807253458274287751),(32,972895731307323527),(33,56221839806623085169639464),(34,69823399006939383589814312),(35,69521425950588290358050857),(36,563017029201076269),(37,72543814002825994506248232),(38,896320791733747847),(39,8855085735856715866153),(40,97926681115943859833446450),(42,855785096552431751),(44,56627600588807),(46,1842020079102066713),(48,9335137987017414467729),(49,648580471500079129),(53,64987400675171622221717520),(54,79723788034088),(55,84121834545192),(56,69521425950599285944090774),(57,79723788017704),(58,84121834528808),(59,27808467073957205939494936),(60,4665503911648129457602633107906601),(61,136904567349461),(62,8486502193434622951574),(63,1040457419010842684),(65,98531623762699779104686148),(66,8855477610603995136054),(67,139102516093015),(68,72845824380588575295676456),(69,72846267120461842346066065),(70,614085967522769794242440265878),(72,46734613094405),(73,118207768625192),(76,139102516609076),(77,549710667369788644338594611334),(81,3800466176180469571606),(82,7933059319581545537686),(83,990895282383364229),(84,1783494176009527342),(85,76473450389659853459169320),(87,6457081081462711713832),(88,8892362084403522150440),(89,8449590688689537269908),(90,8388993063),(93,127008962437172),(94,2535551293664018793779729302724626),(95,846777896961876020),(96,968391030155190324),(97,309521886191364397971525976108),(98,1677901829),(99,4612118413475410706494),(100,12685000756),(102,101708315557912),(103,72539349643036338631802905),(104,828762947018973236),(105,959350843269783592),(106,10000425012),(107,9298280534815584747617),(108,117107988783156),(110,10268876852),(112,5030572426814613989120104733909033),(113,10626355972900219330593),(114,117108257234996),(115,10000310324),(116,20605102891491077868082918441514745860),(117,14295408692),(118,117107988668468),(119,120411020501140),(126,16948833462204113462208488191410880516),(127,65289927305011402011459716),(128,4612095893826127183916),(129,2292152473993448359870819434151989),(130,828762948428464278),(132,7969822190145161560104),(133,968374534258720808),(134,8523395679932774555780),(135,4612231016112089391159),(136,117110270533672),(138,1013427026428895272),(139,127008962281581),(147,1139511322648936488),(148,55531981676597),(155,62128715857967),(156,37480279454750158468251680),(157,563017031214342189),(159,9335137994716412043477),(160,8486488680434570231953),(167,623994323872435739228702670888),(172,6789090952341408071825),(174,9335119980317231210641),(175,309518863507853457226652549166),(177,8892371075658784358440),(178,1085485721589309585),(179,1139543211977138389),(180,1393950398656666437055989301913626438904651801),(181,990909028627521670),(182,8412688192238989131908),(184,62129319977008),(185,123709488275508),(187,633901773564526861550939979829),(189,65289853518002667821711440),(190,1121499673590530100),(195,76473450434700800018809047),(197,1121500773102043188),(208,8117490733720175542417),(219,563005485335617581),(220,6778429445),(223,67102098400679854515298439),(224,8892159400976323084328),(225,95118829854760),(226,125905692565544),(227,90718635196456),(228,125905154768936),(229,5132043908648479122925895566794792),(230,101166680678452),(231,125905692565556),(232,4538331439929351585868),(233,125905155432500),(234,77380144821933615172812945),(235,213856219611140),(236,1026915284114505769),(239,558478243322568750),(240,56628003282952),(244,18740600954530314533937159),(245,56628540227631),(246,60480052191239),(247,131956831166551),(248,30831334917225750680895513),(249,27204041017110589860069415),(250,100617059360808),(251,96218475716648),(252,8892371076208741384232),(253,100616522227752),(254,69823768085951990318964789),(255,127004801294376),(256,968374537145409671),(257,12013690932),(258,67077793251375),(259,116554742816823),(260,819750800901324841),(261,2535603291982183769008725134245959),(262,309519165702428367590812663852),(263,1116994424627699753),(265,1013427026428895377),(266,1121528813466222616),(267,508963385963290661),(272,563012082338209833),(273,16979255381),(274,558512880690389039),(275,101716033871912),(276,972895730904744068),(277,896272954856759337),(278,828759099600830504),(279,9335137992517053268183),(280,828753601908244520),(281,1040449721154461736),(282,828759099466383400),(283,819711762869428249),(284,6509764625),(286,220455974060076),(288,563017031214538760),(289,1031422182813761588),(294,562979093499682854),(297,68727664771117),(298,846777896962129972),(299,12819341489),(300,9334737114967692730421),(301,131956832206935),(303,136903762026592),(304,1085487370991141009),(305,8449626697142906290228),(306,138554371768461),(307,3394583739722824458246),(309,6912614447),(310,1040455223410860057),(311,1080932636555911221),(312,1121458435461144617),(313,1787959292192882713),(314,4612194980714175127593),(315,138553498247253),(317,68725651234869),(318,596759038729724023150413791284),(319,247727118711201797),(320,828760198978109492),(321,136905305620567),(323,846777896961998900),(324,999917878961578119),(325,846774597487591476),(326,846777896022474804),(328,8523224524996871905320),(329,2662693),(337,132503030849576),(340,132503030833192),(342,132503030603816),(343,101717106917416),(351,68173345226776),(352,12282388532),(353,12550823988),(354,101717107744820),(355,562979093499682824),(356,558506831027486764),(357,12685107252),(358,1116994422614433833),(359,5030572426814613989120105539313717),(360,689131016531509288),(361,508963386433019926),(366,463901000940683289),(367,309519165776215349383678828585),(368,1116994424628510773),(369,103916265316404),(370,1031448572635545640),(371,62127776178221),(372,76472675504756587238269022),(373,1139511873076502580),(374,1121496923536261172),(375,140754199961652),(384,968391031027605556),(385,828760199582089268),(386,65289853261297492416692264),(387,828762946817654836),(389,959370085729984564),(390,76473745600600584188248116),(391,3542202753600629358668),(397,69218825439202669124296756),(398,1022418281489924148),(399,65287897906426778783727761),(400,101717107744808),(404,1139529467276443700),(405,1153058408301273140),(406,14429610036),(407,68916889244808477129572404),(408,7969822190145161576488),(409,77380587498732847335899188),(410,1116994424628510761),(411,959367887646474292),(418,569519521387196756616023376025),(419,1121500773101920308),(420,10000318516),(421,1031425482019938356),(422,633901773564567417596147302440),(423,16980295892),(424,999917878962200726),(426,8302025742199402209332),(427,1031425481684066356),(428,9335065929424986906676),(433,138553499222109),(435,8449437548705657290792),(436,990910129816936500),(438,1139543212245655604),(439,140754468692020),(440,8117526774614707970100),(442,824254949345116212),(449,8191174119527472611470),(452,68726255362056),(453,4612185974616713781292),(456,77379554463065167384600736),(457,68726255427661),(458,46734747738117),(459,269898737031286865930041524248),(462,76473819184913245789143092),(463,8892362087703264919685),(466,1769983376590487596),(468,8117526740525082402895),(473,68726389661775),(474,56630687752217),(480,1031427681042202664),(482,1002769214332031635590257934368),(493,224306412503116),(500,51132458631176),(505,990910129817288852),(509,1085493414545752104),(510,1139511871801598004),(513,139100570148916),(514,68726255534125),(516,279803768502844412670800822297),(517,454910296910757896),(518,8389271631),(519,16948752297899146146178560586592354308),(522,37782141844153106822406162),(523,33854018585813373099032620),(524,125358553079849),(525,7584014415),(528,1031441425005322292),(530,1085494518219399334),(531,14362312789),(534,136903627317300),(535,68726725288027),(543,508967237811183693),(553,959370087005102132),(558,9482766002593492795444),(559,139104932995124),(566,508963389050380329),(568,14351972260597132320786),(570,9335083923479846879284),(575,1031427681109983284),(580,53882311630898),(582,30240126844950),(583,136903493353496),(584,8449568153646620778548),(585,8412152194057900466201),(586,563012082607030340),(587,69219010019235597269631028),(594,8389238854),(595,7010587004608040738951),(597,2535568624522595602140947095846982),(598,37783064393050166793789465),(599,67625804152854),(600,1040392542656847897),(601,1013430326977044532),(603,9335065899184054960180),(605,828762947891413044),(606,1139528917520515124),(607,950360687451996212),(608,33853944789819433645621292),(611,896316941429547060),(625,959367336950964276),(630,9482765964655509372982),(632,12913274847133786882126),(636,1085494519158907076),(637,1013430322749120654),(638,136903694671924),(640,959349193935314996),(641,136901614051380),(652,508963388110790697),(653,8117540287061985271860),(654,1085494519158644788),(655,990910679573217332),(657,69521167687164059169529896),(659,139104060399804),(663,8389255176),(664,981903480318443653),(666,140754468642868),(667,8449401510561984184360),(670,2271877492634384626566694634569744),(680,309521885637935053062493675574),(686,1035875746742345753),(696,17531453733450004876558340),(697,9335178524913900683425),(699,71939609680689989180268552),(701,562980193548214313),(702,68727060938860),(703,558498034934464556),(704,102815344263220),(705,8449491592452016078900),(711,1013427026496004244),(714,213861857525859),(716,1126026365982359730),(723,307042983466207710022134759492),(724,2089338282685950365831891876200454),(735,3800475183379724541977),(739,8191322699277344890918),(740,56629546967087),(741,1017933926738911284),(742,37782990552020230328475692),(746,68177841807444),(747,9297717512285738139702),(758,9445872499604612448308),(765,532377689077271942102002049032),(768,130299712036944),(769,6510272597),(770,2535603291982183741980529763196974),(772,68725987008559),(775,62129319985231),(776,508963389318815791),(781,13503566162689428013134),(785,8322211925),(786,1139540462861664350),(791,8117414157132810461236),(797,8302034750498168823961),(798,563009883583717429),(799,9335178533711067709628),(800,30830929201459865328386116),(801,3763527634444456624153),(807,62129319837743),(818,1130506872912248884),(822,136904298405940),(832,68725852823612),(833,563003285439995957),(846,999917328870793351),(847,307042983687550624507871477797),(849,26391030841369),(851,9335043396577402855492),(852,55529901105197),(854,8389255236),(856,1121528813467639992),(862,1153045214430617745),(876,1013432526134952140),(877,30238717452295),(878,216055242866692),(879,218254266122244),(880,255033179546553311831286497284),(881,213858904293420),(882,222652312633348),(884,1080947483116642342),(885,463918594938707993),(887,55531041775623),(888,3186967),(890,3252503),(891,37480722248671019093557292),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(906,1819522973162725429),(908,3252519),(912,216057927548972),(913,2535581003922877761965156278419502),(914,217707194990636),(915,216060075294796),(916,222105241501740),(917,224854020571180),(918,16979533911),(923,3350833),(924,4575224928077240451148),(926,67073900716079),(930,283758665985802284),(931,1751930493294796804),(932,963886880704634934),(934,14429642884),(935,80274080735272),(936,3252549),(939,3187015),(941,3252551),(944,222657145061452),(945,14647120165776485146642),(946,217709342736460),(947,14757823148216879308818),(948,218259904036963),(949,1139547611097374772),(950,76473782309394411600511012),(951,8389378095),(952,222108194734179),(953,67076719501344),(954,3318111),(956,828752501658509364),(958,56630687965263),(960,68726255132717),(962,12913153249393488076878),(964,2213848004917117394950),(965,123709353820313),(966,7382474811),(969,1121528813467394201),(971,3320765255822310834192),(972,56631627276335),(976,936845489315389576),(977,4575342035962545569839),(979,7674768860557446545543),(980,3726485526409218695193),(982,108310284689493),(983,1139528365683712054),(986,2147688465),(989,13503521121195059208270),(991,4169428083652954857497),(994,1139547059529613432),(996,3800484189480541011972),(997,118761685901447),(1002,1085494518957334694),(1007,9445872508951534665768),(1009,139102583955577),(1022,727939572700690847966047551493),(1025,8892371079507343696007),(1028,136901613223976),(1031,563006585048834101),(1038,67077793480751),(1040,139102583201876),(1044,56631157776466),(1045,1139548160517644476),(1046,141303419248764),(1047,8892344050210917417096),(1049,8389378110),(1050,8892344033168151609384),(1051,69823915254531130474790952),(1054,4026982453),(1056,8523220017553651859496),(1058,8892362062961568710696),(1062,454892702577008665),(1063,14295408774),(1064,68010194893611054185111712),(1066,34088551882774),(1070,46733942235141),(1071,963154829515184409838279139332),(1072,141304224751712),(1074,8302007711854148894856),(1075,101715093651496),(1079,125905088127075),(1080,10805780576),(1081,37782363340203724858834988),(1084,101708449775640),(1086,8389509214),(1089,968374535333134468),(1090,2039910),(1091,8389509182),(1092,132503634845736),(1093,3691421732),(1094,508960087898234885),(1098,9445872508951536042172),(1099,1153060608666992819),(1100,3320765255823988736044),(1101,14228070487),(1102,1013428127953371161),(1103,4764934151),(1104,15089720408761308700718),(1105,1040379346839592985),(1106,8486475169637701173382),(1107,55529364168745),(1108,62129319952446),(1109,76473708756679523212951740),(1110,1040457422299242536),(1111,14832804046),(1112,828759099465596967),(1116,69521425955105634350530710),(1117,8449577176787116400692),(1118,32946733884755247819505708),(1119,77380587354569826074599492),(1120,1013427024415604872),(1121,123709488152729),(1122,1080990919329956006),(1124,6308741171),(1125,84122639843460),(1127,16980353230),(1128,46733808074805),(1130,100615582834820),(1131,454892702174330905),(1132,117108257235078),(1134,8389492796),(1136,1062975417147424853),(1137,37936842579973),(1138,7969822190145161461893),(1139,33853944789828779494457388),(1140,562979093835259945),(1141,1040393639081222161),(1142,53332153090118),(1144,563000535184474158),(1145,33854018585810625662386222),(1146,15053106167432971141196),(1147,37782732347149391365619756),(1149,68725986926624),(1151,1085494518957334568),(1152,1135031365005623451),(1153,6567824606745649446964),(1156,77380587593326027602567221),(1157,103912238432364),(1158,76473450493252543580897332),(1159,16980336855),(1160,255044061059634071796221026329),(1161,1085494519158644776),(1165,34088551882790),(1166,1139536614974136360),(1167,62126970511365),(1168,84122438541352),(1170,62128917299232),(1172,1031414481936941141),(1174,37782621459499023270739972),(1175,8389492828),(1176,9335137995816192155860),(1177,14295687315),(1179,15301517381),(1180,846779546632224820),(1181,62128917282848),(1184,833265998501306502),(1185,14363033721),(1186,43985163067417),(1187,508960088904769561),(1189,119989651124386389173518340),(1191,1135039063399112893),(1193,56628070391815),(1196,2535580993343596118098298150264836),(1197,6778749013),(1198,55531511914578),(1199,8117414167029421744180),(1200,130300517498972),(1201,5030592245946530158944267355177092),(1202,9335083922380335226932),(1203,1026920776773312566),(1205,563009333827764284),(1206,136901614297140),(1207,633901471333121522784422715564),(1209,38487470710809),(1213,8191178623127905370262),(1214,309518863434048459936100737077),(1215,33854018585804027250196524),(1216,549710364953654599419194318873),(1217,68727664648261),(1218,968391031631585332),(1220,454896551270432809),(1221,127005875298344),(1226,62128917102600),(1232,1031448573710205077),(1235,8254881845),(1238,37782510954677715259981856),(1243,16980295801),(1245,1040384846075453465),(1249,125901665017873),(1251,1139547610023395412),(1252,127004800630824),(1261,136903627571353),(1266,62127104794641),(1267,8892267488468502978696),(1268,67077793439838),(1271,127008962560166),(1278,53332153065480),(1279,15301517394),(1280,16980090932),(1284,4095641104608263618604),(1287,495452588557656105),(1288,508963387439767593),(1289,7969822193993922060423),(1290,62129320009766),(1291,62129320009798),(1293,9445746394417134698656),(1295,563017031214735420),(1297,57430765657770606170251351),(1299,7969822190145161576581),(1307,8389361724),(1311,1139533859148005463),(1315,56630687973398),(1323,55531511914532),(1324,8302007728900337221777),(1328,60480052568102),(1332,123709488275639),(1333,67077793103919),(1337,463926292795170823),(1344,1139543212379906212),(1350,8302034751048126169248),(1351,10268876933),(1353,4612194980714644938793),(1358,6241755206),(1359,3136320334185749331972),(1360,62128917086216),(1366,33853944789827131569438764),(1367,1787959290313760772),(1368,968378385771675814),(1369,508963389520142377),(1370,6510305342),(1371,123314603001751481291939888),(1372,1139540462862303411),(1374,1130522268155822230),(1378,53198897996225465208152199),(1380,3320765255823787294745),(1382,34088551653395),(1383,53332421550148),(1384,53332421550112),(1386,4501460462632102674469),(1392,4575211414528975290444),(1394,1318928),(1397,26391030824985),(1401,4169419068205819101221),(1402,68727060865116),(1403,423386197420032007),(1405,950363987329343654),(1406,75323056635921),(1410,807167736395659412763515887655),(1411,2751725593),(1415,68727060865084),(1416,549493036447866899),(1417,274751466596843564),(1418,8187682863),(1420,15302434957),(1422,1139515171947372722),(1425,59380406648917),(1427,33851952311759398404145168),(1429,34156213048129349400985616),(1430,4132331908230449299472),(1432,56631425687559),(1433,67076719501374),(1434,22542136057861),(1435,59380540940324),(1436,59380540940356),(1437,7382483003),(1440,55531578957860),(1441,132503634845841),(1442,53329065615377),(1443,12819292332),(1444,1139540462862303419),(1445,56631627382820),(1448,1031444175731146949),(1450,463924093772029977),(1452,55529028624425),(1454,13221019656),(1456,222657614962764),(1457,217709812637772),(1462,14967038156),(1465,999917328870326343),(1466,37936372719621),(1467,8523395679381877997718),(1472,14832607357),(1473,53331616104480),(1474,68726255534157),(1480,972895730300821651),(1481,55531511914501),(1486,37783101318059662709833774),(1487,123709353918617),(1501,990912328840544404),(1502,828762943663120471),(1503,6789226046583313539159),(1506,129757876101284),(1508,129757876101316),(1510,12282159236),(1511,972895731307823254),(1513,139104932995256),(1516,62128715882575),(1519,28413077566733106960080900),(1523,62129319985239),(1525,62126970576913),(1528,7969961830873688367239),(1529,68727060865109),(1530,6376087637),(1531,391858252256043033),(1537,8301967182757513920662),(1539,14966300734),(1540,9194487876),(1542,508960090381574231),(1545,972895731106570390),(1549,8449622214436684669076),(1555,1040453574143393927),(1559,1139543212245663908),(1563,53327991848977),(1564,463918594066292761),(1568,1153060607593439420),(1569,1130525566757953671),(1570,1013428677710069908),(1571,68727060881470),(1577,1135039063399170237),(1578,37782068178787746623897644),(1579,999919528296767623),(1583,8892253978219376681096),(1585,1085494519158989007),(1588,68723168157741),(1590,55531847393350),(1591,62127776047141),(1593,116005389713495),(1596,120411020517526),(1598,1139548160517439581),(1600,441397847553171506),(1602,8892371100950639321294),(1604,53332153114679),(1610,53332018831392),(1612,3320765255824324354092),(1615,7231862348606625349765),(1617,563017031214538822),(1619,1139540462862188716),(1623,972861642084778119),(1624,563017029805056045),(1625,8302034750497363517593),(1629,64987510864683223969169433),(1636,563012082741289047),(1637,68726859505751),(1638,88255274414892394825711620),(1640,16644751572),(1641,68725785722932),(1646,633901773527669423098173849748),(1647,53332488675408),(1653,11953940565911451246596),(1656,1013430327178879126),(1657,9335178527112722571438),(1661,1139534415213011092),(1664,1040455223410622617),(1665,14429642806),(1668,55528894382085),(1670,423386199433338905),(1672,33539064520726),(1674,56630687506451),(1675,33539064520742),(1677,3557171245),(1678,1013428127484280985),(1682,62129185644621),(1683,1040453574210543748),(1686,16980279383),(1688,53332421533776),(1690,1139534415213011140),(1694,60477300727830),(1696,4027015221),(1697,123709689569425),(1705,6107619350),(1710,495452587550883862),(1712,999917878961954963),(1716,3542202751401538994252),(1719,67103352950413652806238343),(1720,999917329071923353),(1721,3542193746401240399948),(1723,67077793480783),(1725,5839142991),(1728,68010194893611054184792209),(1735,391847256133115929),(1736,68725987008574),(1738,130857387704455),(1739,62129320009773),(1746,463901001410486280),(1747,463926292795285545),(1749,9335092936727154057366),(1751,1040432130377392215),(1752,51682885427219),(1755,8523368657785120546951),(1756,855785096552194183),(1757,283760315320401964),(1758,1139531663681945745),(1761,9445746397715535364256),(1762,30240126918697),(1763,309517956776577237111638843447),(1767,62129789829217),(1768,563012081197359145),(1777,69823915677937673894011027),(1779,999917328870719671),(1780,37783027504065619404734508),(1781,218254735982601),(1784,67076719501380),(1785,68726255525973),(1786,68723436593188),(1787,14647174208971610841094),(1791,68726255476821),(1792,6912958551),(1794,12027736550504988786756),(1795,454917444138770437),(1799,3542180229004751282192),(1800,8389091381),(1801,62127776325680),(1802,43985028849689),(1803,62128917299292),(1804,283753167957860360),(1805,6510313551),(1807,68726725271643),(1808,68726724976693),(1814,68727060881502),(1815,62129789599789),(1819,8523368657784918974599),(1820,30829748429675369062522886),(1821,309519165997571786765207502926),(1823,563017031214809165),(1826,62125561405457),(1827,968375087236694163),(1830,558479892791279660),(1831,463922444504588329),(1832,1031446924644491461),(1833,56631426015279),(1835,4575076290595490553900),(1837,47831507476487),(1840,8389255239),(1841,68725315878991),(1846,56631157776469),(1847,9335115471767988977758),(1849,27203708975708465048772612),(1850,1819484489450373164),(1853,6308732987),(1858,1297059234885861385),(1860,8191174121176740053134),(1861,1783487578738401321),(1862,50583239770118),(1865,1040432681274671254),(1867,6308716599),(1868,1783494178157273166),(1869,16980353120),(1870,30240126869509),(1871,14228693133),(1877,743162665576996932),(1882,508962287793840164),(1885,563017030140936269),(1886,1121528813467402393),(1888,51132995616845),(1890,1153054011597119655),(1892,436895898266837017),(1895,2535581002109120070639040177037353),(1897,46733941866501),(1899,139103322218702),(1900,3691192327),(1903,508960090381033489),(1911,309521885379608566890307633196),(1921,29319956349332572229263364),(1923,463901001746030617),(1924,47832447131673),(1927,8389042221),(1928,53330877685777),(1939,1040432131183337622),(1947,7382458423),(1949,1139547610023633080),(1950,508967235126427693),(1953,29140413915141),(1958,3557064723),(1959,139104932864213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77a0bfc0151285 0x183479b82b303d6 0x2fac3df80508423 0x64c71f85dd0d2e) (w 0x84433f8e2d0afa 0x1c943a8883d04e6 0x183479b87290e0e 0x3cf2028c2b303d6)) (q (w 0x20f402882118496 0x12c06788150c1a 0x227c083404b8f72 0x37ac2a2813107a6) (w 0x110416a82b71192 0xa7455b40cf8dea 0x1c943a280ce8477 0x30dc14e8636819f))) (q (q (w 0x110470280070b46 0x92e36e87590e5e 0x6414bc2590fed 0x197c69884708537) (w 0xa7e0de870b0b2a 0x1b02067cd41019d 0x812150c6130a8e 0xa9622080cf134e)) (q (w 0x11041528c6f05b5 0xedc3ab870a854b 0x4e402f8a9d037a 0xa9e22081351276) (w 0x17e02f80171541 0x1cc40c7823b1c09 0x1c4c38782a70eae 0xa7c0de80050e16)))) (q (q (q (w 0x11043f580150902 0xb5c02f86130c2a 0x1cdc3af40058032 0x31b431b83b7053a) (w 0x10243da81390bbe 0x4e630986150882 0x4c455080b715a9 0xa745798e048477)) (q (w 0x1d843b287350eb6 0x8ec09680b91a4a 0x11041258139031e 0xb5c02f86130c2a) (w 0x15c44f83d28273 0x2ad409c80048477 0x1a1c19d833d067e 0xa94173829b1c9a))) (q (q (w 0x1630a84410476 0x2ad46c88eef1c09 0xd7405487450eb6 0x185430980050cfe) (w 0x1622082a505ce 0xfbc38587571c09 0x190209cc6f7037a 0x17c09c843f0b46)) (q (w 0x150c2a3865705ae 0xa6c7268137040a 0x1e346e7844105ce 0x221c1028744826f) (w 0x143c681370cfe 0x1fcc22082a505ce 0x193c06740058096 0x33e220860d1c5e))))) (q (q (q (q (w 0x1e347268745188d 0x18343278e2f019e 0x12c00287f30882 0x2492002c7b90fda) (w 0x379a025c4411976 0xda046c125011a 0xedc55a875f1142 0xba411d861315c2)) (q (w 0x233c1f680230902 0x23429f855b1c2e 0xe9c0348aa10cde 0xbc40178441128e) (w 0x1d1201bc01904b2 0x4de41980cf9c22 0x4e62208dd1005e 0x213c73d853f184d))) (q (q (w 0x14e41f9883d03be 0x1fdc4db802308e6 0xbc0348aa1070a 0xd744ac402f8032) (w 0xbe446802f107a 0x26dc6818dab006d 0x1f5c33782cd0fee 0xde00c87f1005e)) (q (w 0x5a429f808d0fd5 0x19fc13782410272 0x1fc401787d7006e 0xe9c0348aa10cde) (w 0x1fcc00c8005128e 0x40c3428ae0805f 0xeac22089e91c2e 0x373c1f78f07128e)))) (q (q (q (w 0xde0348aa10c1a 0x1bdc15a878d1311 0xfbc01b85431132 0x2a843068dcf1c5e) (w 0xeac03484410a32 0xcec16f4037928e 0x251c7838c470e8a 0xdc2208dd10a32)) (q (w 0x163f98005005e 0x3a7441e885f1115 0x143f6402f8566 0xa5470c8a6a800b) (w 0x1c843808192806f 0x156c34e408d9c22 0x1600287b88207 0x38146fa85dd0051))) (q (q (w 0x1d443ad87290c0a 0x2d842a185450a22 0x23ec492856f16c6 0x312014c67f0882) (w 0x3262083c003020e 0x183c235813b1946 0x363c2df8bf7095e 0x303209cc3ad01f6)) (q (w 0x227400241698a16 0xcc0f8883c8477 0x21604287f08497 0x2143f480130495) (w 0xf8a009c23b000a 0x1faa11dcd430f4e 0x1bfc07140138026 0x2c1c2af802f0832)))))) (q (q (q (q (q (w 0x1fac002889d010a 0xe9c5e740138026 0xe14098897301e2 0xbe03484cd1a6a) (w 0x9fc39e8e1101f9 0x38e33f813b0db6 0x1c1c471891f0325 0x384476c872901fa)) (q (w 0x92e33f873d18d2 0x20f476c835f01f9 0x96644e87ea81fb 0x4c00280e30109) (w 0x38c125808481c7 0x1fac00980050abe 0x3d0c708857081c7 0x214002424b8566))) (q (q (w 0x19fc01b813b0496 0x9be071801300d2 0xdc58388eb0119 0x202c034867f0276) (w 0x142af80e304de 0x74445440138026 0x8943d184350876 0x85c16d408d8c9e)) (q (w 0x1834071c2111a36 0xad43a286c283a3 0x14416482d50cae 0x642af808d0c1a) (w 0x4c002860d01c6 0x193c1e485c8811b 0x384409a80510e8a 0x38e33f813b188e)))) (q (q (q (w 0x1c3437881070379 0x64c16b87010dfe 0x1724222865b0762 0x1443a2864f1ca6) (w 0x177433f813b188e 0x3844071860d0afa 0x4c002855f011a 0x1fac67d87e880a3)) (q (w 0x4ec01b80ce81c7 0x1a46238f070cfe 0x4e0098051011a 0x14604784fb0475) (w 0x23600c82970025 0x33e38c87fd0dbd 0x1e8c361878d0e89 0x74432d865305aa))) (q (q (w 0x2341da860d17ce 0x6400980050abe 0x28dc71d88dc811b 0x41e00c841b0002) (w 0x8141208b9d0415 0x19fc222806513ca 0x5ac0908050837b 0x14b4499874f0d7a)) (q (w 0x1f5c57287ab0da2 0x404083835b037a 0x157c337841b1e1e 0x6470886910002) (w 0x6400087e90c86 0x64c72286a280a3 0x33c38187251d16 0x3c2472d813101ea))))) (q (q (q (q (w 0x1440348b070076 0x1d12028ce110abe 0x38446238f0f0b92 0x2340288139075a) (w 0x163f98013000a 0x1692009cc27001d 0x92a028c1290c7a 0x105c443408d9b8a)) (q (w 0x1d92067c7451066 0x1dbc2a584a9094a 0x221a080c7250202 0x3c3c50488990b92) (w 0xeb41d98e01094a 0x143dc41079c22 0x20645408810800b 0x4d4074818f1a12))) (q (q (w 0x3b6441e82b300ca 0x17ea074c88b0352 0x11cc09ac18f0886 0x246c68b8e568273) (w 0x1eac156822d03b6 0x222c12781a901d2 0x4e43f540e9907a 0x3a209cc0650fda)) (q (w 0x1433787f105c2 0x543fc40e98032 0x1f5a0b5c0190ff6 0x6f612c80e981d2) (w 0x1fbc2458129117d 0x2a04094c7e9126e 0x6a441e835b0d9a 0x8ba0e8c7f71116)))) (q (q (q (w 0x1fc2105c533121e 0x3a400281bd03a2 0x141c4988966837b 0x13b40b387d902ee) (w 0x6f43ed87e70fc2 0x1431480e90abe 0x2ae05587aa81d3 0x3a400287f70272)) (q (w 0x5dc00a87ec82ef 0x120bbc7eb0032 0x157c24085d702ce 0xd6c09441bd85e2) (w 0x4a63f4893711a2 0x10943668ed7069a 0x6f43fb80051316 0x1fac07481770fe2))) (q (q (w 0x27ba074c019052e 0x86c4b981db074e 0x2a045e481a9070a 0x1fba0bbc0690be2) (w 0x6f607487d716b2 0x235c0348b35081d 0x2ae20e8c1b31e9a 0x3a4c18a80610bf2)) (q (w 0xb3468187ab0a72 0x235c0ed81d1031e 0x140bb866f0fde 0x6401182f10032) (w 0x140bb81bd0fda 0x1863f587f101d2 0x1b3401781770251 0x143f880610fd6))))))) (q (q (q (q (q (q (w 0x6414b87f701d2 0x1d9c1ec87ba805f 0xc07e40618ec6 0x8f43b4865f00c2) (w 0x1e5441e835d0152 0x1cf463482b3074a 0x7c405e40038cfe 0x103430d406181e6)) (q (w 0x2f625283d316c2 0x2f2001c4810005 0x1cac02b803d0f3a 0x12341bc87151c72) (w 0x1204001806110aa 0xe33f873d18d2 0x222c2888ed904cd 0xe634800302d6))) (q (q (w 0x3a5c2f384e9018d 0xf6710827b06f2 0x1fb2030c1b901f9 0x14314802f0006) (w 0x1cc42040038fae 0xaa4119800f0386 0x4e40b189330f56 0x2f63f582f11a06)) (q (w 0x3c3c70d895b0185 0x1fc405e816b0a22 0xc3f6867f0c52 0x232001c02f000a) (w 0x33a046c069058e 0xb1c0d9884d1bea 0x2343eb40bd80d2 0x872046c003005e)))) (q (q (q (w 0x2d633f8b15016a 0x33c13d86830071 0x3a603480b5058e 0x37d471081a9022d) (w 0xb1c05e80cf1022 0x3a44098069016a 0x1401782f10c52 0xeda001c003011a)) (q (w 0x3b64048885d081a 0xe943ac87e90066 0xbc33f873d18d2 0xcc01e80608067) (w 0xc33f873d0abe 0x1fac001889d005e 0x2d742db40338fae 0x21140e285f500a6))) (q (q (w 0x1fbc49b8050807b 0x58c5bb83a7007a 0x1fa417889c91a06 0x1fac3f8889d0aaa) (w 0xcc001802f000a 0xce70880ce8007 0x2d416386290496 0xc034802f000a)) (q (w 0x2d416380328007 0x190c3eb403380d2 0x27246d7403d8006 0xc17887f10fda) (w 0x1b7c0804051807a 0x58c48987ef0372 0xbc407880f901ea 0x1e82030ce111e1e))))) (q (q (q (q (w 0x1943d58457055a 0x24cc030813100a6 0x19bc2518cd10fe2 0xbc01e80510032) (w 0xca01ec0050006 0xc017803d1e12 0x4d2001c0050c52 0x2224458402f80ca)) (q (w 0x222c19c8d170352 0xb8415981df05aa 0x7ac17880050cde 0xce00c80030566) (w 0x54239802f0155 0x143f587f70fae 0xce3f680330032 0xf62af8e9b1211))) (q (q (w 0x1fdc01e81670fd1 0x1401987eb105a 0xd7441e40338006 0x197c23788f6807b) (w 0x1b844968593170a 0x7ac634867f018a 0x130449740518566 0x34241ea84390ace)) (q (w 0x144557812d11c6 0xacc0f5872504e6 0x122201ec03d18d2 0x387c497887d0b76) (w 0xeac21e87610982 0x238c68483d107aa 0x9cc557812d0326 0x1ca439280510e0e)))) (q (q (q (w 0x31a415981eb1c22 0x504044403d807a 0x5411c87ab055a 0xf43eb87eb0b72) (w 0x1e12028c0190c52 0x221c41987750c2e 0xb52030c7450e52 0x2c4729835b0cb6)) (q (w 0x9a430c897b110e 0x203c0cc87ef00c2 0x340c2aa8a690fd2 0x18a401e87d70fd6) (w 0x1443f68f0f1c22 0xce0198003000a 0x1fda01eca3f1031 0x41c2ea4051810e))) (q (q (w 0x1f9a030c0190002 0x20843fb40898f5e 0xc0308032811b 0x9ac68d8e4c8067) (w 0x3d0c57582db056a 0x16ec64040618362 0xb540d582c91c9a 0x1c15b8f4d016e)) (q (w 0x784783813100c2 0x221a003c3b100d2 0x2cb43a2821d0b82 0x3c1c0038e110076) (w 0xee11c806903c2 0x2cb432d8e7b05a9 0x1e22030c9531662 0x2baa030c0610afe)))))) (q (q (q (q (q (w 0x182055c1ab1a36 0xec4a28565026e 0x2ac0988b070472 0xee03481e11e0e) (w 0x1e2416a865b1661 0x64c050821c80c3 0x1d5432f87090b7a 0x35a41878ceb09de)) (q (w 0xad41a08e7b1e86 0x2c1c1648e4d0c2e 0x784030803b0f52 0x1a409880ab1e0e) (w 0x1c4b9894507ce 0xf5c2608e1e800f 0x1b0c3ba86170a9a 0x19fc39487450d8a))) (q (q (w 0xec030800706ba 0x4c478381e10f52 0x11a003c0ab00d2 0x18a4003403b8aaa) (w 0x1e0198003000a 0x6344168dc30fd1 0xf6c083805d007a 0x10c40008e010a8a)) (q (w 0x1bac1f389110a7e 0x641d689450efa 0x140018033000e 0x20f4127888a8007) (w 0xe00187b8800b 0x1732003c593036d 0xeb425283b30716 0x12447640339c02)))) (q (q (q (w 0xe413d403d8cfe 0x27f43808e848073 0xe44d6897f0e42 0x430485451996) (w 0xe439440498032 0xe600c80010c12 0x25f403381e11131 0x23da02ec4a50a7a)) (q (w 0xe402e81b31bea 0x38041d984a50ec2 0xe61d680190002 0xb1c01e80670a79) (w 0xecc2528039000e 0xeb400c80011c02 0xe634e800e800f 0x2ce202ec51311e9))) (q (q (w 0x2e2030c9830bce 0x9d410640ab88d2 0x2c633f813b1526 0x2d62a58bd91cc5) (w 0x2de47486570275 0x26e0a9811d0135 0x340205cc1a303f9 0xc05c80030642)) (q (w 0x2e63f687f10fd6 0xcc446a807511c9 0xa05ec0030642 0x3163f687d7022a) (w 0x2e7c06f873d0049 0x31a441e867f0a5a 0x67415984db0fee 0x1fb400c80870006))))) (q (q (q (q (w 0x43f480c50172 0xa012c0190172 0x2c640ba40c581be 0x524069814c819f) (w 0x1140a540d38006 0x36dc46c83210232 0x13441a8404589a2 0xf3c730805c81d3)) (q (w 0x644221805b19be 0x1cac001812b135a 0x31a430487290e0e 0x252c47185451d2e) (w 0x1fdc304883d0152 0x15141598af7010e 0x16e2dc8019004a 0x942a282910fad))) (q (q (w 0x4ac02d88790b72 0x2bf43d5405b8006 0x2f3c1678147074e 0x38dc46c81950226) (w 0xc3f584d108e6 0x16c2dc80250cde 0x1f5a054c01905e2 0x16c05487eb008a)) (q (w 0x644a180458006 0x1142dc8025002a 0x44400140458032 0x1f5c634838a80b7) (w 0x2a60228ccb0fe2 0x943eb80050065 0x6404387f70152 0x1fda002c7eb00b6)))) (q (q (q (w 0x250c00c40258e5a 0x14fc0bd4005800a 0x248403784430136 0x44c16781470f56) (w 0x6433780c5032a 0x14239800309a2 0x13440628c4480b7 0x16c3f684730006)) (q (w 0x5fc00c405b800a 0x180435b409b80b6 0xf0c21887f31886 0xd6c4288587030e) (w 0xddc03b883d0a0e 0x44c0ce85551172 0x1fb43fb84d51186 0xc09587e90fae))) (q (q (w 0x26c05c805b008a 0x35a203bc0050946 0x129444388330c2e 0x15541d388b906ee) (w 0x13540d188c30226 0x16c00187e90fda 0x1dc251809b0172 0x35c202dc045000a)) (q (w 0x1344069852302f2 0xc8400c8045002a 0x14001805b0232 0x2f426a87ec802b) (w 0x54001805b032a 0x44c0014005800a 0x1160118018802b 0x5402281950149)))))))) (q (q (q (q (q (q (q (w 0x14337820f0006 0x32ba00ac7ed0032 0x464452804101be 0x14c400740418006) (w 0x52022cc791266 0x36dc02240418082 0x4642398c130082 0x640118003002a)) (q (w 0x134401140158fda 0x1fb400c80150006 0xf8c22886d0802b 0x19bc42885890b0e) (w 0xc46184d50032 0xa2446540238aaa 0x15544328149144e 0x24da020c11309aa))) (q (q (w 0xf4400e801f0b66 0x51c6b78053001e 0x44c26a8555074e 0x199c461855f10e2) (w 0xd146798022803b 0x27fc2438d270a0e 0x198c231801d01b6 0x29a46b0863b0fd2)) (q (w 0x15546788041041e 0x157c33788710226 0x14001801509aa 0x23400c40158032) (w 0x1faa00ec481002a 0x36c420a4023802a 0x146e280230a8a 0x229c0024041803a)))) (q (q (q (w 0x10602087d6808b 0x83c062858f0005 0x1fb400c80050cde 0x2c4420a40418082) (w 0x371470887250ed2 0x142bd80330cfe 0x32c428581f28067 0x1c024803d049a)) (q (w 0x19fc00280030256 0x1e2a28ebb0c12 0xa8475d87970051 0x19fc30485451992) (w 0x5a405b80030256 0xf64e18029800a 0x5400c89b70fed 0x1d2401980228093))) (q (q (w 0x6402080150092 0x1043a4800516b2 0x2d42019c019002a 0x129c460404181de) (w 0x126c46a800f0cd6 0x37c26d83a10016 0x2e2968003173e 0xcc178867f000d)) (q (w 0x1e3f6801d0046 0x21c00289c30f65 0x8c01e80190046 0xa400e403d800a) (w 0x1fb4003803d013a 0x2c4002401d8046 0x7400387f70fde 0x6401187ed010e))))) (q (q (q (q (w 0x112c6038586800f 0x136c005804106ee 0x14b45cf80df0346 0x1c01980030fee) (w 0x2e00c8023010e 0x1fbc022835b019d 0x1fcc4e187aa803b 0x14b400e800b0426)) (q (w 0xcc00280df173e 0x250c00180070346 0xda2001c0150032 0x1600187f70a72) (w 0x1344072830501fd 0x1e00188bb08e6 0x38dc1dc8b91001d 0x563f187f68017))) (q (q (w 0x1b5c29a4019800a 0x8e001801d8abe 0xa60018a011055 0xa0a011c66f0045) (w 0x1fac3fa845f1e9e 0xc3fb80050032 0xce00185ca8033 0x23fc1728b51048a)) (q (w 0xc2cb851d18c6 0x59404580b2807b 0x11600181250176 0x17c461786610051) (w 0x12600181c90053 0x17b202dc0190f71 0x1de0b980030dae 0x124001866f0046)))) (q (q (q (w 0x1b429b40498fee 0x22e00182a303ee 0x1fdc04380490fd5 0x21e19a80988093) (w 0x26e00182f10cde 0x2761698f0308d9 0x11cc1d08e510025 0x134196800e8027)) (q (w 0x11cc1d08e511bce 0x12f400182c1168e 0x3ac022404d88ea 0x11601787ab0006) (w 0x6404d84730fae 0x8c3fb804900b6 0x4fc3f640238fee 0x1da024c7f70046))) (q (q (w 0x2dca03bc0030cde 0x39440098973023a 0x1fda04dc473070a 0x8e024802300ee) (w 0x52024c2f1010d 0x202433c40158046 0xa441240238006 0x8a014c0030392)) (q (w 0xa60148077899e 0x72043c0030a69 0x1fdc03b80290c52 0x205a00ec003002a) (w 0x5403b801d02e6 0x64024401d8006 0x66001801d0fee 0xb043fb80eb0099)))))) (q (q (q (q (q (w 0xc00a80190fca 0x6426783288033 0x6600187f708e6 0x26200ac0150fe9) (w 0xc3fb80151012 0xa6001876a803b 0xc32024c00903dd 0x12445e6818b06fe)) (q (w 0x30e43ee82c112da 0x7401480491026 0x643f5805b0012 0xc3fb80151e9e) (w 0xc4048674802b 0x3c27a8c568033 0xda445d877907c6 0x724433800709a2))) (q (q (w 0x1ee400189850006 0xc1fd40078fd6 0x7403f81ee803b 0x394433828d06b6) (w 0x1ee400181c9002a 0x219c3c54007800e 0x1c3f687b90006 0xa61bb822a800f)) (q (w 0x349c45c84c90fe2 0x44c3d58b6d0336 0x261445d83851e22 0x1c3f584d10602) (w 0x5cc40940498006 0x378c0058b50809b 0x13442398e37001e 0x2e00188bb0602)))) (q (q (q (w 0xa60ce80291171 0x6c3f881130992 0x1fb4268800b0966 0xc00380490fd6) (w 0x6e00185008017 0xea444c822111e5 0x3aec47885070a16 0x21f4727837906f6)) (q (w 0x5433f85451b22 0x2a32024c00301ca 0xf8c2ab819d0896 0x136c0728c1b0966) (w 0x11343d5405b8006 0x1b443f9858d1386 0xf8c0ce855700b6 0x1fb426d84b31836))) (q (q (w 0x1a44072800b0092 0x1ee40018007002a 0x1261d488f28017 0x1a445e2894f0b65) (w 0x16e00181c9002a 0xbfc17d81dd1ce9 0x4e185801280ef 0x3c1d08073193d)) (q (w 0x65c0ea82450116 0x724075832d0b02 0x11cc01787ab0006 0x2c00a86910da6) (w 0x80c06c8280805f 0x16e401787f280e7 0x1fc2017c7eb0fda 0x1fac3f9802f007a))))) (q (q (q (q (w 0xde411c8b2a805f 0x11041028c470c1a 0x4c172403d8cfe 0xf43f8859700b6) (w 0xc31480150392 0x2c01787eb0fda 0x3ec05184ac8027 0x2c00a87ed005f)) (q (w 0x26ec12d403d8026 0xf431480130016 0x3ac14540138fda 0x16e0b987ea807b) (w 0x91203fc0030026 0xf2045c8891006 0xc2c007808b0586 0x176c1bb88dd06b6))) (q (q (w 0x2f1445689131146 0x72400a83b50fe2 0x2c03f87f30006 0x16e001805a807b) (w 0x543f884b1021d 0x4c01e805b076a 0xc03940138016 0x4e00987f4807b)) (q (w 0x36940f08249164d 0x16e03481e505ba 0x2c1c0c780738fe2 0x3334149839880ff) (w 0x28470a80171306 0x79416e8da500b6 0x5e001867f00d2 0x1fb400b81731015)))) (q (q (q (w 0x120400a8b0700fe 0x2eea02dc0030b36 0x321404d80eb115e 0x1fe3f5800318c6) (w 0x16a045c26d0fd9 0x5c583405b80fe 0x16e02d87f2802f 0x17e16e805f0139)) (q (w 0x1a433f82410fe2 0x171203fc01500b6 0x18340d4857d10de 0x13204dc1e505ba) (w 0x5402d809b00fe 0x5404d880b0006 0x136005801300b6 0x23c40f48df716c5))) (q (q (w 0x1fe0018a3719a6 0x158c02e8e970e55 0x11044a38dd100fe 0x90401b852f0096) (w 0x11cc04580690cfe 0x1fac2dc801500b6 0xde0058013009a 0x12e6b9898307d1)) (q (w 0x1204451837b11e2 0x13600180150cfe 0x2ab41f589831c29 0x16e33f892f04a6) (w 0x14bc017804d0fe1 0x3ec6a98c3900d2 0x1104767404d802a 0x4cc1208e0f1b22))))))) (q (q (q (q (q (q (w 0x13405a80691386 0x3ec009867f1aa6 0x2e00a800b006e 0x4e3b08c9900ed) (w 0x1344020832d0451 0x1edc07283011176 0x30201bc0030fd6 0xdc3dc80418006)) (q (w 0x1f5a01bc00b0fd6 0x2e0428d404d8016 0xb145de87f080bb 0x1ee400180bb0006) (w 0xde01b804d0fda 0xc22984db00b9 0x5402680370f72 0x334c2a1805a806f))) (q (q (w 0x17600180690a5e 0x8b411882571b71 0x1de00181fb055e 0xc15780eb06cd) (w 0x5cc02287ec80ff 0x13400187eb08e6 0x14fc4c04045806e 0x11cc0b98e2d0fda)) (q (w 0xc3f587f10fe6 0x1fc05d8015008a 0xc0058037009a 0x28dc47388dc8017) (w 0x1594639849c808b 0xeb43758945070a 0x2ec07587f1160e 0x4ac2af84e50006)))) (q (q (q (w 0x13403f800b0946 0xa1418c408b806e 0x3c45a3897b0312 0x118c4148a470a7e) (w 0x14b40c68385093e 0x1fc43f68b070dd6 0xb0405d80eb0486 0x1fc005808b0006)) (q (w 0x8c005c037009a 0xe6c62985b0806f 0x543488583063a 0x2a00ac0eb0006) (w 0x10a026c7eb00f6 0xc06482cb0546 0xc296851e80f7 0x1c2a28e4e80ff))) (q (q (w 0x1e0058885009a 0xdc007807b092d 0x724404803d0842 0x242ae80030016) (w 0xf602680070016 0x202401e8015092d 0xc00581c9006e 0x13461c8006802b)) (q (w 0x2c00487f1002a 0x2c12f8036800f 0x1b3c19587b8802b 0xc00587ed09b2) (w 0x2c00480150aba 0xeb450887f2802b 0x136401b800b110a 0x13400a800b0fda))))) (q (q (q (q (w 0xd1a003c7d7000e 0x24cc1a5800f168e 0x1c4b682c10922 0x2382003c0030016) (w 0x1984500800b98fa 0x279a00ac5f1185e 0x66c6de81a104c2 0xde0018a0101ba)) (q (w 0x187c1718b490489 0x24c44868a810a3a 0xf600185f1000e 0xf8a026c00307f9) (w 0x3740d08c41004e 0xc2cb836f1402 0x156c0e98038804f 0x1acc467828b0cc6))) (q (q (w 0x280419688ab112e 0x24ba01cc00301ba 0x743dc407b9252 0x386c12980c2803b) (w 0x157c2cd87e906c6 0x22e00387f70cfe 0x14c03380370f55 0x6a43f881e50436)) (q (w 0x149c22e828b007a 0x225435b8ab901ba 0xc2f885071402 0x654788806a80cf) (w 0x233c29d8377070a 0x2ae40f282f90b6a 0xa2c3f882b10cd2 0x37450085f1178a)))) (q (q (q (w 0x164746406b8006 0x24c4332863e80b3 0x1643f8803d04fa 0x280406e806b0352) (w 0x19c00387e90be2 0x19c70d80030fae 0x18a400e87d70116 0x23c4623403d8f72)) (q (w 0x53c33f87f1040a 0x3342af87f706c6 0xc00387f30882 0xc0e480cd07fa) (w 0x374470d839680b3 0x157c3fb8363125e 0x1fc2033c7e90882 0x199431880270c1a))) (q (q (w 0x22ac35a80dd0bb6 0x1b5c3f985071402 0x20a013c0030abe 0x1c9c3ab8631070e) (w 0xe438086ff0bb6 0x1fcc3f487eb0322 0x385c2a180070dae 0x19c0138e1b0ade)) (q (w 0x16422089c30f56 0x1c3eb855f0fe6 0x9e3dc87eb007a 0x1fd401380071135) (w 0xc0e48014804f 0xf8c2ad8962802b 0x310419985fd01ce 0xcb44878a011156)))))) (q (q (q (q (q (w 0x1fa201cc003000e 0x543fb403d800e 0x16601e8511002b 0x72402c807b0029) (w 0xd8a00ac003007a 0x4ba02cc0070abe 0x19e59a87731ce6 0xddc1478ac50301)) (q (w 0x158c31286c50c16 0x1eac5728b4300ce 0x3c6538b45012e 0x2fc19681cf0e9a) (w 0x1fac19a8255050e 0x1adc55c867d0d16 0x143c02c85f11402 0x180c09585070a12))) (q (q (w 0xc00a8027007a 0x166c02e87f680b3 0x9c00a80590c52 0x15bc2a3803080cf) (w 0x5dc03940318ad6 0xf43148031031e 0x19c02c8015004e 0x2dd441b40158fae)) (q (w 0x1fc4316848b0dbe 0x311c44381e90eca 0xa846dd8acd156a 0x24bc33f85e50bc6) (w 0x9dc3fb87f3146e 0x5401e80030abe 0x1b5c01c4031804e 0x141c01cc007069e)))) (q (q (q (w 0xc0e4812b0abe 0xd240e5800e80b3 0xcb43a784e70f96 0xe43d58ae5119e) (w 0x157c1a787f31dbe 0xc0e480070256 0x2db44b1405980b2 0x31042fe81d3065a)) (q (w 0xd3c36b88ab0072 0xe60018a01000e 0x19e2af812b0a0e 0x162035cad11591) (w 0x5401e80311d92 0x2c146664073804e 0x2445b1870f0eb6 0x385c4ca8e1b00be))) (q (q (w 0x166c03980690882 0x16403387f30446 0x9c00a803d0062 0x238200ac7d70006) (w 0x322401e402792c2 0xc00a842d0fd6 0x24e2018c7b90fae 0x160a02cc0030596)) (q (w 0x8d400780e7003e 0xcb402c88890086 0xa32021c0030392 0x117c3fb40598636) (w 0x1eaa02fc0150006 0x10c2704067855a 0x5409588090cf2 0x1ce00180070abe))))) (q (q (q (q (w 0xd8c03d81a905b9 0x1c3f486910abe 0x17c00487f100e6 0x1fcc3eb80150062) (w 0xc003805880bf 0xc0e4880900b3 0x157c50086d480e7 0x1cc33a80030c52)) (q (w 0xc02f80151012 0x326459d889880e7 0xa6474685090a1e 0x14640b883ab0762) (w 0xf43068441128e 0x5403980090fe2 0x563eb803100be 0x732018c0030501))) (q (q (w 0xc143405f8006 0x20e001828a80e7 0x362045c00301d5 0xc07640978006) (w 0x27600183608137 0xb02050c0030375 0xc16140a38006 0x2a600181ce814b)) (q (w 0x2802058c00303a5 0xc06640b38006 0x2de001817c816b 0x32205cc0030315) (w 0xc17540bd8006 0x30e00182ec8183 0xbba062c0030cd9 0xc18040c98006)))) (q (q (q (w 0x33e0018302819b 0xcba069c0030659 0xc24940d98006 0x37e001833681b7) (w 0xd2a05fc003017d 0xc1ab40eb8006 0x3be001836881db 0xdc207ac00306d9)) (q (w 0xc1ba40f98006 0x3fe001839c81fb 0x240a080c003057d 0xc18341078006) (w 0x4460018b12821f 0x5ca08ac0030805 0xc6dd41178006 0x4a60018262823b))) (q (q (w 0x2ea096c00319a5 0xc13e40bb8006 0x4de00184b6826b 0x23c209dc0030975) (w 0xc25f413f8006 0x51e00184c68283 0x14720a4c00309c5 0xc04c414b8006)) (q (w 0x53600183588133 0xd5206ac00301a9 0xc162414f8006 0x58e001896c82a7) (w 0x3720b2c0030a05 0xc07240dd8006 0x59e001834881cb 0x18ba073c00301cd))))))))) (q (q (q (q (q (q (q (q (w 0xc0f441698006 0x5c600182e482d7 0x7220b9c0031011 0xc43341778006) (w 0x5ee001866482f3 0xaba0bec003038d 0xc27e417f8006 0x61e00183c08303)) (q (w 0x114a0c4c00306cd 0xc068418b8006 0x49e001812681a3 0x1f7a0c8c0030381) (w 0xc085419b8006 0x68e001847e8217 0x257a0d5c00312c9 0xc4c241b18006))) (q (q (w 0xe00185368367 0x5dc0bc80b300b1 0x5407a87ec80b3 0x1b3c00c41b78fee) (w 0x6e600a87ec8033 0xa20ddc0dd063d 0x16e446181130aaa 0x59475e402989aa)) (q (w 0x6e40148cd1037b 0x1fcc3dc801d000e 0x349c058839e803b 0x1354089855518f2) (w 0x6e400e87f118c6 0x7601e80010fd6 0x5bc00780cb1201 0x91405e80a50362)))) (q (q (q (w 0x165c4f787d5077e 0x6f43fa40298296 0x763dc81b9003a 0x29c0d086d90219) (w 0x29e6c080dd09aa 0x121a00ec01d0fe5 0x47402240cb9d82 0xae462a404586f2)) (q (w 0x442086c2f90cba 0x86c1348d17049e 0x176c0ed820911ba 0x1c09a8d950ba6) (w 0x1b340cd41358b2e 0x1b946f58ed28337 0x21cc39487250756 0xefc073800e8343))) (q (q (w 0x9a014c9ef0052 0x19c00140278a1a 0xbdc098805300ca 0x17cc1f1400383b6) (w 0x164412285b11806 0x68432f8155048e 0x3dc179818500fa 0x16e40bb80f101e6)) (q (w 0x19e0cc83770aaa 0xaec74c8deb0261 0x19c6ae82fd0c2e 0x1ec33f80030b8e) (w 0x66c3fb803d02ee 0x31c1bd83790aaa 0x19fc01384a3002a 0xf40bb807b0a2a))))) (q (q (q (q (w 0x740dc819b0fee 0x8474f882e8007 0x25040b885f3017a 0x2f1447f81ff044e) (w 0x1fc401485970296 0x1c02180d30332 0x141c001819b02ee 0x1fdc01e817700f6)) (q (w 0x1fda001c1b90336 0x166c00b402181ea 0x924022810c802f 0xb742978da503c2) (w 0x166c00b81e500d2 0x5e0db801d0006 0xf9427c87ad061d 0x21f4122803307c6))) (q (q (w 0x14bc09a860b0c3e 0x165c0a58c6300d2 0xf425180150fe2 0x7400181b7002e) (w 0x1fac61c80188007 0x6e4001800719a2 0x246684017803a 0x1c00b80198fe2)) (q (w 0x19a40b840038006 0x1c09b80831d3e 0x8a00bc0b302ee 0xc3c0af401d89a6) (w 0x9e09f85150a1a 0x16a001c0030fe5 0x1f5a014c3d70a2a 0x32c18740038006)))) (q (q (q (w 0x17145fa84110cb2 0x794306846d141e 0x1fdc02c87b88067 0x6741c88d1c8087) (w 0x13540bc86d11186 0x18a433786910372 0x10e02187b90006 0x7402180930f79)) (q (w 0xe5436e401d8372 0x1044187854d0efe 0x194c32a86850b86 0x1b0c56688a901ee) (w 0x1c2021c60d1a7a 0x39c4d0874d0cce 0x5dc0038199002e 0xddc0dc87f70aaa))) (q (q (w 0x7400387e90086 0x5e00a80030946 0x4fc3bb86810a2d 0x15f42f286e3023a) (w 0x38fc43e8f37002a 0x311c1bd860d0cfe 0xaec05540438006 0x1efc0d0815101e6)) (q (w 0x8f437d81ed17ea 0x21f479b857d0bca 0x10c623837b0c1a 0x1fc400e8003002e) (w 0x9140528106802f 0x1eac0cf891d015e 0x268400e8beb0fee 0xe8c00f8e9f070a)))))) (q (q (q (q (q (w 0x1c0bb85b107fe 0x165c0b880030372 0x294122401d802e 0x35dc64c82f8803f) (w 0x24bc3f485150a1a 0x76c001867f000e 0x91c09488c50562 0x743488607047e)) (q (w 0x16c40b885db07fe 0x5dc00b85971342 0x5e0018629000e 0x1c3f480330fe1) (w 0x5c2518003002a 0x2b40b08072803b 0x48c33581831d12 0x68c6a18c27011e))) (q (q (w 0x29a019c555121e 0x69c26a80b31d36 0x11621a8e128087 0x1fdc3dc80430f55) (w 0x6e400e80171386 0x2c1a021c0150006 0x1ca202cc7070326 0x4ca02dc299052a)) (q (w 0x1a140c9865f05ea 0x1b7c54f87650e06 0x1ca463781ad0876 0x2bac35181e303ba) (w 0x164034805b008a 0x16e0798130808b 0x2cc3d583350065 0x270c0048ae50fee)))) (q (q (q (w 0xc00e80430256 0x112019c1b9002e 0x15da021c0590ee2 0x182c70f862b0c5a) (w 0x9044438833018e 0x44c52c40458cfe 0x67436887ab1436 0x1a4433787b909aa)) (q (w 0x16c02140678c52 0x1cfc04e404380d2 0x1141bc804280b7 0xf44e1806700d2) (w 0x166c00e85b90b2e 0x6e400b84a3002a 0x1fd200bc0030066 0x5e00b801d0012))) (q (q (w 0x7600b800719a1 0x1fa42328a470031 0x3143dc800d01f6 0x54003801d0046) (w 0x1faa00ac0170372 0x5c00a801d04e2 0x6fc01f40038006 0x350c0b4800f0246)) (q (w 0x1d3c48780b30a66 0x560cf855501a6 0x3a001c0030fad 0x62405180ed01aa) (w 0x61c03b800302fe 0x1e200bc00302ee 0x2c74122401d833e 0x28c069800f0402))))) (q (q (q (q (w 0xc05d801c8047 0x39c041401d802e 0x3ac5a340338162 0xfe00181630172) (w 0xce00180a30065 0x48408d80ed001d 0x128c668403f807e 0x3ac0824043800e)) (q (w 0x4943dc80fd02a6 0x11600180430fd6 0x8e0598b470045 0x2d143d582ab0355) (w 0xc05980330046 0x172011c045002e 0x1fcc01187f706c6 0x1fac02280070b36))) (q (q (w 0x40a011c7ed002e 0x1acc467800f0cc6 0x2cc0ae80390066 0xc022812b01a6) (w 0x2d8402d40338dae 0x28dc1298e3f0676 0xd8c33f8c471c5a 0x183402780330fee)) (q (w 0x1c3f680230c52 0xc05d87f10fd6 0x843f94007802e 0x14bc0148d688043) (w 0xec1bb80691066 0x5c022859b0332 0x1fac00380210abe 0x8601e80030176)))) (q (q (q (w 0x2a42ff867d0015 0xddc5a386c30166 0x270c3d5819f0076 0x2ec3f8860d002e) (w 0x74374400b8006 0xddc558831303b6 0x18a400587f7188e 0x340c00385550042)) (q (w 0x28c17887f10fd6 0xf409580030176 0x1e0218045002e 0x1c0b180a3007d) (w 0x55c01a40038006 0x48c047806d0306 0xb440a24007832e 0x34c06e819502fa))) (q (q (w 0x2e0bc8113009a 0x6cc0898b6d01d1 0x5e3f487eb0f72 0x7647d83c50e51) (w 0x14e4010cae501b1 0xc3f480b30472 0x42011c7e908e6 0x1d9429f86df000e)) (q (w 0x34c5668ab51066 0x17a448580d8800f 0xdec09f801d0a0e 0x1eac572800706f2) (w 0x11cc36d88fb0472 0x1fdc33f87730fd2 0x4600187ef0046 0xc059853901b1))))))) (q (q (q (q (q (q (w 0x179c0b58006803b 0x158c129892f146e 0x1e33f88331666 0xd6c3568dc712d5) (w 0x142c1f980d9070a 0xdec09f85070a26 0x1eac00e87f7000e 0x440c6818f0116)) (q (w 0x1fac3f980db08e6 0x5c3f787d70fd2 0xc2003c7ed0006 0x43a008c09b02fa) (w 0x440078097023e 0x5e051817f0216 0x5c00ec0db0f71 0x1fa43f687eb0082))) (q (q (w 0x12003c003000e 0x3bc28387ef092a 0xc3dc80cd070a 0xd6c09c8020800b) (w 0x19fc57a8a1f0a0e 0x1fac3f484730fde 0x21c3fb40178006 0x1fa43f58005002e)) (q (w 0x1600386290dae 0x156c04a89e70705 0x6a43b64007889e 0x2cc026848b02f6) (w 0x31a00bc7f701ba 0x5a010cdff0726 0x1fb405a89371be6 0x5e00187b90fde)))) (q (q (q (w 0x2cc3cd86a70c35 0x14441b187610b4e 0x32542b58b830a0e 0x1fbc3f68481124a) (w 0x94c01640238006 0xd8c33f8393090a 0x1fbc3f684810fee 0x1b5c66e40298006)) (q (w 0xc05980dd006e 0x1b5c44b8082805b 0x295c00385db0352 0xb428388cf1646) (w 0x50c01480b3121e 0x3c443d581590376 0x65408980d3126e 0x1f5c3f780dd002e))) (q (q (w 0xc3dc80050fda 0x37c454f89fe800f 0x2441ea86a700ae 0xd8c28785670166) (w 0x1fb43f784810a0e 0x1a7a00bc003126e 0x295c70d8e17025a 0x8c00b85691646)) (q (w 0x1fbc3f68937159e 0x158c03540178006 0xbf2011c5470a1e 0x1c2c3a381d70dde) (w 0x944050865d08d2 0x2e4c5918a5712ba 0x1c06d80170046 0x143f787d70fda))))) (q (q (q (q (w 0x17c5a340078006 0x4940698313001e 0x5e085817f0146 0x8e08a80c1001d) (w 0xc3f78df30201 0x36c00b402985e2 0x1c00287ed0052 0x25fa002c7eb0006)) (q (w 0x1e419887d06f6 0x1fba014c38d0d4d 0x5cc06b402d8006 0x220a018c003000a) (w 0x59c061810f02fa 0x1faa019c1730216 0x264018c7ed0062 0x1b0a01ac00502e6))) (q (q (w 0x183449d85070052 0x1ca45b0856c8053 0x177c014837906f6 0x164c22085a50bc2) (w 0x141c2b18e6e8053 0x16942ed802912b6 0x1f5c3f985930c1a 0x2cc3f887e9126e)) (q (w 0x5cc5e980090066 0xc43f58035005a 0xa63f68003000a 0xa400281650039) (w 0x46408740318006 0x744ed80048067 0x1fb400180310052 0x2d404c40058fd6)))) (q (q (q (w 0x746968004803b 0x37a409f401d8fee 0x21f43cc8379080a 0x164c00285451066) (w 0x76016801d0053 0x1fd40148d0d0119 0x1514251801d0fde 0x37a00ec003000a)) (q (w 0x7e0fc8191003e 0x5b4007813d0035 0x39400f807500de 0x1200dc7f10006) (w 0x1fcc00d801f840e 0x6e00e80b50f72 0x6c3fa802f0049 0xddc419401b800a))) (q (q (w 0x7d41c08316803b 0x152017c0df02fe 0x2d1c011817f03f6 0x2240bf87f7024e) (w 0x5fc04c40238946 0x1f9400284a30f8a 0x1400d8023104e 0xc60bf8bbe8047)) (q (w 0x37c06782a312dd 0x1401887f10116 0xc0bf80a30d22 0x128c3eb87f31286) (w 0x1a4436980050036 0x1fda00dc7f50046 0x1fa400d81730132 0x8e00284a3084e)))))) (q (q (q (q (q (w 0xc600d8173091d 0x140188b550fe1 0x7e00f801b0012 0x1fc4051801d1445) (w 0x142a287ef0fae 0x6c00181730012 0x20a00dc01f0046 0x1443fa401d8352)) (q (w 0x188c3f48005003f 0xa40244023800a 0x19fc75d87b901ca 0x9e409f850b0a0e) (w 0x1fbc2a2887d1066 0xa60018023000a 0x3e42ed8ec515f5 0xd6c0ec88dd0056))) (q (q (w 0x62c0a480cf01be 0xa43eb80a302a6 0xddc13c813f0a0e 0x1ee4072883310fa) (w 0x1400d85450fe6 0xc01186910da6 0x23cc0da8b4a8053 0x12841d48bdf070a)) (q (w 0x144c13c808b09ca 0x20cc43e85070a16 0xa409587ef025a 0x1400d85450946) (w 0x128c66880030046 0x6043eb4029800a 0x243f884dd1b4e 0x37a015c0030fde)))) (q (q (q (w 0x28c0b18a230702 0xac3dc8c390fae 0x6c00287ef0fe2 0x6e00180290012) (w 0x6c3f48e6d0fe1 0x142a280290012 0xa622082e68037 0x35dc587842f0aa1)) (q (w 0xae2ee867f0a8a 0x20cc46e80290239 0x1401685dd0a8a 0xb2014c01b0046) (w 0x6c00280290056 0x96c00240238046 0x6c31480230012 0x445e6802e800b))) (q (q (w 0x1600287ec8023 0x29cc2c98d150b51 0x260c35481108037 0x28c00840238e46) (w 0xa60b9867a8023 0x391c07f898b0b31 0x2fc007847b023e 0x28c0bf810b024e)) (q (w 0x82c3fb402b8006 0xde447b402f800a 0x184002855f018e 0xc62c984050cfe) (w 0xd600281170fd1 0x9a01bc2590fd1 0x37fc1bd86ad0062 0x142af8021071a))))) (q (q (q (q (w 0x9e0178035005a 0x1fdc3eb80b30055 0x9c00b87d68057 0xddc2dc8046802f) (w 0x664010861b0aaa 0x1c9c3bf87950a9a 0x5c49b8dff0d5a 0x9c002855f0fae)) (q (w 0xb401783930cfe 0x1fcc3f58003006a 0xf8c0ad816e802f 0x187c30e80bd048a) (w 0x317c13280810c9a 0x6941568457106a 0x39408440218006 0x14668819d09b6))) (q (q (w 0x5c013c7b90946 0x843d5402f816a 0x4fc025805300ca 0xea43f888a306f6) (w 0x157c045852d076a 0x1400084a31042 0x8607d8d530cfe 0x128c66887d7003e)) (q (w 0xc6017817f002e 0x7e000801f0fd1 0x1f5a010c021002d 0x7c3f480210022) (w 0xbc00b80010062 0x8604580728023 0x362008c0110fe9 0x7c00b402f8cd6)))) (q (q (q (w 0x5c6d3802c803f 0x28dc45e88dc8063 0x1e00b8111000e 0x152425484a511e5) (w 0xae474b8f3705f6 0x1e00b800706f2 0x2c5405e801d0431 0x19ac003826903ba)) (q (w 0x22c1d487b9029e 0x5c33f80050a5a 0x35ec25540078062 0x2d0410f8659078e) (w 0x94c3c084050b56 0x1f5c00385e9035e 0x4400280010abe 0x7c33f8017005a))) (q (q (w 0x1ee40a9878a800f 0x128c6688005000e 0x9740ec4007802e 0x4a00ec1b10106) (w 0x22c03483a90712 0x3ec6a980050a5a 0x398a009c017005a 0x10145a08d730cb2)) (q (w 0x157c00981af04a6 0x354c33f80050002 0x4e00b802d01f6 0x6e00b801b0059) (w 0x5d2009c0130fad 0x76001808b003a 0x3c9c6b980f11aa5 0x741ad80bd146e)))))))) (q (q (q (q (q (w 0x66400d852d0fe2 0x28c00280010abe 0x5c034852f0712 0x1c6688013005a) (w 0x4400b84a3003e 0x85400240078fea 0x8dc3f44011800e 0x32426c80110032)) (q (w 0x1b3c00b84a30052 0x1f5a008c005000e 0x5c01688851b4e 0x5a009c011000e) (w 0x1fc4016838d0dd6 0x1e4c35887e90f72 0x24008801302c6 0x1e3f98005000e))) (q (q (w 0x284a008c1af1d69 0x3c6598abd0ae6 0x4ec0598a8f028e 0x135408c803301a2) (w 0x1ee2007c153000a 0x1ee2005c7f70016 0x1044278400f801e 0x142af88a90d86)) (q (w 0x4c2009c0070c1a 0x1cbc14e812f013e 0xf2409840178e42 0x1fac00580170c6a) (w 0x164c3088a170c1a 0xbdc01680071b2e 0x3cdc39487750026 0x285c6cb85930c22)))) (q (q (q (w 0x1c306802d14c2 0x543d540138fae 0x1fdc01b893717d6 0x1400387eb0016) (w 0xaa005c0130006 0x2854003401385e2 0x1fac009800a802b 0x2c55987d68017)) (q (w 0x382009c02d000e 0x349c49b83a71812 0x6742aa81131186 0x1fc426a814d0fd2) (w 0x1433787f70f72 0x1e8c39440178006 0x2cc74d80590d4e 0xb400887f70abe))) (q (q (w 0x3a5a008c007000a 0x10ec008848b0e72 0x1a470a88eb0816 0x5c3f88037126e) (w 0x157c01680070026 0xc00287eb0016 0x3433940118fae 0x443fb87f510c2)) (q (w 0x1fda006c0050abe 0x2fc4427400f801e 0x1fac3f480e3099a 0x4470387c88023) (w 0x79c1d385930fee 0x170c002802d002a 0x2c006860d0b26 0x18a4042802d000e))))) (q (q (q (q (w 0x3c09582f1000e 0x2e00287eb001a 0x1408b8bf30fd1 0x2e003800b005a) (w 0x1faa006c02f0039 0x3e012800b8016 0x2c33780b5004d 0x42af80228023)) (q (w 0x19fc40e8d77000a 0x1c005800f0bba 0x237407d8d531a22 0x2c00780070bba) (w 0x4601680110fae 0x43f481990019 0x2c3c1ad800b000a 0x1c0078af50a0e))) (q (q (w 0x36008802d0006 0x33440bf80a30041 0xb42ee88dd06b6 0x2c33784a3000e) (w 0x1ee2008c00d001e 0x18a009c7e90316 0x7404181a50352 0x28c00380050116)) (q (w 0x19bc251801319a2 0x2c3c1ad800d0002 0x440168af50a0e 0x6003800f0016) (w 0x12840a083851d55 0x1c296808b00fe 0x3cea006c00509b2 0x1fdc3fa87e902e6)))) (q (q (q (w 0x400580050c46 0x600087f4801f 0x1fba008cb0f000d 0x40b9800f001a) (w 0x93c59b400d8006 0x18343cc8f370222 0x1fbc00c85dd0022 0xc003800b0946)) (q (w 0x3600687d7001e 0x343f78ab31109 0x1f5c0018001000e 0x188c4e387f6801b) (w 0x40b1800b000a 0x6a459b4005801a 0x4587835b016e 0x1c3f785dd001a))) (w 0x243f88003000a 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h14 h15 h28 h32 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h116 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u79 := (R (R (R Z3966 u15 15) u32 32) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,(R u1 Z3 1),(R u1 Z3 1)⟩,Z979,(R u101 Z1938 101),Z2798⟩,⟨(R u78 Z287 78),(R u85 Z1159 85),Z2117,(R u57 Z3111 57)⟩,⟨(R Z533 u15 15),Z1369,(R u101 Z2320 101),Z3470⟩,⟨(R u79 Z771 79),(R u79 Z1596 79),Z2479,Z3755⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4150,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1017,(R u101 Z1987 101),Z2842⟩,⟨Z373,Z1214,(R Z2169 u122 122),Z3186⟩,⟨(R u79 Z555 79),Z1428,(R u78 Z2359 78),Z3517⟩,⟨(R u78 Z814 78),Z1758,Z2551,Z3866⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1062 85),(R u36 Z2028 36),Z2894⟩,⟨(R u65 Z441 65),(R u121 Z1265 121),Z2214,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z605,(R u21 Z1456 21),Z2383,Z3604⟩,⟨Z920,(R (R Z1813 u97 97) u100 100),Z2613,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1110 85),(R Z2063 u100 100),(R u121 Z2939 121)⟩,⟨Z499,Z1317,(R Z2271 u100 100),Z3322⟩,⟨(R u78 Z702 78),(R (R Z1521 u14 14) u32 32),Z2437,Z3661⟩,⟨Z943,(R u101 Z1895 101),Z2766,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4125,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z983 u81 81),Z1958,(R Z2804 u117 117)⟩,⟨(R u78 Z293 78),(R u85 Z1169 85),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u79 Z539 79),Z1375,Z2330,Z3475⟩,⟨(R u79 Z775 79),(R u36 Z1724 36),Z2484,Z3773⟩⟩,⟨⟨(R u65 Z70 65),Z1029,(R u101 Z1997 101),Z2859⟩,⟨Z400,Z1221,Z2188,Z3193⟩,⟨Z562,Z1435,Z2366,Z3524⟩,⟨Z883,(R u36 Z1770 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3902⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1077 21),Z2035,(R Z2906 u116 116)⟩,⟨(R u65 Z449 65),(R u121 Z1277 121),(R Z2221 u123 123),Z3301⟩,⟨Z614,(R u85 Z1478 85),(R u63 Z2394 63),Z3611⟩,⟨Z924,(R u36 Z1825 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4026⟩⟩,⟨⟨(R u36 Z161 36),Z1129,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨(R u78 Z503 78),(R Z1337 u122 122),(R u37 Z2278 37),Z3328⟩,⟨(R u78 Z710 78),Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨Z953,(R u37 Z1907 37),Z2771,(R (R Z4068 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4133,Z35,Z35⟩,Z990,(R u37 Z1969 37),Z2813⟩,⟨Z333,Z1182,Z2152,Z3158⟩,⟨(R u79 Z544 79),(R Z1389 u123 123),Z2341,Z3495⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u36 Z1728 36),Z2488,Z3816⟩⟩,⟨⟨(R u1 Z90 1),(R Z1039 u116 116),Z2011,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z405,Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1442 u96 96),(R u78 Z2370 78),Z3547⟩,⟨Z897,(R u36 Z1775 36),(R (R Z2589 u116 116) u122 122),Z3911⟩⟩,⟨⟨Z139,(R u21 Z1083 21),Z2051,(R Z2911 u116 116)⟩,⟨Z488,Z1293,Z2253,(R (R Z3312 u96 96) u127 127)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1487 85),(R u79 Z2412 79),Z3635⟩,⟨Z928,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R Z2641 u116 116) u123 123),Z4039⟩⟩,⟨⟨Z178,(R u21 Z1140 21),(R Z2086 u33 33),Z3097⟩,⟨Z512,Z1341,(R u37 Z2290 37),Z3422⟩,⟨(R u78 Z721 78),(R u78 Z1545 78),Z2462,Z3697⟩,⟨(R Z959 u17 17),(R u37 Z1913 37),Z2790,(R (R Z4072 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4139,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1974 37),(R u63 Z2824 63)⟩,⟨(R u79 Z346 79),Z1195,(R Z2164 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z548,(R Z1393 u123 123),(R Z2353 u14 14),Z3501⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1737 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3823⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1046 21),(R u36 Z2022 36),Z2887⟩,⟨(R (R Z429 u10 10) u137 137),(R u57 Z1248 57),Z2203,(R Z3210 u122 122)⟩,⟨Z597,Z1447,(R u78 Z2374 78),Z3560⟩,⟨Z903,Z1808,Z2594,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1106 85),(R Z2058 u100 100),(R u57 Z2926 57)⟩,⟨Z495,(R (R (R Z1313 u10 10) u58 58) u154 154),Z2261,Z3317⟩,⟨(R u78 Z651 78),Z1496,(R u79 Z2421 79),Z3644⟩,⟨(R Z932 u81 81),(R u37 Z1879 37),(R Z2646 u123 123),Z4054⟩⟩,⟨⟨(R Z192 u100 100),(R u21 Z1144 21),(R u121 Z2102 121),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z521,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3430⟩,⟨(R u79 Z760 79),(R u63 Z1566 63),Z2472,Z3745⟩,⟨Z969,(R u101 Z1934 101),Z2794,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4121,(R u1 Z5 1),(R u1 Z5 1)⟩,Z980,(R u101 Z1939 101),Z2799⟩,⟨(R u78 Z288 78),(R u85 Z1166 85),Z2122,(R u57 Z3112 57)⟩,⟨(R Z534 u15 15),Z1370,(R u101 Z2322 101),Z3471⟩,⟨(R u79 Z772 79),(R (R Z1601 u96 96) u127 127),Z2480,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4152,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1018,(R u101 Z1988 101),Z2851⟩,⟨(R Z375 u136 136),Z1215,Z2170,Z3187⟩,⟨(R u79 Z556 79),Z1429,Z2361,Z3519⟩,⟨(R u78 Z816 78),(R (R Z1760 u97 97) u100 100),Z2560,Z3868⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1066 85),(R u36 Z2029 36),Z2895⟩,⟨(R u65 Z443 65),(R u121 Z1268 121),(R Z2217 u123 123),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z611,(R u21 Z1458 21),(R u63 Z2385 63),Z3606⟩,⟨Z921,(R (R Z1814 u97 97) u100 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4023⟩⟩,⟨⟨Z158,(R u85 Z1111 85),Z2064,(R u121 Z2940 121)⟩,⟨Z500,Z1325,(R Z2273 u100 100),Z3323⟩,⟨(R u78 Z704 78),(R (R Z1523 u14 14) u32 32),Z2439,Z3663⟩,⟨Z944,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2767,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z985 u81 81),(R u37 Z1959 37),Z2806⟩,⟨(R Z296 u69 69),(R u85 Z1170 85),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨Z541,Z1378,Z2332,Z3488⟩,⟨(R u79 Z776 79),(R u36 Z1725 36),Z2485,Z3774⟩⟩,⟨⟨(R u65 Z71 65),Z1036,(R u101 Z1998 101),Z2862⟩,⟨Z401,Z1224,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3194⟩,⟨Z565,Z1436,Z2367,Z3525⟩,⟨Z894,(R u36 Z1771 36),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1078 21),Z2045,(R Z2907 u116 116)⟩,⟨(R u65 Z450 65),(R u121 Z1280 121),(R Z2222 u123 123),Z3302⟩,⟨Z615,(R u85 Z1481 85),(R u63 Z2399 63),Z3612⟩,⟨Z925,(R u36 Z1831 36),Z2632,Z4030⟩⟩,⟨⟨Z172,(R u21 Z1130 21),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R u78 Z504 78),(R Z1338 u122 122),(R u37 Z2281 37),Z3372⟩,⟨(R u78 Z718 78),(R u78 Z1536 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨Z954,(R u37 Z1908 37),(R Z2776 u53 53),(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4134,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,(R u37 Z1970 37),(R u63 Z2814 63)⟩,⟨(R u79 Z334 79),Z1188,Z2154,Z3166⟩,⟨(R u79 Z545 79),(R Z1390 u123 123),Z2343,Z3496⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1729,(R u57 Z2490 57),Z3817⟩⟩,⟨⟨(R u1 Z91 1),(R Z1040 u116 116),(R u36 Z2016 36),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z406,(R u57 Z1239 57),Z2198,(R Z3206 u122 122)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1443 u96 96),(R u78 Z2371 78),Z3548⟩,⟨Z898,Z1782,(R (R Z2591 u116 116) u122 122),Z3916⟩⟩,⟨⟨Z141,(R u21 Z1085 21),Z2052,(R u57 Z2923 57)⟩,⟨Z489,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2255,(R (R Z3313 u96 96) u127 127)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1488 85),Z2413,Z3639⟩,⟨Z929,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R Z2642 u116 116) u123 123),Z4041⟩⟩,⟨⟨Z179,(R u21 Z1141 21),(R u121 Z2093 121),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨Z515,Z1353,(R Z2299 u173 173),Z3424⟩,⟨(R u78 Z722 78),(R u78 Z1546 78),Z2465,Z3701⟩,⟨(R Z962 u17 17),(R u37 Z1914 37),Z2791,(R (R Z4075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4141,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1983 u167 167),(R Z2829 u53 53)⟩,⟨(R Z349 u69 69),Z1201,(R Z2166 u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z550 79),Z1422,(R Z2354 u14 14),Z3503⟩,⟨(R u79 Z808 79),Z1755,Z2541,Z3824⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1050 21),(R u36 Z2023 36),Z2888⟩,⟨(R u65 Z434 65),(R u57 Z1251 57),Z2205,(R u63 Z3225 63)⟩,⟨Z598,(R u21 Z1449 21),(R u78 Z2375 78),Z3598⟩,⟨(R Z904 u17 17),Z1809,Z2606,Z3931⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1107 85),(R Z2059 u100 100),(R u57 Z2927 57)⟩,⟨(R u78 Z496 78),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2262,Z3318⟩,⟨(R u78 Z654 78),Z1500,(R u79 Z2426 79),Z3645⟩,⟨Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2753,Z4055⟩⟩,⟨⟨(R Z193 u100 100),(R Z1154 u151 151),(R u121 Z2106 121),(R (R Z3104 u116 116) u122 122)⟩,⟨Z522,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3446⟩,⟨(R u79 Z762 79),(R u63 Z1571 63),Z2473,Z3746⟩,⟨Z970,(R u101 Z1935 101),Z2795,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4122,(R u1 Z9 1),(R u1 Z9 1)⟩,Z981,(R u101 Z1941 101),(R Z2802 u117 117)⟩,⟨Z289,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z537 u15 15),Z1372,Z2325,Z3472⟩,⟨(R u79 Z773 79),Z1712,Z2482,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4162,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,(R u101 Z1995 101),(R (R Z2856 u117 117) u127 127)⟩,⟨Z387,Z1218,Z2183,Z3188⟩,⟨(R u79 Z557 79),Z1430,(R u78 Z2362 78),Z3521⟩,⟨(R u78 Z818 78),(R (R Z1761 u97 97) u100 100),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3895⟩⟩,⟨⟨(R u65 Z118 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2030 36),Z2899⟩,⟨(R u65 Z446 65),(R u121 Z1271 121),(R Z2219 u123 123),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z612,(R u21 Z1461 21),(R u63 Z2388 63),Z3608⟩,⟨Z922,(R u36 Z1819 36),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4024⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1112 85),(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨Z501,Z1328,(R Z2274 u100 100),Z3325⟩,⟨(R u78 Z705 78),(R (R Z1524 u14 14) u32 32),Z2444,Z3665⟩,⟨Z945,Z1905,Z2768,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z988 u81 81),(R u37 Z1960 37),(R u63 Z2811 63)⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1171 85),Z2144,(R u121 Z3150 121)⟩,⟨Z542,Z1381,Z2335,Z3489⟩,⟨Z777,(R u36 Z1726 36),Z2486,Z3810⟩⟩,⟨⟨Z87,(R Z1037 u116 116),(R u101 Z2000 101),Z2863⟩,⟨Z403,Z1227,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3198⟩,⟨Z570,Z1440,(R u78 Z2368 78),Z3545⟩,⟨Z895,(R u36 Z1773 36),Z2586,Z3907⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1080 21),Z2046,(R Z2908 u116 116)⟩,⟨Z455,(R Z1282 u81 81),Z2250,Z3304⟩,⟨Z616,(R u85 Z1482 85),(R Z2404 u15 15),Z3613⟩,⟨Z926,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2636,Z4032⟩⟩,⟨⟨Z173,(R u21 Z1131 21),(R u57 Z2080 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z505,(R Z1339 u122 122),(R u37 Z2284 37),Z3380⟩,⟨(R u78 Z719 78),(R u78 Z1543 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨Z956,(R u37 Z1910 37),(R Z2777 u53 53),(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4137,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,(R u37 Z1971 37),(R u63 Z2815 63)⟩,⟨(R u79 Z335 79),Z1189,Z2156,Z3168⟩,⟨Z546,(R Z1391 u123 123),Z2346,Z3498⟩,⟨(R u79 (R u78 Z804 78) 79),Z1730,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3820⟩⟩,⟨⟨(R u1 Z92 1),(R Z1041 u116 116),(R u36 Z2017 36),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z420 1),(R u57 Z1242 57),Z2200,(R Z3207 u122 122)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1445 u96 96),Z2372,Z3550⟩,⟨Z899,Z1785,(R Z2592 u122 122),Z3923⟩⟩,⟨⟨Z149,(R u85 Z1103 85),Z2053,(R u57 Z2924 57)⟩,⟨(R u78 Z491 78),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2256,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1490 85),(R u79 Z2415 79),Z3641⟩,⟨(R Z930 u81 81),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R Z2644 u116 116) u123 123),Z4047⟩⟩,⟨⟨Z181,(R u21 Z1142 21),(R u121 Z2096 121),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨Z516,Z1355,(R u101 Z2304 101),Z3425⟩,⟨(R u78 Z723 78),(R Z1548 u96 96),Z2467,Z3703⟩,⟨Z967,(R u101 Z1932 101),Z2792,(R (R Z4076 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4144,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z2838⟩,⟨Z353,(R Z1203 u32 32),(R Z2167 u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),Z1423,Z2356,Z3505⟩,⟨(R u79 Z810 79),Z1756,Z2547,Z3825⟩⟩,⟨⟨(R u1 Z104 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2024 36),Z2889⟩,⟨(R u65 Z437 65),(R u57 Z1254 57),Z2207,(R u63 Z3227 63)⟩,⟨Z600,(R u21 Z1452 21),Z2376,Z3599⟩,⟨(R Z906 u17 17),Z1810,Z2607,Z3937⟩⟩,⟨⟨Z155,(R u85 Z1108 85),(R Z2060 u100 100),(R u57 Z2928 57)⟩,⟨(R u78 Z497 78),Z1315,Z2265,Z3319⟩,⟨(R u79 Z656 79),Z1507,(R Z2429 u127 127),Z3649⟩,⟨Z941,(R u101 Z1889 101),Z2764,Z4056⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u85 Z1156 85),(R u121 Z2109 121),Z3105⟩,⟨Z528,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3449⟩,⟨(R u79 Z765 79),(R (R Z1574 u15 15) u32 32),Z2474,Z3749⟩,⟨Z971,(R u101 Z1936 101),Z2796,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4124,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z982,Z1957,(R Z2803 u117 117)⟩,⟨(R u78 Z290 78),(R u85 Z1168 85),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z538 u15 15),Z1373,Z2329,Z3473⟩,⟨(R u79 Z774 79),(R u36 Z1723 36),Z2483,Z3769⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4165,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R u101 Z1996 101),(R (R Z2858 u117 117) u127 127)⟩,⟨Z389,Z1220,Z2185,Z3192⟩,⟨Z558,Z1434,(R u78 Z2365 78),Z3522⟩,⟨Z821,Z1765,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3900⟩⟩,⟨⟨(R u65 Z126 65),Z1076,Z2031,Z2900⟩,⟨(R u65 Z447 65),(R u121 Z1274 121),(R Z2220 u123 123),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z613,(R u85 Z1475 85),(R u63 Z2390 63),Z3610⟩,⟨Z923,(R u36 Z1822 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4025⟩⟩,⟨⟨(R u36 Z160 36),Z1128,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨(R u78 Z502 78),(R Z1336 u122 122),(R Z2275 u100 100),Z3327⟩,⟨(R u78 Z709 78),(R u78 Z1532 78),Z2450,Z3666⟩,⟨Z946,(R u37 Z1906 37),Z2770,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4131,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z989,(R u37 Z1961 37),Z2812⟩,⟨(R u79 Z331 79),Z1180,Z2145,(R (R Z3155 u117 117) u127 127)⟩,⟨(R u79 Z543 79),Z1384,Z2340,Z3491⟩,⟨Z795,(R u36 Z1727 36),Z2487,Z3811⟩⟩,⟨⟨Z88,(R Z1038 u116 116),Z2009,Z2875⟩,⟨Z404,(R Z1230 u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3199⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1441 u96 96),Z2369,Z3546⟩,⟨Z896,(R u36 Z1774 36),(R (R Z2588 u116 116) u122 122),Z3909⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1081 21),Z2047,(R Z2910 u116 116)⟩,⟨(R u78 Z486 78),Z1288,Z2252,Z3307⟩,⟨Z617,(R u85 Z1484 85),Z2409,Z3632⟩,⟨Z927,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2639,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z175,(R u21 Z1133 21),(R u57 Z2083 57),Z3052⟩,⟨Z509,(R Z1340 u122 122),(R u37 Z2287 37),Z3384⟩,⟨(R u78 Z720 78),Z1544,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨(R Z957 u17 17),(R u37 Z1911 37),(R Z2778 u53 53),(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4138,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,(R u37 Z1972 37),(R u63 Z2823 63)⟩,⟨(R u79 Z343 79),Z1194,Z2158,Z3178⟩,⟨Z547,(R Z1392 u123 123),(R Z2351 u14 14),Z3500⟩,⟨(R u79 (R u78 Z805 78) 79),Z1732,(R u121 Z2516 121),Z3821⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1044 21),Z2019,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z421 1),(R u57 Z1245 57),Z2201,(R Z3209 u122 122)⟩,⟨Z594,(R Z1446 u96 96),(R u78 Z2373 78),Z3551⟩,⟨Z901,(R Z1791 u33 33),(R (R Z2593 u116 116) u122 122),Z3924⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1104 85),Z2057,(R u57 Z2925 57)⟩,⟨(R u78 Z492 78),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2259,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1493 85),(R u79 Z2417 79),Z3642⟩,⟨(R Z931 u81 81),(R u37 Z1875 37),(R (R Z2645 u116 116) u123 123),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z184,(R u21 Z1143 21),(R u121 Z2100 121),(R (R Z3101 u122 122) u123 123)⟩,⟨Z520,Z1358,(R u101 Z2307 101),Z3427⟩,⟨(R u79 Z756 79),Z1553,Z2471,Z3742⟩,⟨Z968,(R u101 Z1933 101),Z2793,(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4146,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1986 101),Z2839⟩,⟨Z370,(R Z1206 u32 32),(R Z2168 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z554,Z1424,Z2358,Z3506⟩,⟨(R u79 Z812 79),Z1757,Z2548,Z3854⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1060 85),Z2025,Z2893⟩,⟨(R u65 Z440 65),(R Z1256 u17 17),Z2211,(R u63 Z3231 63)⟩,⟨Z601,(R u21 Z1455 21),Z2382,Z3603⟩,⟨(R Z908 u17 17),Z1811,Z2610,Z4017⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1109 85),(R Z2062 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u78 Z498 78),Z1316,Z2268,Z3321⟩,⟨(R u79 Z660 79),Z1518,Z2435,Z3651⟩,⟨Z942,(R u101 Z1891 101),Z2765,Z4057⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1157 85),(R Z2112 u97 97),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z532,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3469⟩,⟨(R u79 Z766 79),(R u79 Z1591 79),Z2478,Z3752⟩,⟨Z972,(R u101 Z1937 101),Z2797,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
