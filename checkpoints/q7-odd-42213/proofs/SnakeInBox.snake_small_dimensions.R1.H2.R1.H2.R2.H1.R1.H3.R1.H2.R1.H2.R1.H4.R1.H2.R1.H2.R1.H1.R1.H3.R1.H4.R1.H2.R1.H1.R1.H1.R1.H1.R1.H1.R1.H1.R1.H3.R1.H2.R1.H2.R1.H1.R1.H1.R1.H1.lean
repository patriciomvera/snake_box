import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2695793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 57349) (lf 57349)) (lf 7315365933) (lf 123709085573265) (lf 9445818464107210014928)) (node (node (lf 918828891648401540) (lf 136351522422836) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550856883) (lf 6376087579) (lf 139105067180253)) (node (lf 1532059) (lf 4094124085) (lf 1585320401457348640) (lf 3293473)) (node (lf 1026919682631049348) (lf 1477224662940811272) (lf 136904835915945) (lf 3244363))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 981902380739747986) (lf 2056371)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103916265447589) (lf 68725987057749) (lf 141304224751857)) (node (lf 990895282450497676) (lf 12819325111) (lf 9445746397715736690848) (lf 3522857)) (node (lf 96218610196615) (lf 7315497029) (lf 68726792429613) (lf 3359063))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (lf 3288703017) (lf 990909030104334484) (lf 3080313)) (node (node (lf 14161240211) (lf 138554572243056) (lf 14161240211) (lf 14161240211)) (lf 105015777091751) (lf 15101305045) (lf 3318163)) (node (lf 999903581216882830) (lf 55531042086981) (lf 130307766132933) (lf 3522869)) (node (lf 10920688686960707141640) (lf 7449747535) (lf 1135037413527748780) (lf 3408225))) (node (node (node (lf 92918464454791) (lf 1884262) (lf 92918464454791) (lf 92918464454791)) (lf 797232803100295312) (lf 9076798002144061571222) (lf 1007675)) (node (lf 47832446984211) (lf 101717040857256) (lf 6376054863) (lf 3277077)) (node (lf 10773132750418941878276) (lf 6912794631) (lf 131407277777063) (lf 3522881)) (node (lf 8560118005452542083208) (lf 8781650092566125265038) (lf 1974385) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 132505178579089) (lf 9445818464106941382832)) (node (node (lf 11745239183) (lf 125356540198966) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 14832853147) (lf 141304224522429)) (node (lf 14698373275) (lf 8389107765) (lf 141302345490649) (lf 3260709)) (node (lf 56628003282983) (lf 647245) (lf 136905372803241) (lf 3490125))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 186923151433748) (lf 1126035161941164210)) (node (node (lf 1543675923) (lf 125359358771296) (lf 1543675923) (lf 1543675923)) (lf 846777897163571348) (lf 12839492374438441861204) (lf 141304157634800)) (node (lf 14966595735) (lf 21475328048) (lf 194620404039779) (lf 3260715)) (node (lf 127004935774343) (lf 14832771277) (lf 139104396091621) (lf 3490135))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 3288670225) (lf 188022797295686) (lf 141303956185273)) (node (lf 46732801122309) (lf 100617327796375) (lf 139103053717709) (lf 3449251)) (node (lf 1319057) (lf 125908377247941) (lf 1062977070778040516) (lf 3473719)) (node (lf 1333091880732491784) (lf 7449862223) (lf 7584211023) (lf 3514795))) (node (node (node (lf 92368641532038) (lf 98967321215016) (lf 92368641532038) (lf 92368641532038)) (lf 1080961228892078224) (lf 123709622509781) (lf 138555311210682)) (node (lf 1252047979033059334) (lf 4094124083) (lf 123710025162959) (lf 3211543)) (node (lf 95119098552453) (lf 12027736550504854511622) (lf 131407143297191) (lf 3227975)) (node (lf 483373) (lf 62128917192783) (lf 1657386792662171728) (lf 3506535)))) (node (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 1080978823360118928) (lf 811059)) (node (node (lf 927837190414786694) (lf 138550679928886) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 14698569883) (lf 1139548160517701820)) (node (lf 10805747853) (lf 12685107381) (lf 123709890961569) (lf 3227943)) (node (lf 56628540203047) (lf 1794253) (lf 1117024664621449384) (lf 3211601))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 121510599237843) (lf 16577781975)) (node (node (lf 3422740499) (lf 126459138850916) (lf 3422740499) (lf 3422740499)) (lf 1499191) (lf 123709890978005) (lf 3162371)) (node (lf 14966546583) (lf 175925887369248) (lf 59930162520133) (lf 3457327)) (node (lf 127005875298439) (lf 15906480325) (lf 139104396091565) (lf 3277149))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 13356032135) (lf 13356032135)) (lf 91882494582086001678942224) (lf 119311441748167) (lf 1153058410315055288)) (node (lf 14295408787) (lf 9076653869361651925142) (lf 9298167940976811344076) (lf 3383707)) (node (lf 1351717) (lf 116561924366468) (lf 1062977070777794724) (lf 3391803)) (node (lf 101716168335497) (lf 16040730831) (lf 7449731119) (lf 3309923))) (node (node (node (lf 95117487743109) (lf 126455112319016) (lf 95117487743109) (lf 95117487743109)) (lf 3557187603) (lf 123159866687700) (lf 68726792364093)) (node (lf 12282159239) (lf 12685107355) (lf 14967038159) (lf 3326231)) (node (lf 125905424130181) (lf 127008023044231) (lf 9076843046387410583718) (lf 3375433)) (node (lf 1532079) (lf 62128917192781) (lf 1657386792527724592) (lf 3309933)))) (node (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 14295916691) (lf 2023635)) (node (node (lf 114909770817679) (lf 126458065109076) (lf 114909770817679) (lf 114909770817679)) (lf 1387141674136010772) (lf 53332555817045) (lf 25636585582)) (node (lf 846764701211852940) (lf 139100905971885) (lf 9445746397716005191888) (lf 3408169)) (node (lf 10847144907794660253702) (lf 5436448837) (lf 62129722662957) (lf 3424597))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (lf 3288719401) (lf 119311307415701) (lf 3080313)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 1396146124410372118) (lf 14832853205) (lf 3227907)) (node (lf 999887088542466190) (lf 5167947781) (lf 1603340847750594628) (lf 3391797)) (node (lf 1384489) (lf 8707854109071898083468) (lf 130307497500845) (lf 3277151))) (node (node (node (lf 2751537159) (lf 1736788) (lf 2751537159) (lf 2751537159)) (lf 97318390276241) (lf 122609976631495) (lf 1024123)) (node (lf 14295670933) (lf 101717107974313) (lf 53332690001999) (lf 3244303)) (node (lf 55528894308389) (lf 5839118407) (lf 1612349146651181126) (lf 3408193)) (node (lf 128105521225897) (lf 13893165199) (lf 132507191861423) (lf 3424613))) (node (node (node (lf 112711552868493) (lf 100067638165556) (lf 112711552868493) (lf 112711552868493)) (lf 11289668611578937106450) (lf 1794139) (lf 14020088513050138345532)) (node (lf 155035032051730) (lf 12550824091) (lf 53332690051105) (lf 3178785)) (node (lf 125906229436549) (lf 4765294601) (lf 136904835916005) (lf 3490121)) (node (lf 4094042157) (lf 7583965201) (lf 141303419363505) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (lf 11879686309) (lf 132505178595473) (lf 9445818464107210014896)) (node (node (lf 43433863536647) (lf 116560447045686) (lf 43433863536647) (lf 43433863536647)) (lf 12282388627) (lf 12765696389844770185242) (lf 139105067180221)) (node (lf 1794203) (lf 8389107771) (lf 1585320401457250336) (lf 3326241)) (node (lf 1368103) (lf 180324605132808) (lf 136905372803301) (lf 3260747))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 1744981) (lf 1859795)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103916265447573) (lf 68725987057741) (lf 141304224751841)) (node (lf 990895282853150860) (lf 12819292335) (lf 9445746396616225063072) (lf 3162411)) (node (lf 127005338443943) (lf 7315628109) (lf 13429734148748914294828) (lf 3408215))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (lf 62125695672361) (lf 990910679573102740) (lf 3080313)) (node (lf 7748434236364146507923) (lf 105015777091735) (lf 139103322218701) (lf 3326211)) (node (lf 1318945) (lf 46734412128261) (lf 130307766132901) (lf 3359031)) (node (lf 1333091880732508196) (lf 6375989319) (lf 1957999) (lf 3440993))) (node (node (node (lf 92918464454789) (lf 1966192) (lf 92918464454789) (lf 92918464454789)) (lf 1080961229026328744) (lf 9076770979996205891734) (lf 16980599003)) (node (lf 47832446984199) (lf 136351858475188) (lf 12913153249393756520526) (lf 3293461)) (node (lf 10773348923201055662084) (lf 56630687948871) (lf 128108608413863) (lf 3547567)) (node (lf 8560118009301034123400) (lf 1712209) (lf 62129856946257) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 132506252353681) (lf 9445818463007429755056)) (node (node (lf 13892722831) (lf 126456051843126) (lf 13892722831) (lf 13892722831)) (lf 33538661834789) (lf 14967070931) (lf 1153060609606910172)) (node (lf 10403094669) (lf 8389107757) (lf 141302345490593) (lf 3309861)) (node (lf 30239321546759) (lf 745551) (lf 1080992019110461608) (lf 3359055))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 186922681532436) (lf 16712130791)) (node (node (lf 1812111379) (lf 126458870415456) (lf 1812111379) (lf 1812111379)) (lf 828761849185206420) (lf 12839492374438441861196) (lf 141304157634784)) (node (lf 14966595727) (lf 21475328032) (lf 15504023779) (lf 3309867)) (node (lf 100617059360903) (lf 15906513101) (lf 132507057823949) (lf 3539287))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (lf 7583703081) (lf 188022797295638) (lf 141303956054201)) (node (lf 1243022085866012676) (lf 135802505322663) (lf 14832804045) (lf 3482023)) (node (lf 1843361) (lf 117111747289221) (lf 1062977070778040484) (lf 3506487)) (node (lf 97318121824421) (lf 100949364644900102929432590) (lf 7584210991) (lf 3539297))) (node (node (node (lf 92368641532036) (lf 100066832859176) (lf 92368641532036) (lf 92368641532036)) (lf 1466419) (lf 136903762043093) (lf 2072701)) (node (lf 12282159251) (lf 8254890043) (lf 15101321431) (lf 3227927)) (node (lf 125905692598437) (lf 127008023109831) (lf 9076870068535266394310) (lf 3260743)) (node (lf 163831125229612) (lf 6510223437) (lf 1657386792662171696) (lf 3539303)))) (node (node (node (node (lf 1409359877) (lf 3539315) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488437388) (lf 1080987069898670224) (lf 203417839222834)) (node (node (lf 18143082831881) (lf 117661971955796) (lf 18143082831881) (lf 18143082831881)) (lf 1387141674136125476) (lf 16846119067) (lf 1153060608667254972)) (node (lf 12684894357) (lf 139100906021045) (lf 141302345474257) (lf 3309863)) (node (lf 56628003266567) (lf 1794255) (lf 1941613) (lf 3342673))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452239) (lf 119311307530437) (lf 16577781943)) (node (node (lf 10109040946669330530323) (lf 131956697071716) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 30239992635415) (lf 139103322218715) (lf 3187075)) (node (lf 12819062927) (lf 1613893) (lf 59930162520101) (lf 3178801)) (node (lf 819750800968704134) (lf 13758931085) (lf 132507057627309) (lf 3293533))) (node (node (node (lf 7305658333200028598407) (lf 1376296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 119311441748119) (lf 1121531562716496056)) (node (lf 117110136283283) (lf 9076626847213796245654) (lf 1826911) (lf 3178761)) (node (lf 29140078370853) (lf 125358017388676) (lf 1892455) (lf 3178813)) (node (lf 101716705222821) (lf 14027448463) (lf 13503521126143398363182) (lf 3342691))) (node (node (node (lf 112709673787525) (lf 131952670539816) (lf 112709673787525) (lf 112709673787525)) (lf 3959873587) (lf 136354006221012) (lf 1711436586065690716)) (node (lf 14429642887) (lf 16845873339) (lf 1008928926708973774) (lf 3195163)) (node (lf 99517413499013) (lf 117661570228358) (lf 9076870068535266164902) (lf 3408201)) (node (lf 12483674284) (lf 53331750395921) (lf 141303419363565) (lf 3342701)))) (node (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 14698602707) (lf 2023603)) (node (node (lf 6493974569610265067656) (lf 131955623329876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103916265447603) (lf 68725987057755) (lf 25636585566)) (node (lf 990879889287708812) (lf 16980091061) (lf 8302034753247350751392) (lf 3424553)) (node (lf 10847144912192706764806) (lf 6241787981) (lf 68727060930637) (lf 3473749))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (lf 62125695688745) (lf 990910679573217476) (lf 3080313)) (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (lf 170427993604118) (lf 16980353243) (lf 3252619)) (node (lf 999903581619568790) (lf 6778691653) (lf 1603340847750594596) (lf 3424565)) (node (lf 26940786663461) (lf 1695823) (lf 139104127393965) (lf 3293535))) (node (node (node (lf 2751537157) (lf 1753174) (lf 2751537157) (lf 2751537157)) (lf 132503030833321) (lf 122609976533143) (lf 8389615707)) (node (lf 117110136283269) (lf 136901614297269) (lf 6510338135) (lf 3490067)) (node (lf 55528088969221) (lf 6912860231) (lf 1612349146651181094) (lf 3440961)) (node (lf 128105521160329) (lf 16040845519) (lf 131407143362735) (lf 3457381))) (node (node (node (lf 11610988677) (lf 123157382692916) (lf 11610988677) (lf 11610988677)) (lf 12282405043) (lf 6376104027) (lf 14020088513050138345532)) (node (lf 155037179535378) (lf 16845856923) (lf 53332689952801) (lf 3211553)) (node (lf 810742502202318980) (lf 5436383241) (lf 128108608659625) (lf 3539273)) (node (lf 7315267629) (lf 62128917192721) (lf 141303419347177) (lf 3309935))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (lf 12685025453) (lf 132506252353741) (lf 8892402629997261095088)) (node (node (lf 1216014781417381894) (lf 117659958689846) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 12550824083) (lf 14832853203) (lf 141304224653533)) (node (lf 12550627475) (lf 68723570860085) (lf 1585320401323032608) (lf 3178789)) (node (lf 30239724216359) (lf 180325276237832) (lf 132506789388457) (lf 3293515))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 11879702671) (lf 51132995510293) (lf 1859763)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973625493) (lf 68725718556749) (lf 141304224686305)) (node (lf 12819112091) (lf 105015844192430) (lf 1859683) (lf 3195179)) (node (lf 100616656707719) (lf 100344827939109294114897932) (lf 13429788193594314162220) (lf 3424599))) (node (node (node (lf 11208302727) (lf 1179664) (lf 11208302727) (lf 11208302727)) (lf 3288702993) (lf 1761367) (lf 141303956299961)) (node (lf 1220629) (lf 101717107859607) (lf 15101305037) (lf 3350935)) (node (lf 6509830161) (lf 55531042021381) (lf 128108474179749) (lf 3408183)) (node (lf 1333088032240467976) (lf 7449731143) (lf 7584211047) (lf 3473761))) (node (node (node (lf 79174032212100) (lf 2031736) (lf 79174032212100) (lf 79174032212100)) (lf 1080961229026328720) (lf 9076798002144061472918) (lf 16980598971)) (node (lf 1252030384766599174) (lf 136351858475176) (lf 123710025195735) (lf 3326229)) (node (lf 10773348927599370608644) (lf 47834057990151) (lf 131407143526599) (lf 3227973)) (node (lf 8560118009301034107016) (lf 6510223439) (lf 62129856946225) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 1080987069898670284) (lf 1007715)) (node (node (lf 13892706439) (lf 131953610063926) (lf 13892706439) (lf 13892706439)) (lf 33538661834773) (lf 16846151899) (lf 1153060609606910140)) (node (lf 14832328853) (lf 68723570810925) (lf 123709890961617) (lf 3326245)) (node (lf 56628540153895) (lf 181425459019852) (lf 1117020816129425576) (lf 3440975))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 1531274456545656852) (lf 16712130775)) (node (node (lf 3422724115) (lf 131956428636256) (lf 3422724115) (lf 3422724115)) (lf 846776247694688404) (lf 12839492372788973043788) (lf 141304157569248)) (node (lf 10403111055) (lf 175925887369248) (lf 15436906723) (lf 3326251)) (node (lf 127005875364007) (lf 14027432077) (lf 132507057823917) (lf 3440987))) (node (node (node (lf 11208417415) (lf 126453501706256) (lf 11208417415) (lf 11208417415)) (lf 62125695639569) (lf 188022327394326) (lf 1153058410315186392)) (node (lf 1243039678052057092) (lf 7010591510958326464662) (lf 16980353237) (lf 3514795)) (node (lf 15100813457) (lf 125907840311429) (lf 1044961022799544484) (lf 3522871)) (node (lf 101716168335525) (lf 14027448519) (lf 7449927759) (lf 3162467))) (node (node (node (lf 1206988890464952324) (lf 117659019165736) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 3691421747) (lf 136904298930391) (lf 68727732019293)) (node (lf 14429642899) (lf 11585104750433446281242) (lf 15101321423) (lf 3277079)) (node (lf 99517145063557) (lf 118211393151111) (lf 9076870068535266394278) (lf 3293511)) (node (lf 1433773) (lf 7583965261) (lf 13577312605488510795824) (lf 3178861)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 14430150867) (lf 2056439)) (node (node (lf 26940249612297) (lf 123159530176596) (lf 26940249612297) (lf 26940249612297)) (lf 1387141674136125460) (lf 9224371956933029675162) (lf 8255299679)) (node (lf 14832378005) (lf 16980091067) (lf 141302345474209) (lf 3326247)) (node (lf 56628540137479) (lf 14631420108) (lf 68727060930661) (lf 3375445))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 121510599237829) (lf 16577650871)) (node (node (lf 10134659219) (lf 136354743648356) (lf 10134659219) (lf 10134659219)) (lf 170427993702438) (lf 15101305051) (lf 3195139)) (node (lf 14966841499) (lf 5704884293) (lf 55531981545509) (lf 3227955)) (node (lf 1035923583082487942) (lf 15906611405) (lf 139104127590605) (lf 3342685))) (node (node (node (lf 1122313) (lf 1474612) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 122610110881991) (lf 1153058409375531192)) (node (lf 12147925125) (lf 9076653869361651826838) (lf 53332690034775) (lf 3211529)) (node (lf 55528357437477) (lf 125358554259588) (lf 61029808365607) (lf 3350935)) (node (lf 101716168319113) (lf 14966972615) (lf 132507192058063) (lf 3375461))) (node (node (node (lf 11611021453) (lf 136350717116456) (lf 11611021453) (lf 11611021453)) (lf 3691405331) (lf 136354476007638) (lf 1711436586065690684)) (node (lf 14429905047) (lf 12819325083) (lf 1843297) (lf 3293467)) (node (lf 125906229502117) (lf 126457663250566) (lf 9076870067985174806694) (lf 3424585)) (node (lf 1417261) (lf 7584096337) (lf 132507192107217) (lf 3211631)))) (node (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 14430134419) (lf 2056419)) (node (node (lf 7674566190327676371080) (lf 136353669906516) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101716973740197) (lf 68725718605909) (lf 25636487262)) (node (lf 990895282853200020) (lf 16980091053) (lf 9445746397716005191840) (lf 3457321)) (node (lf 10847144912193109417990) (lf 7315529805) (lf 68727060930605) (lf 3490133))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (lf 3288719377) (lf 990910679573217428) (lf 3080313)) (node (node (lf 14161207443) (lf 138553901154406) (lf 14161207443) (lf 14161207443)) (lf 1396146124410372118) (lf 123709890928845) (lf 3260675)) (node (lf 999903581619568782) (lf 5704818693) (lf 1603336999258325028) (lf 3473717)) (node (lf 22542605918217) (lf 5436465223) (lf 1080994217999302828) (lf 3318163))) (node (node (node (lf 2751602697) (lf 1835104) (lf 2751602697) (lf 2751602697)) (lf 132503030833297) (lf 9076798002144061571270) (lf 8389615675)) (node (lf 954862087049461892) (lf 136901614297257) (lf 6510338127) (lf 3178773)) (node (lf 55528894341157) (lf 6912925767) (lf 1612345298024710182) (lf 3473729)) (node (lf 8560118009301034123428) (lf 14966972559) (lf 131957436039342) (lf 3506533))) (node (node (node (lf 13758472325) (lf 125356405981236) (lf 13758472325) (lf 13758472325)) (lf 12550840499) (lf 8255152219) (lf 1711436585126035516)) (node (lf 155037179789339) (lf 9224227824150620029082) (lf 53332555735073) (lf 3244321)) (node (lf 1026915284316102788) (lf 180325276237892) (lf 136905372803303) (lf 3162443)) (node (lf 4094009381) (lf 101553901350691461298487312) (lf 132507057856689) (lf 3342703))))) (node (node (node (node (node (lf 141838207991812) (lf 3482023) (lf 141838207991812) (lf 141838207991812)) (lf 15906250925) (lf 123709085556881) (lf 9445818464107209818288)) (node (node (lf 9731956871) (lf 123157516910646) (lf 9731956871) (lf 9731956871)) (lf 837769598330101906) (lf 16846135515) (lf 141304224653501)) (node (lf 14698111123) (lf 4094074925) (lf 123710025212121) (lf 3227941)) (node (lf 25841275035655) (lf 180325276221448) (lf 136904835899561) (lf 3342667))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 186923151433796) (lf 1728691)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 846777897163571364) (lf 12839366271999406669900) (lf 141303956250849)) (node (lf 12819112087) (lf 4094042145) (lf 6913040483) (lf 3244331)) (node (lf 127005875314855) (lf 14027432133) (lf 13429788191944442740780) (lf 3473751))) (node (node (node (lf 13355786375) (lf 92368640737296) (lf 13355786375) (lf 13355786375)) (lf 7583703085) (lf 52232641372183) (lf 136905775325369)) (node (lf 46732801122323) (lf 105015642841255) (lf 16980386013) (lf 3416479)) (node (lf 158336117121040) (lf 11953940565911115702276) (lf 130307497435301) (lf 3424567)) (node (lf 1333091880732508168) (lf 5302181903) (lf 62129856897103) (lf 3490145))) (node (node (node (lf 92368171745412) (lf 2064508) (lf 92368171745412) (lf 92368171745412)) (lf 1080961229026295952) (lf 9076798001593970114710) (lf 16846119099)) (node (lf 1252047976952643590) (lf 136351858458792) (lf 15101321435) (lf 3162391)) (node (lf 99517413531813) (lf 56630687883271) (lf 127008828350631) (lf 3211591)) (node (lf 385069) (lf 7583965263) (lf 62129722499121) (lf 3457383)))) (node (node (node (node (lf 9798992004) (lf 3391859) (lf 9798992004) (lf 9798992004)) (lf 15906349229) (lf 1008921229322190992) (lf 1007667)) (node (node (lf 13892968591) (lf 136351656640566) (lf 13892968591) (lf 13892968591)) (lf 29140480991253) (lf 14967070875) (lf 1153060609606779068)) (node (lf 12684845197) (lf 11658900734477227950124) (lf 141302345474265) (lf 3211559)) (node (lf 56627600613383) (lf 1695949) (lf 1117024664621465768) (lf 3178833))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (lf 12819226767) (lf 1531274456545656852) (lf 16712130743)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 846777897163456660) (lf 12839492374438441812044) (lf 141303889133792)) (node (lf 12819062935) (lf 21475229728) (lf 1876069) (lf 3440943)) (node (lf 127005338427527) (lf 14832738501) (lf 139104396091597) (lf 3178845))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (lf 7583703057) (lf 1540282755446259734) (lf 1153058410315186360)) (node (lf 12147925139) (lf 9076653869361651925158) (lf 16980353229) (lf 3547567)) (node (lf 15100813457) (lf 125908377182341) (lf 1062975421309026468) (lf 3359035)) (node (lf 101716705222823) (lf 14966989007) (lf 7449927727) (lf 3228003))) (node (node (node (lf 9731940485) (lf 123156577386536) (lf 9731940485) (lf 9731940485)) (lf 3959857203) (lf 136904298930389) (lf 68727731888189)) (node (lf 118209782145171) (lf 12819341499) (lf 14967070935) (lf 3293463)) (node (lf 125906229469349) (lf 127007486173319) (lf 8781695141208057757862) (lf 3342663)) (node (lf 1532077) (lf 5436448785) (lf 1657386792661942320) (lf 3195245)))) (node (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 14698586323) (lf 2023651)) (node (node (lf 97316511015049) (lf 125358553464916) (lf 97316511015049) (lf 97316511015049)) (lf 1387137825643986964) (lf 1810525) (lf 210014909087838)) (node (lf 14832377997) (lf 12685058221) (lf 141302345441441) (lf 3375401)) (node (lf 10846928735012546469894) (lf 1679437) (lf 62129722662989) (lf 3391829))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 121510599237781) (lf 2039929)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 170427993702422) (lf 139103053766869) (lf 3219847)) (node (lf 855771900466610318) (lf 6778626117) (lf 59930162274341) (lf 3375413)) (node (lf 1035927981531652230) (lf 15906480269) (lf 139104127590573) (lf 3211615))) (node (node (node (lf 1140924423) (lf 1490998) (lf 1140924423) (lf 1140924423)) (lf 132503030849681) (lf 119311441649815) (lf 2056315)) (node (lf 14295408773) (lf 9076653868811560468630) (lf 6510338139) (lf 3293453)) (node (lf 29139809902597) (lf 1630279) (lf 61029808136231) (lf 3375425)) (node (lf 128105521160357) (lf 16040714439) (lf 132507192058031) (lf 3391845))) (node (node (node (lf 13758505101) (lf 138549740404776) (lf 13758505101) (lf 13758505101)) (lf 3959840787) (lf 136354476007636) (lf 1711436586065559612)) (node (lf 118209782145159) (lf 16845889723) (lf 53332690051153) (lf 3326235)) (node (lf 125905692565637) (lf 5436399685) (lf 132506789404901) (lf 3457353)) (node (lf 3288703013) (lf 6510223377) (lf 132507192107185) (lf 3244399)))) (node (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (lf 11142328842871013425166) (lf 14698569875) (lf 2056403)) (node (node (lf 7674638247921714299016) (lf 138552693194836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103915996995749) (lf 53332555767885) (lf 210014909087838)) (node (lf 990895282853200012) (lf 1135011022429913260) (lf 9445746397716005126304) (lf 3506473)) (node (lf 100617059377319) (lf 6241755205) (lf 68726792429645) (lf 3539285))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (lf 7583703087) (lf 972894631594852500) (lf 3080313)) (node (node (lf 12013756563) (lf 136355548954736) (lf 12013756563) (lf 12013756563)) (lf 101717107957927) (lf 139103322218709) (lf 3293443)) (node (lf 999903581619536014) (lf 6778560517) (lf 1603340847750348836) (lf 3506485)) (node (lf 26940786663433) (lf 6376005711) (lf 1135039063399170220) (lf 3375457))) (node (node (node (lf 9740061023700435124228) (lf 1867876) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132503030800529) (lf 8191327264458147414166) (lf 1007707)) (node (lf 1237015) (lf 136901614280873) (lf 6376087639) (lf 3227925)) (node (lf 55528894275589) (lf 5839052807) (lf 1612349146650951718) (lf 3506497)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 131407076245678) (lf 3539301))) (node (node (node (lf 13758734477) (lf 126455917625396) (lf 13758734477) (lf 13758734477)) (lf 12148170899) (lf 8255168603) (lf 141304224768237)) (node (lf 1269907) (lf 1548349) (lf 1585320401457348688) (lf 3277089)) (node (lf 1026919682362613892) (lf 1477224662940811272) (lf 132506789404841) (lf 3195211)) (node (lf 7315234853) (lf 132506252353743) (lf 141303419347121) (lf 3375473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a42461c35d0891 0x186c16a48c5899a 0x20743e142cd859a 0x5cc18b82ae85ab) (w 0x9ec16848c781aa 0x3540b682ae9193 0x233632c869a9197 0x1f6c365879b084d)) (q (w 0x234619d853f119f 0x20b43eb48d38b2a 0x20246bc80111ab 0x20e43d048d98766) (w 0x1d0a46ec77111b7 0x20b441548df9072 0xad2471c7c111c3 0x1c9c0b181eb030a))) (q (q (w 0x1ae435986bb0e0a 0x15b2472c0070d62 0x1a62473c61b0c4a 0xbc1a948e98b8a) (w 0x1a2c21d843d0b52 0xada475c4170cc6 0x23be34d88ed8c1e 0x1b24366883d0e96)) (q (w 0xe52478c7a50f52 0x3a479c4ed09ce 0x10f401788f581a2 0x187c21e48f78876) (w 0x9b415b48f98d16 0x1184318837491f7 0x20e441b48fd88be 0xaa2480c82911ff)))) (q (q (q (w 0x4620eac2ad03aa 0x1192481c0ff019e 0x200222fc45f0c32 0x17a4339846591c2) (w 0x241e306869e920b 0x226c44f85a9112d 0x242e30a868a9213 0x205a486c5270ab1)) (q (w 0x243e31e88371072 0x2446364881b0c7d 0x20e43ca49138f86 0x156248bc7a1122b) (w 0x20b43ac4907920e 0x246e413877e9233 0x247641b88390f7d 0x245c215491f8a06))) (q (q (w 0x1b4440686129243 0x1b4441b869a901b 0x1cea492c7571247 0x201c3d3473b903a) (w 0x237c39b49278fce 0x24ae41687969253 0x1f243e3492d8f82 0x140c498c75f125f)) (q (w 0x24d648c87389267 0x1e6249bc6590d2d 0x1cfc14b4939903a 0x118249dc79d0d9a) (w 0x5bc2a6493d89d6 0x25063668840927f 0x1e5c36387c10a09 0x1b1c40c863e9287))))) (q (q (q (q (w 0x1a624a3c797128b 0x1d6419849498cb2 0x25360d480529297 0x1d6a4a7c8390ead) (w 0x254619789119222 0xcba379c8270de5 0x254e41b86d10eae 0xaa24aac8df0ead)) (q (w 0x251439c49578c36 0x4c4a2c26d052e 0x86c15a4959802a 0x256e3a182b48437) (w 0x1a5a4aec26d052d 0x20e43ff495f8c1e 0x258e2d4869292c3 0x140a360c6c10ddd))) (q (q (w 0x1ef43c246ef9226 0x25960f5838d0e56 0x19424b3c1a505a5 0x9fc15449698c5e) (w 0x3a4b6c0d312d7 0xf1c224496f81a6 0x7ac362872c878f 0x1ce441688188e5b)) (q (w 0x25ce20a843c92e3 0x1a3a4bac6110a79 0x19940f949778636 0x25ee26d850292f3) (w 0x1a72375c8150dd5 0x133421e497d8b8a 0x2606265839492ff 0x1b1437849838972)))) (q (q (q (w 0x261610181f28de3 0x1a4a4c3c82d0e71 0x262e26789898b5e 0x26363ce87c90e7d) (w 0x9b449dc93b0855 0x1f6c403879a931f 0x264e29e842b1323 0x26560d386330ae5)) (q (w 0xb324cbc31b0551 0x9ec4cb4999833e 0x217a4cdc0d9132f 0x253c41b499d8b2a) (w 0x254e4a9869c929f 0x1e724a1c943085d 0x1284433499f8f92 0x268e16f864e9343))) (q (q (w 0x206a4d2c5930d25 0x26a63ad89a7903a 0x1f824d5c92b1031 0x197c34d49ad9072) (w 0x186431382d2935f 0x26ce307869a9363 0xb4a4dac4c30a31 0x12ec1ca49b784d6)) (q (w 0x1cae39581ea9373 0x17bc4b0c961106d 0x258434c49bb8d3a 0x107c0838494937b) (w 0x1a6c3078296820f 0x1b1c41b8739083f 0x18d416949bf8da2 0x270e4aa832a9383)))))) (q (q (q (q (q (w 0x23da39dc73b105d 0x207441749c59306 0xa6439d8676938f 0x25be06d896e8e77) (w 0x1ce436387590655 0x9b44e4c2950e73 0x273632c86769397 0x19d24e7c6590ce9)) (q (w 0x237c41449d19202 0x274e32c8677056a 0x10544e249d58612 0x215416d885693af) (w 0x276e269869a93b3 0xad406f860f11fa 0x1b443a188370576 0x23324eec32f0eae))) (q (q (w 0x256a4efc6d1106e 0x1d5c195495b8da2 0x270e4e182b493c3 0x16544f1c54b10bd) (w 0x246441549e58b26 0x275613689d49233 0x279e38d881d0eb5 0x13ca4f4c3b10b7d)) (q (w 0x4dc1ea848f891e 0x256c3ab49eb827e 0x199c31449ed865e 0x27c626d844893df) (w 0x4fa4f9c6d10f42 0x215a4fac0df0286 0x2154433818313aa 0x17c40a889e493ef)))) (q (q (q (w 0x27e61fa824b0386 0xb0433482fb0281 0x125c26689f7058a 0x23dc1c983d907aa) (w 0x194c028861f138a 0x1fd247bc5630c56 0x174c4e2c38d1236 0x27ee41e88cc93ef)) (q (w 0x11244fec7a50d92 0x216c500c4db13ff 0xb8415f8629082a 0x70a501c86706ae) (w 0x275c1b94a0582a2 0xb8432949d780a2 0x281e0dc85630c56 0x110c3b8833306f9))) (q (q (w 0x1e8406b83f50da2 0x136c224800f10c6 0x280c20c86a1099a 0x6e450382bf0c52) (w 0x194c2b3805106ae 0x23dc2b1862b0c9a 0x23de4eb836b10b6 0x1d2c36687a90891)) (q (w 0x281e26d82b51407 0x28260a180a31089 0x69c42b826d140d 0xdac42d88f710a6) (w 0x60c1ab885513ae 0x1c6c40289f891ef 0x1d6c3ae86c90d96 0x283640e87a49417))))) (q (q (q (q (w 0x28462248a0f907a 0x281c3078a138d36 0xdac4eb4a0789b6 0xa244ec8a0710b6) (w 0x18ac1ab865311ee 0x4fa47bc5630306 0x81c13089d78292 0x278a130c6090c02)) (q (w 0x17c40a881590b26 0x1b2c38d88050386 0x28563ad875d0d92 0x1f0c50bc81d0ee9) (w 0x17450cc503070a 0x275c4228a1b828a 0x214c130886307ea 0xb1416e81ad0582))) (q (q (w 0x60c50384db10ae 0x20f440e874684c3 0x287e34d82b5143b 0x140c02a805d1411) (w 0x28263b887bf070a 0x2112130c64b04c1 0x205435c4a2180ba 0x289600387271447)) (q (w 0x217a513c5491339 0x8342df4a298a92 0x1102515c5490a9a 0xaac15786270d12) (w 0x69c50388568d13 0x1122516c18306ae 0x1c5c517c6d10f42 0x28ce0ac81c31463)))) (q (q (q (w 0x15342db802d02f5 0x2154519885f0a92 0x28ce429835712de 0x200c51ac81d0e35) (w 0x164c0a885f10386 0x28c251bc5490a9a 0x1a2442a4a3189b6 0x70c42f815102b2)) (q (w 0xd5c5198a31146e 0x159c2b180510306 0x13d42f086ad09b6 0x1dc2344c8530496) (w 0x1a24199837d145e 0x98432783f5145a 0xdcc1ec83cd07aa 0x18ac1ab80510ad2))) (q (q (w 0x11ac42d84db0ac6 0x136c4fd468991ee 0x1c511878093f7 0x1e942244a23871a) (w 0x136c1ab89fb0d92 0x1b244fd4a2d90b6 0x28b443347a58f4a 0x193c34488630d42)) (q (w 0xf641e683d504c2 0x23dc235885b06e6 0x18ac1ab80510ad2 0x20ac33b42618ac6) (w 0xd3c51546898d8e 0x27ee136829291ef 0x28a2516c27b0555 0x28a6199833b0b26))))))) (q (q (q (q (q (q (w 0x1e5441484270ce6 0x196422487a10da2 0x1dca518c4a109b6 0x219a519c797105a) (w 0x28c61ab88591462 0x1b4450489d704cd 0x6b416087a110a6 0x215c22482c505ba)) (q (w 0x218c50384db07ea 0xf343298a310d42 0x11141b9847107b2 0x60c27a862b06ae) (w 0x9842b3856300a2 0x141449684269413 0x1a4442f84970676 0x72c10282070a96))) (q (q (w 0x21141338265028a 0x72e110886307ea 0xbe4132c4bb0929 0x198c314825903e6) (w 0x8842b3841b0c56 0xb1c16489d69463 0x72c51881b313af 0x21642b180510442)) (q (w 0x198c31486a104c2 0x282442d841b0c56 0x50c05141cb8ace 0x1d5c0e3832f00aa) (w 0xad43a186d10e2e 0x60c12589d710ae 0x41c00749d784d6 0x15342a481710d0a)))) (q (q (q (w 0xdf4199833b10be 0x1dc2518c66306ae 0x69c42b8a3112b6 0x1440c189d710a6) (w 0x9ac1fa85670ac6 0x69c4f6885692b7 0x12524ebc26b0306 0x141424b89ed8206)) (q (w 0xe143ba86c90f86 0x5144eb885300ba 0x72c4ad8845049e 0xfd4130885906ae) (w 0x198c31486a110c6 0xdac1ca841b0c56 0x72e2b38a0910b6 0x17c2132c10304c9))) (q (q (w 0x256e125837d1452 0xcec42f85b50a91 0x50c19749d78666 0x1744228073013a) (w 0x1d6c38f81c700aa 0x1dd43bc86c90d9a 0x152a039c24b06fa 0x1dc41be4a298b6a)) (q (w 0xad4518c7430da2 0xb7c42b885504da 0x194c0398853034e 0xd5c20e8451001e) (w 0x158c02881830c56 0x9b451882b880e7 0xb7c47e885501be 0x1440c183570c96))))) (q (q (q (q (w 0xa14332862891fb 0xd340b5800f03e6 0x28c62da85490a96 0x14f451bc6110569) (w 0xad251cc18302a2 0xc6c1574a3b84da 0x31451c8a3b10aa 0x1d0c3cb87d70856)) (q (w 0x1dc43b986d10d8e 0x23f4518885f06fa 0xd5c0d381a310ae 0xdac02881830c56) (w 0x218c1fa8a0910b6 0x98442c89d70d42 0x27247ec5630ace 0x51402a884500ee))) (q (q (w 0x1c7c19781c70286 0x1de436486cd0eb6 0x214c125837d0eea 0x72c4eb807311fa) (w 0x159c2b1818306ae 0x282442d826110b2 0x1ce350886307ea 0x7cc0d68a3b10ad)) (q (w 0xc6c18a831d10aa 0x10ac06281490246 0x1b4436387430f2e 0x275c1be87710ee6) (w 0x104c20683a9075a 0x60c27a835700e6 0x98442c85670ac6 0xfd4504885b06d6)))) (q (q (q (w 0x7ca039c6a110c6 0x48c0e5c315063a 0x1b1c3cb842b018a 0x2644eb837d0ee6) (w 0x13d420683a9075a 0x26e204cc86307ea 0xbc1dc48fd899e 0xe540f9800f0b76)) (q (w 0x47c0818101016e 0x26e647e81cb0246 0xe540078663020d 0x23f44dc807700de) (w 0x8ac04880990292 0x158c028835700e6 0xdac13088590ace 0x1ce3508a0910b6))) (q (q (w 0x214c04cc1590a79 0x215436382590fae 0xb406a87730426 0x2dc0f9800f06fa) (w 0x48c08f885f0cca 0xeb44eb85490d22 0x104c20683a70756 0x2de0e588fd06ae)) (q (w 0xc92083c91d0d35 0xbd609f813905ea 0x30a1d6c6c50d85 0x24fc42f441384fe) (w 0x27a2361c3330676 0x7942a682070bfe 0x1b1616f816f0a96 0x109a3ebc4f50d59)))))) (q (q (q (q (q (w 0x1dcc49fc6c70f2e 0x275442a86c306fa 0x219c250818306ae 0x109a4dcc85710b2) (w 0x20bc4f4c6c90f32 0x1b0c2c986731463 0x97c42a86050cb2 0xfdc431884513aa)) (q (w 0x215c4dc83e307ea 0x15a42b18183034e 0x216443384a10ace 0x8240f946c384c2) (w 0x232415582a90642 0x128421349b984f6 0x354067800e9473 0x276413d82a9147b))) (q (q (w 0xac417f830910aa 0x29061408628947f 0xe540f9841b0cce 0x217c2a485ab0b5a) (w 0x28e2521c3330676 0x19dc41786c90f32 0x290c2508659147e 0x158c028862b0366)) (q (w 0x216442d836b0ace 0x219c50486c304c2 0x27d42824a0980e6 0x27d63a287c10576) (w 0x1b2441e85d30d31 0x287c15a84dd0e8e 0x10a419e80ca8e8f 0x1fd43a38275084e)))) (q (q (q (w 0x1c9435986b70dba 0x80418181eb0e46 0x1e5c41586730cee 0x27da51cc6590942) (w 0x1a641f583e509ae 0x1b1c41d89f5119a 0x6b442b89d51472 0x282410a822b0452)) (q (w 0x60c2a985e10cb2 0x98442c88670942 0x8409149d580e6 0x26c050800f0752) (w 0x215442280771206 0xbfc1848143028a 0x1f5a481c329065e 0x256a039c07313aa))) (q (q (w 0x20a23ebc7731002 0x164c51349d591b6 0x289e3e487a89413 0x33c4b54a398e96) (w 0x290e32b869a92d7 0x7ca522c1590385 0x3544cb4a478502 0x88451f81b29493)) (q (w 0x19cc1f185930c0a 0x1efc41484ff0cee 0x20dc26988cc9497 0x12843618a4b0da2) (w 0x14435088670cb2 0x98442c85690ac6 0x19ca361c07309a6 0x28ec42a4a4b8cb2))))) (q (q (q (q (w 0x214c0d382df10ae 0x1dd4402865312b6 0x1b4436486cb0e86 0x11543df87c30f8a) (w 0xd5c1fa837309fe 0x158c02881830c56 0x134c13088590ace 0x1b0c431807307aa)) (q (w 0x256e2a6885e8d97 0x1dc00780d50245 0x13bc09b839501fe 0x286c4ee88450286) (w 0x214c11582290496 0xc6c16d82df0366 0x60c1ab885513b2 0x11541ea84d300a2))) (q (q (w 0x116e1fa845908b6 0x29427780770729 0x50c0a280b7108a 0x183436887bf0a06) (w 0x68c0e781d10e86 0x9b41708a3b143e 0x1440c184f50562 0xf5426985670ac6)) (q (w 0x2de144886307ea 0x48c0e8c0c50855 0x1e5c4eb80770292 0x286c3638395108a) (w 0x72c31487d70cc6 0x69c0d682bf10a6 0xfd422d80b710ae 0xd5c22a84590ca6)))) (q (q (q (w 0x1b0c43183d509a6 0x1b2c2508867092e 0x18ac2b1856700e6 0xf541b9826110b2) (w 0x18a2039c05100e6 0x16ec0f940b78cc6 0x1a3c3318665072a 0x116647e81cb0d26)) (q (w 0x11640d181ad05c1 0x11c4326445b8512 0x13d4365c62b0d87 0x98422280730ac6) (w 0xc4481835093bb 0x92c50489e51416 0x240e2c9860310c6 0x27e41f1860910c5))) (q (q (w 0x1b1c38c880113ea 0x196448186731056 0x502481c8590942 0x18a414d868f0912) (w 0x92c3a3429b8cc6 0x50c35b832f0fea 0xe343ab813f0efe 0x1d0c26b84dd0da2)) (q (w 0x174a3a3c2b5143e 0x1adc19787f50496 0xe3409f877f0286 0x1a6c34c84d709ba) (w 0x1b4436388370eb2 0x275c21387950f2e 0xa6e14d8395072e 0x109c199833b12b5)))))))) (q (q (q (q (q (q (q (w 0x1d0c14e86d10f2a 0x183c32b82b50c52 0x23543eb429b8536 0x217c43183f50a72) (w 0x18444eb85b50b5e 0x198c2c98747072a 0xc6c4bb86930cae 0xd5c14d8497093e)) (q (w 0x8a4110890310ce 0x214c0d982150456 0x21544ec82db05be 0x15a402881830aa6) (w 0xdac13088590ace 0x193422a845708a2 0x18ac32789dd10b6 0x219a14dc0730ac6))) (q (q (w 0x274a35bc30908b2 0x1adc22c88670942 0xa240c182e10346 0x14fa368c26d0562) (w 0xdac368474782b2 0x18ac32789dd10b6 0x216414d80730ac6 0x285419846d184c2)) (q (w 0x14123ebc24b07ea 0x219c250867311c6 0xeac2c983950cc6 0x195c304860307c6) (w 0x128422d886691c7 0x1994433445b8a0a 0x164c103867503e6 0x1f1c22d83e30c02)))) (q (q (q (w 0x1d7c36386cd1056 0x238c11b83310eb2 0x15a40c187d710c6 0x69c429826110b2) (w 0xdac14d81ad0d6e 0x193c15f86290cae 0x18ac039864d08a2 0x159c4ee885b0ac6)) (q (w 0x40c080866884c3 0x9840a1813b08b2 0x6b416082bf0c52 0x115c22a86d110ae) (w 0x18ac326864f08a2 0xdac03985670ac6 0xcaa039c9dd10b6 0x165444642619262))) (q (q (w 0x81c300429b9112 0x11ac32644518c12 0x180422885c088ab 0x8840e781b288a3) (w 0x116e48c867488b3 0x71a2b3c3090662 0x1de4366871f0496 0xae235bc3f5070a)) (q (w 0x167433a46d19472 0x1de63e487788f8f 0x179433a471f8e3e 0x20ae1fa85f08faf) (w 0x193a471c3fb0a05 0xcec21749038c56 0x275e19d842692b7 0x10bc4eec939105d))))) (q (q (q (q (w 0x15342c983330ce6 0x1e7421449e58a96 0x1a366c73f0d9a 0x10a235cc6bb0d72) (w 0x20bc35dc6c90f32 0xc243cec6770f33 0x27e61f1860093eb 0x109a4fac65913e9)) (q (w 0x40409d4a098666 0x285606f82ba9417 0x21f24f7c41b13dd 0x1cb43fe4a1b8676) (w 0x293619d88889473 0xb42527c3a10ce5 0x29460d68a47948e 0x1f0c364877506f9))) (q (q (w 0x31421746c98a0a 0x294e13d82a68f87 0x1c8216ac2d50e35 0x1b3c3a6471b8d9e) (w 0x7ca3a6c2b50e43 0xfd41c24a558346 0x1d06367874094af 0x294a512ca2503d5)) (q (w 0xb6c5164a5982ea 0x183c366829494b7 0x29761fa837c8d9b 0x19ca393c72703d5) (w 0x183429c47998f32 0x1e063c0838c94bf 0x298618b831103e5 0x1f14402c8071009)))) (q (q (q (w 0x298e19d837c8f8b 0x25dc532c6210559 0x29a646a877294cf 0xdf2535c24b1489) (w 0x235438c4a6d8ef2 0x17c4367880a94df 0xb415446cf8ec2 0x29ce011806694e3)) (q (w 0x1dda53ac2090551 0x2fc1434777900e 0xa1e03a8212817f 0x10ba53bca330855) (w 0x294a53cc6c70f2e 0xb6c4644a7b85b6 0x29fe2db854a94fb 0x109a540c9b30569))) (q (q (w 0x1ac40034a83893e 0x1e5c21446b18d66 0x236c39b46b38d8e 0x1c76403871c8d8f) (w 0x25063d489410d2d 0x1132542c9f30f7d 0x40c1ca4a878da2 0x2a2e26686929513)) (q (w 0x2a3606284970879 0x712547c34f0a99 0x1441b94a9182b2 0x2a5607f811c9527) (w 0x19da54bc0750141 0x9740504a998c1e 0x2a761a784429537 0x18a254fc4db10d9)))))) (q (q (q (q (q (w 0x30a550c4190506 0x2a960688aa381fe 0xdca553c4190506 0x196433c4aa988aa) (w 0x1412555c5930cf3 0x20e438b49319262 0x18223a1c743155b 0x40c08e4aaf8d42)) (q (w 0x1ce639c82929563 0x1182559c5950ce5 0xbe43144ab5882a 0x246c3db42fb85f6) (w 0xbc418f47b7871a 0xc7e124833085e3 0x17aa48dc8331565 0x233255bc69712c2))) (q (q (w 0xb6c3274ab989b6 0x4ec1ec8a889577 0x110a479c8f3027e 0xf3428d4abd8666) (w 0xcec518867c957f 0x2b0620a843e9463 0x14ea561c8390fa9 0x2b1e14b8ac58c22)) (q (w 0x17aa564c46b0ca5 0x80c1534acb937a 0x2b36103868d0c42 0x20f2567c5c50d2d) (w 0x11bc3284ad1903a 0x2b56353864e95a7 0x15c256bc62b0afa 0x2b6631585790a56)))) (q (q (q (w 0x1f62519ca33070d 0x2b7633a8adb938e 0x13a422e4adf8a7e 0x9ec5388a7a95c3) (w 0x106c272845c94e3 0x3bc20e846295c7 0xcec2154ae58c6a 0x2ba62e2855e95cf)) (q (w 0x2bae2af89270899 0xb4a576c82d0fc5 0x1772577c04f00a2 0x82c0914af187ae) (w 0x17342e7896495e7 0x237646e838295eb 0x200a57bc52b0ad9 0x1ffc2f74af9903a))) (q (q (w 0x2bf646b85ea95f7 0x18443e487e90ab9 0x17142ac47a98f52 0x2bfe2e285ea8fd3) (w 0x2a1a580c60d0ab1 0x19ea3d4c44d0f52 0xd042cf842d13ba 0x1f6640e87d8885b)) (q (w 0x1a32581c9910a71 0x2b443f24b058b26 0x20de48a883695a3 0x1e5a3f3c8070fcd) (w 0x286c215479795da 0xffc2748520922b 0x2c1e262852295db 0x19d23f0caad0fc1))))) (q (q (q (q (w 0xd5c2ba4aad8b2a 0x60c585c5c31613 0xcec2ca8ade961b 0x14fc56d867a95bf) (w 0x118c2b182d28cf7 0x1f6e40387da95b7 0x2c3e31585790ca5 0x17c43bacaf90ee9)) (q (w 0x2c4602e83f9070e 0xaa2589c0890469 0x125c062868f0c42 0x14fa58ac4270856) (w 0xaa40a88621160a 0x6b41674b05855e 0x19dc4e3881a962f 0x2c6632c89c78c72))) (q (q (w 0x18e422588db102d 0x2c76263868e9637 0x233258fc10105f9 0x11a455a4b21921e) (w 0x2c8e199853c956b 0x2c960108023055d 0x10a2593c1010239 0x1a324d5c6391356)) (q (w 0x171444c4b298b52 0xd744534b2b9136 0x14f456187a0914f 0x149c1ae833b089a) (w 0x261611189848f43 0x17c2561c0470ae1 0xa9a232c67308ca 0xfe41c34b2d8c4a)))) (q (q (q (w 0x2cc631282aa965f 0x11921d6c3ad000d 0x1741c344658cb2 0x2cd60d882d29667) (w 0xaaa59bc089027d 0x8b41674b3982f2 0x232411482d29677 0x19940f98b3d84f6)) (q (w 0x149c2ad4b3f8c2a 0x2d0e31988c89683 0x206a53aca750555 0x29dc1c1481b95f2) (w 0x92c124884e95f3 0x2d1e1798628968b 0x4fa3b0c7630ec1 0x1d8e19182cd0456))) (q (q (w 0x48a5a4c3f90be1 0x149c2ae4b4b8052 0x195c3484b4d86ba 0x98a5a8c593169f) (w 0x2cf44dc4b538406 0x17141ae8aea9373 0x114024809a95d7 0x2d5e568869c96ab)) (q (w 0x21123f2c81d0fc9 0x12fc21e4b5987f2 0x2d76295856a96b7 0x23325afc65915bd) (w 0x150434549d193a2 0x2d8e30e854e96c3 0xcec45b4b658d16 0xa4105817c96cf))))))) (q (q (q (q (q (q (w 0x236601588d896d3 0x115253ec62f14f9 0xbe405f44558c5a 0xbe63178aba817f) (w 0x29c255dc62d1591 0xc645664a7185b6 0x29463198a509593 0x10b2479c14b11e5)) (q (w 0x13841e3442d894a 0x2b361268b10878f 0x1a35fc6bf000d 0x1af400346b58d6a) (w 0x2ce36d80b2800f 0x7aa35ec72303d5 0x1ca40f546db8e4a 0x1c8e398821e83d7))) (q (q (w 0x9e210fc72f043d 0x1d3c17642798e6a 0xbb63a882ec8e4b 0xe32394c77d0719) (w 0x1e0c1c6472f8efe 0x1cd63c2838c8e63 0xe921c6c7870719 0x1e2c1e543a58f12)) (q (w 0xf2e3c683ca8e9f 0x14a2241c7ad0905 0x1f4c29447518f9e 0x1dfe3e885288efb) (w 0x184a294c7cd0a51 0x20443094783901e 0x184e40986128f0b 0x1d3a392c8390e49)))) (q (q (q (w 0x20b4176474f9072 0x1e0e416878285db 0x1e12391c8070e45 0x1f240594785903a) (w 0xe963e483a48167 0x1af2373c8250dcd 0x209439446bd904a 0x14a641285288e53)) (q (w 0x1ad23c3c8270fdd 0x209c36d46b5904e 0x1cbe413872e8db7 0x1c1a36fc8150dbd) (w 0x20543884707902a 0x1d9640a87648e23 0x9e23b4c8150ed1 0x20543a84279902a))) (q (q (w 0x1c263fc87088ea3 0x1a3b5c7f90ed5 0x1fe40f540078ff2 0x1cc63fc873083d7) (w 0x1b8a36bc7bd0dad 0x1ef437a46e38f7a 0x1c063de87008deb 0x1eca3b6c7bd0ed9)) (q (w 0x1ef43dd47898f7a 0x1afe3de86be8f17 0x1c3239ac7bd0e69 0x1d5437b470d8eaa) (w 0x1c563aa87148def 0x1c0a372c7550dc9 0x294416647038eaa 0x1e361c888ea8eab))))) (q (q (q (q (w 0x2b1a362c5870d89 0x244419847ad82b2 0x5644ba82928f67 0x9c41378a248f77) (w 0xa6414a81570f7b 0x29d4011817c8f93 0x23543dd47cd8556 0x2b1414947bb930e)) (q (w 0x20bc3a087d90f9f 0x5642ca8675106a 0x1f4e31985708fa3 0x1c8415b47ef834e) (w 0x16f4107868e8ff3 0x110c1d8861f100f 0x203e25f88f9087a 0x9b431d89710529))) (q (q (w 0x18f44d4832a9023 0x93c2ca8b489027 0x20761278950902b 0x3a412c16d0555) (w 0x1a2a413c9b1034a 0x23c42254807900e 0x18e440d85f0905b 0x1f6c29d481b87f2)) (q (w 0x1f44149860d0e7a 0x110241cc59502b2 0x183c41c48eb8666 0x2d5416947d18fa2) (w 0x1a6241cc63501ee 0x195c2ba89118b86 0xb415349718c3a 0x2b165b4812294a3)))) (q (q (q (w 0x16f2563c3f5070d 0x24ac2154b11841a 0x1a3c10389789693 0x1b343ce49798d26) (w 0x18b423586508d9b 0x6240c78a248f3b 0x2dae2e185ea944b 0xaa4016820d02f9)) (q (w 0x1a4c3478621054e 0x2dbe26b89ae96db 0xfa61f483f10719 0x118a1f8c6210d21) (w 0x6345a04b718c3e 0x1af43a9830e96e7 0x1d4e1258330861f 0x198c277841b04c9))) (q (q (w 0x107407680c284cb 0x2dd606780ff04fe 0x2dde39a87f10b4d 0x207a5bcc275056d) (w 0x190e3218b7b8e3a 0x14025bec499084d 0x26925bfc49909ae 0x89c5a94b81892e)) (q (w 0x2e16332868e9707 0x12b25c3c20302f9 0x276a256c7290f5e 0x15724edc4610cae) (w 0x36421e4b89831a 0x1fa25c6c4cd1717 0x183c15a47e98a4e 0x21c03a809a971f)))))) (q (q (q (q (q (w 0x23be47f88ee9723 0x2ab25c9c5950a71 0xac1a94b958cb2 0x36409184410766) (w 0x2e6632e8676972f 0x2da41568627172d 0x23845254b9b8246 0x2e7e2ca8a4a973b)) (q (w 0x1a725d0c2190d31 0x9ec1724ba38432 0x16925d2c2af055a 0x7ec5d3c7290fda) (w 0x85c5c78ba09753 0x2eb600d853e9757 0x2c4a3c7c7290f1d 0x18442ae4b138646))) (q (q (w 0x2ec60fc867c975f 0x2e625d9c341127d 0xfc2ae4b998606 0x86410b8b40976b) (w 0xf0c1e48558976f 0x2ed601e8bb49773 0x2eb25ddc5270a71 0xe8c29f4bad82b6)) (q (w 0xe8c5d44bbd873e 0x2efe330869a9753 0x2ed25e0c3a30a71 0x10542204bc38a4e) (w 0x2f1e2c9868a978b 0x137428183c10d2d 0x19b4299880c9793 0x2f3652f86749797)))) (q (q (q (w 0x3a5e7c3e50709 0x1bcc07d4bd18062 0x2f5600c81c497a7 0x71a5d8c1fb1761) (w 0x2dec0e446438c86 0x6c416b4bd78c82 0x105406c844097b3 0x2b165628ba497b7)) (q (w 0x117a5eec0f505ad 0xe6449f4bdf89a6 0x2f7e1ab8bde97c3 0x1a625f1c4dd0d35) (w 0x1f9c40f4be58cc2 0xdac1f04be78c7e 0x13c404584030baa 0x2fae1cc842697d3))) (q (q (w 0x2fb639a87f10b45 0x1ff42e94bef8402 0x2fce181832a97e3 0x2fd611c82410e55) (w 0x2fde2eb81ad0ad9 0x71a5fcc0d91735 0xcaa4f3c32f13ce 0x2efc4b24925924a)) (q (w 0x2ff6332869097f7 0x71a477c8df11dd 0xcfc1c14bff8fc2 0x29be53781c49803) (w 0x117a601c5c30d2d 0x301e06f8c0586ae 0x15c42b5822d03e5 0x1a3c2d8861d0cca))))) (q (q (q (q (w 0x1bc0504c098d26 0x10fc1d783529817 0x52404e4c0d887a 0x1a32607c08b0806) (w 0x175c2b94c118cca 0xc2c2d0867a9827 0x61c0e3467b82aa 0x10fc1d78394982b)) (q (w 0x116c1954c17887a 0x137426b873488b7 0x137426b87809833 0x2a0647f8a809837) (w 0x307620a846b0879 0x262a60fc8430d39 0x1572610c6a10636 0x2ffe293818d17fe))) (q (q (w 0x1032611c18305a5 0xfcc2824c25879a 0x119c311857087e7 0x30a6250893e984f) (w 0xada615c2570141 0x19ca616c75711be 0x24641984c2f8cb6 0x15ac11681b29233)) (q (w 0xc6c1564c318ae2 0x30d6496842e9867 0x30de280892d0851 0x3a528ca510551) (w 0x1dc0914c39883a 0x95c04480a09877 0x2c5e1918b16987b 0x30fe06c8a610551)))) (q (q (q (w 0x234a620c0870135 0xf0c2814c438942 0x14e2622c3e506fa 0xd4a623c3370b3e) (w 0xda41be4c498762 0x31360c882b49897 0x313e1e083bd0ab1 0xb3a122c2450f65)) (q (w 0x7fc0b04c51833e 0x3156184867498a7 0x39262bc92f1041 0x140a62cc0070dda) (w 0x38c0cc4c5b87ee 0x171432c890498bb 0x4e41178090920b 0x2461c984e70276))) (q (q (w 0x2b2a117c6a30ca1 0x1a2a565c5950cb2 0x164c40d4c5f8d4a 0x10843144c61849e) (w 0x319625f844298c7 0x1a72633c5a90d15 0x18cc59a4c699082 0x31ae40285ee966b)) (q (w 0x2b0a636c3cd06e5 0xd7450c4ac3808a 0x31be46d844a9433 0x31ce2808c718f7e) (w 0xb3263ac5930a71 0x1a2441d4c778356 0x15a40da46898cb2 0x1bba63cc051045a))))))))) (q (q (q (q (q (q (q (q (w 0x1a8432846ef87ea 0x11841ea837498f7 0x18b420e8c7d88c6 0x17bc3e2850498ff) (w 0x320e1ab856a9903 0x32161558a7502f9 0x2592643c5b70d21 0x1a6c1e285cb0cc2)) (q (w 0x236c47f84490d3a 0x16b40ba854a9913 0x15ac039856c9917 0x17145138c68991b) (w 0x245c4eb4c699186 0x14ac2a54c8f9186 0x324e2c1864e9923 0x32562bc852b0a91))) (q (q (w 0x325e04482210135 0x3a59dc2311675 0x326e0758c9981e2 0x2b6264ec41508c5) (w 0x1a846494c9f8362 0x328e0c182cc9943 0x3232083c1070a01 0x329631585790a56)) (q (w 0x329e31585790c9d 0x2e9a654c5c90d2d 0xf1c3a74cab83fe 0x236c2e48359078f) (w 0x32b649385588e9f 0x242c6504caf889e 0x149c5c94cb18b52 0x25864b085e89727)))) (q (q (q (w 0x149c659c33b1325 0x25ce2348972996b 0x6d265bc8db0899 0x1dc41c24cb98442) (w 0x32f625f86929977 0x10aa65fcad10d31 0xc5c52c4cc19606 0x330e06a8b3894b3)) (q (w 0x117a662c0f71939 0x2bbc23680f709d6 0x14ea663c62f04f6 0x4c408d4cc98a4e) (w 0x243c34c41298252 0x11ec21441318cb2 0x33362e189489997 0x205a667c947084d))) (q (q (w 0xadc668c63d11be 0x3356295862899a7 0x1f4266bc26d0529 0xbc21e47d18612) (w 0x9fc5e84cd98876 0x336e22082af0552 0x1a62478c4db11e1 0x32923ebc3290fae)) (q (w 0x263414a4cdd8b86 0x3386119813e99bf 0x147a671c14f0a35 0x2afa672c6a50816) (w 0x19644064abf89d2 0x33a6318846299cf 0x1102675c20d02f5 0x2f9c2ac4ced8a8e))))) (q (q (q (q (w 0x1fe63fc87aa99df 0x1482678c7410529 0x1d043ef45218802 0x11841ea846299e7) (w 0x18b4235846099eb 0x203439b829499ef 0x24f6236893c99f3 0x2d6a67dc62b0c99)) (q (w 0xebc21f4cfd88de 0x30b41954cff887a 0x3406124832e985b 0x1932681c26d0f05) (w 0x33ea682c62b0afa 0x13c2304d078af2 0x131428e4d0988ba 0x10542358d089a17))) (q (q (w 0xf6c2ee4d0d8c5a 0x343e2b8856b035e 0x1932688c0f308cd 0x344e316846d0d4e) (w 0x118a68ac5a90a95 0x235c2f44d17809a 0x147268cc53911af 0xa842a54d1b8296)) (q (w 0x18642a0864c9a3b 0xd4a68fc8f918ca 0x1faa690c5a90b5e 0x6345034d238e9a) (w 0x334e3078cd2940f 0x10f2692c36d08cd 0xab2693c4910912 0x34220ebc2a903ae)))) (q (q (q (w 0x4c2694c6150c3e 0x106421e4d2b8b8a 0x30462d48c109a5b 0x1532697c2110b7d) (w 0x337c2154d318a56 0x10ec30f868a99bf 0x1f1a699c3a70756 0xfe42f747c78616)) (q (w 0x83c2df4d35849e 0x34e625a84949a6f 0x1d6a69dc5810ca5 0x92c2f74d3d942e) (w 0x307e3908c1e9a7f 0xd44343802f055d 0x2aec2a6854b1452 0x1a726a0c2df02de))) (q (q (w 0x136c461491f923e 0x102403b80a49a87 0x351e18d89629a8b 0x15426a4c4cd0875) (w 0x17643014d4b82a2 0x353e1ba845c9a9b 0x11826a8c4a1199d 0x33ac2a44d538836)) (q (w 0x69c0f04ceb8a9a 0x355e2c985f09aab 0x1a944b14d598d22 0x357631a82d69ab7) (w 0x357e29c8497178d 0x193a6b0c28f0f05 0x1441ba4d638d42 0x359e25f843a9acb)))))) (q (q (q (q (q (w 0xca26b4c1a705a5 0x9ac14a4d6b846e 0x15f46b14d6d85a2 0x35c624b86909adf) (w 0x5ea6b9c7110339 0xb641544d758416 0xb640b78a2c9aef 0x35ee21c854c9af3)) (q (w 0x117c23083711871 0x21c4a64c398c62 0x13e450f494d86e2 0x35f632c89c313a6) (w 0x180a6bfc2270bb9 0x1a4c0e585d704aa 0x68c12a81e29b03 0xd740de83829b07))) (q (q (w 0x11ec1c64d85969a 0x18cc5204d878746 0x3626237864c9483 0x8246c5c03102f5) (w 0x363e2a58d8d8a92 0x16a44b1868b0c3a 0x8740cb4d918d42 0x1fba6c9c5590aba)) (q (w 0x3241d64d958a56 0x34c2094d97818e 0x1ef414a4d998832 0x366e18686768f7b) (w 0x9b4138801d18b1 0x367621282950532 0x36522dcc5b90a9d 0x1042264d958af6)))) (q (q (q (w 0x205c39088db0572 0x112a6cfc0e31046 0x249c2274da189b6 0x27a6d1c35d169a) (w 0x2c62088c0a30222 0xcec29e4da5892e 0x36a606d88249b4f 0x266a4b3c0f712cd)) (q (w 0x6b457b499b85b2 0x36ae2c9853a95ef 0xaaa6d6ccd10569 0x1b442254daf8c4e) (w 0x36c60ba8a7e8da3 0x25326d9c2ff0d21 0xf7c2ee494d80c2 0x36de1d0837c9b6b))) (q (q (w 0xd425abcb570ab5 0x36ee0128db98762 0x1a5a4f2c0c513c9 0x19d26dec65909b6) (w 0x2dec0e24dbf8b46 0x37061fb850496f7 0xdca609c1a31825 0x37162b68dc387ae)) (q (w 0xb743294dc78fde 0xbfc4d24dc98c5e 0xedc10885bc934b 0x373626d84fe9b97) (w 0x373e17f84cd0d1d 0x11026e8c4351929 0x31455e4dd38c3e 0x37563f08b4c957b))))) (q (q (q (q (w 0x1e0a6ebc3cf0a45 0xef44f84dd98cbe 0x2bde3198af69bb7 0x37761d1839b0be1) (w 0x2e0258fc281163d 0x334451d4b8185fe 0x377e018835099a3 0x1a4c2a58549099e)) (q (w 0x182a6f0cb290c3a 0x2d6a6f1c5af080a 0x2b3a6f2c41508d2 0xedc6974de795a2) (w 0x33de20a8cf69a5f 0x2c5a646c62b1919 0xea46994b178c66 0x24f6316893c9a67))) (q (q (w 0x33126f4c62b19a9 0x1a846584cc58c6a 0x259e31a89669963 0x360a4a6c0f31299) (w 0x15fc6094d838afe 0x1e3625b878c9827 0x31fa6f5c4a51765 0x18544b84c7f801a)) (q (w 0x2b6e3198ada92e3 0x35023a7c4e10e9d 0x15fc6c04d418b0e 0x1a4004806a9b03) (w 0x99c0f6826880d3 0x15bc30b857280d7 0x9a61cd8be084cf 0x2faa2b7c5831b21)))) (q (q (q (w 0xf9c3a74573894a 0x2f8616d8cc68e9f 0xe325f5c1591289 0x262663c499093e) (w 0x131c6a34d918a4e 0x299c30f8cec9a8f 0xc6c266868f0d26 0xc46244ded81b2)) (q (w 0x299c349861f0882 0x133406c831b12ee 0x37c66b0842a9bdf 0x1eec4eb8b810e8d) (w 0x18fc40c892b11aa 0x372e6e581229703 0x1c8451d4df38d26 0x14f26fbc18d1beb))) (q (q (w 0x7146fb87df06f2 0x37e6293818d0aba 0x3846fdc9fd0895 0x38c4fe844c9bfb) (w 0x37fe36e86b106be 0x20ec3c1828d0195 0x11241ae877d0d36 0x37fc07183ad13fa)) (q (w 0xcf419d8dfd1bf6 0x20a43ca86770852 0x277c3ca4dfb93be 0xa5a4efcdfb084e) (w 0x28cc2134dfb82be 0x18bc16e864e9467 0x26364c682989bfb 0x37fe5b4814b0245))))))) (q (q (q (q (q (q (w 0x25da700c5d51919 0x3782701c6630976 0x18a26f0c6a10b52 0x1e5c5a64e058a5a) (w 0x38266c2853c9c0f 0x1e6c4d687770fb6 0x382e29389d70f2a 0xe12706c3b10d25)) (q (w 0xb6c4b44e0f87c6 0x38461d78dde92d3 0x32c42a48e138a96 0x365c6634e158b52) (w 0x38664eb842b1c2f 0x14f270dc5891bf9 0x147270ec29719e6 0x28dc2ad4e1f88e6))) (q (q (w 0xd4a710c219146f 0x1562711c0310a8a 0x3896293855986ba 0x1a4a517ca2f102d) (w 0x65a713c5b10632 0x315c28241978072 0xd742264c578c72 0x38413a82b89c53)) (q (w 0x129452784269c57 0x32a716c8e11256 0x592717c6b10dba 0xfdc4274e3183ee) (w 0x170c11a484f87ea 0x9b41848d7c9c67 0x375e6eb851c9afb 0x38d607080e31c5d)))) (q (q (q (w 0x1a4271bc6710851 0x131428f4e39898e 0x8742f74e3b880a 0x11a46b34e3d842e) (w 0x17bc0fd8b769c7f 0x9ec6bb4e418bd2 0x390e18586769aef 0xadc15a803d01cd)) (q (w 0x197c26f86969c8b 0x39260a681389c8f 0x2592669ccd30d31 0x2082725c4df09c2) (w 0xca2536c63d14da 0xe52726c8350ec2 0x1102727c4070802 0xe6c2804e518c46))) (q (q (w 0x1a843264e538a06 0xf8c3054e558c5a 0x39661f289649caf 0x31ea72dc5871b91) (w 0x11ac42d4e5d8c5a 0x161c4584e5f90ca 0x18ac4454e618b02 0x39966e486531cc7)) (q (w 0x662733c6a11c35 0x1fda734c6bf0e26 0xf141af85d30d72 0x2162735c8c313e2) (w 0x22e2736c6371cbe 0x229e2c48581114e 0x15b2737c8e705a5 0x39c629581a70af6))))) (q (q (q (q (w 0x1812739cd970719 0x1afc3854e758bbe 0x11b41174e7782c6 0x39ee1fa89ba9cf3) (w 0x288a73ec3f50bdd 0xd04054803f077a 0x112422584ff0036 0x28344978429084e)) (q (w 0x20ec41e88411256 0xd641be4e7f89b6 0x3bc2304e8187ca 0x3832741c41d0c6a) (w 0x56414b4e0d875e 0x3642743c26d1d0b 0x8c0ee4e898fb6 0x18843454e8b83c6))) (q (q (w 0x2d665ac88629d1b 0x3a3e108820f0245 0x129a748ca5504cd 0x117a253c7290f5e) (w 0x39da749cc3906ea 0x39de14982950032 0x172434b83bf0bd1 0x207c402881711fe)) (q (w 0x3a5e148853e9d2b 0xd7c0c985cf0abd 0xe343c08d970ea2 0xd64224419392ca) (w 0x365c3be4e9989c2 0x294a74dc35d06be 0xdc42b84e9d85b2 0x38ba74fc6310352)))) (q (q (q (w 0x13543c04ea18152 0x8642e94ea389b2 0x3a9e19a8a229d4b 0x31ea6b4c6331ad1) (w 0xb646d44c7b8c5e 0x310e0ac8c429b53 0x39c2584c1831611 0x11c1b94ea98c66)) (q (w 0x34461b88d109d57 0xad2756c3730ae9 0x136c4ef4eaf8aaa 0x63451d4eb18cb2) (w 0x3ad62e28e7c9d67 0x157a75bc65911d1 0x16744b24c05980a 0x3aee30885589d73))) (q (q (w 0xd4275ec47b12c9 0x362c2a44ebf805e 0x3842254d8b8a96 0x3b0e02681b29d83) (w 0xbd2762c40b0c01 0x113a763c04f0096 0x1132764c4db11e2 0x6f415a4ecb98b2)) (q (w 0x3b3e260851e9d9b 0x208c40b87211501 0xdca768c63d1503 0x105471f4ed388da) (w 0x12fc20a8cd89c7f 0x3b5e4d884609dab 0x3b6638781fd0db5 0x3b6e474860d0ab1)))))) (q (q (q (q (q (w 0x74e15481d30559 0x14ea76ec4470575 0x1cb276fc1fd0402 0x230a770c301060e) (w 0x24d41944ee391b6 0x17346cb8d86926b 0xa5433a89cd032a 0x238451d86990d36)) (q (w 0x1d6446f88ff130e 0x196413683290eae 0x9c45124ee58612 0x2ebc15a4a2584de) (w 0x208c390818d175f 0x3642773c817135a 0x55c0e44ee98676 0xd9c071844c9dd7))) (q (q (w 0x196c24e86729ddb 0x1c844d68bae9ddf 0x3d44d884669de3 0x3bd630d82a69de7) (w 0x190440b88db1c51 0x3be60638c589def 0x3b9c54087211db9 0x345a76ec18d1046)) (q (w 0xa441984d1780a2 0x29143f08b409df7 0x3bfe0c68d7c9dfb 0xa5415b80a91ced) (w 0x2ab40ca826d1d66 0x19641848a3b0f8e 0x238442187410e42 0x2bd2780ceb71076)))) (q (q (q (w 0x54414c4f038936 0x16541fa89049e0b 0x3c2617f8b5e9e0f 0x230a785c35d0fd1) (w 0x36f4786c83d141a 0xfd46e64f0f89b6 0x1f9c41f88e89b9b 0x29a41be4f118cb2)) (q (w 0x1dd473e4a698a72 0x16642cb89649e27 0x3c5e4ee89d69e2b 0x28445674f198ce6) (w 0x3c6e78887e89423 0x284278ec7e50ab1 0x5641494f1f86ba 0x3c8e7268aac9e43))) (q (q (w 0x3c9675b894f0651 0xa4a025c04b06e9 0x173434b4f2784de 0x12742134f2989ba) (w 0x137c2244f2b8676 0x1af43f64f2d86ba 0x3cc635f8bf49e5f 0x3cce0aa82410391)) (q (w 0x2a923c7c78f07f9 0x2a9620c828301d6 0x3cd60ad83450a79 0x3cde26f84e10f01) (w 0x110279cc5e30261 0x17242f74f3b8982 0x62c35c4f3d877e 0x92c4154f3f8e4e))))) (q (q (q (q (w 0x3d0612585f09057 0x19ca7a1c24b0651 0x19d27a2c65b08f6 0xdca7a3c65d060a) (w 0x19645674f49809e 0x3d36099809a9e97 0xc2c7a7c2470651 0x17bc0fd85e89ea3)) (q (w 0x1cc43d884aa9ea7 0x1c927aac4e10e63 0xcdc1be40fb81f6 0x3d5e24f85048e4b) (w 0xdf27acc6db0e1d 0x6627adc3bf0786 0x2c044744f599eb2 0xeb27afc5c51ebb))) (q (q (w 0x16844b24f61867a 0x3d9600583509ec7 0xe327b3c2490651 0x35c54e4f69878a) (w 0x3dae5bf8ba6953b 0xe122adc60d0ab5 0x128c1f94f6d80ba 0x3dbe07186b887e7)) (q (w 0xca451d81bb0525 0x3dc63b087210e82 0x3dce72280070dd9 0x10ba7bac02506a1) (w 0x8042f84f77867a 0x3dee19d893e9ef3 0x3402551c2831545 0x128458c4d01828a)))) (q (q (q (w 0x3dfe24b85049efb 0x1caa7c0c0c90d71 0xfc7504f8382aa 0x236c58d84491f0b) (w 0x7227c3c63f102e 0xeb27c4c01302b6 0x11ec2134f8b81c6 0xd045e084269f1b)) (q (w 0x3e3e1e289369783 0x12aa7c8c4e10892 0xf0c7c7438b8716 0x3e4e4958ae69f1f) (w 0x2f927cac63f1032 0x3e662708f979d4a 0x3e5c3934f9b8e4e 0x92c7cc47f78fee))) (q (q (w 0x131c5624f9797ea 0x13140914f9d8636 0xeb4795838c9f3f 0x3e8e2d086749f43) (w 0x109a7d2c35f1f41 0x197c4064fa78682 0x72410b819c9f53 0x1040e24fab838a)) (q (w 0x3ebe3d784aa9f5b 0x36fa6a3c6a51a8d 0x25943f68dbf8cba 0x19d27d8c49d0e52) (w 0xd747d54fb38cba 0x3ede77188169f6b 0x5940e381e70339 0x18fa0b2cfab1c62)))))))) (q (q (q (q (q (q (q (w 0x3ec47d74fb79f6e 0xc0c6df4faf8e52 0x1c3c38581649b7f 0xe327dcc6b50d7e) (w 0xf0c26f8fbb866a 0x18fc40b88db089a 0x71471881c69f7b 0x3efe12785f09c63)) (q (w 0x138432c8e2d0719 0x57414c4fc189be 0x11f47b44fc3860e 0x3e8a7b4c69b0d3a) (w 0x1c440b24fa38616 0x3f1639487810e0a 0x3f1e40682b31c61 0x1df4382871502c9))) (q (q (w 0x11f47e245298a52 0x3ee40588529101a 0x1c2c23e8fc68a53 0xc0c7d74fc58efa) (w 0x3eca7d7c49d12ca 0x36fc36d4fc78606 0x3eac38787878f0e 0x9041258faf06c6)) (q (w 0x740e481c5042e 0x288a6dfc39f002e 0x14a27e4c33d06b2 0x1c6c40b833d06b2) (w 0xfc1cf863f1046 0x236c2248fb706f2 0x14a658d863f102e 0x3f241d686bf1f89)))) (q (q (q (w 0x3841ae8379067a 0x1c6c294839f007e 0x205c46d84491046 0x10a42158b1b0c7e) (w 0x3e5431f88191256 0x3da61d68f688a53 0x3e561b1818912c9 0x20326b9cd730e4d)) (q (w 0x6c42b842eb85d6 0x2f560098bd49f8b 0x3f2e00980190391 0x92c1208a391d49) (w 0xf1410e8f871f96 0x1c6c76e869d1502 0x2efc46d84491046 0x28e631f881711fe))) (q (q (w 0x3f2c5fa86c101c9 0x28e4750803f0152 0x208c38d8529177e 0x236c224803f11fe) (w 0x14a658d863f102e 0xef61de83c50bd1 0x28e60a983070531 0x3be220fc01d083d)) (q (w 0x107c7b44ef98192 0xca220fc42b073e 0x1c9c5fa8f69860e 0xe327c3c6b90d7e) (w 0x1a6c1e28fcd8cbe 0x7ec0e44fcf8d3a 0x197c1e287309fa3 0x3f227e9c69b0d3a))))) (q (q (q (q (w 0xfc47f80e1135e 0x2c6c40b88db0892 0x24ac214842b073e 0x3ea24d7c63f1032) (w 0xcec19a8fc91d36 0x6147c34fa9818e 0x1c843b08bbf1476 0x236c224803f1046)) (q (w 0x18fc40b88ff1636 0x3e1e29480c70192 0x3ee600d833b1f71 0x1eb414c82010b49) (w 0x172c34e4fd582b2 0x3ed61bc8fb49faf 0x23925c0c33b1701 0x3f660ac826d02a6))) (q (q (w 0x3e861d68fa10ef9 0xe7c46d8fd30891 0x206449584290856 0x2c8431f881711fe) (w 0xa5c138841e9fb7 0xfc77c8fda883f 0x205c58d88db0892 0x3e1c4d74fdb8c7e)) (q (w 0x14a7c3c5291fb6 0x87434e4fdb810e 0x25941bc8ba3038e 0xd645df849f0932) (w 0x1124411871b02a6 0x24ac214842b11b6 0x18e440b88ff1032 0x208c3a08429083e)))) (q (q (q (w 0xfc47f88191256 0x18e440b88db0892 0x112401f8ef91636 0x2c6c31c881711b6) (w 0x174c24f8dcc883f 0x1a747e78185078a 0x365c3fe8eb31476 0x1c84294841f135e)) (q (w 0x23fc410892f1046 0x205c46d8449007e 0x107e7c38b1b0c72 0x12ac3d783590e51) (w 0x1cd43bf4529873e 0x20344d7c35906ba 0x3e1e1cf85290cde 0x1e027eec3a30b4d))) (q (q (w 0x3c9a7efc4a5093a 0xde47dc4f27860a 0xe241c54fb986ba 0xe3438a819c8717) (w 0x25727f0c35906ba 0x2027f1c0c902ae 0xf8c7b64fe58012 0xbfc7828b649edb)) (q (w 0x3f225b2c5a912c6 0xe2a782c33506be 0x2e9c3f884d90f12 0x332c51c8bbd0b4a) (w 0x3f260ac84290f5a 0x7127d6c03b1f59 0x3eb4226803d006e 0x10ac1cf87309f5b)))))) (q (q (q (q (q (w 0x3d9c1fe4fe78852 0x1647d683850522 0x1cbc6cb87911e0a 0x51a7b3c0c7071a) (w 0xa44194832b0492 0x3d9e19a8f669fd3 0x2174352814b1c3d 0x18dc7b38427092e)) (q (w 0x1c6c26984450846 0x20843bc881711b6 0x136c26f84e11fce 0x1d8440c892b083e) (w 0x3fae431863f1046 0x70c11c82411f35 0x15dc2b88fe90306 0x1be43fe852b0c66))) (q (q (w 0x1ac41d686b9117a 0xdf402c835706ba 0xe6c46084db070e 0x22447b384270e62) (w 0x3240638feb116e 0x208c38d87611fce 0x23fc46d88191256 0x18fc4108779102e)) (q (w 0x107c27084df09b6 0xe345de8fa69ecf 0x3eb406480c7075a 0x13847b381591f92) (w 0x1d0438d841f09be 0x206446a892b1046 0x3d9e31f881711b6 0x2ddc2f884f70e61)))) (q (q (q (w 0x10ac6658a39073e 0x3e6e1258f3d0852 0x1cc27d3c3a10be1 0xa46ba4ddd9bba) (w 0x3cf423d8ddc9aeb 0xfa47d3838c9bbb 0x17c41d08b769f4f 0x54c14887b309f6)) (q (w 0x1c6c7d38d971f5a 0x92c79e881711b6 0x24ac40f88051f36 0x18fc41187411032) (w 0xa447d64fa789aa 0x331c27c8d970f66 0x236c38d8fa7084e 0x3e6c1258f3d102e))) (q (q (w 0x2064495881f100a 0x3e9e31f88230e82 0x17c41d08f6916ed 0x3eb27b4c24b1e7a) (w 0xe343818d971fd2 0x109c26f8f690732 0x3cf47cd8fa71bba 0x1c6c3b0841f0496)) (q (w 0x206449588230e82 0x207c402881711b6 0xa527b3cf670c7e 0x9c41d64db39b66) (w 0x1eb414b83451b0e 0x3da60ac84290856 0x9c4765c3c31d95 0x10ac14b8f69068a))))) (q (q (q (q (w 0x3a8c2554f6982b2 0xcec2138bbd08f6 0x31c6cb86b90f6a 0x5647d68f690192) (w 0x1d0438d841f1ece 0x206446a892b1046 0x3d9e31f881711b6 0x1ebc22680e10d61)) (q (w 0x136c1cf84ab0a52 0x24ac214842b1996 0x1d047f188db1032 0x9b46cf88171046) (w 0x13847dd4f9b8c7e 0xdf27d3cd9709be 0x12ac1cd82b7088e 0x1c847d3842708f6))) (q (q (w 0x20843bc88191256 0x107c7cd8d970f6a 0x18fc1368d9f1046 0x3d9e20f84db1ece) (w 0x1fb41c68f3d0b45 0x1f2435883ad0472 0x9c414c81571472 0x2fd460a47c9852a)) (q (w 0x305639a896500b2 0x71c3f682390d79 0x34fc01b803d0b46 0xf0c1df83c9089a) (w 0x9bc33a87c9182a 0xc2451c82950c1e 0x62457a855e8f93 0x30563c089650ea2)))) (q (q (q (w 0x1df42af81bd0709 0x20843bc8817135a 0xefc01b83849f37 0x12943e44fa7889a) (w 0x1d0438d84291996 0x205c46d88e11046 0x2064495881f100a 0x3ed422647c98c7e)) (q (w 0x3eb435a870f18b2 0x3ed606380c9051e 0x3eb435c8ecb1fbd 0x109c765c0c70192) (w 0x208c38d828f1f6a 0x2064495881711b6 0x3f027dac7c90c7e 0x18fc40c8fbb9b2e))) (q (q (w 0xa4458c4fc98f92 0x208c38d88db1f5a 0x18fc40b84251f92 0x3f2620f8f670f92) (w 0x3fa61e180e50899 0x365c003838d0dda 0xe0a376c0c70192 0x3ec27f5c35f00b2)) (q (w 0xca425282390496 0x63c1b38ae89f63 0x203433a87510b46 0x3f7c39a87f10cb2) (w 0x205c4d6881911c2 0x1384252847b0c7e 0x3b2c0a982910dda 0x3f24213847b094a))))))) (q (q (q (q (q (q (w 0x1c6c20f87c91f6a 0x3d9c40b88db1046 0x1f2631f88191256 0x3eb47b48ecb13ad) (w 0x1c6c20f87c902b2 0x235449588230e82 0x18fc40b88db1032 0xeb47cd47c99ece)) (q (w 0x305407083bf0792 0x19bc7c3880d089a 0x12842528153060a 0x10ac4ae8ccb052a) (w 0x24ac4d688db0852 0x208c3a08fe31032 0x18fc1368d9f102e 0x20647b3841f1f76))) (q (q (w 0x1f2431f826d1b3e 0x2ba60c28a3a8cdf 0xc1418686bf0e56 0x5644ae8293018e) (w 0x9b47f18d9f0cde 0x1c843a08f670f92 0x592337c63f1046 0x5962268e2906f2)) (q (w 0x21721bcc3ad0162 0x136c20f47c99c3e 0x107c6658f549d97 0x24ac214842b073e) (w 0x3e9a7aac63f1032 0xf42264f678786 0xd7c718c0591c62 0x47b387350e16)))) (q (q (q (w 0x107c26d8f549ecf 0x1c2c38981649eab 0x3ee422641658152 0x1cd40b2801b18b2) (w 0x59600d83351ece 0x92c0b28ddd084d 0x3e1e30e85489ed3 0x1de426f84e102c9)) (q (w 0x1c6c40b88db1042 0x21127cdc63f1046 0x53417f87b30492 0x218c70f8d5b0286) (w 0x1114211863710be 0x20644958427092e 0x3e9e269885d0c7e 0x3e9c42e86a510c5))) (q (q (w 0x208c38d8f691f36 0x205c46d88191256 0x207c40288210ef2 0x219c27084df0c7e) (w 0x136c7aa866f083e 0x15dc2a44f55883e 0x2de60708b789ed3 0x7400b8f970391)) (q (w 0x1cd41c687fb075a 0x3b745bc84e11ece 0x236c411871b0e42 0x20843bc881711fe) (w 0x3d865bc8f609f2f 0x10ac1cf8ccb1f2d 0x18fc40c892b0852 0x92c7e58e2e9f2f))))) (q (q (q (q (w 0x3e9e00983869f37 0xeb27dac5b702f5 0x2de47de82bb0316 0x38d431f88230e42) (w 0x90436d4fb98036 0x174c71787f51f96 0x9cc0c581851f36 0x3eee15b82bb19a6)) (q (w 0xc3c37f81470655 0x1d44406866103d6 0x90412482b30fee 0x647e581c50472) (w 0x38c7cd8e350026 0x13845bc8edd1f76 0x208c38d87210ec2 0x3e5c31f881711fe))) (q (q (w 0x7ae20f866f1eaa 0xdf2159c52b1ed1 0x1fde39886ff8736 0x32a7aac2731019) (w 0x38ba715ce2b17aa 0x9cc1754f698036 0x3e5e0548c5885d7 0x1ca438483c31c61)) (q (w 0x406586dd0dc2 0x339a002c8db000a 0x38bc22680ad135e 0x3fa2370c8db1f2e) (w 0x1c3c389872f0d82 0xc00980191f56 0x1b8600288db0dc2 0x38c384c35f0899)))) (q (q (q (w 0x38c61d68fc099cf 0x392c34c82431d49 0x203471782731f96 0x62c0c287fb16f2) (w 0x1b9471587350ea2 0x3f0432c84a51fbe 0x1c6c39088190cde 0x18fc40b88ff1046)) (q (w 0x3d52121c41f08f6 0x12844d5465d8cba 0x3d5607882cc9c57 0x19bc7e08f671ec1) (w 0x129440c841f09be 0x236c411871b0e42 0x18e44108779102e 0x1c6c33781649ec3))) (q (q (w 0x1de440b88db1046 0x107c26a84d91042 0x3da27cdcd510c7e 0x38d45bc82bb0316) (w 0x19bc6a8801b1f36 0x354631f88230e42 0x1e1e07287870dd1 0x1446d8ea11c51)) (q (w 0x1c6c32c8e2d0dc2 0x19bc26f88171046 0x1631f8819083e 0x8e4120824b1f5d) (w 0x59421380051f96 0x24ac411871b0cde 0x1de440b88db11c2 0x138426f8d511042)))))) (q (q (q (q (q (w 0x206432c8e2d083e 0x90c21340058c7e 0x13840028fb91dba 0x2064495866f083e) (w 0x92c3c340058c7e 0x72422682390482 0xc00e80171b7e 0x10ac7b38e2b11c2)) (q (w 0x20843bc8429094a 0x206449580051996 0x208c38d881711b6 0x59620f866f0c7e) (w 0x90e181830b1829 0x724370c05d028d 0x19d412081ff0f66 0x20344d782431f62))) (q (q (w 0x1c3438a870306f2 0x59427086591f82 0x1c6c3b0866f1ece 0x26b446d88e11046) (w 0x10ac4108779102e 0x1294715841f1996 0x206449580050852 0x3d8421541658c7e)) (q (w 0x18fc40c892b0852 0x7aa002c00502ca 0x1620f800509b6 0x5960e380370899) (w 0x7ae7ca8bb70385 0x1431c8f7b1031 0x32c056880c8487 0x3f0452586e50a62)))) (q (q (q (w 0x238421383450cb2 0x18e440c88171256 0x26ac002866f083e 0x70c10e813086f3) (w 0x3eaa3c3c6591742 0x4c00c8f350a4e 0x1caa4d7c0cb0002 0x1684406827703d6)) (q (w 0x149c4d6853b0cda 0x9de25089d683d7 0x1440c8bb79256 0x61c0b24c158c7e) (w 0x1ca435e8bf50786 0x32c71786dd0dc6 0x7ac5e5853882cb 0x1c444d741878a4e))) (q (q (w 0xcec00241eb8dbe 0x392c7cc83288787 0x1e1c2d085950ce2 0x138439a87fb0a7e) (w 0x1b844a8478788f6 0x25945fa821d038e 0x2f2c5e686990606 0x11340c3878702aa)) (q (w 0xf0c21580a9015a 0x24ac411871b0ec2 0x23fc46d88e111aa 0x1cd432c8c15102e) (w 0x11ec0028deb09c2 0x107c7e087030486 0x9e20c3c63f1032 0x14dc3c186750606))))) (q (q (q (q (w 0xd1435c8fad0a6a 0x1e040c381eb0856 0x90c23d84e10cb2 0x208c38d866f083e) (w 0x37ac47088d51256 0x205c46d80051032 0x38c420f41eb8c7e 0x18ec1a281871032)) (q (w 0x62c15d43c3800a 0x208c39083c301c6 0x1b6a1e1c1eb0c76 0x51c37d86f301f6) (w 0x3e2411c82490656 0x14f47d686111c5e 0x208c38d87610cde 0x128440b88db11aa))) (q (q (w 0x10ac0c3841f08f6 0x18ec40c892b0786 0x19c400285a10cda 0x9cc0b240fb86f2) (w 0x168407d80191796 0x37ac411871b0cde 0x107c23d881711b6 0xf0c2158379030e)) (q (w 0x7ac31d88191256 0xc2c0b240fb800a 0x3ec5e68bad0606 0x11ec0c383c30856) (w 0x1c6c337841f06f2 0x238446a892b1046 0x205c46d88191bd6 0x3e7207dc0050c76)))) (q (q (q (w 0x175c58941658296 0x219a0c3c1ad04ae 0x7440b241eb81f6 0x217429787310682) (w 0x24ac07d80050c6e 0x11ec765863f1032 0x6e420f84e10486 0x16337885503d6)) (q (w 0x214a07dc6bf1f05 0x9b46cf4165800a 0x7ae48b8e2883a3 0x16140b585ad0a95) (w 0x15e02b83848487 0xa4a1bcc3090cf9 0xb640b243c38c1e 0x14d62bd8d30883f))) (q (q (w 0xa4c73b81f70651 0xc04183872a8cdf 0xf0e1e186768cfb 0x16f2370c5270a79) (w 0x48c348807500ee 0x7cc03d800e8f0f 0x48c08e810101fe 0x26be127805e922f)) (q (w 0x14d260ac5950a7d 0x22404d4ccb82de 0x95412d81f29aa3 0x245e0e589169b3f) (w 0x1d46dfc10103e5 0x38ae0e58123023a 0x39da718c24f1bb9 0x5bc74e4ecb818e)))))))))) (q (q (q (q (q (w 0xc8c19081f29ec3 0x364e2938d929ecf 0x1a4274ec1671d39 0xfc77c4f699d1e) (w 0x8243494f838892 0x3e562dd86909f13 0x3e66183815d0525 0x35a27cdcd35028d)) (q (w 0x2c9c0f94f9d84f6 0x59c77a4b278396 0x3ec618d8d769f57 0x6627aac1a51ea9) (w 0x91c6ee4fb9843a 0x3f041a185d3084e 0x1cbc35a86db0ffa 0x1040cc870f0e2a))) (q (q (w 0xaec2ab821d04e6 0x334e2268cd3056e 0xcf421580130705 0x3a9e19e8ea69f77) (w 0x109a7dec39b0e61 0x3e9a3fbcea70fee 0xd0c2e9842b07da 0x1c5439786b50ffa)) (q (w 0x155c10e81990e1e 0x1a74540865f078a 0x24ac002869b01c2 0x20843bc88ff1032) (w 0x205c46d8449007e 0x20921a1cb1b0c72 0x3ac0b2800f04f6 0x215c20f885701e2)))) (q (q (q (w 0x14e400c8c528ffb 0x217c43085270a7a 0x3e74714886098a7 0x5943fe8857083e) (w 0x1ff631c881711b6 0x219a7e4c0eb001d 0x3f8e42b8fb19f62 0x364a7f4cea70855)) (q (w 0x1c5442f88611786 0x26b440c80051f82 0x35e42238639102e 0x107c3fe80df1f3a) (w 0x215c7d8816510ae 0x1466947fd82ca 0x23fc46d88191256 0x136c40f8805102e))) (q (q (w 0x1c845bc84e109be 0xca25e1c6391046 0x154c3388cd39d4a 0x217c629853f182a) (w 0x19d40fd832898a7 0x3a9632c8d938616 0x3ebe75b85cf1f5d 0x9ac10a8a610559)) (q (w 0x1dfc32e880d1c96 0x314c297816f1f5e 0x1400d8019084e 0x205c47f88d51256) (w 0x1c3409884db02ca 0x1c845bc8fc1075a 0x1cd43fd8bc301c6 0x138426f86591c5a))))) (q (w 0x206447087fd1d4a 0x3fa431c88230ec2 0x138426f88191256 0x18e4411872116f2) (w 0x1dfe3fe8bc301c6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66526292647977),(3,220453289377796),(37,126457663250575),(43,1477224662940393479),(52,11275468937),(53,131953274978448),(57,1121523314164293729),(72,68010157747887788702957702),(76,13134536697924198768681),(89,15827531609519291531283),(91,9335160511064878760114),(95,100067639189659),(125,250081419057316350360830394372),(131,549492487162134560),(136,7674638250120938897544),(148,1004423673317326988),(152,8389599342),(178,92367097618517),(195,1085494516071653521),(201,3991969519934771997850200885527156702614749205),(203,10846928735012546469897),(229,16980091054),(232,1697904891965906951),(233,6936791021115759992980),(234,6936791021115222950025),(235,8597029514596345782420),(245,187473645461526),(269,1396146124410445839),(271,15495760444266467606542),(279,9335174032859279851704),(289,1085493419445690537),(290,544968543280824337),(304,23689920544),(306,16980336855),(307,1071984270166769830),(308,229253879308365),(315,1531292599561494613),(316,14646976032994075500562),(323,8707709976289488437393),(333,8855464076159572877366),(345,1085497268072390852),(358,855785096552431766),(362,2892073),(373,1860040526267899959),(374,15385134029617613914138),(376,1135011022027194523),(378,8191174119527472611470),(380,1153058409375260853),(381,1108009767241474203),(391,4575067281746565644332),(399,1441184868859117585),(417,544987237797503031),(444,1711436585126035509),(453,1567320846489067599),(454,224306412503116),(466,129661279064764051601522700),(470,224851335888900),(478,1657386792527716423),(481,114859316620739711664037924),(483,1022641839666008240276313333830),(485,126941269766614630185615374),(500,1837530776884428881),(504,1139540462862303411),(505,12987070831176427241489),(521,7748447747163028619411),(527,6826119565518266097749),(534,37783433323421443616636948),(552,633901471333153050184327495884),(554,1153058409375523029),(556,833265998501306502),(557,563017030878855200),(559,999917878962077846),(562,4612194984565083340848),(577,15495814512753783824410),(583,1008928926440472731),(595,3542193746401240399948),(598,4575211414528975290444),(656,77379554490087314904318097),(660,37480242601799905857560645),(666,1040457421158686884),(684,1612349146651181143),(685,1612356293946564646),(691,4612235516959112167456),(695,76473745654667421699965096),(697,1531292598487621709),(732,8449626711987856973988),(777,237502699683890),(801,544961945942671368),(814,1860055372157902903),(823,6491133674458093668285303511728134),(828,1711436585126035516),(829,37783433323425291303231529),(830,222105442885678),(836,210564866080828),(856,213856219611140),(857,229254349103124),(858,216055242866692),(859,4169401048307872350216),(860,218254266122244),(861,231453372358676),(862,213858904293420),(863,222652312633348),(864,3318039),(865,77380440041898041254002900),(866,636377351706831180215142916232),(867,2810165),(868,3579082725450534387744),(869,77380439978847096715002068),(870,4612100396326377136148),(871,1445717610041311280),(872,3468379729264902455318),(875,3318029),(877,216057927548972),(879,3252501),(880,1603338098971279396),(881,3318037),(882,3350805),(883,3186967),(885,3252503),(886,56826423871573004819561890274923945990),(887,544997683829129248),(888,3350807),(889,3219739),(890,3318043),(891,3350811),(895,1477231810236170308),(896,3318049),(897,3350817),(899,3252517),(900,188022327001095),(902,3350821),(904,3252519),(906,3350823),(909,3547433),(910,3481897),(911,2695465),(912,3547447),(913,15680227885003563122702),(914,1477236208484065350),(915,217707194990636),(916,213861052039244),(917,222105241501740),(918,224854020571180),(919,216060075294796),(920,4575224926977527496780),(922,222657145061452),(924,270245118056103968),(925,37783433282875301464145940),(928,3547445),(929,2548009),(931,13134568224770857803817),(934,238047958810662),(935,227056735150159),(936,218259904036963),(937,1441214007192395808),(938,8523251547150365327510),(944,3547457),(945,8191183131675536392342),(946,3252549),(948,3252551),(949,3285319),(950,3318087),(954,3023177),(955,3481929),(956,3514697),(958,224307217989731),(959,448179029088864407007888318516),(960,217709342736460),(961,229256362475570),(962,231455385731122),(963,5132068672287477190466749028532369),(964,3318109),(965,3318111),(966,9445872508950864920789),(967,33853465129440271045066768),(971,2941269),(972,4612235516961729716244),(974,1153058408234655928),(976,3800484190580992409622),(978,188574633566295),(980,3800421130838347137046),(982,107605761626495690282967060),(985,66524480405536),(987,192970331111500),(989,15385039458423552778281),(990,762589200042650530362150666244),(993,1531305793096949828),(994,3023201),(995,1711436586065731629),(996,633900261706276086064218374240),(998,68915560935102388437680265),(999,107605761626495690752827428),(1000,563012082606710825),(1001,8560329705973257527462),(1003,115466436739913713867169852),(1004,3449189),(1005,3481957),(1008,2941225),(1010,3449191),(1011,3481959),(1012,1612350795918647366),(1015,8560329705973257527465),(1019,56498842758247069629552696157209247750),(1020,188569935560726),(1022,54709354118795575736049718),(1026,3481969),(1027,77380587633869427754893516),(1030,227057339220018),(1031,633901773527669425848832401556),(1032,544968543952085012),(1033,8120664096),(1034,1657393389933207569),(1037,544997684566949905),(1038,66528037044241),(1042,6789217068525546537093),(1043,63777626210742464689619076),(1045,1657386792527863849),(1046,51682885427222),(1051,3137877),(1052,4361173682034490242070852326752391),(1063,131951059804241),(1107,9187528005079620517959),(1121,188023401332823),(1122,1139548160517644476),(1123,101167217877125),(1124,9076653869361651949718),(1125,846777897163497605),(1126,25636610142),(1127,196269000269892),(1128,486444291267928100),(1129,4612194980716792684580),(1130,3416421),(1131,1607847196761096272),(1132,108313439240333),(1133,3383639),(1134,188570942341128),(1135,3383607),(1136,3416445),(1137,12987016787982039646225),(1138,51509613221243524374061317447175159812),(1139,1071984270166614182),(1140,210014909112423),(1141,990909030103941189),(1142,170432557146134),(1143,227055459819542),(1144,1544788004340949014),(1145,1013422079700615318),(1146,117107988676740),(1147,623994323909329235074650570885),(1148,77380587570808037050065044),(1149,170427993726998),(1150,16980353230),(1151,3383679),(1152,3137917),(1153,1153058409375654072),(1154,4612194984565821636688),(1155,14094924821460748582982),(1156,8744711522236567945300),(1157,1153060609405583580),(1158,1612349146651205702),(1159,3137657),(1160,25637544058),(1161,2891897),(1162,12544812889799286751252),(1163,9335043388883304874118),(1164,209460992016416),(1165,15790975944126590918748),(1166,3137889),(1167,495449291633590304),(1168,188571948974100),(1169,27716960350),(1170,67076518019104),(1171,2941271),(1172,2548021),(1173,3416405),(1174,2892117),(1175,3514721),(1176,1445708812874547232),(1177,1445708813008764960),(1178,20737130544),(1179,210015110414430),(1180,3449173),(1181,3136252766445698842644),(1182,1121520016703504534),(1183,229254349103172),(1184,188574432346206),(1185,29319845709414273399390228),(1186,544965795038658580),(1187,2793593),(1188,25636610158),(1189,228702445502496),(1190,1040449722765156487),(1191,3137857),(1192,8120565792),(1193,60479448154144),(1194,2629943),(1195,1112492474403037332),(1196,544965795038437381),(1197,1531279404817883156),(1198,1387138925356941332),(1199,210014103650355),(1200,1724940787072729168),(1201,9445872508951536042172),(1202,3320765255823988736044),(1203,7932928714643804070023),(1204,1153058408301519029),(1205,103366442524819),(1206,959370087072440467),(1207,117110136283270),(1208,1720513061868585126),(1209,1013430876867567764),(1210,1603336997244919844),(1211,1153060609606779061),(1212,9445872497403912134830),(1213,1585320400987488288),(1214,210014305050718),(1215,1139529467276443796),(1216,121510666346702),(1217,14832804046),(1218,105015844151461),(1219,3416373),(1220,9445872508950931939516),(1221,1153060609002676412),(1222,1535760461839237140),(1223,3136252767545411797012),(1224,2924885),(1225,3726683702386619613204),(1226,8781695141206178586793),(1227,1139511873076895892),(1228,7010591510958125162646),(1229,1139527815995498665),(1230,125352715100269),(1231,3514709),(1232,138544975421525),(1233,9445854497302006636713),(1234,1153060607592603709),(1235,3449209),(1236,3088705),(1237,66526628192276),(1238,3383655),(1239,79793273279424556467011588),(1240,950360688727212182),(1241,25636356147),(1242,77380587521269540660576461),(1243,9076626847212990808115),(1244,9076626847213997441172),(1245,508967237341282352),(1246,24764170350),(1247,15386444595800473632788),(1248,7932928714643804045462),(1249,270246217567748128),(1250,201766424133708),(1251,563017031751532604),(1252,270245118056071188),(1253,270246217769025556),(1254,208915598639164),(1255,208915598770236),(1256,563017030879133756),(1257,4612100382582146220070),(1258,3121495),(1259,186923755470933),(1260,136901613240372),(1261,115461677146726358398419094),(1262,3121493),(1263,37783433291900095187034167),(1264,27649343520),(1265,1062977070576205924),(1266,4706086072895540253909463344054357),(1267,216195324652552200),(1268,231453372358724),(1269,67707742001203571661652110),(1270,1126021967399051474),(1271,9076816018191838306482),(1272,188022998622278),(1273,227055661408326),(1274,563000536660877332),(1275,33854018585810625662386222),(1276,9445818464107210014801),(1277,1387141674270367780),(1278,23019364446),(1279,68725785681990),(1280,68725987008582),(1281,170980367065158),(1282,1333156202632519718),(1283,3800466176181476450345),(1284,186930197921877),(1285,999903583431557270),(1286,3449175),(1287,3137879),(1288,4501514517374181236806),(1289,67076518240326),(1290,170434436194342),(1291,3449161),(1292,31133418946813199999303688),(1293,1026919676791791668),(1294,3137847),(1295,549490835277103142),(1296,9664012297),(1297,3320765255821304053764),(1298,31131795439656287464644612),(1299,3514711),(1300,9335097462319832735908),(1301,76171182117838041390874820),(1302,828762948898160788),(1303,207264250781766),(1304,4612172462718655832124),(1305,414377900331532296),(1306,3449129),(1307,13209264933140576002086),(1308,1387137825308483604),(1309,170427993727014),(1310,12147925126),(1311,1121496921522806845),(1312,9224412492627606724791),(1313,25637642334),(1314,10920927384338698674214),(1315,74355948497810652302508182),(1316,1139511873076895877),(1317,208915598770268),(1318,1026920776303419446),(1319,14020088513049064480837),(1320,846777897163571333),(1321,846777897297813668),(1322,1040433780048076967),(1323,1477242806694625288),(1324,1031425482020004013),(1325,1121496924677243028),(1326,1477242806694625348),(1327,1603349094557589572),(1328,12685058222),(1329,1477236208819634246),(1330,1130506872711053460),(1331,77380587498732848476881044),(1332,3984951637365066612804),(1333,10920981453922841731110),(1334,66525822763076),(1335,1607807609510068232),(1336,1121499673590669445),(1337,92370050818182),(1338,828761849185280148),(1339,180875367579668),(1340,1878051627853185044),(1341,1121499673590669476),(1342,1121500773102297238),(1343,9335097462319832473764),(1344,207264250519590),(1345,1531277205324800068),(1346,194070312575046),(1347,3210048751039303434262),(1348,13826097307),(1349,1153060608667197628),(1350,972894631594008597),(1351,8560320698775009263749),(1352,10920927384338228887560),(1353,117661570228391),(1354,990895282853150867),(1355,7674638263316085088398),(1356,1711436584052031539),(1357,72845455256526777146785932),(1358,1031445275444158597),(1359,963862685744357416),(1360,9224480046622218576019),(1361,945856537129287827),(1362,14295687315),(1363,117110270509203),(1364,633900564823228747904940826758),(1365,1711498158918041660),(1366,14020088513050473963580),(1367,76473745654672370307825840),(1368,990912327162527892),(1369,14020088513050473963612),(1370,9076811516241478590614),(1371,4501514521223411515440),(1372,210015110307927),(1373,1121523864994226360),(1374,990910679572062229),(1375,68010194893611054185111712),(1376,972895731307806868),(1377,9076843046387410083975),(1378,614087176374680818892150145172),(1379,1477242806694608904),(1380,9445872477612233072813),(1381,563012083211083824),(1382,508966136084504593),(1383,1720442135448969310),(1384,3137895),(1385,9445854497301537136824),(1386,9187586566722412093624),(1387,1121528813870391480),(1388,1121523316177813670),(1389,4726373431238916359465472586301590),(1390,1607853794636169276),(1391,37783433377473435774976036),(1392,74357239914028594649227462),(1393,9076811514592278274246),(1394,972895730301067411),(1395,186923755413524),(1396,1396146124611772457),(1397,508963388580478998),(1398,77380144799408473029337248),(1399,9076694401758298259591),(1400,131957435981998),(1401,8117414164280978440340),(1402,4095641104608263618604),(1403,8781695141208258961583),(1404,382844455797030920),(1405,1855545176266244144),(1406,1607847196761096240),(1407,1657386792527913008),(1408,1612356293946564678),(1409,1535786853340037188),(1410,7221171720671603680784827072421956),(1411,9445746394416664912032),(1412,9076870067985173766183),(1413,9076838540034976899143),(1414,9076838540031285583911),(1415,1121523316177961144),(1416,1080994217999302821),(1417,8781474434586324025489),(1418,841876607301413202392781594692),(1419,1040432681274720431),(1420,68727597662268),(1421,66526762426390),(1422,1153060609606820028),(1423,1126004373065261239),(1424,8389599326),(1425,1603389776018030628),(1426,846777897163235461),(1427,9335043388884110278804),(1428,9445872513900143747260),(1429,1080990368634101844),(1430,1022420481855627428),(1431,1477242804748034056),(1432,1022418282630906004),(1433,1477224662806372369),(1434,8523224525002509566087),(1435,8191210148874247389329),(1436,8449437547608159715461),(1437,9076874545743393079471),(1438,9076626847213997645974),(1439,76473819184913246393303190),(1440,1612349146651205670),(1441,8523251547150365401238),(1442,131951059410985),(1443,9076816013242291151026),(1444,229253879201812),(1445,8117414159882596286597),(1446,1612345298226176038),(1447,1139540462862303355),(1448,1139531664621265005),(1449,1080961229026295973),(1450,6494006103054195196039),(1451,495452590437023782),(1452,16107307089),(1453,9335065929974743187604),(1454,9076870068535266418886),(1455,4612194980716322717732),(1456,77380587633865579531305157),(1457,1130533264211607716),(1458,6247616059698279057990599152410644),(1459,1135032458745126981),(1460,125355601207437),(1461,1657456062096048176),(1462,633901773084911518939671339176),(1463,25636380763),(1464,9261373529272213880982),(1465,13208364209366676987945),(1466,14429888659),(1467,37480722248671019093557292),(1468,170430141227027),(1469,1697879602057478152),(1470,1531277205727518788),(1471,1585320401255964704),(1472,77380587052828650168033321),(1473,1080995314088083621),(1474,1153060607593251003),(1475,1026918033095172228),(1476,13208332681418425950249),(1477,990910679573217461),(1478,1139529467276443829),(1479,170432557146150),(1480,6494033124651959386247),(1481,13134644792563942072388),(1482,1711436585461653564),(1483,68916889244808477129744544),(1484,208915598639163),(1485,564567156693371961605902041236),(1486,229256563884124),(1487,1711436585461653596),(1488,210014908588079),(1489,210013029539887),(1490,9150431836806961201300),(1491,37480832969667857997201452),(1492,37480832969669508069965873),(1493,1720545485649223727),(1494,13134568224769045602309),(1495,13209264929290070712358),(1496,1711436584051941421),(1497,1878056576125411405),(1498,1612345298024325127),(1499,1878069770869022805),(1500,1612345298024915023),(1501,1603340847884836932),(1502,1603336998922854436),(1503,25636356155),(1504,13135613059886421286989),(1505,4464539955636772200470),(1506,990910129817288852),(1507,1153060609606778989),(1508,14094897806459651350560),(1509,124826203052176780638437413),(1510,114861087508179586625601596),(1511,1477234009393643528),(1512,108312969494662),(1513,216060074876946),(1514,1333088032240345093),(1515,544961945942654984),(1516,74357461157846294518218887),(1517,990910129817288885),(1518,9076766462650871070886),(1519,972895727079120967),(1520,9187491976833297457287),(1521,210014908981327),(1522,25636487227),(1523,2941049),(1524,1085494518219399313),(1525,4464566959640202780692),(1526,33853944789827131569438764),(1527,33853944789827131569438781),(1528,15053047628335000698926),(1529,175930249535520),(1530,222105241526313),(1531,74357830281905344559374511),(1532,68916889244796382031970464),(1533,115455884166449796097622060),(1534,1139540462862303419),(1535,31133566412661804285370376),(1536,1477236207812411397),(1537,210022760923230),(1538,886432171481282684980134993958),(1539,999917878961037335),(1540,5192923330552536312854939442921660),(1541,7674638256168252850309),(1542,8412688192243149996164),(1543,1085481319381696648),(1544,9445872508951535780027),(1545,9076883578782177681577),(1546,13134644792563807584292),(1547,8043753310768959438996),(1548,222657614962764),(1549,217709812637772),(1550,1121517267924459668),(1551,20871757918),(1552,1139547611097309365),(1553,9076626847213796114471),(1554,1080987069898653895),(1555,609136625549340423124380074134),(1556,1878069770600489028),(1557,72845455265533976401526924),(1558,270246217567698966),(1559,1711436585126035547),(1560,609136625549358428175966994566),(1561,1139510223473770644),(1562,1589821251701473300),(1563,3579091739247865233428),(1564,8523395679932774531204),(1565,8117490733720645304465),(1566,8892267488468502978700),(1567,959367887847833774),(1568,6493974569610130817159),(1569,37783101282034714451288105),(1570,12987985061900917964832),(1571,1603350193599430733),(1572,130307430326404),(1573,812187196989031197201966596102),(1574,1396172513025081391),(1575,1612345298024800335),(1576,74355948497810652570968233),(1578,1711436586065690677),(1579,544988887400448032),(1580,243207025469734916),(1581,1585320401456857105),(1582,727939573918184966781059522583),(1583,9335178533710866424028),(1584,130300248989713),(1585,619044376919506660841263349906),(1586,9335065929974743072916),(1587,9445872513900143747292),(1588,62129319952471),(1589,1914091971422060592),(1590,117661771554950),(1591,227055460081686),(1592,194070111248406),(1593,3579091739247999451158),(1594,1603411766250586180),(1595,7010591510958125006983),(1596,131404995559591),(1597,9335174030109896540343),(1598,74357424381469331744276614),(1599,9187514495383337353363),(1600,34156213124709237045723168),(1601,9076870068535266394183),(1602,68915560935102388437680260),(1603,9335178527112722612397),(1604,124825760262758969482248236),(1605,8892375604550803300525),(1606,9187550532977523703905),(1607,3800484194429753286741),(1608,1062977070912282788),(1609,9445854497302611009720),(1610,1121526065091354820),(1611,6457112614906776092808),(1612,100615448576132),(1613,12282159236),(1614,9076770979996407218326),(1615,9187519006128649724039),(1616,9335174032860353700024),(1617,855785096552300583),(1618,1121527164602982497),(1619,1153058409308528824),(1620,1720442135448895567),(1621,37480832969667857997201445),(1622,1544795152240623686),(1623,33249260510085932839911446),(1624,9335174030110769250488),(1625,454917444138729492),(1626,463926292660912148),(1627,227054990180374),(1628,1035925232349929606),(1629,226504764604424),(1630,9445872506202488479932),(1631,24093081710),(1632,3984951637365402140692),(1633,1031425481885761669),(1634,7969961830873688367239),(1635,1837521980522930254),(1636,1603340847884836900),(1637,1040457421158785193),(1638,25637544061),(1639,66526628192324),(1640,66524144902182),(1641,110628518915409931605229628),(1642,9224480049372071608498),(1643,1387141674270367764),(1644,990910679573217413),(1645,544758000333941088814342766726),(1646,1121523316177100897),(1647,3136252770294190981140),(1648,8818543570815791923350),(1649,8302034753247350751377),(1650,76473450434700800018350225),(1651,188022327271431),(1652,8523368657784919343254),(1653,70126147164355531113824388),(1654,71637304411861567680061588),(1655,544996034964373574),(1656,1950091627557437460),(1657,2924853),(1658,9076770979996205965462),(1659,1121518367436087446),(1660,4501446939737518915604),(1661,1153058409375654104),(1662,9335174021313602404500),(1663,972894631594926228),(1664,175928370339857),(1665,1878068121399910453),(1666,1153058409979633880),(1667,1153058409308528856),(1668,9076798002144061571207),(1669,9445746397715736666272),(1670,1121518367436087431),(1671,609139043437913678975786860679),(1672,9076838537839242788999),(1673,1121528813937500375),(1674,9335137996365948010660),(1675,9076770979996205637767),(1676,34156213174253781957345348),(1677,1153045214564942040),(1678,71335183677961894706487477),(1679,42540427931310390674857142852433633428),(1680,1139543212782297220),(1681,197366028582950),(1682,74357129229057803783684231),(1683,986407079945396372),(1684,1130525566757953671),(1685,68727597834343),(1686,990910679572709523),(1687,138554573168781),(1688,1044962122512498852),(1689,9445872495206566863053),(1690,202317723713553),(1691,1135039063399170237),(1692,9224385468831423414426),(1693,9187586561223779877033),(1694,2695489),(1695,1657386792661942313),(1696,636377653938286083874718392489),(1697,188023401357399),(1698,8892253978219376681096),(1699,1139543212245655733),(1700,1139529467276443844),(1701,1062977070777794597),(1702,77380144848956864486310063),(1703,609136020754362200886062203014),(1704,6494042131851214160008),(1705,9076798003793396162710),(1706,70126220762173494038659208),(1707,1657454962584191024),(1708,911200342696493439755529879600),(1709,9335137994716412084412),(1710,7932955736241568268438),(1711,881490688558824548731148017732),(1712,15385134050507932082197),(1713,9335174032860353724600),(1714,126457663250599),(1715,9335065929974743187652),(1716,8523224525002509721750),(1717,21476286524),(1718,6247591281854808555426213886599188),(1719,9335174032860353716408),(1720,1139548160517439581),(1721,30829748465705265861550086),(1722,98967322140813),(1723,846777347407683732),(1724,1031424932129874068),(1725,70126147164367078200475797),(1726,563003283426680870),(1727,131957436039345),(1728,77380587593334832286630057),(1729,8892371076208741654664),(1730,886464203846024866999950450725),(1731,1837528577726980174),(1732,9445854497302006997205),(1733,71335183677961894102401192),(1734,584377824689863841435209760933),(1735,71335183677961894706446504),(1736,13134545706772720951337),(1737,1711543788650840109),(1738,1040457421293019305),(1739,1842018980395655174),(1740,959366236768223379),(1741,14020088513049064284205),(1742,762599174861357563359990571014),(1743,132503634845865),(1744,188022998622230),(1745,3800484194429417340950),(1746,121504424468540),(1747,1603336999258464292),(1748,7859137233649826865285),(1749,1603411766250586148),(1750,66524144877606),(1751,950360688592978068),(1752,9335097462319832539309),(1753,762647537982319881949832167444),(1754,131957435777167),(1755,1477240606530576454),(1756,130306356584580),(1757,130306356584585),(1758,1720443784515035223),(1759,11678351515),(1760,1585320401322639377),(1761,131406002446470),(1762,609136625549358436973200851078),(1763,4990047236500344315675665480597638),(1764,1121523865061089449),(1765,72544293960510362747142292),(1766,1585329197751697495),(1767,1153060609606721597),(1768,75264340174670879870623957),(1769,1130524467044843668),(1770,1337625720956575782),(1771,9445746396616225054880),(1772,229254751805490),(1773,1540284404713791567),(1774,111225750706035704868872240),(1775,116561924366501),(1776,76473745654669071571648700),(1777,77380587593332632860598448),(1778,1139534415213011092),(1779,1616859344019447902),(1780,9224493560170953719986),(1781,1878069770868924493),(1782,1153060608197435573),(1783,1153060608130326709),(1784,1032544755960121346228140548133),(1785,633901773527669423098173849748),(1786,238047958835238),(1787,1950115267191676969),(1788,886454532439467932373360123940),(1789,11363649242107861958661),(1790,1153058409375260841),(1791,68917073743762315646640276),(1792,75264524646616316440600673),(1793,140754468692149),(1794,9224480048822248685746),(1795,1535784104560877606),(1796,7261984150550986895125064903589929),(1797,31133566511758590756814889),(1798,1153060606586691772),(1799,180333933281288),(1800,121510263562405),(1801,71335183677961896854192325),(1802,626472924403049034315885871288),(1803,29319882602901320300142598),(1804,841829755670055055471562629126),(1805,1153058409979240617),(1806,30528992813381748808515604),(1807,633900261816965561004399952032),(1808,108210298300736012535848998),(1809,128106796458149),(1810,1612349146651205719),(1811,9445872508950931742893),(1812,188023401275414),(1813,9335043388883304874129),(1814,1878069772278210637),(1815,234198726703366148),(1816,111225750706035704868872209),(1817,7010555477762455486575),(1818,3209981195393813356548),(1819,12544348980005004877844),(1820,1139548160517742780),(1821,9445818456959444689056),(1822,1657386790648406055),(1823,1139534415213011140),(1824,7464233777429770628539699872514124),(1825,1711436586065559597),(1826,11438233373679022391314),(1827,210014103625815),(1828,8302034716959037333646),(1829,3505273228957730586668),(1830,25568968752),(1831,123709689569425),(1832,1022438075987951764),(1833,1585320401457225760),(1834,9335174030110970544343),(1835,9445818463007429492817),(1836,29319771904421380357472300),(1837,1121522215793647785),(1838,9335174030109896794296),(1839,119311306784854),(1840,1121524411662123108),(1841,1121532109115932726),(1842,75264192533139553281425462),(1843,1139547611097129129),(1844,30829305680793252013326340),(1845,6936861416568941796213993410543620),(1846,136903760986196),(1847,609138438975003848568770707606),(1848,9076870067985376010409),(1849,27203967239144242988359686),(1850,596758434119235748101247860910),(1851,6247229764068414440926157362839558),(1852,9335174032859279843512),(1853,508967237542723632),(1854,1657386792662081584),(1855,115758373907303380237869141),(1856,1477234009930588228),(1857,999917878961954963),(1858,11363649242107862130708),(1859,11363649243207575085076),(1860,15680196388944639074345),(1861,8560118009301034123397),(1862,1153060608667254963),(1863,1067474069577007252),(1864,71939646596761015184359593),(1865,67103352950438941372235908),(1866,1697924137312157775),(1867,107598382897322867665838101),(1868,22951944271),(1869,30226798337552225449451541),(1870,846777347407716521),(1871,8560329705974398263431),(1872,234199826416320516),(1873,1783478785128718412),(1875,3320796782121629925382),(1876,1071983720276615337),(1877,117661570228361),(1878,609138438938087858917432672390),(1879,11437481281890053185586),(1880,4612122918174616887351),(1881,1396172513025105961),(1882,1657386792192319536),(1883,210015110439015),(1884,309519165997544756920166334510),(1885,1612349146651090995),(1886,28715419661567709145317420),(1887,116561924366485),(1888,1540282755446136851),(1889,819750800968704151),(1890,77380144857966264442429585),(1891,8191250685120124027015),(1892,436896997308817430),(1893,51177306289147568795227908702914912262),(1894,11437229051169969840137),(1895,9445746397715535364256),(1896,66526762164262),(1897,9187491977934352736390),(1898,9335065929974877429893),(1899,609133602681357522099328303254),(1900,1328595429071634469),(1901,14094924823110485860439),(1902,1697913690206429225),(1903,1603336999258267693),(1904,224854221955118),(1905,227056064118871),(1906,4612149935921942667312),(1907,1697913689065578537),(1908,13134545706773861802025),(1909,10920711208807335788549),(1910,1540287703248461831),(1911,1711436585126027349),(1912,15976740411108122615846),(1913,74357129229051205170684070),(1914,1112492474403037348),(1915,66527366406166),(1916,3136189716049103593478),(1917,11806154924345126027285),(1918,33249260523574189116170278),(1919,4612149942519012433961),(1920,563012082740944949),(1921,309518561313305554164793163820),(1922,3320805793169309999122),(1923,4612194981816908390492),(1924,6973432271944817483812),(1925,1612350795918647383),(1926,210563389702231),(1927,563010433473847383),(1928,197370726719591),(1929,1481746407194632240),(1930,34156176249234388490338350),(1931,209463743840341),(1932,4612235516962333753429),(1933,563012082741321798),(1934,1896075923175522391),(1935,549501283859152983),(1936,11363649245956354228265),(1937,4612235519711112560688),(1938,563012082740985904),(1939,1387177408666705956),(1940,1720442134777831503),(1941,1531292599561445461),(1942,188023401308247),(1943,200664764760108),(1944,2140043011473245519876),(1945,1333121018059104264),(1946,13134536697925339521029),(1947,217709678354508),(1948,563016481458987089),(1949,1013427028241186964),(1950,1657386791655301168),(1951,143617668984422448746939432964),(1952,1657386792527724585),(1953,175929444237353),(1954,1711436585126060123),(1955,1711436585125765173),(1956,117661570228375),(1957,1720443784716410974),(1958,57732701861173651116753032),(1959,175929444237357),(1960,175930249977901),(1961,1657386792661942317),(1962,855785096552456327),(1963,12986944723789992796192),(1964,30829748429675369062522886),(1965,180326282944580),(1966,14094924823110485860422),(1967,1720571877821046854),(1968,1031427681043259561),(1969,309517956776577237111638802478),(1970,116561924366483),(1971,12819292332),(1972,76473782453557433801638036),(1973,58488547110658666822460959487942819872),(1974,1477295581440581649),(1975,14647106637931078631428),(1976,15975150614050240872489),(1977,93694924107839907586686980),(1978,116561924366473),(1979,1531274456545263621),(1980,13577312588992682000429),(1981,229254953140309),(1982,563016480385048636),(1983,1585388571379499040),(1984,14647097629632178044934),(1985,846779399838077356300765945877),(1986,319784162389303300),(1987,1130533264413204676),(1988,9445872506202152607909),(1989,15089828495700107870212),(1990,1531276106215891012),(1991,210015110160455),(1992,1720563082533199951),(1993,229254953082900),(1994,9335178522163913654445),(1995,243207025671061508),(1996,1387164214124494893),(1997,13578100737072702423073),(1998,8523224525002711048342),(1999,8301958174457740820620),(2000,56494725374629073121765646704029253636),(2001,1711436586065633325),(2002,56494725372149566265736042270263754756),(2003,1477224662806208517),(2004,8376850593567268956504898649890822),(2005,9113538350309682028713),(2006,12618906059738542538759),(2009,1711436585125773371),(2010,76473302878739515617616004),(2011,66527366463575),(2012,10847185470977632165894),(2013,1531404198917750789),(2014,4575224926977527521358),(2015,1657386792527724561),(2017,1387164214124453908),(2018,74357498236005667501957255),(2019,208915598770235),(2020,100615448477828),(2021,1333091880732368901),(2022,224308627095628),(2023,1837678660996923463),(2024,10920963408737201324040),(2025,115456990998124613669060679),(2026,60487095108641117244522027164792856596),(2027,210014304976943),(2028,6287690594801260494776427457069060),(2029,7305658333200229924999),(2030,13429788191944442880044),(2031,1783494178157273166),(2032,222855504012169952133688647686),(2033,815244451219734582),(2034,918828891648401543),(2035,102763269892168807774535700),(2037,1477228511097069575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695793,get4 s2695793 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695793 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de440c892b0fed 0x138426f84db1042 0x18e4411872116f2 0x2f0c3bf80e3088e) (w 0x29847d5477f8ffa 0x52c3b18f6705a6 0x107c7aa81a501e2 0x217442b8a3d04f6)) (q (w 0x3a9a3fbc4db09a6 0x1fdc5e18b7901c6 0x1c843bf80c50856 0x18e440c892b1046) (w 0x1dfe27084df02ca 0xe0a3fbc5cb0d31 0xd7c22687fb806e 0x20843bc881711b6))) (q (q (w 0x266619189988ffb 0x1de440c892b1f75 0x107c7ce4bc39042 0x376220fc85710c2) (w 0xd7420f4c538efa 0x236c22480df02ca 0x1dfc58d8639102e 0x24ac2938bc0883f)) (q (w 0x5bc6984bc191aa 0x1dfc1a1841e9a63 0x36545788e70883f 0x107c42a477f8c66) (w 0x157c01e8ef8883f 0x1a9471888629ce3 0x1474433838700be 0x52c252839b0daa)))) (q (q (q (w 0x32442e86ed0d6a 0x1de4402842b018e 0x207c3fe892b11b6 0x18e440c88171042) (w 0x136c269841f000a 0x1114239849709be 0x1f22718c4230c6e 0x1f26211885d0296)) (q (w 0x245e0d181a9122d 0xa4a718ce31199d 0xc243eb4ea583fe 0x334c34c4fab8cb2) (w 0x218c35287c899a7 0x1a941ff851e8f93 0x19d40ff81629f5f 0x7ca7d8c3090532))) (q (q (w 0x3ec2505cf671416 0x208c40c874111c2 0x107c00286590c72 0x3ec619d833d084a) (w 0xe3438684db0e62 0x38c427084df073e 0xe343868fb09f77 0x3ec627084df073e)) (q (w 0x64a7e0cba10651 0x3ec471841938a62 0xc140c9880c8a63 0x26ac5258d9b051a) (w 0x38b44d685311632 0x18e440c881711c2 0x138426f841f0cb2 0x172c2f541939c62))))) (q (q (q (q (w 0x146c01b8e0e851b 0x108c7828473089a 0x137c3768637088a 0x205c46d80c71c62) (w 0x52c31c88210ef2 0x21744d58867098e 0x134c26d8fbb0326 0x3aa44304531883e)) (q (w 0x217c2f485c30b8a 0x14c41a083990742 0x207c40284c70f92 0x134c31b84450c72) (w 0x219c26d885d1c62 0x72c7b441938326 0x189416b83231ece 0xc8c67045318c3a))) (q (q (w 0x1bb63f7856d15e2 0x5960b2819310ad 0x31c06486b91fbd 0x2c820c9c42b084e) (w 0xfc7cb47c982ca 0x338646e84489357 0x3e0c2154d9b86ba 0x206440b892b11b6)) (q (w 0x59420f86391636 0x38c61cf8fd29c1f 0x319c2c285a91f0d 0xa640ff85f09d53) (w 0x112447f8e309ed3 0x59431c881711b6 0x218c754885e9c63 0x58c14b4f8790ce)))) (q (q (q (w 0x3164386830704e2 0x147188cc71b3a 0x208c3a08425083e 0xcec19e8b1b007e) (w 0x205c46d84491d32 0x383c3e481650c72 0x205c46d8f82800b 0x10a40b286391636)) (q (w 0x1620f8005128e 0x5961368447056d 0xeb475386ff0719 0x5942268bc301c2) (w 0x236c411872103a2 0x18e44108779102e 0x138426f841f000a 0x28ec7dc869c82cb))) (q (q (w 0xd0e1a180048f93 0xcec75383ad18a5 0x5941a14947867a 0x137c2708ea682cb) (w 0x10a406381d1084e 0x18e440c892b02ca 0x11221a1c41f000a 0x109c21483431f52)) (q (w 0x24ac0e8826d02ca 0x18e440b88db1032 0x1a62002c005083e 0x3d9c628416591fe) (w 0x18bc1548a7514c2 0x249c5a641d184f6 0x37142b843439c52 0x2bc42b6441f8b02)))))) (q (q (q (q (q (w 0x249e4938e289787 0x21923e2c7c50bdd 0x298474e4c51800a 0x3262629c3231ece) (w 0x31440e880cf01aa 0x7446298a7c83a3 0x2b442af41d198a2 0x2152629c5c51d6e)) (q (w 0x1a8c58e41d183a2 0x96c75581e2963b 0x8c457883d703e6 0xb342c088e70fde) (w 0x18bc16982810c4a 0x21f4703891498b3 0x371600886be9b3b 0x240a3cbc7970fd1))) (q (q (w 0x5ac53f4e0f8b02 0xb7416c88809c63 0x392a0e8c00503a2 0x175c2b64e9d84e6) (w 0x3ec620383949f07 0xe526e0c1451b81 0xd043984fb989da 0x3eee2768fae8683)) (q (w 0x23c626d88f10895 0xdf20f5c1eb13ad 0x1845c84fd3873a 0x1d3c1ac8cba9723) (w 0x3fa63528c669977 0x7ca580c5c51601 0x88c09f4fed8b6e 0x3fc61d783509fdf)))) (q (q (q (w 0x2aca7f9cf170ced 0x12847584a5f94be 0x3fd62eb8c8c9d63 0x38a47fbc0191c69) (w 0x235446d842b0a7a 0xdf43b987711256 0x22a27fcc52706ba 0x36e42a54ffb9d62)) (q (w 0x10aa7ffc54d1ffb 0x1d8440547978f2e 0x2c144c88b14a003 0xe0c0098e2e9323) (w 0x38407187dd0ef2 0xd7465a87a10a7a 0x14f2582c33b0a4e 0x170c2b648cf919e))) (q (q (w 0x275a801c699162b 0x24b46e65005925a 0x2a146e6492d93ae 0x1e0c32c8866950b) (w 0x149c43187e90fc6 0xaac135886106ba 0x26b43f48862a00f 0xcec1ae842b0f2a)) (q (w 0x401c06288612013 0x401a805c6a7200f 0x314480589a30b12 0x94c0ee500790be) (w 0x66415e500b8346 0x640b08e3503ce 0xe34215870d0e2a 0x236c3a7893919ce))))) (q (q (q (q (w 0x20bc252849d0e42 0x2ab47f988351052 0x219c19d865916be 0xaac17f826b10c6) (w 0x320c1c142bd855e 0x58434c80150b86 0x14e438381fd0a4a 0x30545598fdf155a)) (q (w 0x219c19d86590b2a 0x1f6c41988630e9e 0x1e6c4cf88ff0eee 0x6e419d842b0f2a) (w 0xaf40628c510b02 0x154c0e881b910ae 0x217c628900715ae 0xaf62c48ad483fb))) (q (q (w 0x223444585c51e1d 0x219a386c891110e 0x22da38ac85d1d62 0x1c5438648919ff6) (w 0x194c2c485810e1b 0x108c0fe84710e2b 0x7f662881d1088a 0x38941be85c313f1)) (q (w 0x164c43089f986ba 0xcec17f862b179a 0x1ddc3ed883310ce 0x1e543cd899f135a) (w 0x1624353833b0856 0x186c15580c51dea 0x165480488b89567 0x20cc3cd87db179a)))) (q (q (q (w 0x2b5619d842b133e 0x2acc56a90091179 0x31477a82ff0c56 0x31440fe861b0556) (w 0x221c6a18e649567 0x3ac46a188bc95ab 0x1e5446d8ad510ba 0x1624315833b0856)) (q (w 0x217c55984710e1a 0x186c31582ab018a 0x744222842303fa 0x2c1443041fd98a2) (w 0x22f65d0828c8e1b 0x322472588ff1002 0x1f5446a84a5093a 0x305446983030616))) (q (q (w 0xcec431859516be 0x7f40a888670cb2 0x38a450788e891a7 0xaf4469885e941f) (w 0x1c3442b48d398a2 0x744386c62b02a2 0x217c62888d303fa 0x744386871491a7)) (q (w 0x234c23881fd18a2 0x22220fec423088a 0x74446981fd1122 0x31418d899083fb) (w 0x162435086548e1b 0x1a8c70788608e2b 0x1a8c19d870c9123 0x1afc3f885a48e1b))))))) (q (q (q (q (q (q (w 0x38400a839d0bc6 0x38a4712838306fa 0x236c4d6877719ce 0x33043ca879b03fe) (w 0x19ac582870d0856 0x22441ae85270676 0x18ac69d45e398a2 0x218c1fa8ff88e1b)) (q (w 0x1c34430833b10ba 0x215c2f184710e2a 0x31440e884450846 0x152a0e8c85f03fa) (w 0x34c470786c51b76 0x7f60b785870a56 0x83c1d882bd0b7d 0xabc2a6854b0c36))) (q (q (w 0x5bc2c38b310556 0x152c0178db88bc7 0x3c442ac47158a9a 0x219c43088630b8a) (w 0x1c5430b8525057a 0x7f40b785870bc6 0x1c5415541fd8846 0x7f215ec6170c36)) (q (w 0x194c4d184710d46 0x7442c3816f057a 0x74662884450846 0x7f61b381950f51) (w 0x7ca2acc21503e5 0xaa4157827d02ce 0x2e423d4ca610bc7 0x166c75c489184b2)))) (q (q (q (w 0x7460e8885491a7 0x264625a84c50729 0x246a559cb03084d 0x109c559899f0c1a) (w 0x4004197491b8b2a 0x1d3c3b88e8095ab 0x2e466af84269607 0x7460e882df18a1)) (q (w 0x39a2641c4010101 0xf042f54c899c7a 0xc441564d318be2 0x339c1af88dc9a77) (w 0x357e1a88a2a91bb 0x21526dcc4c71a35 0x210448341d183a2 0x11243d38a270fce))) (q (q (w 0x36ee1b184e10b9a 0x149c4fc85931565 0x1ddc3ca89ad0676 0x2aca4fcc9d70f36) (w 0x14945344ab38676 0x2abc7c1835707c6 0x367c52a85d71826 0x18ac2c483150396)) (q (w 0x1f9c75d82b6862b 0x38a43d587a70e42 0x12cc26183949ccb 0x1e8c4958df09d73) (w 0x149c19d8e290f42 0x10ac147853c8f43 0x37c649588d50f06 0x24ac5138ce70325))))) (q (q (q (q (w 0x20b43a2874b09c2 0x263a75dc26d056e 0x1ae46cb8ef582be 0x12742528fdf071a) (w 0x13841ac89fe9e1f 0x3840718f0f1ff3 0x31c7d04f0f8676 0x10ac29c83bd06be)) (q (w 0x24e43ec8805089a 0x20a4417883111b6 0x2b7c55687a102be 0x165451884a50676) (w 0x11341de8fa495bf 0x235446d899f1002 0x31c06487d50fba 0x2b7c3068cc10a72))) (q (q (w 0x165419d8a31094a 0xa3611f828c877b 0x392c4b283650891 0xa54137828d0f7a) (w 0x28c6353886286cb 0x3c3c77c835f0ff5 0x285c19d83bd1fe6 0x7441848aad105e)) (q (w 0x12741a28364877b 0x1e64216842b1f86 0x236c49c8805077a 0x20a441788310e82) (w 0x16541848aad106a 0x28c41dec65903a2 0x1e665b5856c885b 0x99a3fdc3bd10c5)))) (q (q (q (w 0x69c62c4a318b86 0x3144216886695bf 0x283e32c8a0e885b 0x217a5b5c5e518a9) (w 0x38a43a8442d885a 0x137c3c18a270f02 0x1d143a5833509c2 0x9b415b8ebb105a)) (q (w 0x1d043374c598cb2 0x12747534ebb8ec2 0x1e7c41a8193139a 0x38c0708ff91d76) (w 0x64e136830918b2 0x107a7d0c52f0372 0x18bc2958fa5834e 0x283e50788609ff7))) (q (q (w 0x111443180f11ff6 0x316442b4ffb81be 0x37c29781d11ff6 0x10ac4ee8c549ff7) (w 0x15342a583330b26 0x218c56f8a0e93bb 0x3eaa507c2dd088a 0x1f9c3b088e1107e)) (q (w 0xf42af87eb0fc6 0x21842e2835d1df2 0x744222886315be 0x20f2803c2dd0562) (w 0x277434c85251e3a 0x17143b18a0b02d6 0x11144318adf10c2 0x74432c82dd0b0e)))))) (q (q (q (q (q (w 0x145c2848a0f200e 0x27762c386a71b92 0x14bc0dc819310ad 0x1df43094a0f83a2) (w 0x3c040718ebb1b2e 0xc24063885704da 0x1d643eb4f1d8cb2 0x3aec4c388351086)) (q (w 0x9b407180e1052a 0x2d22803c6590612 0x27745075009803a 0x3144353842d1ff6) (w 0x14dc1bc442d90ce 0x261c4708c290526 0x277613684a10612 0x112a507c42d0d55))) (q (q (w 0x128426d89cd13aa 0x20bc77c86ba93ab 0xc2450089cd007e 0x14cc33a46bb8942) (w 0x261c47087830526 0x3c3e7878ff29ff7 0x2172806ccbf1681 0x1aec4ea500f885a)) (q (w 0x74415886bb8612 0x277441d8ab893ab 0x217c0e889d510ae 0x2bbc00749d5a01e) (w 0x237401c8a8693bb 0x248446148dd86be 0x111c2ae500f8676 0x27564ea8866a023)))) (q (q (q (w 0x3724222842308e1 0x10b450789d50b0e 0x221c7d081d0941f 0x10b650789d5085a) (w 0xf4507cebb1085 0x9b46be88f11572 0x128418486cd018e 0x74429781b90d76)) (q (w 0x109a216c9d5085a 0x2dbc3968ea7198e 0x21041838301189a 0x289c75d87211256) (w 0x38407187ab0f46 0x6e476489f11b76 0x1aee1ae81d104da 0x2592216c42d10cd))) (q (q (w 0x12744b249d58b92 0x161c3294ec9894a 0x246e19d891a9f43 0x32b2797cf2f0b45) (w 0x3c7c1ae88c30c1a 0x1d12656c5c509b6 0xc2462c82b71ff6 0x64a62cc26d0cb2)) (q (w 0x316432c83091e1e 0x3c3e20283508327 0x273478fc9011571 0x404e19182d69ff7) (w 0x3e9280ac4050a45 0x10b470d4fa58c5e 0x64c42b4e1b98a2 0x219c70d81d10372))))) (q (q (q (q (w 0x386e2c38dfc8327 0x386c0c987fb10bd 0x3c72216c42d18a2 0x218c42b8c59077a) (w 0x401a3fdc1d10372 0x215c3fd8c59077a 0x10b40e881b910c6 0x46a0c9c8670326)) (q (w 0xb7470743bd8206 0x1fee7888f0a885b 0x22e262cc4a11235 0x395a45cc5890b02) (w 0x3a2c0c04e578b26 0x107e315841e9e3b 0x28c2568cad112f9 0x3e6c1974a3186ae))) (q (q (w 0x8fc2e586f91f37 0x2de46738e690d62 0x1c8446d88051476 0x1e7c3ca879b0ec2) (w 0xcec4c7842b02be 0x29de53b8ac6a00f 0x1ddc47280150705 0x1e6c18383010e42)) (q (w 0x263c2158cdf0f3e 0x1c3c3e4501784da 0x1cdc35a88df11fe 0x9b44c78297067a) (w 0x406e1fd85eea033 0x40760a2824f065d 0xe32367c6cf0651 0x3e6a80fcd9707da)))) (q (q (q (w 0x1d84402823f0b96 0x287c421883f1cd2 0x3e6e35c86fd0d36 0x40863a2883b0f91) (w 0x3f741cd86950bd1 0xe3421383070f06 0x3c143378e9b0fe6 0x1d5c673844d1b2e)) (q (w 0x1d2c46f8805144e 0x19ac0dc82b70e92 0x137c270826d0326 0x744063892b130e) (w 0xdf43ba85e88cdf 0xe8c1cd86950eeb 0x1df41c684270f06 0x38c2238d971d4e))) (q (q (w 0x137c270826d0cde 0x19be0e880c71256 0x109c1d1839b0ee9 0x38c6cb8ea7071a) (w 0x19bc1ae85c51cca 0x137c27081d1018e 0x19ac4958fe71256 0x19be26f84e10326)) (q (w 0x3a9c1be901f202d 0xadc5bc8ce7088e 0x19bc3a287730f46 0x74413684e109be) (w 0x20fc4028e3c8cdf 0x1c3c51d87c91cd2 0x26bc2f846958d6a 0x1d243bb8805070e)))))))) (q (q (q (q (q (q (q (w 0x109c1d1839b0d2a 0x24ac1368947071a 0x32435886d31b2e 0xd6450186948eeb) (w 0x6e43ba83e7135f 0x32441680e101c6 0x1c3c32f902103a2 0x6e406486b51f36)) (q (w 0x38407181d104da 0x112a3bacc69105a 0x280e13687f98ff2 0xa5414b830702c5) (w 0x10ac1a084289ccb 0x14a422643419256 0x24ac513842b0852 0x9b415b87450e96))) (q (q (w 0x3a6e1a28ef48a53 0x1f243ca855713e5 0x27ce73f84270d3a 0x23542d28e970651) (w 0x20ec0f382170ec2 0x36ec3e48e691086 0x28ec4f9849f198e 0x1fcc0c9866b0372)) (q (w 0x38c35a870f1b2e 0x74406380c911e2 0x27c424f8fce8b4b 0x24ac5138843084e) (w 0x27ce3a2874b0e42 0x16945b7883716f9 0x23c40718d9713e6 0x24cc80e45a583a2)))) (q (q (q (w 0x1f2241bc3fb028a 0x23fc4f8869d0aae 0x1ad451d870f11b6 0x1e7c3ca815f0e42) (w 0x384071842b131e 0xd9c54347c991e2 0xcec2d24367832a 0x331c1f489ae8b4b)) (q (w 0xeb40e881b90932 0x26be19d87c89267 0x1a6a294c4df0a51 0x258c32b82ff141e) (w 0x7ca507c26d18ce 0xb5c31282811f06 0x217273fc6331ece 0x64c6288e978d46))) (q (q (w 0x93c02f83869deb 0x1b4c4eb8ddd0736 0x24ac3bb8805071a 0x1d143a48d970d62) (w 0x19ac0dc88fb11ba 0x9b426f84e10326 0x19bc19d80c9018e 0x136c77a48dd83a2)) (q (w 0x238e0a288e29f37 0x2b7a80fc35f06f9 0x1c344304adf85ba 0xb742228471195a) (w 0x31440c986a30846 0x1a8443188571dea 0x23ea810c19318a2 0x280a811c7ab0e42))))) (q (q (q (q (w 0x40960e890211f36 0x1a543a2894713e5 0x9b41fa8cad1976 0x1ac4369805f1b2e) (w 0x20dc81280e301c2 0x6e48108ef51f36 0x239241bc1d10192 0xc1c18080150e42)) (q (w 0x1f2466f8a770f3e 0x32b480c826d0856 0x1acc3a247c99dea 0x1a5619e86951266) (w 0x3144350883710c5 0x1f2443148378326 0x3840c98c510d42 0x409407188371f36))) (q (q (w 0x1f260dc81d12042 0xccc19d853510bd 0x218480c81510f92 0x3bd40e881b9195a) (w 0x409407080e31f36 0x314435088632042 0x13fa29ac8370326 0x1f041d68e81198e)) (q (w 0x1e6c49580150eee 0x38c215898f14ee 0x1f261fa8a0301c2 0x302241bce6710c5) (w 0x18ac472cc130396 0xd5c453886310c2 0x109c2268e29092e 0x1d143a5892b144e)))) (q (q (q (w 0x20dc42b844511f6 0x46c18e8fe4914f 0x198c081868f0122 0x52c7dd8ce5072a) (w 0xe5c42e8863098e 0x37c0718d97071a 0x138426980c5114e 0x14d441b885709be)) (q (w 0x31440e884db0326 0x339c07190228123 0x138406380911d4e 0x64c41b885709be) (w 0x1cc2048cc5103a2 0x1dc41be842707da 0xd744d688a78f2a 0x217c430833b1e16))) (q (q (w 0x19ac42b8e1b085a 0x136c29a8c510326 0x24ce04884df09c2 0x39a43bc88090519) (w 0x165c51d8f0b06fa 0xe3446f89ad07da 0x111c19d8d97114e 0x24cc46e866f01c6)) (q (w 0x31c0c9866b0372 0x138426d81d10192 0x2c72048c09109be 0x217c1ca83150cc6) (w 0x164c74785a90b5e 0x1cc218ac4c71b02 0x241c1cd85551bb2 0x210451d842706fa)))))) (q (q (q (q (q (w 0x1c8449587770fce 0x1eac3d187a7144e 0x21841ae8dbb0892 0x3eec062866b062a) (w 0x21740a58863098e 0x20dc42b826d0122 0x7440c98c510a6a 0xccc19d8f86862b)) (q (w 0x2174263866b062a 0x218218ac1930a6a 0x31a4337c857085a 0x24429a8c510eea) (w 0x37f44454315862a 0x169435d47759172 0x193442b862b10c2 0x218c23885891cce))) (q (q (w 0x64c62884450846 0xc5427a80910a6a 0x1ddc80f8e188123 0xcec3d187a71256) (w 0x18ac2c0864c8b4b 0x1114656847110c2 0x108c18a809109ea 0x17a048c53518a2)) (q (w 0xe341c1837d07de 0x1ac41d687730da6 0x3a9c80b8e9b0682 0x38c0708447062b) (w 0x6e427084df0a52 0x2440c9866b03a2 0x1a7c2aa8a3a8683 0x197c39088410f06)))) (q (q (q (w 0xc543d587a3144e 0x14a61ae8dbb0892 0x64c41b834110ad 0x131c604455598a2) (w 0x3a9c1ab8cdf05fe 0x9b442e866b062a 0x1b4e1d6877c862b 0x337c67c833d0676)) (q (w 0x262c7dd8394914f 0x229c17f84c70296 0x1eba23cc4790cbe 0x10a4255801d0d62) (w 0x1d0449582970856 0xd6422487ab0f46 0x18ac23c83150712 0x64c33581b910c2))) (q (q (w 0x162442e80910a6a 0x1fe407080e318a2 0x38429481d104da 0x215c13687f901c6) (w 0x7440dc883710c6 0x64c62880910cd6 0x386c45943158aaa 0x403c3ba43899cce)) (q (w 0x14d442b842d0712 0x136c0c98c510122 0x136c4d74389862a 0x1624365886088f3) (w 0xe2423c86bb10c6 0x7440dc84450846 0x13d462880910a6a 0xcec3cb4315862a))))) (q (q (q (q (w 0xd7442b8e1b10be 0xc9c2f843898cde 0x14d41c48c5088f3 0x23ca1c4c3150122) (w 0x107c5788231009e 0x16d40e68ad90ada 0x10ac1998c950a9a 0x383c2c0862b088a)) (q (w 0xa3473444ab8a56 0x1c8440280111476 0x1e7c3cd859306a2 0x12ac2a6854b1452) (w 0x2174430885f0a56 0x384730901902a2 0x31a43fc900701c6 0x31440dc84230682))) (q (q (w 0x178404885350326 0xe2418a81d104da 0x38c07086948327 0xfd465688f10f92) (w 0x2440dc819309b6 0x2461c481d1062a 0x195c49588d51721 0xcec71487a10f46)) (q (w 0x195c5c841938a4e 0xcec49588d51be2 0x300c64643158a4e 0xe2676c81988683) (w 0xd9a255c1571fb1 0x237c759436781c6 0x56419d893a8a53 0x22ac65388a88a6b)))) (q (q (q (w 0x1c8417584aa8aab 0xe1a175c79f0f2a 0x20ec5b7466f87d6 0x331c21389471d4e) (w 0x55c36982ea8d2b 0x1e7c3a08295052e 0xb540e442eb84da 0x7cc2ed839485ab)) (q (w 0xf541e6851e8d77 0xf6c1ef82f48d97 0x27ac56c46d38bb6 0x8b411887758466) (w 0x23fc4be47978bba 0x1ebe80284fe8f43 0x24ac66387c11b99 0x27c41af8e191b2e))) (q (q (w 0xcec1fa8b030b4a 0x1f261fb8b328b4b 0x1fe62be85831161 0x20de44485831119) (w 0x23543bb87e71c11 0x27c429387a30f4e 0x21a443d887d1436 0x1b4c3cb486986ba)) (q (w 0x229e6e18c308f2f 0x22e64c388d51fa9 0x14d446ec6111325 0x1eb229ac1590676) (w 0x2992483c299134a 0xcec660493396d2 0x263e331868e928f 0x1dd24d7c3db1415))))))) (q (q (q (q (q (q (w 0x26bc2ee4775835a 0x1b423bacf670eea 0x1532368c0e30316 0x15c24d7c5491f6a) (w 0x1f9c6fc404d809a 0x27ae0ac87490e3a 0x1a424f9cbc30ae1 0x16bc3054a038b7a)) (q (w 0x23f430e8e0094cb 0x175c0f94b038d1a 0x18743328c8d1807 0x16c40f94cbb8b62) (w 0x19945fb86931983 0x1a3a66fc68f0c3a 0x339624b86931976 0x33e62d882050c05))) (q (q (w 0x99c73f80f106e5 0x72c0a581ad1f76 0x37663198e6e9b77 0x7ca6f8c2210c05) (w 0x27ac7594b1f963e 0x37e642b886113d7 0x37c2494c9291d65 0x3d9c6514df1845a)) (q (w 0x80c3054ca38386 0x14ac7098c949c13 0x363c5944e138b06 0x1a842d486150c2e) (w 0x38242a54d8f8b06 0x80c2a54e099b16 0x12ec3484e1b9b16 0x60c5184e618cc6)))) (q (q (q (w 0x1b0e31786c29cdf 0x217a468c15911a1 0x218446187a3062a 0x13d436184db0afa) (w 0x3a6e21184450d42 0x15f474d886910fd 0x1a8422284230d86 0x18441494e9b89ea)) (q (w 0x1e7c6638741119e 0x3a047f58e19075a 0x56419d87bb0ee6 0x290a467c0c70192) (w 0x125c3ea868f11fe 0x56426d88d10a7e 0x248c3ca48d18676 0x1a3424b865713ae))) (q (q (w 0x234646885930d26 0x10a270cc4db0d42 0x61473542eb85d6 0x236c47f82b50d3a) (w 0x1a543cf87950e42 0xeec17580c91b2e 0x1a3c24b84bb072a 0x1b442f085531976)) (q (w 0x1a844c584db04da 0x281a175c8f101c2 0x38041ca44bb86ba 0xbac3468e610c3a) (w 0x22244c584bb1162 0x2342175c6a11c32 0x12ec3fc469589b6 0x17841758695106e))))) (q (q (q (q (w 0x233c29a42eb8d42 0xbae17582ff10be 0xad42e1818304cd 0x27c44d9869d06ae) (w 0x1e5439088db11fe 0x275a34ac4db0f3e 0x21fc2be869519ca 0x21f427a86a110d2)) (q (w 0x164c1ab8a688ff3 0x3fdc1a1483787c6 0x21fc0c68b051b3a 0x2e421a1c87d10f2) (w 0x1874292818314de 0x175c1ab8c8d04ce 0x4c0ad81cb19c2 0x23c434a89151c6a))) (q (q (w 0x1fe41a1857d09b6 0xbac43e8a1b10f2 0xe0a175c6a11d36 0x1de412b835d1442) (w 0x17643ee860910c2 0x7cc29f83ff17ee 0x19942c985b1072a 0x262c349861d0cc6)) (q (w 0x108c36184c7163a 0xcec31786a1088a 0x1dcc7f58ef88687 0x15f44308193062a) (w 0x14d40ac833b0686 0x7ca0c9c2b10d42 0xc5630e866517ee 0x36ea0c9c19310bd)))) (q (q (q (w 0x72c26384450bae 0xe6c1fe4343863a 0xe0c1be838b00ba 0x21841ae89f90737) (w 0x111421186c30686 0xcec35085e10cd6 0xd741cd8e0a8d2b 0x1ed434a857d10c2)) (q (w 0x1dcc7f58d970f26 0x19ac29a833b0f76 0x64c42f82ff0bc2 0xb844818df88327) (w 0x15f46fc439b8d42 0x217c17581930736 0x160c6f0419390aa 0x111426386c285d7))) (q (q (w 0x15bc21186a10b06 0x363c2c1864f05c2 0x1a567b3813e8737 0x214c350839b0325) (w 0x15dc648419390ca 0x187432b83408737 0x164c32b8ab68683 0x3eb2361c6930d1e)) (q (w 0x1e4e6cb871b11b6 0x98a3dacafd1991 0x896052809d044a 0x19f23fccf670ea9) (w 0x1d0c51d48698d7e 0xca23a1c18514d6 0x24d414948798eb2 0x92c36886bf0cfa)))))) (q (q (q (q (q (w 0x1b463a1826d02b2 0x112c2e48c6b0f4d 0x365c77c8cc707d2 0x3eb243ec49909b6) (w 0x3eb2467c7190f46 0x210c41e871b141a 0x1a5c2e589d491a3 0xc1c180860d11a2)) (q (w 0x233c46a87bb0a7a 0x109424f849910fa 0x136c0ac86d10496 0x3fb2368c0c9018e) (w 0x3d9c58f487d8cca 0x1a2a468c6910b6e 0x218248ac5b5099e 0x27562e185c5194a))) (q (q (w 0x27e6345861d1b15 0x3292503c8051e81 0xe745bb47978f2e 0xcba50dcd3f0bd6) (w 0x1d5c0e080850126 0x1d2446f871d0e46 0x1b642e581851476 0x92c35f86b90cfa)) (q (w 0x7061d588068127 0x72c347887d0d25 0x7060e0868a90fb 0x108c2388d0710bd) (w 0x2182537c535088a 0x29bc4318ab7995a 0x108c2388d0694df 0x286a57ec8a9088a)))) (q (q (q (w 0x1e6c3a088051472 0x137c7f3824b0f3e 0x286e2e28c6909c2 0x29bc4568afd1156) (w 0x1a4a537c5350cd6 0x16ee0e581f30b76 0x217a57ec1ad2025 0xd444d74b058a6a)) (q (w 0x16d41b98009135f 0x2bdc4fc8ad90bb6 0xb8443e81ed035a 0x240e2bc852b1206) (w 0x131c2228423160a 0x3e2453f4b0594de 0x286c4304b1d8b6e 0x13d429a866b10c6))) (q (q (w 0x217a50dca6f160a 0x21742388d070b4a 0x1696222842310c6 0x3be2368c6d11259) (w 0x109c2258fa904da 0x1efc1af892b11b6 0x136c6e68a850f82 0x16962d28a1a94df)) (q (w 0x2a164318ab710b9 0x1eec43c45a58b4a 0xcec0a58df305fe 0x218c12580c510be) (w 0x108c2638903098e 0x21e62d28a1b088a 0x26b42948e71196d 0x147c1f18d3f0ffe))))) (q (q (q (q (w 0x171463484d30296 0x218c43084c706ba 0x14a650d85a510f2 0x214a2d2c48101f9) (w 0x3a0473945298a52 0x109424f84991fd6 0x3c1402c8a5690f3 0x13fc26c84d51d4e)) (q (w 0x285c4978879084e 0x200440188091256 0x26ea26ac0c707ea 0xfd4125885f13aa) (w 0x1a8c42e853509b6 0x1dc40a9879289b3 0x17245bb838d0ef6 0x17c424f849910f2))) (q (q (w 0x19ac26a8a6f1a7e 0x135636883f50496 0xf9c3a785c915f5 0x136426a885c8da3) (w 0x135629486a310c6 0x214a26cc23f0cf9 0x1c7c56344d589aa 0x1c7e0098fcb0a53)) (q (w 0x21523c9c4c710f9 0x1c6c7e544d589aa 0xcec1c3877b1d42 0x64e0c984d490f3) (w 0x27226ac1530525 0x24d414c49038266 0x29be3198afc9437 0x30606084910841)))) (q (q (q (w 0x23fc4c389b30529 0x124619487570eb2 0xa0452080c105f9 0x2ade02c81c685fb) (w 0x2bee13689350529 0x39e257ec27b1b51 0x11a476a4b058c5a 0x2e4616c8f9c963f)) (q (w 0x2fda635c6a51bc5 0x18c46134bf78c66 0x32de31a8ef2984f 0x32ea670c6351dad) (w 0x38c0fe4cbb8afa 0x33962c18e1483fb 0x38824efc65913bd 0xd7c7f04d8f8322))) (q (q (w 0x14c630b85309b3b 0x25aa472c57f11c9 0x246244da98636 0x11042a38cdb1b77) (w 0xaa431086910c4e 0xc6c06c82af099a 0x150466c835299b7 0x186421d83b10caa)) (q (w 0x185425f868b08de 0x37ba6f0c6a315a6 0x5244484de39bda 0x23460e588d09123) (w 0x33926b7c62b1add 0x2b9a672cca10c2e 0x3c41694ded9c0e 0xb6c4cb8a3d0362))))))))) (q (q (q (q (q (q (q (q (w 0x2db26f7c27b0c5e 0x1a4a5b6c31b098e 0xc6c2638a530a86 0x16a468e8b289be7) (w 0x210c308874c9653 0x1d362e2897d16ae 0x16a417582a10735 0x37e62bc8b6c96af)) (q (w 0x37b26f9cdf30b15 0x31ea65accb5037a 0x31ee211844508e2 0x222c26d8cb51b35) (w 0x31ec4438889149a 0x29362118ce51ade 0x37bc2c584710ca5 0x31ee31784450846))) (q (q (w 0x11142118471161d 0x27645268a8518f6 0x2be2526c8570512 0x218419d8cb506ba) (w 0x108c6728d6f10be 0x1a8c6fc82f8950b 0x37cc526828913b2 0xa244ec82f9150a)) (q (w 0x293642b8a4d0d46 0x217425d8d0510c1 0x2a16350844508e2 0x16c1d64c7b8846) (w 0xcec4968a77198e 0x3844dd89d510be 0xfd412586d101c6 0x217443184db11e2)))) (q (q (q (w 0x29de78a8946925b 0x2be41f6805b1445 0x1e6c3bb833b14c6 0x337473d4cb595ce) (w 0x3eb47534cdd89b6 0x1c8438d88db16f2 0x3a9a6cdc80b0ffe 0x237c46d8b7919ce)) (q (w 0x3d041bd81c90e2e 0x15342c981511b36 0x366e12583330a92 0x24ac3ff8ddd085d) (w 0x3843f189ad1d4e 0x1714575855f09be 0x6341ae81fd18d2 0x293463d892c83fb))) (q (q (w 0x264c0c280fa885f 0x183433082b51e6a 0x3b1451040fb8c1e 0x60c4a381c70b26) (w 0x170c2b582670a4a 0x1c6c224869f06ae 0x1e5447f88db0f3e 0x1844766492d95ce)) (q (w 0xe341ce89470a7e 0x2be41be805b075a 0x1ddc3cf87210676 0x264e573879b0fb6) (w 0x18742c9831b0d19 0x60c3088571128e 0xd5c22382bb056e 0x2de426f84e11326))))) (q (q (q (q (w 0x236c673879f0e42 0x21124a3cae70f2a 0x8dc1248aaf0816 0x251c34f892d0b86) (w 0x1f6c5bc8ce701f6 0x1e6c39088db11fe 0xcec573879f0f2a 0x1a7e2be862b0d46)) (q (w 0x35bc34f8b5710bd 0x6346f6469f8846 0x10bc34f886110be 0x29e43f1492d949a) (w 0xccc633855d092e 0x6341ae861d0a4a 0xa84430854b0aa2 0x33942c185a905d6))) (q (q (w 0x2934211869f125a 0x29da2aec42f0d46 0x111c15b861104e6 0x1a6c2e584df196a) (w 0x2de467380fb0d32 0x1c8446d88ff0fb6 0x2b9c3cf87950f36 0x217c12586d10676)) (q (w 0x3ee2ae8a4d10c6 0x15b42b5822911e5 0x1a4c36185b50b86 0x37c18d84c70f26) (w 0x92c29586a3105a 0x211234fc62b0af2 0x16d456683950802 0x52c349851f0b26)))) (q (q (q (w 0x366c18d84c71c06 0x1b4434f84d309be 0x15e429588630496 0x157421786a3149a) (w 0x1b440fe40fb81f6 0x3ec43188610496 0x293421784f50aba 0x2db207dc8530cd6)) (q (w 0x3ec0c941fd85b6 0x1a4c3328cc081f7 0x215a217c1cb0d1e 0x24407d455d85ba) (w 0x69c31986ec81f7 0x185431082d68d3f 0x3ee07d8c508d87 0x1bb67b38b371415))) (q (q (w 0x23ce3cf8ef10f29 0x56438c89bf0e2d 0x251e32f8964925b 0x264e06282db132d) (w 0x217c43c805b1c5d 0x218c1fa824b19ba 0x218405480e3150a 0x214c42b84bb11e2)) (q (w 0x217421189930512 0x1d3243cc0fb0326 0x21e4432474d831a 0x14a629481c890f3) (w 0x5141fd89312039 0xc6c6ff8a6687f7 0x3143518993898e 0x26fe0c9887901f6)))))) (q (q (q (q (q (w 0x147a526c4010a3d 0x52c27681231906 0x5d40bc85b5072a 0xc6c7018a670d26) (w 0x3ec06286a3098e 0x3ee4df819310f2 0x372c09189331c71 0x264c352831b098e)) (q (w 0x21e67f782f48327 0x2192499cf150a71 0x1f9c5d740fb81f6 0x1eae3d587a70e42) (w 0x31324c9c55b11d1 0xbb24dfc5cf183e 0x1a846824a678cc2 0x3ee04880fa94ef))) (q (q (w 0x29e6123823f0e59 0xdca2f1c31b0bc5 0x39bc34e4a858bb6 0x236c26d89f11502) (w 0xd42566c81711fe 0x1407d4aeb874e 0x185c31282d081f7 0x14ac6c6839a95f3)) (q (w 0x4260848494966f 0xd5c13385c30d39 0x136c46d88ff13e2 0x2d5e51e8996892b) (w 0x2db618d8b8503e5 0x175c6c18eab1d21 0x18743474b8583e2 0x307e06f88fa975f)))) (q (q (q (w 0x6b414c84950e6d 0x133466f842f05fe 0x23544834c7b8c66 0x2162483c159130e) (w 0x21740ac80fb18f6 0x21642be86a11b12 0x219442a885310be 0x35ba63dc0fb0c66)) (q (w 0x31ee63d888f05c2 0x3f0c14c815f0f79 0x32d649681c89907 0x19f2660c6a31b11) (w 0x67266ec6bf0fee 0x35cc5354d838072 0xc1c73d892d0b96 0x16450d824b0602))) (q (q (w 0x136c65a824b02b2 0x286e2a9824b02b2 0x201a65ac24b065d 0x375c69983950cc6) (w 0x32d40a188078a46 0x1a8c25f89070eb2 0x216450d885d08de 0x2154429885f10c6)) (q (w 0x286e63d80fb10ca 0x16a42b78dd108e1 0x36247094c7b94ee 0x1a842d4856f18f6) (w 0x356a63dc5790c56 0x35ce2bb85a9166e 0x12dc6c6c4c90729 0x23440f687749b37))))) (q (q (q (q (w 0x136c225834101be 0x330442e8ca5088a 0x2164266862b0af2 0x24bc4bd814301f6) (w 0x1ffc40488db11fe 0x92c1fa85c30bde 0x31ec42e8863194a 0x216431585791982)) (q (w 0x286c432885310ae 0x140a1a0c0fb088a 0x10644bf47758f8a 0xb422147c581a2) (w 0x286e1a78a8f12f7 0x140a6e8c4db1485 0xf045fd4ddb9bb6 0xcbc5b7869d0472))) (q (q (w 0x28e426d85031ca6 0x23446244ded90a6 0x11d4310843b118a 0x3c0d882d31362) (w 0xc74553812301ae 0x21140f68075099a 0x37b40a181450ff2 0x18cc27a8637088a)) (q (w 0x36826f6c0fb10b2 0x21541738ded01be 0x236c41187410ec2 0x2084497881711fe) (w 0x7ca6f6c6370c7a 0x37b41a04def835a 0x13641974ded90ae 0x60c4db44d98656)))) (q (q (q (w 0x1c6c0ac8a6b052e 0x35c09149b78e82 0x393c04e4df380de 0x4fa6fcc103025a) (w 0x28a6ffc4ed0116 0xf3e045813f079e 0x38062da83490a9d 0x19f402e8701028d)) (q (w 0xca419787f7038e 0x188432b82d30306 0x18cc3fc85b70d22 0xbfc1944e078496) (w 0x16dc58b81f29c17 0x188433287ad10be 0x214c65e868f0b26 0x1eb607d8859097e))) (q (q (w 0x217c6b98f4310c5 0x216425f829902b2 0x208c3a0876101f6 0xd046f6885d0c7a) (w 0x217a6b9c85310aa 0x214c42a89b71c0e 0x12fc38d87610c66 0x6b411a49b790ba)) (q (w 0xe5403581f30bb6 0x4b4037807d00f6 0x48c0818101025e 0x3ac00780d7023a) (w 0x217425f89b701e2 0x1eb4352814b10c6 0x18dc1738d7305fe 0x3ec42c885510ae))))))) (q (q (q (q (q (q (w 0x206446a88230e82 0x217431e881711fe 0x1fba035c3411bda 0x1f62c08fa5009e) (w 0x77a096c9410891 0x88c0f943419afe 0x136c63885028447 0x2506351842c8f5b)) (q (w 0x26de0d386331b8d 0x72a638c3ed0bd1 0x1ec2ac4d7394de 0x474091867d0202) (w 0x35fe00880d70d7e 0x1a4403d8f670d85 0x371e06b8dcb0246 0x48c348802b1ba5))) (q (q (w 0x12fc0a580d71b96 0x14ac0b88a8e9bdb 0x5441eb83409c0f 0x189447382970fde) (w 0x392a709c1a704d6 0x1fdc29e853b0742 0x183c308828b1366 0x384c56189b69c2b)) (q (w 0x3552709c6330c4a 0x3c1618f6702d2 0x33e270cc0f101d6 0x3852488ce7f1222) (w 0x33e614c829704de 0x47a70acc490d21 0x76c0e580751e9a 0xb4c5378f6703b2)))) (q (q (q (w 0x76e0d3863305ae 0x37e6037814b1bf1 0x87a710c67d1905 0x214710823f0b96) (w 0x1ae438986d90336 0x208c3a089a70d7e 0xcdc1f683a4810b 0x197c241419b8b2e)) (q (w 0xe342cb8c70843f 0xcfc4ba43a59c8e 0x2ca241c15f1bf6 0x172c1d246d984e2) (w 0x9c40ae83ad0f7a 0x36824bac2950532 0xe9c1a94c7191b6 0x183c1388cdc9c43))) (q (q (w 0x87a66ec299052e 0x1cd472584af01f2 0x19f41f686f50f12 0x1a442c9828d0be2) (w 0xbfc1838301064e 0x29b207cc0fb0cd6 0x14dc3968e4b1f9e 0xfe440d85cb0b2e)) (q (w 0x3c4537421f9a6a 0x1dfc4db8e13095f 0x3f23bfc52b0af6 0x1bec22584810de6) (w 0x87c04281470166 0x25d41458301064e 0x207c402882119ba 0x205c46d88ff0e9e))))) (q (q (q (q (w 0x206446a84831f86 0x1c2431c88230e82 0x154c222877f10be 0x1d0427a88570372) (w 0x18e440b88db1046 0xd0c66f408590c6 0x18cc04286a50afe 0x3ec42c84bf10ae)) (q (w 0x2cc2d2844a810b 0x25d435f830104e2 0x207c402874f1042 0x1bd440b88db11fe) (w 0x1d0440c88d50906 0x217c38486391046 0x1d0446d84d90efe 0x18e441188170ec2))) (q (q (w 0x21442b8863088a 0x204a145c06b10aa 0x1a942bf8cdf05fe 0x12fc42b86330516) (w 0x215404280fb10b2 0x156436d408580d6 0x76c37d88910502 0x371c4228147001e)) (q (w 0xc9c67c821f154e 0x21640d382ff0602 0x206446a814301f6 0x207c402881711fe) (w 0x11143bf885f1f86 0x218c31c88230e82 0x14dc26f836483b7 0xfc3fe8449066e)))) (q (q (q (w 0x23fc46d829912ea 0x207c40288170e9e 0x3f0c40c88d50906 0xa2e31c88230e82) (w 0xb5c00788911ecd 0x384c5538dc7108a 0xc9c0ed8cf9043e 0x3f0c14582ff0602)) (q (w 0x18cc222877f10be 0x37c07d8859034e 0x235441187410286 0x201440b88ff1032) (w 0x13d44318639103e 0x76e07d8859097e 0x137c39a83ed0e49 0x1847ed421f888e))) (q (q (w 0xd0c40e88448687 0x3c10f844906ae 0xbfc0a58aa71b8e 0x11143bf885f0516) (w 0x3ec42c84bf034e 0x1d3c46d874101be 0x13644108779102e 0x218c31c88230ec2)) (q (w 0x2154035885703b6 0xa54307891083b7 0x208c40b874111fe 0x15fc66f863d05fe) (w 0x69c31981db0d4a 0x12fc42a806b10ae 0x21406f80fb10b2 0xbfc1938d58810b)))))) (q (q (q (q (q (w 0x87e137829483b7 0x217431e8c71102d 0x125c52181da8687 0x37341fa86ef0516) (w 0x15fc2bd886310be 0x23fc0d3849509b6 0x2014410892f102e 0x21741a1863d103e)) (q (w 0x215442b806b010a 0x2114031800e810b 0x51470c80f101d6 0xfd431287ad059e) (w 0x2b7c42e807d01be 0x1574733894110c6 0x69c04288650b02 0x111403588570c66))) (q (q (w 0x2160688a9480d7 0xcc20edcbc315b1 0xa2e183829903ee 0x8741ca839712c9) (w 0x1a641b784df09c2 0x195c33189710d36 0xa347ac43438306 0x38e4352859310c6)) (q (w 0x12ac00783430d1e 0x28ec07180e11afe 0x154c0a5808511f6 0x1334183830105fe) (w 0x2b321a1c0fb10b2 0x1a3c1b2c6af0afe 0x205c47f885d1ba2 0xbfc26688650c7a)))) (q (q (q (w 0x218a241c0fb10b2 0x2fac42f85a91056 0x1a442c9848310a6 0x13341a1885d1ba2) (w 0x23fc4028cd705fe 0x205c40f87210e82 0x21644a2863d1046 0x2bea1a1c86501f6)) (q (w 0x1aa241c307048e 0x113a1a1c8550686 0xae607182b90082 0x3784660858105c1) (w 0x18ac07d88590562 0x37ec36389f08957 0x8741338e6906ae 0x28ec5bc80e30306))) (q (q (w 0x170c136855311f6 0x261c6e782948b4b 0x329442f85a50e8a 0x9b46e8869d0b86) (w 0x6e407d885909b6 0x1b4c2ee46c78b02 0xcbc65d8c8d0286 0x85c3478693175e)) (q (w 0xa5473482ff042a 0xd02379c5531bf6 0x2b0c14b8a0f02a2 0x329456c841f07ae) (w 0x1114379885f0a56 0x6e426d862b0562 0x2de43a087610b02 0x23ec07180df04da))))) (q (q (q (q (w 0x210c3908a3b0306 0x3ec42c84cd0d8e 0x237c5bc80928683 0x72439b818b00b6) (w 0x5647428afb14d6 0x92c42f86d1125a 0x35bc32788630af2 0xac41a0885305c2)) (q (w 0x217426d862b04da 0x1ac42a83430956 0x38c07086be8127 0x261c5138dfb1b42) (w 0x217c2d287450e96 0x172c4ea84830e56 0x9b434d869d0cc2 0x62e2c081b909b6))) (q (q (w 0x1e5c42f8dfb1911 0x154c1fa85030286 0x37c071886310ba 0x24bc47d8a3b16f2) (w 0x21043908741100a 0x11140c58843107e 0x217426d826d0562 0x28ea0c5c1b910c6)) (q (w 0x1cf21a0c8fb18ba 0xfa47428f15140e 0x1724241872d10be 0x1a7433085cb13aa) (w 0x107e136869b16de 0x50c06f879710bd 0x1d0419788fb1d0a 0x107c42187610e42)))) (q (q (q (w 0x218c0c588530496 0xac422280930d42 0x217426d885504da 0x1ae03583430956) (w 0x185430e86572005 0x26dc027869e8127 0x62e2bd852b1b2a 0x15c42b683d70729)) (q (w 0x198c2208a550692 0x14ac30a861f0cca 0x3c463643438af6 0x9542eb8e7f0c12) (w 0x337c472842f063a 0x13340d386330afe 0x12ae3318394883f 0x7222d2c1590f9d))) (q (q (w 0xd241ca469f8492 0x1bce0d6842e8d8f 0x3eec31280f11d59 0x18cc0a58b170ff2) (w 0x1c262eb81ad03da 0x15fc392c1a70929 0x1e5e1a98dd28eff 0x372c091807f1c72)) (q (w 0x52c0e58b271bda 0x3c454285708f9f 0x2c5c3b1862511ce 0x14a3fec633035a) (w 0xdbc04681b101e2 0x1d4363800f00d2 0x48c042844100f6 0x72c593861f0cc6)))))))) (q (q (q (q (q (q (w 0xd3c007406991a2 0x189c14180f10882 0x1a60348b170ec6 0x1a42c887fd0f9d) (w 0xb9c38440698296 0x27b203dc42f083e 0x2362668663082e 0x107e4c58fbb0955)) (q (w 0xf341a980091551 0x16bc2d48aaf1ca2 0x203a255c2551f06 0x1c26351846f1a0e) (w 0x12aa3b1cefb0391 0x18ac6c088e50346 0x133421785d70afa 0x1c22255c2e10d42))) (q (q (w 0x1e5a384c46f14ee 0x48c6f9878700ee 0x133403d4787899a 0x1e5e58b8e2a80f7) (w 0x1d8e3b0871b0ec5 0x272255c4ab1add 0x1ff61a9802b004a 0xd7c0a383f900ad)) (q (w 0x1b7436f86b10dfa 0xb9c0344057819a 0xbfc6b54069897e 0x23c2ed8e39046a) (w 0x23e0f683950b7a 0x1cd4725867d14cd 0xc8c4b8808f072e 0x217c3e78f99042a)))) (q (q (q (w 0x23403489170316 0x113426984df06ae 0x9c405580a90896 0x12fc03580c5088a) (w 0x1d8440c80fb10b2 0x23fc46d88230e82 0x18f440b88630e9e 0x23e0a1885510ca)) (q (w 0x1b9c26f80e50895 0x51c37d86f90e5e 0x4c1c38b2f07da 0x23c02b80010036) (w 0x217403580fb0562 0x1d3c410877911b6 0x219431e881710c6 0x3e41ab8970811f))) (q (q (w 0x6400982930706 0x3840c180570036 0x215c13688fb1476 0x217425f806b011e) (w 0x1c844d380fb10b2 0x1de447f88230e82 0x1d3c40f88051042 0x219431e881710c6)) (q (w 0x93c036405790aa 0x66c2cb8f990be2 0x1cd4254885f07da 0x134c26f80690316) (w 0x33413880a90896 0x1d0441080c5088a 0x1d3c40f880511b6 0x1e2437186d7102e))))) (q (q (q (q (w 0x208c3b0886309b2 0x19ac02b814b0c7a 0x215407d885910ca 0x112a034c85d00d6) (w 0xe1c1f6873509be 0x400d801301ca 0x1ac15880690006 0x1d3c410877911b6)) (q (w 0x218c26c86c1102e 0x18f4411876100ae 0xd02034c85510ca 0x92c11f87270e22) (w 0x204c1978301060e 0x1d842a9806910ae 0x215431e88230e42 0x15e02b886510c6))) (q (q (w 0x137c63789ab0891 0x111403d406991b6 0x1b635280fb10b2 0x1ee35886dd0199) (w 0xbfc6e7814b083d 0x38403d80190526 0x215c13688fb01c6 0x216425f806b00da)) (q (w 0x208c3a0872101f6 0x1a9442a88650c7a 0xa4a02bc85d00ae 0x1ea036c07b0032) (w 0x2c6c56380a90026 0x28bc221835f0666 0x1de44978dcd092e 0x111423a863f1042)))) (q (q (q (w 0x13d44328859018a 0x1ac02b886309b6 0x524715408f81f6 0x37c4228a6f01f3) (w 0x189c199844b0f92 0x2164266897f0886 0x236c26d80c501f6 0x205c27a844508ea)) (q (w 0x219431e88210ef2 0x18f440b877f10a6 0x23120c5c86500d6 0x187c14982ff1a42) (w 0x25fc00880190886 0x2164062807b099a 0x13d407d844508ea 0x236c15c8ec10e82))) (q (q (w 0x18f44118721102e 0x215c136886509b6 0x1ac02b808f0316 0x125c3cb405790aa) (w 0x238c6e68143108a 0x1f43df87ad0c4a 0x157456f872501be 0xfd426d84450b02)) (q (w 0x3ec42c870910ba 0xf435b408f8562 0x62e1af8059089e 0x1c7a0cdcf970895) (w 0x62c0cd42358036 0x92c11a84db11b6 0x275470587868317 0x140c69f88450286)))))) (q (q (q (w 0x1d5c3df87ff11c6 0x2164062824b0316 0x218c1fa84db01f6 0x1c2442e808f10a6) (w 0x218c06280fb10b2 0x23e03580570562 0x1a740c18a3113e1 0x237c46d88ff056a)) (q (w 0x6c7d3418b89b6 0x2a40c5877100f6 0xfd42c088f101c6 0x3ec42c870910ba) (w 0x215c1368863018a 0xae6054807a8317 0x92c478823501c6 0x1c2442e818b10a6))) (w 0x218c06280fb10b2 0x2154035808f10ae 0x8f80ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,220453289377796),(37,126457663250575),(38,74357498236005667501695111),(43,1139547060670201943),(52,15237420480282560208900),(53,1139537711398051860),(54,762596453855854163665126309894),(57,1121523314164293729),(61,378313914779222020),(62,75264155684703895750516887),(66,990909028627644563),(70,139103120875733),(71,1139542662623690839),(72,11342110805),(73,1720513061935964326),(76,13134536697924198768681),(89,15827531609519291531283),(91,9335160511064878760114),(95,100067639189659),(96,117661972979867),(124,1139531663681945745),(125,16979255381),(131,549492487162134560),(132,9224371956933029675195),(136,7674638250120938897544),(148,1004423673317326988),(150,549499633987674182),(152,8389599342),(178,27716960366),(195,1085494516071653521),(201,76472970819332340091977876),(203,10846928735012546469897),(205,103366625956779507637600260),(224,77380587633869427754893521),(229,16980091054),(232,92914571714612),(233,6936791021115759992980),(234,6936791021115222950025),(235,8597029514596345782420),(237,5050929130352703849243490825650342),(245,3800484193329906098198),(254,633901773859710819173389476008),(269,1396146124410445839),(271,1387141674538803220),(273,105015844151468),(274,594274089346039146732810502280),(279,9335174032859279851704),(289,1085493419445690537),(290,544968543280824337),(304,23689920544),(306,16980336855),(307,1071984270166769830),(308,229253879308365),(315,1531292599561494613),(316,14646976032994075500562),(323,8707709976289488437393),(325,11807303344999421444116),(326,202317723697199),(333,8855464076159572877366),(345,1085497268072390852),(348,378315014492176388),(350,74659729681894428019957924),(358,855785096552431766),(362,1589797059492610056),(373,9335174030110769184956),(374,15385134029617613914138),(376,1135011022027194523),(378,8191174119527472611470),(380,1153058409375260853),(381,1108009767241474203),(382,5071174397523272421231499501068471),(391,4575067281746565644332),(394,626473529050466816413817823404),(399,1441184868859117585),(417,5132071145447509560596275303620756),(434,7647104796718796656057706303119415),(435,463918594066366471),(444,1711436585126035509),(452,252558206272996199300352745478),(453,1567320846489067599),(454,224306412503116),(461,1085497268072390820),(466,1010274538049956106891910897742),(470,224851335888900),(478,990912325283381388),(481,114859316620739711664037924),(483,1022641839666008240276313333830),(485,126941269766614630185615374),(487,62568921720526574835605640),(500,1837530776884428881),(504,1139540462862303411),(505,12987070831176427241489),(509,62128917282833),(521,7748447747163028619411),(534,1153058409308151977),(535,1153060609002799278),(552,633901471333153050184327495884),(554,1153058409375523029),(556,833265998501306502),(557,563017030878855200),(559,999917878962077846),(562,4612194984565083340848),(572,13577312604387119964193),(577,508936998019768340),(583,1008928926440472731),(584,423371353878822932),(586,15238055567002373464151),(595,3542193746401240399948),(597,626472924403044521917212426388),(598,4575211414528975290444),(599,1040432131183337607),(605,463924093772029993),(618,11363464594523139973161),(620,1819630178901860384),(656,77379554490087314904318097),(660,34155733378734739530481672),(664,626466274536057191738836697236),(666,454910295165706260),(682,77380439942792452984569952),(684,12483657775),(685,1612356293946564646),(691,4612235516959112167456),(695,76473745654667421699965096),(697,1531292598487621709),(722,107605761626495690752827433),(732,8449626711987856973988),(733,9445872497405053059246),(753,9334881263145949929620),(777,237502699683890),(801,544961945942671368),(814,1860055372157902903),(823,1477234009259409416),(828,1711436585126035516),(829,37783433323425291303231529),(830,222105442885678),(836,210564866080828),(842,8191178622027588354190),(847,1333088032106094600),(857,229254349103124),(858,216055242866692),(860,218254266122244),(861,8818584118607547416748),(862,213858904293420),(863,222652312633348),(864,3318039),(865,1130507972356915350),(866,636377351706831180215142916232),(867,1031444175731146949),(868,3579082725450534387744),(869,9445746396615621009568),(870,4612100396326377136148),(871,508966136889966640),(872,62128246087728),(873,8818584112558756855958),(876,15827545120318173642771),(877,216057927548972),(879,3252501),(880,1603338098971279396),(881,3318037),(882,3350805),(885,3252503),(886,8191178622027588354193),(887,544997683829129248),(888,3350807),(889,77380587593332082769060007),(890,3318043),(891,3350811),(895,1477231810236170308),(896,3318049),(897,3350817),(899,3252517),(900,9335174024612942618772),(902,1121523315305283753),(904,3252519),(906,8560320698774942154901),(909,3547433),(910,3481897),(912,3547447),(913,15680227885003563122702),(915,217707194990636),(916,213861052039244),(917,222105241501740),(918,224854020571180),(919,216060075294796),(920,4575224926977527496780),(922,222657145061452),(924,270245118056103968),(925,37783433282875301464145940),(928,3547445),(929,4169419054460850004009),(931,13134568224770857803817),(934,508963389050380329),(935,227056735150159),(936,218259904036963),(937,1441214007192395808),(938,8523251547150365327510),(944,3547457),(945,130868175544350745624223752),(946,3252549),(948,3252551),(949,3285319),(950,3318087),(954,34156213124710336557350944),(955,3481929),(956,3514697),(958,224307217989731),(960,217709342736460),(961,229256362475570),(962,231455385731122),(963,626470203840253964546456322193),(965,3318111),(966,9445872508950864920789),(967,33853465129440271045066768),(969,1153060608197533870),(972,7464535870769364074423167623200816),(974,1153058408234655928),(976,227056735281246),(978,188574633566295),(980,828761848916811924),(981,1544791301734981670),(983,3726679203736405581904),(985,66524480405536),(986,34156213174254881670037540),(987,192970331111500),(989,15385039458423552778281),(990,762589200042650530362150666244),(993,1531305793096949828),(994,139102718173331),(995,1711436586065731629),(996,1477234008655208465),(998,68915560935102388437680265),(1000,563012082606710825),(1001,8560329705973257527462),(1003,115466436739913713867169852),(1004,3449189),(1005,3481957),(1008,2941225),(1010,3449191),(1011,3481959),(1012,1612350795918647366),(1015,8560329705973257527465),(1019,210014909112367),(1020,1040432681274671254),(1021,563012082741321815),(1022,68916446482411162749247630),(1026,3481969),(1027,5192923328738667936555834258661536),(1030,227057339220018),(1031,633901773527669425848832401556),(1032,544968543952085012),(1033,8120664096),(1034,1657393389933207569),(1037,544997684566949905),(1038,66528037044241),(1042,6789217068525546537093),(1043,63777626210742464689619076),(1046,51682885427222),(1051,8744698052668633661508),(1052,4361173682034490242070852326752391),(1063,131951059804241),(1076,2250741493062791380996),(1084,8191174121176740053134),(1086,1153060608197492910),(1096,95119098388615),(1107,4990064567963310287404147288637574),(1116,8458666062552179257257493067538452),(1118,14094969864054763257903),(1121,188023401332823),(1122,1139548160517644476),(1123,101167217877125),(1124,9076653869361651949718),(1125,846777897163497605),(1126,25636610142),(1127,1873545276493692935),(1128,9335178527112722571438),(1129,37783101318059662709833774),(1130,3416421),(1131,1607847196761096272),(1132,108313439240333),(1133,3383639),(1134,3726625146244474109972),(1135,3383607),(1136,3416445),(1139,1071984270166614182),(1140,210014909112423),(1141,990909030103941189),(1142,170432557146134),(1143,227055459819542),(1144,53332152868886),(1145,1535784102480240678),(1146,117107988676740),(1147,623994323909329235074650570885),(1148,77380587570808037050065044),(1149,170427993726998),(1150,16980353230),(1151,3383679),(1152,3137917),(1153,62871189996858036395802760),(1154,4612194984565821636688),(1155,1032519373351505834276999733268),(1156,8744711522236567945300),(1157,1153060609405583580),(1158,1612349146651205702),(1159,3137657),(1161,2891897),(1162,1153060609606852813),(1164,209460992016416),(1165,563012082607030357),(1166,3137889),(1167,495449291633590304),(1168,188571948974100),(1169,27716960350),(1170,67076518019104),(1171,197369250111510),(1172,1391668913397735465),(1173,3416405),(1175,3514721),(1176,1445708812874547232),(1177,7220817623877866079342034374049838),(1178,20737130544),(1179,210015110414430),(1180,3449173),(1181,3136252766445698842644),(1182,1121520016703504534),(1183,229254349103172),(1185,29319845709414273399390228),(1186,544965795038658580),(1187,4538250364688819142700),(1188,25636610158),(1189,228702445502496),(1190,1040449722765156487),(1191,3137857),(1192,8120565792),(1193,60479448154144),(1194,2629943),(1195,1112492474403037332),(1196,544965795038437381),(1197,1531279404817883156),(1198,1387138925356941332),(1199,210014103650355),(1200,1724940787072729168),(1201,9445872508951536042172),(1202,3320765255823988736044),(1203,7932928714643804070023),(1204,1153058408301519029),(1205,103366442524819),(1206,959370087072440467),(1207,117110136283270),(1208,1720513061868585126),(1209,1013430876867567764),(1211,1153060609606779061),(1212,9445872497403912134830),(1213,8117540287062857785477),(1214,210014305050718),(1216,121510666346702),(1217,14832804046),(1218,105015844151461),(1219,3416373),(1220,9445872508950931939516),(1221,1153060609002676412),(1222,1535760461839237140),(1223,1153060607593504956),(1224,15101305038),(1225,14094924823110485860390),(1226,8781695141206178586793),(1227,1139511873076895892),(1228,828762948495548566),(1229,1139527815995498665),(1230,125352715100269),(1231,3514709),(1232,138544975421525),(1233,9445854497302006636713),(1234,1153060607592603709),(1236,3088705),(1238,3383655),(1239,5132024103121443089840328007811204),(1240,950360688727212182),(1241,25636356147),(1242,77380587521269540660576461),(1244,9076626847213997441172),(1245,508967237341282352),(1246,24764170350),(1247,463922442357063727),(1248,7932928714643804045462),(1249,270246217567748128),(1250,201766424133708),(1251,563017031751532604),(1252,270245118056071188),(1253,270246217769025556),(1254,208915598639164),(1255,208915598770236),(1256,563017030879133756),(1257,4612100382582146220070),(1259,186923755470933),(1260,136901613240372),(1261,115461677146726358398419094),(1262,74356280539203979342659716),(1263,4612109407375734775863),(1264,27649343520),(1265,1062977070576205924),(1266,4706086072895540253909463344054357),(1267,216195324652552200),(1268,231453372358724),(1269,463926290647785513),(1270,1126021967399051474),(1271,9076816018191838306482),(1272,188022998622278),(1273,74357793388417197140197542),(1274,563000536660877332),(1275,33854018585810625662386222),(1276,5192923327529889708908190853595304),(1277,1387141674270367780),(1278,23019364446),(1279,68725785681990),(1280,68725987008582),(1281,626473226597592430477972045996),(1282,1333156202632519718),(1284,186930197921877),(1285,8191178623127905370262),(1286,3449175),(1288,4501514517374181236806),(1289,67076518240326),(1290,170434436194342),(1291,3449161),(1292,31133418946813199999303688),(1293,70126147164368727669645445),(1294,3137847),(1295,549490835277103142),(1296,9664012297),(1297,3320765255821304053764),(1298,31131795439656287464644612),(1300,9335097462319832735908),(1301,76171182117838041390874820),(1302,828762948898160788),(1303,207264250781766),(1305,414377900331532296),(1306,3449129),(1307,13209264933140576002086),(1308,1387137825308483604),(1309,170427993727014),(1310,12147925126),(1311,1121496921522806845),(1312,9224412492627606724791),(1313,25637642334),(1314,10920927384338698674214),(1315,74355948497810652302508182),(1316,1139511873076895877),(1317,208915598770268),(1318,77379554490089513927573649),(1319,14020088513049064480837),(1320,846777897163571333),(1321,846777897297813668),(1322,1040433780048076967),(1323,1477242806694625288),(1324,1031425482020004013),(1325,1121496924677243028),(1326,1477242806694625348),(1327,940942028867029695485570678852),(1328,12685058222),(1329,1477236208819634246),(1330,77380587593332631719747760),(1332,3984951637365066612804),(1333,10920981453922841731110),(1335,1040432131183337622),(1336,1121499673590669445),(1337,92370050818182),(1338,828761849185280148),(1339,1139547611097522392),(1340,224857711657009),(1341,1121499673590669476),(1342,1121500773102297238),(1343,9335097462319832473764),(1344,207264250519590),(1345,1531277205324800068),(1347,3210048751039303434262),(1348,13826097307),(1349,1153060608667197628),(1350,972894631594008597),(1351,8560320698775009263749),(1352,10920927384338228887560),(1353,117661570228391),(1355,7674638263316085088398),(1356,1711436584052031539),(1357,72845455256526777146785932),(1358,1031445275444158597),(1359,963862685744357416),(1360,9224480046622218576019),(1361,945856537129287827),(1362,14295687315),(1364,633900564823228747904940826758),(1365,1711498158918041660),(1366,14020088513050473963580),(1367,76473745654672370307825840),(1368,990912327162527892),(1369,486444291670638677),(1370,9076811516241478590614),(1371,1333091880732508167),(1372,210015110307927),(1373,1121523864994226360),(1374,990910679572062229),(1375,68010194893611054185111712),(1376,972895731307806868),(1377,9076843046387410083975),(1378,614087176374680818892150145172),(1379,1477242806694608904),(1380,9445872477612233072813),(1381,563012083211083824),(1383,1720442135448969310),(1384,197369921331294),(1385,9445854497301537136824),(1386,24763564064),(1387,1121528813870391480),(1388,1121523316177813670),(1389,4726373431238916359465472586301590),(1390,1607853794636169276),(1391,9187518997881305768086),(1392,74357239914028594649227462),(1393,9076811514592278274246),(1394,972895730301067411),(1395,186923755413524),(1396,1396146124611772457),(1397,116562259910788),(1398,77380144799408473029337248),(1399,9076694401758298259591),(1400,131957435981998),(1401,8117414164280978440340),(1402,4095641104608263618604),(1403,8781695141208258961583),(1404,1022421581367271574),(1405,270246217769156628),(1406,959367338091946117),(1407,1657386792527913008),(1408,1612356294147891270),(1409,42540427931314017858198407803970224225),(1410,1139547610023649464),(1411,9445746394416664912032),(1412,9076870067985173766183),(1413,9076838540034976899143),(1414,9076838540031285583911),(1415,1121523316177961144),(1416,1080994217999302821),(1417,8781474434586324025489),(1418,9076843046387410321519),(1419,1040432681274720431),(1420,68727597662268),(1421,66526762426390),(1422,77380587552798587014054061),(1423,1139534415213011077),(1424,8389599326),(1425,1603389776018030628),(1426,846777897163235461),(1428,5192923331761462132468469508546741),(1429,1080990368634101844),(1430,1022420481855627428),(1432,1022418282630906004),(1433,1477224662806372369),(1434,8523224525002509566087),(1435,596758434119240263244606505128),(1436,8449437547608159715461),(1437,9076874545743393079471),(1438,9076626847213997645974),(1439,76473819184913246393303190),(1440,1612349146651205670),(1441,8523251547150365401238),(1442,131951059410985),(1443,9076816013242291151026),(1444,229253879201812),(1445,8117414159882596286597),(1446,1612345298226176038),(1447,1139540462862303355),(1448,1139531664621265005),(1449,1080961229026295973),(1450,6494006103054195196039),(1451,1139511873076895878),(1452,16107307089),(1453,9335065929974743187604),(1454,9076870068535266418886),(1455,4612194980716322717732),(1456,77380587633865579531305157),(1457,1130533264211607716),(1458,6247616059698279057990599152410644),(1459,1135032458745126981),(1460,125355601207437),(1461,114852565098909483380678705),(1462,9445872497403442348204),(1463,25636380763),(1464,9261373529272213880982),(1465,13208364209366676987945),(1466,14429888659),(1467,37480722248671019093557292),(1468,170430141227027),(1469,1697879602057478152),(1470,1531277205727518788),(1471,1585320401255964704),(1472,77380587052828650168033321),(1473,1080995314088083621),(1474,4888635188481643205669913334481065),(1475,1026918033095172228),(1476,13208332681418425950249),(1477,990910679573217461),(1478,1139529467276443829),(1479,170432557146150),(1480,1040432131384615062),(1481,13134644792563942072388),(1482,1711436585461653564),(1483,68916889244808477129744544),(1484,208915598639163),(1485,564567156693371961605902041236),(1486,229256563884124),(1487,1711436585461653596),(1488,210014908588079),(1489,210013029539887),(1490,9150431836806961201300),(1491,37480832969667857997201452),(1492,37480832969669508069965873),(1493,1720545485649223727),(1494,13134568224769045602309),(1495,1153060608063275196),(1496,1711436584051941421),(1497,1878056576125411405),(1498,1612345298024325127),(1499,1878069770869022805),(1500,1612345298024915023),(1501,1603340847884836932),(1502,1603336998922854436),(1503,25636356155),(1504,1878057676241018957),(1506,990910129817288852),(1507,1153060609606778989),(1508,14094897806459651350560),(1509,124826203052176780638437413),(1510,114861087508179586625601596),(1511,1477234009393643528),(1512,108312969494662),(1513,216060074876946),(1514,1333088032240345093),(1515,544961945942654984),(1516,74357461157846294518218887),(1517,990910129817288885),(1518,9076766462650871070886),(1519,972895727079120967),(1520,9187491976833297457287),(1521,210014908981327),(1522,25636487227),(1523,2941049),(1524,1085494518219399313),(1525,4464566959640202780692),(1526,33853944789827131569438764),(1527,33853944789827131569438781),(1528,15053047628335000698926),(1529,175930249535520),(1530,222105241526313),(1531,8892375605650314944687),(1532,68916889244796382031970464),(1533,115455884166449796097622060),(1534,1139540462862303419),(1535,31133566412661804285370376),(1536,1477236207812411397),(1537,1085498917339480236),(1538,886432171481282684980134993958),(1539,999917878961037335),(1540,5192923330552536312854939442921660),(1541,7674638256168252850309),(1542,8412688192243149996164),(1543,1085481319381696648),(1544,9445872508951535780027),(1545,9076883578782177681577),(1546,13134644792563807584292),(1547,8043753310768959438996),(1548,222657614962764),(1549,217709812637772),(1550,1121517267924459668),(1551,170434436194357),(1552,1139547611097309365),(1553,9076626847213796114471),(1554,1080987069898653895),(1555,70126220933327874010955926),(1556,1878069770600489028),(1557,72845455265533976401526924),(1558,270246217567698966),(1559,1711436585126035547),(1560,609136625549358428175966994566),(1561,1139510223473770644),(1562,1589821251701473300),(1563,3579091739247865233428),(1564,8523395679932774531204),(1565,8117490733720645304465),(1566,8892267488468502978700),(1567,959367887847833774),(1568,6493974569610130817159),(1569,37783101282034714451288105),(1570,12987985061900917964832),(1571,1603350193599430733),(1572,130307430326404),(1573,812187196989031197201966596102),(1574,1396172513025081391),(1575,1612345298024800335),(1576,16643711061),(1577,563012082741067814),(1578,1711436586065690677),(1579,544988887400448032),(1580,563012082607071317),(1581,1585320401456857105),(1582,727939573918184966781059522583),(1583,9335178533710866424028),(1584,130300248989713),(1585,619044376919506660841263349906),(1586,9335065929974743072916),(1587,9445872513900143747292),(1588,62129319952471),(1589,9335137996365679403184),(1591,227055460081686),(1593,3579091739247999451158),(1594,1603411766250586180),(1595,7010591510958125006983),(1596,131404995559591),(1597,626472924403044530715452932264),(1598,74357424381469331744276614),(1599,9187514495383337353363),(1600,34156213124709237045723168),(1601,93091014622874453569339398),(1602,68915560935102388437680260),(1603,9335178527112722612397),(1604,7464206539423253271344979938164740),(1605,8892375604550803300525),(1606,9187550532977523703905),(1607,3800484194429753286741),(1608,1062977070912282788),(1609,9445854497302611009720),(1610,1121526065091354820),(1611,6457112614906776092808),(1612,100615448576132),(1613,12282159236),(1614,9076770979996407218326),(1615,9187519006128649724039),(1616,9335174032860353700024),(1617,732916120596930428262515286052),(1618,1121527164602982497),(1619,1153058409308528824),(1620,1720442135448895567),(1621,37480832969667857997201445),(1622,62129319977047),(1623,33249260510085932839911446),(1624,9335174030110769250488),(1625,454917444138729492),(1626,175929444081696),(1627,8191322751510926254246),(1628,1035925232349929606),(1630,9445872506202488479932),(1631,24093081710),(1632,9335174032859749687509),(1633,1031425481885761669),(1634,7969961830873688367239),(1635,1837521980522930254),(1636,1603340847884836900),(1637,1040457421158785193),(1638,25637544061),(1639,66526628192324),(1640,66524144902182),(1641,945896818532990976500565655612),(1642,9224480049372071608498),(1643,1387141674270367764),(1644,990910679573217413),(1645,139102516609205),(1648,67103352950426848959185046),(1649,8302034753247350751377),(1650,9335174030110769184952),(1651,188022327271431),(1652,8523368657784919343254),(1653,70126147164355531113824388),(1654,71637304411861567680061588),(1655,544996034964373574),(1656,1950091627557437460),(1657,2924853),(1658,9076770979996205965462),(1659,1121518367436087446),(1661,1153058409375654104),(1662,9335174021313602404500),(1663,972894631594926228),(1664,175928370339857),(1665,1878068121399910453),(1666,1153058409979633880),(1667,1153058409308528856),(1668,9076798002144061571207),(1669,9445746397715736666272),(1670,1121518367436087431),(1671,609139043437913678975786860679),(1672,9076838537839242788999),(1673,1121528813937500375),(1674,9335137996365948010660),(1675,9076770979996205637767),(1676,34156213174253781957345348),(1677,1153045214564942040),(1678,71335183677961894706487477),(1679,42540427931310390674857142852433633428),(1680,1139543212782297220),(1681,197366028582950),(1682,74357129229057803783684231),(1683,986407079945396372),(1684,1130525566757953671),(1685,68727597834343),(1686,990910679572709523),(1687,138554573168781),(1688,1657386792527716400),(1689,9445872495206566863053),(1690,202317723713553),(1691,1135039063399170237),(1692,9224385468831423414426),(1693,842272648067317908),(1694,2695489),(1695,1657386792661942313),(1696,636377653938286083874718392489),(1697,188023401357399),(1698,8892253978219376681096),(1699,1139543212245655733),(1700,1139529467276443844),(1701,1062977070777794597),(1702,77380144848956864486310063),(1703,609136020754362200886062203014),(1704,6494042131851214160008),(1705,9076798003793396162710),(1706,70126220762173494038659208),(1707,1657454962584191024),(1709,9335137994716412084412),(1710,7932955736241568268438),(1711,623994323909329235074583462020),(1712,15385134050507932082197),(1713,9335174032860353724600),(1714,126457663250599),(1715,9335065929974743187652),(1716,8523224525002509721750),(1718,6247591281854808555426213886599188),(1719,1139547611097522360),(1720,1139548160517439581),(1721,9335092936727086907542),(1722,98967322140813),(1723,846777347407683732),(1724,1031424932129874068),(1725,70126147164367078200475797),(1726,563003283426680870),(1728,77380587593334832286630057),(1729,10847144912193109417993),(1730,886464203846024866999950450725),(1731,1837528577726980174),(1732,9445854497302006997205),(1733,71335183677961894102401192),(1734,1139532216391082190),(1735,13209264929289064030255),(1736,13134545706772720951337),(1737,1711543788650840109),(1738,1040457421293019305),(1739,1842018980395655174),(1740,959366236768223379),(1741,139103053717710),(1742,27204041017110589860069415),(1743,132503634845865),(1745,3800484194429417340950),(1746,121504424468540),(1747,1603336999258464292),(1748,139100570427539),(1749,1603411766250586148),(1750,66524144877606),(1751,950360688592978068),(1752,9335097462319832539309),(1753,762647537982319881949832167444),(1754,131957435777167),(1755,1477240606530576454),(1756,1153060607929073880),(1757,130307430326407),(1758,1720443784515035223),(1759,11678351515),(1760,193520556802065),(1761,131406002446470),(1762,222660030251014),(1764,1121523865061089449),(1767,1153060609606721597),(1769,1130524467044843668),(1770,1337625720956575782),(1771,9445746396616225054880),(1772,71939646596753318401589398),(1773,106398090135934631448010784),(1774,111225750706035704868872240),(1775,116561924366501),(1776,1139547610023633080),(1777,140754468642997),(1778,1139534415213011092),(1779,1616859344019447902),(1780,9224493560170953719986),(1781,1878069770868924493),(1783,1040433780786299047),(1784,9445818463007429484711),(1785,8117526762517664243845),(1786,238047958835238),(1787,1950115267191676969),(1788,8301732974134400450693),(1790,1153058409375260841),(1791,8301967182756507205777),(1792,9335083949870810767524),(1793,140754468692149),(1794,9224480048822248685746),(1795,8560329707623531487365),(1796,5192893616968946859784893688610984),(1798,1153060606586691772),(1799,1153058409308160169),(1800,121510263562405),(1802,76473782489603824617488516),(1803,29319882602901320300142598),(1804,70126220793698691430146184),(1805,71335183677961894102442152),(1806,30528992813381748808515604),(1807,633900261816965561004399952032),(1808,125358352932996),(1809,128106796458149),(1810,1612349146651205719),(1811,9445872508950931742893),(1812,188023401275414),(1814,1878069772278210637),(1815,234198726703366148),(1816,9335097462319832473769),(1817,7010555477762455486575),(1819,12544348980005004877844),(1821,9445818456959444689056),(1822,1657386790648406055),(1823,1139534415213011140),(1824,7464233777429770628539699872514124),(1825,1711436586065559597),(1826,11438233373679022391314),(1827,210014103625815),(1828,8302034716959037333646),(1829,3505273228957730586668),(1830,25568968752),(1831,123709689569425),(1832,1022438075987951764),(1833,1585320401457225760),(1834,9335174030110970544343),(1835,9445818460804647592017),(1836,29319771904421380357472300),(1837,1121522215793647785),(1838,9335174030109896794296),(1839,119311306784854),(1841,1121532109115932726),(1842,762659319474213650280250245124),(1843,1139547611097129129),(1844,30829305680793252013326340),(1846,136903760986196),(1850,596758434119235748101247860910),(1851,6247229764068414440926157362839558),(1853,508967237542723632),(1854,1657386792662081584),(1855,72846340961463739788607638),(1857,999917878961954963),(1858,11363649242107862130708),(1859,11363649243207575085076),(1860,15680196388944639074345),(1861,8560118009301034123397),(1862,1153060608667254963),(1863,1067474069577007252),(1865,67103352950438941372235908),(1866,1697924137312157775),(1867,141304224751712),(1868,22951944271),(1870,28715198291620080034103340),(1871,8560329705974398263431),(1872,234199826416320516),(1873,1783478785128718412),(1874,11363685274753373192237),(1875,3320796782121629925382),(1876,77380587593330983257538729),(1879,11437481281890053185586),(1880,563003285574426679),(1881,1396172513025105961),(1882,1657386792192319536),(1883,210015110439015),(1884,139103322218702),(1885,1072086299380477690907881259014),(1886,28715419661567709145317420),(1887,116561924366485),(1888,1540282755446136851),(1889,819750800968704151),(1891,8191250685120124027015),(1892,37782363340203724858834988),(1893,51177306289147568795227908702914912262),(1895,9445746397715535364256),(1896,66526762164262),(1897,9187491977934352736390),(1901,14094924823110485860439),(1902,1697913690206429225),(1903,1603336999258267693),(1904,224854221955118),(1905,227056064118871),(1906,4612149935921942667312),(1907,1697913689065578537),(1908,13134545706773861802025),(1909,10920711208807335788549),(1910,1540287703248461831),(1911,1711436585126027349),(1915,66527366406166),(1916,3136189716049103593478),(1918,33249260523574189116170278),(1919,4612149942519012433961),(1920,563012082740944949),(1921,309518561313305554164793163820),(1923,4612194981816908390492),(1924,6973432271944817483812),(1925,1612350795918647383),(1926,210563389702231),(1927,8892344070006422151300),(1928,197370726719591),(1929,1481746407194632240),(1930,34156176249234388490338350),(1931,209463743840341),(1932,4612235516962333753429),(1933,563012082741321798),(1934,4706083584322330994628697534021797),(1935,209465354494039),(1936,11363649245956354228265),(1937,4612235519711112560688),(1938,563012082740985904),(1939,1387177408666705956),(1940,1720442134777831503),(1941,1531292599561445461),(1942,188023401308247),(1943,33853944789819433645621292),(1944,2140043011473245519876),(1945,1333121018059104264),(1947,217709678354508),(1948,563016481458987089),(1949,1013427028241186964),(1950,1657386791655301168),(1951,143617668984422448746939432964),(1952,1657386792527724585),(1953,175929444237353),(1954,1711436585126060123),(1955,1711436585125765173),(1956,117661570228375),(1957,1720443784716410974),(1959,175929444237357),(1960,175930249977901),(1961,1657386792661942317),(1962,855785096552456327),(1963,12986944723789992796192),(1964,30829748429675369062522886),(1965,180326282944580),(1966,14094924823110485860422),(1967,1720571877821046854),(1968,1031427681043259561),(1969,309517956776577237111638802478),(1970,116561924366483),(1971,12819292332),(1972,7464689339363120663672111969443860),(1973,58488547110658666822460959487942819872),(1974,1477295581440581649),(1975,14647106637931078631428),(1976,15975150614050240872489),(1977,93694924107839907586686980),(1978,116561924366473),(1979,1531274456545263621),(1980,13577312588992682000429),(1981,229254953140309),(1982,563016480385048636),(1983,1585388571379499040),(1984,14647097629632178044934),(1985,74357830281905344559308966),(1986,319784162389303300),(1989,15089828495700107870212),(1990,1531276106215891012),(1991,210015110160455),(1992,1720563082533199951),(1993,229254953082900),(1994,9335178522163913654445),(1995,243207025671061508),(1996,1387164214124494893),(1999,8301958174457740820620),(2000,9187586560124268249257),(2001,1711436586065633325),(2005,14095024016102748201013),(2006,12618906059738542538759),(2007,76473450434700800018735264),(2008,1013429776953229457),(2009,1711436585125773371),(2011,66527366463575),(2012,123710025187532),(2013,9335137992517053178016),(2014,4575224926977527521358),(2015,1657386792527724561),(2016,1720550987703746607),(2017,1387164214124453908),(2018,74357498236005667501957255),(2019,208915598770235),(2020,100615448477828),(2021,1333091880732368901),(2022,224308627095628),(2023,1837678660996923463),(2024,10920963408737201324040),(2025,1477240606329192516),(2027,210014304976943),(2030,13429788191944442880044),(2031,1783494178157273166),(2033,815244451219734582),(2036,9335178533710396661980),(2037,1477228511097069575),(2040,121510263562372),(2041,4612235513113439019068),(2042,75264524646616316440338529),(2044,8389320783),(2045,563003285909987388),(2046,70126147164364328347664516),(2047,8560320698774942154884),(2048,3023169),(2049,115461492616243473594761338),(2050,194070581051477),(2052,1878047776340869125),(2053,70126220762169095992148113),(2054,549499634591768614),(2056,108202661326193491427246103),(2058,77380144799410672119685280),(2061,13577312605487772336145),(2062,175929444540433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695793 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149472887d51645 0x10bc3798bf7092a 0x31ec42f8159099a 0x21542228e6710a6) (w 0x1ac062870910ba 0x3ec42c857d0d42 0x23c2558057011e 0x31407d885900ae)) (q (w 0xf8c7a0405780d6 0x92c127884680d7 0x62e19186c2811f 0x14a11ac0590d7d) (w 0x14e1b7857507be 0x36ca1a0c0870139 0x107e34d89b30cae 0x1692225c0c5120d))) (q (q (w 0x319c34588a90b26 0x1eec06288ea889b 0x3eb45114495920e 0x6c19b80691d32) (w 0x3c843dd829904e2 0x1d0438d881902b2 0x18f440b88db1046 0x1eec55e829880d3)) (q (w 0x12a63968bf0866f 0x359a036c06d19ad 0x24d479044ab86a6 0x16f61368f208abb) (w 0x1ac625b84170875 0x16a435bc577166d 0x186431382ce8daf 0x4dc247813e8dcf)))) (q (q (q (w 0x10ea1e7c089079e 0x123e3458cd91892 0x2a42379c62f1cc5 0x152237ccb4d0fc2) (w 0x16a4658871f886a 0x1864323848e8e4b 0x198c363448f8c2a 0x319a323cc671d52)) (q (w 0x175421a86c70cc6 0x29dc2d48ca5192a 0x125430f844c8eff 0x206446a88230e82) (w 0x11041998746889b 0x1a4c3c4c61f0b26 0x31422682ff0d1e 0x113640c88d5120e))) (q (q (w 0x187c3088dab18bd 0x235425f84951e42 0x1e24347479782b2 0x3143cb82ff197a) (w 0x1e2646a84bf120e 0x1e223cbc61f0875 0x1eb641188190e82 0x2d923e7ccf30531)) (q (w 0x1e223f0c441018a 0x6345a64789930e 0x56c19f853c9057 0x367c6a681f282b7) (w 0x16a430e86651c62 0x389443048478b0a 0x23e42d7839491c7 0x3364255478d8f1a))))) (q (q (q (q (w 0x211c32344ab897e 0x6bc1b785748c8f 0x187468e48478bb6 0x319c65889630ade) (w 0x12aa2b7c5830b52 0x187c6b348e58c3e 0x32f43478c4911d7 0x245e15180db1223)) (q (w 0x24b66f082b105c1 0x187c3a08dcf0531 0x16bc66484ab0fbe 0x3a22255c1590b26) (w 0x320c21d873d0666 0x32f462f82ff0c3e 0x3ccc51281c4926b 0x27c3a08a210526))) (q (q (w 0xac17f83dd0fbe 0x14646648011004a 0x164c2fe8c490d1e 0x23e4632861f07fe) (w 0x123c3268cfd0f1a 0x1c640ac846f097e 0x7221eecde10f12 0x245a2fecb451442)) (q (w 0x34cc472478d897e 0x33020e0c4bf0382 0x160c63388f98c2a 0x347c67e4941897e) (w 0x1ac24bac46f097e 0x23aa358c66316c2 0x12fc65e868f0a82 0x187c48a83948a83)))) (q (q (q (w 0x23e2475c6c71ace 0x11bc25f868f0a82 0x23e67138b6c8a83 0x236c2228a9f1185) (w 0x37dc437863d102e 0x12a24bfc63d1046 0x1a744f883c5043a 0x3e6426d8a3b177e)) (q (w 0x1d04390826d12fe 0x205c47f88db1046 0x136c7db497f8c7a 0xa2402b8870934f) (w 0x394360867c90e3 0x3eb458d80a900d2 0x1334483842f042a 0x136c40c88230e36))) (q (q (w 0x18f440b88db02b2 0x17844bf89a710e2 0x21bc266844c80d3 0x22c2034c63d00d2) (w 0x1a445489a700ae 0x8e419740698512 0x11366f1885481cb 0x16c799406980d2)) (q (w 0x174c3fa86b50db6 0x1a745408e99043a 0x20ac4778ec101c6 0x26b446d88230e36) (w 0x18f440b88ff177e 0x1a7e02e869e8ba7 0x241c34580c51ba5 0x21c606c88548feb)))))) (q (q (q (q (q (w 0x181a477cfcb0335 0x140c3d983e3046e 0x26ae201884492ff 0x181c43e82571089) (w 0x170c4bf81451356 0x1f8436384db0d2e 0x20843a088ff125e 0x16a431e8823102e)) (q (w 0x319c33186570c3e 0x21fa303c96305fe 0x136c4b186d71f6e 0x1a42668de30c0e) (w 0x181e12b81f280d3 0x70a034c06910b9 0x3b0403d487f9b06 0x26ae3078ca892ff))) (q (q (w 0x218a3cbc7970d1d 0x1e8443049b780d2 0x205c26d8de300ae 0x27e23d0c9b70c82) (w 0x154c57f85930b1e 0x187c5e349b78c6e 0x125646a84950b4a 0x22a402b89b71155)) (q (w 0x207c3a08805092a 0x21ec31d88231032 0x92c17f8de3063a 0x1e844378069115a) (w 0x169602b88aa892b 0x169224ac4cd0929 0x22b4125859315fe 0x207c402828910de)))) (q (q (q (w 0x21ec03487a10c76 0x1e842668de30d26 0x3b047c54069892a 0x16961b1890c892b) (w 0x24bc40b88db1bb5 0xe447747a19042 0x56445c8a450392 0x14e4306869a8073)) (q (w 0x2e6a437c3a3073e 0xe442a80d90636 0x13340a18bf50ba6 0x1cd43f68501177e) (w 0x3ec3358729095a 0x2064411871b10a6 0x236c2f08821125e 0x2dbc31e881711fe))) (q (q (w 0xe631e881711fe 0x174e01c87a10c79 0x133406c831b1589 0x21842e685a490f7) (w 0x174c0a1887b00ae 0x205c4d686370072 0xe643a340398c7a 0x21ec27f8855073a)) (q (w 0xe4729814310de 0x206446a88530c6e 0x2084497881711fe 0x18dc35784db0c7a) (w 0xe642f84f500d2 0x153c2a8852b0b1d 0x724199859302a2 0x93402e8b330be2))))) (q (q (q (q (w 0x19ac3d084ac8b1f 0x20844978e5301f6 0x11f449145a58c82 0x208449785010b4a) (w 0x169626d8641102e 0x21821e7c257079d 0x105c1ca88c3108e 0x10f41a486190c46)) (q (w 0x2a7400780f90886 0x21522e9c7c5099a 0x174c06280d9083e 0x13d431b844508ea) (w 0x23fc46d88230e82 0x5144228641102e 0x18dc35785a9099a 0x169401c84f500d2))) (q (q (w 0x91c396403989b6 0x107e0708f6e80d3 0xe141be8017068d 0x15c1b28de28b4b) (w 0x1a74224855710c2 0x13d431b84db1502 0x205c47f88db0072 0x3edc43043658c82)) (q (w 0x215c4cd84db00ae 0x218201cc3650072 0xe9c2a4436580ae 0x174e20685578756) (w 0x1a9442987ad10bd 0x1e863528de28e8f 0xe523a3c74710a9 0x3baa3d6c51f080a)))) (q (q (q (w 0x1d941fe83470492 0xe6439787810f22 0x138426f8383070a 0xe6601c885c868f) (w 0xff61cc87470c81 0x1b1c7d7814d1441 0x1f841ae84d3068e 0x3ec42a88611f6e)) (q (w 0x1c6c35285e10072 0x20843bc88230e82 0x3fa4331861f0a5e 0xff44298641097e) (w 0xe643528de30732 0x218c785885e868f 0xd1c3208817135a 0x1d1e2e28eda87fb))) (q (q (w 0x1e4647f89ad10e6 0x1c0c10081470661 0x34fc1ce838d16ee 0x171457f8d351c8e) (w 0x1e44431824b0e9e 0x207c3b088ff100a 0x19ac3208823102e 0xd1c1fe852f0072)) (q (w 0x3c416b403990c2 0x17145f388e2868f 0x1eb21fec85f10c6 0x52c35287919f76) (w 0x3b8c26984bf011a 0xff41cc8639102e 0x12fc3238fe887fb 0x1d1c43146478d4a))))))) (q (q (q (q (q (q (w 0x26b447f83990c8e 0xff401c863b102e 0x26b447f87468073 0xff64318641102e) (w 0x15b201cc03910c1 0xc3a323c56b1526 0x15c01c47479dbe 0xad462e82b68f5b)) (q (w 0x1a4458882ac8fc3 0x1eb43d08398908f 0x21be64d8a6e8f43 0x18dc6f1851710f5) (w 0x1a42439c3990f5a 0x189c18d88470762 0x12fc5ad8c650c3e 0xe643d088730f5a))) (q (q (w 0xd1a439c7ad01b2 0xedc05243478362 0x211c34881d50756 0x1e1a0eac09311ce) (w 0xc6c40e8845029a 0xe643d687a110c6 0x17ac5f280688f0f 0xa3440b88ff074a)) (q (w 0x74a034c81f100a 0x1a42e181d511ce 0x23fc04986910b26 0x37143894069902e) (w 0xadc3f0800f01c6 0x2de42a9826b04fe 0x1c842c9828d1b76 0xfc440f88051046)))) (q (q (q (w 0x12fc01c86270882 0x21cc0dc87ad0732 0x1a44630884483a7 0x74c0eb809300d2) (w 0x217c47f84bf0072 0xc6c32088170e9e 0x1eb443987a110c6 0x1a63c381430732)) (q (w 0x178c13581cd0559 0x1a40c181a3056a 0x21cc3d680390636 0x36432088230e42) (w 0x19ac7f140698f5a 0x74e03488730f5a 0x215c00780f11721 0x1a40e980d301b6))) (q (q (w 0x1a643987ad0072 0x18843138ced0d21 0x1a442a382ac83a7 0x2e940e982a883ab) (w 0x75e1a7854e83a7 0x1eb20eac31b03a9 0xb940e983a58636 0x1eb425f86370562)) (q (w 0x75a0e9c0690732 0x9ec43741d782f2 0x2f64007474f90d6 0x19941908c9b1542) (w 0x1d3c319827b03e6 0xe4034852b10d6 0x29c257800e8e9f 0x8546c1870f0d6a))))) (q (q (q (q (w 0x1e62257c8570aa6 0x199434885930a86 0x1640c184af03e6 0x9ec0e481c300b6) (w 0x218c42b824b0c66 0x12fc6ad80390a56 0x2014411871b02a2 0x5e43a78641103e)) (q (w 0x2e943d6806902ea 0x1eb431b81d3074a 0x74e3d680d90732 0x239c1d2c22703bd) (w 0x3c52a81f31586 0x12be30d827f04fa 0xe6425f834303a9 0x1eb40b78ccb095e))) (q (q (w 0x74c2bd8e071c62 0x36401c80690a56 0x1e8c46140398f5a 0x3b8c3ea40698fea) (w 0x133403441d389b6 0x364466483330b26 0x1a60ac84db03a6 0x1cca0e9c4bb10c1)) (q (w 0x217a0eac2510d7a 0x1a6429886100d2 0x2172128ccad10c5 0x1a84128406980d2) (w 0x1a401c834390ca 0x1a642a885d10c2 0x12ac0c781891269 0xf743f180c5169a)))) (q (q (q (w 0x214c42f846f0f12 0x12fc01c86a510ca 0x3784247864c8733 0x162c43286a308de) (w 0x1a425f80390732 0x24b44ec439990c2 0x1a41cc88811bc2 0x2172034cde30072)) (q (w 0x218401c80690686 0x1a6417f8b4e8687 0x20fc2f585930652 0x26b43f387610ffe) (w 0x92c2e28f0b0fd6 0x22d443a88bb117e 0x12fc03486a30d4a 0x140a034c0390686))) (q (q (w 0x1a216ac05d05aa 0x1ea1a1cde300ae 0x61c07c439982b6 0x9241fb82d4830f) (w 0xa2402b42d5828a 0x2e92255c06907bb 0x52442882d502a2 0x133406c831b1736)) (q (w 0x220426d803910ea 0xb5601c88af0956 0x12ae16a86a10685 0x189c46283b1108d) (w 0x192c5c684430c3e 0x133406c8cdb0636 0x1cce0348057095f 0x29141be8b0d1cf9)))))) (q (q (q (q (q (w 0xfd438c87731002 0x1e1e3dd894a8e9f 0xb541a184ab0e65 0x1c243c6805685ab) (w 0x1a4351846f1bc2 0x52c43d434385aa 0x1a402b82d50686 0x1b6c180829280d3)) (q (w 0x664734870f02be 0x2de415b80e31f32 0x9b439087411476 0x143424484d085ab) (w 0x29409181190752 0x12ae0ac8cb28687 0x1a72268c0db1671 0x2d72384cce109a6))) (q (q (w 0x105423b47338baa 0x1dfe350877e8f13 0x3cfa00ac0150385 0x3f7c03d478d830a) (w 0x2dac34c47998d72 0x1cdc3a088ff106a 0x1964136829515f6 0x1eb601e8e688f43)) (q (w 0xdca3f0c3a10b45 0xb4c2ea845715de 0x40323fac56d0ae2 0x1440d9481d8322) (w 0x17b20d9c56d0ad6 0x12cc68d4847a002 0x21ae07d885a90a3 0x18dc0a582651c3d)))) (q (q (q (w 0xc92046c08d0966 0x14416b43258462 0x21be46a8bba8967 0x196745806503c5) (w 0x2354439c33b1775 0x152c1058d8a90eb 0x474013808090f7 0x37bc2ba4027823e)) (q (w 0xf341ca40818a56 0x148627485209103 0x36e2428c4e510a1 0x18545b848b589d6) (w 0x13742e4869c9173 0x238e077800e9177 0x165473b48ef81ee 0xc0c725459d8b3a))) (q (q (w 0x1abc34949238616 0x153401281de925b 0x15e42b5493582e2 0x13524a5c62b0a56) (w 0x187c4ed44d5861a 0x25fc0cd499b8c2a 0x5e45988a8e8337 0x25ce06c897292ff)) (q (w 0x107414180ef0185 0x243e4878baa8187 0x3c8a4dbc6a71a09 0x3ec44149d58cb2) (w 0xfe42c749db910a 0x236273808c93f3 0x169e39687f30b4d 0x3762503c5790a99))))) (q (q (q (q (w 0x7b40d687550462 0x283e1258f248eab 0x3552511c4d3126d 0x3d9a512c2dd0b02) (w 0x39d2513ce8b04b6 0x1812518c38f074e 0x160c6754a678b82 0x56449489fa94db)) (q (w 0x76e2bc81da9253 0x10ea542c5a90735 0x11ec2244a938982 0x1bfe1cf86fe952b) (w 0x138a54ec3a3094d 0x2a7e79587b78f6e 0x273a553c4db094d 0x2af631c881911c2))) (q (q (w 0x313c562c35b06f9 0x2bee2da854e959b 0x3dca586c3091ef9 0x2c4613680c70192) (w 0x1ae258dc0c71f01 0x2c8e06380c906c2 0x2c9e0ca83610abd 0xdd2597c0c70851)) (q (w 0x23fc75b4b31879a 0x2b5656a8e7c966f 0x30ba5a6cc3509fd 0x2e7440c4b4f8936) (w 0x18ac0ed4b5b8c82 0x23ac0898dd683b7 0x148c089891091d7 0x244625f880f0382)))) (q (q (q (w 0x14725aec38f0bb9 0x2d962728b618962 0x1f5a4b9c4c112e5 0x1b2c1b947d78cb2) (w 0x27b630a89ec8d97 0x1bb2488c4691221 0x35cc3494b6b81ea 0x127433b4b6d9d1a)) (q (w 0x2e6e1bb853896e3 0x15c42b5822d0bb9 0x2e76235843e845b 0x2bca5e1c4a11e0d) (w 0x2bce747854f0412 0x2b9c29f82911799 0xcec49588d511c2 0x2a4e2378a928523))) (q (q (w 0xe525e3c4e51a11 0x14ac1b586290926 0x15342bb8d36979b 0xd3c0bc81d7174a) (w 0xbea5ecc52b1af2 0x24da5f3cd990832 0x3f7c5f8cf3d0b92 0x30d67eb872a985f)) (q (w 0x3d02624c9b30525 0x1a6c100865f1f7a 0xe2c5df8c350652 0x23fc41187611bba) (w 0x18ec40f8805102e 0x23fc40f8805185e 0x2aca1c5c63b102e 0x30be3398ab38c1a)))))))) (q (q (q (q (q (q (q (w 0x313e67f8e23087d 0x261c4708a991e41 0xc7e0a2831e9533 0xf0e4c388e10785) (w 0x203e2378975101d 0x31761f584a30a09 0x25ea630c36b0e65 0xf4c04d497b8062)) (q (w 0x16ac2a443d3814a 0x354a636c58318cb 0x92c56a4c7189de 0xfdc498831e98f7) (w 0x6341ae8a869263 0x320e20a8b9c950f 0x1054018802d1739 0x15ac1ed845c973b))) (q (q (w 0xf6c22f4ca98c62 0x1346184cb187ae 0x18c41b58ae0809b 0x27c09580a495c3) (w 0x32ce2938e1c8257 0x48a25ec4bd2029 0x32ca178c11b05e2 0x13946a94cb382b2)) (q (w 0xffc35385189977 0x281e2958a0699bb 0x10f266fc4ef0d8d 0x15cc62b4ceb8972) (w 0x1bec0a34ced8942 0x32fc5b946fb8db6 0x33ce5598f18997f 0x1724181830b1d91)))) (q (q (q (w 0x33e61258acb13aa 0x1c5c22f88df1429 0x28565ff81c706ae 0x1c840c68b8f197d) (w 0x30f25b9cb730fd6 0x10245324b8f8812 0x1d545788dd894cb 0x3b4007475588ae)) (q (w 0xcba5ffcc3901e6 0x1641b44c3989f2 0x32fe1fa8a63158e 0x28da67ec72f0ece) (w 0x71a51bc7210fca 0x2c7c4884d1b8492 0x1a8c45a49118d46 0x147a68ec46d116b))) (q (q (w 0x3d455a4d1f9b4a 0xf640254ab58c6a 0x1f645cd890c8097 0x149c414882f135a) (w 0x2e6e1b88cc4921b 0xbea61bc4a1186d 0x9cc3c640c18182 0x210c51b883c9a67)) (q (w 0x40c09e4a378d32 0x354e20483949a9b 0x252c2b680510d95 0x1b2e31585790a56) (w 0x15ac2b6805108b1 0x355657881b29297 0xbec31484930cd1 0x356e08081189ab3))))) (q (q (q (q (w 0x205c6b5c8ff1571 0x18c46304d738c82 0x35fe2d582b298c3 0x27b42334d838d8e) (w 0x3d431a846693db 0x16963b285a49b3f 0x17144d688ff1eb9 0x1a442f9868e8ecb)) (q (w 0x189c16484669b43 0x23b647686989b4b 0x3182541c3351505 0xf141be4c618aee) (w 0x36ae26e83e50d2e 0xdf41c3803b06d1 0x2dae0a48b6a9b67 0x36e626e83e509fd))) (q (q (w 0x36ee295857b1d3d 0x33a26e2cea7084d 0x3bc1694ce986e2 0x20026e3c6350506) (w 0x23545c9486f90de 0x33dc05a800e9727 0x12e41de4dcb9a1a 0x37360fc832e877b)) (q (w 0x30726e8c34f1789 0x10542358cd91b96 0x376e72f843c9ba7 0x17aa6eec2310bb9) (w 0x38c2437c5c510de 0xd426f1c52b0af6 0x1cda6f6c02b0766 0x88a0b2c65902ca)))) (q (q (q (w 0x1352102c2ef040a 0x208c3a087c70c1e 0x2c52111c81911c2 0x2c560e385eb0306) (w 0x2e141c783cd14cd 0x189461f82551826 0xb7c2c48abb191a 0x136c78643cd8c56)) (q (w 0x2e1607a8d6894cf 0x9ec15482c50825 0x37be11882d69827 0x37de31981ad15ee) (w 0x342958dc30fa5 0xb041544dc3883a 0x3ffa160c27b05de 0x14ac17e8b430542))) (q (q (w 0x107420c861f0016 0x370c2b640bd817a 0x18cc05c80bd0582 0x3bc1b940b98a56) (w 0x15b416b83d7017b 0x18a417b800d0fa6 0x18cc295827b0172 0x2d0c15287148583)) (q (w 0xb0460980d3016a 0x18a417d82f305ee 0x9ec29586330172 0x83c06782ac8173) (w 0x6b40f981750a96 0xb0605c827b0a56 0xa942a585ad1bb9 0x37dc16b82d303e6)))))) (q (q (q (q (q (w 0xf5c05c827b016a 0x14ac160856d0fa6 0x83c15640b58c66 0x37da107c1750a96) (w 0x2d410781f3017a 0xb043e9856d07ae 0x14ac319800d0172 0x1c5459c40b584f6)) (q (w 0x10845a340b982f2 0x16b41c982ad03e6 0x5e42a583730e2a 0x3fc42a440bd8012) (w 0xc6c2d483151b42 0x13c1b78df70bba 0x18cc0d887d30ada 0x3c2958db104f6))) (q (q (w 0x1c5461942c1816a 0x9ec29582c102f2 0x36f400288948583 0x219431e881711fe) (w 0xb0443342ef90b6 0xc4c0f942ef85de 0xd3410782ad0b7e 0x2f42a6854b0e2a)) (q (w 0x2bdc0d8800f02f2 0x14ac319856d0ad6 0x83a05ec0b504f6 0x9ec29581750e2a) (w 0x17cc2fa851885f7 0x12141c883510a92 0xbdc31484210916 0xb6c16b847305de)))) (q (q (q (w 0x1f4c577804f15e2 0x9ec29586330362 0x3c05e85c3016a 0xbf617d81f3016a) (w 0xe5424584850a31 0x17542f985f50c52 0xbbc23985bf05e6 0x1c5416d834d055a)) (q (w 0x5e405c854d0a96 0x14ac31981f305fa 0xb0405e85c304f6 0x3d243e940b985f6) (w 0x2e40d685db1bee 0x2e605e827b0a56 0x105c3638c650729 0x13c16b82f70c52))) (q (q (w 0x7cc13d856906e6 0x2e42958bf71916 0x3a05ec5d50c66 0xbbe0d882c182f2) (w 0xbbc17eca8f001d 0x2f42b882ef8362 0x18cc05c852b016a 0x3c0bc82fc817b)) (q (w 0x14ac177856c85fb 0xbbe31980b9016a 0x1f4c0278df715e1 0x9ec29582fd0362) (w 0x2f417780b9016a 0x2d417e40b985de 0xdc47e240bd8a56 0x17542df42ef8c66))))) (q (q (q (q (w 0xab42a583950626 0x3c0178bd1069a 0xb042a643158a56 0xbec0f989ef062a) (w 0x18cc2b8856b035a 0xbbc05e80b504f6 0x16fa160c52b0172 0x18a40d68f830d06)) (q (w 0xe544f7841b03e6 0x152c38a834d055a 0xbec00781790a9a 0x2f405a827b0c66) (w 0xb041b5852b05de 0xa9406140b58172 0x2d42bb88628173 0x2de20d80b6817b))) (q (q (w 0x5e41ca834d15f5 0x92c3d8838a8583 0x1c35c86bf084e 0xfd4429805b00b2) (w 0x2064495838306fa 0x219432088210ef2 0x3d9a003c0a70666 0x16d4003854f02ea)) (q (w 0x3c07783951aba 0x14ac31980b70582 0xd5c2bd857904f6 0xdac1b880b50ac6) (w 0x3540194007817a 0x18a408286688067 0x3bc20e80cf0826 0x29e13d852b0c66)))) (q (q (q (w 0xab418b8f6717b9 0x29c007817901aa 0x2d42b1827b0c66 0x29e003839106e2) (w 0xbc067cd370a9d 0x27740bc8b3914a2 0x9ec29586331b8e 0x41605a85630aee)) (q (w 0x217217dc3171ecd 0xdf41f183f50a32 0x219432088210ef2 0x1aa417d82d708ae) (w 0x18a41568487091a 0x153c20d8333005e 0x14ac3198179072a 0xd5c2bc857704f6))) (q (q (w 0x2f41b580b50ac6 0x153a017c007014e 0xd4420e8bcd0172 0x14ac319802f001e) (w 0x29c082837104f6 0x28f4156402f800e 0xbc2a18d370173 0x2d42bb827b014e)) (q (w 0x1e42c800706e2 0xbe150831b019d 0x2192053c00510b5 0x3922067c0b50af2) (w 0x33a082c10309ce 0x1e0038859014e 0x3d9c16b804f1f91 0x33e13d817902ea))))))) (q (q (q (q (q (q (w 0x3ac007834f005d 0xb5c0278373071e 0x9ec2958323059e 0x15dc2b18633000e) (w 0x11d2017ca61016a 0xab462785451e76 0x36406782ac85f7 0x18cc05a856304f6)) (q (w 0xe52017c02f000e 0x37440eb8487076a 0xd242658440819f 0x3c0778d99179a) (w 0x10544b78629019e 0x1c017837106d6 0x1e13d852b0c66 0xd2422084c90cd1))) (q (q (w 0x24b2017c493082a 0x19a418e85b7099a 0xbc1ca83db0102 0x2b94233849308d2) (w 0x15dc0778d9917ce 0x18a400380b50af2 0x18cc295827b082a 0x1a041da8d36805f)) (q (w 0x37440bc81d7055a 0x35741ed8ddc819f 0x3dc0d884670aea 0x36c06743158c66) (w 0x3c069802e819f 0x10543148315019e 0x15dc13d852b0c66 0xab2017c007016a)))) (q (q (q (w 0x37ba067c1750632 0x18cc0f98081035a 0x19a218ac00704f6 0x2f9c2498315019e) (w 0x2a84069827b1b32 0xe2e075852b0c66 0x104e33483930bb9 0x9ec0ba83170559)) (q (w 0xe445ec8c988833 0x18a41c583150cd2 0x15e4319852b04f6 0xbcc17d4473816a) (w 0xbc05a857908e6 0x18cc295827b0c52 0x132422042fb8832 0x7cc2ed86c7072a))) (q (q (w 0x198c33280cf0102 0x9ec314800705f6 0x3b3a17dc6330a56 0x110c23a81290296) (w 0x34dc69784cb0756 0x38041ca41298d52 0x1b1c150854f0252 0x13243484129882e)) (q (w 0xab40bc8c988833 0x7cc59d85db0252 0x14ac3198081062a 0x2d42bb857904f6) (w 0xbec1c5802f000e 0x4a631983468103 0x4a400781791a75 0x177217dc38b04f6))))) (q (q (q (q (w 0x5d42dc434783e2 0x2047b382fa8883 0xbee29583490882 0x15d41a380f10629) (w 0xbec06d800f0362 0x1c05a85770c66 0xd24220838f0716 0x4c443342fb8a56)) (q (w 0x15e4432885b0072 0x15d42e1802f016a 0x18cc29580070362 0x16dc1898080805f) (w 0x5e40eb8bd9055a 0xbec017800f01b6 0x2d42bc827b0a56 0x3dc59a402f8716))) (q (q (w 0x75e2e181308103 0x30e20e8d590185 0x1413d863310b6 0x3dc05342fb8a56) (w 0xd1e13d8b39001e 0x3d442583170449 0x37b401287530286 0x5e4156854f05fe)) (q (w 0xf8c2c98129001e 0x15d42e18d3f0bd6 0x18cc1a382c50586 0xbc003827b0a56) (w 0x27e43b0824b000a 0x1de42bc88230e36 0x18e440f88051042 0x2d42bd80bd0aee)))) (q (q (q (w 0x377416b434785f6 0x60c029838b8aea 0x7240e1800f00aa 0x14ac319815102f2) (w 0x1c05a857704f6 0xc4418b831480a7 0xd1c02982ad08e7 0x18e4411871b05f6)) (q (w 0x14e05e824b04f6 0x30a17dc2ff0ea5 0x30e13d852b0c66 0x3c0d88ccd0ae9) (w 0x18cc23982ad02f2 0x21dc003827b0a56 0x142bd886d0186 0x205c47f80f5016a))) (q (q (w 0x14029886d0c72 0xbc42c80b50af6 0x30e0eb857480a7 0x170c2f58e370651) (w 0x219c51e81b10aea 0x1d8412580c50c66 0x201440c892b1046 0x30a0ebc641103e)) (q (w 0x75c42c40c38362 0x21dc0618a3c83af 0x1c295863303ae 0x2d42bd80bd005e) (w 0x2d42bc886500a6 0x5e418d80b880a7 0x9ec07b80b9801e 0x21ac42c40bd80a6)))))) (q (q (q (q (q (w 0x14c01780bd0187 0x2f407780c2817b 0x110205ec053005e 0xc541ca83191c1a) (w 0x11dc332850909d2 0x1074572862908ce 0xbc05e80c3016e 0x14c05a8579000e)) (q (w 0x75e319852b04f6 0xb0400781b10715 0xbc05e80c3016e 0x14c05a8577000e) (w 0x75c319852b04f6 0x1a3428786908583 0xc542db8f66862b 0x9ec2b082d70636))) (q (q (w 0x117c31984670c3e 0x2f406182c109d2 0x2d4003802f00a6 0x28845a281c685af) (w 0x15d40d880b8862b 0x14c00382d70173 0x75c319852b04f6 0x11dc65880b885af)) (q (w 0x2f406182c105ae 0x2d42bc8007005e 0x18cc295827b00a6 0x1b1c2a4400783ae) (w 0xedc1d98c94805f 0x2d147898a5680a7 0x27a05ac8631442 0x170c42980b51706)))) (q (q (q (w 0xf2423d89f6816b 0x1a6c34c82190bca 0x23fc41187610652 0x196462a83a3102e) (w 0x20644708309139a 0x2f614089848173 0x75e1c7839109e5 0x16a41598e111509)) (q (w 0xb5e3078dac8583 0x19d466983a31389 0x19dc23d86591632 0x238441187610cb2) (w 0x18ec40b88ff1032 0xd1e0988b210792 0x5e4154827f001d 0x126c72c438b855e))) (q (q (w 0xe4672985010a06 0xece79e83ed0f6d 0x1afc52583391fa5 0x173c57a872b0dfe) (w 0x9cc757865c8673 0x2c845bc84df0672 0x206447088230e42 0x3bb41ae88210ef2)) (q (w 0xce631d881711b6 0x1bfc525839d1b6d 0x20843bc881911c2 0x392c22444418c72) (w 0x2634215444991b6 0x4f6080813c88e7 0x37fa23ac4eb1569 0x1a8c4ba4487829a))))) (q (q (q (q (w 0x123635185408917 0x1cca249c0db12fd 0x106c5e344f38aee 0x150e351880e8a83) (w 0x16ea2b0c63517b9 0x12dc35844cf899e 0x15a61b58ca88ac7 0x123a2bac1490dd9)) (q (w 0x14ac0ed448f8c8a 0x16e61d88a3083b7 0x24c22ddc6330fe9 0x6e44fc45f5828a) (w 0xf0c2c98d4a8c67 0x2384199842506f2 0x82409146458612 0xbc2340cd7505e2))) (q (q (w 0xaca341cd2f1d1e 0x8840d946b18b26 0x3ff2376c6050ada 0x1cce2958ccb02de) (w 0x3f341c684df0d35 0x1f4e25089c68f63 0x1fd632d847b0ced 0xee2407c3eb1ead)) (q (w 0xada2d9c07f0b66 0xc0c76442e985d2 0x21ae3528cbc9097 0x1bb2068c0d11a59) (w 0x18c40bc816f15d6 0x15dc159839b0a56 0x21b62c18d128ddb 0x2e7a43bc2df0e19)))) (q (q (q (w 0x102c615493199f2 0x3ec01c889892eb 0xe3c6948d4e92ff 0x262a4c6c61f0c2a) (w 0xefc49b49c585fe 0x90c0f943bf8782 0xf0607b8d5c8487 0x90e31282810485)) (q (w 0x2d824e3c1cb1189 0x248471449f989ce 0x28c62c48d129243 0x8b252bc5c516e5) (w 0x237449d4ab586e6 0x9ec16c882491bb 0x24ee0818d38904b 0x3402575c7611a01))) (q (q (w 0x16ea4d4c63b1352 0x246af45bb834e 0x14ac1168c31071e 0x1d0e3a1867c95df) (w 0x279a57bc3f50f5d 0x14946d349e78492 0x1e6c49587db0e9e 0x2dda57dc33b02b2)) (q (w 0x5ac1784b3b9472 0x1a0c64a854b1bda 0x9ec4e04b478a56 0x2d862668bda9383) (w 0x84610883b70b81 0xede1818e4d1f65 0x2d3e2ca8b4f07d1 0x2dce2cf84a51e31))))))))) (q (q (q (q (q (q (q (q (w 0x181a5c1c359179d 0x52c583460784ba 0x2f1e7648672960f 0x210a5e6c4d3020d) (w 0x24647d14aeb95d6 0x2ae248cc30b0482 0x2e224a7c0e5129e 0x249e5438611124e)) (q (w 0x2ae2543c6ad1a0d 0xd6c3644aeb95d6 0x168c77746c987ca 0x2a6a5e7c7f3071a) (w 0x16c6004a9b80ea 0x2f760a28c5a97b3 0x254410b82190abd 0x157e3208817135a))) (q (q (w 0x2f5a5f3c72d179d 0x354a00bc017003a 0x301c15d4c018806 0x208c390818d1dce) (w 0x6de02281b6980f 0x19d2609c4c119c5 0x11e61f6859b08f2 0x293a615c6371bb5)) (q (w 0xb5c51b4a4f873e 0xcfc29c42d7831a 0x14ac2bb8c8a9863 0x2d962348b649867) (w 0xbb6330827305d9 0x313e5968d7b055d 0xdc4687804d08cd 0x14ac318841505fa)))) (q (q (q (w 0xe4002889698b7 0x26d635289b498cb 0x1c2c3718b790199 0x2ac2371c01902c6) (w 0x16bc1dc44b98972 0x2c2c2f7470b8812 0x33a40074ab186fa 0x2b3e5808ace9617)) (q (w 0x23d2580c2751a65 0x19644e848f581ae 0x17de2fb8e1a93a3 0x24ea61bc4db186d) (w 0x2eac391493b89ce 0x32a600c819a8e47 0xb3265ec4f11b3d 0x1702666c0450086))) (q (q (w 0x7fc14c45c183da 0x2292669c30d139e 0x3194451497f92fe 0x338e2518f0298cb) (w 0x281c2a583490b7d 0x48a67cc5790a56 0xec450382a50542 0x34a669785bf076a)) (q (w 0x15ba696c28905c1 0x252c3044d338582 0x34ee0188f0e9a73 0xd442a581791b15) (w 0xdcc1c78a2b0b7e 0x15b42b581ed035e 0x4fa0d7c52b0366 0x211c1984d4b809e))))) (q (q (q (q (w 0x1dfe3bf8d32908f 0x34ce072867d0655 0x2fdc16e82430b75 0x1a02121c52b0af2) (w 0x5242a4854b0872 0x19dc4228593092e 0x1d84470831f18aa 0x19646de88431076)) (q (w 0x216442a830910a6 0x1a246de44399cda 0x14ac2bc8c8d0b86 0x128400388550612) (w 0x21ec53983428b77 0xd0e295854b0d6e 0x16ac5b584ef0729 0x21140a483430b5a))) (q (q (w 0x214c42d82ef0bea 0x31421185f70baa 0x215418484a10d9a 0x1c2e184390b76) (w 0x15e42958c8d0486 0x288c5ff434390ce 0xf0c41d8dbd10b6 0x59414c45bb8612)) (q (w 0xbc20b843d018a 0x16ec24b84a110b2 0x54400388550612 0x1524295854b0062) (w 0x219c1a18d070be6 0x14ac64685c30baa 0xed464a41658af2 0x14ac50d88f7069e)))) (q (q (q (w 0x18ac550800f0af2 0x191449f43438a56 0xc2473e86cd1002 0x16ee42c84a10496) (w 0x17d60b284f5150d 0x170c00384230871 0x17d42bc852b191a 0x10e62fa84f508e2)) (q (w 0x219a03ec07d15bd 0x10e6295807d0872 0x357a2fbc5bf1b15 0x3c1418df716ba) (w 0x10e423582ef11de 0x5942bc852b191a 0xd5c05a44398bea 0x18ac2ee822d0466))) (q (q (w 0xe3c2e98053191a 0x594295857909ea 0xd3450381710046 0x36d464645f58872) (w 0x1032322c5790a56 0x191404f43d187a2 0x15e42958c8d07a2 0x16ec42943d189ea)) (q (w 0x32342e1886310ce 0x2f440128a2511ee 0x15e429585f51456 0x10e4004800b02ca) (w 0x1f20b2c00710aa 0x69c72d8d950eaa 0x10e62bc852b05ba 0x1fe22facc790ea9)))))) (q (q (q (q (q (w 0x191633f8de908a6 0x329c5e8854b14fe 0x13d4587847105de 0x10e400389af0016) (w 0x1a06295857902ca 0x1a0464a85b70c89 0x8b41c783db1b4a 0x329c23885f50ae2)) (q (w 0x323427a862b161e 0x10e40b285790a56 0xbfc7bf868e8beb 0x17b4404892f108e) (w 0x17b40a18a0a8bdb 0x23e1e8808f07ea 0x16dc6ba802316a6 0x170c64a8a070b26))) (q (q (w 0x10e400389af191a 0xf46295857902ca 0x29fc2c98263011d 0x2f44012802b0a96) (w 0x192c30f841d07a2 0x32c41ed8467135e 0x8b40d682c5071e 0x32342e1862b0ae2)) (q (w 0x17d4003843902ca 0x23e2bc852b05de 0x16d4131c2650729 0xdac57881ed1b16) (w 0x15e42958c8d011e 0x30c003843902ca 0xb14658408f82ca 0x215c047886287a3)))) (q (q (q (w 0x2a8450d800e811f 0x7b46c5867f0d0a 0xbbc20a85690bba 0x1c21c846b08aa) (w 0x15a6315852b0af2 0x5942f6c05710b5 0x32340478569000e 0x215c0b285790a56)) (q (w 0x1a84733877e811f 0x23e42b8165011e 0x1c73386d705d5 0xa0c20e8de882cb) (w 0x15e429582ef17a2 0x90e1218e5a8ad3 0x2ad2162c2c508c5 0x8340bd838f0012))) (q (q (w 0x18ac64a8a071456 0x21722fac5790a56 0x8942fe464588da 0x159c41a81430e36) (w 0x28fc12586590cea 0x28ac1d58d7505de 0x8c43388630a56 0x281c0a8820d02f6)) (q (w 0x15e442a8c950b26 0x2142106c853000e 0x21742b3c6a308da 0xdac64a85b5072a) (w 0xf44587420d841a 0x15c42b5822d0c8a 0x15e4295862b041a 0x2dc65d86ac841b))))) (q (q (q (q (w 0x19fe1a6839487a3 0x362c0f78e970cd1 0xd4420e83b10c52 0xf44363867f001e) (w 0xbbc6838b0f057e 0x15b407a820d000e 0x15e4315856b06d6 0x22e21e8c6450a56)) (q (w 0x362c2b481ed15e2 0x1c2bc852b0a96 0xec463883948ad3 0xf443228cb10ad2) (w 0x23c315820d01ea 0x2c6af420d90ae 0xf461a186290842 0x104c64f82bf0726))) (q (q (w 0x7bc57881db0bba 0x18ac35185f703da 0x1c2bc8b0f0a56 0x15c35645699a0e) (w 0xec42b446459142 0xe3c1a18d5e8ad3 0x2bc42ee8413193e 0x362c01881ed03de)) (q (w 0x191435185690a96 0x1c2bc8d070a56 0x15a600385f48687 0x191602b86a31141) (w 0x17dc0f7866907a1 0xafc1b9838f0726 0xd0c2b6856b0362 0x341c58786450ad2)))) (q (q (q (w 0x1c2bc852b0c56 0x329c28b813e8687 0xb1e15f82c9058e 0x7bc21086690c52) (w 0xf541a885f70016 0x17d41c7839307b2 0x15ac003846f1da6 0x18ac2bc856d0362)) (q (w 0x7bc33442c98a56 0xe4c21985f71bd2 0x18ac55485f5071e 0xafc23885790a56) (w 0x154c16486ad0aaa 0x15ac00383430a5e 0x18ac2bc856d0362 0xb1c6f442bf8a56))) (q (q (w 0x7bc00584130842 0xf6c1ef85f71abe 0x8b40d6838f0726 0x15e4295862b0ae2) (w 0x17da163c46f000e 0x2bc40f68d8b0762 0x15e429585f5058e 0xd0c15f885d000e)) (q (w 0x17b442b808f041a 0x83642b8007041a 0x29dc2b7871f02c9 0x15e429586a10b52) (w 0xafe237885c82cb 0x4f41ca83d909e5 0x4f62888507096a 0x4f4163c14b05e1))))))) (q (q (q (q (q (q (w 0xb40f9885d1ece 0x29b463685ad1aea 0x1c3158c95140e 0x594295857917ee) (w 0x152c69d8e08827b 0x52c00382f08593 0x16ac75f8ded02ca 0x1c35382c90b5a)) (q (w 0x37a20b2c52b0af2 0x4621a1c667090a 0xd0c2108a4105e6 0x2c06081650a22) (w 0x7cc75f83510502 0x37b416485ad0b56 0x1c315846d0d4e 0x2174295857917ee))) (q (q (w 0x217209ec13d057e 0x215c106813d136e 0x90c21c408f811e 0x1f2047c857011e) (w 0xb3431287ef08ae 0x69c16e862b059e 0x32da03ec5811b92 0x2bc46ee83db034e)) (q (w 0x4f616e807d0462 0x280a0b2c5ed0d59 0x178c15384370406 0x59623886ad02ca) (w 0x386400780210239 0x35a407880eb025e 0x1f410282dd0c4a 0x37f46e4850f0a2e)))) (q (q (q (w 0xb7410281650b02 0x37741c78dc91bfa 0x2bc43f786250c3a 0x1604047807d0462) (w 0x10c7e4413d827a 0x69c09e8e8b03c6 0x2bc43f786251ad2 0xb742c0807d0462)) (q (w 0x8400f8118827b 0x4bc0938e1913ba 0xb7403e820501d6 0x3f2200fc62b0b02) (w 0x69c16e801f1d16 0x3764473804f0b02 0xb740d3813d132a 0x214007401f8b02))) (q (q (w 0x7c42b40859be6 0xc6c465800e803f 0x1362093c2df1b52 0x101c291412f9832) (w 0x5963e88854827b 0x20cc1db8fa31d91 0x267c125828d1f22 0x246c3d188011076)) (q (w 0x80e7c98ae70cb2 0x2d62106c0f319d1 0x144c28a8465044a 0x32145b4897b092e) (w 0x165452d8a750f9a 0x3644b4827b05b6 0x7c04788530496 0x1f44429424390ae))))) (q (q (q (q (w 0x7c12188550503 0xa0600f82808487 0x296c15481511e11 0xafe42a827b10b2) (w 0xb2642d8be11479 0x214a1a1c30b0e59 0x31416485950406 0xa0442a89d9057e)) (q (w 0x215c1218859003e 0x296a101c08f10be 0x3e4c60a80c502a2 0x2d7a121c33b11aa) (w 0xedc4b2830b02aa 0x90c400828d0da2 0x92c48d84a5093a 0x214c0b2859510a6))) (q (q (w 0x11b442c885f10b6 0x7c047820308de 0x3ec4291415590ae 0x14fa0b2c14f0a42) (w 0x1c6446a87bb134a 0xcec26381650bfa 0x2164236856702b2 0x2154061885310be)) (q (w 0x219c351801f011e 0x7c04781fd02aa 0x55443386a310ae 0x1a4488885a83fb) (w 0x23c0aa886703fa 0x261c19b4155803e 0x125c54c41fd82b2 0x3c459a41fd83fa)))) (q (q (q (w 0x2984538896b001e 0x80e16d827b162e 0x9da0aac15510c5 0x2c2a121c73f133e) (w 0x1f1466c827791de 0xa062358415099a 0x23bc13b828315b5 0x1f4402b8866857f)) (q (w 0x218c047885f10b6 0x214c42b82db10aa 0x1d6419742c9803e 0x133460e43378496) (w 0x31c1dbc85906e7 0x3241db43d1818a 0xcec3c343b7818a 0x306c4a943d58496))) (q (q (w 0x14fa1ecc5970b96 0xf5433e83d90676 0x56435f86b900f6 0x219c1db83d10496) (w 0xcec42c43d58fa2 0x3141ecc3331906 0x56402c85288827 0x104c210c85f0496)) (q (w 0xb2419b88d507aa 0x23c42f82db10aa 0x7c42b885310c6 0x10ce125855c8827) (w 0x125c21bcf7b1075 0x19f410a80f90fee 0x31435f807b0866 0x1f4443383b707a2)))))) (q (q (q (q (q (w 0x214c431808f10be 0xb6c42a82c9003e 0x215c2098145108a 0x217a209c60d0c22) (w 0x87473e43d987b2 0x1c6c4008a6b033a 0x1c4c29e87df11aa 0xf6421086bf0826)) (q (w 0x31412581590aa6 0x1f4443383b707a2 0x214c431808f10be 0xb6c42a82c9003e) (w 0x13c4233419d90ae 0x3e447e83b786d6 0xf46312862314de 0x21641eccafb15cd))) (q (q (w 0x674140885f0c56 0x217c3e8824b10ce 0x218c00f808f10a6 0xb2442b82db10aa) (w 0xb2600f8852833b 0x9dc00781b11361 0x104e62c885e84ef 0x21521eac05907a9)) (q (w 0xf54294442196ae 0x564315833b07b2 0x33d46c643d58496 0xf5442c841519b2) (w 0x1f4419b886711aa 0x217c10188550592 0x3d46388863011e 0xafa19bc62b10ae)))) (q (q (q (w 0x1d3a13bc277083a 0x3e41e884971ef6 0xcec1ec80c5057f 0x514140884510b2) (w 0x219c3298277066e 0x217c315824b0fa2 0xb24047820310aa 0x3d43fc81ed10c6)) (q (w 0x288213bc19d10ae 0xf6429480c5057e 0x3d442a81590496 0x39b420988670676) (w 0x3d43fc81ed04ee 0x23c315820310be 0x11140ce886310ae 0xc042ae419d8592))) (q (q (w 0x1a442d427784de 0x1f44433428190b2 0x23c00f819d0502 0xa06047885f10c6) (w 0x310c15fc0c310cd 0x674140842310be 0x2e520cec08f10c6 0x67442942819062)) (q (w 0x80c42a401f803e 0x55442e8857003e 0x4ac0108066803f 0x326a03cc0790812) (w 0x1f656f807d144e 0x4ae00f8ad710b9 0x1ec20aacd130185 0x2dcc2398f911b2e))))) (q (q (q (q (w 0x1964689885b1fd6 0x20ec3d1877302b2 0x55443383090f76 0x217c42a88590676) (w 0x18ac6c48853011e 0x15f442e86a705f2 0x4ae09582dd003e 0x215a0aaca610245)) (q (w 0x1f6404c412b8256 0x6764e68611105e 0x312a101c4db0f5d 0x306c02c87770ed2) (w 0x1ebc519879b09ba 0x196419d8b73084e 0xf32101c4a10406 0x3643d481ed0bae))) (q (q (w 0xcde2e086048593 0xb121e6c42d10ad 0x215c095862b00e6 0x61c5f488fc858b) (w 0x1f743bc87c9108a 0x14942558099018a 0x10ba0c3c33b10aa 0x32345fb85d511fa)) (q (w 0x4ac429885f030e 0x15f442b82f9079a 0x219c42c808f003e 0x61e00f8d0508d6) (w 0x7c2be82f90bd9 0x61e0c3886710ae 0xcec121819d1e41 0x217c73684a10612)))) (q (q (q (w 0xf34095808f10a6 0xbe442a81871a0a 0x67600f857d10ae 0x233c41787d90731) (w 0x56414c83c30cee 0x3c8413886110c1e 0x285c1e542438612 0xf945c180830b86)) (q (w 0x1ca435e8ea3191a 0xd7c36e86df1ca2 0x33419985a100b2 0x56c04c853b00f6) (w 0x56414c80c51e4e 0xc2479082710c22 0x90c24d84a3092e 0x111427a84710846))) (q (q (w 0xf34429808f10be 0xbe442a8d05033a 0x61c00f857d10ae 0x8e46ce40838256) (w 0x1ec7e58bd517b2 0x235438d8779119e 0x126c04187df0fba 0x3c8413882430946)) (q (w 0x215418481590532 0x217c0c3857d05f2 0x108c1e68853011e 0x111409584f508e2) (w 0x7c6828857033a 0xe1c11b8e568107 0x4c7e58bad0036 0x20c6b58736819b)))))))) (q (q (q (q (q (q (w 0x20e0c3812b033a 0x99a0adc98319b1 0x30fa0c3c5d506d6 0x3a0cec27b162e) (w 0x323417785f91d16 0x20c095801f0afa 0x90e42b82dd1b8e 0x128442a83091fe5)) (q (w 0x20451f8ff28733 0x215c1cc82db04f6 0x20632c812b0942 0x90e5c286250485) (w 0x23c42d808110bd 0x211412e80788103 0xc7c67b8395182e 0x1d6407a8c711cfe))) (q (q (w 0xb144ec818703fa 0x2e6c55d8415147e 0x217c736885310b2 0x4ac2be808f0c56) (w 0x216c040801f10ae 0x7c2be807c80f3 0x90c42b81a705ba 0x1f642b82dd034e)) (q (w 0x1a84433407980f2 0x20e00f80830103 0x3eb40cd407980f2 0x1eec5068299067e) (w 0x20ec41e871b0e82 0x217c46681591086 0x136c184808f0846 0x214c041812b00f2)))) (q (q (q (w 0x3e5c637407d80fa 0x1b341af88290192 0x21642508a010cee 0x196403c84db00fa) (w 0x1f604183090256 0x4ac27a819d08e1 0x18ac42b82db0ca6 0x1f442a801f0afa)) (q (w 0x259200fc079088a 0x1a8c67d40798ae6 0x350401286c480fb 0x18ac4d187331996) (w 0x297a041c5790a56 0x23e2ca88d511c2 0x4ae20a846b0875 0x68c80582531e39))) (q (q (w 0x56c606419b83da 0x48c0928120833b 0x1b8a03fc4cb00fe 0x1c84123823f05aa) (w 0x1d042ce89d08243 0x9b418480e301c2 0x2ae442a882d1086 0x7c31586ad1346)) (q (w 0x6e433585e109ea 0x313a092c4db0b02 0x49442d41fd82de 0x11bc42e85811576) (w 0x219a121c8590e1a 0x383c2f08243095e 0xb22162c8590a5e 0x14bc16288631ac6))))) (q (q (q (q (w 0x11bc42e85810c56 0x34da162c8590e1a 0xd242a585f30d0e 0x3294665816f03fa) (w 0x1604162885f0a56 0x1c34237885d1c1e 0x85c16a42c590b2 0x3843b08ebb0652)) (q (w 0x35f44788843007a 0x15c13688671572 0x11bc42e82c510aa 0x154c55d870d10b6) (w 0x21642c081b9003e 0xa540718ca8858b 0x1d0450688fb0526 0x2ae4421883d0e42))) (q (q (w 0xc2400f826d09b6 0x342164c2df10aa 0x2ffc00784ef1302 0x60c106818702b6) (w 0x216c73684151afa 0x21642c0801f0592 0x397a0adc2df10aa 0x56c4338a7700ae)) (q (w 0x56e16f88590c6e 0xdcc3e280d7001d 0x83620a820d0593 0x216402b885b1cda) (w 0x216c3568454867f 0x56c19f84f510b2 0x219c09282df0b02 0xb7c0ad8863067e)))) (q (q (q (w 0x60c47f9002824b 0x19644e689d31052 0xca4090829282b7 0x48613687610e82) (w 0x23343a8859b1e6d 0x210c3098b950cea 0x9b42a98121106a 0x215418487a10cb2)) (q (w 0x33fc25883948243 0x216c20a8ae1183a 0xc243d080c50242 0x3624351886310ce) (w 0x49442e846f136e 0x18ac16f885910aa 0x4862c081b9003e 0x49609083090589))) (q (q (w 0xaa40d186251f05 0xbfc43180d90f52 0x215442c82c50486 0x4842c0862b024a) (w 0x15c0fe84ae824b 0x219c42d82ff0d42 0x2aec707870d058a 0x216409281210b02)) (q (w 0x3b1c2698a1280af 0xac42b88f8306ae 0x216c04880568243 0x4968028dc08123) (w 0xa5c0fec03d1621 0x1c843a088fb1476 0x3c5c42f424384da 0x15c25084230106)))))) (q (q (q (q (q (w 0x24443b846d10ba 0x309c0a28bcc858b 0x253407981a9108a 0x2dd4465800f06e2) (w 0xb1432c89cd05fe 0x11b442e82df0942 0x15c048858110ee 0x21144a68126858b)) (q (w 0x217c1628867024a 0x11b442e84230106 0x496048805710ee 0x5442c988d71b4d) (w 0x149459685c30d22 0x6a474f82670c3a 0x125c18d812706e2 0x35bc43183f5024a))) (q (q (w 0x217442f82c510ce 0x21dc16f846d0106 0x24402b84230b02 0x192c0218ce88107) (w 0x6040ee868b03be 0x1a440e5831d044e 0x14942e18d190b26 0x3a7c133861d0c46)) (q (w 0x160400483710352 0x287447d41258a5e 0x118c26980df0d3a 0x66c032412788ba) (w 0x159411381270c96 0x21542c0801f0c56 0x1a72032c1a30c46 0x23fc195818189f2)))) (q (q (q (w 0xdf43bd87710ec2 0x194133819b86ae 0x1d62032c1a30b02 0x259419486611a06) (w 0x85403285c90bca 0x1a2c34882ff0396 0x125c00f88550c3a 0x164c1fa8499093e)) (q (w 0x68c0cd857080cb 0x20ea0cdc2ff0396 0x1a4432b86991a06 0xfd419d84970336) (w 0x32342e1819a8353 0x1920cdc5810c56 0x90c42140658a4a 0x195c2998699058b))) (q (q (w 0x66c2e186910352 0x164c2cc8065191a 0x7c22285810c56 0xcec1fa81250a5e) (w 0x215424b84a110ce 0x196048808300ae 0x34642f4860d1379 0x1c8401f88fa824b)) (q (w 0x14e453487df06d2 0x323439785250ece 0x154c09285c30b92 0xcec03283f5003e) (w 0x20c42a84450b02 0x24402b8499093e 0x68c0c3826280cb 0x1a846c0842f0b5e))))) (q (q (q (w 0x1ce20cdc0910b02 0x28a409b81510286 0x3c1ca80ed01fe 0x8cc2ed893504ca) (w 0x72c0d182270462 0x6a66dd852b05fe 0x1a440a882c50125 0x98c29585b51452)) (q (w 0x6a422285dd0346 0x60426c41a984da 0x237c39087571086 0x1cd456c81831476) (w 0x170c0d483bb06d6 0x218c032885f194a 0x127c24c88670336 0x24402b85810942))) (w 0x125c00f808310aa 0xcb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,127008962437301),(10,10920688686960706920453),(11,544973491284549637),(15,16711999542),(19,66498447197157976790220944),(23,71335183677961896652873934),(25,7231938918596048126085),(28,139102516093015),(37,15436669071),(38,609136625549358428175966994583),(41,1121523316177870989),(43,136904701190228),(50,1121523312150454365),(52,1139536064345866327),(53,1657439569421631529),(54,762596453855863172515594649606),(57,1121523314164293729),(60,6896328777455356541866931936149548),(61,378313914779222020),(62,9335174025163101184216),(63,7859236318339858276500),(64,141303956250748),(65,136904701288617),(66,8117526762517664243846),(70,1153060607929049209),(71,15385147569556373078084),(72,136904701558953),(73,1720513061935964326),(76,13134536697924198768681),(83,14362288213),(89,15827531609519291531283),(90,39881687884476586251552676431021219910),(91,9335160511064878801074),(92,207266331279413),(94,860288146155643045),(95,100067639189659),(96,9076816015442857910427),(97,16980295892),(102,59157299175716637493894462058002554885),(103,9335083925129450070164),(104,120960776315027),(114,175925014896672),(124,1139531663681945745),(125,16979255381),(130,1013430322749120654),(131,549492487162134560),(132,9224371956933029675195),(136,7674638250120938897544),(144,334877896749667493294403072852502103384119),(146,4169459615997775970372),(147,609131789255712101701691826229),(148,1040435979809603719),(149,1121517267924459716),(150,549499633987674182),(151,96718234970232388093124640),(152,8389599342),(158,77379554481080115515359377),(170,8117382639633007018124),(173,4990047236500343914805263549784114),(178,77379554481081215765635217),(195,8892375605649576943782),(197,1130504123529347222),(201,76472970819332340091977876),(203,10846928735012546469897),(205,9335174030110903468201),(206,8412688192243150471316),(215,343045504485543991795495103969040855908520),(217,609138438975003871658447847592),(219,1035927981531652233),(224,633901773527669425848832401617),(229,16980091054),(232,92914571714612),(233,1035881246448082985),(234,33852062992223840661471248),(235,123160269340877),(237,9187559539626887987366),(245,3800484193329906098198),(254,767548819398251704614517923861),(257,37782695453665092841373737),(258,12819341489),(262,9335174024612338655445),(263,70126147164347284642439316),(264,138554371768461),(269,1396146124410445839),(271,1387141674538803220),(273,13909408043656387338281),(274,594274089346039146732810502280),(278,74357793388417197140459718),(279,9335174032859279851704),(282,1823980390281453572),(289,15975267724133361164324),(290,544968543280824337),(296,131948308340823),(304,23689920544),(306,16980336855),(307,1071984270166769830),(308,229253879308365),(315,454896001514602537),(316,14646976032994075500562),(320,1909594969065955388),(323,8707709976289488437393),(325,11807303344999421444116),(326,202317723697199),(328,15385147566807593951285),(333,8855464076159572877366),(345,1085497268072390852),(348,378315014492176388),(350,74659729681894428019957924),(351,14363033724),(352,9335137995816192155860),(355,76170628661445692916662412),(356,9335174016365934321798),(358,855785096552431766),(362,1072086905356173637403634155560),(363,544996034964021289),(372,1396149423549374486),(373,9335174030110769184956),(374,1878034033922203674),(375,8560329705974398378119),(376,76170444013856571874508940),(378,8191174119527472611470),(380,1153058409375260853),(381,1441255792191021088),(382,70126147164364877029589126),(391,4575067281746565644332),(394,1333197440761012262),(399,1441205211099373585),(402,131404458836150),(411,5111763979158803083382923770331311),(412,37783396474979188746936364),(416,7674566190327542120583),(417,1842040971165384750),(419,563016481391820860),(434,139100301344855),(435,463918594066366471),(441,1139547609352544404),(444,1711436585126035509),(452,252558206272996199300352745478),(453,8449455563656137965702),(454,224306412503116),(456,871547570167862391244243435552),(461,1085497268072390820),(466,72241877799447149084442760),(470,224851335888900),(473,911158024610646749200570261552),(475,9076838533990616522902),(478,986405427121127564),(479,210015110176847),(480,7932955736241568268423),(481,15385147558008749203492),(483,1022641839666008240276313333830),(487,4888615376302194322883018631553160),(489,7637744768020833730696),(494,139103723774005),(500,1837530776884428881),(504,1139540462862303411),(505,12987070831176427241489),(509,62128917282833),(510,131949516349527),(524,9335178530960543686844),(527,1787976884513071108),(528,1139511873076510772),(535,1153060609002799278),(539,210563255468117),(544,68727597539398),(548,124824800950991346230214700),(549,1032519373351505860668500123689),(550,140754468642868),(552,633901471333153050184327495884),(554,1153058409375523029),(556,833265998501306502),(557,563017030878855200),(559,999917878962077846),(570,123709488275639),(572,114861530230045053041614881),(577,508936998019768340),(579,1013423728363749521),(581,9335174023513430990996),(582,9335174023513430991036),(583,76473745681688469708644537),(584,423371353878822932),(585,8560320691626237665413),(586,123625283051928447866822660),(595,3542193746401240399948),(596,33854018585804027250196524),(598,4575211414528975290444),(599,77682819084269485421142197),(601,74356280566225577106915463),(604,986405429000274068),(605,463924093772029993),(606,77380144799408472895103136),(615,1153060606586601646),(616,8449568153646822473861),(618,11363757328498919055401),(620,1819630178901860384),(660,34155733378734739530481672),(664,626466274536057191738836697236),(666,454910295165706260),(672,9076811514592278274183),(673,9335174029560744943764),(683,1044961022799651021),(684,12483657775),(685,1612356293946564646),(686,3726512548007385628713),(687,544992184458666016),(688,968378385771675814),(689,77380587557302186171629781),(698,999899734134145169),(711,500950148459655933253255014664145278935057),(722,119997989111270446650196038),(723,37480722248663321169739820),(729,8892321549808993599661),(732,72846340956972236466946222),(733,4706086068662860877082677286969385),(734,11363649245956488470569),(745,72544109497576526230200526),(762,5111783786803857670293386949984424),(766,1333197440761012260),(771,132503634845841),(793,7464738912279247243005853398540305),(801,544961945942671368),(803,74357719601440902302318798),(814,1860055372157902903),(823,1477234009259409416),(828,1711436585126035516),(829,37783433323425291303231529),(830,222105442885678),(833,76171182140351088638034068),(842,8191178622027588354190),(847,162730472669201),(856,1085494519158833261),(857,229254349103124),(858,216055242866692),(860,218254266122244),(861,8818584118607547416748),(862,213858904293420),(863,222652312633348),(864,3318039),(865,1130507972356915350),(867,1031444175731146949),(868,3800466178930859606048),(869,5192913424614001442187910292619424),(871,508966136889966640),(873,8818584112558756855958),(876,15827545120318173642771),(877,216057927548972),(880,1603338098971279396),(882,3350805),(883,950363987329343654),(885,3252503),(886,4888650045273899197649841059971253),(887,544997683829129248),(888,3350807),(889,136905774383158),(890,3318043),(891,3350811),(892,31133566489221897969254408),(893,3542036096222341898256),(895,180326148710470),(896,3318049),(897,3350817),(899,3252517),(900,945851479941218434641363648622),(901,76473450412173454421926028),(902,1121523315305283753),(904,3252519),(906,8560320698774942154901),(909,3547433),(910,3481897),(912,3547447),(913,1052364497245823182649096978446),(914,5132066196709777689115737393373368),(915,217707194990636),(916,213861052039244),(917,222105241501740),(918,224854020571180),(919,216060075294796),(920,4575224926977527496780),(922,222657145061452),(925,37783433282875301464145940),(928,3547445),(929,122105677200135306164477993),(931,881450788398282498424401461294),(934,508963389050380329),(936,218259904036963),(937,1441214007192395808),(944,3547457),(945,130868175544350745624223752),(946,227056735281222),(948,3252551),(949,3285319),(950,3318087),(954,34156213124710336557350944),(955,3481929),(956,3514697),(958,224307217989731),(960,217709342736460),(961,229256362475570),(962,231455385731122),(964,1117015867454578899),(965,3318111),(966,17531453724441157293981700),(967,33853465129440271045066768),(968,633901773564549401548370428064),(969,1153060608197533870),(971,77380587498748243787415740),(972,37782363308647188701167620),(974,1153058408234655928),(976,4612194958174321025044),(978,188574633566295),(981,1544791301734981670),(982,30829305680793252348968964),(984,1837678660527177804),(985,66524480405536),(986,34156213174254881670037540),(987,3542202753600629358668),(989,15385039458423552778281),(990,762589200042650530362150666244),(993,1531305793096949828),(994,139102718173331),(995,1711436586065731629),(996,1477234008655208465),(998,68915560935102388437680265),(999,1607818055877165076),(1000,563012082606710825),(1001,4612235524108890841148),(1003,14095024016102748201020),(1005,3481957),(1008,13429734148748914237484),(1010,3449191),(1011,3481959),(1012,1612350795918647366),(1018,1711436584253612092),(1019,210014909112367),(1020,1040432681274671254),(1021,563012082741321815),(1022,68916446482411162749247630),(1026,3481969),(1027,5192923328738667936555834258661536),(1030,227057339220018),(1031,1585320400853245984),(1032,544968543952085012),(1033,8120664096),(1034,1657393389933207569),(1037,544997684566949905),(1038,4501501006575768625199),(1042,824258248953725061),(1043,63777626210742464689619076),(1045,13208332683068834242601),(1046,51682885427222),(1051,8744698052668633661508),(1052,4361173682034490242070852326752391),(1061,37782363340203725060161580),(1063,131951059804241),(1076,2250741493062791380996),(1077,9335137998564702724284),(1078,1121528813736173783),(1079,4169450606049742061616),(1080,14295408692),(1081,1603340847884836949),(1082,1878060425154437205),(1084,8191174121176740053134),(1086,1153060608197492910),(1087,6004321182253595113821105285267465),(1088,119860794851527),(1096,95119098388615),(1107,4990064567963310287404147288637574),(1114,1139547610023657687),(1116,1130522268155822230),(1117,210014305001551),(1118,14094969864054763257903),(1121,188023401332823),(1122,1139548160517644476),(1123,101167217877125),(1124,9076653869361651949718),(1126,25636610142),(1127,1873545276493692935),(1128,9335178527112722571438),(1129,37783101318059662709833774),(1130,3416421),(1132,108313439240333),(1133,3383639),(1134,3726625146244608327700),(1135,3383607),(1136,3416445),(1137,968374535333134468),(1138,76473819383094722090934476),(1140,210014909112423),(1141,42540427881791579993145869290943520917),(1142,1720545489340260374),(1143,118209782145156),(1144,53332152868886),(1145,1535784102480240678),(1146,14295408774),(1148,9445872508950931742894),(1149,170427993726998),(1150,16980353230),(1151,3383679),(1152,3137917),(1153,62871189996858036395802760),(1154,4612194984565821636688),(1155,1032519373351505834276999733268),(1156,8744711522236567945300),(1157,1153060609405583580),(1158,14056914439506230026321),(1159,1396182408629723183),(1160,76473745650163272652611797),(1161,2891897),(1162,1153060609606852813),(1163,42540427879315699914566099890743976085),(1164,4612235513110284541984),(1166,3137889),(1167,495449291633590304),(1168,3800421139085556629524),(1169,4612113908225844682798),(1170,67076518019104),(1171,3800421130838347161622),(1172,3800484175735572308009),(1173,3416405),(1174,76473708756679523212951740),(1175,3514721),(1176,114852565058370487919689769),(1177,7220817623877866079342034374049838),(1178,70126147164344535259332741),(1179,210015110414430),(1180,3449173),(1181,137454054760658),(1182,1121520016703504534),(1183,229254349103172),(1184,77380587629366377950486741),(1185,29319845709414273399390228),(1186,544965795038658580),(1187,4538250364688819142700),(1188,25636610158),(1189,609138438975003871658649239729),(1191,4612122915423153102880),(1192,8120565792),(1194,2629943),(1195,1112492474403037332),(1196,544965795038437381),(1197,1531279404817883156),(1198,1387138925356941332),(1199,210014103650355),(1200,1724940787072729168),(1201,9445872508951536042172),(1202,3320765255823988736044),(1203,7932928714643804070023),(1204,1153058408301519029),(1205,103366442524819),(1206,959370087072440467),(1207,117110136283270),(1208,1720513061868585126),(1209,123709488275637),(1210,72846082454832482526281868),(1211,1153060609606779061),(1212,9445872497403912134830),(1214,210014305050718),(1215,1139537163924217958),(1217,14832804046),(1218,105015844151461),(1219,3416373),(1220,9445872508950931939516),(1221,1153060609002676412),(1222,9261301474976778084557),(1223,1153060607593504956),(1224,15101305038),(1225,14094924823110485860390),(1227,1139511873076895892),(1228,828762948495548566),(1229,1720513060862091414),(1230,125352715100269),(1231,3514709),(1232,138544975421525),(1235,66527366488151),(1236,66526963376145),(1237,1720437186371379251),(1238,3383655),(1241,25636356147),(1242,76473450434700799750308045),(1243,1121528813870391512),(1244,9076626847213997441172),(1245,508967237341282352),(1247,463922442357063727),(1248,7932928714644005372054),(1249,270246217567748128),(1250,1153060609002676285),(1251,1139548160517644462),(1252,270245118056071188),(1253,270246217769025556),(1254,208915598639164),(1255,208915598770236),(1256,68726725263420),(1258,563012082606768176),(1259,186923755470933),(1260,136901613240372),(1261,1139528367697477686),(1262,74356280539203979342659716),(1263,4612109407375734775863),(1264,27649343520),(1265,1062977070576205924),(1266,4706086072895540253909463344054357),(1267,184668477590741000),(1268,231453372358724),(1269,463926290647785513),(1270,67103500542410881387511958),(1271,9076816018191838306482),(1272,188022998622278),(1273,74357793388417197140197542),(1274,563000536660877332),(1275,33854018585810625662386222),(1276,9445746396066469290144),(1277,1387141674270367780),(1278,23019364446),(1279,68725785681990),(1280,68725987008582),(1282,1333156202632519718),(1283,1121523316177797284),(1284,186930197921877),(1285,8191178623127905370262),(1286,3449175),(1287,563012082740985897),(1288,4501514517374181236806),(1289,67076518240326),(1290,36890458415851154692950840696795086856),(1291,3449161),(1292,31133418946813199999303688),(1295,549490835277103142),(1296,9664012297),(1300,9335097462319832735908),(1302,828762948898160788),(1303,207264250781766),(1304,1121528813467656361),(1306,3449129),(1307,549499634591391782),(1308,1387137825308483604),(1309,170427993727014),(1310,12147925126),(1311,1121496921522806845),(1313,25637642334),(1314,10920927384338698674214),(1315,74355948497810652302508182),(1316,1139511873076895877),(1317,208915598770268),(1318,77379554490089513927573649),(1319,1711436586065436741),(1320,846777897163571333),(1321,846777897297813668),(1322,1040433780048076967),(1323,508963389520142377),(1324,1031425482020004013),(1325,1121496924677243028),(1326,1477242806694625348),(1328,12685058222),(1329,1477236208819634246),(1330,77380587593332631518183569),(1331,210563389726807),(1338,828761849185280148),(1340,224857711657009),(1341,1121499673590669476),(1342,1121500773102297238),(1344,207264250519590),(1345,186923486978125),(1346,1139543212379906212),(1348,13826097307),(1349,1153060608667197628),(1350,972894631594008597),(1351,8560320698775009263749),(1352,10920927384338228887560),(1353,1121520016569286852),(1354,1540282205959020614),(1355,7674638263316085088398),(1357,8892267487368991350926),(1358,4021822604766240997454),(1359,6896328780780308437231578418626636),(1361,945856537129287827),(1362,14295687315),(1363,28715419715616953732808780),(1365,1711498158918041660),(1366,14020088513050473963580),(1367,76473745654672370307825840),(1368,61151141045592451034640000539163131952),(1369,554002134573219925),(1371,1333091880732508167),(1372,210015110307927),(1373,1121523864994226360),(1374,68727597793340),(1375,68010194893611054185111712),(1376,972895731307806868),(1377,9076843046387410083975),(1378,1477237307995709508),(1379,1477242806694608904),(1380,9445872477612233072813),(1381,563012083211083824),(1382,13209345994085242626116),(1383,14094924823110016024646),(1384,197369921331294),(1385,9445854497301537136824),(1386,508967237542346784),(1387,1121528813870391480),(1390,1607853794636169276),(1393,9076811514592278274246),(1394,972895730301067411),(1395,186923755413524),(1396,1396146124611772457),(1397,563003285574066193),(1398,77380144799408473029337248),(1399,41875671934268693385341596796362080424),(1400,131957435981998),(1401,69219342092158518741434516),(1402,4095641104608263618604),(1403,4169419077553346019413),(1404,1022421581367271574),(1406,959367338091946117),(1407,1657386792527913008),(1408,2029371555881054167044),(1409,42540427931314017858198407803970224225),(1410,1139547610023649464),(1411,1153045214162190541),(1412,9076870067985173766183),(1414,563016480385048629),(1415,1121523316177961144),(1417,8781474434586324025489),(1418,500944830533512696605728723771656488951816),(1420,68727597662268),(1421,1787975784867209222),(1422,77380587552798587014054061),(1423,1139534415213011077),(1424,8389599326),(1425,14647178712021012488213),(1426,846777897163235461),(1427,1612349146650828807),(1428,5192923331761462132468469508546741),(1429,1080990368634101844),(1430,1022420481855627428),(1431,1531274456545533971),(1432,126457864577158),(1433,1477224662806372369),(1435,227057540669543),(1436,8449437547608159715461),(1437,51177793126411268944397662760982618132),(1438,9076626847213997645974),(1439,76473819184913246393303190),(1440,1612349146651205670),(1441,8523251547150365401238),(1442,131951059410985),(1443,2810232856133857735116150668656142205842620564),(1444,229253879201812),(1445,8117414159882596286597),(1446,29319919527918515213860884),(1447,123324453689200277686329425),(1448,1139531664621265005),(1450,6494006103054195196039),(1452,16107307089),(1453,68727597793372),(1456,1139528917520515253),(1457,1130533264211607716),(1458,9445746396066402181280),(1459,1135032458745126981),(1460,125355601207437),(1461,999917327058567313),(1462,77380587570814084632207510),(1463,25636380763),(1464,14020088513048997437500),(1465,563017030409297997),(1466,14429888659),(1467,37480722248671019093557292),(1468,170430141227027),(1469,1697879602057478152),(1470,1531277205727518788),(1471,1585320401255964704),(1472,77380587052828650168033321),(1475,1026918033095172228),(1476,13208332681418425950249),(1477,990910679573217461),(1478,1139529467276443829),(1479,8892253977669620867212),(1480,1040432131384615062),(1481,15385147569556507369540),(1482,1711436585461653564),(1483,68916889244808477129744544),(1484,208915598639163),(1485,8523368657785120546951),(1486,1121514519010779269),(1487,1711436585461653596),(1488,210014908588079),(1489,210013029539887),(1490,9150431836806961201300),(1491,37480832969667857997201452),(1492,37480832969669508069965873),(1493,1720545485649223727),(1494,13134568224769045602309),(1495,1153060608063275196),(1496,1711436584051941421),(1497,1878056576125411405),(1498,1612345298024325127),(1499,1878069770869022805),(1500,1612345298024915023),(1501,1603340847884836932),(1502,1603336998922854436),(1503,25636356155),(1504,1878057676241018957),(1505,4612194981816908390485),(1506,990910129817288852),(1507,7707625171273678483983644534095916),(1508,14094897806459651350560),(1509,124826203052176780638437413),(1511,8276163990502802806015771724578860),(1512,108312969494662),(1513,216060074876946),(1515,544961945942654984),(1517,990910129817288885),(1518,193520556818449),(1519,972895727079120967),(1521,210014908981327),(1522,25636487227),(1523,63140865378312755503447191163391819820),(1524,1085494518219399313),(1525,4464566959640202780692),(1526,33853944789827131569438764),(1527,33853944789827131569438781),(1528,14094969865704030462000),(1529,175930249535520),(1530,222105241526313),(1532,68916889244796382031970464),(1533,115455884166449796097622060),(1534,1139540462862303419),(1536,132505782591633),(1537,1085498917339480236),(1538,886432171481282684980134993958),(1539,113949449825943250681651241),(1540,5192923330552536312854939442921660),(1541,7674638256168252850309),(1542,8412688192243149996164),(1543,1085481319381696648),(1544,9445872508951535780027),(1545,8302034751048126169233),(1546,13134644792563807584292),(1547,8043753310768959438996),(1548,222657614962764),(1549,217709812637772),(1550,1121517267924459668),(1551,170434436194357),(1552,1139547611097309365),(1553,9076626847213796114471),(1554,1080987069898653895),(1555,70126220933327874010955926),(1556,1878069770600489028),(1557,9187469457737460645974),(1558,270246217567698966),(1559,14020088505353087189077),(1560,1603340847750594565),(1561,1085494519158710445),(1562,14906689648743688912940),(1563,4612122915425703165972),(1564,1441205213448609840),(1565,8117490733720645304465),(1566,8892267488468502978700),(1567,959367887847833774),(1568,6493974569610130817159),(1570,12987985061900917964832),(1571,1603350193599430733),(1572,14094699632680401018916),(1574,1396172513025081391),(1575,574473397238435683150463410340),(1576,16643711061),(1577,563012082741067814),(1578,1711436586065690677),(1579,544988887400448032),(1580,563012082607071317),(1581,39881545964573040460730510577799331986),(1582,1585335794821341216),(1583,9335178533710866424028),(1584,1085494519158989007),(1585,619044376919506660841263349906),(1586,1139536064412590180),(1587,9445872513900143747292),(1588,62129319952471),(1589,9335137996365679403184),(1590,9187564042126802657476),(1592,1108005919353659542),(1593,3579091739247999451158),(1594,1603411766250586180),(1595,7010591510958125006983),(1597,508967237542289440),(1598,74357424381469331744276614),(1599,9187514495383337353363),(1600,34156213124709237045723168),(1601,1121514519011033236),(1603,9335178527112722612397),(1604,7464206539423253271344979938164740),(1605,8892375604550803300525),(1606,9187550532977523703905),(1607,3800484194429753286741),(1608,1062977070912282788),(1609,9445854497302611009720),(1610,1121526065091354820),(1611,6457112614906776092808),(1612,100615448576132),(1613,12282159236),(1614,9076770979996407218326),(1616,9335174032860353700024),(1617,732916120596930428262515286052),(1618,1121527164602982497),(1619,1153058409308528824),(1621,37480832969667857997201445),(1622,62129319977047),(1623,33249260510085932839911446),(1625,31133566403653505653219348),(1626,175929444081696),(1628,1035925232349929606),(1629,9076811514592278274198),(1630,968389382498730167),(1631,446504633733264354895377291546293881569321),(1632,9335174032859749687509),(1633,1031425481885761669),(1634,7969961830873688367239),(1635,1837521980522930254),(1636,1603340847884836900),(1638,855785096552194183),(1639,66526628192324),(1640,66524144902182),(1641,14020912673427523215380),(1642,9224480049372071608498),(1643,1387141674270367764),(1644,990910679573217413),(1645,139102516609205),(1646,75264524615086170844102863),(1647,8449613206687674122437),(1648,67103352950426848959185046),(1649,37783027504065619404734508),(1650,9335174030110769184952),(1651,188022327271431),(1653,986407079945846932),(1654,102763306898250794168590368),(1655,544996034964373574),(1656,1950091627557437460),(1657,563009333827960917),(1658,9076770979996205965462),(1659,1121518367436087446),(1660,623997044287580282018168406180),(1661,1153058409375654104),(1662,3657476037138576169212561065801181156451319849),(1663,972894631594926228),(1664,175928370339857),(1665,1878068121399910453),(1667,1153058409308528856),(1668,9076798002144061571207),(1669,9445746397715736666272),(1670,1121518367436087431),(1671,609139043437913678975786860679),(1672,9076838537839242788999),(1673,1121528813937500375),(1674,9335137996365948010660),(1675,9076770979996205637767),(1676,34156213174253781957345348),(1677,1333088032240312328),(1678,139104932864215),(1679,633893310382759229058282627132),(1680,1139543212782297220),(1681,197366028582950),(1682,74357129229057803783684231),(1683,986407079945396372),(1684,41875732781499015497627372080036413600),(1685,68727597834343),(1686,101717040758837),(1687,138554573168781),(1688,1657386792527716400),(1689,1819630174875230240),(1690,202317723713553),(1692,42540285934638844825996185863988912310),(1694,2695489),(1695,1657386792661942313),(1697,188023401357399),(1698,8892253978219376681096),(1699,1139543212245655733),(1700,1139529467276443844),(1701,8191250689517230866567),(1702,999919526551486606),(1704,6494042131851214160008),(1706,4990067043843388858156450749726888),(1707,1657454962584191024),(1709,846779545021481100),(1710,7932955736241568268438),(1711,623994323909329235074583462020),(1712,15385134050507932082197),(1713,9335174032860353724600),(1714,126457663250599),(1715,9335065929974743187652),(1717,227057540538455),(1718,6247591281854808555426213886599188),(1719,1139547611097522360),(1720,1139548160517439581),(1721,68727597703255),(1723,846777347407683732),(1724,1031424932129874068),(1726,563003283426680870),(1727,1085494519158907076),(1729,72846304058987637320040653),(1730,886464203846024866999950450725),(1731,1837528577726980174),(1732,9445854497302006997205),(1735,13209264929289064030255),(1736,13134545706772720951337),(1737,1711543788650840109),(1739,1842018980395655174),(1741,139103053717710),(1743,999917328870719671),(1745,3800484194429417340950),(1747,1603336999258464292),(1749,14094789720068594458692),(1751,950360688592978068),(1752,9335097462319832539309),(1753,99143944944950097314693188),(1756,193520556802127),(1757,1040457422433755271),(1759,11678351515),(1760,193520556802065),(1762,102762089273523743349686278),(1763,968375087236694163),(1765,9187478466036428349572),(1766,175925954453536),(1767,1153060609606721597),(1768,8449599695888791535749),(1769,1121518367771648213),(1770,1337625720956575782),(1771,9445746396616225054880),(1774,131957436039359),(1775,116561924366501),(1776,1139547610023633080),(1777,1139537714687090857),(1778,1139534415213011092),(1779,1616859344019447902),(1780,9224493560170953719986),(1781,1878069770868924493),(1782,14228693133),(1784,9445818463007429484711),(1786,238047958835238),(1788,8301732974134400450693),(1792,9335083949870810767524),(1793,140754468692149),(1794,9224480048822248685746),(1798,1153060606586691772),(1802,76473782489603824617488516),(1803,29319882602901320300142598),(1808,125358352932996),(1810,1612349146651205719),(1811,9445872508950931742893),(1812,188023401275414),(1814,1878069772278210637),(1815,234198726703366148),(1817,7010555477762455486575),(1821,9445818456959444689056),(1822,1657386790648406055),(1823,1139534415213011140),(1824,7464233777429770628539699872514124),(1825,1711436586065559597),(1826,11438233373679022391314),(1829,3505273228957730586668),(1831,123709689569425),(1832,1022438075987951764),(1833,1585320401457225760),(1834,9335174030110970544343),(1838,9335174030109896794296),(1839,119311306784854),(1842,762659319474213650280250245124),(1846,136903760986196),(1851,6247229764068414440926157362839558),(1853,508967237542723632),(1854,1657386792662081584),(1855,72846340961463739788607638),(1857,999917878961954963),(1858,11363649242107862130708),(1859,11363649243207575085076),(1862,1153060608667254963),(1863,1067474069577007252),(1865,67103352950438941372235908),(1866,1697924137312157775),(1868,22951944271),(1870,28715198291620080034103340),(1872,234199826416320516),(1874,11363685274753373192237),(1875,3320796782121629925382),(1880,563003285574426679),(1881,1396172513025105961),(1882,1657386792192319536),(1883,210015110439015),(1884,139103322218702),(1885,1072086299380477690907881259014),(1886,28715419661567709145317420),(1889,819750800968704151),(1892,37782363340203724858834988),(1893,51177306289147568795227908702914912262),(1896,66526762164262),(1902,1697913690206429225),(1904,224854221955118),(1905,227056064118871),(1906,4612149935921942667312),(1907,1697913689065578537),(1908,13134545706773861802025),(1910,1540287703248461831),(1911,1711436585126027349),(1915,66527366406166),(1916,3136189716049103593478),(1918,33249260523574189116170278),(1919,4612149942519012433961),(1920,563012082740944949),(1928,197370726719591),(1930,34156176249234388490338350),(1933,563012082741321798),(1935,209465354494039),(1936,11363649245956354228265),(1938,563012082740985904),(1939,1387177408666705956),(1940,1720442134777831503),(1941,1531292599561445461),(1942,188023401308247),(1943,33853944789819433645621292),(1944,2140043011473245519876),(1948,563016481458987089),(1950,1657386791655301168),(1952,1657386792527724585),(1953,175929444237353),(1954,1711436585126060123),(1955,1711436585125765173),(1957,1720443784716410974),(1959,175929444237357),(1960,175930249977901),(1961,1657386792661942317),(1962,855785096552456327),(1964,30829748429675369062522886),(1965,180326282944580),(1967,1720571877821046854),(1968,1031427681043259561),(1969,309517956776577237111638802478),(1970,116561924366483),(1971,12819292332),(1972,7464689339363120663672111969443860),(1973,58488547110658666822460959487942819872),(1974,1477295581440581649),(1976,15975150614050240872489),(1978,116561924366473),(1979,1531274456545263621),(1980,13577312588992682000429),(1981,229254953140309),(1985,74357830281905344559308966),(1986,319784162389303300),(1990,1531276106215891012),(1991,210015110160455),(1992,1720563082533199951),(1993,229254953082900),(1994,9335178522163913654445),(1999,8301958174457740820620),(2000,9187586560124268249257),(2001,1711436586065633325),(2005,14095024016102748201013),(2012,123710025187532),(2013,9335137992517053178016),(2015,1657386792527724561),(2016,1720550987703746607),(2017,1387164214124453908),(2019,208915598770235),(2021,1333091880732368901),(2023,1837678660996923463),(2024,10920963408737201324040),(2027,210014304976943),(2030,13429788191944442880044),(2031,1783494178157273166),(2037,1477228511097069575),(2041,4612235513113439019068),(2042,75264524646616316440338529),(2044,8389320783),(2045,563003285909987388),(2052,1878047776340869125),(2056,108202661326193491427246103),(2061,13577312605487772336145),(2062,175929444540433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695793 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0c5ca852513c5 0x1d140a188e11a06 0x60c0e68a3b1386 0x1e84062865904da) (w 0x60642a830910c6 0x142c74980df1859 0x176c5a389350286 0x36ec0ed856d044e)) (q (w 0x2154136862b0a56 0x33ec518801f00fa 0x28ea0d4c58108da 0x8fc39088fb0f5a) (w 0x217c55689d5106a 0x31c06481810352 0x1c3443187a1018a 0x108c0dc85531462))) (q (q (w 0x11b403e849700ae 0x215418485810122 0x1f4433801f0cb2 0x21742c0809108da) (w 0x20ba032c08300ca 0x273429281818f0a 0x1604315865902b6 0x20c42a830904da)) (q (w 0x23ea0adc065003e 0x273441a872103fa 0xad20d4c3091afa 0x76e13682b703fa) (w 0x324442f41fd8e42 0x37a2113c5930b2a 0x109a131c665050a 0x54419982430f3e)))) (q (q (q (w 0x7c2da8a29192a 0x20c42a84450b02 0x244295806500ae 0x502142c15b10ce) (w 0x1a7405f80bb09a6 0x90c1ca8843016e 0x8c411985db0b86 0x98c52a81f30ada)) (q (w 0x5440b8800f083a 0x15c2c082b10c56 0x36ec2958855088a 0x2de00f8de30122) (w 0x29540f983a50ad9 0x28ec49f87448177 0x2ec0f889f30306 0xccc7b2800f004a))) (q (q (w 0x378c14280b7140e 0x1604315852b1b76 0x215402b80910846 0x219c032801f0106) (w 0x11b403e40b782b6 0x24ac0ed895a80fb 0x298c3bd87730e42 0x7f43e540bb87ea)) (q (w 0x2fe19d84ff169a 0x28ec06f8183184d 0x3dec3a241f191f6 0x2fc26981f104c7) (w 0x11141fa80bb06ae 0x15c2f080b710be 0x19400f808310aa 0x56c433807d10ba))))) (q (q (q (q (w 0x211202bc5810122 0x1d2c201892f1b82 0x60c0e78a3b155e 0x215400f81870baa) (w 0x18ac6b180650106 0x1f442e805710c6 0x1604048815b10ce 0x19447e819a80cb)) (q (w 0x15c431815b10ce 0x1962ca829080af 0x18ac69c850d0d95 0x15e4295801f0562) (w 0xb8203ecd07194e 0x150c6f08d07122e 0x7c15886a3097e 0x2fe2041c46f136e))) (q (q (w 0x275417f84c10296 0x217c3e888550496 0x214c23789b710c6 0x281467c409180ae) (w 0x6cc2b681ed0306 0x23fc51a86990b86 0xac431587570eb6 0x2de00f85790a56)) (q (w 0x236468784011825 0x189c363820f06de 0x48c22182fd1a4e 0x364068811d087a) (w 0xcbc17f81430982 0xb8432c80b70652 0x2442958579161e 0x218c125808310ce)))) (q (q (q (w 0xac4315846f136e 0x20e02b8853003e 0x5e41528f9f1abd 0x14ac64a854b1bda) (w 0x7b46aa40918af2 0x18ac57780911a52 0x15e4295801f0562 0x2c3c2f080570123)) (q (w 0x8cc2848d4a816f 0x329c4538af10462 0x11b45778091035e 0xac4315814b016e) (w 0x21740418057003e 0xbfc2f085790a56 0x246433830910aa 0x17f458a8151044d))) (q (q (w 0x15e4295862b1442 0x15c429824b0bc2 0x1d74402875b146a 0x72402a8224816f) (w 0x5d46f68351074e 0x89c64a815102f2 0x92c2f085790b26 0x1d6c51a805710a6)) (q (w 0x1d6447089cf016e 0x214c12580830652 0x2de433814b00ae 0x2bc406281ed058d) (w 0x2bbc0d787a11bda 0x2c3c287846d0bea 0x2dc42a82e1194e 0x15c00f82b10c56)))))) (q (q (q (q (q (w 0x17842bc88670106 0x318a048c85d0122 0x4e409b84e705ee 0x9f40608ec30092) (w 0x229c0f9800d0242 0x30cc0a5807d0bae 0x2b5c42d82e10cb2 0x24443186a71a26)) (q (w 0xac4315852b0af2 0x21740418057003e 0x2eb4717407d90ce 0x275c5738ce70ce2) (w 0x24ac46a8a0d16f2 0x210c41d883d0e42 0x188c49d83948123 0x11440d983ff0c3a))) (q (q (w 0x134c4918e3b042a 0x24434c88cd0b86 0xac432c8b730296 0x219c184885f10a6) (w 0x7c3158d1310b6 0x1f4041885900ae 0x24642e86a70afa 0x9245998d3d0651)) (q (w 0x2de1f1840b108a 0x285c24a80cd15cd 0x1c6c49588d5141a 0x210c41d883d071a) (w 0x284c466882d06b2 0x52c05b851f09a6 0x2dcc7f98497093a 0x1a9c236885b0676)))) (q (q (q (w 0x2444db865910ba 0x15c429801f0afa 0x219c42e808310b2 0x2752048c07d10be) (w 0x15c42988630496 0x205414686fa816f 0xc0c4008595065e 0x1f442f80b70616)) (q (w 0x244431824b10ce 0x2de02b88530eb2 0x92c56585cb1261 0x24443180b711c2) (w 0x214c433807d10be 0x2174041885900ae 0xadc58082ba80fb 0x172c2e489328123))) (q (q (w 0x1a745df860d0cbe 0x23543ab88ff0d36 0x347406140b78eb2 0x1f642e807d0106) (w 0x168a041c26d1ee1 0x1fc40f382390aba 0xe8c1e4873513ee 0x19d4466869908f6)) (q (w 0x2fe1b483808177 0x2732060c4bf100d 0x20c41a88430176 0x2ee184826d0cb2) (w 0x105424b80d91855 0x100c55740cd90b6 0x4766b587fe81a3 0x214c125885b1cfa))))) (q (q (q (q (w 0x1f465285c300ae 0x56e75888588243 0x3d020cdc41719d5 0x217c2ca83f5023a) (w 0x15c429807d0242 0x192c154411d90b6 0x1ff43128623087e 0x100c0458c8d08a2)) (q (w 0x12e426583950baa 0x15f402b80d917f2 0x48603e8145108a 0x21520d7c4a119e5) (w 0x274405d82ff0242 0x154c0d7885909b6 0x15c429807d0cd6 0x6be2978863003e))) (q (q (w 0x21047e3892f0721 0x136c4a78f1f1232 0x1f40d786591572 0x21120d7c05710a6) (w 0x6bc0d9caeb0292 0x216c02b885300fa 0x6cc03e41af823a 0x41a0e4c05710a6)) (q (w 0x136c32c832b0ce2 0xe5403783bc839f 0x3944201840906a6 0x95c24b8c8d0c0a) (w 0xbfc5308ffb0bae 0x15f406c81cf0242 0x1d84575884510c6 0x2ec42a8ab91086)))) (q (q (q (w 0x7242a9866b10a6 0x7c02b807d0b26 0x6bc00f807d02b6 0x48608e885b0a5e) (w 0x12e40d7cd830729 0x175442980d90366 0x32942eb805714c2 0x7c03e815b00fa)) (q (w 0x48442f80bb10aa 0x214c42d811d10c6 0x47602b801f0aa6 0x16ea090c2170651) (w 0x15e46528abb0b86 0x214c17087d110be 0x7c02b82b110aa 0x281a0adc11d00fa))) (q (q (w 0x39f4400892b1412 0x214c1258ca50b86 0x1f442c84a100ae 0xdc40798c268367) (w 0x5e40e1800f0306 0x13fc26981b302a2 0xfd42bc88590942 0x2024497880b0e36)) (q (w 0x92c65285c31cfa 0x15c429811d00fa 0x7c158857918b6 0x23a0d9c11d00ae) (w 0x105421f88010666 0x39b47a080cd01b2 0x165462c83f510b2 0x214c5ba81b310be))))))) (q (q (q (q (q (q (w 0x474222807d00ae 0x2162047c86302b6 0x3d02066c4a1019a 0x12a20adc595169e) (w 0x80a0d9cbf301ca 0x2f8c33d81b309f6 0xcec32c88cd0d32 0x214c2f085531076)) (q (w 0x111404780cd00ae 0x3347bd807d023a 0x6ce03e811d088a 0x9d40738037038d) (w 0x306c15a82bb0dd6 0x12a42cf8239030a 0x1a645f186731f46 0x7c2a98659119a))) (q (q (w 0x237c02b88530bc2 0x1d6c51a875711fe 0x3343ac88e11732 0x1f408e8445011e) (w 0x3b0a0d9c1b30393 0x33d468b8459066e 0xe542ea81870806 0x211406c8cff0336)) (q (w 0x194c20a81c91a02 0x214c0d98e6d10b2 0x7c02b82b10c56 0x474222807d0cd6) (w 0x66e297808f0afa 0x17842a980bb10a5 0x15c047819b10aa 0x109c42c419b803e)))) (q (q (q (w 0x24ac6bf8d830666 0x9f44f7883b072a 0x175c06681f30d32 0x318442a8c8b0b86) (w 0x217c05d852b194a 0x18ac2a9865910a6 0x111403e801f00ae 0x23c2be85e1023a)) (q (w 0x52417a408f8336 0x176c1ef83db08a6 0x121421883950186 0x122422b81408177) (w 0xe5411680c309de 0x281c2ed8233086a 0x9f414e832503e6 0xfec42280bb1bd2))) (q (q (w 0x36c4683862b092e 0xb842958b2910c6 0x23c4338ca70562 0x329400f80570af2) (w 0x23c433897700fa 0x7c1588ca705c2 0x199435d40bb80ae 0x1f465280bb0cc6)) (q (w 0xac465382e11b62 0x23c4338057003e 0x383205dc52b0af2 0x16d45148c950542) (w 0xac465382e10176 0x23c4338057003e 0x2d205dc5790a56 0xd5c199852900aa))))) (q (q (q (q (w 0x32542e981510466 0x28a402985dd045a 0x13d4315838f0b6a 0x1f465285790a56) (w 0x2ec35088630496 0x15c429808f10ce 0x335414f869080a7 0x2d633184b7082e)) (q (w 0x134369814318f5 0x134c6a6404d87ae 0xfd463d89bb0286 0x17746ee82330496) (w 0x214c35088630726 0x1f465285c300ae 0x33604788670176 0x14c066804d0729))) (q (q (w 0x170c05d86a110c6 0x219c2958579194a 0xac4315885310be 0x7c047805700fa) (w 0x32411a8742809b 0x14d42ae8529018e 0x14e19d826d02b2 0x137460d8769197d)) (q (w 0x1d6c05b8597142e 0x92c19d83290d9e 0x30e47bd40b787ea 0x32fc3bd87730ec2) (w 0xcec26e8c1b0ed2 0x14943c140bb8496 0x60c50b88051562 0x287c41d883d107e)))) (q (q (q (w 0xc3c1398661177e 0x165c05d8e7b0b96 0xfd4125833b0b32 0x33f205bc553016e) (w 0x3dec50b8b7d093e 0x200440185c91256 0x154c05b8f41024a 0x7c31583f50676)) (q (w 0x13403e805710a6 0x23c433885901f6 0x2fa46808844816f 0x302424b893f0eb2) (w 0x15c429862b06d6 0x216419d807d0186 0x219c350857d009a 0x23f45d740bb811e))) (q (q (w 0x2acc34c85c3191a 0x1a842be8859009a 0x20ec05d808f10ce 0x1cc04940bb80fa) (w 0x2ec24b8c090d1e 0x1a842be862b1076 0x1ce03e808f10ce 0x125c2928ff511f1)) (q (w 0x1f446a893f0a72 0x215402688590676 0x2dc43186a10afa 0x1ca05dc08f10ce) (w 0x218c42a80bb0636 0x1ce0478867016e 0x95c34583a9081d 0x180430181870c3a)))))) (q (q (q (q (q (w 0x13d42eb8df1191a 0x23e205dc6a10afa 0x164c05d831b1606 0x218c2be86a100e6) (w 0x1f40618855016e 0x14a039c08f10ce 0xb846b788630496 0xac442c80730512)) (q (w 0x23c433801f00fa 0x7e026805710a6 0x18dc72f820d10b5 0x134297801f00d2) (w 0x7e047886700ae 0x1042026c14f0279 0x14e544811b00de 0x1eda02bc5c9123d))) (q (q (w 0xf243db40738cbe 0x23e530885480fb 0xad205bc5c911a5 0xc044e440bb9eb2) (w 0xc347528674819b 0x47616f88548237 0x3d2c092c9011729 0x50627588a2827b)) (q (w 0x3b620e80ed08c1 0xa6c2e285271a31 0x66e446888b1112 0x6ce4708ec9173d) (w 0x91c2cc815d0f69 0x73e3168ae28393 0xc3a026c4c50099 0x181c60541e785d2)))) (q (q (q (w 0x210c3f58f5e83e3 0x106c27781088407 0x83657683948213 0x4aa107c6c70875) (w 0x1e2422f42258996 0x8c65288854844f 0x2a5c04d80471661 0x2d6a04dc04b00ea)) (q (w 0x128422087d317de 0x8ce26e84d70cb2 0x2f141a583bd0729 0x8d60a4898300de) (w 0x205c39088ff11d9 0x25cc42a42859046 0xa762748cdc8523 0xaca14fc4051369))) (q (q (w 0x2152150c5a90d8e 0x9fc42a42c594fa 0xb1e77189e084ff 0x17ba06cc0d902a9) (w 0x309a0aac5cb1742 0xc5c42a42df8b22 0x5ce0b9885485c3 0x21520b3c16710a9)) (q (w 0xaac42a42a7854e 0xbd646388548557 0x215217bc8c910a9 0xb6c42a42a98552) (w 0xab6156885485b7 0x372157c2af10a9 0x35442a40dd8512 0x34e069885481ab))))) (q (q (q (q (w 0x2152151c2a310a9 0xa9442a40db81b6 0x5b60b68854854b 0x215216cc2d910a9) (w 0x9f442a427b84f6 0xbf6188885484fb 0x2152188c31310a9 0x5d442a416f82de)) (q (w 0x5e60bc885482eb 0xb8a173c28905cd 0xa240bd42e38512 0x5fe144817e82f7) (w 0x2152189c31b10a9 0x265c42a43178632 0xc6e4bb88548633 0x2152192ca5310a9))) (q (q (w 0x292442a433794f6 0xd2e52d8854867f 0x215217cc2f910a9 0x2b2442a435f964a) (w 0xdbe53a885486d3 0x21521c0c9b910a9 0x2ce442a438f967a 0xe9659688548733)) (q (w 0x21521d3cb8d10a9 0x1f3442a43a996ea 0xf2e5ed8854877b 0x21521e6cba510a9) (w 0x308442a43d1972e 0xf5e61f885487ab 0x21521ecca3d10a9 0x330c42a43db94b2)))) (q (q (q (w 0xfee6bc885487bf 0x2152205ca2d10a9 0x35dc42a440f9c4e 0x105e6a388548827) (w 0x2152216ce0310a9 0x2cfc42a443195fa 0x10d65a188548867 0x215221ccb9110a9)) (q (w 0x3d8442a443d92d6 0x11464ab8854887f 0x215215ec2bd10a9 0x64c42a445399b6) (w 0xd9614483648327 0x215222bcbf910a9 0x25a442a44598926 0x1196257885488c3))) (q (q (w 0x2152144c28905e1 0xcc42a42f192da 0x33e06788548067 0x2152239c96f10a9) (w 0x134442a438b8716 0x1e0038854890b 0x2152244c6ed10a9 0x2d8442a44939382)) (q (w 0x12ae6d78854892b 0x2152257c82510a9 0x30cc42a44b1989e 0x2d605a8854896b) (w 0x2152262cb8b10a9 0x7c44c40d981b2 0x1f446644d1913a 0x2fc2273c6590d32)))))))) (q (q (q (q (q (q (q (w 0x207c402881711fe 0x3240ab894489e7 0x324804829882af 0x13ee41187411032) (w 0x1c6c2f086370c65 0x201441087791046 0xe12283c639103e 0x1952284c1c71612)) (q (w 0x4ba247c64d091e 0xfe44dd450b8ec2 0x4846fa450d849e 0x3ec45241218ec2) (w 0xbf4156450f89a2 0x8ac051451184fa 0x144e047814f0442 0x14562348415041d))) (q (q (w 0x1afa1a1c3030685 0x392a28bc78d156e 0x148632c88cd1b26 0x26b415a86111711) (w 0x70c0fd89ce8a53 0x18f22aac153061a 0x348471f455d8172 0x219a2b2c86b163e)) (q (w 0x32ec363456781f6 0x10542348e3f19ea 0x15be30d82aa8ad3 0x79a2b8c1531fa1) (w 0x1d84390832b11f6 0x31541d185a283cf 0xe422b9c3090cee 0x92c75a43919832)))) (q (q (q (w 0x23a45f289468af3 0x91c1f383ed11fe 0x21bc68c87d5047e 0x1714293833b10e6) (w 0x4960928eb68afb 0x28dc3078d230ab5 0x28dc3f3855a8b03 0x167651d85c50e92)) (q (w 0x27d22d1c18d146d 0x1b820d4c4a10352 0x87466845bb8fb6 0x174e13a80e68b83) (w 0x3b9c15a82bb007e 0x1c9c25486eb031a 0x12ca01fc8230e42 0x2aac2a844b3809e))) (q (q (w 0x2ddc2f845d591c2 0xeb601d83ac8bb7 0x177626b849b0a01 0x17aa2f1c4cb1875) (w 0xc1c123829303fe 0x1796180821e8527 0x91c2f582010651 0x1bc06a81228bdb)) (q (w 0x17d60fb89fa8be7 0x11b40e7854106e9 0x38f42ad41cf8c5a 0x23fc4d685c502aa) (w 0xdd640f8805102e 0x150619a83eb06f9 0x22022fbcdcd1025 0x187c22e8519131a))))) (q (q (q (q (w 0x2d6c3f0842688bb 0x17e631c88191256 0x2f920cbc1970709 0x17f65f68f2f0792) (w 0x85e5d082170ab5 0x73e00f8393039d 0x18d420e80ef08cd 0x28ec01e88fa8727)) (q (w 0x184e58d84288ab7 0x159a30dc31305d5 0x1f0c156462b9d62 0x30a429b83c28c67) (w 0x2384250830906f2 0xa3474a81b286f3 0x165432c87c71f8e 0x207c402881911c2))) (q (q (w 0x3d6c5ee805e8367 0x2c6c35a87810daa 0x127c1be803b018e 0xee1fa8b7d158e) (w 0x195c3068c750d21 0x2e9c3068daa80bf 0x2e9a1e1c53f0a7a 0x109c5e5880d08fa)) (q (w 0x24ac40b8b49051e 0x7fe0ff86411032 0xa3e35283130d25 0x293223ec4c31311) (w 0x145c39544c389da 0x4746f080c289db 0x216c01c88648a2f 0x218a28bc5170186)))) (q (q (q (w 0x146443084d318d2 0x11bc24785890382 0x70625f801f0d46 0x123e1ca8405160d) (w 0x30c42d81c110c9 0x9b405482b68383 0x3bb45bc807a8c8b 0x48416a466991b6)) (q (w 0x335c4fd815f0cd2 0x208c3a08721102e 0xe52090c0fb0c7e 0x1a947dd898b011a) (w 0xf744bf8e251656 0x48417f84c70296 0x26b442d80fb0072 0x704632863f102e))) (q (q (w 0x2392046c1b90a2e 0x12fc3cb868f1c1a 0x216c03480c281f7 0xe40614069811a) (w 0x4862e2850c811b 0x1e6a0afcde70fd1 0x7064ad833b0b76 0x23c21e8231001d)) (q (w 0xb647aa827b1332 0x326c06a84ae85ab 0x35c11a42d585aa 0x6e431b858e846b) (w 0x145e4b388e28a1b 0x21722c7cb37102d 0x214c091815b0296 0x21c4156841316d2)))))) (q (q (q (q (q (w 0xa3417f8343092e 0x217c2ca8b95173e 0x20142c78861000e 0x206440f885911c2) (w 0x56e13d863b000a 0x23545de8e990f61 0x205c47f88db1032 0x1482146c3430c76)) (q (w 0x5441468a4b0b3e 0x9ec17f8303055a 0x205c47f88230ec2 0xd1c31d881911c2) (w 0x1442c855310e2 0x115a146c00710be 0x50c43884c10826 0x3f0442e832f05fe))) (q (q (w 0x23fc1468ab91742 0x208c40b88590ec2 0x1c32c863b000a 0x1d8411c8520851b) (w 0x23fc40c88e11046 0x1a6a22bc303102e 0x196471285cd154e 0x70c0c484488a43)) (q (w 0x104c0a8885308ae 0xbfc181830b055a 0x1c6c1ae844104f6 0x18e440b88711046) (w 0x11262fe869a8827 0xfec42983290482 0x3f0454a852110be 0x21c42098b19157a)))) (q (q (q (w 0xd7422084230cb2 0x26b446d88230ec2 0x218431c881711fe 0x1e3c2d2428d851a) (w 0x13841e343fb8f02 0x23fc46d83bf0b9a 0xa361468866877f 0xa341e3c00510b1)) (q (w 0x1114046886702b6 0x10e42188516811b 0xe520adc27b05b2 0x13bc18985b10832) (w 0x34044228be91ece 0x11a4233897110ba 0x3dc5cd83c106e2 0x105431a827b0362))) (q (q (w 0x205c47f88230ec2 0xa360ad88530c76 0x218c1468aa5001d 0x104e5e884948783) (w 0x11cc0058313055a 0x218c13d828d0782 0x216c55284128017 0x9ec23982ad011a)) (q (w 0xc8c6ae428d8626 0x16320d5c0f70356 0x13243028bc50a8a 0x177c1ca84090b5e) (w 0x13c427782371442 0x60c23381c3038a 0x105431a85610966 0x6ac0a8885301ee))))) (q (q (q (q (w 0x2e9c32b8f288783 0x3324314853d0742 0x33c42f852d0a4e 0xf047b38b6f03ea) (w 0x23fc18982ad02a2 0x206440b871b11aa 0x9ec31b86411046 0x218443184150cd6)) (q (w 0xb646f2885d0016 0xa3407b86350702 0x2e438808d10b6 0x3794146c6af0899) (w 0x18dc00585e110e2 0x217a005c08d10b6 0x21843068747000e 0x3f5c5df897d0d36))) (q (q (w 0xdc40d882de8743 0x1c0c983d901ee 0x2bfc5a888e88327 0xe84269819310c2) (w 0x92c1978f430286 0x178433586370372 0x264a0c9c4c70626 0x6c62e289ad11fe)) (q (w 0x2a7a16fc0211581 0x20641e4859f1256 0x1431d813116b6 0x544303828686e3) (w 0x87468081c3108a 0x1c6c47f88531742 0x164c21c84a90ec2 0xc0c07a8823102e)))) (q (q (q (w 0x2d6c09882ff0612 0x1f4c26e885b0c7a 0x218c32c837109b6 0xc8459081f50aa6) (w 0x2b421443719ece 0x24ac393880d04f2 0x173c2d083090606 0x2d6c58c8819102e)) (q (w 0x2184293863b0262 0x2b632c82b106e2 0x14590807d0261 0x2b425084a5093a) (w 0x154c2ae800680fb 0x9e67e38bc6815b 0x19c41a187f30bf1 0x1fd42528bec86e3))) (q (q (w 0x173c13c83711632 0x364c34d86990b9a 0x205c3b088e111fe 0x196431e88231032) (w 0x1f442f80ad10c2 0xd5c2208c1880fb 0x134c161846710ba 0xaa431a84150522)) (q (w 0x234438885b1642 0x1cac17f830904f6 0x216432c8b990cee 0xa4442e40ad80fa) (w 0x234671885b04f3 0x129a161c3090606 0x204c55e83a309f2 0x1734056847b0586))))))) (q (q (q (q (q (q (w 0x238409885cf1b26 0x18ec41188190ec2 0x1f442c86591642 0xf345028852815b) (w 0x21c45d0821d02b6 0x23fc04684a910b6 0xbfc181830b0e36 0xf2441188170172)) (q (w 0x2c84098863b068e 0x2b443086590c6e 0x217203ec07d10b2 0x216414889650946) (w 0x6cc5cf8fc71e8a 0x3d4442d885f0b2a 0x1d84470808d000e 0x208c40c80b910c2))) (q (q (w 0x18ec1e485c50b96 0x1f603e8b210262 0x214a056ca8d0ced 0x196c5b8415b887e) (w 0xb0e02e89e68367 0xe1c1be80130759 0x10ac01e8ea08027 0xa1434c860f056a)) (q (w 0x206449588230e42 0x22121b8c81711fe 0x1d421d0c883000a 0x1e04299879906ce) (w 0x27ec62a89cd0366 0x261c4708e2d1a06 0x32413683090cb2 0x2541bf4367818e)))) (q (q (q (w 0x1e04753814707de 0x107c26f84470dfa 0xca447d8ce70d36 0x1dcc3d1883b0656) (w 0x31c1b387590e8a 0x3ac432c83090192 0x364c3f040959ff2 0x1fb4573842b18aa)) (q (w 0x1ca44cf8759106a 0x129439f89870e82 0x27d466b87a1093a 0xc2432c8ff9012a) (w 0xd9e350844c812b 0x34fc3ba850b1015 0x258434c437f8496 0xf061fc8fbe875b))) (q (q (w 0xcba020c0410705 0xe3440983431742 0x19640a283f30bba 0x205c47f88230ec2) (w 0xf3631e8821125e 0x2f9a0f2c1e510a5 0x189415443ef9c5a 0x5be0b7885287e7)) (q (w 0xaa21fcc1b10ffd 0x3e8442944138c42 0x10c62708a2e8857 0x261c47080ad19ad) (w 0x7860f08852815b 0x10e60728ee10655 0x1a6421fc3c90951 0x2f5a223c60f1366))))) (q (q (q (q (w 0x2cdc3ff445790fe 0x17141fa85950bd2 0x166c2518904894f 0x6600c82b88a17) (w 0x216a15cc62f0701 0x145e31a808d811a 0xe5408584070681 0xb2c0228487026e)) (q (w 0x21c30c86151276 0xd7c6fc81188597 0x28845bd411980de 0x261410588390c7a) (w 0x3c192885302a2 0xbd44ee8d9f104e 0x60c7b38321011e 0xea424982f7071e))) (q (q (w 0x145c04680f509d6 0x2172105c14304f6 0x1abc1b44341828a 0x1f441c886704ba) (w 0x1d431b827b001e 0xea417b8f6705ea 0x21140a1863501ea 0x82e046820b0682)) (q (w 0x22445aa8b87066d 0xf6404783db00ea 0xb4c1c78f6701aa 0x219431782c50572) (w 0x2114105814304f6 0x325c167435f8682 0x1bc7b3808f0046 0x18bc1b782a90556)))) (q (q (q (w 0x9ec43283d9001e 0x21141af80f101d6 0x8e10581430682 0x1004203899100a5) (w 0x3540378c0b12ea 0x884029c00f0112 0x272110c0eb01e2 0x3541cc806f077a)) (q (w 0x24ec64d8e4f05aa 0x88416786e70c2a 0x27613d83230112 0x23c64d80d50231) (w 0x2760118143013a 0x9240c18dd50385 0x54442f8853059e 0xd2c1cc84af1ece))) (q (q (w 0x216c1ec800f06de 0x218407a80f101d6 0x2194422801f0c5e 0x27604e820b04f6) (w 0x217c0e18f930e31 0x214c1ed81510492 0x21640d28f67066e 0x21c41ec8183011e)) (q (w 0xae4169838f018a 0x2194422862f058a 0x46604e820b04f6 0x23c17a843d001d) (w 0x14a105c3231ece 0x18640da8cb91546 0xbdc21a82cd05aa 0x1142029c3d90416)))))) (q (q (q (q (q (w 0xb3466682cb0a26 0x2e1c153420b85ee 0x23c1ed8891152e 0x393c10583231ece) (w 0x14c0048087020a 0x9ec011809d0232 0x5cc15640238286 0xf64007808f1416)) (q (w 0x13ac09f80490456 0x3d413d8d5d0752 0x84c04b803280a7 0x48c0b983b5075e) (w 0x1d41ec800f072a 0x124045810305c2 0xea409f813b16d6 0xce07a827b1aba))) (q (q (w 0x211401984d31641 0x50c03e80530682 0x8c16d8865011a 0x12cc45c8f94812f) (w 0x40409a847703e6 0x1dc007811f0356 0x13c447e83950be6 0xea407a863504f6)) (q (w 0x84a04ec2650626 0x2a5a080c92d04ba 0x16c4103886300d6 0xa9409981010b26) (w 0xc4c42980f9023e 0x217a035c07503da 0x4e408680cf1ef6 0x1ac24b88fd0116)))) (q (q (q (w 0x201404e8b6b0066 0x211431e8819103e 0xb640a1827b0682 0x2c42c808d01ea) (w 0xb6c432809710ce 0x16c4147400b8046 0x20140c94033898e 0x207c3b088d511fe)) (q (w 0x18ec4118819102e 0x14c7b3803310c6 0x23404b88670016 0x214c16d814310ca) (w 0x10c2005c02305b2 0x3ce4525402386b2 0x50c1f1851f092e 0x14e1aa870a8067))) (q (q (w 0x1a42035c6a508f9 0x76c214408d96c6 0x2762ef8600812f 0x143a082c6670211) (w 0xd04422410992fe 0x4665008566821b 0x159a099c01f18fd 0x5342614135986e)) (q (w 0x64e232844c82e7 0x2072103c9df0acd 0x524042420b8b9e 0x8867fc8566810b) (w 0x2da10bc219042d 0x19647e040b78b96 0xa961b183be851f 0x358215cc61508b9))))) (q (q (q (q (w 0x149c0f588730cda 0x1ddc6c2885303a2 0x1b8449087a70fce 0x159c71487a311aa) (w 0x162442941d18676 0x96612c885283d7 0x214a12dc25b10a5 0x59c429416982d2)) (q (w 0xb2e2c3885282cf 0x214a167c58510a5 0x15fc42942d58af6 0xb7616e885285c3) (w 0x214a12fc25f10a5 0x94c429425584aa 0x7660ec885284a7 0x214a031c06310a5))) (q (q (w 0x5b4429406180c2 0xb6616c885282db 0x214a0cfc19f10a5 0x68c42941a18342) (w 0x69e0d388528347 0x214a0b5c16b10a5 0x734429417182e2 0x6960d28852839b)) (q (w 0x214a08ec11d10a5 0x78c42941dd83ba 0x77e0ef885283c7 0x5f20dac1b90369) (w 0x6e40bd417d8372 0x5fe0dc817e82f7 0x1642172c1b905c9 0x6e42c542f78372)))) (q (q (q (w 0x19e0dc8066866f 0x34b2173c1b905cd 0x178428641b98372 0xc342b889ce8683) (w 0xd660b7854c86ab 0xd7e411874113f5 0x4621b4c0591e61 0x233c77c411986ba)) (q (w 0xcec0e887bb11ba 0xdbe184892902b2 0x7521ccc6a715a5 0x87422341d59742) (w 0x3e8c15b82bb04e6 0x23021dac6590d32 0x18c05243bd9a7e 0x3a038c07104b2))) (q (q (w 0x5544b243bf834a 0x196425184dd09ee 0x96c12a81f282ab 0x2a441b48a448803) (w 0x16402081c486d3 0x58a020c7730e32 0x1af407387050006 0x19f418083070d82)) (q (w 0xadc0ca8295052e 0x1c8413682b503b6 0xc2466b41638e82 0x101e0f58d12852f) (w 0x342c57681cf0729 0xa72218c46d0d4e 0x13ac449429d88da 0xa6014817a886b))))))))) (q (q (q (q (q (q (q (q (w 0x2162010c02100cd 0x3d3a21ec8670072 0x35c6e54447860e 0x117612f81e4889b) (w 0xb542958171151d 0x11961a78ac082e3 0x1c2426981831809 0x17144d688ff12fa)) (q (w 0x25f45ef876488fb 0x134c540448791fe 0xed2251c18d180e 0x205c39088e111fe) (w 0x3a1dac8231032 0xd2a257c9dd198a 0x1fa2261c0db173a 0x33dc1ab84d315a2))) (q (q (w 0x7aa286c62d193a 0x143e72a8e5d0372 0x27c08881171839 0x3a340d541178146) (w 0xd4c1d783b1085e 0x160c20a80091a92 0x221a004c6a11caa 0x3272027c04f024e)) (q (w 0x9416f4047808e 0x10e0218046804b 0x371c16882290369 0x78a023c28301de) (w 0x2f616682d3017a 0x159a0d5c25b03c9 0x9046514095812a 0x2dda114c1f502a6)))) (q (q (q (w 0x5bc205428387da 0x7400d895c85bf 0xa063ed82808817 0x3102289c1eb1ac5) (w 0x18c22e451780c2 0x14862e7894888bb 0x1a62296c18d0b39 0x14ea299c65915ea)) (q (w 0x168456e85a102ba 0x2b34655453b861a 0x14f629388730dc2 0x132e36384cb1789) (w 0x15aa1afc35f0c7d 0x68c7c1454586d6 0x31ac6ef456b85c2 0x187420085491a2a))) (q (q (w 0x16a44b18c6705e6 0x20dc30442f3859e 0x95413385250c06 0xb840d185d70ad6) (w 0xc6018817a84cf 0x1c244417b963a 0xffc1ca45718b52 0x2d9425e83948af7)) (q (w 0x3ee22bfc46915da 0x16b41cd458593f2 0x964109439b82d6 0x152a2c3c16b00ea) (w 0xefa2c4c5b702d6 0xc9205ec0bd02d2 0xd5c37f416982ce 0x3dc24943bf895a))))) (q (q (q (q (w 0x5a22c5c2d9034a 0xe320b4c2d9062e 0x109401d431794f2 0x313457381628077) (w 0x163639081db04da 0x164606384250025 0xab20fcc1f91ef1 0xf64007826b02da)) (q (w 0xea406f80f3056e 0x16ee00588568b4b 0xe522eec3331851 0x60c0ee45f98116) (w 0x102c4ac8ac68c03 0x18a6127901a8817 0x6aa2c3c5b70b0d 0x1e42f8416782ce))) (q (q (w 0x18ca03cceef1a62 0x15442a583330c4a 0x19e22f8c5930357 0x3f7c0d987810b36) (w 0x206419985d48b37 0x17c22eac63d199e 0xeac20645f185fe 0x1d405283d30426)) (q (w 0x102c1fa8c888427 0x20843bc88230e82 0xeae31e881f100a 0x5bc2a68333199d) (w 0x9f4153440d8a56 0x1d412c80a48a9b 0xb5420640a58292 0x9540d181e2881b)))) (q (q (q (w 0x8ac0da41a385c2 0x8ae07a885683c7 0x18ce06a8b4b0559 0xe2a32dc3a50e29) (w 0x9f44f7438b87b2 0x206c283899c8ccf 0x16dc143424d849a 0x3dda0bac31302ea)) (q (w 0x9d440642879f96 0x78e02481e28cd3 0x1d4a00ac0150c85 0x1d84111830b0016) (w 0x1f8433c42239046 0x19b625088e11852 0x135233bc0591d4d 0xf945e7467984da))) (q (q (w 0x19b41938ced0a0a 0x2e6435e872d0fda 0x244c470892b0942 0x23842508bb10472) (w 0x18f440c8bb70473 0x90418587b28cdb 0x335c17f84188cff 0x33fc21d80c50762)) (q (w 0x3cc69244c98992 0x184031800e8d03 0x3c03b85168d07 0x77a342c235072a) (w 0x1a12343c16f059e 0x1bc1e946898292 0xeec1ca43d380c6 0x1ade06b8dd08d17)))))) (q (q (q (q (q (w 0x7a60f48bed1e8d 0x4ba35dc09b1b3d 0x1bbc62b8761093e 0xfd442c863f1046) (w 0x254410b8ee08d8b 0x1b1443146cb8656 0x399430781d48d8b 0xcf419d8951047a)) (q (w 0xcac6d983010cfa 0x1d043b086cb0516 0x205c47f89ad1046 0x203c5bf838d0b22) (w 0x20843bc8c57125e 0x1c400741d58c72 0xd442b8b6b1d06 0x211430980970292))) (q (q (w 0x7541f183f709ee 0x24ac4118721088a 0x306426e84d31032 0x203c60d87690e0e) (w 0x11dc31c8821125e 0x1b142f084f50c6e 0x2fec5d1895080e3 0x75631c881711fe)) (q (w 0xc1c19881f71891 0x208c3a0876103aa 0x140c1f2881711fe 0x2084497880f16fe) (w 0x1c603881d58c72 0x7de35c80a91cc9 0x2162051c5f90145 0x3514051407180e2)))) (q (q (q (w 0x100c1ca40a38292 0x28e12f8d450146 0xbfc1938d570d25 0xc5c7b48c34847b) (w 0x2042145c735047a 0x76c2c685c10712 0x90c51d803d0d3a 0x2efc390826d056e)) (q (w 0xa544d5828a8713 0x1abc11e84fb0076 0x1d0427a863710c6 0x1de440c892b1046) (w 0x207c4028821125e 0x13f424b8b0d10ce 0x13e45df849f0932 0xa2e31f881711fe))) (q (q (w 0xe14007835715c9 0x28c02a806100c6 0x13e41c488570516 0x24ac411814309fa) (w 0x23fc41087791032 0x434222863f102e 0x13d4586886704ca 0x2942678c248517)) (q (w 0x117c34181ed03de 0x13fc2698e8316d6 0x18dc43186af07ea 0xccc2d941ef89ea) (w 0x69c1c184091cfe 0xd5c47e839505c2 0x10745728cf518fa 0x1540308063001e))))) (q (q (q (q (w 0x8ac31a81ef0146 0x994145809710ae 0x2c3423b810d10ce 0x50c27a84450c6e) (w 0x206449588230e42 0x18fc410892f0ef2 0x170434e407180e2 0x8ae2238f5883df)) (q (w 0xbb447480af0755 0x23fc40c86610602 0xadc51d803d102e 0x9b431c88230e42) (w 0x1c60388858807b 0x7d41838f671ad9 0xa2e2788b6a815f 0x2014431857910c1))) (q (q (w 0xe260388641103e 0x16dc132828b0729 0x109459d428b8b6a 0x3d0469f8ab10b92) (w 0x6b4295852f0496 0x125c24c849f10fa 0x6b633583f50c62 0x170c02c824b0a11)) (q (w 0x135c60d8e410c26 0x14bc6dc84ff1506 0x6b21d5c3f50a56 0x1d0427a86370d5e) (w 0x1de4411881f100a 0x24ac1d586411042 0x19ac318892f1032 0x1c6c40f880510ae)))) (q (q (q (w 0x190441087791046 0x2cea0d6c38900e2 0x331c24c849f0b22 0xef47a085c90756) (w 0x24bc40c892b0e82 0x207c40283f50a5e 0x20843bc88230e36 0x1c40d68b0d0c82)) (q (w 0x1a320d6c3890c62 0x218a1c4c61f063a 0x36ac66341ad835a 0x2647bd85910c1a) (w 0x2e0442f43ab8a6a 0x6b427a86370d5e 0x2d9c1d543bd80e2 0xfd41de8b0d116e))) (q (q (w 0x205c47f881911aa 0x1c432088210ef2 0x8041e143ab835a 0x2ef429f8b7d0f76) (w 0xde40ac833b1ef6 0x235449583ab1166 0x1de440b88ff1032 0x6b403886411042)) (q (w 0x8062c88a38835b 0x13c40878b8f0729 0xc8c0448b6b026e 0x52407a81cb063a) (w 0x13c434a410f84ca 0x3d4201808b1536 0x1446cf43798292 0xb4c2698323036a))))))) (q (q (q (q (q (q (w 0x187c3108a4305a2 0x10e466343ab8c6a 0x331a1dec4dd09f2 0x12642e68af50402) (w 0x2efc27e869d093e 0x1d043b083bd03aa 0x1de440b88ff1046 0x232100c6411042)) (q (w 0x18746f68af30052 0xe12014c6910246 0x2ca046c37d0cee 0x183c55b8ea701d2) (w 0x1a6c6d98965043a 0x1d9c07e8a390d3a 0x1bdc378859117ea 0x1c6c66387350e5e))) (q (q (w 0x126441087790e82 0x205c47f8bbf093e 0x1d841de81d509fa 0x1b62059c6411046) (w 0x1bd435c80e901fa 0x1c9c19e80590d82 0x17441be83850e56 0x1de451c869d078a)) (q (w 0x16447e7837c81d3 0x13f405980e9084a 0x127c1de81d5177e 0x208c3a087610932) (w 0x20843bc881711fe 0x183467740b38c82 0x3a679485cd06b6 0x3f602c818f0389)))) (q (q (q (w 0x2ca0eac3611b89 0x23f434840b38402 0x16a41bc810f0756 0xb9c422886710be) (w 0x1d8431b8b0d1a02 0x208c07a881711fe 0x19c6a242018c82 0x9741ca82ef02ee)) (q (w 0x15dc542814904ca 0x21143fc852b18c2 0x3d4100886710be 0x18dc5868d0105ce) (w 0x3dec32088230ec2 0x190440c88570166 0x19e0d6844500e2 0x25447e784fd0709))) (q (q (w 0x20c0de81bb1dc2 0x2ba451d83bd0486 0x208c3908761088a 0x20843bc881711fe) (w 0x19c038849f0c82 0x1c8422280968167 0x190440c892b1046 0x21a2033c0670166)) (q (w 0x1c8457480830ab6 0x172c11d8e7c8107 0x5de16e88648167 0x2592066c26f0199) (w 0x1d642e58987015e 0x1cd418b84d915aa 0x15e26e8056815f 0x285c2c880cd015d))))) (q (q (q (q (w 0x331c39a84d90eb6 0xfd424f849900ae 0xa6429b85a6815f 0x91c11f85e91692) (w 0x39ec3a08805064e 0x1724421883b107e 0x3b820d6c3f51176 0xc5c73d84910b96)) (q (w 0x127c24c81ad198e 0x7c43041ad89f2 0x6f610f81ac8377 0x24bc0de80c90075) (w 0xc9c3a0892b142e 0x210c41d883d1082 0x6ec2e2897d1cf6 0x3d431a80af09f2))) (q (q (w 0x218c0bb88650cd6 0xee497803a815f 0x1d6c3af892b142e 0x2b520dec0c90eb2) (w 0x120c18b89650b96 0x1cd426c81bd019a 0xfd424f849900ae 0xc04678884280af)) (q (w 0x13e413681ad177e 0x24ac3bb803a835b 0x3243a287490e96 0x215c02b81ad03b6) (w 0x218c057866b088a 0x262c34589648077 0x28a02bc2ff060e 0x263c02b40af8292)))) (q (q (q (w 0x3344e582ff00af 0x76a066c42f042a 0x15a0d6c32b12aa 0x10bc10a82ff0602) (w 0x15c0d680cc80af 0xe542ec80d080af 0x99402b810d14ca 0x1a8421784f5088a)) (q (w 0x10bc16e825510ae 0x18b40f586a11ac6 0x126424f803b10ca 0x6b44e5403b892e) (w 0x17642ab839480af 0x33630586030c3a 0x2a9412f83790d11 0x6b610c84a881a3))) (q (q (w 0x1a840f58e6d0c99 0x2194316803b088a 0xee01d8858837b 0xd2442f80f30a19) (w 0x80600f886108d6 0x30944228237022d 0x49c09089bb0096 0xb2c55d82dd10ae)) (q (w 0x17141fa820106a6 0x105400f84f510c2 0x11ac316804309a6 0x33641648863022f) (w 0x10546e9812b08d6 0x125c43281bd0076 0x4860f58e548077 0x66a093c2d50a95)))))) (q (q (q (q (q (w 0x444427810d1396 0x388402581d905ba 0x1b1c64e84550f3a 0x13c427780f30d5a) (w 0x7c27a88f50086 0x105466c8dd30c5a 0x314095833308d6 0x219c24b8309183a)) (q (w 0x446165864e8087 0x220c44b819b85ba 0x13d478084a70d5a 0x128444d84d10c5a) (w 0x219c01d88650086 0x2b441d40438076 0xb7442b81bd8d36 0x374c2358abb09a6))) (q (q (w 0x196418481eb082a 0x10c432849710b2 0xe5c1ca40438942 0x8067b38a4683b3) (w 0xee01d804310cd 0x10e0ac87cf1b21 0x217c10cc4f119bd 0xccc06288610086)) (q (w 0xc246e9812b183a 0x12844328859003e 0x176a10ec03b092e 0x1d744c388051472) (w 0x34fa10fc24b0eb2 0x1d7410f88050b8e 0x8ee0dd8864843f 0x187468a80310a91)))) (q (q (q (w 0x2162018c5a918ce 0x90e24b80c5183a 0x183c0af424790ca 0x33141ab885f1966) (w 0x7c19b8abb0372 0xccc269821908d6 0x4ac60e88f510c6 0x91c42c84971ba6)) (q (w 0x57e11d88650076 0x2b3c009835b198d 0x13e44d688ff142e 0x15e41bf87ff1006) (w 0x1094063849f07ea 0x3a12009c8630b8a 0x1ffc3a088ff12be 0x30641f48d3f1016))) (q (q (w 0x3bf40c4872b0e5a 0x92c2e282770392 0xef447f869c848f 0xfd42bc821f0ffe) (w 0x126424f82470b8a 0xec0af88630026 0x26ca009c23b043a 0x32cc6c887d511fe)) (q (w 0x374c09584d30666 0x24287415f913e 0x24164421f8592 0x39b410f88588013) (w 0x90c24b815f088a 0xec10e88650026 0x864095415f8476 0x125c44f88b71ba6))))) (q (q (q (q (w 0x2623580088487 0x6e42358ce5112d 0x3d40c542478a1e 0x24242c18c671be2) (w 0x10bc1238009112e 0x4c2f082430d42 0x125c01d821d10ca 0x160c018400982be)) (q (w 0x7b442f80318d42 0x219c24b86a1085e 0x1045668e1682bf 0x1f7446a89ad0ef2) (w 0x14d42128d910faa 0x240af852702b2 0x874432823b0026 0x44c2b240098076))) (q (q (w 0x22a444b8de50afe 0x3144e280428027 0x307466c833306a6 0xc420a812b08d6) (w 0xee350842f03da 0xa741ca8435053d 0xec44a81cf08da 0x7b40188013088a)) (q (w 0x2252009c6a1085e 0x4c0f584551a26 0x4e00f88610d42 0x22a201dc2191151) (w 0x23bc02740419222 0x10445685c50a1a 0x336447a82191222 0x374c095846b183a)))) (q (q (q (w 0x7c430862d082a 0x2424b801310b2 0xec43681408027 0x1a7c4264041888a) (w 0x1a9c2bf871d029e 0x10c14c88ab0e7a 0xccc062804102b2 0x7c6e9812b183a)) (q (w 0x73c24740418612 0x11b4021c29d0d4e 0x1040a0c895009f 0x221c32c81bc8083) (w 0x2aec2698d1305ba 0xc2420a8dd308d6 0x106020814103d6 0x22ac456813d0075))) (q (q (w 0x134c4338309003e 0xee6e9812b09d6 0x226c095c309141d 0x117c0d28b30827b) (w 0x52c07a8ce10a36 0x3c04441843505ba 0x4f4236801f088a 0xec268889b112a)) (q (w 0x4c01dc8670082 0x121a009c009092e 0x161a020c8df183e 0xb4109413d863a) (w 0x145c07f8683001e 0x7b40a480f9023e 0xb603a8259063a 0xbea004c00910b9)))))))) (q (q (q (q (q (q (w 0xae4405868f0ec2 0x14640a183e31a7e 0x347400440ff8a3a 0x97406e82888283) (w 0x30f41dc85b9069a 0xe542d5840900ee 0x4cc63883790292 0x160c316801f01ea)) (q (w 0x16ac61e809c81bb 0x2760a4840900ee 0x18b400f800d008d 0x13bc35d8b6a801b) (w 0x10a023c1490836 0x155a021c46d092e 0x35944408ce10c92 0x32ec22f8623157e))) (q (q (w 0x18b400f80f5127a 0x13ac236851b0a3a 0x215c77288608267 0x4cc0e78e4f168a) (w 0x13ac236851b003e 0x22cc50788b08267 0x62e3e8886282bf 0xc2400f813302bd)) (q (w 0x125c021814b0316 0x24009814110ce 0x117c55f8d648027 0x7c16e80f519c2) (w 0x215a021c46d09d6 0x13c43181339e02 0x7c430814b0086 0x50443380090026)))) (q (q (q (w 0x67c1004009892e 0x4e57c82cd0b12 0x159435281130afd 0x2443240439bca) (w 0x13ac0a587908013 0xe4c341404f8d4a 0x2dac12c80a50136 0x319c2d480cc8137)) (q (w 0x3360cf82cc814b 0xeb20a0c2531aa1 0x129c42f415f8b8a 0x2304250889a8317) (w 0x84e4d08858837b 0x3a10ec6630149 0x10543188d1102e2 0x90e3188d1082e3))) (q (q (w 0x91e27284e90a29 0x185409c804b08cd 0x96620d893b0206 0x1c8a13bc35b09c5) (w 0x9a10dc21b1c7a 0xc3439340279b7e 0x72c4bc429d860a 0x2dac278868504a6)) (q (w 0x5242668265005a 0x34613280d0805b 0x357214fc4cb0729 0x12c6cf862703c6) (w 0x78e2758b6a8097 0x131c02186a505e5 0x31c46cd820e8573 0x4fa107c41519ea))))) (q (q (q (q (w 0x3dac5dd404b8096 0x1b243ed87c107d6 0x5743cd892b1286 0x4fe0e0895b0676) (w 0x36e217dc3e51589 0x1aca182cf29123a 0x37043e587c10ec6 0xcae02e8249028a)) (q (w 0x13c423383890ae9 0xa2c5b688fd06d6 0x11ac42c428b8c62 0x3d4009433d90ca) (w 0x215c009cf6705ba 0x24ac4228097027a 0x1f2c3e0824f0e42 0x18b422285051902))) (q (q (w 0x7c43085c507ea 0x1e7c21440978596 0x58e2ce819102c6 0x4e165862d0025) (w 0x201433e82931ced 0x1d143a486bf130e 0x6540c880c9018e 0x9b42ce816303b6)) (q (w 0x43409e801310ae 0x11b4222885f012e 0x4e00f88610b8a 0x2d045f28e3d0e59) (w 0x26b447f8805071a 0x1e543cd84dd09ae 0x17141fa895b169a 0x306c7e740978676)))) (q (q (q (w 0x2c6c6cb88430406 0x16740ed81950e42 0x306c59187648193 0x25c4eb8af70f2a) (w 0x149c0e48d190b2e 0x21842e280130676 0xcf4431801f07ea 0x11b442e88650012)) (q (w 0x66c42b401390ca 0x219c2538f0110be 0x218c356801f10c2 0x4c432846d0c5a) (w 0x4e432846d10ba 0x21842bc86b31001 0x23209ec859003e 0x36e427f84d703aa))) (q (q (w 0x20244958a17125e 0xfd42bc88011006 0x216409ec13d018e 0x66e00f886108d6) (w 0x71a025c0f50095 0x218a0c4c189042e 0x4c236885d0336 0x1932009c8650012)) (q (w 0x3cc107419b8596 0x3b2a0e3c62d0592 0x21642828163064e 0x6542f685ef038e) (w 0x1d5c39b87bf0ffe 0x215c13680410b3a 0x1114297842b02ee 0xfd42e280130c5a)))))) (q (q (q (q (w 0x219400f886110c6 0x45c21d41638012 0xb24266844d01ae 0x2194431801306e6) (w 0x1e542134117882a 0x215c16e80f508fa 0x34642cb80970192 0x72408b88590676)) (q (w 0x11140b1885f0a4e 0x218c1fa85c50026 0x24432801f10c2 0x219c0cd818a812f) (w 0x218443180970d5a 0x4c432862d003e 0x35c232409789ea 0x215c07a820e8193))) (q (q (w 0x7c430862d0a5a 0x3d4243411790c6 0x194c0dc85790ffe 0x21843168117066e) (w 0x3c9208bc863003e 0x4ac43041638612 0x219c431818b803e 0x8941ca4117822e)) (q (w 0x7c09e8860838f 0x25c08b885910c6 0x25e00988650012 0x34d442284c702c9) (w 0x5dc42b80410ffe 0x73c11786a30b8a 0x18b400f886110ba 0x1064328013012e)))) (q (q (w 0x219402088b51159 0x2412020c0970026 0x17142ca8b9f121a 0x10ac16e8132822f) (w 0x24430811710be 0x219c009862d003e 0x10643188650082 0x3fa08bc2dd0855)) (q (w 0x73c35184eb098e 0x4c04b85c510ba 0x219400f88610082 0x58c433401390c6) (w 0x2184431824b0026 0x4e432801f0082 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,8120885333),(3,127008962437172),(4,118205553811509),(5,12281348129),(6,9187446923794593243177),(9,131955824721973),(10,10921017453581997228037),(11,544973491284549637),(12,378322711207911430),(15,2040039),(16,81922811281449),(17,25300754511),(18,972895731307323525),(19,66498447197159077107204240),(20,42041622582407463009852172294735437865),(22,42540427909025958441479354799759695912),(23,71335183677961896652873934),(24,626472924403035518565576253481),(25,7707949542698017146508803417186337),(28,139102516093015),(29,623997043549638401544512241717),(30,36574175444384794032906280),(31,62642141206088453002108839879451705385),(33,1139543211977138389),(35,8486488680434570231953),(37,69521425950588290358050857),(38,1153045214162165905),(39,9335137992517053268183),(41,5132046385739697410853281790525572),(43,3173222819635409625120),(47,107603732989098573951705156),(48,79723788034088),(49,79723788017704),(50,15385147569556373020725),(51,7933054781343073476661),(52,1139536065151549495),(53,1139543211977056444),(54,762596453855863172515594649606),(56,7933054781343073214504),(57,4538331439929351585868),(60,517290349103961355002011551302903629463596),(61,378313914779222020),(62,105015642398841),(63,7859236318339858276500),(64,141303956250748),(65,15975128094951786823684),(66,990909028627521670),(70,812115869738457612876721233938),(71,12685000756),(72,11437229047871434833924),(73,1720513061935964326),(74,47834460512309),(76,13134536697924198768681),(77,569519521387300339406446141480),(78,633898146455071686179562299537),(81,8892312516217432768552),(82,5192923329041046983426479872147631),(83,14362288213),(86,8458299659202765941071749430304821),(87,1085487366695616552),(89,1657386791789256745),(90,5132058767558347808823805551616052),(91,4612194986215491715130),(92,207266331279413),(93,6287799534431485800465231493005318),(94,40878466845031459475914359228731555880),(95,6653437517734143567478510355283974),(96,633901773527669425848832401568),(97,16980295892),(100,1031443076353794181),(102,7010591510958125006888),(103,9335083923479846879284),(104,76473450389659853459169320),(105,117107988783156),(106,10000310324),(108,8117526754821082808372),(109,117107988668468),(110,343046002966302534194561052258092476145717),(114,175925014896672),(116,1720441585022017615),(118,1108007568621101203),(124,1139531663681945745),(125,77380587534781988810170556),(126,1333122117302255623),(128,42041865988655076600860110466766217356),(130,120960977658043),(131,549492487162134560),(132,1139537163924963430),(134,15033565217),(135,9335137987017414467729),(136,9445854497301805334568),(139,9187586560124268240936),(140,56631359103061),(141,114859316620756203868667949),(142,136901613223976),(144,9335174030109896794152),(146,563012082741321788),(147,8707903660214080274472),(148,1040435979809603719),(149,563012082740928553),(150,549499633987674182),(151,96718234970232388093124640),(152,8389599342),(154,436896998315261972),(159,20605305819587982065912825740542607380),(160,6457081081462711713832),(170,63478101034983042300718225113410388012),(171,4464494902046164852741),(173,1031427681042202664),(175,549501284194771024),(179,72846340749789057327202344),(180,1139511322648936488),(181,125905692565544),(182,90718635196456),(183,125905154768936),(184,69823915691447922885541928),(185,1153045214430617745),(186,9335083922380335226932),(188,125905155432500),(189,42540427889220429376047691204699529257),(190,1026915284114505769),(191,1026911433608568873),(192,209465153175602),(195,8892375605649576943782),(196,115465624975075979928346632),(197,1121465034275725353),(201,9335174029560946270260),(203,812177524770745469035511873575),(205,9445854497301805596712),(206,8412688192243150471316),(207,100617059360808),(208,96218475716648),(209,8892371076208741384232),(210,100616522227752),(211,127005875298344),(212,4612122914875947540533),(213,6896603643066257636832965005320244),(214,33854018585804027250221100),(215,8892371100950639321294),(216,227056735281190),(217,1711436583985127484),(218,1035923583015108649),(219,1035927981531652233),(220,101717039816745),(221,2039910),(222,9298239993615932465245),(224,3800484193329771479060),(227,9187460451637919334596),(229,16980091054),(230,101716034101288),(231,136904298946775),(232,463926292795531286),(233,1035881246448082985),(235,123160269340877),(236,14631419981),(237,11437368682000811466773),(238,8560118009300832780328),(239,8560081975006121230376),(240,8560118003803140194344),(241,1013428125940678801),(242,8560118009300698333224),(243,130870795013537159356612630),(244,7707625168251068809559891589423157),(245,136905372803112),(247,14093857459549747191855),(248,72845455315073572302602373),(251,65969186995971582951074521176621498372),(252,1657386790648520749),(254,15975267724133361164309),(255,164715276992707945446280564695102097104933),(256,9076626847213527859350),(258,12819341489),(259,423388948346871863),(261,549495786166476847),(262,633898146196763218805878522016),(264,138554371768461),(265,138552692973661),(268,1031446924644491461),(269,70622986067759815520636314615705649199),(270,5192923332063693587372126399496367),(271,76473745654660274539110453),(272,5839167567),(273,13909669259035871125545),(275,74961665957369359648735382),(276,89467299877542882781274153),(277,6490650878447161492806913579343878),(278,74357793388417197140459718),(279,9335174032859279851704),(280,846777896961876020),(281,309521583959909497063682515014),(282,968391031698628741),(284,8458074326306706476283066797400105),(285,983142),(286,911201249501538573935767429153),(289,1040453574143393927),(290,544968543280824337),(291,8449622218285445210325),(294,563016481458429969),(296,131948308340823),(297,97318524297256),(298,132503030849576),(300,69521536662593875073040534),(301,132503030833192),(303,132503030603816),(304,23689920544),(305,170980836868181),(306,16980336855),(307,633899657944392071698568478760),(308,229253879308365),(315,105784809677957034024812615),(316,118211794960436),(317,12282388532),(318,12550823988),(319,12013690932),(320,1607853794032132156),(321,307043285919019038964047265836),(322,207265324261398),(323,102769615554113014088409093),(324,76170443977821176980406325),(325,633901773195632530621914595473),(326,9335169525961050464308),(327,1720550987905073199),(328,123709488275508),(329,111232539107862523746336813),(331,1387177408398270484),(333,8855464076159572877366),(334,1783494176009527342),(335,8449590688689537269908),(336,76473450461726245939486926),(337,103916265185332),(338,1860055372493676623),(339,846777896962129972),(340,846777896961998900),(341,828760198978109492),(342,846774597487591476),(343,846777896022474804),(345,1085497268072390852),(348,9335137994716412043304),(350,74659729681894428019818548),(351,14363033724),(352,9335137995816192155860),(353,22542538768401),(354,1121500773102043188),(355,463922444504629280),(357,136904835899432),(358,855785096552431766),(359,132506789388328),(362,128108608659496),(363,544996034964021289),(364,101717106917416),(365,136901614297140),(366,136901614297128),(367,8449437548705657290792),(368,132506789404712),(369,136351858475061),(370,136351858475049),(371,136351857418281),(372,1396149423549374486),(373,9335174030110769184956),(374,1878034033922203674),(375,8560329705974398378119),(376,959370087072161844),(377,633901773564567417596147302440),(378,101166680678452),(379,1117024664621449257),(380,1153058409375260724),(381,1477237309136560196),(382,12685107252),(386,549495785898344527),(391,4575067281746565644332),(392,139100906020916),(393,16980090932),(394,1333197440761012262),(395,4169369527510876241969),(396,1139511873076625460),(397,1153060609606778932),(399,1441205211099373585),(402,846777897297674292),(405,3579082728198172385297),(411,1080992019110461481),(412,37783396474979188746936364),(415,1139511873076502580),(416,7464738912278545730738922889486353),(417,224858516987950),(419,563016481391820860),(421,1121496923536261172),(426,114858873898860501151326216),(428,8560320698773867495464),(431,544968543952085028),(434,139095066730549),(435,1139547611097374772),(436,732891030773951418000040148996),(439,37782732347147742702116905),(440,113945317165218371230662660),(442,1697919188838514735),(444,1085485721589309585),(448,9076626847211917049908),(453,1031427681109983284),(454,224306412503116),(455,9076626847213594787892),(456,8215247437049094303025087721603104),(460,9187586566721942233272),(461,1085494519158644776),(464,963886880704634934),(466,1022420481855488052),(467,1139529467276443700),(468,14429610036),(469,945862058595681996997274026025),(473,911158024610646749200570261552),(474,113945870689156467240919062),(475,9076838533990616522902),(479,99139259571038415852568654),(480,202317723697169),(483,14228070487),(485,990910129817288756),(486,563016480384991249),(487,4888615376302194322883018631553160),(488,68916889244808477129572404),(489,7637744768020833673256),(490,1139547611097309236),(491,959367887646474292),(492,10000318516),(493,1031425482019938356),(494,139103723774005),(495,1031425481684066356),(500,1837530776884428881),(503,567654128889528432240528892685246464901164),(504,1139540462862303411),(505,1022420481855356980),(508,202867479470118),(509,54500619704674185173682656166128697360),(510,131949516349527),(512,132503634845736),(515,1121528813467656232),(517,812181757523940812705887592453),(518,69823915236516731965308968),(519,9445872508950931677236),(521,1130506872912248884),(523,1139543212245655604),(524,9335178530960543686844),(527,1787976884513071108),(528,1139511873076510772),(533,9187586560124268249128),(534,140754468692020),(535,1153060609002799278),(536,9187564039927511048352),(537,76473819184913245789143092),(539,210563255468117),(542,68177841807444),(543,33854018585813373099032620),(544,68727597539398),(547,175929444180013),(548,7748182559818468524562056812544044),(549,1032519373351505860668500123689),(552,1112492474402766900),(553,139102516609076),(555,6004321187997763671444367593512996),(556,8560320691626237272116),(557,563017030878855200),(558,72846340749784110129520680),(560,1153058408301518900),(569,117107988676660),(570,123709488275639),(572,114861530230045053041614881),(578,8449568153646620778548),(579,15237983500611168903271),(580,4888650045273899197649841059971124),(581,9335174023513430990996),(582,9335174023513430991036),(585,7932928714642998607924),(586,1139528917520515124),(593,13909817927300926595113),(596,33854018585804027250196524),(597,950360687451996212),(598,4575211414528975290444),(599,4990007617582904154594447344156804),(600,574473397238435683150463270964),(601,9076694405056833142919),(602,1085494519158644788),(604,986405429000274068),(605,463924093772029993),(606,77380144799408472895103136),(609,9187446939737511731252),(610,990910679573217332),(612,6247608631150426571731201406984245),(616,116556286443604),(618,11363757328498919055401),(620,1819630178901860384),(627,14093875475050117382220),(630,6003736860349952663922276814700548),(633,1697925786579361840),(643,1031390842704961553),(645,4612194981816639815757),(648,102815344263220),(649,9335174032860353331240),(656,210015110357039),(660,124833028320445410427871270),(662,508963386433118249),(664,626466274536057191738836697236),(665,115457027923135758315503660),(666,454910295165706260),(669,4612235513113841410093),(670,487343506729533701417110764021195110711364),(672,1477234009796354118),(673,9335174029560744943764),(674,74357719601440902302326991),(678,846779546632224820),(682,114858873898860501151326246),(684,12483657775),(685,170427993726983),(686,68727597744181),(687,544992184458666016),(688,968378385771675814),(689,77380587557302186171629781),(691,8322211925),(692,76473634920157584555679894),(693,9076883578784056729640),(695,1112490274037334068),(696,626470506440724837014913581108),(697,940944446718709459339522252844),(698,999899734134145169),(700,1657386792192319529),(701,1085491219885859020),(702,508966138433806421),(704,60480052191270),(706,77379554494590914934702240),(708,9335097462319832473640),(709,968374534258720808),(711,207266331369575),(717,119697676230356389088313404),(721,549499634591391785),(722,93699683966845202911887400),(723,37480722248663321169739820),(732,72846340956972236466946222),(733,3624304673),(734,11363649245956488470569),(736,544996581498593327),(745,10256777044790457065478),(746,574473395282684457730228002876),(750,1878109354898235477),(753,7859236316688711581841),(754,169328750534676),(758,1657500592316989485),(760,6896593738636850556526258238758964),(761,8117414157132810461236),(762,11363464595622852960301),(763,175929980985376),(766,7748157800110656388334262040248364),(768,8560118009300697546791),(771,132503634845841),(781,9335174030110769184820),(788,1657386792662081553),(789,53332153114679),(793,8117414167029421744180),(801,544961945942671368),(802,1396146124611559443),(803,74357719601440902302318798),(813,574473397053855650222317936692),(814,1860055372157902903),(819,9076816018191838306356),(820,1860053722890428435),(822,37783396479479489705156649),(823,1477234009259409416),(828,11363757329598632009769),(829,37783433323425291303231529),(830,222105442885678),(831,563016476895027232),(832,9076798001593970188423),(833,80274080735272),(835,72846230033291969760231464),(847,162730472669201),(856,1085494519158833261),(857,229254349103124),(858,216055242866692),(859,1031445275377049733),(862,213858904293420),(863,222652312633348),(864,3318039),(865,1130507972356915350),(867,1031444175731146949),(873,8818584112558756855958),(877,216057927548972),(880,1603338098971279396),(882,3350805),(885,3252503),(887,544997683829129248),(889,136905774383158),(892,31133566489221897969254408),(896,3318049),(897,3350817),(899,3252517),(904,3252519),(906,8560320698774942154901),(909,3547433),(912,3547447),(914,5132066196709777689115737393373368),(915,217707194990636),(917,222105241501740),(918,224854020571180),(920,4575224926977527496780),(922,222657145061452),(925,37783433282875301464145940),(928,3547445),(934,508963389050380329),(936,218259904036963),(944,3547457),(946,227056735281222),(949,3285319),(950,3318087),(955,3481929),(956,3514697),(958,224307217989731),(960,217709342736460),(961,229256362475570),(965,3318111),(967,33853465129440271045066768),(969,1153060608197533870),(978,188574633566295),(981,1544791301734981670),(985,66524480405536),(987,3542202753600629358668),(989,15385039458423552778281),(990,762589200042650530362150666244),(994,139102718173331),(996,1477234008655208465),(1003,14095024016102748201020),(1005,3481957),(1010,3449191),(1011,3481959),(1019,210014909112367),(1020,1040432681274671254),(1021,563012082741321815),(1026,3481969),(1030,227057339220018),(1031,1585320400853245984),(1032,544968543952085012),(1033,8120664096),(1034,1657393389933207569),(1045,13208332683068834242601),(1061,37782363340203725060161580),(1078,1121528813736173783),(1080,14295408692),(1081,1603340847884836949),(1082,1878060425154437205),(1084,8191174121176740053134),(1086,1153060608197492910),(1117,210014305001551),(1118,14094969864054763257903),(1121,188023401332823),(1122,1139548160517644476),(1126,25636610142),(1128,9335178527112722571438),(1129,37783101318059662709833774),(1130,3416421),(1133,3383639),(1135,3383607),(1136,3416445),(1137,968374535333134468),(1140,210014909112423),(1141,42540427881791579993145869290943520917),(1143,118209782145156),(1144,53332152868886),(1145,1535784102480240678),(1146,14295408774),(1149,170427993726998),(1150,16980353230),(1151,3383679),(1153,62871189996858036395802760),(1155,1032519373351505834276999733268),(1157,1153060609405583580),(1159,1396182408629723183),(1162,1153060609606852813),(1164,4612235513110284541984),(1169,4612113908225844682798),(1170,67076518019104),(1171,3800421130838347161622),(1173,3416405),(1175,3514721),(1179,210015110414430),(1180,3449173),(1181,137454054760658),(1183,229254349103172),(1184,77380587629366377950486741),(1185,29319845709414273399390228),(1186,544965795038658580),(1187,4538250364688819142700),(1188,25636610158),(1189,609138438975003871658649239729),(1192,8120565792),(1197,1531279404817883156),(1198,1387138925356941332),(1202,3320765255823988736044),(1214,210014305050718),(1217,14832804046),(1219,3416373),(1229,1720513060862091414),(1231,3514709),(1235,66527366488151),(1236,66526963376145),(1238,3383655),(1247,463922442357063727),(1251,1139548160517644462),(1254,208915598639164),(1255,208915598770236),(1259,186923755470933),(1260,136901613240372),(1261,1139528367697477686),(1266,4706086072895540253909463344054357),(1268,231453372358724),(1269,463926290647785513),(1270,67103500542410881387511958),(1272,188022998622278),(1274,563000536660877332),(1275,33854018585810625662386222),(1277,1387141674270367780),(1278,23019364446),(1279,68725785681990),(1282,1333156202632519718),(1285,8191178623127905370262),(1288,4501514517374181236806),(1290,36890458415851154692950840696795086856),(1291,3449161),(1292,31133418946813199999303688),(1296,9664012297),(1300,9335097462319832735908),(1307,549499634591391782),(1308,1387137825308483604),(1309,170427993727014),(1311,1121496921522806845),(1317,208915598770268),(1319,1711436586065436741),(1323,508963389520142377),(1326,1477242806694625348),(1331,210563389726807),(1346,1139543212379906212),(1349,1153060608667197628),(1353,1121520016569286852),(1357,8892267487368991350926),(1358,4021822604766240997454),(1362,14295687315),(1368,61151141045592451034640000539163131952),(1373,1121523864994226360),(1374,68727597793340),(1377,9076843046387410083975),(1379,1477242806694608904),(1382,13209345994085242626116),(1395,186923755413524),(1396,1396146124611772457),(1402,4095641104608263618604),(1407,1657386792527913008),(1410,1139547610023649464),(1417,8781474434586324025489),(1420,68727597662268),(1421,1787975784867209222),(1423,1139534415213011077),(1424,8389599326),(1427,1612349146650828807),(1431,1531274456545533971),(1435,227057540669543),(1440,1612349146651205670),(1452,16107307089),(1453,68727597793372),(1463,25636380763),(1465,563017030409297997),(1467,37480722248671019093557292),(1470,1531277205727518788),(1471,1585320401255964704),(1472,77380587052828650168033321),(1476,13208332681418425950249),(1481,15385147569556507369540),(1484,208915598639163),(1485,8523368657785120546951),(1492,37480832969669508069965873),(1493,1720545485649223727),(1497,1878056576125411405),(1498,1612345298024325127),(1500,1612345298024915023),(1501,1603340847884836932),(1502,1603336998922854436),(1503,25636356155),(1504,1878057676241018957),(1505,4612194981816908390485),(1506,990910129817288852),(1508,14094897806459651350560),(1513,216060074876946),(1518,193520556818449),(1521,210014908981327),(1522,25636487227),(1524,1085494518219399313),(1525,4464566959640202780692),(1526,33853944789827131569438764),(1529,175930249535520),(1533,115455884166449796097622060),(1534,1139540462862303419),(1536,132505782591633),(1537,1085498917339480236),(1542,8412688192243149996164),(1543,1085481319381696648),(1544,9445872508951535780027),(1546,13134644792563807584292),(1547,8043753310768959438996),(1548,222657614962764),(1553,9076626847213796114471),(1556,1878069770600489028),(1559,14020088505353087189077),(1560,1603340847750594565),(1566,8892267488468502978700),(1570,12987985061900917964832),(1571,1603350193599430733),(1574,1396172513025081391),(1576,16643711061),(1577,563012082741067814),(1578,1711436586065690677),(1582,1585335794821341216),(1583,9335178533710866424028),(1584,1085494519158989007),(1587,9445872513900143747292),(1588,62129319952471),(1590,9187564042126802657476),(1592,1108005919353659542),(1593,3579091739247999451158),(1595,7010591510958125006983),(1597,508967237542289440),(1598,74357424381469331744276614),(1601,1121514519011033236),(1603,9335178527112722612397),(1607,3800484194429753286741),(1609,9445854497302611009720),(1612,100615448576132),(1614,9076770979996407218326),(1616,9335174032860353700024),(1622,62129319977047),(1623,33249260510085932839911446),(1626,175929444081696),(1630,968389382498730167),(1632,9335174032859749687509),(1636,1603340847884836900),(1638,855785096552194183),(1639,66526628192324),(1641,14020912673427523215380),(1643,1387141674270367764),(1658,9076770979996205965462),(1659,1121518367436087446),(1664,175928370339857),(1668,9076798002144061571207),(1670,1121518367436087431),(1673,1121528813937500375),(1674,9335137996365948010660),(1676,34156213174253781957345348),(1677,1333088032240312328),(1679,633893310382759229058282627132),(1685,68727597834343),(1687,138554573168781),(1689,1819630174875230240),(1690,202317723713553),(1695,1657386792661942313),(1697,188023401357399),(1709,846779545021481100),(1715,9335065929974743187652),(1720,1139548160517439581),(1721,68727597703255),(1726,563003283426680870),(1731,1837528577726980174),(1732,9445854497302006997205),(1735,13209264929289064030255),(1737,1711543788650840109),(1743,999917328870719671),(1745,3800484194429417340950),(1747,1603336999258464292),(1753,99143944944950097314693188),(1760,193520556802065),(1762,102762089273523743349686278),(1763,968375087236694163),(1767,1153060609606721597),(1771,9445746396616225054880),(1776,1139547610023633080),(1778,1139534415213011092),(1781,1878069770868924493),(1782,14228693133),(1792,9335083949870810767524),(1794,9224480048822248685746),(1802,76473782489603824617488516),(1812,188023401275414),(1814,1878069772278210637),(1817,7010555477762455486575),(1825,1711436586065559597),(1826,11438233373679022391314),(1829,3505273228957730586668),(1831,123709689569425),(1833,1585320401457225760),(1846,136903760986196),(1854,1657386792662081584),(1855,72846340961463739788607638),(1859,11363649243207575085076),(1863,1067474069577007252),(1866,1697924137312157775),(1870,28715198291620080034103340),(1872,234199826416320516),(1875,3320796782121629925382),(1881,1396172513025105961),(1883,210015110439015),(1884,139103322218702),(1885,1072086299380477690907881259014),(1886,28715419661567709145317420),(1892,37782363340203724858834988),(1896,66526762164262),(1902,1697913690206429225),(1904,224854221955118),(1905,227056064118871),(1907,1697913689065578537),(1908,13134545706773861802025),(1911,1711436585126027349),(1915,66527366406166),(1916,3136189716049103593478),(1919,4612149942519012433961),(1920,563012082740944949),(1928,197370726719591),(1930,34156176249234388490338350),(1933,563012082741321798),(1936,11363649245956354228265),(1938,563012082740985904),(1939,1387177408666705956),(1940,1720442134777831503),(1941,1531292599561445461),(1942,188023401308247),(1943,33853944789819433645621292),(1950,1657386791655301168),(1952,1657386792527724585),(1953,175929444237353),(1957,1720443784716410974),(1960,175930249977901),(1961,1657386792661942317),(1964,30829748429675369062522886),(1969,309517956776577237111638802478),(1971,12819292332),(1974,1477295581440581649),(1978,116561924366473),(1981,229254953140309),(1986,319784162389303300),(1990,1531276106215891012),(1991,210015110160455),(1992,1720563082533199951),(1993,229254953082900),(2001,1711436586065633325),(2005,14095024016102748201013),(2017,1387164214124453908),(2019,208915598770235),(2021,1333091880732368901),(2030,13429788191944442880044),(2031,1783494178157273166),(2037,1477228511097069575),(2041,4612235513113439019068),(2056,108202661326193491427246103),(2062,175929444540433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695793 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142a020c0ed001d 0x25e26b8c1907d2 0x7942a885b91ee9 0x7b412d85ad02d6) (w 0x7740db81e481db 0x4ce08782ea81ff 0x3aec47d80a9052d 0x2b441a87450e82)) (q (w 0x196413689cd032a 0x219c42b83091afa 0x11ac55d812105ba 0x21842c1852f082a) (w 0x2b6436885d003e 0x434305840311f9 0x72c02b8255014a 0x1a8417585a905fe))) (q (q (w 0x11140d4886704ca 0x2164436885d0b06 0x8047b380cc80af 0x215c16e80f501da) (w 0x18b400f80ad00ae 0x8640e340578b06 0x3d467b8c7119ea 0x10542358abb0372)) (q (w 0x6e2052c5830c5a 0x2b63168ca10266 0x13bc023825d0ae9 0x118c2598c7c808f) (w 0xebc63686250c46 0x181c190862d01ba 0x1dc61e85df0c0a 0xe5420485ab0292)))) (q (q (q (w 0x160c1bc801f008e 0x3343258200819b 0x30f42ef860504ba 0x16ac04e80770812) (w 0x3d41bc8047072a 0x2b44338eff10ae 0x216419588450292 0x15c430885d014a)) (q (w 0x18b400f886d0b06 0x27626b896480af 0x19644e6826d0301 0xb7443388570612) (w 0x7ac2358abb0242 0x29600f88610a4e 0x2dbc02a866f0a79 0x23fc3bb87db0146))) (q (q (w 0x1e6c0a1810d135a 0x17844ad813f0f2a 0x76a051c33b09ea 0x215c13280a304c6) (w 0x1114335851305ba 0x218405288590c5a 0x19647f940a3803e 0x216405188670612)) (q (w 0x101c42e40a3814a 0x28e02b885f0146 0x2194235821f0025 0x2194260803a814b) (w 0x33d460b403b8846 0x1cec07a80c518e2 0xc2477f865910ae 0x218431680a510ce))))) (q (q (q (q (w 0x217c0518159003e 0x1054004801300ae 0xea052c86508d6 0x4c052885d0086) (w 0x11c0ec87808077 0x2df458d80f506f2 0xcec43081c105f6 0x53c10640a590b2)) (q (w 0x11b40e786a7009a 0x3f442280a510ba 0x1c6c3bc899f0d3e 0x3ba442b87df0fba) (w 0x56401d885913d6 0x15c051886110be 0x4c432801f0012 0xd8c2708a108013))) (q (q (w 0xee29581268027 0x14ac0d382d50ad9 0x273454e8674809b 0x27dc49b40578cb2) (w 0x20ec14788c31f22 0x39fa051c7590f46 0x9845ee40a5834e 0xfdc50c40ad828a)) (q (w 0xc8c1e740cd80ba 0x3360a280cc81bb 0x27ea076c14103e5 0x107c7ef41218032) (w 0x109c7968ea6824f 0x4ce1ae88f30f56 0x216208bc62f022d 0x3c6c42f413d9bc2)))) (q (q (q (w 0x45e1ae846f022e 0xb2c43e825303bd 0x50665681ba827f 0x2442e886510b6) (w 0x44c060416390c6 0x1a0c09f40c181f6 0x245454984110a8e 0x18644858dd70a46)) (q (w 0x66c08981a10c2a 0x131c060848d0f26 0x23d423787c50d46 0x158c47540c18a86) (w 0x11bc35184c7091a 0x6e43178cc1066e 0x7c6f085430182 0x58c43380c310ce))) (q (q (w 0x2182060c8650012 0x215a061c01f1e02 0x216c43080c3022e 0x304432801f0012) (w 0x2194060818b02c6 0x2442d40c390c6 0x30e061885881f7 0xcb411f85e7032d)) (q (w 0x51c2cd871118a6 0x315469a8d870e06 0x20a43b887ff139a 0x31a40098b370eae) (w 0x3c0418484f506ba 0x30c0dd85c50cb2 0x2194060816301f6 0x304095823a8027)))))) (q (q (q (q (q (w 0x1612009c8630026 0xb7432740c1897a 0x2f410040c38c5e 0x1a0c12f81e501ba) (w 0x1304060851c817b 0x3ee10e8c668183 0x3060a5846f0181 0x1334545831d0061)) (q (w 0x4c2d488650d42 0x17341b1812c8063 0x1a9c060411389c2 0x185c39286548183) (w 0x9b403641179926 0x1afc2c98c3080db 0x1b417f867d1516 0x95407d885f0a4e))) (q (q (w 0x4c0f584cd085e 0xc2403640fb90ca 0x1cdc3ea80fb10ce 0x26fc77180e101c6) (w 0x215c26d826d11e2 0x219400981eb0186 0x3ee004885b0476 0x206009808110c9)) (q (w 0x384071873700d9 0x136c18488f11dc6 0x20442b800910b6 0x216a095c23b01f6) (w 0x432096c0090f4a 0x37c1638143017a 0x136c1ae84f5089e 0x18bc16e8aa5025a)))) (q (q (q (w 0x3ec04083090256 0x8ec432801303d6 0x20642c800910b6 0x38ca05ec0c310ad) (w 0xd746d18caf0306 0x60c58940c38a4e 0x40c1ca86f90bb2 0x37409b81d700aa)) (q (w 0x22406180df0aea 0x10bc0f6832304ae 0xc442f84cd0292 0x215c27a80130d42) (w 0x218406688450976 0x216c26d8865003e 0x350c42d40318012 0x216c26d89fd0012))) (q (q (w 0x218401888670012 0x204432801f10b2 0x217406080128063 0x1a9c4a0405590ca) (w 0x216401880548103 0x216c08c823a8063 0xc202ac0310012 0x226004885b012a)) (q (w 0x217435381eb017a 0x256009886500aa 0x2f64708a390ae5 0x19643bd87730e82) (w 0x19644c380bc8183 0x51c7b6851e817b 0x1d640518d3309a6 0xc242f080c1017a))))) (q (q (q (q (w 0x1a9c04a814b06ba 0x125c02a885d0026 0x1cd43f8838d0e06 0x7c4308113093a) (w 0x159c252865910ca 0x28e018800910b6 0x238407e81530ae5 0x3fac3bd87730e36)) (q (w 0x1fc405184251636 0x129424e8fdf0e6a 0x44c04a80130bc2 0x1964432801f10c2) (w 0x2442d80310ace 0x1e3c0c78d1a8147 0x23477c833506f6 0x285c7968e29084e))) (q (q (w 0x31c38d88db1272 0x27d441a8829105e 0x196408980a3139a 0xc2402a80130bc2) (w 0xd7404480310ace 0x7c430800910b6 0x21841b7809510ca 0xc42b38865003e)) (q (w 0x2604a800910b6 0x86a009c08100d1 0x208c390826d0b82 0x207c402881711fe) (w 0xeca018c0090c7a 0x156c115405588fe 0xfd401e8a3b0062 0x1c843b0886310ba)))) (q (q (q (w 0xf6004863d1046 0x1c842e08d8f1cf9 0x201440b89ad1046 0x226004863d103e) (w 0x7da046c0971e95 0xadc5b788bb1e2a 0x2c9c5f287270e0e 0x17140448f530bd2)) (q (w 0x218c42e83f50816 0x23fc3bc8805007a 0x207c3908741135a 0x18f441188171042) (w 0x36ca01ec00904da 0x4bc26e876d073e 0xb6552802c8113 0x22204ac0f50515))) (q (q (w 0x1bbc26c850509b6 0x1c2044c00907ea 0x241ee885b005a 0x2e4433409790ba) (w 0x22408680970147 0x218c31b88610d5e 0x1d8401e885710ba 0x208449787791046)) (q (w 0x219a044c0090c7e 0x1cb4422808d005a 0x2f9431486af0e56 0xdd442d8f5300e2) (w 0x20140448cad0b8a 0xfd440b881f11fe 0x218c42e88570c7e 0xb60048637007a))))))) (q (q (q (q (q (q (w 0xf607a82271b3d 0x19e004806710b1 0xe5404284f10d01 0x38044228265099a) (w 0xbfc0a8852b0682 0x2fac408895d10be 0x1de441187410e36 0x18fc40f88051042)) (q (w 0x1054430863107ea 0xd9442d800900ce 0x1ea042c85710ce 0xccc56380590c8a) (w 0x21406284cd178a 0x216c03384230e42 0x215c205886706ca 0x208c3a088210ef2))) (q (q (w 0x25202cc0090c7e 0x18dc1a088450d5e 0x20843bc88230e36 0xfd431f881f100a) (w 0x24016885d10c6 0x217c3578906810b 0x206431b84cd010a 0x217403388670c7e)) (q (w 0x8b2044c009005a 0x2641ab8525197a 0xbdc42f833314ba 0x3142668085178a) (w 0x206446a86370112 0x218c31f88210ef2 0x19c20a88670c62 0x164004802d10ba)))) (q (q (q (w 0x2174433836510b6 0x2e44308863005a 0x20142bc80090c7e 0xb442e863f103e) (w 0x23d2016c8630012 0x25f202ccde51736 0x1fdc1f383ed00e6 0x1ce40b88ff06ea)) (q (w 0x1a643b2865f04ed 0x162042c5c511fe 0x994727405988d2 0x2260a784eb0136) (w 0x1fdc018805503dd 0x23fc4118721121e 0x18e440f8805102e 0x12045e940318012))) (q (q (w 0x2efc38788110156 0x3d640cc830105da 0xad4223855b0062 0x1c843b0881904da) (w 0x18e440b88ff1046 0x78c42240318012 0x1342c485c31a6a 0x207c402852b05aa)) (q (w 0x2431888630c72 0xb44308867009b 0x236573885e80ab 0x18e440c892b00aa) (w 0x219c02c88590012 0x218202ac02d10c2 0x78a026c02d009a 0x25626380f903da))))) (q (q (q (q (w 0x2d64422824f1561 0x52c07a8531012a 0xcec263863110c6 0x154062804d10be) (w 0x215c0d3805910b2 0xb427a88670062 0x2014410877910c2 0x216c4318639103e)) (q (w 0x2431c80b90012 0x219c2ae80088063 0x212018c03106ca 0xa4c395897d0f16) (w 0x1c8427a826d189a 0x207c40288230e82 0x205c47f802d17ca 0x218c00485c50c72))) (q (q (w 0x154c044404d8062 0x2114026885710ce 0x216c2e2802d1a6a 0xc431c881f100a) (w 0x218a026c00910c6 0x393c42240559e02 0x96469a83091a3e 0x215c07a814b0d52)) (q (w 0x19ac7a584d300aa 0x154c0168637009a 0x207c402881711fe 0x2442d85c50c72) (w 0xc2026c03110c6 0xc6026800907fa 0x15a44cd84c906a5 0x219c06f8d67163e)))) (q (q (q (w 0x105413680b9056e 0x1d0439088610c62 0x18ec40b88ff1046 0xf02026c4690012) (w 0x3a1c59781471fba 0x21640ab8b1b0106 0x1c9c38087f3009a 0x2544180867d1dc2)) (q (w 0x2ba419484470ab6 0x1d04390876109ea 0x201440c892b1046 0x92c004863f103e) (w 0x1564318031005a 0x240a041c7611e85 0x90c1688e4f0042 0x18c430f86210cc6))) (q (q (w 0x47c348814d09d6 0xbfc263802900ea 0x16dc422814d0106 0x218c29a885f0a0e) (w 0x24018863f1046 0x1fe4016805910b2 0x308c18a402181ea 0xc7404a8e8f07e2)) (q (w 0x84062814b098e 0x208c38d80f50ff2 0xc417386310c7e 0x215c01680090c6e) (w 0x86430886700aa 0x1bac3a886691c89 0x1d0440b8cd7053a 0x1c84574826d0cb2)))))) (q (q (q (q (q (w 0x18fc40c80651046 0x13442c81db0012 0x844118721005a 0x24018863f10b6) (w 0x393c68f402990c6 0x4ec35481030612 0x1f40a780f509d6 0x934422802910ae)) (q (w 0x18dc42d80210cd6 0xc40048863005a 0x218c47f8faa8043 0x23844118761102e) (w 0xd94433863f1032 0x169a010c0090042 0x11d411488591dd2 0x1c6c27a807301ea))) (q (q (w 0xb9c40c88d51046 0x215c1258aff0c6e 0x205c47f8be50a5a 0x216c2e28d3f07da) (w 0x207c402802d0042 0x218c00480310c7e 0xb6002843c8053 0x22014c0090052)) (q (w 0x218c01080291a56 0x131c132804e8043 0xe5403f86c28053 0x3d4132831d138e) (w 0x10c010403183da 0x7cc08281ae809b 0xbca02ac56b1306 0x15202cc6a50582)))) (q (q (q (w 0x18c4630852b0736 0xc342d089ce80ab 0x1ce202857a80cb 0x219a025c4eb0095) (w 0x9a03fc151150a 0xcbc0a1810d00d6 0x2eac47e825b04be 0x3d640c381dd042a)) (q (w 0xbfc180818302a2 0x257417188670ab6 0xac405c88111476 0x8443082e10c6e) (w 0x208c3a087210ec2 0x2431d881711fe 0x1874177800e804f 0x2a9401889c701ae))) (q (q (w 0x3d405285b103da 0xb840d3818700ce 0x164046406b8042 0x2064495804d10b2) (w 0x13601080090c76 0x136026806b10b9 0x1f414a826b0ac1 0x208c3a080090612)) (q (w 0x1ac026886680d7 0x18ec0138857034e 0x9e42d800910c2 0xa64669807f10bd) (w 0x20643a088e11f86 0x18f418380211046 0x9e0048861004e 0x4417f8e151789))))) (q (q (q (q (w 0x61c04988fd00aa 0x156c0c1807b00da 0x21841708a3b0c8a 0x208c3a087210042) (w 0x216c211881711fe 0xc2026c027018a 0x3d40c380a50b62 0xb840268857034e)) (q (w 0x31442d802110c2 0x7f44114027804e 0x10ba018c0090c76 0x131c42f833b04ce) (w 0x1c442e80590d4a 0x18c4010802710b2 0x2442d863b10c2 0x9e004863b0146))) (q (q (w 0x13618385f50651 0x16631e83650145 0x772013c009004e 0x373c34885fb0bfe) (w 0x149c0a887830cae 0x1ef40fb894505fe 0x1c1c72280030152 0x8436d87270dd2)) (q (w 0x9b462687411032 0x18dc15882e311f6 0x1c8451d81830ab6 0x9c31d8823099a) (w 0x4842f240038012 0x23ec3a080030602 0x18ec41187210ab6 0x2b9a001c4230012)))) (q (q (q (w 0x217415c885f0062 0x84001885900e2 0x18ec40c892b10b6 0xefc01e40038012) (w 0x370426984d709ba 0x2174068884517ba 0x24bc3bc80210c6e 0x219c004863b1042)) (q (w 0x219c01080430846 0x2b345e081fe80d7 0x149c439833b1b4e 0x1c442e82b910be) (w 0xc42b806b10b2 0x216c01085e110ce 0x205c4d6881911aa 0x9c31d88210ef2))) (q (q (w 0xc400c40038012 0x23ec14b89fb0ab6 0x13e45f940198612 0x3ca424d8bfb12ca) (w 0x11d442e40318cb2 0x369c5dc81fe80d7 0x1a6c2fe85270676 0xc403588590366)) (q (w 0x31541d1801910ae 0x148432c83091632 0x23844d688ff0006 0x1d84390874111aa) (w 0x18ec4118819102e 0x216c01380210bc2 0x149c29d40038012 0x2114086824480db)))))))) (q (q (q (q (q (q (q (w 0xc1c010804301a2 0xc3a0804d10ae 0x2431d88230ec2 0xcec370407b90b6) (w 0x217415c885f02ba 0x8403d885900e2 0x206446a800310b6 0x1c600480270c76)) (q (w 0x13c427786c71bd9 0x7341448a0b0aa2 0x50c2b082d1033e 0x9ac19882cf01ea) (w 0x164c0fd80c510be 0x19408d807d092e 0x196458c8abd19a6 0x215c31a807110ce))) (q (q (w 0x1d843a088e1009a 0xc1c31d88231032 0x8442d800303ea 0x269c01340038012) (w 0x15a026c0090006 0x238400282a51e5a 0x18e440b88db1032 0x10f402683090012)) (q (w 0x240138003000a 0x544542885e8007 0xc010835f0b7a 0x198c64340278012) (w 0x2a140178209096e 0xbe2d8852b0aee 0x6c169818306d1 0xa64135826f04e2)))) (q (q (q (w 0x217c0ac8f210f76 0x2fa407a87f9005e 0xc7c013884510ae 0x1c6c3b088190042) (w 0xb9c31888230e82 0xc31d80670c6e 0x3184150401b8012 0x40461e81f2804f)) (q (w 0x102420c80770cca 0x5241ca817f0b5e 0x1a7c4228be9046a 0x994013885f02b2) (w 0x19c00d82ff099a 0x1c6c010863709ea 0x24001863b1046 0xacc75c817a8037))) (q (q (w 0x14ac2bb8a850b52 0x3792017c6a518c2 0x2e0442c84bf0896 0x84352802f10be) (w 0x24001863b1032 0xbc00d885c805f 0x24430855d10ce 0x3c1918c768037)) (q (w 0x2a9426686b711a2 0x164c0878690805f 0x56434f8cc9108a 0x13341d5802f10be) (w 0x1c6c010806701ea 0x205c47f881911aa 0x6c75988570aa6 0x2431d88230e42))))) (q (q (q (q (w 0x198c027402f8006 0x217c2d484c718be 0x217402188591dd2 0x206446a8021005e) (w 0xc004863b0036 0xc31b886705ce 0x1122017c85b0012 0x1ac42c8ee90366)) (q (w 0x2c6442b83a30062 0xc24290801918aa 0x1c843b080210bc2 0x238446a88230e82) (w 0x18ec40b88ff1032 0xbc32c801b0006 0x158200cc00910b6 0x215c135818300fa))) (q (q (w 0xbc33c84d50aaa 0x1c6c3a088e10032 0x216c31d88231032 0x16400cc0090006) (w 0x35cc004401b8012 0x1740c48964805f 0x2422083fb03d2 0x56479385328063)) (q (w 0xa94220802f0062 0x1d0438d80051e5a 0x236c40c88e11046 0x1de440b88ff135a) (w 0xd7400486391042 0x27c402e83fa805f 0x1104017806d06aa 0x1432c8f2d054a)))) (q (q (q (w 0x206447088230e36 0x20843bc881711b6 0x6c1ae80090c72 0xc00c8005087a) (w 0xe00480210bc2 0x2dbc05b815516b5 0x205c47f8949119a 0x2631e881f100a)) (q (w 0x6625c85e30729 0x6e2bc818d07f1 0x1ba412080150d69 0x9cc05880e7007e) (w 0x173c15a82bb06c2 0xb5c2e6818d1dce 0x1904411871b0e42 0x8627a828c802b))) (q (q (w 0xbe00183131189 0xa7a018c0030ccd 0x3d40038379008e 0x1874017403f8006) (w 0xbe2d482cf1a2a 0x121a021c00302de 0x171440b828501be 0xc31b828c808f)) (q (w 0x34243188860809b 0x11a42398247008e 0x10540268de5097e 0x218c31c803910b6) (w 0x219c021804f8006 0x162c23982de8087 0x10c42b805985b2 0xc433803910b6)))))) (q (q (q (q (q (w 0x68403086868087 0x16202ec00304aa 0x2d454240598006 0xc2d48631004e) (w 0x1961728452804f 0x12cc033c3a9001d 0x10541a782191b3e 0xc13d8f670c6a)) (q (w 0x9ec035c0cf092a 0x54430406d8006 0x13c01c85e1004e 0x215c438806c804f) (w 0x10c4338003004e 0xc438803e804f 0x10e1588064807f 0x219c01c802710b5))) (q (q (w 0xc08e842a804f 0x22fa027c62d0073 0xbe001816f005e 0xbc027c46b009d) (w 0xbc2f08020805f 0xc0138867009e 0x8414888ae8043 0x860018027009e)) (q (w 0x219a017c5c518f5 0x8600180210086 0x9ec433887100d5 0xc0138021111e) (w 0x8423583a68043 0x860018867082a 0x2192021c631076d 0x1a8408b4027804e)))) (q (q (q (w 0x94400182cb023a 0x218408e8de110ba 0x2762032c003003e 0x20408b885d0976) (w 0x7c43086a10b06 0x1232032c00300ca 0xc2458de10546 0x1940a0886280d7)) (q (w 0x9c035885d10b6 0x3042010c02110ce 0xd9a013c0030622 0x47408840658006) (w 0xbfc00c406b8006 0x5242c98403139e 0x100442286030c12 0x23844388511079a))) (q (q (w 0x4c440c85c30b9a 0xc43288610c76 0x5bc0108055059e 0xea40b840558006) (w 0x34ac590886109a6 0xc010886510c6 0x19ac27a86ab00aa 0xc42d82790042)) (q (w 0x846b9886480ab 0x14440f9406d80aa 0x3f1c254821510e2 0x218401d839b0b26) (w 0x364c466833909c2 0x205c3b088e111fe 0x18f409888231032 0x840b786590bc2))))) (q (q (q (q (w 0x52c06c40718006 0x34bc5ad81ed092e 0xd642c983b10b7e 0x218429582d50076) (w 0x219403888631a56 0x84335806d10ba 0xee001805502de 0xab202ac5c50b45)) (q (w 0xad40e1826b02a2 0xc0c0d684a9030a 0x23841a38d9305fe 0x3b743b087210e36) (w 0x4c431d88231032 0x3a036c0030cb2 0xea45f48243046a 0x544d48861108a))) (q (q (w 0x134c2f0885b082a 0x9e4038c0031642 0x1ee001885b0042 0x1cac1488c1910b9) (w 0x3d0c197830308f2 0x1d8447088051b26 0x208c40c881f0b96 0x18fc1258b210262)) (q (w 0x196442d807b10c6 0x1b203dc0030042 0x178459084e110e2 0x1fe001807b0042) (w 0x3d0c19784791245 0x1d8447088050b96 0x206440f8b210262 0x218c31f824b1046)))) (q (q (q (w 0x1964432807b00fe 0x14a201dc03b0042 0x34c155407b91be 0x2fb203fc00304fe) (w 0x16442b4081873a 0xb340d2847280b3 0x215c16c82df00fa 0x2182041c0030042)) (q (w 0x20c00380df1dee 0xc02c885b10ae 0xf3401f884480b3 0x21742bc80e910c6) (w 0x205c47f802110c2 0x16431f881f100a 0xc42b800710b6 0xec001885b0522))) (q (q (w 0x20e4698f40807f 0x2592042c03b10ad 0xa94796844117e6 0x205c46d88230ec2) (w 0x2261ae855f0c7a 0x2184001800b0cfe 0x1640108085000e 0xee001803f0076)) (q (w 0x7740f082051999 0xfe00181a505b2 0x10201dc03b10c9 0x18b446684d31a1a) (w 0x32741ab8b888083 0xaec15a80df0c22 0x210c41e87210fca 0x2764430818d0082))))))) (q (q (q (q (q (q (w 0xc316801f1576 0x13c06480210b06 0x15443140418076 0x10402cc85710c2) (w 0x13c00f80210cb2 0x108c736885b0076 0x21c42b740418076 0xec0b7811d0072)) (q (w 0x174047404f8006 0x136c0568863108a 0x116403f800f195a 0xb2c0b784b105fe) (w 0x217400f8861023a 0x104001803b08de 0x7c0e9404f809e 0xc26084c480ff))) (q (q (w 0x1a9c6c48619010b 0x13c2c1807f10ba 0x217203fc0410076 0x1fc23788610976) (w 0x13c020803b003e 0xec00f80588083 0x1040108659009e 0x1061ae89268043)) (q (w 0xe0a010c02110ad 0x1c5c02d81c5003a 0x32641c0401d8ee2 0x9ec2428871154a) (w 0x8401d862f05b6 0x35c40d540218006 0x345430e83130006 0x292a01dc0030b52)))) (q (q (q (w 0x84c027c5d50be2 0x24ac470803b10ce 0x219442c863d1032 0xc167816f0042) (w 0x18c436985448077 0x218447e852b05aa 0x11dc4cd80470d1e 0x1abc43183130b4a)) (q (w 0x208c39088570042 0xc0a4881711fe 0x1fe6958860808f 0x11c4338213081a) (w 0x208c3b0901d108a 0x219442c88630c7a 0x13e001804e808f 0x19ac58c87d70379))) (q (q (w 0x216c01d8046811b 0xee00184f50042 0x1d12023cf850121 0x189415a854f0bba) (w 0xbfc2c982ad04d6 0x196425089cd0ce6 0x2ed46e240918006 0xaec5b7861104ea)) (q (w 0x26b447f8939056a 0x20d4414882f0e42 0x25632c8e2c8127 0x1d1415a85d30575) (w 0x1b040078035012a 0x2443958f2f02f2 0x24c5cc8e430ce6 0x63418285a30b9e))))) (q (q (q (q (w 0x219c32c84a10a5e 0x2ff40f940358006 0x25e0a282c28123 0x15c42eb83130121) (w 0x12843588a4a8123 0x26647088670bba 0x26447e85a90121 0x128c4308c61096a)) (q (w 0x216c31e881908ee 0x84432885710b2 0x246001803b09ea 0x292c0988b99016d) (w 0x11c35940998942 0x6f411c82870466 0x364c18180091136 0x14bc32c88cd011a))) (q (q (w 0x208c38d87210ec2 0x23fc40c88e11256 0x843208867102e 0x3e1421440478006) (w 0x125c2a082e9050e 0x7e411e8b77061e 0x19ac1fa80b31e82 0x22ec4a880030496)) (q (w 0x2164431824b1e86 0x13d4357852f16de 0x208c38d87210ec2 0x205c47f88191256) (w 0x207c40288210ef2 0x24402380210c82 0xee43288570076 0xec023cd730059)))) (q (q (q (w 0x2274315888e811b 0xee01d8021011a 0x140428284d70101 0xe944f240819792) (w 0x2162046c003055e 0x8430d40918042 0xec43388630006 0x3fc02e80668137)) (q (w 0x3704422825f08ba 0xbfc4e68833125e 0x19640b7811d011a 0x216442b862b10b6) (w 0x84c01d801f0b06 0x176001866b0042 0x154438c83271409 0x3541a880951286))) (q (q (w 0xe5c1ce8335018a 0xea42c98f2f006a 0x27345cc8e430ce6 0x63451b80930b9e) (w 0x196442d830500ba 0x215c2c1852f0c56 0x84c01d801f10c2 0x26c01088590cd6)) (q (w 0x153201ac8630006 0xaba02ec00305fa 0x19e00180210cb6 0x5bc08e82cb0626) (w 0x2182046c00310ce 0x6340d8402f805e 0x7c017808c812b 0x1aa046c03b006a)))))) (q (q (q (q (q (w 0x18ac42d862d005e 0x178400f84f50d5a 0xd4048808d0cd6 0xb2c033402f8076) (w 0x19e001816f023a 0x94c1d4868303c9 0xaf4329808f08e2 0x5bc08e82cb00ce)) (q (w 0x43400d80030042 0x7c27a802f10c2 0x6e42b80350076 0xaaa017c003054d) (w 0xc17a40358006 0x23600182a88077 0xaba047c0030559 0xc438409b8006))) (q (q (w 0x29600180da8147 0x582055c0030195 0xc13d40ad8006 0x2ce001827c8163) (w 0xc6205ac0030625 0xc18d40b78006 0x2f600183248173 0x2762060c0030589)) (q (w 0xc19f40c38006 0x326001834a818f 0xe3a065c00305f1 0xc1d440cd8006) (w 0x34600183ca819f 0xf52069c00307a1 0xc18740d58006 0x36600183d681af)))) (q (q (q (w 0xf6a06dc0030461 0xc1ef40dd8006 0x3e6001840e81cf 0x10b207dc003082d) (w 0xc75040fd8006 0x406001843281ff 0xf62082c0030701 0xc228410f8006)) (q (w 0x45e00182bc8223 0xa4208cc0030841 0xc230411b8006 0x4860018192823f) (w 0x1a095c00305e1 0xc24440078006 0x4be0018492825b 0x12aa09bc0030929))) (q (q (w 0xc25a413b8006 0x5160018452827f 0x17ca0a3c00305b5 0xc1ac414f8006) (w 0x476001811c82a7 0xdc20aac00302dd 0xc1f941578006 0x576001841282b3)) (q (w 0x2a0b0c00302d9 0xc16c400b8006 0x56e001815a82c7 0x16920b2c00305bd) (w 0xc0b4416b8006 0x59e001816682d3 0x130a0b6c0030b15 0xc2dd416f8006))))) (q (q (q (q (w 0x5de001838a82e3 0x18ca0bac00302e9 0x3ec42e40038006 0x5e643188670036) (w 0x12747648bed1f8d 0x23846c9804f094a 0x173c2e687611256 0x18e409888231032)) (q (w 0x21940aa86590a5e 0xb3c00d885d1a26 0x1aa027c09102f2 0x2194353811d022e) (w 0x2174027885b000a 0x6c0108155059e 0x63403d404f8122 0x364c13983ee80f7))) (q (q (w 0x3b9c15a85211f1e 0x1c843b08659031a 0x23fc40c88e11046 0x21b4432863b102e) (w 0x217404881790a5e 0x49a0bdc04f0036 0x44c03d8133003a 0x38c1ae818d0cb2)) (q (w 0x216c00ec04101c2 0x5e4048804f02f6 0xc42ac404190c6 0x6e00d885c8063) (w 0x8409f8c030259 0x1a9442d802710c2 0x9e43385670b52 0x4c4181830b087d)))) (q (q (q (w 0x2592027c3471642 0x3f1c1ca84a50062 0x16ac1e48a4b1dde 0x4b46c988cd0b26) (w 0x170c3b088e111fe 0x4c44118819102e 0x4fc29580210c7a 0x216c3188c610cb2)) (q (w 0x218400f8865000a 0x6c0208091004e 0x11ec34d402790c6 0x11b401c40318cbe) (w 0x9c42b40398c5a 0x17b479e8282804f 0x1ffc69f85eb0cbe 0x17143a680550eae))) (q (q (w 0x109a020c24b012a 0xcd43f685e91fba 0x6444b286bd07da 0x1d940d8865f06b6) (w 0x208c3b085ed11d2 0x207c40288191256 0x205c47f85c517ca 0x244013852f0c76)) (q (w 0x9ac047407b90c2 0x15b40c182b5016a 0x208c0ab87210b86 0xccc1a880110c76) (w 0xb540a987151452 0x8403d852b0c62 0x46048886702aa 0x219403dc11d1609))))))))) (q (q (q (q (q (q (q (w 0x4600d88670022 0xe4432802700fe 0x172c425407f8036 0x2d6c55e8e9503ea) (w 0xec42df863f0262 0x152c42c88650b26 0x1fc29582d502a6 0x84008866b0cb2)) (q (w 0xe40aa80270bc2 0x2cc0f940118036 0x9c29780408073 0x23203fc8610022) (w 0x4e443c80a10216 0x90c04380f30c4e 0x13ac13281771c9e 0x50c3b08f4305fe))) (q (q (w 0x141c4a88823108a 0x1fc00f82e50c7e 0x44013824b0036 0x1fc00f886510ce) (w 0x16c00b80be80ff 0x203413a84ed0002 0xd0c019876f0efa 0x3d0c7a8832f0606)) (q (w 0x1d8438d88e10ef2 0x208427985cb09a6 0x2c844118819102e 0x18dc31f81310d52) (w 0x6c22285e10a5e 0x4402a824b0cd6 0x5e013807f0cb2 0x1fc32c805510c1)))) (q (q (q (w 0x2192008c011004e 0x4600b8011003e 0xf1a00bc2370c01 0x2194008885b0042) (w 0x3c9400b858080ab 0x1a8c43388610b8a 0x19c08b82ff00d6 0x15400f82cb023a)) (q (w 0x6c013802102aa 0x219c0208108802f 0x5c02a801f0a5e 0x4601080270022) (w 0x196400f85e100b1 0x44013801700aa 0x5b4087401190ae 0x5e008816302ca))) (q (q (w 0x2194165803f021d 0x5540488017014e 0x440b1816502b6 0x6e0408b5a802f) (w 0x21140ba84d30ae9 0x17dc680823717f6 0x4400580e5065e 0x2dfc074880f002e)) (q (w 0x1d8400580f510ba 0x24bc40b88ff1046 0x244008863d1042 0x44003886110ce) (w 0x3ec433402190ca 0x2542010c02110c6 0x5c12580110016 0x12a010c02110ca))))) (q (q (q (q (w 0x128400d40278296 0x24bc40b88ff0cb2 0x14bc42e863d1042 0x4400580910cfe) (w 0x2dfc42e401b802e 0x92c279807911a6 0x2384495867f0036 0x2014410892f1032)) (q (w 0x1d840728bf3103e 0x2c048863d1046 0x9a00dc0170022 0x5c008800700fa) (w 0x1e43280210036 0x3d9a00bcc01013d 0x6e060801101ba 0x44003814701ea))) (q (q (w 0x440a3801a800f 0x1e003885a8037 0x1e0038c510121 0x3c407580e7001d) (w 0x1c0a380b10036 0x40c05740078022 0x3cc04380610272 0xf4c11a40118292)) (q (w 0x97c0a48011001e 0x2f8c26983cd108a 0x18f440b88ff119a 0x219c32c8863019e) (w 0x10c430401b85ca 0x37c1cb8bbb072a 0x37040f384ad1752 0x17dc4a888451756)))) (q (q (q (w 0xccc0a18149188a 0x2d4132813701a6 0x1de44978b6f099a 0x1d8439088d511fe) (w 0x208c40c88171042 0x6c335885f0c76 0x3b200dc007082a 0xec031806f00ba)) (q (w 0x524008800f02c2 0x134c26e83cd108a 0x219c0678b2100e2 0x215c00d8863028a) (w 0x6e42d886510b2 0x8662e83910e55 0x1c05a84cd01a5 0x6e00d885c804f))) (q (q (w 0x58c0b688f50209 0x1f24422403b8c6a 0x34401383330292 0x20843bc8415099a) (w 0x2fcc01040278c76 0x9c43386591232 0x20843b0892f01ca 0x217c01d863b1046)) (q (w 0x216400380f50016 0x2940b080348043 0x6c0108864804f 0x2200dc85d10b6) (w 0x262ca8f511f8e 0x2384004804d10cd 0x18ec41188190ec2 0x6c00385e110be)))))) (q (q (q (q (q (w 0x2642e885910ca 0x6e06b89f717c9 0x125c27c805f0d35 0x205c47f881911aa) (w 0x243c29e801a8043 0x204c2fb880f188a 0x26b440c88d512a2 0x1d843908b6f0ef2)) (q (w 0x23fc410892f1046 0x6e19d863d102e 0x1b941a280a90155 0x2bd41c68ccf076a) (w 0x4c46f58be30852 0x84c32c8e431732 0x2384495842310ce 0x23fc42f8b6f1032))) (q (q (w 0xd6003863d102e 0x6c0868683015d 0x33c01a866b04ca 0x1c004886310be) (w 0xdc07f401b90ae 0x6147e582bb0c86 0x1284336804f0852 0x24ac411871b0e42)) (q (w 0xd600a863d1032 0xe1c17f81bf0651 0x13e427e80211da2 0x20843bc88230ec2) (w 0x1dc0a780528043 0x5245f4839511fa 0x211443080b504ca 0x5401a886710c6)))) (q (q (q (w 0x208c3b084231a02 0x1c00d80090c7a 0x37ac273401590ae 0x36ca00dc92b1e56) (w 0x1cc43dc82690ed6 0x1a6c34c83c909c6 0x235424b803100be 0x5442e40318676)) (q (w 0x3dec24b80b8802b 0x108c0b584771336 0x23fc41187211032 0x2d442f863d102e) (w 0x847bd4035800e 0xd4125832f0676 0x2dbc42f809910ce 0x1d8400a85e10d5e))) (q (q (w 0x23fc40c88e11046 0x1c004863d102e 0x233200ac85d10ae 0x544324021886e) (w 0xd620d89ec802b 0x219c07a807d05a1 0x58c31a80b10232 0x27dc34b403782da)) (q (w 0x1bbc622805f0a7a 0x84c42f80b50676 0x140472984970942 0x26b440c88d50846) (w 0x2dfc3bc881711fe 0x2c31e8821125e 0x13dc4eb403b800e 0xf419d835706fa))))) (q (q (q (q (w 0x24ac01d84d310be 0x1d8407287791032 0x2c31e88211046 0x540048037000e) (w 0x2642d886510ba 0x3c05281610135 0x37c08240158256 0x58422e4037818a)) (q (w 0x21142698011001e 0x1f0441d8dc1119a 0x84c19d8c29019e 0x2aec736885f10ce) (w 0x7ac08e862d0ca6 0x5844714011800e 0x5b408780c9020a 0x2201dc62d023a))) (q (q (w 0x196408340118022 0x46008885a807b 0x217c4308bc310c5 0x219c003801f1cda) (w 0x216c08e862d0ca2 0x4600480110d5a 0x249441d867110e9 0x217201fc659119a)) (q (w 0x4740a280118022 0x1c42f40418012 0x3147c9883a8087 0x1a4432b815d11d2) (w 0x2f945b783168097 0xeec401883d1cfa 0x12c24b88fd13d2 0x171468c85930b2e)))) (q (q (q (w 0x2164431833b07ea 0x144c0218527016a 0x4442d811d0c5a 0x7c43080410012) (w 0x251c34c40418012 0x24fc1dd883b17ca 0x644025849711fa 0x16042c985970b32)) (q (w 0x2254443833b0afa 0x22a4090803b016a 0x22b400f88ab0b8a 0x1c08e862d0a26) (w 0x24008885b0082 0x11ac0518c0c8023 0x211201dc007082a 0x303c0c6810d0586))) (q (q (w 0x7c430886310ae 0x9401580110012 0xec641819d02de 0x2423584150146) (w 0x5bc2574025800e 0xae235862d0162 0x2e64010859f0139 0x24c32c867b185e)) (q (w 0x173c19d821310ce 0x217c0c685810b9a 0x356c0f84021800e 0x524087800f00de) (w 0x13c404583e106da 0x3f41ca8403019e 0x16042e180b501aa 0x21840c68097108a))))))) (q (q (q (q (q (q (w 0x243508011003e 0x218c010c8610042 0x7c0a3885710b2 0xee01280110012) (w 0x2164004801f0041 0xd400b40218022 0x181c03a8a9b022a 0x144024884507c6)) (q (w 0xc847b381b5008a 0x41406687c90a0a 0x1f0426980c1025e 0x24fc01e80f50ee6) (w 0xcec316821310ce 0x1c00f885910be 0x70424b80f8802f 0x2f4062815102fa))) (q (q (w 0x2d435080b7018e 0x840b88857002e 0x2164431885f10c2 0xec0088009003e) (w 0x5e42e8007004a 0x1c42f8a5710c1 0x24008801f0043 0x1f546d34025802e)) (q (w 0x54409781830362 0x2d4063802f11de 0xac42c8bc310ce 0x215c29380b1001a) (w 0x94061885f10c2 0x5c0088009003e 0x2642d885d000e 0x36004804710c9)))) (q (q (q (w 0x68c0b3803901b1 0xc8c166401185c2 0x218200bc163033e 0x2426d88cd14ce) (w 0x323c4444025803e 0xae003862f0de6 0x1c4448c8f1115 0x4d401b8c72805f)) (q (w 0x218a01ac4db0942 0xde006886700ca 0x9601b80250019 0xd201bc445057d) (w 0xac01780c30016 0xdc42c84a10c56 0x3400f800909b6 0x5040044025804a))) (q (q (w 0x2332004c025001a 0x37c16981832022 0x26b431781470162 0x2442e400d91fe) (w 0x1b42708b208013 0x2a9464c8016804b 0x5e058802701b2 0x9e08e81eb0ca9)) (q (w 0xae004811b10b5 0x216c433802910c5 0x13d400d40298012 0x205c47f88590012) (w 0xa4021863b1032 0x92450a401b8056 0x10c40a688451442 0x7c430818d09d6))))) (q (q (q (q (w 0x1a9c013811f10ae 0x216c431886508da 0x6e02180090036 0x2d6c252811b10b1) (w 0x3812014c0090b3e 0x3bc6e38101034e 0x5a406d800f083a 0x2c431a816302da)) (q (w 0x1812015c0b5000e 0xb84323894b07fe 0x218430c86230422 0xbfc19c80d30246) (w 0x1304051814b00ae 0x58c42b844509ea 0x19ac004800510b2 0x364c00385c3005a))) (q (q (w 0x138426f876111c2 0x4c459088231032 0x6c01686590c76 0x4440ac8ac2805f) (w 0xbfc1708011002a 0x137c19c805710c2 0x215c01188cd0d32 0x238427a80a3002e)) (q (w 0x1442c86591032 0x205c47f802d0012 0xb432c8fa30c76 0x18ec40c88e1005e) (w 0x46432801b0086 0x6a00ac02d0035 0xc0074017804a 0x21841a3812905fe)))) (q (q (q (w 0x52c2608aa50112 0x238432c8fa30012 0x1f400580b11032 0xe00d80430c76) (w 0xc051801710ad 0x1442c8011002a 0x81a001c8650036 0x6c2b38043007e)) (q (w 0x19743ab8bf2801f 0x137c491845b1ec6 0x19641058527001e 0x3e021801b0ace) (w 0x1ca008c9ff0acd 0x3fcc24b851f1276 0x50c00884d31246 0x8841058b73001e))) (q (q (w 0x215c1ae85670cb2 0x6c021886110b2 0x1854013846f003e 0x32c08e864f0c32) (w 0xc00486a703d6 0x23342908e9c801f 0x19646238d93056a 0x1c8446a88e1107e)) (q (w 0x1f8c3f388670ec2 0x20ac0c680130fd6 0x10c43088570a4e 0xc00f801b088a) (w 0x276a008c00f0012 0x2332009c00700d2 0x364c15a8c471d3a 0x1c8446a88e1107e)))))) (q (q (q (q (q (w 0x1fac3f187e70ec2 0x149c415818d0416 0x10c32c801b09a2 0x5400e8860802b) (w 0xc31b801f0036 0x4c4338857001e 0x6c22280090022 0x1e540628ae6801f)) (q (w 0x74406f800d020a 0x7c02188610a4e 0x6c2b381470c5e 0x240a3839910b2) (w 0x218c00780030c5e 0x3600380688007 0x3e343db80311765 0x1a6434d88e90b92))) (q (q (w 0x23fc3bc833b00be 0x208442c892b11aa 0x2d42638819102e 0x217c432863b0236) (w 0xc00484f5001a 0x3642b800710ce 0x1724181830b1d79 0x2af40148b210b96)) (q (w 0x21942ca8b5b0262 0x34007c85b10be 0xaa006c0070006 0x18ec4118761196a) (w 0x2c001885b10ca 0x3c433400d801a 0x360038003001a 0x57c41d83771725)))) (q (q (q (w 0x19642ca8f1b1d6e 0x2184010807b10ce 0x7c001885f10ae 0x1c004800d10b6) (w 0x3dc51f8124801f 0x3c445a0818305a6 0x219c42f88610b8a 0x3c0588147045e)) (q (w 0x7c42d862d08da 0x1c0018009001a 0x1af438280ac801b 0x46016800c801f) (w 0x3c30880010175 0x23845278bbd0a72 0x172c725872111aa 0xc0c18588231032))) (q (q (w 0x2af431d81311642 0x1964006859516b6 0x10c00880031a56 0xc0c01980828003) (w 0x23844028f43065e 0x172c26984df0ec2 0x208c40c881f09e6 0x18fc12581311642)) (q (w 0x1aa400680090002 0x4433580030bc2 0x5cc00c40018c6e 0x28c0a588151092) (w 0x207c24b82ff100a 0xe8431d8b5b157a 0x2400088890536 0x1784354800d088a))))) (q (q (q (q (w 0x18dc008866b0006 0x248c4664001800e 0x165432c88bd177a 0x3e001800d0022) (w 0x201400781510179 0x207c17f88d511fe 0x18ec55e8819102e 0x58c021859516b6)) (q (w 0x3e00080110006 0x54442c80a3011d 0x163c393871108ae 0x1c6c17f830301ca) (w 0x208c11187b30ec2 0x2c007863f0496 0xc00082b10162 0x6008800d000a))) (q (q (w 0x111408e8069111d 0x1c0048001001a 0x1fec0014005828a 0x219c021800b801a) (w 0x44324005800a 0x400281ba8003 0xbfc1408c14800b 0x4ec199808d02a2)) (q (w 0x28c04284430c4e 0x2423780030982 0x7c01080c2801f 0x3c43340038006) (w 0x2400080031bc2 0x32001c043000a 0x2c4304005806e 0xc00f80050086)))) (q (w 0x4f443340038002 0x51c00680090ace 0x217c00580030002 0x1c000801f10c2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h15 h28 h31 h32 h36 h41 h44 h52 h58 h59 h63 h64 h76 h78 h96 h100 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3919 u12 12) u15 15) u76 76)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2695793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1085 21),Z2046,Z2906⟩,⟨⟨(R Z296 u69 69),Z4047,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1274 121),(R u37 Z2291 37),Z3192⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1501 32),(R (R Z2458 u44 44) u64 64),Z3473⟩,⟨(R Z934 u81 81),(R (R u36 Z1841 36) u52 52),Z2682,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),(R Z2112 u97 97),(R u121 Z2941 121)⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,Z1325,Z2341,Z3301⟩,⟨(R u78 Z722 78),(R u79 Z1591 79),Z2486,Z3515⟩,⟨Z968,(R u37 Z1911 37),Z2771,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1193 32),(R Z2168 u122 122),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4163,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1372,(R u78 Z2368 78),Z3326⟩,⟨(R u79 Z776 79),Z1729,Z2579,Z3570⟩,⟨(R Z1010 u28 28),(R u37 Z1961 37),(R Z2804 u117 117),Z3759⟩⟩,⟨⟨⟨Z173,(R (R Z3933 u12 12) u76 76),Z173,Z173⟩,(R Z1229 u96 96),Z2219,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z528,(R (R Z1441 u76 76) u96 96),(R u63 Z2399 63),Z3417⟩,⟨(R Z904 u17 17),(R u36 Z1775 36),Z2627,Z3619⟩,⟨Z1039,Z2009,Z2859,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),Z2053,Z2910⟩,⟨⟨(R u79 Z334 79),Z4057,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,(R u101 Z2311 101),Z3200⟩,⟨(R u79 Z660 79),(R u32 Z1513 32),Z2467,Z3493⟩,⟨Z943,(R u37 Z1873 37),Z2691,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z408 1),Z4133,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1337 u122 122),(R Z2352 u14 14),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u79 Z757 79),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3522⟩,⟨Z972,(R u101 Z1933 101),Z2790,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1199 32),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3096⟩,⟨Z479,Z1381,Z2372,Z3333⟩,⟨(R u79 (R u78 Z805 78) 79),Z1755,(R Z2588 u122 122),Z3577⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1972 37),(R u63 Z2814 63),Z3763⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4017,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R Z1234 u96 96),Z2250,(R (R Z3155 u117 117) u127 127)⟩,⟨(R (R Z537 u12 12) u15 15),(R u21 Z1452 21),Z2413,Z3424⟩,⟨Z921,(R Z1791 u33 33),Z2639,Z3645⟩,⟨(R u21 Z1046 21),Z2019,(R (R Z2880 u52 52) u64 64),Z3791⟩⟩⟩,⟨⟨⟨⟨Z35,Z3837,Z35,Z35⟩,(R u85 Z1112 85),(R Z2060 u100 100),(R u57 Z2927 57)⟩,⟨⟨(R Z349 u69 69),Z4063,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,(R u101 Z2320 101),(R Z3209 u122 122)⟩,⟨(R u78 Z708 78),(R u78 Z1532 78),Z2474,Z3501⟩,⟨Z954,(R u101 Z1891 101),(R Z2699 u100 100),Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),Z2144,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z420 1),Z4141,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1341,Z2356,Z3317⟩,⟨(R u79 Z763 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2547,Z3540⟩,⟨Z982,(R u101 Z1937 101),Z2794,Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3915,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1205,Z2198,(R Z3101 u122 122)⟩,⟨(R u78 Z492 78),Z1390,Z2376,Z3341⟩,⟨Z883,(R (R Z1760 u97 97) u100 100),(R Z2593 u122 122),Z3591⟩,⟨Z1023,(R u101 Z1987 101),(R u63 Z2826 63),Z3773⟩⟩,⟨⟨⟨Z285,Z4027,Z285,Z285⟩,(R u57 Z1245 57),(R (R Z2271 u76 76) u100 100),Z3178⟩,⟨(R u79 Z555 79),(R u85 Z1481 85),(R u79 Z2426 79),Z3430⟩,⟨Z925,Z1811,Z2644,Z3652⟩,⟨(R u85 Z1066 85),Z2025,(R (R Z2885 u52 52) u64 64),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨⟨Z388,Z4117,Z388,Z388⟩,(R (R Z1314 u28 28) u58 58),Z2330,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨(R u78 Z718 78),Z1544,Z2482,Z3509⟩,⟨(R Z959 u17 17),(R u37 Z1906 37),Z2766,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1187 32),Z2158,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4150,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1365 u28 28) u59 59),(R u78 Z2362 78),Z3321⟩,⟨(R u79 Z772 79),(R u36 Z1725 36),(R (R Z2562 u52 52) u58 58),Z3564⟩,⟨Z989,Z1957,Z2798,Z3754⟩⟩,⟨⟨⟨(R u36 Z151 36),(R (R Z3929 u12 12) u76 76),(R u36 Z151 36),(R u36 Z151 36)⟩,Z1220,Z2207,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u78 Z504 78),Z1422,Z2387,Z3385⟩,⟨Z898,(R u36 Z1770 36),(R (R Z2615 u52 52) u59 59),Z3615⟩,⟨Z1033,(R u101 Z1997 101),Z2842,Z3778⟩⟩,⟨⟨⟨Z289,Z4034,Z289,Z289⟩,(R Z1256 u17 17),Z2276,(R Z3182 u64 64)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u85 Z1490 85),Z2439,Z3469⟩,⟨Z929,(R u36 Z1822 36),Z2675,Z3658⟩,⟨(R u21 Z1078 21),(R u36 Z2030 36),Z2894,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1103 85),Z2047,Z2907⟩,⟨⟨Z319,Z4054,Z319,Z319⟩,(R u121 Z1277 121),(R Z2299 u41 41),Z3193⟩,⟨(R u79 (R u78 Z648 78) 79),(R u32 Z1504 32),(R (R Z2460 u44 44) u64 64),Z3475⟩,⟨Z936,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2684,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),Z2117,(R u121 Z2942 121)⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,Z1326,Z2343,Z3302⟩,⟨(R u78 Z723 78),(R u79 Z1596 79),Z2487,Z3517⟩,⟨Z969,(R u37 Z1913 37),(R Z2776 u53 53),Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1195,(R Z2169 u122 122),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨Z455,Z1373,Z2369,Z3327⟩,⟨Z777,Z1730,Z2580,Z3572⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1969 37),Z2806,Z3760⟩⟩,⟨⟨⟨Z179,(R (R Z3936 u12 12) u76 76),Z179,Z179⟩,(R Z1230 u96 96),Z2220,(R u121 Z3137 121)⟩,⟨Z532,(R (R Z1443 u76 76) u96 96),(R Z2404 u15 15),Z3418⟩,⟨(R Z906 u17 17),Z1782,Z2630,Z3620⟩,⟨Z1040,Z2011,Z2862,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),Z2057,Z2911⟩,⟨⟨(R u79 Z335 79),Z4058,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1293,(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨(R u78 Z702 78),(R u32 Z1515 32),Z2471,Z3495⟩,⟨Z944,(R u37 Z1879 37),(R Z2696 u100 100),Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z411 1),Z4134,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1338 u122 122),(R Z2353 u14 14),(R (R Z3313 u96 96) u127 127)⟩,⟨(R u79 Z759 79),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u121 Z2516 121),Z3524⟩,⟨Z979,(R u101 Z1934 101),Z2791,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3908,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1200 32),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3097⟩,⟨(R (R Z480 u12 12) u14 14),Z1385,(R u78 Z2373 78),Z3335⟩,⟨(R u79 (R u78 Z807 78) 79),Z1756,(R Z2589 u122 122),Z3578⟩,⟨Z1016,Z1983,(R u63 Z2815 63),Z3764⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4018,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1235,Z2252,Z3158⟩,⟨(R u79 Z550 79),(R u21 Z1456 21),(R u79 Z2415 79),Z3425⟩,⟨Z922,Z1808,Z2641,Z3647⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2022 36),(R (R Z2881 u52 52) u64 64),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3841,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1128,(R Z2062 u100 100),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z358,Z4114,Z358,Z358⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2322 101),(R Z3210 u122 122)⟩,⟨(R u78 Z709 78),Z1533,Z2475,Z3505⟩,⟨Z955,(R u101 Z1895 101),Z2753,Z3696⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,(R u85 Z1171 85),Z2145,(R u121 Z3040 121)⟩,⟨⟨(R Z429 u41 41),Z4144,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1355,Z2358,Z3318⟩,⟨(R u79 Z764 79),Z1712,Z2548,Z3545⟩,⟨(R Z983 u81 81),(R u101 Z1938 101),Z2795,Z3747⟩⟩,⟨⟨⟨Z139,(R (R Z3922 u12 12) u76 76),Z139,Z139⟩,Z1214,Z2200,(R Z3102 u122 122)⟩,⟨Z495,Z1391,Z2382,Z3351⟩,⟨Z894,(R (R Z1761 u97 97) u100 100),Z2594,Z3598⟩,⟨Z1026,(R u101 Z1988 101),(R Z2829 u53 53),Z3774⟩⟩,⟨⟨⟨Z286,Z4030,Z286,Z286⟩,(R u57 Z1248 57),(R (R Z2273 u76 76) u100 100),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),(R Z2429 u127 127),Z3443⟩,⟨Z926,(R (R Z1813 u97 97) u100 100),Z2645,Z3653⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2026,Z2887,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨Z400,Z4120,Z400,Z400⟩,Z1315,Z2332,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨(R u78 Z719 78),(R u78 Z1545 78),Z2483,Z3510⟩,⟨(R Z960 u17 17),(R u37 Z1907 37),Z2767,Z3712⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1189,(R Z2164 u122 122),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u78 Z2365 78),Z3322⟩,⟨(R u79 Z773 79),(R u36 Z1726 36),(R (R Z2563 u52 52) u58 58),Z3566⟩,⟨Z990,Z1958,Z2799,Z3755⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z3930 u12 12) u76 76),(R u36 Z157 36),(R u36 Z157 36)⟩,Z1221,Z2214,(R u57 Z3111 57)⟩,⟨Z505,Z1424,(R u63 Z2388 63),Z3408⟩,⟨Z899,(R u36 Z1771 36),(R (R Z2616 u52 52) u59 59),Z3616⟩,⟨Z1035,(R u101 Z1998 101),Z2851,Z3780⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4041,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u121 Z1265 121),(R u37 Z2278 37),(R Z3183 u58 58)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1493 85),Z2444,Z3470⟩,⟨(R Z930 u81 81),(R u36 Z1831 36),Z2677,Z3660⟩,⟨(R u21 Z1080 21),Z2031,Z2896,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1104 85),Z2051,Z2908⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4055,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u121 Z1280 121),(R u101 Z2307 101),Z3198⟩,⟨(R u78 Z650 78),Z1507,(R (R Z2461 u44 44) u64 64),Z3488⟩,⟨Z941,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2686,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1158 85),Z2135,(R u121 Z2943 121)⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,Z1328,Z2346,Z3304⟩,⟨(R u79 Z753 79),(R (R Z1601 u96 96) u127 127),Z2488,Z3519⟩,⟨Z970,Z1931,(R Z2777 u53 53),Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3895 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1196 32),Z2170,Z3085⟩,⟨Z459,Z1375,(R u78 Z2370 78),Z3328⟩,⟨(R u32 Z797 32),Z1732,Z2583,Z3574⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1970 37),(R u63 Z2811 63),Z3761⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z3937 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R Z1232 u96 96),Z2221,(R u121 Z3138 121)⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1445 u76 76) u96 96),Z2409,Z3420⟩,⟨(R Z908 u17 17),Z1783,Z2632,Z3635⟩,⟨Z1041,(R u36 Z2016 36),Z2863,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R Z2058 u100 100),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z344 79),Z4061,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1294,(R u101 Z2316 101),(R Z3206 u122 122)⟩,⟨(R u78 Z704 78),Z1518,Z2472,Z3496⟩,⟨Z945,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2697 u100 100),Z3683⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),(R (R Z2142 u41 41) u58 58),(R u121 Z3028 121)⟩,⟨⟨(R u1 Z414 1),Z4137,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1339 u122 122),(R Z2354 u14 14),(R (R Z3314 u96 96) u127 127)⟩,⟨(R u79 Z761 79),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3525⟩,⟨Z980,(R u101 Z1935 101),Z2792,Z3737⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3911,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1201,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3099 u122 122)⟩,⟨(R (R Z481 u12 12) u14 14),Z1388,(R u78 Z2374 78),Z3337⟩,⟨(R u79 Z812 79),Z1757,(R Z2591 u122 122),Z3579⟩,⟨Z1017,(R u101 Z1985 101),(R u63 Z2823 63),Z3765⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z4024,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u57 Z1239 57),Z2255,Z3166⟩,⟨(R u79 Z551 79),(R Z1470 u31 31),(R u79 Z2417 79),Z3427⟩,⟨Z923,Z1809,Z2642,Z3649⟩,⟨(R u85 Z1060 85),(R u36 Z2023 36),(R Z2883 u64 64),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u121 Z2093 121),(R u121 Z2935 121)⟩,⟨⟨Z370,Z4115,Z370,Z370⟩,(R (R Z1311 u28 28) u58 58),Z2325,(R u63 Z3225 63)⟩,⟨(R u78 Z710 78),(R u78 Z1536 78),Z2477,Z3506⟩,⟨Z956,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2764,Z3707⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,Z1180,Z2154,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z434 65),Z4145,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u78 Z2359 78),Z3319⟩,⟨(R u79 Z766 79),(R u36 Z1723 36),Z2551,Z3557⟩,⟨(R Z985 u81 81),(R u101 Z1939 101),Z2796,Z3749⟩⟩,⟨⟨⟨Z141,(R (R Z3923 u12 12) u76 76),Z141,Z141⟩,Z1215,Z2201,(R Z3104 u122 122)⟩,⟨(R u78 Z502 78),Z1392,Z2383,Z3352⟩,⟨Z896,(R (R Z1762 u97 97) u100 100),Z2607,Z3613⟩,⟨Z1029,(R u101 Z1995 101),Z2838,Z3775⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4031,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u57 Z1251 57),(R (R Z2274 u76 76) u100 100),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u79 Z557 79),(R u85 Z1487 85),Z2435,Z3447⟩,⟨Z927,(R (R Z1814 u97 97) u100 100),Z2646,Z3654⟩,⟨Z1076,(R u36 Z2028 36),Z2888,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨Z401,Z4121,Z401,Z401⟩,Z1316,Z2335,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨(R u78 Z720 78),(R u78 Z1546 78),Z2484,Z3512⟩,⟨(R Z962 u17 17),(R u37 Z1908 37),Z2768,Z3713⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1190 32),(R Z2166 u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1367 u31 31) u59 59),Z2366,Z3323⟩,⟨(R u79 Z774 79),(R u36 Z1727 36),(R (R Z2565 u52 52) u58 58),Z3568⟩,⟨Z992,(R u37 Z1959 37),(R Z2802 u117 117),Z3756⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z3931 u12 12) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1224,Z2217,(R u57 Z3112 57)⟩,⟨(R Z509 u76 76),Z1429,(R u63 Z2390 63),Z3412⟩,⟨Z901,(R u36 Z1773 36),(R (R Z2618 u52 52) u59 59),Z3617⟩,⟨Z1037,(R u101 Z1999 101),(R (R Z2856 u117 117) u127 127),Z3782⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4042,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u121 Z1268 121),(R u37 Z2284 37),(R (R Z3184 u58 58) u64 64)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1496,Z2450,Z3471⟩,⟨(R Z932 u81 81),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2678,Z3661⟩,⟨(R u21 Z1081 21),Z2035,Z2898,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3830,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1106 85),Z2052,Z2909⟩,⟨⟨(R u79 Z331 79),Z4056,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1282 u81 81),(R u101 Z2310 101),Z3199⟩,⟨(R u78 Z651 78),(R u32 Z1511 32),Z2462,Z3491⟩,⟨Z942,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2688,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1159 85),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,(R Z1336 u122 122),(R Z2351 u14 14),Z3307⟩,⟨(R u79 Z756 79),(R u32 Z1620 32),(R u57 Z2490 57),Z3521⟩,⟨Z971,(R u101 Z1932 101),(R Z2778 u53 53),Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3900,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1197 32),Z2188,Z3088⟩,⟨Z469,Z1378,(R u78 Z2371 78),Z3331⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R Z1737 u33 33),Z2586,Z3575⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1971 37),Z2812,Z3762⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z3938 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R Z1233 u96 96),Z2222,(R u121 Z3150 121)⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1446 u76 76) u96 96),(R u79 Z2412 79),Z3422⟩,⟨Z920,Z1785,Z2636,Z3644⟩,⟨(R u21 Z1044 21),(R u36 Z2017 36),Z2875,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3835,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1111 85),(R Z2059 u100 100),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z346 79),Z4062,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1296,(R u101 Z2317 101),(R Z3207 u122 122)⟩,⟨(R u78 Z705 78),(R Z1525 u14 14),Z2473,Z3500⟩,⟨Z946,(R u101 Z1889 101),(R Z2698 u100 100),Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1169 85),(R (R Z2143 u44 44) u58 58),(R u121 Z3029 121)⟩,⟨⟨(R u1 Z417 1),Z4138,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1340 u122 122),(R Z2355 u14 14),(R (R Z3315 u96 96) u127 127)⟩,⟨(R u79 Z762 79),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2541,Z3539⟩,⟨Z981,(R u101 Z1936 101),Z2793,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3914,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1202 32),(R (R Z2195 u44 44) u59 59),(R Z3100 u122 122)⟩,⟨(R u78 Z491 78),Z1389,(R u78 Z2375 78),Z3339⟩,⟨(R u78 Z818 78),Z1758,(R Z2592 u122 122),Z3589⟩,⟨Z1020,(R u101 Z1986 101),(R u63 Z2824 63),Z3769⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4025,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u57 Z1242 57),Z2261,Z3168⟩,⟨Z554,(R u85 Z1475 85),(R u79 Z2421 79),Z3428⟩,⟨Z924,Z1810,Z2643,Z3651⟩,⟨(R u85 Z1062 85),(R u36 Z2024 36),(R (R Z2884 u52 52) u64 64),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨⟨Z385,Z4116,Z385,Z385⟩,(R (R Z1312 u28 28) u58 58),Z2329,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u78 Z712 78),(R u78 Z1543 78),Z2480,Z3508⟩,⟨(R Z957 u17 17),Z1905,Z2765,Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,Z2156,Z3052⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2361,Z3320⟩,⟨(R u79 Z771 79),(R u36 Z1724 36),Z2560,Z3563⟩,⟨(R Z988 u81 81),(R u101 Z1941 101),Z2797,Z3752⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z3924 u12 12) u76 76),(R u36 Z148 36),(R u36 Z148 36)⟩,Z1218,Z2205,Z3105⟩,⟨(R u78 Z503 78),Z1393,(R u63 Z2385 63),Z3378⟩,⟨Z897,Z1765,Z2613,Z3614⟩,⟨Z1030,(R u101 Z1996 101),Z2839,Z3776⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4032,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 Z1254 57),(R (R Z2275 u76 76) u100 100),(R (R Z3181 u58 58) u64 64)⟩,⟨Z558,(R u85 Z1488 85),Z2437,Z3449⟩,⟨Z928,(R u36 Z1819 36),Z2674,Z3656⟩,⟨(R u21 Z1077 21),(R u36 Z2029 36),Z2889,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1154 u31 31),(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨Z402,Z4122,Z402,Z402⟩,Z1319,Z2340,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨(R u78 Z721 78),(R Z1548 u96 96),Z2485,Z3514⟩,⟨Z967,(R u37 Z1910 37),Z2770,Z3715⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1191 32),(R Z2167 u122 122),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z449 65),Z4162,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1369,Z2367,Z3325⟩,⟨(R u79 Z775 79),(R u36 Z1728 36),(R (R Z2567 u52 52) u58 58),Z3569⟩,⟨Z995,(R u37 Z1960 37),(R Z2803 u117 117),Z3758⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3932 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1227,Z2218,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z512,Z1435,(R u63 Z2394 63),Z3415⟩,⟨Z903,(R u36 Z1774 36),(R (R Z2619 u52 52) u59 59),Z3618⟩,⟨Z1038,(R u101 Z2000 101),(R (R Z2858 u117 117) u127 127),Z3783⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4043,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u121 Z1271 121),(R u37 Z2290 37),Z3186⟩,⟨(R u79 (R u78 Z645 78) 79),Z1500,(R (R Z2456 u44 44) u64 64),Z3472⟩,⟨(R Z933 u81 81),(R (R u36 Z1840 36) u44 44),Z2680,Z3663⟩,⟨(R u21 Z1083 21),Z2045,Z2900,Z3826⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
