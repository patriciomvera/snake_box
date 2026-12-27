import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2639506 : Store4 := (node (node (node (node (node (lf 155655) (lf 4228259887) (lf 1794139) (lf 3244337)) (node (lf 927837190414786694) (lf 12282405017) (lf 123709622460577) (lf 3408249)) (node (lf 12550643867) (lf 1441185969645944864) (lf 17114718439) (lf 12215148598)) (node (lf 125905424130181) (lf 6376005711) (lf 2089087) (lf 16643981379))) (node (node (lf 4630814725) (lf 3288719401) (lf 139103322218701) (lf 3506497)) (node (lf 14161240211) (lf 12685107355) (lf 1062975421309026468) (lf 3408255)) (node (lf 8117288054694580748428) (lf 565253) (lf 130857723101360) (lf 16912769148)) (node (lf 127005875314855) (lf 6510223437) (lf 17249067257) (lf 15033262176))) (node (node (lf 10134560903) (lf 3959873587) (lf 69825364451415) (lf 3424599)) (node (lf 99516071190661) (lf 8389107757) (lf 991333) (lf 1245219)) (node (lf 1318945) (lf 127008023044231) (lf 2039929) (lf 100067638165556)) (node (lf 11342766245) (lf 14698602707) (lf 3326211) (lf 16643981419))) (node (node (lf 756688309476966532) (lf 12685058227) (lf 14967038159) (lf 3342697)) (node (lf 118209782145171) (lf 4228341815) (lf 13429720636300764741676) (lf 10469269532)) (node (lf 417827) (lf 1794243) (lf 16846119099) (lf 125356540198966)) (node (lf 7315267629) (lf 119311441649815) (lf 3244321) (lf 7315267629)))) (node (node (node (lf 1204357) (lf 7449600047) (lf 14832853203) (lf 3506485)) (node (lf 114908697059465) (lf 16711606425) (lf 9445746397716005126304) (lf 3539321)) (node (lf 981886983818403986) (lf 175925887369248) (lf 17114718383) (lf 14362001443)) (node (lf 125906229436549) (lf 14027448519) (lf 1720444884026638398) (lf 17046683715))) (node (node (lf 11074117765) (lf 97318524493969) (lf 1135030266232520908) (lf 3162443)) (node (lf 1946329107) (lf 12550824091) (lf 61029808136231) (lf 10201726992)) (node (lf 8117414157133615890572) (lf 125358017388738) (lf 1007699) (lf 100066832859176)) (node (lf 127005338427527) (lf 123709085573265) (lf 141304224751841) (lf 139653010145376))) (node (node (lf 13355835527) (lf 12148170899) (lf 140202833862875) (lf 3490139)) (node (lf 47832446984199) (lf 103916399665309) (lf 1621361843396968488) (lf 12215058486)) (node (lf 1297089471455658000) (lf 663623) (lf 2056315) (lf 123157382692916)) (node (lf 483375) (lf 22817685524) (lf 3514795) (lf 17046683755))) (node (node (lf 95118293049477) (lf 846776247694688404) (lf 1843297) (lf 3342701)) (node (lf 10268893333) (lf 8523341871) (lf 16980484301) (lf 117658213859356)) (node (lf 1466531) (lf 7315529805) (lf 1711436586065690684) (lf 136351656640566)) (node (lf 11879686309) (lf 999917878962176150) (lf 3309861) (lf 11879686309)))) (node (node (node (lf 1335431) (lf 16040468655) (lf 16846151899) (lf 3424567)) (node (lf 7674566190327676371080) (lf 16711491737) (lf 15504023779) (lf 3375485)) (node (lf 86322065875085) (lf 811075) (lf 131407143362735) (lf 15301640227)) (node (lf 30239321546759) (lf 14966972615) (lf 1153061709118554334) (lf 126458199326806))) (node (node (lf 13221798021) (lf 11879686313) (lf 1135028616763637916) (lf 3342667)) (node (lf 3557007381) (lf 4094124085) (lf 130857387704486) (lf 100065222246416)) (node (lf 14966546575) (lf 5839118407) (lf 1666398938913718322) (lf 123156577386536)) (node (lf 8486285992611741450374) (lf 14027432081) (lf 3162371) (lf 136354743648356))) (node (node (lf 7305658333200028598407) (lf 6863008549520194945170) (lf 15101321431) (lf 3408225)) (node (lf 118207768879251) (lf 139100905971885) (lf 1007723) (lf 15033630816)) (node (lf 10805780625) (lf 12175328519692063703106) (lf 8523833435) (lf 15772057652)) (node (lf 1532077) (lf 1761367) (lf 3227925) (lf 139654889193596))) (node (node (lf 918828892453707908) (lf 1396149973036711958) (lf 193520556818464) (lf 3342703)) (node (lf 10805780629) (lf 140200551866551) (lf 139104127590573) (lf 136349911810076)) (node (lf 29139809902597) (lf 15906513101) (lf 139105067049149) (lf 14362894422)) (node (lf 12684992677) (lf 136904298930391) (lf 3326247) (lf 12684992677)))) (node (node (node (lf 873787397950718084) (lf 12819226767) (lf 9224371956933029675162) (lf 3350935)) (node (lf 1543675923) (lf 4228358203) (lf 59930162274341) (lf 3506557)) (node (lf 121506572230797) (lf 1859779) (lf 17248936145) (lf 1925283)) (node (lf 88859811084653856798556166) (lf 16040714383) (lf 1148555359906676926) (lf 138552827412566))) (node (node (lf 2617434119) (lf 1466419) (lf 69825498701915) (lf 3490133)) (node (lf 99516071190675) (lf 4094074925) (lf 843877) (lf 136349106503696)) (node (lf 999903581619568790) (lf 56630687883271) (lf 1859795) (lf 15771959336)) (node (lf 3288670245) (lf 712787) (lf 3227907) (lf 15772467302))) (node (node (lf 84122371432581) (lf 1387141674136125476) (lf 140202699612375) (lf 3195235)) (node (lf 118207768879239) (lf 1135011022429913260) (lf 2056427) (lf 1925272)) (node (lf 123705863938193) (lf 1925325) (lf 16980599003) (lf 12214362166)) (node (lf 1053944579064430754) (lf 1540278906820018198) (lf 3326231) (lf 1053944579064430754))) (node (node (lf 13892722831) (lf 12819292327) (lf 123710025179345) (lf 3506547)) (node (lf 14563877001) (lf 17114325175) (lf 1957999) (lf 11275624488)) (node (lf 88255274378863047984037892) (lf 15906611405) (lf 1153060609606910140) (lf 15302418532)) (node (lf 15906349229) (lf 136354476007638) (lf 3244331) (lf 15906349229))))) (node (node (node (node (lf 548871) (lf 7449485359) (lf 6376087579) (lf 3375413)) (node (lf 1187857) (lf 16711606453) (lf 9445746397716005191888) (lf 3424633)) (node (lf 14698127515) (lf 175926021685296) (lf 16040911055) (lf 548899)) (node (lf 99517413499013) (lf 7449747535) (lf 1720444884832075870) (lf 16644595832))) (node (node (lf 9463472261) (lf 3288703017) (lf 123709890863261) (lf 3522881)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 129757741613220) (lf 3441023)) (node (lf 8117414157133615939732) (lf 6778626117) (lf 1153052362329948336) (lf 17046683683)) (node (lf 127004935774343) (lf 5436448785) (lf 141304358969569) (lf 15772418144))) (node (node (lf 11208302727) (lf 3691405331) (lf 69825364418639) (lf 3490135)) (node (lf 99516339626117) (lf 8389107741) (lf 8120999977) (lf 1335448)) (node (lf 2214830097) (lf 963883583311200390) (lf 3080313) (lf 12080144436)) (node (lf 11879653543) (lf 14430134419) (lf 3350935) (lf 16644923512))) (node (node (lf 86321394720901) (lf 12148170917) (lf 17114587351) (lf 3178861)) (node (lf 12282159239) (lf 8523341883) (lf 16980484325) (lf 92369446043676)) (node (lf 811043) (lf 1053962173398220994) (lf 9372081034554964132026) (lf 126456051843126)) (node (lf 4094009381) (lf 122609976631495) (lf 3326241) (lf 4094009381)))) (node (node (node (lf 1335429) (lf 11879702695) (lf 16846135515) (lf 3522869)) (node (lf 114910844559503) (lf 12148088985) (lf 9445746397715736690848) (lf 3187075)) (node (lf 1286173) (lf 565315) (lf 16040714415) (lf 14362632278)) (node (lf 6641602578041397330052) (lf 14966989007) (lf 141304358985951) (lf 17047249022))) (node (node (lf 13221601413) (lf 11879702697) (lf 1008927827197264028) (lf 3195211)) (node (lf 3556941843) (lf 16845856923) (lf 127008828350631) (lf 85771570872336)) (node (lf 10805797015) (lf 112163408068740) (lf 1007667) (lf 11274838056)) (node (lf 127005875298439) (lf 14027448465) (lf 17249050849) (lf 126459138850916))) (node (node (lf 11208417415) (lf 12550856883) (lf 15101321435) (lf 3211615)) (node (lf 1252030384766599174) (lf 139100906021045) (lf 893035) (lf 1245251)) (node (lf 10805813401) (lf 581641) (lf 8523849851) (lf 125356405981236)) (node (lf 10994736881380318609442) (lf 186922480205844) (lf 3547567) (lf 17047576702))) (node (node (lf 112710479093893) (lf 1499191) (lf 53332689952801) (lf 3211631)) (node (lf 10805780631) (lf 69823216705591) (lf 16980484269) (lf 123155772080156)) (node (lf 1859747) (lf 7315497029) (lf 208915598884924) (lf 138550679928886)) (node (lf 12685025453) (lf 972895731106496662) (lf 3211559) (lf 12685025453)))) (node (node (node (lf 1597575) (lf 12819226791) (lf 14967070875) (lf 3506487)) (node (lf 7674638256168252850316) (lf 100067639099544) (lf 1876069) (lf 3391869)) (node (lf 103914386186389) (lf 1614019) (lf 17248936173) (lf 15302156388)) (node (lf 56628540153895) (lf 16040714439) (lf 1153061709118554302) (lf 14362173526))) (node (node (lf 7231862348606289805445) (lf 11879686289) (lf 1135030266232406172) (lf 3375445)) (node (lf 3556941829) (lf 4094124061) (lf 127008761233574) (lf 117657408552976)) (node (lf 14966841499) (lf 6912925767) (lf 2056419) (lf 125355600674856)) (node (lf 8486322024707295297670) (lf 15101206673) (lf 3187075) (lf 138553766936676))) (node (node (lf 84122371432583) (lf 1482805) (lf 140202833862863) (lf 3490145)) (node (lf 10268893319) (lf 139100905971869) (lf 1941739) (lf 15302066276)) (node (lf 15100813465) (lf 1695949) (lf 8523833403) (lf 136351522422836)) (node (lf 1925293) (lf 52232641372183) (lf 3326229) (lf 1925293))) (node (node (lf 9731956871) (lf 1396146124410372118) (lf 1585320401457250336) (lf 3359091)) (node (lf 10268876937) (lf 17114325179) (lf 130307497500845) (lf 138548935098396)) (node (lf 55528894308389) (lf 14832738501) (lf 141304224522429) (lf 15033172035)) (node (lf 11611185293) (lf 123709622509721) (lf 3375401) (lf 11611185293)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 139103322218715) (lf 3375425)) (node (lf 1812111379) (lf 8254890043) (lf 129757741859012) (lf 3539325)) (node (lf 121508719730843) (lf 1613893) (lf 17248690353) (lf 16643981347)) (node (lf 96218610196615) (lf 8781650092566125265038) (lf 141304359002361) (lf 139652339056726))) (node (node (lf 4764917767) (lf 3691421747) (lf 53332690001999) (lf 3539285)) (node (lf 99516339626131) (lf 4094074909) (lf 991335) (lf 138548129792016)) (node (lf 999903581619568782) (lf 127008023109831) (lf 1859763) (lf 136350717116456)) (node (lf 2751766537) (lf 745555) (lf 3252619) (lf 136354877866086))) (node (node (lf 92918464454789) (lf 1387141674136125460) (lf 14967070935) (lf 3228003)) (node (lf 118209782161559) (lf 1135011022429913244) (lf 1941613) (lf 16644243576)) (node (lf 123705863905425) (lf 1695939) (lf 16980598971) (lf 13087719478)) (node (lf 1417261) (lf 1540282755446259734) (lf 3162395) (lf 1417261))) (node (node (lf 11745222791) (lf 12282290327) (lf 123709890961617) (lf 3539315)) (node (lf 7969714099905612644488) (lf 17114325167) (lf 69826438291535) (lf 12080021539)) (node (lf 95119098552453) (lf 14832738445) (lf 1153060609606779068) (lf 15435874371)) (node (lf 15906218125) (lf 123159866687640) (lf 3309867) (lf 15906218125))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228243495) (lf 12765696389844703002650) (lf 3391797)) (node (lf 26940249612297) (lf 12282306713) (lf 8302034753247350751392) (lf 3449251)) (node (lf 120407060603027) (lf 175926021685280) (lf 16040911023) (lf 1335363)) (node (lf 125906229502117) (lf 7449731143) (lf 1720444884832075838) (lf 16912449603))) (node (node (lf 11074084997) (lf 3288670225) (lf 139103322218653) (lf 3547567)) (node (lf 1220629) (lf 12819325083) (lf 1892455) (lf 3506559)) (node (lf 8117414157133615939724) (lf 6778560517) (lf 140753461969072) (lf 17046986878)) (node (lf 100617059360903) (lf 6510223377) (lf 17249067233) (lf 136354475212896))) (node (node (lf 13355786375) (lf 12282405043) (lf 12913288357382577635406) (lf 3359067)) (node (lf 1237015) (lf 68723570810925) (lf 827433) (lf 11275534376)) (node (lf 6509830173) (lf 1035941177349128326) (lf 17249018073) (lf 13087703092)) (node (lf 11342749833) (lf 981902380672499858) (lf 3416479) (lf 16912449643))) (node (node (lf 95118293082253) (lf 12685058213) (lf 17114587343) (lf 3244397)) (node (lf 14429642887) (lf 4228309039) (lf 15906676941) (lf 98966515908636)) (node (lf 1351843) (lf 1679437) (lf 2072701) (lf 12214689846)) (node (lf 7315234853) (lf 122609976533143) (lf 3178789) (lf 7315234853)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 14832853147) (lf 3359031)) (node (lf 114909770817673) (lf 16711590057) (lf 9445746396616225063072) (lf 3219847)) (node (lf 33537051025429) (lf 581699) (lf 140203773452495) (lf 15033172003)) (node (lf 1368103) (lf 16040730831) (lf 140204578824415) (lf 123159664394326))) (node (node (lf 11074183301) (lf 11879702673) (lf 1135030266232520860) (lf 3244363)) (node (lf 29139004465157) (lf 9224227824150620029082) (lf 131407143297191) (lf 92368640737296)) (node (lf 14966595739) (lf 125357547602052) (lf 811059) (lf 13087604776)) (node (lf 6715398561535624495238) (lf 15101206733) (lf 17249018081) (lf 15301697636))) (node (node (lf 13355901063) (lf 12282388627) (lf 123710025162959) (lf 3318163)) (node (lf 1252047976952643590) (lf 139100906021021) (lf 909419) (lf 1597592)) (node (lf 10805813393) (lf 663621) (lf 8389615707) (lf 126455917625396)) (node (lf 1433773) (lf 186922480205844) (lf 3383707) (lf 138555109113976))) (node (node (lf 112711552966797) (lf 34638307680279) (lf 193520556818512) (lf 3244399)) (node (lf 119307280507017) (lf 69823216672815) (lf 15906480301) (lf 125354795368476)) (node (lf 1351717) (lf 14027432133) (lf 1711436586065690684) (lf 139650191573046)) (node (lf 11879686285) (lf 999917878962077846) (lf 3227943) (lf 11879686285)))) (node (node (node (lf 1335443) (lf 11745419407) (lf 14698569883) (lf 3522871)) (node (lf 7674638256168252850312) (lf 136351657132200) (lf 7315693667) (lf 3416479)) (node (lf 121506572230805) (lf 1630403) (lf 16040960209) (lf 15435874339)) (node (lf 56628540203047) (lf 13893165199) (lf 1153061709118423230) (lf 15772336214))) (node (node (lf 1105927) (lf 11879653521) (lf 1826911) (lf 3391829)) (node (lf 10182836931262867980292) (lf 8389107771) (lf 130857387475110) (lf 125353990062096)) (node (lf 855771900466610318) (lf 5839052807) (lf 2056403) (lf 126455112319016)) (node (lf 1384489) (lf 1008921229322190992) (lf 3195139) (lf 139653278580836))) (node (node (lf 92918464454791) (lf 33538661834773) (lf 15101321423) (lf 3514795)) (node (lf 12282175639) (lf 139100905906333) (lf 1958123) (lf 15436284006)) (node (lf 88521223381137) (lf 1679555) (lf 114248139091603012690067514) (lf 138550545711156)) (node (lf 1532079) (lf 1540282755446358086) (lf 3211543) (lf 1532079))) (node (node (lf 113809185431687) (lf 1396149973036613654) (lf 193520556703776) (lf 3391859)) (node (lf 14563877013) (lf 12819292335) (lf 139104127393965) (lf 139648446742556)) (node (lf 55528894341157) (lf 15906480325) (lf 139104127525053) (lf 15033983072)) (node (lf 15906218149) (lf 136903762043033) (lf 3162411) (lf 15906218149)))) (node (node (node (lf 2483200005) (lf 16040452239) (lf 123709890977949) (lf 3408193)) (node (lf 10134659219) (lf 94905178124558541550665754) (lf 129757741858980) (lf 3359103)) (node (lf 121508719730829) (lf 630853) (lf 140753462198480) (lf 16644333688)) (node (lf 127005338443943) (lf 1712209) (lf 17249067261) (lf 125359358771296))) (node (node (lf 4765048839) (lf 3959857203) (lf 69825498701911) (lf 3359063)) (node (lf 86321931657349) (lf 8389107765) (lf 8121016361) (lf 139647641436176)) (node (lf 999903581619536014) (lf 118211393151111) (lf 1728691) (lf 138549740404776)) (node (lf 3288670217) (lf 679955) (lf 3260675) (lf 138553901154406))) (node (node (lf 92919001325701) (lf 1387137825643986964) (lf 17114587355) (lf 3309923)) (node (lf 12282159251) (lf 1135011022027194524) (lf 68726792429645) (lf 16912679036)) (node (lf 303139) (lf 1794255) (lf 17114816731) (lf 117659958689846)) (node (lf 3288703013) (lf 119311441748167) (lf 3195163) (lf 3288703013))) (node (node (lf 13892706439) (lf 855784546461073558) (lf 123709890961569) (lf 3252619)) (node (lf 1270046982634954770) (lf 1144019321196298414) (lf 69826438291503) (lf 12080930868)) (node (lf 125905692598437) (lf 15906480269) (lf 1139548160517701820) (lf 15436636262)) (node (lf 1433647) (lf 136354006220952) (lf 3326251) (lf 1433647))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 14967087323) (lf 3424565)) (node (lf 114908697059469) (lf 16711606441) (lf 9445746397716005191840) (lf 3506553)) (node (lf 14698111123) (lf 175926021586976) (lf 17114718415) (lf 1597603)) (node (lf 125905692565637) (lf 7449862223) (lf 1720444884831944766) (lf 16913031292))) (node (node (lf 13221568645) (lf 11215841098488869093392) (lf 139103053652125) (lf 3408201)) (node (lf 29139004465171) (lf 16845889723) (lf 6912794663) (lf 3539327)) (node (lf 8117414155484147122316) (lf 125907840311429) (lf 140753327751344) (lf 98967321215016)) (node (lf 127005875364007) (lf 15101206735) (lf 17249050873) (lf 138553498501216))) (node (node (lf 11208351879) (lf 12550840499) (lf 123710025195735) (lf 3391835)) (node (lf 47832446984211) (lf 68723570810909) (lf 991273) (lf 12080840756)) (node (lf 6509830161) (lf 581701) (lf 17181909208) (lf 117659824472116)) (node (lf 792726454291169416) (lf 22817685572) (lf 3449251) (lf 16913358972))) (node (node (lf 112710479126669) (lf 12148056213) (lf 9371954918371161194702) (lf 3309933)) (node (lf 14429905047) (lf 8523341879) (lf 15906676909) (lf 100066027552796)) (node (lf 1368227) (lf 5436448837) (lf 208915598884972) (lf 15772074038)) (node (lf 7315365933) (lf 999917878962176198) (lf 3227941) (lf 7315365933)))) (node (node (node (lf 1204359) (lf 11879702671) (lf 14967070931) (lf 3408183)) (node (lf 6493974569610265067656) (lf 16711590041) (lf 106993846205060452603936802) (lf 3342715)) (node (lf 33537319477269) (lf 680003) (lf 140203773452463) (lf 15033720928)) (node (lf 30239724216359) (lf 14027448463) (lf 140204578824383) (lf 125358687682646))) (node (node (lf 13221666949) (lf 97318390276241) (lf 9298167940976811278492) (lf 3293515)) (node (lf 1946329093) (lf 1548349) (lf 130857387704518) (lf 98965710602256)) (node (lf 12819062927) (lf 1630279) (lf 679987) (lf 117659019165736)) (node (lf 8486322024707362447522) (lf 123709085556881) (lf 1157564759124410592) (lf 15772450916))) (node (node (lf 13356032135) (lf 12550824083) (lf 140202833862871) (lf 3375457)) (node (lf 10268893331) (lf 103915996946589) (lf 876643) (lf 14362542166)) (node (lf 15100813469) (lf 1477224662940811272) (lf 8389615675) (lf 12080472116)) (node (lf 1417379) (lf 22817570836) (lf 3178773) (lf 139654620758136))) (node (node (lf 918828891648401540) (lf 1396149973036711974) (lf 1585320401457250336) (lf 3285391)) (node (lf 14563877015) (lf 12819325111) (lf 139104127590605) (lf 126454307012636)) (node (lf 29140078370853) (lf 14832771277) (lf 208915598770236) (lf 14362001475)) (node (lf 15906250925) (lf 999917328870719638) (lf 3309863) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 16040452263) (lf 16846119067) (lf 3359035)) (node (lf 7674638256168252833928) (lf 136351522816152) (lf 6778806309) (lf 3441021)) (node (lf 103914386186381) (lf 1728707) (lf 16040960177) (lf 15436374118)) (node (lf 56628540137479) (lf 16040845519) (lf 1153061708313116862) (lf 136353804124246))) (node (node (lf 1543577607) (lf 797232803100295312) (lf 53332690034775) (lf 3424597)) (node (lf 86321931657363) (lf 68723570860085) (lf 8121016421) (lf 126453501706256)) (node (lf 999887088542466190) (lf 56630687948871) (lf 2056371) (lf 11275165736)) (node (lf 26940786663461) (lf 1728595) (lf 3219847) (lf 15435915366))) (node (node (lf 92919001325703) (lf 33538661720085) (lf 17114603743) (lf 3539297)) (node (lf 14429659287) (lf 851282596235411612) (lf 1925347) (lf 1245291)) (node (lf 123705863938201) (lf 1794253) (lf 17114833147) (lf 139650057355316)) (node (lf 1925295) (lf 1540282755446358038) (lf 3277079) (lf 1925295))) (node (node (lf 11745239183) (lf 12282388647) (lf 123710025212121) (lf 3424627)) (node (lf 14563942553) (lf 140200551833775) (lf 9298226494919463764140) (lf 11274616867)) (node (lf 55528894275589) (lf 13758931085) (lf 1153060609606910172) (lf 15301640259)) (node (lf 12684992653) (lf 136904298930329) (lf 3195179) (lf 12684992653)))) (node (node (node (lf 4630683653) (lf 1450033) (lf 139103053766813) (lf 3440961)) (node (lf 12013756563) (lf 12819341499) (lf 125909249589412) (lf 3383707)) (node (lf 6936696433977169445004) (lf 827461) (lf 140753462198448) (lf 16912449571)) (node (lf 100616656707719) (lf 6510223439) (lf 141304359002337) (lf 126458870415456))) (node (node (lf 9597689991) (lf 3557187603) (lf 69825498701903) (lf 3408215)) (node (lf 99516339658901) (lf 4094009373) (lf 843817) (lf 10470227996)) (node (lf 999903581216882830) (lf 127007486173319) (lf 137454121795762) (lf 139649252048936)) (node (lf 10920688686960707141640) (lf 5839151123) (lf 3293443) (lf 139653412798566))) (node (node (lf 92919001391241) (lf 1387141674136010772) (lf 140202699579599) (lf 3342691)) (node (lf 14429642899) (lf 1564735) (lf 68726792429613) (lf 17046896766)) (node (lf 319523) (lf 1925327) (lf 17114816699) (lf 123157516910646)) (node (lf 4094042157) (lf 122610110881991) (lf 3293467) (lf 4094042157))) (node (node (lf 13892968591) (lf 12282405033) (lf 141302345474257) (lf 3375481)) (node (lf 10537361555) (lf 4228358177) (lf 13503516619794991923246) (lf 12214255651)) (node (lf 125906229469349) (lf 1695823) (lf 1153060608667254972) (lf 876611)) (node (lf 3288719399) (lf 136354476007576) (lf 3178801) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf522aac4d10aa9 0x10ec1ea47d38666 0x16400c4337866e 0x152c2c347d580a6) (w 0x1f661dc83d68faf 0x1f6e0f881f3023d 0x159c3eec529078d 0x1f8629485868fbf)) (q (w 0x18323f1c69f0c79 0x1a5434947e58d3e 0x9ba3f4c6510fcf 0x5e40e582ed031e) (w 0x16cc2dd85e50bf2 0x1fae00285b10b72 0x12c23f6c21d0101 0x14ac13847ef8a76))) (q (q (w 0x1a8c30987f18b0e 0x190432185c70b92 0x115422583628fe7 0x1fde11d82708feb) (w 0xbf23fcc5570aed 0xf223fdc24f049a 0x35c1f447fd8772 0x200634f869c8fff)) (q (w 0x2ec08f48038d22 0x9e40d9480581fe 0x166c3fc48078426 0x1d54271874a8ff3) (w 0x1a7434f867e9013 0x1a7c319480b8a86 0x1a5430e480d8c7a 0x2046346862a901f)))) (q (q (q (w 0x1a74409c69f0c9d 0xf2a40bc473102b 0x19cc2984819901a 0xa3c39d46738b9a) (w 0xbec0ec481b8516 0x207e3428606903b 0x1944410c6950c69 0x2096271849a9047)) (q (w 0xf54409c8130c79 0x20a632a8652904f 0x203c302482b8c42 0x18da180c301105b) (w 0x11441f4482f8d0a 0x1c9c14887529063 0x155c2bc48339036 0x20de1738586906b))) (q (q (w 0x186a41cc1a300a1 0x1754065483b8d3e 0x20f63f2861a8197 0x4da41fc14b0269) (w 0x8ec12e48418296 0x2116271857e9087 0x194c2a185c90d0d 0x17ec326862e908f)) (q (w 0x17f2424c1cb06a2 0x1a022fec1cb0b86 0x150c425c6050d2a 0xf52427c843109b) (w 0xb7c18348518fc2 0x1ffe23187fe90a7 0x1d0242ac14b01f5 0x1ca242bc727050a))))) (q (q (q (q (w 0x215e42b828b0502 0x18122ecc5c30bb1 0x1e0c00c48598d2a 0xa443b447838e3a) (w 0x13a42bf485b850a 0x1954304485d884e 0x218612e885f8c72 0x219611d88638796)) (q (w 0x1a72178c2f103b1 0x195431c483b9076 0x21a642f83ca90cf 0x187c435c6850d05) (w 0x21b641086808c3f 0x21be1dc85430796 0x161a438c45107d9 0x138c28e48738aa2))) (q (q (w 0x21de2ac841890eb 0xd8a43cc4210905 0x14bc1e5487b883e 0x17ee2fd81ca90fb) (w 0x21fe0a984570915 0xf5a440c2310a4d 0x20f418248838fc2 0x207e40f8696910b)) (q (w 0x15aa443c6850d2d 0x222e12f8889903e 0x754208858b0ac5 0x3fc3ea441183ae) (w 0x1f563f286908b17 0x118c3ff85350b31 0x15ac3ea826e911b 0x1b7a3eac54b05ce)))) (q (q (q (w 0xa0c364488f8b42 0xa3c3a048918d8e 0x9ba448c8910512 0x2dc00c489385ce) (w 0x22141374895817a 0x203c349488585ce 0x119a44bc305101f 0x4f409a83910826)) (q (w 0x119e2b0853e8827 0x226615d81451109 0x151a44dc52f04b5 0x50409e489d8b4e) (w 0x223a44fc475018a 0x228611d82bd0faa 0x13fc1a888110cd5 0x1a8c32188509147))) (q (q (w 0x184430985c70b92 0x2146173843d04de 0x1902452c5a10a8d 0xf54453c6a30d0a) (w 0x2144295852f106e 0x155c2c84851887a 0x1a8c34286109153 0x22b62c3826f1157)) (q (w 0x14fa457c49b0da5 0xb440ec48b18ac6 0xba427f48b38596 0x22d62a587d70b06) (w 0x22de2e286930ad5 0x11d445cc7e90ad5 0x22f611d82589177 0x22ba45fc43d07a9)))))) (q (q (q (q (q (w 0x159c18d831f09b6 0x17343198691078e 0x10f42a583d50c7a 0xcbc36e888f0772) (w 0x1062447c4ab0b4e 0x126a457c103083e 0xc6c18f86d309de 0x230e277849c9183)) (q (w 0x762462c23b04dd 0x21ea463c2cd05aa 0x20542c3487b884e 0x4dc15282fc9193) (w 0x170c2e048cb827a 0x170e12480a28b83 0x2284466c28d0d8d 0x68436486dd031a))) (q (q (w 0x39c2a283e8919f 0x22422a2c3c7076e 0x14fa468c26b057a 0xf042b088d38496) (w 0x1394273836303b2 0xc6c18f86d30936 0x18dc2a248d58db2 0x23442b586970b8e)) (q (w 0x23542d086df0a96 0x13c0b38315035a 0x233c367833b0956 0x15162d386dd111e) (w 0x183c328889f04e9 0x1a8c27f8584911f 0x9bc21f86110b8e 0xc8405a4611915a)))) (q (q (q (w 0x14bc12183c70792 0x16dc2e7866b0c22 0x72c2fa85f70b66 0x15ac0f382b50586) (w 0x152c31a86930ace 0x10e4451489f85ce 0x1f5c2c283a1073e 0x227c2e286a1111e)) (q (w 0x69c36488a105ce 0x15140fe82150426 0x12942d086df0a96 0x1b2c36b86c1031a) (w 0x126a2a2c5a70dba 0x1a42450c3c70636 0x235e1ea88d58fc6 0x184c46cc6550c85))) (q (q (w 0x237620a853e91b7 0x11c42b582ff0fad 0x237e32786910d46 0x18f432085cd0b8e) (w 0x23862a583b907aa 0x148410588d10359 0x15ac2b3839d09b6 0x59c327869108da)) (q (w 0x239604d80fc91c7 0xd441dd84050792 0x171c2ee862b0c6e 0x15ac33586970b6e) (w 0xe7c0a282ff116a 0xb8c2a5846d08e2 0x23442b545dd8fae 0x177432885c50d26))))) (q (q (q (q (w 0x1b2422d836306ca 0x1b2c36b86d9106e 0x191434e854b086a 0x1b3c46788e30b9a) (w 0x1b7c36e854b11c2 0xcbc18a85a10b4e 0x10d4256804f094a 0x159a2a2c5450722)) (q (w 0xb9c46245dd8a96 0x22d624f86d28c8b 0xf22467c2e71159 0x13d40ec48d18162) (w 0x15ec2ac855b06c6 0x21ee43d88c70afe 0x11a4471c3fb0a8d 0x147a473c3d10a8a))) (q (q (w 0xe7429248e989b6 0x159c34985c5111e 0x223e173854b11d2 0x9842bd840d027d) (w 0x1842130c5590a7e 0xd4431585b70cd6 0x1b5c4568439087e 0x228a2dbc2e70d96)) (q (w 0x161c2c28439087e 0xf1c31985cd0d3a 0xd9446085b70a5e 0x1b5c36c826106c6) (w 0x22d2130c2e70d96 0x16de1e3831b063e 0x183413185cd0c66 0x14ac2a4826f0a7e)))) (q (q (q (w 0xc5417382610a52 0x84c105888f0dba 0xa340d681fd042a 0x129436388910506) (w 0x12b4027818d02ce 0xf841ee833b0956 0x239c367854707be 0x21ec35f42618a8a)) (q (w 0x1b6415e82bb0dba 0x21ec3ea86dc84c7 0x98c44281450d7e 0x6340b38293033a) (w 0x8ec13582530db2 0x239c367833b062a 0x184636f82610a8a 0x159c315c7e908e9))) (q (q (w 0x136c1b185590dba 0x149428f839d06e2 0x1b7234ec5490db2 0x7bc2b481d90ab6) (w 0x11d41ce851d09b6 0x17142e486930ca6 0x87c184861d0c42 0x98c36c84ad0d3a)) (q (w 0x59c19d8261034e 0x9dc29f8549062a 0x1b3c2a2854707ba 0x158a130c4ab11ce) (w 0x4e443d81030202 0x9840a081450d7e 0x69c13c82770a7e 0xf841ef86110d92))))))) (q (q (q (q (q (q (w 0x59c18a854707ba 0xcec2a286d90956 0x98636f88e70d9e 0xaf4131c6910ad5) (w 0xa3430686c70b9a 0x9e436481ad04de 0xf7c2cb82df0426 0x14bc1dc86cf0a8e)) (q (w 0x13c0c681670a52 0x171c31b85b684ef 0x16442a4856b0d2e 0x1b1c15e83fb07be) (w 0x12ac234828d0382 0x151c256826104ee 0x235c2b541c18a8a 0x10d41ef85490d9e))) (q (q (w 0xa4c13c85970b26 0xf76129832f057a 0x165c1c883df0685 0x59c18a81ad0426) (w 0xf7444843e1809e 0x9dc0e083e104d6 0x15142a384ad04c2 0x172430988c48383)) (q (w 0x9de16f83d50c86 0xf76238882b0609 0x6b41dc82771199 0x10d410986cf0d92) (w 0x16442c983df04f2 0x59c19785570a8e 0x1b7213bc04f031a 0x151413082770382)))) (q (q (q (w 0x209c23841c1895a 0x9de15e825a84c3 0x15aa1f0c3b907a9 0x20b41824545912e) (w 0xd8a2e6c25b0b6f 0x149428f838909da 0x22e423844ed862a 0x14940f7851c8c23)) (q (w 0x165c1ef854683df 0x14740f784f68d3b 0x209e1c883428fd3 0x20b610581c30359) (w 0x76243dc8270b2d 0x203c2b448858abe 0x9ca407c2bd0612 0xe24292488f91b6))) (q (q (w 0x116c1f448b58686 0x230618f83ce9173 0x11d2466c31f078d 0x20bc34b48d7873a) (w 0x15ac29483c891cf 0x171c2e486970c72 0x122e4c6070c12 0xf222dcc5bb0b72)) (q (w 0x1a5c29785c70c6e 0x16ee2e4856b04b6 0xee41e4880d117d 0x97429783c88c0f) (w 0x18e615e856a8c6f 0x1c9c474c4c50e95 0x23b6080813891d7 0x119a470c43d11c1))))) (q (q (q (q (w 0x17f433844678782 0xe7426d852091df 0x193c34884750ace 0x23ce1b5856691e3) (w 0x186c478821f060d 0x23d61ce852091e3 0xf3a47bc4c50e4d 0x172c30a48f9814a)) (q (w 0x23ee0ce81d88c2b 0x159a2e5c5cb0c15 0x172412d460b89b6 0x1d5a47ec52b0b93) (w 0x17e40e548ff8b42 0x240647383c88bf3 0x240e1e485290acd 0x762316c62d06a1))) (q (q (w 0x1f2a482c2cf0592 0x14a42b549078b42 0x18d43498909878e 0x131439f490b8b8a) (w 0x169c3e8490d8f6a 0x40c20c490f8b42 0x244e2ae845d1223 0x18248ac4e30939)) (q (w 0x27c1284061804a 0x245e0318128813f 0x127248cc1010559 0xc6c1e5491b89e2) (w 0x247e2958586923b 0x18d41e349219126 0x16c400246358b8a 0x13143d945b18b66)))) (q (q (q (w 0x248e44783d88b67 0x22121edc0c507b5 0x1f94478488589b2 0x23c63cd82e71126) (w 0x164a492c10306c5 0x59c41649278aae 0x24a61dc88be905b 0x23ba495c3150685)) (q (w 0x161c10484ff05c6 0x8ec139492d8b06 0x171c3518836925f 0xb9c2a245c78c82) (w 0x1a4c2b349318a96 0xaf42b449338b8a 0x24de027892a926b 0x24e612d852b0ad5))) (q (q (w 0x17162e286050d26 0x24a2edc68b0bb5 0x13143c746058466 0x1cbc21e873e8d27) (w 0x24f617985989277 0x23fa49fc85111fd 0x182449c48ff9262 0x169c3aa49398d32)) (q (w 0x1d5a4a0c1c1051e 0x1d1c1c888a910a2 0x224414783430eaa 0x6344a0854707ea) (w 0x12b40278315065e 0x2841e249418382 0x251602c80909287 0x7024a3c3c50a7d)))))) (q (q (q (q (q (w 0x8ec46749498512 0x25361fa889c9297 0x17c04a494f8382 0x254e14881c092a3) (w 0x82c4aac5a70a49 0x12b40b38953035a 0x253c1a183891292 0x3ea4a7c04f062a)) (q (w 0x1aec06b81350b16 0x162a4a9c1470b17 0x22544a98307044a 0xb9c027831502ce) (w 0x186c19788510f32 0x634322860d0d3e 0x225611d88988b17 0x55418382250d75))) (q (q (w 0x2254379858b0282 0x6b439e82150426 0xfd434f861b0522 0xb9c32287990c1a) (w 0xcbc0b3818d10a2 0x14fa2c5c76b009e 0x243a306c1090142 0x253c4a081c10b16)) (q (w 0xe4409e458b9292 0x6b41a182150426 0xa441fa80f701de 0xc540b3858b0a8e) (w 0x162e4a481c1009e 0x172244ac4c50e79 0x16ea2e4c2c70162 0x16dc12c48998162)))) (q (q (q (w 0x226616388988b6f 0x27c2b189430a7d 0xc542098137054a 0x243c0a088f0921f) (w 0xd0c11d835d072a 0x6341fa875d0f2a 0x11a4027831502ce 0x23c2487c2530aca)) (q (w 0x422478c75d0476 0x23c41f483c10786 0x4f409f81410296 0x6b40ea82150426) (w 0x59c0c6890f0522 0x10f44a488f1809e 0x70425684ab086a 0x1b9a487c58b0a96))) (q (q (w 0x27c2e4883f1296 0xf8c208853f0472 0x75410a821311e2 0x59c0c68291035a) (w 0x152c1298565009e 0x23c44a5875c91e3 0x23ba478c54b031a 0x82429884ff02c6)) (q (w 0x79c15b82550706 0x11b42c187d70996 0x1a8c33c85670ad6 0x1a1432a86910c9e) (w 0x18f432086430d3e 0x152c1dc89290c0e 0xadc14488f0856f 0x12ac19784a5121e))))) (q (q (q (q (w 0xade2c581c1095a 0x23721c1c5630c19 0x52c1c1c383082e 0x183612888b0882f) (w 0xe0c0818563128d 0x35c067813b04a2 0x6b40ea82150426 0x59c144829101d6)) (q (w 0x14fa075c2530aca 0x3aa154c2ab0552 0x704255804f062a 0x209a075c2b70b16) (w 0xaae027831507ca 0x3ac1af80d70685 0x13c18a82b70556 0x194c23a40eb8382))) (q (q (w 0xc243108655074a 0x54435e82ab844a 0x31449142b7857a 0xe0e197879b0826) (w 0x27c1f184110a7d 0x75406b8135027a 0x18341ae8342813f 0x104c1c180cf076e)) (q (w 0xc540b3818d013e 0x94c23484ab009e 0x7543b6823b0f96 0xada1a1c213042a) (w 0x6b439f83430282 0x13c0b382890522 0x3ac2c585650382 0xd44408864a81d7)))) (q (q (q (w 0x18c4a242b7888a 0xa8615082d88687 0x20216cc55f1279 0x3fc09b4383842a) (w 0x1954310830887c7 0x3aa208c4750ca6 0x236c1ec40eb8b42 0x6b4109888c8827)) (q (w 0xfd40b382890522 0x4fc20b809e888b 0x161c11c80c5086a 0x183c350889304ea) (w 0x854109889f0d2a 0xb9c0d681d503fa 0x63414488910522 0x1bec3a8804f02ce))) (q (q (w 0x15943ab854b0e9e 0x12940278445051e 0x162c0e084ad0956 0x24fc3a3409f81d6) (w 0xcbc0c68891051e 0x27e04f80eb0382 0xb72075c23512a1 0x6b210ac2db03a2)) (q (w 0x13c0b382db8522 0x152c41b42dd8382 0x151a222c43d082f 0x1a7443d44ab87ea) (w 0x22d2306c3150b17 0x13c2a3831507ea 0x27c4a482dd0416 0x151a04fc4ad0382)))))))) (q (q (q (q (q (q (q (w 0xb763d481c187ee 0x1834109828905b5 0xb6e027816705ba 0x59c0d682130b15) (w 0x221216ec04f062a 0x59c26c855d09da 0x183422b85908c1b 0x12b441682dd033a)) (q (w 0xb7604f86d1009e 0xc5416e82790b15 0xb6c36f84ad009e 0x249216dc09f095a) (w 0x1fd409e8139072a 0xdd424e42dd862a 0x12122c5c49f095b 0x16b43d4460d8712))) (q (q (w 0xf1a310c2db013e 0x18f618f856f11ce 0xb6e16d85a10c41 0x2c43fe88e70ad5) (w 0xdc428f4621858e 0x1dc04a46418a4a 0x192e24884b28c87 0x15aa329c80d0791)) (q (w 0x7cc09446799202 0x13ec27e88488d3b 0x1af624884b089fb 0x1fd2408c8e70ad9) (w 0x122a3fac7450ea2 0x11442454827874e 0xe9c226848a90f7 0x1a0e4438682911b)))) (q (q (q (w 0x1f8c33f48878ad6 0x22c62718578913f 0x4f245ac0450965 0x14cc2c948db80f6) (w 0x17062e0800491bb 0x252473c0770279 0xbdc17848ef80e6 0xbde41d858885e3)) (q (w 0x14fa478c44f07d1 0x189431149018546 0x18961d980968c47 0x1ae2487c5490af9) (w 0x152c2b54925844a 0x24fe24884ae927b 0xc1a4a0c54b0b09 0x22124a1c5430c3e))) (q (q (w 0x25162cb85950a12 0x152413882df0b29 0x20744a249478a56 0x128240ec50105b2) (w 0xbcc2ca49498a66 0x1fb24a5c88503b2 0x11c1c147ed8732 0x6be0b381ae8707)) (q (w 0x158a128c16904a1 0xc541a244d989b2 0xca61898328868b 0xcaa1e2c3170789) (w 0xc4c196432b8626 0x6b60b381ac865b 0x6c20d9c1670365 0x134c27b41b182ce))))) (q (q (q (q (w 0x62e0b2818a89ef 0x13822b1c167100d 0x57c0cc44e18996 0x13fe26684fe8333) (w 0x5e2247c4cf091d 0x5541a1417982ba 0x13b60e984ec8687 0x13f216ec14f05b9)) (q (w 0x5743f544fd899a 0x16fe2df80048fd7 0x122dac5b50009 0x17d40e540058b7a) (w 0x72e2fb81ca8b7b 0xd4214ec6170539 0x18bc1a845f58c52 0xd4631883508bef))) (q (q (w 0x101230bc6470809 0x196c24744058c92 0x18be32f848e8c53 0x123a318c659091d) (w 0x19d4298448f8cba 0x192633b85308c8f 0x1552298c67b0a61 0x1a7c14e45558d1e)) (q (w 0x185e34a8616853b 0x1922323c6950c8d 0x195420246498d0a 0x16f634585bc880b) (w 0x16d22fac68b0be9 0x1a340e545b58d1a 0x18c634686308397 0x179a2e8c67d0ba1)))) (q (q (q (w 0x19f42f645e78cfa 0x18a633e86288bdb 0x177a002c66f0009 0x19342df45df8c9a) (w 0x17de32685f68b7f 0x174a2f8c6190be1 0x18642f145d38c32 0xd6e1ad80188bc7)) (q (w 0x6218bc3170031 0xc5400c43138626 0xc6618c8018862b 0x621aac3550031) (w 0x1cb400c436186c2 0x19363bc80188c33 0x6232ac7870031 0x1dc400c46598f16))) (q (q (w 0x19763ad80188cb7 0x6232fc77d0031 0x1dd400c466f8d9a 0x663a280188ceb) (w 0xd8a00bc01706c5 0x341b146778e0e 0x4e0098362801b 0xc621b1c7190ced)) (q (w 0x58c317431982d6 0x123e0b1848e8c5f 0x18a2318c1630c61 0x1be430c462982c6) (w 0x1936389864c8c33 0x196232ac7210ca9 0x1c2c32d46598e4a 0x1976380865c8cb7)))))) (q (q (q (q (q (w 0x19ba32fc7170cbd 0x1c3c33a466f8d86 0x6637e80188ceb 0x3400980170f05) (w 0x68425946778f86 0x13941d6851c8cf7 0x1a16280851e8cfb 0x1ed2345c31f0f69)) (q (w 0x13043b0468d8982 0xaf416186e48d1f 0x1a7e1d384828d2b 0x13043a546cd88a6) (w 0x1c6626087b28e0f 0x150a396c7f30fb1 0x684258461f8c3e 0x83410c808e8e8b))) (q (q (w 0x1dc623188a88eb7 0x2164410887d04b5 0x16ee47e85ba8eeb 0x21ca3bcc5570b29) (w 0x91c48c477d8872 0x116c1e088ae8f0f 0x37c051478b8ab2 0x3fc12488078786)) (q (w 0x90c13848738176 0x22be21c847090fb 0x15ea47ec4590ced 0x10d42c349198ab6) (w 0x25461bc857a929f 0x254e230845b0ced 0x9ba4abc063012d 0x64413949598a56)))) (q (q (q (w 0x34009865892b7 0x194047495d8f96 0x20043f8495f80e6 0x13442b487c48fe3) (w 0x13442b349618996 0x259623083ec92c7 0x16124b3c54f0ad5 0xf1a4b4c2010406)) (q (w 0x25a24b5c30f0616 0x256610081ff12b2 0x22a22ffc5bd0bfd 0x16743bc496d8b3a) (w 0x258e265896292df 0x259a0efc1df0add 0x118c2ca4967856a 0x18024b8c55705f2))) (q (q (w 0x118c3e846018b72 0x25d6280852492e7 0x25de26884cd0b05 0x154e17185530b0d) (w 0x19324bcc0310625 0x25ee00680170026 0x77a4bec4e10acd 0x14042cc41df83c2)) (q (w 0x260628084b492ff 0x9f24bcc16512f1 0x15242cc498381ce 0x261e28388a8930b) (w 0x24a4c4c3730065 0x1f7a4c5c0790756 0x13823efc36706d2 0x13fa4c6c5f70cce))))) (q (q (q (q (w 0x88c2fd498f8ce2 0x69c25849918442 0x4c32d49938a0a 0x1e563ca8017001a) (w 0x1ec24cac5330b31 0xeec1e34997898a 0xbde17b83069333 0x266e213841f0ced)) (q (w 0x1fc24cec55b0af9 0x156433b47f18fca 0x268617685fa933f 0x15e244bc8971279) (w 0x13ac2bc49a38ab6 0x18424d2c1d91166 0x14cc25849a78a96 0x26a62d085010b22))) (q (q (w 0x26ae2c88533095d 0x16844d48501013e 0x26b617d89449353 0x17da2a2c2c30a89) (w 0x25724d7c43f0872 0x12d23e5c7cb002e 0x24824aec5030676 0x13e42c449219002)) (q (w 0x20ae41584709363 0x20d2237c3a108dd 0xe4c2cc49b38b36 0xfbc29c84b2936b) (w 0x186c3f28270936f 0x1fc617387f09373 0x12cc25782170359 0x26ee41183ce842f)))) (q (q (q (w 0x11c44dec8230791 0x27064a889b2937f 0x160a4e1c3c3062d 0x160a40ac471102a) (w 0x7a404749c58a96 0x7641798592938f 0x2726119822d110a 0x24a3f4c5070fd1)) (q (w 0x164a4e5c22d00ee 0x23a4e6c50905f6 0x272429249cf80e6 0x274642384709393) (w 0x89a423c84708e9 0x65413745ff8bfe 0x130439949d385ca 0x275e26086ec93ab))) (q (q (w 0x150a4ecc45907cd 0x277641089db8d02 0xb6c25849df92d6 0x27862c084af05b7) (w 0x10b24f1c3930689 0x1382216c43306ae 0xe9423944338cc6 0x254011807093cb)) (q (w 0x51423840238126 0x4dc10c808080e3 0x34c30c49e78272 0x16ac2bb49e9819e) (w 0x27b61e2853e93d7 0x18624f7c4e30aed 0x1141a249f181fe 0xfcc06b883093e7))))))) (q (q (q (q (q (q (w 0x10e02188b49063 0x149a45ac4e50945 0x204c1eb49f589ca 0x22dc350481388e2) (w 0x1f5c4fbc54b116f 0x14c30c49f9858e 0x27f6198862c93f7 0xfac1f483910689)) (q (w 0x16430c49ff8786 0x280e25d87349403 0x25a315c62b0add 0x61424e4a0580ca) (w 0x2f430c4a0789ce 0x27c2584a09816e 0x2034466409f895e 0x124424e480d8fa6))) (q (q (w 0x1cfc19988e09417 0x283e248849a941b 0x2ec30c4a1189b6 0x232646484709427) (w 0x18b250ac491013d 0x30c5094a178bce 0xb040ef83089427 0x152c405858483bf)) (q (w 0x57c0b0826e9433 0x227e44f85429437 0x96a50ec4910a7d 0xb9c3f94a1f8476) (w 0x10f403847f3887a 0x288e28485969443 0x150a512c7e3117d 0xecc2444a278cfe)))) (q (q (q (w 0x277c3c04a298b56 0x227e44f83d89457 0x1642516c07f0279 0x131c3954a2f8a02) (w 0x28ce116808e9463 0x8ec15e867304c5 0x1832131c311061e 0x114c2cb460d889a)) (q (w 0x21a412d4a358a0e 0x28de31a868090d3 0xe3c09e4a398a86 0x28f6058825a9477) (w 0x28b251fc1f50315 0x11942cb4a2d88aa 0x136c2514a418a0e 0x155c4e64a438ade))) (q (q (w 0xfa41c883ea948b 0x19cc301825a948f 0x292e1d885269493 0xc1a4dcc9b90609) (w 0xa443954a4d844a 0x168e2d18546949f 0xfa2528c2e70b09 0xfb2529c3e7009a)) (q (w 0x295e0728a55867a 0x151a52cc85d0655 0x29761f88a5b8b5a 0x121a52fc04b07d5) (w 0x53c2434a6182ae 0x8ec173827094c7 0x299e2808a1494cb 0xa4439584c50eee))))) (q (q (q (q (w 0x2782534c3f70ee6 0xb7c28085930a66 0x29b6132849c94d7 0x294a428c19310a1) (w 0x8ec3234a6f8a6a 0x9241e180a294e3 0x120a539c0d10172 0x187c1844a75889e)) (q (w 0x268e27189a28c3f 0x295253bc20d0a45 0x124424f4a5581b2 0x21de223887694f3) (w 0x98a53dc2e70605 0xaec2e642638a96 0x277c2d6878094fb 0x2a0625f877a94ff))) (q (q (w 0x277c3c08a7f0a8d 0x98e131878894ff 0x151a541c3c114a5 0xfdc3654a858b52) (w 0x277e4ef878114fe 0x96253fc2bd0add 0x205c2c44a87857a 0x1d0c2d08262902f)) (q (w 0x169c3c28759051e 0x29a454042638a8e 0xc343f188bf0f12 0x1dcc1fa876f061e) (w 0x25aa131c26313be 0x98e52782630c66 0xc361d88067012d 0xc3e2ab82d31161)))) (q (q (q (w 0x147a131c2630d95 0x29121c6c527071a 0x1c0c2ff47598b3a 0x5b425145ff8efe) (w 0x1dbe285851e8e07 0x14923bfc1450609 0xd141f347898a0e 0x98e1318a2a92d7)) (q (w 0xfa245cc3c11171 0xa1451849df8782 0x127c51f849a9457 0x1e0251fc5391463) (w 0x9f2515c2891456 0x16ac4224a4585f2 0x138c2ce8576949f 0x13c1a24a698aae))) (q (q (w 0x2a2621a84849503 0x261a545c5130939 0x7cc0c5498788a6 0x41608280a2951b) (w 0x1272515ca2b04c5 0x2a462488a8f89ce 0x1fa2549c2bd0609 0x1fa62d28353074e)) (q (w 0x24143c3c2f30f0d 0x8cc11681d9110a 0xfa41a089c2952b 0x1cc41c49c387da) (w 0x19c09048398682 0x8ac28f4a978846 0x2a662bf88c70a0a 0x212244fc3b9113d)))))) (q (q (q (q (q (w 0x62a175c2eb05da 0x126c0f88a9b8062 0x15dc299849d153b 0x2a7e2d384e3108a) (w 0x2052550c4910cf5 0x231c4ce48158a96 0x2cc2e04aa383b2 0x5c3374aa58156)) (q (w 0x2a9e36c800d0026 0x21de20d83c110ed 0x762178c2f1124d 0x15dc0fc8aa9853e) (w 0xf044ec4aab8af6 0x2ab6069885493b3 0xfb2557c2c50ad5 0x5e2558c0db07e6))) (q (q (w 0x16fc2f380c912b6 0x15ba4adc5fb0bf2 0x2164162825903ca 0xf41ec41e58fce) (w 0x19fc30a87e304e6 0x2a1a01ec0c90d12 0x1c52162c15d02c2 0x164c21a87d30a02)) (q (w 0xee432287230b2a 0x152450d82df02be 0xfa41db8646950f 0x22b421a843d0e12) (w 0x1bfc44982e70c1e 0x58c0b0815f0512 0x192446f4ab38a96 0x1c2421e83b90ce6)))) (q (q (q (w 0x5842a58ab307ea 0xd1c1e3464982c6 0x19242d3871e91bf 0x19242d087228c93) (w 0x19242d6870c8c93 0x35446786fe8c93 0x152c06b8709087a 0x168438f870d0e46)) (q (w 0x5840af85a70b5a 0xb0c30846498c92 0x1af60d386bc8e1b 0x1c6c467c4c70ded) (w 0x2ad6147828b1567 0x246a55bc4e31415 0x14044934ab9830a 0x2af62a1871a9577))) (q (q (w 0xcaa41cc0551071 0x10f42c14abf86ea 0xe9423a4ac18a96 0x2ad43604ac3828e) (w 0x2b161c9892a956b 0x21641624ac78962 0x1bea564cab50df6 0x276a565cab5058a)) (q (w 0x2a1c33949db9592 0xb1430186490fc6 0x2ad437d816302c2 0x14044f042c58772) (w 0x2a1e2e58aca8c93 0xb14566c9db0e35 0xb14564860e858b 0xb1414486fe858b))))) (q (q (q (q (w 0x1922162c9db0e36 0x219c1e449db8922 0x1b02564c3b90c12 0x212c12e42c5858a) (w 0x12dc388484b8a86 0x167455d88b10e2a 0x286c32282df0e46 0xabc55982850dfe)) (q (w 0x150c34485cb04b2 0xb1438f815d02be 0x58433985490fca 0x1bec38d86c102c6) (w 0x212a559c3b9156a 0x2ad437d815d02c2 0x1c6c5598a269097 0xb7c55d87229567))) (q (q (w 0x1bec0af8a1b0c8a 0x22c43884a1b956a 0x208412c82af119a 0x58450d860f10b2) (w 0x286e55a86fb02ba 0x191c391860f0c89 0x5840af85490aae 0x58e55a86fb02c6)) (q (w 0x58c25f8a1b0e29 0x1bdc162871f0772 0x58e3608ab30522 0x58c37f82890d81) (w 0x1c7c55985a71566 0x213412c4163858a 0x190e1148642858b 0x1a6a37bc5510c8d)))) (q (q (q (w 0xaf42a5856b150e 0x169c2d0871f0e46 0x1c241fa86c08e2b 0x15aa0b1c54702c6) (w 0x58a384c54b0d36 0x58e55a86fb0e2a 0x1c5642c8681157a 0x109c426c0310655)) (q (w 0x14cc2bf849d0936 0x172c12c82af1162 0x150c05886890dc2 0x130438884e31096) (w 0x58c38d815d02c2 0x149a0aecab50df6 0x122a370c4e9075a 0x1c7a0adc15b0766))) (q (q (w 0x58c566415d82ba 0x167438f415d82ba 0x23d20aec15d1596 0x1c540ae46fb89f2) (w 0x289c38d415d8e46 0xa1437f471182c6 0x57c38887e51126 0x233c0ae86c102c2)) (q (w 0x1b2a0aec1630e36 0xc44247415f9456 0x58e188862882c3 0x18c2247c3110c5d) (w 0x167455d46298622 0x18c62d286cc8c5f 0x20e2187c59d061d 0x56454b46c181ca))))))))) (q (q (q (q (q (q (q (q (w 0x1b3600789fe8d97 0x1fa237fc5571381 0x5142a2435f86be 0x1bfe2cd86fe8a8b) (w 0x58a388c4c71405 0x82414c85f909fa 0x159c3eb858303ce 0x191c30b86a512c6)) (q (w 0x1f6431f88d90fce 0x98c12180c70136 0x58e0ae83b904d6 0x79c10482990bf1) (w 0x258c2b387d70b06 0x18fc46c87e70d4a 0x16c419a80c907b2 0x9ac13185cf0ba2))) (q (q (w 0xa644d045d182ba 0x258c2b387d703ce 0x18fc46c87e70d4a 0x79c2fc471582ba) (w 0x1a8434889770ace 0xa6417686470ce6 0x101238dc15d04da 0x9541a880b5021a)) (q (w 0x1a943f3864712c6 0x123c38d85870d42 0x1c541ea83310666 0x3242dc85bf0b82) (w 0x5742e8826b04c6 0xbb42de8432821b 0x159c3eb81e70532 0x23643f386a512c6)))) (q (q (q (w 0x58c08687d90c7e 0xc74190831f0772 0x123c339410d82ba 0xccc063826d0b82) (w 0xf541eb87d7066a 0x9ac13187e31002 0x4341e4416382ba 0x58c34886330ad6)) (q (w 0x4361dc831f0642 0xbb40f385fd131d 0x15ac19883330532 0x1f5c2c189770ace) (w 0x1f8c400869907aa 0x4341e3863310ce 0x22a2086c15d0772 0x217c12f41638b3e))) (q (q (w 0x9b62bc82af0792 0x15fa2e8c503013d 0xdcc426471586ea 0x19e238fc49d0e37) (w 0x180233cc52b0a5e 0x89e0ae82270bfe 0x15fa2ffc7af12f5 0x56a168c4eb05a2)) (q (w 0xf620adc44f07e6 0xf041f746018666 0x4fc0a581088e47 0x90c1394109827a) (w 0x23cc1e3413f818e 0x2d23f4c7e71042 0x173e0ae85b10b9e 0x1f5241cc50f0b31))))) (q (q (q (q (w 0x173a425c23b057a 0x1222467c0c70192 0x150a479c3ad0846 0xb042b54887910e) (w 0x8640fb8aa891eb 0x4e442081210246 0x9bc01c80cc83ef 0x1141f640cd84e2)) (q (w 0x37c4e140418082 0x25ee00a800908a2 0x26862a884410b05 0x57422084431091) (w 0xebc1d4800c9383 0xebe0ae892c8753 0x16c227ec15d09f9 0x57400245b182ba))) (q (q (w 0x16d60ae85b4800b 0x16e22e0c15d0b81 0x5742df45b982ba 0x17ee0ae85fa8b7f) (w 0x17e22fec15d0bf9 0x5742de45f982ba 0x72e0ae81ca8b7b 0x2642424c15d1091)) (q (w 0x574175492d82ba 0x26460ae8aa485d7 0x149a0aec15d12b5 0x24f24adc21f073a) (w 0x2f43c149ff857a 0x17bc0cc4a1b816e 0xa143b54a278b7e 0x16e43364a2b8dba)))) (q (q (q (w 0x22fc1c2833509fe 0x12443a2466d8fa6 0x7d40f485208e8b 0x5e42df85e8950f) (w 0x2a5e21e85888bd3 0x5c00680130ce9 0x17041a846758f46 0x109c20f8aa6954b)) (q (w 0xc24170892c9553 0x4b40944ab3860a 0xdcc38a4127824e 0x15fc2ac842a825b) (w 0x14ac2e4442b8af2 0x7e409447158c42 0x59c47d4ab583f6 0x36402080fa91f7))) (q (q (w 0x96c00e85e88083 0xcc41ea45e984b2 0x16d40654abb8886 0x7340ea82d68197) (w 0x173e04c85ce957b 0x2b2e21d84370c59 0x28f2566c20309fd 0xc745524a3d8576)) (q (w 0x172c4108636959f 0x127231bc6890d02 0x134c1ac849b109a 0x114495435989ae) (w 0x12c402784ae95a3 0x152c21e810c95a7 0x2b560c988c4821b 0xf6e13e832f07b5)))))) (q (q (q (q (q (w 0x127256bc02f0655 0x2a6c24d4ad982da 0x31c1eb4a9b893a 0x134024810895b7) (w 0x11c0844add801e 0x6b256fc00f0096 0xecc28e4ae18096 0x135404f87a30b5a)) (q (w 0x1ce2571c4d709a6 0x8dc57187c3098e 0x233a0e9c1d703a6 0x232a0ebc3c7003e) (w 0x1244654ae38282 0x1f8c1f04ae5809a 0x19fc30a892095cf 0x70c0e949218d12))) (q (q (w 0x74e26b84d50962 0x1ee2574c3f11255 0x1eba0e9c1d30972 0x74e0e9835986b2) (w 0x1ebe15882b90bf9 0x24f23d1c5ad0f45 0x2bae181861d0fce 0x2bb616f80c504f9)) (q (w 0x3ea2f3c5e70bf1 0x32a1f5c3eb13e6 0x13c52f40cb8156 0x297e2fe867093e7) (w 0x134c26a81d30a3d 0x241a269c5a703a7 0x1ce43a881931096 0xa24148828f0ece)))) (q (q (q (w 0x135c26a809f0f72 0x1e8c26987c703a6 0xf1a0e9c6d903a6 0x20ac18444d38772) (w 0x135e024834489ab 0x198a36cc31f0795 0xb7c54947398b7a 0x1f0c26083588ea3)) (q (w 0x6442dc41d383a6 0x13449543598bf2 0x1e8e18d886e8ecf 0x1ee60478119026d) (w 0x1f0e0cc81cb0bd5 0x1f1e17482e30bf5 0x2ab2415c3b90fd1 0xe8423a490780a6))) (q (q (w 0x2bbe06485b89527 0x2bc618181b71189 0x1606680050bad 0x23422ebc1471499) (w 0x2084579ca3d0a5e 0x6344624af58b96 0x2be605985b895ef 0x2712087c10f0605)) (q (w 0xe1622183d5070a 0x160a26fc4df0ad1 0x15a257dc57d0a92 0x134449a4afd8a9e) (w 0xb0426f4aff8996 0x143c17d892689bf 0x26c64d884b49603 0x2a9257ec2b515f9))))) (q (q (q (q (w 0x19ca552c3210662 0x6ac259429b8536 0x1b74140876a9607 0x13442678672960b) (w 0x57c05980ca960f 0x2c262a883508197 0x1fae11d816f0fd5 0x1faa585c4f10941)) (q (w 0x1cc02847eb82e6 0x2c3e280893e961b 0x1bb2588c5f702c1 0x159a589c79d084a) (w 0x11c0d84b158a56 0x14dc284850104fa 0x2a9258bc5950b2e 0x4f2552c31d066a))) (q (q (w 0x2c5e06a82f9162e 0x164a546c0291519 0x14042584b198a02 0x58a58ec4911637) (w 0x31c43e4b1f8a1e 0x2c86278818a90fb 0x1d2c3a68809141d 0x7660e981d89647)) (q (w 0x2412463c1d3118d 0x74c16e490583a6 0x20760e9881c85bb 0x252a459c1d31165) (w 0x74c006494b83a6 0x4e0e98012801b 0x269200bc1d3002d 0x74c4e449a583a6)))) (q (q (q (w 0x2aae0e98aaa9393 0x2a62178c1d305e1 0x74c54a4a9983a6 0x2a8e0e98aa2952b) (w 0x7da1d4c1d30751 0x74c47d41f783a6 0x23ee120867283a7 0x1c5a14dc2410535)) (q (w 0x59c3898725163a 0x23ee2a788fa964b 0x17ea593c00d0031 0x5c32e4b2985ca) (w 0x5c32a4b2b801a 0x5c009865e965b 0x8ec01e4b2f801a 0x2c9a599c9911663))) (q (q (w 0x128a593c0170026 0x186259ac17d09ce 0x252a59bc00d002e 0xbec5114b39939a) (w 0x76259dc8b31447 0xee45994b3d85f6 0x2cfe46686d29667 0x2cb25a0c52b04b1)) (q (w 0xc0a596c00d0026 0x2d0e12c85e903ba 0x2d1615882b90bf5 0x15aa5a3c2c30dc5) (w 0x10845534b419682 0x1de4287850d1556 0x167c2ab86c302c6 0x2d2627184a282c7))))))) (q (q (q (q (q (q (w 0xb942f786010331 0x2d2e13882730b7e 0xf66064833507b1 0x1b1a59dcb3b1161) (w 0x20e25a6c6bf0162 0x54c375483985f6 0x5443554b4f8296 0x52c37146ab8296)) (q (w 0x76417d88da96a3 0x2d4e0bf8a7891b7 0x7625aac229011d 0x7625abc22b0462) (w 0x48c0328b598202 0x5e25adc8c70252 0xbbc0ec4b5d8bca 0x21b446842ef85ea))) (q (q (w 0x2d7e03b883e90db 0x66e0cd807b00a1 0x15ea5b0c0ff03ed 0x153430b4b639166) (w 0x214e10f88528c2f 0x5d615c817504b1 0x2caa59bc013166d 0x8140cc4b2b8026)) (q (w 0x2d82102c13f10fa 0x202428f4b61819e 0x2d9610381989013 0xc2c567c321159d) (w 0x2d8600a8b6096cf 0x122237bc48f0ded 0x2dae2d58b69874e 0x2db617788ed03b1)))) (q (q (q (w 0x16224b4c9690605 0x1bda5b2c8c516ca 0xc8418f8acf0b82 0x234416388108def) (w 0x38c06e87829023 0x2b1e56384b281c7 0x26f61dc89bd1441 0x1e0a48dc17d1235)) (q (w 0x12c25b7c0cf01a6 0x107433b4b718a0a 0x764442878696e7 0x2dd622a86768f0f) (w 0x2daa5bbc4b90f75 0x142c2914b6b88aa 0x2de645985750456 0x1f625bdc45d0ced))) (q (q (w 0x257a5bec43d0fe6 0x16ac4f7495f80aa 0x2e0627881d896ff 0xcaa5c1c20d0279) (w 0x24143c34b8586e6 0x17402b86548f0f 0x2e2655f849c970f 0x208c4664b8b893e)) (q (w 0x12740178abe9047 0x8bc4af402f893e 0x33e067801892bf 0x2afe20e8423002d) (w 0xcaa5c6c2070b09 0x12741b681818302 0x2e3e2bb85330936 0x2de24d6c9ad1295))))) (q (q (q (q (w 0x28bc3dd4b79874e 0x2dce2118b729723 0x2dea5c9c435145d 0x84c5b84b7b88ca) (w 0x7640e98b70972b 0x2e66299855b172f 0x20225cdc759118d 0xb344638b570a12)) (q (w 0x2c9a404c5650dfa 0x21925cec41b0842 0x229c1f04b9f82ee 0x229e2218331082e) (w 0x12d24b4c2e912d1 0x172c5a14ba189f2 0x6845634ba38c46 0x1dd60108774974b))) (q (q (w 0x10f449e88d50fb1 0x26f605889bc91ab 0x28f2406c3b91019 0x8ec42fc8d110be) (w 0xc7c40c87d2974f 0x2e8c35348198772 0x2eae0c682729753 0x13825d6c6350d41)) (q (w 0xc6c50847398e72 0x2ec61d6832a975f 0x19da476c2f311d9 0x7dc2448103074e) (w 0x2ece0ab88f30e3a 0x200e49e88030889 0x12325dac2f504f9 0x115c5314bb7875a)))) (q (q (q (w 0x17b62f68aca94c7 0x2e7a5d0c32f1741 0x8a40ec4325864a 0x18d43074229845e) (w 0x12a45b246358772 0x1f8c40089290b12 0x193c30a86450953 0x17ac2544b658cae)) (q (w 0x5dc30a85b50c8a 0xf2c432863b0c66 0x31c06482e70772 0x179c0bc44a996fa) (w 0x106c21086768bcf 0x65c19c892290cb 0x12a618f84a88673 0x2dea594c2e11651))) (q (q (w 0x1eec1578a2f10ba 0xee418f881910d2 0xeb44cf48198aae 0x24524cfcb6b16fe) (w 0x2d5a5cfcb7f0a66 0x267c5bf85270ab6 0x1bc24cfc71d09c6 0x20da5dcc42510be)) (q (w 0x21142a482af1752 0x2ea6173823b13de 0xb344638b570edd 0x268c5ab838c859b) (w 0x762166c4e3059a 0x9f429d824b16e2 0xfdc245438d85de 0xb345548ba89777)))))) (q (q (q (q (q (w 0x2ef62e0848e9753 0x21a45248321063e 0x12a621e84a89493 0x2aaa5dfc2910dbd) (w 0x1de40b18b1f0836 0x1b4422b86c30aae 0x58e5df82910daa 0xcaa58fc1651229)) (q (w 0x5c43f54bc1800e 0x223e44783d68fd7 0x22fa19cc0c90671 0x180c2a887e3154a) (w 0xee412d88691492 0x185414d87ea9493 0x1df214dc63b0c66 0xf1c37b8acf0d42))) (q (q (w 0x218643083c88fd7 0x9740b88bbd0535 0x8ec31d85cb04b6 0x64419a89228537) (w 0x7642888aa69247 0xe441c48488954b 0x2ef6024892a959f 0x1de2411c82308d9)) (q (w 0x1de62ab8593072e 0x192a5e1cac5042d 0x1ec0ec4bc5831a 0x3240c8888e80f7) (w 0x126c590849e8323 0x2c8628784b0911f 0x130e3a584c30e4d 0x2114215836f0a4d)))) (q (q (q (w 0x14cc450442b89c6 0x1d3a5e3c4e31162 0x74c5904bc994e2 0xd8c0ec41d383b2) (w 0x156c04f85050a06 0x13a427585330ab2 0x140428187ca9643 0x2f3627581d89797)) (q (w 0x13ac5e7c2f303b1 0x26ce4d9862f1602 0xbc2512c32f1449 0xa241fd42f18a12) (w 0xb541784bd18a8e 0x142c28e42f1918e 0x2f560f4852697a7 0x1c7e248871f141d))) (q (q (w 0x5725ebc1f10939 0x2b544e9813f05c2 0x18ec0b781710c2a 0x8ec1dc83c910c2) (w 0x2734463415d8326 0x21862718557106a 0x2f5654d8bd50939 0x2f6654d81e90939)) (q (w 0x2f6e2ac841f0af9 0x2f425eec18d1741 0x2f7e23485a707a2 0x231c4d9815d0f55) (w 0x155c5d386ed139a 0x1eb438987b50ec2 0x98c2d383b9098a 0x1c4c4d987b482bb))))) (q (q (q (q (w 0x2cf24e6c4c50b4e 0x12fc3d54b3d85e6 0x1bb24e6c9cd098a 0x131438987b51736) (w 0x5764e6815d0162 0x27361dc829b0ff9 0x224c2c4818f0cd9 0x18cc30a87e31002)) (q (w 0x273405987eb0c76 0x15ec20f85ff06fe 0xb9c3d684a51642 0xee421e823b0322) (w 0x169c4de86ed10ba 0x2142336cb7d018e 0x17442ff47eb8666 0x19b42bc8bdb0a66))) (q (q (w 0x1bb442e87eb0f56 0x98c2d384c50ec2 0x1422bcc15d137a 0x1934109864f144a) (w 0xe74051883f08da 0x23c4aa811700c6 0x51c35a8077045a 0x231c157843d07ba)) (q (w 0x14ec29c814b0e26 0x2942a3809f01f2 0x31c52487ab0a0a 0x1fac46386d3018a) (w 0x8ec1738b7d0322 0x1eb438987610dda 0x26f42bc82af098a 0x169c1dc815d087a)))) (q (q (q (w 0x63425a405184c6 0x1624197889309f2 0x1f8c40088bf123e 0x10f431d86330c2a) (w 0x144474411785ce 0x264c0ec405197be 0x15e6299855b02bb 0x13143ce81c10da5)) (q (w 0xa4a028c0510b4e 0x21320e0c54707ee 0x14cc24d849d025a 0x174627185a71162) (w 0x51c35b80771465 0x1efc21e82e707ba 0x1bbc463811d10c2 0xee438b8763174e))) (q (q (w 0x2184373411d855e 0x472336c7010eda 0xfec07c80f7097e 0x151c1e8846917a2) (w 0x24207cc5d10b4e 0xac013800d0732 0x8dc0b684a30656 0x1474293826d03d6)) (q (w 0x11ec23e8b4d157a 0xa24210841b084a 0x138c1dc83d117a2 0x17442b885a70a8e) (w 0x12fc3cf411d953e 0x3e408e829307ee 0x151c2718a9f0e3e 0xbbc09e40f98b4e)))))))) (q (q (q (q (q (q (q (w 0x1ade25f874c846f 0x138c54f871f01f2 0xa24362405180a2 0x1cfc08b88cc81f3) (w 0xee437c85a71366 0x224a38fc0f90e52 0x2df40648a270c6a 0x1d6405980ab0e7e)) (q (w 0xabc463886903fa 0x1cac37c84a50e3e 0x2e9c371823b063e 0x1cd407c87290772) (w 0x70439846358972 0x1c9c2d380f90c6a 0x14741c581368383 0x231c59b850b00fe))) (q (q (w 0x1b8c08d8427083e 0xa4c07b80ef174e 0x174408e85470e52 0x70439984e3153e) (w 0x169c02887270df2 0xcc427f40518772 0xc452c842a81ef 0x126c24e8bd903e2)) (q (w 0x46e27184911536 0x46c08ec4bf0f75 0x14439d84c50f62 0x13e45d68afa8237) (w 0xcac1b684270a42 0x2f6416a831b0062 0x124454d849b093a 0x47421e84e30772)))) (q (q (q (w 0x16743e789bd0de2 0x13143d887a50236 0x46e02887530e76 0x18ec2e58ad904bd) (w 0x1bc405882bb0792 0x22c44228533084a 0x13143d884e30772 0x14cc54d41c18b56)) (q (w 0x138c21282d513de 0x7042d584c50f62 0x1443a9873b0236 0x5b4505811c8663) (w 0x138c1dc857104da 0x7042d584c50f62 0x156c5eb82d684db 0x138c13689ef0a66))) (q (q (w 0x7042d584c50f62 0xcc43a986f10162 0x146028873b0236 0xc0a08dc5bf1689) (w 0x156c5c041c18c3a 0x13bc213857684db 0xcc622e8b3685af 0x1e72215c0071785)) (q (w 0x9b42bf4571898a 0x15fa136c8c70af6 0x13d646381d909ea 0x223a31ac1a71769) (w 0x8ec51e471f8656 0x9b6212826c90a3 0x12345dd84210fe9 0x223e0a983f70b52))))) (q (q (q (q (w 0x11c2474c0bd122d 0x10541e2491785fe 0x234c15680a18142 0x14c3c144158496) (w 0x248e06489229367 0x261a391c4590e45 0x16940ad49878b3e 0x1b862d586e082b7)) (q (w 0x173a4dec16b163d 0x159459145cf82be 0xbc62ce82f0939b 0x7da430c59d10c1) (w 0x410241f78296 0x8162ce88088003 0xeba404c5ab16f1 0xc2c37b43af92ee))) (q (q (w 0x1bde0a6895e8617 0x8124afc0b716c1 0xa3c36f420585a6 0x289626286d292ef) (w 0x2692519c28f0d89 0x12fc3b149a585e6 0x12fc14786d49493 0x138c53688b094b3)) (q (w 0x17441328a0a957b 0xf444714ad989c6 0x131456c86d2963f 0x12e43694b21851e) (w 0x2d8625f86d49647 0x1445198b2114b1 0x15fc2ad8bcc94b3 0x128a590c8c70af6)))) (q (q (q (w 0x169c5d44b798656 0x1b0c1358263036a 0xa1c3644b818da6 0x11a40b14b9b8522) (w 0x166c2a384b907f6 0x296414883d10dbe 0x2ce423d888082c7 0x238c53484e308ae)) (q (w 0x1b4c2ab859b0a8e 0xf4414886df0d86 0x149a0b1c16314b2 0x1b42440cb8f0456) (w 0xa440af86c70952 0x2e02471c1b51736 0x2df435f80c9018e 0x1b1c3688ba7087a))) (q (q (w 0x238c5cd83b90522 0x29e2471ca5902c6 0x2e061dc8117123a 0x1afc0fe84251641) (w 0xc940638a3d144e 0x299432283d90476 0x172c3f186c70d86 0x18ec31982910c2a)) (q (w 0x6d41dc86d90972 0xc962d48b9b02be 0x17441578ac904b5 0xc9436386d30476) (w 0x58c5cd88e30522 0x58e52c828d14b2 0x2dd2192c53704f9 0x58c36d45378896)))))) (q (q (q (q (q (w 0x1445bac28511c7 0x16745c98818971f 0x1e0425487cf0aae 0x1bc411d8051036a) (w 0x2e3c3b487a5174e 0x2ddc0b183b90ea6 0xccc30344a982c6 0x9740b68b810f76)) (q (w 0x58c3d8823b1592 0x1674166899a8c0f 0x1f3c166c71d14d2 0x1bc425487b10c0e) (w 0x1d4c1dc87a5174e 0x58c5c7876900a2 0x2f403781248953 0x13ac5d98a290206))) (q (q (w 0x15fc06285370cee 0x2dac3788a6510ba 0xabc15d86150b56 0xc7c36c88690c76) (w 0x12a45dc88e302a6 0x1d4c5c787690476 0x2e422bfc3b902c6 0x155c2cf84570972)) (q (w 0x12a40b1857f0f9e 0x1ec42d5899e8aff 0x12a40a98bb90afe 0xee45c787690476) (w 0x58c02888e30ea6 0xbbc20a81d88953 0x18d455c88b30af2 0x1cea2bfc2450922)))) (q (q (q (w 0x1da45ba8607898a 0x38c2bf463582c6 0x12fc3dd8a0b0312 0x12a438e83d10e76) (w 0x18d43d884e30ed2 0x1da4254827f02c6 0x239c5b640e382c6 0x247424d457f85de)) (q (w 0x138c1dc8491022e 0x1fac3dd84c50f62 0x238c254828b0e76 0x38c0b187a50f9e) (w 0x147428288b281c7 0x62419583ad025a 0x16ac2488a0b0936 0x131440d411789c6))) (q (q (w 0x1cea31ac8e30952 0x1ec41458117023a 0x38c254871d0c6a 0x18ba071c16311c6) (w 0x16742ab8b01134a 0x1eec32987d28c6b 0x38c38e83b90c6a 0x1ec2329c1630952)) (q (w 0x28bc3dd84b91676 0x155c38e8653086a 0x58c25480e30b3a 0x58e25c87b081c7) (w 0x4e2254c9511069 0x51435f46538206 0x21a62d38b1e9033 0xc1a471c4bf0f7d))))) (q (q (q (q (w 0xa3c028410f821e 0x181c3d848e790d2 0x43a48ec8e70c0f 0xf7431182b3125a) (w 0x28840a285bf0cae 0x4a2087c43d015e 0x126c195842706ee 0x138c3f587bb0922)) (q (w 0x1bc40a582d3014a 0x26408785cf0036 0x32412987c10f02 0x1da4173872d01c6) (w 0x14448e8281087a 0x1cec3d287cf0db6 0xfec452410f91ce 0x1c7431a811c8e5b))) (q (q (w 0x239c39d810f00a2 0x1fae02c80fa821f 0x239e248850d13c1 0x181a48ecb831195) (w 0x14dc413460794b2 0x14da413c42110ca 0x25462468487075a 0x472413c153104e)) (q (w 0x1cec38e8051022e 0x14652c810f0c0e 0x14e423c8911154d 0x25540a78b6b0a66) (w 0x151c0ce850516e2 0x2c8454c84e90456 0x2d3421284b90daa 0x21a402885a90d86)))) (q (q (q (w 0x138c440410f81c6 0x1b0c08786d304da 0x14443485a9084a 0x14414880e3169a) (w 0xe945b28472821f 0xa340874117828e 0x206c36d410f80a2 0x1ae2136c051036a)) (q (w 0x16fc02f85ef022e 0xb9c06280c901f6 0x1e040da843d16fa 0x2dec463885c822f) (w 0x12e43dd8a2f1602 0x155c2ce82cd0f62 0x216c0a581170f9e 0x1e94028871d014a))) (q (q (w 0x2cc05583d107f2 0x38c36d80b10de2 0x9b43a94117821e 0x2a6208bc10f022e) (w 0x12e429b87bb09d2 0x267c07787b11766 0x55c38e85ab104e 0x2c437880a5084a)) (q (w 0x38c36d8051022e 0x1460878753021e 0x146028810f04d9 0x1a04071c8210ff9) (w 0x45e028810f8a86 0x277427184911141 0x130426387110e66 0x2752136c0510772))))))) (q (q (q (q (q (q (w 0x2f742c442cd898e 0x1f8c21e88bf1242 0x1cfa23cc67f1002 0xee451c45a9898e) (w 0x181e1b6832a8bdf 0x126c40dc31b1471 0x138c02883b90922 0xee44368542904f)) (q (w 0x11e6173847890b7 0x282a434c4c70e61 0x74a436c491153a 0x11740e9cb5709da) (w 0x140451782f3095e 0x22062ab859d0c5e 0x140444081670961 0x220613680510d1a))) (q (q (w 0x2d5c0ec84eb0d09 0x1674317875905e6 0x5ac13680510d1a 0x130402844eb9102) (w 0x1eae25d87aa8d0b 0x14427588818d0a 0x9f416f858889d7 0x12cc25a853b09f2)) (q (w 0x22fc1eb832f018a 0x228621e87e31002 0x150c260867f0f3a 0x1d82488c3b90342) (w 0x150c260879d08f2 0x13ac13689110772 0xa14369491180a2 0x267e342826d1337)))) (q (q (q (w 0x40c1e580a503ed 0x17fc55d830b0896 0x1bb40a9885d16d6 0x28f436982af1626) (w 0x2cc443e8b43018a 0x1d841738a650476 0x172c41087e3133e 0x1a0433f86230c2a)) (q (w 0x1c4c3a585430d12 0xee434287770f5a 0x144275826d036a 0x24442d58469094a) (w 0x209c275c0511102 0x1b7c43086be8d0b 0x9b44de885b050a 0x12ec3cf46ed80a2))) (q (q (w 0x1bb637684ea904f 0x46a2f7c5ef00a1 0x274c12c80ab0166 0x1db411d884f1662) (w 0x98c1dc87c90f7e 0x218634485cb0c2a 0x20d415788bd0cd9 0x2d240b688610b3a)) (q (w 0x1a242e585ef0636 0x13ac271885b0a86 0x17be37680510d0a 0x87c41488d70a4d) (w 0x5142a1861f0d0e 0x20d410282af0dca 0x17bc3ab87490b3a 0x13ac271849300a2))))) (q (q (q (q (w 0xd1c1e5420584da 0x22fc1eb803b0196 0x1a0441083b9087a 0x1442a1867f0fc6) (w 0x14413588270797 0x129c1038a2687af 0xec17386450b12 0x10f445f83cb0fe2)) (q (w 0x57c13681b50772 0x20043f186890c2a 0xf2e02885430cfe 0x2cc40ca811b1745) (w 0x1d7c17386450476 0xf5c1e5879f0f42 0x185408b80ab0166 0xee42a1815f0d12))) (q (q (w 0x13ac249826d036a 0x46e02882050d0a 0x1a140cac4bb0e99 0x2cba08dc11b00a2) (w 0x29a420d8421130e 0x1a1408d84bb0f7e 0x1b52102c05109d6 0x2d0a1e5c4bb050a)) (q (w 0x188c173823b1662 0xf5e2a186890b96 0xf5c2f7c4bb0ec5 0x20845e382af0796) (w 0x57c08b86810156 0x1441dc82050a86 0x13ac249826d036a 0x65408d85ab0d0a)))) (q (q (q (w 0x1b5208bc0510d0a 0x46e14586d3096e 0x46a102c4c10f39 0x45c13680511222) (w 0x5fc40d8b488237 0x46c08b83b900a2 0x24640ec411b84da 0x13043d543cb9166)) (q (w 0x5ac58d872487af 0x130436944eb82ce 0x1c4a028c0510cdb 0xa2c02846858982) (w 0xc62028c11704da 0x20240098017001a 0x106c21085331162 0x5fc4de8b9f122a))) (q (q (w 0x45c08d85ab00a2 0x34c067405184da 0x45e51286c4819f 0x1c9a08dc23904f9) (w 0x1e409e46ed898e 0x83610681d88f57 0x13e425a87ef07b5 0x14a43f0858305be)) (q (w 0x20043f1843d1142 0xc6418a867a87b7 0xacc15f85fa8cf7 0xf6e0d083da8bf7) (w 0x19fa11ec23d04b5 0x11e21edc54307b6 0x10f433f88010fc2 0x1f8612b830288f3)))))) (q (q (q (q (q (w 0x29943f988ab1105 0x21723f8c43d05ce 0xefc56d42f185e2 0x1fce0a68b5a877f) (w 0x2026176818f1189 0x1ba40dc0730121 0x17f44c7406f83a2 0x20d6271886c904f)) (q (w 0x12ca42dc5331161 0x192438b485d9756 0x1124517486182d6 0x220e2328a229103) (w 0x246c5ab876f03b1 0x1dbe27185330ab6 0x211454f853314d9 0xf2a450c4e313de))) (q (q (w 0x220c5e742d185a2 0x129438843cb9482 0x73411680229107 0x22fe2fd8ab29157) (w 0xb9446bc221060d 0x1e401148bf917e 0x235e17488d68047 0x2446184895b08e9)) (q (w 0x27ea116c22d03b1 0x1dc455491980b2 0xafc11183089157 0x160c10484fe857f) (w 0x263e0638aee92b7 0x217619783d310b9 0x138c45882af1221 0x1a24311859d0aae)))) (q (q (q (w 0x126a488c6871052 0x150a4cfc37106da 0x1efa4d2c2e708f2 0x12ec36a49d58976) (w 0x12bc49b84b093bb 0x1cfc1738728926f 0x72c158825893c3 0x66451385eb02ee)) (q (w 0x21f413880c902ea 0x8ec30a85cb118a 0x666206842882ef 0x4a408f836f08f6) (w 0xfc42d141cb812e 0x1a043f389348b47 0x27ee1f88a848bd7 0xf22510c503127d))) (q (q (w 0x51447f4a299136 0x23fe14788910586 0x1d5447f85ad0e91 0xd6247fc28f0dca) (w 0x136c49a418f831e 0xbde27c82f686b3 0x121252cc5ad0f4d 0x179a51dc4551476)) (q (w 0x36c13e4a6d803a 0x2a761b584e0950b 0x12c4257804f0359 0x96c40f856c9593) (w 0x218a2b6c2c70162 0x277a0b8c1710642 0x1443cb88770256 0x218e44e841b090e))))) (q (q (q (q (w 0x277c56dc4c10f1d 0x218c028812b16fe 0x4ae2ac841b090e 0x4ac43b8b7f15b5) (w 0x106c43180510ab2 0x218e02887468257 0x7ce24e81f31535 0xd1243bc0510f29)) (q (w 0x4aa577c3890026 0x14642ca412b888e 0xcec2574b018b32 0x2e841ea450d8a1a) (w 0x13c58e4b13938a 0x253c1f44b1b961e 0x25624a7c5350a92 0x14f41f3480b9016))) (q (q (w 0xc5418b83e6963f 0x14042c286589677 0x1443ae465989f2 0x2d6e21a89c49693) (w 0x5b429583590945 0xd6615e825f04b6 0x12ca162c2bd0589 0x2c9a5b2c16702d6)) (q (w 0xd8a5bac45f08b2 0xfd44524363883a 0x26400e8a2696ef 0x96c0db81ff0072) (w 0x172c1818a65117a 0x196435386230c2a 0x54173823b1096 0x152c38280110016)))) (q (q (q (w 0x19720dbc717057a 0x4400580150512 0x1c5c0db84b08cb3 0x6de392816b02ce) (w 0x212c0c982910df1 0xa3c00c8659036e 0x1c94008800b002a 0x2274390419396ee)) (q (w 0x1c5a0c9c3f50326 0x5ac0b384b9158e 0x64e008871d0326 0x12741ba800b0655) (w 0x5ac0dbc165093e 0x64e36181930e26 0x1c840b28ab70d09 0x197417384ea86eb))) (q (q (w 0x5a400a82df150a 0x5a60b380110016 0x13aa1b1c42306c5 0x5ac25884f91432) (w 0x1c5c1ba816902ce 0x59c0088ac682d3 0x1c5c0b4837582d6 0x5a60c986c30976)) (q (w 0x64e2ab859d1161 0x5ac0b284e30941 0x2ac059800489d7 0x2ac57c46598476) (w 0x1c161de83c88d87 0xfb44f38395026d 0x1c5e1c483448e27 0x5ae0b581650b15)))))))))) (q (q (q (q (q (w 0x240a2c5c9bb08d9 0x150c34088210fce 0x240e1b784868e4b 0x15fa4ddcacf1255) (w 0x35c43849e781ce 0x7c434e487187e6 0x197a34ecab50942 0x74c2574a858972)) (q (w 0x1404299855d0abe 0x2d020e9c5a5145e 0x19442e5855f8fce 0x21642af4ac78cae) (w 0x2b3e1dc885e8abf 0x17b600085ed077d 0x126a57cc33b1441 0xaf42db4b7b89ca))) (q (q (w 0x2e0611d82c48b6f 0x271a4afc14b12bd 0xa8409449c780e6 0x60450742a18242) (w 0x111c4ef4181956e 0x172c3f383589707 0x20421acc6890d02 0x1942408c52b0a5e)) (q (w 0x24fa57ac65715ea 0x62a16dc49105b6 0x16944ba4b8f8fb6 0x1f7e3ef884692eb) (w 0x2c9a4d3c43d134d 0xe2e203838b06de 0x121c24683ad0fe9 0x1d5c51786b69723)))) (q (q (q (w 0x22440a186951262 0x1d54205841d0dca 0xecc5ce8b270d5e 0x1c9c1d6838b074e) (w 0xfdc0a98b910522 0x1a544fb84169727 0x1fd43ab84231122 0x2eec43f8755086a)) (q (w 0xfdc5c88b93111e 0x14f441847f582a6 0x1fd62d687f48a7b 0x85a447c0bd01f5) (w 0x14d44184b919256 0x36406880189063 0x2e7e1fa82929727 0xa443634ba18a8e))) (q (q (w 0x2eae02887549753 0x2eb603383b11395 0x270c07280df1675 0x1d544a686c69677) (w 0x23aa4a6cbab0e8e 0x2edc59348eb9752 0x2e76095888d173a 0x2eae1d383ad164d)) (q (w 0x27a5d9c98f1595 0x28415448dd91ba 0xddc01380968143 0x2c9a5dac329065a) (w 0x13c4dd4bb78762 0x24fe248893f0962 0x12bc258804f1059 0x20b62728a0e809f))))) (q (q (w 0xd125bacb7507d1 0x10ba1a2c9d91506 0x33c09b810701fe 0x16404680530032) (w 0x2261b7838b0112 0x131c27181810e4d 0xdbc046c1950e0e 0x7c01d85ce819f)) (w 0xf241e383d50fb2 0x194432788210fc6 0xee1dc843d08da 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93702598165064096694992915),(2,6287759922768338584462920419164164),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(17,515045625780947561594479673489),(23,125909249327253),(29,4685909891720205991964),(30,13909236889828251287559),(32,67103352950413652806238343),(33,127008760733831),(39,1071983720075280561),(40,2072663),(48,756695457309204614),(55,918837137985609860),(56,193520556818461),(61,837764099563708551),(68,5111721884058683880660989924941876),(70,1139522867991355444),(79,1121527164602957921),(80,124259176767643),(101,243223518479818758),(102,93702007797182400056147986),(103,9335047911725727686708),(113,27985109012),(117,7674606730971398152334),(123,13503516617594961977390),(124,136901479956520),(130,66196437058138960729112723),(132,549711270910478341008260219022),(134,572025878663061559),(135,8120885268),(139,15302197400),(141,855784545655636019),(142,136354877866025),(147,8228238752157111845004),(149,9445872500154771898583),(150,1153060606586691772),(159,1396163716931960851),(173,1148541614467260561),(174,8523413677836462293154),(175,67),(176,222108194734179),(177,136354743648359),(180,163),(181,15369609379),(184,3025504746359159422981),(186,1387164214124494893),(187,589386673847065438610858651662851745628200),(188,10773348923201055662084),(197,810742502202318980),(199,2150098843603716459575852614696964),(200,28412966863738020437499911),(201,140204712960188),(202,126455917781044),(204,1135030266232406171),(205,7305698876042572267655),(214,819750800968704134),(215,1035927981531660455),(216,1035923583082487942),(217,1035927981531652230),(219,15369781411),(224,228702579818544),(229,41875083615627495819983196100263772296),(233,9408879932815751585954),(235,6896234691593818120354094314086421),(236,102266259734690),(239,1711543788650209312),(242,1878069767647412269),(247,140753461969069),(249,8707894651362471116941),(251,549711874340239876355876110484),(258,125359358943328),(262,860289795288826018),(266,138551150149788),(267,8523413684433464918150),(275,1176501089039917271056484411686916),(276,837766848812695697),(278,837766849014022289),(283,67102135271651103980306574),(286,1387141674538803220),(296,837769598330101906),(304,3579091736498885148704),(305,1491011),(310,16979918935),(315,1387177408264028180),(333,31149669887231648398653689182141701081080587763718),(334,124826092160020613624643610),(336,623988277361513036796581281932),(340,124258908332187),(341,436882151955496977),(347,311992929939422362203222278210),(351,1441176622521909277),(354,563016477431971876),(358,15302197369),(360,9445872497403442348194),(363,9445872513899338244253),(364,140203706269883),(365,1121527164602982526),(366,8301953676907440742550),(373,2576128490155799620174094440783916),(375,105015642783906),(376,77380661434337277001351325),(379,8818115676067049373728),(384,1391646373744869408),(389,69288585408782522599772922436403740678),(390,7563957791726800871560),(391,1148557008569802909),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(402,1130507972356915350),(404,15302492357),(405,13691822212),(406,15302434948),(408,9408843893572164190248),(411,12618036870511105556559),(412,3800421137435417001991),(417,7674552683927042113669),(418,77077507502626044578029774),(424,15053020595190753755202),(426,923326993851793540),(428,13909876463652198326292),(429,932334193106534532),(431,1148556458747240655),(432,986377388634980484),(433,1013431426018992285),(442,15503900835),(449,113260906021007),(450,115465033918169381509677135),(453,1004424226965717044),(454,8523220015354763034774),(468,1013429776952729733),(471,115457101795687044351639596),(479,1540282755446136851),(482,119861130453138),(485,1153061706232332450),(491,15436906617),(492,1540278906819895303),(493,69822218352253976670117975),(494,436900845062684704),(496,188022797295686),(497,8191075030989150511246),(501,4665489063924366846413394807013524),(514,15827855906080488570906),(520,436893148346974240),(521,1400667318371532822),(522,75566202618110426616389815),(523,1720444885033271351),(533,72241841135667322746634373),(534,138553499295900),(537,1747456585514975276),(546,14093884498192760496183),(563,1017933926738911410),(567,1585320401457225760),(572,113949781466451338357882935),(583,224307217989731),(596,9445881522749269713084),(597,140754200223897),(598,1031448573240713380),(609,1026919682362253364),(617,22817726532),(618,436900844928368672),(619,126457663250575),(620,1144052860663316666),(623,1711436586065633325),(624,1639370194458083372),(629,139103590449315),(630,9445804942310728138925),(634,633901772789696058665725083805),(635,1135037413527748780),(638,314470321470415540720478142508),(639,1648378493358686254),(646,1148544913740849359),(664,1945622115810689074),(667,1117016417612955768),(670,123709487997081),(674,563017030140674077),(681,210015244501051),(682,15053110685878018850874),(687,1878069768117198884),(689,126456656355462),(694,4612235516959112183837),(696,125359358738473),(700,9335183031809378451618),(703,549700692145365843807141281937),(709,436900846270709780),(721,140204444491991),(724,139649252049017),(728,1751936540138848260),(729,138553766936617),(730,1769950938648330244),(731,4611965270744698748960),(732,1787965337157812228),(733,68723503702036),(734,1751958533056086060),(735,1823994134176776196),(736,1842008532686258180),(737,7748447747163028619411),(738,1878069768117198868),(739,1544804499364495415),(740,68723033915421),(741,3547445),(742,2287666510258040471572),(744,139104932896956),(745,3350805),(747,1441205211233591313),(748,3350807),(749,3186971),(750,208915733127276),(751,3318043),(753,3350817),(755,262473513614020486333089488900),(756,51177306242105847302383458256748167174),(757,1697925787183579189),(758,465557787682868470582723969438175038078995),(759,126456051998774),(760,3350823),(762,14352044320389790793794),(763,14942340130748496445506),(764,1783483730447679532),(765,1819512527667970077),(766,1842030525603495980),(767,1026940575633997924),(768,1540287703248683030),(770,7674624745369370738828),(771,14027366532),(773,208923115102330),(774,68010194893611054185111712),(776,4612235510914549776416),(778,3547447),(779,15385147559110341443610),(780,756685010740740136),(783,66524480405536),(784,563017029469511709),(785,3547457),(786,8301827554674377588872),(788,216060880781411),(789,4612172460518827065376),(790,14610298737421724516418),(791,140204712976574),(792,1148541614803321039),(794,1148557008704020642),(795,207261498900500),(796,208915598884917),(798,563009333827878972),(800,140753461944496),(801,7674633757517434462344),(802,1396185707164639270),(803,1878068121400131634),(804,140204444541154),(805,127008962560166),(806,1026900988382969956),(809,8191340761509778399382),(810,1134987379439861884),(812,767548818697306956111397691398),(813,963850593599782998),(814,819735405523927094),(815,1035908187637710950),(822,15302066297),(823,83572682702980),(825,1860053722890649650),(826,1008926177124515936),(827,1117012568181407864),(828,68723503685652),(829,69822218352273219801628804),(830,1153052361860325581),(833,3121529),(834,15302156409),(837,139653278580805),(838,139653278580857),(839,125356540370998),(841,125358687567913),(842,98966516506685),(846,567044850418962585529831628948),(847,9445746397716005191887),(853,88520953921552),(859,126455917215785),(862,1071983720276615343),(864,1040449722765156487),(865,1787965339506745350),(869,8301958157414907936913),(870,1035946675980648595),(876,186923755388948),(880,139103322087600),(886,98967321780276),(891,779215654804922503),(893,129754184147025),(895,1148557009912176828),(897,129757741613093),(898,22817177619),(899,125356406153268),(900,237503035449404),(902,4612235510914549547037),(904,15436415097),(905,549710667369788644338594611334),(906,68725315641373),(907,126457864577158),(908,138553766936697),(909,14832672933),(911,76473007717336732327542916),(913,1148538315932745878),(914,68727597793300),(918,1148554809211273368),(924,32947139744644019507281964),(930,1071983720276615337),(936,1441256892508053536),(940,17114833071),(941,7047444454062500708488),(947,117661570228375),(951,77380587638366978658607266),(952,1153061709319880919),(954,15384854802590949605381),(956,1153061709319626942),(958,1720444883154198590),(959,1441205211233746973),(961,1116972980930379896),(963,9408654724793481052317),(964,1153061706299728048),(965,139102919516317),(970,981902380337037398),(977,108310016221204),(981,8191286718314249896081),(983,1842030525804879918),(988,4503242154706674700492680543191176),(993,262474118076930293647676858374),(995,1819524075560099884),(997,1144034165945630846),(1001,1540287703718486098),(1002,4686035977664687652902),(1003,1720444885033271358),(1004,188022797295638),(1005,6383316631413488566420),(1006,22818021444),(1007,114860497212376374477168672),(1008,11806195459491289669653),(1009,3383639),(1010,3383607),(1011,3416445),(1012,1878069772278186061),(1013,65287897906426778783719557),(1014,131401304367238),(1015,130857387319462),(1016,4685909891718528278550),(1017,76472675441733133644497041),(1018,1121520014354227252),(1019,1396149973036736534),(1020,1148557009912430812),(1021,1144019320726470803),(1022,22817726484),(1023,1148536666665402521),(1024,3383679),(1025,4686035998007800332343),(1026,6936791011218812985484),(1027,968371786755506323),(1028,11437553313092724973609),(1029,11437553349376742924335),(1030,56631627595863),(1031,4612235516959112167456),(1032,563009330606399517),(1033,3579091736498884837398),(1034,4686036005155297280032),(1035,38387453493361538668937248),(1036,85772108308513),(1037,7674566190327542120583),(1038,9445881510652762488994),(1039,3121461),(1040,3416405),(1041,454916894987272272),(1042,139103590695108),(1043,33551602663459632861003820),(1044,3514721),(1045,1878069772278227021),(1046,127008962617540),(1047,3449173),(1048,138003810541721),(1049,84120693014568),(1050,9335092958717722132648),(1051,1720444884831944759),(1052,1148555359436914863),(1053,3137857),(1054,2629943),(1055,7010469897823791005838),(1056,8191061518541202309262),(1057,1387138925356941332),(1058,1153060608197492924),(1059,66526963695648),(1060,262470492037476332793191841836),(1061,572025875844210726),(1062,13691822245),(1063,544965795038658580),(1064,169328482099229),(1065,175934679687200),(1066,7969700589106730533000),(1067,84116263829544),(1068,3416373),(1069,1153060608197550268),(1070,767592648161374726387134816306),(1071,45083533918237),(1072,140204443983974),(1073,139102583685172),(1074,9335169517714511872120),(1075,3514709),(1076,123156577591392),(1077,3449209),(1078,8707903660211597377704),(1079,66526292508692),(1080,123709488152729),(1081,118209647976595),(1082,1153060608801546448),(1083,1139530566855147724),(1084,77380587521269540660576461),(1085,9445746394417134698656),(1086,1396163717401862163),(1087,9445881507353825247385),(1088,9445881521098727366875),(1089,11275280487),(1090,1148555905367113890),(1091,68727665008700),(1092,169882936098876),(1093,4612235490570833002516),(1094,9445746394417134690464),(1095,65287897924442826694787205),(1096,16710549556),(1097,1396185707164614694),(1098,138549740404837),(1099,572025876314030112),(1100,68727664451613),(1101,1387154318989631508),(1102,16980582616),(1103,66526292525078),(1104,9445872513349582553256),(1105,274854729019115366590001463342),(1106,17114800344),(1107,572025877991907383),(1108,1153061709319880926),(1109,7674764365205163180177),(1110,38387896201690914952200230),(1111,1585336894333083680),(1112,1153060609606852796),(1113,1139514621721690274),(1114,125907840303268),(1115,210564866326588),(1116,120411020517526),(1117,4612235510913610252320),(1118,1387141674270367780),(1119,122113314174696520581120029),(1120,22817841172),(1121,1139536614974398628),(1122,1396149973036736550),(1123,1139514621251829917),(1124,4686022487209387999264),(1125,76774980719648480066453646),(1126,22817841234),(1127,215421516141055859897210675204),(1128,186922480082973),(1129,1126024165750956215),(1130,4686035998007800332310),(1131,1441221702901375008),(1132,3514711),(1133,631416522281496055744790970503),(1134,77380661416341023655182433),(1135,22817685575),(1136,572025878663061574),(1137,139653412798505),(1138,1270046982634954773),(1139,1148554809681158351),(1140,66497856775238581711151237),(1141,136904499953716),(1142,9408839379524223475862),(1143,7674638256168252801159),(1144,9408852906269715611798),(1145,9445746397714998100125),(1146,208915598884909),(1147,98967321616436),(1148,22818234436),(1149,15237573608719084118071),(1150,77078171589914098054824056),(1151,9482761497892474789940),(1152,1017928977191755954),(1153,77379554490087315038904480),(1154,851279847053607069),(1155,7969700589106596290695),(1156,1711554783766675516),(1157,229256563556412),(1158,139653278924926),(1159,1139540462862303355),(1160,13909993588585571033120),(1161,1148538865957093533),(1162,139103590695076),(1163,1585320401457111101),(1164,6198795139783477764136),(1165,1139536614974136489),(1166,76774980719650129333895310),(1167,1720444882952634419),(1168,13909417040410885677094),(1169,3210102794234831904775),(1170,1116971880478548009),(1171,1153061709319880894),(1172,1540300898059345990),(1173,117661570228358),(1174,1819512527466668073),(1175,1396146124611698710),(1176,572025876179771424),(1177,229256563998828),(1178,1711436586065690677),(1179,1071983720075542734),(1180,1927609364018274324),(1181,9371909852130196578344),(1182,208915733127228),(1183,633897239723808981262551138464),(1184,1720444885033402430),(1185,66524614623264),(1186,9445881505702812680354),(1187,93701196901639459355156502),(1188,1130533264211607716),(1189,9445881505701738938530),(1190,136901278269492),(1191,115461677011617815458734142),(1192,77380403053827704053039224),(1193,1117015317564457080),(1194,1139547610896007344),(1195,62870636594536924620849285),(1196,14094708658021262041135),(1197,945896811412547758550583722047),(1198,127008023109798),(1199,999920074092650643),(1200,208924121587772),(1201,25502392427),(1202,972895730905170070),(1203,25502392379),(1204,14094753694022032130095),(1205,69521425955105635693084806),(1206,140204713033950),(1207,140204712902846),(1208,1153061709319692471),(1209,1135029716073300092),(1210,1148544913673683120),(1211,139654688317566),(1212,108312969494662),(1213,1040455223477985427),(1214,114861382656092462492778540),(1215,1148555359436914878),(1216,140203236311206),(1217,968378385771675814),(1218,1148548761762906235),(1219,140204712927439),(1220,66800715437450194964250757),(1221,932341890627543180),(1222,269902968788186869195566759980),(1223,14647106643980540108804),(1224,1842008535035191302),(1225,127008761110703),(1226,1148548762098712766),(1227,136354743648297),(1228,22817759300),(1229,125356607873124),(1230,1139540462862303419),(1231,125909249695949),(1232,1720444884026613847),(1233,1153060608197230779),(1234,8522967785733452652599),(1235,4686035998007800332320),(1236,1148554809681100897),(1237,9445881514501657575622),(1238,1153061707238965410),(1239,122408425186410819356295234),(1240,115460939060763134205345854),(1241,74959046177398833338679416),(1242,9408965499558397796542),(1243,8523395679381877997718),(1244,2287666511357552099350),(1245,77379554481079015601078406),(1246,16980418723),(1247,436900846404632596),(1248,2576128491667288936085707345477676),(1249,69823657410009289765077124),(1250,1720444885033402462),(1251,52292129844532700326723719),(1252,9445881514500113580177),(1253,936844940499099788),(1254,9334935305786890158132),(1255,6493974569610130817159),(1256,66526963810336),(1257,1396172513025081391),(1258,139653412798585),(1259,125354795540508),(1261,140204444541157),(1262,15436284025),(1263,999919528296767638),(1264,1144014372185038888),(1265,131407076188294),(1266,1585320401456857105),(1267,549710363957796167558135783569),(1268,756688860172288040),(1269,1139548160517742812),(1270,9224389970231691722898),(1271,1153060609606852828),(1272,6198813159129051332648),(1273,972895731106242695),(1274,1153047412648550576),(1275,210565000568892),(1276,4686035996356855111709),(1277,139104932864215),(1278,119687567256963715040862274),(1279,208915733127221),(1280,50780529785106249844572200),(1281,126455112474664),(1282,62870636653085369849487496),(1283,125909249466541),(1284,6198813158030546354216),(1285,129757876101284),(1286,76772988214544303783600168),(1287,129757876101316),(1288,127008962543725),(1289,6678478045741919027240),(1290,1121527164602982497),(1291,10810269458237556883522),(1292,572025880273862718),(1293,9150292209824074612856),(1294,1126026915805282482),(1295,1387141674270367764),(1296,127008962633926),(1297,140754602934447),(1298,15302066217),(1299,252559716987521837668862312452),(1300,1531393202123612180),(1301,138549807513654),(1302,8301967182757513920662),(1303,1153061709118496990),(1304,8449626707038980866180),(1305,136901345738792),(1306,1153061707440578750),(1307,25300713540),(1308,8120844356),(1309,68010194893606654997430422),(1310,169328347856925),(1311,8449559153044570308740),(1312,140754602811582),(1313,14020556928097073471548),(1314,1148518522240155798),(1315,972895731106570390),(1316,126456051449897),(1317,1153051260737683601),(1318,1441185968370745361),(1319,1139536614907412668),(1320,1720444884832075831),(1321,999917878962176135),(1322,8191327264457945718919),(1323,999917878962151559),(1324,1157563659410440288),(1325,16711950552),(1326,16711950551),(1327,1652879341253935148),(1328,77379554490089514531528857),(1329,9445881507354093748381),(1330,1396185707164639254),(1331,1148554809681158241),(1332,140204712960220),(1333,1153061709051387967),(1334,262473513614020486333089488917),(1335,1130525566757953671),(1336,15385134050509878386741),(1337,968373436022988947),(1338,77380661308244735987212496),(1339,9445804952206936891567),(1340,127008962543780),(1341,1441221703773904944),(1342,2287634983410173452308),(1343,208915598770229),(1344,126457663250599),(1346,1035908187637710949),(1347,130855843766437),(1348,8302025743848535490655),(1349,1157556511243518116),(1350,98967322140813),(1351,125909249400996),(1352,127008962355364),(1353,193520556679200),(1354,9408654726442077364369),(1355,14093884489946423287870),(1356,633901773380108981306104496285),(1357,8707894651362471149736),(1358,1639370194458026028),(1359,9335174023513095176360),(1360,1040457421293019305),(1361,76473265944715673285705885),(1362,591805162288193768964094181528),(1363,119860593524888),(1364,1139532215585317016),(1365,77380587633858430155210914),(1366,7969700589106596216967),(1367,1711436586065240109),(1368,8302034750497363517593),(1369,122113314174699270299787296),(1370,8744747577974843482260),(1371,139103724937380),(1372,1139536614974202029),(1373,1540300897388216399),(1374,9445872513899338416309),(1375,1013431426018943123),(1376,14093884498193632993367),(1377,23623114769),(1378,131406002446470),(1379,1589839391965487140),(1380,8781690634856698331304),(1381,119687567288493311217205314),(1382,1648378493358686257),(1383,47832312987677),(1384,117661570228361),(1385,130857387704455),(1386,11437445230550093045801),(1387,13691822229),(1388,1139547610426417333),(1389,125358687854678),(1390,67103426665348848495566983),(1391,67103426624814251550908551),(1392,819750800968704151),(1393,76774980719648479395299361),(1394,76774980796214072717869191),(1395,227055460081734),(1396,9187491977934352736390),(1397,572025876314030128),(1398,824256599484260375),(1399,1035947775090065607),(1400,792375319181330021054232731685),(1401,186937646686237),(1402,23689863197),(1403,1396207697866973237),(1404,127008962699471),(1405,945862663279975253389777682526),(1406,208915598770235),(1407,208915598762037),(1408,1148555358832828606),(1409,1040455772025577607),(1410,138550612820022),(1411,227056332455986),(1412,123315119627687931564097602),(1413,9335083949869669654692),(1414,7305658333200229924999),(1415,140203236565190),(1416,262474119626695511910847709250),(1417,7748727289403400275859065864380498),(1418,208915598770227),(1419,77380661294713592918311065),(1420,1153061709118496958),(1421,140203236565127),(1422,140203236565158),(1423,999917878962077875),(1424,9445872497402972487837),(1425,15302066279),(1426,89618654216292),(1427,981897982156111924),(1428,1819512527802261548),(1429,981897982156128310),(1430,1135026966690889852),(1431,1035947774888738918),(1432,13909236889828251312135),(1433,123626574292476865271996437),(1434,125907236135081),(1435,981897982156013608),(1436,9445881521098122952866),(1437,8523395679932774629508),(1438,140200551743650),(1439,186932278788178),(1440,14020912673427993042980),(1441,435612606965043339685143058709363996901382),(1442,1819512527668027438),(1443,756690507694317608),(1444,139102583701558),(1445,3813849393540736296070471724484211554981560324),(1446,98966516727829),(1447,88520954478620),(1448,756693258352263196),(1449,1040457421158785193),(1450,52896740328292604724740232),(1451,102266461036706),(1452,783720904035377307),(1453,1720497661725876334),(1454,14315123785353289572356),(1455,57430433499270498303000721),(1456,15436283945),(1457,77380587633858429484122274),(1458,15503769763),(1459,3911115110478472429574),(1460,9445746397716005118112),(1461,1139534415548506272),(1462,549700692219197857197966205078),(1463,1116976830361927800),(1464,127008761045158),(1465,9150598491985956544632),(1466,631414709962848949953109344308),(1467,140204444410009),(1468,1062975419832369284),(1469,125909249663172),(1470,572010484828921878),(1471,1139548160047980764),(1472,563016477566214180),(1473,1013430327178879126),(1474,14832672900),(1475,9297920205609078169724),(1476,1031448572703572100),(1477,125909249327236),(1478,14093884496541143916583),(1479,445709195115306919975552450692),(1480,69823804974949733726748806),(1481,7932910683750807928884),(1482,127008761176239),(1483,8523413677835724071074),(1484,9335183031808640229538),(1485,16711491638),(1486,633901772974213054942042914868),(1487,9187455948036211376296),(1488,9445854480256220954792),(1489,71946493676245762537683182017566621702),(1490,8523413693229625057414),(1491,45083668160541),(1492,136901278638132),(1493,1013429776953016372),(1494,923334141617086609),(1495,127008961830981),(1496,123709085491332),(1497,2150175607069896720337866682720260),(1498,8412652154647756406929),(1499,8043721781721263382580),(1501,77380439947316950446899353),(1502,117661570228367),(1503,139654688219262),(1504,13691822215),(1505,72241841135667322746634374),(1506,127008962560039),(1508,126037158072189611890327607),(1509,1076487319165960318),(1513,1153051260939264175),(1514,77379960349987631531458728),(1516,8707894651362471190696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2639506,get4 s2639506 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2639506 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41e13584c710ad 0x2dc051824f03b1 0x1bf41958019166a 0x72c15788868303) (w 0x1c9c4ef8181017a 0x131c043808b00e6 0x152c1da87070112 0x103409c81370432)) (q (w 0xec3a380d70716 0x1d541ce814b0216 0x10a41ae84090e92 0x33c21686c706de) (w 0x18c15781ca810f 0x2dd40c08887017a 0x9d413780c50a56 0x6742a186890c2a))) (q (q (w 0xb7c393851b031a 0x5545178b1d1636 0x1c1c0448b01098e 0x1d541c583b5032a) (w 0x1b1c0838741081a 0x10a41ae840b0812 0x1d5c067842d06de 0x2c6c4954089810e)) (q (w 0x654383808b961e 0xd7404387570112 0x21e067836f0852 0x1a54044c54b110d) (w 0x74c20e81078eae 0x1bf426387271756 0x65406787550716 0x35c4ef4087810e)))) (q (q (q (w 0x11ec23f8546819f 0x60604387530e92 0x1b1c41989a90d6d 0xe2c04387530302) (w 0x253422288908433 0x33a127c64f1002 0x93c3a380cf87ea 0x1d1a127c6c708ea)) (q (w 0x93c0a280cf0076 0xe7410c87570d8e 0x21c3a981810716 0xdbc0c084690852) (w 0x21c3a9894d0aca 0x21e1ae84288077 0x6062be85130af5 0x86622d8461164d))) (q (q (w 0x25b2127c079164d 0xf1a1c5c50708be 0x256c2c343b5863a 0x25343838752885f) (w 0x14c40d447f8aca 0x15ee0a689e68a37 0x173e21f839f08d9 0x121a02dc05b12ad)) (q (w 0xf1a34ac48b0076 0x1134593495796ce 0x2d6409b495b888e 0x39403986f70336) (w 0x86c45440e5829a 0x66e2ab85951556 0x23422ebc2e70bad 0x195c2e580b11136))))) (q (q (q (q (w 0x246a44dc6511042 0xddc19548a98922 0xa4436e402b8056 0x83248dc73d06ef) (w 0x1c32106c29f03d6 0xe444da470d828a 0x9ec2e143919256 0x1af410d827c84f7)) (q (w 0x2b14259421b834e 0x26d61e1800f0922 0x124420a82651715 0x27661e185350012) (w 0x276413c89b50961 0x38449549b58922 0x12cc258827d0726 0x26d429f82a7001e))) (q (q (w 0xba070c491048a 0xaa4070827b04ce 0x9a2070c491136a 0x61424e81f9005e) (w 0x7641338a8e84f7 0x54122809d0436 0x9a204ec49101c2 0x99e0c2849d03f2)) (q (w 0x99c0ec80dd0435 0x124400a80e1013a 0xf14480409d848a 0x139c1ae826903b2) (w 0x62424e892b005e 0x2e1424d40dd800e 0x22cc27185790302 0x12cc258804d0436)))) (q (q (q (w 0x124455c82450356 0x384136865a81c3 0x2ada070c27f013a 0x2b04434418182ca) (w 0x9fc2a1867f1002 0xa0436782810db6 0x1cfc26387ce84cf 0x1c82133c27f04ce)) (q (w 0x24ac25941818302 0x22cc0d386bd0a22 0x1c0c4802f04d2 0x2c14122849101c2) (w 0x38613582670302 0x59c0d580dd0629 0x124425884af0d7a 0x140406ec09d048a))) (q (q (w 0x914248827a84cf 0x144c28a848284db 0x10241ab832b0936 0xa9c29f83c5081e) (w 0xa0413e83fd01c2 0x6ac259804d0506 0x13e404e82450922 0x131c3c1427b81ba)) (q (w 0x19ec154c6190506 0x99c0ec809d04f6 0x1024241427b84da 0x145429f800d081e) (w 0xff415185030a26 0xa0c193826901c2 0x62424f849d005e 0x764133827b0502)))))) (q (q (q (q (q (w 0x37427c82450922 0x1d9c25940e184da 0x3840d385110436 0x38606e82450922) (w 0x1c7450c8aed113d 0x2d940c0832f0506 0x3840b38b250e16 0x129424980dd09f2)) (q (w 0xd0458140dd848a 0xc9c281800c81c3 0x1a0c2ee41678626 0x62415441818a86) (w 0x7642338167093e 0x12bc5b281a704da 0x27412284b31542 0x59e24880dd01c2))) (q (q (w 0xc9c006846702b9 0x9b418a8189093e 0x1244070809d048a 0x6dc06e81670676) (w 0x144367409d8922 0x576028872e81bb 0x19e20b3c1851615 0x1bc20d3c5c90162)) (q (w 0x1e5a0dbc7cd0b92 0x171c1f0421b80a2 0x9b61dd861684cf 0x91613e8245052d) (w 0x1a0413dc7e713fd 0x8041b48848852f 0x259c18483050ade 0x1c6c55b42a983be)))) (q (q (q (w 0x2c921fec4e3141e 0x62207c4c10976 0xcec43844af8786 0xea65c183a88a23) (w 0x14fe566880b14bd 0xb0418181e10ad1 0x82610489c483c3 0x15a617382c315d5)) (q (w 0x4ea209c41304e9 0x116c06745798202 0x171e0aa88e8819f 0x1dba27ac42709e9) (w 0xb1c0d345c9937a 0x185e2668826834f 0xfaa2bfc14d0afd 0x2cc0b843eb948e))) (q (q (w 0xaae0a382aa82e3 0xaa232cc15f0cb1 0x12ec3de42a992c6 0x1ef425b87b28cb7) (w 0x133c5e487648cf3 0x1e8c1ac44d189a2 0x136c38143598a86 0x1f9c18d8a7f0abe)) (q (w 0x46c323467b857a 0x227c34082df018a 0xee42a1854b1432 0x133c1888b108237) (w 0x1a042a5811b1056 0xf5422188011342 0xee42a1867f0fc6 0x3418a8b0e8623))))) (q (q (q (q (w 0x133e3e580170026 0x1484258820b1591 0x16942ae88808d07 0x1c0e25e87bc8d7b) (w 0x74a38dc90b0d01 0x82c25841d388ae 0x17fa3b3c533110a 0xe9c1d684cf0982)) (q (w 0x160428086bd03de 0x16520e7c1cf0b4a 0x157422481c70ac6 0xcac003800d004e) (w 0x5f429383a7075a 0xf5c11884e7166a 0x73e2d281cf0e22 0x1bba1cdc3a70735))) (q (q (w 0x103c59e44498976 0x103c4a281cf0b02 0x73c22b85a50b02 0x2c1c5888646839f) (w 0x2d4c0bf8b88881f 0x13e408d44cf8922 0x46e5508745065e 0xd445b3899110dd)) (q (w 0xe14220811b09a2 0x14ac1dc8b131056 0x1a040af823f0a5a 0x150c33f88010fc6) (w 0x68c01a80511456 0x1b7a11fc007099e 0x1b72296c76d050a 0xcbc27c82850622)))) (q (q (q (w 0x12940288aa10e8a 0x11042fb43118926 0x20040b08abb1626 0x20ac2b1c6470fc6) (w 0x152c2a186810cfe 0xc44131876b0eca 0xee4028852d047e 0x8fe0d18493094a)) (q (w 0x19fc41584d10ac5 0xee42a585430d02 0x21ba188c263094a 0x17c459980010616) (w 0x1a0413582630476 0x1f8c55d86890c2a 0xc2e1dc85430cfe 0x1544296c3b506a1))) (q (q (w 0x2aec185848f14e2 0x1a0433f88210fc6 0x124c01a83b90a86 0x1f141358263036a) (w 0x124c252831100a2 0x8ec00384cf0346 0x8fe0e7823f04d6 0xaf4188c67b1215)) (q (w 0x158e2a186810aa3 0x73c028823f0fa2 0x1d041218956847f 0x17dc20781610236) (w 0x20045898abb0882 0x19fc410882b0fc6 0x1d0c2a585430d02 0x8fc3a787570eaa))))))) (q (q (q (q (q (q (w 0xee402881a3099e 0xd400384a5039e 0x504572411b8926 0x14fc25a81fd060e) (w 0x78427c84cd0c2e 0x9ac25282e714a2 0x110420782410a96 0x2c4c1c2882b086a)) (q (w 0x98c25283b90a96 0x1a043f3862304d6 0x185433f88010fc6 0x1cf211fc5430d12) (w 0x14411f8243898e 0x8fe08d8493039e 0x90429f8ae3060d 0x7844498435099a))) (q (q (w 0x6a4173841714a2 0x8fc0c6804b008e 0x185431184a5039e 0x152c34087e70d12) (w 0x19fc3f18801070a 0x90c13583b90a86 0x2d9a025c0510236 0x274393423f8e6e)) (q (w 0x90a207c4c70e52 0xd66207805106b2 0x110412a896106a1 0x19c4247842f0c8e) (w 0x103c1ac815f1322 0x1f8c40083850096 0x1a0433f87e71056 0x12941dc854b0a86)))) (q (q (q (w 0x46c1218493006a 0x73c08d85a900a2 0x9fc14b87068097 0xa2c369411b859a) (w 0x46c347830b0e0e 0x13043d6877706a2 0x20ac2638035094a 0x11041c2854b0d02)) (q (w 0x19fc40087e31626 0x14438c83b90a86 0x73c34682cd0346 0x11044ab404b8096) (w 0xee444f83d50132 0x208446f84c10f5a 0x1f8c40083850d02 0x73c34685430cfe))) (q (q (w 0x2661dc80510e32 0x19a42ee8aaf09c1 0x10ca08dc54b1322 0x177444385b103ce) (w 0x1f9c2a580af0152 0x10ba054c5430d02 0x2be33883510882 0x150c340809901c5)) (q (w 0xf644cd868e8133 0x19fc3f184c10132 0x2661dc82cd0a86 0x1b24263829710ad) (w 0x12c1e88ba50a86 0x24d2071c0990922 0x1b8c5b681db09c2 0x17d444c89930cc6))))) (q (q (q (q (w 0x1cdc207872902a6 0x20ac07186c50df2 0x124c2a583850882 0x1a043f380990922) (w 0x227c06284c71002 0x1f8c1dc83d5086a 0x1db2071c5430cfe 0xf64071873f174a)) (q (w 0xee41e884c7066a 0x264248804b039e 0x150c33f87e30006 0x1d5c33d83c68007) (w 0x68e1c1864a81c7 0x1b7c39f828b01c5 0x150c34088210772 0x38e26381cf0132))) (q (q (w 0x405a801f078d 0x2a408d85f10ba6 0xa2c268810f015e 0x2084344861502be) (w 0x1f8c1c284c70fce 0x20ac1dc867f1002 0x9ac2a186810a96 0x133a000c493094a)) (q (w 0x21f436385c10036 0x1b5c17380af052e 0x18540af84a50002 0x20043f183850d12) (w 0x152c41583b90cfe 0xf1a000c5430d02 0x105c43e8441047e 0x1a2430a800105ce)))) (q (q (q (w 0x1f8c1c284c71042 0x1a041dc867f1002 0x215c36440018a86 0x43c08d840f174a) (w 0x124424983d10002 0x20ac26387e702be 0x38c2a186810a96 0x604c80030096)) (q (w 0x28da001cb09015d 0x131c1858003063a 0xf445d2876b07b2 0x1f14400804b0922) (w 0x150c33f87e31576 0x1d5425287d10772 0x73c04c82430516 0x1b7402880010f0a))) (q (q (w 0x1b52000c0510002 0xf6418581950516 0x1dec00184c70e22 0x1edc2a586811056) (w 0x19fc3f18801070a 0x14432d83b90a86 0x73c25d800113aa 0x9fc14b81948007)) (q (w 0x150c38880030bde 0x73c4ea80510cb6 0x15342b540018002 0x12e028878e8007) (w 0x188c2a581e112f9 0x26635087e70d4e 0x8ec0f28b2907b9 0x7c46785bf057a)))))) (q (q (q (q (q (w 0x3240638821078e 0x11c44df88130ca2 0x7c401940a98772 0xdbc1b682a10252) (w 0x2d620e8a60815f 0x1a0a071c44f14a5 0x12440c4817f0c0e 0x293208dca0f1416)) (q (w 0x240c43d41cf8286 0x1443c8423f88a2 0xc2e0a5865284ab 0x8a45da435988ba) (w 0xd4c05783270102 0x1a40bd8033000e 0x139c290417b83b2 0xe3c38c8b570707))) (q (q (w 0x4f40bd8b2d0732 0xa443e6828b0616 0x1c840ec80ff170e 0x14820bdc1390202) (w 0x1ac05782a106f2 0x874107807f165a 0xc2c09e817b039a 0x4e407f8b870516)) (q (w 0x196c325871880d7 0x2b7402387cd00ff 0x4f4148806b0caa 0x4e407f81010616) (w 0x71c0b6884e80d7 0x2945c3872116ae 0x1dac080813d008e 0x3fc05e8655050a)))) (q (q (q (w 0x1ac05f87550272 0x1ac48d87cc80d7 0xdbc245406b836a 0x29642a340af890e) (w 0x5ee36e83f708d2 0x29420e6c4bf0f79 0x22a107c4b109f2 0x107420c421d91ce)) (q (w 0x188c57843858206 0x60c4c4438f8c2a 0x40408181d9165a 0x201408f81290caa) (w 0x1aa0c1c721120a 0xfe2097c12f0262 0x83453d813912e6 0x1c841b78097043e))) (q (q (w 0xabc090854101f6 0x17a21ccc151023e 0x77401c8a27096e 0xc0c3fb88c503fe) (w 0x101c03580ab05be 0x22f400e8399165a 0x47c09082af143e 0x188c30a85cb025e)) (q (w 0x8ec2a181b50d12 0x1e140c18755052a 0x1cc03c807702a2 0x90a097c26b0a82) (w 0x4be234812f00be 0x60e0bd80010f99 0x60c3d383db0f99 0x7fe3e687d10486))))) (q (q (q (q (w 0x1f3425e82850e79 0x7fe0ff87bd0dba 0x19fc3de84a715cd 0xb9c2a189a51242) (w 0x1f4421e81ff0ed6 0x7fe0c187a70f9a 0x43e052810f0f99 0x2421ccc34710dd)) (q (w 0x17c09782a106de 0x51c59686bb00ce 0xd64035830908ca 0x5e416f81db03ba) (w 0x1d5411d81b51686 0x1e142d885e50296 0x2ca457b898080d7 0x1f1424981750cf2))) (q (q (w 0x95c035412f8476 0x2f143de406b8eaa 0x2d1459489d3118a 0x1ecc03588bd0572) (w 0xe6405985bf025e 0x1f641df832f018a 0x7fc3c287c507aa 0x188c1dc8b31021e)) (q (w 0x1bcc33f87e30c2a 0x150c34485cb147a 0x8ec0c187a70f9a 0x28ac36e828b0eaa) (w 0x29c44e9816080d7 0x15542fc83c70646 0xae42dc85bf06a2 0x2ac05989910562)))) (q (q (q (w 0x1e143e28843117a 0x14b2087c8210476 0x20843c287c50b82 0x2cc4035843b086e) (w 0xa2c3aa85430d02 0x1e9c3e68a2b0dba 0x21ba097c3b90306 0x17b20b0c0b30042)) (q (w 0x4fc44f84a7076a 0x58409783b9018e 0x1ac21d8437021e 0x18542e588210fc6) (w 0x1a24340867f1662 0x28ac14587550a86 0x1e9c1dc87850f8a 0x160436e87cd0306))) (q (q (w 0x1f3412181b503fe 0x60c53387a680d7 0x73439e85b300d6 0xa2436e410f8e7a) (w 0x5863b5806b025f 0x202449480f7152d 0x1f943f1880115aa 0x24a207bc2e70ce2)) (q (w 0x6fc309834b11b2 0x2d14496818f1012 0x16fc12c82b10572 0x180c2f980ab0166) (w 0x8ec0c8899101ee 0x1f820c7c43d0772 0x3dc30d818f0372 0x8ec0c8899105ce)))))))) (q (q (q (q (q (q (q (w 0x1e143e2843d0772 0x3de3aa81830f4e 0x31c25f829b0791 0x8ec0c880f70fe2) (w 0xee43c287c50eaa 0x43c3e8843d0e7a 0x22540b081830f4e 0x1ac14786dc818f)) (q (w 0x14044e440c7818e 0x168428088dc81ef 0x157422e8594821f 0x1ac1bb80c682c3) (w 0x364068865480d7 0x60e14787cc818f 0xf241dd83bd16cd 0xf0c478418f879e))) (q (q (w 0x90a068c3f301a2 0x3320c1c1830516 0xef41a882eb0bb2 0x13da0c8c52f0776) (w 0x29420dcc1fb06fa 0x6fe3ab84f90a96 0x8b20e6c7f50d8d 0x23944df41fb8466)) (q (w 0x13f42ef83bb04da 0x194415a82c10f8e 0x184438688c9102a 0x23da0ffc54b08e2) (w 0x176c07e422d9752 0x10141e486630136 0xd944c6819109c2 0x259c47a85670b9e)))) (q (q (q (w 0x20843f388290432 0x1a9c35086a50c2a 0x1c341448741082e 0x7343a487430e9e) (w 0x1d5c2a5843507a2 0x8b4363894d08c6 0x1a9c31185d68137 0x26a40df8a1481fb)) (q (w 0x18cc40084bf0e9a 0x1d245d48727078e 0xedc475894d039a 0x21520c8c09b07d2) (w 0x127c51f8025005a 0x23fc47581910636 0xfa429c85471122 0x26c5d4894d0aca))) (q (q (w 0xd4c04340258d8e 0x1b1c06b8024810f 0x5141618410804b 0x2b4402182168137) (w 0x3f607e84448087 0x1d24452810d0ead 0x943a3894d039a 0xb9c3bf40259122)) (q (w 0xfd410e86b68323 0xe740f741bf804a 0x194421a8b3d08da 0x20844d48501021e) (w 0x1d2c25f88cd0e9a 0x1d1c1dc86fd037e 0x7343a4802507ea 0x43444841bf8b42))))) (q (q (q (q (w 0x1d1c0e68749129a 0x20ca012c02507ea 0x15040128757037e 0x1fa43288a92804b) (w 0x1f9c47a87c6837f 0x199c2a586a10132 0x9601286c68133 0x73601286ed0ea5)) (q (w 0x103a10bc0650c09 0x1134558421984d6 0x6d410c421d8676 0x1d4c26180250ea6) (w 0x1b1c42b81b5004a 0x2c74383421984d6 0x1faa116c0250ea6 0x51c4f24243817a))) (q (q (w 0x940ca875284af 0xaa423a42198432 0xda42b3426d8586 0x514467429b88da) (w 0xb942de42b5913e 0x1abc11a851e8583 0x16040e68ac30b5e 0x159434388290e92)) (q (w 0x1f9c01285dd09b6 0x1d4c2a184f90d02 0x943a98a19004a 0xc6c25d89cc85d7) (w 0x943a988cd078e 0xd9445143238eaa 0x1d0c3a7808d0976 0x161410380250ea6)))) (q (q (q (w 0xc8c297852904de 0x1a0441086890c2a 0x1df434388290b9e 0x1d242a1867f1002) (w 0x943a982190e82 0x1d0417382eb0eaa 0xeac5db408d8432 0x254033824e85d7)) (q (w 0x52c11a805f012e 0xb645cb424f85d6 0x12442808b3508ca 0x1c1c0ca831b0116) (w 0x1a0441083b9078e 0x1d5c0e686fd0a86 0x943a983d1011a 0xe741c181d885d7))) (q (q (w 0x118c06b823511da 0x20a435786e508da 0x1a1c0a08147028a 0x14040ce854313a2) (w 0x1bf43838195045a 0x73401287530e92 0xbac3a3808d0eae 0x244423f41958d8e)) (q (w 0x1d242a1808d0eae 0xfba116c0250ea6 0x10d41ca8075095e 0xbac3a38b93032a) (w 0x100415b40758d8e 0x25c0338075164e 0x55411a80eb00b6 0xe041d286af00be)))))) (q (q (q (q (q (w 0x1d543ef8475073a 0x20843f38829045a 0x1b942a186810d0e 0x7343a487430e9e) (w 0xbac3638195011a 0x9b202dc0250ea6 0x20a400184750702 0x1a1c16186230fce)) (q (w 0x150c3aa86890d02 0x1d4c0ca8743045a 0x16e3a4805b004a 0x244c59e803b1409) (w 0x93c06b83c106b2 0x1abc372805f046a 0x16c0a08147028a 0x1d5c17587470d8e))) (q (q (w 0x1bf43a481cd011a 0x113c1f986948077 0x943a980010e8e 0xec0a9803b0b4a) (w 0x1d60a9803a80b7 0x943a9805b020d 0x16ac1f98b9c811b 0x3ea075c03b10c6)) (q (w 0x3fc08a801900ba 0x295406b824f0e26 0x108c4ad841d164e 0x3ac3aa808d0076) (w 0x35c4a783848033 0x11442428bab0782 0xec2a1867f1002 0x1d4c10c874105ce)))) (q (q (q (w 0x6402d8757004a 0x660758755011a 0x6402dc0010e8d 0x1d401287530076) (w 0x1d4c1f9805a8033 0x732012c03b004a 0x211200cc0250032 0x1f742c24025906a)) (q (w 0x6600c86c68077 0x2cec14a805d111d 0xe5426b405b81ae 0x2362d5887480eb) (w 0xe9c2cb820d0a45 0x10843ca84530a0e 0x2dfc27188b10836 0x2da2075c5570e16))) (q (q (w 0xc0412d410788a6 0x456058823b0576 0x65620d84210f29 0x21e20e6c491140d) (w 0x17c14a42198b56 0xe1c4c6422d81f6 0x22f2127c7d70b0a 0x23f215bc5cb071e)) (q (w 0x1ac3cc42eb88be 0xc8e28b8bd88603 0x277a1a5c50105b5 0xb1c444436988b2) (w 0xde61bc84f686ef 0x4121bec0010dd1 0x60c36e4105849a 0xe0e028878c8307))))) (q (q (q (q (w 0x29743af83a50b15 0x25c4e186b1086a 0xa4c07880f301d2 0x126c18d832b06da) (w 0x2a340c581e903ea 0x1244052802f005a 0x207c12f402f8e02 0x157c35040e9926a)) (q (w 0x1db424e8ac102da 0x13e415e85a10a26 0x151c248875f013e 0x16b43b580190eba) (w 0x94c44840f18a8e 0x27c3af40f181e2 0x3ce24885ad0a26 0x7a62488547093a))) (q (q (w 0x61c54d80f30a8d 0x7a40c484911736 0x6a44bd865c81e7 0x27c56484b10ebe) (w 0x3cc5cd80f10922 0x1b9c0938b3a8353 0x94c0d3802f10da 0xac19583731122)) (q (w 0x3cc0d485130936 0x1c04248876b01e2 0xbe44e8b9b0a8e 0x22a45cc83fd13dd) (w 0x169c5a487011742 0x3ce1fe88a081e3 0x1492078cad901e1 0xc45d8404f809e)))) (q (q (q (w 0x1d7c1fb86c88353 0x1f9c31c41e9805e 0x27c27c8ac10d42 0x152c0f480190922) (w 0x3c43b589db0eda 0x7d61fa86c881e3 0x3c601780f10eba 0xfea0fac1f5005d)) (q (w 0x7a4234802f051e 0x2b02017c1f501e2 0x13e414486df13ee 0xaf42488649013e) (w 0x72a078c09d0032 0x127443681f300c2 0x116c55340618922 0x18427384e50af6))) (q (q (w 0x38415586a9029a 0x140c36286bf0d9e 0x2940d381690646 0x3c400c82bd0b76) (w 0x124404f8287013a 0x2cea030c289025e 0x1a8456086cf16b6 0x6436f82bd0abe)) (q (w 0xc40b68165013a 0x144c24d8491093a 0x4bc03082890a8e 0x124404f84f90c92) (w 0x27e563847080c3 0x3c62d3828701e5 0x32030c02f00c2 0x62c272824b08ce))))))) (q (q (q (q (q (q (w 0x3a2097ca9b03b2 0xc9c00640e98a96 0x5ee0bd87a683d3 0x24d20f9c2890da1) (w 0xe5451041f5903e 0xc8e20e8579001a 0x10c41c2c5610829 0x11f423b8323042a)) (q (w 0x3a2191c09d0922 0x6415e86f5169a 0xe3e0a782a081d3 0x6407488110ad9) (w 0xe3c10a84150a92 0xfdc1f882ef0646 0x2a3401681d903e6 0x136c273816502da))) (q (q (w 0x283c53c8a3116f6 0x12444c98649013a 0x2f52016c0f102f6 0x24fa074c49d0352) (w 0xfc423d84810a2a 0x9e41c241658b5a 0x8541cb84b3001a 0xa84244893f1376)) (q (w 0x6a6003809d0922 0x203a10ac14f0429 0x7a42818525043e 0x27400c85490ac2) (w 0xd74574864a85df 0x287415683c504f2 0x6a40a0821505de 0x2b5c26d802b01e2)))) (q (q (q (w 0xcac00380090496 0x764050816509ca 0x2742d680e909ce 0x12441f883751326) (w 0x15842048a1c82cb 0x234c151811e8353 0x11f40d483c50862 0x92c00480a102ca)) (q (w 0x13940ec8ad70656 0xac1ba80e909ce 0x264c04e83f10b5a 0x1e32004c0f10922) (w 0x20bc1fa83c70772 0xaf449e86970da2 0xb418d80090f52 0x1244324809d0032))) (q (q (w 0x7ca004c0f102f6 0x184017800914b6 0x1212004c02f050e 0xb622880e70752) (w 0xbe211841d0019 0x296a030c2bd0b75 0x2451240e987ee 0x3c614382890d8a)) (q (w 0x1b2414884c50e51 0x2600480f10ec2 0x3c625a81c30c81 0x620b2c4c50d89) (w 0x2f2c16d41f38506 0xf1c18d868b105a 0x92e11d8276842b 0x9da0ccc199023d))))) (q (q (q (q (w 0xee41e4863b0b96 0x8ec3cd805100d6 0x9de00489770032 0x27f213cc32b1461) (w 0x1f8c33983e10a9a 0x1ac1dc826b04c6 0x18cc10a42ad80a2 0xd941ab8acb055a)) (q (w 0x13144c884a5091e 0x9dc11d89230d86 0x25dc00c826b04c6 0x1e6c1dc8bbf0e7e) (w 0x9e210ac0090f92 0xb6c10a8bc3000e 0x1cfc26287b50922 0x244bb826b177e))) (q (q (w 0x85407487a8842b 0x5b454542158dbe 0xfd42a382bd04b2 0x2411d82150dbe) (w 0x13143da82db0922 0xaf418d890884ef 0xfd42a38513141e 0x1ed410a82db0dbe)) (q (w 0x1a6c3048867098a 0x3ca10ac2770b96 0x8543e8890d0b4e 0x2efc39f40f3836a) (w 0xa3c00c40f381e6 0x62079c0f3042b 0xc1364277851a 0x3ce07986de84db)))) (q (q (q (w 0x3ec1218053062d 0xb6e16f810e855b 0x1902035c05100d5 0x11941798aa716ae) (w 0x26a4087829108ba 0x129443085a10a02 0x173400e898e85df 0x9ac13185b71372)) (q (w 0x83a179c2bd0476 0x1f54348818d1002 0x16fa107c54b127a 0x5d459480c9003a) (w 0x9cc09f825904b6 0x98c30a85cb118a 0x1b3a00ec23b04d6 0x10d4133413f8522))) (q (q (w 0x12cc5b8832f15ca 0x25a40bb427384d6 0x29c4298861d0d42 0xee411d826b04c6) (w 0x5de173854b057a 0x125c24a81f51179 0x5de15e854b02ee 0x1b4c0fac491041d)) (q (w 0xaf40e980f302ee 0x6d425282910dae 0xa3400c823b02d2 0x1b4209fc13f0012) (w 0x37209fc13f0522 0x4fe09f817b0522 0x3ca0bbc6c31595 0x2415e880305de)))))) (q (q (q (q (q (w 0xbbe01c865883a7 0x172c532864504ba 0x97611d82e70c2a 0x20845be81d70ff9) (w 0x111440186a1057a 0x75e1dc826b04c6 0x1b3c14681d30031 0x4fc14880dd0dba)) (q (w 0x74e12e86a6827f 0x6744ae878b154d 0x169c54c8b2109d2 0x4fa191c13f02d2) (w 0xbbc532437594ba 0x212c49e869b0c2a 0x9ba1c2c2bd05ce 0x9be11d827105de))) (q (q (w 0x16ec34d82ef8c2a 0xf441468019057a 0x2cfa1c7c009027e 0x18ec1e3831b141e) (w 0x15ac26d852905de 0xaf42dd838f14fe 0x4fc1e8828d0032 0xe1407982db0012)) (q (w 0xaf42dd83750da2 0xa3400c813f07a2 0x6344db42db8012 0xdd65328645018a) (w 0xeac4148ac30d51 0x70c32289550c26 0x244ae8503031a 0x27ec368828d0032)))) (q (q (q (w 0xe3e09f82db0dba 0x29f2191caa90645 0xc8c35f8819169a 0x6411d82e7071e) (w 0x27ec3688009051a 0xa3609f82db0dba 0xf7c22c80f1154d 0x3cc28089a90716)) (q (w 0x1b442d3889d051a 0x4fc16d86dd13f6 0x10d40e9858881e3 0xa44078413f9386) (w 0x13c23d893e81e3 0x151c248800904d6 0x242c5d7856e809f 0x23ba0e9c61d0fce))) (q (q (w 0xecc2818bc30086 0x8940a086a9009e 0x74c1818305043e 0x16b407886c504d6) (w 0x3cc00482e714ba 0x27b2021c4910c92 0x4dc09a844b054e 0x91c0508ae1008e)) (q (w 0x2f0c0ec800f04e6 0x1afc0a7804f0a0a 0x152c0e680430586 0x192436780f30526) (w 0x9ac24885ad14ba 0x1b4407881690012 0x3c408b40438dba 0x3c40b240438086))))) (q (q (q (q (w 0x10c4fd80dc809f 0xb9c07940438da2 0x240c5dd40dd8012 0x29ac06e411787ee) (w 0x2b7456f864a83a7 0x3742d081d284e7 0x1cc41a5857081bb 0x1c220e9c0f10b02)) (q (w 0xa3c00c828d856e 0x3c439880dd0086 0x74e0e980f30012 0x74c153c2bd0429) (w 0xfd41c141d38086 0x10c0e9817b113a 0xa3615e828c83a7 0x185c45184030539))) (q (q (w 0x3a40e9429d870e 0x35c4b240438086 0xade006871e83a7 0x3de07985a101ed) (w 0x75a16dc1ef1679 0x2417380430a8a 0x124432480f30a96 0xc8e367804f0da6)) (q (w 0x3da1c7c1510a35 0x5a40218009021a 0xe5e173828c81ef 0x9e21ccc32b14f1) (w 0x9e624880f1030a 0x9e41d4c28f0315 0xea213cc0f10732 0x1634139439981e2)))) (q (q (q (w 0xf1450e84d90b1e 0xe640e8818504a2 0x10c50a800904d6 0x29e2007c357001e) (w 0x2f0c13c800f095a 0x1594078800904d6 0x10c50a84910646 0x124450a842b001f)) (q (w 0x10c078800904d6 0xc8c15382aa83a3 0x3dc0e887330d6a 0x2a207bc04301e2) (w 0x98c4d484350136 0x51c11287ad04d6 0x3c439980fd01e6 0x26e1ce80430012))) (q (q (w 0x3ca07ec45d1351 0xec42ff80fd021a 0x2404d86b50756 0x3a04dc0f70086) (w 0x1454507849d0062 0x26c0218a150922 0xa3c191400f81ee 0x19241cb80f28137)) (q (w 0x124404d80190012 0x3c4007872f0f1e 0x3c2498692801f 0xb6a04dc0f10e5e) (w 0x10d41dc8823073a 0x16844d4810f0a02 0x26c007804302d2 0x3c40180f2801f))))))))) (q (q (q (q (q (q (q (q (w 0xaf404d80430012 0x13a007c323042a 0x14ec107404f851e 0xd5409880b7100e) (w 0x19c4e1838f0126 0x35c59b82430762 0x1b8c4ae83f5019e 0xa340c686c50d5a)) (q (w 0x8ec00781691096 0xc140a381410efe 0xaf40218303043e 0x3c406e804f0032) (w 0x2e7c452409b8012 0x3c078800904d6 0xd94103829c81ef 0x2cdc3eb858502ea))) (q (q (w 0x2574067880110b2 0x1cdc362861b0c3a 0x212c146809b031a 0xaf407b80f30a96) (w 0x129402780190476 0x24078826b04c6 0x1cca027c0dd001e 0x8ec15e828d03ea)) (q (w 0x24078828f0032 0x17da04dc04f01ba 0xc6c04c85cf1332 0x20844148365105a) (w 0x119c35086a5154e 0x14140ec8585048e 0x2be400c8a0709f2 0x1b4c1468491142a)))) (q (q (q (w 0x152c04d86d70d8a 0x3c40b4826b04c6 0x37400780430012 0xfd43694099809e) (w 0x264079834b114a 0x1eca007c00f009e 0x3c5bb89db0096 0x91c0d48aa6809f)) (q (w 0x22cc5b181d90dfe 0x166c28782931572 0x124450a88e70aae 0x9ac02786d30dba) (w 0x5a402180f10012 0x2af436e404f801e 0x9ac1498491001e 0x2a9204cc0f10012))) (q (q (w 0x5a404c85590ab6 0xa4c55c8043142a 0x1b74078800904d6 0x4b204cc491001e) (w 0x13bc4618a0f04ca 0x2413582930132 0x124400786dd01e2 0x3c36986dd0b4e)) (q (w 0x12e1fa804a8133 0x1443c7833b03a5 0x140c50a87b30096 0x26e04c8043001e) (w 0x1ecc04c804b1139 0xa3c54f404b801e 0x21dc2778a0f06e6 0x26400780f10602))))) (q (q (q (q (w 0x4fa06ec04b0136 0xc9c24e80c702da 0x5a444e882d0a26 0x3cc00482e7001e) (w 0x285427c8491009e 0xfd42a383d10086 0x13e04c828f0032 0xa3c02782b71659)) (q (w 0x26c025849101ba 0x13e04c800f01e2 0xc0419584e3141d 0x3c41358b91000e) (w 0xd5c1ae8009001e 0x260258491009e 0x127404dc84d141d 0x241fa85470a26))) (q (q (w 0xd5c0258491142a 0x260218099009e 0x2400780f11129 0x12e2cd819a8087) (w 0x22021c89d0085 0xfd4180815d098a 0x594078800f0086 0x4ea004c00901e2)) (q (w 0x1e1a007c07705f6 0x10e007811f00ca 0xbe0178abf0629 0x1ba2027cb470e79) (w 0xc744e040998586 0x122c0ab8430818f 0x3761ae83530906 0x37e1e180df07d1)))) (q (q (q (w 0x3c611d82e70b99 0x2d2079c2e10581 0xe9c59b40b58896 0x115c43f811701ef) (w 0x3f61fb80b502ae 0x10d408b80f71775 0x3f439f854b04ce 0x1440bd83f7016a)) (q (w 0x2439a833308d2 0xa2439440b582ae 0x2d62d680b501ef 0x6442f823b01ed) (w 0xee405a828f0dc6 0x43e23784fc81fb 0x1eaa08bc4650661 0x4ac59b412d88ca))) (q (q (w 0x1c4457c82cc827f 0xe00182a882cb 0x5d639a80090e75 0x5ee2b2804f1261) (w 0x8620d4c5430e75 0x29dc2c941d1875a 0x274c2fc41f58a12 0x86625586c4841f)) (q (w 0x62128c4631359 0x168410c42679466 0xe3c36686188433 0x1ab412183b100ce) (w 0x5040a281470dc6 0x9ce06b83f50012 0x9cc44b828913c1 0x86439f82bd0d8a)))))) (q (q (q (q (q (w 0x1cca10cc2670e7a 0x1f4c406863f0622 0x8ec19c86c31596 0x1cdc39582890e52) (w 0xee41b280090e6a 0x86439782bd0b76 0x8662a088330e7a 0x8ec054833902ed)) (q (w 0x69c2dd80f70772 0x1cd439b872b057a 0x86436240f78012 0x86605f801882ef) (w 0x1b8c027814504d9 0xcdc0308019017e 0x188c3f186510d32 0x18ec319882110ce))) (q (q (w 0x1cf439583b90ffa 0x9ce05280090e6a 0x514141817b0e51 0x117c52a417b8dc6) (w 0x5ec39f8369166e 0x2fc05c861901b2 0xfd403080190182 0x5dc39e82730e5e)) (q (w 0x16840b040b9814a 0x2e605c86c4817f 0x2a4c32882a71215 0x30639e86c5063a) (w 0xfd436682ad07d5 0x1b8c35686c501ae 0x1be40a08145028e 0x5443f540d98012)))) (q (q (q (w 0x4f43a8883282f7 0x18ac2a6898c84e7 0x9cc0a5804f1176 0x20843f388cd03be) (w 0x2b0c32b86510c46 0x18640bd86ad074a 0x74c52a83b700ea 0x1b341bf8461148e)) (q (w 0x1cac06780d7166e 0x1cf400485410e6e 0x5dc05c80d90182 0x58459b40c187ea) (w 0x30436240cf9482 0xd7422c83448183 0x5ee2308b3681b3 0x269c39f41d3880e))) (q (q (w 0x926124801883bf 0x1b1407f89e90b85 0x1cd408b8a0c84e7 0x1cbc0bb873d0012) (w 0xe241c741178182 0x2cf40d78065161a 0x1ca4086873f05f6 0x27a4029813d0512)) (q (w 0x50400486f90c32 0x1e436281450dc6 0xd0a0d7c1470d5a 0x21c4af81af0756) (w 0x1cbc08b846900f2 0x514371873d0182 0x6be36281470d5a 0x4ee09d820d011d))))) (q (q (q (q (w 0xa7c0eb80bf0e7d 0x1be414481d90e52 0x166428c8160817f 0xce44e9822684f3) (w 0xb7c17c83030e52 0x15ac49d852b04f2 0x194434c846d12ce 0x242c433861d0c1e)) (q (w 0x25c18d839d09a6 0x76c0f881eb0066 0x6403080ab017e 0xabc09d8077120a) (w 0x18c090811f0816 0x1cd437c801b00b2 0x1b8c08186ad0012 0x2b2a019c72f0772))) (q (q (w 0x1ccc406863d09ba 0x47c0fc832b0942 0x18459e86c300ca 0x14ec3fd8339057a) (w 0x1ca400c8b8f0472 0x186408282730146 0x7dc03980770812 0xcc4f4830b026e)) (q (w 0x1be439b872b0772 0x1ab40a080090e6a 0x2cdc08186c5028e 0x6bc39781450dc6) (w 0x30405c81770e7a 0x7c5d94033822e 0x134c3fe83b50c02 0x194432788210fc6)))) (q (q (q (w 0xb3c02140a38772 0x3dc2d080191672 0x1be45618a930d5a 0x238439f810b16a2) (w 0x2fe00487350666 0x1ca417c80d50615 0x1cfc2ae80bf0146 0x1cac19988e104c2)) (q (w 0x40c00487350e6e 0x2cdc362872f0772 0x6454a8522817f 0x2b0c07b839d0d5a) (w 0x2a40df80a308ea 0x2cf43948549156a 0x16845208b170b22 0x1be439b872b0a0e))) (q (q (w 0x2d441dc80090e6a 0x20ac32840a38216 0x24ec2a581ff08e2 0x21c36280a30e7e) (w 0x2439a87370e56 0xcc05f872f08d2 0x5dc05c80c1022e 0x1f9410740a38e7a)) (q (w 0x186c295854f05e6 0x1dfc2a2872903b6 0x33c16f82f9167a 0x1cd437c87370b42) (w 0x1cbc13381df0012 0xcc051804f0dc6 0xce39e81770182 0x28e089820d0269))))))) (q (q (q (q (q (q (w 0x62054c2cf0031 0x30c00c40b984d2 0x2ee05d8018817f 0x62061c28b0031) (w 0xa0400c40cf84fe 0x416123801881ef 0x62089c2c90031 0x5fc00c41178596)) (q (w 0x5de0c280188277 0xa520bfc1890031 0x94c0c5418584a6 0x62e13280188313) (w 0x620d7c2d30031 0x22cc00c41bf920a 0x7ae439801883bf 0x620fbca130031))) (q (q (w 0xc3c00c41ff94e6 0x89e54a8018841f 0x6211cc2531699 0x94c54d42478f0e) (w 0x99631a801884c3 0x62133c2531069 0x94c150426985a2 0x9e612984d084e7)) (q (w 0x620b3c1670031 0x94c012409d813a 0x46e08d8018804b 0x16a0c1c1830031) (w 0x94c097405b84a6 0x8b6129822c825f 0x620e6c1cd0031 0xec404b40198086)))) (q (q (q (w 0x94e1f980d88087 0x1a04059877504bd 0x128a12fc6890b96 0x9fe272852706da) (w 0x2e2140c0ff06a9 0x6fa089c1050226 0x23ca007c019001e 0x11642c84019829e)) (q (w 0xa5c2a142838aba 0x260c29e82448517 0x24228805a848b 0xdf4378405b87e6) (w 0x21644108a28851b 0x2234432848c851f 0x2f405b83548527 0xa561c28060816f))) (q (q (w 0x22f4079c0f316b9 0xa7605985cb05de 0x1e42150c2910f2d 0x1cbc3cb8009097e) (w 0x83428f42a18542 0x12f430b42a7924e 0x11c421d826c8553 0x1cbc398804f0dc6)) (q (w 0x9b63f38a42809f 0xade2b98bd303bd 0x188c3f38829009d 0x150c34486810d0e) (w 0x1cac39e80330e76 0x42c39886e3028a 0x1c4439d404f88d2 0xb262d28a348583))))) (q (q (q (q (w 0x262a0bbc1770171 0x1df2165c22700c6 0x26342de89af0412 0x13842e786630cce) (w 0x5ee22d817a8413 0x65c30a887d1745 0x8ec20b88ad0d4e 0xb3e39489e1057a)) (q (w 0x228211ec2b10479 0xb3c10a42d18b4e 0x1cc452e82890e5e 0xb4439e80330a96) (w 0xb3e2c084930e56 0x1f5c351886b0351 0x91451d8a808353 0x278406d815310e2))) (q (q (w 0x1cbc1f981a905be 0x6a639d85810002 0x200441489170b0d 0x221c2a1867f0d0e) (w 0x1cec2a581a90e62 0x2bec457810e8353 0x43e15782b905fe 0x179a122c21f0df5)) (q (w 0x160c295825903ba 0x1cdc239861f048a 0x2eb40bd42458aa6 0x1be416a88c70afe) (w 0x5ee035872f0e7a 0x1fcc0d880f513e5 0x6944f8883e81eb 0x14d419280f500ee)))) (q (q (q (w 0x1ab40bd857d0b8e 0x43c12f8245028e 0xb7c17489e101ee 0x35c39e85810df2) (w 0x20042a986890b96 0x1c45a886e30cfe 0x1cbc2a186871052 0x3d639584a500d6)) (q (w 0xbbc356817b0e51 0x6bc182825b028e 0x247c2a4857d055e 0x1b8c5a880f50b0e) (w 0x172c400882900e2 0x19fc34380d70c46 0x1cf436285430d12 0x27aa07ac06b0e5e))) (q (q (w 0x138c07a87311062 0x6a4035873d0e5e 0x124c36282cf0e76 0x30439840f5894a) (w 0x79c10440c194ba 0x221c0c0829b0532 0x25a087c54b0fae 0x18620bdc38f1402)) (q (w 0x5ec031806511b6 0x35c4af88ed03f6 0x2cda0bdc6f908c6 0x1fe422f845909de) (w 0x1cec019804b02ba 0x3d439f86f91106 0x167c227819a81eb 0xb020cdc6f902ba)))))) (q (q (q (q (q (w 0x1cea0d2c4a514ba 0x69439841a99106 0x3f439d41a581ea 0x3f639786c50002) (w 0x3d607a8731034a 0x2fe03180bf0251 0x9a20d2c5ab0911 0x1b8404680250422)) (q (w 0x96248899f0b56 0x23600084510e5d 0x1af42d2867d166d 0x43978af90a02) (w 0x2020f3c0090e76 0x54c59d813d005a 0x27844c980db01c2 0x1be43eb808d05be))) (q (q (w 0x19fc40085810922 0x1cbc1f98af90a86 0x1cd4004873b0002 0x4fa016c6c501ea) (w 0xb439e85ab004a 0x43978af907e6 0x1cd4004873b0df2 0x1fca012c6c501ea)) (q (w 0x267c1c789cb1412 0x1b8c01580310656 0x1c450786ad0d56 0x1cf42718ab704ae) (w 0x20a40128731021e 0x19fc34387e71002 0x1be439b85430d02 0x1cec24884930e56)))) (q (q (q (w 0x3d439a86c50012 0x1cec0a389d0804b 0xe740bd402d8012 0x20a41f0846d0e5e) (w 0x19fc34386e30fc6 0x27442a18141028a 0xcbc398802d0d5a 0x9439f8b0f03ce)) (q (w 0x3d439a80090e76 0x77445e40258d8a 0x1cfc4f08a18805b 0x2439d85010103) (w 0x272046c4f90e7a 0x1cec04680f58ac6 0x1cea046c73d0012 0x3d639e800901ea))) (q (q (w 0x6042b389850e7d 0x43c26d811a821f 0x84c34087e70aa2 0x12c407a8ac90a86) (w 0x12440128435011a 0x3d639e80090e76 0x1f1c04e81db025d 0xf1c294858513c2)) (q (w 0xc6c1958365135e 0x138c55b849b0062 0x20844008af90a0a 0x16042a186810cfe) (w 0x9439586f90e6e 0x124407a84f90e76 0x140439f410f8012 0x46a087c10f025f))))) (q (q (q (q (w 0xf3c058813f813a 0x2cec1ff895f0dc6 0x127418d803112f2 0x2b4c21a86f90936) (w 0x1a0441080250922 0x1cec234810f0a86 0x3d607a84e30012 0x79c39e81810e7d)) (q (w 0x2439d84db09c6 0x982087c0f50e62 0x181c341809d150e 0x43c24d849d0062) (w 0x1604040410f8922 0x121428c848682f7 0x1b8c36283f302ae 0x1cc40128435034e))) (q (q (w 0x293a0eec10f01ea 0x1cc40ee873d04ce 0x15245bf41dd81ea 0x20040cd873f14a2) (w 0x1cec39485430cfe 0x13e407a87310012 0x3d60ee809d021e 0x13e4004817b0e75)) (q (w 0x1cf40ee809d021e 0x3d6087812f01ea 0x1cd40d482d10181 0x217444f40c181ea) (w 0x1ca426d88cf162a 0x1cd4248809d0936 0x154418d801f1106 0x1f9c02784d30ffa)))) (q (q (q (w 0x1a2434086151042 0x1cac00087310a86 0x1cbc035815d004a 0x3f439840258182) (w 0x574012873b0066 0x1c5403540258182 0x29743978215009f 0x3c2060c6c50dc6)) (q (w 0x13e404040f58576 0x1c4404e811b03ce 0x1c9426d86e3034e 0xc5a040c0c10e76) (w 0x10426d84a102fe 0x54c2b7831b0a72 0x1a043f3890b0ffe 0x1cfc22780d10a86))) (q (q (w 0x1b141f98b470112 0x1be40d38081014a 0x1cec000872f0dc6 0x1d409e40418182) (w 0x4288872e8103 0x106c59b80c10e76 0x94020873d0842 0x1b14060873b0e22)) (q (w 0x21c419d8a028083 0x22452e873a8113 0x94211841d166e 0x2d439d40898082) (w 0x22439740b58002 0x63a020c041016a 0x1cdc05281f7006a 0x10602086c4806b)))))))) (q (q (q (q (q (w 0x5e41dd831d142d 0xe43fb40898042 0x79414e40b5918a 0x150c11d86890d02) (w 0x1cea060c2bd00c2 0x1cc42b280330ac6 0x136c24d40d18082 0x1f9c485856f0636)) (q (w 0xcc39d85430d02 0x124402085650e62 0x10340ff861881fb 0x10a40bf893715a6) (w 0x21c416849f011a 0x1b1402080250aca 0x662043c49101a2 0x236216802b06e6))) (q (q (w 0x86407e82af010e 0x20a456186ad02aa 0x1cec06885430d0e 0x159421687310066) (w 0x1c443628041004a 0x1cc42b280330e76 0x83c39e40338082 0x142415340878066)) (q (w 0x166c45884e303be 0xcc39e85570df2 0x138c0fa81de81a3 0x11d41ce859d1162) (w 0x1cec2a186871052 0x21c371814501a2 0x155c02087310df2 0x25ba043c0330e7a)))) (q (q (q (w 0x187421a877f05be 0xaec57a828f08e2 0x2cda068c1450162 0x1b8c20f84270716) (w 0x1cc4012808701a2 0x1ac397873d0082 0x59439d40878066 0x9420f8427166e)) (q (w 0xcc035872f0e7a 0x22741fa86c481a3 0x1cf4035872f01a2 0x3e439440d18066) (w 0x2c40a282bb01e2 0x173c04440f98dc6 0x20a40f188d1079e 0x1a1c31b8821051e))) (q (q (w 0x3e439d85430d02 0x1cdc06886e30162 0x10439884930e56 0x2a4a044c0870e7e) (w 0x10439886e3028a 0xc1c4ac85fa81a3 0x1c41738191135e 0x1b1442b80d1028a)) (q (w 0x22439587370dc6 0x200434486150c46 0x150c34388290cfe 0x21c39f80410e62) (w 0x24643ad40718e76 0x4f442088cb0232 0x7ac0e980d700f2 0x20a45618b510d5a))))) (q (q (q (q (w 0x1cbc08585430d0e 0x1cc439d808900d6 0x109c59b80870082 0x1cf40128071083e) (w 0xcec38840d18066 0x18640bf80b9163e 0xffc0f581d314ae 0xd40d7806b0e5e)) (q (w 0x173c34088210112 0x1cec2a186871052 0x21c39f80410e62 0x1c420f8427166e) (w 0x96019873d004a 0x22401280f701a1 0x15040448832804b 0x1aa012c6c5004a))) (q (q (w 0xaf4001403383ae 0x23e405c40038702 0x242c24c855e806b 0x1063f382bd14fe) (w 0x1ccc16684b902e9 0xddc51e4025804a 0x219c1e6852f0a52 0x2459740719272)) (q (w 0x111c33b40878cee 0x2e605a87c28113 0x1f944008b8d1189 0x43403540d185da) (w 0x19c4e3818881f3 0x2774145809c81fb 0x92087c4c10da6 0x29b42af40cf819e)))) (q (q (q (w 0xaf43f389670b8a 0x43c17c86de8233 0x23141728118821f 0x1a24340861503ca) (w 0x264433041198476 0x576028879a825f 0x1a02046c08d0251 0x28e42a185291266)) (q (w 0x1d7c000875c82cb 0x340f488b482eb 0xe8c042834e82f3 0x17843168b670292) (w 0x20dc4c7844107a6 0xc141818a6507b2 0x183c313863f0d42 0x2cc055827b0c3a))) (q (q (w 0x152c31083b9057a 0x21603088a7021a 0x1504086c2a10d9d 0x66603b8b5482f7) (w 0x1c20cdc71b0a85 0x19f43ca40718162 0x15642c184f916d6 0x20043cd89ef0a92)) (w 0x16ac07585430cfe 0xd4c17b0f2e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15100485719),(1,940931148534572084183949549600),(2,6287759922768338584462920419164164),(4,2040039),(6,119860593524869),(7,5172564143276018026594486747013172),(9,119860593524871),(11,119860593524883),(12,1153045214564819101),(14,1072088114281993254781722206246),(17,515045625780947561594479673489),(18,1376296),(21,1613965),(22,11363464595622852960301),(23,68010231742054406217244806),(25,572010484828921884),(26,12544632744719982034996),(29,14094843766013774299198),(30,13909236889828251287559),(32,229256563826741),(33,7563957791725995524232),(37,9408979025201693687970),(39,5838905373),(40,2072663),(45,4685793756447692437855779171803189),(48,8389042196),(53,1015895),(55,918837137985609860),(56,562987340843622429),(58,15436669071),(61,837764099563708551),(63,1135015968889602169),(64,8486502182437828952214),(66,314474552821451140068138213429),(67,981897982155620454),(68,74961702855361106359713912),(69,1148544913942167758),(70,623989486914594007525918670988),(76,963856090553565245),(77,1062976521022046373),(78,127008962437172),(79,37782510954678815241306144),(80,124259176767643),(81,467994835794857433396854038670),(84,103915459944500),(87,9445746397715736666272),(90,1396149973036736519),(91,7563894739682481840262),(92,421967749321867146498696024031951474458663),(93,86321663205428),(95,66497856775238581174181940),(96,309521583738548562129169326120),(97,11342651444),(99,2576128491667288904560509953884204),(101,243223518479818758),(102,93702007797182400056147986),(103,12281348136),(104,15237582629110666403887),(108,1148544363515281623),(110,633901470742785173434148708505),(111,122060287959187),(112,1040455773166428295),(113,9408852906269715611783),(114,4503227306075627347725015414014087),(116,16711950489),(117,77380661434350473959882838),(120,4685743240939995136020),(121,262473513798528459466831339524),(122,4685720721840937345044),(123,12282175540),(124,69825498636343),(126,34064875245370458513682090808218517557),(130,12550823988),(131,9445881507354093674656),(132,549711270910478341008260219022),(134,14362280022),(135,860288144343277689),(137,842263300809064500),(138,2287643992259769401373),(139,139100906020916),(140,933444572464199818264938086438),(141,8781713155606768435252),(142,136354877866025),(147,8228238752157111845004),(149,9445872500154771898583),(150,9408771827179080302737),(151,1625835752921407494),(157,125905424130100),(159,1071986469190279220),(173,1148541614467260561),(174,139654957023358),(175,67),(176,140754602909886),(177,136354743648359),(178,68727597793348),(179,9335083949869669654580),(180,163),(181,15369609379),(184,369324309858295813),(186,963870383936372790),(187,8449455560357066211380),(188,1031444175261040773),(189,16711860310),(191,125905155432500),(192,69827377963116),(193,16912449588),(194,136351657033781),(196,774711505958502453),(197,12684927028),(199,1531282152656896006),(200,11806488217657130016797),(201,140204712960188),(202,9335065932723589333078),(204,6457121622106030833800),(205,68727597465660),(209,8523427199631467085967),(210,9335065933273747816608),(211,8389042205),(212,626466879183601099365010882646),(214,819750800968704134),(215,139100905775156),(216,1035923583082487942),(217,1035927981531652230),(219,9298275991627162361906),(220,138554371768461),(223,851275997957562420),(224,228702579818544),(229,41875083615627495819983196100263772296),(230,127008962355252),(231,1441185968370720785),(232,1139534415682797773),(236,102266259734690),(239,1139514621251829812),(240,14020966716627682312237),(242,1878069767647412269),(245,118208037281844),(247,140753461969069),(249,16711606324),(250,9445881521099062771887),(253,102266460979345),(258,125359358943328),(262,105016045478050),(266,16711360564),(267,7674624745370176069774),(268,86321931657268),(269,139104865665144),(270,8523409190181364228249),(275,9408636703796895031348),(276,837766848812695697),(278,5030572426814613989120105539313717),(283,67102135271651103980306574),(284,85772107948053),(286,169328750534676),(287,9445746394417134674080),(289,65287897924442826694860933),(291,9408623198495906701364),(292,12013690932),(293,1387177408398270484),(295,4259615217133407014786686390476987362814967852),(296,1153061706769203362),(297,9408875429215923265689),(298,139103657705574),(302,15975452372267839168548),(305,1491011),(306,1148557008703864884),(310,15385615989551580291132),(311,11437368669356427747349),(313,623988277066311086771828523061),(315,16711491636),(316,1878101107352944693),(319,1153047412446986404),(320,7563894739682615935108),(321,1153061708313092311),(325,69827377963061),(326,1117016417008582684),(327,229252201357332),(329,5192923331156408854785504388055160),(330,572025877924601909),(331,207266465685557),(336,117658012811350),(340,36574101571839555914793001),(341,53330340814865),(342,35893435875760034625076810092987433105),(346,20106541045401132262418572811803205636),(347,626468994656157425334517776436),(351,1441176622521909277),(354,563016477431971876),(356,140202833731774),(357,631411987924174739402013057076),(363,9445872513899338244253),(364,140203706269883),(366,8301953676907440742550),(373,9408956492909435781240),(375,15975267711488977444885),(376,77380661434337277001351325),(379,8818115676067049373728),(384,16913186940),(389,8191340761509577040022),(390,7563957791726800871560),(393,887298196832829572),(394,896305396087570564),(396,124804368744580),(404,15302492357),(405,13691822212),(406,15302434948),(424,15053020595190753755202),(426,923326993851793540),(428,9408825870374407446678),(429,932334193106534532),(431,1148556458747240655),(432,986377388634980484),(433,1013431426018992285),(442,767592648014341266779396300853),(444,1135037413527888044),(449,139103255052384),(453,140204712845519),(454,8523220015354763034774),(455,936832844864520327),(456,9408965495159814340742),(459,572025875844210729),(461,8781663611061588770958),(471,115457101795687044351639596),(474,22817685581),(485,1153061706232332450),(491,15436906617),(492,1540278906819895303),(494,436900845062684704),(496,188022797295686),(497,8191075030989150511246),(510,139103724937437),(521,26297162157932335384018966),(523,1720444885033271351),(548,126454307168284),(563,1017933926738911410),(572,113949781466451338357882935),(583,224307217989731),(596,9445881522749269713084),(617,22817726532),(618,436900844928368672),(623,1711436586065633325),(629,139103590449315),(630,9445804942310728138925),(634,77380587431177754084917405),(639,1648378493358686254),(646,1148544913740849359),(648,1040455223410811033),(667,1117016417612955768),(674,563017030140674077),(680,229263543345205),(687,1878069768117198884),(689,125902470979637),(692,572025875844169757),(701,67103315912816914985099409),(703,67102135271651103778979985),(721,140204444491991),(730,1769950938648330244),(735,1823994134176776196),(736,1842008532686258180),(739,8117414155484079988869),(740,9445872514449094074537),(741,3547445),(743,193522570109007),(744,139104932896956),(747,11806488217656794357777),(750,208915733127276),(753,3350817),(757,1697925787183579189),(759,126456051998774),(766,1842030525603495980),(773,208923115102330),(774,68010194893611054185111712),(778,3547447),(779,4095636594410358423596),(783,66524480405536),(785,3547457),(786,8301827554674377588872),(788,216060880781411),(791,140204712976574),(792,1148541614803321039),(800,140753461944496),(801,7674633757517434462344),(802,1396185707164639270),(806,1026900988382969956),(810,1134987379439861884),(812,93694924139367856106283014),(813,138553901154425),(814,819735405523927094),(815,1035908187637710950),(822,15302066297),(823,83572682702980),(825,1860053722890649650),(826,1008926177124515936),(827,1117012568181407864),(830,1153052361860325581),(834,15302156409),(838,139653278580857),(839,125356540370998),(846,567044850418962585529831628948),(847,9445746397716005191887),(862,140203236532443),(864,1040449722765156487),(865,1787965339506745350),(869,8301958157414907936913),(876,186923755388948),(880,139103322087600),(891,779215654804922503),(897,1135033558257049641),(898,22817177619),(907,126457864577158),(908,138553766936697),(913,1148538315932745878),(918,1148554809211273368),(924,32947139744644019507281964),(940,17114833071),(941,7047444454062500708488),(947,77078282337941328869294242),(952,1153061709319880919),(956,1153061709319626942),(961,1116972980930379896),(964,1153061706299728048),(965,139102919516317),(970,981902380337037398),(983,1842030525804879918),(988,4503242154706674700492680543191176),(993,262474118076930293647676858374),(1002,4686035977664687652902),(1003,1720444885033271358),(1005,6383316631413488566420),(1010,3383607),(1011,3416445),(1014,131401304367238),(1015,130857387319462),(1017,76472675441733133644497041),(1022,22817726484),(1024,3383679),(1029,11437553349376742924335),(1035,38387453493361538668937248),(1036,85772108308513),(1037,7674566190327542120583),(1038,9445881510652762488994),(1040,3416405),(1042,139103590695108),(1044,3514721),(1045,1878069772278227021),(1046,127008962617540),(1047,3449173),(1051,1720444884831944759),(1052,1148555359436914863),(1053,3137857),(1054,2629943),(1056,8191061518541202309262),(1057,1387138925356941332),(1058,1153060608197492924),(1059,66526963695648),(1062,13691822245),(1064,169328482099229),(1065,175934679687200),(1069,1153060608197550268),(1074,9335169517714511872120),(1075,3514709),(1080,123709488152729),(1085,9445746394417134698656),(1086,1396163717401862163),(1090,1148555905367113890),(1093,4612235490570833002516),(1094,9445746394417134690464),(1097,1396185707164614694),(1101,194067829268509),(1102,16980582616),(1105,274854729019115366590001463342),(1106,17114800344),(1109,7674764365205163180177),(1112,1153060609606852796),(1114,125907840303268),(1115,210564866326588),(1116,120411020517526),(1118,1387141674270367780),(1119,122113314174696520581120029),(1120,22817841172),(1121,1139536614974398628),(1122,1396149973036736550),(1123,1139514621251829917),(1125,76774980719648480066453646),(1126,22817841234),(1130,4686035998007800332310),(1131,1441221702901375008),(1136,572025878663061574),(1137,139653412798505),(1142,9408839379524223475862),(1149,15237573608719084118071),(1155,7969700589106596290695),(1157,229256563556412),(1159,1139540462862303355),(1162,139103590695076),(1166,76774980719650129333895310),(1167,1720444882952634419),(1169,3210102794234831904775),(1170,1116971880478548009),(1173,117661570228358),(1175,1396146124611698710),(1179,1071983720075542734),(1182,208915733127228),(1184,1720444885033402430),(1185,66524614623264),(1187,93701196901639459355156502),(1188,1130533264211607716),(1189,9445881505701738938530),(1192,77380403053827704053039224),(1193,1117015317564457080),(1196,14094708658021262041135),(1198,127008023109798),(1199,999920074092650643),(1203,25502392379),(1204,14094753694022032130095),(1205,69521425955105635693084806),(1206,140204713033950),(1208,1153061709319692471),(1209,1135029716073300092),(1210,1148544913673683120),(1215,1148555359436914878),(1216,140203236311206),(1219,140204712927439),(1221,932341890627543180),(1224,1842008535035191302),(1225,127008761110703),(1226,1148548762098712766),(1227,136354743648297),(1230,1139540462862303419),(1231,125909249695949),(1233,1153060608197230779),(1237,9445881514501657575622),(1239,122408425186410819356295234),(1240,115460939060763134205345854),(1241,74959046177398833338679416),(1250,1720444885033402462),(1253,936844940499099788),(1255,6493974569610130817159),(1258,139653412798585),(1259,125354795540508),(1262,15436284025),(1265,131407076188294),(1271,1153060609606852828),(1274,1153047412648550576),(1276,4686035996356855111709),(1279,208915733127221),(1285,129757876101284),(1287,129757876101316),(1288,127008962543725),(1292,572025880273862718),(1293,9150292209824074612856),(1295,1387141674270367764),(1296,127008962633926),(1297,140754602934447),(1302,8301967182757513920662),(1303,1153061709118496990),(1310,169328347856925),(1314,1148518522240155798),(1316,126456051449897),(1317,1153051260737683601),(1319,1139536614907412668),(1320,1720444884832075831),(1323,999917878962151559),(1326,16711950551),(1329,9445881507354093748381),(1330,1396185707164639254),(1332,140204712960220),(1335,1130525566757953671),(1338,77380661308244735987212496),(1341,1441221703773904944),(1343,208915598770229),(1346,1035908187637710949),(1348,8302025743848535490655),(1352,127008962355364),(1353,193520556679200),(1358,1639370194458026028),(1361,76473265944715673285705885),(1364,1139532215585317016),(1366,7969700589106596216967),(1369,122113314174699270299787296),(1371,139103724937380),(1377,23623114769),(1381,119687567288493311217205314),(1383,47832312987677),(1385,130857387704455),(1389,125358687854678),(1394,76774980796214072717869191),(1399,1035947775090065607),(1401,186937646686237),(1404,127008962699471),(1406,208915598770235),(1407,208915598762037),(1414,7305658333200229924999),(1415,140203236565190),(1420,1153061709118496958),(1421,140203236565127),(1422,140203236565158),(1425,15302066279),(1429,981897982156128310),(1437,8523395679932774629508),(1438,140200551743650),(1440,14020912673427993042980),(1444,139102583701558),(1445,3813849393540736296070471724484211554981560324),(1447,88520954478620),(1455,57430433499270498303000721),(1456,15436283945),(1459,3911115110478472429574),(1461,1139534415548506272),(1462,549700692219197857197966205078),(1463,1116976830361927800),(1464,127008761045158),(1465,9150598491985956544632),(1468,1062975419832369284),(1472,563016477566214180),(1473,1013430327178879126),(1482,127008761176239),(1489,71946493676245762537683182017566621702),(1491,45083668160541),(1502,117661570228367),(1504,13691822215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2639506 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148c579850b03bd 0x1a0410f85cb1042 0xe9c2a1861f0d12 0x1c2c21281950dd2) (w 0x1e5c15785ab09c6 0x10d40d441d382f6 0x2dac3ca83ad034a 0x74c0d2c9ef0ab2)) (q (w 0x16ac0d241a98b56 0x2c41478680834b 0x1acc45581df0a86 0x65437483a70286) (w 0x6a40d284250842 0xabc0bd87970e16 0x6a60a986ce834b 0x3dc3ae41a5834a))) (q (q (w 0x1acc0e786cf05ce 0x59a07bc0250dd2 0x7ec0ec80930056 0x2bcc07b88ab00f2) (w 0x1a0431185cb1042 0x1c2c0d485430d12 0x10844d180eb0f36 0xe9c21286e90a66)) (q (w 0x22c452781950b92 0x5ec3cb81a50b56 0x3ae1508adb0127 0x76207bc13b0049) (w 0xbac4b6413b8eb6 0x1ed407c876082cf 0x27543e7417b8f3a 0x15e02b8024832b)))) (q (q (q (w 0x6962c988530c81 0xc2417182230bf9 0x6a646b87af060a 0x247c52883870c2d) (w 0x12ec36d41cf8a56 0x75e0a386d083a7 0x2ee07f80bb0245 0x1d6a0eec5570951)) (q (w 0x14c420813d0222 0xc545728049055a 0x12c1f683e90486 0x257c06b815507ea) (w 0x84c19e8b0c8093 0x19c02981091656 0x4a432e81d500ee 0x6bc10c80bf0fe6))) (q (q (w 0x1c044af8049030a 0x12606b878b02aa 0x231c05b80530eb5 0x55409981250242) (w 0x25242be407780ce 0x3f42628761017f 0x1c38082190146 0xdb41b88073011e)) (q (w 0x14c03381551036 0xfd40c24007804a 0x1c0938aad035e 0x23c09a81010452) (w 0x35c0aa805300e6 0x1184595807700ce 0x612003c7010f16 0x1641fa81af0332))))) (q (q (q (q (w 0x35c0aa82430b8e 0x1dc07f865c80ef 0x1c05b87f30242 0x2cac03381550e02) (w 0x4ea003c78b08c2 0x4f437b81010222 0x2d2400380491082 0x14c06981550e02)) (q (w 0x19c577407780e6 0x1b0407281990c86 0x5543c580070092 0x1c0403b87f300a6) (w 0x6643f940539692 0x197402f80bd00c6 0x2d24003895f0092 0x1e0aa870100a6))) (q (q (w 0x1c213841f1655 0x14e2d28a748093 0x1de38e80091509 0xcb4189816b0655) (w 0x2425f865e811f 0x23c27586848147 0x13ac32680770caa 0x193203bc655011e)) (q (w 0xc6441240bd8982 0x34e32a80bd011e 0xd8406984b9010d 0x193403b835b06aa) (w 0x19540478319104a 0x5600a8076810f 0x1aa203bc46114ad 0x238403540d383ae)))) (q (q (q (w 0x3f62d2810681cb 0x1aa017c363005d 0x132c39c41079056 0x44626688a28213) (w 0x3a093c54b12d1 0x2c165400f829a 0x4d62ba82b68267 0x92038c2c700e1)) (q (w 0x8bc012413b8522 0x5ae118802482ab 0x920ccc2870049 0x8ac01241d5846a) (w 0x70e0e1802483af 0x9202fc05f0049 0x154012405d80ba 0x78e142802480ab))) (q (q (w 0x920cec19d0049 0x5f401241a18342 0x7160e2802482fb 0x920cfc19f0049) (w 0x9dc01240c38186 0x960e3802483cf 0x6c20d6c1b50359 0x6d40c441b1836a)) (q (w 0x6160da81848313 0x127a0dac4cb049d 0x14ac2f541c781ee 0x7a626d82c50a86) (w 0x7a20e3c1c70c99 0x23c24f849b02da 0x21e05e80870632 0x71a05ec2130359)))))) (q (q (q (q (q (w 0x131c18c808f0982 0x4ec3c14087810e 0x28c3c1408f810e 0x21e337808f010e) (w 0x9d41208207039d 0xb9c52884df04e2 0x564312408f8a96 0x67c0d587028147)) (q (w 0x5ac0be802482b3 0x1140cfc38d004b 0x196c03f84c7009a 0x11639081590e32) (w 0x1360738721033d 0x39c0e28a910719 0x12c41c9892b009a 0x196c03f84c70922))) (q (q (w 0x11602287210e32 0x762021c1d50085 0x2d02026c16b03ae 0x18ec43385cb0d32) (w 0x226226808880ff 0x6220acc59d05e1 0x5f455140298052 0xfb20cfc4ef1186)) (q (w 0x97407b40818102 0x200404741ab82da 0x1a0433f86150fce 0x214035408f8d12) (w 0x1ec043408585ce 0x4e409e80ff0202 0x1e7c25f813a80f7 0x12ec3d241c58012)))) (q (q (q (w 0x131c0f141c7838a 0x1e9a0e7c1c50f4a 0x1e941e883830516 0x6d42b341e9838a) (w 0xb9c41b81e10882 0x1f9c34486230ee6 0x152c34081070926 0x1d7c2a1867f1002)) (q (w 0x1e941c187a7039e 0x442083c3d1038a 0x29440e48afd09ba 0x49c30b41118a96) (w 0xb9c2a581e114a2 0x152c0f08616836b 0x1f433a41c98886 0x764034806d010e))) (q (q (w 0x4a409181030202 0x3ea034c70f0176 0x3fc043803f07f2 0xdec037403f9196) (w 0xfc09c811f05fa 0x17040a4801b0106 0x60426e83510bc6 0x31406488cb00d2)) (q (w 0x7f4405808f1286 0x1bac5a782190392 0x4440da82af0586 0x21f421a84410886) (w 0x7a4173883714a2 0x1f9c40081070f3a 0x1a0433f86230c2a 0x73c3af85430d12))))) (q (q (q (q (w 0x1dcc2c0854b038e 0xf441c187a70f42 0x210a00dc1c50f4a 0x1e7200fc021003e) (w 0x12ec260879f163a 0x6c3d481c50f4a 0xaf400e81188037 0x1a2400d818d0186)) (q (w 0x1e840f1875f0a86 0x7143d283830f4e 0x7143d284c707a2 0x7602a89ce8037) (w 0x15dc0ef836f03e9 0x862ab84e903ba 0x2e00580110029 0x21a008c19d16e1))) (q (q (w 0x360068013002e 0x2132009c4210836 0x13424d89150dc2 0x21144f782a30a66) (w 0x2e27185650016 0x63a00ac44d0d3d 0x216c48a4017832e 0x156271813e807f)) (q (w 0x25aa034c3a701b9 0x1d9a037c44f01c6 0x20e280897503de 0x13cc0c383271291) (w 0x2ee13f800c811f 0x326278817d0939 0x17602b805d010d 0x30206ec01b0f19)))) (q (q (q (w 0x278c1f340e38082 0x16542cb853514de 0x1b9c02486b08203 0x41e0f185ee8093) (w 0x32088c30d0019 0xb5c20f82df0ef2 0x214450f844905de 0x167402885570b96)) (q (w 0xf5c0c982af14d2 0x158c06141198186 0x1a241eb81190cb6 0x32083c1070a86) (w 0x29404641198042 0xac48583cf055e 0x2772046c8210636 0x2bc0064107820e))) (q (q (w 0xfcc129806902ae 0x32057c44f0b4a 0x47e2d282c902c2 0x1e2209fc0790019) (w 0x3dc13f800d074e 0x139c5bc41498b4a 0x1042a887608303 0xd64096800c830f)) (q (w 0x14ec01a412d82a2 0xd6251849d0636 0x2642b7418f89b6 0x1a0418d826c8133) (w 0x63a0c9c5430336 0x374368418f855e 0x6761fe8a688337 0x3409c808f0501))))))) (q (q (q (q (q (q (w 0x25fc1ac814b110a 0x31416f89730de6 0x172c49788c510a2 0x1dac2a186890c2a) (w 0x2c6c0b485630b02 0x634248801115f2 0x41c0ce8b1d0342 0x1b5c06086c8811f)) (q (w 0x6840ce808f0dba 0xf440838493163a 0x1c642ce8770811f 0x38a060c1070a02) (w 0x150c34087e715fe 0x26541f2827c836b 0x43c4c084b10fde 0x6d434781a103c6))) (q (q (w 0x41c280808f0182 0x67456d408f87a2 0x306083806b0602 0x158c34781e30cd9) (w 0x794079410f8182 0x1a0426082791746 0x2cc1dc803d0d12 0x8ec2a18b810156)) (q (w 0x57c03081b504d6 0x23c06082bd021e 0x23e1d6800c807b 0x28bc29980830a1a) (w 0x30635e85a5089e 0x127c26d831b02c9 0x43e24880f7093a 0x167401082830019)))) (q (q (q (w 0x43c34740218716 0x55404b4165819e 0x60a0aac14d00ca 0x20e2010c5010042) (w 0x19b20dac0110a66 0x5a4010810f0186 0xc02010c107007a 0x8401e816904ca)) (q (w 0xf40b241c5820e 0x11d20b2c1c5020e 0x98c1a68347056a 0x134c3fe832104d6) (w 0x1a0434388291042 0x5940878adb0a86 0x7140838021007a 0x462010c0210336))) (q (q (w 0x522087c5a5130e 0x46635e8b1d0386 0x6940a081250131 0x1a2434086230fce) (w 0xeb428e84db0002 0xa9414f85430b4a 0x1341bc8b190372 0x19040f780830a3a)) (q (w 0x4641af800d075a 0x1694060810f0602 0x41c0b485010d7a 0x13b2010c021007a) (w 0xb6440e89ab009a 0x169435e850108ae 0x862638020807b 0x5da04cc0ab0e09))))) (q (q (q (q (w 0x41423340a98152 0x1174081800e820b 0x43e2ce8970801f 0x15ba084c36b0211) (w 0x4663f3890b153a 0x2f658e8b1b0179 0x4962a882bd0381 0x29fc48589670211)) (q (w 0x25fa084c2bd0fce 0x1394006855d08b2 0x140457c80bd0236 0x25c02c80868293) (w 0xec40fd807301fe 0x4f42bf813900da 0x53406a812d11da 0x1ce06a812c80db))) (q (q (w 0x25e09980590221 0x169435e867d0019 0x19c02141118a02 0x3060b480c08087) (w 0x1a242e58af30de9 0x252099c6811042 0x2560a6830d027e 0x3209cc05f03aa)) (q (w 0x75418680950756 0x1dac00386b0812b 0x1e448e87b8800f 0x1ac4024800700be) (w 0x124230810b0ed6 0x1e06b810b0ed6 0x17541e7801f0b69 0x57c05a80cd04de)))) (q (q (q (w 0x3200fc0990476 0x78c0034049833e 0xc0a580211586 0x11c434087e7108e) (w 0x1a2431186871052 0x122001c15f0a86 0x158c45c80451552 0x68457c84911326)) (q (w 0x1b244ee866d01ce 0x11a42a0800307fe 0x61c003400382d2 0x51c2a1868103c6) (w 0xe00181410042 0x158c1c680c90db9 0x5a424881a101ce 0xc36489dd0cda))) (q (q (w 0x3240088aa28007 0x1afa003c3fd09c6 0x208457986e703c6 0x150c34486810b96) (w 0x1c3e840038006 0x275434680e30922 0x1a0401083d10f92 0x1e0b480030a86)) (q (w 0xf4400382e7003d 0x208434485cb0c2a 0x1e00185430d02 0x1c2a180210265) (w 0x1bcc0d58ab6803f 0x214414a89d70892 0x7c2a186890b96 0xe001800707a2)))))) (q (q (q (q (q (w 0x1e410b8461046d 0x5a40a680e70756 0x11ac0d48350800f 0x2fa00fc4390742) (w 0x14cc015869d0052 0x4a2014c57d0252 0x38401588c7016e 0x13a42488a0f1326)) (q (w 0x2adc271809b02d2 0x118c025402b87fa 0x2cf403d404582d2 0x1260b4806300ca) (w 0x9ba025c14d0129 0x18e1738305107a 0x1ae402f878b0129 0x205a03dc141028e))) (q (q (w 0x26621f839f09f6 0x1ae203dc07b0db5 0x26e1ce83a50272 0x32031c06301e1) (w 0x147c299850b133e 0x80c30b40b78a4e 0xc416a8188817f 0x2adc2718a0f0052)) (q (w 0x1f340a584c50f62 0x640064029814a 0xc60a780fd0b4a 0x12143068b83011d) (w 0xfcc228887101ae 0xeb4044408f82ae 0x2262d58293090e 0x32021c05f0085)))) (q (q (q (w 0x16ac0e8812b002a 0x33610f8114802b 0x3861f984510029 0xeb400686bd01b1) (w 0x2da029c0530c62 0x24205bc9ef09c6 0x1ec2048c0750e2e 0x5a40ec40d993ea)) (q (w 0x39e0b488c681c7 0x77a078c169037d 0x5a44a540fd82d2 0x4ce0b482268217) (w 0x91a09cc1691545 0x5a45b6413f82d2 0x5960b484f4829f 0x15ea0bbc1690afd))) (q (q (w 0x5a459d418782d2 0x67e0b48b3c8313 0x1d9a0d0c1690419 0x5a412841a582d2) (w 0x16e0b4805a8353 0xf2a09ac1690269 0x5a40ac41ab82d2 0x1360b4804c82b3)) (q (w 0xf2041c1690105 0x5a4007403d82d2 0x1b60b4806c801f 0x11d20b4c5ab0015) (w 0x2b400241b99136 0x6a2002c23b014e 0x138c053c4a302fa 0x18740c887cf0b3a))))) (q (q (q (q (w 0xf3c18d82bb051e 0x182443388c10f62 0x2b637880b110a2 0x2b20c8c23b036d) (w 0x92a056c191097e 0x65c30a85cb000a 0xb9c49e87d50d36 0x2232002c23b0576)) (q (w 0x16ac070886502a6 0x6de36d819787e6 0xf3410f831f01b1 0x50c1d683b7022a) (w 0x1ae4218806f05be 0x94c02980690202 0x1f3c22785a502b6 0x219c0db87cd000a))) (q (q (w 0xf4405888510c12 0x1e941f986f10f02 0x1636d87bb015a 0x11c42e7861d003d) (w 0xaec44d828f0372 0x78c00fc0b1028a 0x43c3c087c10f9e 0x1e9436d80050ed2)) (q (w 0x69c3e640538de2 0x14e378805300df 0x1da2056c6db032e 0x1b6c00280d983c6) (w 0xf4403187ce800b 0xb7c06686408203 0x1674280862f02ce 0x51402982bb0202)))) (q (q (q (w 0x3640c886f10f4a 0x7c3e740cd8db6 0x1e9437887c10f02 0x6744cb401f819a) (w 0x1bc0668053003e 0x2194070401f8de2 0x24f40c687cd12ba 0x172c3f2869b1126)) (q (w 0x1f3c11d88510c06 0x140f180c10ed2 0x7c37882bb0db6 0x1bc4056806e800b) (w 0x384288886480a7 0x1be02986db003e 0x1ec418d816d1169 0x2c426280711116))) (q (q (w 0x36c10e8b830cee 0xaec1cb854b0ed2 0x1b6c00f83f30de2 0x1bc3e68053000a) (w 0x1406087ce800b 0x2102002c01f00a6 0xf0c07f83ef00ea 0xc2c33b401f81ae)) (q (w 0x9bc00b405392a6 0x36417386450132 0x195c32886151042 0x1ec3c5809b08ea) (w 0x1f3c3dd87c107a2 0x36200bc6db000a 0xf4400b87cd052a 0x1eec25f86db0f9e)))))))) (q (q (q (q (q (q (q (w 0x1d640b28676802f 0x1be1c5859d0f16 0x7942af804101e5 0xaf432b865105de) (w 0x1c603080b30476 0x124391801d0121 0x118c476804d012a 0x2b0c03880d8803b)) (q (w 0x1bc3e6801d0d72 0x118c476801f00ba 0x1f041e8814b01ae 0x47436d8017000a) (w 0x157c0b78118802f 0x7e0528060803b 0x1bc02e87cd01f6 0x35c23188ed01be))) (q (q (w 0x1be00286db0296 0x286a00bc0170f49 0x35c5b980fb00ee 0x140ab83f3011e) (w 0xf8c02e40778db6 0x1144438807700ea 0x5c002815701ae 0x109404440758db6)) (q (w 0xc0c003892480ef 0x35c04082df030a 0x1a6c3118b73089a 0x2bc3e782bd127a) (w 0x1dc3e68075011e 0x5c36d83f302ae 0xe43e14007800a 0xc1c532889312b2)))) (q (q (q (w 0x193c31186151002 0xac404d84750cae 0x4043c580178572 0xb9c14a87cd00f6) (w 0x143e083d10f9e 0x78c3b4823b094a 0x2b0a01cc6db000e 0xdc097407180e2)) (q (w 0x189c13a834f0992 0xca404684930c1e 0x183c13740378636 0xda03ac0610082) (w 0x2c74251832f031a 0x1c8c0fc81f1073a 0x2540e581550f62 0x4b416f807500be))) (q (q (w 0x1c435c80430092 0x38c3e68061014a 0x23b40da896d009a 0x52c01c850108c6) (w 0x143e0878107a2 0x78c3b487a5094a 0x1ec201bc6db000e 0x40201cc0410aa2)) (q (w 0x1f3445c807b002e 0xf443e782e7052a 0x8ec25280050f82 0x1c36d81e30ed2) (w 0x35c3d2803700de 0x35c02940178db6 0x18ec01483ce806f 0x1f3c507825d0636))))) (q (q (q (q (w 0x674271876902da 0x1ec41fe802b156e 0x52c00b800707a2 0xa636d80050aca) (w 0xa4015c4c5002d 0x10613581848053 0xc6c1ce81bd069d 0xfbc2518527065e)) (q (w 0xf0408184e70fb6 0x87c4a9867702ee 0x10c2728a4a8087 0x10d42c14043843e) (w 0x147411984f9030e 0xdc27283b10a4e 0x16bc021812505be 0x35c0a585810a96))) (q (q (w 0x1544350862715f2 0xaac35c80410ed2 0x1e9403080a5057a 0x1c3e686db000a) (w 0x12617c806c8087 0x1da402187cf08c6 0xaac3d886b90082 0xa43e682bd0056)) (q (w 0x5c3d280050db6 0x21c419d8b72802f 0x1c00286db011e 0x8fc5774005802e) (w 0x1e0a9887110f6 0x8e435f881901e9 0x149c1d58aa8802f 0x18c0eb80b701a6)))) (q (q (q (w 0x174427182af01ce 0x5c36e878b0b4e 0x297436883d1052a 0xa60cc86c8802f) (w 0x245b086df002e 0x2425c86d4802f 0x5e00280170da6 0x219c1e7831b014d)) (q (w 0xabc11c825b0c12 0x1142e884e31552 0x1b2411d85a10716 0x58405d402b8332) (w 0x19416f817d1316 0x8e413781a9029a 0x1aa4030860f03aa 0xac36e80710aa2))) (q (q (w 0x16841e881990d92 0x2436a8b230dae 0xae00486d5097e 0x5c01585a30da1) (w 0xe5c3de4017800a 0x238c52484bf0057 0x4ec1fa8009113a 0x5c1fa88a50512)) (q (w 0x86c3e64005800a 0x28b2020c005002f 0x6408f404385ea 0x1f3a022c5a505f2) (w 0x27e4019405391aa 0x1f3c21e82e70082 0x26ca019c0050f2e 0x32c030404180b2)))))) (q (q (q (q (q (w 0x1ac02980e5066a 0x1f3c00287970066 0xcc15e80168067 0xeac0114017800a) (w 0x1402787968047 0x12e02f804a8067 0x2a4c3618acb08e1 0xe431f865107b2)) (q (w 0x1f043c083b900c2 0x86c3e680050f2e 0x2d2a027c769000a 0x18fc11683d9018a) (w 0xe405280ab0c1e 0xee403580610166 0x1e5c36d878107f2 0x1da411d800508d2))) (q (q (w 0x13c0a386b90282 0x78c36d4039830a 0x5cc084404f8072 0x27c32882010446) (w 0xaf423883dd09aa 0x10d4024405380d6 0x13c15586b900a6 0x5c36d806b057a)) (q (w 0xcc37880050f2e 0x5cc03f40498072 0x20b43d8804f919a 0x48452283730362) (w 0x3ec02080ff049a 0xaf450d83f90772 0xec43e6838f1396 0x1cc025815900ce)))) (q (q (q (w 0x1ae417c80d506b2 0xe40248141028e 0x11a436d80330de2 0x5e0028797002e) (w 0x139c0d98bc10945 0x58c012c02502fa 0x1eec5a788ed01c6 0x115c00c8a23007a)) (q (w 0x1b6c04287cf0b4a 0x5c3d287c10f02 0x1da411d8acf0de2 0x1b6c07780050f2e) (w 0x1343f685248073 0x257c476813708f6 0x15c02f80ed01fe 0x1bc45a7803900ba))) (q (q (w 0x169422b823b159e 0x1e0436d80850f9e 0x5c3d287690f82 0x2dca01cc0050f2e) (w 0x115c01c8a6300d2 0x2b3c3e786f10b4a 0x1f043c0821b010a 0x5c3d286db0f2e)) (q (w 0xe63b4823b000a 0xe201ec27f0301 0x1a201cc6db03c6 0x25442118b730a6e) (w 0x2143e7404982ae 0x1e5c3b487c10f02 0x1af408e404b800a 0x6aa018c4570062))))) (q (q (q (q (w 0x2dcc23d850703de 0x12c2d280490062 0x8ec10d8acf0de2 0x1b6c00287970ed2) (w 0xc600b87a50072 0x143cb801f00d5 0x12608e8038803f 0x28a019c0330de1)) (q (w 0x5dc02080650466 0x5da020c0d512be 0x35429b8079042e 0x4a2025c42316e6) (w 0x148416e81ed0342 0x55c51084e7003e 0xc436d80d50066 0x5c3d283a706a6))) (q (q (w 0x264c0a780490a06 0xcc0ab80490922 0x1b6c06a80170f4a 0x20ec4a0401f8062) (w 0x2ef40d1404d8606 0x13e402682df027a 0x1ec4248801f126e 0x89402482bd098a)) (q (w 0x86c3e686b901aa 0xe4019800502ae 0x1b6c3e780170f4a 0x22dc4e2401f8062) (w 0x1ec4248893709f2 0xaf421a8455098a 0x86c3e680490a96 0x5c3d28039000a)))) (q (q (q (w 0xb8c063404d8f9e 0x49c18183af078e 0x188c400882f03b6 0x1a4434b83b9029e) (w 0x24f41bf80430d36 0x354026801f16e6 0x1f043c086b9044a 0x152c3cb82bd0072)) (q (w 0x140ab821b0f9a 0x5c3d280330f9e 0x12425286db0062 0x9cc0988216803f) (w 0x19c1c78a1b0d96 0x86c01880410a6e 0x1436d803302ae 0x5c3d2801f0766))) (q (q (w 0x55c00f83b30096 0xc400b87a50066 0x115c022401f8db6 0x1e940188033003e) (w 0x245b04017802e 0x2401587be803f 0x7c00b402b802e 0x5c39686de803f)) (q (w 0x1408680f908d2 0xc409d80168063 0x5c00488e28063 0xce002810d01f2) (w 0xf4c31989470ce5 0xd1c23684d3086a 0x1fa01cc3b90692 0x2d9c1da834f0376))))))) (q (q (q (q (q (q (w 0x10dc21d8acb08d6 0x1944559803907c2 0x187430786270c7e 0xcc2d0801d091e) (w 0x2ac2df8991057a 0x184361866502e2 0xc4491815f00d6 0x1408683b90476)) (q (w 0x12fc00b80090f6e 0xee401882bd009e 0x76002810d00d6 0x5c00e813b0051) (w 0xce14487628063 0x7400b80090daa 0x7425f8030803b 0xf401384a2803b))) (q (q (w 0x5ac0be84e7004a 0x115c00c8a230216 0x2145d386df0d7e 0x16b41dc815f04d6) (w 0x740cd813b0dae 0x1408680170012 0x2c8c00b813b0052 0x5c004813b0daa)) (q (w 0x5c452802a8033 0x9425f8018804b 0x7c1fb810d00a2 0x740cd80170032) (w 0x7c00c4005800a 0x140048032803b 0x6425f8017003a 0x1ef200bc4c7000b)))) (q (q (q (w 0x14a436c401984aa 0x7e01087be803b 0x2e2d583fd0015 0x1ea2012c0210fa1) (w 0x2d243b540278042 0xae40168a7a8053 0xc00586d08057 0x1433686cf0daa)) (q (w 0xb414586dc805b 0xb600280210dbe 0x150c02882970db9 0x1b7a016c005005a) (w 0x12ec002802d0042 0xb600284c7000a 0xc617380b90c89 0xdd40c684351361))) (q (q (w 0x1a2430a82e70c8a 0x1e4a019c67f1002 0x8437a403980d6 0x1060f1802c807b) (w 0x9a021c28b0f35 0x3ac3cc40458516 0xa2c346404981ba 0xbda025c0050042)) (q (w 0x123428e821f0282 0xeb427486e1086a 0x1444009800d002a 0x1c642d5812b05ce) (w 0x1a3c01683f30096 0x2b6c010868d0082 0x560028205000a 0xf5a025c28b0009))))) (q (q (q (q (w 0x28ba00ac005002a 0x84021404d8106 0x10e01680050092 0x69c01e815700b5) (w 0x114002802d0096 0xf602080050086 0x342c483ad1511 0x2e0c0ab802f09f2)) (q (w 0x63406286f30962 0xd043228a65147a 0xcc30a85cb1002 0x8ec2a186890cfe) (w 0x2c012876b05ce 0xfcc002849115f2 0xff42be400b805a 0x172c2ad88bd055e))) (q (q (w 0x2adc34480e302da 0x150c00884e30192 0xf4005875f0f4e 0x10400284910086) (w 0x4ac003400b802a 0xfcc02587bd0b56 0x2c3cf801f0f22 0x132005c02d000a)) (q (w 0x169408883a708a6 0x6c00080048023 0x5ea00ac00b005a 0x11a41dc8551119a) (w 0x1a04410826b0042 0x1e6a00dc0050a86 0x150c010801b052e 0x6e00284a5002a)))) (q (q (q (w 0x2adc068801d0f1d 0x97411e816d0062 0xac23c80b50cb2 0xc0401c815d05ce) (w 0x188c33f80210036 0x208434485cb0c2a 0x129400a85430d02 0x129400a8003000a)) (q (w 0x158c346401b800a 0x14010815d0602 0x78c014401d8096 0xc00d802d003a) (w 0x5600284a5002a 0x150408389ff0329 0x542a186810fce 0x12ec00c401b800a))) (q (q (w 0x5600a801b000a 0x2a001c0050006 0xf4400280030976 0x472001c017002a) (w 0x412002c003013a 0xc0f3400b8006 0xc08b89a2802b 0x6943058520802f)) (q (w 0x14041c483910a92 0x22c5878b1b017a 0x33a00cc003039a 0x24524401b8006) (w 0x7e0018034803b 0xabc0d788190609 0x7e00184e3003e 0x64c012c18f0bb9)))))) (q (q (q (q (q (w 0x20843f3801f0306 0x1a2434082e70c46 0x1b2401085430dbe 0xc07b80c30db6) (w 0xc012893c803f 0x38c5ca8036804b 0x864505811309ca 0xc0e68af90922)) (q (w 0x254c046882c8053 0x11c4a088cb0d42 0x2b4c25984f90a0a 0xa40bf80870682) (w 0x52c25f87bb0922 0x151437880d703d6 0x1da43e7854b05ce 0x7c2348183098e))) (q (q (w 0x267407140298006 0x2adc0e685050316 0xc27183fd00aa 0x7c01484c7023a) (w 0x840a4811c8053 0xa6001801f0052 0x60c0468a110bb9 0xae00187e708d2)) (q (w 0x7c01484c70f2d 0xaa41b3803a8053 0xacc23a843f135e 0x235c23888bf057e) (w 0xb9c40c86bf060a 0x208434486230dae 0x20a433f88010d02 0x141409c402d8d0e)))) (q (q (q (w 0xac55484e300aa 0x12f436a8af9039a 0x175c354802d029a 0x150c34486810c46) (w 0x1b2436780210dbe 0x7c13180290db6 0x131c00f40298006 0x4fc0cf8b5e8057)) (q (w 0x2dbc12480ff0152 0x3c4838097010e 0xc0a582190266 0x19443f38018801f) (w 0x1ac25f8ac30f76 0xf443b480f90f9e 0x82c1a980228033 0x2c740458b1b035a))) (q (q (w 0x3c08e8003039a 0xfe400c86b902a2 0x1f3c36d8469003e 0xa41e8876901f2) (w 0xc10a800f8056 0xc0f3800e8033 0x3c00486d5097e 0x141402a400f8032)) (q (w 0x60c2d5801701c6 0x30a00cc003039a 0xc0bf401f8006 0xa600180f08047) (w 0x3f2015c00303e5 0xc10a402d8006 0xc6001811a805f 0x732019c0030305))))) (q (q (q (q (w 0xc10c40358006 0xe60018134806f 0x15201dc00301ed 0x29740e940038006) (w 0xf600f800f0da2 0x1b3c00080150db5 0x3c00f86d1007a 0xb44874001897e)) (q (w 0xff427c85050b0a 0x38a001c4e30006 0x3430b800b03fa 0xc426d84e515fa) (w 0x105c0f084f9070e 0xc019854b1432 0x19fc31187e71002 0x150c17386890d02))) (q (q (w 0xd457c87a5004e 0x1e7c0cd80090922 0x1a001c001001e 0x16ac1f9812b0032) (w 0x141407140078066 0x1b52005c0350062 0x24c00b800b000e 0xcc03584e30b56)) (q (w 0x6240118178800f 0xfcc06b84511172 0x131c00f400b95f2 0x297400587ba801b) (w 0x1f419f839a8017 0x48a00bc4550a06 0x141407180290142 0xd42488b73126e)))) (q (q (q (w 0x4f406284128033 0xe540c681ad0426 0x288400b84b1065e 0xdc00c850308aa) (w 0xb9c24883b902ae 0x1eec00f80110f9e 0x23ea00bc00b01d2 0x13fc05f866b0c52)) (q (w 0x20043eb89410886 0x24f411082230d22 0x5c14682c30ad2 0xee424982e7003e) (w 0x1f3c003800b021a 0x3a400087bb0022 0x1772005c00d0006 0x13e43f3803109b6))) (q (q (w 0xb9c2a18a190d02 0x2436d80110dbe 0x4003800b0daa 0xe9c01c40018006) (w 0x16ac0b4803f0026 0x1f9c01240038076 0xec001876b1042 0x29743b485430d02)) (q (w 0x131c000800f0ebe 0x3c3af8a5d0ed2 0x7400a40038002 0x400181750ed2) (w 0x3a43644003801e 0xc3b680210ed2 0x600780010ebe 0x1e26380038036))))))))) (q (w 0x1c00180050001 0x19b2000c0010056 0xe2638001003e 0x1b6c3d884c5003d) (w 0x54000c0030002 0x240178b608007 0x10006 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h12 h28 h32 h36 h42 h44 h46 h52 h58 h59 h64 h79 h92 h100 h106 h120 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2639506 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1131 21),Z2276,Z3547⟩,⟨(R Z349 u69 69),(R u92 Z1423 92),Z2479,Z3859⟩,⟨(R u79 Z647 79),(R u32 (R Z1627 u28 28) 32),(R u120 Z2837 120),Z3986⟩,⟨Z925,(R u37 Z1960 37),Z3211,Z4097⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1187 32),Z2369,Z3618⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),(R Z2592 u122 122),Z3882⟩,⟨Z719,(R u42 (R u36 Z1727 36) 42),(R u120 (R Z2908 u116 116) 120),Z4014⟩,⟨Z971,(R u36 Z2022 36),(R u120 Z3295 120),Z4135⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1248 57),Z2394,Z3719⟩,⟨Z499,(R u32 Z1515 32),(R u52 (R u36 Z2661 36) 52),(R Z3920 u12 12)⟩,⟨Z777,Z1811,Z3052,Z4034⟩,⟨(R u92 Z1017 92),(R u121 Z2102 121),Z3327,Z4156⟩⟩,⟨⟨(R Z191 u100 100),(R u92 Z1315 92),(R u79 Z2426 79),Z3800⟩,⟨Z554,(R u32 Z1554 32),(R Z2776 u56 56),Z3941⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),(R u121 Z3150 121),Z4057⟩,⟨(R u21 Z1080 21),Z2205,Z3471,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),(R u101 Z2307 101),Z3569⟩,⟨Z386,(R u92 Z1430 92),Z2485,Z3864⟩,⟨(R Z669 u69 69),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u120 Z2841 120),Z3997⟩,⟨Z929,(R u101 Z1985 101),(R (R Z3236 u59 59) u64 64),Z4101⟩⟩,⟨⟨(R u65 Z67 65),Z1214,(R Z2376 u106 106),Z3661⟩,⟨(R u42 Z466 42),(R u85 Z1490 85),Z2613,(R Z3895 u12 12)⟩,⟨Z723,(R (R Z1759 u100 100) u106 106),(R u57 Z2924 57),Z4018⟩,⟨Z981,Z2046,Z3302,Z4140⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1271 121),Z2411,Z3739⟩,⟨Z532,Z1532,(R (R u52 Z2669 52) u56 56),(R Z3924 u12 12)⟩,⟨(R (R Z799 u12 12) u15 15),(R u52 (R u36 Z1824 36) 52),Z3105,Z4041⟩,⟨(R u21 Z1050 21),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3337,Z4160⟩⟩,⟨⟨Z290,(R Z1339 u122 122),Z2435,Z3817⟩,⟨(R u92 Z594 92),(R u32 Z1562 32),(R u120 Z2793 120),Z3951⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1908 37),(R (R Z3180 u58 58) u64 64),Z4062⟩,⟨(R u85 Z1103 85),(R Z2219 u123 123),Z3495,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1159 85),(R u101 Z2316 101),Z3575⟩,⟨Z401,(R u92 Z1440 92),(R u121 Z2516 121),Z3873⟩,⟨Z702,(R u37 (R u1 Z1678 1) 37),Z2851,Z4001⟩,⟨Z944,(R u101 Z1995 101),(R Z3258 u123 123),Z4126⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1221 120),(R Z2380 u106 106),Z3670⟩,⟨(R u42 Z478 42),(R u32 Z1501 32),(R (R Z2642 u116 116) u123 123),Z3902⟩,⟨(R u79 Z765 79),(R u36 Z1770 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4025⟩,⟨Z985,(R u120 Z2053 120),Z3317,Z4145⟩⟩,⟨⟨Z139,Z1282,(R u79 Z2415 79),Z3759⟩,⟨Z542,Z1544,(R u37 (R u21 Z2720 21) 37),(R Z3931 u12 12)⟩,⟨(R u79 Z808 79),(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),Z4045⟩,⟨(R u85 Z1062 85),Z2170,Z3415,Z4167⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1364 u28 28) u59 59),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3825⟩,⟨(R u92 Z603 92),Z1592,Z2797,Z3958⟩,⟨Z897,(R u101 Z1934 101),Z3194,Z4084⟩,⟨(R u85 Z1107 85),Z2255,Z3506,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1169 85),Z2325,Z3613⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),Z2560,Z3878⟩,⟨Z706,(R u101 (R u65 Z1704 65) 101),(R u120 Z2893 120),Z4008⟩,⟨Z959,(R u101 Z2000 101),(R Z3263 u123 123),Z4131⟩⟩,⟨⟨(R u1 Z102 1),Z1235,Z2385,Z3713⟩,⟨Z488,(R u32 Z1511 32),(R u52 (R u36 Z2650 36) 52),Z3915⟩,⟨(R u79 Z773 79),Z1785,(R u121 Z2942 121),Z4029⟩,⟨(R u52 Z1002 52),(R u57 (R u42 Z2067 42) 57),Z3321,Z4149⟩⟩,⟨⟨Z178,(R (R Z1310 u28 28) u58 58),Z2420,Z3767⟩,⟨Z547,(R Z1548 u96 96),(R u101 (R u85 Z2746 85) 101),(R Z3935 u12 12)⟩,⟨Z818,(R u101 Z1892 101),(R u121 Z3137 121),Z4051⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2194 u44 44) u59 59),Z3430,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u92 Z1372 92),Z2466,Z3840⟩,⟨(R u92 Z611 92),(R u79 Z1598 79),Z2806,Z3982⟩,⟨Z906,(R u101 Z1939 101),(R Z3206 u122 122),Z4088⟩,⟨(R u85 Z1111 85),(R (R Z2270 u100 100) u106 106),Z3521,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1133 21),(R u37 Z2291 37),Z3563⟩,⟨Z353,(R u92 Z1424 92),Z2482,Z3860⟩,⟨(R u79 Z648 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u120 Z2838 120),Z3989⟩,⟨Z926,(R u37 Z1961 37),(R (R Z3232 u59 59) u64 64),Z4098⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1193 32),Z2370,Z3619⟩,⟨Z455,(R u85 Z1482 85),(R (R Z2593 u116 116) u122 122),Z3883⟩,⟨Z720,(R u42 Z1729 42),(R u120 Z2909 120),Z4015⟩,⟨Z972,(R u36 Z2024 36),Z3296,Z4136⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1251 57),Z2399,Z3722⟩,⟨Z502,(R u32 Z1516 32),(R u52 Z2662 52),(R Z3921 u12 12)⟩,⟨(R u32 Z791 32),(R Z1813 u100 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4036⟩,⟨(R u92 Z1020 92),(R u121 Z2106 121),Z3328,Z4157⟩⟩,⟨⟨Z284,(R u92 Z1316 92),(R u79 Z2427 79),Z3810⟩,⟨(R u79 Z555 79),(R u32 Z1557 32),(R u120 Z2790 120),Z3943⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),Z3155,Z4058⟩,⟨(R u21 Z1081 21),Z2207,Z3475,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1156 85),(R u101 Z2310 101),Z3570⟩,⟨Z389,(R u92 Z1434 92),Z2486,Z3866⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),(R u120 Z2842 120),Z3998⟩,⟨Z930,(R u101 Z1986 101),Z3240,Z4102⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1215 120),(R Z2377 u106 106),Z3663⟩,⟨(R u42 Z469 42),(R u85 Z1493 85),Z2636,Z3896⟩,⟨(R u79 Z751 79),(R (R Z1760 u100 100) u106 106),(R u57 Z2925 57),Z4020⟩,⟨Z982,(R u120 Z2047 120),(R u120 Z3304 120),Z4141⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1274 121),(R u79 Z2412 79),Z3752⟩,⟨(R (R Z533 u12 12) u15 15),Z1533,(R u37 (R u21 Z2710 21) 37),(R Z3926 u12 12)⟩,⟨(R u79 Z804 79),(R u52 (R u36 Z1828 36) 52),(R u57 Z3106 57),Z4042⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3339,Z4161⟩⟩,⟨⟨Z291,Z1341,Z2444,Z3820⟩,⟨(R u92 Z597 92),Z1566,(R u120 Z2794 120),Z3952⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4063⟩,⟨(R u85 Z1104 85),(R Z2220 u123 123),Z3500,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1166 85),(R u101 Z2317 101),Z3578⟩,⟨Z403,(R (R u92 Z1441 92) u96 96),Z2541,Z3874⟩,⟨Z703,(R u101 (R u65 Z1692 65) 101),(R u120 Z2887 120),Z4002⟩,⟨Z945,(R u101 Z1996 101),(R Z3259 u123 123),Z4127⟩⟩,⟨⟨Z87,(R u120 Z1224 120),(R Z2381 u106 106),Z3707⟩,⟨(R u42 Z479 42),(R u32 Z1503 32),(R (R Z2644 u116 116) u123 123),Z3908⟩,⟨(R u79 Z766 79),(R u36 Z1773 36),(R u121 Z2939 121),Z4026⟩,⟨Z988,(R u120 Z2057 120),Z3318,Z4146⟩⟩,⟨⟨Z172,Z1288,Z2416,Z3762⟩,⟨(R u79 Z543 79),Z1545,(R u101 (R u85 Z2736 85) 101),(R Z3932 u12 12)⟩,⟨(R u79 Z810 79),(R u101 Z1889 101),(R u57 Z3118 57),Z4047⟩,⟨(R u85 Z1064 85),Z2188,Z3420,(R u85 Z1064 85)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1365 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3833⟩,⟨(R u92 Z605 92),(R u79 Z1595 79),Z2798,Z3959⟩,⟨Z898,(R u101 Z1936 101),Z3200,Z4085⟩,⟨(R u85 Z1108 85),Z2256,Z3508,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1170 85),Z2358,Z3614⟩,⟨(R u1 Z411 1),(R u21 Z1456 21),(R (R Z2588 u116 116) u122 122),Z3879⟩,⟨Z707,Z1712,(R u120 Z2905 120),Z4011⟩,⟨Z968,Z2009,Z3291,Z4132⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1239 57),Z2387,Z3715⟩,⟨Z491,(R u32 Z1512 32),(R u52 (R u36 Z2655 36) 52),Z3916⟩,⟨(R u79 Z774 79),Z1808,(R u121 Z2943 121),Z4031⟩,⟨(R u52 Z1005 52),(R u57 (R u42 Z2070 42) 57),Z3322,Z4151⟩⟩,⟨⟨Z179,(R (R Z1311 u28 28) u58 58),(R u79 Z2421 79),Z3769⟩,⟨Z548,(R Z1549 u96 96),Z2753,(R Z3937 u12 12)⟩,⟨Z821,(R u101 Z1894 101),(R u121 Z3138 121),Z4052⟩,⟨Z1076,(R (R Z2195 u44 44) u59 59),Z3441,Z1076⟩⟩,⟨⟨(R u79 Z343 79),(R u92 Z1375 92),Z2472,Z3841⟩,⟨Z613,(R u79 Z1599 79),Z2823,Z3983⟩,⟨Z921,(R u101 Z1940 101),(R Z3207 u122 122),Z4089⟩,⟨(R u85 Z1112 85),(R (R Z2271 u100 100) u106 106),Z3524,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1140 21),(R Z2299 u46 46),Z3564⟩,⟨Z370,(R u92 Z1428 92),Z2483,Z3861⟩,⟨Z651,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u120 Z2839 120),Z3991⟩,⟨Z927,(R u37 Z1970 37),(R (R Z3233 u59 59) u64 64),Z4099⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1199 32),Z2371,Z3620⟩,⟨Z459,(R u85 Z1487 85),Z2594,Z3885⟩,⟨Z721,(R u42 Z1732 42),(R u120 (R Z2910 u116 116) 120),Z4016⟩,⟨Z979,(R u36 Z2029 36),(R u120 Z3298 120),Z4138⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1265 121),(R Z2408 u15 15),Z3733⟩,⟨Z512,Z1518,(R u52 (R u36 Z2663 36) 52),(R Z3922 u12 12)⟩,⟨(R u32 Z793 32),(R Z1814 u100 100),(R u92 Z3097 92),Z4037⟩,⟨(R u92 Z1029 92),(R Z2112 u106 106),Z3331,Z4158⟩⟩,⟨⟨Z287,(R u92 Z1325 92),(R u79 Z2428 79),Z3813⟩,⟨(R u79 Z556 79),(R u32 Z1558 32),(R u120 Z2791 120),Z3944⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,Z3158,Z4059⟩,⟨(R u21 Z1083 21),Z2214,Z3488,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1157 85),(R u101 Z2311 101),Z3572⟩,⟨Z397,(R u92 Z1435 92),Z2487,Z3868⟩,⟨Z677,(R u37 (R u1 Z1672 1) 37),Z2849,Z3999⟩,⟨Z936,(R u101 Z1987 101),Z3251,Z4124⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1218 120),(R Z2378 u106 106),Z3665⟩,⟨Z476,Z1496,Z2639,Z3900⟩,⟨(R u79 Z754 79),(R (R Z1762 u100 100) u106 106),(R u57 Z2927 57),Z4021⟩,⟨Z983,(R u120 Z2051 120),(R u120 Z3307 120),Z4142⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1277 121),Z2413,Z3756⟩,⟨(R (R Z534 u12 12) u15 15),Z1536,(R u37 (R u21 Z2716 21) 37),(R Z3927 u12 12)⟩,⟨(R u79 Z805 79),(R u52 (R u36 Z1830 36) 52),(R u57 Z3111 57),Z4043⟩,⟨(R u85 Z1060 85),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3341,Z4165⟩⟩,⟨⟨Z293,Z1353,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3821⟩,⟨Z600,Z1571,(R u120 Z2795 120),Z3953⟩,⟨Z883,(R u101 Z1932 101),(R (R Z3183 u46 46) u58 58),Z4064⟩,⟨(R u85 Z1105 85),(R Z2221 u123 123),Z3501,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1167 85),(R u101 Z2320 101),Z3579⟩,⟨Z404,(R (R u92 Z1442 92) u96 96),(R u52 Z2542 52),Z3875⟩,⟨Z704,(R u101 (R u65 Z1698 65) 101),(R u120 Z2888 120),Z4003⟩,⟨Z954,(R u101 Z1997 101),(R Z3260 u123 123),Z4128⟩⟩,⟨⟨Z88,(R u120 Z1227 120),Z2382,Z3708⟩,⟨(R Z480 u12 12),(R u32 Z1504 32),(R (R Z2645 u116 116) u123 123),Z3910⟩,⟨(R u79 Z771 79),(R u36 Z1774 36),(R u121 Z2940 121),Z4027⟩,⟨Z989,(R Z2059 u100 100),Z3319,Z4147⟩⟩,⟨⟨Z173,Z1294,(R u79 Z2417 79),Z3763⟩,⟨(R u79 Z544 79),Z1546,(R u101 (R u85 Z2742 85) 101),(R Z3933 u12 12)⟩,⟨Z814,(R u101 Z1890 101),Z3129,Z4048⟩,⟨(R u85 Z1066 85),(R (R Z2191 u44 44) u59 59),Z3424,(R u85 Z1066 85)⟩⟩,⟨⟨Z333,(R (R Z1366 u28 28) u59 59),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3835⟩,⟨(R u92 Z607 92),(R u79 Z1596 79),Z2799,Z3960⟩,⟨Z901,(R u101 Z1937 101),Z3204,Z4086⟩,⟨(R u85 Z1109 85),Z2259,Z3517,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1171 85),Z2359,Z3615⟩,⟨(R u65 Z434 65),Z1470,(R (R Z2589 u116 116) u122 122),Z3880⟩,⟨Z717,(R u42 (R u36 Z1723 36) 42),(R u120 (R Z2906 u116 116) 120),Z4012⟩,⟨Z969,Z2011,(R u120 Z3292 120),Z4133⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1242 57),Z2388,Z3716⟩,⟨Z496,(R u32 Z1513 32),(R u52 Z2656 52),Z3917⟩,⟨(R u79 Z775 79),Z1809,(R u121 Z2944 121),Z4032⟩,⟨(R u52 Z1008 52),(R u57 (R u42 Z2074 42) 57),Z3323,Z4152⟩⟩,⟨⟨Z181,(R (R Z1312 u28 28) u58 58),(R u79 Z2424 79),Z3773⟩,⟨(R u79 Z550 79),(R Z1552 u96 96),Z2770,(R Z3938 u12 12)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R u121 Z3143 121),Z4055⟩,⟨(R u21 Z1077 21),Z2198,Z3443,(R u21 Z1077 21)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1393 u123 123),Z2474,Z3854⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1601 u96 96),Z2824,Z3984⟩,⟨Z922,(R u101 Z1941 101),(R Z3209 u122 122),Z4090⟩,⟨Z1129,(R (R Z2273 u100 100) u106 106),Z3525,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),(R u101 Z2304 101),Z3566⟩,⟨Z383,(R u92 Z1429 92),Z2484,Z3863⟩,⟨(R u79 Z657 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u120 Z2840 120),Z3992⟩,⟨Z928,(R u37 Z1972 37),(R (R Z3234 u59 59) u64 64),Z4100⟩⟩,⟨⟨(R u65 Z65 65),(R Z1205 u56 56),Z2375,Z3653⟩,⟨Z465,(R u85 Z1488 85),(R u52 Z2604 52),Z3886⟩,⟨Z722,Z1757,(R u120 (R Z2911 u116 116) 120),Z4017⟩,⟨Z980,(R u120 Z2045 120),(R u120 Z3301 120),Z4139⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1268 121),Z2409,Z3735⟩,⟨Z528,Z1519,(R u52 (R u36 Z2667 36) 52),(R Z3923 u12 12)⟩,⟨(R u32 Z797 32),(R u52 (R u36 Z1821 36) 52),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4040⟩,⟨(R Z1038 u116 116),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3333,Z4159⟩⟩,⟨⟨Z288,(R u92 Z1328 92),Z2429,Z3816⟩,⟨(R u79 Z557 79),(R u32 Z1560 32),(R u120 Z2792 120),Z3945⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4060⟩,⟨(R u21 Z1085 21),(R Z2217 u123 123),Z3491,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1158 85),(R u101 Z2313 101),Z3574⟩,⟨Z400,(R u92 Z1436 92),Z2511,Z3872⟩,⟨Z683,(R u37 (R u1 Z1677 1) 37),Z2850,Z4000⟩,⟨Z941,(R u101 Z1988 101),Z3252,Z4125⟩⟩,⟨⟨(R u65 Z70 65),Z1220,Z2379,Z3668⟩,⟨(R u42 Z477 42),Z1500,(R (R Z2641 u116 116) u123 123),Z3901⟩,⟨(R u79 Z764 79),Z1765,(R u57 Z2928 57),Z4024⟩,⟨Z984,Z2052,(R Z3313 u96 96),Z4143⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1280 121),Z2414,Z3758⟩,⟨(R u79 Z539 79),Z1543,(R u37 (R u21 Z2719 21) 37),(R Z3930 u12 12)⟩,⟨(R u79 Z807 79),(R (R u36 Z1840 36) u44 44),(R u57 Z3112 57),Z4044⟩,⟨(R u85 Z1061 85),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3412,Z4166⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1363 u28 28) u59 59),(R (R Z2457 u44 44) u46 46),Z3823⟩,⟨(R u92 Z601 92),(R u79 Z1591 79),Z2796,Z3954⟩,⟨Z894,(R u101 Z1933 101),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4083⟩,⟨(R u85 Z1106 85),(R Z2222 u123 123),Z3505,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1168 85),(R u101 Z2322 101),Z3589⟩,⟨Z405,(R (R u92 Z1446 92) u96 96),(R u52 Z2545 52),Z3876⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),(R u120 Z2889 120),Z4004⟩,⟨Z956,(R u101 Z1998 101),(R Z3262 u123 123),Z4130⟩⟩,⟨⟨(R u1 Z90 1),(R Z1229 u96 96),Z2383,Z3710⟩,⟨Z486,Z1507,(R u52 Z2649 52),Z3911⟩,⟨(R u79 Z772 79),Z1782,(R u121 Z2941 121),Z4028⟩,⟨Z990,Z2064,Z3320,Z4148⟩⟩,⟨⟨Z175,Z1305,(R u79 Z2418 79),Z3764⟩,⟨(R u79 Z545 79),(R Z1547 u96 96),(R u101 (R u85 Z2745 85) 101),(R Z3934 u12 12)⟩,⟨Z816,(R u101 Z1891 101),(R u121 Z3132 121),Z4049⟩,⟨(R u85 Z1068 85),(R (R Z2193 u44 44) u59 59),Z3427,(R u85 Z1068 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u92 Z1369 92),Z2462,Z3837⟩,⟨(R u92 Z610 92),Z1597,Z2804,Z3981⟩,⟨Z903,(R u101 Z1938 101),(R Z3205 u122 122),Z4087⟩,⟨(R u85 Z1110 85),Z2268,Z3519,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1182,Z2365,Z3616⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),(R (R Z2591 u116 116) u122 122),Z3881⟩,⟨Z718,(R u42 (R u36 Z1726 36) 42),(R u120 (R Z2907 u116 116) 120),Z4013⟩,⟨Z970,(R u36 Z2016 36),Z3293,Z4134⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1245 57),Z2390,Z3718⟩,⟨Z497,(R u32 Z1514 32),(R u52 (R u36 Z2657 36) 52),(R Z3918 u12 12)⟩,⟨(R u79 Z776 79),Z1810,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4033⟩,⟨(R Z1010 u28 28),(R u57 Z2080 57),Z3325,Z4153⟩⟩,⟨⟨Z184,(R (R Z1314 u28 28) u58 58),Z2425,Z3774⟩,⟨(R u79 Z551 79),Z1553,Z2771,(R Z3939 u12 12)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R u121 Z3144 121),Z4056⟩,⟨(R u21 Z1078 21),Z2201,Z3447,(R u21 Z1078 21)⟩⟩,⟨⟨(R u79 Z346 79),(R u92 Z1422 92),Z2475,Z3858⟩,⟨(R u79 Z645 79),(R u32 Z1609 32),(R Z2829 u56 56),Z3985⟩,⟨Z924,Z1958,(R Z3210 u122 122),Z4091⟩,⟨(R u21 Z1130 21),(R (R Z2275 u100 100) u106 106),Z3545,(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
