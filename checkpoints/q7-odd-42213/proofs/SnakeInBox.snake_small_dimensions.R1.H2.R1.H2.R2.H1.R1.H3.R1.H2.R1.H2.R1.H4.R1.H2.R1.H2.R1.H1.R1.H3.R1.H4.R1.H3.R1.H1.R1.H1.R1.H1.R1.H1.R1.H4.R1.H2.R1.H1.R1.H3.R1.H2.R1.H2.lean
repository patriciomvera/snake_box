import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (lf 57349) (lf 16711622837) (lf 1153045214564941984) (lf 3260743)) (node (lf 1243039678052057092) (lf 55531042021381) (lf 15638241449) (lf 15436316774)) (node (lf 125905692565637) (lf 6376005711) (lf 1859763) (lf 15033172035)) (node (lf 4228259887) (lf 14698569883) (lf 141304224751841) (lf 4228259887))) (node (node (lf 13221568645) (lf 8389107771) (lf 486445941139456068) (lf 3162463)) (node (lf 1564833) (lf 56630151012359) (lf 8389501005) (lf 15436374118)) (node (lf 127005338443943) (lf 53331750412305) (lf 8523849851) (lf 125358553464916)) (node (lf 3288719401) (lf 139103053766869) (lf 3293449) (lf 3288719401))) (node (node (lf 11342585993) (lf 1135011022429847708) (lf 61029808136231) (lf 3342703)) (node (lf 15100813457) (lf 745549) (lf 69826438291535) (lf 15771959336)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 68727664902204) (lf 126458870415456)) (node (lf 1466419) (lf 9298154428528259072156) (lf 3195173) (lf 1466419))) (node (node (lf 13892968591) (lf 4161241136) (lf 57731273498665) (lf 123154966773776)) (node (lf 29139809902597) (lf 7315529805) (lf 59380607877168) (lf 139650057355316)) (node (lf 7315267629) (lf 14765695172) (lf 69827176546398) (lf 139653412798566)) (node (lf 29140413874196) (lf 17114603743) (lf 3277107) (lf 29140413874196)))) (node (node (node (lf 1335429) (lf 4094124083) (lf 1859683) (lf 3195211)) (node (lf 155035032051730) (lf 15369609413) (lf 893035) (lf 16912711804)) (node (lf 8412526037914533249156) (lf 7449862223) (lf 16712130791) (lf 876611)) (node (lf 7449600047) (lf 68725987057755) (lf 141304157634784) (lf 7449600047))) (node (node (lf 882795696314450053) (lf 8389107757) (lf 128108474179749) (lf 3318163)) (node (lf 1826971) (lf 15503843527) (lf 110016824868412175078228012) (lf 16912769148)) (node (lf 26940786663461) (lf 12396644407632502292496) (lf 8523833403) (lf 136353669906516)) (node (lf 26941055115281) (lf 139103322218709) (lf 3277077) (lf 26941055115281))) (node (node (lf 86321394720901) (lf 4228309039) (lf 128108608413863) (lf 3219847)) (node (lf 15100813457) (lf 876635) (lf 140203773452463) (lf 12080037940)) (node (lf 10994736881380318609442) (lf 119860996235458) (lf 141304224653533) (lf 138553498501216)) (node (lf 3959873587) (lf 69825498701915) (lf 3326245) (lf 3959873587))) (node (node (lf 44533509398537) (lf 4026925088) (lf 8121032805) (lf 136349106503696)) (node (lf 55528894275589) (lf 7315628109) (lf 811091) (lf 15033172022)) (node (lf 3984766962290204639244) (lf 6308945990) (lf 141304358985967) (lf 16913358972)) (node (lf 846777897163571364) (lf 53332690051153) (lf 3326269) (lf 846777897163571364)))) (node (node (node (lf 1409359877) (lf 8254906427) (lf 8634112179769926238370) (lf 3342667)) (node (lf 14698373275) (lf 15369543813) (lf 1941739) (lf 442403)) (node (lf 30239321546759) (lf 14966972615) (lf 136905775456441) (lf 16643981379)) (node (lf 16040468655) (lf 68725987057741) (lf 3227907) (lf 16040468655))) (node (node (lf 1122313) (lf 139100906021045) (lf 1044961022799544484) (lf 3228003)) (node (lf 1318945) (lf 15638077637) (lf 1067481769849749676) (lf 11274838056)) (node (lf 468400752277356552) (lf 15101206733) (lf 16980598971) (lf 15301640278)) (node (lf 3288670225) (lf 139103322218653) (lf 3277083) (lf 3288670225))) (node (node (lf 95118293049477) (lf 69823216672815) (lf 9076870068535266394278) (lf 10470162448)) (node (lf 811043) (lf 1794253) (lf 1144045712696787118) (lf 12080300084)) (node (lf 1433763) (lf 50583239802900) (lf 1153060609606910172) (lf 15772450916)) (node (lf 12550840499) (lf 69825364451415) (lf 3326247) (lf 12550840499))) (node (node (lf 7674638256168252850312) (lf 680003) (lf 136904835916005) (lf 11275567144)) (node (lf 99517413531813) (lf 14832738501) (lf 2056439) (lf 1925174)) (node (lf 15906250925) (lf 6241869851) (lf 9445881521099734106302) (lf 139654620758136)) (node (lf 103366442524836) (lf 53332622934096) (lf 3178821) (lf 103366442524836)))) (node (node (node (lf 4630683653) (lf 16845856923) (lf 55531981545509) (lf 3244381)) (node (lf 990895282853224602) (lf 125908377182341) (lf 1941613) (lf 14228414548)) (node (lf 56628540137479) (lf 16040714383) (lf 140754200477880) (lf 17046683715)) (node (lf 16040583343) (lf 12839492372788973043788) (lf 3350935) (lf 16040583343))) (node (node (lf 9731907717) (lf 139100905971869) (lf 61029942616135) (lf 3342701)) (node (lf 10805813393) (lf 127556637982856) (lf 7449927759) (lf 123156577386536)) (node (lf 8560118009301034123428) (lf 1008921229322190992) (lf 2072701) (lf 16643981398)) (node (lf 97318524493969) (lf 139103053652125) (lf 3211553) (lf 97318524493969))) (node (node (lf 918828892453732493) (lf 4228358193) (lf 9076870067985174806694) (lf 9664118800)) (node (lf 1859747) (lf 1053962173398220994) (lf 60480388137040) (lf 12080472116)) (node (lf 1053944579064430754) (lf 120960574963908) (lf 1153060608667254972) (lf 15435915366)) (node (lf 29140480991253) (lf 140202833862875) (lf 3260715) (lf 29140480991253))) (node (node (lf 369322658980069395) (lf 1728707) (lf 136904835915945) (lf 14228357204)) (node (lf 125906229469349) (lf 15906480269) (lf 2056419) (lf 14227767363)) (node (lf 15906349229) (lf 4501428942933745877018) (lf 9408965512754617893054) (lf 15906349229)) (node (lf 3691397158) (lf 141302345474257) (lf 3342661) (lf 3691397158))))) (node (node (node (node (lf 155653) (lf 16711622825) (lf 9445746397716005126304) (lf 3293511)) (node (lf 1243039680132456452) (lf 11953868503918561476612) (lf 16712016041) (lf 1278059)) (node (lf 125906229436549) (lf 7449747535) (lf 1728691) (lf 15033983072)) (node (lf 7449485359) (lf 9224371956933029675162) (lf 141304291885304) (lf 7449485359))) (node (node (lf 11074117765) (lf 68723570860085) (lf 486445941139456036) (lf 3211615)) (node (lf 1826977) (lf 56630687883271) (lf 8389500973) (lf 1335403)) (node (lf 95668787273890) (lf 6510223437) (lf 8389615707) (lf 126458065109076)) (node (lf 26941189333009) (lf 121510733455517) (lf 3326217) (lf 26941189333009))) (node (node (lf 1187977) (lf 1564735) (lf 495453140528414790) (lf 3252619)) (node (lf 10805813393) (lf 876621) (lf 69826438291503) (lf 136350717116456)) (node (lf 385069) (lf 6107619411) (lf 68727664771132) (lf 15033262176)) (node (lf 3691421747) (lf 9298167940976408625308) (lf 3227941) (lf 3691421747))) (node (node (lf 113261375783055) (lf 4161241120) (lf 8121032807) (lf 125353990062096)) (node (lf 55528894308389) (lf 6241755205) (lf 1007715) (lf 1597494)) (node (lf 4094009381) (lf 51682885648454) (lf 69827176546366) (lf 16643981419)) (node (lf 32988905898004) (lf 17114587355) (lf 3309875) (lf 32988905898004)))) (node (node (node (lf 1597573) (lf 8254890043) (lf 6913040483) (lf 3244363)) (node (lf 155037179789339) (lf 13758931077) (lf 909419) (lf 17046929534)) (node (lf 1368103) (lf 14027448519) (lf 17114783975) (lf 1925187)) (node (lf 11879702695) (lf 68725718605909) (lf 3162371) (lf 11879702695))) (node (node (lf 2617319431) (lf 68723570810925) (lf 130307497435301) (lf 3342687)) (node (lf 1564815) (lf 126457663250626) (lf 139104127590605) (lf 17046986878)) (node (lf 468400752277372964) (lf 15101206735) (lf 114248139091603012690067514) (lf 138552693194836)) (node (lf 3288703017) (lf 123709890928797) (lf 3293461) (lf 3288703017))) (node (node (lf 112709673787525) (lf 8523341879) (lf 127008828350631) (lf 3277179)) (node (lf 303139) (lf 12175328519692063703106) (lf 131407143362735) (lf 12080144436)) (node (lf 1433773) (lf 1744981) (lf 141304224653501) (lf 139653010145376)) (node (lf 3691405331) (lf 53332690001999) (lf 3211559) (lf 3691405331))) (node (node (lf 6493974569610265067656) (lf 1597507) (lf 7047258153) (lf 138548129792016)) (node (lf 88255274378863047984037892) (lf 14027432133) (lf 811059) (lf 15301640246)) (node (lf 11879686309) (lf 1794139) (lf 141304358887615) (lf 17046683755)) (node (lf 103366442524850) (lf 53332690051105) (lf 3277119) (lf 103366442524850)))) (node (node (node (lf 2483101701) (lf 12819341499) (lf 1876069) (lf 3178833)) (node (lf 103914386186381) (lf 125908377247941) (lf 1958123) (lf 1335350)) (node (lf 56628540153895) (lf 16040714439) (lf 141303956185273) (lf 16644595832)) (node (lf 12819226791) (lf 68725718556749) (lf 3252619) (lf 12819226791))) (node (node (lf 22541129293829) (lf 139100906021021) (lf 1062975421309026468) (lf 3309923)) (node (lf 6509830161) (lf 127557309087940) (lf 1135037413930401964) (lf 13087604776)) (node (lf 101716705222823) (lf 14027432081) (lf 17114816731) (lf 15435874390)) (node (lf 401449) (lf 139103053717709) (lf 3293467) (lf 401449))) (node (node (lf 112710479093893) (lf 11732696719070832541742) (lf 8781695141208057757862) (lf 10939924496)) (node (lf 1351843) (lf 1695939) (lf 7449976913) (lf 123157382692916)) (node (lf 1532079) (lf 46734747664404) (lf 1153060609606910140) (lf 136354743648356)) (node (lf 102266662445218) (lf 69825364418639) (lf 3162411) (lf 102266662445218))) (node (node (lf 7674638256168252833928) (lf 811075) (lf 15638257893) (lf 12080873524)) (node (lf 95119098552453) (lf 15906480325) (lf 2023651) (lf 16643981366)) (node (lf 12684992677) (lf 6376087635) (lf 9445881521099733975230) (lf 139654889193596)) (node (lf 34638307680295) (lf 53332622934048) (lf 3227973) (lf 34638307680295)))) (node (node (node (lf 4630814725) (lf 9224227824150620029082) (lf 59930430971973) (lf 3277149)) (node (lf 8117414157133615939724) (lf 8412670172895966150788) (lf 8389501029) (lf 1335382)) (node (lf 88858040197222780681601030) (lf 8781650092566125265038) (lf 136905708339384) (lf 17047249022)) (node (lf 16040452239) (lf 123709890978005) (lf 3178761) (lf 16040452239))) (node (node (lf 11342520453) (lf 139100905906333) (lf 57731273252903) (lf 3211631)) (node (lf 15100813469) (lf 127557309087880) (lf 7449927727) (lf 125355600674856)) (node (lf 8560081976655523119240) (lf 1728595) (lf 68727732019293) (lf 16912449622)) (node (lf 97318390276241) (lf 9298167940976811344076) (lf 3244321) (lf 97318390276241))) (node (node (lf 918828892453707908) (lf 4228358177) (lf 1908841) (lf 13087408144)) (node (lf 1351717) (lf 1679437) (lf 60480388137008) (lf 15772057652)) (node (lf 1417261) (lf 14765695186) (lf 2089087) (lf 15772467302)) (node (lf 33538661720085) (lf 15101321435) (lf 3309867) (lf 33538661720085))) (node (node (lf 46732801122323) (lf 1859779) (lf 15638257833) (lf 1278038)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 2056403) (lf 14228676692)) (node (lf 15906218125) (lf 14967087323) (lf 141304359002361) (lf 15906218125)) (node (lf 4161200166) (lf 141302345474209) (lf 3162439) (lf 4161200166))))) (node (node (node (node (lf 155655) (lf 136351858458792) (lf 1153045214564843680) (lf 3342663)) (node (lf 1515657) (lf 11953940561512599404548) (lf 1117020816129425576) (lf 1925276)) (node (lf 6641602578041397330052) (lf 6375989319) (lf 1126035161941164210) (lf 15302418532)) (node (lf 4228243495) (lf 1810525) (lf 141304291885280) (lf 4228243495))) (node (node (lf 13221601413) (lf 4094074925) (lf 468429893160960036) (lf 3277151)) (node (lf 1269903) (lf 12027664488512300269574) (lf 68726792429645) (lf 1925283)) (node (lf 126455515504802) (lf 53331750395921) (lf 8389615675) (lf 14227955796)) (node (lf 401455) (lf 139103053766813) (lf 3178773) (lf 401455))) (node (node (lf 11342585993) (lf 4228341815) (lf 495453140528414758) (lf 3187075)) (node (lf 15100813469) (lf 745551) (lf 110621361574202983892762670) (lf 138549740404776)) (node (lf 483373) (lf 5839151123) (lf 563017030879117372) (lf 15772418144)) (node (lf 3959857203) (lf 1826911) (lf 3260709) (lf 3959857203))) (node (node (lf 1187857) (lf 34088887386144) (lf 7047274537) (lf 126453501706256)) (node (lf 55528088969221) (lf 7315497029) (lf 1007699) (lf 14227767350)) (node (lf 7315234853) (lf 6308946002) (lf 69827176415294) (lf 16644923512)) (node (lf 103915996995749) (lf 17114587343) (lf 3178813) (lf 103915996995749)))) (node (node (node (lf 13020446852) (lf 4228341811) (lf 106993846205060452603936802) (lf 3260747)) (node (lf 12550643867) (lf 15369674949) (lf 876643) (lf 11275624488)) (node (lf 30239724216359) (lf 14966989007) (lf 2039929) (lf 1597547)) (node (lf 12819243183) (lf 53332555767885) (lf 3187075) (lf 12819243183))) (node (node (lf 4764803079) (lf 11658900734477227950124) (lf 1062977070778040516) (lf 3162467)) (node (lf 1827007) (lf 14027382981) (lf 139104127590573) (lf 98967321215016)) (node (lf 468396903785332744) (lf 14027448465) (lf 17114833147) (lf 139652204838996)) (node (lf 3288702993) (lf 139103322218701) (lf 3326229) (lf 3288702993))) (node (node (lf 95118293082253) (lf 8523341871) (lf 131407143297191) (lf 3309947)) (node (lf 319523) (lf 1695949) (lf 140203773255855) (lf 13087703092)) (node (lf 1417379) (lf 51132995510293) (lf 141304224522429) (lf 126459138850916)) (node (lf 3959840787) (lf 69825498701911) (lf 3227943) (lf 3959840787))) (node (node (lf 7674566190327676371080) (lf 565315) (lf 66527500738601) (lf 139647641436176)) (node (lf 88255274414891845003001860) (lf 14832771277) (lf 679987) (lf 15435874358)) (node (lf 12685025453) (lf 6376104027) (lf 141304358756543) (lf 17047576702)) (node (lf 101167217918116) (lf 53332689952801) (lf 3326271) (lf 101167217918116)))) (node (node (node (lf 4630585349) (lf 12685107355) (lf 59930162520133) (lf 3244369)) (node (lf 846764701413228684) (lf 117111747289221) (lf 1925347) (lf 1335363)) (node (lf 56627600613383) (lf 13893165199) (lf 140754200477928) (lf 16912449603)) (node (lf 11745419407) (lf 12839366271999406669900) (lf 3293443) (lf 11745419407))) (node (node (lf 1188959098322862084) (lf 103915996946589) (lf 1062977070777794724) (lf 3342691)) (node (lf 158336117121040) (lf 114362498449544) (lf 1957999) (lf 116559507521576)) (node (lf 128105521160359) (lf 123709085556881) (lf 17114816699) (lf 876630)) (node (lf 3288670225) (lf 121510330736797) (lf 3326235) (lf 3288670225))) (node (node (lf 112711552966797) (lf 17114325179) (lf 9076843046387410583718) (lf 92368640737296)) (node (lf 1368227) (lf 1794255) (lf 7449976881) (lf 125356405981236)) (node (lf 1925295) (lf 50583239688212) (lf 1153060609606779068) (lf 138553766936676)) (node (lf 1482805) (lf 12913153249393756520526) (lf 3195179) (lf 1482805))) (node (node (lf 3422724115) (lf 1614019) (lf 128108608659625) (lf 1278006)) (node (lf 125905692598437) (lf 13758931085) (lf 2023635) (lf 16912449590)) (node (lf 11611185293) (lf 8255168603) (lf 9445881521099197104318) (lf 11611185293)) (node (lf 34088551858214) (lf 53332622835744) (lf 3260741) (lf 34088551858214)))) (node (node (node (lf 9463472261) (lf 1548349) (lf 57731139018789) (lf 3293533)) (node (lf 990895282651873420) (lf 1630279) (lf 7315693645) (lf 15033720928)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 140754200363192) (lf 14227783764)) (node (lf 8781505959783715618958) (lf 139103322218715) (lf 3211529) (lf 8781505959783715618958))) (node (node (lf 1122437) (lf 851282596235411612) (lf 61029808365639) (lf 3285391)) (node (lf 1319057) (lf 127557309071496) (lf 8523735119) (lf 126455112319016)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 68727732019261) (lf 17046683734)) (node (lf 97318457409704) (lf 9298167940976811344028) (lf 3326241) (lf 97318457409704))) (node (node (lf 11745239183) (lf 4228259873) (lf 7047274597) (lf 116557896908816)) (node (lf 29140078370853) (lf 5436448837) (lf 60480387940400) (lf 136351522422836)) (node (lf 3288703013) (lf 14295908548) (lf 69827243532351) (lf 136354877866086)) (node (lf 32988906012708) (lf 140202833862863) (lf 3326251) (lf 32988906012708))) (node (node (lf 46732801122309) (lf 1613893) (lf 16712016101) (lf 15033663584)) (node (lf 99517413499013) (lf 1695823) (lf 2056371) (lf 704579)) (node (lf 1433647) (lf 16846135515) (lf 141304359002337) (lf 1433647)) (node (lf 12416622761) (lf 1153045214564942032) (lf 3211591) (lf 12416622761))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228358203) (lf 1153045214430625952) (lf 3162443)) (node (lf 12349341832) (lf 14295867589) (lf 1925227) (lf 16644276344)) (node (lf 8412490009117514285188) (lf 7449731143) (lf 17114800375) (lf 15436636262)) (node (lf 7449468967) (lf 53332555817045) (lf 141304291852512) (lf 7449468967))) (node (node (lf 13221798021) (lf 8389107765) (lf 486445941139210276) (lf 3293535)) (node (lf 1564827) (lf 12027736546106338197510) (lf 68726792429613) (lf 16644333688)) (node (lf 1384489) (lf 6510223377) (lf 8523833435) (lf 15772319828)) (node (lf 3288703017) (lf 123709890928845) (lf 3227925) (lf 3288703017))) (node (node (lf 1384585) (lf 8523341883) (lf 468430992672604198) (lf 3195259)) (node (lf 123705863938193) (lf 876623) (lf 140203773452495) (lf 139649252048936)) (node (lf 483375) (lf 14698586323) (lf 68726725247036) (lf 136354475212896)) (node (lf 3557187603) (lf 53332690034775) (lf 3309861) (lf 3557187603))) (node (node (lf 44532435656713) (lf 4161142816) (lf 66527500754985) (lf 15771762704)) (node (lf 55528894341157) (lf 5167947789) (lf 1007667) (lf 704566)) (node (lf 7315365933) (lf 5839142982) (lf 69826371108926) (lf 16912449643)) (node (lf 103916265447589) (lf 1843297) (lf 3277117) (lf 103916265447589)))) (node (node (node (lf 1089541) (lf 4228341787) (lf 15504023779) (lf 3293515)) (node (lf 14698127515) (lf 14295801989) (lf 1007723) (lf 12080930868)) (node (lf 56628003282983) (lf 16040730831) (lf 141303956300009) (lf 1925315)) (node (lf 11879702671) (lf 68725987057749) (lf 3195139) (lf 11879702671))) (node (node (lf 4765048839) (lf 103916399665309) (lf 1062977070778040484) (lf 3195235)) (node (lf 999903581619568782) (lf 15637995717) (lf 130307497500845) (lf 11274731560)) (node (lf 468400752277372936) (lf 123709085573265) (lf 16980599003) (lf 15033172054)) (node (lf 401453) (lf 123709890863261) (lf 3162395) (lf 401453))) (node (node (lf 112710479126669) (lf 69823216705591) (lf 9076870068535266394310) (lf 3342715)) (node (lf 417827) (lf 1679555) (lf 1076488969238724782) (lf 116560312827956)) (node (lf 1925293) (lf 50583239802948) (lf 139104127525053) (lf 15301697636)) (node (lf 92484965266054652776169490) (lf 69825498701903) (lf 3309863) (lf 92484965266054652776169490))) (node (node (lf 7674638256168252850316) (lf 581699) (lf 8121032745) (lf 1335452)) (node (lf 88255274414894044026257412) (lf 15906513101) (lf 67076786634802) (lf 876598)) (node (lf 11879686285) (lf 8255152219) (lf 9445881521099734106334) (lf 138555109113976)) (node (lf 103366241173668) (lf 53332555735073) (lf 3350935) (lf 103366241173668)))) (node (node (node (lf 2483200005) (lf 12550824091) (lf 59930162520101) (lf 3178845)) (node (lf 990879889489084556) (lf 125907840311429) (lf 2056427) (lf 1597603)) (node (lf 56628540203047) (lf 16040845519) (lf 1153058410315186360) (lf 16913031292)) (node (lf 16040452263) (lf 12839492374438441861196) (lf 3326211) (lf 16040452263))) (node (node (lf 9731907717) (lf 139100905971885) (lf 1892455) (lf 3309933)) (node (lf 1319069) (lf 1044949476048404616) (lf 8523735143) (lf 11274993704)) (node (lf 6789194545579406164104) (lf 15101206673) (lf 9372081034554964132026) (lf 1925206)) (node (lf 401425) (lf 139103053717661) (lf 3178785) (lf 401425))) (node (node (lf 918828891648401540) (lf 17114325167) (lf 9076870068535266164902) (lf 98965710602256)) (node (lf 1466531) (lf 1794243) (lf 7315726385) (lf 126455917625396)) (node (lf 1925307) (lf 121510330785989) (lf 1139548160517701820) (lf 139653278580836)) (node (lf 33538661834773) (lf 12913288357932669026382) (lf 3244331) (lf 33538661834773))) (node (node (lf 5570207763) (lf 1630403) (lf 16712016103) (lf 1597596)) (node (lf 99517145063557) (lf 15906611405) (lf 2023603) (lf 17046683702)) (node (lf 15906218149) (lf 6376087579) (lf 9445881518900173848766) (lf 15906218149)) (node (lf 4161200178) (lf 53332488618016) (lf 3293509) (lf 4161200178)))) (node (node (node (lf 11074084997) (lf 4094124085) (lf 59930162274341) (lf 3342685)) (node (lf 990895282853224588) (lf 56630687948871) (lf 7315693613) (lf 15302156388)) (node (lf 88859811120685952352403462) (lf 6510223439) (lf 2056315) (lf 123159530176596)) (node (lf 1450033) (lf 123709890977949) (lf 3227913) (lf 1450033))) (node (node (lf 11342520453) (lf 1135011022429913260) (lf 56631493189671) (lf 3309935)) (node (lf 1843361) (lf 647245) (lf 8523735087) (lf 11275165736)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 68727664902236) (lf 125359358771296)) (node (lf 97318457409680) (lf 9298167940976811278492) (lf 3178789) (lf 97318457409680))) (node (node (lf 13892722831) (lf 4094042145) (lf 66527500755045) (lf 9664380944)) (node (lf 55528357437477) (lf 6241787981) (lf 60480119504944) (lf 138550545711156)) (node (lf 4094042157) (lf 120960574963908) (lf 69826438225983) (lf 138553901154406)) (node (lf 32988906012692) (lf 15101321423) (lf 3227955) (lf 32988906012692))) (node (node (lf 1243022085866012676) (lf 55531042086981) (lf 136904835899561) (lf 15302099044)) (node (lf 125906229502117) (lf 5436465223) (lf 1859795) (lf 1597526)) (node (lf 3288719399) (lf 14832853147) (lf 141304358969569) (lf 3288719399)) (node (lf 136901614280873) (lf 1013431976714698912) (lf 3227975) (lf 136901614280873))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8a295c48f0a55 0x1bb23bac29f0796 0xedc343477788c6 0x7c23bcc21d0aae) (w 0x14842b2477b81ee 0x1dfe19e83648efb 0x1e060b981750129 0x1e0e29f84e5069d)) (q (w 0xada3c2c4e50ac9 0xf400642b788f6 0x1e2617a80568f0f 0x1e2e22384eb03f1) (w 0x158a3c6c10d03e9 0x13ec2b7478f896e 0x139c0fb479189ea 0xb623cac5650f27))) (q (q (w 0xd923cbc3df07b6 0x13ec1ad479989da 0x7da3cec5510f37 0x14b42a8479f8386) (w 0x1e8e19e83508f43 0x13ec3d2c28f06b9 0x1ea620584428f4f 0x80c3d5c4830a39)) (q (w 0x1ebe32486088f5b 0x1b0a3d8c52d0aa9 0x15523d9c1fd0402 0x1ed62be852d046e) (w 0x10b23dbc46309bd 0x13942b047b98902 0x1ef614383588f77 0x1ecc35682030db9)))) (q (q (q (w 0x1f0629685528f7f 0x3c407c875102b1 0x92c2b247c381a6 0x1f1e0ff87aa8f8b) (w 0x19c23e4c57d0f61 0x7aa3e5c6870406 0xa1c1b047cd89ee 0x1f460e181e08f9f)) (q (w 0x1f4e1c284990aad 0x7d23eac5070e79 0x12dc3db47d78216 0x176c314860e8f6f) (w 0x146a3ecc1490596 0x16642ee47db8906 0x13ac21245dd8292 0x1f7e11c85548fbb))) (q (q (w 0xd6a3f0c24304cd 0xed416c47e3876e 0x7f435747e58746 0xbac15d47e78d92) (w 0x1c4c00647e98572 0x80c37947138d4e 0x1fb6281835e8fd7 0x1fbe283857b0a2d)) (q (w 0x1fc606980d50279 0xd4a3f9c4990ab1 0x149c2b247f5867a 0x1fe627683528fef) (w 0x14622edc5db0291 0xf8420247fb8a0e 0x80c3a347fd817e 0xec43ef47ff8d72))))) (q (q (q (q (w 0xdec17882d89003 0x200e20284070622 0x32402c78506c9 0x3237fc69b0dfe) (w 0xd6a37dc6fb0d32 0x38c0f147e58fca 0x202624d8546900f 0xb64405c3b50f9d)) (q (w 0xd823f2c7e5068e 0x1e1c14382bd05da 0x16123c3c34705b2 0xdec1d0837d0af2) (w 0xd741ad828705b2 0x9a23c3c2770f0e 0x6cc133480d8366 0x15ec39e880f8496))) (q (q (w 0x1cec113880c9023 0x12403548119022 0x205629085429027 0x1b2240bc2010d9d) (w 0x92c0fa48198402 0x207607181dc9037 0x12ca40fc1c303b9 0xaa43c3482185e6)) (q (w 0x1e1e226844901aa 0x10c2411c5030435 0x139c3e24825851a 0x15ba413c3cd1036) (w 0x190c2c848298a5a 0x20b600385d71057 0x10b421881770965 0x8c411b8158905f)))) (q (q (q (w 0x1c415860a9063 0x6c096482b8596 0x20d614c882e9067 0x108a41bc6430c15) (w 0xf341b1483989c6 0x20f6255842c9077 0x7d241fc4eb03e9 0x8ec0ac48418386)) (q (w 0x16642cb48438466 0x10c40b888208b2f 0x7fc07c842f0282 0xd3c27484208b33) (w 0xd3c13e842c9043 0x211e071812a908b 0xcf41b1484988d6 0x2136290853e9097))) (q (q (w 0x1baa427c24b1081 0x4cc09148518936 0x14d40ac41338316 0x2156113826890a7) (w 0x89c42bc4a30a81 0x216e26a854090b3 0x1a42ec49b0a7d 0x212a2c8c5930b22)) (q (w 0x9c0824593879a 0x2186172853e90bf 0x522431c12102b1 0x175c0a4482d905a) (w 0x219627184208baf 0x562305c60b0595 0x150a433c235045e 0x1d5a434c34f09ca)))))) (q (q (q (q (q (w 0xe0a435c7550af6 0x21b629983e3011e 0x7aa424c1b31091 0x12404f486f82e6) (w 0x21ce046821a90e3 0x159243ac4ad085d 0xd3a43bc81b09ce 0x162c0034879871a)) (q (w 0x11ac3aa458b8b1a 0x214e24b88528b1b 0x14cc43dc3e30af1 0x21fe1f3858490fb) (w 0x2112440c27d069d 0x150c398849909ca 0x15c2441c8090a8e 0x35409948858a5a))) (q (q (w 0x221e0e181f88267 0x22261b384ed03f1 0x1502445c2990861 0x139c2a1488d844e) (w 0x16ba448c1df111f 0xa641b045af8c8a 0x1adc1e686c69127 0x225e12a8578912b)) (q (w 0x15ec37088270da1 0x42c40c82010dbe 0x145422485090a36 0x1b244cc4490a12) (w 0x2dc344489b806e 0x1abc41386b6913b 0x228644386f6913f 0x228e41385930dc9)))) (q (q (q (w 0x2c445188110dcd 0x197c01e8812914b 0x204405986ff0cf6 0x4cc0ca88990dce) (w 0x146c06a82030246 0x4ce28484490a2a 0x4ca408c08f0131 0xa7444f88a51146)) (q (w 0xf9c0aa87871142 0x15ec06a81230326 0x142428a851b0406 0x4ce08588990892) (w 0x1cac409c33d06cd 0x1da414e82a90fca 0x1a24099873b04ee 0x80c28d41338266))) (q (q (w 0x4cc29c887e8fcb 0x48c0c9878690ff 0x86410b85049133 0xb2c3d786228433) (w 0x226e024889a8f5f 0x220e1c782271105 0x225a44fc215047d 0xa741b348978a6a)) (q (w 0x228e0ca80629143 0x80c452c047010d 0xccc43e82d8914f 0x62c0ca819300e2) (w 0x320cac04302aa 0x22a618583151136 0x220c455c33d1141 0x220e09984490896))))) (q (q (q (q (w 0x9a2454c2771151 0x22a432e48ad8362 0x22a605880b30cf2 0x22be218828905b1) (w 0x207c39088a901b6 0x1ad40d9881d10aa 0x5540e1822704ee 0x14cc3c380d50246)) (q (w 0x48c0aa81930af2 0x112428480d50406 0x21fc1f3844d0896 0x142428d81331106) (w 0x142428d48a98892 0x1bc444c48b18892 0x22a445882030dca 0x220c1f3850901aa))) (q (q (w 0x36c1f188ae9133 0x70c40e881f0e42 0x5543c386e50d6a 0x142406a82030246) (w 0x220c1f3844b0892 0x21fc2b68133044e 0x146c13b88990622 0x146a2b6c4490a12)) (q (w 0xf9c3c3487f8402 0x2dc33947878db6 0x226605983f69107 0x22be1c788a9864e) (w 0x220c45781950cad 0x1b843c386cf0552 0x1b440918193104e 0x42c40c82010406)))) (q (q (q (w 0x113413b850901aa 0x112428d856d0266 0x14843e241338a12 0x1452226c3cd032b) (w 0x4ce28484490266 0x15b628484490a29 0x10c400f84af0209 0xcc414482bd085a)) (q (w 0x1e1e28d820303aa 0x12cc417885f085d 0x21243ab8787104f 0x80c09186c70296) (w 0x1db406a810b0a36 0x112428481d50b02 0x15b4099874b0896 0x217e13e83608f0f))) (q (q (w 0x1b82441c49909b5 0x1424224878710fe 0xbbc01e82bc8f0f 0xa24218842d020a) (w 0x1b4c424873f104e 0x49c3a280d50216 0x354091814b10fe 0x15ec22584490a12)) (q (w 0x1e1c2bf8133024e 0x1ffc28d444b8ada 0x4cc22485090a1a 0x112c2b687870afe) (w 0x112e05b88a68893 0x13ac211456d8cfa 0x110a3ffc1e10f0f 0x22c61b3882789d2))))))) (q (q (q (q (q (q (w 0x1582459c061015d 0x103c22a48b5896e 0x27a45bc50908e2 0x13240ac48b9809a) (w 0x22f623e851a9177 0x134245fc0db03e1 0x5d404f48c18626 0x130426187d89187)) (q (w 0x231627484468987 0x1112463c4770a35 0x7b2464c40b096e 0x101a465c087003e) (w 0x233e1d688cd8662 0x1e5a468c4990aa5 0x21a3cbc6cd0db6 0x126c2a048d3807a))) (q (q (w 0x235e1c2836091ab 0x236628484710a35 0x1092462c8c506cd 0x23404c48db84fa) (w 0x64e0c9812291bb 0x1c8a46fc5530ed1 0x14040f448e1896e 0x239628081ec91c7)) (q (w 0x1a473c2ef080d 0x40c0f645978b2e 0x90c25a857091d3 0x23b6205844491d7) (w 0x992437c86f03d9 0x12dc26d48ef8366 0x22fe10e88be91e3 0x27a479c4b50af1)))) (q (q (q (w 0x102c22348f58046 0x23e60b581bc91ef 0xd6a47dc05f0635 0xf1420048fd8752) (w 0x240618582bc91ff 0x15ca481c02106b9 0x139c28f81f70486 0xb2c41b85f2920b)) (q (w 0x126c25085f3850a 0x241e27c8432906f 0x214c0ac82550ae5 0x15d427885769213) (w 0x15de01287888aeb 0x74a0c9c0d50325 0x125c29b478981ae 0xaae13b82aa8a6f))) (q (q (w 0x1042267c493099d 0x9e41a4441184f6 0xa6e13a829a8693 0x492091c0d50245) (w 0x124c268412581aa 0x12c624884b089a3 0x41a259c4910965 0x34c082410781a6)) (q (w 0x4260698108820b 0x23020e9c21703a5 0x122425442178926 0x46e066811a8953) (w 0x47208fc0cd023d 0x33c0e7411d819a 0xa161368284839f 0xa9a152c26f0549))))) (q (q (q (q (w 0x9b414142a784de 0x131624584c48507 0x3aa206c48d0819 0x32c07740eb8196) (w 0x32e06580ec81df 0x231a076c0c31135 0x9d4401489b8a12 0x230622e88c89007)) (q (w 0x130a41bc489106d 0x165400344c38916 0x1e2c780068b2b 0x5222c7c5d30291) (w 0x17640a445d38baa 0x17562ef81ce8293 0x73a2ecc5e1039d 0x181c16541cf8bc6))) (q (q (w 0x178630482ca8bbf 0xb2a2f1c60d0595 0x184416546078c1e 0x1826318840c8597) (w 0x1032306c6350819 0x18cc206460f8c5e 0x1036316840c8c23 0x14aa316c64b0a55)) (q (w 0x191c295462f8c9e 0x14ae326852a8c63 0x18822fdc6450bf5 0x19142c746218c8a) (w 0x177e32285de8b1f 0x1702206c6450819 0x192400345c18c92 0x174e32485d2800f)))) (q (q (q (w 0x183a2f0c6490bc1 0x1924318460f8c92 0x167e321859e8c63 0x170a2d3c6430b4d) (w 0x190c2e645c38c86 0x17fe32185fe8b9b 0x18222eac6430ba9 0x18f42e246098c86)) (q (w 0x17d631e85f48b8b 0x522300c63d0c01 0x18f42f141498c7a 0x168631485a08bc7) (w 0x16ca2d5c6290b55 0x18a42fb45b38c52 0x180e31486028bef 0x189a30ec6290c39))) (q (q (w 0x18a42ca46278c52 0x181e31486068b2b 0x17222f6c5ef0bd9 0x17bc2da45c98bde) (w 0x17462f785d08b6b 0x16b22d1c5ef0b45 0x17bc2f445ad8bde 0x16f62f785bc8bd3)) (q (w 0x322f7c70f0019 0x9e400642d385a6 0x9d613a800c84f3 0x32314c70d0019) (w 0x9dc006426b84d6 0x9ee13d800c84ef 0x32167c2cf0019 0x1acc00642d785ae)))))) (q (q (q (q (q (w 0x18d6382800c8c67 0x3231ec7170019 0x1b8c00646438e36 0x191e383800c8c8b) (w 0x32324c7030019 0x196c006464b8d9a 0x3633b800c8c9b 0xb62327c69705b1)) (q (w 0x1a94327400b8016 0x17be35285ee85b3 0x74a208c0d90821 0x1a8c31441d381ae) (w 0x9ae34a826a8c53 0x183213dc0d904f5 0x344308460d81a2 0x1036068840c8c23))) (q (q (w 0x1822307c0d10c1d 0x1a3431940d181a2 0x18ce34f86348c13 0x190a31ac6a90c79) (w 0x1a4c322463d8d56 0x191635086468c87 0x192a323c69d0c91 0x194c32646498d1e)) (q (w 0x36337800c8c97 0x1662326c26d106d 0x38c3ff459988fe 0x151c24c84328c9f) (w 0xd741c284ff0ca7 0x38c213465b86c2 0x38c3ee81dc8cef 0xd8414782788d2b)))) (q (q (q (w 0x1ace1d4869786b6 0x41a366c2270d11 0x1b8e0f6886f003e 0x1c0e3b2800b0e25) (w 0x1c1625881790aa9 0xd84383c2f309f6 0x1c361d4879d06b6 0x14d4437824103d5)) (q (w 0x70c0ef470f89fa 0x1c6e25b86d68e2f 0x1b523eec1b704cd 0x11a43ab47ff88d2) (w 0x231e23486ea906f 0x19ca464c4690ea9 0x1c142a8490b844e 0x243613a83608e0b))) (q (q (w 0xd7a487c3b70ab1 0x139c40e491184fa 0x14a43e2491391aa 0x245e2f88282922b) (w 0x246621184e30a7d 0xd061a0833f1055 0x77a415c1770961 0x454416491b8ff2)) (q (w 0x14b42b9491d821e 0x126425a84da923f 0x12dc08984449243 0xf243fb49238816) (w 0xc7c19182ca8793 0x249627e85568fef 0x1382493c11311d9 0x21ca3e9c3f70fa6))))) (q (q (q (q (w 0x122c26d492983a2 0x18dc254492b8912 0x72c0fb46378c0e 0x11bc2358752925b) (w 0x24c61c3834e925f 0x12c23f9c3850fe5 0x1054277493385ee 0x8b40a485e6926b)) (q (w 0x24de08984468bcf 0xbdc2aa49398816 0x1ef61d987bc9277 0x24f620584b70885) (w 0x18f249fc11103f1 0x1ca4a0c76d0016 0xd424a1c0490072 0x126426c4945870a))) (q (q (w 0x2c1968072928f 0xfda4a4c0490072 0x122c26c494b8646 0x126c210494d8912) (w 0x123c2a08766929f 0x148446a49518912 0x126c1c7891892a7 0x255e052809492ab)) (q (w 0x13ba4acc48f0a7d 0x14942a1495b8392 0x6040c1856292bb 0x9c4136834e92bf) (w 0x123c245856292c3 0x259600c842692c7 0x6414185970bf1 0x1234211496784da)))) (q (q (q (w 0x6040bf81fa92d3 0x2566244895892d7 0x151a4b6c40b09dd 0x9fc410496f82be) (w 0x8844ae4971894a 0xb74432853e92bb 0x5fc4764973894a 0x102c21141838306)) (q (w 0xd5413f834092eb 0x110a4bbc96106a2 0x10824bcc3050612 0x3944b2497b8816) (w 0xb8c174842692cb 0x7bc27e855492fb 0x123c245856092ff 0x91c29485649303))) (q (q (w 0x261617484209307 0x15824c3c4990aa1 0x26261e783f50606 0x15024b4c48912d1) (w 0x13ba0afc4a702be 0x150220bc53b082e 0x9c13a486590ca 0x263600b812c9317)) (q (w 0x25ba4c7c00b0c65 0x16242b9496f82c2 0x262e069898a9323 0x20824c9c21d04d1) (w 0x10824cac2dd05c2 0x158a4cbc489091a 0xedc33549998a52 0xb843c1499b8ca2)))))))) (q (q (q (q (q (q (q (w 0x8a4416499d85ba 0x267e0728424905b 0x26860d081a70bb5 0x268e39b800b0dfd) (w 0x15e22f5c5eb04a5 0xcfc1a744f989f2 0xee41d28702934b 0x26a62988556934f)) (q (w 0x11844938307088d 0x24c24d5c1130816 0x15ec3e04931867e 0x26be26284da935b) (w 0xfca4d8c49b09c1 0xc941fb49b3871e 0x125c2b7876c864b 0x35c06981e8936b))) (q (q (w 0x26d624989b4936f 0x20824dcc4fd03d9 0xaf2410c38f0936 0x14fa4ddc3330516) (w 0x8a413449bd8a46 0x1fa414d82b8937f 0x1e5612587948fd3 0x115422781970245)) (q (w 0x26ee01c89ba9383 0x4aa208c4950821 0x271606d89c38226 0x26b24e3c199099d) (w 0xccc15a493b9276 0x234201cc0390516 0x14842b048d1843a 0x272e18784d09393)))) (q (q (q (w 0xfd24e6c18304cd 0x45c0fa497992f2 0x4640fc49cf8492 0xc0c17f844293a3) (w 0x6b4134497992f2 0x274e24c8546835b 0x11424eac4b50889 0x141c2ad844f0892)) (q (w 0xf0c16883bc8893 0xf0e1468106877b 0x1bc038801d00b5 0x2766195840493af) (w 0x12dc4e449db87be 0x277e2c0851893bb 0x1fea4f0c043010d 0x126c26d49e38afe))) (q (q (w 0x279e469860893cb 0xd824f4c3490a09 0x126c43249eb8752 0x27be1c2840093db) (w 0x1aea4f6c22713d9 0xc9c27049f188d2 0x27d625b856693e7 0x41a4fbc21d13a5)) (q (w 0xf0a4fcc0270852 0x239421843c3851e 0x162c2f8828493f7 0x7b4437810693fb) (w 0x2806256855693ff 0x4ce227813308a1 0x10b2501c40f085d 0xd82502c471081e))))) (q (q (q (q (w 0x103c09943c38786 0x247a503c50908e2 0x21bc4fc4a098a0e 0x283614683589417) (w 0x283e205845d0845 0x284605180a9012d 0x25be114896f04d1 0xd42509c5210ac5)) (q (w 0x14121b9c36d06e6 0x89c4894a15881e 0x286601d8086942f 0x100250dc98b03e1) (w 0x216c2b14a1d817e 0x287e0e184ee90b7 0x18b2510c28f06c1 0x3041ff4a238292))) (q (q (w 0xcdc1ff4a25866e 0x9c41378366944f 0x131c154844e9453 0x3e40f84a2b8a16) (w 0x9bc41d4a2d83fa 0x7f40f54a2f84e2 0x256e105895a9463 0xffa519ca290df9)) (q (w 0xcac1ff4a35863a 0x28e61ee8574946f 0x41251dc28d06b9 0xa3432d4a3d82ee) (w 0x10ae215835e947f 0x2002520c3b70aad 0x80c3ed4a438a5a 0x291e1258260948b)))) (q (q (q (w 0x2822524c0bf13b5 0x142428a4a098af6 0x98a526c4771497 0x6c41334a4f844e) (w 0x141c2bf851494a3 0x295623e851494a7 0x158a52bc22711a9 0x11c45254a598496)) (q (w 0xc741c283fe94b7 0x297e283851494bb 0x27d2530c2f30961 0x14f42104a638496) (w 0x299606284008a7b 0x299e284847710fd 0x29a60e1824b03ed 0x141c2b789c70ae5))) (q (q (w 0x29ae125878e938f 0xa342164a6d8a42 0x29c61e68a6294df 0x196a539c5071489) (w 0x7aa53ac1dd01b6 0xd741b085030a9a 0x29e619883fe94ef 0xd8253dc0f903d9)) (q (w 0x2fc2034a7d851a 0x2a060bd84b294ff 0xffa541c40f0861 0xc3c2ba4a8587be) (w 0x13ec2a84a87861a 0x2a2617582ef06b2 0x12ca42bc22910ad 0x14843c74a8b82f2)))))) (q (q (q (q (q (w 0x2a3e23c851a951b 0x12d4548c1b309bd 0x2a5611385469527 0x10d254bc22703b9) (w 0xaa415d4a9981b6 0x2a760db82689537 0x1f7254fc38f069d 0x28f42164aa18166)) (q (w 0x98251ec4ff0862 0x2cc1344aa38366 0x2a9e2bd8518954b 0x992554c0470579) (w 0x8441304265836e 0x2ab60ba81049557 0x1bea557c79903f1 0x24a2558c7270016))) (q (q (w 0x7440f4492984aa 0xc4c1554ab381f2 0x142c2274ab58566 0xba41b682ca956f) (w 0x93c12887d89573 0x2af601381049577 0x26a247dc32d11f5 0x165a4d4c1591086)) (q (w 0x21a255fc07b00fa 0x5ec0374869871e 0x84c0ac406f82e2 0x2b062aa855102f2) (w 0x150400b85971571 0x2b0e0ee854303be 0x76011801d026d 0x16542e1893f01d5)))) (q (q (q (w 0x18ba562c5db0bae 0x1dfc55f8ac786ea 0xcf421f84ef03be 0x2b2e0b285469593) (w 0x165416585db0726 0x77403e807b157e 0xdd41828ac903be 0xcf4409843f09de)) (q (w 0x89c5114ac98efe 0x13bc1ba8ac9044a 0x1dfc409833d087e 0x66c18c84ce9447) (w 0x8ac56581dc8337 0x52c0a9823e8633 0x7e401783669593 0x2b3617f82a69597))) (q (q (w 0x201612583cd1009 0x1a42567c6070a55 0x33606780cd03f2 0x2052067c29d06d1) (w 0xf141b24691870a 0x1eec1b24ad18af2 0x2b4e28181ec8f77 0x147256ac0ff10e9)) (q (w 0x8742ab4ad78402 0x138413483850932 0xc9c0598ad987ee 0xf142ba4adb836e) (w 0x15fc28b4add896a 0x13dc0f645178a0e 0x1582570c51b15bf 0x1e8a571c521079a))))) (q (q (q (q (w 0xbbc2164ae5871e 0xbe40bd84b095cf 0x2bae2fe82a695d3 0x15524a5c38d1295) (w 0xf842004aed8762 0x2bc6186840695df 0x20ea579c2df0731 0xbfe4c482ff09ca)) (q (w 0x14124c4c29d0571 0x8640e9808f0a6e 0x14de13986108433 0x1832068c27301a1) (w 0x9cc206460d84e6 0x9ce139860e881b 0x2a9a307c2f91501 0x117c47b46118a0e))) (q (q (w 0x2a0622f88ec91ef 0x2a22099c5090265 0x142450a4a8985da 0x2a9e2448ab8942b) (w 0x248a55cc20115c1 0x117449e492388ca 0x1c3e296870e927b 0x24ea570c45f12e9)) (q (w 0x122431b493b8a5a 0x253e234894e8c6f 0x26fa493c461124d 0x142c4c84af5835e) (w 0x114c27984569323 0x115e2bd893a88a7 0x265249dc39312e1 0xb7c4b9499585be)))) (q (q (q (w 0x26761c9899c92e7 0x26a57bc0e30fa1 0xb2a57cc2f105ea 0x10aa57dc387071a) (w 0x15542ac897f09f6 0xd7a215c239076e 0x156427d817714c2 0xedc11c87df12fe)) (q (w 0x25fe574809e8fbf 0x44c4434a618ab2 0x122c24f85d695d3 0x3a40f04afd819a) (w 0x27f606689fc95ff 0x1542580c57d1051 0x44c0fc4945928a 0xd7450581ec9607))) (q (q (w 0x80428c84f509ee 0x20fe41f84449417 0x1ba43a089270d71 0x263e3a8898e960b) (w 0x2c1e2f0862307ad 0x27f4165838b069d 0x7e2584c0cd0b2e 0x21841a74b0b8396)) (q (w 0x6441648618726 0x3341a8834f0a86 0x2c360c384c4905b 0x3342c585a500fd) (w 0x2c460ae80ee961f 0x2352589c4c90af1 0x22ea58ac49b1072 0x22ee28584590926))))))) (q (q (q (q (q (q (w 0x20a2578caf10801 0xec42ab4b178af6 0x5fc0c384de9633 0x137c0b086369637) (w 0x8a42a14b1d89b2 0x22ce12b88b2963f 0x108c172849f0fb1 0x1582590c0cd084a)) (q (w 0x158a591c52707a2 0x18141534b258f26 0xf441e987d8964f 0xb7c1f94b29819a) (w 0x3342614b2b87ea 0x2476066891c8987 0x1a2c5c0cd0b15 0x3341a04007819a))) (q (q (w 0x165e06685968683 0x16522c8c0cd0b21 0x3342ed4595819a 0x177606685dc8bb7) (w 0x163a2ebc0cd0bad 0x3342e9458f819a 0x52606681488ba7 0x1f624bbc0cd12ed)) (q (w 0x3344d047d9819a 0x179e06685e69343 0x288a4b3c0cd12cd 0x33455d4a23819a) (w 0x2b0e0668ac29577 0x2b1255fc0cd157d 0x178c30d40cd819a 0x176a579caf3158b)))) (q (q (q (w 0x162c2cd4b2d8b2a 0x3ac2ca85c6965f 0x175c2e6811a9663 0x2cd61e985669667) (w 0x13bc4bb836f159d 0xf1c1c383f286df 0x1d140058646959f 0x2ce62cb82ca966f)) (q (w 0x98c13482451341 0x2cf607181e09677 0x27a59fc2ed0569 0x218a5a0c17b02f2) (w 0x2d0e229886381aa 0xe562ef86170729 0x7740ef80171661 0x158418084d88c2f))) (q (q (w 0x5242f54b31897a 0xf2c1e3860a8bd7 0x124424b8552968b 0x12442398a6e968f) (w 0x140c1ae4b49892a 0xa9a50dc1eb1436 0x21025a5c60b0bfe 0x12445374b4d8226)) (q (w 0x12dc4f24a6f892a 0x2d4625187d8969f 0x4ba5a9c47d0a39 0xf344ee4b558226) (w 0x29be2408a6e96af 0x1c9a5acc77f0e4e 0x142c2b84b5b871e 0x2c9e2cb8b2696bb))))) (q (q (q (q (w 0x2d7e3b48a410d09 0x10b25b0c0db085d 0x53c55ec42f157a 0x1c9a5b1c4950922) (w 0xd142774b6580f6 0x2da6125826696cf 0x10ba3f0c7e10af1 0x55c0aa87510f86)) (q (w 0x22923e1c4950922 0x142c2bc4b6b83fa 0x125c121824b0eda 0x236c1af4b6d8926) (w 0x8741138b5e91b7 0x1bc25afc491092e 0xf842bc4b6f8496 0x87c11285dc96e3))) (q (q (w 0x2d3e22e8b4e96e7 0x211a5bac0bd010d 0x1f625bbc4610226 0x2dee1108b798452) (w 0x2312597cb2f0069 0x49c0de48c58546 0x2dfe2e185d696fb 0x2e06291838b0a7d)) (q (w 0x7a25b8c24316e1 0x89c46f41e989ee 0x237e2488497043a 0x44c5c1c24b03f5) (w 0x2e1e2ee8640970b 0x146a5c4c4bb0fb1 0x48c2284b8b8a0e 0x1d125c7c509171b)))) (q (q (q (w 0x2d341d8875b0266 0x80436086db047a 0x55c249814f0406 0x297c3b6824b092a) (w 0x125c3b48b470aa2 0x283a5a3c6f10922 0x124c5c74b9181c6 0x2e425c7c49502aa)) (q (w 0x1b6c5b187510936 0x1d6c5c9c2010d82 0x2d1e5a38203171e 0x14725c7c5210a81) (w 0x92c2b34b47968e 0x4cc3ad84b70de2 0x1cdc1e684950926 0x1d142bd8b958eda))) (q (q (w 0x2e525cbcb470b02 0x80c5c94b959716 0x124c099875b172a 0x2e4e5cb8769092a) (w 0x14243ad8a6d0de1 0x2e4c3a2857f0eda 0x2e565cb8769168e 0x89c2bf89530ed9)) (q (w 0x1d145ca887f0db6 0x2d1c5cb87691726 0x1d443f28b62968f 0x1f965ca887f168e) (w 0xfc25a3c3890985 0xcf41a74b63879a 0x1f9424186c09727 0x12dc49386f0972b)))))) (q (q (q (q (q (w 0x2e54308876d172f 0x11f43a884770eb6 0x2d5c3b64b998fca 0x1d6c5cc87690ff6) (w 0x1fee39b87e508ee 0x116c1b0827d0841 0x199a5adc38516b6 0x199e05880b313c2)) (q (w 0x126c2058b5b07e5 0x2d6c1e287e096b7 0x125c2bd87690cce 0x1d445ca81b30926) (w 0x143c23b875b08fa 0xfca287c7e50ff6 0x2dbc47747e1879a 0x1f841c28557043a))) (q (q (w 0x143c3b685850cce 0x124424b87370ff6 0xd6a287c3e7172a 0x12743ec46678a9a) (w 0x278c3a247e1893e 0x11dc3f247fb8a1e 0x23bc5a7875a91df 0x1da43a88b950366)) (q (w 0x1db4287874513be 0x2e5c3ad450f8ff6 0x1fec3b68b950a12 0x1f9423e850f0ea2) (w 0x1fee13e88d68a1f 0x237e0d988df04c1 0x80c10086c10db6 0x125c3b685710486)))) (q (q (q (w 0x143c28885130926 0x92c46f45118fca 0x80437886c10db6 0x143c28985110406) (w 0x1f0c360450f8fca 0x1f0e0e281dc8a23 0x15823f2c1c903e9 0x1092260c3cf0982)) (q (w 0x23da2b0c0e50502 0x266246fc1150546 0x8e458c48ef848e 0x164258cc491092e) (w 0x13825adc5d70222 0x44c3ad4b6f8366 0x148c1b6853e972b 0xfd41c487f6972f))) (q (q (w 0x88c2a04b9987e6 0xb842544b9b8a4a 0x8a40d78260973b 0x2e8613e87f4973f) (w 0x2e8e3858487160d 0x172a107c20f0115 0xb7c2704ba58ba6 0xc1418488b0974f)) (q (w 0xf145b68ba30eb6 0x14fc16f84d89163 0x126c26c4ba38942 0x2e965d2811c9753) (w 0x2eae12682470bb5 0x1da458ccb190d09 0x12845d3853e975b 0x121c13082211652))))) (q (q (q (q (w 0x158c25f88570e16 0x27bc29f4baf8a42 0x156c2c18baf09aa 0x143c29085630a72) (w 0xcf443049ef878a 0x65405f89ee90c3 0x1cdc5d686f10496 0x1b6c53486f093df)) (q (w 0x17ba4f7c74513de 0xeac1b0809f004a 0x2ebe5aa875a975b 0x64c0fd84591729) (w 0x124c24b85790486 0x22c20c9c6c1092a 0x139c41688610716 0x7ec0fc82450492))) (q (q (w 0x1d6c08982a31616 0xf1414e81930a16 0x121c19e877f1026 0x1b044f7876d0e16) (w 0x20b61d586848327 0x116422882af06c2 0x7ea458c4950926 0x22c43ad811316e2)) (q (w 0xd6a458c493092e 0x48c45884f5105a 0x55436081930e4e 0x1db43788b190ed2) (w 0x2fc5b5874513de 0x6dc05a41558e8a 0x15e4121826104c6 0x1d141f08493092e)))) (q (q (q (w 0x3141d88aee8327 0x2eba416c57d0d0a 0x21c130803116da 0x1bc436082050366) (w 0x297427048b18a1e 0x29760b2831902ba 0x185c2eb852511a9 0x774385848714ba)) (q (w 0x64c285875b139e 0x1ec56585910b76 0x77400b870b067a 0xf8445881270e2e) (w 0x1da411380bf0386 0x55436d86f1105a 0x64e3a289ef0eda 0x64c3938bad0d09))) (q (q (w 0x53c416823f017e 0x27bc3b6874502ae 0x89c551415582aa 0x5560aa87368327) (w 0x1d94234846f0a21 0x14460aa845b0a1e 0x16ee287846f0ec9 0x55428784630ec9)) (q (w 0x14443cf86da8ed3 0x2102416c6f10496 0x1b6c3a283e116da 0x114408586f10a22) (w 0x1254416876d0a16 0x116c24987690eb6 0x1e54378415582aa 0x14460aa876d079a))))))))) (q (q (q (q (q (q (q (q (w 0x2d923a2c4e30889 0x3743a880cd1692 0x1c5c0ee801701c6 0x1da60e1870b090e) (w 0x334416c1131615 0x5c07180dd0eb6 0x121c38b81dd0ed2 0x1d6a3b4c1c30e16)) (q (w 0x13dc28581ef138a 0x1c9c19e8ad11163 0x125c34282391482 0x1bc428884910926) (w 0x27160d982430db6 0x7ec0e58111161d 0x1e8c1a7801903ee 0xe145208727067a))) (q (q (w 0x98410e85570d0a 0x124424b81b3138a 0x2cea248c6f10e16 0x1654597821d0166) (w 0x4ac06d801303de 0x44c4628b551616 0x2d742b8875b09ee 0x1c2c2438493092e)) (q (w 0x125e0aa86f10a22 0x22c637888b10a21 0x87445880ad1369 0x6cc24b824304c2) (w 0x14442ad83e70b12 0x22ea24bc1550a1e 0x1a940a7810b019e 0x17ba067c49502ae)))) (q (q (q (w 0x7f434282390ef6 0x55e1e387d8829f 0x1b6c248814f0d81 0x1a1405b88a4829f) (w 0x125c360849183fa 0xc920a7c6db029e 0x9243b443258722 0x53c3788261048a)) (q (w 0x70c12d81f6892f 0x6cc37884970bdf 0x2bea24bc14f0d82 0x121c1f983f5063e) (w 0xb2a342c1550e16 0x252c34283cb078e 0x87c12487270bba 0x9a41338b5f044a))) (q (q (w 0x1c2c24381b3092e 0x554360814f0de2 0x1a1612285d6892f 0x1a9613081291081) (w 0x16543a880e70bb5 0x1d6c1a282a316b2 0x121c067836506d2 0x5c24b85110e16)) (q (w 0x1bc40e181df03ba 0x9141248aaf029e 0x1bc40e181f70de2 0x1dfc39340cf829e) (w 0x33e0a780cf16be 0x18b41a2896d01d5 0x175c0a485950b86 0x1da638584870bb6))))) (q (q (q (q (w 0x59413483ed09c1 0x46446248b1835e 0x162429c87691177 0x9245b685750eb6) (w 0xf9c2498243048a 0x125c09385110ab6 0x77c00b83c7078a 0x33c0e181dd1162)) (q (w 0x554378850f029e 0x53c37881c303ee 0x96c4a587d8892f 0x55438584870492) (w 0xf1c1e581c303ee 0x1c9c10f822502aa 0x53c378849716be 0x62422240cf819e))) (q (q (w 0x4442ca414f830a 0x14460598a50892f 0x1cda3b4c38f1029 0x11bc36040cf819e) (w 0x22c62878765019e 0x1d6a4b6c07d0b21 0x7e412282491446 0x70c3cf8ab71596)) (q (w 0xd941e686f10eda 0x121c2498813053a 0x33c22d870b092a 0x1b6a0aac155067a) (w 0x1cdc45881550922 0x121e2dd80ce82ab 0x1c9c53784690ea1 0x121c36080cf02aa)))) (q (q (q (w 0x176a067c50f0eca 0x4ba0aac60701be 0x121e153802d005e 0xc0426f449186ce) (w 0x121c40944938612 0x1256519860b0bfe 0xd9a287cb4b06cd 0x27f41a745bb860a)) (q (w 0xa141b689a48d83 0x204a36dc5f90596 0x2eac59a46f18546 0x1d7c52187608e17) (w 0xd3a393c7410d02 0x272239bc27f130a 0xc1e1e98363060e 0x1d462f1861b072d))) (q (q (w 0xd8a3adc2c5072d 0x148c2a14765959a 0x122c59c476d8716 0x22c608989271616) (w 0x47a106c20d039d 0x47e096813102fe 0x73a4c2c02f0259 0x4c24dac0ef028a)) (q (w 0x271600a801b0366 0x27f24f7c5250a81 0x11042b14a4384da 0x4445934a518a52) (w 0x28a41258b8503f6 0x28a619e8367060a 0x29760968b11025d 0x27f2537c2e313f9)))))) (q (q (q (q (q (w 0x11040fd4acd802a 0x188c1eb824b164a 0x2b461828007164e 0x2c66244848f1119) (w 0xf4c29088610595 0x9fc43c4b3587a2 0x132412b888490f3 0x8844f74b498a16)) (q (w 0x44c41989fc96b3 0x6cc4954833959a 0xa7c08787d8959b 0x14ac1058aaa96bb) (w 0x2636008898c8417 0x2aae00880170261 0x12342774b5f8366 0x68c2eb4b65891e))) (q (q (w 0x37411281e28347 0x2dc600c8b2696db 0x159a5cac5f70509 0x12b42194bad897e) (w 0x14a41038564975f 0x186c2fa82848a53 0x14da2fac2e3072e 0x89c3b3461b8c0e)) (q (w 0xe2c3054bb192a2 0x6a40d14bb38726 0x5fc597812c8347 0x28cc2c885d70346) (w 0x68e11187c282ff 0x4aa0d4c2bf0eb5 0x5fe519891d02fe 0x1d6e095810d0bad)))) (q (q (q (w 0x1f0e1a88a6f06a5 0x1b0615f81a90d81 0x29be03e80e10fa1 0x89410f89a10eb5) (w 0x1b023adc1c303ba 0x13ba360c5970c3e 0x14fa5dac1f50422 0x14bc4a04bb789ce)) (q (w 0xd9c01689849773 0x98c0d880b4930b 0x3740ed8bab04c2 0x13841f487508363) (w 0xdcc5b682e30c6e 0x124c566835106a6 0xb942704b6d8366 0x2ef62f982dd1777))) (q (q (w 0x2e9e3a882e9174d 0x2efe50e83b10ce9 0x8c5564bc18dd2 0x2f0e01e863c955b) (w 0x2f04374857d0ded 0xdb45d34bc1878a 0x2f0437a4ba78926 0x1fdc5dd82ca9783)) (q (w 0x138417286369777 0x3740ed826907da 0x2b345dd8abf130a 0xcf45b681b30926) (w 0x76c4c24bc5878e 0x2bec1f58abf04d2 0x124c5668bc5069e 0x2f1619e8b6d0366))))) (q (q (q (q (w 0xb9431b822504c1 0x124c54884e10abe 0x6c44c2455f8366 0xb2c30385bd157e) (w 0xd3c1e8855f05ba 0x2db45e28ba71782 0xcf40d98acd0926 0x10022afc77f1466)) (q (w 0x71c2cb46378762 0x193c0f08281154e 0x16ec071835106a6 0x5fa5b6ca33067a) (w 0x13bc24f817f838a 0xb2c2058ae106ea 0x9fc1b38305164e 0x2afc03d807d12d2))) (q (q (w 0x38c4c28a3316da 0x2d141cb4bc1867a 0x2f041a7897d06da 0x1ec55f85910c3e) (w 0x25a44c28b6d00fa 0x28cc19e855f01c6 0xf2c2f9455f8efe 0xd4c1b982e30bea)) (q (w 0x70c5b28a6f06a2 0x1b041eb45f5867a 0x13bc0d883750c56 0x2d943ad8b030c1a) (w 0x16dc2c88595157e 0x2b2c2fa807b0b16 0x29bc519833d0386 0x28cc5e2855f0efe)))) (q (q (q (w 0x16443ad41b18efe 0x38c3e8807b0b2a 0x29bc5b28acb0362 0x28cc19e855f0386) (w 0x157e24982ca8363 0x17d618083091521 0x254407086c18be6 0xe4c29c822703c6)) (q (w 0x28cc1a8835306e6 0xb944fe475b867a 0x75c273834d0a8a 0x1f419e81d9130a) (w 0x2eca2a2ca3300f6 0xcf44c285910b76 0x29be519807b00fa 0x75c2a2834f12a2))) (q (q (w 0x1d6c19e853903b2 0x151c172855e83af 0x89c4ae89a10eda 0x13ba0ecc33d16ca) (w 0x16540ec454586ea 0x1ec03e8a33157e 0x7663ad834d03ae 0x1db42a382e50d81)) (q (w 0xd340ec898503b6 0x1f419e81d716ca 0x28cc3bf81b10eb6 0x2afc2dd82ca83b3) (w 0xf5a2afca33067a 0x188c0d982611756 0xdb41c786070bc2 0x2d9451985f50726))))))) (q (q (q (q (q (q (w 0x29bc06e81db067a 0x75c5b281d9069e 0xcf40d8877f0eb6 0x13bc253817e83af) (w 0xd9c593840b15c2 0x1ec2af82c506ea 0x25a44c28b6d00fa 0xcf40eb80e31276)) (q (w 0x5fe0d8877f1466 0x188c1eb8a5106cd 0x181c2e7811f0bc2 0x98a0d8c12d1466) (w 0x83410481b107d6 0xc00d8015039e 0x181c2ef85f1050a 0xd4c17183731466))) (q (q (w 0xcf42dd833d06a2 0x2e542e389b48363 0x6c40028001130a 0xcf41a8835305c6) (w 0x6c6566817f0efe 0x2e9a0e7c2e3160d 0x17d40e741d78366 0x2eac4cc41cf9466)) (q (w 0x69c4d0844103b3 0x47c098812d06ce 0x17cc2e7801b002a 0x28cc0e783d30c0e) (w 0x1dfc1b981b116ca 0xcf41a8835305c6 0x42dd85f2839f 0xdcc17181cf041b)))) (q (q (q (w 0xcf45b2835106a6 0x6c60d8877f1466 0x1bdc29681b315b1 0xd440e7c3e907d6) (w 0x6c41e686f5067a 0x200433a41b18efe 0x1bdc29686e90afa 0x2ef2162c6f50d92)) (q (w 0xd3a360caab1466 0x1d6e0d986c1174e 0x644ccca330be5 0xcf4566875a936b) (w 0xb141e983d11466 0xb160d8817f0efe 0xf2c37781b30d81 0x73c1a746c1878e))) (q (q (w 0x1bd41e6833d0d82 0x6c63bf81b1058a 0x2c1a0e7c55d09dd 0x165a162c5f5159a) (w 0xf4c10682cb138a 0xb14125892d12c6 0x72c0e7892c858b 0x6c00a812c839f)) (q (w 0xb12096cb0b0b2e 0xd441a982e306e6 0x2c1a162ca33067a 0x1b063b385978bea) (w 0x28cc0d98aab161d 0x258e0168a5c8eb7 0x258c1b34a518222 0x258e2e080070222))))) (q (q (q (q (w 0x1d6a52ec4ad0209 0xa9a3adc1fb0222 0x4b42fd8a6f8226 0xa142e485f114a2) (w 0x28cc16082c90db6 0x1dfc19e83670032 0x29bc1b34a5182fe 0x258c30080051616)) (q (w 0x29441eb86230c4a 0x5fc3bf8a33067a 0xb1419e85bb0032 0x75a528c77f0362) (w 0xcf4519834f159a 0x28a20ebc77f14a2 0x64514c24b125a 0x29be125875a94a3))) (q (q (w 0x75c162824b125a 0x75e3bf817f0362 0x200a0acc0cf02b1 0x33c41a42c5819e) (w 0x166606785989007 0x219a41ac0cf1085 0x33c4174843819e 0x20c60678830905f)) (q (w 0x2a433c0cf1211 0x33c4a4400b819e 0x25260678ac09213 0x2d0a4d4c0cf1351) (w 0x33c4314ac1819e 0x218e29c81d6819f 0x1fa56cc1c91769 0x2c3a5a1cb0b131a)))) (q (q (q (w 0x121a5b6c0191466 0x7ec16e83f704ba 0x2db4088820d06ce 0x5fc19e89630bfa) (w 0xf2c29c81b11466 0xd34431877f078e 0x18c427749638032 0xd9c1228aeb04e6)) (q (w 0x258c0028075125a 0xf2c29c81b1067a 0x1dfc43183c7079a 0x99c0f984ee84e7) (w 0x7ce4ad89a10a56 0x16b429b8b3b1686 0xfac1c68afb0c0e 0x5fc19e8273069e))) (q (q (w 0x2b341e383cb1466 0x14e40d88863079a 0x7cc09642738efe 0x181c10685371676) (w 0xd4c1f5838d15f6 0xcf4566827306a2 0xf2c29c81b11466 0x218c3bf83c7079a)) (q (w 0x28cc4c68b0e83e7 0xd4c1c6883284e7 0x2c2c462827306a2 0x6c443181f30226) (w 0x28cc0bf833d0a72 0x9ce4ac876683e7 0x14de2d485c501dd 0x1762318c16501dd)))))) (q (q (q (q (q (w 0x171420684ef0412 0x2e5c3b686310b7e 0x6c44ac89b506ea 0x26140028019069a) (w 0xcf43bf817f0b76 0x17c420684ee8413 0xdd4584828500ea 0x28cc3bf833d136a)) (q (w 0x16ec10480190362 0x82619e86ef0efe 0x10364c28b110921 0x10342ecc2a706cd) (w 0x188c31285c10c02 0xb04172884d07ae 0x1dfc19e8209057e 0x641a681b102fe))) (q (q (w 0x16942dd85de8413 0x403f86ef081b 0x2d2a300ca33000a 0x28cc1b38833860a) (w 0x6ac59446018c02 0x13bc58781c91556 0x344088810d039e 0xe4c5d985ad1686)) (q (w 0x5fc19e8b350a42 0x2c3a0d5c77f1466 0x73e519817f0de2 0x121a431c00b0c91) (w 0x174c2fd88c5821e 0xd41b3859d0b36 0x16764c2812b0262 0xd41b388c5025d)))) (q (q (q (w 0x16842d5807f000a 0x16fc2e385fb0b1e 0x8a412f859d01de 0xb941fb85470166) (w 0xf2c0bf89b505ba 0x7cc139877f078e 0x2a7c00c838f12ba 0x20b40e74273867a)) (q (w 0x3bc087812a8b3b 0x26842a382290ba6 0x188c31382e50b82 0x1dfc10483d7160e) (w 0x25741398a3302fe 0x168619e834f0032 0x144c2853700fd 0x18c40d0812a8a6f))) (q (q (w 0x1b6c21f85c90bba 0x1d458f836709de 0x73c1608375172e 0x5fc3bf82090b42) (w 0x644ae82731466 0xcf42dd833d069e 0xc1458342098efe 0x170619e85a186ce)) (q (w 0x1dfc1b682731466 0x1bbc10485c98726 0x3442a283d68413 0x4340a485d70c4a) (w 0x14dc58780751616 0x14de5198367060a 0x1db42a382e5160d 0x257413985370452))))) (q (q (q (q (w 0x641b383050b3a 0x824519817f069e 0x2b342e4877f067a 0x284c42b8baa8413) (w 0x1d41b384ef087a 0x18041e98607039e 0x5fc1e8852110c2 0x1dfc5198209067a)) (q (w 0x6aa0e7c6ef16be 0x2e142b1834f0916 0x14840e7824b14a2 0x1dfc19e820907a6) (w 0x73e51985968357 0xe4c572877f06e6 0x82619e81ab06a2 0xcf40d589c506a5))) (q (q (w 0x8241e985f284e7 0xdcc1a98a3304e6 0x6ac1a883930efe 0x9242ed41ab867a) (w 0x7bc08186288413 0x1d3c4a881c1043a 0xcf40d586d916ca 0x26d20d5c1f302fe)) (q (w 0xcf41a8834f0ece 0x75c3bf83c70796 0x2dba139c1ab03e6 0xd3c13982dd05ca) (w 0x2c3458e4273867a 0x1d9c303863f0226 0xd4c106812c86e7 0x2bec2d683731686)))) (q (q (q (w 0xf1c13983e9071a 0x1d9c0eb83cb079a 0xcf40f981ab0362 0x6ae519817f0efe) (w 0x24640d8c8bf0a8d 0x2d740c1812a83af 0xc145a587d90307 0x107c253898506ce)) (q (w 0x1db42a185470a4a 0xd3c49d8a330efe 0x2c3a0f9c1ab067a 0x10544c284ef00ea) (w 0x28cc1ba8b97083e 0x1584205811e841b 0x1fc0008011002e 0x7340c185da8023))) (q (q (w 0x108c29d84a709de 0x144401a411f8816 0x43c476812f0312 0x1fc24a85dd000a) (w 0x167c2d389a10452 0x181c4ae828103e6 0x2a7c5728b450596 0xcf41e583c7071e)) (q (w 0x24ec519817f0efe 0x28cc2d0410f8356 0x28cc206807e8307 0x148449a884c83e7) (w 0x8340f980750306 0xcf43d1834f0502 0x6ac49d817f0efe 0x28cc5834183821e)))))))) (q (q (q (q (q (q (q (w 0x2ea2139c36d041b 0x1dfc13983010612 0x6ac0c1810f1276 0x47c20b8420821f) (w 0x173400842738816 0x47c5a540118b4e 0x47e1b380050c0e 0x158c0e684c30a1d)) (q (w 0x37c20c8bab09de 0x181c290833d023e 0xdb40d5893b07a6 0x47e0028a330efe) (w 0x1d41b382731695 0xcf4002811f06a6 0x6ac49d83d30c0e 0x28cc087818306da))) (q (q (w 0x8842ea411f8efe 0x106420f84ef0a82 0xd4c1408591130a 0x1484305811f0022) (w 0x60c1b6810f07a6 0x28cc0bf877f067a 0x43e37781ab1276 0x20ca08fcabb160d)) (q (w 0x1458583670226 0x43c49d8a33067a 0x7363bf836d0356 0xcf41408a290b41) (w 0x6ac087893b1466 0x60c3bf836d071e 0x9ce24d81aa821f 0xd4c139896503e5)))) (q (q (q (w 0x60c1b681cd021e 0x24ec0bf877f067a 0x1762087cacd0356 0x176a0c1c0051162) (w 0x7ec06f84870302 0x261446f83670392 0x60c2c88acb0222 0xf1c5a286070bfe)) (q (w 0x158445841838796 0x102c4d588df0e6e 0x7360d58a33067a 0x155c17c8b410961) (w 0x7ce2968239013e 0x13ba139c6f70cea 0x6cc5a5840b0416 0x181c5b6836700ea))) (q (q (w 0x1403f420b9466 0x9fc5a285a70416 0xcf41a8834f0502 0x43c0d58a3302fe) (w 0x1dfc1e383cd0796 0x19d405b82728417 0x1bd410583850d92 0x43c0d5841302fe)) (q (w 0x60a139c77f079a 0x28cc3bf833d0502 0x82c1c682730356 0xdce0b3822c8307) (w 0xd4c5a18b0d1521 0x181c2d6863f0306 0x82c1f4838d15f6 0xf341e38273039a))))) (q (q (q (q (w 0x5fc3bf833d0796 0x43c37a41839466 0x154419884b0839b 0x15f429687b507fa) (w 0x9ce00586428417 0xe741d680bf13b6 0x1ba437b857d0416 0x60c209877f078a)) (q (w 0x5fc36481cd0356 0xc7425b8a90839b 0xec41b383ff054e 0xcf40088675000a) (w 0xf4c0d583c502fe 0x182c3bf80bf0bfe 0xf441a7827f07a6 0xd440e686f51466))) (q (q (w 0x1dfc08781ab067a 0x7b2008c1830dd2 0xba45b7440d81a6 0x28cc3a88995082f) (w 0xdb40c1810f0356 0x7343bf83d30022 0x9fc0c1820c8023 0xc140d5833d069e)) (q (w 0x2c31a41cd8efe 0x10f6198832b041b 0x10f415a803d0c69 0x9f414e81cd06d6) (w 0x43c3a4833d069e 0x125619e83670306 0x92412281490c49 0x37c27581f707ae)))) (q (q (q (w 0xcf43a8897d0e6e 0x60c08781ab1466 0x130e3bf836d0022 0xdb426182bf0d81) (w 0x43c519877f092a 0x73c3bf44958306 0x6ac19e834f04fe 0x2c2c58741cf8306)) (q (w 0x13ae519811311be 0x15e4121892d0eb5 0x13ac3a0850b098e 0x2dc0f983b9166e) (w 0x14b436984130cfa 0x5fc3a581cf06d6 0x440c1877f078a 0xd3c1408351092a))) (q (q (w 0x2a4a0e7c1ab067a 0x142c3fe8b01063a 0x2502287c57d0e4e 0xffc29bc3310656) (w 0x14ee34580bf0762 0x19cc2a2c0bf0c6d 0x14ec2be850f0ac3 0x13ac1b381cd06d6)) (q (w 0x43c3bf83c502fe 0xd4424a80110306 0x6ac19e834f0502 0x2c322410f839e) (w 0x7362be84008307 0x1c120e7c0b703e5 0x17d4261449585de 0x28a2087c77f021e)))))) (q (q (q (q (q (w 0x43c3bf81ab0502 0x29bc1a941ab8022 0x43c125892d0356 0x2b340bf833d0022) (w 0x43e24d81d68023 0x2afc0bfc1c31595 0x9b44a585f28357 0x103606b840c83af)) (q (w 0x2afc30b815d1775 0xcf40e1817f03ba 0x194a261c07b0022 0x3e40f888e5043a) (w 0xafc16083d689d7 0x14ee00586088a1f 0x7c42cbc0f70c79 0x167e12b81588b3b))) (q (q (w 0x99a0d5c33d0355 0x176a2e4c24912d6 0x17242eac95d12de 0x17d636286af0bb3) (w 0x13bc29584a70a8d 0x47421f85db136a 0x2c2c124824504b6 0x1fc00281cb125a)) (q (w 0x2d1430385a70b9a 0x129e00c83c70796 0x3dc2fdc0490051 0x9a40c082628c03) (w 0x1b2437a82270baa 0x17242ea86de8c47 0x1e8c4b086230356 0xfb416586070bab)))) (q (q (q (w 0x25841e383cb05ba 0xd9a311c33d069e 0x18de0d58625894e 0x194e3648a950de9) (w 0x1b062a3825b0f25 0xb9436f86db90c2 0x17d2393c33d069e 0xf1c1e586070c4a)) (q (w 0x218436083f68beb 0x17d62fa82dd05ca 0x7540fe87e70d8a 0x1b0619e834f12c2) (w 0x4436285f50d5d 0x1e8c19e834f12c2 0x6408781d68beb 0x1bd43d1833d069e))) (q (q (w 0x10430086428eb7 0x1d6c05986750cb2 0x180619e834f04fa 0x3dc01480490d11) (w 0xc9c33580410c6a 0xd3c13e83f70bb2 0x181c3008625067a 0x25841e383cb0022)) (q (w 0x17d43d1833d069e 0x13ac375460183aa 0xb9436d44eb8dea 0x27ea312c33d069e) (w 0x1d5436dc0f90902 0xfdc27586250eb7 0x9f4300827f05ba 0x7542fa833d069e))))) (q (q (q (q (w 0x180627381dc8beb 0x126c251854301d6 0x1b2437a8653044e 0xb2c2e186378c6e) (w 0x641e383cb168a 0x1ed619e834f12c2 0x2dc412482451445 0x70c1b3879f03f2)) (q (w 0x194c393807b02fe 0x188c1fb87b505ca 0x25843d185f50796 0x17d6008833d069e) (w 0x188e3d180110d81 0x181c2e186370ba9 0xf2c0088b450596 0xd3c00c8961078e))) (q (q (w 0x175631187a3067a 0x6ac5dd825f0985 0xfdc32987270987 0x175413f82dd05ca) (w 0x25841e383cb0c46 0x17d43d1833d069e 0x17d6059866c8bab 0x44357810f09d5)) (q (w 0x188e19e834f04fa 0x7ea2ddc33d0b75 0x1694017858f0492 0x183231bc07f161e) (w 0x105421f86c18bba 0x24b458584ef0492 0x2c7c1b3863700ea 0x16ec5838375172e)))) (q (q (q (w 0x17544ae86230e4f 0xd3c00c81d51466 0x2292311c7a3067a 0x1b143a487b5817e) (w 0x188e2ea80110c46 0xf5c31286270bb1 0x1d6c15fc2c1057e 0xd3c13f827d09d6)) (q (w 0xafc35744eb867a 0x4431184eb0d8a 0x1c9c3f344eb8baa 0x75451985d50022) (w 0x1e8c19e834f0032 0x10c22ecc95d09d6 0x120410e81ef0a02 0x1bac2a386af01f2))) (q (q (w 0x176413f82e5057e 0xd3c13e85d50022 0x11d45414501867a 0x14040fe86c48bb3) (w 0x1bb2275c01109d6 0xc2421a844308ea 0x107c58386eb060a 0x139c27181dd01b6)) (q (w 0x89c24c85430eda 0x4435786c90ca6 0xd3c13e8a330baa 0x185a280c33d09d6) (w 0x89c18c81dd083e 0x1ec0bf81c3152a 0x1c9c19e834f06a2 0x28cc2ea80110a02))))))) (q (q (q (q (q (q (w 0xcf41a8834f0032 0xafc329450192ba 0xd3c2ea850105ca 0x98215fc33d09d6) (w 0x14060ee861702ba 0x188e315850f0b81 0x7e4124843f0239 0x8942ed443f83ee)) (q (w 0x10fc1b34625843e 0x173c311837509de 0x6ac0bf81c30b2a 0xafc37a86df00f6) (w 0x6451985d50022 0xcf42758351069e 0x13ae06288a4857f 0x107c2eac6010a85))) (q (q (w 0x194e12e84e08c47 0x10fc122852b09dd 0x1403a892d06ce 0x44357807580fe) (w 0x640ea82bf0a72 0xf1c1e586070f46 0x9fc5a285cd0b4e 0x14ae519833d069e)) (q (w 0x19d411c877b0c85 0x4403a472783fa 0x6415f81d50a72 0xf1c1e586070f46) (w 0x9fc5a285cd0b4e 0x1c9c519833d069e 0x2db2295c2bf0a56 0x97449681fb005e)))) (q (q (q (w 0xfb425382e509c2 0x28cc0ea836703ae 0xd3c00c83c70796 0x1abc00887a3067a) (w 0x19d2253c52b0022 0x1c9e3758a2d0472 0xfda3adc2391459 0x17cc16e82e50ca6)) (q (w 0xd3c00c8a33125a 0x5a2329c33d0f46 0x18dc1fb821d04ba 0xb9417380cb03d6) (w 0x7040e481fb05ba 0x2b2c01785f30b8a 0x194c03f8b6d0b52 0x28cc0ea801106ce))) (q (q (w 0x1e8c19e834f0032 0x14ac253872703fa 0x32e15f83cb078e 0xeb405f89db0a75) (w 0x1ae42be820b073a 0xafc1e280110d8e 0x7f43da41698196 0x8e43bd86468417)) (q (w 0x7f43da867d03fa 0x104c0b480cb057e 0xb9e205842482d3 0x20c427b8257123d) (w 0x3e42068a2d03da 0x14ae12b8574894f 0x14b42be88010ce1 0x16a600886c70d72))))) (q (q (q (q (w 0x129c472854b0865 0x129e0fe80f9145a 0x7f425387b50e7d 0x171436d87568b8b) (w 0x9f41e285a903fa 0xcf40658169069e 0x14ac41a40cb857e 0x13402784b082d3)) (q (w 0xd9a2d4c09f0aae 0xaa415b45c59312 0x95c58942b7865a 0x2432146378a16) (w 0xee41d282728ca7 0x2b6c32c82b70b52 0x5640288642856f 0x194c04f8099011a))) (q (q (w 0x194c41a82b68e4f 0x11c37886ed0c6e 0xf14209827f0abe 0x1abc1e3852d04fa) (w 0xade33a80b70022 0x2dc04f80490c85 0x20b612b88348de3 0x14b427980d90af2)) (q (w 0x34c2a581689067 0x12d44198431085a 0x12042f982e509b2 0x225c2cf416984fa) (w 0x36407a88338af2 0x22c6216843509e6 0x95421880d302b1 0x20a42ba84f304ae)))) (q (q (q (w 0x12d44588549095a 0x17cc37882e509b2 0xfb432c848102d2 0x28cc1e281d715b6) (w 0xd441a7801904fa 0xf1c1e5852d067a 0xadc37580110d5e 0xd3c1a886c90cea)) (q (w 0x6ac03a4169867a 0x181c16585a70b9a 0xf1c1e5833d168a 0xade26183f683af) (w 0x75c13f82dd0daa 0x6451985390022 0xf2c19e8351069e 0xafc0658169078e))) (q (q (w 0x7ec0178b0e9053 0xd9c270825d125a 0xb7417283f70986 0x28cc29c801103ae) (w 0xcf41a8834f0032 0x32c0b483c70796 0x5a64148413057e 0x2efa15bc2dd056d)) (q (w 0xafc1e286e90afa 0x15f42a242dd82d2 0x1ae2414c6d30987 0x2b642eb44c38986) (w 0x6940d78415023a 0xc2424984d90f52 0x136a180c3050602 0x9240d28841030e)))))) (q (q (q (q (q (w 0x77410f82250bae 0xdd427784150832 0xc060e18301160e 0x18ac28785910022) (w 0x5fc2ca85cf0356 0x1ec519834f0032 0x5a416e833d06a2 0x17e4315850f050a)) (q (w 0x28cc1e288290356 0x32c1a8834f0032 0xb740b482bf067a 0x1b4c2be856086eb) (w 0x173c1804415878a 0x16542c8867f0a1e 0x6ac0bf807b0c56 0xafc0088375082a))) (q (q (w 0xd441a780191466 0xb740b4833d0196 0x11c24085c486eb 0x106625a8574882b) (w 0x9f400884150d59 0xdd419e80cb069e 0x2dc05f867c8ac3 0x18ac28789fc9053)) (q (w 0x15840d5817f00f6 0x5a416e83750826 0xd441a780191466 0x9fc15b4169867a) (w 0x14e41e583c703ae 0xd3c00c8a33057e 0xd4437086f70022 0x75e0b4833d0196)))) (q (q (q (w 0x16542e785910601 0xd4403d834f0032 0x18ac0eb850f13fa 0x1b840d5817f00f6) (w 0xd3c00c81690dee 0x4419e8a3306a2 0x2f432840cb8196 0x20d43d84169816e)) (q (w 0xade151855e83af 0x1d215fc4c30ce1 0xb7637a8635001e 0x5a2180c0b70ce1) (w 0x18221bac52d15b6 0x28b43578075001e 0xdd61ba823903e6 0x19d403a800f0019))) (q (q (w 0x4419e82dd06ea 0xdb4303838f070a 0x2bec2d685d1071a 0x1d61e580cb1466) (w 0x2bc0c788a30039 0x24c02482571166 0x3dc3bd80291086 0x2dc31a80090076)) (q (w 0x76362868903fa 0x72412287d70339 0x177425a825700ba 0x5640cf81a50caa) (w 0x1f4c56d81af09b2 0x28b434686af011a 0x2640f984991682 0x14b411c80b70aae))))) (q (q (q (w 0x10fc122836e8127 0x8740e082631596 0x3407b81f103da 0x129c33f828106ce) (w 0x7f433a85d1071a 0x9f400e80930ce2 0xf141c7833d06a6 0xfac1e58a3315f6)) (q (w 0x44065838507d2 0x2dac362401d80ea 0x24e3ad81f280eb 0x24c0fe87b50cf9) (w 0x2c1c1c98075057e 0xdb41c283c50022 0x744148a330196 0x884131401d8b76))) (q (w 0x24e24d842680eb 0x1b2c15fc36d0b81 0x74065838f0726 0x1384122837285bb) (w 0xdce0db87dd04d2 0x29441a81b900d5 0x2960248097013e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(5,119860593524869),(6,1278084),(8,544992735355641897),(14,42372813793779918218292926526345879604),(28,112713230590085),(55,8744693534779314937998),(58,68723637968928),(73,563007134804508708),(82,5131994374424251529039836490039429),(101,311997463817137342027762688085),(102,144296340263207871467024384530026814652420),(103,1040433780048076967),(104,218259904036963),(117,10773348923201055662084),(118,936835043887792261),(119,10773348927599370608644),(130,810742502202318980),(131,1026915284316102788),(132,1026919682362613892),(135,6789217039384125939804),(141,10846928735012546469894),(142,10847144907794660253702),(143,17614218290707897049534109230584750124),(145,11678318759),(146,15436464295),(150,1012666386752698995212672090118),(153,9187550532977523703905),(164,1806001728584532012),(167,468430992672546863),(170,17614319690372888063741565640026431525),(171,17614238573116594006839822205619388460),(172,102266259734690),(175,563017030409003053),(180,1318928),(191,391858251249393671),(193,1035947774888738918),(201,68723637919785),(202,69827377741879),(205,16040902799),(209,68723436593188),(212,1567320846489067599),(213,123615875171906914477318165),(214,32988368994321),(216,6789217039384394301477),(230,9408979012007554154656),(231,9408979013656687059101),(233,12081062043),(235,77380661434345522734579869),(236,14905541229190247309356),(244,1112492474403037348),(249,77078356079875580388180125),(260,14905446627756328017964),(261,15100977321),(262,1135026966690889852),(263,155037179830299),(267,139654017376430),(268,628949711360424914528448520347),(306,34088887255057),(309,1081411),(313,119860593524790),(314,13221773444),(315,13355991172),(316,14161297540),(317,1859716),(321,1459212463857246212),(322,1459221259950268420),(333,1026937276964839556),(338,1468220762757849094),(339,1468229558850871302),(341,15436726471),(347,17614360267575122943309008082857009173),(351,2555846082366163945043337090269250),(354,9445746390018014355616),(357,15053020595190753755202),(359,13758644356),(361,13892862084),(363,14698168452),(364,119860593524899),(366,42371698258775837297848848877726900276),(371,468430992873914404),(383,4685909891720273322016),(384,11275608104),(387,572025877991931983),(396,563000534513369133),(402,563003284902903825),(416,262468981064678267941168398340),(420,14631469267),(439,772470550095933517331647990608296416822087462681416089604),(441,782415585366051472782498463761),(458,262472305979671137239970709570),(478,1135030266232471708),(481,990909027553968293),(484,69825498669118),(518,12349513891),(520,15436906723),(522,1031432078149476434),(523,468425493906563113),(524,1153061707239112815),(533,9445872502353392214173),(542,1135030815786934396),(548,9408961004756541432034),(549,16711491741),(550,572025878663061559),(553,1071984270166769830),(555,1148557009912176828),(579,98531291680769657035685929),(584,807168341448905568882312740905),(585,57180980633648),(586,77380587633867778487451857),(587,122406174453919455710953476),(596,13429788191944442740780),(600,130307430383788),(601,138554371571884),(608,572024229798355023),(610,13503584176538181550126),(615,131407076245678),(616,139654017433774),(629,123707407540381),(636,9408947493957323702462),(640,2028404387190916764624879892971526),(647,1576329145255452749),(648,53330475032593),(651,1148554809748234424),(660,69825297096763),(661,1153061708313116847),(667,1144038015041675390),(669,981897982156013608),(670,37783470230429187420225597),(674,1153060607929073821),(694,136904231428192),(698,1153061708313116862),(699,108313439240333),(709,1751936540138848260),(710,1135032458745290793),(711,1751958533056086060),(712,1787965337157812228),(713,572010484829167686),(714,1823994134176776196),(715,1144013822497169534),(716,76171514145718916993065096),(718,9371792767341615718526),(719,1148522920823586978),(720,2555846082366163931532538006831170),(721,3350793),(723,3252501),(724,626473226154834526316784754833),(725,3318037),(727,3186971),(729,3318043),(730,3350811),(733,52232641486927),(734,3350817),(737,3252517),(738,1044942874816995410),(740,3691372576),(742,3252519),(744,3350823),(745,1769972931565568044),(746,563000534983155748),(747,1783483730447679532),(748,1040457421158686884),(749,1819512527466643500),(750,1842030525603495980),(751,14352044320389790793794),(752,14499618272979467206722),(753,14794766178158820032578),(755,37480611392548597437677612),(756,3350845),(757,38085074311363111413989420),(758,3350847),(759,33538796068897),(761,262473514794756239832709087236),(762,1143993478645817377),(763,3318085),(765,7231862353554427674757),(767,3252551),(768,67623992074276),(769,3318087),(771,14942340130748496445506),(772,11275370536),(773,14610298737421724516418),(774,224307217989731),(775,16913375373),(776,140204713124024),(779,2028404386586195586886435954900998),(781,262474119626695511910847709250),(782,3318109),(784,3187039),(785,37782953708079374922121269),(786,1819512527668027438),(787,3318111),(788,1081451),(790,14757962780698666025018),(791,15053110685878018850874),(792,10773389486384832880644),(793,15301902436),(794,16912515196),(795,1148555359436914863),(798,17046732926),(801,1081398),(802,15436120166),(803,15033466976),(804,12080676916),(805,9664757776),(806,4612176960270029594628),(807,3984965149811403989012),(809,1335350),(813,8449568160242750955580),(819,1157564206751039677),(827,3984965149812410720297),(834,14610298722576773791788),(840,121504558719036),(842,3837377668281373466665),(843,14765695138),(850,2287666511357753499685),(857,139103322153122),(864,32040297805993102333558828),(870,138548934582325),(877,1031432079156879529),(881,8412544059460740776073),(888,990895282651799606),(893,14228160596),(895,1081430),(897,1117012568181407864),(898,9445872513899271258316),(899,77380587575316034992365765),(901,122106193749526507837579308),(902,1153060608130425045),(903,1148555906038276252),(905,16644079736),(907,32989040254996),(909,1035926878865449012),(915,8117414164830398685238),(923,3837377684775725842509),(930,554003234286264358),(936,307041169819187842248950251586),(946,98531217857769513719308294),(948,572025878663045180),(950,68725584339004),(954,463924093772251215),(955,126451958226998),(956,76473782579684614331105341),(957,846777897163497605),(958,69827377741886),(959,6308946005),(960,779213455983091866),(961,563009333223923780),(962,69825297276990),(963,486445941139071012),(964,12483723443),(965,468430990793433126),(966,279253416822562857),(967,69827176489022),(968,1153061708313116883),(969,8254898231),(970,8523595831),(971,1013432525396541492),(972,6308945971),(973,16846127317),(974,1153060608667254997),(975,4161200181),(976,1153061709319864540),(977,50583374045204),(978,14295908485),(979,16846069893),(980,495453140528439366),(981,140754199969961),(982,17181909161),(983,12950091770787864870978),(985,101716973256744),(986,15101001897),(987,572023680042401840),(988,1062975421309026473),(989,69826371108951),(990,139102516822221),(991,101712879058984),(992,1153061709319864508),(993,247613700556306142509884555268),(994,69827176415287),(995,140754199945385),(996,1148557008301686972),(997,101715295535144),(998,135802304004277),(999,14765695181),(1000,30240126828564),(1002,136905774579798),(1004,262470492037476332793191841836),(1005,136905707946153),(1006,4161011729),(1007,9445872501803636400285),(1008,269902968825080357342314709038),(1009,139102516822173),(1010,34088820334630),(1011,101708449873960),(1012,8560316187477793636484),(1013,101716167950390),(1014,120960574849203),(1015,1148557009912398008),(1016,1044936279962443912),(1017,1153060605445120093),(1018,47834460618772),(1019,15053020599039849799746),(1020,46733808001044),(1021,14294949957),(1022,140754602959056),(1023,1026919679208005684),(1024,9445872513899069612189),(1025,76170886956420413016080517),(1026,69825498636343),(1027,454896551270359060),(1028,68726255484988),(1029,14295867549),(1030,4026867744),(1031,69822679687200),(1032,990912327162527901),(1033,5839167558),(1034,69827377725500),(1035,1121512867863625780),(1036,136901613240372),(1037,69822679760934),(1038,454896551270432809),(1039,32989040255012),(1040,4612154448320481894468),(1041,9224322400842373619866),(1042,1044961022799683748),(1043,495453140528291910),(1044,1319008),(1045,130307430383781),(1046,9408978993313641414813),(1047,9298203974172413624516),(1048,1139514621721690274),(1049,77078245480485829779751074),(1050,1139514621251829917),(1051,1144039658134380649),(1052,554002134774620196),(1053,572010484829143110),(1054,9335097462319832735940),(1055,4058752127206357917734),(1056,34088551882790),(1057,851279847053607069),(1058,71335183677961888196108370),(1059,3837377660034230853670),(1060,55528894308390),(1061,51682885673030),(1062,69827377856604),(1063,69822679785510),(1064,125352715067446),(1065,1148555905367113890),(1066,68723033899040),(1067,8389607469),(1068,68727664451629),(1069,4686036011750017957937),(1070,68727664844892),(1071,14765695045),(1072,563017029469773901),(1073,981897982156111924),(1074,4612172464368527114300),(1075,77380661402821424854696098),(1076,563003285440069692),(1077,9482747975546707083364),(1078,1148538865957093533),(1079,101167217918125),(1080,8117414157133615865989),(1081,9224227824150620029085),(1082,9335097462319832473764),(1083,572008833883758630),(1084,454916894383292493),(1085,9408965512754617868478),(1086,1148553160883396798),(1087,136905708339381),(1088,108308070047826),(1089,130299510718512),(1090,9445881522749001547966),(1091,3691421734),(1092,47833453879334),(1093,8560320698775009263749),(1094,68727664902197),(1095,68725651243059),(1096,563000534983155732),(1097,125908847075461),(1098,1144006670839177256),(1099,1148553160883421371),(1100,53332488618001),(1101,16711999672),(1102,16912752764),(1103,1135011022027194523),(1104,13355376722),(1106,12349415584),(1107,16711491744),(1108,6510313489),(1109,13355376725),(1110,32988100558865),(1111,68725986992145),(1114,69827176489054),(1115,1121523316177813670),(1116,8117414164280642871441),(1117,468430991934283783),(1118,136905708314808),(1120,69825901404198),(1121,8117414164280978440349),(1123,125352446599222),(1124,1135032458745421929),(1125,828761849185173637),(1126,1153045214430601376),(1127,1153060607928934560),(1128,1153060609605869629),(1129,12349341829),(1130,68727664844860),(1131,14295793757),(1132,136904701681848),(1133,66498779337593108009074724),(1134,990895284665188509),(1135,4464575992130506661895),(1136,1035944471051493460),(1137,1022420481855627428),(1138,124806919266468),(1139,9445800442560800989344),(1140,1031425481885761669),(1141,9445881521099733065791),(1142,495453140528439334),(1143,8523726907),(1144,572016533284118576),(1145,9408965512753543889007),(1146,8117414159882596360325),(1147,544992186539229222),(1148,97318457376933),(1149,1071978770998018193),(1150,139103322153170),(1151,1153045214430232671),(1152,1044948926359699592),(1153,117112082342021),(1154,9445881518899099295799),(1155,1130533264211607716),(1156,65893984233300869403254917),(1157,98966516506685),(1158,120960574570628),(1159,9445872506201682968733),(1160,120960574963781),(1161,563005482785480745),(1162,69825297080375),(1163,1747442840008957956),(1164,4612172464368527310884),(1165,382843355748802580),(1166,2150190453584585897409895756611588),(1167,9445881522749001416894),(1168,131407545172016),(1169,572013784303329321),(1170,1139540462862303411),(1171,495452590638030889),(1172,9408965480865357799581),(1173,7181500464),(1174,4161200147),(1175,136354743525417),(1176,53332421550148),(1177,130307430523052),(1179,3837386691973973729321),(1180,3837386693623241170985),(1181,563007134804648013),(1182,69825901404230),(1183,30239925542919),(1184,1144034165945630846),(1185,7674638256169058181253),(1186,77380587633867219133939732),(1187,130299510718544),(1188,77380587633858430155210914),(1189,53332018831392),(1190,7181500496),(1191,563016480653590596),(1193,69827377799228),(1194,4612154448320481894436),(1195,846764701413138572),(1196,8389484636),(1198,8389361723),(1199,69827176046639),(1203,3099395315889445421062),(1204,58830852235300),(1206,119989023840511190087385094),(1207,68725651120160),(1208,4612154448320146350157),(1209,563007134804615245),(1210,486445941273698340),(1211,262473817100029646078455365636),(1212,3837386691975785865248),(1213,486445941273698372),(1214,468429892825489444),(1215,8744783632612264771741),(1216,8523702366),(1217,8523595835),(1218,3837314625581896466439),(1219,1153060609606778989),(1220,127556503273543),(1221,1613989),(1223,1026940575633997924),(1224,631425591586668718407550746814),(1225,12683968544),(1227,58830852235332),(1228,32040223973969267557703684),(1229,995412625301930000),(1230,68725181653069),(1231,3837377684774584655877),(1232,1819512527466668073),(1233,119860593524822),(1234,50583642480708),(1235,9335169515514481582200),(1236,76473265944715673285705885),(1237,463926292258414633),(1238,1148557009912430780),(1239,906210193905181372407999758382),(1240,563007134804607024),(1241,563003286044188704),(1242,32040223973969267557703701),(1243,103366442524835),(1244,138001058799780),(1245,127557107327109),(1246,68726725247067),(1247,68722698330144),(1248,9076843046387410583720),(1249,3837386668332997222436),(1251,77380661420850670529659086),(1252,69827377872990),(1253,139654017458350),(1254,3837386693622704234528),(1255,56628540227631),(1256,56628540227591),(1257,130300517253180),(1258,1076417492459208742),(1259,515044718053547161499015979150),(1260,1153045214564835488),(1261,140752589545632),(1262,69827377815646),(1263,1139547611433017528),(1264,12349341841),(1265,140204444491960),(1266,563010433540988976),(1267,101166345355304),(1268,9224480046622554357938),(1269,139103322153156),(1270,563007134804508725),(1271,68726724984891),(1272,1026913082138239016),(1273,486445940870610961),(1274,69825901346878),(1275,130304812490844),(1276,1049447026616762533),(1278,30225949706249592599789572),(1279,8412544059460740776068),(1280,9335178527112722612397),(1281,1062977070912282788),(1282,1121526065091354820),(1283,1121527164602982497),(1284,1148557009912316094),(1285,9445854490153905987752),(1286,125908847075538),(1287,59380540940324),(1288,122610311733388),(1289,69827377872958),(1290,9224493560170953719986),(1291,68726255165481),(1292,101166412464261),(1293,117110606332085),(1294,140752589668572),(1295,549493036112338997),(1296,14765695109),(1298,123709958094993),(1299,1013431976714305681),(1301,1148545463832297679),(1302,125906699329705),(1303,69825498636355),(1304,103366241173673),(1305,67),(1306,1013431976714305617),(1307,1013431976714690720),(1308,9445881514501254799550),(1309,15369674962),(1310,70126147096801536703266948),(1311,1031441423663079484),(1312,9335178530960543547549),(1313,3689691126247949647876),(1314,16712122537),(1315,69823015346224),(1316,17181712591),(1317,140754200363239),(1318,17181909223),(1319,68723637919776),(1321,140204444549345),(1322,140754200477925),(1323,68727664844853),(1324,69827176546359),(1325,140754200355045),(1326,76473302878739515617616004),(1327,140754603155688),(1328,77380587534779238151618717),(1329,69825901346871),(1330,1153045214564941981),(1331,16711999669),(1332,8523276341),(1333,69827176489015),(1334,69827377815607),(1336,572013784035156023),(1337,17114800297),(1338,69218862368687170989236274),(1339,9482765981703577469109),(1340,1013431976714674336),(1341,1031425481885761705),(1342,15369732309),(1343,140752589652176),(1344,544996034964398118),(1346,1013430876397756576),(1347,1153061706366836926),(1348,1153060607123661005),(1349,138554371571901),(1350,69827377815614),(1351,1121531562649125033),(1352,60480119504937),(1354,68726725247029),(1355,68723033915428),(1356,1062977070777794597),(1357,1044962121103302792),(1358,4026794001),(1360,6510067729),(1361,4161241129),(1362,53330340872209),(1363,15053034108739421585474),(1364,127557309071529),(1365,468400752277233669),(1366,98967322140813),(1367,51682885427238),(1368,981901280825409620),(1369,8449455565305607004329),(1370,1076487869727113412),(1371,9408911461862038323398),(1372,136904768397476),(1374,71335183677961894102401192),(1375,15089819494550180372486),(1376,71939646596761015184359593),(1377,170161456337575601869779096912309474443270),(1378,12876304794493026664514),(1379,15053110685878018891834),(1380,138551150149807),(1382,7181500457),(1383,436899197473169440),(1384,1947346557761475259206603328503812),(1385,116010826244260),(1386,9335097462319832539309),(1387,140754200363189),(1388,441397847418920998),(1389,1139548151658323985),(1390,1153061705090981983),(1391,135802035544228),(1392,544994935452770340),(1393,572025879535558743),(1394,563003285574426644),(1395,8560320698774741164228),(1396,56628540252201),(1398,9445872513899069669533),(1399,1153061707440685216),(1400,1153045214430617760),(1401,2515281262251981731508037960171586),(1402,8388976672),(1403,454893802491289620),(1404,7564052382712339865754),(1405,123314344747336099095494722),(1406,14610321265866765189166),(1407,454892702778163205),(1408,9408979023553500029150),(1409,56628540227625),(1410,8486511172589284270176),(1411,311992929976338370547801489474),(1413,3691298835),(1414,13503584176538181550119),(1418,563007134804443172),(1419,9408979025203304448222),(1420,8389484597),(1421,57179973738535),(1422,2515291169097210980392989583048770),(1424,17614380564842425028692158333682303012),(1425,69826371084375),(1426,69826370846775),(1427,30830486412040401280090116),(1428,2576128491667288936085707345477676),(1429,53332622811168),(1430,262463237744553761983627837444),(1431,2435051291319650533380),(1432,572024230133956687),(1433,262460819745340580137078677510),(1435,1008926177124515936),(1436,262470492037476332790507159556),(1438,454892702778335252),(1439,995408230879887496),(1440,1067474069577007261),(1442,119687567288493311217205314),(1443,21104030009139818081447655068085469228),(1444,1153061709319823535),(1445,262474119257666047147430658054),(1446,463904850171043881),(1447,572025879065829424),(1448,2535571103424878000936832075251758),(1449,140754200338616),(1450,3837386668332997222408),(1451,572025879065796695),(1452,8389492795),(1453,17613609726801645310645872814238875652),(1454,144296839210555928168030771995941166981159),(1456,1062977070778040357),(1457,572010485164728400),(1458,7181320242),(1459,549493036447842323),(1460,69822679744544),(1461,12148088992),(1463,59380607877161),(1465,1842030525804879918),(1466,12349218952),(1467,3800484172986658979881),(1468,2535563670948496279326199804018734),(1469,309517049676330112222436499502),(1470,97318457409577),(1471,1319612968828518444),(1472,68726725238869),(1473,8523276326),(1474,69825901027369),(1475,1652879341253935148),(1476,2251609940426824538008949281472556),(1477,140204444549304),(1478,74357719601440902301991080),(1479,69827377856572),(1480,486445391383273513),(1481,50583374045252),(1483,68726725271643),(1484,123315045764145496331927584),(1485,68726724976693),(1486,13429788191944442781740),(1487,8389115949),(1488,108307734503444),(1489,563017031013433421),(1490,262474118076930293647676858374),(1491,307041170114349260976970809392),(1492,563010433540989008),(1493,1819524075560099884),(1494,69825297104943),(1495,9335083949869669654692),(1496,16912310325),(1497,119688268305299409180672066),(1499,68726725247027),(1500,9372085538152712339582),(1505,17046773886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec05283730cad 0xfa434783850c92 0x2dc57d85e907d6 0x1ab436583cb0ce6) (w 0x1b4c16e86df0022 0x1aa1b9c0cb003a 0x15f40eb437580ba 0x10fe1b68b0683af)) (q (w 0x1b7c1b9857d1439 0x32c1c283c505ba 0x7600e86c9003a 0xe3c3808393087d) (w 0x1e216ec5bb0196 0x6c2c8892d041e 0x70c0d581e106a6 0x83e2da833d02fe))) (q (q (w 0xdce34988350e4d 0x1bb421fc2a306cd 0x2dc29683730c6e 0xdce19e86f50cea) (w 0x137c103818904a5 0x129e0db87dd04d2 0xe141e28373157d 0xe34305820f05ba)) (q (w 0x7451983cb15f6 0xdba261c0cb06da 0x16440e381df043e 0xdbe1a982810816) (w 0x98c0ef81c504a5 0x2c7425d86f1043a 0x182c1c2833d06de 0x94e065836d1466)))) (q (q (q (w 0x264026808d02b1 0x18dc1b7c835013e 0x2dc34982530dda 0x129c32c852d0cea) (w 0x1bd41e283850986 0xfa41f585ed05ba 0x2bec1c6860b041e 0xdb400e8a330796)) (q (w 0xe141e283730196 0xe34305820f05ba 0x7451983cb15f6 0x1ba4129c0cb06da) (w 0x18ac55f835286e7 0xdb458383d705c6 0x187c1078618894f 0x5fc1b684a70352))) (q (q (w 0xdcc51981a9867a 0x7406582dd04a6 0xb762df80ea84a7 0xafa1b9c3e71051) (w 0xe4c1298a3307ce 0x73437a42bf8196 0xdcc1c283c5057e 0x6a20e6c0cb04a6)) (q (w 0x94c1f380cb057e 0x7600e81cd1466 0xcf41c783930b41 0x7438c80cb06da) (w 0x94e00e86f6839b 0x167215fc0bf0e95 0x83c37081fd0472 0xe3457d868b168a))))) (q (q (q (q (w 0x1b1c065836d0796 0x7343b987190022 0xafc107c253003a 0xbe402b42bf803a) (w 0x13f407885a90aae 0x28c4516809f03e2 0x1a2c0fe82390ef6 0x1dcc15f80cb070a)) (q (w 0x7400886c7039a 0xafc0d486e0857f 0x1c640e68253041e 0x15ba00ec0cb003a) (w 0x32e15583110626 0x1dfa0d4c00b0019 0x36c211401d803a 0x89407381dc839b))) (q (q (w 0x2c341248840841f 0x23740ac4253898a 0x61408e42bf906a 0x129e585892d06e7) (w 0x472261c0bf13cd 0x130c35c455f830e 0x130e008801d079a 0x4742e78603054d)) (q (w 0x7ec2208187005e 0xf4c19e8367164a 0x476008801d0496 0x1dfc00884c30fce) (w 0x158625f85628987 0x16761e6882916d5 0x130a03fc00100fd 0x130e3bf801d0b3a)))) (q (q (q (w 0x1b222cec40b0e6d 0x4743bf44c38986 0x135413044c38986 0x21645d584d58ac6) (w 0x168629082270a82 0x160c0db8539174d 0xe1451384010cb2 0x1ba451983c50a1a)) (q (w 0x1ba42ad80bf069e 0x16a600e83cd067a 0x1d422d6c95f04c1 0x168426145b585c6) (w 0xf4c29088610c0e 0x16a4136801d07a2 0xb8c1e987508b43 0x16a413683d10b42))) (q (q (w 0x1bb21e9c01d079a 0x11ec13f8367056e 0x11c20a85c50dd6 0x130c19e83d30f46) (w 0x16a413e801d07a2 0xade25f84da803b 0x76008801d0d5d 0x46e08d85cd0c15)) (q (w 0x7840ef816301d5 0x47400e877e82c7 0x21042af8566803b 0x7600e877e823b) (w 0x74245848f14b1 0x721e9c01d0dde 0x29ec3a744158dde 0x7344fe44c3932e)))))) (q (q (q (q (q (w 0x184a0e6c01903da 0xfa419483d70c42 0x122449584d9036e 0x122c16482c3058e) (w 0x122426181cd0f46 0x4435f87090586 0x72c0e083d30db2 0x74246848f09de)) (q (w 0x24aa0e6c33d082a 0x123c244854104b2 0x20c40f542c3803a 0xb0c3b3852d0c6e) (w 0xa8c017875903f6 0x1dac35181cd06ce 0x7041e2841507a6 0xcf4246848f09de))) (q (q (w 0x1b640fe801d0db2 0x1dfc00e80110d7e 0x13bc0e186ee8023 0x44246833d091e) (w 0x85c2284011803a 0x73623f8516803b 0x10d4161c60f0051 0x66e0cd80ae858f)) (q (w 0x2bb2164c0510129 0x3d443a43d38b02 0xfa61e6877e87af 0x1c0a20ac7b50e8d) (w 0x214c494448d873e 0x87440444c382b2 0x1d1c1c787130ef6 0x1c4a28bc4eb0022)))) (q (q (q (w 0x4405f855f91a6 0x4428b86868b43 0x105600884148a2f 0x1c4a2d4c3df0e05) (w 0x1a1c11c81f101ee 0x1c0a2e0c0110b77 0x17043b745cd87c6 0x6dc33445c18022)) (q (w 0x145e28b85c08bd3 0xec0cb8191026d 0x170612b87130af2 0x9040bc8481085d) (w 0x3e40f688e503a2 0xa2436d42418a72 0x17041f283e30e06 0x13dc35381f11086))) (q (q (w 0x170607c81ed09fa 0x170407c824103e1 0x1d4c20a83e90ee2 0x7c2120c0110a2e) (w 0x12b40ac44158472 0x3e420a86868b83 0x17b6008876f0ea6 0x17b2305c87502b1)) (q (w 0x182a120c5170482 0x62c4188ab311c6 0x130a28bc13d0282 0xbcc25944c39086) (w 0x7c22f6c431085e 0xa6c15e460b9086 0x186656f8a448537 0x1fa4166830b0535))))) (q (q (q (q (w 0x186407b87e90556 0x13cc28485990537 0xd2c2418a45008e 0xbbc53f45998482) (w 0x26b230cc7050aa2 0x21a30fc4570962 0x1fc428b4621817e 0x226c14d851781f2)) (q (w 0xd2c2cc8483008e 0xbc59342418482 0x16662848a8e8537 0x7c40e880f102b1) (w 0x1b6e421862b83d6 0x10c421782891515 0x120c3ed84f303d2 0x45c22241e981f2))) (q (q (w 0x12845a841178976 0x1c262c087aa8de3 0x1b82393c0bf114d 0x1c9c36983e914e6) (w 0x90612080110dba 0x158a39bc0c5010d 0xc0c26d4187830e 0x144014475189c2)) (q (w 0x1d6e436870280a3 0x9023bdc4cd0af1 0x90609380110f7e 0x1ec6263850b1601) (w 0x1732246c3af0919 0xeb443145cd87ca 0x9342d647d3873a 0x31450c87128b5b)))) (q (q (q (w 0x2a541a681de8faf 0x126c11387e793da 0x4412087eb0386 0x1dbc3a985a10fd3) (w 0xc2c15545a18022 0x21d615c82bd10a7 0x1682451c4b508a5 0xa4421a45a18e4e)) (q (w 0xb0c458c48101f6 0x1c4c161c0fb0522 0x168400880471167 0x29a43f587b48b43) (w 0x13aa3dac2410022 0x1ed63da868b0406 0x246a45fc2270e2d 0x15fc3da48c58036))) (q (q (w 0x13cc21845a18b42 0x238e07d82910f6b 0x1dfc0fc83050535 0x162214dc33d06ce) (w 0x16842c2491b8b42 0x4922d0c91b14e6 0x50409e81258316 0x246e53985848317)) (q (w 0x137a494c10b03f1 0xad249ac31d033e 0xe2c3ec4951862a 0x76c4aa495b8726) (w 0xd4424d838f0a8e 0x257e120838f067a 0x11c3f488b30ea5 0x1d1c3b786870fae))))))) (q (q (q (q (q (q (w 0x257c3a947d78022 0x11c3b787130586 0x1d941f847e98022 0x1f5e3f487d68ecb) (w 0x29923f4c3d90e05 0x23c04b48b387c2 0x1f5c2d087ac92bf 0xa8c14f8b388b43)) (q (w 0x46608c8b2c8faf 0x137a451c29d1145 0x6c1a94961864e 0x77a3e1c1e10f86) (w 0x18b410f843f157e 0x167427782cb0bc6 0x70c2d08539067a 0x19a22cec40b0482))) (q (q (w 0x178e0cf81b71286 0x1c4c316c0b711a5 0x24224a1c0110d0e 0x19a419980a5074a) (w 0x1a9c0cf81b70bc6 0x92443c87d88bc7 0x70c107879f048a 0xcf443cc3cb078e)) (q (w 0x242612080110e22 0xc2f9c38d0be5 0x258e3e1835306a2 0xe1c04585af0b7d) (w 0x1e4112821f01d6 0x77c0f083510006 0xe19e81c30f86 0xcc410e88110015)))) (q (q (q (w 0x178c1ff8a470656 0x11c34387130762 0x1e7c12041e1817e 0x1d1c2be87710496) (w 0x444a187eb0b42 0x250c48487ea8b5f 0xce22f1c0110b5e 0x1524255830b014a)) (q (w 0xa4445882bd0572 0x2dc02386a70e26 0x1a1c1f380a58902 0x178c3a985a10b5e) (w 0x42f945af8022 0x6ec0dc81588003 0x16be2d7877e8bc7 0x164c2b384410239))) (q (q (w 0x2dfc075411d909e 0x12f430e870a8883 0x1a1a1cbc5b5072e 0xf142d785a10a8a) (w 0x1c0a2c9c0110e8e 0x2cb22dac39d075a 0x7da2f9c2450492 0x1d74285891f0486)) (q (w 0xf1c1e587110b3a 0xf343b886f30386 0x441e285af0b42 0x164e3bf85930482) (w 0x1c0a2cec8cf0e8d 0x16742a289db07b6 0x18763438747017e 0x1c2e00885af0b42))))) (q (q (q (q (w 0x822408c1b713e5 0xe943434209848a 0x75e1d881d69163 0x15d427a84cd0eb5) (w 0x12ac41a82570ae6 0x14b435385510aaa 0xa4448082b88eb7 0x1c0c389803b0902)) (q (w 0x1d4c3ad83b9074a 0xf343b886870b26 0x1c2c1e285af0b42 0x12ac2e645938022) (w 0x16be296875b0aa2 0x1dfa385c48111c5 0x16042b645938b26 0x1a2a2b6c5930b42))) (q (q (w 0x15b41e6844b8896 0x1dfc2c985a10af6 0x36c13e85d88adb 0x15b43d685928b43) (w 0xf8c1f282728adb 0x238e0e989e88eb7 0x1bb2480c24b1699 0x38c2114909949a)) (q (w 0x247a4a1c4990816 0x25962968571062e 0x10044ed839d04e5 0x21ce439815892d7) (w 0x10b40118549013d 0x10c24c6c2910862 0x10c24cac42d14ba 0x18124cbc2910206)))) (q (q (q (w 0xcf41a88765157e 0x271623789f08ecb 0x1b1a4f4c46f0ce1 0x11bc34649f188de) (w 0x1fc602387f093e7 0x1ab24fdc4c908a1 0x11bc35e49fd88de 0xa4407d85d89433)) (q (w 0x26261488988943b 0x193a511c3130569 0x1152327c3510fe6 0x10743fa401d803a) (w 0x1d3220ec0110fa2 0x16843e847f388c6 0x33c4fd45a18fea 0x20f2067c50b02b2))) (q (q (w 0x154381483d8512 0x269c04c809f011e 0x1d041e9868080ab 0x25d6230897487a7) (w 0x10ba4fdc0b30069 0x10ba514cabd02e6 0x155a516cabd02d6 0x228a518c52f074a)) (q (w 0x9542cf48a38216 0x29465788bb88b3f 0x1aa52ec52f0a75 0x199402180c312ae) (w 0x26b40b8817b1152 0x1bda4abc7610c3e 0x12644ba4a6f95d2 0x255c53789ad14e7)))))) (q (q (q (q (q (w 0x250c4d6495781c6 0x255c3a0874b08ca 0x1d0448086e89287 0x250e4a1895787d2) (w 0x238c53dc17b0129 0x14b4283861f135a 0x187c48087568c3f 0x250c3a686eb016e)) (q (w 0x20724a1c4110696 0x87437689ad8386 0x20b6416896494ff 0x26b428382730d26) (w 0x250c10e8a7f14de 0xe141d283b9149a 0x141c12b89649507 0x1a7c4c78757106a))) (q (q (w 0xee452689431506 0x1b24a1c385074a 0x255c4a14a83865a 0x25d43b04943949a) (w 0x15642aa84990a5a 0x11ac3274a8f81c6 0x8740f1464f867a 0x1542327c0e30c9e)) (q (w 0x29fc537852d14e6 0x250c5268a8f01c6 0xbe450889c694df 0x14b42a88705059a) (w 0x250c5268a6f0eae 0x19fa4a1ca4d12ae 0x2ba433a49578c9e 0x250c508ca4d0d02)))) (q (q (q (w 0x29be05d84069287 0x233c578852f0305 0x263a0c1c0c50c32 0x15144ed88cf07b6) (w 0x250c3278a738176 0x29fe26788848c9f 0x1c12327c64f12ad 0x14b4062855111ce)) (q (w 0x18644678a5091cf 0xec447383b1018a 0xec40c146199286 0x127c0ec891c8307) (w 0x4542ca8a0f0912 0x6cc23584b7108e 0x60c5398a3301c6 0x1ec03e8619149a))) (q (q (w 0x45650889430c9e 0xbe416888e3012d 0x14ea0c1c5510e0a 0x15144678af107b6) (w 0x1ae433883b10176 0x187c416853a83b3 0x141c34683a50772 0x60e29685070306)) (q (w 0x60c363889514c5 0x1abc338834b0602 0x2bc452e87048307 0x1ae406283b1119e) (w 0x293435e84110306 0x6f208ac1150ce2 0x60e039806d031e 0x2122190c32107e9))))) (q (q (q (q (w 0x21e43bf4411821a 0x1bdc2a2ca33067a 0x14e4435874b0ed6 0x1ba230cc57b0b02) (w 0x16041f4861f94d2 0x45608a86190c9f 0x170230cc4ab1289 0x41a945318a62)) (q (w 0x18f2000c96306a2 0xd4e04283671312 0x170619e847d16a6 0x1542416c50714a9) (w 0x170243cc4ab0772 0x7722e0c115105a 0x234c31e482d81ba 0x1a2c23e80b706a6))) (q (q (w 0x45419e85c10af6 0x17061f1853a86a7 0x25aa473c57b14bd 0x1ba446786e9017e) (w 0x8745a683d2923b 0x20a448e824b148e 0x13c40d9877f078a 0xfa423e85151496)) (q (w 0xd4c08a83e903b2 0x2c5a08ac3530c9e 0x111425a8885015a 0x44c52686d70a0e) (w 0x293436b86c90816 0x295436a40ad88d6 0x1ab43708507015a 0x233c3cb40ad822a)))) (q (q (q (w 0x2fc4ed87d30802 0x45405683e90da6 0x16041f486d2815b 0x454056857b0dc2) (w 0x15542988558815b 0x259453f4115906a 0xd4e24a855083b3 0x22a1e9c0c511fd)) (q (w 0xeb43cb437786ee 0x2fc2c08407080a 0x247c4588948892b 0x18645a487030b9a) (w 0x28ac285852d0d4e 0x262c2164531881e 0x26343894619885e 0xf1431b88350c9f))) (q (q (w 0x14b435380b70efe 0x11943ae8531081e 0x2b422d86c3125e 0x1f4e0568687067a) (w 0x1d4c07187d10de5 0x22c605686dd0d86 0x2dc239840f0c9d 0x152c11d8abc8c9f)) (q (w 0x11cc298823b8c9e 0xcf434388b1081e 0x12e45c44531815a 0x211c5ae84428c9f) (w 0x201c112821f0c9e 0x109413f81b3159e 0x2a42403c0e30816 0x78c112821f0c9e)))))))) (q (q (q (q (q (q (q (w 0x9fc3d1838707de 0x201c071840b084a 0x1b0c3ae87110ec6 0x193c441427f8dba) (w 0x874112821f0aae 0xfcc1c2838d04d2 0xe3656787110ec6 0xf2c37981c30001)) (q (w 0x1c443b18acf071a 0xcf436e86c30366 0x1f4c298827f0eba 0xbea000c0ad0a5a) (w 0xa241dc8333009e 0xfac1b2427f8956 0x619e80010f46 0xa263a3857d0c39))) (q (q (w 0xa221c6c7e90801 0x605687710002 0xa263b185450de5 0x28ac4d3823b0b5d) (w 0xa243a9840f08e6 0x2b436e86870ee2 0x19a410e8aa48477 0x269c255827f0aae)) (q (w 0xa2629683e50b9a 0x109608981db0255 0x9a40598035025d 0x10fc2c5859b084a) (w 0x1d7423286f30226 0x6cc388833d0476 0x403d807d0d86 0x1fa2000c0ad0dba)))) (q (q (q (w 0xec42008af10b3a 0x43a3857d018a 0x605687710d0e 0x1b740008a690de5) (w 0xe041a44001815a 0x8ee2378acc806b 0xd021a4c1fd09d5 0x118c478427184e2)) (q (w 0xe062338b548683 0x2c9a212ca33165d 0x72c03c44eb84de 0x7a638481e88a63) (w 0xb0a2a2c40d0db5 0x26dc315403f807e 0x166e236812a8587 0x1bc22d7c26f1695))) (q (q (w 0x12243f0461d8912 0x1b6e13787d68c57 0x129a327c48b0c9d 0x9bc5ae44a7800a) (w 0x1c2604285c48de3 0xa6a3d1c9691641 0x9bc568429b9466 0x10ae21587de84df)) (q (w 0x7a2298c3450a61 0x11a408741e983fe 0x1f4e2c08a4c821f 0x10543ebc0db0255) (w 0x11840d9868b0402 0x1f323efc1130eae 0x21fc34587e18472 0x1bdc3ef847d0402))))) (q (q (q (q (w 0x20623efc7610d8e 0x80430847e983aa 0x211e23e8ad6900f 0x15b2441c2030b31) (w 0x11c28b456d88ba 0x22c623e87568a2f 0x16a2467c08f11c5 0x2be421645a987b6)) (q (w 0x269c04c48e38956 0x238c2e68897098e 0xf5c46780cf0466 0x2dc353840f0a16) (w 0x9fc2f440cf8a5a 0x13aa119c5cd0512 0x2a144c4bd096e 0x2a40478053146e))) (q (q (w 0x8e404f80990e26 0x23ea1ebc0bf0762 0x1092275c3e5098e 0x24410d44258026) (w 0x564381825503a2 0x28ac56a883d1062 0x1a9c239840f0c6e 0x119409540918a5a)) (q (w 0x95641882c28437 0xe32161cb870989 0xf744ec438d95e2 0x16741c685b50bd3) (w 0x7e21c6c7470afa 0x299c3ef459d8382 0x11f415c45b587d2 0xa7439f803d0522)))) (q (q (q (w 0x1d041b389230c8e 0x16d435c874b0dd2 0x16d619e80ad14ce 0x104442484970c49) (w 0x125e1f487708823 0x22dac5b50e8e 0x14aa3efc5b5100e 0x14ae35384c30b9a)) (q (w 0x19a402680a70129 0x130c2bc82431542 0x14b42858637098e 0xf9405b82390d4e) (w 0x95c3bd4897934e 0x27542b7477b87ca 0xc3c55a48e38a5a 0x23ea47fc3e50af2))) (q (q (w 0x2a841b38669053a 0x238c47f82430ad6 0x15ae3ae83e50a5a 0x13dc3ebc7d703dd) (w 0x102c1a7827d0ad6 0x225c3ae84850226 0xcf40e78385134e 0x411c86f30ea6)) (q (w 0x1b0c2da892f0366 0x82413341cf8fbe 0x1f7c0e786868ad7 0x1f7c1198090839f) (w 0x2460e785b50002 0x44c0d9859d0fad 0x73e361875d08ca 0x8ce026805f1505)))))) (q (q (q (q (q (w 0x43798239039d 0x1f7c34387df0122 0x24440387468123 0x1122048c5b50002) (w 0x73e2078471098e 0x277c27b86e30c41 0x211c05680910402 0x2b605680910b02)) (q (w 0x242224c18d0ae9 0x600080ad07ae 0x1a1a048c7450f1d 0x13aa000c0ad0002) (w 0x15ec22540ad8552 0x20a21ebc0010f5a 0x445383d707d2 0x1544bf89a887af))) (q (q (w 0x1563538835134e 0x15e433482431541 0x15426382a911f6 0x2dc3bf83c50c6e) (w 0x142c29683d70d0e 0x164c22d834b019e 0xf5c34387630002 0xa4406582b880ab)) (q (w 0x14b402387130e16 0x1d7422e8753014a 0x1d8c2c9845b00aa 0xf5c34387470002) (w 0x1561eb8747092e 0x16ec00081270f65 0x1561eb800100aa 0x1dc43bf83c503c1)))) (q (q (q (w 0x1a1c06283e7071a 0xf5c00087eb00aa 0x434380c5114a 0x1ae2000c05507ae) (w 0x228c2b3405588de 0x2961e6883b10ee 0x1aba065c46f0d7d 0x2a451240cf88de)) (q (w 0xec404c809f00ae 0x21120f0c0bf0472 0x2a121c6c3850a92 0x7844f443d78656) (w 0x92c052449780aa 0xf141c2876489d7 0x27cc5a48867022a 0x118c50c850b138a))) (q (q (w 0x456000801113d2 0x4541c6854b0131 0x5fc519845b095a 0x33c46780b7067a) (w 0x2864207850b0a5a 0x27f44f489c508c6 0x18641a580010022 0x118c50c840f08b6)) (q (w 0x4560008011138a 0x27cc4f48b4903ad 0x400884631432 0x4408a80550afa) (w 0x5cc46141158002 0x27c453480ce83af 0x400889fd022a 0x132413b8ab6819f))))) (q (q (q (q (w 0x2b544f989e90986 0x116c4e2840f132e 0x33c2318a1913e2 0x125c1f480010022) (w 0x20f40678ad5132e 0x27142318a19081e 0x33e000801108b6 0x140208ac43906c5)) (q (w 0xe3612581c302fe 0xfa634f845f0d41 0x1fca21cc00b04f5 0x5fc001449788d2) (w 0x1712001c33d083a 0x116c19e87f504fa 0x406780470022 0x1406234867e883b))) (q (q (w 0x422c9c4690d3d 0x70c14d45b588d2 0x1ec03e88c70b77 0x4424b84370ffe) (w 0x2b0220ec41d0002 0x48409f81911156 0x7f412a814b02a6 0x125c0238593083a)) (q (w 0x33c000801108b6 0x107623186d684ab 0x190a2e2c4630e81 0x176407d80db0fa2) (w 0x9543fa827d019e 0x9f42ec80fb0c92 0x18de12a80cf0fea 0x33c371ca1d0c85)))) (q (q (q (w 0x87c30b476584aa 0xa144d24617828a 0xe1e31782c1070e 0x17e43068a1f0c2e) (w 0x13ac0e1817f0356 0x14e403d807d0eca 0x49c008845b067a 0x28cc12a8413019e)) (q (w 0x13ae31b84370002 0x33c31bca1d0c91 0x1f414d476584aa 0x1ba42d081c300f6) (w 0x33c21b876509d6 0x102450f44eb84aa 0x36c16084310c5e 0xe340ee827d1486))) (q (q (w 0x273c57d8625069e 0x4422d833d0eea 0x165420981c30c2e 0xe36001807b00fa) (w 0xe1c12583cd0239 0x172c1c6860d143e 0x6ac30b80070bf2 0x104c001807b00fa)) (q (w 0xcf40e18b6502fe 0x13ac20e87770b8a 0x400885391466 0xe12a80cf024e) (w 0x1bdc1cb83d10efd 0x78c10e82250f92 0xe1417185d901b6 0x16841a8827d0dde))))))) (q (q (q (q (q (q (w 0x33c19e85390fea 0x954519800307ce 0x10dc2dd86e28007 0x1f403d8255019e) (w 0x95406786370006 0xa142fb82088007 0x6c11282e3125a 0x1f4438b83510f86)) (q (w 0x70c5b2817f0fea 0x118c14d411d867a 0x70c08e807b00fa 0x44001841d0eee) (w 0x451982550826 0x116c0fe85168007 0x95406780010022 0x2a243cb40038006))) (q (q (w 0x15241e140cf8802 0x209428a842d02ee 0xa344f5411d851a 0xe841d9853a8357) (w 0x19bc1db86fa84ab 0xa243dd42858012 0x1652144c3cd06d2 0x11cc412438781c2)) (q (w 0x6942f5438d881e 0x6360c68158834b 0xe5e1d083b30351 0x3ec44543c3876e) (w 0x149c1bc4409881e 0x2ac21bcc3d10686 0x1e14052432f865e 0xbc1b440a5879a)))) (q (q (q (w 0x1c1c3ce436983f2 0x13ae1db87e306c2 0xa6414982d904e9 0x38c06e80cc8a2f) (w 0xc6a066ca330386 0x149e02f82a9065a 0x4d622c8135089d 0x2022d0c34306c9)) (q (w 0x162e519858b0b4a 0xdba2e2c34506c9 0x17142c5436f8172 0xedc53e84ea8bf3) (w 0x190c534863c89d7 0xc3c09a82048c1b 0x1834010800b010e 0xf1414e83ff05d6))) (q (q (w 0xea405f836506ce 0x13fc19d84f513d6 0x192209ac8fd068e 0x4d41d4860d9442) (w 0x1ba4534874a826b 0x207209ac1350da6 0x1a5230bc0e30f0e 0x217c34a462f9222)) (q (w 0xd8401286468c6f 0x87433e83b7013e 0x9452386e8804b 0x20a444186b90366) (w 0x9609a87d30e96 0x1cb209ac5bd0169 0x1b9400185bd94d2 0x1b8e00180250d9e))))) (q (q (q (q (w 0xe32383c3b714c1 0xac144476581b6 0x4c409581c71556 0x6cc23781dd03c6) (w 0x1e9408381ee8513 0x14723bac4f509ee 0x71c4b347859416 0xd1c1ac478783c6)) (q (w 0xcec1ad478f8742 0x244433b479d86ca 0xcec27488da8cef 0xb641a385048f77) (w 0x20723e1c0d701b2 0x1f260e18b9111a2 0x1e123ebc92908a9 0xbcc1b047858402))) (q (q (w 0x1f7e29687a10e0a 0x1fae1d083b3166d 0xff23f9c3530ff9 0xcc41fe48078656) (w 0xb6616c82789077 0x176a3d8c3dd0f61 0x1eec1b24845849e 0x38c23683f3070a)) (q (w 0x211e1db86748f77 0x2a0242fc66f0d2d 0x183243bc9750252 0x1a5a445c6750856) (w 0x228e33f8897876e 0x18bc37048c38d3e 0x15d2467c7570d8e 0x1e6440e48d1899a)))) (q (q (q (w 0x236e38386708f33 0x1b82471c68d0d2d 0x13d444287570c2e 0x12c426d84b50f7a) (w 0x1ef610e849902f2 0x1e842a884fb119d 0x6cc13082430f7a 0x217a3dec21d138a)) (q (w 0x1ef647187bd0856 0xc8c3ec82450d5d 0x60435886bf035e 0x12d449386808303) (w 0x90c4b285750a16 0xf9433a81b304c2 0xe5c338867f0d16 0x1ef610e87bd076e))) (q (q (w 0x217e34688970ce1 0xf3444587991185 0x217c0d98a471117 0x10ac33a48cf843a) (w 0x19fc3cc867291f7 0x291c47d88cf076e 0x1ef41e6885f0366 0xedc3384799843a)) (q (w 0x1aba3dec52d0aaa 0xe142aa851f0f8a 0x2c446d48cf87e6 0x1ef43638895119e) (w 0x1b84215868a919f 0x14b43ab87bb11b7 0x1eee1f983850aaa 0x14b43ab867711b5)))))) (q (q (q (q (q (w 0x15642aa849909f6 0x1f0449085748cef 0xf1433b83b70d16 0x6cc13382430f76) (w 0x1a2a33bc8cf138a 0xc7403747078e0e 0xe5c5b784b100be 0x126417b83b71336)) (q (w 0x1c1c29687c10aaa 0x14e433b80b10166 0x2bca037c8cf138a 0xfd459582ff0b42) (w 0x28bc001853907e6 0xbfe03783cd1302 0x15943e2825b1115 0x12c61e685550a3e))) (q (q (w 0x12c41db88050ce9 0x1e64467806f05fe 0xbfe0b681bc80df 0xaf220cc3e50831) (w 0xcec1b244b18086 0xda41c381dc8cef 0xe1e10485c50386 0xfcc383c38511c5)) (q (w 0x118c4a387a08f33 0x12d41fb86bd070a 0x15cc2ba81810a16 0x1e641e283cb078e) (w 0x14b413482630486 0x1e620c0c21d0d8e 0x60410e83cd101a 0x20b20c0c21d101a)))) (q (q (q (w 0x15d21c3c3870386 0x12ac26d84b50eb6 0x1a5a3adc7a10932 0x6cc3ad87998d56) (w 0x24ac5198387108e 0x6cc23782610486 0x1a3c44b8672870f 0x18f21c3c3870eb7)) (q (w 0x154427d835f0532 0x12642ba868b076e 0xfb454884e1096a 0x9841218387078a) (w 0xe1e10e81b308de 0x22ec0958b0b0849 0x1a04212c1130702 0x19bc0ac86751692))) (q (q (w 0x10ac11b82310d16 0x11bc0d980b3070e 0xd045ce84de8463 0x1d943404237896e) (w 0xe343508696870f 0x18e411b8387076e 0xa2406d80dd0bba 0x260c49584130a72)) (q (w 0x1bc118824d079a 0x217c0d9846f04c2 0x23ec3ad821d0302 0x6cc0378231148e) (w 0x37610e818110be 0x6060de81910891 0xfca118c7bd0d8d 0x12641c284db15ba))))) (q (q (q (q (w 0x8de29687c10aaa 0xa2635588970d15 0x99c0d98243046e 0x14b43cc42378366) (w 0xc744eb43878aaa 0x1264256818116de 0x1a2c02f87c107ca 0xedc1d983971336)) (q (w 0x2c405983870a72 0x3740378231046e 0x103c51582548303 0x118c2968a190aaa) (w 0x60422d846f13e2 0x28ea06ec0dd00de 0x1bc06e83cd0cee 0x221427a835e80df))) (q (q (w 0xbcc24c84db096a 0x6cc29687050f42 0x142c20c8b0481bb 0x90c06e87eb12ca) (w 0x1ae439f81b304c2 0x29f410e806f00aa 0x19f206ec06f0e96 0x1bc06e8181876e)) (q (w 0x154427d8a0c81bb 0x261a118c3410932 0x8de317861709f6 0x1cfc01282310e81) (w 0x19f421586d3046e 0x3742ad821d00aa 0x15603786b90366 0x15206ec0250e81)))) (q (q (q (w 0x155202ac06f0302 0x1543a5852d0302 0xd0406e423180de 0x6cc118855b0932) (w 0xedc21585590d72 0x15602a806f0cfa 0x9a413181af0411 0x3761db81f280df)) (q (w 0xe620f9c33b0f49 0x8de4be8231958a 0x38c40e87870d29 0xd7e0e2881c84ab) (w 0x4b4585899f0db5 0x102c46f8113088e 0xedc4bf8a40825b 0x12e414f87a8870f))) (q (q (w 0x14e42d082308733 0x105c1f88a330006 0x105e11d846d07e2 0x5bc02d81f306c9) (w 0x10c02f807100da 0xedc1d9899b072e 0x14e419381690f3a 0x16e42f8417063a)) (q (w 0xc7c1f883850f39 0x18941af405b80b6 0x2dbc4248b1b0c56 0x9840a3822c83e7) (w 0x11b40968209098a 0x177c2f282cb0c0e 0x1832096c5e10c76 0x4b433a83b701ba))))))))) (q (q (q (q (q (q (q (q (w 0x2a445b7849f03e6 0x181c1fb80b10366 0x28cc00185390462 0x161c1e383cb079a) (w 0x11b402d823b0a1a 0x37642f83e700aa 0x11b406e849d16dd 0x61431240dd90be)) (q (w 0x23cc26d412d9092 0x56c24f86730eea 0x90c096822d070e 0x99c0b4821d040e) (w 0x17940d98327101a 0x28cc29c85df0c0e 0x8ec1e383cb078a 0x217c23685870a5a))) (q (q (w 0xfb41f380550a1a 0x374191805b01ba 0x11cc15e405b9186 0x10b42a48a7c81bb) (w 0x116c50c828d081e 0xccc196853a825b 0xccc1968940828f 0xa341db836083e7)) (q (w 0x10ca116c68b040f 0xc9c325435f89fe 0xd8c14e82b50086 0xc745108a0d0676) (w 0xa341f983f5070a 0x8c1af835c8767 0x17c021800d00da 0x15241cb899b065a)))) (q (q (q (w 0x2b6c0b48a7d076e 0xecc1e6822d0a5a 0xf9c02a8539051a 0x29f402d400d80b6) (w 0x6f427a877a845b 0x1c40368a3b02de 0x266c02f832d0086 0x14b411683b7072e)) (q (w 0x15428685390b0e 0x2cc058805b07ce 0x118c096400d801a 0x3402d83e700aa) (w 0x1a4c44b8674801b 0xa1414782d280b7 0xd6c3f1835d072e 0x1c600183650676))) (q (q (w 0xa3402384810579 0x1e3c19681a8825b 0x1944146812d0666 0x6f612285d282df) (w 0x2a6a116c29d0fad 0x17442534285865a 0x94c31d8641000e 0x3a4274840b02fe)) (q (w 0xb8c17482370842 0xba426c88c30462 0xc29c894d0462 0xf34519800d024e) (w 0xfdc03883c70796 0x1e1fb838514fa 0x8c6303862500dd 0x8c435188970d05))))) (q (q (q (q (w 0x1c51983230b92 0x1e03883c70796 0x924122862b09c1 0x28cc46181f704ba) (w 0x81c0b742318386 0x1c1f680b30462 0x1c41e383cb001a 0x22940fe875a800f)) (q (w 0x14b40068adb02d2 0x1c41e68289000e 0x180c2e7400780b6 0xa3413b82b880e3) (w 0x228a0b7c409008e 0x81e003859308d2 0x8c617782eb0859 0x5be1c680d302dd))) (q (q (w 0x214c15c4207840e 0x8de1468047025a 0x125a129c4630d01 0x9e2144c45b046e) (w 0xa24006435f8016 0x1c22d8207000e 0x15f43ef4007801a 0xea4471400d8752)) (q (w 0x2bf2103c0070d72 0x4ac4bd80130b22 0x45c56c827d1616 0xd8419d81130702) (w 0x1c041ad86e9160a 0x6cc23188df0816 0x604003873f040e 0x60453e4117800e)))) (q (q (q (w 0x21b208bc007022e 0x1c3408b4181868e 0x23b459186f08513 0x1e6425b893d048e) (w 0x12742ab821d04c2 0x9f44bd8499093e 0xea41ad89eb09f6 0x118c11d81b30afa)) (q (w 0x1a5a103c207022e 0xa2410383978d3e 0x45c0d581170752 0x1d0435086b2822f) (w 0x46a08bc007022e 0x46e26c8b1b093a 0x1c34e88970cf9 0xa264e88594840f))) (q (q (w 0x29a43cc43b38412 0x82c37044098752 0x1f7433644178496 0x1b845b580b10192) (w 0x82c38d8b248193 0x3420484170192 0x1bda064c207022e 0x82e0648207001a)) (q (w 0x1e8c599815d0681 0x23b459182a30c56 0x1bbc25b893d0732 0x49c123824d0816) (w 0xf1451a811a8683 0x2fc4768b230546 0x12dc49e89f50732 0xea409383410dde)))))) (q (q (q (q (q (w 0x45c064820b0dd6 0x32624b82071466 0x8da08dc0c7144d 0x32608b80c90902) (w 0x32435088970d01 0x14b42be87f28193 0x3241d48007004a 0xaa43e14007840e)) (q (w 0x13ec27a890d1382 0x96510835b09fe 0x45e2ab882b03dd 0xc5c13480b107fd) (w 0x1a343e184590366 0x45c10e86b301aa 0xa1c01282af0562 0x13d427d850309fe))) (q (q (w 0xea4064835b13d6 0xe1a012c207000e 0x7f4206420b89f6 0x81c00380250d66) (w 0x962a58a28800f 0x23a2103c2990865 0x81a158c2990fda 0x152402a42078206)) (q (w 0xa3421681ab14fa 0x324239816f081e 0x199c3e64007800e 0x156100887f09ea) (w 0x1aba064c0b30ca1 0x45a0d5c6c70496 0x13ec2818a4105e6 0xedc11c87e306c2)))) (q (q (q (w 0xbce1bf83ba822f 0x22b218bc38f0a85 0x80433943418166 0x10260868b5a870f) (w 0x2a8a206c4991119 0x1a2a20bc3870d9a 0x2d8220cc67d0afe 0x126435d81dd081e)) (q (w 0x1af4290888d11aa 0x1ae42bf86c714da 0x144c10184170d8a 0x105e1c381c30d9a) (w 0x10860e180cd03b9 0xd6a224c28d1409 0x77224ec3470736 0x92c20c449f81b6))) (q (q (w 0x136a20bc675082e 0xd4a20cc49b08d6 0x129e1ce852f141a 0x1ce2274c729068e) (w 0xff427485cf8006 0x6dc5b444e9873a 0x29543ea865f0dce 0x1746297839d06a6)) (q (w 0x1974396824b04c9 0x295427a84a70dca 0x452689c706a6 0x13a42aa821d0ba2) (w 0xff4058852f05aa 0x61ce84010182 0x19740db89930aa9 0xe742978003000e))))) (q (q (q (q (w 0x87454e865e84cb 0x4132852f0aaa 0xe7420080c10162 0x30600186d08003) (w 0xc37d42658d9e 0x5d455e4353800e 0xc55844a7885e 0x12f42b344e99346)) (q (w 0xe8c0c043cf879e 0x8a41108b288303 0x174610482608acf 0x15642ab852d0b0d) (w 0x179602186568bc3 0x21c021803d0c95 0x18ae115882c8c2f 0x7c4219838513ed))) (q (q (w 0x40c14c82b111ca 0x18be1c482ca8563 0x18ee37380030dc9 0x12a62ee86390951) (w 0x187231cc4710861 0x982325c5250a46 0x103421a4651844e 0x78c0ef80db09ce)) (q (w 0x1c38f440d844e 0x1c132466f8006 0x58409546778da2 0x1a7a349c0df12ea) (w 0x239c3548a170bda 0x11f406c80d3029a 0x62c02081be8d2b 0x354069814d0272)))) (q (q (q (w 0x11c42f6413982a2 0x53429c8a170d3e 0x7b20a6c0d901a6 0x62e06980d70402) (w 0x4e610184830271 0x18220dfc6a7086e 0x194c12581bf169a 0x1a9c004818b0c92)) (q (w 0x17b634a869e837f 0x1a9c0c58b4d0c91 0x15ec0ec46538012 0x285c2f641d98a0e) (w 0x194c12181d90d52 0x6fc31e843702a2 0x24353818b0c92 0x6fc09c868c837f))) (q (q (w 0x2432186a7086e 0x80c23c87f08273 0x11dc2bd801c837f 0x54406c80d5149a) (w 0x18240a686a90a12 0x192409c86a1037e 0x7600486a70316 0x87411381ef0d1d)) (q (w 0x190a09cc0d301ae 0x1ebc1ea414d8496 0x62e0d9841882a3 0x11cc23d86330c12) (w 0x2aa434641bf8012 0x136413e81b3063a 0x18cc24d886509b6 0x4437d8139071a))))))) (q (q (q (q (q (q (w 0x34c00481bf0d36 0x1bec1c68592837f 0xf560df80d30012 0x19220a6c0090299) (w 0x4ec0fe819f0ca2 0x244f980470fe2 0x6fc22d80d501a6 0x228422a44798d42)) (q (w 0x11e40a6863d0a16 0x116c34d83d5067a 0x2406c80d5037e 0xd4c37f414d8d42) (w 0x2425a814d0d52 0x18cc09c8952829b 0x241a986a908e6 0xf5646a8632837f))) (q (q (w 0x4437d8139071a 0x1aa429086a101a6 0x291a23cc00906a6 0x7f40cf8649044e) (w 0x34c02387f10276 0x241a986a901aa 0xe3440986988277 0x4ec304846d0d3e)) (q (w 0x1a6c06981bf08f2 0x4ee14e86a10012 0x114a0dfc45b08f1 0x240df86430276) (w 0x4ee350869b01aa 0x6fe1b083850a8d 0x18cc37d81390936 0x116c23982af0022)))) (q (q (q (w 0x18f4285845108b2 0x1a6c1a986a90276 0x36406a86a1029a 0x29f41ea40d58012) (w 0x4ee0048543070a 0x7f43048b030c85 0x35406980d703da 0x1fec2a340d78012)) (q (w 0x28fc319849b13da 0x4ec27380d70c92 0x116c00886fb0272 0x241a986a901a6) (w 0x35c40e86488277 0xe14304854309ce 0x4e443a8361008e 0x36406988250c66))) (q (q (w 0xd4c35480d5086e 0x126c4bd40d78012 0x18cc1f480d704fa 0x10dc06c80d3104a) (w 0x241a986a901aa 0x118c00840d38276 0x354069869901af 0x107c0df401d803a)) (q (w 0x89c3b440d384fa 0x3661d78a7881ab 0xee42ab84ab12fd 0x4ee03d896c8273) (w 0x26004801d0dfd 0x26f200ec3a71199 0xeac1b0414d8712 0x11445298216837f))))) (q (q (q (q (w 0xabe2848471116e 0x10021eac45d11e1 0x216c52343e98736 0x14fa20fc5210496) (w 0x65c26844598942 0x263a227c455089e 0x11e622d8469105e 0x1bea26cc4771381)) (q (w 0x235c48c45579476 0x155c319849b01c6 0x9d423780110df6 0xb3c16989a304f2) (w 0x20ba2abc00905ae 0x285c319459388fa 0x194e0da84e08bdb 0x164c2f64695864e))) (q (q (w 0x9d413d84e90c6a 0x2416b82cf05a6 0x9d413c835c8bdb 0x17b4350c0090d3f) (w 0xd4c2ab86348bdb 0xb4c4d185ed0e26 0x155e00482d7059e 0x216411580e70c01)) (q (w 0xae402283388bdb 0x11c15c40458566 0x9d4008845b0d47 0xb4c16b89a304ee) (w 0x155c3048009059e 0x1a8a350c6a10df6 0x182435087030906 0xb5c13b82750aae)))) (q (q (q (w 0x155e00482cf05a6 0xd64319856d0df5 0x1141fc864503d2 0x18a43e385990566) (w 0x268c13c827704ea 0xb4c16b848303fe 0x155c3248009059e 0x9041ae86fa808b)) (q (w 0x114389835308f2 0x268c13c827504f6 0x2416782d305ae 0x1a7c37d40458aae) (w 0xb3c16989a30022 0x11520f4c00905ae 0x42c089864508ee 0x3941d941ff84f6))) (q (q (w 0x2c2c0fa842301be 0x18240ff826b0c52 0x11428384d90c8a 0x90613d800904ee) (w 0x18cc24d84e709c6 0x1c0c13a85390b26 0xb3c16982d703d2 0x18cc42e827b0012)) (q (w 0x14e40f487030b26 0xb3c169827b04ea 0x1362135c00905ae 0x148442e43538a12) (w 0x18cc135863d08ab 0x14e40f487030b26 0x9d416782d305ae 0x7a6321827b0012)))))) (q (q (q (q (q (w 0x230431e857f1165 0x190c26c81ff0c8a 0x164c319827709e2 0x182413a827b0a72) (w 0x9ae00482cf008a 0x126c46082410c79 0x14e42c986330816 0x9ec0048275059e)) (q (w 0x13640ff81c10c8a 0x182413b827b0a0a 0x2cdc0d4826b008a 0x9e41ac86fb071e) (w 0xb5c16782d304ea 0x190c0f483850012 0x1914491863c83ff 0x190c0ff85090a0e))) (q (q (w 0x164c31980450c12 0x9d4167827b0a72 0xd6437d41ff8012 0xe140ff87130022) (w 0x268c13c827503d2 0x2416782d305ae 0x18d41ae84e883d3 0xb5c13c827503d2)) (q (w 0x7a600482cf05a6 0x1c0c32285091381 0x7a422d846f08ca 0xb5c13d80450c12) (w 0x2416782d304ee 0x2d040eb8432808b 0xd0c5cb836283af 0x7fe2be800083d3)))) (q (q (q (w 0x9061598ae7105d 0x9ae24984bd1391 0x1bfa13dc0370dfd 0x53c4e642cf8076) (w 0x2c02242d38816 0x2bba1acc33105af 0x285c45844798afe 0x13c6447881c89b3)) (q (w 0x155e001838f0ee5 0x1563e3848300a9 0x29dc2b6c0270c79 0x15610080550f0a) (w 0x286a1fdc3fb0b09 0xfec46545938402 0x1e1402a820113fe 0x18f202ac59303ca))) (q (q (w 0x146a02ac0550206 0xd6c1b084f513f2 0x8042c9817300aa 0x1dc4370872d0b2e) (w 0x7961c883f680ab 0xd8453e80270211 0x164e11385d487f7 0x28f22cbc02706c1)) (q (w 0xedc3454599851a 0x13d428c83e70b0a 0x18a6013859706ba 0x104c45885991475) (w 0x16660ea86290212 0x89c3b9890f0d15 0x18a406d881e8c53 0x754082817702e6))))) (q (q (q (q (w 0x44c0d9821a8c53 0x1d82321c6c70437 0x4140bb86430892 0x4260ea80db0212) (w 0xbb419c44498dee 0x21d415e82a903e6 0xd1c1f385130572 0x1f243b941f386ba)) (q (w 0x293445884d90ec2 0x1bdc36381f30a2a 0x165c1ae84fb09ea 0x1664224801f004e) (w 0xea42cb862883e7 0x11260f9874b0b02 0x10121fdc1d507f5 0x7c04384170a6e))) (q (q (w 0xeac4a083df0212 0x2fc1fd83a70736 0x1bdc0f9874b0892 0x15b41ae41098ee2) (w 0x120c101851b09ea 0x2352084c1090ee2 0xbb415e41f389ce 0x1cb4084805487f7)) (q (w 0x1d5c41b8b1480ab 0xed41d1800a8213 0x59c0b082688893 0x13661a3835c82cf) (w 0x18f229bc1c3152d 0x57c0d2456d803e 0x9a427381c504c6 0x1d5c1138a970a6e)))) (q (q (q (w 0x1dac07b80fb0dc2 0x1cf4003877301b6 0x57e31e872d00aa 0x5640cf83750cd9) (w 0x8740b982690682 0x1aac04b809f042a 0x1b4192866c834b 0x1dac0be80610fb2)) (q (w 0x89c27841c58e32 0x3f408086e10eae 0x8bc2ea86e084c7 0x5640468095043a) (w 0xf2c18e81c504c6 0x25741fb8941078e 0xed41d183f312de 0x36c35581a5070a))) (q (q (w 0x69601180070ee6 0x6943a583ab0b2d 0x57c36380b70c7a 0x1cb439e868b0ada) (w 0xac4084415f80aa 0x8740b9823f03ce 0x36c04b809f042a 0x69601180b10ee6)) (q (w 0x2dbc58d83c70c39 0x6cc18e812b07e2 0x19b402f89f100da 0x1d2c4a080b305fa) (w 0xeac1da83a312ba 0x7c01181a5070a 0x1b1c05880db0e32 0x1cf431e80070ee6)))))))) (q (q (q (q (q (q (q (w 0x1a2c0af80550e5a 0x25c44f809e8047 0x1b84113810882bf 0x36c31e80f701f6) (w 0x1cb401180070ee6 0x18e2011c73d00aa 0xe8c1ad4055881e 0x696271853c8213)) (q (w 0xffa0e2c2990bf5 0x37415541e78756 0x8413a40dd807a 0x85606281bf010e) (w 0x8be16682d5077d 0x218a131c0b30bc9 0xac61bd830d05da 0x16041d480cf0929))) (q (q (w 0x276443140cf817e 0x2fc1d7839f0f2e 0x22cc42686e086eb 0x126c404890b06ea) (w 0x33c13243758daa 0x2a3436b40cf8dbe 0x294c370824b14b6 0x33e067847d0d92)) (q (w 0x1b7c2bf8a6d0dc1 0x2d21dfc0cf0b02 0x1b2224ac5d30b72 0x75c0af43bf877e) (w 0x20ba0ebc053052e 0x75a14bc40f0522 0x19242078297075e 0x23641c380c508e2)))) (q (q (q (w 0x33c2c083bf0dae 0x2e0c4968408819f 0x1b7c4a982210452 0x1b8435685810496) (w 0x294c4418a4b0d92 0x33c36a86d90d96 0x1c6c49341d7801e 0x1b5428687bf1032)) (q (w 0x1b840eb86d7019e 0x44c36443bf94a6 0x33c36a845d11da 0x4f406d8a0e8a7b) (w 0x42c29e86ad0076 0x1c6c24d845d11da 0x1b5452986e1077e 0x75e0eb86d7019e))) (q (q (w 0x145427a88fd04c9 0x75e0eb86df0b02 0xefe36f8a2104c9 0x1b7c1df83a904c9) (w 0x1b842bf837484cb 0x33c36a81b3169e 0x1b5c24186ad070a 0x33e13281d708ee)) (q (w 0x234a1bac0c50ce5 0x27741e284010a26 0x1b5c1ba84790dc2 0x33c13281d708ee) (w 0x75e25e895a819f 0x1922067c0cf0c91 0xfec51042658f4a 0x4cc1898863052a))))) (q (q (q (q (w 0x99427f83471382 0x33c369851b010a 0xdd632488830a12 0xc5618a80ed045d) (w 0xaaa1bac47706e9 0xc9c15a8657062a 0xc5601e86d3063a 0xf4196895101d9)) (q (w 0xefc3298656877f 0x33c29c845d045e 0xaac59f43fb8936 0xf418a83fb10c6) (w 0x192429c86d7019e 0x18341a3837506ae 0x9942838a450d5a 0x9945ab86e084cb))) (q (q (w 0x1b5c36880cf0da6 0x10c5ba426586ea 0x30606086de862b 0x1b7c060875b0d9d) (w 0x31e06384068183 0x25ea1abc6910805 0x10221fdc49b08ba 0x6c2ca45158392)) (q (w 0x15b604780ae8a7b 0x192210cc0350431 0x13fc1ae4599806e 0x18a65b186d08b73) (w 0x18e63698385063a 0x9f404a8a8b0869 0x219c1a7804d01ea 0x16244c8856f0332)))) (q (q (q (w 0x10743ff80c30a16 0x1b4419e833913fa 0xdf41bf86390dc2 0x1a3c1dd83bd05aa) (w 0x143417682b1070a 0x30e367845b0cee 0xcac431839f0ce5 0x30e061819985da)) (q (w 0x20ba1dec32b10c5 0x116c3ff828d081e 0x1074061867705da 0x66e0cd85788187) (w 0x60431cc32d10c5 0xc7444c86570ce6 0x1b4400886cf05da 0x19ca321c3850186))) (q (q (w 0x190c322c6d30756 0x30c36880110d9e 0x1b845b186448c87 0x1b4400886cf0c86) (w 0x30e1c2831d0186 0x1b720ccc1990da5 0xb544e380c3149a 0x30c36e82b106fa)) (q (w 0x190c31486e08c87 0x18e40cc8385063a 0xc7444c462985da 0x195a31cc199070a) (w 0x1b22314c6390c52 0x126c5b74639889a 0x1b542358ba88c87 0x15e425a84cf052e)))))) (q (q (q (q (q (w 0x2b2417f806b0156 0x14e43248049012a 0x229c3df85130172 0x304131864911a6) (w 0xfdc05c86dd0a0e 0xdfc1be82b1070a 0x218c22686e10672 0x30c18e80c10d92)) (q (w 0x6641f382ed0c52 0xc741fb40ab8ce6 0x16e2131c199070a 0x192436a88030532) (w 0x1664043851304ca 0x98c05880b30cae 0xbb405582d50776 0x30c36e80c10a72))) (q (q (w 0x1b44314819907ce 0xd3c4da83508157 0xf601e82788187 0x10020ccc5390181) (w 0x30a131c4050156 0x2de2061c33d078e 0x15944e481890a52 0x3cc01442658a42)) (q (w 0xac61d1895e81e7 0x17432480f302b1 0x178c039806b05d6 0x1a3c05c8097011a) (w 0x92c28840f3809e 0xdf610186c48673 0x5b6109816d0319 0x63642b84e70c55)))) (q (q (q (w 0xbea00ac0150505 0x7ba025c2950096 0xa5607f842f02f2 0xbee35a80030d6d) (w 0x10b21bfc0ff175d 0x4436844cf8a2e 0x173c39445138dba 0xbe417a8a048a2f)) (q (w 0x148426a888c85eb 0xe9c29d42f9844e 0x25cc2b344d58736 0x148432188d5097e) (w 0x166606e81048a53 0xae016802b1111 0x1c6153807106e5 0x7e2153c4e71035))) (q (q (w 0x15021b9c1f706e6 0x586114826102c2 0x7fa2a0c4631431 0xe9c41d41ff87b2) (w 0x5be240816e8b73 0x1c2254c4890951 0x5bc11b4071805e 0x8de20782ae82df)) (q (w 0x1a4a09cc52d0271 0x260413242af88c2 0x1cf452386e684cb 0x18a602382ba8b9f) (w 0x1032321c46f0d89 0x1403f440d9742 0xe2c5d985af0b4e 0x90413e834f0726))))) (q (q (q (q (w 0x204c3bf829d060a 0x4422d833d0006 0xb94521407f9466 0x118c065807e85cb) (w 0x271420780030c86 0x212a03fc0110a82 0x31406c829d078a 0x9f44f4882f0482)) (q (w 0xc22d807f0fea 0x444e28541081e 0x4422d840c80ff 0x175424c8a988197) (w 0x89c13e834d152a 0x57c0b9809e881b 0x2d040af45a7955a 0x15dc0af45af8c1e))) (q (q (w 0x169c2d7842e8aef 0x10341a783850bab 0x7544f480c50196 0x1504321840f00fe) (w 0x4422d833d138a 0x5fc137407f8006 0x1ddc137c07b00fa 0x1dfc19e8011083a)) (q (w 0x1a3e07a8a028c8b 0x1a3c3ff826f118d 0xcdc2d785770c8a 0xd3c314838506da) (w 0x1dfc13e829d0fea 0xf9c45287091026 0xc008845b067a 0x4203fc07f0692)))) (q (q (q (w 0x112129c07f04a6 0x103c22d8673132e 0x9be129807f0022 0x1ec03e85bb0ce9) (w 0xc13786890196 0x1404129843700fe 0x1fe05f801100fe 0xd3c1a889591369)) (q (w 0xf9c41483fe8197 0x45608a89c884a7 0xde2137c08f05ad 0x186c27740898112) (w 0x59440f433796ca 0x150a115c22b171e 0x1c821a4c52306da 0xdb639883518006))) (q (q (w 0xaa426589cb0565 0xa2159c4770266 0xbac0af809f02e6 0xa44218437985da) (w 0xa2c17944cb88e6 0xa404f8095051e 0xe7c532428b8092 0x16ee2c18af08a03)) (q (w 0x1c8a14dc43b0535 0x116230dc003000e 0x1c35a42e385c6 0x80428c44598d8a) (w 0xfa61ed83e88a33 0x18a620082ed0809 0x83420383af0d11 0x1404344443d887a))))))) (q (q (q (w 0x2fc4ed843d07b6 0x19161378098887b 0x804347c8d30c69 0x1bd2348c0bf0182) (w 0x15fc3b9869114d2 0xeac510443d887a 0x1a4e089878a8d23 0xe0e047839f0705)) (q (w 0x1dba34fc211158d 0x1c2350c43d00fe 0x2c2c49688130876 0x232400840718022) (w 0xfc31a443b8ede 0x1dbc00886430876 0x103c4558352807f 0x1b142c6843b807e))) (w 0x1634232875e8b1b 0x58d8d8a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1153060607929073883),(1,16979255381),(3,139102516093015),(4,163),(5,119860593524869),(6,1148557008503054549),(8,66527433515093),(10,1459212463857246217),(14,1153045213960839328),(17,139649050722388),(18,636377653311096785366848798888),(21,47832446869511),(26,14228807835),(28,112713230590085),(30,14161297545),(31,1135043453861421141),(34,132),(37,71334740884036637108084869),(40,7231902889800170012805),(42,1121523316177797284),(45,16980287542),(55,1819512527600934944),(56,36573216159660210968133651),(58,68723637968928),(63,123703179010133),(68,85233956170207278378991634),(72,4685968447862754230310),(73,563007134804508708),(82,70126220505421030774784055),(85,121510062096436),(86,140203236384913),(96,12080611380),(97,2150183035314890562401150941380684),(99,9445746396615687774353),(100,85771571437601),(101,309515236361441714717917298764),(102,2150079035656319750811386629996548),(103,136904298627124),(104,218259904036963),(105,7858875980883658506277),(106,572025878663045173),(107,66527366406229),(108,1013431975707672733),(110,8449545647744521633925),(117,10773348923201055662084),(118,936835043887792261),(119,10773348927599370608644),(121,544755581375411631894677225524),(130,810742502202318980),(131,1026915284316102788),(132,120410819149981),(135,6789217039385266790492),(138,38388006931717495716503634),(139,1139536064345972893),(140,17614360195764928077432756408097587204),(141,1013431976714281105),(142,626472924587516475052981395624),(143,17614218290707897049534109230584750124),(145,11678318759),(146,15436488871),(150,125908377272489),(153,9187550532977523703905),(154,224856570601488),(156,9408979001010155683997),(157,14647097636781151133702),(163,981899629007347752),(164,1806001728584532012),(166,68726725288027),(167,468430992672546863),(168,262472306053458114634320543810),(170,17614319690372888063741565640026431525),(171,17614238573116594006839822205619388460),(172,102266259734690),(175,76170444013856571874582668),(176,68727664525357),(177,88255274419400942389723140),(179,7315234848),(180,1318928),(182,105016045478050),(183,127558718496937),(191,391858251249393671),(192,140202431127709),(193,62870489056614781230874760),(195,572024227046481959),(197,68726859538473),(198,68723033874473),(201,68723637919785),(202,69827377741879),(204,16980017204),(205,631424986976103888759909777562),(209,68723436593188),(210,4612240018362937671741),(212,119860593524892),(213,139649251532840),(214,32988368994321),(216,6789217039384394301477),(222,14499618258134516482092),(223,123709353918621),(226,69218862224589580804358277),(230,9408960999808268959913),(231,1148554809681158351),(233,12081062043),(235,21104030009140724628202379155176013868),(236,9408979025202230313134),(240,76472860044292305928298628),(242,563003285104599072),(243,8302034749398522790045),(244,563009333156831302),(249,68726255222835),(255,140204712927451),(259,8707894651364685815941),(260,1819512527802261548),(261,76472970765305638580125853),(262,1135026966690889852),(263,55528894382125),(266,1013427026496077981),(267,139654017376430),(268,628949711360424915627960148123),(269,56628540153892),(277,572025875844210733),(278,74357498236005658978082866),(279,1135030266232430748),(280,1044961022799651021),(281,7637731257222756966536),(283,9187519006130461589670),(285,8121049129),(288,9298203974172413575364),(297,123709958095056),(298,257522056647699677509469937670),(305,9445746397713320378420),(306,314474552378742799696000467005),(309,572025879132758064),(311,113263389155483),(312,32039670540121858879045636),(313,119860593524790),(314,13221773444),(315,13355991172),(316,14161297540),(317,9731907670),(319,1139536613564719249),(321,1459212463857246212),(322,1044962121035686024),(324,122407539562528203438440452),(325,5111721874083385571803871849808005),(330,8560320698772861894829),(331,9298203975272126578821),(333,2129868435642554402877100464947204),(338,1468220762757849094),(339,69827243204646),(341,15436726471),(343,463926289976598566),(344,986405427121201292),(345,76775977064533432580210785),(347,572016533283668015),(351,76472675441738631538278557),(353,311994441502579288907440308268),(354,9445746390018014355616),(355,76170886956403917052772485),(356,6936754982421794078853),(357,15053020595190753755202),(359,11342520406),(361,468430992873742368),(363,14631420108),(364,981900731069595780),(366,14315123785353289572356),(369,68727664648261),(370,4021840605965778468868),(371,468430992873914404),(377,9298167940976408625307),(378,1121523316177870989),(380,69827377479733),(381,139102449369128),(383,103915728519336),(384,11275608104),(387,572025877991931983),(394,1507473),(395,563017030140862524),(396,563000534513369133),(400,436900846203306001),(402,563003284902903825),(407,68010121088617062100770900),(411,2474706541639984282934696663859250),(412,572010482681323537),(416,53330340814865),(420,68725852823612),(424,1139536064278200407),(425,1121523315976487080),(427,633893310382759229058416877628),(428,123709689569486),(431,981900731069595810),(436,423386197420032007),(438,139103523471460),(439,9335043388883439165585),(441,10847144912743133675526),(442,1121523315103924276),(443,155037515333659),(444,5111684741020732039568157238689925),(446,1135044007711178792),(447,9335083949869669720237),(448,4464575966839121977352),(449,9224385468831423414429),(451,136901614075956),(454,127008962683044),(458,262472305979671137239970709570),(459,125359091261540),(460,468430992874070095),(473,2150190453584770414395176891072516),(478,8302016732800721780788),(479,932352885542494341),(481,139103053717710),(484,69825498669118),(487,69825498570814),(489,1153045214430208095),(490,572016533216993328),(491,123709823770784),(500,1153045214363558048),(509,68726389776452),(516,2150098843603716459575852614696964),(518,70126146709430938404036629),(520,2150185501824539485899431522484228),(522,1139511872942538909),(523,9482761497894420971616),(524,563010433339228201),(526,1035926878462746676),(527,69827377463351),(528,2150083988323245075547699384827908),(530,299612925378793129475670614032),(533,1153060607123431581),(540,124809201172684),(541,76170850062900373786124373),(542,138555177050236),(543,56630687973383),(544,262473513614020486333089488900),(548,995412629462950021),(549,139654688219262),(550,572025878663061559),(551,76775866388575340004491462),(553,1071984270166769830),(554,69827377799260),(555,1148557009912176828),(556,6198664521646495924264),(572,1148554809278431392),(579,98531291680769657035685929),(582,9150598491985956544632),(584,807168341448905568882312740905),(585,57180980633648),(586,32040076255883895471611920),(587,126459139006569),(590,15101288661),(591,90713736257586),(595,71335183677961894102368397),(596,37480722248663321169739820),(600,127557309071505),(601,138554371571884),(608,572024229798355023),(609,9408654724793481052317),(610,13503584176538181550126),(613,1040457423171911813),(615,71335183677961896652873934),(616,139654017433774),(618,8302030245798761267240),(620,14698586308),(628,1139530566720929996),(629,140754468642973),(632,4612140932571314167849),(636,9408947493957323702462),(640,1153045214564933789),(647,1576329145255452749),(648,53330475032593),(649,1116991670614401076),(650,2150098842696874520912291057254404),(651,139104865648760),(652,140754200477877),(659,1071983719807049873),(660,21104030009140725034102822315689001001),(661,5192928282917045557590630790832248),(664,391843405895991315),(667,68723168157732),(669,981897982156013608),(670,14942173484365392265222),(672,126455112474729),(674,828761848916811933),(683,9371513496330056687701),(687,136351791186040),(688,69827176153135),(691,2576175536713622981926657091674158),(693,14905446623357610328096),(694,8191340761509778399374),(698,1153061708313116862),(699,623988277988738370696996167824),(709,378313914779222020),(710,9297915686063780323413),(711,1751958533056086060),(712,1787965337157812228),(713,68725651185700),(714,1823994134176776196),(715,120960574595205),(716,4645186844559597642377512034304165),(717,4464566955791106752548),(718,12012937254),(719,140200551743650),(720,6308978775),(721,3350793),(723,76170444013854373186896029),(724,1117016417612955768),(725,3318037),(726,69827176136751),(727,9298226487219660783773),(729,3318043),(730,66527232188501),(732,1153045214564884685),(733,76776087821558519619510432),(734,1144030859222245429),(736,9408843893572164190248),(737,3252517),(738,6308945939),(740,3691372576),(742,1148554259388268664),(743,139643748581424),(744,14905446626106859192364),(745,1769972931565568044),(746,5111741693517791455431982830583965),(747,1783483730447679532),(748,1040457421158686884),(749,1819512527466643500),(750,1842030525603495980),(751,14352044320389790793794),(752,9335169523762027266236),(753,837766848812695697),(754,98965240840208),(755,37480611392548597437677612),(756,1153061707440578720),(757,38085074311363111413989420),(758,68726255165485),(759,33538796068897),(761,262463237929061735117369688068),(762,1143993478645817377),(763,3318085),(764,3468379745205874638852),(765,7231862353554427674757),(767,3252551),(768,67623992074276),(769,3318087),(771,14942340130748496445506),(772,11275370536),(773,6789217066326187851933),(774,120960574718004),(775,16913375373),(776,140204713124024),(779,12349341712),(780,129757943210210),(781,1139537157682937943),(782,37782953658532082238308398),(783,123153825923125),(784,15101001864),(785,37782953708079374922121269),(786,1819512527668027438),(787,3318111),(788,1153045214564819104),(789,562979093835259945),(790,12349317253),(791,1010196854899879905402200621122),(792,10773389486384832880644),(793,15301902436),(794,16912515196),(795,66498778860209895488528425),(796,6641399892414101643316),(797,16980279350),(798,17046732926),(802,8117495246118244843677),(803,15033466976),(804,12080676916),(805,4612240021110173220910),(806,4612176960270029594628),(807,33551491928950896100589612),(808,68723637919792),(809,486445939729702929),(813,8449568160242750955580),(819,1157564206751039677),(823,1139533859148005463),(827,139100301500468),(834,14610298722576773791788),(839,138550814441596),(840,123709353599109),(841,468430990793433129),(842,486445940870553617),(843,14765695138),(847,15053110685878018891839),(848,1135030809477701717),(850,2287666511357753499685),(857,139103322153122),(864,32040297805993102333558828),(870,138548934582325),(881,9372085527155850346583),(893,14228160596),(895,1081430),(897,1117012568181407864),(899,117109263409192),(901,135805055344773),(903,1148555906038276252),(905,16644079736),(907,32989040254996),(915,16711950505),(923,123707407442056),(930,554003234286264358),(936,59380607868976),(950,68725584339004),(955,126451958226998),(956,76473782579684614331105341),(957,1148555360443424943),(958,69827377741886),(959,6308946005),(960,779213455983091866),(961,563009333223923780),(964,12483723443),(966,279253416822562857),(967,139102919499972),(968,1153061708313116883),(969,8254898231),(970,8523595831),(973,16846127317),(975,4161200181),(977,2109620692289712716714784967737380),(978,14295908485),(979,16846069893),(981,140754199969961),(982,17181909161),(984,1148557008704381135),(985,101716973256744),(986,1112516666678870180),(987,572023680042401840),(988,1062975421309026473),(991,101712879058984),(994,69827176415287),(996,633901773896041289189075361833),(997,101715295535144),(998,135802304004277),(999,14765695181),(1000,30240126828564),(1001,139104932913377),(1002,136905774579798),(1004,262470492037476332793191841836),(1005,136905707946153),(1006,4161011729),(1008,1139546507760279709),(1009,139102516822173),(1010,34088820334630),(1011,309517654655852341339720425522),(1012,136901614280758),(1015,1148557009912398008),(1019,15053020599039849799746),(1020,46733808001044),(1021,14294949957),(1022,140754602959056),(1024,9445872513899069612189),(1026,69825498636343),(1027,1153045214564942031),(1029,14295867549),(1030,4026867744),(1031,69822679687200),(1032,59380608016401),(1033,5839167558),(1034,69827377725500),(1035,1121512867863625780),(1036,136901613240372),(1037,69822679760934),(1038,454896551270432809),(1039,32989040255012),(1040,4612154448320481894468),(1041,9224322400842373619866),(1043,495453140528291910),(1044,1319008),(1047,9298203974172413624516),(1048,1139514621721690274),(1049,77078245480485829779751074),(1050,1139514621251829917),(1051,1144039658134380649),(1052,554002134774620196),(1054,1139538264443338957),(1055,4058752127206357917734),(1056,34088551882790),(1057,851279847053607069),(1058,122106193731488467680346156),(1060,55528894308390),(1062,69827377856604),(1063,69822679785510),(1064,125352715067446),(1066,68723033899040),(1067,8389607469),(1070,68727664844892),(1071,139102516477992),(1072,563017029469773901),(1073,981897982156111924),(1074,4612172464368527114300),(1076,563003285440069692),(1077,9482747975546707083364),(1078,1148538865957093533),(1079,101167217918125),(1080,8117414157133615865989),(1081,619027450555899340452879679645),(1082,127558785466504),(1083,36574064813484140019458089),(1084,9445872513899338244253),(1085,9408965512754617868478),(1086,1148553160883396798),(1087,136905708339381),(1088,108308070047826),(1089,16711999657),(1091,3691421734),(1094,68727664902197),(1096,563000534983155732),(1097,125908847075461),(1098,1144006670839177256),(1100,53332488618001),(1101,16711999672),(1102,16912752764),(1105,1139536064345817188),(1108,6510313489),(1111,68725986992145),(1114,69827176489054),(1116,8117414164280642871441),(1117,468430991934283783),(1118,136905708314808),(1119,68723168157716),(1122,3136216737647807332357),(1123,125352446599222),(1125,828761849185173637),(1128,9445881505703953678511),(1129,12349341829),(1130,68727664844860),(1132,136904701681848),(1134,990895284665188509),(1136,1035944471051493460),(1138,124806919266468),(1139,140204713124072),(1141,9445881521099733065791),(1143,8523726907),(1146,8117414159882596360325),(1147,544992186539229222),(1148,97318457376933),(1152,572013781216305193),(1153,117112082342021),(1154,9445881518899099295799),(1155,1130533264211607716),(1156,140754199298102),(1157,98966516506685),(1161,563005482785480745),(1162,69825297080375),(1163,1747442840008957956),(1164,4612172464368527310884),(1165,1157563659411259561),(1167,9445881522749001416894),(1169,572013784303329321),(1170,1139540462862303411),(1171,495452590638030889),(1172,11207630898),(1174,4161200147),(1175,136354743525417),(1176,53332421550148),(1177,130307430523052),(1178,114910844272744),(1179,3837386691973973729321),(1180,3837386693623241170985),(1181,563007134804648013),(1182,69825901404230),(1183,30239925542919),(1189,53332018831392),(1191,563016480653590596),(1193,69827377799228),(1194,4612154448320481894436),(1196,8389484636),(1197,2535563671855448907461402672087084),(1198,8389361723),(1200,495453140125351953),(1202,9445881522749001294014),(1207,68725651120160),(1208,4612154448320146350157),(1209,563007134804615245),(1210,486445391383175204),(1211,262473817100029646078455365636),(1212,3837386691975785865248),(1213,486445941273698372),(1215,8744783632612264771741),(1217,8523595835),(1218,3837314625581896466439),(1223,1026940575633997924),(1224,631425591586668718407550746814),(1226,626467786025566774630070681732),(1227,1044961022799421573),(1228,32040223973969267557703684),(1230,68725181653069),(1232,1819512527466668073),(1233,119860593524822),(1237,463926292258414633),(1238,454896551404675113),(1239,906210193905181372407999758382),(1240,563007134804607024),(1241,563003286044188704),(1244,138001058799780),(1245,127557107327109),(1247,68722698330144),(1248,9076843046387410583720),(1249,3837386668332997222436),(1250,125355600846953),(1255,56628540227631),(1256,56628540227591),(1257,130300517253180),(1262,69827377815646),(1264,12349341841),(1265,140204444491960),(1266,563010433540988976),(1267,101166345355304),(1271,68726724984891),(1277,9740317738225044078596),(1279,8412544059460740776068),(1280,9335178527112722612397),(1282,1121526065091354820),(1283,1121527164602982497),(1284,1148557009912316094),(1287,59380540940324),(1289,69827377872958),(1290,9224493560170953719986),(1291,68726255165481),(1295,549493036112338997),(1296,14765695109),(1297,1076474674043977864),(1298,123709958094993),(1301,1148545463832297679),(1302,71335183677961894102442152),(1304,1139540462795194525),(1305,67),(1308,9445881514501254799550),(1309,15369674962),(1310,70126147096801536703266948),(1313,3689691126247949647876),(1314,16712122537),(1315,69823015346224),(1316,17181712591),(1318,17181909223),(1319,68723637919776),(1322,140754200477925),(1323,68727664844853),(1324,69827176546359),(1325,140754200355045),(1328,77380587534779238151618717),(1329,69825901346871),(1331,16711999669),(1332,8523276341),(1333,69827176489015),(1334,69827377815607),(1335,1153045214430625949),(1336,572013784035156023),(1338,69218862368687170989236274),(1341,8744603462786767626394),(1342,15369732309),(1347,1153061706366836926),(1350,69827377815614),(1352,60480119504937),(1354,68726725247029),(1355,68723033915428),(1358,4026794001),(1360,6510067729),(1361,4161241129),(1363,15053034108739421585474),(1366,98967322140813),(1367,51682885427238),(1368,981901280825409620),(1372,136904768397476),(1374,71335183677961894102401192),(1377,170161456337575601869779096912309474443270),(1380,138551150149807),(1385,116010826244260),(1386,9335097462319832539309),(1387,140754200363189),(1388,441397847418920998),(1389,1139548151658323985),(1392,544994935452770340),(1393,572025879535558743),(1394,563003285574426644),(1396,56628540252201),(1402,8388976672),(1403,454893802491289620),(1405,123314344747336099095494722),(1406,14610321265866765189166),(1407,454892702778163205),(1408,9408979023553500029150),(1409,56628540227625),(1411,311992929976338370547801489474),(1413,3691298835),(1414,13503584176538181550119),(1418,563007134804443172),(1420,8389484597),(1428,2576128491667288936085707345477676),(1432,572024230133956687),(1438,454892702778335252),(1442,119687567288493311217205314),(1443,21104030009139818081447655068085469228),(1449,140754200338616),(1450,3837386668332997222408),(1451,572025879065796695),(1452,8389492795),(1457,572010485164728400),(1459,549493036447842323),(1463,59380607877161),(1465,1842030525804879918),(1467,3800484172986658979881),(1469,309517049676330112222436499502),(1470,97318457409577),(1471,1319612968828518444),(1472,68726725238869),(1474,69825901027369),(1477,140204444549304),(1478,74357719601440902301991080),(1480,486445391383273513),(1481,50583374045252),(1484,123315045764145496331927584),(1485,68726724976693),(1487,8389115949),(1489,563017031013433421),(1490,262474118076930293647676858374),(1494,69825297104943),(1496,16912310325),(1499,68726725247027),(1505,17046773886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1042321c5851499 0x1f403d87150ece 0x1d540e1881d167a 0x1b7c362875f0876) (w 0x104457486c48823 0xfc53384118dbe 0x23c0cd443b8ebe 0x37c4ba419b8a66)) (q (w 0x16440a785db15fa 0x2c2c0fd84450b2a 0x53e205811315b2 0x2aba151c2a3088d) (w 0x111e21d86c50226 0x53a351c5071179 0xa8c38a8767001e 0x146c23e87550816))) (q (q (w 0xf343b985070402 0x44c01f8411088e 0x1d242c6843b0d8a 0x53e31a833d0d42) (w 0xa8e29983e30ae5 0x246a0a7c14f0de9 0xfc0a787ad0d42 0x53e2838584807f)) (q (w 0x232a208c7db0f56 0x21c31a89030a06 0x1a241d586968877 0x1e42223c7490d52) (w 0xbb42c4820d061e 0x1dcc14e83c5056a 0xd1c402836706ca 0xa3c3d2873b0676)))) (q (q (q (w 0x1aa434b80850c6a 0x1bd4100844707ce 0x7c569433b8876 0x227419d401f9206) (w 0x1cac01f873a8677 0x25ea19dc33b0877 0x69c4df444788be 0xb2c3fb81e48b1b)) (q (w 0x7965cc83cb078e 0x183636783850c19 0x217231ac52110ad 0x99c13081a507de) (w 0x13140978189002a 0x177c31f85f1161a 0x1b2c36c814d0c0e 0x25cc18181b30936))) (q (q (w 0x245a00ac46b0182 0x148c0d284c58bbe 0x246442e854701ca 0x108a072c49b08d6) (w 0x138c291818902aa 0xc0c4f788d504c2 0x2dbc4b981b30832 0x1f720aac46b0936)) (q (w 0x79c0c483290162 0x17fc1ee85d30c2a 0x202c24388630bfa 0x884485831d03d2) (w 0xe541b586d30452 0x156c00a80e502aa 0x25cc0d984190606 0x126c36786d116de))))) (q (q (q (q (w 0x1b2c36c846b0182 0x56286846b0a26 0x1f641c48a6f0da5 0xadc1c2831d12e6) (w 0x2cc4339845516de 0x160c290863516b2 0x1b6428680150dc2 0x126c29c846b0d96)) (q (w 0x293200ac1b30182 0xdd436740e58afe 0x69636b80150dba 0x179415e827d1041) (w 0xc7406786d3064e 0x69423b80c108d6 0x5636b80150dba 0x30424d846b16dd))) (q (q (w 0x21dc20c4015802a 0x6fc36941a58936 0x193c5c0814d0d9e 0x8a45b781a512e6) (w 0x55413e890b0442 0x11ac36586d9088e 0x55606080150936 0x5420589370d91)) (q (w 0x179413e82b5053a 0x126c5b7831d1022 0x33c369846b0182 0x11ac4bd81550dba) (w 0x56060849b002a 0x55624d814d0fed 0x11f40d2c0150da9 0xade2bf8a5483d3)))) (q (q (q (w 0x1412131c0bb04c5 0x2ac1b041d383a6 0x69423e828d057a 0x1ab43df8410834b) (w 0x3040678539034a 0x1b820d2c0310a1a 0x29143648507089a 0x1b4406786d30182)) (q (w 0x21d42d3805486eb 0xd3c13e82bd0156 0x1ab40f48539016e 0x1b4c368838f067a) (w 0xe1c1cac0c1019e 0x113437085070a36 0x1b4c06086d50d92 0x7a436786d1019e))) (q (q (w 0xc40d283750d5a 0x6961ba86ad002a 0xa3436780850729 0x1efc00a86d50406) (w 0xbbc2cc43758a1a 0x2814417824102ee 0x131c1ba817780aa 0x296c2078a070b0a)) (q (w 0x33c36980c10a72 0x7a400a86d50406 0x2e4a00ac50d0f7e 0x11945aa4241871e) (w 0x6940d980150dae 0x19cc40c850d0f7e 0x6960f48b8a802b 0x33c36986390181)))))) (q (q (q (q (q (w 0x1b4400a81a50dc2 0x69420886ac834b 0x5406080cf0a72 0xd601a81d2802b) (w 0x1622067c4af099d 0x2ac15a41a58a5a 0x14fa0e9ca21051e 0x7a61c883f105c2)) (q (w 0x19ca170c2490b1d 0x5410286490c5a 0x1b7c22686d086eb 0x66636486d30332) (w 0xe1e18f83cb07e1 0x10407943958da6 0x2cc0c0865710c6 0xe141c783f50d9e))) (q (q (w 0x1b841ba8395063e 0x1b7c33982fd0332 0x1b7436983cb0cee 0xe3c3064041802a) (w 0x1b7433b86df0da6 0x92430e40f3802a 0x13941a181f70a7e 0x192218fc95d09da)) (q (w 0xc7c1b3829d03a6 0x1b7433b86df0d96 0x74e36786c9002a 0xf14061890505c5) (w 0x1074234850b0efe 0x74c008833d069e 0x1b841ba86d9008e 0x162407980410332)))) (q (q (q (w 0x5436e86770dbe 0x10636886d30d92 0x2ac061c34706b5 0x1b74368807f0d9e) (w 0xbac1de8041002a 0x1b4403f86cf06c2 0x2ac00a86dd0082 0xf8405d81e68157)) (q (w 0x1fc367867301e7 0x5436e80410da2 0x242a055c6e10156 0x1df41e2841f04c6) (w 0x30429c824b0b06 0x2ac2ad80410d92 0xa9c2b14015802a 0xaea020c24b0226))) (q (q (w 0x42c14e813f126a 0x11c2418445127a 0x117425b89270d6e 0x12d429340ab8816) (w 0x142c29985728183 0x15742ee869e827f 0x92434241998422 0x170c2d58081125a)) (q (w 0x74e00b80eb0b8e 0xd420f3c3690bf1 0x1243194211800e 0xc242b087d884c7) (w 0x207a175c77d0ac6 0x1c3c00a431f8d4a 0x72e0e585148687 0x4621a8c3db0705))))) (q (q (q (q (w 0x70c3cf81f9030a 0x6161d387ce8233 0x2d9a1b4c5410021 0x1fc39641c7838e) (w 0x1fc33c43758e7a 0x1fc55843838cf6 0x1fc39143959346 0x186c39943a78e66)) (q (w 0xf6e337872e877b 0x2d1a108c2110e61 0x80c46c44118722 0x10bc14984b28833) (w 0x414238840f00aa 0x89c4e98abc820b 0x5e453d4293802a 0x2dc20ec781085e))) (q (q (w 0xd41c786750526 0x9ca149c6f50dca 0xa3441740cf819e 0x33e20780cf05a2) (w 0x41425982f71125 0x15a414980cf157a 0x296c2848585039e 0x11c420781330832)) (q (w 0xeac2ea40cf8dd2 0x48c11b4105818a 0xbdc10c809a8247 0x2b2455e860f0966) (w 0x31408281230296 0x33c1f3857f082e 0x296c238840f0a12 0x23643f4841911b2)))) (q (q (q (w 0x26c1a5863a8137 0xacc3c78272819f 0x239c207828d107a 0x26c2c086e908e2) (w 0x26e06786e514b6 0x33e268814b1579 0x2232082c4b31579 0x10f43a4413389ce)) (q (w 0x4fe1ec813e846f 0x1bd2139ca210089 0x220c3578a1700b6 0x16e40c809b0dd6) (w 0x2062149c3b10ab1 0x1b9c001803f142e 0x26c375805b0dca 0x16e44d88830d5e))) (q (q (w 0x19ea04dc2290bb9 0x13c2159c6790006 0x1cea17bc637070a 0xe7c00543d9942e) (w 0xee45584419875e 0x103c1a94423874a 0x12be4ce87d8890f 0x133e0018ae5007d)) (q (w 0x1cf400183e70c85 0x41417a809489a3 0x1d5c091841d1592 0x1b1c2848219142e) (w 0x1d5a082c0c5002a 0x11dc082840f142e 0x13443a586c7002a 0xfc2258a670d16))))))) (q (q (q (q (q (q (w 0x4161a5873d0006 0xd6a063c3b1018d 0x112434541238742 0xae415480451442) (w 0x86414780448433 0x2f0c082872d08ee 0x804569835a820b 0xbd61e385a08433)) (q (w 0x121a0f2c5dd03c9 0x103c2848b8d042e 0x924161421788e2 0x72c0fd43a18496) (w 0x4120e5ca3303ee 0x28e220ec05b0496 0x285c4c7444b898e 0x8dc05f86290a76))) (q (q (w 0x146400a83e11412 0x15fc09f8a5b0896 0x37209fc2430a12 0xa4414b805306f2) (w 0x23641a98085008a 0x105c05b840f08e2 0x244c39f88d9039e 0x8dc35c81d5044e)) (q (w 0x299c00a40538af6 0x14e5268053052f 0x4fe441841d027e 0x52029c88300a5) (w 0x16c284887f14d2 0x14e029810508ee 0xeb61d683a909d1 0x10bc20b80c50b4d)))) (q (q (q (w 0x1aec207847114b6 0x150c4a98499070a 0x541138521111a 0x540c982370402) (w 0x1f4c11b889b0402 0x4fe441813f00a6 0x14c09f80e50209 0x11dc43f817680a7)) (q (w 0xa34072c40f0a12 0xd1c084413f839e 0x21940698b148213 0xbc417940d38936) (w 0x23e404f80950052 0x3b4039805d05fe 0x19fc05e8633006e 0x28b20bbc53907ce))) (q (q (w 0x21fc039818302e2 0x142420784710086 0x220c0bb81719106 0x18ca0bbc0bd00a6) (w 0x5c423b84b1051e 0x129a0b8c0bd02ee 0x103c284887f0c1e 0x19fa0bbc88308e2)) (q (w 0x14e40b8817704c6 0x2413a805482e3 0x540e18227093e 0x11c402d850910fe) (w 0xaa414880dc80ab 0x103c23880551382 0xd0202ac8830a12 0x11dc43f8015044e))))) (q (q (q (q (w 0x14c44186bb0a12 0x5c402a866301bb 0xed4196898e80ab 0x98c05e82b1072e) (w 0x5de28f853e82e3 0x37433181710cfd 0x5140a1842081bb 0xc7c49f85f28287)) (q (w 0x50c0a2c1c31466 0x89c448807b00fa 0x1c8414b838f0e9e 0x1aec029805b01ba) (w 0xd4a06ec0551106 0x281c18780e5055a 0x220c02a80dd081e 0x255202ac53900a6))) (q (q (w 0x3761c7849b0362 0x14c072c38f1529 0x14ea0a1c0550936 0x19541da83a3015a) (w 0x5c605986970f96 0x2a0c1c2271539 0x18244dd828f09b2 0x5c40c18655015a)) (q (w 0x2402988830a1a 0x161423b8201002a 0x14e402983e7149a 0x220c50b81430d6a) (w 0x226c100801500aa 0x50e41c888c80ab 0x10ea0b8c86b1499 0x15444188e7027e)))) (q (q (q (w 0x156c02a817108e2 0x142443f80ce827f 0x13a2067c471081e 0x16120b8c20d023a) (w 0x121c1898171107a 0x14242078a0714b6 0x15402983e71106 0x228c390417188ee)) (q (w 0x1543aa80090006 0x5c4398813f02e2 0xd1c0914171827e 0x1d5439880030e42) (w 0x20ba091c17100aa 0x476168828d023a 0x54c29787891429 0x21fc08e843b042e))) (q (q (w 0x14240b8840f08e2 0x48c441813f00aa 0x2ab404e82b28307 0x15240c182790996) (w 0x14bc0678025006a 0x293443f811d0876 0x15444180090a12 0x103c0b882d5027e)) (q (w 0x14c0918a0708e2 0xf0c06181a8804b 0xa1c19982bc813b 0x3240218285013a) (w 0x1f8a04ec47700a6 0x874058809d0416 0x94209881d101e 0x70c526857b020a)))))) (q (q (q (q (q (w 0x142423b887f002a 0xedc139409d80b6 0x220c04e885e8187 0x114c0858848813b) (w 0x202c10682a9098e 0x542c286890212 0x293404e86c50676 0x15402983e71106)) (q (w 0x10ea012c477004a 0x16a012c02500aa 0x11dc473810514d2 0x2ba012c297004a) (w 0x130a029c05d04ae 0x1360298095009a 0x156198832b06bd 0x2b4a02dc00b05b1))) (q (q (w 0xb5a04ec35b0b2e 0x542064c3af073e 0xdec16b40cf8612 0x14b42bd84570aaa) (w 0xe941dc82d6820b 0x11e42f480c8823b 0xb7c32741238afe 0xf0209fc4db09c2)) (q (w 0xb341fe8405018a 0x1604000415185aa 0x126c0f987e68003 0x16e440382d682e3) (w 0x62c083a90002 0x18ec00182030155 0x156c39387ad0b0a 0x19c405b81228307)))) (q (q (q (w 0x17a426a41a98d72 0x6c605f857f08f2 0x21d20e7c24505c1 0x11f4012835d007a) (w 0xa3c43a41f3851a 0x8364e882708417 0x218429f841b0195 0xa6c0fc40cb867a)) (q (w 0x204c00c80cb09ce 0x4412084cf00e2 0xf942e04071871e 0x7ae0f580148197) (w 0x85e35a80110d6d 0x19c2131c57f0a31 0xe430442719016 0x195416680250556))) (q (q (w 0x22a432a40398166 0x1b141c789e7017a 0x14343df82710d6a 0x2d1421f813a84eb) (w 0x1afc35883f3050b 0xa144d94287867a 0x9d41138891067a 0x1af416d86bf0d62)) (q (w 0x1ad4362838f004a 0xe601c86b704e2 0x1af411382871121 0x224213ac38f004a) (w 0x12842a34285844e 0x146c21489fe850f 0xd6c1b084f50a06 0x14343df8219013a))))) (q (q (q (q (w 0x1134357409d802a 0xe436280cb0d8e 0x117406942198d6e 0x1af41b0828d0d76) (w 0xe3c35a8385004a 0x89c04e42978d8a 0xa5c1c786b5070a 0x51c076409d8d8a)) (q (w 0x19c40a3c2d50c12 0xa5e059865500be 0x1aa0a3c05f028d 0x66a035c0af02da) (w 0x84c22686c70a0e 0x9434681590d5e 0x9f412040af8ce2 0x17405781730052))) (q (q (w 0xdc024809500d6 0x19c404786550d1a 0x1ad4035c6090d6e 0x42429d80b30162) (w 0x1b1433882970a76 0x1aa04ac2190072 0x42435a830100ca 0x2a84121819a80d7)) (q (w 0x1abc22686c70a0e 0xc04012806b0caa 0x279a035c53b0d6e 0x2be180850d0f66) (w 0x54113828704e9 0x27404a86b7015e 0x1efc30b40af8d8a 0x143414388a9044e)))) (q (q (q (w 0x21c00f860882db 0x5b200fc0150f7e 0x2bd4104416d8602 0x5b41e38607149e) (w 0x1adc35f86b107e6 0xc0400f86af05fa 0xe4035850d0d6a 0x1b1410c809d012a)) (q (w 0x182200fc671015e 0x23411f81790096 0x1a3404b809f06de 0x1c3924039809e) (w 0x574300404b8ece 0x8940b38269111a 0x23609a82ca80d7 0x5204ac335065d))) (q (q (w 0x3f400a409d846a 0x3c60788014815f 0x5207ec2010029 0x7bc00a413583da) (w 0x5e60f8801482db 0x520f6c1fd0029 0x75411e40f781ee 0x7460e8801483df)) (q (w 0x5207cc0f90029 0x40c00a40ff81fe 0x7c60ea82048207 0x520fec2390029) (w 0x21bc00a42019086 0x84e4188014840b 0x5210cc8e50029 0x75456442359002)))))))) (q (q (q (q (q (q (q (w 0x8f60ea8a3c8473 0x5211fcab90029 0x43c00a42758856 0xa5e2618014821f) (w 0x5214dc7cd0029 0x105400a42b18c16 0xb660ea899485a3 0x52170cad50029)) (q (w 0x14ac00a42f38fc2 0xc2656b801485ff 0x52197c9970029 0x75437141e183c2) (w 0x81e10380148663 0x57a08bc1170029 0x7542bb415f83aa 0xa5614a8014866b))) (q (q (w 0x521a9c1d506f1 0x7542d7435d86fe 0xcee19d801486bf 0x521bcc9b90029) (w 0x75401a437b95a6 0xdfe2a28014806b 0x521cbc5190029 0x13400a40dd81ba)) (q (w 0x561318014809b 0x2bfa01cc1d50071 0x1c8a0eac2810ff2 0x132a131c729004a) (w 0x11cc16c8281881e 0x1df216cc5d9081e 0x33e2908563019e 0x78e03e88c503c5)))) (q (q (q (w 0xe7e1d183b505ad 0x142c2bc81a50ae9 0x98c0018732834b 0x14d40e885048747) (w 0xd661958358874b 0x62418189730fb1 0x62624d818b16de 0x2e044ad89710fb1)) (q (w 0x22e414b43038936 0x88404d43a98402 0x13402982008137 0x128c5bf8630809b) (w 0x58459440538936 0x1c821d7c5210efa 0x234c02242e785ce 0xfe001803e8773))) (q (q (w 0x5421e0c4f70269 0xe0c34341518656 0x1c7434d81f287fb 0x105e2c083d8882b) (w 0x106e07e83c1072d 0x89c33d82930e75 0x12644d68293843a 0x1f5452a441d9722)) (q (w 0x105c20e86e68843 0x1cc401287330d6e 0x1ada20bc7390e4e 0x9439987271246) (w 0x3f44f1873d0e62 0x105e39c84170dce 0x3f40e1881b0841 0x1ccc373811316a6))))) (q (q (q (q (w 0x1b9a20ec6b7004a 0x1cf429084b714b2 0x10742c0857f0e76 0x1ce420b80250e66) (w 0x1604536873a883b 0x11fc39e851d0dce 0x105c20e8203039a 0x73639c80250e66)) (q (w 0x1eb42ad85390b0a 0x291439c44178e72 0xb760e782dc883b 0x108603e879f103e) (w 0x105c39c87d50839 0x1cc438586fe882f 0x1ccc52287d50306 0x60e1a58739004a))) (q (q (w 0x154c08e877b1069 0x1cc220ec52d0aa2 0x1cf4241816f0156 0x1cec0c1871d0c22) (w 0x80c0128733082e 0x19ea055c6e70e72 0x295439c416f816e 0x943998b770e62)) (q (w 0x1cf42bd87d50dce 0x2ac35b81b30e72 0x1ccc3738113109e 0x2ac35b8739004a) (w 0x1adc1ec87308307 0x21a2055c0ab0306 0xe3c1428227081a 0x1cec206c47d07b3)))) (q (q (q (w 0x2ac0e6872f0306 0x1ce405584150e72 0x70458186e68157 0x234c37f41838d6e) (w 0x1ce405580fd02de 0x149424d84408157 0x5be2a183190a8e 0x12ca0e6c1030dfd)) (q (w 0x7340bc44158a9e 0x24a409b4417843a 0x1b9c167819f0853 0x67e07c81350382) (w 0x15e2214c5e30851 0x4dc1bf83e10322 0x90c085867b0e5e 0x9842e781f90166))) (q (q (w 0x10a432f86e704d2 0xde416784170d36 0x7440e086e70782 0x67e0cf80f9026a) (w 0x1bfc0c182810e65 0x4d60e6819f026a 0x60e05081f1010d 0x404219817b0051)) (q (w 0x5ee0c185788203 0x1c1de86930dcd 0x1bcc48086c28307 0x60c35b419f8eba) (w 0xa4011819f000e 0x2f405b8059045e 0xd2c0f88087017e 0x29f4166829d08b6)))))) (q (q (q (q (q (w 0x9dc27f810102f6 0x11f423983130622 0x4b414682b5057a 0x2427a84fb007a) (w 0x81c20a816c80b3 0x29f408080590206 0x13fc28182cd04ee 0xa34004803d056a)) (q (w 0xad415e84730556 0x166004803d051a 0x164a005c30b0015 0x22643a4412d81b6) (w 0x12cc219812d0cd6 0xe1418e803d0202 0x13fc196800900aa 0xd1c176805b051a))) (q (q (w 0x29f4004827900b2 0xbbc185805a8203 0xa3424087b90572 0x2401e834709fe) (w 0x20f4005412d80b2 0x2e27f82b9047a 0x19ea0bdc3c306c1 0x1de41a04183800e)) (q (w 0x12dc26f419f89f6 0x1d1c0cf8668839b 0xd841db81830d86 0x19a40da81cc833f) (w 0x197a0e8c6c30eba 0x7e600386b70ca6 0x7e436186530cd1 0x5ec196819f0932)))) (q (q (q (w 0x404005845b08fa 0x15418e803d051a 0x4b41a3800900b2 0x74441987708017) (w 0x7343b8410186ba 0xc7408085890ade 0x1b0c33481b50eba 0x1d2c0d987b68203)) (q (w 0x17d20bdc6b90e82 0xc740bd83f716c6 0x104373417b870a 0x1adc399873d096e) (w 0x144432f417b82f6 0x162400383db0d6e 0x5ec2b785790486 0xae422d84730202))) (q (q (w 0xc3c196830b061a 0x29f417681f300b6 0x16402a812d0016 0x13ec27f8347007a) (w 0x28ec146800909ea 0xf61a3805a8017 0x13e202ac1e904c9 0x2d1202cc3e509e6)) (q (w 0x16e2c883f5064a 0xd8a030c0610635 0xf2c25c829f104e 0x4b619682d68203) (w 0x16ea0bdc03f08b1 0xffa0cfc55b0176 0x1b1c1ee80c506b2 0x143433883ab033e))))) (q (q (q (q (w 0x67e16a86b7000e 0x13540c2803d06b5 0x2bc0b6419f833e 0xe1434b41b5813a) (w 0x1ae434680b307e6 0x32c46841d1833e 0x60412b827105ae 0x113436386710b12)) (q (w 0x143435c86af02f6 0x1822065c007033e 0xfc402f831d01da 0x32c1d48385073e) (w 0x1b1c34681d10caa 0xc04338817b089a 0x32e0cf86b90d5e 0x182401b80af0515))) (q (q (w 0x113436382970602 0x1a3410086af02f6 0x1c0cf86b90ce2 0x92412281e4815f) (w 0x19520e8caa10166 0xa5c0ad81d1015e 0x1b1c358868d0d7e 0x1abc338817b089a)) (q (w 0x2882057c19f0d72 0x15d430484cd0892 0x14342c480af04ae 0x19c40bd844d0d8e) (w 0x67c35c86af000e 0xb5a057c0cb078a 0x32e32a8671028e 0x1824027803706a5)))) (q (q (q (w 0x13c04f82390072 0x2bc32a80cb076a 0x1c3388181016e 0x6dc05988548073) (w 0x67c35c817b0072 0x1c1c40a4039815e 0x5ec01c86c7044e 0x1aba01cc6b7015e)) (q (w 0xeac1ad40af94da 0x51e0d58a8c8197 0x1b0c01280af0d79 0x6c436340af8072) (w 0x2be05780390d86 0x1b0c05780010879 0x217c00f40018072 0xe436180010d72))) (q (q (w 0x1b1c0d5877c8003 0x217c3628001078a 0x1b0c42f801f0352 0x59426d40018072) (w 0xe611281af03ba 0x1ad421b83690d6d 0x141c15b40af8002 0x67e1268bac82f7)) (q (w 0x435a877f0d6d 0x2edc11688128353 0x142c21686af0932 0x9f405786bd081e) (w 0x1ae444a838f0482 0x6a410b807f08b6 0x435a86b7007e 0x7c0bd86b8815f))))))) (q (q (q (q (q (q (w 0x417d80af0d86 0x1ad4536803e8353 0x2bc36180250d7a 0x1adc0d486c70002) (w 0xc6421040af8d5e 0x6a611382850386 0x11520d5c44d007d 0x188c43441af871e)) (q (w 0x6c61c78227152a 0x9a20e8c07d03a9 0x1b1a034c06700d2 0x1af40628123028e) (w 0xfc03f86c3004a 0x51e00086b50d6e 0xfc3bf83cb00e1 0x1b0c4e2821680e3))) (q (q (w 0xbec0a386b9003e 0x63388001015e 0x6f200fc39d0759 0xdcc3cf85cb0492) (w 0x1022002c1c3000a 0x24cc2aa40af843e 0x61c42041478aa6 0x934594418784a2)) (q (w 0x2a344ee8ba311de 0x6f62908857096e 0x5c2048c4b70121 0xbc2214171844e) (w 0x175c27187450276 0x89c4ae85431122 0x4ee12582f8805f 0x756128822b1089)))) (q (q (q (w 0x79639680030e79 0x1ba4372807f0dcd 0x1974001865e83e7 0xb5c43c81ee83f3) (w 0xa8c0a58153020a 0x940ec89651412 0x4162bd85070a5a 0x268a0a5c50d0155)) (q (w 0x54e43d857907ca 0x20ecc49b1231 0x3e400041418282 0x7be120803e81f3) (w 0x420f5c4fd03d5 0x2c375420788de 0x4f609e8000842f 0x13bc290864b135d))) (q (q (w 0x2c2c06886410252 0x70c06685d70bba 0x50a068c0e301c2 0x1fc32e414381c6) (w 0x284a116c65f0cd2 0xe1412d884d09a6 0x2c418e840306ae 0x1b9c003863a845f)) (q (w 0x9061db8422847b 0x1a7a025c03f0095 0xef41d142518aba 0x9de22e839884e3) (w 0x17ea0ccc48f0331 0x218401f4037806e 0xa2e24582c284f3 0x1312146c0251321))))) (q (q (q (q (w 0x122c1d0426d84da 0x69601281a4853f 0x66a029c48900a5 0x14842d6419b87c6) (w 0x13605c804c8547 0x1072155c0b90751 0x11a40ec42b58012 0x33607080cc83b3)) (q (w 0x1474101c2030001 0x6ee0dd8000856f 0x2078c0f10001 0x11d400042b98906) (w 0xb3624080008587 0x2167c47b0001 0x11c00041b98372 0xee01d8000808f))) (q (q (w 0x207bc0f70001 0x3d400041218242 0x3ee07d800081eb 0x20f6c1ed0001) (w 0x49c0834001826e 0x4de0938484820f 0xbaa093c12703e1 0x36c0b641f18912)) (q (w 0xbae101851a85ab 0xbb607d800b0df5 0xbda099c133152d 0x1dc2c542ef844e) (w 0x954276898480ef 0x13f40da425583ba 0x95c26481a4836b 0x29c04e82c8834b)))) (q (q (q (w 0x1d62053c0a10b3e 0xb1a164c763004a 0xbba163c0fb0522 0x4742f042ef88da) (w 0x128430385d085ef 0x89c2a185470a46 0x28c050828c85f7 0xc2e0f681788603)) (q (w 0x146a186c0f702f1 0x49409e430f8572 0xb7c58341258282 0x21d401381248283) (w 0xae40238203004a 0x2e1437440278c8e 0x1d0428d85070e96 0x15e216fc027004a))) (q (q (w 0x234c05180a106f2 0x111406d84b50c8e 0x1d2450b849b12ea 0x248c3a585070c22) (w 0x102c013845b0226 0x943a0847d0e7e 0x3f2050c2df0dd2 0x2843748113110e)) (q (w 0x9e0128741004e 0x1d243a187010379 0x118c013874707b6 0x2b0a050c0270e8e) (w 0x24541278223125a 0x1c7a051c1c30a42 0x20a446e41bd8016 0x56410e83850cfa)))))) (q (q (q (q (q (w 0x7c40be82a30a7e 0x7040e485dd052a 0x5841e883370596 0x1a74380824b0f8a) (w 0x1d0420784130e86 0x116c29082790142 0x6f419e83070022 0x1d1c1ed87490dd2)) (q (w 0x28c3604161804e 0x8ac0c3817f143e 0x6f419e830702c2 0x14843a187010826) (w 0xf6c3a486e90142 0x107a050c0270e8e 0x36c18540a38442 0xb8c23484270a52))) (q (q (w 0x12fc29083af0936 0x2964051841f043a 0x1cfc30f824b0f8a 0x1c0429086e90142) (w 0x1d1c1ed87490e86 0x7040b640a1804e 0x5e40f6810d03ea 0x4342cd873e8147)) (q (w 0x36c07880ff0342 0x1a7412480a3052e 0x1d1c0be80a10e96 0x28e374867d004e) (w 0x1a7405182010cf9 0x9243cf40a382fa 0x58600881bc81ff 0x3fc374418788de)))) (q (q (q (w 0x643e840a38146 0xc141b241a18036 0xbbc39f41bd86ce 0x1f920e4c71f0016) (w 0x69e0d389a10412 0xf6c3a482070391 0x19420e4c0270e8e 0x128c0d185370bd6)) (q (w 0x5843a341a38266 0x4cc0d184d7004e 0x1d2405180a10e86 0x4ce013874707b6) (w 0x3ac2df81cf0f3d 0x57437488bf002e 0x1d1c1ed87490e86 0x1cfc0e48133004e))) (q (q (w 0xcd4166843481d7 0x1d2442a80b100ca 0x1984024864680cb 0xb740ad815f00ca) (w 0x5bc1c2867d06be 0x1d0c0e188bf002e 0x4cc06d82270146 0x2c4328873f0392)) (q (w 0xf6c3a480eb10aa 0x12637480270e8e 0x7b40bc809d0cf9 0x11c000406581f2) (w 0x5642b88191032e 0x8641d280650b3e 0x7b41bd83c106f2 0x2843a5869d01f2))))) (q (q (q (q (w 0x9c3a383db0b12 0x1252000c73f0092 0x61c00040498442 0x601387470e7e) (w 0x22ec223853d15c1 0x24b426d87510516 0x8a412d825f0bb6 0x19624d846916b2)) (q (w 0x11a400880d30e3d 0x1d1c1ed87490002 0x23ac133409d804e 0x13dc27e81b30316) (w 0x2c60bc816d03da 0x36c04987fb1231 0x87411380650162 0x1d2c3a18701013a))) (q (q (w 0x1c7c2c480a30142 0x424d84690022 0x9c3a383db0e92 0x44c41f40018dd2) (w 0xfa41ef82d6804f 0x10041cd835880cb 0x3d42174093880a 0x4397409d895a)) (q (w 0x1b9400886e68143 0x6c41c781a88147 0x3ae07882b08163 0x193a07ac2a10885) (w 0x4d2017c02f0942 0x3ac14b413383da 0x6dc4b040eb83da 0x25e457d8976826b)))) (q (q (q (w 0x70c0b1840b13a2 0xa24037415d9466 0x1be38b807b0386 0x91403d8a330231) (w 0x8341a7415f8f3e 0xc8c0a987b504fa 0x1384166827f07de 0x59425a84b90e62)) (q (w 0x7e40af8039041e 0x14b403780b304ba 0x1e7c06d843b0486 0x70c38b881f0162) (w 0x4439a867b1466 0xe600886e703c6 0x12a4498813f06a9 0x1f440ae80e90342))) (q (q (w 0x273c2eb85c31466 0x462037c94b0386 0x3a6519807b00fa 0x3a403782590f3d) (w 0x70c4e78b73044e 0x28c2f7821f044a 0x1ccc01c80110e6a 0x1d7a01cc0110e5e)) (q (w 0x118c3a0827107b2 0xe601c845b092e 0xaec16280c50705 0x15f40ff8359057a) (w 0x1bc16386fe80df 0x1fc39882cd008e 0x7fc1ac87fc80df 0x5c421d80e98afa))))))))) (q (q (q (q (q (q (q (q (w 0xe41d3846300de 0xbb414885fa8073 0x19e439080470df6 0x1cac2968adb0cba) (w 0x162c0cc81c680df 0x207c00b879f0bf2 0xbd404541198e2e 0x70c57f85950a62)) (q (w 0x64141413f8b66 0x76c3d182e70582 0x87c31285f7027e 0x104c37c87250232) (w 0x22ec4e781010816 0x1c7c37281c3041e 0x6638f872300de 0x1ae03583eb0631))) (q (q (w 0xe44037c4a51529 0x6f403587d903a6 0x1dc2fc824505ea 0x273c45d80170f3e) (w 0x1b940e18537117e 0x1c8c37c87250032 0x6601c871f0e3a 0x137c27084b90c39)) (q (w 0xd64116836b036e 0x9141ff8a25063a 0xf840b7879f070a 0x22fc4e78017017e) (w 0x89c37281c30a6e 0x1c9428680e90e56 0x6401c87230df2 0x46616682c68033)))) (q (q (q (w 0x70c0e9806b03cd 0x1ae45f8537002e 0xe439184630031 0x12643bd82f68033) (w 0x36c0788ae1052e 0xbcc0fe852d0a1a 0x19ec01cc1ed05a2 0x4409987310d36)) (q (w 0x4fc06e843a827f 0x1cbc0f681330e62 0x4439980190022 0x1d4425784e081bb) (w 0x1cdc1c1413f9702 0x8d20a9c04703da 0x54c06e415d8a5a 0x7b409240dd8032))) (q (q (w 0x3e422d815f808e 0x37606e8019092e 0x57e16680f902bd 0xe241c8800f04d9) (w 0x1cac087894f0df6 0x1c7c39286990072 0x1c84080840b03da 0x118c38e801902be)) (q (w 0xe606e871f0e46 0xe402381ed0e6d 0x6606e86790032 0x3d201cc7770145) (w 0x19342718a430972 0x1db42a385430942 0xa0206ec38f10d2 0x20d443940f581f6))))) (q (q (q (q (w 0xf8c0d2859f0a06 0x20f408e82d710da 0x10ec33d852d013a 0x103c1ec8a2b007e) (w 0x28400c82cf0012 0x4d41b7865e813b 0x114408e84b50992 0x3ee167850b1456)) (q (w 0x1cc0dc81bb057d 0x10e4080c333009e 0x197c056811d10da 0x14b402384ff15b6) (w 0x42c443415f816e 0x19ec21d815f01f6 0x4405187350162 0xb92058c0190012))) (q (q (w 0x3940bf807b00fa 0xfc19e84cf03de 0x2c446384690e62 0xe5204ec0a1013a) (w 0x112058c1ff107a 0x28ac0588047058e 0x64167809d081e 0x3141ac84068163)) (q (w 0x15f43d8801f03fe 0x11a40b8843b0706 0x1fc00c80b10e62 0x11c043401f813a) (w 0x7f41868044813b 0x9f43c140b183da 0x3e421784310932 0x19ea07dc2c3081e)))) (q (q (q (w 0x7c01f843b0162 0x3ec46380a28217 0x1cc417a807082bf 0x7b41c7810e80e3) (w 0x57c1c780fb00e2 0x7c00c810b071e 0x7c0a940718142 0x73c2d2401f80e2)) (q (w 0x1c600b80810f3e 0x124c1228167053d 0x2a84408813507ea 0x20605981b7064e) (w 0x42e00481a506dd 0x42c1f1810105ad 0x11c00480b70482 0x40600c801f015a))) (q (q (w 0xf2c1458aa709b9 0xfdc122822516e6 0x2a842e4826907ea 0x197405981b7064e) (w 0x156c37286790202 0x1be43928019086e 0x40600f871f0e3a 0x1ac073800500e1)) (q (w 0x1b9429b8717000b 0x1c74080843b044e 0x1c7c3928019086e 0x1445f4071803e) (w 0x3a403840058a6e 0x13940bf8ba480e3 0x17b446a88871736 0x1bea073c2270936)))))) (q (q (q (q (q (w 0x1c841618047058e 0x1c9421b80ff01ce 0x1b9400c871d0e56 0x19e2038c01f00e2) (w 0x2c600f80710162 0x95c02e81b90339 0x2407584c90242 0x7c33c80710032)) (q (w 0xf2c1e38b7a81cf 0xc942e483f504d2 0x197405981b7064e 0x1c7c37c872501ce) (w 0x1b94058872b0e3a 0x11c310401f803e 0x7c03881ed0163 0xe45748270803f))) (q (q (w 0x25740174071803e 0x18ac3b680e5139e 0x10ec399838f044e 0x28cc0e1846f040e) (w 0x1c400f80390476 0xbc5748740805f 0xa4a017c01f0072 0x90c26d8aa30932)) (q (w 0x6cc580891f096a 0x2ba401c40718afa 0xbe00f802f074e 0x2124107807b015d) (w 0x28cc57b89ad03a2 0x11cc41e40398386 0x208c0ac40af881e 0xb5c500886d0b3e)))) (q (q (q (w 0x20d405680af023a 0x2b6c0fc8009034a 0x14b4397801f08de 0xf8c05782d681cb) (w 0x103c01a80e507ca 0xacc11e80390e62 0x1cd4017850b0a5a 0xf6201cc01f040e)) (q (w 0x10ec50b873108e6 0x81c397802f0072 0xf840384039803e 0x7c103846f0a16) (w 0x914204888680e3 0x1ec03e818d063e 0x10ec11381f30e2e 0x1cd437e802f00e2))) (q (q (w 0x7c103803907ce 0xe605682d6805f 0x4c038c053027d 0x9c10d83810976) (w 0x9e2378b9f0366 0x1724114822100e1 0x1c60d9846f101a 0x9e5518221004d)) (q (w 0x5b2072c0710435 0x15f40ae40e791ea 0x7c10386e681d7 0x7f42ce816c8203) (w 0x92402985468217 0x1c4013895d04b6 0x6cc1c08013071e 0x42c33d40718436))))) (q (q (q (q (w 0x81c10d80db0226 0x1bf401780710876 0x404103872f0e6a 0x7c1038733003e) (w 0x2b408e864480e3 0x7f409c8adb0cbe 0x2dc01780710a5a 0x7c103872f08de)) (q (w 0x11cc19786fe8217 0x4d6103810f881e 0x26c06f81890f19 0x7640a68547176e) (w 0x1cc424d89b102aa 0x10ec1c7895d026a 0x1cd437e802f0216 0x1cbc23781b300e2))) (q (q (w 0x1c600f82070202 0x7c03882070cf5 0x11cc197804480e3 0x4c072410b881e) (w 0x3960d9821b0702 0x39409ac10b0e65 0x88409f849b0e62 0x1bf42e482690452)) (q (w 0x40410381b30e6a 0x3ac21d801f08de 0x232072c02f00e2 0x2dbc3a8899d00d2) (w 0x92412d80530eda 0xe040138013048a 0x9e23781b30436 0x1cc40c480df1629)))) (q (q (q (w 0x2a8c3b68245021e 0x81c23787350dfa 0x14e075843b003e 0x32404f860f0c31) (w 0x3ac20784731456 0x4bc033832880d3 0x4fc2ef810d0c26 0x24ec5c08b6f0ea2)) (q (w 0x88403487310936 0x1ccc029821d0452 0x3ac21d80e5004e 0xf9c39a86fd005e) (w 0x6cc2378101017e 0x19ec00f820700e2 0x1b94013c01f040e 0x14b42378ada805f))) (q (q (w 0x14c4f0865c80a7 0x14340938679016e 0x9c395801f0e3e 0xf2c57480d080a7) (w 0x17e403b80ff048a 0x22fc29b8193002e 0x70c315893f08de 0x1c7438f802f00a6)) (q (w 0x9c00f87250df2 0x11bc0d9842480a7 0x2b4120864480cf 0x7f409c80670e46) (w 0x197437281690cf2 0x1c74395852d15b6 0x9c23780530e3e 0xc9c02d4069803e))))))) (q (q (q (q (q (q (w 0x19c58580130166 0x44c45d821b0702 0x11202dc46f0366 0x63c15582f1006e) (w 0x2dc027807300da 0x23c02640378086 0x5ac5be404d87c6 0x1b401b8067831e)) (q (w 0xb5c027833300e6 0x197402180ad009a 0x2dc02d87230102 0x2403486790dca) (w 0x7c23786f90e4a 0x14c013871f0e3a 0x9c39580e900a7 0xd24249811e80d3))) (q (q (w 0x33431385c50a1e 0x14dc07f82450412 0x18ac23782270326 0x1c942ad802f0386) (w 0x14c03483e70df2 0x6cc00f80270e3a 0x3c37d402f803e 0x1d4414f407181de)) (q (w 0x44c038849b0316 0x73c2df82450366 0xcc2ca40718e4a 0x1c4585812f0056) (w 0x6cc392846f0412 0x1c74034802f0dca 0xae013801f0df2 0x1d442a3814106c9)))) (q (q (q (w 0x128c272852316de 0x1c60d9822910ae 0x20c2e283770a61 0x4c408880330b2a) (w 0xac2d285b30256 0x91403881cf0412 0x1b941f3846f0e4a 0x1a40d9855b0df2)) (q (w 0xbc00f871d00a6 0x3c0e5402b804e 0x1c940158b9f0df6 0x9c00f80690dca) (w 0x21c402f80c88057 0x25410e86fb01da 0x19e405a804d101a 0x197405f83e70012))) (q (q (w 0x7c39281cf0b6e 0x1b94017802b00a6 0x11bc3928071004e 0x1c74029806907ce) (w 0x156c00f80270df2 0x12408681fa805f 0xbc5cf826704c2 0x1c940d986e50056)) (q (w 0x9c029806907ce 0x70c315401f803e 0x4ac0e082d4804f 0x7d2015c11303ea) (w 0x69c2b5402f976e 0x12607182548067 0xbd430383cb0641 0x163428883250412))))) (q (q (q (q (w 0x89c18f40538166 0x1a615c82ea80bf 0x1c8a038c2c3085d 0x75a040c75f071e) (w 0xfe415e4083897e 0x23e01d8118811b 0x84a04ac0090401 0x2435940b58012)) (q (w 0x33600482968193 0x167a068c0090561 0x2410a40e58012 0x3ae00482aa81d3) (w 0xda053c009014d 0x2402640378012 0x1361a882d68013 0x17a072c4ad01c9))) (q (q (w 0x36c10d40ef8496 0x100411885a881ff 0x6c1364101880e 0x1c620780708037) (w 0x3ce0c0835901e5 0xd1403c83710115 0x5242ed85b10b2a 0x1f44cc886880f3)) (q (w 0xf2c1e3838f1122 0x1ce43b18913050e 0x12b402b408b871e 0x30c34340578956) (w 0x11343b78517021f 0x44637987390ee2 0x90c2ba8a871445 0x1c0c3898a4f051e)))) (q (q (q (w 0x6043b785890b9a 0x11c34380c31016 0x1dba08cc11107ce 0x46450b86870186) (w 0xefa08cc00b0ea6 0x1c0c389811f851e 0x19a4343880b0302 0x44608881190166)) (q (w 0xfa047c08f0e25 0x1ce408887290362 0x1d4c045808e8233 0x1ca401f82270232) (w 0x1dfc08885170e72 0x22e39c81110e52 0x1c4a088c3851529 0x22c3a387290d22))) (q (q (w 0x464001808e8233 0x18a047c7390d0e 0x9bc2b680990472 0x3641eb811b0e06) (w 0x4440458747018a 0xf8400181f70486 0x1d4c24d89530ee2 0x46401f8227011e)) (q (w 0x1bcc0e187390d0e 0x157a031c08b0e8e 0x1d1c0628063024e 0xc3a031c6870116) (w 0x141c15c88e706fa 0x23e00587548117 0x1a2088c2b9056d 0x29a434540698a0e)))))) (q (q (q (q (q (w 0x1a0457480630116 0x1a2a045c063004a 0x943408a6d00d2 0x1a0433a808b15d2) (w 0x146a045c063004a 0xae410187e309ea 0x27208cc0630116 0x4641be811b816e)) (q (w 0x22a08cc0630116 0x86c37a412b8186 0x4ac3af808f01c6 0x38e03180250232) (w 0x1cac534861103c9 0x80c0a5803f0dca 0x394082411980c6 0x15ec15a87c906da))) (q (q (w 0x24040f285070a5a 0x1cac13886e50232 0xfc045802501c6 0x46a071c0630296) (w 0x18c04580e58406 0xe1401382fa820b 0x1d3c16b827305fa 0x22c005880b0212)) (q (w 0x38c50b81b31466 0x41450b8217020a 0x2ca445a411981c6 0x1bea08dc5210726) (w 0x2ba405b820311a6 0x18c01287230dca 0x1d32095c1190116 0x940728a17081a)))) (q (q (q (w 0x1f411380dc81cb 0x285c232828500f6 0x4ac1c780e5020a 0x38c04580630142) (w 0x1c840bd872c80fb 0x1c8c53686e481bb 0x3bc37640e5804a 0x215c08d40ef804a)) (q (w 0x91c12685211466 0x3bc40a8b19151a 0x512072c22701ca 0x77445f80e100f6) (w 0x1dac37b81c30c56 0x39406e80c50246 0x89c0828a170156 0x464071808b00c6))) (q (q (w 0xef43af406380fa 0x1f60c1868880f7 0x162045c23d0de9 0x4b202cca2b098e) (w 0xe343aa40dd8666 0x38e40f89ad01b6 0x792025c04b0e69 0x7403240e5803e)) (q (w 0x1962c1801d8126 0xb5a049c01f0e59 0x18ba02cc0590302 0xf402640ef8722) (w 0xeac0c283d70f36 0x2ee33f804d8176 0x50c27882e90091 0x126113806308da))))) (q (q (q (q (w 0xfc008833d0229 0x45611380d2820b 0x46603184690e61 0x2c00f813b06e9) (w 0xd404c411b80c6 0xaea091c2d70a5e 0x31a095c2a90656 0xa0402b82ad0a96)) (q (w 0x26404b82d900e2 0xec4062881f01b6 0x15c10e812280af 0x1b9c207844f006a) (w 0x314031800b003e 0x2bc16b852f0762 0xd427a8350806b 0x19ec09582d70a5e))) (q (q (w 0x11c08d873b015e 0x46422d80a10dce 0x148452b40358e66 0x1c653486e680af) (w 0x1cc408a800d0e75 0x18c038873d003e 0x7a01ac0350142 0x18c038873d0016)) (q (w 0x14340324035806a 0x1c05f80630ab6 0x19603180350002 0x156c02b83310875) (w 0x1fc0328721006a 0x15e03180350002 0x196510828f0119 0x22c37588c70229)))) (q (q (q (w 0x194022407180c6 0x2fc02382cf003a 0x403f80570126 0x760058063006a) (w 0x10ea02bc1f300c5 0x1cb4125833105f2 0x1fc00e8057003e 0x7601a800100c6)) (q (w 0x41d3849701a5 0x18c01a807b044e 0x11202bc01d0e9a 0x1bb40e18a750532) (w 0xe9c03d822700ae 0xd40008063003a 0xd60058070803b 0xd2002c0050039))) (q (q (w 0x28ac01e405794d2 0x19ec40587e309fe 0x34a01ec73d059e 0xf439d822708d2) (w 0xf600580630e62 0x202c02c82430f3d 0x2ec400287730d12 0xd2c21b803d000e)) (q (w 0x15c167803500c6 0x77400b81e6806b 0x20da00bc1c303be 0x1cb439e801107b2) (w 0xf609d8063003e 0xf421d8a6903c9 0x7c21b801d059e 0x1b9201ec063006a)))))))) (q (q (q (q (q (q (w 0x7401a803d01aa 0x7c37b4057886e 0x1660318035007a 0x16401a80570875) (w 0xd601a803d0c76 0x177430380ef00dd 0x91410483cb078e 0x83c113879f002e)) (q (w 0x70c51989cf00d6 0x18c0038bb1000a 0x1d64002403d8696 0x2ea002c0350ebe) (w 0x125c113800b01a6 0x2c01a803d0142 0x9440e3403d80c6 0x9141d985dd0b8a))) (q (q (w 0x28cc022879f001e 0x83c20581c3139e 0xf4025808f0386 0x18c003834b000a) (w 0x1cc422f8114807b 0xd401e87330016 0x30c03e404b80c6 0xf4025873b00af)) (q (w 0xf6005807100c6 0x104413285b30111 0x5c48a81d50982 0x28cc002822b0b8a) (w 0xf34290856515c6 0x1cb406b8760800b 0x18c01a803d0032 0x16609d86ec8097)))) (q (q (q (w 0x16408280050dc9 0xd41e68b1903d2 0x148429c8063007a 0x29b40f940058096) (w 0x12c01e8005003a 0x29a4045400580c6 0x160258063000a 0x150c1c9838b019d)) (q (w 0x89c06a85211466 0x6439e87350496 0xf438e8063006a 0x7600286e7000a) (w 0x640028a690e79 0x22c0318035007a 0x1ea002c063003a 0x66031800515d2))) (q (q (w 0x7639d80c30cf5 0x38c36680b70d1d 0x1400c801d000e 0x14286812700c6) (w 0x1bfa00cc0630116 0x36c33d827b038a 0x26b440f865f0e62 0x7600282270682)) (q (w 0x221c03b81290921 0x38430183cb15d2 0x22fc54b8209002e 0x24fc013805f044e) (w 0xd2c00e80050386 0x85a00bc0191632 0x1b9c1a580050092 0x19fa00bc019002e))))) (q (q (q (q (w 0x11401081bf0cb6 0x207c06d8829010e 0x18c002822705de 0x1428681270142) (w 0x6600b80630032 0x28400c80e90ce9 0x142868127002e 0x2c05d401780c6)) (q (w 0x1cf453480a28033 0x760318017003e 0x1400e82070b79 0x18c00b80a3003e) (w 0x760b48616802f 0x14031846f002d 0x161c13a867a800b 0x143400283e70ab6))) (q (q (w 0x140994017800e 0x9e30e8b6e8043 0xd60028585072d 0xf6022803b0249) (w 0x2d2024c00503d9 0xec186813d0242 0xee0028045007a 0x4d2025c4671385)) (q (w 0x92c523821d0056 0x8439e846f0366 0x1b9c002800b003e 0x113433a40218e72) (w 0x2e14052861a80b3 0xb3401d405f8496 0x7b407c800b0876 0x48409e403b800a)))) (q (q (q (w 0xb34023877701a2 0xec22680a300b2 0x140f680f90016 0x35c07d87608077) (w 0x39439685570676 0x14005801f0076 0x186c239805e8077 0x2c226843b14c6)) (q (w 0x81c3724059879a 0x164103872c80bf 0x7c010803b00be 0x3d4022403b8016) (w 0x1407c82cd007a 0x137a01ec0050f7e 0x13dc1938aa111d6 0xdc1dd405989fa))) (q (q (w 0x19a400480eb01ba 0x2c04a816d00b2 0x1c4a02cc00507ce 0x2402e80dd01da) (w 0x3fc02c88af0cd2 0x1ca401f81b30a2e 0x1d7202cc0050016 0x162402c805d8216)) (q (w 0x141f3800b0a2e 0x164232805c80b3 0x1dc401e8687000a 0xec39486f30356) (w 0x792010c0210016 0x11f43f7814b14e2 0x143400582630016 0x1400588170676)))))) (q (q (q (q (q (w 0x156c2c28b528077 0x1a8c396403d87ce 0x14e40058817007a 0xee00280210076) (w 0xf612581130121 0x143401d803f0155 0x1407e403b8042 0x2d4c0a788bc80b3)) (q (w 0x14e41f3805900bb 0x17201dc0210076 0x20641f3800b0c76 0x86002803b0042) (w 0x5b201dc03f0295 0x140bc405d800a 0x18e002810280bf 0x205a032c00503f9))) (q (q (w 0x1440c406b800a 0x1c6002820480df 0x179a03bc0050685 0x1411f407b800a) (w 0x22600280cc80fb 0xb42046c0050535 0x14170408f800a 0x25600282fe8123)) (q (w 0xcba04bc0050611 0x140f040a5800a 0x2ee0028116816b 0xcea061c00506f5) (w 0x141cb40c7800a 0x560028014819b 0xf02067c0050835 0x140f540d1800a)))) (q (q (q (w 0x35e00280f681ab 0xc32070c00501e1 0x1405340e3800a 0x3a600281b4814f) (w 0xda015c0050055 0x140734037800a 0x16002800881cf 0xee2004c5070029)) (q (w 0x3ae02c8015817e 0x102076c0210141 0x1dba020c72311c2 0xa9c2b040f1846e) (w 0x2c207ac24b021a 0x3de07680b18092 0x3e621d803b0a2d 0x2d605280b50705))) (q (q (w 0x103c05784730122 0x3dc076843b0082 0x14041ca40418016 0x19e41e2815105b6) (w 0x2a8c0ca85830ace 0x10429c80f50496 0x28cc00587250e3a 0x143407b80ed0ab6)) (q (w 0x24405780b48083 0x103c239800b0876 0x3dc237803d0e66 0x246076804100fe) (w 0x1874216833f1101 0x884041853f0932 0x1484509826b173e 0x1ccc20784730122))))) (q (q (q (w 0x6cc01e80f51546 0x10403f87350496 0x3dc0768a3308de 0x2c5c282628083) (w 0x292424681008107 0xff42078473018a 0x14e42ad85830eba 0x2c07c852114d6)) (q (w 0x3b407b80410106 0x16406283b88123 0x29ac04880250d02 0x3dc04180f90a42) (w 0x106020800b01da 0x1cf2041c0930e51 0x1d2a048c739003e 0xdd203fc01f00fe))) (q (w 0x840508739003e 0xb5a049c00b0082 0x241c279877b0336 0x14430780890866) (w 0x21403182910052 0xee406c8045014e 0xff421b80c507c2 0x14c00b0006)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033172055),(1,16979255381),(2,140202430668945),(3,139102516093015),(4,17114800353),(5,1876181),(6,1148557008503054549),(8,66527433515093),(10,1843384),(11,1139527812236910689),(12,15101239396),(13,32039855012066195602448421),(14,1507344),(15,17114497145),(16,1876065),(17,139649050722388),(18,2040039),(19,2535558719188412933788594099044393),(20,77078171616941186464014421),(21,56823350908559752968929321),(23,4612172457768839995430),(25,122105418738543344583229472),(26,1144052860529328352),(27,9408776339025313374353),(28,1148544913203888273),(29,16711123029),(30,572014334193360937),(31,8322211925),(32,15368970295),(34,132),(35,1122344),(36,1515560),(37,4464575966839121977380),(38,15101239453),(41,309517049934625056152720056337),(42,2576175541549400078894363407040573),(43,139102516117625),(44,2039993),(45,2535600813986300550983786336542761),(46,12617924772),(47,12617973924),(48,8781650092566125265071),(50,16980091037),(51,97317853192233),(52,17114800168),(53,136903426252884),(55,16711622710),(56,12349489325),(58,68723637968928),(59,140204578373788),(60,144295177614661969289643603397110472425476),(61,4575269945379467411500),(62,16712007844),(63,7821987007332795211861),(64,9298194957618987671645),(65,136353669955668),(68,140199410892957),(69,8322490422),(70,16577429688),(71,139100570288285),(72,136353669955670),(73,136354810478647),(74,633902378285772162791220945016),(75,17181909224),(77,1842040974185308206),(78,12349341736),(80,1835104),(81,116556353568822),(82,127558718603397),(83,140200551620741),(85,983126),(86,140203236384913),(88,1843240),(93,139103523479709),(96,1040453573605990511),(97,14161477796),(99,2064508),(100,16980386005),(101,123709354033309),(102,17181909238),(103,17181909156),(104,16577396900),(105,959335447086800956),(106,16845865144),(107,11074052136),(108,1013431975707672733),(110,14631444625),(112,11611185192),(113,103366442131496),(114,139102449025145),(115,8117414167029421940869),(116,138000320405637),(117,2040033),(119,123315045764145496264917058),(120,138546787582048),(121,140202833780893),(124,116556555026517),(131,1026915284114505769),(132,14698586269),(135,139104865656952),(136,17181909032),(142,139103053660317),(143,959380530620670085),(155,1117020816129425449),(163,9445872513899270996140),(165,2039894),(166,68726725288027),(171,17614238573116594006839822205619388460),(180,1318928),(187,137997098778716),(192,140202431127709),(194,15101239501),(197,68726859538473),(207,8523595823),(214,32988368994321),(215,572025878931578965),(230,572014334193565744),(249,116556353503286),(257,16711622696),(261,1044961571682451589),(264,139103522725988),(279,77379554490038381133307937),(281,7637731257222756966536),(285,8121049129),(297,123709958095056),(305,116556286443604),(309,572025879132758064),(313,1802453),(315,56631627538511),(325,38085258954455229361668140),(326,77078319285472674971369662),(335,33551454981412405790564396),(338,1468220762757849094),(343,463926289976598566),(345,16980279452),(348,16712015912),(356,8053940326),(361,468430992873742368),(363,14631420108),(384,9408974522152426143905),(385,20771337627079354275789099880530952236),(391,136905707946024),(394,1507473),(395,563017030140862524),(402,563003284902903825),(412,572010482681323537),(428,15101280465),(448,4464575966839121977352),(451,53332488675407),(463,121510330744989),(476,1507488),(484,69825498669118),(487,69825498570814),(489,1153045214430208095),(490,572016533216993328),(509,68726389776452),(510,136354543075484),(524,1013431426018943109),(541,16913170556),(550,572025878663061559),(554,69827377799260),(590,15101288661),(629,140754468642973),(721,3350793),(730,66527232188501),(742,1148554259388268664),(769,3318087),(784,15101001864),(798,17046732926),(802,8117495246118244843677),(819,1157564206751039677),(842,486445940870553617),(895,1081430),(905,16644079736),(958,69827377741886),(969,8254898231),(970,8523595831),(977,2109620692289712716714784967737380),(978,14295908485),(979,16846069893),(994,69827176415287),(1004,262470492037476332793191841836),(1029,14295867549),(1031,69822679687200),(1044,1319008),(1062,69827377856604),(1064,125352715067446),(1070,68727664844892),(1074,4612172464368527114300),(1086,1148553160883396798),(1108,6510313489),(1123,125352446599222),(1130,68727664844860),(1147,544992186539229222),(1156,140754199298102),(1169,572013784303329321),(1170,1139540462862303411),(1175,136354743525417),(1180,3837386693623241170985),(1183,30239925542919),(1193,69827377799228),(1196,8389484636),(1198,8389361723),(1207,68725651120160),(1210,486445391383175204),(1212,3837386691975785865248),(1215,8744783632612264771741),(1217,8523595835),(1237,463926292258414633),(1240,563007134804607024),(1266,563010433540988976),(1277,9740317738225044078596),(1287,59380540940324),(1289,69827377872958),(1296,14765695109),(1304,1139540462795194525),(1305,67),(1316,17181712591),(1328,77380587534779238151618717),(1329,69825901346871),(1352,60480119504937),(1361,4161241129),(1432,572024230133956687),(1451,572025879065796695),(1452,8389492795),(1463,59380607877161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x103c23980a50089 0x1fc3b880290eba 0x10405080930106 0x284075800b0042) (w 0x1bc00a40298042 0x2c0f986f3002b 0x2e01080290dd2 0x8621d80e501f1)) (q (w 0xe1400b84550e75 0x1ce4005873104e6 0x51a00bc72f0e3a 0x12404780d501c2) (w 0x1bfa014c00b00ca 0x124032804181c6 0xc5c10e804080a3 0xd2c028843b0a42))) (q (q (w 0x106397867b0092 0x298454880c10239 0x11b401587330b0e 0x2c03287310e72) (w 0x203c1f680bd0366 0x92c0638795078a 0x156c02083390cbe 0x6bc33d80170e5e)) (q (w 0x2c39780170e62 0x23200bc14b0dce 0xae404b84f50cce 0x2dc1dc402b861e) (w 0x30c03881068083 0x2c510835b0a06 0x164046851a80a3 0x5cc3d2810680c7)))) (q (q (q (w 0x1f4031807189ea 0x18e00580590a36 0x1a1a03fc08b0de5 0x5c063800709d6) (w 0x2a8a042c55b0b0e 0x1e8c01480df00f6 0x1f141e484e30566 0x11a40cf83cf1306)) (q (w 0x10ec39087250496 0xf3451980850e52 0x5c01f855b0b0e 0x8443aa40298016) (w 0x1fa03dc00b0ea6 0x113400b40298052 0x152042c02900ff 0x11a45988953029a))) (q (q (w 0x126c5198521079a 0x23e00586ea80ab 0x21404780550de5 0x1d32014c029002e) (w 0x156005802514c6 0x1a02015c2030055 0xf3402a40859246 0xa401580c680ab)) (q (w 0x2ec04280548127 0xa40128017018e 0x196202ac00b0126 0x6cc0e68327062a) (w 0x1bc23580250dda 0x154063802b011e 0x1c4046402b8052 0x44402c80cd019e))))) (q (q (q (q (w 0x14e42c280290016 0x1b92015c55b0056 0xf3401d826314c6 0xac014850d002e) (w 0x242202ac07f0057 0x14e42c2805516ae 0x5c2ad80290056 0xa400080168053)) (q (w 0x41a014c0b1002f 0x27c073805d02ea 0x112015c5030016 0xec44bf892501ce) (w 0x5c05f867b00ca 0xf4a02ac0c70016 0x21343be867b070a 0x160c12587310936))) (q (q (w 0x5c2ad80550a72 0x1d3202ac6e70016 0x17600586eb007a 0x98a02ac14b00a9) (w 0x26201ec6e5007a 0x2fc1d882530152 0xc741fe8065802e 0x2a8c10e800716de)) (q (w 0x31c05f83b90092 0x15403d8469002e 0xd62037c24b0a1a 0xff400b80651462) (w 0x1bc10e80070932 0x92c0148aa3018e 0x22c2868055002e 0x884117802680cb)))) (q (q (q (w 0xf141e88aa304ce 0x284c3be826b097e 0x92c014846f0366 0x14e42c18055002e) (w 0x9e2ad850d00ca 0x231c051804d0ce9 0x2c00b8a33004e 0x1d34232805c804f)) (q (w 0x2c0138753004a 0x5a02ec029009b 0xac06540658192 0x87434383ab018a) (w 0xf9c03280f112a6 0xa400b805d004e 0x1bb200bc01701d6 0x12f4181402b87aa))) (q (q (w 0x279402ec229097e 0x2d64519876312a6 0xf401f849b0366 0x154013801708d6) (w 0xaa032c029009a 0xf401f849b0366 0x154013801708d6 0x1940128029009a)) (q (w 0x2794164805c8057 0x2d64015892312a6 0x11ac01e803f0936 0x5c01481b3009a) (w 0x5e519802700aa 0x9e05b80490139 0x1e92014c00b0cfe 0x1bfc015c0d70186)))))) (q (q (q (q (q (w 0xac389403d8092 0x31c01e80070092 0xac01080828057 0xf40484021802e) (w 0x91403a402b802e 0x1f6404d81ac807b 0x55a026c38901de 0xc9402683f312de)) (q (w 0x102c01e82d312f2 0x12400e80b308be 0x2c4050401d8d06 0x845198027003a) (w 0x19d200ec0290056 0x1a1a00ec01d004e 0x7600e8021804e 0x112014c0170e79))) (q (q (w 0x20c01180c30f4a 0x1d5a01ec0170092 0xf400580170b6a 0xf9c18040298052) (w 0x21c414801f000e 0x9c340804700ee 0xa4015801d0092 0x8c03e401d8042)) (q (w 0x72010c0170696 0xae401040278296 0x8600b801d0e5a 0xc08886210b09) (w 0x9c00e82030042 0x7600e8069008e 0xfec13b801b141d 0x36c02f401b8936)))) (q (q (q (w 0x126c0698a0f043a 0x9e08f82d68043 0xa600b80090105 0x202c33680270c79) (w 0x31c34580530212 0x5c3b5873d000e 0x153401a4027803a 0x14402f80d1019e)) (q (w 0x7400b802300b2 0x1d2c37b80270ee2 0xca011c0171466 0x181430185a313f6) (w 0x26ac009802d054a 0x12c15783811272 0x7439887350226 0x15c06340138016))) (q (q (w 0x202c01c865e804f 0x126c33d86950302 0x1cc40098733004e 0x7423781b30dce) (w 0x82c02240138016 0x4dc33280278086 0xa32015c00b003a 0x1141f287a7014e)) (q (w 0xa7c3c9402d873e 0x34c0c5885d0452 0x25741c3802d0cfe 0x11bc0038273070a) (w 0x14c015800b003a 0x8ec00380c700b6 0x7428680a11466 0x1bb2015c0a10026))))) (q (q (q (q (w 0x196416b801b015a 0x534084880b0646 0x214433a89b10d2a 0x31c11d802b0dd6) (w 0x11bc0508013000e 0x2c00e80230366 0x9c34a86688027 0x1d4c24d892f026e)) (q (w 0x15ba00dc00b003a 0x9cc263838502ee 0x42440582d70b9a 0x142c3a9849b0b12) (w 0x31c00d86870016 0x19fa00dc0a1021e 0x1a0401080278016 0x15ec22d80c70082))) (q (q (w 0x141c066806300b2 0x4c00e801b004a 0x943a640138046 0x74497846b08ca) (w 0x10433c401b8016 0x5c009808300d6 0xb5c2c18a488027 0x1cf424e8185000e)) (q (w 0x1e00b80130a1a 0xaec14e88f70031 0x6cc08983810062 0xd642868437026e) (w 0x19d4005801d093a 0x66009800701e6 0xba006c00b0019 0xa2c129810d070a)))) (q (q (q (w 0x19d41148221053e 0x9c069849b0316 0xd6416b82fd07ba 0x6c24e818501e6) (w 0x340638017003a 0x1e00380190026 0x3600b80eb0ee1 0x3400480f30d0d)) (q (w 0x1cb2003c013000e 0x5c00980070052 0x242006c34b000f 0x1dc43ab846d0022) (w 0x7400b800d000e 0x7c39c40118016 0xb5a009c00d0022 0x12d401b80950466))) (q (q (w 0x44c4ba844501b6 0x10c00f87530816 0x2c00e800501ba 0x19c0364019801a) (w 0xb5c01b804f00e6 0x37400c875d015a 0x19a40b48043000a 0x162424d88a90d0e)) (q (w 0xfc1c780030ea6 0x7c37987470026 0x1c006801d0022 0xc0a001c01b0016) (w 0x12ec25c897501be 0x126c2058113088a 0x2d64003801d0036 0x106432240058936))))))) (q (q (q (q (w 0x4c17e83028027 0x1c00d821d0452 0x22407485788033 0x64009817d098e) (w 0x4e1f0850b043a 0x4a00ccaa30039 0x24fc03c40138442 0x23542a3834d09ce)) (q (w 0x7424d801b10ca 0x641248245000e 0xb5c15480608033 0x224264887d06b2) (w 0x29c009801902b6 0x142c06c8713001e 0x1c4437980050eba 0x2fc1f087630ea6))) (q (q (w 0xff4005800d003e 0x5c00f809101f2 0xc008800d000e 0x164020867e8007) (w 0x12005c00b0006 0x41c789591466 0xc01d850d0156 0xee2007c0070016)) (q (w 0x199405c801180b2 0x1d0404088a90d02 0xec29c8025001e 0x3600680070006) (w 0x1c1c788a90cb1 0x2ac0008011017a 0x34001803b0a1a 0x122c2224001800e)))) (q (w 0x11840898a33000a 0x2c001803b0816 0x1d82002c01d000e 0xc01280050012) (w 0xa002c0170002 0x28001002a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h14 h28 h32 h44 h56 h58 h59 h64 h74 h75 h76 h79 h100 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u76 Z1436 76),(R Z2484 u108 108),Z3647⟩,⟨(R (R Z481 u12 12) u14 14),Z1732,(R u100 Z2689 100),(R Z3954 u14 14)⟩,⟨Z928,(R u37 Z1960 37),(R u121 Z2943 121),Z4085⟩,⟨(R u21 Z1131 21),(R u101 Z2320 101),Z3302,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1504 32),(R (R Z2562 u58 58) u178 178),Z3750⟩,⟨(R u79 (R u75 Z756 75) 79),Z1784,(R u56 Z2767 56),Z4004⟩,⟨Z969,Z2020,(R u57 Z3106 57),Z4116⟩,⟨(R u32 Z1187 32),Z2361,Z3357,(R u32 Z1187 32)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1550 u96 96),Z2613,Z3825⟩,⟨(R u79 Z812 79),(R u37 Z1875 37),Z2823,Z4029⟩,⟨Z1041,(R u57 Z2074 57),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4134⟩,⟨Z1235,Z2380,Z3489,Z1235⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2651,Z3909⟩,⟨Z897,(R u37 Z1908 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4049⟩,⟨(R u21 Z1080 21),(R (R (R Z2169 u74 74) u108 108) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4153⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2418 79),Z3559,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1452 21),Z2488,Z3663⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1750 100),(R u37 (R u21 Z2710 21) 37),(R Z3959 u14 14)⟩,⟨Z933,(R u37 Z1972 37),(R u121 Z3027 121),Z4091⟩,⟨(R u21 Z1144 21),Z2332,(R (R Z3316 u96 96) u120 120),(R u21 Z1144 21)⟩⟩,⟨⟨(R Z87 u74 74),(R u32 Z1515 32),Z2583,Z3756⟩,⟨(R u79 (R u75 Z763 75) 79),(R u100 Z1797 100),Z2778,Z4014⟩,⟨Z990,(R Z2033 u36 36),(R u57 Z3118 57),Z4121⟩,⟨Z1194,Z2367,Z3417,Z1194⟩⟩,⟨⟨Z284,(R u32 Z1558 32),Z2630,Z3868⟩,⟨(R u76 Z821 76),(R u37 Z1885 37),Z2850,(R Z4034 u91 91)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2112 u73 73) u107 107),Z3198,Z4139⟩,⟨(R u57 Z1248 57),Z2385,Z3496,(R u57 Z1248 57)⟩⟩,⟨⟨Z372,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u56 Z2658 56),Z3915⟩,⟨Z903,(R u37 Z1913 37),(R u57 Z2926 57),(R Z4056 u91 91)⟩,⟨(R Z1102 u150 150),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3239,Z4159⟩,⟨(R Z1336 u122 122),Z2437,Z3604,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1462 21),Z2537,Z3670⟩,⟨(R u79 Z660 79),(R u100 Z1754 100),(R u101 (R u85 Z2736 85) 101),(R Z3985 u91 91)⟩,⟨Z944,(R u101 Z1995 101),Z3087,Z4097⟩,⟨(R u85 Z1159 85),Z2343,Z3321,(R u85 Z1159 85)⟩⟩,⟨⟨Z141,Z1533,(R Z2591 u122 122),Z3769⟩,⟨Z777,(R u100 Z1856 100),(R Z2802 u120 120),Z4020⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z2048 100),(R u121 Z3138 121),(R Z4125 u107 107)⟩,⟨(R u32 Z1199 32),Z2371,Z3446,(R u32 Z1199 32)⟩⟩,⟨⟨Z290,Z1571,Z2642,(R Z3896 u14 14)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R Z2856 u120 120),(R Z4040 u107 107)⟩,⟨(R u85 Z1065 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3205 u122 122),Z4143⟩,⟨(R u121 Z1268 121),Z2394,Z3506,(R u121 Z1268 121)⟩⟩,⟨⟨Z404,(R u37 (R u1 Z1677 1) 37),Z2675,(R Z3943 u14 14)⟩,⟨Z920,(R u101 Z1936 101),(R u121 Z2935 121),(R Z4060 u91 91)⟩,⟨(R u85 Z1106 85),(R u37 Z2285 37),Z3259,Z4166⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632,(R (R Z1340 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1493 85),Z2551,Z3745⟩,⟨(R Z720 u74 74),Z1758,Z2753,Z3996⟩,⟨Z956,(R u101 Z2000 101),(R (R Z3101 u108 108) u122 122),Z4101⟩,⟨(R u85 Z1170 85),(R Z2354 u14 14),Z3328,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1545,Z2600,Z3817⟩,⟨(R u79 Z805 79),(R (R u100 Z1868 100) u108 108),(R u56 Z2812 56),Z4025⟩,⟨Z1037,(R Z2061 u120 120),Z3158,(R Z4130 u107 107)⟩,⟨Z1214,Z2375,Z3470,Z1214⟩⟩,⟨⟨(R Z297 u69 69),(R u32 Z1608 32),Z2646,(R Z3902 u91 91)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4044⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2164 u108 108) u122 122),(R Z3210 u122 122),Z4148⟩,⟨Z1296,Z2411,Z3522,Z1296⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R u101 (R u65 Z1703 65) 101),Z2682,(R Z3950 u14 14)⟩,⟨Z924,(R u101 Z1941 101),(R u121 Z2939 121),Z4081⟩,⟨(R u85 Z1111 85),(R Z2299 u173 173),Z3263,(R u85 Z1111 85)⟩,⟨(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2475,Z3641,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u76 Z1440 76),Z2485,Z3649⟩,⟨(R (R Z485 u12 12) u14 14),(R Z1734 u36 36),(R u100 Z2693 100),(R Z3955 u14 14)⟩,⟨Z929,(R u37 Z1961 37),(R u121 Z2944 121),Z4086⟩,⟨(R u21 Z1133 21),Z2325,(R (R Z3312 u96 96) u120 120),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1507,(R (R Z2563 u58 58) u178 178),Z3752⟩,⟨(R u79 (R u75 Z757 75) 79),Z1785,(R u56 Z2768 56),Z4007⟩,⟨(R (R Z983 u67 67) u91 91),(R u56 Z2025 56),(R u57 Z3111 57),Z4117⟩,⟨Z1188,Z2362,Z3359,Z1188⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1553,(R (R Z2615 u59 59) u179 179),Z3854⟩,⟨(R u76 Z814 76),(R u37 Z1876 37),Z2824,Z4031⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4135⟩,⟨(R u57 Z1239 57),Z2381,Z3491,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u56 Z2652 56),Z3910⟩,⟨Z898,(R u37 Z1910 37),(R u57 Z2923 57),(R Z4052 u91 91)⟩,⟨(R u21 Z1081 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4156⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2424 79),Z3560,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1456 21),(R u57 Z2490 57),Z3665⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1751 100),(R u37 (R u21 Z2716 21) 37),(R Z3960 u14 14)⟩,⟨Z936,(R u101 Z1985 101),(R u121 Z3036 121),Z4092⟩,⟨(R u85 Z1156 85),Z2335,Z3317,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1518,Z2586,Z3757⟩,⟨(R u79 (R u75 Z767 75) 79),(R (R Z1817 u67 67) u107 107),Z2796,Z4016⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2042 100),Z3129,Z4122⟩,⟨(R u56 Z1195 56),Z2368,Z3418,(R u56 Z1195 56)⟩⟩,⟨⟨Z286,(R u32 Z1560 32),Z2636,Z3870⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),Z2851,Z4036⟩,⟨(R u85 Z1060 85),Z2117,Z3199,Z4140⟩,⟨(R u57 Z1251 57),Z2387,Z3500,(R u57 Z1251 57)⟩⟩,⟨⟨Z400,Z1659,(R u56 Z2660 56),Z3916⟩,⟨Z906,(R u101 Z1932 101),(R u57 Z2927 57),(R Z4057 u91 91)⟩,⟨(R u85 Z1103 85),Z2276,Z3246,Z4160⟩,⟨(R (R Z1337 u74 74) u122 122),Z2439,Z3610,(R (R Z1337 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1475 85),Z2541,Z3689⟩,⟨Z705,Z1755,(R u101 (R u85 Z2742 85) 101),(R Z3986 u91 91)⟩,⟨Z945,(R u101 Z1996 101),Z3096,Z4098⟩,⟨(R u85 Z1166 85),Z2346,Z3322,(R u85 Z1166 85)⟩⟩,⟨⟨Z153,Z1536,(R Z2592 u122 122),Z3773⟩,⟨(R u32 Z797 32),(R (R u100 Z1865 100) u108 108),(R Z2803 u120 120),Z4021⟩,⟨Z1020,(R u100 Z2050 100),(R u121 Z3143 121),(R Z4126 u107 107)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2372,Z3447,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z291,(R Z1579 u15 15),Z2643,Z3899⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),(R u56 Z2862 56),Z4041⟩,⟨(R u85 Z1066 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3206 u122 122),Z4145⟩,⟨(R (R Z1282 u73 73) u91 91),Z2399,Z3517,(R (R Z1282 u73 73) u91 91)⟩⟩,⟨⟨Z405,(R u37 (R u1 Z1678 1) 37),(R u100 Z2676 100),(R Z3944 u14 14)⟩,⟨Z921,(R u101 Z1937 101),(R u121 Z2936 121),(R Z4062 u91 91)⟩,⟨(R u85 Z1107 85),(R u37 Z2287 37),Z3260,Z4167⟩,⟨Z1352,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3635,Z1352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1496,Z2553,Z3746⟩,⟨Z721,Z1763,(R u56 Z2764 56),(R Z3998 u107 107)⟩,⟨Z957,Z2009,(R (R Z3102 u108 108) u122 122),Z4102⟩,⟨(R u85 Z1171 85),Z2356,Z3351,(R u85 Z1171 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1546,Z2604,Z3820⟩,⟨(R u79 Z807 79),(R (R u100 Z1869 100) u108 108),(R u56 Z2813 56),Z4026⟩,⟨Z1038,Z2064,Z3166,(R Z4131 u107 107)⟩,⟨Z1220,Z2376,Z3471,Z1220⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1609 32),Z2647,Z3905⟩,⟨Z883,Z1905,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4045⟩,⟨Z1076,(R (R (R Z2166 u74 74) u108 108) u122 122),Z3211,Z4149⟩,⟨Z1305,(R u79 Z2412 79),Z3524,Z1305⟩⟩,⟨⟨Z469,(R u101 (R u65 Z1704 65) 101),(R u100 Z2683 100),(R (R Z3951 u14 14) u107 107)⟩,⟨Z925,Z1957,(R u121 Z2940 121),Z4082⟩,⟨(R u85 Z1112 85),(R u101 Z2304 101),Z3291,(R u85 Z1112 85)⟩,⟨(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2477,Z3642,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1442 u91 91) u96 96),(R Z2486 u108 108),Z3651⟩,⟨(R u76 (R u75 Z599 75) 76),(R Z1735 u36 36),(R Z2695 u120 120),(R Z3956 u14 14)⟩,⟨Z930,(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122),Z4088⟩,⟨(R u21 Z1140 21),Z2329,(R (R Z3314 u96 96) u120 120),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1511 32),(R (R Z2565 u58 58) u178 178),Z3754⟩,⟨(R u79 (R u75 Z761 75) 79),(R Z1787 u36 36),Z2770,Z4008⟩,⟨(R (R Z988 u67 67) u91 91),Z2026,(R u57 Z3112 57),Z4118⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2365,Z3412,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u100 Z186 100),(R u32 Z1554 32),(R (R Z2616 u59 59) u179 179),Z3866⟩,⟨(R u76 Z816 76),(R u37 Z1879 37),Z2832,Z4032⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),(R (R Z3183 u58 58) u190 190),Z4136⟩,⟨(R u57 Z1242 57),Z2382,Z3493,(R u57 Z1242 57)⟩⟩,⟨⟨Z353,(R (R (R u32 Z1630 32) u64 64) u160 160),(R u56 Z2654 56),Z3911⟩,⟨Z899,(R u37 Z1911 37),(R u57 Z2924 57),(R Z4054 u91 91)⟩,⟨(R u21 Z1083 21),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4157⟩,⟨Z1319,(R u79 Z2428 79),Z3598,Z1319⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u21 Z1458 21),Z2511,Z3666⟩,⟨(R u79 Z647 79),(R u100 Z1752 100),(R u37 (R u21 Z2719 21) 37),Z3982⟩,⟨Z941,(R u101 Z1986 101),Z3052,Z4093⟩,⟨(R u85 Z1157 85),Z2340,Z3318,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1525 u14 14),(R Z2588 u122 122),Z3765⟩,⟨(R u79 (R u75 Z769 75) 79),(R u100 Z1845 100),Z2797,Z4017⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2044 100),(R u121 Z3132 121),Z4123⟩,⟨(R u32 Z1196 32),Z2369,Z3420,(R u32 Z1196 32)⟩⟩,⟨⟨Z287,(R u32 Z1562 32),Z2639,Z3871⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2852,Z4037⟩,⟨(R u85 Z1061 85),Z2135,Z3200,Z4141⟩,⟨(R u57 Z1254 57),Z2388,Z3501,(R u57 Z1254 57)⟩⟩,⟨⟨Z401,(R u37 (R u1 Z1666 1) 37),Z2662,Z3917⟩,⟨Z907,(R u101 Z1933 101),(R u57 Z2928 57),(R Z4058 u91 91)⟩,⟨(R u85 Z1104 85),(R u37 Z2278 37),Z3247,Z4161⟩,⟨(R (R Z1338 u74 74) u122 122),Z2444,Z3612,(R (R Z1338 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1481 85),Z2547,Z3691⟩,⟨(R Z718 u74 74),Z1756,(R u101 (R u85 Z2745 85) 101),Z3991⟩,⟨Z946,(R u101 Z1997 101),(R (R Z3099 u108 108) u122 122),Z4099⟩,⟨(R u85 Z1167 85),(R Z2351 u14 14),Z3325,(R u85 Z1167 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1543,(R Z2593 u122 122),Z3774⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R u100 Z1866 100) u108 108),Z2806,Z4023⟩,⟨Z1024,Z2052,(R u121 Z3144 121),(R Z4127 u107 107)⟩,⟨(R u56 Z1201 56),Z2373,Z3449,(R u56 Z1201 56)⟩⟩,⟨⟨Z293,(R u79 Z1595 79),Z2644,Z3900⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),(R u56 Z2863 56),Z4042⟩,⟨(R u85 Z1068 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3207 u122 122),Z4146⟩,⟨Z1288,(R Z2404 u15 15),Z3519,Z1288⟩⟩,⟨⟨(R u1 Z414 1),(R u101 (R u65 Z1692 65) 101),Z2677,(R (R Z3945 u14 14) u91 91)⟩,⟨Z922,(R u101 Z1938 101),(R u121 Z2937 121),(R Z4063 u91 91)⟩,⟨(R u85 Z1108 85),(R u37 Z2290 37),Z3261,(R u85 Z1108 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3637,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1500,Z2557,Z3747⟩,⟨(R Z722 u74 74),Z1765,(R u56 Z2765 56),Z4000⟩,⟨Z959,Z2011,(R (R Z3104 u108 108) u122 122),(R Z4114 u107 107)⟩,⟨Z1180,Z2358,Z3352,Z1180⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z1547 u96 96),Z2606,Z3823⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R u100 Z1870 100) u108 108),(R u56 Z2814 56),Z4027⟩,⟨Z1039,(R u57 Z2067 57),Z3167,(R Z4132 u107 107)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2378,Z3475,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1614 32),(R u56 Z2648 56),Z3907⟩,⟨Z894,(R u37 Z1906 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4047⟩,⟨(R u21 Z1077 21),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3227,Z4151⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2416,Z3525,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z479,Z1712,(R u100 Z2687 100),(R Z3952 u14 14)⟩,⟨Z926,Z1958,(R u121 Z2941 121),(R Z4083 u107 107)⟩,⟨Z1129,(R u101 Z2310 101),Z3293,Z1129⟩,⟨(R u76 Z1434 76),(R Z2482 u108 108),Z3644,(R u76 Z1434 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1449 21),(R Z2487 u108 108),Z3661⟩,⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R u100 Z1749 100),Z2700,(R Z3958 u14 14)⟩,⟨Z932,(R u37 Z1970 37),(R u121 Z3026 121),Z4090⟩,⟨(R u21 Z1142 21),Z2330,(R (R Z3315 u96 96) u120 120),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1513 32),(R (R Z2567 u58 58) u178 178),Z3755⟩,⟨(R u79 (R u75 Z762 75) 79),(R Z1788 u36 36),Z2771,Z4012⟩,⟨Z989,(R u56 Z2031 56),(R u57 Z3117 57),Z4119⟩,⟨(R u32 Z1193 32),Z2366,Z3415,(R u32 Z1193 32)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u32 Z1557 32),(R (R Z2618 u59 59) u179 179),Z3867⟩,⟨Z818,(R u37 Z1880 37),Z2849,Z4033⟩,⟨(R u21 Z1050 21),(R u121 Z2096 121),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4138⟩,⟨(R u57 Z1245 57),Z2383,Z3495,(R u57 Z1245 57)⟩⟩,⟨⟨Z371,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2656,Z3913⟩,⟨Z901,(R u37 Z1912 37),(R u57 Z2925 57),(R (R Z4055 u91 91) u107 107)⟩,⟨(R u21 Z1085 21),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4158⟩,⟨Z1325,Z2435,Z3602,Z1325⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1461 21),(R u121 Z2516 121),Z3668⟩,⟨(R u79 Z648 79),(R u100 Z1753 100),(R u37 (R u21 Z2720 21) 37),Z3984⟩,⟨Z943,(R u101 Z1987 101),Z3083,Z4094⟩,⟨(R u85 Z1158 85),Z2341,Z3319,(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1532,(R Z2589 u122 122),Z3767⟩,⟨(R u79 Z774 79),(R u100 Z1847 100),Z2798,(R Z4018 u91 91)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2046,(R u121 Z3137 121),(R Z4124 u107 107)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2370,Z3441,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z288,Z1566,Z2641,Z3872⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R Z2855 u120 120),Z4039⟩,⟨(R u85 Z1064 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3204,Z4142⟩,⟨Z1256,Z2390,Z3505,Z1256⟩⟩,⟨⟨Z403,(R u37 (R u1 Z1672 1) 37),(R u56 Z2665 56),(R Z3942 u14 14)⟩,⟨Z908,(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4059 u91 91)⟩,⟨(R u85 Z1105 85),(R u37 Z2284 37),Z3258,Z4165⟩,⟨(R (R Z1339 u74 74) u122 122),Z2450,Z3613,(R (R Z1339 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1490 85),Z2548,Z3742⟩,⟨(R Z719 u74 74),Z1757,(R u101 (R u85 Z2746 85) 101),Z3992⟩,⟨Z954,(R u101 Z1998 101),(R Z3100 u122 122),Z4100⟩,⟨(R u85 Z1168 85),(R Z2353 u14 14),Z3327,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1544,Z2594,Z3816⟩,⟨(R u79 (R u76 Z804 76) 79),(R u100 Z1867 100),(R u56 Z2811 56),(R Z4024 u107 107)⟩,⟨Z1036,(R u100 Z2055 100),Z3155,(R Z4128 u107 107)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2374,Z3469,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R Z296 u69 69),(R u79 Z1599 79),Z2645,Z3901⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R u56 Z2872 56),Z4043⟩,⟨(R u85 Z1073 85),Z2148,(R Z3209 u122 122),Z4147⟩,⟨Z1294,(R Z2406 u15 15),Z3521,Z1294⟩⟩,⟨⟨(R u1 Z415 1),(R u101 (R u65 Z1698 65) 101),(R u100 Z2681 100),(R Z3948 u14 14)⟩,⟨Z923,(R u101 Z1939 101),(R u121 Z2938 121),(R Z4064 u91 91)⟩,⟨(R u85 Z1109 85),(R u37 Z2291 37),Z3262,(R u85 Z1109 85)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3639,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1501 32),Z2560,Z3749⟩,⟨(R Z723 u74 74),Z1782,(R u56 Z2766 56),Z4002⟩,⟨Z962,(R u56 Z2019 56),Z3105,Z4115⟩,⟨Z1182,Z2359,Z3353,Z1182⟩⟩,⟨⟨(R u100 Z183 100),(R Z1548 u96 96),Z2610,Z3824⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1873 37),(R u56 Z2815 56),Z4028⟩,⟨Z1040,(R u57 Z2070 57),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4133⟩,⟨(R (R Z1232 u96 96) u120 120),Z2379,Z3488,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1620 32),Z2649,(R Z3908 u107 107)⟩,⟨Z896,(R u37 Z1907 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4048⟩,⟨(R u21 Z1078 21),(R (R Z2168 u74 74) u122 122),Z3231,Z4152⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3557,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z1729,Z2688,(R Z3953 u14 14)⟩,⟨Z927,(R u37 Z1959 37),(R u121 Z2942 121),(R Z4084 u107 107)⟩,⟨(R u21 Z1130 21),(R u101 Z2311 101),Z3296,(R u21 Z1130 21)⟩,⟨Z1435,(R Z2483 u108 108),Z3645,Z1435⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
