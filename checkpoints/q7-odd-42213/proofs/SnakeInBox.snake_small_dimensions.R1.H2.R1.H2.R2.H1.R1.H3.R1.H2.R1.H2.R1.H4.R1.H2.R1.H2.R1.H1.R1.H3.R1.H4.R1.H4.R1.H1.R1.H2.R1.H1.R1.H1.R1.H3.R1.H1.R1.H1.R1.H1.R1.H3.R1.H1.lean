import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2689177 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226767) (lf 9076798002144061472918) (lf 123157382692916)) (node (lf 110512261243017) (lf 12819325083) (lf 1062977070778040516) (lf 110512261243017)) (node (lf 2147688470) (lf 47833655336967) (lf 1859795) (lf 2147688470)) (node (lf 56627600613383) (lf 14966972559) (lf 3211601) (lf 56627600613383))) (node (node (lf 11074117765) (lf 106114751783081) (lf 14967087323) (lf 126456722931776)) (node (lf 7674638256168252833928) (lf 12953575611) (lf 128108608659657) (lf 7674638256168252833928)) (node (lf 10805797007) (lf 1035945575865442438) (lf 17248821441) (lf 10805797007)) (node (lf 819750800968704134) (lf 101553901350691461298454544) (lf 1179664) (lf 819750800968704134))) (node (node (lf 11208351879) (lf 8855234388183685070992) (lf 1008927827197329612) (lf 131955757547606)) (node (lf 954846693886673028) (lf 1153027620231151792) (lf 1639371844329504812) (lf 954846693886673028)) (node (lf 12953329809) (lf 8560226109437932765320) (lf 3293467) (lf 12953329809)) (node (lf 1044928033423917192) (lf 8855446076609906966728) (lf 116558433779736) (lf 1044928033423917192))) (node (node (lf 40134926082057) (lf 99517749035156) (lf 123709890961569) (lf 40134926082057)) (node (lf 118207768879251) (lf 117111747322053) (lf 1648379043114500142) (lf 118207768879251)) (node (lf 99517413531813) (lf 7315628109) (lf 3178813) (lf 99517413531813)) (node (lf 11879686309) (lf 990910679573217476) (lf 1966192) (lf 11879686309)))) (node (node (node (lf 1204357) (lf 62125695688745) (lf 119311441764505) (lf 109963377180726)) (node (lf 9731956871) (lf 35738221977645) (lf 1062977070777794724) (lf 9731956871)) (node (lf 720660063086346376) (lf 12027736550504854511622) (lf 16577781975) (lf 720660063086346376)) (node (lf 10847144907794660253702) (lf 62127843434569) (lf 3293533) (lf 10847144907794660253702))) (node (node (lf 13221798021) (lf 132504104607919) (lf 1810525) (lf 123158724870216)) (node (lf 10403094675) (lf 12819325111) (lf 128108608430249) (lf 10403094675)) (node (lf 999887088542466190) (lf 44535120453641) (lf 3187075) (lf 999887088542466190)) (node (lf 26940786663461) (lf 132506252353743) (lf 105562780467216) (lf 26940786663461))) (node (node (lf 13356032135) (lf 12550856883) (lf 15101321431) (lf 126459138850916)) (node (lf 47830433718291) (lf 1153027620096835744) (lf 16175177933) (lf 47830433718291)) (node (lf 123708011454617) (lf 647245) (lf 3227941) (lf 123708011454617)) (node (lf 19998818348) (lf 14295916691) (lf 126454038577176) (lf 19998818348))) (node (node (lf 92919001325703) (lf 450598) (lf 9445746397716005126304) (lf 92919001325703)) (node (lf 100615582834823) (lf 117111478853765) (lf 62129655382064) (lf 100615582834823)) (node (lf 125905424130181) (lf 15906513101) (lf 3293509) (lf 125905424130181)) (node (lf 12684992677) (lf 990910679573102740) (lf 109962437656616) (lf 12684992677)))) (node (node (node (lf 4630585349) (lf 35737416605713) (lf 123709622493385) (lf 125356540198966)) (node (lf 13892706439) (lf 12953559227) (lf 128108608413863) (lf 13892706439)) (node (lf 972865490711134344) (lf 118210990497927) (lf 15906611389) (lf 972865490711134344)) (node (lf 127005338443943) (lf 62127843418185) (lf 3309933) (lf 127005338443943))) (node (node (lf 4764803079) (lf 106114751766673) (lf 191321265045580) (lf 117661971955796)) (node (lf 99516071190675) (lf 4362567728) (lf 132506789159081) (lf 99516071190675)) (node (lf 35736342700049) (lf 43985364631560) (lf 3260675) (lf 35736342700049)) (node (lf 26391030841380) (lf 132505178579145) (lf 126453501706256) (lf 26391030841380))) (node (node (lf 40133852209159) (lf 4026966052) (lf 1843297) (lf 40133852209159)) (node (lf 47832446984211) (lf 46734143692805) (lf 15906676909) (lf 47832446984211)) (node (lf 55528357437477) (lf 1794255) (lf 3227943) (lf 55528357437477)) (node (lf 12483674284) (lf 6174711876) (lf 1490998) (lf 12483674284))) (node (node (lf 92918464454789) (lf 855784546461073558) (lf 15436906723) (lf 92918464454789)) (node (lf 14429642899) (lf 125907840311429) (lf 1153054011597586608) (lf 14429642899)) (node (lf 810742502202318980) (lf 14832738445) (lf 3293511) (lf 810742502202318980)) (node (lf 15906349229) (lf 5839044630) (lf 125355600674856) (lf 15906349229)))) (node (node (node (lf 10000343173) (lf 62125695639569) (lf 1008925627905638600) (lf 116561118134336)) (node (lf 7674566190327676371080) (lf 12953559213) (lf 9076843046387410583718) (lf 7674566190327676371080)) (node (lf 14698111123) (lf 127007486173319) (lf 15839494332) (lf 14698111123)) (node (lf 100617059360903) (lf 62127843385361) (lf 3252619) (lf 100617059360903))) (node (node (lf 9597689991) (lf 132504104607913) (lf 123709890928845) (lf 131955623329876)) (node (lf 117108257235077) (lf 35738154827808) (lf 1080992018976014504) (lf 117108257235077)) (node (lf 1297071879269580816) (lf 128107132035271) (lf 3350935) (lf 1297071879269580816)) (node (lf 128104447385737) (lf 132506252353737) (lf 98966247473176) (lf 128104447385737))) (node (node (lf 40134925950981) (lf 99517816152213) (lf 6510215200) (lf 40134925950981)) (node (lf 10256777044238889312262) (lf 55531042021381) (lf 925743) (lf 10256777044238889312262)) (node (lf 55528894341157) (lf 6241787981) (lf 3244331) (lf 55528894341157)) (node (lf 7315267629) (lf 117112149942421) (lf 1753174) (lf 7315267629))) (node (node (lf 110512261111941) (lf 1107989974220062870) (lf 6778552356) (lf 110512261111941)) (node (lf 14429905047) (lf 1026937276964839556) (lf 9445818463007429755056) (lf 14429905047)) (node (lf 30239724216359) (lf 14027448519) (lf 3244363) (lf 30239724216359)) (node (lf 11879702695) (lf 9076798002144061571270) (lf 105565196386356) (lf 11879702695))))) (node (node (node (node (lf 155653) (lf 855780697969049742) (lf 9076798001593970114710) (lf 126455917625396)) (node (lf 7379454313395251101828) (lf 12550824091) (lf 1062977070778040484) (lf 7379454313395251101828)) (node (lf 1677901832) (lf 56630687948871) (lf 1859763) (lf 1677901832)) (node (lf 56628540203047) (lf 999913480378695822) (lf 3293521) (lf 56628540203047))) (node (node (lf 13221601413) (lf 97318524493969) (lf 14832853147) (lf 131954281152576)) (node (lf 1204243) (lf 106115691372719) (lf 128108608659625) (lf 1204243)) (node (lf 12819112091) (lf 1646665) (lf 141303419248833) (lf 12819112091)) (node (lf 1035923583082487942) (lf 123709085573321) (lf 92368640737296) (lf 1035923583082487942))) (node (node (lf 13355835527) (lf 12282405043) (lf 123710025195735) (lf 125359358771296)) (node (lf 954862087049461892) (lf 1153027620231151776) (lf 1639370194458083372) (lf 954862087049461892)) (node (lf 15100813457) (lf 8560262138234951729288) (lf 3326235) (lf 15100813457)) (node (lf 1044931881915957384) (lf 8855378520966094717072) (lf 117657945423896) (lf 1044931881915957384))) (node (node (lf 84122371432583) (lf 846776247694688404) (lf 9445746397716005191888) (lf 84122371432583)) (node (lf 10268893319) (lf 125907840344261) (lf 1974385) (lf 10268893319)) (node (lf 125905692598437) (lf 3984911095072614285324) (lf 3326269) (lf 125905692598437)) (node (lf 12685025453) (lf 990910679573217428) (lf 98967321215016) (lf 12685025453)))) (node (node (node (lf 1204359) (lf 62126769446959) (lf 123709622509769) (lf 116560447045686)) (node (lf 11745239183) (lf 173727132655660) (lf 1892455) (lf 11745239183)) (node (lf 7969714099905612644488) (lf 118211393167559) (lf 16577781943) (lf 7969714099905612644488)) (node (lf 10847144912193109417990) (lf 62128917192783) (lf 3318163) (lf 10847144912193109417990))) (node (node (lf 1105927) (lf 132503030849681) (lf 53332555767885) (lf 125357748158536)) (node (lf 14161191059) (lf 12819292335) (lf 132506789388489) (lf 14161191059)) (node (lf 999903581619568790) (lf 44535120437257) (lf 3195139) (lf 999903581619568790)) (node (lf 22542605918217) (lf 123709085573265) (lf 109960827043856) (lf 22542605918217))) (node (node (lf 7305658333200028598407) (lf 12282388627) (lf 15101321423) (lf 131956697071716)) (node (lf 30238247673863) (lf 1613893) (lf 16175177901) (lf 30238247673863)) (node (lf 123708011454609) (lf 22146564172) (lf 3309861) (lf 123708011454609)) (node (lf 1433773) (lf 14698602707) (lf 131951596797976) (lf 1433773))) (node (node (lf 110511187370119) (lf 450582) (lf 9445746397715736690848) (lf 110511187370119)) (node (lf 118207768879239) (lf 125907571875973) (lf 141303419347153) (lf 118207768879239)) (node (lf 99517413499013) (lf 14027432077) (lf 3342661) (lf 99517413499013)) (node (lf 11611185293) (lf 1761367) (lf 116559507521576) (lf 11611185293)))) (node (node (node (lf 2483134469) (lf 62126769446957) (lf 123709622493337) (lf 126456051843126)) (node (lf 13892968591) (lf 12685107381) (lf 1108013067185963206) (lf 13892968591)) (node (lf 972865490711117960) (lf 127007083520135) (lf 17181802716) (lf 972865490711117960)) (node (lf 100616656707719) (lf 62128917192781) (lf 3211631) (lf 100616656707719))) (node (node (lf 2617434119) (lf 132504104607917) (lf 123709890978005) (lf 123159530176596)) (node (lf 117108257235091) (lf 4362567712) (lf 1080992019110461640) (lf 117108257235091)) (node (lf 53328528744465) (lf 43985364615176) (lf 3293443) (lf 53328528744465)) (node (lf 22542538801160) (lf 114912724066449) (lf 131951059927056) (lf 22542538801160))) (node (node (lf 40134925950983) (lf 491573) (lf 53332555735073) (lf 40134925950983)) (node (lf 47832446984199) (lf 55530236715013) (lf 1080994217999302828) (lf 47832446984199)) (node (lf 29139809902597) (lf 14631420108) (lf 3309863) (lf 29139809902597)) (node (lf 1417261) (lf 753749) (lf 1572928) (lf 1417261))) (node (node (lf 110510650499205) (lf 1107989974220161190) (lf 1876069) (lf 110510650499205)) (node (lf 118209782145171) (lf 125908377182341) (lf 1085497268139327664) (lf 118209782145171)) (node (lf 1026915284316102788) (lf 5436465223) (lf 3342663) (lf 1026915284316102788)) (node (lf 3288719399) (lf 5839044630) (lf 126455112319016) (lf 3288719399)))) (node (node (node (lf 11074084997) (lf 62126769446929) (lf 1008925627905638552) (lf 117660629778496)) (node (lf 7674638247921714299016) (lf 12685058221) (lf 1108013067185733798) (lf 7674638247921714299016)) (node (lf 14698373275) (lf 127008023044231) (lf 140753327849660) (lf 14698373275)) (node (lf 127005875364007) (lf 62128917192721) (lf 3187075) (lf 127005875364007))) (node (node (lf 10134560903) (lf 132503030800529) (lf 15101305045) (lf 123159664394326)) (node (lf 117110136316053) (lf 106115691421857) (lf 1941613) (lf 117110136316053)) (node (lf 10805780625) (lf 128106595147913) (lf 3277079) (lf 10805780625)) (node (lf 792726454291169416) (lf 123709085524113) (lf 100065759117336) (lf 792726454291169416))) (node (node (lf 22541666230281) (lf 103915996881045) (lf 53332488618016) (lf 22541666230281)) (node (lf 10256777044238822162438) (lf 11953868503918762827780) (lf 843855) (lf 10256777044238822162438)) (node (lf 55528894275589) (lf 7315529805) (lf 3309867) (lf 55528894275589)) (node (lf 4094009381) (lf 121510599237781) (lf 1835104) (lf 4094009381))) (node (node (lf 92919001391241) (lf 9076653868811560468630) (lf 59380406452260) (lf 92919001391241)) (node (lf 118209782145159) (lf 1630279) (lf 2023651) (lf 118209782145159)) (node (lf 56628003282983) (lf 14966989007) (lf 3260747) (lf 56628003282983)) (node (lf 12819243183) (lf 8191327264458147414166) (lf 109963242962996) (lf 12819243183))))) (node (node (node (node (lf 141838207991812) (lf 1450033) (lf 123709622509781) (lf 131953475846196)) (node (lf 112711552868493) (lf 855787295844221082) (lf 1044961022799544484) (lf 112711552868493)) (node (lf 17593863946248) (lf 12027664488512367419398) (lf 1728691) (lf 17593863946248)) (node (lf 56628540137479) (lf 1712209) (lf 3178845) (lf 56628540137479))) (node (node (lf 11074183301) (lf 132503030849705) (lf 14698569883) (lf 116561655005256)) (node (lf 1745010707) (lf 12953575607) (lf 132506789404873) (lf 1745010707)) (node (lf 14966841505) (lf 44535120453701) (lf 141303352131776) (lf 14966841505)) (node (lf 1035927981531652230) (lf 132505178595529) (lf 98965710602256) (lf 1035927981531652230))) (node (node (lf 11208417415) (lf 12550840499) (lf 15101321435) (lf 126458870415456)) (node (lf 1237015) (lf 9445602264933595480224) (lf 16175177957) (lf 1237015)) (node (lf 15101075617) (lf 8560262142083443769480) (lf 3211553) (lf 15101075617)) (node (lf 1044931881915941000) (lf 14430150867) (lf 123155503644696) (lf 1044931881915941000))) (node (node (lf 92918464454791) (lf 103366241058964) (lf 8302034753247350751392) (lf 92918464454791)) (node (lf 12282175639) (lf 112713432342661) (lf 7584194609) (lf 12282175639)) (node (lf 99517145063557) (lf 14027432133) (lf 3350935) (lf 99517145063557)) (node (lf 11879686285) (lf 972894631594852500) (lf 100066832859176) (lf 11879686285)))) (node (node (node (lf 9798992004) (lf 35737416605737) (lf 123709622509721) (lf 117659958689846)) (node (lf 13892722831) (lf 173726931255340) (lf 6912794663) (lf 13892722831)) (node (lf 972865490711134356) (lf 113812943986823) (lf 16577650871) (lf 972865490711134356)) (node (lf 100617059377319) (lf 53331750412305) (lf 3178861) (lf 100617059377319))) (node (node (lf 1543577607) (lf 106114751766697) (lf 191321466445908) (lf 126457259802696)) (node (lf 14161207443) (lf 1581121) (lf 132506789388457) (lf 14161207443)) (node (lf 999903581619536014) (lf 43985364631620) (lf 3227907) (lf 999903581619536014)) (node (lf 26940786663433) (lf 132505178595473) (lf 116557896908816) (lf 26940786663433))) (node (node (lf 1122313) (lf 12550824083) (lf 14967070935) (lf 131956831289446)) (node (lf 47830433718279) (lf 46734412161093) (lf 132507057627309) (lf 47830433718279)) (node (lf 1351717) (lf 1695949) (lf 3326245) (lf 1351717)) (node (lf 1532077) (lf 14430134419) (lf 1376296) (lf 1532077))) (node (node (lf 110512261111943) (lf 3691298838) (lf 9445746396616225063072) (lf 110512261111943)) (node (lf 118209782161559) (lf 125908377247941) (lf 132507057660081) (lf 118209782161559)) (node (lf 125906229502117) (lf 14832738501) (lf 3211591) (lf 125906229502117)) (node (lf 15906218149) (lf 712774) (lf 117659019165736) (lf 15906218149)))) (node (node (node (lf 4630814725) (lf 35737416572945) (lf 119311307448473) (lf 131953610063926)) (node (lf 927837190414786694) (lf 106115557138605) (lf 1108013067185963174) (lf 927837190414786694)) (node (lf 2310171) (lf 127008023109831) (lf 17181802684) (lf 2310171)) (node (lf 127005875314855) (lf 62128917192777) (lf 3244399) (lf 127005875314855))) (node (node (lf 4764917767) (lf 132503030833297) (lf 15101305051) (lf 125358553464916)) (node (lf 117110136283283) (lf 35738154827808) (lf 1049465172316979368) (lf 117110136283283)) (node (lf 53330676293657) (lf 114912455614661) (lf 3318163) (lf 53330676293657)) (node (lf 26391030841352) (lf 132506252353741) (lf 1245208) (lf 26391030841352))) (node (node (lf 22541666164741) (lf 434212) (lf 6510313552) (lf 22541666164741)) (node (lf 10256632912558071889926) (lf 55531042086981) (lf 925799) (lf 10256632912558071889926)) (node (lf 55528894308389) (lf 1679437) (lf 3162411) (lf 55528894308389)) (node (lf 3288703013) (lf 696388) (lf 1638472) (lf 3288703013))) (node (node (lf 92919001325701) (lf 1107989974220161174) (lf 7248584772) (lf 92919001325701)) (node (lf 12282159239) (lf 954875284611965060) (lf 1153054011597390000) (lf 12282159239)) (node (lf 1026919682631049348) (lf 663631) (lf 3162443) (lf 1026919682631049348)) (node (lf 401455) (lf 122610110882003) (lf 131952670539816) (lf 401455)))) (node (node (node (lf 13221568645) (lf 91882494582086001678942224) (lf 1008925627905540248) (lf 123158187999296)) (node (lf 7674638256168252850316) (lf 864795044787683500) (lf 1108012517094375590) (lf 7674638256168252850316)) (node (lf 119859250946194) (lf 963883583378350214) (lf 17248952545) (lf 119859250946194)) (node (lf 127005338427527) (lf 101553901283135817486237712) (lf 3219847) (lf 127005338427527))) (node (node (lf 11208302727) (lf 132504104607889) (lf 15101305037) (lf 125358687682646)) (node (lf 117110136283269) (lf 141300197744817) (lf 62129722662989) (lf 117110136283269)) (node (lf 12953329817) (lf 8560262142083443769540) (lf 3293463) (lf 12953329817)) (node (lf 1044931881915957412) (lf 132505178546321) (lf 105563317338136) (lf 1044931881915957412))) (node (node (lf 40133852274697) (lf 103366241173668) (lf 123710025212065) (lf 40133852274697)) (node (lf 10268893331) (lf 11953940561512800755716) (lf 843823) (lf 10268893331)) (node (lf 10773348923201055662084) (lf 6241755205) (lf 3326251) (lf 10773348923201055662084)) (node (lf 7315234853) (lf 119311307415701) (lf 1867876) (lf 7315234853))) (node (node (lf 110511187435657) (lf 12819341499) (lf 130307497681061) (lf 110511187435657)) (node (lf 1253401) (lf 47834058006599) (lf 2023635) (lf 1253401)) (node (lf 30239321546759) (lf 14966972615) (lf 3293515) (lf 30239321546759)) (node (lf 12819226791) (lf 9076798002144061571222) (lf 116560312827956) (lf 12819226791))))) (node (node (node (node (lf 1106053) (lf 35737416622121) (lf 119311441764553) (lf 105565330604086)) (node (lf 112161729912964) (lf 1548349) (lf 1062975421309026468) (lf 112161729912964)) (node (lf 2147688456) (lf 12027736546106405347334) (lf 135255098540210) (lf 2147688456)) (node (lf 10846928735012546469894) (lf 53331750412361) (lf 3277149) (lf 10846928735012546469894))) (node (node (lf 13221666949) (lf 106114751783057) (lf 999920078253867162) (lf 117661166649416)) (node (lf 10134659219) (lf 12953575599) (lf 132506789404841) (lf 10134659219)) (node (lf 855771900466610318) (lf 40136939708425) (lf 3162371) (lf 855771900466610318)) (node (lf 1384489) (lf 114912858284177) (lf 100065222246416) (lf 1384489))) (node (node (lf 13355901063) (lf 12148170899) (lf 123710025162959) (lf 131956428636256)) (node (lf 30238247673875) (lf 1153027620231053472) (lf 132507057823949) (lf 30238247673875)) (node (lf 106113677861009) (lf 8560262142083443753096) (lf 3178789) (lf 106113677861009)) (node (lf 385069) (lf 14698586323) (lf 125354526933016) (lf 385069))) (node (node (lf 110510650499207) (lf 1499191) (lf 9445746397716005191840) (lf 110510650499207)) (node (lf 14429659287) (lf 125908377215173) (lf 7583965233) (lf 14429659287)) (node (lf 125906229469349) (lf 14832771277) (lf 3227973) (lf 125906229469349)) (node (lf 15906250925) (lf 990909030104334484) (lf 105564391079976) (lf 15906250925)))) (node (node (node (lf 2483101701) (lf 62125695672361) (lf 119311441666201) (lf 123157516910646)) (node (lf 11745222791) (lf 106115557187765) (lf 6912786470) (lf 11745222791)) (node (lf 972861642219094152) (lf 127008023060679) (lf 17248788669) (lf 972861642219094152)) (node (lf 96218610196615) (lf 53331750395977) (lf 3195245) (lf 96218610196615))) (node (node (lf 2617319431) (lf 132503030833321) (lf 191321466445900) (lf 131954818023496)) (node (lf 14161240211) (lf 35738221944865) (lf 128108474212521) (lf 14161240211)) (node (lf 1318945) (lf 40136872591368) (lf 3252619) (lf 1318945)) (node (lf 26940786647049) (lf 123709085556937) (lf 117657408552976) (lf 26940786647049))) (node (node (lf 22541666164743) (lf 1482805) (lf 14967038159) (lf 22541666164743)) (node (lf 47832447000599) (lf 55531042054213) (lf 15906676941) (lf 47832447000599)) (node (lf 29140078370853) (lf 1794253) (lf 3211559) (lf 29140078370853)) (node (lf 1532079) (lf 1744981) (lf 1474612) (lf 1532079))) (node (node (lf 84122371432581) (lf 3691298838) (lf 15504023779) (lf 84122371432581)) (node (lf 12282159251) (lf 117111747289221) (lf 1153054011597586640) (lf 12282159251)) (node (lf 125906229436549) (lf 15906480325) (lf 3227975) (lf 125906229436549)) (node (lf 12684992653) (lf 712726) (lf 123156577386536) (lf 12684992653)))) (node (node (node (lf 9463472261) (lf 62126769446953) (lf 123709622395033) (lf 109964048269376)) (node (lf 6493974569610265067656) (lf 12953559221) (lf 1044962122311188646) (lf 6493974569610265067656)) (node (lf 12550627475) (lf 118211393151111) (lf 17181671612) (lf 12550627475)) (node (lf 127004935774343) (lf 53331750363153) (lf 3285391) (lf 127004935774343))) (node (node (lf 4765048839) (lf 106114751733905) (lf 14832853205) (lf 126458065109076)) (node (lf 99516071190661) (lf 4362469408) (lf 1080992019110232232) (lf 99516071190661)) (node (lf 53330676293649) (lf 110514274869385) (lf 3326211) (lf 53330676293649)) (node (lf 26391030824968) (lf 123709085556881) (lf 92369177608216) (lf 26391030824968))) (node (node (lf 40133852209157) (lf 4026966052) (lf 6510313504) (lf 40133852209157)) (node (lf 10256777027746147745798) (lf 46734412128261) (lf 925775) (lf 10256777027746147745798)) (node (lf 55528088969221) (lf 5436448837) (lf 3195179) (lf 55528088969221)) (node (lf 4094042157) (lf 6174711876) (lf 1736788) (lf 4094042157))) (node (node (lf 110511187370117) (lf 1107986125593821334) (lf 7248584740) (lf 110511187370117)) (node (lf 14429642887) (lf 1026932878649892996) (lf 1153054011328954544) (lf 14429642887)) (node (lf 1368103) (lf 647239) (lf 3195211) (lf 1368103)) (node (lf 385063) (lf 135804653084887) (lf 100067638165556) (lf 385063)))) (node (node (node (lf 10000375941) (lf 91882494649641645491191824) (lf 1008925627771322520) (lf 125357211287616)) (node (lf 7674638256168252850312) (lf 106115691405495) (lf 132506789404901) (lf 7674638256168252850312)) (node (lf 10805797015) (lf 1035941177416278150) (lf 17248952513) (lf 10805797015)) (node (lf 127005875298439) (lf 101553901350691461298487312) (lf 83572547584016) (lf 127005875298439))) (node (node (lf 13355786375) (lf 8855301943827497320616) (lf 14832804045) (lf 126458199326806)) (node (lf 810731505810817156) (lf 869299194305052832) (lf 1639371844329701420) (lf 810731505810817156)) (node (lf 15100813465) (lf 7969930299079227113608) (lf 3326231) (lf 15100813465)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 109961363914776) (lf 8560081976655523119240))) (node (node (lf 40134926016521) (lf 103366241173652) (lf 141302345474265) (lf 40134926016521)) (node (lf 100615582834835) (lf 11953940565911115702276) (lf 647215) (lf 100615582834835)) (node (lf 10773348927599370608644) (lf 7315497029) (lf 3211569) (lf 10773348927599370608644)) (node (lf 7315365933) (lf 121510330671253) (lf 1884262) (lf 7315365933))) (node (node (lf 110512261177481) (lf 12685107355) (lf 130307497435301) (lf 110512261177481)) (node (lf 18143619768329) (lf 56630687899719) (lf 2023603) (lf 18143619768329)) (node (lf 56628540153895) (lf 13893165199) (lf 3342667) (lf 56628540153895)) (node (lf 11745419407) (lf 9076770979996205891734) (lf 117659824472116) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfb2327c2ff07d9 0x13fc13c46518606 0x90c13a427184e2 0x194e0bc826884f3) (w 0x151c2ac815d0392 0x149c29685290a5e 0x140c24a4655800a 0x40232cc4ff0caf)) (q (w 0x9c17b465b819e 0x144c1f083e3098a 0x11141a9465d878e 0x38c006465f8896) (w 0x100206ec0dd0cc3 0xc2c1fdc3fb09fa 0xba41f24401888e 0x92408e4663817a))) (q (q (w 0x4fc08846658496 0xa8415381d08ccf 0x19ae09e81108cd3 0x19b62fd84150bf9) (w 0x1262337c0bb07c5 0x143413a4671861e 0x19d618783fe8ce7 0xf8233bc44907f9)) (q (w 0xc441fd467985c2 0x182420a860a8cf7 0x19fe0b081d08cfb 0x1a062e780bb0bad) (w 0x742341c4ff04bd 0x3c12a4685845a 0x1a2611c82c88d0f 0x182a345c3b908d9)))) (q (q (q (w 0x14f2346c5f70176 0x162c2be45358a6a 0x14f60e4834b0ab6 0x1a3e05a824704bd) (w 0x32348c2390581 0xa5c28b46938622 0x72429c855c8d2b 0x1a5e1e283e28abb)) (q (w 0xa9434cc19304e1 0x1a760c9804a8d37 0x1a7e1a183650689 0x74229fc5390a7d) (w 0x132428d46a183c2 0x1a9618883fe8d47 0x9d2353c18d04e1 0x5242fc46a9854a))) (q (q (w 0x11241fd46ab8c02 0x1abe05481268d5b 0x722358c43d08c5 0xdb41a9455b8ab6) (w 0x1ad628682768d67 0x1ade07480df0019 0x44235cc07d0215 0x86c15c46bb80fa)) (q (w 0x1afe17384848d7b 0x14b22cfc05f0b3d 0x142ac86c18b32 0xa4c14d81d08d87) (w 0x1436085788d8b 0x16642bc46c18696 0x14de29c85368d8f 0x97c15481e903a1))))) (q (q (q (q (w 0x14e6121827904c2 0x11e2364c24903a1 0xb3c30b46cb82aa 0x33c1f946cd8c3e) (w 0x1b4610282b88d9f 0xe6c22c46d389ee 0x14bc29680048dab 0x7f40fc82c08a5b)) (q (w 0x1b5e1c284f68a5f 0xcba36cc3cb0a0d 0x31408046db80c2 0x164c2ce852a8dbb) (w 0x182236fc4e1000a 0xada370c611059e 0x1842ea46e3840a 0x1b2413a46e58b9a))) (q (q (w 0x972373c19b0d93 0x6440e846e98486 0x1841ca83308dd7 0x1b0e36181c88ddb) (w 0x722377c39708b5 0x15e41a545598ab2 0x1bc614781d08af3 0x97a379c2cf0659)) (q (w 0xe6c2d546f583d2 0x134424146f7872a 0x1bee09a85d28df3 0x149e29485270009) (w 0xa12294c2a5057d 0xbcc24246fd8492 0x1c060aa81b28dff 0x1c0e1e4824b0a0d)))) (q (q (q (w 0x262382c2170bc1 0xdac1e0470780de 0x4a2384c09f012e 0xf141fe470b8152) (w 0xa0e14185068e1b 0x1bc2387c1ff0129 0x4bc15946f1852a 0x1c4e03081b48e23)) (q (w 0xfe238ac1e70a29 0x110c1fc4717888e 0xb3c1ea47198796 0x18402d85aa8e37) (w 0x1c7e36683d48e3b 0x734122817304b9 0x11c0248276839b 0x136c26e853c8e43))) (q (q (w 0x1c9623784948e47 0x1c9e21e83af08d9 0xb0c16482330cd1 0x1cae224846a8e53) (w 0x1cb61d4844708d5 0x432397c2fb0939 0xfa2398c1110032 0xe6419947338852)) (q (w 0xb1a39bc05f0e6b 0xa54378866903f2 0xb2411886688e73 0x22c101473b8586) (w 0x1bc439c8669044e 0x74239cc73b052a 0xb2414f82a30466 0x66c139473d8586)))))) (q (q (q (q (q (w 0x1d0617f848e8e7f 0x148428b843b0181 0x1d1614f81d08e87 0x9923a3c4050e19) (w 0x14523a4c0190036 0x7ec350474b898a 0x1d3601f84988d43 0x97c13282450d41)) (q (w 0x2ec1f2474f8592 0x1d4e281825c8ea3 0x1d423aac50304c1 0x14dc0024757878a) (w 0x1d6622183fa8a6f 0x11bc24f85090931 0x1d7602f83328eb7 0x9da3afc2290de1))) (q (q (w 0x5bc1304761833e 0x9e40fe82768ec7 0x142c13c41fd8486 0x1bd637a82608ecb) (w 0x1d9e10b82150b65 0x14e23b4c1f904e1 0xb9c0b9453983fa 0x16b410c86388ed7)) (q (w 0xee425283448edb 0xf402080968edf 0x51433482c68ee3 0x1dd621d83e28ee7) (w 0x1dde14c829103a1 0x1da61518769058d 0x188a3bcc2a504e1 0x1dba3bdc5a90432)))) (q (q (q (w 0x1b1c2b3476f8626 0x1b1e16e85678696 0x1df614a82330591 0x1d3e14b874f0585) (w 0x1dfe01081eb02e5 0x1002387c0410e1d 0x10243ab44018816 0x1a6e07a869a8eaf)) (q (w 0x1b9a38ac29b0e29 0x50439d46e78a16 0x1ce60a087388e77 0x12299c5330009) (w 0x14c4002452b8a56 0x14c62aa81c8800b 0xd2a0e4c5570391 0x15dc1a545558aea))) (q (q (w 0x15d62bd834a8aaf 0xd2a2bbc57d0695 0x166c298434b8afe 0x15562cd85548a63) (w 0x14aa2bdc59d0b1d 0x16740e4452b8b3a 0x155e2ce85568393 0x15422a4c5990a91)) (q (w 0x16642b745518b32 0x162cb80048adf 0x15022bac5970ae9 0x162c2b445418b16) (w 0x15c62c585708ad3 0x16222bec58b0b05 0x162c299457f8b16 0x15de2c585768a67))))) (q (q (q (q (w 0x150a2a6c5650a99 0x15942b145438aca 0x159637382708ac7 0x9522c1c34f0cb9) (w 0xba4006458982aa 0x10ec1f183e90792 0x1bd400d81728b17 0x142c24c458f84c2)) (q (w 0x7c428b4597832a 0x2e4006459989a6 0xd7c29e459b8166 0x167623b847903b2) (w 0x19762fd82ff0c05 0x982373c21b056d 0x1664289478182ca 0x1e0e1d484628b33))) (q (q (w 0x1e1633783c90019 0x1e1e1f0836f0b31 0x1e2610c805b036d 0x1d123c5c15504a1) (w 0xb2416182270462 0x1e3615182c68e8b 0x1e3e3a28777044e 0x143407d877104ed)) (q (w 0x7ec10080968ee3 0x1e4e012825c8f23 0x7440e6c1cd048a 0xb24161871503f6) (w 0xe5419941fb8e9e 0x1e5e0f684d28f2b 0x6060bd81810d85 0x6c20fdc29703f5)))) (q (q (q (w 0x1ba4139814d02ee 0x158414647998486 0x73412f428d8a62 0x89c0e841cd848a) (w 0x13405042278462 0x69c0a6877f036e 0x1dfe063852c8143 0x1e6e1c583930695)) (q (w 0x13c063853708b2 0x1e76083810100aa 0x1e7e002853b01b5 0x11da3d0c4290a2d) (w 0x1e62272c4e50352 0x164426147998a1a 0x3fc13545918aee 0x15402785368f47))) (q (q (w 0x12f426b834a8f4b 0x5e42ae47a789d2 0x1ea60db81b502a2 0x1ea23d5c0c704d5) (w 0x1e623d2c7ab0f4a 0x3e43544799854a 0x1b72354c50d0486 0x10a41e947a9825e)) (q (w 0x1ebe02681b68f5b 0x3dc3d8c0f10019 0x1e943cd87a68f67 0x1e642e8479b8bba) (w 0x1e6e2ec86fb0f36 0x1e961fe80f70019 0x73437482270141 0xe6c0d385a10ba2))))))) (q (q (q (q (q (q (w 0x2863cd879d070a 0x16162aa85850861 0x2840a087990b4d 0x1e6c3ce84590736) (w 0x1e6615b85d28143 0x1e623cec02905ed 0x1e72050c0a10f36 0x2842ec479986de)) (q (w 0x1e6e21f86788143 0x1bec14382b90ba5 0x9a2050c0a1052e 0xb3c19944e589ca) (w 0x5f413647a780c2 0x1bec35485d08f6b 0x1ee614b85d28f6f 0x17423bfc0cb0efd))) (q (q (w 0x1bec2ee852909ca 0x13960508205025e 0x41a3ddc4e708b1 0x1eec05047bd80c2) (w 0x1bec3dd44e589ca 0x28605084e5052e 0xada272c0f70cf5 0x101c1f1467b826a)) (q (w 0x1a9607b86a48f77 0x16023dfc44f07f5 0xe761ce85818aae 0x87c260857b0abd) (w 0x1f060ec835b0af7 0x13023e1c2cf07a1 0x1452260c5550b1a 0x1f1614b85e10a3e)))) (q (q (q (w 0x132c3e3c6690589 0xa5c3e285e10a3e 0x1f2637d812f0f8b 0x19a43e5c4cb0a29) (w 0x4bc10287c48f9b 0x76426047c58df6 0x1f460f982688f9f 0xfe23e2c0a10f89)) (q (w 0xd4a3e9c509061e 0x90c12f47d58616 0x1f6602d81068faf 0x1f6e1e2840707f9) (w 0x41a3eec1af020d 0x3cc00647df80aa 0x1f1422b47e181f6 0x1f8e01a848e8f8b))) (q (q (w 0x1f8a3f2c2970fad 0x1b1413147e38066 0x1fa614b86e88fcf 0x1fae1ae836108f5) (w 0x9ea0ecc1d90af5 0x11da2bdc50d01f2 0x11640fa87c10fba 0x1eee1e287ba8fdb)) (q (w 0x2843db87d90fd9 0x32c063852a8f6f 0x87c082855f0fdb 0x1fbe0ea81af02ae) (w 0x157c3f681af0205 0x87e0ea8157043e 0x87c3f581d908ed 0x11da0ecc7d10266))))) (q (q (q (q (w 0x1f643e887c10fde 0x2843db81d908b2 0x132c33441d98f8a 0x1ede1b087ce843f) (w 0x11da3e0c1350fb9 0x11643e083750f6e 0x76409a87c50142 0x1ede1b0847483b3)) (q (w 0xf9a3e0c30f0925 0xa1c15947c5878a 0x1fae03083308fbb 0x323f6c135020d) (w 0xe5c19947ef8052 0x7660ec85dc8fe3 0x1fce0ab8055036d 0x1fd61e284070ce9))) (q (q (w 0x320ecc1d9056d 0x147c28b47f7817a 0x174c3fcc2970bc2 0x7660ec84290142) (w 0x1bea3fdc3770d81 0x28421481d90ff2 0x1fe6272800c83b3 0x11ea0ecc1d908ad)) (q (w 0xd5c1e847fd829a 0x200637d81d88fff 0x17842d0823d0f91 0xc541c147c98266) (w 0xe0e227808d075a 0x2840ec87c91001 0x81c106855a8143 0x28605085d883b3)))) (q (q (q (w 0x7423e4c2a50581 0x50416248018552 0xc3c1a2423d847a 0xf941b682f69007) (w 0x2405a880587c6 0x74436287ca900f 0xf8c35983e49013 0x113422783528d67)) (q (w 0x8cc11481d09017 0x20361cb84588467 0x198a407c0f70fed 0xbe41a14811878a) (w 0x2d43fb48138d3e 0x19c1de83448fef 0xd1400e833c902b 0x206617c833c902f))) (q (q (w 0x97a40dc0b507c9 0xecc19f47938f26 0x32039c07305ca 0xaac39f42e5879a) (w 0x1fc602e87f08e7f 0x9a240ec36f05ed 0x61413641838306 0x156c2ac85330efe)) (q (w 0x20861ba8458903f 0x352411c43306a5 0x2032002c0050a76 0x34c0c4453b8266) (w 0x27c00b8086904b 0xe8c2354827813a 0x252415c44b1053 0x20b609581290402)))))) (q (q (q (q (q (w 0x79400f8371010d 0x321b8c099013e 0x2dc089482f80d6 0x14843a7483180ee) (w 0x20d628e85129067 0x144a41bc43b07d1 0x2c0414839898a 0x902041c1110186)) (q (w 0x20ee164851b03ce 0xa443bb82330f19 0x142c3b0473d8e7a 0x20f6167832e8ec3) (w 0x111c41fc03f063d 0x19da420c3fd07fe 0x1d3233bc40d01ce 0x12ec23a474d807a))) (q (q (w 0x211607683fc9087 0x1cf2423c0c507dd 0xe5422c473d8a3e 0x212e1cd845a9093) (w 0xffc1fe837d063d 0x213e0718110909b 0x44a428c0630276 0x1daa429c10d0076)) (q (w 0x1bd40b9476b85d2 0x215e097845690ab 0x14f242cc4d10a31 0x216e1f6837709b2) (w 0x115204ac0950259 0x11bc241485d872a 0x21861e283fe90bf 0x68a3b5c76b07d1)))) (q (q (q (w 0x5dc1384863808a 0x324066853690cb 0x21a61a583ef10cf 0xf82435c3c507c1) (w 0x1daa436c41105ce 0x21be130876b8822 0x1e3a438c43b0a35 0xee4235414b8296)) (q (w 0x9c1f1478f8816 0x91c3f7487387c2 0x4023f7c26504be 0x104c3374875826a) (w 0xee4205846290ef 0x14741df846890f3 0x21f60b3826490f7 0x5c243fc50907fd))) (q (q (w 0x4f4086488183da 0x19d628486749107 0xf92442c47f07cd 0x205c40c488785ce) (w 0xff41be83fe9033 0x222e09a84569113 0x42235cc13b0d71 0xf92446c13b00f6)) (q (w 0xada447c3e306da 0x11c1fe4215842a 0xc5c1fd489187f2 0x3dc201489381ee) (w 0x225e2628482912b 0x226626284c905ed 0x226e1e284070f35 0x9ba36ac1330da9))))) (q (q (q (q (w 0xc5c201489d82ee 0x227e33482be862f 0x139242bc42910ad 0xb9c1f444e58892) (w 0x4fc23648a18176 0x22961e488869147 0x109a453c46f0909 0x148434a48a98886)) (q (w 0x22b61b485129157 0x22be284830f0935 0x163a458c3cd0ce9 0xb9c19e48b38102) (w 0x22d618583a50956 0xcfa45bc14d0911 0x3ac1fd806b06f6 0x228620a88a09173))) (q (q (w 0x1a5e05d84090d2d 0xff2435c2e710d5 0x4dc37348bb8796 0xf2c22683fc8dcf) (w 0x22fe2808480917b 0x220624288810901 0x2cc45248c18a02 0x230e0358110914b)) (q (w 0x12ec27448c581d2 0x23261c28468918f 0xf82465c50d04f5 0x65413b48cd8876) (w 0x234605d8260919f 0x234e00e8027021d 0x1462386c50d0e19 0x90c13048d58852)))) (q (q (q (w 0x59c058826091af 0x236e040811091b3 0x62a459c8b3021d 0x45c14248dd8aa2) (w 0x237e0b388d6822f 0xbe2470c14508d1 0x205e19e881706de 0x238e05880b70019)) (q (w 0xfec1fe831b05c9 0x91412e42e58a12 0x88434248e582ce 0x239e28582728d0b) (w 0xbe601383df05f1 0x5c23fac5090fe9 0x7dc0c348e98052 0x11bc2cb4187891e))) (q (q (w 0x1c2e053870a91d7 0x22a621a83cb1151 0xaa4362885903a1 0xa0408e48ed8556) (w 0xe8c1d783528503 0x23be067826a875f 0x144c0f8827d03a1 0x39413848f18a2e)) (q (w 0x6ea47ac70f11e7 0x4a200bc021002e 0x10341fd48f78502 0x128c47548f981da) (w 0x19e621c867891d7 0x34c136803707e1 0x23ee1b98306806f 0x20423c0c0bd0f01)))))))) (q (q (q (q (q (q (q (w 0x142c39f4811880e 0x63415582708e7f 0x1c960cd872491fb 0x145247fc56f0b29) (w 0xb0a480c43d09a6 0x101c4434903827a 0xa1c28c4905878a 0x11bc3e049078976)) (q (w 0x24261b782f48f83 0x239244fc13d113d 0x1a4084490b851e 0x65c1898498921b) (w 0x1a2e20b868a921f 0x1062488c0e50211 0x244e08681090102 0x11b248ac43b0a2d))) (q (q (w 0xd64218491786f6 0xee4208846c8863 0x246e1b983ec9233 0x1162392c50b0e49) (w 0x1cbc1f9491d870a 0x9c413980c50a06 0x38445843f38a16 0x13241da84f89163)) (q (w 0x19d62078674923f 0x24861e284050ee9 0x139217cc36d05f1 0x101c43544e58816) (w 0x229620a88a490d7 0x22b2458c40f1161 0x101c45a48ad86ce 0x160e21b8582916b)))) (q (q (q (w 0x203a2c5c4110b15 0x14840a5480f814e 0x21be37a886e8297 0x125e24b84fb0935) (w 0x201a24dc24711b1 0xd643ff48078792 0x23660b087e88fff 0x16fa491c42b0695)) (q (w 0x9522cfc71d0b3e 0x8d427c471d82b6 0x11c428344f98996 0xeee1dd846c88e3) (w 0x249617f80c907e1 0x40a493c0690019 0xa6c28d4929819e 0x10f41a9492b8996))) (q (q (w 0x3241f7492d886a 0x2c00380c2925f 0x32418186c09263 0x57a499c3ef07da) (w 0x2c4086493583aa 0x33c136493781c2 0x2ec42a88d09273 0x24ee34282c690ab)) (q (w 0x9940b08221113d 0x42249ec0bb052e 0x24f40e8493f81c6 0x9940b0825f048a) (w 0x18ba49ec0bb052e 0x119a4a0c39b072e 0x10144664917922e 0x9a401980d69287))))) (q (q (q (q (w 0xfc1fd494584d6 0xc3c38c49478076 0x15cc18347198a12 0xb5e16b83d48ae7) (w 0xede1db83ab06a5 0x25262cc84d10a25 0xd6622c835908ad 0x252e29985530311)) (q (w 0x10c621885750b0d 0x1b7a3e0c4a10f81 0x193c1f683770602 0xe74108853c8603) (w 0x1252108c45906b2 0x1b7e23781950946 0x253631e81550bd9 0x7424a7c4cb09e5))) (q (q (w 0x7842794951831a 0x3cc1fe495383da 0x6f21fec3cd0a1a 0x4724aac1c30036) (w 0x42a057c0af084a 0x9d2212c0eb128e 0x255e28284fd01da 0xfea386c0ed0e19)) (q (w 0xb124acc2e5063e 0x9a20f3c1f103ce 0xbf41f6495b83ee 0x72c0e7829c92bb) (w 0x257e0ac8250839f 0x1b024b0c0b70ec5 0x142c46742cd859a 0x2e420a83e8919f)))) (q (q (q (w 0x142c36f496385d2 0x1d4628287508dbf 0x2ec429825f0fde 0x259603089288fdf) (w 0x15be2bc856f060d 0x1d0244ac31b1129 0x3b413b496782fe 0x25ae0bf826892d3)) (q (w 0x24e2425c1331095 0x218c13a417f82fe 0xbec24b486384e6 0x15ce29b85729273) (w 0x23a624188e90901 0x4424b6c0d107dd 0x2a4006496f81da 0x90c42a4971804e))) (q (q (w 0x250e1e2894290ab 0x25ce21d83c510e5 0x25d62a781db0391 0x9ca4afc28912bd) (w 0x77c23b49778486 0x39c084497983b6 0x25f6144855c92f7 0x1f41a2497f9246)) (q (w 0xb3c3654981881e 0x260e07682708d97 0x9724c2c0e707f5 0x1840db498789fe) (w 0x262e024831e9313 0x4fc073873105c9 0x1cce1658732931b 0x11924c7c043063d)))))) (q (q (q (q (q (w 0x6da4c8c449080a 0xe7a106c151041a 0x14ac2af45818b02 0x264e10e805700a2) (w 0xcca4cac0610205 0x5f4296499780c2 0x85c158417d8ab2 0x15d42c3842e9333)) (q (w 0x116a2c3c35d0aeb 0x7242a7499b8856 0x1d1e07c8746933b 0x1d1a4cec99d0311) (w 0xa1c12947478a1a 0x26862b0828a933f 0x6a412849a38a62 0x13a24d2c2b104d2))) (q (q (w 0x4dc10a41df83be 0x269e0218128842b 0x40a4d4c17704d1 0x6da4d5c04f019a) (w 0x1edc1e849ad802a 0x54439142d585aa 0x23ec1f641b18362 0xd641b9857887a3)) (q (w 0x334296845907da 0x148428b47b7826a 0x6dc0f9818a91f7 0x9406041f38366) (w 0x40a060c7e50fd2 0x1f942e849af809e 0x6d40e3818a9363 0x57e0f9893502be)))) (q (q (q (w 0xb120e3c2970a51 0x5bc00642c5840a 0x26ce246826e926b 0x15d24dac01504a9) (w 0x26e61ae89b786ee 0x26ee1ea83ed07a6 0x161e1ea858707a5 0x15e42a3855102bd)) (q (w 0xbf4360415f8aaa 0xddc2b7455585a2 0xd406885548af3 0x1484164455586ba) (w 0x23742ac46c1852e 0x14fc00180d491bb 0x57a06ac9230d8e 0xb4417e83270aaa))) (q (q (w 0x57e01a835d0c9e 0x26b206ac35d01a9 0x5442ce42fd8022 0x123426e87230362) (w 0xfb41bb80350ade 0x5461ae82cf07de 0x6c61f683770d8d 0x6cc1bb848d0add)) (q (w 0xd40d88011002a 0xfbc0a8815f07da 0xf4c1ea835d07da 0x57e0cf849882a3) (w 0x6c614f82a303a1 0xd4002455584ea 0x53c14482568b3b 0x26f61bb834a935b))))) (q (q (q (q (w 0x1594400c2ab1001 0x26de4db83ec937f 0xb0a4e0c43506a5 0x53c32a49c3854a) (w 0x271626884868cab 0x26da32ac1550ca9 0x22402549b786ba 0x194432786c68097)) (q (w 0x7d40fb81b48ca3 0x10ac2b7853d064e 0x54c0a7865106ee 0xf541f783ed006a) (w 0x9541e985890856 0xd4a0a8c9bb02a2 0x8242ac4327876a 0xd842614209841e))) (q (q (w 0x131425584888987 0xd261a4842e8ca3 0x1872217c7e70bf1 0x1802363c51d0a3e) (w 0x1f9e307861d0fd2 0x271e300851d0c09 0x2726307851d0c29 0x13a24e5c49f0901)) (q (w 0x11bc4e549cd842e 0x4f40a285c49397 0x219643281b2939f 0x24424e8c0f504e1) (w 0x16822c7c2430b1e 0x1732488c5d30282 0x1df43b949d382a2 0x324eac5230472)))) (q (q (q (w 0x242c48049d780ea 0x1a2438a86850a2e 0x1a12344c2970d82 0x240616482c3053e) (w 0xa443bb86850f19 0x23dc096478d9202 0x229a048c0e30122 0xa242ad48a78946)) (q (w 0x3be077800c9203 0xd4a4ecc1310b41 0x1c9c4e049db899e 0x4fc2ed49dd88ce) (w 0x278609d85a093bf 0x43a453c167114d 0x1a624f1c081082e 0x23ac310469981d2))) (q (q (w 0x279e0b386e893cb 0xd024f4c8ef0b69 0x4bc48949eb8962 0x7a60f4851a93db) (w 0x27be30088df0c85 0xfb24f8c6c50a2d 0x12c427b49f38cba 0x90c46749f58772)) (q (w 0x233c281859693ef 0xcfa467c4a90b2f 0x134c1b488170372 0x236434a85190a3e) (w 0xa5c2e889e70fd2 0x17542e982cb079e 0xf3c1f584510836 0x10a41ea83ed05f6))))))) (q (q (q (q (q (q (w 0x16d20dcc9d307a6 0x6e44ae82d110d2 0x173c1e983d506ba 0x51430741b993d2) (w 0x273c3f2841b8cb6 0x1484344465b825e 0x183a2e2c5c50d13 0x171447788330fca)) (q (w 0xa144a8465b8cb6 0x29c05486690ef2 0xf3c12188d90182 0x4bc4e7841b052e) (w 0x1a1405482848837 0x71c14b8165001a 0x1f9c34d82a50486 0x64c4e840a98c1e))) (q (q (w 0x23bc4e785c4838f 0x106c34480a8850b 0xa144e981b90cb6 0x2a62e981b913a6) (w 0xa1629081450f19 0x17e42dc88ef0bee 0x274c0dc80a90c02 0x12bc34281c48153)) (q (w 0x24fa0dcc1671216 0x8b4334441b80d2 0x1a62116c9030592 0x2a22e2c8d90362) (w 0xb643fd45f7827a 0x106406881b90bba 0x1a42e281110ba2 0x2dc01a83d5001a)))) (q (q (q (w 0x31448983ed0162 0x11441e983ef0856 0x1a242ed83eb079e 0x174c05489d30bee) (w 0x105c46240a98b9e 0xb3616882cc8373 0x153c2ab82d70a55 0xddc24681f70312)) (q (w 0xd40a880d104d2 0x1a9a16bc3ef07da 0xae20e3c1c701de 0x23ac2e341d583aa) (w 0x200447942d98b92 0x1f5c37a86c5031a 0x58440045c58486 0x3436286990dd2))) (q (q (w 0x39447e80b70162 0x18ac4f186428bef 0x42420d89d68cb7 0x1a264f7860e8837) (w 0x14051813f0835 0xd434480fd018a 0x11444f684588837 0xb4416783250836)) (q (w 0xfb41f583cf07aa 0x106e4e983ef018a 0x274c20d85f70ba1 0x237c4f186088837) (w 0x1b822fbc65b0d12 0x11cc2e2860f13c6 0xad22e2c0c50bee 0x1374391821112f2))))) (q (q (q (q (w 0x15bc1ae80d509aa 0x244c097845906e6 0xf541ae85c508a2 0x3141f583cf07a6) (w 0x2a41f783ed006a 0x35620d89d301fa 0x178428c84eb13d5 0x80426a86c511e2)) (q (w 0x233c34c869d0bbe 0x17542e8800d0102 0xf4c1ea84290596 0x106c06a80b1016e) (w 0xbec1f780c513a6 0x1edc00240d587da 0x443f685b48423 0x26ec2da80c90422))) (q (q (w 0xfb401a80d507aa 0x173c16b80a907de 0x35609e873c8153 0x26e2108c4a70b2d) (w 0xad61ea83ed08a2 0x13a216bc73d0bc1 0x1c7a0eec25703ba 0x57412a441b93ca)) (q (w 0x94c2a685978512 0x2a40a889b71246 0x5464ae82cf05a2 0x84409784590c89) (w 0x249c088454d8e7a 0x1409e80a30e62 0x54420d80c501fa 0xc8c16882ff0832)))) (q (q (q (w 0xad41ea83eb079e 0xfbc1f6803505f6 0x5461448252800b 0xd742bc835d0e46) (w 0x844316441b806a 0x233c2ef42118c5e 0x1cf2108c2110b8b 0xd041c28459025e)) (q (w 0x15d42f080810962 0x84418185d50ba6 0x31417d835d0596 0xbec2e285d48423) (w 0x1420d821109aa 0x2a41f780c507da 0x21a416c400587aa 0xfb44ae82fb05fe))) (q (q (w 0x8461ae82d1059e 0xb661f7841b07d9 0x1532181c51f0581 0x15bc310864d06e6) (w 0x26d4499441b85f6 0x314467841b0b6a 0xfb417d85d5006a 0xad410882d907de)) (q (w 0x2a41ea835d000a 0xad426a8578856b 0xfbc1f6803506ba 0x17441ea80050422) (w 0x1ddc41d400587a6 0x1600289d28423 0xad612981db02b9 0xd7412a80150ff5)))))) (q (q (q (q (q (w 0xfb41f780d107aa 0xf4c00280a9006e 0x2a609f810c800b 0x1b1412f40d181ca) (w 0x106e0b186f885b3 0x11a22a6c1370ddd 0x147441c457586d2 0x1d4c37c81d08af3)) (q (w 0x7140fc86c511ca 0x1d449345c58382 0x121448484828bef 0x144c1b488a28c5b) (w 0x59c2e2465b8b32 0x120c01389088b8b 0x91433f4689890a 0x269a33fc25f04ca))) (q (q (w 0x17dc2e24699808e 0x122224dc49b095a 0x1102263c4c705c6 0x14408145f78842) (w 0x1b8627d84848d3b 0x692377c7210019 0xf4422a471f83f2 0x1c86155827a87a3)) (q (w 0x9da3bcc3b508d9 0x165c12940df81be 0xc7618e849c8b2f 0xa6414886691275) (w 0x9ea116c13d045a 0x195e28588010cae 0x6223dbc1db1345 0x54c32a47e792ea)))) (q (q (q (w 0x1fb61cb875c8cab 0xa5c0fd84610a2d 0xb0c38a866888c3 0x4cc3ec46c18d82) (w 0x6dc2a882088fb3 0xa4411341f383e6 0xa940a08745058e 0x9cc29788628e8b)) (q (w 0x205e0cd86568ff7 0xb02419c1eb0139 0x270a10fc515043e 0x1ac084483b827a) (w 0xbac0b7848490c7 0x231634281c29147 0x1da2467c51f0bc1 0x199246cc13d01ca))) (q (q (w 0x23960968127088a 0x952475c4c906a5 0x67c00642b5856a 0x13c60fc84f091e7) (w 0x217a47ec1771271 0x112c231485f893e 0x242607281109207 0x244e02d8131020d)) (q (w 0x412493c5331201 0x1c9c32f404f809e 0x197e415892d08ce 0xa72499c3690b31) (w 0x24cc289493b84fa 0x1c860cd87209267 0x7a626881e90df1 0x121237cc20b1201))))) (q (q (q (q (w 0x1dc175810b004a 0x1c86285872085d7 0x126249fc0530369 0x23c18e44998632) (w 0x102c38c408f8126 0x1c661218780863b 0x1c323e0c5090f81 0x90c4b0470d8812)) (q (w 0x2586202897292a3 0x247a263c4ab098d 0x11244c6491f8a3a 0x246005809092e7) (w 0x253a047c1ff011d 0x1484230494f846a 0x25ce206897288c3 0x2752048c3510121))) (q (q (w 0xeb44a74975828a 0x111421a8462929f 0x4c402e810692f3 0x196e21a865a931b) (w 0xcfa47fc8ff09c1 0x145217cc11305f2 0x269e16181b109a2 0x17824dbc1350b69)) (q (w 0xa4c0e649b9872a 0x270e037810a9377 0x15724e7c14903f5 0x19fa109c2130416) (w 0x23f4134455d8d8a 0x25e41a9467f87da 0xcd41b282f491fb 0xd96189800c85eb)))) (q (q (q (w 0xfb24bcc11b084d 0x16741f749d19272 0x9aa2cec67f07da 0x32408049d3818a) (w 0x1be637c82b693ab 0x20da456c8ad06a5 0x1afc2088881004a 0x220623784a105ce)) (q (w 0x275e21b843f06a5 0x3d4033c0670095 0x16824f1c19f0626 0x941f447458e8a) (w 0x145a4f2c2f30dfe 0x10a444549e9850e 0xae40d7825693d7 0x27ac15cc9e9035f))) (q (q (w 0x13e44df49eb820e 0x4042d280c5077a 0x27ac30284a50fb2 0x13e63de89eb0bf6) (w 0x174427c82170cf5 0x145c0f8851289f3 0x3144df888b0852 0x13e627c85e50202)) (q (w 0x26fc23784a103d1 0x40406285890c3e 0x7a63de85f90c2e 0xa942b282990a2d) (w 0xfb22b2c101018a 0xe2e22c838b0ae6 0x115c214856503d1 0x205c3bb456589f2))))))))) (q (q (q (q (q (q (q (q (w 0x15ce25285170532 0x205e02b838710d1 0xe2c00789e904ad 0x205c2f485730bea) (w 0x116401680c50852 0x41c080845706b2 0x15942f185e713aa 0x13e62e884f90916)) (q (w 0x174409987450df5 0x222c2e944f989f2 0x16242ee45658852 0x94c15985f88ae7) (w 0x14942658519050e 0x13e42288565137e 0x17822b2c101018a 0x40402a80c90716))) (q (q (w 0x122c3de89ab020e 0x1a1c1c547458a3e 0x21240838101005a 0x1d142f185f513aa) (w 0x13e424585650a3e 0xd7416f402d8ba2 0x13a21c5c85d0f2a 0xf4422984c30412)) (q (w 0x149c296856d0b1a 0xc4c03342098a56 0x15ac1c54067833e 0x54c0aa88670412) (w 0x32407f81f3029e 0x17842e783ef000a 0x122c37d851f1356 0xb62e6802d09f2)))) (q (q (q (w 0x16d2104c19b03a1 0x81c15b402d805a 0x14cc0d78901040f 0x176a1e8c6190717) (w 0xae40f444c38876 0x1402a83d10986 0x173408380cd0192 0xae61c586c683d3)) (q (w 0x6bc2f085330df1 0xe2e2c4861e835f 0x14940d786171102 0x15400283d10572) (w 0x41c06680c90f7a 0x1be415941af83d2 0x220423c85f08573 0x15c008800f0bd2))) (q (q (w 0x14742fa82b90a66 0x6bc2f585e70bde 0xb4002810703d2 0x271a007c0cd0192) (w 0x50c32f82b7042e 0x1044083805b0b4a 0x17e430087bd0bf6 0x1400785fd0bc6)) (q (w 0x3e08085d1005a 0x176c0d7c99f1229 0x21642ee41e98bae 0x178410b81b702aa) (w 0x10ec28e899f137e 0x216430f43d18bb6 0x7cc4cf843b02aa 0x187436389bf0c46))))) (q (q (q (q (w 0xb40f485d707a2 0x3fc002848b1356 0x3e2e780c5001e 0xeea0f4c0050bad) (w 0x3c1f741f38822 0x4b2007c5d10b9a 0x128435f43bb811a 0xdec04f43d188de)) (q (w 0x121a261c08d025a 0x176a27cc4cf05da 0x14840d7402d805a 0x23c208865e8acb) (w 0x1ddc390850311ca 0xfac06282a50a2e 0x23e290843b0a16 0x16c2fd81f30b49))) (q (q (w 0x1594047810300c2 0x5142e685210876 0x174400781e9005a 0x222c2ed400f8b6a) (w 0x4d42ed402d8852 0x7ce09a82b2811f 0x1bfa2f8c19513a1 0x3a2fac46f02d2)) (q (w 0x10ec2eb46018be2 0x14b426c85588cbf 0x334064895f0e3a 0x1d1609a88488df3) (w 0x205e31986390c4a 0x142c13d872111e1 0x14143c385129103 0xb601685251102)))) (q (q (q (w 0xb4062808f0201 0xfac20e8817032a 0x2404129402d800a 0xabc48384e8811f) (w 0x40c1f882530652 0x17742ea86f90202 0x128c25484a70bc2 0x173c00780050cbe)) (q (w 0x128c25484a7005a 0xb62e98601001e 0xb40ca82a507e5 0x132441a400f801e) (w 0x24041c88576805b 0x146425d84d909d2 0x17421f8c287055e 0x12a007c5b5001e))) (q (q (w 0x24e436743f380ca 0x3a20ec0cf113a 0x75412b400f91de 0x3c2da41d58512) (w 0x158426c8530801f 0x209413442578516 0xde41a9456184d6 0x18060a1887a86f3)) (q (w 0x17c232fc2ed06a5 0x33402745f1894e 0xa441198772809f 0xa1c36940cd8532) (w 0x15642a885608da7 0x1be639783ec8ac3 0xd4c383838108c9 0xfa41778023076e)))))) (q (q (q (q (q (w 0x8e20983e3078e 0x86e10b821b0b45 0x1a021c0c7770a2d 0xada383c00f000a) (w 0x175412984d707e2 0x199c034806b0436 0x2e42f0800d10a2 0x2a4209843b0166)) (q (w 0x174a054c00f0826 0x10ec129828711f6 0x104c08640a98152 0x2a4383421b827e) (w 0x1982054c00f0436 0x44a10dc0b30172 0x20dc09f800d003a 0x104c10d87750792))) (q (q (w 0x11424e401d801e 0x13f4280801d008e 0x3c209821b0eea 0x25b432a401d8152) (w 0x34c3da404584aa 0x176a022c045008f 0x160c193401d803a 0x10ec345846d122e)) (q (w 0x4fc054c51d0826 0x76007801d0437 0xbdc46643278bb6 0x1419385d687e3) (w 0x12ac45f8886864f 0xf82345c4c505ce 0x87a383c437078e 0x5ca10fc2970472)))) (q (q (q (w 0x1d3a397c7150e96 0x1e4c397474f8176 0x87c3f482430f92 0x524054421f852e) (w 0x197436b87ea8e5f 0x178e2fd85e3096a 0x33621d80cd0a2d 0x13d6148823309e9)) (q (w 0x90c3f4879302e5 0x2ec12f4173852e 0x1b5e21d86948cbb 0x215441b802911a1) (w 0x1e1e05d84130486 0x1324437879d04c1 0x1dd428988370a0a 0xb4c23c479d8876))) (q (q (w 0x6bc2e747b582ae 0x160c4758512835f 0x16522c1c43b0826 0x1e0417b45958aa2) (w 0x21dc05d88370a0a 0xfc23c0c43b0826 0x1e6a1f8c43b10e6 0x196c456479b882a)) (q (w 0x10ec209814908da 0x104c0a4891688db 0x67418c849c8cb7 0xc6605380be833b) (w 0x11b621d865b08d9 0x144a32dc3a91205 0x1cf23e4c43b13b6 0x8a43bb48178292))))) (q (q (q (q (w 0x20d62c485cc904b 0x215c0fd48518bba 0x21442e785d30d2a 0x115c09781fa8d2b) (w 0x1a5634a85da90af 0x9a40fb87b50601 0x175427185cd12da 0x2ec09d858e8603)) (q (w 0x1ed43de85b48f6b 0x11641cb85d10b42 0x174405d858e90df 0x21bc09781350b6a) (w 0x1a5418085cf0b9a 0x832180c5d510a2 0x164c29581c900b2 0x9a44ae81f709c2))) (q (q (w 0x259c135896d01a6 0x177418085da8a57 0x42c1e4882e8603 0x163e20a896307c6) (w 0xc1a2c9c96310a9 0x12340fb837711fe 0xfbc069826907da 0xd6448d8430860f)) (q (w 0x14428c45908ae 0x17442c985b490ab 0x1ed42da45938b9e 0x4dc2d085cf0ba2) (w 0xc1c41a8855026a 0x1a54180832309c6 0x1952180c5db0bba 0x11e4b68251008e)))) (q (q (q (w 0x94626284f50e95 0x13d604e81ef104d 0x174a13fc27f024d 0x10a422a838504a2) (w 0x9fa128c3011072 0x174414e893b01ca 0xa1c27a8047046a 0x1684046874b049e)) (q (w 0x4dc2e689d70b6a 0x115422b8385025e 0x10fc21482ad1116 0x8ac27a42359072) (w 0x16843628093075a 0x4bc09b85cf13ae 0x1d2c21f842908ae 0xc041288839046a))) (q (q (w 0x15cc2e740938bb6 0x145c115c7b90b9a 0x79e0f384d2846b 0x5541ab885b0c09) (w 0x216a128c47708ea 0x74c128864b0726 0x94628a84bb09a6 0x177c13fc4d50bc1)) (q (w 0x11521d6c00f0603 0x4cc2d0425184a2 0x215c12844d38b6a 0x173411a8429087e) (w 0x8ae2e980930456 0x8d62e689990bc1 0x946049822b050e 0x42a27ac7a108ad))))))) (q (q (q (q (q (q (w 0x1f41b88605908e 0x16d40468385082a 0x275c42e84550baa 0x192e28b84290b42) (w 0x4bc09a81370bc2 0x24c115825109ea 0x94604985e08457 0x174232ac7b90b9d)) (q (w 0xa5c1d6877711b2 0x173432a8287008e 0x1d42023c5d30126 0xf8234ac65d082a) (w 0x13d23a8c2e7082a 0x67c47344f5808e 0x13a433482c4904f 0x10a428d84bb09a2))) (q (q (w 0xfb2162c39510ba 0x1f419f883585f6 0xe141cd85a300fb 0x105428b842908aa) (w 0x4bc16285e905ce 0x1e863d0885c858b 0xe141cd807d0b4d 0xb9c28b842908aa)) (q (w 0x20ec002867d0c12 0x11616280450f42 0x19b42d282e700f9 0x4bc002874f0bf6) (w 0x10a422a839b070a 0x11602287a10a2e 0x134a03ec19d06a5 0x24c2f080450e76)))) (q (q (q (w 0x11627a80470456 0x174a023c6fb0b79 0x26642e64045808a 0x8ae0228251050e) (w 0x192a162c217056d 0x1b9c162812f026a 0x11411582510b9a 0x8c429440458bb6)) (q (w 0x147c2e9422b82e6 0x163a118c451008a 0x1e641f34251908e 0x175442e84290a32) (w 0x99409e87ef082a 0x173c340865d0a0a 0x142f085890caa 0x177411885cd0ba6))) (q (q (w 0x15602a886687cf 0xde4b680370a6d 0xdc000856f07d9 0x8aa01bc34b09aa) (w 0x135c01b422b852e 0x1fcc3e7847a806f 0xe7443482d302ae 0x161422b84550266)) (q (w 0x11ee48d845882af 0x1742269c2310bc1 0xeb401b85a10456 0x115c425885d025e) (w 0x134c2da80050b0a 0x134c26b823107ce 0x8ae1ae8474806f 0xdc1c984bd08aa))))) (q (q (q (q (w 0xde2ee85d309a6 0x173c2d087b50ba1 0x4dc1ce852b0b12 0x142c2845708aa) (w 0x8c627185cd006e 0x8aa1c9c5930ba9 0xd5c23a422b86c2 0x8c4115845506b6)) (q (w 0xc1c2c483928457 0x173422a842912ba 0xdd411584e301fa 0x9442ea422b8456) (w 0x11411585248463 0x8ae01b82ad08a2 0x173400281570b69 0x26dc23d84e30456))) (q (q (w 0xd620abc22b006e 0x8ac01b8157136e 0x11401b82ad0a4a 0x1ef201bc5dd08a2) (w 0x26e422c4157826a 0x94625085de8457 0x121c244846f096d 0x6dc16584bb029a)) (q (w 0x86402f875d09d2 0x7242a2435b8646 0x13a426c820f0272 0x115426b858506c2) (w 0xd6c00280fd072a 0x215401b88cf072a 0x1144022851f0b9a 0x233c02241398ba6)))) (q (q (q (w 0xd742c2420f88a2 0x115426b85b5132e 0x83c2e68395000a 0x215409c80470272) (w 0x168406286ba8273 0x23021bac41507de 0x258c3a888a104a2 0xe6c22a842909aa)) (q (w 0x4bc2ea82e706ea 0xdc09c885509a6 0x1fdc12c882684a3 0x10744d886690ba2) (w 0xf44250800f02da 0x83c2da84d50bbe 0x94401b81390baa 0x11e42a8251008e))) (q (q (w 0x10c209cc14d10bd 0x115c1ac8005070e 0x138c292420f88b2 0x9664ae858484a3) (w 0xbcc05188f313a1 0x19fc240859d0ba2 0xbfc2ef849f08de 0xd74196833300b2)) (q (w 0x4d4002845504b2 0x13142e6804710aa 0x4e40db4059806e 0xfb417f83290bbe) (w 0xe1c1c7857703b2 0x13142e6804700b2 0xd4a02cc5d5006e 0x5c42d0879b129e)))))) (q (q (q (q (q (w 0x120405d80b90a02 0x12ac328868b0e0e 0x131402c82e7082a 0x11c42a8137006e) (w 0x114402282510bc2 0x4d42da8047055a 0x8b201bc04710aa 0x95a022c0370a3e)) (q (w 0x177412a825302b2 0x173c02282ad0bc2 0x1922023c037127a 0x1dda02cc6110be2) (w 0x7dc2b041398402 0x80612982690512 0x25740c4859509c1 0x9a406981f70c9e))) (q (q (w 0x138c01b81a704d6 0x1882069c4e3060e 0x62630385f10c9e 0xc944af84c108e9) (w 0x25742c2845507da 0x8b6271864f00b2 0xcb417f847500b1 0xe3c22a836106ba)) (q (w 0x223202cc189045a 0x10c2116c5a70d1a 0x94622c845706b2 0x223411685f10b61) (w 0x4dc340864f108e 0x1402c818910a2 0x1660698047006e 0x3942ea841511b5)))) (q (q (q (w 0x215409781898ba2 0x16601b80d300b2 0x11c2e940d38456 0x224371809e845b) (w 0x8c4059800d0b42 0x27842ea808112c6 0x16401b85e10736 0x115c2148459070a)) (q (w 0x223202cc22d01a6 0x69c10040d381ca 0x5c0434231806e 0x1ec04b809f06d6) (w 0x72c04582230322 0x173c2ae85a10bbe 0x4bc1f682ff0462 0x1641168137006e))) (q (q (w 0x14cc0c1808e802f 0x1774015871d0462 0x2e40598681001a 0x144b6822d002e) (w 0x174406985a0802f 0x88e01b813701a7 0x64c074883507e5 0x2cc00685d10b42)) (q (w 0x174c09b82230172 0x1640238037002e 0x10540408604802f 0x23a111c0370baa) (w 0x1c74299826903ee 0x1a0400685dd0056 0x174c11180b90166 0x4bc023800512da))))) (q (q (q (q (w 0x5c0c4801700b2 0x5e01b8059025e 0x802015c0450ba5 0x19fc4f940458c9e) (w 0x12b424d802b008a 0xc8c00b8037034e 0x9540ed82568057 0x11601585e104a6)) (q (w 0x1a0432a887d0b9d 0xdc00b8005008a 0x12ec292851a808b 0x10a414382af09d2) (w 0x17841ca845504a6 0x114156802b08a2 0x128c2e2402b841e 0x16842e785df00f6))) (q (q (w 0x4dc01583ed05fe 0x5c01b820f008a 0x193c36f85de8057 0xdc01580170ba2) (w 0x20425783468057 0x1754022c2e7082a 0xdc22c8047870a 0x258c330866a80b3)) (q (w 0x175420a88a50102 0x10a402384548313 0x1c1c1d38352808f 0xb9c20a80450766) (w 0x174c09b85d50b42 0xdc02c80470312 0x16d400bc02b002e 0x1162e888ef0057)))) (q (q (q (w 0x4d42e9812f05ad 0x1354022802b10aa 0x5e00b800f0bbe 0x1f5c37d869b0fed) (w 0x4d402280170f72 0x5e01b802b10aa 0xd0a015c70706a5 0x20445282e706ca)) (q (w 0x3a01bc5f5082a 0xde1e8803702ce 0x1cbc355838b0bcd 0x16242dc40458152) (w 0x114023c5b70b8e 0x86c36b85bc808b 0x5c3638093008a 0x1b1c066809280b3))) (q (q (w 0x16242fc40cd802e 0x3342f381898c3e 0x181c0bf8620819b 0x16406686d70bce) (w 0x33600b86c70126 0x8062f485890c55 0x19142f7896b0c1d 0x4bc369420f802e)) (q (w 0x160c05483a9122a 0x259c2e440a98a3a 0x88e2df85b70b76 0x17942f482ff0d9d) (w 0x25ac2ef422d8be6 0x8b412bc5d10463 0x33410780a90446 0x5fc09f85bc8153)))))))) (q (q (q (q (q (q (q (w 0x5142f386070c42 0x1b1c049843b1232 0x13da049c0a9002e 0xa1c36883b90a3a) (w 0x147448c812f0a2e 0x2a4049820f0876 0x4bc3ee85168127 0x12d4066843b1232)) (q (w 0x15e4107851d0126 0x15e2049c20f0876 0xbfc36d40a98876 0x5fe00b85da819b) (w 0x112107c0a30019 0x11621d80170af2 0xa442b982330bc5 0x10ec0c485170a3a))) (q (q (w 0x5fc02285cd0a3a 0x5fc28e843b1072 0x1e7423f8512808b 0x2ec20988d1106e) (w 0x626121851d0876 0x147449581730ba5 0x5fc04980450876 0x1160bf843b0af2)) (q (w 0xac20b9c64f0401 0x5cc2f18201840a 0x11410d80470a3a 0x1922023c28702fe) (w 0x145a0b9c6030b12 0x10ec2e68173008e 0x10ec2bc817f0a3a 0x6242da404782fe)))) (q (q (q (w 0x11e0bf8093008e 0x1d0410682d30301 0x18449280cd0bba 0x173402385df0baa) (w 0x5fc21d8579008a 0xb621d802c808b 0xee4016865b11f9 0x1474022802d8822)) (q (w 0x172a022c17f0876 0x1354311404789aa 0x33621d88aa8127 0x172c0b9c52108d9) (w 0x11413f41818c46 0xd1c01f833c808b 0x83629085d28313 0x6ba022c0450bbd))) (q (q (w 0x5c36381af92ea 0x2462111c21b0b7a 0x88c022422d828a 0x5cc2e9422382fe) (w 0x88c023822302fe 0x5fc0d7804482e7 0x6be2e980170d8e 0x23bc14284d50c29)) (q (w 0x6bc0b9804502fe 0x86c13f41738ba6 0xb42df41af82fe 0x11c21d851d0c9e) (w 0x1b3a016c17f035e 0x1b0a023c0cf1366 0x13744af87e30192 0x27c2067c71d07de))))) (q (q (q (q (w 0x6be3048719038e 0x6ba0e3c64f0bf5 0x24ac32786091002 0x33c21d851d038e) (w 0xb40b9817f008e 0x8144fa402d808a 0xb448c812f056e 0x1140bf851d0876)) (q (w 0xb613f85dd02e6 0xb40bf80a904fd 0x1bf2022c5df005b 0x1ff41314047853e) (w 0xfa425d85050596 0x2a605d85190cde 0x5fc02280170039 0x13f4254890e802f))) (q (q (w 0x1d34085401d8a02 0x4fc011878501ba 0x60425c87370b52 0x3f4022861700b2) (w 0x20dc165850109fa 0x22ac2f384130176 0x5fc00b843b10ee 0xb8403e858a8047)) (q (w 0x187c05486c50046 0x104c05d8837008a 0x22ac1e3850109fa 0x5fc00b843b10ee) (w 0x16610d817e8047 0x16425c867f0089 0x2a414382b0819f 0x18542f28611042e)))) (q (q (q (w 0x10ec3c38059019e 0x8c0bf8413002e 0x14643cb82628047 0x162c03e86c480b3) (w 0xb8410d805980b2 0x141428083c70046 0x2ec43b883709fa 0x5c21d80450826)) (q (w 0x1f62da802382fe 0x2a62da86e51251 0x90c39f40cf8046 0x147406785d113e2) (w 0x5fc00b843b008a 0x5c06685d2819f 0x25942ea40cd82fe 0x154c0fb818a82e7))) (q (q (w 0x85c3f987130a66 0x40c06485dd0bc2 0x5cc2ea89ab00c2 0x33c06685b50b9a) (w 0x32601180450916 0x14041e382e100b1 0x1dd441b84fd0a0a 0x1e7202cc4110876)) (q (w 0x1fda067c51d0822 0x33c083804d0ede 0x147448c812f00fa 0x104400b843b008a) (w 0x168203ec17f0192 0x3143fb85d100ce 0x19e083810100b6 0x1fdc2e889e30b41)))))) (q (q (q (q (q (w 0x23bc2e680670262 0x11403e85b500b2 0x5fc0648023002e 0x3d44fb4023819a) (w 0xc4c0cb849680b3 0x19e05a80bd001a 0x214c03ec2870e21 0x1414177800d04be)) (q (w 0x21dc3c08807106e 0x3342da843b0826 0x3260bf80170046 0x5c06480bb0b69) (w 0x25da066c8ef0193 0x1bac2e888010a16 0x1742067c29b0526 0x11406680cf0fae))) (q (q (w 0x1742066c023002e 0x33447787f700b2 0x8c00b80450192 0x1dd400e858a80b3) (w 0x16425480670822 0x5fc02280170046 0x14144428518803b 0xa5c32e82650047)) (q (w 0x146423f826280b3 0x10bc23f851880cf 0x341a9819d0d8a 0xf241e382ed05e6) (w 0x16441b84fd0a0a 0x11bc20980bb10ee 0x97a02cc24f0876 0x16f2011c2650046)))) (q (q (q (w 0x10ec45585e712ca 0x740bf801700b2 0x211c3904059808a 0xa5c36286070486) (w 0x164022843b0a2e 0x5fc106817f002e 0x164455861680b3 0x1660bf843b002e)) (q (w 0x19c006819d0d89 0xf241e382f30cbe 0x21dc41b84fd0a0a 0x10ec23784130176) (w 0x15e411a805880cf 0x5fc21d801d050e 0x5fc00b843b0046 0x19c0544023803a))) (q (q (w 0x5fc00b8045003a 0x3d4476827a80b3 0x342858243033e 0x16405e80b50b76) (w 0x11400b80670046 0x19e0bf801d0876 0x67c285824304ed 0x40c06287f70ba2)) (q (w 0x16403385cd00c2 0x175402280170046 0x197c0cb84988047 0x13f41e483c7001a) (w 0x17d42378775106e 0x16620980bb0946 0x19e12286eb0cb1 0x1744251841d0b69))))) (q (q (q (q (w 0x5fc02c88df0153 0x11400e8023002e 0x2a428585068193 0x11bc251841b00ce) (w 0x16445380c907b2 0x740bf8023002e 0xc4c19e4023808a 0x1c1c05a800d075e)) (q (w 0x5fc21d84110ed6 0xdc268801702de 0xf4417384a10902 0x11400e846f0046) (w 0x760a188c8802f 0x1682011c1371019 0x262c1384037826e 0xf1420283f8808b))) (q (q (w 0x19e1e6884080b3 0x5f2054c3b112a5 0x1240d040c982f2 0x1dca066c4950926) (w 0x33e3be87290ebe 0x140b9c0170bad 0x5fe35e864082fb 0xce445d89350dc1)) (q (w 0x60627283fb066a 0x60430d817f0b5d 0x4bc0be83b91266 0x46414384630286) (w 0x51408d829d023e 0x145c28981f108ce 0x80c0e84119886a 0x22ec1fd85091316)))) (q (q (q (w 0xf0c27685d906a2 0x47c09181210232 0x5f41a783510236 0x7c423184670286) (w 0x46621a85130a2e 0x5f408c88a90bb1 0x186400b861a8233 0x4860b985d8823f)) (q (w 0x46409084050bad 0x46420685d88247 0x17620bfc123000a 0x62e0918181800a) (w 0x6760a282a503cd 0xe6423481430b51 0x1b34311832d070a 0x676265819d0c2e))) (q (q (w 0xa1c14c82530bf1 0xcb20cec19d0a36 0x7612985a5003a 0x263400e82cf0bb9) (w 0x7412985b8803b 0x14f200ec2fb0baa 0x136437983890ffe 0x132c2ea85e10bba)) (q (w 0x67400e82870a36 0x4642058435069e 0xf2c07c840305f6 0x74c0bf81230a1a) (w 0x7441c8948803b 0x10d41a789f103a2 0x760c588a90236 0x176208dc2ab04e9))))))) (q (q (q (q (q (q (w 0x7f40bfc00501f2 0x1da20c5c123003a 0x145c0c581cf028a 0x10d4091801d02fe) (w 0x7428685d8803b 0x146a00ec123000a 0x720bfc4cb0532 0x17fa00ec5210886)) (q (w 0x48a0c5c5fd000a 0x742ec4123888a 0x740028122803b 0x1e340fd401d8a42) (w 0x5b40d882c2833b 0x1d0a0d0c7e9052e 0x9042978271014e 0x5b40d882c10e96))) (q (q (w 0x1fa401282970a42 0x302012c14b0fca 0x10ec22e863107fa 0x940ce88ab08c2) (w 0x1c02012c1730a42 0x17ac31a85fd00b6 0x2072060c5c10b5a 0x3044a188710fea)) (q (w 0x72c14c81770346 0x1434079855504ee 0x2c00480250a42 0x52c0b985d90496) (w 0xaec3e581b08183 0x18e40bb873d04e2 0x55407c87890366 0x17ac31a85fd00b6)))) (q (q (q (w 0x148431885c10b5a 0x16e0a5802502e6 0x10144b080bf0ee9 0x30402d85d9078a) (w 0x1e92012c02502e6 0x25843e4844707fa 0x176428683c5080a 0x942eb8521003a)) (q (w 0x1dda012c28502e6 0x9202dc2bb0d4e 0x82424e40c18302 0x46c3bb417388de) (w 0x3e409588fb0cca 0x742248145054a 0x943d680c10a1a 0x102c2238828804b))) (q (q (w 0x1dda08dc3530183 0x52429089a711b2 0x1ebc17c412b804a 0x8640cec46b06fa) (w 0x19042d783a3129a 0x105c2f683530bfe 0x46e0a4811a835f 0x105c3938005035d)) (q (w 0xe8c0aa819c835f 0xd4c2f586350eda 0x62c40b814b035e 0x7420b87270236) (w 0x148409581fb0876 0x14843c680250292 0xd4a08dc0250292 0x105c393811b122e))))) (q (q (q (q (w 0x940a4801d0a42 0x52c46c8210803b 0x52429088170f1a 0xd6c31e411b804a) (w 0xe6402f8735059e 0x17b432085af0c4e 0x52c40b801d000a 0x940a485210f1a)) (q (w 0x1e340d089ce80bf 0x4ae01281490a42 0x18e419384d50c6d 0x17c318418b800a) (w 0x10ec40b812b0316 0x17e22880250236 0x3b408687310105 0x52c095805f081a))) (q (q (w 0x7408d843b0f1a 0x7629080250292 0x148423583791309 0x103421e84350292) (w 0x942238352804b 0x119a012c435087a 0x10340a480250892 0x1d641a940258a42)) (q (w 0x20e221811880bf 0x46606087a90801 0x19ca08dc2990cd1 0xa4408b412b854a) (w 0xbc018848e822f 0xfe2082c7e3020a 0x182a0a5c4ff0a0a 0x186a0c5c60d000a)))) (q (q (q (w 0x924119419d800a 0x1400b86328343 0x71e262885e835f 0x4a20e5c4cf090d) (w 0x73e1fd882d06fe 0x119a0e9c1450e55 0x10cc23341e786ce 0xbc08141fb8886)) (q (w 0x103407386ac805f 0x112c09f80908407 0x8261218762840b 0xf92106c4d90ab5) (w 0x18c00642118172 0x11341a9421980de 0x142418a87168437 0x8d621c87788447))) (q (q (w 0x1cb411a81fb06a5 0x8d61e4881a83f7 0x22ea120c35705bd 0x113432f42598886) (w 0x846174821084eb 0x9ee1e480b507c5 0xffa142c44912b1 0x1f541ff429d81c2)) (q (w 0xf1444d87db089a 0x1ecc172429f81f2 0x7ee20281fa8577 0x1d2a0d0c1a10581) (w 0x100a169c2290eee 0x14b216bc0f90a1a 0x211216fc05700a2 0x147c16942e18a1a)))))) (q (q (q (q (q (w 0xbb603b882e85a7 0xcb419980310611 0xbe618d887e85df 0x143412580f304ed) (w 0xf844b8842681e7 0xc1e0fa82b685ff 0xc5a184c1d7056d 0xec006431381ee)) (q (w 0x19aa18bc0a70032 0xcec41f432581ce 0x41a194c88907fe 0x4416d43358d0e) (w 0x14c42c684be8023 0x120c0f886e885b7 0x18b4250846f02da 0x1f5a19cc46f02da))) (q (q (w 0x2b43b2427d84fa 0x142c28380ab04fa 0xce2055c24308de 0x120c0f88263016a) (w 0x11bc0cd81d102da 0x2605580090486 0x2412180a704ed 0x7c413140098a16)) (q (w 0x742056c16d0906 0x2ac00480ad0e4a 0x1d8a004c24308de 0x2ae0b788a30d12) (w 0xce400680f5137d 0x24121846f0156 0x2b60cf89348157 0x67c05686ff0019)))) (q (q (q (w 0x2ac004846f092a 0xc6c0af40098a16 0x127c2f040ab8a16 0xbc40e540ad8012) (w 0x320afc16f06a6 0x1b640af81cb81e6 0x1244121846f0a16 0x7c618a831b0012)) (q (w 0x9f612182a511cd 0x9041c883890acd 0x1b6c4c487eb002a 0x9f430c42f1842e) (w 0xce617d85c105e2 0xce44a886b704ed 0x142c23985eb0c4a 0x124425184a10486))) (q (q (w 0x37c37743398012 0x60206fc24312a2 0x190219cc33903e2 0x7c419c8639000a) (w 0x16d20f8c009093e 0x11cc2e685d505e2 0x37c17d84a30942 0xf3c28580090922)) (q (w 0x9f408f80ad03e2 0x7c41e780090922 0x2b41e28506815b 0x90c237850b03e2) (w 0x11bc2858702815b 0x1bd4147817281bf 0x2b4121850b0fae 0x7c621f8518823f))))) (q (q (q (q (w 0x6c4378816d0dd1 0xbc60cf849c84fb 0xce6285846f015a 0x822074c0e90ec1) (w 0x37c19c800d017a 0x1d940fe827c81bf 0xa540b941fd8a16 0x29c0068793051e)) (q (w 0x142c08f833903fa 0x1d8208fc0ad0486 0x3a4006417381f6 0x1732074c24312a2) (w 0x2c407441fd8946 0x6042eb40e98a72 0xa3e06f80f90413 0x3a6147850b01d1))) (q (q (w 0x37c10483cd0a0d 0xce6285846f0486 0x1b640af82f10019 0x90c05680df0412) (w 0xbc619c850b08de 0x146219dc16d1389 0x1dea1acc51508be 0xd862cf81b50ece)) (q (w 0xd9604683ab0135 0x179c2db898d0b45 0x641b283610bd2 0x1344131823f003e) (w 0x1b14006835902de 0x12740bb819b033e 0x3a4104844707f6 0x2b406f811f051e)))) (q (q (q (w 0x24250849f0946 0xce4285846f0486 0x11044f8401f85e2 0x7c292849d0336) (w 0x82436c82f1069a 0x127c05680df023e 0x142c23782430012 0x7e12486a08013)) (q (w 0x1b02056c3b1068d 0x37e0a282970a42 0xb2074c259076d 0x11243a3402d8916) (w 0x66e2088678823f 0x45a095c0f90255 0xf3414e41178542 0x8fe151827c833f))) (q (q (w 0xe0213ec51f0e95 0x148c067428f8a3e 0x12540fc80cc819f 0x1431a40cd89e6) (w 0xa761c7899a83f3 0x18620d8c1b104e5 0x3ac006419d833a 0x11bc250867084e7)) (q (w 0x2dc13242a18a12 0xbc628e88708547 0x5bc0b382f50199 0x217c23785090926) (w 0x1caa066c49f1396 0xa120f3c44903ce 0x4fc3988111007e 0xa160738203081a)))))))))) (q (q (q (q (w 0xbd600280170c6d 0x18fa19cc50d0c25 0xb42eb42f585ea 0xd1e00b85ea805b) (w 0x9061988241065d 0xd3619e836d1031 0xd661e3843310d9 0x26021b0c9ad0b21)) (q (w 0x11244a34365861e 0x230a1b6c40d0222 0x1ad21bac0eb081e 0x24dc006437d8486) (w 0x103c1bac83106ea 0xe2619a89268703 0xe241c7c1d70519 0xadc3e888750196))) (q (q (w 0x7ce09a81f30f56 0x1560808055020d 0x148c1dc840b03a5 0xe260a386ba83a7) (w 0x41c02a856b0021 0x156291822c8023 0x8b618a844711f1 0x6921c8c40f0649)) (q (w 0x15c19941a5807a 0xe66065869c8727 0x2421cdc37f131d 0x25c1b583c106f6) (w 0x2460448063013e 0xa5c16981cd0465 0x1bc42e740978472 0x8ce48585ce839b)))) (q (q (q (w 0x207a169c2970b9d 0xd7c008436b818e 0x1ac2008c47908ee 0x5c0fc435f8a3a) (w 0xdee07582f883f3 0x213a1cec8730019 0x25c16443a380d6 0x13940064097852e)) (q (w 0xe9e0788400852f 0xdd2186c30d0679 0xa7a19ec40f027a 0x6843fd429f880e) (w 0xdd60e982088343 0xdd61ba843900a9 0x20aa1d5c2cb116d 0x9c21d6c4110a46))) (w 0x1d9c03d0076 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(4,127008962437301),(7,127005673848919),(8,250090185171600719812952850457),(11,1744983),(14,15101075639),(15,860288146155643045),(17,53331213426705),(18,123709488111769),(21,972894631326482628),(22,6912925780),(23,21442154643463),(27,79171347292193),(34,69520835587228885514117270),(35,869298094726373530),(37,7305658333200229924999),(39,391835709717291015),(42,8892344074404737130689),(44,9076811516241478590662),(45,7121294493398116606102),(47,68010047315149916877668502),(51,4990042282926429514364092131991689),(57,7969916788280344584325),(62,12684894273),(65,1153045214363582679),(71,222105711321134),(72,594278926082371302174800093319),(73,131954281078848),(74,549707644132965457773498335366),(75,1153054008711487648),(80,8412530502476195242009),(84,8892375591354985980069),(85,8560329705974398378119),(86,72846340893921841952358536),(87,14161494171),(96,9445746393866841956512),(100,2029340029034260742148),(102,596758434082337760202894786741),(103,1085491218207908000),(104,1013428675696337044),(105,761192459597692944),(106,132504104657049),(110,10268893316),(111,15101075637),(116,74357239914028594581651601),(119,100615448477828),(121,118209782268051),(130,56626996518919),(139,106115422896275),(140,9445746393866841956377),(141,12953575613),(143,123709488275639),(144,1753172),(145,140752589643860),(149,118210453495986),(156,106115691421839),(165,999917878962077875),(168,4362510381),(171,436889300391763993),(175,8449626719135353708677),(185,1040449723704950919),(190,87),(191,1153054010523525293),(192,1753173),(193,6912663599),(195,10847149424589366689798),(196,8560262142083443753095),(197,117661972742198),(205,1013427028241260745),(206,117661972824128),(207,9076770979995400216723),(208,5192905997880423038980255173238952),(210,1035927981531652233),(215,15033172055),(216,9076667379610442629286),(220,8301940157310452310151),(227,132506655170724),(228,26374160428),(229,968374536339767428),(230,106115557081140),(231,549710667369788644338594611334),(233,1085491219684466881),(234,35737685041184),(236,222105711288361),(238,4169324481617454301229),(239,508950742452011053),(243,9445746394417134674080),(244,1736791),(248,129756667945148),(249,53330676473881),(252,15301640279),(253,9445818456958974992544),(254,128108608659496),(256,11878801468),(257,123709488152729),(258,123708950913159),(259,35737282355232),(260,1753300),(262,27112906796),(263,8993669139),(264,7969952822025367265413),(265,224857711714353),(266,53330676359185),(268,84122438606985),(269,122609976590540),(271,1153054008711504053),(273,8523409190731657134287),(275,106115355779217),(277,131947905490976),(278,8523409190181364228249),(280,15435489321),(281,1031430430090666036),(282,972894630655205523),(286,9445818439365111021713),(287,1031430430359216309),(288,97926681115942210632744964),(296,53331951730720),(299,15436529705),(300,9076811514592278274198),(312,104465886920854),(313,968358042658816132),(314,8449613206687674122437),(316,1107989974220185750),(317,990910679572979859),(318,132506520658108),(319,1966183),(320,119859586490514),(321,1108009767241474203),(322,1013428127484412057),(326,33538594684972),(327,132505916678318),(331,1013428127148425348),(334,436895898267099168),(335,1108003720128962743),(336,1040457422434017446),(337,846776246755074181),(346,1315106070330671108),(348,1819516376227160096),(349,1040453574210543748),(354,62126769381408),(358,3136297813438363746310),(361,12953559092),(362,6778691661),(363,999917328870719671),(364,99517749117076),(365,504463088360472620),(367,1787969185918369801),(368,8191327264458147291289),(370,8523395679932774531204),(373,4706086072897458949499553295024261),(374,110511187443849),(375,98531217821736868141146180),(376,1085497267669606588),(378,15436791910),(380,8523368657784918950023),(382,37936372719621),(383,549711876443434445576198070406),(384,1966310),(385,1085473625820594352),(387,4362461216),(388,35738221912096),(390,70125667467950870096281735),(393,9076798001593970188423),(395,10134659209),(396,810731505945059460),(398,1040455223679312073),(402,972895729965277320),(403,127005673390167),(404,609136927743874817037295599753),(410,29139205824517),(412,1112515566226948150),(413,1031448572636602541),(414,968384433756741785),(419,92364815892520),(420,191321466445903),(421,27381055564),(422,574473095154568256077478568134),(428,1031448024424554697),(429,594280436058770428981498159121),(431,8892344075504450142413),(432,32946918284635943660331049),(434,70126220901798828529885329),(437,31131869204114583092125700),(438,8302003195060381991047),(440,66800826099900788803485832),(442,1085491219013378241),(444,119860794851527),(445,8523368657784918974599),(446,968374537346662550),(448,968384432951263385),(449,1085494518219399313),(452,7969898769480768733329),(453,1026926272452141097),(455,33538594709550),(456,968384433756512392),(457,360328106927661061),(460,40135865606151),(461,126457260597391),(462,8117540287063797153926),(465,972888031169290375),(467,1013428127551529107),(469,1062977070776754213),(470,72846082625995110648127648),(471,123709689569481),(473,104465886683271),(475,123709689569425),(477,8191286718314249896081),(504,68917073725761663851397320),(509,999917878962077846),(510,999917878961954963),(512,1013428127551529110),(530,67103352950413652806238343),(568,1108011967472877746),(587,127558852591782),(609,62568921720526574835605640),(611,1085493418036633764),(626,123709488177287),(632,9445818463007429484711),(636,1031448573777649828),(659,213856219611140),(662,218254266122244),(664,26105724972),(665,222652312633348),(666,3318039),(668,1107986125795016852),(669,53331213099025),(670,42886054133804),(671,3350807),(672,3318043),(673,3350811),(676,3252517),(678,436899746289295377),(680,3252519),(683,26374422604),(684,26575487020),(685,27112357932),(689,3350845),(690,123709353893941),(692,3318085),(696,3318087),(697,15301255209),(698,77379997225459182223335584),(699,27179728972),(700,132506520920284),(701,968378385771675814),(702,3318097),(703,3318109),(704,4132503062610623168528),(707,6443147342),(708,6778429481),(715,10773348934746800193540),(716,1153053461304803532),(717,117108257235078),(763,1008928926910283980),(768,1085491220154384529),(809,3691372585),(810,12684099636),(811,8560329682332012560534),(815,1031444175731146949),(817,7969952822025367494789),(819,1013428673683046536),(820,12953575596),(821,972883632652992648),(826,8523364151435908554902),(827,1108009217821393049),(829,53330676416537),(832,84122639433780),(833,135802303979668),(834,106115355779241),(835,3556843525),(839,117110606307475),(840,9445818439365111021737),(841,968384434159108228),(842,7859218306690127929497),(843,990910129817165977),(844,999908529421893767),(847,8560262140434176327816),(848,105015844151461),(849,1153054010523623612),(850,9076770979996205916295),(852,118210453495989),(855,7010483406423381401742),(857,8043753310768959438996),(860,7969898747490334834833),(863,8560320698775009566884),(866,12685058222),(867,141303418191936),(868,9076653868811292082326),(869,454910296507981865),(874,62128916733969),(877,328801260268757017),(878,10133700633),(880,1112516666678870180),(883,62128917061649),(884,103366375415972),(886,4169401049959085973529),(890,99517749108884),(891,900799097895395409),(892,1108012517094113367),(893,105559626096665),(895,8560320698775009263749),(898,131945757810729),(900,4868332964281059952614886513688712),(901,999887088206897294),(902,999917329071923353),(903,113260906021007),(905,328789163828887577),(906,140749636509869),(909,6778691657),(910,6778429445),(911,1035927981732978822),(912,1040432131183337622),(913,6912835628),(916,1153054008711544992),(917,9445746394417134698656),(920,972865490711134341),(921,972894627433259077),(924,140750441848977),(925,140750441906321),(926,132504104657056),(930,508960089106292761),(932,103366240837765),(933,140753663467708),(934,9076843046387410083975),(936,8449599694789079015577),(937,124807187701924),(938,124806717800596),(939,968391031027835033),(941,8892371100950437871782),(944,1040432131183132807),(952,532369531816794499237045960839),(955,12953559214),(959,1787959290313760772),(961,77380144799411771899838671),(965,55529364168745),(966,1153027619761234080),(967,77380144799411771564171424),(968,7047444454062500708488),(969,103366241173637),(970,508960089106317320),(975,3173083187703512612868),(977,30238784561161),(979,3726625152843020312601),(981,3691192339),(982,1810517),(984,118207634522244),(987,35188466106405),(989,990910129817329812),(990,40134926139417),(991,972895730905170070),(992,127008962699465),(993,55531511914569),(994,990910129817288852),(995,9445602263833278513312),(997,140753663131821),(998,1153054008711569596),(1000,3691388975),(1001,8523395679932775022793),(1002,981902929958609095),(1004,53329065615377),(1006,12684107808),(1007,22542136057861),(1008,118209782145156),(1009,6912401415),(1011,30829859110137612229451782),(1013,360328107062009881),(1014,436889300593090577),(1015,7969952809929397239961),(1016,436889300592959505),(1018,1040449725718405270),(1019,117110136283270),(1020,8191327264457543008388),(1023,5704917069),(1024,12819292332),(1025,70126220906306276918108296),(1026,68916741670855888258367620),(1027,8412688192242479177875),(1028,1153054008241725614),(1029,14967038156),(1031,968391030020956309),(1032,968391031363379333),(1033,574473094970082794893887996036),(1034,72846340893919642727358599),(1036,574473094970082798742581878982),(1039,31131869204114583092084740),(1040,6510207008),(1041,1013431426489106636),(1042,132504104706225),(1046,67102983767830900373586054),(1048,7969898762884168753285),(1049,62870636653088118829883534),(1052,140753663467740),(1053,1153027620096893081),(1054,454910296508121096),(1057,15905628228),(1060,62128917127200),(1062,609136020532996765652469596294),(1065,972865490711117959),(1068,125908846870701),(1070,62128917282889),(1072,9076770979996407218326),(1073,7416311777694326096007),(1074,7010586989207562256392),(1077,1031445275377049801),(1081,990910679573217413),(1082,53330676228118),(1084,77380144799411771899830473),(1085,8892344075504718184593),(1089,972883632652992660),(1091,8449581680390569533588),(1092,9076770979996205965462),(1095,972894631594926228),(1096,9076798002144061571207),(1097,999917878962151559),(1098,9076838537839242788999),(1099,1085495068914892964),(1100,1085497815747567748),(1101,118211795853513),(1103,869298093988085913),(1105,8560320698774204096645),(1106,1031441426146336915),(1111,1044962121573015718),(1112,1040449724912705683),(1113,564565947324798962360032346260),(1114,8892362086054467592393),(1116,534855084371945943980223701127),(1118,1108005919353659542),(1122,8560158547195238596744),(1123,130299711848496),(1125,7932955736241568268438),(1129,972885831676248197),(1130,15839232093),(1131,100617461989524),(1134,3763379010708347084806),(1136,9445746397716005126337),(1137,99516071190662),(1140,71335183677961894102401192),(1146,7600914342913118437519),(1147,67103426629303556386209934),(1148,8302034750497363517593),(1149,123709823656124),(1152,1819489987679658030),(1154,1031442526463664276),(1156,972878135564640392),(1158,6235720156976914792583),(1160,10805051408),(1161,35736879570961),(1163,9445746396616225054880),(1166,14026547232),(1167,1085495068646285488),(1168,123709488275604),(1169,1837521980522930254),(1174,15101305038),(1175,5838675987),(1176,116560313360519),(1179,7969961813278951940243),(1182,959372835650085017),(1183,328789163828887559),(1184,1080973868241920017),(1185,123709488275652),(1186,1252047979100176402),(1187,999917878961578119),(1189,30829305680793252013326340),(1194,1044931881915957381),(1195,968389931113570457),(1197,450607),(1199,55529699713069),(1200,123709488275589),(1201,990909029500002437),(1204,9076766458802244731033),(1205,6912663593),(1207,7969961814378463568008),(1209,127008694263961),(1212,999920078253867195),(1213,968361891083747464),(1214,1842007985816510510),(1215,240188478282967622498522669102),(1217,968378385771577497),(1219,135802303979684),(1220,328789163828871193),(1221,1035941177416278183),(1222,40136536694801),(1224,8302025743299115614368),(1225,18610672678221916912980718385530798089),(1226,40134926082070),(1227,360328106927792153),(1228,62126769537065),(1230,3763342980811548057606),(1231,1548341),(1232,213309551255596),(1233,35188466106412),(1234,292766964819337257),(1236,1368119),(1238,35737685041193),(1239,22541666271239),(1242,4630945797),(1243,83569393803297),(1245,125356876406952),(1246,27381039175),(1248,123709890871500),(1249,65287897906426778783719557),(1252,1157525167309324342),(1253,1085497268072390852),(1254,508966136890007593),(1257,1237047),(1259,14832804046),(1260,79169199546393),(1262,77379554490087314837545120),(1263,10805780576),(1264,10805780496),(1266,70126147164368727669645445),(1267,1031427681043259561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689177,get4 s2689177 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689177 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8241a981450759 0xeb42198054875b 0xd4a02ac5e10412 0x74c02a43ad84b2) (w 0x17542f083750bc2 0x74e35485ce80ab 0xa8a1bac8090b9d 0x147c10f416b82d6)) (q (w 0x3210fc5e10b9e 0x6bc31d43c18032 0x170c3ec85ae835f 0x4cc00843c38bda) (w 0xd1c2e085ad02aa 0xf0c00b800503f2 0x143414f4011835e 0xd1e3e581d0853f))) (q (q (w 0x8f4008850d0341 0xa94348821f00aa 0x3542f0827d0a3e 0x147c41d40118bc2) (w 0x1324211844081ab 0x176428f829f0a2a 0x3540078047051e 0x4428f8347049e)) (q (w 0x17842ea821f00aa 0x4411482c08023 0x462f0851f054a 0xa1c2ee878b0b99) (w 0x1560fc863c808f 0x11e10f80470021 0x15ec06ac17d0bb1 0x131447484f10a06)))) (q (q (q (w 0x93c2ea80470956 0xa64152851f043e 0x11e2f080110eee 0x23144aa806d01dd) (w 0x12c43c6805b031a 0x1ddc1488229008e 0x178428f85d50022 0x81c48082b28023)) (q (w 0x16e07b82f8808f 0x112407c80e908c9 0x3be36585dc81d3 0x125a050c0a10b9d) (w 0x2d413141a1862a 0x9cc17241f9848e 0x87c07082e4843f 0x87e07387be81c3))) (q (q (w 0x27c04c81e5010d 0x2664a085b2810f 0x4bc083805d1221 0x18f20f2c2bf055a) (w 0x11344bc42298892 0x197c1f0423d8796 0xa3e34c832084e7 0x173a172c34f0b31)) (q (w 0x39c44142f98fde 0xd1e3c985ce8643 0xf0e185840f043d 0x22ba1e5c7b107f5) (w 0x209416143d1894a 0xc2c45c42c3858e 0xd7e1da835e8617 0x173a1dac13b1385))))) (q (q (q (q (w 0x147c0bf4247848e 0xf6607587f482ff 0x173a0b0c1610b9d 0x9842e7425d84ba) (w 0x9e613c85ce84c3 0x173a12fc25f0b9d 0x2ec2e74295852a 0x98e13185ce8177)) (q (w 0x2fa132c2650b9d 0x93c06140bf849e 0x2c605885ce8187 0x173a05ac0b50b9d) (w 0x2f42e740b7816e 0x5960b285ce817b 0x173a121c2430b9d 0xa4c2e74245848a))) (q (q (w 0x59e0b385ce8527 0x173a0b6c16d0b9d 0x93c0b8416f82de 0x5d6127817482e3) (w 0x173a12dc25b0b9d 0x1ba42e7429b8536 0xfb629c85ce87cf 0x173a1f9c7490b9d)) (q (w 0x1c542e743ff8eae 0x105e37a85ce8823 0x173a20dc6c50b9d 0x1d542e7441d8ea6) (w 0x10be40385ce884f 0x173a218c6630b9d 0x1ce42e744418fee 0x117641885ce888b)))) (q (q (q (w 0x173a22fc80f0b9d 0x22cc2e7446191c6 0x119640885ce88c7 0x173a233c8d70b9d) (w 0x24f42e7446b8d2e 0x11d649b85ce88db 0x173a23bc24f1261 0xb642e74479930e)) (q (w 0x11ee4f385ce85b3 0x173a23fc6830b9d 0x228c2e744879376 0xc9e12783268923) (w 0x173a24cc6950b9d 0x93c00740cf819e 0x93e1278318801f 0x173a13dc27b0b9d))) (q (q (w 0x1a3c2e74235846a 0x8fe11f85ce8633 0x173a06fc0df0b9d 0xcec2e7415f82be) (w 0x2600485ce8677 0x173a066c0cd0b9d 0xa8c2e7437d86fa 0xe061c085ce8547)) (q (w 0x173a04bc0970b9d 0x7e42e7433d867a 0x5ae0b585ce83f3 0x200a24dc0cb135d) (w 0xf14139449f8816 0xf140cd4273880a 0x100417f83528337 0xf142058873049e)))))) (q (q (q (q (q (w 0x100402f424f8336 0x93a02fc3110816 0x29c20083530886 0x66c205800b04f6) (w 0xf14205839c814f 0x17a053c0a709ca 0x258c059800d01d6 0x102c1f180a70336)) (q (w 0xe9c1a9405f878a 0x29e02f84390866 0xf7c19f89470781 0xf9417482968167) (w 0xebc3ea84470166 0x10cc1e2840b06a6 0x17e053805f0872 0x29e21a843d0fa9))) (q (q (w 0x25a059c1e90c61 0xb4c13e419b827a 0x258444c8942849f 0x277213dc05f05e2) (w 0x982060c40b0182 0x147c161427d89fe 0xb0c08d8728852f 0x91c12f411b8a3e)) (q (w 0x33e0a280ce8587 0xf14178c0170bb1 0x105418589d685ff 0x844452800d05e2) (w 0xb9c17f8751082a 0x116c097828e85ff 0x22d44eb428f8bb6 0x176a185c0170bb2)))) (q (q (q (w 0x279405f431180be 0xf841f485010792 0x12ac17f82e70616 0xd4c1d2830c817f) (w 0x2fc11a800c8617 0xec40c4430d85ce 0x1404218430b8616 0xc2c186439d8922)) (q (w 0x12ac05f839d05ce 0xd441c2828e8617 0x624211842906b2 0x3427d889108de) (w 0x108411a84ab073a 0xf1c17380bf07c2 0x4bc094428f8616 0x108c17f85b5020e))) (q (q (w 0x1341e383e10842 0xa3c1a180390076 0x12ac1ce830b001a 0xe617380bf046a) (w 0x116c09782c90df5 0x13b427585b50bb6 0xe435f848104b6 0xf842148189070a)) (q (w 0xd641e3800d110e 0x2fc11a839d0616 0xe625582ff05ce 0xbc205fc1330b5d) (w 0x13ba01cc039080e 0x8fc13841338a1e 0x119405a800c8313 0x10341704235920a))))) (q (q (q (q (w 0x18c075810884b7 0xb8618482b2851f 0x98a184c51d10f1 0xcc135430b82de) (w 0x210c28c430d84d2 0xccc1b9883c86a3 0x112429080c086b3 0xdce21e86a28183)) (q (w 0x148421d8145122d 0xe7420282f0873b 0x1eb447d439d8bae 0xe741d2c253050e) (w 0x13244cf851a873b 0xd4a1d3c521087a 0x13b43e341238246 0x27040bf851b08d2))) (q (q (w 0x94c14381450892 0x48c0c0839d0a42 0x48e1ce8521074e 0x14841a984350a2d) (w 0x5fe1298287073a 0x133c1b4822911c1 0x14840bf843d0a36 0x5fe129828707d6)) (q (w 0xda621e85750a35 0xda41a9843505c9 0x11cc29081450892 0xe74129828702fe) (w 0xe9405941238246 0x2ce06f85650246 0x11a06fc16504c9 0xd6a091c7df0a66)))) (q (q (q (w 0xaac4654145834e 0x17320bfc0fb0332 0x32c293419988f6 0x151c13582e5818e) (w 0x20042bd435b856a 0x89c0a082c686d3 0x2184169847e858f 0x2ec075810f007e)) (q (w 0x7142e6439d8812 0x176c2068320838b 0x321d2c5d9016e 0xe9e206814908ea) (w 0x176a12fc2d304bd 0xe962ec83a5074e 0xdb20b3c1670b99 0xe9407585db0292))) (q (q (w 0x91c13041498bb2 0x22c4006436d8162 0x5ae14a816a874b 0x22404882bd0259) (w 0x26637b8098874f 0x16821e0c13d12f5 0x17542ee82cf0fda 0x17821e3c1490b9a)) (q (w 0x17342ea85a1028a 0x5160a48099078e 0x5140cdc51f0335 0x25e28f8096828b) (w 0x97a1d3c147074d 0xa8a12fc0b1048e 0xd9c2fb416f82de 0x39c04483a706e2))))))) (q (q (q (q (q (q (w 0xa3c03183cf08a2 0x97c169816f001a 0x5142228147012e 0x1462147c5d90292) (w 0x914141825d08fa 0x89c09383f507ee 0x24404483a7057a 0x3407580630222)) (q (w 0x25c12f82d302de 0x1144222828f028e 0x18e0a285d90292 0x7420b7c1470121) (w 0x5ac15180210f22 0xafc0b7800d07e6 0x11440318487044e 0x25c12f82d30292))) (q (q (w 0xf02010c145028e 0xe742eb406387e6 0x32010c5d90042 0x1764010846100c6) (w 0x176419e825f05a6 0x18e04c845a8043 0x243204bc6931025 0xb4c06f800d01d6)) (q (w 0x216444f40df84be 0x51616982330d0a 0x175c0b5c71b0bb9 0xe042ea814502df) (w 0x51609e846d0852 0x18a113c0810721 0x89c0a2812f028e 0x24611b809080c7)))) (q (q (q (w 0x34048809908a9 0x89c03180df016e 0x66c0a2845104be 0x860a485d90042) (w 0x218a031c0b10585 0x34429841901c6 0x8409e801707d6 0x7a4010409180c6)) (q (w 0x8424c81e88133 0x37c00b841881bf 0x2441f980290226 0x99401083eb027a) (w 0x26420982f88053 0x82014c029027a 0xb4c0144021800a 0x1a603485cc8053))) (q (q (w 0x8601480210d01 0x176a014c1c10b99 0x2ec1044091936e 0xecc15582d90133) (w 0x4bc0dc82850486 0x26408440df840a 0x8140dc828501be 0x219204cc0e5025e)) (q (w 0x119c20b814d1002 0x103410440df8486 0x26423080d10826 0x1bc01b85da8133) (w 0x26409780b70212 0x7ac3b8406f81ca 0x26604c85da81a3 0xaa41f386a101a1))))) (q (q (q (q (w 0x5fc13c841b1002 0x3412182090a1a 0x4bc05d80b1006e 0x1732037c06f01ca) (w 0x4dc13380d301be 0x1bc0978109009a 0xf9a037c0e50132 0xd4c042809d0d42)) (q (w 0x2c14081290896 0x224154880101ea 0x11e40f088328017 0xd3c043803d04ee) (w 0x3d400382430016 0x9fa005c0891002 0x7bc04e4085877e 0x224042800b03c6))) (q (q (w 0x24409789d90bbe 0x3d412187611002 0x2e03785b500de 0x1764016c0050059) (w 0x2c13c850d0bbe 0x2e12180f50ec2 0x35428680f904f1 0x21e38d85d4810b)) (q (w 0x5b41fe85dd0816 0x106c1a383e7001a 0x112408f85d70486 0x21406a88010556) (w 0x2e005806f0122 0x62a037c51d06e5 0x1732042c60d002e 0x842da40998962)))) (q (q (q (w 0x3461268116813b 0x224a069c4410bad 0x105410840df889e 0x3d612181b081c7) (w 0x4ca074c50d01d1 0x8bc2e641098a22 0x45e0b085cc8227 0x1732094c2210b99)) (q (w 0x8e42e64133846e 0x51625685cc826f 0x17320a4c4af0b99 0x12a42e64161894e) (w 0x5fe11d85cc82db 0x17320c5c2250b99 0x1fc2e6407b80f6 0x20604085cc80ff))) (q (q (w 0x173203ac0750b99 0x1942e6407180e2 0x1b603685cc80cb 0x17320b2c1650b99) (w 0x63c2e6418d831a 0x6460c885cc831f 0x17320cbc1970b99 0x58c2e64195832a)) (q (w 0x5a60b485cc82c7 0x173203cc0790b99 0x6f42e641938326 0x6c60dd85cc8337) (w 0x17320dcc1c30b99 0x69c0d141bb837e 0x5c60d381708347 0x5c20d3c23f04f1)))))) (q (q (q (q (q (w 0x6f6242848103da 0xd0a0dfc1370371 0x48a0e0c40f0102 0x1a1c081404f809e) (w 0x6540b081ba8247 0x78600d81ca8387 0xb720e5c0750395 0x127a0f1c3d506ba)) (q (w 0x1f8c01741ed8772 0x7be2868968805f 0x816089818b03a1 0x35c2a3800302b9) (w 0x240414485350a62 0x9ac0c2825304aa 0xecc00640d784d2 0x3c17a415d9212))) (q (q (w 0x140c37c418587d6 0x6541f780c504ee 0x3ec13842118a16 0x222402242218326) (w 0x11628683c510c2 0xd601880350205 0x1bfa022c0ed0089 0x8960fe846f02d2)) (q (w 0x812054c0a902e1 0x5c60f781b90492 0x2b617184ab0159 0x9920f7c2f307fd) (w 0x5d2113c0b702ca 0x1240dd809b03d6 0xef440a817f0086 0xfc4304007800e)))) (q (q (q (w 0x6540e540438076 0x91c0b382608093 0x1a42cd409b885e 0x6ee086811102eb) (w 0x72e0e2871f0051 0x9c413b801f0371 0x7ae0b38466803f 0x6e2117c12903a1)) (q (w 0xa2119c19502c2 0x63407a401f803e 0x71207ac295039a 0x63c01e81d1022e) (w 0x7360408390807b 0x63c1ed80430361 0x914006851706ea 0x11e4132825d017a))) (q (q (w 0x10e09b82d303f2 0x186211bc4470f05 0x2406642398166 0x59c2444009898a) (w 0x223c41140cd828a 0xf601e819a8477 0x58e26881630905 0x8fe03480750019)) (q (w 0xae2124c11707cd 0x3ec1be424d8a66 0xa6c12441938326 0x84e109834a8493) (w 0x35e0c1871b01ad 0xf520ebc1d703bd 0x59c25941df936a 0x9320dcc1b10372))))) (q (q (q (q (w 0x7541b5424d8f56 0x67e0cf800c84bf 0x4160828305030d 0x1fe099807f0389) (w 0x106c0e8824504b9 0x1b403c800c84c3 0x19407b804a80db 0xf5a025c31b032e)) (q (w 0x68a13bc2550756 0x31c06441a383fe 0x1752064c713132a 0x39c1da41ff8f7a) (w 0x1f84069830a84f3 0x57207dc24301f6 0x1040d1415d8e62 0x68e1de83648083))) (q (q (w 0xdbc129828703e1 0x21d20f8c43f07c2 0xcd409a818304be 0x1744c9425f826a) (w 0x194038800c80bb 0x116204804480cb 0xc7c4c5803f0371 0x5240b481c4807f)) (q (w 0x1dfc136407180f2 0x102405d888e80f3 0xa944c14169878a 0x8ac2ea41b9832a) (w 0x116419583d48457 0x886152822084db 0xe1c0ea83070a79 0x94a142c29d08b2)))) (q (q (q (w 0xb22147c2550f6e 0x147c04f82970272 0x174c03d817f028e 0xe141cb85b50b42) (w 0x27e1158459050a 0x175c04f826d020d 0x231c28d409f8baa 0x83209cc287055e)) (q (w 0x15dc09c821303ba 0x256c3f38252828f 0x954134803301ae 0x256c14740d784d6) (w 0x8360c6877683bb 0x14942f084d7028d 0x8ca0a3c2ad08a2 0x1c8c0a385df02fe))) (q (q (w 0x1ec21484530856 0xf4c2288091006e 0x177a03dc5d102a2 0x1cf42f084d50372) (w 0x174409785b50ba6 0x213203dc09f00f6 0x3e41388505032a 0xa9409582210a1a)) (q (w 0x3f437d841f0ba2 0x1ee04f845100f6 0xfac09a80d70ba9 0x1ec0ee807b013e) (w 0x13542ef407b8bae 0x21742158360813f 0x11cc1ca89cd09ae 0x53c4d140d78ba6)))))))) (q (q (q (q (q (q (q (w 0x95426c814784a6 0x3bc03d80d7055a 0x35e2ea85e100f6 0x3be21589ad0e45) (w 0x24fc16680d90149 0x26b4177853d03ee 0x14fc0ec856d022a 0x248c2bb85570a86)) (q (w 0x5fe14284530856 0x14b406c81150149 0xb4402985350a82 0xcb4198855b0ab2) (w 0x5fc4d6837709be 0xa2a029c28508a6 0x2961298255029e 0x14e077815700a5))) (q (q (w 0x14c2e9851f1071 0x1ec21486cb0bba 0x17541e980d707d6 0x26f4229833080a7) (w 0x6ac0d4897d056e 0x194c1348255134a 0x194c14740d78856 0xf4c03d805301ae)) (q (w 0x200436440538baa 0x366227827481af 0xd7c041823706a5 0x89400640ef8a3a) (w 0x4561e28509112a 0x9ca0bfc5091129 0xe4a0d4c443088e 0x22c38441ab85a2)))) (q (q (q (w 0x19a406884c303a2 0x11bc1128163001a 0xb02045c13303fa 0x3e41528271041a) (w 0x9ac065824c81a3 0x58e45e83528197 0xb5c28280411195 0x10041d640418736)) (q (w 0x6a407741b98816 0xd320d4c4050876 0x10409640a7814e 0x19ac0ba83208083) (w 0x23dc020417581ce 0x14340768259027e 0x23e41cd840d07fa 0x133408984f28083))) (q (q (w 0x2040b8818d01ae 0x35e28680e70132 0x2b426380770151 0x1eac40f40a98956) (w 0x5ec0fa81b4815b 0x34075888882e3 0x1cac0f3837881d7 0x7120bdc13f0406)) (q (w 0x184a0d2c19b034a 0x12520ecc645023e 0x776237819503fa 0x268a0f3c1950cad) (w 0x1abc0ae41d783ae 0x394152810d11ea 0x134078808a83ef 0x4540bf89110b42))))) (q (q (q (q (w 0xb2c06c87f10f2a 0x177c0fe846f090a 0xf1419185e10ba6 0x9ac17289a08117) (w 0x267403c40f183b6 0x95438e80f080f3 0x1e603c8558822b 0x94c08a81df06b5)) (q (w 0x836186899c822b 0x17742e8850b03b9 0x75c12941dd8bbe 0x75e2f084d9072a) (w 0x75c109c7450bc1 0xb1a0ebc5b50bb6 0x1cec14882990cd2 0x89602985d68443))) (q (q (w 0x2182115c5090671 0x32a119c4050dba 0x83a065c5d3066a 0x15c0ec879f0636) (w 0x2584083810100a2 0x32c115823308a2 0x1e8c19940518166 0x15e0eb89430596)) (q (w 0xcb417d844900b1 0x15c11589430596 0x10ec4c8405783ae 0x4bc0eb8057070a) (w 0x8e2028c1d700a2 0x174202bc1d7022a 0x75c02b85d3003a 0xa244ad8078803b)))) (q (q (q (w 0x15e12981df0732 0x15c1ea82cf03b9 0x1764028801d0bae 0x14605985d2803b) (w 0x2cc30d405783ae 0x31417d886080b3 0x250c16581030db6 0x237203cc061080a)) (q (w 0x265401980c909b2 0x26240a9814f0e26 0x142403c4033842e 0x74019805680f3) (w 0x178426a818509aa 0x14ec2ed401d8b6a 0x168428f82208067 0x176a019c01d0066))) (q (q (w 0x174401985d303e6 0xd4c11e82048067 0x5dc0d0819b125a 0xa1c0b0806f04d2) (w 0x177c12a814d04a6 0x1744019801d01aa 0x2ac28181728067 0x4dc0df819b03c2)) (q (w 0x15e2e9819502c2 0x5340e1811303cd 0x13406282550157 0x4d40b081070202) (w 0x742ef80570bb6 0x5ba02bc5d90066 0x684496851d1072 0x47c00e8161032a)))))) (q (q (q (q (q (w 0x176401980570bbe 0xbec3ad4033830a 0xb2c0d986db02ee 0x13140e389cb029a) (w 0x46c1c5405780c2 0x176c3de8157025e 0x7402b8033003a 0x3262ec85df0066)) (q (w 0x15c2ee86cb0bad 0x177c06485d900f2 0xce0c28033003a 0xcc02bc183051d) (w 0x147c06885d08193 0x174c00e85d9026e 0x10ec07740c98192 0x123419740cb880a))) (q (q (w 0x156440f82df136a 0x94c13487ab03b6 0x19ea068c18304aa 0x44e0e4855f043a) (w 0x44a08ac1f50cf5 0x45409a81d5131a 0x40c3f180da8227 0x9ec2eb411b85be)) (q (w 0x165c143871b0bb6 0x152408d800304a6 0x742ad85590a6a 0xca08dc0c90066) (w 0x44c068811b09ba 0xcc064801d09c6 0x112430040d18bb2 0x544068411393b2)))) (q (q (q (w 0xb6019802d0192 0x1840b8814704a9 0x3463de81350193 0x324157848d0e25) (w 0xf4a08dc7bd04a6 0xbf4120839f0692 0xabc2b4857d0afe 0xd5c064898d1202)) (q (w 0x1ef408d87eb0db6 0x5c412980d10b12 0xcc00e84e300c2 0x95200ec5b5005a) (w 0xfc2016c25303b6 0xf140d4840503e2 0x3260b688ae8067 0x18ca02cc0590c75))) (q (q (w 0xf3403640d18472 0xebc22483f9068a 0x5b4284840b063a 0x6542e8406d861e) (w 0x176406485d48237 0x9a2064c5df0236 0x1364064811b841a 0x56c2ee40c9803a)) (q (w 0x94c0a681c701e2 0x442e940f184aa 0x178407881478ba2 0x3c6064801d0bbe) (w 0x5b41878195092d 0x18bc32686410c2a 0x53e36e87f4829b 0xf54165891d0681))))) (q (q (q (q (w 0x53c2eb8107009a 0x17642ea830f02c2 0x4d40f9814d0bbe 0x19040368646829b) (w 0x256c08d414f8c5e 0x954055860e8237 0x41c062804d03da 0x1e3a055c1610202)) (q (w 0x183c4e481018892 0x54c0ca83d082a7 0x53c2ea80ab025e 0x5342ef811b0bb2) (w 0x2ae07880c9003a 0x2aa064c4490195 0x742ea40ab830a 0xb601680aa81e3))) (q (q (w 0x3e17a800f0bb1 0x1892055c44f0775 0xa7c2e8405380a6 0xb43e08572829b) (w 0x3e00785df01e2 0xb609a892f009d 0x3a027c14d0ba9 0x135400740f180ae)) (q (w 0x9dc14388d4829b 0x54e262814f84a6 0x3c400e814d028d 0x1544410810481e3) (w 0x7542ad85590ae2 0x97c1f58115026a 0x35400e800f01e2 0x13e00e804e820b)))) (q (q (q (w 0x17842ee84ab02a5 0x55402780530bae 0x25ac00e84d504aa 0x18c2027c105001e) (w 0xe425584c5029e 0x189c320815500aa 0x13c01684d504aa 0x414078800f003a)) (q (w 0x185c0598628805b 0x183a027c3110073 0x1872029c6070182 0x178400886c70202) (w 0xf4a008c03900a6 0xad42a5856903c6 0xb540ac872280a7 0x41c343805304aa))) (q (q (w 0x4626a801080a7 0xbe01a802f091d 0x15c029812f0021 0x8e201ac04f01a2) (w 0x6bc02c8005002e 0x183a01ac035009f 0xe402f896b053e 0x15ac2b180a48073)) (q (w 0xf4c1ea835d05ba 0x25ac00840538fbe 0xe40688053025e 0xd42c4804f006a) (w 0xe841b1834a8023 0x4c419a403589b6 0x10b426a82db006a 0x15fc4da871d0026))))))) (q (q (q (q (q (q (w 0x24044be85330afa 0x94c0c187ab061a 0x4e008815104aa 0xd60c384db0609) (w 0xc00080db0245 0x151c2cb855b0a6a 0xd2000c1510a62 0x7242a7855b0ae2)) (q (w 0xfac0098000806b 0xbc01a40398022 0x441f5802f92be 0x3c01680130072) (w 0x541ea4013803a 0x13740a88255015a 0x60178000802b 0xfac26e8013002a))) (q (q (w 0x3c00e802d0022 0x5426e80008027 0x440098121000a 0x600e800f005a) (w 0x24b418488390451 0x13542f0851d0232 0x16242ed83eb0baa 0x3c016800101aa)) (q (w 0xf2a000c5b5003a 0xba43ea844f01be 0x1eec1f2843713ae 0x6e2007c3c5080e) (w 0x124a008c0f90a1a 0xc3c28487d30a02 0x3e44d800e8027 0x5ea00ac9730001)))) (q (q (q (w 0xa1c100401d8106 0x1762016c06f123e 0x562ed85df002a 0x52017c1cd0001) (w 0x6ec0004035864e 0xd601a85de8073 0x142c0ca80e5003d 0x40b680810c1a)) (q (w 0x70417483a4803f 0x7c0b6830f07b2 0x124087401f8002 0x4ec086404981da) (w 0x182407380230b4e 0xf141bd859b0092 0x7c00085d90812 0x21200fc48b006a))) (q (q (w 0x7e00f83eb0422 0x122c011c1510235 0x5d200fc5d3003e 0x5c2ec80498812) (w 0x67200fc001003e 0x8e00f848b0046 0x4207880b0025 0x2040b6830f0d3e)) (q (w 0x4011807b081e 0x4e00f848b006a 0x1ea011c01f0411 0x40098023039a) (w 0x4e00f848b006a 0x103c07383c302c5 0x5b4187869f009f 0x8ac03d840f0102))))) (q (q (q (q (w 0xd400f80130046 0x2782009c0010916 0xf8c08584290a9a 0x37c015401f8002) (w 0x7c05c859b05ee 0x41e284090646 0x340038036803f 0x136c071809904a2)) (q (w 0x165c239801f0baa 0x25140518003047e 0x15642f085350a92 0x177c0c184d51202) (w 0x9ac062825303e2 0xf1420483cf02a2 0x4c2e9800101fa 0xe2e880d507d6))) (q (q (w 0x176c02f80330bc1 0x3541f5801509aa 0x25fc12940038006 0x60c26d85d707a6) (w 0x174400980030bbe 0xd242c340078ba6 0x175c047857f07a6 0x1c00a80030306)) (q (w 0x7200fc0d507d6 0x183c20684d51392 0x1c00a8001003e 0x24a00fc0d507d6) (w 0x11241e9842901de 0x7c30c861d081a 0x1c00a80030002 0x352001c0d507d6)))) (q (q (q (w 0x12403d4007805e 0x400180d5000e 0x401285da802b 0x8e20685da803f) (w 0xe6c00c870b0185 0x5d407384490cce 0x4c2ed82030642 0x8c000813d01aa)) (q (w 0x5406a8001000e 0xec406b40038006 0x177c26a804f0bc2 0xc000850d0026) (w 0x494386400781aa 0x1ec2048039008a 0x400180ed0026 0x19c11f401581aa))) (q (q (w 0xc076850d0026 0x176a009c0d50002 0x25ba012c007002a 0xc012801313be) (w 0x1c00a80d50002 0x400380150046 0x1e12b800381aa 0x30c469891d067d)) (q (w 0x1fd4088812f021e 0x1c000830f1162 0x1a009c00101ce 0x1dc035800d1162) (w 0x190a009c0010026 0x5dc32282a10b12 0x4c307826912d6 0x8544f040138006)))))) (q (q (q (q (q (w 0x166c08680030002 0x39c00083c506f6 0x1ccc19740158002 0xbec026812f08ae) (w 0x1424430810f021a 0x41e2837b0b36 0x400a861701ce 0x4c1128013000e)) (q (w 0x102420782248027 0x42ed8013002b 0x3644eb83e08027 0x222400185890bba) (w 0x1c3428680ed078a 0x1682011c0130002 0x11c22c8577071a 0xc07686b9006e))) (q (q (w 0x4286804f06aa 0x17840548572804b 0xc00085df09aa 0x4c2868001009e) (w 0xcfc01b891c8057 0x94061802700e6 0x22c418782ed009e 0x4009850d0056)) (q (w 0x8c11285d30046 0x5400040138bb6 0x1a009c5db0026 0x56000801312e6) (w 0xa0411687210129 0x86417681cf0082 0x4fc001810b084a 0x39c286825907fa)))) (q (q (q (w 0x112412d8505081a 0xdfc38740238002 0x73c140812d0af6 0x234496402587fa) (w 0x9407483b706e2 0x8c23b80c30032 0xff412d82590a0a 0x103400a850d023e)) (q (w 0x409f80e70406 0x1272009c0130892 0x5dc06286750a02 0x1424000826904d6) (w 0x15cc0014015861e 0x6f419b83248033 0x13ec22682eb07f6 0x2a4255804f06a6))) (q (q (w 0x4f4073840f0006 0x6400083c30026 0x542e840038602 0xe240fb40038006) (w 0x39c09e83c30006 0xe0098001081e 0x22243594015844a 0x166c28480e7117a)) (q (w 0x102400383c506f6 0xc5410f40078002 0x1e00380148033 0x1e003801f0025) (w 0x92c0ae84090449 0xa94076813d0256 0xc00380010026 0xa944ab86770bb6))))) (q (q (q (q (w 0x4c00080070a1a 0x822001c2f10003 0x3aa000c0030002 0x2ec0b3809b04fa) (w 0x7bc1e2840905fe 0xc540cf40038002 0xa003c50906f6 0x11ac4eb800704ae)) (q (w 0x420483c503de 0x1e07683ec8007 0x405d80030a1a 0x1b84352400385e2) (w 0xb9c11a84070292 0x4e0008167078a 0x16d200ac51f0085 0x11040f5401f8006))) (q (q (w 0xf7c13140238326 0xae00985d4804b 0x9600080250a31 0x6a432a80910565) (w 0x225c2818025050e 0x59c26280cd028a 0x16c04f40258002 0x248420280d30bc2)) (q (w 0xf141e781f30bb6 0x7c00180250002 0x114413f808a805f 0x8ba019c00102ce) (w 0x100c1ee803f0676 0x202c07b88910626 0x13e423c8013078a 0x3412e8245083a)))) (q (q (q (w 0xb4c0fc8265017a 0xa2009c00102ce 0x4c0fe81970e9a 0x11e413280bd001a) (w 0x187416981f9083a 0xcc028800102ce 0x7c0158003004a 0x40114003805e)) (q (w 0x5c2ec80030ba2 0x101c06f89d68007 0x1754000886b046a 0x1134141811c8027) (w 0x93c2e94017824e 0xc00f800102ae 0x1c1415b40238026 0x274c0554025826a))) (q (q (w 0x5a015c7c513ae 0x117c06984030112 0xcec334802b016a 0x1e540a082fb0596) (w 0x14ec2f085a10dda 0x9fc2ef850908de 0xf141e780250ba6 0x212200bc00100c2)) (q (w 0x69a012c6230df6 0x42e880fb0a1a 0x5c109802505a6 0x7c0118001079e) (w 0x176a00bc0030026 0xc02011c0170352 0x7c012c5db00f2 0x8c00b80030026))))))))) (q (q (q (q (q (q (w 0x400a400385e2 0x5600080ce8027 0x174a00bc0010139 0x1a00fc0010042) (w 0x16d4000850d0176 0x3405885b4800f 0xa4c013818b007a 0x33420e84270836)) (q (w 0x5140b384c5112e 0x1d40e540218002 0x63c1304023801a 0x1a40e280290822) (w 0x64420d40278002 0x8c03a82270052 0x41b68027001a 0x8c0fe83008047))) (q (q (w 0xab4010852502ce 0x862da800108a2 0x400180090461 0x176401085d10013) (w 0x843e082308047 0xc2eb40278bb2 0xe543d681388053 0x178410b8999056e)) (q (w 0x114429280290baa 0x8c1568021004e 0x7e2da801f0ba2 0x7c010c00303d1) (w 0x8e000838e803f 0x9e15b82b30fa2 0x7c015c1f30ba1 0x412785d3005f)))) (q (q (q (w 0xca405f81068067 0x107c02680650076 0x63c0fe81490362 0xc07e8451007a) (w 0x175201ac00102ce 0x34038866903ca 0x21640e88129006a 0x11e42828247048a)) (q (w 0x10a432a85d304ba 0xf4c0008167000a 0x31c26b82cc806b 0xe544cb849b0206) (w 0x1f042ef403780c2 0x176401b85d509aa 0xa401a80050bc2 0x174400f802f0066))) (q (q (w 0x7e0008262800b 0x2c2014c00104c9 0x405a402f8002 0xd600080b68067) (w 0xa4a01bc0010485 0x416940398002 0xf600083ec8077 0x106a01fc00107fd)) (q (w 0x414640418002 0x11600080a08087 0xd1a023c00108b9 0x423140498002) (w 0x14e0008464809b 0x57a02ac0010631 0x422040578002 0x16e00080d280b3))))) (q (q (q (q (w 0x2ea032c00103a5 0x40c440678002 0x1ae000816680d3 0x592031c00100c5) (w 0x4005406f8002 0x1c600081168017 0x7aa039c0010331 0x411340758002)) (q (w 0x1e6000824880ef 0x3d203dc0010325 0x40b440838002 0x76206801c8003) (w 0x432002c0050bb5 0x11c06e800d005e 0x147400e402f8746 0x11e0018208803b))) (q (q (w 0x112412c805701c1 0x1424206846f01ce 0x42202bc40d0032 0x15e43a5892d0752) (w 0x2400281450a3a 0x542e94009808e 0x174400485e0802b 0x5e40ed80428013)) (q (w 0x22042c1b5036e 0x1252044c5df09aa 0x11bc28481fd1352 0x15c044408b8112) (w 0x175202bc5b5000a 0x184042408d8f82 0x2410b8999011a 0x144045808900ae)))) (q (q (q (w 0x162e88047000a 0x1400587dd00e5 0x143404185d28013 0x11e004800500e6) (w 0x6340d8831700d1 0xc30c87770252 0x1403a807300d6 0x11c0c040038012)) (q (w 0xb8402140038006 0x1400582070566 0x1762001c5d30006 0x84001800500ca) (w 0x1625281a28007 0x2602984070ff1 0x16400480df0435 0x3c203889b0066))) (q (q (w 0x13c27f804c8013 0x102407388d3100a 0xf14033803f0002 0x17642eb85b50006) (w 0x3e02e81068003 0x176c2e9802b0001 0x154024800c8003 0x1ec02c803c8043)) (q (w 0x3e42868007008a 0x103c01740078006 0x400385d68067 0x25a000c5db0bb2) (w 0x204207807700c6 0xd42003c0990006 0xc2ee403d8852 0xbc03e8006807f)))))) (q (q (q (q (q (w 0xf3c01f8087081e 0x1e2da85e10002 0x162d080050bbd 0xccc14381ad0561) (w 0x1f0c229803d04d2 0xfc2ea82cf004e 0x16d42f08215000a 0x1744003800112d6)) (q (w 0x1e167803c800b 0x1752002c0050bb5 0x1b9c4f0803302d6 0x16d400080050006) (w 0xac2ed40018bb6 0x1f4400740018002 0x163d582b705c2 0x8a000c0010ba5))) (q (q (w 0x2c15b82b303ea 0x62ec85d30002 0x3e01d81370605 0x3c011c0710cd1) (w 0x1bc01440138026 0x20c0104027801a 0x8601b850d00f6 0xa9c33480710349)) (q (w 0x12c15f84b30053 0x14ec48885a10266 0xae00185d5055a 0x4c015805b004d) (w 0x24010803b00aa 0x176c2eb8001002e 0x4e02280168013 0x176c00480030002)))) (q (q (q (w 0x3c04c80288013 0x8c15f4021826e 0x2011c13300fe 0x841804017802e) (w 0x1f34007402184ce 0x8a007c03b0a3e 0xab436a85a11222 0x840b6800f0bc2)) (q (w 0x3e00b80010076 0x240078087007d 0x2403285d08013 0x4a004c5db0002) (w 0x2400085db0006 0x21e2000c17d0bb2 0x102c1dc8099014e 0x2600180cb0a3a))) (q (q (w 0x35413d807d03f5 0x742f0400f8a3a 0x24b443d40138002 0x16d200bc1430706) (w 0x22009c5d90026 0x2004c0010892 0x10a43e1400f801e 0x175c2ea80050226)) (q (w 0x4c0008009001e 0xb440c4005807e 0x102c02f84a5061e 0x177c00180010772) (w 0x2004c00512d6 0x1ffc2c0400f8192 0x112400b401d86b2 0xb3c00e40178b56))))) (q (q (q (q (w 0x244c00b80610f4e 0x3c2eb896b0bbe 0x422880050012 0x1742002c03f0026) (w 0x1124205835f0022 0x65423840098002 0x12400683cd01e6 0xc01b850d00f6)) (q (w 0xda40c680408007 0xe01b80790006 0x7fa006c0050ba2 0x2400685d10016) (w 0x2002c0050026 0x17842ec8005002a 0x16411d8872800b 0x11240bf82bb0446))) (q (q (w 0x12004c405078a 0x3626a800582fa 0x6c00f8039015d 0x9e4088882d0a0a) (w 0xaec18d8677006a 0x342ef80190a12 0x4fc20680e70406 0x3542da80010892)) (q (w 0xe1628002801f 0x4002806d013d 0x4e04f80048023 0xf5a004c0090001) (w 0x1e1678287000e 0xc407f894b04dd 0x1eac0d5832d0666 0xac410584e7059e)))) (q (q (w 0x175c2ea80070566 0x44009848b0012 0x1744002800f007e 0xaec0a580488013) (w 0x4205830f0892 0x9400385d68023 0xa1c2ef80110baa 0x1144006803f1332)) (q (w 0x2400284e30002 0xc0024007801e 0x174c2ec80070016 0xbe80010166) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h10 h14 h15 h28 h31 h44 h47 h52 h58 h59 h60 h63 h64 h78 h79 h92 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u61 := (R (R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64) u191 191)
  have u55 := (R (R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64) u191 191)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u119 := (R u55 Z2806 55)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u126 := (R (R (R Z3959 u14 14) u62 62) u78 78)
  have good : Claims4 f s2689177 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1169 85),Z2221,Z4041⟩,⟨Z187,(R u85 Z1487 85),(R Z2588 u122 122),Z187⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1774,(R u121 Z2942 121),(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z946,(R u101 Z1999 101),Z3690,Z946⟩⟩,⟨⟨(R u65 Z67 65),Z1213,(R u101 Z2304 101),Z4072⟩,⟨Z405,(R u79 Z1582 79),Z2676,Z405⟩,⟨(R u79 Z752 79),(R Z1817 u97 97),(R u126 Z3306 126),(R u79 Z752 79)⟩,⟨(R Z983 u81 81),Z2036,(R (R Z3896 u14 14) u78 78),(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),Z1231,(R Z2377 u78 78),Z4129⟩,⟨(R Z507 u78 78),(R Z1654 u92 92),(R (R Z2777 u53 53) u62 62),(R Z507 u78 78)⟩,⟨(R u79 Z811 79),Z1867,Z3447,(R u79 Z811 79)⟩,⟨(R Z1039 u92 92),Z2058,Z3929,(R Z1039 u92 92)⟩⟩,⟨⟨Z161,(R (R Z1338 u92 92) u122 122),Z2474,Z161⟩,⟨Z542,Z1749,(R u55 (R Z2829 u53 53) 55),Z542⟩,⟨Z920,(R u37 Z1913 37),Z3598,Z920⟩,⟨(R u85 Z1103 85),(R Z2164 u122 122),(R (R Z3957 u14 14) u78 78),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1189,Z2253,Z4053⟩,⟨(R u79 Z331 79),Z1511,(R Z2593 u122 122),(R u79 Z331 79)⟩,⟨(R Z612 u92 92),(R Z1791 u33 33),(R u121 Z3039 121),(R Z612 u92 92)⟩,⟨(R Z959 u17 17),Z2017,Z3747,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z71 65),Z1217,Z2329,Z4105⟩,⟨(R u65 Z437 65),(R u79 Z1591 79),Z2683,(R u65 Z437 65)⟩,⟨(R u79 Z772 79),Z1825,Z3318,(R u79 Z772 79)⟩,⟨Z990,Z2045,Z3903,Z990⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),(R u79 Z2415 79),Z4141⟩,⟨Z516,(R Z1658 u92 92),(R u126 Z2793 126),Z516⟩,⟨Z822,(R u37 Z1873 37),Z3491,Z822⟩,⟨(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u29 29) u53 53),(R u121 Z2100 121),Z3933,(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u29 29) u53 53)⟩⟩,⟨⟨Z175,(R (R (R (R (R Z1363 u25 25) u28 28) u31 31) u59 59) u155 155),Z2485,Z175⟩,⟨Z546,Z1753,(R (R (R Z2885 u52 52) u64 64) u184 184),Z546⟩,⟨Z925,(R u101 Z1934 101),Z3639,Z925⟩,⟨(R u85 Z1107 85),(R Z2169 u122 122),Z4022,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1196,Z2260,Z4057⟩,⟨(R u79 Z344 79),(R u126 Z1530 126),Z2630,(R u79 Z344 79)⟩,⟨(R Z616 u92 92),Z1800,(R u126 Z3204 126),(R Z616 u92 92)⟩,⟨Z969,Z2023,Z3816,Z969⟩⟩,⟨⟨(R u1 Z92 1),Z1222,(R (R (R Z2354 u14 14) u45 45) u62 62),Z4114⟩,⟨Z488,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2692,Z488⟩,⟨Z794,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3323,Z794⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2049,Z3911,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z150,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2435,Z150⟩,⟨Z528,Z1727,(R u126 Z2797 126),Z528⟩,⟨Z896,(R u101 Z1895 101),Z3501,Z896⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R Z3945 u14 14) u78 78),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z179,(R Z1388 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z179⟩,⟨(R u79 Z551 79),Z1757,(R Z2907 u119 119),(R u79 Z551 79)⟩,⟨(R Z930 u81 81),(R u101 Z1940 101),Z3649,(R Z930 u81 81)⟩,⟨(R u85 Z1111 85),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z4026,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1201,(R Z2270 u124 124),Z4068⟩,⟨Z401,(R u126 Z1541 126),Z2644,Z401⟩,⟨(R u79 Z657 79),Z1810,(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u79 Z657 79)⟩,⟨Z979,Z2030,Z3854,Z979⟩⟩,⟨⟨(R u65 Z115 65),Z1226,Z2366,Z4120⟩,⟨Z500,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2699 u124 124),Z500⟩,⟨(R (R Z798 u14 14) u15 15),Z1850,Z3328,(R (R Z798 u14 14) u15 15)⟩,⟨Z1031,Z2054,Z3923,Z1031⟩⟩,⟨⟨Z157,Z1322,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z157⟩,⟨(R Z537 u15 15),Z1732,(R u63 (R u55 Z2815 55) 63),(R Z537 u15 15)⟩,⟨Z901,(R u37 Z1907 37),Z3521,Z901⟩,⟨(R u21 Z1080 21),Z2152,(R (R Z3951 u14 14) u78 78),(R u21 Z1080 21)⟩⟩,⟨⟨Z183,(R Z1392 u92 92),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z183⟩,⟨(R u79 Z557 79),(R Z1763 u97 97),Z2911,(R u79 Z557 79)⟩,⟨Z941,(R u101 Z1985 101),Z3665,Z941⟩,⟨(R u85 Z1156 85),Z2217,Z4035,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1180 u119 119),Z2222,Z4043⟩,⟨Z190,(R u85 Z1490 85),(R Z2589 u122 122),Z190⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1782,(R u121 Z2943 121),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z954,(R Z2009 u119 119),Z3694,Z954⟩⟩,⟨⟨(R u65 Z68 65),Z1214,(R u101 Z2311 101),Z4075⟩,⟨Z406,Z1584,Z2677,Z406⟩,⟨(R u79 Z753 79),Z1818,Z3310,(R u79 Z753 79)⟩,⟨(R Z985 u81 81),Z2042,Z3900,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1265 121),Z2409,Z4133⟩,⟨(R Z510 u78 78),(R Z1655 u92 92),(R (R Z2778 u53 53) u62 62),(R Z510 u78 78)⟩,⟨(R u79 Z812 79),Z1868,Z3449,(R u79 Z812 79)⟩,⟨(R Z1040 u92 92),Z2060,Z3930,(R Z1040 u92 92)⟩⟩,⟨⟨Z172,(R Z1339 u122 122),Z2482,Z172⟩,⟨(R u79 Z543 79),Z1750,Z2859,(R u79 Z543 79)⟩,⟨Z922,(R Z1931 u166 166),Z3604,Z922⟩,⟨(R u85 Z1104 85),(R Z2166 u122 122),Z4017,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1191,Z2254,Z4054⟩,⟨(R u79 Z334 79),(R (R (R Z1524 u14 14) u29 29) u62 62),Z2594,(R u79 Z334 79)⟩,⟨Z613,Z1796,(R u121 Z3040 121),Z613⟩,⟨(R Z962 u17 17),Z2019,Z3756,(R Z962 u17 17)⟩⟩,⟨⟨Z88,Z1218,Z2340,Z4106⟩,⟨(R u65 Z441 65),(R u79 Z1596 79),Z2685,(R u65 Z441 65)⟩,⟨(R u79 Z773 79),Z1831,Z3319,(R u79 Z773 79)⟩,⟨Z992,Z2046,Z3906,Z992⟩⟩,⟨⟨Z139,(R u121 Z1277 121),(R u79 Z2417 79),Z4144⟩,⟨Z520,Z1712,(R u126 Z2794 126),Z520⟩,⟨Z823,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45) u53 53),Z3495,Z823⟩,⟨(R u85 Z1060 85),(R u121 Z2102 121),Z3936,(R u85 Z1060 85)⟩⟩,⟨⟨Z176,(R (R (R (R (R Z1364 u25 25) u28 28) u31 31) u59 59) u155 155),Z2486,Z176⟩,⟨Z547,Z1754,Z2899,Z547⟩,⟨Z926,(R u101 Z1935 101),Z3641,Z926⟩,⟨(R u85 Z1108 85),Z2170,Z4023,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1197,Z2262,Z4058⟩,⟨(R u79 Z346 79),(R u126 Z1533 126),(R Z2641 u119 119),(R u79 Z346 79)⟩,⟨(R Z617 u92 92),Z1801,(R u126 (R (R Z3205 u122 122) u125 125) 126),(R Z617 u92 92)⟩,⟨Z970,Z2025,Z3820,Z970⟩⟩,⟨⟨(R u1 Z102 1),Z1223,Z2356,Z4115⟩,⟨Z489,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R Z2694 u124 124),Z489⟩,⟨Z795,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3325,Z795⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2050,Z3914,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z151,(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58) u154 154),Z2450,Z151⟩,⟨Z532,Z1728,(R Z2802 u117 117),Z532⟩,⟨Z897,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3505,Z897⟩,⟨Z1076,(R (R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58) u170 170),(R (R Z3946 u14 14) u78 78),Z1076⟩⟩,⟨⟨Z180,(R Z1389 u92 92),Z2541,Z180⟩,⟨Z554,Z1758,(R Z2908 u119 119),Z554⟩,⟨(R Z932 u81 81),(R u37 Z1959 37),Z3651,(R Z932 u81 81)⟩,⟨(R u21 Z1130 21),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z4027,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1202,(R Z2272 u124 124),Z4069⟩,⟨Z402,(R u126 Z1544 126),(R Z2645 u119 119),Z402⟩,⟨(R u79 Z660 79),Z1811,(R u126 (R Z3210 u122 122) 126),(R u79 Z660 79)⟩,⟨Z980,Z2031,Z3866,Z980⟩⟩,⟨⟨(R u65 Z116 65),Z1227,(R u126 Z2367 126),Z4124⟩,⟨Z501,Z1635,Z2753,Z501⟩,⟨(R u79 Z808 79),Z1854,Z3427,(R u79 Z808 79)⟩,⟨(R Z1036 u92 92),Z2055,Z3924,(R Z1036 u92 92)⟩⟩,⟨⟨Z158,Z1331,(R (R (R Z2461 u44 44) u64 64) u176 176),Z158⟩,⟨(R Z538 u15 15),(R Z1734 u33 33),(R u63 (R u55 Z2823 55) 63),(R Z538 u15 15)⟩,⟨Z903,(R u37 Z1908 37),Z3524,Z903⟩,⟨(R u21 Z1081 21),Z2156,(R (R Z3952 u14 14) u78 78),(R u21 Z1081 21)⟩⟩,⟨⟨Z184,Z1393,(R (R (R Z2567 u52 52) u58 58) u178 178),Z184⟩,⟨Z558,Z1765,(R u121 Z2936 121),Z558⟩,⟨Z943,(R u101 Z1986 101),Z3666,Z943⟩,⟨(R u85 Z1157 85),Z2218,Z4038,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1182,Z2250,Z4046⟩,⟨Z289,(R Z1496 u125 125),(R Z2591 u122 122),Z289⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1787 u33 33),(R u121 Z2944 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z956,Z2011,Z3742,Z956⟩⟩,⟨⟨(R u65 Z69 65),Z1215,(R u101 Z2320 101),Z4103⟩,⟨(R (R (R (R Z429 u10 10) u25 25) u41 41) u137 137),(R u79 Z1585 79),Z2679,(R (R (R (R Z429 u10 10) u25 25) u41 41) u137 137)⟩,⟨(R u79 Z760 79),Z1819,(R (R Z3315 u124 124) u127 127),(R u79 Z760 79)⟩,⟨(R Z988 u81 81),Z2043,Z3901,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),(R u79 Z2412 79),Z4134⟩,⟨Z512,Z1656,(R u126 Z2790 126),Z512⟩,⟨(R u79 Z813 79),Z1869,Z3470,(R u79 Z813 79)⟩,⟨(R Z1041 u92 92),(R u121 Z2093 121),Z3931,(R Z1041 u92 92)⟩⟩,⟨⟨Z173,(R (R Z1340 u92 92) u122 122),Z2483,Z173⟩,⟨(R u79 Z544 79),Z1751,(R u55 Z2863 55),(R u79 Z544 79)⟩,⟨Z923,(R u101 Z1932 101),Z3613,Z923⟩,⟨(R u85 Z1105 85),(R Z2167 u122 122),Z4018,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1193,Z2256,Z4055⟩,⟨(R u79 Z335 79),(R (R (R Z1525 u14 14) u29 29) u62 62),(R u55 Z2613 55),(R u79 Z335 79)⟩,⟨(R Z614 u92 92),Z1798,(R u121 Z3041 121),(R Z614 u92 92)⟩,⟨Z967,Z2020,Z3810,Z967⟩⟩,⟨⟨(R u1 Z90 1),Z1219,(R (R (R Z2352 u14 14) u45 45) u62 62),Z4107⟩,⟨(R u65 Z447 65),Z1606,Z2686,(R u65 Z447 65)⟩,⟨(R u79 Z775 79),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3321,(R u79 Z775 79)⟩,⟨Z995,Z2047,Z3907,Z995⟩⟩,⟨⟨Z141,(R u121 Z1280 121),(R u79 Z2421 79),Z4150⟩,⟨Z521,Z1723,Z2795,Z521⟩,⟨Z883,(R u101 Z1889 101),Z3496,Z883⟩,⟨(R u85 Z1062 85),(R u121 Z2106 121),(R (R Z3943 u14 14) u78 78),(R u85 Z1062 85)⟩⟩,⟨⟨Z177,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2487,Z177⟩,⟨Z548,Z1755,Z2901,Z548⟩,⟨Z927,(R u101 Z1936 101),Z3644,Z927⟩,⟨(R u85 Z1109 85),(R (R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59) u171 171),Z4024,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1199,Z2264,Z4061⟩,⟨(R Z349 u69 69),Z1537,(R Z2642 u119 119),(R Z349 u69 69)⟩,⟨(R (R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29) u45 45),Z1808,(R u126 (R (R Z3206 u122 122) u125 125) 126),(R (R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29) u45 45)⟩,⟨Z971,Z2028,Z3821,Z971⟩⟩,⟨⟨(R u1 Z103 1),Z1224,(R u126 Z2358 126),Z4116⟩,⟨Z495,(R (R (R Z1630 u31 31) u64 64) u160 160),(R Z2697 u124 124),Z495⟩,⟨Z796,Z1845,Z3326,Z796⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2051,(R (R Z3918 u14 14) u78 78),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z155,(R (R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z155⟩,⟨(R Z533 u15 15),Z1729,(R u63 (R u55 Z2811 55) 63),(R Z533 u15 15)⟩,⟨Z898,Z1905,Z3517,Z898⟩,⟨(R u21 Z1077 21),(R (R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58) u170 170),(R (R Z3949 u14 14) u78 78),(R u21 Z1077 21)⟩⟩,⟨⟨Z181,(R Z1390 u92 92),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z181⟩,⟨(R u79 Z555 79),(R Z1760 u97 97),(R Z2909 u119 119),(R u79 Z555 79)⟩,⟨(R Z934 u81 81),(R u55 (R u37 Z1961 37) 55),Z3661,(R Z934 u81 81)⟩,⟨(R u55 (R u21 Z1133 21) 55),Z2197,Z4030,(R u55 (R u21 Z1133 21) 55)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1205,(R Z2274 u124 124),Z4070⟩,⟨Z403,(R Z1547 u78 78),(R Z2646 u119 119),Z403⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1813 u97 97),(R u126 Z3304 126),(R (R Z669 u69 69) u78 78)⟩,⟨Z981,Z2034,Z3868,Z981⟩⟩,⟨⟨(R u65 Z117 65),Z1228,(R u126 Z2369 126),Z4125⟩,⟨Z505,Z1641,Z2765,Z505⟩,⟨(R u79 Z809 79),Z1865,Z3428,(R u79 Z809 79)⟩,⟨(R Z1037 u92 92),Z2056,Z3925,(R Z1037 u92 92)⟩⟩,⟨⟨Z159,(R (R Z1336 u92 92) u122 122),Z2465,Z159⟩,⟨(R u79 Z539 79),(R Z1735 u33 33),(R u63 (R u55 Z2824 55) 63),(R u79 Z539 79)⟩,⟨(R Z906 u17 17),(R u37 Z1910 37),Z3525,(R Z906 u17 17)⟩,⟨(R u21 Z1083 21),Z2158,(R (R Z3953 u14 14) u78 78),(R u21 Z1083 21)⟩⟩,⟨⟨Z185,(R u85 Z1475 85),Z2574,Z185⟩,⟨Z565,Z1770,(R u121 Z2937 121),Z565⟩,⟨Z944,(R u101 Z1995 101),Z3668,Z944⟩,⟨(R u85 Z1166 85),Z2219,Z4039,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1187,Z2251,Z4050⟩,⟨(R (R Z298 u69 69) u78 78),Z1500,(R Z2592 u122 122),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1788 u33 33),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R Z957 u17 17),Z2016,Z3746,(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z70 65),Z1216,(R Z2325 u125 125),Z4104⟩,⟨(R u65 Z434 65),(R u79 Z1587 79),Z2680,(R u65 Z434 65)⟩,⟨(R u79 Z771 79),Z1822,Z3317,(R u79 Z771 79)⟩,⟨Z989,Z2044,Z3902,Z989⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),Z2413,Z4137⟩,⟨Z515,(R Z1657 u92 92),Z2791,Z515⟩,⟨Z820,Z1870,Z3488,Z820⟩,⟨(R u21 Z1044 21),(R u121 Z2096 121),Z3932,(R u21 Z1044 21)⟩⟩,⟨⟨Z174,Z1341,Z2484,Z174⟩,⟨(R u79 Z545 79),Z1752,(R u55 Z2869 55),(R u79 Z545 79)⟩,⟨Z924,(R u101 Z1933 101),Z3635,Z924⟩,⟨(R u85 Z1106 85),(R Z2168 u122 122),Z4019,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1195,Z2258,Z4056⟩,⟨(R u79 Z343 79),Z1527,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R u79 Z343 79)⟩,⟨(R Z615 u92 92),Z1799,(R u126 Z3200 126),(R Z615 u92 92)⟩,⟨Z968,Z2022,Z3811,Z968⟩⟩,⟨⟨(R u1 Z91 1),Z1221,(R (R (R Z2353 u14 14) u45 45) u62 62),Z4110⟩,⟨(R u65 Z450 65),Z1620,Z2689,(R u65 Z450 65)⟩,⟨Z777,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3322,Z777⟩,⟨Z1001,Z2048,Z3908,Z1001⟩⟩,⟨⟨Z149,Z1288,(R u79 Z2426 79),Z149⟩,⟨Z522,Z1726,(R u126 Z2796 126),Z522⟩,⟨Z894,(R u101 Z1891 101),Z3500,Z894⟩,⟨(R u85 Z1066 85),Z2117,(R (R Z3944 u14 14) u78 78),(R u85 Z1066 85)⟩⟩,⟨⟨Z178,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u121 Z2516 121),Z178⟩,⟨(R u79 Z550 79),Z1756,(R Z2906 u119 119),(R u79 Z550 79)⟩,⟨Z929,(R u101 Z1937 101),Z3645,Z929⟩,⟨(R u85 Z1110 85),(R (R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59) u171 171),Z4025,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1200,Z2267,Z4067⟩,⟨Z400,(R u126 Z1539 126),(R Z2643 u119 119),Z400⟩,⟨(R u79 Z656 79),Z1809,(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u79 Z656 79)⟩,⟨Z972,Z2029,Z3823,Z972⟩⟩,⟨⟨(R u1 Z104 1),Z1225,(R u126 Z2361 126),Z4117⟩,⟨Z499,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z2698 u124 124),Z499⟩,⟨Z797,Z1848,Z3327,Z797⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2052,Z3922,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z156,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z156⟩,⟨(R Z534 u15 15),Z1730,(R u63 (R u55 Z2814 55) 63),(R Z534 u15 15)⟩,⟨Z899,(R u37 Z1906 37),Z3519,Z899⟩,⟨(R u21 Z1078 21),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R Z3950 u14 14) u78 78),(R u21 Z1078 21)⟩⟩,⟨⟨Z182,(R Z1391 u92 92),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z182⟩,⟨(R u79 Z556 79),(R Z1761 u97 97),(R Z2910 u119 119),(R u79 Z556 79)⟩,⟨Z936,(R u55 (R u37 Z1970 37) 55),Z3663,Z936⟩,⟨(R u55 (R u21 Z1142 21) 55),Z2202,Z4034,(R u55 (R u21 Z1142 21) 55)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1206,(R Z2275 u124 124),Z4071⟩,⟨Z404,Z1580,Z2674,Z404⟩,⟨(R u79 Z751 79),(R Z1814 u97 97),(R u126 Z3305 126),(R u79 Z751 79)⟩,⟨Z982,Z2035,Z3895,Z982⟩⟩,⟨⟨(R u65 Z118 65),Z1230,(R u126 Z2372 126),Z4126⟩,⟨(R Z506 u78 78),(R Z1653 u92 92),(R (R Z2775 u53 53) u62 62),(R Z506 u78 78)⟩,⟨(R u79 Z810 79),Z1866,Z3430,(R u79 Z810 79)⟩,⟨Z1038,Z2057,Z3928,Z1038⟩⟩,⟨⟨Z160,(R (R Z1337 u92 92) u122 122),Z2473,Z160⟩,⟨Z541,(R Z1737 u33 33),(R u63 (R u55 Z2826 55) 63),Z541⟩,⟨(R Z908 u17 17),(R u37 Z1911 37),Z3546,(R Z908 u17 17)⟩,⟨(R u21 Z1085 21),Z2161,(R (R Z3954 u14 14) u78 78),(R u21 Z1085 21)⟩⟩,⟨⟨Z186,(R u85 Z1481 85),Z2586,Z186⟩,⟨Z570,Z1773,(R u121 Z2938 121),Z570⟩,⟨Z945,(R u101 Z1997 101),Z3670,Z945⟩,⟨(R u85 Z1167 85),Z2220,Z4040,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
