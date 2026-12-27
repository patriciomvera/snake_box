import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702671) (lf 53332555767885) (lf 141304224686273)) (node (lf 11745239183) (lf 106115288604825) (lf 1153045214430691536) (lf 3178821)) (node (lf 118207768879239) (lf 125358554316997) (lf 68726792429613) (lf 125354526933016)) (node (lf 25841275035655) (lf 62128917192721) (lf 2007251) (lf 138554572243056))) (node (node (lf 10000343173) (lf 26941055115281) (lf 139103322218701) (lf 3350935)) (node (lf 3422724115) (lf 2072763) (lf 130307766132933) (lf 3342667)) (node (lf 7969822186296669536392) (lf 647245) (lf 1957999) (lf 123157382692916)) (node (lf 22542605918217) (lf 14295916691) (lf 16443547861) (lf 22542605918217))) (node (node (lf 11208302727) (lf 106114751766697) (lf 12913288357932669026382) (lf 3195163)) (node (lf 10182836929063844724740) (lf 8523358271) (lf 495453140528185382) (lf 3309923)) (node (lf 122056126677134) (lf 6241755149) (lf 140203907735727) (lf 1753174)) (node (lf 385069) (lf 52232641372183) (lf 16980598971) (lf 385069))) (node (node (lf 92918464454791) (lf 3557179428) (lf 17114587351) (lf 3309863)) (node (lf 14295408773) (lf 4362584096) (lf 7047258153) (lf 3309947)) (node (lf 55528088969221) (lf 6375989263) (lf 141303419363565) (lf 126458199326806)) (node (lf 15906218149) (lf 123159866687700) (lf 69827176546366) (lf 15906218149)))) (node (node (node (lf 1106053) (lf 12819226767) (lf 12839366271999406669900) (lf 1157564759124345024)) (node (lf 927837190414786694) (lf 105565532782744) (lf 1876069) (lf 3293509)) (node (lf 18143619768341) (lf 56630687948871) (lf 139104396091621) (lf 139648178307096)) (node (lf 56627600613383) (lf 132506252353743) (lf 2023635) (lf 56627600613383))) (node (node (lf 11074183301) (lf 35737416572945) (lf 14832804045) (lf 3326217)) (node (lf 10134659219) (lf 1581229) (lf 9003056068993060733092) (lf 3178845)) (node (lf 155037179535378) (lf 1695949) (lf 69826572574799) (lf 138550545711156)) (node (lf 216195324652584968) (lf 51132995510293) (lf 17114783959) (lf 216195324652584968))) (node (node (lf 11208417415) (lf 132503030833297) (lf 15101321435) (lf 3326235)) (node (lf 99516071190675) (lf 11732696719620923932718) (lf 9076843046387410583718) (lf 3260781)) (node (lf 35736342700049) (lf 14832738501) (lf 131407143362735) (lf 1966192)) (node (lf 1433773) (lf 51682885550102) (lf 2072701) (lf 1433773))) (node (node (lf 92919001325701) (lf 9002839869819446395028) (lf 53332690051105) (lf 3244331)) (node (lf 1677910035) (lf 17248559289) (lf 132506789404841) (lf 117657408552976)) (node (lf 10773348927599370608644) (lf 16040730831) (lf 9445818464107210014896) (lf 125359358771296)) (node (lf 1433647) (lf 6376104027) (lf 9445881521099734106302) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 139103322218715) (lf 3162371)) (node (lf 2951695242168969052172) (lf 1564859) (lf 55531981545509) (lf 3227975)) (node (lf 17593863946260) (lf 1468220762757849094) (lf 139104396091565) (lf 123156577386536)) (node (lf 96218610196615) (lf 123709085556881) (lf 2056371) (lf 96218610196615))) (node (node (lf 1105927) (lf 91882494582086001678942224) (lf 53332690034775) (lf 3178773)) (node (lf 1220629) (lf 16980025517) (lf 61029942616135) (lf 3342685)) (node (lf 1794203) (lf 1679437) (lf 13503584177088541540430) (lf 117660629778496)) (node (lf 468400752277356552) (lf 50583239688212) (lf 8389615707) (lf 468400752277356552))) (node (node (lf 1122313) (lf 434227) (lf 140202833862863) (lf 3277089)) (node (lf 117110136283283) (lf 140200686117039) (lf 62129454243941) (lf 3244399)) (node (lf 1297071879269580816) (lf 1695823) (lf 62129856946257) (lf 123159530176596)) (node (lf 3288703013) (lf 9076798002144061571222) (lf 8389607516) (lf 3288703013))) (node (node (lf 1207006484530044932) (lf 4228177943) (lf 53332622934048) (lf 3178801)) (node (lf 5838675991) (lf 46734412128261) (lf 131957033566376) (lf 138548129792016)) (node (lf 125906229469349) (lf 13893165199) (lf 9445818463007429755056) (lf 139653010145376)) (node (lf 4228243495) (lf 14967087323) (lf 9408965512754617893054) (lf 4228243495)))) (node (node (node (lf 2483200005) (lf 35737416622097) (lf 16980353243) (lf 3252619)) (node (lf 936845489248256136) (lf 1581243) (lf 486445941139456068) (lf 3195211)) (node (lf 119307280507017) (lf 127007486173319) (lf 130307497500845) (lf 138549740404776)) (node (lf 95668787273862) (lf 1080987069898670224) (lf 9224480056518695862450) (lf 95668787273862))) (node (node (lf 2617434119) (lf 132503030849705) (lf 69825498701903) (lf 3211543)) (node (lf 29138736029701) (lf 1564735) (lf 61029808136231) (lf 3318163)) (node (lf 120956615032972) (lf 6241755205) (lf 140203907735783) (lf 131954281152576)) (node (lf 8560081976655523119240) (lf 9002984002601856041108) (lf 8255135803) (lf 8560081976655523119240))) (node (node (lf 9739988966106397196292) (lf 417811) (lf 14967070935) (lf 3309861)) (node (lf 99516071190661) (lf 1144019871287689390) (lf 62129454243881) (lf 3342703)) (node (lf 29140078370853) (lf 6375989319) (lf 508967238281003056) (lf 138552693194836)) (node (lf 486415151055273996) (lf 123709622509781) (lf 2089087) (lf 486415151055273996))) (node (node (lf 13758505101) (lf 4161060886) (lf 1013431976714764496) (lf 3244351)) (node (lf 10268893331) (lf 125908377247941) (lf 62129722662957) (lf 1245208)) (node (lf 125906229436549) (lf 1712209) (lf 8188084274) (lf 139653278580836)) (node (lf 7449600047) (lf 1810525) (lf 141304358904033) (lf 7449600047))))) (node (node (node (node (lf 155653) (lf 16040468655) (lf 68725987057749) (lf 141304224555201)) (node (lf 13892722831) (lf 105565532881064) (lf 6913040483) (lf 3195205)) (node (lf 14429642899) (lf 116561924366468) (lf 13429734148748914294828) (lf 126454038577176)) (node (lf 56628003282983) (lf 12396716473473078771788) (lf 2007219) (lf 139654083887216))) (node (node (lf 13221568645) (lf 62125695672361) (lf 15101305037) (lf 3178761)) (node (lf 1812127763) (lf 12953493677) (lf 9003074085041039229124) (lf 3211601)) (node (lf 972878684850667656) (lf 745549) (lf 69826572574823) (lf 125356405981236)) (node (lf 26940786663433) (lf 14698602707) (lf 16443547829) (lf 26940786663433))) (node (node (lf 13355786375) (lf 97318390276241) (lf 12913288357382577635406) (lf 3244315)) (node (lf 10182981044251920580612) (lf 69823350956079) (lf 9076870068535266394310) (lf 3342691)) (node (lf 122058542629014) (lf 14027432133) (lf 132507191861423) (lf 1835104)) (node (lf 483373) (lf 6308945990) (lf 17114816731) (lf 483373))) (node (node (lf 92919001325703) (lf 3557179412) (lf 17114587343) (lf 3326247)) (node (lf 14295670933) (lf 35738289045536) (lf 7584161833) (lf 3342715)) (node (lf 55528894341157) (lf 4058707078566841466894) (lf 132507192074417) (lf 131955757547606)) (node (lf 1417357) (lf 119311374647448) (lf 69827176415294) (lf 1417357)))) (node (node (node (lf 1204357) (lf 16040583343) (lf 12839492374438441861196) (lf 1157564759124213952)) (node (lf 44532435656713) (lf 4228341787) (lf 57731139264581) (lf 3342661)) (node (lf 13745439023113) (lf 47834057990151) (lf 132507057823949) (lf 98967321215016)) (node (lf 6912598055) (lf 123709085573265) (lf 2023603) (lf 6912598055))) (node (node (lf 13221666949) (lf 62126769446953) (lf 16980353237) (lf 3178765)) (node (lf 12013707411) (lf 16980123821) (lf 9003074083391570215076) (lf 3244381)) (node (lf 155037179789339) (lf 1794253) (lf 69826572574767) (lf 139650057355316)) (node (lf 468400752277372964) (lf 6174711876) (lf 16577781975) (lf 468400752277372964))) (node (node (lf 13355901063) (lf 132504104607913) (lf 123710025162959) (lf 3178785)) (node (lf 117108257235091) (lf 12953575611) (lf 9076870068535266164902) (lf 3309933)) (node (lf 53328528744465) (lf 15906480325) (lf 140203773255855) (lf 2064508)) (node (lf 1532079) (lf 122609976533143) (lf 68727732019293) (lf 1532079))) (node (node (lf 92919001391241) (lf 4228276263) (lf 53332689952801) (lf 3260715)) (node (lf 47830433718291) (lf 1153027620231119024) (lf 132506789388457) (lf 123154966773776)) (node (lf 99517413531813) (lf 14027448463) (lf 8892402629997261095088) (lf 126458870415456)) (node (lf 3288719399) (lf 8255152219) (lf 9445881521099733975230) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 35737416622121) (lf 15101305051) (lf 3187075)) (node (lf 792713258540826760) (lf 1532059) (lf 59930430971973) (lf 3293511)) (node (lf 13745371906056) (lf 1468229558850871302) (lf 132507057627309) (lf 125355600674856)) (node (lf 127005338443943) (lf 132505178579089) (lf 1859795) (lf 127005338443943))) (node (node (lf 1543577607) (lf 91882494649641645491191824) (lf 69825498701915) (lf 3227925)) (node (lf 29138736029715) (lf 2072757) (lf 57731273252903) (lf 3211615)) (node (lf 14698373275) (lf 5436448837) (lf 13503521126143398363182) (lf 123158187999296)) (node (lf 101716705222823) (lf 9003002018649834406084) (lf 8389615675) (lf 101716705222823))) (node (node (lf 13745036271623) (lf 3959857203) (lf 15101321423) (lf 3293473)) (node (lf 10268876933) (lf 17114341567) (lf 7047274597) (lf 3260783)) (node (lf 1297089471455625232) (lf 5436465223) (lf 62129856946225) (lf 125358553464916)) (node (lf 7315267629) (lf 9076770979996205891734) (lf 68727664902236) (lf 7315267629))) (node (node (lf 9731940485) (lf 4161159206) (lf 53332622835744) (lf 3244337)) (node (lf 5838659603) (lf 55531042021381) (lf 1941613) (lf 92369177608216)) (node (lf 125905424130181) (lf 16040845519) (lf 1007715) (lf 126459138850916)) (node (lf 3154436111) (lf 16846135515) (lf 141304359002353) (lf 3154436111)))) (node (node (node (lf 4630683653) (lf 62126769446959) (lf 123709890928845) (lf 3260675)) (node (lf 936845489248239752) (lf 16980123835) (lf 486445941139456036) (lf 3244363)) (node (lf 828746454143238280) (lf 127008023044231) (lf 1080994217999302828) (lf 139649252048936)) (node (lf 126455515504774) (lf 1080987069898653840) (lf 16980549861) (lf 126455515504774))) (node (node (lf 4764917767) (lf 106114751783057) (lf 69825364451415) (lf 3227927)) (node (lf 46730922074117) (lf 4362592315) (lf 495453140528414790) (lf 3342687)) (node (lf 10403111055) (lf 7315497029) (lf 132507192058063) (lf 138551351017536)) (node (lf 8560118005452542083208) (lf 9003002017000365523092) (lf 13946306041455445753914) (lf 8560118005452542083208))) (node (node (lf 9740061023700435124228) (lf 12550840499) (lf 17114587355) (lf 3326245)) (node (lf 117108257235077) (lf 1581121) (lf 7047274537) (lf 3252619)) (node (lf 55528357437477) (lf 7449731143) (lf 4169459615997977296944) (lf 139652204838996)) (node (lf 1450157) (lf 119311441764505) (lf 69827243532351) (lf 1450157))) (node (node (lf 918828891648401540) (lf 106115288703145) (lf 1153045214564942040) (lf 3277119)) (node (lf 118207768879251) (lf 117111747289221) (lf 68727060930637) (lf 116558433779736)) (node (lf 810742502202318980) (lf 62128917192783) (lf 2023669) (lf 131956831289446)) (node (lf 4058562945784431820814) (lf 53332555817045) (lf 141304358904001) (lf 4058562945784431820814))))) (node (node (node (node (lf 155655) (lf 12819226791) (lf 68725987057741) (lf 141303419248833)) (node (lf 11745222791) (lf 105565532881048) (lf 194620404039779) (lf 3227973)) (node (lf 14429642887) (lf 125358017388676) (lf 13429788193594314162220) (lf 131951596797976)) (node (lf 2751782919) (lf 12396644407632502292496) (lf 2056439) (lf 139654889193596))) (node (node (lf 11074117765) (lf 35737416605713) (lf 16980386013) (lf 3211529)) (node (lf 3422740499) (lf 1581237) (lf 9003074085041039229092) (lf 3293521)) (node (lf 972878684850651272) (lf 745551) (lf 62129856897103) (lf 126455917625396)) (node (lf 26940786647049) (lf 14430134419) (lf 16443416757) (lf 26940786647049))) (node (node (lf 11208351879) (lf 132503030833321) (lf 123710025195735) (lf 3277083)) (node (lf 10182981059645083369476) (lf 8523341883) (lf 9076870068535266394278) (lf 3178861)) (node (lf 122058542629006) (lf 14832771277) (lf 140203773452495) (lf 1867876)) (node (lf 483375) (lf 6308945942) (lf 17114816699) (lf 483375))) (node (node (lf 84122371432581) (lf 29140413874196) (lf 1843297) (lf 3162411)) (node (lf 117110136283269) (lf 4362469408) (lf 132506789404901) (lf 83572547584016)) (node (lf 55528894275589) (lf 14027448519) (lf 141303419314353) (lf 138552827412566)) (node (lf 1941677) (lf 123159866687640) (lf 69826371108926) (lf 1941677)))) (node (node (node (lf 9798992004) (lf 16040452239) (lf 12839492372788973043788) (lf 1157564758318907584)) (node (lf 2951623176328392572936) (lf 8254906427) (lf 59930162520133) (lf 3162439)) (node (lf 18143619768329) (lf 56630151012359) (lf 132507057823917) (lf 105564391079976)) (node (lf 6912532487) (lf 132505178595473) (lf 2056419) (lf 6912532487))) (node (node (lf 13221798021) (lf 62125695639569) (lf 16980353229) (lf 3244301)) (node (lf 12013723795) (lf 2072769) (lf 9003074085041038983332) (lf 3277149)) (node (lf 1269907) (lf 1794255) (lf 69826438291535) (lf 1572928)) (node (lf 468396903785332744) (lf 6174711828) (lf 2056315) (lf 468396903785332744))) (node (node (lf 13356032135) (lf 132503030800529) (lf 140202833862871) (lf 3211553)) (node (lf 12147925139) (lf 140200686117051) (lf 9076870067985174806694) (lf 3342701)) (node (lf 53330676293657) (lf 13758931085) (lf 1080995317645164718) (lf 2080894)) (node (lf 12483674284) (lf 9076798002144061571270) (lf 68727664902236) (lf 12483674284))) (node (node (lf 756683911430455428) (lf 4228276247) (lf 53332555735073) (lf 3309867)) (node (lf 1677910023) (lf 1613893) (lf 131957033582820) (lf 125353990062096)) (node (lf 125905692598437) (lf 14966972615) (lf 9445818464107209818288) (lf 131956428636256)) (node (lf 4228259887) (lf 8255168603) (lf 9445881521099197104318) (lf 4228259887)))) (node (node (node (lf 4630585349) (lf 26941189333009) (lf 139103053766869) (lf 3195139)) (node (lf 936828446616682632) (lf 12819325083) (lf 57731139018789) (lf 3342663)) (node (lf 17593863946248) (lf 127008023109831) (lf 139104127590605) (lf 126455112319016)) (node (lf 127004935774343) (lf 132506252353681) (lf 1859763) (lf 127004935774343))) (node (node (lf 2617319431) (lf 106114751783081) (lf 53332690001999) (lf 3293461)) (node (lf 46730922074131) (lf 2072749) (lf 61029808365639) (lf 3277151)) (node (lf 1269909) (lf 6241787981) (lf 13503584177088541343790) (lf 125357211287616)) (node (lf 6789194545579406164104) (lf 8117540287063797563540) (lf 8523833435) (lf 6789194545579406164104))) (node (node (lf 22541666164743) (lf 3557187603) (lf 17114603743) (lf 3178789)) (node (lf 12147957909) (lf 17114325179) (lf 57731273498665) (lf 3285391)) (node (lf 1297089473536073752) (lf 6376005711) (lf 62129722499121) (lf 126458065109076)) (node (lf 3020201997) (lf 9076798002144061472918) (lf 8389492828) (lf 3020201997))) (node (node (lf 95117487743109) (lf 4161159190) (lf 53332488618016) (lf 3260721)) (node (lf 5838659591) (lf 1459212463857246212) (lf 68727060930661) (lf 98966247473176)) (node (lf 125906229502117) (lf 16040714383) (lf 1007667) (lf 131956697071716)) (node (lf 7449468967) (lf 16846151899) (lf 141304359002337) (lf 7449468967)))) (node (node (node (lf 4630814725) (lf 62125695688721) (lf 139103322218709) (lf 3293443)) (node (lf 1204243) (lf 1532085) (lf 468429893160960036) (lf 3260747)) (node (lf 972861642219094152) (lf 117661570228358) (lf 1135039063399170220) (lf 105565196386356)) (node (lf 1384489) (lf 14430150867) (lf 16980549845) (lf 1384489))) (node (node (lf 4765048839) (lf 132504104607919) (lf 69825364418639) (lf 3277079)) (node (lf 46732801155093) (lf 69823350956091) (lf 495453140528414758) (lf 3162467)) (node (lf 12819030159) (lf 5167947789) (lf 132507192058031) (lf 139650862661696)) (node (lf 8560118009301034123400) (lf 9003002018649834291348) (lf 17114833147) (lf 8560118009301034123400))) (node (node (lf 9740061028098481635332) (lf 12148170899) (lf 140202699579599) (lf 3211559)) (node (lf 117110136316053) (lf 35738356162593) (lf 7584161893) (lf 3187075)) (node (lf 29139809902597) (lf 5302181903) (lf 508967238012370992) (lf 123159664394326)) (node (lf 15906250925) (lf 123709622509721) (lf 69826438225983) (lf 15906250925))) (node (node (lf 1216014783430647814) (lf 106115288703129) (lf 1153045214564942032) (lf 3326271)) (node (lf 10268893319) (lf 125907840311429) (lf 68727060930605) (lf 117657945423896)) (node (lf 1368103) (lf 62128917192781) (lf 2056437) (lf 138553901154406)) (node (lf 11879702695) (lf 68725987057755) (lf 141304358772929) (lf 11879702695))))) (node (node (node (node (lf 141838207991812) (lf 11745419407) (lf 68725718556749) (lf 1157564759124345056)) (node (lf 13892968591) (lf 101716906541208) (lf 15504023779) (lf 3260741)) (node (lf 1253401) (lf 1630279) (lf 13429788191944442740780) (lf 138548666662936)) (node (lf 6912548903) (lf 12396716465226540220432) (lf 2023651) (lf 6912548903))) (node (node (lf 13221601413) (lf 62126769446957) (lf 139103053717709) (lf 3227913)) (node (lf 225194276496244755) (lf 16980123829) (lf 8707908163813707907236) (lf 3342673)) (node (lf 155035032051730) (lf 181425459019852) (lf 62129856897071) (lf 131953475846196)) (node (lf 57727649128485) (lf 1744981) (lf 17114783975) (lf 57727649128485))) (node (node (lf 13355835527) (lf 132504104607917) (lf 140202833862875) (lf 3293467)) (node (lf 10268876947) (lf 8523341871) (lf 8781695141208057757862) (lf 3244397)) (node (lf 122058542596238) (lf 15906513101) (lf 140203773452463) (lf 1884262)) (node (lf 163831125229612) (lf 5839044630) (lf 16846119099) (lf 163831125229612))) (node (node (lf 92918464454789) (lf 3557064724) (lf 53332690051153) (lf 3195179)) (node (lf 1237015) (lf 141300197744825) (lf 128108608659625) (lf 1179664)) (node (lf 10773348923201055662084) (lf 14966989007) (lf 9445818464107210014928) (lf 139652339056726)) (node (lf 15906218125) (lf 123159866671256) (lf 9445881521099734106334) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 8781505959783715618958) (lf 123709890978005) (lf 1157563658807279808)) (node (lf 2951695233922430500872) (lf 549473243359494170) (lf 59930162520101) (lf 3211591)) (node (lf 18143619751945) (lf 56630687883271) (lf 139104396091597) (lf 1376296)) (node (lf 10847144907794660253702) (lf 132506252353741) (lf 2056403) (lf 10847144907794660253702))) (node (node (lf 7231862348606289805445) (lf 62126769446929) (lf 1826911) (lf 3244303)) (node (lf 7748434236364146507923) (lf 1482925) (lf 1892455) (lf 3293533)) (node (lf 1532059) (lf 14631420108) (lf 69826438291503) (lf 116561118134336)) (node (lf 468400752277372936) (lf 5704810516) (lf 8523849851) (lf 468400752277372936))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 15101321431) (lf 3244321)) (node (lf 14295408787) (lf 12953575599) (lf 1908841) (lf 3211631)) (node (lf 53330676293649) (lf 15906480269) (lf 1974385) (lf 117661971955796)) (node (lf 1417261) (lf 8191327264458147414166) (lf 8389607532) (lf 1417261))) (node (node (lf 1207006482650996740) (lf 3422871575) (lf 53332622934096) (lf 3326251)) (node (lf 47830433718279) (lf 55531042086981) (lf 131957033582760) (lf 126453501706256)) (node (lf 99517145063557) (lf 16040714439) (lf 9445818464106941382832) (lf 138553498501216)) (node (lf 7449485359) (lf 549490837760466970) (lf 9445881518900173848766) (lf 7449485359)))) (node (node (node (lf 1409392645) (lf 62125695688745) (lf 14832853205) (lf 3227907)) (node (lf 936845489248256140) (lf 12953542837) (lf 59930162274341) (lf 3162443)) (node (lf 17593863929864) (lf 118211393151111) (lf 139104127590573) (lf 131952670539816)) (node (lf 127005338427527) (lf 1080987069898670284) (lf 1728691) (lf 127005338427527))) (node (node (lf 4764803079) (lf 97318524493969) (lf 69825498701911) (lf 3326229)) (node (lf 46732801122323) (lf 1135012671697354924) (lf 56631493189671) (lf 3293535)) (node (lf 1269901) (lf 7315529805) (lf 13503584176538181550126) (lf 126456722931776)) (node (lf 8560118009301034123428) (lf 9003002018649834406036) (lf 8523833403) (lf 8560118009301034123428))) (node (node (lf 22541666164741) (lf 483379) (lf 140202699612375) (lf 3227941)) (node (lf 14295441557) (lf 17114325167) (lf 7584161895) (lf 3309935)) (node (lf 1351717) (lf 7449747535) (lf 508967238281003088) (lf 131955623329876)) (node (lf 7315234853) (lf 9076798001593970114710) (lf 9445872513900345131228) (lf 7315234853))) (node (node (lf 11611021453) (lf 3355754518) (lf 141302345490649) (lf 3211583)) (node (lf 10256777027746147745798) (lf 1459221259950268420) (lf 62129722662989) (lf 105563317338136)) (node (lf 125905692565637) (lf 8781650092566125265038) (lf 811059) (lf 138553766936676)) (node (lf 4228243471) (lf 9224371956933029675162) (lf 141304359002305) (lf 4228243471)))) (node (node (node (lf 9463472261) (lf 35737416605737) (lf 15101305045) (lf 3326211)) (node (lf 1543675923) (lf 16980074677) (lf 486445941139210276) (lf 3293515)) (node (lf 972878684850667668) (lf 126457663250566) (lf 1135037413527748780) (lf 1474612)) (node (lf 26940786663461) (lf 14698586323) (lf 16980549813) (lf 26940786663461))) (node (node (lf 10134560903) (lf 132503030849681) (lf 12913153249393756520526) (lf 3162395)) (node (lf 46732801122309) (lf 4362592303) (lf 468430992672604198) (lf 3228003)) (node (lf 104463940632718) (lf 7315628109) (lf 140203907735759) (lf 1736788)) (node (lf 8560118009301034107016) (lf 1761367) (lf 16980599003) (lf 8560118009301034107016))) (node (node (lf 84122371432583) (lf 1482805) (lf 14967038159) (lf 3227943)) (node (lf 12147925125) (lf 4362584112) (lf 62129454227497) (lf 3219847)) (node (lf 55528894308389) (lf 7449862223) (lf 508966138500743216) (lf 125358687682646)) (node (lf 1417381) (lf 123709622493337) (lf 69827176546398) (lf 1417381))) (node (node (lf 9731956871) (lf 101716973658265) (lf 1153045214564909264) (lf 3350935)) (node (lf 14429659287) (lf 125908377182341) (lf 68726792429645) (lf 123155503644696)) (node (lf 3154452519) (lf 53331750395921) (lf 2007267) (lf 139653412798566)) (node (lf 12819243183) (lf 68725718605909) (lf 141304224686305) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1e18484350785 0x178a3c4c0bd0221 0xb440e6478b8b5e 0xd3403d42cd859a) (w 0xb4605e826280f7 0x11741e6478d84a2 0x15dc13b478f8b52 0x15fc2564791897e)) (q (w 0x5fc13944a7894e 0x19a40b381c7058e 0x185c30986190caa 0x442256c0070c22) (w 0x148c2f0479381e2 0x16242c785e68f2b 0x142401583048f2f 0x16fc2eb83b3076e))) (q (q (w 0x9d23ccc39f0b3a 0x1124197479b8aea 0x16041da479d88a6 0x163c1db43b5877a) (w 0x1e7e2ce85d7077b 0x175a3d0c25104e9 0xf423d1c59d0b7a 0x1e9e07f87a58b52)) (q (w 0x323d4c5af0ba1 0x1eb607c87ab81fa 0xf3e1e7858907a9 0x1c9c39485090e45) (w 0x9fc13e870c87ab 0xb2c16781cc8f5f 0xb3e24184ba8597 0x83a3d8c0dd076d)))) (q (q (q (w 0x1b7c34c47b38a82 0x1b2636a86c88f6b 0x7323dbc5fd08f5 0xf7c39f47b985ae) (w 0xf743a047bb8e86 0x16bc2ef47bd8e86 0x1f0612882648f7f 0x1ec23e1c5af0bc1)) (q (w 0xb042f147b18b4a 0x190636f86408f8b 0x73231cc63901ed 0x7cc13947c78482) (w 0x37438f41f383ee 0x1c2a3e5c73f0f93 0x1ebe3d7871d0502 0xc9c33686b90d3d))) (q (q (w 0xd741e147cd838e 0x1f4616982ea8f9f 0x19be0e386210cdd 0x12723e9c39d076d) (w 0x11843d347d58aee 0x18ee36d863a8f4f 0x1f5e38284dd0e01 0x2ba3ecc2c105c5)) (q (w 0x113c1e747db825a 0x1f7e2da85e28fbb 0x1792336c66d038d 0x4c40a047e18a46) (w 0x120c29184ba8fc7 0x9040b581be8fcb 0x1f9e18a87408483 0x323f4c2c104e5))))) (q (q (q (q (w 0xb923f5c0d3018e 0x34c09247ed845e 0x1fc62e385988fdf 0x1fce19387b50d9d) (w 0x15d43e247f58a66 0x1fe62de85e68fef 0x19a43fdc6db0c2d 0x78428e47fd800e)) (q (w 0x7323ffc4a30952 0x1a6a14fc29f0562 0x1fee19380070ff6 0x1a6a400c25104c1) (w 0x15cc24d48038db6 0x201e21b83c2900b 0x2026098841907ed 0x9ca405c5150949))) (q (q (w 0xad40e6480d84a2 0xa5416c480f8542 0x187a14ac1470282 0x57c0d542d98c42) (w 0x1732310c4df0c3f 0xb0440648118b5e 0xd94289832e9027 0x159a40ac56f0ad2)) (q (w 0x147c0eec56f03ba 0x17140e6451f8ace 0x206607883c8902f 0x173a40dc4fd0b9d) (w 0xaa4165481d8aa6 0x11d2410c2eb103f 0x13cc2e6482386f2 0x186430b8006904b)))) (q (q (q (w 0x186609781428c2f 0x209e3a284f50e91 0x1b623f8c3a30fe1 0x13cc2b548298cde) (w 0x20b619d85cc9057 0x1f02417c1930399 0xbcc3a24831817a 0x1ff63fe81c69067)) (q (w 0x20d62e8857504c5 0x19a40e34837817a 0x20e62bb82728cd3 0xc9a41dc5730931) (w 0xa740e6469b8d36 0x4c41fb483d855e 0x21062e1845b107f 0x1292310c22b0c41))) (q (q (w 0xbb41d745178a2e 0x21162ba85e29087 0x18463098611000d 0x17c2309c12d0285) (w 0x11c2423c5c308b6 0x3b408a4849885e 0x2136098832e9097 0x9da427c5bd0bd1)) (q (w 0xfe41db485184a2 0xbfc25448538162 0x215e27a85cc90ab 0x25a42cc0b9022d) (w 0x15d42e8485b80ee 0x18fe36e863e90bb 0xed2124c249012d 0xb542f8485f85fe)))))) (q (q (q (q (q (w 0x26403c839690c3 0x39c08d43978126 0x219621583b690c7 0x1aca433c39d07a1) (w 0x110c3dac3270f6a 0x21ae14982b690d3 0x222430c5c510c1 0x8a41724207840e)) (q (w 0x50c1b8884c90db 0xed2437c79d028e 0xe741dc487185da 0x21d62bb849a90e7) (w 0x21de2b783470ad1 0x262043c0870289 0x148c2ef48798102 0x21f62a381cc90f7))) (q (q (w 0x73243fc44b0799 0x1c9a440c2990552 0x120c25e48838a72 0x1a0e36f8682910b) (w 0x12ea443c23d1101 0xe2423f48898ae6 0x2236227847e9117 0x223e1c4844b08fd)) (q (w 0x2246222841308f5 0x127a449c4f50b9d 0x8408f489589ea 0xf6443348978246) (w 0x226626d874690cf 0xee244dc0430991 0x16342f4489d81ba 0x9a244fc5a7099a)))) (q (q (q (w 0x22722bfc57f0b2a 0x120244ec5a5073a 0xb6400348a1868e 0x138c270877485b3) (w 0x229622687a49147 0x12fa453c5230ab1 0x205c2f448a98906 0x1d2411686e69157)) (q (w 0xb2e16582ea915b 0x205a457c41d076d 0x10bc23d48b18406 0xaac14d81cc9167) (w 0x22de24384c2916b 0x17bc2f58541102d 0x179c2e1832e9173 0xc9c40186849177))) (q (q (w 0x13d427d880385ee 0x22fe2718748917b 0x14e443087b91171 0x163425548c18b4e) (w 0x73416a85ea9187 0x16142f748c5902e 0x9c03d45ed8bda 0x81e022820680f7)) (q (w 0x9022f7c3db1139 0x166c405424184f6 0x145e2cd85169017 0x1f3a42ac5a110a9) (w 0x187400347cf887a 0x185630a80068c3b 0x71a003c61b000d 0x199c0e3461b8cca))))) (q (q (q (q (w 0x71e33581c68ccb 0xc9a333c697064d 0x1a74193466b8d32 0x1a6634f83268d2f) (w 0x1212193c6a1064d 0x1b0c242469d8d7e 0x1a8636084848d3f 0x16ea242c6bd0909)) (q (w 0x1b842dd46bd8dc6 0x1a3636e868c8b77 0x199a30dc6dd0c35 0x1b7424246678dba) (w 0x185636f8614890b 0x19aa332c6df0cc9 0x1b6c313466b8dbe 0x18ce36d86328c4f))) (q (q (w 0x197a32bc6db0cad 0x1b6c342465f8db6 0x1a4636d86908d0b 0x1b4a34ec6db0d39) (w 0x1b5434346bf8daa 0x19d636a86748d0f 0x71a003c6d5000d 0x1b5434b41c78daa)) (q (w 0x18d635c86348d2f 0x194a323c6b90c8d 0x1ae434446538d72 0x1a4e35c86928d13) (w 0x1aba352c6b90d49 0x1ae435b46af8d72 0x187635c861c8d6f 0x19f234cc6b90d31)))) (q (q (q (w 0x19fc32d467d8cfe 0x192633f86488cb7 0x18a2331c67f0cc5 0x19fc31b46298cfe) (w 0xcae19587988c6f 0x98233fc15f093d 0x1d1235cc15f0faa 0x94c3fe46c189c2)) (q (w 0x98c0ae86c384aa 0xe3c2b346d384ce 0x114419745678a16 0x79428d46d5888e) (w 0x1b7612882628db7 0x1b7e27485390ad1 0x1b8639385230e49 0x1e02371c4dd0e89))) (q (q (w 0x1d5a3ccc77709ba 0x1dea3eac75309ba 0x175a44ec4d309ba 0xe8400646db8db6) (w 0x22c2464c7b1118f 0xbac2f585ed03b6 0x76e2d4846105a6 0xeea458c15f04c1)) (q (w 0x15d445848cb85da 0x15cc2e648cd9126 0xdf423a48cf8936 0x60c0c487fc91a3) (w 0x23562de85ea91a7 0x235e27985210ab1 0x12f246cc0e90c2d 0x10cc3ef48db830e))))))) (q (q (q (q (q (q (w 0xdec1be83268fbf 0xfbe2da83ee91bb 0x4a246fc0cd0019 0x20c19740a38146) (w 0x238e0c3888491c3 0xb92472c2570ff9 0xe8c40448e78456 0x2ba404c5bf08b2)) (q (w 0x4b412e83a50206 0x1b2c28340cd819a 0x96413a48e98d32 0x15e2476c0e911d7) (w 0x4a414748ef891a 0x23ce0bf866891e3 0x235247ac3fb0755 0x23e62d488f788c2))) (q (q (w 0x234247dc5a911a9 0xb4c47d48fd8802 0x103247fc5f708c2 0x12fa480c6670d52) (w 0x24162418903830e 0x9da483c57504e5 0xd7c2ab4909830a 0x236607688d89217)) (q (w 0x100c23a490d84ee 0x24462d78892921f 0x224a489c4030ba9 0x13d42ea49158b5a) (w 0xb240e3867a922f 0x19ee0a682e4838f 0x1ea42e885b110d1 0x246e12b85789233)))) (q (q (q (w 0x174248ec45f079d 0x16a42f8491f8b66 0x7b40f785e09243 0x7b40f785e49247) (w 0x45401c81ac924b 0x241c491492780aa 0x19c2483c1ed03d6 0x24a611986718c36)) (q (w 0x1d2a495c01b093d 0x74c282492d8566 0xbd416c868a8a0b 0x312497c01b05eb) (w 0x1fe2062c6110c62 0x68c13b49318be6 0x17cc47d4933822a 0x24de2bb84be926b))) (q (q (w 0x53449cc2a50e59 0x7b40f582789277 0x24fe0f68272927b 0x17524a0c4830af1) (w 0xbbc1d549438a02 0x251e3528386928b 0x246623a83551231 0x13fc199883b0b99)) (q (w 0x24b449d84751232 0x246449d84709233 0x252601d84be9233 0x252e0f781eb1109) (w 0x253602b80bb022d 0x12ea4a7c4830935 0x25224a8c35906be 0xacc39d49498072))))) (q (q (q (q (w 0x1e124aac2a512a7 0xae4139495788c2 0x256e14682c892b3 0x12624aec5390add) (w 0x584495495f8906 0xce419f849e9257 0x1ab405a840c92c3 0x103634d86970c2e)) (q (w 0x258e282866f0d99 0xaf44b2c5b70bc5 0x17cc2fb873892cf 0x1cf4300878292d3) (w 0xea4497496992d2 0x1cec2fd878492d7 0x12624b4c9690f02 0x14e42f6496d867e))) (q (q (w 0x9644b5849c92df 0x249c49981110aee 0x120c4a4493392c2 0x25ce1ce83ba92e3) (w 0x1d324bac5f30e91 0x17cc47b497788c2 0xaec33448f78b52 0x25ee27985d692f3)) (q (w 0x10e423983570bbd 0x25fe28085ce92fb 0x1f344c0c2bd05c1 0x123c2bc497d92fa) (w 0x20ec2e7448f8b96 0x27c07680c49307 0x97c49d8115022e 0x26160b081a50806)))) (q (q (q (w 0x9ca4c3c09f0189 0x19b40d185770576 0xbd430e8117093a 0x3a410f8213130e) (w 0x6b413882e08347 0x249c49981a300ae 0x100c202825f029a 0x24e448c892d130a)) (q (w 0x34400641a38e8a 0x212e02a884a85eb 0x175248cc0190359 0x14e4307492783a6) (w 0x15e2499c5eb0be2 0x68c1724985814a 0x38c1dd41a39272 0x24ec0d14987873a))) (q (q (w 0x24ee21783ce8347 0x24ea4c4c3330755 0x262e073893b860e 0x17824c6c4390bc5) (w 0x14fc3fc498f8b6e 0x20c1c680969323 0x14ec18a8376812f 0x264e22f8083071a)) (q (w 0x14ca4cac1050019 0x100c23849978db2 0x68e36081a29333 0x19b24cdc5b10ba1) (w 0xb8a4cec213043e 0x118c197499f8586 0x268e2c685f09343 0x22e23fbc7f704e9)))))) (q (q (q (q (q (w 0x22aa4d2c5fb059a 0x17ec123823d059a 0x238c1ad84be848f 0x22ae0c3848309aa) (w 0xedc1dc83490609 0x34600580d1134f 0x26a61d584930b99 0x23ec3fc820b1189)) (q (w 0x163426142b18562 0xb5c45c49ab8bce 0x110e1f48442935b 0x26be22c845f065d) (w 0x157a482c4d51209 0xdfc23a49b189ea 0x16462c8826886ff 0x1fda4d9c5b10b99))) (q (q (w 0x82c2a647f78582 0x26de47d87f9136b 0x26e61e780e704f1 0x147a4ddc3a50019) (w 0x109c3d1451f8a7e 0xb5c2f449bd8a1e 0x24f417149bf8a82 0x270e4a582e29383)) (q (w 0x271612282390399 0xc424a8c95108e5 0x1a2436549c7807a 0x9ca4e4c50305ee) (w 0x9da4e5c2bf0316 0x19a430e88d9031a 0xd4c25d49cd8cda 0x9a24a8c95106ae)))) (q (q (q (w 0x89417249cf82ae 0x274622b83cc844b 0x274e17980bb0761 0x15cc2f885210979) (w 0xc7a4eac5d10b5a 0x103c19749d786de 0xc724edc41b13b3 0xf2e025836d0796)) (q (w 0x277630d86c50a05 0xb824efc0f5031d 0x82404449e18582 0xb32044c1430282) (w 0x17fc2eb49e38546 0x279e20e83b493cb 0x324f4c5090bad 0x14e412349eb825a))) (q (q (w 0x10444d42478b4e 0x1c4c26e87169137 0x27b62fb884e8e27 0x3209fc081027d) (w 0xe0423a49ef80be 0x27ce0c5888493e3 0xfe08f803f0249 0x26a21e5c3cb113d)) (q (w 0x15fc254489f8b5e 0x184434082f69353 0x27de1ad831293eb 0x1292453c4d7114d) (w 0x1ea24fcc50d02ea 0x121c25249fb8806 0x34c032811a93fb 0x280605e83ac93ff))))) (q (q (q (q (w 0xeca1b1c7cf06c5 0x80c4404a03873a 0x80e41082d30bda 0x126a502c3d90fa5) (w 0x237a503c48309a2 0x249c17240df81be 0x23b40c588e491bf 0xeb2472c27904ea)) (q (w 0x3c41e34a0987d2 0xecc01583b69417 0x283e0a68110941b 0x15e240ec81d0bc1) (w 0x15042f64a1184a2 0x17b410681469427 0x1ec61ef87b0942b 0x179a50bc39508f9))) (q (q (w 0x1e9a50cc5a70a72 0xcba3d3c39d07b6 0x11442f64a1b8712 0x51a50fc53f143b) (w 0x16ac1e94a2186d6 0x2896140811e9447 0x17b2513c4550bd9 0x22ba514c53f08c6)) (q (w 0x16f44df48af8b3a 0xf441b683d29457 0xedc1a483b8945b 0x28c62d787c4945f) (w 0x28ce10882b905d5 0xf4251ac41b0769 0xf3a51bc3cd0096 0x4141eb4a39862e)))) (q (q (q (w 0x28f628484a49477 0x26d62f389b50bd5 0x9e251fc4371461 0xc5c1eb4a4182fa) (w 0x167406b8864862f 0x290e1ce83db10cb 0x28da4f4c59b13d1 0x1f0a522c5850b1e)) (q (w 0x92c2b84a478a46 0x292e1d083b69493 0x28e20ffc1ff0ad9 0x79c28e4a398202) (w 0x293624384a883cf 0xfda527c2c105bd 0x32528c4470b86 0xb0413a4a53946e))) (q (q (w 0x147252bc25114ab 0xe8c51b4a5983ca 0x2976115855c94b7 0xe4e1c980790135) (w 0x16a4515c5f31455 0xac62f982b094bf 0x15a2530c157094d 0x14fc2b745438a86)) (q (w 0x299607f811c94c7 0xeaa533c31f0799 0xf6c3e94a698806 0xe8c1e847d381ba) (w 0xe8c22c83d094d7 0x29be0a782e494db 0x16f428485f30bad 0x17d43d14a718b36)))))))) (q (q (q (q (q (q (q (w 0xac0904a73883a 0x32413441218046 0x264253ac5a302e2 0xe2428f499188a2) (w 0x20f228fc5f90652 0xc6c4dd4a77847e 0x26ee2d583cf07a2 0x9dc15d809f0ff9)) (q (w 0x1f1a53cc2731396 0x8e42b447c7846a 0x130a53dc80f0a7a 0xfa41934a7d8b4e) (w 0xb1c3e64a7f867e 0xb40bd4a81858a 0x76e2fe81da9507 0x2a1605b80bf05b1))) (q (q (w 0x732543c0f10789 0x175c0f28a898522 0x6416c8a7e9517 0x9842e882630b9e) (w 0x9400f81b494ff 0x963618262803f 0x1b0e2d483a313a1 0x1b724e8c3e1023d)) (q (w 0x14642554a8d8752 0x3d44848166951f 0x19b4334861d0cae 0x2a141f686bc9523) (w 0x12dc2bc8263078a 0x2a560eb85d49527 0x1874193866d080e 0x98405f80b7150a)))) (q (q (q (w 0xfb41ac8a9304c6 0xf141e384b70af2 0x8341ba854c9527 0x153654a8260841b) (w 0x3d413b803d078d 0x2a661a98312952f 0x233a54dc4370789 0x10bc1e24a9d89ea)) (q (w 0x2a8634886d0953f 0x2a8e2cf841d0fa5 0x213a2cbc59704d1 0x29ba552c5390b4e) (w 0xd2c1814a6f845e 0x2aa62c783d6954f 0x10dc2ef4aab8be2 0x100c1d64aad8b5e))) (q (q (w 0x2ac628185ce955f 0xeea559c15108e5 0x2c44384ab58b1e 0x1ac11b887890e3) (w 0x2ae61b38480956f 0x201a55dc5b50af1 0xde42394abd86a6 0x2b0607f811e957f)) (q (w 0x2b0e14080690249 0xc0a454c4d31151 0xd3c0f3402d805a 0xd3e2f98aa483cf) (w 0x261a3e9c5a50fa5 0x134c44249878b4a 0x25c62698970954b 0xcaa53ac27f14e9))))) (q (q (q (q (w 0x13443f2432b882a 0x1f96269894e89a3 0x2512068c5a501a1 0x16a44db4945880e) (w 0x24ce2d38932936f 0xe6253dc4e914f5 0x132a1ccc39b0652 0x29d21cdc4c70b0e)) (q (w 0x135447144c784ba 0x3461d080d08997 0xac2471c4071311 0x57c3e042b18b52) (w 0xfec20083269313 0x2b1644c870e94eb 0x20024a5c94b0355 0x13e429a4ac782be))) (q (q (w 0x1fe2368c6d10cd2 0x17e450b4ac98bea 0x2b2e0c38276942f 0xb2365c6a50d95) (w 0x3ac1e3402d8692 0xf8e1f1847a959b 0x7b441cc8390979 0x3c40894acf83de)) (q (w 0x1044210832e95a3 0x2b5607583c495a7 0x2b5e08080fb0019 0x110256cc3090ff5) (w 0xbd256dc66b0d66 0xffc1d542f581ca 0x27d456fc32715bb 0x96413b4ae185b2)))) (q (q (q (w 0xeaa572c0f315c7 0x14da416c407105a 0x18c40604ae783ea 0x9fc4e84ae98c22) (w 0x2bb60e8816895d7 0x492577c65502d1 0x1b8c3a44af187be 0x2bd62a385f095e7)) (q (w 0x224a57bc0fd0235 0x3e40064805900a 0x169c43e84cc95f3 0x2ae655c847a90fb) (w 0x3c407980f515d1 0x16a422683d695f7 0xe3c211847c95fb 0x7ac0fa855c95ff))) (q (q (w 0x2c0e0a482249603 0x2a22043c2d7010d 0x50409c820903c6 0xe407b42098286) (w 0x26ea544c27504e6 0x2c16005844f0206 0x2c1e2da843b0bbd 0xc4a3cdc79b0bc1)) (q (w 0xbc41d74b098d2a 0x10ec21e87cc9617 0xb4612982d0961b 0xe2e1c8838b065d) (w 0xe46239833508e1 0x2c3e30e8661031d 0x188a588ca85064d 0x187432c4b138c22)))))) (q (q (q (q (q (w 0x10f42f24b1582ce 0x10b420c832e962f 0xb9415d899c9633 0x15dc25e4b1b85c2) (w 0x61c58fc277163b 0x62c163880c9643 0x2c960af82649647 0x1022593c3dd0901)) (q (w 0xf3a594c6670d52 0x2c52595c9bb063e 0x2c5613082630032 0x2ba2596c16304c1) (w 0x10c434d4b2f813e 0x7bc2994b31886a 0x94407882749667 0x2cde21b878a966b))) (q (q (w 0x130a59cc4e50989 0xc4a59dc4c5009a 0x28ea59ec69b0d22 0x61c1394a3b8636) (w 0x2d060c381ae967f 0x1f3259fc251167d 0x177413c4b4389fa 0x2bc606d8af08bbb)) (q (w 0xe6a5a2c5a70bd1 0xb645844b47860e 0x129454184a29693 0x2d2e2ed85789507) (w 0xf125a6c0b10db9 0x169c4f64b4f81e6 0x12c023829493db 0x10dc07887f696a3)))) (q (q (q (w 0x2d4e42282728fef 0x10742ce839d1419 0x2d5e1e0827896ab 0x3fc08d4b599152) (w 0x1a40b781ba96b7 0x61c49b87e896bb 0x18e630a863896bf 0xf1a589cb1300b1)) (q (w 0xb8a5b0c30f01ea 0x195c3344b63829a 0x16c41ff85cc96cb 0x61c49b827296cf) (w 0x61c5ac8a86926f 0x2d7c5ab8b5296b3 0x14d25abc1870582 0x55c1304b699052))) (q (q (w 0x2db629387cc96d7 0x281a5b7c403106d 0x2dc627a8a0782be 0x291a5b9c5af0b9d) (w 0x55c1334b758582 0x2de605e83ae96ef 0x2dee27c84f70f99 0x2df607f88971375)) (q (w 0x27325bfc047063d 0x2e0e05c8b818166 0x5ea5c2c8d90cd1 0x10dc40c40298052) (w 0x2e1e05987fa9033 0x177a5c4c25304c1 0x11e25c5c4390a5a 0x18725c6c44f07b2))))) (q (q (q (q (w 0x107c5c64b8f92e2 0x2e4625c81ac971b 0x2e4e0b082f30939 0x6260c4830f1151) (w 0xf0a5cac2bd131d 0xcd45944b9786a6 0x19a40c286169733 0x2e7611582de9737)) (q (w 0x2e7e2d883e90b99 0x11c423983fd11b9 0x3ac07782d89743 0x2e962d985ce9747) (w 0xb7a5d3c49704c1 0x5341704ba9844e 0x1a5c356840a9757 0x2eb601b8a0a8d2f))) (q (q (w 0x4aa5d7c3f907c5 0x964053812b8516 0xc9c32482d911da 0x2ec6332865c8517) (w 0x155a5d9c3350abd 0x2ec40c74bb589ea 0x237427d85569763 0xb0c15e866c976f)) (q (w 0x148c4448794857b 0x2ee601183b49113 0xed25ddc0e110bd 0x17f43e84bbd883e) (w 0x2f0606a8aea977f 0x21ec5e1c5730979 0x10c43e64bc58a46 0xdfe202837e978f)))) (q (q (q (w 0x12f25e4c3e10245 0x24ca5e5c1f103f2 0x67c1304bcd88c2 0x94416f8bcf901a) (w 0x2a24003863c97a3 0xae40be880c8c7b 0x2f4e05f86169513 0x2f5602a80ef0225)) (q (w 0xdc5ebc03d035d 0x15725ecc3c70626 0x2cba5edc35f06aa 0xf141e18bdd8076) (w 0x440b081b097bf 0x2f8600e81b082c3 0x2f8e1e28359078d 0xeaa5f2c0f505b1))) (q (q (w 0xc3c1e34be793ea 0x2fae5d182d917d3 0xc9c17b83e90755 0xcc1e34bed8d16) (w 0x25b41d54bef835e 0xbdc56f496d85de 0xfac2bc4adf8d16 0x2fce1ad87be97e3)) (q (w 0xcba5fac43d0786 0xc942054bf788a6 0x285e22a8a1697f3 0xb641e3805517ad) (w 0x15cc2f04bd79746 0x1b641938b3312da 0x15dc4b6866a97f7 0x16dc299828f0d9e))))))) (q (q (q (q (q (q (w 0x19243378129131e 0xffc4cd4bfb97f6 0x2fee5fd8ada9337 0x11c41a983fb0d35) (w 0x2ff623983c30722 0x2cf40c38ae50ff5 0x282419c82f3175a 0xd641d683af15a2)) (q (w 0x1fee07883c51416 0x1b44334815b0fc9 0x185c15d82bf0582 0x6260c48b590996) (w 0x2d405d83591691 0x9e416e81ae8da3 0x1b44425818500aa 0x1fec05d80b50312))) (q (q (w 0x3c41e28a0b06b2 0x108c19741898e1e 0xd6433346d18826 0x4445d18a748fcb) (w 0x1fee1d68469086a 0xf1c5acc03d0359 0x1cb25ffc0ef00aa 0xa2a0c4c2a50312)) (q (w 0x282419c82f3175a 0xd641d683af15a2 0xa2e07883c51416 0x3006301842507c5) (w 0x27d2354c6a90815 0x16cc5584c0381d6 0xffc33387cd0d8a 0xa3a558c6670d52)))) (q (q (q (w 0x15c4014c058146 0x3c41e3811306b2 0xeb41d78a090672 0x2ffa603ca870312) (w 0x196c5eb82d915da 0x2f5e25b85788cb7 0x2d5c13c81851691 0x11043968c098582)) (q (w 0x2a1c1e3835907d2 0x2d4078865b0d76 0x97c0c48c070176 0x303616085e09817) (w 0x2d432d8a751815 0x97c0c48c070176 0x2a1c07883c706b2 0x303e2dd85789817))) (q (q (w 0x11045f6c32317d9 0xf1c1ac8c089823 0xd643968c111813 0x196c35d8a87078e) (w 0x301c05d80b501e2 0x11d2608c25f0312 0x2bb40d64c13821e 0x2d2432c81871682)) (q (w 0x93c4e74c158c3a 0xa2460a8a9717fe 0x168c19383331826 0xf1c1ac80b10e6a) (w 0x2ec05a80f10cb6 0xeac12f8189180e 0x304454384311816 0xccc17b49cf820e))))) (q (q (q (q (w 0x30444e7814d08ea 0x2ec05a865b0d16 0xeac12f8189180e 0x2bb40d741899816) (w 0xa940c4465b835a 0x273e19c89f48313 0x27d20c4c1890e1d 0x544014aed802a)) (q (w 0x2ffe1e3811306b2 0x1fec2348015022d 0x2ffa3fdc3af075a 0xebc19c83c51412) (w 0x12e413c4c07875a 0x1ca2608c79b1817 0x262438f4c13855a 0xebc19c89f5182b))) (q (q (w 0xf1407780eb075a 0x305e05e871e81d7 0x99c38f40eb81d6 0x3ac05d83af003a) (w 0x300c5ff40eb8312 0x62460a4bff97aa 0xce45048bfe9807 0x3ac60183ad075e)) (q (w 0x2ffe15488b881d7 0x10f42d7882d064d 0x62460b4c038876 0x62438f40eb81d6) (w 0x2ec1d7801d04ce 0xab438e40eb81d6 0x305600e82668313 0x1c3a60bc14d08e9)))) (q (q (q (w 0x1f143964c1981d6 0xb0458b4c1b87d6 0xce4396869706b6 0x25041894c1d8786) (w 0x1a6c16c8691014a 0x1efc2d7835b064e 0xce460d8c1d0076 0xbcc1e283c3075a)) (q (w 0x267416f4941875e 0x120c2bc826d04ae 0x1cb4079861d1692 0xc941f583c30076) (w 0x213a60dc2f3078a 0x30762d3854705ae 0x1fe260fc5f907c5 0x1d242d3853908aa))) (q (q (w 0x1aa2610c5f50e8e 0xec19c80f30c22 0xeb41d78c1b05e6 0x2212354c3c3078a) (w 0x2bfc45d488583f2 0x1d1c2d3853908aa 0x22ee3a687490bf2 0xd4c1ad8309176a)) (q (w 0x3cc16c832706a2 0xf141e1803b0672 0x1aa43a18c1b05e6 0x1aa61d783ad1282) (w 0x1aa44a0c2a50e3d 0xc4c25a85788d53 0x2ed619283eb160e 0x1a1434686ab0816)))))) (q (q (q (q (q (w 0x27d417b80a50d02 0xf141e1803b0672 0x745c88b3c8d1b 0x1efc1ad8803002a) (w 0x27dc2f24c1b87fe 0x267434982c116ae 0x740d8872d12ce 0xf0c01d868d002a)) (q (w 0xec19c8c1b078a 0x27d2346c3c50786 0x27de01d833901e6 0xc4c2bc86930d41) (w 0x30821f5c32507d6 0x1d0c3a6874b0456 0x6c40d6872d030e 0xf144fb8015003a))) (q (q (w 0x2ac24fbc68d0786 0x740d64ab187fe 0x306e576818713ea 0x1cb452e88bb0e85) (w 0x2cf41a8835306b6 0x27dc1ff80f31836 0xeb41d783390d1a 0x1aa41e283c30076)) (q (w 0x22ee153876e8d1b 0x2c5a4fbc22d0709 0x9bc1f58b3d06b6 0x27d400e81ad04e2) (w 0xec0798c1b15da 0xfae1e283c30672 0x1a2632c868905ed 0x9f41538bbf0f09)))) (q (q (q (w 0x6c4108871f1176 0x3cc57689f5003a 0xf0c01d833907d6 0x2e4418943eb878a) (w 0x1a6c4018691003a 0xf0c01d87bf06b6 0x278c17548bb878a 0x1d0c13e874d0bfa)) (q (w 0x6c4108827d8e3e 0x22ec07989f5003a 0xf141e1803b0672 0x2bb21f5c3eb07fe) (w 0x1be434683eb01e6 0xeb41d783391832 0x1aa41e283c30076 0xc240c187cc87d7))) (q (q (w 0x6bc13882de8307 0x1aa600a8be08d1b 0x24b245dc9530e39 0x304a4a9c71f0806) (w 0x1b2432849e3854a 0x19462ab81510a0e 0xfae1d6895307d5 0x6c2364c0111231)) (q (w 0x2cca48cc0110032 0x2464115821f1052 0x2d4c1ad81f517be 0xf0c5ab82c10bca) (w 0xfac60c872d12ce 0x1d2450b86e69053 0x8ac3a6874312a7 0xfe45ef89190452))))) (q (q (q (q (w 0x3064414872d142f 0x20a612f82a507d6 0x2bb61a9835b0aad 0x2f7210ac2150cd1) (w 0xf141d583c30036 0x2e461f58c19162f 0x99a414c82904be 0x16d41934bbf82b2)) (q (w 0x2f762f285e306b6 0x3cc3e0815f13e9 0xce41e283c30076 0x1c7a5f0c3ad075e) (w 0x5745f048299052 0x9541314be18f82 0x306e29585e49827 0x982610c0911625))) (q (q (w 0xb144b24c2382b2 0x9440ac84ac984b 0x2b1c6128261184f 0x2fc05b82511853) (w 0xf141e1803b17c2 0x57c61348299052 0x13e03f804e984f 0x3cc5f080bf1851)) (q (w 0x1b5c5994be184a2 0x16dc33786990446 0x17942f18bdd06b6 0x249413881870802) (w 0x24640d683ab11ea 0x2f7c008801b0032 0xf0c1e28c1907d6 0xf0c01d8be11052)))) (q (q (q (w 0x121c53e4829878a 0xcba47ac4e50a72 0x2f861c48925871e 0x102c356868705ed) (w 0x1a64350440b8672 0x1641c180908d0f 0x1cca048c1af0ab2 0xcfc28346ad855a)) (q (w 0x101c1ff869a8a0f 0x85611082149853 0x6b2110c4250e85 0x19a410a81eb1626) (w 0xc845fc42158c2e 0xe0c046823297f3 0xe0c4fb85568707 0x27de61081ae8707))) (q (q (w 0x308604685570465 0xeba615c8f30355 0x29e24e7c3ad139e 0x2fe45f34a79830e) (w 0x5743e04c2d8642 0x26244e74c2f817e 0x1ac46164c31985e 0x1c40484c2d85b2)) (q (w 0xd0419a89f68123 0x7cc0fc80911867 0x185c31682d90d4e 0x24261ac6150c4a) (w 0xa346198579096a 0x1a9c61a8a9100fa 0x185c317862d05b2 0x2d240c386150c4a))))))))) (q (q (q (q (q (q (q (q (w 0xe0e03883828123 0xe0c1a083351841 0x1f41468579096a 0x24456781a51522) (w 0xb6436686a70a0e 0x61c339862f0c5a 0x185c32781551692 0x1f60fb807c8123)) (q (w 0x8cc2bc84b50aad 0x694548808d051a 0xcec19e89f7159e 0x2441d589f50666) (w 0x9440ac8a7902aa 0x1f40c386730c9e 0x18bc6168b49167e 0x22c412882610c2e))) (q (q (w 0xafc334407d84a2 0x8a42bc82df051a 0x2c6c53c81530d42 0x193c128880102b2) (w 0x16cc47989f68123 0xc841ae857900e2 0x18745a48a990d42 0x185c31682d90d2a)) (q (w 0x7de19d85d4834b 0x30a457083838756 0x7b433444b58c2e 0x67c2d9880d0a0f) (w 0xc2435081a50af2 0x185c1288159096a 0x2440aa82610c3a 0x185c327861d04a2)))) (q (q (q (w 0x30bc618807d1162 0x3d40798c1904a2 0x9bc0fd866880fb 0x15e20d2c25704da) (w 0x1732136c273051a 0x30645ef44b58aea 0xf141e1807d07d6 0x1cb413e86f88c5f)) (q (w 0x24641088c19142e 0xfac317801b0756 0x20a41e283c300fa 0x304c61789f480fb) (w 0xf141e1803b0752 0x2c4c346427d8802 0x2fc30b8bfd029e 0xf141e1803b013e))) (q (q (w 0x94c16e8bce8c5f 0x187430b899d17fa 0xf0c01d809f017e 0x9f41d783c50c5e) (w 0x6840478ab28c5f 0x70c130880d00e2 0x9442bc86bd051a 0x1e1c1a9835d0d42)) (q (w 0x185c327862d0c3a 0x19ce1e1803b013e 0x15e435e828d179d 0x1e1c33986a104a2) (w 0x2a1430e862f14ea 0x9f41d7809f017e 0xf0c01d83fb0802 0xab439a427d878a))))) (q (q (q (q (w 0x27d4199846e8c5f 0xeb41d5809f017e 0xf141e1803b04fa 0x9f660c882900fa) (w 0x2a141a9833315bd 0xeb41d5846f017e 0xf0c01d827d0806 0x1c9a13ec07d078a)) (q (w 0x1cac391872914e2 0x6c4115892d0ce7 0x30645ef80110032 0x1f420183f91052) (w 0x19ca346c27d07d6 0x1944239467392aa 0x8b459e835306b6 0xf0c0c386730446))) (q (q (w 0x4400c81b1035a 0xfec60c8bdf0002 0x1a3413e83eb0802 0x20a403e840307f2) (w 0x194413e8b908ca3 0x8b6116815084fb 0x3012328cac704f9 0x258c362863f04e2)) (q (w 0x14160e981eb0a0a 0x141411589e31175 0x24ac0d685770ae6 0x4400c81611726) (w 0x30641fd840117be 0x19441f5827d00fa 0xbcc5ef43fb878a 0x9f460c83fb0756)))) (q (q (q (w 0x2c5a13ec65107d6 0x1f460c827d0806 0x2d6203ec65107d6 0xcc0d6427d806e) (w 0x9f613e83c70072 0xfae2ff86010e65 0x23a42af84670d2d 0xebc5048bbf0672)) (q (w 0xfee1158bdb075a 0x2eca282c33b0abd 0x2f6c1f48697067e 0x237428283268ca3) (w 0x157c19d88e88a0b 0x9f40ac82e508d6 0x8ac5ed8505150a 0xb921fdc43107f6))) (q (q (w 0x8ac1fd83ab08d2 0x19ce156873c87f7 0x200a053c0f3014d 0x282419c840b086a) (w 0x102e61783ad075e 0x1a3635d8c2d0881 0x20a613b81871691 0x1af2192c32517d9)) (q (w 0x130434f8579051a 0x1a3245dc251101a 0x1a3605b8a85064a 0x12b416285b7051d) (w 0x4a4130825102b2 0x1914128868d0876 0x1f420580b7000e 0x1e1288a97185e)))))) (q (q (q (q (q (w 0x22ec138819f05bd 0x29e41898531078e 0x1a541fd880102b2 0x10d421884370db2) (w 0x2a5c617840b150a 0xf0441443fb84a2 0x14c6156872c895b 0xb4c346c5391689)) (q (w 0x1e1439d87810efa 0x67c2ad89690a62 0xa3429b8261101a 0x15e42d686bd038a) (w 0xa3636c82510d3e 0x14d447e822d0abd 0x61c59f84c103f2 0xcec1fd84ad051a))) (q (q (w 0x2cc453a83ab0666 0x1c21a84370862 0x184430b86d90c96 0x306420580b7150a) (w 0x94454b8c2f00fa 0x2ce2003c2511162 0x8b62d384870a72 0x173c281869d0d8d)) (q (w 0x61c260428d8af2 0x20340f689f687f7 0x5640388a9102fe 0x984308862b04a2) (w 0xfec34f85790b66 0xd841af809102aa 0x101c614835906aa 0x185c30e8a850806)))) (q (q (q (w 0x1b7405b86110c96 0x2466178251152e 0x1b745428c2f0649 0xc9a192c251152e) (w 0xc8417b440b83ee 0x2441d583250816 0x306436e8a850d16 0x2a5c617800700fa)) (q (w 0x1e12888b104a2 0x196a048c3e30dfd 0xf1c01980390d12 0x4401800106b2) (w 0x102e00d8802864b 0x1c7a256c58d0945 0x156e3a584c18566 0x151c564462b800e))) (q (q (w 0x1394251465b8b4e 0x1af607988ea8d13 0xf1a363c2591696 0x540d6831304de) (w 0x1b1c2bc82d9003a 0x6b2414c43d0d42 0x2b9416c801d002a 0x23ae00d8b489177)) (q (w 0xc4a479c22b0abd 0x25642f6492b830e 0xfec25f85210aee 0x2bec1e34955830e) (w 0xb0435e8c0892c7 0x285e00d8afb13c7 0xc4a344c4870d11 0x17243154a798d26))))) (q (q (q (q (w 0x95c136462b833a 0x256e4ad857884db 0x2ace57286c90181 0x5fc050895b0d79) (w 0x19f400d88bb05b2 0x256e0fb840a8cfb 0x2cf20b4c1d702d1 0x88c5994adf86b2)) (q (w 0x9ac48c8b0d0bc2 0x1b1c2bc8ae904ae 0x1a740c2817f0dae 0x30a431b8ab30d32) (w 0x1c60185af080e 0x67403e83e901d6 0x1b1e2d9891a8447 0x10d4201895b14d1))) (q (q (w 0x246e0ce807d0862 0x1c4adc9390e3d 0x61c4144ab3833a 0x80a414c8bb0d22) (w 0x17f404848bb8bfa 0x1a641928828961b 0x10ec0038c031852 0x16bc0ce807d087a)) (q (w 0x7dc56d4829880e 0xf1c1ac8ada83ef 0x246c4cd81f69673 0x6c57d83c706b2) (w 0x67403e80070756 0x1c57d8b3883ef 0x67403e83e91236 0x26725a5c1f7080e)))) (q (q (q (w 0xb842d981530ca6 0xa361378271051a 0x61c5588359078e 0x84c10f82290456) (w 0x101c5a589190d92 0x674075807d03ee 0xeaa0fbc91b1566 0x10f450b8b570446)) (q (w 0x674003807d03ee 0x54c17241f79566 0x19dc34182f68447 0x246e15f866c8d07) (w 0x3cc0038325139d 0x20a456d8359078e 0x101c5578a09075e 0x67403e81f7075a))) (q (q (w 0x87c114828c864b 0x7400a81b1035a 0xf1c1fd8a5d064a 0x2b6c1ac835506be) (w 0x2abc50483af1052 0x7dc55983ad080e 0x6b60ce80eb00fa 0x7de1d6840b0755)) (q (w 0x6b60d6862b0e95 0x2cf40c1894b0f99 0x9f459783c706b2 0x17542d984970a02) (w 0x1c03e899b0ba2 0xbcc4a2819d01d6 0xa361d681ad0756 0x23ba192c033035d))))))) (q (q (q (q (q (q (w 0x6045f7462b8b96 0x199c30d899d06b2 0x30457486310c6a 0x126c2b985ce8303) (w 0x1c142fc80908ccf 0x12342e940918e12 0x2c241f6843b0cfa 0x145728187167a)) (q (w 0x6b41d583ad128a 0x19f60ce807d06b2 0x9e40ad8507035d 0x61413e803704ae) (w 0x3045748633152e 0xbcc57d83c70cfa 0x3ac00383ad0756 0x2b6a283c1ad033a))) (q (q (w 0x61c56f467d9502 0x140798ae5078e 0x1f41f481ad128a 0x8540d24829833a) (w 0x1234280862b0d8e 0xd7c1e386670c2e 0x185c614835906c2 0x674075807d04fa)) (q (w 0x6b417985071052 0x18ae2ba85ce834b 0x5544fb81ed04e6 0x1c41aa836102fe) (w 0x18b43278c290cd2 0x100c4a2807d0c2e 0x141c414819d01d6 0x1b1c24b815b05e6)))) (q (q (q (w 0x1c60d681a50922 0xf1c13c83590cf9 0x56c03880f5030a 0x100c0d68945034a) (w 0x67403e850707d2 0x1f433e8bfa80e3 0x6960d68945033a 0x194c046c1550119)) (q (w 0x8ca0aac66d1252 0x18fc33a864b011a 0x55414780a30c8a 0xd541b083c704e2) (w 0x1b240bf81a506b2 0x2ba4008801702c2 0x140427a85770906 0x127c24e827d0b96))) (q (q (w 0xfa420180eb000e 0x141c414819d00fa 0x5e0d68071075e 0x3041e387e50c61) (w 0xebc00b801915f6 0x141c1f4882900e2 0x674075800700fa 0x30aa00bc1ad128a)) (q (w 0x123428086c7042a 0x1c624b827d0c2e 0xd7c0bf82bf03f5 0x30a4334899d06c2) (w 0x2ce2046c6170c3a 0x1b1c04680f513c6 0x1c4333815b0922 0x6b44a280eb05e6))))) (q (q (q (q (w 0x1f41f48403002e 0x1c61468829033a 0x193432088f10cc9 0xf1c13882e102a6) (w 0x84c11481a506b2 0x120c57481610d92 0x1c24e827d0aee 0xfa4201801701d6)) (q (w 0xebc414819d00fa 0x13d428085cb00e2 0x602046c28d035a 0x23400c848f04ae) (w 0x251400380eb0a02 0x67403e83e9002e 0x1c41d7828d1052 0x6b40388983035a))) (q (q (w 0x1c615986f4802f 0x1c38f80171259 0x220c3924007833a 0x1f61598720802f) (w 0x2d41778beb064d 0x2364e983ad0756 0x2394336826b1109 0x187412b85d30a02)) (q (w 0x3c4241830f0af2 0x17f42fd876c8147 0x55654b8b1081d7 0x29a4557825105de) (w 0x2a5a0b0c7070dea 0xf1c0468b3d10ba 0x3c405e8729128a 0x10c421a81610ff6)))) (q (q (q (w 0x104c197408d9272 0x1c140488aff0a7e 0xd5422041618dfe 0x58427a8557173e) (w 0x14841d68a850d76 0x17f412885ed152e 0x1c1c37f86f505a6 0x58621783bf074e)) (q (w 0x17b442b80a3002d 0x2b6c16985fd07da 0xbbc1ac87290e42 0xeac50580bd016a) (w 0x10bc0b089d3075a 0x1bda00bc08d1272 0x1c22046c71d1402 0x5c051c72b1402))) (q (q (w 0x2a5a00bc939011a 0x17ec3a4408d84a2 0x1d2a0b0c42f0406 0x5520b0c161122e) (w 0x1ebc38c8251128a 0x5c00381610502 0x5561d68431086a 0x242a075c0eb0405)) (q (w 0x13d45cf8adb06aa 0xeac177874b02c3 0x3ae0aa842f01d6 0x1c0aac2810e1d) (w 0x5e396801701d6 0xb2a075c08d1509 0x606302824b0546 0x26a200bc0170e99)))))) (q (q (q (q (q (w 0x6960b884eb0b46 0x17ec2f685411101 0xcec5a141ad85a6 0x17442ea81e90b66) (w 0x153458a42039102 0x1c10ac251011a 0x1bd405b87070dea 0x6b2119c017054a)) (q (w 0x266c10141ad885e 0x282c1ac81ad0e4e 0x8cc05e87290756 0x6b61d682a50146) (w 0xa9438580b70429 0x5c0038719075a 0x3e4034800c802f 0xf8408f8125007e))) (q (q (w 0x542101c0b1074e 0x7442824215843a 0x2341308a85162a 0x87605b800704a2) (w 0xa041df84650405 0xf82101c1ad002e 0xf1c073811f1176 0xfb419d8adb06b2)) (q (w 0xe9c1d585d10baa 0x8ce2178281077e 0x10bc11988bb0edd 0x5c05882030502) (w 0x14342534017835a 0x1d320d6c4eb02da 0x5e39683ad002e 0x80e32782150cd1)))) (q (q (q (w 0x85619083230881 0x5a119c3a71801 0xa6c3e34017855a 0x9ae14085f70fa2) (w 0xbaa146c0070e1d 0x1cb2191c2cd0f8e 0xb5c5094017802e 0x185c07a893c891b)) (q (w 0x127615f86bd05c6 0x14163a588df0cd9 0x1412283cc170df1 0x6c24e82e10576) (w 0xeac1998699075a 0x141c199846b1662 0x12761d58431086a 0x102c2bc89430b75))) (q (q (w 0xaec0c784b70cda 0x96435e8ae5057e 0x18cc32f80c1000a 0x10c421a8b310d32) (w 0xbbc3a2440b8036 0x141e039802e8a0b 0x3ac57d840b078d 0x6c2188435064e)) (q (w 0x1d2a205c1070756 0xeac205833b0baa 0x5c24e83ad000e 0x127601b83c68817) (w 0x2d45d1811505b2 0x15d413045cb829a 0xafc15d8a928ba7 0xf1c3d0827711d6))))) (q (q (q (q (w 0x19062e887068c7f 0x18fe12880b70c7d 0x305c2e58333064d 0x19161d683ab0036) (w 0x2b6a325c35912c5 0x6c32546539336 0x192e32983ad0756 0x2c52329c4e71499)) (q (w 0x17542a68261092e 0xeb405b808d04a2 0x1c32586678756 0xb7a1c1c3830816) (w 0x102e1308b1503a2 0xafc325c4b7031d 0x19d61e0827504ee 0x1c821c1c3830e95))) (q (q (w 0x175233ec6ff017a 0x190437a8575174e 0x1ebe2e985d08c83 0x10c432247e5892e) (w 0xacc1c14645886a 0x13ac28484a69053 0x19d415d8c0e9107 0x1405086bd078e)) (q (w 0x2852050c0c115f6 0x191437c467585ae 0x1b6c1a3847c8c8b 0x17d41f148858bae) (w 0x10bc1df83a7084a 0xeb405186450cfa 0x28e1c180171052 0x19162d382d715e9)))) (q (q (q (w 0x161c2f882d7101d 0x3ac05048bb8b7a 0x1a6419386330cbe 0x141421884351662) (w 0xeac00d85c9000e 0xe0c0518107075a 0x39c31f4505802e 0xa0c38589d1011a)) (q (w 0x2c416d83bf074e 0xa840e648e588ca 0x1d242f981ad0cea 0x23410e863f01ce) (w 0x10bc00388e50e3e 0x10d41d683ab05da 0xe0c41480a30862 0x5e2828489002e))) (q (q (w 0xd641af82cf031d 0x16ec56d81c504da 0x28e330857907da 0x1c051849104c1) (w 0x1aec10a83830b92 0x6c046861d01d6 0x9441d680b70756 0x1aec10a82f7002e)) (q (w 0x6c38f80eb0d16 0x5c41483ad0756 0x155c10d8536802f 0x5e00b874c8147) (w 0x7162de8645101d 0x2ec08a8bad0819 0x876383821581e2 0x172a10ac2150ded)))))))) (q (q (q (q (q (q (q (w 0xa9c10a86f90176 0x11a420183e9043a 0x5c21a8a750802 0xa94050873a842b) (w 0x3e407e800d001e 0x2c41df871915d6 0xe9c10a82b3020e 0x1a642018465000e)) (q (w 0x18dc331840107d2 0x28621a801714ea 0x100c15987fb0e0d 0x81c00f4215802e) (w 0xb5c04381450402 0xbc41e813700e6 0x3f4006806902de 0x9fc06a8aeb01f2))) (q (q (w 0xbb410a82b30e32 0xefc1d380a1075e 0x100c232842f000e 0x282c37c401f802e) (w 0x101c1f48adb06b2 0x28c3284087802e 0x307c35f8beb0f02 0x110439d86b50d76)) (q (w 0xfe421783bf054a 0xcd419f876f0e0e 0x2ec05a83e90d2e 0xd6434b8339075e) (w 0xe9c04387071416 0x7c159801707d2 0x2b6c203892c810f 0x7e00f801707d2)))) (q (q (q (w 0x18c006812d0111 0x9fc08d806900d6 0x39c1a880d5051a 0x7c2178359078e) (w 0x5c4329401f810e 0x101c56d40878b46 0xd6400b83e90806 0xaa419140899416)) (q (w 0x1eaa050c5fd0532 0x1c7a051c0d3018e 0x204049401f803e 0x14e02981148403) (w 0x81e00b84030e85 0x185c35e812b014d 0x3ac13283af003a 0x29e324808d04a2))) (q (q (w 0x10d42008b3114ea 0x4ae00f801707d2 0x85614580f1180d 0xeba097c12f0399) (w 0x110419c86bb150a 0x1aaa10ec3e915b6 0x8745fc86b1014e 0x4ac053c08d07d2)) (q (w 0x4ae00f8017040e 0x2c52103c65502cd 0x2c3437b421d816e 0x11941fc83bf074e) (w 0x1cb414080a08517 0x5c044828b0533 0xa2e146812b085e 0x5845ed82271629))))) (q (q (q (q (w 0xc8e247898282c3 0xe0e0ea81d1011d 0x5844a98323162a 0x2fc308862300ba) (w 0x1b741308a8d01e6 0xd641aa8361078e 0x101c0448adb0516 0x5c1f483f9000e)) (q (w 0x944046812b08ca 0x192c2bc4089803e 0x5c04480a682c3 0x1d3400f812b08ca) (w 0x7e58b83ac802f 0x22600b8a870df1 0x2742053c107003d 0xefc1d383ad0162))) (q (q (w 0xa041e280e708ca 0x100c135874a8257 0x5c044828d0256 0xa2e22d89a08257) (w 0x762095c12b0e59 0x19a427c8163044e 0x120c03785790b72 0x94431683871396)) (q (w 0x27d43538b49064e 0x2a1419983530c2e 0x7c0a7809f0036 0x11c41d6846f0756) (w 0x7e1e283c30076 0xefc38c8bc10e51 0xacc385406f81ce 0x1c7c2328bc083b3)))) (q (q (q (w 0x100c232806f03b2 0x39c083801f000e 0x2240958017078a 0x47200fc3a7077e) (w 0x53c1f086e700d6 0x2c405f861717fa 0xefc1d380f30dba 0xf1401d80e708ca)) (q (w 0x5c095801f0786 0x82200fc28d0112 0x2f04388406f825a 0x1ba095c3bf074e) (w 0x1a4073800d08aa 0xfe4073811b00c6 0x1c3a0ecc28d01aa 0x1c09581d904fe))) (q (q (w 0x1c7c05383c501ce 0x22600b801f0112 0x273a053c01f0e85 0x95400e85cf092e) (w 0x98c13383af0aea 0x74404782228257 0xd7458a805d03aa 0x2a34614832306a6)) (q (w 0x1934128866704c2 0x2fc30a86170c4a 0x41c003812b013e 0x19d4440412b8076) (w 0xcec17b41d588aa 0x97c1d586410baa 0x13f457641d98b92 0x30a4191809102ce)))))) (q (q (q (q (q (w 0x76413083f90752 0x7c00383bf074e 0x2a1c053825108aa 0x1954542868b0c2e) (w 0xf0c01d80bf0c22 0x5c04483c501e6 0x76633a880e8123 0x39c04887070bea)) (q (w 0x2a1c1e280a708aa 0x2241288263002e 0x1c342fe81d48123 0x1c1e280e70532) (w 0x7560538091002e 0x7620a9c08f02a5 0x20320ecc5f508aa 0x88e29b8ae7057e))) (q (q (w 0x39c09581d90e95 0x7541e280a70786 0x24400f8089002e 0x86c17140178e9a) (w 0x7a4407401f857e 0x2460f8818e8113 0x126a053cae50d7a 0xb1c0b0412b89e6)) (q (w 0x58613a82770bb6 0x1ba0eac06315ed 0x1f1c165406f81f2 0x180c0ecc2ab0536) (w 0xf5427585688537 0x1942191c7270e46 0xbc429983ab044e 0x185433286d91806)))) (q (q (q (w 0x63c32e86630cd6 0x12e40fa8257007a 0xf1c3cd827504f2 0x1af421e843b086e) (w 0xbc600380170582 0x7d40c78a790cc1 0x17945a9835b0972 0xf0c01d80070582)) (q (w 0xb621aec017078a 0xb921b0c0b50176 0x3c437c43d583a2 0x321f6c95b05e2) (w 0xfe408d806300de 0x3c13f801b0756 0x32206c0e715f6 0xbcc3a284c703aa))) (q (q (w 0xce419382d9001e 0x10bc20683ad075e 0xb0435e828d04fe 0xfb44ad82f101ea) (w 0x35400b843b087a 0x120c4b642f187da 0x256c178835c87db 0x2c408d42f18e3e)) (q (w 0x178459982de881b 0x123e1c4847c8883 0x248c16f44918bfe 0x181412588208a0b) (w 0x172e007800c8b73 0x2dc05f86171851 0x12b2312c3af0756 0x27a427585090b36))))) (q (q (q (q (w 0x18b660a89ce895b 0x1cb431fc2ad0e95 0x1926031800c8c83 0xd6c2ae8a330bc9) (w 0x12dc189464b86a6 0x19842ed86930af2 0xf040b0827704ea 0x54c1714161887a)) (q (w 0x54e160890703e6 0x54c0c783ed0815 0x193c311865d00ba 0x184430a83350682) (w 0x189405f86970c2e 0x9441608813075e 0x3cc21e843b151a 0x9440468161078e))) (q (q (w 0x54e1788007002e 0x63e12885af14fd 0xf1c07981530c82 0x944003843d02c2) (w 0x11941788017011a 0x192c3124341820e 0x16e423b874b0e92 0x1a4006806f0536)) (q (w 0xa04512840d03aa 0x2a341d780b10e5a 0xf0c1ae83c501ce 0xbc400b808d0682) (w 0x8cc383434187f2 0x54c07986f7031e 0x10f40b08a0b078e 0x5c00383bf085e)))) (q (q (q (w 0x1194178808d04a2 0x1efc1ad862482a7 0x8cc198879c82c3 0x5845fc87070d2e) (w 0x3ac34a86b1176a 0x23412883bf075e 0x1bdc54683c308ca 0xd040a98a8706ba)) (q (w 0x1d0a0a9c2f1002e 0x5860a98017086e 0x63e399828113a1 0x19a40a8838304c1) (w 0x1f3c16382c508e6 0x100453a8bdd06a6 0x8ce32783c304a2 0x174119818f0cf9))) (q (q (w 0x3ac30b86110c46 0x3cc36e80b1017e 0x2a1c1ae83c501ce 0xefc1d3815302c2) (w 0x5c046825f000e 0xb04205415385e2 0xc9c177864104a2 0x1c21d843d1806)) (q (w 0x23407583ab002e 0xbc40a983ad016e 0x586140829a800f 0x63e0c7872d0e96) (w 0x63c37b82ad0e0d 0x2aea0c7c0b1074e 0x2a6417b83270906 0x63c23783530666))))))) (q (q (q (q (q (q (w 0xd741e280e70f52 0x1a2c34a80070786 0xeac1d680bf01d6 0x9441df81531402) (w 0xa341788017011a 0x129c0f3802e800f 0xbe0b68516802f 0x12420a9c53d0989)) (q (w 0x1154442418f88a6 0x27a2119c5bd0bea 0x13ac252428d8bfe 0x7f414f429b8a12) (w 0x215a178c1bb037e 0xd2c28e43419076 0x2a9c2524353894a 0x1b6c45085d686bb))) (q (q (w 0xbc60b882f08707 0x2a9a1f6c03d1691 0xae25484a50056 0x2d0a23bc1e90399) (w 0x77c165451789f6 0x157c1ab85588597 0x152e2a585f08bb7 0x2b22312c9ad1189)) (q (w 0xc8a325c5450b4e 0xa8440789c50a82 0x1412150c54f0b92 0x14841cd43238586) (w 0x51c10685f08a0b 0x193600e83ae841b 0xf1413b835907d9 0x7f40cd4651878e)))) (q (q (q (w 0x199e0df81bb0cbb 0x1f3234ac17d04ed 0x186234bc40707fe 0x5243f6461985aa) (w 0x1aae1c784808d4f 0x11ea206c0510819 0x4c409c46b588aa 0x1c2e1878ad88d7f)) (q (w 0x141238cc18d0ff9 0x2d940b34505860e 0x1f1e15d891a8f3b 0x2fa2316c62d075d) (w 0x57461347cf81de 0x1fee15582cc8fdb 0x16f42f4837311a9 0x15a428882cc86e7))) (q (q (w 0x91e1238539069e 0x1c4a3fec59b1479 0x22fc38747139146 0x76614081d89053) (w 0x131241dc54713d9 0xb3441d48858a8e 0xeba155c8b50556 0xb3600387c1092a)) (q (w 0x12563ba84d70ee5 0x14f62b4853d1169 0x169c0e6882f1109 0x8fe11f88789077) (w 0x162442c4d5129d 0x26fc4074059829e 0x7f42b548a18b7a 0x23ae0be850491cb))))) (q (q (q (q (w 0x27f23dcc2d50f71 0x10b42eb48ef89ca 0x1634541442d8a2a 0x1fb413048f18bae) (w 0x246e19b88e89217 0x203a494c0550229 0x77c255492d983a 0x24f62928b6c9273)) (q (w 0x25aa4a5c3d916a9 0x17d44c8494f8672 0x258e13f8b5c92a7 0x10b214dc59b0535) (w 0x1184158442d8b36 0x25ae26d8b408563 0x2df2123c5fb048d 0x9ec0c0496d889e))) (q (q (w 0x22862f988a08303 0x2ffa4c8c18b159d 0x1405349a185a6 0xa862f982a0814f) (w 0x25b24d4c355172d 0x31c037496d87ba 0x26862fd89a080df 0x2a2a150c2b30541)) (q (w 0x27ba4d6c8d50cb6 0xd9426149bf80ca 0x278e1608b3493a7 0x27b629485231691) (w 0xa7a4f7caa10a65 0x6aa4fbc5f3183a 0x4c40a149fd89b2 0x118c16b854a9413)))) (q (q (q (w 0x282c1f682788a97 0xfb635e80bb01e2 0x1c3a509cb0f1025 0x136c38b4a158d82) (w 0x138c3b64a1789ae 0x28540034a338e22 0x2d4c47585e4947b 0xc0a475c437100e)) (q (w 0xb044754a4d8686 0x29e62f9874c91d7 0x14242cd81df11dd 0xacc54141df947a) (w 0x1c267848703be 0x2b1451e85090b36 0x10f41f641df800e 0xfb654380f1180e))) (q (q (w 0x77e00381df1051 0x116c4e288151075 0x14e450c82d514fa 0x28f62de85f3069e) (w 0x77c00384cf0e9a 0x73428886de94ff 0xd3c51582d5138a 0x161c0ef874d0be6)) (q (w 0x134c3bf42d594fe 0x134c3a345118ef2 0x1d14515c0070dbf 0x23ac39042d585aa) (w 0x2fc0448b0e94ff 0x204c166808d0d7a 0x12bc0ef819d0582 0x1d1438f853105aa)))))) (q (q (q (q (q (w 0x2002166c7451456 0x28ae47782d582ae 0x1caa546c59b0a12 0x14c451e8a8d14fe) (w 0x133c16681df090e 0x142453d4a3d800e 0xb340ef8a3d0bfe 0x1e1c0758a74947b)) (q (w 0xeac1fc8a710efe 0x1e1e51e82cd075e 0x1e1c17682d51105 0xa6a16ac2cd03be) (w 0x161c450429b96d6 0xb543b882510536 0x15c214dc1df059a 0xb5617282111046))) (q (q (w 0x122414d82a10e55 0x220a14dc1df059a 0xebc176826702ae 0x12c41e142a183be) (w 0x944046840a8963 0xa8615080b70582 0xb3424481df033a 0xa6e38f85310536)) (q (w 0x10442108953065d 0x1d341108a708823 0xa8414d8465059a 0x12240ef819d0a62) (w 0x1c0a110c71f059a 0x88214dc70109a6 0x1b7c3a242218566 0xb3644e84948543)))) (q (q (q (w 0x10861108af3000d 0x194a24ac4d70e8d 0x166c1d782ed16ee 0x1d22329c42103be) (w 0x2245094495892a 0x12bc0ce808d0e9a 0x2fc05b853103be 0x72c40740898ca6)) (q (w 0x121c01780891076 0x1c267842103be 0x135c3a440898e3e 0x1c04484948397) (w 0x1f6a044c2b30442 0x3bc1e241df8742 0x10860f287a28443 0x1cfa329c2ad0e19))) (q (q (w 0x84c4cf47878112 0x4ec1c580948fb7 0x57430e40958262 0x208e04181468277) (w 0x220e0eb81d10abd 0x2276243817310a9 0x252450c0371691 0x10ec1f7409580e6)) (q (w 0x17d422a89ac87df 0x98a4cfc5bd0b4e 0x2d1c50549ad84a6 0x2904078879b0a42) (w 0x1b7438f4a1381e2 0xf561ea8266947b 0xd9c107812f0289 0xf41e4412f86d2))))) (q (q (q (q (w 0x204a1b3c0f504ee 0x13324efca5713be 0xbe41974a4186d2 0x29ee216832e94eb) (w 0x1cb2494c0ef1251 0x20fa53fc0f114ae 0x2a3621585bf073e 0x2a4253fca7f0e3d)) (q (w 0x29fa548c15f02b2 0x9445484a7f855a 0x16744cf874c9523 0x8dc107499f8856) (w 0x2a442a380810e22 0x5243758261101e 0x2cd415f82bb0572 0x944078827702fa))) (q (q (w 0x187458d8b0e9523 0xafc5488115175a 0x1dc43998b3504ee 0x12bc0788251133e) (w 0x28f453f80b30172 0x17d4496499f855a 0x2244cf875b0ea2 0x2eb4587499f94fe)) (q (w 0x29fe08a8277057e 0x8dc04082d7041d 0x2a4640785470326 0xf141e384351141) (w 0x2e4078814d022a 0xab4257872d0166 0x24b2450ca3d133e 0x228438f499f8be6)))) (q (q (q (w 0x8ac10d8b0e9143 0x295c527881301ea 0x28f621d83c48437 0x277e334865f13bd) (w 0x30a549c8a10df1 0x98254cc6110c62 0x201a550ca990032 0x1fa42f2817d0a0a)) (q (w 0x2032553c2c1086e 0x23ca558c2c702fe 0x175c24084f306f2 0x2aee06b8a929567) (w 0x2b3e06580db0019 0x279c08e80230019 0x2b661ef88af0742 0x1e7c08f86030505))) (q (q (w 0x18c44d84f10942 0x279c20e811d15b2 0xf7c45785930b12 0x1eaa250ca931576) (w 0x2902065c0cb01b6 0x94413b832f02fa 0x10bc18384790686 0x107407383c5078e)) (q (w 0xe7c2c9858913ce 0x2a4c06583df115e 0x86a065c71f0942 0x94436e82610032) (w 0x242210dca5701e6 0xa040ea44a181ea 0x32e06587428b27 0x120455c832b1249)))))))))) (q (q (q (w 0xcae2ff83df083a 0x22c2240ca930196 0x1eae0af879f90ea 0x262435c80b11195) (w 0x21c413348758b3a 0x265a438c15f0d72 0x2a8436e489b8cde 0x295c35e80f504a2)) (q (w 0x2a4c08380890582 0x1da428488ee9197 0x1c4413088b102ae 0x232c1f5873303b2) (w 0x1dc42ce8a9304a2 0x2a4a0ecc0cb0902 0x32c0ec87210656 0x23ba0ecc7870197))) (w 0x12bc10d43eb8b36 0x94459689de8437 0x259c257880f03d2 0x1e1e21b821b0eea)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,6980034645),(11,5111761501465224958596606862622853),(15,62126769430560),(18,1955562061586669551620),(20,810742502202318997),(21,73753035317191154599231637),(22,121510263562405),(23,9335097462319832473769),(31,972878684850651271),(39,7305658333200229924999),(41,144128933447737351),(44,653661659592031801468912713732),(55,122060555886739),(56,139098421887000),(61,108313439240333),(62,139103254085684),(67,1040457421158785193),(68,16979255381),(70,5838905351),(72,10847144917140509089798),(74,8301732974134400450693),(75,1085481321462112396),(80,1148541612991119529),(81,10268893333),(83,1324114371378741267),(98,3099287203109908037636),(101,76776124638478873618284631),(102,14429888659),(104,1026939476591943827),(111,12147925126),(117,1842020082055028757),(144,7969880750134456926341),(149,1067410293070250020),(151,63174011882691587900489870),(157,14942101413027458990086),(159,855780146803818641),(169,74357830281905344559308966),(170,106115288473640),(176,1139534413736255641),(180,10773389486384832880644),(192,1085491218207908009),(193,2089311044680134223620899460161575),(196,139100301033524),(199,1139543211977179343),(209,8412530502476195242009),(210,72846230123373860933148820),(214,1085493417432424617),(226,140204712976606),(227,4648867771589467684908),(229,16106987623),(234,828755250437587079),(236,9372085527155850346583),(237,1148541614467588280),(238,9445818464106941382829),(239,959364587232329875),(243,138554573168781),(249,3355828239),(251,3689763195391356551244),(255,77380144857966262831538351),(256,792729751416569992),(257,980482665629869768148489871384),(259,14315123785353289572356),(260,999920073891299476),(262,631424986976148929156377723030),(266,47834460266516),(269,8522967781334734872629),(270,247613699486322941836308684806),(272,51682885181447),(273,110621361574200783258787893),(274,35737148063761),(278,1148550411634647206),(281,77078356151944172697034972),(287,1085481871150817416),(288,8560158544446727987336),(291,9408979020804318355649),(292,8892267487367984693388),(309,1148557006153785497),(310,6577152038),(318,468422192754098183),(325,17114587340),(326,9335178533710396661980),(330,9371945894126522908814),(332,1148541611380252736),(333,1035953268822188056),(335,16980025518),(336,15436906601),(341,140204712976577),(344,1148557009375387829),(350,1819524072808636460),(357,1153027619828400293),(358,131956832239721),(359,495453140528439366),(360,46733204037657),(362,633898146602654573393074462752),(364,224851335888900),(376,76473118411300978417803400),(378,117110136283270),(395,74357129229057803783684231),(401,69827176177711),(402,3837138962656239214599),(403,224306412503116),(405,1139543211977121945),(416,37783101313563761207640132),(423,1148557009375518910),(425,5111771407403501709985382514655396),(430,604184865318429938479120285828),(432,1842018978516606982),(433,38387453479846891496267846),(435,51682885386247),(441,9445881522749001294014),(447,563003284902903825),(449,5192923331761572848961158962184408),(453,123709689569425),(456,53332622811168),(457,1085480221950484616),(459,72543814246061062355009672),(460,131956429430928),(461,1071984270166769830),(474,990910679573102740),(478,9261364524272049627284),(485,633902377916805766566206816407),(487,999917878962077846),(490,292763115857379348),(497,77379554490089514397761688),(501,9335137998565105508516),(502,38387158358963310243069977),(503,572007736318550042),(509,495453140528185385),(517,247607655189279776114624053254),(518,828746454142197769),(520,9408979023553701355741),(528,9445881522747256512685),(534,1153060609606852813),(544,906210496653181138926179983422),(545,12913288357382778961998),(571,12483657775),(576,76473081499814375340114007),(578,213861857525859),(582,1153061708514443439),(583,9445818456959444811983),(584,9335137992517187502287),(586,16108011625),(590,47830232276999),(592,47832111587335),(595,1062977070777794724),(598,77380587593330983257538729),(600,499957289911566423),(602,68726725247027),(608,2072628),(611,1031423831812808851),(613,60480052568105),(616,572019281996062790),(642,1044962118283944007),(643,7231862348606625349765),(648,1144040764491153513),(651,37783101318059662709833774),(655,77078319244940828349309135),(664,2072640),(670,633901773564598946642567635120),(673,77380144848956864486310063),(677,1148555360443424943),(678,563000534513369133),(685,1015860),(691,77380144857964065217847501),(703,1022418282630906004),(712,9261364504478491115668),(713,869287647083921543),(715,9002961468658854166676),(732,1085491218207932585),(733,14905536733288342437946),(741,9798991877),(745,8254824484),(749,508966138500735024),(750,572018181947047958),(758,1153061708313116862),(759,968391031027835033),(776,213856219611140),(777,122058542596243),(778,216055242866692),(779,218254266122244),(780,140202632241302),(781,213858904293420),(782,222652312633348),(783,3837377660034230853670),(784,4169419059958408093734),(786,9445881518900375175340),(787,3252489),(788,3350793),(789,8389492787),(790,3689731649848637276166),(791,139103522553920),(793,3252501),(794,3318037),(795,3350805),(796,3172948079714691497988),(797,3252503),(798,25994192743172843956649988),(799,1581180),(800,1015872),(802,1148555359436914863),(803,3318043),(804,761192459464155268),(805,9408979015306290381007),(806,46731727372293),(808,3763527631693596999684),(809,139099495727144),(811,3252517),(813,9408979015306290380975),(814,126455716831366),(815,3252519),(817,3350823),(818,216057927548972),(819,70126183868677649702387846),(820,217707194990636),(821,216060075294796),(822,222105241501740),(823,224854020571180),(824,167679415926828),(825,139654956302400),(826,1153061707238989974),(829,53330676416537),(830,8264952076524132671509),(831,3984965149812410720297),(833,1436703261813415940),(834,3252549),(835,3763586205431351590988),(836,9003096605238333579460),(838,9445881521099398504638),(840,3252551),(841,3318087),(842,11207589910),(843,37782363340203724858834988),(844,222657145061452),(845,217709342736460),(846,218259904036963),(847,224307217989731),(848,222108194734179),(850,3318097),(851,62126769250321),(852,468412297619251205),(853,9445818456959310561485),(854,139103254085696),(855,3318109),(858,1153061707440685272),(859,3318111),(860,468429891147571241),(862,5838979091),(863,120960977109132),(864,15301681193),(865,1148538315999994054),(867,8389410875),(868,468396903785209861),(869,2990417),(872,15101305038),(873,1955562061588078952454),(874,140202833862860),(877,633901773896676373164203933900),(878,434196),(879,15435898981),(880,8855473082259450224692),(881,15301746793),(901,31133160660864922755940356),(905,131956697530473),(908,31131979884579026288918532),(963,42041703717000052488958258207227551784),(964,382835107532316694),(965,69827377741886),(966,5704687641),(967,9408812373322977894598),(968,468430990793293846),(969,47830903496724),(970,572024230469492798),(971,1153061708313116883),(972,1135039062794535017),(973,69826370846742),(974,30225285519868054475153412),(975,3984965149811403989028),(976,4161183766),(977,9445881522748330311893),(978,9408839395470833500310),(979,140202162692249),(980,8523849820),(981,486445941139087401),(982,10268893316),(983,68725651185700),(984,8302025742199402438809),(985,77077913186856835860447374),(986,192970331111500),(987,9408852909568586088641),(988,17114325164),(989,119307280056404),(990,119307280056406),(991,69827377872990),(992,3557064724),(993,69827377872958),(994,69827176415297),(995,222105711403052),(996,117108257234996),(997,84122639433780),(998,3320765255823988736044),(999,56630687506439),(1000,1153061705292906672),(1001,990910129817165977),(1002,1080989269122424916),(1003,1080989265095893016),(1004,69823350833184),(1005,571992889958408224),(1006,1013428677844189334),(1007,69825498669118),(1008,572019281996005438),(1009,122060488753294),(1010,4612176966318283071541),(1011,127007486173270),(1012,69823350849574),(1013,10268876934),(1014,38385534833790349327089670),(1015,972878684850552965),(1016,74357940935341591244529842),(1017,201766424133708),(1018,33854018585810625662386222),(1019,572010484829003801),(1020,9445881522749001547998),(1021,140204712665279),(1022,9335137996365948010660),(1023,623995533130310267332200071364),(1024,434212),(1025,3689754181594427990020),(1026,4612194984565888819236),(1027,69825498636358),(1028,16980336855),(1029,9335097462319832735908),(1030,4161183782),(1031,2072750),(1032,69827377856604),(1033,69823350874150),(1034,633898146676441616215547707565),(1035,140204578291884),(1036,572010484829044761),(1037,68727664943149),(1038,4686036011753440526385),(1039,1581247),(1040,140750441873584),(1041,999912929481638033),(1042,130300517498972),(1043,131956697178221),(1044,16107503721),(1045,8892402627796626964589),(1046,68727664713805),(1047,1040433780048076967),(1048,46732801245209),(1049,125350030385157),(1050,68725651185684),(1051,563000536660877337),(1052,495453140528119846),(1053,77077581330138582339649705),(1054,1482926),(1055,1126021967399051474),(1056,140202498285778),(1057,13221142548),(1058,69825297104947),(1059,1148553160883396798),(1060,122602056810528),(1061,22542136057863),(1062,13826097307),(1063,9445881522749001547966),(1064,3557081110),(1065,9002984002601855197205),(1066,8560320698775009263749),(1067,563017031214735452),(1068,238708374114467845),(1069,936845491127328910),(1070,8389361715),(1071,8449599696438547349637),(1072,1148553160883421371),(1073,828746454008922135),(1074,1139529467276443801),(1075,9076811516241478590614),(1076,4649007398023202455628),(1077,1135012671294636187),(1078,35736879628305),(1079,1013422079700615318),(1080,66498890031568349148127273),(1081,9002984003701568995476),(1082,626464158657740012206965563433),(1083,9445818464106941358256),(1084,936845491261546632),(1085,572024230469492830),(1086,77077544414117043620905126),(1087,74357239914028594649227462),(1088,1581230),(1089,508963937866588197),(1090,486445391383175204),(1091,16174817457),(1092,4685981958661636407358),(1093,9445818456959444779215),(1094,1153045214162247888),(1095,9445818456959042117839),(1096,1153045214363582679),(1097,68727664943205),(1098,4612194982366663966756),(1099,972878684850667653),(1100,15435898921),(1101,33854018585804027250196524),(1102,8560329707623531487365),(1103,4686036002406786629717),(1104,1139537711398051865),(1105,131956697014313),(1106,9408852906269715611798),(1107,572019282331623472),(1108,56631627399206),(1109,56631627472937),(1110,131951059410985),(1111,9335065929974743187604),(1112,55528894382121),(1113,1153045214430691423),(1114,16980123822),(1115,9076870068535266418886),(1116,77380661402831873436532908),(1117,1148557009174159582),(1118,37783101318059662709923844),(1119,16106987561),(1120,9445881516150925017260),(1121,9261364533069014925476),(1122,9445881518899099713708),(1123,117112149426308),(1124,66498890031610683836121220),(1126,563012082606710825),(1127,4612172464368527310884),(1128,508960090381459488),(1129,31131979875570177766735876),(1130,9445881522749001416894),(1131,1076490610653593648),(1132,218254736023556),(1133,495453140528414761),(1134,1837530776884428881),(1135,563000535318634528),(1136,119860458823823),(1137,68725181653069),(1138,72846562344937562890952871),(1139,62126769381408),(1140,37480722248671019093557292),(1141,8560329651540653170753),(1142,4160954387),(1143,9003096605238333579428),(1144,42540427918933106160482617329886527656),(1145,4169450606598088564777),(1146,1148550411634647238),(1147,1148557009375387838),(1148,1153061709319692478),(1149,9445881522747390746814),(1150,508960089911697440),(1151,140204712845505),(1152,4575211414528975290444),(1153,468430992672604201),(1154,56631627399209),(1155,8523227183),(1157,38385534833795297397850118),(1158,1787956542407122948),(1159,563003285440167968),(1160,69827377897573),(1161,68726725288021),(1162,137997098819685),(1163,68727060865116),(1164,468400752277233669),(1165,37480722248671019294900268),(1166,972895730905170070),(1167,8389361723),(1168,9408965508355497582782),(1169,69827176046639),(1170,1085491219885859022),(1171,68725651152941),(1172,391835709717291015),(1173,12027628455864977121286),(1174,140754603188455),(1175,3099395315889445421062),(1176,9408979023553701462238),(1177,631425591586592153365460287678),(1178,9408979020803647135934),(1179,468430990793490473),(1180,9003074083391570215085),(1181,972895727079120967),(1182,34156250045217882449068076),(1183,27491079413798),(1184,1581108),(1185,68726255484973),(1186,68726255427661),(1187,14942367147398458343440),(1188,468430992672219143),(1189,1139534415213011077),(1190,382828510462550021),(1191,418872699906048006),(1192,3837386691975785865248),(1193,9408979023553701355727),(1194,77380661294670157846200361),(1195,1135029716073300092),(1196,12818202662),(1197,524340),(1198,77380661380308928101482672),(1199,486445941273698372),(1200,468429892825489444),(1201,8560104494653659881605),(1202,69825297104955),(1204,1157494381789184064),(1205,56628070391816),(1206,1040455223410622617),(1207,9445881516150925017278),(1208,56631627014151),(1209,9003002018100078477460),(1210,141304359002224),(1211,14967038078),(1212,1783461190794854444),(1213,9445872513900345000045),(1214,2576168106353119658525710400978976),(1215,68727664844845),(1216,69823350923296),(1217,563009334029361220),(1218,67076786151443),(1219,990910129817288885),(1220,55528894308372),(1221,972895723387936791),(1222,572024229395554366),(1223,69826370846779),(1224,57181517258799),(1225,1085494518219399313),(1226,118207634620548),(1228,563003286044188704),(1229,8389353557),(1230,1819489987478298665),(1231,140204713058535),(1232,1148553161084747969),(1233,9408947493957323702462),(1234,9408947495606255362220),(1235,73752887684684622807072900),(1236,5839134799),(1237,633902378211985201893505482950),(1238,3959857172),(1239,14967038156),(1240,4612194982366664065072),(1241,68726725247067),(1242,633902378359595187678180262094),(1243,633902378470248625024578281678),(1244,8191327264457340993574),(1245,8523395679932774531204),(1246,9445881522748665798861),(1247,84122438606985),(1248,292768063793922070),(1249,31435871794158843363450912),(1250,132503634845865),(1251,1468220762757849127),(1252,33853944789819434383802372),(1253,56629211316271),(1254,255033179362054345897000714244),(1255,3689731631706561101828),(1256,67707742059747067812823188),(1257,74357719601440902302277839),(1258,5172623582532897679568863211782182),(1259,131407076188294),(1260,1013431426489106636),(1261,123709890928846),(1262,33853944789819433645621292),(1264,8523358240),(1265,572004985794371609),(1266,76473782561672966145056988),(1267,9335065929974743072916),(1268,9445872513900143747292),(1269,10402971780),(1270,38387564236863727164506116),(1271,12064675088394053337134),(1272,508960090381090833),(1273,495453140528439343),(1274,3689691126247949647876),(1275,1148557009375518901),(1276,73753367372096930460377261),(1277,69827377766485),(1278,4169428057811008667684),(1279,828746454143213701),(1280,50583239565337),(1281,9003002018649968648388),(1282,9003024538847128756372),(1283,4169450606049741938729),(1284,122060489080982),(1285,5839044633),(1286,9003002018649834406021),(1287,436884899660742676),(1288,8188084277),(1289,8560329651539981877273),(1290,15302197353),(1291,131952670482535),(1292,9445881521099398504670),(1293,1085491219885859020),(1294,9445881514501254799550),(1295,9445881516150522241214),(1296,999914030134444182),(1297,8523368657784919343254),(1298,7969862727489610236052),(1299,1153061708313141438),(1300,1153061708514320574),(1301,9003096605238333579317),(1302,9076770979996205965462),(1303,9002984002601856114836),(1304,69827377741889),(1305,1080987067146379360),(1306,8302007727800557535380),(1307,9076798002144061571207),(1308,8191327264457945718919),(1309,9076838537839242788999),(1310,69825095983126),(1311,572025878663061569),(1313,139102651064473),(1314,1130525566757953671),(1315,572025879736934462),(1316,77380144848956864553558185),(1317,9003002018649833898131),(1318,116562259910788),(1319,8523358256),(1320,9408852908469007302810),(1321,74357129233564152391417988),(1322,69823350849558),(1323,69823350874134),(1324,138554573168844),(1325,9076798003793396162695),(1326,4169459613797343305769),(1327,1148557009375387823),(1328,1062977070777794597),(1329,77380661380308926557970608),(1330,972895727280881800),(1331,609136020754362200886062203014),(1332,68725986992196),(1333,9076798003793396162710),(1334,1108005919353659542),(1335,62128917061649),(1336,1148557009375502556),(1337,1148557009039925461),(1338,1031444175731146949),(1339,132503299301521),(1340,141304224686206),(1341,9445872513899338350798),(1342,9408911461862038323398),(1343,138849662376709673848531833042845497966596),(1344,4685878361574743728172),(1345,604186074354943536044875022504),(1346,1842018980395655174),(1347,6308945945),(1348,12819161141),(1349,77380587633871626241040558),(1350,139103120875733),(1351,73752924623204367514050724),(1352,1148557008703922321),(1353,1139537711398584407),(1354,68725651120165),(1355,5838880775),(1356,3099161102320341663748),(1357,69825498636310),(1358,4612194982366664163364),(1359,14965989398),(1360,25389397791972202798792710),(1361,9335065929424987136153),(1362,60480052568102),(1363,70126220505421030774808626),(1364,9261373532570748764310),(1365,631423777755100336306609701014),(1366,572025879535558743),(1367,68725986992148),(1368,69822545518633),(1369,348491185633614268213259946024347787337769),(1370,9261364524271848161428),(1371,936844941103145105),(1372,1153045214430691535),(1374,572010484829134927),(1375,114905475432480),(1376,972895729361297556),(1377,7969862727489610219653),(1378,15436415081),(1379,6778429481),(1380,9408979023553500029150),(1381,56628204609558),(1382,47833453633555),(1383,117108257235078),(1384,47830433693704),(1385,139103322218702),(1386,51682885181459),(1387,118207768879236),(1389,4649011904371877331020),(1390,68725584339012),(1392,309515236103133249538357248004),(1393,2550317075),(1394,5838782483),(1395,13503584176538181550119),(1396,1918569481602930360324),(1399,14315123789751604518916),(1400,8301994201055266668677),(1401,16107995241),(1404,84122774061188),(1405,391841756427231236),(1406,9408852905719624155286),(1407,1153054010859307213),(1408,508963937866604583),(1409,35737148006417),(1410,1040455223477985427),(1411,69826371084375),(1413,46734411726853),(1415,30829305680793252013326340),(1417,885524789128048197636),(1418,30225101070441715888963590),(1420,16980353230),(1422,495453140528029734),(1423,495453140527923222),(1424,495453140527947798),(1425,69825901010991),(1426,454892702778335252),(1427,9445746396616157954201),(1428,3542193746401240399948),(1429,67103352950438941372235908),(1430,55528894382125),(1431,1918569482702643314692),(1432,1783478785128718412),(1434,47832916992025),(1435,572025878663061566),(1437,9076870068535266394247),(1438,3763541157889266212870),(1439,56629010014249),(1442,9445881521099197178046),(1446,1220661),(1447,6308945939),(1448,9371945897976021762183),(1451,4685941425714160476201),(1453,968375085223280776),(1455,4685941425713019625513),(1456,6912925703),(1457,436884902143983641),(1458,161082346160172),(1459,68726725238869),(1460,38085295888475773427105836),(1461,11073396786),(1463,563003285439946777),(1464,4612194981816908029993),(1465,8523849836),(1466,572025879736934465),(1468,46733808017433),(1469,34156176249234388490338350),(1471,126457663250575),(1472,2089231806240791149269436493635588),(1473,255033179472752825838554259477),(1474,2140029502324100751364),(1475,222852783928994738480156295172),(1476,3959857188),(1477,572024229798355023),(1478,123709488275664),(1479,14942326625993236824068),(1482,69826370871355),(1484,3542193746401240424526),(1485,17531121683047830522052612),(1486,62126769553449),(1488,15053106176229332729888),(1489,1842020078028251140),(1490,8389492795),(1492,62126769553453),(1493,53330676531225),(1494,47830433603591),(1495,77379554490086215728169053),(1496,30829748429675369062522886),(1499,1010196855158192875277879296077),(1500,8117540287059636330629),(1501,1031445275444158597),(1502,1013428677709955220),(1503,29140078370836),(1505,554003234286264358),(1506,4685981958661636603942),(1507,240189082819664412155060797484),(1508,67707742059747067812823176),(1509,468430992672546863),(1510,631425591586592153364990525630),(1512,35738289086505),(1513,14647097629632178044934),(1514,391835709247488007),(1515,549495784153169959),(1516,807168341448905566681276162070),(1517,508963938873499696),(1520,132506252427473),(1521,5839118358),(1522,1842020077893992452),(1523,30226540074123042901508100),(1525,15089900570886466060292),(1528,53882311630898),(1529,572025878461669447),(1530,69827377684559),(1531,123710025187532),(1541,499956188252192790),(1542,69827176546369),(1544,572013782290120726),(1549,572019281391763503),(1553,29140413947945),(1554,8523595835),(1556,1783494178157273166),(1559,46732801286149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c38b84e711d5 0x954497421b8f0e 0x2043d9478784ce 0x232e1288aca8f67) (w 0x232a484c48d101d 0xb5c545492f81e2 0x16fc53a49678b7a 0xcba256c9e9095a)) (q (w 0x4ac4f24415882a 0x21d4458858f0aee 0x4ae0af841d0b3a 0xa625580290775) (w 0x1d32255c4471431 0xb4c514499794e2 0x27142a181cc93bf 0x14242c685c1005e))) (q (q (w 0x12340e6402f89d6 0xe7c2238a510526 0x26f4197841d0842 0x259c2f644218e9a) (w 0x150e20e818e891b 0x1c02017c02f0959 0x2192256c6f3140e 0x2ae22e0c3df073e)) (q (w 0xc6426646f387be 0x235218cc549032e 0x2c41dd8589153e 0x167459a86dd0572) (w 0x1144325454981e2 0x1d14563870e8c97 0x267413e861c90cb 0x99c12982550036)))) (q (q (q (w 0x13840af88b10d72 0x219643284c084fb 0x1e7a391c2b30e45 0x1e7e0af87a309e6) (w 0x2356442819f1549 0x7d41ad89ef0625 0x211413988070972 0x2a6c16080f50bca)) (q (w 0x10ac4cb4807886e 0x2d3c162890a92cf 0x1fb2485c2510942 0x242c13084a112ca) (w 0x1f12485c251169e 0x16b4538874d086e 0x2194298842b13d2 0x1eac31747c58e86))) (q (q (w 0x194c0c484f30e26 0x1c6c43a872a90cb 0x65c18e471b8ef2 0x13c627884c50986) (w 0x1c3443d88b50e2a 0x18ba386c3bf0e2e 0x13c445a462f90ea 0x1c34317871d0dc2)) (q (w 0x1c6c21b85df0a42 0x16142c6858f0b5a 0xefc43287a30bae 0x2352278c7130b3a) (w 0x13c22c2c8a70a46 0x622278c7c50566 0x163c38986530c5e 0xacc2ce83290db6))))) (q (q (q (q (w 0xca621587c509e2 0x8ac3ba827d0e4d 0xacc172870f04fb 0x1e0a278c7c50652) (w 0x18be3ba87270f3e 0x194e2ce80d70775 0x213c3bc87ab0e55 0xd2c29086530b12)) (q (w 0x13cc0f2851b0ab2 0x163c38d46538c5e 0x1b6e2ce87a30bae 0x2a4c37a84ad0e05) (w 0x18bc36d84f30ca6 0x1c4c13e82df0572 0x13c40a6870f0566 0x9f621587c50652))) (q (q (w 0x1c3c21b890b0e3d 0x2a6213ec27d0566 0x1284497818715ca 0x61c36e86c904a2) (w 0x62615981888653 0x25ea256cb4f1531 0x61c5e244f18b5a 0xd9c09d82608c5f)) (q (w 0x4ee3e38b4f04a2 0x1c9c3bd8a170651 0x1c5c04482b3125a 0x251a329c7c50f06) (w 0x11cc1c882bd157a 0xb9410f822905c2 0x242c3934391886e 0x1c5c32984370566)))) (q (q (q (w 0x239c38746538f8a 0x1b861288c228db7 0xa2c2f6413b8276 0x13cc28a85590a42) (w 0x10ac115874d0f46 0x8ac27182df0572 0x194c387822b149e 0xeea13ec53104fa)) (q (w 0xca43b540dd81ba 0x156415c8521168a 0x13cc159872105be 0x16f451980890f46) (w 0x1db43b886ad0456 0x10ac13e87110f8a 0x21ec27888a68653 0x13cc27788f089e3))) (q (q (w 0x14562ce84af114e 0x21d43d5858f12f5 0x14543b546538b3a 0x1c8432987690196) (w 0x176451982b3056a 0xab4399822b0652 0x9f438887c50eda 0x177454340cb8856)) (q (w 0xb8411387c684fb 0x258448042b585ca 0x22c43c386b88653 0x94c45845dd82be) (w 0x1ab602f811a84a7 0x2f9235cc0571745 0x15c42c46f5969e 0x1c461c6832e8e1b)))))) (q (q (q (q (q (w 0x17cc3a6854f100d 0x1c4e29884650196 0xf1401d85dd0981 0x1c5627080890786) (w 0x19fe33f82b30e4d 0x1c5419f833911e6 0x177238ac4e108de 0x18840af81b1006a)) (q (w 0x1d24260822b0112 0x1c3c298871309c2 0xcdc199867e8bbb 0x138438a85dd06fa) (w 0xcce29887130e1e 0x2dea2eec43714f1 0x23cc3108b0104a6 0x10c421a87490982))) (q (q (w 0x32c27083330bba 0x94e387853108ca 0x1c3c2ee88e70e91 0x11ac23280cb0a62) (w 0x94e3a2833304a6 0xcce2ef81f90a65 0xf0c1e2803b1679 0x11944ba80ca8a67)) (q (w 0x1c3c1c8874c8bbf 0x1d321c8c5310bbe 0xa2c41145df886e 0x1b6c1c84621865e) (w 0x201c3a643918a62 0x32c2f985310cff 0x1c7a36dc74908ca 0x8ac16f82b30276)))) (q (q (q (w 0x4ee298870f0db6 0x2a0a36dc14d0df1 0x191427782b31176 0x203c29084f30392) (w 0x1c3c3a48a5d11e6 0x16742ee860d0b7a 0xb6c12984650196 0x4ec235842f0a62)) (q (w 0x1c4c41440cb8722 0x2adc40740cb8196 0x1d241c0813b8dce 0x1b741b38aa084a7) (w 0x224159871f04a2 0x29221c8c107169e 0x13ac284872d0c02 0x153c538867e88d7))) (q (q (w 0x94c235c0cb08d6 0x11cc238837907f2 0x201c4b342538196 0x28a4546832e8bbb) (w 0x17cc4de82e10572 0xafc15d8bb08c1b 0xb5233fc7a104ee 0x142453885f307f2)) (q (w 0x1c4e2f9890885ab 0x1a5238ac4eb05a9 0x1c5e107869581ce 0x1cb2266c58d0999) (w 0x29a135c0cb04d6 0x1b3c36c86150cc6 0x594241808d0446 0xce419f83290932))))) (q (q (q (q (w 0xcfc2ab87451202 0x172430687491202 0x10bc065819d0112 0xe442188435086e) (w 0x51a111c47504d6 0x203c04182d70e2e 0x148410886e7065e 0xcfc2ab855f151a)) (q (w 0x1d244808a6f0662 0x172423a82230e2a 0x10d421780cb0112 0x94413583910862) (w 0xe44217860c8447 0x1a6415a432984d6 0xca43a4837d056b 0xe4421884350446))) (q (q (w 0x10bc389422384d6 0x1a5409743298722 0x20411b8397028e 0x203c03581c905ae) (w 0x53c19486e70276 0x32c23282510446 0x13041358391085e 0x4be1c884370e9a)) (q (w 0x4ee05c80b305b1 0xf1a111c12f0df1 0xf1421885bb17ae 0xaec5d68b0f0c3a) (w 0x9dc05c80b3057e 0x3c45078b35022a 0x32c0ce85c90446 0x1b6c29882510bb2)))) (q (q (q (w 0x9ae260812f0a62 0x1bda16cc4370ce5 0x1982097c12f055a 0x2a1c09743298d26) (w 0x1d32097c26b05b2 0x9ac09782230fee 0x4c00a849e825f 0x9ae54987028447)) (q (w 0x133c16a84af0541 0x125416cc531025e 0xa8219cc12f095e 0x14c409784cf05aa) (w 0x84455f856e85ab 0x286415c842f05c6 0x17cc16a8539069e 0x16f4298812f099e))) (q (q (w 0xe4624a812e85ab 0x94e097825315e5 0xe5e1a383430945 0xe44129842f0389) (w 0x94e19c826b05aa 0x135c25788070a21 0xde41fc846a84d7 0x9ac2ef847308e2)) (q (w 0x4bc0e5812f0a62 0x1d32135c2530397 0x4bc2678251154e 0x94c09782a105ab) (w 0x201c3bf43398a62 0x167419c85091456 0x153c13582530a62 0x1cac47587248673))))))) (q (q (q (q (q (q (w 0x14c409784cf0672 0x14c2135c26b04a6 0x9ac1c8825305aa 0x161c1b942538e3e) (w 0x72e16c81ca84d7 0x1e8405c80b314fd 0x1c9407882510dba 0x135c0e5874885ab)) (q (w 0x14c412988a105aa 0xacc09780cb033a 0x131c32482f08397 0x94e26786f904fe) (w 0x4bc150854f0bb9 0x267c3a642d58a62 0x133c38f8251154e 0xacc16a8531025e))) (q (q (w 0xb6654886e685ab 0xb643a6821b0e3d 0x674579889d04a6 0x53424a814f099e) (w 0x4bc16a81cb0a62 0x137439a40cb8196 0x4ac3a2412f8e72 0x32c3a1412b8e1e)) (q (w 0x2b14095871e8397 0x24e4014412b8396 0xa40c78a748053 0xa342c6858f0b7e) (w 0x10742ce812b0a12 0x1d12014c2b30396 0x1c3c20e871f0ca6 0xacc0e580291052)))) (q (q (q (w 0x63e2de8ab28257 0x2c1c21e81cf1235 0x13c428a88a714ba 0xf7c0c7874d0a46) (w 0x1c3c3a486f90456 0x1074414859d0b92 0x24bc38f418f8912 0x72c014818f0e1e)) (q (w 0x4ae159812b0a62 0x12f45838b950305 0x161427c84f709a2 0x1d143a684830a46) (w 0xa4414870f0e92 0x72c09585f50a62 0xb9404581b08307 0x23a435181d7070a))) (q (q (w 0x297419b89a90cd6 0x148c1158b07114e 0x122438787490e9a 0x172409585f50306) (w 0x72c01488290196 0xe0a014c7470a62 0x10742ce85bd0bea 0x4ae1cf88408117)) (q (w 0x1d320c1c3c10f35 0x60c3f0418f8582 0x1d343a4852309a2 0x14c4195808b031e) (w 0x12ea0c1c1cb07be 0x17940c7c5730782 0x148c160879b0bc2 0xcac04587750ef2))))) (q (q (q (q (w 0x14c40e583df0306 0x10742ce82328117 0x22e04586f88307 0x22c166832b0535) (w 0x3044505408b8396 0x108210dc0f10582 0x86c0e585ff0a86 0x1872119c08b0a62)) (q (w 0x98c3e380b30172 0x94e5b08251165a 0xa6e077830f0791 0x94e065825300f9) (w 0x94c0658b3500f9 0x1d34119818284a7 0x60e045853104a6 0x10743bc85f50a91))) (q (q (w 0xd2c39180cb0ed2 0x1de453981e50a36 0x8cc06581830ed2 0x14c4045821b0116) (w 0x1074017828c8117 0x170453a89e6805f 0x10742fa83df0de6 0x1d3436e80b10df2)) (q (w 0x1cb20c1c08b0396 0x72c37c802902c2 0xbe2ff802e8437 0x148c3ca818f0fc1) (w 0x60c1608a570e92 0x22c0e5802f0436 0xbc3a141838052 0x9fc2cb418f892a)))) (q (q (q (w 0x1c7c3e581710f62 0x63c0c1859d0112 0x22c0e5841d0196 0x235a0c1c6f90052) (w 0x17d422a848d044e 0x1d243a6866914e6 0xaec05980b90c2e 0x2cd436e8b611396)) (q (w 0x14c420e859d04a2 0xa40c181cb005e 0x60c29889e30116 0x63e071871e8307) (w 0xbc24a81830981 0x1d1c014808b0396 0xbe1608a128053 0x72c01480cb0901))) (q (q (w 0x27c54c40298566 0x32e33882308117 0x3d4587816504c1 0x94440686bd04ea) (w 0x72e20185d08307 0x86e1ce83d90799 0x22da119c14f10d9 0x16041e642538a76)) (q (w 0xace0bf8b9a851b 0x11e2166c4f30b9d 0x140a16ac4531442 0x137c2ac42d98676) (w 0xacc48642f189ea 0xc3e12880b30172 0x1314261804d0331 0xce62fa89b68657)))))) (q (q (q (q (q (w 0x18b21c1ca37063d 0x2f0c2f0438584aa 0xf0604487408723 0x2b2220ec8d3035d) (w 0x113c23d44218b52 0x114e30183dd084a 0x4aa146c57b0519 0xc5453e412b882e)) (q (w 0x3fc512446b8a8a 0x2892240c7410f7a 0x12362c98ac315f2 0x1374075869f1421) (w 0x1d343a485af09ae 0xb6c14c85b90933 0x1c0b0874b0502 0x131c0c08af28533))) (q (q (w 0xa6600382990e3e 0x258c24a8297105d 0x1a426782410302 0x16e405084988303) (w 0xa6400681810e3e 0x1d2c24687bb000e 0x58414085930902 0x28637c87430162)) (q (w 0x5863df85050785 0x4608a80110221 0x60646f891f0cd1 0x13647a804d0459) (w 0xc9a120c4f30ba9 0xdc25f428187fa 0xd64b88115006a 0x38e2d280e31409)))) (q (q (q (w 0xa5e21d843d1651 0x55c2ba82cd094d 0x1d4214cc26704c6 0xcba166c0890052) (w 0x1a44334448188ae 0x9b4332448d8622 0x6aa136c3110d1e 0x12660ad888503a6)) (q (w 0x1b3c13b82570cc9 0x1c13685351292 0xfae28483ea84db 0x2ca224fc3dd08fd) (w 0x1ed421f44c3867e 0x10862268420898f 0xbc2268c2c10f35 0xfe42ea42f18456))) (q (q (w 0x137e1768497076a 0x94405b80bf0c79 0xdc41ba8aaa89e3 0x2f4a1bac1470b52) (w 0xd9418f44f7816e 0x17f4226849e89f3 0x1416162898e893f 0x144625e89c70975)) (q (w 0x219a28ac3fd1365 0xd1423d451b889a 0x150e207847a8a6b 0x293a071c41f01c5) (w 0x15262d782c1103a 0x102430e843b0441 0x1abc05c80bd0166 0xf7407f87dc8443))))) (q (q (q (q (w 0x16161fc85d08adf 0x174a2c9c4d90c5d 0x2ef22dcc81b02c6 0x169406e45bb87be) (w 0x16fe059861481bb 0x17e41ef841f0d69 0x1af459a80c48b83 0x120c5e589c28bbb)) (q (w 0x180e42e88b08bbf 0x183604484030f09 0x94a316c40508e9 0xdac0494253862a) (w 0x8ec440409b8136 0xdae11589fc8477 0x2652317c5751125 0xdb453a463d8206))) (q (q (w 0xe744dd83d307e2 0x105c197436d8b56 0xc5443f43d38852 0x35c38446498b56) (w 0xb3c0fa8b688ca7 0x1aaa167c483097e 0x74c17244bf8836 0x8c415d86708cc3)) (q (w 0x11c41aa83868463 0x21ac09c466388ea 0x199e01186668cd7 0x141a338c417076d) (w 0x35c2dd467385fe 0xa9e1538a588b77 0x231a34ac44f1655 0xfc09283b70046)))) (q (q (q (w 0x257201fc41f0b76 0x238c23a46a38bf2 0x1f2c1db46ab8806 0x28d2357c3a707f2) (w 0x34c08e46b585f2 0x18f631e89ba8d9f 0x11f21b8c37116fd 0xaca379c4230686)) (q (w 0x11844d0471384ae 0x1c5e44388208e2b 0x22d238ac5a90e29 0xfd42cc423d847a) (w 0x2ae05480ab07a2 0xfcc1b680ad0b31 0xe7405583b70772 0x2ae24385ab0b42))) (q (q (w 0x2aa056c5ab04a5 0x296c18f400b8016 0x13418e40ab8d86 0x17ec50c425391ea) (w 0xd943cb878e86db 0x1fec1b943b986d2 0x21221b9c5f70b52 0x113419c43f387f2)) (q (w 0xfd62d489308673 0x2b2361c53f08ba 0xccc2f140ad89ca 0x1c6e2d489a48667) (w 0x278238ec31b1445 0x36c5dc4721829a 0x1c962d583d08e47 0x1afa393c417107d)))))))) (q (q (q (q (q (q (q (w 0x170c4da4417882e 0x168417f89728d7f 0x1e162fd896e8e57 0x1fe23c3c5f31379) (w 0x16f42f58a8b0416 0x1e3e2ce85f30417 0xe4218bc105062d 0xd3418143918a46)) (q (w 0x35437c4027804e 0x2e42df434d8e3e 0x206c2ba8c228b7f 0x2e400987c08f2b) (w 0x168c4fc479790b2 0x1e8e00387408f3f 0x171443e47ab8e7e 0x168c0ba8a8e8f6b))) (q (q (w 0x1bec04486fc8f8b 0x1f76003873e8f97 0x154c1af83e90fe9 0xb7c2f185e103de) (w 0x1ea42d785cf067e 0x7b419b87cc83df 0x247c17282e10baa 0xca404845e391be)) (q (w 0xb41f540918626 0x1fa2016c5090d12 0xcfc3f943298aea 0x16bc3d485cf0882) (w 0xd7c2d785d107d2 0x1ab21f5c7c30f16 0xf42ee444181fa 0x282c3c982790022)))) (q (q (q (w 0x12cc13c45dd81e2 0xb82356c0f11416 0x16a428d47f38212 0x166c2fa820a8a37) (w 0x74c2e747f5884a 0x17ec4ef47f785be 0xee622e83b88ff7 0xdd2393c39f0e4d)) (q (w 0x384339437588c6 0x1ed62c687b48ce7 0x1262048c03d0121 0xafc4e0449989aa) (w 0xd6269803489ab 0x1ca638380bd0e51 0x1c26788430531 0x1ebc2798a608533))) (q (q (w 0x201e17683a90baa 0x7960f381e50cd5 0x15ac26281fd0655 0x17e42e184aa83cf) (w 0xb0435683ec8657 0x15d441643ed800e 0x1ab62798b728957 0x1c2a258c4b10f7d)) (q (w 0x2ec05a82770956 0x266c1e382150966 0xaf210ac0f1000e 0x16bc0f785cf0a02) (w 0x207644f81f68957 0x2e8c1b082f3075d 0x7f426242f381de 0x7f62d3858d102e))))) (q (q (q (q (w 0x14e41958be103b9 0x6e2411c5f9099e 0xc0c00480230336 0x6b40b68571071e) (w 0x2b1415082450a1a 0x17e426781c91046 0x17e43dc85ec8337 0x1c1d3819b08aa)) (q (w 0xe9c0cd87b8835b 0x104c5284823800e 0xcbc2a081cd0266 0x22e42c481ad0a7e) (w 0x11541d3819b1046 0x11f2099c5f9000e 0x115409985f9071e 0xa62099c1330846))) (q (q (w 0x11f42fe81e50162 0x1c7c3a58423068e 0x20a45798495010e 0x66e00380890266) (w 0x9440cd8b6b094d 0x2bcc24a80870e3e 0x1c09984cf1052 0x6b62fe847c8337)) (q (w 0x1c7c128808d0439 0xa4c41d81cf055e 0x133c1d780b10272 0x121c24488bf1052) (w 0x1c099849515e6 0x66c17680270692 0xaa0cdc455074e 0x104c52882090b02)))) (q (q (q (w 0x20ec0b6832f0262 0x39c53e86190a8a 0xe9c1e183c5060e 0x125422a819b090e) (w 0x4cc267882915e6 0x11c3f1416d800e 0x1c7a104c31d065e 0xa4e406821d907a)) (q (w 0x8242a284c502fa 0x39c43782b905ae 0x169c2438307078e 0x12540cd816d085e) (w 0x4cc1df84cf15e6 0xae41494209800e 0x872149c84d0286 0x39c149429984a2))) (q (q (w 0x64c2a2829904ee 0x8242648a7d02fa 0x169c0cd816d085e 0x20a45798495090e) (w 0x4ce00384cf0266 0x1a64614812707dd 0xb14350869d0c8e 0x2b9414c82730af2)) (q (w 0x12bc244817d0326 0x125457988290b5e 0x49e00380890e96 0xd4a0b6c6870af1) (w 0x7242d1808702e2 0x5b412882990e3e 0x133c09381610876 0x2bcc24384891052)))))) (q (q (q (q (q (w 0x16bc4168495095e 0x1c044874b17ea 0x21c0b8835c824f 0x1d32043c4870b46) (w 0x10ec34c4127824e 0x15e4350816117ea 0x1c26785af105a 0x2243a5419b895e)) (q (w 0x654244819b0393 0x1c7c099874d04a2 0x1c26783a7010e 0x7a45a840098012) (w 0x1fdc290889b0736 0x16bc25782c1181a 0x10bc21d816d04ae 0x16bc0b08bf5105a))) (q (q (w 0x1cb42578007099e 0x2243a581270a9e 0x10ec0b682511282 0x12bc09984cf02c2) (w 0x2fd42d7882d0912 0x21e00380890e96 0xc457080bf1281 0x1d2c5fa85af105a)) (q (w 0x10bc14a419b8112 0x2b940cd872d1462 0x5f40248045032e 0x1d2c2448133010e) (w 0x9bc0d440458112 0xf1c00e8015133a 0x2cf4570872d0d32 0x95c12c870f1282)))) (q (q (q (w 0xeb41ff816d04a2 0xc42578045075e 0x2fd42d7882d0912 0x2604480090e96) (w 0x1b64199843b064d 0x4cc004874c802b 0x11613f871e8013 0xc40588a8503aa)) (q (w 0x261430b4049942a 0x1241d788330916 0xc9c1e382f30df2 0x10ec3a28b3d0d36) (w 0x16bc416816117ea 0x28543a5874d032a 0x133c04480310012 0x262578133000e))) (q (q (w 0x2cf430b80a5078d 0x124c5b940498d36 0x1c3a58745075e 0x12ac39640878112) (w 0xbc39640a18142 0x28408383e30c0a 0x285426783a7077e 0x21c1fc86990e8a)) (q (w 0x12bc299842f103a 0x2fd44cd85af105a 0x1c3a680890e96 0x21e2328133024e) (w 0x302050c06f0b95 0x18dc1d785771422 0x20b400a880302da 0x1d344cd85af17ea))))) (q (q (q (q (w 0x12bc09981270a9e 0x400280870912 0x20743028bae8003 0xfb4217882d0e5a) (w 0x1d344cd83c50b5e 0x41c07783c70616 0x1c1d383bf0002 0x21c2448133024e)) (q (w 0x20b459e8a0a8003 0x1d344cd85af17ea 0x5600084af0266 0xfe421780a10091) (w 0x20b440e853302da 0x266c37c85af17ea 0x1c00080150e9a 0x122400484af0266))) (q (q (w 0x6044874b010e 0x2243a582150e8d 0x3ac13140098002 0x199c006401584a2) (w 0x9fc0b881a503aa 0x1bc00a871f069a 0xfe421780090df2 0x266c40e84b1064e)) (q (w 0x16bc4168bf50e8e 0x2b14150874d0e96 0x133c09981270002 0x2002000c0070112) (w 0x1742004cb7303ae 0x1d4a00ac5b107d2 0x126a024c75f0112 0x4398406f83a2)))) (q (q (q (w 0x24fc0d540878e5e 0x296080800c8143 0x3ae2d4844d146d 0x79a077c0cf1495) (w 0x16ac0bc8171149a 0x139434488ef090e 0x12cc32841278b46 0x113c29a888c8267)) (q (w 0x48c021869482c3 0x3fc2b783dd112e 0x22401487548337 0xd645f941a58ec2) (w 0xd5c1aa87be8353 0x1660a6805883ab 0x150a0f3c45b1411 0xd1423f41e98892))) (q (q (w 0xe0c146420988f6 0x52411787d8842b 0x9be2a38816845f 0xfda13fc1870f21) (w 0x242146c1310826 0x2b9435e83c70966 0x17aa079c00701e6 0x1272149c5c308b6)) (q (w 0x17ec4ae42958066 0xe7c20787b08533 0x2d7c18389b885e7 0xc762be85908617) (w 0x2292199c5810b2d 0xd1e1ee80fb074a 0x5f40c3822d0ef9 0xd363f3832e8693))))))) (q (q (q (q (q (q (w 0x45a1a9c4d312bd 0xb9208bc1110d72 0x23743164357843e 0x2e8421a8431064e) (w 0xe0e169878486bb 0x243a1cdc4610bcd 0xfe440843a5829a 0x13d428a88dc87c7)) (q (w 0xfb617d83b487d3 0x2d9a10ac5810429 0xc9e36683270a06 0x9221f7c66116e5) (w 0x16f4307424980ee 0x104e2f1847487ef 0x173222dc2ed0b75 0x122e202846f066e))) (q (q (w 0x186a24dc66f064d 0x297c407449d857e 0x12ce3fd82528957 0xb040c384db0615) (w 0xa0c03486ce8617 0x13264b680ff0c7a 0x9f229ac32d0d7d 0x5fc050427d81e2)) (q (w 0x150e228888a8143 0x1d82247c451091d 0xd6425d4591869e 0x172e2078a1a8b2f) (w 0xb040c383290bc1 0x88e11180588653 0x1e7a074c0e91399 0x17aa2f1c48709ca)))) (q (q (q (w 0x25e230cc5a70b86 0x18d406186bd057e 0x640b386590cae 0xd9e1b384ac8c37) (w 0x8ee440823b0401 0x4de09b813f1101 0x1c7209fc41b07d9 0x964389441b8202)) (q (w 0x10dc5fa8532895b 0xc4634983108a67 0xa3229ac4570a69 0x122c540428d8892) (w 0x11262d780090f16 0x7ea316c79711b1 0x7cc297818b120e 0x107c23d41fb858e))) (q (q (w 0x180e1fc86028c6b 0x125c323c33b1391 0xeac2a687af0baa 0x9442018835017e) (w 0x133626685f08ca3 0x1e8413b81f10e31 0x115c535465784a2 0x9542bc46598b52)) (q (w 0x1d9c000875a8ccf 0x1a560d4889a8d0f 0x1d2a34dc1d704cd 0x140a34ec2ad0f52) (w 0xcde19b83870d96 0x51a1c3c2cd0eb9 0x2e45c3404b8096 0x1ae617e832e8d43))))) (q (q (q (q (w 0x98a30cc4470c31 0x180c438462b8c56 0x68e0d1871e8c07 0x283235fc4f51009) (w 0x2dbc0d146cb87a6 0x1b6647187cc8d9f 0x1c4e0448aaf0e95 0xd0238cc4310789)) (q (w 0x1b2c4d3434189ea 0xcbc1e983ec8d97 0x1e1615d82e087db 0x60a3c8c0a70185) (w 0x118431e479f83d6 0x9cc01c84f08fc7 0x9e2278c25104ea 0x2872256c275095a))) (q (q (w 0x2944dd47e78a8a 0x29407d89ba814b 0x1fee07f891c814b 0x1afa1cfc39f0ce1) (w 0x137e27a898309be 0x512338c2c117a1 0x20f40a2c08105ae 0x14a428b46bf825a)) (q (w 0x14a646c87a08a2f 0x308c36e830f0cd1 0xea42ea430f84a2 0x3ba1d4c98304c6) (w 0x18bc1d440ef883e 0x61c1b543a989ea 0x127615d849c86d7 0x2092317ca750765)))) (q (q (q (w 0x15b62f3856d0b5a 0xb4c23081030c25 0xa943c6871e8c27 0x173424981f6854b) (w 0x4cc13b41f7905a 0xf1c00d81f70aea 0x1c534871301e6 0x12dc36340f38806)) (q (w 0x35c1ed811e8267 0x124e2be8ab483ef 0x216c049804309f1 0xaf2021c37100ee) (w 0x105c197407787de 0xf4c039897305f6 0x38e071871e87df 0x7fe2a081ff0bd1))) (q (q (w 0x1c7a27cc4610c49 0xa4c19740d581aa 0xcb422b80aa8527 0x97612e871e8157) (w 0x230a196c3fd08e1 0x248c2ae45418afa 0x7442e946258a56 0x174e33082e50b9e)) (q (w 0xee2330caff065d 0x1c7a1dcc49f0bfa 0x5ac38f42af855e 0x9a6134871e82d7) (w 0x1c7a151c2a30e3d 0x36438f40c98192 0x396072871e81b3 0x1c7a2cfc59f0e3d)))))) (q (q (q (q (q (w 0x168c38f45a58b4a 0x9ee13d871e8b47 0x1c7a0b7c16f0e3d 0xa7438f425b84b6) (w 0x5c60b8871e853b 0x1c7a0bac1750e3d 0x97c143417982f2 0xa1612f8284850f)) (q (w 0x5ea141c25f0505 0x97c15b417b84be 0x17be2f7871e856f 0x1c7a14fc29f0e3d) (w 0x33438f457f8afe 0x2016464871e819b 0x1c7a158c2b10e3d 0x34438f481d930e))) (q (q (w 0x1ec63d8871e81a3 0x1c7a411caa30e3d 0x29dc38f47d38fa6 0xbd617a871e904b) (w 0x1c7a33ec25f0cf9 0x27dc38f40df81be 0x76612f81d89053 0x1c7a335c25f0cd5)) (q (w 0xa9c38f40dd81ba 0x1ca612f8728854f 0x7923e2c7c50e3d 0xbcc38f41e584be) (w 0x49e093871e85e7 0x1c7a18ec31d0e3d 0x97c26443338666 0x13262f1871e84bf)))) (q (q (q (w 0x2aa2f1c6bf0e3d 0xd7c26346bf87ba 0x1c7e2d785e10f16 0x99a417c8d90225) (w 0x2e12326c0bf0c9a 0x20ee12882771562 0x129a3f6c2c50fd9 0x15c628585710686)) (q (w 0x56440682c51075 0x14144e6483b82ba 0x17c41fb85ec8a0b 0x96c2cc43f78b4e) (w 0xbbc1a045998b8a 0x13d45b386970f9a 0xe742d0862e85df 0x15fc254434187b2))) (q (q (w 0xfe1ef803e8aff 0x252c45780a914a5 0x146c22685a9073a 0x51410e40a987b2) (w 0x13f45b28168828b 0x36c42f416989ea 0x18be29184d08b8b 0x9f60c3827d163d)) (q (w 0x179a037c1d300dd 0x179e2d485c308ae 0x97a146c3a30519 0x9a212fc3dd089e) (w 0x22321d1c57b0b16 0xd143db483d86ca 0xf5a24fc44d093e 0xcfc28147b781fe))))) (q (q (q (q (w 0x20fe12782688a07 0x269a420c3f91165 0x127410348438742 0x2fc2788801040f) (w 0x20d44038a689093 0x7e440648078806 0x13d43ce41f983ea 0x17442a685d50b66)) (q (w 0x85c0fc855c8f3b 0x9740ef484d89c6 0xec12c80f683bf 0x136c49b87e904f2) (w 0x19a444d863b030e 0x57c28140f78582 0x140e0e18b89174a 0x5d62868175094d))) (q (q (w 0x9f2286c437150d 0x268a13ec0f109b6 0x90425345878b0e 0x11cc1bf8b308c77) (w 0x24a409d484f8c2e 0x1dc1704117822e 0x8562bd821480ef 0x25a2bdc5f9143d)) (q (w 0x25f204bc82500e6 0xb9420283fd03a6 0x1ea42e7814d0646 0x10cc19641d38b5e) (w 0x7e60fc85e08647 0x89c13081d70ab1 0xa362e1828c8ab3 0xcba2e1c2c31835)))) (q (q (q (w 0x14e419585f90ace 0xba423d456789ca 0x13c2174c44f12da 0x1a3c2884859817a) (w 0x263c2f086650ae6 0x199629787c28a23 0x1a3e40680390f41 0x20d4128854d1091)) (q (w 0x17543f28a689093 0x10d407947e58806 0x7243898afb078a 0x216e1b489d281e7) (w 0x944002809f0cfd 0x7e616381f88cff 0xd8a163c0e107dd 0x7560ea852d087a))) (q (q (w 0x1bfa010c02110e5 0x214c2e8436381c6 0x13dc01e84ba87df 0x20d433485731786) (w 0x15b221ec91f0ba2 0x81c37b456d87f2 0x73c154864d1002 0x7be16081ee90a7)) (q (w 0x1fa41d78039165d 0xe62688c0d0aea 0x21763ad80890ecd 0xdfc191869900ed) (w 0x6fc3874077829e 0xc8e416849a837f 0x9a20b8c1710e1d 0x2d6a064c0c904ba))))))))) (q (q (q (q (q (q (q (q (w 0x29a40e4449b81aa 0x8fe11f821c90bf 0x1a432c4e3000d 0x18c387486789ae) (w 0x108c1c78b2680c7 0xfbe1f786dc8847 0xfa435cac70ed1 0x6ec387403f81ae)) (q (w 0x11ac2c6836c8377 0x11841c1445d88ba 0x21be1c9832e90db 0xe6a3cfc79f1019) (w 0xee21cdc5bd0b52 0xd7c44d43b987ba 0x15d44228871981a 0x22e00c808a908b))) (q (q (w 0x21ee3d088758d1e 0xffe1ff84070e3d 0x872149caff0525 0x224c2d6887d8c8a) (w 0x1b940a686ea90ff 0x5240a786fe8dd7 0x22360008740910f 0x5419648938e7e)) (q (w 0x1bae44386ea865b 0x123a29ac5a90a69 0x2dbc0e4448f8bf2 0xfb607083ec910f) (w 0x127a055c5a90155 0x166c016449f87ba 0x1afe2d486be805b 0x15fa27cc5a909f1)))) (q (q (q (w 0x14bc4f9457f8b46 0x1abe2d286ae9137 0x4da44ec99b0391 0x14ac28b4137903e) (w 0x75618481d48a2f 0xd2184c4dd1539 0x90c38740358906 0x916122870e8487)) (q (w 0x1c3a0b5c16b0e1d 0x92c3874235846a 0x13ae275870e8497 0x1c3a273c4e70e1d) (w 0x9ec38744e989d2 0x936126870e84f7 0x1c3a11cc2390e1d 0x6cc3874237846e))) (q (q (w 0x1ae035870e8367 0x1c3a034c0690e1d 0x184387406780ce 0x5be0b7870e80c3) (w 0x1c3a0c8c1910e1d 0x65438741938326 0x5ce0b9870e832b 0x1c3a022c0450e1d)) (q (w 0x6d438741b7836e 0x6f60de870e836b 0x6620dcc1b90e1d 0x6740bd4199833a) (w 0xa260ce828882f7 0x1b2277c19d09dd 0x674143406d833a 0x6760ce8282850f))))) (q (q (q (q (w 0x12d207bc25701ed 0x5c4254428389e6 0x7840bd452b8b46 0x1f420bdc4a90946) (w 0x7862fd824b02aa 0x6020ccc2050331 0x187430b899d0a06 0x1c3436686d30166)) (q (w 0x32a102c1171252 0x7d442240cb9246 0x7d613a827904ae 0x11d41aa80150825) (w 0x14544088868802b 0x177c30b81808827 0x5423844a3806a 0x30344bf81f4802b))) (q (q (w 0x9920fac5af0582 0x44e05c81130026 0x99616b854707ed 0x10e423386250f99) (w 0x73221cc5af080a 0x98a281c2450472 0x1eda366c25110b2 0x8340a3858f06e2)) (q (w 0x1c3607f85a908c2 0x9be2f6826f0bd5 0x1c3e3b28b730ecd 0x3c450584b710a1) (w 0x1ede000873e896f 0x1bea3e8c06915e1 0x1cfa422c7070052 0x1384301489f8052)))) (q (q (q (w 0x56c29282ee9143 0x120c27a8885097a 0xaec15f84d9030e 0x13d45d282ee897b) (w 0x10a417c83b485df 0x15dc4ac8920876b 0x61c1fd89030a42 0x1b7405884de89b3)) (q (w 0x121c0b9885489bf 0xbfc439485589ce 0x229e1b88146910b 0x24ec44448af879e) (w 0xbfc2f748898fc2 0x48c0ce80d89163 0x8c01040d9823a 0x9740b882688043))) (q (q (w 0x3462d2804501a2 0x2b3a12ec2cd0edd 0x47c09182cd80c6 0x6fc32e81ba9167) (w 0xcd619a8ada8cbb 0x1af44e5879f0815 0x9445e8868f05be 0x6c3e0440b857e)) (q (w 0x2e940e3401d803a 0x17a22dcc4f50b72 0x19922b1c5630aca 0x21b43b542c38586) (w 0x15963b687710e66 0x17a63b782b1070d 0x175c14f834503fd 0x7fe2cf85bd0a1e)))))) (q (q (q (q (q (w 0x286415c8b3f0ed5 0x16f41c3845711f6 0xcbc216886a868b 0x1b0c2de85e9068a) (w 0x29c21a2c76f070e 0xe6a22bc6c31632 0xc6c3da450f8a72 0x5ac0df4197832e)) (q (w 0x1060c88041039a 0x1e920b5c9570705 0x14f21c1c3db15ae 0x8f611e84e50a12) (w 0x54e274819302a5 0x1cba284c1871071 0x5c4253453d855a 0x3ac53345d789d6))) (q (q (w 0x175a2f4c5a9089a 0x7f2332ca750a16 0x77629c86a303ba 0x7f629a849f065d) (w 0x127c19782d30c31 0xbf42a046198772 0x7f20bbc51902ee 0x28bc4ec41fd8772)) (q (w 0xbaa17ec2f5076e 0x1afc19742eb82aa 0x6da1dcc49f0772 0x111c23e40418082) (w 0xf7c23f440f881e 0x12fc2e5847a888f 0xcba223c3df088e 0xf640b081e9111e)))) (q (q (q (w 0x7a60f48bf682c3 0x223c4488423065d 0x111c25f81e88847 0x111e034800c83d3) (w 0x12543d5449f80c6 0x83415c86cc8a33 0x16a41df80ff08c2 0x21622a0c73f0b7a)) (q (w 0x100c42445cb8572 0x41c3a586a38fca 0x1c323d2c3bf0f3f 0x1b7443d87ab8572) (w 0x1cb408387a51002 0x1e8a2a0c7430a82 0x150428c47a5892a 0x150633a821c8a33))) (q (q (w 0x126e373806b0935 0x1d043a4804514de 0x150233ac495000e 0x19d439f454181fe) (w 0x14663a1872d0a32 0x1cfc33ac78d0df1 0x10c3dc47b58a32 0x17ac2d681ca8087)) (q (w 0xbdc56e48398572 0xeb443482ef0176 0x60446f83550d0a 0x1d2c2018999074a) (w 0x53447e801f0982 0x176400387490df2 0x1cfc24a85190f6a 0x275c1e642ef8e5a))))) (q (q (q (q (w 0x17ac2f6858f148a 0xbbc3a143cd8b52 0x56201801485df 0x12ac3a045198e96) (w 0xac43a044ab800e 0x934035886e8d0b 0xbbc25585188f6b 0x1b0c40487b48957)) (q (w 0x1c17787410dce 0x1e7a28cc4ab029e 0x29a228cc519000e 0x5c42bf879f85da) (w 0x1ac5ad457f89d6 0x1d04022849a8f6b 0x1c255814f0a32 0xae4135832e8937))) (q (q (w 0x13c421684190ffa 0x133c40086dd02ae 0x29c42f980890b7a 0x41c04486850542) (w 0x15fc0588aae84d7 0x9ac3a58807008a 0xbbc24d84cf0542 0xcba20cc67504d7)) (q (w 0x1b0c055849b83fe 0x1d04255c5f30b52 0x1c1f382ef0832 0xf54074441984d6) (w 0xb443c487971396 0x54383877d0e52 0x128c323401584a2 0x2b745b380b50176)))) (q (q (q (w 0x1d1c37c8869075a 0x237c23a847106aa 0x100c003854f0d56 0x1ee42b089208177) (w 0x175c0ba858d09f2 0x5d627584610a56 0x17643a586db0175 0x2ee13582ef0832)) (q (w 0x16f42f986c314f5 0x7243a080ab0542 0xa8426788070e96 0x1d2c3cf81748157) (w 0xa841f380ab0956 0x9cc19b84b48157 0xafc171821903d6 0x11d41aa83270cde))) (q (q (w 0x247c23886ab11be 0xf043a586db0806 0x9ac05d86df0156 0x6fa055c2ef0a9e) (w 0xa7411c8041088e 0x168c06484eb043a 0x1cfa020c171008a 0x195a055c72d0156)) (q (w 0xaec3e38207171e 0x2ee40085d305c2 0x1b52055c0ab0e85 0x16f42fa87f5085a) (w 0x1b740588a6483d7 0x11f210cc49f07ba 0xce4210842506d2 0x1d2c135c44d0bea))))))) (q (q (q (q (q (q (w 0x862171c0010e82 0x8660008741068e 0x24f4177c30d0975 0x75c45e8577070a) (w 0x18ac1318267080e 0x2f4168883716f2 0xea432682190df2 0x1d1c24a899b0e92)) (q (w 0x10f427d893c8433 0x2ac10c82e2861b 0x21408281408433 0x21610e80df026a) (w 0x51c2c7837115f9 0xb8e2d4844d041a 0x340a280670129 0xb8c066844d020a))) (q (q (w 0x225c51c800c812b 0xd1c02280ff0336 0x1d0422684650f7a 0xcde15787b8828b) (w 0x1be435386e7012a 0x1d243968219028a 0x1cfc05580010e82 0x516208820a812b)) (q (w 0x1afc4458209065d 0x1be422685f907ba 0x1d0405580950f1a 0x1d2a104c0ab0002) (w 0x82404a82198562 0xcbc1c48a628413 0x17e427581710ae2 0x14fc2b6848e8673)))) (q (q (q (w 0x2bfc146832f0712 0xa362d4844d0bf2 0x2542fc84f9048a 0x43a082090156) (w 0x2b4c10540958156 0x11342fc81448157 0x25439f41458b52 0x826169870c812b)) (q (w 0x23fc3a5420b812a 0x1be21a3c095048b 0xd1c4a0874316de 0x784105c0950416) (w 0x11841e64347812a 0x17ec1a383e705a6 0x76a105c0950416 0x7f437c878d04f6))) (q (q (w 0x7f610580950bfa 0x19d21a3c2a30129 0x7f438d83470772 0x1cfc04a820b089a) (w 0x1d0a105c7a503fb 0x78437c80bd0e26 0x7f404a820b0e82 0x25040fe88930e7e)) (q (w 0x5f40da4095812a 0x4463168110836b 0x2e020fec6c315a5 0x19ec36e82bb044e) (w 0x1e5c00f82511756 0x79c310420b829a 0x174c234854c844f 0xda627f85d4868f))))) (q (q (q (q (w 0x94430d834706cd 0xd1e36e88010032 0xb3a1c2c14f13e1 0x2c0c15d87c70622) (w 0x1bc11842cf9756 0x1be1728bab059e 0x2d9c2ed86d90abd 0xeac176863a8463)) (q (w 0xd42ef806e859f 0xd60a6848312a2 0x1be3b588670eb9 0x15cc4fa852505dd) (w 0x17542e884fb117a 0xbbe2018a691336 0x203a188c40511a1 0x1d2c23083b984ca))) (q (q (w 0x1cb404a83bf0d46 0x1d021e0c78d0e86 0x139c40383cd8392 0x1e8a1eac3c1012a) (w 0xf043a183d515e6 0x160435c84a88783 0x5cc07f88a50cb2 0x2c52052c3dd014a)) (q (w 0x73c42981738d1e 0x79425380270cd6 0x200405880b702ae 0x9440f586d10dba) (w 0x139c24483c10b4e 0xf0422680a5012a 0x25424384e708d6 0x1c1c32d880e814b)))) (q (q (q (w 0x113412f87010752 0x254052874915e6 0x5ca052c78d0782 0x2943a04173840e) (w 0x19a2052c3c10002 0x80c04741118222 0xcf402e81f302a2 0x17633688fd06fa)) (q (w 0x27aa016c02d14e1 0x205c197814302ee 0xae44ab893303ce 0x1764428880d01ce) (w 0x1d2c2f9839a811f 0x1d0a0a8c0950a72 0xefc05281510d46 0x25a428741518f1a))) (q (q (w 0x5de2a785d90e76 0x1d0a0a8c1510e59 0x153c1e681e58ca2 0x24920a8c151014a) (w 0x28642c681dd08d6 0x79e19585f9089a 0x2942748151111a 0x64c44040a5812a)) (q (w 0x2920a8c5a7098a 0x151c44041eb848a 0x139c0a8c48702a2 0x1d241d4874483e7) (w 0x54437141f383e6 0x7ac3a481f3099e 0x1d2a0a8c0a5012a 0x29404a81eb8556)))))) (q (q (q (q (q (w 0x49407c849e83e7 0x1c4c0588203823e 0x1d0c0aa83e10e82 0xcf63c686fc848b) (w 0x27d4363862300b9 0x1a7c32786110c3a 0x13dc00e80b709ba 0x217c3898705150a)) (q (w 0xcf40038b6f152e 0x7612884030a9a 0x7402ec67d0db9 0x12bc0a881f3048a) (w 0x7605282db012a 0x17ec2f3845d065d 0x10bc1b641518a72 0x100c2e6846f0b5a))) (q (q (w 0x91c1bc84f30e96 0x13a43a182990ad2 0x7412585fb0a72 0x186200ec0a5012a) (w 0x223433a81f38bfa 0x7604a80a5003a 0xd2c52c40a58ab6 0x5c42d184a50952)) (q (w 0xeaa122c48709ce 0x5c42d184a905da 0x179c1974247890e 0xa6636185f303fe) (w 0xac0e6825b04d1 0x13240b885a302a6 0x91a015c4e9090e 0x1ed4376424789ce)))) (q (q (q (w 0xe1402280d5122e 0x209c209433d8806 0xe944cc86ab06f6 0xefc19e86f9029a) (w 0x25412387490806 0x1cd219ec403003a 0xcf439c8247122e 0x29400e80950806)) (q (w 0x169c4d540a58e86 0x14e414c874a867b 0x54c2c6864486db 0xdee10e81538b4e) (w 0x254052801d08c2 0x8e40c981bc814b 0x2941e6423989d2 0x2bec38c80f2870b))) (q (q (w 0x1d0442f87131066 0x29400e8403048e 0x25043a18385012a 0xd2c15340a5803a) (w 0x5c42d184a50952 0x542079c48709ce 0x17ec29c84e910ee 0x192c05542a78496)) (q (w 0x11342d385f50b3e 0x184082804e8157 0x1d2a027c31b032a 0x74052831b8156) (w 0x91404a4385812a 0xe6e43f8744848b 0xe14122844d0e92 0x29400e80950156))))) (q (q (q (q (w 0x2ae05280010e82 0x9162fc89530935 0x8b419c81b30055 0x1a32015c32b0b4e) (w 0x21dc0ee85030522 0xac28f832f071e 0x13a419585f9048a 0x2542d380ab0a72)) (q (w 0x18c200ec0a5003a 0x64061887b093a 0x7600e873e8057 0x58c052c67f0055) (w 0x29c30b40ab868e 0x1fac43140a78cbe 0x30e0be819510a2 0x7c4046c08d161d))) (q (q (w 0x58e05c80b310a2 0x2ae40080ab0db9 0x230419e85031029 0x14e42d3845510c2) (w 0x6562fc832b09d2 0x443348295014d 0x2c0c00f8785022a 0x832053c0f10292)) (q (w 0x232c0d9c2b901ce 0x11843a385bd167e 0x7c33442458b52 0x1e244a688d9177e) (w 0xa4605e82d1029a 0x2f22122c2450039 0x232c4b580e700a2 0xa4412281a50f96)))) (q (q (q (w 0x7416d819d0456 0x16a423081b2848b 0x1d8c0d9cb3f1196 0x16f400e82450ef6) (w 0x6cc1c342458112 0x742de82450ed6 0xc1c55485ea8367 0x232c4aa82b901ce)) (q (w 0x2e72122c5a9167e 0x1184122877d1072 0xb6c0d9860f0b52 0xc32168c01d09c6) (w 0x266c48989cb123e 0x1d2c3b084031846 0x944271886505a2 0x1e02168c1b3003a))) (q (q (w 0x6ce0d982d10ca2 0x39c4b5840d0cf9 0x1db4465822b0dba 0xb6c0ce81b30ed6) (w 0x23fc39641b3803a 0x1cda186c1b305a3 0xc343a0432b91fe 0x1eac59f430d8112)) (q (w 0x163c18384d88673 0xcf62d483d1079e 0x138c2ec897707ce 0x232c0738339003a) (w 0x2dbc3814339803a 0xce43be87370412 0xeb219cc30d0366 0x2fc1774385816e)))))))) (q (q (q (q (q (q (q (w 0x100c1c28b71155e 0xce43a5876109c6 0x1d24186801d10ca 0x1bc104805c817f) (w 0x6cc05f876d0e66 0xae407382e280bb 0x7402e8b3f1196 0x223402e406f8e8e)) (q (w 0x1be1dc805d80de 0x1ba05fc4f70049 0x6843e0406f85b6 0x1be037874a8367) (w 0x2e7430788390e85 0x1742d3806f0b92 0x1be230801d05b6 0x1bc02e82ab0e59))) (q (q (w 0x16cc0e542098e96 0x18e410b83248397 0xacc4068851038e 0x308c20183850396) (w 0x138c1df85d90412 0x30bc0378251020e 0x1be2037c743003a 0xb44037801d0522)) (q (w 0x8243c687068413 0x183c41c406f80de 0x2c4a104c5c905b6 0x6bc1c080331402) (w 0x8240e38217109a 0xacc230880d10a2 0x100c0e58c23070a 0x1742d385d900de)))) (q (q (q (w 0x74617825109c6 0x25b2037c7490e86 0x1bc02e81f3033a 0xc94428405d803a) (w 0xaec3e382b30c3a 0x1b745ce864d016e 0x138c1288c230456 0x76c39641f3803a)) (q (w 0x7402e828703e6 0x1d0202ec74900de 0x17400e806f90ca 0xae4106405d8e92) (w 0x16a423080ff173a 0x76e3a585bd003a 0x25042308265053d 0x1cb402e874b03b6))) (q (q (w 0x7320edc05d1282 0x17426041f38b32 0x8364ab85ec8413 0x8243b7867b0e0d) (w 0x76e0ed801d0456 0x1d2c0ed805d0311 0x9dc12c89ce8313 0x15c02a810d021e)) (q (w 0x87202ac18712d6 0x5a4118410d84ca 0xdac4b585270026 0x138c5d4822b0a12) (w 0xb6c307854082d3 0x76e02e81890b92 0x20e40ed81690e05 0x534201891f0b52))))) (q (q (q (q (w 0x172416d860f11ce 0x118402e801d0312 0x2ba45978ae282d3 0x25ac2a984b483b7) (w 0xec01b8b2104ee 0x255455786c903b6 0x250439b860f030e 0x74271805d020e)) (q (w 0x5a40c484030b92 0x12642d9893c806f 0x76e4018857154a 0x27c01d810b1625) (w 0x155459083fb12d6 0x1b240ed8b670aa2 0x138c0c38aaf0756 0xee1c0837d0806))) (q (q (w 0x212c05a848917cd 0x1c0c0d183ad129a 0x11d41aa837d0076 0xee20183bf08e2) (w 0x2c8405ac5530ba9 0x42e55780550212 0x1cdc37b81a30912 0xec20184e3077e)) (q (w 0x61c16989d483b7 0x100c27185a90e06 0x100c271810a8413 0x1d1c1df81a30912) (w 0xdc0ed803b0412 0x7402e818902d2 0x1744a0403788c2 0x118402e8037021a)))) (q (q (q (w 0x2e7425e8054806f 0xdc3a1403b8456 0x3fc19e8746806f 0x11341ee801d09c6) (w 0x163c43e4055806e 0x3fc22683dd114a 0x15601b805d00aa 0x1be2085c2d304dd)) (q (w 0xec3a3410d80aa 0x9ac00e874b11ce 0x2504396810d006e 0x5e4006403b80ba) (w 0x214322831d032e 0x21606682af043a 0xdc02e831b0075 0x1134042839a821b))) (q (q (w 0xec01b805d021a 0x15600e80550512 0x42a042c25b0fe1 0x16a402a85fd055e) (w 0x17401b803b089a 0x7403780378e92 0x2f8c37a868a8077 0xcc440182f7086a)) (q (w 0xbb438987ff0036 0x168c243889d0756 0x138445184030ef6 0x2243b684cf09b6) (w 0x1d8c00080070392 0x7402e80370076 0x16b434f8578806f 0xaec15f85eb0cde)))))) (q (q (q (q (q (w 0x1e545ce82450572 0xee2d488cd04a2 0xd7201bc0370e7d 0x5745894055822e) (w 0x2b940098b1280bb 0x61c5b0836b12d6 0xe04427406f8456 0x1bc5728013029e)) (q (w 0x61c5b0836b12d6 0x8ac33d406f8456 0x175419a83c48113 0x13f42d888f30bb6) (w 0x2b42085c22b1036 0xc4a02bc0571232 0xacc5a78acd17b6 0xaec1158187030a))) (q (q (w 0x3c408587c70d26 0x6bc14a861c821b 0x42c3e3810d15ca 0x138c115805701e2) (w 0x8ac0858057095a 0xbda085c0f109c6 0x9541d78b250802 0xe00180b7070a)) (q (w 0x1d2a086c5910e95 0x7401b8899069e 0x5a64a08734822f 0xa0bcc7150e6d) (w 0x56424e86390d02 0x232c0c380330356 0x1df2001cc2f12d6 0x142c472403391ee)))) (q (q (q (w 0xcbc2be8397011e 0x2b4026822d09ca 0x211c49985870692 0x14e41a789570eee) (w 0x742ec80030066 0xefc16d82b9006e 0x2dc159408f8b52 0x30bc4c4861f165a)) (q (w 0x2efc08840b784a2 0x2dc04780bd029a 0x23e15f82bb003a 0x24d436181ff0901) (w 0x23c3a585a90be6 0x23e15c8037022e 0x308c05bc33b13b9 0x9443f2891314d2))) (q (q (w 0x2a5424e8aee8223 0x25ac0c381ab0026 0x29a416c85d4822f 0x61624e86c50806) (w 0x3fc4128393044d 0x1445e687030dde 0x17542d681d70362 0x45c0c285d10466)) (q (w 0x172420182db0572 0xaec15f808f0222 0x45e00e80370a9e 0x120c454849904d9) (w 0x6260c384cb1156 0x3040d8800500b1 0x29a42ea8919092e 0x188c20183ad05ca))))) (q (q (q (q (w 0x250c002c49d0c62 0x23c0888403022e 0xdc2a782bb057e 0x24ca02cc67b003a) (w 0x16b42ec874712ee 0x100c02c84db0ba2 0x7415c808f0b92 0x564074405985b6)) (q (w 0xaec12888cb0006 0x61c0d58013057e 0x1d2c260896b09b6 0xae401b81c9021a) (w 0x12001c059003a 0x4440c284890346 0x1600382bb057e 0x6ac10e817d0f65))) (q (q (w 0x175437481d7104a 0xae400380050466 0xc088840300b2 0xdc2a782bb057e) (w 0x8b43af4005803a 0x9dc5f1817d0ec2 0x1a2c31b80c1013e 0x6c19d880305ee)) (q (w 0x29a44cd85d50aea 0x13842e8867b155e 0x100c088800509b6 0xaec15f80590006) (w 0xe00e80370a9e 0x25a438a88f90e75 0x1d0415c854f0bb2 0xc002c0370392)))) (q (q (q (w 0x175448c86468027 0x16620183ad14d2 0x23e35489190761 0x16cc24b80a1038d) (w 0x174453485d50aea 0xb2202cc0590806 0x29a42ea833b0d06 0x70c201808f01d3)) (q (w 0x1404467408f8382 0x100c02c808f02b6 0x175400d864680b3 0x23e2018aaf14d2) (w 0x3a208bc05909c2 0x7427084030bb2 0x29a2074c1c10386 0x3a400dcaaf0036))) (q (q (w 0x153c2ec8059022e 0x4c001801d006e 0xdc2a7808e8007 0x4e00e800709c2) (w 0x24cc29088db0ed5 0x1662d685730be2 0x17442e7840713b9 0xe001874281d3)) (q (w 0x17e42d4844d0525 0xae43a080370af6 0x2262001c0030002 0xdc00e811783ce) (w 0xb7a0acc741099e 0x1c54396815b8006 0xe141594185806e 0x65e201880d0396))))))) (q (q (q (q (q (w 0x136116804d0331 0x6661a285f30edd 0x7459f832b0ef9 0x1fe40b581768357) (w 0x25a42d481ab0a72 0x5ae01b854f0bb2 0x1cdc1fa85210a11 0xdc00e89410e96)) (q (w 0x16a401b816b06da 0x6143a0416b88c2 0x5ac3a04177800e 0xb43a5416b800e) (w 0xb600e80370d82 0x61625a882d13b9 0x6ae00e889902ed 0x20340be822d0d81))) (q (q (w 0x6ac00e81770006 0x142c0a841b1806e 0x5a429c81270e5a 0x7427084cf006e) (w 0x1a24141827282a3 0x1b0411685a302fa 0x72442f840305da 0x6ac0d881510e82)) (q (w 0xc01b874302b6 0x562001c01d02ee 0xe00181770002 0x72c48980b714d1) (w 0x24d41f98a70816f 0x27fc01889ea82a3 0x1bc400a80bf0286 0x39c0a8866912ae)))) (q (q (q (w 0x232c15c82bb05ba 0x8a401b85d9167e 0x30bc001821f0426 0x5600e82db033a) (w 0xdc00a84570ef9 0x91200ac0370432 0x172c4c440bf88c2 0xdc05f87730066)) (q (w 0x1dda019c01d000e 0xdc01985f3158e 0x5410c8033803a 0x274437e4015806e) (w 0x1b743c680e70162 0xb6c003819d1196 0x1d843a5801d0982 0x7401b8199002a))) (q (q (w 0x140b54015800e 0x7b40884005802a 0x249c61781cb032e 0x6243a340158806) (w 0x100c4938213016e 0x7401b854f0006 0x95c0c240bf8bb2 0x72c0e341118aea)) (q (w 0x61c4c8811104e6 0xda0a8c403124e 0x6240a8415982f2 0x2fc3a081591322) (w 0xc01b854f0bb2 0x16205fc007003a 0xae415d80e908c2 0x1ccc10f85a90b92))))) (q (q (q (q (w 0x95c34b811080b3 0x142449b827306b6 0x87c4c8818700b2 0x1c544c881890e66) (w 0x1405f876b0eba 0xdc2a785d9000e 0xac2002c01d0006 0x7243be87611002)) (q (w 0x249c10980b680b3 0x1640ac80b78806 0x136c2a784e1034e 0x2fe00e80370006) (w 0x249c05f80130e81 0x69c3a180590806 0xdc00e800509b6 0xae45e840058006))) (q (q (w 0x14e42d3834f0532 0x7400280370e96 0x12456388288027 0x4c086874b009a) (w 0x1c00284af006e 0xd3c1064013803a 0x25a40b587410572 0x14e42a785d90026)) (q (w 0x4e0038037000a 0x6c060809f0959 0x1b3c33182dd155e 0x12244a286330d4a) (w 0x2dc48f86690cda 0x249c00382290426 0x7400a895b0806 0x4c00180370a9e)))) (q (q (w 0x20bc33440138e86 0x4c0168004802b 0x100c493808e800b 0x138401b854f000a) (w 0x1d0c00e80030026 0x14e4210874a800b 0x29c4019859e8027 0x1401b81fd028a)) (q (w 0xdc00280130e96 0x69c0f380588027 0xdc00984cf09b6 0x1d04001801d000a) (w 0xa32009c0050002 0x4c01b80030422 0x1cfc002888d000a 0x7))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15100207189),(1,2089172),(3,6980034645),(4,69827377405997),(5,69823915677937673894011027),(8,17593863946245),(10,17531121683039033153880068),(11,5111761501465224958596606862622853),(15,62126769430560),(16,9002984003701568512133),(18,1955562061586669551620),(19,14228693133),(20,16980287575),(21,207993573600065674446534516754),(23,8560329651539981901849),(26,20937612821010695723215816508372746265),(28,314470018574778765169584701444),(29,42540468429276600926588043215648497705),(31,1099002018432221337),(32,1085493414545752104),(33,9408875414920392736913),(34,101715093651496),(37,999908531435061383),(38,9408924972111030116393),(39,1040449721154461736),(41,144128933447737351),(42,309519165554809374606010613785),(43,3837314606890198704133),(46,131234037019068516830590083078),(48,79723788034088),(49,84121834545192),(51,79723788017704),(52,84121834528808),(53,84122371432488),(54,648593671881523241),(55,309519165776215358180107296792),(56,139098421887000),(59,4686035998007196393489),(61,108313439240333),(62,139103254085684),(66,74357940935341591244529716),(67,1013427578131185728),(68,508960088569225241),(69,3099219650765100589062),(70,252566064106356253652892663812),(72,3763487110844574400551),(74,140203169316904),(75,1085481319381639220),(77,932341889620869256),(80,468401852191678500),(81,10268893333),(82,2069013773146070448918716305571861),(83,34155917931753215327674385),(84,1148557008301646037),(85,2535553769544134258031175164821528),(86,1085494519158989007),(90,563012083278118961),(93,309516142059515587780902273028),(97,69822255236749219491913768),(98,3099287203109908037636),(100,9002839860471919697972),(101,314473646348316744244521140240),(102,14429610036),(104,65289853261297492416692264),(106,10268876852),(108,65289078498047495389618217),(110,8117526774614708133940),(111,10000318516),(113,123709488275508),(114,117107988668468),(117,9408852906269715611783),(119,1099002018633785491),(121,8855477612801541177384),(123,172882053839338143530159245263333583298584),(133,311998673001175340491993325593),(137,238718269719232517),(139,77077913376034960928743465),(144,7969880750134456926341),(147,596759038729724023150615363636),(149,17114554581),(151,1080989267780247616),(153,563006583035355175),(155,106112939597965),(157,1842001386330562566),(159,8302007727800557142149),(169,9408924972110560223272),(170,106115288473640),(176,1153054010859249877),(177,252566064475322660323535798293),(182,36876001084446672572481586),(183,90718635196456),(184,125905154768936),(185,2028401908590386124312045854801924),(186,77077913362518663212990504),(189,604184865318429929678664278057),(192,14610384306913283522592),(193,30831335034323189283274792),(199,14295408692),(200,96218475716648),(201,127005338427432),(202,1148550411634614312),(205,1013428127484280985),(206,105565531840553),(209,8412152194057900466201),(210,139103657705574),(212,69827377619015),(214,9408852909568586023105),(217,238713322856415241),(218,6789194542828612812839),(219,8560118009300832780328),(220,8560081975006121230376),(221,8560118003803140194344),(222,8560118009300832550952),(223,8560118009300698333224),(226,140204712976606),(227,4648867771589467684908),(228,8322211925),(233,572025878662881305),(234,572025879065714767),(236,9372085527150213128245),(238,633902378396466153429483135184),(239,959349193935314996),(240,1148550409083887656),(242,1008875043524616245),(244,9445818456959042101401),(245,140203236270204),(247,69827377807425),(249,631423777976479276839243972660),(250,38388006963242143821864982),(251,968391030222299286),(252,69827176079407),(253,69825900986415),(256,792729751416569992),(257,972878684850651176),(258,170159794417140804296785481336710746079257),(259,30225543850846280074174468),(261,4169428084750654283801),(266,9039940546092263465166),(269,9076811516241478590662),(270,1425460),(272,8214690355266556165292223898001429),(273,5354823561848324623229600619634694),(274,35737148063761),(278,1148550411634647206),(279,572019279445303313),(281,53330676359185),(282,106114751782952),(283,97318524297256),(284,8892371076208741384232),(285,106112604012680),(286,9445872508951670333633),(287,1085481869137477684),(288,15905824860),(289,97318390079528),(291,8523427136951720247336),(292,1085481871016599694),(293,132504104607784),(294,132503030603816),(297,9408924972111030304974),(302,123153624596567),(303,8523409190180357349429),(306,77077876478042664596930735),(308,9002839868169239298100),(317,106115287646248),(318,572013783363690521),(319,468430990793318422),(320,15053106167432971141196),(322,105565532651573),(323,101715026550825),(324,105565532651561),(325,17114587340),(330,5838544903),(331,38386936975519726260879436),(333,463922444504342535),(334,1531956),(335,16979968052),(336,15436906601),(337,12953428020),(338,12952707097),(339,9408924972110090608680),(346,4169369527510876299296),(347,1135012671697289269),(350,1819524072808636460),(353,572025879065534511),(355,9002979499001959817349),(357,1153027619828400293),(358,959350843269783592),(359,8560320664684242632789),(362,8302025743848468627606),(372,69823768108488683844804761),(373,9445602264932789985320),(376,4612194985665198825513),(377,1013430326977044532),(378,117107988676660),(382,604182749218571719067552497716),(388,563012082607030308),(389,67103352950395507508256809),(391,261237918532968473),(392,563012082338471968),(395,9076798001593970188423),(396,9076838540037728886919),(398,1130504672546816052),(401,2535603291679657116653693771825196),(403,1010196855121254340687550840876),(404,572017632728326185),(406,68725987041312),(409,950360687451996212),(411,17114325044),(416,69219305198682468769243342),(419,2535548817783977116510075568324632),(422,1040451374381850710),(425,59380540940356),(427,35737148137504),(430,15053106176229332672544),(432,1842018978516606982),(433,7933059301985063698456),(435,28412966872742469168177156),(436,68726255485005),(437,508963387104108580),(440,15436669071),(441,1148557007630491841),(442,1148536116372553878),(445,9408924972110559215656),(447,563003284902903825),(449,77077212323192368895565956),(453,123709689569425),(456,4685981958661636341798),(457,1085480221950484616),(460,131956429430928),(463,1098998720098902164),(465,1112490274037334068),(474,1031443076219510932),(478,9261364524272049627284),(485,633902377916805766566206816407),(487,999917878962077846),(489,14832804046),(497,121504558719084),(500,15053106176229601189969),(501,4686036006255144214590),(502,981903480318443653),(503,73752444949314399923814453),(507,631421964366411451708906930366),(509,495453140528185385),(511,38388006891179600975142974),(517,47833118318639),(519,9445881507354026614992),(522,1139532216055480524),(523,120410818642060),(525,8523368657784918974599),(526,2109625631959061982451267304226820),(529,9445818456959042117785),(540,21104030014091880470053096371689832492),(544,828746454008995975),(545,12913288357382778961998),(548,38388006895683750626705461),(553,1139534415212847257),(557,123709353566277),(571,12483657775),(578,213861857525859),(581,563017030140936269),(582,25994783133577488414113798),(583,1148550411231920335),(584,9335137992517187502287),(585,1130524467044843668),(586,16108011625),(591,84122438541352),(592,47832111587335),(600,4686036002406920863831),(601,9408924972111030304961),(603,463925193283641369),(607,9445818456959042101453),(608,2072628),(609,4021822604766240997454),(611,3542202753600629358668),(612,1085494519158644788),(614,631423777755140872551546732710),(616,69826370871318),(618,35737282281494),(623,65289853135177458511552565),(627,128108608659496),(628,132506789404712),(629,132506789388328),(631,131957033582633),(641,132503634845736),(642,2576138397604089664175624717221892),(643,7231862348606625349765),(646,69825498636313),(648,2576138397908276654113774499119148),(650,68726725288027),(651,38388006967750691788636218),(653,1148541614467752086),(660,1787963140483522564),(661,8560320698773867495464),(664,2072640),(665,38388006918203398031073356),(666,9445881515601102069975),(670,139102448681024),(673,9445881516150522314959),(676,69827377897537),(677,1148555360443424943),(678,563000534513369133),(684,34156213156219589218418733),(689,77078245480487479785537713),(690,67707778565886061436469312),(691,9408924972111030395086),(695,123709488152729),(706,14832083066),(713,572019281996005417),(715,4058752127208774164559),(721,16443547700),(722,16443416628),(732,311998673001197845845612339246),(733,123709353918617),(735,1769943792292634630),(736,1148550411231862937),(737,572019281391788079),(738,8449599696438547390597),(745,562985691106353184),(749,508966138500735024),(750,391859351230611481),(751,3837386693622905561120),(753,1148539960636350516),(756,77077507516135194125549774),(758,1153061708313116862),(759,968391031027605556),(769,65289853135172510507507753),(774,9371513496330056687701),(777,140202162528403),(778,216055242866692),(779,218254266122244),(781,2028456387321843185379728806838293),(786,4686022496006152257583),(787,3252489),(788,3350793),(789,68726724927508),(791,572019281995767830),(793,3252501),(794,1153045214564909269),(798,1040453574210543748),(799,1581180),(800,1015872),(802,1148555359436914863),(804,8523409190731657134287),(809,1144031413340717080),(814,70126183868674899044253736),(815,3252519),(816,9445818456959444795598),(818,596756317982466026143079628840),(819,67076786397203),(820,217707194990636),(823,224854020571180),(824,69823350874153),(825,8449568142649289932933),(829,53330676416537),(831,30830006715617598387691539),(835,1144038014773264510),(836,9003096605238333579460),(839,4161183751),(840,3252551),(841,3318087),(842,2576175538527602074710204653879340),(844,222657145061452),(845,59926940852244),(846,12953051228),(848,27203708975707365537128454),(851,62126769250321),(854,15905841277),(855,7969952822022145548340),(858,8449622214436684669076),(859,3318111),(862,5838979091),(864,15301681193),(865,1148557009375387855),(868,468396903785209861),(869,73752887684684622807548052),(870,47284704755765),(872,15101305038),(873,1955562061588078952454),(878,434196),(880,3557138473),(881,15301746793),(885,1008889889078911009),(889,1153045214564819141),(901,31133160660864922755940356),(903,1144052858179387478),(904,1085487370991141009),(906,140203907539137),(907,140753663172792),(908,53332421566486),(910,8523368657784918950023),(911,38388006891177951707627582),(912,69825498456089),(913,8117540287059971874949),(914,8523395679932775022742),(915,137453853434069),(917,8449599695888791535749),(962,4362559520),(963,1148557009375371469),(965,69827377741886),(966,5704687641),(967,77078356160951921304895701),(968,5963711797206095146518466154110980),(969,47830903496724),(970,563012079385419817),(971,29139205824517),(972,1135039062794535017),(973,69826370846742),(974,2535581002712586730149090664161284),(976,4161183766),(979,140202162692249),(980,8523849820),(982,10268893316),(983,68725651185700),(984,8302025742199402209332),(987,15101231191),(988,17114325164),(989,119307280056404),(990,119307280056406),(991,69827377872990),(993,69827377872958),(994,8449626711987856973876),(995,222105711403052),(996,117108257234996),(998,3320765255823988736044),(999,56630687506439),(1000,8301994201055266644008),(1001,990910129816936500),(1002,1080989269122424916),(1003,1080989265095893016),(1004,69823350833184),(1005,571992889958408224),(1006,14227931223),(1007,69825498669118),(1008,572019281996005438),(1009,1148544913069760644),(1011,9445881510652964102334),(1012,69823350849574),(1014,38385719301231086422605830),(1015,972878684850552965),(1017,292768062317453333),(1019,563017027993190445),(1021,972895730905170073),(1024,434212),(1026,66498890031595289398247476),(1028,16980336855),(1029,9335097462319832735908),(1031,2072750),(1032,69827377856604),(1033,69823350874150),(1035,140204578291884),(1036,572010484829044761),(1037,68727664943149),(1038,990910129817288756),(1039,1581247),(1040,140750441873584),(1041,9335065929424986906676),(1042,132503030603828),(1043,131956697178221),(1045,8892402627796626964589),(1046,68727664713805),(1048,46732801245209),(1050,68725651185684),(1053,4685711708045015556121),(1054,9445746394417134690503),(1055,9002839860471583375411),(1056,1153045214161264733),(1057,73752887684684618646315140),(1058,684615318920396824),(1061,22542136057863),(1062,508950741915131945),(1064,3557081110),(1066,1040457422299242536),(1068,387356301359226901),(1069,9076843046387410673871),(1070,1144053407936053374),(1072,1148553160883421371),(1074,62128246136873),(1075,62129319895125),(1079,8892312541508280656008),(1080,2576168110887034289506732560728108),(1081,9002984003701568995476),(1082,25389729846883475479781397),(1084,936845491261546632),(1085,3099332256699643002901),(1088,1581230),(1089,508963937866588197),(1090,73752924578173869939130501),(1091,436896998315434009),(1092,534855082268683806469490794558),(1097,15101247700),(1098,4612194982366663966756),(1100,15435898921),(1101,572014334193737775),(1102,6107619413),(1103,16979255380),(1104,7969952775289411379241),(1107,1035949973442117782),(1110,131951059410985),(1111,8486502191785355755670),(1112,8449577176787116400692),(1113,7969952807728494854184),(1119,16106987561),(1122,9445881518899099713708),(1125,56628405936150),(1126,563012082606710825),(1132,218254736023556),(1134,1837530776884428881),(1135,563000535318634528),(1136,119860458823823),(1142,4160954387),(1154,56631627399209),(1160,69827377897573),(1162,137997098819685),(1167,8389361723),(1168,9408965508355497582782),(1172,391835709717291015),(1173,12027628455864977121286),(1177,631425591586592153365460287678),(1184,1581108),(1186,68726255427661),(1191,418872699906048006),(1192,3837386691975785865248),(1205,56628070391816),(1206,1040455223410622617),(1211,14967038078),(1215,68727664844845),(1216,69823350923296),(1220,55528894308372),(1221,972895723387936791),(1222,572024229395554366),(1225,1085494518219399313),(1229,8389353557),(1234,9408947495606255362220),(1235,73752887684684622807072900),(1238,3959857172),(1239,14967038156),(1240,4612194982366664065072),(1243,633902378470248625024578281678),(1247,84122438606985),(1253,56629211316271),(1254,255033179362054345897000714244),(1261,123709890928846),(1262,33853944789819433645621292),(1269,10402971780),(1270,38387564236863727164506116),(1277,69827377766485),(1281,9003002018649968648388),(1285,5839044633),(1287,436884899660742676),(1292,9445881521099398504670),(1299,1153061708313141438),(1302,9076770979996205965462),(1303,9002984002601856114836),(1304,69827377741889),(1307,9076798002144061571207),(1309,9076838537839242788999),(1310,69825095983126),(1311,572025878663061569),(1313,139102651064473),(1315,572025879736934462),(1319,8523358256),(1322,69823350849558),(1323,69823350874134),(1325,9076798003793396162695),(1334,1108005919353659542),(1338,1031444175731146949),(1347,6308945945),(1348,12819161141),(1366,572025879535558743),(1368,69822545518633),(1372,1153045214430691535),(1376,972895729361297556),(1379,6778429481),(1380,9408979023553500029150),(1382,47833453633555),(1383,117108257235078),(1384,47830433693704),(1386,51682885181459),(1394,5838782483),(1395,13503584176538181550119),(1407,1153054010859307213),(1408,508963937866604583),(1410,1040455223477985427),(1413,46734411726853),(1422,495453140528029734),(1425,69825901010991),(1430,55528894382125),(1432,1783478785128718412),(1434,47832916992025),(1435,572025878663061566),(1437,9076870068535266394247),(1439,56629010014249),(1442,9445881521099197178046),(1446,1220661),(1447,6308945939),(1451,4685941425714160476201),(1455,4685941425713019625513),(1457,436884902143983641),(1459,68726725238869),(1465,8523849836),(1466,572025879736934465),(1473,255033179472752825838554259477),(1476,3959857188),(1477,572024229798355023),(1478,123709488275664),(1484,3542193746401240424526),(1490,8389492795),(1492,62126769553453),(1493,53330676531225),(1494,47830433603591),(1496,30829748429675369062522886),(1499,1010196855158192875277879296077),(1501,1031445275444158597),(1507,240189082819664412155060797484),(1512,35738289086505),(1514,391835709247488007),(1516,807168341448905566681276162070),(1520,132506252427473),(1521,5839118358),(1525,15089900570886466060292),(1528,53882311630898),(1541,499956188252192790),(1542,69827176546369),(1554,8523595835),(1559,46732801286149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1615f82bb061d 0x19ec1ab82130409 0x1944374013829a 0xb4c513401b812e) (w 0xb643d8800803b 0x1be2019c7a70005 0x1d243a187470416 0x1304019872d006f)) (q (w 0xb436e40498c1e 0x184033800c805b 0xd4453a881c80b3 0x155c1fc8443104e) (w 0xc2ec847508e6 0x2372032c749077e 0x19bc35b8065065a 0x16b4290881b0f8e))) (q (q (w 0xae415d85eb0bda 0x7c2ec89770b52 0x130417087490e96 0x14d437c8037029a) (w 0x1d0c24a80330092 0x10543c740378e5a 0x1262d487870d86 0x18403389eb0271)) (q (w 0x9341c9842900f2 0x1e601986f880cb 0x1e5c05980bb0e8d 0x23e0a6874b0dba) (w 0x83c2f88249102d 0x5f429f838d0106 0x1e84428832f0572 0x1bac084824d00ca)))) (q (q (q (w 0x2cc05c812b0176 0x1dac3b786dd0162 0x16a40018049011e 0x20e03c8107006e) (w 0x6e2047c2ff02e9 0x1d1204fc17109d6 0x199401ac2a1006a 0x153c1df85d9065e)) (q (w 0xd205bc0030256 0x2dc18b800d011e 0x16a41df85d9019a 0x1d1c2a78003073a) (w 0x1d0c0418079006e 0x15f42d683ee806b 0xe743d082b91242 0xdbc28d80e707b2))) (q (q (w 0x20e00185a90436 0x2b2404187a70e0d 0x16a4001821b06de 0xc1ec839d0bd2) (w 0x20c07180028107 0x17dc4db4083806e 0xe0c03487ee811f 0x3205bc3db02aa)) (q (w 0x2da05dc49f0fde 0x20c37c8003073a 0x19c039809a8107 0x86c1b28b8c8137) (w 0xf641ce85e90b52 0xc7a01bc003006e 0x1d12025c3710096 0x7c4070872b0b72))))) (q (q (q (q (w 0x4143d08851001a 0x184c02583d701ce 0x17643a583d305a6 0xb6c001839d0b52) (w 0x12e3a48037011e 0x185c48f854d0cd1 0x1b7439580b307f2 0x7c40c685b90e8a)) (q (w 0x3c07087a110a2 0xc5c1ba800d01ce 0x1d2c128861305a6 0x12c1b987490e8e) (w 0xc1ce85a90bb2 0x2504041803705b6 0x12e0e28037806e 0x99446281cf0149))) (q (q (w 0xe9c37b88010dba 0x20e30784af0006 0x23e4998915040d 0x53415c80b90ba6) (w 0x1cb44008bab0dba 0xdc04187490e96 0x2de02580330b52 0x2fe17081090f41)) (q (w 0x73c05f82b9011d 0x1b7405c8265118a 0x1db4399876f1002 0x16a40198083016e) (w 0x12e025860f006e 0x214415c817d0999 0xc541eb80e70f42 0xc1ce85a90a8a)))) (q (q (q (w 0x38417d84928107 0x2202047c613001a 0x4ac197808f0c8a 0xe742d48a3b07a6) (w 0xdc0418003011f 0x17f431a404b8096 0x1f8c09583ec816f 0xe741ec86490006)) (q (w 0x12e001804b006e 0x207400682fb065d 0x28ec066812b07a6 0x12c01b839d0b52) (w 0x90c04940c18006 0x341cc806700ea 0x4f43dc810306ee 0xc541eb8545062e))) (q (q (w 0x3042a283f70b52 0x1d60018037073a 0x1d603a804b1281 0xf64075864905f9) (w 0x12c03a85a5073a 0x1cb201bc003006e 0x1c5401b4035806a 0x1243a54035806a)) (q (w 0x200405286dc8097 0x124c49940758dee 0x10a41a180b10572 0x1cb42b586dd1756) (w 0x1d4095832f0a26 0x12bc02483a70106 0xc3d382a709d2 0x21840e681cf0a06)))))) (q (q (q (q (q (w 0xdc0a985390b52 0x23644284049806a 0xaec0be866900eb 0x6405f81b7057e) (w 0x1bfc40086dd02ae 0x7340e780490aca 0x54c43082850a06 0x14e427482a70f4e)) (q (w 0x16a42ec8035095e 0x12600180370a9e 0xdc024837b0069 0xd42fc8160806b) (w 0x1bda01ac003006e 0xf5a01bc7050076 0x2cfc07382b9114e 0xc1ce85a91196))) (q (q (w 0x221201dc747006a 0x22439640498b42 0xd401986f90127 0x1d0c3a4803b03d6) (w 0x183c0498036814b 0x22fc01980a50b92 0xc041808f006a 0x145e840378076)) (q (w 0x1cac5638774800b 0x1ce4309800d01c2 0x1c141e98a3b000a 0xe742d48083006e) (w 0xcc01a80030076 0xc02580378e86 0x12445087448077 0x28dc07d800d01b6)))) (q (q (q (w 0x16a437c83db07a2 0xec01a8003073a 0xd4002872c8077 0xde01b803b0e2a) (w 0xd403c80930e91 0x121c3e281f28077 0xdc40408a75065e 0x16a41eb814706ea)) (q (w 0xea025c5a5073a 0xb1a01dc0371282 0x12a03cc5a5012e 0x28ec08283d70086) (w 0x16a44128079001a 0x10e09580cd073a 0x10c025c2330dcd 0x68c01d80030e5a))) (q (q (w 0xdc01983bf0df2 0xa8c4d24043806a 0xdc2d4803b0086 0x2dc39640378e86) (w 0x45c45f403b800a 0x10e01b8035099e 0x276c324827f0e8d 0xec2d282f5076e)) (q (w 0x3ac01a80330df2 0x146c07383d9073a 0xdc2d4821b060e 0xce23080430006) (w 0xe741ed87c9145d 0x1dc06540358b4a 0x238404c40379302 0x9341c987110726))))) (q (q (q (q (w 0xefc16086cc8077 0x18fa021c0330e9a 0x1cb434e872d0806 0xcc3a6804300f3) (w 0xcc3a640438e7e 0x20e27384a48103 0x113c57f8491065d 0x17e4330408f8bfe)) (q (w 0x8dc1004093891e 0x4b440f8142812f 0x215400640998206 0x2961ce85ab1476) (w 0x19e03980670475 0x33c09681370271 0x11142258340816f 0xf743028422817f))) (q (q (w 0x32e1ee82e88183 0x3fc09182cd1581 0x12606d8048819f 0x48c08f80c7093d) (w 0x38604b880e81b7 0x3a622782b9115d 0x3ae00681011459 0xef2081cbd50da5)) (q (w 0x1684041410d8afa 0x4462798083890e 0x14a08bc6671399 0x4ac04940538296) (w 0x78c15b4093883e 0x48e39384170b8e 0x16bc3d484c30b9d 0x208411a8880826f)))) (q (q (q (w 0x4e4154807a827b 0x1ee09683a10776 0x1c2a09cc49f0235 0x3c440c81130e32) (w 0x50e21b8ad504a2 0x5163ad88870ee1 0x10142348ad50e15 0x52e06b8202828f)) (q (w 0x2dca0a8c8430019 0x2ec403a41118222 0x1fcc13140758cd2 0x4a446c864282a7) (w 0xb1414784330f42 0x200400c85b7184a 0x4a612882630166 0x59c32a84850af1))) (q (q (w 0x56e094830e82b3 0x14a20b3c1a50ef9 0x247c2a68669038e 0x26b400a416984a2) (w 0x5ae29e8758802b 0x23a00ec5fd0039 0x1d9a047c4251012 0x5d600187710086)) (q (w 0xf642278b050149 0x200405c815882ef 0x2412885af0dba 0x26604c800c82b3) (w 0x1cb40bcc60502c1 0x6263028716830b 0x65e5d284c3123d 0x66639e80330e61))))))) (q (q (q (q (q (q (w 0x6963ae80330ee1 0x2e0a049c4550125 0x54c52a41a784a2 0x18aa0a9c2510582) (w 0x180411e41ab8d36 0x6e616088588363 0xb145c4887504e9 0x14b419341c184a2)) (q (w 0x1a3c0dc808a8387 0xb0452b86dd1002 0x94c02687e68373 0xcc3af404d8bf2) (w 0x2043a041c58ef2 0x21440d98ad08397 0x72444f41b381e2 0x75e0e4873e839b))) (q (q (w 0xaec0d341db8e82 0xb94170880103a2 0x9444e5814d0dba 0x78e11b887883a3) (w 0x165a0f3c00310b9 0x303428885e50ae6 0x54c29841eb8582 0x7b644f874082a7)) (q (w 0xc3a641f38102 0x54c0f983a703fb 0x10e440841538e96 0x1f0c3c587df0a2e) (w 0x566488815883e7 0xcbc03384590131 0x5643a480651326 0xc407680530dce)))) (q (q (q (w 0x1d1c396804300ea 0x7e409480090e82 0x2e405881530b5e 0x54c0e9850d0dba) (w 0x3c40b140538396 0x14c032c6dd166a 0x19e001875a80a7 0x9440fd81a70db9)) (q (w 0x14c0e581290012 0x122c0a1407582a6 0x1e4a04cc5af086e 0x10d423484050d42) (w 0x44c38c8a8702d2 0x21440c5818d04a2 0x14c03a809901e2 0x1014140407582a6))) (q (q (w 0x2c0458e82628133 0x4a629384d708da 0x2cc05c8beb06b9 0x11a40a383c88287) (w 0x2edc38541478e32 0x135c3e783c70276 0x42438c80b30172 0x74403a41438286)) (q (w 0x5dc3a2405380a6 0x1cfa03ac7410e7e 0x58e3a08159830a 0x1d1c3a1891100e9) (w 0x58c3a140758396 0x54c03a81778e92 0x1d636e80bd00a6 0x206c1288b230a09))))) (q (q (q (q (w 0x2cc05c85af0a46 0x5dc03a81530dba 0x14c36e80bd0396 0x45a05cc06500eb) (w 0x2c8c00482c50226 0x94459a80f1096e 0xc840cb41178b5e 0x19dc35882c90812)) (q (w 0x1b7405e85bf0276 0x6340c5816917e2 0x3c425b811310a2 0x2e408b8251166a) (w 0x1d6029815300ea 0x2e62046c2bf0119 0x15644418bf10a4a 0x23426b84b7034e))) (q (q (w 0x2144089879d0166 0x1e3436e82bb057e 0x9444008b3501e2 0x1d340ca8748811b) (w 0x174c15e40b98e8e 0x10ec51e878b0212 0xcfc0ea81370442 0x44e00087a916e6)) (q (w 0x1f3421d829b0049 0x6ac13389dd02ca 0xcfc0ea82c3135a 0x1d0a012c7a916e6) (w 0x9604680250226 0x1d34089c0930e91 0x1d0c08bc00100ce 0x14c0468065004a)))) (q (q (q (w 0xd32012c15300ea 0x16ac10d8123027e 0x1cfc22783d90c7a 0x172405887410e8e) (w 0x9403a82db02a6 0xe2410a4065817a 0xe7423d83b70c12 0x113c1ec8b8d083e)) (q (w 0x17242ec87410e7e 0x2c403a82db02a6 0x9405e8065095e 0x14c3a180250396) (w 0x189436940258dba 0x3405883790062 0x3bc1db84791036 0x1d142d08bbb017e))) (q (q (w 0x107c3a488bf1142 0xf641ce800502c6 0x16bc01283a70e82 0x68441d403182a6) (w 0x30bc5588831002a 0xc439f80bd0356 0x56a00ac153004a 0x9400a87431562)) (q (w 0x12843f68800802b 0x6cc0598251166a 0x72c00ac025002a 0x14e00a81170063) (w 0x1572002c0050049 0xde41c58521115a 0x1439681ad003a 0x19c22a841f0256)))))) (q (q (q (q (q (w 0x138c2a780310002 0x543a6802500a6 0x760018144800b 0x1cb42fd82870e2d) (w 0x1d343a187490026 0xc4002802502a6 0x11a41e24013802a 0x14e13387af0212)) (q (w 0x4240a181470169 0x5743ca82170206 0x40a032c05500a6 0x1543ca88350252) (w 0x138c032841c80eb 0x154029815d0f2a 0x16b42c2810c80cb 0xa2c19785450be2))) (q (q (w 0x169c0d980b1076a 0x247c032408d8256 0x2cc084810f028e 0x574046874700ea) (w 0x23343a2805500a6 0xf94044872d05a6 0x74009874d0e86 0x5401883bf000a)) (q (w 0x1637c8153004a 0xfea009c1c91089 0x562c988cb1316 0x94413081570221) (w 0x960ee8a18803b 0x1412f815512d9 0x3ec08080ba8063 0x1560aa805381b6)))) (q (q (q (w 0x1d0c3a380310e81 0x19607f80048063 0x961c484510049 0x14740e7867f02e5) (w 0x20040ab80190106 0x172436e80b10d6a 0x94400283df0912 0x15602a800480eb)) (q (w 0x7bc3bb840b0305 0x20e01880290582 0xf7c396860503d1 0x1d0c0418005011b) (w 0x7643a540838e92 0x2ce2ec803103de 0xb2c1758a89036d 0x21c0aa824b0c0a))) (q (q (w 0x20c3ab84e90166 0x143a18001077e 0x10bc23f40838062 0x204c58085c306f2) (w 0x7bc3cc87770306 0x176416d86090582 0x1d0c1ef80290a9e 0x1cea059c0050062)) (q (w 0x153c097873509be 0x52a05ac00507be 0xf7c01480b502aa 0x2cc00280310e86) (w 0x1d0c000873f0106 0x1d0c05c80838062 0xf7c26f87448167 0xc43a1800100ce))))) (q (q (q (q (w 0x35c00240b5800a 0x1b8c05a874a8177 0x20c03380290166 0x20e01887430002) (w 0x20c014801d0e95 0x942b3401d8062 0x1d4273874d0bf2 0x1d2c3a18083003a)) (q (w 0x1200ec0310052 0x554012c7ad1166 0x21541ef801d0e5a 0x1cfc04180050e86) (w 0x1d1c01887430002 0x963e88024803b 0x2aa018c8830c35 0x1d600e8005020e))) (q (q (w 0xe9c25780290e96 0x22c13140838396 0x2ae002810704c2 0x2ce1ed839d0e49) (w 0x2d63d0868f0155 0x20c1608251074e 0x2f626e84de8107 0x1d0405fc3db00a9)) (q (w 0x3ee0418199000a 0x3ec081c0290e95 0x18cc32f87908213 0x94407a80aa821f) (w 0x1408383668157 0x94413182610032 0xb24202891e81eb 0x21440f880f51662)))) (q (q (q (w 0x43c33c80ab0f42 0x41c13082630032 0x6600e8251000a 0x3ea087c0830e59) (w 0x12bc1d380830032 0x10dc07a40198212 0x7407dc3a70107 0x20aa084c4af0032)) (q (w 0xf4c408853b10b6 0x160c2ca807b07f2 0xe8409680af0b16 0x1a424f806b0f5a) (w 0x35c12584e90032 0x30c0de407b800a 0x13a4002815500f6 0x33a03dc10f0496))) (q (q (w 0x55409e40af87b6 0x119403d8607000a 0x642ec84af003a 0x1d9200cc10f0b92) (w 0x42400282ad017e 0x1cb200cc10f0032 0xc3a6807b947e 0x1d9c0f78730817f)) (q (w 0x12bc00e8003017e 0x10c00c81db0032 0x2fe257801d0032 0x2ab461286950785) (w 0x7e4004801d086e 0x28c10140098b5e 0x1405f815501b6 0x12bc00e846507c2)))))))) (q (q (q (q (q (q (q (w 0x12bc00e80430032 0x1d439b40198032 0x2641b4401d8032 0x10d4218866f0d32) (w 0xb407a82bb0f8e 0x41c4e58347165a 0x743968251000a 0xa43a5801d874e)) (q (w 0x1d2405e8030805b 0x11e423d83790bf2 0x1b741ef83a7020e 0x200420f8455000a) (w 0x150c4ed847a8063 0x115401884950bf2 0xf7c00c872d0e9a 0x1d0c014874b000a))) (q (q (w 0x643a3402d805a 0xf1c09981c68063 0x2ac3d0885103e2 0xc601882db074e) (w 0x3d440084671105 0x12543a480310a9a 0x64002874d03c2 0xa43a58251074e)) (q (w 0xf7c0124031805a 0x55401880258e86 0xb60e58005005a 0x1ea43c5833f052d) (w 0x1cb41d382c116e6 0xa43a5802d003a 0xe9c0418024803b 0x1400e8155005a)))) (q (q (q (w 0x12c4004401d8e82 0x20c00384950a9e 0x1d0a004c019086e 0x1d340ed80090f6e) (w 0x1d0400c801d012a 0x6e200cc0810013 0x643968005020e 0x10a00cc009077e)) (q (w 0x640aa8009015e 0x154004401d800a 0x941ee8742804b 0x6400e8009000a) (w 0x6740fb80048013 0x66021800900ca 0xefc0d286710e65 0x2b0200cc0190012))) (q (q (w 0x641ee8009033a 0x4d40a0401d800a 0x4042b7844f008e 0x7406380d3001a) (w 0x226200cc0050032 0x404004839d0e3a 0x54004401d800a 0x2d341db40158a46)) (q (w 0xe743a5842b0b3a 0x1dbc0748b3e804b 0x3fc00480430efa 0x6401282ad000a) (w 0xf74021876e804b 0x94156800507b6 0xcc44ee40258032 0x116404c832f1022))))) (q (q (q (q (w 0xb14457866f08be 0x2cfc5638b8b0572 0x16bc0048ab10dc2 0x1d1c016c00501fe) (w 0xecc4ee83e28063 0x1da453a83310b42 0x113c22f8459135e 0x2b1c15c82c5115e)) (q (w 0x2455886e1167e 0xc41ce800501fe 0x11c0bc876a808f 0xc62a780190062) (w 0x1efc3a883310385 0x19bc217844f135e 0x2b1c15c82c5115e 0x2455886e1167e))) (q (q (w 0x1daa02ac00501fe 0xc402180550182 0xc62a78019000a 0xf6c032c0430f79) (w 0x941df80050062 0x16843298872804b 0x117c22c817514ea 0xefc08388af089e)) (q (w 0x5d2018c0050066 0x71401883dd07b6 0x2cfc56380e70572 0x94018c77f1196) (w 0x2401983bf000a 0x109c17c8a02804b 0x11643b6832f0086 0x22bc2cd845308be)))) (q (q (q (w 0x5415c87750f02 0x3fc0048b3f158e 0x10a03ac019000a 0x1df4229876b1486) (w 0x9400c800500ea 0xb40238054804b 0x560128747002a 0x141ed83bf00c9)) (q (w 0xefc0028031002a 0x1fea00ac0090066 0x2dc0364025862a 0x4741f683d3001a) (w 0x6407f8a6d145a 0x106c56785ab0012 0x141ed8015073a 0x1b44065402d8086))) (q (q (w 0xb43a14031804a 0xb41ee8030805b 0x5600c8005002a 0x340bd800b14e9) (w 0xf6c00e80490b42 0x2b424384cf000a 0x5444c88bf0d82 0x3040f2400b8012)) (q (w 0x1b040d8874b09c6 0x1400c88bf1132 0x2400a800b0e7e 0xe9c0f6874a8017) (w 0x107c39140158016 0x6608f81250f5a 0x2744df86730019 0x1d7c0ab84410056)))))) (q (q (q (q (q (w 0x8cc56388010dd2 0x41c39880d70dba 0x1b841d3800b000a 0x67c5ec401d8012) (w 0x1a4c21a88cb10a2 0x9843e380f50116 0x140838bd10dba 0x2412884a10dc2)) (q (w 0x240ce801d0e5a 0xf7c00c401d874e 0x240ce80bb000a 0x26b200cc01d0e86) (w 0x7600281070382 0x2d2015c00b0e81 0x6a4224402d84a2 0x1b2413887190792))) (q (q (w 0x2d3c33486dd0c2e 0x2ac459b8437003a 0x2412884a10dc2 0x1d1c05588ca803b) (w 0xe9c00580090966 0x24563874d0e8a 0x1d241d3802b003a 0x247c202816c8063)) (q (w 0x1c640e384350b66 0x2ac01680f51196 0x7400482510dc2 0xb61d382db0056) (w 0x6bc1c08ae500b9 0x85c426817f0142 0x9442508005020e 0x1af44a740338012)))) (q (q (q (w 0x262444a83090b72 0xc4019802d02be 0x2412884a105b6 0x761d3802b003a) (w 0xcbc55c82e705a9 0xbfc01f839f0f5a 0x16ec20f85a1076a 0x180c1ef874501ae)) (q (w 0x143a183df0012 0x5600a8019003a 0x5600a87dd0055 0x150c25f840f065d) (w 0x3ec01540198bf2 0x5f40558850803b 0x226400e874d045a 0x5401583a7117e))) (q (q (w 0x2400a86c10012 0x1d34338808c803b 0x5445f8899009a 0x2c00e87430012) (w 0x2400a86c1000a 0x20b42998742800b 0x1d34000889d0b5e 0x136c0ed87410e7e)) (q (w 0x140018009002a 0x10bc18540058016 0x3441d180ea8013 0xf6c3e48171008a) (w 0x2e00288b1073a 0x21200ac0050981 0xf44f6401d800a 0x134450588ed04f2))))) (q (q (q (q (w 0x8ac02b80f10582 0x144a0402b89c6 0x13440738888805b 0x1c2018c5230582) (w 0x543a54033800a 0x10e24a8030807b 0x15a2023c00500f9 0x148414e85030d5a)) (q (w 0x296a024c0050f86 0x324197800d07e2 0x1f4c026c8b10746 0x1f24022800b07b6) (w 0xf4275804880ab 0x10bc06680a48093 0x1c14523878b0e06 0x15e00282c1007a))) (q (q (w 0xf6c3e980350099 0x15c3e480450016 0xb040b885a30092 0x1724232860b000a) (w 0x152005c5d9007a 0xd400281710b46 0x2c1b14049800a 0x143a080490dee)) (q (w 0x102005c0051282 0x1ec01e4041800a 0xfa005c00b0093 0x1be400285a3008a) (w 0x144a0800b0e86 0xf6c35787a88017 0x1d0401e8005073a 0x15600281de809b)))) (q (q (q (w 0x15e1608b5707d5 0x343d885891675 0x168c077841f1776 0x226424384cf07be) (w 0x15c44c853b000a 0x1ad4179832f0a9e 0x1401e83df0f92 0x1961158a4e80bb)) (q (w 0x1d0c02e88bf00ae 0x134396803d0092 0x2e01686f90016 0x152c53a83d301b9) (w 0xe8c3a6821d0256 0x1140b8831d0666 0x12600580050f92 0x17c11f83930e21))) (q (q (w 0x6c3d68055001a 0x1409587c9104a 0x2504396804b0037 0xb5c5a2404b800a) (w 0xf4c10e84930a8e 0x136002812b14ea 0x118c2a2833707ed 0x1d240378747009a)) (q (w 0x1d34396804b0c1e 0x11944a087c90b92 0xf400580490396 0xbfc00b404b800a) (w 0x55c028811d0f5a 0x12bc1b5896b09de 0x8ac1ef87c90b92 0xf44a0872d0e92))))))) (q (q (q (q (q (q (w 0xc6410e4017800a 0xcbc20f85c5100a 0xbcc3e483df0d6a 0x1d1c00285a7090e) (w 0x1d0c3a685c1002e 0x1be400580490096 0x87402c81e28017 0x5e00284550bc6)) (q (w 0x1d0c01687210e59 0xdc5b140498396 0xb040a687f7131a 0x12400540378b5e) (w 0x27c14e85028093 0x2b940be8749000a 0x440288bad018a 0xe9c0a68a0f022a))) (q (q (w 0x14005804901e2 0x20fa025c02d0e5a 0x5f456882770162 0x92c0df81b700a2) (w 0x3c40b885a309d6 0x1d0a026c00504f6 0x2f8c15a404b8096 0x3c438c814d0622)) (q (w 0x124016803d0e5a 0x1263a1804b0016 0x14025c0e30e81 0x14025804880a3) (w 0x9e425c874680bb 0xb04606802f078e 0x1d3202fc0f10b5e 0x134396805f0126)))) (q (q (q (w 0x1743a4803d09d6 0x1d1a026c0490016 0x3c4317805f09ce 0x4ac1c5801680bb) (w 0x5c35386e6802f 0xf402e806d8e9a 0xb4396405180a2 0x124026805100bb)) (q (w 0x6a424640498016 0x1d1c5af87db1302 0x212c1ab88990396 0x26044388a30809b) (w 0xd5c0e585af0fb6 0x13601e804d095e 0x1b9c3a183951719 0x1460a681490e82))) (q (q (w 0x1443b180e30ed9 0x136002804d029a 0x13411587d90395 0x140258742809b) (w 0x124026814d0097 0x2f8c495404d8016 0x1a4430b8ae5159a 0x24a41ab866901e2)) (q (w 0x14626a87850022 0x13943a3407181e2 0x24c3a6827d00be 0x1c40a6803d0e86) (w 0xae015810a80bf 0x53401e805f0e92 0x124005804d00e2 0x1a432e400b80ba))))) (q (q (q (q (w 0x11437c4049801a 0x64414f404d800a 0x17e00280630376 0x1a40dd8193053d) (w 0x32402f800d0092 0x243c5405f800a 0x1ea40e540098582 0x2c3a5873f0806)) (q (w 0x1d6005873e80e3 0x76a038c01500e1 0x1f61df800b147e 0xbb43bf82410d11) (w 0x1d2c00383ab09b6 0x1f40f3875b0c1a 0xc1df85a30082 0x10600280710016))) (q (q (w 0x1dfa041ca3f0079 0x1e0c3068867048e 0x2c00180830eb6 0x21943c14083800a) (w 0x104041807d0eb6 0x106005800300e2 0x1043848a3f0025 0x4e038800b0006)) (q (w 0x1cbc39e807b0391 0x1400580031282 0x7f2009c01300e2 0x4c39080418016) (w 0x4c03c80748027 0x1413440138082 0x1c6002818e8083 0x169203ac00501c9)))) (q (q (q (w 0x142d14079800a 0x20e002821c80fb 0x332042c0050bdd 0x14062408b800a) (w 0x25600281a2811b 0x38a04ec00501bd 0x14093409f800a 0x28e002831c8143)) (q (w 0x208a052c0050991 0x1417940ab800a 0x2c600280d4815f 0xe8a05ac0050f91) (w 0x1429540b7800a 0x2f600281708177 0x9ea022c0050089 0x1401c40bf800a))) (q (q (w 0x306002816e8073 0xd2061c00501e5 0x4c3a14005800a 0x1fa43fb80f6806b) (w 0xb04194852f0a5a 0x434380870b5e 0xc8a043c1870006 0xb0c0d487f704ae)) (q (w 0x61c5af82c10fd2 0x11da062c4db0b5e 0xcbc20387cd003a 0xd7c4088b67174a) (w 0x1fdc51884f30a16 0xb043e185210142 0x294243800b00fa 0x762d580ad0b5e)))))) (q (q (q (q (q (w 0x2f402284e700bd 0xffc167405f80fa 0xb04009800b0e7e 0x13ac05e83bf0143) (w 0x1d1a052c081007a 0x122439f801d018a 0x204052803d0016 0xd40058892803b)) (q (w 0x1d2402e801d014b 0x153c0218754803b 0x2c00e803507ba 0x2c37d816b00be) (w 0x1ef401840438e96 0xab41df86f90e5a 0x742a7874b092a 0x203a018c7470026))) (q (q (w 0xe429084c50326 0xbb418186f7001e 0x139c05d880b00be 0x2c01884870b56) (w 0x10c3a582ad017a 0x15bc41e819a801f 0xb41ee80450c12 0x153c2e480350bb2)) (q (w 0x3e00786f9003a 0xe445d4818b03d5 0xc600e85230582 0x1aec30a83611615) (w 0xd64263843f0d66 0x3b42b985b50976 0x1e6c2f088ed0fc2 0xc402e40358a46)))) (q (q (q (w 0x742a78495077e 0x38437340318e8e 0x74396874b045e 0xd2c1818023004e) (w 0x2ec03e80bd094a 0x153c061800f0016 0xc424384e7003a 0x3c050872c801f)) (q (w 0x2f401884e70186 0x3e1df801d0a9e 0x17400780650039 0x760e5800f814a) (w 0x7400180010ee1 0x2c00780670026 0x504098803a8017 0x3e082807f00c2))) (q (q (w 0x3c006809b058d 0x10bc03b86e5049a 0x1c140458a31131a 0x16bc1608079008a) (w 0x94365400f8e96 0x2d41ce80790e8e 0x362009c00b07b6 0xf6c07f83050042)) (q (w 0x3c1448085000a 0x1be2007c00b00f2 0x269a007c00f1486 0x2141ed80ff0242) (w 0x2c1ce8079016a 0x1cfc00786f9003b 0x241439b400f8e82 0xf3c02280b3060e))))) (q (q (q (q (w 0xf6c07f801d135e 0x1cbc39886f7000a 0x16005800f0e6a 0x2c04a80370e95) (w 0x760058744801f 0x1cb40028015001d 0x30402040058e86 0x7ca007c07900ea)) (q (w 0x8627a8ba9174a 0xb0401080330e95 0x2c2a787d70e02 0x1d2c5ba80128047) (w 0x1c8400280231486 0x8400a87588027 0x1d4c2a787d50582 0x4e00280130016))) (q (q (w 0x1d7c26e80210079 0x14009800b0582 0x11c488876e8027 0x2c00280130ed2) (w 0x27ec01e40058e5a 0x160168743000a 0x152009c2390105 0x18c0a8800d0232)) (q (w 0x4e03c801300d2 0x12010c07b0009 0x8400281d70206 0x244439a4005805a) (w 0xf1c60581f48043 0x8e07882c109a2 0x14a002c0050e85 0x9600283dd008a)))) (q (q (q (w 0x9e2ff81610e81 0x9c3b180ab0e09 0x1bf4022803e804f 0xc60028079013e) (w 0x61c44d80f70fd1 0xb043c587c306be 0x742d784e112fe 0x9c3a5803107d6)) (q (w 0x1d02013c0050582 0x241f54025804a 0x141ee803d0582 0x21c1f54009804a) (w 0xf416d80050582 0x9c004874f004a 0x1d2a004c05d0df2 0x1c7a012c005011e))) (q (q (w 0x1423289451336 0x1cfa013c2c1003a 0x119401280270096 0x140ac8025800a) (w 0x24152872c804f 0x1d243a08025004e 0x9603c803e8013 0x13400280010e7e)) (q (w 0xf7c0a540018012 0x600086f8804f 0x12e40b384e9005d 0xb043cd82791416) (w 0x22017c3bf01e2 0xbc011c01d0046 0x405f872d0012 0x8e011803c805f))))))))) (q (q (q (q (q (w 0x8c00281890e59 0x1d2a000c001005e 0xbe0048023839a 0x2400e84e100ad) (w 0x1d2402e8001005e 0x1e2c42087a88003 0x141ee82c1000a 0x42a785c90c12)) (q (w 0x1c3a004c5d905b6 0x1724004875f09ea 0x2c2ec8001007a 0x2448887008013) (w 0x260058001007a 0xbe00580150eed 0x30428386f30601 0x164027809d001a))) (q (q (w 0xd4227808b0efa 0x1824378809f0e7e 0x153c00284650bb2 0x411782c105b6) (w 0x137400a800b0012 0x2002c001005e 0x2002c00500ca 0x163a080050a92)) (q (w 0x8400040098c82 0x14004802d0016 0x64888000800b 0x1d1400080230009) (w 0x160e580018016 0x261fe82250f99 0x2423888df178d 0x1e142ef895106fe)))) (q (q (q (w 0x260a784d30906 0x25c08d80730f59 0x20c00486e700d6 0x1be402280250e86) (w 0x1c0338071007a 0x4002801d09a6 0x560138742801b 0x18a431380990301)) (q (w 0x454008800900b6 0x120c0a689510bbe 0x2626987cf01e2 0x1d0c049806d0e91) (w 0x3400080090e9a 0xf4269800700ce 0x1e0008005003a 0x2605880550271))) (q (q (w 0x9da006c0010e99 0x93c2768563036a 0x3c02480a3016e 0xb5c07380690182) (w 0x243d680fd01f2 0x2c05a80450106 0x2d40228012801f 0x992009c00b0006)) (q (w 0xb5c2a381930796 0x4c30780830012 0x119402282db001e 0x3400180050052) (w 0x340018045002a 0x2f8c04840098df2 0xa540468acd15ca 0x283c08a80110bba))))) (q (q (q (q (w 0x1b9a007c0f1029a 0xc05c8017014e 0x1c00787430002 0x140068003074e) (w 0x1e016872d0012 0x1b9a004c00100cd 0x8cc396400f8036 0x1be4004800f000e)) (q (w 0xb43a1800d0e92 0x1d245f08018801f 0x3c23287bb015e 0x3e00486f9001a) (w 0x254078814d00a1 0x3c02e800b000e 0x44c006400f8e86 0x3e0008067001e))) (q (q (w 0x107c08686450105 0xa54111401188aa 0x14dc573801f035e 0xfa434c86290dae) (w 0xbc428a85db06fa 0x1bc3a288271362 0xa43a5822b0a9e 0x1c2718743000a)) (q (w 0x16007800b0002 0x972009c089000d 0x1c00981a50056 0x1403340138002) (w 0x116c1a940058002 0x1be40f6874b104e 0x204007854f0e8a 0x2e000800b000a)))) (q (q (w 0x1d1c05a83df0021 0x14005800d0df2 0x4c00740058012 0x2a40f64009800a) (w 0x4004874d0e96 0x2c01581ca8017 0x14007800908ca 0x403380070002)) (q (w 0x32000c3a700ba 0x10006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h41 h44 h58 h59 h60 h64 h78 h79 h80 h91 h94 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u27 := (R (R (R Z4053 u36 36) u91 91) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1158 85),Z2340,Z3305⟩,⟨(R u79 Z334 79),Z1437,(R Z2487 u80 80),Z3632⟩,⟨Z547,(R (R Z1759 u97 97) u100 100),Z2771,Z3932⟩,⟨Z942,Z2031,(R u121 Z2933 121),Z4163⟩⟩,⟨⟨(R u65 Z63 65),Z1194,Z2369,Z3328⟩,⟨(R u1 Z414 1),(R u94 (R u78 Z1536 78) 94),Z2579,Z3670⟩,⟨Z615,(R u37 Z1873 37),Z2806,Z4041⟩,⟨Z992,(R u121 Z2100 121),(R u121 Z2980 121),Z992⟩⟩,⟨⟨(R u65 Z117 65),Z1219,(R Z2406 u15 15),Z3443⟩,⟨(R Z480 u14 14),(R u27 Z1560 27),(R (R Z2619 u59 59) u179 179),Z3773⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1914 37),Z2841,(R (R Z4104 u36 36) u100 100)⟩,⟨(R u21 Z1044 21),Z2188,(R u121 Z3138 121),(R u21 Z1044 21)⟩⟩,⟨⟨Z173,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u79 Z2427 79),Z3505⟩,⟨(R u78 Z503 78),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2662 60),Z3871⟩,⟨Z899,(R u37 Z1973 37),Z2887,Z4126⟩,⟨(R u85 Z1109 85),(R (R Z2270 u100 100) u124 124),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1169 85),(R Z2351 u14 14),(R Z3312 u124 124)⟩,⟨(R Z349 u69 69),(R (R Z1445 u91 91) u124 124),Z2541,Z3639⟩,⟨Z566,Z1782,Z2790,Z3939⟩,⟨Z946,Z2045,(R u121 Z2937 121),Z946⟩⟩,⟨⟨(R u65 Z69 65),Z1199,(R u78 Z2373 78),Z3359⟩,⟨(R u65 Z434 65),(R u94 (R u78 Z1540 78) 94),Z2591,Z3742⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1889 101),Z2814,Z4048⟩,⟨(R (R Z1010 u28 28) u148 148),Z2135,(R u121 Z3037 121),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),Z1224,(R u79 Z2412 79),Z3449⟩,⟨Z488,(R Z1577 u15 15),Z2644,Z3814⟩,⟨Z794,(R u101 Z1936 101),Z2851,(R (R Z4110 u36 36) u100 100)⟩,⟨(R u85 Z1060 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3158,(R u85 Z1060 85)⟩⟩,⟨⟨Z181,Z1338,Z2439,Z3521⟩,⟨(R u27 Z515 27),(R u94 Z1645 94),Z2680,Z3908⟩,⟨(R Z908 u17 17),(R u101 Z1987 101),Z2907,Z4133⟩,⟨Z1129,(R u37 Z2278 37),Z3259,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,Z2358,Z3317⟩,⟨(R Z377 u136 136),(R u94 (R u85 Z1475 85) 94),Z2551,Z3645⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1787 u33 33) u36 36),Z2794,Z4025⟩,⟨Z968,Z2052,(R u121 Z2941 121),Z968⟩⟩,⟨⟨Z88,Z1205,Z2383,Z3412⟩,⟨Z459,(R u94 Z1544 94),Z2600,Z3749⟩,⟨(R u79 (R u78 Z648 78) 79),Z1905,(R Z2827 u53 53),Z4069⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3111 57),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1239 27) 57),Z2416,Z3472⟩,⟨Z495,Z1588,Z2648,Z3821⟩,⟨(R (R Z798 u14 14) u15 15),Z1958,Z2862,Z4115⟩,⟨(R u21 Z1077 21),Z2219,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u27 Z1358 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u27 Z522 27),Z1730,(R (R Z2699 u100 100) u124 124),Z3916⟩,⟨Z924,(R u101 Z1997 101),Z2911,Z4140⟩,⟨(R u21 Z1140 21),(R u101 Z2304 101),Z3263,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1190,(R u78 Z2365 78),Z3322⟩,⟨(R Z404 u80 80),(R u94 (R u78 Z1529 78) 94),(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨Z600,Z1810,Z2798,Z4032⟩,⟨(R (R Z983 u81 81) u91 91),(R Z2062 u100 100),(R u121 Z2945 121),(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z102 1),Z1215,Z2390,Z3424⟩,⟨Z473,Z1553,Z2613,Z3756⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1910 37),Z2837,Z4075⟩,⟨Z1038,Z2167,(R u57 Z3124 57),Z1038⟩⟩,⟨⟨(R Z163 u36 36),(R u57 (R u27 Z1251 27) 57),(R u79 Z2421 79),Z3495⟩,⟨Z499,(R Z1601 u91 91),Z2654,Z3825⟩,⟨Z894,(R u37 Z1969 37),(R (R Z2881 u64 64) u184 184),Z4122⟩,⟨(R (R Z1102 u30 30) u150 150),Z2250,Z3211,(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2483 u80 80),Z3609⟩,⟨(R u79 Z539 79),Z1755,Z2766,(R (R Z3928 u36 36) u100 100)⟩,⟨Z929,Z2011,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4147⟩,⟨(R u21 Z1144 21),Z2329,Z3298,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1159 85),Z2341,Z3306⟩,⟨(R u79 Z335 79),(R (R Z1442 u91 91) u124 124),(R u57 Z2490 57),Z3633⟩,⟨(R u79 Z551 79),(R (R Z1760 u97 97) u100 100),(R Z2776 u53 53),Z3933⟩,⟨Z943,(R Z2032 u36 36),(R u121 Z2934 121),Z4164⟩⟩,⟨⟨(R u65 Z65 65),Z1195,(R u78 Z2370 78),Z3351⟩,⟨(R u1 Z417 1),(R u94 Z1537 94),Z2588,Z3690⟩,⟨(R Z616 u80 80),(R u37 Z1875 37),Z2811,Z4042⟩,⟨Z995,(R u121 Z2102 121),(R u121 Z2981 121),Z995⟩⟩,⟨⟨(R u65 Z118 65),Z1220,(R Z2408 u15 15),Z3445⟩,⟨(R Z481 u14 14),Z1562,Z2641,Z3774⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1932 101),Z2842,(R (R Z4105 u36 36) u100 100)⟩,⟨(R u21 Z1046 21),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z3143 121),(R u21 Z1046 21)⟩⟩,⟨⟨Z175,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u79 Z2428 79),Z3506⟩,⟨(R u78 Z504 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2665 60),Z3872⟩,⟨Z901,(R Z1983 u167 167),Z2892,Z4129⟩,⟨(R u94 (R u85 Z1110 85) 94),(R (R Z2273 u100 100) u124 124),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u94 (R u85 Z1110 85) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1170 85),(R Z2353 u14 14),(R Z3313 u124 124)⟩,⟨Z371,(R u21 Z1461 21),Z2544,Z3641⟩,⟨Z567,Z1783,Z2791,Z4017⟩,⟨(R u27 Z954 27),Z2046,(R u121 Z2938 121),(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z70 65),Z1200,(R u78 Z2374 78),Z3372⟩,⟨(R u65 Z440 65),(R u94 Z1541 94),Z2592,Z3745⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1891 101),Z2815,Z4049⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u121 Z3039 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),Z1226,Z2413,Z3469⟩,⟨Z489,(R u79 Z1582 79),Z2645,Z3816⟩,⟨Z795,(R u101 Z1937 101),Z2852,(R (R Z4112 u36 36) u100 100)⟩,⟨(R u85 Z1066 85),Z2214,Z3166,(R u85 Z1066 85)⟩⟩,⟨⟨Z184,(R u27 Z1352 27),Z2444,Z3522⟩,⟨Z516,(R Z1657 u80 80),Z2686,Z3909⟩,⟨Z920,(R u101 Z1988 101),Z2908,Z4134⟩,⟨(R u21 Z1130 21),(R u37 Z2284 37),Z3260,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1187,(R u78 Z2359 78),Z3318⟩,⟨(R Z400 u80 80),(R u94 (R u85 Z1481 85) 94),Z2553,Z3649⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1788 u33 33) u36 36),Z2795,Z4026⟩,⟨Z969,Z2053,(R u121 Z2942 121),Z969⟩⟩,⟨⟨(R u1 Z90 1),Z1206,Z2385,Z3415⟩,⟨Z462,(R u94 (R u78 Z1545 78) 94),Z2604,Z3752⟩,⟨(R u79 Z660 79),(R u37 Z1906 37),(R Z2829 u53 53),Z4070⟩,⟨Z1020,Z2164,(R u57 Z3112 57),Z1020⟩⟩,⟨⟨Z146,(R u57 Z1242 57),(R u79 Z2417 79),Z3473⟩,⟨(R u78 Z496 78),(R u79 Z1589 79),(R u60 Z2649 60),Z3822⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1959 37),Z2863,Z4116⟩,⟨(R u21 Z1080 21),Z2220,(R (R (R Z3183 u30 30) u58 58) u190 190),(R u21 Z1080 21)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3547⟩,⟨(R u27 Z528 27),Z1732,Z2753,Z3922⟩,⟨Z925,(R u101 Z1998 101),(R u57 Z2923 57),Z4141⟩,⟨(R u21 Z1141 21),(R u101 Z2310 101),Z3292,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1191,Z2366,Z3323⟩,⟨(R Z405 u80 80),(R u94 Z1530 94),(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨(R Z612 u80 80),Z1811,(R Z2802 u117 117),Z4033⟩,⟨(R (R Z988 u81 81) u91 91),(R Z2063 u100 100),(R u121 Z2977 121),(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z103 1),Z1216,Z2394,Z3425⟩,⟨Z474,(R u27 Z1554 27),(R (R Z2615 u59 59) u179 179),Z3757⟩,⟨(R u79 Z761 79),(R u37 Z1911 37),Z2838,Z4077⟩,⟨Z1039,Z2168,(R Z3129 u53 53),Z1039⟩⟩,⟨⟨(R Z164 u36 36),(R u121 Z1268 121),(R u79 Z2424 79),Z3496⟩,⟨Z500,Z1606,(R u60 Z2656 60),Z3854⟩,⟨Z896,(R u37 Z1970 37),(R Z2882 u184 184),Z4123⟩,⟨(R u94 (R u85 Z1104 85) 94),Z2253,Z3227,(R u94 (R u85 Z1104 85) 94)⟩⟩,⟨⟨(R Z296 u69 69),Z1431,(R Z2484 u80 80),Z3610⟩,⟨Z542,Z1756,Z2767,Z3929⟩,⟨(R Z930 u81 81),Z2019,(R u121 Z2930 121),Z4150⟩,⟨(R Z1154 u151 151),Z2330,Z3299,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1166 85),Z2343,Z3310⟩,⟨(R u79 Z343 79),(R (R Z1443 u91 91) u124 124),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3635⟩,⟨(R u79 Z556 79),(R (R Z1761 u97 97) u100 100),(R Z2777 u53 53),Z3936⟩,⟨(R u27 Z944 27),(R Z2033 u36 36),(R u121 Z2935 121),Z4167⟩⟩,⟨⟨(R u65 Z67 65),Z1196,(R u78 Z2371 78),Z3352⟩,⟨(R u1 Z420 1),(R u94 (R u78 Z1538 78) 94),Z2589,Z3694⟩,⟨(R Z617 u80 80),(R u37 Z1879 37),Z2812,Z4043⟩,⟨Z1001,(R u121 Z2106 121),(R u121 Z2982 121),Z1001⟩⟩,⟨⟨(R u65 Z126 65),Z1221,Z2409,Z3446⟩,⟨(R Z484 u14 14),(R u27 Z1566 27),Z2642,Z3810⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1933 101),Z2849,(R (R Z4106 u36 36) u100 100)⟩,⟨(R u21 Z1050 21),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u121 Z3144 121),(R u21 Z1050 21)⟩⟩,⟨⟨Z178,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2435,Z3517⟩,⟨Z505,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2674,Z3895⟩,⟨Z903,(R u101 Z1985 101),Z2903,Z4131⟩,⟨(R u94 (R u85 Z1111 85) 94),(R (R Z2274 u100 100) u124 124),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u94 (R u85 Z1111 85) 94)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1171 85),(R Z2354 u14 14),(R Z3315 u124 124)⟩,⟨(R Z375 u136 136),(R u21 Z1462 21),Z2547,Z3642⟩,⟨Z570,Z1784,Z2792,Z4019⟩,⟨(R u27 Z956 27),Z2047,(R u121 Z2939 121),(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z71 65),Z1201,(R u78 Z2375 78),Z3375⟩,⟨(R u65 Z446 65),(R u94 (R u78 Z1542 78) 94),Z2593,Z3746⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1895 101),Z2823,(R (R Z4067 u36 36) u100 100)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3105,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2414,Z3470⟩,⟨(R u78 Z491 78),Z1583,Z2646,Z3817⟩,⟨Z796,(R u101 Z1938 101),(R Z2855 u117 117),(R (R Z4113 u36 36) u100 100)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2217,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z190 u100 100),(R u27 Z1353 27),Z2450,Z3524⟩,⟨(R u27 Z520 27),Z1712,(R (R Z2694 u100 100) u124 124),Z3910⟩,⟨Z922,(R u101 Z1995 101),Z2909,Z4137⟩,⟨(R u21 Z1131 21),(R u37 Z2290 37),Z3261,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1188,Z2361,Z3319⟩,⟨(R Z401 u80 80),(R u85 Z1487 85),Z2557,Z3651⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1808,Z2796,Z4027⟩,⟨Z972,Z2057,(R u121 Z2943 121),Z972⟩⟩,⟨⟨(R u1 Z91 1),Z1213,Z2387,Z3418⟩,⟨Z463,(R u94 (R u78 Z1546 78) 94),Z2606,Z3754⟩,⟨(R u94 (R u78 Z703 78) 94),(R u37 Z1907 37),(R Z2830 u53 53),Z4071⟩,⟨Z1036,Z2165,(R u57 Z3117 57),Z1036⟩⟩,⟨⟨Z149,(R u57 Z1245 57),(R u79 Z2418 79),Z3488⟩,⟨(R u78 Z497 78),(R u79 Z1595 79),Z2651,Z3823⟩,⟨(R (R Z800 u14 14) u15 15),(R u37 Z1960 37),Z2875,Z4117⟩,⟨(R u21 Z1082 21),Z2221,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u21 Z1082 21)⟩⟩,⟨⟨Z285,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3548⟩,⟨(R u27 Z532 27),(R (R Z1734 u33 33) u36 36),Z2764,Z3923⟩,⟨Z927,(R u101 Z2000 101),(R u57 Z2925 57),Z4144⟩,⟨(R u21 Z1142 21),(R u101 Z2316 101),Z3293,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1192,Z2367,Z3325⟩,⟨Z406,(R u94 (R u78 Z1532 78) 94),(R (R Z2565 u58 58) u178 178),Z3666⟩,⟨(R Z613 u80 80),(R (R Z1813 u97 97) u100 100),(R Z2803 u117 117),Z4035⟩,⟨Z989,(R u121 Z2093 121),(R u121 Z2978 121),Z989⟩⟩,⟨⟨(R u1 Z104 1),Z1217,Z2399,Z3427⟩,⟨Z475,Z1557,(R (R Z2616 u59 59) u179 179),Z3765⟩,⟨(R u79 Z767 79),(R u37 Z1912 37),Z2839,Z4078⟩,⟨Z1040,Z2169,(R u121 Z3132 121),Z1040⟩⟩,⟨⟨(R Z165 u36 36),(R u121 Z1271 121),Z2425,Z3500⟩,⟨Z501,Z1614,(R u60 Z2658 60),Z3866⟩,⟨Z897,(R u37 Z1971 37),(R (R Z2884 u64 64) u184 184),Z4124⟩,⟨(R u85 Z1106 85),Z2256,Z3231,(R u85 Z1106 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1432,(R Z2485 u80 80),Z3612⟩,⟨(R u79 Z543 79),Z1757,Z2768,Z3930⟩,⟨Z936,Z2025,(R u121 Z2931 121),Z4152⟩,⟨(R u85 Z1156 85),Z2332,Z3300,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1167 85),Z2346,(R Z3311 u124 124)⟩,⟨(R u79 Z346 79),(R (R Z1444 u91 91) u124 124),(R u121 Z2516 121),Z3637⟩,⟨Z565,Z1765,(R Z2778 u53 53),Z3938⟩,⟨(R u27 Z945 27),(R Z2034 u36 36),(R u121 Z2936 121),(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z68 65),Z1197,Z2372,Z3353⟩,⟨(R (R Z429 u41 41) u137 137),(R u94 Z1539 94),Z2590,Z3696⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2813,Z4046⟩,⟨Z1002,Z2117,(R u121 Z3036 121),Z1002⟩⟩,⟨⟨(R u65 Z127 65),Z1223,Z2411,Z3447⟩,⟨(R u78 Z486 78),(R u27 Z1571 27),Z2643,Z3813⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1934 101),Z2850,(R (R Z4107 u36 36) u100 100)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u121 Z3150 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z179,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2437,Z3519⟩,⟨Z512,Z1639,Z2677,(R (R Z3906 u36 36) u100 100)⟩,⟨(R Z906 u17 17),(R u101 Z1986 101),Z2906,Z4132⟩,⟨(R u85 Z1112 85),(R (R Z2275 u100 100) u124 124),Z3258,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1180,Z2356,(R Z3316 u124 124)⟩,⟨(R Z376 u136 136),(R (R Z1470 u30 30) u157 157),Z2548,Z3644⟩,⟨Z576,Z1785,Z2793,(R (R Z4022 u36 36) u100 100)⟩,⟨(R Z959 u17 17),Z2051,(R u121 Z2940 121),(R Z959 u17 17)⟩⟩,⟨⟨Z87,Z1202,Z2382,Z3385⟩,⟨Z455,(R u94 (R u78 Z1543 78) 94),Z2594,Z3747⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2824,Z4068⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u57 Z3106 57),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z139,Z1235,(R u79 Z2415 79),Z3471⟩,⟨(R u78 Z492 78),(R u79 Z1587 79),Z2647,Z3820⟩,⟨Z797,(R u101 Z1941 101),Z2859,Z4114⟩,⟨Z1076,Z2218,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1076⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u27 Z1355 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨Z521,Z1729,(R (R Z2698 u100 100) u124 124),Z3911⟩,⟨Z923,(R u101 Z1996 101),Z2910,Z4139⟩,⟨(R u21 Z1133 21),(R (R Z2299 u41 41) u173 173),Z3262,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1189,(R u78 Z2362 78),Z3321⟩,⟨(R Z403 u80 80),(R u94 Z1527 94),Z2560,Z3661⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1809,Z2797,Z4030⟩,⟨Z981,(R Z2058 u100 100),(R u121 Z2944 121),Z981⟩⟩,⟨⟨(R u1 Z92 1),Z1214,Z2388,Z3420⟩,⟨Z469,(R u94 Z1548 94),Z2610,Z3755⟩,⟨(R u94 (R u78 Z705 78) 94),(R u37 Z1908 37),(R Z2832 u53 53),Z4072⟩,⟨Z1037,Z2166,(R u57 Z3118 57),Z1037⟩⟩,⟨⟨Z155,(R u57 (R u27 Z1248 27) 57),Z2420,Z3491⟩,⟨(R u78 Z498 78),(R u79 Z1599 79),(R u60 Z2652 60),Z3824⟩,⟨Z883,(R u37 Z1961 37),(R (R Z2880 u64 64) u184 184),Z4120⟩,⟨(R u21 Z1083 21),Z2222,Z3205,(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2467,Z3608⟩,⟨(R Z534 u15 15),(R (R Z1735 u33 33) u36 36),Z2765,Z3925⟩,⟨Z928,Z2009,(R u57 Z2927 57),Z4146⟩,⟨(R u21 Z1143 21),Z2325,Z3294,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1193,(R u78 Z2368 78),Z3327⟩,⟨(R u1 Z408 1),(R u94 Z1533 94),(R (R Z2567 u58 58) u178 178),Z3668⟩,⟨(R Z614 u80 80),(R (R Z1814 u97 97) u100 100),(R Z2804 u117 117),(R (R Z4038 u36 36) u100 100)⟩,⟨Z990,(R u121 Z2096 121),(R u121 Z2979 121),Z990⟩⟩,⟨⟨(R u65 Z116 65),Z1218,(R Z2404 u15 15),Z3441⟩,⟨Z479,(R u27 Z1558 27),(R (R Z2618 u59 59) u179 179),Z3769⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1913 37),Z2840,(R (R Z4103 u36 36) u100 100)⟩,⟨Z1041,Z2170,(R u121 Z3137 121),Z1041⟩⟩,⟨⟨Z172,Z1288,(R u79 Z2426 79),Z3501⟩,⟨(R u78 Z502 78),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2660,Z3868⟩,⟨Z898,(R u37 Z1972 37),(R (R Z2885 u64 64) u184 184),Z4125⟩,⟨(R u94 (R u85 Z1107 85) 94),Z2262,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u94 (R u85 Z1107 85) 94)⟩⟩,⟨⟨(R u79 Z331 79),Z1434,(R Z2486 u80 80),Z3613⟩,⟨(R u79 Z545 79),Z1758,Z2770,Z3931⟩,⟨(R u27 Z941 27),Z2026,(R u121 Z2932 121),Z4153⟩,⟨(R u85 Z1157 85),Z2335,Z3304,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
