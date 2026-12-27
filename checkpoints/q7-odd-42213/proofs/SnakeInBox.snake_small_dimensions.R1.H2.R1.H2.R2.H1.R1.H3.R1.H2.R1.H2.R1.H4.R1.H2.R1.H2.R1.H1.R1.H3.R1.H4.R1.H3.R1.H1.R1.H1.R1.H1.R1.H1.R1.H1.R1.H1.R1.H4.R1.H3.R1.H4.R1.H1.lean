import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2752832 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 12148170899) (lf 53332689936415) (lf 3375433)) (node (lf 1171471) (lf 4228243487) (lf 876643) (lf 3391859)) (node (lf 10404369013426501148690) (lf 1477224663142137864) (lf 16712130791) (lf 16644276252)) (node (lf 8560118009301034123400) (lf 14698569875) (lf 3416479) (lf 15302418532))) (node (node (lf 2483200005) (lf 828761849185206420) (lf 1859683) (lf 3424597)) (node (lf 46732801122323) (lf 21475328048) (lf 130307497500845) (lf 3441023)) (node (lf 1859747) (lf 7315529805) (lf 16980598971) (lf 2031646)) (node (lf 4094009381) (lf 16711868629) (lf 3522841) (lf 126458065109076))) (node (node (lf 4765048839) (lf 12819325107) (lf 1062975421309026468) (lf 3408225)) (node (lf 117110136283283) (lf 125907571875973) (lf 140203773452463) (lf 16644177936)) (node (lf 125905424130181) (lf 7449862223) (lf 69826438225983) (lf 2031779)) (node (lf 7449468967) (lf 16711753881) (lf 3506473) (lf 15033262176))) (node (node (lf 79791760605864921497911300) (lf 103916399665309) (lf 9076870068535266164902) (lf 3457383)) (node (lf 712729) (lf 12027736546106405347334) (lf 1007667) (lf 10201423896)) (node (lf 127004935774343) (lf 44535388905489) (lf 141304359002361) (lf 139649252048936)) (node (lf 401453) (lf 6510256157) (lf 3506487) (lf 2031723)))) (node (node (node (lf 1597573) (lf 33538661834773) (lf 69825364418591) (lf 3490121)) (node (lf 7674638247921714299016) (lf 69823216705567) (lf 1925347) (lf 3187075)) (node (lf 10478020865789331144716) (lf 1486246157188972620) (lf 16577781975) (lf 1335326)) (node (lf 1433773) (lf 1531270608053633044) (lf 3547567) (lf 117661166649416))) (node (node (lf 11074084997) (lf 170428463464486) (lf 1876069) (lf 3359063)) (node (lf 29138736029701) (lf 1859779) (lf 1957999) (lf 83572547584016)) (node (lf 29139809902597) (lf 14027432133) (lf 8389500989) (lf 12080930868)) (node (lf 12685025453) (lf 16711868617) (lf 3359007) (lf 138552693194836))) (node (node (lf 891803995215036551) (lf 16845856923) (lf 1612349146651181094) (lf 3514795)) (node (lf 117110136316053) (lf 7822338331541218279556) (lf 1144045712696787118) (lf 10200793112)) (node (lf 8412490009117514285188) (lf 16040730831) (lf 1720444884026638398) (lf 98967321215016)) (node (lf 16040468655) (lf 6376087635) (lf 3309867) (lf 139653010145376))) (node (node (lf 92919001325701) (lf 139100905971885) (lf 136904835915977) (lf 3342701)) (node (lf 253959) (lf 127007083520135) (lf 1666398938913718322) (lf 139648178307096)) (node (lf 26940786663433) (lf 5436416017) (lf 141304291885280) (lf 117659824472116)) (node (lf 401425) (lf 8389304397) (lf 3375425) (lf 17046683755)))) (node (node (node (lf 1335443) (lf 1387141674136125460) (lf 140202833862875) (lf 3244363)) (node (lf 172051) (lf 17047216314) (lf 7315693645) (lf 3416479)) (node (lf 88521223381137) (lf 1925325) (lf 2056315) (lf 13422362654)) (node (lf 1433763) (lf 6376054855) (lf 3178773) (lf 13422649416))) (node (node (lf 11074183301) (lf 136901614182553) (lf 1603340847750594628) (lf 3490135)) (node (lf 46731190509573) (lf 55531042054213) (lf 8523735119) (lf 98965710602256)) (node (lf 55528894275589) (lf 15906480269) (lf 141304224653501) (lf 14362001443)) (node (lf 15906218149) (lf 16711950549) (lf 3309861) (lf 126458199326806))) (node (node (lf 40134925950983) (lf 8389107771) (lf 131407143526599) (lf 3391845)) (node (lf 2080579603) (lf 47834058006599) (lf 202317522370640) (lf 98966247473176)) (node (lf 56628003282983) (lf 16040845519) (lf 141304358887647) (lf 117659019165736)) (node (lf 16040583343) (lf 1126021967331868826) (lf 3424565) (lf 16644866148))) (node (node (lf 110512261243017) (lf 1135011022429847708) (lf 136904835899561) (lf 3375473)) (node (lf 10256777031044749737990) (lf 1646665) (lf 2056419) (lf 109961632350236)) (node (lf 1333091880732491784) (lf 5839167571) (lf 3195139) (lf 15772057652)) (node (lf 97318457409680) (lf 12839492371139302883356) (lf 3506497) (lf 139654889193596)))) (node (node (node (lf 1409359877) (lf 103916265447589) (lf 1008928926708973774) (lf 3359055)) (node (lf 15944596496403) (lf 175926021685296) (lf 68726792429645) (lf 3539325)) (node (lf 811043) (lf 1794243) (lf 8523833435) (lf 15301640222)) (node (lf 1053944579064430754) (lf 16577650887) (lf 3408153) (lf 139651399532616))) (node (node (lf 4764803079) (lf 8254890043) (lf 130307497435301) (lf 3293533)) (node (lf 83418980732527781374738436) (lf 55531042021381) (lf 69826438291503) (lf 117657408552976)) (node (lf 99517413531813) (lf 7449747535) (lf 139105000063164) (lf 15436374118)) (node (lf 3288719399) (lf 16711852185) (lf 3375401) (lf 138552827412566))) (node (node (lf 40134926016521) (lf 8389107765) (lf 9076870068535266394310) (lf 3539301)) (node (lf 253977) (lf 56630687948871) (lf 202317522141232) (lf 117657945423896)) (node (lf 6912598055) (lf 5436465225) (lf 9445881521099733975230) (lf 11275165736)) (node (lf 3288719377) (lf 8389353557) (lf 3359031) (lf 15772467302))) (node (node (lf 95118293082253) (lf 8523341883) (lf 1117020815994978472) (lf 3482023)) (node (lf 12416458905) (lf 1477224663142154308) (lf 1859763) (lf 125354795368476)) (node (lf 6789194545579406164104) (lf 14698586323) (lf 3293443) (lf 13423370312)) (node (lf 3557187603) (lf 53332690001999) (lf 3227973) (lf 3557187603))))) (node (node (node (node (lf 1106053) (lf 12550824083) (lf 69825498701855) (lf 3408201)) (node (lf 113261375774854) (lf 8523341871) (lf 1007723) (lf 3539315)) (node (lf 120407060603027) (lf 8560226109437932765320) (lf 16712130775) (lf 138548935098396)) (node (lf 8560118009301034107016) (lf 8043744303020015894674) (lf 3449251) (lf 2031811))) (node (node (lf 4630683653) (lf 846776247694688404) (lf 6913040483) (lf 3473749)) (node (lf 15944596496389) (lf 1614019) (lf 139104127393965) (lf 3473791)) (node (lf 1351717) (lf 630853) (lf 17114816731) (lf 16912449566)) (node (lf 7315234853) (lf 14430150809) (lf 3293467) (lf 14227955796))) (node (node (lf 11208302727) (lf 12819325083) (lf 1892455) (lf 3440993)) (node (lf 86321931657349) (lf 125908377247941) (lf 131407143362735) (lf 138548129792016)) (node (lf 125906229502117) (lf 7449731087) (lf 1720444884832075870) (lf 16912449571)) (node (lf 7449600047) (lf 1008923978503880856) (lf 3522857) (lf 15772418144))) (node (node (lf 92919001325703) (lf 139100906021045) (lf 136904835916005) (lf 3506535)) (node (lf 253971) (lf 12027736550504854511622) (lf 811091) (lf 15771828248)) (node (lf 783718705347707014) (lf 6510223437) (lf 141304359002337) (lf 13087703092)) (node (lf 3288670225) (lf 8389402701) (lf 3522871) (lf 2031851)))) (node (node (node (lf 1204359) (lf 29140480991253) (lf 105784551419033653416149022) (lf 3539273)) (node (lf 7674638256168252850312) (lf 8523341871) (lf 2056427) (lf 3219847)) (node (lf 846763051944411276) (lf 1695949) (lf 17249018089) (lf 11274616862)) (node (lf 1417379) (lf 14295802005) (lf 3383707) (lf 123158724870216))) (node (node (lf 13221568645) (lf 101716973658265) (lf 59930162520133) (lf 3408215)) (node (lf 46730922074117) (lf 1613893) (lf 8523735143) (lf 9663922192)) (node (lf 55528894308389) (lf 15906513101) (lf 1711436586065690684) (lf 1597603)) (node (lf 15906250925) (lf 14430052505) (lf 3522847) (lf 139652204838996))) (node (node (lf 1122313) (lf 1548349) (lf 1612345298024710182) (lf 3539297)) (node (lf 99516339626117) (lf 8412634141899923931268) (lf 7449976913) (lf 10200834072)) (node (lf 8412526040113556504708) (lf 14966972615) (lf 14093884496544365527102) (lf 13087604776)) (node (lf 12819226791) (lf 8255168603) (lf 3326251) (lf 126459138850916))) (node (node (lf 110512261111941) (lf 139100905971869) (lf 136904835915945) (lf 3285391)) (node (lf 5838725127) (lf 127008023109831) (lf 2056439) (lf 10469228572)) (node (lf 1333091880732508196) (lf 6510223377) (lf 141304291852512) (lf 123157382692916)) (node (lf 97318524493969) (lf 5704884253) (lf 3408193) (lf 17047576702)))) (node (node (node (lf 1597587) (lf 1387137825643986964) (lf 140202833862871) (lf 3260747)) (node (lf 221203) (lf 17047216302) (lf 7315693613) (lf 3441021)) (node (lf 123705863938201) (lf 1695939) (lf 8523849851) (lf 14227767326)) (node (lf 1532079) (lf 1540282755446358086) (lf 3277077) (lf 15772221512))) (node (node (lf 13221666949) (lf 101716906541208) (lf 1603340847750594596) (lf 3539287)) (node (lf 46732801187861) (lf 46734143692805) (lf 8523735087) (lf 13087408144)) (node (lf 88253503491431971867082756) (lf 1695823) (lf 140754468946156) (lf 14362632278)) (node (lf 15906349229) (lf 15101239449) (lf 3211559) (lf 14362173526))) (node (node (lf 22541666164741) (lf 68723570860085) (lf 131407143526567) (lf 3424613)) (node (lf 204819) (lf 56630151028807) (lf 202317522370608) (lf 13087473688)) (node (lf 2751782919) (lf 16040714383) (lf 141304358887615) (lf 123156577386536)) (node (lf 1450033) (lf 6510305365) (lf 3473717) (lf 138553766936676))) (node (node (lf 7379382255801213173892) (lf 1564735) (lf 128108474212521) (lf 3408241)) (node (lf 1253401) (lf 44535120453701) (lf 2056403) (lf 116558702215196)) (node (lf 101716168335525) (lf 5704933395) (lf 3227907) (lf 16644472884)) (node (lf 1466419) (lf 1826911) (lf 3522881) (lf 1466419)))) (node (node (node (lf 2483101701) (lf 103915996881045) (lf 1843297) (lf 3211601)) (node (lf 46730922074131) (lf 21475344444) (lf 110016824868412175078228012) (lf 3359103)) (node (lf 1351843) (lf 1925339) (lf 8523833403) (lf 15435874334)) (node (lf 1417261) (lf 1108007568553951430) (lf 3424537) (lf 117661971955796))) (node (node (lf 122887) (lf 94905178124558541550665754) (lf 1062977070778040516) (lf 3211615)) (node (lf 83418980840616371454885892) (lf 11953940561512800755716) (lf 69826438094895) (lf 123154966773776)) (node (lf 125905692598437) (lf 6375989319) (lf 140754468831420) (lf 1335403)) (node (lf 4228259887) (lf 16711950537) (lf 3408169) (lf 139652339056726))) (node (node (lf 40134926082057) (lf 4094009373) (lf 9076870068535266394278) (lf 3359079)) (node (lf 5838725145) (lf 47834057990151) (lf 202317387923504) (lf 123155503644696)) (node (lf 6912532487) (lf 6510223439) (lf 9445881521099197104318) (lf 15771959336)) (node (lf 401455) (lf 6107602973) (lf 3408183) (lf 16644882534))) (node (node (lf 112710479126669) (lf 516143) (lf 1925227) (lf 3506545)) (node (lf 12416393353) (lf 12101424440460528091144) (lf 1728691) (lf 126454307012636)) (node (lf 8560118009301034123428) (lf 14295916691) (lf 3318163) (lf 14228676692)) (node (lf 483379) (lf 69825498701911) (lf 3211591) (lf 483379))))) (node (node (node (node (lf 1204357) (lf 837768498751226002) (lf 69825364451415) (lf 3424585)) (node (lf 6493974569610265067656) (lf 8523341855) (lf 1941739) (lf 3252619)) (node (lf 1286173) (lf 647245) (lf 17114783975) (lf 139648446742556)) (node (lf 385069) (lf 1744981) (lf 3482023) (lf 17047249022))) (node (node (lf 4630814725) (lf 846777897163456660) (lf 13060772241828668530722) (lf 3490133)) (node (lf 29139004497941) (lf 1630403) (lf 1067481769849749676) (lf 3506559)) (node (lf 29140078370853) (lf 7315497029) (lf 17114816699) (lf 17046683678)) (node (lf 7315365933) (lf 16711950551) (lf 3326235) (lf 15772319828))) (node (node (lf 13355786375) (lf 16845889723) (lf 61029808136231) (lf 3473761)) (node (lf 99516339658901) (lf 125907840311429) (lf 1144045712696983758) (lf 139647641436176)) (node (lf 6641602578041397330052) (lf 100949364644900102929432590) (lf 1720444884832075838) (lf 16912769148)) (node (lf 11879702695) (lf 778331) (lf 3195179) (lf 16644833376))) (node (node (lf 110512261111943) (lf 139100906021021) (lf 128108608659657) (lf 3539303)) (node (lf 5838725139) (lf 127007486189767) (lf 811059) (lf 16644243480)) (node (lf 1035923583015338118) (lf 6510223433) (lf 141304358969569) (lf 109963242962996)) (node (lf 401449) (lf 6510190621) (lf 3391803) (lf 16912449643)))) (node (node (node (lf 1335431) (lf 33538661720085) (lf 105785658228184424664121374) (lf 3162443)) (node (lf 7674638256168252833928) (lf 8523341855) (lf 1941613) (lf 3375485)) (node (lf 846764701413179532) (lf 1679555) (lf 17249018041) (lf 12080021534)) (node (lf 1532077) (lf 117112082825364) (lf 3178761) (lf 125357748158536))) (node (node (lf 11074117765) (lf 136901614280873) (lf 59930162520101) (lf 3424599)) (node (lf 46732801155093) (lf 46734412161093) (lf 7449927759) (lf 10939924496)) (node (lf 55528088969221) (lf 15906480325) (lf 141304224768237) (lf 13423108168)) (node (lf 12684992677) (lf 16711868569) (lf 3178789) (lf 123159664394326))) (node (node (lf 22541666164743) (lf 4094124085) (lf 1612349146650951718) (lf 3342691)) (node (lf 117110136348821) (lf 8412670172895966150788) (lf 7449976881) (lf 10939990040)) (node (lf 1368103) (lf 16040714439) (lf 141304358985967) (lf 109962437656616)) (node (lf 11745419407) (lf 6376087579) (lf 3375413) (lf 15301697636))) (node (node (lf 92919001391241) (lf 139100905906333) (lf 128108608430249) (lf 3309935)) (node (lf 712735) (lf 127008023044231) (lf 2023651) (lf 92369446043676)) (node (lf 1333088032240467976) (lf 101553310987325458780586000) (lf 3162371) (lf 125356405981236)) (node (lf 97318390276241) (lf 8389304349) (lf 3440961) (lf 16913465468)))) (node (node (node (lf 873787397950718084) (lf 1387141674136010772) (lf 140202699612375) (lf 3293515)) (node (lf 12013756563) (lf 4228358193) (lf 8389501005) (lf 3473789)) (node (lf 303139) (lf 1794255) (lf 8389615707) (lf 14362001438)) (node (lf 1925295) (lf 14430134471) (lf 3277079) (lf 16644636744))) (node (node (lf 13221798021) (lf 4228358203) (lf 1603336999258325028) (lf 3178845)) (node (lf 46732801122309) (lf 55530236715013) (lf 7449731119) (lf 109960827043856)) (node (lf 88255274378863047984037892) (lf 5436465223) (lf 1153060609606910140) (lf 15033720928)) (node (lf 8707709976289488437388) (lf 16711852233) (lf 3309863) (lf 15772336214))) (node (node (lf 40133852209157) (lf 4094074925) (lf 127008828350631) (lf 3457381)) (node (lf 5838675987) (lf 56630687899719) (lf 1657385143260282928) (lf 109961363914776)) (node (lf 6912548903) (lf 1712209) (lf 9445881521099734106334) (lf 125355600674856)) (node (lf 3288719401) (lf 8389402715) (lf 3506485) (lf 139653278580836))) (node (node (lf 7379454317793297612932) (lf 516155) (lf 136904835670185) (lf 3441009)) (node (lf 153933305774088) (lf 44535120453641) (lf 2056371) (lf 117658213859356)) (node (lf 101716705222823) (lf 6107619411) (lf 3252619) (lf 138550545711156)) (node (lf 434227) (lf 53332690034775) (lf 3547567) (lf 434227)))) (node (node (node (lf 4630585349) (lf 846777897163571364) (lf 6510338129) (lf 3375445)) (node (lf 29139004465171) (lf 175926021685296) (lf 139104127590605) (lf 3383707)) (node (lf 1368227) (lf 1053962173398220994) (lf 17114833147) (lf 876574)) (node (lf 3288703013) (lf 15101255893) (lf 3473689) (lf 123159530176596))) (node (node (lf 319495) (lf 12819341499) (lf 1062977070778040484) (lf 3318163)) (node (lf 99516071190675) (lf 11953940565911115702276) (lf 110621361574202983892762670) (lf 125353990062096)) (node (lf 99517145063557) (lf 7449731143) (lf 2089087) (lf 1925283)) (node (lf 7449485359) (lf 15101141145) (lf 3424553) (lf 125359358771296))) (node (node (lf 79790579942186610048679940) (lf 8389107757) (lf 8781695141208057757862) (lf 3408231)) (node (lf 204807) (lf 56630687883271) (lf 1007715) (lf 125354526933016)) (node (lf 88859811084653856798556166) (lf 53331750395977) (lf 9445881518900173848766) (lf 16644374568)) (node (lf 3288703017) (lf 6510256205) (lf 3424567) (lf 138553901154406))) (node (node (lf 918828891648401540) (lf 516127) (lf 893035) (lf 3539313)) (node (lf 828750302635262088) (lf 1477220814650114056) (lf 1126035161941164210) (lf 10469859356)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 3326211) (lf 14362894422)) (node (lf 417811) (lf 53332690001951) (lf 3227975) (lf 417811))))) (node (node (node (node (lf 1335429) (lf 1482805) (lf 69825364418639) (lf 3457353)) (node (lf 7674566190327676371080) (lf 8523341883) (lf 1958123) (lf 3449251)) (node (lf 1946378261) (lf 745551) (lf 17114783959) (lf 286750)) (node (lf 10994736881380318609442) (lf 5704818709) (lf 3514795) (lf 116561655005256))) (node (node (lf 10000343173) (lf 516135) (lf 15504023779) (lf 3539285)) (node (lf 46731190542357) (lf 1728707) (lf 1135037413930401964) (lf 3539327)) (node (lf 55528357437477) (lf 893005) (lf 2072701) (lf 11275624488)) (node (lf 11879686309) (lf 15101255833) (lf 3391773) (lf 16644735060))) (node (node (lf 13356032135) (lf 12550824091) (lf 1612349146651181126) (lf 3490145)) (node (lf 99516071190661) (lf 125908377182341) (lf 1076488969238724782) (lf 85772107743256)) (node (lf 8412526040113757855906) (lf 14027448519) (lf 1720444884831944766) (lf 17046986878)) (node (lf 11879702671) (lf 1007707) (lf 3244331) (lf 138553498501216))) (node (node (lf 92918464454789) (lf 103915996946589) (lf 128108608659625) (lf 3309933)) (node (lf 712723) (lf 127008023060679) (lf 679987) (lf 138548666662936)) (node (lf 1384489) (lf 53331750363153) (lf 141304224751841) (lf 116560312827956)) (node (lf 3288670225) (lf 8389402653) (lf 3350935) (lf 16913358972)))) (node (node (node (lf 1597575) (lf 1387141674136125476) (lf 105785658223678075989245982) (lf 3195211)) (node (lf 1204243) (lf 12819316910) (lf 8389501029) (lf 3391869)) (node (lf 10551960982613777399822) (lf 1794253) (lf 1153058410315186360) (lf 1597470)) (node (lf 1925293) (lf 1761367) (lf 3211529) (lf 126457259802696))) (node (node (lf 13221601413) (lf 136901614280857) (lf 59930162274341) (lf 3473751)) (node (lf 29139004465157) (lf 55530505183301) (lf 7449927727) (lf 92368640737296)) (node (lf 55528894341157) (lf 13758931085) (lf 141304224768189) (lf 14228414548)) (node (lf 11611185293) (lf 15101239497) (lf 3227941) (lf 125358687682646))) (node (node (lf 40133852209159) (lf 4094124061) (lf 128108608413863) (lf 3375461)) (node (lf 117110136283269) (lf 1630279) (lf 7315529777) (lf 92369177608216)) (node (lf 3154452519) (lf 13893165199) (lf 141304358953199) (lf 116559507521576)) (node (lf 16040452263) (lf 14967070931) (lf 3391797) (lf 15772450916))) (node (node (lf 110512261177481) (lf 851282596235411612) (lf 136904835899593) (lf 3342703)) (node (lf 712711) (lf 7896134315035445444742) (lf 2023603) (lf 98966515908636)) (node (lf 1333091880732508168) (lf 1008921229322191048) (lf 3187075) (lf 12080472116)) (node (lf 97318457409704) (lf 12839492374438240419868) (lf 3473729) (lf 17047683198)))) (node (node (node (lf 1089541) (lf 101716973740197) (lf 140202699579599) (lf 3342667)) (node (lf 1220629) (lf 175926021685296) (lf 8389500973) (lf 3506557)) (node (lf 319523) (lf 1925327) (lf 8389615675) (lf 15033171998)) (node (lf 1532067) (lf 14967038151) (lf 3375385) (lf 138551887888456))) (node (node (lf 73735) (lf 4094124083) (lf 1603340847750348836) (lf 3277149)) (node (lf 83417800140907063963435012) (lf 55531042086981) (lf 69826438291535) (lf 116557896908816)) (node (lf 88255274414894044026257412) (lf 6376005711) (lf 140754468946108) (lf 15302156388)) (node (lf 1433647) (lf 14295834777) (lf 3326247) (lf 16644751446))) (node (node (lf 40134925950981) (lf 4094074909) (lf 131407143297191) (lf 3506533)) (node (lf 2080579591) (lf 47833655336967) (lf 1657385143260282928) (lf 116558433779736)) (node (lf 56627600613383) (lf 53331750412361) (lf 9445881521099734106302) (lf 126455112319016)) (node (lf 26941189333009) (lf 6510305309) (lf 3522869) (lf 15435915366))) (node (node (lf 86321394720901) (lf 4228341791) (lf 1049465172316979368) (lf 3457393)) (node (lf 10268876937) (lf 44535120437257) (lf 1859795) (lf 123155772080156)) (node (lf 97318121808009) (lf 14430150867) (lf 3260675) (lf 139650057355316)) (node (lf 3959857203) (lf 69825498701915) (lf 3178821) (lf 3959857203)))) (node (node (node (lf 2483134469) (lf 846777897163571348) (lf 193520556818512) (lf 3391829)) (node (lf 46731190509587) (lf 21475344432) (lf 139104127590573) (lf 3408255)) (node (lf 1466531) (lf 663629) (lf 16980599003) (lf 1925150)) (node (lf 4094042157) (lf 14430150857) (lf 3490073) (lf 125358553464916))) (node (node (lf 581639) (lf 16845873339) (lf 1044961022799544484) (lf 3375457)) (node (lf 99516339626131) (lf 125907840344261) (lf 140203773452495) (lf 9664552976)) (node (lf 125906229469349) (lf 5302181903) (lf 69827243663455) (lf 2031651)) (node (lf 4228243495) (lf 16711950489) (lf 3457321) (lf 126458870415456))) (node (node (lf 79791760533807327459983364) (lf 68723570810925) (lf 9076843046387410583718) (lf 3424615)) (node (lf 5838675975) (lf 12027664488512367419398) (lf 1007699) (lf 126454038577176)) (node (lf 127005338443943) (lf 5436448841) (lf 9408965512754617893054) (lf 138549740404776)) (node (lf 26941055115281) (lf 8389402709) (lf 3473719) (lf 139653412798566))) (node (node (lf 918828892453707908) (lf 1040447) (lf 909419) (lf 3359091)) (node (lf 10404369013426366930962) (lf 1477224663142154248) (lf 17114800375) (lf 15771861020)) (node (lf 8560118005452542083208) (lf 14430134419) (lf 3350935) (lf 15033983072)) (node (lf 12550840499) (lf 69825498701903) (lf 3342663) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4a3f9c27d0535 0xfe41c947f585aa 0x1a1c32147f785b2 0x4f411247f98b36) (w 0x144c2a347fb8196 0x151a3ffc28d0ffb 0x11b4181480189be 0x200e34886508607)) (q (w 0x136c21b88058ce6 0x20260568210900f 0x1804405c69d0c51 0x203e34e85d8901b) (w 0x1a4434748118b2e 0x13402980009027 0xa2c0a78228902b 0x16b42e38135030e))) (q (q (w 0x15b42b9856f0aea 0x13e422d48178002 0x12ac2a2481989de 0x207628e85329037) (w 0x207e05e80c70029 0x1a34410c69d0d35 0x20762b0881c9047 0x1e1a412c423088d)) (q (w 0x1e9a413c3b90782 0xede4138795076e 0x1b9436a83b50dad 0xefc3c543b7876e) (w 0xef43ca48278782 0x1b6a1dec8270f8a 0x1b94414c6d50776 0x1a442d343bd877a)))) (q (q (q (w 0x20ae34885ea8b4f 0x14da416c68b0c1d 0x1a7431f482f8a3a 0x20ce20f88318d36) (w 0x19fe2c5867f09d1 0x20d6115822f0eb9 0x18ba2e8c6870ba1 0x173241bc6610cf2)) (q (w 0x138c21a4839901e 0x20f6348861e9077 0x17c4323c6490c8d 0xa74420c41f107f) (w 0x211641585ce9087 0x1a1c3104297852e 0xe4c26f85428c43 0x1d241188772908f))) (q (q (w 0x147429a4749906a 0x212613f8546906b 0x20ba425c69d0bd1 0x203c2f4484d8ac6) (w 0x214614f8229109f 0x87a429c1390331 0xcc429c485589de 0x21662ec822890af)) (q (w 0x14e242dc1f50425 0x140c3dd485d891a 0x1a74338485f89fe 0xa7a431c65b10c3) (w 0x201426d4865909e 0x172431e861490cf 0x87a434c1870612 0x30400a486b8402))))) (q (q (q (q (w 0xcfc1a188468183 0x61c2bf85ca867f 0x172e40083928687 0x14da400c4e50869) (w 0x20fc14f484784d6 0x173a436c41f107f 0x1e0c00a486f8d22 0x19242ea47838e82)) (q (w 0xe2410988718c4a 0x1eda43ac1f510e7 0x1e2243bc3ab0782 0x21e643b8795075a) (w 0x21ee32a86790c45 0x1a6a43ec4350712 0x2114150484b9096 0x1896324862490ff))) (q (q (w 0x220627f85610a1d 0x143a441c3df0dcd 0x44c38b4885845a 0x46c08e817e8227) (w 0x2226246853a910f 0x193c32dc69d0cb5 0x223628c85469117 0xe22447c51f07a1)) (q (w 0x17240c3489189ce 0x15ee0cd857b0b93 0x1514430c8610d35 0x11b40b081809127) (w 0xe0408183d088db 0xe062c085da8207 0x1c3e384870f0029 0x225617582e50f11)))) (q (q (q (w 0x1a4a427c84f0535 0x1a4a44bc2110ba2 0x33c06048998d0e 0x79443f82148183) (w 0x157c2b440cf8256 0x226e0f282a090ff 0x227613f81e510a1 0x1d9a44fc5610f76)) (q (w 0x8a2450c6d7045e 0x213c11448a384fe 0x1b72452c27f109f 0x229e246848f087a) (w 0x16ea347c82b0d1d 0x83c0b585cf0d22 0x17b2454c12b03ca 0x129a455c5bd0d0e))) (q (q (w 0x162434c48ad865a 0x22c612b88a4915f 0x5ac26d8123114d 0x172a453c36503ca) (w 0x160c2c386a10c62 0xfec11485dd0bc2 0x19dc45345cb84fe 0x17bc2c185850b7a)) (q (w 0x1a1c31648a78bda 0xe4c459c6a10c5b 0x13842738849116b 0xa7a2e5c3fb0b96) (w 0x22e636488b7850a 0x181245dc2850d91 0x22fe32188bd8d0e 0x22be2f188af0a55)))))) (q (q (q (q (q (w 0x1772460c51d0aa9 0x230e35085dd8d0e 0x1b22462c5470452 0x1a142b948c781da) (w 0x232e00085c71193 0x129a466c43b0db9 0x233e21d843f0362 0x10fc298838b0449)) (q (w 0x6621c5c13f087a 0xb3c2e5426984d2 0x16f2469c14d11a3 0x5ac33a85bd8d0e) (w 0x10fc246812309b6 0x98c13448d58876 0x4464861084d3 0x214c11048c98612))) (q (q (w 0x235e46386d890a7 0x10ca46cc1f5041d 0xe8446b48db89ba 0x237e1fd839291bb) (w 0xaac158848d1199 0x187c3488602919b 0x238e44186d691c3 0x238c2b085cb0dd1)) (q (w 0x239646e814d059e 0x7c40d481ab0a71 0x91c1e848e7838a 0x1b8c08e81ed0332) (w 0xdf4280851f09fa 0x239c0b181c508aa 0x147c023811d038a 0x2142473c8e50db2)))) (q (q (q (w 0x53444e485184fe 0x40c03f489d83e6 0x10fc0a0813b002a 0xac402586dd0112) (w 0xa9417c82ff0556 0x2162081c51f059e 0x23a630088598b16 0x2274367827f0206)) (q (w 0x113c023814d023a 0x40e0f9836508aa 0x7cc44ec14d10a1 0x23b620186c891d7) (w 0x40c35481e911d5 0x1ba446e86d711ce 0x140428f84fd0ac2 0x1b8c175831d06fa))) (q (q (w 0x115447286d9054a 0x1aa6476841e8207 0x136a473c1ff0331 0x23360f282f9119a) (w 0xac436e849d0875 0x9fc14f48eb8556 0x23c624e843c91df 0x80c479c52109f9)) (q (w 0x4ec00a819911eb 0x127421d843d058a 0x23de2728228858b 0x9fc0a68123086a) (w 0x23ee0fa822891f3 0x23ec368826b0449 0x25c1f086c711f2 0x176430f86510712))))) (q (q (q (q (w 0x1804301858b0b02 0x143416286dd05f2 0xb3c152815f04fe 0x11c0a6811d0a02) (w 0xd942b086e90dc6 0x115446e86d711d6 0x17b445c48f9889e 0x79417c86050b06)) (q (w 0x23ac1ca88f90d9e 0x115422782cf0206 0x239436c88dd0dae 0x40e1b285610dd2) (w 0x18142c186430d51 0x40c1b788eb05f2 0x1154227841b059e 0xbac17888dd0dae))) (q (q (w 0x158437488e50db2 0x9b40cc410386ca 0x734041426584ca 0x1b6417580470206) (w 0x4ac21a410391ca 0x107c41885468d53 0x22ec36488318806 0x20c614288309173)) (q (w 0x137c1b288b90dd1 0x15f62bf857c9173 0x40e08185611171 0x60c21f81ab1159) (w 0x6ae116813f087a 0x15a4102852309f9 0xb2400284a7031a 0x6ac18e88cf06fa)))) (q (q (q (w 0x22b646e88e28aff 0x19cc46641038206 0xaac21d48b98c06 0x233632486309177) (w 0xe4a471c3930bc2 0x8ca47cc58b0c52 0x2fc4354217842e 0x23fe3fd801511fb)) (q (w 0x1b62480c12b02d5 0x40c36a82e711ca 0x239613f88fa8207 0x1b62081c3970205) (w 0x1584374810311a2 0x1b5c0a683df0dce 0x147c27e410391ba 0xc74251819891a3))) (q (q (w 0x14ec29b851f0a42 0x229c14f490384ca 0x229e13f86d503ca 0x23b613f88ed1189) (w 0xd9421888031171 0x1394475849d0dba 0x147c24688ed063a 0x9ac423853b0a22)) (q (w 0xb3c15283e10d8e 0x1b3c45386e70dc6 0x11540a686d1045a 0x1b5417588dd0dae) (w 0x143c46986d905ce 0x229e081844f0a02 0x95c37389030d8d 0x57c45286e304b2))))))) (q (q (q (q (q (q (w 0x81c0a6811d0466 0x1b6417582a503ea 0x113c280850f11a6 0x229e37488a70206) (w 0x18c42c385e111f5 0x1b42318c2730726 0x58c1b88631045a 0xe5c1f981cb0db2)) (q (w 0x147428785550aae 0x11c0a6811d059e 0x1b5c08188a7115a 0x115c227850111ba) (w 0x18c61b883928207 0x844422c8450535 0x162c2ec88fa914f 0x14940e5828e915b))) (q (q (w 0xbbc1a585550aba 0x11c152879b076a 0x23ae1cb855c9173 0x914476c3970aa9) (w 0x22e447581cb051e 0x22b645685e89173 0xa7a482c2590536 0x148c20c490783ca)) (q (w 0x24262ae85570696 0x13f41a583cf0831 0xa3c12282410aaa 0x22e41c789090396) (w 0x115422b841b0a02 0x7140ba8162848b 0x9161ef824482eb 0x14aa1e7c5250331)))) (q (q (q (w 0x1a3e12c82a10d1e 0x22e60fa82591149 0x4740b1822d0ed2 0x7940b74909829a) (w 0xbfc30485870b82 0x243602d890b86ca 0x24240af890f8ea2 0x1eec3cd83b50f12)) (q (w 0x2426023814d059e 0x2422488c4970a55 0x1924304491391a6 0xbfc48bc5c1122b) (w 0x36c392491982de 0x14aa484c9091226 0x22e43b34913899a 0x168245cc14d045a))) (q (q (w 0xb3c48545a18b12 0x1d3c48dc05b029a 0xe843d587871172 0x1a3a45cc90905ce) (w 0x40a347c1e5091e 0x107a122c2451172 0x91428748b986d6 0x1bba122c44f0a02)) (q (w 0x15cc0004909814e 0x24343aa491d8aea 0x24862478430923f 0x248e3a6827f120d) (w 0x1c52492c0e10f75 0x24a61fd89278806 0x1db2122c3df0489 0x170a495c7650562))))) (q (q (q (q (w 0x16242f145c38b12 0x24b613f88e88bc7 0x662497c2010029 0xd9417f493182be) (w 0x216a49ac05b1267 0x16242eb485b815a 0x232e4658186926f 0x48c49cc2ab087d)) (q (w 0x149410184fc9277 0x171e2e38186927b 0xc2249fc4dd0861 0x9840cc46118c22) (w 0x4f4497426184ce 0x214a133c225043e 0x8fe24584f5047e 0x191433bc6790ced))) (q (q (w 0x24be15882f890a7 0x25063e985610fa9 0x1e5c476c51d11d9 0x13d411149438f32) (w 0x48c3bb826b108e 0x3d40b68097015a 0x16142c3859d0b82 0x16c17e86070c12)) (q (w 0xac4481815f0ec2 0x1fc43f587d50e0a 0x53408e82cf054a 0xd94497458787c2) (w 0x1dd40fa88e9128b 0x72c3e98163110a 0x161c47588ed04e6 0x47428082cf1286)))) (q (q (q (w 0x115c2278047029a 0x1c8a2c3c2eb05ce 0x36439248e981b2 0x161c4748561128f) (w 0x2526250843c8b0f 0x14940b9831d0332 0x72c2aa81630a46 0xa9428788eb072e)) (q (w 0x15fa292c047023a 0x10fc19682c90056 0x24f40cc457f887a 0x15fc0a0813b002a) (w 0x24343af815f072a 0x1e5c3f387f10a4a 0x106c28082cf054a 0x113c023814d023a))) (q (q (w 0xbac173845508ae 0x6641bf88f48aff 0x23d60a0813b002a 0x42c49ec3e10e09) (w 0xcc01784fd048e 0x66418e82c906fa 0x14c4296849f093a 0x57c47a843d087e)) (q (w 0x1fac3cc890d0ec2 0x140416782a50ac2 0x113c023814d023a 0x15fc17582e708aa) (w 0x24f24a5c3850b0e 0x1fac08e815f1206 0x173c3488598929b 0x254601a82c8929f)))))) (q (q (q (q (q (w 0x23b44a6891b0ec1 0x161c2bf894b1286 0xe1422b8501054a 0x5122bfc2eb05ce) (w 0xd429d8219035a 0x5cc10b45878876 0x246e4018602842f 0x201a2c3c49d0b0d)) (q (w 0x243435781e906d6 0x71401482b10112 0x6640a4891f039a 0x123425183310656) (w 0x122c091814d023a 0x6b40a348078a42 0x161c403853b0432 0x13f428f848b063a))) (q (q (w 0x47416782a5042e 0x248a0a3c50f02e6 0x1d340f2816b1156 0x143c1ca8173028e) (w 0x1154227814d0a02 0xf7c2bf82eb05ce 0x24020a3c1230206 0x2244109421783ca)) (q (w 0xbe210cc5cf0c3e 0x1c2a2c3c2b1122a 0x14340a348079062 0x136c2c4867c923f) (w 0x177445145898be6 0x7cc2eec9230bda 0x53429684fd1287 0x250e0a689429297)))) (q (q (q (w 0xc41c488bb0291 0x1d9430f821f012e 0x17ac27381f50b02 0x58c49185dd0312) (w 0x252c4a184fd0a5e 0xc60a6811d0a02 0x177627e8511100d 0x107c403c4030e15)) (q (w 0x8a42ec858b0c7e 0x53413f85dd03e6 0x1d601480748bbb 0x534167890d0bb9) (w 0x14041ca803106ca 0xf7c2bf8147123e 0x113c22a810305ce 0x6b410f4031808e))) (q (q (w 0x8044798198828f 0xe0410c41ad8272 0x228a10cc0ad11f6 0x1764328843509ca) (w 0x1804301858b0b02 0x9fc10c4381925e 0x228a10cc3810eda 0xe060fa885b1072)) (q (w 0xd940a682191256 0xe061c087648433 0xc4424282c90875 0x8641c0458191ea) (w 0x122c27e4219829a 0x160410c8201035a 0x140416782a5002a 0x11542278047023a))))) (q (q (q (q (w 0x57c09182e7070a 0x4f40a08218835b 0x48c1ca8031035a 0xf7c2bf82e7059e) (w 0x2b410940318206 0x87429784fc835b 0xe0612588a48433 0x2194451452f829a)) (q (w 0x74c01381828b03 0xa94297889d04ce 0x80400a8047023a 0x474152821903e6) (w 0x19e43034027808e 0x1be2297c59d0433 0xbec1f082ab087e 0x16143038365125e))) (q (q (w 0x23943b242fb8b3a 0x165c2c585d905f6 0x1616056890885f7 0xbee2c282fb01e9) (w 0x24b204ac0950409 0x1ac41b2892f03ea 0x6d22eec6b50d7a 0x12c17d826500f2)) (q (w 0x16020dac1ed0306 0x60c0f6c27f03a6 0x7cc101801500ce 0x6d40cc852109fa) (w 0x2220dac2cf054a 0xcc4195806703da 0x63410184a5002a 0x19e0f9814d023a)))) (q (q (q (w 0x25425183d10639 0x14b427e80670332 0x53408e82a5036a 0x57c0418455089e) (w 0x91c0cc4067808e 0x14b424f83d109fa 0x20e162843d063a 0x53404180670bb9)) (q (w 0x57c01382a5008e 0xb3c08e844f08aa 0x19c06c871e80cf 0x1dc40fa885080cf) (w 0x160c302892e836b 0x7d42f687650eda 0x7b613f8851053e 0x7b2162c52f01e9))) (q (q (w 0x7a41b581b50106 0xe5c1ca802700ce 0x53408e82cf054a 0xbac1738455008e) (w 0x9e280844f02be 0x16b403089450269 0x42b6856f0b1a 0x180407a81ad022a)) (q (w 0x7a42c585970b9a 0x34c06e85d903c2 0x2b40fa88fb10a2 0x364386406784fe) (w 0x6d647083888107 0x1a6c45184e11091 0x107c31f858b0bb2 0x1ad2296c36503db)))))))) (q (q (q (q (q (q (q (w 0x9a297c36506d6 0xf7c2bf80310a1a 0x22c437840278206 0x1e4c3b2890303ea) (w 0x1bba2c0c14d023a 0x154033458387c2 0xe02033c58305f6 0x122c3b8853503ea)) (q (w 0x16040338903090a 0x59c0af8027110a 0x47428082cf054a 0xb9c22a844f029a) (w 0x40c1ef857f05d6 0x1dc08640278062 0x243440381ec8063 0xa7a033c365059e))) (q (q (w 0x53403340778bda 0x9c08183df0afe 0x16c1628932804f 0x15d42b9881480cf) (w 0xbee24f843c858b 0xe0621f82ab0711 0x9c2b9c0d90e21 0x3d2013c10305ce)) (q (w 0x15d605688fb1022 0x22c0c4e10a8d 0x23fa2b6c56f0ada 0x76c465456f845a) (w 0x1540698255049a 0x15d44528851009e 0x1d7c116877503ea 0x15a4486827f0a1e)))) (q (q (q (w 0x53420d8501059e 0xb9c3cb853d089e 0x9c2bf87430fca 0xa82013c10307be) (w 0xf8438145758bd6 0x162e07081028aff 0x16742d6c6790b7d 0xf3e24583ce8bbb)) (q (w 0x17b42cdc6870b35 0x19462e587768c0f 0x155a35ec0d90e29 0x38435e46ef8a3a) (w 0x9e08180270e87 0x237a0bac11d02e9 0x20ac30f481186e2 0x20ae1da82ee902b))) (q (q (w 0x225241cc2a50f36 0x227616782eb121e 0x22c63c3890d0e9d 0x227441c82e70742) (w 0x9c023814d059e 0x234c3d548bb8206 0x24343cc48e1876a 0x53416788d30ec2)) (q (w 0x57c37788bb11c2 0x9c08184570396 0x15407a48bb8a02 0x1e6a479c0a911c3) (w 0x1bca47ac2e7076a 0x240c3d588a504ae 0x1d9c17588ed03ea 0x106c15287a50786))))) (q (q (q (q (w 0x22ec22b814d023a 0x8b4013858b11ea 0x22ee22785010a1e 0x23043dd892703d9) (w 0x20e43c4834b06ca 0x11c0a688bb0742 0x9c2c588f508ae 0xb3c45848bb8a02)) (q (w 0x227441c48b1829a 0x23d445d88b10742 0x40c023814d0b16 0x100c389458b804e) (w 0x1e1c1b281ed1073 0xb3c3d585cb11ea 0x162c2b08027029a 0x22761d0892883db))) (q (q (w 0x22c63a8890d0f11 0x1e2245dc0db0e15 0xd943c4452d8a5a 0xb3c2e5852c91eb) (w 0x53444e83a1076a 0xe843dd452d83da 0x14b42b081ed01c2 0x99a0f6c1030b16)) (q (w 0x4740af822d04d2 0x162e08e81628a5b 0x8041c6802b0029 0x6a4110818309f6) (w 0x6a606082670272 0x13f409e837b0029 0x6a447380c10442 0xe841da82ef062e)))) (q (q (q (w 0x57c1168267047e 0x30422a844f0a02 0x306152811d008e 0x21fa0d4c0470b15) (w 0x384458423f89ea 0x304081814d059e 0x87a1bdc3a1076a 0x1ea211fc50f047e)) (q (w 0x7b4013837b07ce 0x57c130856e90ff 0x364389456f823a 0x239e070879a913b) (w 0x1d3c486878705ce 0xa9443f86f30ade 0x40c023814d059e 0xdee013837b0f4a))) (q (q (w 0x5b2054c0a901e9 0x2274081487f8256 0x3843dc4027804e 0x11c152882a91ff) (w 0xd9444a49038742 0x18542bd83ce912b 0x1ecc458830902be 0xf8c1ea80e10e62)) (q (w 0x9cc13d82750abe 0x47428082cf120a 0xccc0818457029a 0x15a41a582e505d6) (w 0x9c0f6841b1206 0x23fc1d08026879f 0xf3e0f68103079e 0x40c1e780e10ed1)))))) (q (q (q (q (q (w 0x23fa1bdc2eb06f6 0x40c175837b048a 0xe84415410383da 0x11c0138103054a) (w 0xdba081c3b9004f 0x444042808b00f6 0x1643588583010b 0xbac3b2890b0096)) (q (w 0x1ddc2e5876905ce 0x1dd40b18561039a 0x8c43a488a102ea 0xb3c08e814d045e) (w 0x9c079841b008e 0x158432841ed8206 0xb3c0a687750ed2 0x1c92122c027075a))) (q (q (w 0xf3e2e5837b81da 0xb444f81f30441 0x22c044811100fe 0x242c02580590d72) (w 0xeb41e788790ea2 0x162c0c481c50ac2 0xc5c167814d0a5a 0xbbc1a783470616)) (q (w 0x47440f83c1075a 0x1fe1528027008e 0x1b0c1e7c1110115 0x8fc025805904e2) (w 0x64c0e281cb1216 0x5340b1875f0312 0x14b608e881f0836 0x1404296856f0afd)))) (q (q (q (w 0x113c02382a5059e 0x1e5c3d4802708ae 0xd1c1a7824500fe 0xf0417783170696) (w 0x11c15281ed075a 0x194203fc103004e 0x1dd43b4834b1182 0xeb41e0822f05de)) (q (w 0x14040a6807f0a1e 0x113c02382a5059e 0x1bb203fc02708ae 0x164485410387c2) (w 0x19e42ef88e483db 0x16e2122c2170b7e 0x9a296c5d90d3a 0x172c3a8457b875a))) (q (q (w 0x1ae4036808a8aff 0x160e14f81d303d2 0x7a437a81110d71 0x160c452829f04ae) (w 0x23942ec869d0bd2 0xd1c46981f504fe 0x11c15282ef069e 0x15ec03f8027029a)) (q (w 0x235401782c88b07 0x91435c87af0112 0x242c1dc804b00b2 0x7942e58789112a) (w 0xd1c18582a5059e 0x58c2bf81c5069e 0xb3c08e814d0b06 0x1fc0138455089e))))) (q (q (q (q (w 0x11c152857b05de 0x9161bd87ba80ff 0x7b4362457f8ac2 0x3e407d87610116) (w 0x230411881750f32 0xd3c03f857f0a1e 0x15ec177834b068e 0xa941678501029a)) (q (w 0x9c22b844f008e 0x1c8a03fc0270782 0x3e63dc808b81da 0x83a03fc07f0af6) (w 0x5d612c80fb908a 0xbba2bfc2850a8d 0x91c27e45838782 0x9f442742498492))) (q (q (w 0x3f22ecc25903ea 0xf7c03f46518096 0xc24416863a8d63 0x1c4a207c40f0d87) (w 0x1ac401386c58772 0x176603f814d0bb2 0x1d9a3bbc1e50e15 0x176401383b90d62)) (q (w 0x1adc02583ce8bb3 0x9c43a781ed1216 0x6240c981c502be 0xf9c37941ed829a) (w 0x1e1c0f68261079f 0x1fc2938347069e 0xf041778317059e 0x1764023857b054a)))) (q (q (q (w 0x7b601383b9023a 0x99c0b181cb047d 0xf7c0f64267823a 0xf04177834b04ce) (w 0x9c08e881f0af6 0x106c293850d0bb2 0xa94023844f08ae 0x143a0f6c07f0a02)) (q (w 0x474133c1630462 0x9c22780470a02 0x2184269434783da 0x144c424434f8a86) (w 0x17664a8843c8af7 0xee446983ad0f35 0x15741a585828d63 0x1eaa2c1c2a511d6))) (q (q (w 0x160c1ef83b90d62 0x7b41a380470396 0x1fc2808457004e 0x1fe1df87c8804f) (w 0x1fc2c181cb04cd 0x1eb203fc047023a 0x99e36d81ed81c2 0x15741a582ef0776)) (q (w 0x4740b181cb11d6 0x1eba1a3c047054a 0x23ea2c1c6dd01c2 0x3843688259115e) (w 0x1ac448287688d63 0x1ac235bc48f0d63 0x1adc2c1843d091a 0xbbc1a5855d04e6))))))) (q (q (q (q (q (q (w 0x160e15282670776 0x14742c188ff0dcd 0x160e023814d0a22 0xe24358c815053d) (w 0xd2c1dd82ee8d6f 0x22140b985830aaa 0x113c22a8027068e 0x11c15284570a02)) (q (w 0x1c5a0b9c02704ce 0x160e209826781b2 0x2b412c88970a55 0x1f1c3de848f03ea) (w 0x14941d2876b0f3a 0x160c2aa848b0a22 0x1b6a292c8ed0742 0x5cc1758525074a))) (q (q (w 0x113c2808347110a 0x143c013845708aa 0x24920b9c44f0a02 0x1ba41a3c7c9074a) (w 0x115c013807f02e6 0x3d203fc501089e 0x5bc2df86790b3a 0xd1e013834682e7)) (q (w 0x1ba2292c32d0879 0x1f241a38583877e 0x245c17e4347804e 0x16fe02d82b102de) (w 0xc2c46784a70bb1 0xeb41dc83c105de 0x22b414c45d9854a 0x1dac12c871704fa)))) (q (q (q (w 0x20560f287c7029a 0x1a64415c5c302d5 0x1444110852b0246 0x8fc2af824b09ea) (w 0xbbc3de834b091e 0x8bc1d683c10bb2 0x6240e58815103e 0x140408e814d02c6)) (q (w 0x11542278047054a 0x15843e387c308ae 0x159401381e502ce 0x1c5a11fc07f068e) (w 0xbac0f6434b81b6 0xd1c2b2823f0db6 0x1e722ecc02700fe 0x205601380ad1206))) (q (q (w 0x1aec03a83310111 0xd541b4843f0876 0x182417e82ff0556 0xc743de85c10c92) (w 0x16c29185bf02de 0xe843c5855f0f3a 0xb3c28082e7072e 0x1b6c0b387c3054a)) (q (w 0x115c22a844f03da 0x176411f86db03ca 0x58c0e581cd038a 0x11c08e8167029a) (w 0x9c03f83470aca 0x22607083bc80eb 0x1eb40b1c0ed0e2d 0x1fc1a385650397))))) (q (q (q (q (w 0xfb437b41cd804e 0xa94060856f0f3a 0x15843e387c3008e 0xd1c2b280750ea6) (w 0x1c5a03ac02700fe 0x1a442f585650fe6 0x7d440a82110b9e 0x1f1c03a876b04b2)) (q (w 0x15940e682eb0ac2 0x1d6013807f068e 0x73403a83ad0db5 0x1fc1a38565004e) (w 0x1fe34e864e80eb 0x10ca060c4090afd 0x8fe10981cd89ca 0x17d434385d70ca6))) (q (q (w 0x5ca1a3c6990d26 0xb941e1417380b6 0x16c0b742e585d6 0x115644984d2889f) (w 0x115e22384dd0a95 0x1a6a2a5c4ab0a85 0x218426c456f80fe 0x16fe34386a08aff)) (q (w 0x1404231842708bd 0x14ac44c86528b9f 0x20ec1c445d7886e 0x192433145d98562) (w 0x1a4432e46098c12 0x1a6e1a684c88cc7 0x19d240ac4e30895 0x197c269881f8d0e)))) (q (q (q (w 0x20ee33884d8905b 0x1ffa416c82d0891 0x1a1c32947ff8812 0x211643d84308ca7) (w 0x197a427c48d0a69 0x19e433045bf8b7e 0x187e331861e8cc3 0x175a331c48f0a55)) (q (w 0x19522ebc2b1091e 0x31411246558cf2 0x181640f86048cf3 0xda440fc30109b6) (w 0x13d410f489380b2 0xe2404b8537112b 0x13d44278436912f 0x213e112821f0246))) (q (q (w 0x18a244cc4ab0f41 0x11422f407f80fe 0x227e27c821c8c53 0x2456c4f90441) (w 0x164180457d8afa 0x22c64258548915f 0x882469c4230891 0x6d417e4147828e)) (q (w 0x17ce2fa85f291ab 0x175a32fc6870cbd 0x17d42d545d78a26 0x110627884408b57) (w 0x156e2ad84eb0ab9 0x1f4a2aec0ed0e35 0x5222fac7970562 0xb608d802d035e)))))) (q (q (q (q (q (w 0x13120d7c11f0409 0x121c2634205890e 0xbbe15282ee898b 0xb32153c2a70705) (w 0xa8c16442cd8546 0xb2e15182ca8593 0x13220b2c11d02c9 0x12142524383890e)) (q (w 0x129e24284a6894b 0x5120a4c11b0291 0x46c0a541458236 0x25612380948297) (w 0x126a123c4870d35 0x45c0ae449b88fa 0x4ce08a813282bb 0x109225ec47f0979))) (q (q (w 0x45409a44258902 0x4de08a8136826b 0xcfa236c06508d9 0x79c449433f880e) (w 0x131e08a881683cf 0x2264c5790001 0x15dc00045718ae2 0x61e2e281868003)) (q (w 0xc2211dc5e50475 0x183c18445778c1a 0x171630983088af3 0xc222f2c6150611) (w 0x18641a243098c2e 0x10963268424868b 0x13a2306c68109d1 0x1a742d444e98d06)))) (q (q (q (w 0xd1634e83448b53 0x183211dc6910475 0x19242cf460d8d22 0x15de34485768b3f) (w 0x61a2b8c68b0ae1 0x1a2c2bc41878d16 0x16be34285ae8af3 0x17f22fcc6850bf1)) (q (w 0x19ac00045fd8d0a 0x171633585c48003 0x18e22d1c63d0b45 0x18f4264460f8c7a) (w 0x179631e85e48993 0x16da2d2c5e70b49 0xc4c00a45b78bce 0xa8e15180148627))) (q (q (w 0x52152c2a50029 0xc3400a42a98552 0xc6618c8014861b 0x522f3c74b0029) (w 0x1de400a46138f02 0x185e3bd80148c2b 0x5230cc7850029 0x1b4c00a46398efa)) (q (w 0x19263bf80148c7b 0x52326c7630029 0x4c18e40158d66 0x19ae395831c8027) (w 0xc72004c0090639 0x1cf4335400f801e 0x25608f8094863b 0x1092154c1210551))))) (q (q (q (q (w 0x1c9c2f341198232 0x179e39b8612884b 0x185a309c72d0c29 0x1d1c30c46158e5e) (w 0x186639986388c2f 0x192231cc6cd0c79 0x1ca4326463d8e6a 0x5635680148c93)) (q (w 0x8fa0d5c4710355 0x4ac21b423f8256 0x4ac400820e8c9b 0x7e40fb88ca8cd7) (w 0x85410881290d03 0x21bc401866a8d07 0x3c00987828cd7 0x10ca342c7e30012))) (q (q (w 0xa8426e85eb1006 0x1a1e095848f0d1e 0x24dc32981cd041d 0x123c29586990d26) (w 0x6cc29b41cd8256 0x8041104653894a 0xac43cc4689827e 0x194c299468b8faa)) (q (w 0x174c32a84328ca7 0x4ac0e6820f09ba 0x364390468f891e 0x79412c86868d23) (w 0x734270868e8d0f 0x1a3e455816a839b 0x1e5234dc51b1091 0x1a7616782e7126a)))) (q (q (q (w 0xb6112802d0219 0x5c2356c3650601 0x224410846b38b86 0x232a369c86f107a) (w 0x15620a8c15102ae 0x12a426947298a3a 0x1cb6069891c8e57 0xc2239ec3f71119)) (q (w 0x14e23a5c35b06c6 0x1244268476389ea 0x1dee0aa88d28ef3 0x5ba3bec85d09b5) (w 0xfcc2aa477f844e 0x150420f47818952 0x11fc269454189b2 0x4540b5478588fa))) (q (q (w 0xf4c1844115822e 0x1dfe2e1877e822f 0x1506325867d0a81 0x200609684911191) (w 0x199e2f286670935 0x2ac04d80dd0af9 0x1342be481781ea 0x34c40b804d80a6)) (q (w 0xf741ff8308902f 0x205c3a5885d883e 0x124425883089127 0x191433b84db09b2) (w 0x224e40b88930e96 0x4b40a980d30af9 0x34c026817102de 0x23262838728809b))))))))) (q (q (q (q (q (q (q (q (w 0x205e40b83d30e95 0x205a475c27d0e41 0x23ac14f85ed0b36 0xa7a40bc7e10e7e) (w 0x19dc3be48ed91d6 0x23ac47fc29f0bde 0x224a40bc51d102e 0xa7c1e985ed0b36)) (q (w 0x1cfc40b87ef04fe 0x205e3d387d10fc2 0xb2a2c9c0010b25 0xe7c1968223006a) (w 0x14dc29d838d09ea 0x171a165c377019a 0x9d413d877f058a 0x17cc150825b053e))) (q (q (w 0x45606985c3022a 0x1e52026c5c30099 0x11e2162c365073e 0x182c34e8459073e) (w 0x1df418484f1009a 0x1f8439f816707ae 0x12a43e884db0922 0x12ac3ed85090962)) (q (w 0x134184469d89b2 0xf5c20f83e507fe 0x1a7433e867b0c8e 0x1f443f0873f058a) (w 0x1c042b582ca809b 0x13620d87ef009a 0xe3424682ab103d 0x452162c0cd0a72)))) (q (q (q (w 0x19f43be41158fc2 0xd941628701022a 0x14741cf879500b6 0x22da026c377009a) (w 0x100c20f864b0be6 0x205c02687b6822b 0x26604c84c8809b 0xb1621184ab088d)) (q (w 0xb2e0b8842f09b5 0x10be02d83650602 0x1e541f0839f0f4d 0x22f433b87d1085e) (w 0xa842f685ef0b7a 0x92c13587b70e02 0x1384114404d809a 0x16c15883008d3b))) (q (q (w 0x240078616902f 0xa242a348938fd6 0x11f423f84d08513 0x1cb606e872c9207) (w 0x132482c8210b2d 0x144c331404d83ca 0x16c1b2881e9213 0xe341cf82ab0f2a)) (q (w 0x1e9c3808377019a 0x123c0f283df07ce 0x1343e887b70fda 0x6ec0de8544809b) (w 0x7ec143822886ef 0x24362408432903f 0x47424381cf04d1 0x2ee2c980ba921f))))) (q (q (q (q (w 0x234a2c9c03f0895 0x3d20dec1bd0372 0x111a029c0530156 0x248e19d891f8682) (w 0x10c22c9c03d0b25 0x13d429b49258846 0x11fc2a142238446 0xc9c21849278906)) (q (w 0x24ae24685329253 0xffc20f83390a85 0x243623e890c925b 0x2ea499c93f0a55) (w 0x9dc14d40bb8122 0x17740b8493584a2 0x137449645dd81ea 0x250e140829e927f))) (q (q (w 0x251623e84810861 0x17224a5c51b0a89 0x18620eec1d503ba 0x1ed40098009001e) (w 0x107c45f8300929b 0x17a44108546917f 0xa7c455816e92a3 0x254e2f9829a9157)) (q (w 0x3d24a8c9510535 0x20842a446078c0e 0x22c6458829e92ab 0xbf24abc4a90a85) (w 0xfdc2f249598556 0xfdc308495b87fe 0x21642dc495d87fe 0x1fac009889290b3)))) (q (q (q (w 0x257e25485489127 0x20d24b0c8031289 0xd9443648358ac2 0x258e201828503ca) (w 0x15ca464c5611191 0x123c26d496580b6 0x232433e87a912cf 0x10ba4b4c2730efe)) (q (w 0x17bc2de88bd0cee 0x25a43d5442f8bda 0x1e7c217829f04fe 0xa7a4b4c36503ca) (w 0x10bc305896b8efe 0x10be1b281e5102e 0x9cc46483df0fa5 0xe1c18048c9885e))) (q (q (w 0x17b42cd88bd01ea 0x23243ea496d86ca 0x10bc4b6829f04fe 0x1341d081e512d2) (w 0x25aa217c57312ca 0x79420f864b0be6 0x10bc1f983651193 0x1faa217c9650ae6)) (q (w 0x2596243848b0aaa 0x1fe607a87f9083d 0x25a61cd84f708bd 0x117c22c81cf0b15) (w 0x1de2cd807692d7 0x13124b6c1551155 0xea4217496f83a2 0xa14458404d809a)))))) (q (q (q (q (q (w 0x13435e442f8806 0xd261a48382809b 0xd5c17c833b083d 0x7660ec894292e3) (w 0x247a4a1c1bd053d 0x1264218491f85a6 0x13c17142af855e 0x107a24cc30105f2)) (q (w 0x56411449239246 0xcd4223497384f6 0xbe2491c9230672 0x100420f4975859e) (w 0x116403a845a92ef 0x107a03ac4ff0a7a 0x9fc14d497986ce 0x25f6062821e92f7))) (q (q (w 0xd3a4bfc60d0d3d 0xa4a4c0c4ab0a26 0x1152148c2910326 0x13f2149c48f0a26) (w 0x1a942a44455854e 0x261633b84d89307 0x18a2499c48f1265 0xb4c22340438086)) (q (w 0x12ac2a44629895a 0x26261428403130f 0xb543fa8781088d 0x262e16784588f03) (w 0xaea4c6c8ad087d 0x21a215dc56d0bee 0x151c19e84b30a36 0x202c41083930a92)))) (q (q (q (w 0x263e431844c8bef 0x143a40ac8150fe9 0x9c22d49918a02 0x23344c1402788b2) (w 0x107a4c1c7f50956 0x109c21d499387fa 0x109c013499588c6 0x143a4cbc50108c6)) (q (w 0x15f24ccc50108c6 0x266e18480d501be 0x12c4168833f0689 0x111a19fc8211016) (w 0x108c4904345906e 0x248643084d0906f 0x21f24cec4ff0e51 0x15124cfc4230562))) (q (q (w 0x21141c449a18b7e 0x268e2118432908b 0x8424d2c42709f9 0x9f414f49a783ea) (w 0xa6448985449353 0x26ae25489969227 0x8924d6c8710421 0xa6a4d7c22b027e)) (q (w 0x2cc10849b184b2 0x26d60d881449367 0x19624dbc4390719 0x159c423482b9056) (w 0x26ee117821e9373 0x26724dec56f0861 0x195421a499d8ac2 0x17cc32c49bf8ba6))))) (q (q (q (q (w 0x270e13f85449383 0x10fa4e2c32d0949 0x13424e3c8f10592 0x272e21889c9900a) (w 0x15624e6c4a10289 0x25be27f855512de 0x273e33285e31145 0x15222e5c1550b95)) (q (w 0x7d430649d184fe 0x2756213843e93a7 0xa624d6c9ad0711 0x198416249d784fe) (w 0x244612e891093b3 0xda60f4836909b1 0x8924edc1e509b1 0x23c416485310066))) (q (q (w 0x4fc1d0843f087a 0x20cc2a448f1845a 0x277e139829a93bb 0x10ea4f0c14d02dd) (w 0x26d627b843f136a 0x18ba4f1c2730531 0x24ac21849d993b2 0x4fc05e822093cb)) (q (w 0x1556209855493cf 0x27a605e80c70c29 0x8724f5c1c90705 0xc224f6c13f03fe) (w 0x21a24f7c327078a 0x5124f8c2870516 0x2d42be49f3806a 0x4c31c49f58142)))) (q (q (q (w 0x27de3718009001e 0x14cc0d9823d0331 0x1a0410849f98a6e 0x172407784c88d03) (w 0x27f606c870693f7 0xeb439880ed0e0d 0x7a441f88b88e0f 0x20fe13e88648e63)) (q (w 0x1b2a432c2b10869 0x1b2e39f89fd0e0e 0x1c1e27e84510735 0xac39fc32d0591) (w 0x13fc2b2850e93fb 0xd361a682ee93ff 0x1a343314a0188b6 0x1832501c5130cfe))) (q (q (w 0xc7c1f84a058a32 0xcd426f88de940f 0x150414f492d925a 0x16b42e9820e8a83) (w 0xd601a82c89413 0x27a22dfc5bf0a95 0x140401340c98192 0x269628089a4804f)) (q (w 0x279a4f4c47d13dd 0x11f433349e78456 0xcfe203833e8ccf 0x23c2383c5090e0d) (w 0x158441748f188e2 0x1174276846093df 0x118610089e688bb 0xcfa4f3c3fb1305))))))) (q (q (q (q (q (q (w 0x27d408b433f86b2 0xbf41ae835700a2 0xc2208bc6cb05f2 0x1aa2505c3d307ba) (w 0x28c04c4a0d8846 0x13cc4db40998d96 0x9ac29b853b0446 0x27141c640a3819a)) (q (w 0x88c29d84f30362 0x88e066826b108e 0x8d404885931195 0x5ac109820f0376) (w 0x178c2e1893711f6 0x6ee365815503ea 0x6ec0b5819f041d 0x5540fa85c3126e))) (q (q (w 0x70c42c816a8377 0x6f63bd8155037a 0x8c2c980910991 0x21bc4018213086a) (w 0x4ac21181f50b76 0x6410944f38d96 0x6ee0fa89370376 0x6ec32c84cd0865)) (q (w 0x13cc0b6816b0377 0x6f421181550b92 0x1dec23f812b03ea 0x11fc0dd41bd8d96) (w 0x5540b6816b0ef6 0x124c2e341bb8846 0x84a266c6cb08fe 0x1b2c15d44f38262)))) (q (q (q (w 0x164e2b188c08577 0x1b2c1c489f51415 0x232e4df821290b3 0x8d611a82370451) (w 0x111a11bc8f70891 0x23de211844785aa 0x10324bec22b12f9 0xe6a206c5790c76)) (q (w 0x12f231dc50706fa 0x164405b49b78382 0x1eea05bc6cb0ada 0x1c924dfc40307fa) (w 0x26fe4df871507f6 0x13f2507c4c108b9 0x198a2a6c54f0a9a 0x1584460454f91b6))) (q (q (w 0x39c07780b691b7 0x70426c4a1181c2 0x200c11f4a138372 0x285e419854a942b) (w 0x3c6114803d01e1 0x21a22bfc57f0a91 0x10d421983250926 0x10142a143258d96)) (q (w 0x17fc1704a198a32 0x101420388689437 0x7dc4044a1d8d96 0x194c24f85329013) (w 0x288618f841e943f 0x542341c6cb0d05 0x1b2c40041518d96 0x15b6365856c9003))))) (q (q (q (q (w 0x15c2000c6cb0001 0x1b2c2be45718d96 0x2476365891c8afb 0x1722264c6cb0991) (w 0x1b2c1a145c98d96 0x171e36585c68687 0x21a20c3c6cb030d 0x1b2c0ee48698d96)) (q (w 0x2ee36580ba83bb 0x17da396c6cb0e59 0x1b2c4cd45f78d96 0x27c636589f09337) (w 0x27d2340c6cb0d01 0x1b2c4fd49f58d96 0x1b941d187b68d97 0xe841dc86d893f7))) (q (q (w 0xeb436b4a2393f6 0x16044534a258f36 0x572513c2850806 0x18da2dac4c90b6a) (w 0x28ae5038a298b8a 0x274087803b0af9 0x43a04ec0af020e 0x2844fa80ff0076)) (q (w 0x169431a809d140e 0x288419c83090aee 0x17a42d4847f083e 0x289201dc5f10c8e) (w 0xec14d409d9446 0x1cf42a3851b144e 0x100c14285490ffa 0x41e05688a68077)))) (q (q (q (w 0xc220bcc06d02f1 0x254c353433993ea 0xee142803b0aef 0x1842d2c56d0b19) (w 0x4d426485b080c3 0x16a627f88da826b 0x15fa31ac4070a91 0xd9426c47fd86ca)) (q (w 0x13fc28087de940f 0x28962be83089443 0x289e1ab82d105f1 0x5ea516c12b0425) (w 0x24c2517c1810052 0x28c622e8931823a 0x83c10880210269 0xb5c4fa8118826b))) (q (q (w 0x64c1374a3385aa 0xbb422f4a358312 0x2da51bc50902c2 0x95c4d94a398122) (w 0x28ee1568a249367 0x10ec01ac0350879 0xc4624484850622 0x5c2022c04505dd)) (q (w 0x19440b84a3d8256 0x116c02384588ca3 0xb82023c489090e 0x1c7a170c6110bfa) (w 0x55447d4a3f81da 0x290e289881a9483 0x10f2149c4ab0525 0x113c091879308de)))))) (q (q (q (q (q (w 0x2916244848502d6 0x1ed2523c3a10621 0x125c4344a3f947e 0x1fac27f8556892f) (w 0xa1c0d281bc9493 0x21bc0fa8a41041e 0x10cc2dc865b101e 0x108c09585bb1006)) (q (w 0x20ae4158432834b 0x5c24c0c3fb1301 0x282609581f51412 0x1ed250dc57d1435) (w 0x122c2994a4b81c2 0x27cc21d4a4d890a 0x12140c789f3887a 0xa1438f418f8912))) (q (q (w 0xf6c1f58610949f 0xbba05bc91d016e 0x11c22c83a50776 0x294652787ea85df) (w 0x121c24585070aa9 0xe9452586e28aab 0x9541a14a53877e 0x3843714a55849a)) (q (w 0x296652687e694af 0x87411080c504e1 0x296e02d88aa84e3 0xcf416f857d0bfd) (w 0x297612e886885bf 0x205252fc2b11419 0x169402f481585aa 0x16961ef8a5880bf)))) (q (q (q (w 0x298649784cb11ed 0x5c2531c4ef0439 0x196c40a4a6580b6 0x12bc4344a679016) (w 0x29ae10682a094d3 0x140422d80470b15 0x268c44581bc808f 0x121c02341bd8256)) (q (w 0x6f2023c489032a 0x123c0e6825f04a6 0x9cc13f8a48832b 0x1ed20dec4870916) (w 0x73607087a50742 0x8c437181bd020e 0x8b43b8825903ea 0x6543e7425394b2))) (q (q (w 0x63e3ad8771031e 0x16f452280e10099 0x6560f2829f0bda 0x22ac02d83bb0f25) (w 0x1b8c0ca87c303ca 0x1f640aa818f045e 0x6f4129875b008e 0x140c525404794b2)) (q (w 0x6562d287a4831f 0x6f61df83b90f86 0x1b8c023818f0a1d 0xeb451f4047837a) (w 0x137432d8446837b 0xd9420f8a170c7e 0x295a129c3fb0956 0x9ac29c458b837a))))) (q (q (q (q (w 0x21a22d2c4850916 0x25c413c828303c2 0x180c320829b0542 0xf4c12586d30bd6) (w 0x1dc405683dd0a72 0xac41f086ff0b4a 0xea43c98a470f9e 0x162c3da83a10f4a)) (q (w 0x1fac242847b0916 0x1f0c0de86e30ac2 0x1e920dec0470ace 0x6f43f383b907be) (w 0x106c0de8568890b 0x24409a458b808e 0x56c0fa8a410422 0x96447289110cc6))) (q (q (w 0x1a9c49b85e30a26 0x9fc521869f1026 0x16961df87c282b7 0xf7c3e14485890a) (w 0x11c0de87e70aca 0x73624286e3039a 0x6f402383b10ad1 0x162e0e6858a8dff)) (q (w 0x122418b848705dd 0x23dc445843085df 0xbbc3ec84ab0846 0x1e4c3da848f0562) (w 0x162c3e183bb074a 0x6f43f386ff0f4a 0x15a2177c1cd0fd6 0x1f3c37f83110776)))) (q (q (q (w 0x7340de804705de 0x11e24286e3031e 0x1ed43c083751335 0xad425687a50742) (w 0xabc21884d10562 0x200c405865b0cee 0x107c320863f0c8a 0x11d43c9847b06ca)) (q (w 0x1f9c24787d90846 0x13fc23887cf149a 0x11ac245896f07e6 0x292a0c7c317008e) (w 0x63e0c787c30aaa 0x63c37183b90329 0x63e0c786e30b4a 0x198c26982951035))) (q (q (w 0x198440986710d46 0x12ac247865d0cb6 0x2b436941958a26 0x290c15889bc837b) (w 0x1ed41d08a4f0f4a 0x1fac255819511ee 0x29343f3848f031e 0x1f3c21184750f26)) (q (w 0x11c23587d908e2 0x7364318446831f 0xa56218891b05f1 0x63a177c51510d1) (w 0x63e023875b0a16 0x25ba188c4030e3d 0xc6c18b83758832 0x122c02384690836)))))))) (q (q (q (q (q (q (q (w 0xc5c4c087ea862f 0x79452687e7091e 0x1f3c23487d9031e 0x142c3da804708de) (w 0x150218bc3a9008e 0x142c2ab431b8bde 0x121c245886d04e6 0x13fc0c781e5008e)) (q (w 0x11ee18b879306ca 0x11ec1f9850b12c9 0x11e02384ff0a7a 0xc44436447b94a2) (w 0xd9402387eb08f6 0x63c0f283170f26 0x124c2488868808f 0xc4645a854a831f))) (q (q (w 0x1f0a18bc1950589 0x111a023c04714a6 0xc4435084e30cbe 0xc4616a84ab0a96) (w 0xe2223dc12b041d 0x15439644858562 0xffc25b8542890f 0x122e01180ba8913)) (q (w 0x145605682b10da5 0x7722a0c1510895 0x9e44a541dd8992 0x162e02d83008aab) (w 0x16962e381531239 0x15f2371c1e509b5 0x21a237fc0d501be 0x78414c471f86b6)))) (q (q (q (w 0x1dc60c385b28eb7 0x5723c0c31f09b5 0x11c3f147718ee2 0xa0c13c85c8808f) (w 0x85409286828f27 0x1ed619e83088f4b 0x24723e1c4dd0891 0x70c22447cf81de)) (q (w 0x42ca41bf837e 0x54c264400181e2 0x70e0f4829e81e3 0x17222cac0b51239) (w 0x13623ecc5e5024e 0x15f23f1c341066e 0x158c39447e781de 0x21b615b89288fd7))) (q (q (w 0xfbe2e2863707dd 0x270a2e2c5170a55 0x85a31bc48308fe 0x2b4386488b82a2) (w 0x9540978214916b 0x15241e387b49223 0x9442e243c78a8e 0x8e611c867e8f6b)) (q (w 0x2c41ed83eb1449 0x6401081708163 0xcd419e84d087b7 0x75e0eb85c6866b) (w 0xfae09282550429 0xa22386c0ed0e19 0x12cc2a442898a36 0x7d409284c69237))))) (q (q (q (q (w 0xf6430849298256 0x77c0eb496587d2 0x9dc14085c683af 0xe2419182ba83bf) (w 0x260611382988577 0xde01e803702d9 0x1e061f783270f01 0x1e024dec24b13c5)) (q (w 0xbf21e2c7e3078a 0x10ea3c0c2d700a2 0x27c05847e389e2 0x28fe24f814493c7) (w 0x6aa0ccc0470331 0x11c13241ab808e 0x986023826084cb 0x9a2467c047119d))) (q (q (w 0x11c0044269808e 0x3e023800e8013 0x27e2009c0470025 0x11c51849f9808e) (w 0x11e02389309463 0x75a498c1fb0cfd 0x247402f8169103e 0x75e0fd823882d3)) (q (w 0x24c209bc1a3026d 0x9ec2e441a38a2e 0x145e24784368473 0xe223e7c0e70f9d) (w 0x3b4206481f93c6 0x291607086ce9263 0xcde19d833705f1 0xcee08f811b0441)))) (q (q (q (w 0x13741e5891f0819 0x2400984248797 0x22d645a86c8881b 0x11ce09f84731319) (w 0x247e0f0849309b5 0x27524c6c06d0d69 0x3843734a4788ce 0x292e07086d09493)) (q (w 0x83c09a819d0531 0x93412a85c8826b 0x1b6c056876a949b 0x1ca426089f8949f) (w 0x147436685050b26 0x38446345058ac6 0x294e211843494a3 0x1b4252bc0ed0e15))) (q (q (w 0x16162c286c70166 0x1db63b680ad0db9 0x14e403c807b0949 0x7a402e44a5821a) (w 0x44e08986ea94b3 0x29b637581110d55 0x291a537c265105d 0x158c5374a47827e)) (q (w 0x29c6140886894df 0x1292539c38f137d 0x87c11284f5027e 0x38437444a584d6) (w 0x29de134853694eb 0x1b1c05f80cb0c71 0x29ee01282ba94f3 0x29f612a812f041d)))))) (q (q (q (q (q (w 0x23ea53fc19d0541 0x26de25e89b704f6 0x215a206c00f0819 0x129409c807d09ea) (w 0x1fec112810d043e 0x1296246843680fb 0x28ea42bc1c102b9 0x102438b4a3b8566)) (q (w 0x26c055857c9503 0x2a0e25985448137 0x21b2502c1191409 0x2752436c8030846) (w 0x12cc26949d5827e 0x2d448e8964950b 0x1522543c3890142 0x281242bc8fb10ae))) (q (q (w 0xacc1588a3b0afa 0x2a2641089c2940b 0x117a545c0e10dc1 0x27fa500c46b1402) (w 0x214c26c4a8d88e2 0x1bdc05386da951f 0x2a4e19183ee9523 0x60254aca3b0711)) (q (w 0x187c1624a97808a 0x2a6623589908c3f 0x1c8209dc13b05f5 0xf2c3184a9b81da) (w 0xade15b83ee8797 0xcfc41e80ef103d 0xa741b885e90bd6 0x44403e429d84fe)))) (q (q (q (w 0x19e203ec26b018a 0x127c0cc467984d6 0x227c17d8198903f 0x60c0e2826913da) (w 0x18d44f142fb82fe 0x20f4351838901de 0x12ac162865d0cc2 0x2a6a4f6c27f05aa)) (q (w 0xf7c38b4a9d877e 0xf2a54fca9d01da 0x202c32d867f01da 0x8450843cb8c9e) (w 0x1bc41f0878a9423 0x1fdc3f383089543 0x6640ff897c8fcf 0x2a7c0454aa384c2))) (q (q (w 0xcb619684a6953f 0x10f2253c43f087a 0x3b438c4aa58e7e 0x1efc15889ec954f) (w 0x27b61b8878b0dee 0x1fd2554c3e10df5 0xdc455482d513b2 0xf8437849d987f6)) (q (w 0x27664f689d91557 0x10c41f988f90c9d 0x14cc185848d12de 0x1c1447cc5610ca6) (w 0x10c24f6c37107c2 0x2ab647b82f90996 0x2aa421182d513d9 0x3b438849ed8562))))) (q (q (q (q (w 0x27640b189ed155f 0xefc27a867908d6 0x18c5004ab18442 0x1e62559c15f02fe) (w 0x27644f6c16313da 0x2ac428785611566 0x9a427784f5077e 0xcec11288ad0442)) (q (w 0xe22558c679071e 0xb1230fc2d50c3e 0xb545564ab385aa 0x27ac22c4aad8846) (w 0x58415283130552 0x3dc443818302fe 0x2f433c89d908d6 0x2762152c53d018e))) (q (q (w 0xa9633c82a50a02 0x2ab44eccaa90f7d 0x188c32d82190caa 0xdc415883890c3a) (w 0x185a554c0971542 0x3dc2b0817f02c2 0x19e4554846b0a1e 0x27b2063c0c7017a)) (q (w 0x31c27584ff0a02 0x19e455883bf054a 0xefc1f087bc818f 0x19f2152c6790df2) (w 0x31c15244eb8be6 0x7240318180818f 0x13e422d8a01054b 0x9ac551897d02be)))) (q (q (q (w 0x213c43d889693db 0xcdc00c80b6909f 0x202c48a863105fa 0x39c077864f0cae) (w 0x108c16a899f086a 0x157405bc2b106e2 0x31c557812301e6 0x27b243dca9b153e)) (q (w 0x225e23581390236 0x193c19f80ef0161 0x1084047887d086a 0xdc41c78a010c7a) (w 0x74c14e408f8562 0x11ac04780630302 0x12a422d408f8562 0x11c047429d8a8a))) (q (q (w 0x4e4091824b04c6 0xe3c44b86f7027a 0x11ac28785610f92 0x7240c0408f877e) (w 0x18f4152881893db 0x7fc1008199008e 0x4e408d808f043e 0x23e23583bf027a)) (q (w 0x200c2fb8673123d 0x18044ba42018c9e 0x124c21085f708be 0x9fc1008437086a) (w 0xac41b883dd07a6 0x98c023836507f6 0x117a100c1390246 0x11c0e484c3152e))))))) (q (q (q (q (q (q (w 0x13e40ff80270332 0x23c49e8201043e 0x143c2b081390236 0x2a841c7889708d6) (w 0xe3c1df887b112e 0x23e54d8a9f018e 0x1bec1df83e10f7d 0x140409180f3016e)) (q (w 0x2a7c42a826b1536 0x1bc41f088268403 0x23c42a826b0402 0x23e54d8a9f018e) (w 0x18f413f81610539 0xfec4ab42018f92 0x11ac100893d004e 0x108430e882113b2))) (q (q (w 0x267c43e838909ba 0x27bc55083710562 0x267c4ec4201877e 0x804550850106e2) (w 0x31405e821b077e 0x4f4091808f012e 0x2a9c54d8a9f018e 0x22b4298843c811f)) (q (w 0x221c17d40bd844a 0xaa44e340c7827e 0x1184063806900c6 0xe140478471027e) (w 0x2a6c1e08a9f1536 0x80607086de811f 0x197430685131491 0x1e5a10dc423058a)))) (q (q (q (w 0x108c10d82d51406 0x88412581f30402 0xac430f421b844a 0x38436a426386e2) (w 0xa961008263053b 0x23c1b8821b012e 0xbee07086dc8437 0x5ea10dc08f0436)) (q (w 0xe2221bc15f03d6 0x1a4c1f686211422 0xdc428985d70cc6 0x92c14e8a490562) (w 0x262c17e4461844a 0x4cc2a2801b0952 0x16bc0d0842113e2 0x198c21883e907b2))) (q (q (w 0x144c247851712ca 0x1a5c19f8a490562 0x189441082190caa 0xac41c4861d0c46) (w 0x11ac047816706e2 0x118404b829d1536 0x23c17d821b011e 0x10c41f483ca8267)) (q (w 0x80421182d5091e 0x106c1b8822103e6 0x20dc10041a18562 0x25c1c486230caa) (w 0x292415883710342 0x27fc53a41a1853a 0xbec0d081f388d6 0xf0c0478a9b0266))))) (q (q (q (q (w 0x4ce047838f070a 0x1a5c31186551265 0xdc415883890c4a 0x1fc413187dc8343) (w 0xa943cc41a18342 0x140427f808f0342 0x88404b8a630496 0xbec54d813309de)) (q (w 0x2dc36f4133811e 0x19cc1bb8a848343 0xf642fb8a1d1042 0x974327880307d2) (w 0x175c28b827f04a2 0x144c1588371091e 0x7cc07081a08437 0x29240478a9b0436))) (q (q (w 0xa740998123011e 0xf0c04782fb011e 0x4ce047838f070a 0x188c32d821914c1) (w 0x68642283890c3a 0x7ce2b38a990401 0x1a8c07786350161 0x9fc25582c50cc2)) (q (w 0x1ba204fc09f05aa 0x13d4363809f11f2 0x25c427822104d6 0x159c54c82b106e2) (w 0x6840f982d50846 0xac41b880b70246 0x23c0f982d50846 0xe141e180e11536)))) (q (q (q (w 0x27e099808f071e 0x1bc44dc826b1129 0x134a053c097014e 0x27c14e40b1833a) (w 0x27e04782fb011e 0x27540d589fd0879 0x2de09f8471084e 0x10fc21e81b30659)) (q (w 0x4fc23888ad044a 0x10f4019873e8267 0x1a8c5214033887e 0x12ac223827f0cc2) (w 0x38437386e90dbe 0x4cc0198421053a 0x2dc09f8471151a 0xcc11040b7870a))) (q (q (w 0x2da099c4ed09de 0x4cc44283c30ace 0xe1404f8471027e 0x27e0478a9b071e) (w 0x1f9a05bca9b0776 0x1b6a0cec2b901ce 0x23c05b81a19106 0x243c0e4817a8367)) (q (w 0x22b4112802704d2 0xc2c166830283e7 0x11740e489eb0692 0x1940b0846d05d2) (w 0x18e453c886a8437 0x1b1c13587fb0436 0x14f423a838507c2 0x200c1c384348437)))))) (q (q (q (q (q (w 0x89409189870d3e 0x25c1f086c704d6 0x98e13f842307f6 0x18b41c483d30339) (w 0x1a7c350883d10da 0xdc413f8263130e 0x86c36f83fb0dba 0x13fc2b08884833b)) (q (w 0x6cc0ce86e90437 0x27c23a808f0db6 0x66205bc0b71536 0x87c11281ff0272) (w 0x202c3f3413984c2 0x2de07080b6833b 0x1b6a0d9c495092d 0xeec0d0426387be))) (q (q (w 0x27c04780e10343 0xf8436d42a59536 0x38431c868914f2 0x31c032806b0776) (w 0x27c23a80b7054a 0x1ae386808f1536 0x292a047c4eb053d 0x1374192409f877e)) (q (w 0xcfc3008a26854b 0xba650985b4859b 0xc0e035822d1535 0xa7a192c01d0711) (w 0xb24467432d83b6 0xdde10c82fe8693 0x59c03587491495 0x1a9422b406b8606)))) (q (q (q (w 0xe4c31788cd0cc2 0xf2e16c8407096e 0x11c409f81331109 0x115e0ff8198888f) (w 0x10d2223c22d088d 0x200c30683890416 0x4c443a420b907a 0xc2448e89f508c3)) (q (w 0x11b61ec83e912ca 0xb442bd88b30c61 0xb442c34497880e 0x10c4236865706b2) (w 0x10c624783710562 0x76c18484b509a5 0x4c409786810dfe 0x1a541a389370cee))) (q (q (w 0x2a121a3c0df0d32 0xb6c1c944b583b6 0x12d43408a1d10d2 0x1b2216dc21103ee) (w 0x208405686e90ffe 0x1ac12c86630d1a 0xb6c1a386e889db 0xe2448883d90572)) (q (w 0x188433b84ed07d2 0x1a4c34a89371016 0xdc433186990d1a 0xb6e035848f04b2) (w 0xefc16d851314e9 0x2a9c54d808b0aca 0x17cc49b813485b7 0x2a1c1ec8a3a826b))))) (q (q (q (q (w 0x39c24b81350c4e 0x9641b8827f01de 0x174433a434783ea 0x13b60568582892f) (w 0x4d44fa811909d1 0x7d413f815b01de 0x144c12c83710142 0x1a9c2f5891289df)) (q (w 0x84409a886f0d32 0x7d413f80ef01ce 0x59c277851304b2 0x29d209ac06b0852) (w 0xb6c09a84ef877e 0x4d60458a9b0aca 0xb6e23584750f1d 0x1834107842d0a55))) (q (q (w 0x24ba28bc86f1026 0x145c1ac82d10c06 0x10c415884dd08da 0xef40fa825906e2) (w 0x1ac3de80e701de 0x11b64d088d28863 0x58a28bc80d05f1 0x7140b24135826a)) (q (w 0x4d20b2c18302fe 0x21a209ac08b07be 0xf64434417f8962 0xf044c641c587d2) (w 0x12c450d453181fa 0x1fd426e83448af7 0xfec2c3c31105aa 0x181c14d45af8956)))) (q (w 0x175e54e88c68ba3 0x175a303c3bf0dcd 0x10a421845d781c2 0xd1c3e4443187be) (w 0xf04287878b09fe 0x1ef436d84710462 0x34782ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287759921558969930386237879795716),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(19,9187550532977523703905),(22,564557484216872355952596328596),(24,6936696433976766767237),(25,70126147164364328548991125),(26,584377824689863854081204355269),(27,162730472669191),(29,572010483016966175),(33,9076843046387410083975),(34,963883583378350217),(35,1040433780048076967),(38,8412530502476195242009),(41,1261054627659587589),(47,21761550277852453192908804),(48,21762140573662811898560516),(51,3578997151558109700116),(53,761166616981053492),(58,9408961004756541432034),(59,18858098736),(62,76471347307688872239112337),(63,2924887),(65,12080021529),(66,4543769842966944693432111093366920),(68,6443163720),(69,16912449623),(71,24763678768),(74,12081062043),(76,1823973793681547270),(77,1842018978516606982),(78,136894969708568),(79,1121520014353686580),(81,9445872502353392214173),(83,42041886243822744505137333702022602773),(84,1261037034399662085),(88,1657385143259996197),(91,564556275180318199595875868724),(93,3099287206958400061444),(94,636377653311096762276567613588),(96,1720444884831887391),(99,76473118411300978417803400),(100,815235655193903188),(103,454896551270359060),(120,1823980391690813444),(124,16913186940),(125,279256165802983460),(129,756690505815466024),(131,3136225748696426758169),(137,725163659088871452),(138,572010484359102495),(139,54500498002785597854691536202985971733),(140,224307217989731),(153,611612505554079163135789801636),(154,9482761453908653695061),(155,10773389486384832880644),(156,55617266207346879662104724),(157,9335097462319832473769),(162,810742502202318980),(163,828761849185280148),(164,1026915284316102788),(165,1026919682631049348),(168,262474420308376188456381071364),(173,69827377815605),(174,10847144907794660253702),(177,15033172055),(178,70126183868677649702387846),(180,421971238626510476397655052240007481835524),(185,2693440830086247030804),(186,562984041838952484),(188,55617081717386495296479377),(191,314470321581096005162198482988),(195,1769972931565568044),(199,32947139749155317058322478),(202,1616862093603823717),(204,102266259734690),(206,68623545472859236880443760802693005316),(208,9298280519967949103128),(209,1860055372158091323),(210,10957937993567776972841),(212,109413085282471),(213,76171514145718916993065096),(214,11363577184513824161817),(215,102266662445202),(217,37782953730596274151309358),(218,1481731012152557588),(221,108209781791927237704228900),(222,15384967400829514850329),(223,1612345298024652847),(225,21475344401),(226,37782842955549641307177004),(229,15034138720),(230,13614192578988086059081),(235,1860040527677202491),(236,175925014814737),(238,32038674262799146375233540),(239,1783483730783207455),(243,486428896494166033),(246,123159664394265),(249,344407132251449542494082802584599095574625),(256,126454038577239),(258,139654017630414),(261,1032478868728189097843257540661),(267,1333121018595975206),(268,3481929),(269,9408979025202364457129),(273,9445872501803636400285),(282,170428396429350),(283,13209264933140576059430),(284,1819512527802286124),(285,126035017979635242799349786),(287,107605761626495690282967060),(290,17047404670),(291,139654017376430),(292,1108009767241474203),(297,572013784035156041),(304,851279847053607069),(305,1008889887804006424),(306,1139514621251829917),(307,15033171993),(308,1139514621721690274),(312,623978001639660807331530440857),(324,1720444882952609823),(328,2080959),(329,4686036001307274756144),(330,32644723813294625893433412),(331,169878707732528),(334,109961364037704),(337,887298196832829572),(338,7220842384189919741930260411039780),(339,981902380739747986),(340,124804368744580),(343,13134644785966536564809),(347,2515281264670054758689977611624476),(349,6896266878942124277306173086023684),(354,1612358492500041798),(356,954875284611965060),(357,911213333151293993680575471624),(358,4685909891720139055172),(365,1121524411662123080),(367,33550864658584844682444804),(368,262474119257666047147497807878),(370,8523404684932469547160),(372,911154699474099272590018265092),(375,309522188201359284754597658668),(381,125354526933079),(385,6678482521299838738484),(388,1837526928123871308),(390,923326993851793540),(392,4686022490507923087433),(393,932334193106534532),(395,572025879065829446),(396,986377388634980484),(397,15939896475752556265520),(398,119860593524899),(402,12544168821172140580869),(406,21475344431),(410,202317387915335),(411,1477232909882040388),(412,262470492295739762521602695174),(413,101167217795220),(415,1860056470931497033),(417,1842030525603495980),(418,1544795152240623686),(419,2854834343871184935543893078962301625730244632),(420,623991905946996022877976330372),(421,123151745474585),(422,1076477972109123718),(423,4686022494357153366064),(436,202317522083857),(442,5192928283521914412884799887425742),(443,1914073826997092360),(445,17046683735),(448,841869352861222924863956205588),(449,139654017433774),(453,5213205735924504865738419768565929),(475,5637734424),(478,6443040792),(482,111225750674510507476910108),(483,1010274529158593929368744550462),(485,4685936913318104653886),(487,954848891298914388),(493,1333091880732368901),(501,1387137825308483604),(503,37480611550192178326765596),(518,981897982156013608),(519,311992929939422362203222278174),(530,756685010740740136),(535,572017632325533727),(536,554648219327892536756504535064),(539,70126220762169095992148113),(544,1130533264211607716),(547,77380439965325850861543593),(551,10920801280799883444249),(554,619044376919506660841263349906),(555,815249950523097250),(558,1071984270166769830),(560,30528513261094473681764357),(566,38387896273771052065603622),(569,69218419646861845674139796),(573,11363649245956354228265),(578,12544240880419607224340),(579,218257957265417),(580,14093884496543895789647),(581,3099363781346674778118),(587,3023157),(588,6653437517734143567478510691319833),(589,13429788191944442740780),(594,1603411766250340388),(595,9298203974172413362340),(602,202318663221295),(606,13503584176538181550126),(610,131407076245678),(611,421971238626579803760270259144082759663620),(612,222652312633348),(614,14610321265866765189166),(628,1945622115810689074),(629,3023169),(630,76775977037456851046146069),(631,1144051209650290775),(633,11363649242107861958661),(642,77078356093389130800758808),(650,126034243319974085320417305),(651,1544778657552711748),(658,8560320698774472663204),(662,2548009),(663,109960827248721),(664,616549756387541806818580299792),(672,59485103001838241747684602689913765892),(677,1720444884832018526),(678,9482775003198496850098),(679,114861087508179586625536036),(682,210015244632123),(685,1153061708313116862),(686,15435874391),(694,213856219611140),(695,3137893),(696,216055242866692),(697,13422362649),(698,27917778992),(699,25703202876),(700,1769972933713313868),(701,314470321433440985027765649412),(702,224851335888900),(703,4685968442363652587568),(704,1720444882952634419),(705,1144051209650290712),(706,810733705034899477),(707,38387453520383136903086153),(708,176478864670768),(709,12101424440460393652249),(713,9408979023553500029150),(714,14647097629632178044934),(717,3449113),(719,3514649),(720,3547417),(721,3318043),(722,262460819450183666109136388100),(723,3416349),(724,1148557009912447198),(725,3547423),(726,3481897),(727,4685936918815998361673),(730,30829305680793252013326340),(731,3350823),(734,3449129),(735,1616862093402497118),(737,3547433),(738,1711436585125773371),(739,1783483730447679532),(740,1819512527466643500),(741,4685936918815998263337),(743,1121523316177813670),(744,279256163923689480),(747,1843287),(748,107606942186582415551791124),(750,1771072098453726330888),(753,3547447),(754,1824016129241759820),(755,1026900988382969956),(761,3547457),(762,9298185943824139460677),(763,68623971410887647106870234372484087852),(764,3252549),(766,3252551),(770,3023177),(771,1135044010395533336),(772,2941257),(774,1878068121400131634),(775,3318109),(776,1783483732595425356),(777,900800198816596040),(778,954843394345042004),(779,1143994578694602878),(780,963850593599782998),(786,3514709),(788,1612345298024783945),(790,3449175),(792,1540282755446382662),(794,14093884489945752133694),(795,25636626539),(797,1148539965468762310),(803,3514721),(804,810728206269186100),(806,13134568224770857803817),(808,732916119748294631379444244516),(809,1153060609606844620),(810,3481957),(813,3383655),(815,3449191),(816,3481959),(819,37480722248671019093557292),(821,15385039458423552778281),(827,3481969),(828,9334881263145278742681),(831,1860053722890649650),(832,6247244619348885847475056300572676),(833,6247244619348885847475057709973510),(834,136354073264332),(835,68726255165481),(836,8449437547607555735699),(837,9371972920119111884869),(839,1445681871416770596),(840,2031641),(845,210015244501051),(846,170432557203494),(852,13134536697924198768681),(854,1477234008990973960),(856,22884630576),(857,1950085029682249736),(859,3136315825087624642580),(862,14362001433),(865,1580821749363753036),(866,136899466002462),(869,32039744214490568699559940),(873,15384967400829514850324),(881,202317387923497),(887,9445881522749001547966),(899,75566682310035130728202418),(902,12080308276),(903,80273342496798),(911,262472608100405039658971807788),(916,9445881522749001416894),(917,202326179414064),(918,26642423812),(920,53332622688273),(926,1720444883154198590),(929,1753113),(932,101715093651496),(933,1837526928593731665),(941,175926021685293),(945,139104060145843),(950,8412526029114077519893),(952,262474118076930293647676858374),(955,11274690590),(956,1657385142790520909),(957,1612349146651205673),(958,13577943186407525318704),(959,1950093276489261064),(960,12101455965657785245703),(961,136349240836228),(962,24696938544),(969,1819524075560099884),(978,762603102947862041927906131974),(986,208915598770235),(993,1612356293946564646),(999,26642931716),(1004,2150185509078721687464053985058853),(1009,1130533264413204676),(1011,56826647010268108508422473142704947204),(1013,9408979023552627589310),(1017,21475328031),(1018,12618036868861838114889),(1019,12618036870511105556559),(1020,3579091732646768836616),(1021,6936804533563372576901),(1022,38387453493361538199175216),(1024,2211045120615058287334496791576582),(1025,3416421),(1026,3023205),(1027,756674562896945192),(1028,11363577188362718978073),(1029,3383639),(1030,2810185),(1031,3383607),(1032,12618144956902162473030),(1033,3416445),(1034,108211478892378172974243878),(1035,99135643833552435346219033),(1036,1071984270166614182),(1037,1720444884832018494),(1038,140204713124076),(1039,9335119980315284979874),(1040,3383679),(1041,3137917),(1042,1612349146651205702),(1043,136899466100808),(1044,1121479876542005272),(1045,32644723813277031559643172),(1046,4058770141607283261478),(1047,140754603188412),(1048,572024229395562527),(1049,210562987049040),(1050,1148557009912430780),(1051,1603350193733673028),(1052,954832946501247060),(1053,226506777952304),(1054,3416405),(1055,20871249951),(1056,176478126587984),(1057,3579091732649252192304),(1058,32644723813297375276466196),(1059,1153060609606459549),(1060,210015244730462),(1061,3137857),(1062,140204712927420),(1064,69822344200230),(1065,3023201),(1067,63476925073653995207123740383405998086),(1068,6896281737849483886245687123681286),(1069,1387155418031357977),(1070,1010265462214946821300141334608),(1071,136905774579798),(1072,3137905),(1073,3023207),(1074,13134536697925339783204),(1075,196270073970736),(1076,32039854985043497118449708),(1078,1878057676241018957),(1079,3416373),(1080,2793781),(1081,25692699239112873404039188),(1082,3136315825087020564500),(1083,13490135126),(1084,10268360776),(1086,30528992889958886600376340),(1087,10920927384338228887560),(1088,1148557009912398008),(1090,9445854497302006636713),(1091,1044936279962443912),(1092,140754468438125),(1093,49183586034506049984300433177456033796),(1094,1720444882952871998),(1095,1139532766213980314),(1096,1531270607113969684),(1097,1144034165945630846),(1099,2821383229730023719017274404599571383349125273),(1100,1035944471051493460),(1101,21475328041),(1102,14227767321),(1103,1022420481855627428),(1104,9187433413538822389784),(1105,170432825540646),(1106,69823015305254),(1107,279256165802983444),(1108,3726512548007385571366),(1109,279249567927812104),(1110,1022418282630906004),(1111,12101424440460393652241),(1112,572017632124321840),(1114,810731501514899477),(1115,175930383663135),(1116,193520556818449),(1117,92364815532057),(1118,3449161),(1119,3579091732649990455304),(1120,9445881522749001547998),(1121,3137847),(1122,4686022485557972975654),(1123,10201260056),(1124,436900846270488584),(1125,30528992813381748808515604),(1126,3514711),(1128,9335160511064878760114),(1130,25692699261640218597556232),(1131,14362542104),(1132,169328817643556),(1133,9408979025203304448222),(1134,136903493091352),(1135,12618144956902162448454),(1136,1261048029516038149),(1137,1400671166997872710),(1138,170432825565222),(1139,117661971939353),(1140,16912449561),(1141,2031679),(1142,21476868144),(1143,21475876912),(1144,5213205741062439599101694346436777),(1145,1261048031395127301),(1146,963880277930328145),(1147,13208364209366677250121),(1149,170428463489062),(1150,846777897163399315),(1151,9335178504563337969712),(1152,10920927384338698674214),(1153,24696938576),(1154,3137817),(1155,21475344425),(1156,1711437685778587708),(1157,3578997151558109806600),(1158,195720251220004),(1160,1387164214124453908),(1162,3514697),(1163,2695465),(1164,24181209932205710035435528),(1165,1720444882952634415),(1166,218254266122244),(1168,210563859578960),(1169,13209454080476299665487),(1170,1603340847884836932),(1171,210015244607582),(1172,51510160965145973545590935028532035588),(1173,140754468946029),(1174,945892588104301574292467490895),(1175,12101519022650443767878),(1176,311992929976338370548405485644),(1178,175930249535519),(1179,3547445),(1180,1044961022799282245),(1181,1044961022798503973),(1182,1144000075715584085),(1183,14094897809208564785231),(1184,9482747975546707083364),(1185,13209309965288424849455),(1186,195720251220036),(1187,17046683673),(1188,8560320698774472466596),(1189,1720444884026376251),(1190,981902380337037398),(1191,2531609),(1192,572024229194088508),(1193,29058646076),(1194,1860056472475123774),(1195,1720506457818873950),(1196,1477288984572379144),(1197,14942434715138039472204),(1198,14610393321811267543116),(1199,1720506457818644542),(1200,229255355867204),(1201,572010483889283103),(1203,1657393389127729200),(1204,74357498236003469619675302),(1205,74357498236005667501834374),(1206,463904849701183496),(1207,77380661420850670529659086),(1208,12987985061900918005828),(1209,170431214927919),(1211,1585320400517718047),(1212,1585320401457192977),(1213,21475876924),(1214,6936791021115223023769),(1215,1724945734069534770),(1216,175925887369255),(1217,38387195225429859696713790),(1218,233653603532848),(1219,1720444883556876350),(1220,1720444883556900895),(1223,1661888742552027174),(1224,1153058409375654072),(1225,1585320400987488287),(1226,1121526065091354820),(1227,1121527164602982497),(1228,1153058409308528824),(1229,32039855025576994484199428),(1230,1148557009912316094),(1232,1616862093402554430),(1233,1603340847884836900),(1234,9224493560170953719986),(1235,169328817643540),(1236,21475229727),(1237,1121523316177100897),(1238,25692699239116721896177684),(1239,8449455562006065258644),(1240,175930249560117),(1241,1387155418031472669),(1242,70126147096801536703266948),(1243,110628150043578852197384245),(1245,9187325324955051303060),(1246,175934679785520),(1247,139652338819167),(1248,2924865),(1249,210015244730478),(1250,130307430326444),(1252,196270208417872),(1253,4058770140507771895876),(1254,71637304344289428509073540),(1255,197370860421158),(1256,210015244632158),(1257,1878068121400131637),(1259,175930383761456),(1261,202317522141225),(1262,4685968444013859700798),(1263,21476401212),(1264,1333157302144147464),(1265,3911092592477651247110),(1266,107603843818215887296282692),(1267,38387195238940658578825278),(1268,224307687710798),(1269,139654017433777),(1270,72241877839982844467003528),(1271,140204713124028),(1272,38387305887874955239481388),(1273,71335183677961894102401192),(1274,1842018980395655174),(1275,981897982155882520),(1276,9445872513896787853474),(1277,136353736736792),(1280,5050929127632399317604550258770054),(1282,4649878254950370722153936976344067719521517574),(1283,1657385142522028080),(1284,3726512548007251353608),(1285,1837526928593690702),(1286,13134545706772720951337),(1287,9408884439712303276198),(1289,202315508604967),(1290,126041880375618785197236244),(1291,4686022490508124471376),(1292,1720444884026613847),(1293,30830486416546749686530052),(1295,1153060609606647981),(1296,136905774579814),(1297,14294892568),(1298,32039854985043494433767428),(1299,12101501009351378804804),(1300,1571814550109012044),(1301,307041169597786376019986972700),(1302,11363649242107862130708),(1303,8560118009301034123397),(1304,71939646596761015184359593),(1305,247617931981227831982626873365),(1306,103915929854108),(1307,8560329705974398263431),(1308,1918587497650908610564),(1309,262470492295739760873408970758),(1310,10920927384338698674184),(1311,76473302878739515617616004),(1312,1396172513494868009),(1313,1720444885033345086),(1314,92369177993256),(1315,1040457421158785193),(1317,98966247759924),(1318,1819512527668027438),(1319,8264952076524132671509),(1320,1245271),(1321,1603338098971279396),(1322,1842030525804879918),(1323,11275001896),(1324,79790912055641928905048068),(1325,2693503884329522348057),(1326,309517049676330112222100930606),(1327,107598198429891477224464425),(1330,10920801280799883427865),(1331,15237474527328594370598),(1332,274854729056008854737420501036),(1333,1441181021038223381),(1334,725163654659670032),(1335,9408979012004332454045),(1336,262470492037476331143924383775),(1337,139644487065687),(1338,139648178307159),(1339,9445872513896116764834),(1341,56494218272293882079912856748747276294),(1342,1387164214124494893),(1343,175925887344677),(1344,1008876141962584151),(1345,1720444884831682607),(1348,227057674961006),(1349,10201423959),(1351,194071184932912),(1352,8264843990133075779605),(1353,37480611550192178326708252),(1354,56494339979131811446129347815173931014),(1356,1153058409308160169),(1357,2031703),(1362,574473397570472579475550011524),(1363,15301640279),(1365,900805693891321928),(1367,13422485576),(1369,13208440770560342548553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752832,get4 s2752832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a30fc4710a1d 0x4d454d843107be 0x8c454c413580d6 0x175c0708134868f) (w 0x28bc0a541358116 0x175e2808a008863 0x188616e82d91449 0x289c49782d710b1)) (q (w 0x6d60da86ac8c73 0x864263801b05f9 0x188c12a824d0bc6 0x21d41c489ad0c4e) (w 0x1464188463d83ea 0x39c31e8a3b080a 0xdc416a83cb01de 0x16cc42b43cb84fe))) (q (q (w 0x17342b8880f1042 0x7d443a82130566 0x14643f3465784fe 0x21b4306862d09e6) (w 0x1a9c34f86a1126e 0x7d41fd8371130e 0x1362331c0e70846 0x941c4469386d6)) (q (w 0x21bc41e82130576 0x1a5e2c482988d2b 0x1a664fa835f0611 0x1a9c2da85f30659) (w 0x1bfe13f8849118a 0x1cfe2ed869f10ad 0x181617c860509a1 0x1834193831f0a7e)))) (q (q (q (w 0x27d451d81190612 0x7d41b880ef0722 0x1ac0508405080e 0xc9c18f86048a7f) (w 0x3bc4fa8a3b0612 0x28429f82d50956 0x14fe202840700d6 0x14fc1c482ad07dd)) (q (w 0x4d42938371107a 0x18f229fc405080e 0xe4451d82f90d32 0x14fc30180e701de) (w 0x1ac1b88407080a 0x1a8c33b8a128a7f 0x9fc47288570b6a 0x136a302c5710b66))) (q (q (w 0x86433b830114b2 0xc9c18f86050bbe 0x27d40fa8a050612 0x183605a856d0b1a) (w 0xd6416888e30c09 0x3bc0b383710c1a 0x1cfc03580b501ce 0x15c437f85b30a32)) (q (w 0x1ac0fa8167016a 0x9fc4c180e701de 0xadc1c442d186e2 0xade437883d1366) (w 0xf1a230c2b908c1 0x2334353881107ba 0x215a306c5e10bc6 0x20844088549088a))))) (q (q (q (q (w 0x15c447285b31016 0x189c30e81310bc6 0x9fc1b8838910ea 0xe2234cc0e701de) (w 0x1544cd46ff9526 0x86417c82fd06be 0xdc451d83890c46 0x12cc458473f81aa)) (q (w 0x1ffe4fa8a0a8fcf 0x12c431a88c30c09 0x59c1e98a0b0e96 0x18d62be827f00d6) (w 0x188425683450fed 0xdc41ee83d31416 0x8e613a8238868b 0x852310c285130d))) (q (q (w 0x21bc41e86d314f6 0x204615085eb0fef 0x127415f87e30a65 0x2a6c2b38162857f) (w 0x158453947e3826a 0x213e09a8a9b0fc6 0x172425981db085d 0x3ac12a824d0992)) (q (w 0x2a3c45c48558076 0x1c921b5c36b03d2 0x183430248579326 0x27d41b883650b5e) (w 0x1f8c42780ef01ce 0x1ac05a816704fe 0x2a6c11880970a62 0x9fc427873114da)))) (q (q (q (w 0x181607687e307c2 0x93400d85e3098d 0x26b40da862704aa 0x195c0fa83890d32) (w 0x213c07387e30b5e 0x59c03580ef0c0a 0xacc31a44c786e2 0xdc42d784c70c0b)) (q (w 0x39c077884f0fc6 0x198c34a869e898f 0x9fc0fa8371130e 0xf0426387108c1b) (w 0x131e46380ed1536 0x1a544cb869f12bd 0x289c50546578dba 0x188c00d82190afa))) (q (q (w 0xdc41c48875036a 0xdea331c0e701de 0x2a6c09a8561098e 0x20f419f8a94898f) (w 0xd9420f86410c7e 0x131a34cc37107a6 0xefc3df44c781c2 0xfba3f1c2311532)) (q (w 0xfbe30082f906be 0x16d448a867b0969 0x12444728ab305f2 0xc24407865b06be) (w 0xe4415889f507de 0x149c0b3853f01de 0x2d405980a1026a 0x101420383fb00d6)))))) (q (q (q (q (q (w 0x1ac05683fb077a 0x14fe2558586896b 0x12d403580ad05a1 0xb4603580ad077a) (w 0xb441b885af0ab9 0x2a6c26382311532 0x1ad408885308b0f 0x1bc43c784ab06d6)) (q (w 0x8c41e08a990b0e 0x2cc04b84c71536 0x231c16884b500d6 0x172168c06b015a) (w 0xc2417e82f906c2 0x15b42be86030b1a 0x28ec31e8461056e 0x3bc073839103ea))) (q (q (w 0x59c1b88407080a 0xb4409a852700d6 0x4662be8118856f 0xd8636f83c10f1d) (w 0x1b221b5c9930e35 0xdc415b853f0fc6 0x38407684c71536 0x3bc0738604856f)) (q (w 0xadc1fd85af0cc6 0xade03582d106e2 0x118431a44b58112 0xd8454c82310cae) (w 0x38407780e70c1a 0x9fc15b84b507f6 0x1ac1b882d103ea 0x279215bc4c71536)))) (q (q (q (w 0x82e401820b0a22 0x194c185830f06e9 0xd862c187c885a3 0x236a1bac7e3118d) (w 0x18c447b83f30952 0xac4105862b0cba 0xb5427f83710846 0xefc30f87bc8417)) (q (w 0x3b436484ff0462 0xdd41b083bd0416 0x8c454c871a86c3 0x106c1c282f10786) (w 0x143c11886c886eb 0x3b41ba42db85b6 0x2a6c26382b706c2 0xb6c1c7806b026a))) (q (q (w 0x131c15b80ed1442 0xadc1bd42db9536 0x8c430f871886eb 0x82c1e180ed09fe) (w 0x106c17882db06ea 0x1ac09a82b706c2 0xe141c784c71536 0xade1e08710826b)) (q (w 0xb6e2688853083d 0x3b409a82b70d91 0x9a09ac0e11536 0x48c1c0436192ae) (w 0xe0632d81ba86eb 0x4ac0d282130b9a 0x4a449441a583ea 0x4ac1588872896b))))) (q (q (q (q (w 0x178c0eb84b4898f 0x4a408c86270c3a 0x189c49b82110426 0x1234326411983ea) (w 0x29020ebc3870a76 0xc92298c5e304fe 0x5b42ea81690c4a 0xa1c25a821302d6)) (q (w 0x1a542ed85bb1482 0x5a60d2815503ea 0x22ba0d2c03f0af5 0x170c1c0428786ce) (w 0x4ac21986590c9e 0xd4439443258846 0x25aa1b3c51d0aae 0x19dc503434d869a))) (q (q (w 0x12d6272887c8703 0x5342e744c7898e 0x16b41c9816d059e 0x155e2e685d31016) (w 0x131a2bdc3910e7d 0x14ca263c12b0562 0xac44224583893a 0xf043a645878f9a)) (q (w 0xcd4170458d8d9e 0xcd61f0870085c3 0xd6c2dac4b310d1 0x12cc25882a48bab) (w 0xa2614485490a8e 0xa9621d8a3f087d 0x6ea038c071110d 0x4ac2ef85ad0cc2)))) (q (q (q (w 0x3bc07381688c0b 0x222411f416986e2 0xd1211fc86f1006 0x4ac43e82b90afa) (w 0x85215cc3710846 0x8cc4c84345929e 0x237a30ec3c10c1b 0xfc50d43c7878e)) (q (w 0x202c41083c68c4b 0x1184109857d0b9a 0x9fc07381f506e2 0x209c11943c787f6) (w 0x9fc3028a408c63 0x18c6318850e8c0b 0x18d611988810dd1 0x10f22c0c84b0b01))) (q (q (w 0x15020d3c9f3034e 0x150627281f903ee 0x1b4a2e5c2d50b95 0x18bc10c862b022e) (w 0x18f61e086e8822f 0x18941c946578f32 0xfcc48385e91016 0xd9c25f827311b6)) (q (w 0x140422183710cae 0xf043b646258666 0xf0452746638f1a 0x18143df46b58f16) (w 0x14c435389868c0b 0x1cfe12589a68e53 0x8fc01386730e55 0x1e643e481e508d2))))))) (q (q (q (q (q (q (w 0x14dc24684f10a3a 0x92c067472b8a76 0xbea395c72b0fc7 0x1cae395878d0782) (w 0xdc46f878505c1 0x8fc2dd862b0ce6 0xdc41ee83d303ca 0x209e246812b0886)) (q (w 0x209c3c584690c61 0x18c63f185010a76 0x168441e80530575 0xd82413c6a70d3e) (w 0x20421b0c4f10a22 0xd84422c5370496 0x1b7406f80d5104e 0x11a41e081e507f6))) (q (q (w 0x1cac318878d0f7a 0x7e415c436186e2 0x20ac32781570cfe 0x1fa40f284231346) (w 0x144428e87c90fbe 0xdc429d8537091a 0xb420fcc7e30256 0xe3c0fc87d50a3a)) (q (w 0x1e142a582e083f3 0x19cc34f803711be 0x79411f85bb0c56 0xdc41fd83dd07a6) (w 0x19cc26942b98256 0x1efc0f284ab047e 0x14dc24685110572 0xd3a11fc7e30a76)))) (q (q (q (w 0x14ec29b848d0a22 0x12ac21787188573 0xb463de87cb03ca 0x7e61b081f9047e) (w 0x115211fc41911b5 0xb86008811f0242 0xc3c11f84c104ca 0x195c28e85370ca6)) (q (w 0x14041c783850c4a 0x27d42e18036847f 0x75c5058659069f 0xfec15c847f0962) (w 0x275a0ebc1e50256 0x92c1c3866b0bd6 0x79411f86b503ae 0x28405a80ad0cc6))) (q (q (w 0x147419287de847f 0xae629d8537091a 0xe1c192c66b0ae9 0x8fc15c81e50496) (w 0x17a15ccaa703f2 0x190401b81711172 0x75c125866b0b76 0x2b405080b507f6)) (q (w 0xe1c30281e50256 0x7e411f82b905a2 0x75e1f086f880bf 0x2cc2c283c10de1) (w 0x2aba02fc05f03f2 0x1bba02fc05f0776 0xff438541f9898a 0x17e02f8a56847f))))) (q (q (q (q (w 0x23404381c703dd 0x71e2b0837a810f 0x7be493856f1219 0x4ac1ee80ef078d) (w 0x9542fb85e88573 0xfec01d88b7050a 0xfec0f782b8850b 0x293215ccaa70256)) (q (w 0xdc14c814f0992 0x16b42f588e501ce 0x17342e9886f101e 0x7d4230827f0426) (w 0x1f040f2812b06e2 0x159c0e382b90f7a 0x14b447d403780be 0xae613d814f042e))) (q (q (w 0x22a443785eb1301 0x3bc2648a4d041e 0xae40fa812b03ca 0xd8605080b505a3) (w 0x149c4a083c78fd2 0x12cc0bf43fd8ac2 0x4ac0f782d082ff 0x7be05a80a107f6)) (q (w 0x7bc2b387c105a1 0xff455380a1016a 0xde52b805f006e 0x66419981b710d1) (w 0x148424f889300bf 0x93429b853b0a3e 0x1fa4408824b04aa 0x2112168c4290e8e)))) (q (q (q (w 0x37c06a82d10a3a 0xafc168c42906e2 0x127416843fd88de 0xff43cc851d0a66) (w 0x207a168c3d307ba 0x79416843fd8a42 0x21bc07587a485a3 0xa840db86c90bd6)) (q (w 0x14dc363824b04ca 0xf0437086cd07c2 0xb440f2863d0a3a 0x22601b8089155e) (w 0xdc406f80d51021 0x2260e3808885a3 0x1c4423783c10c69 0x22401b80ad01da))) (q (q (w 0x22445d858c8113 0x151c25889f08113 0x144441389270a86 0xb4412582550a6e) (w 0xf7406f80d503ca 0x11561fd837107a6 0x12a425589970dbd 0x1b840b486de88c3)) (q (w 0x11a6125853682d3 0x115430e83c102d1 0x10320b4c46f0852 0x147c290849f00be) (w 0x95412685370a76 0x17e39387590496 0xa6c20f82790e3d 0x76c0f085eb0c82)))))) (q (q (q (q (q (w 0xafc02f82d10fee 0xf4c1ee80df01aa 0x1d641fd842906e2 0x17c1e086ce80bf) (w 0x11a202fc46f02d2 0x1a7c14c88490a22 0x3bc07386950bd6 0xfec1b881f504fe)) (q (w 0x10a402f874d03ca 0x17c1dd834a80bf 0x17c1de80db0e22 0x1a9a02fc0370112) (w 0x118436f85490a62 0x2b430e827f0782 0x23920b4c46f07f6 0x12cc0a785491186))) (q (q (w 0x3bc15fc4c9149a 0xfec05080b504fe 0xec38842d18f22 0x295c0b482d10697) (w 0xdc02f80ad077a 0x10bc364405f8112 0x12c41a18a0a82d3 0x152412a824d029e)) (q (w 0x1a7c14c88e5124e 0x39c34a85eb0bb6 0x7940fa827f01de 0x295c1fd842906e2) (w 0xaac00b82a485a3 0x46421383890576 0x3bc39480e70f7e 0x1d4c214837104fe)))) (q (q (q (w 0x4663c5846f0f82 0x276c26983210ccd 0xb4454081188577 0x2d415f41198ace) (w 0x249a15fc3fb0142 0xafc241848112fe 0xfec1b8820901de 0x15244c381a48413)) (q (w 0x17a4405882111be 0x2d41b882090532 0x9fc0f283fb0142 0x159c0b1811914ae) (w 0xde01b808900be 0x1d9407083c10da1 0x1cfc29b4037806e 0x136a02fc67d126e))) (q (q (w 0x1f5428e805f1256 0xd940f28371098e 0xa94001834c80bf 0x19cc41e83890556) (w 0x109c4cb84a913b6 0xe3c280805f08c6 0x17e1b282f106e2 0x202c32387f506d5)) (q (w 0x2261b886710cf6 0x18cc333893707d5 0x1fd425683dd07a6 0x4661b884c70a4e) (w 0x1bbc12582731085 0x46451087df106a 0x136c26c848d0952 0xd940f2805f0112))))) (q (q (q (q (w 0x2261e387d480bf 0x1e0451387850ffd 0x92c33586030ce6 0x6960f282b1105e) (w 0x1bba104c9930e31 0x12342548835137a 0x17cc33b84db09b2 0x694104864b0c8a)) (q (w 0x14040f283650112 0x282c24189d2834b 0x289c17c89f51466 0x19d445e83870f02) (w 0x265c25489db0ce6 0xd941b881a50852 0x1fd41c38516834b 0x8261b2837105aa))) (q (q (w 0x17e02f81a50aba 0x12a4139808f13b5 0x29cc27f88db133a 0x17c0f2836507e6) (w 0x6964c9870a80bf 0xd941b882b10c71 0x190c45e8641107a 0xb461328536857f)) (q (w 0xafc3aa89970982 0x14743938759034a 0x6961b283e10dda 0x78425681f710d1) (w 0x136c2688211036e 0x19dc246824b04ca 0x18bc2998537126e 0x8241ee83d30c66)))) (q (q (q (w 0xdc40d287570fea 0x1bb428e87270eb2 0x1d8411f836507c2 0x24e40de405f80be) (w 0x3d42ee85990246 0x69602d81e504ae 0x1f5423183bf0c19 0x1f242768371098e)) (q (w 0x131c553423f80be 0xb244da42bf86e2 0x118c08f8007134a 0x130428e858305a2) (w 0xb46231842700ea 0xe4c24682f309a9 0xaac4058677132a 0x26cc4d685cd0ba6))) (q (q (w 0xdc437b825703ea 0xc8649d85dc85e7 0xdae37580db0d8d 0x1414208858313ed) (w 0xbcc1df836b034a 0x1d425484bf05a2 0xe1415f8463084e 0xafe28e81e505e2)) (q (w 0x58c179c3bf118d 0x1bda1e3c0ad077b 0xafa208c585077e 0xafe11f805f078e) (w 0x131a22ac73713f1 0x14741b88455078e 0x115639a89f8878f 0xefc28281a506d5)))))))) (q (q (q (q (q (q (q (w 0x13044ce851d08aa 0xb44213850111b6 0x696231838505e2 0xb440d280b30821) (w 0x236c4ce84c1078e 0x140411f82bf07e6 0x69602f82f1070a 0x99429b83fd0a75)) (q (w 0x1a0c1268150847f 0x79406f844f01aa 0x18cc49b83eb0b86 0x18ac41e83890566) (w 0xafe1b882d50726 0xb4602f84ef0f91 0x1a0c028815702dd 0x8fc29b81b70496))) (q (q (w 0x18cc2e1893707d6 0x26740e889f882af 0xdae1c983f311b6 0x1f043df82d502ae) (w 0x13fc28e87bd0e6a 0xbea1e3c371098e 0x36c38443fd877e 0xafc38d44118d9a)) (q (w 0xe4a15fc0db0e3a 0x1b8436f82d502ae 0x104453781b7057e 0x55e28e81e506e2) (w 0x74418a82e114dd 0xfcc46d899d12de 0xf1c1fe83bf02ae 0x14741c7838503ca)))) (q (q (q (w 0x55e1b884c709fe 0xfac4d982b30a81 0x18bc49b86d30cc2 0xdac12b86330c56) (w 0x1f0437b87bf05aa 0x13fc28e83710e6a 0x7e61b381f88567 0x290215fc73913f1)) (q (w 0xb541c986330bc6 0xdc40fc8273057e 0x213215fc4ff0a3a 0xafe15982bf146a) (w 0x287c137c23d04dd 0x25bc185851d109a 0xacc15f83f3133a 0x22d20abc51d02ae))) (q (q (w 0x55c0b183bf01da 0xace07686ea82af 0x17c0d2815705a1 0x22ec1df86ce82af) (w 0x17e0ab805f0ea6 0x1c620abc48d0dc5 0x7941ee83d3050a 0x6961b884c70f9a)) (q (w 0xd940f2827f0afd 0xafe1fd89970952 0xa1438d41a5834a 0x16bc1ee83d30fae) (w 0x6960d2837103ca 0x24dc33b83eb0575 0xa160f286270c46 0xaee3df8a810a7d))))) (q (q (q (q (w 0xb4602f81a502c5 0xb861b884c705f5 0xc152c2c90549 0xc56231860c85f7) (w 0xb8616883bf05c2 0x170c2e7814d089d 0xe2446a8627059e 0xa1437f436780b6)) (q (w 0x1c6a1b5c407080a 0xf1e06d83710a7e 0x12043c281cd0fad 0x37c2bd41cd88fe) (w 0x7341e38407080a 0xdac29f43c783ca 0x7341e386df0956 0xdc4263852703ca))) (q (q (w 0xdae1df841b020a 0xf1e37d81f51365 0xf1c12b827f052d 0x7940e683cb0df6) (w 0x131c16882e106d6 0x237a168c05f06e2 0x27d416b8781101a 0xf741e982cd0612)) (q (w 0xdc40f787cd070e 0xdae3e0836085c3 0x58a1e3c2e10f7a 0x17c16883c7057e) (w 0xb5c08b88de857f 0x17940db89f5149a 0xf4c11f82cd0612 0x1ce437d838707ba)))) (q (q (q (w 0x2cc1b882e10b5e 0xafc15d81e5039a 0x45e168805f06e2 0x1db211fc4091169) (w 0xc5405686e106c2 0xafe08b83bf05a2 0xdc436f823f0a7d 0x45c15f83bf015a)) (q (w 0x17e52b805f05a2 0x276c33d864710ad 0x159c3e489970952 0x46426d41178ac2) (w 0x1fd43178677140e 0x26fc1b281e506e2 0x131c3ea81170fbe 0x1f241b28371071e))) (q (q (w 0xce208bc5610ace 0xf741e98781144e 0x19d445e8119870e 0x2264cb8088847f) (w 0x2243ef89bf0411 0x45c11f8a070952 0xe3c3e487e903ca 0xd9a044c5610ace)) (q (w 0x118c0f2805b0642 0x131c2b387bd084e 0xcfc50c86fe822f 0x19cc338883d1042) (w 0x1acc313420986e2 0x48c04683890096 0x69c08880790556 0x1aec4ca843d13e6)))))) (q (q (q (q (q (w 0x134c1b48355091a 0xdc4082820913b6 0x118c3e081e50a4e 0x28644344209884e) (w 0x208419f83eb055a 0x9e414189370da6 0x15fc33e86730ce2 0x852156c1e509b2)) (q (w 0xbdc21f81230aae 0xafe21384630556 0x1b4c142869f1431 0xab41ac82bf0712) (w 0xab61b884c70a4e 0x48c26984970429 0xaac4ca843f091a 0x101c20282850712))) (q (q (w 0x82437b8257055a 0x118c3e081e50a4e 0x131c0d287bd084e 0xdd40b5420986e2) (w 0x18cc31585c3107a 0xa145408392850b 0x116422d82cf029a 0x45c36d82090952)) (q (w 0x7942808463084e 0x159c04481a50f7a 0x69415d8371098e 0x45e044856706e2) (w 0xc243058125069d 0xf4c08c84b10cce 0x8fc4ed84db07ba 0x7bc1b281e50a4e)))) (q (q (q (w 0x249c43087848233 0x4660f283fb0232 0x1c5a0d2c8050dc5 0x4641b540c18182) (w 0x12c441d41ef8ace 0x27ca104c359067e 0xd7c24686670336 0x66e0f289db09a6)) (q (w 0x66c338882113a1 0x66e0f282090a4e 0xfbc0b780511475 0xe4c319880b0b86) (w 0x116422d82cf029a 0x149c1b8819b0952 0x82408c80a10166 0x173a0cdc42703ca))) (q (q (w 0x276c16782f513c2 0x170c31686770726 0x286435386a10d46 0x1a94060423f83ca) (w 0x11641678393119a 0x66c28c823f0952 0x1efc2808463084e 0x1ef43e083710a7e)) (q (w 0x4640f78a810232 0x17c2b38089022e 0x3060ed8a4c8113 0x1c2c07280eb0d31) (w 0x15843b083fb0eb2 0x22402f85670ea6 0x28442a870a81cb 0x1d843a980e5016a))))) (q (q (q (q (w 0x159c2b080890eb2 0xde01b870d00be 0xf6c02fc9170d59 0x170c1ed40898032) (w 0xc044f1860b1472 0xdc54d40e58562 0x45e2568a6881d7 0x83a08cc8410541)) (q (w 0x30c018419b824a 0x30e2c088a68063 0x7d413f82970421 0x84620a863a83df) (w 0x4e211fc50912d1 0x100c45c41398676 0x6ce23e81b2850b 0x45a0c7c47d031d))) (q (q (w 0x11f4400411788fe 0x6ee09581ba8557 0xf120f9c22d03e5 0x9ac47e42ad8f0a) (w 0x10e40d889c48577 0x13d429c84fb071a 0x9ac0668225043e 0x28e0518222857f)) (q (w 0x27ba0f9c46b03e5 0xf04557422384d6 0xf8437542cd94a2 0x3b4417826b05a3) (w 0x3841de82d78ac2 0x231a170c03706f6 0x15f217ac0e10782 0xac40da8a0b00ae)))) (q (q (q (w 0x15fc23086dd036b 0x79410480ef01ce 0x1b8436d83fb06ca 0x14d217bc27f06e2) (w 0xa428581490362 0x29b425480fd004e 0x9fc1fd87310ffa 0x189c2e186508053)) (q (w 0xa43de8113090a 0x48c27a84f903ca 0x9ac06286791376 0x8bc0768371020a) (w 0x6d2014c0e105ee 0x39c23f81d706e2 0x9fc1fd87fd01de 0x1212089c1e50412))) (q (q (w 0x79408987bd0d62 0xa613f83710052 0x1c5c1fd89ab0ff9 0x9fc014811383ca) (w 0x172c38d402981da 0x28ec35b41b581da 0x3bc4c1840501ce 0x8240e681b50f7e)) (q (w 0x9fc1b8802903ca 0xbde07082f28053 0xb841668a570052 0x1e4409a4029806e) (w 0xb863b7806a859b 0xc56014823114a1 0xdea166c4750599 0x4d218ac3151102))))))) (q (q (q (q (q (q (w 0x3b415b83218dc2 0x1aa15bc02901c2 0x1fa409a406b8f22 0x11f424085868673) (w 0x251409a433f826a 0xac424286230caa 0x1f3409a434f86e2 0xa41a782b686ab)) (q (w 0xc54238835486c3 0xf0a18ac02906c2 0x11c419f43618ace 0x1a7c493433f86e2) (w 0x1dbc3e089d307f6 0xdc409a84830902 0xc8218ac029062a 0xa40708315077e))) (q (q (w 0x2f407b8360862b 0x8b4063813f088e 0x2f41a78354817b 0xcfc1c2838f05e2) (w 0xa601482b7062a 0x3de32d85ad0375 0xa6a014c0291535 0x146443440c38186)) (q (w 0x85c0788a4c8377 0x6c429c40f18572 0x26ec00b84f50292 0x41413586791472) (w 0x8bc10380f3012e 0x15c51c401781de 0x7941b283e101ca 0x15fc104847f03ae)))) (q (q (q (w 0x3cc00b836503ca 0xfec13f80ef040e 0x6d200bca57155e 0x9fc07687110226) (w 0x58c1bd801714ae 0xa452882f5006e 0xb5c07540179536 0x17c0b84017802e)) (q (w 0x58c00b8a9a806f 0x118c25f8074802f 0xbdc00b405f884e 0x1f0c40d40179536) (w 0x3ae190801681cb 0xa407580ad05c1 0x44e1e080eb802e 0x52616688810f31))) (q (q (w 0x4d43eb820b0f99 0x2a6419c84ff0c3e 0x3ac0e382310292 0x1aaa089c113002e) (w 0x1cc453680fd00da 0x1c5c13f823107f6 0x25c00b80ed0166 0xb8407581130052)) (q (w 0x3ae07583bf002e 0x31c16080650545 0x2da032c4730d12 0xcec10380651516) (w 0xb340148097045a 0x19614e801701d6 0xe3c03282f10785 0xf040354065870a))))) (q (q (q (q (w 0x1940758017040e 0x140444b81f280d7 0xf8405b87d70dfa 0xa404b833b040e) (w 0xe141c782f1017a 0x3ac032806b045a 0x9fc1b889e7002e 0x3ac10d806b0672)) (q (w 0x1f041814065802e 0x5c075820700ca 0xb54158829480cb 0x1f043eb87cd06ca) (w 0x11c409a847d0902 0x5c035806508d6 0x29c1df882880cb 0x8b41dd841b0052))) (q (q (w 0xa600b806501d6 0x23dc15889610cb9 0x4d423f87d70f9a 0xeec2238a990052) (w 0x8b41c280650ace 0xd0a00bc01701d6 0x2a6a014c1e103b6 0x31409c4017802e)) (q (w 0x1e4c3f385c880cb 0x1ae060824d04aa 0x21a2053c86f1429 0xb3c4ac40b783aa) (w 0xa6c060829e817b 0x1672063c7930183 0x7843c940eb86ee 0x93c12d85c881fb)))) (q (q (q (w 0xa6c07e82a08227 0x3f40c28a4c81fb 0x29fc10a40c7818e 0x7840f740fd84aa) (w 0x29ac0b8414984aa 0x3c00982a2830b 0x6c616382c3063a 0x612092c1250d95)) (q (w 0x10620c2c5f30b86 0x2e20dac30b061e 0x22205cc56d0b22 0x53c47d40238046) (w 0x79408c40898516 0x7a4357411986ca 0x14426441c783ca 0x75e12b897a83ab))) (q (q (w 0x11ea0f7c0ed0e25 0x7d423d41f3852e 0x82e1bc84fc8413 0x3d2075c0eb01e9) (w 0x6d43294217868a 0x4b415a8434836b 0xc4426f853e825b 0xa6c0f08238849f)) (q (w 0x28a41f8425b8542 0x12b416c8824852f 0x202c496841e853b 0x9540c342b79042) (w 0x44c13d832c830f 0xb0e2f282c184b6 0x46c08e81790029 0x560088007001a)))))) (q (q (q (q (q (w 0xaf2089c11304b5 0x5e617f82f9003a 0x1742c780e70ae1 0x3bc17c82ff003a) (w 0xf9416142bd85aa 0xb361b28902858f 0xdbc19583290875 0xb863e785c685af)) (q (w 0xbd607683b30d91 0x26604c88e10991 0x1ab20d2c1a51345 0x16b41b281e50596) (w 0x2942165c6770432 0xc0e54d82ff8772 0xa220b8c05702e1 0x95c1a54289911a))) (q (q (w 0x232c273887c8623 0x1f9218ac12b0562 0x251218ec56107be 0xf843d143218562) (w 0xcae0a785a48653 0xa2e145815908d9 0x6a622d81a908b1 0xcb63b380170ed1)) (q (w 0x60219cc8031249 0x2492039ca2f00e6 0x5c397433b8562 0x141c2c9433f8e66) (w 0xffc2588548868b 0x141c20987ea8697 0x14e428e856a869f 0x1fc3fa43558a76)))) (q (q (q (w 0x66a03fc3710676 0xf54184419b84be 0xd0c334849a84bf 0xd9e1b1877886c3) (w 0xea1a3c561068d 0x118c21f436984ae 0xdbe01d871286d7 0x281a14cc2590531)) (q (w 0x1343a84375931e 0xc54271848486ef 0xec41d2833e86f3 0x47c0c58270867f) (w 0x3920cbc1970236 0x177c2f186610d4e 0xe360aa8a4104e3 0x5ec0b2806d03e1))) (q (q (w 0x47408d800d0316 0x9f438441658322 0x74c0f4801483e3 0x1cdc23184a6802b) (w 0x46c0c585270d0e 0x5c064418b8242 0x47c1178221032e 0xeb4399811b001a)) (q (w 0x1cd412986128193 0x8c40b2833f08ea 0x1d141d687330886 0x1d04064864902b6) (w 0x46e0088007001a 0x9fc08d838d0849 0x3406486490956 0x46e3a08011000e))))) (q (q (q (q (w 0x16a408fc3f31029 0x113425482990e8a 0x17a41e0861305aa 0x17844078661119a) (w 0xeb43998a410bbe 0x324324811b0c2e 0x440f281550e82 0x7e20adc00d000e)) (q (w 0xb820cbc4ff0ac2 0x17340b5819b0252 0x5540fa873b0b72 0x156a0cdc27504f6) (w 0x196c22684a9023e 0x67208fc2d51016 0x242c1fa805707c6 0x159427187350fea))) (q (q (w 0x196c08f80e70896 0x184c16a819b1016 0x9cc0cb87450782 0x6440aa81e502b6) (w 0xeb439984430e76 0x324324811b0c2e 0x1c00886cd0e82 0x1714177411b801a)) (q (w 0xd644b98a7d0a56 0x203c437881306be 0x123c2f485eb0d2e 0x7d439d82590532) (w 0x5c1dc8614823f 0x7c408f815b8e8a 0x11d423886130bce 0x1c9c118801502ca)))) (q (q (q (w 0x19241d687330236 0x4436684430192 0x563a08007001a 0x175c118846b00e1) (w 0x1c6090811d001a 0x1c4212818b02b5 0x32432480150e72 0x1b343a083ad0e66)) (q (w 0x1e00680070022 0x5e2006c0ed0e1d 0x102a008c48f099e 0x104c1a240158d86) (w 0x32616982f880e3 0x7d405080b50001 0x46e05085948003 0xde2047c08f140d))) (q (q (w 0x12ac217411d815a 0x173407b85d2823f 0x48606c870881ef 0x4ac08e887110b5) (w 0x56e06c870e823b 0x1e0a090c121000d 0xc340ad89f7075a 0x56e09083190626)) (q (w 0x117c22c81cf0705 0x56c006894c82cb 0x48418c830d0626 0x5e624580f4801b) (w 0x18620c5c5230415 0x2242031c06300d2 0x20f443789b30166 0x108c0df894280d3))))))))) (q (q (q (q (q (q (q (q (w 0x65e0f28a068323 0x66e0aa84231055 0x5aa0cec12311b1 0x794047416b83ca) (w 0x1ba20f8c27d037f 0x109c1b5420b928e 0x7d405288a68443 0xb860fa88a68533)) (q (w 0x26843bd42ef84fe 0x19942f181550d3a 0xbfc196430d8ef6 0x1b42189c775071e) (w 0x1da4041c3ad0106 0x197c11b43138626 0xe943b442378bc6 0x1a9c11b86a08633))) (q (q (w 0x13c48e42378a8a 0x5e42c5432d80aa 0x26a0bcc05b01be 0x73c22f433f81ba) (w 0x1424173842708ca 0xb8a102c2050706 0xb9e17c83010072 0xd162138467146d)) (q (w 0x297219cc3390ce5 0x24d414f82a10502 0x27e40e888c086d7 0x25da1bcc51d0ab2) (w 0xe642af438d86ae 0xce42694393872e 0x119c09d43398956 0xcbc164413b884e)))) (q (q (q (w 0xfec15b402f805e 0x34406b891c856f 0xe6627188ca8593 0x3a1d9c37d11a1) (w 0x320c5c4bf0316 0x1b621dec0bf0196 0x1d421e2c6d7002e 0x10ea1e3c74f002e)) (q (w 0x273411043cb8362 0x118c21381b10796 0xcc419789948363 0xcc615a82f8865f) (w 0xd82018c1110061 0xc7c515436188fa 0xa2648682888797 0x321f7ca830b91))) (q (q (w 0x4fc55240098012 0x27721fac427148e 0x3d2146c403051a 0xc24243833f867e) (w 0xff61ee83d30c22 0x15402780d30af9 0x9fc11b4405867e 0x9fc2bb89c28813)) (q (w 0xd861b084d08817 0x1c6a208c32d0b8d 0x181a209c6df01b2 0xc3206dc72301b6) (w 0xe943dc430d8956 0x200c2ec40db81b6 0x12d44394419907a 0x10d615c8a4c884b))))) (q (q (q (q (w 0x10e63ee82530f2d 0x22c3dc83ad0fd9 0x1cf41a582c68877 0x208414442c79042) (w 0xa14320863f1006 0xa264e0889a850b 0x123c1af8867055d 0x173c05e8220855f)) (q (w 0x5bc532814d0246 0x2f602d88bd0b7a 0xada04fc09f0631 0xade2f485f10c8e) (w 0x27c3b583df0625 0x19d204fc3b90ece 0x265c25489db017a 0x1da205ec1e506ca))) (q (q (w 0x20e04f80831496 0xcb407a80d70135 0x26e06883090c22 0x26a04fc357083d) (w 0x26e1e983dd071a 0x3c2041c0830ee5 0x29c2de83db0122 0xa7c0f285eb0bda)) (q (w 0x9fc0f281f503e6 0x1cf40c740918f66 0x22c42f484b11042 0x244248895b053e) (w 0xae40f9824d149a 0x9fc0f287b303ea 0x63c4df869a8123 0x203c29e88a3029e)))) (q (q (q (w 0x17a4410834b0e7a 0x29e13f81e5053e 0x29c27081fb07dd 0x1ecc39e834b0bca) (w 0x17a441084930922 0x29e13f81e5053e 0xcac26480511155 0x17241dd8789025a)) (q (w 0x7f40fd8a830f6e 0x124c3d984e109ca 0x17ac40185e91042 0x3c613f81e5053e) (w 0xf24274842b05f1 0xd04265886905c6 0x17cc24885470a8a 0x17b445e85e91042))) (q (q (w 0x124c3d985c70bfa 0x4b42888532825b 0xeec3c48567091a 0x4b624787b90f6e) (w 0x38c15581711239 0x12443d98611002a 0x8ec125853a802b 0x1a6c2588015079a)) (q (w 0x1e24096851b0aaa 0x54c0a785670776 0xc3420d80f11146 0x17ac24787b9091a) (w 0x16f42f48821101e 0x79414f85ed0f6e 0x29c3d6401584fe 0xf843d44015802a)))))) (q (q (q (q (q (w 0x38c07480b8814f 0x7d40ba88a70042 0x9f4170402184fa 0x7d407b8a2c81e3) (w 0x4b621d86e681ef 0x27ca0a7c3df079d 0x20220a9c3830312 0x36c3e34171849a)) (q (w 0x7f60af8a0e82eb 0xaec13587fb02b5 0x256c063415b845a 0x1e4c26f8a828477) (w 0x6f44888485149a 0x17ac410886f107a 0xf7411d895b0bd2 0xdcc26441bd8562))) (q (q (w 0x17cc41e80c7090a 0x192c320804f00aa 0xd940de841f117e 0x22f40bc41bd8562) (w 0xb2c371859d0cea 0x123c026836507ce 0x182a0bcc20700b6 0x16602c8287030a)) (q (w 0x1bd212ec25d0685 0xc6a143c6f3002e 0xd9402d81850596 0x20c2ce80f503ca) (w 0x16c3d5804d0596 0xae602680828557 0xb2e18a84e30849 0x123c40188130a9d)))) (q (q (q (w 0xac409582ca85c3 0x5c1ef808a8597 0x25ac18582fa8627 0x91e21382470706) (w 0x82e12283ad0415 0x6aa122c0d30821 0xfd452388f10056 0x118c2138501110a)) (q (w 0x10dc0f584308357 0x1b5a0c4c18902be 0x96401041eb91ba 0x27217dc6c90043) (w 0x7ac1dc831583de 0x1eb43e081350633 0x1b8409a86d88637 0x4d618d8319077e))) (q (q (w 0xc6e09a83df0631 0x18c15d83e1050d 0x2062031c017070a 0x1944be815f13da) (w 0x18c1f0828704d6 0x1f41434063870a 0x2032c38507c2 0x23941098001807a)) (q (w 0x7d413f85e3126e 0x3e400b871480fb 0x5fa109c3190636 0xa34126817f84aa) (w 0xf741e982130076 0x82c1b280630106 0x5c1a387b310f2 0x11ac118831b01f2))))) (q (q (q (q (w 0x18e46b81350632 0x18c1d683a504c5 0x272443241358632 0x12a429c8123091a) (w 0x11742788421113e 0x56c1768161146e 0xd941f086c704d6 0x1b6c36e81350dce)) (q (w 0xea41d286d50356 0xe14235822d075a 0x14ca09ac0630632 0x7240a5817b0a1a) (w 0x123429c826504da 0x13c421084a91396 0xbb40b08a3708ba 0x52e214846b0006))) (q (q (w 0x724286818900e5 0x182a039c15f08d6 0x56e16782f912a6 0xbc4235807308ba) (w 0x994105827f02be 0x14cc29c85610496 0x1ce246836509e2 0x9940af815b08bd)) (q (w 0xfc174415b8496 0x23940988373125e 0x1f44e988bd0cee 0x1a7c35086a30bc6) (w 0x144441889c30d4e 0x110c13f815b0a72 0xd94158800702ce 0x11ac280815a82f7)))) (q (q (q (w 0x1f4353415b84fe 0x144421688311386 0x56c254853902f6 0x20741058073004e) (w 0xe3c2358501091a 0xac41b2814b0852 0xf7c37383e10d8e 0x1c09a83190106)) (q (w 0x2a24338407380c6 0x1f64e584d109ba 0x17ec14a803f05c5 0x12c401385790842) (w 0xd94221807d0952 0xe5c0fe8264807f 0x158428e83790a6e 0xfa03ec46b0a02))) (q (q (w 0xe3c23582b100e6 0x82c1e983dd0dc2 0x1b9c1f086c700fa 0x18c003831907be) (w 0xfc1d486d4807f 0xa34364403f80c6 0x12a410286d506ca 0x203c2f480c680e7)) (q (w 0x17942e7814d11ca 0x265c039833305d6 0x1f4105803f0dba 0xf741e986e70d8e) (w 0x18c18c83df07c2 0x1b8409a8083000e 0x1b6c1d28062807f 0x4114403f807e))))))) (q (q (q (q (q (q (w 0x9044ce400183ea 0x2692039c4150766 0xfa09ac5210406 0x235a01fc063075a) (w 0x1c4a031c6db074a 0x72a0a5c0170606 0x18c1df8063075a 0x23425081a680c7)) (q (w 0x50c4a44087810e 0x2ce05982ca811b 0x140402f84c3048d 0xbc41db414388c6) (w 0x149c1dc834882b7 0x15320bdc463084e 0x8820c4c4c108ae 0xd3403a41a78a4a))) (q (q (w 0x3b43bb40758a02 0x235a0d5c5f30542 0x21bc0ce41fd8782 0xa8424685eb087a) (w 0x19f40e3852f09ae 0xfb4159419d8356 0x674043811103de 0xfc04181b104b2)) (q (w 0xcbc18789970952 0x18c20d830b05ae 0x622043c42708c6 0xee42b482a7011a) (w 0xc3c043822f1332 0x2c001804302f6 0xfc28081fd069a 0x235c29380070836)))) (q (q (q (w 0x18c4cb8463084e 0x7c43a8400b954e 0x1ebc4cb84a9007e 0x18c00588d710f2) (w 0x136a005c00b0e2a 0x17bc33b83c111ea 0x235c0f2848f053e 0x9f401f87510016)) (q (w 0x2e076871500c6 0x18c00583df0d89 0xf7c389400b91ae 0x2c1c7809c8087) (w 0x2c1ef80628017 0x8bc2c182a48017 0xc28e85611102 0xf041dc807501f2))) (q (q (w 0x2c01f842708c6 0x5c181879e8007 0xeb400187d30f5e 0x29dc11940038016) (w 0x14742b088810982 0x1b743738463132e 0x1c031803f0006 0x7940b440038016)) (q (w 0x12a401f820b0d9e 0xc36e8063132e 0x82c08a8718810f 0xfc3aa81e50006) (w 0x2363c6806306ca 0x1e6a0b4c3ad010d 0x21c0b483b903de 0x5c0df878882f7))))) (q (q (q (q (w 0x2c01f80f9078e 0x12a4001820b04fe 0xe14031808d132e 0x21c1e0816902f6) (w 0x23c4b884bc8007 0xec10481b70e9a 0x17ac437824b04ca 0x17c432385ed117a)) (q (w 0x10d2043c27d053e 0xdc05080b503aa 0x7d409582cb03e6 0xac43a7408d84fe) (w 0x15841bc41698e9a 0x22439e886882f7 0x20d4105827f0696 0x2434371848d0922))) (q (q (w 0x200c40788210cfa 0x170c1258255049a 0x28f450485bb0b72 0x18c1b281e50256) (w 0xd8c3ec40898006 0x63c26e84db0866 0x19dc39e88490d36 0x12cc25888211006)) (q (w 0x17a42f585ef08fe 0x9fc0f2829f1162 0x236158808c8313 0xb20a5c0ed0295) (w 0x8bc1358a6d018a 0x20c0f38115050e 0x24400a836507c2 0xac41e3842903ca)))) (q (q (q (w 0x3e40018789013a 0xfc00583ad0772 0xeb407c814b00c6 0x52c07c40158016) (w 0xc92016c00b075a 0x82c0f289ef0496 0xee407c83c7002a 0x274158803f0016)) (q (w 0xeb401687890006 0x27bc13582868123 0x274048808307c2 0x3e400a820b005a) (w 0x2c03183ad0772 0x82c08a86c8802b 0x9ac1b281e513de 0x18c36b83e10d8e))) (q (q (w 0x1b9c01f86cf0daa 0xb6041800b002a 0x27bc33780870d91 0x234028820b13ea) (w 0xb2c36381e50112 0x1b5c158802d0166 0x1b8400380630886 0x1b3c36a800b0dce)) (q (w 0xe001803f002a 0xe00183031445 0xf043734007876a 0xf12005c0030016) (w 0x1c00583c10752 0xbb422e40038006 0x260078008800f 0x1c2c38881790e31)))))) (q (q (q (q (q (w 0x99c001400b8e46 0x260098008801f 0x2772009c0d90e15 0xf7451240158962) (w 0xa016c05301ba 0x384001403f817a 0x118c21381a680a7 0x21e3a1800280c7)) (q (w 0xc044c3a504cd 0xe2a048c087011b 0x143405140b3884e 0xd2c1fe40a3857e) (w 0x3740ae414b84fe 0xc2443485b7046a 0xa6c1ee81db03c2 0x52c2cf85f111de))) (q (q (w 0xf4c40788210696 0x101442e414b84fe 0xd940a585970c7e 0x5e63ac874f07a6) (w 0x5e405ec0bd0099 0x24400180830886 0x63e04180a302f3 0xc04880bd0105)) (q (w 0xe841ef874e833b 0x6743a881a78ebe 0x63e0298091031e 0x1d3c1ef82230ebd) (w 0x24404187510742 0x24404180bd033b 0x63c105800300a6 0xaa40b08006831f)))) (q (q (q (w 0x2552003c46b004e 0x3d411f859707e6 0x58417681810096 0xef451b83c282c3) (w 0x9ac2b441ab819a 0xbb415d800c8363 0x117c0c080450ad2 0x72426184c1145e)) (q (w 0x1160d5813902be 0x4e410f84c10361 0x15a42a8870682bf 0xd4c02441ab8836) (w 0x9fc0b0817713d6 0x1584135820b043a 0x3341de83c30356 0x114c228815f012e))) (q (q (w 0x11427884f909ee 0xbc420d80f30952 0x14040418885045a 0xc048818f08d6) (w 0x2fc00383c28093 0xc07980cd0196 0x1e048841b0106 0xd9420f82e10c81)) (q (w 0x157c3dc87af07e6 0x92c13585690726 0x87c0c981231462 0x1c09c88ad028e) (w 0x12401384f109f2 0x14c17880910836 0x14040418885045a 0x265a024c18f08d6))))) (q (q (q (q (w 0xc0798427008a 0x8b417880910836 0x11ac2808083110a 0xa42022c049031e) (w 0xb8438c40498aa6 0xa6c2f580d90e46 0x87c091824b04d6 0x9c00384f9115a)) (q (w 0x8b44428049132e 0x20c001850108d6 0x11413982f10122 0x6740bc820a800f) (w 0x3cc1e1838f009a 0xbc4048841b0106 0xdda013c003000e 0x265c01383a101c2))) (q (q (w 0xc00380910106 0xddc076800a8093 0x9c1c283a10146 0xc00382f10122) (w 0xcbc085400b8106 0xa3c0ff82430316 0x14041d080cd00ea 0x744130800705e2)) (q (w 0x2c21381210106 0x672013c049008a 0x12a40038273037e 0xf0c1c78049008a) (w 0x106c00180f3004e 0x11414882f10122 0x1c231800a800f 0xddc01f8750800f)))) (q (q (q (w 0x244041800300a6 0x2c1c780bc8017 0x9e04880830006 0x1c37683e10121) (w 0x2c1d080270e9e 0xf5c1ff82c28017 0x17a431f83e5083e 0x9fc1b282c7004f)) (q (w 0x126415a872c807f 0xf9430885fd008b 0x1cf401f85ed117a 0xd9401388210696) (w 0x110c07087af0f66 0x38437a404984fe 0x25c41fe40498092 0xac42cb86010c7e))) (q (q (w 0x1bcc37e86f90296 0xd941948026809b 0x17f445e8044804f 0x1e7c01f86110bda) (w 0xd941f283e10f46 0x9c410873d0696 0x59c221804d04fe 0x82c02483a1071e)) (q (w 0xc04880070016 0x2cc47883c2804f 0x3cc2b48027084e 0xbc4048841b0006) (w 0x14040418885045a 0x1bd2013c00b08d6 0x1163dc803f87ce 0x1e7a024c3e7014d)))))))) (q (q (q (q (q (q (w 0xe84024404d87be 0x86c00180e1008a 0x20c005846b004e 0x1c0a024c091000e) (w 0xe8402486f307be 0x86c00180e1008a 0x20c005846b004e 0x1e22003c091000e)) (q (w 0xa005c3b50742 0x1e00380278ae6 0x1af2024c5f313bd 0x14c00180070752) (w 0x14e06984c8800f 0x2c3c383a90f35 0xfcc139899c8017 0x9e1d4802680eb))) (q (q (w 0x3cc0138a510d79 0x95c14c40278006 0x4ac33b82e88167 0xa6c07d85ef0262) (w 0x6e40e0808e817b 0x32e1918498817f 0x118c21380351329 0x127c02385ce806b)) (q (w 0x223c01a82a5072e 0xe8401382f1061e 0x13ec2318427010e 0x81c0d78005012a) (w 0x2b41b74005800e 0x92c0c0804b042e 0x27ac286813b008e 0x54c29c81230416)))) (q (q (q (w 0x1274031881d0a66 0x81c27a80050012 0x21c1d08003000e 0x164cb8463084e) (w 0x93401e87a30ee1 0xa6c45181ad033e 0x17cc2f1893711de 0x7d413f89c30d4e)) (q (w 0x6dc1ca89a50a22 0x82c1c1816502ce 0x18c40e81530246 0x141d98009093a) (w 0x81c00185010886 0x265c25483a1000e 0x3c0438463084e 0x22002c087074a))) (q (q (w 0x6a424e838300e6 0x1c103850113e6 0x64c0c68463084e 0x5941cb83d0801f) (w 0x14041be80730492 0x142908463084e 0xdfc09a4047810e 0x18c4ca81410546)) (q (w 0xd140238009093a 0x4840438005001e 0x14dc2868182800b 0x2294428824b03a6) (w 0x73c0cc852103ea 0xc2c01a849f0242 0x340a082210056 0x173c0a6834506fe))))) (q (q (q (q (w 0xb9422c81430416 0x140400180f3074a 0x9c1788463084e 0x1c10380870742) (w 0xd441cd800500be 0x118c00282e508b2 0xc0798501084e 0x1604383a1074a)) (q (w 0x8ec1a585ff0195 0x17a43538343083e 0x9540ed82190c8e 0x178440785e3049a) (w 0x239445288510bbe 0x3e13f836503ea 0x2f42d9824d030d 0x2fc06980dd02ba))) (q (q (w 0x110c0b3827f001e 0x3cc0038a5103ea 0x9c1b287a30006 0xe843ce80050f3e) (w 0x1d3a007c087074a 0x3cc528800f0556 0x1e7429e80270006 0xe84002879f074a)) (q (w 0x253c279400f810e 0x21ca015c0550152 0x12ec4ee40358732 0x257430885c706ae) (w 0xb344028320808f 0xac1ee872d008e 0x229c12a824d07a6 0xae0fa80ad04fe)))) (q (q (q (w 0x1fe42cf85f10475 0x11c396832d0152 0xf741b280d304fe 0x93412a802b0f9a) (w 0x7d413f88a707a6 0x9c0018007015a 0xab2015c00f000a 0x1ac0ed85ef0cee)) (q (w 0x1cb426485c7018e 0x229c12680d301ba 0x9fc05980ad03ea 0x2b401a8131025e) (w 0x1ef43e082b103ea 0xc003800f0056 0x21c1d280270a4e 0x1f4375400f800a))) (q (q (w 0x21c06c83e10e16 0x244007820b0242 0x9c0018007023a 0x1c06c8718800f) (w 0xa002c0050006 0xe840028007913a 0x9344534005810e 0x9e13f80b2801f)) (q (w 0xae3d683df0f35 0xa01ac3a10f59 0xe1ef800511d2 0x23400183a1000d) (w 0x8b40414003810e 0x1e4118908800b 0x1d7a023c15502d5 0x92c24685290a76)))))) (q (q (q (q (q (w 0x12e40185150676 0x10ca02fc4ab0519 0xb22031c4930162 0xe8c3a8406b80aa) (w 0x1f61df875c80e7 0x2a2043c3ad0d9d 0xfe404f408d865a 0x25606280828123)) (q (w 0x27e0d38a570ea1 0x20a054c21d0105 0x89404140b1843e 0x2fe1158082817b) (w 0x20a062c13d0105 0x81c0a240cb827e 0x3ee1358082819b 0x20a085c8470105))) (q (q (w 0x227c041411d84d2 0x4c64d78082825f 0x20a09ac2071469 0x19e404141338266) (w 0x4ee15d80828273 0x20a09ec20704dd 0x194041413f877a 0x20e051808280cb)) (q (w 0x6c1c484e70359 0xc3d0401d803a 0x29544f440a38f4e 0x27741ff89dd0536) (w 0x19c450384d103b6 0x5061b287b30bd2 0x2ca0a1c25104b9 0x22a059c72104fa)))) (q (q (q (w 0xf4c05b408b802e 0x180c320829f12e2 0x9fc18640b78bd6 0x206c4a581ba828b) (w 0x7841ac835f1042 0xce44e5864f03b6 0x12ac21182b10676 0x1e0038a42828f)) (q (w 0x52e27089cf0f85 0x12ac1384153846e 0x10220aec27f11ca 0x1eda0afc4ab02aa) (w 0x3cc04e4161877e 0x5843d683df0f6e 0x1c544df828482cb 0x27bc3d787bb04fe))) (q (q (w 0x4e407d81230196 0xf8403286f50d72 0x1edc11881610f5a 0x40a4886880cb) (w 0x20844c4834b1296 0x5740a08159101e 0x3cc3d9827f0956 0x5843d683d307ba)) (q (w 0x63db80030f62 0x15841bc84710369 0x1eec42f88810a3a 0x1edc11887330002) (w 0x1ee443c816100ca 0x1edc079809d02ca 0x4dc0fd84cc8003 0x290411480470dc6))))) (q (w 0x203c2de86770b62 0x17b42f7891d0992 0x14407184af0bd2 0x22ac047829f00ae) (w 0xd940f2815504fa 0x1eb43db80030f62 0x21e4000875102c2 0x18e2a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362550358),(1,2040039),(2,136901614182452),(3,4686036001307274756156),(4,14631420108),(5,136894969708616),(6,9798992004),(7,279255616047169556),(8,6653432572926158456982218486628401),(9,11274616857),(10,4685909895568496910398),(11,16979255381),(14,841892317138354110433968857093),(16,4612064349935225765912),(17,3578997139463481761797),(19,69822545371161),(20,224857241894961),(21,1008923978503266390),(22,5679337161630568141760386211979282),(23,116561655931021),(24,846763051877277829),(25,70126147164364328548991125),(26,1121519466812538966),(27,29319144656560684773179400),(29,572010483016966175),(31,963856090553655382),(33,116556621946910),(34,1135024764311314518),(35,162734633459748),(36,29059702844),(37,69291201993126261469107471574184034329),(38,1026937271662444641),(41,222652782395396),(44,240182433026567651508648845329),(47,572013784035098655),(48,21762140573662811898560516),(49,13578406980197492211757),(51,3578997151558109700116),(52,1878047778421514269),(53,1787969186321080329),(56,1148557009174143191),(57,959359089875009576),(58,1148557009911275583),(59,18858098736),(62,123706333667368),(63,32644797613789417134792777),(65,1139547609217867828),(66,4543769842966944693432111093366920),(67,1121514515989856280),(68,136903626850329),(69,8322211925),(70,119996218102225134472544261),(71,495449290224156720),(72,1585320400987480137),(74,86321931657268),(76,122414069741441198682423302),(77,871594416375427377095636148249),(78,136894969708568),(79,1135044006570106920),(81,14227914836),(83,1135023662652203037),(84,846777896962129972),(88,846777896961998900),(89,136342998851609),(91,566247472794989957671545971571206572572713),(92,25388475337673277540712452),(93,3099287206958400061444),(94,846777896022474804),(95,101716168220724),(96,1819630178432172085),(97,4685896367176086364180),(98,92919806599220),(99,1819630179841818677),(100,12101528027100852330564),(101,125905424130100),(102,774711505958502453),(103,454896551270359060),(109,138555177050236),(114,115465624213971494951698470),(117,2951807853050911162376),(120,32988905857044),(123,463926290513469460),(124,16913186940),(125,139100905775156),(126,1441321209106374676),(129,756690505815466024),(131,3136225748696426758169),(133,1153060609606262836),(137,1819630178432040989),(138,572010484359102495),(139,4095641104608263618604),(140,436900845800882217),(141,1787975784867209222),(142,1139514621251829812),(143,572013784034836511),(144,163),(146,2150150837085292667578302660231172),(150,16912449560),(151,1022420481855488052),(152,8449455555407921709108),(153,611612505554079163135789662260),(154,103915594154037),(156,9334881253798960111668),(157,1139511871331786804),(158,860291444220592181),(159,86321663098932),(161,1842040974185308206),(162,69825901404201),(163,314469414886789854731180777534),(164,69822545502228),(165,572024780023980070),(167,116558702551137),(168,262474420308376188456381071364),(169,572017632728301606),(171,202326044966953),(173,13489569816),(174,69825901010982),(175,69827176489001),(177,15033172055),(180,7822320299544079278120),(184,1387155418434150425),(185,2693440830086247030804),(186,138555176222816),(189,9408979025203304317090),(191,314470321581096005162399907893),(194,15975119085003753037832),(196,572012684523585577),(200,1612464595372122159),(202,1616862093603823717),(203,1657385142522028073),(205,3984960646211441074212),(208,9298280519967949103128),(209,1860055372158091323),(210,3984960646213588557860),(214,11363577184513824161817),(217,4612176960270029504558),(222,2576128493481046640925369899884564),(225,21475344401),(226,37782842955549641307177004),(229,15034138720),(230,1035886744006369328),(235,175930383704093),(236,175925014814737),(238,32038674262799146375233540),(239,1783483730783207455),(245,136899398893592),(246,123159664394265),(247,14227791956),(252,77380661434359820144066734),(256,126454038577239),(260,1387164214594281513),(264,140202431144134),(284,222108462866476),(285,96718751519599949393788981),(290,32039227705656504832172041),(295,572013783833829449),(297,572013784035156041),(301,222122824515644),(303,15053106172381041901644),(307,15033171993),(324,23958356009),(325,4686022494356817879087),(329,4686036001307274756144),(331,37480611523167282027659292),(334,1612345298226176079),(343,4612140935870990065712),(345,10469695516),(347,1445725305884565583),(348,8412152194057900466201),(350,812119798821158333965584760848),(352,222122824515613),(353,11806393638217872670749),(354,1612358492500041798),(356,218255138693124),(357,3726625148993387438100),(358,202317320953929),(360,85768417222686),(365,495455339148984400),(367,33550864658584844682444804),(371,812187196989031197201966637124),(375,69823015329812),(377,136904297865240),(378,123709353025560),(379,16711950423),(381,5608373194544170369048),(383,16711852119),(388,1837526928123871308),(392,7379269639967642918941),(393,6510272597),(394,136903425425432),(395,572025879065829446),(396,16710795288),(398,9482775008688068108373),(400,1603340297994674249),(402,3726548580652896616489),(406,1787969185918369801),(408,12101519019901194911749),(410,136349911621717),(411,1477232909882040388),(412,4685959440113609506864),(413,13134568225872584286281),(415,1842126184926879752),(417,1842030525603495980),(421,1720444883154100286),(423,1148557008301646014),(426,1139547061006106812),(432,7464233776522707238867563194990636),(435,1657385142790660173),(436,572010482547023901),(437,792319407985621443576091508767),(442,33249260505570787199418406),(445,17046683735),(448,1914090321282146352),(454,1585320400450560031),(475,5637734424),(482,1139528367697231896),(483,1139528367697362984),(485,37480611523167282229002268),(501,1387137825308483604),(510,84628718519663566988582937),(514,1842126184927272985),(517,69827176546364),(518,981897982156013608),(519,311992929939422362203222278174),(521,15436284006),(524,15385039467770273890324),(535,572017632325533727),(540,76170813038785297184989271),(541,16912687228),(544,1130533264211607716),(580,14093884496543895789647),(594,1603411766250340388),(612,222652312633348),(629,3023169),(682,210015244632123),(686,15435874391),(696,216055242866692),(697,13422362649),(700,1769972933713313868),(702,224851335888900),(705,1153060609606852813),(708,176478864670768),(709,12101424440460393652249),(717,3449113),(720,3547417),(721,3318043),(723,3416349),(725,3547423),(726,3481897),(730,314470321581096006262918168620),(734,3449129),(735,1616862093402497118),(737,3547433),(739,1783483730447679532),(740,1819512527466643500),(744,279256163923689480),(746,2576140874392596791768803086647340),(753,3547447),(754,1824016129241759820),(761,3547457),(762,9298185943824139460677),(764,3252549),(772,2941257),(775,3318109),(776,1783483732595425356),(784,1720444883556876319),(788,1612345298024783945),(795,25636626539),(803,3514721),(806,13134568224770857803817),(810,3481957),(813,3383655),(819,37480722248671019093557292),(821,15385039458423552778281),(827,3481969),(832,6247244619348885847475056300572676),(834,136354073264332),(837,9371972920119111884869),(839,1445681871416770596),(840,2031641),(841,1657385142521823249),(852,13134536697924198768681),(854,1477234008990973960),(862,14362001433),(881,202317387923497),(887,9445881522749001547966),(918,26642423812),(920,53332622688273),(929,1753113),(932,101715093651496),(933,1837526928593731665),(941,175926021685293),(945,139104060145843),(957,1612349146651205673),(958,13577943186407525318704),(959,1950093276489261064),(962,24696938544),(969,1819524075560099884),(986,208915598770235),(999,26642931716),(1017,21475328031),(1020,3579091732646768836616),(1025,3416421),(1027,756674562896945192),(1031,3383607),(1033,3416445),(1035,99135643833552435346219033),(1037,1720444884832018494),(1038,140204713124076),(1040,3383679),(1042,1612349146651205702),(1046,4058770141607283261478),(1049,210562987049040),(1051,1603350193733673028),(1052,954832946501247060),(1054,3416405),(1055,20871249951),(1056,176478126587984),(1072,3137905),(1073,3023207),(1076,32039854985043497118449708),(1079,3416373),(1083,13490135126),(1084,10268360776),(1087,10920927384338228887560),(1088,1148557009912398008),(1093,49183586034506049984300433177456033796),(1100,1035944471051493460),(1101,21475328041),(1102,14227767321),(1104,9187433413538822389784),(1106,69823015305254),(1107,279256165802983444),(1109,279249567927812104),(1112,572017632124321840),(1118,3449161),(1124,436900846270488584),(1138,170432825565222),(1139,117661971939353),(1141,2031679),(1142,21476868144),(1143,21475876912),(1145,1261048031395127301),(1151,9335178504563337969712),(1152,10920927384338698674214),(1154,3137817),(1162,3514697),(1164,24181209932205710035435528),(1165,1720444882952634415),(1168,210563859578960),(1169,13209454080476299665487),(1175,12101519022650443767878),(1176,311992929976338370548405485644),(1179,3547445),(1182,1144000075715584085),(1183,14094897809208564785231),(1187,17046683673),(1192,572024229194088508),(1197,14942434715138039472204),(1201,572010483889283103),(1203,1657393389127729200),(1206,463904849701183496),(1208,12987985061900918005828),(1209,170431214927919),(1211,1585320400517718047),(1212,1585320401457192977),(1218,233653603532848),(1233,1603340847884836900),(1236,21475229727),(1240,175930249560117),(1243,110628150043578852197384245),(1249,210015244730478),(1253,4058770140507771895876),(1262,4685968444013859700798),(1271,140204713124028),(1274,1842018980395655174),(1277,136353736736792),(1285,1837526928593690702),(1286,13134545706772720951337),(1291,4686022490508124471376),(1296,136905774579814),(1297,14294892568),(1298,32039854985043494433767428),(1299,12101501009351378804804),(1309,262470492295739760873408970758),(1312,1396172513494868009),(1314,92369177993256),(1318,1819512527668027438),(1320,1245271),(1321,1603338098971279396),(1322,1842030525804879918),(1323,11275001896),(1325,2693503884329522348057),(1327,107598198429891477224464425),(1331,15237474527328594370598),(1336,262470492037476331143924383775),(1338,139648178307159),(1352,8264843990133075779605),(1357,2031703),(1363,15301640279),(1365,900805693891321928),(1367,13422485576),(1369,13208440770560342548553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x852032c66709b5 0x169c4378109003e 0x3ce00986ce803f 0x1ca084c0390af9) (w 0x2772039c0f314ae 0x13fc0bd413786ca 0x1d44127874c8283 0x27c3a983a50776)) (q (w 0x1c2a0b0c5270eba 0xeb43a841658c42 0x1b3c039874f0116 0x4e0b0875d0026) (w 0x105c20a849d0819 0x27c0a083c7103a 0x1d8403987270eba 0x3ca009c01302c3))) (q (q (w 0x5ae3a980f3874e 0x1f452241778026 0x1d4c0bb807d8ea2 0xa0c48d40138026) (w 0x1d5c001875c82ef 0xd6426840138026 0x5ee2fd82e682f3 0x4e009880702d5)) (q (w 0x40e03981030e9d 0x5820c0c3a90eb9 0xe943a940138026 0x4e009816a82c3) (w 0x1d7404f807d0ea5 0x4e0398013078e 0x21a20c1c25705dd 0xfdc1ff836700c6)))) (q (q (q (w 0x59433b81910aaa 0x19142f9865b1042 0x108c3ac864b0c7e 0x18e25580130eaa) (w 0x1720b2c57902f5 0x18442c7833712f2 0xe4050811b0ae2 0xf4c35683dd05f2)) (q (w 0x200c031403986ca 0x48c529405d8c82 0x1a7c28688030152 0x1e4c27a85110a8a) (w 0x107c4ad853b0a72 0x1234248849300ba 0x27bc3b084ab1396 0x1d641b2809f01f6))) (q (q (w 0x1d543ab842302d2 0x1d343ae80130006 0x1d740b080730302 0x21c05681bc80bb) (w 0x1cc3a787590ec2 0x26a031c0130eaa 0x1c2c02585990c82 0x18c2b083ad0d9e)) (q (w 0x1740798753013e 0x1d643ae80030eae 0x1cc0c0874d0e9e 0x1f4009c0130eaa) (w 0x12c1ef87528097 0x1d3c00987510116 0x1d440b5810300e6 0xc843e6401394ae))))) (q (q (q (q (w 0xefc1e2404b8f22 0x18e35e86d880bb 0x14da039c0d30131 0x1f628e81f9026a) (w 0x392043c5bf0589 0x266255865b1042 0xc0417c80190211 0x53c05387028033)) (q (w 0x1eac00b87ba813f 0x11141c0859c814f 0x16c033817301ea 0x1d4464406783ca) (w 0x7941b2805b14b6 0x18e000806280eb 0xbf2072c9210a89 0x3ce02880418082))) (q (q (w 0x1e1a065c0cb0025 0x21044d440f59556 0x1c841f981e506ca 0x14e440184a48207) (w 0x107c21d86410a3a 0x1f44158836507be 0x1d2409880bd0246 0x40e1f981030026)) (q (w 0x1f14084c3df0f4d 0x180c4018a52826b 0xb3c176892f0fb6 0x48c27d82b10736) (w 0x4c405e80b10fa2 0x79447f40bf817e 0x1c8413e80bf0026 0xd9409a843b0a3a)))) (q (q (q (w 0x21e43e287a70206 0x428383a70746 0x2c627a80b0817f 0x2462081c2530145) (w 0xc3d8413182aa 0x105420b8008826b 0x21a43a589768013 0x14e20a7c25514aa)) (q (w 0x12e414541618882 0x7e057801e82d3 0x42092c1290249 0x2ac00e4011892a) (w 0x1660f18058803b 0x4a055c4710025 0x1b4009412988ea 0x1be037801280db))) (q (q (w 0x4a062c0c50025 0x5f40094005800a 0x3360b380cc8027 0x11da0b5c16708f1) (w 0x1440ee416782ce 0x9ec03b833e82e7 0x1f8400187d680ef 0xde0f2803682f7)) (q (w 0x92c3f6848d06a9 0x200c33583df0c9a 0x29c20bec2b10f8a 0x190415880b7071a) (w 0x240205bc7e10e42 0x2da0b9c87f02e6 0xb9a05bc24d04aa 0xac405b830706ca)))))) (q (q (q (q (q (w 0x16ec0b981510c06 0x1f84050824d04aa 0xb2c4fa85ff016a 0xc141ae82e6816f) (w 0xac44fa85ff016e 0x16ec0b981510c06 0x1f84050824d04aa 0x5cc07982cb016a)) (q (w 0x28415887e1049a 0x180c2dd82cb016a 0x144020816c816f 0x65a020c6030b76) (w 0x195452f82e3067a 0x4ac0fb820f0ba6 0x10840b5845e81e7 0x10a42e986550d52))) (q (q (w 0x1f6c28482090562 0x534167800105a6 0x27d42ff80f302e6 0x2dc158812b0082) (w 0x28405a85bb0ce6 0x27d450587e10596 0xac409580410596 0xd5c50540b78fc2)) (q (w 0x1044fa80b705f2 0x4ac15887e10c06 0x1fba020c17d0596 0x5dc16786850422) (w 0x171c17c8333066e 0x46c41088bd0c22 0x1b8c02886710cea 0x5842468365006e)))) (q (q (q (w 0xbc03c807b019a 0x1b040888031021a 0x1c041e987e100b2 0x25c3d383dd00d2) (w 0xd541b28156805f 0x20fc52040318f8a 0x5e201bc27d03ca 0x2a6c3db4059895a)) (q (w 0x1e612a875a80d3 0x1ee02d81e512d9 0x25cc02382750249 0x203c2d6822901ce) (w 0x5540fa85cd0ba6 0x4a40918012816f 0x29040d681d3029a 0x178c49b88ef11ca))) (q (q (w 0x4e0fa827f0be6 0x14da066c15502b9 0xc22079c28f047a 0xe1c01c40298052) (w 0x2841c380188073 0x28ec00d86ac8033 0x4361e98a0b0afa 0x1ca088c2670db5)) (q (w 0x25da039c11301ba 0x7a4349411386b6 0x1840ec85c68237 0x7406880d70592) (w 0x20f405680fd02e2 0x35e1e9840e80c3 0x1b1a078c0f10e29 0x45c1b0412587c2))))) (q (q (q (q (w 0xce09780328253 0xd9403383870b15 0xf741c685e4825f 0x2934340414d87a6) (w 0x55e4b8816482a3 0x204087809301fd 0x24e49e87aa8103 0x3fe37983690e25)) (q (w 0x1fe2007c1f7001d 0xa42e3840100d6 0xd941ee83d303b6 0x166c323809a80d7) (w 0x1aa04dc5ed0be2 0x3c04d829f00f2 0x12c409b406b815a 0xffc00a410f87fe))) (q (q (w 0x70c275811a802b 0x17cc49b80608237 0x107c3fc864b0c82 0xd6c0144061815a) (w 0x17ba09bc9dd1162 0x107411d8029130a 0x5fc09b415d87fe 0x3aa061c00f0186)) (q (w 0x34c2e382d3065a 0x45c04781db0052 0x9544f787e90fbe 0xd94453800f0496) (w 0x8e2075c00303ea 0x17cc49b805301fa 0x1fe4325804f00aa 0x1c92027c0ad083e)))) (q (q (q (w 0xd9402783f30282 0x48405680eb04fa 0x2b4075827d0e3a 0x1f840358720809f) (w 0x23ac1e983dd009e 0x13e1ee83d3009e 0x4a2029c3ad0d91 0x1f7c08b82d3104a)) (q (w 0x1794125824d13de 0x1e4060829b03b6 0x17cc32d8677053e 0x149c325863f0c8a) (w 0x53c45340558006 0x1f7c00c8973001e 0x17b40a0880f117a 0x3041f98a0b0bd2))) (q (q (w 0x1540a6841f0226 0xd941ee83d300a6 0x156090800303ea 0x14a035c3ad0dc1) (w 0x14e035805504fa 0x17c445e86470071 0x1c8201cc0b50bda 0x20202ac04f00a6)) (q (w 0x192c2d180850b56 0x1724199840100da 0x76c01486c1029e 0x41420d81d303d2) (w 0x26da035c2550fc2 0x191c0a681130cda 0x17a42f88117101e 0x95403589a9011e))))))) (q (q (q (q (q (q (w 0x7d4178800f114e 0x934035406d8fc2 0x1b401c829f0536 0x1f841ee83d300aa) (w 0x13c17880530dca 0x13e027805311d6 0xa443484b3011d 0xb34430863680a7)) (q (w 0x3c0a4805280ab 0x2b413f810f00a7 0x31c01c805280d7 0xf741e980150bca) (w 0xf4c1ee806b06ca 0x56027805504fe 0x41c12589ef128d 0xea4388403983ea))) (q (q (w 0x7201cc03904fa 0x17ac396886f107a 0xa443480c100ee 0xf4c50585e50c22) (w 0x954056800f07ba 0x18200ec1f5020e 0x741ad87210802 0xe601c88eb0fc2)) (q (w 0x13e1d483ad0da9 0x1e54029c3ab0dc9 0xe600a8039009e 0xf4c007815d0185) (w 0xffc061405587ba 0x2b41ee83d3003a 0x1bc009401d84fe 0x18dc08d86a70d7e)))) (q (q (q (w 0x7423f817b0f22 0x1f8400e401384fe 0xffc2da40138026 0x52400780c300aa) (w 0x3e13f83dd07a6 0x100c01d824d026d 0x229202ac7e10e42 0x282c52a857d007a)) (q (w 0x2d402a84b30962 0xf741e9800f0142 0x13c13f81f50fc2 0x3e00a80390026) (w 0xffc1ab84b713b9 0x1a9c49f89228027 0x1b9200ac64b0cca 0x1e9c1d180398d22))) (q (q (w 0x31a027c00f007b 0xfc400a860f0be6 0x1243774015852e 0xb6c20f84a90c96) (w 0x15843c383650093 0x12341f9824b0752 0x1eac40e814113de 0x285a02ac1210a06)) (q (w 0xd9400a83f70a32 0xc9c41c82da802b 0x1e1c1b287a3002a 0x226405181050a4e) (w 0x3c027800300aa 0x13c1d0804f0752 0xe3c0598a22801f 0x1c041f087a70e02))))) (q (q (q (q (w 0x128c09e4015801e 0x27bc2b0800900fa 0x140c001881d0282 0x74363404f8242) (w 0x24c1f086fd075a 0x3fc049401d809e 0x3c00a801d009e 0x288a007c0150742)) (q (w 0x2341644015871e 0x191c1c6861101a2 0x26c42f685f10b36 0x1642fc8010803b) (w 0x78401481df05a6 0x17cc45e86770542 0x9dc32586430c8a 0x1f8413e801c8023))) (q (q (w 0x1c843d38795002a 0xf5400ac7a7073e 0x3c3f683df07c6 0x74008841e809f) (w 0xdaa008c36504b2 0x9dc01481b30b12 0x4400e84010502 0x2ac287401186ca)) (q (w 0x41406c8020803b 0x13c1d0809f07be 0xe840214055801e 0x1b9a021c04f00aa) (w 0x13c02180d9075a 0x3c0218723001e 0x541d0889c801f 0x10e1ef83e307aa)))) (q (q (q (w 0xe84010c0210e25 0xf8c1ea80150086 0x10200ac3df07ce 0x1063ca841b071e) (w 0x934106802f0c81 0x46420f824b04aa 0x1f443ca8365070a 0x1b9401e83870082)) (q (w 0x543f6800f0d22 0x182c0288184805f 0x1004505801913ea 0x7943f08721005e) (w 0x1e541b2800f007a 0x191433b80308033 0x106c08c841f0496 0xfac032402f86ca))) (q (q (w 0x17ac2f7886f0cee 0xa0452a403183ca 0x282c018889b053e 0xf4c3f0802f0802) (w 0xb2c1b281e507ba 0x1e5400c87210fda 0x6601e8015001e 0x6600c869100a5)) (q (w 0x95412685c31115 0x79450683250cb2 0xc61b4871a805f 0x5042b085830011) (w 0x1c6a004c1210a3a 0xc943e5403d92c6 0x1f744f780090496 0x1752020c00303ca)))))) (q (q (q (q (q (w 0x4542178255049a 0x1f7c38d803b8076 0x7943eb83870082 0x10600183dd07a6) (w 0x2412580cf0f95 0xea021c00313de 0x10c3ef871b0fae 0x28c1e983dd0082)) (q (w 0x1f7400781e50742 0xee00c8003002a 0x1e7c09582891345 0x27bc004848d0496) (w 0x1c4a020c7ab103a 0xe840f28041023e 0x5400783a10f52 0x1c8a020c03b0032))) (q (q (w 0x1e140174043806e 0x28450688030ce6 0xbe0f28387016a 0x1c92027c0370e31) (w 0xde0278009006e 0x3dc0668043005e 0xbc01b8042805f 0x540078041019a)) (q (w 0x442007c03b0032 0x561d2800f075a 0x543e283a70072 0x12ac072400f801e) (w 0x664828554802b 0xbe1ab88330911 0x50201bc1210239 0xd5c06440398242)))) (q (q (q (w 0x1fa413f80148077 0x3ca020c47d0906 0x14741a7807103a2 0xc601886fa8087) (w 0x1c6c027c4030311 0xc9c19189ca80a3 0x21a029c2970796 0x15628982d9080e)) (q (w 0x2892030c84103ad 0xadc1ae80af0a32 0x75c030818312a2 0x39c13f83fb04ae) (w 0x258c390406181de 0x7c1eb810080cb 0x3bc2d182750992 0x17cc12d829b01ce))) (q (q (w 0xd9420f864b0c82 0x3c034401f84ae 0x1b616a813080d7 0x1bec38282530de1) (w 0x1b8403086d480df 0x72c0378a75004e 0x1ac001800f00c6 0xfc1f3806e804f)) (q (w 0xfe0358003001e 0x11403580030872 0x94c0184045801e 0xfc3f840318006) (w 0xc4035403f808a 0x29a018c00f0002 0x3c03580310772 0xc418887988063))))) (q (q (q (q (w 0xc007800100de 0x40b1803f00d6 0x18a013c00f004e 0x1e8a018c00f14a2) (w 0xe41f9801f0772 0xc400b802701da 0xacc035800f00c6 0x18c557800f00c6)) (q (w 0x5e00781cb001e 0x5c00783e701f1 0x5c15986f4802f 0x3c0e54017801e) (w 0x3c0314017802e 0x384045815a803f 0x56a013c01f002e 0x9c00b80e107da))) (q (q (w 0xed43794027803e 0x1bd400b806b0626 0x3c0e58027001e 0x9e00086d8802f) (w 0x29412b800f01e1 0xec402e403181c2 0x5c179806a807f 0xc60078031004e)) (q (w 0x1bd407083bf0d8d 0xc400b806b001e 0x35447984c8802f 0x192c2f985a1018e) (w 0xd941fd80df083e 0xfcc24680488063 0x27bc01c881d0496 0xc451087df0ac2)))) (q (q (q (w 0xc600187d706ca 0xc01883b50f1d 0x1161dc86de8063 0xc3df87dd0062) (w 0x12600787428063 0xaf202ec0390e49 0x299c45e82270e62 0x107c1b2863f0c86)) (q (w 0x94c076805d07e6 0xc404583b706ca 0x1240e5806b00c6 0xee43734031801e) (w 0xc603580490062 0x17603580030089 0x18c024808b076d 0xfac0a84061801e))) (q (q (w 0x15c25780b90992 0x1b407380b706ea 0xb540f2815501de 0x17403081cd06ca) (w 0x22c00b81050006 0xc40f2806b00c6 0xc600780490396 0x3c031808b03dd)) (q (w 0x12401f40318062 0x1ac007803101b6 0xf5400887148063 0x1ecc3d8878907c6) (w 0xc41c2806b0006 0x1ac1da80e1001e 0xa7443180588023 0x3c00881ec807f)))))))) (q (q (q (q (q (q (q (w 0xc41c282fa8023 0x1ac1dc8017020a 0xec403540118022 0x38401540118022) (w 0xae00780310022 0x4400b81050041 0x3c0e583df0062 0x1b5a007c0310056)) (q (w 0x1241794011877e 0x3e035800f003e 0x97a00bc3ff005d 0x861a1801f87c6) (w 0x72015c68f1351 0x7a00ec00f000a 0x2a6c511401f8286 0xe84018c691005f))) (q (q (w 0xc417f8a230d7a 0x3c3a486e48063 0x4e419a87a68093 0x1240658031025a) (w 0x1260188109001e 0xc43d383df0259 0x12602486e480b3 0x12ac0af81550295)) (q (w 0x112c16f844880bb 0x8a402384e50036 0x38c407865b0b7a 0x22ac2f485ed01d2) (w 0x5540f2827d1352 0x11e43b86e48037 0x1c02030c1e511d9 0x3c3be83e101f6)))) (q (q (q (w 0x147403085ef0cee 0xd9403287ef00b2 0x1e9c0f280470f2a 0x11e54d80310092) (w 0x11a024c0311139 0xcc05e40478d22 0x17b42cd83fc8067 0xc418a804680b3)) (q (w 0x3c018803280c3 0xcc07d81248067 0x32c00280ab075a 0x3c0458027025a) (w 0x9fc0aa809880cb 0x1ac01e878e80d7 0x1940f2829f0bd2 0x9c001827f0752))) (q (q (w 0xf602380610116 0x432032c0090dd1 0x17b407480e3117a 0x23c4d4802b095a) (w 0xae0aa81e504fa 0x9c01e83ad00c9 0x184023812d0116 0x6e00d86c8807b)) (q (w 0xf603083df0079 0x32c00280ab0065 0xd2c0164033801e 0x17b4410859b01a6) (w 0x9fc47783d30bd2 0xea43a1402d83ca 0x18a030c047007a 0x12401e40658116))))) (q (q (q (q (w 0xf8402c86f08093 0x17a441086370696 0x9fc2b4829b01f6 0x3c125841b0a7a) (w 0x1c8c04d87f280b3 0x15a418e824b0f2e 0x143c20d803301f6 0x1401880cb0266)) (q (w 0xf41ef800f0156 0x1ae024804700c2 0x1ac0498881013d 0x4cc287804900b2) (w 0x32c00280ab0066 0xc401e8061008e 0xf9c05d4049801e 0x1d401187a901ba))) (q (q (w 0x7943c387ab00ce 0x8e007805d02aa 0x16c3bf860b025d 0x8c2b981e500f6) (w 0xf403080470092 0x1643ef40238062 0x2ac019801d1102 0x19428187dd000a)) (q (w 0xc01887a107be 0x243ef401d801e 0x1f74032801d005a 0x8c0bd87a107be) (w 0x11c001803100c2 0x3c0544009807a 0x8e00780bc803b 0x42a016c00f01f5)))) (q (q (q (w 0x3c4504031801e 0xde00780368067 0x4ea01ec00f0571 0x3c0414047801e) (w 0x16600780948093 0x12030c00f027d 0x3c3a44005801e 0x1ae00780b080cf)) (q (w 0x2fa037c00f0189 0xeb43e2400f801e 0x99c00486db0012 0x240e540718012) (w 0xe9c372407180e2 0x1a4403883a500eb 0x1d2038c071074a 0x1a203ac72101b2))) (q (q (w 0x4d43db407780e2 0x72c17b802680f3 0x2603880770012 0x2600480710e85) (w 0x288a027c04f0e41 0x14da038c7a70d22 0xb402c806700d6 0xcd400487d1009e)) (q (w 0x1c41ef856b025a 0x1a44372853d0f8a 0x340378022809f 0x64202400d80c2) (w 0x124404783090052 0x51c25583d30026 0x1f4c3cb87dd04fe 0x2409687a90fca)))))) (q (q (q (q (q (w 0x8e004804c8033 0x1c0b48017003d 0x144c05187a30016 0x6401183df04fe) (w 0x18c1d083a90006 0xa419c4007809e 0xb4c13c83d907d2 0x1e743c581470562)) (q (w 0x123c18b83a10752 0x1eb43e087bf02ea 0x13c00180070f7a 0xe8403140078012) (w 0x17c38c400b809e 0x1e341b280030f96 0x1a7a00bc0090752 0x206c04b81230832))) (q (q (w 0x1d8c288806b003a 0x7624680198a72 0xd94255827f1396 0xb436b86d50562) (w 0x5c1d685730846 0x1c03183a90016 0x14a00fc04f000a 0x51a011c4ab0846)) (q (w 0x149c011801d803a 0x4c02089dd07ee 0x9fc255801f06ca 0x14f400b802d020a) (w 0x13c002800700c6 0x18c1d680030826 0xf843d04013809e 0xea407a40178df6)))) (q (q (q (w 0x17c1688712803f 0x5c031801f06ca 0x4c027800b0006 0x1e7413f801c8017) (w 0x1e2c3e08049005a 0xc3df87bd0752 0x912009c009000a 0x9fc20585d10a36)) (q (w 0x5c1258018802f 0x54c246849302b2 0x2a44255827f028e 0x1b6c00983a10f3a) (w 0x1ef43e087bf075a 0x2c00283a90f16 0x13c001800700c6 0x1443e540058012))) (q (q (w 0x14004800300ba 0x5140024007809e 0xc00387bf0f7a 0x1f42002c009009e) (w 0xc4c36b40078012 0x4e07080048017 0xeda00bca9b0009 0x1141c2800504a6)) (q (w 0x6600980170006 0xc4c08183130f0d 0x14009800b0782 0x12005c019002e) (w 0xe9c002c00b02c6 0x9a005c6e5004e 0x2e002800b074a 0xe9400240138d22))))) (q (q (q (q (w 0x36400540138026 0x15c2005c0130e2a 0x20dc219861b004a 0xc7c401836d01ce) (w 0xa4c00a869f03d2 0x1420d827f1386 0x12ac02a848f0a26 0xb740ca8ab30846)) (q (w 0x2a009c00b062e 0x1200ac72101da 0x1e9a00bc0150762 0x2c002808b0022) (w 0x24553800a8023 0x161df80048033 0x6400280130dbd 0x5400b80030022))) (q (q (w 0x14070800a800b 0x11c007800c800b 0x143f78067005a 0x158c021400b80b2) (w 0x2c38083e10f8a 0x19404580050fde 0x4b401787a70dca 0x35c20f400b8d22)) (q (w 0x36002836507ba 0x3432585a107f9 0x18a4304803a801b 0x3621180d9001a) (w 0x2e0058a230211 0x1edc00583a70f89 0x2e54d86910dca 0x289a007c00506f5)))) (q (q (q (w 0x24415a8643117a 0x3bc16082c30992 0x461eb83e501ce 0xc241c883310af9) (w 0x22f43238091083e 0xf5c00885ed0be2 0x39c077836507ca 0x2c1d680268023)) (q (w 0x3c00286e90027 0x5604e800a801f 0x2c00a83b903dd 0x4c1898162802b) (w 0x4e00583bf002a 0x1b1a00ac00b03d6 0x158436d83e10062 0x19409683a50a3a))) (q (q (w 0x149c0d040178016 0x2c0078015002e 0x24c403f40198026 0x9c14e83d907d2) (w 0x1b6c32783a50cb6 0x6436a83df0676 0x1b8400a8017091e 0x3c00986df0dba)) (q (w 0x24002800b0006 0x3c1d08742801f 0xb44f740138016 0x4c44e800e802b) (w 0x5600a800a8027 0x1941d48573001d 0x3200bc00b0026 0x1fa43ef87d50d16))))))) (q (q (q (q (q (w 0xea4045800f0006 0x5c005801300ca 0x3200cc009000a 0x1f743e987e50bea) (w 0x1baa006c0090116 0x200c3f9804b00e6 0x192c32085f30b42 0xdc1f981b7083e)) (q (w 0x544f780390496 0x3c0018365001a 0x5c00980650752 0xf7c004800b0032) (w 0x3c00580890026 0xf2005c00f0e86 0x24005800d81c2 0x2c00683b6801f))) (q (q (w 0x361db82670012 0xec43ca4013875e 0xedc44e800d0026 0x1b8400886c6801b) (w 0xee40e580270dba 0x4b401780490742 0xf2008c009001a 0x2400587c51536)) (q (w 0x2401e80348027 0x4c00ac0e10016 0xf43e240118022 0x23b2009c00b0012) (w 0x1c4b3867d0be6 0x2c3e2836503ca 0x82003c00d0022 0x204c25684af0f6a)))) (q (q (q (w 0x694339882d024e 0x123c4b3842302aa 0x79436e86e10dbe 0x1b6c004800b06ca) (w 0x3400380030772 0x5400340118022 0xfc30840078022 0xabc02b87cf07aa)) (q (w 0x2743d4806d091e 0x79400780331102 0x28c21187ab0f46 0x59c3ce83650f3e) (w 0xbc400387a70006 0x14004800b001a 0xbd44fd87a6800b 0x1eda003c7a7000a))) (q (q (w 0x1400380e1073a 0x3618c80078f4e 0x1c00283a50d79 0xec44734011801a) (w 0x1c0068011071e 0x21e43724005800a 0x55a003ca9b0026 0x17c41e988bd0c8e)) (q (w 0x26a401583dd0bda 0x141b281e50562 0x1f84390800d8016 0x1c3e280090fa2) (w 0x49c0e240079536 0x20b425784ad0336 0x2c247842302aa 0x68c3464011800a))))) (q (q (q (q (w 0xdc421180110f6a 0x14005848f03ca 0x1a403a80068023 0x1b7a009c3ad000f) (w 0xe3c001803d0036 0x1c08880090016 0x3436440158026 0xe3c01e86dd0dc2)) (q (w 0x205a006c00b0012 0x245419d877b0996 0x16e42e088030cb6 0x16c0aa816f0b76) (w 0x1ef436d87bf03ca 0x3400480050016 0x1c00980150006 0x1e2006c007074a))) (q (q (w 0x2a9c3d740138aba 0x42004c009001a 0x19400080ed0e3a 0x60028009001a) (w 0x3c01386e10021 0x3e002800d00ca 0x3c3e080110f59 0x2400680650002)) (q (w 0x340018013000a 0x340314001800e 0x4423f882c801f 0x7942118155001e) (w 0x240068065091e 0x802002c00b000a 0xc0028001077e 0xf000e)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h11 h16 h27 h28 h32 h33 h44 h46 h52 h56 h58 h59 h64 h79 h108 h122 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752832 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u121 Z1271 121),Z2391,Z3652⟩,⟨Z300,(R u32 Z1561 32),(R u37 (R u21 Z2719 21) 37),Z3835⟩,⟨(R Z644 u5 5),(R (R Z1844 u44 44) u52 52),(R u121 Z3027 121),(R Z3958 u60 60)⟩,⟨Z1040,(R u121 Z2109 121),Z3331,Z4088⟩⟩,⟨⟨(R u1 Z43 1),(R Z1338 u122 122),Z2488,Z3710⟩,⟨Z469,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2798,Z3883⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1908 37),(R u121 Z3138 121),(R (R Z3978 u60 60) u79 79)⟩,⟨(R u21 Z1081 21),(R u108 Z2252 108),Z3439,Z4117⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1484 85),(R Z2592 u122 122),Z3759⟩,⟨Z495,Z1754,Z2850,(R Z3915 u60 60)⟩,⟨Z925,(R u37 Z1972 37),Z3231,(R Z4012 u60 60)⟩,⟨(R u21 Z1142 21),(R u108 Z2269 108),Z3514,Z4135⟩⟩,⟨⟨Z164,Z1532,Z2645,Z3789⟩,⟨(R u27 (R u11 Z522 11) 27),(R Z1788 u33 33),(R u57 Z2925 57),Z3934⟩,⟨Z972,Z2024,Z3291,Z4033⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u46 Z2342 46),Z3578,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1294,Z2401,Z3658⟩,⟨Z402,Z1569,(R u101 (R u85 Z2745 85) 101),Z3866⟩,⟨(R Z692 u16 16),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z3039 121),(R Z3962 u79 79)⟩,⟨(R u85 Z1060 85),(R (R Z2141 u44 44) u58 58),Z3339,Z4104⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2541,Z3716⟩,⟨Z473,(R u101 (R u65 Z1704 65) 101),Z2806,Z3895⟩,⟨Z897,(R u101 Z1932 101),(R u46 Z3178 46),Z3984⟩,⟨(R u85 Z1104 85),(R u108 Z2257 108),Z3460,Z4122⟩⟩,⟨⟨(R Z139 u75 75),(R u85 Z1493 85),(R (R Z2616 u52 52) u59 59),Z3763⟩,⟨Z501,Z1760,(R Z2856 u120 120),(R Z3919 u79 79)⟩,⟨Z932,(R u101 Z1987 101),(R (R Z3236 u59 59) u64 64),Z4017⟩,⟨(R u85 Z1159 85),(R u37 Z2287 37),Z3524,Z4140⟩⟩,⟨⟨Z181,Z1544,Z2681,Z3817⟩,⟨(R u27 (R u11 Z529 11) 27),Z1801,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3939⟩,⟨Z995,(R u56 Z2030 56),(R (R Z3314 u96 96) u120 120),Z4040⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u46 Z2346 46),Z3614,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1311 u28 28) u58 58),Z2411,Z3665⟩,⟨(R u11 (R u1 Z408 1) 11),(R (R (R Z1602 u79 79) u91 91) u96 96),(R u56 Z2765 56),Z3875⟩,⟨Z814,(R u101 Z1892 101),Z3105,(R Z3969 u79 79)⟩,⟨(R u85 Z1065 85),(R u11 Z2188 11),Z3412,Z4108⟩⟩,⟨⟨(R u65 Z69 65),Z1440,(R (R Z2562 u52 52) u58 58),Z3722⟩,⟨Z477,Z1726,(R u56 Z2814 56),Z3901⟩,⟨Z903,(R u101 Z1941 101),Z3199,Z3997⟩,⟨(R u85 Z1109 85),(R u108 Z2261 108),Z3495,Z4126⟩⟩,⟨⟨Z151,(R u32 Z1504 32),Z2632,Z3776⟩,⟨(R u11 Z513 11),Z1770,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3923⟩,⟨Z943,(R u101 Z1998 101),Z3245,Z4024⟩,⟨(R u85 Z1170 85),(R Z2325 u110 110),Z3566,(R Z4145 u60 60)⟩⟩,⟨⟨Z187,(R Z1550 u96 96),Z2688,Z3826⟩,⟨(R u11 Z534 11),Z1818,(R u121 Z2939 121),Z3949⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2067 57),Z3319,Z4045⟩,⟨(R (R Z1232 u96 96) u120 120),(R u46 Z2354 46),Z3618,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1325,(R Z2430 u79 79),Z3680⟩,⟨Z460,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2770,Z3879⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),(R u57 Z3117 57),(R Z3973 u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u108 Z2204 108),Z3433,Z4113⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1456 21),Z2586,Z3747⟩,⟨Z481,Z1732,Z2824,Z3908⟩,⟨Z920,(R u37 Z1961 37),(R (R Z3209 u110 110) u122 122),Z4004⟩,⟨(R u21 Z1130 21),(R u108 Z2265 108),Z3508,Z4131⟩⟩,⟨⟨Z160,(R u32 Z1513 32),Z2641,Z3783⟩,⟨(R u27 (R u11 Z518 11) 27),Z1782,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3930⟩,⟨(R u27 Z954 27),(R u56 Z2017 56),Z3260,Z4028⟩,⟨(R u32 Z1190 32),(R u46 Z2335 46),Z3572,Z4149⟩⟩,⟨⟨Z287,(R u32 Z1557 32),(R Z2699 u120 120),Z3830⟩,⟨(R u108 Z610 108),(R (R Z1839 u44 44) u52 52),(R u121 Z2943 121),Z3953⟩,⟨Z1036,(R u121 Z2096 121),Z3325,Z4080⟩,⟨(R u57 Z1245 57),Z2387,Z3635,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1280 121),Z2392,Z3653⟩,⟨(R (R Z352 u69 69) u79 79),(R u32 Z1562 32),(R u37 (R u21 Z2720 21) 37),Z3841⟩,⟨Z651,Z1867,(R u121 Z3028 121),Z3959⟩,⟨Z1041,Z2112,Z3333,(R Z4098 u60 60)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1339 u122 122),(R u57 Z2490 57),Z3712⟩,⟨Z470,(R u101 (R u65 Z1692 65) 101),Z2799,Z3884⟩,⟨Z883,(R u46 (R u37 Z1910 37) 46),(R u121 Z3143 121),(R Z3979 u79 79)⟩,⟨(R u21 Z1083 21),(R u108 Z2253 108),Z3447,Z4118⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1487 85),Z2594,Z3760⟩,⟨Z496,Z1755,Z2851,Z3916⟩,⟨Z927,(R u37 Z1974 37),(R (R Z3232 u59 59) u64 64),Z4013⟩,⟨(R u21 Z1144 21),(R u108 Z2271 108),Z3515,Z4136⟩⟩,⟨⟨Z175,Z1533,Z2675,Z3791⟩,⟨(R u27 (R u11 Z524 11) 27),(R Z1791 u33 33),(R u57 Z2926 57),Z3935⟩,⟨(R Z983 u91 91),(R u56 Z2025 56),Z3293,Z4037⟩,⟨(R u32 Z1199 32),(R u46 Z2343 46),Z3579,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1296,Z2404,Z3660⟩,⟨Z404,(R u27 Z1571 27),(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨(R Z722 u110 110),(R u101 Z1889 101),(R u108 Z3095 108),(R Z3963 u79 79)⟩,⟨(R u85 Z1061 85),(R u108 Z2158 108),Z3341,Z4105⟩⟩,⟨⟨(R u65 Z65 65),Z1434,Z2547,Z3718⟩,⟨Z474,Z1712,(R u56 Z2811 56),(R Z3897 u79 79)⟩,⟨Z898,(R u101 Z1934 101),(R (R Z3180 u58 58) u64 64),Z3992⟩,⟨(R u85 Z1106 85),(R u108 Z2258 108),Z3467,Z4123⟩⟩,⟨⟨Z141,Z1500,(R (R Z2618 u52 52) u59 59),Z3764⟩,⟨Z502,Z1761,(R u56 Z2862 56),Z3920⟩,⟨Z934,(R u101 Z1995 101),(R Z3237 u59 59),Z4021⟩,⟨(R u85 Z1166 85),(R u37 Z2290 37),Z3525,Z4141⟩⟩,⟨⟨Z183,Z1545,Z2682,Z3823⟩,⟨(R u11 Z530 11),Z1808,(R u121 Z2935 121),(R Z3940 u79 79)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u56 Z2031 56),(R (R Z3315 u96 96) u120 120),Z4041⟩,⟨Z1214,(R u46 Z2347 46),Z3615,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1312 u28 28) u58 58),Z2414,Z3666⟩,⟨(R u11 (R u1 Z417 1) 11),(R (R (R Z1604 u79 79) u91 91) u96 96),(R u56 Z2766 56),Z3876⟩,⟨Z816,(R u101 Z1894 101),(R u57 Z3106 57),(R Z3970 u79 79)⟩,⟨(R u85 Z1066 85),(R (R Z2191 u44 44) u59 59),Z3417,Z4109⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1441 u91 91) u96 96),(R (R Z2563 u52 52) u58 58),Z3724⟩,⟨Z478,Z1727,(R u56 Z2815 56),Z3905⟩,⟨Z904,Z1958,(R (R Z3205 u110 110) u122 122),Z3998⟩,⟨(R u85 Z1111 85),(R u108 Z2262 108),Z3500,Z4127⟩⟩,⟨⟨Z155,Z1507,Z2633,Z3778⟩,⟨(R u27 (R u11 Z515 11) 27),Z1771,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3927⟩,⟨(R u27 Z944 27),(R u101 Z2000 101),Z3246,Z4025⟩,⟨Z1182,(R u46 Z2330 46),Z3568,Z4146⟩⟩,⟨⟨Z189,Z1553,Z2689,Z3827⟩,⟨Z565,Z1819,(R u121 Z2940 121),Z3950⟩,⟨Z1017,(R u57 Z2074 57),Z3321,(R Z4047 u60 60)⟩,⟨Z1235,Z2382,Z3619,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1331,Z2435,Z3690⟩,⟨Z463,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2778,Z3880⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1901 101),(R u57 Z3118 57),(R Z3974 u79 79)⟩,⟨Z1076,(R Z2222 u75 75),Z3434,Z4114⟩⟩,⟨⟨(R u11 (R u1 Z99 1) 11),Z1470,(R Z2588 u122 122),Z3752⟩,⟨Z484,(R Z1735 u33 33),Z2826,Z3909⟩,⟨Z922,(R u37 Z1969 37),(R (R Z3210 u110 110) u122 122),Z4007⟩,⟨(R u21 Z1131 21),(R u108 Z2266 108),Z3509,Z4132⟩⟩,⟨⟨Z161,(R u32 Z1514 32),Z2642,Z3784⟩,⟨(R u11 Z519 11),Z1783,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3931⟩,⟨(R u27 Z956 27),(R u56 Z2019 56),Z3261,Z4029⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u46 Z2336 46),Z3574,(R Z4151 u60 60)⟩⟩,⟨⟨Z288,(R u32 (R u27 Z1558 27) 32),Z2700,Z3831⟩,⟨(R u108 Z611 108),(R Z1840 u44 44),(R u121 Z2944 121),Z3954⟩,⟨Z1037,(R u121 Z2100 121),Z3326,Z4082⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2388,Z3644,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1282 u91 91),Z2394,Z3654⟩,⟨Z400,(R u32 Z1563 32),(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨Z671,(R u37 Z1873 37),(R u121 Z3036 121),Z3960⟩,⟨(R u21 Z1044 21),Z2117,Z3335,Z4102⟩⟩,⟨⟨(R u1 Z45 1),(R Z1340 u122 122),(R Z2511 u33 33),Z3713⟩,⟨Z471,(R u101 (R u65 Z1698 65) 101),(R Z2802 u120 120),Z3885⟩,⟨Z894,(R u37 Z1911 37),(R u121 Z3144 121),(R Z3980 u79 79)⟩,⟨(R u21 Z1085 21),(R u108 Z2255 108),Z3449,Z4119⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1488 85),Z2613,Z3761⟩,⟨Z497,Z1757,(R Z2853 u120 120),Z3917⟩,⟨Z930,Z1983,(R (R Z3233 u59 59) u64 64),Z4014⟩,⟨(R u85 Z1156 85),(R u46 (R u37 Z2278 37) 46),Z3519,(R Z4138 u60 60)⟩⟩,⟨⟨Z177,Z1536,Z2676,Z3792⟩,⟨(R u11 Z525 11),Z1797,(R u57 Z2927 57),(R Z3937 u60 60)⟩,⟨(R Z988 u91 91),(R u56 Z2028 56),Z3296,Z4038⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u46 Z2344 46),Z3591,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1305,Z2406,Z3661⟩,⟨Z405,(R u27 Z1572 27),Z2753,Z3873⟩,⟨(R Z723 u110 110),(R u101 Z1890 101),(R u108 Z3097 108),(R Z3964 u79 79)⟩,⟨(R u85 Z1062 85),(R (R Z2168 u110 110) u122 122),Z3351,Z4106⟩⟩,⟨⟨(R u65 Z67 65),Z1435,Z2548,Z3719⟩,⟨Z475,Z1723,(R u56 Z2812 56),Z3899⟩,⟨Z899,(R u101 Z1937 101),Z3186,Z3994⟩,⟨(R u85 Z1107 85),(R u108 Z2259 108),Z3488,Z4124⟩⟩,⟨⟨Z149,(R u32 Z1501 32),(R (R Z2619 u52 52) u59 59),Z3774⟩,⟨Z504,Z1763,(R u56 Z2863 56),Z3921⟩,⟨Z936,(R u101 Z1996 101),Z3239,Z4022⟩,⟨(R u85 Z1167 85),(R u37 Z2291 37),Z3563,Z4142⟩⟩,⟨⟨Z184,Z1546,Z2683,Z3824⟩,⟨(R u27 (R u11 Z531 11) 27),Z1811,(R u121 Z2936 121),Z3943⟩,⟨(R (R Z1013 u28 28) u52 52),Z2033,Z3317,Z4042⟩,⟨Z1220,(R u46 Z2348 46),Z3616,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1314 u28 28) u58 58),Z2420,Z3668⟩,⟨(R u65 Z449 65),(R u32 Z1608 32),(R u56 Z2767 56),Z3877⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R u57 Z3111 57),(R Z3971 u79 79)⟩,⟨(R u85 Z1068 85),(R u108 Z2198 108),Z3427,(R Z4111 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1449 21),(R (R Z2565 u52 52) u58 58),Z3742⟩,⟨Z479,Z1728,(R u56 Z2816 56),Z3906⟩,⟨Z906,(R u37 Z1959 37),(R Z3206 u122 122),Z4000⟩,⟨Z1128,(R u108 Z2263 108),Z3505,Z4128⟩⟩,⟨⟨Z156,(R u32 Z1511 32),Z2636,Z3780⟩,⟨(R u11 Z516 11),Z1773,(R u56 (R Z2882 u52 52) 56),Z3928⟩,⟨(R u27 Z945 27),Z2011,Z3258,Z4026⟩,⟨(R u32 Z1187 32),(R u46 Z2332 46),Z3569,Z4147⟩⟩,⟨⟨Z191,(R u32 (R u27 Z1554 27) 32),Z2693,Z3828⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1825,(R u121 Z2941 121),Z3951⟩,⟨Z1020,(R u57 Z2076 57),Z3322,Z4048⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2383,Z3620,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1336 u122 122),(R u46 Z2437 46),Z3707⟩,⟨Z465,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2796,Z3881⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),(R Z3975 u79 79)⟩,⟨(R u21 Z1077 21),(R u108 Z2250 108),Z3436,Z4115⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R u85 Z1475 85),(R Z2589 u122 122),Z3756⟩,⟨Z488,(R Z1737 u33 33),Z2832,Z3910⟩,⟨Z923,(R u37 Z1970 37),Z3211,Z4008⟩,⟨(R u21 Z1133 21),(R u108 Z2267 108),Z3510,Z4133⟩⟩,⟨⟨Z162,(R u32 Z1515 32),Z2643,Z3786⟩,⟨(R u27 (R u11 Z520 11) 27),Z1785,(R u57 Z2923 57),Z3932⟩,⟨Z959,Z2022,Z3262,(R Z4031 u60 60)⟩,⟨(R u32 Z1193 32),(R u46 Z2340 46),Z3575,Z4152⟩⟩,⟨⟨(R Z296 u69 69),(R u32 (R u27 Z1559 27) 32),(R u37 (R u21 Z2710 21) 37),Z3832⟩,⟨(R Z612 u75 75),(R (R Z1842 u44 44) u52 52),(R (R u121 Z2945 121) u122 122),Z3955⟩,⟨Z1038,(R u121 Z2102 121),Z3327,Z4084⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2389,Z3645,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1288,Z2399,Z3656⟩,⟨Z401,(R u27 Z1566 27),(R u101 (R u85 Z2742 85) 101),Z3861⟩,⟨(R u46 Z678 46),(R u37 Z1879 37),(R u121 Z3037 121),(R Z3961 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u46 Z2135 46),Z3337,Z4103⟩⟩,⟨⟨(R u65 Z63 65),(R u27 (R u11 Z1358 11) 27),(R u121 Z2516 121),Z3715⟩,⟨Z472,(R u101 (R u65 Z1703 65) 101),(R Z2803 u120 120),Z3886⟩,⟨Z896,(R u46 (R u37 Z1913 37) 46),Z3158,Z3982⟩,⟨(R u85 Z1103 85),(R u108 Z2256 108),Z3452,(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1490 85),(R (R Z2615 u52 52) u59 59),Z3762⟩,⟨Z499,Z1758,(R Z2855 u120 120),Z3918⟩,⟨Z931,(R u101 Z1985 101),(R (R Z3234 u59 59) u64 64),Z4016⟩,⟨(R u85 Z1158 85),(R u46 (R u37 Z2284 37) 46),Z3521,Z4139⟩⟩,⟨⟨Z179,Z1543,Z2677,Z3816⟩,⟨(R u27 (R u11 Z528 11) 27),Z1799,(R u57 Z2928 57),Z3938⟩,⟨Z989,Z2029,Z3302,Z4039⟩,⟨(R u56 Z1201 56),(R u46 Z2345 46),Z3613,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1310 u28 28) u58 58),Z2408,Z3663⟩,⟨Z406,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u56 Z2764 56),Z3874⟩,⟨(R Z748 u16 16),(R u101 Z1891 101),(R Z3100 u122 122),(R Z3968 u79 79)⟩,⟨(R u85 Z1064 85),Z2170,Z3352,Z4107⟩⟩,⟨⟨(R u65 Z68 65),Z1436,Z2560,Z3721⟩,⟨Z476,Z1724,(R u56 Z2813 56),Z3900⟩,⟨Z901,(R u101 Z1938 101),Z3188,Z3996⟩,⟨(R u85 Z1108 85),(R u108 Z2260 108),Z3491,Z4125⟩⟩,⟨⟨Z150,(R u32 Z1503 32),Z2630,Z3775⟩,⟨Z505,Z1765,(R u56 Z2875 56),Z3922⟩,⟨(R u27 Z941 27),(R u101 Z1997 101),Z3242,Z4023⟩,⟨(R u85 Z1168 85),(R u101 Z2313 101),Z3564,Z4143⟩⟩,⟨⟨Z186,(R Z1547 u96 96),Z2687,Z3825⟩,⟨(R u27 (R u11 Z532 11) 27),Z1813,(R u121 Z2938 121),Z3944⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2058 u120 120),Z3318,Z4044⟩,⟨(R (R Z1230 u96 96) u120 120),(R u46 Z2353 46),Z3617,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z1316,Z2425,Z3670⟩,⟨Z459,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u56 Z2768 56),Z3878⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R u57 Z3112 57),(R Z3972 u79 79)⟩,⟨(R u85 Z1069 85),(R u108 Z2201 108),Z3432,Z4112⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u21 Z1452 21),(R (R Z2567 u52 52) u58 58),Z3746⟩,⟨Z480,Z1729,Z2823,Z3907⟩,⟨Z908,(R u37 Z1960 37),(R (R Z3207 u110 110) u122 122),Z4002⟩,⟨Z1129,(R u108 Z2264 108),Z3506,(R Z4130 u60 60)⟩⟩,⟨⟨Z157,(R u32 Z1512 32),Z2639,Z3782⟩,⟨(R u11 Z517 11),Z1774,(R (R u56 Z2883 56) u64 64),Z3929⟩,⟨Z946,Z2016,Z3259,Z4027⟩,⟨Z1188,(R u46 Z2333 46),Z3570,Z4148⟩⟩,⟨⟨Z284,(R u32 Z1556 32),(R Z2696 u120 120),Z3829⟩,⟨(R u108 Z606 108),Z1831,(R u121 Z2942 121),Z3952⟩,⟨Z1027,(R u121 Z2093 121),Z3323,Z4049⟩,⟨(R u57 Z1242 57),Z2385,Z3632,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1337 u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3708⟩,⟨Z466,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2797,Z3882⟩,⟨(R u85 (R u65 Z873 65) 85),(R u46 (R u37 Z1907 37) 46),(R u121 Z3137 121),(R Z3976 u79 79)⟩,⟨(R u21 Z1078 21),(R u108 Z2251 108),Z3437,Z4116⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R u85 Z1482 85),(R Z2591 u122 122),Z3758⟩,⟨Z491,Z1750,Z2849,Z3912⟩,⟨Z924,(R u37 Z1971 37),Z3225,(R Z4011 u60 60)⟩,⟨(R u21 Z1140 21),(R u108 Z2268 108),Z3512,Z4134⟩⟩,⟨⟨Z163,Z1518,Z2644,Z3787⟩,⟨(R u11 Z521 11),(R Z1787 u33 33),(R u57 Z2924 57),Z3933⟩,⟨Z969,(R u56 Z2023 56),Z3263,Z4032⟩,⟨Z1194,(R u46 Z2341 46),Z3577,Z4153⟩⟩,⟨⟨(R Z298 u69 69),(R u32 (R u27 Z1560 27) 32),(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨(R Z643 u5 5),(R (R Z1843 u44 44) u52 52),(R u121 Z3026 121),Z3956⟩,⟨Z1039,(R u121 Z2106 121),Z3328,Z4086⟩,⟨(R u121 Z1268 121),Z2390,Z3651,(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
