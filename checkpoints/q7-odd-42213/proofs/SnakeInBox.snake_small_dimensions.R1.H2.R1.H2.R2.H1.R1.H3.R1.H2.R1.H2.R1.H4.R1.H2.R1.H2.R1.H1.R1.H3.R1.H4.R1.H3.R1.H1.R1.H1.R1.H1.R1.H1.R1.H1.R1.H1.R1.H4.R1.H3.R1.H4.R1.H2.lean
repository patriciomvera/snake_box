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
private def s2752832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125359358771296) (lf 57349) (lf 57349)) (lf 15906218149) (lf 5436416017) (lf 2072701)) (node (lf 110512261177481) (lf 846777897163456660) (lf 1126021967331868826) (lf 3309863)) (node (lf 204807) (lf 8523341855) (lf 130307766132901) (lf 13087408144)) (node (lf 125906229436549) (lf 1646665) (lf 7449927759) (lf 15302156388))) (node (node (node (lf 1409359877) (lf 16643981419) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 14295916691) (lf 69827176546366)) (node (lf 7674638256168252850312) (lf 4094124083) (lf 12839366270349736509468) (lf 3293509)) (node (lf 828750302635262088) (lf 1614019) (lf 128108608413863) (lf 117657945423896)) (node (lf 127004935774343) (lf 1679555) (lf 7449976881) (lf 136350717116456))) (node (node (lf 319495) (lf 3288702993) (lf 15101255893) (lf 141304291885280)) (node (lf 15944596496389) (lf 4094124061) (lf 52232641437727) (lf 3244381)) (node (lf 6375858207) (lf 125907840344261) (lf 136904835899593) (lf 117658213859356)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 2023635) (lf 14362894422))) (node (node (lf 40134925950981) (lf 12148170899) (lf 16711950537) (lf 3293449)) (node (lf 117110136283283) (lf 103915996946589) (lf 17248821457) (lf 3342701)) (node (lf 55528357437477) (lf 56630687948871) (lf 8389501029) (lf 15033171998)) (node (lf 1532079) (lf 14027448519) (lf 17249018089) (lf 123159530176596)))) (node (node (node (node (lf 1106053) (lf 136354475212896) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 123709085573265) (lf 68727664902204)) (node (lf 95118293082253) (lf 516135) (lf 8389353557) (lf 3244331)) (node (lf 5838725139) (lf 8523341855) (lf 1044961022799544484) (lf 123154966773776)) (node (lf 1368103) (lf 40136872591368) (lf 7449731119) (lf 16644333688))) (node (node (node (lf 4630683653) (lf 17047576702) (lf 4630683653) (lf 4630683653)) (lf 12819226767) (lf 8043744303020015894674) (lf 141304358887647)) (node (lf 221203) (lf 4501284810151336230938) (lf 53332690034775) (lf 3260743)) (node (lf 102265051635858) (lf 1613893) (lf 131407143297191) (lf 10201423896)) (node (lf 26940786663461) (lf 1794255) (lf 7382859824) (lf 109963242962996))) (node (node (lf 13355786375) (lf 3288670225) (lf 15101255881) (lf 3187075)) (node (lf 46730922074117) (lf 4094074925) (lf 105785658228184424664121374) (lf 3211615)) (node (lf 123705863905425) (lf 125907840311429) (lf 1117020816129425608) (lf 10469859356)) (node (lf 8560118009301034123400) (lf 1062963875027648652) (lf 2056371) (lf 1597547))) (node (node (lf 40134926082057) (lf 33538661834789) (lf 1117015867253227720) (lf 3293461)) (node (lf 99516071190661) (lf 851282596235411612) (lf 13060772241828668530722) (lf 3342703)) (node (lf 29140078338053) (lf 12027736546106405347334) (lf 8389500973) (lf 1925150)) (node (lf 3288703013) (lf 13893165199) (lf 8523849851) (lf 15772319828)))) (node (node (node (node (lf 1204359) (lf 15301697636) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 1728595) (lf 140754468946156)) (node (lf 918828892453707908) (lf 136901614280857) (lf 8389402709) (lf 3195197)) (node (lf 712711) (lf 17047216302) (lf 61029808365607) (lf 85772107743256)) (node (lf 2751782919) (lf 15638012103) (lf 110621361574202983892762670) (lf 13087604776))) (node (node (lf 11074117765) (lf 3288719401) (lf 46734747664404) (lf 9445881521099733975230)) (node (lf 14161240211) (lf 12819325107) (lf 69825498701911) (lf 3195211)) (node (lf 270231922305826828) (lf 46734143692805) (lf 9076843046387410583718) (lf 139648178307096)) (node (lf 26391030841352) (lf 1679437) (lf 1007699) (lf 125356405981236))) (node (node (lf 891803995215036551) (lf 97318457409680) (lf 14430052505) (lf 3260675)) (node (lf 46732801187861) (lf 8389107757) (lf 140202833862863) (lf 3318163)) (node (lf 417827) (lf 8412670172895966150788) (lf 893035) (lf 286750)) (node (lf 876589) (lf 7449747535) (lf 1126035161941164210) (lf 123158724870216))) (node (node (lf 84122371432583) (lf 32988906012708) (lf 1117015867118911640) (lf 3277083)) (node (lf 117110136283269) (lf 516155) (lf 59930162520101) (lf 3277179)) (node (lf 88255274378863047984037892) (lf 127008023060679) (lf 139104127590605) (lf 11275624488)) (node (lf 3020201997) (lf 53331750412361) (lf 8523833403) (lf 123159664394326)))) (node (node (node (node (lf 1597587) (lf 15435915366) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 6107619411) (lf 140754468831420)) (node (lf 6493974569610265067656) (lf 136351858458776) (lf 8389402653) (lf 3350935)) (node (lf 10268876937) (lf 507964) (lf 60480052543526) (lf 98966247473176)) (node (lf 6912532487) (lf 876623) (lf 140203773255855) (lf 123156577386536))) (node (node (lf 1105927) (lf 401455) (lf 51682885648454) (lf 141304359002361)) (node (lf 46730922074131) (lf 16845856923) (lf 69825498701855) (lf 3342667)) (node (lf 846764701413228692) (lf 55531042021381) (lf 128108608659657) (lf 98966515908636)) (node (lf 101716705222823) (lf 630853) (lf 679987) (lf 138550545711156))) (node (node (lf 40134925950983) (lf 3557187603) (lf 15101239449) (lf 3350935)) (node (lf 83418980840616371454885892) (lf 95509714816837451367415836) (lf 1843297) (lf 3309923)) (node (lf 1466531) (lf 43435608825863) (lf 1941739) (lf 1597470)) (node (lf 1433773) (lf 7449862223) (lf 17114783975) (lf 136352864600136))) (node (node (lf 84122371432581) (lf 846777897163571364) (lf 1007707) (lf 3309861)) (node (lf 5838675987) (lf 516127) (lf 59380406698020) (lf 9663922192)) (node (lf 99517145063557) (lf 118211393151111) (lf 1067481769849749676) (lf 14228414548)) (node (lf 12685025453) (lf 5436448841) (lf 16980598971) (lf 15772336214))))) (node (node (node (node (node (lf 155653) (lf 126458870415456) (lf 155653) (lf 155653)) (lf 15906349229) (lf 6510223377) (lf 8389615725)) (node (lf 110512261243017) (lf 4228276263) (lf 6510305365) (lf 3326247)) (node (lf 5838675975) (lf 8523341883) (lf 130307497435301) (lf 109960827043856)) (node (lf 6641602578041397330052) (lf 40136939708425) (lf 7449927727) (lf 15436374118))) (node (node (node (lf 2483101701) (lf 16912449643) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 14698602707) (lf 69827176415294)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 12839492374438240419868) (lf 3342661)) (node (lf 10404369013426501148690) (lf 1630403) (lf 131407143526599) (lf 123155503644696)) (node (lf 783718705347707014) (lf 1794253) (lf 7449747505) (lf 138549740404776))) (node (node (lf 581639) (lf 401453) (lf 14430150857) (lf 141304291852512)) (node (lf 29139004497941) (lf 8389107771) (lf 69825364418591) (lf 3277149)) (node (lf 88521223381137) (lf 125908377215173) (lf 136904835899561) (lf 123155772080156)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 2023603) (lf 15033983072))) (node (node (lf 22541666230281) (lf 12550824083) (lf 15101141145) (lf 3326217)) (node (lf 86321931657349) (lf 139100905971885) (lf 1153045214564843680) (lf 3211631)) (node (lf 29139809902597) (lf 56630151012359) (lf 7315693645) (lf 15301640222)) (node (lf 1532067) (lf 16040730831) (lf 17249018041) (lf 125358553464916)))) (node (node (node (node (lf 1204357) (lf 138553498501216) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 114912724066449) (lf 141304224768237)) (node (lf 112710479126669) (lf 4161159206) (lf 6107602973) (lf 3260715)) (node (lf 712723) (lf 69823216607263) (lf 1062975421309026468) (lf 125353990062096)) (node (lf 3154452519) (lf 43985364631560) (lf 69826438291535) (lf 16912769148))) (node (node (node (lf 4630814725) (lf 138555109113976) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 1744981) (lf 141304358887615)) (node (lf 417811) (lf 12819341499) (lf 69825498701915) (lf 3293511)) (node (lf 119859250946194) (lf 46734412161093) (lf 9076870068535266394310) (lf 15771828248)) (node (lf 22542605918217) (lf 1925327) (lf 7382630448) (lf 116560312827956))) (node (node (lf 11208351879) (lf 401425) (lf 16711950551) (lf 3195139)) (node (lf 46732801155093) (lf 4094074909) (lf 105785658223678075989245982) (lf 3244383)) (node (lf 123156108116120) (lf 125908377182341) (lf 1049465172316979368) (lf 136349911810076)) (node (lf 8560118009301034107016) (lf 1695823) (lf 1859795) (lf 17047249022))) (node (node (lf 79790579942186610048679940) (lf 33538661834773) (lf 1008923978503880856) (lf 3326229)) (node (lf 117110136316053) (lf 1135011022429913260) (lf 15504023779) (lf 3252619)) (node (lf 55528894341157) (lf 12027736550504854511622) (lf 68726792429645) (lf 16643981342)) (node (lf 4094042157) (lf 16040845519) (lf 8389615707) (lf 136353669906516)))) (node (node (node (node (lf 1335431) (lf 136354743648356) (lf 1335431) (lf 1335431)) (lf 3154436111) (lf 5839167571) (lf 1153060609606910140)) (node (lf 96216999387271) (lf 136901614182553) (lf 6510256157) (lf 3277117)) (node (lf 10256777031044749737990) (lf 4228358193) (lf 56631493189671) (lf 10200793112)) (node (lf 6912548903) (lf 8560226109437932765320) (lf 140203773452495) (lf 109962437656616))) (node (node (lf 13221601413) (lf 26941189333009) (lf 117112082825364) (lf 9445881521099197104318)) (node (lf 1220629) (lf 12819325083) (lf 53332690001951) (lf 3244363)) (node (lf 86322065875085) (lf 55530236715013) (lf 9076870068535266164902) (lf 10469228572)) (node (lf 26391030824968) (lf 5436448837) (lf 1007667) (lf 12080472116))) (node (node (lf 1122313) (lf 1466419) (lf 16711868569) (lf 3293443)) (node (lf 46732801122309) (lf 8389107741) (lf 140202699612375) (lf 3342687)) (node (lf 811043) (lf 1630279) (lf 909419) (lf 1335326)) (node (lf 483375) (lf 6375989319) (lf 17114800375) (lf 125357748158536))) (node (node (lf 92918464454791) (lf 32988906012692) (lf 1794139) (lf 3178789)) (node (lf 7822122132367603810436) (lf 4228341791) (lf 55531981545509) (lf 3309947)) (node (lf 88255274414894044026257412) (lf 118210990497927) (lf 139104127590573) (lf 12080930868)) (node (lf 7315234853) (lf 5436465225) (lf 114248139091603012690067514) (lf 125358687682646)))) (node (node (node (node (lf 873787397950718084) (lf 136354877866086) (lf 873787397950718084) (lf 873787397950718084)) (lf 4058562945784431820814) (lf 12470404365078758055954) (lf 2089087)) (node (lf 7674566190327676371080) (lf 136351858360472) (lf 8389304397) (lf 3178821)) (node (lf 12416393365) (lf 4161241136) (lf 56631426072614) (lf 13087473688)) (node (lf 88859811084653856798556166) (lf 876635) (lf 1076488969238724782) (lf 125355600674856))) (node (node (lf 73735) (lf 3288703017) (lf 14430134471) (lf 141304359002337)) (node (lf 29139004465171) (lf 9224227824150620029082) (lf 69825364451415) (lf 3244369)) (node (lf 846764701413228684) (lf 11953868503918762827780) (lf 128108608659625) (lf 13087506460)) (node (lf 101716705222821) (lf 7315497029) (lf 67076786634802) (lf 139650057355316))) (node (node (lf 40133315338245) (lf 483379) (lf 16711852233) (lf 3178761)) (node (lf 86321931657363) (lf 103916399665309) (lf 6510338129) (lf 3342691)) (node (lf 1859747) (lf 56630687899719) (lf 1958123) (lf 13422362654)) (node (lf 1417379) (lf 6375989263) (lf 17114783959) (lf 138551887888456))) (node (node (lf 92919001325701) (lf 846777897163571348) (lf 6376087635) (lf 3326245)) (node (lf 2080579591) (lf 1040447) (lf 55531914428452) (lf 10939924496)) (node (lf 125906229469349) (lf 127008023044231) (lf 1135037413930401964) (lf 14362001443)) (node (lf 15906250925) (lf 6510223437) (lf 17114816731) (lf 136353804124246))))) (node (node (node (node (node (lf 155655) (lf 15033262176) (lf 155655) (lf 155655)) (lf 15906218125) (lf 101553310987325458780586000) (lf 8389615677)) (node (lf 7379382255801213173892) (lf 516147) (lf 8389402715) (lf 3162411)) (node (lf 712729) (lf 69823216705567) (lf 1062977070778040516) (lf 116557896908816)) (node (lf 8412490009117514285188) (lf 44535120437257) (lf 8523735119) (lf 1335403))) (node (node (node (lf 4630585349) (lf 16913358972) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 14430134419) (lf 69826371108926)) (node (lf 1204243) (lf 4228341787) (lf 12839492371139302883356) (lf 3211591)) (node (lf 120407060603027) (lf 1728707) (lf 131407143526567) (lf 125354526933016)) (node (lf 1035923583015338118) (lf 1925325) (lf 7315529777) (lf 139649252048936))) (node (node (lf 4765048839) (lf 3288670225) (lf 16711868629) (lf 141304157634784)) (node (lf 46731190542357) (lf 33539064504349) (lf 69825364353055) (lf 3293533)) (node (lf 123705863938201) (lf 125907571875973) (lf 128108474212521) (lf 125354795368476)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 2056419) (lf 15302418532))) (node (node (lf 40133852274697) (lf 837768498751226002) (lf 16711950489) (lf 3178773)) (node (lf 99516339658901) (lf 139100905971869) (lf 1859683) (lf 3285391)) (node (lf 55528894308389) (lf 56630687883271) (lf 7315693613) (lf 15435874334)) (node (lf 1053944579064430754) (lf 14966972615) (lf 1153058410315186360) (lf 126458065109076)))) (node (node (node (node (lf 1335429) (lf 139653010145376) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 123709085556881) (lf 141304224768189)) (node (lf 112710479093893) (lf 101716973658265) (lf 8389353501) (lf 3309867)) (node (lf 253959) (lf 12819316910) (lf 1062977070777794724) (lf 138548129792016)) (node (lf 25841275035655) (lf 43985364615176) (lf 69826438291503) (lf 17046986878))) (node (node (node (lf 11074084997) (lf 139654620758136) (lf 11074084997) (lf 11074084997)) (lf 16040452239) (lf 5704933397) (lf 9445881521099734106334)) (node (lf 679955) (lf 12685107355) (lf 53332690034719) (lf 3342663)) (node (lf 1286173) (lf 55530505183301) (lf 9076870068535266394278) (lf 136349643374616)) (node (lf 26391030841380) (lf 1794243) (lf 7248412720) (lf 117659824472116))) (node (node (lf 13355835527) (lf 97318524493969) (lf 15101255833) (lf 3227907)) (node (lf 29139004465157) (lf 8389107765) (lf 140202833862875) (lf 3277151)) (node (lf 303139) (lf 7822338331541218279556) (lf 1117020816129196200) (lf 138548935098396)) (node (lf 385069) (lf 5436465223) (lf 1859763) (lf 116561655005256))) (node (node (lf 79791760533807327459983364) (lf 29140480991253) (lf 1117010369560772760) (lf 3277079)) (node (lf 99516339626117) (lf 1135011022429847708) (lf 1876069) (lf 3187075)) (node (lf 55528894275589) (lf 118211393167559) (lf 68726792429613) (lf 16912449566)) (node (lf 7315267629) (lf 16040714383) (lf 8389615675) (lf 138552693194836)))) (node (node (node (node (lf 1597575) (lf 138553766936676) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 6107603027) (lf 140754468946108)) (node (lf 113809185431687) (lf 101716906541208) (lf 8389402701) (lf 3309885)) (node (lf 1253401) (lf 4161241136) (lf 61029808136231) (lf 10939990040)) (node (lf 56627600613383) (lf 647245) (lf 140203773452463) (lf 116559507521576))) (node (node (lf 13221666949) (lf 3288719401) (lf 1761367) (lf 9445881518900173848766)) (node (lf 15944596496403) (lf 16845889723) (lf 69825498701903) (lf 3260747)) (node (lf 103914386137229) (lf 55531042086981) (lf 9076870067985174806694) (lf 10940022812)) (node (lf 101716168335525) (lf 663629) (lf 811091) (lf 15772057652))) (node (node (lf 22541666164743) (lf 434227) (lf 15101239497) (lf 3318163)) (node (lf 83417800140907063963435012) (lf 33538661785629) (lf 140202699579599) (lf 3162467)) (node (lf 1351843) (lf 47834058006599) (lf 876643) (lf 11274616862)) (node (lf 876603) (lf 7449731143) (lf 16712130791) (lf 126457259802696))) (node (node (lf 92919001325703) (lf 29140413874196) (lf 778331) (lf 3195173)) (node (lf 2080579603) (lf 8523341883) (lf 59930162274341) (lf 3342715)) (node (lf 99517413531813) (lf 127007083520135) (lf 130307497500845) (lf 1597603)) (node (lf 7315365933) (lf 6510223439) (lf 17114833147) (lf 126458199326806)))) (node (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 14430150867) (lf 69826438225983)) (node (lf 7674638247921714299016) (lf 1531963) (lf 5704884253) (lf 3227973)) (node (lf 12416458905) (lf 507952) (lf 60480052314150) (lf 109961363914776)) (node (lf 96218610196615) (lf 1486246157188972620) (lf 1144045712696787118) (lf 126455112319016))) (node (node (lf 2617319431) (lf 26941055115281) (lf 14967038151) (lf 141304358969569)) (node (lf 46731190509587) (lf 1548349) (lf 69825364451359) (lf 3227987)) (node (lf 846763051944411276) (lf 11953940561512800755716) (lf 136904835915945) (lf 109961632350236)) (node (lf 97318121808009) (lf 893005) (lf 2056439) (lf 13423370312))) (node (node (lf 22541666164741) (lf 417811) (lf 14295834777) (lf 3211529)) (node (lf 99516071190675) (lf 139100906021045) (lf 6510329936) (lf 3178861)) (node (lf 1351717) (lf 47833655336967) (lf 2056427) (lf 14227767326)) (node (lf 1532077) (lf 7449731087) (lf 16577781975) (lf 139651399532616))) (node (node (lf 110512261111941) (lf 828761849185206420) (lf 8255168603) (lf 3211559)) (node (lf 253977) (lf 4228243487) (lf 59380406452260) (lf 92368640737296)) (node (lf 125905424130181) (lf 7896134315035445444742) (lf 1957999) (lf 14362632278)) (node (lf 12684992677) (lf 6510223433) (lf 17114816699) (lf 138552827412566))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15772418144) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 8707709976289488437388) (lf 114912858284177) (lf 8389500989)) (node (lf 86321394720901) (lf 417831) (lf 6510305309) (lf 3195179)) (node (lf 253971) (lf 8523341871) (lf 1062977070778040484) (lf 117657408552976)) (node (lf 8412526040113556504708) (lf 43985364631620) (lf 8523735087) (lf 1925283))) (node (node (node (lf 2483200005) (lf 17046683755) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 14698569875) (lf 572024230268092478)) (node (lf 172051) (lf 8254906427) (lf 1826911) (lf 3227975)) (node (lf 120409073885339) (lf 1859779) (lf 127008828350631) (lf 126454038577176)) (node (lf 1384489) (lf 1695939) (lf 7382859856) (lf 13087703092))) (node (node (lf 9597689991) (lf 401449) (lf 14430150809) (lf 3162371)) (node (lf 29138736029701) (lf 68723570860085) (lf 105784551419033653416149022) (lf 3342685)) (node (lf 123705863938193) (lf 125908377247941) (lf 136904835670185) (lf 126454307012636)) (node (lf 8560118005452542083208) (lf 15906480269) (lf 2056403) (lf 15436636262))) (node (node (lf 40134926016521) (lf 1482805) (lf 16711753881) (lf 3277077)) (node (lf 117108525703317) (lf 139100905906333) (lf 6913040483) (lf 3309935)) (node (lf 55528088969221) (lf 12027664488512367419398) (lf 8389501005) (lf 876574)) (node (lf 1417261) (lf 16040714439) (lf 2056315) (lf 14227955796)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 1008921229322191048) (lf 141304224653501)) (node (lf 918828891648401540) (lf 136901614280873) (lf 6510256205) (lf 3326251)) (node (lf 712735) (lf 17047216314) (lf 1892455) (lf 139647641436176)) (node (lf 56628003282983) (lf 14027399367) (lf 69826438094895) (lf 98967321215016))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 5704818709) (lf 9445881521099734106302)) (node (lf 12013756563) (lf 16845873339) (lf 53332690001999) (lf 3162443)) (node (lf 4093878293) (lf 55531042054213) (lf 8781695141208057757862) (lf 138548666662936)) (node (lf 22542538801160) (lf 1053962173398220994) (lf 1007715) (lf 123157382692916))) (node (node (lf 13356032135) (lf 97318390276241) (lf 16711868617) (lf 3252619)) (node (lf 46731190509573) (lf 4094009373) (lf 140202833862871) (lf 3293535)) (node (lf 319523) (lf 8412634141899923931268) (lf 1117020815994978472) (lf 139648446742556)) (node (lf 483373) (lf 6376005711) (lf 1728691) (lf 117661166649416))) (node (node (lf 79791760605864921497911300) (lf 33538661720085) (lf 1117015867253129368) (lf 3293463)) (node (lf 117110136348821) (lf 1564735) (lf 59930162520133) (lf 3219847)) (node (lf 88253503491431971867082756) (lf 127007486189767) (lf 110016824868412175078228012) (lf 17046683678)) (node (lf 4094009381) (lf 1712209) (lf 8523833435) (lf 139652204838996)))) (node (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (lf 4228243471) (lf 5704933395) (lf 139105000063164)) (node (lf 113261375774854) (lf 136351858458792) (lf 6510190621) (lf 3326269)) (node (lf 1677885448) (lf 4161241136) (lf 60480052543558) (lf 92369177608216)) (node (lf 6912598055) (lf 745551) (lf 131407143362735) (lf 117659019165736))) (node (node (lf 13221798021) (lf 3288719377) (lf 6376054855) (lf 9408965512754617893054)) (node (lf 29138736029715) (lf 12550824091) (lf 53332689936415) (lf 3293515)) (node (lf 720662262378037388) (lf 46734412128261) (lf 136904835916005) (lf 92369446043676)) (node (lf 128104447402149) (lf 7315529805) (lf 811059) (lf 136351522422836))) (node (node (lf 40133852209159) (lf 3959857203) (lf 16711950549) (lf 3326211)) (node (lf 83418980732527781374738436) (lf 68723570810925) (lf 1008928926708973774) (lf 3228003)) (node (lf 1368227) (lf 56630151028807) (lf 1007723) (lf 12080021534)) (node (lf 10994736881380318609442) (lf 5302181903) (lf 16712130775) (lf 13422649416))) (node (node (lf 110512261111943) (lf 32988905898004) (lf 745555) (lf 3227941)) (node (lf 204819) (lf 516143) (lf 59380406698052) (lf 83572547584016)) (node (lf 125905692598437) (lf 127008023109831) (lf 139104127393965) (lf 13423108168)) (node (lf 11879686309) (lf 53331750395977) (lf 16980599003) (lf 14362173526)))) (node (node (node (node (lf 872488965) (lf 139653412798566) (lf 872488965) (lf 872488965)) (lf 12819243183) (lf 14698586323) (lf 69827176546398)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 8389304349) (lf 3260741)) (node (lf 12416393353) (lf 491568) (lf 135805726957799) (lf 116558433779736)) (node (lf 127005338443943) (lf 1695949) (lf 7449976913) (lf 11275165736))) (node (node (lf 4764803079) (lf 3288703017) (lf 1108007568553951430) (lf 141304224751841)) (node (lf 46732801122323) (lf 4094124085) (lf 69825364418639) (lf 3178845)) (node (lf 846764701413179532) (lf 11953940565911115702276) (lf 128108608430249) (lf 116558702215196)) (node (lf 128104447385737) (lf 14027432133) (lf 2023651) (lf 14228676692))) (node (node (lf 40133852209157) (lf 12550840499) (lf 16711852185) (lf 3227913)) (node (lf 99516339626131) (lf 139100906021021) (lf 17248821471) (lf 3309933)) (node (lf 29140078370853) (lf 56629748359175) (lf 1941613) (lf 14362001438)) (node (lf 1433763) (lf 4058707078566841466894) (lf 2039929) (lf 117661971955796))) (node (node (lf 92919001391241) (lf 846776247694688404) (lf 14967070931) (lf 3227943)) (node (lf 5838725145) (lf 8523341871) (lf 130307766132933) (lf 98965710602256)) (node (lf 125906229502117) (lf 8486430125394151096454) (lf 8523735143) (lf 15033720928)) (node (lf 11611185293) (lf 53331750363153) (lf 16846119099) (lf 139652339056726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc622f9c5570be5 0xd6c21c483185f2 0xd8425784389067 0x3b40bc8280906b) (w 0x20e62f48622906f 0x16c4311483b8612 0x20fe29f8392907b 0x9ca420c3c5011d)) (q (w 0x211612a88438196 0x211e02a805d000d 0x75c183818b0515 0x193c339868902e2) (w 0x1c323864d0c92 0x170c2e6852c9093 0x21362bf86209097 0x213e2e085c70c59))) (q (q (w 0x4dc09f82ad0255 0x214e2fa861090a3 0x215606e80e90035 0x145a42bc63910a5) (w 0x119c3e6485989ce 0x11743f5485b88be 0x1c7a42dc85b0fb2 0x216c396871d08b6)) (q (w 0x119c23287d090b7 0x202423187d890bb 0x1184391485f90ba 0x217c39688618e3a) (w 0x218e37786b090bf 0x1e82432c5f50c29 0x1fc2433c28d0522 0x1f3a434c7d108a2)))) (q (q (q (w 0x21a4226886b88c6 0x21b62da84fa90d3 0x187a437c3710a61 0x1d82438c4390b62) (w 0x1eda439c75b08c6 0x219e433878f0526 0x188a43ac5f50c25 0x18ec432487785f6)) (q (w 0x21ee0ba81e490f3 0x21f639c80eb0e7d 0xa2a43fc5c304f5 0x185a109c2170426) (w 0x95413a4217878e 0x220e2af86169103 0x22162e985d70ffd 0x1ada337c6550cdd))) (q (q (w 0x75c1ce868d0da2 0x2226130827a910f 0x38400d488b81c2 0xf5c1ee8870911b) (w 0x75c32c868e87af 0x1a3e2db84fa87bb 0x1eb2438c2e50c29 0x1eaa447c797051a)) (q (w 0x21f643e80e501ce 0x224622884670ff5 0x22443ec84530f9d 0x174c31c85e49123) (w 0x2256248872e9127 0x1d8244bc28f0bc9 0x55c0e34899828a 0x157c30c489b82aa))))) (q (q (q (q (w 0x227e2f78622913b 0x10c2450c5f70901 0x1a340eb48a38b72 0x19560f386550d1b) (w 0x229629f81a10391 0x49621381250901 0x1d663a987590035 0x229e1bb836f0f9d)) (q (w 0x9da446c0f11119 0x18dc32048a982ca 0x22b6123831e9157 0xbec457c2470639) (w 0x22ce31c87ff1163 0x22d638f82910f55 0x1c4a45bc2fb0515 0x59413848b99062))) (q (q (w 0x22f6125831e9177 0x15ea45fc2f90eb9 0xd0c28448c18786 0x17fe2ff85d09187) (w 0x23161ce88630dc5 0x231e45b85b310ed 0xc0418e48c98962 0x23362fa862c9197)) (q (w 0x1bda467c10f0e25 0x1bac32648d180ce 0x2356003868911a7 0x141428482010af5) (w 0x236617181e491af 0x236246dc1891191 0x234c35948d985ba 0x6ba469c39d000e)))) (q (q (q (w 0x21ec13e48dd8056 0x237e467872090f7 0x1aca470c25504e1 0x16bc27c48e38dd6) (w 0x239e22288de91cb 0x1c7a474c4b10871 0x232439848eb912a 0x239c0c488eb0c72)) (q (w 0x7e40fd861691db 0x1202477c21d04a2 0x55c12781e5056e 0x17542fb85d10e56) (w 0x68c10e85270846 0x13c0ab821d11de 0x23be47687210bee 0x242478c2fb0639))) (q (q (w 0x5f40bb801b024a 0x14c392809d0a12 0xe1c1c58329065e 0x1c5c2fb83530646) (w 0x148402781571162 0x23c2048c3fd0a4e 0x24437b88f38496 0x1cc4473871f11de)) (q (w 0x1cac1bb83af0c72 0x24647687210646 0x1412477c25f03c9 0xcbc39288f58ae2) (w 0x15c428348f78652 0x23ee2fc85d091f3 0x6c0f288fd84c6 0x1414283834902ee)))))) (q (q (q (q (q (w 0x16dc14543498ae2 0x240612a828a91ff 0xe1a481c353070d 0xd4c04888f791ee) (w 0x239c38f85270a42 0x23dc207409187fa 0x148426c83530122 0xe04473871f0a4e)) (q (w 0xff4476872106ee 0xb7c17381e48123 0x23de112809685bf 0x1c841bb804f0122) (w 0x59427d409191da 0x241e25c84dc920b 0x230232bc6590cad 0x141c0e5850903f6))) (q (q (w 0x174232cc28f02f6 0x77432082650bf6 0x108c1a6800b0af6 0x230632c83af11ae) (w 0x23aa484c5b509ed 0x24604888eb91ce 0x6c485c0df1111 0x5940d6490d906e)) (q (w 0xdc44768720921f 0x2402048c0910e3a 0x10f404848ed85f6 0x24446487208123) (w 0x124439786390e62 0x246473871f0312 0x792488c5f70ba1 0x17dc2fc83af0aee)))) (q (q (q (w 0x244e16f86190c2a 0xa3c48ac8b10e2d 0x14842ea85e50e32 0x62445b49178122) (w 0x245c48dc2551233 0x104c21c49178e62 0x10f42538721123b 0x23ac1a985f50c5a)) (q (w 0x239c38f8091122e 0x2112048c5290baa 0x88c18648eb859a 0xf9431686350bfa) (w 0xc8c3ef845b06fa 0x10f431a4917809e 0x248621e862c923f 0x247c111830d056a))) (q (q (w 0xb3418c4917922e 0xf942fd84d69247 0x135a492c6350c5e 0x18b42e883e508fe) (w 0x88c18682b50562 0x175448b8435124a 0xad6293852909b2 0x6e610e81b90345)) (q (w 0x79215ac4910569 0xb3418f447f8bfa 0xa3c47687ac922f 0x24960c481570346) (w 0x1a4493c3fd0715 0x67c495c7971253 0x1f7c22d87cf124a 0x249602783530ffe))))) (q (q (q (q (w 0xb34496c5690c11 0x24c646d8924925f 0x249449880ff0edd 0x24c62d08608924b) (w 0x62414788ed0f55 0x1a41a989269267 0x1f344998795126b 0x24941b884450fde)) (q (w 0x24ce1238916924b 0xad615a89250121 0x1792492c40309b9 0xad629085d5056a) (w 0x1a49bc0c50e71 0x1d5a49cc64f0c9a 0x15843e9493b8972 0x24fe4588792927b))) (q (q (w 0x1d7a4a0c1050ffd 0x251625889438972 0x17fa15ac4910569 0x8bc18e49478846) (w 0x252e130801a9293 0x22024a6c19f03c9 0x23540eb494f8196 0x17f413185d091ab)) (q (w 0x1a2634481d692a3 0xe724a9c5af09ed 0xb6c0f246b38d66 0x5e44a542e185c2) (w 0x21ea4a5c28104f6 0xabe2ae85c9055e 0x205a43dc32f070d 0x24824aac8150c72)))) (q (q (q (w 0x1f743ed89218bea 0x25662e4827e92af 0x67c3d280690711 0x205c3a7832f1226) (w 0xd4c191882f1052 0x21ea4adc49302ae 0x248440a895d87fa 0x17541a9895712b6)) (q (w 0x256e1bb83710a52 0x1dba4afc0fd0ed9 0x257c31c896181fa 0x15d4283495b92b6) (w 0x17f40da83af03ca 0x88c31681a30bf6 0xc8c2f2891f087a 0x23020dac04f02ae))) (q (q (w 0x14241e1834d005e 0x25440f248c18a0e 0x23040be81770036 0x24a43d1819f0876) (w 0x1f6c412882f036a 0x13642ea83530646 0x14a4290804f02ae 0x23061bb83710a4e)) (q (w 0x6c0f2842511f9 0x1d3a4a8c17d02ee 0xadc09e89638926 0x108c01a80330ba2) (w 0x15c40f283af069a 0x1424307860b0ae6 0x1e940cf89510a0e 0x18e441487dd1252))))))) (q (q (q (q (q (q (w 0x55c2ea83530646 0xdc42938521009e 0x10ac4ad88c106ee 0x67c489896292cb) (w 0xd324b3c82902ae 0x24d43d24969806e 0x25944ab892112ce 0x1754191895b1182)) (q (w 0xddc1b8842b0a52 0x92c20185ac9183 0x255e12381ac926b 0x1d524adc247121d) (w 0x12e43aa4965920e 0xd4c494896492cf 0x230449f896587fa 0x24fe04883710922))) (q (q (w 0x5d413088fb03c9 0x21ec47687b091f7 0x1ea24b5c3fd0312 0xd34282496d929e) (w 0xe964a883a50ab2 0x17424a8c96b12d9 0x254413088fb0aba 0xd4c191801b074a)) (q (w 0x148402781570baa 0x5741b8842b0a4e 0x5f44a843a5833e 0x10ec49f83a502f2) (w 0x23041b8835302ba 0x9d21d2c0910922 0x18342e848fb8196 0x94c48c460d84f2)))) (q (q (q (w 0x24da306c60d1233 0x99249bc1170196 0x257438540af815e 0x224103493f8e06) (w 0x72c029893705be 0x94c45b4937849e 0x24dc0f285f90ba2 0x182c48c85d0926f)) (q (w 0x14840c48157126e 0x79248cc19f0a4e 0x15cc24085d1056e 0xd2428383af0c16) (w 0xd2448c893e8693 0x67c3068323009e 0xd4c0ab85210a4e 0x182e07e87688693))) (q (q (w 0x10f421d88f30692 0xd262ea837706e2 0x1372306c0fd0ead 0x178c1a448f387fa) (w 0x24424888c1074a 0xe9624987388693 0x23b43da491991da 0xd2444b89191226)) (q (w 0x55c2ea8323033e 0x23041bb85210312 0x4fa1a4c0910922 0x259446047b5810e) (w 0xd261a480910922 0x1936327864d108d 0x1d6a327c5730a0d 0xdc41a4884781fa))))) (q (q (q (q (w 0x16cc31143498122 0x1a48cc8b71227 0x2432323c6490c8e 0x24043dc4649851e) (w 0xbec2f287a3051e 0x17541a986411252 0x186c290818909b2 0xd2446083710fb6)) (q (w 0x1d321a4c0910922 0xbe43b648c18926 0x24de0828090921b 0x1d7a23fc55d08fd) (w 0x23243dd493f8602 0x259607e875e92a3 0x25924b5c5f50c5d 0x2441a4896d820a))) (q (q (w 0x6e60ab81b88693 0x1f7c4b7c45b06f9 0x24ac45349718646 0x1e52495c35306ee) (w 0x45a4b9c7cd1252 0x116c3ef497580be 0x22dc3f7497786e2 0x11ac3d5892104aa)) (q (w 0x25dc294818909b2 0x17941478349126e 0x13724bcc5210baa 0xff446687ff1286) (w 0x11144b887cf07ca 0x25dc294804f12f2 0x250e2ea8349126e 0x25c24b9c35312e5)))) (q (q (q (w 0x250c4b984451256 0x244027893712ee 0x12e43ae492b8692 0x25dc3e683fd09ba) (w 0xd240c487ef1192 0x251249bc92b0c72 0x24a43e74943888a 0x3fc3aa49458f2e)) (q (w 0x232447987ce92e3 0x6244a1844508b6 0x11143ff4943926e 0x250c31c8937020a) (w 0x252a495c0911256 0x55c0cf828f11b2 0x250e0ab81a2926f 0x984219802f0035))) (q (q (w 0x7e413e81cb0b9e 0x7e6446894b02ea 0x17440bc84210035 0x7e4477888d04fa) (w 0x111422d837d0756 0x67c147894b055e 0x223429385210baa 0x7e61918157009e)) (q (w 0x22aa157c04f1285 0x4144a244218b92 0x116c0fc809106a6 0x108413d488d888a) (w 0x12643f644218bca 0x22ae4958349111a 0x55c0cf82e10c91 0x23be07e875c8c93)))))) (q (q (q (q (q (w 0x1f7a45fc8bf0639 0x1f341b88973820a 0x1cfc32487951252 0x13c1a983231156) (w 0xd2444687e90122 0x22ae1668608911b 0x2424bbc0c7022d 0x1ff21a4c34911de)) (q (w 0xc8c4b74979820a 0x11fa4bdc445009e 0xe740cf86b70caa 0x4143bd87f7128a) (w 0xbc431b8495090a 0xd4c49182ef05ee 0x24429481570baa 0xf941b783770796))) (q (q (w 0x24ac26c897b0c82 0xbe439946558692 0x25e422283488ef7 0x195649580910caa) (w 0x24432a81050f59 0x25e232ac377111a 0x2441bb8655056a 0x11144b740919256)) (q (w 0x13c1a480910646 0x103a15ac45f0123 0x50c04c80a10116 0x19c37f83a50693) (w 0xddc3d4892700a6 0x1eec46487ad06e2 0x1ee40d18639044a 0xa4c43388b50372)))) (q (q (q (w 0x177c0ab81890522 0x45426c804f06a6 0x2542112c2b50122 0x6243dc87ad0c72) (w 0x1dba1d2c09108a6 0x22364648655821e 0x114c44688b30f2d 0xeac0c489370c72)) (q (w 0x2154233845306fa 0xc8c048804f02ae 0x22ce0a180a0911b 0x14c03382ed0e1a) (w 0x87411189270842 0x68c3d181d903c2 0x1c360ab885509b2 0x175438686491181))) (q (q (w 0x1484027832306a6 0x1f6c3f680910a52 0xf841f483a5111a 0x119c1be83ab07ca) (w 0x13c191822508a6 0x2542112c2b50122 0x1ee43d683e5119a 0x114c233829106fa)) (q (w 0x17540c482250bca 0x14a4290804f0646 0x124c39b42258122 0xe960338926856b) (w 0x892386c4530121 0xbe43b742259236 0x24ae32a87fe911b 0xe9438749378c72))))) (q (q (q (q (w 0x47408f87a50142 0x233414981b90fba 0xfa411289370bca 0x1c341be83e507c2) (w 0x13c19183530baa 0x119c04885290a42 0x43c3b6411d8122 0x1c34112c7fd0373)) (q (w 0x14c1c5411d823a 0x251617c8900926f 0xdf24a8c2cd04e1 0xadc2e8496f88ce) (w 0x124408e42b98572 0xe7443186c892fb 0xbaa4bfc4cb10c7 0x91418f42ad855a))) (q (q (w 0x260622f875c85d7 0x6244a2897d0122 0x117c4be87aa9307 0x22ca4bec9830122) (w 0xe94493870500a6 0x8740cf82ed0f2a 0x1cfa1d2c1d903c2 0xe9417088b38932)) (q (w 0x18041f083e90f9a 0xdf41d58353023a 0x13c386832308ce 0x24422f815712fa) (w 0x68c1118420874b 0xe921d5c1571296 0xdf41f283ab0922 0x55c42a870d08ce)))) (q (q (q (w 0x18042f1897d0122 0x13c290852909b2 0xe9608e85d50646 0xeae0d182930bc9) (w 0x148402785d502ae 0x21da1f0c3a50122 0x25a428343e98bd2 0x236c22987de8e1b)) (q (w 0xf944b748db88be 0x252e191891f0c6a 0x124422f88db0fdd 0xf8402782231296) (w 0x17542948091074a 0x11944064091823a 0x252c11183aa823b 0x4760278157023a))) (q (q (w 0x1c8c1d2c1050fe1 0xf941be84610757 0x68c111891f0c6a 0xf86027832302ae) (w 0x236e08289010e31 0xbbc46d89230f59 0x11841be83e50c6a 0x1cba46dc3230756)) (q (w 0x6242fa88db12f2 0x11841be48db809e 0x225c46d862d07ca 0x1754290809107c2) (w 0xeac02783230a52 0x3f43b043ab8122 0x22aa48fc4cf11b7 0x202c400894b8ac2)))))))) (q (q (q (q (q (q (q (w 0x179c0da844b0f5e 0x248448f862d0aba 0x6d42258722836b 0xf8444b83ab06ee) (w 0x14a429385210baa 0x112c4a041b58122 0x6d439883ab901a 0x14842948091023a)) (q (w 0x2441d5411d8baa 0xeae1e18506836b 0x6d41f0c4650e61 0x6c20dac091101a) (w 0x157c2d4491f80d2 0x235c2bd870c9243 0x117c233837d073e 0x141a386c32308a6))) (q (q (w 0xbe418b48d78abe 0x202c3d782cd0ec2 0x179c3044941848e 0x15842108637057a) (w 0x1c341be880107ca 0x2154148845308ce 0x68c0ec82231282 0x13c19185d502ae)) (q (w 0x201c29485270a42 0x2440d386391016 0x68e08e81b50c7a 0x244065897b0fc1) (w 0xdc448f87d087cb 0x1c8c12383a50e46 0x6d431e81890346 0x217a0d1c091023a)))) (q (q (q (w 0x43c3b04421820a 0x18f4293c7f10a43 0x1c36048811d036a 0x19243f0849f0e85) (w 0x201c027832303f2 0x68c3cc86391016 0x24408e81b50c7a 0x9541f282728347)) (q (w 0x202c0d187af059a 0x18f438683770c72 0x68e048811d036a 0x1c340d184530e45) (w 0x4740da863d0122 0x68e4a28760823b 0x6d613a85b709f1 0x7e61bb836f08d5))) (q (q (w 0xf9628b85af0c4d 0x9e2313c5b50a2d 0x7ec30985c903ee 0x19262bf861e83ef) (w 0x175429b84eb0a61 0x21562ca81e48e1b 0x21b6197886d0861 0x250603480630e05)) (q (w 0xa024b4c3290a15 0xf9c2ce496f82ba 0x162c2c6888692f3 0x25f62da851a92f7) (w 0x145a41dc4c31075 0x158430449838b5e 0x261e1a98534930b 0x158427e49898afa))))) (q (q (q (q (w 0xa024c6c32f1317 0x10041c6498f81ca 0x264e2e4827a9323 0x265621880b30c2a) (w 0x1f924b7c0b312dd 0x173413c49978afe 0x266e2e6827c9333 0x1a4cec5dd0a69)) (q (w 0x19c1c646578cae 0x26862738518933f 0x18da4d1c57f0b51 0x16b24d2c2ef0afa) (w 0x139c28d49a78802 0x3ca4d5c35b1353 0x1a72008c0110012 0x3ce19e839d11c6))) (q (q (w 0x18d2471c5610ace 0x1d92319c6330b7a 0xcbc40a4635821e 0x7fc0c249ad8fb6) (w 0xcc42040318062 0x12e02588f683ff 0x992018c1550061 0x156c2cd426582b2)) (q (w 0xdfe191837e8b37 0x10a21bec32306f9 0xc841a84429864a 0xd36190834c86a3) (w 0x6921a7c321069d 0x156c2ce41a582ae 0x15e62ac85788b3b 0x6122bdc5590af5)))) (q (q (q (w 0x5540c1418582aa 0x61e0aa81868307 0x25e2057c2b7015d 0x15442b742b78ab6) (w 0x66e0a7819a8adf 0x16420b7c14d02dd 0x155427445918aa6 0x5c60a6817089d3)) (q (w 0x22920b9c14d02e5 0xb8c0fb484180ee 0xb8e25f83d683ef 0x25ea1ebc55111c5) (w 0x53442448a58aa6 0x194e32980069093 0x1a325c64b000d 0x1a140eb40078ca2))) (q (q (w 0x1a1634381d68ca3 0xe720ebc68b03ad 0x1ac41ce46878d5e 0x1abe35a839c8d17) (w 0xe72358c6b70739 0x1af420d439d8d72 0x1ad636b84e88837 0x13a235bc6db09d1)) (q (w 0x1b5427446b98db2 0x1af637885f289d3 0x17ca36ac6f50be5 0x1bb432845f38de6) (w 0x1a1e37686868ca3 0x19d2274c6ed09d1 0x1bbc34846758dde 0x192e377864a8d23)))))) (q (q (q (q (q (w 0x1a2a342c6ef0d09 0x1bac32f468b8dde 0x19de37586768cbf 0x1a7233fc6eb0cfd) (w 0x1bac353469d8dd6 0x106e375841a8d4f 0x1a7a35ac6eb0d69 0x1b94354469f8dca)) (q (w 0x1e37280068d53 0x1aba0ebc6e503ad 0x1b4433046af8dca 0x19a636886688cc3) (w 0x1aaa350c6d10d41 0x1b4436246ab8da2 0x1b3e36886ce8d8b 0x1ac2329c6d10ca5))) (q (q (w 0x1a6433d46b18da2 0x1a0e34c86828cf7 0x19aa331c6990cc5 0x1a6434b466b8d32) (w 0xe9e1d3801a8d2f 0x6a192c3250035 0x1f2400d43218642 0xc8e191801a8d33)) (q (w 0x6a193c3270035 0xeb400d43a18742 0x1b463c8801a875b 0x6a36bc7c50035) (w 0x1efc00d46d98f7a 0x1b963e5801a8db7 0x6a375c7c10035 0x1c6c00d46ed8f8e)))) (q (q (q (w 0x1bc63e1801a8ddf 0x6a379c7a70035 0x1cec00d46f58e02 0x6600c83ae8037) (w 0xeba380c775075d 0x541d7400f801e 0xebe3c38700802b 0x1a62057c159015d)) (q (w 0x56c19346998f0a 0x1ade0a986b6864f 0x13a235cc1530d71 0x54c35a44e982a6) (w 0x1ad63b886d082a7 0x1b62368c7810dad 0x1de436d46d78eee 0x1b6e3c686e48db3))) (q (q (w 0x1bb2372c77d0dd5 0x1c5437746eb8f06 0x1bbe3bf86f08ddb 0x1bd2378c7730de5) (w 0x1cd400d46f38df6 0x19662a186588037 0x13f20dac1650369 0x1a3c13846f582ca)) (q (w 0x95c46a468f82ca 0x80c30a46fb84b2 0x95413947018af2 0x5ec130827c8e37) (w 0x1dd618083188e77 0x269a3bbc2cb063d 0x1dd23c3c24b0ac2 0x8ac18647918596))))) (q (q (q (q (w 0x1e9e2fa88cd0c62 0x1ef640b832f0fb9 0x18423dfc24b0639 0xbe43ad47018e02) (w 0x1f0e07e876a8f83 0x18823e2c3290865 0x17142f385350afa 0x1f262f888768f8f)) (q (w 0x87e10f82290131 0x234a3e5c69b0675 0xe32469c417082a 0x129c21f48e387fa) (w 0x25e6451827291ef 0x25ee0c7819511a9 0x6b24d3c5f50c61 0x91c45f49af8312))) (q (q (w 0x26c607b8938917f 0xe724d9c4ab113d 0x195c4dac3f507f6 0x172430b49b79366) (w 0x224045827f0af2 0x169a4dcc13f0062 0x30408b49bb8ac6 0x26fe0c989a0937b)) (q (w 0x6c24e0c8830b59 0x154c2d449c38512 0x5340d649c58aa2 0x1b9c2c8414d829e) (w 0x1ac436f856e938f 0x2e408086568dbf 0x195a4e4c1170192 0x3dc4e4805d00aa)))) (q (q (q (w 0x272e2ed89a69393 0x26d24e6c89d0b59 0x27044e4c9c90906 0x22fc4e2814d0bea) (w 0x190c4e489cc939f 0x13640a689c5139e 0xbe43b549c9917e 0x274602981b2939f)) (q (w 0x75e16c81d70d25 0x10cc4dc820503fd 0x7fe0778617027e 0x3bc09f803104fd) (w 0x1a4c2e481fe8d27 0x199e003866683ff 0x3dc01380d90202 0x26d2349c1170366))) (q (q (w 0xbdc16783dd090e 0x53418e831f05e2 0x3dc4db49b9938a 0x223418e49b785f6) (w 0x1a4c02e8055136e 0x53421582671372 0xd3a349c9cd138a 0x190c349434f806e)) (q (w 0xc72349c9c909b2 0x69c20e81ff0ef6 0x270c326868883ff 0xc74178864d85ee) (w 0x3dc0a6831f059e 0x7fe4e489c503fe 0xa0422183c3069d 0x52c07786170866))))))) (q (q (q (q (q (q (w 0x4542fa841d0536 0x146a0a5c1a709b2 0x52c0ff434f8326 0x18920a5c9c90d26) (w 0x1a4e18481ff8972 0xc743bdc2f90ebd 0x194a0a5c14b111b 0x15fc28b49b7816a)) (q (w 0x13d42d649b989ce 0xaf418f49c98366 0xa2a0a5c14b139b 0xcbc1c649d38b66) (w 0x3c00a86da93ab 0x157c2d349d79052 0x276e182862293b3 0x27762a885530b4d))) (q (q (w 0x26c24efc3d90b4d 0x91c0a549b18202 0x155c30488228297 0x243418e49e18aa2) (w 0xb4407b864c921b 0x243418f831d0586 0x52c12389c5029a 0x5362ed86368297)) (q (w 0x1882326c29b0501 0x1892486c20d041e 0x24324f1c20d041e 0x274e106820b13a6) (w 0x13e24f2c02909f9 0x89c46c49e78aaa 0x3624f4c1570ab6 0x10c28d46678cce)))) (q (q (q (w 0x83c10589a093d7 0x17406481169343 0x27be27384f893db 0xf4c4f8c3d90a2d) (w 0x27ae02089ea93e7 0x13da19dc3b30675 0x59c4f249f589ce 0xee41de84fc93cb)) (q (w 0x2e405a84a493ef 0x1acc35789390d86 0x9fc2e48614816b 0x155c2a9861e93f3) (w 0x27f61de84f693f7 0x27aa4ffc3710a55 0x157c3084a0189ce 0x13741e8861e9407))) (q (q (w 0x15444f34a05896a 0x15b40f5860893cf 0x282617a8318940f 0x180e30184f10b75) (w 0x199a4a9c9530c11 0x181c27e4667814e 0xb0c17983189417 0x15b44728a06941b)) (q (w 0x281e01381ae91cb 0x6ca507c6450c61 0x10ca508c16700ba 0x13f2509c41d01de) (w 0x12d43114a1582ba 0x286617e831c942f 0x286e2a8855509ed 0xc8a50ec5f10c41))))) (q (q (q (q (w 0xb0c5044a1f8032 0x8c411d868c9413 0x3c00a86e49443 0x10fa511c7f90032) (w 0xf5428d4a25883a 0x289e0c984e7137e 0x3ec07a89ed1271 0x12d425586b09453)) (q (w 0x12d425586b29457 0x28be23a84ca945b 0x20a6414801913ad 0x21d24ebc57d0c49) (w 0x1a442348758c72 0x28ce2b085ac9463 0x91c4e1c9c30639 0x129c4794a319462))) (q (q (w 0x5640aa8278946b 0x28e61a9843e946f 0x28ee21f85cb0a61 0x287e1b68373143d) (w 0xc8c0ac8911075d 0x89c4a14a3d864e 0x166a4a1c5310a56 0x272c4668a3f8456)) (q (w 0x52c2278a309397 0x29062f4861e8297 0x16720a5c14b12c9 0xf4c26e4a4387c6) (w 0x2862522c3f1070e 0xb4418f4237846e 0x26864d0831c948f 0x13da4f8c35713e1)))) (q (q (q (w 0x13722b5c32d0ad6 0x1141b349f393e6 0xbdc0cb828a9493 0x29364d886889497) (w 0x293e1e883cd0a2d 0x90418f49f393e6 0x294625b84dc8483 0x14b2529c1f302dd)) (q (w 0x174c30d852b023a 0xffe1ff84dc823b 0x9ea52ac2fb0631 0x7841884a5781ca) (w 0x10a42e8430f861e 0x10a62b089528623 0x10a252cc32f0711 0x157c27b4a5b859a))) (q (q (w 0x16041ab851694bb 0x29862bf862494bf 0x1422531c3010972 0x1a6c19e4a659336) (w 0x17c44434a678c8e 0x189431183d50b0e 0x25f44194a698872 0x29ae2ea85e492fb)) (q (w 0x29b606d80e30d69 0x24629580910a59 0x482537c4b309b9 0x1412538c0e300f2) (w 0x1e4a539c53709d6 0x13ac0484a75889e 0xf7a53bc5d50a6e 0xb8e2c2835505c6)))))) (q (q (q (q (q (w 0x13ea1efc5d3134d 0x29ee2738a79865e 0x1882032c0651321 0x5441454a7d8bd2) (w 0x13ac2e8414f829e 0x29fe17c831c82a3 0x24c618b89310c41 0x14aa540c57d14ed)) (q (w 0xdbe2ec859306de 0x2a0e146817b0501 0x27fa046c08d10a1 0xbe43df48518bba) (w 0x2a1e0688272950b 0x10ca544c2010305 0x17d44384a8b8a06 0x2a3e27588c2951b))) (q (q (w 0x21c2548c3430a19 0xa4413d4a938c7e 0xf7e31c83de952b 0x15e254bc2fb0c41) (w 0x91c53f4a998786 0x23e41a685089537 0x18b451f8630953b 0x232251fc5d30c5b)) (q (w 0x2cc13948c98326 0x2a861658272953f 0x9542dd4aa384aa 0x2a9e0bd827c954b) (w 0x91617c82450639 0x1422554c2050af5 0xbec18b4aab89d6 0x13342fd8480955b)))) (q (q (q (w 0x24b6168892c955f 0x2ac612584010b55 0xc5a559c2030af5 0x2ade15e8ab5848e) (w 0x13da55cc2470b55 0xd41404abb8b42 0x141c47c834d0c1e 0xa3c0bd84450a12)) (q (w 0x2afe15e8318957b 0x1412560c2ef0631 0x2a262e585091512 0x13da561c26f063d) (w 0x18ec4294ac59406 0x2b1e097831890a7 0x2b260bd80dd04f9 0x1b62330c66100d5))) (q (q (w 0x4da565c0dd01d2 0x29c46a4acd8116 0x23561458a4b05e2 0x9e2567c2210b39) (w 0x14aa568c17b04be 0x11d41ce4ad38bb2 0xc1c4434ad5877a 0xdc0c14ad78606)) (q (w 0x141c28281fd15b3 0x2b6e2b084f683fb 0x2b761fc83b9070d 0x2b7e05f80d30cad) (w 0x3c00a80190dd9 0xaac0f24ae18e56 0x2b8e30a86110406 0x1c6a37dc6fb04e5))))) (q (q (q (q (w 0x15d42854ae5885e 0x1a3408886528aeb 0x8b41f6859a95cf 0x2bae1e6836895d3) (w 0x23ca576c6b10be5 0xb4c18c4aef8966 0x2bce177831c95e3 0xa6a57ac053022d)) (q (w 0xbe43a84af7834e 0xaf430b414f829e 0x1d462d6831f0abe 0x10fa57cc24b0806) (w 0x27fa57dc5d10a46 0xf0c1a649ff89d6 0x10fa57fc02f15fb 0x18f42f24b018b8e))) (q (q (w 0xf9c1be4b038ba6 0x2272582c52d07cf 0x8142bc4b07857a 0x20c2344b09878e) (w 0xed42524b0b8242 0x24de1a98936961b 0xe3201bc0370699 0xf1c5544b0f80a6)) (q (w 0x2b2e0758aca9553 0x542048c5d50121 0x51c56641518baa 0x2b562a88ad4959b) (w 0x1b7a564c28d1591 0x176c4e546df8aa2 0x1f1e2de87c69397 0xb8a472c1e911c9)))) (q (q (q (w 0x177457d42e3897e 0x2af62a18abc95f7 0x2192507c5d9141d 0x16fc2994b118c72) (w 0x984564452f8a5e 0x2b2625888328a67 0x2202171c3f305c5 0x123c1ce4b1382ca)) (q (w 0x139c4824b158906 0x53c06089b6920b 0x27e42e38a8a936f 0x3bc17286150c32) (w 0x80454c84329517 0x21c44fc86190b8e 0x1c7258bc0ef05ca 0x1bd2468c94111a2))) (q (q (w 0x4fa4a0c68f160e 0x2c6e30c8b199612 0x299a58ec16d04e9 0x18ec4664a67829e) (w 0x10c456f8b14963f 0xa841454b21829e 0x23fc28c4b23853e 0x83e107820d11ff)) (q (w 0x139c592c35b0a2d 0xe1c20887c4964f 0xa3452b47c58872 0x1a2c36484c894af) (w 0x2cae19689fc9653 0x108c21f4b2d8b6a 0x1642598c5db165f 0x199406a4b33842a))))))))) (q (q (q (q (q (q (q (q (w 0x2c2a59ac14f0c8e 0xf3c1c54b0b851a 0x5ca48ec355123a 0x12cc3ff4b3783d2) (w 0x12c43b74b398972 0x14ba59ccb390ebe 0x156c42a4b3b8b2a 0x23322adc5d90a6a)) (q (w 0x44459a48558c72 0x10fa59ec1050216 0x16aa59fc5db099e 0x1b7a5a0c20b042a) (w 0x2d0e2d385ab03da 0x2d1614580410225 0x13e41dd8565110d 0x187a5a3c14f09f6))) (q (q (w 0xda25a4c5ef0976 0xcdc2184b4b8d5a 0x12ec25f8886969b 0x95c4214b4f829e) (w 0x1c042b9861096a3 0x2d561da84dc96a7 0x25ea452c14f1149 0x53c323497b829e)) (q (w 0x1e0a780068c8f 0x234a325c14f0c95 0x53c32b48d3829e 0x24e60a789388caf) (w 0x1a32329c14f0ca5 0x53c1ee468d829e 0x1a260a7868887bb 0x1a12328c14f0ca1)))) (q (q (q (w 0x53c4434685829e 0x28860a78a20910f 0x28a20ebc14f03ad 0x53c05a4a29829e) (w 0x199e0a78666816b 0x29324d8c14f1361 0x53c5344a4d829e 0x23560a788d494d3)) (q (w 0x1bea56bc14f15ad 0x53c56f46fb829e 0x53e0a78ae695bf 0x1fea573c3f1110d) (w 0x1c825abc72d088e 0x2d5c5acc44508be 0x221c19684f696b7 0x1f7c229871e865b))) (q (q (w 0x194c340819a96bb 0x2d8635786c296bf 0x2a3c3fa4b0d961a 0x27fa547c7cf0fe6) (w 0x194c34649ff8a72 0x177c5ad8b5c96c7 0x2d9603f81c096bb 0x196a5b3c1890381)) (q (w 0x2dae0378b698c8e 0x2db60b886530cf1 0x16aa5b7c4bf0c49 0x11e45764b7187fa) (w 0x175440f4aed8b76 0x543774b738ba6 0x2dd64038019001e 0x28825bbc6570739))))) (q (q (q (q (w 0x2de618c831f05e2 0x2dee1f88355070d 0x70a5bec16504e9 0x4fa5bfc1c9005a) (w 0x2532102c2050406 0x1afc250494d82ae 0x9c5b644a18d0e 0x24025c0c27104e6)) (q (w 0x2b5c4438a7d042a 0xb5c163849b0912 0x187c1e785a695af 0x2b7c35b4b838b0a) (w 0xba25c2c35b06ba 0x14c25c3c1d903c2 0x2e262ee81a106f6 0x1aca5c5c0a71669))) (q (q (w 0x2a1a5c6c4af0952 0xcac5bb4a878596 0xde01b8506971f 0x14aa024c04906f9) (w 0x1da2027c52d009e 0x64c4804b91821e 0x2e562f4884c9727 0x6c25cbc569110d)) (q (w 0x11d44434b998326 0x2e761ad83869737 0x14125a5c6571695 0x1da256cc50715b2) (w 0x10dc4d4476985f2 0x2e86013816e973f 0x2e8e0f781f509f1 0x2e9615f82c907b9)))) (q (q (q (w 0x3941764ba7962a 0x221a176c27904fa 0xcbc4824ba985a2 0x25f61ad897c920b) (w 0x1a225b4cb6900d9 0x182c3954bab8cee 0x1cae03481b28c17 0x221a5d6c3dd0dd1)) (q (w 0x185c4124baf8b06 0x2ec62f48608904b 0x23ca5d9c0eb04f5 0xbec5ca4bb58962) (w 0x2ee65258a4c976f 0x221a5ddc0cb12f1 0x10c25dec5650ac6 0x17c4d84bbf865e))) (q (q (w 0x13ec52984f69783 0x2f0e12b827094a7 0x2f16065832f12f1 0x2f1e0b3833909f5) (w 0xd960ca83651351 0x26a61fb83b90719 0x24e25e4c2f51439 0x16b25e5c6890322)) (q (w 0x12144da4bcd848e 0x40c32b4bcf89ba 0xbbc3194bd181f2 0x2f561db856e97a7) (w 0x19225ebc1eb110d 0xcbc56d4bd98bd2 0xc5a5eec4e717b7 0x7b42d34bdf8486)))))) (q (q (q (q (q (w 0x1a225f1c5ab17c3 0x8e4443465f8cbe 0x2f9e16482bf17cb 0x16b25f4c6850cf9) (w 0xed42d34beb876a 0x15842d34bed8ace 0x2fa65f4819a97df 0x2fc617f82f50d19)) (q (w 0x182a4c1c9831099 0x2fce5c887f9089a 0x201a5fac5f11099 0xf541ce480797e6) (w 0x2fde0728b0a97e7 0x221a5fcc5af0a31 0x44449c4bfb87a2 0xc5c0d4890097fb))) (q (q (w 0x2ffe24788868353 0x300610882190a31 0x19b23b4c7690631 0x2092336cb45000e) (w 0x157422387e90922 0x1fe4403860b0ab2 0x15663b482bd1722 0x24e22aec1f50b59)) (q (w 0xf3c2d5460b81a6 0xb3c5f8476987b2 0x10c5c547e9863e 0x195a3fcc4130872) (w 0x18ec4d348078222 0xcd619a89fc904b 0x128a5a2c4790b75 0x128a5c8c6af0d86)))) (q (q (q (w 0x198c0374c03872e 0x301e16c8314980b 0x1aca05ac4750169 0x10e45aa83cd0906) (w 0x1822604c41309ba 0x154c5bb4c0b8ada 0x6ca4dfc9bf0216 0x2f4458a406380c6)) (q (w 0x17b43044c0d895e 0x304612381b2981f 0x304e2ab8553152d 0x6c260ac5f30b75) (w 0x299a59bc1af166e 0x45a60bc0250706 0x104c2188c0d004a 0x15442ab88aa981b))) (q (q (w 0x28843f4831c9833 0x32c3ab47e98f92 0x27ec1ea88869837 0x126c1ce4c1d9482) (w 0x137260fc4bb097e 0x5ac13b4c21879a 0x11e45f94c238592 0x2fc45f9c6230c4a)) (q (w 0x86460e4c258ca6 0x21da60eca411072 0x42c3234c2788f2 0x30a61dc84a30d7e) (w 0x1fa2615c4390086 0xbec5b747e98d62 0xee461587e907aa 0x104c21883390872))))) (q (q (q (q (w 0x30741688c0a8fd3 0x10e43e487e90bd2 0x309c20984310772 0x1cbc31d8a8c8fd3) (w 0x1c6439187310e22 0x6b40b08c06951b 0x16ec142825b1442 0x2d2c34a84e70326)) (q (w 0x10e4021810b0ca6 0xe5c23c848b0912 0xe5e19783390826 0x2bb416082a71569) (w 0xda425184e70b76 0x195c35386bf0156 0xee41ce86b30d0e 0x10c419783390086))) (q (q (w 0xf3455c42a78826 0xe5c1538aed87aa 0x104c21c87e90862 0x1fa61ea8ab8854f) (w 0xe741e683d517dd 0x10c1dc810b0cae 0xe5c19c84130872 0xa9e2098431054e)) (q (w 0x16ec05589bf1695 0x155c1cc839b0aaa 0xee419c832f054e 0x104c21c80430862) (w 0x940158c10854f 0x16ec1438b36872f 0x275e4eb852e8737 0xee4021810b14cd)))) (q (q (q (w 0x19e423c839a97df 0x194c1ce839b8d6e 0xe0c1ad810b0cae 0xee42098bef06aa) (w 0x104c21c83970086 0x5ce0b981ac97df 0x299a603c2c3181d 0x305c1ad819311ba)) (q (w 0xcc41aa8b7691bb 0x104c5f784309817 0x15bc2d342a7854e 0x195c329839a97df) (w 0x305c20983311816 0xee4021810b11ba 0x304612389c48737 0x195c61242a7854e))) (q (q (w 0x309615185ba983b 0x42c604c9391811 0xce420984390086 0xee41cb80f2984f) (w 0xe6c57683978906 0xe6e2098439184e 0x5744f38c17035d 0x94c055827f050e)) (q (w 0x1d242dd80e505ca 0x155439487b31046 0x1244249839b0aae 0x10e41dc8043054e) (w 0x2ae08284130862 0x33c245849d16ed 0xe6e0108a06854f 0x281e01080270365))))))) (q (q (q (q (q (q (w 0x2dde3fc8aed848e 0xbec31283d5054e 0x104c21c8043014e 0x305e055810513f6) (w 0x309e2ab85550b75 0x1ada615c1490df1 0xa9c344816106c2 0x17cc61381ad0b76)) (q (w 0xbc417b82850512 0x122c0978413062a 0x194c49c8657093e 0xa1602180a7019e) (w 0x2ddc2098439048e 0xc560558105182e 0x305e1e683d50b4d 0x9da119c2330d11))) (q (q (w 0x244a616c15f0592 0x9d413b81b30626 0xee460e80250056 0x2ab2489c431185a) (w 0x194c3448a210592 0x43c3ab4c1d9272 0x276e2f889da985f 0x21246058303113d)) (q (w 0x22040b2815f14ce 0x10e402182550216 0x27ec20984310772 0x30c400189129863) (w 0x27ec20984390086 0x23b40c58c1c9227 0x104c21c80430f92 0xc5405f80d313f6)))) (q (q (q (w 0x1892489c3151226 0x57c4244c1d8b0e 0xcf2424c16504aa 0x1b0c343869f06aa) (w 0x1a7e1dc84a30d7e 0xd541ad86b10d71 0x1a6c1b084e88d7f 0x16ec35f833d01e6)) (q (w 0x13a61dc869f0c0a 0xd5435f86b11829 0x278416688228d3f 0x30561de856e8d87) (w 0x30c624d84890d65 0x6ba119c23d0465 0x1a24119820b16d2 0xb1c5e142339272))) (q (q (w 0xbcc17e8688847b 0x300e1ca8c029787 0x144c2dd826b063d 0x8cc0d6426b835a) (w 0x1ae45a2451392f6 0x10c40b283b91816 0x104c12a8c271102 0x6ac1c6497b86b6)) (q (w 0x128c17883b51202 0x2e142dd84790daa 0x1b1c12a841302ca 0x62c3444b85885e) (w 0xee45334c33835a 0x64c46a4a678862 0x11e415186d4986b 0x34c0b1888088f3))))) (q (q (q (q (w 0x2c4c4bd8a66986f 0x30e661b86530826 0x34461b86571709 0x2e1608581111872) (w 0xb2415f8a211865 0x2e1261dc25504e2 0x9546138c3b1862 0x30dc32989390826)) (q (w 0x2e161aa810b0222 0x30f632b86c71805 0x954613815f1869 0x104c0688c3d1696) (w 0x7ac5918232987f 0x64c61f81ad04e2 0x9546138c3d1696 0x2de261fc0d10826))) (q (q (w 0x310612a8c27059a 0x2e1461f86530826 0x42c0828c371872 0xa1421c4b858222) (w 0x2ac12387f90826 0x244c2098439170a 0x4145bb4285820a 0x2e140558285019e)) (q (w 0x2ae20989130872 0x9a415f8c270d3d 0xcac0d9848315ca 0x9a620984390706) (w 0x10c456f8c111629 0x10e41aa804304d2 0x309413942698826 0x1afc60582590d3e)))) (q (q (q (w 0x2c5456f84310826 0xd542098483091e 0x12441238268850b 0x10e4610839684d3) (w 0xe0e1348c110826 0x29c1cbc0d31811 0x1a7e20984390086 0x309c5a5826d04d5)) (q (w 0x10c34f85570732 0x34c05384130872 0xe0c2188269048e 0xc5448980ab0826) (w 0x243c5758b4084d3 0x144c34682330d5a 0x96412b86570ca6 0x9dc19c832f03ea))) (q (q (w 0x279c21881b504ea 0x10e4021869f02ca 0x414055816513ce 0x2ae18a82690826) (w 0x9a6195835d1815 0x9ae020803b035d 0x57c1378bf10631 0x136c3bb8b90862b)) (q (w 0x30b41dc86df0b5a 0x1da4608843108ea 0xeec2d64383848e 0x2e441de8bea8a27) (w 0xe7234fc76908ea 0x9aa289c9b50a26 0x304458a8adf1586 0x104c1c182470ed2)))))) (q (q (q (q (q (w 0xf6428e86b88707 0x25ec1ce818b0b76 0x195c424814f0d7a 0x42c003865314ce) (w 0x4446138c37058a 0xee412a827308ea 0x22040af84130862 0x1af60858938800f)) (q (w 0xee40038c29171a 0x309c61b843108ea 0x1e20982550222 0x11f43698c3d0991) (w 0x30d435b85bb062a 0x309c0878c3b02be 0x24e43298adf01a2 0x9540888007017e))) (q (q (w 0xe0c0558c370826 0x24e461d40078156 0x59444080bf0ca6 0x30dc6138111000e) (w 0x2ae2003c41304aa 0x147218ac3cf07b2 0x4240c784c9114a 0x221c32b81530d92)) (q (w 0x4261ce86b30d16 0xcf428e81ab0715 0xe220c7c6a30d6e 0x63a0d5c35d00b2) (w 0x42c1e783d90cae 0x181427485bb0212 0x124424d815f058e 0x10c4440847504e6)))) (q (q (q (w 0x4446138c37093e 0x1472084c41304aa 0x194c620418f8326 0x104c0888109017e) (w 0x42600380ab186e 0x62c487820d1201 0xb5c329868d0707 0x220413880bf058e)) (q (w 0x309c088810902ca 0x104c0038255186e 0x4263508678800f 0x1041c58b37067a) (w 0x41e983cf0076 0x1640208b3689d3 0x13a435880f30cf2 0x91c3a840f38002))) (q (q (w 0x91c57989a689d3 0x1a7e24e869e8d7f 0xa9a3a8c5c50a09 0x165458f42a7817a) (w 0xa1c0d747778bb2 0x16ec32b802b004a 0x1fe620986b90216 0x195c0158025035d)) (q (w 0x841c648498216 0x60e2b981829227 0x3044123869f1651 0x2ac18a8a9b08ea) (w 0x15640f243159162 0x19662ac865883cb 0xb8216fc55905bd 0x156446c42e18ab2))))) (q (q (q (q (w 0x3e2ac800e8d3f 0x6200ac5590029 0x156450f40198ab2 0x25ee2ac8ae291b3) (w 0x16ea2acc5591299 0x180418a494d84b6 0x154c46e818e943f 0x42c1cd80d491bb)) (q (w 0x2cde12d8c2495c7 0x17cc18e82830b75 0x2b8c2f9cb371442 0x1ac433586b916f2) (w 0x104c249848f162a 0x12a42578105000e 0x180450f84b11822 0x17cc4244b778156))) (q (q (w 0x1ac407986b916f2 0x2ddc218848f162a 0x180400384131822 0x2ac25484b1095e) (w 0x124c59a45f3943e 0x23741ce439b8736 0xe6c218848f1092 0x17cc0c9810b0222)) (q (w 0x104c50f84af0952 0xe6e08280070156 0x169c2c882350b59 0x17b62f6894c8be7) (w 0x3cc42481930ff1 0x12ec0038c1f0d62 0x126c2f480ab097e 0x127c0038b3c8ff3)))) (q (q (q (w 0x1a240a985ba91bb 0xa2418c82c30c0a 0x2bb446e4153850e 0x237617b868c8c0b) (w 0x28845bc831d05a2 0x3cc32986b90bda 0x42c1ec818f000e 0x10c43fc8b2907a6)) (q (w 0x126c087849108ea 0x1ae620980ab0c0a 0x6bc118823b02a5 0x1ae401580250366) (w 0x2ca41e983d9031e 0x124423a84310ff2 0x181408784130936 0x54e08787670156))) (q (q (w 0x6be0a984930629 0x1b9c0c98b331685 0x2122302c8230d62 0x1814571843101e6) (w 0x136c2478b150cd6 0x12bc25884a9035e 0xe6c0a98823062a 0x41400380ab0826)) (q (w 0x63401d81b081e7 0x199433486511442 0x30ca06ac0d5166a 0x15b42f681538466) (w 0x54a0c6c93909de 0x9ac0c641539272 0xb440a9418d89ea 0x13e42d786090586)))))))) (q (q (q (q (q (q (q (w 0xbdc10d415384d6 0x28841ed83d90316 0x24e43298c310d12 0x58427985ed0222) (w 0xce4197818d02a6 0x2ac07981050826 0x158407941538216 0xb0c16880d4831b)) (q (w 0x10c40c6895313ca 0x104c24f810b02a6 0x30440798007020a 0x54e0858bfc81ab) (w 0xa9c218418d971a 0xcd45e389be835f 0x3cc2738a2706ca 0xf1c10285788467))) (q (q (w 0x632135c13f0c2e 0x123c07980ab0672 0x2b8c5998ab8831b 0x19ac373818d0862) (w 0x136c2478b150d62 0x12c425482330926 0x1c0558413095e 0x130c3894007820a)) (q (w 0x8ce2bf8ab8831b 0x6e218ac10f1651 0x1c29040d581aa 0xb942fa826a800f) (w 0xe6e0c98b9e86cb 0xe6c3b285d90d7d 0x2ac3b784a70c76 0x43c00380f301aa)))) (q (q (q (w 0x1c5a003cc111162 0xf3c4ef40ab820a 0x3562b084751652 0x3ce1e983cf070d) (w 0x9f21cdc11115bd 0x1ad21edc15902aa 0x2cda277c00f0032 0x97c3d345118a22)) (q (w 0x306c389456d8b86 0x181600387548bdb 0x1ae60bd854514c9 0x1c0a35fc5b304e1) (w 0x14ec55547f980fe 0x2536082872e9093 0xc5a4dfc1050e31 0x277e1388b8103d2))) (q (q (w 0x279615f82c90d19 0x1eba50fc2d30e6d 0x25ea513c7230196 0x176458f89a70b2a) (w 0x299631d85f50e2a 0x2a0a571c105119d 0x139c27d4aed85ca 0x15b62b6827c966b)) (q (w 0x1d525bbc4630f25 0x32c3924b85821e 0x22c2bc47b18f62 0x15e609f86170112) (w 0x18ca5bbcb770f31 0x22643994b9f8afa 0x1ccc0a186f897d7 0x302616f886497fb))))) (q (q (q (q (w 0x306e00b800d0eb1 0x12cc38980c917a1 0x1be260fc4af162a 0x30862fa814315f2) (w 0x2a0c3aa4c258e66 0x30941728c2786ca 0x1db439984b30166 0x12442598007183e)) (q (w 0x30343974c1f8926 0xc64288828a984b 0x169c12d82f10b22 0x8e4121855f07ba) (w 0x1c4417289c10c2e 0x104c61285f5181a 0x2c5426d84930922 0x11d425786b10dce))) (q (q (w 0x30846134511891e 0x1db439982e501ca 0x12cc0038c1f0a22 0x2afa288c4930922) (w 0x118c3ed4c0d85f2 0x2bb41b24c1f9016 0xe3460f8b770e66 0x10c40598b3d0042)) (q (w 0x2ca424d83b50772 0x2fac23a80070826 0x1e62576cae30a22 0x24743ad4b0b9616) (w 0xa34231812100a6 0x3945858b778c0a 0x1c2ef84350856 0x14c48e4b0b97d6)))) (q (q (q (w 0x2bb45858732923b 0x1efa576cae30a22 0x17643b2851d0512 0x18ec43c82dd0f4e) (w 0x2aba585cc2b0eda 0x4a43d380150b82 0x138c1e082dd0eb2 0x17d431d86110c2a)) (q (w 0x2ddc06e80e90eda 0xf4c1ec87611616 0x127c24e8b290796 0x11d42538aed025a) (w 0x1c22094cae30a22 0xf060a182f90f7e 0xc62094c10f0251 0x5ec42445118586))) (q (q (w 0x1e9e33b8c308b83 0x11d4248849b0629 0x48448e8b289093 0x4a4617491d821e) (w 0x2abe31d8c088253 0xc5624e84750629 0x1bba576c4c10ec1 0x212206dc0db01c6)) (q (w 0x1af2424c49115da 0xe6c13a84310056 0xe6e209811104aa 0x1aca35ec2670bd9) (w 0x12bc58a848f0736 0x10c2576c12908ea 0x13241dc86d315be 0x1b02264c4751652)))))) (q (q (q (q (q (w 0x132460186c70736 0xe6e08784130222 0x2bb4585c255150e 0x5c2424c1291092) (w 0xfc2644aed8ce6 0x1326079838d070e 0x3543b482431701 0x180c4a940d5859a)) (q (w 0x2ca408580d48c07 0x11d4003849b021e 0x954088884909b2 0x212426c839b0252) (w 0x13cc0b840d58252 0x191c36a86730b76 0xb1416a810b0cae 0x220413984310056))) (q (q (w 0x95406a80d1093e 0x1c20981290222 0x13043b740d588ea 0x118c48e87dc8253) (w 0x1e9423a828d01ca 0x1cc40a2849b000e 0x203424f874f020a 0x1f72162c0d50922)) (q (w 0xf3c21784c908c6 0x43c1668b290e36 0x41439882c50f76 0x104c248849b101a) (w 0x2ce2162c0d508ea 0xe6e06a82d5886a 0xa042e4817b0af1 0x1cc2260c2e504f6)))) (q (q (q (w 0x1b5606a84c9820a 0x5243b78a850e1d 0x3541cd880d0daa 0x185c1e3808e9093) (w 0xa042e481750af2 0x20dc52b8a83027e 0x15e614682e501ca 0x1b542bc83150e9d)) (q (w 0xb14417839b1092 0x4a406a80070f4a 0x2c2c3dd412981aa 0x354162839b0252) (w 0x4a6197828481ab 0x195c27984790b75 0xb160158a67050b 0x104c1aa81291641))) (q (q (w 0xb1444041298922 0xb1612a871b0862 0x9d41398b1d0509 0x30845fb42858862) (w 0x10d43ab84d90bbe 0x43c21581b90eaa 0x1ccc0038ae30922 0xb1218ac493021e)) (q (w 0x4a4248810b072e 0xc5420984390086 0x1a7c30a412981aa 0x37c07686ec858b) (w 0x43c44c43158e22 0x10ac3cc874317ee 0x1bca1cbc5df086a 0x1fc03d870b0a66))))) (q (q (q (q (w 0x26443ad439b80ea 0x2e2c013898b0736 0x127c0218115085e 0xe6e090805308c6) (w 0xe6c2188c0b0eb5 0x126c021841308c6 0xe6e085810f0912 0x18141cd80e50e65)) (q (w 0xe6e24f810f17d6 0x43c1cd828d0ea9 0x104c21c8007072e 0x6ba1cbcc2f093e) (w 0x127424583551816 0x104c23187330eb6 0x6e431d85f510e2 0x43c08581110872))) (q (q (w 0x2b8c1cb84130a42 0x6be61780d50252 0x299a1cbc02b14cd 0xac134860909ea) (w 0x9dc21885b304b2 0x9a6244841304e6 0xe6e164816b04e1 0x11e65c082bf0d19)) (q (w 0x2aba302c1290a41 0x7a418f46d58eee 0x2b943018b810eef 0x9a405f825504e2) (w 0x10c0038413059a 0x14c40cf82de84d3 0x176429d84eb10f2 0x212616f8b1a8c07)))) (q (q (q (w 0x66c34682f11201 0x24741048848923b 0x1d9430187630736 0x306a301c63b04aa) (w 0x1d6c1ad86030026 0x19f432983530372 0x2fc02180d30c96 0x1c134875508c6)) (q (w 0x10e40878beb0166 0x34406a86050826 0x1ccc5718129035e 0x4a60d780d1021e) (w 0x2db2277c01509dd 0x9cc142802b0592 0x10c412a810b1102 0x10e402182690252))) (q (q (w 0x3540038413035e 0x8e418e40d58caa 0x172410b412985ee 0x9ec2608175011e) (w 0x23e41b8281027e 0x66a0d7c55f09f9 0x841c44217842a 0x2e3a134c3310862)) (q (w 0x1a0c0cd42858662 0x10c41fc89128983 0x192c355833706d2 0x66c33e86810d16) (w 0x17bc1ea8515042a 0x21dc08586251232 0x10e4021800705f6 0x1d8219bc0d50826))))))) (q (q (q (q (q (q (w 0x32432b43698986 0x63406a46038172 0x161c310418d820a 0x10c41538b3c8c0b) (w 0x42c209828504d2 0x63421b88730222 0x12c426184bb097e 0x139c19a418d81aa)) (q (w 0xa9e0bd8aaa84d3 0x4820c6c18d066d 0x212605980d117d6 0xc5a439c1f304e1) (w 0x4c2489c6210b42 0x95c0b8812303e2 0xb2c543827704b2 0x10bc261818d000e))) (q (q (w 0xe7433d86af0ce2 0x35425f84bb0772 0xc5a091c32f0662 0x2fc45a781f1921a) (w 0x161c2d446719846 0xac338833c8d5f 0x2a1c13b85b304ae 0x10bc0c681230596)) (q (w 0xee4343869b0d62 0x2e4406a84bb097e 0x12fc25d84b10772 0x24e4618412381aa) (w 0x19c621880bf01a6 0x247605f80d316c5 0x9cc4c8c1ef02e1 0x274c18e4aab84ea)))) (q (q (q (w 0xb2423c4b0b85f6 0x2c2c0cd826913be 0x2e4432586530cfa 0x23b4218867101a6) (w 0x11e612a8a8705f6 0x11e40918ad715c9 0x44408584bf0976 0x104c0c6800701aa)) (q (w 0x240410b86248247 0x3542588122831b 0x170440840d5866e 0x154c5928819065e) (w 0x1c06a879f0aaa 0x2cc55341238652 0x85e50d84311022 0x3fc40284630e51))) (q (q (w 0x48c3eb87670966 0x155c2dd8253042e 0x104c003879f0aaa 0x1ca219bc0d50f66) (w 0x1ecc1468479820a 0x35419b80070f3e 0xce41538810866f 0x20643eb8b4b0a7e)) (q (w 0x85c28c83290246 0x16ec12982870872 0x155c209810b0222 0xa342aa85530732) (w 0x1ecc19b81050e52 0x1e00380d50f3e 0x15542ab84131549 0x14c2003c00701aa))))) (q (q (q (q (w 0x14b206ac53d160a 0x2c0a091c531056e 0xee45c842178a86 0xcde29e8a6a850f) (w 0x1daa338c1770c9d 0x2b5e0038aa7821e 0xb940728143011d 0x263e172898e811f)) (q (w 0x792572c57303c9 0x1a7c56889990c9e 0x193e0e381cb043a 0x2b5a4dcc35b1371) (w 0x12443b04ad188ca 0x2c86568810f160b 0x1f42594c4b30eb5 0xe7259ec73d0926))) (q (q (w 0x295a403c835100e 0x20d617081e504be 0x15ea590cb210371 0x2bf42834b6d8786) (w 0x2e3e087876296ef 0x2fde3e889b91005 0x20cc604c4930e8d 0x1cf2605c4b10826)) (q (w 0x2fdc6058c1b8926 0x302e31c8ac497ef 0x302427384930e9e 0x43c3ad4c1f865e) (w 0x2fdc2908c1f1843 0x11942e4898f0a7a 0x1d406a4c2584fa 0x1f72613c19f038e)))) (q (q (q (w 0x309c5fb8521183e 0x119461285e50c72 0x9f434f85c30b92 0x10d41ed82811336) (w 0x104c5df4bf7931e 0x2cc612cb3d183f 0x2fde5fb8465131e 0x1d1423284931001)) (q (w 0x7225fbcbf7131e 0x354613c22100ea 0x295c0cf85cd0a5a 0x18d241ac2e5106a) (w 0x2fdc610815d14f6 0x20d2614cad71642 0x20d629e817502aa 0x10d406a84e509f5))) (q (q (w 0x8bc5564c2b865e 0x14f461580750392 0x18842be852c9857 0xb742ac8c2a9867) (w 0x20340ba815d057a 0x119429e85e50c72 0x30d611081c89857 0x15643778c271095)) (q (w 0x9ec12f826103ca 0x5e40ba81551856 0x29a2377c53d08ca 0x120c17d84fd0aca) (w 0x12c41978413091e 0x18e4377896302ba 0x10d441a853d0bca 0x11946148835167a)))))) (q (q (q (q (q (w 0x2b5c5908bf7086a 0x119424988028ddf 0x17540ae8a7b0e8e 0x2c8443f82e515ae) (w 0x1cf4249885c94d3 0x1bbc43f82e514d2 0x1bbe56b8b2117ee 0x2cc07284651849)) (q (w 0x1bbe5c78ad70dde 0xa044cd860f0a0d 0x5ec44d864e90bb 0x1d41938a9c8c9f) (w 0x5ec299864f00f6 0x2b5c21586ef0a86 0x1bbe56b84671642 0x1c7243fc1050e4d))) (q (q (w 0x2cc60f8a69820a 0x2c860828724953b 0x2cf60cf824d0385 0xaf44a685e91309) (w 0x2c843778a9d0502 0x139c56d4a9d8dde 0x29a44a6832f10fe 0x14f458184c897ef)) (q (w 0x2b5c54e8b2117ee 0x10d4215846b0dde 0x26344a64a9d8dde 0x29a454e815d0dde) (w 0x25363778b210dde 0x263631f833710fd 0x17244dc8c0b0e61 0x139c19780b304fa)))) (q (q (q (w 0x29ec0ae8431131a 0x1bbc4c6832f0826 0x10ac235810515ae 0x25364a686ef086a) (w 0x1cf454982e51325 0x29a24c6c0b3018a 0x1bbc59086ef129a 0x196457f8506929b)) (q (w 0x5ec2a184eb054e 0x264e1018b6c854f 0x266c14085090a0e 0x2bf24dcc17b0a86) (w 0xd62848507006a 0x1cc4393857f1649 0xd42728a69020a 0x5ec2a182171372))) (q (q (w 0x9f210bc42b054e 0xa9e2df85c3006a 0x225c235863f042d 0x25342a1817b054e) (w 0x1bbc56b84350856 0x16fe56b8461042f 0x16fc2e1c8950e45 0x8840e148958dde)) (q (w 0xa04048869f13d2 0xd4441f494d9336 0x8845678a43073e 0x68442083750a5e) (w 0xc54444437580ee 0xb9441b83750dda 0x151c21584930e22 0x12c453043758c36))))) (q (q (q (q (w 0xdd61ba872705f6 0x20fe2e98639112d 0x1c8c44a83750e62 0x2b5c10b85470dde) (w 0x5d40f243758b7e 0x16fe13d828104be 0x4141ba484185c2 0x160c0cb851886eb)) (q (w 0x22562b38b969113 0x170a4dcc4910e45 0x1bbc08285c388c2 0x1c8a521cad7042e) (w 0x1bb439d83150926 0x1dc03e8461020a 0x151c1ba8a430c9e 0x30bc3778ad7042e))) (q (q (w 0x85e23289be80fb 0x2d7a18ac5af168d 0xa3c55346ef9682 0x16a2521c00700fa) (w 0xb7a53dc5ad07a2 0x219c4df4a938456 0x290c00381a700fa 0xd8425f843880fb)) (q (w 0x5ec153889690cf 0x13ea54ec28f0a86 0x9b62dd843104da 0x13da0f8c2ff03e1) (w 0x8e43574afd865e 0x2bfe4a5807c8d5f 0x119457f85e90991 0x2bfe56b81b90c7a)))) (q (q (q (w 0x2e3a581c57d0a5d 0x42c4ef4aff95fe 0x95416682fb0222 0x2e5e06583e096db) (w 0x95417d811113bd 0x1c6a5fbc2cd017e 0xac4bc4c0b859a 0x69c5fb8c0a984b)) (q (w 0x13225fbc07d09da 0x2bfc5fb8c2788ca 0x2bfe0dc8ad70c7a 0x2fde29e85470fa9) (w 0x16ec13884f10c11 0xb342098bdb0b5e 0x1c400885f04aa 0x2bfc29044f180fa))) (q (q (w 0x69610e81a495ff 0x2bfa10ec1cb038e 0x221a57fc1b90922 0x12244434bdb8b0a) (w 0x13cc2184c298936 0x48423387f89857 0x30e649c8bc28ff3 0x2122568cad1119d)) (q (w 0x1194397484980a6 0x2b460828ad09877 0x13c624884ed09e1 0x17942e98b6d1019) (w 0x200439185430526 0x150c2f24b6d834e 0x13c42488b6c987b 0x13c603e8aff15ae)))))))))) (q (q (q (q (w 0x13c257fc293066d 0x13c60dc8ad1020a 0x352568cb7f030d 0xd4c58140d58baa) (w 0x19262f7864896db 0x42c21882850976 0x104c4338c3f8222 0x299c015843090cf)) (q (w 0xed41c34a6784ea 0x10dc56f8285073a 0x2fc25d84bf0222 0xbec0c64c4180fa) (w 0x34c0c6c64b0cfa 0x1f40858111034e 0x10c2621c4131066 0x19d432e4c458672))) (q (q (w 0x31261438430988f 0x104c625c2850861 0xbdc5b14c4d81f2 0x16145b74b6385e2) (w 0x2dbe32b82fb162a 0x298246ec2f111b9 0xe5c13b4c4f8602 0x1d44308439792f2)) (q (w 0x14823a8c5710682 0x31462788ad70c7e 0x2b5c628863905a9 0x2b240c64c5389e2) (w 0x314c088810b0826 0x1f406981a718a2 0x2b5c14980b30ff2 0x124c629892517fa)))) (w 0x104c218810f18a2 0x31b 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8120885333),(7,119860593524869),(8,954848893111279751),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(24,125355601207437),(26,70126147164364328548991125),(27,584377824689863854081204355269),(36,963883583378350217),(37,13825794191),(39,9076870068535266394247),(49,216195324518277137),(50,40136738021393),(62,761166616981053492),(70,65894021054729772913016965),(71,76471347307688872239112337),(72,9187550532977523703905),(85,92369177993256),(87,12081062043),(90,2515281262856001883397996347965444),(106,616563963369094323334083297414),(109,8264848494286016135264),(121,52232104517700),(132,2662693),(142,9408961004756541432034),(145,76775866388575340004229286),(146,1126021967331434643),(148,47),(165,8412530502476195242009),(166,9408965508355497582782),(167,32039744214490568699559940),(168,9224493560170953719986),(169,26642931716),(183,10773132750418941878276),(184,10773348923201055662084),(185,722987208006830026910370938884),(193,76473302878739515617616004),(194,1026915284316102788),(195,1026919682631049348),(198,636352262953839881368535474244),(199,60480052314153),(205,10847144907794660253702),(209,123151745196070),(210,126455716831366),(212,279256165802909733),(213,391853304319385607),(215,130298906443812),(218,486444288650321940),(220,16912449623),(235,307041168527758110209454997532),(242,102266259734690),(248,69827176136751),(251,9445872477612233072813),(252,8523404684932469547160),(254,71335183677961894706446504),(255,572017632325648415),(258,1067448230181314708),(263,56628137549862),(265,3355828239),(267,1121520014353686580),(270,70126183868677649702387846),(271,7047444454062500708488),(274,16913186940),(281,69825901232169),(283,3154370577),(286,68723436593188),(288,4026900497),(290,2751717393),(306,102266662445202),(308,56631627522125),(309,76473782489586229948162196),(310,36875964181948577387937845),(322,262470492295739760873408970758),(323,37480611550192178326708252),(339,611612505554079163135789801636),(342,1135011022027194523),(343,109413085282471),(346,756690505815466024),(347,139654017376430),(348,1108009767241474203),(354,9445872513896116764834),(362,139644487065687),(367,1139514621251829917),(368,851279847053607069),(369,69824827482185),(373,4026867729),(374,623978001639660807331530440857),(391,2080959),(392,619044376919506660841263349906),(394,304565289925071005038953218084),(400,887298196832829572),(401,896305396087570564),(402,950348591616016516),(403,124804368744580),(406,17946728128607861300258961841545658412),(410,55531914567757),(411,1153058409308160169),(413,11953868506667541897220),(420,4543769842966944693432111093366920),(422,954875284611965060),(423,56631426072617),(424,1026937276964839556),(434,77078356079854138502127764),(436,1008876141962584151),(439,9408884439714182586569),(442,68915560935097436474105941),(446,963883583378350214),(447,1035941177416278150),(449,55528894357545),(459,2028451434957481460533086279319558),(461,55528894382125),(462,1837526928123871308),(464,923326993851793540),(466,123159664394265),(467,932334193106534532),(469,8560320698774472663204),(470,986377388634980484),(471,119860593524899),(480,8264866510883816996895),(491,37782953658532082641051652),(493,101167217795220),(494,1842030525603495980),(495,1148557009912316094),(496,1144051209650290712),(498,4685968447312394502206),(499,1076477972109123718),(500,8523849822),(511,53332622778385),(525,14647120165776485146642),(528,65977140830280),(532,68726255288380),(572,10201423959),(575,1148555905367113890),(592,32040076400019976550449180),(608,15089896044747857125382),(612,139648178307159),(628,139104998785065),(631,981897982156013608),(632,1135000021944164437),(648,8389115963),(649,123314344747334449358217264),(656,15033172055),(659,15034138720),(663,1071984270166769830),(665,1031423831812808851),(684,1040433780048076967),(685,631419243840446821342454792354),(686,43984559145005),(693,563005485335814217),(694,633902378470167534939766292628),(695,13429788191944442740780),(698,8449626711987856973988),(700,9334867745749058429081),(701,138554371571884),(712,13503584176538181550126),(717,131407076245678),(718,139654017433774),(735,56826302738953897734586516),(736,1040457421158785193),(737,9298280519967949103128),(758,810731501514899477),(761,110621361560689984511000617),(767,9076816018191502762162),(769,1842018978516606982),(770,69827176153135),(773,14647097629632178044934),(774,12080021529),(787,60480052420678),(790,77380661420849021262217422),(793,1153061708313116862),(794,15435874391),(803,213856219611140),(804,69825901346907),(805,216055242866692),(806,74960337607122626161082516),(807,76473118411300978417803400),(808,1751958533056086060),(809,222652312633348),(810,17046683735),(811,224851335888900),(812,76171514145718916993065096),(815,1193512179262144556),(816,122405215083602288457072644),(817,3350793),(819,3099287206958400061444),(820,3318037),(821,3350805),(822,212944426952098962589981130756),(823,3318039),(824,9335097462319832473769),(826,3219749),(827,3252517),(829,3350821),(831,3252519),(833,3350823),(834,1769972931565568044),(835,1751958535203831884),(836,1783483730447679532),(837,1769972933713313868),(838,1819512527466643500),(839,454900949786730537),(840,3219773),(841,69826371133471),(843,3350845),(844,80273342496875),(846,3252549),(847,1139514621721690274),(848,3318085),(851,3252551),(852,3285319),(853,3318087),(855,8523710511),(856,1824016129241759820),(857,1783483732595425356),(858,756685010740740136),(859,224307217989731),(860,69218419646861845674139796),(862,684593876161511445),(863,67623992074276),(865,16912310325),(866,3318109),(871,3318111),(872,1026900988382969956),(874,77078356093389130800840861),(875,900800198816596040),(876,954843394345042004),(877,1143994578694602878),(879,37480722248671019093557292),(882,963850593599782998),(885,1035908187637710950),(886,684627416702812184),(887,30830560059390264262836228),(888,810728206269186100),(889,657604719426961424),(890,486444289657053225),(893,262461424171356899302904479748),(896,1153060609606844620),(902,1121523316177813670),(909,4026966036),(917,328789163828871193),(925,8449437547607555735699),(936,9445872504003733594313),(940,80273342496798),(948,6375989296),(954,8523317279),(955,4026900517),(957,14362001471),(963,68726255329297),(968,69822545387549),(979,1319623417410527310),(984,8412526029114077519893),(986,6936696433976766767237),(990,9371972920119111884869),(991,507921),(992,13422362687),(993,16643981337),(994,64380760554111020678324294),(995,9261305965378909757502),(996,8523595835),(997,14315051745353585434628),(1012,43985767292969),(1020,616549756387541806818580299792),(1027,2150190462954941784721315720216580),(1042,9408979023552627589310),(1044,1144034165945630846),(1048,491551),(1049,463922444504809545),(1050,2821383229730023719017274404599571383349125273),(1051,6936804533563372576901),(1052,69827377741886),(1053,69827377684511),(1054,69825297276990),(1055,9408979025202364457129),(1056,55617266207346879662104724),(1057,382838957232504857),(1058,46733271146521),(1059,13422362649),(1060,455608179411777897988442202121),(1061,1071984270166614182),(1062,69827176489022),(1063,1153061708313116883),(1064,8781695141208057897161),(1065,140204713017569),(1066,9408979025203304448222),(1067,140204713124076),(1068,60480052568134),(1069,65976335400984),(1070,636377653311096762276567613588),(1071,65977140707352),(1072,1121479876542005272),(1073,1580821749363753036),(1074,140754603188412),(1075,38387305946426698801684500),(1076,84119082680392),(1077,1013427574170894408),(1078,454910296507842580),(1079,74357498236005668642955430),(1080,1153060609606459549),(1081,490925348289396781),(1082,1148557009912430780),(1083,8523825246),(1084,140204712927420),(1085,454910296977907782),(1086,689132662241525788),(1087,126454038577239),(1088,3557064724),(1089,139104999669869),(1090,136905774579798),(1091,32039854985043497118449708),(1092,6913015855),(1093,959370087072440467),(1094,14362001456),(1095,7896039713597162946600),(1096,84120693293128),(1097,1148557009912398008),(1098,37782953730596274151309358),(1099,9445854497302006636713),(1100,725165861937872926),(1101,1044936279962443912),(1102,140754468438125),(1103,69825297342526),(1104,1139532766213980314),(1105,46733808001044),(1106,38387490413869084560539692),(1107,1040445326731427912),(1108,454896551270359060),(1109,68727664902197),(1110,491561),(1111,507945),(1112,1040425),(1113,954848891298914388),(1114,9187433413538822389784),(1115,8523235366),(1116,10201038872),(1117,454896551270432809),(1118,491537),(1119,14227767337),(1120,1134992876326625365),(1121,8560320698775009566884),(1122,1652879343401680972),(1123,8523595814),(1124,572013784035156009),(1125,8523218975),(1126,9445881522749001547998),(1127,10201260056),(1128,900803498021822473),(1129,32039670540121858879045636),(1130,262474420013228281626552745988),(1131,1044961022799282285),(1132,65894390187793823386845316),(1133,15033171993),(1134,222108462866476),(1135,14362542104),(1136,4026966052),(1137,53331213451272),(1138,68726255132717),(1139,136903493091352),(1140,572010484829143110),(1141,68725181423641),(1142,8523259942),(1143,14227767321),(1144,1040432),(1145,6510329929),(1146,9335097462319832735940),(1147,1108003719927611487),(1148,9335097462319832735908),(1149,382835108740366361),(1150,9335160511064274591891),(1151,60480052248614),(1152,4161183782),(1153,109406776270916),(1154,3800484189480675614761),(1155,69825498578975),(1156,59380406575172),(1157,846777897163399315),(1158,69827176046639),(1159,454892702644117542),(1160,9335160511064878760114),(1161,572024230200721468),(1162,92369178320920),(1163,8389042224),(1164,69825297104934),(1165,11208220725),(1166,262468980142228457770855866374),(1167,328789163828887577),(1168,15905701936),(1169,8389115957),(1170,6510329873),(1171,53331213467656),(1172,436889300727308313),(1173,17047404670),(1174,8389607469),(1175,68727664451629),(1176,572025880340578364),(1177,8389042217),(1178,7248551953),(1179,109410601533513),(1180,218254266122244),(1181,810717758425391156),(1182,1026930674592751688),(1183,117656267702335),(1184,9445872431974916202537),(1185,74357498236005667501834374),(1186,3557081119),(1187,9076816018191838306482),(1188,1450046),(1189,68727664844853),(1190,344407132251449542494082802584599095574625),(1191,46732801245209),(1192,68723033915428),(1193,563009333827764284),(1194,9482747975546707083364),(1195,2751774756),(1196,1130506872711053460),(1197,55528894308390),(1198,454916894383218758),(1199,16912449561),(1200,17046683673),(1201,1144000075715584085),(1202,14362001433),(1203,756674562896945192),(1204,1062975421308764229),(1205,9445881522749001547966),(1206,1753113),(1207,846777897162416149),(1208,92364815532057),(1209,117661971939353),(1210,40133852299269),(1211,29138735923205),(1212,382843355748802580),(1213,9445872513896787853474),(1214,463922444504735782),(1215,311992929939422362203222278174),(1216,136899466002462),(1217,572017632728367166),(1218,68727664844860),(1219,9076870067985174544455),(1220,9076838540034976899143),(1221,68726255288356),(1222,42041886243822744505137333702022602773),(1223,9334881263145278742681),(1224,10773348932546904498180),(1225,138554371514557),(1226,633901771609009859601386586180),(1227,1035944471051493460),(1228,1022420481855627428),(1229,1022418282630906004),(1230,8781690634858913120422),(1231,360328106927792145),(1232,56631627333679),(1233,69826236964912),(1234,9408965512753543241791),(1235,9445881522749001416894),(1236,53331481927688),(1237,463926292795432998),(1238,9298185943824139460677),(1239,91812442480676),(1240,26642423812),(1241,69825498669118),(1242,1837526928593731665),(1243,1823973793681547270),(1244,1008889887804006424),(1245,60479918178381),(1246,15944596389893),(1247,98966247759924),(1248,1139548157295329328),(1249,3221561352),(1250,876592),(1251,14905536726140107472942),(1252,3726602628795891785736),(1253,77380661434351023514378446),(1254,1548336),(1255,16643981375),(1256,75319768064036),(1257,8523227183),(1258,454910296977907720),(1259,70126220825214540153864254),(1260,15905701968),(1261,69825297080351),(1262,876624),(1263,247606748421128088847904817158),(1264,16912310332),(1265,69825296998447),(1266,1819512527668027438),(1267,7181475876),(1268,1139542110049312935),(1269,6913015815),(1270,46731995848709),(1271,59380540940324),(1272,463924644064911433),(1273,56631426293839),(1274,59380540940356),(1275,6778626084),(1276,9445872479811256221844),(1277,8523702366),(1278,55531914502212),(1279,9076870067985376272585),(1280,6913040391),(1281,140754468946029),(1282,69827176439887),(1283,26391030702085),(1284,8523849787),(1285,563005483322417188),(1286,8389091359),(1287,631425591586668718407550746814),(1288,454889953395154949),(1289,968391031027835037),(1290,90716957876292),(1291,572024229395554366),(1292,3221610527),(1293,7181475908),(1294,69826370846779),(1295,756690507694317608),(1296,1819512527466668073),(1297,981902380337037398),(1298,1108007568553976006),(1299,8264952076524132671509),(1300,1787975784061984793),(1301,14942434715138039472204),(1302,14610393321811267543116),(1303,12913288357382309134366),(1304,13422108697),(1305,68726255386672),(1306,14966071369),(1307,103366442524835),(1308,1108007568553951303),(1309,74357498236003469619675302),(1310,5132058759699407531524040141357188),(1311,77380661420850670529659086),(1312,69827377872990),(1313,6678482521299838738484),(1314,53331616145476),(1315,8389001261),(1316,12027664488512367419431),(1317,6912622639),(1318,3910970977696532865028),(1319,56631426162767),(1320,53331683303455),(1321,88255311515560969450618884),(1322,1040444),(1323,6936791021115223023769),(1324,454910296508121096),(1325,68726255288373),(1326,130298906689604),(1327,56631426146377),(1328,69825901346878),(1329,69825901371423),(1330,77078356093389130800758808),(1331,2028451434957481429006239620284422),(1332,109961364037704),(1333,1153058409375654072),(1334,6198813158030546354216),(1335,53332153073695),(1336,6789122481387425898629),(1337,1121526065091354820),(1338,1121514515990118440),(1339,1121527164602982497),(1340,454917444139032612),(1341,7248404528),(1342,69827377872958),(1343,393247),(1344,1121523316177100897),(1345,8449455562006065258644),(1346,253969),(1347,46732801359901),(1348,70126147096801536703266948),(1349,9445872502353392214173),(1350,45943830283361617287807000),(1351,574468863618817452035002777672),(1352,8707908163812835532964),(1353,9335128966624020021405),(1354,9187325324955051303060),(1355,8523825262),(1356,130307430326444),(1357,335903),(1358,77380439965325850861543593),(1359,81917643235378),(1360,29140413816852),(1361,3557007380),(1362,67076786634805),(1363,16643981399),(1364,16913375373),(1365,88255274419400942389723140),(1366,8523317296),(1367,9408979012004332454045),(1368,7382573073),(1369,138554371571901),(1370,4161241129),(1371,12684083241),(1372,7382630441),(1373,499955090552553521),(1374,5213205741062439599101694346436777),(1375,1548350),(1376,1564732),(1377,29140279664661),(1378,9445872513890747433028),(1379,4160987157),(1380,4685936918815998361673),(1381,815235655193903188),(1382,8301958157414907936913),(1383,139654017433777),(1384,4706083584322330994628697534021797),(1385,9408911461862038323398),(1386,224307687710798),(1387,16643711061),(1388,71335183677961894102401192),(1389,68726255534148),(1390,5167980614),(1391,1842018980395655174),(1392,981897982155882520),(1393,1245271),(1394,9335119980315284979874),(1395,2150175605558518084894544191930412),(1396,16040902799),(1397,12027736547755672788998),(1398,14315123785353289572356),(1399,53332153016351),(1400,8389115933),(1401,1564720),(1402,9194119188),(1403,136351858229289),(1404,139104998924305),(1405,75566682310035130728202418),(1406,486444291670581321),(1407,1153058409308037273),(1408,1130538761300140230),(1409,1044962120431878255),(1410,123153691615262),(1411,140754467790909),(1412,15906668685),(1413,1040431),(1414,307041169597786376019986972700),(1415,75321915809860),(1416,140204713124028),(1417,55528894308372),(1418,1837526928593690702),(1419,9445872501803636400285),(1420,8744783615018199654548),(1421,77380587534761644086501524),(1422,454892702778163205),(1423,9408979023553500029150),(1424,125354526933079),(1425,4094124070),(1426,495452590436966473),(1427,495452590638293065),(1428,900773258164101192),(1429,55531914502217),(1430,55530907869257),(1431,1108007568822427846),(1432,1148539965468762310),(1433,13503584176538181550119),(1434,56631627382820),(1435,53881573187643),(1436,139652338819167),(1437,9408884439712303276198),(1438,70126220762169095992148113),(1439,1148541614467727558),(1440,5369094183),(1441,37480759142159166646894668),(1442,53882177339442),(1443,262473817321413092963657302052),(1444,69826371084375),(1445,30830486416546749686530052),(1446,382851053470777349),(1447,314468810017979606455237853228),(1448,382838957635182617),(1449,1153060609606647981),(1450,6510329933),(1451,1117009813630009368),(1452,136903492550680),(1453,117106042126360),(1454,136894969708568),(1455,30829305680793252013326340),(1456,1571814550109012044),(1457,3910993494593413103620),(1458,55617081717386495296479377),(1459,6789194545579271716903),(1460,21761550277852453192908804),(1461,21762140573662811898560516),(1462,1044962118283944007),(1463,314468810091766587695193702404),(1464,60479649685552),(1465,136905774579814),(1466,1008926177124515936),(1467,574473397570472579475550011524),(1468,222108462841897),(1469,436896997912944708),(1470,454892702778335252),(1471,8560118009301034123397),(1472,247606143699950350403966746630),(1473,69827176529999),(1474,11275001896),(1475,103915929854108),(1476,8560329705974398263431),(1477,1918587497650908610564),(1478,14610298741271156154444),(1479,15301640279),(1480,37480611550192178326765596),(1481,56629010014249),(1482,69827377815614),(1483,76775977037456851046146069),(1484,56628070391816),(1485,32040039452484234213965868),(1486,463918595744276548),(1487,1153061707239112815),(1488,10773132750418941878293),(1489,55531914371117),(1490,1842030525804879918),(1491,32040113270986826156777518),(1492,309517049676330112222100930606),(1493,1319612968828518444),(1494,1652879341253935148),(1495,274854729056008854737420501036),(1496,69827377856572),(1497,7859159753297432559769),(1498,69825498636361),(1499,8523849831),(1500,32040334510303126428524548),(1501,382843355748802585),(1502,32947139749155317058322478),(1503,454910297112125460),(1504,218257957265417),(1505,1783483730783207455),(1506,3726625148993857298457),(1507,454917444138770437),(1508,8523726907),(1509,262460819450183666109136388100),(1510,7248412713),(1511,1837537374558232670),(1512,224855966556164),(1513,1153061708313116735),(1514,13429788191944442781740),(1515,262470492037476330044412796974),(1516,69827377815646),(1517,314470321581096005162198482988),(1518,563006585048834121),(1519,4161241133),(1520,60478508638253),(1521,7382630445),(1522,32039854985043497118474284),(1523,32039854985043497319833649),(1524,262474118076930293647676858374),(1525,725163659088871452),(1526,8389509197),(1527,110016824872912474828537900),(1528,1819524075560099884),(1529,123315119551120140694773822),(1530,69825901084731),(1531,1121524411662123080),(1532,67627347927078),(1533,274854728576352975323606138924),(1534,725163654659670032),(1535,262472608100423055156992917548),(1536,56631426015279),(1537,1567320846488952860),(1538,123615321566895229081010180),(1539,8389492795),(1540,1035913683048079445),(1541,8389042196),(1542,1548319),(1543,68726724984891),(1544,876585),(1545,1040491),(1546,1639378441399468076),(1547,7248404551),(1548,8389484597),(1549,900805693891321928),(1550,69825297104943),(1551,454911396825079828),(1552,13422485576),(1553,55528894341140),(1554,3136216737647807332357),(1555,1144051209650290775),(1556,37782842955549641307177004),(1557,3726688205987186515988),(1558,29140078370836),(1559,12080308276),(1560,1783494179029688398),(1561,609136625549358410580089585726),(1562,72241877839982844467003528),(1563,46732801286149),(1564,32038858707716387775758340),(1565,1135044010395533336),(1566,9445854497301805334697),(1567,2576128494085140615856159776645140),(1568,418462120584368930817686708245),(1569,418462120584364427218059337749),(1570,454910297111691269),(1571,2400521),(1572,2515281263158676100723159223992340),(1573,2150158272886847717547753259286534),(1574,2150158273491421307819510439510022),(1575,69825901346847),(1576,9482387620504294580309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752832,get4 s2752832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x634629c33116dd 0x1d6c085811118a2 0x233c0878ad708ce 0x31462098430831b) (w 0x13c431c818d0ca9 0x200a0c6c10515ae 0x3156149833708ca 0x217a62bc3f91721)) (q (w 0x32c00384b11882 0x217c6218c4180fa 0x310e03e80cb000e 0x310c2098ac90c69) (w 0x2b5c0c68293066e 0x1c0c0a187f898b3 0x119c62c873d124a 0x3440598ad70526))) (q (q (w 0x233c6218c4100fa 0x312a3fcc07d0196 0x12fc25d81110216 0x1c4a620c7f90826) (w 0x104c620883318aa 0x414087818d15ae 0x4440858c529883 0x31063fc8c4118a2)) (q (w 0x310e62080070841 0x42c5338c4516dd 0x9546208c430222 0x1fe603e84130ff2) (w 0x9b613685e71589 0x233a1f0c3e11019 0xcbc1364ac598aa 0x2002136c41309ce)))) (q (q (q (w 0x174c1498465187a 0x217c136810f0e26 0xf860038ac507c2 0x11ac14983370ec9) (w 0x2b1626c842b0702 0x2fdc2f282930e25 0xf840878ac496df 0x13c456b818d0ff2)) (q (w 0x2dcc5b7843500fa 0x2b5c0c687f9021e 0x2dbe3fc8654958b 0x174c1498c3d0ec5) (w 0x2dbc136846b021e 0xf8426c8381158a 0x2b5c03e84f10ff2 0x6362158435031a))) (q (q (w 0x1c4c1f0c4670eb5 0x41456b810f031a 0x18642af86f4831b 0xbec5c944f1885e) (w 0x1fe62db85168deb 0x269a27cc16509f1 0xfae2fa862f07d6 0x18421f3c3e71285)) (q (w 0xc44ac462f8ae2 0x250e5df88108063 0x256638b84670f25 0xc52562c4930e95) (w 0x189431185870b0a 0x60c284431593b6 0x20c44d41838a0a 0x2dbe44e81b49137))))) (q (q (q (q (w 0x6400780150dad 0x253c4c8884497ef 0x23d61a088f49323 0x53a535c29514d5) (w 0x53e525810b05e2 0x1ec25b6c18916d9 0x22ea620c7d308ce 0xaf44544c4384aa)) (q (w 0x119c59048a996de 0x18525b7c8a90fa6 0x232c3b14c45939a 0x56c1884c4b848e) (w 0x1a3a188c01702b2 0x310427882bd085e 0xaf434744f196de 0x2dbe24987448d1f))) (q (q (w 0x1d52620c59b12d5 0x13c45c24c518966 0x314e31c865489e3 0x279262acb13171d) (w 0x27941384c598ca6 0x9540b281110ca6 0x2fc0698c5b8706 0x255462fc82718bb)) (q (w 0x2f6a4aac6390c02 0x27ec62d4bdb8b0e 0x318606980bf0962 0x318431f880518b5) (w 0x25545c780bf01a6 0x13c65c284f118aa 0x7941e58209110d 0x17dc2fc85731052)))) (q (q (q (w 0xb2415f86150c32 0x1e34413831f057a 0x20a42fa8c449053 0x15062a087511053) (w 0x17d430885711051 0x120c24785410fba 0x1d462fc8ae48a83 0x13c421082470a81)) (q (w 0x25c44ac442198a6 0x29dc39344218842 0x299a2a0c57d0afe 0x104c12a81110216) (w 0x1892414c4f109da 0x32c17d84670a82 0x30744f249558962 0x34c17d81110ca6))) (q (q (w 0x25663eb84b1017e 0x2564533c7750eb5 0x20a4065885f12aa 0x2c52210c42109e2) (w 0xedc36f44f187ba 0x41423387189053 0x16b2210c4210f52 0x2efc40b85f51406)) (q (w 0x25561fe82470826 0x29dc4acc57d1571 0x25561fe89551407 0xc6a572c4131065) (w 0x21d44b582bd05de 0x15f45728b73103e 0x25542d685ab0abe 0x205a43ac3fd048e)))))) (q (q (q (q (q (w 0x1a3c432495598be 0x29bc3b1496b865e 0x280c1fe895512d6 0x2b9431a496b87fa) (w 0x215243ac87512d6 0x129c16a85d312b2 0x1d5216ac87507fa 0xb7c30a487594de)) (q (w 0x21d61fe887492b3 0x21d24b5c257110d 0x1a408b42d585aa 0x14dc2328a6a90eb) (w 0x2e5c2098bbf102e 0x2e3a537c2d5101a 0x2a225b9c413177e 0x5640068151069a))) (q (q (w 0x17d431789590a6e 0x14dc275811d0b2a 0x2a2612a8a8692b3 0x18bc5704b978e86) (w 0x119443a8a65099a 0x4742c98959172e 0x10ac5b9853709d6 0x233a4acc5f50702)) (q (w 0x2dce2908a6588ca 0x29bc16a89590196 0x18543a8861892b3 0x309c406475185be) (w 0x6540d84a6f85aa 0x8ac4bd419580b2 0x10e4253885507be 0x17d43bf880306b6)))) (q (q (q (w 0x1d925cbc4130ba6 0x1c9a613c0ff15ca 0x31162098c271066 0x8ac1d48311155d) (w 0x129c42a83df147e 0x10ac5cb8465188a 0xc462e985f5086a 0x25ea1f5c3eb1881)) (q (w 0x104c1f588330f06 0x21e242ac5d30bea 0x21565cb8855170e 0x2d4c174c2ab05d1) (w 0x28fc1cf85f510f2 0x2e5c42a84a707be 0x1cca188c5f50622 0xc445374855821e))) (q (q (w 0x1c5a188c2d512b2 0xb543cc897108ca 0x2efc62542d58622 0xbec31243118826) (w 0x25662588a770afa 0x232c3b243118622 0xc4420982471592 0x200c1b488328623)) (q (w 0xb54188852092e3 0x104c5df8b20947f 0x60e1a6818294df 0x29bc535c53714d5) (w 0x3122537ca3f08ca 0x3132557c4bf0976 0x309c25f84bb0206 0x20ca081c247138a))))) (q (q (q (q (w 0x27140818727155e 0x4b42098601048e 0x1d1a081c46509b2 0x91c4e288671512) (w 0xb5451f8a6f0206 0xe740d58ade8207 0x10bc247848305c6 0x4820d5cc611022)) (q (w 0x201462e44bb8286 0x6ae0d58801097f 0x40c0d589590a41 0xd7447441ab85aa) (w 0x120c171839d15be 0x91c4e28413091e 0x104c0d5897106bb 0x16aa0d5c10305aa))) (q (q (w 0x130c2f6461d8c3a 0x1ca462e87b08987 0x11940818a6b0196 0x130c41945ed8356) (w 0x119406584130e4e 0xb5408181ab0bda 0x280c4064103970a 0x2b920d5c6390c7e)) (q (w 0x6ac16ac81f1672 0x104c21a8bbf102e 0x18e431f880d07fa 0xb5453b89548357) (w 0x91c0d58b710afa 0x18e431f8435101a 0x29cc19484308357 0x91c20985a90abe)))) (q (q (q (w 0x104c5df83111002 0xd4c1b4843885ab 0x13ac16a857d0a56 0xc4440085d50a6e) (w 0x104c5df863f0356 0x18fc209831112e2 0xd7425f42d58356 0x79c56c43118c7e)) (q (w 0x16a41fc855f0dbe 0xb8c30082471572 0x14ac1a98438897f 0x104c25f84c38afa) (w 0x130c5a444bf89d6 0x175429b84eb097e 0x200420988331006 0xd74188836906ba))) (q (q (w 0x40c31f81ab05aa 0xb5611c89e48357 0x1e6431c8bb50f49 0x30bc0d581030c7e) (w 0x6ae55381038842 0xf22188c581175d 0x15c41a0840b0116 0xd760af82708683)) (q (w 0x6c2071c0e30f69 0x134c598436980b2 0x12fe2ee89fe8843 0x15e2261c5dd1475) (w 0xf6c4204579828a 0x1ec625c89248bdb 0x22522dfca370b7d 0x15445de47b58aa2))))))) (q (q (q (q (q (q (w 0xc462a983109083 0x2532107c197041d 0x279c5a34867851e 0x242e172890a912b) (w 0x10cc28182011531 0x9ec2e486170b9e 0x140e17280ef0502 0x2fca4a6ca8b162d)) (q (w 0x14f4433495593f6 0x144e4e2851290cf 0x2c424a0c32f1281 0x119c610495985ca) (w 0x124c399497195c6 0x43c43282e513f7 0x4145b989ff8c72 0x233a51dc1030caa))) (q (q (w 0x195a51fc10508ce 0xcbc4718b1500c2 0x18942a0872514d7 0x12c417181110216) (w 0x150617d87290e46 0x17840c282010c25 0x15f40908091005a 0x12c4492862517fa)) (q (w 0x2efc400402d85f6 0x17242e6802d0bc3 0xb94072898f152a 0xa440878413025a) (w 0x2dba016c1050a82 0x444085855314d6 0xb8c17d84b10c4a 0xb6209802d0bc2)))) (q (q (q (w 0x1d842588a810c49 0x43c17d802d0a83 0x43c4648764805b 0x178461f88028bc3) (w 0xb412382e3138a 0x414532402d8826 0x25c45c2802d05c7 0x632016c1031476)) (q (w 0x1ecc03e46138fae 0x184e2a386129193 0xf844b8c7290319 0xf860168105021e) (w 0x63203ec7d700f9 0x250c0c64a3b904e 0x29ae408818c9287 0x250a537c63f08d5))) (q (q (w 0x1eca4a1c4130a86 0x6342ab8555154a 0x29ba540c02d0826 0x5ec54e885d0232) (w 0x29aa08cc28f0c9e 0x10d41c08119183e 0xf8454089430856 0x16a2016cad7005a)) (q (w 0x2eb42c843e183ea 0x250e0b1827490bb 0x185a535c22f16cd 0x742e481850402) (w 0xb944c78b8b152a 0x99c08a80b3025a 0x2e2a0c2c1110522 0xff424989d500c2))))) (q (q (q (q (w 0x99c08a818516de 0x6165c28c210222 0xbec08785410bc1 0x148432a8185170a) (w 0xb45718a3f0206 0x27fc0d54103954e 0x40e2908aa70206 0x13ac29b85930239)) (q (w 0x40e1718102830b 0x2c6409f80310c2d 0x40c553403185ca 0x6ae5fc884c8207) (w 0x2322100c9710205 0x40c01682010196 0x1f722a0c4670403 0x20422f0c6131126))) (q (q (w 0x30f40c6881904da 0x178419b8a3b0ba6 0x40c1008c530526 0x1fc37c426d8a82) (w 0x12c44928bfd0242 0x43c06887610526 0x9b401680b30206 0x119408188c90402)) (q (w 0x1dc19040d18402 0x1ae439d864f068a 0x1dc23c837480ef 0xb4059828f07b6) (w 0x29a408180d10c26 0x1dc1c0846a80ef 0x1f203bc42b086a 0x344081826708ce)))) (q (q (q (w 0x20d4433407d80ee 0xdd440c87490baa 0xb405983db0926 0x10ac21a83810232) (w 0x34403b807d051e 0x28ec2098ac90206 0x40c068883f00fa 0x1dc4028a4280ef)) (q (w 0x1de08180d104ce 0x15442aa8afd1021 0x1dc2a1818d0233 0x218203bc10300fa) (w 0x1364016898d08ca 0x1dc068828f08c2 0x2c9c408402d8206 0xb40c685531032))) (q (q (w 0x18fc2308a9d066e 0x344147842b00ee 0x8e41ee402d8206 0x1a7c2df40778486) (w 0xb60168ad680fb 0x23a448c8b6d0c49 0x1c01640d18962 0x40e0698c58805b)) (q (w 0x2e02100c0e50bd9 0x1bea0e7c1cf057e 0x9b6611827702da 0x1ac457584770871) (w 0xb43ae43378d56 0xf6e15f8a2086eb 0xb5618c82d50639 0x14e4461441397e2)))))) (q (q (q (q (q (w 0x7a42d6447989d6 0x91c465454183e6 0x17861218bf08b7f 0x1a32136c9e504d9) (w 0xc7a309c2c1059e 0x13ea2f0c3190bc2 0x7344f246b9804a 0x9ca209c4130bc2)) (q (w 0x1ddc13b45e184ae 0x20f4068473b8592 0x179c61940d18962 0x6ca3bbc5bd0b8a) (w 0x6419048359586 0xd2c1a383af002a 0x21861778abe8697 0x2482433c69b067d))) (q (q (w 0x49400c48c38432 0x232607e8732824b 0xe7e1cf83a309ad 0x444123823916bd) (w 0x35a26bcaad11da 0x2402474c6470cca 0x2da2490c3070316 0x6b40d9803d014e)) (q (w 0x25c657c8247140e 0x8341788497110d 0xc640f484af0952 0xb2c13888f3063e) (w 0x2a8c00d498d84aa 0x275622c8ae28037 0x39c38d82cb0e85 0x33426b49ff8166)))) (q (q (q (w 0x28ee08582cb0e36 0x1c6c138802709ad 0x10ca26bc10b04aa 0x2c6c2e3877709fe) (w 0x135c15e86150c32 0x27fc51d874317d6 0x23b417d86430312 0x1ebc406810f0a1e)) (q (w 0x2952219cae313aa 0x117c21944d78596 0x43c3ae443395c6 0x10ce016843309ff) (w 0x25f23bbc55f12d1 0x107c2e849698326 0x5640ad83af083f 0xe7e1cf870093ab))) (q (q (w 0x2de2380c3af0649 0x8c418e49ff8c26 0x21da4ffc9ff05ee 0x16a251dc6150bce) (w 0x1b7c4438a3f8432 0x29a608588e89487 0x1f7422e80ff0e61 0x1dca537c4b311e6)) (q (w 0x11743c94a37946e 0x22b40558c5111e6 0x29bc3b74a81857a 0x28ea537ca8110ca) (w 0x28ee5408a6f0962 0x28ec3cc82471399 0x2734432880c939b 0x22c43cc48659476))))) (q (q (q (q (w 0x2372432ca3b10ca 0x273618f83190486 0x185a51dc8f30f25 0x29be15e86131186) (w 0x4c2540c31f063a 0x7e0608117003e 0xaf435883fb1381 0x1292060c31f1502)) (q (w 0x2a2e4fb813196c2 0x26f254ac05d17a1 0x1744bb49bd80ba 0x16041b088589533) (w 0x185c4618886953b 0xb3c160831d0bea 0x30441fa8643057a 0x137424388ad048e))) (q (q (w 0x136443285df16aa 0x25c40da48c3970a 0xcdc4e341b582ca 0x6d40eb816113de) (w 0x10c2af85a90432 0xaf414f84390c2e 0x2c34456831d0832 0xff4123802d0c02)) (q (w 0x17d430d8115036b 0x177c32184dd1822 0x2e1446184d910ca 0xfd426e433796aa) (w 0x13a219bc3371187 0x177c32184db0bea 0xcdc5c284d910ca 0x25c62b18bcc866f)))) (q (q (q (w 0x22b418e86b114dd 0x1374243824707ea 0x1c4a4e3cc1116aa 0x8440d6816717a2) (w 0x12a4257839d110e 0xb04167831d0966 0x271c6088247115a 0x177c32184970bea)) (q (w 0xcdc5c284d910ca 0x2d2c19d89f482cf 0x157c02180f90d46 0x284430b843917a2) (w 0x4c40da82bd0832 0x180426e88f3115a 0x30440b38247005a 0x190c2fa861b170a))) (q (q (w 0x3e626c88650bbe 0x3e20dac3fb12e1 0x4c207cc8c316aa 0x59c5c28c11095e) (w 0x180401680f90952 0xc7a07ccb85036a 0x3020b3c2cf0476 0xaf44e083f5090e)) (q (w 0x190c2fa8811115a 0x91c26c88650bbe 0x9aa060cb8501f2 0x1a120dac0e70286) (w 0x6d459043378592 0x2be438588ad057a 0x2e1406087450bea 0x136443285df0c86)))))))) (q (q (q (q (q (q (q (w 0x18419f40c181f2 0x3e61fe8927070e 0x17cc2c881cd0dbd 0x1a6c37180f906b6) (w 0x2d0c2a986870d16 0x27441c940f987fa 0xd0c23c853902ba 0x1434275854c836b)) (q (w 0xca42af815d0a16 0x19c4cf85ad0366 0x1d52033c3810492 0x13b4016860101f2) (w 0x12bc25884970182 0x3e657788f30952 0xb041ee86df147d 0x26d41fa831d059e))) (q (q (w 0x2d5426e8247115a 0x1f5c24386010677 0x13b407c87931652 0xc7207cc45d0182) (w 0x23cc3c982470f82 0xef45e687548687 0x4c42a98b428be7 0xb430083fd0be6)) (q (w 0x12bc25484b30eb6 0x3e406084ed0686 0x7c5e840f988ba 0x184c4438319054a) (w 0x1ac454082390486 0x121c3cf8717136a 0x7e26e83f5092e 0x180400f8c110675)))) (q (q (q (w 0xb04521401f890e 0x91c456831d059e 0x12bc25987551822 0x125c32185f5003e) (w 0x21942ef8601090e 0x3e406084ed09b2 0xa9607c80aa803f 0x8c0f7865f00d9)) (q (w 0x1c9c28a81b1035a 0x4141a9871d036a 0x157c02185a90432 0xa7c20c86170872) (w 0x22b418e8b0d057a 0x17d415282471822 0x23cc20183f50c86 0x180426e8b5507de))) (q (q (w 0x136443285df005a 0x7e00f80f90182 0x6b42d481931665 0x1ac40f781f50dce) (w 0x27041fd829f1486 0x190c18e82bd0bea 0xa941238c11115a 0x7c25884af0952)) (q (w 0x136443285df0c02 0x1f200fc0c109da 0x11743ad406d851a 0x30608788f300fb) (w 0x1ac44e681290c25 0x55c5b286f281f3 0x5c006801302aa 0x6d61d48348835b))))) (q (q (q (q (w 0xaf408886611399 0x39c135816d1352 0x1ccc5fe8a8b0262 0x1d9c2fa898d15f2) (w 0x10d43008b390ec6 0x45400f81a7005a 0x30425984a9095e 0x1d4c075806c81cf)) (q (w 0x184c4e6406d8eae 0x1ccc24b86b104d7 0x1b414685030412 0x12cc07387570ece) (w 0x7c06084af0952 0xe1c012833e803f 0x1a7421b806d8716 0xe1a073c3fd171a))) (q (q (w 0x39c1fe83b9086e 0xb427684b30ece 0x2e3200fc0c1003e 0x192a073c06d0d3a) (w 0x94035865d0216 0xd6c08883870716 0x16641168348854b 0x12cc00f807c8677)) (q (w 0x27944e6401f8182 0x125c07c40c18d62 0x12ce16583188687 0x7e082801f119d) (w 0x193a2ccc3fd13b9 0x276428245f38a8a 0x25dc0b686b88a0b 0x8c01284fc8c9f)))) (q (q (q (w 0x7e00f85208cbf 0x145a330c4590e61 0x188431285af086e 0x233c22c801e886f) (w 0x3c607886ec803f 0x268a34ec1e91345 0xa41c446b98486 0x7e082801e8dc7)) (q (w 0x43c385c4590e25 0xbec2bf84368e8b 0x73e12b81ce886f 0x1d82031c24900c5) (w 0x75a124c24714fe 0x25d432948659746 0xf0c30b48c3936e 0x7f630781fc92e3))) (q (q (w 0x206a4bac0a711d1 0x7c553498d88ae 0x184e3098318933f 0xff412389c911c5) (w 0x271e22f8ae29353 0x227c18a49c9933e 0x227e17d87a4862b 0x20424e8c2cb14cd)) (q (w 0x14fc29844f989f2 0x59453c481186e2 0x27741fe87d693b3 0x2846208843e93bb) (w 0x28fe2aa85530a2d 0x22aa521c18b1795 0x12344744a678abe 0x123649c86b31862)))))) (q (q (q (q (q (w 0x293c1e785b50871 0x2a062b085a894df 0xabe29682af0a55 0x1d724e5c63b1395) (w 0x28e41c54a8b9062 0x2a8e418875e9473 0x9662dc8259072d 0xe5e0ac815b0ba1)) (q (w 0x2a963d5802d0f59 0x2abe00f802d0db1 0x2165bf80850391 0x1de2561c32f13e9) (w 0x2c7a564c77d005a 0x16143124adf8bb6 0xddc5694ae5896a 0x133c4124ad38b26))) (q (q (w 0x17d432148258bb6 0xd72575c6190c2e 0x12141ce435d85ae 0x19e200806695df) (w 0x10061ee86e10add 0x2bfa4ddc3fb1375 0x14dc2844afd8c72 0x2c363ba875c95ff)) (q (w 0x143258bc2cd062d 0x9cc0ae85b314ce 0x1e5a533c2cd04ee 0x16d45df4b198296) (w 0x56c29849d993b2 0x1df42ee837102ae 0x1eb400f8aa49637 0x115c2258ac89643)))) (q (q (q (w 0x56c0ab899c9593 0x5640ed82ec933b 0x942176c1e302aa 0x76c0e1821d00fe) (w 0x77c0ab81550026 0x94617c8752843b 0x6b6117824b0359 0x9f4176802d1595)) (q (w 0x55400981590522 0x20ca176c4530efa 0x2ed436b4acb93e2 0x87456485470efe) (w 0x114c3be850f0526 0x4c3c48bb70f16 0x1ad210ec017001a 0x1bc417d821d1726))) (q (q (w 0x5c006801305da 0x129c4be421d8f12 0xbb45c986f08a8f 0x4c00680170f12) (w 0x174c31c83ea92fb 0x15f42a386329593 0x201a2a3c35b0a3a 0x249c2548061092a)) (q (w 0x18f42da877f1066 0xd6c2a3810b0a36 0x2b243c584670dae 0x77c0c9897d05de) (w 0x114c3be850f0f0a 0x1c543c4821d0db6 0x876009800d002e 0x1e2c016845f0db1))))) (q (q (q (q (w 0x6b41288b170a37 0x1df410e87710526 0x1c5417686f108a6 0x1e240068013002e) (w 0xa4c29e889a843b 0x56c0ab801301aa 0x1ad4499851a81ab 0x1bc410e878301aa)) (q (w 0x1e24229877d05da 0x4c00680170e2a 0x87620e839681ab 0x14b429881df056d) (w 0x1e2c55786e50bba 0x56c0098017001a 0x25240e241df82ae 0x1bcc0ab815500fe))) (q (q (w 0x4c00680171562 0xadc45786b4856f 0xade0098017001a 0x21ec121832b0801) (w 0xff45b885a7070e 0x20943bf82f705e2 0x8743bc82b705de 0xd4c2be81df0bea)) (q (w 0x1b942ee85310a5a 0x56c0ab878b155e 0x4c00686d70f0a 0x12443bf41df802e) (w 0x77c2238779089a 0x43c3ac41df8f06 0x340ef877d056f 0x1d4a0efc0170026)))) (q (q (q (w 0x2abc3c582ed9076 0xe5e009800d002e 0xb4c3b9887d04fd 0x5540ac82bd059a) (w 0x106423a84388a37 0x1b444728be48a8f 0x5c51087710a76 0x1e143588013001a)) (q (w 0x1c28d83188c7b 0x5c0098aaf0f16 0xbcc3a94789801a 0x201c31e831e900f) (w 0xd4c2a38add0f12 0x55c36d85d90a6a 0x1e2c28d878302b6 0x3400b8013155e))) (q (q (w 0x1b5c1cb83cb000e 0x4c006801703be 0x176452a878c872f 0x146c1cb837d0a6a) (w 0x1df455780070f16 0x343c1815b02ae 0x1b621bec0170026 0x4c00b800d088e)) (q (w 0x8762fa821c872f 0xff42d68777070d 0x5c29d86b5048e 0x56c0aa8013001a) (w 0x1ddc4ae86d08eef 0x1dde009800d002e 0x1dfa3c4c863098d 0xe5c1a98777089a))))))) (q (q (q (q (q (q (w 0x77c1be8783133a 0x5c009800d0dae 0x1dde2678ade86fb 0x1dc42b0853b0f01) (w 0xff4403cab90b4e 0x20ee2be844d0efe 0x1dfc31284b90ea5 0xdf42be878d089a)) (q (w 0x302431c78d05f6 0x8e43c288f301e6 0x1e0c29d86d10ac6 0x6b414686f10b4e) (w 0xff455c877116e2 0x120c00b800d0026 0x1dc429d86d1065e 0x11343bf83fd1572))) (q (q (w 0x1e2c431821d0ef2 0x5c00686d71076 0xdf428f80130afa 0x27520d6c78303be) (w 0x142c1a583470bf6 0x1ad412385a90abe 0x4c00680170a76 0x18f210ec15b02aa)) (q (w 0x26142d48c0f0bd6 0xfcc10e86d10ac2 0x5c2c9880707f2 0x147c2be8013001a) (w 0x874176878c843b 0x1c3c586d90a36 0xdf40d6877d155e 0x3400b86d703be)))) (q (q (q (w 0x2a020d6c7830026 0x1b4435a81df848e 0x3400b85390a7e 0x117436c421d8026) (w 0x87458d82ed800e 0x1e0c009800d002e 0x94418e421d835a 0x177440886b5048e)) (q (w 0x8743c58aaf0dca 0x5c0ad81570afa 0x6b43c18013001a 0xd2e1b8899c843b) (w 0x146c23c89850da1 0x1e0c0aa80070db2 0x4c557878b0bd2 0xd2c3be800d002e))) (q (q (w 0xe4429a434b8f06 0xd2c36d85d90a5a 0x55c3c181ad043a 0x4c006801702b6) (w 0x3400b82ec82af 0x55428341ad8026 0x15843c5421d82b6 0x3400b8013155e)) (q (w 0xf640a986b285db 0xccc2d885eb0872 0x15ac17689f50c12 0xd6c3c284e7164e) (w 0x2abc3c580070a36 0xbb600680170026 0x87428483470af5 0x5540ed82ed0f02))))) (q (q (q (q (w 0x2abc00386d902b6 0x76e00680170026 0x1a6c03685a3063d 0x2c9421c83d90d0e) (w 0x16bc2d885eb15ba 0x1c1ad87850c12 0x5c0098aaf0f16 0x5043ac421d801a)) (q (w 0x151c26d84a115e2 0x1e1428b85b50872 0xca41c38a6f076e 0x146c10e855f0a16) (w 0x1c3c0815b02aa 0x5c0098aaf0f16 0xe1c2cf835b001a 0x8742af850b0652))) (q (q (w 0xd6c0ad81550f02 0x2abc3c580070a36 0x3540ab81ad0dae 0x1c54009800d002e) (w 0x56c276854882b7 0x5c0d686d703b6 0x143c2ef8013001a 0x56e06a871502ae)) (q (w 0x6b65278357070d 0x3400b83970dc9 0x20c43a941db8026 0x9fc176c2bd043b) (w 0x5563b9815502b2 0x554176811b146d 0x25143a9411b8e2a 0x55c35a819302ab)))) (q (q (q (w 0x56600b8013001a 0x95405f80d30cd9 0x1d6454286f285db 0x4c006801b0286) (w 0x22c379401b802e 0x4ac17c813b0f7e 0xb2c39a801b0eb2 0xe8c0f1871b057a)) (q (w 0x6e00b8013001a 0x2794329819902a9 0x28040b8413b8f0a 0x1e1434486771272) (w 0x78e128831682ab 0x554128c2f10631 0x23840ac81a703d2 0x6c05f80d30276))) (q (q (w 0x76c0ab82551496 0x1c5406a815b0236 0x2fc069813b03c6 0x76c0ab8a4b0036) (w 0x1c5406a815b04aa 0x11441bf401b8236 0x4ee00983af0842 0xb2417d89b317fd)) (q (w 0x11343bf8a4b057e 0x1e1412a815703b6 0x3540ad86e5043a 0x4c00680170e2a) (w 0x2fc30541558236 0x5542c5869282b3 0x143c3ac813b0f1a 0x6c0ab844d0efe)))))) (q (q (q (q (q (w 0x3400b815b0dca 0x6e06a87150026 0x6c1e5878509e1 0xb24226877f1496) (w 0x46c12a821d057e 0x55c0ad86e503b6 0x4c006801701aa 0xd7c28e400d8e2a)) (q (w 0x32c4ec40138332 0x6e1428386802f 0x35628c8a490a2d 0xbdc08dc2f11499) (w 0x55607e87528277 0x320abc0fd0eb1 0xefc051415582aa 0x247a0adc34d078a))) (q (q (w 0xcbc4a941db8326 0xbec49841e38ac2 0x227427b421d8bd2 0xbec36d43478b6a) (w 0xc8c59f434b8bb6 0x11c21afc155064a 0x23dc479437d8bbe 0x176c0aa83250646)) (q (w 0xe841d3835f16ea 0x1bb21afc155075a 0xd7c5fb845102ae 0x5541d683a1074e) (w 0x2dd447986d686bf 0x55c570844d08a2 0x5541d683a70742 0x2dd21cbc4a70723)))) (q (q (q (w 0x221c36c844d091e 0xc741e984470486 0x16bc23e8a4b0a2e 0x15fc4268a1d0b66) (w 0xe840ab8ae10d32 0xe440aa83ad074e 0x10fa0abc35f0db6 0x1baa1afc3250646)) (q (w 0xe5c1af85dd02ae 0xe5c21f415782aa 0xc9419181570696 0x324329415782aa) (w 0x89c2ce43238172 0x288a192c5310a56 0xe841d38157056e 0x254a15bc155075a))) (q (q (w 0xcbc5df84fd04de 0xd7e2fd841e8697 0xe465f88c1d0d19 0x1b921cbc5c512e1) (w 0x1f7a1d0c0dd01d2 0x136422c8869065e 0x1d403d86e4874f 0x139c60089a0875b)) (q (w 0xede248882e875f 0x2dc220fc8c304d5 0x91c58b4479848e 0x12862d9898488fb) (w 0x1fba278c4430fdd 0x1a451c451b888e 0x17ae4b087308a3f 0x7b418f451b8a36))))) (q (q (q (q (w 0x26dc4ff460b83ea 0x1a6612a89508c7b 0x4fa28dc51b1255 0xcfa09bc137055a) (w 0xfcc62b413f8766 0xcfe2758afe855b 0x30e12a80c304e5 0xc721d9c2d314a9)) (q (w 0xdb4007469b9786 0xe8c046436d91b2 0x25e1168096811b 0x1ee421a89c71549) (w 0x18363068718845b 0x8b43d686d188a6 0x1b5e49d84dc845b 0x1eb236ccb5f1645))) (q (q (w 0x7a44f746db8896 0x16b2375c5651346 0x278c443423f847e 0x25e1f680968ddb) (w 0x1bce02f80571271 0x11643d680070f55 0x15fc4c14715889a 0x2c84228860c8e6b)) (q (w 0x1d4e300822d0f6e 0x185a3acc1010c05 0x1374253863710c2 0x133c4e547798bea) (w 0xe3401f836a8eff 0x14ec5c44781870e 0x26cc376478389d6 0xc7418c81eb13b6)))) (q (q (q (w 0x221a376c4b90602 0x1b5c3d74785895a 0x1bb43ab478b8882 0x1ecc3c583f707e2) (w 0x11043d784430f52 0x18b62fd862c87ef 0x1d5c22380fd0e31 0xc7c17e8ba88ddb)) (q (w 0x23323c5ca0d063a 0x17d4318897b0456 0x201e1f88a508f1b 0x19c6275853b0ce1) (w 0xce01983c50699 0xcbc2b08909177d 0x24b42d9835c9023 0x31c011888086bb))) (q (q (w 0x2a6c3d1483b92ee 0x3d407d8c3890c3 0x3d407d893890c7 0x109e21385fe9137) (w 0x17fe3f780071059 0x1d7a466c4231221 0x5fc2ba45bf8b7e 0x164c1af80148aeb)) (q (w 0x37c07682b686bf 0x1c7c016872091b3 0x1e54016879691cb 0x1c5638a87b691ef) (w 0x1eac3db80070f59 0x1fac01687fa8f6f 0xf1c1e28a729213 0x17a448988aa878b))))))))) (q (q (q (q (q (q (q (q (w 0x38407843c7859a 0x9ec13082b681c3 0x2b9a078c2810302 0x24465aa84dd090a) (w 0x191c1918417177d 0x15c02f86730cf2 0x249e31d878c9227 0xc6a498c4e5130d)) (q (w 0x7b4304431b83ea 0x38218bc2d1062e 0x50c07140e181d6 0xe9e22683a681c7) (w 0x100238ac4650e29 0x2c04644018aa2 0xc564f38314811b 0x1ee2033c1a700cd))) (q (q (w 0x4da49dc72f0196 0xada4aecaa9040a 0x5ec5bb4971801e 0x1f8a4bdc4eb0b82) (w 0x260e3f9897d805a 0x2f043acc759022d 0x120c4c3c6b3073a 0x3dc32b499d891e)) (q (w 0x1d663ac805f00ae 0xd1629c83450a11 0x1774275853910dd 0x26861618c2890df) (w 0x1f924d1ca290d65 0x1d924dbc02d003e 0x275639389cb81fa 0x276601687f5089a)))) (q (q (q (w 0x279e4ec84410fc9 0x279c3fa801f1319 0x14724c6c9d90fca 0xe2228ec2110432) (w 0x2efa09fc38b027e 0x3fc61d49d98196 0x112c3fe40ff8eda 0x7ac18c40ff81fe)) (q (w 0xb245d549e7863a 0x230607288c09443 0x89251bcbb50fb5 0x21843b64a49888e) (w 0x6e422887fc90c3 0x29be25b8342949f 0x66a527ca4f0fb5 0x2c8c0ae810d166a))) (q (q (w 0x39416c828103a6 0x2c543a686830d2e 0x20544d68a450926 0x29243f682671046) (w 0x74e15e8381034e 0xaf40e988c11505 0xbe418e831903d6 0x21843b68a490fda)) (q (w 0x202a0e9c28d149e 0x6e43fe81d3089a 0x2b941a141d390c2 0x3162430c2fb1366) (w 0x5451e48c19076 0x17dc3e388a70032 0x2b7430a85bd0b8e 0x1aac1d8836b0c86))))) (q (q (q (q (w 0x7433e86810d16 0x285c0c48b5f0336 0x257c0eb82a31646 0xaf430d85df09b2) (w 0x23040f589b3020a 0x3dc47889d30202 0x143c4308a5505f6 0x285c24a88868547)) (q (w 0x274c15185e90586 0x23c40f582fb1366 0x234a151c9cb14aa 0x1eaa2decbbf077a) (w 0x2a5408b45f78dda 0x12a424a839c8f8f 0x1f2a254cbcf095e 0x28a434d47cb8d0e))) (q (q (w 0x85e10b86da8d37 0x85c3d784910459 0x280a10bc45f0f56 0x26fc3d6422d87fa) (w 0x1a1a10bc2170da2 0x1b4624485a707e6 0x14a621f85290c6d 0x180a36dc5f50c89)) (q (w 0x1acc379811701f6 0x1372453c0f5073a 0x201c45348c187e2 0x2192453c483091e) (w 0xbdc328486589ce 0x15f42af8778935b 0x1ea41fe8b71179a 0x1de62ed82470ea6)))) (q (q (q (w 0x1de44dfc4910f71 0x91c47887af0f76 0x85c3c787ab0f6e 0x9401581b2842f) (w 0x8fe2b4823e8ef3 0x15a63768c2f0f59 0x12c41f44217842e 0x1ee41fb87ad0ddb)) (q (w 0x1eaa1fbc7af0ea6 0x1d4c3dc83f70922 0x12ac3da43f78f5e 0x1ebc1fe86d68f1f) (w 0x26fa1fbc3f70f52 0x1eac3d786d78ea6 0x1ede61787ad088e 0x1ebc3db88f30f51))) (q (q (w 0x1ea41f8899c8f6f 0x137424887b90ea6 0x1edc38c85f70f66 0xfc661787ad0f5e) (w 0x12442b4c5690f55 0x90c5f745f78f5e 0x3cc3b483d9065e 0x123c37083fd133a)) (q (w 0x1ee43a987a90eb2 0x1ebc3d985690bee 0x2ac22b4c71907e2 0x28422fbc7bf134a) (w 0x1c6643d8bbf06a6 0x8bc33187690a25 0xe2c1a4833100d6 0xd4c1bc804d070e)))))) (q (q (q (q (q (w 0x13601c83fd022a 0x195c47180210861 0x12dc0838b15050a 0x109437880390eae) (w 0x120c1f887b30822 0x1eb422387ab0f5e 0xa12198c569185e 0x2943ab84b7021a)) (q (w 0xd4c02683870de2 0x69c3d98331087e 0x129c1fb87bb0bb6 0x1ea41fe873907e2) (w 0x111c3d587af0906 0x1bfc03f8c2f0f5a 0x18da026c569042e 0xb7c126821f0676))) (q (q (w 0x1fc02680e3010e 0x1ee42fa85f70dfe 0x85c3b987a90922 0x129c1fb87bb0bb6) (w 0x15a422387ab07e2 0x1ebc39c8c2f0f5a 0x15a422387ab0dae 0x1363d78c2f0f5a)) (q (w 0x50c3ab8a850dfd 0x124c39c8569009a 0x15a422387ab0f5e 0x13638a8c2f0f5a) (w 0x1832043c3a90c59 0x2434614404d809a 0x17a418b8a091196 0x2961808839098a)))) (q (q (q (w 0x2d5426e81eb17f5 0x1a4c4f189b313b6 0x38e180831d0eea 0x288a10bc3d30a2d) (w 0x156a10fc4cd09a2 0x17ec318428586f6 0xc0c15443178bb2 0x1fb212dc5f104b6)) (q (w 0x43447442a98926 0x25441398027020e 0x42c06b433184aa 0x9c0b886790cd2) (w 0xde600f897c8677 0x16aa0d4c1a911c1 0x21a1f8c3871312 0x83c10d408789a6))) (q (q (w 0xc1c109858d032e 0x133641d89b087ef 0x29a210dc9d30435 0x1c39044d1804e) (w 0x1c3f745138e3e 0x1cfa2c6c7ff0ad3 0x1f922fbc741000e 0x221a306c7f5000e)) (q (w 0x1cba182c3050616 0x1244459462d83a6 0xdb61b6843e8cd3 0x1fca36bc9b70fe9) (w 0x76456c437986f2 0xafc5a846f18b3a 0x109e21380188dff 0x202a38ac5b31155))))) (q (q (q (q (w 0x67c59d473981fe 0xb9441b81568ea7 0x104a0abc28f1216 0x1d6624787579456) (w 0x26a23b9c3fd09ba 0xb441ee47a980d2 0x1c5638a82728f57 0x1eb639f802d0e81)) (q (w 0x1323d7c7c70951 0x12440dc47b38296 0x126c44347b7805a 0x24ac22985ea8f73) (w 0x2af401786588bd7 0x175444b897b0b82 0x2b422e0c53709d6 0x7640cf8b3d049a))) (q (q (w 0x1eee473871e8cb3 0x1c4c198c2cd0661 0x20de27f8b5c8f8f 0x634459c7bb08be) (w 0x1c82473c7f1100a 0x22cc2328729031a 0x1244459418d91ce 0x124c3d648e7831a)) (q (w 0xb421583ad1216 0x67c61a884a91d3 0x1eb4172820114ae 0x80621588e90926) (w 0x10ac249808f0f59 0xbb602082ec811f 0x95417d88ed04ea 0x23a6016875e9097)))) (q (q (q (w 0x24ae45988e7044a 0xafc4a8c2c917b5 0x120c49587750d26 0x17ac100804d091e) (w 0x8940168afd0fee 0x22cc29e829311ce 0x26e20c6c8df031a 0x22cc0c684530896)) (q (w 0x26640ae8a788403 0xb940ab8b8909ca 0x80439784930e22 0x1c742e087230e4a) (w 0xa3c229844f0896 0x634459842b0a7a 0x70c2f1861082af 0xb7c1738221030e))) (q (q (w 0x139427b855f0c2e 0x6845c4852f0b8a 0x13b429e800906f6 0x178c32c8084830f) (w 0x2160cf853d0442 0x14f404289030a5d 0x185c16f819f0702 0x157c1fe85c50c22)) (q (w 0x67c4818530810b 0x179c54b41c385be 0x340e186170403 0x2442be83fd065e) (w 0x157c42b85eb010a 0x61c276853d0baa 0x1cbc2498711065e 0x340ab88b30922))))))) (q (q (q (q (q (q (w 0x139427b4085831a 0xff42d3857d0122 0x10f43a982de82af 0x18e42fa878d0c2a) (w 0x55a0c3c53d0baa 0x22cc29e832f010a 0x214227871c810b 0x1a4c3894085831a)) (q (w 0x246c38641578afa 0x1c940ab8a768387 0x1c440c385eb010a 0x22cc24884930e5e) (w 0x632042c00d031a 0x21604287230896 0x55e12a82ed0515 0x134c46682b107bd))) (q (q (w 0x17e413181508563 0x9d4086810284c7 0x40e12a884b04e2 0xb9e47681890985) (w 0x2160c684530109 0x1584408842d0695 0x1c8c22588de831b 0xbec17b885c85db)) (q (w 0xb44e4875c8697 0xbb4229852687bf 0x2df40c8891c885b 0xafc164890f0706) (w 0xcb21c1c24704aa 0x1194216432d9746 0xe0442d42ed85da 0xcfe1d5833e885b)))) (q (q (q (w 0x4762ea83e70239 0xbe404288af0f2d 0x26021d5c10f0ebe 0x237c17683ab0922) (w 0xf9e248875c8757 0xeae1d5843516b9 0xeae1d5849105d9 0x224c148862f0305)) (q (w 0x89400485f50c72 0x14dc233845f023a 0xa461d5808509d6 0x130e01689c90fc5) (w 0x114c14888150fe6 0xb1414a42918756 0x17d431c88930b2a 0x1c94397853714ee))) (q (q (w 0x3417680850522 0x24542f5400d8756 0x1d8a148c00d010a 0xff400685eb120e) (w 0xa42006c7d305da 0x13fc3ef429588a6 0xa4414a845f058b 0xb423c87ce8b83)) (q (w 0xeac042822511ee 0xbb40068a770afa 0x119c14a85c10856 0xcbc3ca400d8522) (w 0x18e43c642918f26 0xf7e08783de852b 0x117c11288b111ed 0x170604283ab08a6))))) (q (q (q (q (w 0xeac22983df0449 0x17ac3478b1087bf 0x117c11288f70b82 0x2d7419780850756) (w 0x114c1ef87cf001a 0x2c4417287ac801b 0x2d74006804d0926 0x8942e085eb07be)) (q (w 0xeac176845308be 0x91c53f8712801b 0x214006871705db 0x1cba042c45b001b) (w 0xeae00683ab08ce 0xeac233844f11c9 0x1c02006c00d010a 0x287c3d1400f801e))) (q (q (w 0xeae1bd852e810b 0x25c21efc2d30e81 0x1ea43b1452f802a 0x322e0c7550eb6) (w 0x64297465991b6 0x14be07e87548033 0xcfa347c1050019 0x3219fc53709d6)) (q (w 0x112c46d470192da 0x1c04473c00d0ea7 0x262c15e896e9207 0x241e19781e31022) (w 0x243e28185e31299 0x245617d8ae51339 0x52a48dc79f0f2a 0x13448d891d845a)))) (q (q (q (w 0x243c48dc903001a 0x2474026492b809a 0x1e524b7c00d1206 0x1e8c22289718922) (w 0x24ac4b7879712f7 0x1e8a495c68f1206 0x11143ca849112b2 0x2566481804d0f2e)) (q (w 0x1a3c481804d123a 0x24ae49585eb001a 0x24419381a10755 0x2bd40e443278a7a) (w 0x2e2423543ab8342 0x19024b7c0ef11b2 0x242c15b497d85ca 0x724024864106f6))) (q (q (w 0x165c2ca8b7f0a62 0x25bc2f6819f0442 0x9ec2ca897c8093 0x18a457d42218bda) (w 0x1422cbc4d90c82 0xeac0de8acf07da 0x165c31c82e504f2 0x2cc07788d908d6)) (q (w 0x172c29285230442 0x45402485c50b9a 0x225c147838109b2 0x24ac29e85d5009a) (w 0x11aa024c00d1206 0x3bc07680df064e 0x1364026800d022a 0x28d431b40519206)))))) (q (q (q (q (q (w 0x14413d82e50c82 0x12404885c50b9a 0xa3c1c0890309b2 0x14f42ea804d112e) (w 0x18ac18740499256 0x173455f827a81bf 0x225c06f809100a2 0x1342ea853d051e)) (q (w 0x12417783811206 0x256448d85ea80a3 0x45423584350296 0xe0448184d9009a) (w 0x2c62048c00d00a2 0x29dc0488445020a 0x340288903009a 0x2c6408785c081bf))) (q (q (w 0xe044818091088a 0x246026800d00a2 0xacc1af83c50279 0x3bc08e830d04be) (w 0x1441c085d5088a 0x554026822b05c2 0x37c024809109d6 0x14423c895881df)) (q (w 0x11ac21a80df0afa 0x1364006811501de 0x12418783811206 0x12429b80908093) (w 0x109c00a800e8093 0x2c641168796801f 0x240c026800d0d1e 0x5421a891c802b)))) (q (q (q (w 0x146481804d001a 0x12439b84931205 0x5422280510f2a 0x4143fb8860802b) (w 0x144082874080a3 0x1cfc3a4891480a3 0x124c3f388608123 0x17ac02884450122)) (q (w 0x14600689030092 0x1ff4048c4990e81 0x111424c82a881bf 0x20fc006810501be) (w 0x13400a853d00a2 0x1d32077c9030092 0x1114077873f0922 0x20fc006810501be))) (q (q (w 0x13400a853d00a2 0x3200ac9030092 0x5600a8049908e 0x3400a844f12c9) (w 0x3dc32940158d1e 0x126227804880a3 0x2fa2077cbe9116d 0x2b8c4b2411d8416)) (q (w 0x12600681150092 0x2dc2061c2cb0185 0x29ca09ec20b042a 0xde29b84eb006e) (w 0x10f42b985590e19 0xe8c45080370306 0x1c0422280490702 0x2bc2e7853709d6))))) (q (q (q (q (w 0x5413382650016 0x45c0658b0c8017 0x156415e81c900a6 0x17ac56785e30ce2) (w 0x215c30886f10c2e 0x172400580190ae2 0x1114006801504ce 0x29dc29b84eb0e02)) (q (w 0x10ec10081508017 0x15c442b85eb064a 0x175400588cd0032 0x14dc2758a770afa) (w 0x1c0422586590e02 0x167415880188017 0x175456c82af0ae2 0x14dc275801504ce))) (q (q (w 0x120201bc1e103ba 0xac415c8325087a 0x14dc27585d50846 0x14e380800b0bf2) (w 0x5f4190842504c5 0x642b8833f14e6 0x2c01b878300a6 0x17aa005c1550e02)) (q (w 0x45422581f90386 0x543808445001a 0x2fa2005c00b030a 0x14e18c8037857e) (w 0xc6433e82bf066d 0x23b409e81010336 0x5428781a705f6 0x1f8402487e7001a)))) (q (q (q (w 0x2be380844b088a 0x3405787a90f29 0x1f8c22587e10092 0x2be38084450016) (w 0x189209ec05f12ed 0x28b435986890b1e 0x4f424789b10b32 0x9cc16482bf0906)) (q (w 0x5412a80cb05f6 0x4f60578049001a 0x3dc08086530825 0x32c13a816d0297) (w 0x4f4400880504aa 0x112c0068015015e 0x1cca057c00b0e02 0x3f42498755030e))) (q (q (w 0x2bc2f581550e02 0x3400a80171206 0x3f43b140158092 0x2c0068015002f) (w 0x56477800c8017 0x2e38084450016 0x6245f482090245 0x12443ef40498a1e)) (q (w 0x11143f840af8fe2 0x2c4af800c8247 0x111400a400b8922 0x2e38088e70016) (w 0x138a006c68710cd 0x21cc3044015881a 0xa3c026413d85ae 0x254c217827282a3)))))))) (q (q (q (q (q (q (q (w 0x6161948a668307 0x60e2b084a10305 0x26b20c3c19312ad 0x18643d141bd85e2) (w 0x2b0c15e855f0c0e 0x226c35941c3978a 0x1ad20fcc4b703c3 0x30ac47d4201884a)) (q (w 0x82606585b70b6a 0x1e54110c0070f2d 0x38e25c80e2845b 0x3012131c05f1135) (w 0x5ba132c9b50806 0x20c2147c4fd14b6 0x1e5a042c755010a 0x11943d042b1888e))) (q (q (w 0x226c3aa42b3800e 0xc3e4b887a28573 0x132190c4af1181 0x98402640e581ca) (w 0x1cec4b5827284c3 0xc9618c831f041a 0xc9e4bd8b850f2d 0xcde2c3890d0b55)) (q (w 0x1f9a19fc61d0639 0x1afa1afc823003e 0x182c18f88ab03d2 0x5d402643a38592) (w 0x9e613c804c82eb 0x13213ec27d0099 0x3ac026427b84f6 0x9fe13f804c81d7)))) (q (q (q (w 0x132140c2810099 0x37402640ed81da 0x3a6074804c81bb 0x132146c28d0099) (w 0x97c026417982f2 0xb6e16d804c84bf 0x13216ec2dd0099 0x5fc026417b82f6)) (q (w 0x6060c0804c82ff 0xa5a14cc2670531 0xb94026429784ce 0xeae438804c85cb) (w 0x132170c2e10099 0x7dc02643c5932a 0xfb634f804c83ef 0x132212c9990099))) (q (q (w 0x284c02644279336 0x10f6326804c8877 0x132235c9f90099 0x2a0c026447993d2) (w 0x1286299804c8903 0x2e1a291c94d0099 0x99c513452584ce 0x14de2bc804c8a67)) (q (w 0x1321b2c3650099 0x15b402642a7854e 0x15664c7804c8a7b 0x132281c5030099) (w 0x242c02640318062 0xba613382e88adb 0x132219c2670865 0x99c0fe45798be6))))) (q (q (q (q (w 0x163e5d9804c83fb 0x13209bc267026d 0x99c49d45979116 0x15d62ba804c8b3b) (w 0x132070c0e10099 0x3c402645c191b2 0x99e133895c81e3 0x1320e9c1d30099)) (q (w 0xe8402645c58c5a 0x23e047804c8743 0x1322e5c9070099 0x274c309404d921e) (w 0x178e17d85d591e2 0x17ae19c88a31639 0x8c21885b911f5 0x2c3f245ed804a))) (q (q (w 0x13ac1a245f38fd6 0x131425e8304868b 0x34c6128276860b 0x182606389428bf3) (w 0x2f5a305cbc91499 0x16a423a829f121a 0x290453e8bb11706 0x18ca308c5e917da)) (q (w 0x184e2ec86370db6 0x1c921bac01f06e9 0x23a43ae44298852 0x17f412f85d08c3b) (w 0x97c16d827e8ba3 0x18b62ed8a2485b7 0x194a320c2c30f55 0x1dd21b4ca4306d2)))) (q (q (q (w 0x64c4d5464d859a 0xa2c2db834e8cb3 0x106c36584c6869f 0x106e2dd862308f6) (w 0xd3a23dc02d0371 0x2e7c0c7434f8326 0x10fa0c7c34f05de 0xcbc505434f89be)) (q (w 0x277c1648be889bf 0x28144434671839e 0x1a3e4a2875e8cfb 0xaf416686190ff9) (w 0x1afe2bf8a968d3f 0x2d7236dc4650ff5 0x2bb2378c7fb022a 0x12443784701837a))) (q (q (w 0x1d7a378c6db0fe2 0xb9458887ff0f62 0x124c04787410e0e 0x1fec14986db0fe2) (w 0x55c39d8886811f 0x65c5318ae5143a 0x1fdc17d857f11da 0x1fc4241848f022a)) (q (w 0x1fec00587f50db6 0x1e342a1839e8e1b 0x221444985f50c72 0xa4c3be870d0ffe) (w 0x1ff436d808f0ff6 0x1fec08a8b5d0de2 0xa4e54d8796811f 0x9ea1cfc75f011e)))))) (q (q (q (q (q (w 0x2402378c2e501ca 0x16ac386c2150432 0x30342404235846a 0x1d7c149875f01d6) (w 0x4840a484688efb 0x1b94122870700e2 0x9ec3cb818104c2 0x1df41c084810502)) (q (w 0xc72122c39f0bbe 0x94c17c828b14d6 0xe840bd807504f2 0x91615e8293048a) (w 0x1ff21d0c26104f5 0xeb42bc80e507be 0xa4c15e84810942 0x20c43af82450f9e))) (q (q (w 0x234c4ec42458ebe 0xeb6071875e8527 0x12545c643df8fee 0x10e2234c93909ba) (w 0x12bc2c083610c4e 0x10e6297871686c3 0x19f2250c03f0cad 0x125424281ed1412)) (q (w 0xb3445581f1063e 0x2e1415841f18bd2 0x38c3aa42b18872 0x15e619480f28a5f) (w 0x272297c52f0f49 0x174c14a409d845e 0x174e6278754852b 0x90c13881f30b51)))) (q (q (q (w 0xafc2f046278592 0x90c18d85a88cfb 0x23cc22887928637 0xac43ca80070f2e) (w 0x4a4060856c8dcb 0xa6e2ef879f0536 0x1ad215cc01d0571 0x1044218429b8536)) (q (w 0x1bc26a802506da 0x180c210811709de 0x1e543b8803906e6 0x198c3c985db0562) (w 0xb9406583248cc7 0xae414d4325857a 0x26d435983410cc6 0x1e4c24183f50f46))) (q (q (w 0x123c26e84910dfa 0x1b9438b892511e6 0x124c39b80070f2e 0x1e9415887950f3e) (w 0x15c427742b98ba6 0x23dc42b84d509a6 0xae43d08327052a 0x174c3d282b10ee2)) (q (w 0x174e22684388573 0x1b9615c86b58f32 0xb3406581851775 0xac41598794830b) (w 0x1b94055c7970156 0x45a159c2b90f32 0xbfc60e42b98de6 0x1b96158897085ff))))) (q (q (q (q (w 0x1d523bec44d0f31 0x7a44704783950a 0x10e451d877c8f53 0x2c3d082b1045a) (w 0x1e82116c2b30f3a 0xac43ca800b0442 0x108c09388a08f57 0x18a42b984ef03ca)) (q (w 0x2c3218aeb06de 0xb7c3a884eb11ea 0x21bc25f82270ee2 0xacc3ce85390f56) (w 0x1e642498737045a 0x1b943d182b10f2a 0x8b43d584490f32 0x2cba116c2b30f3a))) (q (q (w 0xace1b885dd094e 0x1dc432187510569 0x2b4c15887950f32 0x2c27588f509de) (w 0x21bc25f82270a72 0xace11682b30892 0x1e6415984910f45 0xace15887950892)) (q (w 0x8b2187c2b1061d 0x7f41f644ef92ce 0xff42d3855f15d6 0x13bc3d285950f1a) (w 0x8b425387710afa 0xacc3c985dd09d6 0x7f618784d90016 0x1e943098223055d)))) (q (q (q (w 0x14b4005822d094e 0x13640fe896709d6 0x169a0fec5dd045a 0x7f435a42af87e6) (w 0xa74248840083fb 0xec41df857503ca 0x1e542768771081e 0x2121dfc7990562)) (q (w 0xf242b7808b0c02 0x251c00786dd091e 0xa7412f85d10ca2 0x1e7c285817f03ca) (w 0x8e41df855f09da 0xff42d38b710486 0x2ac437e85d30f32 0xac43ca87930afa))) (q (q (w 0xacc3d285950b26 0x3e3b884eb0bba 0x3c1948b0f02b5 0x1e645b8822f07fa) (w 0x1e4c55886fd0ba6 0x3e2be82b10566 0x1e428580330145 0x157c117800f0302)) (q (w 0x2dc41218239077e 0x174c3cc83fd0b4e 0x1e4c2be8ab10dfa 0x1e942ca85930562) (w 0x11c2007c4eb0566 0x50c15a40798562 0x174c3cc8079001e 0x1e4c2be8ab10dfa))))))) (q (q (q (q (q (w 0x2c15887950566 0x1cdc2418a6e801f 0x5240a187550f32 0x1e615887950f3e) (w 0x98409582290369 0x9fc09c81e5023e 0x81414e85010502 0x75c2fa861701ca)) (q (w 0x8bc12187a30e6e 0xc742488493057a 0x1dc43cf81290632 0xac43ca80790f4a) (w 0xacc0fe84d9045a 0x129c26c861305de 0x1df4116800b0f4a 0x2143c186fc810b))) (q (q (w 0x302007c00f0872 0x157c09485a707b2 0x1e8c2e38617091e 0xdec15e82cd087e) (w 0x2cc53684750e36 0x1cdc2ee84a70f3e 0xff415887951512 0x1c60388120810b)) (q (w 0x24dc5388201087d 0x1e404280710242 0x2a2439b85dd094e 0x11c41fe82b10f2a) (w 0x1e0c37e85d30f32 0x1e4c116800f052e 0x3e00582b10566 0xc642478be70639)))) (q (q (q (w 0x11aa038c4ad096e 0xb9407286190a02 0x12ac25a83430e6e 0x8b43cf87990c86) (w 0x7f4005844d0c36 0x230c2f14079801e 0x1e603c8438810b 0x18142af85e70c2d)) (q (w 0x277c33882bd0d5e 0x15bc357411f89da 0xafc5f4832b0dc2 0x1c6c39d84310cf6) (w 0xc05384171556 0x23b412a8041023e 0x13b43cf87a300f2 0x1e5415987930a1e))) (q (q (w 0x3c30d889f0562 0x1e4052875480f3 0x3c15887950f3e 0x1e60658156801f) (w 0x1a12052c6a50f01 0x1b242d585a703da 0x47e3c484c707f2 0x2b52095c1f50ee9)) (q (w 0x4ae3cf812b07ba 0x169c1fc86b9110d 0x10d43cf811f0256 0x12f43aa411f8afe) (w 0x8b44b3811f045a 0x141208fc00f0f3a 0x27c41f9832909ca 0x8b42a6811f01e6))))) (w 0x3c3ce857f0702 0x8b44b387990896 0x23f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(5,2040039),(6,262473514794783262530454724612),(7,1040457422433746984),(8,954848893111279751),(9,60480052338695),(10,9445746397714998100113),(11,15301640217),(12,14631420108),(13,2150158272886773930571461776523270),(15,139102516093015),(22,16979255381),(24,76472970562615615721472052),(25,116561655931021),(26,70126147164364328548991125),(27,2150187976193165593699170983927814),(36,345767763258634889695437556463690940997638),(37,13825794191),(38,1139547609217867828),(39,9076870068535266394247),(40,222652782395396),(41,2150187976495397048602828277604358),(49,22542404493329),(50,40136738021393),(51,1117018606568546321),(54,97926681115946059326627910),(56,32040113316026670788288543),(59,224857241894961),(60,3173222820734786846741),(62,117108256604190),(66,38387305811286820116381702),(67,9445881518899636953303),(70,923325895078477957),(71,963863239258472534),(72,963856090553655382),(75,16040190086),(78,7674498634683864121393),(82,118478493845378249523798084),(85,123709420797992),(87,1008923978503266390),(90,2515281262856001883397996347965444),(96,3911115110478942478382),(97,3557007385),(104,8560329651540653170750),(106,98531513046213137300832328),(109,8264848494286016135264),(110,84122639949876),(111,1135024764311314518),(112,959348643239198744),(113,69826102698015),(114,86321931657268),(115,17614299425299583302709274226899624006),(116,84122639835188),(117,117108257234996),(118,86321663090740),(119,2576128493781839092150446879735814),(120,8449455563653923258420),(121,52232104517700),(124,477431043759636509),(127,138555177050236),(129,2576128488947131951382708841807890),(132,2662693),(140,125351506911305),(141,3910993495694669717508),(142,262474118076943804446558969862),(143,567041523954186458277091852328),(145,1121519466812538966),(146,9224371949235441213587),(148,47),(152,37480611523167282027659292),(155,76168673036345256067563573),(157,477416198070542340),(158,563017027187785773),(159,97926681115942210632744964),(165,572015430349299716),(166,9408965508355497582782),(167,32040334640914662850658308),(168,136901614182452),(169,26642931716),(170,163),(172,1787975784867209222),(179,3020234781),(183,10773132750418941878276),(184,10773348923201055662084),(185,722987208006830026910370938884),(186,95119098552372),(188,92919806599220),(189,125905424130100),(193,563005484463259701),(194,8560320643241081217049),(195,6912548900),(198,563005484463366197),(199,9445881505696973373481),(202,463910897015136263),(205,10847144907794660253702),(209,123151745196070),(210,126455716831366),(212,34088887427113),(213,572017632728301606),(214,463924642991120452),(215,130298906443812),(220,16912449623),(222,213862125658156),(225,5192712837521593996528557071073305),(231,3689614556259667820550),(233,138548733771828),(235,307041168527758110209454997532),(237,463910897015136281),(239,68726859538473),(240,32039854985043495306338308),(241,563005484463366204),(242,102266259734690),(248,572025879267123253),(251,9445872477611964604468),(252,262472608284913012790901547012),(255,572017632325648415),(260,454917993894682649),(263,6912614447),(265,3355828239),(267,495452590437032015),(269,4685968424769251753998),(270,8523849788),(271,9408852910117939150934),(272,963862687354888232),(274,16913186940),(278,125905356439592),(281,69825901232169),(282,43984022265897),(283,3154370577),(286,68723436593188),(287,68724845813801),(288,4026900497),(290,8449572657244570042420),(292,15033172009),(296,491579),(300,247613700187344257582085865478),(301,69823015378970),(303,12550823988),(304,12013690932),(305,1787969186321080329),(306,2150175605558518066862000451928068),(307,9298226454232768348213),(308,56631627522125),(309,222108462727197),(310,122105418945713875579994118),(316,846777896962129972),(317,846777896961998900),(318,828760198978109492),(319,846774597487591476),(320,846777896022474804),(322,5172586445541567549735895783719047),(323,37480611550192178326708252),(326,101716168220724),(327,722994765859476658572774146052),(328,7822320299544079278120),(329,17614319677993487670919285338238140420),(330,1148557009912316066),(331,136351858360373),(332,136351858229301),(333,344393672296615890307406537343077947375656),(337,38387859362267956112588825),(338,31133049948873631759269904),(339,611612505554079163135789662260),(340,1135023662652203037),(342,37480611550192178528067612),(343,60480387932233),(344,14295564328),(346,756690505815466024),(347,9798992004),(348,1787969185918386194),(354,14363033684),(362,222108462858293),(365,842263300809064500),(366,139100906020916),(367,1139514621251829917),(368,851275997957562420),(369,16711950423),(370,139100905775156),(371,70126220933327874010636341),(372,860291444220592181),(373,4026867729),(374,10200883224),(383,8523595823),(386,38387305910391852992135199),(391,138549740183592),(392,4095641104608263618604),(394,4685927909965798080543),(395,9445881510652762874046),(397,7382482989),(400,53332153065545),(401,1824004580007124998),(402,5131917618512972025991088919117849),(403,1135044006570106920),(406,17946728128607861300258961841747083310),(408,4612064349935225765912),(410,55531914567757),(411,69827176300591),(413,2028456387321068404112584624766997),(415,69825364361264),(416,9335083938325132976273),(417,477434892855656477),(418,1040457421494190213),(419,9445872479805886849092),(420,4543769842966944693432111093366920),(421,33551602663459633196646444),(422,954875284611965060),(423,9482734463104530923718),(424,1026937276964839556),(430,68723033874473),(431,558512881428783188),(432,56631359103055),(434,77078356079842593428635700),(436,8214638354832291268793422252752900),(438,609133602755144512689227243682),(439,9408884439714182586569),(442,139096341798942),(444,1139536064412590180),(446,1008922878186553465),(447,1035941177416278150),(449,3911164653922127618089),(456,14905541226990418739244),(459,1139535514053419196),(461,55528894382125),(462,1837526928123871308),(463,117658012811350),(464,846777894948724788),(465,8389042221),(466,123159664394265),(467,1013394035576586309),(469,1153060609606262836),(470,963840146359984214),(471,6913040431),(473,8523849757),(475,1144052852273717333),(480,8264866510883816996895),(482,633901771609009806824627011636),(483,69827377479733),(491,37782953658532082641051652),(493,14905446626656480796713),(494,1842030525603495980),(495,117656267792470),(496,60477233561645),(498,4685968447312394502206),(499,116556621946910),(500,8523849822),(501,77380661434359820144066734),(502,1139514621251829812),(504,609136323133165802925433847856),(507,69825900986415),(511,53332622778385),(512,37480722248663321169739820),(521,222109872504885),(525,172883715110686311046867104226388396458002),(527,32039227651603962179764230),(528,140202431144134),(530,1022420481855488052),(531,1022418281489924148),(532,8412399913478956482584),(534,110508972343320),(537,9372085527150213128245),(539,8523669591),(541,968391031027638324),(542,74960337548573631176671284),(564,309517049934625063846818136068),(572,1139542110049198132),(573,8322211925),(574,68723637919785),(575,1148555905367113890),(576,8449455555407921709108),(582,2535563667321644799294094920695812),(592,1842011281465352196),(596,1837537374558232663),(601,4161183773),(605,6789108968389184987272),(607,1071983720276877513),(608,15089896044747857125382),(609,139103522553943),(612,139648178307159),(614,26642653209),(616,26297235796271148740812806),(619,8523259933),(623,4612140928723895951396),(628,139104998785065),(632,1144032516342005844),(636,8412201745201760739369),(639,14227791956),(641,1139527816062410804),(648,8389115963),(649,963886878691368984),(653,17046683732),(654,56629546967087),(655,609133602644441458771784704025),(656,15033172055),(657,1153060607123234868),(658,103915594154037),(659,15034138720),(660,5172633493308279950223075567976615),(663,1144006671443173416),(665,8264825944947502260245),(667,9335065904132461371444),(670,633902378470167534938625310772),(672,5369077797),(675,6107619398),(684,9334881253798960111668),(685,631419243840446821342454792354),(686,43984559145005),(692,1144030862041358423),(693,563005485335814217),(694,1139511871331786804),(700,108308271325257),(701,138554371571884),(710,1144031967324389497),(711,7859159753297231028276),(712,13503584176538181550126),(715,959370087072161844),(716,7181443145),(717,131407076245678),(718,9297843628468399939605),(734,2211045120614873819911350741155844),(735,117656267702313),(736,86321663098932),(737,9298280519967949103128),(738,138546787024920),(741,6788964824609578360884),(746,1819524075560091677),(752,32989308690452),(757,454910295165534213),(758,3136185197056112009221),(761,116556286443604),(763,963886878959804444),(764,46733271146501),(767,1144050659022061655),(769,1842018978516606982),(770,69827176153135),(772,238718270792998917),(773,38387453533867544619982852),(774,1035945576267456614),(776,572025879535648874),(777,77078171657476889766510782),(782,139102583947294),(787,60476696707117),(790,1148539965200310470),(791,1153060609606852813),(793,1153061708313116862),(794,15435874391),(798,3910894407155743629318),(800,1842040974185308206),(803,213856219611140),(804,69825901346907),(805,216055242866692),(806,69827377405983),(807,454917441991155717),(808,1751958533056086060),(809,222652312633348),(810,17046683735),(811,224851335888900),(812,463926292795433001),(815,59380405968901),(816,1144038014705451032),(817,67961953831328633486393141101651501072),(819,3099287206958400061444),(820,116558702551137),(821,3350805),(822,212944426952098962589981130756),(823,3318039),(824,144296673259818647136000778128684145065990),(826,3219749),(827,3252517),(829,3350821),(830,3959857172),(831,3252519),(833,3350823),(834,1769972931565568044),(835,1751958535203831884),(836,1783483730447679532),(837,1769972933713313868),(838,1819512527466643500),(839,117653515968550),(840,3219773),(841,69826371133471),(843,3350845),(844,8389042212),(845,32039670382477177874800665),(846,572016533216534565),(847,9445795932904865898549),(848,3318085),(851,3252551),(852,3285319),(853,3318087),(855,8523710511),(856,1824016129241759820),(857,1783483732595425356),(858,118208775061544),(859,224307217989731),(862,684593876161511445),(863,8523825255),(865,16912310325),(866,3318109),(871,3318111),(872,963155133554658954288906731593),(874,77078356093389130800840861),(875,1139537163924217958),(876,252558206309889687446362308612),(877,1013427574171172950),(879,37480722248671019093557292),(881,328801257114370053),(885,69825901404205),(886,69827377766487),(887,30830560059390264262836228),(888,9334881261495541506100),(889,1787969185918369801),(890,69825901010985),(893,262461424171356899302904479748),(895,46733204037657),(896,32040223852353383504846852),(901,123709352558616),(902,7449518127),(906,563009331076177940),(908,609133602643950569161650413588),(909,4026966036),(917,328789163828871193),(922,69825901150270),(924,138555176222816),(925,3557138452),(930,123709353025560),(937,136903626850329),(939,4685950429615417294901),(940,4685950429615417368629),(948,6375989296),(953,4685950429614746181685),(954,8523317279),(955,1148557009174143191),(956,37936372719621),(957,14362001471),(958,968366289129832488),(959,9408979014756534509774),(960,98531217821736868141146180),(962,2150175607069564678940141260472351),(963,68726255329297),(964,262472306053458114634320543774),(965,37782842978067640652005407),(966,9445881522749001416866),(967,314474552932176656450661597230),(968,69822545387549),(979,1319623417410527310),(980,32988906004525),(982,1139528367697264668),(983,37782843009597783496925204),(985,8412152194057900466201),(986,4612176960270029504558),(987,6510272597),(988,309517049676361638518802726956),(989,136899398893592),(990,9371972920119111884869),(991,507921),(992,13422362687),(993,16643981337),(994,64380760554111020678324294),(995,5608373194544170369048),(996,8523595835),(997,262470492258846274375459053572),(1012,43985767292969),(1020,60480052314163),(1027,53331616145439),(1032,563005484463366164),(1042,1148557008301646014),(1044,37480722248671019294900268),(1048,491551),(1049,463922444504809545),(1050,238717171281338376),(1051,136903425425432),(1052,69827377741886),(1053,3556974597),(1054,69825297276990),(1056,4021845121114304888878),(1057,382838957232504857),(1058,46733271146521),(1059,13422362649),(1060,455608179411777897988442202121),(1061,38386567995580262140592152),(1062,69827176489022),(1063,1153061708313116883),(1064,8781695141208057897161),(1065,140204713017569),(1066,10469695516),(1067,140204713124076),(1068,60480052568134),(1069,65976335400984),(1070,311994441502579288907440308268),(1071,65977140707352),(1072,69826102698013),(1073,3910993494594285674500),(1074,2515281265274702005318794948755484),(1076,84119082680392),(1077,1013427574170894408),(1078,454910296507842580),(1079,1040457422434017446),(1082,40134926082068),(1083,8523825246),(1084,140204712927420),(1085,454910296977907782),(1086,689132662241525788),(1087,126454038577239),(1088,3557064724),(1089,139104999669869),(1091,32039854985043497118449708),(1092,6913015855),(1094,14362001456),(1095,7896039713597162946600),(1096,84120693293128),(1097,1148557009912398008),(1098,30528992912474685042966564),(1100,725165861937872926),(1101,218255138693124),(1102,140754468438125),(1103,139649251532840),(1106,38387490413869084560539692),(1107,3911146639524423262233),(1108,9445872431973909471252),(1109,68727664902197),(1110,491561),(1111,507945),(1112,1040425),(1113,16710795288),(1114,9187433413538822389784),(1115,8523235366),(1116,10201038872),(1117,454896551270432809),(1118,491537),(1119,14227767337),(1120,53332622827593),(1121,14942191478422131326982),(1122,1652879343401680972),(1123,8523595814),(1124,10469212185),(1125,8523218975),(1127,10201260056),(1128,900803498021822473),(1129,32039670540121858879045636),(1130,262474420013228281626552745988),(1131,1044961022799282285),(1133,15033171993),(1134,222108462866476),(1135,14362542104),(1136,4026966052),(1137,53331213451272),(1138,1139528367697231896),(1141,68725181423641),(1142,8523259942),(1143,14227767321),(1144,1040432),(1145,6510329929),(1146,9335097462319832735945),(1147,1139528367697362984),(1148,9335097462319832735908),(1150,9335160511064274591891),(1151,60480052248614),(1152,4161183782),(1154,3800484189480675614761),(1156,1139547059529613432),(1160,309517049934656585198603714604),(1161,10810246937490304999433),(1163,8389042224),(1164,69825297104934),(1167,328789163828887577),(1168,69822545518633),(1169,8389115957),(1171,9408979023552627589282),(1172,436889300727308313),(1174,8389607469),(1175,68727664451629),(1176,9076870067981147463751),(1177,8389042217),(1178,7248551953),(1180,218254266122244),(1182,1026930674592751688),(1183,117656267702335),(1184,77380586962747860722294825),(1186,3557081119),(1188,1450046),(1189,68727664844853),(1191,46732801245209),(1192,314470321581096005162399907893),(1194,15053115172981817532478),(1197,55528894308390),(1199,16912449561),(1200,17046683673),(1201,1144000075715584085),(1202,14362001433),(1204,463922444504735785),(1206,1753113),(1209,117661971939353),(1210,3099179118368319913988),(1212,382843355748802580),(1215,311992929939422362203222278174),(1217,1139536064413335652),(1218,68727664844860),(1219,32039855016569795229851673),(1221,68726255288356),(1222,139103657795686),(1224,88255274563517779733061636),(1225,138554371514557),(1227,1035944471051493460),(1231,139104865656919),(1232,37782842955549641508503596),(1233,262470492295739762520797470745),(1235,9445881522749001416894),(1239,91812442480676),(1240,26642423812),(1241,69825498669118),(1242,1837526928593731665),(1245,60479918317645),(1246,22541934731269),(1248,1139548157295329328),(1249,3221561352),(1250,876592),(1251,16711852119),(1252,16980287575),(1253,15435874329),(1254,27112849468),(1255,16643981375),(1256,900789749294735389),(1257,8523227183),(1258,15436284006),(1259,70126220825214540153864254),(1262,13422649441),(1264,16912310332),(1266,1819512527668027438),(1267,507949),(1269,6913015815),(1270,46731995848709),(1271,59380540940324),(1272,463924644064911433),(1273,56631426293839),(1274,59380540940356),(1275,6778626084),(1277,85768417222686),(1278,55531914502212),(1279,222108462686237),(1280,6913040391),(1282,69827176439887),(1283,26391030702085),(1286,8389091359),(1287,631425591586668718407550746814),(1290,90716957876292),(1292,3221610527),(1293,7181475908),(1294,69826370846779),(1296,10810269442293295915054),(1300,1787975784061984793),(1301,14942434715138039472204),(1302,14610393321811267543116),(1303,12913288357382309134366),(1304,13422108697),(1305,68726255386672),(1306,14966071369),(1307,9298059802902398771287),(1308,74357129229057795260227592),(1311,7181492294),(1313,32038674240281149647765508),(1314,53331616145476),(1315,8389001261),(1317,6912622639),(1318,3910970977696532865028),(1320,53331683303455),(1321,88255311515560969450618884),(1322,1040444),(1324,454910296508121096),(1326,130298906689604),(1327,56631426146377),(1328,69825901346878),(1329,69825901371423),(1330,136904297865240),(1338,1121514515990118440),(1340,454917444139032612),(1341,7248404528),(1342,69827377872958),(1343,393247),(1346,253969),(1347,46732801359901),(1348,5704687645),(1349,14227767356),(1350,45943830283361617287807000),(1351,574468863618817452035002777672),(1352,8707908163812835532964),(1353,9335128966624020021405),(1355,8523825262),(1356,29139809804293),(1357,335903),(1358,56631627538511),(1359,81917643235378),(1360,29140413816852),(1361,14362001468),(1363,16643981399),(1365,88255274419400942389723140),(1366,8523317296),(1368,7382573073),(1369,138554371571901),(1370,4161241129),(1371,12684083241),(1372,7382630441),(1373,499955090552553521),(1375,1548350),(1376,1564732),(1377,486445391383535689),(1378,1116978477548707925),(1379,4160987157),(1381,3800470679781909323849),(1382,8301958157414907936913),(1385,9408884439714182652111),(1386,224307687710798),(1387,16643711061),(1389,68726255534148),(1390,5167980614),(1393,1245271),(1394,69825498570814),(1396,16040902799),(1397,1139547061006106812),(1399,15053106172381041901644),(1401,1564720),(1402,9194119188),(1403,136351858229289),(1404,139104998924305),(1408,1130538761300140230),(1409,1044962120431878255),(1410,123153691615262),(1411,140754467790909),(1412,15906668685),(1413,1040431),(1416,140204713124028),(1417,55528894308372),(1418,1837526928593690702),(1419,68723637919792),(1422,454892702778163205),(1423,9408979023553500029150),(1425,4094124070),(1426,495452590436966473),(1427,495452590638293065),(1429,55531914502217),(1430,55530907869257),(1434,56631627382820),(1435,53881573187643),(1436,139652338819167),(1439,1148541614467727558),(1440,5369094183),(1441,37480759142159166646894668),(1442,53882177339442),(1446,382851053470777349),(1447,314468810017979606455237853228),(1451,1117009813630009368),(1452,136903492550680),(1453,117106042126360),(1454,136894969708568),(1455,30829305680793252013326340),(1457,3910993494593413103620),(1460,21761550277852453192908804),(1461,21762140573662811898560516),(1463,1026906483659120725),(1464,60479649685552),(1468,222108462841897),(1469,436896997912944708),(1472,247606143699950350403966746630),(1473,69827176529999),(1474,11275001896),(1477,1918587497650908610564),(1478,14610298741271156154444),(1479,15301640279),(1480,37480611550192178326765596),(1481,56629010014249),(1482,69827377815614),(1484,56628070391816),(1485,32040039452484234213965868),(1486,463918595744276548),(1488,10773132750418941878293),(1489,55531914371117),(1490,1842030525804879918),(1491,32040113270986826156777518),(1493,1319612968828518444),(1496,69827377856572),(1498,69825498636361),(1499,8523849831),(1500,32040334510303126428524548),(1501,382843355748802585),(1503,454910297112125460),(1505,1783483730783207455),(1506,3726625148993857298457),(1507,454917444138770437),(1508,8523726907),(1510,7248412713),(1513,1153061708313116735),(1514,13429788191944442781740),(1516,69827377815646),(1518,563006585048834121),(1519,4161241133),(1520,60478508638253),(1521,7382630445),(1524,262474118076930293647676858374),(1526,8389509197),(1528,1819524075560099884),(1530,69825901084731),(1532,67627347927078),(1537,1567320846488952860),(1539,8389492795),(1540,1035913683048079445),(1541,8389042196),(1544,876585),(1545,1040491),(1546,1639378441399468076),(1547,7248404551),(1548,8389484597),(1549,900805693891321928),(1552,13422485576),(1553,55528894341140),(1556,37782842955549641307177004),(1558,29140078370836),(1563,46732801286149),(1569,55529364168745),(1571,2400521),(1572,2515281263158676100723159223992340),(1575,69825901346847),(1580,32038784961280735921094660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e72095c44b0f41 0x2d0a09cc2f517ea 0x2d045fc4149891e 0x1aba0abc57f066e) (w 0x15fc1fc8a7d0dbe 0x131425e81cd0f3a 0x4e408f87550616 0x55c276822d001e)) (q (w 0x3c3ce8139023e 0x4e62248798823f 0x1e5408f87930922 0x13141ce415b8562) (w 0x1a9406a417f897a 0x287431086850b5e 0xf3c5f087688303 0x55c41486ae836b))) (q (q (w 0x15fc180831b0302 0x56c3aa84bd098a 0x10d411684ed0f3e 0x47e08f800f0f3a) (w 0x55e15882b50f29 0x25fa0adc4b70ea9 0x120c247815b03c2 0xac43ca84350f3e)) (q (w 0x11243cc8717023e 0x73600e822d08a2 0x2be42b886630535 0x1e8c2fa83250c2e) (w 0x1e7c248848f162a 0x1e540ab83810f4a 0x1e8438b811f0562 0x1d542568451089e)))) (q (q (q (w 0x11243cc822d039a 0x11240ad8798839b 0x6a0e6c1cd045a 0xa2c083810d0a2a) (w 0x279c03882d90542 0x15f431b82ef0632 0x2c545a1897f0d2e 0xff4241848f0926)) (q (w 0x1e7c18786010bea 0x10d411684a709da 0x1e942ed800f0f3a 0x1e540e68793023e) (w 0x3e116815b0562 0x1ad200dc44b0f31 0x1e54110800f801e 0x2ac3cc40718562))) (q (q (w 0x23dc03887a1064e 0x2402007c2b1001e 0x2cc13f40718082 0x56e1c08a74823f) (w 0x73615e884505c9 0x99426e81f90ea9 0x193c08b803b0906 0x1e6c3cf80cb0412)) (q (w 0x1e542478381001e 0xf6434541e18562 0x99432e84dd0b4e 0xec32f848300de) (w 0x10f2037c48f022e 0x1bc059842f142a 0x73457c86170abe 0x78424887a30bea))))) (q (q (q (q (w 0x1e7c224879902b6 0xac43ca800f0f36 0x14bc22887170702 0x2efa037c1390f3e) (w 0xc5441e81d704de 0x1d54180877513ce 0x1e5417f87c90f3e 0x4b4007879b0562)) (q (w 0x4e6300806f0f26 0x301c3578b831851 0x56e2b085e9125a 0x8240b78027177d) (w 0x73627b84fd0b6a 0x56c3d184750271 0xac43ca800f0f36 0x2c2c42041e18f3e))) (q (q (w 0x1abc5d581cc83db 0xd4c52c41ed83da 0x73427289130a56 0x1a2c05241cd89ee) (w 0x17740e685630b3e 0xbd4426857d0f3a 0x1e7c0f685f11792 0x1e6c1588795086a)) (q (w 0xff415640a5801e 0x159412185ad03db 0x294079813883f3 0xa4409681e103f2) (w 0x56c3d185df0a9e 0x3c3cd806f0f26 0x2963cf82b10f2a 0x1614079889f0c49)))) (q (q (q (w 0x1e6c3c9861b0522 0x187a09cc2b1001e 0x8e442085ef08ea 0x56e5e485a70b56) (w 0x16f452980bf0cad 0x139453c84f70046 0x1a94356852b0cea 0x15fc3ce87810bba)) (q (w 0xfc1a9815b0afa 0x1e543cf838d070e 0x3c3cd84350562 0x56c1fe877c82b7) (w 0x177c2a782910272 0x1e6c03787930562 0x2960528717001e 0x1aa09cc2e50c2d))) (q (q (w 0x1acc32e80f307fe 0x56e05f81590c96 0x56a0f0ca450b79 0x158c24181e10196) (w 0x2094549861883c3 0x7820fcc63b0eee 0x7861fe8387007e 0x7840fec0d30bd5)) (q (w 0x4e40fc879911c6 0x157c2b087a30bea 0x1e5414887710f3e 0x1e6c03787930562) (w 0x78605287a5001e 0x123c1c3803f02b5 0x56e1fe848311c6 0x56c3cc84cf0da9)))))) (q (q (q (q (q (w 0x1e7c0c682090f46 0x1e7405287a50ee2 0x16d45df80271586 0xa440f084fd09ee) (w 0x1bc3c982b10f2a 0x1b420adc00f0f36 0xa3c0e686730afa 0xd943d1849b125a)) (q (w 0x1c5c03286fd028e 0x177c2a7879f089a 0x1e7405287a50bb6 0x9c05985af1586) (w 0x13f427b85b5177e 0xac43ca829103c2 0x3c3cd806f0f26 0x50c21e406582b6))) (q (q (w 0x1e8c37e82e506ca 0x1943cc8491126a 0x5745df80b302b6 0x78427b84fd0b6a) (w 0x1e542ef80a50f4a 0x1bc3c982b10522 0x1882032c00f0f36 0x28ac30b8bf10bce)) (q (w 0x157c2b1856509ba 0x2c443d2857f09ee 0x1e7c1fe832705ca 0x1e6c3ce84e70522) (w 0x1943d0800f0016 0x6c158806f0f26 0x4aa00dc0650f42 0x1dcc3d240a580ca)))) (q (q (q (w 0x4ae15887950f3e 0x18e422981c30e2d 0x2943cc83270256 0x1e84005879d0036) (w 0x1bc3c9879500ca 0x3e007879b0562 0x179c2d78a5d0c2d 0x1961b58a588037)) (q (w 0x1a9452980010046 0x10541ce868b0cf6 0x2962037c5b514f2 0x2aa052c38d079a) (w 0x12443cc40ab801e 0x3c3cb847b0156 0x1ad40ab82b10f2a 0xa4a007cb850f2e))) (q (q (w 0x8240b68a1b13fa 0x4643eb40ab865e 0x4ae1b4868c8233 0x115c0a1c0fd0c39) (w 0x56e23288e482af 0xf120abc45702ae 0x18720c6c32f068e 0x63416241c3821e)) (q (w 0x6364c188e5051a 0x1164390801f0e59 0x2120c6c157031a 0x1d04042c10101ee) (w 0x148c08287f70ffe 0x454236818d10f2 0x55e1c08157031a 0x1ba0a1c14311c9))))) (q (q (q (q (w 0x2efc310884d0b0a 0x1eb424e8ac70036 0x1fdc19781430a6e 0x163417d81c30fbe) (w 0x18ec0d389831212 0x1c820c6c1570c7e 0x11644cf81cd92ca 0x55e0ab863f031a)) (q (w 0x7c0c6c8310c39 0x115c3b541e1857a 0x80607b88c283f3 0x55c102c2bd1545) (w 0x43c0fc861c8413 0x55c10481e10412 0x78622b8aa682af 0x7840fcc4570ff5))) (q (q (w 0x23e04781cc83c3 0x2424047810502b5 0x6b4055408f83c2 0x139c4f5832f129e) (w 0x106c2f88a4c8157 0x214c3ff82fb01ee 0x2cd40d6855f02da 0x1fdc1cd84d913ea)) (q (w 0x95407e8a4b09ce 0x279418c41e18156 0x46c3fb80f70ca6 0x1fdc1cd81e10666) (w 0x95427389eb1496 0x78622c87de8237 0x1a22104c7f70b7a 0x11643ef815904a2)))) (q (q (q (w 0x6b40b6820904de 0x1c841d389f5166a 0x139c52589eb0236 0xde40ab82550736) (w 0x296208dc08f0fee 0xc72022c03d008a 0x1145af82f70416 0x5b60fe80bf0d1e)) (q (w 0x2fa20d6c1af0c2d 0x1c45af41af80e2 0x69c0b681e08413 0xe442c6416d8e42) (w 0x128c31d80f30d8a 0x157c1de869f1722 0x2efc2da841509ee 0x9cc15f84590fbe))) (q (q (w 0x1c841d3816d1542 0x9541cd860109b2 0x1fdc047837902ae 0x70a08dc9650236) (w 0x23c08d8157803e 0x50c4e481f8811f 0x130c32c85f28237 0x46c36d802d1392)) (q (w 0x3a08dc08f001e 0x50e016808f117e 0xc607281450061 0x3c0b6c3831885) (w 0x4bc55141c38fee 0xbdc178812a83f3 0x29e40b08247063a 0x2efc2da8417178e))))))) (q (q (q (q (q (q (w 0x70c018874103f2 0xde40a187f70fbe 0xc608d808f001e 0x7c0a1c2471119) (w 0x46c047800f0062 0x2392047c1cd0063 0xc404789c9020a 0xfac29286148063)) (q (w 0x24cc397408f8bea 0x6ae2bf81aa8237 0x1c720e1c2cd0305 0xfcc39181f98892) (w 0x8e41ee8887136a 0x1ca418885a90b4e 0xb0c21785e08443 0xd8c3fc82708453))) (q (q (w 0x19dc069815902e2 0x94615e8424845b 0x99648888070f09 0xe341c380210941) (w 0xa4617d83c6851f 0x10c40208ac71715 0x2a5c2d985b1116e 0xb943d6429385f6)) (q (w 0x3dc08086468537 0xab64c882a18ce6 0x2c41584910be5 0xaa43a642b18a1e) (w 0x2b142f942a98cd2 0x1ffa159c50f0016 0x732016c7ef005a 0x3a15ac5df073e)))) (q (q (q (w 0x173413d41cb8396 0x5ee0bd800e85eb 0x98413e430b9002 0x306c3e6427d81ba) (w 0x37606e83a0861f 0xaea18ac5cf04f1 0x2a6c3b542bb84be 0x10fc1a9887a864b)) (q (w 0x120413d88130b9e 0x22bc0074327851a 0xff43b582f9064e 0x224440487eb146a) (w 0xe7c2ed844d088e 0xcae2e4827a864f 0x3a03ac075001d 0xbe449141c7838e))) (q (q (w 0x3b6076827e8667 0x45c07b810116d5 0xd1e0138974866f 0x2c3fa436580e2) (w 0x1d0400f85f686d3 0xdb6208836c86d7 0xde626984d50031 0x2e9444389b514a1)) (q (w 0x64c4a243838592 0xd7e23d835e8723 0x21a10fc4cf043d 0x154c42e40878bb6) (w 0xe9e0058a0e8743 0x2c721a5c5530695 0x2c30943bf81a6 0xf261668714878b))))) (q (q (q (q (w 0x17b21e6c5d90a51 0x93c00743cf8192 0x5d60ba800e849f 0x3a1f5c543001d) (w 0x1514007440f8a76 0x10e629f800e8837 0x3a126c24d001d 0x204007407f80fe)) (q (w 0x20e041800e8103 0x3a03dc07b001d 0x5e4007407380e6 0x6760ce800e82f3) (w 0x3a0cfc19f001d 0x5dc00741a18342 0x5f60be800e82ef 0x3a0ddc1bb001d))) (q (q (w 0x6dc00741bf837e 0xa36146800e836f 0x3a0a8c151001d 0x72400741c18382) (w 0x3e0e2800e8393 0xa5a0e2c1a70a95 0x57408f41a7834e 0xa5e0bd8508823f)) (q (w 0x10f656186071789 0x44c339800302e1 0xafc164866f0ca2 0x664139827513ca) (w 0xe12a828b00f2 0x27a089c581055d 0x1ffa023c0a3008e 0x1fea04fc7fd1762)))) (q (q (q (w 0x7c38f40a3954e 0x7c3e642af8e5e 0x1206013817088d7 0xb1c12b823d04e6) (w 0x2f7a12bc6750d0a 0xf0444c44a18592 0x36c55087428783 0x41c62c40db8166)) (q (w 0x3a40bc82808947 0x72c0d281c681d3 0xac0148880834b 0xb1e16385e08053) (w 0x1ec0df827d056d 0xa0c0a741bf80ea 0x20cc0a08318829f 0xb0c1688a428507))) (q (q (w 0x1405b86fa897b 0x2efc08f8a78800b 0xe3e1c78420823f 0x1852261c1550f19) (w 0x23fa155c30d0556 0x2ac40a44ef8326 0x2ae40e87ed0e5e 0x15f4280c84f167d)) (q (w 0x133c0c784ef06a6 0x1ac40a082d489df 0x201c247848311e6 0x22412782068283) (w 0x5dc283420782ee 0x194c16a41778ae6 0x1f3c45387de8a0b 0x19dc2db8aaa8a17)))))) (q (q (q (q (q (w 0x221c3448a5f045a 0x1dc1ce422d8622 0x10bc33e840080ef 0x160408981b509ce) (w 0x11d406089f3148a 0x954525848f11e6 0x3040a087648183 0x120c15f83828183)) (q (w 0x1d6c18c8a4b091e 0x95406087c10faa 0x50630080c193ba 0x169c098851515b9) (w 0xb2c5d28ad5095a 0x2514418880711e6 0xb2e1fe82551496 0x5043e687e50eba))) (q (q (w 0x15720a0c60113ba 0xb34060442f83d6 0x12443b640c19062 0x2a2a060c0c1095b) (w 0x50406087ed059a 0x10540f6838c8183 0xa444084310046 0x41c282414181a6)) (q (w 0x5044a282f90332 0x2e02292c255150e 0x128416681c3020e 0x251417c85250332) (w 0x1f8440187d10ec2 0x30612a80c1100a 0x7040e4817b0a91 0x2c8c24982d88333)))) (q (q (q (w 0xadc03a81990312 0x1ac407480dd0d2a 0x201c4f3822f057a 0x20c417c848f0906) (w 0x277414685df14fe 0x2bac1788abe8393 0xcbc2d3855f0802 0x25fc52283d9036a)) (q (w 0x123c479812908ea 0x6d61fe80070bbe 0x4542e289dd0c36 0x221a0e4c4910392) (w 0x2c8c2db852993e6 0xc640cc81890516 0x120c094822f0486 0x177c53f82f9091e))) (q (q (w 0x1fc381452f93ba 0x1f541468a850a5e 0x75a0e4c1c90eb6 0x2c8c4438497092a) (w 0x1c1403f81990312 0x90c11c824b08ea 0x20c440388f3045e 0x277414685df14fe)) (q (w 0x3040e4875d0f9a 0x47c18582788393 0xa2c12985b70b72 0xaf411781990312) (w 0x1f442ef8319063a 0x1c2403f82f9051a 0x7243f08761150a 0x3dc28240c18182))))) (q (q (q (q (w 0x221c1e98858823f 0x169c5f183bd0802 0xbc417b86370afa 0x66623a84a705de) (w 0x3062ef80c108e1 0x29320e4c8db0e45 0x11dc5a2430b8e76 0xbc4563826c88e3)) (q (w 0x11c444386b10262 0x87a23bc2550736 0x17d431d89270c5e 0x1fdc292875e8a0b) (w 0x14960608007089a 0x1494297c98d1039 0xfc03545258182 0x8a42d2838d070e))) (q (q (w 0x95c116865d180e 0x245c1d182390496 0xb340c184890bf2 0x113430681838936) (w 0x149408a80c11832 0x1ddc1f184e28453 0x8b6267863b0efe 0x1bfc4228a211321)) (q (w 0x1414411872f0282 0x2a24003815509da 0x92c49380aa8497 0x292c2ed84cf02aa) (w 0x8a4060852f04aa 0x2ae11485df08da 0x5c43398a5f0d0d 0x9dc24d81f30b6e)))) (q (q (q (w 0x60c06583c904e6 0x60e16684890bf2 0x13b4197843d0851 0x16aa0c1c2cd0306) (w 0x19441f982390b12 0x7cc0b886730d0e 0x32c37f83c904ee 0x122439381e30936)) (q (w 0xb342fc8183059a 0x2ae11480ab1832 0x1cf438181470459 0x209417784b30f7e) (w 0x60e00387cf0fb6 0x8a6003844d0f9d 0x96418883630a2d 0x126c0f983d70b6e))) (q (q (w 0x2eec1e4827304ee 0x8a438e80cb0dfe 0xb3424481c30bf2 0x30405581830faa) (w 0x60e56088248157 0x80613581010401 0x60e41881830ed9 0x133c397863b0985)) (q (w 0x21e44af42298bb6 0x11340c182bd0452 0x8a614682448307 0x8a439081290401) (w 0x17d41d5836b0062 0x60c3fb82250c76 0x60e05580c1000e 0x262100c44d0181)))))))) (q (q (q (q (q (q (q (w 0x170409a809300e6 0x6204cc15505c2 0x11c050808b012a 0x103420480188117) (w 0x24c0f2408b8116 0x138402380a10112 0x554039808b010e 0x108c1bf843e808f)) (q (w 0x138a043c5db0752 0x103415b80b1069e 0x641bf808d159a 0x181c24482208113) (w 0x126c45c82d10586 0x17c431408d8e4e 0xc6418f81170486 0x32412188628127))) (q (q (w 0x27840498319063e 0x49c15d40958c02 0x264023808b0bfa 0x22e2e08073028e) (w 0x2ba42cd83e30135 0x11fc15d814d0266 0x93c12682e103ca 0x5540a380730116)) (q (w 0x2b0437c85c1099e 0x792039c8bd01fa 0x11c127808b849a 0x1d8c37c817b05b6) (w 0x51c37c404782aa 0x26e07e86f88133 0x21c04440a1917a 0x133c18f80770796)))) (q (q (q (w 0xbc424d84890bb6 0x3f445e80990142 0x78c023860113c2 0x3f445e809900e6) (w 0x1cca023c319011a 0x23424f8047012a 0x1a2419182b8808f 0x1ce09481010d1a)) (q (w 0x21e16882c301ee 0x23402380fd0ece 0x60c05580c10402 0x1c8404a875e808f) (w 0x1c5ee87f30452 0x1fcc1148721010e 0x11c30687f717ba 0x11e05580070306))) (q (q (w 0x1c72043c3850861 0x1f3c2268089908e 0x11e0608007008e 0x24c1d180c710c5) (w 0x24e0238a8a811b 0x113404ac8ef0e3d 0x28602380c10133 0x1ed2055c1570fbd)) (q (w 0x16d420c88ab14be 0x147414182f30b62 0x168459240b186b6 0x16c42da8b171156) (w 0x1d74058c2830162 0x1f943ef80ab0fda 0x21e43f640c98f9a 0x32606482bd059a))))) (q (q (q (q (w 0x15842c185470659 0xd6c5938a9d09ce 0xa3443e8280824f 0x1f8c0bd81050e3e) (w 0xb4c16182bd024e 0x32405587ed0126 0x1f9c3f280a10fbe 0x11e06080470f9a)) (q (w 0x1712049c77b1245 0x8444040a192be 0x8601488e30046 0x2942055c451008d) (w 0x1dc18f40c187ea 0xb5417e82f30706 0x120c24780c10d62 0x2dac11b86888193))) (q (q (w 0x49e07a80fb1136 0x32c39d86ff079e 0x1c4a099c0cb022e 0x1a2209ac7290192) (w 0x60e39d81578252 0x26c40c185511269 0x32c41d86ff066e 0x7240238381026a)) (q (w 0x4240b841838156 0x126c0f984f5067a 0xf242fc827712f2 0x1af2084c0cb059a) (w 0x5c6605892305f2 0x60e02384490305 0xc7c17882431499 0x80641d81290632)))) (q (q (q (w 0x80416482bf1499 0x114438f81291076 0x60e0c187e7008e 0x1c3fb80c90ebd) (w 0x1c122c7f10443 0x1d7a12bc1830497 0xe0423187210266 0x95c02380070fee)) (q (w 0x15cc10341338306 0x4cc0c182c4840f 0x1a641d1833a8267 0x134c00c41839816) (w 0x89c1bc814c84af 0xd0410381e50446 0x17d420d817b001e 0x2cdc34642238102))) (q (q (w 0xcdc4698323139a 0x2cd44f783390aca 0x89e500812909ce 0x96608b8023066d) (w 0x139c19c8abb0a2d 0x434392865706ce 0x1a9c14e8223020e 0xe7435988870e22)) (q (w 0x8e424782bd01f2 0x30437b822f03d6 0x3f453f88310906 0x2be40aa80070702) (w 0x22c11142778bea 0x22e172820702aa 0x10c400c84d506d9 0xcdc1b980250842)))))) (q (q (q (q (q (w 0xb6c05985c1022e 0x1d8c0bd83410116 0x176c1c086f90e26 0x27ec2fa8af902aa) (w 0x27345d18ba0804b 0x89c12c83230cf2 0x1c4c24789f31402 0xe0413b802509ce)) (q (w 0x17d457c80ab008e 0xb6418c40258266 0x1a9434882890926 0x154c2aa851901aa) (w 0x1c1cc81d503a2 0x22c01280a08117 0x72409980470702 0x9605589d50156))) (q (q (w 0x1244045c4510391 0x12ea012c047004a 0x120c07c874101ca 0xa344f980070fee) (w 0x8a43f984e7066a 0x1fc42fa8af90e0e 0x124411240ab800e 0x1c3f880830156)) (q (w 0x1c8400389648157 0x1fd409980470156 0x11a012c025000e 0x29ec3dc40ab8892) (w 0x2ac01240d58912 0x118c00381cc8157 0x9602380250156 0x252055c9650a25)))) (q (q (q (w 0x11e012804708a2 0x9602380250589 0x25fa023c0070fe1 0xcbc07981338906) (w 0x3ce3ad876311e6 0x74608c848f0192 0xfc05f8b6300f1 0xcbc43d871911c6)) (q (w 0xfe1cd84350042 0x2d0403583f300c9 0x191c5af86ad0cb6 0x2a1402281070cae) (w 0x7f43b08045928a 0x7563e880659002 0x74621a861b03a1 0x10d428781d5081e))) (q (q (w 0x10540f641d5881e 0x1d6a103c719177e 0x3243b68223836a 0x89e4ee861b0922) (w 0x14b4298837b012d 0x279c01b404b8096 0x29fc418820b00e2 0xfa01bc94505f2)) (q (w 0x235a01fc3fd04aa 0x8e409085a90376 0xdec338834901b6 0x14c4083807f0afa) (w 0x62403887090a5a 0x12c4a282f9150a 0x201412a850f0ec2 0x2b4c27584ed0782))))) (q (q (q (q (w 0x2a243a185d909d6 0x89c3e8872300ca 0x10d4012850f03aa 0xab427681d080cb) (w 0x19407e87611076 0x194293822100cb 0x25e0388b8080cb 0x55428281710e5d)) (q (w 0x9403280070bb2 0x1c4a06dc065089a 0x1c7439281fd008a 0x36c003850f089a) (w 0xab2022c065004a 0xab206dc4ed1076 0x2a244758141040e 0x176407e875b0196))) (q (q (w 0x11406d8119099e 0x25a022c065004a 0xcc09b81e70e02 0x2fc0a282670a1a) (w 0x1c840ae85f9153e 0x61434c82cd1816 0x13b42078505044a 0x1fdc01285d902aa)) (q (w 0x2a242fb8255000e 0x892019c04500ca 0xcc3f980310386 0x19400380450f9e) (w 0x11609381168067 0x23f415b817d0689 0x5dc00c81e50846 0x684275843911ea)))) (q (q (q (w 0x1c8a032c86f033e 0x1a2204bc451026a 0x240417b84cd138a 0x71c0e58189045e) (w 0x22040f7815d15ea 0x32c21c86ff108a 0x11442ef8299012e 0x25e12580250066)) (q (w 0x36e04b84630065 0x18ec47a821f0f19 0x48408482248243 0x1c1c085d909d6) (w 0x55401284390892 0x1fdc022875e8213 0x1bfc61181fd000e 0x1c8406581090fe6))) (q (q (w 0xcc224838101b6 0x1bba019c097000e 0xada022c02107fa 0x97c0ba81b7050a) (w 0x15b42ac80e905ea 0xa3417280e50de2 0xd43078280812f 0x36e275817b0a0e)) (q (w 0xadc0f28595009d 0x3a417a825f02ea 0x394378856d0ab2 0x13e14685d905ca) (w 0x1764275836f00c9 0xfbc04e40658872 0x2c242d385a90096 0xdbc2be8aeb0abe))))))) (q (q (q (q (q (q (w 0x10e42ec85df10a2 0x12e032808105ca 0xd41e18ab30501 0x103c0bd85070a12) (w 0x95c29e409d89d6 0x36c569803511f2 0x36e275840f02f6 0x157c2ad82dd15d5)) (q (w 0xcbc43d84fd06a6 0x120c249830f03da 0x5740ba81b702aa 0x25c5b781190bbe) (w 0xa340e980db02aa 0x42601284510066 0x4861fe832f07e1 0x794093c25f04f1))) (q (q (w 0x1c0c127824d07da 0x4860e0822f0242 0x67c15b83ed01d1 0x42413e81210342) (w 0x6fc2fa85d915f2 0x36c0aa809716de 0x1144019828d03a6 0xcbc0374109804a)) (q (w 0x3e4443873d166e 0x120c060883113ce 0xcd4079812905f2 0x186c5b7810909ca) (w 0x36c08c84350a1e 0x74c04b828d08a2 0x1be0aa80250066 0x1694329835910f5)))) (q (q (q (w 0x122c18f89cd01f2 0x33c05e812f13ee 0x2f6197886d09fa 0x30624e848b01f1) (w 0x2ac40b78c4700d5 0x305c1ac83d50aca 0x2941f9802310f6 0x2f4060806b865e)) (q (w 0x2963e888010e86 0x4540aa809700de 0x11440e980db0232 0x1be0128033051a) (w 0x11e407480dd056d 0xa3429585310342 0x5741288830812f 0x139419a8a7901e6))) (q (q (w 0xff443d8353012e 0xa3421a85d90c36 0xc3c01280330232 0xa3422880db16de) (w 0x5540128033009e 0x464037804f014a 0xa3422881d301b6 0xcc0128155022a)) (q (w 0x25e462859080df 0x16b42d38c170472 0x177c2478aeb0abe 0x2f6037837c814b) (w 0x62060c0170e49 0x33e203840b071e 0x13ec1a8815d01d9 0x33c1c98329072e))))) (q (q (q (q (w 0x20402585cd09ca 0x2f403283710872 0xcc1728155004a 0x12c04d86f68097) (w 0x1942fa8af90182 0x1bc05e8155004a 0x19624987108097 0x12c24988c90e21)) (q (w 0x28403781c900de 0x1be248804b8066 0x774269830d062d 0xf0c2bd801903b2) (w 0x5ec283829715a6 0xcc01284eb081e 0x177c02586010c8a 0x1c8c01382a08103))) (q (q (w 0xa3427e82d11742 0x15840f1832f1022 0x1f4404088010b96 0x22c037804b0066) (w 0xa6c052404b80de 0x1fdc43d84830926 0x142c0da406f87fa 0x1bc3f982290e42)) (q (w 0x11ec11287f70f9e 0x13c249874080df 0x89403781cd0872 0x143c0aa861b08f6) (w 0x12440258033004a 0x249a023c04b008e 0x284025c4cf0bb2 0x5540128033008e)))) (q (q (q (w 0xa2c17783cc809f 0x94c2e485cf0312 0xd34017827f001e 0xf0c2bd81fb0406) (w 0x5ec2838509006a 0xbe01284eb081e 0x5ba037c5cb0e49 0xb4403580270f4e)) (q (w 0xcbc0f188111316 0x2e4039406b8e4a 0x78c40882d10586 0x112408c806b002e) (w 0x11242268089089a 0x1124025804f005e 0xcc0128155099e 0xaf40c6402f808e))) (q (q (w 0x732027c04710f2 0x1ae00380330452 0x9c0b782a10e41 0x204416884df111e) (w 0x2aa039c1e30b96 0xcc03987cf08c6 0x13c112806b0fe6 0xbe0238007005e)) (q (w 0x9428780370eb9 0x24c2019c02f0fce 0x26ec56e8b2b0afa 0x12dc24a8076808f) (w 0x23cc18f82f308ea 0x6f4332404f8632 0x1ae01380d706ca 0x3e41fa84af09b9)))))) (q (q (q (q (q (w 0x1202039c487092e 0x301c11e82c70ac2 0xe8c11c867b07ba 0x206166831f0952) (w 0x1ae0b580a700d5 0x22e166808d0631 0x68402380f90261 0x11d406e80e9056e)) (q (w 0x20c44798807057a 0x36c3f1875d051a 0xa343f385d90c02 0x9422887cd0066) (w 0xb441324047805e 0x20c40948a0d092a 0x11c0e9875d011b 0xcc3f384510f9a))) (q (q (w 0xbc04a802f0fc2 0xbc04c802f058a 0xc62017c02f058a 0x30b2019c31d07b6) (w 0x11e36f86b302b2 0x11a04ac0c90eb5 0x16b42c08483091e 0xff44828b71032a)) (q (w 0x30440644047848e 0x1d94023875a8133 0xe541d040478c02 0x3044023409b8802) (w 0x26c438940478132 0x57c0b1868908a2 0x292c5c9818705e2 0x26460882550eca)))) (q (q (q (w 0x30b40ab40a1805e 0x32c37f89ed1362 0xbc0508046814b 0x11e01780990c3a) (w 0x11c40181930345 0x3242564047805e 0x26601780471822 0xbbc1a98b010c61)) (q (w 0x2862ed8b93031e 0x25145cc88490a65 0x202c0c982471816 0x69c02380991006) (w 0x2092023c02f0bbe 0x257c397409995e6 0xe4435e8c0a8157 0x28431d844d0156))) (q (q (w 0x2860178047099e 0xbc1238099008d 0x264499881c8133 0x1a7a04cc0a1005e) (w 0xbbc2d48ab50abe 0x91c58f89a70afa 0x21e411240a18c76 0x235437d8c0b057a)) (q (w 0x61c01d802302be 0x9540c98a4b1732 0x26430687f7048e 0xee0178047000e) (w 0xf142be8b710ec1 0x11e1238ab505de 0x1b7455c8bd50b51 0xf1432880998afa))))) (q (q (q (q (w 0xbbc17e82f302be 0x91c55a88bb04e2 0x16a416f889c8173 0x2f62be85950c52) (w 0x1bea060c8f30ec1 0xd641c540cf82b2 0x2f3202cc3f300b2 0xb2415f82350136)) (q (w 0xfc02383fd16e2 0xec2ec850f0c36 0xbc60880c9048e 0x304406484510eb6) (w 0x41c095403f805e 0x2e40c584a1057e 0x304412a894505f2 0x1f440a08761048e))) (q (q (w 0x2a24608803b08a2 0x91c48b803f005e 0x324060403f805e 0x12fc3ad40479822) (w 0x1ccc3b180bd008e 0xec0aa80c90eda 0x5b42538a89048e 0x185a023c02f1822)) (q (w 0x17d42b882f9156e 0x11c40588010ec2 0x5b426984d50032 0x2c12023c02f1822) (w 0xfc023847d05f2 0xdec15b403f805e 0x17ec00c81250842 0x1ca406440478032)))) (q (q (q (w 0x1c4a04dc03f01fa 0xfc0178c11014a 0xfe01f81c90136 0xbe40c584a30351) (w 0xca04dc10d128a 0x24e4329873b1786 0x45c07a80fb00ba 0x176226803e8067)) (q (w 0x91c55a8b070b51 0x1ddc412857d05de 0xbc01f80a58c76 0x91c39d869a807f) (w 0x1cbc2ce88230173 0x17602e802f007e 0x17405ec933005d 0x17401f876c80bb))) (q (q (w 0x1c122803f817a 0x2f62b8885280bb 0x194c11b89e505d5 0x6cc01e80bf16d2) (w 0x7f44ad89411152 0x87c05e87f302ca 0x91c00387f70142 0x1c08a875f0c76)) (q (w 0x21aa01ec5d9005e 0x3543da80cf00b2 0x122417e82f31786 0x1fdc2fc835d162e) (w 0xf411282cd048e 0xbc003805d0076 0xfc003875f007e 0x32c05c875e8077))))))))) (q (q (q (q (q (q (q (q (w 0x1c3fb803b0e42 0x88a01dc03f005e 0xbc6088a9b0c36 0x1d84228803b03a6) (w 0x53201ec02f1536 0x59c17781bd0132 0x16a201fc247063a 0x53402cc57d1106)) (q (w 0x22b418e82bd05de 0x1762fa802f048e 0x1c9410c88650e4d 0x157c2b885a90f66) (w 0xaf460885df15d6 0x22b4123831d053e 0x1cac53d84048133 0x7bc0fa86bb00c6))) (q (q (w 0x1d8434d8a29085e 0x18e45682470e46 0xec403184930131 0x10d401d805d06f2) (w 0x1760178c11007a 0xfd40fa84830dbd 0x268a04cc5ab0b52 0x2642c0876d0906)) (q (w 0x1ecc18f84ed091e 0x174405872f103a 0x10d401d82471822 0xf1202ec03d005e) (w 0xaf4177805980b2 0x91c02e88ad063a 0x25a04cc5f5005e 0x2bac2af85a90432)))) (q (q (q (w 0xc7460883f50906 0x91c45682bd1382 0x2641bc83b10bbe 0x174287802f0c36) (w 0x17d402c40978bea 0xc7417788ad057a 0xec40314059848e 0xbc02c880506f2)) (q (w 0x2ac04b805d007a 0x35201ec491007a 0x22b416882c30c0e 0x92202cc2470252) (w 0x113401ec02f007a 0x164c1bb850080bb 0x31443a4063899e 0x2662128034812f))) (q (q (w 0x1743898a9b005d 0x20740ed87da8143 0x91c60880590173 0x28401e822d005e) (w 0x13ba050c03d0892 0x171431d882505de 0x2f63938711093e 0x127c3a381db0e79)) (q (w 0x2f405282470172 0x2ae404381b2814b 0x9ec2be815d0166 0x173c208814d04f2) (w 0x3c2043c2470b8e 0x26bc29a40b38b82 0x21c13c862b02ba 0xd3c12385db0b9e))))) (q (q (q (q (w 0xdec26780878bb6 0x18c00a80468173 0x2cc00480b9099e 0xf417c8ab5057a) (w 0xec05084eb005e 0x1bc03386f70e26 0xec30d871d151a 0x2bdc096803d09b2)) (q (w 0x262ef802f00ba 0xa042e0837b010d 0x1cac0ae84cf084a 0xa2455a4015848e) (w 0x247c00a8047857a 0x91c050803d0076 0xc5459f4015805e 0x18e14085c106f6))) (q (q (w 0xb8455a859517a5 0x540ae8063057a 0x91c53f875b0e56 0xf4267803b02aa) (w 0xbc02e8af70142 0xf422480090bbe 0x1c4424f872e8013 0x1d3200ac1550096)) (q (w 0x12f455a4063812e 0xadc07b8289003a 0xa0413c801104c2 0x247c395815d008e) (w 0x18c24f8749048e 0x2400a81550096 0x2bdc01d803d0142 0x462ef802f00ba)))) (q (q (q (w 0x443ed849f0e79 0x28400481550096 0x2601e8449007a 0x51c12388d11385) (w 0x17400480a50023 0x56017803b007a 0xee0318c1100b1 0xec3ed87d700b1)) (q (w 0xbb400a804b0022 0xf402e800902aa 0x2601e8449005e 0x16ea008c0070285) (w 0xba00ac25d082e 0xe2a004c0090022 0x4603483f30fd2 0x2dc41a80551271))) (q (q (w 0x2a6418e80331786 0x992019c31f0592 0x22fc017403b892a 0xeec5c640098012) (w 0xff44b48b9d179a 0x42c0118b691272 0x91c08881871732 0x8c2018468805f)) (q (w 0x61c5cc802f0216 0x5ca017c2470222 0x281c10c821103be 0x1ebc168867b0c82) (w 0x91c18e831f0952 0x123c40386b0807b 0x8ec52340478906 0x12c118803a8097)))))) (q (q (q (q (q (w 0x2201dca7f141a 0xb2c01b404b888e 0x4040cc811e80ab 0x1d9401083fd11e6) (w 0x1542fa86010e26 0x176c004842b0c02 0x954525830a80b3 0x7244ee805880bb)) (q (w 0xafc41d8a4c80b3 0x18e1008a4b0592 0x9543ea87d70e3a 0x2c8a02cc04b00b2) (w 0x4c40eb8add0a2a 0x157c08985a70686 0xc7415e823915d6 0x11d40cc831913ce))) (q (q (w 0x180421585df11e6 0x19e1fe80090bea 0x2932037c5db0e4e 0xbdc31b857d17c6) (w 0x1a32043c2ef05e2 0x279c32982390db2 0x21c07b8319063a 0x19c51c805700be)) (q (w 0x2420e85db07fa 0xd4c31640978bea 0x16404b806e8143 0x12c4ee85df0c8a) (w 0x222037c04b0112 0x1bc25384dd07fa 0x1be02581c90096 0x27742ed805900cd)))) (q (q (q (w 0x10ea02cc04b0e4e 0x1c4a033ca450652 0x16439780a5811a 0x194a02cc04b13ba) (w 0x189c18988dd000a 0xbbc319857d16e2 0x129c12a811f0252 0x19c399400591e6)) (q (w 0x1db424a849912fe 0x1b2033c475086a 0x1a8452f835709ce 0x2f8c1de88dd12fe) (w 0xbbc319857d0b4e 0x2ce25384750c36 0x28bc16183950949 0x1b04365868904d6))) (q (q (w 0x279c37986530472 0x186c07b8319063a 0x23cc23a80090856 0x2e607e805f00ae) (w 0x15841e986a100d9 0x24b42d3897f11ba 0x20742f3857d092a 0xbbc05986310c66)) (q (w 0x3f400280970172 0x129c51c805700be 0x186c1fe88f308ea 0x10742ed84350856) (w 0x1644ee806f0012 0x12c0e4804b0112 0x166221800880af 0x15e004844300ad))))) (q (q (q (q (w 0x20ec38d82bf00b9 0x199c05086e280bb 0x17e004842b022e 0x15e004844100ad) (w 0x1c7439480550e25 0x24300842b0e46 0x404043811e80ab 0x17d42ed802107fa)) (q (w 0x27740048443108e 0x111c02a80090886 0x15446d80090886 0x15600484470886) (w 0x1c74037c7290149 0x1cbc052c723010f 0x8408080048167 0x1636185df0c8a))) (q (q (w 0xe9c38085e71309 0x302c17780c70746 0x1f6c34c8923059a 0x2422180b3000a) (w 0x15402586c300ae 0x110c02580b311b6 0x2422080550012 0x1ba402084c0800b)) (q (w 0x169c1d085911646 0x10bc11c8aeb0abe 0x20c453f8807057a 0x1c8c1fe85df0e26) (w 0x143c30d84470e3a 0x15600480570886 0x2422184470149 0x15602a80050b8a)))) (q (q (q (w 0x1422189dd012d 0x236c42380550012 0x15e004844300aa 0x186c47980fd00cd) (w 0x236c4ee88470012 0x2402a80050886 0x15e44bf400580ae 0x24220800480ab)) (q (w 0x277404d8712800b 0x24221804b0042 0x176c1fe851f000a 0x2240028009083a) (w 0x72400484430096 0x20d443a40578096 0x13a2033c24700d2 0x15c2e285f507fa))) (q (q (w 0x18f402f4097800a 0x1403488750202 0x25e02b8599012e 0x1ecc39e84ed007d) (w 0x111c57b871d0a06 0x25c3eb87db0bea 0x1400484350bbe 0xfe004844300ae)) (q (w 0x12c394803b0e25 0x1a8a04bc005007e 0x409f80d90cd6 0x21d402f80a70142) (w 0x1a4004842b0932 0x1421a87b309da 0x1601f8057012e 0x1401fc04b0111))))))) (q (q (q (q (q (q (w 0x722002c0090886 0x2422080050096 0x129c47988da800b 0x1c8a025c005099e) (w 0x129c267844711e6 0xfc0258009000a 0x3243f7400580b2 0x1d643ae403f8972)) (q (w 0x14479803f0ede 0x258c3f7403f8b32 0x1f343eb80948097 0x29c555403f807e) (w 0x1e443ae40579272 0x12845f440598e7e 0x2134054804480bf 0xbec2f882bf04b6))) (q (q (w 0x1e02044c8ed0082 0x9d435586b709e6 0x29c34086830b76 0x15fc022819b015a) (w 0x2d0412a85f11792 0x2561fe8232808b 0xbec0d4807118b1 0x26e60980979242)) (q (w 0x8e43448263022d 0x32c33e831d0942 0xc644a886248143 0xae434440a58cfa) (w 0xc445b8823901ee 0xb245888827103e 0x954139867d057a 0x1daa053c0cb0016)))) (q (q (q (w 0x123c05388210142 0x120c05389cf0906 0x114c38940a1891e 0x29c02382d4814f) (w 0x2a62298728808f 0x2a402382f9014d 0x29e050876b008f 0xafc41082390705)) (q (w 0x120c053831d0632 0x273c0508047091e 0x104a023c0a1008e 0x123c2418ae50d62) (w 0x11e023859905f6 0x210c15e8b1112c1 0x1ac416a40a184aa 0x1daa053c48f0906))) (q (q (w 0x208405383f514a2 0x1c72050c0a1139e 0x1cb2053c44f08a6 0x28405387d908a2) (w 0x1d5c05240a1808e 0x32c052c48f0906 0x2b660980a985f6 0x1daa052c2fb0149)) (q (w 0x10445b40b383fe 0x2cc2c28b150cae 0x208405280bf01a6 0x2b405382fb04aa) (w 0x1892020c0470142 0x1d92023c4b50b16 0x1f0c39640a18602 0x1043f58447014b))))) (q (q (q (q (w 0x12943628412814f 0x113c47987cc815b 0x5543f78295094e 0x2b425586488167) (w 0x2b41de85a6815b 0x18043e683fd0fce 0x2cc4cb85f3025a 0x113c02080a70016)) (q (w 0x1060538445014e 0xde4047857705d1 0x215c14a8b110c72 0x23e0aa85d70016) (w 0x1d2422980a90e21 0x2a6047804b0926 0x2a404780590095 0x29c2228041014e))) (q (q (w 0x16620785068083 0x10441583330ed5 0xbcc03b878a811f 0x29e4798923096e) (w 0xcc2054c3eb0bc9 0xaa4248812d01fa 0x2b6020808f088a 0x23c056844507cd)) (q (w 0x3f4229872e815b 0x1db4020808f015a 0x1d72020c041015a 0x18bc1bc408f8662) (w 0x5542fa82950c72 0x2ce4c68802815b 0x112c02084530391 0x202422680a50173)))) (q (q (q (w 0x1fba020c0410172 0xd5c26340a5876e 0x84c5a0821a8173 0x3dc20f40bd860e) (w 0x3060aa81e4817f 0xa52062c15507d9 0x33433640cf82aa 0x24e205dc2550176)) (q (w 0x209a066c10d020e 0xaaa06ac5570d7e 0x17d441287770456 0xef41dc84f681af) (w 0x13ac02c40d98262 0x36e02080a280b3 0x3b63a78bb50e79 0x149c07684d70991))) (q (q (w 0x3c606d8041056a 0x104048849901d9 0x10406f8a370123 0x37c048882e81bf) (w 0x1045da839e8123 0x37c22f802c81bf 0x1f7206fc04101b6 0xe7c07680df13a2)) (q (w 0xe7c29080910082 0x33a048c04101e2 0x308406d8091146a 0x149c06d8041056a) (w 0x126411240918082 0x1d02048c0910082 0x246020809110aa 0x24604880410a4d)))))) (q (q (q (q (q (w 0x37e06d80410569 0x244082847b0859 0x127c21640ed81be 0x37c0768091020a) (w 0x1edc22d873e81db 0x1043a0809101b6 0x246020852701da 0x56a076c39f0e41)) (q (w 0x299406d40f188ae 0x10406180ed0122 0x41423287108187 0x24406d80410e82) (w 0x129c26e40918186 0xad2079c0cf0187 0x36c02080f5820a 0x30c067876e81f7))) (q (q (w 0x216c1fe8bb5021e 0x149c06d82b508f6 0x1cba061c04101f6 0x36c07d80c308be) (w 0x33e23d885a8187 0x10415a847b09fd 0x3c2061c0c301b6 0x10406180ff01f6)) (q (w 0x29c3af40c381b6 0x1fdc3e78495090a 0x116c08280410186 0x29e02083a501b6) (w 0x1f1a078c11109a1 0x24409680c30856 0x29e05380db08be 0x29e053845701b5)))) (q (q (q (w 0x30c0538105015d 0x4b404740af8082 0x124406180a70122 0x30c05780410a4e) (w 0x23e232871e8083 0x10406f80fb14c9 0x136c073404181b6 0x95438680bc8123)) (q (w 0xbc44138a4c814f 0xc640f4820d05f6 0x2be41d831f11c2 0x304c47889d3035d) (w 0x293205ec2fb11da 0xafc05e88270252 0x2be41d80af0592 0x23b4053807100bd))) (q (q (w 0x1cc41fe82fb0112 0x17e05787290e46 0x226386820f16e1 0x9541c089dd00c5) (w 0x29340f9869c815f 0x9544708273004e 0x30e0f583e0817b 0x190c40585e70c29)) (q (w 0x2f415e8bb7152e 0x20142bf83f71792 0x9542ef80af101a 0x15a057c04100be) (w 0xbec4d98ae51082 0x4c5e486890cee 0x15fc0448be30b4e 0x1c8c39883fd0042))))) (q (q (q (q (w 0x95402f80af0e52 0x1aac1dc878080bf 0x104c2588757096a 0x1c4a044c3fd11e6) (w 0x2f639480af81c6 0x17a06dc03f0081 0x1ca4044406780ce 0x25403387230e62)) (q (w 0x19c02f87230e62 0x1e0414786ac80bf 0x22636b881c80cf 0x177c02f800508dd) (w 0x1b202fc0410702 0x52c3b7406d86aa 0x209a04ac83b01fa 0x37e2ab8553152e))) (q (q (w 0x25204bc0f7012d 0x17bc05c409581be 0x15fc17d8a970e6a 0x1ff410288788173) (w 0x22a07dc041000a 0x1d7c02080050fee 0x17c07d8041000a 0x20ba045cae3012a)) (q (w 0x4a40294095803e 0x22dc17d84a100e2 0x1cc4394805384aa 0x1040458721000a) (w 0x34c62440fb95c6 0x131438f80570f22 0x17bc33b86cf0172 0x1a3453084410b62)))) (q (q (q (w 0x4c54b86270d12 0x136412a8a4b05f6 0x15fc02f8bc90e52 0x10439080050e62) (w 0x1c7a009c0fb0116 0x11042f786b104d2 0x9545258a970d1a 0x1bac2bf8bc90e52)) (q (w 0x297c02080050e62 0x1c8402f801309ce 0x1c4a009c0fb0116 0x2e545f6892f060a) (w 0x1ca40098bd90bd2 0x1c8400287310afe 0x4e07d808b0082 0xabc16680b10e25))) (q (q (w 0x4c02080fb000e 0x22c38940138116 0x1cc400982471196 0x1c840458041000a) (w 0xaba009cae30116 0xfc3ef4057800e 0x1fd202fc0410fc2 0x1ff2045c81f000a)) (q (w 0x13e2058c82f000a 0x25a05cc5510aaa 0x143b740d38c12 0x1440640fb8ebe) (w 0x9545dc40ff8fe2 0x1fdc00288268213 0x28ac46086b0821b 0x1cc208bc497090e)))))))) (q (q (q (q (q (q (w 0x2ab208cc005017a 0x123208fc2c90f52 0x2b742d785b11596 0x2384085813d02d2) (w 0xd6c12a81110e76 0x53c491412185ae 0x302c34c802711aa 0x2072013c2550222)) (q (w 0x82448040b38166 0x1ffc27887dc824b 0xbec0d788ec8257 0x49209ac67d0263) (w 0x4d406380b705f6 0x31e07e80fa816f 0x143f941358082 0x2dc09a4137902e))) (q (q (w 0x2c2c50c80fa816f 0x2de02080b70472 0x155c2a98a970219 0x275a05bc041016e) (w 0x23b41738189094e 0x41405b413585f6 0x32c22187e4816f 0xb24121831e827b)) (q (w 0x58c04b40b7816e 0x1f54045813d1102 0x25e02084351032 0x1f74069c25501a5) (w 0x2dc02080050fae 0x14e405c413d8026 0x25c1b8813501a6 0x31c09e8013016e)))) (q (q (q (w 0x2da04bc041086a 0x25c57187f701a6 0x1fdc01980fa8173 0x2e45718041048e) (w 0x422019c097016e 0xbec08f8319057e 0x32c09540979826 0x20ec04b810d00ba)) (q (w 0x4c0208005086a 0x11ec3e6405d8066 0x95403140978f9e 0x2de1af87f680c7) (w 0xb2031c04100c6 0x17403140b98012 0x16bc10b40338066 0x304c54b81810c4a))) (q (q (w 0x11ac3e7405d85f6 0xcc60c81f080c7 0x1f3c00287dc81a7 0x1d3c00287408213) (w 0x248c41d813a8257 0xb3434c831f03d2 0x34c020810d0066 0x4ee00487ee81a7)) (q (w 0xcc0698c190101 0x34e20d8a908103 0x1d7a09ec49515dd 0x4c326875b0892) (w 0x4ea09fc1050066 0x4c09f810908aa 0x32e06581050082 0x32c07f864d0ec1))))) (q (q (q (q (w 0x41404080330082 0xcc49980331816 0x10e41b881348067 0x32e08f805c8103) (w 0x1c8409ac01303f1 0x2c0c349413f8066 0xdc418489190312 0x12e4009871d0872)) (q (w 0x1cc4389813f0e46 0xcc0208721000a 0x50462787268283 0x1cc409f87230972) (w 0x1c4c0208721000a 0x1154289413f8066 0x10d4009871d0e46 0x4e0198041027e))) (q (q (w 0x126438d80f111c1 0x10400382cd0066 0x4fc02b813f0026 0x1c8a009c0410066) (w 0x46a078c033026a 0x3c43908513003e 0x46402080130066 0xcc39080330082)) (q (w 0x15c300811a81e3 0xcc009804101e2 0x14b42be8bc88027 0x23b403881890092) (w 0x2ec5504033823e 0x95400981150f22 0x2ca05dc2fb00e2 0x10404580a1078e)))) (q (q (q (w 0x3c62f4894a8143 0x3c43fe803110d1 0x3c63f980130a4e 0x1ffc08cc4590011) (w 0x149c02080f10237 0x113400940f18026 0x14a078c0f1026b 0x3c409fc0ff100a)) (q (w 0x24fc1e340f18082 0x14e3fb80528283 0x46a0a1c4590025 0x14e009804100a6) (w 0x1460982fb0065 0x13ac2ee840f0082 0xce050805301e2 0x1c40248107039d))) (q (q (w 0x1dbc17c89450942 0x10400285dd021a 0xcc045840f09d6 0x3c4276804100a6) (w 0x1d6a019c041027e 0x1be43b687630f0e 0xcc0a185208093 0x10cc1e3822480a7)) (q (w 0x14c00487ef05f6 0xcc21a8041000e 0x60a029c0330c6a 0x1ac00981150932) (w 0x45434c84991816 0x1b0c3b680530026 0x10ac287801f021e 0xdc07d406b8082)))))) (q (q (q (w 0x143c035810d0143 0xd1c139406b8082 0x3c6009811504e2 0x85431284471671) (w 0x304c07882bf0262 0x135c08f88b700e2 0x10ac28780530026 0x1ac17d861b04aa)) (q (w 0x95408880f080d7 0x2437680a481e3 0x1ffa08dc6010082 0x2408d81318282) (w 0x104035850f00a6 0x8417f81248237 0xbec02984b10216 0x123c05388868217))) (q (q (w 0x17c1fe8ae5008a 0x22dc03889b30216 0x2dc01682fb023e 0x2408d8225012e) (w 0x143c02984d904aa 0x1632022c04100d6 0x17e14880410012 0x212c0ae8949001d)) (q (w 0x22dc06881890fbe 0x2dc016803705f6 0x20c21c805f044a 0x14c0098115008a) (w 0x95403580090a1e 0xf8082 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,144296839413377551044219899661060258643992),(2,17114521721),(3,8120885333),(4,17114497145),(5,2040039),(6,262473514794783262530454724612),(7,127007954739240),(8,43435608580121),(9,1245237),(10,67076786659347),(11,15301640217),(12,14631420108),(13,1139514068072964164),(15,139102516093015),(16,53331213328389),(18,1148544363044741160),(19,4612163456618576912428),(20,4630945797),(23,37782843036624881906425880),(24,1139536065151549513),(25,459419944321720360),(26,70126147164364328548991125),(29,4612163453319102406687),(30,37782843009597784235253785),(31,7933054824775393484853),(32,983093),(35,572013784035090494),(36,1135032463845883934),(37,1144030864054665313),(38,1139547609217867828),(39,4612163453319102562335),(40,222652782395396),(41,56081535901736),(42,3995946684849318495879811591381022),(43,684615321202122776),(44,1062976521021718568),(46,38387453520378737849647148),(49,9335016381576574042184),(50,702645111263764504),(51,252565762871169663307878670354),(53,127007887630376),(54,802215371812528599043928588361),(55,684615869347209240),(56,4161183751),(57,58280626544669),(58,84121834545192),(59,3911115110478942519345),(60,3173222820734786846741),(61,84121834528808),(62,117108256604190),(63,84122371432488),(64,8523364146483139354664),(66,572015431691509785),(67,900803496747212824),(68,1035945570361876582),(69,1035897191648772182),(70,563008234047741983),(71,1121520016501145624),(72,2150183035314890539881502933065798),(73,117656133484597),(74,9371905325442637176919),(76,4706086068665628226504392199807028),(77,571986292485799940),(78,623991603715478062227486310440),(79,9372081014205542219836),(80,38085627907364298080821288),(81,16644751480),(82,1144052858045317217),(84,9445854497301805334568),(85,16912679036),(86,1148557009912373463),(87,684616969463013400),(88,1134976383652405334),(89,126452159529056),(90,2515281262856001883397996347965444),(91,117656066662507),(92,1139528367697019001),(93,69824760160285),(94,83571407331352),(95,3911038531689936789510),(96,12483674284),(97,7382474797),(98,139100905914420),(99,69277353426969),(100,477434892519907359),(101,38387453520378737849704494),(102,26642472964),(103,558512330330669080),(105,8707894644217054789672),(106,17046528103),(107,1153061709319774423),(108,307041170003677800984585289756),(109,968390481539768373),(110,846777895284269108),(111,2080875),(112,959348643239198744),(113,69826102698015),(114,86321931657268),(115,17614299425299583302709274226899624006),(116,6936804518167793008680),(117,117108257234996),(118,117655797940248),(119,2576128493781839092150446879735814),(120,391859351096565788),(121,1148557009911291984),(122,16711860249),(124,477431043759636509),(125,69277353426974),(127,1008875593884500054),(129,2576128488947131951382708841807890),(132,900789202827526216),(134,69277353599062),(137,59380540760137),(139,14942434715138039291933),(140,140202833289337),(142,262474118076943804446558969862),(143,8523259949),(144,309517050155985988885391187992),(145,1121519466812538966),(147,846779546632224820),(148,47),(149,702630819223224348),(152,1144031961485590581),(153,2555846082668395368420697010962462),(154,15101255733),(155,1026889992394014806),(156,1139548160517185588),(157,116556689252436),(158,1837537374558232654),(164,307042378892599423866780647502),(168,136901613223976),(169,26642931716),(172,1787975784867209222),(183,10773132750418941878276),(188,90718635196456),(189,125905154768936),(191,15053115179580162408479),(195,6912548900),(205,10847144907794660253702),(206,96218475716648),(207,127005338427432),(210,70126183868674899044253736),(212,34088887427113),(213,69825901084710),(214,9335178504564747304996),(220,16912449623),(223,8597011484801921089576),(224,6789194543930004275240),(226,1049465172316979241),(227,8560118003803140194344),(228,15033630816),(229,8560118009300698333224),(233,138548733771828),(235,307041168527758110209454997532),(239,68726859538473),(240,1013427574170894420),(251,9445872477611964604468),(263,6912614447),(270,8523849788),(274,16913186940),(276,8449572640197643239464),(287,68724845813801),(288,4026900497),(310,122105418945713875579994118),(318,828752501658509364),(319,846774597487591476),(320,846777896022474804),(323,37480611550192178326708252),(326,101715093651496),(328,8523849781),(329,38387453439304047609970692),(331,8560320698773867495464),(337,38387859362267956112588825),(338,31133049948873631759269904),(339,611612505554079163135789662260),(340,138552693456993),(344,1135034113918435425),(345,1040448072625094753),(346,16711860310),(347,9798992004),(354,14363033684),(369,16711950423),(370,139100905775156),(374,10200883224),(383,8523595823),(397,7382482989),(400,53332153065545),(402,16643981353),(403,631424380373024951037078454324),(405,1130506872912248884),(409,8389042207),(415,69825364361264),(417,477434892855656477),(421,4095636594410694066220),(422,954875284611965060),(432,56631359103055),(436,136903559790678),(442,139096341798942),(463,117658012811350),(464,38085258954455229361668140),(469,1153060609606262836),(470,963840146359984214),(471,6913040431),(473,8523849757),(479,454910295165779973),(494,1842030525603495980),(495,117656267792470),(498,4685968447312394502206),(500,8523849822),(501,136904835899432),(507,69825900986415),(511,53332622778385),(519,128108608659496),(525,128108474212392),(531,1022418281489924148),(535,5369208877),(539,8523669591),(541,968391031027638324),(568,6577414194),(571,20605184120177692824705648726523625478),(573,8322211925),(605,6789108968389184987272),(607,1071983720276877513),(639,14227791956),(641,1139527816062410804),(648,8389115963),(653,17046683732),(656,15033172055),(657,1153060607123234868),(659,15034138720),(660,2150190463257431507549504087113772),(672,5369077797),(684,9334881253798960111668),(692,1144030862041358423),(693,563005485335814217),(701,138554371571884),(710,1144031967324389497),(711,7859159753297231028276),(712,13503584176538181550126),(715,959370087072161844),(735,117656267702313),(737,9298280519967949103128),(738,138546787024920),(741,6788964824609578360884),(746,1819524075560091677),(761,116556286443604),(767,1144050659022061655),(769,1842018978516606982),(770,69827176153135),(773,38387453533867544619982852),(776,572025879535648874),(794,15435874391),(800,1842040974185308206),(805,216055242866692),(808,1751958533056086060),(809,222652312633348),(810,17046683735),(816,1144038014705451032),(820,116558702551137),(830,3959857172),(831,3252519),(836,1783483730447679532),(848,3318085),(852,3285319),(855,8523710511),(856,1824016129241759820),(857,1783483732595425356),(859,224307217989731),(863,8523825255),(865,16912310325),(866,3318109),(871,3318111),(886,69827377766487),(890,69825901010985),(901,123709352558616),(908,609133602643950569161650413588),(909,4026966036),(922,69825901150270),(924,138555176222816),(930,123709353025560),(937,136903626850329),(948,6375989296),(954,8523317279),(956,37936372719621),(960,98531217821736868141146180),(964,262472306053458114634320543774),(967,314474552932176656450661597230),(982,1139528367697264668),(985,8412152194057900466201),(987,6510272597),(989,136899398893592),(990,9371972920119111884869),(993,16643981337),(994,64380760554111020678324294),(996,8523595835),(997,262470492258846274375459053572),(1048,491551),(1051,136903425425432),(1052,69827377741886),(1054,69825297276990),(1059,13422362649),(1062,69827176489022),(1069,65976335400984),(1071,65977140707352),(1072,69826102698013),(1076,84119082680392),(1082,40134926082068),(1083,8523825246),(1084,140204712927420),(1087,126454038577239),(1091,32039854985043497118449708),(1092,6913015855),(1094,14362001456),(1097,1148557009912398008),(1098,30528992912474685042966564),(1106,38387490413869084560539692),(1110,491561),(1111,507945),(1112,1040425),(1113,16710795288),(1114,9187433413538822389784),(1115,8523235366),(1116,10201038872),(1119,14227767337),(1123,8523595814),(1125,8523218975),(1127,10201260056),(1133,15033171993),(1134,222108462866476),(1135,14362542104),(1137,53331213451272),(1142,8523259942),(1143,14227767321),(1144,1040432),(1145,6510329929),(1148,9335097462319832735908),(1156,1139547059529613432),(1168,69822545518633),(1172,436889300727308313),(1182,1026930674592751688),(1188,1450046),(1194,15053115172981817532478),(1199,16912449561),(1200,17046683673),(1202,14362001433),(1204,463922444504735785),(1206,1753113),(1209,117661971939353),(1219,32039855016569795229851673),(1225,138554371514557),(1227,1035944471051493460),(1231,139104865656919),(1232,37782842955549641508503596),(1241,69825498669118),(1246,22541934731269),(1251,16711852119),(1253,15435874329),(1257,8523227183),(1258,15436284006),(1262,13422649441),(1264,16912310332),(1266,1819512527668027438),(1267,507949),(1270,46731995848709),(1271,59380540940324),(1272,463924644064911433),(1273,56631426293839),(1275,6778626084),(1277,85768417222686),(1279,222108462686237),(1282,69827176439887),(1301,14942434715138039472204),(1302,14610393321811267543116),(1303,12913288357382309134366),(1304,13422108697),(1305,68726255386672),(1311,7181492294),(1317,6912622639),(1318,3910970977696532865028),(1322,1040444),(1327,56631426146377),(1328,69825901346878),(1329,69825901371423),(1340,454917444139032612),(1341,7248404528),(1342,69827377872958),(1343,393247),(1346,253969),(1348,5704687645),(1351,574468863618817452035002777672),(1355,8523825262),(1357,335903),(1358,56631627538511),(1361,14362001468),(1363,16643981399),(1370,4161241129),(1372,7382630441),(1377,486445391383535689),(1378,1116978477548707925),(1387,16643711061),(1389,68726255534148),(1394,69825498570814),(1403,136351858229289),(1417,55528894308372),(1425,4094124070),(1429,55531914502217),(1430,55530907869257),(1446,382851053470777349),(1447,314468810017979606455237853228),(1451,1117009813630009368),(1452,136903492550680),(1453,117106042126360),(1454,136894969708568),(1464,60479649685552),(1468,222108462841897),(1469,436896997912944708),(1473,69827176529999),(1479,15301640279),(1480,37480611550192178326765596),(1482,69827377815614),(1484,56628070391816),(1485,32040039452484234213965868),(1486,463918595744276548),(1490,1842030525804879918),(1491,32040113270986826156777518),(1496,69827377856572),(1498,69825498636361),(1499,8523849831),(1508,8523726907),(1510,7248412713),(1516,69827377815646),(1530,69825901084731),(1532,67627347927078),(1537,1567320846488952860),(1539,8389492795),(1540,1035913683048079445),(1544,876585),(1545,1040491),(1546,1639378441399468076),(1549,900805693891321928),(1552,13422485576),(1556,37782842955549641307177004),(1563,46732801286149),(1572,2515281263158676100723159223992340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10d400488270141 0x104287806b001e 0x3c040803e805b 0x104287805300d6) (w 0xb34078400f805a 0xde2158499005b 0xee404884e708ed 0x44425783fd070e)) (q (w 0x1161ad82551496 0xffc02fc3fd0549 0xdc04487db008a 0x3c00981150d86) (w 0xde020801f0856 0x4c08a8121004d 0x1b0c029810f0eb6 0x7c0dc8041003e))) (q (q (w 0x24c013c0370082 0x23cc0668a2e806f 0x1b3c2af80210226 0xafc4f286890c2e) (w 0x95452587f7057a 0x1ff455187ff0bea 0x424007808b006e 0x2a8a010c0270082)) (q (w 0x8601380210592 0x4c01bc4590fe1 0x4a010c0270042 0xa44010c02108ba) (w 0x10400f81b8804f 0x1163af8027804e 0x4c02280e3006d 0x8601380210fee)))) (q (q (q (w 0x17fc00383b30059 0x3c01085df004a 0x942b440278082 0xb6020800f0042) (w 0x3c01384370111 0x4c2013c02d0082 0x3c0138021004a 0x25541f2402d8082)) (q (w 0x123c5d288a51456 0xc38d867d04da 0x45407189b300f2 0x47c3fb87df0026) (w 0x1c43fa825507ee 0x9401387ff05f6 0xde020800f0042 0x27c434481591891))) (q (q (w 0x1742d785b10bde 0x15fc4268a611792 0x47c01687f7006e 0x1c43fa825507ee) (w 0x3c01287ff05f6 0x9c3ef80411512 0x111c00940218042 0x304c07140258042)) (q (w 0x1e45d3871a804f 0xfdc065858b0eba 0x954609803f0702 0x10401082fb086a) (w 0x3c01280270eca 0x1441380c8801f 0x1fbc07d80410042 0x840028435001e))))) (q (q (q (q (w 0x2a5a007c041004a 0x10c41c485b10a2a 0x9bc32980290046 0x11343f0402393ca) (w 0x8c3ba40278026 0x9c081857f0196 0x940098115020e 0x9541fb88ed1826)) (q (w 0x1c421a800f0066 0x3122011c02105f6 0x105c00a85ef1806 0xefc13686530d8a) (w 0x9c03c800309ce 0x2ec1fb80710046 0x4c08a825505f6 0x304c0078033004a))) (q (q (w 0x3fa001c021086a 0x10d4001800f026a 0xa44001c0410042 0x3c19980fa801f) (w 0x10401084350006 0x300c23882868007 0x2c4c20b86b70862 0x1b1c61b81590136)) (q (w 0x111c5d286890fc2 0x2ec0c881a9057e 0x248437a82fb0522 0x201412a811f11da) (w 0xc21a801301fe 0x114406d400f8082 0x1134009800f088e 0x7c3b6400f8026)))) (q (q (q (w 0x4e00780410ebe 0x4e0098a9b0005 0x4c16688ad0005 0x24458858c8027) (w 0x104001800f0026 0x132a007c1390007 0x23cc36784750ed2 0x17d4007874113fe)) (q (w 0x2f342af88f10ffe 0x91c03183fd14fe 0x149a007c42b003e 0x2dc114800f08b2) (w 0x111c22e81d3003e 0x2a9c1cf40138006 0x4e223801308be 0x29541518bf503ad))) (q (q (w 0x5600182fb10c2 0x1c42010c0130155 0x2b944d985230686 0x1ca42ef87230c86) (w 0x1c84002873105f6 0x1c842208003003e 0x8e0098021003e 0x8c012c443108d)) (q (w 0x279c1078014804f 0x304c17d82a3063a 0x190c29187428053 0x21401484410006) (w 0x31c00285df1826 0x8c0138021003e 0x8c00f89648053 0xa60108029005b)))))) (q (q (q (q (q (w 0x23cc02183d30169 0x4ac4de849710ea 0x24a447183290876 0x8400f89dd1162) (w 0x9c011838100d2 0x1d0a019c0030052 0x177c0428af70a06 0x1406f84410006)) (q (w 0x9c01180210026 0x3fa011c0330052 0x7c01980230882 0x26f452640238042) (w 0x1d0414f82cf05ee 0x91c28188ad063a 0x7c39085df15ee 0xb401040278006))) (q (q (w 0x10d45ad80218046 0x8e01084450f86 0x233a010c0210146 0x8401182b50026) (w 0x8401182b5020a 0xc0a880a88027 0x110c04380128043 0x8a43904023888e)) (q (w 0x110439140298006 0x8e01484470046 0x4a016c2bd14a9 0x149a019c0230dda) (w 0x8c21a80330e8a 0xce22c85208047 0x1422011c8b10045 0x180420780591326)))) (q (q (q (w 0xde001817b0026 0x8a401fc10f00f9 0x32020c003088e 0xa9424a838b00b6) (w 0xff41ad8361173a 0x10c02787648087 0x13b44f08041090a 0x149c15e82290856)) (q (w 0x180401b844708b2 0x5ec21382810026 0xde001828d01d6 0x424086803b01f5) (w 0x3fa01dc01308ba 0xfc01dc03b08b2 0x54a01fc023006e 0x2dec47186b300c2))) (q (q (w 0x12bc1aa87c48083 0x159c0208779001a 0x91c1fe8485179a 0x2774075842b09da) (w 0xdc01d845d007e 0xcc00180130046 0x3601180370076 0x360068aa716b5)) (q (w 0x8c398800511bd 0x39a006c00d0e5a 0xd6c4b48b9d0772 0x1a84036402387fa) (w 0x2f3446e834b0ace 0xce178823f1572 0x1f443088a050f1d 0x184201bc5e90fae))))) (q (q (q (q (w 0x34c221855f0fee 0x2f641818307006e 0x5ec0098b950afe 0xa8c3e840378006) (w 0x2a3a01dc4430fae 0xdc01d87cf0836 0x31c001817b09da 0xee5db82a2806f)) (q (w 0x236c1c0801313ba 0x10ea01fc00d006e 0x23cc24a848500aa 0x1264095810d01fa) (w 0xfc07f846f0006 0x3408a80370702 0xde00681050026 0x16143698475098d))) (q (q (w 0x2a5c07e86050c82 0x304c17d821d07d2 0x31c009803f8bd2 0x3401b810509b2) (w 0xde3e1800c8027 0x23c407d40138026 0x41400982471536 0x2d64006c037001a)) (q (w 0x2594222800c8027 0x3600689c70026 0x4e15b807b0349 0x1ca400480af0e61) (w 0x3414680378e5a 0x49c06040418006 0x71c0fb819d018a 0x10e00180750396)))) (q (q (q (w 0x3a40e3819f0189 0x10c15b801300f6 0x1da009c00304fa 0xc6425584970582) (w 0xbec3128ae516e2 0x1f9c3e6873f132e 0x2b942bf81488087 0x26cc60d8c0907fa)) (q (w 0x34276804305f6 0x4c207800d0096 0x5ec2e2855908a2 0x136432180290082) (w 0x87405240458006 0x340728281057a 0x3433480030c02 0xc020817b008a))) (q (q (w 0x1fac24885c4808b 0x13e001800d0012 0x1fac0bd85591589 0x240278003001a) (w 0xdc020800d008a 0x29fc07d4037801a 0x22c401b4041848e 0x2fe2022c0370082)) (q (w 0x13e2bf86bf0326 0xde01b80450649 0x1564207841b0085 0x34112847b0026) (w 0xc146817b086a 0x3400485690dda 0x10c45885688087 0x2401b84d90c86))))))) (q (q (q (q (q (q (w 0x1bb402b4043801a 0x3400480430e62 0xde01b8aa7006e 0x66a021c00d11dd) (w 0x2c8c516867f0afe 0x123c0eb87c91792 0x40400181eb0922 0x23c418c849313a6)) (q (w 0x31c022c2fb1826 0x61c2c840538086 0x30c21781ef07a2 0x4a4123831d11ba) (w 0x1443738b791162 0x14c08089ed1822 0x14601b81050086 0xde02887c3006d))) (q (q (w 0xda028c0990501 0x142029c00d106e 0x192028c003001a 0xfac229805105ca) (w 0x3b42e2817b02a2 0x22bc00185df08f6 0x11ec07682fb089e 0x15601b85df00a6)) (q (w 0x15422980ad0e61 0x177c2e2847b01da 0x12440018053006e 0xfac028405380a6) (w 0x156001817b02a2 0xdc029844f01e9 0x18e23d82b480b7 0x1db2021c04300a5)))) (q (q (q (w 0x15417282bd1062 0xdc02d84910006 0x224c15440438086 0x15401680430096) (w 0x16c01b815107d6 0x16c5188003001a 0xc13f402d80a6 0x10e0018280806f)) (q (w 0xb92025c00302dd 0xc1d540538006 0x16e00188b480ab 0x75a032c0030189) (w 0xc3d9406b8006 0x1c600182a680db 0x13203ac0030ab1 0xc2c7404d8006))) (q (q (w 0x1e6001859680ef 0x171203dc00301c1 0xc281407d8006 0x20e00180e48103) (w 0x172a043c00301d5 0xc14b40898006 0x24600181508117 0xa32049c00302f5)) (q (w 0xc06e40978006 0x26e00182928133 0x5e2050c0030655 0xc19340a58006) (w 0x2a600181be814f 0x272056c00301d1 0xc01e409d8006 0x6244a481c08007))))) (q (q (q (q (w 0x183c028403d85f6 0x25c02c840f0026 0x25c04e40518126 0x11d43114059801a) (w 0xf40d5409d8bde 0x14400988030152 0x25c22984510c86 0xb417d861b0126)) (q (w 0xb4391807d1162 0x12fc45780588027 0x2e5453e88030afa 0x1c8c17d80130c02) (w 0x4e01688db005a 0x4e009802d0a4d 0x3438f803d889a 0x2a6224801280a3))) (q (q (w 0x2be21a88690e39 0xfe436e8c150b4d 0xd5c0cb88870ca2 0x213439a81ab0bde) (w 0x15fc5e482fb0636 0x37c27680af016b 0x2a630d802d0152 0x4c054844d0e4d)) (q (w 0x19412980368153 0x14b40c4819f116e 0xd3400e809b0afa 0x22c01a88f90652) (w 0x13ac2ee8449081e 0x1f4049800d0152 0x1cb201ac0510026 0x2edc3934037889a)))) (q (q (q (w 0xf601a803d00a3 0x2e0c0f385871341 0xf0c2bd86111762 0x141c38f87290abe) (w 0x1124207808b00b2 0x18042f4803d09d6 0x4c049800d006a 0x65c05a805c806b)) (q (w 0x2edc60981ab0636 0xf62bf84ed05f6 0x1b4c32586031699 0xf4c3c484c70d92) (w 0x16bc2d885ef0a2e 0x188407b8a610202 0xf202cc57f01fa 0x272c01a403d886a))) (q (q (w 0x11cc3c4403d807a 0xe1c00c88c707f2 0x14b41a983770312 0x10d42be85850a56) (w 0xc6c30540198bba 0x3f417d86af0032 0xd4016884701be 0xd3400e83290abe)) (q (w 0x3404985070786 0x22c009861b0892 0x22c401e84eb081e 0x7600682c48033) (w 0x7400389650051 0xb442f401d8032 0x18c4844029803a 0x640514035844a)))))) (q (q (q (q (q (w 0x4143e7401d803a 0x4c014801d08c2 0x6416240298032 0x16fc014403d801a) (w 0xf600c803d000e 0x13e006804f0be5 0x217a02ec3690ff5 0x118401e802d0f86)) (q (w 0x2c3ea40658026 0x17a435f80650fb2 0xf4014804f006a 0x172014c00d0032) (w 0x14408285df176e 0x84232863f044a 0x2c1f5809100e2 0x4c0068093003a))) (q (q (w 0x22c401483810032 0x6609d87ea8027 0x1ffa00ec0ff1011 0x1ffa010c7fb0012) (w 0x340048731089a 0xb400e80c70026 0xdc00e40298026 0x4c01487fb005a)) (q (w 0x6456b80290f86 0x72006c013001a 0x2439840138a42 0x114c00640298e5a) (w 0xdc07e8722806f 0x112c0168761005a 0xb8c0764037801a 0x342ef802d0a4e)))) (q (q (q (w 0xdc4b6400d806e 0x2e401a400d801a 0x45c2ea402d844a 0x111c05e403585f6) (w 0x304c01d8014806f 0x23cc19f82430472 0xdc036802507fa 0x1f0c5ad4015801a)) (q (w 0x38c3ae4015802a 0x561ef80150fce 0x1fc446d84470e45 0x1fc200ac0150fc2) (w 0x5740d64025875a 0x20c02980750142 0xed43548780806f 0xf642638b910d9a))) (q (q (w 0x27400d8877152e 0x1cca01dc32f05f6 0x1d6c01a832f006e 0x1d8c248807d08a2) (w 0x304c006809701c6 0x38c38980151162 0x5fc43b40359826 0xb041ee849d0036)) (q (w 0x20c41218239057a 0x1f401b87431196 0x11443e88089065e 0x1c8c04b88010ec2) (w 0xd44588c13001a 0x1b40224035802a 0x5401a88db001a 0x25c0508614802b))))) (q (q (q (q (w 0x9201ac0530106 0x10a00ac0150fee 0x1e403d82b7014a 0x11c2b18986804b) (w 0x207417d8ac30906 0x1fb441188150fb6 0x17ca01ec00d00fa 0x124417d85df172a)) (q (w 0x1114227800b007a 0x1f4201ec015056a 0x111422787e11586 0x1fc440187390ac2) (w 0x54005803d1002 0x111415a403d801a 0x298c3b14043802a 0x116006800b101e))) (q (q (w 0x13e30b85e71099 0xbec27b80658abe 0x14c38f871d065e 0x114229884709ce) (w 0xf415a844f0086 0x139c06c4071802a 0x1d40328ac280eb 0x35431284ab0c02)) (q (w 0xbec2bf8071008e 0x186c0228053025a 0x2c4ea8015007a 0x11600a82b508a6) (w 0x11e3a384930fc9 0x11c53189fb0eb9 0x11400a80430016 0x295415e804e8087)))) (q (q (q (w 0x1f8417d8ac30abe 0x1f444008803088a 0xf415a8043089e 0x5600680150016) (w 0x5201ec7b70e3d 0x7c0674043820a 0x12c4479801500fa 0x2ad2022c043002a)) (q (w 0x225401a816100d6 0x26cc03985af0f5a 0xbfc57287c910ee 0x1f9c17d804300ae) (w 0x1143f582250fc6 0x186c32184b1086a 0xd6006801508f6 0xd601a86ed0029))) (q (q (w 0x177c00a8bb510b5 0x11602180350856 0x119c5da87b70f99 0xd400a8043007a) (w 0x148400a4035808a 0x1c9422c8015806a 0x113400a4035801a 0x126c220871e807b)) (q (w 0x340184043802a 0x118c2248720808b 0x19c38c4047802a 0xcbc46585a3020e) (w 0x136405985dd0b0a 0x21dc42684a7002a 0x1c7c197801b152e 0x1c4438e844100a6)))))))) (q (q (q (q (q (q (q (w 0x1f400a87210e4a 0x6e00680470602 0x1134027c0450f9d 0x1f400d8057802a) (w 0x110400a401b808e 0x19e097843080cb 0x19c596817f1079 0xf74032871f065e)) (q (w 0x232c16782c10472 0x1c94394871d0eea 0xc0400a804f00ae 0x1f4023801b001a) (w 0x1d7c22687128037 0x78200dc01b002a 0x161416182d11852 0x158453e809f0b0e))) (q (q (w 0xbec01e87f30fee 0x186c00d8601002a 0xb445cd403d801a 0x20e42c385850586) (w 0x15843088bb10086 0xf439087250e52 0x6e006801b05f6 0x5200bc00d002d)) (q (w 0x257c00d403d8892 0x23bc02c80b28087 0x5426c80df00ca 0x11e00d82fb0c36) (w 0x37c07e82bd0075 0x6c30d801509b2 0x23bc42380850632 0xf4023850f00ca)))) (q (q (q (w 0x5c06f82fb0086 0xfa00bc61b0036 0x5c00d801509b2 0x1d7c07e801a802f) (w 0x19cc0254017802e 0xdd403e401b8ca2 0x5c0878105002e 0x1c01a87e28077)) (q (w 0x3ba01ac00d002e 0x13dc00d85b70002 0x161c5a783b913ee 0x20e416182d10aa6) (w 0x5c2b08bb114fa 0x617d803b176e 0x5c00081050069 0x1cb2000c2fb115e))) (q (q (w 0x5a01ac091012e 0xee000876b021e 0xf601d84570029 0x5423d808f0fd5) (w 0x52000c001002e 0x2c000805108ca 0x5a000c03b007a 0x4da000c001020a)) (q (w 0x1d8c000800d021e 0x1cc200ac00d1026 0xd400bc721000a 0x1cc201ac001012e) (w 0xee00087ff088e 0xec002845d0e41 0x297c23a80f88077 0xec08488f31656))))) (q (q (q (q (w 0x5408684e70026 0x11043ff403d8002 0x20c415e803d10f2 0xd404080fb0256) (w 0x1f44cf8b570002 0x5e0008016807b 0x5740e5822f14fd 0x1144084854914f2)) (q (w 0x139c542870f00fe 0x240148097005a 0x143c00a801908f6 0x1dbc0068001007a) (w 0xfe000803d0012 0x44168053014d 0x18ec06b40438106 0x10c3a58493003a))) (q (q (w 0x11ec01f8001105a 0xf400c8029005a 0x31a014c00100fa 0x7c055402d8002) (w 0x258201ec115005a 0xa4000803d0012 0xf43e18028807b 0x123c09984dc8053)) (q (w 0x3f452f800107fa 0x124400c403d89ce 0x4014803b007f 0x279c10785288077) (w 0xbe453f84850a22 0xec084856b01f6 0x54086802909ce 0x1134010403b8002)))) (q (q (q (w 0x5c01d80ff08b2 0x2d6c01f40218002 0xee00080210052 0xec00ec44d0039) (w 0x4010872d0ff6 0xee17885108043 0x1f0c00080c70041 0x190412040218042)) (q (w 0x1254242813d110e 0x139c01d83af13e6 0x6c1fd85408077 0x301c3b3802b0f96) (w 0x2b6c4f78889090a 0x139c0878561153a 0x1154009401b800e 0x1c00c80290036))) (q (q (w 0x30840008021002a 0xec02f401b8042 0x4a015c35b147e 0x6c087802b0e16) (w 0x8400380190052 0x840828001002a 0x3ea00ac021154e 0x31c01a401b8002)) (q (w 0x428d40218002 0xa2c01c811c8053 0x2642dc82b70057 0x279c15e82c100ce) (w 0xe617c883114fe 0x20c401c82bd0159 0x1ef401b812b0036 0x54413802908a2)))))) (q (q (q (q (q (w 0x5c01087ff102e 0x3fa00dc00d0002 0x111c00c8491089a 0x1ffc00b801b105e) (w 0x195200bc02d0002 0x5e00b801b8002 0x1dc01282530055 0x29fc4f382bd0582)) (q (w 0x4ac07d82f91062 0xd400a810d0102 0x5c00480050e42 0x43404640218002) (w 0x116400980fb0002 0x843fe845d0212 0x5c00280090e42 0x117446740218002))) (q (q (w 0x5c0108009004b 0x12403f84ba8053 0x21c014800d012e 0x24010801f021e) (w 0x840878733002e 0x22e2014c021119e 0xb4c24c80130232 0x8400f807d0052)) (q (w 0x5e00080170012 0x5e00b8105005a 0x5440d80430561 0x206c5ad82b30e5a) (w 0x1cb400e8017002a 0x1f0c00080170ff6 0x5600b8aa7002e 0x121c24b832101f1)))) (q (q (q (w 0x177c22980ec802f 0x4398801d802a 0x2d7400a401b8036 0x8422f84fe8043) (w 0x1edc2904021802a 0x542328021003a 0x8600a87bb003b 0x1c8c24980550e21)) (q (w 0x1f422585f50c72 0x170a014c01500c6 0x6c01080290c02 0x1c72015c01d002a) (w 0xa42b0802b1586 0x7439387250042 0x3400a800b0036 0x6c22280f48037))) (q (q (w 0x23bc00d401d802a 0x211c00d401d803a 0x5400e8063089e 0x207c01e88168043) (w 0x11ec00d800b104e 0x40108015003a 0x208c01e4029801a 0x3423d881d102a)) (q (w 0x6c00583fd01e6 0x540148021003a 0x543a9801d0922 0x5600d896d0036) (w 0x5400dc10500d9 0x23c00c401d801a 0x10400a40218002 0x4a42c840298002))))) (q (q (q (q (w 0x29ec1fd86b10dce 0x24f451981df090a 0x91c01780250fa6 0xa4608801f00fa) (w 0x400a85df0026 0x2aa00fc85b001a 0x1403680270006 0x540068c11022a)) (q (w 0x9408280fe804b 0x6c00f40258002 0x22fa00dc00d002a 0x1c7200fc015003e) (w 0x7c22a801f08b2 0x25200fc01f0042 0x403688270006 0x236a001c00d002a))) (q (q (w 0x115400dc01f0036 0x1f6408281088043 0x7c00d802108ae 0x6e00f88ef0002) (w 0x1cc44168447001d 0x4c00d8381104e 0x204a00fc001002a 0x86000800d026e)) (q (w 0x5400280b7001d 0x7c4cf807d16b6 0x1f400d83810026 0x5c388400f8002) (w 0x117c29380ed0e52 0x3c2ef804d088a 0x20b2007c01b00fa 0xe000880d0006)))) (q (q (q (w 0x944048aa700d9 0xe00680150006 0x54006806d0245 0x3c0018017820a) (w 0x91c51980208007 0x400a801307fa 0xcc3038ab4801f 0x304451985ad0046)) (q (w 0x5400d83fd048e 0x6c0098003001e 0x1bc391400f8002 0xc00d800f08be) (w 0xc00b800e8007 0x121454e86b28007 0x2e642b5806102a6 0x16c4498b5d0fda))) (q (q (w 0x1fbc3f38247003a 0x1f8c09d85f309ce 0x6400581c50fc2 0x5400d83810006) (w 0x62001c001001a 0x2232007c0010cc2 0x2d5c00a8247000a 0x40018019001e)) (q (w 0x400c80030e8a 0x6440c580be801f 0x20bc04081b10e9e 0x2bdc0348247104e) (w 0x4e0008015022a 0x3400280310161 0x11043fd40058002 0x257a002c013000a))))))) (q (q (q (q (w 0x160028435008a 0x301c00883a103bd 0x6c40b081930316 0x158403482470366) (w 0x1401080150002 0xc00d800f020a 0x22cc002c0010032 0xc2258964801f)) (q (w 0x25ca008c00f000a 0x3c008843508ae 0x10ac001c003000a 0xc0038040800b) (w 0x441680150002 0x1dac54d80148003 0x600280010012 0x16044f781611851))) (q (q (w 0x139c0c985190b06 0x301c00180150ac2 0x114c00040058ac2 0x10d403682ec800f) (w 0x1c0e4800d002a 0x172003c0010896 0x2e3c3f940098c6a 0x12006c00d000e)) (q (w 0x177c1cf810f0ece 0x34003800100c6 0x1ca4002400f8006 0x1c0008063003a) (w 0x201400240118006 0x4031800f0022 0x24001800d000e 0x400385df0016)))) (q (w 0x400382b48013 0x142a98518801f 0x1c03184e70326 0x54001800d0002) (w 0x24232887e8007 0x3c000800b0006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4133,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),(R u56 Z2030 56),Z3158⟩,⟨Z186,(R Z1340 u122 122),(R Z2325 u110 110),Z3505⟩,⟨(R u27 (R u11 Z520 11) 27),(R u32 Z1563 32),Z2580,Z3905⟩,⟨Z929,Z1818,(R u56 Z2812 56),Z4002⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4156,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),(R u121 Z2100 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z404,(R u21 Z1452 21),(R u46 Z2351 46),Z3639⟩,⟨(R Z612 u75 75),(R u101 (R u65 Z1692 65) 101),Z2630,Z3930⟩,⟨Z972,(R u101 Z1890 101),(R u56 Z2863 56),Z4031⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R u32 Z1196 32),(R u108 Z2250 108),(R (R Z3314 u96 96) u120 120)⟩,⟨Z470,(R u32 Z1503 32),Z2400,Z3745⟩,⟨(R u11 Z743 11),Z1750,Z2687,Z3951⟩,⟨Z1036,(R u101 Z1934 101),(R u121 Z2937 121),Z4084⟩⟩,⟨⟨Z157,(R u121 Z1271 121),(R u108 Z2266 108),Z3357⟩,⟨Z495,Z1543,(R u108 Z2478 108),Z3817⟩,⟨Z896,Z1782,(R u56 Z2764 56),(R Z3972 u79 79)⟩,⟨(R u85 Z1066 85),(R u101 Z1985 101),(R u108 Z3095 108),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4138,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z287,(R u27 (R u11 Z1358 11) 27),(R u46 Z2335 46),Z3521⟩,⟨(R u11 Z525 11),(R u27 Z1572 27),(R Z2591 u122 122),Z3909⟩,⟨Z936,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2816 56),Z4012⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4161,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1169 85),Z2112,Z3245⟩,⟨(R u11 (R u1 Z417 1) 11),(R Z1470 u157 157),Z2383,Z3647⟩,⟨(R (R Z665 u69 69) u79 79),Z1712,Z2639,Z3934⟩,⟨Z990,(R u101 Z1895 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4038⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1201 56),(R u108 Z2254 108),Z3318⟩,⟨Z474,(R u32 Z1511 32),Z2406,Z3752⟩,⟨Z821,Z1757,(R Z2694 u120 120),Z3955⟩,⟨Z1040,(R Z1957 u110 110),(R u121 Z2941 121),Z4093⟩⟩,⟨⟨Z161,Z1293,(R u108 Z2270 108),Z3418⟩,⟨Z499,(R Z1547 u96 96),(R Z2511 u33 33),Z3825⟩,⟨Z900,(R Z1788 u33 33),(R u56 Z2768 56),(R Z3976 u79 79)⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),(R u57 Z3106 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),Z2064,(R (R Z3205 u110 110) u122 122)⟩,⟨(R Z298 u69 69),Z1436,(R u46 Z2341 46),Z3599⟩,⟨(R u27 (R u11 Z532 11) 27),(R (R (R Z1604 u79 79) u91 91) u96 96),Z2607,Z3918⟩,⟨(R u27 Z944 27),(R u108 Z1852 108),Z2832,Z4021⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1187 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3260⟩,⟨(R u65 Z450 65),(R u85 Z1484 85),Z2388,Z3663⟩,⟨(R (R Z692 u16 16) u142 142),Z1727,Z2644,Z3939⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1905,(R u57 Z2924 57),Z4042⟩⟩,⟨⟨(R Z139 u75 75),(R (R Z1232 u96 96) u120 120),(R u108 Z2258 108),Z3323⟩,⟨Z478,(R u32 Z1515 32),Z2416,Z3756⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,(R u37 (R u21 Z2710 21) 37),(R Z3961 u79 79)⟩,⟨(R u21 Z1048 21),(R u37 Z1961 37),(R (R u121 Z2945 121) u122 122),Z4105⟩⟩,⟨⟨Z172,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 Z2275 108),Z3446⟩,⟨Z505,(R u32 (R u27 Z1554 27) 32),Z2548,Z3870⟩,⟨Z906,Z1799,Z2796,Z3982⟩,⟨(R u21 Z1082 21),Z2016,(R u57 Z3118 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),(R u57 Z2076 57),(R (R Z3210 u110 110) u122 122)⟩,⟨Z400,(R (R Z1443 u91 91) u96 96),(R u46 Z2345 46),Z3613⟩,⟨(R u108 Z606 108),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3923⟩,⟨(R u27 Z956 27),(R u37 Z1880 37),Z2852,Z4025⟩⟩,⟨⟨Z88,(R u56 (R u32 Z1191 32) 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3291⟩,⟨Z463,(R u85 Z1493 85),Z2392,Z3670⟩,⟨(R Z720 u110 110),Z1732,Z2676,Z3944⟩,⟨Z1020,(R u46 (R u37 Z1910 37) 46),(R u57 Z2928 57),Z4048⟩⟩,⟨⟨Z151,(R u57 Z1245 57),(R u108 Z2262 108),Z3328⟩,⟨Z484,Z1525,Z2435,Z3773⟩,⟨(R u85 (R u65 Z873 65) 85),Z1772,(R u101 (R u85 Z2736 85) 101),(R Z3968 u79 79)⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),(R u121 Z3036 121),Z4111⟩⟩,⟨⟨Z178,(R Z1336 u122 122),(R u46 (R u37 Z2284 37) 46),Z3495⟩,⟨(R u11 Z516 11),(R u32 (R u27 Z1559 27) 32),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3897 u79 79)⟩,⟨Z923,Z1809,(R Z2802 u120 120),Z3996⟩,⟨(R u85 Z1104 85),(R u56 Z2023 56),(R u121 Z3138 121),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),(R u56 Z2031 56),(R u46 Z3166 46)⟩,⟨Z187,(R u27 Z1352 27),(R u46 Z2330 46),Z3506⟩,⟨(R u11 Z521 11),(R u27 Z1566 27),Z2586,Z3906⟩,⟨Z930,Z1822,(R u56 Z2813 56),Z4004⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4158,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z405,(R u21 Z1456 21),(R u46 Z2353 46),Z3641⟩,⟨(R Z644 u5 5),(R u101 (R u65 Z1698 65) 101),Z2632,Z3931⟩,⟨(R Z983 u91 91),(R u101 Z1891 101),(R u56 Z2869 56),Z4032⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R u56 (R u32 Z1197 32) 56),(R u108 Z2251 108),(R (R Z3315 u96 96) u120 120)⟩,⟨Z471,(R u32 Z1504 32),Z2401,Z3746⟩,⟨Z814,Z1752,Z2688,Z3952⟩,⟨Z1037,(R u101 Z1937 101),(R u121 Z2938 121),Z4086⟩⟩,⟨⟨Z158,(R u121 Z1280 121),(R u108 Z2267 108),Z3359⟩,⟨Z496,Z1544,(R Z2485 u110 110),Z3820⟩,⟨Z897,Z1784,(R u56 Z2765 56),(R Z3973 u79 79)⟩,⟨(R u85 Z1069 85),(R u101 Z1987 101),(R u108 Z3097 108),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),Z2050,Z3186⟩,⟨Z288,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u46 Z2336 46),Z3522⟩,⟨(R u27 (R u11 Z528 11) 27),Z1573,(R Z2592 u122 122),Z3910⟩,⟨(R u27 Z941 27),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2823,Z4014⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4165,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),Z2117,Z3246⟩,⟨(R u11 (R u1 Z420 1) 11),(R u85 Z1475 85),Z2385,Z3649⟩,⟨(R (R Z670 u69 69) u79 79),Z1723,Z2641,Z3935⟩,⟨Z992,(R u101 Z1896 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4039⟩⟩,⟨⟨(R u65 Z126 65),(R u56 (R u32 Z1202 32) 56),(R u108 Z2255 108),Z3319⟩,⟨Z475,(R u32 Z1512 32),Z2408,Z3753⟩,⟨(R (R Z826 u79 79) u96 96),Z1758,(R Z2696 u120 120),Z3958⟩,⟨Z1041,Z1958,(R u121 Z2942 121),Z4102⟩⟩,⟨⟨Z162,Z1294,(R u108 Z2271 108),Z3420⟩,⟨Z501,(R Z1548 u96 96),(R u121 Z2516 121),Z3854⟩,⟨Z901,(R Z1791 u33 33),Z2770,(R Z3978 u79 79)⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),(R u57 Z3111 57),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4145,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1141 21),(R u57 Z2067 57),(R Z3206 u122 122)⟩,⟨Z332,Z1440,(R u46 Z2342 46),Z3602⟩,⟨(R u11 Z534 11),(R u32 Z1608 32),Z2610,(R Z3919 u79 79)⟩,⟨(R u27 Z945 27),Z1867,Z2849,Z4022⟩⟩,⟨⟨(R u65 Z68 65),Z1188,(R (R Z2168 u110 110) u122 122),Z3261⟩,⟨Z459,(R u85 Z1487 85),Z2389,Z3665⟩,⟨Z702,Z1728,Z2645,(R Z3940 u79 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R u57 Z2925 57),Z4044⟩⟩,⟨⟨Z141,Z1235,(R u108 Z2259 108),Z3325⟩,⟨Z479,(R u32 Z1516 32),Z2420,Z3757⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,(R u37 (R u21 Z2716 21) 37),(R Z3962 u79 79)⟩,⟨(R u21 Z1050 21),(R u37 Z1969 37),(R u121 Z3026 121),Z4106⟩⟩,⟨⟨Z173,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,Z3488⟩,⟨Z507,(R u32 Z1556 32),Z2551,Z3871⟩,⟨Z908,Z1800,Z2797,Z3984⟩,⟨(R u21 Z1083 21),(R u56 Z2017 56),Z3129,Z4125⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4151,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1154 u151 151),(R Z2086 u33 33),Z3211⟩,⟨Z401,(R (R Z1445 u91 91) u96 96),(R u46 Z2346 46),Z3632⟩,⟨(R u108 Z607 108),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3927⟩,⟨Z959,(R u37 Z1885 37),(R Z2855 u120 120),Z4026⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u32 Z1193 32),(R u108 Z2198 108),Z3293⟩,⟨Z465,Z1496,Z2394,Z3691⟩,⟨(R Z721 u110 110),(R Z1734 u33 33),Z2677,Z3948⟩,⟨Z1026,(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4049⟩⟩,⟨⟨Z154,(R u57 (R u27 Z1248 27) 57),(R u108 Z2263 108),Z3351⟩,⟨Z486,Z1532,(R u46 Z2437 46),Z3774⟩,⟨(R u85 (R u65 Z875 65) 85),Z1773,(R u101 (R u85 Z2742 85) 101),(R Z3969 u79 79)⟩,⟨(R u85 Z1061 85),(R u37 Z1973 37),(R u121 Z3037 121),Z4112⟩⟩,⟨⟨Z181,(R Z1337 u122 122),(R u37 Z2287 37),Z3496⟩,⟨(R u11 Z517 11),(R u32 (R u27 Z1560 27) 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3899⟩,⟨Z924,Z1811,(R Z2803 u120 120),Z3997⟩,⟨(R u85 Z1106 85),(R u56 Z2025 56),(R u121 Z3143 121),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4135,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),Z2033,(R u46 Z3168 46)⟩,⟨Z189,(R u27 (R u11 Z1353 11) 27),(R u46 Z2332 46),Z3517⟩,⟨(R u27 (R u11 Z522 11) 27),Z1569,(R Z2588 u122 122),Z3907⟩,⟨Z932,Z1831,(R u56 Z2814 56),Z4007⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4159,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),(R u121 Z2106 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z406,(R u21 Z1461 21),(R u46 Z2354 46),Z3644⟩,⟨Z651,(R u101 (R u65 Z1703 65) 101),Z2633,Z3932⟩,⟨(R Z988 u91 91),(R u101 Z1892 101),(R u56 Z2875 56),Z4033⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1199 32),(R u108 Z2252 108),(R (R Z3316 u96 96) u120 120)⟩,⟨Z472,Z1506,Z2402,Z3747⟩,⟨Z816,Z1754,Z2689,Z3953⟩,⟨Z1038,(R u101 Z1938 101),(R u121 Z2939 121),Z4088⟩⟩,⟨⟨Z159,(R Z1282 u91 91),(R u108 Z2268 108),Z3412⟩,⟨Z497,Z1545,Z2488,Z3823⟩,⟨Z898,Z1785,(R u56 Z2766 56),(R Z3974 u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),(R Z3100 u122 122),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),Z2052,Z3188⟩,⟨Z291,Z1434,(R u46 Z2339 46),Z3524⟩,⟨(R u27 (R u11 Z529 11) 27),(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z2593 u122 122),Z3916⟩,⟨Z942,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2824,Z4016⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4166,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1171 85),(R u46 Z2124 46),Z3258⟩,⟨(R u11 (R u1 Z421 1) 11),(R u85 Z1481 85),Z2386,Z3651⟩,⟨Z671,Z1724,Z2642,Z3937⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1898 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4040⟩⟩,⟨⟨(R u65 Z127 65),Z1214,(R u108 Z2256 108),Z3321⟩,⟨Z476,(R u32 Z1513 32),Z2411,Z3754⟩,⟨(R u21 (R u1 Z836 1) 21),Z1760,(R Z2698 u120 120),Z3959⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),(R u121 Z2943 121),Z4103⟩⟩,⟨⟨Z163,Z1296,(R u108 Z2273 108),Z3427⟩,⟨Z502,(R Z1550 u96 96),Z2541,Z3866⟩,⟨Z903,Z1796,Z2771,(R Z3979 u79 79)⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),(R u57 Z3112 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),(R u57 Z2070 57),(R (R Z3207 u110 110) u122 122)⟩,⟨Z333,(R (R Z1441 u91 91) u96 96),(R u46 Z2343 46),Z3603⟩,⟨Z565,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2613,Z3921⟩,⟨Z946,(R u37 Z1873 37),Z2850,Z4023⟩⟩,⟨⟨(R u65 Z70 65),(R u56 Z1189 56),Z2170,Z3262⟩,⟨Z460,(R u85 Z1488 85),Z2390,Z3666⟩,⟨Z714,Z1729,Z2646,Z3942⟩,⟨Z1017,(R u46 (R u37 Z1907 37) 46),(R u57 Z2926 57),Z4045⟩⟩,⟨⟨Z149,(R u57 (R u27 Z1239 27) 57),(R u108 Z2260 108),Z3326⟩,⟨Z480,Z1517,Z2425,Z3765⟩,⟨(R u85 (R u65 Z862 65) 85),Z1770,(R u37 (R u21 Z2719 21) 37),(R Z3963 u79 79)⟩,⟨(R u21 Z1057 21),(R u37 Z1970 37),(R u121 Z3027 121),Z4107⟩⟩,⟨⟨Z175,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u46 (R u37 Z2278 37) 46),Z3489⟩,⟨(R u11 Z513 11),(R u32 Z1557 32),Z2560,Z3872⟩,⟨Z920,Z1801,Z2798,Z3992⟩,⟨(R u21 Z1085 21),(R u56 Z2019 56),(R u121 Z3132 121),Z4126⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,(R u85 Z1156 85),(R u121 Z2093 121),Z3231⟩,⟨Z402,Z1447,(R u46 Z2347 46),Z3635⟩,⟨(R u108 Z610 108),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3928⟩,⟨Z968,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2856 u120 120),Z4027⟩⟩,⟨⟨(R u1 Z91 1),Z1194,(R u108 Z2201 108),Z3296⟩,⟨Z466,Z1500,Z2398,Z3701⟩,⟨(R Z722 u110 110),(R Z1735 u33 33),Z2682,Z3949⟩,⟨Z1027,(R u46 (R u37 Z1913 37) 46),(R u121 Z2935 121),Z4080⟩⟩,⟨⟨Z155,(R u57 (R u27 Z1251 27) 57),(R u108 Z2264 108),Z3352⟩,⟨Z488,Z1533,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3810⟩,⟨Z883,Z1774,(R u101 (R u85 Z2746 85) 101),(R Z3970 u79 79)⟩,⟨(R u85 Z1062 85),(R u37 Z1974 37),(R u121 Z3039 121),Z4113⟩⟩,⟨⟨Z183,(R Z1338 u122 122),(R u37 Z2290 37),Z3500⟩,⟨(R u27 (R u11 Z518 11) 27),(R u32 Z1561 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3900⟩,⟨Z925,Z1813,Z2806,Z3998⟩,⟨(R u85 Z1107 85),(R u56 Z2028 56),(R u121 Z3144 121),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4136,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1128,Z2044,(R u46 Z3178 46)⟩,⟨Z284,(R u27 (R u11 Z1355 11) 27),(R u46 Z2333 46),Z3519⟩,⟨(R u27 (R u11 Z524 11) 27),(R u27 Z1571 27),(R Z2589 u122 122),Z3908⟩,⟨Z934,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2815 56),Z4008⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4160,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),(R u121 Z2109 121),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u11 (R u1 Z408 1) 11),(R u21 Z1462 21),Z2382,Z3645⟩,⟨Z654,(R u101 (R u65 Z1704 65) 101),Z2636,Z3933⟩,⟨Z989,(R u101 Z1894 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4037⟩⟩,⟨⟨(R u65 Z115 65),(R u56 (R u32 Z1200 32) 56),(R u108 Z2253 108),Z3317⟩,⟨Z473,Z1507,Z2404,Z3749⟩,⟨Z818,Z1755,Z2693,Z3954⟩,⟨Z1039,(R u101 Z1941 101),(R u121 Z2940 121),Z4090⟩⟩,⟨⟨Z160,Z1288,(R u108 Z2269 108),Z3417⟩,⟨Z498,Z1546,(R u57 Z2490 57),Z3824⟩,⟨Z899,(R Z1787 u33 33),(R u56 Z2767 56),(R Z3975 u79 79)⟩,⟨Z1076,(R u101 Z1996 101),Z3105,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4141,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),(R Z2058 u120 120),Z3199⟩,⟨(R Z296 u69 69),Z1435,(R u46 Z2340 46),Z3525⟩,⟨(R u27 (R u11 Z531 11) 27),(R (R (R Z1602 u79 79) u91 91) u96 96),Z2594,Z3917⟩,⟨Z943,(R u108 Z1849 108),Z2826,Z4017⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u46 Z2135 46),Z3259⟩,⟨(R u65 Z449 65),(R u85 Z1482 85),Z2387,Z3661⟩,⟨(R u46 Z690 46),Z1726,Z2643,Z3938⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4041⟩⟩,⟨⟨(R u65 Z130 65),Z1220,(R u108 Z2257 108),Z3322⟩,⟨Z477,(R u32 Z1514 32),Z2414,Z3755⟩,⟨(R u21 (R u1 Z842 1) 21),Z1761,(R Z2699 u120 120),Z3960⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),(R u121 Z2944 121),Z4104⟩⟩,⟨⟨Z164,Z1305,(R u108 Z2274 108),Z3428⟩,⟨Z504,Z1553,Z2547,Z3868⟩,⟨Z904,Z1797,Z2778,(R Z3980 u79 79)⟩,⟨(R u21 Z1081 21),Z2011,(R u57 Z3117 57),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1143 21),(R u57 Z2074 57),(R (R Z3209 u110 110) u122 122)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1442 u91 91) u96 96),(R u46 Z2344 46),Z3604⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3922⟩,⟨(R u27 Z954 27),(R u37 Z1879 37),Z2851,Z4024⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1190 32),(R u11 Z2188 11),Z3263⟩,⟨Z462,(R u85 Z1490 85),Z2391,Z3668⟩,⟨(R Z719 u110 110),Z1730,Z2675,Z3943⟩,⟨Z1019,(R u37 Z1908 37),(R u57 Z2927 57),Z4047⟩⟩,⟨⟨Z150,(R u57 Z1242 57),(R u108 Z2261 108),Z3327⟩,⟨Z481,Z1518,(R Z2430 u79 79),Z3769⟩,⟨(R u85 (R u65 Z868 65) 85),Z1771,(R u37 (R u21 Z2720 21) 37),(R Z3964 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),(R u121 Z3028 121),Z4108⟩⟩,⟨⟨Z177,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u46 (R u37 Z2281 37) 46),Z3491⟩,⟨(R u27 (R u11 Z515 11) 27),(R u32 (R u27 Z1558 27) 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3895⟩,⟨Z922,Z1808,Z2799,Z3994⟩,⟨(R u85 Z1103 85),Z2022,(R u121 Z3137 121),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4153,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1157 85),(R u121 Z2096 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z403,(R u21 Z1449 21),(R u46 Z2348 46),Z3637⟩,⟨(R u108 Z611 108),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2625,Z3929⟩,⟨Z969,(R u101 Z1889 101),(R u56 Z2862 56),Z4028⟩⟩,⟨⟨(R u1 Z92 1),(R u56 Z1195 56),(R Z2222 u75 75),Z3302⟩,⟨Z469,(R u32 Z1501 32),Z2399,Z3742⟩,⟨(R Z723 u110 110),(R Z1737 u33 33),Z2683,Z3950⟩,⟨Z1031,(R u101 Z1932 101),(R u121 Z2936 121),Z4082⟩⟩,⟨⟨Z156,(R u121 Z1268 121),(R u108 Z2265 108),Z3353⟩,⟨Z491,Z1536,(R u108 Z2467 108),Z3816⟩,⟨Z894,Z1775,Z2753,(R Z3971 u79 79)⟩,⟨(R u85 Z1065 85),(R Z1983 u167 167),Z3052,Z4114⟩⟩,⟨⟨Z184,(R Z1339 u122 122),(R u101 Z2313 101),Z3501⟩,⟨(R u11 Z519 11),(R u32 Z1562 32),Z2579,Z3901⟩,⟨Z927,Z1814,(R u56 Z2811 56),Z4000⟩,⟨(R u85 Z1108 85),Z2029,(R u121 Z3150 121),Z4132⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
