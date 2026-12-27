import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2751910 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 401425) (lf 121510330736797) (lf 3408241)) (node (lf 1171471) (lf 21475328048) (lf 9076870067985174806694) (lf 136354743648356)) (node (lf 118207768879239) (lf 1044949476249747592) (lf 2056315) (lf 118207768879239)) (node (lf 1026919682362613892) (lf 6107619411) (lf 3522869) (lf 1026919682362613892))) (node (node (lf 13221666949) (lf 33538661720085) (lf 122610177982670) (lf 3219847)) (node (lf 29138736029715) (lf 125908377215173) (lf 1639370194458083372) (lf 29138736029715)) (node (lf 828746454143238280) (lf 14832738501) (lf 17249009888) (lf 828746454143238280)) (node (lf 126455515504774) (lf 117112149942421) (lf 3227975) (lf 126455515504774))) (node (node (lf 13356032135) (lf 20804157462) (lf 6913040483) (lf 1245208)) (node (lf 86321931657363) (lf 12027664488512367419398) (lf 1657385143260282928) (lf 86321931657363)) (node (lf 121508719763613) (lf 14966989007) (lf 3178761) (lf 121508719763613)) (node (lf 163831125229612) (lf 1108007568553951382) (lf 3539285) (lf 163831125229612))) (node (node (lf 110511187370119) (lf 1548349) (lf 1044961022799544484) (lf 1376296)) (node (lf 6641530511650192507012) (lf 1477224663142154308) (lf 1728691) (lf 6641530511650192507012)) (node (lf 55528357437477) (lf 5436416017) (lf 3211559) (lf 55528357437477)) (node (lf 1433647) (lf 53332555702301) (lf 3391845) (lf 1433647)))) (node (node (node (lf 9798992004) (lf 434227) (lf 53332690034775) (lf 3506545)) (node (lf 7674638247921714299016) (lf 21475328048) (lf 136904835915977) (lf 2031736)) (node (lf 1261021641035644936) (lf 1695949) (lf 17249034461) (lf 1261021641035644936)) (node (lf 56628003282983) (lf 14295916691) (lf 3506487) (lf 56628003282983))) (node (node (lf 2617319431) (lf 1387141674136010772) (lf 1585320401457348688) (lf 136349106503696)) (node (lf 15944596496389) (lf 125908377182341) (lf 1957999) (lf 15944596496389)) (node (lf 3959660571) (lf 14832738445) (lf 3227907) (lf 3959660571)) (node (lf 1333088032240467976) (lf 117112082825364) (lf 3424585) (lf 1333088032240467976))) (node (node (lf 40134925950983) (lf 101716973658265) (lf 59930162274341) (lf 117658213859356)) (node (lf 117108525670547) (lf 113812943986823) (lf 811059) (lf 117108525670547)) (node (lf 157231907782670) (lf 16040845519) (lf 3375385) (lf 157231907782670)) (node (lf 12483674284) (lf 6241869907) (lf 3490135) (lf 12483674284))) (node (node (lf 92919001325701) (lf 4094074909) (lf 61029808136231) (lf 136352864600136)) (node (lf 47830433718291) (lf 114912455614661) (lf 16577781975) (lf 47830433718291)) (node (lf 55528894275589) (lf 123709085573265) (lf 3457321) (lf 55528894275589)) (node (lf 7449468967) (lf 123709890978005) (lf 3359079) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 417811) (lf 6510338127) (lf 3252619)) (node (lf 1812127763) (lf 46734143692805) (lf 136904835899561) (lf 1812127763)) (node (lf 153933305774088) (lf 1679437) (lf 17248788669) (lf 153933305774088)) (node (lf 6912598055) (lf 51132995510293) (lf 3408193) (lf 6912598055))) (node (node (lf 4765048839) (lf 101716973625493) (lf 193520556802128) (lf 98966247473176)) (node (lf 46730922074117) (lf 1630279) (lf 1648378493358686254) (lf 46730922074117)) (node (lf 119859250946194) (lf 5436465223) (lf 3326211) (lf 119859250946194)) (node (lf 101716168335497) (lf 52232641372183) (lf 3244363) (lf 101716168335497))) (node (node (lf 22541666230281) (lf 101716906541208) (lf 1603340847750348836) (lf 136349911810076)) (node (lf 117108525703317) (lf 127008023109831) (lf 2023651) (lf 117108525703317)) (node (lf 88521223381137) (lf 53331750412361) (lf 3490073) (lf 88521223381137)) (node (lf 7315365933) (lf 16846151899) (lf 3375457) (lf 7315365933))) (node (node (lf 110512261243017) (lf 12685107381) (lf 1612349146650951718) (lf 136353669906516)) (node (lf 47830433718279) (lf 114912455614601) (lf 3080313) (lf 47830433718279)) (node (lf 125905692598437) (lf 123709085524113) (lf 3244331) (lf 125905692598437)) (node (lf 1450033) (lf 14832853149) (lf 3539303) (lf 1450033)))) (node (node (node (lf 13221568645) (lf 102266662445202) (lf 123710025162959) (lf 3449251)) (node (lf 14161191059) (lf 11953868503918762827780) (lf 1049465172316979368) (lf 14161191059)) (node (lf 101715631349909) (lf 14027432133) (lf 140754267373756) (lf 101715631349909)) (node (lf 127005338443943) (lf 12544200348022960848916) (lf 3522881) (lf 127005338443943))) (node (node (lf 10134610055) (lf 828761849185206420) (lf 1013431976714698912) (lf 123155503644696)) (node (lf 46732801122309) (lf 47833655336967) (lf 7449976913) (lf 46732801122309)) (node (lf 10478164998020038557708) (lf 6375989319) (lf 3482023) (lf 10478164998020038557708)) (node (lf 8560081976655523119240) (lf 1540282755446259734) (lf 3375445) (lf 8560081976655523119240))) (node (node (lf 79791760605864921497911300) (lf 4094124083) (lf 128108474179749) (lf 117659019165736)) (node (lf 99516339626117) (lf 963883583378350214) (lf 2056403) (lf 99516339626117)) (node (lf 88521156264080) (lf 5436448841) (lf 3359007) (lf 88521156264080)) (node (lf 11611185293) (lf 53332555816989) (lf 3490145) (lf 11611185293))) (node (node (lf 112710479126669) (lf 12685058205) (lf 9076870068535266394278) (lf 1753174)) (node (lf 188423) (lf 1044949476249747652) (lf 140754200477928) (lf 188423)) (node (lf 125906229502117) (lf 1728595) (lf 3375413) (lf 125906229502117)) (node (lf 401453) (lf 15101305037) (lf 3285391) (lf 401453))))) (node (node (node (node (lf 1106053) (lf 97318524493969) (lf 14832803997) (lf 3441009)) (node (lf 113809185431687) (lf 2621500) (lf 136904835916005) (lf 1867876)) (node (lf 83573018345606) (lf 1044949476249731208) (lf 2056411) (lf 83573018345606)) (node (lf 1026919682631049348) (lf 5839151123) (lf 3359031) (lf 1026919682631049348))) (node (node (lf 13221798021) (lf 1387141674136125476) (lf 1843297) (lf 3416479)) (node (lf 46730922074131) (lf 117111478853765) (lf 15906676941) (lf 46730922074131)) (node (lf 828750302635278472) (lf 15906480325) (lf 3162371) (lf 828750302635278472)) (node (lf 1384489) (lf 121510330671253) (lf 3342663) (lf 1384489))) (node (node (lf 1122313) (lf 170427658059798) (lf 15504023779) (lf 98966515908636)) (node (lf 99516071190675) (lf 12027736546106405347334) (lf 202317522141232) (lf 99516071190675)) (node (lf 8117288054694580748428) (lf 16040730831) (lf 3211529) (lf 8117288054694580748428)) (node (lf 1433773) (lf 1108003719927611542) (lf 3359063) (lf 1433773))) (node (node (lf 110512261111943) (lf 4094124085) (lf 1062975421309026468) (lf 123157382692916)) (node (lf 1237015) (lf 1477220814650114056) (lf 1126035161941164210) (lf 1237015)) (node (lf 29139809902597) (lf 6510223377) (lf 3375401) (lf 29139809902597)) (node (lf 3288719399) (lf 51132995575837) (lf 3457381) (lf 3288719399)))) (node (node (node (lf 1409359877) (lf 3959857203) (lf 6510338139) (lf 3539313)) (node (lf 7674638256168252850312) (lf 1613893) (lf 136904835915945) (lf 7674638256168252850312)) (node (lf 153933305790484) (lf 1794253) (lf 17249034429) (lf 153933305790484)) (node (lf 2751782919) (lf 14698602707) (lf 3522871) (lf 2751782919))) (node (node (lf 4764803079) (lf 101716973740197) (lf 193520556818524) (lf 1179664)) (node (lf 29139004497941) (lf 954875284611965060) (lf 7449927759) (lf 29139004497941)) (node (lf 6107144219) (lf 15906480269) (lf 3252619) (lf 6107144219)) (node (lf 1333091880732508168) (lf 990909030104334484) (lf 3457353) (lf 1333091880732508168))) (node (node (lf 22541666164741) (lf 136901614280873) (lf 1603340847750594628) (lf 123155772080156)) (node (lf 117110136283283) (lf 127008023060679) (lf 679987) (lf 117110136283283)) (node (lf 157236471218198) (lf 16040714383) (lf 3408153) (lf 157236471218198)) (node (lf 4094042157) (lf 8255152219) (lf 3539287) (lf 4094042157))) (node (node (lf 110511187370117) (lf 4094009373) (lf 1612349146651181126) (lf 1638472)) (node (lf 204823) (lf 128106595147973) (lf 2039929) (lf 204823)) (node (lf 10773348923201055662084) (lf 123709085556937) (lf 3506473) (lf 10773348923201055662084)) (node (lf 11879702695) (lf 15101305051) (lf 3408231) (lf 11879702695)))) (node (node (node (lf 4630814725) (lf 12550840499) (lf 6376087639) (lf 3375481)) (node (lf 10134659219) (lf 55531042086981) (lf 128108474212521) (lf 10134659219)) (node (lf 101715094462613) (lf 6241787981) (lf 15906611389) (lf 101715094462613)) (node (lf 6912532487) (lf 1531274456545771588) (lf 3440961) (lf 6912532487))) (node (node (lf 10134560903) (lf 103915996881045) (lf 141302345490653) (lf 109961363914776)) (node (lf 46732801155093) (lf 47834058006599) (lf 131407143362735) (lf 46732801155093)) (node (lf 1286173) (lf 6376005711) (lf 3350935) (lf 1286173)) (node (lf 101716168319113) (lf 1540282755446358086) (lf 3260747) (lf 101716168319113))) (node (node (lf 40134926016521) (lf 136351858458792) (lf 125909316706469) (lf 1277980)) (node (lf 99516071190661) (lf 118211393151111) (lf 2023635) (lf 99516071190661)) (node (lf 123705863938201) (lf 5436465225) (lf 3522841) (lf 123705863938201)) (node (lf 11879686309) (lf 9224371956933029675162) (lf 3408225) (lf 11879686309))) (node (node (lf 24740957921293) (lf 12685107357) (lf 128108608413863) (lf 1736788)) (node (lf 5838675991) (lf 128107132035269) (lf 3080313) (lf 5838675991)) (node (lf 99517145063557) (lf 1008921229322191048) (lf 3260715) (lf 99517145063557)) (node (lf 3288719401) (lf 123709890928845) (lf 3309933) (lf 3288719401)))) (node (node (node (lf 11074117765) (lf 1482805) (lf 123160269373654) (lf 3473785)) (node (lf 10403111059) (lf 11953940561512800755716) (lf 1941613) (lf 10403111059)) (node (lf 101715094446217) (lf 14832771277) (lf 137454792966332) (lf 101715094446217)) (node (lf 127004935774343) (lf 1531274456545656852) (lf 3547567) (lf 127004935774343))) (node (node (lf 13355835527) (lf 846776247694688404) (lf 1153045214564941984) (lf 125354526933016)) (node (lf 83417800140907063963435012) (lf 56629748359175) (lf 7449976881) (lf 83417800140907063963435012)) (node (lf 88521223397525) (lf 7449731143) (lf 3514795) (lf 88521223397525)) (node (lf 8560118005452542083208) (lf 135804653068439) (lf 3391829) (lf 8560118005452542083208))) (node (node (lf 92918464454791) (lf 4094124059) (lf 130307497435301) (lf 123156577386536)) (node (lf 117108525670533) (lf 1035941177416278150) (lf 2056371) (lf 117108525670533)) (node (lf 123156108116112) (lf 6510223437) (lf 3490079) (lf 123156108116112)) (node (lf 15906218149) (lf 51133398294557) (lf 3514795) (lf 15906218149))) (node (node (lf 112710479093893) (lf 12684992669) (lf 8781695141208057757862) (lf 126458870415456)) (node (lf 712727) (lf 936859236700815496) (lf 140754200477880) (lf 712727)) (node (lf 125906229436549) (lf 5839167571) (lf 3391797) (lf 125906229436549)) (node (lf 3288670225) (lf 123709890863261) (lf 3309935) (lf 3288670225))))) (node (node (node (node (lf 1204357) (lf 97318457409704) (lf 14832738461) (lf 3457393)) (node (lf 114910844690577) (lf 21475328048) (lf 128108608659657) (lf 136354877866086)) (node (lf 117657878806662) (lf 745549) (lf 2056379) (lf 117657878806662)) (node (lf 1368103) (lf 14430150867) (lf 3408183) (lf 1368103))) (node (node (lf 1105927) (lf 1387141674136125460) (lf 53332690051153) (lf 3383707)) (node (lf 46731190509587) (lf 125907571875973) (lf 15906676909) (lf 46731190509587)) (node (lf 828750302635262088) (lf 13758931085) (lf 3187075) (lf 828750302635262088)) (node (lf 22542605918217) (lf 120960574963908) (lf 3375433) (lf 22542605918217))) (node (node (lf 22541666164743) (lf 20804059158) (lf 15436906723) (lf 109961632350236)) (node (lf 117108257235091) (lf 118211393167559) (lf 202317387923504) (lf 117108257235091)) (node (lf 8117414155484147122316) (lf 14966972615) (lf 3178773) (lf 8117414155484147122316)) (node (lf 1532077) (lf 1108007568553853078) (lf 3408215) (lf 1532077))) (node (node (lf 92918464454789) (lf 4094124061) (lf 1062977070777794724) (lf 1474612)) (node (lf 1677910035) (lf 1477224663142154248) (lf 16712130791) (lf 1677910035)) (node (lf 55528894308389) (lf 123709085573321) (lf 3408169) (lf 55528894308389)) (node (lf 3288719375) (lf 12839366271999406604316) (lf 3506533) (lf 3288719375)))) (node (node (node (lf 2483101701) (lf 3557187603) (lf 53332690001999) (lf 3391859)) (node (lf 1543675923) (lf 46734412161093) (lf 128108608430249) (lf 1543675923)) (node (lf 1261021641035644936) (lf 1794255) (lf 17248919773) (lf 1261021641035644936)) (node (lf 6912548903) (lf 14430134419) (lf 3277117) (lf 6912548903))) (node (node (lf 2617434119) (lf 103916265447589) (lf 1585320401457348688) (lf 85772107743256)) (node (lf 46731190542357) (lf 1026932878649892996) (lf 7449927727) (lf 46731190542357)) (node (lf 10404369013426366930962) (lf 8707854109071898083468) (lf 3260675) (lf 10404369013426366930962)) (node (lf 1333091880732491784) (lf 120960574849172) (lf 3490121) (lf 1333091880732491784))) (node (node (lf 40133852209157) (lf 136901614280857) (lf 1603340847750594596) (lf 125354795368476)) (node (lf 86321931657349) (lf 118210990497927) (lf 1666398938913718322) (lf 86321931657349)) (node (lf 157236471218190) (lf 8781650092566125265038) (lf 3424537) (lf 157236471218190)) (node (lf 7315267629) (lf 14967087323) (lf 3277149) (lf 7315267629))) (node (node (lf 110512261111941) (lf 11658617006051033448476) (lf 1612349146651181094) (lf 123159530176596)) (node (lf 5838675991) (lf 110514274869385) (lf 3080313) (lf 5838675991)) (node (lf 10773348927599370608644) (lf 114912724066449) (lf 3522857) (lf 10773348927599370608644)) (node (lf 16040468655) (lf 14832853205) (lf 3457383) (lf 16040468655)))) (node (node (node (lf 10000343173) (lf 12148170899) (lf 6376054863) (lf 3408249)) (node (lf 10403094675) (lf 46734412128261) (lf 136904835670185) (lf 10403094675)) (node (lf 101715631349911) (lf 6241755205) (lf 140754267504860) (lf 101715631349911)) (node (lf 10847144907794660253702) (lf 1531274456545771540) (lf 3473729) (lf 10847144907794660253702))) (node (node (lf 11208302727) (lf 846777897163571364) (lf 141302345474257) (lf 116558433779736)) (node (lf 46731190509573) (lf 56630151028807) (lf 16040902830) (lf 46731190509573)) (node (lf 51131384569877) (lf 7449747535) (lf 3416479) (lf 51131384569877)) (node (lf 128105521160357) (lf 1540282755446358038) (lf 3293515) (lf 128105521160357))) (node (node (lf 40134926082057) (lf 136351858458776) (lf 130307766132933) (lf 109962437656616)) (node (lf 117108257235077) (lf 127007486173319) (lf 2023603) (lf 117108257235077)) (node (lf 123705863938193) (lf 6510223439) (lf 3293467) (lf 123705863938193)) (node (lf 15906250925) (lf 1810525) (lf 3440993) (lf 15906250925))) (node (node (lf 42333143965709) (lf 103915996946589) (lf 127008828350631) (lf 126458199326806)) (node (lf 188435) (lf 114912455598217) (lf 3080313) (lf 188435)) (node (lf 125906229469349) (lf 941365585509941392) (lf 3309867) (lf 125906229469349)) (node (lf 3288719401) (lf 15101305045) (lf 3342701) (lf 3288719401)))) (node (node (node (lf 13221601413) (lf 33538661834773) (lf 123160269373646) (lf 3506553)) (node (lf 1220629) (lf 117111747322053) (lf 7315693645) (lf 1220629)) (node (lf 720660063086346376) (lf 15906513101) (lf 140753327849660) (lf 720660063086346376)) (node (lf 127005338427527) (lf 121510330785989) (lf 3178821) (lf 127005338427527))) (node (node (lf 11208417415) (lf 846777897163456660) (lf 1153045214430625952) (lf 126454038577176)) (node (lf 83418980732527781374738436) (lf 56630687948871) (lf 7315529777) (lf 83418980732527781374738436)) (node (lf 103914654638235) (lf 7449862223) (lf 3547567) (lf 103914654638235)) (node (lf 8560118009301034123400) (lf 1108007568553951430) (lf 3473749) (lf 8560118009301034123400))) (node (node (lf 110510650499207) (lf 12685107355) (lf 1062977070778040516) (lf 125355600674856)) (node (lf 117110136348821) (lf 1035945575865442438) (lf 1859795) (lf 117110136348821)) (node (lf 1351717) (lf 6510223433) (lf 3522847) (lf 1351717)) (node (lf 15906349229) (lf 53332555767885) (lf 3539297) (lf 15906349229))) (node (node (lf 918828891648401540) (lf 851282596235411612) (lf 9076843046387410583718) (lf 136354475212896)) (node (lf 5838659591) (lf 8560226109437932765320) (lf 136905708339384) (lf 5838659591)) (node (lf 810742502202318980) (lf 6107603027) (lf 3473717) (lf 810742502202318980)) (node (lf 401449) (lf 15101304989) (lf 3342703) (lf 401449))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 1826911) (lf 3482023)) (node (lf 6493974569610265067656) (lf 2621488) (lf 128108608659625) (lf 1884262)) (node (lf 1253401) (lf 181425459019852) (lf 17249034477) (lf 1253401)) (node (lf 3154452519) (lf 14698586323) (lf 3473719) (lf 3154452519))) (node (node (lf 1006706695) (lf 1387137825643986964) (lf 1585320401457348688) (lf 117657408552976)) (node (lf 46732801122323) (lf 125908377247941) (lf 130307430383788) (lf 46732801122323)) (node (lf 1946378259) (lf 15906611405) (lf 3195139) (lf 1946378259)) (node (lf 1333091880732508196) (lf 120960574963860) (lf 3408201) (lf 1333091880732508196))) (node (node (lf 40133852209159) (lf 170427658059798) (lf 1876069) (lf 116558702215196)) (node (lf 99516339626131) (lf 127007486189767) (lf 811091) (lf 99516339626131)) (node (lf 8117414157133615890572) (lf 16040714439) (lf 3277077) (lf 8117414157133615890572)) (node (lf 1532079) (lf 6376104027) (lf 3473751) (lf 1532079))) (node (node (lf 110510650499205) (lf 4094074925) (lf 1892455) (lf 123158724870216)) (node (lf 1677910035) (lf 1477224663142137864) (lf 16712130775) (lf 1677910035)) (node (lf 55528088969221) (lf 114912858284177) (lf 3424553) (lf 55528088969221)) (node (lf 7449485359) (lf 12839352759550854397980) (lf 3539301) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 483379) (lf 6510338135) (lf 3506547)) (node (lf 1812111379) (lf 55531042054213) (lf 136904835899593) (lf 1812111379)) (node (lf 153933305790472) (lf 14631420108) (lf 17248919741) (lf 153933305790472)) (node (lf 56627600613383) (lf 1744981) (lf 3375425) (lf 56627600613383))) (node (node (lf 4764917767) (lf 103916265447573) (lf 193520556818512) (lf 92369177608216)) (node (lf 29138736029701) (lf 1026937276964839556) (lf 7449731119) (lf 29138736029701)) (node (lf 102265051635858) (lf 1695823) (lf 3293443) (lf 102265051635858)) (node (lf 92919941079177) (lf 1761367) (lf 3539273) (lf 92919941079177))) (node (node (lf 40134925950981) (lf 136901614182553) (lf 1603336999258325028) (lf 126454307012636)) (node (lf 99516339658901) (lf 127007083520135) (lf 2056439) (lf 99516339658901)) (node (lf 157236471185422) (lf 1712209) (lf 3473689) (lf 157236471185422)) (node (lf 7315234853) (lf 16846135515) (lf 3318163) (lf 7315234853))) (node (node (lf 92919001391241) (lf 103916399665309) (lf 1612345298024710182) (lf 126458065109076)) (node (lf 1677910023) (lf 128107132035271) (lf 3080313) (lf 1677910023)) (node (lf 99517413531813) (lf 123709085556881) (lf 3195179) (lf 99517413531813)) (node (lf 16040452263) (lf 121510733455517) (lf 3506535) (lf 16040452263)))) (node (node (node (lf 11074084997) (lf 12550824083) (lf 123710025195735) (lf 3424633)) (node (lf 12013707411) (lf 55531042021381) (lf 1117020816129425608) (lf 12013707411)) (node (lf 101715094462601) (lf 7315628109) (lf 140754267504828) (lf 101715094462601)) (node (lf 96218610196615) (lf 1531270608053633044) (lf 3506497) (lf 96218610196615))) (node (node (lf 13355786375) (lf 846777897163571348) (lf 1153045214564942032) (lf 117657945423896)) (node (lf 46732801187861) (lf 56630687899719) (lf 16040706222) (lf 46732801187861)) (node (lf 10478164998020038606868) (lf 5436465167) (lf 3449251) (lf 10478164998020038606868)) (node (lf 128104447385737) (lf 1540278906820018198) (lf 3342667) (lf 128104447385737))) (node (node (lf 79790579942186610048679940) (lf 136351858360472) (lf 130307766132901) (lf 116559507521576)) (node (lf 117110136316053) (lf 127008023044231) (lf 2056419) (lf 117110136316053)) (node (lf 123705863905425) (lf 53331750395977) (lf 3522845) (lf 123705863905425)) (node (lf 12684992677) (lf 53332555817045) (lf 3473761) (lf 12684992677))) (node (node (lf 95118293082253) (lf 12685058221) (lf 9076870068535266394310) (lf 136353804124246)) (node (lf 5838659603) (lf 128106595131529) (lf 141303956185273) (lf 5838659603)) (node (lf 125905424130181) (lf 1008921229322190992) (lf 3326251) (lf 125905424130181)) (node (lf 401455) (lf 123709890928797) (lf 3244399) (lf 401455)))) (node (node (node (lf 11074183301) (lf 29140480991253) (lf 123160269340878) (lf 3539321)) (node (lf 15944596496403) (lf 125907840344261) (lf 7315693613) (lf 15944596496403)) (node (lf 828750302635278484) (lf 14027432077) (lf 17249018081) (lf 828750302635278484)) (node (lf 95668787273862) (lf 121510330785941) (lf 3342661) (lf 95668787273862))) (node (node (lf 13355901063) (lf 20804157478) (lf 1859683) (lf 136349643374616)) (node (lf 83418980840616371454885892) (lf 56630687883271) (lf 202317522370640) (lf 83418980840616371454885892)) (node (lf 103914654638229) (lf 14027448519) (lf 3383707) (lf 103914654638229)) (node (lf 8560118009301034107016) (lf 999917328870719638) (lf 3490133) (lf 8560118009301034107016))) (node (node (lf 92919001325703) (lf 12550824091) (lf 1062977070778040484) (lf 136350717116456)) (node (lf 117110136283269) (lf 1646665) (lf 1859763) (lf 117110136283269)) (node (lf 29140078370853) (lf 53331750363153) (lf 3309861) (lf 29140078370853)) (node (lf 15906218125) (lf 53332555767837) (lf 3375461) (lf 15906218125))) (node (node (lf 918828892453707908) (lf 21475328048) (lf 9076870068535266164902) (lf 1835104)) (node (lf 118207768879251) (lf 1044945627757707400) (lf 140754200363192) (lf 118207768879251)) (node (lf 1026915284316102788) (lf 5704933395) (lf 3506485) (lf 1026915284316102788)) (node (lf 3288670225) (lf 14832804045) (lf 3375473) (lf 3288670225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1942345c2b70765 0x984134851b0806 0x153430c85d48d1b 0x1a46085842b0d1f) (w 0x36606c81730479 0xbf2349c37b0769 0x1ac00442fd891a 0x188c2f0469580c2)) (q (w 0x1a6620783b88d2f 0x1a6e10480b30449 0x169434ec6250b85 0x11bc26482428d3f) (w 0x14e429d85ed0b12 0x6341dc85c70b92 0x18942c146a1856e 0x42c12085490d47))) (q (q (w 0x1a9e05986a58412 0x1aa626a84df08f1 0x222355c0f30215 0x20e187807f0106) (w 0x4ee09d8095025d 0x50c0a3825d0261 0x1ab634e85488287 0x22357c4cb0769)) (q (w 0xe9c01086b18192 0x13641d346b3874a 0x82412046b58a2a 0xf1235cc0fb0d6f) (w 0xb141dfc3bf09a6 0xa8c1d443c58832 0x3b434c46bb81be 0x1af626785148d33)))) (q (q (q (w 0xe9a35fc44108d5 0x125427f46c181ae 0x1642362c24f0d87 0x18942e846c78c46) (w 0x17b430385c68d93 0x1b3635185788d97 0x174c367c6230b75 0x1b4e249845c8da3)) (q (w 0x10a436ac6c90b85 0x1b5e165847c8853 0x165c36cc5db0bb1 0x9fc363857a8db7) (w 0x14d42bd82268d8f 0x1b7e16583c28dbb 0xe92370c6230ba5 0xb341df46e3853a))) (q (q (w 0x1b9e12586c28dcb 0x8fc374c6a30b1d 0x135411b46eb850e 0x1bbe2c1823e8ddb) (w 0x146a378c209044d 0x19e2379c3d50936 0x18942ff46f589ce 0x1ba414346f78bd2)) (q (w 0x199406b86728df3 0x13c429d861c8df7 0x173c2da45d98bb2 0x1bf60e083070aea) (w 0x8da37fc4e709f5 0x1c0e0658701842a 0x13f2382c0cb0011 0xb340044707892a))))) (q (q (q (q (w 0x70429985768e13 0x1c2e27384fc8aef 0x1c362bd86230c29 0xe9a387c6f109e2) (w 0x13242274711870a 0x1c5613c85188e27 0xc3a38bc403074d 0xa1a1f7c3ef0802)) (q (w 0x1c6e21787198db6 0x1c7617f83190601 0x19a238fc6230af5 0x15fa390c655049e) (w 0x1c962df87238bb6 0x1ca61cb8727844e 0x1cae2f186070b79 0x10c2396c44f072e))) (q (q (w 0x16fa368c39b0da2 0x126c28e45bf8bb6 0x164c30c86168e5f 0xa1c399c4ef0e63) (w 0x1b9620b86e48e6b 0x198239bc6250bd1 0x140c1e94739849e 0x1cf626583968e77)) (q (w 0x10f22bac5750381 0x66c0de473f87aa 0xff438a4741891a 0x1d16190830e8e87) (w 0x1ba41414747879a 0x14fc2c182428e93 0x1ace1f786b28e97 0x1c12377c53f0ddd)))) (q (q (q (w 0x1644141470581be 0x8943a6c57b0a6a 0x9a43a8c2090e9f 0xeb23aac0ab0ea7) (w 0xe1c187829d07fe 0x8541e784e28eaf 0xa8c14e8009061e 0x1c143ab83a9074e)) (q (w 0xc0c18d83ac879f 0xe241878695053a 0xfb41874757870e 0xea41d3829d0eb3) (w 0x31400447578eae 0x1d5e3ab875b81aa 0x1baa3aec1fd0511 0xe9a375c20903fa))) (q (q (w 0x1d6c3a3c3a90e8e 0x138a3afc3850782 0x3fc1d382190a12 0x1d7e1c2875f0226) (w 0x15ec3b0c6230ac9 0x7f41118763834e 0x18642c9476582ca 0x69c14487678ace)) (q (w 0x138c28483a68ed3 0x10416387568a13 0xa84230475788e6 0x1db626582248ed7) (w 0x1aca3b7c15d034d 0x1ace02082d9070a 0x17543b8c6190b51 0x1dd621782e50ee7)))))) (q (q (q (q (q (w 0x15c43bbc6110a51 0x9dc0e447798002 0x1df630c85668ef7 0x16c2138c2710ef5) (w 0x1dde18380010eee 0x91c21786c90b05 0x8241114247881e 0x169637785a48d93)) (q (w 0xa1a3bdc4a308b9 0x117a29bc5370b26 0x1414271477f8946 0x98411b4217842e) (w 0x1e0e264823e8f03 0x7223c2c209047d 0x113a139c27304f6 0x14cc298478782ca))) (q (q (w 0x14ce04e86d08a63 0x17841c984c70895 0x17222f0c5350b76 0x1e2e2c487898bb6) (w 0x1c023c6c5d10855 0x5940d340c7818e 0x170c29f878c8e03 0x1e3e27284f88f1b)) (q (w 0x1b842bd479188e6 0x1e4e2c482448dc3 0xeca370c6e10449 0xd74218479586f6) (w 0x1e660fe82868f2f 0x14ec2b581fd0355 0x1541ae82e50b5a 0x1e2e3c582428f37)))) (q (q (q (w 0x1e7607982090772 0x15ac2d6c5db0b59 0x1e860d582e50f3f 0x10ba2a9c53d0aa5) (w 0xa3c1c947a386c6 0x190e05686428f4b 0x14a629585290001 0x5f2295c7610b75)) (q (w 0x15417147618046 0x1ea60f882868f4f 0x162a2b6c53d0ad9 0x854004458b8a7a) (w 0x1eb60cc81c88f57 0x1543d7c35d05c9 0x1ece05986f08f63 0x70229ec53d0b01))) (q (q (w 0x1dcc21845818ef2 0x1ed61ae82e08ef3 0x7023dbc35d0da1 0x16c418345718ae2) (w 0x9d413781c88b63 0x8dc0b987aa84df 0x181c3024275847a 0x13143d5c5d70c0b)) (q (w 0x14dc2b347b98862 0x1dcc17045378356 0xd7414785678862 0x1eee14782e08ee7) (w 0xac434187730cd5 0x169610485a48f7b 0x2cc332824b04e9 0x3ac08547bf813a))))) (q (q (q (q (w 0x19840cc82730f7e 0x14e42a7879b0ca6 0xac41ae87bb0b56 0x1a0c3358041030a) (w 0x14e616587bd07be 0x240e4838d042d 0x1b4210bc17702e2 0x97c0a2865307be)) (q (w 0xe2c010801d09c6 0x1efc0e4830f0556 0x141c25284a30516 0x117c230850f0a1a) (w 0x1e6c3308199042e 0x1394158866b06ba 0x11d42398041030a 0xe3c29c82d10596))) (q (q (w 0x97e1ef87b6842f 0x141e2bd86230a95 0x11cc272821709f1 0x14e634b85a6842f) (w 0x1902380c1fd0e01 0x1a5c2b24217842e 0x1ef60eb82368f6f 0x1a9a3dfc0b3044d)) (q (w 0x142c27147c181d6 0x16ae30385aa8f87 0x2cc32147c58a9e 0xd742d287ba8c87) (w 0x1ebc3e281108b4b 0x1a3c21847c780aa 0x129422f47c98222 0x1f3607582448f97)))) (q (q (q (w 0xa1c2c7853f0b06 0x1b3c2a5453f83fa 0x149429180008f9f 0x14d42dd83948a47) (w 0x14d62c882888a4b 0x14ee2e4853b0f25 0x153c2ddc6070ad1 0x1aac35683b68f27)) (q (w 0xeda3e8c37b01e6 0x1f3c08547d38f16 0x3bc08747d5872a 0x153630c854c8faf) (w 0xa1c08587d98b26 0x1a64076853a8fb7 0x14ee32081850562 0x1f7614385250b21))) (q (q (w 0x85e10b853b0cf1 0x141e0888507044d 0x19ca29dc04d0221 0xc843ac4217842e) (w 0x1d623efc3a9074e 0x841d2875987fe 0xf043ef80930012 0x10427282d1070a)) (q (w 0xd74370842e8fbf 0x194c05582690412 0xb2c168866b0d66 0x614158879d0cf2) (w 0x1b8620786788d67 0x85c35984070fbe 0x9d2359c6410cca 0x9d60cc824b04e2))))))) (q (q (q (q (q (q (w 0x1e6c33582c7079d 0x139415882750cc2 0x1043828475030a 0x85e32082170d66) (w 0x43a13ac2a908c1 0x1ace14483cf8fb2 0x42c2a887230449 0xee436a842e8e47)) (q (w 0x1e763e2810e8f37 0x13f43e2c24d0cc9 0x1f7e10b847309ca 0x21c045807906e5) (w 0x1b6c218408782a2 0x1b6e1ef8373850e 0x11723f0c35d0f35 0x1d86251877f0ec2))) (q (q (w 0x140be82ab08c1 0xc3c28184e30432 0xe2c18742198ec2 0x8663b082190eff) (w 0x15a430385870f09 0x1baa3f1c7010ec3 0x18942b146eb830a 0x19722c1c5830fcb)) (q (w 0x1bac32b87210b4a 0x70c0e3875f0432 0x13f427c824f033e 0x1394275818505a2) (w 0x11d423980410562 0x11ce3ef821b042e 0x8241ae80fb048d 0x1f7c0c286790cd6)))) (q (q (q (w 0x103c3ca424788e6 0x1e142c485db0b92 0x1d5c33986790562 0x85c3ef82470596) (w 0x93c27e4217830a 0x11ce0378660848f 0xee223ac74d0445 0x12f414443b98f1a)) (q (w 0x188c2c28784897b 0x195e03881248b4b 0x13f232ec1fb0511 0x1b3411246eb849a) (w 0xa1c37482448e43 0x15ee2d2857a8eaf 0x15a4303854f0221 0x147c33f45a58356))) (q (q (w 0x1e363c882170ebf 0x43a3c8c56d034d 0x15a62b486070a9e 0x1f9e02a87df8356) (w 0x177a3f4c3850751 0x1542d247eb8c4a 0x1fb602a81aa8b4b 0x4a6094812b0df9)) (q (w 0x1394241844308f9 0x1fc620c83bc8fdf 0x1fce1c584170779 0x13f23fac38d0785) (w 0x1b2c1db47f7891e 0x1fee1a384b68ff3 0x13f23fec4c708dd 0x186430147ff8912))))) (q (q (q (q (w 0x176c2f7846e8c33 0xedc3e985c90992 0xfe41b5843c8b93 0x1cae395844a9003) (w 0x17a22f6c6070bd9 0x181c2f145e98fca 0x139424184fc8bc7 0x1f96067823c8c0f)) (q (w 0x13142d4c6190b51 0x200e029836105ce 0x184a3fec7fd076d 0x13b41da88058d3a) (w 0x1fac2e1480786f6 0xadc14783b7089e 0xdc23e45c38882 0x202606b83a88fd7))) (q (q (w 0xb9a405c4df0469 0x137c11c436186c2 0x203e1c28808901b 0x2408c31d0879) (w 0x1cc09445318a62 0x118a039c1370272 0xadc2e4412983aa 0x19cc33c866b06f6)) (q (w 0x756220846c826f 0x185a2e4c7bd0471 0xc08246178c32 0x166c2cc4105800a) (w 0x11ba142c2850b33 0xe9a30cc2b70882 0x166c2ae47bd87ea 0x204e26b84628abb)))) (q (q (q (w 0x205600d81d902fd 0x1d0240bc4e709f1 0x13943ff474180c6 0x206607d82448fff) (w 0x2401c1ff1005 0x149c000452f8a5e 0x629680008a4f 0x702296c56f0381)) (q (w 0x16cc18341c18ae6 0x15ce2da83068adf 0x1332183c5b7060d 0x183c26645b38c1a) (w 0x15663128558899b 0x15422d9c6230b65 0x176c2ad45518bb6 0x155e2cd85568ab7))) (q (q (w 0x14b2293c6210a4d 0x18442d0452d8c42 0x62fc80008b37 0x15ba0e0c5f90381) (w 0x173c2aa456f8bf2 0x14be2e7852e8aab 0x20a2b9c5cf0ae5 0x1ccc14440838006)) (q (w 0x1ae4374827e8b43 0x59438982228b6b 0xe2415180088b6f 0xfd41d383ad0b9f) (w 0x83410585808bb7 0x172400b817e8bf3 0x1a5c2db40178472 0x3ec12045b78e3e)))))) (q (q (q (q (q (w 0x129c0ee85188c1b 0xeb419184d903bb 0x183e1fa86b5074e 0x824277870d0449) (w 0x5d410a82388c23 0x188e39882828c43 0x9a42d0462589e2 0x1a0c147866a8b43)) (q (w 0x1c4e10087348e1b 0x16d20eec1dd0a29 0x1c8435c45b584d2 0x185c26247218412) (w 0x1cc613482828c2f 0x88a399c4030a39 0x1d9c0d3481b8d8e 0x207607183c28ecf))) (q (q (w 0x207e1bf837d0eed 0xb9a410c0ad0735 0x209602a882386ba 0x209e08887cf0735) (w 0x1ee23bcc77905cd 0x113a414c49d06b6 0x274263823d02ba 0x129a415c39b0726)) (q (w 0x1a5c415482d83b6 0xc9c416482b8d9e 0x135428b8519046a 0x1cf41124517899e) (w 0x160239ec71f0d9e 0x14a20c7c189031e 0x16643cc482f81ce 0x20ce27a861f1063)))) (q (q (q (w 0x20d61aa835b060d 0x131241bc18d03a9 0x10aa41cc4310de6 0x154c305483b8816) (w 0x15cc2f984a0907b 0x28c07785308be7 0x20fe088810f0162 0x210607380a30215)) (q (w 0x20fc02580450a61 0x84412048439082 0x186a423c0e7108b 0xf5c1c948498b76) (w 0x20ee1eb883a9097 0x1a8c1ca84cb0481 0x42c2a585490d9e 0x81c120484d81d6))) (q (q (w 0x9b40e0858c909f 0x9b61ee88288383 0xab2000c0010a8d 0x3741d345478046) (w 0xbea414c4030b1b 0xffc37148518592 0x215639a868890a7 0x187a42bc09f0a5d)) (q (w 0xa3c1734285850a 0xd6c218485980aa 0x1f5e02287d690b7 0x1a1a417c0ef105d) (w 0x21761c283bd0596 0x215242fc0eb0481 0xcf4217485583fa 0x218641a83070986))))) (q (q (q (q (w 0x1632431c2570479 0xb2c1de458d870a 0x20a4329486589d2 0x219e0f182449053) (w 0x11ba000c001017d 0x78c0ea402f805e 0x2c408840bf83ce 0x178c30d41d58096)) (q (w 0xce419e846a90d3 0xbe016802e867b 0x43c435c5530c3d 0x1104225486d89e6) (w 0x28c04f83e690df 0x16c42b785290b9a 0x8ec26d8518813f 0x7960f2814e90e3))) (q (q (w 0x13d2439c3170895 0x126c28a487590d6 0x21e6011800890ef 0x21ee0b3804b0359) (w 0x42a43ec3850dbd 0x1e4c0d6487f8aa2 0x101c1df47938222 0x2202441c0e31103)) (q (w 0x1a3c08748818562 0x221e2cc8282910b 0x22262a685930505 0x6aa445c553021d) (w 0x16ac17345e98bd2 0x1edc0d4488d8a9e 0x1ede220818d089e 0x110441b833b08dd)))) (q (q (q (w 0xe14432488f831a 0x22462a987d690cb 0xab2449c2cb0601 0x22561d383a90642) (w 0x1f5c42081d50a51 0x225e14582e283ab 0x1d161d387450751 0x212a44cc58b0be1)) (q (w 0x1bbc2b1484b86fa 0x2076158881c8ddf 0x11040c685e908dd 0x226e02a866a8bd3) (w 0x7f414380eb079d 0x2b442643cf9136 0x1a3c217484d87be 0xb14187489b8222))) (q (q (w 0x20a61c28828913b 0x1b64421883b10c1 0x16542cb854d0c0a 0x7f4143826d0b26) (w 0x20a4136c6730d06 0x163c35182409053 0x14c441a84c29087 0x11fc09581270952)) (q (w 0x1a1c20382cb0296 0x62c341887b10ba 0x18141228185031a 0x16542ac86a30efa) (w 0x7f4143858f0b26 0x9b427b84e701d6 0x4ae42a83cf1052 0x1d5a35dc3850d75)))))))) (q (q (q (q (q (q (q (w 0x1741804829831a 0x1c7415782fe90bb 0x11dc0f7819e90c3 0x6417c419f88fa) (w 0xabc17c489f8602 0x7f441486869143 0xe141e180e31147 0x229e06583a8914b)) (q (w 0x229416682eb0012 0xe1427384fd0912 0x63429b48a58d76 0x215409588a49153) (w 0x228a095c26d079e 0x13e4244826d81d6 0x215427383cf0256 0xf3e1c680088257))) (q (q (w 0x12da095c12b0cf1 0xce421748a38686 0x10c2452c35105c2 0x2fc14345d98bb2) (w 0x22b615883bc9157 0x10ba457c3230559 0x64411f433d867a 0xcd4198846a9163)) (q (w 0x10ba19ec33d066b 0x2c41cd48b38822 0x1e3423c48b5852e 0x22de36c861c8f1b) (w 0x10ba45cc2a102fd 0x33c11b48bb86be 0x22fe28f84fa917b 0x230603580d30249)))) (q (q (q (w 0x772461c3f50759 0xd43f548c588aa 0x10ac36a83b48fd7 0x23261b184c4918f) (w 0x1ee2465c40f118d 0xb6a1b1c20106c6 0xf0c466c3c1068a 0x11aa467c4e7071a)) (q (w 0x10c2468c4ab056a 0x5fa3d5c4c30f56 0x22e2469c02308b2 0x167414d48b98546) (w 0x1bdc238429b8a46 0x11dc10b847888e3 0x1676207842e842f 0x1bde241844308b9))) (q (q (w 0x1c4246ac3850785 0x208246bc6ff0a22 0x110c10b4821851e 0x11ba46cc4e50906) (w 0xb2c17c46cb8d96 0x237614583a491b7 0x234a46fc3850749 0xa3c39648e18b92)) (q (w 0xa841d248e38882 0x239e1fa851c91cb 0x1132474c72b072d 0xe0446348eb8882) (w 0x23be07983b691db 0x2016477880509e1 0x13c4478c6a30c25 0x23d6104824111e7))))) (q (q (q (q (w 0xe9a47bc87f0afd 0xe4a47cc3a50042 0x85443c48fb8d9e 0x42a47ec23d046e) (w 0x1c9411248ff8156 0x232e07d88ca9203 0x240e06d82a30759 0x241612481750479)) (q (w 0x10e203dc07b0285 0xa0a0a1c41906ca 0x23ec30a4907826a 0x2dc11248fb89e2) (w 0x13cc434844e9213 0x242e27483c290d3 0x1b7a486c1db02f9 0x116c1d546df89d2))) (q (q (w 0x244615083a8921f 0x2282489c2cb05fd 0x93c38348a1913e 0x1e463c885e68e0f) (w 0x179a3a1c51f0e85 0x1ab408549158a7a 0xf041a283c2922f 0x246627383c0868b)) (q (w 0x217a48dc24d046d 0x12243c7491d8412 0xe9c19083a8923f 0x15f42f1844e9243) (w 0x1b3c2e987969247 0x210e4218282924b 0x1e12493c1fb050d 0x122438e4929831a)))) (q (q (q (w 0x1e24266492b8596 0x24b6241878e899b 0x24be1de803f0781 0xefa498c323094d) (w 0x20c42f842d385a6 0x139c1c2892e9063 0x52c2ad85889267 0x1dfa49ac0eb10be)) (q (w 0x1c741e183bf0682 0xd401e84e70602 0xf601e83c28e3b 0xc023bfc1530875) (w 0x1a7c47749379146 0x134c22a84f89273 0x8da49dc6b51186 0x20241d684e10a22))) (q (q (w 0x24fe1c28852927b 0xe144a0c0d10e2d 0x251616782fe9287 0x251e26784d9125d) (w 0x14724a4c13d0a31 0x23cc35c48119022 0xdac14f82fa91e7 0x253615083ac9297)) (q (w 0x1b94187494f81ae 0xe241d346e5878a 0xb344a586e492a3 0x24424a5c0610202) (w 0x110c23049538712 0x1cee20b873a92ab 0x1452480c901072d 0xc6418e83a509b2)))))) (q (q (q (q (q (w 0x256607986b692af 0x13f24adc15706e9 0x7f4261495d8916 0xe361c686de92bf) (w 0x139c0cf871d08f9 0x1c2a38ec4890596 0x110c38e49618496 0x2596038801692c7)) (q (w 0x188a4b3c0d10e21 0xf4a311c4f104c2 0xd0417d4947928e 0x25a608083bf00c2) (w 0x1c424b5c40f0855 0xa8446f496d81ae 0x25c61c583c092df 0x2436230890d08b9))) (q (q (w 0x3144a9497389ba 0x25d6030812292a7 0x21de22583d510ed 0x8e24bbc3f50749) (w 0xc2c20e497981ae 0x13d41008284883b 0x5d40618238850b 0x25964b2812092f7)) (q (w 0xaba0ecc1d902f9 0x25f617c889f0646 0xf3a4bfc6af0485 0x13a41df83c105ae) (w 0x26060f684b6879f 0x260e0ba82130469 0x186415b81a505c5 0x21f6274887c834b)))) (q (q (q (w 0x261605380b90a61 0x1cee1f5838b0e75 0xdae1b2836b061d 0x3cc4c3c6af0481) (w 0x8924c4c69d0d46 0xfcc37145f98bf2 0x16243c486928dc7 0x263635c80fb1317)) (q (w 0x1e8e10087190f45 0x42a4c7c6f91031 0xdec2e1487590ea 0x2226444810a8b87) (w 0x113a3fcc7f908dd 0x21ac0884991851e 0x27443a486b89e2 0x265628f86fe9327))) (q (q (w 0x8e24cbc3f512d9 0x68c12b499989c2 0x26761c289109337 0xaaa4cfc24d0dfd) (w 0x93427d49a18646 0x13f426a89789347 0x11e41a382d8934b 0x66c167847c85b3)) (q (w 0xcac0ef84a6934f 0x216e1ee885a83bf 0x47236ec6dd0ac9 0xd0421e49a980e2) (w 0x26b639283949357 0x26be2dd857d0445 0x20421c6c0ff0719 0xe143de43f987f2))))) (q (q (q (q (w 0x24661c289189023 0x255a10bc4e5042d 0x9244bd49578636 0x269612689a492f7) (w 0x2582467c007119d 0xc3420f49618922 0x134423f441b8836 0x8544bd441f88f6)) (q (w 0xbfc010886088f7 0x1fd604987f488ff 0x25ee1eb83dd060d 0x215a3c3c4410f0d) (w 0x136448748578152 0x100c28c851d10e2 0xeaa4d8c0dd04f2 0x147426c81db1262))) (q (q (w 0x37413c871510e2 0x77c0a349b38806 0x162c3c241df8a3a 0x69a4dbc18d136b) (w 0x2fe0c680bf0dde 0x44017808d0a5d 0x1a8c113844f0486 0x15942b1871f0d2e)) (q (w 0x6340b284410412 0x179c25d844c805f 0xbc0d3808d936e 0x2fc220818d0aea) (w 0xbe41b81650412 0x6340d3808d106d 0x5a4113408d8882 0x5140028130817f)))) (q (q (q (w 0x1c52098c81502fe 0x113a0a2c50307e2 0x1cdc2d585e3034a 0xdec3d285b90b7a) (w 0xc8c28e41a58882 0x202447089788977 0x35c27d84d309aa 0x1a744bf46ef849a)) (q (w 0x3a41db47158d46 0x89a40ac2b70706 0x1ab434948379246 0x96411f46938216) (w 0x79c3c1846c8d5b 0x8c22c82ac83cf 0x110415b846a8f07 0x2386079810c88d7))) (q (q (w 0x2245ec2491179 0xeda491c10101fe 0x1274225497f856e 0x3dc10882429373) (w 0x7a60f484b09377 0x2ee29185450175 0x12c607f80c3023d 0x17ca4d5c9ab0875)) (q (w 0x73625f84c3039a 0x1fce27482cb0fe5 0x26f607684130769 0x26fe29885a30585) (w 0x43c085802b0162 0x154c34e88ef1082 0xdec279861f0c26 0xda418749c181da))))))) (q (q (q (q (q (q (w 0x129428a436986de 0x3b408749c383ba 0x10bc189842a938b 0x3040668008938f) (w 0x27262b785cc8183 0x272e24a8071037d 0x1642a0c5230a81 0x27361ae84c280b3)) (q (w 0x1a4a4e7c4e50d0d 0xacc170469381e6 0xc8425d49d186a2 0x2cc05586468643) (w 0x66c16b847c8977 0x10242d849d389d2 0x9a448449d5881a 0x275e14687769213))) (q (q (w 0x276615180d50759 0xb0a4edc09d0de1 0x6aa4eec5b10b36 0x1f32424c4f31092) (w 0x139c3fb47cd831a 0x278624784fe93bf 0x11324f1c6a31251 0x154447f47918f22)) (q (w 0xadc17048ff8afe 0x195e06b865693cb 0x59410489af0359 0x1c560798714935f) (w 0x279e12184cb11dd 0x25601080950011 0x2ec1ed83e30b61 0xe144bb40bb8a52)))) (q (q (q (w 0xfd41c288f893d3 0x98c133857693d7 0xb0429885a293db 0x3f43fe42c18676) (w 0x135411a433b857e 0x1ff602a81ac8b47 0x1bf201ec0410079 0x88414449ef895a)) (q (w 0x1d263a489588443 0x1cf24acc49d0f71 0x1f644e2473d8166 0x59411147d9850e) (w 0x27ce147839693e3 0x113a4fac20f047d 0x10e20b3c167052e 0x7f426249f786e2))) (q (q (w 0x3a4078853093f3 0xa060fc828081e3 0x15d24fdc835085d 0x188c28d49fd83ee) (w 0x28061ee843093ff 0x3cc015802913cd 0x280e018853093cf 0x6560ca852d0ac1)) (q (w 0x261a296c1fb0b41 0xcea2b0c40f01f6 0x10c44b433b8326 0x261e1a782fa8b43) (w 0xa1a0e8c1d10989 0x2e42944a058402 0x5860b08574940f 0xb0c01580310355))))) (q (q (q (q (w 0x282e07688749413 0x3c429882bf076d 0xa4c4398392941b 0x15bc2e683e490e7) (w 0x6344dd877687cb 0x21d4078897a8adf 0x1b3c1bd8395081a 0x201a078c4f30c2a)) (q (w 0x1f344df45cd81e6 0x162c4e287d700aa 0x28c058861f0aa6 0x3cc1db83391416) (w 0xdec27986130d3a 0x3c08845cd8b9a 0xe5c30f855301e2 0x13cc30a86cf06f6))) (q (q (w 0x17362e6866081e3 0x1dda0c7c18f0e01 0x1dda159c2910566 0x1f3605a83db07c6) (w 0x283e0af82670451 0xe541cb83150535 0xa3415c82b28537 0xace281830e851b)) (q (w 0x6e231801b03b1 0xb8a0ecc0430355 0x1172508c2b90092 0x2943e64a1389ae) (w 0x211607b8844942b 0x5b60d381cf02d9 0x18ba0b0c52f02c1 0xc1a0e7c8330b9a)))) (q (q (q (w 0xe4c0518293141a 0x27041bd88b5072a 0x184c367869d0f4a 0x17361bd84f30c2a) (w 0x22d619c833305c1 0xeda2e6c4130b99 0x3ec40c88451406 0x121c4aa49c1860e)) (q (w 0x98c133857492ab 0x23bc19c85cc9407 0xdec27986130d3a 0x213c11d45cd8c82) (w 0x194c079817504f2 0x2b430f858b0d06 0x18543678395013a 0xdec2e6864109e6))) (q (q (w 0xae41db41cf839e 0x105420989c08573 0x184c2c5869d0827 0xa5c1bd84f30c3e) (w 0x17361bd88fb0526 0x1832427c8330cc1 0x1a0c0ba8239040e 0x187c2c5884f0492)) (q (w 0x1b3c1ca809d09e6 0xdec2e684f30c2a 0x2dc31841cf839e 0x129a2e6c6430c5a) (w 0x51c28d807700f2 0x1e607e82b880ef 0x199430f858b0d71 0x73e0e782b989e6)))))) (q (q (q (q (q (w 0x2c408789e7013d 0x18c61bd8804894f 0x3c2321c17512a9 0x3cc1e383dd094e) (w 0x154c2c586310672 0x13cc309869d0c3e 0x2854148839681e3 0xdec03c83c71382)) (q (w 0xebc370407987c6 0xa0c10781c0894f 0x13140fc88670c1a 0x2cc1f283170626) (w 0x154c30286ab015a 0x187c30d85990b16 0x18c4079833909e6 0x73c1e3864101e2))) (q (q (w 0xc4e389862a81e3 0x19fc078833982ae 0xcac03e4631894e 0x136c0b780770a36) (w 0x22f44828147047a 0x92413c80cf01b2 0xd3c14b81cc80ef 0xb0c21c839708d2)) (q (w 0x104c1db80310f9a 0x3ec40c8079108a 0x101c1bd85b10b36 0x1dc32983e3078e) (w 0x162c0e783d50cfe 0x1a7430a86cf0c3e 0x13cc30d86050c26 0x1984253863101e2)))) (q (q (q (w 0xc615c84151066 0x4442178043130d 0x1e60f4878480ef 0x130a03ec3df0ca5) (w 0x3ec40340f1895a 0x7dc39a40318062 0x73e24d8450839b 0x14c215cc29113ad)) (q (w 0x21ca161c0a30162 0xede34b86cf0882 0xb6624582d908f9 0xf1e32980ad0c81) (w 0x1aaa0b8c1710f95 0x104e1bd83970f9e 0x1e9220ac6cb11dd 0x17c0044439924a))) (q (q (w 0x129e018868888a3 0x722261c2790fc9 0x1f2c0e444a5894a 0x7ac13889831016) (w 0x22f230dc1bb037e 0x18c613781c90426 0xc0a21cc3df0871 0x1040d046cb855e)) (q (w 0x6ec11c81eb08fe 0x135403884951396 0x1b2a23fc70709ca 0x1b2e4308309067e) (w 0x112a3e6c4390c9d 0x11ae23582e10972 0x16f439b85ab0bc6 0xadc03e87a50b72))))) (q (q (q (q (w 0xdec14787cd0882 0x122c3e7c67f0cd6 0x8e426a88bf0986 0x6ec02f82d88fcb) (w 0x22fc3f287cf0332 0x203411c827109aa 0x1f9626183af047a 0xc2c18e8421086d)) (q (w 0x10860ee85150612 0x201622082b708d5 0x178c4e7866b0e1a 0x16e42de87370b56) (w 0x133c21083d5072a 0xdec1d7851f117e 0x206624586ea900f 0x178c40287cd0cf5))) (q (q (w 0x16e42de87370b56 0x1f361bd828f072e 0xe5436785d312d5 0x1f34322866707be) (w 0x130c40c809d06f6 0x1f3427287ce8f9b 0x130c3f2809d100e 0x1f3e2cc860a8f9b)) (q (w 0x1eea3e6c7cd0d05 0x110415b844f0a72 0x7b402f81bc8a73 0x66426f847905b2) (w 0xb6613c8631117a 0x1e9445a800b0175 0x16b42df879505c6 0x3f42ef85e50d3a)))) (q (q (q (w 0x238c2e1844f01ee 0xa3c1bd8441056e 0x57408386870177 0x170e25387cd0cd6) (w 0xb66245816f05b1 0x194a2f2c8bf0cfd 0xb641bd85e50872 0x1f342e1866b075e)) (q (w 0x2ec4e742d9894e 0x19ac253815d020e 0x2ee25387cd05b2 0x1a0a16cc3df1195) (w 0x143c22f40bb8176 0x186a2e1c23d101a 0x1a422845e582ea 0x2ec248847b0bca))) (q (q (w 0xd3c41c40bb894e 0x1b3c18186050ba6 0x1cb41ca828b0b7a 0x1a1c329844107be) (w 0x1a0c28f837b0cfe 0x7c404e80cf0466 0x10401f81bd12ca 0x5cc43086cb05ba)) (q (w 0x179427f847f02ba 0x1c43ff84cf09aa 0xe3c05d84950e0e 0x11aa05dc4a7075e) (w 0x171c34b85ab0bda 0x98444444518b8a 0x3cc43f446b813a 0x11fe056841288f7))))))))) (q (q (q (q (q (q (q (q (w 0x23ba30dc4e512b9 0x110415b864108a2 0xdec147861b0d0e 0x2702228c0bb094e) (w 0xaf41ed86a30d3a 0x1aac3e887d50a92 0x19aa318c0f306f6 0x2682228c68308a2)) (q (w 0x1b2e230845f0042 0x13f426884d50472 0xe3c228849102ea 0x147c3614451894e) (w 0xbf2361c4a708a2 0x26044518309055e 0x1d04167841f03da 0x1902157c0630336))) (q (q (w 0x5bc0e442fd8176 0x9bc11b823d0426 0x11ec2c4884682df 0x279c087426f8a62) (w 0xd5415e879a88f7 0xac44774795881a 0xabe24a82ae8f37 0xd8c463849d13a9)) (q (w 0x80c3ca862b12f6 0x6f416185290d0e 0x65c0128063055e 0x364063816f0012) (w 0x28c058865304f2 0xdec1c7809d015a 0x9ba0b7c4950d06 0x3640638009004a)))) (q (q (q (w 0xa5c4bd865304f2 0x1f54209840d07be 0x19fc079816f0d26 0x1b0c17e837b0d06) (w 0x11b20b7c4a708a2 0x8d20dec4ad0322 0x3cc10a862108d6 0x1b432081750012)) (q (w 0x12540b785e500c6 0x2ee05d84a708a2 0xa1a0b7c72b0725 0x2ec332426f8f9e) (w 0xabe43b83928177 0x2ee05d824b094d 0x199217ec88d021d 0x1a743cd40bb8176))) (q (q (w 0x11ae149863088a3 0x16cc1cb821f089d 0xb72227c6cf0d2e 0x179617f8303067e) (w 0x1182310c6af0449 0x1a7c170463189a2 0x6860f581a08d3f 0x26320f5c40f0d25)) (q (w 0x124427e46af881e 0xd74214868a8d87 0x1cae48b897e8853 0x1a9a292c3d50a49) (w 0xaf43bb46a781e6 0x262c30642bd857e 0x1be4120479b881e 0x1e425f47a58412))))) (q (q (q (q (w 0x178422085850c02 0xc1c24e829302de 0x5be2fe897b106a 0x23222fec2691085) (w 0x284c28a47cd8402 0x129a3eac4a3053e 0x1abc05d47e58ebe 0xd641f247e58fca)) (q (w 0xf9624584f886b3 0xaba395c37b0e55 0x1b3c34b844f0a02 0x113e12788be855f) (w 0x17ac3dd84b90d7d 0x110447482af0b4e 0x3b439542af851e 0x113c32044b98166))) (q (q (w 0x14064e7844f8cfe 0xff4395c0b70ca5 0xadc3418421055e 0x133c27f866b0922) (w 0x1904227824f0d8a 0x14041bd83af0cfe 0x2ec25387e50d5e 0x23205dc0bb0d4e)) (q (w 0x1e2c1da42af8e6e 0x5941478728889f 0x1a9e39383948a03 0xaba1b0c05306c1) (w 0x11342f385df0ada 0x27d2157c44102ca 0x3ec09b444d8d46 0x177e264872c826f)))) (q (q (q (w 0x14060b2828f0a02 0x13e2362c53d0451 0xd5404f4727891e 0x1eee0eb817c8f17) (w 0x2fe05c89ad017d 0x1f9607e818b089d 0x2e414b85df017d 0x16ec2f6808c817f)) (q (w 0x1ca046c1650b0e 0x187a039c13900ea 0xa7c3bd40758d8a 0x161e04689288273) (w 0x17022f6c6cd1251 0x1b161bd8395136e 0x19aa159c9ab0565 0x63c34346cd923e))) (q (q (w 0x15b40b2822904c6 0xe542e0853d141e 0x594353820d017e 0x1a9e357867e817f) (w 0x1a1a29ac5b70a69 0x1dee28e849b055e 0x193448f85870c9d 0x98439045878c8a)) (q (w 0xdec05f83d50ef6 0xaca05fc6830d9a 0x19040a984211002 0x2cc1d783fd0cd6) (w 0x2dc2c386a7017e 0x1a9a05fc661017e 0x15b438042b38a3e 0x21ec29583968b0f)))))) (q (q (q (q (q (w 0x14bc501452b852e 0x2fe15980be8c8b 0x206a326c1870fc5 0xdec3f2852f1406) (w 0x1934104816503fa 0x261407e87a48c9b 0x1934206840902de 0x7f405380b906f6)) (q (w 0x129628284a482df 0xa2c2dd876f0c61 0x98411289010afa 0x63410483d50a32) (w 0x13e426789cf0d8a 0x19ac0fe837b091e 0x145205fc2b3017e 0x113a202c4a3080a))) (q (q (w 0x10ec0c6840701f6 0x8241fe81530d0e 0x19fc32086530d9a 0x2dc059837b0d5e) (w 0x2fe33082b3017e 0x6f40b38161034d 0x19920dec8450676 0x15444d40bf817e)) (q (w 0x182436c859c8567 0x17cc29e8a0e8afb 0x12ac1ee83d70b96 0xdec28084290d16) (w 0x5be0b786828be7 0x28444e8898512f5 0xe4434f464d8722 0xdec21482b70d16)))) (q (q (q (w 0xc740ee442986ba 0x140449686828c9f 0xd84315469f86f6 0xc3c2db836f0b4e) (w 0x1a0c386850304c2 0x24b4210843d03be 0x194c1fe81531356 0x27405980b70c82)) (q (w 0xb7c1d7867f0d3e 0x54c21e41df8d5e 0xd3c320865306c3 0x14e405980b707aa) (w 0x1c340b28501034a 0x69616f837b0d06 0x9cc28c84a50a39 0x89407b864484e7))) (q (q (w 0xa4410486a101fa 0x171429e86cf072e 0xadc1bd83b30b96 0x77c25c868686df) (w 0x12943bf8640894b 0x9cc0f0836f080e 0x1abc33f81a507fa 0x194a0d2c1df0d0e)) (q (w 0x6960fe81a50b6a 0x172c08e856d03b1 0x101c22783b301c6 0xff421d8209031a) (w 0x2dc320865302a6 0xadc0d2809d0166 0xdec343867f03fa 0x145205bc1df0d5e))))) (q (q (q (q (w 0x2dc33041a58c9e 0x7661ae82b2816f 0x77e00182ab1219 0x257a155c2091211) (w 0x19fc46c84a90afa 0x17cc26242b38a3e 0x1a2c2e38605139a 0x1b841ae81fd06f6)) (q (w 0x140434182b30d0e 0x19fc1ae837b075e 0x1243d742b38a3e 0x103420482b9051a) (w 0x1b643268393084e 0x180c30486cf0ee2 0x29c1ae837b0c02 0x5be46c816e851b))) (q (q (w 0x5bc34386e10851 0xacc14689cd0952 0x147c1d7867f03fa 0x7dc50140b7816e) (w 0x2de05b866082df 0x1992146c9890a91 0x208a05bc0bf016e 0xff413942b38f3e)) (q (w 0xece25589ee86df 0x26f2214c2d508f9 0x92432b444f8702 0x79e0c881e6894b) (w 0x31a25cc88f0add 0x76c49840c784f2 0x146c27083ab08b6 0x8f4201823709b6)))) (q (q (q (w 0x13fa280c27901ba 0x134c1d28323118a 0x13ec26783f50a2a 0x26c44d945158a3e) (w 0x27542cd8a088a73 0x10342a782930b76 0x1a4c08587d10826 0x247a2b7c0f303fa)) (q (w 0x9343ff457d8a3e 0x166c2b786408b37 0x1a0c335857d0cfe 0xa54209456f88ce) (w 0x944dd89dd137e 0x1a8c3f7819f030a 0x103420485490562 0x190434986ab0fa2))) (q (q (w 0x19ac2be859b0cfe 0x110c24184e508ce 0x7ac31742958ade 0x19542be859b0cb6) (w 0x15447041eb852a 0x22fc2b0867e852b 0x1a7414a8641049a 0x17042dc858b0aa6)) (q (w 0x13941bd870d072e 0x1fb22b7c1eb05be 0xac43f7818503fa 0x153c34e85bb11de) (w 0x19022dac2950a92 0x15bc24185b50dd6 0x19840f584e506f6 0xa5c25c41eb816e))))))) (q (q (q (q (q (q (w 0xedc3518737057e 0x152c2a487d10826 0xdec349810b0812 0x101c34943b781e6) (w 0xff40a2836b086e 0x194c235847e8827 0x147c0fe852b0826 0x19ac1bd83b70cfe)) (q (w 0x1594292851a876f 0x136c3c881a70936 0x33c261891b02ba 0x1f72209c24d04f2) (w 0x582235c37b07be 0x26ec0d3833b02ce 0x1a7439b844d0bc6 0x16e42de858b0ada))) (q (q (w 0xf540f083950b82 0x133c28b842104e2 0x11ac33f851f117e 0x9340fe84130ca6) (w 0x1a0c22083b70c82 0x5860c6837b075e 0x26ec0d5804b0535 0xafc36786a30b76)) (q (w 0x1f442a585490a9e 0x6341bd81fd0d56 0x1bb214dc161088e 0x194a1dbc279019e) (w 0x147c33f83b705b2 0x190412689e10dd6 0x19ac0b0848f0536 0xebc09b416186f6)))) (q (q (q (w 0x6340b082df026f 0x5861c786870cc2 0x1cdc22685e30379 0x16f42c5856d0d3a) (w 0x11040c685c10b72 0x2dc0f58160837b 0x123c34141618176 0x58425341eb8cd6)) (q (w 0xa6e44c846e82c3 0xc1a16cc74b0a91 0xede4bd883512b2 0x11616180450fb1) (w 0x3cc20a84c90fa5 0x1ee42b6816c8827 0xd6c1ee855f0bba 0xafc15e852f10b6))) (q (q (w 0x160c0d3416d8826 0x17444fd44158486 0xed4463869d07ae 0x10241db444d86f6) (w 0x3cc022844d081a 0x2244161404583fa 0xdec1da844d0b96 0x1b5442d43b781e6)) (q (w 0xb0c4df830711de 0x113605180b106f6 0x1f5c0cf84510a91 0x273c221844d004a) (w 0x1024206837b0d0e 0x5b2226c661076e 0xedc204844d031a 0x7f4022868303d6))))) (q (q (q (q (w 0xdec05880a30cc2 0x19fc320821b05be 0x1160b082df017e 0x154c1c885dd0f2d) (w 0x1541ae810f05fa 0x190407986610cd6 0x1160b080450cfe 0x246c0ae82070829)) (q (w 0x2fe12682790986 0xe4c14982bd0ff1 0x6341bd8441037a 0x574130876882db) (w 0x278437585c30dda 0x10240b6868303d6 0x2d405283df118e 0x63407d80bf0ca6))) (q (q (w 0xdec330868703fa 0x166c12682df013a 0x2fe0fe88a8814b 0x58405b80a50cfd) (w 0x81c3cd40a5808a 0x194a0b6c2791236 0x7f407d816d0db6 0x274330866b06ba)) (q (w 0x11405280b70cfe 0x6b2022c68902c2 0x76c09840a58566 0x51428e88710a0a) (w 0x147c1fe874304f2 0x484082817e8263 0x135400b82390b92 0x4c41e3824d117e)))) (q (q (q (w 0x1140b0809d075e 0x133c27c4017816e 0x115c28f87430263 0xff413c88710a3a) (w 0x58404e83c70a3e 0x51600b80b7008a 0x1984343818d026d 0x1d9c1434137871e)) (q (w 0x2784303813682c3 0x147c00b8145049a 0x199200bc0b7008a 0x5c34440458e56) (w 0x1a742a6847a802f 0x2de2c785930d46 0x15da00bc0bb002d 0x5a05dc1f903ee))) (q (q (w 0x2cc08540178062 0x5160b28506826f 0x83407488f7044d 0x5b628f84f881d3) (w 0x1c5a0dec2b1112d 0x42a0fcc0c90712 0x7c1d6420d8d1e 0xbf602a886a8567)) (q (w 0x5be141816f050d 0xdee22184850ed5 0x9d21dbc3ff061d 0xa1a0bbc44302ee) (w 0x1056132826b13fa 0x1136132826b0ae9 0x23d2228c20b0449 0x1a8c35b445781e6)))))) (q (q (q (q (q (w 0x199407986ab0a92 0xd1c187446b8c82 0x1eb4153847d08f2 0x136428285030756) (w 0xd1e2438443099e 0xc3a110c2210359 0x24b430743ab854e 0x165c11044798a3e)) (q (w 0x43c2a785510b76 0xb3c2e7447f83fa 0x12241808303074e 0x12e63f58008894f) (w 0xeb400c84dd0712 0x139424484a7074e 0x115e22b8688894f 0x1e2a23fc05508fd))) (q (q (w 0x43c21789c70056 0x3b434c844f12d6 0x882227c3af0dc2 0x10ba110c5990ada) (w 0x16bc2ee87b10762 0xd740fe847f0442 0x1b64227422180aa 0x18321d8c5510f12)) (q (w 0x19fc10483b10b12 0x27422b8479015e 0xec600b867308d6 0x113e27688b70f2d) (w 0xed222bc3b10cc9 0x151405e43b58702 0x115c32040bd8a46 0x11ae10485fc88af)))) (q (q (q (w 0x11fe18c8343061d 0x141633288f30d11 0x1364283c2ad12ed 0x120c21e842112ae) (w 0x147c2be80d50232 0x11e428a816d07ea 0x93c30d442189ca 0x148e35186b88a2f)) (q (w 0x196c0fe82870b1e 0x141421086630a2e 0x27c2282c457075e 0x1cdc01745258d8e) (w 0x14ae37784fe805f 0xfb42a2c3870749 0x15be05587228acb 0x152438f869d0c41))) (q (q (w 0x15822c1c10b0a96 0x24d22b0c6a30d3a 0x160a047c211011e 0x1e7417242118156) (w 0x824134856e85cb 0x90c263829a8adf 0x934295429b8fa6 0x104c265829a8a57)) (q (w 0x160e26c83a48827 0x18622d7c9150451 0x23e428345b5831a 0x3cc209450787ea) (w 0x104a2dbc18d0827 0x12022dcc18d056e 0x676259819d05aa 0x205446883810eed))))) (q (q (q (q (w 0x24c07042d592fe 0x16f62dc86688903 0x25da283c4d90a0d 0x146445785c189b2) (w 0x8bc06f85c391ce 0x255c28345c787ea 0x5b22e7c3f5034a 0x24ec3de45e3899e)) (q (w 0x11542e045f387ea 0x178c1fa88e70a32 0x1aaa22ac3f50a32 0x214c0ee428d851a) (w 0x1834265897e83bb 0x178e22682828b83 0xa1a30cc3e10861 0x17420f9c5e303e6))) (q (q (w 0x2a404f46218ac2 0x160e2c185188153 0x196a322c19d061d 0xd6c30c464d9066) (w 0xf9e4e483e686b7 0xc3a30cc4850605 0x10aa1b6c36d06ce 0xa0a327c40907b2)) (q (w 0xc0a20ac573082a 0x195615080710926 0x105232bc4dd0271 0x284298465b86b6) (w 0x193c32d468b815e 0x13d42b086128c9f 0xc3c32b88528d1f 0x19542b282ff067e)))) (q (q (q (w 0x1d232bc2a100e2 0x18ea03ac4f104d2 0x18cc317863d0b6a 0x1136297844c8c77) (w 0x190231ec0d70c1d 0x1a3c33f46938df6 0x38c2d081208d33 0xadc2e082491186)) (q (w 0x5c33586650d26 0x184c34e861f0b16 0x168627a861d0b5a 0x168433283390949) (w 0x190434c884f11e6 0x42c42b85e28673 0x16860aa89f6894b 0x1c4c252862b0ca6))) (q (q (w 0x170420381910cd6 0x3cc19d8989048a 0x187c2a9858b0b32 0xfd430987370d3a) (w 0x64619c869909ea 0x1aaa19cc4930cad 0x644343433b813a 0x11ee23d84a48323)) (q (w 0x198a2e0c68f0c99 0x1e02326c68f11e6 0x162c3068625040e 0x35c12484ef0c3e) (w 0x7344f384a48caf 0x195c31c80f3021e 0x154c2c585990b82 0x13bc309869d0c3e)))))))) (q (q (q (q (q (q (q (w 0x14e22e0c68f0c9a 0x19342e0864b0a42 0x14122e0c68f09d6 0x269a282c1910d1e) (w 0x18e626e84d3091a 0x35c01186230475 0x27fa326c6c109c2 0x35c461864d115e)) (q (w 0x14141fa86c109b2 0x20b411d464d8b82 0x191413846638a36 0x191614e86630bb6) (w 0x138426e83870c9a 0x1b0446184d309b2 0x14141fa819101ae 0x1e64317464d8b82))) (q (q (w 0x198e27a861f0b32 0x7f43fe468f8c9a 0x8f4335866102ba 0x15b42cc828304c2) (w 0x95c34784f50c3e 0x1a3e275864d0a0a 0x14ee42b853b0a5d 0x198c04e85530d55)) (q (w 0x193427a861f0d1e 0x13741c386448d1f 0x230c26984d909c2 0x154c19d83f50f7a) (w 0x64433184f50c3e 0x1704347864d0a0a 0x141432b86408677 0x11ec32946458676)))) (q (q (q (w 0x1294000464d81e6 0x279c0268847039a 0x19ac07989c50d56 0x1664282821b002e) (w 0x1a7430f85530b16 0x73632284f50c26 0x176a27ac09d1415 0x6e22edc7bd0c72)) (q (w 0xd944c087410462 0x66c0318301083e 0x32c06f8009059e 0xcec0e6848d0bb6) (w 0x7362e081910a0a 0x136c270890f0a35 0x146c22d823a8677 0x218c19d823686cb))) (q (q (w 0x176e15484628677 0xd94004819d04e1 0xe241c382a90756 0x230c26984d909c2) (w 0xfd422180d70d82 0x95c311833a833b 0x14140ce83f509d6 0xaa60c881cd0b82)) (q (w 0x198a19dc17b0bb5 0x7340c88505033a 0x67615484f50b82 0x241d5819b0851) (w 0x230c2698389070e 0x121c0bb84430f7a 0x7b40dc42a981ae 0x1eb40e487eb0d52))))) (q (q (q (q (w 0x154c34e864c8393 0x187c30985990b16 0x78413c864109da 0x724004442984e2) (w 0x72626a82150426 0xfd41a3842906c9 0x190c0e485c10552 0x5dc0b8850502ea)) (q (w 0x734221819d090e 0x5c34941718322 0x5c404e8a0b0436 0xabc34141718a0a) (w 0x9a423a41778d0e 0x17c20cec1650323 0x63434185b50b0e 0x19ac33086650d0e))) (q (q (w 0x73629781f28393 0x8843e342138b32 0xabe28f86888553 0xd1e32f852b0c5d) (w 0x162c0f989bb0a5d 0x17c402780490b32 0x7f40c685b50bd2 0x194432f8681056e)) (q (w 0x18ea0f9c53902e2 0x14ac0b883471062 0x16dc33043478392 0xadc0e481f3068e) (w 0xb8422489f883e7 0x15b42d685ff034e 0x16d42f885ef0e6e 0xd740fe82b7031a)))) (q (q (q (w 0x5c433e86810cbe 0x1bb428883a6868f 0x934375836589a6 0x16dc320442981ae) (w 0x12641a386610852 0x7ce0e482b703e6 0x1a1a1a3c5970829 0x18fa0f9c66b03e6)) (q (w 0x197c342863d0b7a 0x11260e481f302e2 0x112428a85c70c1d 0x7cc15781f30392) (w 0x18842ce41c982e2 0x103c38d41f386ba 0x19ac330835d03fa 0x24842a342af8cfe))) (q (q (w 0x246c27088090893 0x25e227ac0d7047a 0x1b041d684e111a6 0x35c27a82770a22) (w 0x14e602a86608a0b 0x141612685050851 0x11e42e3842108ad 0x7241d7851f0a2a)) (q (w 0x7260b88689055e 0xa3c41b84cb0e59 0xe141de442182ca 0x151e3b6839488f3) (w 0x4ba2c3c48908ed 0x26e04d825d027a 0x1f3c260459d8a32 0x69437a87268983)))))) (q (q (q (q (q (w 0x146413082848b6b 0x482142c3eb0a06 0x118409d827d045a 0x14640d289c304ba) (w 0x134417482ef05e2 0x1cec2ce83c1077e 0x10dc281830b0716 0x6961f5843b02a6)) (q (w 0x18aa13ec0eb10e9 0xfac142843706e2 0xefc00382da850b 0x146412e809b025e) (w 0xc2c186895a8137 0xa141f5843b086e 0x10ec4a4873a85b7 0x9f2174c3eb0a06))) (q (q (w 0x5c31b8649015a 0x13a42ce8970815b 0x2b439d809b8136 0xa1416d837502aa) (w 0x10dc281830b061a 0x26a056c3eb0876 0xfac21d8503061a 0x5c33c82e90e76)) (q (w 0x146409e81588137 0xdc42da86770e76 0x10dc21d85030136 0x26e056801707d6) (w 0x140c2da81a50ced 0x26c0568017086e 0x26c0ab837507d6 0x10dc21d830b061a)))) (q (q (q (w 0x97409d409b87d6 0x140c1c387bd07a6 0x140c28c867307d6 0x26e04d83eb0876) (w 0x2b620c82c50779 0x221204dc4170135 0x2c085413b80aa 0xafc209413d821e)) (q (w 0x120c23b41938326 0x24820d2c4e50886 0x23c4433427d89c2 0x1602142c73509e2) (w 0x4f4087820f0052 0x154c1428241048a 0x13c430f858b108e 0x15dc2fa84a08053))) (q (q (w 0xa162418460848b 0x1f8215fc4711399 0xadc15442db856e 0x108426389f28553) (w 0xbbe071884285d3 0xc3619a82b505c1 0x94a19ac9210559 0x281a1f5c11f1352)) (q (w 0xdfc1ca443b814e 0x128620388ac88e3 0xba2137c26f1399 0x7f43c942e98166) (w 0xba439287b289a3 0x4fc2e142e982ca 0x183c2e780e1087a 0xfdc2c6450387ea))))) (q (q (q (q (w 0x112e397844a8aef 0x28e05180b10a5d 0x11f423b81ef096d 0x7be1fb83a48163) (w 0xb5223bc24b0c35 0x4a216ac69d0e6e 0x1064497412983a6 0x160620b892e83a7)) (q (w 0x22822cec0d50751 0x273a2dac489058e 0xea22dbc6f50b72 0x8f42dec9210f06) (w 0x170e2f9860e8b83 0x136419188c509f1 0xe9c1d686b509a6 0x136c28582368647))) (q (q (w 0x1bac0db81208a17 0x1a222e3c2490dea 0x19e449185c70c4a 0x171e0b98261002e) (w 0x48407186e105b5 0x12540db86870cd6 0x1454214867f0c36 0x25b433c81710d12)) (q (w 0x92428885c70ce6 0x1b9c24a84288b8f 0xffc15688088bb7 0x171c4d1832309a6) (w 0x5d40b985db09ea 0x106c1a64323849a 0x12d409089230072 0xbac17b83ed061e)))) (q (q (q (w 0x23f413e859b05e6 0x76c2e485050a36 0x8c22c81c304ee 0x142c214893d11a6) (w 0x93428a83230a56 0x9f619a880884ef 0x199433986fb04ed 0xa2c49c89e484ef)) (q (w 0x144433f83ad06ba 0x8dc33c82b70a2a 0x13ec2708379070a 0x1254335889509a6) (w 0xbae125861b0d0e 0xbac27e836509fd 0x177432742eb8496 0x42c2a885530b2e))) (q (q (w 0x3cc28a867f0f2a 0x14ec2f142f38dea 0x42c191c0e705ef 0x16642a987371156) (w 0xb5219ac5dd0ba2 0x1aac1728549009a 0x24cc33c82b701e6 0xcd41ad842f080e)) (q (w 0x19fc1ae80250882 0x13f424a866b0a2a 0x2430d868705e6 0x27406e80cb0ca6) (w 0x1a0c0b9824b05d6 0x1904332867302ea 0xea216ac68904ee 0x13ec27f84d311a6))))))) (q (q (q (q (q (q (w 0xbce28883ac85d7 0x22e427e85b70cd5 0x190433082f311a6 0x1a240eb822d0466) (w 0x75c116823305d6 0x15a40d6422d8d12 0x4f40e68000835b 0x163c2a4808f0fae)) (q (w 0x3ac2078989051a 0x114c28484f8811f 0xe140bc83a911a6 0x23c33c86f50256) (w 0x198413b86410ce6 0x23e33282310456 0x5e634385b90cd5 0x1024085865b0001))) (q (q (w 0x154436c85951376 0x15ac2dd86a30e2a 0x6b40d3804b0ac6 0x3cc0fe87950326) (w 0x1ffc1574001831a 0x198434480010d0e 0x101c0ec40018846 0x7ac004809d1266)) (q (w 0x111c0bd89df0b82 0x19e4095870b070a 0x19040ae80010e06 0xb54116808f0cc2) (w 0x19cc344866504ee 0x8c427b85c28003 0x134c3de408f8a2a 0x23c28a823102da)))) (q (q (q (w 0x1a2433280010cfe 0x1b740d440018ce6 0x6042418687031a 0x13e42e1809d003e) (w 0x57410485b70a3e 0x23e33080550436 0xeb44a680230301 0xa844b988e48353)) (q (w 0x6a400f8181091e 0x23c33583f50353 0x1982047c21b0c82 0x8a438f85910eba) (w 0x194c055826902ba 0x13420e6c4030c82 0x13420ecc711013a 0x19fc02a815d0442))) (q (q (w 0x23e3208661011e 0x15404781d90cf1 0x1a24320866102ba 0x8c159408f839a) (w 0x886150897283b3 0x7340d4808f0cd5 0x2442047c6890436 0x7f43b141a98442)) (q (w 0x9a43998652839b 0x8840ae86c88443 0x86c0be81db03ae 0x8ae0fe81a68443) (w 0x1a1c0c681cd0441 0x604330815d125a 0x1d840d341cd8436 0x69e330818d03fa))))) (q (q (q (q (w 0xa8433581fd04dd 0x1a1c46c86f70952 0x6040be81db034e 0x69e330821b02ba) (w 0x163c20187310ca5 0xe1433c860d0d46 0x35401181d90752 0x7320d3c209034e)) (q (w 0x19fc28f83f503b2 0x23e344808f034e 0xb6a0d3c24f0a29 0x194a0e6c6e101f6) (w 0x1bd44a080fb0bfa 0x19e2110c20909a6 0x6443298943039a 0x82411087070cd6))) (q (q (w 0x736127861b0d0e 0x732110c40f05b5 0x1a240d3867f02ba 0x7c1d441a7811e) (w 0xe14116c023039b 0x152402c89c48463 0x1e8c01280a1015e 0x7e4004828d0ac2)) (q (w 0x115c343822103b2 0x68c10d80ed081e 0x147c33f86410806 0x824220883683b3) (w 0x1c4404e896f0d06 0x8ce1c283a50516 0x1dc4085881d05c1 0x10bc2ee85d50aa6)))) (q (q (q (w 0x274119866b06ba 0xe141d2828b0e22 0xd240e184b68467 0xb5c3f7841f0306) (w 0x101c11986870916 0x7e40048933007a 0x19e437a83850462 0x57428f867f03b2)) (q (w 0x60e32084030436 0x76637f81b5102d 0x19ac28a82210cfd 0x14620dac495036a) (w 0x6d43a482610262 0x19e407684570d0e 0x190410d818303b2 0x69c04786890806))) (q (q (w 0x9a43a68228811f 0x194c32080ab02ba 0x19cc00081a7011e 0x1bc407588fe8003) (w 0xcc081408f8156 0xdac1e282fb0126 0x1b8c1f4889d061e 0x13c40004131870a)) (q (w 0x1dc441810a8307 0x574378869280ef 0x69e339899d013a 0x32c00482cd00ed) (w 0x4c433f89db0cca 0x14f436c81a7020e 0x60c30f861d0aa6 0x2744b782a102ba)))))) (q (q (q (q (q (w 0x7e339899d003e 0x7c33582fd0001 0x4c604e81750cc2 0x57404e870f0cc9) (w 0x4c600086410262 0x1bec06880750ca5 0x574339809d0262 0xe143de80758002)) (q (w 0x79c37e41318ce6 0x994135840b050e 0x54414186870ca6 0xd5c203862b079e) (w 0x10c4215833306be 0x16642c587370db2 0x60c30f86130c3a 0x248c1d383d5023a))) (q (q (w 0x19ac1c283a90046 0x19fc339801f00ea 0x16b441141a78262 0xea414581830c3a) (w 0x7c03a866b070a 0x10c098867f0ce6 0x2843324131834e 0x19842d881750a52)) (q (w 0x15402383570816 0x43c09e84310856 0x187c30e85530db2 0xf54335818310ea) (w 0x38c000801f074e 0x19043398075070a 0x5d429c413d8262 0x194c047866510da)))) (q (q (q (w 0x69e1d3815d07ee 0xf5409e83510bb1 0xe9c07181a70cfe 0xe14000801f0cd6) (w 0x4c4320867300ea 0xb8444084268263 0x18742d686d906ba 0xf54145866b0306)) (q (w 0xea41d38131003e 0x7e3398075070a 0xe1400f87bd0cfd 0x1fc200fc0750ce6) (w 0x248203ac4e905a2 0x4c607183851326 0x24c09789470011 0x105c1f483a70b1a))) (q (q (w 0x95c376413d870a 0xc3c4c98895015a 0x7140eb8131027a 0x248c0c0817f0c82) (w 0x8b4071838509d6 0x4ac32040ad870a 0x19fc11889230302 0x2b633083af015a)) (q (w 0x4c6343844110d1 0x203c44a828b0dbe 0x86c09586930c82 0xe141d7815d0302) (w 0x7c05686610d06 0x19cc11886730002 0x60e1c281cc827b 0xc3c004841905a5))))) (q (q (q (q (w 0xea41f983e90196 0xe140c18181074a 0x19ac02a87b68307 0xefc1e782cd0d0e) (w 0x1b8c17e866a834f 0x69c20c8417061e 0x27434980cb0012 0x1984341838502ba)) (q (w 0x8c0c0821b0516 0x2b409e867f0306 0x606339801f0002 0x22541f483c5061d) (w 0x8c0c083a71242 0x2b409e867f0306 0x7c33983850002 0xf344328130815b))) (q (q (w 0x574098413d8d06 0x6bc20f41818d06 0x12341a083490602 0x2274187818110ca) (w 0x112414e83a7027a 0x4f6145838502ba 0x1994320808f0ca5 0x2438280c50192)) (q (w 0x57427483c305ae 0x4c409e8023070a 0x2b4145868302ba 0x23e3398001003e) (w 0x248c32089930279 0x19cc011808f01c6 0x7e056801f0002 0x1b644ed80770d25)))) (q (q (w 0x187c30e85530a7a 0x214c33f889d09de 0xea404e89e90aca 0x400f838502ba) (w 0x113c33f40238ce6 0xe141d283d513d2 0x19cc00f80230cd6 0xe24453401f8002)) (w 0x19e40b886728047 0x140a000c001003e 0x147c40b848b119e 0x7e4f5825504a2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1351764),(11,712789),(13,71335072983970160288530573),(15,4624946527637881295867038689067158),(17,117111143178387),(20,66523406475286),(23,124825391359385098214801449),(24,8120885333),(30,1108003719927357575),(34,98966516178965),(44,21762140573662811898560516),(57,703177750485909449380766842897),(58,1040455223410835663),(60,13504412838869617721397),(61,544759511306622050728527675525),(62,85768417288277),(65,4422080338314117699579800034803847),(67,4543769842966944693432111093366920),(70,1400676115739484201),(74,108312298430598),(77,140752589643991),(79,230284051016056423103342886916),(81,1824004580007124998),(82,29319144656560684773179400),(84,230284051016056425302634700806),(88,9076843046387410649286),(91,1445703310819639303),(93,27448000561),(94,25388475337673277540712452),(95,6912548872),(96,86321931657350),(99,101167217746067),(108,6936804533563372576901),(116,3209972179398599802899),(120,1657381293090275375),(130,14362534021),(148,1031448572636569773),(149,8412530502476195242009),(155,1261054628464893974),(156,1044961022799618249),(157,1589810803387867158),(161,8302025743298712903840),(162,30527332525343722908581896),(176,26391030841380),(179,13134536697925339521029),(182,136905708339425),(183,27114602549),(184,14295179351),(187,1035953265868972073),(188,1035937871296798745),(199,6003848288856504240121924827627524),(200,29140413874205),(201,56630687506439),(202,30829748429675369062522886),(206,454892702778335261),(207,74357498236005667501834374),(208,126455716831366),(210,1121527164602982598),(212,574473397090807682966138028164),(214,1771072098453726347272),(222,1477290092405530632),(224,2250764014361342476316),(228,1026937826451980375),(231,1603411766250340388),(232,1657368647431487533),(233,9076811512392852299911),(234,1788082989398564889),(238,77380476854314797572440265),(239,4706086072897311389079754545365127),(242,1288081173763186710),(244,1648378493358686247),(245,136904834842696),(247,1013427028241186973),(249,6510272585),(252,14295474323),(262,194065480204308),(264,28412966764657727714304022),(265,15975065031361320501252),(267,9187550532977523703905),(268,2743307479509505013594927060671208438805921960),(277,162730472685604),(290,4021840609816753848364),(291,1121531562716111001),(303,3579051196404717559828),(310,15435374617),(311,60479649685552),(312,12685058222),(313,1153047413453602973),(314,8560320698775009263749),(318,564565040962561214757110710404),(320,21475328045),(322,9187519006130528878756),(330,10330568534579856220180),(333,3800421130838011592726),(340,31133418915280304214450201),(341,169330495365149),(348,27203967239142594794635270),(350,31133160660864922755940356),(351,33249260505570787199418406),(352,33550864658584844682444804),(353,1842018978516606982),(364,154484739457046),(370,2951807853050911178760),(372,3726625148993387438105),(375,10133930034),(379,792366252643448216266718986246),(387,224306412503116),(390,108210962383546307593183300),(393,1179769),(400,140751247286460),(401,792366252643448216266719027206),(412,1031441426146467993),(413,8707894651364685815941),(414,13209454080476299665487),(418,1108003719927685270),(419,1927590123772936221),(428,29017651170517312088907804),(432,9445746396615687774361),(433,59380138213393),(436,123709689569425),(437,123709689569481),(438,119860794826897),(439,1153047413789147293),(441,53332488618032),(445,1040457422299799716),(454,1040449724912705683),(469,1031444175731146949),(472,8523206493555462152217),(473,4095641104608263618604),(474,1540282755714834454),(475,121510666346702),(476,3579091739247999762454),(479,122060220711062),(482,1013428127551529110),(483,85772108210197),(498,1153058410315178153),(499,3431499767861163425820),(501,74960817217960544197329044),(503,121510330744989),(508,1153045213423829152),(514,1153058958929928349),(521,463918595072901145),(522,1441201364016922653),(526,123160269275341),(527,1071984270166769830),(528,30528992889953937791459348),(540,3726679198787932069917),(541,1787975784867209222),(549,107603843669563014732595268),(550,2250709958519550951428),(551,66526963793993),(552,1387141674538803220),(554,9445854487955688300732),(555,127005673848919),(565,3557007382),(568,1531274456545263635),(569,84122371432488),(570,32988906012708),(571,136904701288617),(572,1108007568553976006),(573,6937376459776095517019392062988310),(575,131406270963909),(576,6641530511650326749316),(592,1108003719926767687),(594,96724395953033138780946438),(595,75264155657681749908463764),(600,7932928713543084351635),(604,74357498236005664011919492),(605,954848886466486293),(606,175929175973948),(608,1445715960773869616),(609,828761848245624985),(614,1544801748974714930),(640,117110337872029),(641,5192861427202678329053033398419588),(643,9261292469426589368520),(650,136904298897592),(651,136904701190297),(657,27716673589),(658,3726512548007385628713),(659,216055242866692),(660,218254266122244),(662,544964694721667089),(663,222652312633348),(664,224851335888900),(665,5497566633712541106244),(666,3726548580652896616489),(667,26391030841352),(670,3547445),(671,2751774745),(672,145686498689028),(674,120960977641668),(675,102770058275970783923052564),(678,3449113),(680,3514649),(681,3547417),(682,3318043),(683,3547421),(684,3383583),(685,3514655),(686,3547423),(690,14698586308),(691,3579082725450735730756),(694,3547433),(695,29139004497942),(696,217707194990636),(697,222657145061452),(698,222105241501740),(699,1013428127954018461),(701,20737073190),(702,136904701649097),(704,9076811514592211124359),(705,1153042465181696188),(707,75264709141078651300290758),(709,3547447),(716,3547457),(718,959382182505422981),(720,8302034753246343700625),(721,1112492474403037348),(722,2693440830086247030804),(724,3023177),(725,3481929),(726,3514697),(727,1607818055877165076),(728,217709342736460),(729,1878068121400131634),(730,616563963442872296830263722185),(732,463918595274252313),(733,3481897),(734,8597142120531425009812),(735,3514709),(737,1153058408905744532),(740,828761849185280148),(742,810733705034899477),(743,9445759910163684925640),(748,66526963794000),(751,30528513261094473547677716),(752,15385071001765033975876),(754,70126184003803232857030790),(758,169881459138601),(761,9445854487955688300692),(764,762589200042650530362150666244),(770,3481969),(771,136904701681848),(776,66524480446484),(779,207265190248496),(780,8523427200731180466312),(785,1548409),(786,991292),(792,1112516666678870180),(810,8449568166842304110745),(814,175925887311889),(837,1842001386330562566),(838,75567014373941501458096181),(840,3579091739243838619668),(841,81919253839896),(842,110511187443849),(843,3416421),(845,1387155418501259289),(846,3383639),(849,3383607),(850,29138736037908),(853,153937466564628),(854,170428396429350),(856,959353042293014660),(857,270242367599198216),(859,20804182038),(861,968391031363379333),(862,140754066178268),(863,1612349146651205702),(864,990909030104211609),(865,1121531562514907305),(869,70126147164364328548991125),(871,3416405),(872,3579082728199984545812),(873,8707894651363880632489),(875,74357498236005668642955430),(876,3514721),(879,1040449725517078678),(881,1013427028241260745),(882,8302003219252859027591),(884,2629943),(885,1121531562716209305),(886,1112492474403037332),(888,169328347742228),(889,137451570831453),(890,16712130646),(892,2547760),(894,3320765255823988736044),(895,140754200223928),(896,1333121018595975206),(898,117110136283270),(900,968384434159108228),(902,125357748035653),(903,66524010545172),(904,120960709206164),(905,991249),(908,2891824),(910,9187519004480523280552),(911,3416373),(913,2213848007114865426452),(916,25692699239112873404039188),(923,3383655),(924,136901614051368),(926,15384967400829514850329),(927,1153045213624926301),(930,981901830849675412),(931,1004419828986527892),(935,32988906012692),(936,4026966036),(937,3557007380),(938,3557007385),(939,3221536790),(940,14832804046),(941,117108257235078),(943,17249017952),(946,3726512548007385571366),(952,3449161),(953,3726679202636424093766),(954,3579091732649990471688),(956,3579082725450735714312),(958,3449129),(962,20804182054),(963,13134545706772720951337),(966,75264709141079201391853767),(967,140754200363239),(970,463924093772226582),(971,193520556802121),(972,2621481),(976,24181209932205710035435528),(979,12101392913613734617113),(980,2621617),(981,495449291499372592),(986,1477234008990990404),(989,851279296895164548),(991,11363577184513824161817),(992,5704687641),(993,9482734463653951021234),(994,136901614051380),(996,3579082725447514095624),(997,1044961022799356068),(998,202317388062737),(999,3023169),(1002,9445777926761687392457),(1003,153934379556871),(1005,26389956968468),(1007,1771072099553237975048),(1011,2693440830086247030806),(1012,118211795779732),(1013,9076843046387410083975),(1015,1121523316177813670),(1017,1040455223679312073),(1018,1108003719121903763),(1019,1121531562515046584),(1021,16040648878),(1022,10920801280799883427865),(1023,136904701452472),(1025,486428896494166033),(1028,959382182505652377),(1029,1022420481855627428),(1030,1022418282630906004),(1031,968391031027835033),(1032,123709488275604),(1033,1130533264211607716),(1035,140754200363223),(1039,3136320334185749331972),(1040,102762421323924269040902169),(1041,1477234008990973960),(1042,12101501001654058950681),(1043,3394583752915957219336),(1044,56628070391830),(1045,1032498819066746063026261762116),(1047,218254736023556),(1049,991273),(1050,224306882363473),(1051,30528992813381748808515604),(1053,193520556793941),(1054,3023129),(1055,1842126184926879752),(1056,153937332346899),(1057,4026941462),(1060,544961945942671368),(1061,1531277205727518788),(1062,53332018438169),(1064,7674777890300112208007),(1066,2031657),(1068,99135643833552435346219033),(1069,193520556744781),(1070,8560226109437932347527),(1071,20804157465),(1072,70126110207819738898301060),(1074,1040453574143418569),(1079,1603340847884836932),(1084,108312969494662),(1085,10920927381589449711621),(1086,1040449725718405270),(1091,3547196),(1093,238045945315336),(1097,8560329699926614810760),(1098,8412674679794329354372),(1101,3579091732646768836616),(1102,981902929958609095),(1103,1044949476249747589),(1105,16040730798),(1106,12987985061900918005828),(1112,170431214927919),(1113,193520556703823),(1114,1477232909882040388),(1117,1585320401457192977),(1119,136905708282040),(1120,7416419879479216906373),(1123,3579091739247999860758),(1124,1657384043010195473),(1126,609136020496080754009288392838),(1127,9187514494832574906515),(1130,1108003720128938134),(1131,9187446939737914802324),(1132,1121527164602982497),(1133,8560329699926614810820),(1134,120960574963781),(1135,120960709206212),(1138,1031445275242807497),(1141,1603340847884836900),(1142,3579091739248268337174),(1146,8120606742),(1148,120960574963845),(1150,7268863942938726662278),(1153,990909029500035205),(1155,175928101806101),(1156,1387155418031472669),(1157,1040449725517054102),(1160,1031441426750709908),(1161,8560329699926145007752),(1164,1121518367436087446),(1166,20804182041),(1167,140754200355017),(1169,118207768879236),(1170,187473242849353),(1171,21475172369),(1172,170431214952489),(1173,9187518998432538239112),(1174,140754200355045),(1176,130307430326444),(1177,1121518367436087431),(1178,51680402161689),(1179,8818588612860923199624),(1183,118211795853513),(1184,117112082505881),(1185,118211795460249),(1186,8560329692229227577479),(1189,8449622213886123122823),(1190,1031445275242733716),(1191,8449599694788474871961),(1192,120960574455955),(1193,1031441426146336915),(1199,202317522141225),(1200,1121522215726522537),(1201,9187519006129790722216),(1203,990910129816969369),(1204,64987400661665223802036359),(1206,990910129817165977),(1207,1031445275377049801),(1208,1108007568822427798),(1210,7416419867933875028103),(1212,7859141737249454194841),(1213,1837521980522930254),(1214,71637415128354257066598598),(1216,16040706225),(1220,227055460081689),(1223,5838864422),(1224,13134536697925339783204),(1226,136904298913976),(1227,1013428127954018457),(1228,950360688592978068),(1229,136351858229289),(1230,1031442526463664276),(1231,1153058408234393753),(1233,1153058410314768537),(1234,9187523500931043066009),(1237,1153045214430617760),(1239,3726512548007251353608),(1242,29058572326),(1244,1603336999258398788),(1255,16712130662),(1257,8560329705974398263431),(1260,990909029500002437),(1263,1121522215726686392),(1265,227056063782953),(1269,123709488275589),(1270,224854221955118),(1273,12544240880419607224340),(1276,202317387923497),(1280,1585320400853270605),(1281,222105442885678),(1282,2621457),(1287,1387137825308483604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751910,get4 s2751910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5c13084c70895 0x1de36786970e7a 0x25c2047c35306b1 0x110c14240ad882e) (w 0x4f6151859c8263 0x60613489410ca5 0x60e1c480cb074d 0x110c4e7878d0349)) (q (w 0x1ac30c82dc834b 0x2743a841a78006 0x6d61ae8372835f 0x16d20e6c34106ed) (w 0x161c05883090686 0x4ee09d842e83af 0x10dc08a833f077d 0x1ea0ecc4191356))) (q (q (w 0x249a03dc30b07f6 0xc6c18141e78f9e 0x8b649288208443 0x1202118c00301c1) (w 0x7c2e185030192 0x7e4ca851f13d6 0x27e20aac1550879 0x62c16c42338b52)) (q (w 0x93e26587d701de 0x25c1e083d109c5 0x83421840978126 0x1340238528841b) (w 0x95e273847884ab 0x1072135c54100ad 0x121c4e942778612 0xb5c48542858886)))) (q (q (q (w 0xac42038774851b 0xab2157c3c30782 0x24c00442b384ee 0x8c2169c9331232) (w 0x2541e94231800e 0x72c1434095874a 0xa601482d58c4a 0x1c4216cc3370df9)) (q (w 0xb6e1c288f905a6 0x1fa175c3511165 0x1fe044808b02a2 0x54c00280cd00f5) (w 0x11f4176813080f7 0x110c24781b10366 0x6c196408b89ca 0x3e00782988037))) (q (q (w 0x56a066c3ff0a35 0xc7c00d40898112 0x6ce194832b064a 0x1baa0d2c4830349) (w 0x119c0d2429989ce 0xbb628f85f2834b 0x1602179c51f08a9 0x147c2e142fd8716)) (q (w 0x9f606b827c8617 0x75a074c0a101d1 0x2cc03b41d789ca 0x12cc45182f880ef) (w 0xc7e2448217058e 0x42a192c3571401 0x134023882f013e 0xf5c2d88307107e))))) (q (q (q (q (w 0x964120409f87ba 0x110c24286d684b3 0x3244a8432989d2 0x7560ea85b08657) (w 0xcb600b81710cdd 0x1992122c245097d 0x8cc42c43339346 0x46608c843c8467)) (q (w 0x90a19ac0510fbd 0x177c3944243811a 0xe1c1f488e4866f 0xd5e042815a86a7) (w 0x84a1acc10112e9 0x10c43bc85dd0092 0x6d60fe81b48427 0x93c1988167103d))) (q (q (w 0x27cc42c87a7098e 0xf8c36786970b56 0x444413854b0a9e 0x43a0b3c055051e) (w 0xb3c42e424f81d6 0xd6e24488da8663 0x626256818908d9 0x4c205bc0f3016d)) (q (w 0x6140ae87ef037a 0x1dc43be81ab0ffa 0xb4c44a41ab80aa 0x6ac30141bd870a) (w 0xd7446c84a912be 0xad42b341ab83fa 0x95441f435186a2 0xbac42083070b62)))) (q (q (q (w 0x27a1afc83b064a 0x3ac014409f914a 0x139412688be8053 0xbf40e9830e86cb) (w 0x47c037825283a7 0x36c358406f823a 0x8240c6824286e7 0x12c41ac80088487)) (q (w 0x23f43f443599182 0xb1420c834c86f3 0xc60188672869b 0xcb433a438b8cf2) (w 0x7f42608288865b 0x147c04d428986ba 0x9e406c80088137 0x22063c24b018e))) (q (q (w 0x94206cc9030656 0x86c128432b8256 0xf3e20187108783 0x75e24482cb03ad) (w 0x38c09d84a105c9 0xd7409dc055055e 0xf460958664855f 0xcde21084c7066d)) (q (w 0x1a0c33582e90c81 0x46c12842e98cc2 0xcda08dc0370e0a 0x15e219bc28f02ca) (w 0x5c33c43f78a46 0x71c259821887f7 0x77a0e3c4430386 0x1fec25b819f0612)))))) (q (q (q (q (q (w 0x120c0d281c70886 0x67e1fd838f09ca 0x1d5c0f484af1405 0x474071826f0a4a) (w 0x10ec29781510bee 0x27405380450c56 0x10c029804f0092 0x82410d80a5066e)) (q (w 0x26ba024c1fd02ca 0xfe4315826100a6 0x7641b0830f06d2 0x147c04d83fd02a6) (w 0xda439f41c7932a 0x16fc315839902ae 0x26bc2bf84c700a6 0x1141348909106e))) (q (q (w 0x26c28f81c70ca6 0x5940fe80490cfe 0x67c341870d05d2 0x19ac1fd84670346) (w 0x27a022c2090436 0x18242a987710db2 0x1902024c60b0c06 0x198428b809f8f82)) (q (w 0x12425f4045808a 0x1261ae828f0da2 0x5520cfc5170c81 0x59c329415587fa) (w 0x5520b3c107078e 0x200c119862b069e 0xff413c851d0936 0x24b4341870d02ce)))) (q (q (q (w 0x199423b86610a3e 0x19020aac66b008a 0x114332815506ca 0xdfc027821282ab) (w 0xd741ef84390ef2 0x4940a8862a82cf 0x574052804300a6 0x59c32984c3019e)) (q (w 0x1984341870d03fa 0x199412685170c0e 0x19ac0aa867f008a 0x2960d5867e80a7) (w 0x14c320812b0cd6 0x11433283fb075e 0x1b420b3c1550cfe 0x12a404e80490de6))) (q (q (w 0x135c26f841f046e 0x274c16b86830e1a 0x31c13c82850336 0x92c33583fb06ba) (w 0x198424580450cca 0x19040aa867f02ce 0x294330404980a6 0x11433283fb12c2)) (q (w 0x14c32081550cd6 0x1141168682808b 0x1904024865307be 0x19ac0aa867f00a6) (w 0xd3c4be851a808b 0x10ac217826107aa 0x154c38f85dd0d36 0x38c20381370a96))))) (q (q (q (q (w 0x135c26e86df077a 0x12241c784e503ae 0x11423b86650596 0x19fa024c19f07f6) (w 0x12602280490afa 0xcaa029c57d0089 0x51a052c661020e 0xc3c329826107e2)) (q (w 0xd0400e819108ea 0x227c489820902ca 0x45408b866504ee 0x190412689230226) (w 0xef4029867f014a 0x1ffc38e84dd0dbe 0x139434180490cc2 0x1141658489075e))) (q (q (w 0x66449b401d87f6 0x1fdc4b183290116 0x1224165801d034a 0x7627283fb008a) (w 0x66c0dc8981083d 0xf3438887f50012 0xc041518341061e 0x139424489131256)) (q (w 0x7433988650002 0xd243a340458596 0x6c4004841f0fea 0xb2c022806300da) (w 0x122427e8865070a 0x11600e867309ca 0x91c02284570cf1 0x116272848908ee)))) (q (q (q (w 0x60c1d380c504a1 0xfdc33c40498712 0x5940c0838d0446 0x198433282510412) (w 0x7ec35940538712 0x144411d408b80a2 0x12402982150196 0x41bd8683008a)) (q (w 0x247c272848909fa 0x22024c01d0ce6 0x20da029c06700ba 0x27e2033c20902ca) (w 0x146c24d86ab107a 0x1994349822f0256 0xfb41d3809d00ce 0xe1c33f84d7087e))) (q (q (w 0xdb41b8828b0162 0xcc417f834f06ce 0x139424484fd059e 0x19cc000837b0d06) (w 0x2960228661003a 0xa8c181856506d9 0x19cc24480a50012 0x942052c049003a)) (q (w 0x2c64ec83ad01be 0x2c418d8565061d 0xbfc16782c70012 0x8240ce40c78606) (w 0x137c11d86650227 0x144423f8653042e 0xe8c33f83ed0806 0x41bd8683086a))))))) (q (q (q (q (q (q (w 0x2416783010cc2 0x13f402280c70546 0x1224024891f09ca 0xcd208ac01d0ce6) (w 0x274033869301e6 0x137421f8185074e 0x219410b841f0cf2 0x1a0c1bb83410686)) (q (w 0x19840fd800106f6 0xb3c180829d0516 0x11406382a30012 0x122402484e509fa) (w 0x19fc08a801d0ce6 0x19e2be80a50c56 0x29621a854506d5 0xe9405884dd0971))) (q (q (w 0x2c6272848909fa 0xea401a80150011 0xc7c1a184dd083e 0x19fc058831b06ee) (w 0x247c17882f5014a 0x14c00e86730912 0x56022804900ce 0xd611d82610115)) (q (w 0x1384320825101e6 0x46c00483a900d6 0xd6c17c8679059e 0x139424484fd0002) (w 0x114330801d0ce6 0x12403380530c56 0xe8c01a406b802a 0x11412886610002)))) (q (q (q (w 0x12243f584df09fa 0x3cc029862b09ca 0x1904019887d0cf2 0x1ac151800900c2) (w 0x19c024801d0ce6 0x19fc24d88c8806b 0x153c302857d0a36 0x129c04e822f0212)) (q (w 0x21f433c80f3006a 0xcc320825109ae 0xa8c00480610fd6 0x18ac0fd801500d6) (w 0x124033804300a6 0x122427e80450cc2 0x5600e867309ca 0x19fc00a88250cd5))) (q (q (w 0x44401ac54f0b56 0x7410d869300aa 0x11604e80150cd6 0x9440a286070d05) (w 0x54335810700aa 0x12633282090346 0x117c254849b0511 0x1a0c2218483034a)) (q (w 0x60406886530226 0x11433280490c82 0x19ac00e86730002 0x11604e867f002a) (w 0x42c073852f02dd 0x13402385990aa6 0x101c217889b0bba 0xec41ae867905b6))))) (q (q (q (q (w 0x11dc12386650c82 0xe8402286610916 0x7433984e5013a 0x19fc14580150cd6) (w 0x12623b8456808b 0x91c02287110cf2 0x7433984e50916 0x6600c84b8809b)) (q (w 0x18aa026c04d0cc1 0xd2c401820500fe 0x6423f849b0966 0x117c15387cb0756) (w 0x72424181a504ea 0xe9c26e8389070e 0xa2c00084e508ae 0x19cc02287110cf2))) (q (q (w 0x68c00a866b003a 0x26641d34019809a 0x10241da4053849a 0x3cc01a810e80cf) (w 0x64029864100aa 0x1143888679009a 0x19ac00e80010ce6 0x1aca00cc28b002a)) (q (w 0x8ec02a80f304c2 0x14c33c84e10c82 0x19ac0008711074e 0x11dc33081fd002a) (w 0x72201ac01d0ce6 0x16ac17182b10fde 0xa542d2854f030a 0x1540fe801d0ce6)))) (q (q (q (w 0x11633080150cd6 0x21ec13f81270899 0x15642dd85970296 0x15242a78551030e) (w 0x38c34181090fce 0xbf414684070756 0x11433c82db00ea 0x243298055004a)) (q (w 0xe8401080dd0d26 0x19840fe8035013a 0x139410d84770306 0x6414580150cd6) (w 0x7a010c01d0ce6 0xc6428a851f0232 0x1d420b83ab061e 0x8400c801505b6))) (q (q (w 0x8600e86730742 0x5b201ac1a30391 0x8433c80350906 0x19cc00c801509ca) (w 0x122c0b64021803a 0x6427280210cc2 0x7433980190616 0x101c38c842c8033)) (q (w 0xfb43a282d104ae 0xf5400a866b06ba 0x19cc00c83a3073a 0x1d12010c1fd003a) (w 0x19fa022c3e900ea 0xe741d180450042 0x8600e86730032 0x198424582470205)))))) (q (q (q (q (q (w 0xfb43a28021068a 0x2254001800509ca 0x641ce80150746 0x122002c01d0ce6) (w 0x724272848b048e 0x19cc00a80050cf2 0x143422f4005803a 0x400284430906)) (q (w 0xcca002c019003a 0xd7409d86410226 0x72433f86530cf2 0x1a0c330830b0806) (w 0x143c7892d0916 0xe7400a866b09ca 0x7433980190746 0x6639c8640800b))) (q (q (w 0x19ca010c1c90cf1 0xf943304035806a 0x4c400a84e5006a 0xd600e8001000a) (w 0x19fc00483f303a5 0x944095802301be 0x198433c8385020e 0x248c14680088047)) (q (w 0x1904022c0c501aa 0x1bfc46f848b0046 0x19e41c287e9102e 0x4c433984e5006a) (w 0x8e00e8001000a 0x1a4201ac3850089 0x2741c2828d01c6 0x10cc33f840707aa)))) (q (q (q (w 0xd4320802311be 0x7433980050fd2 0x24c1a283b68047 0x6f41e680230012) (w 0x4098801509ca 0x143f488df070a 0xeda011c01d0ce6 0xe141a28919079a)) (q (w 0x114071856e808b 0x37c33280db0ca6 0x1fa401a86410046 0x74339800511be) (w 0x41c024402389ca 0x19cc0e480230cf2 0x7400080050262 0xd600a80230cf2))) (q (q (w 0x8c33985170041 0x5400280010262 0x1601a8641003a 0x10f200ac373079d) (w 0x199200ec3f50b9e 0x100c324402186f2 0x10241ec88ec8047 0x1524483810a806b)) (q (w 0x78c0ca40458b1e 0x13613181948093 0x2472029c2630e9d 0x92c332406b8b16) (w 0x22e47281dc80ff 0x8aa052c6e91409 0xc0d440b1831a 0x134c34a86eb0bca))))) (q (q (q (q (w 0xa8424780050752 0x100c481400392a6 0xa5c0b48836818f 0x3761d588de81b7) (w 0x199206fc2c512d1 0x33c33241098aee 0x44610a8664819f 0x1992089c2350cc9)) (q (w 0x8dc33241158472 0x35e06b8664822f 0x199208cc23b0cc9 0x86c070411b847a) (w 0x30e061866481c3 0x1992065c0cb0cc9 0x8bc33240d381a6 0x4ae1248664824f))) (q (q (w 0x1992098c1730cc9 0x5ec332413782ea 0x51610d82528277 0x19920a3c21b02f9) (w 0x1b04332414b84f2 0x59e404866482ab 0x19920b4c80f0cc9 0x9c433241738b92)) (q (w 0x5ee405866482eb 0x19920bec80d0cc9 0x230433241919056 0x6664a78664832b) (w 0x19920cec8fd0cc9 0x265c332419f933e 0x6a64bc8664834b 0x19920d5c6bb0cc9)))) (q (q (q (w 0x269433241b192da 0x71e2d18664837b 0x19920e4c21b0b99 0x130c33241d78dda) (w 0x77e280866483bb 0x12020f4c33b0cc9 0x86c1f541fb8436 0x84e14c8664840b)) (q (w 0x199210ac27d0cc9 0x86c3dd41838306 0x7e10d801e842f 0x6a0d9c21b0365) (w 0x86c118401b8436 0x88e4cc86648433 0x1ba115c3590cc9 0x14337406f8436))) (q (q (w 0xbc2b1421b8ce2 0x8b60fe8828805f 0x137406a821708c5 0x1b8a06ac3a5075a) (w 0x1fcc3434217870a 0xe1403a8686845f 0x1d4117830e80eb 0xc3a03ac3850dc6)) (q (w 0x23e40fd83c5012a 0x25610b8385099e 0x40c056889d0785 0x24c428d40ad83a6) (w 0x40e09781c504ba 0x70c0f6808302b1 0xdac0a1834d096a 0xe408183d3061e)))))))) (q (q (q (q (q (q (q (w 0x2437283bb0066 0x2b426788f9074a 0x1d4233896f070a 0x2544b84039842e) (w 0x24c1e2830f082e 0xe410b80070306 0x2408086e4800f 0xe610b89d9018a)) (q (w 0x247203ac8f50c7d 0x168447a8629014a 0x1b9407180750776 0x1c08484e7042e) (w 0x32448180090072 0x3240568039000e 0x85c1c28039000e 0x1e1fa8385074e))) (q (q (w 0x151a01cc4d50229 0x8a03ac71f0d9e 0xe4199402384d2 0x15ec48440838f8a) (w 0x16f2049c18d0412 0x45a04ac08309a6 0x34448840a58222 0x4140a28120815b)) (q (w 0x123c164875b0012 0x195415082fb0606 0x3161c289530d2a 0x4ec0f485130231) (w 0x1d6c004894d018a 0xbec26e84e10592 0x31615089530d2a 0xe1c18783ff0331)))) (q (q (q (w 0x4a404440c9818a 0xc9c08e8463028e 0x69c1cf840107e6 0xe1416e803b007e) (w 0xa8417d8303090a 0xc3c06481b30d2a 0x13744a98387018a 0x128c00d403b8caa)) (q (w 0x31418780c90076 0xe1c26e82a10caa 0xee19f830e8037 0x58c26481890bf1) (w 0xfe114822502be 0xea044c1f501e1 0x124c36982ff063a 0x1a541c384dd0542))) (q (q (w 0xea062c01b12a6 0xee26e82ff0272 0x1d6418e80d50199 0x3261c384d9061e) (w 0x189a066c0d50a35 0x5c432c86490a5a 0x19744f1858e81ab 0x1a1431484d90d1a)) (q (w 0x100c1c280d50cbe 0x185a066c4d9019a 0x196431384ef03fe 0x79c26240d582e2) (w 0x35432f862903fe 0x3241b380cd0936 0xa8401d848f090a 0x6c1a78695070a))))) (q (q (q (q (w 0xee0628953070e 0x1a1433c818d131d 0x32632f862903fe 0xf541a785d90cfd) (w 0xcfc17f84850192 0xc6c001830f06ce 0x31401d819901ae 0xe1434a801b06d6)) (q (w 0xe4a982a1070e 0xcb432c8023007d 0x1cdc30f853d02e2 0x1d6200dc4ef0c26) (w 0x6a011c2fb0592 0x2144187401b804a 0xa841a983f306d6 0x254c004806111ca))) (q (q (w 0x214201dc003027a 0x27400d403f86ce 0x31624289448037 0x6c064c0df0eb1) (w 0x31448881670672 0x4f44a9800900c2 0x6e150800311ca 0xc472833f0eb1)) (q (w 0x2241348072819b 0x17742eb85570c0a 0xd9c314840f085a 0x194432f8759065e) (w 0xbfc247867d0d0a 0x2740b3834f019a 0x18406283d51222 0xec064801b0cf2)))) (q (q (q (w 0x239409e89530012 0xce41508003015a 0x254c00480610046 0xc472813d0542) (w 0x6e02e803e8007 0x26740d580cb0011 0x7f407988288047 0xfe01585308077)) (q (w 0x114202ec0fb08d5 0xb435b406184c6 0x123c109402d8f0a 0x2261ae808e80e7) (w 0x150c45a88bb00ad 0x29c21d85270b62 0x208c1ee82e10056 0x1a22015c35d1096))) (q (q (w 0x5c339405782e2 0x1ac30f408f8cf2 0x73c28d406b89e6 0x14641908506815b) (w 0xfa062c3f50b06 0x2e17382e10016 0x198201fc1bf0cc1 0x138408b40c9826e)) (q (w 0x30c0888114819b 0x29606180a481ab 0x48401b80cd0785 0x136c08b40c38202) (w 0x37e3618660819b 0x1e8202fc05f0cc1 0x3fc46740f1831a 0x6ec33040fb800a)))))) (q (q (q (q (q (w 0x4161c680088207 0x27b437e88351165 0xa3c03b410984ce 0x25e04c809680ef) (w 0x7a04cc0b901b5 0x12443304007800e 0x36e24a8660803f 0x198208bc4930cc1)) (q (w 0x80c3304119891a 0x1c60388660823b 0x1982034c0690cc1 0x16c330406580ca) (w 0x18e031866080b7 0x1982094c1310cc1 0x66c330412f832e 0x1b603686608263))) (q (q (w 0x198209bc1b70cc1 0x1fc330412b8256 0x4e60dc866080ff 0x51a09dc1a302fd) (w 0x68c24c413d8346 0x5160d183c08287 0x117423081db0279 0x3960728254828f)) (q (w 0x139c0acc73909f9 0x58e03882fe82bf 0x2bc086800d044d 0x28c238852e821b) (w 0x7f437c89288147 0x10bc0f282d882cf 0x15640a7883b0fb6 0x42c2a985dd0a92)))) (q (q (q (w 0x60e133828082ff 0x1ce2091c4730245 0x1427d84f90286 0x57e00f815e8313) (w 0x18e03680630011 0x56a036c055017d 0x2fe090811f08e6 0x23520adc8cd11a9)) (q (w 0x13f20cbc2cd0066 0x13fa0ccc0db00fe 0x1f1419980d7012a 0x34c094811a812b) (w 0x556288815481a7 0x51a0cdc0db09f9 0xe140ad414789ba 0xcc01b88d482b7))) (q (q (w 0xde03481248067 0x49601f81a10205 0x4600980110de1 0x1a409b80d50011) (w 0x51c1d2401380be 0x5ba09bc48f0542 0x1a400441478ae6 0x2ec183405f80be)) (q (w 0xae1c8802a8177 0x2e05383910015 0x14c415c800d1045 0x68e0e581d08343) (w 0x6861eb81a112f5 0x341be808905cd 0x44387839b072e 0x1b3c30f853d0172))))) (q (q (q (q (w 0x13bc30e85ad0c2a 0x2261aa88b28023 0x187c2cc885b028e 0x51e30e86d91076) (w 0xa20d3c2931371 0x13b430f80298b32 0x40c02081248357 0xb416a804c8083)) (q (w 0x1e14143862503c6 0x13c430f858b0b32 0x58c1528104809b 0xca409882cb0232) (w 0x4c61d98244820b 0x216c044883b03a9 0x5ee0bd86ca82c7 0x20ec19282eb0ae5))) (q (q (w 0x144406180208367 0x22010c1b101ae 0x17e202dc05b00ca 0xc8c25240659406) (w 0x9a44a1864a8187 0x534048812c836f 0x19ca040c081029e 0x2463cb807d80fa)) (q (w 0x5fa029c20b00a5 0x15c4208889b01ca 0xf741eb81f70176 0x1b641af40e586ba) (w 0x4b62c985970a9a 0x4b4143818301c9 0x4c2072c0b300a6 0x1a1c1d982b50d7e)))) (q (q (q (w 0xa0c0fb857304c6 0x1814143818302de 0x17442eb85990e6e 0x1d3a098c0050bba) (w 0x2c45880530212 0x164c35187710d0e 0x2240b7897b0b1e 0xf741eb81310366)) (q (w 0x2e002820906ba 0x1b3c3b886d90055 0x2e42c885930b2e 0x21c2ae80808057) (w 0x104423985dd0aaa 0x18a40848575065e 0x7c410081f70176 0x20613381330846))) (q (q (w 0x6cc04485fb00f1 0x165c1d986a30db2 0x204143826f0b1e 0xb7c029874f04ce) (w 0x98c04040538412 0x14c01582870506 0x2c31f83dd07ae 0x13f2005c0e505be)) (q (w 0x139c33580db0032 0x2c3e086890033 0xae06d81588017 0x19ca029c4410131) (w 0x108c13b40798016 0x10bc0f887188103 0x400f835d0272 0x237c04082ad0cd6))))))) (q (q (q (q (q (q (w 0xf416d840711f2 0x2062738033070a 0x8240f886f910bd 0x36c00c80010272) (w 0xe1401e808105be 0x5400cc4e70066 0xf54005868900f2 0x25a019c07d0017)) (q (w 0x24fc4b7830f088a 0x864070815b068a 0xaca01ec38503f6 0xf40af87390336) (w 0xb6c46f871111f2 0x142738033070a 0x108c1ea800b0d12 0x5942d787868017))) (q (q (w 0x1e613d813c8067 0x99c131856d031d 0x7f43c385350bce 0x2e0b3800a8103) (w 0x1a24043c0050d0d 0xf2005c00b0113 0x141c2871111f2 0x51437f403d89ce)) (q (w 0x1c33f40978ebe 0x2ee0a28994800f 0x25e04b89670ce5 0x139c00f816d0cfd) (w 0x3863398007800e 0x1ce44b389950cd9 0x2c1ea809701c2 0xce0198682812f)))) (q (q (q (w 0x204a070c00b0cfd 0x101418c83f900f2 0xc3c0c4807b0946 0x54c1b081d906d6) (w 0x26c4ca84e70176 0x1ce404f40798a3e 0xf54070899500f2 0x12ec3a94079812e)) (q (w 0xf601e86470c6a 0x1ee0e487530c95 0xc342d840978176 0x1c8c2d385eb105e) (w 0x82422080770132 0x19ac1ed83e304d2 0x190434386830e1a 0x5b400f80db0ca6))) (q (q (w 0x72427380050a3e 0xf404b83d500f6 0xf603c800b07aa 0x1c4404e81b70ea1) (w 0xeac01940778cda 0x106420b828b013a 0x9a416d88df0e22 0x1432986730d0e)) (q (w 0x1ce44ca403380ee 0xce03b803300f7 0x1432980930d0d 0xf4019867f00f6) (w 0x1a2400583d500f2 0xce0ab81228017 0x37201ec6d902c5 0xbda03bc4170832))))) (q (q (q (q (w 0x3bc07385990aa6 0xa7c11087d480f3 0x3d42944093822e 0x29c135409781f2) (w 0x1de410082bb0172 0xd743d587730da2 0x5ac3df4099851e 0x28c0d184cb0abe)) (q (w 0x1b3c03a8605072a 0x174c2eb80470a7a 0x1f2414782910bba 0x11e1ae86d10f2e) (w 0x1ed203ac01f09f1 0xd14158875911ba 0x1754071877111aa 0xe141ae8797041a))) (q (q (w 0x194c1e786728137 0x19cc273809a813f 0x27a04dc6890016 0x26e04d809d0156) (w 0x2c04d80b3008d 0x19ac00581b50c82 0x26e3e08672808f 0x1a240238641000e)) (q (w 0xfd403b82d2800f 0x2ec344407793d6 0x1e02380070cfe 0x82417781af0241) (w 0x60407d805f0e72 0x11e3448007070a 0x1dcc2ee84691369 0x1a0c33984310132)))) (q (q (q (w 0x14005835d0d0e 0x1a24003815f020e 0x1a2403d867f008e 0x21a003c66b000e) (w 0x1a24003800b82ce 0x542018018800f 0x19041c787550ca6 0x19fc320809b0d12)) (q (w 0x1a2406d84e702da 0x1ab40174015800e 0x63424f87010eca 0x663418177011a) (w 0x5144ef82090d0e 0x540038689000a 0x2c273802a802b 0x1e3448007002a))) (q (q (w 0x162005c2090031 0x43408787cd0142 0x154c29e86010216 0xc5443785e70d2e) (w 0x561218209062e 0xf2c1e484cd00cd 0x5c104801507ce 0x3cc2b784410326)) (q (w 0x177402c888a802b 0x20d424e843106c6 0x2bc050868b060e 0x9a410840198d4a) (w 0x10bc25e88ea8057 0x1744085821f043a 0x16642a986970b66 0x19c2e585c50d3a)))))) (q (q (q (q (q (w 0x11041f383cb0792 0x432015c02b0f2a 0x177415e85530a7a 0x10ac26583810706) (w 0xae01583b9118e 0xbe104818d0535 0x3c2023c1f30cd1 0x17433c4059856e)) (q (w 0x22a02ec653000e 0x36c27c84cf09a6 0x159400d830e80bf 0x9cc08e81388037) (w 0x7cc33c4067803e 0x1ee33f866b000e 0xa8423084dd0749 0x1024182802a8117))) (q (q (w 0x22c34180150032 0x5c00080f30f2a 0x36401280db05be 0x1c33c867f0806) (w 0x174043807b0d12 0x134c27e40158d12 0x36c32087391282 0x17433c81f30cd6)) (q (w 0x1c00a867f0d12 0x3c188801a802b 0x14c4040859f0516 0x6b4028804b0c56) (w 0x7f4341816501d2 0x36409b80250552 0x100c00b866b018e 0x17407680870552)))) (q (q (q (w 0x5434480070cf2 0x664818136801f 0xba007c00f0cfd 0x14005401b856e) (w 0x17433584030032 0x2e34480150112 0x2f42978a0f00c9 0x17b415f804f095a)) (q (w 0x63407e805901ee 0x6c1ae82b703fa 0x17409980890016 0x19fc00a8679002e) (w 0x23a005c007001e 0x72005c00b000e 0x19a007c0c5027e 0x7bc1ba845b00b6))) (q (q (w 0x1af44d5843d080a 0x4fc09784cf09a6 0x3c179836f00ea 0x7e428f83fd00be) (w 0x512007c30b06e6 0x1454185800f01a2 0x1a24003800b011e 0x2e035800780ba)) (q (w 0x3e1d781710715 0x190200ac04d000d 0xdac449400b8016 0x6e41980068033) (w 0x1fcc03881190031 0x19e40b880068033 0x7633c80070062 0xe140058181110d))))) (q (q (q (q (w 0x1c00e84ef0c3e 0x1c0a384ee8057 0x14ba017c02b0ce6 0x252c501868300a6) (w 0x81404e80c10c22 0x54c003820909d6 0x274030404b8016 0x18ac04b806f0ae2)) (q (w 0x19ac38981830022 0xb407180f50096 0x22c42cc84eb0482 0x54c2c580150412) (w 0xac33982ab0ca6 0x2c277861f0a7a 0x1c00e802f0cfe 0xc34140078036))) (q (q (w 0x6c41ea844f0cd6 0x694223867f000e 0x139c010400b800e 0x1a24003819f0f8a) (w 0x5c433c400b8016 0xc02340118016 0x55408d40158cf2 0x1f1404a80010446)) (q (w 0xc06b838f002a 0xbb43444003800e 0x1c06b80030cfe 0xe320800b0022) (w 0x1fc06f400b8356 0x65c17f4011800e 0xa8401182cd091e 0x4200ac00709ce)))) (q (q (q (w 0x241c3cb401189ce 0x154436c858f0216 0x3ac42f85890d46 0x2e00586888037) (w 0x1dc408401d8022 0xabc00a866a8047 0x19ea015c38509ce 0xac011866700da)) (q (w 0xc0058005002a 0xf841a34015803a 0x3cc355820d0aa2 0x6140218102803b) (w 0xbca011c41305ca 0x1c1768515024e 0xa84318819a8057 0x1c00f807f0192))) (q (q (w 0x14343803b0cd6 0x7c1ae8022805b 0x3cc2dc80c900fe 0xc0168007056e) (w 0x19fc00580150cf2 0x14343800b0056 0x32c08a40038016 0x8b2005c0070222)) (q (w 0x1a4092401581d6 0x4ac32040238012 0x2140e6402b800e 0xfc0808301077e) (w 0x8ac04980230082 0x354082811700e2 0x113a011c0070192 0x1a24001866b00fa))))))))) (q (q (q (q (q (q (w 0xac06481dd0046 0x1c21185210cf2 0x11b2011c8330c82 0x1324006846f0582) (w 0x1cdc3be823f0162 0x164c07c80f50d46 0xa1c41485370b1e 0x1a22006c18d03fa)) (q (w 0xc01840238046 0x19ca011c6890046 0x6ac011402d8006 0xbe2a8803c8047) (w 0x46a011c0230d11 0xc6003800302f6 0x5f414583df0a65 0x52c22f84650c5a))) (q (q (w 0x18cc1ae80310a1e 0x1fc00f815f00ea 0x5c33c84e70192 0x1cc320403b800e) (w 0x684218403d800e 0x3e407a87710db2 0x8b425585930b2e 0x7f4137828702c2)) (q (w 0x7ac343818d06ba 0xf401d86410426 0x1422380170cf2 0xee003802d0046) (w 0x32403f801f0061 0x3410d401f800e 0xebc16f84eb0006 0xc600389df00fe)))) (q (q (q (w 0xc401785970f31 0xbe00389df00fe 0xbc018c003011d 0x7a017c0230076) (w 0x8c01780070296 0x16642a980c2807b 0x17740f080788083 0xd740488175041a)) (q (w 0x19ac03e83c70ca6 0xb401e8007020e 0xec0178023003e 0x21c01d80150006) (w 0x1c0a540158046 0x8e0038112803f 0x5a2016c0070235 0x1c0b9402f800e))) (q (q (w 0xf600381748077 0x702021c0070321 0x1c1e84047800e 0x13600381948097) (w 0x67a027c0070339 0x1c0d44051800e 0x16600381b080a7 0x71a02dc0070379)) (q (w 0x1c0eb405d800e 0x18600381dc80bf 0x84a032c0070d25 0x1c10a4067800e) (w 0x1ae003822280d3 0x77a036c0070455 0x1c199406f800e 0x1d600387c480e7))))) (q (q (q (q (w 0x35a03bc007019d 0x1c0414079800e 0xe6003803880f7 0x4aa03ec00700fd) (w 0x1c052407f800e 0x20e00380cc8103 0x4a042c0070251 0x1c0694013800e)) (q (w 0x2260038198810f 0x2652003c0070041 0x1f44ca402180ea 0x1fc01983128117) (w 0x188c04340338c82 0x1fc33c80331246 0x13c430f80290c82 0x5c34480150cfe))) (q (q (w 0x23a014c0030ce6 0x19fa001c0030022 0xc0144011802a 0x5634488330007) (w 0x5400880210c81 0x44002826c8023 0xe0188003002a 0x210a008c07f017d)) (q (w 0x21e41308053040e 0x38c08080ff009e 0x1fc01780790022 0xd140a0805e8023) (w 0x50401b4015823e 0x40407f804f0012 0x1e41c283ef002a 0x4403f802f00b2)))) (q (q (q (w 0x20438488608023 0xc038807f010e 0x5741ea80ac802b 0x7c03080430106) (w 0xfa014c69700ee 0x72c023402f86ae 0xa4c24e85e08063 0xde27380888067)) (q (w 0x1384035803b0275 0xee00189d9074e 0x10e1c98135072d 0x1902023c0030d05) (w 0x2042008c6790022 0xe3c008867900ca 0x20ec20a401180ae 0x54433f8653067a))) (q (q (w 0x1ea401f404f82ae 0x19ac24b899102ba 0x18ac239804f00da 0x23c2208713034e) (w 0x187c2cc864100fe 0x184c39b86150d2e 0x19cc277861d0db2 0xc0088467008e)) (q (w 0x174c019881e8023 0xd4421880b50576 0xf7c21c825f0ee6 0x1a22019c35d051e) (w 0xb0a008c1ab0022 0x42c0a48307004e 0x104420581a7049e 0x24d434b85510ab6)))))) (q (q (q (q (q (w 0x96412d85850b12 0xc2013c0eb041e 0xa0c143802703ee 0x9e220812d109a) (w 0xaa008c0110d11 0x188c016402b8356 0xc6015800100ca 0x214026801f005d)) (q (w 0xb2c1808861002a 0xc00c80710232 0x8fc0128048802b 0x10c04084cb0012) (w 0xa1c16a826104ca 0x98404340098506 0xa432982830012 0x18542cc858b0d9e))) (q (q (w 0x5438684f30c3e 0x443438031071e 0x190401586790d06 0x1a2400781ab0006) (w 0x3cc4c480448013 0x154c34e847a801f 0x17742e885990b16 0x2dc054401181e6)) (q (w 0x10942068415003a 0x3cc01a83e1001e 0xe3c000805a801f 0x66045867e802b) (w 0x19400ec6530066 0x14343812100ee 0x1f403380130d06 0x2401b866b0c82)))) (q (q (q (w 0x7c00e40138006 0x248c04380070ce6 0x14401b866b0026 0x1a1c03e86790dea) (w 0x19043418009000a 0x144447c40078006 0xb403980db00d2 0x19400a806b0072)) (q (w 0x2403e86730002 0x1c00b80030c82 0x174097803c800f 0x66c03181250206) (w 0x1f4005800501b6 0x3c00887968017 0x235c01e867903c2 0x19fc0378653005a))) (q (q (w 0x6c32940118a2a 0x1f428a867f00de 0x832009c0070012 0x8a007c0f3001e) (w 0xe1437f82070f86 0x3c33c86f50026 0x19ac1ae8011013a 0x1bc33f86530016)) (q (w 0x14222807d0a2a 0x400180070012 0xdc335400b8ce6 0x3e004800b07f6) (w 0x1434380270d05 0x3c004800b000e 0x641fd40078006 0x1e003800b0012))))) (q (q (q (w 0xc00385b90095 0x2e41980068013 0xec016851100f5 0x4320806500ea) (w 0x1a1c0c6853f000e 0x19ac0058689000a 0x1a000c673000e 0x54320400f90aa)) (q (w 0xb7c00780050286 0x4600380030002 0x2c33e81f30095 0x1a1a005c003000e) (w 0x2c002867f0012 0x2633980010022 0x102005c0110ce5 0x194c30f818b030e))) (q (q (w 0x1a2403784ed1092 0x41c4cd805503fa 0x19cc000800b000e 0x50c37a816c8023) (w 0xb7c0018007000a 0x2600880090002 0x24003800502f1 0x416f80110016)) (q (w 0xb7c00686868003 0x190400280670286 0x1c1d7867f0096 0x1902001c00f0006) (w 0x1a1c0c680210a7e 0x3c0018007000a 0x107f6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h31 h32 h44 h52 h56 h58 h59 h62 h63 h64 h79 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3980 u63 63) u79 79) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u126 := (R (R (R Z4167 u62 62) u63 63) u127 127)
  have good : Claims4 f s2751910 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u56 (R u32 Z1202 32) 56),Z2373,Z3827⟩,⟨Z300,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2646,Z4145⟩,⟨Z547,(R Z1869 u108 108),Z3105,Z547⟩,⟨(R Z933 u81 81),(R u57 Z2076 57),Z3570,(R Z933 u81 81)⟩⟩,⟨⟨(R u65 Z70 65),Z1305,(R (R Z2434 u79 79) u127 127),Z3868⟩,⟨Z462,Z1752,(R (R Z2778 u53 53) u62 62),Z462⟩,⟨(R Z615 u108 108),(R u101 Z1936 101),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z615 u108 108)⟩,⟨(R (R Z988 u81 81) u91 91),Z2152,Z3645,(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u57 Z2490 57),(R (R Z3939 u63 63) u127 127)⟩,⟨Z486,(R Z1787 u33 33),(R (R u56 Z2883 56) u64 64),Z486⟩,⟨Z713,(R u101 Z1986 101),Z3351,Z713⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2219 u108 108),Z3715,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z176,Z1500,(R Z2591 u122 122),(R (R Z4033 u63 63) u127 127)⟩,⟨Z506,(R (R Z1839 u44 44) u52 52),(R u121 Z2944 121),Z506⟩,⟨Z896,(R u56 Z2030 56),Z3500,Z896⟩,⟨Z1129,Z2344,Z3776,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 (R u27 Z1239 27) 57),Z2383,Z3831⟩,⟨Z402,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2681,(R (R Z4166 u63 63) u127 127)⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 Z1889 101),(R u126 Z3187 126),(R (R Z586 u16 16) u28 28)⟩,⟨Z943,(R u121 Z2100 121),Z3578,Z943⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1314 u28 28) u58 58),(R (R Z2457 u16 16) u44 44),Z3915⟩,⟨Z470,Z1758,Z2806,Z470⟩,⟨(R u15 Z621 15),(R u101 Z1940 101),Z3321,(R u15 Z621 15)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2167 u108 108) u122 122),Z3654,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z151,Z1434,Z2560,Z3951⟩,⟨Z492,Z1798,(R u57 Z2927 57),Z492⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u101 Z1998 101),Z3432,(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2281 37),Z3722,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z181,(R u32 Z1512 32),Z2613,Z4111⟩,⟨Z516,Z1845,(R u121 Z3039 121),Z516⟩,⟨Z903,Z2046,Z3512,Z903⟩,⟨(R u21 Z1142 21),Z2356,Z3784,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 (R u27 Z1251 27) 57),(R u15 Z2391 15),Z3854⟩,⟨(R u1 Z417 1),Z1727,Z2688,(R u1 Z417 1)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1905,(R u126 Z3200 126),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u27 Z954 27),Z2135,Z3615,(R u27 Z954 27)⟩⟩,⟨⟨(R u1 Z104 1),Z1328,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3923⟩,⟨Z474,Z1765,(R (R Z2832 u53 53) u63 63),Z474⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1959 37),Z3327,(R (R Z670 u69 69) u79 79)⟩,⟨Z1023,Z2188,Z3665,Z1023⟩⟩,⟨⟨Z158,(R (R Z1441 u91 91) u96 96),(R (R Z2567 u52 52) u58 58),Z3958⟩,⟨Z498,Z1808,(R u121 Z2936 121),Z498⟩,⟨Z814,Z2016,Z3437,Z814⟩,⟨(R u21 Z1085 21),(R u101 Z2316 101),Z3758,(R u21 Z1085 21)⟩⟩,⟨⟨Z187,(R u126 Z1533 126),(R (R Z2619 u52 52) u59 59),Z4121⟩,⟨Z521,Z1851,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z521⟩,⟨Z922,Z2055,Z3521,Z922⟩,⟨Z1182,(R u126 Z2365 126),Z3792,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1282 u81 81) u91 91),Z2413,Z3861⟩,⟨(R u65 Z441 65),(R Z1734 u33 33),(R Z2696 u120 120),(R u65 Z441 65)⟩,⟨Z603,(R u101 Z1932 101),(R u126 (R Z3207 u122 122) 126),Z603⟩,⟨Z969,(R Z2142 u58 58),Z3619,Z969⟩⟩,⟨⟨(R u65 Z125 65),(R Z1338 u122 122),(R Z2483 u108 108),Z3931⟩,⟨Z479,Z1774,(R u56 Z2862 56),Z479⟩,⟨(R Z697 u16 16),(R u37 Z1969 37),Z3335,(R Z697 u16 16)⟩,⟨Z1038,(R (R Z2195 u44 44) u59 59),Z3707,Z1038⟩⟩,⟨⟨Z164,(R u21 Z1452 21),Z2583,Z4024⟩,⟨Z502,(R Z1813 u97 97),(R u121 Z2940 121),Z502⟩,⟨(R (R Z824 u79 79) u96 96),(R u56 Z2023 56),Z3460,(R (R Z824 u79 79) u96 96)⟩,⟨(R u85 Z1108 85),Z2333,Z3762,(R u85 Z1108 85)⟩⟩,⟨⟨Z288,(R u126 Z1545 126),Z2642,(R (R Z4132 u63 63) u127 127)⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z1865 u108 108),(R (R Z3099 u108 108) u122 122),(R u27 (R u15 Z529 15) 27)⟩,⟨Z927,Z2064,Z3563,Z927⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u126 Z2369 126),Z3823,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1214,(R u126 Z2374 126),Z3828⟩,⟨Z333,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2675,(R (R Z4147 u63 63) u127 127)⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1870 u108 108),(R u126 (R u121 Z3137 121) 126),(R (R Z559 u79 79) u91 91)⟩,⟨(R Z934 u81 81),(R u57 Z2080 57),Z3572,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1310 u28 28) u58 58),Z2435,Z3875⟩,⟨Z463,Z1753,(R u126 Z2796 126),Z463⟩,⟨(R Z616 u108 108),(R u101 Z1937 101),Z3317,(R Z616 u108 108)⟩,⟨Z989,Z2161,Z3651,Z989⟩⟩,⟨⟨Z141,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u121 Z2516 121),Z3944⟩,⟨Z488,(R Z1788 u33 33),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z488⟩,⟨Z719,(R u101 Z1987 101),Z3352,Z719⟩,⟨(R u85 Z1060 85),(R Z2220 u108 108),Z3716,(R u85 Z1060 85)⟩⟩,⟨⟨Z177,(R u32 Z1501 32),(R Z2592 u122 122),Z4041⟩,⟨Z512,(R (R Z1842 u44 44) u52 52),(R (R u121 Z2945 121) u122 122),Z512⟩,⟨Z897,(R u56 Z2031 56),Z3508,Z897⟩,⟨(R u21 Z1130 21),Z2347,Z3780,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1242 57),(R u15 Z2386 15),Z3832⟩,⟨Z404,Z1712,Z2682,Z404⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1891 101),(R u126 Z3188 126),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u27 Z944 27),(R u121 Z2102 121),Z3579,(R u27 Z944 27)⟩⟩,⟨⟨(R u1 Z92 1),Z1316,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z3917 u63 63) u127 127)⟩,⟨Z471,(R Z1760 u97 97),(R u56 Z2812 56),Z471⟩,⟨(R u15 Z622 15),(R u101 Z1941 101),Z3322,(R u15 Z622 15)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2168 u122 122),Z3656,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z155,Z1435,(R (R Z2562 u52 52) u58 58),Z3952⟩,⟨Z495,Z1799,(R u57 Z2928 57),Z495⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u101 Z2000 101),Z3433,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u21 Z1078 21),(R u37 Z2284 37),Z3724,(R u21 Z1078 21)⟩⟩,⟨⟨Z182,(R u32 Z1514 32),(R (R Z2615 u52 52) u59 59),(R (R Z4113 u63 63) u127 127)⟩,⟨(R u27 (R u15 Z518 15) 27),Z1847,Z3052,(R u27 (R u15 Z518 15) 27)⟩,⟨(R Z906 u17 17),Z2048,Z3514,(R Z906 u17 17)⟩,⟨(R u85 Z1156 85),(R u126 Z2358 126),Z3786,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1268 121),(R u15 Z2395 15),Z3858⟩,⟨(R u65 Z434 65),Z1729,Z2689,(R u65 Z434 65)⟩,⟨Z594,(R u37 Z1907 37),(R u126 Z3204 126),Z594⟩,⟨(R u27 Z956 27),(R (R Z2138 u44 44) u58 58),Z3616,(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z116 65),Z1331,Z2464,Z3928⟩,⟨Z475,Z1770,Z2851,Z475⟩,⟨Z671,(R u37 Z1960 37),Z3328,Z671⟩,⟨Z1029,(R (R Z2191 u44 44) u59 59),Z3666,Z1029⟩⟩,⟨⟨Z160,(R (R Z1442 u91 91) u96 96),Z2577,(R (R Z3960 u63 63) u127 127)⟩,⟨Z499,Z1809,(R u121 Z2937 121),Z499⟩,⟨Z816,(R u56 Z2017 56),Z3439,Z816⟩,⟨(R u85 Z1103 85),Z2325,Z3759,(R u85 Z1103 85)⟩⟩,⟨⟨Z261,(R u126 Z1536 126),Z2630,(R (R Z4123 u63 63) u127 127)⟩,⟨(R u27 Z522 27),Z1856,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u27 Z522 27)⟩,⟨Z923,(R Z2058 u120 120),Z3522,Z923⟩,⟨(R u32 Z1187 32),Z2366,Z3816,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1288,(R (R Z2431 u79 79) u127 127),Z3862⟩,⟨(R u65 Z443 65),(R Z1735 u33 33),Z2753,(R u65 Z443 65)⟩,⟨Z605,(R u101 Z1933 101),(R u126 (R Z3209 u122 122) 126),Z605⟩,⟨Z972,(R (R Z2143 u44 44) u58 58),Z3620,Z972⟩⟩,⟨⟨(R u65 Z127 65),(R Z1339 u122 122),(R Z2484 u108 108),Z3932⟩,⟨Z480,Z1775,(R u56 Z2863 56),Z480⟩,⟨Z698,(R u37 Z1970 37),Z3337,Z698⟩,⟨Z1039,Z2215,Z3708,Z1039⟩⟩,⟨⟨Z173,(R u21 Z1455 21),Z2586,Z4025⟩,⟨Z503,(R Z1814 u97 97),(R u121 Z2941 121),Z503⟩,⟨(R (R Z827 u79 79) u96 96),(R u56 Z2025 56),Z3465,(R (R Z827 u79 79) u96 96)⟩,⟨(R u85 Z1109 85),Z2336,Z3763,(R u85 Z1109 85)⟩⟩,⟨⟨Z291,(R u126 Z1546 126),Z2643,Z4134⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z1866 u108 108),(R (R Z3101 u108 108) u122 122),(R u27 (R u15 Z531 15) 27)⟩,⟨Z929,(R u57 Z2067 57),Z3564,Z929⟩,⟨(R u32 Z1199 32),Z2370,Z3824,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1230 u96 96) u120 120),(R u126 Z2375 126),Z3829⟩,⟨Z399,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2676,Z4151⟩,⟨(R (R Z564 u79 79) u91 91),(R u37 Z1875 37),(R u126 (R u121 Z3138 121) 126),(R (R Z564 u79 79) u91 91)⟩,⟨Z936,(R u121 Z2093 121),Z3574,Z936⟩⟩,⟨⟨Z88,(R (R Z1311 u28 28) u58 58),Z2437,Z3881⟩,⟨Z466,Z1754,(R u126 Z2797 126),Z466⟩,⟨(R Z617 u108 108),(R u101 Z1938 101),Z3318,(R Z617 u108 108)⟩,⟨Z992,(R (R Z2164 u108 108) u122 122),Z3652,Z992⟩⟩,⟨⟨Z149,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3949⟩,⟨Z489,Z1796,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z489⟩,⟨Z722,(R u101 Z1995 101),Z3412,Z722⟩,⟨(R u85 Z1062 85),(R Z2221 u108 108),Z3718,(R u85 Z1062 85)⟩⟩,⟨⟨Z179,(R u32 Z1503 32),(R Z2593 u122 122),(R (R Z4049 u63 63) u127 127)⟩,⟨(R u15 Z513 15),(R (R Z1843 u44 44) u52 52),(R u121 Z3027 121),(R u15 Z513 15)⟩,⟨Z898,Z2042,Z3509,Z898⟩,⟨(R u21 Z1132 21),(R Z2353 u62 62),Z3782,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1245 57),Z2387,Z3835⟩,⟨(R u1 Z408 1),Z1723,Z2683,(R u1 Z408 1)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1895 101),(R u126 Z3198 126),(R (R Z589 u28 28) u44 44)⟩,⟨(R u27 Z945 27),(R u121 Z2106 121),Z3602,(R u27 Z945 27)⟩⟩,⟨⟨(R u1 Z102 1),Z1325,(R (R Z2459 u16 16) u64 64),Z3918⟩,⟨Z472,(R Z1761 u97 97),(R u56 Z2813 56),Z472⟩,⟨(R Z643 u5 5),Z1957,Z3323,(R Z643 u5 5)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2169 u108 108) u122 122),Z3658,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z156,Z1436,(R (R Z2563 u52 52) u58 58),Z3953⟩,⟨Z496,Z1800,(R (R (R u57 Z2929 57) u58 58) u59 59),Z496⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z2009,Z3434,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u21 Z1080 21),(R u101 Z2304 101),Z3746,(R u21 Z1080 21)⟩⟩,⟨⟨Z183,(R Z1525 u62 62),(R (R Z2616 u52 52) u59 59),Z4115⟩,⟨(R u15 Z519 15),Z1848,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u15 Z519 15)⟩,⟨(R Z908 u17 17),Z2050,Z3515,(R Z908 u17 17)⟩,⟨(R u85 Z1159 85),(R u126 Z2361 126),Z3789,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1271 121),(R u15 Z2400 15),Z3859⟩,⟨(R u65 Z437 65),Z1730,Z2693,(R u65 Z437 65)⟩,⟨Z597,(R u37 Z1910 37),(R u126 (R Z3205 u122 122) 126),Z597⟩,⟨(R Z959 u17 17),(R (R Z2140 u44 44) u58 58),Z3617,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1336 u122 122),Z2475,Z3929⟩,⟨Z477,Z1771,(R (R (R Z2854 u117 117) u120 120) u127 127),Z477⟩,⟨Z690,(R u37 Z1961 37),Z3331,Z690⟩,⟨Z1030,(R (R Z2193 u44 44) u59 59),Z3668,Z1030⟩⟩,⟨⟨Z161,(R (R Z1443 u91 91) u96 96),Z2579,Z4022⟩,⟨Z500,Z1810,(R u121 Z2938 121),Z500⟩,⟨Z818,(R u56 Z2019 56),Z3447,Z818⟩,⟨(R u85 Z1106 85),Z2329,Z3760,(R u85 Z1106 85)⟩⟩,⟨⟨Z262,Z1543,Z2636,Z4126⟩,⟨(R u27 (R u15 Z524 15) 27),Z1857,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u27 (R u15 Z524 15) 27)⟩,⟨Z924,(R Z2060 u120 120),Z3524,Z924⟩,⟨(R u56 Z1189 56),(R u126 Z2367 126),Z3817,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1294,(R (R Z2432 u79 79) u127 127),Z3863⟩,⟨Z459,Z1749,(R u56 Z2765 56),Z459⟩,⟨(R Z613 u108 108),(R u101 Z1934 101),(R u126 (R Z3210 u122 122) 126),(R Z613 u108 108)⟩,⟨Z981,Z2148,Z3632,Z981⟩⟩,⟨⟨(R u65 Z128 65),(R Z1340 u122 122),(R Z2487 u108 108),Z3933⟩,⟨Z481,Z1782,(R u56 Z2875 56),Z481⟩,⟨Z700,(R u37 Z1972 37),Z3339,Z700⟩,⟨Z1040,(R Z2217 u108 108),Z3712,Z1040⟩⟩,⟨⟨Z174,(R u85 Z1481 85),(R Z2588 u122 122),Z4026⟩,⟨Z504,(R Z1817 u97 97),(R u121 Z2942 121),Z504⟩,⟨Z883,(R u56 Z2028 56),Z3467,Z883⟩,⟨(R u85 Z1111 85),Z2340,Z3764,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1547 u96 96),Z2644,Z4138⟩,⟨(R u27 Z532 27),Z1867,(R (R Z3102 u108 108) u122 122),(R u27 Z532 27)⟩,⟨(R Z930 u81 81),(R u57 Z2070 57),Z3568,(R Z930 u81 81)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u126 Z2371 126),Z3825,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,Z2382,Z3830⟩,⟨Z400,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2677,(R (R Z4153 u63 63) u127 127)⟩,⟨Z565,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u126 Z3186 126),Z565⟩,⟨(R u27 Z941 27),(R u121 Z2096 121),Z3577,(R u27 Z941 27)⟩⟩,⟨⟨(R u1 Z89 1),(R (R Z1312 u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3908⟩,⟨Z469,Z1755,(R (R Z2802 u117 117) u120 120),Z469⟩,⟨(R u15 Z619 15),(R u101 Z1939 101),Z3319,(R u15 Z619 15)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2166 u108 108) u122 122),Z3653,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z150,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2541,Z3950⟩,⟨Z491,Z1797,(R u57 Z2926 57),Z491⟩,⟨Z723,(R u101 Z1996 101),Z3417,Z723⟩,⟨(R u85 Z1066 85),(R u37 Z2278 37),Z3721,(R u85 Z1066 85)⟩⟩,⟨⟨Z180,(R u32 Z1511 32),Z2594,Z4105⟩,⟨(R u27 Z515 27),(R (R Z1844 u44 44) u52 52),(R u121 Z3028 121),(R u27 Z515 27)⟩,⟨Z899,Z2044,Z3510,Z899⟩,⟨(R u21 Z1133 21),(R Z2354 u62 62),Z3783,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 (R u27 Z1248 27) 57),(R u15 Z2389 15),Z3840⟩,⟨(R u1 Z411 1),Z1726,Z2687,(R u1 Z411 1)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u126 Z3199 126),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z946,Z2117,Z3614,Z946⟩⟩,⟨⟨(R u1 Z103 1),Z1326,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3922⟩,⟨Z473,(R Z1763 u97 97),(R u56 Z2816 56),Z473⟩,⟨(R (R Z665 u69 69) u79 79),Z1958,Z3325,(R (R Z665 u69 69) u79 79)⟩,⟨Z1018,Z2170,Z3660,Z1018⟩⟩,⟨⟨Z157,Z1440,(R (R Z2565 u52 52) u58 58),Z3954⟩,⟨Z497,Z1801,(R u121 Z2935 121),Z497⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z2011,Z3436,(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R u21 Z1083 21),(R u101 Z2310 101),Z3756,(R u21 Z1083 21)⟩⟩,⟨⟨Z184,Z1532,(R (R Z2618 u52 52) u59 59),Z4117⟩,⟨(R u27 Z520 27),Z1850,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u27 Z520 27)⟩,⟨Z920,Z2052,Z3519,Z920⟩,⟨(R u85 Z1168 85),Z2362,Z3791,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1280 121),Z2409,Z3860⟩,⟨(R u65 Z440 65),Z1732,(R Z2694 u120 120),(R u65 Z440 65)⟩,⟨Z599,(R u37 Z1913 37),(R u126 (R Z3206 u122 122) 126),Z599⟩,⟨Z968,(R (R Z2141 u44 44) u58 58),Z3618,Z968⟩⟩,⟨⟨(R u65 Z118 65),(R Z1337 u122 122),(R Z2482 u108 108),Z3930⟩,⟨Z478,Z1773,(R (R (R Z2856 u117 117) u120 120) u127 127),Z478⟩,⟨(R Z694 u16 16),(R u37 Z1962 37),Z3333,(R Z694 u16 16)⟩,⟨Z1031,(R (R Z2194 u44 44) u59 59),Z3670,Z1031⟩⟩,⟨⟨Z162,(R (R Z1445 u91 91) u96 96),Z2580,Z4023⟩,⟨Z501,Z1811,(R u121 Z2939 121),Z501⟩,⟨Z821,Z2022,Z3458,Z821⟩,⟨(R u85 Z1107 85),Z2330,Z3761,(R u85 Z1107 85)⟩⟩,⟨⟨Z287,(R u126 Z1544 126),Z2641,Z4130⟩,⟨(R u27 Z528 27),Z1860,Z3096,(R u27 Z528 27)⟩,⟨Z925,(R Z2061 u120 120),Z3525,Z925⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2368,Z3821,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1296,(R (R Z2433 u79 79) u127 127),Z3864⟩,⟨Z460,Z1750,(R u56 Z2766 56),Z460⟩,⟨(R Z614 u108 108),(R u101 Z1935 101),(R u126 Z3302 126),(R Z614 u108 108)⟩,⟨(R (R Z983 u81 81) u91 91),Z2150,Z3641,(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2488,Z3937⟩,⟨Z484,Z1785,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z484⟩,⟨Z709,(R u101 Z1985 101),Z3341,Z709⟩,⟨Z1041,(R Z2218 u108 108),Z3713,Z1041⟩⟩,⟨⟨Z175,(R u85 Z1490 85),(R Z2589 u122 122),Z4031⟩,⟨Z505,Z1818,(R u121 Z2943 121),Z505⟩,⟨Z894,Z2029,Z3495,Z894⟩,⟨(R u85 Z1112 85),Z2342,Z3775,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2645,(R (R Z4140 u63 63) u127 127)⟩,⟨Z542,(R Z1868 u108 108),(R (R Z3104 u108 108) u122 122),Z542⟩,⟨(R Z932 u81 81),(R u57 Z2074 57),Z3569,(R Z932 u81 81)⟩,⟨(R u56 Z1201 56),(R u126 Z2372 126),Z3826,(R u56 Z1201 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
