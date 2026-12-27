import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s2676025 : Store4 := (node (node (node (node (node (lf 155653) (lf 16040452263) (lf 16980353243) (lf 3228003)) (node (lf 87420906365063) (lf 3355754518) (lf 909419) (lf 117660629778496)) (node (lf 981886983952621714) (lf 9445602264933327044768) (lf 2056437) (lf 981886983952621714)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 3227907) (lf 88859811084653856798556166))) (node (node (lf 1409392645) (lf 62125695639569) (lf 1843297) (lf 14228258832)) (node (lf 7674638247921714299016) (lf 68723570860085) (lf 110016824868412175078228012) (lf 15436636262)) (node (lf 855771900802154638) (lf 15369543813) (lf 16980549845) (lf 855771900802154638)) (node (lf 101716705222821) (lf 12396716465226540220432) (lf 3293473) (lf 101716705222821))) (node (node (lf 4764917767) (lf 106114751733905) (lf 130307497435301) (lf 12886237248)) (node (lf 12147925139) (lf 139101174472885) (lf 7584210991) (lf 123159664394326)) (node (lf 417827) (lf 118211393151111) (lf 16846119099) (lf 417827)) (node (lf 1053944579064430754) (lf 12470404365078690807826) (lf 3326257) (lf 1053944579064430754))) (node (node (lf 2751602697) (lf 32988906012708) (lf 9076870068535266394278) (lf 16644333688)) (node (lf 118208171532423) (lf 106115691405471) (lf 62129789599792) (lf 15772450916)) (node (lf 125905692598437) (lf 1679555) (lf 9445872510601273245884) (lf 125905692598437)) (node (lf 3288719399) (lf 1843413) (lf 3244363) (lf 3288719399)))) (node (node (node (lf 1335429) (lf 1450033) (lf 139103053717709) (lf 3309933)) (node (lf 113810124972175) (lf 136351858458792) (lf 1958123) (lf 12885778496)) (node (lf 10805747853) (lf 680003) (lf 2056439) (lf 10805747853)) (node (lf 127005338427527) (lf 909391) (lf 3326211) (lf 127005338427527))) (node (node (lf 11074117765) (lf 91882494649641645491191824) (lf 53332488618016) (lf 126453501706256)) (node (lf 1543675923) (lf 68723570810925) (lf 139104396091597) (lf 16644595832)) (node (lf 6510092321) (lf 1630279) (lf 16443416757) (lf 6510092321)) (node (lf 8560118009301034123428) (lf 132506252353743) (lf 3260711) (lf 8560118009301034123428))) (node (node (lf 10134560903) (lf 1466419) (lf 9003056068993060733092) (lf 1736739)) (node (lf 14295408773) (lf 12685058221) (lf 132507192058063) (lf 15772336214)) (node (lf 1466531) (lf 1908933) (lf 68727664902236) (lf 1466531)) (node (lf 7315267629) (lf 14698602707) (lf 3309885) (lf 7315267629))) (node (node (lf 11342520455) (lf 99517816152213) (lf 9076870067985174806694) (lf 117659019165736)) (node (lf 2214764553) (lf 35738289143856) (lf 9445818464107210014896) (lf 16107044971)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 909375) (lf 125906229502117)) (node (lf 4228243495) (lf 761947) (lf 3211601) (lf 4228243495)))) (node (node (node (lf 1597575) (lf 62126769446959) (lf 6510305367) (lf 3309935)) (node (lf 113811198828687) (lf 8254890043) (lf 62129722662989) (lf 1736771)) (node (lf 990895282853200020) (lf 1728707) (lf 2056419) (lf 990895282853200020)) (node (lf 26940786663461) (lf 16040714383) (lf 3293449) (lf 26940786663461))) (node (node (lf 1105927) (lf 132504104607919) (lf 106993846205060452603936802) (lf 14362591318)) (node (lf 10403094675) (lf 11658900736126696718380) (lf 8855504637150434525356) (lf 15034122336)) (node (lf 12953329823) (lf 12027736546106338197510) (lf 2056315) (lf 12953329823)) (node (lf 876589) (lf 14027432081) (lf 3195179) (lf 876589))) (node (node (lf 13355901063) (lf 483379) (lf 56631493189671) (lf 15033720928)) (node (lf 188435) (lf 1564735) (lf 1080995317913600174) (lf 125359358771296)) (node (lf 55528357437477) (lf 630851) (lf 68726725247036) (lf 55528357437477)) (node (lf 11879686309) (lf 5839151175) (lf 3227973) (lf 11879686309))) (node (node (lf 1155085) (lf 9002857885867424759956) (lf 16175145191) (lf 14228553780)) (node (lf 2147647496) (lf 106115691421881) (lf 9445818463007429755056) (lf 2147647496)) (node (lf 8412526040113556504708) (lf 7315529805) (lf 141304224555201) (lf 8412526040113556504708)) (node (lf 7449600047) (lf 68725987057755) (lf 3277139) (lf 7449600047)))) (node (node (node (lf 1089541) (lf 62125695672361) (lf 794703) (lf 3219847)) (node (lf 2951695242168969035784) (lf 9224227824150620029082) (lf 68726792429645) (lf 15033172035)) (node (lf 7010483411371519295630) (lf 14295867589) (lf 1859763) (lf 7010483411371519295630)) (node (lf 26391030841380) (lf 62128917192781) (lf 3244303) (lf 26391030841380))) (node (node (lf 4764803079) (lf 132503030833321) (lf 59380406698052) (lf 1294443)) (node (lf 1220629) (lf 12685107381) (lf 7584211047) (lf 1925332)) (node (lf 12953329809) (lf 15503909063) (lf 1007707) (lf 12953329809)) (node (lf 1417379) (lf 15101206673) (lf 3326251) (lf 1417379))) (node (node (lf 1140924423) (lf 12550824083) (lf 56631426072614) (lf 1335403)) (node (lf 712727) (lf 532543) (lf 62129856716849) (lf 131956428636256)) (node (lf 55528894341157) (lf 876623) (lf 9445872513900345131196) (lf 55528894341157)) (node (lf 15906218149) (lf 15101255893) (lf 3227975) (lf 15906218149))) (node (node (lf 13758505101) (lf 4228276263) (lf 132506789388457) (lf 138550545711156)) (node (lf 12550660251) (lf 141300197695649) (lf 811059) (lf 12550660251)) (node (lf 6912548903) (lf 6241755149) (lf 1157561459784024256) (lf 6912548903)) (node (lf 11879702671) (lf 139103322218715) (lf 3211615) (lf 11879702671))))) (node (node (node (node (lf 155655) (lf 12819226767) (lf 15101305045) (lf 3309923)) (node (lf 96216999387271) (lf 4161060886) (lf 876643) (lf 123158187999296)) (node (lf 10403094669) (lf 9445602263833815416992) (lf 2007267) (lf 10403094669)) (node (lf 96218610196615) (lf 1695823) (lf 3252619) (lf 96218610196615))) (node (node (lf 2483200005) (lf 62126769446929) (lf 6510321745) (lf 117657408552976)) (node (lf 7674638256168252850316) (lf 35738221977645) (lf 139104396091621) (lf 876611)) (node (lf 1318945) (lf 125908377247941) (lf 16980549813) (lf 1318945)) (node (lf 101716168319113) (lf 15101206735) (lf 3178789) (lf 101716168319113))) (node (node (lf 4765048839) (lf 132504104607913) (lf 9003074085041039229124) (lf 548899)) (node (lf 14295408787) (lf 12953559213) (lf 7449927759) (lf 125358687682646)) (node (lf 811043) (lf 127008023044231) (lf 2072701) (lf 811043)) (node (lf 1417261) (lf 14430150867) (lf 3178813) (lf 1417261))) (node (node (lf 9740061023700435124228) (lf 32988906012692) (lf 8781695141208057757862) (lf 16912769148)) (node (lf 2214780949) (lf 106115691307167) (lf 62129655382064) (lf 138553766936676)) (node (lf 125906229469349) (lf 1695939) (lf 1007727) (lf 125906229469349)) (node (lf 4228259887) (lf 16711950549) (lf 3260747) (lf 4228259887)))) (node (node (node (lf 1597573) (lf 35737416622121) (lf 14832804045) (lf 3211631)) (node (lf 113811198713999) (lf 136352328261800) (lf 2056427) (lf 15772155968)) (node (lf 14832279693) (lf 811075) (lf 2023651) (lf 14832279693)) (node (lf 783718705347707014) (lf 647183) (lf 3350935) (lf 783718705347707014))) (node (node (lf 13221601413) (lf 106114751783081) (lf 1153045214430625952) (lf 131951059927056)) (node (lf 5570207763) (lf 11658630518499585720364) (lf 139104396091565) (lf 16912449603)) (node (lf 53330676293649) (lf 56630687883271) (lf 16577781975) (lf 53330676293649)) (node (lf 8560081976655523119240) (lf 123709085573265) (lf 3309863) (lf 8560081976655523119240))) (node (node (lf 11208302727) (lf 434227) (lf 9003074083391570215076) (lf 1736867)) (node (lf 14295670933) (lf 139100905971885) (lf 132507192058031) (lf 131955757547606)) (node (lf 1859747) (lf 1613961) (lf 68727664902204) (lf 1859747)) (node (lf 4094009381) (lf 14430134419) (lf 3350935) (lf 4094009381))) (node (node (lf 9731907717) (lf 101716973625493) (lf 132506789404901) (lf 123156577386536)) (node (lf 2147663892) (lf 35738289143840) (lf 8892402629997261095088) (lf 16108052592)) (node (lf 125906229436549) (lf 1679437) (lf 8188182590) (lf 125906229436549)) (node (lf 3154436111) (lf 745555) (lf 3260753) (lf 3154436111)))) (node (node (node (lf 1335443) (lf 62125695688721) (lf 794715) (lf 3342703)) (node (lf 44533509529617) (lf 4501284810151336230938) (lf 62129722662957) (lf 1736899)) (node (lf 990895282853200012) (lf 1859779) (lf 2056403) (lf 990895282853200012)) (node (lf 22542605918217) (lf 1071971074416623758) (lf 3178765) (lf 22542605918217))) (node (node (lf 1006706695) (lf 132503030849681) (lf 15504023779) (lf 15033679968)) (node (lf 12013707411) (lf 106115557187765) (lf 9298240007368015970476) (lf 15302557796)) (node (lf 15100813471) (lf 14430101703) (lf 1024123) (lf 15100813471)) (node (lf 483375) (lf 132506252353741) (lf 3244331) (lf 483375))) (node (node (lf 13356032135) (lf 417811) (lf 61029808136231) (lf 15301640227)) (node (lf 5838659603) (lf 4362592315) (lf 1076488969238724782) (lf 126458870415456)) (node (lf 29139809902597) (lf 876621) (lf 141304224768189) (lf 29139809902597)) (node (lf 12685025453) (lf 5839052823) (lf 3342661) (lf 12685025453))) (node (node (lf 1207006484530044932) (lf 9002839869819446395028) (lf 132506789404841) (lf 117659824472116)) (node (lf 1269787) (lf 106115691389105) (lf 1007715) (lf 1269787)) (node (lf 1368103) (lf 6241755205) (lf 141303419248833) (lf 1368103)) (node (lf 4058562945784431820814) (lf 68725987057741) (lf 3293523) (lf 4058562945784431820814)))) (node (node (node (lf 1409359877) (lf 62126769446957) (lf 745559) (lf 10939924496)) (node (lf 114908697043081) (lf 1548349) (lf 68726792429613) (lf 15033983072)) (node (lf 720663361889681550) (lf 15369609413) (lf 1728691) (lf 720663361889681550)) (node (lf 22542538801160) (lf 53331750395921) (lf 3277077) (lf 22542538801160))) (node (node (lf 1543626759) (lf 106114751766673) (lf 59380406698020) (lf 16912728188)) (node (lf 3556941843) (lf 16980091067) (lf 62129856897103) (lf 16107864176)) (node (lf 15101075617) (lf 14430036103) (lf 1007675) (lf 15101075617)) (node (lf 1532077) (lf 16174948497) (lf 3178801) (lf 1532077))) (node (node (lf 2751537159) (lf 1482805) (lf 60480052314150) (lf 1925283)) (node (lf 5838659603) (lf 4362592303) (lf 62129722499121) (lf 136354475212896)) (node (lf 55528894275589) (lf 745539) (lf 9445872513900345000124) (lf 55528894275589)) (node (lf 15906218125) (lf 1761493) (lf 3342663) (lf 15906218125))) (node (node (lf 13758734477) (lf 4228177943) (lf 15638241449) (lf 12885450816)) (node (lf 14698143899) (lf 7121298999747529801888) (lf 679987) (lf 14698143899)) (node (lf 3154436103) (lf 15906480325) (lf 3162371) (lf 3154436103)) (node (lf 16040468655) (lf 15101305051) (lf 3318163) (lf 16040468655))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040583343) (lf 15101305037) (lf 3178861)) (node (lf 113809185431687) (lf 106115288703145) (lf 1007723) (lf 125357211287616)) (node (lf 12684845197) (lf 565315) (lf 2007251) (lf 12684845197)) (node (lf 127005338443943) (lf 663631) (lf 3260675) (lf 127005338443943))) (node (node (lf 4630683653) (lf 91880723694654925561987088) (lf 6510321697) (lf 123154966773776)) (node (lf 7674638256168252850312) (lf 68723839311925) (lf 132507057823949) (lf 16107044931)) (node (lf 4362346513) (lf 125908377182341) (lf 16443547861) (lf 4362346513)) (node (lf 128105521160357) (lf 16174948559) (lf 3227941) (lf 128105521160357))) (node (node (lf 2582715319200744800263) (lf 132503030800529) (lf 9003074085041039229092) (lf 1335363)) (node (lf 117110136283283) (lf 139101174472877) (lf 7449927727) (lf 126458199326806)) (node (lf 1351843) (lf 1630405) (lf 68727731888189) (lf 1351843)) (node (lf 3288703013) (lf 14698586323) (lf 3195197) (lf 3288703013))) (node (node (lf 92918464454791) (lf 29140413874196) (lf 9076843046387410583718) (lf 13087604776)) (node (lf 1543675913) (lf 1581121) (lf 132507057660081) (lf 136354877866086)) (node (lf 125905424130181) (lf 1794255) (lf 8255299647) (lf 125905424130181)) (node (lf 3288719375) (lf 2040021) (lf 3293515) (lf 3288719375)))) (node (node (node (lf 1204359) (lf 26941189333009) (lf 16980353237) (lf 3244399)) (node (lf 96217938911367) (lf 4228358203) (lf 1941613) (lf 131954281152576)) (node (lf 846764701211852940) (lf 1614019) (lf 2023635) (lf 846764701211852940)) (node (lf 1035923583015338118) (lf 14027448519) (lf 3178761) (lf 1035923583015338118))) (node (node (lf 11074183301) (lf 132503030849705) (lf 1859683) (lf 138548129792016)) (node (lf 1812127763) (lf 11658900736126696767532) (lf 139104127590605) (lf 16913031292)) (node (lf 1297089473536073744) (lf 12027736550504854511682) (lf 2039929) (lf 1297089473536073744)) (node (lf 8560118009301034123400) (lf 132505178595473) (lf 3326247) (lf 8560118009301034123400))) (node (node (lf 13355786375) (lf 3959857203) (lf 9003074085041038983332) (lf 14362001443)) (node (lf 954862087049461892) (lf 16980091061) (lf 132507191861423) (lf 136353804124246)) (node (lf 1351717) (lf 1712265) (lf 68727664771132) (lf 1351717)) (node (lf 7315234853) (lf 9003002017000365523092) (lf 3178821) (lf 7315234853))) (node (node (lf 11342520453) (lf 6936804533563976614036) (lf 15638257893) (lf 126455112319016)) (node (lf 1476558856) (lf 35738289045536) (lf 9445818464107209818288) (lf 16912449643)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 141304224686305) (lf 6641602578041397330052)) (node (lf 7449468967) (lf 1126020867820241050) (lf 3162451) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 35737416605737) (lf 6510272591) (lf 3252619)) (node (lf 2951623176328392572936) (lf 12819341499) (lf 68727060930637) (lf 14362001475)) (node (lf 990895282853150860) (lf 1613893) (lf 2056371) (lf 990895282853150860)) (node (lf 26940786663433) (lf 1712209) (lf 3260685) (lf 26940786663433))) (node (node (lf 1543577607) (lf 106114751766697) (lf 1876069) (lf 15302115428)) (node (lf 10403111059) (lf 12953559227) (lf 9298226494919463764140) (lf 15436775526)) (node (lf 106113677910161) (lf 15503843527) (lf 8389615707) (lf 106113677910161)) (node (lf 876591) (lf 132505178579089) (lf 3260715) (lf 876591))) (node (node (lf 7305658333200028598407) (lf 12550840499) (lf 60480052543558) (lf 15302156388)) (node (lf 188423) (lf 4362592315) (lf 1974385) (lf 15033262176)) (node (lf 55528894308389) (lf 647235) (lf 141304224653533) (lf 55528894308389)) (node (lf 15906250925) (lf 47834259308566) (lf 3162439) (lf 15906250925))) (node (node (lf 9731940485) (lf 9002857884217955877012) (lf 15638257833) (lf 123157382692916)) (node (lf 155037179535378) (lf 141300197744825) (lf 1007667) (lf 155037179535378)) (node (lf 3154452519) (lf 7315497029) (lf 1157563659344281824) (lf 3154452519)) (node (lf 11879702695) (lf 1567305453124927564) (lf 3342675) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 35737416572945) (lf 712783) (lf 105562780467216)) (node (lf 6493974569610265067656) (lf 35738222026805) (lf 110016382146554406048989228) (lf 15301640259)) (node (lf 855771900802187414) (lf 15369674949) (lf 9224480056518695862450) (lf 855771900802187414)) (node (lf 26391030841352) (lf 62127843418129) (lf 3244315) (lf 26391030841352))) (node (node (lf 2617368583) (lf 132504104607917) (lf 55531914428452) (lf 11275624488)) (node (lf 3556941829) (lf 106115557138605) (lf 62129856897071) (lf 16644735096)) (node (lf 303139) (lf 15503777927) (lf 16980599003) (lf 303139)) (node (lf 1532079) (lf 1728595) (lf 3211569) (lf 1532079))) (node (node (lf 1140924421) (lf 29140480991253) (lf 128108608413863) (lf 16107044899)) (node (lf 5838659591) (lf 516155) (lf 62129789829200) (lf 138553498501216)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 9445872513899808129212) (lf 88255274378863047984037892)) (node (lf 8707709976289488437388) (lf 1843415) (lf 3162443) (lf 8707709976289488437388))) (node (node (lf 918828891648401540) (lf 4161159206) (lf 16175145129) (lf 13087801408)) (node (lf 102815008776339) (lf 9445602264933595545760) (lf 67076786634802) (lf 102815008776339)) (node (lf 6912598055) (lf 13758931085) (lf 3187075) (lf 6912598055)) (node (lf 12819226791) (lf 139103053766869) (lf 3162467) (lf 12819226791))))) (node (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 16980386013) (lf 3195245)) (node (lf 96217938927759) (lf 136352328261812) (lf 1941739) (lf 126456722931776)) (node (lf 14832328845) (lf 581699) (lf 2007219) (lf 14832328845)) (node (lf 127004935774343) (lf 647239) (lf 3293443) (lf 127004935774343))) (node (node (lf 10000343173) (lf 91882494582086001678942224) (lf 6510223393) (lf 125353990062096)) (node (lf 7674638256168252833928) (lf 68723839311917) (lf 132507057823917) (lf 16107724912)) (node (lf 6509830161) (lf 8412670172895966150788) (lf 16443547829) (lf 6509830161)) (node (lf 6789194545579406164104) (lf 14027448465) (lf 3211559) (lf 6789194545579406164104))) (node (node (lf 9597689991) (lf 132504104607889) (lf 8707908163813707907236) (lf 1597603)) (node (lf 12147925125) (lf 16980123837) (lf 110620845065368920025317422) (lf 14362173526)) (node (lf 1368227) (lf 1712325) (lf 68726792364093) (lf 1368227)) (node (lf 4094042157) (lf 14295916691) (lf 3277117) (lf 4094042157))) (node (node (lf 9731907719) (lf 32988905898004) (lf 9076870068535266164902) (lf 14228455464)) (node (lf 2214780937) (lf 35738356260913) (lf 9445818464107210014928) (lf 138553901154406)) (node (lf 99517413499013) (lf 1794243) (lf 1007679) (lf 99517413499013)) (node (lf 7449485359) (lf 2040033) (lf 3342667) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 62125695688745) (lf 16980353229) (lf 3285391)) (node (lf 113810124955783) (lf 4094124083) (lf 68727060930661) (lf 138551351017536)) (node (lf 990879889287708812) (lf 1630403) (lf 2023603) (lf 990879889287708812)) (node (lf 1384489) (lf 16040730831) (lf 3227913) (lf 1384489))) (node (node (lf 13221798021) (lf 106114751783057) (lf 6913040483) (lf 1736862)) (node (lf 10134659219) (lf 11658900734477227950124) (lf 139104127590573) (lf 14363033686)) (node (lf 10805829777) (lf 12027664488512300269574) (lf 17249018041) (lf 10805829777)) (node (lf 8560118009301034107016) (lf 16174948557) (lf 3162411) (lf 8560118009301034107016))) (node (node (lf 11208351879) (lf 3557187603) (lf 1892455) (lf 14362632278)) (node (lf 1237015) (lf 16980091053) (lf 131407143362735) (lf 138552827412566)) (node (lf 29140078370853) (lf 1044949476048404616) (lf 563017030879117372) (lf 29140078370853)) (node (lf 7315365933) (lf 1761367) (lf 3195205) (lf 7315365933))) (node (node (lf 11342585993) (lf 9002857885867424759972) (lf 128108608659625) (lf 13087703092)) (node (lf 2147663880) (lf 35738154827808) (lf 9445818464106941382832) (lf 138554572243056)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 141304224686273) (lf 8412490009117514285188)) (node (lf 4228243471) (lf 1810525) (lf 3227987) (lf 4228243471)))) (node (node (node (lf 873787397950718084) (lf 26941055115281) (lf 794711) (lf 3187075)) (node (lf 2951695242168969052168) (lf 16845873339) (lf 68727060930605) (lf 14362894422)) (node (lf 105014031999119) (lf 1459208065340948484) (lf 1859795) (lf 105014031999119)) (node (lf 26940786647049) (lf 62128917192783) (lf 3211535) (lf 26940786647049))) (node (node (lf 2617319431) (lf 97318390276241) (lf 59930162520101) (lf 15436333158)) (node (lf 7748434236364146507923) (lf 139101174472891) (lf 1957999) (lf 1736811)) (node (lf 123708011454623) (lf 13893165191) (lf 8389615675) (lf 123708011454623)) (node (lf 10994736881380318609442) (lf 16175079633) (lf 3309867) (lf 10994736881380318609442))) (node (node (lf 1122313) (lf 12148170899) (lf 60480052543526) (lf 15436374118)) (node (lf 5838659591) (lf 4362592303) (lf 62129856946225) (lf 15772418144)) (node (lf 55528088969221) (lf 745551) (lf 9445872513900345131228) (lf 55528088969221)) (node (lf 11611185293) (lf 1108003719927611542) (lf 3211591) (lf 11611185293))) (node (node (lf 11611021453) (lf 9002857885867424645268) (lf 16175145189) (lf 126455917625396)) (node (lf 10671579283) (lf 141300197695665) (lf 811091) (lf 10671579283)) (node (lf 2751782919) (lf 7315628109) (lf 1157563659344150720) (lf 2751782919)) (node (lf 12819243183) (lf 1567320846287716428) (lf 3178845) (lf 12819243183)))) (node (node (node (lf 4630585349) (lf 62126769446953) (lf 1576312652178309198) (lf 13087408144)) (node (lf 7674566190327676371080) (lf 68723839311931) (lf 110016824881924623630434348) (lf 15302418532)) (node (lf 855771900802187406) (lf 14295801989) (lf 16980549861) (lf 855771900802187406)) (node (lf 26391030824968) (lf 62128917192721) (lf 3277083) (lf 26391030824968))) (node (node (lf 2617434119) (lf 132503030833297) (lf 59380406452260) (lf 12080930868)) (node (lf 1243022085866012676) (lf 12953559221) (lf 7584211023) (lf 16913170556)) (node (lf 319523) (lf 127008023109831) (lf 16980598971) (lf 319523)) (node (lf 1532067) (lf 5839151123) (lf 3260721) (lf 1532067))) (node (node (lf 2751537157) (lf 33538661720085) (lf 9076870068535266394310) (lf 16107462768)) (node (lf 118208171532435) (lf 516143) (lf 62129789829168) (lf 15301697636)) (node (lf 99517413531813) (lf 1695949) (lf 9335178535360133824700) (lf 99517413531813)) (node (lf 1433647) (lf 2040023) (lf 3195211) (lf 1433647))) (node (node (lf 1216014783430647814) (lf 4161159190) (lf 893035) (lf 14228652096)) (node (lf 120409073901723) (lf 9445602264933595480224) (lf 2023669) (lf 120409073901723)) (node (lf 6912532487) (lf 15906611405) (lf 3195139) (lf 6912532487)) (node (lf 11745419407) (lf 14832853205) (lf 3195235) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da378c40d0abd 0xb24136c26d0a0e 0xe4a379c0c702ce 0x7ec080812100a2) (w 0x1f2028c1bd03ee 0x14042ae410186fa 0x140c226455d8ac2 0x5d413e4447888e)) (q (w 0x16cc0ae81b705be 0x16042be85830b46 0x3aa226c0050af6 0x12e42b5456181b2) (w 0x1bde27a827e8deb 0x43237cc24b04fd 0x16a237dc0f70182 0x128c35945a98c1e))) (q (q (w 0x70237ec6bb0d7e 0x177a37fc2e105c6 0xcec02a47018c32 0x1c1619c84648e07) (w 0x702383c5330ad5 0x92c1324709846a 0x7bc0f5827c8e17 0x7be16c82ec83d7)) (q (w 0x19c2386c4a30ab9 0x1792387c5230a42 0x6dc1ae85b70bf6 0x1c4e19d80168e23) (w 0x16e60db858b0b71 0x156a38ac4f90879 0x70238bc2cd0a46 0x1aa400b471983a2)))) (q (q (q (w 0x14142ad46618cc2 0x103c254855c8d53 0x9d428d83cc8e37 0x1c762948163063a) (w 0x1572389c30f0e25 0x16dc0db471f891a 0x1c8616c82ea8b6f 0xbb2391c24b04c5)) (q (w 0x1c82392c2d9043e 0x14cc2a64727854a 0x1cae299854a8e53 0xb6413e472d891a) (w 0x1cc618e84488e5f 0x1cce1ae87010c15 0x16cc39ac6150b01 0x7642594737800a))) (q (q (w 0x178239cc4430892 0x1cd61ae80050e6a 0x10ea39dc24b04c1 0x10041f6473d89e6) (w 0x1d0607d83ec8e7f 0x110a39fc0fb0e7d 0x92c13e4743895a 0xaec16781c08e8b)) (q (w 0x16262c585888577 0x1d122c5c5330a91 0x14f428e474785b2 0x1d2e0aa843e8e93) (w 0x1bfa3a6c3e50d5d 0x4c418183010586 0x160c2c080048e9f 0x7f40fa82fe8b03))))) (q (q (q (q (w 0x19ce20b86728b07 0x3ba3a8c1290e49 0xdd42a4475380c2 0x44e07c81128eab) (w 0x6da39bc737036d 0x13cc21c45b38b66 0x17862f0835c8eaf 0x9d23acc2b30381)) (q (w 0x1d7638b875b8a2a 0x9d23afc3ef0229 0x12bc22247618492 0x15f42bd80048ec7) (w 0x15f606c83d48af7 0x15223b2c4170d9d 0x7ba3b3c533091e 0x1c823b4c127043a))) (q (q (w 0x35407747218252 0x1db612582808ed7 0x1dbe1ea84fb0501 0x18823b8c3250891) (w 0x2f407847738272 0x1dde098862e8eeb 0x4423bcc13105f5 0x105c334477b81ee)) (q (w 0x153e299854e8efb 0x4423bfc24904e5 0x2c408d478181f6 0x125c154854a8163) (w 0xd7438085f88f07 0x1c0615e87588bf3 0xad615a82c30381 0x994161c4f90875)))) (q (q (q (w 0xf5427b84548eb3 0xbf411787008f0b 0x74413747878602 0x7560ea85590a2a) (w 0x4523c4c0870149 0x13cc2a4478b80ee 0x173a3c7c4390f1b 0x1e462f485cf8c32)) (q (w 0x6ec12a816f04dd 0x130c26287108f27 0x1e5625c84548987 0x15623cbc4b909bd) (w 0x8f437f4799891a 0x152a3cdc2fd0606 0x7d4180479d891e 0x7d615e87010dfe))) (q (q (w 0xbf4181823b0dfd 0x8bc04382068f3f 0xaf438081f50dfe 0x3e414c41f58f3e) (w 0x1e8e07c81108f43 0x1ad23d2c4a30ab1 0x1c623d3c6bb0972 0x134232471983ee)) (q (w 0x9dc12a87188f53 0x9ba13bc30304e2 0x111438cc5030a32 0x140c28c82728f57) (w 0x16262c4800484e7 0x2923d6c52b08c9 0x10bc22b47af8102 0x1ece01481148f63)))))) (q (q (q (q (q (w 0x15623dac42f08b1 0xe4a3dbc48d0a62 0x88435d47b98112 0x13c04e47bb8c42) (w 0x1bfc18047bd8096 0xadc0e047bf826e 0x10cc22f47c1858a 0xaf411e83028f87)) (q (w 0x155c288844a857b 0x145424385588f8b 0xb0417e827104ee 0xa40eb816e84ef) (w 0x40601581008053 0x134a014c1450051 0xc3419341d78912 0x62e0a3818a864f))) (q (q (w 0x13420c6c1470319 0x121c25844898912 0x12ce24384b28963 0x5ba25ac4870969) (w 0x5140b6416f828a 0x5c60a2817082db 0x127a250c47f0941 0x11fc24e449f88fe)) (q (w 0x60609f8180893b 0xcba1e0c3090781 0xc1c196432f860e 0xcc61838330865b) (w 0x131a18bc305062d 0x120c21844c78902 0x57609e815c8863 0x1d8a268c5250e61)))) (q (q (q (w 0x14943b844d38a3e 0x1d8e28f87c48e63 0x1e4a0eac2cb03a9 0x4d43cf41bf837e) (w 0x130e24084c28597 0x1420fac13503e9 0x4f4226405183f2 0x11362c3800483f3)) (q (w 0x122bfc57f0009 0x16bc0db40058b0a 0x161e2d881b68b0b 0xd720dbc5b5036d) (w 0x177c1ae45af8bba 0x16d62f1835c8b63 0xd722eec5e506b9 0x17cc1e0435d8bce))) (q (q (w 0x178e2f783c08bbf 0xf022f2c5f10781 0x17b41e045e78bea 0x17b630084308783) (w 0x10c22f7c5ff0861 0x17f421845f18c06 0x175630b85d48863 0x16ba2c2c6170b09)) (q (w 0x185c1e045af8c2e 0x10c630b84308783 0x181a2e2c6190b89 0x18642bf45f38c32) (w 0x161e30c85868aff 0x17ba2d8c6190b61 0x18542c745ef8c32 0x169630a85a48b1f))))) (q (q (q (q (w 0x17622e8c6150ba1 0x18542f145d98c2a 0x17b630a85ec8bc7 0x16fa2cac60f0b29) (w 0x183c2f545bf8c1e 0x1630780048bd7 0x16d20dbc60f036d 0x17ec2c845b58c1e)) (q (w 0x16862fd85a08b23 0x1772226c5fb0899 0x17ec2ef45dd8bf6 0x16b62e585ac8bbf) (w 0x5a2e0c5cb0b81 0xc4400b436386c6 0xc3618680168623 0x5a187c30f002d))) (q (q (w 0xd8400b43138626 0xd9e1b3801686c3 0x5a2e5c665002d 0x1a4c00b45f58d3e) (w 0x17f633e80168bf7 0x5a2ffc6ad002d 0x1a5c00b46018d4e 0x181e35080168c07)) (q (w 0x5a307c69b002d 0x187c00b46158cde 0x5600a8368802f 0xda230bc64706d1) (w 0x441b4400b8016 0xda632d86168023 0x17c2189c14b0625 0x50c21845f18286)))) (q (q (q (w 0x17be0a185ee8863 0x172a2f6c1430bd9 0x19542fa45cb8c7a 0x17ee32585fa8beb) (w 0x17fa2fec6410bf9 0x197c30045ff8cc6 0x180e32786028c03 0x183a303c6570c0d)) (q (w 0x18fc30a460f8ca2 0x5e30d80168c2b 0x1420eac52303a9 0x5543ac4051801a) (w 0x55438a82608c2f 0xb0e16182608c33 0x11fc0e483750e21 0xbb230dc43b087a))) (q (q (w 0x1840cf461f8446 0x982323c2210c7b 0xc541e6465b82aa 0x1e7427a865a8ccb) (w 0x19f625b856a8cdf 0x1a4e288853108d2 0x6fc12a802d04dd 0x7540fb81c1037f)) (q (w 0x9de13b830305fa 0x55c34bc5cd062d 0x1a6e21d84390b5e 0x10ea34fc0290229) (w 0xe6421446a18f1a 0xb0429182768d4f 0x10a41cf877284ef 0x7640b746ad8246))))))) (q (q (q (q (q (q (w 0x14541378271005a 0x1ab41f7855d0ab6 0x1d4433f82c104ee 0x1ae43258523031e) (w 0x1ab6172857884ef 0x9c238ac4d50842 0x7020dfc255037e 0x29a11dc23b045e)) (q (w 0x534014819f00ae 0x3442c04751831e 0x3ac02f805b0eb3 0x1d4413680b901e2) (w 0x104c31085e10476 0x1a9c1ca839f072e 0x192435c864b0852 0xbea353c6b70d22))) (q (q (w 0x188413f823b05a2 0x9240cf806101ca 0x2e41368271029a 0x7023b8c6b90c96) (w 0x29c052820300ee 0xf5a101c18f037e 0x157c35a85130672 0x138c270848d0972)) (q (w 0x8ec17d8203072a 0x15c03080cf0c42 0xfbc3b880f101d6 0x6fc35c864b0d4e) (w 0x80e0c785230582 0x20421483950145 0x59c2af85fb07de 0x95c31786ff03b2)))) (q (q (q (w 0x9b413880290a2a 0xbec35c864b0a46 0x1cf42b541678582 0x186a353c4d909b6) (w 0x106413e84f904a2 0x654353842907d2 0x59c05c80f1032e 0x83c3dd82fb05a2)) (q (w 0x13540c782030412 0xb0434886490d66 0x276033809c82cf 0x1bcc37d85fb0102) (w 0x8ec17d86ff00ee 0x59c093862f0c42 0xb040df86b90c96 0x148c13b87150cfe))) (q (q (w 0x1843b94167831e 0x9b40a6819f0407 0x80c07846a78172 0x1eea101c1230d4e) (w 0xb040b382030272 0x9dc26a87150cfe 0x12e40bc845682cf 0x80e29586b5085e)) (q (w 0x11a20b3c6b302ce 0x21c04483390912 0x5cc0bc862f0d6a 0x9d412485190502) (w 0x16e213bc751014a 0x13041ae827f04a2 0x106424984910ad2 0x10a427184e107d2))))) (q (q (q (q (w 0x15c0728277072a 0x1a4432486b309aa 0x11a2353c0b90d6e 0x15ac25b86fb8672) (w 0x1ad42d985190a76 0x9ec0ba858104ea 0x5440ab817302f2 0x67406a80a9029a)) (q (w 0x2e435380ef033e 0x1adc34886490d66 0x6640a885b68d4f 0x1c5616f827b05ba) (w 0x1cf61cb839906b9 0x138c20c849106b9 0x3442c484130e7a 0x3c4075805f00b6))) (q (q (w 0x10a4038875e8ee3 0x1884030839f0132 0x1acc3b880b90d4e 0x1a9e35b86910c92) (w 0x138421b856509f9 0x1134055842709c6 0x92413f82dd0b6e 0x55c0bb817504ea)) (q (w 0x67c0ce814d02a2 0x159605c80e901c6 0x2043afc0c10bf5 0x29c052827700ea) (w 0x1cf213bc05701ce 0xfc06884130b12 0x67c0ce80ed02ae 0x1acc26a839504ee)))) (q (q (q (w 0x18bc35b86910c92 0x3d213bc1270c42 0x944149827f015a 0x16dc2cf82b10a76) (w 0x16bc2ee85b50b86 0x12fc26085690826 0x138c27084930922 0x96c353856504ee)) (q (w 0x192435985230a86 0x157a056c6b70d22 0x1e413a84b10a2a 0x148c08a802900ee) (w 0xac624884dc84ef 0x106420985690bba 0x159616e85b7084e 0x9440c884190c35))) (q (q (w 0x104c13f828309f2 0x86410780e30aca 0x464081809c8b3f 0x3042fd808101c2) (w 0xa0a04ec277018e 0x17ea30dc0ed032a 0x3dc04080890016 0x186c067811d0242)) (q (w 0x274200840f0aca 0x1acc0c7862f0b3e 0x1adc34886490d72 0x13543dd8219041e) (w 0x167e209873c8acb 0x104c2b482b106b9 0xb742dc859f0832 0x15ac29d85b88b3f)))))) (q (q (q (q (q (w 0x136620984d90e7a 0x10a41f7809d0c5d 0x1eec2b2859f09b2 0x63c056820f0432) (w 0x1adc34886490d66 0xbd417b820309aa 0x1ab40b386b30cfe 0x27635784d50842)) (q (w 0x108404e82f90af1 0x276357816709aa 0x14fc17ac2550f41 0x2b22b2c2ff0476) (w 0x2b617286b30406 0x18bc310856505e6 0x59c35c864b024e 0x1ae432585648407))) (q (q (w 0x3bc13d819c8c37 0x186e30d862e8d4f 0xe2c356c0d10e69 0x10a41bc8021007a) (w 0x26404b80ef033a 0x186c3108061073e 0x2b43b882f30826 0x1adc34886490d66)) (q (w 0xf63bb820302ce 0x64421d842d0df5 0x94439b409782e6 0x2b60cd827d02ae) (w 0x25e25b84d7012d 0x80e26e87b70ad5 0x5e435a852b012d 0x65c21d40978d66)))) (q (q (q (w 0x35406884f9015a 0x135c04b828304fa 0x1adc34886490d66 0x80a04bc219041e) (w 0xbfc168809709b2 0x82435b86910c92 0x1eec09c8219041e 0xf626a8523007a)) (q (w 0xaba056c56909c1 0xa2a101c5850b86 0x59c0c7809d007a 0x137a01ec2cd0d5e) (w 0x66204ec47f0902 0x1cfa0b3c13f027a 0x2da179c53d0792 0x95c05bc3cb01be))) (q (q (w 0x17821c5c0c101ee 0x113438a43c98826 0x3ac02f805b01a2 0x182425043cb8d4e) (w 0x16c2c444a18bba 0x34413f44d780be 0x5d42dc858904a2 0x6740ab815102ee)) (q (w 0x94c13f461b833e 0x186a38ac0d10df7 0xd7226bc71509ae 0x13ec13f461b8712) (w 0x9dc0ed810089f7 0x32c2af8115079a 0x40628a8523081a 0xf0c09184d5031e))))) (q (q (q (q (w 0x45401482748e6f 0x1cfe291840d0196 0x1cde091818f0e6e 0x188c20680cb04ed) (w 0x48c09387370ee3 0x1cfa39bc4d5031e 0x142cd41018202 0x10ec0ab8316800b)) (q (w 0xf0c080473f8872 0xfda080c18f09aa 0xfde1f485af0bee 0x80a3b9c3db0079) (w 0x5e422c4777839e 0x63c1cf87708f1b 0x135c1ae479389aa 0x2b41bb838907d2))) (q (q (w 0x59c21484e309c2 0x4e431140ad813a 0x2b41cf87930f3f 0x2b636186950e6e) (w 0x1843b8812f0c45 0x1a0417686a70c62 0x1cdc26a818f015a 0x1e52056c03d0ee6)) (q (w 0x542fe46a7885e 0x2b239bc00b0022 0x13d413e40ad859a 0x1d403580a68ee7) (w 0x1e5603387ae8f27 0x1ac00583a7014d 0x103c13b47b780ea 0x194a13bc0c70f6e)))) (q (q (q (w 0x194e09e81430876 0x13723acc0d50eb1 0x4043b847b78972 0x2b411084d5031e) (w 0x1e7c3404101807a 0x87c110810107b6 0xf6166803d015a 0x1aac056c48f0871)) (q (w 0x406182830b0d3a 0x167c26c809709b9 0x1acc32486b7091e 0x86410781010d7e) (w 0x1366299879c812f 0xaaa2cfc6bf0d66 0xa442c2869d8b86 0x25e01e80968ee3))) (q (q (w 0x1a6a3cec38909c1 0x152234dc4f30a6a 0xe5c1cc869b0846 0x1acc34dc48f09c6) (w 0x27401e81010d7e 0x12143b84097812e 0x15222a8c5510a92 0xa342b54771890a)) (q (w 0x25a3cfc5dd0b6e 0x27434d409787b6 0x1eee12884fc8d37 0x2923e2c5370a99) (w 0x180c1a3834b0106 0x95412b83cd0382 0x1d403b82750a36 0xafc09c81150052)))))))) (q (q (q (q (q (q (q (w 0xfbc35785290196 0x86431186810aa2 0x824110821f041e 0x193c364818f04b6) (w 0x1a6c361848f0c9a 0x40404b86c30d9e 0xa2c136403d807a 0x25e0a680b90107)) (q (w 0x4060f181e70ad5 0x17fa10cc5310cf9 0xe2c1dd87930f2a 0x48403b86fe8cfb) (w 0x20407087030f7a 0x18ac13b860100ce 0xe2c16686eb0cbe 0xccc3dc427785e6))) (q (q (w 0x12a425586ff06d2 0xeec2b784ed090e 0x1a6e25b84ec8c57 0x16c077803f0335) (w 0x18ec33e862c8dd7 0x127a33ec123024e 0xdc4381c5af0c0a 0x1c0a3dec47f0392)) (q (w 0x864315470388fe 0xbfc2ac862105a2 0xbcc13b856f07b6 0x18ba10cc2c10a46) (w 0x48c10c862b87b6 0x192c37f4219824e 0x15bc25583db05fe 0x121c160862b04ee)))) (q (q (q (w 0x49c091821904ef 0x121e1ed867e8433 0x1bba10cc2190252 0x1c0a10cc2190cfa) (w 0x1dcc080467d8392 0x16ea377c1e303c2 0x10fa3b9c2290b0a 0x63c10c47c7804a)) (q (w 0x9f210cc209007a 0xc2c39f47c985ba 0xe842f485cf0b62 0x13e40c8827c8f97) (w 0x1dca3e6c439087e 0x1f340e287cf85ba 0x1f463e5836d087e 0x1f223e9c1c9093d))) (q (q (w 0x10f42c2819104a2 0x190c182830b0c0a 0x181623f8703093e 0x9418b85890ba5) (w 0x55c39a4703860a 0x10e421f84830616 0x35430286530e06 0x3c407784130152)) (q (w 0x85c10687358736 0x120c39f420d80c2 0x173c2f987d30f96 0x1f322e7c3a10bd2) (w 0x644080872f0f9e 0x194c27c84f3038a 0xdb41b88439087e 0x104c10685cf06a6))))) (q (q (q (q (w 0x654140420d870a 0x94078419581de 0x10a401e820c8f93 0x5343b0420d8432) (w 0x1d86241843a8433 0x1f4403082170e69 0x85e3778413070a 0x116239ac4c70ad5)) (q (w 0x17041ae47cb89f2 0x71c23f84990452 0x104c20c85490202 0xa0a3e6c5330e52) (w 0x13f23e7c1e303c2 0x1a8c1858773051e 0x4040e383090c86 0x190e29987290f9a))) (q (q (w 0x190a351c47f0ee1 0x1c423b8c129024e 0x12dc27686a50cba 0xb9c14f85770ad6) (w 0x4042a1820905ca 0x13f2173c1c70a66 0x1e7c12884c7085e 0x13b62ee86110e22)) (q (w 0x184609f813d0335 0x13b62da85e509d9 0x10f427e85290431 0x13b4184830b0d22) (w 0x2a406a86110e06 0x18407880ef0172 0x123424c82e70c86 0x1524080829b038e)))) (q (q (q (w 0x108429987290826 0xe141ca86a3007a 0xa7c3e242198852 0x12641b6878e85cf) (w 0x18463c883a089db 0x862002c005017d 0x836106803d0ee2 0x10ea020c04108b1)) (q (w 0x17c3e44643885e 0x10601f80408cbb 0x1f4a3b8c36d062d 0xce43d6477386e2) (w 0x10bc21c478f88e2 0x1e7e0ab87c68f23 0x1eb61b98377087d 0x1aac352856f0cf5))) (q (q (w 0x1f1616680828d4b 0x16f406a80d10afd 0x65c0ab822901de 0x6522dec13d038a) (w 0x13e4241865d0d5a 0x19f4329843b087e 0x1ca0cac6eb0f5a 0x164c03f809506f2)) (q (w 0x3442bf857b0b2e 0x55c2de80ef01aa 0x65409e81c5032e 0x109421183e90832) (w 0xf435281958dde 0xf40ca4379841a 0xb0438f4195841a 0xc2c355867b0872)))))) (q (q (q (q (q (w 0xfbc1bc8195060a 0xddc33e4195841a 0xb54305873486f3 0x13cc24187110b62) (w 0x164e3d6843b0c86 0x1cbc05c828b0efd 0x5340cb819101e2 0x10641bc86530b26)) (q (w 0x83401e818f07d2 0x854105812905ca 0x1cfa1bcc523032a 0x14ec2b584c7085e) (w 0x1c4430585d105aa 0x1afa2cbc5b10bc2 0xde61bc85bd87b6 0xd441ad86050871))) (q (q (w 0xde41aa83050616 0xf40ca820b042a 0x34406a8004832b 0x1d721aac0ef01e2) (w 0x14a435f435b8a46 0x181619c845e86f3 0x252329c48d0aad 0x16fc03982290846)) (q (w 0x2fc01d859b0b2a 0x3bc07880a9000a 0x7140cb8157084a 0x1ce299810107e6) (w 0x152a05fc47f0ec1 0x1cd22cac49b038e 0x66c077817904f6 0x16ec305822900c2)))) (q (q (q (w 0x109420c85af0b62 0xfcc12d8073017e 0x14cc2ca810107e2 0x65c0ab83548453) (w 0x166e16a82ea832f 0x2fc2c987110a8e 0x8a40948419032e 0x4041f883f304b6)) (q (w 0x1a420cbc5330b2a 0x32c332422987b6 0x192421e85290786 0x13f209ec13d0286) (w 0x1d5c2a54143886e 0x2a605480048787 0x65a2c9c02f0619 0xfbc0ca8229027a))) (q (q (w 0x1aca09ec03d041a 0x4f609e819587b6 0x17d20cbc05b0ed5 0x83600580150022) (w 0x16fe0ab805f033d 0xa02305c2db05d9 0x4f40f7465d8326 0x3c401f80a88cf7)) (q (w 0x6760b3819d01de 0xc9a1bcc52306f1 0x4543c9834f06fa 0xeec12384710672) (w 0x1aec31086b50272 0x94c140817907b6 0x96c07580b9000a 0x42193c2bf032e))))) (q (q (q (q (w 0x1e42f085fb0706 0x1adc31080fb00ea 0xf6c08881150d72 0xdf61c58131057e) (w 0x17ec1dd82470f5d 0x32c06386bb0c42 0x1604098838b06fa 0x65c19380d10c56)) (q (w 0x121c030805702ce 0x96c2df8229033a 0x2042fd432787de 0xfc4193437d8716) (w 0x9dc2ae432787e6 0x188435f856f048e 0x18ac09883db0d76 0x18424382bf031e))) (q (q (w 0x16fc12d8229033a 0xfbc09e803d064e 0x25c0cf42778cf6 0xdf4052409781e2) (w 0x18841dd82470f26 0x18ac193c3db0d76 0x1ac2fd438380ae 0xf6c1c5862100ce)) (q (w 0xf32035c62b064e 0x1a7c04143278196 0x9de21282768cf7 0x164a34fc3db0c41) (w 0x4bc3154593828a 0x8a40ce80610d3e 0x482352c25b0b7e 0x3ac067862b06fa)))) (q (q (q (w 0x1a7c05c80cb018e 0x18435282d10cf6 0x16fc114829b033a 0x96c24382ef05da) (w 0x25a315c13d031e 0x1a2c39b4097831e 0x1a9616d85868d3f 0x18431081390705)) (q (w 0x1a4412d85bf033a 0x104c2d8438387b6 0x4f401e83828d57 0xa6c39443838c56) (w 0x1ac243462b812e 0xe0c0918129024e 0xa3413f406b807a 0xb9c15386a48707))) (q (q (w 0x1a8c0b382ef05da 0xe842f4813d090e 0x9dc214838509da 0x4f43158061007a) (w 0xdb4308462b84ee 0x7a43bb46118ee2 0x59c0cc80bf087e 0xb6c10146a5851a)) (q (w 0x171c2f583a106a6 0x59c3528151055e 0x184308828d070a 0xbbc176829b012e) (w 0x10a41c285bf04b6 0x4f401e8487012f 0x1c52157c62b04ee 0xc2c155857f051a))))))) (q (q (q (q (q (q (w 0x59c350843d0936 0x13f22e3c5c50b7e 0x154421b86ab0612 0xaac0d9828f0a6e) (w 0x59c12d85c702a2 0x171402d86a305ca 0x18441d085e90e52 0x13b41c285bf00c2)) (q (w 0x8a40ce45518852 0x16fc2a8822984b6 0xe8435585e88aa3 0x3941e545c5870a) (w 0x13e40c9828104fa 0x17141b88439087e 0xe14030861102ce 0x120c21c41678b7e))) (q (q (w 0x184308816708fe 0x127a0b3c5bf070a 0xe840a885e90be6 0xc2c1a88439087a) (w 0x16fc030861102ce 0x14ec2b54167870a 0x59c2df822886a3 0xf415784290aa2)) (q (w 0x7020b3c277027a 0x20c3a881d10466 0x1ca41d6829b037e 0xffc205868f0d3e) (w 0x63c294840d0196 0xa2c33f868b0c82 0x1ac13b813d031e 0x187401e868d0246)))) (q (q (q (w 0x1ae0b381270252 0xdf42fd80670149 0x91c1dd87930716 0x49c31040838246) (w 0x4f404186ba827b 0x59c03583db0c5e 0x3842fa406b807a 0x4f600a830e8107)) (q (w 0x59e2ee86090939 0x7720dfc613098d 0x6520e8c0770956 0xa7c2cd406b80d6) (w 0x82c10a85b6832b 0xa9c16d87108453 0x8a4177827785da 0xfc420c85dd032a))) (q (q (w 0x19f42cb422987e6 0x1f12105c2150416 0x1eb40a682af8196 0xfa420c820a86fb) (w 0x1b3c1be81ef0452 0x1a54326818f0452 0x9da105c6810d8e 0x1ca417384ed0432)) (q (w 0xe1436386950c9a 0x1ac36184130852 0x64427c872e8453 0x173c1b6843f0872) (w 0x8a404b821d0f7a 0x82c21483850826 0x1b0c3408695007a 0x25e03586af00d6))))) (q (q (q (q (w 0x180a105c40d0d9d 0x1b2400a800b0022 0xb742a382928453 0x1cc2ca8711087e) (w 0xfc41f985330dde 0x188c12380a480e7 0x1cc2df819d00c2 0xd2c3018229011e)) (q (w 0xc5418f8319068e 0x9d4124851b079a 0xa407980fb01ee 0x18c409881150222) (w 0x1abc29482bf0196 0x1b2c0c7825b07de 0xb9436386950c9a 0xaaa039c6c30832))) (q (q (w 0xd742e484d705ba 0x13b424d808f8bba 0x1ca42a484130432 0x14cc20c80730852) (w 0x1b1c34a864d04b6 0x1b0c01e809705ca 0x1e7c1aa407380d6 0x4e405240f381e2)) (q (w 0x18431183a50116 0x70411880f300ae 0x12ac29f853d0452 0x15742ad848d0952) (w 0x193c364825b07de 0x148c36186950c9a 0x85a045c56f0582 0x1b1c34a864d0f7a)))) (q (q (q (w 0x104c214838505ca 0x1b0c36586cf0116 0x11743da86c481e7 0x13bc1c981730652) (w 0x1bfc2668091040e 0x14fc29e82290382 0x15742ad84a90956 0x10342b7864f0d92)) (q (w 0xe5436582c10a46 0x672048c6310852 0x244123862300c2 0x16fc34a86cb04b6) (w 0x1b3c04580f30d5e 0xf4365809700e6 0x23a039c06b0d86 0x1ca420c84130f9a))) (q (q (w 0x14cc2a4849b0932 0x1a54326825b084a 0x1b0c09481270d8e 0x15ac1d6869a8117) (w 0x103c20085310452 0x1bfc255855d0ab2 0x148c2b7856505a2 0xafc123808b0d9e)) (q (w 0x49c34086310c46 0x193c03981230252 0xf403586cb0d92 0x1ae29f855e807b) (w 0xbfa039c42f0879 0x23e123808b826a 0x1562048c5db065d 0x442c940978a7e)))))) (q (q (q (q (q (w 0x106420985dc81e7 0x81e20c83c8833b 0x7d43c382050e01 0x10a20fac1350596) (w 0x8c40e042178736 0x5141374219847a 0x145c232423d8292 0x7d4310424987ae)) (q (w 0x9de32586b90c5e 0x4f6199833b0279 0xbba155c5350a91 0x1d241b442cb854e) (w 0xb9e189830f0292 0x452187c3df0079 0x1d3401e431980f2 0x32c13a403d861e))) (q (q (w 0xd56021832e861f 0xb5c1b6c17d04f9 0x5fe0bf828086fb 0x16dc2d9844d0eb2) (w 0xf26152854a8743 0x155a04fc10b013d 0x12c3d4410b8946 0x11761cf84e28797)) (q (w 0x112224ec39f0851 0xf141e6427384e6 0x129c0b48444893f 0x138e219844489af) (w 0x13b609a823b05f5 0x9fa2a3c3b709e1 0xa94337455185b2 0x9c412b85928ab3)))) (q (q (q (w 0x4a4075425784da 0x95e12b83cc8acb 0xc1c1ed857d0d29 0xcd422f45938612) (w 0xa4614887ba8b2b 0x5b22cbc52b0c09 0xb1c2ae459b83b2 0xc2c183878c8b8b)) (q (w 0x58c142826c8b8f 0x17a622083cc8b9f 0x1bc22f5c2bf04e9 0x164c34845f38a42) (w 0x18461ee86948b27 0x111a30ec43309a1 0xb64174462b863a 0x19f610e82ec8cdf))) (q (q (w 0x10aa345c24b09f9 0x3841eb468d8276 0x1a5625184448d1f 0x1a2a34dc1730505) (w 0x1aa2345c30b0612 0x147c085469f8a26 0x1a9625c87068217 0x13c2354c3b70855)) (q (w 0x128c04b46ab8486 0x1ab628f87a4812f 0x364375c24b0aa1 0xed403c80a68de3) (w 0x1cd61c784e88e03 0x105c34c473789e2 0x11242cd84428e7f 0xa622cdc5050a2e))))) (q (q (q (q (w 0xa94175474981fa 0x2c00a85fa8ea3 0x9ba3abc6b90022 0x1c223aec16304aa) (w 0xb7c38847098456 0xe9c3dc476185ba 0xb1c2b7855c8ed7 0x70415d806a8ee3)) (q (w 0x2c605780b080d7 0x374140804307a9 0x29408480a081bb 0x42603080f08143) (w 0x4fe0a0813f0501 0x1eaa0a0c16909a5 0x4fa269c16308f6 0x10cc302413f81b2))) (q (q (w 0x1dde2da85e48c0b 0xa1429382b30eb9 0x149418e83cc8567 0x1c7e14d871e8ebb) (w 0x1dfe1c081db0961 0xf323c3c40d0ab5 0xe3c0eb479f8a26 0x1c6a1c7c4e909e2)) (q (w 0x82427447a5858e 0x19341ed864889d3 0x17542e6413f827e 0x175618585f08b9b) (w 0x10c22f6c30b0bd9 0xc2c2f744318616 0x136e26d87728617 0x25a2f7c56f0f49)))) (q (q (q (w 0x149c26940978a3e 0x1461b2805089a7 0x95a1b2c47f0941 0x49433e42578a52) (w 0x17c628486928943 0x118e231850b08cd 0x17a2233c1550e15 0x156c2ae835b0a26)) (q (w 0x17a606582cd081a 0x1334079c01501e5 0x6940d0834709de 0xbc1bd816f0962) (w 0x7641e682710382 0x145429f853d028a 0xd6c2ae848b0a26 0x103406582cd0e2e))) (q (q (w 0x1dfc08a402f8a42 0x9920d2c55d0343 0x8fc278434782b6 0x34c1ea448b8956) (w 0xa3c13e4649877e 0x364076464d851a 0x836370820c8cfb 0x94e06d82530501)) (q (w 0xece1d984050855 0x7860f081ed09c1 0x1c42349c3eb0bc9 0x10f421d83750926) (w 0x1bdc2b546e1827e 0x1dce2ed83308def 0x4fc20d841d0e21 0x140c28b83cc8eff))))))))) (q (q (q (q (q (q (q (q (w 0x130e09f84c28f4b 0x15fa2bdc13f0af5 0x4fc2c4457f827e 0x160609f85808b13) (w 0x16da226c13f0899 0x4fc2dc45b7827e 0x16ce09f85b28b73 0x161a2c2c13f0b09)) (q (w 0x4fc0db4587827e 0x1c4609f8710836f 0x12101c13f0405 0x4fc0544005827e) (w 0x1c0e09f87028153 0xe823acc13f0eb1 0x4fc3b043a1827e 0x11342d58180827f))) (q (q (w 0x1b0c30e86c48ec3 0x181623686048c3b 0x13aa3d4c44d0b6d 0x15ec2c641d783ae) (w 0x4430747ab80c6 0x1ebe36b80150016 0x115a3dcc13905fd 0x1d123ddc28109f2)) (q (w 0x1f160be87bd85be 0xfd23e3c15504c9 0x13723e4c5af0bee 0x17823e6c4bf070a) (w 0x131a208c4150822 0x146414c41e783ce 0x36413f44c78a22 0x2e438547d18496)))) (q (q (q (w 0x1276093849c8fa7 0x1c423eac4770885 0x15a414147d7892e 0x1f6e19484628fb3) (w 0x1b5e35c83e10dad 0x13f23b9c5890ee5 0x17b427e47dd877e 0x1f7e2b384fc8bdb)) (q (w 0x15f23f0c12905d9 0x1f8e06c84fb89f6 0x1cba3f2c3d30505 0x16ca3e5c1790f96) (w 0x143c13747e78b4a 0x1f943e544ff89fe 0x184a287c17905b2 0x12f438847e58b72))) (q (q (w 0x1fae16c86a48fd3 0x99a3f6c3f10985 0x124438847ef829a 0x2ec1d047f18926) (w 0x1d642d947f3817a 0x1fde016816c8feb 0x105c35c83db0d91 0x1b262c485e68d73)) (q (w 0xf23fcc24d04c1 0x8540cf47fb882e 0xb541a847fd82a2 0x181629586048fff) (w 0x1e72400c17908b5 0x5dc2c04385870a 0x1ae436b479d8b66 0x1b5e16e83508d73))))) (q (q (q (q (w 0x200e29a83e90a91 0x34e06980d70b11 0x201629b82a10a95 0x1d42403c1c70e21) (w 0xdc3b747518252 0x169a3b7c0d90072 0xdbc26e48098b0e 0x6021b7c4950a92)) (q (w 0xb542db48099012 0x14ec37a42d585b6 0x202e03e81148deb 0x20362b884070b89) (w 0x203e2c285c30559 0x98210bc3f3042d 0x64617487450322 0xf52408c51f0889))) (q (q (w 0x34e06985890656 0x1dca195c49b0a95 0x1aa40d2449b8b26 0x69609d8571080e) (w 0x1ba229bc5370a95 0x4ec319481389ba 0xb642b548158262 0x46607c8118902f)) (q (w 0x1bdc40cc4530505 0xe1c3b982d91037 0x12141e486888ee7 0xb1c0d2468988fe) (w 0xee4005807c834b 0x76c256853d0746 0x147c2ad842b022a 0x15c4203880d058e)))) (q (q (q (w 0xcaa09dc6b90276 0xa7c29b432b854e 0xb042b883028773 0x203610f809c8607) (w 0x207600d8023033d 0x207e242848309f9 0x554125814f03f1 0x2086040805483f3)) (q (w 0x111a2eac5d509f9 0x1fe2411c4a308ee 0x1fbc3b147f98542 0x1c36251870d0536) (w 0x1d8e2b6856f0d05 0x17523b8c4a30ee1 0x110a2b1c5630972 0x11ac22145d58a22))) (q (q (w 0x36e06d86fa8fdf 0x1fba198c1790661 0x1ae40e046fb8866 0x1bfe35c86fe8383) (w 0xaea3a7c6b90e9d 0x1ae439c42bb8d72 0xad635c82b48e73 0x1efa3cdc6b90f35)) (q (w 0x1ae43e047bf8d72 0x2e35c800a8f83 0x4211dc6b90475 0x1ae400a40118d72) (w 0x7d635c81f4802b 0x4f210cc6b90431 0x1ae4276413d8d72 0x1c2635c870889db)))))) (q (q (q (q (q (w 0x3ca035c6b900d5 0x9e427e40f38d72 0x1a762c2869c84f3 0x2c00a80110c0d) (w 0x37612580dc8d73 0x15cc12182bd0f7d 0x11e42938272857b 0x129c223427382c6)) (q (w 0x9823dfc47902c2 0xa8c2db47ef89ea 0x1fbc2a64825853a 0x151e23e85468fdf) (w 0x3ba413c29f05d5 0x8e40e0405980b2 0x3e40e04239845a 0xaec08a811100ee))) (q (q (w 0xb5c10882ec9053 0xaec3d181c09057 0x11ec38481ae905b 0x15aa417c1630566) (w 0x79c17448318982 0xea421548338ad6 0x130426f43a98ada 0x128c28f85d4906b)) (q (w 0x6922eac10b08f2 0x86417f413b8276 0x20de125881e834b 0x118241cc1cf0d39) (w 0x105c36d483b8996 0x8b40c181ac907b 0x8b60fd8462835b 0x115a41fc1011069)))) (q (q (q (w 0x1f5a25ec4bd02fa 0x101400a47d7892a 0x105c33a440587f6 0x210e0f6856a9083) (w 0x2116252831b088d 0x20d212ec25d0879 0xca41a748358422 0x205417e484780ae)) (q (w 0x187e095861e9093 0x572425c0890149 0x88c22e47e78fce 0x21360e5880e88bb) (w 0x54c0fc484f851a 0x21460aa843a83f3 0xc0c17e81d50dfd 0xc0e093875283ab))) (q (q (w 0x99a084c1270211 0x3643b647538536 0x99c38f861690a7 0x21561d3834e8e3f) (w 0x13ba42bc4c908c5 0x1e8410c48598992 0x5ac224485b85fe 0x1cdc079485d8642)) (q (w 0x110c29e82190636 0x147c34a40f3888a 0x25c28880f28d2b 0x25e251851f0d5a) (w 0x63c079c25b0511 0x8b62c1822c8d5b 0x214a17ac2e105e9 0x11dc04b458382f2))))) (q (q (q (q (w 0x69637f81a4812f 0x1d0a39bc33510ad 0xe9442c47438636 0x12a625484f090a7) (w 0x1e2242bc4ab0381 0x55439d47898466 0x1656264859490b3 0x1b42271c46b09c5)) (q (w 0x1134412485f882e 0x16e02d80ee904b 0x98225dc4bb0fd1 0x11dc42247e9829e) (w 0x1cde2388736908b 0x21722f4c5270bd1 0x11c42ca485d8a4e 0x92629582488b2b))) (q (q (w 0xaf2417c285105d 0x11fc3eb42bd850a 0x1fc623f87f08faf 0x1b8225dc4810975) (w 0xc1c3b940bf817e 0xd240d684b0860f 0x9540e0837b0696 0x1c0ec816f047a)) (q (w 0x146c1e6844104ae 0x103413885150abe 0xb34065826d0a46 0xbe2f4802e800f) (w 0x215a0b7c1370579 0x6b62ad855d0a7e 0x1334277423d8576 0xcdc1a74257874a)))) (q (q (q (w 0x12fc25c849a857b 0xd2e0e784de8693 0x99207fc0ff0531 0x4cc215429982a6) (w 0x110620b86d486f7 0x4400a800b0625 0x1444281855a8627 0x12c60aa871e8937)) (q (w 0xf9435e83e70d61 0x140e20685c489df 0x8f42e2c23105fd 0x11b426845e9858e) (w 0x7dc0e046e18866 0x10f600f843c8e3f 0x98a032c0651041 0x1f6c3f14773849a))) (q (q (w 0x1a6c06c86f7096e 0x207c2c3469b81b2 0x6043b085a7077e 0x743b781cb051a) (w 0xa0433e872303d2 0x164c125870b0fa2 0xf8442047db81b2 0x19743ed481f8ce2)) (q (w 0x207c06c824b0e16 0x1dea32ec44f0cfa 0x714177477b8186 0xb0a410c2a304ce) (w 0x5418642c382aa 0xc9419183690022 0xc8e09482ea861b 0x1a0a02dc0d700b5))))))) (q (q (q (q (q (q (w 0x1bac33f841707c2 0xf143a040d781b2 0x207a192c40d0a7a 0xc7c30740d781ae) (w 0x103429083cd0ef6 0x4ec3588633058e 0xef407784170246 0x1d8401880dd006e)) (q (w 0x3641408593031e 0xc63e882df0496 0x37621085711091 0x3e403084ed0c49) (w 0x10341048111033e 0x18cc17d817703f2 0x19ac35886d50ca2 0x105c06e8593102a))) (q (q (w 0xb740188289058e 0x2e43e8828105a2 0x2ec05e824b01b2 0x207c32e80d7089e) (w 0x35e29684ee8063 0x137a018c4170062 0x20a206ec5690fe2 0x5d43a2413b825e)) (q (w 0x1234161419f85be 0xa2608585570da2 0x186418fc0b90cc9 0x6fa277c5210962) (w 0x12ac0d241bf8b72 0x6962ad855d0a7e 0xa02271c51f09c5 0x69230cc24b02f2)))) (q (q (q (w 0x696290840d0262 0x69218fc31f0e95 0xb1c3c3465d858e 0x14f418646658a42) (w 0xa22186c10b0baa 0xa2629084ef0a26 0x12341e683150e95 0xa6c2ad855d0a26)) (q (w 0x148425880b90512 0xf3405c870c8513 0x1fdc1e643158a42 0x1f040d645d58896) (w 0xb1c0d28632835b 0x10243d741a58ca2 0xc42186c30d07fa 0x8c43e0436986d2))) (q (q (w 0x19ac20682888813 0x1c3601786748513 0x1c3420b82890da1 0x11c44294289882e) (w 0x144c18e83148e97 0x8cc0e0410b8216 0x1c3408582888467 0x12c2085c40d082e)) (q (w 0x47a144c521063e 0x5e43dd43158112 0x144c18e85d4863f 0x1e5c24685570a22) (w 0x144c32944b18a42 0xb0e29084ef0586 0x1b4401884b10da5 0xbc16786750586))))) (q (q (q (q (w 0xb1c341821f0536 0x105c335810b0db2 0x13be01886d28587 0x18ca161c40d0585) (w 0x88416886250116 0x12e4258856b0412 0x12bc29880310da6 0x19ac290855d0ab6)) (q (w 0xb0c08584170db2 0xc7e25c831e8117 0x144c144808b0da1 0xbc332848d0cea) (w 0x19ac341840d0a06 0x106c06e408b882e 0x12343cb84ee81bb 0x19ac36c808b043e))) (q (q (w 0x19d4085841704b6 0x105c206802f0aba 0x1d6c2f9408b8586 0xbe408a81a10052) (w 0x17ca014c0070196 0xa2085c40d0342 0xa6163840d0a42 0x18f20d0c80d0dd1)) (q (w 0xb3433d421d843a 0x1d72144c40d0196 0x1aaa134c51d04d2 0x120440942c38ade) (w 0x2ec2c442f988fe 0xe9c42544b1817a 0x140e2b7865c89df 0x147623d831d069d)))) (q (q (q (w 0x175627b83d108a9 0x10f63ba815b0879 0x134231ec285000d 0x7c21f465388f6) (w 0x2e43a9401f803a 0x144429087a50abe 0x1b840b180308cbb 0x1b4c287866a8ccb)) (q (w 0x105c0458763082e 0x36418f450f87c2 0x105c1f0866a863f 0x105c18f86d88cf7) (w 0xc7e1f0867b0a1e 0xc7c287c3e10da5 0x1d8c0d2431f882e 0x13720d2c4170d06))) (q (q (w 0xf840d2439d873a 0x1bdc2b38278834b 0x1ec41e983d104f3 0x1b6421784b90d4e) (w 0xf840d284170da2 0xf4e0e28796834b 0x36416c881b0fc5 0xe941d7800a8cf7)) (q (w 0x69633d81a48d4f 0x9ee3c2827b08b5 0x90c16187350619 0x1a0c23c84a30ec6) (w 0x11441e887de861b 0x92c14084b904f6 0xc3436c80d90fa2 0x1c64329427b882e)))))) (q (q (q (q (q (w 0x19d40b182c1050a 0x19ec20b868304f6 0x15a43c2427b87c2 0x692186c0d90fc6) (w 0x105c287831f04f6 0x15bc0148030834b 0x105c34181a50116 0xa431e80308053)) (q (w 0xa620b81a50d06 0x189213dc0310349 0xabc097814d043a 0x19ac01886330512) (w 0xb9420b81a50a5a 0x11cc34d421d8052 0x9ec01782d90af2 0xa417281a50a5a))) (q (q (w 0xb6434d4029843a 0xa61f08028843b 0xf2c3d7833d10a9 0x14341e383c50622) (w 0xa24065875c8513 0x1b642aa86470c4a 0x51420b808b0cd6 0x128c3a18665029a)) (q (w 0x11b4290831d0886 0x1b8413d816b0866 0xa61f08029034a 0x22e11385850b75) (w 0x1ada0d2c52f000d 0x214436f427b87b6 0x120c24084568513 0xc7e26487c2855f)))) (q (q (q (w 0x1e721e5c5730d19 0x12341e443d182ea 0xf443ac82808793 0x14be12580bb017a) (w 0x118422f80530315 0x19fc014868088c3 0x12343d384dc8aab 0xc435d85050aae)) (q (w 0x1abc35483ed072a 0x4cc17980fb0856 0x14f41fc87170c5e 0xf64192863087db) (w 0x1572192c3ed0052 0x17ea1ecc4ab058a 0x145c23443ed8052 0x3bc00d80ea87f3))) (q (q (w 0x27604e86e88037 0x1d22162c2c50dfd 0x1fa215bc53f056e 0xfc41ae45058552) (w 0x18f63e782ec8aaf 0x3bc12880370f51 0x18f413f82830036 0xe6415846658e2a)) (q (w 0x13d41e484468563 0xa941338263029a 0x19ee01486b08793 0x1c1a271c4a309c5) (w 0xddc3e4468d896e 0x107e2fc841e8d57 0x13422fcc2d90ded 0x1ba60a5814508ee))))) (q (q (q (q (w 0x1c44402830f0c7d 0x152c2a4829b07e6 0x196432281450292 0xfb41ed8602861f) (w 0x3c00980090cc2 0x115c1aa845487db 0xfb61f6864a86ab 0x4c2fd85290bd5)) (q (w 0x51400780090292 0x174c18b44558172 0x153c29b83f30b72 0xf0c0f1821b004a) (w 0x17f4094832305de 0x4c004865908aa 0xfb4331848f001e 0x9d4294864a8437))) (q (q (w 0x52431f821b0536 0x193a10dc0b9028a 0xc5c1ed85d10822 0x1a8421f841187e6) (w 0x242fd86590c8a 0x153a22ac00f0026 0x115412f83c30822 0x123c10d80bd0bf6)) (q (w 0xfb433186590c8a 0x86e00780130012 0x34c1ae83f10555 0xdfc3ae83bd082a) (w 0x112c24684b306d6 0x149418e864f0c0e 0x2ec2fd83db0dc2 0x2400981b9017a)))) (q (q (q (w 0x19140a58145001e 0x34e05c86630cb2 0x52c18e872d0895 0x149c13a829b0cc6) (w 0x192c0a4c1450292 0x86c32a80d30c7e 0x34e1f684d50172 0xfb42fd80cb0291)) (q (w 0x52600780130012 0x86e27a854504c5 0x137c1cb820f061d 0x86c3c184bb09ba) (w 0xdac402858b07e2 0x172c225848d0966 0x1494329831d0c0e 0x5140dc84d50dc2))) (q (q (w 0xfb433186450296 0x240a4861501a6 0x1954325800f0026 0x185c3fd863e8293) (w 0x52424784350b96 0x241f6866301a6 0x1eaa0dcc00f0026 0xd400f845d01a2)) (q (w 0x191409480eb01e2 0x198c0698149091e 0x83e0dc818f07da 0xa8410dc4bd0b6d) (w 0x1c2c391842f02b2 0xa1423a86150c0e 0x9042c881a70356 0x51c0a2801700c6)))))))) (q (q (q (q (q (q (q (w 0x34c1f686630cb2 0x3c00980090292 0x83c32081b9031e 0x49c07542ab80ae) (w 0x34c06880030556 0xe06980d101da 0x6ac3da84750cad 0x1eac12080370072)) (q (w 0x3b40938057002e 0x3c004801301d6 0x63c3228147028a 0x13741f8861a8073) (w 0xaac1cf8217093a 0x191401a80e70b12 0x190400180390cb2 0x198c24781b9041e))) (q (q (w 0x15e069814907da 0x1c2c21781590435 0x11d430a8607100a 0x69c0d5844d050a) (w 0x5c037824101aa 0xe402b80f1024e 0x19643228147028a 0x198c0698149091e)) (q (w 0x3c009800907da 0xc10786410372 0x185412583468007 0x1bc12081a7050a) (w 0x7c0788127002e 0x6e410786410006 0x198c0698149091e 0x3c004801307da)))) (q (q (q (w 0x17ea001c147028a 0x3c009800907ca 0x12342c540038006 0x4c1f085fa802f) (w 0xc328800f0012 0x7e1ed85fa8007 0x119422f82010911 0x8a420b87ae8073)) (q (w 0xd9c1b08363003e 0x15e2fd83e10006 0x34e29483ef064d 0x9c2073c529093d) (w 0x51e29185150aa6 0x131a0a4c33f063d 0x72417741a781f2 0x2d408641b9839e))) (q (q (w 0xa841e840b5815e 0x1cec28280bb017a 0x83e12582810e16 0x4f609e83330015) (w 0x9e210dc3b50951 0xfd42a4427188a2 0x14ac0a442798fae 0xaae25286fa8293)) (q (w 0x194a187c0c30799 0x84078431f82ca 0x5fa010c05d012a 0x91c3dc40418082) (w 0x256235814880bb 0x5261f580ab0eed 0x5fe03483370a39 0x149418e83c7061d))))) (q (q (q (q (w 0x2de07e80b6861f 0x1d0207ec1cb087d 0x71c176432787fe 0xb6433287210667) (w 0xad408943378252 0x1c7a089c22f0476 0x1c2a0e9c29503a6 0x8be3ba80bd003a)) (q (w 0x4bc11d82e10231 0xc374865e8233 0xcfe29384d6852b 0x31c02bc0570c01) (w 0xa3441c43618182 0xea438d875686cf 0xc9420382cd0266 0xc42b680290c5e))) (q (q (w 0xb042b881d48267 0x13d439741d5826e 0x20cc1bb873286ff 0xfa429987290a96) (w 0x1c1c1c485330a9a 0x128c23b88108753 0xc32f814b028a 0x51607182ea8007)) (q (w 0x52e0f386ef0fc9 0xa9c17481c90a95 0x13c0ff818a8393 0x47a027c4630726) (w 0x96405b41ff81f2 0xba628f8742816f 0xc9a15bc2e1056d 0x15bc04b42e1878a)))) (q (q (q (w 0x6b62b781ac812f 0x6fa193c47f06cd 0x4e408941bf8902 0x4e62b785e88227) (w 0x9a216bc2d70c79 0xa6c39542698a4e 0xaae18d82aa86cf 0x15a1bdc3fb06f5)) (q (w 0x73439d43b58016 0x9e21e1c2a90e56 0x9e62d785f70a66 0xf3629a83e90a99) (w 0xc8623683210891 0x1c12147c28f0705 0xe0e295843308da 0x1b921f4c0290d69))) (q (q (w 0x1b1435a83e907c6 0x74c08f43e387ba 0x2c605880f7021a 0x87c2df87fd07a1) (w 0xf461f086be83a7 0x58c15987090351 0x49c31642b3850a 0xace23c82b287db)) (q (w 0x1afc1f084170db9 0xfee1ff875c87eb 0x10462c9822f1049 0x1d84306821f03cd) (w 0x105606a85930eb2 0x17fc1a183f907ad 0x5cc25b84150032 0xe2c32687ff0832)))))) (q (q (q (q (q (w 0x71c16c87150406 0x33c373852b0dda 0x35420886790c76 0x164c37686cf066e) (w 0x1bbc16c87150e42 0xd0e20b812903de 0xcd400a801105cd 0x1424289853d0be2)) (q (w 0x1c3c21483ef0ab6 0x79c26a873d0af2 0x16b42d8861306d6 0x1d840c080190b4e) (w 0x19343ff841902e6 0x14b421083430406 0x71c209829b05ca 0x164c19b80d50822))) (q (q (w 0xb6438a81ef0dde 0xb9e22781290e42 0x1c443eb83f30a91 0x1c1c14f84190296) (w 0x113c173814b8a66 0xb6420986ef0b26 0x1c8409481ef038e 0x1bbc2c9814a85cf)) (q (w 0x52e0e382d90826 0x88c1a080650c51 0x184c1b581e70d72 0x169c2d686070b62) (w 0x5cc3b081810032 0xbcc32687ff0832 0xe2c0a583430406 0x1b1431b86770cda)))) (q (q (q (w 0x33c0e38413082e 0x164c19b80d50822 0xb6438a81ef0dde 0x19617381290e42) (w 0x52e0ed83810969 0x162a0edc5af0d2d 0x8fc11941e787de 0x6e60dc872a83df)) (q (w 0x14cc2c583270a99 0x8ce283855e8447 0x1e5200bc3ef002d 0x19ca11fc2470776) (w 0xf84338867507b6 0x6fc0ef846085cf 0xb9e1738670864f 0x1d521a1c0d90fb1))) (q (q (w 0xdfc2b5437386e6 0xfd21bfc2d902f2 0xd0c3dd43818052 0x104606883a087f3) (w 0x702012c02503b5 0x21c10682e1052e 0x1e403b86550112 0x38406f85f483b7)) (q (w 0x4bc0ed811e81bf 0xf843684105820a 0x1bfc342829b0646 0x1dc32a810505a2) (w 0x26e04d8392820b 0xd040fe820500aa 0x3ec07080110242 0x4bc3bd81110bea))))) (q (q (q (q (w 0x1e4043810500ea 0x41c06f811a83b7 0x21c03a812f03b6 0x41e201885e81bf) (w 0x217c1d580510149 0x1dec2fa80110092 0x4140978087020e 0x12607d807900ea)) (q (w 0x292026c04d0135 0x7dc0268055071a 0x12409081fd040a 0x4442fa80fb0022) (w 0x1e409781070ef6 0x1b0c043810500ea 0xffc3c0404981be 0x1b0c05b8082809b))) (q (q (w 0x1b4407c811b082e 0x70407c81110806 0x1d403b86550092 0x414026820d0112) (w 0x47a024c079025e 0x17d40408103025e 0x14603a80490186 0x4bc08d80cf0df1)) (q (w 0x20406582e70206 0x1d402480c30bea 0x126359805105a2 0x1b8a028c0c30d65) (w 0xa6c15d83ef0e52 0x21c028810d021e 0x3dc024812f0caa 0x14607b812f0236)))) (q (q (q (w 0xad202ac3ab0809 0xc8c342408385c6 0x28c02a86d10106 0x2d4058810f0536) (w 0xb440288117015e 0x3dc024812f0caa 0xb6414d832280a3 0x1b4418a840480ab)) (q (w 0x4bc057810f00aa 0x47402880f70092 0x20e02880f7025e 0x1a1415a8087023d) (w 0x3dc09786550106 0x2d408e408380a2 0x4bc07b80510106 0xafc17340498092))) (q (q (w 0x20e20b86ae80a3 0x140442d408787ca 0xf7c043409b8a0e 0x3940cd408781ae) (w 0x34406a81f90e16 0x5e43a2861905ba 0x2c61ed86ca815f 0x1aec1f086d9082e)) (q (w 0x2de16f836c816b 0x7ca06bc22f0eb1 0x55410740df8dde 0xa3c0f4884c81cb) (w 0x1ef2081c28104fe 0x93c3ee410582f6 0x1cac0e68266820f 0xad43d1410d8552))))))) (q (q (q (q (q (q (w 0x43e09882310432 0x1d7208bc3810d7d 0xf6c114411b87de 0xfa4362411d8e6e) (w 0x48633d86c0823f 0x1fb20bdc3750e05 0xa9c2dc41db87e6 0x1acc2ac86be83d3)) (q (w 0xf601e82e683ef 0x7e6200840f0ead 0x9220fec0c70ebd 0x1bac3a380cf02e6) (w 0x6461258190840b 0x83622784b7064d 0x83e16c82a50321 0xda2114c7690c41))) (q (q (w 0x441da42318016 0x14e420f4249802a 0xa5e1c4841e849f 0x1f5a118c0110461) (w 0x103c12442bb897e 0x105c35843158802 0x4fc3ac86f88647 0x1c8c29785b2864f)) (q (w 0xd0612585930a0a 0xb9a15fc2bf05e9 0x14043cf40d381a6 0xda61f0866685eb) (w 0xc06180840905f9 0x19ac3be83db0ccd 0x1f243b3436986d2 0x175413887ba86db)))) (q (q (q (w 0x9c606c84b9061a 0xdbc20e82df04f1 0x14cc20d87070dae 0x6e60dc82d486eb) (w 0x1382065c0cb05cd 0x75216ac4c10202 0x192c018862f050a 0x75601483cf0242)) (q (w 0xf2a1c0c56f07b1 0xfe21c6c407076e 0xe34090439382f2 0x1aea1c6c3cf082e) (w 0xe3635a838d04e2 0x17e41a1c4530685 0x364186838d0cfe 0x17c0e9430d8d6a))) (q (q (w 0xc1c35d86b30cce 0x11b423a82510086 0x9fc14180db08e2 0x1a4416c821d09f6) (w 0x2fa0e9c0d90d6e 0x13e4128834902ae 0x36c37b841d0836 0x5dc0ba80d904fe)) (q (w 0x82420e80dc817f 0xb4416e80db85fe 0x2fe0ba80bf01bb 0x5d405f80dd0fc5) (w 0xb4416f80da817f 0x2fc140828304a2 0xc8c06c8571026e 0x2fe31786910d66))))) (q (q (q (q (w 0x70426f853f0f31 0xcd4027822d096e 0xbfc3ab82090746 0x4842b88137064a) (w 0x105c174814105a2 0x2fc23684330d36 0xde4317864b0cce 0x74c2aa82c10a86)) (q (w 0x13e1868031079e 0x48205fc41703a9 0x13c35d84170266 0xc340e98555017e) (w 0x2fe014804f879e 0xb9a06dc2c905cd 0x9bc17340dd82be 0x50637982e68267))) (q (q (w 0xb9a0abc27505cd 0x96c066415f84da 0x31e06382e6819b 0xb9a060c0c105cd) (w 0x9ac17340c5818a 0x5de29382e682eb 0xb9a0eac28505cd 0xae4173420984aa)) (q (w 0x58e0b182e6845b 0xb9a0b4c16905cd 0x96c143416b82d6 0x5b612d816c84ab) (w 0xb9a0b8c25b02e1 0x1c74173426b859a 0x9be38b82e684db 0xb9a13ac71905cd)))) (q (q (q (w 0xde417342858716 0xae61ad82e6850f 0xb9a13bc27705cd 0x173c17341f583ea) (w 0xb2626982e68583 0xb9a166c25b0b35 0x13fc173402f805e 0xc8e41782e6861b)) (q (w 0xb9a139c27305cd 0x1c173416f82de 0xc9642e82e6800f 0xb9a018c25b0061) (w 0x694173425b84d2 0x51e0a382e6834b 0xb9a073c0e705cd 0xd841734269867e))) (q (q (w 0x7f60fe82e6866b 0xb9a159c2b305cd 0x21c35e42bf857e 0xc86219832085cf) (w 0xcfe36287c50741 0xa5e29982970ad5 0x1aba1adc75901d9 0x67c3fa436187c2)) (q (w 0xa621bcc24b0502 0xb741bc4299817a 0x54e0a9814f0e8a 0x123c3e6880306d9) (w 0xa34080880686db 0x1cac3e684df1006 0xdbe299836f0e0e 0x8b6104822d02ad)))))) (q (q (q (q (q (w 0x7a2164c1d50591 0x743f341e9853e 0x92c140826502fa 0x15cc121854682fb) (w 0x18bc0b7867e86f3 0x1f8a0b7c64b05b2 0x1c1c1ee86af0686 0x120b7c6bb02de)) (q (w 0x82407f40058c92 0x3cc1b587570a82 0xbf409f84c90432 0xa6c0e784e709e2) (w 0xfbc2c5854d091a 0x4dc20e841b0856 0x874168867f0ae6 0x192c35b84710d36))) (q (q (w 0xedc317852d0d22 0x3ce02786bf0a66 0x3cc06c83930d69 0x20c35886af031e) (w 0xdec3a5875681e7 0x15cc09b82430766 0x1abc317821d0cfe 0x20c35883b708fa)) (q (w 0xde400b86a881ff 0x1bc40b740178ae6 0x19fc09b80168433 0x1ac407f86b50432) (w 0x1afc31784d50106 0x1a6a00bc6af009e 0x4de23a80ff8ad2 0xdb210cc41706e9)))) (q (q (q (w 0xa3c34e81cb0f5a 0x1acc2cf80e50ece 0x3642a1846d03a6 0x4dc33380ff0982) (w 0x1ad435b86910432 0x4de357841704e2 0x1aec07980170ccd 0x13e43c64017826e)) (q (w 0x4de1ee86b081e7 0xb1c04b41d3807a 0x12dc27487e0843b 0x5bc40b86b10aee) (w 0x14b4164867f05b2 0x14cc2a1847909aa 0xa9c0ed86b084e3 0x1a440b788170772))) (q (q (w 0x5be2c585330a96 0x9c09980b30bf5 0xc8c0ea82c10096 0x12340b7867f0566) (w 0x5dc26a864b04e2 0x354048402782c6 0x1314390833703d2 0xf7438383870d62)) (q (w 0xf3c34886b70f96 0x832048c2d9002e 0xea41c482a7053e 0x1adc23584330e0e) (w 0x1ad429584d50d22 0x199c048820f03a6 0x2ce16c8017079e 0x5c35b8065026d))))) (q (q (q (q (w 0x1a343024137831e 0x1aec0fb81d283b7 0x150c09b86670166 0x1ad40ed8017079e) (w 0x9a09bc2d9002e 0x1e9c3a882eb0536 0x1ac433381290e0e 0xb6400b83dd0122)) (q (w 0x1c1a013c137089e 0x5ba048c44f0f4e 0xa9c15284c30932 0x1c1c17588270826) (w 0x2cc35886b30252 0x24426a83dd004e 0x5c34882d9026e 0x9f419780f2804f))) (q (q (w 0x1f52048c179032e 0x82059c31b094a 0x1624113807f0736 0x179c2dd8599040e) (w 0x5b2010c3c10bc6 0xa94105407f83b2 0x11ec0b1844681e7 0xc04162879a826f)) (q (w 0x7c43a2416f8ade 0x2ec0bd41d383da 0x10bc21d870b00e6 0x3ce079868080e7) (w 0xb3418883a502fd 0xc7414a83c70462 0x105c311417b88ee 0xfea0ecc12702ff)))) (q (q (w 0x76421441db8196 0x32c07341d987b6 0x1df4084817e83e3 0xfbc1e2875d0172) (w 0xf6c1ca83bb03b2 0x134403f844282ff 0x14940bf86a70626 0xe941d78477063a)) (q (w 0x5418880d280ff 0xe941d786a70022 0x7641f7807f03e2 0xeec1ca831d052a) (w 0xff 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16980418723),(2,26296719418054668005195780),(3,139102516609076),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,117661972275321),(13,2147663877),(15,118207298977924),(16,686637329786136758231175581648260012674767009756697739270),(18,32039854985043497856811029),(19,116556622143553),(20,139102516093015),(23,140754468642868),(24,139103723774005),(28,74357793388417197140459718),(30,1026874047126208553),(32,56631425908743),(36,1026908136081072228),(38,8080633274370245255316),(39,139102448984151),(40,12953559092),(42,12684369985),(43,131951194325124),(44,17593662578695),(45,47831507533831),(46,9445818439365111021713),(50,4464589503479815872552),(53,76473561164703735578198178),(57,463926290513428486),(63,8892362084954687209569),(65,14363033697),(67,249),(69,277330607474187983474303238160),(71,77380144655278989489987729),(72,98531254715223914974617632),(74,1085494519158989007),(75,9335137994714264338594),(77,5192903521998979395646350729412767),(78,16107003952),(79,66800826099900788803485832),(80,7674638250120938897544),(84,2435204417556077133828),(86,563012082607079492),(87,477438189779722281),(88,131955690438742),(89,1099010815599329485),(90,1966192),(91,6912622639),(95,16979533911),(96,10000425012),(98,117107988783156),(99,10000310324),(101,14295408692),(102,954845044417790005),(107,1787965339506835479),(109,12684992564),(110,95119098552372),(111,495430047025643534),(114,37782843027600637939752982),(115,8117553797861739757620),(121,66801047699544089108652085),(126,486444289657118765),(127,127558851878999),(128,8187682863),(129,37480611406061045452939286),(130,3557154823),(131,549493036447866899),(132,53329065574417),(133,626473226597592426628607377556),(134,68723033874452),(135,72845898068465885713260692),(137,66498041319243261653688460),(139,138546787590231),(140,58337201673478511736791182),(141,1031441426750275677),(142,72846304009445292035588182),(143,1139537163924217958),(144,1139533865389334624),(153,9002857885867223318580),(155,1062975419295539252),(156,626471413245720453040263413920),(157,76472675441733133778714769),(158,981902929958592674),(159,32039854985043497655459884),(160,101166680678452),(161,4501496501875354517541),(162,292768064666263573),(163,9482766002593492795444),(164,32039707433610006298640405),(165,138554371768461),(169,3911007010341641306149),(171,9002857882567748780084),(174,10773348923201055662084),(175,846777896022474804),(177,125905424130100),(179,2271899778577775274351287710793772),(180,125905692565556),(181,125905155432500),(182,774711505958502453),(183,76473450290564717329252511),(184,1026915284114505781),(186,101715899752500),(187,16443547700),(189,596756317982466028891792244789),(190,17614360279944850675042629406980997129),(192,10847144907794660253702),(197,95668787273862),(198,126455515504774),(200,292768064666509353),(202,68723839295520),(203,2751725575),(206,1824016129711505474),(207,3557154857),(208,131948576514089),(210,1157564209166983220),(211,1022421581635739807),(214,76473561187221734990135458),(219,1806001728584532012),(220,122106119944513272890753056),(223,33854018585804027250196524),(224,102266259734690),(228,563017027993190445),(232,76473450268042321884119185),(233,7449518127),(234,106115288604724),(235,596758434119235748101247860910),(237,1031444725486993460),(240,62127776063527),(243,14832083052),(244,15089999660526313381934),(245,3355828239),(247,1085469776657268881),(250,77378373727300121617637428),(252,139103053709518),(254,116558232862772),(255,855786744276312206),(257,37480611392548597437677612),(258,8560329699925942607925),(259,1783483733065171010),(260,12550823988),(267,563003284902903825),(268,4612194985665534550082),(269,77380587593332631518183569),(270,1139543212245393570),(273,4612100384781706362926),(276,954842292349837353),(278,1098981124422664244),(279,3557031941),(280,981900731069595794),(281,9335178530961013309619),(284,1085469776657326242),(285,869296994543485073),(286,77380587606848379209236642),(287,8892199926227688104071),(292,131956026753228),(295,37178380095286322009833538),(297,5838782483),(298,136352328261685),(299,9445818460806728515759),(301,5071211536631588105249930263961652),(302,3726683693039764267029),(308,8892375604550803234868),(309,16980090932),(310,69219120699700038520176692),(311,1153060609606778932),(313,72846230123373860127670324),(314,1022420481855488052),(315,9445687834975513509904),(316,20771479608896829021816516559608692782),(317,1761387),(322,118208171499572),(323,16442687540),(324,8412201745201760739369),(327,4094124054),(328,53881573187643),(330,15369674915),(331,309517049897745089800708833342),(332,29140413915141),(341,1099010815733571789),(343,7181492262),(344,508967237811183693),(346,106115557081250),(347,9334921798841399500947),(348,77380587498732847335899188),(349,309519166071417308204323258414),(350,8560226112736332939399),(351,1126006022265364532),(353,76473450484245892672528553),(357,562985690770808864),(362,67077793251375),(363,35737282281494),(368,137453652058271),(371,1736824),(372,1139538264443338957),(377,139102919516319),(378,1130524467044843668),(380,16107003984),(385,53329065590801),(387,2619730404538371325956),(389,216060880781411),(390,1112492474402897972),(391,125908847075475),(393,124809201172684),(394,139104328851662),(395,178125984538628),(396,8117490733720645304465),(399,1031448573777354885),(400,1099005318040682629),(401,8449478073406662443060),(402,1044961022799028276),(403,8052379083141750634639851616829444),(405,563017030409134125),(406,1468229559387799623),(407,1468220762757849094),(408,12027628455864977121286),(409,292768064733552672),(410,131951395651636),(415,313095336566298996509155050693983224348676),(416,37782842842948655171092521),(419,454892702778163205),(420,4169464099250867585028),(421,508967235126427693),(424,7382483003),(426,12027772588649064611918),(429,1787965337292046340),(430,15053020595190753755202),(432,15101247574),(433,932334193106534532),(434,307042076661112988414421516332),(435,12684599404),(436,1376296),(439,4612194985665668923458),(441,68727664648261),(446,56629211316271),(447,60480052273193),(448,1139543211641413805),(449,127008962699430),(450,7583948848),(455,77380144848956866029813934),(457,56630687637526),(462,508967238280781841),(464,2150190453584585924434242635448324),(480,1751949738842415122),(481,8389042221),(484,70126147029208501911461908),(486,8389353532),(488,16913277052),(489,508966138433347621),(497,139103657795686),(502,1134986279256858657),(506,16912449623),(507,4575269962972995878978),(509,1031444725486993556),(520,2150190453584585924434242635489284),(527,32040076400021076062076994),(536,213861857525859),(542,454917441991213061),(544,15033262167),(547,1062977070777794724),(561,1071984270166769830),(563,55528894308372),(579,14429978688),(581,77380587593332631719485585),(589,1153060608063275196),(590,62128917282833),(592,35738288988177),(600,1842008535035191302),(601,1135039063399170220),(616,1044961022799683748),(620,68727060865084),(621,1639378441399312433),(625,1139543212379906212),(630,477902286077402023408285507729),(631,7637744768021773295752),(637,47833453936662),(641,9335137985918171103391),(647,126458132217952),(663,982956430162043181591093911573),(680,4362485782),(683,1010196854899879905402200621122),(686,1153060608667254972),(688,5838733332),(689,14905478179344817471538),(690,53330676203540),(701,1751936540138848260),(702,5839142982),(703,1769950938648330244),(704,1787965337157812228),(705,56630687735849),(706,1751958533056086060),(707,1769972931565568044),(708,1842008532686258180),(709,8389492828),(711,3252489),(713,67),(714,1108018014988288207),(715,1071984270166999255),(720,3318049),(722,3252517),(724,3285287),(728,14499618272979467206722),(729,1783483730447679532),(730,14794766178158820032578),(731,1819512527466643500),(732,1842030525603495980),(734,16913195132),(736,3350833),(738,77380144655278989490118816),(739,6912761897),(742,2679109),(748,3252551),(750,14942340130748496445506),(751,1824007332880343058),(752,14610298737421724516418),(753,1787978535861379090),(754,1801489334743490578),(758,14647264289761727758386),(759,139104395829441),(761,1139548160517644476),(764,7382507542),(765,116558031536260),(769,963850593599782998),(770,130857387729111),(773,35737349513248),(775,1008886589873487968),(776,15100198979),(782,70125593703468927250366550),(783,508960088569397265),(789,1062977070777933988),(801,59380540940324),(803,62125158727697),(804,5839044627),(806,4094124070),(813,454896551270432809),(814,626468994877572400713564594212),(818,32038969482773466383122454),(823,4362567728),(829,1139533859148005463),(830,5838635016),(836,105561505751093),(837,8187830325),(839,9076766473646993825927),(841,219908097597458),(842,9335137996365948010660),(845,127558851682366),(846,32038895677780574549164076),(847,1153060607593439420),(849,8389484636),(850,68727060881470),(853,32947139726638968994381890),(854,136351857418281),(868,27204004155144888637243396),(875,901179),(880,127008962683044),(885,4362510358),(887,401455),(890,62129319690299),(892,4161183766),(893,9003096605238333579460),(894,1067469668241768548),(895,869299742987010207),(896,8892253978219376681096),(899,8389509182),(901,3557064724),(904,262470492037476332793191841836),(905,968383332164452484),(906,507923),(912,6510092348),(913,4026966036),(914,62126769381408),(915,68723839246368),(916,8389361724),(917,8389492796),(920,8560320698775009263749),(923,132506654990502),(924,623995533130310267332200071364),(925,4026966052),(926,123314603042287727034376258),(927,15033098307),(930,4161183782),(931,4362510374),(933,1153054011261837488),(934,16711860310),(935,9445602261634255175839),(940,218257487486980),(942,1031445275242807444),(944,252559716987521837668862312452),(946,138552827412577),(949,1071970524056510609),(950,3557081110),(951,5838544903),(952,1139543212245614785),(953,32989308690452),(956,7121298999747529801887),(957,8117526762517664358547),(959,32039744295566358048260140),(964,72845455265533977341075592),(965,8117414164280642797713),(966,56631426072617),(967,1085494518957662374),(968,59380540940356),(969,936845490254913669),(976,9224227824150620029087),(978,1022438075987951764),(982,55531578957860),(983,1008926177124515936),(985,8117414159882596286597),(987,62129655570512),(991,1085493417432424617),(994,6912647215),(995,454892702778335252),(997,56629546983465),(998,7584186447),(1000,5838979125),(1001,9999654948),(1005,459414994304696340),(1007,53881573204018),(1008,53330676531248),(1009,5839044670),(1013,68727060881473),(1015,563000534983155748),(1016,279807395833728110513388732462),(1017,2150190453584585937947240675246101),(1020,68723436593188),(1024,60480052314153),(1028,262474118076930293647676858374),(1029,544755279439118145865087320196),(1031,37480611406061045989883948),(1035,8188182593),(1036,499956188252192790),(1038,26391030702085),(1040,292763115857379348),(1041,1139543212245418148),(1042,2150098845719558045365482201071620),(1045,62126769430560),(1046,626464157218722869561577955476),(1048,67077793103919),(1050,62129655259183),(1051,7181320245),(1053,74357830281905344559308966),(1054,136354475212887),(1055,67077793480751),(1057,67074370428967),(1058,132506520756388),(1059,1044949475913162761),(1062,37480611406061045989883941),(1063,37480611406062145702838309),(1068,55529364168745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676025,get4 s2676025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1d74016816d0195 0x1d72069c42907de 0x5342c583ef0fa6 0x5fe246807f02c6) (w 0x105c0ecc2e10c61 0x110c0f8c3130a22 0xf6c23b852502fe 0x5fe18e83a5075e)) (q (w 0x46e3f780b90235 0x7de18e82a50792 0x1d7208dc11b04cd 0x1342105c1e70196) (w 0xebc23b817f03e2 0x188a0bfc3db074a 0x7c61f68029024e 0x4dc221814d0cb9))) (q (q (w 0xc7429284a31046 0x10a41f7876508ee 0x5fc0f8807f072a 0x8c203fc3db0776) (w 0x1c2a0bfc3c7078a 0x2e41fd420d829a 0x72c150817c841f 0x1f6c391870b0cfa)) (q (w 0x1b5421a820f01b2 0x48436e818f0f5e 0xe940bf807f0d82 0x5f61f083db075e) (w 0x6c3b783070009 0x94c06c856101de 0x139409281ab02e6 0x58c19181370d06)))) (q (q (q (w 0x11dc18e829502fa 0xeec3128699069a 0x5fc03f83db0d82 0x161f083af074a) (w 0x19ac030820f0cf9 0x1b041dd86250f5e 0xe940bf807f07b6 0x1d7203fc3e1075e)) (q (w 0x1fa0bec3ff0186 0x8340d54005800a 0x183c034834f00a6 0xffc0be875d0192) (w 0xf243418243000a 0x48436e8477041e 0x76c1f0831d07b6 0x7042bb825680a7))) (q (q (w 0x9cc11681d50472 0xf9429282950196 0x1efc1f083db0242 0x1fe23b8163063a) (w 0x1eba0bec0690579 0xf840b1884500fe 0x30c1b1407f80a6 0x140be82950192)) (q (w 0x1d72064c31d08ee 0x123406481db83ce 0xc7442284470f5e 0xf6c09086dd08ee) (w 0x18ca064c3e100a6 0x1c1c0e082d10f42 0x144428c84b7099a 0x162c246844309d6))))) (q (q (q (q (w 0x90c061875d07de 0x46c0fb829b0d06 0xf6c09086dd0a4a 0x5341f0807f0f7e) (w 0x11dc002817d06c6 0x3240b28295063a 0x46e152811a8187 0x1c1c16e83c30efd)) (q (w 0x13ac0eb84b703be 0x129408d86830486 0x30c3d7836b0556 0x14c03f80c9029a) (w 0x1a6400284770a4a 0x48436e86c10daa 0x58a029c3e107b6 0x1344059831f02f6))) (q (q (w 0x14940298517078a 0x160c369405388ee 0x2cc118859500ff 0x143428b83c7078a) (w 0x19ac1ed86c10a4a 0x76a061c3e100a6 0x1234253816d005a 0x48436e80c300a6)) (q (w 0x1fa016c3e107b6 0xc74292802d0df6 0xf6c36080530cd6 0x160c360402d87c2) (w 0x14c33586e10da6 0xb601683e107b6 0x1fe2538169088d 0x1434221848d0415)))) (q (q (q (w 0x11dc18e85250a16 0xf6c09086dd005a 0xe4c36940c387c2 0x20ea064c0d90cd6) (w 0x3140e0860f0312 0xfbc12d875d0a82 0x12343d7817f0b16 0xaac37d8595064a)) (q (w 0x30c06484330dc2 0x1b74029802d00fe 0x149414a86c10242 0xf841ed8477063a) (w 0x242029c417005b 0x65c19788010ad2 0x14342ca817e80ff 0x1b1430e843301a6))) (q (q (w 0x12940168477086a 0x176403f83db094e 0x108c20c8207084a 0x1b3c334858b07e6) (w 0x164c1ed80530d8e 0x14e251848d005a 0xc9a03fc0cb04d9 0x10641038425045e)) (q (w 0xa6c03f83c30b26 0xfbc1f983f10e56 0xf6c36386cf0b16 0x14c251848d005a) (w 0x3ca029c02d082e 0x1fe20b86cf0586 0x164c05e8417067d 0x1a8c27e80ab0496)))))) (q (q (q (q (q (w 0x1fc29983c30ff2 0x2e43ae826107de 0xf6c09b824b0e16 0x145c37d802d000a) (w 0x5342928443085a 0x11dc18e8053088e 0x66c423845880ff 0x24633486c502f2)) (q (w 0x242055c0d90725 0x10b40a6807f082e 0x14c22186fb088e 0xf6c23b831d0a4a) (w 0x20f2002c02d000a 0xb61ed86cd07c2 0xbaa029c00507ca 0x5a40ab407f8372))) (q (q (w 0x30e27c825c8123 0x1dca062c40b0631 0x31c08a40c9853a 0x71439d40d380ea) (w 0x46e19982ea81e7 0x4de3a2803f0df1 0x3f20b6c53f057d 0x13c35740fd839e)) (q (w 0x1af20bec3dd02f7 0xf840be817f87ce 0x62609b876082fb 0x66e16f88430e89) (w 0x15ea0dcc4b70b2d 0x182a0ebc0d101aa 0xd7403f81e90202 0x4ac10b84130bba)))) (q (q (q (w 0x6bc1b4407f8a66 0x6be028815e8257 0x1ac20b1c16306d1 0xa341a84005800a) (w 0x205c1c481be83b7 0xb7c41841bf89ea 0x79e1b8824e83bf 0x4420f4c4950f6d)) (q (w 0x7e2060c0f70182 0x105c30740f7881a 0x7e623e836883ef 0x7f2105c259056d) (w 0x47c17341fd8196 0xe0018096841b 0xba04bc135047d 0xb3c0e841a5834a))) (q (q (w 0x526184814883a3 0x920b3c47f02cd 0x130415d4025860a 0x26e098809a841f) (w 0xda210bc23506d1 0x3741b44227846e 0x8ae115836881bb 0xda2118c24106d1)) (q (w 0x11e41b442358486 0x8e62378368846f 0xda211fc47b06d1 0x11d41b4424188e6) (w 0x7560ea83688487 0xda2122c24506d1 0x1a41b4406f80de 0x60e0c1836880d3))))) (q (q (q (q (w 0xda20c2c18506d1 0x5841b44187830e 0x5960b2836882c3 0xda2036c06d06d1) (w 0x6a41b441a38346 0x6ae0d583688353 0xa2a0c5c18f0315 0x71c332418f831e)) (q (w 0x26a127c2ed05d6 0xf840fb409b8dfe 0x7e2fd801f0c06 0x6fa045c1010115) (w 0x9fc141825103da 0x14cc16c88170656 0x18d402486268203 0x6fe00b86be8093))) (q (q (w 0x9920f6c3d10db9 0x7605e80ed003a 0x1c42076c34507ad 0xfcc20c842305aa) (w 0x11c05141f78a66 0x32c0d74047814e 0x15f4228876c8147 0x158a053c4f701b2)) (q (w 0xa410641af84a2 0x572106c3cf0062 0xf6c35842518046 0xcf40c3846284af) (w 0x10cc0b28730830f 0xa843b941658472 0x9661c383d48473 0x12c0e080dd0255)))) (q (q (q (w 0x61441d41838306 0x58c223425b8482 0x60c0d4425d846e 0x44005801e8307) (w 0x89c0ee400b802a 0x1112008c16100ee 0x5628f84af02c2 0x1b9a03bc8210821)) (q (w 0x214124416187c6 0x11e02380a500f2 0x57a03cc0890015 0x35c075408583fa) (w 0x46257801081af 0x146c19a833b0d1d 0x13aa0afc13302be 0x11b417441dd8296))) (q (q (w 0x1c4c34742278866 0x1ecc0ab405780ae 0x192c02b4249818e 0x5dc06d809080af) (w 0x17c40e867c8123 0x15340e7854881b7 0x9b61ad85b284cf 0x159210ac2150595)) (q (w 0x4a4125837d00ee 0x4a41178723053a 0x24007801e80ef 0xfdc21440098026) (w 0x4e3ac876c801f 0x9c6385884d0e45 0x1fe0ca807f0115 0x4bc38080790149))))))) (q (q (q (q (q (q (w 0x15bc163805c80f3 0x22e1d6800a80bb 0x1e6122870100f2 0x2962428481102d) (w 0x1e40d181d10dfd 0x8c4179816f00ba 0x76c407405d8012 0x64409b88248347)) (q (w 0x9920c8c19f05b2 0x1e20e8c263109e 0x14541194079825e 0x8ce094872683b7) (w 0x4e2008c2cf0021 0x241c081310dfe 0x84e10984e08273 0x9ce09882e305fd))) (q (q (w 0x44c09d80750199 0x13b417d81bd0416 0x1d60048131058e 0xe04163809b0271) (w 0x78406f409b8012 0x16ca066c2df03d6 0x1d6406fc2a10552 0x4e600481c08227)) (q (w 0x1d3a0dec0090dfd 0x2415a41c18012 0x82e004823a83d7 0x13b209ec0090279) (w 0x24035423b8012 0x8f6004823c80d7 0x6b213ec0091059 0x2409d41ad8012)))) (q (q (q (w 0x9fe00485028277 0x7ba08cc0090231 0x2408741ef8012 0x7d600481f4821f) (w 0x8720b7c00902dd 0x240c1421d8012 0x85c0de82fc8013 0xcba0c1c1c10262)) (q (w 0x1cf40f4421781aa 0x1af20f4c413033a 0x41c1d0428b805a 0x1660938058820f) (w 0xeec026878903d5 0x1ca4355854a851b 0x8ac0f542958a66 0x10842ba81c10306))) (q (q (w 0x7ae178878a8383 0xa7e25684af00f9 0x17120f5c1eb0379 0x6b61c081ad037a) (w 0x59401582f50215 0x103409d402b822a 0x596043828a8217 0x7a153c3a70015)) (q (w 0x4e2034c06d00d2 0x1e240c6406d83fe 0x9fc31b418d8356 0xaa62b4821883ff) (w 0x169c0d981810c99 0x3442e1857f055a 0x72c2c9810303ae 0x16cc40480128207))))) (q (q (q (q (w 0x74c06640138b26 0x4dc40440cd8496 0x5160a2826283a7 0x1be407a87590b39) (w 0x14ec16e82930826 0x2ec39d80230b26 0xf4a07ac24b04c6 0x8c05d83a1039a)) (q (w 0x164c125873b04c6 0x7360e3834a8047 0x10c427e83eb0781 0x176a0aec15d0b46) (w 0x1d20ebc2250b82 0xd0203ac13b05c6 0x47c373413b81ea 0x1bac0688190823f))) (q (q (w 0x64611c826c81a3 0x1b3a112c17d0d7d 0x22c245417d82fa 0x23c0d681bd07fa) (w 0xb1c2b78521026a 0x90411a856f0436 0x8f424d825a8117 0x18c4295840d058e)) (q (w 0x22e290856f0116 0xa22047c1610da5 0x5720b0c47f0906 0x1c8c39d80bd0176) (w 0x5761e1824b0a66 0x1c5420986c90521 0x86e15080f4835b 0x104211ec24b0fe5)))) (q (q (q (w 0x1b7212dc24b06fa 0xabc057426d8cf6 0x72c38540af82f2 0x3cc33741cb8e46) (w 0x94439140f38546 0x16cc2d2880f0e76 0xc2c2ef829084a3 0x4dc0c085a70b56)) (q (w 0x3d420987150e8a 0x1a4c27e428985ba 0x169c2d4830b0527 0x1c543a281370302) (w 0x94429d824d05ba 0x137c1cc83648303 0x1bbc06685390832 0x9360c084c10336))) (q (q (w 0x137c1c28371083d 0x14e426086ef019a 0x60412680cd83be 0x74409b81028303) (w 0x92c3858723068e 0x6260c4874483bf 0x16dc2b482b10339 0x2f405d818905ba)) (q (w 0xe72126c18103be 0x137a128c7110fe2 0x13f2049c4dd0126 0x52612885390292) (w 0x5241ab85df0fbd 0x15a40498491086e 0x1db401b80ef025a 0x203c2d087590e76)))))) (q (q (q (q (q (w 0xb742db85b30026 0x77c05e80bb0312 0xd407840938496 0x50c130403581d6) (w 0x50e0be86c0825b 0x24a0a4c2250d61 0x84a049c181049a 0xab4131417d873e)) (q (w 0x104c2ee84f50b92 0x84e0d984191062 0xd1c27c84270879 0x3c401a8062849b) (w 0x93410384270b1e 0xac410981e309c2 0x7ca01ac4c102fa 0x7ca01dc03f0076))) (q (q (w 0xec07780370066 0x112019c00f09b6 0x109c0f084e103ca 0xcb401980e901c6) (w 0x10e430484b10bb2 0x13cc2ee835d0bc2 0x10644188413004a 0x4b2019c4c10562)) (q (w 0x178c06182ad0ace 0x17742f080250b92 0x13841cb84130176 0xd401981e309be) (w 0x33426081b30562 0x592012c1810126 0x74c3a3403380ca 0xee064803585b2)))) (q (q (q (w 0x2f405d82d90311 0x1f840f3403b8076 0xb6c27083851062 0xec10888350982) (w 0x7fc35a4025804a 0xee05a86e70d0e 0xfe0ef828904e1 0x18d4361805d0c4d)) (q (w 0x56c09181270d0a 0xfc0828103045e 0x1c2c391814d09c6 0x22c0f8403f8496) (w 0xdc07783db0d02 0x16cc00987590eda 0x2f40b2818905ba 0x2d401d803f0176))) (q (q (w 0x76408e4045804a 0xd740b9836b07b6 0x14e420c87450962 0x66c16f81050a62) (w 0xec05a803f008a 0x3dc04d403f804a 0x8d42b7874b0c5e 0xec05a803f0cfe)) (q (w 0x16f4367403b804a 0x1bc03c403b8076 0x1161ed8148807f 0x1b6201dc03b0286) (w 0x189202ec6cb07ba 0x6a4122862307ba 0x494071870b029a 0xa7401a86ef05da))))) (q (q (q (q (w 0x1bac12a814502e6 0x14b412582d90e8e 0x17412082e502ca 0xec0128033011e) (w 0xce13d86c6804b 0x1d2c0054025804a 0x8d42b785ef05e6 0x9201ac67f0c5e)) (q (w 0x8341fa40258b26 0x1ad2012c165004a 0xe44036403b87b6 0xe0c3028039030a) (w 0xce4121852b0866 0x73421681b88073 0x124c0ac873b0876 0x6f409880390d66))) (q (q (w 0x19fc01a862f016a 0x90c0e1820507b6 0x16f4012803b0672 0x133c113800a806b) (w 0x7c0d5818702e2 0x1dec115818500d2 0xb1c13e804d0056 0x18c4340813104fe)) (q (w 0x103412181c301e6 0x940e580b90d5e 0x59401a811f0062 0x941fa86ce804b) (w 0xa640684025806a 0x15a015c5930496 0x20dc31c800d077a 0x5cc10081530316)))) (q (q (q (w 0xe0c30284e30642 0x53429585930a3e 0x119c38586b3001b 0x68c39d403587b6) (w 0x67c302800d096e 0xc52006c3db0d6e 0x188425b80750ed6 0x55432d86470346)) (q (w 0x5bc05a800d0d66 0x19fc31786b70262 0x1ab412580350172 0x5940cf83390a5a) (w 0x36012803b07b6 0x814015846d02c1 0x9401d800d0672 0x8ec0d38468801b))) (q (q (w 0x66431084b702e6 0x5bc05a8647039a 0x19fc3178131037a 0xa6c0e3833907b6) (w 0x14b4356802b0e76 0x53c0d881c302ca 0x34012803b0a56 0xd61d882a6801b)) (q (w 0x1b82006c00d0b79 0x119c38586c3029a 0x8841cf80988073 0x8ea01dc061024e) (w 0xec311810b05c6 0x44405a807101f2 0x1034098827f022a 0x1ab401c80b9058e)))))))) (q (q (q (q (q (q (q (w 0xc434081650a5a 0xac0a186310d5e 0x47c01886c7004a 0x1d92012c165001a) (w 0x9b2015c025001a 0x1afc0b286cf07c2 0x36012800d0056 0x1b5c01181cd0345)) (q (w 0x8e12580b70972 0x2741aa839f03ad 0x6d4240848305f2 0x135401183590362) (w 0x9c40e881ac804b 0xae2c9824b0e46 0xac11e825f01e9 0x104039815902b6))) (q (q (w 0x92c05b8593085e 0x1a1413f86348057 0x17341aa40318056 0x190c3c8815b062e) (w 0xd4c24084830dbe 0x14c018847f06b2 0x960068025016a 0x6f2018c6b70045)) (q (w 0x9cc17f838f0956 0xb1c00186350262 0xac0fc856f046a 0xc405a844f0cfe) (w 0x9435b800d004a 0x14c01180b48007 0x59405f80028047 0xc2e380ae8007)))) (q (q (q (w 0xa7412d4003801a 0xb6437580f305d6 0x4a41178593014a 0x8f2001c00d0006) (w 0xdf42c982a3053a 0xb4c11e40258496 0xbbc175873b038a 0x164c0948077004a)) (q (w 0x892012c24b06fa 0xc609081430052 0xe0018165008a 0x1b8a011c6ed0045) (w 0x3437680230056 0x8e00186bf079e 0x3401186ed0049 0x3600187650006))) (q (q (w 0x7b2011c793003d 0x8a001c003001a 0x3609a8247012e 0x1e4c00f8067008d) (w 0xae01a820b0047 0x1db201cc3db0d8d 0x4c0c88759006e 0xee39180df0472)) (q (w 0x41a386930bd9 0x8e406f81b70076 0x66c391824b021a 0x164c01c80018a66) (w 0x164c000403b8006 0x6001803b0d6e 0x104c10781f70b15 0x13640ae403b8e0e))))) (q (q (q (q (w 0x13542ba82ff0536 0x59421085430a5a 0x16434086230462 0x3bc091813705a2) (w 0xf6c06a876d006e 0x1bc146803e808b 0xfe1ed86810c46 0xfc31b878f0c61)) (q (w 0x2d434984fd085a 0xdc0778123008a 0x35402c876d02e6 0x2ec01c8013036e) (w 0x66c10d83c30496 0x405c80bd0a66 0x10b414940398006 0x3543b6817308ca))) (q (q (w 0x6dc121852b0672 0x1adc35a86af0026 0xf0c10d819b0072 0x2f400185330496) (w 0x8cc20b80010176 0x18c0c840018006 0x4e21783470082 0x4a01cc59301ad)) (q (w 0xf0c12580b70b26 0x361dd800c8027 0x1a1402486270c6a 0x25c1dd818c807f) (w 0x18bc310823500de 0x4c01f80530cfe 0x48c09380b503f2 0x163401c81e9029a)))) (q (q (q (w 0x16cc2dc85b70e16 0x164c227823d0b0a 0x86c1e1824b016e 0x8fc31540138066) (w 0xc00980008073 0xb9434480248027 0x600080030026 0x2009c3f30aad)) (q (w 0xd843604001882e 0x10612b86c0804b 0x96000802507ba 0x1f42022c0ff0431) (w 0x942c980478552 0xd9c02640498006 0x1cdc368800b0932 0xdac3698633000a))) (q (q (w 0xdc077812307c2 0x1db4404877f02e6 0xf0c16e82df037e 0x150c2c987d101b2) (w 0x1f6c05c8165079e 0x40018049016a 0x740834005804a 0x29c3e283c305ba)) (q (w 0x92c2c987d101b2 0xc01280050a66 0x1b541f086b6800b 0x1ad2000c001000a) (w 0x54c0b981790706 0x1adc3e382650d66 0xf3414b40058496 0xd042a6837705ba)))))) (q (q (q (q (q (w 0x37a00ec5330e56 0x7415080258a5e 0x1abc1e1819b000a 0x108429986110d6e) (w 0x6440c98152800b 0x41f08004803b 0x44c42c40058006 0xde125829901ca)) (q (w 0x9609d821b0049 0xdc01f86d10212 0xf0c0cf85330d16 0x1c2a01bc05302c2) (w 0x67c299868b003a 0x7612582990786 0x1a2c00e80250081 0xcc1e1819f0a66))) (q (q (w 0x1600180050002 0x7620d841d0529 0xf841e7801702c9 0x76152801c802f) (w 0x5e00180170009 0x1b6400e80370d61 0x11a00ec441082e 0x5c39f801d0882)) (q (w 0x60008003000a 0x19fa001c0350045 0x31400540058452 0x15e40174017809a) (w 0x17ca00ec0010842 0x72011c00104d6 0xf6c367401d8a5a 0x19437a8202804b)))) (q (q (q (w 0xce00082d90e42 0x1c5414180430691 0x36416c85f90fc6 0x28a01bc21f01b6) (w 0x45c012403f83aa 0x146c124829e804b 0x1d7408a80230006 0x4c407382f505ee)) (q (w 0x1c065802f061e 0xb1c18e8177081a 0x14c318801d0002 0x76012802907b6) (w 0xf6c00e83e10d81 0xf9401680250052 0x8e1168138803b 0xdba012c0530161))) (q (q (w 0xe41ed848d0d8e 0x58c2c9801d0972 0x8fc30e40298002 0x58c21a802907b6) (w 0x1f82014c001004a 0x4a40e4841900fe 0xb6299859305b2 0x1b62017c001007d)) (q (w 0xa6014841700a6 0x2443d2840b0965 0x146400e85430196 0x8fc01c84d10002) (w 0x426a8163063a 0x92014c3e10052 0xf6c36040258e4a 0xa4012812907c2))))) (q (q (q (q (w 0x192412c8330804b 0x17642c083bf04a6 0x68201cc0d90b26 0x85401c85b300a6) (w 0xb5c0ca801b00b6 0x1b6201fc01d01b2 0x4a4029803707c2 0x960148025007e)) (q (w 0x2d201bc37102cd 0x175c10b403f80a6 0xe1c27c85870502 0xdbc22d8457092e) (w 0x1a9425c82dd05be 0x164c36386c502f2 0x10e00e803f07b6 0x4d414d8175002d))) (q (q (w 0x18c4311872b03ea 0x110c323835f091a 0x11b42ba814d0e72 0x1a0418e83e10dc2) (w 0xfc26a854302ee 0x940218433003a 0x5e1ed80010052 0x164c220846d0089)) (q (w 0xfc20b850f07c2 0x5c014801d0156 0x1464048401787ca 0x3b200ec00104d2) (w 0x55c05c80eb019e 0x142c28c851700aa 0x1afc37e869504ba 0x5dc21a86af004e)))) (q (q (q (w 0x58c26a8129002e 0x282012c001046e 0x2341dd81ef00ce 0x5a4250806b0c42) (w 0x14fc0a3813303fa 0x9ac2ae855f03b6 0xb64000801702ee 0x10d401386fd0d7e)) (q (w 0xa600b862f09aa 0x12dc194876b0009 0x25435a837f0f96 0x9417286af0c5e) (w 0xa407b8017082e 0x940c780270d7e 0x161728017082e 0xae428480c700ad))) (q (q (w 0xa14135826f0d3e 0xb942bc8001002e 0x18bc01386bf0842 0x960008163002e) (w 0x13bc04f81fb0045 0x4f401a876b0112 0xc542078011025e 0x1bc0b1817705e6)) (q (w 0x9430f86210002 0x9c35f82d90d76 0x1aec39280170c5e 0x1409480170d5e) (w 0x1440424005882e 0x6a4095804b0002 0x58c11b81d5046a 0x7440540118002))))))) (q (q (q (q (q (q (w 0x4243ac80b90032 0x211400686210606 0x4c4028801708ee 0x10b43c640198002) (w 0x1f415580b30d6a 0x5ac08480b9022a 0x3400c862102d2 0x16c42f085d7065e)) (q (w 0x1adc0bb8419032e 0xa1409880510022 0x400b862f0d5e 0x49c00686208023) (w 0xfcc1f882850022 0x1abc33f862f0d7e 0x1dc400083ef002e 0x4600b867f07de))) (q (q (w 0x10642148413006d 0x1884142800c8033 0x162c0e78019024e 0x18bc26a84350e52) (w 0x105c0088001002e 0x19fc10e86bf037e 0x362c98005002e 0x40ea81c10c5d)) (q (w 0x4e411587788023 0x58c0998209037a 0x6600081d502ee 0x9d400c823f0029) (w 0x58c0ea8011058e 0x5600080170c5e 0x424181881d0151 0x3c200cc0010442)))) (q (q (q (w 0x1c5405c858900be 0x46417f82d103d6 0x34c00f80e10102 0x65c00c862104ee) (w 0x18bc142813100a2 0xfbc00984250002 0x6ba009c4190d6e 0x1c54383803b0bca)) (q (w 0x104c0ce85b5027e 0x4c2c58267092a 0x15d429983cf0832 0x108421a86bf037e) (w 0x5c35d80150d6e 0x38408c80028027 0x204098801d85e6 0x1884069801f0106))) (q (q (w 0x30435d81970032 0x4163862f0262 0x7c040801c8033 0xb1c09880c101a6) (w 0x49c310817b0002 0x4c00a862f0032 0x141f780170cfe 0x5b200ac593001a)) (q (w 0xa1400140198002 0x64105800105e6 0x188402786af026a 0x18bc0098015093a) (w 0x5c2c986bb0cfe 0x1af2001c00d000a 0xe0438003002e 0x502002c00100a1))))) (q (q (q (q (w 0x4065400d8002 0x5600082848027 0x80a00ec001050d 0x401e40238002) (w 0xa6000830c804b 0x69201ac0010d39 0x411140378002 0x1e00080068077)) (q (w 0x37201ec00103a9 0x40af403f8002 0x600080088087 0x1ac2004c4cb0271) (w 0xf74001c003002e 0x11e00b817e808b 0x5c35780bf037d 0xe0018047008a))) (q (q (w 0xc09480250041 0xa442178064802f 0x71c0118419002e 0x1c54377841301aa) (w 0x5e3f0824f05d6 0x1adc35e82d9004e 0x942c983db0d66 0x5a010c0030252)) (q (w 0x1b0c36382d9005a 0x9409480210d9a 0x1a0200bc0030b26 0x10400b8021890e) (w 0xcc3f58064802f 0x94094811b1056 0x1adc35e802385b2 0x9e001801707b6)))) (q (q (q (w 0x9c36686c70045 0x840208003002e 0x4c40de82fa802f 0x1c31d4021800a) (w 0x8d40104023807a 0xbc0c1803f0aea 0x1c013c005007a 0x8e00b8023007a)) (q (w 0x1eb40a680290085 0x127420c839f001e 0x740158621024e 0xb1c34886b70d66) (w 0xbcc00a80190262 0x15bc00186bb0d7e 0x18bc163803d0306 0x3e00b80230d7e))) (q (q (w 0x3400f81f90001 0x5401081bb007e 0x18bc0088235007a 0x5c007854307b6) (w 0x3601e80068003 0x1ac400680270c65 0xc01280170002 0x24275400184ae)) (q (w 0x52c00583af00f6 0x44408a80f901f6 0xc2388005021e 0x18c401280268013) (w 0xc00b80010d82 0x1b04012803d000e 0x1abc00180170002 0x1e1ef80018002)))))) (q (q (q (q (w 0x6003874d0001 0xdc36e4007882e 0x1c000826d0db6 0x13ec40c81008017) (w 0x1b4406c82d90bf2 0xc00080070d06 0x150c013400d8016 0x1c319800b001a)) (q (w 0x5443d68266801f 0xe2008c5b30bc2 0x5606c81970036 0x4541d284c903b9) (w 0xec1f7810f0012 0xb942a180050026 0x54091800308e2 0x1b5c16f841d0022))) (q (q (w 0x1a6423880ff0d36 0x3436c85330daa 0x1b44005841b0c66 0x1c00080ab0da6) (w 0x16043800f0006 0x3f427c85510069 0xa3c13c8373015a 0x1b5434c80d90836)) (q (w 0x123c41f84d90f9a 0x1c36880050002 0x1ac4001800b0a66 0xe1ee8001800e) (w 0xe00183610001 0x7b2002c3e10001 0x41e784210062 0x140df40078006)))) (w 0xc1e780070a86 0x83e70516 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h15 h27 h28 h42 h44 h47 h52 h58 h59 h63 h64 h78 h91 h100 h108 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2676025 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1168 85),(R u78 Z2365 78),Z3769⟩,⟨Z331,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 (R u21 Z2716 21) 37),Z4069⟩,⟨(R Z670 u69 69),Z1657,(R u121 Z2931 121),(R Z670 u69 69)⟩,⟨Z959,(R u101 Z1941 101),Z3321,Z959⟩⟩,⟨⟨(R u1 Z40 1),Z1201,Z2435,(R Z3907 u42 42)⟩,⟨Z402,Z1507,Z2778,Z4090⟩,⟨(R Z775 u111 111),(R u100 Z1754 100),(R u121 Z2978 121),(R Z775 u111 111)⟩,⟨Z1026,(R Z2034 u36 36),Z3473,Z1026⟩⟩,⟨⟨(R u1 Z103 1),Z1225,Z2586,Z3988⟩,⟨(R u78 Z491 78),Z1539,(R u63 Z2815 63),Z4124⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R u121 Z3150 121),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2086 u42 42),Z3551,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2642,Z4012⟩,⟨Z556,Z1582,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4143⟩,⟨Z922,(R u101 Z1890 101),Z3210,Z922⟩,⟨(R u21 Z1130 21),(R u108 (R u100 Z2260 100) 108),Z3665,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1182,Z2372,Z3816⟩,⟨Z335,(R (R Z1444 u76 76) u91 91),(R u101 (R u85 Z2742 85) 101),Z4073⟩,⟨(R u78 Z708 78),(R u37 (R u1 Z1677 1) 37),(R u121 Z2935 121),(R u78 Z708 78)⟩,⟨Z981,(R u47 (R u37 Z1972 37) 47),Z3327,Z981⟩⟩,⟨⟨(R u65 Z67 65),Z1206,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u1 Z408 1),Z1518,Z2793,Z4098⟩,⟨(R u12 Z796 12),Z1765,(R u121 Z2982 121),(R u12 Z796 12)⟩,⟨Z1037,Z2045,Z3503,Z1037⟩⟩,⟨⟨(R u65 Z116 65),Z1235,Z2591,(R Z3995 u42 42)⟩,⟨(R u78 Z503 78),(R u78 Z1543 78),Z2838,Z4128⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 (R u100 Z1858 100) 108),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),Z3603,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1322,Z2646,Z4024⟩,⟨(R u12 Z576 12),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2907,Z4154⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),(R u63 (R u47 Z3231 47) 63),Z927⟩,⟨(R u21 Z1140 21),(R u47 (R u37 Z2278 37) 47),Z3690,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1191,(R u47 Z2383 47),Z3824⟩,⟨Z346,(R u21 Z1456 21),Z2765,(R Z4081 u42 42)⟩,⟨(R u78 Z720 78),(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),(R u78 Z720 78)⟩,⟨Z990,(R u101 Z2000 101),Z3357,Z990⟩⟩,⟨⟨Z88,Z1217,Z2511,(R Z3971 u15 15)⟩,⟨(R u65 Z437 65),(R Z1526 u14 14),Z2802,(R Z4115 u42 42)⟩,⟨(R u78 Z806 78),(R Z1788 u36 36),Z3105,(R u78 Z806 78)⟩,⟨(R u21 Z1048 21),(R u100 Z2050 100),Z3519,(R u21 Z1048 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u27 Z1248 27) 57),Z2610,Z4000⟩,⟨(R u27 (R u12 Z515 12) 27),Z1553,(R Z2856 u127 127),Z4133⟩,⟨Z896,(R u37 Z1874 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z896⟩,⟨(R u85 Z1103 85),(R u47 Z2181 47),Z3635,(R u85 Z1103 85)⟩⟩,⟨⟨Z247,Z1337,(R u100 Z2679 100),(R Z4039 u42 42)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1633,Z2911,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z934,(R u37 Z1908 37),Z3306,Z934⟩,⟨(R u21 Z1144 21),Z2332,Z3703,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨Z35,Z1195,(R u63 (R u47 Z2390 47) 63),Z3868⟩,⟨(R Z379 u136 136),Z1496,Z2770,Z4085⟩,⟨Z771,(R u100 Z1749 100),(R u121 Z2943 121),Z771⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2025,Z3385,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),Z1221,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3975 u15 15)⟩,⟨Z459,(R u78 Z1532 78),(R u63 Z2811 63),(R Z4119 u42 42)⟩,⟨(R u78 Z817 78),(R u100 Z1799 100),(R u63 (R u57 Z3117 57) 63),(R u78 Z817 78)⟩,⟨(R u85 Z1061 85),(R u100 Z2055 100),Z3525,(R u85 Z1061 85)⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1280 121),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4007⟩,⟨(R u27 (R u12 Z522 12) 27),(R u63 (R u27 Z1560 27) 63),Z2869,Z4137⟩,⟨Z901,(R u37 Z1880 37),Z3206,Z901⟩,⟨(R u85 Z1109 85),(R u108 Z2250 108),Z3645,(R u85 Z1109 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u27 Z1352 27),Z2686,Z4048⟩,⟨(R u78 Z647 78),Z1651,(R u57 Z2927 57),(R u78 Z647 78)⟩,⟨(R u27 Z945 27),(R u37 Z1914 37),(R Z3315 u127 127),(R u27 Z945 27)⟩,⟨(R u85 Z1158 85),Z2358,Z3752,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1169 85),(R u78 Z2368 78),Z3773⟩,⟨Z332,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 (R u21 Z2719 21) 37),Z4070⟩,⟨(R u78 Z702 78),Z1658,(R u121 Z2932 121),(R u78 Z702 78)⟩,⟨Z968,Z1958,Z3322,Z968⟩⟩,⟨⟨(R u1 Z43 1),Z1202,(R u47 Z2437 47),Z3908⟩,⟨Z403,Z1511,Z2790,Z4091⟩,⟨Z777,Z1755,(R u121 Z2979 121),Z777⟩,⟨Z1029,(R u100 Z2042 100),Z3488,Z1029⟩⟩,⟨⟨(R u1 Z104 1),Z1226,Z2588,Z3989⟩,⟨(R u78 Z492 78),(R u78 Z1540 78),(R u63 Z2823 63),Z4125⟩,⟨(R u21 (R u1 Z849 1) 21),Z1811,Z3158,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1076,(R u121 Z2093 121),Z3598,Z1076⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2643,Z4014⟩,⟨(R u12 Z566 12),Z1587,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4146⟩,⟨Z924,(R u101 Z1894 101),(R u63 (R u47 Z3225 47) 63),Z924⟩,⟨(R u21 Z1131 21),(R u108 Z2261 108),Z3666,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1187,(R u78 Z2373 78),Z3820⟩,⟨Z336,(R (R Z1445 u76 76) u91 91),(R u101 (R u85 Z2746 85) 101),Z4074⟩,⟨(R u78 Z715 78),(R u37 (R u1 Z1678 1) 37),(R u121 Z2936 121),(R u78 Z715 78)⟩,⟨(R Z983 u91 91),(R u47 (R u37 Z1973 37) 47),Z3328,(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z68 65),Z1213,(R Z2485 u111 111),Z3914⟩,⟨(R u1 Z415 1),(R Z1521 u14 14),Z2794,Z4099⟩,⟨Z797,Z1785,(R u121 Z3039 121),Z797⟩,⟨Z1038,Z2046,Z3505,Z1038⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1239 27) 57),Z2592,(R Z3996 u42 42)⟩,⟨(R u78 Z504 78),Z1544,Z2839,Z4129⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 (R u100 Z1859 100) 108),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1081 21),(R u121 Z2106 121),Z3613,(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z180 100),Z1328,Z2674,Z4025⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2908,Z4155⟩,⟨Z929,Z1905,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z929⟩,⟨(R u21 Z1141 21),(R u47 (R u37 Z2287 37) 47),Z3692,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1192,(R u63 (R u47 Z2385 47) 63),Z3825⟩,⟨Z373,(R Z1470 u157 157),Z2766,(R Z4082 u42 42)⟩,⟨(R u78 Z721 78),(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),(R u78 Z721 78)⟩,⟨Z992,(R Z2009 u111 111),Z3372,Z992⟩⟩,⟨⟨(R u1 Z89 1),Z1218,(R u121 Z2516 121),(R Z3972 u15 15)⟩,⟨(R u65 Z440 65),Z1527,Z2803,(R Z4116 u42 42)⟩,⟨(R u78 Z807 78),(R u100 Z1796 100),(R u63 (R u57 Z3106 57) 63),(R u78 Z807 78)⟩,⟨(R u21 Z1050 21),Z2051,Z3521,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1251 27) 57),Z2613,Z4001⟩,⟨(R u12 Z516 12),(R u27 Z1554 27),(R Z2858 u127 127),Z4134⟩,⟨Z897,(R u37 Z1876 37),Z3188,Z897⟩,⟨(R u85 Z1104 85),(R u47 Z2188 47),Z3641,(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1338,Z2680,Z4040⟩,⟨Z618,Z1637,(R u57 Z2923 57),Z618⟩,⟨Z936,(R u37 Z1910 37),Z3310,Z936⟩,⟨(R Z1154 u151 151),Z2343,Z3704,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1197,(R u63 (R u47 Z2394 47) 63),Z3899⟩,⟨Z392,Z1500,Z2771,Z4086⟩,⟨(R Z772 u111 111),(R u100 Z1750 100),(R u121 Z2944 121),(R Z772 u111 111)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2026,Z3417,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z99 1),Z1222,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3979 u15 15)⟩,⟨(R u12 Z462 12),(R u78 Z1536 78),Z2812,(R Z4120 u42 42)⟩,⟨(R u78 Z819 78),(R u100 Z1800 100),(R u63 (R u57 Z3118 57) 63),(R u78 Z819 78)⟩,⟨(R u85 Z1062 85),(R u100 Z2056 100),Z3545,(R u85 Z1062 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1288,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4008⟩,⟨(R u27 Z528 27),(R u63 Z1562 63),Z2875,Z4138⟩,⟨Z903,(R u37 Z1882 37),Z3207,Z903⟩,⟨(R u85 Z1112 85),(R u108 (R u100 Z2251 100) 108),Z3651,(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z293 78),(R u27 Z1358 27),(R u100 Z2689 100),Z4065⟩,⟨(R u78 Z648 78),Z1653,(R u57 Z2928 57),(R u78 Z648 78)⟩,⟨(R u27 Z953 27),(R u101 Z1937 101),Z3317,(R u27 Z953 27)⟩,⟨(R u85 Z1159 85),(R u78 Z2359 78),Z3756,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1170 85),(R u78 Z2370 78),Z3810⟩,⟨Z333,Z1431,(R u37 (R u21 Z2720 21) 37),Z4071⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1666 1) 37),(R u121 Z2933 121),(R u78 Z705 78)⟩,⟨Z969,(R u47 (R u37 Z1960 37) 47),Z3323,Z969⟩⟩,⟨⟨(R u1 Z44 1),Z1203,(R u47 Z2439 47),Z3909⟩,⟨Z404,Z1513,Z2791,Z4095⟩,⟨(R u12 Z794 12),Z1758,(R u121 Z2980 121),(R u12 Z794 12)⟩,⟨Z1030,(R u100 Z2043 100),Z3491,Z1030⟩⟩,⟨⟨(R Z113 u131 131),Z1227,Z2589,Z3991⟩,⟨Z495,Z1541,(R u63 Z2824 63),Z4126⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 (R u100 Z1846 100) 108),Z3168,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1077 21),(R u121 Z2096 121),Z3599,(R u21 Z1077 21)⟩⟩,⟨⟨Z173,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2644,Z4021⟩,⟨(R u12 Z567 12),Z1606,Z2901,Z4151⟩,⟨Z925,(R u101 Z1895 101),(R u63 Z3226 63),Z925⟩,⟨(R u21 Z1132 21),(R u108 (R u100 Z2263 100) 108),Z3668,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1188,(R u78 Z2374 78),Z3821⟩,⟨Z343,(R u21 Z1449 21),Z2753,Z4075⟩,⟨(R u78 Z718 78),(R u101 (R u65 Z1692 65) 101),(R u121 Z2937 121),(R u78 Z718 78)⟩,⟨(R Z988 u91 91),(R u101 Z1985 101),Z3351,(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z69 65),Z1215,Z2488,Z3916⟩,⟨(R u1 Z417 1),(R Z1524 u14 14),Z2796,Z4100⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1786 u36 36),Z3052,(R (R Z801 u14 14) u15 15)⟩,⟨Z1040,Z2047,Z3506,Z1040⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),Z2593,Z3997⟩,⟨(R Z509 u76 76),(R u78 Z1545 78),Z2842,Z4130⟩,⟨Z883,(R u108 (R u100 Z1862 100) 108),(R (R (R Z3181 u58 58) u64 64) u190 190),Z883⟩,⟨(R u21 Z1083 21),Z2168,Z3632,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z183 100),Z1335,(R u100 Z2676 100),Z4027⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2909,Z4158⟩,⟨Z930,(R u37 Z1906 37),Z3304,Z930⟩,⟨(R u21 Z1142 21),(R Z2325 u111 111),Z3697,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1193,(R u47 Z2387 47),Z3854⟩,⟨(R Z375 u136 136),(R u85 Z1475 85),Z2767,Z4083⟩,⟨(R u78 Z723 78),Z1712,(R u121 Z2941 121),(R u78 Z723 78)⟩,⟨Z995,Z2011,Z3376,Z995⟩⟩,⟨⟨(R u1 Z90 1),Z1219,Z2541,(R Z3973 u15 15)⟩,⟨(R u65 Z443 65),(R u78 Z1529 78),Z2804,(R Z4117 u42 42)⟩,⟨Z811,(R u100 Z1797 100),(R u57 Z3111 57),Z811⟩,⟨(R u21 Z1052 21),Z2053,Z3522,(R u21 Z1052 21)⟩⟩,⟨⟨Z139,(R u121 Z1268 121),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4002⟩,⟨(R u27 (R u12 Z520 12) 27),(R u63 Z1557 63),Z2859,Z4135⟩,⟨Z898,(R u37 Z1878 37),Z3198,Z898⟩,⟨(R u85 Z1106 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3642,(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1339,(R u100 Z2683 100),Z4041⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1639,(R u57 Z2925 57),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u27 Z941 27),(R u37 Z1911 37),(R Z3311 u127 127),(R u27 Z941 27)⟩,⟨(R u85 Z1156 85),(R (R Z2351 u14 14) u42 42),Z3706,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1199,(R u63 (R u47 Z2399 47) 63),Z3903⟩,⟨Z400,Z1501,Z2776,Z4087⟩,⟨(R Z773 u111 111),(R u100 Z1752 100),(R u121 Z2945 121),(R Z773 u111 111)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2027,Z3445,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z100 1),Z1223,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3982⟩,⟨(R u12 Z473 12),Z1537,Z2813,(R Z4121 u42 42)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1801 100),(R u121 Z3137 121),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1066 85),Z2064,Z3546,(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z152 12),Z1296,Z2630,Z4009⟩,⟨(R u27 Z532 27),(R u63 (R u27 Z1566 27) 63),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4139⟩,⟨Z906,(R u37 (R Z1888 u5 5) 37),Z3208,Z906⟩,⟨Z1128,(R u108 (R u100 Z2254 100) 108),Z3661,Z1128⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u100 Z2692 100),Z4066⟩,⟨Z656,Z1655,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z656⟩,⟨(R u27 Z954 27),(R u101 Z1938 101),Z3318,(R u27 Z954 27)⟩,⟨(R u85 Z1166 85),Z2361,Z3765,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1180,(R u78 Z2371 78),Z3811⟩,⟨Z334,(R (R Z1443 u76 76) u91 91),(R u101 (R u85 Z2736 85) 101),Z4072⟩,⟨(R u78 Z706 78),(R u37 (R u1 Z1672 1) 37),(R u121 Z2934 121),(R u78 Z706 78)⟩,⟨Z972,(R u47 (R u37 Z1969 37) 47),Z3325,Z972⟩⟩,⟨⟨(R u65 Z63 65),Z1205,(R u47 Z2444 47),Z3910⟩,⟨Z405,Z1515,Z2792,Z4096⟩,⟨(R u12 Z795 12),Z1763,(R u121 Z2981 121),(R u12 Z795 12)⟩,⟨Z1036,(R u100 Z2044 100),Z3500,Z1036⟩⟩,⟨⟨(R u65 Z115 65),Z1228,Z2590,Z3992⟩,⟨(R u78 Z502 78),(R u78 Z1542 78),Z2829,Z4127⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 (R u100 Z1855 100) 108),Z3178,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1078 21),(R u121 Z2100 121),Z3602,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2645,(R Z4023 u42 42)⟩,⟨(R u12 Z570 12),Z1608,Z2906,Z4152⟩,⟨Z926,(R u101 Z1898 101),(R u63 (R u47 Z3227 47) 63),Z926⟩,⟨(R u21 Z1133 21),(R u108 (R u100 Z2266 100) 108),Z3670,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1189,(R u78 Z2375 78),Z3823⟩,⟨Z344,(R u21 Z1452 21),Z2764,Z4077⟩,⟨(R u78 Z719 78),(R u101 (R u65 Z1698 65) 101),(R u121 Z2938 121),(R u78 Z719 78)⟩,⟨Z989,(R u101 Z1987 101),Z3353,Z989⟩⟩,⟨⟨(R u65 Z71 65),Z1216,(R u57 Z2490 57),(R (R Z3970 u15 15) u42 42)⟩,⟨(R u65 Z434 65),(R Z1525 u14 14),Z2797,(R Z4114 u42 42)⟩,⟨(R u78 Z805 78),(R Z1787 u36 36),(R u108 Z3097 108),(R u78 Z805 78)⟩,⟨Z1041,(R u100 Z2049 100),Z3517,Z1041⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),Z2594,Z3998⟩,⟨Z512,(R u78 Z1546 78),Z2851,Z4131⟩,⟨Z894,(R u100 Z1867 100),(R (R Z3182 u64 64) u190 190),Z894⟩,⟨(R u21 Z1085 21),Z2170,Z3633,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1336,Z2677,Z4037⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2910,Z4163⟩,⟨Z932,(R u37 Z1907 37),Z3305,Z932⟩,⟨(R u21 Z1143 21),Z2329,Z3701,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1194,(R u63 (R u47 Z2388 47) 63),Z3866⟩,⟨(R Z378 u136 136),(R u85 Z1482 85),Z2768,Z4084⟩,⟨Z767,(R (R Z1734 u36 36) u42 42),(R u121 Z2942 121),Z767⟩,⟨Z1001,Z2019,Z3384,Z1001⟩⟩,⟨⟨(R u1 Z91 1),Z1220,Z2548,(R Z3974 u15 15)⟩,⟨Z455,Z1530,Z2806,(R Z4118 u42 42)⟩,⟨Z813,(R u100 Z1798 100),(R u57 Z3112 57),Z813⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2054 100),Z3524,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z141,(R u121 Z1271 121),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4004⟩,⟨(R u12 Z521 12),(R u27 Z1558 27),Z2863,Z4136⟩,⟨Z899,(R u37 Z1879 37),Z3205,Z899⟩,⟨(R u85 Z1108 85),(R Z2222 u111 111),Z3644,(R u85 Z1108 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1340,(R u100 Z2685 100),Z4043⟩,⟨(R u78 Z645 78),Z1650,(R u57 Z2926 57),(R u78 Z645 78)⟩,⟨(R u27 Z944 27),(R u37 Z1913 37),(R Z3313 u127 127),(R u27 Z944 27)⟩,⟨(R u85 Z1157 85),(R (R Z2354 u14 14) u42 42),Z3742,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1200,(R u47 (R Z2404 u15 15) 47),Z3905⟩,⟨Z401,Z1504,Z2777,Z4088⟩,⟨(R Z774 u111 111),(R u100 Z1753 100),(R u121 Z2977 121),(R Z774 u111 111)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2031,Z3446,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),Z1224,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3984⟩,⟨(R (R Z484 u14 14) u42 42),(R u78 Z1538 78),(R u63 Z2814 63),(R Z4122 u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R u121 Z3138 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1069 85),(R u57 Z2080 57),Z3548,(R u85 Z1069 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1305,Z2641,Z4010⟩,⟨Z551,(R u63 (R u27 Z1571 27) 63),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4142⟩,⟨Z920,(R u101 Z1889 101),Z3209,Z920⟩,⟨Z1129,(R u108 (R u100 Z2257 100) 108),Z3663,Z1129⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u37 (R u21 Z2710 21) 37),(R Z4068 u42 42)⟩,⟨Z660,Z1656,(R u121 Z2930 121),Z660⟩,⟨(R u27 Z956 27),(R u101 Z1939 101),Z3319,(R u27 Z956 27)⟩,⟨(R u85 Z1167 85),(R u78 Z2362 78),Z3767,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
