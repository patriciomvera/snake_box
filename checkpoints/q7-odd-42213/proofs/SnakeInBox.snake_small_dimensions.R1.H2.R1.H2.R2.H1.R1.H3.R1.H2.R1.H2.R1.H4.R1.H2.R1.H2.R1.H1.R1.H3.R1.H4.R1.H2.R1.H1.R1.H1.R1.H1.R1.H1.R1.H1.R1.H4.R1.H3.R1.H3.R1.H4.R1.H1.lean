import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s2689477 : Store4 := (node (node (node (node (node (lf 57349) (lf 1417379) (lf 1080978823360118928) (lf 3162443)) (node (lf 92919001325701) (lf 132503030833321) (lf 6510338139) (lf 12886237248)) (node (lf 118207768879239) (lf 12953575611) (lf 893035) (lf 16107044931)) (node (lf 15100813457) (lf 745549) (lf 2072757) (lf 15100813457))) (node (node (lf 4630585349) (lf 12685025453) (lf 1761367) (lf 3162467)) (node (lf 7674566190327676371080) (lf 29140480991253) (lf 53332690051105) (lf 105564391079976)) (node (lf 119307280490633) (lf 1153027620231151792) (lf 139104396091565) (lf 15772336214)) (node (lf 55528894308389) (lf 7315529805) (lf 141304224555201) (lf 55528894308389))) (node (node (lf 4764803079) (lf 12819243183) (lf 123159866687700) (lf 3219847)) (node (lf 46732801122323) (lf 8254906427) (lf 1876069) (lf 117659824472116)) (node (lf 990879889287708812) (lf 5704818693) (lf 132507192058031) (lf 131956831289446)) (node (lf 56628003282983) (lf 7449862223) (lf 3277077) (lf 56628003282983))) (node (node (lf 1677795335) (lf 26941055115281) (lf 1567303803656110156) (lf 92369177608216)) (node (lf 99516071190661) (lf 139101174472885) (lf 60480052314150) (lf 15772155968)) (node (lf 423372451578298382) (lf 56630687948871) (lf 141303419314353) (lf 423372451578298382)) (node (lf 22542538801160) (lf 7583965261) (lf 3178801) (lf 22542538801160)))) (node (node (node (lf 1106053) (lf 1532079) (lf 6107619411) (lf 3293515)) (node (lf 112709673787525) (lf 106114751733905) (lf 794719) (lf 14228414548)) (node (lf 963853893275631750) (lf 35738356260913) (lf 1941739) (lf 117661971955796)) (node (lf 123708011454617) (lf 1679555) (lf 138553767657652) (lf 123708011454617))) (node (node (lf 9463472261) (lf 15906349229) (lf 51682885550102) (lf 3244397)) (node (lf 1204243) (lf 29140413874196) (lf 53332622934048) (lf 117659019165736)) (node (lf 972865490711134356) (lf 1153027620096835744) (lf 8855504637150434525356) (lf 126458870415456)) (node (lf 88253503491431971867082756) (lf 14027432133) (lf 3162371) (lf 88253503491431971867082756))) (node (node (lf 9597689991) (lf 11745419407) (lf 6376104027) (lf 98965710602256)) (node (lf 46732801122309) (lf 12819325083) (lf 59380406698052) (lf 12080472116)) (node (lf 990895282853150860) (lf 97926681115943859833552900) (lf 1974385) (lf 2064491)) (node (lf 10847144907794593103878) (lf 14966989007) (lf 3309861) (lf 10847144907794593103878))) (node (node (lf 1677795333) (lf 35737416572945) (lf 14832853205) (lf 13087473688)) (node (lf 7822230218758660702340) (lf 12685058221) (lf 127558852591782) (lf 14228676692)) (node (lf 6509830169) (lf 963883583311200390) (lf 8892402629997261095088) (lf 6509830169)) (node (lf 128104447402121) (lf 6510223377) (lf 3178813) (lf 128104447402121)))) (node (node (node (lf 1335431) (lf 1053944579064430754) (lf 51132995624981) (lf 3162451)) (node (lf 13758472325) (lf 7084346957107568115856) (lf 6376054863) (lf 15302156388)) (node (lf 17593863946260) (lf 35738289143840) (lf 62129722662957) (lf 14227955796)) (node (lf 417827) (lf 1794255) (lf 1153060608667254972) (lf 417827))) (node (node (lf 11074117765) (lf 3288719399) (lf 999917878962077846) (lf 3162479)) (node (lf 1812127763) (lf 12752044182) (lf 9445746397716005191888) (lf 11275165736)) (node (lf 1269787) (lf 680003) (lf 62129856897071) (lf 16913268832)) (node (lf 95119098552453) (lf 15906480269) (lf 3252619) (lf 95119098552453))) (node (node (lf 11208351879) (lf 16040452239) (lf 4501428942933745877018) (lf 117657408552976)) (node (lf 10268876947) (lf 1423172670715281452) (lf 1062977070777794724) (lf 12885450816)) (node (lf 6375612439) (lf 1026932878448541828) (lf 62129722499121) (lf 6375612439)) (node (lf 15503532199) (lf 13893165199) (lf 3309863) (lf 15503532199))) (node (node (lf 2751602697) (lf 91880723694654925561987088) (lf 139103322218701) (lf 125354526933016)) (node (lf 1677910023) (lf 1564735) (lf 128108608659625) (lf 15033983072)) (node (lf 35736342700049) (lf 5436399625) (lf 1007699) (lf 35736342700049)) (node (lf 1044928033423917192) (lf 132506252353743) (lf 3326269) (lf 1044928033423917192)))) (node (node (node (lf 873787397950718084) (lf 7315267629) (lf 50583239802900) (lf 3277149)) (node (lf 113809185431687) (lf 3557187603) (lf 123710025162959) (lf 16107462768)) (node (lf 119307280507029) (lf 141300197744829) (lf 139104396091621) (lf 123159664394326)) (node (lf 1351717) (lf 1053962173398220994) (lf 8188051518) (lf 1351717))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 123709622509781) (lf 3309935)) (node (lf 84672462880915) (lf 12752044182) (lf 9445746397715736690848) (lf 105565196386356)) (node (lf 14698373275) (lf 1613893) (lf 7449927727) (lf 131956697071716)) (node (lf 99517413499013) (lf 7449747535) (lf 3350935) (lf 99517413499013))) (node (node (lf 13356032135) (lf 62125695688745) (lf 1810525) (lf 15771762704)) (node (lf 14295408787) (lf 139101174472891) (lf 61029808136231) (lf 123158187999296)) (node (lf 279240770828025870) (lf 5302181895) (lf 62129655382064) (lf 279240770828025870)) (node (lf 8486285992611741450374) (lf 7583965263) (lf 3244331) (lf 8486285992611741450374))) (node (node (lf 92918464454791) (lf 106114751783057) (lf 16980353237) (lf 131951596797976)) (node (lf 5838659591) (lf 4362592303) (lf 128108541542568) (lf 15436636262)) (node (lf 10805780625) (lf 5369282568) (lf 679987) (lf 10805780625)) (node (lf 385059) (lf 132505178579089) (lf 3342661) (lf 385059))))) (node (node (node (node (lf 155653) (lf 1532077) (lf 5839167571) (lf 3195211)) (node (lf 92919001391241) (lf 106114751766673) (lf 6510338135) (lf 548899)) (node (lf 14429659287) (lf 12953575599) (lf 909419) (lf 16107724912)) (node (lf 15101075617) (lf 745551) (lf 1876181) (lf 15101075617))) (node (node (lf 2483200005) (lf 15906250925) (lf 51682885648454) (lf 3342691)) (node (lf 7674638256168252850316) (lf 33538661720085) (lf 53332689952801) (lf 11274838056)) (node (lf 119307817394313) (lf 1153027620231151776) (lf 139104127590605) (lf 131955757547606)) (node (lf 55528088969221) (lf 6241755205) (lf 141303419248833) (lf 55528088969221))) (node (node (lf 2617434119) (lf 11879702671) (lf 119311374647448) (lf 83572547584016)) (node (lf 29138736029701) (lf 4501284810151336230938) (lf 59930162520101) (lf 123157382692916)) (node (lf 990895282853200020) (lf 6778560517) (lf 131407143362735) (lf 16913317990)) (node (lf 56627600613383) (lf 7449731087) (lf 3326235) (lf 56627600613383))) (node (node (lf 2751537159) (lf 62125695672361) (lf 123709890978005) (lf 98966247473176)) (node (lf 117108257235077) (lf 12953559213) (lf 128108608413863) (lf 131954281152576)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 132506789224625) (lf 1318945)) (node (lf 26391030841352) (lf 5436448785) (lf 3211569) (lf 26391030841352)))) (node (node (node (lf 1204357) (lf 1925295) (lf 5839151123) (lf 3342667)) (node (lf 11611021453) (lf 132504104607913) (lf 6376087639) (lf 14362632278)) (node (lf 1253401) (lf 35738356260897) (lf 1958123) (lf 123159530176596)) (node (lf 123708011454609) (lf 1794253) (lf 1007707) (lf 123708011454609))) (node (node (lf 10000343173) (lf 15906218125) (lf 122610110881991) (lf 3260781)) (node (lf 1543675923) (lf 270245118056103956) (lf 53332622835744) (lf 123156577386536)) (node (lf 972861642219094152) (lf 1597507) (lf 1957999) (lf 15033262176)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 3187075) (lf 88255274378863047984037892))) (node (node (lf 10134560903) (lf 16040452263) (lf 6241869907) (lf 105562780467216)) (node (lf 10182836929063844724740) (lf 1548349) (lf 59380406698020) (lf 15772057652)) (node (lf 4228128795) (lf 117111747289221) (lf 62129856946257) (lf 2064619)) (node (lf 11745435815) (lf 14027448463) (lf 3326245) (lf 11745435815))) (node (node (lf 2751537157) (lf 62126769446953) (lf 123709890928845) (lf 116558433779736)) (node (lf 1237015) (lf 16980091061) (lf 1071984270166769830) (lf 14362001475)) (node (lf 4362346513) (lf 1035941177349128326) (lf 9445818464107209818288) (lf 4362346513)) (node (lf 792726454291169416) (lf 7583965201) (lf 3244349) (lf 792726454291169416)))) (node (node (node (lf 1597575) (lf 1417261) (lf 46734814781461) (lf 3277139)) (node (lf 918828891648401540) (lf 8855301943827497320616) (lf 778327) (lf 15436374118)) (node (lf 13745371906056) (lf 35738289045536) (lf 62129722466349) (lf 15772319828)) (node (lf 811043) (lf 1925327) (lf 8255299647) (lf 811043))) (node (node (lf 13221601413) (lf 4228259887) (lf 122060287959190) (lf 3211631)) (node (lf 3422740499) (lf 1556646) (lf 8302034753247350751392) (lf 15771959336)) (node (lf 1270064576834265106) (lf 811075) (lf 7584211023) (lf 126459138850916)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 3260675) (lf 125905692598437))) (node (node (lf 13355835527) (lf 1450033) (lf 14967087323) (lf 123154966773776)) (node (lf 99516071190675) (lf 1423171021246464044) (lf 1892455) (lf 13087801408)) (node (lf 6375858209) (lf 1630279) (lf 62129789829200) (lf 6375858209)) (node (lf 127004935774343) (lf 16040714383) (lf 3326247) (lf 127004935774343))) (node (node (lf 2751668233) (lf 91882494582086001678942224) (lf 15101305037) (lf 126454038577176)) (node (lf 5838675991) (lf 4362592315) (lf 132506789404841) (lf 15301640259)) (node (lf 53328528744465) (lf 5436383241) (lf 1007667) (lf 53328528744465)) (node (lf 1044931881915957384) (lf 123709085573265) (lf 3350935) (lf 1044931881915957384)))) (node (node (node (lf 1089541) (lf 4094009381) (lf 46734747664404) (lf 3293533)) (node (lf 113811198713999) (lf 11289668610479358230546) (lf 123160269373646) (lf 2064419)) (node (lf 88520954929289) (lf 106115691323553) (lf 132507057823949) (lf 125358687682646)) (node (lf 29140078370853) (lf 1679437) (lf 7382745150) (lf 29140078370853))) (node (node (lf 1105927) (lf 7449468967) (lf 119311441764505) (lf 3342703)) (node (lf 1220629) (lf 4228358203) (lf 9445746396616225063072) (lf 12080144436)) (node (lf 119859250946194) (lf 5704884293) (lf 7449731119) (lf 16913301604)) (node (lf 8412490009117514285188) (lf 6375989319) (lf 3211529) (lf 8412490009117514285188))) (node (node (lf 1122313) (lf 35737416622097) (lf 53332555817045) (lf 131951059927056)) (node (lf 10268876933) (lf 16980091067) (lf 60480052543558) (lf 125357211287616)) (node (lf 423372451980984342) (lf 6912925767) (lf 132507192107217) (lf 423372451980984342)) (node (lf 1384489) (lf 5436465169) (lf 3260715) (lf 1384489))) (node (node (lf 92919001325703) (lf 132504104607919) (lf 16980353229) (lf 16912678936)) (node (lf 10268893331) (lf 532543) (lf 131957033582760) (lf 1925187)) (node (lf 12953329817) (lf 5369266184) (lf 67076786634802) (lf 12953329817)) (node (lf 483375) (lf 132506252353681) (lf 3211591) (lf 483375))))) (node (node (node (node (lf 155655) (lf 1925293) (lf 6107603027) (lf 3244363)) (node (lf 756683911430455428) (lf 132504104607917) (lf 6510338127) (lf 1335363)) (node (lf 14429642899) (lf 105565935583406) (lf 876643) (lf 2064451)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 1876149) (lf 106113677861009))) (node (node (lf 4630683653) (lf 11611185293) (lf 51682885648406) (lf 3178861)) (node (lf 7674638256168252850312) (lf 32988906012708) (lf 53332555735073) (lf 13087604776)) (node (lf 720660063086346376) (lf 9445602264933595480224) (lf 139104127590573) (lf 16913186902)) (node (lf 55528894341157) (lf 7315497029) (lf 141304157569248) (lf 55528894341157))) (node (node (lf 4764917767) (lf 16040468655) (lf 123159866671256) (lf 10939924496)) (node (lf 46730922074117) (lf 12819341499) (lf 55531981545509) (lf 125356405981236)) (node (lf 990895282853200012) (lf 55531042086981) (lf 1080995317913600174) (lf 16107044971)) (node (lf 56628003266567) (lf 4058707078566841466894) (lf 3178789) (lf 56628003266567))) (node (node (lf 1140924421) (lf 35737416605713) (lf 139103322218715) (lf 105563317338136)) (node (lf 12147925125) (lf 139101174472877) (lf 130857454854342) (lf 16913006656)) (node (lf 2214797329) (lf 127008023109831) (lf 9445818464107210014928) (lf 2214797329)) (node (lf 26391030824968) (lf 62128917192781) (lf 3326257) (lf 26391030824968)))) (node (node (node (lf 1335429) (lf 1532067) (lf 102157552558725185994768402) (lf 3178833)) (node (lf 13758505101) (lf 132503030800529) (lf 6376087639) (lf 15033720928)) (node (lf 18143619768341) (lf 35738221944865) (lf 1941613) (lf 125358553464916)) (node (lf 303139) (lf 1925325) (lf 1007675) (lf 303139))) (node (node (lf 11074084997) (lf 8707709976289488437388) (lf 122609976533143) (lf 3309933)) (node (lf 3422724115) (lf 32988905898004) (lf 53332488618016) (lf 125355600674856)) (node (lf 972865490711134344) (lf 565315) (lf 7584211047) (lf 15772418144)) (node (lf 88255274414894044026257412) (lf 15906480325) (lf 3195139) (lf 88255274414894044026257412))) (node (node (lf 11208302727) (lf 12819226767) (lf 8255152219) (lf 13087408144)) (node (lf 10182981044251920580612) (lf 35738222026805) (lf 55531914428452) (lf 131953475846196)) (node (lf 6375612443) (lf 1026937276964839618) (lf 62129856946225) (lf 16913399920)) (node (lf 127005338443943) (lf 14966972615) (lf 3211559) (lf 127005338443943))) (node (node (lf 22541666230281) (lf 62125695639569) (lf 139103322218709) (lf 117657945423896)) (node (lf 1677910035) (lf 16980091053) (lf 130857387475110) (lf 14362894422)) (node (lf 6509830161) (lf 5436399685) (lf 9445818463007429755056) (lf 6509830161)) (node (lf 1044931881915957412) (lf 62128917192721) (lf 3277117) (lf 1044931881915957412)))) (node (node (node (lf 1335443) (lf 3288703013) (lf 51132995510293) (lf 3178845)) (node (lf 1171471) (lf 8855234388183685070992) (lf 778319) (lf 1335403)) (node (lf 17593863946248) (lf 35738154827808) (lf 13429734148749316948012) (lf 131955623329876)) (node (lf 1351843) (lf 1794243) (lf 8188182622) (lf 1351843))) (node (node (lf 11074183301) (lf 3288719375) (lf 118761685827734) (lf 3244399)) (node (lf 10134659219) (lf 1556630) (lf 9445746397716005191840) (lf 131952670539816)) (node (lf 12550627475) (lf 1614019) (lf 7584210991) (lf 15301697636)) (node (lf 99517145063557) (lf 5436465223) (lf 3293443) (lf 99517145063557))) (node (node (lf 11208417415) (lf 35737416622121) (lf 14967070875) (lf 125353990062096)) (node (lf 117108257235091) (lf 106115557187765) (lf 61029808365639) (lf 116561118134336)) (node (lf 4228079639) (lf 5839118407) (lf 62129789829168) (lf 4228079639)) (node (lf 15503581351) (lf 1712209) (lf 3162411) (lf 15503581351))) (node (node (lf 79790579942186610048679940) (lf 91882494649641645491191824) (lf 16980386013) (lf 10201423896)) (node (lf 47830433718279) (lf 4362592315) (lf 132506789388457) (lf 15302418532)) (node (lf 53330676293657) (lf 5369282628) (lf 811091) (lf 53330676293657)) (node (lf 1044931881915941000) (lf 132506252353741) (lf 3178821) (lf 1044931881915941000)))) (node (node (node (lf 1409359877) (lf 7315234853) (lf 50583239688212) (lf 3342685)) (node (lf 113261375774854) (lf 1482805) (lf 1843297) (lf 2064547)) (node (lf 119307280507017) (lf 141300197744817) (lf 132507057823917) (lf 126458199326806)) (node (lf 55528357437477) (lf 5436448837) (lf 141304224686305) (lf 55528357437477))) (node (node (lf 1543577607) (lf 7449600047) (lf 123709622509721) (lf 3252619)) (node (lf 29138736029715) (lf 8254890043) (lf 6913040483) (lf 13087703092)) (node (lf 12684894363) (lf 6778626117) (lf 110620845065368920025317422) (lf 15435915366)) (node (lf 8412526040113556504708) (lf 7449731143) (lf 3244303) (lf 8412526040113556504708))) (node (node (lf 1140924423) (lf 62126769446959) (lf 53332555767885) (lf 16912613392)) (node (lf 12147957909) (lf 106115557138605) (lf 60480052543526) (lf 126456722931776)) (node (lf 423372451980984334) (lf 5839052807) (lf 132507057856721) (lf 423372451980984334)) (node (lf 26940786647049) (lf 62128917192783) (lf 3309867) (lf 26940786647049))) (node (node (lf 84122371432581) (lf 106114751766697) (lf 1826911) (lf 11275624488)) (node (lf 118207768879251) (lf 516155) (lf 131957033566376) (lf 1597547)) (node (lf 15100813465) (lf 647245) (lf 2072805) (lf 15100813465)) (node (lf 10994736881380318609442) (lf 1080987069898670284) (lf 3227975) (lf 10994736881380318609442))))) (node (node (node (node (lf 9518817198302440767492) (lf 1433763) (lf 5704933395) (lf 3260747)) (node (lf 9731940485) (lf 132503030833297) (lf 6510338127) (lf 14227767331)) (node (lf 14429642887) (lf 1581121) (lf 1007723) (lf 2064579)) (node (lf 123705863905425) (lf 1695949) (lf 1745077) (lf 123705863905425))) (node (node (lf 4630814725) (lf 12684992653) (lf 47834259308566) (lf 3195245)) (node (lf 7674638256168252833928) (lf 32988906012692) (lf 53332622934096) (lf 116559507521576)) (node (lf 7969714099905612644488) (lf 1153027620231053472) (lf 139104127393965) (lf 125359358771296)) (node (lf 55528894275589) (lf 7315628109) (lf 141303352131776) (lf 55528894275589))) (node (node (lf 4765048839) (lf 12819226791) (lf 1794139) (lf 92368640737296)) (node (lf 46732801155093) (lf 12685107355) (lf 59930162274341) (lf 126455917625396)) (node (lf 990895282450497676) (lf 55531042021381) (lf 1076488969238724782) (lf 16108052592)) (node (lf 10846892702916925472774) (lf 14027448519) (lf 3227941) (lf 10846892702916925472774))) (node (node (lf 22541666164741) (lf 62126769446957) (lf 15101305051) (lf 10201096216)) (node (lf 14295408773) (lf 16980123837) (lf 130857454854310) (lf 14227767363)) (node (lf 4362346521) (lf 127008023044231) (lf 9445818464107210014896) (lf 4362346521)) (node (lf 128104984289447) (lf 7584096337) (lf 3227955) (lf 128104984289447)))) (node (node (node (lf 1597573) (lf 1925307) (lf 1744981) (lf 3293521)) (node (lf 11610988677) (lf 132504104607889) (lf 778331) (lf 15301640227)) (node (lf 18143619751945) (lf 35738289143856) (lf 62129722662989) (lf 126458065109076)) (node (lf 319523) (lf 1695939) (lf 17249050813) (lf 319523))) (node (node (lf 13221568645) (lf 1433647) (lf 122060287959238) (lf 3342701)) (node (lf 5570207763) (lf 103366241058964) (lf 141302345441489) (lf 126455112319016)) (node (lf 972865490711117960) (lf 581699) (lf 62129856897103) (lf 131956428636256)) (node (lf 99517413531813) (lf 13758931085) (lf 3227907) (lf 99517413531813))) (node (node (lf 13355786375) (lf 16040583343) (lf 6376087635) (lf 116557896908816)) (node (lf 10182981059645083369476) (lf 35738221977645) (lf 59380406452260) (lf 16912908340)) (node (lf 4228128791) (lf 954875284410613892) (lf 62129856716849) (lf 4228128791)) (node (lf 11342766215) (lf 16040714439) (lf 3227943) (lf 11342766215))) (node (node (lf 1677860873) (lf 62126769446929) (lf 15101305045) (lf 123155503644696)) (node (lf 47830433718291) (lf 9298023808194401697964) (lf 132506789404901) (lf 15033172035)) (node (lf 6510092321) (lf 4765294601) (lf 1007715) (lf 6510092321)) (node (lf 8560081976655523119240) (lf 101553901350691461298487312) (lf 3309885) (lf 8560081976655523119240)))) (node (node (node (lf 1597587) (lf 4094042157) (lf 50583239802948) (lf 3244381)) (node (lf 9961593105863934074886) (lf 3959857203) (lf 123710025195735) (lf 1925283)) (node (lf 17593863929864) (lf 106115691421873) (lf 13429720636300764741676) (lf 16913170516)) (node (lf 1368227) (lf 1925339) (lf 8188182590) (lf 1368227))) (node (node (lf 13221798021) (lf 7449485359) (lf 122060220711062) (lf 3285391)) (node (lf 10403111059) (lf 1360022) (lf 9445746397716005126304) (lf 16912810024)) (node (lf 14698111123) (lf 1630403) (lf 7449927759) (lf 15772450916)) (node (lf 125905424130181) (lf 6376005711) (lf 3326211) (lf 125905424130181))) (node (node (lf 13355901063) (lf 26941189333009) (lf 122060556427418) (lf 126453501706256)) (node (lf 12147925139) (lf 12953559227) (lf 56631493189671) (lf 117660629778496)) (node (lf 6375858199) (lf 6912860231) (lf 62129789599792) (lf 6375858199)) (node (lf 15503515783) (lf 6510223439) (lf 3195179) (lf 15503515783))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 14832804045) (lf 15771828248)) (node (lf 5838659603) (lf 4362592303) (lf 131957033582820) (lf 15435874371)) (node (lf 53330676293649) (lf 4698177544) (lf 811059) (lf 53330676293649)) (node (lf 385069) (lf 123709085556881) (lf 3293509) (lf 385069)))) (node (node (node (lf 2483101701) (lf 7315365933) (lf 990910679573102740) (lf 3318163)) (node (lf 6493974569610265067656) (lf 33538661834789) (lf 53332690051153) (lf 98967321215016)) (node (lf 119307817394325) (lf 869299194305052832) (lf 139104396091597) (lf 14362173526)) (node (lf 29139809902597) (lf 6241787981) (lf 141304224686273) (lf 29139809902597))) (node (node (lf 2617319431) (lf 11879702695) (lf 123709622493337) (lf 3187075)) (node (lf 46730922074131) (lf 4228341811) (lf 106993846205060452603936802) (lf 116560312827956)) (node (lf 12684796045) (lf 6778691653) (lf 132507192058063) (lf 15772467302)) (node (lf 1368103) (lf 5302181903) (lf 3178773) (lf 1368103))) (node (node (lf 22541666164743) (lf 35737416605737) (lf 1567305453124927564) (lf 10939990040)) (node (lf 14295441557) (lf 12953559221) (lf 56631426072614) (lf 12885778496)) (node (lf 423372451980951566) (lf 6912794631) (lf 141303419314385) (lf 423372451980951566)) (node (lf 26391030841380) (lf 6510223437) (lf 3326251) (lf 26391030841380))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 6510338139) (lf 12080930868)) (node (lf 10268893319) (lf 516143) (lf 1925227) (lf 1925315)) (node (lf 12953329809) (lf 630851) (lf 2072789) (lf 12953329809)) (node (lf 1433773) (lf 1008921229322190992) (lf 3342663) (lf 1433773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaba3a7c35b0845 0x6e607281b905d2 0x1662174c4030849 0x31c15347518ae2) (w 0x1d5629685968ea7 0x5040a482c70275 0x1d662bc84248eaf 0x1c5438b85190e19)) (q (w 0x186431b862a8eb7 0x1d762ba84cc8c57 0x108c3afc5710b29 0x1d8e06e81248ec3) (w 0x13323b2c27d0421 0x14642c847678ade 0x16042bf86be8ed3 0x177430f86088ed7))) (q (q (w 0xada3b6c1fd070a 0xf0c3b0476f839e 0xbc415a43bf877e 0x7f42dc85de8787) (w 0x1d862bb84cc8bbf 0x166a3b8c4830955 0x147c2c847738a5a 0xac223dc47b0eeb)) (q (w 0x5ec36c47778396 0x14342c8477982fa 0x1df62c585988ef7 0x106a3bfc5730b31) (w 0x17740fe47818af2 0x1e0e29685568bbb 0xada09bc13708ad 0xb9c1944785832e)))) (q (q (q (w 0x4ba3c4c17b0f0f 0x120c211478b81b6 0x1e3e2bc82a68f1b 0xc4a3c8c16f0951) (w 0x1e560b7879385f6 0x16ba3cbc0710c85 0x1c2ec87998c7a 0x1c3cc86048f37)) (q (w 0x12242554799870a 0xb6c17682108f3b 0x926124809c85b7 0x16da3cfc1a10999) (w 0x15d426445b78b72 0x77a3d0c4170b73 0x66415447a38342 0x1e9e0d084ce8f4b))) (q (q (w 0x1b6a3d4c3010645 0x1cc1bc47ab867e 0xfb61f684aa8f5b 0x105a3d7c07303c1) (w 0x16bc00347b1867e 0xffc2b245af8b62 0xaa42bc84188b63 0x1ed619f83768f67)) (q (w 0xdda3dbc4890951 0xcfc36247b980e6 0x1ef62ef863a8f77 0x165a3dfc1cd0421) (w 0xf9c1bc47c185e2 0x7f23e2c0730f87 0x17640fe479b8f36 0x1f1e2b784c88bb3))))) (q (q (q (q (w 0x842302c6050709 0xcfc1ba42d585aa 0x1f2e13587a28f93 0xaa23e6c7810551) (w 0x5a43ce47cf818e 0x1f4e22e84168fa3 0x16a62d585a9000d 0x10a22d5c0f30221)) (q (w 0x58c2d547d581d6 0xda619b83688faf 0x8f429e82f50f79 0x12a23dec5950b32) (w 0x30c08b47d98906 0x1f760d081e08fb7 0x28a3efc08b0145 0xbec1884287850e))) (q (q (w 0x1f8e03987dc8fc3 0xff23f2c1d10d41 0x1f9e04f80a5011a 0xc123f4c07d0141) (w 0x21c3f447eb826a 0xb1e16382ee8fd3 0x84216ac2dd05a9 0x107a3f6c2d705c6)) (q (w 0xf1c25947ef8672 0x124c17d85988fe3 0xaa42bb84ca8fe7 0x1fde03981e28feb) (w 0x42600a80110211 0xd6c3fcc4930851 0x1ff61f583788ff7 0xc123ffc52d0b29)))) (q (q (q (w 0x10ba101c1ff0406 0x125c21748018932 0x201608284349007 0xb56170874b05a9) (w 0xada403c7ab0835 0xaba404c05700b2 0xf3c2a2480b8332 0x14dc29c876c879f)) (q (w 0x20362ba84de8a73 0x136a407c04d0259 0xc0c3f648118a5a 0x1ea2409c3270652) (w 0xa1413d82110fda 0x14b42aa47a99026 0x205e2b784da902b 0x12e240cc1030f09))) (q (q (w 0x12d240dc3f10932 0x13b240ec49708ce 0x2086295881f86a6 0xada411c4930e49) (w 0x15bc2cc482581d6 0x4b40158128904f 0x20ae06e82ae9053 0x842416c23f064d)) (q (w 0xca41808303050a 0x754159482f8646 0x20ce1ad84289063 0xaba41ac3010421) (w 0x202a41bc02b005a 0x100c20c480b8176 0x1c54296870e9073 0x13ee27684fa9077)))))) (q (q (q (q (q (w 0xdea41ec49305d1 0xeac25d483f87d6 0x16de2db80069083 0xaca421c07106f5) (w 0x1c82416c303105a 0x21160758103107a 0x1c92423c1d7056d 0x3ac081882305d2)) (q (w 0xad412382b69093 0x1e0e1f58782848f 0xac2425c4bd09b9 0x213e0df884d85e2) (w 0xac2428c2f10565 0x12f426f423f847e 0x1d3242ac35b10a7 0x1c5242bc65d04da))) (q (q (w 0x27a42cc64f04da 0x195242dc04d00a2 0x84242ec73904da 0xc9a42fc2e505b2) (w 0x13b211fc303047e 0xcfc39d48618a56 0xc411281ba90c7 0x14602882488063)) (q (w 0x151a018c1950061 0xcdc1b542498a16 0xd3619a834c86d7 0xd421a7c335069d) (w 0x65c0ec4351866a 0x1516285854483b3 0x6ea294c5090a51 0x6540de41bb832a)))) (q (q (q (w 0xf3e28583ce837b 0x145228bc5010a2d 0x63c0e345158a02 0x7260c781c8838f) (w 0x10320c8c1910535 0xcb41a4429b8662 0xd8e19783628693 0x14f20d4c18d0351)) (q (w 0x141425f440d8a06 0x6ae0c681aa897f 0x1fa20d6c18d0359 0x3cc3fd453d82f2) (w 0xefe24883be8a8f 0x1a29cc5030a71 0x16b400345b58b6a 0x1e2d980068b5b))) (q (q (w 0x7f22d9c5d503f9 0x176c0fe45d58bae 0x6462f3819083fb 0xe122ebc6010709) (w 0x181c1c245db8c06 0x180630483848bcf 0xa6a1c2c60b0709 0x184414d46038c26)) (q (w 0x181e31184be8537 0x18c225fc621097d 0x18fc2d946098c7e 0x175e31f85d68b67) (w 0x12fa14dc63f0535 0x190431344bf8c7e 0x16b632085ac8c17 0x176a2eac6410ba9))))) (q (q (q (q (w 0x18f42e345db8c82 0x173e31e85ce8b8f 0x6422fec63d0bf9 0x18dc00341918c7a) (w 0x7f631b81fc800f 0x17da2f3c6370bcd 0x187c30745f78c3e 0x184630f861a8c1f)) (q (w 0x18022dac61f0b69 0x17cc2e546018c3e 0x170e2f985c28b97 0x17c22e9c5f30ba5) (w 0x17cc2f245f18be6 0x17ce37f80188bcb 0x621c7c38f0031 0x1bf400c4335866a))) (q (q (w 0xcae19580188c27 0x6219bc3370031 0xe5400c43898712 0x186e3528018872b) (w 0x6230fc6f50031 0x1b4c00c46218dd2 0x189e38380188c47 0x62318c7030031)) (q (w 0x1be400c46378dda 0x18fe33480188c7b 0x62320c6f10031 0x193400c46698d7a) (w 0x5e00b83988033 0xe62007c00f0731 0x1a5c2f940138026 0x17ce34a86128733)))) (q (q (q (w 0x181a195c6850655 0x64c25f46078326 0x184e33e861a897f 0x188230dc6910c3d) (w 0x1a04311461f8d12 0x188e34e86268c43 0x18da313c6990c61 0x1a4c31e46318d16)) (q (w 0x18f632f863e8c6f 0x19a231fc68d0c81 0x191400c46418cfe 0x19162bb82a88033) (w 0x1882326c1a10fe9 0xa92334c0ff01f6 0x1a4e0d086858ec2 0x1a5614c82970f35))) (q (q (w 0x1a9615682a7033e 0x1af607f80fb0669 0x13a2369c07103c9 0xd6c36346e983a2) (w 0x102c1ae85ae8ddb 0x1b1a205c4250852 0xc4a378c6cd0a5a 0xfac2ac46f584de)) (q (w 0x1bf60e884e68df3 0x1b6136806d03c9 0x20d237fc1a10549 0xca419182790506) (w 0x1c1e18183268e07 0x1fa6381885f04f2 0x1fd6083885b056d 0xc615780310291))))))) (q (q (q (q (q (q (w 0x1e6620384050f31 0x13323fdc3e706f5 0x2ec2ba82af0332 0x10da41ac41d082e) (w 0x1e04153485b88fa 0x7040e1879a90cb 0xa0c13c82108f37 0x219e23f877c8507)) (q (w 0x21a61ee83e50709 0x21a423f858b0b29 0x16342ef486b8a9e 0x219c2a788690b2e) (w 0x120624084a890db 0xb4e2d985e905a5 0x1552437c26b0629 0x77a438c5010a06))) (q (q (w 0xe120c7c18f031a 0x18b428b487388b6 0x3c42db48758c02 0x45c08a80c5017e) (w 0x2fc076811090ef 0x21ee05d841a90f3 0x120243ec45b082d 0x11643bd448188b6)) (q (w 0x106c40584cc90ff 0xcc419683330de6 0x17c43c85ae9017 0x1814434887700ce) (w 0xf961f283dd0902 0x11822e0c0070b81 0x212a43bc5d70c2a 0x1cc0f248818a5a)))) (q (q (q (w 0x221625e88109107 0x3c00980170c41 0x7942638558910f 0x222603983e706f6) (w 0x14cc2c6845d0ed9 0x219c2cd8599094e 0x223619f837a9117 0xbf42cc488f80e6)) (q (w 0x224e2c684891123 0x17c44ac0f10229 0x64c265868e912f 0xb042ef4899831a) (w 0x153c435886d0b2a 0xca2435c4890956 0x15242d2825302c6 0x141c436489b893a))) (q (q (w 0x153c2a885971132 0x21aa405c80b0f3a 0x202c34386e70e22 0x226c129832105e2) (w 0x15242d2826304b2 0x9ac37282df093a 0xf943ce480b8b02 0x5a43828871031e)) (q (w 0x1c321f2c80b0b02 0xf9640583e51112 0xebe1d7803306a1 0xc4a1f2c58707c9) (w 0x8dc2cb479d85ee 0x8dc2cd480b8466 0x21b613a886b8466 0x17c08a804303c1))))) (q (q (q (q (w 0x1ede0b487b69113 0x9d428a860b0bc5 0x1452305c2190742 0x226e28085d70c4a) (w 0x16cc2f0489d8432 0x94267489f84ea 0x18362eb860c9143 0x1ee2451c2190a29)) (q (w 0x132a452c32f065a 0x6442ec48a78a0a 0x10342cb4191857e 0x41c08286229153) (w 0x33e2e080ce9157 0x212a2e0c04509bd 0x45a456c2370462 0x132a457c067018a))) (q (q (w 0xf0426d48b1897a 0x10c2e043c18776 0x7e430588988b83 0x226625e84c883f3) (w 0x22823d7c1c90f5d 0x16043a448a18346 0x22d61d3889a9167 0x22de1d183a7099d)) (q (w 0x16bc30c80bf08c1 0xa6a45cc6050bce 0xa6e208844b015e 0xee42bd84bd0819) (w 0xa6c2cc85950322 0x17842c680ab0c12 0x9d444f8115022e 0xa7410a81dd1166)))) (q (q (q (w 0x174c3d7419190d6 0x16541dc840d0c76 0x222445884cb0ade 0x21ac30581f90322) (w 0x122425583e90956 0x6460b487b707ca 0x22a20fcc3a71139 0x1db42ed82f50c66)) (q (w 0x132c458856f0a0a 0x177c317429b916e 0x1652304c5011146 0x1652305c5070a06) (w 0xbd4433463b8ade 0x1ef23d7c60903f2 0x1ebc26588b10ade 0x182426547af8c16))) (q (q (w 0x166c2ca82f50ade 0x1ebe1cf87af0772 0x222645c804506f1 0x45c44483a306f5) (w 0xa6c0ee81a3022a 0x127c224848503f2 0x1d2412f825502ea 0x16342cc41a38d36)) (q (w 0xee431d429b85ea 0xa6c304876d0992 0x161c38b8481082a 0xe7c3d781dd022e) (w 0x1d2434d81a30956 0x5d43db83e50b02 0x68e0c8825f04aa 0x132430484890535)))))) (q (q (q (q (q (w 0x1a0c196833306fe 0x64412a825f0346 0xb7c157419187ca 0xdfe1d384c88347) (w 0x17021f2c5870e2d 0x1404453463b897a 0x1ebe1eb83788d07 0x562067c0ab019d)) (q (w 0x10da119c233046a 0x160439d42358936 0x186a0c8c1911113 0x227600780170026) (w 0x63c169819d1105 0x1e7418a83130576 0x63e0c8829d1166 0x7921f2c58107c9))) (q (q (w 0x1a7416a48a38332 0x160437248a785c2 0x2ec45181a29153 0x6444548073022e) (w 0x16620c7c169031e 0x55c088419185e2 0x221e37088869147 0x1e82459c199099d)) (q (w 0x103245cc39d0742 0x12142cc48bb8c6a 0x22fe2c68596917b 0x17720c7c18f1111) (w 0x139a444c25504be 0x230e2a088c183aa 0x5c00780130c61 0x160439248c58e42)))) (q (q (q (w 0x232614d876c918f 0xdda465c405082d 0xd4c21848cd8686 0x23461c3849a919f) (w 0x16ba469c3050565 0x225e44b8879115e 0x2356242847f0c09 0x45243ec40510f9)) (q (w 0x9ec108415782ae 0x5fc194427b850a 0x235e1a98436850b 0xd9c21a48d981d6) (w 0x2376046814891b7 0x1e7246fc5ff06c5 0x22b4189425b84b6 0xf061e084aa915b))) (q (q (w 0x23861dc83b509b5 0x121c25543c18782 0x238e10e81a8890f 0x15c1e6842d06d1) (w 0x2de05b813a91cb 0x239e0b983e90955 0xca42c882230529 0x217c13d8706852b)) (q (w 0xdaa474c82f05b2 0x10d424c88eb809e 0x40c21948ed8866 0x23a62cf88e891df) (w 0x10d2478c3e70955 0xf341b548f38206 0x1dca47ac4350866 0x4ba47bc2fb0912))))) (q (q (q (q (w 0x29a025c1290096 0x20343a748f98116 0xbc407582b1037e 0x5bc3b8480d9066) (w 0x36c03e81248ee3 0x76602a81d891f7 0x16da47ec5330b29 0xe1420580ef01ea)) (q (w 0xefc1e248ff8c0a 0x20fa1dfc53306aa 0x3cc41e43c580de 0x240e23685909203) (w 0x1fa23fec06f0ff9 0x41c21a47e98316 0x241e2dc841a920b 0x2426224844f0831))) (q (q (w 0xcb419880c70835 0xcb419783769217 0x243e0be84b4921b 0x12ca1f6c16d07d9) (w 0xfec25b49118302 0xcbc3c649138b3a 0x12643f849158662 0x24604887568fe3)) (q (w 0x109a48bc16b0f25 0x1e7a48cc331065e 0x164248dc333065a 0xa2c3c4491d85ce) (w 0x248642986f6923f 0x36c0a48029024d 0x12e61f984b89247 0x249621983cd0869)))) (q (q (q (w 0xc4a493c0830249 0x59c189492984d2 0x10bc02b84329257 0xccc1978810925b) (w 0x24be0be812e9023 0x1642498c06f0229 0x125c22b48419082 0x24d61f585569267)) (q (w 0x9ac2ab493784de 0xfe404680a69273 0x23461c588d087f3 0x4a249dc4930845) (w 0x109c375493d82fa 0xcc419780eb0206 0x25060be86ee927f 0x1da24a1c57d0e09))) (q (q (w 0x64415849458b3a 0x24860e889208323 0x126a4a3c2a10af5 0x160435d445388a6) (w 0x1a8a48dc91b0e0a 0x6fc197891b1242 0x24543758103056e 0xdaa379c9430de6)) (q (w 0x40c15a491580b2 0x248649f812c9237 0x24824a0c6f31281 0x24864a0890d00b6) (w 0x24fc02d887b0249 0x10fc373890d1282 0x1bcc377832d0662 0x74415b46f39242)))))))) (q (q (q (q (q (q (q (w 0x243602788f290f7 0x722160c2c1061d 0x204438049218b9e 0x1bcc45286669023) (w 0x3c00b861e914b 0x151249fc7130026 0x9dc3b24941848a 0x1d96201842684ef)) (q (w 0x136c26f823b038d 0x7f42f682d09287 0x16420fec23d0576 0x16da2f6c2e70b3e) (w 0x18f24a4c0c10192 0x19dc0078013002e 0x24ce23289329297 0x12aa34ac695054d))) (q (q (w 0x10924a6c3e902da 0x2546201894f81e6 0x10c24a9c4410251 0x1ba2218c103087a) (w 0x824177495589e2 0x1d4421242ef83fe 0xaca4abc49305f6 0xcfc266495983a2)) (q (w 0x1dbe083876e92b7 0x6360c9818d12b5 0x255a0c9c57f0d0d 0x5e4092468781e6) (w 0x257e0b387e092bb 0xc7a3afc75f0849 0x2434096496182fe 0x3fc03d812492c7)))) (q (q (q (w 0x1f660b487d892cb 0x6362be818d0d1d 0x1a6a347c2cb0ef5 0x8ac294418d831a) (w 0x120c25349678762 0x6360c6819292d3 0x1a6a0c9c0bb0fdd 0xf2425d418d831a)) (q (w 0x11861cf84608793 0x1a6e1d3839f0ab1 0x15b23f7c2cb10fd 0x1e222b6c51f07ea) (w 0x11c4420487f84a6 0x107c2c183ae9083 0x199a4b6c14912d7 0xccc30346678de6))) (q (q (w 0xcce19984be8c0f 0x96a25fc90b0ccd 0x140443a425b82d6 0x1fa62d087e88de7) (w 0x22e21dfc491077d 0xf641df4875873e 0x25244398416877f 0xf7c1eb80630f32)) (q (w 0x634064837506ee 0x116c22e838490e7 0x242e25e879e9173 0x106a3cbc0730f2d) (w 0x226c3cc858b128e 0xe8410e801f007e 0x2214429837506ee 0x63425e84c9099a))))) (q (q (q (q (w 0x1ec43f787a6910b 0x259c0a447ef8d26 0xaa24b3c591128f 0x17c0f0496f834e) (w 0x252445c49718386 0x25ce0c687b10836 0x136a4bac4430969 0x1cdc44e497786b6)) (q (w 0x1ec0e781f0913b 0xcf428784c892f3 0x16fc065497b8aea 0x6b24bec18d0b52) (w 0x34c094497f842a 0x624097498181fa 0x87428a4983887e 0x26162ba84cd0992))) (q (q (w 0x4c00780170031 0xf2425a49878cb2 0x112c22784a68793 0x8c411d85568897) (w 0x23f62b888fc9313 0x1bca4c5c0c70c99 0x1bce2a985570432 0x1db2227c44f0c05)) (q (w 0x133426583a50a22 0x122c2ca4603831a 0x124c3af498d8b16 0x1234212498f81e6) (w 0x12443b6448d81e6 0x1d4a4c8c18d0916 0xe7c2544753852e 0x6343de49938956)))) (q (q (q (w 0x14e60c685388f7b 0x1a92445c18d1115 0x6343cd46a5831a 0x16a60c685a88f37) (w 0x16b2003c18d000d 0x6343cc45ad831a 0x16de0c685b68f33 0x16d22d7c18d0b5d)) (q (w 0x6342ee45b5831a 0x177e0c685de8bbb 0x16ca2ecc18d0bb1 0x6342ea45b3831a) (w 0x102e0c6840a8bab 0x1db2464c18d1191 0x634444476d831a 0x227e0c6889e9113))) (q (q (w 0x225a169c18d05a5 0x6340674897831a 0x18260c68608819f 0x7f247fc18d11fd) (w 0x63434a41fd831a 0x6360c689488d2b 0x252629985370e81 0x118623085e70c31)) (q (w 0x265617d816f0621 0xd7420685af0c69 0x18d63a7878d077a 0x139a4cbc10310f5) (w 0x1aa24ccc1d109e2 0x19724cdc71b0342 0x9242b4499d87d2 0x17642e781c68493)))))) (q (q (q (q (q (w 0x26861f38556933f 0x5c00780130c7d 0x16dc1c249a38e5a 0x269e0bf8324934b) (w 0xaa24d4c1050865 0xb40f649ab8342 0x65c3df49ad83e6 0x8a411183248f7f)) (q (w 0x16541db8552935f 0xd5421149b18a66 0x63430344918922 0x13a24d9c35b06ba) (w 0x25f20e9c1d306ce 0xcec4d2497d8156 0x253e249894e936b 0x14244dbc4750b21))) (q (q (w 0x26e618b831d0e96 0x1d2a4ddc1d109d9 0x26fe39b89bd8afa 0x13f43d181bf09cd) (w 0x94c3a5857d113a 0xe5c1c9838d0a16 0x223444e49c18d66 0xfa4038856509de)) (q (w 0x2704147898707fe 0xc74284850b0d66 0xe5c1c683931346 0x143c3cc8972911b) (w 0x156402e8065077a 0x13fc1bd87c91342 0x26fc19f83e90df6 0xa2414589870e8e)))) (q (q (q (w 0xe4c4d18253111a 0x1d2a02ec397071a 0x19628484590b22 0x1d2a02ec9b900b9) (w 0x26e6389888d8afe 0x142c37e405d80ba 0x270e0d081e49383 0x13924e2c5870d95)) (q (w 0x271e28584e700b2 0x142c0eb880909d9 0x27262c0874a9013 0x17602e89cb8d96) (w 0x1cda4e6c103056d 0x68444e49cf8b0a 0x16c3a5857d03ca 0xe4c1c680ff025a))) (q (q (w 0x3fc09649d1872e 0x94c4e886b300f6 0x27464e486cb0636 0x274e07d80d10251) (w 0x2d609680b5025d 0xc6c4e889d30731 0x3ec07f839893a3 0x20a4075883293a7)) (q (w 0x1cfc08187210926 0xc6c4e8882900ba 0x20ce29689a08637 0x1c4c201835b1275) (w 0xa3c2d8493b911a 0x14241c9838d0a16 0x16c441987468b63 0x24ec462843d1346))))) (q (q (q (q (w 0xe5c1c9838d04a6 0xc6c02e873f063a 0x16c64de84f88637 0xc6c02e87470516) (w 0xa243c189869067 0x94c18d88330b62 0x1cfc1cb8393071a 0x59408b431b80ba)) (q (w 0x20ce0d087b28b63 0x16442be8459113a 0x14241cb8393071a 0x274624489a29277) (w 0x10743a384c71029 0x24ec3d986b30516 0x1c4c44e86cb018e 0x15fc2be858108b2))) (q (q (w 0xc7428482530b22 0xe5c18d894b062e 0x17439f838d0726 0x59408a405d8e96) (w 0xc6e0638112862f 0x122425349d581d6 0x27660df82b293af 0x233c27049db83c6)) (q (w 0x1b2c063893a919f 0x142448185810e26 0xacc0ec82b49207 0x766269805d0416) (w 0x24d249dc0e31305 0xe4c144898704a6 0x1d1c296838d072e 0x13aa0ecc1d90516)))) (q (q (q (w 0xa2432c493586a6 0x1eb41bc86b300de 0x27763fb86b29307 0x94c27381bf03a2) (w 0x252c28581d90e7e 0x277e1c68393072e 0x1f5615c83530fa9 0x94c0df81e713b9)) (q (w 0x1b2c4ea871293c3 0x1cc2c285830572 0x1acc02e89e109fa 0xa3c3cb89da93c7) (w 0x17412986b313c6 0xe341c983971296 0xfac4c1479793be 0xa2414589870e8e))) (q (q (w 0x278427683530f2e 0xe4c1cb894b13be 0x76439f850b071a 0x260e03889c28f2f) (w 0xe4c1c684ef113a 0x270439f49db872e 0x1d9439049df83b2 0xd4c15a80eb0206)) (q (w 0x1cdc2c184e50e26 0x142c35981bf0f46 0x142c12989df09ce 0x1e5c0ec873f00ba) (w 0xd4c3fc87208ecb 0xac427680eb0206 0x76439f805d0a16 0x274c15a49df8f2e))))))) (q (q (q (q (q (q (w 0x77c0d089be93c3 0x277c12981bf0d66 0x278e07f836893bf 0x79c15884ed0206) (w 0xe4c285876513be 0x1e5c0ec873f00ba 0x261c03881e283cf 0xe3412984fd051e)) (q (w 0x16140df83970726 0x1b2c15981d10d66 0x76439f805d03ce 0x13941a987f883cf) (w 0x3ac081872103ce 0x1cfc02e850b056a 0x203a02ec79703b2 0x161c389405580aa))) (q (q (w 0x15942ce874a83b3 0xa4c285850907f6 0x82c102805d0522 0x1cb4129879483cf) (w 0x79e02e86e103ce 0x49c06d80d1066d 0x1fac05c456582f2 0xcdc06882b90ecb)) (q (w 0x1a5c081856500fa 0x17410582050522 0x138e1b381e709c6 0x94c0c789c30d95) (w 0x59c3c945658e6e 0x17437082530d2f 0x138e27186770f2f 0x19dc389833f0f71)))) (q (q (q (w 0x15923f5c43d0872 0xbac3a5456580e6 0x105c4b980650d96 0x1ac1ef83d70f32) (w 0xcfc1bb837500c6 0x159433b843b0e26 0xd4c27187eb0e5a 0x158435986fb09fe)) (q (w 0xa4c0f384ef0e6e 0x1084105805d040a 0xb2c032883489c7 0xbc4389830f067e) (w 0x68436582b50b0e 0x159433b810303be 0x1cdc02e86e104a6 0x14429e45658842))) (q (q (w 0xe4c21e88050732 0x1cb40eb85630522 0x138c27681bf0aca 0xa4c2b084ef0a16) (w 0x79c105805d040a 0x1fdc33b42918d66 0x138c27681bf0522 0xa4635982530a16)) (q (w 0x68419f81d90d95 0x1cdc35981e506ee 0x11241db89a483b3 0x109c1ba80ab073e) (w 0xcfc20d84170846 0x26e437d84ff0806 0xda401d81d900d6 0x1acc129839306a6))))) (q (q (q (q (w 0x272a0ecc7210e6e 0x13b40df81df0342 0x94c285829103b2 0x79c27787370d66) (w 0x82c02e82050526 0x79e23784b683b3 0x1f24148c57f0e25 0x40c34b86768527)) (q (w 0x21ec02e86e104a6 0x20241b444e383b2 0x142c0e884ed09c6 0x26ea0ecc1d90726) (w 0xa8c20e44e38a16 0xf0418588bc8a7b 0x76439f805d0dc2 0x14c40e2884a8617))) (q (q (w 0x13fc3b687991136 0x1d520e2c4050df6 0x18543a385b305f2 0xc2c396845f0b3a) (w 0x11641d38591038a 0x106c20e8571080a 0x133426482a3034e 0x1cfc25e850909fe)) (q (w 0xb3416782cb03b2 0x1b8444687130e96 0x1d443a741c580ba 0x83c10588d28617) (w 0xa643cd456180ba 0x16bc46a4563852e 0x1fae19f890a8acb 0x17623fcc0d10731)))) (q (q (q (w 0x20260d485c78b8e 0x203e21a88eb024d 0x19da45ec56f0fe5 0x2154390879711e6) (w 0x1cfc1c98915137e 0x1e5e2b081bf03b2 0x1d2c23a859d0b21 0x94c28483150596)) (q (w 0x1c82469c05d0dc2 0x234a475c43d06b6 0x214c475867702e2 0x1d1c14686590f2e) (w 0x6fc4df884b0a5a 0x1cfc02e86e10ac2 0x6fc4ee48d383b2 0x234e46982530ac2))) (q (q (w 0x19dc4758853137d 0x15840df879711a6 0x1e5e39681d90e7e 0x7164de81c50e6d) (w 0x1d2469c5310ed9 0xdec2dd817702ea 0x7141ef85ad062a 0x25cc0d38799080e)) (q (w 0x76c19f835f099a 0x1c4c12986fb09fe 0x212c1de84bd111a 0x174370879710a6) (w 0x76439f89bd0e6e 0x1e8c3598561037e 0x1cdc2b081bf04a6 0xc5202ec9cb137a)))))) (q (q (q (q (q (w 0xf9c25341778546 0x21920ecc483038b 0xbec2cd4561818e 0x212e06f81288f2f) (w 0x25ce288850f0ed9 0x1fe609488290ff1 0xa12029c05306d5 0xcfc20d428580ba)) (q (w 0x6fc3ee89c4930f 0x1eb4389835309da 0x1cdc3598073111e 0x159c33b84ef09e6) (w 0x1d1c285856b07aa 0xa124dec05d0a12 0xe4c1ff874b05ce 0x174284850b0ad6))) (q (q (w 0xa163a386e1071a 0x161c389833f139d 0x196403783d506f6 0x1424285856b07f6) (w 0x26e21c6c74700ba 0x159c27a8737067e 0xffe02e85090a16 0x160c38980c70b61)) (q (w 0x1b2c1bd83ff09f2 0xfec32c806f071a 0x15ac1ea89bd050a 0x174284850b0ace) (w 0x219a142c6770e8e 0x238c264438d85e2 0x2f44d243ff899a 0x238e2cf874a8b63)))) (q (q (q (w 0x16524dcc7470dc2 0xa124dec4850a6e 0xcfc43242859372 0x122c21149b9818e) (w 0x18924dfc35b0812 0x97c0f246258b66 0x18341f7419d833a 0x68406382ac8c1b)) (q (w 0x44405985ae938b 0x120406387cf0c0a 0x22be37d84ff115e 0xf7c1bd83a30959) (w 0x2776165895e939f 0x134c27cc57d09f1 0x10c3ee49df8e96 0x63c45086cb0b5e))) (q (q (w 0x121424188d51136 0x1cc37d84ff08fe 0x1e723eec7370156 0x162c30088c91112) (w 0xa6c25583d70f7a 0x13bc39b819d0fba 0x1bec27f89df0e7e 0x1cc4e78117022a)) (q (w 0x19dc14281750d66 0x1d1c3a5859d0e5a 0x11401285648fbb 0xf543d6837b0956) (w 0x2ac4e787dd0ad2 0x5d40398115022e 0x13fc285859d0e5a 0x1d1c02e86fb0a12))))) (q (q (q (q (w 0x1acc3a58677050a 0x1cdc44787128acb 0x15ac1ea857d0afe 0x142428586b30aca) (w 0x1d2c33b874700ba 0xd0c01184cc8acb 0x45c31d80ab0b5e 0x1f7625e86fb022a)) (q (w 0x1e6419f80bf0835 0x16bc14886fb09fe 0x23543ee806900c2 0x12b24e7c6fb09fe) (w 0x277e1ef833d06fe 0x250a4f2c4810521 0x17443ee806106e2 0x12ac4f286010c0a))) (q (q (w 0x12f41e089df139e 0x5d43a586fb09fe 0x17462be87368783 0xf0439f84f31381) (w 0x167439681db0ba2 0xa423eec7470e96 0x1964037837b067e 0x1cb24a1c3d507f6)) (q (w 0x1cfc39b89430782 0x159c2b584f309ea 0x1d2c2b281db0fba 0x14242858747050a) (w 0x22fa142c67700ba 0x59c33b43c185ea 0xb4c4ec87a28acb 0xa14359826b09fe)))) (q (q (q (w 0x1f7416786ca8fbb 0xbe42be87370b02 0xc5418982bb05e2 0xa14359826b0aca) (w 0xb9c48145658e96 0x52c22847dd8b42 0x43e08781e48297 0x1762481c0730225)) (q (w 0x225c3024943912e 0xedc29985569383 0x2766039837a939f 0x159437087dd0e95) (w 0x159639686770d66 0x21a23eec5810d95 0xbd417c84ad0bbe 0x1204165821f00ca))) (q (q (w 0x5d418a85a70626 0x152437d84ff060e 0x1961428677093a 0x1db42c087530d95) (w 0x14d42a584a708b6 0x144433b86fb09fe 0x43a0bac2850a1e 0x15c420b8419098e)) (q (w 0x43e2ab8595094a 0xa14087853302e9 0x1d4c3b641758cee 0x155c0c785350d96) (w 0x128c23f84850906 0x1304288850f02ea 0xa1433b86fb09fe 0xf744e041758ba2))))))))) (q (q (q (q (q (q (q (q (w 0x120437d84ff0956 0x2706142850f0cee 0x120c0c789c50d95 0x174433b84c11382) (w 0x222a0bac74b02ea 0x43c29a854b03fa 0x19414286fb09fe 0x19633b8175043e)) (q (w 0x63c36580c71065 0x19dc03284a10906 0x17c45740658982 0x1b2c06381a1022e) (w 0x27042428483031e 0x19dc260850f00ca 0x1963a585d1050a 0x43e33b81690ac9))) (q (q (w 0x22fc36582bb0ea5 0x1214241876d031e 0x5d637d84ff08fe 0x43e2b2810f0955) (w 0x19dc260850f02e9 0x31c3ee4175850a 0x20ce250841d03fb 0xe9441983a70959)) (q (w 0x11fc24281750de6 0x98c2a68551021e 0x159437d806504b2 0x1d2c14286b30cee) (w 0x272a032c74b0522 0x1d2c33b85d11316 0x1acc032874b0522 0x43e135830e80cb)))) (q (q (q (w 0x3be07780f50b6d 0x1cfc28789990e6d 0x87c29685330eda 0x13fc28585590aae) (w 0x5d603282850df6 0xa4a23fc2cf0fb9 0x1cfc28b84e306a6 0x155c0ba852d0702)) (q (w 0x1d2c03282850ab2 0x5d627f85df0c5e 0x174190c2e70641 0xbec37085a10703) (w 0x19da2a8c74b05e2 0x14d42ec45659256 0x1f7616585908de7 0x1dfc20c82a708b2))) (q (q (w 0x1b2c38980c70ea2 0x1b842d089c90afe 0x19dc28485510aca 0x13222b2c74b0e5a) (w 0x1db44cc8737067a 0x14b4299854d0e7e 0x166c14d856f0b16 0x1bec27f850b0b32)) (q (w 0xa1412e826700ca 0xbc41c0454d85f6 0x85c3b643818b42 0x163415385330746) (w 0x166c20d84190b16 0xe043a885990efe 0x1b2c38980c710d6 0x153437089c90afe))))) (q (q (q (q (w 0x19dc37d84ff0aca 0xe063a5872d050a 0xa4a2a6c267061d 0x26641a9873707ce) (w 0xe04032850b09c6 0x8642a94293850a 0x71c2e988690aae 0x136c11c8047133e)) (q (w 0x15bc2c5858d09ba 0xa4c39f87ff0a5a 0x1940ed86fb09fe 0xe063a582850702) (w 0x1cfa2b2c45d0ed9 0x1d2c14287730526 0x186422f42938702 0x124c14943818bce))) (q (q (w 0x18661d183808bcf 0xe8c2ac830d0ac1 0x1772419c39f074e 0x273c45f826704ba) (w 0x185430885d70a66 0x1bec27f883308be 0x7f41498909050a 0x1d2c33b85810d96)) (q (w 0x5d41ce876c9067 0xc3416685350a66 0x15c4153859708fe 0x20cc20c841d0af2) (w 0x1bec27f85810d96 0x7f41498909050a 0x1cb433b874b0aa2 0x1b842d0878682eb)))) (q (q (q (w 0x1d2c02e816302ea 0xdac21b41758e5a 0x11f41c9876f10f6 0x44407580650526) (w 0x179c39081fd02ea 0x1d2c14886770e96 0x5d622e84ac80cb 0x19603284890525)) (q (w 0x7f61db83bb06e9 0xa1617c82f50bb9 0x1cfa148c8170ea9 0x1c44ed837906b6) (w 0xf541fd865904d2 0x142c2ce85670ad6 0x1cfa149c05d0a12 0x1e8c3f581bf09ce))) (q (q (w 0x1c4c2be873709fa 0x1acc032850b087e 0x152436581db04d6 0x6fc426875488ff) (w 0x23ac4bb84e10ade 0x1aca256c0650a5a 0x12b439f84e308fe 0x10844e4839306d2)) (q (w 0x154637080650ff2 0x25dc42a84d91109 0x1cfc25e8491067e 0x1c4c27987370806) (w 0x159c2bf86b309ea 0x13fc285859d0526 0x1b2c02e86fb0a12 0x7aa149c74b1392)))))) (q (q (q (q (q (w 0x271c278807b037a 0x11fc39f86b303ae 0x19402e8205095a 0x1cfa0dec0091392) (w 0x1acc134878309da 0x13c03b807b0cb2 0x15440de812d00aa 0x15637080650a16)) (q (w 0x38c20f802f025d 0x274c389846d087e 0x1d2c0328055108a 0x1cb437082930e8e) (w 0x1964137879280ab 0x6f60328163030e 0x1b84149874700aa 0xc144f040558e5a))) (q (q (w 0x83c10581bd1052 0x194081843d0dc2 0x9a44ed84f8837b 0x23b409642058d66) (w 0x5f40328103087a 0xfec32c820509e6 0x1d1c2ce85670ad6 0x174284850b037a)) (q (w 0x272436586e100ca 0x1cb43a580550e42 0x6f6017841e80ab 0x2472102c3bd0709) (w 0x1424107c5a108ea 0x15639680550e96 0xa4e15881bf09c1 0x1962236c3fb0ad5)))) (q (q (q (w 0x137223fc4ab07d2 0x14b43ff84ad8ade 0xee61dc876c89f3 0x219c167886b1326) (w 0x1e540b787710b36 0x13fc14d82fb132a 0x1b2c02a84830df6 0x17a416845099392)) (q (w 0xb9c2d245518b66 0x159e02a849d0a92 0xc9c2b388e30e8d 0x253432c8185063e) (w 0x1b8402a848300ba 0x1e222b3c0650a12 0x13f22f3c7470b3e 0x13942f385490afa))) (q (q (w 0x1e341a9874f0e7e 0x159c17887510e96 0x120c032805d0a16 0x142628486e100aa) (w 0xd4c271874f0e7d 0x159c17887510f1a 0x138e02a84830a12 0x142611c823d09b9)) (q (w 0xbc4188816f00a9 0x1c840328103056a 0x38c095456789c6 0x159e2b386e08bcf) (w 0x1921a7c02f069d 0xbc427187211236 0x20c4a686588bd3 0x1540328163024a))))) (q (q (q (q (w 0x61449346778176 0x19dc25583e90cb2 0x19de05d806500aa 0x1742396c17b00c9) (w 0x1d2c3bf82a50342 0x272436586b30bd2 0x74448a84368ba3 0x253432c808303d6)) (q (w 0x1741cb83930936 0x6640328055093a 0x1c843bf86770556 0x272436585e909c6) (w 0x19408185670ba2 0x1822155c4e30e42 0x6fc0ef87cb04aa 0x21cc22e835309da))) (q (q (w 0x1cfc2ba8645082e 0xcfc3f5879f099e 0x1bec27f850b0342 0xb3c2be873700aa) (w 0x2234389874b059a 0x1b8435989cb0556 0x3443b7839889ff 0x138c390806501b6)) (q (w 0x159e4f080648a17 0x159c10587650731 0x5e423f420b8ede 0x11fe02a806502c6) (w 0x19410580810249 0x138c390850b08fe 0x1c84032810309fe 0xd9c21b420b89c6)))) (q (q (q (w 0x19406d80d10732 0x16c46b87c28733 0x1dcc39f8399024a 0x126c3a5859f0e8e) (w 0x1cb418f832905e2 0x19402e83970726 0xb2c2718721093a 0x17602a820b0556)) (q (w 0x172105c21f0ab1 0x138c39080650206 0x1960bd884a80bb 0x152155c33f1069) (w 0x1d7202ac05d0912 0x3242d7405d867e 0xe5e022897c8727 0x199c20182e90846))) (q (q (w 0x11fe0b385aa8733 0x105a271c5b50509 0x117a1bfc34506fe 0x162c2bd43838706) (w 0x79411881c889ff 0x11c0f0450b83c2 0x168423a89748acf 0x7dc0e445ab8306)) (q (w 0x142c4bf81ad03c6 0x17462a98744835b 0x16d42e685c90359 0x13642cd45e98b5a) (w 0xb3c0d282ac8c8b 0x166c22682048cb3 0x8162da82850b32 0xc606e82df0061))))))) (q (q (q (q (q (q (w 0x6b233bc403130d 0x175c30285c50b9e 0x77c26c81c88d67 0x6b62e981ac8d97) (w 0x1b8637285810d71 0xccc30385c50359 0x15ec22686b2835b 0x2ce2f480b3035a)) (q (w 0x6b61a083551349 0x2ca199c4030e9d 0xe8c201834106aa 0x108c199836f008a) (w 0x240433382e90806 0x19dc20184190836 0x16dc10240b38c16 0xcce49085d8840b))) (q (q (w 0x1dca018c17b0061 0x13a22f4c4f9109e 0x65c10841d783ae 0xad415b83010606) (w 0x8c0f2460780aa 0xbec3224677803a 0x97c2ec85cf0a16 0x8c33b81e104aa)) (q (w 0x19164be8045003a 0x199c454860b0536 0x108c02280b31202 0x142a359c2e90806) (w 0x161401846fb8b9a 0x1604480867b08b2 0x105a359c29d0d66 0x1c4e201842306de)))) (q (q (q (w 0x105c2118025072d 0x2404333840305d2 0xe5e359829d0166 0x1ace0cd82cf0559) (w 0xab40f283090efd 0x1c8601080270552 0xb3c0ef823b0bb1 0xbec187859b0546)) (q (w 0x3042d785b51112 0x812396c6670192 0x106c35983a30e42 0x1143338644840b) (w 0x2cc36486b90536 0x100c21183971202 0x85c156464585d2 0x163444846b38336))) (q (q (w 0x1acc43585d88e43 0xef42c583848e6f 0x79239fc59b0b32 0xbfc2ec819b06de) (w 0x1cde39087370e7e 0x1cda3a3c21903c9 0x16bc20c841b0746 0x100c21180450b6e)) (q (w 0x182c3a5c66705d2 0xc242ef873e8ebb 0xef41c0430984aa 0x1d962cc859b0b16) (w 0xdbc1ad81c903c5 0x1d9417c85d90b9e 0x1d72184c29b0612 0x142a3aec2e901ee))))) (q (q (q (q (w 0x1b8c2e7876f8ffe 0x85c11889450bb2 0x1b6c2b982970596 0xab40f281e10db2) (w 0xd1c01082050552 0x11643ae8003033e 0x11433384190836 0x182c17484030846)) (q (w 0x251429a86e28007 0x8bc17f82db0b36 0x6840cd86db0bb2 0x1e0e02a84750d02) (w 0x133c349821f05a1 0xa9417f877e8f0f 0x1f0e2f582d10bb2 0xfec2ce85190ad5))) (q (q (w 0x984131864b0dc6 0x7dc29586cb04a6 0xb2c4a286e28ad7 0xe9c1cf82a50aa6) (w 0x26342ca845f0ae6 0x1e1c36d87c30ad6 0x11420a87210f06 0x182c17484030846)) (q (w 0x142a2b5c4750bd6 0x1c843c186cb86b6 0x108c022856b0e26 0x15ae30582e90806) (w 0x15ac389c29b0e59 0x63430e85af0c16 0x11406085ad0b9a 0x32417484030846)))) (q (q (q (w 0x13fa2b5c6670006 0xcfc19d81ad1366 0x1b6227fc0c10806 0x182c001856b0e26) (w 0x108c02289010c8a 0x19da001c2e90806 0x1684331839910fe 0xe5c48080b30d86)) (q (w 0x16bc39b456b8006 0x108c02286670b6e 0x106c1d1867505d2 0x1dba322c4030832) (w 0x25142ea86790b9a 0xa5c16582170462 0x7940f086710ae6 0xd1c01082a9055a))) (q (q (w 0x11407b8645033e 0x106c33a82e90846 0x1916201841908b2 0x68426784150f61) (w 0x83c286857d0ce2 0x191620189010c8a 0x15439c8691105d 0x1c4e2d081890afa)) (q (w 0xba439bc0f70e95 0x17343ff81c88edf 0x85c11885d50e26 0x7842b982970596) (w 0x8415482ad03ca 0x182c3ae819f068e 0x106c1748423008a 0x62409245d58806)))))) (q (q (q (q (q (w 0x13644c683848ebb 0x16c28581e106c2 0x6843f783450eba 0x1ce21b0c5a10806) (w 0x1d7602a869111d2 0x166a389c2e70e25 0x176417f87838a6a 0x16bc0cd87130e42)) (q (w 0x16b42e6860b06c2 0x2ec0c680c10192 0x3ac2018423008a 0xdbc365478785d2) (w 0x30406485ad0b9a 0xba42018423008a 0x26341d3845e8ff3 0x77c0e484d9102a))) (q (q (w 0x1c843e181f704c6 0x1e1c3fc84170e26 0xc1c075860b06c2 0x63430e85af0176) (w 0x11406485ad0b9a 0x30417484030846 0x1fba0e4c6670baa 0x72432241f7867e)) (q (w 0x7262b580031202 0x1cac174819f0e6d 0x784427877e86c3 0x3ac1b082a906de) (w 0x100c20d82e90846 0x1084207895286c3 0x2ec2eac2e901d6 0xc1c33783610ef2)))) (q (q (q (w 0x2404001856b0392 0xc1cb86ce8007 0x11418486e48393 0x106c1d182e90846) (w 0xa9c30584030832 0x67c0cd874b0532 0x1b92184c60b0cce 0xc241548299040a)) (q (w 0x108c02286670c16 0xc26201841905d2 0xa5c11886b30aa1 0xaa415681e103ca) (w 0x100c20d819f0042 0xc24183876f06c3 0x1cb437243098e92 0xe5e02287490e42))) (q (q (w 0x15ec1cf858b0c09 0x13fc4d9841706f6 0x624092805b06aa 0x2ec20187310cf6) (w 0x199c06480c10b5e 0x1d2407581a10542 0x108c1848397008a 0x1b2a2b5c40305d2)) (q (w 0x19ec0c4812500b6 0x17341cb856b0e62 0x2ec06480c10b5a 0x11407586670612) (w 0x72417484030846 0x198a001c9010006 0x53c25541c98b02 0x176c184c73f076a))))) (q (q (q (q (w 0x1d3c28585cd0ba6 0x8c20b887d08ba 0x199c1cc801d004a 0x100c21180450c16) (w 0xc48080b305d2 0x163415d85988167 0xa1411d859a872f 0xdbc43582d103c6)) (q (w 0x22e4300876d0be2 0xe5c22e845b0c16 0x1d2c14c82a706aa 0x108c333819f0336) (w 0x182c20184190836 0x8141b0874a86df 0x10641b782a90532 0x108c022860b0cce))) (q (q (w 0x22e2102c2e90806 0xc26305845d0612 0xd860a7839d0e7d 0xc2420b84a9094e) (w 0x182c3338205031a 0xba42018423008a 0xe00189010166 0x117c30a83550bad)) (q (w 0x9642ec40b38746 0xbdc2ec420584c6 0xdf41c142f385e6 0xdbe3ae86da85ef) (w 0x6b619d835d0359 0x3e421380410acd 0xe249800286fb 0xe0e2ce859f0db1)))) (q (q (q (w 0xe021ccc5190bd9 0x14664e784490d36 0x1b322b3c1970565 0xdea2b5c6c30b3a) (w 0x15f436245cd803a 0x84602a82108c2b 0x1fb216dc05505b5 0x154409461d80aa)) (q (w 0x1a6e02a885e8c8b 0x1c0a007c055001d 0x15414146b380aa 0x4e02a80128507) (w 0x9ea00bc055002d 0x154474427b80aa 0x1c0e02a87a88d97 0x9da389c0550fd1))) (q (q (w 0x1543df427780aa 0x17361cf85cc80ab 0x1902001c1db0005 0x9ac2ac472d801e) (w 0x1d2e17389668e6f 0x188a3aec0fb0c45 0x4c31b476f802e 0x19823c3c00f002e)) (q (w 0x10623d4c0031202 0x4c39647bf818e 0x5c309472d802e 0xc0413b47c3801e) (w 0x1c1a194c3290646 0xca416c869b04ee 0xe6043803884ef 0xb6600780130edd)))))))) (q (q (q (q (q (q (q (w 0x1c1e16682cf0bb9 0x1dbe33780c70d85 0xada3f4c4bd0999 0x1bb2084c1970212) (w 0x18fa3f6c35312aa 0x1b723f7c0d101b6 0x60c13b47f992aa 0x20be0b189529027)) (q (w 0x1952419c5810d3d 0x1c9a422c0830b0a 0xbca425c72912aa 0x5ac18a831104ca) (w 0xb6212dc25b0e0e 0x1f0a132c3f307ee 0xc0410842d98026 0xca411f869a8603))) (q (q (w 0xc2c086b68653 0x213e001869f0f87 0x1a720e4c1c90cf5 0x25440e448558b02) (w 0x3dc0d641c98926 0x204e2d0881290bf 0xc02439c65f0cf6 0x5ec0e443018606)) (q (w 0x25943ae860690ff 0xabc0da81af0b02 0xc0c42487768ebb 0x21fc3ae82e1114e) (w 0x72406e884f0392 0x5ec35c42e19152 0x1b3c2d083288ebb 0x1ae433f82e901d6)))) (q (q (q (w 0x724249875d0baa 0x4b22eac2e1109e 0x344320807b0882 0x103c17480eb01b6) (w 0x213c0e4875d0842 0x175617084930baa 0x20f433f80eb0651 0x1d7436785d50b42)) (q (w 0x213c0e482e10d72 0xb861a089b48393 0x16da194c8330d6d 0x165a2eac0bf018a) (w 0xe7c1bd475d8a6a 0x25f42e687648eef 0xbec2c582e1082e 0x108c022832f0fe6))) (q (q (w 0x100c24882e90156 0x2ae0e484930216 0xfa43f987671089 0x4ac0b180230956) (w 0x11044a9897d082a 0x103c055849d0f22 0x11419780eb0842 0x42c24982e90846)) (q (w 0x2ae0e484030f86 0xcbc2e6c2fb0ec9 0x127441784aa8ecb 0x106c1d1836d0eca) (w 0x108420780ab1072 0xba407584030846 0x2ae06e81c90926 0xd6c343887b0ce5))))) (q (q (q (q (w 0x100c21182e901d6 0x2ac0e484930f86 0x1d9625e837e8157 0x1d9e4aa83cf1331) (w 0xac426682f1104d 0x25f40e886c50046 0x1a7c35d86ed0fda 0x108c02280eb0156)) (q (w 0x124c17484030836 0x198a376c0030216 0x72405586ed0d0e 0x108c3f687ba8393) (w 0x2ac001869f0806 0x1cea055c4930392 0x1dbc20d41c986de 0xfc425b436f853a))) (q (q (w 0x168c38146ed8b3a 0x168c2ce86e48f23 0xa4e17882928f87 0x1dda3f6c5350aa9) (w 0x96c03ac73f00ea 0x42c333882785f6 0x1b744098742905f 0xd6c419c1d1032e)) (q (w 0x1cfa41cc2f10562 0x49402d88390eee 0x16dc2dd882f02fa 0x1142d685b50b5e) (w 0x108c05d80c10192 0x100c17480eb0836 0x199c24980ab0006 0x96c32947778216)))) (q (q (q (w 0x16dc184877902f2 0x1144a985b50b5e 0x108c05d80c10192 0x103c17480eb0836) (w 0x124c05584030842 0x1dde3bb810b0cce 0x204c2dd88270cc9 0x16b42da85af0b6e)) (q (w 0x324022867b0cbe 0x106c21180c70182 0xc20184bf05d2 0x209e3bb84930156) (w 0x32402285b70611 0xba420d84230182 0x124c0558403097e 0xc24413836e8613))) (q (q (w 0xdbe05584030eee 0x17361d1832d0b99 0x1dde2018423093a 0x2cc419858b0321) (w 0x3ac1ad849d065a 0x100c17484230eee 0x108a059c36f0926 0x1dc424984030b9a)) (q (w 0x124c201842306da 0x212c22d885e8323 0xdbc196833f06b6 0x100c21183530166) (w 0x166a059c49305d2 0x167c48f436f8a72 0x15cc0aa84508b9b 0x124427f82e10e7e)))))) (q (q (q (q (q (w 0x63406084170676 0x100c20c8423008a 0x199c24982e902ab 0x2ac05984030f7e) (w 0x96c2dd80748167 0x16bc2da85ad05f6 0x106c06080c9031a 0x1a8c48080ab0322)) (q (w 0xba42018423008a 0x1d624980030166 0x8fc0c8c69b0529 0x1adc38985a10d96) (w 0x19f403a86a10312 0x2cc17480eb0f52 0x55422c84930006 0x2cc17486a30156))) (q (q (w 0x6aa03ac4930006 0x172c15482a70436 0xcfc0d688b90532 0x116c20184910682) (w 0x108c3518309082a 0x100c03a86ab0926 0x55600180b30156 0x12a4253818d06c1)) (q (w 0x1aac0aa84170832 0x11435180ab00ea 0x2cc17484030846 0xdd2001c4930006) (w 0x124c2ca4075873e 0xc055c5030a0e 0x2ce1e784e68007 0xf3a0aac3e70ee1)))) (q (q (q (w 0x150427341ab849e 0x16741fd84ba835b 0x96e2968816847f 0x188a14ac2eb1055) (w 0x5a174c08100f6 0x180a184c46708e6 0xb9c35c43618ade 0x1194238872c879f)) (q (w 0x1146075887a8807 0x13aa233c25d0fd9 0x9c43244ff8a56 0xddc01f84de8a83) (w 0x172e17889588b77 0xaca262c4c50835 0xfd425d431d863a 0x19f60d2876c8c07))) (q (q (w 0x21ea27fc35309fd 0x93c158469b81f6 0x1dc61f083848e7f 0x186620d86190831) (w 0x15423bbc2fb0ee5 0xf841c047a98436 0x1fb6038883e8f7f 0x812413c3e91085)) (q (w 0x20ae28581e50b9e 0x1932170c32d05c1 0xd82196c2ad0d1e 0x166c2cc85350a66) (w 0x2cc27443618e42 0x20be18082b28167 0x20ce2328471110d 0x13fa22bc13908ad))))) (q (q (q (q (w 0x17c08a44ff837e 0x20e612e870680bf 0x4ea297c52f11a5 0x18c0f1413b88aa) (w 0x210e21d88ee907b 0x1e622b6c59d0ad9 0x86430447998662 0x1236204848c8c13)) (q (w 0xfb23c8c1830f21 0x14044b948458912 0x14be281852e9093 0x14623dec60b0f79) (w 0x1bc08b451990e2 0x155242fc171109f 0x67c1544871843e 0x22162c5876c90ff))) (q (q (w 0x49a445c519082d 0x2124264488d80fa 0x229e25687549123 0x13a2454c2130bb1) (w 0x1d9a3c6c78d06a6 0x684196424f849e 0x190c17386b2865b 0x22be32f816302da)) (q (w 0x45a01ac035083d 0xa5c15448d380e6 0x23a62bf866a91c7 0x20e418948eb8006) (w 0x67c28548398622 0x21c07381488a17 0x1a9c07989029203 0x8542ac49038006)))) (q (q (q (w 0x15fc481491d843a 0x904108490391d6 0x182630484ca8483 0xbc429587d509d5) (w 0x1e342b887510b2a 0xe944c8478d8906 0x1dfc3ae84cd0996 0xa7e2b98577053e)) (q (w 0x2662374c3370dd1 0xa5c14f424f849e 0x10a214fc2ad0552 0x263c249852b126a) (w 0x1f5648181d101e6 0x1094034897b11fd 0x3cc24684930226 0x1b8c36f86d1077e))) (q (q (w 0x123627886db09e6 0x69c4b783430ec1 0x10244bd8604834f 0x120c1df84250816) (w 0x247e1d483508ec3 0x240c3ea847f0919 0x16843eb827688ff 0x1cac14f872e891b)) (q (w 0xd4c24482131096 0xc7c21382f10602 0xaa416585790eb2 0xc740f58199055a) (w 0x24640b1805b04ee 0x134c07981110226 0x23c214fc48d03a2 0x120c366842782d2))))))) (q (q (q (q (q (q (w 0x13cc246829f0d86 0x58c2288110853f 0x2094089445184ee 0x114418e81f300b6) (w 0x11fc084829f03a2 0x1fca084c9030842 0xa5c153429f8ae6 0x10a4410875e863b)) (q (w 0x23a223fc49308a3 0xc52084c0030212 0x123616782ad042a 0x1b523eac1811225) (w 0x1f5e001857f0d0e 0x108a410c0f308a1 0x22ea197c32f0662 0x10a43af840b077a))) (q (q (w 0x10a62d686fa8663 0xec449f84430791 0x16ac0a1814908aa 0xb9c23a8183041e) (w 0x1bee0e888208b57 0x18d2410c483084d 0x15d42ca8599047a 0x1d6c0d084cb0ade)) (q (w 0x120c00186e70a1a 0x17b422c87d88c6b 0x1a9c41087150c6a 0x16ac38584830df6) (w 0x2ec00184210afe 0x1f5c08480bd0186 0x18d62bf870a8b57 0x16ac2d087d98006)))) (q (q (q (w 0x120c37d48218fae 0xe8c2fa83488df7 0x4344ec85a90ec2 0x23c41f381d906ba) (w 0x182c05e80c30f8a 0x1c5437d86a70906 0xc410857f0dce 0x1f5c2d5859f0212)) (q (w 0x17e07a805e8213 0x1d7c212823d0ea1 0x4243b540f58662 0x5dc0f241098006) (w 0xc4417a8888821b 0x10242124177862a 0x16fc06641d98916 0x1bca066c6670b52))) (q (q (w 0xf842ac85570a26 0x102a102c605040a 0x23aa198c5af01f2 0x3ac4ab41098212) (w 0x109616587e086bb 0xab2245c1a10995 0xad20c9c6930326 0xd7443d45138602)) (q (w 0x139c0d584e88b57 0x1e8c0df82b909fa 0x1a9c135857d0e1a 0xc38a835d0b56) (w 0x6ae001857f0d7e 0x14340d088bd0995 0x11d43b485910e1a 0x16ae2ce80030596))))) (q (q (q (q (w 0x1c3214fc29f0dfd 0x16ac14f86f38afa 0xd740d5887b0d4e 0xc2bf86bf0e16) (w 0xc34482768357 0x684379429f8b42 0x1c4c32788590da6 0xa7c353870b0d12)) (q (w 0x1b2c00186bf0e16 0x15fc34481ab0daa 0x1c2c084817d0006 0x108a0d5c0030afe) (w 0xfa432b429f8aea 0x2ec0c1874a8847 0x25a2d5c739065a 0x62436540978b7a))) (q (q (w 0x1b4e0c286ca8b7b 0xc4a248c4910f79 0x14a2379c2f904aa 0xbac1e746fb935e) (w 0x1d2e2b8874e879f 0xfa432d475f8ffe 0x102c07b83308cb7 0x1ac1a187fa8663)) (q (w 0x3be03380ee8817 0x1032033c0670fb5 0x219a11ec595047a 0xbfc2cd43c38786) (w 0x107c35e812a881b 0x140428185d08ec3 0x1e8e1d388768ba3 0x1f1606180bd0b6d)))) (q (q (q (w 0x19ca26ac4d50af5 0xd6c3dc47d78212 0x1fcc249874a9043 0x1fce249875e8e97) (w 0x12ca2d5c5ab0d99 0x1a4466484b830e 0x222617c830e90b3 0x1d7a122c24503dd)) (q (w 0x16cc2f048bb8906 0x792139c2730b67 0x9ac3fd8737098e 0x1df41b045e187ce) (w 0x122e245873486c3 0x17463a283e70ba1 0x10ba39ac1a112b5 0x1f0448d48bd8872))) (q (q (w 0x166a466c5030a0e 0xac421982f108fa 0x31c2bf871091d7 0x182c0a988a29207) (w 0x160436489030b2e 0x233433a85030a0e 0x136a283c7490e3e 0x1062281c5050a06)) (q (w 0x31c088478f8f1e 0x23841db829e9147 0xede232890e853f 0x45a466c92d06d5) (w 0x19b4360806f018e 0x65c10849038ca2 0x24b41b584e71186 0x14842ae855b085e)))))) (q (q (q (q (q (w 0x24cc09c813d0b22 0x119425884b50722 0x156c00189028ab7 0xedc25a81630b02) (w 0x157623284b107f6 0xe442ae81810801 0x119425a84b10716 0x6042ad84008abb)) (q (w 0x12c425a838b0722 0x3cc498455b88ca 0x15fc335864f0e12 0x243e2bf86d49207) (w 0x58c1db81811205 0x156c2ae8465096a 0x45446c8378876f 0x3b407885b68ab7))) (q (q (w 0xf8c08a87db070a 0x110c037855b07b6 0x19ac0b286e70e22 0x160435f83b7088e) (w 0x257c36a43db8c9e 0x27a1f1c2cb05ce 0x240158443813a 0x7fc111822b01d2)) (q (w 0x16442be852912ce 0xf6c0c087d507c6 0x19ac09b838b0722 0x8ae2bf84650b02) (w 0xf6e3dd89070d89 0xf8e0b381650c95 0x164202cc0590571 0xc922adc52105ca)))) (q (q (q (w 0x9ee13d85210602 0xac18180090885 0x14a4045828301d2 0x9ec20089470df6) (w 0xb9c10781390afa 0x16041c58391026e 0xedc21c843d1266 0x125c23285a1096e)) (q (w 0x5243ea80928057 0x3a42be82e712ce 0xac1008015001a 0x10f423285810716) (w 0x168424b83b70872 0xc360402b8306 0xc30f40938d7e 0xc34440e98afe))) (q (q (w 0x88c18081378d16 0x4e617387890646 0x9dc063864d0d51 0xc345871b0cda) (w 0x4e42c080930a1a 0x83c0c1857f0afa 0x1932100c5a10056 0x9dc0a186a70176)) (q (w 0x8ac344870d08aa 0x24c2be81390402 0x83c0c1857f0a1a 0x11942c0802b05ce) (w 0x15fc344402b8b42 0x1b43c887148273 0x193c353870d0342 0x1c4c2bf876b0cd6))))) (w 0x80624c86ec80db 0x1b62be813900d9 0x1b603681391025 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(3,1805979735667294212),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(21,139103322202305),(24,8412706195644597207193),(26,8117540287062857785477),(28,7231862348606625349765),(37,972865490711117959),(40,13825794191),(41,126457663250575),(42,1040433780048076967),(44,109414158876807),(46,55531042136100),(47,391835709717291015),(50,972894630453649558),(51,238713322386694149),(54,1139534413736116308),(58,51132458647620),(72,66498963782546636447826053),(73,117661972725812),(75,14610172612438741082118),(85,876631),(89,1080991469421314214),(90,972865490711109768),(91,119859250946199),(102,3099161102320341663748),(103,25389877416324768745963524),(116,1139490979067232343),(119,123615875086324775648419849),(122,33853686508386851798302724),(132,1139537711398584407),(134,19647000139804861551255560),(135,508942496182009897),(155,14363033763),(156,16979877972),(157,122608030015634),(165,36875705900513246224834593),(170,62128917241921),(171,427876601364160520),(186,436895898468458528),(187,14905446628855973748768),(198,15089819494550180372486),(199,8412530502476195242009),(200,42540427909024748703827352296633925776),(201,544758907138594382882588139556),(206,454899299512557576),(209,106115020128404),(211,55528894136325),(212,10773132750418941878276),(213,1139537711398125655),(214,1085495069048692902),(220,12148121733),(221,1026915284316102788),(222,8117540287059636330629),(226,62128917299292),(227,1324083581899038726),(228,1026908683487707200),(233,1044962121572753543),(235,127558852591751),(236,6107619350),(243,9445746397715535364256),(251,77380586962747861326274601),(252,33853944758301934177763377),(254,6375989316),(256,76473450434699700171563168),(257,12886466733),(258,980482667179540401472563265577),(261,508950742452011053),(263,139104060448961),(264,102266259734690),(281,220702222412103702),(282,8265123247951971926166),(286,110621214004751794283593791),(287,76473450434699700238286993),(288,860289795288826018),(290,72241877799447149084442760),(291,1433750),(292,596758434119235748101247860910),(295,1080990919531421865),(301,67627549253702),(306,1135030815786934417),(313,277330607474187983474303238160),(315,9445872482559229968544),(322,1819512527936544812),(323,72845455256526777146785932),(328,508967237945180222),(329,675600424157888575),(330,139100368961689),(333,6308765755),(335,463918595811434566),(341,846776242526715989),(352,553978492321488944),(355,9298023808193998979227),(361,3910984495093021786156),(362,869298644079460514),(364,981897982156013608),(365,139100905914530),(368,32039855016569794759639046),(372,1135000025098764425),(375,1135012671898681519),(377,1783483730917580844),(379,191321466445903),(384,106115691282594),(388,123709890871443),(389,56631157776446),(395,13745371881480),(397,382835107062530056),(398,32989308690452),(400,1153060605781328048),(404,11274715176),(405,80273342496835),(406,77380587498685011130130452),(407,6308945987),(408,1787980734951604228),(409,32040297616812779986280454),(410,887298196832829572),(411,896305396087570564),(420,11953940565911115702276),(422,125358554316997),(423,116561924366473),(424,125358017388676),(430,10134151233),(432,34156065568772144451010596),(433,12027736550504854511622),(436,117661570228358),(437,126457663250566),(439,255044061170305523542269575212),(446,391858250309730311),(447,454917444139106381),(448,32040076413534073967444034),(449,1157564208629153856),(450,15053020595190753755202),(452,923326993851793540),(454,12818587739),(455,932334193106534532),(457,119989023840511190087385094),(458,986377388634980484),(459,6308732987),(460,1139543212245614785),(471,15302434957),(475,9445872500154973249752),(476,2251609936497483573855380341899308),(479,7584014415),(480,7382507579),(481,10067124315),(482,62126970576913),(484,9445746396616225054880),(487,139100905013300),(493,8412526004923814805524),(497,105562780213273),(498,1482836),(502,62128917299217),(508,8892253978219376681096),(511,88255311515560969450618884),(513,9335065932723052249140),(517,508962289739964421),(518,7382745135),(529,1035907085978312785),(530,12684107808),(531,62128917299225),(532,252559716803036370987714134020),(536,1013431976379072665),(549,53332421533776),(551,14757823148216879308818),(552,1040422779696635926),(553,123160269398222),(555,122060556427451),(560,262471399174598938578800705602),(563,62129655259183),(566,77380144857966263972266129),(573,1153060609002676412),(575,127004733792278),(576,53332421550112),(579,53331683303456),(581,8412201745201760739369),(582,292763115857379348),(584,302091223272141173928258707500),(598,67627347927078),(604,77379554490087314904318097),(607,5704802357),(610,3726688205987186515988),(618,4501505510174121058354),(625,262463238002884740209226858500),(636,62129319952422),(637,8855509140198292521126),(639,1044962114592628775),(641,7181492294),(643,876630),(644,56631426015279),(645,88859811116179601865359365),(649,106114416132246),(650,1639371844329504812),(651,1639370194458083372),(652,4169396558455630217264),(663,279808000370424893023302664236),(668,33551491928950896100589612),(670,3394583752918373408805),(672,3136216737647807332357),(674,131957436039342),(675,6912925721),(678,508942496182009901),(680,3910998007541573992492),(685,9445872508950931841197),(688,382843355748802585),(689,2150190453584401461496005454520324),(690,17614238568165740802326436309092384812),(691,1556643),(693,9482765963555997745204),(694,9335137996365679403184),(724,1751936540138848260),(725,42540427909027167736265381600356597801),(726,1769950938648330244),(727,1787965337157812228),(728,17614096554156082120614521895129235460),(729,1373656164356964396),(730,1823994134176776196),(731,1842008532686258180),(732,59380406575172),(733,463924642387099655),(734,9335137992515240870041),(736,56631425687559),(737,3350811),(739,1319612968828518444),(741,15503532095),(742,1139543209829277849),(743,3252519),(744,16107004001),(745,3350823),(746,15089819494548301324294),(747,14352044320389790793794),(748,1783483730447679532),(749,14499618272979467206722),(750,1819512527466643500),(751,1842030525603495980),(752,4169419077551399444488),(754,3350833),(755,7969952790685863182469),(756,82470956228702),(758,1139543212715376833),(760,3350845),(761,80273342496875),(763,3318085),(766,3252551),(768,14942340130748496445506),(769,77380144799410672119685280),(770,14610298737421724516418),(771,12953419926),(772,277329097792774594871943348260),(773,876638),(774,2271892347914856037619194541916176),(775,3318097),(776,3318109),(777,756685010740740136),(778,139100301328436),(780,262472305868968153700064837652),(781,1026900988382969956),(782,106115557081250),(783,954843394345042004),(784,864771401797632064),(785,138548264091780),(786,1643872141999194156),(787,1080944183911415920),(789,2990429),(792,963850593599782998),(794,139103254085716),(795,1035908187637710950),(797,56631627014151),(798,684627416702812184),(799,1008886589873487968),(800,810728206269186100),(802,1153027619291414688),(812,454899300049461268),(813,1080943082923106385),(819,548888),(820,864775251229179968),(827,26391030702085),(830,17614319690372888063741565640496234533),(833,7181475876),(834,454900949786730532),(835,5839003673),(839,1153060607592603709),(841,454900949786730537),(842,2150098844208105591415719610859524),(843,4362469401),(845,127004935659667),(850,2150098844208105591415721020260358),(857,9445602263832338890897),(862,887298197302730884),(869,1139543209829220512),(873,9335137974920974377105),(880,12885426228),(884,70126220694607953212260484),(886,76473450434700800018735264),(888,1080990366486618164),(889,35737282355232),(890,508942496181780497),(892,62129655119889),(894,130857454854313),(895,454896551270432809),(897,1153054008711332000),(899,14905446628856040955950),(905,1139534413736198289),(912,770107),(918,981897982156111924),(922,454917444138868777),(923,508966136890007593),(927,131403384930454),(931,490917101146767368),(933,6912925761),(935,56631157776466),(936,6308913214),(937,382838957635182617),(938,67077793439806),(939,8117549265121833009292),(940,51682885394454),(941,1067469667436363860),(942,67077793103919),(943,62129319952471),(944,544758907138869153593524551812),(945,815239503753166984),(946,463926292661289037),(947,1080990919531282601),(948,9445872508951536042172),(949,16979230772),(950,262470492037476332793191841836),(951,8264952076524132671509),(952,123314603042283878139674690),(953,62129319952446),(954,9445872508950931939516),(955,62129319952449),(956,88520954478656),(957,1153060607593250925),(958,6308978750),(959,6308741171),(960,46733808001044),(961,62128715710511),(962,1335446),(963,1035947774888738918),(964,1153060605781213337),(965,972865490711019653),(966,1044962118283829335),(967,414377898989232148),(968,132506252222626),(969,4362469408),(970,6510092336),(971,7382745153),(972,32039670540121858879045636),(973,2150190453584585897409895756611588),(974,35737349513248),(975,454917442998018089),(976,486444291267928132),(977,32947139713126520442175554),(978,90713266470932),(979,486444289657053225),(980,3910998007541573992485),(981,1026926273861558336),(982,43985163067417),(983,53331616120840),(984,55531511914578),(985,414377898519330836),(986,55531042029576),(987,6510313497),(988,38487470710809),(989,1026919676791791668),(990,36876370028337545041420332),(991,279806488954909476201370861634),(992,12818792558),(993,141303419248704),(994,15089733919008555704326),(995,67627213692996),(996,55531042111558),(997,4169419059958408093734),(998,382843355278901268),(999,382835108740366361),(1000,6510215193),(1001,436895898602676292),(1002,9335137992517187502225),(1003,9334863232799689334808),(1004,139103254085719),(1006,1153060608667254845),(1007,7674638263316085088398),(1008,4362567712),(1009,454892702174330905),(1010,1040437078246555688),(1011,594278926303732231058777817224),(1012,56631627382820),(1013,463926292661051433),(1014,62126970707985),(1015,1008890439170834528),(1016,68010194893611054185111712),(1017,7584145495),(1018,7932892673200186556551),(1019,26391030841369),(1020,8449500604049652498496),(1021,62128917086216),(1022,62127104794641),(1023,67077793439838),(1024,1013428677844263110),(1025,1013430327178879174),(1026,118761685827731),(1027,8412580035474758303764),(1028,262460819671553603842240454660),(1029,8187682863),(1030,463922444504711231),(1031,569517707998561897618575900820),(1032,16106971203),(1033,1139534413736255650),(1034,62129655570480),(1035,67627347927110),(1036,14429741209),(1037,77380144799408473029337248),(1038,9445746396066469306528),(1039,130857387212871),(1040,463918594938707993),(1041,16913186911),(1042,1359895),(1043,53330877685777),(1044,972865490711134341),(1045,279806489176112752157872160774),(1046,140750441799840),(1047,106114416165026),(1048,15503704239),(1049,9335065932723052347456),(1050,6936790978778857381956),(1051,103366240837765),(1052,122105677222655503794348064),(1053,1080990368634101844),(1054,26391030841351),(1055,62126970511368),(1056,77380587521266241387331744),(1057,122060220833945),(1058,7584096273),(1059,15503376519),(1060,279807395833728110513388732462),(1061,68010268698602297355346065),(1062,11141300287),(1063,17593863929873),(1064,1359935),(1065,56631627399206),(1066,1482915),(1067,1135039057156775977),(1068,55530035027973),(1069,118210788769887),(1070,8855464055267173736489),(1071,35735805788177),(1072,127006881923183),(1073,138553766617157),(1074,382843355748802580),(1075,6510305342),(1076,123314603042287727034376258),(1077,6308634671),(1078,91882494784757880850841616),(1079,508942496047636512),(1080,508967235126427693),(1081,1013416030373085208),(1082,55531042119757),(1083,32039965719555534293139522),(1084,46731391868947),(1085,15503532182),(1086,53332421550148),(1087,238718270792957957),(1088,62129320009766),(1089,26391030824985),(1090,304565289076457720656460890156),(1091,981897982156210240),(1092,35738154827823),(1093,279803466603430918285077004336),(1094,65287897906426778783719557),(1095,454910296977645593),(1096,2292162378722577750531410277908526),(1097,794683),(1098,17593863831559),(1099,14647097636780345917465),(1100,59380540940356),(1101,33853944744784538091667500),(1102,1026940575633997924),(1103,277330607695589446404865884176),(1104,486444287844851717),(1105,382835107532316694),(1106,548905),(1107,508967237945114662),(1108,1783520567308533806),(1109,138552894742660),(1110,3800484178484821090336),(1111,77380587377115861690359832),(1112,59380540940324),(1113,90716957876292),(1114,33853944758301934177763372),(1115,55531578957860),(1116,123314344747336099095494722),(1117,62129319977047),(1118,1013431976379195590),(1119,7382483003),(1120,130857454854319),(1121,132506722295983),(1122,981902380337037398),(1123,14362779734),(1124,2150168177918171692144604718940204),(1125,50583642480708),(1126,8486502191785355886791),(1127,67103352950408152362049574),(1128,15034212557),(1129,22542136057876),(1130,14610298741271156064322),(1131,122060220317767),(1133,1040450275608019079),(1134,8117490733720645304465),(1135,15053002578593220976646),(1136,56631426162767),(1137,32439150084116),(1138,14966907031),(1139,53332622385169),(1140,139098422149144),(1141,972895728153313390),(1142,8486515702584237539465),(1143,122060287959193),(1144,62128917299232),(1145,118761685827737),(1146,1035946675980648582),(1147,62129319977025),(1148,7674638263316085088392),(1149,720660063086321797),(1150,62128715882575),(1151,2150168177918503742550628370685956),(1152,8117526762517664243845),(1154,118761685827719),(1156,52232909922324),(1157,463926291520200745),(1158,972895727280791687),(1159,139101106503744),(1160,8302034753247350751377),(1162,126457663250599),(1163,4362469393),(1165,14429962393),(1166,62127776047141),(1167,125358352932996),(1169,66498889919009148279898245),(1170,118761685901462),(1172,292768063391268881),(1175,1013428673683030152),(1177,1139534415481462938),(1179,62129789476881),(1180,508967236401635369),(1181,8301994206003068993669),(1182,1013428673683046548),(1183,981901280825409620),(1184,131957436039345),(1185,2150145887743171632728848044654617),(1186,9335137994716412084412),(1188,131956831281231),(1189,981897982155882520),(1190,6510329873),(1191,5839142937),(1195,5839003670),(1197,55531914567716),(1198,689133216293068936),(1199,4362567705),(1200,869299194305052817),(1201,7969961801733610061959),(1203,633901773527669423098173849748),(1204,53332488675408),(1205,990910679572709517),(1206,8117540287062320873620),(1207,454892702778163205),(1208,463893304023654407),(1212,1044928033289609351),(1213,62129185644621),(1216,7969961813278951940243),(1217,454892702644117521),(1218,13429734144349726933060),(1219,55531042127892),(1220,62127776063527),(1222,7382720599),(1223,7382687769),(1225,53332622811168),(1226,6510092348),(1227,127008022798489),(1228,130857387729065),(1229,8412679160296561352741),(1230,138548129570897),(1231,32038674249289998237229062),(1232,62129789739056),(1233,1008926177124515936),(1235,9445602264933595480209),(1236,122060287959187),(1237,454892702778335252),(1238,1044931881915957381),(1240,67077793480783),(1243,1153060608667295932),(1244,454910295635566617),(1245,130857387475113),(1246,67077122302031),(1247,6912958551),(1249,454892702644117512),(1254,14429765785),(1255,62128782958640),(1256,1008926177124515935),(1258,680090276534099976),(1259,6510313552),(1260,43985028849689),(1262,12684107801),(1265,963883583310864535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44a111c33f1131 0x65c0ca81eb00b6 0x640b28110832b 0x31c07581950512) (w 0x4442a867f0f0a 0x1b44098015001a 0x1604360401990e6 0x19b44698003018e)) (q (w 0x1b400180190d52 0x1c4c0b28650832b 0xc345866d032a 0x14ac27d419580da) (w 0x202c0f1419786a6 0x19c419686628457 0x14342dc427b8cc2 0x158416585910836))) (q (q (w 0x1a7c356833f0507 0x195442e86f88647 0x1bb425b85ab07e6 0x1cca200c5a10932) (w 0x94c4a084e5102a 0xc0425b83250856 0xeac42085ab09fa 0x100444e847b0a4e)) (q (w 0xb9c0c1802b0d22 0x9ec191820f0a1a 0x640ca84750b02 0xf6a192c5a100da) (w 0x9ec1918325065a 0x11d42c0806d0b42 0x66107850d0032 0x8044a580c70e59)))) (q (q (q (w 0x2ec0a489670762 0xb9c10781830032 0xac2d084750b02 0x662be819500da) (w 0x24fa015c2ff0eb9 0x642036c8c50006 0x16f413b8713105a 0x64600c81890b42)) (q (w 0x640c88819026d 0x12e209bc4750afe 0x125c1db41918932 0x1214299859a832b) (w 0x41c08283348403 0xf4010879884ef 0x44408b841d0832 0xfc02084de807b))) (q (q (w 0x10ba13dc63b022a 0xc36b42ff866e 0x145a192c90f0647 0xada196c5df0c5e) (w 0xfac329433583aa 0xe1c1d482488757 0x25e404086e88493 0x7c634d81d103e2)) (q (w 0x1afc3dd89d90d3d 0x1cd42ba8986870f 0xec62bf80928753 0x83410383050acd) (w 0x1d61d18074840f 0x836470835706e9 0x10621c9c0c10725 0xdaa1dbc0c1080e))))) (q (q (q (q (w 0x3a434e436b878e 0x3400a88190d16 0x100632f83c78022 0x23c40b488190cbd) (w 0x122434e80e90c62 0x10ae00680150022 0xea2138c5b304e1 0x11bc20f4443818e)) (q (w 0x125c23184b48973 0x137e1358696896b 0x13ee22c877b0991 0x100408580190d39) (w 0x1006103842b0d1a 0x59c4a5843d11e5 0xe241c78337072a 0x5bc4d1442b8802))) (q (q (w 0xe241c783950856 0x14ac4dd442b8802 0xcdc3b9859b0c6e 0xc4c13586130802) (w 0x149e2c086228a2f 0x187c08880c70c82 0x3ac24489a30872 0xe5423e843705fe)) (q (w 0x10041c4838f066e 0xbec28b45298856 0x268a28bc42b0a52 0x252c215843d11e2) (w 0xe541c783890a2e 0xcdc479442b8802 0xe2428b894b0a53 0x10ac2008395071e)))) (q (q (q (w 0x27422aec47d0857 0xe3c1ca82ff087a 0x252c2ae842b0712 0xe541c783890a2e) (w 0x10f424d442b8802 0x145e2008395071e 0x40c20083370869 0xcdc08184370a2e)) (q (w 0x3142da45178802 0x161432040bf817e 0x3162c1861f018e 0x314089814f11a5) (w 0x18f4278861300e6 0x92c2a240c58a2e 0x13f2125c4e909ca 0xcdc1c7824b018a))) (q (q (w 0x21440e885490802 0x11f422282fe818b 0x18dc28b84010ffe 0x261a062c49d018a) (w 0x187c06380c50ae2 0x188c2be857f0c36 0x149c32085170c7a 0x268c00c8622818b)) (q (w 0xe3c2158887018a 0x145c2008389072a 0x316039831a8033 0x188a17fc21b0ac9) (w 0xe3c2158887026e 0x10ae2008389072a 0x10dc07581691145 0x268c2938641066e)))))) (q (q (q (q (q (w 0xe541c4838f0856 0xbfc15344458802 0x163420c85350f9e 0x16643a8859b0efe) (w 0x17cc063844508fa 0x80429386410656 0xe3c21589a310ce 0x6420083950712)) (q (w 0xcdc08182348033 0x252c2008395071e 0xe3c1ca842b0032 0x188a00cc4010712) (w 0x6430f82358afe 0xbfe24484268033 0x188a19bc43f0971 0xe2400c88c501d2))) (q (q (w 0x662008395071e 0x109e07d80ff0c61 0x10ae03e80770c61 0xb4a222c0bd0b59) (w 0x142445642bd857a 0x5ac18a44b9897a 0x17420b450984d2 0xd601b803480bb)) (q (w 0xde05383cb013d 0x225213cc2790c39 0x4521e5c5af00c2 0x3a28bc0610086) (w 0x2002234c47708d2 0x118c007452786ca 0x180a01ac03508d6 0xb1c0a4446388d6)))) (q (q (q (w 0xe741a442c78282 0x15161ec87be8693 0xcda2aec4970865 0x854156433781be) (w 0x5ac4944565842e 0xe2c23980908acf 0x946128809c8123 0x1f243fd806306c5)) (q (w 0x180c39645ab87ce 0x16b60ca881b0806 0x1b3a2d9c1810975 0x1b3a2dcc4210762) (w 0x15f436745bd826e 0x205410a88b08c27 0xd9c48246378a22 0x19361f385528c77))) (q (q (w 0x1aca131c2630ab1 0x23c213cc64504f2 0xf4c12846458912 0x1a403085ae84a3) (w 0x10f421f809287a7 0x1a362c183508d13 0x13b60f181bf09d9 0x107a148c52d0521)) (q (w 0x14ec312468d8d1a 0x212229dc89b0a2a 0x87429d82010a6a 0x1e5a29dc4c9099a) (w 0x1f743f046258912 0x1a6e43a89d68d23 0x1f1c2cc46ed88ba 0x1c4e14789a68df7))))) (q (q (q (q (w 0x1f4a1b7c29b06dd 0xbe42ef47358676 0x16542f6858d0d72 0xdd422c83bd0b36) (w 0x12141eb862f094e 0x1b2435d889b0a2a 0x874376850d0a92 0x18be43e895b0992)) (q (w 0x127c11ec23d0b31 0x32c002836306ea 0x176c2df85fd0c66 0xdd2002c5d70c0a) (w 0x12141eb8595077a 0x741b183768197 0x181400285fd0002 0x1cd43d889870196))) (q (q (w 0x18bc2b78575097a 0x1b2435d87bb10fa 0x1b142a483b10842 0x16fe085876b000b) (w 0x1cb40b1851f0d21 0x100c0ca85ad0d72 0x1b0c2b58689026e 0x16b62a483b10b7e)) (q (w 0x11602284a50229 0xdd41bd804106c5 0x12141eb84a6894b 0x74e27881d28b7f) (w 0xada2ebc76b0d9d 0x168c236462f820a 0x38c0de446d851e 0x1a462bf86ce837b)))) (q (q (q (w 0x29a376c04f1209 0x133a39ac185051e 0x1264396475d8436 0x85c189472d892e) (w 0x121e1eb84868ed7 0x5f400580db0121 0x111606184448123 0x187a14fc3b5053d)) (q (w 0x9023c2c0ff01f6 0x9060f582c50442 0x74427588e50571 0xd4c276479789e6) (w 0x1cc4ec83770a9e 0x3b407884e289db 0x3b407885ae89c7 0x1c5c00187248f7f))) (q (q (w 0x1c142bf86e68f8f 0x75439f88c08fa7 0x1cfe34386e483ab 0x75a313c0190c4d) (w 0x100434c41d786ce 0x1a660b381168803 0x3fc42347db80e6 0x200607286268fbb)) (q (w 0x2002409c107108d 0xc336480181ae 0xcfc3d048198cd6 0x2fc2038986905b) (w 0x1a42e285c90b52 0x136436340bf80c2 0xc4a276c52b09da 0x1b240b3889705e6))))))) (q (q (q (q (q (q (w 0x184c36242f38d76 0x172603987b50b8b 0x15542ac836d09d9 0x13b410e82f289db) (w 0x9ac3fb88830b92 0x212437d42f38cc6 0x162c2be87bb0d8a 0x166c2cc85350a66)) (q (w 0x1aec23e829b05f6 0xdd2276c6910d7e 0x198c21883530a8a 0x127435d86c90d2e) (w 0x20222aac6cf09da 0x8c2aa826b04ba 0x256c3d889870a22 0x15c42c6858b0992))) (q (q (w 0x1afc19f86c90ade 0x74440f45558d22 0x9ac2a7869f0f92 0x1a2447745c98a56) (w 0x1bc42e486970cc6 0x13b42a485550b2e 0x1b3c1d886910d7e 0xdb4445455585f6)) (q (w 0x109e081842686db 0xcb22e4c4750fa9 0x3fc4b1432d8a02 0x9261d682488fab) (w 0xcc202ec33f00b9 0xe7c2304331865e 0xeb6492880e873f 0xd82141c0c70505)))) (q (q (q (w 0x90c04e43618d06 0x189a050c0a70142 0xf7c0ba4243801e 0xf4c24a809682eb) (w 0x8cc0ad815900c2 0xbec37a811510f2 0x52204bc1670f26 0x1b520acc47505d6)) (q (w 0xfdc3c3415b8646 0xbae2bf870e8467 0x3ac2ae43238006 0x19ca04bc6f7012e) (w 0x168436e809711de 0x125c499881d0262 0x1c7423a823f0e82 0x8ca04bc1810006))) (q (q (w 0x148c1d9423387e6 0x1ec420b87330672 0x1d442c589490702 0x1cf437b85990b36) (w 0x1b741d9c2fb0736 0x12643c3808d0b42 0x8cc25984bb08fa 0x11d424e823f012e)) (q (w 0x25e001871d0302 0x154a11fc08d0765 0x97413383c1065a 0xf644e78949067e) (w 0x564363432d83fa 0xf20acc0bb018e 0xcb4484838102ce 0x1cf437b8741047e))))) (q (q (q (q (w 0x5641cd8475093a 0x10f43398181011a 0xf6001871d012e 0xf42ce89dd08f5) (w 0x1c7404b843d0ce6 0x4dc36e403d8006 0x176201ec03d02b3 0x31c166811707a6)) (q (w 0x8fc2c086c6847f 0x257c43c825d04ce 0x1cf437b81670d2e 0x168436e823f8e82) (w 0x1e1c24c85c9096e 0x60423a8233007a 0x1c7404b843d0ce6 0x8fc0ac403d8006))) (q (q (w 0x19cc01e84970b92 0xc38e8097087a 0xfcc24c84b2807b 0xf601e82ea812f) (w 0x1a5a119c3230e39 0x1d0436e867304de 0x11ec0c1817d047f 0xbae01e86571082)) (q (w 0xb9c36e816b0fc1 0xf432b82eb0596 0x5f41f8823e82d7 0x12641e484b10306) (w 0x11d40ca816b0f0e 0x5ae119803d0cae 0x16743a0826f122d 0x195c0b585a10dba)))) (q (q (q (w 0x31c42f416b807a 0x19cc2c086c7047f 0x8cc21c870f087a 0x56401e865702d6) (w 0x5662bf86a6807b 0x5ae1bc834906ed 0x9be21f843d0f8d 0x1d7a175c8cd085d)) (q (w 0xc8e3a187251046 0xada196c86306f5 0x384497404d809a 0x34c311426f84de) (w 0x1dc31140d381c2 0x3f4311407780fa 0x5e432e40e18202 0x120c406830a8693))) (q (q (w 0x5e40a1430b86b6 0x12ac22c899d01ba 0x84416482c50952 0x40c15a82470406) (w 0x1c5c00187250d3a 0x1224372816f0b0e 0xba409e80b88407 0x80a09ec2af0256)) (q (w 0x9bc398824785be 0x1c9409e80e10236 0xabc2c387170006 0x4bc4c082e88237) (w 0x1c5c00187250236 0x1614196411b8b0e 0x1c5c02d8083133a 0x91c157413d8b0e)))))) (q (q (q (q (q (w 0x1c9408d843d0e62 0x46e2c387170006 0x492101c17b0405 0x1c940708203027a) (w 0x6d42c387170006 0x10f449e413d8236 0x6d4070813d0e62 0x1c5c00187250236)) (q (w 0x101c170411b8b0e 0x37408d413d880a 0x107409e84188237 0x4040268762827b) (w 0x161c38b80030e4a 0x15bc2c6853a809b 0x10dc23e85990b36 0x1ed41bd835307be))) (q (q (w 0x1cc439d886310fa 0xbc421e805b0b0a 0x40c15a8129024a 0x1c143a4804d01a6) (w 0x161c38b80030e4a 0x1e4c1348348809b 0x1b9402686b702c6 0x136026817b0236)) (q (w 0x10744c383a70f31 0x231c36040d3867e 0x175446f411b8886 0x44407781168407) (w 0x91e06f812e81df 0x261c06985710195 0x61409280bb07b6 0x198c02d80630206)))) (q (q (q (w 0xcfc4ec840b0ff6 0x1b0c1f386910d7e 0xec426086c9026e 0xaf4160426f8d9e) (w 0x12f4298852f0af6 0x16dc2fe80ad0b56 0x34c1c286050f32 0xcfc3e4887d077a)) (q (w 0x143c28886910d7e 0x102c39b893900c6 0x1aec36483e70bc2 0x9ac36783b10842) (w 0x49c05d80d2815b 0xaf602d806b00c6 0x1b3c1d884ed0861 0x49c05d83da8583))) (q (q (w 0x1ed41ec805b057a 0x61c160835306ea 0xbcc19f86890206 0x1b3c1d884c10d92) (w 0x9bc35c80ad0d86 0xcfc3f640ad8bae 0x2b432486910d7e 0x9be1aa87ae815b)) (q (w 0x250a15ec34b083d 0x2b436642c18de6 0x42c08486ce858b 0xa1e045828685d3) (w 0x1ae2179c3c10ed9 0x1b0c36781370aaa 0x93c159432d85fe 0x1b340e8832d0d8a))))) (q (q (q (q (w 0xd2627986fc865b 0x26b4320810710f5 0x13cc0e8828b0c5e 0x1324201877a8697) (w 0xb2c361856b0ade 0x257c31285970f76 0x14fc26082fb0d9e 0x1a4435f83490a56)) (q (w 0x17141a586b90a92 0xcb617486c1065a 0x26141b180450f61 0x1804302862d0bfa) (w 0x11643a83b510fa 0xe042c584490f79 0x20b4465889a8693 0x4dc35c819d0692))) (q (q (w 0xed443a80450d86 0x1eec1c380730f72 0x171426080ad0d9e 0x1a4435f832d0d3e) (w 0x134c35d86c905d2 0xd9424c8430808b 0x1b142d682c4815b 0x198c1d880ad0afa)) (q (w 0xba636186cf008a 0x1636280050589 0x11400284c10c29 0x1a4436782e90d7e) (w 0x1b3c4cb83b0800b 0x1434f80450cc6 0x40c21e8432800b 0x14343dd8898808b)))) (q (q (q (w 0x11d44a285910d8a 0x1b3c24e85490ad6 0x114331895f0596 0x14e2022c0050d8e) (w 0x1c842cd82170b16 0x59c3c9895f0b32 0xb1617d86bb0cc6 0x126436786130b59)) (q (w 0x11f4396839b058a 0x11600286c7008a 0x45c08a80f10ba9 0x21e41c2860507a6) (w 0x265410b836e858b 0x120435d82fb0f2a 0x14363816f02ea 0x1b0c24480450d86))) (q (q (w 0x1162078093008a 0x12040ba84870589 0x97445f82d2858b 0x59c34b87e104ce) (w 0xbec36686c90cc6 0xba600280450de2 0xd4c23e84310d85 0x1b1c148877311ee)) (q (w 0x24c17482fb000a 0x11620780450d9a 0x175a049c0db1119 0x12244a64045808a) (w 0x40c2f486cc85d3 0x1ae4363867f0da6 0xb12002c005008a 0x1433182c582d2)))))))) (q (q (q (q (q (q (q (w 0xba432486cf0912 0x1a4435f86bb0d92 0x1b0a002c5b90d82 0x1402286b90b7a) (w 0x8401381e4800b 0x9e46b87c88043 0x2442022c06f062d 0x864138431788de)) (q (w 0x106a10cc5530aae 0xf4402942718f32 0x12ac10b83b880a7 0x21ac43387211326) (w 0x5bc18987e10c4a 0xb54002432d85f6 0x46e08d870885ab 0x12d21a4c16911a5))) (q (q (w 0xc386434b8872 0x41415c43558afe 0x74e27881d30dd2 0x1ffa1b7c8db0c4d) (w 0x11ac15e425b84b6 0xb7e16f8004870f 0xec607380d90c4d 0xece2bf80030e29)) (q (w 0xed608381050c4d 0x1c3a1dcc0c70f65 0x7c21dec71d0006 0x161c00241f189e6) (w 0xf462c387c68793 0x1c62026c04d0cf5 0x17ac16843db8fb2 0xd561aa871a87e3)))) (q (q (q (w 0x1d4a201c0c30b61 0x1c1c0bb440b859a 0xd4c42d41778de6 0x10c61fb84ba885f) (w 0x10ce36d84430da9 0x64a230c57f0e29 0xc0c41841938342 0xdbe1da836e8607)) (q (w 0x1223dc4430e75 0x63c00244b18b02 0x12ce2bf8724831f 0x12c07d807d0031) (w 0x98a025c129025e 0x59c337407d8a22 0x110e221870a896b 0x10a2219c4330cc9))) (q (q (w 0xd9427544b78a2e 0x11d42d944bb8a7e 0x3c23482bc8983 0x84412284e6857b) (w 0x20d4002405580aa 0x37606e8004848b 0x90a234c33f0d4d 0x46c38d42438026)) (q (w 0x90e00b82428237 0x90a218c1810861 0x604218881d0322 0x1e9c1ce85588323) (w 0x13b60b386a089d7 0xb42218c4730861 0x30c08944738bde 0x13143e7451780d2))))) (q (q (q (q (w 0x131606385770aea 0x21da209c41302b1 0x1ac435184a70896 0x112c20884a68897) (w 0x104c264850f0a96 0x16043558005054e 0xafc35b857b026e 0x14cc2c683970b32)) (q (w 0x152c253845b1092 0x1a8c2ca85350a66 0x162c2c9853a857f 0x94c18f44138b1a) (w 0x104c2cd855705e2 0x1ac435182a5098e 0xafc17385730a1e 0x104e25581630d6e))) (q (q (w 0x112e29a886b0aad 0xc1c35884130aa2 0x104e15f858d0a22 0xf742a5840d1091) (w 0xafc2c5858d0826 0x83c35542bf8d46 0x56428686b7057e 0x13c1b541598d6e)) (q (w 0x14c04587df013e 0x176c319823c80a7 0xcb215fc3d7093e 0x11c4301432d8912) (w 0x155a16cc81b05b2 0x156a1b5c5351016 0x87440a43dd8b3e 0x6be0d780048827)))) (q (q (q (w 0x120dcc1b90009 0xabc00242dd85ba 0x3960728004855f 0x162206bc0d70009) (w 0x1614002449f853a 0x6d60da8004898f 0x12291c8370009 0xa7417743e587ca)) (q (w 0xc6018800485df 0x1dba0d1c1a30009 0xa54002452f853a 0x6ae14e81aa852b) (w 0x422298c29d0fad 0xa741634109853a 0xb1e4008004853b 0x12026c04d0009))) (q (q (w 0xaac00243d187a2 0xd1c3c0896e800b 0xd1e13681e48557 0x1d441b0837f0cf9) (w 0x14d429985990ade 0x1504156437f8b36 0x65c268453b8192 0x14342ab8379037e)) (q (w 0xfac0f183390332 0x1c441f83470df2 0x65e0ed854904da 0x21fa1a3c1370f8d) (w 0x2341f1453f8186 0x15562bf86e48a83 0x1e5a2adc57d0dc9 0x1e4128809d049a)))))) (q (q (q (q (q (w 0x150414683f90146 0xf8e1fa816307c6 0x18a43d58985100d 0x1b4408882ab0f7e) (w 0x126424b88870736 0x1b6c2aa86d5018e 0x221c1f185490ab6 0xf8e3708499092e)) (q (w 0x266436d87ab1121 0x14ac29a85330da2 0x16642cd856f0b16 0xf8c37187210b96) (w 0xf8e23e85550daa 0x78c129856d0dc9 0x10a21fac4e9037e 0x1344062819901e2))) (q (q (w 0xce41a084c70a36 0xd4c3da83770db6 0x75c31080a907ea 0x221c03984d30da2) (w 0x155436a8499092e 0x10a2054c3e30d42 0x3140cc80f101da 0xce4263851b09a2)) (q (w 0x6c3da83770db6 0x1b441fa80a906a6 0x125c443807309a6 0x1b5424c83e30d42) (w 0xf3c2c840a98aaa 0x1b943e188330a3e 0x42c05484ef0866 0x126424b88870d42)))) (q (q (q (w 0x2212054c55507c6 0x16640cd85350a66 0x3c40a7882b0b36 0x131c06380c5022e) (w 0x1c84269807309fa 0x53c3be82e0879f 0x31408b80f101da 0x1b6c1ec84c7018e)) (q (w 0x1b7c3da83770f5a 0xd4c12543f580e6 0x2a437183cf07ea 0x221c1cd83e30d42) (w 0x1b4423e84970932 0x2a62aa86d50dbe 0x10da125c4fd0495 0x92c26380c501d6))) (q (q (w 0x1a842aa86d50152 0x45c0a883f48497 0x1b6c26380c7018a 0x1cc12583530f6a) (w 0x1b8c2aa86d50d42 0x75402d89d48497 0x7fc10481b700aa 0x131c127876703a6)) (q (w 0x117a02ac1d109e2 0x3ac18d83d30c2e 0x152c3e041d38da2 0x25ec0e980270572) (w 0x13242b88407080a 0x31c2628807083a 0x1b84013c7ab0db6 0x1a0412581d100aa))))) (q (q (q (q (w 0x155436a80a9093a 0x1fe401340558dc6 0x3ac06286a10fca 0x1541b286e1086e) (w 0x155436a849d09a6 0x10aa013c6e30152 0x156094812d01a2 0x1d1a054c1a100b9)) (q (w 0x26dc39241d38336 0xff405041d58596 0x21c3ab83910716 0x5e4005800901b6) (w 0x92e06d84268413 0x162127c16d0c85 0xed415a405780ae 0x3bc02f87c480b3))) (q (q (w 0x3be24b82ea80bf 0x16da15cc57f0d6d 0x11dc46e438b8082 0xb9c0bf89008737) (w 0x11c4cf43cf88f2 0xc76166831c87c7 0x1e0a1fac57d0d6d 0x3940a442f985f2)) (q (w 0x17ec25243f9810e 0x101e21e884a87fb 0x14b41b589890959 0x10ae3b5831086d7) (w 0x10ce24784950709 0x8c640582310959 0x11de15c80030d4d 0x4f221bc105086d)))) (q (q (q (w 0x11d435b451b8726 0xb4c15189868a3f 0x1f8421583610ea2 0x1a8c35884ed05f6) (w 0x1a9c17c829b060e 0x13b61fa86ad0572 0x13140d48023130d 0x6a626484cf0aea)) (q (w 0x11a4465844909d9 0xae435383f50d5a 0x212412e86968a83 0x119c2e381a88ab7) (w 0xd4c3da44678ab6 0x6a60d480bf09ca 0x143c2a585db07f9 0x1d5429586af0352))) (q (q (w 0x119c2c683c105ea 0x1a9c21086a30d62 0x6a61fa86ad0572 0x20b42ac83e70a89) (w 0x13b2133c51104ce 0x150413381a903fa 0x1ab42a484fd08d2 0x1a8c15c86a707ea)) (q (w 0xe4c25841a98d62 0x23f402085d9130e 0xf041bd837505f2 0x11a429983d903fa) (w 0x1a9c1fa86ad0d6e 0x99e35886a30572 0x162c46584490b29 0x154c2ab825d1092))))))) (q (q (q (q (q (q (w 0x139435742f58782 0xd4c17a852b0a5a 0xae435386a306ea 0x1df217ac3f50d5a) (w 0xa6c17c876d05f6 0x191c28f840708fa 0xf9c1f083eb0d56 0x1ac413382f507aa)) (q (w 0x152427e84690d46 0x19841fa86ad0572 0x69414a42678352 0x99c28884cf0332) (w 0x11a435b81a90cc2 0x6a61fa86ad0572 0x99e05d81990345 0x1fec45c838b06e9))) (q (q (w 0x1adc09b86ab07ce 0x261c01182670182 0x133c2b785751362 0x1a8c35884c9105a) (w 0x1ab415c86a708d2 0x8e0d486a107ea 0x121446a839301a5 0x1ac4261801f02b2)) (q (w 0x143c15c86a70d46 0x18120acc3f50d5a 0x13341c9856f0196 0x1a8c35881590f9a) (w 0x1fec020887d0a1e 0x1ab423483e706ea 0x56615c86a707ea 0x261c01882030cc1)))) (q (q (q (w 0x15bc2ba84590196 0x1a8c26687e900ba 0xfd435684690842 0xaba018c2b90d4e) (w 0xffc05f866101ba 0xc40cc84c3003e 0x1fec1ba804102b2 0xb9c10786ab07ce)) (q (w 0x1a84011850d0d6e 0x1a9c23486a30352 0x8e1fa86ad0572 0x1fa2018c0c90555) (w 0x87c3ae40418332 0x37629e805c817f 0x133444d856f0195 0x226c2644159899e))) (q (q (w 0x106c2b885750196 0x37422e81590546 0x6a643e80bf0962 0x17ec2b782bf0949) (w 0x226c2ed82230992 0xe4c314420388ba 0xdd426483590a2a 0x80c06583d70ade)) (q (w 0x1a6c44d420388ba 0x69410187a10b7e 0x1a8c35888650d0a 0xfd4356887d0842) (w 0x6a425882b90d4e 0xfd435684690d46 0x1adc15c86a70046 0x10f40ca82d8841f))))) (q (q (q (q (w 0x226a0cac66102fa 0xa5620d8267880a 0x105c2bd844d1135 0x87414a82a104ce) (w 0x11d41418194843b 0x1a9c19486b70b3a 0xfd435682b908d2 0x83c35580230d6a)) (q (w 0x8c23b86a88047 0x6560fe88fc8047 0x1ed2107c4710ee9 0x24da133c03f008e) (w 0x90415942958a5a 0x19ec2bf88188483 0x14b445342a18842 0x219c1bf84b08557))) (q (q (w 0x15fc33582b99126 0x19d4333859f0cf2 0x4dc337848905e2 0x19e215fc57d0ce2) (w 0x122433a86670572 0xae609b866f0ce2 0xf7422c88af0951 0x4dc33784890572)) (q (w 0x15f415f857f0cd6 0x19ec32f830105e2 0xdd400e838a8573 0x125c22b401d86f6) (w 0x193c0018650857f 0x8c0cc81f085b3 0x20421341f18466 0x266c0e58241056e)))) (q (q (q (w 0x164434282db0332 0x11d438d868b03aa 0x1e9c0f884ce83ab 0x12c40ea850d0446) (w 0x1c2419f859d0d16 0x7562be871b0afe 0x8a080c10100c9 0xcfc02041f183ea)) (q (w 0x7d61f3865a8083 0x614120c1030249 0x1ec01142f583ea 0xca615d88be80f7) (w 0xea420880dd0d25 0x8c06ec1f7067e 0x1af419b878483ef 0xe2e0b784b486f7))) (q (q (w 0xdee213800306f5 0xfd60b384b10099 0xcb2107c59d041d 0x186a1fec5f30656) (w 0x10ec29441f783ee 0x3a431881f70c3e 0x7de2be862281d3 0x188a069c0d30445)) (q (w 0x6a44dc41398272 0xf1c31e84b1067e 0x186c19580190272 0x81c09b863f0afa) (w 0xcac16240198c46 0x4e611a861f0be6 0x3a42cf83fd0c41 0x4e44a586230c4e)))))) (q (q (q (q (q (w 0x641c78389072a 0x173431040e983ee 0x252c311862707fa 0xe3c1c483950272) (w 0xa0a074c0e90032 0x15f430d8139867e 0x18fc313859d08ea 0x188c11a861f01d2)) (q (w 0x252c21e85288353 0x1b4074863f0352 0xe3c1c48395046a 0x5e404940198032) (w 0x24e0bc88fa80db 0x9e2074c0e70579 0x8dc11841a982fe 0x1560bc805483ef))) (q (q (w 0x9ea103c50f09d5 0x9f40114231897a 0x9e613f8022846f 0x8a13dc2810045) (w 0x6bc01141b18362 0x9f61448022835f 0x8a13fc28b0045 0x13c4011428189ea)) (q (w 0xa2627980228507 0x8a145c28d0045 0x20401140838106 0x1fe03f80228103) (w 0x8a03cc0790045 0x7a401141b5836a 0x72e0e5802283d3 0x8a0e6c1cd0045)))) (q (q (q (w 0x6cc01141d183a2 0x6de0db80228367 0x8a0e7c1cf0045 0x7ac01141ed83da) (w 0x7ce0f9802283d7 0x6ea011c1ef0045 0x76c27e41bb83b6 0x2160ed808483df)) (q (w 0x6631180190961 0x7ca0edc1d109d1 0x73c310428d84fe 0x941be80cc857b) (w 0x1a4c15685790532 0x9608581a10dfe 0x33612989c304fd 0xaa2139c80b04e5))) (q (q (w 0x7e0618113003e 0xcae0e882890045 0x1c94079882302c1 0xdf6317801882c3) (w 0x2041be402d805a 0x34e1ab80d286fb 0x166c1c4c4950c31 0x14d41c7c5710b16)) (q (w 0x7440f543958056 0x66418d874300b6 0xca43e781510a5a 0xe542a88297072e) (w 0xbc43828749018e 0x1e443a683010426 0xc7c0b4869d0e62 0x1b940b182cb04fa))))) (q (q (q (q (w 0x13dc31d81608637 0x27c0d984af012a 0x1e40f981eb014e 0x3640988235039e) (w 0x11bc4808149028a 0xbc40d4831b0e2e 0x1cc43c883010116 0xb2c13e831f02d2)) (q (w 0x36634e86e502c6 0x6bc3fa82c7055d 0x1cc43c880d907a2 0xc7c180808b02d2) (w 0x58c165869d04fa 0x59432e40d98dca 0x7a415b40d981b2 0xc0402b83688263))) (q (q (w 0x124051405783b6 0x3540944049814e 0x586040893a828b 0x2d409680ff0031) (w 0x3fe07d8144816b 0x194097802f06f5 0x10fc0c4833701be 0x3d447e8204805f)) (q (w 0x253c30587210662 0x11fa032c1d90926 0x11fa097c2b101d6 0x4be09782b901e6) (w 0x19ea0a2c3230e99 0x42411941e991d2 0x74409741098842 0x424372814500ca)))) (q (q (q (w 0x1a1c3ac852d003e 0xcbc0f480f3131e 0x10842a480030926 0x7444128450803f) (w 0x2d403d801880cb 0x4be2498064816b 0xccc2da806b03c5 0x3dc07c8707059e)) (q (w 0x255c17c826b021e 0x1b9207bc49305f6 0x1c8430580f7064a 0x142a07bc4210926) (w 0x173c198800100d6 0x144c29a88a88003 0x8144c681d901d6 0x124c390860b0002))) (q (q (w 0x4bc07b85490802 0x7c1df810b0cce 0x3de1198742803f 0x1fcc00f80f98842) (w 0x4be0db81ec803f 0x15320a2c0d10031 0x24340a241d9859e 0x7a6081812d0252)) (q (w 0xa642b180430851 0x6844d581a70226 0xaa20d3c7e300e6 0x2e2119c0bd0532) (w 0x2042f340b9826a 0x11f40df88ce826b 0x8d629685e911d6 0x10d214cc3cd1229))))))))) (q (q (q (q (q (q (q (q (w 0x7441be404f809e 0xb1e1ce860c8563 0xa4e29682930521 0x108417cc3db0e61) (w 0x74414184e88637 0xc9613f87888647 0xb7416a81cb105d 0x201414c89a885ab)) (q (w 0x204091837d0032 0x7340d6412380f6 0x5c00c41ad8512 0x1194007c00f0026) (w 0x4dc36a401388e2 0x83405f88b4802f 0x26e4111841d080a 0x1b6c3d58807097a))) (q (q (w 0x1b442a480c70afa 0x1c5c23d867a839b 0xb76231800e8533 0x62407f81610169) (w 0xd2c16e40b5887e 0x23fa07fc4391036 0x1d3c2bc84090a7e 0x22c13c822c82c3)) (q (w 0x20400c422d8366 0x14404f407b80f6 0x7c40f98225006e 0x20e201bc08304f2) (w 0x1c22028c4e30b6a 0xada04fc6eb058a 0x23e2083c1cf020e 0x105400e42798106)))) (q (q (q (w 0x85c10542dd8182 0x19ec4dc873a8417 0xf601e8742865f 0x29404680990485) (w 0x174416240998092 0xcc609b867a8487 0x19ea116c5250459 0x9f44b0434b82d2)) (q (w 0xdee0e889cc86d3 0x20f2013c0270cc9 0x5e446e437d8386 0xe4e1c98694872b) (w 0xf64031835906f1 0x155c0f784fe86b3 0xfac0cb87f70f5a 0xd1430441ef84da))) (q (q (w 0x1bfc3498577052e 0x1fc313426d8342 0x1c1c34a407980f2 0x3c407680690b6a) (w 0xd162468111022e 0x123408880ed00a1 0x44408b80f100d2 0x34008801880a3)) (q (w 0x5fc3f3400d802a 0x560db81f08023 0x234a076c05b03d5 0x62086c073021a) (w 0x1e6c19940e381c6 0x19dc15d821b0472 0x21bc3fb88830626 0x1b8a10dc8d304d6))))) (q (q (q (q (w 0x17443228239865a 0x57405881328577 0x1f9c178809502be 0x170c041827d06d2) (w 0x5d4255838503ea 0xb9c2448893090e 0x191438a874d0e8a 0x5ec2238391093a)) (q (w 0xd7c06940958576 0x25432286788163 0xd4c21b40958cce 0x34e02d807b06f2) (w 0x6407e80d10171 0x26c0458211010e 0x9f404c80a5014e 0x20c0bc832d0dc6))) (q (q (w 0x122425583d503ea 0x191433c800d0e8a 0x25604a800f0cce 0xdcc138409985fe) (w 0x29625583d70137 0x26438a87010485 0x9f411c4095812a 0x20c0468179014e)) (q (w 0x122425583d503ea 0x199c32286790e8a 0x26617f8095812a 0x26438a87010589) (w 0xc9204ac0950ba2 0x21ac18940998b3e 0x3f630088c9050a 0x15dc11e835f0b75)))) (q (q (q (w 0x105410a82a50ae6 0xb3c2468315031a 0x18e41c284a901fa 0x120425583d70c02) (w 0xaf44e640fd82ea 0x5e4041824101a2 0xa2c05380870267 0x576325808302f2)) (q (w 0x49409f830106d1 0x1cd4043808b01c2 0x5ec04c865d0106 0xf540ae80e1801a) (w 0xcfc37d413f8956 0x1c4c286867105e2 0x167c17385ed0ed2 0x4fc33286430cf6))) (q (q (w 0x12a41f4845901fa 0x1524244860b0956 0xcb207ec667012a 0x26438b413f8e22) (w 0x3f4335813f0daa 0x29207ec0950cce 0x1a403084890c16 0x2960638175022e)) (q (w 0x1c5a09fc6e7027d 0x1c4a0aec00d0d96 0x5720afc59f05ce 0x193c09f86d502fe) (w 0x3f4052848911ce 0x5141204095812a 0x73c32b80830126 0xec00c40a583a2)))))) (q (q (q (q (q (w 0x2ec06880db027a 0x3f60b780948077 0x1b8c2f4837b0db9 0x2944e6413f8206) (w 0x4fc18082130a72 0x166c22e845b02da 0xad417885990b1a 0x3425081630206)) (q (w 0x29607e8667012a 0x40c32580930265 0x157c01b413382da 0x1c0c070865d0602) (w 0x2640b68103056a 0x3f400681630266 0xbd201bc0a5012a 0x2960fa86e30106))) (q (q (w 0xf9c05280e10265 0x122425383d507d2 0x16fc21085070076 0xde07e8095006e) (w 0x199415c8369049d 0xdc332867b05ce 0x1d4a01bc09501fa 0x5a401b403b872e)) (q (w 0xdec41d4037812a 0x1c5c0b786d50d96 0xbc40b184a10b36 0xf5413c40a5801a) (w 0x12240b684a70c9e 0x5bc36a8301046e 0x58c08182b5014a 0xdc04a866b001a)))) (q (q (q (w 0xcb201bc09502d2 0x10842838095914a 0xca42a840a5806e 0x3f6081895c81c3) (w 0xe4a099c84d0efd 0xcb4372413f86b2 0x65c32e81a9028b 0x12742be85a5001a)) (q (w 0x10842838037114a 0x5742be874c82bb 0x15bc06588b882bb 0xea43cf805d05ba) (w 0xcb436d40cb8342 0x5d624e85a701ba 0x176429d813f1171 0x129c22585510bbe))) (q (q (w 0x4fe1f384891126 0xc1c08185130426 0x1f43384197801a 0x65c1f387d1027e) (w 0x10842838175060e 0x1f601b815d114a 0x1f439d88630195 0x141c01b88a507ce)) (q (w 0x56203ec15d0842 0x133c43e8693043e 0x68419f805d116e 0xdc452807d0e72) (w 0x141c196407d82ba 0x192c365865c8197 0x66c168413f801a 0x14dc1ab881682b3))))) (q (q (q (q (w 0x10343b6415d937a 0x181c37241758a72 0x12ac0b181c90afa 0x5ec09f41978a92) (w 0x70c0f041f58c96 0xdcc0f2421580c6 0x8540c685650f9a 0x5d4109819b032e)) (q (w 0x116c3f584891126 0x141c45288b908ba 0x294081807d0842 0x8520cbc03702ba) (w 0x18140ba851b0336 0x162c0a5886682eb 0x12a41ef8175080a 0x65c2448893094e))) (q (q (w 0x141c01b88a502ba 0x564154414b8842 0x66c4364159854e 0x11c41381e103c6) (w 0x10540c6806306ee 0x8f42b9858d02b2 0x17c42f286390912 0x108428388b90c02)) (q (w 0x5d622e845b0a92 0x22c00c80d10291 0x144c0eb82e30126 0x15f4372874309de) (w 0x1a4a049c00d0206 0xcfc1d48203017e 0x5b409f418d88b6 0x58c0c681c90126)))) (q (q (q (w 0x5d424283d70956 0x141c01b88a508b2 0x29403e85490842 0x9442b440938296) (w 0x144c0eb851d050e 0x1b943a1828f09de 0x58c0fa81c90afa 0x129c25483d507d2)) (q (w 0x52c04980a90912 0x152401b8103014a 0x1992049c00d00fa 0xb1433d86710732) (w 0x141c22c818d0196 0xae40af40cb8a92 0x4fe33d86650c86 0x10c2b8822b0f51))) (q (q (w 0xec20c878f027a 0x31c03980c50772 0x122425383e9027e 0x24c06585bf012a) (w 0x10842838037114a 0x246c335404380fa 0x9644d0407d85fe 0xbc403e40938a6a)) (q (w 0x154204ac04300fb 0x1ac34a81dd11c6 0x1fec131855900c6 0x80443b83a3074e) (w 0x1c44452809510ce 0x10c04983e7014a 0x1f438a406b806e 0x3f4335407d8086))))))) (q (q (q (q (q (q (w 0x1fec4ec864f00b6 0x21da049c3e7104e 0x229403e88670402 0x2ec04983a30e22) (w 0xdc021871500d6 0x1544430832880d7 0x6fc12b826106a6 0x7840f28379054a)) (q (w 0x1c41f4870f0aee 0x68432788b10996 0xc04286875b02be 0x1b5438883dd0bda) (w 0x1ac38b800d0a92 0x11640218037014a 0x1f62bf870c80d7 0x8a049c2ed0459))) (q (q (w 0xfdc0074023836e 0xd7c201409587e6 0x157c14640a586ae 0x1fc30e80a70396) (w 0x5fc0d48901010e 0xada03fc00d04fe 0x4ec0a040a7839e 0x5fc480808705ae)) (q (w 0x4ba065c0e70016 0x139c1b280191282 0x7440ed81d70c5e 0x18bc0e888ec81cf) (w 0x39e14180e681fb 0x20ba097c00d0f21 0x78a09dc00d03a2 0x41407e413d913e)))) (q (q (q (w 0x84207ec43900f2 0x3416d4141801a 0x57e006861c8297 0x1b2a0bac00d0d65) (w 0x34180418d801a 0x6de00686d2832f 0x9da0e4c00d0ec1 0x340d441cf801a)) (q (w 0x76e006882e8353 0xba02bc00d00ad 0x3416a402f801a 0x28c128846c801b) (w 0x65c11382290092 0xfec0c58175064e 0x60c07f40a38b46 0x5d606a807a81ff))) (q (q (w 0x4b409480d100f5 0x776151805c81a3 0x194a0fac17b0319 0x7dc0f142018352) (w 0x9241a742038382 0x14740d981f109a2 0x1c9a0d9c1ff04f6 0x150c02b41f18886)) (q (w 0x74405984e703fe 0xa0c27340578506 0x74415b41ff83a2 0x9341c880108423) (w 0x4941648141016e 0x20c13e83690116 0x1f74042401182f6 0x181c092808f0116))))) (q (q (q (q (w 0x354071408f8292 0x8e1408022816f 0x27206ac0fb00f5 0x88404587df0092) (w 0x1260a4829d05de 0x91a04ec28f0145 0xaca051c1870106 0x85c43840e38396)) (q (w 0x120c032874281f7 0x3b408b41878212 0xda076c2a90332 0x8563a687230afe) (w 0x15a0c3c2ff030e 0xc2c10a405781ce 0x442073c18705fe 0x18d20c3c1d1104a))) (q (q (w 0x1fd400c4215818e 0x7ac0cb81b10116 0x194c13e807906d2 0x8540c3816302ca) (w 0x7441ed862f05ce 0xf2c2ec408b8e62 0xb3412e80c3017a 0x1f843c9805103b2)) (q (w 0x1bbc395805185f6 0x1cbc04586d9030f 0x22c36c838b01ce 0x17a2045c0e70e52) (w 0x3ac1d280a5091e 0x114427855306f2 0x14b41f5806f078a 0x6fc03c81f2808b)))) (q (q (q (w 0x11f425684f7086e 0x1dcc2cb809300a6 0x14e1b482f1032e 0x194c13e82e702fe) (w 0x1bbc39583db008a 0x1b64397852d09a6 0xb9c13e8052808b 0x1140b181650ca6)) (q (w 0x134c36c873107b6 0x1cba022c72f0a5a 0x1140b38045030e 0xaca022c0e70116) (w 0x1140e886650572 0x19d43338673065a 0x862029c0450cde 0x14b433a88451126))) (q (q (w 0xf9c029836b065a 0x199c33c86750cde 0x10c38a4045808a 0xecc391857f00a7) (w 0x234a03cc2ff0e9a 0x1efc102408b842a 0x1c84299858b0a7e 0x5442cd85990efe)) (q (w 0x1c2c0628093829e 0x1cbc39588a50afe 0x1e402287310116 0x22e2be872680f3) (w 0x162073c0430cd5 0x211415c8643079e 0x39c322816f0cca 0x19bc33d85310cda)))))) (q (q (q (q (q (w 0x1e8a0b7c0790cf2 0x12243ff81c50b16 0x19340ae8675114a 0x19b4073840f0a5a) (w 0x19bc33c816f1176 0x17fa022c04500f2 0x73a00ec4a5003a 0x11ac05d841f070e)) (q (w 0x1264075800f0222 0x10e440188bd086a 0xdbc01a81ea80f3 0x149c0e8827d0c5e) (w 0x16c2bf87430cba 0x1e41a987fd06f2 0xc6415940358872 0x62c23781a912da))) (q (q (w 0x15fc3a1865d03a2 0x39e21c81110176 0x284317808906dd 0xd9c0e8818b01fa) (w 0x3c09b87430cba 0x39c075855d124a 0xd41ea83eb00f2 0x1442aa40358872)) (q (w 0xb8c09d4035806a 0x18ec23783b112da 0x58c21c81370e86 0xd402281670aaa) (w 0x24741564035808a 0x112c2ec40898416 0x22606380890076 0x125424782e10949)))) (q (q (q (w 0x1efc2db85ff0112 0x1a4030811110f2 0x1b72044c0c7022e 0xf8404d4027804e) (w 0x184034808907b2 0x11400b80c7022e 0x15e413e80ec8113 0x218c427841b0cba)) (q (w 0x1c5c0e88057018e 0x11401380890e86 0xcba044c051006a 0x1d0c38b805701b2) (w 0x59c0228027026e 0x1f4a01ac0350112 0xd601a8057897e 0x4dc36b86eb00a1))) (q (q (w 0x1c9409b86d702ce 0x155201ac045006a 0x24c4694089826e 0x5c04dc0c7018a) (w 0x22645280450112 0xd2050c1370dad 0x10d2044c5070112 0x59c08640d986a6)) (q (w 0x141c01a808904d6 0x1eb41a988028113 0x162073c3d504ca 0xc5c4b683190196) (w 0x18ec23781910762 0x19740c5843901ce 0x32e3a1872503de 0x1b94065809b0e2d))))) (q (q (q (q (w 0x1142838035114a 0x141c01a84df0112 0x57c18c80e2806b 0x26e25f86e68113) (w 0x107c19c80d90f71 0x36621c846f0197 0x38e38b8051002d 0x45c03080690d29)) (q (w 0x10b43f882ea80c3 0x60c2378079046a 0x144269857f0dca 0x104c15640698872) (w 0x160c39d40e78aca 0x45a076c6370afe 0x162c26d8371014a 0xdac01583e10ade))) (q (q (w 0x31c03040a58a5a 0x14b403480e301c2 0x38a030c0a500a2 0x3ec07680e7018e) (w 0x1b5a030c52d00c2 0x184392813700a2 0x14601a8811008a 0x137200bc0170e2d)) (q (w 0xa5c030c4db07c6 0x1a607082a70aee 0x162c153860108e5 0xac1ec83e10ae6) (w 0x14b403481fb06d6 0x25b404481908057 0x15fc372865d08de 0x28439240698872)))) (q (q (q (w 0xac07d80e68113 0x1a400b402b8a5a 0x22401580bb018e 0x1440b1816702ca) (w 0xae01a80451022 0x1461af81c309c1 0x38c10d80d90111 0x2ec06380bd01d6)) (q (w 0x1cc45288d3022a 0x3bc07488aa80d3 0x197423780970196 0x5c05d84390afe) (w 0x24c04480c50226 0x1a40b1816702ca 0x2294269852d00a2 0xac01a804500e6))) (q (q (w 0xd12015c01f0a0e 0x744059822f02ce 0x1b8c38087450506 0x18ac28a4035826e) (w 0x107426483a708be 0x261c19f84c5080a 0x1ce432c857f0e2a 0x1b8c3a0849d006a)) (q (w 0xac022874d026e 0x1460638460806b 0xd6015874d006a 0x1a61a0819f0f99) (w 0x1d32049c1370e99 0x24c37187db00a2 0xd60158045006a 0x59c34b81f70689)))))))) (q (q (q (q (q (q (w 0x24c37180510143 0x1c043a28035008a 0xae015874d0056 0xd601583310089) (w 0xe22028c01f0cf1 0x165a049c5710b16 0x7fc29582fb071e 0x19ac33a8667093a)) (q (w 0xd4332867b0afe 0x29601580450ce6 0x101420e81950701 0x19c44c3833f12f6) (w 0x19d4333849d014a 0x19ec2bf866b0cf2 0xdd2052c02b008a 0x12543b683e10676))) (q (q (w 0x7642cb859b0b16 0xd4c11783c105f6 0x7fc19180b30a56 0x19e433a86670506) (w 0x19942bf866b03a2 0x32e0158673006a 0x741f0854f05e5 0x7612e848f092a)) (q (w 0x1c842cc858b06fd 0x14640ee40d985f6 0x76406c801d061e 0x32c338833f05f6) (w 0x15fc33580a50182 0x199c022849d0cf6 0x19e401a86650cea 0x14c433d40358056)))) (q (q (q (w 0xd60158035014b 0x1d52065c5710c31 0x127417d87770126 0xcc433286750cce) (w 0x1dc41b540e18cf2 0x125402383e30b6e 0x7641558291091e 0x30406482fb0eee)) (q (w 0x199c2bf866b01c2 0x19941e0867b0cea 0xd429680450662 0x19c201ac02b0cf2) (w 0xd433d83a90afa 0x8bc18240e18056 0xed415a83330592 0x7940ef8087007e))) (q (q (w 0x2ec15181490286 0x11d416582cd01c2 0x76408781630c86 0x19ac17d8793122e) (w 0x19ec332826b0afe 0x19d433c80450662 0xac336802b006a 0x177a028c02b00a2)) (q (w 0x10cc0ec82ab0382 0xf041f0877705f6 0x19e4333852d1272 0x199402880350cea) (w 0xae01580450662 0xd639480370e39 0x11638580370e11 0x14632980370ca1))))) (q (q (q (q (w 0x1b6c20e84c509f5 0x108a043c0170f56 0x3862cf87d10352 0x1d0c070832d0db9) (w 0xb2070c7290dee 0x9fc14681ed03ae 0x1e92016c1d10512 0x16c075832b0266)) (q (w 0x38e0e881170222 0x15fc39887050289 0x38601580e1005a 0x24e071809304e5) (w 0xa2c1c58697091a 0x1b6442f840b00a2 0x11401b802d018e 0x1524070809b006a))) (q (q (w 0x12cc04f40518056 0xc5a028c0510e32 0x38c32e847d07f6 0xdda070c43910be) (w 0x60419c865d00de 0x38405d896d083e 0xb2c129807906a6 0x257c34b816708de)) (q (w 0xb421c85550afe 0x21a03cc02b007a 0x1eac06385610596 0x115c0a04087802e) (w 0x3c29088c3092e 0x257c165820f0b22 0x1674009857d010e 0xa240e884bb005a)))) (q (q (q (w 0xb3c04940e18056 0xa2c4af869702ce 0x31c11f840b0cba 0x26c07087170dca) (w 0xac2a4802d00f2 0x1e6028803d093a 0x11d409c857f0e11 0x1c942be859d0e36)) (q (w 0x141c015805100f2 0x3dc0e8878c80a3 0x4bc39f40798842 0xa2408480790e62) (w 0x144015842101ee 0xf601e872880a3 0x1e628085050915 0x1cc4528067096d))) (q (q (w 0x19e0d082330fc6 0x24e2bf806b0f6d 0x15f4049857f03e1 0x15fc08d409380a2) (w 0x24e02880930afa 0x1cc03e80c70d31 0x26e0b3806680fb 0x15f409b808700fa)) (q (w 0xac049859d0afe 0x10c38b407d80a2 0x1c943988583010f 0xd2c033409380fa) (w 0x14439880930e76 0x3fc372406780fa 0x1dfc0ac40938f86 0x53c0a885eb0076)))))) (q (q (q (q (q (w 0x45c03488a50f7e 0x1c5c0628073018e 0x1c5c063811702ce 0x24a01dc0730b06) (w 0xec14c873b0136 0xac03e872500ce 0x145c07a403b80a2 0x22942a480f31046)) (q (w 0x144084802b0842 0x234024403b8076 0xdc04f4051801e 0xe7c45583c280cf) (w 0x1c14392899d00fe 0x5a4243802b0afe 0x103c3e887b708b2 0x19c2aa850700ce))) (q (q (w 0x1bc10040678a0e 0x15fc02280c7022e 0xe0c36c818d02c6 0x19e01580670e62) (w 0x1a6033812f0055 0x734037c57f002d 0xac03380690dca 0x141c05040678076)) (q (w 0x15e02b803b00ce 0xf4c1af823102d5 0x1a62ec85f70b6a 0x17dc2da835f02d5) (w 0x1a603485dc80fb 0xb3403481f70f39 0x31c283816712be 0x257a03fc0bd0186)))) (q (q (q (w 0x19c02b807f059e 0x15c06387d30076 0x19e21c896a80af 0x15e01d854700ad) (w 0x1fe0cd85651105 0x234c2a88151072d 0xd7c3528113011b 0x141c039820300fe)) (q (w 0x24e4698167114a 0x1a9415385770b81 0x141c101808d0137 0x2294039811300fe) (w 0xfbc17b83b6811b 0xdf401085af02d6 0x17642fb860f0c22 0x217c18e8707061a))) (q (q (w 0x1eb43dc839d011a 0xd240d388d30126 0x1fc28382030136 0x152445280730226) (w 0x8602b803b0056 0x1cc101889300d1 0x4f203fc8a50a0e 0x113c2bd408d8f36)) (q (w 0x78c26c84d70b2a 0x111400385e304ea 0x163414b80c706be 0x2f41018507011a) (w 0x24e45280730186 0x16a42f2827506f9 0x1bfc0b585f50bf2 0x24c3d684a3072e))))) (q (q (q (q (w 0x1fc0b9808d052e 0x80c05e80c3018e 0x1fe452850700e6 0x1c8445f844f09a9) (w 0xa5c1af800705fa 0x1f1421940078b1a 0x1ee41ce80f10e42 0x45403480070f5a)) (q (w 0x80c05e80c3018e 0x1e452850700e6 0x1e6c2ee87e300f9 0x30c0638073114a) (w 0xb1c3dc4069817a 0x24c24784950f5a 0x1fc00381650e42 0x229428380690a92))) (q (q (w 0x55a003c0730406 0x13642cb859502a6 0xa942fc857302d6 0x78445882170f8a) (w 0x66c0e9888312e2 0x229406180c7000e 0xb344af400780e6 0x66c12f888280fb)) (q (w 0x141c003807d00d2 0xac01080730406 0x5a003c0570076 0x58c0b887c303ce) (w 0xe14306805f0636 0xc2a489bf0906 0xe740b0847d07aa 0x1eb414f88a51042)))) (q (q (q (w 0x15c003835b0a06 0x1992003c02b0076 0x19b4339802b005a 0x199c1964021800e) (w 0xee0038675005b 0x15d4432868f0991 0x15f43388987067e 0x1674009857f0cd6)) (q (w 0xa240e884bb000e 0xec33740138056 0x19ec00380130077 0x19b401080070ce6) (w 0xafc0074013800e 0x14840a081d10976 0x6b40a5820f0b22 0xdc297859d08ea))) (w 0xac144857f0cd6 0x1c33680130ce6 0x9c0070cf6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647174213370261184553),(1,712789),(2,846732261457567796),(3,10200981529),(6,106115556081704),(7,14631420108),(8,39881383611200374558147644641512628264),(9,684603224225128488),(10,8560320671282050932776),(11,123709285892160),(12,9798992004),(14,1260136400390138673521541772733833127303225362),(15,7584014389),(17,72846230033291969760895016),(18,46245139234421806358503465),(19,72543851180090402982903872),(21,16107372597),(22,58280626364440),(23,123709353894041),(24,55531041890309),(26,69521499724005401292087336),(27,968390474627194920),(28,7231862348606625349765),(29,1008889883777212440),(30,15435874400),(32,90716622331989),(33,968390474627457077),(34,8265096155427519242280),(36,41875144512382976470661920173086310453),(37,7969714099905478402161),(38,16911859736),(39,972895727079465095),(40,41875144537142382235932288834870583349),(41,8855405545856218964021),(42,7969957294285490626646),(44,131955825295492),(46,55531511914532),(48,272378848977474111987511558184),(50,126999901954088),(51,8302025743299115122829),(53,968390474627522613),(54,972861642219069573),(55,139103321096256),(58,6241755206),(59,1134991228535971977),(60,125351506649129),(61,84122438541352),(64,84121834528808),(65,84122371432488),(66,648593671881523241),(67,1135025317825224757),(68,123709420126272),(69,139103254118496),(71,4685781370398428928090406219055145),(72,123708816695429),(74,123709689569425),(75,68010194893611054184792209),(76,1139543209829146664),(78,132506252222609),(81,8302007727797067456552),(82,684603224292237336),(83,10067435560),(84,454914145603985449),(85,876631),(86,1040455223410811033),(88,32040334703977153670840324),(89,1080991469421314214),(90,1013427027099983912),(91,117108257235078),(92,102814404739219),(95,55529901105197),(101,304565289740603568151490740244),(102,8892199935569643872264),(103,25389877416324768745963524),(104,972865490711134248),(105,8191322726768759668776),(106,84122774085672),(107,10000425012),(108,279806489139381417788307939381),(110,9445872431976057053225),(114,10000310324),(123,15436791910),(124,15435874391),(128,7969961830873352577159),(131,14429511720),(135,508942496182009897),(145,8486470636347233214504),(151,16175079617),(152,128103172087848),(154,7969952790685863157800),(155,16980385985),(159,1085451077375164432),(165,16980091054),(170,62128917241921),(173,117661972824128),(175,12953559214),(186,959350843269783592),(187,14905446628855503986720),(199,8412152194057900466201),(201,66498890031566697129222185),(203,12953575596),(206,454899299512557576),(209,106113879146548),(212,17181450385),(213,1139537705760907317),(215,95118829191208),(217,72846340956985431613087784),(218,90718635196456),(219,1139543209829146769),(220,11610923060),(221,1026915284114505769),(222,8117540287059971874949),(226,62128917299292),(227,1324083581899038726),(228,66498890031595290337804420),(229,11745419304),(232,15503515688),(234,9335137992516650082390),(236,508942496181952557),(237,12953419942),(244,972895727750684804),(245,792724804889280552),(247,8855477549019665997841),(250,139104395731097),(252,33853944758301934177763377),(254,6375989316),(255,130857387728936),(259,4169419066555477917737),(260,72543814309098812754428037),(262,56631426146372),(264,15503376424),(268,2292184664060767528668248936874000),(270,18611402966297560504365240302701027365),(273,59380540940373),(283,106114751766568),(288,968361891083747464),(290,6936430685860395515956),(291,972894628239057032),(293,84122774184022),(301,62129319952454),(307,55531041775623),(310,277329097313087188612678008873),(311,53332153065480),(319,132504104607784),(320,132506789388328),(321,128108608659496),(322,1819512527936544812),(324,132506789404712),(326,8892375584755567099944),(328,62129319755838),(329,82470956228678),(330,62129319714833),(333,6308765755),(336,10201260056),(341,62129319690278),(343,103365100077108),(344,8523364120095532040232),(348,106115691118616),(352,2150145887743429941189075506823193),(361,3910984495093021786156),(364,117661972430864),(367,12953559092),(368,32039855016569794759639046),(372,794641),(380,15034138720),(385,15503728815),(388,123709890871443),(389,6913007703),(395,8302034751048126169233),(397,15033172055),(400,1153060605781328048),(401,127008962560040),(406,58280626372673),(408,123708011380760),(409,32040297616812779986280454),(410,15503581334),(411,123709353918617),(419,123709421158593),(422,125358554316997),(424,125358017388676),(426,139103523487844),(430,10134151233),(432,4169419075902199283748),(433,12027736550504854511622),(437,62129319837743),(438,2292149998415306082598497980792880),(439,8855477605656192761988),(445,127008022667304),(448,32040076413534073967444034),(454,12818587739),(458,8117490733720175542417),(459,6308732987),(461,7859236316688711581841),(468,454910295165706260),(469,1008885488952279121),(470,69521204589642911155667092),(471,15302434957),(474,131955824976004),(478,126458200227942),(480,7382507579),(484,1744948),(488,16913186868),(493,139103255052384),(497,32039153918680209994088487),(498,688180),(502,62128917299217),(504,1783460640904921132),(506,4362502177),(508,8117414157132810461236),(518,7382745135),(530,12684107808),(531,84122774044758),(533,35738289020960),(535,118207567093831),(536,1153045214162165905),(537,1837526928459399234),(553,123160269398222),(584,302091223272141173928258707500),(591,138553767657525),(600,2072628),(601,14363041878),(604,463926291318824992),(608,9445872500154570506385),(611,1876020),(623,62126769381401),(636,62129319952422),(643,876630),(644,35738154770449),(652,4169396558455630217264),(653,982956431121395484359301439494),(657,103363288014900),(682,14295760960),(686,1013430327178879126),(691,35738288988177),(730,1823994134176776196),(731,1842008532686258180),(745,3350823),(748,1783483730447679532),(756,82470956228702),(770,14610298737421724516418),(771,12953419926),(791,14429765779),(795,62129320009773),(797,127008090284167),(799,1008886589873487968),(819,548888),(820,864775251229179968),(835,5839003673),(838,8117540287063394517124),(843,4362469401),(880,12885426228),(886,118761685328007),(889,35737282355232),(933,6912925761),(938,67077793439806),(939,8117549265121833009292),(946,463926292661289037),(955,62129319952449),(956,88520954478656),(965,972865490711019653),(969,4362469408),(970,6510092336),(973,2150190453584585897409895756611588),(975,454917442998018089),(995,16913187028),(997,4169419059958408093734),(1002,972895727750684807),(1008,4362567712),(1012,56631627382820),(1013,463926292661051433),(1014,62126970707985),(1015,1008890439170834528),(1016,68010194893611054185111712),(1023,67077793439838),(1026,118761685827731),(1033,15503908999),(1043,53330877685777),(1044,972865490711134341),(1057,122060220833945),(1058,7584096273),(1065,56631627399206),(1067,1135039057156775977),(1068,55530035027973),(1073,138553766617157),(1074,382843355748802580),(1076,123314603042287727034376258),(1077,6308634671),(1082,55531042119757),(1083,32039965719555534293139522),(1084,46731391868947),(1088,62129320009766),(1092,35738154827823),(1095,454910296977645593),(1097,794683),(1099,14647097636780345917465),(1101,33853944744784538091667500),(1104,486444287844851717),(1106,548905),(1113,90716957876292),(1115,55531578957860),(1128,15034212557),(1129,22542136057876),(1140,139098422149144),(1144,62128917299232),(1146,1035946675980648582),(1152,8117526762517664243845),(1157,463926291520200745),(1163,4362469393),(1167,125358352932996),(1169,66498889919009148279898245),(1170,118761685901462),(1190,6510329873),(1197,55531914567716),(1199,4362567705),(1204,53332488675408),(1217,454892702644117521),(1230,138548129570897),(1236,122060287959187),(1260,43985028849689),(1265,963883583310864535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x4e00980070149 0x19ec2cf82b90641 0xac003866504fe 0x1c2bf867a8043) (w 0xb0c0a6831080af 0x16d42ec82850536 0x2bc1ba835f0a36 0x219411785790ae2)) (q (w 0x52c3b28875074e 0x8342c8821d0596 0xc419f895b0a1a 0x11d433884bd0446) (w 0xdc337859d0afa 0x152433d80570cd6 0x19b433a86670056 0x860098021000e))) (q (q (w 0x1fa2018c1050c0d 0x15f433881a5067e 0x84003857f0cd6 0xa84003867b0026) (w 0xba409f4013800e 0xac33283310cde 0x3744744021800e 0xac2ce857d0ce2)) (q (w 0x8401d8013000e 0x1cea003c0070cf6 0x1032009c727026e 0x22438c40218912) (w 0xee00b870a8057 0x141a02bc1670581 0xc037405f8156 0x1b5a034c3db0056)))) (q (q (q (w 0x754392406f868e 0x1c391807d85f2 0x2361bd800680ff 0x15741b78091001d) (w 0x2b40e881030c5e 0x1fa049c007087a 0x1ca204dc03d011a 0x2043c5409f86f6)) (q (w 0x28600380d1084e 0x199c02e88b70701 0xb6202ec0070216 0x7ac01c8253122e) (w 0x2441a6805d0332 0xadc2138119023a 0x1c2406c8495091e 0x7440be80a1087e))) (q (q (w 0xac38f810b0cce 0x1c7400382f90e36 0x23401e40398136 0x4dc3a140398072) (w 0x2360bd800680bb 0x2cc2a189e30669 0x1c0e881ff0646 0x26c2a4871d0506)) (q (w 0x26c2a480930072 0x27c17c4039807a 0x84201cc0070072 0x91a01ec03906ba) (w 0x2d433480810ef2 0x1c18d843f0422 0x84406a828c8123 0x1c540ad828903a2))))) (q (q (q (q (w 0xc210803d0122 0xe201ec039000e 0x52201ec03d003e 0x5d40964091875e) (w 0xe2049c0070252 0xb201ec03d01f2 0x27e003809b8216 0xac409540a58a0e)) (q (w 0x18ec055c0b70206 0x1d2404f40af8876 0x15fc269803d0167 0xf42418064817b) (w 0x2bc36b406589a6 0xa340408426815f 0x19405782890422 0x2060e88007017a))) (q (q (w 0x19440a480110285 0x5b406f847905ce 0x20439188f102c6 0xf424e87250912) (w 0x2f403280af09a6 0x4040554011800e 0x19405780110876 0x56a008c007017a)) (q (w 0x42c333805f065a 0x44269803d000e 0x1c0bd80a080bf 0x127402f80650882) (w 0xdc00884d3007a 0x46269803d0022 0x5e40928209084d 0x3da01ec0df08f2)))) (q (q (q (w 0x1b9402fc0110e96 0xc2c17c40658afe 0x1c07b8065016a 0x20605280658022) (w 0x28c39182950ca1 0x20438c807d087e 0x44032871d000e 0x6dc041803c8103)) (q (w 0xac244894d0ca2 0x1c9404086d70112 0x56a01ec00700ca 0xea02fc03d00be) (w 0xc1c07b80030616 0x17e008803d00be 0x19602f871f013d 0xdaa040c71f0135))) (q (q (w 0xf8c2b8825d06da 0xaac14881d90eaa 0x42c33382fb0eee 0x14b41e0871f0e12) (w 0x1c032807d0e46 0x4401e805f0e3a 0x6dc4a682d880cb 0x1f60ad80070e46)) (q (w 0x11c0e385d310d1 0x13e401082190b16 0x14b41f687ff04b6 0x199c244889300fa) (w 0x1c7438f80070216 0x19401587c70022 0x722010c03d00be 0x2494091845301be)))))) (q (q (q (q (q (w 0x10ec0498843026a 0x40c008849d006e 0x1fba015c021000e 0x5f4095803d814e) (w 0x4421080a10246 0xac01080070206 0xf601e8240808f 0x17e01080070206)) (q (w 0x840038103014d 0xad40e5830480cb 0x1c9a03ec62f0172 0x8e01181eb0082) (w 0x2c200ac2810029 0x12f44ad88530546 0x8c0df80150e4e 0x19403e863f0036))) (q (q (w 0x47c3c9831104a6 0x141c081805f02c6 0x10ec38584210072 0x1c21e86d905f6) (w 0x5601080470056 0x40c03d812100f9 0x17a200dc021000e 0x543978293085e)) (q (w 0x40c023843d0036 0x10840158039000e 0x5ec01e40158042 0x264003401b8206) (w 0x6cc24f4023802a 0xad400d81970262 0xdc00a81030046 0x11c003843b087a)))) (q (q (q (w 0x165a00dc0110042 0x90417880bb0196 0x42c333817b056a 0x125429680450a0e) (w 0x1cbc08185e9091e 0x4421080350036 0x10f421d8037002a 0x560038021008e)) (q (w 0x5404183ab01a5 0x6c39785e908fa 0x10f421d8035006e 0x40c0088421008e) (w 0x1a32008c021000e 0x1c468845301be 0x40c49288f50012 0x51a004c0071086))) (q (q (w 0xcc0938163084a 0x1154346841f037a 0x1c468849b08a6 0x210c004863b016e) (w 0x560038103124a 0x2534346806d0c95 0x11f400388d108a6 0x54004863b016e)) (q (w 0x1c0818843124a 0x10c19686d48013 0x42c3338009002b 0x262108507000e) (w 0x194c036817903d1 0x1c08182fb0ace 0x2600486d90022 0x6e00882551111))))) (q (q (q (q (w 0x141c08586670029 0x2421080070876 0x1c9c2be8730802b 0x4438583a90043) (w 0x1c004843b002a 0x784133808a8047 0x16d4151873100c6 0x42c33381770fc2)) (q (w 0x1c00884210a0e 0xae38580c90182 0xd8c1708075082d 0x125424784330ae2) (w 0x8ec2ff859b0b2e 0x1e6c03183330b6e 0xc3415181df03ca 0x42c33382cf059a))) (q (q (w 0xbec0088507000e 0x82019c0c90182 0x6c187810f04da 0xbec011802b0066) (w 0x1c2c21086d90022 0x1c004843b002a 0x247c02480848013 0x1bb44928067037a)) (q (w 0x160c23783370afe 0x5f421e81270022 0xe540074015800e 0x1c0be843d012e) (w 0x8402780848043 0xc22011c4751246 0xeb403b8021015a 0x4417d85670cba)))) (q (q (q (w 0x10f408181270aba 0x8c165800702fa 0x49c2ae80110596 0x1c0be843d0206) (w 0x2b418480508047 0x197404a83ad00ee 0x40c093855d0a12 0x8c003817d087a)) (q (w 0x1952015c0110012 0x44327826d0afa 0x842c784c08067 0xc3c0878033012a) (w 0x10f42ae82fb0a12 0x6c0038103002a 0xac23a80110046 0x10f40f440158012))) (q (q (w 0x5406d800902fa 0x13c0934015800e 0x40c21e849d0ef2 0x5400380090037) (w 0x2c01487568047 0xa600a86e48017 0x4400d80210109 0x49c01484750016)) (q (w 0x1de421e81030aba 0x540038009093a 0x2142c784308037 0x6440287f1001e) (w 0x11d4005801b0046 0x157400881270052 0x5424e87790206 0x2e0038009087a))))))) (q (q (q (q (q (q (w 0x10f400580db03d1 0x1c004849d0ef2 0x6f40954009802a 0x234422980b70d1a) (w 0x10ec4218101124a 0x1ac0e2400b8206 0x253432781b700a6 0x2c02180870912)) (q (w 0x3e0048007093a 0x4439487eb0115 0x2418387310076 0x2ec22c808e802b) (w 0x15f400983a90152 0xc1c01d801102f6 0x1c081860705ca 0x2c00a80090e62))) (q (q (w 0x2e004800f000e 0xde42cd854f03c5 0xd4c23e81bf05e2 0x26a4317874d00b2) (w 0x21400c809d100a 0x20a409687d500b6 0x2c0c4843d026e 0x1c08180090022)) (q (w 0x4401280068013 0x3e004807e8017 0x24003808105f1 0x540fa86d6802b) (w 0x6e0048725000e 0x12ca010c1850095 0x8e00487090012 0x6c391884505f1)))) (q (q (q (w 0x92c02a40258012 0x110400380090042 0x6c391802505b2 0x8c207801502b6) (w 0x15f439240158012 0x146c302401b8012 0xd8424a848f0a32 0x1c085866705f6)) (q (w 0x79401f8207093a 0x443e5826b0342 0x1c9438f801b06aa 0x8c207800900de) (w 0x3e00a849d001e 0xbe200ac5a50351 0x6e2bf80090166 0x19740088269122d))) (q (q (w 0x15d424840218afe 0x1e7c48582cf0ade 0x11f42c1873b0326 0xce401083fb062e) (w 0x6c19b846f087e 0x3c2bf80110e9a 0x55417c401b800e 0x42010c00f0012)) (q (w 0x1c19b83390fda 0xe6c48083508047 0x160c39d81930596 0x11bc21f80230cba) (w 0x6c010817d066e 0x15fc008800701be 0x5600a86e48037 0x25a443b838d063d))))) (q (q (q (q (w 0xcf413780cd0596 0x23441380710016 0x1d3432e873b133a 0x1c08586670dca) (w 0x4400780790006 0x1552010c01b0afe 0x84c1f840238036 0xe5c18f81970002)) (q (w 0x2c241830b0596 0xc3a6873b051e 0x5e4007857f0022 0x8c00380210036) (w 0x62c1800905f2 0x215c32e89830e75 0x152400a85490022 0x6c2bf85830002))) (q (q (w 0x2c16580908003 0x160c00780030db6 0x37c19b846f005e 0x6c003800102fa) (w 0x199c19682f88003 0x1c4400480070216 0x2e00780030002 0x12740d5874b0779)) (q (w 0x1c5c00780090002 0x2c00780030002 0x56c0fa87148017 0x2c0048717000e) (w 0x7c00780030002 0x1e2588001801e 0x131a004c0010791 0x416f400b8002)))) (q (q (q (w 0x4600081b8801f 0x148a00ac001055d 0x4122401b8002 0x8600083e4803f) (w 0x33a011c00105a5 0x40c740258002 0xae00086e08053 0x132017c0010345)) (q (w 0x41e840338002 0xde00080d6806b 0x392002c0010009 0x41fc40398002) (w 0xf600081b48077 0x6ba01fc00107e9 0x400640418002 0x162c22485988003))) (q (q (w 0xe601c8018801b 0x226a019c0070065 0xeec4ec83a1091e 0x21641a188a1072e) (w 0x257c07880250046 0x45437988d30a0e 0x96039819d007e 0x224c011c2170045)) (q (w 0xa6c43580228087 0x257c43580428047 0x141c01684890f2a 0x10e0038730805b) (w 0xa6c17d842b00ad 0x181443a888e808b 0x11e44b8495091e 0xb6015802d0085)))))) (q (q (q (q (w 0x12611b804103d5 0x10401e80310031 0xdc01c4019820e 0x41c00c80150063) (w 0xca007c02d001e 0x3c021800b0052 0x1f1a007c007006a 0x240078421000e)) (q (w 0x66003874c801f 0xa600580070e75 0xb60b380470089 0x7f40fc88b30029) (w 0x7c011800d0062 0x41c004871710c6 0xb2c34b82fb0e0a 0x1c005802912be))) (q (q (w 0x92006c0330a0e 0xcc28388a5005a 0xaa006c00d0052 0x36006800f025e) (w 0x6400680070e49 0xd200ac687001b 0x54210849d00d2 0x36019800d001e)) (q (w 0x18200ac2250375 0x12f425c86370782 0x8a00cc00d0a5a 0x21e405f8111003a) (w 0x218c075869712be 0x643a181d1056e 0x1c39d87050e2e 0xfc019800d0012)))) (q (q (q (w 0x3426f800b0a0e 0x4c36d40078066 0x122009c00b093a 0xac00081db0036) (w 0x342a482b7076a 0x66440800c8003 0x74400c805d004d 0x342a48001037e)) (q (w 0x224019810b0026 0xaa000c007001e 0x441da401b800e 0x6fc00d82b703b6) (w 0x3404485490032 0x4600780070026 0xec01780150291 0x11640c5800b0062))) (q (w 0x5c0f780050cba 0xc0c409815f0012 0x4401381370e86 0x4c00680010a92) (w 0x3c04480330216 0xc0104001800e 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h60 h62 h63 h64 h78 h91 h92 h100 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1061 85),(R Z2060 u100 100),Z3661⟩,⟨Z181,Z1221,(R u15 Z2386 15),Z3988⟩,⟨Z547,(R u91 Z1580 91),(R u37 (R u21 Z2710 21) 37),Z4095⟩,⟨(R u78 Z818 78),(R u37 Z1875 37),(R u122 (R u121 Z2979 121) 122),(R u78 Z818 78)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1104 85),Z2170,Z3765⟩,⟨Z401,Z1296,Z2439,Z4019⟩,⟨Z606,(R Z1654 u92 92),Z2794,Z4128⟩,⟨Z898,(R u37 Z1908 37),Z3306,Z898⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1157 85),(R (R Z2270 u100 100) u124 124),Z3868⟩,⟨Z469,(R u21 Z1462 21),Z2541,Z4040⟩,⟨(R u78 Z719 78),(R u36 Z1727 36),Z2839,Z4150⟩,⟨Z943,(R u37 Z1972 37),Z3417,Z943⟩⟩,⟨⟨(R u36 Z150 36),Z1194,(R (R Z2354 u14 14) u62 62),Z3922⟩,⟨Z499,Z1539,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4074⟩,⟨(R (R u15 Z750 15) u143 143),Z1782,Z2903,(R (R u15 Z750 15) u143 143)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2023 36),Z3545,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),(R u57 Z2076 57),Z3668⟩,⟨Z286,Z1225,(R u63 (R u15 Z2392 15) 63),Z3996⟩,⟨(R Z560 u79 79),Z1608,(R u101 (R u85 Z2736 85) 101),Z4114⟩,⟨Z822,(R u101 Z1890 101),(R (R u122 Z2998 122) u124 124),Z822⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1111 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3813⟩,⟨Z406,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4024⟩,⟨(R Z614 u92 92),(R Z1658 u92 92),Z2802,Z4134⟩,⟨Z904,(R u101 Z1932 101),Z3317,Z904⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1167 85),(R u37 Z2278 37),Z3901⟩,⟨Z479,(R u85 Z1487 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4044⟩,⟨(R u78 Z723 78),Z1737,Z2859,(R Z4158 u62 62)⟩,⟨(R Z962 u27 27),(R u101 Z1986 101),Z3495,(R Z962 u27 27)⟩⟩,⟨⟨(R u36 Z156 36),Z1199,(R u78 Z2362 78),Z3927⟩,⟨Z509,(R u78 Z1543 78),(R (R Z2644 u113 113) u123 123),Z4082⟩,⟨(R u15 Z784 15),(R Z1813 u100 100),Z2908,(R u15 Z784 15)⟩,⟨Z1025,(R u36 Z2029 36),Z3598,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 (R Z1075 u69 69) 85),Z2124,Z3697⟩,⟨(R u78 Z291 78),Z1229,(R u63 Z2399 63),Z4002⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2766,Z4118⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),(R Z3208 u125 125),(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1130 21),(R Z2218 u105 105),Z3818⟩,⟨(R u1 Z417 1),(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2482,Z4028⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),Z2813,(R Z4139 u62 62)⟩,⟨Z921,(R u101 Z1941 101),Z3322,Z921⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1171 85),(R Z2299 u173 173),Z3908⟩,⟨(R u78 Z486 78),(R (R Z1524 u14 14) u62 62),(R Z2590 u113 113),Z4065⟩,⟨(R u15 Z731 15),(R Z1761 u100 100),Z2875,(R u15 Z731 15)⟩,⟨(R u91 Z971 91),(R u101 Z1997 101),Z3505,(R u91 Z971 91)⟩⟩,⟨⟨(R u36 Z160 36),Z1203,Z2369,Z3932⟩,⟨(R u15 Z517 15),Z1553,Z2677,Z4086⟩,⟨Z794,(R u36 Z1825 36),(R u57 Z2924 57),Z794⟩,⟨(R Z1039 u92 92),Z2045,Z3604,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1080 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3746⟩,⟨Z333,(R u57 Z1245 57),Z2413,Z4010⟩,⟨Z595,Z1636,Z2790,Z4124⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z883⟩⟩,⟨⟨Z87,(R u21 Z1140 21),Z2250,Z3824⟩,⟨(R (R Z455 u89 89) u105 105),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2486,Z4035⟩,⟨(R u78 Z654 78),Z1712,(R u63 Z2824 63),Z4144⟩,⟨Z926,(R u37 Z1961 37),Z3328,Z926⟩⟩,⟨⟨(R u65 Z130 65),Z1189,Z2329,Z3913⟩,⟨(R u78 Z492 78),Z1530,Z2613,Z4070⟩,⟨(R (R u15 Z745 15) u143 143),(R u36 Z1772 36),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R u15 Z745 15) u143 143)⟩,⟨Z985,(R u36 Z2017 36),Z3521,Z985⟩⟩,⟨⟨Z173,Z1216,(R u78 Z2374 78),Z3936⟩,⟨(R u15 Z530 15),(R u63 Z1562 63),(R (R Z2697 u100 100) u124 124),Z4090⟩,⟨(R u78 Z814 78),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u57 Z2928 57),(R u78 Z814 78)⟩,⟨(R u21 Z1049 21),Z2053,Z3641,(R u21 Z1049 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1062 85),(R u57 Z2067 57),Z3663⟩,⟨Z184,Z1222,(R u63 Z2388 63),Z3989⟩,⟨(R u91 Z548 91),(R u91 Z1584 91),(R u37 (R u21 Z2716 21) 37),Z4096⟩,⟨(R u78 Z819 78),(R u37 Z1879 37),(R u122 (R u121 Z2980 121) 122),(R u78 Z819 78)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1106 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3774⟩,⟨Z403,Z1305,Z2444,Z4020⟩,⟨Z609,(R Z1655 u92 92),Z2796,Z4129⟩,⟨Z899,(R u37 Z1910 37),Z3310,Z899⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1158 85),(R (R Z2273 u100 100) u124 124),Z3895⟩,⟨Z473,(R Z1470 u157 157),Z2548,Z4041⟩,⟨(R u78 Z720 78),(R u36 Z1728 36),Z2851,(R Z4152 u62 62)⟩,⟨Z946,(R u37 Z1974 37),Z3449,Z946⟩⟩,⟨⟨(R u36 Z151 36),Z1195,Z2356,Z3923⟩,⟨Z500,(R u78 Z1540 78),Z2630,Z4075⟩,⟨Z777,Z1791,Z2904,Z777⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2024 36),Z3546,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),(R u57 Z2080 57),Z3670⟩,⟨(R u78 Z287 78),Z1226,(R u63 Z2394 63),Z3998⟩,⟨Z565,Z1609,(R u101 (R u85 Z2742 85) 101),Z4115⟩,⟨Z823,(R u101 Z1891 101),(R u63 (R u57 Z3117 57) 63),Z823⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1112 85),Z2201,Z3814⟩,⟨(R u1 Z408 1),(R (R Z1313 u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4025⟩,⟨(R Z615 u92 92),Z1659,Z2806,Z4135⟩,⟨Z906,(R u101 Z1934 101),Z3318,Z906⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),(R u37 Z2281 37),Z3903⟩,⟨(R Z480 u14 14),Z1500,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4045⟩,⟨(R u15 Z727 15),Z1756,Z2862,(R Z4159 u62 62)⟩,⟨(R u91 Z967 91),(R u101 Z1988 101),Z3496,(R u91 Z967 91)⟩⟩,⟨⟨(R u36 Z157 36),Z1200,Z2366,Z3929⟩,⟨Z512,(R u78 Z1545 78),(R Z2645 u123 123),Z4083⟩,⟨(R u15 Z785 15),(R Z1814 u100 100),Z2909,(R u15 Z785 15)⟩,⟨(R Z1036 u92 92),(R u36 Z2030 36),Z3601,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1076,Z2126,Z3703⟩,⟨(R Z296 u69 69),Z1230,(R u63 (R u15 Z2401 15) 63),Z4004⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2769,Z4119⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1896 101),(R u63 Z3226 63),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1131 21),(R (R Z2219 u105 105) u123 123),Z3820⟩,⟨(R u1 Z420 1),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2483,Z4029⟩,⟨(R (R Z643 u5 5) u14 14),(R u37 (R u1 Z1678 1) 37),(R u63 Z2814 63),Z4141⟩,⟨Z922,Z1957,Z3323,Z922⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R u101 Z2304 101),Z3909⟩,⟨Z488,(R (R Z1525 u14 14) u62 62),Z2594,Z4066⟩,⟨(R u15 Z734 15),Z1765,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u15 Z734 15)⟩,⟨Z972,(R u101 Z2000 101),Z3506,Z972⟩⟩,⟨⟨(R u36 Z161 36),Z1205,(R u78 Z2370 78),Z3933⟩,⟨(R u15 Z519 15),(R u15 Z1556 15),Z2680,Z4087⟩,⟨Z795,(R u36 Z1831 36),(R u57 Z2925 57),Z795⟩,⟨(R Z1040 u92 92),Z2046,Z3613,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1081 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3747⟩,⟨Z336,(R Z1256 u27 27),(R (R Z2432 u79 79) u127 127),(R Z4013 u62 62)⟩,⟨Z596,Z1640,Z2791,Z4125⟩,⟨Z894,Z1905,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z894⟩⟩,⟨⟨Z88,(R u21 Z1142 21),Z2253,Z3825⟩,⟨Z459,(R u21 Z1449 21),Z2487,Z4036⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1723 36),(R u63 Z2826 63),(R Z4146 u62 62)⟩,⟨Z932,(R u37 Z1969 37),Z3352,Z932⟩⟩,⟨⟨Z141,Z1190,Z2330,Z3914⟩,⟨(R u78 Z496 78),(R u78 Z1536 78),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4071⟩,⟨(R (R u15 Z747 15) u143 143),(R u36 Z1773 36),Z2888,(R (R u15 Z747 15) u143 143)⟩,⟨Z989,(R u36 Z2018 36),Z3522,Z989⟩⟩,⟨⟨Z175,Z1217,(R u78 Z2375 78),(R Z3938 u62 62)⟩,⟨(R u91 Z541 91),(R u63 (R u15 Z1563 15) 63),(R (R Z2698 u100 100) u124 124),Z4092⟩,⟨(R u78 Z815 78),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z815 78)⟩,⟨(R u21 Z1050 21),Z2057,Z3644,(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1064 85),(R u57 Z2070 57),Z3665⟩,⟨(R Z190 u100 100),Z1223,(R u63 Z2390 63),Z3991⟩,⟨(R u91 Z554 91),(R (R Z1603 u79 79) u127 127),(R u37 (R u21 Z2719 21) 37),(R Z4099 u62 62)⟩,⟨Z820,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2981 121) 122),Z820⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1108 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3810⟩,⟨Z404,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2450,Z4021⟩,⟨(R Z612 u92 92),Z1656,Z2797,(R Z4131 u62 62)⟩,⟨Z901,(R u37 Z1911 37),(R (R Z3311 u124 124) u127 127),Z901⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1159 85),(R (R Z2275 u100 100) u124 124),Z3899⟩,⟨Z474,(R u85 Z1475 85),Z2551,Z4042⟩,⟨(R u78 Z721 78),Z1729,(R Z2856 u127 127),Z4154⟩,⟨Z955,(R Z1983 u167 167),Z3488,Z955⟩⟩,⟨⟨(R u36 Z154 36),Z1196,Z2358,Z3925⟩,⟨(R u78 Z502 78),Z1541,(R (R Z2641 u113 113) u123 123),(R Z4077 u62 62)⟩,⟨(R u15 Z782 15),Z1808,Z2906,(R u15 Z782 15)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2025,Z3551,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1069 85),Z2086,Z3689⟩,⟨(R u78 Z288 78),Z1227,(R u15 Z2395 15),Z4000⟩,⟨Z566,Z1620,Z2753,Z4116⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),(R u63 (R u57 Z3118 57) 63),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1128,Z2214,Z3816⟩,⟨(R u1 Z414 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4026⟩,⟨(R Z616 u92 92),(R u37 (R u1 Z1666 1) 37),(R u63 Z2811 63),Z4136⟩,⟨Z908,(R u101 Z1937 101),Z3319,Z908⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1169 85),(R u37 Z2284 37),Z3905⟩,⟨(R Z481 u14 14),Z1501,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4046⟩,⟨(R u15 Z728 15),(R Z1759 u100 100),Z2863,(R Z4163 u62 62)⟩,⟨Z969,(R u101 Z1995 101),Z3500,Z969⟩⟩,⟨⟨Z158,Z1201,Z2367,Z3930⟩,⟨(R u15 Z513 15),(R u78 Z1546 78),(R (R Z2646 u113 113) u123 123),Z4084⟩,⟨(R u15 Z786 15),(R u36 Z1819 36),Z2911,(R u15 Z786 15)⟩,⟨(R Z1037 u92 92),Z2031,Z3602,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1077 21),Z2135,Z3742⟩,⟨Z300,Z1231,(R u63 (R u15 Z2402 15) 63),Z4007⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2777 u62 62),Z4120⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1132 21),(R (R Z2220 u105 105) u123 123),Z3821⟩,⟨(R u65 Z434 65),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2484,Z4030⟩,⟨(R u78 Z650 78),(R u101 (R u65 Z1692 65) 101),(R u63 Z2815 63),Z4142⟩,⟨Z923,(R u37 Z1959 37),Z3325,Z923⟩⟩,⟨⟨(R u65 Z128 65),Z1187,(R u101 Z2317 101),Z3910⟩,⟨Z489,Z1527,Z2606,Z4068⟩,⟨(R u15 Z736 15),(R u36 Z1770 36),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u15 Z736 15)⟩,⟨(R u91 Z980 91),Z2011,Z3517,(R u91 Z980 91)⟩⟩,⟨⟨Z162,Z1206,(R u78 Z2371 78),Z3934⟩,⟨Z521,(R u63 Z1557 63),Z2686,Z4088⟩,⟨Z796,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u57 Z2926 57),Z796⟩,⟨(R Z1041 u92 92),Z2051,Z3632,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1083 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3749⟩,⟨(R (R Z352 u69 69) u79 79),Z1288,Z2435,(R Z4014 u62 62)⟩,⟨Z600,Z1641,Z2792,Z4126⟩,⟨Z896,(R u37 Z1906 37),Z3304,Z896⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1144 21),Z2256,Z3854⟩,⟨Z462,(R u21 Z1456 21),(R u57 Z2490 57),Z4037⟩,⟨(R u78 Z700 78),(R u36 Z1724 36),Z2829,Z4148⟩,⟨Z934,(R u37 Z1970 37),Z3385,Z934⟩⟩,⟨⟨(R u36 Z148 36),Z1191,Z2340,(R Z3916 u62 62)⟩,⟨(R u78 Z497 78),Z1537,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4072⟩,⟨(R (R u15 Z748 15) u143 143),(R u36 Z1774 36),Z2897,(R (R u15 Z748 15) u143 143)⟩,⟨Z1001,Z2019,Z3524,Z1001⟩⟩,⟨⟨Z178,Z1219,Z2382,Z3982⟩,⟨Z542,(R u63 (R u15 Z1569 15) 63),(R (R Z2699 u100 100) u124 124),Z4093⟩,⟨(R u78 Z816 78),(R u37 Z1873 37),(R u122 (R u121 Z2977 121) 122),(R u78 Z816 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2058 u100 100),Z3645,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1065 85),(R u57 Z2074 57),Z3666⟩,⟨(R u78 Z284 78),Z1224,(R u15 Z2391 15),Z3995⟩,⟨(R u91 Z558 91),Z1606,(R u37 (R u21 Z2720 21) 37),(R Z4100 u62 62)⟩,⟨Z821,(R u101 Z1889 101),(R u122 (R u121 Z2982 121) 122),Z821⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1110 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3811⟩,⟨Z405,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4023⟩,⟨Z613,(R Z1657 u92 92),Z2799,Z4133⟩,⟨Z903,(R u37 Z1913 37),(R (R Z3315 u124 124) u127 127),Z903⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1166 85),Z2276,Z3900⟩,⟨Z475,(R u85 Z1481 85),Z2560,Z4043⟩,⟨(R u78 Z722 78),Z1732,(R Z2858 u127 127),Z4155⟩,⟨(R Z957 u27 27),(R u101 Z1985 101),Z3491,(R Z957 u27 27)⟩⟩,⟨⟨Z155,Z1197,(R u78 Z2359 78),Z3926⟩,⟨(R u78 Z503 78),(R u78 Z1542 78),(R (R Z2642 u113 113) u123 123),Z4081⟩,⟨(R u15 Z783 15),Z1811,Z2907,(R u15 Z783 15)⟩,⟨Z1022,(R u36 Z2028 36),Z3557,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1073 85),Z2117,Z3694⟩,⟨(R u78 Z290 78),Z1228,(R u63 (R u15 Z2398 15) 63),Z4001⟩,⟨Z576,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2765,Z4117⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),(R u122 Z3197 122),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1129,(R (R Z2217 u105 105) u123 123),Z3817⟩,⟨(R u1 Z415 1),(R (R Z1335 u89 89) u92 92),Z2478,Z4027⟩,⟨(R Z617 u92 92),(R u37 (R u1 Z1672 1) 37),Z2812,Z4137⟩,⟨Z920,(R u101 Z1938 101),Z3321,Z920⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),(R u37 Z2287 37),Z3907⟩,⟨(R Z484 u14 14),Z1511,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4048 u62 62)⟩,⟨(R u15 Z730 15),(R Z1760 u100 100),Z2869,(R u15 Z730 15)⟩,⟨(R u91 Z970 91),(R u101 Z1996 101),Z3501,(R u91 Z970 91)⟩⟩,⟨⟨(R u36 Z159 36),Z1202,(R u78 Z2368 78),Z3931⟩,⟨Z516,Z1548,Z2674,Z4085⟩,⟨(R u15 Z787 15),(R u36 Z1822 36),(R u57 Z2923 57),(R u15 Z787 15)⟩,⟨Z1038,Z2035,Z3603,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1078 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3745⟩,⟨(R Z323 u5 5),(R u57 Z1242 57),Z2409,Z4008⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1634,(R Z2778 u62 62),(R Z4122 u62 62)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1901 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R (R Z2222 u105 105) u123 123),Z3823⟩,⟨(R u65 Z443 65),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2485,(R Z4032 u62 62)⟩,⟨(R u78 Z651 78),(R u101 (R u65 Z1698 65) 101),(R u63 Z2823 63),Z4143⟩,⟨Z925,(R u37 Z1960 37),Z3327,Z925⟩⟩,⟨⟨(R u65 Z129 65),Z1188,(R (R Z2325 u105 105) u125 125),Z3911⟩,⟨(R u78 Z491 78),(R u78 Z1529 78),Z2610,Z4069⟩,⟨(R u15 Z743 15),(R u36 Z1771 36),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u15 Z743 15)⟩,⟨(R u91 Z982 91),(R u36 Z2016 36),Z3519,(R u91 Z982 91)⟩⟩,⟨⟨Z172,Z1213,(R u78 Z2373 78),Z3935⟩,⟨(R u15 Z525 15),(R u15 Z1561 15),(R (R Z2694 u100 100) u124 124),Z4089⟩,⟨Z797,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u57 Z2927 57),Z797⟩,⟨(R u21 Z1044 21),Z2052,Z3639,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1085 21),(R Z2165 u105 105),Z3756⟩,⟨Z400,Z1293,Z2437,Z4017⟩,⟨Z604,(R Z1653 u92 92),Z2793,Z4127⟩,⟨Z897,(R u37 Z1907 37),Z3305,Z897⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),Z2262,Z3866⟩,⟨Z463,(R u21 Z1458 21),Z2511,Z4039⟩,⟨(R u78 Z714 78),(R u36 Z1726 36),Z2838,Z4149⟩,⟨Z936,(R u37 Z1971 37),Z3412,Z936⟩⟩,⟨⟨Z149,Z1193,(R (R Z2353 u14 14) u62 62),Z3921⟩,⟨(R u78 Z498 78),(R u78 Z1538 78),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4073⟩,⟨(R (R u15 Z749 15) u143 143),(R u36 Z1775 36),Z2902,(R (R u15 Z749 15) u143 143)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z2022 36),Z3525,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z179,Z1220,(R u63 Z2385 63),Z3984⟩,⟨(R u91 Z546 91),(R u63 (R u15 Z1573 15) 63),Z2700,Z4094⟩,⟨(R u78 Z817 78),(R u37 Z1874 37),(R u122 (R u121 Z2978 121) 122),(R u78 Z817 78)⟩,⟨(R u85 Z1060 85),(R Z2059 u100 100),Z3651,(R u85 Z1060 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
