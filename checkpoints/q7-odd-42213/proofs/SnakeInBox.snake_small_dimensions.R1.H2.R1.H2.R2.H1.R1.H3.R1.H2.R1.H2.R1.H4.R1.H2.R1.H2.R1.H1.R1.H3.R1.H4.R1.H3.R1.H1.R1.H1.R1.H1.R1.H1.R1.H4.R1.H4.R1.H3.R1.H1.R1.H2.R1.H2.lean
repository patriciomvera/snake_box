import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2751177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455917625396) (lf 57349) (lf 57349)) (lf 12684992653) (lf 6107619411) (lf 16712114357)) (node (node (lf 1384585) (lf 16913358972) (lf 1384585) (lf 1384585)) (lf 9002857884217955877012) (lf 139103053766869) (lf 141304358756543)) (node (lf 12349243528) (lf 4026925088) (lf 59930162520101) (lf 3195179)) (node (lf 3154452519) (lf 1925327) (lf 16980484301) (lf 3309947))) (node (node (node (lf 1335443) (lf 876611) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 414377900465750036) (lf 1153058410315284664)) (node (lf 927837190414786694) (lf 1531963) (lf 69825498701915) (lf 17249018081)) (node (lf 120956615032972) (lf 15369609413) (lf 1099008066820014244) (lf 3211591)) (node (lf 26940786663461) (lf 14832738501) (lf 16040911023) (lf 139647641436176))) (node (node (node (lf 13221798021) (lf 136353669906516) (lf 13221798021) (lf 13221798021)) (lf 97318524493969) (lf 1108007568553951430) (lf 17114816731)) (node (lf 12013756563) (lf 68723570860085) (lf 140202833862863) (lf 3244303)) (node (lf 319523) (lf 14430101703) (lf 1108016365720846534) (lf 3178845)) (node (lf 828759099802173604) (lf 4058707078566841466894) (lf 140753462198480) (lf 15302156388))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 837768498751226002) (lf 14967070875) (lf 139104664527037)) (node (lf 1482901) (lf 8523341883) (lf 53332622835744) (lf 3178785)) (node (lf 88255274378863047984037892) (lf 114362498449544) (lf 893035) (lf 3211625)) (node (lf 1925307) (lf 1712335) (lf 2007251) (lf 116559507521576)))) (node (node (node (node (lf 155655) (lf 138550545711156) (lf 155655) (lf 155655)) (lf 3288719399) (lf 14698586323) (lf 16443547861)) (node (node (lf 13758505101) (lf 139654620758136) (lf 13758505101) (lf 13758505101)) (lf 3422871575) (lf 139103322218709) (lf 9445881521099197104318)) (node (lf 155037179535378) (lf 680003) (lf 59930162274341) (lf 3326251)) (node (lf 6912548903) (lf 1679437) (lf 139104127590573) (lf 92368640737296))) (node (node (node (lf 1409359877) (lf 16643981379) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 1098999269653364884) (lf 140754200461496)) (node (lf 936828446616682632) (lf 4228341787) (lf 69825364451415) (lf 3195139)) (node (lf 120958896734348) (lf 15369543813) (lf 61029808365639) (lf 3342663)) (node (lf 468400752277372964) (lf 14832738445) (lf 140203773452495) (lf 12080930868))) (node (node (node (lf 2617319431) (lf 125358687682646) (lf 2617319431) (lf 2617319431)) (lf 11879686289) (lf 135254830145734) (lf 2072701)) (node (lf 46732801122323) (lf 68723570810925) (lf 14967070935) (lf 3293461)) (node (lf 1368227) (lf 14430036103) (lf 1108016365720617126) (lf 3211615)) (node (lf 828759099802157192) (lf 14966972615) (lf 140753461969072) (lf 1925155))) (node (node (node (lf 9731907719) (lf 15772450916) (lf 9731907719) (lf 9731907719)) (lf 32988906012708) (lf 53332555817045) (lf 9445872513900345000124)) (node (lf 14295670933) (lf 8523341883) (lf 123709958095056) (lf 3293473)) (node (lf 99517145063557) (lf 647245) (lf 1941739) (lf 3309933)) (node (lf 4094042157) (lf 15101206733) (lf 2023635) (lf 126455112319016)))) (node (node (node (node (lf 548883) (lf 14362001475) (lf 548883) (lf 548883)) (lf 3154436111) (lf 14698569875) (lf 16712130791)) (node (lf 918828891648401540) (lf 3355754518) (lf 16980386013) (lf 17249067261)) (node (lf 1794203) (lf 1728707) (lf 486444291670442020) (lf 3309885)) (node (lf 88859811084653856798556166) (lf 6241755205) (lf 1957999) (lf 116557896908816))) (node (node (node (lf 4630683653) (lf 17046683715) (lf 4630683653) (lf 4630683653)) (lf 3288719401) (lf 1761367) (lf 8389615675)) (node (lf 1543675923) (lf 12685107355) (lf 12913288357932668993614) (lf 3293443)) (node (lf 14899429518) (lf 125908377182341) (lf 495453140528414790) (lf 3260747)) (node (lf 97318121824421) (lf 6376005711) (lf 17248936173) (lf 1597603))) (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 434227) (lf 6241869907) (lf 68727664902236)) (node (lf 10182981059645083369476) (lf 16980091067) (lf 17114587351) (lf 3277079)) (node (lf 29140078370853) (lf 127008023044231) (lf 66527500754985) (lf 3318163)) (node (lf 1433773) (lf 14966972559) (lf 1007667) (lf 16644333688))) (node (node (node (lf 11342520455) (lf 15435915366) (lf 11342520455) (lf 11342520455)) (lf 103915996995749) (lf 68725987057749) (lf 2089087)) (node (lf 117110136283269) (lf 139650796044462) (lf 140752589652176) (lf 3227941)) (node (lf 125906229502117) (lf 876623) (lf 1941613) (lf 3285391)) (node (lf 7315234853) (lf 14027432081) (lf 2056371) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 15301640259) (lf 1597573) (lf 1597573)) (lf 4058562945784431820814) (lf 51132995510293) (lf 16577781975)) (node (lf 13892722831) (lf 136901614280873) (lf 16980353229) (lf 17249067233)) (node (lf 14698373275) (lf 55531042021381) (lf 1099008066820260004) (lf 3260741)) (node (lf 127005338427527) (lf 6241755149) (lf 13503516619794991923246) (lf 126453501706256))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 26941055115281) (lf 51682885648406) (lf 114248139091603012690067514)) (node (lf 1812127763) (lf 9224227824150620029082) (lf 15101321435) (lf 3178761)) (node (lf 6509830161) (lf 56630151012359) (lf 495452590436827174) (lf 3293521)) (node (lf 101716168335497) (lf 5302181903) (lf 16040730801) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 126458870415456) (lf 11208351879) (lf 11208351879)) (lf 417811) (lf 4501428942933745877018) (lf 139105067180253)) (node (lf 12147925139) (lf 16980091053) (lf 53332690051105) (lf 3195163)) (node (lf 55528088969221) (lf 14027382921) (lf 1621353597059760168) (lf 3228003)) (node (lf 1433763) (lf 53331750412305) (lf 67076786634802) (lf 17046986878))) (node (node (node (lf 1122437) (lf 139653412798566) (lf 1122437) (lf 1122437)) (lf 6936804533563976614036) (lf 12839492374438441861196) (lf 69827176415294)) (node (lf 12416360585) (lf 4094042145) (lf 15504023779) (lf 3211559)) (node (lf 8412490009117514285188) (lf 1679555) (lf 13429788191944845393964) (lf 3187075)) (node (lf 15906250925) (lf 1728595) (lf 9224480056518695862450) (lf 116560312827956))))) (node (node (node (node (node (lf 155653) (lf 12080472116) (lf 155653) (lf 155653)) (lf 15906349229) (lf 5839151123) (lf 16980549861)) (node (node (lf 9731940485) (lf 17046683755) (lf 9731940485) (lf 9731940485)) (lf 9002857885867424645268) (lf 14832853205) (lf 9445881521099734106334)) (node (lf 1507464) (lf 1597507) (lf 55531981545509) (lf 3244331)) (node (lf 25841275035655) (lf 1794243) (lf 16980484269) (lf 3342715))) (node (node (node (lf 1597587) (lf 1925187) (lf 1597587) (lf 1597587)) (lf 11745419407) (lf 50583239688212) (lf 1153058410315284664)) (node (lf 1187857) (lf 4228358203) (lf 53332690001999) (lf 1157564759124410592)) (node (lf 120958896783508) (lf 13758931077) (lf 1892455) (lf 3227975)) (node (lf 57727112241189) (lf 15906480325) (lf 17114718415) (lf 11274616867))) (node (node (node (lf 7231862348606289805445) (lf 138552693194836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702697) (lf 122060220809414) (lf 17114816699)) (node (lf 14161240211) (lf 4094074925) (lf 15101321423) (lf 3178773)) (node (lf 417827) (lf 15503843527) (lf 1108016365720846502) (lf 3244381)) (node (lf 792726454291169416) (lf 14027448519) (lf 140753462198448) (lf 15435874339))) (node (node (node (lf 22541129293829) (lf 139653010145376) (lf 22541129293829) (lf 22541129293829)) (lf 1482805) (lf 14698569883) (lf 139104127525053)) (node (lf 1745045) (lf 516143) (lf 53332488618016) (lf 3211553)) (node (lf 88255274414894044026257412) (lf 13289160840) (lf 909419) (lf 3342697)) (node (lf 1053944579064430754) (lf 14027448465) (lf 2007219) (lf 117659019165736)))) (node (node (node (node (lf 286727) (lf 139650057355316) (lf 286727) (lf 286727)) (lf 4228259887) (lf 14295916691) (lf 16443547829)) (node (node (lf 11610988677) (lf 139654889193596) (lf 11610988677) (lf 11610988677)) (lf 4228177943) (lf 15101305045) (lf 9445881518900173848766)) (node (lf 155037179789339) (lf 811075) (lf 486445941139456068) (lf 3178801)) (node (lf 56627600613383) (lf 5436448837) (lf 130307497500845) (lf 98965710602256))) (node (node (node (lf 2483101701) (lf 16644595832) (lf 2483101701) (lf 2483101701)) (lf 16040452239) (lf 1098995421161226388) (lf 2056315)) (node (lf 936845489248256140) (lf 8254906427) (lf 69825364418639) (lf 3227907)) (node (lf 12819062927) (lf 125908377247941) (lf 61029808365607) (lf 3162443)) (node (lf 468396903785332744) (lf 8707854109071898083468) (lf 140203773452463) (lf 548899))) (node (node (node (lf 4764803079) (lf 126458199326806) (lf 4764803079) (lf 4764803079)) (lf 11879653521) (lf 1108007568553951430) (lf 68727732019293)) (node (lf 46732801122309) (lf 11658900734477227950124) (lf 17114587355) (lf 3326229)) (node (lf 1466531) (lf 15503777927) (lf 9076870067985174806694) (lf 3244383)) (node (lf 385059) (lf 16040714439) (lf 140753327751344) (lf 1335403))) (node (node (node (lf 9731907719) (lf 136354743648356) (lf 9731907719) (lf 9731907719)) (lf 32988906012692) (lf 68725987057755) (lf 9445872513899808129212)) (node (lf 12147925125) (lf 8523341871) (lf 140752589668572) (lf 3326241)) (node (lf 125906229469349) (lf 745549) (lf 1958123) (lf 3342701)) (node (lf 7315267629) (lf 1712333) (lf 2023603) (lf 11275165736)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362894422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 8043744303020015894674) (lf 16712130775)) (node (lf 1216014783430647814) (lf 4161060886) (lf 139103053717709) (lf 141304359002337)) (node (lf 14698111123) (lf 1859779) (lf 486445941139210276) (lf 3350935)) (node (lf 96218610196615) (lf 7315497029) (lf 69826438291535) (lf 117657408552976))) (node (node (node (lf 4630814725) (lf 17047249022) (lf 4630814725) (lf 4630814725)) (lf 26941189333009) (lf 52232641470487) (lf 8523833435)) (node (lf 1812111379) (lf 12819325083) (lf 12913288357382577635406) (lf 3318163)) (node (lf 14899724442) (lf 8412670172895966150788) (lf 495453140528414758) (lf 3293515)) (node (lf 101716168335525) (lf 7449747535) (lf 16040960209) (lf 14227767331))) (node (node (node (lf 9597689991) (lf 138552827412566) (lf 9597689991) (lf 9597689991)) (lf 3959857203) (lf 8255152219) (lf 68727664902204)) (node (lf 1220755) (lf 12685058221) (lf 17114587343) (lf 3293463)) (node (lf 55528357437477) (lf 8486466157489704943750) (lf 66527500738601) (lf 3342687)) (node (lf 1417379) (lf 16040714383) (lf 811091) (lf 16912449571))) (node (node (node (lf 9731907717) (lf 15772467302) (lf 9731907717) (lf 9731907717)) (lf 103916265447589) (lf 68725987057741) (lf 69827243532351)) (node (lf 5838659603) (lf 4228358193) (lf 1859683) (lf 3260709)) (node (lf 125905692565637) (lf 876635) (lf 68726792429645) (lf 3309935)) (node (lf 7315365933) (lf 1843409) (lf 1859795) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 50583239802948) (lf 2039929)) (node (lf 11745222791) (lf 16711622837) (lf 9298167940976811344076) (lf 17249050873)) (node (lf 10403094669) (lf 11953868503918561476612) (lf 1062975421309026468) (lf 3293509)) (node (lf 783718705347707014) (lf 14027432133) (lf 13503584176538449985582) (lf 15771762704))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 3288702993) (lf 47834259308566) (lf 17114833147)) (node (lf 3422740499) (lf 1548349) (lf 123710025162959) (lf 3211529)) (node (lf 158336117121040) (lf 56630687883271) (lf 131407143526599) (lf 3342673)) (node (lf 101716705222821) (lf 7449862223) (lf 17248919761) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 15033262176) (lf 13355835527) (lf 13355835527)) (lf 12550840499) (lf 14967087323) (lf 141304224719069)) (node (lf 14295408787) (lf 1135011022429913260) (lf 53332689952801) (lf 3244315)) (node (lf 29140078338053) (lf 14027366537) (lf 1621361843598311464) (lf 3309923)) (node (lf 1532079) (lf 53331750395921) (lf 2023669) (lf 98967321215016))) (node (node (node (lf 11342585993) (lf 16643981419) (lf 11342585993) (lf 11342585993)) (lf 9002857885867424759972) (lf 123709890978005) (lf 69826371108926)) (node (lf 12349243528) (lf 4161241136) (lf 1876069) (lf 3227943)) (node (lf 8412526037914533249156) (lf 1794253) (lf 16980484325) (lf 3195259)) (node (lf 12684992677) (lf 5839167571) (lf 16980582645) (lf 117659824472116))))) (node (node (node (node (node (lf 286725) (lf 15772057652) (lf 286725) (lf 286725)) (lf 15906218125) (lf 102157552558725185994768402) (lf 16980549845)) (node (node (lf 112709673787525) (lf 17047576702) (lf 112709673787525) (lf 112709673787525)) (lf 4228276263) (lf 16980353243) (lf 9445881521099734106302)) (node (lf 12349243528) (lf 565315) (lf 59930430971973) (lf 3260715)) (node (lf 56628003282983) (lf 1925339) (lf 15906480301) (lf 9663963152))) (node (node (node (lf 873787397950718084) (lf 1597547) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 1098999269653364932) (lf 136905708437688)) (node (lf 2951695233922430500872) (lf 4094124083) (lf 69825498701911) (lf 3162371)) (node (lf 120958896783500) (lf 15369674949) (lf 61029942616135) (lf 3260743)) (node (lf 57727649128485) (lf 13758931085) (lf 17114718383) (lf 11275624488))) (node (node (node (lf 1105927) (lf 139652204838996) (lf 1105927) (lf 1105927)) (lf 11879702673) (lf 135254830145746) (lf 16846119099)) (node (lf 945853788618653843) (lf 8389107765) (lf 17114603743) (lf 3227925)) (node (lf 811043) (lf 13893165191) (lf 1071983720075411622) (lf 3277149)) (node (lf 828755251310133384) (lf 14966989007) (lf 130857723101360) (lf 15436374118))) (node (node (node (lf 1188959098322862084) (lf 126459138850916) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 29140480991253) (lf 9224371956933029675162) (lf 9445872513900345131228)) (node (lf 12147925125) (lf 1040447) (lf 141302345490653) (lf 3244321)) (node (lf 99517413531813) (lf 13960265864) (lf 876643) (lf 3178861)) (node (lf 1417261) (lf 15101206735) (lf 2056439) (lf 123156577386536)))) (node (node (node (node (lf 548871) (lf 14227767363) (lf 548871) (lf 548871)) (lf 7449485359) (lf 14698602707) (lf 16443416757)) (node (lf 13758472325) (lf 4161159206) (lf 139103322218701) (lf 9408965512754617893054)) (node (lf 1269907) (lf 1614019) (lf 486445941139456036) (lf 3211569)) (node (lf 6912598055) (lf 6241787981) (lf 139104127393965) (lf 9664225296))) (node (node (node (lf 4630585349) (lf 16912449603) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 9003002017000365523092) (lf 8523849851)) (node (lf 936845489248256136) (lf 4501284810151336230938) (lf 12913153249393756520526) (lf 3252619)) (node (lf 14966546575) (lf 117111747289221) (lf 56631493189671) (lf 3195211)) (node (lf 468400752277372936) (lf 1695823) (lf 140203773255855) (lf 1597475))) (node (node (node (lf 2617434119) (lf 14362173526) (lf 2617434119) (lf 2617434119)) (lf 797232803100295312) (lf 1794139) (lf 68727731888189)) (node (lf 1243022085866012676) (lf 12685107381) (lf 140202699579599) (lf 3211543)) (node (lf 1859747) (lf 127008023109831) (lf 66527500755045) (lf 3277151)) (node (lf 483375) (lf 13893165199) (lf 1007715) (lf 1925283))) (node (node (node (lf 11342520455) (lf 138553766936676) (lf 11342520455) (lf 11342520455)) (lf 29140413874196) (lf 68725718605909) (lf 9335178535360133824700)) (node (lf 14295408773) (lf 17114325179) (lf 1153045214564942032) (lf 3178789)) (node (lf 125905424130181) (lf 647235) (lf 1925347) (lf 3211631)) (node (lf 4094009381) (lf 14027432081) (lf 2056419) (lf 15771959336)))) (node (node (node (node (lf 1106053) (lf 15033172035) (lf 1106053) (lf 1106053)) (lf 4228243471) (lf 1744981) (lf 17114783975)) (node (lf 9731956871) (lf 34088216215574) (lf 14832804045) (lf 17249067257)) (node (lf 14698373275) (lf 1613893) (lf 125909316706469) (lf 3178821)) (node (lf 127005338443943) (lf 5167947789) (lf 69826438291503) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 117661971955796) (lf 11074084997) (lf 11074084997)) (lf 3288719377) (lf 52232641372183) (lf 8523833403)) (node (lf 3422724115) (lf 12550824091) (lf 123710025195735) (lf 3326211)) (node (lf 122058542629006) (lf 1630279) (lf 468430992672604198) (lf 3342667)) (node (lf 101716705222823) (lf 6375989319) (lf 17248936145) (lf 14228414548))) (node (node (node (lf 11208302727) (lf 139652339056726) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 6376087635) (lf 68727664771132)) (node (lf 12147925139) (lf 139100905971885) (lf 9371954918371161194702) (lf 3326231)) (node (lf 29139809902597) (lf 14027382981) (lf 1621361843598311524) (lf 3162467)) (node (lf 1532077) (lf 8781650092566125265038) (lf 811059) (lf 16912769148))) (node (node (node (lf 9731907717) (lf 136354877866086) (lf 9731907717) (lf 9731907717)) (lf 103916265447573) (lf 68725718556749) (lf 69827176546398)) (node (lf 5838659591) (lf 4228358177) (lf 6913040483) (lf 3309861)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 68726792429613) (lf 3342703)) (node (lf 11879686309) (lf 1712273) (lf 1859763) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 50583239802900) (lf 141303956283577)) (node (lf 13892706439) (lf 16711622825) (lf 1826911) (lf 141304224751841)) (node (lf 14832328853) (lf 11953940561512599404548) (lf 1099004218327990436) (lf 3342661)) (node (lf 1035923583015338118) (lf 14832771277) (lf 17114718439) (lf 136349106503696))) (node (node (node (lf 11074183301) (lf 14227955796) (lf 11074183301) (lf 11074183301)) (lf 3288670225) (lf 51682885550102) (lf 16980599003)) (node (lf 3025491222364862709779) (lf 4094124085) (lf 140202833862871) (lf 3227913)) (node (lf 1335331) (lf 12027664488512300269574) (lf 127008828350631) (lf 3162451)) (node (lf 97318121808009) (lf 6375989263) (lf 17248919729) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 15772418144) (lf 13356032135) (lf 13356032135)) (lf 12148170899) (lf 14832853147) (lf 141304224719037)) (node (lf 117110136283283) (lf 1564735) (lf 53332622934096) (lf 3293467)) (node (lf 55528894341157) (lf 13960265924) (lf 1621361843598295080) (lf 3342691)) (node (lf 1925295) (lf 1513254010252525584) (lf 2056437) (lf 11274838056))) (node (node (node (lf 1187977) (lf 16644923512) (lf 1187977) (lf 1187977)) (lf 9002857885867424759956) (lf 139103322218715) (lf 572024230268092478)) (node (lf 1212552) (lf 4161241120) (lf 57731139264549) (lf 3309863)) (node (lf 8412526040113556504708) (lf 1695939) (lf 15906676941) (lf 3219847)) (node (lf 11611185293) (lf 6107603027) (lf 16712114405) (lf 123157382692916))))) (node (node (node (node (node (lf 548869) (lf 136351522422836) (lf 548869) (lf 548869)) (lf 1433647) (lf 14430150867) (lf 16980549813)) (node (node (lf 11611021453) (lf 138555109113976) (lf 11611021453) (lf 11611021453)) (lf 4228276247) (lf 123709890928845) (lf 9445881521099733975230)) (node (lf 155035032051730) (lf 581699) (lf 57731139018789) (lf 3309867)) (node (lf 2751782919) (lf 1053962173398220994) (lf 139104127590605) (lf 10939924496))) (node (node (node (lf 1089541) (lf 1925315) (lf 1089541) (lf 1089541)) (lf 12819226767) (lf 990909030104334484) (lf 140754200477880)) (node (lf 792713258540826760) (lf 8254890043) (lf 69825498701903) (lf 3187075)) (node (lf 990895282450497676) (lf 14295801989) (lf 57731273252903) (lf 3293511)) (node (lf 216195324652584968) (lf 15906611405) (lf 16040714415) (lf 12080021539))) (node (node (node (lf 1543577607) (lf 123159664394326) (lf 1543577607) (lf 1543577607)) (lf 11879686313) (lf 135254360342726) (lf 9372081034554964132026)) (node (lf 1220629) (lf 8389107757) (lf 140202699612375) (lf 3277077)) (node (lf 1351843) (lf 15503909063) (lf 1108012517094375590) (lf 3342685)) (node (lf 828759099802173576) (lf 16040730831) (lf 1153052362329948336) (lf 876579))) (node (node (node (lf 1188972292462395396) (lf 15301697636) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 33538661720085) (lf 1810525) (lf 9445872513900345131196)) (node (lf 14295408773) (lf 8523341871) (lf 1153045214564942032) (lf 3277089)) (node (lf 125905692598437) (lf 13960249480) (lf 1007723) (lf 3244397)) (node (lf 3288703013) (lf 14027448465) (lf 2023651) (lf 125355600674856)))) (node (node (node (node (lf 286739) (lf 14228676692) (lf 286739) (lf 286739)) (lf 4228243495) (lf 14430134419) (lf 17114800375)) (node (lf 13758734477) (lf 4161159190) (lf 15101305037) (lf 141304359002361)) (node (lf 1532059) (lf 1630403) (lf 468429893160960036) (lf 3277117)) (node (lf 6912532487) (lf 7315529805) (lf 9298226494919463764140) (lf 13087408144))) (node (node (node (lf 2483200005) (lf 16913031292) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 1098999269653250196) (lf 8389615707)) (node (lf 936845489248239752) (lf 12819341499) (lf 12913288357932669026382) (lf 3260675)) (node (lf 12751945870) (lf 125907840311429) (lf 61029808136231) (lf 3244363)) (node (lf 468400752277356552) (lf 5436465223) (lf 9372022478413690945710) (lf 1335363))) (node (node (node (lf 4764917767) (lf 15772336214) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 6376104027) (lf 68726792364093)) (node (lf 1243039678052057092) (lf 139100906021045) (lf 14967038159) (lf 3227927)) (node (lf 1351717) (lf 118211393151111) (lf 57731273498665) (lf 3293535)) (node (lf 10994736881380318609442) (lf 16040845519) (lf 1007699) (lf 16643981347))) (node (node (node (lf 1122439) (lf 139653278580836) (lf 1122439) (lf 1122439)) (lf 32988905898004) (lf 53332555767885) (lf 9445872510601273245884)) (node (lf 14295670933) (lf 17114325167) (lf 140752589668560) (lf 3195173)) (node (lf 99517413499013) (lf 745551) (lf 2056427) (lf 3244399)) (node (lf 3020201997) (lf 15101206733) (lf 2056403) (lf 136350717116456)))) (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 51132995624981) (lf 17114783959)) (node (lf 11745239183) (lf 12416622761) (lf 16980353237) (lf 141304358969569)) (node (lf 14698111123) (lf 55531042086981) (lf 1099008066820260036) (lf 3227973)) (node (lf 127004935774343) (lf 7315628109) (lf 13503584176538450182222) (lf 125353990062096))) (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (lf 3288703017) (lf 51682885648454) (lf 8255135803)) (node (lf 5570207763) (lf 16845856923) (lf 140202833862875) (lf 3350935)) (node (lf 14899724430) (lf 56630687948871) (lf 495453140528185382) (lf 3178833)) (node (lf 97318121824393) (lf 7449731143) (lf 17248936113) (lf 14362001443))) (node (node (node (lf 13355786375) (lf 125359358771296) (lf 13355786375) (lf 13355786375)) (lf 483379) (lf 8255168603) (lf 68726725247036)) (node (lf 14295408787) (lf 16980091061) (lf 1843297) (lf 3162395)) (node (lf 55528894308389) (lf 13356277897) (lf 13282196222757368004648) (lf 3195235)) (node (lf 1925293) (lf 1712209) (lf 679987) (lf 17046683683))) (node (node (node (lf 11342520453) (lf 138553901154406) (lf 11342520453) (lf 11342520453)) (lf 103915996881045) (lf 12839366271999406669900) (lf 69827176546366)) (node (lf 1252047976952643590) (lf 4228259873) (lf 106993846205060452603936802) (lf 3326245)) (node (lf 6641602578041397330052) (lf 1695949) (lf 13429720636300764741676) (lf 3252619)) (node (lf 12685025453) (lf 15101206673) (lf 1728691) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 15436636262) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 46734747664404) (lf 140754200477940)) (node (lf 13892968591) (lf 136351858458792) (lf 53332690034775) (lf 17249050849)) (node (lf 103364428988556) (lf 14295867589) (lf 9003074083391570215076) (lf 3162439)) (node (lf 1384489) (lf 15906513101) (lf 16040911055) (lf 138548129792016))) (node (node (node (lf 13221666949) (lf 15772319828) (lf 13221666949) (lf 13221666949)) (lf 11215841098488869093392) (lf 122609976631495) (lf 16980598971)) (node (lf 10403094675) (lf 8389107771) (lf 15101321431) (lf 3326217)) (node (lf 303139) (lf 12027736546106338197510) (lf 131407143297191) (lf 3277139)) (node (lf 101716168319113) (lf 7449731087) (lf 17248690353) (lf 15301640227))) (node (node (node (lf 891803995215036551) (lf 136354475212896) (lf 891803995215036551) (lf 891803995215036551)) (lf 12550824083) (lf 16846151899) (lf 141304224653533)) (node (lf 1220741) (lf 516155) (lf 53332622934048) (lf 3326235)) (node (lf 55528894275589) (lf 114362498449544) (lf 1925227) (lf 3178857)) (node (lf 1532067) (lf 15101206735) (lf 2007267) (lf 13087604776))) (node (node (node (lf 11342585993) (lf 16912449643) (lf 11342585993) (lf 11342585993)) (lf 9002839869819446395028) (lf 15101305051) (lf 141304358985951)) (node (lf 1507476) (lf 4161142816) (lf 59930162520133) (lf 3162411)) (node (lf 1368103) (lf 1794255) (lf 15906676909) (lf 3277179)) (node (lf 15906218149) (lf 5704933395) (lf 16712114389) (lf 125356405981236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10da31cc5670c71 0xa0a446c3370946 0x5a413cc2790bc6 0x18b433c428381d6) (w 0x22461fd8438911f 0x224e0fd81fd023d 0x225632885cf0835 0x24244bc5cf0cf1)) (q (w 0x17743354899874a 0x1334220466b8cde 0x177c290466f8c2e 0x1744147451b8a36) (w 0xe1a44dc6790a43 0x10e244ec4c30972 0x1784213489f8bae 0x17bc2144427885e))) (q (q (w 0x2286128828e885f 0x1814451c63b0cc9 0x229e1fd841c914b 0x47a454c6170889) (w 0x1122455c10d01b2 0xd04221c4430bd2 0xc9c21548ad8976 0x8840ce40f181e2)) (q (w 0x17ec34788a2915f 0x20242bd87fe9147 0x22ce27a85309163 0x10da45ac0e90851) (w 0x169411648b787f6 0x18a42ed8626845b 0x22e63be872c8c53 0x1fba45dc5ff0c3d)))) (q (q (q (w 0x78a45ec2970536 0xd2402f48bf85de 0x23062bd851680bf 0x19d2461c347088d) (w 0x1092462c4370b9e 0xa7440348c7863e 0x199a464c8bd0fb6 0xd2422448cb8c76)) (q (w 0x22d2224c61709a2 0xd2422148cd8c1a 0x23461728678919f 0x1b62469c54d10ad) (w 0x17ac13e46d98efa 0x235e36680f691ab 0xa3246cc0e101f5 0x109a108c2150422))) (q (q (w 0xfcc2784215863e 0x2376128826c91b7 0x237e307861310a9 0x238630085fb1011) (w 0x19aa471c4d10885 0x1acc36948e58af6 0x17ec30288408d67 0x202c07488448da7)) (q (w 0x1c1c3a8873291cf 0x78a474c1cf06ea 0x17ec40348eb8b4a 0x97413e48ed8c0e) (w 0xee41df88c491df 0x23161a48024877f 0x1c260e786b70e11 0x10da478c4070851))))) (q (q (q (q (w 0x175428748f3912e 0xb5c303866891eb 0x23e616e82fe91ef 0x1fea454c4d11151) (w 0x1b3a47dc7e3052e 0x38c3fc46cf8eee 0x181421448fd81c2 0xd8c1cd836491ff)) (q (w 0x1b5635b86d49203 0x20ae3e8882b0049 0x19aa481c5e10cd1 0x241e24c89058b02) (w 0x1882484c349088d 0xc3c462490b8532 0x51c0a481c4918b 0x243e2b8866a921b))) (q (q (w 0x233a488c3fb083d 0x12fc2214913896a 0x245e3198678922b 0x107a48cc57b0b81) (w 0x1c1c0e7491b8bae 0x247626284ee8e0f 0x16ba48fc197038d 0xe841c349218796)) (q (w 0x13bc27883c908b6 0x44e08984649247 0x225c21c49258822 0x24a6128826a924f) (w 0x3f2495c4950429 0x19fc323492d80fa 0x117e0ee81db08be 0x1fe233fc62d0ca9)))) (q (q (q (w 0x1274468492f8536 0x24ce172828c9263 0x24d606f80d30049 0x135249bc0df0209) (w 0x4dc09783c908c2 0x1b0c3bc86fe9273 0x147249dc0cf039e 0x19142fc493d864a)) (q (w 0x24fe1f583668c8b 0x174432a4941863e 0x251616e828c9287 0x251e1ba88b90ed9) (w 0x174446849498b32 0x2536252894b9266 0x1aaa4a7c63b0d05 0x4c38189518eee))) (q (q (w 0x255616a81e292a7 0x25524abc4670859 0x25443974955859e 0x6aa4a8c3750026) (w 0x94413449598066 0x25763bb872e92b7 0x138a4afc4a5086d 0xb9417f49618272)) (q (w 0x444242846492c7 0x259e2c3851692cb 0xa324b4c5d50519 0xb640f1496b84a2) (w 0xacc178496d85a2 0x1ad2159c1370262 0x97406246b58d6e 0x14642de81c88d6f)))))) (q (q (q (q (q (w 0x142a4b7c29902d6 0x145a4b8c41b0ba6 0x23ba4b9c41b062a 0x55c0d448ef81b2) (w 0x1074059810692eb 0x25de31686508167 0x17024bcc2e512d5 0x25ee31686510ae2)) (q (w 0x1fea4bec2c504d5 0x16141c3497f868e 0xc3c2e485c30786 0x17240fc85c09303) (w 0x260e2e0858f03f3 0x261610d81b50335 0x11124c3c64303c5 0xf5c27149898992))) (q (q (w 0x242e300890a9317 0x18b44c6c2c50ca9 0x1ab43558012931f 0x1ab62fe85168d57) (w 0x170c2e4839f0b1d 0x264e08781329323 0x1dd24cac3fb12bd 0xe4c32849978e12)) (q (w 0x266e0ca81e29333 0x73a4a9c953039d 0x174432847038e06 0x267e2e6850a933b) (w 0x78a397c72f06e9 0x22124d0c2d3059a 0x173c32a49a38d2a 0x222a4d3c41b134b)))) (q (q (q (w 0x11924d4c6950d36 0x26ae32084cb0222 0x9824d6c1fb04f9 0x43c15c40c18182) (w 0x26be2c4851884c3 0x19e24d8c315083d 0x26d649989b38ba2 0x1a9635386a50025)) (q (w 0x17f4470815710d9 0x26de1fa80ac8d4f 0x25344dcc6951015 0x261e2b789869377) (w 0x26f632084cb0d19 0x106a4dfc49d09bd 0x18ec34249c1862a 0x26160a489849387))) (q (q (w 0x265a4e2c3fb0875 0x19e410b859905c2 0x94414849c78cea 0x10ec2eb82909393) (w 0x273625284de9397 0x24e24e7c2c50ca5 0x48a49cc28d05ba 0x5fc4bc49d1821a)) (q (w 0x275604380aa93a7 0x1b5a4ebc94304d5 0x92405546d78ef2 0x1f8c25287f293b3) (w 0x277608680c493b7 0x25fa4efc2ed0d19 0x2024347880b129a 0x1844312817f0536))))) (q (q (q (q (w 0x2384308861f11c2 0x278603980a892ff 0x26a24f1c5ff0c49 0x2b24f2c853132a) (w 0x125c21449e780f6 0x135c128893893d3 0x27ae08881229273 0x18444f6c69b0c3d)) (q (w 0x25fc4e989a893df 0x18a24bfc6110c3e 0x8840cd89d3853a 0x214c4ca888b0d0a) (w 0x17419a86110292 0x17fc42185dd0a7e 0x27c61a3897f0bf6 0x210c4f8834713c9))) (q (q (w 0xcd44bf85fb0bfe 0x24d649a80fe92ff 0x10724f2c9791089 0x11c432a49f1818e) (w 0xc3c30e893493e7 0x234230ec05d0292 0xa744f149358c5a 0xadc15a85f893eb)) (q (w 0x117e22f85f8856f 0x4bc09b80c1087e 0x5240bf893903b6 0x88411182630a7a) (w 0x18440a4829d0336 0x18744bf864900ba 0x10fe308861d0c4a 0x14f61ba88b90e91)))) (q (q (q (w 0x20c4f0461d8966 0x24e615882da9173 0x412321c64313bd 0x277e14e81058102) (w 0x10fa4f0c23d0601 0x1784454443f8d2a 0x27e6300862493ef 0x26ec3fd49fb8536)) (q (w 0xd1c21f817f0536 0xcd44ca89b89377 0x18444dd89e30ff2 0x10fe21f83470ff6) (w 0x10fa4dcc24b13cd 0x189a21fc61113f6 0x524313c19b053a 0x26ee21f805d0c22))) (q (q (w 0x26424f3c4a51269 0x187a4fec61f0bfa 0x27f24ffc6850bba 0x7440ee821b0c92) (w 0x18444bf843f1376 0x7444c8443f8a7e 0x26142fd85fd0336 0x2214314861f053a)) (q (w 0x884313497f8292 0x1740a4897f13fe 0x13a2313c53f0c22 0x1a84431497f897e) (w 0x109a4c8c627087e 0x1e41b349bb862a 0x189c34a899093fb 0x26462ea850c8c4f))))))) (q (q (q (q (q (q (w 0xe7c2e149ff84da 0x173433e4a018b92 0x25c056467d8a62 0x184427c85469407) (w 0x281e0438128940b 0x1102504c5ab03c5 0x111a505c40d096a 0x16544744a0d881e)) (q (w 0x174c29a4a0f8b26 0x284e1f484f09423 0x15c43334a15891a 0x1fdc402889c942f) (w 0x28661f284ee913b 0x24da50dc48f09e1 0xcd42a5493780f2 0x287e2fe8624943b))) (q (q (w 0x1a843144a218c22 0x289607082789447 0x1502508ca110875 0x43c0914a278b22) (w 0x28ae2bd86669453 0x4da516c0570a8d 0x3a42154a2f8136 0x177c2fa827a9463)) (q (w 0x28d630a85469467 0x28de2ef85f504fd 0x28c251cc6190a95 0x4a51dc60d080e) (w 0x18542a146b58d6a 0x28fe25e8442947b 0x290627c86190a8d 0x14ca521c0950159)))) (q (q (q (w 0xd2c1b24a4589ea 0x26b64d6827e948f 0xd92524c4f50a69 0x12242144a4b87e6) (w 0x15f41908516949b 0x289e19a8a26949f 0x10aa528c4f90a81 0x18b433b4a53806e)) (q (w 0x295e1a58a4a94ab 0x1a2c34385a5130d 0xdd44ae871694b3 0x22fc52c495d863a) (w 0x22fe30a859d0c86 0x1a1a52dc5ed0a3d 0x29764c381e305da 0x1a2634485e50d15))) (q (q (w 0x1a2e01c81fd02f1 0x1a2a44cc03b1131 0x15bc323468b828e 0x16be2b585ae8c8f) (w 0x104a1a9c30f06a5 0xc3419944138622 0x66e0a4819a8667 0x163a0cec1490339)) (q (w 0x51c0bc458f8ad2 0x5de0a3817682f3 0x5f20bdc14702f5 0x524457417d828e) (w 0x24862b58920915f 0x302353c5fb0d4d 0x15842bc40c1856a 0x15de2b08576856b))))) (q (q (q (q (w 0x10120c8c1410321 0xc1418e44058612 0xcf6183833c863b 0x166a19fc307067d) (w 0xc1418d45798ac6 0x165e2b185968637 0x13da2ccc5630b31 0x4fc0b044f78aca)) (q (w 0x58e09f816282c3 0x24f22cdc071123d 0x180c4d7491f8c12 0x26be3068a30927b) (w 0x2602491c30d1245 0x12ac1df498183ae 0x283e2b18a0e877f 0x4a4b7c60112dd))) (q (q (w 0x1aa400946b18d62 0x4e35780128d53 0x73a357c6ff039d 0x1c140e746ff8e02) (w 0x1c063958374839f 0xdd2382c72d06e9 0x1ccc1ba472b8e62 0xdd639a83748e5b)) (q (w 0x1012398c73f0809 0x1d6427b44058e7a 0x1cd63ae84f68e67 0x13da39ec75709ed) (w 0x1d5427b473f8eb6 0x1d563bf863889ef 0x18e23abc7830c71 0x1e0431c47598ef6)))) (q (q (q (w 0x1c7e3bc871e8c73 0x1c02357c7790d5d 0x1de420247018ef2 0x13de3bc84f6880b) (w 0x1aa2377c77d0ddd 0x1df437f46a98efa 0x1c163be87048dff 0x1d6239ec77d0e79)) (q (w 0x1ddc35e47598efa 0x1b163bb86c48d7b 0x1bea378c7770de1 0x1ddc38b46fb8eee) (w 0x1c8e3bb87228e2f 0x1bca399c7770e65 0x1dc438c46f38ee2 0x1c963b887248e33))) (q (q (w 0x73a009c7710025 0x1dc439541cf8ee2 0x1b263a886c88e57 0x1ba236ec7510db9) (w 0x1d4438d46e98ea2 0x1c9e3a887268e37 0x1d3a39cc7510e71 0x1d44358474f8ea2)) (q (w 0x1cb63a8872c8d63 0x1b7a37bc7130ded 0x1c4c35f46df8e26 0x1b2e38986ca8d7f) (w 0x92375c7130dd5 0xdf40124713904e 0xc46188802486fb 0x92186c30d0049)))))) (q (q (q (q (q (w 0x209401247518f5a 0xc0e18180248eb7 0x92187c30f0049 0xde401243138626) (w 0xe0e1c1802486f3 0x923aec7df0049 0x203c01247719036 0x1de641780248eef)) (q (w 0x923bdc8330049 0x207c012477d9026 0x1e0640b80248eff 0x923c1c7f70049) (w 0x8c1c340258f1e 0x1e3e3d883868047 0xe1a00cc019070d 0x1f343c7401f803e))) (q (q (w 0x1c4e3e68712870f 0x1d42060c14b0181 0x1f2c3ad4751827a 0xc0e3d783028eb7) (w 0x1cd2189c14d0625 0x51439f4735828a 0x13de0a284f68e7f 0x1cca39ec1450e79)) (q (w 0x1e943ae4733828a 0x1dc63e087708ebb 0x1de23bbc7b50eed 0x1f643bd47798faa) (w 0x1df63dc877c8ef7 0x1e023bfc7c50efd 0x1ea43c147818f7a 0x963c380248f07)))) (q (q (q (w 0x147a3c3c15713fd 0x144a3c7c6570ae2 0x23d413447ad82ae 0x1bc52b47b182ae) (w 0x95412989528fbf 0x203e19283668fef 0x9fc4d6803502f1 0x7c011882a9027)) (q (w 0xd9a40bc87d0032 0x7a40dc3f30652 0x5f240fc4b70982 0x65c2cd81c503ea) (w 0x35c073875c8b37 0x209e2ce85c2904b 0x1304417c3e509cd 0x2334205830c9067))) (q (q (w 0x119c26f48f5884e 0x28c618a842c93ff 0x254252bc63511a1 0x143a4a8c3ff07fa) (w 0x246c1354a5f829e 0x298631d86869237 0x245a531c1890a65 0x2e408449178942)) (q (w 0x29962f784468173 0x982533c1891489 0x4fc0d4426184b6 0x10344b24a698282) (w 0x3124b2c63d0992 0x434535c25d081e 0xd1c2a54a6d81b2 0x29c612c828e94df))))) (q (q (q (q (w 0x106a539c0c7083d 0x128426f4a7588d2 0x13445304a7788d2 0x298253dc61714f3) (w 0x13fc2ec4a618c2e 0x29fe268868c94fb 0x1c3a540c63f0cd1 0x4da387c2cb039e)) (q (w 0x127433c4a83812a 0x2a1e0c48534950b 0x125c45a4a8989ea 0xe9c3344a8b8c0e) (w 0x19be1a0866e951b 0x205a463c493118d 0xa32547c4cf0992 0x61c1484a918ba2))) (q (q (w 0x6400f877a9527 0x1d40574a95910a 0x1ac52140758106 0x2a5e233841c9487) (w 0x21c0534a998cda 0x51428687be814f 0x31c4ab4a9b827e 0x159c329887e92af)) (q (w 0x159c3284a9d8ac2 0x2a8612b85d8953f 0x1952551c4cf0885 0x185c3464aa58c62) (w 0x1d4521882a954f 0x3c630680f09553 0x22d630684071169 0x19da555c3f500e9)))) (q (q (q (w 0x106a556c20b041a 0x19ea557c309060a 0x19da558c20b041a 0xad2559c5670ac6) (w 0x2ad62b087010eca 0x2a445564ab783d6 0x1c2a548c20b0412 0xc4289470b8d5e)) (q (w 0xf7438087369573 0x18641a384408e6f 0x2af60f582b49577 0xc418d86b50e39) (w 0x1a444a7431b860a 0x1432560c59d157f 0x1a445304ac38aca 0x2b1e2ea8534958b))) (q (q (w 0x2b2610582090525 0x176254fc561153d 0x4fc0d54acb89ea 0x7a432b4acd8282) (w 0x15cc18b8970959f 0x2a9615f8aa492e3 0x2912568c04f0a69 0x1432569c20d0412)) (q (w 0xc5c4a84ad589ea 0x2b5e557841d0846 0x2b661da83bb0a61 0x222a568c04d15a1) (w 0x16742e44adb89a2 0x2b7e27a850a95bb 0x144a55cc1591571 0x1012570c391072e)))))))) (q (q (q (q (q (q (q (w 0x101620b8451016e 0x105e14085f10cd1 0x158455e87090ed5 0x159c2b1867495c7) (w 0xc6e20c831a95cb 0x105a573c3970a15 0x167434444178c0e 0x2bae1fa85c495d3)) (q (w 0x1674576c3470a81 0x2bc627a8ad095df 0x29e630b869114f1 0xbf2561c5611585) (w 0x14042ec4af385c2 0x267c32945018c96 0x2bd6020830c933f 0x1dc257bc02f0355))) (q (q (w 0x2be600c8023003e 0x2b3a57dc39306e9 0x16743464acf83d6 0x2bfe20388c295fb) (w 0x2c0631d86910cd1 0x3bc2164b038c0e 0x31c0914b05880e 0x2bd60a38af4960f)) (q (w 0x144a584c49d0885 0xcd45844b0b829e 0x2c3e2538678961b 0x2c462b085650a15) (w 0x253a589c6350ced 0x160c4654b158b46 0x2c6630382d5162f 0x2aa021c3a10085)))) (q (q (q (w 0xc3a58dc09907ce 0xe3c44a4b1d8046 0x1da42bb4b1f8716 0x1dd42cc4b218e5a) (w 0x1d452187709647 0x16742a14a4387ea 0x2bce15f8af2964b 0x2c9e11882370e0d)) (q (w 0x2c0a594c2e705fd 0x1a4458c4b2b85ae 0x6400f877c965b 0x1952597c84f0046) (w 0x15cc32b4b318c5e 0x112c2f985409667 0xbfa59ac3470b3a 0xb7c17e4b3785c6))) (q (q (w 0x17b43464b39857e 0x2cd630c8b349677 0x101c59ec617088d 0x295c4744b3f8692) (w 0x2d0e1fe841a9683 0x2d1624c8485102d 0x110a5a3c63f0cd9 0x13d42874b49951e)) (q (w 0x2d363b985989697 0x153c53383b70a69 0x2aea5a7c18909ea 0xcd42214abb880e) (w 0x150411281e296a3 0x160c2f6863f0a8e 0xd925a9c66b0cd2 0xfac40b4b55868e))))) (q (q (q (q (w 0x18fc3334b5787c2 0x253c1148a5c96b3 0x199a58ccb1914c2 0x2d6e0f189550b06) (w 0x167434185ed0a85 0x17b42a04b5d8d2a 0x167421f8b5f8d06 0x29625aec69516ba)) (q (w 0x12843964b6185de 0xff453a4b63894e 0x22140118a9494eb 0x2d9633b8882952b) (w 0x19ea5b3c4d11089 0x13444184b698b22 0x2db623884de96d7 0x138a544c54f1511))) (q (q (w 0x51c13d43db87b6 0xcd42254b6f8296 0x112c2f9854696e3 0xd041a48b1c96e7) (w 0x2dd620380f0963b 0x19425bbc32306cd 0xd1c2214b798c5e 0xd04267844096f7)) (q (w 0x2404199836296fb 0x226e172889a96ff 0x151c2a082250335 0xd9401b835c9703) (w 0x2e16199835c9707 0x6a206ec0dd0855 0x2e260a78b878312 0xc4250bc2bb142d)))) (q (q (q (w 0x18b433a4b8b881e 0x2e3e2d18982971b 0x22925c8c0890251 0x2aa5c9c5810926) (w 0x1a125cac245012e 0x187a5cbc5a505de 0xc025ccc60f0d2a 0x141420d4b9b858e)) (q (w 0x6344cb8578973b 0x2e7e56982fe932f 0x70a5d0caaf1019 0x2b642704ba3829e) (w 0x2e96028833c95b3 0x15dc18e871b0ed1 0x10740f98031174f 0x2eae2828b429753))) (q (q (w 0x22562b983171129 0xa32385c70b047d 0xa425d6c2e3031a 0xebc2984baf831e) (w 0x2b6656c8bb18766 0xce619c818f0a69 0x15025d9c4c70881 0x185c5774bb58b3a)) (q (w 0x189e313854295df 0x2ede30786710a82 0x9f25dcc32502f1 0x130c50c4bbb81c2) (w 0x4c411380a09433 0xdfc25c8bbd8266 0x2f061e68352977f 0x19925e1c5ff0855)))))) (q (q (q (q (q (w 0x127421b4bc58d3e 0x2f262bd8664978f 0x172a516c0551459 0x1a6c3114bcb8afa) (w 0x1a543144bcd8bf6 0x2f460378310979f 0x233a5e9c0730eb9 0xc9c5dc4bd5893a)) (q (w 0x1a9438a831c9773 0x9fc4d6817897af 0x2f6604380ae935b 0x14625edc3b7067d) (w 0x1d725eec57f02e2 0x150a5efc0d301be 0x1a1a5f0c541087e 0x13e428c4be385de))) (q (q (w 0x37c03980fa97cb 0x2ee65dc842697cf 0x2fa630884f917c1 0x10921dfc3bf0781) (w 0xfcc2e543c1880e 0xb1c567830097d7 0x2fbe1f984ee97db 0x115622784550839)) (q (w 0x2fc60a081430519 0x17625f9c2e51061 0xfc2144bf58c5a 0xa425fbc5ff084a) (w 0x11c45574bf98312 0x9f412e8af497f7 0x1a842734bfd84f2 0x257c5f1883097ff)))) (q (q (q (w 0x20325f1c309060e 0x20c2600c5ff17f6 0x16943444c0392be 0x301e1158136980b) (w 0x3b4604c327084d 0x1a445f982fc9817 0x2fce33686650576 0x2bf2606c3f709d9)) (q (w 0x1cc07e4c0f8c2a 0x304e1a185409823 0x4da60ac6150b52 0x154c2874c17813e) (w 0x18542ce86829833 0xc24183895e9837 0x2b3c104893a983b 0xbec135863109b2))) (q (q (w 0xb144b585d905fa 0x20843d5830904a2 0x1e1858011000e 0xaf407b86cf0e05) (w 0x3441087ab1142 0xa9c550400d8022 0x24ee18583090023 0x304260fc4071151)) (q (w 0x1e407e4c1181be 0x308e12885d89843 0x13a2612c30b0612 0x2bb2613c4bb07be) (w 0xc1c21d4c298c32 0x20414f4c2b8612 0x150a616c0fd01fe 0x13043444c2f8362))))) (q (q (q (q (w 0x641814c318b46 0x1a6448e4c338046 0x20342338aae986b 0x30e6192842a986f) (w 0xc2c18281571831 0xd1c27c8b809833 0x7fc0bb4c3b8c32 0x230e30c88c2987b)) (q (w 0x1a2261fc4c50d11 0x19b2620c5a309a6 0x2e12621c605092e 0xfcc2744b859706) (w 0x3022623c4bf188b 0x1892604c0e7092e 0x18ac2ec4c49853a 0x313618583091897))) (q (q (w 0x2e5a610c0df1841 0xb9417d4c4f8c76 0x314e610830298a3 0x3ea542ca850889) (w 0x30744184c5580f6 0x3166308861e98af 0x293262dc2e505f9 0x4346294a4d8bf6)) (q (w 0x10a41d0842a98a7 0x317e12580ae98bb 0x2052630c2c505f9 0x8f417f4c6397f6) (w 0x319e3168c2498cb 0x187a634c9351061 0xb9433b4c6b8bfa 0x31be1a7844298db)))) (q (q (q (w 0x233c24e893516d5 0x17ec30989ec98e3 0x314c638882d18e7 0xf14206801e98e3) (w 0xd9448084470886 0x187a63ac0550c26 0x146263bc6130d42 0x31d42a34c798af6)) (q (w 0x2d763088b5c98eb 0x31ee12882e5051d 0xd9a63ec29b1445 0xfcc03783651246) (w 0x20543508c531046 0x20c46008b9898ff 0x32064168c0193ce 0x2532641c3250a2d))) (q (q (w 0x183c62b4c858312 0x320462bc5fb0c3e 0x320663f8c711022 0x300a643c24b0b91) (w 0x300e18483070d2a 0x9aa644c2e50cf5 0x300c6404c8b818e 0x300e638881118fe)) (q (w 0x20b2638c0e301f9 0x31c44068bfb0d22 0x314c0378c1d1062 0x30e63048c3898ff) (w 0x101c463c605118d 0x7a4006870e9903 0xbfc17e8a911276 0x3617288210f56))))))) (q (q (q (q (q (q (w 0x24ee30280e313d1 0x192400649e9880e 0x323606380fc801b 0x27a44068c8f883e) (w 0x3409c878d00d2 0x135c18283090d46 0x323a006c8311022 0x110a3c6c3050612)) (q (w 0x34338834916d6 0x300c6298c7f1022 0xccc1f08366801b 0x317422e801e96d7) (w 0x3a430688cd069e 0x309424e87f50886 0x101c411862d126a 0xd3c4f4882c869f))) (q (q (w 0xd3c60f8830869f 0x3fc036829e869f 0x31c62982d70f1a 0xc241828c03083e) (w 0x142c2a6881c8f1b 0x180c223881906a2 0x31fe18583050bb6 0x18ec22289311061)) (q (w 0x31fc33485e50c56 0x240a498c66b0ae2 0x314c3c689310bde 0x300c4148aaf08ce) (w 0xd3c4068bfb105a 0x30121a7c00d18a6 0x136417e896d05ba 0x20c45578437093a)))) (q (q (q (w 0x208c3d78307183a 0x78a3c6c2bb0612 0x43c5f18129040a 0x19a421b85db093a) (w 0x244441880c70c76 0xc1c3c6866b183a 0xc1418488230f5e 0x20b23c6c415186e)) (q (w 0x1e36408878d17f6 0x1e340378c711019 0x360068c53069e 0x2f221a7c4cf119d) (w 0x1bc07e478d8c06 0x24c625f88ce9207 0x20325e4c69909d5 0x2f8e063891101c6))) (q (q (w 0x3f44988811060a 0x314c006881500de 0x300e1f784e8801b 0x30761f4832106bd) (w 0x2e86233848b1741 0x20b261bc21f0b81 0x127434f869918d2 0x314e1f984e909e2)) (q (w 0x29aa634c325084d 0x244c00f4a6b81aa 0x102c2144913915a 0x323e040836698ff) (w 0x2d62619c01f1865 0x2e846294b598af6 0x30ce4118c329743 0x206a629c21d0b8d))))) (q (q (q (q (w 0x3074489481b80f2 0x30e2489c06f0692 0x130c2744c1d8816 0x324e03080fc9923) (w 0x2fd2515c6031455 0x19925fac30b0612 0xe6c1cf84250bde 0x319c4184c958c0a)) (q (w 0x10342224c97905a 0x326e06b83029933 0x9a264ec2c50cad 0x103c4614c9f858a) (w 0x184c63a8b809943 0x38407f4c75868e 0x329627c8c749947 0x325a653c61313f5))) (q (q (w 0x325e30f8b990d36 0x178463388a91061 0x184c64b85fb105a 0x204a633cca70fea) (w 0x300440a48138102 0x300663388111742 0x20445d08c571029 0x3004416869b18ce)) (q (w 0xfc404480ae9803 0x319e16b88e498af 0x325e31d82d71455 0x170a654c3e10b91) (w 0x313a655c5cb078e 0x32b630b8c4f8d22 0x1c2e41087ab0e15 0x24a258cc6911631)))) (q (q (q (w 0xd72657c2c5018e 0x32c61a083e1064a 0x170a659c14f0a35 0x32c46194cb58b4e) (w 0xc0a65bc4930902 0x30643fa8b8314d6 0xd9403780810fba 0x20a4006834107c2)) (q (w 0x30cc65b88191802 0x170265bc4930902 0x30e265cc6910b46 0x17cc1a280351936) (w 0x145c28d835d06ce 0xd0c1b24c9b864a 0x15343ee881d0102 0x32ee60088290aa6))) (q (q (w 0xf84302857b1935 0x15c465c88309937 0x206465d850b12be 0xc2418383e11936) (w 0x2e8440a830b060a 0x12046198cb71022 0xd241814c9b8926 0x32de0068447018a)) (q (w 0x2924298815d132d 0x2fd42ec850f0c62 0xc241b683070a9a 0xc2c18288210f56) (w 0xdb61288c011052 0x2042003c2dd000d 0xc241838437183e 0x2e8400388149043)))))) (q (q (q (q (q (w 0x2084003c49d0266 0x18b44188415001a 0x208664d882d184a 0x3f401b806f0605) (w 0x10dc4088a6b1476 0x3a40068309060e 0xc0c20586b6806f 0x4c407e805300f2)) (q (w 0xdc24e80e9001a 0x14e41087f5006f 0x119c029841b1019 0x150a029c3050612) (w 0x11c420d48218336 0x29ae5d08c62932f 0xde53580371019 0x20b2535c34b0a81))) (q (q (w 0x178c65b4037806e 0x14c2138429064e 0x24241814bf5880e 0x101c5fa80e701ae) (w 0x20544168bfb101a 0xdb440c4bf59742 0x1864212881d064a 0x14c2038bf50bb6)) (q (w 0xdc3fa8bfb101a 0xdb65d08815105a 0xdb44088007086d 0x20b401b87f517f6) (w 0x20540068309060e 0x2f8c09140079742 0x1ebc09982ef12da 0x14c00683051046)))) (q (q (q (w 0x12744af8831000e 0x2e8440a8307086e 0x38409140378612 0x142a1b6c00d05ae) (w 0x2f8e18583050a9a 0x119426389331061 0x30cc2a4840d02fe 0xd1c5aa83e10b66)) (q (w 0x207430c85810102 0x30645f1862b0fba 0x3418583090bb2 0xdc408800700a6) (w 0x15c4600882904a2 0x19ac656896c903b 0x14c41187af0d22 0xde01b8811000e))) (q (q (w 0xc141848b07083d 0x19b2006c053001a 0x1c0298605189a 0x344064b0784a2) (w 0x1c2a006c81d160e 0x306409c870b83ce 0x81c17e82fb04d2 0x1ebc612863512da)) (q (w 0x1c5d088151046 0xdc41882e504a2 0xaec6008829103a 0x14c1b6400d801a) (w 0x343fa836d800e 0x684385400d9032 0x25e409c82fb0412 0xaec1348bf305ca))))) (q (q (q (q (w 0x3134418866d0c6a 0x1fd41288037184a 0x14c5d0881506da 0x1c006857b0c06) (w 0x3619283c0800f 0xd9a01bc40d1311 0x35c60e405387e6 0xf06037810286db)) (q (w 0x18ec2bd86910cc9 0x1a3c311470b8c06 0x20408146238bf6 0x20761f98c8e9033) (w 0x2626074860d04fd 0x3fa583c4670cd9 0x35413f4ba1818e 0x4025f1c60b02d6))) (q (q (w 0x130458a48139026 0x2fce0fe8176962b 0xd745c183a30665 0xddc1f28b8e8747) (w 0x227c1484b8f8d32 0x640118776913f 0x9825fac83f003e 0x261c4d0826185da)) (q (w 0x2fee124824503c6 0x300606a80e50eed 0x110c22283511715 0x37c3bb4b8b8c32) (w 0x2c44a94c1981a6 0xa345d6829105be 0x5ac12d827a983b 0x168412185c2984b)))) (q (q (q (w 0x71a619c66b12da 0x2f32626c1950486 0x18542a04c638c22 0xe5c22783749937) (w 0x2bfe30c8afe996f 0x32e62ce86150a91 0x32ee17482eb11d1 0x71265ec04102ed)) (q (w 0x255413b81c90436 0x78c4b68b4684ef 0x32406586b4968f 0x330623889a6997f) (w 0x330e1ef83e9003d 0x80c662c2af03c5 0x32da663c6690cca 0x9ac329802f0d6a))) (q (q (w 0x9aa664c2690caa 0x182400647f78fee 0x185c2068bb2801b 0x332e03e80fa9767) (w 0x18bc1c783af0e6d 0x195432b843709ba 0x24a2666c3fb08e2 0x2a4c0b04ccf8832)) (q (w 0x1c0c35886f101ea 0x115c3ab4cd18e0e 0x33560f8865699a7 0x10ea66bc2c904d2) (w 0x336607a829100a2 0x249a66dc3af067d 0x1f5a493c2e5094a 0x50c64f4cdd8d2a))))))))) (q (q (q (q (q (q (q (q (w 0x1cb431c4c9f827e 0x3386252889099bf 0x338e0a181411265 0x3372672c3fb0bb1) (w 0xcd421e4cdd99c6 0x33a6233867e99cf 0x1d42675c0810391 0x10e2676c0d501ca)) (q (w 0x1712677c68d093a 0xd1c5204cf187e6 0x2c1e583841a9483 0xfdc0564cf387f6) (w 0x33de27c8aee99eb 0x1efa67cc6191701 0x15442a987c31876 0x1a743144c3b8f46))) (q (q (w 0x40c0308acc99f7 0x33b407f4cfd8f46 0x33f467fc10300da 0x25546768bfc99fb) (w 0x20462687df06ce 0x4f42a687c307e6 0x33ec3e786070f92 0x20413b4d0199fa)) (q (w 0x15ec28c8a371466 0x5ac30387c9027a 0x340668082778f7e 0x145c2d0895517f9) (w 0x1f7c2bd85c119da 0x1f0c3df83f309f2 0x34043d185510aa6 0x181c3e4813d19fa)))) (q (q (q (w 0x2ff634f8cfb0f9e 0x6400f80230ea1 0xf441d4845b19db 0x33d405784ef09e2) (w 0x8bc11e878507ee 0x1f245668a6900c2 0x2d640f14cf58d3e 0x170413981710b42)) (q (w 0xfcc27c857b0a32 0x15442a987c30f7e 0x1f3c3d1869f19ea 0x4f45fe829b052e) (w 0x18a25fec6070f92 0x5c449e4cf58536 0x167430a89c299fb 0x1dd435f80649a03))) (q (q (w 0x6ac5348579047a 0x15442998535066e 0x1edc68087c30d7f 0x24cc16e87d714f6) (w 0x50414b87a317e2 0x4fc00580050286 0x33d43e781cb028a 0x140a086be94d3)) (q (w 0x72c0a2813f0016 0x138409c8784800b 0x2a6a0e5c3d707ea 0x72c2e085710af6) (w 0x14cc29a8591086a 0x9da0e5c1450282 0x143d181cb0a9a 0x2ff43dd8a7b0f6e))))) (q (q (q (q (w 0xa4416e87d714d2 0x50c0a08cf50f9e 0xb745f8427797e2 0x1f5c13b87c31a02) (w 0x13e4576427799c6 0x29a630986248d7f 0x9dc3488ce30fad 0x29ee2f7844a84ef)) (q (w 0x133c6764a9b8d1a 0x3392576c7c90992 0x26225fec1450286 0x19d2672c9e30bd6) (w 0x1f5a676c62d094a 0x1edc3008b9913ce 0x1f4c63e87bb194e 0x11c44534c7d84ee))) (q (q (w 0x31c07487b31a07 0x10cc625868c9a0b 0x312e0a28143093a 0x2332683c5770ca5) (w 0x1ecc1fc843313fe 0xa440a28bfd0bb2 0x1e8a219c1430282 0x1cdc11e80fd0102)) (q (w 0x19341d788fd0602 0x137c21b847308e2 0x173c13187c70f56 0x9dc3e984330c5e) (w 0x167429c87c28867 0x14e621a8c4b0b22 0x50414881450866 0xb7467187d70286)))) (q (q (q (w 0x14e4270443397e2 0x50414881450866 0xb7467187d70286 0x384496443397e2) (w 0x10cc09c87850a73 0x1e1614b8c548867 0x10cc30a80050f85 0x31f43e78ce30fae)) (q (w 0x9fc0b588128f57 0xa5c21985eb0bb6 0x1f4c68287ab0f46 0xa5c67f443384ee) (w 0x1a6457487c28f57 0x1f5c16e8005098a 0x1eac3d18ce317e2 0x10cc3dd8c7d0f9e))) (q (q (w 0x12f449a87d6800b 0x1edc13b87d3093a 0x24045764433800a 0x90c0ce83490886) (w 0x5ac04081c50392 0x15343d187bf052e 0x1edc63e87cf0aa2 0x2a6a3d5c7c3000a)) (q (w 0x164419a861709a2 0x14cc29a87d705ba 0x1f0c3d58ce317e2 0x143db81450282) (w 0x138c1d884b28f57 0x19541fe82f509be 0x11c457e862b0bb2 0x134436a87b30ea6)))))) (q (q (q (q (q (w 0x1f5c16e80f7183e 0x1eec671829117e2 0x3c00581430282 0x186413b87d3028a) (w 0x2e00287b70f56 0x1e8c61d80610355 0x24dc072829701fa 0x5042218b8b06a2)) (q (w 0x31f43e7813f027a 0x10cc00287b70f56 0xf3c00f40058016 0x1464f87a68017) (w 0x4f62d18ca8801f 0x1f5a13bc5ff1731 0x2eda219c60f12f2 0x11c420e44b38b3a))) (q (q (w 0x1f1e23389c08f57 0x243a49bc69f11b5 0x124449b490f8576 0x27fe00787d31383) (w 0x19b2574c721067d 0xe9419986030af6 0x106c23381290076 0x3fa1d2c415062a)) (q (w 0x15340e54aed853e 0x340451587c30f7e 0x25e416e87d70d22 0x9a415d8bf10522) (w 0x3c3e9813f0282 0x5140a185d90c56 0x1e9c3e789ff0f76 0x187a0a2c3fb000a)))) (q (q (q (w 0x5142fd81410866 0x3c3e980050f4e 0x3c3e981450d36 0x72e2488668828b) (w 0x10ce15d84970cd1 0x10ca3ddc0c71375 0x1f5c31d82690c0a 0x3c3e9813f12f2)) (q (w 0x143d381450f66 0x280a0a2c1430282 0x20407e47b38482 0x25e434887d69377) (w 0x3c3e98141028a 0x24ea0a0c0050f4e 0xf1427841458bde 0x27fe1eb84e08faf))) (q (q (w 0x167431085df176d 0x3c3e94afd8d2a 0x184c30f400f8bf6 0x337400781410f6e) (w 0xca403c8362801f 0x2404206800a8fa7 0x1d4451688c30886 0xd1c2a087d31942)) (q (w 0x1edc3e4861909f2 0xf1c2d7400b8282 0x1efa0a0c5c30b96 0x3c3e785530016) (w 0x16041f785ca8017 0x1ede20388fe8ea3 0x30408886470bf1 0x31c4dd40c1856e))))) (q (q (q (q (w 0x1e9c09f88dd056f 0x2c3e14647800a 0x1e8c00787cf0aa2 0x324c566400b8c8e) (w 0x191c3d1826d018e 0x4fc00287a70286 0xc2c39f40058016 0x3e18587328017)) (q (w 0x13da09fc30b0e69 0xc2c39e41438616 0x13de2ff88f08617 0x3002323c6911a01) (w 0x183c311473381d2 0x1cd630a8afc8c47 0x2c1239ec6991065 0x1534524473f8c1a))) (q (q (w 0x1e9e2a68a448f47 0x2f823dfc54d15e1 0x184431247c38c22 0x1f3e1ce8c948f93) (w 0x325a3e9c60316b1 0x158465b48338d22 0x23fe3058c2491e3 0x3392566c29717c5)) (q (w 0x153456a4af18536 0x225623a889495fb 0x166a582c381171d 0x3a447a4015802a) (w 0x23d63038b5a8b37 0x2d2a533c54f14cd 0x179c2a44b598a9e 0x97456645458a8a)))) (q (q (q (w 0x5603880148a93 0x2c7a4b8c47512e1 0x185c58c4acd88ea 0xd8c01f8b7e9633) (w 0x15442a98864963f 0x1e5c2a6879896b7 0x1fbc038882a971f 0x2ede0ab88dc80e3)) (q (w 0x2f86234846f06e9 0x23da5f1c49118cd 0x181424b80ef085e 0x2c4568895297e3) (w 0x9b4134820b0546 0x9444b582910352 0x9a24a9c0050312 0x9444a981a903d2))) (q (q (w 0xa413649538312 0x254e003825112a6 0x2f5a5fec15f04d9 0x1a4c4a74bd7800a) (w 0x303634c8c0c9803 0x23de31e848511ed 0x309615182a50519 0x82c4b4c9690a65)) (q (w 0x21a457c4c3b841a 0x160c16a866a95f3 0x2eee14b8bba9897 0x12ba633c5530fe5) (w 0x220c63ec7050e92 0x11b420d4c959062 0x9641484c9786ea 0x266420d4c9f81e6))))))) (q (q (q (q (q (q (w 0x1b0c0664ca988ea 0x41265bc0050d4a 0x79c0b14cdd852e 0x3396376816299c7) (w 0x1a3267fc0d501fd 0x15ac5044d018b56 0xad2504c6150a96 0x174c287850b03e2)) (q (w 0x1f5e3eb84ea9a0b 0x342607980f5196d 0x13b2685c4910cd9 0x1952686c3ef091e) (w 0x8046624d0f858e 0x4c40908123044e 0x13407b42278266 0x110a662c28f051a))) (q (q (w 0xd1c5054d1180ae 0x12a433a4a0b8c32 0x148433b4d138c66 0x345e394833e9a2b) (w 0x23a254bca9709d1 0x346600284a90956 0x346e270838d09bd 0x283a4e3c005138d)) (q (w 0x143524a0f800a 0x4e00280128d4b 0x2542354c0050d51 0x1435a4951800a) (w 0x1aae00286aa8d6b 0x1c1a358c0050d61 0x143844707800a 0x1c0e00287028e13)))) (q (q (q (w 0x1bfa357c0050d5d 0x140e746ff800a 0x2b5e0028ad6839f 0x23a25a0c0051681) (w 0x1459348e9800a 0x1c3e002870e964f 0x2b8a18dc0050635 0x1460e4ae3800a)) (q (w 0x32ee0028cba983b 0x33223fbc0050fed 0x1465f4cc9800a 0x160028cd0997f) (w 0x20aa668c69b1085 0x64268ec0d301be 0x1c1a68fc6b10dfa 0x1aac3b74d218d62))) (q (q (w 0x1cdc11d88e89a47 0x349e1c982b49a4b 0x34a60ff81f50b89 0x1bd2695c6a50d71) (w 0x19ea696c1610d62 0x114c66f4d2f8956 0x19ea66fc5d915ae 0x184443c4d31894a)) (q (w 0x7c3c04d338c1e 0x34d642e80230032 0x34de2c083eb0b81 0x2c9a69cc6b506e9) (w 0x34ee17e830105be 0x9b269ec57b0b95 0x15cc4744d3f82ae 0x195432b86310c5e))))) (q (q (q (q (w 0x71c01a81c09a83 0x266e0a4899a9a87 0x11da688cd1101f9 0x34b223bc7010e82) (w 0x3516134826b005e 0x23a452a821312d5 0xb0423a846d1976 0xd442a34d478592)) (q (w 0x32da6a4c619032e 0x127c3974d4b8162 0x8342cc4d4d8946 0x35465d088a69a9f) (w 0x119c238866b1101 0x18246414d538ad2 0x30ba641c56d0ad2 0x29aa617c56d0ad6))) (q (q (w 0xcfa535c56d0ad6 0x199a6aac72f0e46 0x355e2b4856f0c0e 0x34e26acc18912d5) (w 0x17842254d5b81ea 0x357e3098a1e9abb 0x6b26b0c0d70e25 0x18543424d638312)) (q (w 0x345e35a8d169acb 0x145a6b3cc431101 0x75c65ec519197a 0x20fa6b4c56d0ad2) (w 0x100c2ec4d6b8192 0x35be07984389adb 0x35c606a80e50e25 0x4da6b9c34b020a)))) (q (q (q (w 0x29ac0cd4d7580b2 0x15ac2b68d778a86 0xc46844d7983ba 0xfec4e28a970836) (w 0x13a4233848b107e 0x24d417d849d058a 0x35e430c884f05ca 0x22041178823066a)) (q (w 0x170434c88850d3e 0x9342b5856907ee 0xaca6bcc1dd03ae 0x66c49a8059093a) (w 0x221434f88810a8a 0x15a41fb85c10d32 0x7740eb824d0ad6 0x35f602d82b29af7))) (q (q (w 0x35d26bccd791af5 0x1864178819b09aa 0x15ac2a085451936 0x15b41c2838103c2) (w 0x35f26bdc1dd1af2 0x2fc1874d7f83ba 0xd9c099892d007e 0x13546bf83f500fa)) (q (w 0xe141c087cd0862 0x35ec0eb824d1af2 0xfe0ee81e105e2 0x213c30c83511041) (w 0x15b40ee856b007e 0x34c187403f9af6 0x35da1a8c0fd01be 0x15b42b5803f0c2a)))))) (q (q (q (q (q (w 0x8bc4b1403f83ba 0x185447c868c870b 0x8bc2b78385110a 0x3843c243858ad6) (w 0xb740bf896b100a 0x15bc30a868d0a86 0x213a26ac56d0ad6 0x135444284a51852)) (q (w 0x15ac1c281390f36 0xe1642e803f0ada 0x1f342a28d7f06a1 0xbfc09c879b00f6) (w 0x8bc2b5888505ca 0x26d2410c03f10ba 0xb9441088f982fe 0x20121c2c385110a))) (q (q (w 0xbec4b582bb144a 0x150c16e817f036a 0xe1430a868d185e 0x8bc2b6856b0ade) (w 0x35c413c4385807e 0x1a3416e82fb0576 0x8bc2b5856f0c2a 0xfc0d881b5032e)) (q (w 0x2fc075830e9043 0x9ec2ed81330a82 0x24cc15d824f04f2 0x208444282f118a2) (w 0x5fc0cb81b50362 0x7840ee87cd0ad6 0x2fe01f822f0ada 0x2fc2a282971ae5)))) (q (q (q (w 0x342a05fc03f0ad6 0x5fc44085430bb6 0xbec4b582bb058a 0x15b42b4856b0ade) (w 0x185434640eb845e 0x15bc16e82e5110a 0x3ac40241b18ad6 0x2fe0d88385017e)) (q (w 0x185444282e511e5 0x9ee2b5854481d7 0x5fc64d894b1109 0x12742b6856b04f6) (w 0x39c6b0427b817e 0x22dc41f8101070b 0x6dc4278335093a 0x2fc1a3834b036a))) (q (q (w 0x150a01fc03f04f6 0xd1c427803f01d6 0x2fc24e827b066a 0x1e6a01fc56d0ad6) (w 0x217405fc1390496 0x2204162880481d7 0xaec0758d0b1776 0x15bc1728c5105fe)) (q (w 0x17ac2ed822f0ad2 0x6d614b881881d7 0x15bc15d82c51acd 0x13646a041b78ad2) (w 0xcdc22b8755095e 0x100c21d84390bb2 0x208c148818f0d56 0x1d240e7870309ea))))) (q (q (q (q (w 0x307213dc55f0dfe 0x57c13d80f50516 0x9a413582df02ba 0x208c2af82fb0602) (w 0x21cc1288bad045e 0x324355427b807e 0x3364453841b0062 0x20fc33683fb08ce)) (q (w 0xaf40db87031102 0x9ec15d82c3058a 0x208c2b4855f0ade 0xfc4398251175a) (w 0x2204679883e9043 0x9a415d82c5036e 0x146428b814f062a 0x2014128882110d2))) (q (q (w 0x221430b884f036a 0x15a42b785db01d6 0x1f1c33640eb8ada 0x20fc30183fb0a2e) (w 0xaec16281b71102 0x1f1e2b685690ade 0x2262410c14f12b5 0x119c06381290496)) (q (w 0x220416d89a71236 0x18243018315107e 0x75c41085190a36 0x98c2b6856903c2) (w 0x108c06381009043 0x6ec0de831508ce 0x180c28c85170cda 0xb140db8881107e)))) (q (q (q (w 0x15a42b788210576 0x16fc1b348218ada 0xb1444086670102 0xc542b782bb0ad2) (w 0x143c133842291e7 0x15bc336846711e6 0x21a427a854d0ad2 0x220415d803f10e6)) (q (w 0x23ce0db883f058a 0xbd458788a91109 0x252e01f887315b2 0xff44b1c8231569) (w 0x252c34f885c944b 0x119c1cb866b144a 0x99c20f84230b9e 0x15342b4850f0a16))) (q (q (w 0xaec01f887309ea 0x20fc16288810586 0x1a7c335494b836e 0x2ad62b48a258922) (w 0x29dc19a8a0f0a61 0x1e6c442835d0272 0x19ac12586910b7e 0x13d42a688230ad2)) (q (w 0xc5c18a803f10e6 0x1e6c1eb89608b7f 0x15a42b5824b0b82 0x21742df84670cb6) (w 0x23cc2f0894b156a 0xaf40db8881107e 0x21a415d82c3058a 0x29fc44245bf9042)))))))) (q (q (q (q (q (q (q (w 0xb742b5856f05ca 0x8bc2df82fb11e7 0x131434645bf81d6 0x15bc16e82e5110a) (w 0x2894440494b8ad6 0x252c17d82bb058a 0x2ff24a5c22f0ad2 0x1c0c3558a258196)) (q (w 0x1efc0798251175a 0x157c2b5856f19de 0xfec01f88731046 0x8bc05f82fe94ff) (w 0x20fa05fc94b10ba 0xb0c15e81b714fe 0x2fc16e82e5110a 0x3ac4108869109e))) (q (q (w 0x2fc172827b0b7e 0x208443485bf109e 0x10d414940bf81d6 0x9ee0da880481d7) (w 0x127426284e110b9 0xb9417a88850d1a 0x16fe2b5856f05ba 0x143205fc0bf04f5)) (q (w 0x236213dc1ed03e6 0x185c4424821852e 0x21a2479c8f305ca 0x18824a5c54d1906) (w 0x183c2fd868f053a 0x29fe16282fa8c43 0x242c342880505ba 0x183c117856b0ade)))) (q (q (q (w 0x21f434a86211102 0xb0c3844621817e 0x2ad65f0890b857a 0x18a25ddc6a110b9) (w 0x21f4617c29d0d36 0xb146284cef817e 0x1804440880519e7 0x2202685c22f0bf6)) (q (w 0x22141178cef19e6 0x38413f4cef8c42 0x35840de88d89ac3 0x18942f58cef100a) (w 0x2fc43e829d1a16 0x25d205fc621110a 0xd920dec54f0312 0x2534427462180fa))) (q (q (w 0x1894350861310ba 0x180446cc29b0c52 0x8bc43481bd100a 0x1fb401f88730312) (w 0x17f446c8d68929b 0xfc4398189129a 0x170246cc0bf0fda 0x2b1c499494d87ea)) (q (w 0x1ad43944ac78312 0x1f41b04cef867a 0x359e16388e89a17 0x2b1a685c3f51a15) (w 0x21cc3f68d698aa2 0x2fc46c887d007e 0x236419a862091b3 0x7740eb824d07ea))))) (q (q (q (q (w 0x1aa446b48d9817e 0x20126b8c25911af 0x35ce479896b0a72 0x2842695cd2b00c9) (w 0x34ac508c33b01ea 0x208c6b9884f193e 0xac01f88730146 0x154411781a9035a)) (q (w 0x93401f88730fda 0x6240ee81d7017e 0x2fc3f6803f10e6 0x21f434a894c807f) (w 0x93446c8885007e 0x7742b581d7017e 0x34c389403f8ad2 0x23660698c54817f))) (q (q (w 0x46c09786810261 0x46e04a80a901f6 0x1942340c6f10e05 0x10724a6c62f08da) (w 0x26d26b9c3fb191a 0x2c360c48ac7161a 0xb9456380eb1369 0x1741a940eb8312)) (q (w 0x35e602e84469aef 0x4a26bdc7090ee9 0x18b43294d7f88ce 0x15ac01f85c29b03) (w 0x361634d8d838ad2 0x22026c3c6951b05 0x213c2528d85126a 0x22143008a6994d2)))) (q (q (q (w 0x29a44424d899b0e 0x11c433f4a699b0e 0x29a42ff883f1b17 0x22146c28881058a) (w 0x29a66c488051b0e 0x20140c489791345 0x29a414e829b0fda 0x15b42b587c310e6)) (q (w 0x1f0e6c18bbb1b06 0x9a24d1c46b141d 0x22d441f4a6982ae 0x360e1fd841a9777) (w 0xa326c2c0e31785 0x164c33a4d8784ae 0x1efc3584d89894e 0x363e245897e9b1b))) (q (q (w 0x6aa6c8c6af0ec9 0x8dc0d74d938a5e 0xc642874d9582a6 0xcec3d14d9782b2) (w 0x1aa43864d998316 0x1afe30c86be8e1b 0x1aaa6cdc4750ca1 0x19426cec703030e)) (q (w 0xab26cfc62f089e 0xaa40854da18212 0x64437f86f88553 0xb8617087069b47) (w 0x24b40504da585ce 0x1efe3df89c49b4f 0x6b407a802b0d55 0x32a26d4cc9f0352)))))) (q (q (q (q (q (w 0x18645374dab87f6 0x2440944a6f90e6 0x36be496879a9b5b 0x1a407e4db1847a) (w 0x15a42b58cf09b67 0x9a242ec85d007e 0x1e6a678cd4503ce 0xf5c1fa84e10272)) (q (w 0x15ac2e28db590ba 0x12946dbc03f0ad2 0x9a26dcc88510ba 0x1bfc35482c302b6) (w 0x84c29781910df2 0x3d444b867b12be 0x226c4bc82e501e6 0x295c411855f04a2))) (q (q (w 0x35aa0adc85d094a 0x54443480051906 0x24a4134802f02ae 0x320e12888230abe) (w 0x146b5c189193d 0x2e244394dbb90e6 0x2e262f586150502 0x36e434882d71aad)) (q (w 0x176c5c44d57900a 0x339c5044b899b72 0x1f340eb817f0516 0x21a20f0c56d03c2) (w 0x1ac438381530a32 0x6b407a814f0056 0x78464f889f0352 0x208c2b685690abe)))) (q (q (q (w 0x78617182df1b72 0x327c0d4802b1a55 0x21cc0c48a111ac6 0x333441f860d03c2) (w 0x208c2af813905ee 0x36c418041e190ba 0x34820f0c0e103c2 0x6a432b802b03e2)) (q (w 0x157c17b84d91ac6 0xb8c16f885d1046 0x12740d888730312 0x138c1c786568f9b) (w 0x1f3469d872d08e6 0x21cc0c48a11193e 0x1274251849f0362 0x2174411855f03c2))) (q (q (w 0x14e629c879a83c3 0x1fb40f082fb047a 0x7864028d571102 0x4b43cd807d0159) (w 0x11ac474812307b2 0x127426f8d1b08ce 0x2e242df868d07ae 0xb7417182f305ea)) (q (w 0x208c2af856b0ade 0x21740708db9007e 0x16fe16382bf0576 0xfc2b4856b15d5) (w 0x217409c879b0f9b 0x138c1eb85c49413 0xbfc11888e908e6 0x36dc251849f1412))))) (q (q (q (q (w 0x78415f82c70b7e 0x208c2b4855f0ad6 0x220442e8805007e 0x170a0f0c7ed1aae) (w 0xfc2b4856b0d22 0x4e43c2879a8b7f 0x11cc1ed4a0990ba 0x8ec16f88e887b7)) (q (w 0x157c18082fd0416 0x8d459b4aeb9046 0x2bac15f82c70e12 0x128c24f83db06ea) (w 0x28243c2879b1b6e 0x7842df888101c2 0x36e442e88230abe 0xb8c64141e1900a))) (q (q (w 0x16fe0f082fb05be 0x227c3c2c0f50d55 0xb7c381489f993e 0x68444f896b1413) (w 0x16fc0aa81510462 0x944411855f04d2 0x354c6a845bf83c2 0x6dc440883f0d22)) (q (w 0xa7c2df82bb058a 0x21740f087ed04c6 0x36ea2dfcdb90f86 0x157c16f82e30362) (w 0x6844b5489f9046 0x54444f8aeb85f6 0x944134815502ae 0x2cde2ed8666913f)))) (q (q (q (w 0xb1444086910d06 0x127444f8b898576 0x15ac2b787ed0b7e 0x16fe0f08db90ad2) (w 0x58244fc18f1421 0x1c0c23986f11a82 0x2174411855f11d2 0x335c26c83009907)) (q (w 0x1a444408c8303ce 0xb7416f82e30d12 0x217424e82510ad6 0x3cc386823e9907) (w 0x8240f3813901ea 0xbec17e896b051e 0x9ac134802f1906 0x7841288db91046))) (q (q (w 0x127c25185bf033e 0x15bc5c4885d1b6e 0x7846dc85690ad6 0x14ca0f0cdb7093a) (w 0x40211fc20f042e 0x134460745bf81ce 0xbf409c85388e1b 0x78442788f310ba)) (q (w 0x25ac0d082688a73 0x333612882fb1713 0x213c4798539100a 0x4c368453983c2) (w 0x2c401786d1998a 0x22844b58269009a 0x208440282511252 0xbf409c879b00f6))))))) (q (q (q (q (q (q (w 0x213c479885d1046 0x38c496482183c2 0x14e441087ec99cf 0x5fc0c48a6e8a73) (w 0x1c3a410c56d0ad6 0x137c0f4823108e2 0x1fb442e855f05fe 0x217409c8dae94df)) (q (w 0x29bc2338bba9a83 0x20846128d4109be 0x38447987ed10ba 0x14e40f0884f100a) (w 0x2a62537c805036a 0x15a42b785e107f2 0x21cc4798d589533 0x20fc0638a991186))) (q (q (w 0x2b644b14a998fda 0x21cc0ab84f515fa 0x178430188c310d2 0x346c23384690cda) (w 0x15a42b78d4109be 0xb0c15d81e1109e 0x6dc41f82c51102 0x21f4537885d0a72)) (q (w 0x7844278a990f86 0x6dc16288810576 0x6de3f68a6f0a72 0x25ac46e817f1745) (w 0x1c4c036803f11e6 0x213c06380df01a6 0x29bc29cc9bb03c2 0x254c0d541b7836e)))) (q (q (q (w 0x21ca2b7c15709ea 0xcd41a385d50a6a 0x213c4108443051a 0x23cc0db849d03c2) (w 0x2fa0dbc1e1109e 0x4e463240bf81be 0x6de0db87ec83c3 0x14e44024821836a)) (q (w 0x25aa0dbc1b71042 0x208616e853982fe 0xbfc6da849d0361 0x1f343cd8139047a) (w 0x1fb42a888730b8a 0x6dc01f85690ad6 0x6c642e87c310fa 0x9ac28387c710d1))) (q (q (w 0x107c402825111ba 0xfec0db80c701c2 0x5f43e382688fdb 0x135445781c3029e) (w 0x1c4c0868bbd0266 0x94401f838103ae 0x67c402815b110a 0xfc55541d78362)) (q (w 0x82415e8d2089ab 0xbfc17e80f30476 0x4dc16e88a1051a 0x13543cd80a10272) (w 0xe040ee81d7004e 0x94466c88230abe 0x20442e880507f6 0x33746db849d0362))))) (q (q (q (q (w 0x2860d8884f0fda 0x1b401f8095136d 0x185453541d78362 0x9a40658c8283bb) (w 0x21a43e382fd04d6 0x4e40ee88730a9a 0x128c24f81d70f36 0x56c44280a11b6e)) (q (w 0x1fb466e880504a2 0x213c0d8819f036e 0x28642e87c310fa 0x2fc46e806d1745) (w 0x1aaa05fc03f018e 0x2fc4dd415b8196 0x2014479896b02fe 0x2860d880a1036a))) (q (q (w 0x119c1aa8385084d 0x22142718c9b03ba 0xf5c3cd84a50272 0x15ac2e287cd1b6e) (w 0x21cc01f856d0ad2 0x6dc050883f1296 0x213c3e1887d10ba 0x20fc4a588731852)) (q (w 0x1f0c43e81b70142 0x6b201fc56b0ada 0x28619f804b00a2 0x224421b804f1a95) (w 0x271205fc00707f6 0x1c8c06680a10162 0x1c1ba872f0d96 0xa40ac81ae8363)))) (q (q (q (w 0x75e01981ae836f 0x10ea0eecbd70835 0x113c5a1423b8676 0xe0638e8375063a) (w 0xcec0d680471389 0x2b9c20d418b8316 0xc7464b4385862e 0xedc5c644d58e3a)) (q (w 0x1efa2afc4ab086e 0x1d1423c433b8676 0x2541a945698e56 0x15ae1b080ad079a) (w 0x10da2b6c36f08f1 0x353c589471399b6 0x1efe6d284ab0f37 0x1dbe3b7879b0e05))) (q (q (w 0x353c1c285cd0ced 0x1c123cdc77506ea 0xab43b685d5070a 0x42458986350b32) (w 0x4263cd86df0e12 0x31f2382c46d1661 0x11a439741098212 0x10dc68d84df075e)) (q (w 0x194a3cdc3fb09c2 0xc5c20d47c38aea 0x34e23e3cbe106ea 0x6245338c9f0ac6) (w 0x1fb602881aa8f9b 0x19d23a0c74108f1 0x2f8a402c66d0c56 0x21bc43188238d3e)))))) (q (q (q (q (q (w 0x1d943188d06907f 0x213e236870111d2 0x151a42ec6310ca5 0xc145eb48698bca) (w 0x1c04427874090e7 0xa4c0c38d168e83 0xed461582e501d6 0x6b2427c3fb0876)) (q (w 0x2f5a43ec1ab19c6 0xb45eb48818722 0x15842b389ce910b 0x18b46d58374915f) (w 0x9ba479c4a90956 0x2d324a5c2c302ba 0x23424a9c33f0e4e 0xb1c3e1496388a6))) (q (q (w 0x26de00385688f87 0x26dc1db82e51a5d 0x26de1fd84370722 0x1c8c05d8acb067d) (w 0xedc1ba872f0d6a 0x26dc0278b8d0c5a 0x10741c8800712c6 0x107c18c8891086e)) (q (w 0xb2c17d496387f6 0x95c59381a902a6 0x13d40c485d9050e 0x3cc3588d170e22) (w 0x11b421b804f000e 0x22441fd836f08a6 0xbbc4e142878632 0xd72165c6150b56)))) (q (q (q (w 0x1314622471187e6 0x1c424e1c88b136f 0xfec21b8335062a 0x13c19b87cc94d7) (w 0x34d41f5835c94df 0x16742a085f31356 0x355442c83ad0c2a 0xa1c535886314de)) (q (w 0xc54233800712c6 0x13c19a841d0722 0x107c18c8891086e 0x1bc3bc428787f6) (w 0x2ec3e68d1692c7 0xdc41b985650bb2 0x1c18c82870ace 0x13c20e841f0722))) (q (q (w 0xa1e44883fb086e 0x344c19f85290bb1 0x1d0c23c836f08a6 0x2ec38a87170e3e) (w 0xe440038bd7063a 0x2f5a1b7c437009e 0xfec1b7437181e6 0x18ec3c6436f9122)) (q (w 0x3552535c6930e2f 0x257401680331b26 0x29be2368b8d076e 0x19ea54ccb690a89) (w 0x1c9c17280eb17b6 0xcc0d78a57164e 0x10dc027836f005a 0x1c537889107f6))))) (q (q (q (q (w 0xfec21b804f0722 0x1c1b8436f9122 0x1ffa537c04f0722 0x1ff4404880b14d6) (w 0x2b2e65c88589557 0x5fc0c4871110c6 0x29bc01680330356 0x10dc19a83151122)) (q (w 0x1d021b7c36f07f6 0x1d0623688e9057e 0x2f5a42ec2bf10b9 0x2566442818912b2) (w 0xfec20e836f083d 0x13e451a436f850e 0x53c14481aa946b 0x194c07082bb0502))) (q (q (w 0x220c34c871710fe 0x1074233889115ca 0x1764127860b0ac2 0x22142b383fb0aca) (w 0x200c43385d90176 0xdbc2b3856510b6 0x107c1c88007050e 0xfec21b804f083a)) (q (w 0x61447442879122 0x684286436f866e 0x95c156828d0b9a 0x29be59382f705f2) (w 0x1c1c17d82a70bb1 0x60414582890a06 0xad453781ad035e 0x1e6c09c8d2b1b2a)))) (q (q (q (w 0x1ac43b586db0172 0x1c07986b50d56 0xfec21b804f0722 0xc6423884691122) (w 0x6ac1458d2e8db7 0x2f5c6aa8033076e 0x13c0798959110a 0x75e01681d694df)) (q (w 0x10dc1c8846914dd 0x29be003889107f6 0x21da573cd0b0f41 0x2b9c5958b319972) (w 0x6bc0d5823d02fe 0x25644428bd70066 0xc54233800701e6 0x11c402783350722))) (q (q (w 0x13e44588516969b 0x1ffc301888d1002 0xc4ac4b699012 0x2d345b4895d1aaa) (w 0xc5400386db14de 0xfec21b804f0722 0x1b6e23884691122 0x53c56188850355)) (q (w 0x93c05d82810512 0x176430380e105ae 0x159c2b2880310fe 0x13c14384710db6) (w 0x107420f84370722 0xa1e00383fb1122 0x2f8236dc3b71009 0x15c458548858d6a)))))))))) (q (q (q (q (w 0x2bda537c66b082e 0xbc0d74af78052 0x35ec6a74b0b8052 0x84c05f8b0b046e) (w 0xb9433d89b5076e 0x2b941fd843701d6 0x29ba5a6c28714ae 0x218c41f82d70d3e)) (q (w 0x24b43d0483f9656 0x159c2b285d894df 0x29bc4db8aca96d3 0x6ac11e817f0312) (w 0x2fc014802f1616 0x10dc19a8467018e 0x8cc3814a6f87f6 0x544161826e8467))) (q (q (w 0x2c9c1618c509597 0x2e8e35586b10e06 0x2eee1db80311a2d 0x19e41db863306e9) (w 0x55c5eb4bdb8cf6 0x10dc02780f311ba 0x107420f83911122 0x6045d14be387f6)) (q (w 0x13c0038a5712f2 0x2b9444883fb086e 0x2e8e5a680c90196 0x1e1c13781f30569) (w 0x5545f142b582ae 0x1c5a68ba311ba 0x2e8e0038d4a969b 0xa8c33c4be3809e)))) (q (q (q (w 0x13e464d42a38c6a 0x1c6418e4c2b8b3a 0x11e61c884790e8a 0x50a38cc72d0015) (w 0xc744ae8715066e 0xe4423c864d0bb2 0x11d4236872e8287 0x8ce11c82328e8b)) (q (w 0x146a11cc49110ad 0x34ac0d54c658af6 0x1aac38182330412 0xda42b64233800e) (w 0x6a40c087028adb 0x1074440841e9907 0x325e0c48c1c9103 0x7761b4856d03b9))) (q (q (w 0xa9e22982a70ead 0x114e30186630a3d 0x336e065815511b9 0x336c1fd8bb71101) (w 0xaf45938c829a0f 0x34e612882690586 0x77635a874703b9 0x9445b48151192d)) (w 0x1c1fd81dd1a2e 0x1a83 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144296340689158281091032394228289358675972),(3,67),(5,222108194734179),(6,125908847091925),(7,218259904036963),(8,53881573187643),(9,1805979735667294212),(10,8523422683936004055175),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,657604719426961424),(27,16510574807),(31,235),(33,66800715437450194964250757),(41,15101100168),(47,968365188880334983),(56,9150242661430939549736),(58,114361021636741),(80,98531291680769657035685929),(83,792728651904958600),(89,10404378035472652779547),(92,155037179535383),(95,3468379745757710950404),(96,628949711360505988119847665819),(110,9002970490152766840979),(117,572014334193623081),(120,117112082702469),(130,12349415572),(132,357262081580970544754882449199973575499930889538801245041234922536978),(137,9224371956933029675155),(141,77682892686567403640914055),(158,140754602811568),(159,224307217989731),(160,9445877009802451091630),(161,9683563515261041362980149100702408300282771816452),(162,16980598997),(173,119989023840511190087385094),(176,10773348923201055662084),(177,10773348927599370608644),(187,810742502202318980),(188,1026915284316102788),(189,1026919682362613892),(190,1026919682631049348),(197,31435871731119442756968455),(200,10847144907794660253702),(205,95668787273862),(206,126455515504774),(216,9683608124917716708978354171954023709796573814788),(218,1482921),(219,3837377657284981858309),(222,463926290513526825),(229,9445872513900345041084),(231,1806001728584532012),(235,468412297619251205),(238,20605062413336741439133076554088759300),(240,53330475032593),(252,140753461969069),(264,3355828239),(266,120960574922900),(275,8634076146570498359444),(278,9408695258289840373902),(281,17614380458364770611592071022116913156),(284,1139536064882180192),(285,463918595878076423),(287,468430992672546863),(304,1148555356550946997),(315,17114800341),(316,846777897163456660),(317,468429893160902701),(321,846777897163497605),(323,31435539689726116253474836),(337,69825297096763),(339,15053110685878018875453),(340,155037179830299),(345,139652876320910),(346,901257829137542566309928443924),(347,1384469),(357,1153061709319823535),(368,14905541226988338266156),(385,80273342496835),(389,216060880781411),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(397,3431436709216217350150),(398,1459221259950268420),(409,1026937276964839556),(412,468430992672677895),(413,4464575992130507022343),(414,1468220762757849094),(415,1468229558850871302),(423,14430101639),(424,109412279713926),(425,1035945575865442438),(438,15369674899),(439,144296839210555928168030771995941166981159),(440,247614304797868557027942383620),(442,15053020595190753755202),(444,923326993851793540),(446,932334193106534532),(448,8275485591804860788177345702281220),(449,986377388634980484),(450,3837377684775725842509),(451,119860593524899),(465,1067478470241157318),(466,76473782349974640693780562),(479,38387453479846891496267846),(480,1507463),(493,563003284902903825),(514,1751951388109856789),(521,981902380739747986),(523,77380587498732848476881044),(531,120960574849172),(535,1130537661654278292),(537,9445872513900344942653),(543,1121523314164293729),(545,14899929286),(548,17114521735),(553,76473007717346079250292900),(554,52232909922324),(559,5213203264276220065956782671282351),(571,262472305979671137239970709570),(572,37480390189264943884836868),(601,140204444541154),(618,67793163348704680587203968074812768260),(635,1121517267924459668),(640,37782953708079925550268453),(653,129757741613220),(656,8254898198),(668,11207688245),(670,12950091770787864870978),(674,130857387475110),(676,125906229469331),(687,572025877991931983),(692,307041169819187842248950251586),(693,69521130771161211678630024),(694,1567320846489067599),(695,32040371606481295229919270),(699,1639370194458083372),(700,1648386740299874350),(711,1135037413527748780),(715,1648386740300070990),(716,1648378493358686254),(717,8117526758669507674244),(727,1144045712428351662),(735,117110337503365),(782,311992929939422362203222278210),(784,13960265873),(785,140204713124024),(787,75264709141078651300274302),(788,17181909176),(796,14905536733288342437946),(801,1148553160883421371),(802,74357940935341590908985522),(803,140204712976574),(821,1153060608667254972),(823,140202162667727),(830,38387453524891684802445374),(831,69827377725500),(832,1319612968828518444),(836,1153061708313116862),(837,125355601207437),(850,1751936540138848260),(851,1121531005711491109),(852,1769950938648330244),(853,1787965337157812228),(854,1121526064957112516),(855,1751958533056086060),(856,1823994134176776196),(857,3318039),(858,1842008532686258180),(859,945855437886095507),(862,3252489),(863,130857387729111),(866,3252501),(868,3318037),(869,3350805),(871,3252503),(872,25994340371182922812669956),(873,139104663568468),(874,3350807),(875,3186971),(876,3219739),(877,5132053815797784654234914101256263),(878,3318043),(879,3350811),(884,3318049),(885,3350817),(887,3219749),(888,3252517),(889,3285285),(891,3350821),(893,3252519),(895,1769972931565568044),(896,14352044320389790793794),(897,1783483730447679532),(898,68725584339004),(899,1819512527466643500),(900,1842030525603495980),(901,140204712960220),(902,1148555359436857534),(903,37480611392548597437677612),(904,15101116612),(905,98531217857769513719308294),(907,1153061709319807196),(908,262474119626695511910847709250),(909,3318085),(911,3187015),(913,3252551),(914,3285319),(915,3318087),(917,14794766178158820032578),(918,14942340130748496445506),(919,14610298737421724516418),(920,14757800630218742456338),(921,99515802632276),(922,140204444541112),(923,32039854998555396720312336),(924,3318097),(926,140202833838287),(927,990910129817288885),(928,170158797759892054830374718422154322755628),(930,119688268305299409180672066),(935,3318111),(936,1153060607928934576),(938,14757962780698666025018),(939,15053110685878018850874),(940,14499708363666732302394),(941,80273342496875),(942,756685010740740136),(951,8032148671856337681366504849129516),(952,1026900988382969956),(955,954843394345042004),(956,1134987379439861884),(957,1143994578694602878),(958,963850593599782998),(959,1035908187637710950),(960,1008886589873487968),(961,810728206269186100),(962,14647106643978392584196),(963,3984965149811403989012),(966,1153060609606852828),(967,604183958513249628683049336892),(973,980480551227332701892322541600),(977,544992186539229222),(979,544996034964398118),(981,563003285440184340),(982,3984965149812410720297),(984,3837377668281373466665),(985,936844941103079560),(987,1139531666433941652),(989,120960573808661),(991,67133437463521998369287479569699708972),(993,68727664844845),(995,8275485592107166052579144664465474),(996,136905574113464),(998,17115859191956264768328787596886982660),(999,1153060607123661005),(1001,1153060608197230779),(1003,140752589652175),(1007,15503990919),(1014,3837242545447534395399),(1019,2150098844208105591415719610859524),(1026,626471413061253009550160543838),(1031,125908377272456),(1033,9003038029852519579796),(1035,1117012568181407864),(1036,1507497),(1037,15369773189),(1038,15101100201),(1039,9408893443614701092999),(1040,12819161141),(1041,139103590686901),(1042,959359089606967336),(1043,1153061708178972848),(1045,1116972980930379896),(1047,1153045214564942031),(1049,140204712960181),(1055,626464157476869180407486873668),(1063,2576123539907131835083258083819524),(1070,8389492795),(1076,1130530515231228070),(1081,3689691126247949647876),(1086,722988418703555085364703068164),(1088,247613700556306142509884555268),(1090,2150175606465360032561454028734468),(1094,463924093772251215),(1095,69827377741886),(1096,51682885672982),(1097,95118830026900),(1098,68726255427661),(1099,69825297276990),(1100,108313439240333),(1101,8523595798),(1102,1013432525396541492),(1103,57181517570055),(1104,4161183766),(1105,1148557009912430812),(1106,9445881522748330311893),(1107,50583374045204),(1108,17114521810),(1109,103366240919692),(1110,15101255887),(1111,8389484597),(1112,1067452076055625780),(1113,495453140528439366),(1114,120960709206197),(1115,51682885673030),(1116,114358941237381),(1117,140754200477909),(1118,101716973256744),(1119,77380661348783180349800610),(1120,1139544861513105604),(1121,15503909074),(1122,968383332164452484),(1123,139102516822221),(1124,101712879058984),(1125,9445881522748867313852),(1126,120960574963893),(1127,14899929223),(1128,8523825246),(1129,8412724170455587283040),(1130,9113790554088039424148),(1131,3173137230899041058820),(1132,101166412357777),(1133,17181712604),(1134,3557064724),(1135,136905774579798),(1136,136905640345652),(1137,17114521798),(1138,1153060608197492924),(1139,1143996227424780340),(1140,262470492037476332793191841836),(1141,9408915966558156980386),(1142,139104663568436),(1143,1098981675520925843),(1144,15053034108739421585474),(1145,1010197460063806521014512951362),(1146,633901773896631307477961785506),(1147,140754468692149),(1148,91817744515134),(1149,963872030854643752),(1150,9999908916),(1151,8449455565305607004329),(1152,13758939272),(1153,1212551),(1154,1153060607593390268),(1155,140754468577468),(1156,135254360342663),(1157,1842030525804879918),(1158,101166412488840),(1159,1153060607592603709),(1160,47834460618772),(1161,1053968221987332231),(1162,15101255878),(1163,69825498669118),(1164,1153060608801546448),(1165,382843355748802580),(1166,140754602959056),(1167,125909249728676),(1168,1144045712428294318),(1169,9445786931761113522373),(1170,1126021967399051411),(1171,69825498636310),(1172,4026966036),(1173,14295867540),(1174,1212561),(1175,1121512867863625780),(1176,15101255815),(1177,8523235366),(1178,8523849822),(1179,16980386012),(1180,1135011022027194523),(1181,16980287698),(1182,1139536614974136484),(1183,13758922888),(1184,14295867528),(1185,68725651243059),(1186,12818202662),(1187,13540387581146570522690),(1188,274854729019115366590001463342),(1189,55528894341140),(1190,68726725238869),(1191,9445881522749001547998),(1192,262468981064678267941168398340),(1193,4095636594411230838790),(1194,9335106447525834768546),(1195,9002970490152766119957),(1196,2109625644653816218676737496727558),(1197,4026966052),(1198,262473514794756239832709087236),(1199,572010484829143110),(1200,53332488618001),(1201,1134987379641188476),(1202,16980336855),(1203,9335151505515361181892),(1204,495453140528119846),(1205,4161183782),(1206,1139539361270186146),(1207,77682671420237203461447816),(1208,563007134804648013),(1209,73753182891143736221933650),(1210,3837377660034230853670),(1211,69827377856604),(1212,8523259942),(1213,9445804936808337743964),(1214,68723033915412),(1215,123709823836368),(1216,9445804942310728138925),(1217,77380550686334786272362700),(1218,101716705206406),(1219,1148555905367113890),(1220,959367887847833764),(1221,114905475416096),(1222,68727664771125),(1223,69827377725493),(1224,486445941139071012),(1225,14899724475),(1226,572010484829167686),(1227,563003285440184388),(1228,563017029805252677),(1229,8634116660276118233255),(1230,68726725247027),(1231,4612172464368527114300),(1232,1053946228801650850),(1233,21104030009139818081447655068085469228),(1234,68725651431484),(1235,563000536661000252),(1236,141303955308668),(1237,140202498285778),(1238,604183654732200676539210301572),(1239,117112082825397),(1240,108307600261140),(1241,69825297104947),(1242,69825297104934),(1243,17114603740),(1244,114360551874702),(1245,1384596),(1246,1148553160883396798),(1247,122602056810528),(1248,2072801),(1249,1135030815920472188),(1250,47834460635158),(1251,38387896255756103330676780),(1252,3557081110),(1253,47833453740054),(1254,572010485164728352),(1255,68727664902197),(1256,120958896734355),(1257,17181909161),(1258,936845491127328910),(1259,563000534983155732),(1260,936843839980814476),(1261,9371909852130196578344),(1262,115460667506835),(1263,16711491732),(1264,32988100558865),(1265,136905708183736),(1266,1144030859222229030),(1267,69827377766487),(1268,16980304085),(1269,120960977436820),(1270,139104933036276),(1271,139104933019879),(1272,81919790981202),(1273,563017030140862524),(1274,136905708183721),(1275,17114767575),(1276,136905707946165),(1277,16712122549),(1278,13960249477),(1279,114905475432480),(1280,140753461944496),(1281,936845491261546632),(1282,1121523316177813670),(1283,990895283725566097),(1284,1783483730783223852),(1285,127008694296791),(1286,135254360244371),(1287,314470321470415540720478142508),(1288,468430991934144519),(1289,140752589652173),(1290,140754468741325),(1291,9445872513900344090685),(1292,17181712591),(1293,140752589553869),(1294,9076870067985174544455),(1295,136905708314808),(1296,136904701681848),(1297,16711950520),(1298,454910295165779973),(1299,1108012517093662791),(1300,120958897053844),(1301,1153060609606852796),(1302,1108012517093875847),(1303,122058542801031),(1304,9003002017000365129797),(1305,1022420481855627428),(1306,1148544913942036646),(1307,1022418282630906004),(1308,8781690634858913120422),(1309,118211795779765),(1310,1148548762367180966),(1311,140202833797318),(1312,127008962699430),(1313,1026917481862799460),(1314,495453140528439334),(1315,127007552766087),(1316,468430992873930790),(1317,15101116552),(1318,9335174021313602404500),(1319,134155788370125),(1320,1108016365720871110),(1321,9002970490149545255045),(1322,69827377872958),(1323,8523595835),(1324,77380661402821425928437922),(1325,9261364533069014925476),(1326,633902378211967181993612247202),(1327,743151119899574340),(1328,9445881522747390746814),(1329,495453140528414761),(1330,138005219827910),(1331,60480052568105),(1332,454896551270432809),(1333,1148557008570163420),(1334,14429888659),(1335,20937450541924105502999265890078629909),(1336,4160929811),(1337,81919321194564),(1338,53332421550148),(1339,572010485097603104),(1340,140204712845502),(1341,1130538761300140230),(1342,4501496501875354673202),(1343,68723637919792),(1344,9445872510600199241915),(1345,122058542555271),(1346,9076766473642228793406),(1347,468430992672604201),(1348,56631627399209),(1349,139102516822197),(1350,77380587633871627382005948),(1351,1117015317564457080),(1352,8523227183),(1353,27490542338055),(1354,1144034165945630846),(1355,8302034746641488691220),(1356,8523287566048020906046),(1357,77078097870495646521802942),(1358,16912310332),(1359,8389484636),(1360,67076786634811),(1361,14430101702),(1362,8389361723),(1363,9408965508355497582782),(1364,9150521906049252991096),(1365,66497561474192869528698932),(1366,69827176046639),(1367,6174711875),(1368,69825296998447),(1369,8523702334),(1370,2150175606465360032561456914800686),(1371,37480722203628425615786033),(1372,3984965149810598518789),(1373,127008492937429),(1374,1639378441399271473),(1375,1148557009711120606),(1376,1148557009711063262),(1377,58830852235300),(1378,1148557008100319422),(1379,572014334193483817),(1380,3288719382),(1381,29140078370836),(1382,68725181653069),(1383,68725651152941),(1384,468430992672219143),(1385,468430992873758767),(1386,486445941273698340),(1387,262473817100029646078455365636),(1388,3837386691975785865248),(1389,1135029716073300092),(1390,1153061707843240112),(1391,486445941273698372),(1392,468429892825489444),(1393,37480722140567033904218156),(1394,8523702366),(1395,1144023170157625360),(1396,1765467134257324038),(1397,279256165802909733),(1398,136351522816148),(1399,140203236540631),(1400,136903493329060),(1401,69827377455136),(1402,108312969494662),(1403,468396903785209861),(1404,1026940575633997924),(1405,123314455468331288261861442),(1406,544994935452770340),(1407,15503909077),(1408,1148557009576755388),(1409,1148557007965880501),(1410,1148556458747240655),(1411,626473226745202394264494555204),(1412,14430027871),(1413,468400752277233669),(1414,7932671966029300613161),(1415,572024229395554366),(1416,58830852235332),(1417,69826370846779),(1418,9445881522749001441487),(1419,9445881522748866920621),(1420,77078356106898279945904290),(1421,113811265822860),(1422,70730204196258027511496836),(1423,1026937276561793160),(1424,269902968788186869195566759980),(1425,1837529677708247086),(1426,1148553160413692070),(1427,1819512527466668073),(1428,69822209974304),(1429,140204712886453),(1430,140204712566957),(1431,981902380337037398),(1432,9408974493560760926310),(1433,563005484933161020),(1434,140203236507863),(1435,9445872513900546457788),(1436,8389091360),(1437,9408947493957323702462),(1438,140202162667718),(1439,140202162692231),(1440,2576128491365168170659189658861612),(1441,50583642480708),(1442,1139547059999326328),(1443,626471413061316077540284399778),(1444,1117010918779699320),(1445,468430992873914404),(1446,4685941420766358315049),(1447,56631627472937),(1448,14899929159),(1449,42540427923887284243059351183133474978),(1450,127008023117960),(1451,136354073288824),(1452,463926291520102436),(1453,1035953266741813289),(1454,1148554809681100897),(1455,77380661402830224773333190),(1456,77380661402821424921804962),(1457,122408425186410819356295234),(1458,1143981382944251966),(1459,1004420928631717972),(1460,7181320242),(1461,8412670174545702879364),(1462,563003286044188704),(1463,1098981675520925859),(1464,1108007568553951303),(1465,9076838537839242690726),(1466,118211795656837),(1467,114362967720069),(1468,68726725247067),(1469,15503966423),(1470,135254360342735),(1471,1026937276561686660),(1472,9076838540037124849798),(1473,13960265861),(1474,1026937277233332422),(1475,468430989316923428),(1476,2287666510258040610857),(1477,1040453574143000708),(1478,69827377872990),(1479,8486529173794392449040),(1480,990904630581035153),(1481,1153061709319676109),(1482,114360954527884),(1483,1153061709118619823),(1484,17114800372),(1485,68722698330144),(1486,4021863141561068068946),(1487,3837386693622704234528),(1488,1507349),(1489,234199826416320516),(1490,1468220762757849127),(1491,4021840609817492029444),(1492,269901155104287026273338302525),(1493,4021863141561068118101),(1494,6912622639),(1495,56628204453895),(1496,468430992672694351),(1497,140202431144134),(1498,1148553160413692102),(1499,55528894308372),(1500,8117526753722108256404),(1501,274853518949503037197898629126),(1502,999912377309855878),(1503,1013430323017547910),(1504,1035945575395221638),(1505,1121513419298078868),(1506,9335178535360133865692),(1507,122601385640006),(1508,140202833854684),(1509,1153047412648550576),(1510,139104933036216),(1511,17114800312),(1512,950348591616041092),(1513,6198763614035793461288),(1514,14429511775),(1515,30225949706249592599789572),(1516,936845491127328904),(1517,1010197459362776192571587182654),(1518,1099004218327867565),(1519,92368977051688),(1520,123314344747336099095494722),(1521,319784162389303300),(1522,1099008066954502308),(1523,12349218949),(1524,1121527164602982497),(1525,140753327890608),(1526,68725651120160),(1527,17181712606),(1528,140754468642997),(1529,810740302977540228),(1530,981901280825409620),(1531,1121517267790217349),(1532,56628204609558),(1533,9408893419422357930129),(1534,454892702778163205),(1535,1121520017173348560),(1536,9408979023553500029150),(1537,123709958095053),(1538,1153061707239112879),(1539,131406539243695),(1540,16980287621),(1541,14765695109),(1542,1148541614937571473),(1543,1148555359436914878),(1544,1187973),(1545,1108016365720846543),(1546,140203236540623),(1547,122059683774639),(1548,116558232862804),(1549,1153061709118496990),(1550,2150190453584290749503065928286212),(1551,17114521813),(1552,133),(1553,67076786634805),(1554,4094124070),(1555,123709823836367),(1556,130857387704535),(1557,140203236565190),(1558,16644472980),(1559,16980582569),(1560,1153061707440578750),(1561,633901773380122498155723169954),(1562,17114603728),(1563,1153051260939018415),(1564,125908377288852),(1565,468430989384081446),(1566,1067452079008948356),(1567,1153061708313141438),(1568,140754602811582),(1569,1139548160517644476),(1570,15101313244),(1571,15101296855),(1572,136905708437673),(1573,1153060607593193645),(1574,1040432680737775752),(1575,140204713099439),(1576,8523317296),(1577,9445804952206936891567),(1578,101166412365969),(1579,112711754195080),(1580,140754200461543),(1581,8523317280),(1582,1098995421161300116),(1583,936841640957542536),(1584,68723637919776),(1585,139104932913336),(1586,139103590449316),(1587,9371702663459204046949),(1588,125908847075476),(1589,140754200477925),(1590,8523825262),(1591,122060220784775),(1592,1745032),(1593,16980582615),(1594,9187532518028922773672),(1595,136905574064343),(1596,1139544861513105572),(1597,8523259926),(1598,311992929976338370547801489474),(1599,1098999269652856979),(1600,139102651064525),(1601,980480551485424967894442516516),(1602,572013784035156009),(1603,1153052360450580625),(1604,8523726942),(1605,81917643235378),(1606,1114133),(1607,13960249513),(1608,123709823779023),(1609,1212425),(1610,76771438557433324471173196),(1611,2150190453584290749504715195727876),(1612,135254830178519),(1613,1148548762367180998),(1614,68726725247029),(1615,5838782483),(1616,15503909011),(1617,1507509),(1618,9187532518029124100264),(1619,16711868597),(1620,563017029335531597),(1621,140753327743152),(1622,140204712845487),(1623,10000244789),(1624,125908511531215),(1625,129757741613093),(1626,1153051260871901359),(1627,2435204416456364179460),(1628,140203236311206),(1629,314468809833471633322033012780),(1630,73753182891143742128226472),(1631,15089819494550180372486),(1632,563003285440069692),(1633,1053966022494265479),(1634,1252047979570151442),(1635,5192923331761572821935160869372066),(1636,170161456337575601869779096912309474443270),(1637,12349243537),(1638,34088887427113),(1639,418881499220639797),(1640,1157562007659970644),(1641,15053110685878018891834),(1642,563000534983090213),(1643,563000534513369133),(1644,47834259144711),(1645,46732801286149),(1646,12148088980),(1647,772470550095933517331647990608296416822087462681416089604),(1648,572010484829167638),(1649,10773348927599706152964),(1650,14315123789751604518916),(1651,1745041),(1652,121504558719036),(1653,101166882300068),(1654,572025879535558743),(1655,25994783133581884581265412),(1656,2028404386586195586889184733970438),(1657,69827377406000),(1658,17181909173),(1659,140203236565207),(1660,8523413693780387496070),(1661,139104932864184),(1662,1139536614974202029),(1663,12349513875),(1664,77078245480481981489201327),(1665,563003285574426644),(1666,110016824845891427021455428),(1667,215427258944531909753652264966),(1668,3210030734989714432004),(1669,13289160849),(1670,140752589668557),(1671,68727664771117),(1672,122060220301447),(1673,69826371084375),(1674,69826370846742),(1675,30830486412040401280090116),(1676,2576128491667288936085707345477676),(1677,53332622811168),(1678,136349442162808),(1679,252559716987521837668862312452),(1680,262463237744553761983627837444),(1681,1652857348336697348),(1682,2150158271677774314969489413120046),(1683,1639378441399214124),(1684,130855843766437),(1685,2435051291319650533380),(1686,247607956756593339174915981316),(1687,572017631654699070),(1688,572017632325853246),(1689,136905774579814),(1690,1008926177124515936),(1691,140754468847821),(1692,122116118079822663273226276),(1693,1819512527600820256),(1694,1153060608197394608),(1695,454892702778335252),(1696,11327752857257310123510784985268923563153394024452),(1697,828759099802173573),(1698,2028404386586195586886435954900998),(1699,2576175536713549185944262510354485),(1700,1040455773166313607),(1701,2435204417556077133828),(1702,119687567288493311217205314),(1703,1648378493358686257),(1706,262474119257666047147430658054),(1708,56629010014249),(1709,2150158273491163044391430826115076),(1710,1108020213407473862),(1711,136904567349432),(1712,1098979476296319140),(1713,468430989316923400),(1714,9445881521099197178046),(1715,2535563670948496279326199804018734),(1716,572023680042319913),(1717,56630687637523),(1718,549493036447842323),(1719,51682885648403),(1720,3173137246292539392004),(1721,74772965417045),(1722,122058542735495),(1723,1035945575865442471),(1724,1108003719927357575),(1725,1652879341253935148),(1726,1144036364498878599),(1727,103364026269789),(1728,69827377856572),(1729,50583374045252),(1730,136903493566660),(1731,4161232934),(1732,572024229798355023),(1733,572025878663045180),(1734,1002768005627685544232784904196),(1735,123709488275664),(1736,1643872141999194156),(1738,468429889603969032),(1739,3837377684775725506565),(1740,4464575992130506661895),(1741,563017030879060045),(1742,2150098843603384418182525842767876),(1743,68726725271643),(1744,698235057715145910666859528210),(1745,262474118076930293647676858374),(1746,1819524075560099884),(1747,927837190683222150),(1748,982955826473932651420346269719),(1749,563017029469773901),(1750,66498447197157975984832644),(1753,9933299847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751177,get4 s2751177 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751177 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a40f48c250465 0x345c0c48d410352 0x9445b4800703ba 0x55c69c4d4187f6) (w 0x9445b48d411aa3 0x1c35586b107f6 0xaac17187029a83 0x2c11e85d905f6)) (q (w 0x54469d8c970276 0x2da40038d39058a 0xfec6a9c6e504a2 0x354400386ab0d62) (w 0x1aac3588d071a82 0xfec1288b6919b6 0x350607a80f3000e 0x1f0443284c5117d))) (q (q (w 0x299a6a8c03f10de 0xaac2ec4d578af2 0xa2c17d4d93851a 0x350405f82869b5f) (w 0x36c644883fb086e 0x36c40188a6f0835 0x224421b8d41050e 0x21fa537cb4d07f6)) (q (w 0x350644188670e16 0x1c02780f31a0d 0x10641fd84371122 0x6b41338dae9a0f) (w 0x1e6c09c8d2b1a72 0x2c406586b10d56 0xfec21b804f000e 0x9445b44d2b9122)))) (q (q (q (w 0x34ae1fd8d2b1b5f 0x94c15e82f71711 0x1ac43558b270f36 0x13c00380b10196) (w 0x34ac6a083fb086e 0x341c20f84671122 0xe2c26e4b8987f6 0x106c05880cb17ae)) (q (w 0x13c0038b89083a 0x29bc44883fb086e 0xe2c26a4b89969a 0x13740658cbf075e) (w 0x11c420e841b153e 0x224421b804f1712 0x1356537800707f6 0x202c3ff870b1011))) (q (q (w 0x13e443483a49713 0x21bc43c8ae705ae 0x2cc444548699656 0xcd45c4818910d2) (w 0x6ac21b823d02fe 0x2fc014802f035e 0x119c0638b4d07f6 0x13541438a6f08e2)) (q (w 0x106c01880be90d3 0xa1c4348ae787f6 0x1dac15a44d589aa 0x11c418c82550d6a) (w 0x107420f826d08de 0x34e215ac157000e 0x13c434c6b10d56 0x1c44883fb086e))))) (q (q (q (q (w 0x13c15a80cb0192 0x55c56184371122 0xad626a83fb14de 0x2e415682f909c1) (w 0xebc3b286d70516 0x82455b8abd15c6 0x6ac2ea85cd03d6 0xbc0db8d971572)) (q (w 0x11a423780bf0052 0xa1c26a8a6f000e 0xfec21b8891056a 0x2e615a828715ce) (w 0x29bc05c847115cd 0x23aa05cc2b5050e 0x179c52c894f055e 0x319428b814703f6))) (q (q (w 0x18ec515857b0c06 0x236a05fc691007e 0x12c3f642878922 0x13402381aa855b) (w 0x4ea156c2ad0876 0xad617d82fd047a 0x13560a882671b4a 0x12743f6c69f17dd)) (q (w 0x3112537c0b911d7 0xe45f94ab788ce 0x2b8e24884ea8073 0x2572598c0f30179) (w 0xe4423c8b4d8946 0x336c20e841f08aa 0x11e61fd825116d2 0x115c3a981dd095d)))) (q (q (q (w 0x325c09f85d909aa 0x32fc5b48d3902a2 0x1a9437086ab0d62 0x94466c84790192) (w 0x77666d800707f6 0x4fc2ec82ab0ead 0x1356128896b0a6e 0xbea0eec1dd0171)) (q (w 0x10ec26a828b0342 0x99c64b833f0b2e 0x1ca43588d3902a2 0x128c24f84a50eea) (w 0x3243558b69197e 0x94466c8cdb08f2 0x16746b2447987f6 0x1c23c81dc89ab))) (q (q (w 0x32443441dd8172 0x33640ee815711ba 0xfec1288cdb16d2 0xe4c2bb41dd800e) (w 0xb1466b84798cae 0x115c2ec45978ed6 0x185427c8b2490d3 0x15dc0078766964b)) (q (w 0x194a5f9c5d90ecf 0x10ea3b3c5d90ece 0x11c423a814306e2 0x107420f845504d6) (w 0x94466c8b6919b6 0x62429b414387f6 0x1ac42388d5286e3 0x33640a180c90d56)))))) (q (q (q (q (q (w 0x336c00383fb04a2 0x325c2cb841a992f 0x2e40038143197e 0xfec1288cd903ba) (w 0x25d4105896a8287 0xb2435887070302 0x237413480c90582 0x2da466c814302ae)) (q (w 0xfec0ee825119b6 0x1a7c4314143800e 0x1a7c3fe41dd8d22 0xc7438d86f48b2f) (w 0x10ec023804d10fa 0x257438dc001076a 0x1c4ae40018002 0x145a683c031192f))) (q (q (w 0x179c28b4d2b8bda 0x2aac25585689a73 0xe4422a880308ce 0x2aae1fd841d083e) (w 0x2aaa6a0c6730bb1 0x1e346a84aab800e 0x18ec33486650406 0x1e3442b4d518c0e)) (q (w 0x354631d86911aa2 0x21bc43c84f91181 0xeec1b886071aa2 0x29ac42d4d51876a) (w 0x354464a8c7d10ce 0x29c60798a7094d7 0x6bc11b87bf164d 0x1dcc35a8033005a)))) (q (q (q (w 0x12ac000872d06ea 0x3ac5388ab30f7f 0x29ae18a8a6b05ca 0x2ace12c8d4114e1) (w 0x6ac19f82890875 0x176435a8033005a 0x12ac1fd800b1566 0xcc01681aa992b)) (q (w 0x2aaa6a0cc9f0d6a 0xe44233845514d6 0x1c1fd841d083e 0x270e4e1886094d7) (w 0x6240058ab30f7d 0x12ac39683751a82 0x29ac43f80011386 0x107c22a84670722))) (q (q (w 0x1efe00383fb083a 0x61c43ec04b10f9 0x61c43e843a94d7 0x1bbe37786a901ea) (w 0x2bb243ec58902ed 0x1efc0638aab8c36 0xcfa6a8c0b90286 0x350438f8d538312)) (q (w 0xc7437b871514d6 0x1c1b583730702 0x251434443818062 0xdc429a85910baa) (w 0x3d45eb46f78312 0xdac1c0843b0162 0x50c05c800707f6 0x354c21d43818062))))) (q (q (q (q (w 0x1c9400480f3193e 0x12bc3a4874d0dde 0x2e400383fb0702 0x2f5a1c0c0310286) (w 0xed438d843b0162 0xfec018838106d2 0x50c1c0c7bf000e 0x31c41f471b8172)) (q (w 0x1efc1fd841b08ce 0x354405c81430e36 0xb94538884e8e37 0x1c0188d090e4b) (w 0x2c2c11b86fe8e93 0x158c2cc8cb70eda 0x345412b81870302 0xb94003828f0526))) (q (q (w 0x1b9c09d82fc907f 0x176431a81cf0e1e 0xa245b4876f001e 0x6ac1188237047a) (w 0x3424014802f1616 0xb9453880eb107e 0x1efc00383fb0956 0x2e40a183810c6b)) (q (w 0x1b9e23389c28703 0x18d438d83810836 0xe0605c814307f6 0x78a31ac4f90a2d) (w 0xfc49141e3807e 0x1c6e01f896c8e1f 0x260a3b7c03f1341 0xfc45f47bf807e)))) (q (q (q (w 0x22fe01f8954909f 0x62491c03f14b9 0xfc00f4019807e 0x8e01f8022803f) (w 0x2c6240fc03f103d 0xfc5a94955807e 0x23d601f88f492db 0x244a4c1c03f1639)) (q (w 0xfc6634913807e 0x270e01f8c749343 0x329252ec03f1865 0xfc5fd4a6b807e) (w 0x2c7601f8cc29633 0x89a5a3c03f168d 0xfc4cd4227807e 0x67c3248380807f))) (q (q (w 0x2d4e12b8d929337 0x2fee64f8af70199 0x30ce0188007196d 0xe2c27182f70141) (w 0x61c000843b0526 0x1bbc3908c3301ea 0x128c003814307f6 0x10644cd80b9093e)) (q (w 0x1d642ec46ef8062 0x10ec16f8ae90616 0x2407980b514e2 0x128c32483fb0dde) (w 0x2e44cd849f094a 0x21c430a8ac08ddf 0xa142ec47599106 0x44593863905fe))))))) (q (q (q (q (q (q (w 0x2c69d8bfb0023 0x11bc5f0872d0d96 0xfec377841b09b2 0x127c25180070286) (w 0x19244cd84a50eb2 0x3502377c0b9093a 0x40058d3b0022 0x13642378be10e5a)) (q (w 0x1d64377841d083e 0x1274003814307f6 0x127c25284a30c92 0x32da008c99b0172) (w 0x2562377c00715ee 0x1bbc20e841f08de 0x440c48c9f1422 0x1c0a183fb1336))) (q (q (w 0x1bbe54f887e8023 0x58e36386f302c5 0x35524acc33f0875 0x353c33b499b876a) (w 0x176465b82851616 0x3c0c387731566 0x1d143658bfb0e5a 0xfec479862d08ea)) (q (w 0x2e422780070286 0x1dce3188aa0850b 0xab40c586f319c5 0xfec0668cb70d8e) (w 0x2fba0c5c0070286 0x62464a46f38d32 0x1e0a508cd410e46 0x45084aa18032)))) (q (q (q (w 0xfec47987450e5a 0x12ac25480070286 0x284623a862d0172 0x30ca0c5cd6b0315) (w 0x2ace5388293030e 0x195a560c49f1699 0xe2c1c984e305ea 0xc46848ab31582)) (q (w 0xfec23889970dde 0x4400381430172 0xab40b180cc9567 0xed463e41638012) (w 0x21a42574ac18876 0x73c381874d001e 0x32dc05a8c9f0302 0x342421d83b502c6))) (q (q (w 0xe4c63e4163800e 0x58c16387050cae 0xed40c58aa51566 0x106c0188d090876) (w 0x2e41fd80070286 0xfec6848ac082c7 0x113c55980070286 0x1d360b184750172)) (q (w 0x1934381800f0bb1 0x1ba45934869857e 0x1d9c17e86310276 0xa26144828b10d2) (w 0x6243a083b50876 0x2bdc1188237047a 0x58c23a874d1616 0x2acc00380b907f6))))) (q (q (q (q (w 0x34346068dac82c7 0xa0434c817102ea 0x93c30584670576 0x216c4418a9f153a) (w 0x58c4018b6910ce 0x2e424e814307f6 0x58e55980c70022 0x19dc20d85630509)) (q (w 0x18b4172874901d6 0x2e41fd81630956 0x4ec18041638286 0x1ba61718706850b) (w 0x3cc0a180011101 0x284463e83b50876 0x11d46818455083e 0x2e40038163083a))) (q (q (w 0x8f4144474187f6 0x6bc0d58231046e 0xdc43a08033005a 0x31f41da83bb0876) (w 0x340c22a841f1422 0x58c1fd841d08ea 0x2d92144c0070172 0x26c09b82dd05de)) (q (w 0x5c40ba81e30eb6 0x48c087810d0502 0x93c30582bb01c2 0x200c5b48867153a) (w 0xa243e585670ac6 0xfec0b1841d08ce 0x4405c849d0286 0x21dc19a8c2a82c7)))) (q (q (q (w 0xc4684818b0876 0x50c1fd841d0836 0x1294445886d000e 0x440cf80b90702) (w 0x2c9443b418b82c6 0x21b4144c17f0312 0x35023a4c88b0e83 0x1d245fd841f0002)) (q (w 0x62c2378be10d96 0xe0425184a5093e 0xfec008816310fe 0x67c00381430172) (w 0x6b4023843a8003 0xdbc56981a88023 0x10ec1da8d5511d2 0x14242ba82ad1a96))) (q (q (w 0x1c1432a86570c62 0x25c400381430172 0x41fd841b0632 0x176405a8cb682c7) (w 0x367c28484ff055a 0x1920c5c00708ae 0x29140d6821703c2 0x6c43848009030a)) (q (w 0x1b1459382c7019a 0x2a9418c81630d7a 0x340c6a683750e5a 0x128c24f8471132e) (w 0x1c0a180b907f6 0x2b020c2c00112e2 0x420d8c0070162 0x1abc59383b50306)))))) (q (q (q (q (q (w 0x32dc36186c90e02 0x25da008c007019a 0x2d40d8862d14fa 0xc64163818b0022) (w 0x229c20d8aa502c6 0x25c40a180b907f6 0x31f20b1c1850002 0x32ec63e4183800e)) (q (w 0x10ec0c4899a830b 0xfec00480f3193e 0x113c0008971000e 0x614084418b8172) (w 0x25c400380b907f6 0x8cc64141098002 0x13fc2ba87730363 0x6c2119c0070d56))) (q (q (w 0x8ca0d8c0070d56 0x6c2119c509055a 0x173432982bf058e 0x8620d8c2ad0a1a) (w 0xef41dd818105c6 0x1ac43a28703164e 0x1c94560436f8d56 0x140c3b9836f01ea)) (q (w 0xc6411981b102a6 0x44b8800707f6 0x62c05c844f08e2 0x368437f41b182c6) (w 0xbf409d86e30db2 0x4241da843b0516 0x6dc57b8231047a 0xab42ea84f5196e)))) (q (q (q (w 0x11c400381430a1e 0x107c0c580b9089e 0x15d432583fb0362 0x4260b1864f0002) (w 0xbc28082570021 0x25c40a185750212 0x58c0c580b9089e 0x41fd81b1083e)) (q (w 0xafc16380108213 0x107c084899f1572 0x58c227818b0362 0x25c40a180b907f6) (w 0xfcc54b40118002 0x1064238885b0213 0xfec0088b11153e 0x4600080b9093a))) (q (q (w 0x2407987cd12b1 0x284105870682c7 0x10ec12b829302a6 0x33640c382ad1b32) (w 0x1c8c0b186ab01ea 0x128c24f8d4d0e5a 0xe146cb87cc8143 0xfec27a8b4f1b32)) (q (w 0x2820b1c001000e 0xfec20d8319062e 0x62e00080070172 0x2e41fd83190141) (w 0x62c2378001000e 0x6dc55e8ab88363 0x1da40d8841f0142 0x127c0c5846f0e5a))))) (q (q (q (q (w 0x1c05c83fb0946 0x13aa050c0110002 0x165c143418b8d26 0x2840c141b18ffa) (w 0x41fd841b062e 0x1de20c1c0b9076a 0x2c7400c81b78046 0x113461a83e907be)) (q (w 0x44430888b0306 0x342421d41838142 0x106c18c81830467 0x1c0a183fb083a) (w 0x28400886e70002 0x1a44596884e8307 0x12740b18859055b 0x1ff43de81830172))) (q (q (w 0xdbe05088630286 0x6246cc8c9f196d 0x16a455f4381800e 0x34d41c088590c2a) (w 0x11343fe8b2b0932 0x12740a1886306de 0x10740c180a10172 0x41fd841b0632)) (q (w 0x8c00f877e86df 0x29bc0c143818032 0x1274156436f86de 0x1ff442c88630f7a) (w 0x58c0a180a1126e 0x60c1b78467089e 0x356c39241638172 0x40038319062e)))) (q (q (q (w 0x29c405c84ab0952 0x2b820c1c16305ca 0x20fc2b48d09005e 0x29c40c1841b083e) (w 0x12a425582e501d6 0x2e41fd80a102c6 0x4400080070286 0x127453387588143)) (q (w 0x21fc2b180010172 0x31b2000c0110142 0x4008c5630ace 0x94466c40018142) (w 0x2a8205cccbf0143 0x146a0a1c023003e 0x1e3a0b1c1670afe 0x182c13c8a370576))) (q (q (w 0xdac257418382d6 0x8c3ae42ad86d2 0xef658e836f8032 0x30121f4cb971245) (w 0x1b6645f86bd85de 0x3002373c2ef03c5 0x19a433585db0b66 0x23522d9c4ed0c76)) (q (w 0xfec05c47238bb6 0x1aac07a8ac88173 0x1c961718a7105fe 0x1d265528bed0e0d) (w 0x1d663f8874d8e4a 0xcd421d80b10199 0xc541fd808106c2 0x98c01887590062)))))))) (q (q (q (q (q (q (q (w 0x136c6a6872d0d8a 0x128c00083d70716 0x106c55788a7093e 0x332c3c4476787f6) (w 0x15d62ba86568ed3 0x1c1c68385d90c72 0xb7c17a81910a5a 0x9645388c9f05c6)) (q (w 0x1b1437d80cd0012 0x127c2518d4d0e5a 0x33743b447738062 0x43b384e30272) (w 0x5823b3c8a7018e 0x9a466b86f10a12 0x19541c985d11a9a 0x1fc43ed82c50cae))) (q (q (w 0x1c943a488088ed3 0x106c0188aaf0172 0x1cb4392c8a707f6 0xe2c26d8d4d06ea) (w 0x106c557849f0946 0x1dcc21d474987f6 0x1e3e05c87739a12 0x2abc24f84a306ea)) (q (w 0x1f361fd841b0062 0x36ac32b82f50a41 0x2abc4048d09107f 0xfec20d83930062) (w 0x46c03a830e90d3 0x24341b088d90496 0x32743cf808107ea 0xc543e6839310d2)))) (q (q (q (w 0x106c55780310ed2 0x1d24271813907f6 0x46e45380010ece 0x353439687730eb1) (w 0x1d66018849f0946 0x195c17a8d090a41 0xe2c1c98dab09c6 0x98c14b87f10eb2)) (q (w 0xfec20d8031155e 0x1cb43c787248eb3 0x127c2518d4d06ea 0x2abc45380310eb2) (w 0x1c9600083fb0836 0x16745928643007d 0xfd4125856b0c2a 0x21b43cf81630102))) (q (q (w 0x138c09c8869193a 0x1c9418b838b0726 0x10c408d87590ed2 0xc54557849d0002) (w 0x229c1fd841b0062 0x1dce3b9874c8237 0xfec20d8393107d 0x20fe2e882688f1f)) (q (w 0x21a464e8c550f3d 0x138c09c87cd0726 0x1d9c3b480c70e92 0x106c55788a70062) (w 0x1d623a4c00107f6 0x15aa3b3c8a70002 0xfd43e6c5c90b3a 0x32743cf807b0496))))) (q (q (q (q (w 0xe4c271813910d2 0x1d9c3b487250716 0xc5455780010862 0x229c1fd841b0062) (w 0x1dca08dc7490236 0x127c2518d4d0e5a 0x60c43747258062 0x98c3ac8725062e)) (q (w 0x106c18a8aaf018e 0x60e44587f307f6 0x202c05c8afb1939 0x408d888b0306) (w 0x2abc1fd841b114e 0x8ca08dc4a3093e 0xb8c1494183876a 0x32dc36180510d5e))) (q (q (w 0x1c2409f4725819a 0xb8c27f852d0e93 0x2d45388c9f0bb2 0x343c684843b0e4a) (w 0x115e63e84571b3e 0x1e3c3a5874f0e99 0xda40188d09095e 0x1c961fd841b06d6)) (q (w 0xfec20d80310305 0x6da0c1c457114e 0x35120dbc019003e 0xb1466b82690a12) (w 0x3240508251193a 0x115e1fd841b083a 0x1c08d80010306 0xfec20e841b0062)))) (q (q (q (w 0x32743924183954a 0x1c08d81830726 0x46e1fd841b083a 0x9a46a281e705f5) (w 0x44dd87f08307 0x1d2e29681908e4b 0x10d4147829105c6 0xaf416187068e9b)) (q (w 0x31c08d87248eb3 0x195208dc3fb083a 0x1d9e2848725907e 0x19542e88cb304d1) (w 0x20452547698ae2 0xb7c31c85d88ee7 0x2d4538843b0e9a 0x1c0668d090012))) (q (q (w 0x247450c83bc816b 0x1a4c0c5847d091a 0x51c13f43bd8fca 0xbbc68046398296) (w 0x2e405a474d8c2a 0x1cb41ba86c50df6 0x127c25183fb1a9a 0x92c34887cc816b)) (q (w 0x4e4040879707ea 0xc5c1c587e709c6 0x19240008431016a 0x106c0188315000e) (w 0x2fc08d83fb083a 0x106c18a811b093a 0x26ec1de46fb87f6 0x31c08d849d0002)))))) (q (q (q (q (q (w 0xef637d83fb083a 0x15ec0b18d3907d1 0x1ef4301863b0d22 0x171429d851682c7) (w 0x92c2bd83610ad6 0x4e404087a107ea 0xe2c43784e30c06 0x192421880b5062e)) (q (w 0xc418a80070236 0x107400087f30836 0x218a29dc3bd07f6 0x46c1de853b11d6) (w 0xef60da87f08237 0x2c0a29dc2df19bd 0xef236cc6910db2 0x11c423380011656))) (q (q (w 0xbbc51743bd8236 0x33743f246fb83c6 0x2c7403c875c8f1f 0x43408884e901fa) (w 0x43d287cd844e 0x1e3c66e8467093a 0xef408d800101c2 0x11c45e487fc877b)) (q (w 0xef408d8467093a 0x96429d8a708f1f 0xc6440086ab09ea 0x1fd45c486911836) (w 0xfec20f88090c76 0x37c3c180450a77 0x119c24e80c701a6 0x128c227846f0e5e)))) (q (q (q (w 0x46c1de878f0fea 0x306c19d880090d3 0x202431d853b0d22 0x9c05a841f12ba) (w 0x1cbc233849d07f6 0x1fd4251844f08de 0x1ff408d878f0002 0x2d2c400433b877a)) (q (w 0x306c20c80b5005e 0x18ec5c4853b0d22 0x11bc3fa84a30e5e 0x1e3c4048001089e) (w 0x43419d8783008a 0x21a4233849d044e 0xef43fe811b0f52 0x1a4c38d85b2816b))) (q (q (w 0x14ee2278c7c8677 0x1e3c404818b0169 0xef408d8467093a 0x34c06f8780816b) (w 0x205423a853a8317 0x78a1dec11b08e2 0xfa29dc243048e 0xb7c42c870703ca)) (q (w 0x5fc4b5853705c6 0x16ce29d81c28a6f 0x1ac408780810a6e 0x31c065814f044e) (w 0x944079892904d2 0x2054233849d0142 0xb143de80010fca 0xed421d84710776))))) (q (q (q (q (w 0x2d408d83bd07f6 0x29c41548b30877b 0x9b420f80330d56 0xfec05082510172) (w 0x1c2c42b42a98dbe 0x21c08781e28a6f 0x1b7e38d81290246 0x2f8423782a90e5d)) (q (w 0x113c05a80070946 0x32fc20f478f8236 0x31f425783910ea6 0xaa43a144af889e) (w 0x113c257856d0e8e 0x1c257c3fb0142 0x2d408d83bd0f1e 0x1d0e3768160877b))) (q (q (w 0x2aaa3a9c501133d 0x1e3e49480c71376 0x2d4434c263058a 0x1d2e3a585d891ab) (w 0x135c08d88d5095d 0x2d605a8007077a 0x2d400081b50fe5 0xb1415b8928877b)) (q (w 0x43f983bd1016 0x6d440548d5816a 0x11bc5f08d4d0552 0x1fcc08d844f0946) (w 0xaa605a88310002 0xaa41de84af1015 0x46c05a883111aa 0xfec573841c816b)))) (q (q (q (w 0x140c15385d88237 0xcc44082a98d6a 0x12be10f88be877b 0x24a420f83bd11b9) (w 0x2ff415443bd84a2 0xaa620f826d04d6 0xe2c1d7873b07b9 0x106c08d8139197e)) (q (w 0x1c26f88a709ba 0x22441fd8437009e 0x1fc40da88088a07 0x235659587da8e77) (w 0x13d42b88a5d1001 0x32dc017850f0a26 0x1ea423380070832 0x4e41fa878a8a27))) (q (q (w 0x1aac040879b06c2 0x144c20f83150632 0xcd40038b890d22 0x3cc1fd8437009e) (w 0x11c439d88d5036a 0x224428184670002 0x2241994513816a 0x1d4057836109f2)) (q (w 0x167412583f50a82 0x4e443b879f0c2a 0x1aac5f0879b111a 0x3cc1de80cb197e) (w 0x420a87f10102 0x22440278471066a 0x140c28983fb086e 0x1e6a39dc007016a))))))) (q (q (q (q (q (q (w 0x332c35587890272 0xef414f80c70196 0x11c4000861b01e6 0x10dc448804f04c6) (w 0x2d4281851307f6 0x90438d48d5800e 0xfb404480af0252 0x32e441086468483)) (q (w 0x1d4199856a9043 0x92c1fa824111b3 0x1c5c41087c50f32 0x4e421880810d22) (w 0x1aac5f0879b111a 0xef406380cb197e 0x119c19a841501e6 0x10dc448804f08e2))) (q (q (w 0x2d4281851307f6 0xef646a873b000e 0x1f92113c10d044d 0x13143e64503836a) (w 0x328c14b87a501c2 0x46c23380010a06 0x144e08687828a07 0x119c28189b70ff9)) (q (w 0x134c69a411b8236 0xef408d45038996 0xcc440411b816a 0x220238bc26d0552) (w 0x95401986530a12 0x9ac137841f0ba2 0x294142473b87f6 0x351403381ef03ce)))) (q (q (q (w 0x1d143a983af0772 0x94422b8269199e 0x1aa435586bb0dc6 0xb1439d80b10196) (w 0x440a828587f6 0x1c5c20e43b9809e 0x18dc3834457883e 0x13d45d683750bb2)) (q (w 0x5741344637866e 0x208442c46bb8586 0xfec18b86bb0c6e 0x1ac465f8251066a) (w 0x34d238bc8150196 0xd840b183e10996 0x1c5c42b8bd70712 0x43f28815062a))) (q (q (w 0x58e0658861066a 0x1aec27a83850c6d 0x1c1a31bc25107f6 0x14da38bcd45057a) (w 0x119c2b68d170c6e 0xfec04081630836 0x1ac443080010fca 0x205465f87470196)) (q (w 0xee412880f308ae 0x20544488437009e 0x46c1de80b507f6 0x124435e833a82c7) (w 0xee6052813a8677 0x13c00380010509 0x1a4c262833a850b 0x31c4dd87a50fe2))))) (q (q (q (q (w 0xfec21b82850002 0x46c0b180b51122 0x7c1b74163877a 0xcc1618d2c8677) (w 0x3cc46e826b0552 0x58c20e841f04a2 0x224421b804f050a 0xfec1de811b000e)) (q (w 0x1fca08dc0b50002 0x38408d8001020a 0x46c00087f3052e 0x44dd87f282c7) (w 0x115a142c11b018e 0x944079826b058a 0xfec21b804f1062 0x46c0b1880b1122))) (q (q (w 0x64205ac285016a 0xbac3a5411b841e 0x58e14782910ce6 0x642142c8b10b85) (w 0x1c9c19f42a98426 0xef60c886fd06df 0xa4c297821300a2 0x12ac1fd843b1a2a)) (q (w 0x115e00080b505ca 0x229c29bc467044d 0x106a2b6c0010f4a 0xfec2b680310a6e) (w 0x1d7229bc0010f4a 0x9c29b856d9206 0x12743ee88f30d6a 0x1fc229bc001016a)))) (q (q (q (w 0x1f9424e85370fda 0x38400080b5094a 0xb94538845701ea 0x84c1de4457816a) (w 0x19ec4da83b70a5e 0x10dc027800105ca 0xef605a889107f6 0x89a22bccdd08ae)) (q (w 0x38422b42278042 0xe1627a838488af 0x1d405781fd02f9 0x31c08440758386) (w 0x127425287fd1376 0xfec22b87db077a 0x2952084c0b50002 0x353c17d44579b4a))) (q (q (w 0x127455b45378cee 0x1cee34f882e8c6f 0x15a23a3caad05f5 0xc1425584a90722) (w 0x1d12182c0b5094a 0x106c06480cb0d56 0x7b40b0474b883e 0xcfa0f6c26d04d6)) (q (w 0x19cc39385d90a5a 0x58c148828f0dfa 0xbfa0b1c4ab086a 0xb9454882110772) (w 0x60c16187168773 0xee40c883850ea7 0x1b9435c86f900ce 0x1aa4358838d0732)))))) (q (q (q (q (q (w 0x32c2b486ab0d4a 0x25e4003841f0e96 0x333a1c6c25105ca 0x1c1c683051a8e) (w 0x10ec07984ab0952 0x2d412880a102c6 0x58e1fd81090002 0xaa64b582a90cf5)) (q (w 0xef405a84a502c5 0xb941dc875282c7 0xe541c5800704a2 0x12ac1ba8067062e) (w 0x2d400084a50952 0x1b9435880b90836 0x32c35286b90d56 0x107406480070142))) (q (q (w 0xef408483fb02c6 0x40da87ea816b 0x308a000c0b51006 0x42b283fb0ace) (w 0x1a740e54001816a 0x4260b3893c816b 0x205a0b1c5a10a85 0x261c130416788fe)) (q (w 0x64c0e341cb83c6 0x130c40b42618486 0xe36261873a860b 0x171a08bc117177d) (w 0x22fc33182430b4e 0xe662658816872b 0x1e321dcc4cb0d11 0x16240f143bd8d3e)))) (q (q (q (w 0x198e10e81368ad3 0x23fc519893d03c5 0x7140e4821b117e 0x72a372c16b0102) (w 0x227c35a41cb8ede 0x1de239dc88d06ea 0x9e23a5c07700da 0x2daa3a9c0e10ede)) (q (w 0x16442a1479b86ee 0x14468b47cd8cee 0x20be10381e28fdb 0x78a458c2e7111d) (w 0x9f413c825b02ca 0x107a46ac76f04fb 0xcdc21e48eb8632 0x11fc247802291e7))) (q (q (w 0x24f6109867691ff 0x205a2bac2c70ae9 0x24d440549599356 0x183c34b861e92bb) (w 0x248e5b08922932f 0x67c00088c91031 0xcdc25584369337 0x59e2478166936f)) (q (w 0x28462be83210a35 0x14ea1ccc4d30731 0x16941424a2f85da 0x1ea4168871b0a76) (w 0x12340a142858c92 0xb9c3a34a3788fa 0x26ec18a8a7285cf 0xd4a3a3c3fb103a))))) (q (q (q (q (w 0x29be1b183670786 0x146a539c5910a89 0x246a0b6c16d0652 0x179c28e491b8066) (w 0xed43f64a7d8bb6 0xfec21d88910522 0x11c415b89d68fdb 0x4443885f058a)) (q (w 0x206215bc7471336 0x11c44c74819853a 0xade40c82b6952f 0x7140cec21b0339) (w 0x5fc1484aab8392 0x2abe5f0841a955b 0x2ace23a846d11d1 0x207255bcd910aed))) (q (q (w 0x2ae61f987730e1e 0x13724c9c2ed1325 0xa7451147138e26 0x2b060888120957b) (w 0x29ca564c18f1a41 0x11bc5074a73866a 0x2204019841e95a7 0x32fc135488184da)) (q (w 0x1cac3aa82bd0476 0xfec1c285d906ea 0x266c12882b70c92 0x63414a4ae189ea) (w 0x1ad438480f305c6 0x2ff420e82bd054e 0xfec2ec86bb04d6 0x266c12882b70c92)))) (q (q (q (w 0x1b5c376429589ea 0xaf40b084690216 0xc07980bd0586 0x2204135826d083a) (w 0x222205ec3fb04a2 0xcd445b46d78d22 0xadc34f885e95cf 0x23ac35a4ae98002)) (q (w 0x129436b4afb997e 0x2c0e0008ae9056e 0x2f844dbc9b70551 0xb940cf83fb1b06) (w 0x3d435486f9197e 0x266c06480cb19c2 0xfec4db8374963b 0x245c4dbc99b033e))) (q (q (w 0xaa258ecb1d062e 0x25e44ca867b0a5e 0x1a44444889101ea 0x3d435486f9033e) (w 0x32441480cb1122 0xaa417286d68553 0x2ba400082b71336 0xb944db42a99606)) (q (w 0x1aa437c86b5062e 0x20a407a89110632 0x1b5e67080f30002 0xfec36b84690839) (w 0x338407a80bd0daf 0x20a415b86911112 0x40cf899b15d2 0x582154c2a91606))))))))) (q (q (q (q (q (q (q (q (w 0x2b8c15b49b78d02 0x442f849d0552 0x2c0e60d887495d3 0x2cae16f82e31a41) (w 0x128c4148ae11605 0x1294444863b093e 0x424e82a9056e 0x2bec41487c695c3)) (q (w 0x127c57080f501e6 0x266c1fd8ae90946 0x22443e3c0011052 0x2ba650a885e95c3) (w 0x2b8c50c84b9102d 0xadc571c85f15d2 0x2c72574c0010552 0x1ac437e8cbf05ca))) (q (q (w 0x2bee4cd80c90196 0x2bea120c4990481 0x4444882901ea 0x436b888895f7) (w 0x34dc1cc46d795f6 0x18ec60d859d15f7 0x11bc234873a9607 0x266c06580c907f6)) (q (w 0x2d5c5738360963b 0xc5418b873b089a 0x2c0c43a8b1d0836 0x441482b707f6) (w 0x266c06580c90552 0x1ba616f86e8889b 0x113636b80810899 0x3d4581829510e9)))) (q (q (q (w 0xaa40008829056e 0x2b8422686d70ce2 0x256214ac7c715d2 0x1a1c34485e90b5a) (w 0x19a42c3871b05de 0x18ec30187d10cca 0x78c2c488ca889b 0x180c35e89930e36)) (q (w 0x127425288890b13 0x21ac15487d1056e 0x16b65748001052a 0xadc3c6862b11a1) (w 0x16b414a886b0552 0x14ec65a45ad8002 0x32aa168c2d10e36 0x15ec16887d30a76))) (q (q (w 0xb4624c8485102e 0xaa43e882b70b5a 0x16b6000829510d6 0x113433285870731) (w 0x1622226c63b0c06 0x222422684990732 0xaa43e882b70b5a 0xa56000829510d6)) (q (w 0xaa614a869b056d 0x49215bca0f0cf9 0x274c14a444d821a 0x2f8420e42a98552) (w 0x3d41fd88eb0d6a 0x19a22c4cce101e6 0x51c63c45ad8e36 0x8ee07a823a8daf))))) (q (q (q (q (w 0x143239dc2e51ab1 0xcea286c4f502ae 0x243c3c347c788fa 0x167c2a2478784de) (w 0x1ece03f87b291d7 0x1702487c59f0b91 0x256640b8b570b3e 0x10e204dc09b03c5)) (q (w 0xda45ed499b81ea 0xda60658cbf1a2e 0x180c28b887d0a39 0x2b86037882a90fb) (w 0x2b9e19481750a39 0x10743898cbf0e51 0x154c42b471387f6 0x180c63c4ae98fca))) (q (q (w 0x1e942a987c1163b 0x5f25a6c147029a 0x319c4374b618af6 0x121424c833a96cb) (w 0x2436040890c96d7 0x1f6a2d5c5ab0a85 0x25ca5dfc7ff0aa6 0x239451584670bda)) (q (w 0x2aa2472c6030af6 0x434044881707c6 0xf8e09181290222 0x2442554c3f31a79) (w 0x45ebc8dd0a0e 0x3006611880297f7 0x16aa475c34311d5 0xfe30a81e3007e)))) (q (q (q (w 0x243a2d5c32112cd 0xd0c4b6490f87c2 0x1f4431e8659102e 0x19ac24289588cb3) (w 0x18fc242866892b3 0x16842cf81e3102e 0x19624b3c9070fa2 0x26445c46598bca)) (q (w 0x93403e83610666 0x172447583430436 0x19a42428b57102e 0x10542c189670cb2) (w 0x31644838959120e 0x16742cf8a94849b 0x19662c181e28667 0x257a45cc2ed03c5))) (q (q (w 0x266c172841d06d2 0x338407983fb094a 0x25661228a0286d3 0x201c4b3c15712b5) (w 0x21aa4b6c2bb18b2 0x936126896d18b2 0x4a4088808f102d 0x2b824b6cb450246)) (q (w 0x48c07d810d00f2 0x119c501c8dd018e 0x21ec291829f06d2 0x1a4444481571052) (w 0x201c435869f10be 0x256a570c24d0d36 0x55c5708c058576 0x93434d880710d6)))))) (q (q (q (q (q (w 0x2b863488b02849b 0x17842ee811508c9 0x2c0e2cf8c12822b 0x237440b80c713d5) (w 0x2b8c1b48467120e 0x55c414887b0a46 0x17ec581888911da 0x170a4f5c5db0bbe)) (q (w 0x16840b18c0d8436 0x176c4f586610e36 0x19862fd87d10bbe 0x196c32e829f1405) (w 0x21ac0ab8ae10cc2 0x93612685fb11da 0x179433385710a19 0x21bc43c854f0c3e))) (q (q (w 0x1a6c2fd8b990bf6 0x2e64405465b849a 0x196e2fd865b0cbb 0xda2330c54f15a9) (w 0x55c330800710e2 0xda4642886486d3 0x199c334857108ce 0x187a1b4c69b0bf6)) (q (w 0x1a6c2fd83690bca 0x17ec05a885886d3 0x14362a7850c816b 0x17ec3338571016a) (w 0x179433482390d36 0x17ec12683690c3e 0x50a05ac65b0d36 0xf245f7423987c2)))) (q (q (q (w 0x199c33483a3146e 0x1ff430f83f30bca 0x196c05a8801190a 0x1a6c2fd824d082a) (w 0xda62d385c0816b 0x259a1e4c2251819 0x2e6443745a78576 0x219232dc5fb0b4e)) (q (w 0x93432d85a70e76 0x17ec5cc45a7816a 0x1f41fa89588cb7 0x1c6c62d81390f16) (w 0x28da476c7a90576 0x23b43fe88db1432 0x2d42d3865b1016 0x4e403240b58d36))) (q (q (w 0x32c35d8c1c80cb 0x9440c4823b11ba 0x201c435887502ae 0x93405a887b1052) (w 0x7d42e540b587f6 0x32f40fd8518849b 0x180c2f285e71456 0x1c6a2d3c69b0af6)) (q (w 0x180c31d88cb172e 0x169c30f48ed8af6 0x2d4301869b0b4f 0x32f4126851893d7) (w 0x199c24285ed16ae 0x9362bd86030cd6 0x199e65e81f50a31 0x12145ab8369102d))))) (q (q (q (q (w 0x32f42f6878d0932 0x180c12682d90e36 0x27ac05a87d10af6 0x18f4242866c849b) (w 0x26c64d8851686d3 0x29ca501c21b0b89 0x2e844404ad582fe 0x944670899b01e6)) (q (w 0x217c44484a5053e 0x201c126869f0d22 0x2d427d89eb1052 0x4e43c440b587f6) (w 0x1624063892d09be 0x119c242833b075a 0x1f9c3ee89070cd2 0x27743ae424d8fd6))) (q (q (w 0x31c07e807900de 0x276c12682bb1252 0x17942f485eb0fe6 0x1f6c218861f1732) (w 0x1f1a126c69b0bf6 0x1a6c46d8a19142a 0x1f942d3824c8b13 0x1fbc2fd869b0b12)) (q (w 0xbb437340b5816a 0x816102811e849b 0x13822c4c4b90675 0x1ac43ac45a787b2) (w 0x15a631f85688dcf 0x1f1e2c384990cc9 0x35624f5c4cb0675 0x132c1c04c0d85ba)))) (q (q (q (w 0x19a42b4866a9827 0x163433545698e36 0x15a22c6c71b03c6 0x123444e45698922) (w 0x30ce34e84f109de 0x12641f680890755 0x9a21f6c5870642 0x12e42744c5582a2)) (q (w 0x30c231841298cf 0x104e0718c188187 0x3162153c64d054d 0xe4418d44638bfa) (w 0x19363498b148637 0x33aa349c69f0ea1 0x53436b4751853a 0x2c563508bee8daf))) (q (q (w 0x2aa2573c60b15cd 0x180c3e34aa98d3e 0xc2618489508f8f 0x358a4a8c4d112a9) (w 0x18645b949558aa2 0x2cc612c8b3096e7 0x1b9208bc01b022d 0x18e446a46e5852e)) (q (w 0x9f65b7827c8c73 0x6a22b4c6030ad1 0xc1c6aa48d58aa6 0x23b634888ec96df) (w 0x90260cc18d1875 0x1a44142424180fe 0x2f6e1838bda850b 0x1fb24e3cae5138d))))))) (q (q (q (q (q (q (w 0x180c36b47ed800e 0x2cc62018b308daf 0xa12113c0d3044d 0x2b945ed428585ae) (w 0x17ec34e8c5897b7 0x31d617688f49877 0x31d2311c29b0c45 0x31e631d87c105de)) (q (w 0x139a58ac49d1629 0x33d263ec4b908fa 0x1962641c0b50d36 0x1c6c334866b0c7e) (w 0x32966178c82992b 0x3fa655c16b1639 0x301a659c3c10316 0x12e41824c078452))) (q (q (w 0xa545eb8806860b 0x2f5e652887b016a 0x1af40f1871b162d 0x1a2265ac6911326) (w 0x4f62d1813d145e 0x338407a88290179 0xb42517cca5033e 0x22243e8870b0d22)) (q (w 0x2f5c43580b5145e 0x2704652880710be 0xc54695866c85a3 0x1bc1b24a2f88ce) (w 0xeb4013888497af 0x16041f188170122 0x17c433685bd0b06 0x1a2c0888281082e)))) (q (q (q (w 0x21ec23381290246 0xf8e16b86071052 0x3cc07a80e1114e 0x13ec44482d119c2) (w 0x1a7c5714417994a 0x329420b85bd90be 0x9f4130882a882f 0xa0e16b828311de)) (q (w 0x105c14b808101c2 0x105e65282d10c0e 0x17c61fd84f91361 0x17c4345cc8510e9) (w 0x22243e886e50fde 0x105c435857b0c0e 0x32942de8ca505a2 0x241c1cc8cb4882f))) (q (q (w 0x1a4430387d105ae 0x329416884170b7b 0xb2c63a864685a3 0x232a20bc6910c76) (w 0x44409945f1951a 0x12be25785c08dcb 0x23ac487821b0335 0x5645ac48858fbe)) (q (w 0xc6420d48a78632 0x31c1fd8ba307c6 0xb4405880b504c6 0x21ac252889101ea) (w 0xf8e641885f1112 0x1c7c1d6833f12bd 0x15542d5875f102e 0x1a2c27d852309f2))))) (q (q (q (q (w 0x129444880f507f6 0xe922aac57b06d2 0x145c40b8b030bca 0x31c1fd84f90b56) (w 0xe962bd836905a2 0xe9443a81890355 0x2e8c01780290aaa 0x181c13182d105ae)) (q (w 0xf8c252889101ea 0x1fbc42f8889016a 0x188c05a40299906 0x16f405a41ab8052) (w 0xa1c014c1ab0052 0x6ae33182b2816b 0xa6014869f0169 0xbf205ac3f50f65))) (q (q (w 0x90446c42878272 0x2a82120c3f500fe 0x130425b881f0046 0x1aa407a8ce0874b) (w 0x156c57087611112 0xa54414819f10ea 0xa406580c910f6 0x4f21f1cca505a2)) (q (w 0x32544838b450732 0x155634887d10e36 0x16941778afb0d11 0x25b41f4455b8d22) (w 0x241c2ed8399027a 0x1a442ad871b0aaa 0x1e721f4c7d10c76 0x314411782870482)))) (q (q (q (w 0xb9421887d1082a 0xa406383e91112 0x1572143cca505a2 0x2eb43ac828709f6) (w 0x8ec65f86b10ec6 0x67c1fd83e30a46 0x32443d82951052 0xb4401482510196)) (q (w 0x3294403885f194a 0xa40cf88bc850f 0x181c1414295850e 0xb4406382950102) (w 0xa61438ca50052 0xa213ec8bf04f9 0x347c4bc40299382 0x1f9c2a687e88507))) (q (q (w 0x28bc20e428796b6 0x216214ac3fb1222 0x21e2168c7e50aa2 0x2dba1f1c7f30aa2) (w 0x13c389846f08d2 0x1f921f4c3fb0872 0x2d3420b45559382 0x186c14f8001050e)) (q (w 0x2b5433d455b8052 0x1576252895f136a 0x221450a8c7d15f1 0x1574574869f07e6) (w 0x414383fb05ca 0x15742aa45bd8052 0x2d942de855305ca 0x41fd82870ab6)))))) (q (q (q (q (q (w 0xda454a45558052 0x32f40fd8b030b56 0x180c2bd8be509f2 0x20141db89c68ab7) (w 0x18ac1fd84a512be 0x16ac69a45bd8cda 0x188e27c86031606 0x179431e8b031529)) (q (w 0x15ec3018b068cc7 0x26141aa85c48d13 0x16840b185410332 0x1a242f2863f03c6) (w 0xc5414f8cfd04e6 0xfec27c8be50a2e 0xa40008b4d0c36 0x6662aa857b0c06))) (q (q (w 0x18ac3448bbb0529 0x234407982d70cf6 0x13c2bd860305ca 0xfec252843912be) (w 0x9cc2928c8884e7 0xfec252895f04e7 0xd5601480070002 0xfcc55484af11c9)) (q (w 0xf8c1aa82d10d3e 0x15ec0cc829f1066 0x2d3430d83fb0aaa 0x25ca0ccc0290002) (w 0xd5630184670cbe 0x2e8a257c3df1921 0x106c20e87130062 0x8842ef89a108ce)))) (q (q (q (w 0xcd40278cb91936 0xfec21c8437060e 0x16743238523169a 0x18ec3488c1b093a) (w 0x15560148001050e 0x12dc57c85530675 0x34dc2aa8ae90c9a 0x1a442ce8c1b0c2a)) (q (w 0xa400082870c76 0x1686172855c8aab 0x414383fb15d2 0x15545b289c10052) (w 0x156a2aac0290002 0x15ec3018667104e 0x156c348855509f2 0x7ec2f286888ab7))) (q (q (w 0x2f941fd8cbd0ab6 0x180c27c8517062a 0x58a2adc5550af6 0x119c1e4878d0bca) (w 0xc54472841b117e 0x15ec30184f90a2e 0x1a242d5866282c7 0x156c0b1869105ae)) (q (w 0xfec27c8517062a 0x180c0148001169a 0x21ca0b1c5550af6 0x1374058804f0716) (w 0x2fc24e8439086e 0x107420d8031062a 0xb441f1870b08ce 0xa400083fb02c6))))) (q (q (q (q (w 0x188a05fc55509f6 0x1a242de85e50c7a 0x2f9429181e503f6 0x145c18a841b08ce) (w 0x15542bd860309f2 0x1b6a0b1c0bf07f6 0x10e40278b6f05ae 0x257c53a846f15ca)) (q (w 0x106c2338523094a 0x1c8c31143c987f6 0x6641e482d706d2 0x145c18a8911018e) (w 0x13e40b18cbd017e 0x58e2aa857b0c06 0xedc29283e91001 0x257c64483070002))) (q (q (w 0x58c16884a515ca 0xa41fd80bf0002 0x12944af830704e6 0xfec05f816305a2) (w 0x2fe2aa80290002 0x168c1c085510675 0x1c2c2e0847d091a 0x1a7c2bd83e307e6)) (q (w 0x2f1423e833282c7 0xfcc41986630b82 0x13e42ad85170642 0x180c014800102c6) (w 0x2fc34f85550af6 0x2f940fd8cbc82c7 0xac409a419989f2 0xbec0f183cf05ba)))) (q (q (q (w 0x7dc10f85af07a6 0xfcc55485c1045e 0x15ec3018b4d0332 0x66615d86710d3e) (w 0x22fc1f98c371551 0x1a7c0b188e50332 0xfec2aa857b017e 0x2fe0148001169a)) (q (w 0x1d20b1c3fb0b41 0x4e43d0824b07ea 0x5fc68f820905fe 0x1ac404086e912d6) (w 0x94406480cb0d76 0x220c4058bfb0142 0x1c0cf83fb10de 0x14ec4c0803e80eb))) (q (q (w 0x306c1768c9b0996 0x18ec34886470b3a 0x1d603a8862807f 0x185401f81490a85) (w 0x2fc01480750b3a 0x160c41341998a46 0x313c176853b03c6 0xa403a86910c8e)) (q (w 0x5342f38523017e 0x21e203ac9c10332 0x20020ccc86f0a9a 0x902139c7ff0a9a) (w 0x4e4120cb8f0496 0x25ac68f820905fe 0x32c35d86b10dd2 0x28412880c70192)))))))) (q (q (q (q (q (q (w 0x1f14438885917f6 0xfec20a84310a9a 0x9cc00380bf033e 0x902158c0290002) (w 0x79c0f7838b014a 0x24c134806710e6 0x1c5c3ac86b90836 0x1ac43528be10d82)) (q (w 0x3240658cbf0d56 0x94405e8bad018e 0x1f0442b888d0142 0x10c4158886510ce) (w 0x2fc0cf83fb082a 0x403a8273000e 0x234c42c40678052 0x19e4e0806680eb))) (q (q (w 0xc5c20d88f10a21 0x19dc13383750b9a 0x3144689867b1a5e 0x32fc68f8a910426) (w 0x2fec0508a710196 0x58c42d82e512f2 0x24e003852307f6 0x215a052c5a10ff9)) (q (w 0xfec05280930b42 0xa403380bf033e 0x1a7c55c80be8127 0xac4049c093017b) (w 0x257c293897882c7 0x41fd886510ae 0x4049827302c6 0x24e05e802900ce)))) (q (q (q (w 0x9a409f82a71845 0x244412880b90836 0x2f629183fb1062 0x2d1c05082070505) (w 0x324065841b08ce 0xfec05e8911000e 0x42429184fb033e 0x145c18a8be5029e)) (q (w 0x1b5c01f86030af6 0x202a05ec0bf09f2 0xfec01f80bd014a 0x24c05f84f90dae) (w 0x15ec2488a5c807f 0x2fc01f869f0dae 0x2e45f0403f8126 0x1c2c4418879111a))) (q (q (w 0xfec488841b08ce 0x296003803f0126 0x9a406480cb0dcd 0x94446e80a1175a) (w 0x1c1fd888310f2 0x1a4460288ca817b 0xc54632814f017a 0x24c2bd8603014a)) (q (w 0x53c13440a5807e 0x179c47640bd963a 0x2f612882bb017a 0x29443186911196) (w 0x24c36b857b0c06 0x8bc4c585ca814b 0xa1446541098602 0x13ec052880b0d22))))) (q (q (q (q (w 0x2fc049857b0c06 0x9bc0a78c64814b 0xa5420f82bb062a 0x4fe2bd860307f6) (w 0x347a0b1c525086d 0x25e433d85270426 0x257c44d804f05ca 0x67c00083fb094a)) (q (w 0x7be0148007017e 0x2840c686e70305 0x216c172897904a2 0x32406581ef10b2) (w 0x67c1fd8007027e 0xfc04984fb017e 0x149c4af413f814a 0x1ff425282e5136a))) (q (q (w 0xfec052813f1002 0xfe01f80290002 0x1b5c55482430ad1 0x2fc049803f0d3e) (w 0x24e0708638807f 0x3132052c60704f9 0x2fa052c0a50102 0x78a01fc03f036a)) (q (w 0x2fe30388bf1502 0x4fe3e0854d0f89 0x5343ec859d1479 0x6418941ef8292) (w 0x22ea120c01f0046 0x743e887770d36 0x1e1a13ec021002e 0x102c4ee428382ae)))) (q (q (q (w 0x9bc0af87f6850b 0xf45dc42959296 0x1ab443e81ff0cbe 0xa9e192891f0c3e) (w 0xac624084930675 0x4da168c2311651 0x13e448f43078132 0x120424988168717)) (q (w 0x87610e81e28793 0x17bc31e88c7102d 0x43c045882e87d3 0x1ac409181290eb2) (w 0xa52288c02701da 0x18cc22c42958eb2 0x9aa292c4a90802 0x36c4e8425384a6))) (q (q (w 0x156e06d882a8aab 0x157625288970ab9 0x3d414880510879 0x181424b85ac8ad3) (w 0x17b431587cc8b43 0x8c18645ad8bca 0xcc41958387003e 0x55c0a880048657)) (q (w 0xcc62fd89ee800b 0x1600382510009 0x16f631d82cb0b41 0x50a311c9250045) (w 0x132c26986398926 0x191c60d8b971342 0x185431d87a90d22 0x18e624086388c9b)))))) (q (q (q (q (w 0x33a200c4010871 0x1c352865f8d86 0x1a262018d6e8cc7 0x257a345c2e50ab9) (w 0x225c33d817f14e6 0x1b0617284a51266 0x7a36dc0950151 0x2a4a1e3c39b078e)) (q (w 0x122446d46e781ea 0x264453447138d3e 0x199442b857102ae 0x31c51847178f1a) (w 0x1c7e30282830f62 0x9ba0eac1d50121 0x1d8e0ab87b10f76 0x2d823c3c7091645))) (q (q (w 0x16b40e18c4303fa 0x1e04576853b00da 0x15540948511021e 0x1c15d84970246) (w 0x29c407187bd10b6 0x5fc63d80f505ca 0xbc33141fd92f2 0x944288c92904d2)) (q (w 0x31ec53880f503fa 0x1c4c431803f05ca 0x7f438987fc83fb 0x155614e87c883fb) (w 0x7f630289ef03f9 0x7f42d6c9c1106d 0x180c5f241fd807e 0x8b604b822c8f63)))) (q (q (q (w 0x2b7a3d9c25117f1 0xbb462047bb862a 0xe1c20485f88f9b 0x2682402c14b029a) (w 0x29a240fc63b05de 0x209e128850d142e 0x151a417c63d0f19 0x12cc3e24831955a)) (q (w 0x17bc38b4873829a 0x1eb238bc6050e3e 0x17bc2b8842d062a 0xaec216c6690cd6) (w 0x181414180c70e2e 0x1c5e25b8c1a8507 0x322a38fc4d30d79 0x181433484290576))) (q (w 0x21f61c383108f5b 0x71a05fcc4b017d 0x6242b748858496 0x310438f88b88adf) (w 0x1173 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,2150150837085292667578302660231172),(3,67),(5,222108194734179),(6,125908847091925),(7,218259904036963),(8,1040491),(9,1805979735667294212),(10,8523422683936004055175),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(20,139096274690133),(27,16510574807),(28,98967322140813),(31,16979255381),(33,66800715437450194964250757),(41,15101100168),(47,968365188880334983),(50,9740317738225044078596),(51,9335079420976576520277),(56,9150242661430939549736),(58,8486529217774857560160),(73,1098979476296286377),(77,837764099563708551),(80,47834259169287),(82,76473081315149197694222484),(83,792728651904958600),(89,10404378035472652779547),(90,11745435793),(92,15089828512195668254741),(94,9408979014204362342453),(95,9445872497403442348194),(96,628949711360505988119847665819),(97,117661972979867),(110,9002970490152766840979),(117,572014334193623081),(120,117112082702469),(130,12349415572),(132,9445795868583838318624),(137,9224371956933029675155),(138,1103503969262198971),(139,123709756170384),(141,10847144917140509089798),(158,9445881505703953506466),(159,1035953269560516713),(160,9445877009802451091630),(161,981897982156111924),(162,16980598997),(173,119989023840511190087385094),(176,10773348923201055662084),(177,4095650118955552137298),(179,1117016417478754424),(182,129757741392005),(187,810742502202318980),(188,1026915284316102788),(189,1026919682362613892),(190,1026919682631049348),(193,2028404387190916764624879892971526),(194,2150173131189928839054456693186604),(197,123155302629472),(200,10847144907794660253702),(204,9371981942711529709673),(205,95668787273862),(206,126455716831366),(213,139652876345486),(216,139100301295668),(218,1482921),(219,1135026966690889852),(222,463926290513526825),(229,1148517422460141730),(231,1806001728584532012),(234,918837137985609860),(235,468412297619251205),(238,141304223744096),(240,53330475032593),(241,102266259734690),(246,88255274419400942389723140),(247,15503483006),(252,140753461969069),(254,9372085527155850346583),(258,1067456477390913684),(264,3355828239),(266,120960574922900),(270,860289795288826018),(275,14899970195),(278,9408695258289840373905),(281,26297162157934534205808644),(284,981899631423553588),(285,56630687973383),(287,468430992672546863),(288,124809201172684),(294,140200551743650),(297,32989308690452),(304,828758550046113927),(313,8486529193585601749044),(315,17114800341),(316,846777897163456660),(317,468429893160902701),(318,1139545956594679892),(321,42540427869410668184249657636258488361),(322,117109934948499),(323,1035953269896061033),(324,9408974510600371904551),(330,1000287592003346619396503273478),(337,69825297096763),(339,5132066198221377685491792622289064),(340,761166618121920597),(342,1576329145255452749),(344,9335047913926496157736),(345,139652876320910),(346,1297089473402077225),(347,172880724449102892452884916941992057323564),(357,1153061709319823535),(360,69822142816288),(368,14905541226988338266156),(371,69827176136751),(385,80273342496835),(386,1117016417612955768),(387,122059683774609),(388,32039670540121858879045636),(389,216060880781411),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(397,418872699906048006),(398,1459221259950268420),(405,1031444175731146949),(408,16980582631),(409,1076487319165960318),(412,468430992672677895),(413,981897982156013608),(414,1468220762757849094),(415,1468229558850871302),(423,14430101639),(424,109412279713926),(425,1035945575865442438),(426,77682818994189795821527122),(436,1139544861982810300),(438,15369674899),(439,1824013929413140486),(440,495453140528185385),(442,15053020595190753755202),(444,923326993851793540),(446,932334193106534532),(448,1035947774888738918),(449,986377388634980484),(450,3837386693624248025165),(451,119860593524899),(453,127008962683044),(454,139103322210511),(458,5192923322995532342541559224672418),(460,1148554259388268664),(465,1067478470241157318),(466,9408852910117267865652),(476,1153061708313092286),(478,1139548160047980764),(479,38387453479846891496267846),(480,1507463),(483,1076480171736342663),(484,9335169515514951745656),(493,563003284902903825),(497,9371981909726180876393),(500,9335183041157240832120),(502,139103590523025),(512,51683154124822),(514,1751951388109856789),(521,10000318548),(523,1148557008704020642),(531,120960574849172),(534,348491185511860385841505868513141521293353),(535,1130537661654278292),(537,9445872513900344942653),(543,1121523314164293729),(545,14899929286),(548,17114521735),(550,120958896726156),(553,76473007717346079250292900),(554,52232909922324),(555,14905541237436853338156),(559,5213203264276220065956782671282351),(561,140754200355045),(571,262472305979671137239970709570),(572,110016861721360227189096492),(599,15101296847),(601,140204444541154),(618,1153061709118496958),(635,1121517267924459668),(640,37782953708079925550268453),(641,1148541065248735328),(646,486445391383273513),(648,3099323249501260627974),(649,810733154071511092),(653,129757741613220),(656,8254898198),(658,572007736318550042),(667,110621398517228526578942012),(668,11207688245),(669,102266461036706),(670,12950091770787864870978),(674,130857387475110),(676,125906229469331),(682,136905574113449),(685,9150544409203177455736),(686,1040401339421220926),(687,572025877991931983),(692,51682885386247),(693,69521130771161211678630024),(694,756686111057674280),(695,3911178174619298734121),(698,68726255484973),(699,1639370194458083372),(700,1648386740299874350),(708,8302039249149591093288),(710,77380587498742194661343394),(711,1135037413527748780),(715,1157564204535513140),(716,1648378493358686254),(717,8117526758669507674244),(720,9445872513898264248482),(723,436900846203306001),(725,1139544861513105613),(726,139102448779348),(727,1144045712428351662),(729,6862949995027451101320),(734,9445881522747994710178),(735,117110337503365),(760,77380661434362020106969276),(782,311992929939422362203222278210),(784,13960265873),(785,9224371956932157210771),(787,75264709141078651300274302),(788,17181909176),(794,1099008066954502340),(795,15100272733),(796,9335047913926496256052),(801,1148553160883421371),(802,74357940935341590908985522),(803,140204712976574),(806,77078356151939223887708212),(812,1139541010336301218),(813,17114833145),(814,1121530459714469940),(815,1747442836317552644),(816,486445391383175204),(817,378313914779222020),(819,73753182891143742128267432),(821,1153060608667254972),(823,140202162667727),(830,38387453524891684802445374),(831,69827377725500),(832,1319612968828518444),(836,6308945939),(837,127002116628567),(841,139103322087600),(850,1751936540138848260),(851,1121531005711491109),(852,1769950938648330244),(853,1787965337157812228),(854,1121526064957112516),(855,1751958533056086060),(856,1823994134176776196),(857,3318039),(858,1842008532686258180),(859,945855437886095507),(861,55528894382125),(862,140754602934447),(863,130857387729111),(864,1040401339421220914),(866,3252501),(868,3318037),(869,3350805),(871,3252503),(872,25994340371182922812669956),(873,139104663568468),(874,3350807),(875,16980418723),(876,9408979010358152175778),(877,936828446482432135),(878,3318043),(879,9335043388883439091857),(882,14899962046),(883,47832111587335),(884,222108462866476),(885,3350817),(887,16912310364),(888,3252517),(889,17114603742),(891,77380661294670157846200361),(893,9408839378975273009287),(895,1769972931565568044),(896,14352044320389790793794),(897,1783483730447679532),(898,68725584339004),(899,1819512527466643500),(900,1842030525603495980),(901,140204712960220),(902,1148555359436857534),(903,1153045213625245893),(904,15101116612),(905,16980386005),(907,9445881521098727366875),(908,262474119626695511910847709250),(909,139100905914530),(911,140754602811567),(913,1112492474403037332),(914,563000534983155748),(915,3318087),(917,14794766178158820032578),(918,14942340130748496445506),(919,14610298737421724516418),(920,14757800630218742456338),(921,99515802632276),(922,140204444541112),(923,32039854998555396720312336),(924,3318097),(925,69825901010985),(926,140202833838287),(927,990910129817288885),(928,9408974452874400833575),(929,14315123785353289572356),(930,119688268305299409180672066),(931,123706400235605),(932,32040297805993102333558828),(933,1135000024628928636),(934,1148555359436914863),(935,3318111),(936,136901010202788),(937,828761848916770978),(938,14757962780698666025018),(939,15053110685878018850874),(940,1819512527668027438),(941,80273342496875),(942,756685010740740136),(945,66498778860209895488528425),(947,37782953708079374922121269),(948,69218234859624297375694901),(951,103915996954786),(952,1026900988382969956),(953,15101116585),(955,954843394345042004),(956,1134987379439861884),(957,1143994578694602878),(958,963850593599782998),(959,1035908187637710950),(960,1008886589873487968),(961,810728206269186100),(962,14647106643978392584196),(963,33551602663459632861003820),(966,1153060609606852828),(967,98964167163957),(973,1026937277165666436),(977,544992186539229222),(979,544996034964398118),(981,563003285440184340),(982,633901773896568271928530739250),(984,1139540463600836772),(985,56628405936150),(987,1139531666433941652),(989,887268507200053349),(991,9445868003702574022860),(993,68727664844845),(995,1153060609606852813),(996,136905574113464),(998,140754602811579),(999,1153060607123661005),(1001,1153060608197230779),(1003,140752589652175),(1007,15503990919),(1014,30830818516475327010717700),(1019,2150098844208105591415719610859524),(1026,75566940622994009411387555),(1031,125908377272456),(1033,9003038029852519579796),(1035,1117012568181407864),(1036,2039977),(1037,15369773189),(1038,15101100201),(1039,77380661434358719961358498),(1040,1148557008704159797),(1041,139103590686901),(1042,959359089606967336),(1043,633901773896676297839133237289),(1045,1116972980930379896),(1047,1153060608197492955),(1048,9076838540037123883030),(1049,140204712960181),(1055,67623992074276),(1063,9445881510652762488994),(1070,8389492795),(1076,8389599285),(1081,140204443983974),(1086,65894242622850078675615876),(1088,2028451434957260068077355105665030),(1090,828755251309977736),(1094,463924093772251215),(1095,69827377741886),(1096,51682885672982),(1097,95118830026900),(1098,68726255427661),(1099,69825297276990),(1100,108313439240333),(1101,8523595798),(1102,1013432525396541492),(1103,57181517570055),(1104,4161183766),(1105,1148557009912430812),(1106,9445881522748330311893),(1107,463926292660953093),(1108,17114521810),(1109,103366240919692),(1110,15101255887),(1111,8389484597),(1112,69827377741871),(1113,495453140528439366),(1114,120960709206197),(1115,51682885673030),(1116,1153061706232332450),(1117,140754200477909),(1119,1139514621721690274),(1120,1139544861513105604),(1121,15503909074),(1122,968383332164452484),(1123,139102516822221),(1124,101712879058984),(1126,120960574963893),(1127,14899929223),(1128,8523825246),(1130,4464566955791106752548),(1131,3173137230899041058820),(1132,4665518774183152036644019984539784),(1133,17181712604),(1134,3557064724),(1135,136905774579798),(1136,136905640345652),(1137,17114521798),(1139,1143996227424780340),(1140,262470492037476332793191841836),(1141,15503843494),(1145,463922444504784918),(1146,77380587633839737786450082),(1147,140754468692149),(1148,91817744515134),(1149,963872030854643752),(1150,9999908916),(1151,123709890871443),(1152,13758939272),(1153,1212551),(1154,1153060607593390268),(1155,140754468577468),(1156,135254360342663),(1157,1842030525804879918),(1158,12349415587),(1160,47834460618772),(1161,125909182636167),(1162,15101255878),(1163,69825498669118),(1164,1153060608801546448),(1165,3136216737647807332357),(1166,140754602959056),(1167,125909249728676),(1168,1144045712428294318),(1169,9445881518899099697314),(1170,1126021967399051411),(1171,69825498636310),(1172,4026966036),(1173,14295867540),(1174,1212561),(1175,1121512867863625780),(1176,15101255815),(1177,8523235366),(1178,8523849822),(1179,16980386012),(1180,1135011022027194523),(1181,16980287698),(1182,572024227046481959),(1183,13758922888),(1184,14295867528),(1185,68725651243059),(1186,12818202662),(1187,13540387581146570522690),(1188,274854729019115366590001463342),(1190,68726725238869),(1191,9445881522749001547998),(1192,1148557007630278818),(1193,4095636594411230838790),(1194,544992182982221832),(1195,9002970490152766119957),(1196,114360954527880),(1197,4026966052),(1198,1144013269787983924),(1199,572010484829143110),(1200,53332488618001),(1201,1134987379641188476),(1202,16980336855),(1203,55529364168745),(1204,495453140528119846),(1205,4161183782),(1207,77682671420237203461447816),(1208,563007134804648013),(1210,3837377660034230853670),(1211,69827377856604),(1212,8523259942),(1213,9445804936808337743964),(1214,68723033915412),(1215,123709823836368),(1216,9445804942310728138925),(1217,8043748802220791185540),(1218,101716705206406),(1219,1148555905367113890),(1220,959367887847833764),(1222,68727664771125),(1223,69827377725493),(1225,17114579131),(1226,572010484829167686),(1227,140204444647649),(1228,563017029805252677),(1229,51682885648391),(1230,68726725247027),(1231,4612172464368527114300),(1232,633901773896676362166604251298),(1233,21104030009139818081447655068085469228),(1234,68725651431484),(1235,563000536661000252),(1236,141303955308668),(1237,140202498285778),(1238,604183654732200676539210301572),(1239,117112082825397),(1241,69825297104947),(1242,69825297104934),(1243,262473513614020486333089488900),(1244,114360551874702),(1245,1384596),(1246,1148553160883396798),(1247,122602056810528),(1248,2072801),(1249,1121523315976626344),(1250,47834460635158),(1252,3557081110),(1253,47833453740054),(1254,572010485164728352),(1255,68727664902197),(1257,17181909161),(1258,936845491127328910),(1259,563000534983155732),(1260,936843839980814476),(1261,9371909852130196578344),(1263,16711491732),(1264,32988100558865),(1265,136905708183736),(1266,1144030859222229030),(1267,69827377766487),(1268,16980304085),(1269,9408843893572164190248),(1270,139104933036276),(1272,81919790981202),(1273,563017030140862524),(1274,136905708183721),(1275,17114767575),(1276,136905707946165),(1277,16712122549),(1278,13960249477),(1279,114905475432480),(1280,140753461944496),(1281,1071986467646333095),(1282,1121523316177813670),(1283,990895283725566097),(1284,1783483730783223852),(1285,127008694296791),(1286,135254360244371),(1287,314470321470415540720478142508),(1288,15369609380),(1289,140752589652173),(1292,17181712591),(1293,140752589553869),(1294,9076870067985174544455),(1295,136905708314808),(1296,136904701681848),(1297,16711950520),(1298,454910295165779973),(1299,1108012517093662791),(1300,120958897053844),(1301,1153060609606852796),(1302,1108012517093875847),(1305,1022420481855627428),(1306,1148544913942036646),(1307,9335065932723052249140),(1308,8781690634858913120422),(1309,118211795779765),(1310,1148548762367180966),(1311,140202833797318),(1312,127008962699430),(1313,1026917481862799460),(1314,495453140528439334),(1315,127007552766087),(1316,468430992873930790),(1317,15101116552),(1318,9335174021313602404500),(1319,134155788370125),(1320,1108016365720871110),(1321,9002970490149545255045),(1322,69827377872958),(1323,8523595835),(1324,77380661402821425928437922),(1325,9261364533069014925476),(1327,743151119899574340),(1328,9445881522747390746814),(1329,495453140528414761),(1330,138005219827910),(1331,60480052568105),(1332,454896551270432809),(1333,1121523316177952936),(1334,14429888659),(1335,1035945575193837702),(1336,5838979091),(1338,53332421550148),(1339,572010485097603104),(1340,140204712845502),(1341,1130538761300140230),(1342,135805055565988),(1343,68723637919792),(1345,122058542555271),(1346,9076766473642228793406),(1347,468430992672604201),(1348,56631627399209),(1349,139102516822197),(1351,1117015317564457080),(1352,8523227183),(1354,1144034165945630846),(1355,572025878663045173),(1356,8523287566048020906046),(1357,77078097870495646521802942),(1358,16912310332),(1359,8389484636),(1361,14430101702),(1362,8389361723),(1363,9408965508355497582782),(1364,139103590686896),(1365,8486331029157569429638),(1367,1010191112170141293344006373442),(1368,69825296998447),(1369,2535563671855448907461402672087084),(1370,2150175606465360032561456914800686),(1371,32947139744644019507281964),(1373,127008492937429),(1374,16711950505),(1375,1148557009711120606),(1376,120960977109132),(1377,58830852235300),(1378,1148557008100319422),(1379,572014334193483817),(1380,2150190453584585906418744278794244),(1381,29140078370836),(1382,68725181653069),(1383,68725651152941),(1384,468430992672219143),(1385,21103746035596512793178755023663218732),(1387,262473817100029646078455365636),(1388,3837386691975785865248),(1389,1135029716073300092),(1390,1153061707843240112),(1391,486445941273698372),(1394,8523702366),(1395,125909249466501),(1396,8412724196295184293984),(1397,279256165802909733),(1399,140203236540631),(1400,136903493329060),(1401,69827377455136),(1402,108312969494662),(1403,468396903785209861),(1404,1026940575633997924),(1406,544994935452770340),(1407,15503909077),(1408,1148557009576755388),(1409,135255434215631),(1410,1148556458747240655),(1412,14430027871),(1413,468400752277233669),(1414,7932671966029300613161),(1415,572024229395554366),(1416,58830852235332),(1417,69826370846779),(1418,16711950431),(1419,9445881522748866920621),(1420,1148517422661386385),(1421,113811265822860),(1422,139103590695076),(1423,1026937276561793160),(1424,269902968788186869195566759980),(1426,140203236565158),(1427,1819512527466668073),(1429,32038969473756369778688004),(1430,140204712566957),(1431,981902380337037398),(1432,47830500802579),(1433,563005484933161020),(1434,140203236507863),(1435,9445872513900546457788),(1436,8389091360),(1437,9408947493957323702462),(1438,140202162667718),(1439,140202162692231),(1440,2576128491365168170659189658861612),(1441,50583642480708),(1444,1117010918779699320),(1445,468430992873914404),(1447,56631627472937),(1448,14899929159),(1449,53881573171238),(1450,127008023117960),(1451,136354073288824),(1453,1035953266741813289),(1454,1148554809681100897),(1455,77380661402830224773333190),(1457,122408425186410819356295234),(1458,9371972902526926135401),(1459,1004420928631717972),(1460,7181320242),(1461,1139532215585407016),(1462,563003286044188704),(1463,32040297760945562395926534),(1464,1108007568553951303),(1465,1040453574143295654),(1466,118211795656837),(1467,114362967720069),(1468,68726725247067),(1469,15503966423),(1470,135254360342735),(1471,1026937276561686660),(1472,9076838540037124849798),(1473,13960265861),(1474,1026937277233332422),(1475,468430989316923428),(1476,8117378109642684268596),(1477,1040453574143000708),(1478,69827377872990),(1479,8486529173794392449040),(1480,990904630581035153),(1481,1153061709319676109),(1482,114360954527884),(1484,17114800372),(1485,68722698330144),(1486,4021863141561068068946),(1487,3837386693622704234528),(1488,1507349),(1489,234199826416320516),(1490,1468220762757849127),(1491,4021840609817492029444),(1492,269901155104287026273338302525),(1493,4021863141561068118101),(1494,6912622639),(1495,56628204453895),(1496,468430992672694351),(1497,140202431144134),(1498,1148553160413692102),(1499,55528894308372),(1502,999912377309855878),(1503,8412526037911579992116),(1504,1035945575395221638),(1505,1121513419298078868),(1507,122601385640006),(1508,140202833854684),(1509,1153047412648550576),(1510,139104933036216),(1511,17114800312),(1512,950348591616041092),(1513,6198763614035793461288),(1514,14429511775),(1515,13960265863),(1516,936845491127328904),(1517,15053115172981817532478),(1518,1099004218327867565),(1519,92368977051688),(1520,123314344747336099095494722),(1521,319784162389303300),(1522,1099008066954502308),(1523,12349218949),(1524,1121527164602982497),(1525,140753327890608),(1526,68725651120160),(1527,17181712606),(1528,140754468642997),(1529,302090316577803481804960055340),(1530,981901280825409620),(1531,1121517267790217349),(1534,454892702778163205),(1535,1121520017173348560),(1536,810715010317434962),(1537,123709958095053),(1538,12684009508),(1539,16040837295),(1540,16980287621),(1541,14765695109),(1542,105010273099817),(1543,1148555359436914878),(1544,1187973),(1545,9408875428115539132518),(1546,140203236540623),(1547,122059683774639),(1548,57181517258799),(1549,1153061709118496990),(1550,2150190453584290749503065928286212),(1551,17114521813),(1552,133),(1553,67076786634805),(1554,4094124070),(1555,123709823836367),(1556,130857387704535),(1557,140203236565190),(1558,16644472980),(1559,16980582569),(1560,1153061707440578750),(1561,9335174021313266614324),(1562,17114603728),(1564,125908377288852),(1565,139104932913377),(1566,1067452079008948356),(1567,1153061708313141438),(1568,140754602811582),(1569,1139548160517644476),(1570,15101313244),(1571,15101296855),(1572,136905708437673),(1576,8523317296),(1577,9445804952206936891567),(1578,270245118056177705),(1579,112711754195080),(1580,140754200461543),(1581,8523317280),(1582,1098995421161300116),(1583,936841640957542536),(1584,68723637919776),(1585,139104932913336),(1586,139103590449316),(1587,123709823869136),(1588,125908847075476),(1589,140754200477925),(1590,8523825262),(1591,122060220784775),(1592,1745032),(1593,16980582615),(1594,633902378470293639577623445666),(1595,136905574064343),(1596,77380661434349921922097252),(1597,8523259926),(1599,1098999269652856979),(1600,139102651064525),(1602,572013784035156009),(1603,1153052360450580625),(1606,1114133),(1607,13960249513),(1609,1212425),(1610,9445872510600199127202),(1611,32040223973969267557703684),(1612,135254830178519),(1614,68726725247029),(1615,5838782483),(1616,15503909011),(1617,1507509),(1619,16711868597),(1620,563017029335531597),(1621,1139536614974202025),(1622,140204712845487),(1623,10000244789),(1624,125908511531215),(1625,15033892960),(1628,140203236311206),(1629,314468809833471633322033012780),(1630,73753182891143742128226472),(1631,15089819494550180372486),(1632,563003285440069692),(1634,1252047979570151442),(1636,170161456337575601869779096912309474443270),(1637,12349243537),(1638,34088887427113),(1640,1157562007659970644),(1641,15053110685878018891834),(1642,563000534983090213),(1643,563000534513369133),(1644,47834259144711),(1645,46732801286149),(1646,12148088980),(1650,14315123789751604518916),(1651,1745041),(1652,121504558719036),(1654,572025879535558743),(1655,25994783133581884581265412),(1656,2028404386586195586889184733970438),(1657,69827377406000),(1658,17181909173),(1659,140203236565207),(1660,8523413693780387496070),(1661,139104932864184),(1663,12349513875),(1665,563003285574426644),(1666,110016824845891427021455428),(1667,32040223973969267557703701),(1668,3210030734989714432004),(1669,13289160849),(1670,140752589668557),(1671,68727664771117),(1672,122060220301447),(1673,69826371084375),(1676,2576128491667288936085707345477676),(1677,53332622811168),(1678,136349442162808),(1679,252559716987521837668862312452),(1681,1652857348336697348),(1682,2150158271677774314969489413120046),(1683,1639378441399214124),(1684,130855843766437),(1688,572017632325853246),(1689,136905774579814),(1690,1008926177124515936),(1691,140754468847821),(1695,454892702778335252),(1697,828759099802173573),(1698,2028404386586195586886435954900998),(1699,2576175536713549185944262510354485),(1700,1040455773166313607),(1702,119687567288493311217205314),(1703,1648378493358686257),(1707,110621361538171436483854377),(1708,56629010014249),(1710,1108020213407473862),(1711,136904567349432),(1712,1098979476296319140),(1715,2535563670948496279326199804018734),(1716,572023680042319913),(1718,549493036447842323),(1720,3173137246292539392004),(1721,74772965417045),(1722,122058542735495),(1723,1035945575865442471),(1724,1108003719927357575),(1725,1652879341253935148),(1726,1144036364498878599),(1727,103364026269789),(1728,69827377856572),(1729,50583374045252),(1730,136903493566660),(1731,4161232934),(1732,572024229798355023),(1733,572025878663045180),(1734,1002768005627685544232784904196),(1735,123709488275664),(1738,468429889603969032),(1739,3837377684775725506565),(1740,4464575992130506661895),(1741,563017030879060045),(1742,2150098843603384418182525842767876),(1745,262474118076930293647676858374),(1747,927837190683222150),(1748,982955826473932651420346269719),(1749,563017029469773901),(1751,7181320245),(1753,9933299847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751177 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f626984cb15f1 0x18143f4843314d1 0x10cc0f785bc8867 0x306a219c63b0ce2) (w 0x9442198865117a 0x304a219cb930c76 0x1f341c045bd89a6 0x1b6435e848111ea)) (q (w 0x18ec3e288010b7a 0x132c36c47cd9726 0x310457c84810db3 0x2b0c2b748bd98f2) (w 0x125c21648cb82ae 0x2edc53480c70576 0x94430287f316ca 0xb8c11882fe885b))) (q (q (w 0x3f42058bd091a7 0xcea472cc0b0852 0x207c3d68c410812 0x1e945c9863b0c0a) (w 0x10cc2a688cb092e 0x31d2216c251085a 0x10ce31d8c410e3e 0x10cc19d82b10db1)) (q (w 0x1e943f987db1726 0x299c5a785788867 0x16441dc46d98eda 0x20046208a670286) (w 0x1ea45c9864d103e 0x23921dcc6051016 0x2fc41dc464d81d2 0x1e9a1dcc4970866)))) (q (q (q (w 0xee20d0c6610342 0xedc4a943b9885a 0xa344af852f0426 0x3d444b867b1366) (w 0x10b6252892705ca 0x1e9430280e311c9 0x10b41dc4433892e 0x38c24b88e48773)) (q (w 0x1e9e3e0871f8c0a 0x19343fe43b98772 0x125c3de86050506 0xee43f2885715d2) (w 0xee64ff85c68507 0xa0c24b81450f19 0x91612281e28507 0x114a326c6890cc5))) (q (q (w 0x6419580230626 0x114e2498481003e 0x125c3ec860511c9 0x1ea4472449381c6) (w 0x23b65728882903f 0xa0c348842d0925 0x85c2cc428389ae 0x13c5b745998cea)) (q (w 0x109a33ac4370872 0xc9424b88ef81c6 0x243e0718c6891e3 0x1ac46a28b110e0d) (w 0xbc10581e705be 0x9a418082fd0636 0x19a218dc2511252 0x15a418d82bb028a))))) (q (q (q (q (w 0xa0c0cf860504a2 0x137c2338689000e 0x302c130859a828b 0x2fe05f82970102) (w 0x174c466850b0ffd 0xc5419a843707f2 0x15c4040836706ca 0x1f6405f4261914a)) (q (w 0xa0c0a282611016 0x137c23384e107ae 0x202c0af86a4817f 0x3414466850f0eca) (w 0x10dc07a83f90ba6 0xd9418a8335087a 0x1a44437808106ce 0x346c1eb8467017e))) (q (q (w 0xa0c32484e109be 0x144205fc689000e 0x181401f86690576 0x51624b863b04a2) (w 0x125c07180b50dbd 0x5143ec80b58f42 0x2fc34482830272 0x2d2130c2510ad2)) (q (w 0x2d634887d90272 0x125c47e8cdd103d 0x9841418605007e 0x10b414180bf016a) (w 0x2fe0408364816b 0xf5c130c325191d 0xa0c487846709ba 0x3cc3c240b5816a)))) (q (q (q (w 0x119c15d81088637 0x18ec38586911456 0xb7c37f41098af6 0x142e3e285a0887b) (w 0x10d619a84351061 0x1a4460d86bd0a15 0x1aec3d3450b8c76 0x14b42ec8755039e)) (q (w 0x29c46d7843b05be 0x51420180f3193e 0x227c24f84a50c92 0x1274348850b175a) (w 0x1c2a0a2c251016a 0x1c7a0a2c145092e 0x23f408282970f52 0x124c141803f028a))) (q (q (w 0x4f205ac0b5094a 0x1c9c37e41458d22 0x15a46788300839f 0x2c0415d82510d12) (w 0x153400384df08ce 0x120420487ac8a17 0x4fc0a28af90a23 0x2e4c2a685230c76)) (q (w 0x127408482510d22 0xa0c0cf86050a16 0x8e41304145816a 0x5141398b890902) (w 0x148c33882830c92 0x1a445c980b50a9a 0x4f42888380828b 0x20043e282510b7a)))))) (q (q (q (q (q (w 0x1a445c9863b0506 0x8bc4ff85c8827b 0x306c16e849d05fe 0x1a4409e859d0c8e) (w 0xe6c28b413d8c76 0x51409e4239873e 0x148c2168198827b 0x4f405a88f1028b)) (q (w 0x120621688788737 0x120412886c10925 0x2002285c39b027a 0x4f4285880b0d16) (w 0xc94632413d8736 0x1f0445e439b82d6 0x253a285c6911726 0x179c1ca85a3078a))) (q (q (w 0x1b5c3858a2b08a6 0x1a4431d816b1956 0x2d42a682830a16 0xa0c1cd8144872b) (w 0x51609e8395016a 0x296074890d0149 0x2921cac6910f99 0x7bc20b40a5852e)) (q (w 0xe561318671072a 0xe5424080a50505 0x2f02052c145027a 0xfd44dc836500b6) (w 0x4e44788b8f0102 0x10c414180b5014a 0x10b40f7871e80b7 0x10244d5405b80b6)))) (q (q (q (w 0x16c3de871e814b 0x1ac418d8bae80b7 0x2d616f86e90e06 0x6202dc71300b5) (w 0x314209ec3e107d6 0x12e41c04145845e 0xe5605886628507 0x9a21cdc2e50fe5)) (q (w 0x1be40af86ff057a 0x3d435d81911a3e 0x9444b58a71051e 0x10b603c85be8323) (w 0x2782229c49d0889 0x127433d44818272 0x158c2a885328a17 0x167c52845118aca))) (q (q (w 0x166e5c1830c8a5b 0xddc1f585af1a51 0x15fc0bb45a183a2 0x16fe0c08d9c8b7b) (w 0x13a2302c6a110c1 0x26da360c4b908f6 0x174c21b46d7805e 0x291237ecbb10762)) (q (w 0x1740cd4755831a 0x13aa3c2c5430a82 0xfc3fd47a788fa 0xa436947ad8ff2) (w 0xfc3bb402990a2 0x260c38847cd80b6 0x7c0118019061a 0x2cbc01f8bf4903f))))) (q (q (q (q (w 0x152e2f9854a9063 0x2992452c4b50f4d 0x120c05248bd8bca 0xb1c15f8d18814b) (w 0xfd412480ae91e3 0x249e3088a50921f 0x2c924a5c07d0f15 0x14b202ecc2b00ba)) (q (w 0x3152296c6190686 0x18ac54249538592 0xdd24b6c5e50bde 0x17dc220497388d6) (w 0x19dc3bd498b8bd6 0x126a4c8c5910b3a 0x185c60f85f9081a 0x19fc32a877b0c56))) (q (q (w 0xb5c3bc84670626 0xe861d084d70576 0x1ddc66082d70ef1 0x1df415d83a1116a) (w 0x12e43d343a1862a 0xfc02d88368bf3 0x26c65ae888a8f4f 0xd1c0a4814d0a8d)) (q (w 0x166a4dbc7b90c32 0x1864650835d1af2 0x16c3d6459b868e 0x1a8462c49b98ff6) (w 0x147461e86ac938f 0xb1453449d18bfa 0xe1a4f0c25113bb 0x2d4c37f49ef88fe)))) (q (q (q (w 0xcf41848721142b 0x19840f581a88613 0x95c37f415382a6 0x15e4568876d0522) (w 0x33ba184c0010612 0xa4c146804b0176 0x62460c823f12aa 0x5340a48a388177)) (q (w 0x27ec4bc87828cc3 0x8400b801d0c26 0x27de4fb8b98942f 0x51c0a586011ac1) (w 0x24344f0875c945f 0x5c0108d5f0ee2 0x62450b4a31803a 0xa743ae89c30efe))) (q (q (w 0x53400e80170042 0x28bc5188782942f 0x1f6450b8bcd0faa 0x7400b802113ee) (w 0x17f45cc4a178c26 0x8417289909463 0x1f14316801d002e 0x1d744f087d49323)) (q (w 0x84314890d0d36 0x1d7251cc01d002e 0x8451c829d1ab2 0x2916172801d002e) (w 0x1f62517c29b145d 0x745178783148a 0x256a522c021002e 0x29763ea8a51858a))))))) (q (q (q (q (q (q (w 0x1e0c0ab84fb00ce 0x19e0108017003a 0x1d7403388bb0eed 0x183c34a8bcf053a) (w 0x285c3dc8a450ce2 0x8400b801d145e 0x9f44c887d480cf 0x18442a188730fb2)) (q (w 0x1f140a4814d0fa2 0x9f401f8a5c84fb 0x28e414e875d02ae 0x1e0c50b87b900ce) (w 0x5c00e87d1145e 0x16c462c40678042 0x524308854304fb 0x5342fe81470a32))) (q (q (w 0x1d7439d87d890e7 0x5c0108c491732 0x1f624c8c5fd003a 0x1dfc4c8860f1b02) (w 0x15ec3ea82c510e6 0x1f042fe85190ae2 0x1e0c0a6814700ce 0x5c00e87d1145e)) (q (w 0x15ec3d840678042 0x1f4624789ee8f63 0x1ea447e860d0501 0x51c0a582bb058a) (w 0x7401080170eee 0x26461cb847690e7 0x12b24f7cc1f0ef5 0xb9452a44ad8a7a)))) (q (q (q (w 0x1dea29ec7c503de 0x5c3be82e511c6 0x26da50bc01d0042 0x164429e87d50f9a) (w 0x1f1400e80170042 0x19861a38660945f 0x194c6a78573128d 0x12a41c5877105f6)) (q (w 0x223c3bb88730956 0x1f2c3d781470002 0x18b43e282e50a7a 0x8400e87cd0faa) (w 0x33cc3c1453d802e 0x24340e18297045e 0x5240a38a398102 0x8400e87cd0faa))) (q (q (w 0x32344884a45802e 0x29f43da831506ae 0x1d742a987c10716 0x51c2a1853d148a) (w 0x19843dc814d0292 0x1f1400b8021003a 0x14f63e281490a8a 0x198621384670cad)) (q (w 0x28bc29e8a3d0ef5 0x840a681490f8a 0x255229ec01d002e 0x9407e823d00c2) (w 0x262414b875d125a 0x7429e81470296 0x1e0a3dcc0170042 0x19542e887b914d2))))) (q (q (q (q (w 0x109c04084670eba 0x1054439843114de 0x5340a3891f0ee2 0x1f343ea853d0a46) (w 0x1f1600b8021003a 0x4e43de848b0251 0x92c18080251132 0x1e9404081c3045e)) (q (w 0x1ee43c182db14d2 0x21cc0ef814903a6 0x1f343ea87c5082a 0x5340a3891f0ee2) (w 0x1ee600e80170042 0x1cf435a89730f79 0x36640ac8b4f04b2 0x17a42f7875d100a))) (q (q (w 0x262430688cd052e 0x195423382510f52 0x143c2b987b90ba2 0x1f1418a831f15be) (w 0x21cc3b8813f09ea 0x51c0a58415123e 0x148c3e587af029a 0x843e687d50a7a)) (q (w 0x335a3dcc01d002e 0x32401780b51afe 0x9445d6895b05f6 0xb6c04882c51252) (w 0xa5c117824b0f06 0x2844040890d0386 0x42a8813f0f4a 0x51c0e987b90f6a)))) (q (q (q (w 0x1f2c3d781df0292 0x1f343ea853d0a46 0x2d600e80170042 0xc543d2808114dd) (w 0x7400089110aa2 0x74e06384310a46 0x21cc39989290f05 0x14f405a80c703a6)) (q (w 0x5c01087cd0faa 0x3ac3ae40b5803a 0x8400e8523027e 0x5140e141d3802e) (w 0x247c43981d30102 0x5340a48147082a 0x8400e87cd0faa 0x28e43d241d3802e))) (q (q (w 0x74c3da80010aa2 0x5240a380b50fb2 0x743e687d50a7a 0x2d603380170042) (w 0x74e18a85090cc1 0x1cc400983390e55 0x1ebc2808451016e 0x27ba0efc4f50f96)) (q (w 0x267c2b981df0cfe 0x9444ad815f03a6 0x1df42a688730eee 0x31c00e8021002e) (w 0x1f520e9c8731252 0x1ddc29e81d313d2 0x7401080170efa 0x74c48f87c083a7)))))) (q (q (q (q (q (w 0x843bb814d028e 0x1ef20e9c01d002e 0x26bc14083a10916 0x1ea4399860d116a) (w 0x52c3bb840703a6 0x5c010877d028e 0x2b445d141d3803a 0x17442e680310522)) (q (w 0x269432a8cc1083a 0x119c5e441df88e2 0xcd450b43398caa 0x17442e6828d0a6a) (w 0x15440c484bd0672 0x7401080170efa 0x8dc12b88e88673 0xeec22784750462))) (q (q (w 0x19fc628893314aa 0xce43ec82e5126a 0xb5c3ea81df0f7a 0xa5c3ae85510312) (w 0x52c140827f0576 0x14f43e587af028e 0x1ea403380b503a6 0x52e010801d002e)) (q (w 0x1dea0efc0e10f51 0x31143de43399152 0x19fc24e846708e2 0x5c0108339126a) (w 0x51c13c82bb003a 0xcd422343398faa 0xa5c3ae81890f46 0x181c30587710672)))) (q (q (q (w 0x77c0a585db0bc2 0x7400b80210efa 0x14f43d480b503a6 0xd04551414b80ce) (w 0x131c266838683bf 0x18ec3488a2a8673 0x1dec38587c08743 0x8400b89791196)) (q (w 0x1f5424c8189003a 0x114629e8551058a 0x1dec2688da7026d 0x76449480c712f2) (w 0x7401080170efa 0x1144606818906ee 0x7400b853d0eba 0x123c60141d98042))) (q (q (w 0x32406586d088a3 0x284409f466184a2 0xada09fc523028e 0xb945b18bdb122e) (w 0x1a4434f87d90f7a 0xe243e587af120e 0xb0c3ea87590e12 0x24a415d82c5057a)) (q (w 0x94409f8bad0f96 0x31c4dd81d8827f 0x14f405a814b027e 0xf4c54d413f80ce) (w 0xe1a0ecc617079a 0xade19c86171932 0xce415b81d9026d 0x8416e82e50ef6))))) (q (q (q (q (w 0x1e3a0ecc01d002e 0xade033814b04c6 0x309c19cc965070d 0x3240ad43d38922) (w 0xb1419c87d482b7 0x1df409f814b056e 0x7400b8021016a 0xc56b81ec8673)) (q (w 0x25ac0c78cc50cc2 0x1bc43ac86b31ab2 0x1c243d78be10e06 0x2eb419c83ad0f96) (w 0xf4c3de853d04a2 0xaf416182c50faa 0x1df409f814b056e 0x8403380b503a6))) (q (q (w 0x4fc0ec801d002e 0x5c01080b50efa 0xffc20e401d803a 0x2ef41e6813080cf) (w 0x51c48f40b58886 0x121c509413f829a 0x52e4d2841c828f 0x14c20a6c5cd1b11)) (q (w 0x2de20e9c533174a 0x11ec27541d988d6 0xce6043811e856f 0x10ea1e6c6111701) (w 0x1ba417f43d38b9e 0x354072877c8a7b 0x1cc034877c8da3 0x1b403b877c8e57)))) (q (q (q (w 0x13d411f8b9e8e63 0x1ae03586da847f 0x222a36dc94314d1 0x18923c7c03f08e2) (w 0x1ebe14d85ff0e46 0x10ac3dac5e90c49 0xa6c2ff89ad0082 0x1ed2138c7af04e2)) (q (w 0xa6c1388c390bfe 0x9c414d810484e3 0x2224405884511ce 0x7d40ff814084e3) (w 0x5dc0bd846303a2 0x29444d4414184c6 0xd9a0a0c14f0282 0x17fc2158409027a))) (q (q (w 0x50401a804101ce 0x38c08040419112 0x1044448081053a 0x5062038bc28083) (w 0x106422804104e1 0x5ee24a84830031 0xc0206ec60d01b9 0x372138c1f303d6)) (q (w 0x348c2bc40dd8816 0x137c1d883dc8f5f 0x1bc3bd43dd89c6 0x6bc5b2836d0f6b) (w 0x20403087f3047a 0x53c01a807d0f42 0x106020884518e2 0x1ee609089390251)))))))) (q (q (q (q (q (q (q (w 0x32623e0c0e31089 0xf945ff47c5896a 0x17f427c851c8f97 0x21ce1a38710900b) (w 0x222a45ac4830851 0x13a2465c2c51276 0x189c49348e78916 0x2b72313c4f91a66)) (q (w 0x2b34271490d8d32 0xd0400c492788e2 0xe740a149399306 0x10a24a1c45b078a) (w 0x25ce20a846711fa 0x2474404849d12b9 0x1a841f98c3309de 0x187c2f4893a923b))) (q (q (w 0x20243d688e10d36 0x2e5230fc80918e6 0xbfa3d6c08907e2 0x50a470c67b09b2) (w 0x12ca4c1c3e507de 0x16fa4c4cc590bbe 0xfc40a1499f84ae 0x30606180c09353)) (q (w 0x30e5c68a27086d 0x18d24d6c3eb1795 0x250c1ae49ef8afa 0x50a4a1cabb068e) (w 0x3465883eb0906 0x20042a887db04c2 0x986192800d1286 0x50a4a1c08116a9)))) (q (q (q (w 0xfac1e28a138992 0x9cc5df8abb1286 0xc45f1426184c2 0x1e2a4a1c4371122) (w 0x25861eb83f512c2 0x285e1f984670ffa 0x202a513c6131931 0xc7c5094a2f93ce)) (q (w 0x111c1e285db084a 0xf162038a170886 0x26e2509cad1175d 0x192430f880712ca) (w 0x28f626484429473 0x201c4dc840d1185 0x4f2522c6490c3e 0x2041b28b7f147a))) (q (q (w 0x26e41a38bbf04c2 0x192430f880704e6 0xf84417814284e7 0x15ec4d685cb142e) (w 0x28e40a1482f84e6 0x44a4d6c3eb07c2 0x19ec2e7849d06aa 0x145418682e518da)) (q (w 0x20464785b300be 0x18f420685910f52 0x1f6c0b6822b03b6 0x16bc11288010aa2) (w 0x26b42e2837f148a 0x20bc348880b0af6 0x9cc4dc82610ff2 0x17e324861f100e))))) (q (q (q (q (w 0xf3c3d489390885 0x26b42e2805f0286 0x201c13989b90af6 0x19ea02fc6490c3e) (w 0x179c2f982e508a6 0x17142c8805f0b56 0x20bc348880b135a 0x26e4139857b0c06)) (q (w 0x17e324861f100e 0x44e26484cf0285 0x199c2a884f91001 0x4e417f416d8fb6) (w 0x1ff42cb88a48457 0x192430f88071372 0xb94084880a86ab 0x50a1bfc1390456))) (q (q (w 0xd541de848d115a 0x5b429d863f0ffa 0x1ea413986030af6 0x192430f88071372) (w 0x92c3c5837f00be 0x15ec02f822f02da 0x187c40382730c06 0x22b451b405f8c92)) (q (w 0x187c40389b9077a 0xdfc3fe416d8c92 0x14ec3c5863f02da 0x5b611787a90496) (w 0x17c2238335150d 0x192430f88071372 0x32c431c42738fb6 0x187c40389b9001a)))) (q (q (q (w 0x9cc400400d8c92 0x179c2f984f309f2 0x15ec301816d0cce 0xbfc172880a82db) (w 0x5b455487fd0212 0xfb44b2893884e7 0x4e43c583f50c42 0x187c40389b90f52)) (q (w 0x5b455487fd0c92 0x1714603892086ab 0x138c26f83d7093a 0xfac19089fc86ff) (w 0x259411389390f06 0x26e41a487a9093a 0xef6324861f100e 0x2ac4692814d1761))) (q (q (w 0x11bc1de8a5709c2 0xd1c400837f08ce 0x29dc4dc88030fea 0x9cc02f81091016) (w 0x5b455487fd06aa 0x1fe4324861f100e 0x252a0a6c57b001a 0xf5c692836507b2)) (q (w 0x295c68d84e11562 0x200c3fa814d1612 0x202c53b82731372 0x2aa43fe83550212) (w 0x201c00687f902da 0x26fa006c6490c3e 0x2bd41b1414d88ce 0x9ce03c8bd082db)))))) (q (q (q (q (q (w 0x50a1aac1130885 0x2341d5437f8132 0x9ec180408d8646 0x11a452b8b411a4a) (w 0x134426f84e11016 0x14d41098bbd093a 0x1ff409c88b315b2 0x17c40187f512fe)) (q (w 0x200427a8341066a 0x1e2c00687ff068e 0x43464087f90712 0x160424c808d0f06) (w 0x1ea44b2893907d6 0x187c40389b90692 0x185c55f427b8c92 0xef61fa8c868647))) (q (q (w 0x1fc1258a5f0385 0xf3c0bf8a48879f 0x1fc1b3831509ea 0xcd400687ff00be) (w 0x9ec1fa83471002 0x192430f88071372 0xcd402f8a8680ff 0x26e41a3880109ea)) (q (w 0x1ffc324861f100e 0x3603f87db001a 0x325433581150cb1 0x1c6c4838143090a) (w 0x2b1419182290f52 0x192430f88071372 0x202c268880b0d22 0x192430f88071372)))) (q (q (q (w 0x1fe4ac871a80bf 0x49208ac2e503c1 0x1e2c044806b0a26 0x113213dc2bb022a) (w 0x1ac5ca87830e36 0x9ec240878b0112 0xfac3d48499011a 0x17c3ed81b10b02)) (q (w 0x17e00683eb017e 0x201c00683551371 0x17c006c6490c3e 0x17c1bb800c80bf) (w 0x168c2668322801b 0x2fe2cc867880bf 0x6c62778a1709d5 0x110c1af831f0225))) (q (q (w 0x44e1a4806f078a 0x3172073c0e714a5 0xcd422383550bb6 0x6243ff84f50a6a) (w 0x1e0c400836d01ae 0x20403c88c30fb6 0x44e13084070226 0x1e0c06b83570281)) (q (w 0x184c073844700ae 0x101c08988070bfe 0x39e006880880af 0x1054089c8fd01f9) (w 0xa8c6b3405780ae 0x18b433c8b8d042e 0x12d425d81428283 0x9ee2418ac084c3))))) (q (q (q (q (w 0x10921aac0950155 0x8a44a7435f8bfe 0x8a631d86871342 0xdde040834716fd) (w 0x6fc2a383571009 0x6e630884f90372 0x5b6650834702d9 0x8720dfc3af0df9)) (q (w 0x35ea10ec2af03ee 0x223c05f82a3042e 0x2fe31684a91a26 0xa8e03d829d1109) (w 0xabe25784b9036d 0x21619680850755 0xcb630584f917b9 0xa021abc4110c89))) (q (q (w 0x182c0b885190406 0xf163058bdc875f 0x182c0b882d50501 0x1f8401f87e285ab) (w 0xcae1958516879f 0x1fe440380010ff5 0xcae304832a87b3 0x1096420803f10a1)) (q (w 0x19e201cc0390755 0x1d943808a550776 0x113c4a4444d8aee 0x19e433b820d0776) (w 0xe5c3248a9d05f6 0xb1433f862d139e 0x11ec243833a88a7 0x145606b80fe8a27)))) (q (q (q (w 0xc3c3c0830d0e21 0xc3c18683628b2f 0x82c1c788e88b33 0x2a9418082fd0cae) (w 0x1244e545ab97da 0x73c08d40498096 0x174449941cf867e 0x14dc1cb8946867f)) (q (w 0x113c316867f0ca6 0x223c1dd862d0caa 0x46c148453794aa 0xd3448a411b851e) (w 0xbec0f586528b5f 0x88c0cd41eb858e 0x16ce2a283d500b2 0x140a014c5fb0051))) (q (q (w 0x148c3134503898a 0x18e634a89888c4f 0x2c5a31fc4c9144d 0x17ec4f646458d22) (w 0x163624c858c8cb3 0x1e1a028c051039d 0xe1c40f41cf8ac6 0x5260a4859a870f)) (q (w 0xa9a0a9c54f02a5 0x153c2b742a78bfa 0x166e00386608adf 0x16aa0a0cae50281) (w 0x153443645ab953e 0x1594600466190ee 0x1da464e45658ace 0x106616283150832))))))) (q (q (q (q (q (q (w 0x2842333c8990f71 0x341a01cc57d0072 0x1bf620d841d153e 0x19d43b4c49d09d1) (w 0x18b46d5852307e6 0x106c23684670aca 0x15c431a478787f6 0x30c33a85db129a)) (q (w 0xfec2af84f90a46 0x29f42de86348187 0x7a40d345bd8bb6 0xa94103817f0e12) (w 0x16c46c087850a86 0x164422b41e98ae2 0x146c0bb81e51a52 0x15642ec85bd03d2))) (q (q (w 0x9c019802d09d6 0x325c233875f001e 0x1c041ba872f0e5a 0x30c24e84a90dfa) (w 0xfcc0008787062a 0x1d1c27c852309f6 0x15943168dab000e 0x13a2007c3fb0abe)) (q (w 0x106c233802d855e 0xc8401f83f307f6 0xe401640c3862a 0x1c443bc834311fe) (w 0x30c1f9881b0fbe 0x3e3a3803f001e 0x22ac09183a90121 0x8f417d82bb021a)))) (q (q (q (w 0x354496879f05ca 0xb601f87df0ef2 0x167c26183430b65 0xc844f740c387e6) (w 0xfc01687f081ab 0x13e457383c50e8e 0x23b433a400f801e 0xb42338768805b)) (q (w 0x19c429183f30dfa 0xfec2af862d1b56 0x25340f980be83d3 0x157c0f483730e0a) (w 0x148c27d83fb001e 0x25345d48b42801f 0xfec1b5846d0e0a 0x641878c2a817f))) (q (q (w 0x30c54a8023003e 0x3e00781ef0e8e 0x354305848f0071 0x1d1c1f9800f0642) (w 0x1a643208716801f 0x11fc1f98c668073 0x11fc25c84ec8187 0x3e061800e83d3)) (q (w 0x7be6d5855f0df9 0x1fc20b1c1631719 0x3c43b85510e8e 0x1cf2152c03f0002) (w 0xc8420d833b08ce 0x1dcc38883e3062a 0xfec21b8163066a 0x154415280c3001e))))) (q (q (q (q (w 0x30d41f142af8002 0xeb437e8ca90c5a 0x1c44029806f06a6 0x18dc20d8315103a) (w 0xfec21880bf055e 0xa9400784fb07e6 0x36ac37e42af8002 0xf8c31681ee86a7)) (q (w 0x127431b8bef0d32 0x3c3a383fb0002 0x7be15284fb017e 0xe0423a83ad0ce9) (w 0x1c4418a83210836 0x2fc0f78437066a 0xa9406184fb07f6 0x3e00782af10e2))) (q (q (w 0x11b44a68bab017d 0x1d1c14340bf8002 0x25da061c001001e 0x13a423386fd173a) (w 0x157c6d5802d093a 0xfec00080bf0c5a 0x19c4061852307e6 0x21b42a987f0805b)) (q (w 0xcd45e384e683df 0x1efc2e083a3074e 0xb45b2859d0d32 0xfc20a874703de) (w 0x3c1f9800107f6 0x86c2a1400f8186 0xb630a85ed130e 0x1492061c3e507a9)))) (q (q (q (w 0x1c642ec4107820e 0x351c13542a596d2 0xfec2af82510172 0x36040f8895a8173) (w 0xc841c342af8592 0xb26439852d1416 0x19521b5c29913f1 0x2be21b9c62f089e)) (q (w 0x20e21c3c3ef07ca 0xe9e42483a3807e 0xeae04785850755 0x1fb21f1c0db18fd) (w 0xa643e4444f8a4e 0xfc02d883a88af 0x1f5c14184ea89db 0x13b443a869d0922))) (q (q (w 0xf7c1c042839096 0x1a743e782828a4b 0xfc41d84ed10ea 0x124434e84f11096) (w 0xa0e42584ed10ea 0x14942744559897e 0x1496141849112ca 0x149425d84b50701)) (q (w 0x156422842838506 0xec45c642838506 0x16c3f043b38766 0x3540db44518fe2) (w 0x1b92292c5dd0c82 0x1d2c07e45598996 0x23722b2c133021a 0x14ec0e18585829e)))))) (q (q (q (q (q (w 0x164063874b0faa 0x37c3bc810f026e 0x3844048133021a 0x12e415b40598aca) (w 0x15961d480ae856f 0x12e4261848f036d 0x18141f984f109de 0x1c3c02944ef89ae)) (q (w 0x44423f846480a7 0x16ce1558cd288cb 0x78c0db816f0085 0x4a43bc810f0222) (w 0x1f543b788ab023e 0x4ac09680588087 0xa7c1ce8c5e82df 0x16f609080fb0c36))) (q (q (w 0x35142cd854d0001 0x8240f3804d1a3e 0xb7417d88a112d6 0x116c42180590192) (w 0xbc2de81b704f6 0x48415d892912b6 0x9440cf816f023e 0x3ec0218809053e)) (q (w 0x25404c8097105a 0x243a021c07d0c36 0x3c443416f810e 0x149c45b427b89de) (w 0xb9434589b510ee 0x221c44584a50002 0x72222dc27b10c2 0x3843a588090b0a)))) (q (q (q (w 0x327a2c2c0c701a6 0xb0c34045bd82fe 0xcc18082e303da 0x244409c822b0a0e) (w 0x14ec3cf82a111ba 0x1f5443f82510496 0x221c000827b10c2 0x2022150c22f033e)) (q (w 0x31c2c282a101c2 0x1a946a686888543 0x107437686f108de 0x284283803303da) (w 0x202446e891104a2 0x21fc06382a1052e 0x9ec43083fb105a 0x7b60cf88870002))) (q (q (w 0x237448885071101 0xa86128800107f6 0x10c3dc839d0151 0x6dc3cf808900f6) (w 0x16418084d30272 0xb740f281e70ab2 0x9440cf818302c2 0x20b435286ed1012)) (q (w 0x1ba429c8cb88087 0x21fc27d86bb0cc2 0x99c021405984a2 0x5fc51a40439012) (w 0x1ba45d6896b10ee 0x10c4ad82c30eb2 0x32c358805910da 0x10dc34483350542))))) (q (q (q (q (w 0x116c000882d10fe 0x221c1fd80a103da 0x2024128827b10c2 0x2eb40054059852e) (w 0x1c0c20d83171846 0x1ac45f083750eae 0x32fc15e82c30d56 0x23744ad80c90196)) (q (w 0x2e128882d10fe 0x1ad45f080430839 0x2c0f6882d10fe 0x28402c84a3093e) (w 0x116c33882971012 0xfec13d8861110e 0x32c01989108087 0x271429380508153))) (q (q (w 0x40798c9f14e2 0x1ad42838aae80a3 0x2c05480510086 0x28402c84a3093e) (w 0x20b443f82971012 0x413d886107f6 0x67c22d8671110e 0x2c0f681048017)) (q (w 0x14943a687848017 0x305419a8437093a 0x18542ce84f91856 0x1fc40f7855110ee) (w 0x221c000845b0016 0x2e64445400b87f6 0x21841fd8439094a 0x2202021c00b04f6)))) (q (q (q (w 0x10c07983fb0476 0x2c3538157105a 0x1ba46ac404384a2 0x554358815110fe) (w 0x1fc402180c9105a 0x10e1fd88090476 0x256c43f82c30dd1 0x16641680cb0d62)) (q (w 0x8ec3f88d5904da 0x10c1fd880904a2 0x10e3f88189193e 0x2a612880c904d9) (w 0x218424e84a51361 0x34c2082c00b04f6 0x32e42a2888b0b22 0x9ec43088b7066a))) (q (q (w 0x22440bf828b020a 0xa320f6c877020a 0x7b4136825100b2 0x9441fd899b0152) (w 0x20240218877020a 0x2fa413e8be480b3 0x53c353815710da 0x2024021887700b2)) (q (w 0x1fc4005827b10c2 0x16614d87c88087 0x328a054c07912c5 0x416021800b0536) (w 0x2e08288190015 0x112a024c0470091 0x41620686190992 0x23320f6c3470c41))))))))) (q (q (q (q (q (q (q (q (w 0x1ada0f7c40908f6 0x3f4054840b021a 0x16e4614427b81d2 0x9f65558b830392) (w 0x9f613e83471555 0x230c30c83470a95 0x32844aa88768543 0x1e7c03080a9047a)) (q (w 0x214c070892d01fa 0x9ec42187f10016 0x2a408141b5836a 0x6d4443829b19fe) (w 0x6d62a68ade8153 0xdd465d86d51989 0x9ee2eb83fd07fe 0x9de3fc8277100d))) (q (q (w 0x44a21bc2371735 0x11ee3ed845b8102 0x1e0a283c3f31869 0x44c216806f0a2a) (w 0x11ec0cf829f0ff2 0x22c2089c2770c36 0x252c081442d894a 0x51c1d281b088f7)) (q (w 0x1a5c63543a58d32 0x91612482448a2b 0x2572124c5dd0d05 0x149624e861f09a2) (w 0x110c1a4807d06a1 0x1e0c1f58b7686a3 0x103c13983491272 0x1ea422284431932)))) (q (q (q (w 0x1972292c5250c26 0x11c46c1452793ce 0x28ba29dc7f90a73 0x186c48e87fd04ee) (w 0x187c20a85250ff6 0x7d401e817c84ef 0x2c7c21f81c7038a 0x1ff42fe852682fb)) (q (w 0x14943fd861f123a 0x26ac2f08b9883eb 0xfac4ca81431016 0x1fe419a8a170786) (w 0x1ff413b836306ce 0x10fe29287fb123a 0x48c09082010121 0x28ba100ca1707d6))) (q (q (w 0xcd454488010c72 0x1e0c086820106ba 0x1bc07c807d00f2 0x187c48e87fd087e) (w 0x186c46485250ff6 0x14ea07cc1f50ffe 0x1ff407c831504ee 0x14943fd861f123a)) (q (w 0x24744f387fc81f3 0x202c30f85250ff6 0x2c8207cc0f9179e 0x15dc4a641f59a1e) (w 0x2762100c76b06ea 0x12fc5bd4277810e 0x223c24e88e6887f 0x3e440389b91012))))) (q (q (q (q (w 0x16ac271452580ae 0x14ee089880a8a4f 0x11cc26e838f0ca1 0xcd468489c4871f) (w 0x200440580311856 0x11c44f3841d0836 0x10c1fd8551177e 0x1fd43fd89b907b2)) (q (w 0x3e43ed88070ff2 0x2efc67b88008087 0x1f6c07c88070aa2 0x31c07c8c2c87b3) (w 0x152e3fc8471083a 0xfe42e98b710a69 0x20040c4854b0a6b 0x1f6c2688617166a))) (q (q (w 0x10e021880b07b2 0x11ea1ecc2e30d5d 0x1f6c14f8043022a 0x10e3fe80e701f2) (w 0x39e02184150a75 0x11ee02b89e70ff5 0x202402187fd01ce 0x11ec4044043801a)) (q (w 0x1e2a073c7fd001a 0x170c1de822f0456 0x16444bb85710d46 0x1fe423882e514aa) (w 0x10c006880901ce 0x39e3fe80f90ce2 0x26a2115c57d0b89 0x2241bf43bd87ce)))) (q (q (q (w 0x92c03d80af015a 0x11c422d804286ff 0x10c44dc88090ffa 0xdfa22dc0f9100e) (w 0xcd4119437f877a 0xc54018896106c2 0x44c1fd841d0836 0x1ff4073880b0fea)) (q (w 0x44e021808108b6 0x22a41fc89f11375 0x11c4073880b0086 0x1fe43fe800d1012) (w 0x3608987fb00ae 0x12f40d84043874a 0x10c3fc800f0ff6 0x3434c80f9100e))) (q (q (w 0x1e0c03b80fc8087 0xdfc05a810d023a 0x98423f814318de 0x119202bc00d091e) (w 0x13a44c1840d12da 0x202c172800d097e 0x227202bc0570086 0x1fe41f988e71256)) (q (w 0x15c3fd800f11fa 0x15e00680f9100e 0xcd41a38d691001 0x3e440384bf0886) (w 0x1fe400787fb001a 0x201c021880b001a 0x149205ac7db01f2 0x2d4172800d07e6)))))) (q (q (q (q (q (w 0x36021880b00ae 0x10e2a88b51158d 0x246202bc59112f5 0x191c42540b58d3e) (w 0x3e61da853081cf 0x44e23e848d165d 0x2cba08ec3911331 0x19da0a1c4b70982)) (q (w 0x6c61728189067e 0xaac33987090b65 0x29c41718a088467 0x1bd437886c9019e) (w 0x1932130c02f02c2 0x16c1d142ab8ad2 0xd86069892c867f 0x210a1bfc259133d))) (q (q (w 0x27421c8c8530016 0xc9461c891f007a 0xe8e25c8464807b 0x16540c68c190431) (w 0x8621d2c2eb0422 0x8442ca818d1522 0x2494462418d85d6 0x2e9a108c641098e)) (q (w 0x195c28482198726 0x32c20d8cd70e4a 0x11c44f989d70b9e 0x83c56443bd84a2) (w 0x83e12888a10522 0x116e30b84c71931 0x3a410ac4870429 0x4cc1e8812e81d3)))) (q (q (q (w 0x119612a8d6c87a3 0x11ee42a800f1089 0x121e597800f17e9 0x13aa260c1d10b1d) (w 0x3c41d4525896a 0x23d400645319096 0x112e49c844a8a77 0x211a2a5c4ed1095)) (q (w 0xcfc42445698f4e 0x161623989a2867f 0x224c28c82030409 0xd5e1ab8022840b) (w 0x218228cc5d1139d 0x124433544ef89de 0x16ce16387088b57 0x1b6a28cc51904d5))) (q (q (w 0x230a2dcc76308ce 0x11fc00c45c18be6 0xfcc02945c3891e 0x66c26085c480a7) (w 0xd342a244c1930a 0x5f44ef46058b3e 0x218c14e80811442 0x18441b58415157a)) (q (w 0x187e30087c882fb 0x1542dac5b506c9 0xf3627c8a05079a 0x25f230fc29b0c3d) (w 0x340c005462184a2 0x18840054637807e 0x187c0068855007e 0x3041028cbc8cbb))))) (q (q (q (q (w 0x13e43138c6b0b62 0x2a060c6110bfa 0x304437825113ba 0x215401f865d018e) (w 0x340be87f3082a 0x180422b40c18c3e 0x177c0b6827c82fb 0x15540408377002a)) (q (w 0x3040be8415053a 0x5b62e089c2802b 0x16d200ac0c1002a 0x31ac50f8a6b0372) (w 0x3041a380150c4e 0x18444fa40158c22 0x6e600a88450183 0x9440ab88cb04d1))) (q (q (w 0x27ec20587f3001a 0x1041c5886f0372 0x6e600a88450c22 0x16640bdc17b1815) (w 0x1f641b1834b0686 0xf842418a94840b 0xd2c1b2831f04fb 0x6e410283270b32)) (q (w 0xdde00a88450fb2 0x2a5420480e30851 0xd9418f85ff07c2 0x81419385990696) (w 0x5442287d90372 0x28b4188420586ee 0x18441af8c0b0be6 0xd7c1ce827c86bf)))) (q (q (q (w 0x5442287d906b6 0x1dea13ec1b9040a 0x8141ae834b00f2 0x1ed213ec27d0372) (w 0x6e4102827d064e 0x1cb200ac015108a 0x127c20041b98712 0x6461048190840b)) (q (w 0x177c6a4841301fd 0xa744fa88350aaa 0x279c41b42098c22 0x18444fa82090d42) (w 0x1ac2104c29d0c52 0x1aec37480f5005e 0xa4464f826904d6 0x9f6128800712d6))) (q (q (w 0x824193c7350029 0x318c4214209853a 0x30614e82090182 0x82631683fb1845) (w 0xb1410484fd12b5 0x1d841858c228413 0x186c15482090aae 0xfec42d819f0a46)) (q (w 0xa7439a80150c5a 0x8241b5800c8413 0x3043088abd108e 0x13bc2fd85548413) (w 0x19fc19342098412 0x11c40be800d058a 0xa743e485fb0722 0x30610480c1082a))))))) (q (q (q (q (q (q (w 0x9b4104c04d0b35 0x9441728c7b12f2 0xb9428584408553 0xc9e0bf89328617) (w 0x94414782090519 0x25e40bf8b728413 0x177c259801486b7 0xc9c2a1435f8aaa)) (q (w 0x15542ef82510c22 0x142c5c5432786be 0x16dc185853f1a86 0xd7c17283270b22) (w 0xa742aa86290bc2 0x304308817d001a 0xdfc14940c1803a 0x520bec007051e))) (q (q (w 0x32185c63905ca 0x333400643278c3e 0x1f94185861113f6 0x27ec006435f8182) (w 0x18441af82c506d7 0xd7c19884ee86bf 0xdde1628ccc86bf 0xd7c1858c3b09de)) (q (w 0x13ac1f7858886ff 0x19fc23384f10fae 0xdfc3508639002a 0xd7c61d84ef058a) (w 0x18044e3437f8182 0xd7e1af837f001a 0xd0c4758bd70981 0x22d21bfc59f07c2)))) (q (q (q (w 0x7e4126438b8812 0x115e17283768803 0x52260ca2d148d 0x13f61af89e70c72) (w 0x1c66686e71655 0x17f402c450b84a2 0x5202cc4fd1092 0x16400684b308ae)) (q (w 0x13f43f1884909f2 0x3043f18a690182 0x13f419382c504a2 0x482193cca700b3) (w 0xde409680d319d2 0x2245c5806b0156 0x18fc19d8c1107e2 0xddc0bf87890c0a))) (q (q (w 0x4e402c801d12f2 0xd7c17d822f05fa 0xc2c193800d058a 0x5631c80150182) (w 0x1e4202cc34d1545 0xa9c418430b822a 0xf341e580d5036e 0x13e45f48a6b08c6)) (q (w 0xd7c06086110bfa 0xcc443642a7802a 0x18444fd82a7064f 0x5419342a7802a) (w 0xf6204803c864f 0x27ec01e83310721 0x5430882a709f2 0xc9c53583270182))))) (q (q (q (q (w 0x1a3c114403d8182 0x24ac1bf81b68453 0x17fc27d80e30716 0xcc401e861113c6) (w 0xe4201ec0150182 0xf400a80c102da 0xbbc09a40158662 0x1dbc19c403d812e)) (q (w 0x364086803d0396 0x47c04381ca812f 0x23fc18740c1807a 0x28b41b141358b86) (w 0x6443e416d8696 0xa9e1dd84ac836f 0xd5a0dbc01f036d 0x132469a425f84be))) (q (q (w 0x7442c78bea864f 0x2e143df8921043e 0x35dc5bf41d187e6 0x1d440e381690f36) (w 0x5a60408299002a 0xa663f289970fe5 0x32198c2df07b1 0x38c495433992a2)) (q (w 0x1d7408683d0869b 0x24ac610806f0676 0x1bf21abc0e301fa 0xfec6d586510a0a) (w 0x1744227829086bf 0x1444e2803106be 0x11c400085390c6e 0xd7e26989ea80a3)))) (q (q (q (w 0x1d721bbc4d3060d 0x178c0378111018a 0x239407e833b0bc2 0x302c47780e3063e) (w 0x20fc4e7437f8f4a 0x223439b43cb858a 0x1f7405f8139159a 0xfc3f883fb0fd6)) (q (w 0xf46289837e879b 0x1f2a077c0ef0019 0x2c6c19d43d98976 0x16946298684889f) (w 0x12b6268892288c7 0x17fc20380e318b9 0x12cc6c587e08967 0x1fc44fb87f3058a))) (q (q (w 0x242406e875c8967 0x376203831f16ea 0xb1c15f8a0f18d9 0x1f84238867f122e) (w 0xe243ee839b01ba 0x18b400a87e90c26 0x12cc00689f70fe6 0x24b43c440dd8fe2)) (q (w 0x2e643f9431f8272 0x1fc423889cd0967 0x3743f1834d0fc2 0x12ee0068601063e) (w 0x2db46a6823b02b5 0xb144eb823b87f6 0xe243f587dd0976 0x1fc423880150fd2)))))) (q (q (q (q (q (w 0x3743f1834d0fc2 0x18dc3f144bb863e 0x386070800c89fb 0x275a27ec0c709f9) (w 0x13f425d4505858a 0x37606e834d0fc2 0x1f8225dc0c70c6d 0xcea25dc4bb01c6)) (q (w 0x101c2228b7d0992 0x77c19d44fd8fc2 0x141407045138c7e 0x1f8c30984fd08e2) (w 0x31c06e87f10976 0x13f606e85128977 0x137a289c4cf0675 0x974006453f8272))) (q (q (w 0xd7c4f387f284bb 0x13f43f180dd0fe2 0xf542c88cec8aab 0xd145cc83e10fe6) (w 0xf8c3ae833b013a 0x155406e8c0b0716 0x119c25d84fd0fc6 0x1fc423887e10bfe)) (q (w 0xf562ff838a868b 0x12ca18fc4bb063d 0x8ea259c7e313ce 0x1f9c16285051666) (w 0x12cc30085fd001a 0x1fac3ee83d50fc2 0xcec3f180150fd2 0xf842008c408477)))) (q (q (q (w 0xf563d285a30d2a 0x8ec1ea89db09bd 0x12ec27e8345063e 0x1d7206ec7f101ba) (w 0x80c4ea8085012a 0x43408782db03ee 0x1e9409081290dbe 0x87409740858112)) (q (w 0x2ac122810f024a 0x3b406d875d012a 0x2243d28b95010a 0x2562ee8a5a810b) (w 0x20f2076c6a11175 0x20fa090c87f00b6 0x9c418089cf03ce 0xb4c00641258586))) (q (q (w 0x5960b2800c825f 0x320fbc29b0019 0xa04006420384fe 0x8ee13c800c843b) (w 0x32138c8ab0019 0x39400640d981b2 0x9d613a800c81cb 0x3213cc6010019)) (q (w 0x1834006427f8c0e 0xa6e305800c8503 0x3214bc2970019 0xb34006425b84b6) (w 0xb3e167800c859b 0x320b5c16b0019 0x5d4006417182e2 0xa7e131829e82eb))))) (q (q (q (q (w 0x320bbc26302ed 0x233400642d385ae 0xb6e4b7800c85af 0x3218fc76f0019) (w 0x28ec0064345935e 0x100645f800c87ab 0x32259ca330019 0x29b400644bb9516)) (q (w 0x1556596800c89fb 0x322abc73f0019 0x1ccc00640f181e2 0x166e419800c8b13) (w 0x322d1c8130019 0x2dd400645b18d6e 0x15262a4800c8b6b 0x322dbcb190019))) (q (q (w 0x23dc00645c19046 0x177e578800c8b87 0x320e5c1cb0019 0x1d4c00645e38e46) (w 0x180667a800c8bf7 0x3220bc4170019 0x98c0fe460595ce 0x181e1318c2c83fb)) (q (w 0x199a305cca70019 0xebc006460d84c6 0xf161e2800c875f 0x3216ac2d50019) (w 0x2a400641ef83de 0x1846368800c8153 0x32049c0930019 0xcb400640e981d2)))) (q (q (q (w 0x25e04b800c865b 0x32060c0c10019 0x98c042400d82d2 0x101405b865e810b) (w 0x210400a883a82d3 0x40c037861084c7 0xa9c447440581fe 0x9ba153c62d0cee)) (q (w 0x90230fc0cb1236 0x212a120c5431402 0x72a313c263007e 0xde231cc31f140e) (w 0xb3410e465d821a 0x12f45f742cd84b6 0x16ce15f85b28cbf 0xf6060803d063d))) (q (q (w 0x19ba060cc0b0ab5 0xfcc6c7455b880e 0x19ae00e830c8ccf 0x19fc6c083731321) (w 0x19d60fb8a228ce7 0x1f840c48b9913c9 0x19d442086d3157a 0x175454346819082)) (q (w 0x2d2c41c468b851a 0x1a5e13c8c768d1f 0x185c32084c70d05 0x2e01f800a8d07) (w 0xffc1488a1311ad 0x624345469d8bae 0x37c06983788d17 0x108c1c9827a8d4f)))))))) (q (q (q (q (q (q (w 0x339c3c9427b883a 0x215462d81390d57 0x1ade41a85ff1732 0x15da368c2c50b71) (w 0xb1432a89cf072e 0x1b9e22b87e28aef 0xaec16285ab10a5 0x16ae286857112ce)) (q (w 0x16aa378c8df18d5 0x5442587e30d42 0x19d44288abd1092 0x24cc37845ab90a2) (w 0x62431481f704a2 0x1a843f180151096 0xb6a2d5c8510b56 0x16aa16dc5490e62))) (q (q (w 0x1e4a2a4c851157a 0x31840bf81390546 0xb942a4884712f2 0xa8e42882db10a2) (w 0x17f415185e70c49 0xdaa151c851053a 0x211c4fa8835152e 0x24a16dc8510a92)) (q (w 0x105400640938486 0xa8c16d85db0126 0x168a006c851053a 0xa74006883501de) (w 0xa8c16d85eb0bb6 0x2a5c35b400d90a2 0x1524423800d058a 0x3642889d310a2)))) (q (q (q (w 0x8244ad83310e85 0x2f3c42a40938196 0x36428829d001a 0x344298c2f10a1) (w 0x21545cc8850801b 0x6244bc80290547 0x1f8c42880151096 0x259c42442db801a)) (q (w 0xb6c42982c50fc6 0x1064660436b801a 0x15262388505058a 0xb6c42986e70545) (w 0x2144006836b0bfa 0x340fb8404801b 0x85c4b5400d90a2 0x97414242a38426))) (q (q (w 0x3ee07080fa850b 0xa4c027825901ed 0x6242a8868b1266 0xb9438181cf0d9e) (w 0xb6e0718c38809f 0xdb409f8273101d 0xe7c1e181b686d7 0xc94304851706c6)) (q (w 0x4fc13984090be6 0x4fe16d836b06da 0x6de2058409036d 0xb6e2bf81710a35) (w 0x134c192c5e71675 0xdb6297895e86d7 0x11421cfc2c50a31 0x4fc14343c38016))))) (q (q (q (q (w 0x101634c8c30850f 0xf461e8848b095d 0x113a204c1710439 0x16dc31c8087092a) (w 0x102e3d281cb014a 0x4e426f846711c9 0x1f9407782810f4a 0x1eb419d444f87a2)) (q (w 0x29420582ef06ee 0x1e9424a88e488a3 0x11443c445198502 0x279c3f980ef089e) (w 0x113e1e887e50786 0x2c6a228c0ef0a31 0xcea28cc5b70106 0x2941778451182e))) (q (q (w 0x8d42d94451893a 0xdd437482fd05fe 0x1e2409c83db0e5a 0x11440e5840b03ca) (w 0x1fcc22784a3093e 0x1e943f580ef13ce 0xf443f283c30fba 0xbf416e8356846b)) (q (w 0x2941e887e50272 0xd5e1e18235058a 0x21624a83f10109 0x264c126824513a9) (w 0xd7c04c83e706ee 0xd5c3c480850676 0x21605282350f4a 0x2d043e18c690fcd)))) (q (q (q (w 0x11ac233838f0fd6 0x8d431682c50cfe 0xf0c1e887e5085a 0xeb41bf43578fba) (w 0xb1433f846706ae 0x10c404287f313b6 0x8d41e887e50786 0x2bfc143408581c6)) (q (w 0x21460f87e2846b 0x132428942878fe6 0x57c0b4850086af 0x8d4287415f84d2) (w 0x10540af85d504ca 0x18243f38427062a 0x38c20384670852 0x360449480850fc6))) (q (q (w 0x18b44c682c5050e 0x13f457a415f850e 0x874468849d1a22 0x1fcc316867f0576) (w 0xcec5be85eb0c2e 0x31744b983d50716 0x2143f1840701de 0xac20afc15f0502)) (q (w 0x1f8c0af87f103be 0x233c4124169810a 0x231c0b487b706ae 0x1f8c203815f0fe2) (w 0x183c1144085810a 0x5a61cd888e82bf 0x10cc06e83d10fc9 0x94a042c0850fde)))))) (q (q (q (q (q (w 0x19c40b44229857a 0x8d6338839a82d3 0xaec169820904d5 0x19e44d9862b0cda) (w 0x1f8400587f1046a 0x1fc4301857b010a 0x2f4c057416982d2 0x1bec3ae406b80d6)) (q (w 0x9140358083010e 0x1e9426882271326 0x1ac1e687e280d7 0x137c1eb81390f12) (w 0x1c2c3f8847109ba 0x2143f081690fe6 0x20e268835080d7 0x133426385870675))) (q (q (w 0x3740af83cf1146 0x1e9403587ef0bfa 0x1ae0b487f3010a 0x1f9434c84bd09d5) (w 0x2be0b487f300d6 0x3c3f7860f0a29 0x1ac3f280af0fc6 0x2143f081690fe6)) (q (w 0x2be0f3895a80d7 0x152429c89430f55 0x2c1fd800f0fca 0x1f8400a87ef0fc6) (w 0x6c5c0415f810a 0x4f45c1401b8c32 0x5b41e384c082d3 0x13e400d81690eba)))) (q (q (q (w 0x57c1a386bf0c32 0xd1c082806b0fd2 0x6e03587e902be 0x74a035c3b10401) (w 0x19dc37f85cd0e42 0xd443c441059626 0x25da0afc7a50272 0x18b4238892703ea)) (q (w 0x18f4527844a82d3 0x179430185ed0bde 0xaec1cd82fc82db 0x180c2bd816d0cda) (w 0x129c0af81690fe2 0x1fac62387e50942 0x2143f087dd0f4a 0x19c400d849d09f6))) (q (q (w 0xd9c11c893882d3 0x178428e803506c6 0x1e94194840d0be6 0xd44678310806b) (w 0x6c24e87a5081e 0xd60b487f31152 0x91403e83f50ad5 0x72c09c81db0f12)) (q (w 0x148c37e82db124e 0x11c41fd84fb0f4a 0x1f9429c83150a92 0x2143f0800b001e) (w 0x10d44e241698fc6 0x145c2b88d09133a 0x5a43f484f90c2a 0x152418a80310536))))) (q (q (q (q (w 0x127c23885390c6e 0x3c3f289db0946 0x1f8c005801b0fba 0x5a604287e1006a) (w 0x1fbc06e8b150fc9 0xd404283cf02d2 0x5d410e401b8036 0x25ac02688a0806b)) (q (w 0x94466b809282d3 0x2a0b6c2c50a0a 0x13f42b6417593ce 0x1fc20facc2101c2) (w 0x77c0fa8a9716d6 0x1f840ba87e30036 0xd43ae4201810a 0xcec506898b18de))) (q (q (w 0x126416986171272 0x2143d283cf090a 0xd6070829b0036 0x1f8c1fd849f0df9) (w 0xd43f8892703ea 0x13ec24e83b109b6 0x8043f9801b08ce 0x1f8a11ac0850fc2)) (q (w 0x1e2403e81f51ae6 0x119c11a84df0272 0x8d604287e10036 0x127c24d83890df9) (w 0x1fc422e83fb0946 0xd4070803d0fc6 0x4e424e878902be 0x1e9411a84e309ba)))) (q (q (q (w 0x135c00d846709f6 0x2143f082010fe6 0x1f8c2a4800a806b 0x8d601a80850fc2) (w 0x116c22184991271 0x1e943f5816d0fe2 0x1fcc00d846709f6 0xd404287e10402)) (q (w 0xd624e82350862 0xd426f84d102bd 0x1fcc00d8467046a 0xfec1a940358402) (w 0x2c5449a415f8016 0x3c3f785fd0532 0x1f9404287e10016 0x11fc19d4201806a))) (q (w 0xd43f2801b091e 0x1f9410087e3115a 0x22b419d401b806a 0x25fa01ac48f08fe) (w 0x2f7c07e891506b2 0x1ac931006a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(2,2150150837085292667578302660231172),(3,67),(5,8322211925),(6,14362280022),(7,123703179010133),(8,1040491),(9,1805979735667294212),(10,2040039),(12,119860593524869),(13,15369306152),(14,163),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(20,139104664338552),(22,77078282337941328869294242),(26,123709487906856),(27,16510574807),(28,140203236532443),(30,77077212084469148891095092),(31,16979255381),(32,139649050722388),(33,8191322712474034954281),(36,5838544903),(39,21103948879502309763234736737993719849),(40,2535600811265737796467859264962582),(41,140752589480072),(43,9445669784289161371740),(44,15503909071),(45,139102516093015),(46,140203236565127),(47,140204712845519),(50,9740317738225044078596),(51,50583239294995),(53,67793163348704680956152361997153353772),(56,9150242661430939549736),(58,8486529217774857560160),(63,9334989353934247829640),(65,140202162274449),(66,14295564328),(70,1062970472298815621),(73,2150183031989975479445563994603541),(74,1130533264211607716),(75,9408839365779455615028),(77,837764099563708551),(80,47834259169287),(82,17114554581),(83,792728651904958600),(84,16912449588),(87,32988906004525),(89,10404378035472652779547),(90,1139541562978214096),(92,8295820002446354681567638094102581),(93,164713947643010271641226181271093097340932),(94,9408979014204362342453),(95,563016479982411861),(96,9150575969585947787384),(97,8781663611061588770958),(106,134155922612429),(108,10000425012),(110,1135044006570106920),(112,1220660),(114,10000310324),(115,9408979005958091751510),(116,123709353992244),(117,572014334193623081),(118,136905708282069),(119,14295408692),(120,117112082309172),(124,4058752127208774164559),(125,12349145140),(130,21103725760616665366321801553984733228),(131,85233956170207278378991634),(132,1148557008569114656),(137,9335065932723589333078),(138,69825498259473),(139,123709756170384),(141,10847144909993683369990),(142,68727664648261),(144,558512881428783188),(146,68723033874464),(151,12684992564),(154,8302030241950000758918),(158,14631444613),(159,1876181),(160,314474552378742799696000467005),(161,9408852910117939150934),(162,11879309372),(163,140752589594829),(164,1040449725517136039),(165,563000536660934676),(166,122610378350624),(169,463926289976598566),(173,14647097636781151133702),(175,36875927261441581319364686),(176,10773348923201055662084),(177,38388006931717495716503634),(178,95119098552372),(179,1117016417478754424),(180,4161183751),(181,125905424130100),(182,309517050045328049590243860520),(183,11611021448),(184,125905692565556),(186,69825498636373),(187,774711505958502453),(188,1026915284316102788),(189,14295875717),(190,3910988990995329368068),(193,2028404387190916764624879892971526),(194,2150173131189928839054456693186604),(197,123155302629472),(198,69825900986415),(200,17614340000019892293831589929423274023),(204,9371981942711529709673),(205,95668787273862),(206,126455716831366),(208,36574064813484140019458089),(213,139652876345486),(216,69826371182633),(218,544994935452770372),(219,117112150016204),(220,14942785995908504469570),(222,463926290513526825),(223,468430991934496847),(229,1148513574035144756),(231,4095636594410358423596),(232,633902076201855196124281471180),(233,98531513050719486512644174),(234,918837137985609860),(235,468412297619251205),(236,68726725288027),(238,141304223744096),(239,1761487),(240,53330475032593),(241,102266259734690),(244,140752589643984),(245,68727664525357),(246,127008023117969),(247,123709756710964),(250,118208774701096),(251,16711622708),(252,140753461969069),(254,9372085527150213128245),(257,9002839868169239298100),(258,53332421566486),(260,387356301359226901),(263,2150190453584585937943940529537028),(264,77077138554231571340345476),(266,123709353992340),(268,490947339595644932),(270,9002857882567748780084),(275,14899970195),(276,3959857172),(277,1071982619355881648),(278,9408695258289840373905),(281,37481238784529428497416236),(284,1099004218328096973),(285,846777896022474804),(287,468430992873742368),(288,633899657833711630902858481830),(290,102266460979345),(292,9445881518900643741918),(294,140200551743650),(297,32989308690452),(301,12550823988),(302,12013690932),(303,74357940935334443680751763),(304,262473514684102779394083561493),(305,116556286443604),(312,103363959160884),(313,116009349562505),(314,103916265185332),(315,114360820310158),(316,16712114228),(317,21103705478203434309998731613725622292),(318,3911164655021572136998),(319,16980549684),(320,16443416628),(321,139103657795686),(322,117107921674292),(324,9408974510600371904551),(330,1000287592003346619396503273478),(331,12416524340),(333,16443547700),(335,136351858360373),(336,130857387614374),(337,7449518127),(338,2474706541639984282934696663859250),(339,2576175536713659888931101622157374),(340,572004437380735012),(341,3468379745207820918788),(342,1576329145255452749),(343,69827377405997),(345,139652876320910),(346,1297089473402077225),(347,140752589643989),(356,127008962781399),(357,1153061709319823535),(358,1098981124422664244),(359,139100906020916),(360,69822142816288),(361,16980090932),(362,9335083923479846879284),(363,120960574963764),(368,14905541226988338266156),(371,69827176136751),(385,80273342496835),(386,1117016417612955768),(387,122059683774609),(388,772468305686193598763437011873823321774538820354471936004),(389,7822068075424689848361),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(397,1787976885251268612),(398,1459221259950268420),(399,103915527094324),(401,1148557009174118615),(402,1148548762098712766),(403,8265145765950108827744),(405,8707894651365021622478),(406,127008962355252),(408,213862125658156),(409,1076487319165960318),(412,1148557007630123060),(413,981897982156013608),(414,1468220762757849094),(415,1139536064412590180),(418,117112082825268),(422,1745101),(423,14430101639),(426,936845489248239751),(429,8523395679381877678133),(432,1204369),(436,1139544861982810300),(437,1148548762098589886),(438,38387490413872933589631015),(439,1824013929413140486),(440,495453140528185385),(441,68725852823612),(442,15053020595190753755202),(443,140201625632913),(444,923326993851793540),(446,932334193106534532),(448,1035947774888738918),(449,986377388634980484),(450,3837386693624248025165),(451,1026944424730042468),(453,134155117174932),(454,139103322210511),(455,563017030140936269),(456,138552828133500),(458,378315014492176388),(460,1148554259388268664),(463,68726724927508),(464,140204712960188),(465,137454054760658),(466,572014334193319983),(467,1139536064413335652),(469,990906280989720749),(471,8449626697142906290228),(473,69827377635407),(476,77380034168461628520775712),(478,563003285440004149),(479,38387453479846891496267846),(480,1507463),(482,125909249400884),(484,9335169515514951745656),(485,68726724927524),(487,1139528367697362984),(489,67625804152854),(490,118211795779636),(492,1121520017039089871),(493,563003284902903825),(494,12396648917279309037584),(497,134155184283795),(500,9335183041157240832120),(502,139103590523025),(512,1139514621251829812),(514,140202833731774),(516,73752924452052736723288116),(521,10000318548),(523,1148557008703864884),(524,8449171782446271078421),(530,1139547059529613432),(535,1130537661654278292),(539,68722496970784),(542,1769972931901112364),(543,15503990999),(545,14899929286),(548,17114521735),(550,172884214057994753364200401150315172708396),(553,4686036000755170132021),(554,52232909922324),(555,69827377405993),(557,17114554583),(559,5213203264276220065956782671282351),(561,77380661420849021664755887),(562,549493036447866899),(571,262472305979671137239970709570),(572,110016861721360227189096492),(573,9371959417022582866041),(576,53330340814865),(579,68010121097625910757654649),(585,139654957015166),(598,9445881518898629935266),(599,15101296847),(601,1022420481855488052),(605,139102516822068),(618,1153061709118496958),(630,1139537157682937943),(631,138555176222816),(635,1121517267924459668),(638,14429610036),(641,140202699489376),(642,68725651185684),(643,2089185),(645,262469584678925240280568446980),(646,486445391383273513),(648,544994385696464934),(652,9408771811784910741556),(653,129757741613220),(656,8254898198),(658,1153045214430716119),(659,309514329667076999896671682592),(662,127008962699471),(664,8486515701484524347494),(666,74357129228999522687541286),(667,38388006936220543708807228),(668,563003285574426692),(669,77380587633839737316589620),(670,1819512526795538464),(671,53332622934033),(674,130857387475110),(676,1031393040654835765),(677,1139537163924217958),(682,140204712501300),(683,990910129817288756),(684,17114554558),(685,140202162692303),(686,1040401339421220926),(687,572025877991931983),(690,8154397742013869072520),(692,1139533865389334624),(695,477438192128532521),(698,68726255484973),(699,13429792702690895503404),(700,1648386740299874350),(706,2576175538225075449395465035399212),(708,81922609545268),(710,9445872489157440684194),(711,1135037413527748780),(715,729663412976517216),(716,729663413110751364),(717,140204712960052),(720,1144040762948034725),(721,9003038029852318007348),(723,436900846203306001),(726,139102448779348),(727,127008694264015),(728,945840594076459060),(729,1842040974185308206),(730,118211795263540),(731,1148515222631358516),(732,64379912048927321551708201),(734,11207893011),(735,262463237744544753136515039236),(736,139103590686772),(737,140754468692020),(751,136903493189684),(753,1112492474402766900),(760,77380661434362020106969276),(764,140754468741339),(765,828757999954968628),(768,17181909044),(770,125909249073204),(771,16644210741),(773,16711868468),(774,76170444090417764734468149),(776,963852242866847796),(782,311992929939422362203222278210),(783,46733271146501),(784,8389042196),(785,9224371956932157210771),(787,9335088446873300566118),(788,17181909176),(794,1099008066954502340),(795,53332153114644),(796,77077138351540447627845684),(799,16711901399),(801,1148553160883421371),(802,1148557009576493229),(803,140204712976574),(806,3468379745205874638852),(812,16980582646),(813,17114833145),(814,923326994455773316),(815,140754602959063),(816,9298194966416557285481),(817,378313914779222020),(819,15101255893),(821,108311694327940),(823,140202162667727),(825,2576175536713659911448000381599804),(830,38387453524891684802445374),(831,69827377725500),(832,9335065927769477931092),(833,1153061708313092311),(836,6308945939),(837,468430990793490473),(839,68916593605952107541200932),(841,139103322087600),(843,136904298913844),(846,2109625644049722315817838665056260),(850,1751936540138848260),(851,112710814703750),(852,1769950938648330244),(853,117662039064592),(854,1121526064957112516),(855,1751958533056086060),(856,1823994134176776196),(857,3318039),(858,1842008532686258180),(861,55528894382125),(862,140754602934447),(864,123709756711120),(866,3252501),(868,3318037),(869,3350805),(872,7858875982535073374249),(873,139104663568468),(874,3350807),(875,262473513614020486333089488917),(876,14462814863972964352041),(877,4612140932571314167849),(878,3318043),(879,9335043388883439091857),(882,14899962046),(884,222108462866476),(885,3350817),(887,16912310364),(889,17114603742),(891,77380661294670157846200361),(895,1769972931565568044),(897,1783483730447679532),(898,68725584339004),(899,1819512527466643500),(900,1842030525603495980),(901,140204712960220),(902,1148555359436857534),(904,15101116612),(905,16980386005),(909,139100905914530),(911,16980287650),(914,563000534983155748),(915,3318087),(917,963850594338021462),(918,14942340130748496445506),(924,3318097),(925,69825901010985),(928,9408974452874400833575),(930,119688268305299409180672066),(932,32040297805993102333558828),(935,3318111),(938,495453140528439343),(940,1819512527668027438),(941,80273342496875),(947,37782953708079374922121269),(952,1026900988382969956),(955,954843394345042004),(956,1134987379439861884),(957,1143994578694602878),(958,963850593599782998),(959,1035908187637710950),(960,1008886589873487968),(966,1153060609606852828),(967,9371513496330056687701),(977,544992186539229222),(981,563003285440184340),(983,311994440469399473598249353220),(984,139103724937380),(985,56628405936150),(987,1139531666433941652),(989,887268507200053349),(991,9445868003702574022860),(992,139647976980564),(993,68727664844845),(994,135255031505111),(995,1153060609606852813),(998,9334710100518767632471),(1000,123709890871459),(1001,1153060608197230779),(1007,15503990919),(1019,2150098844208105591415719610859524),(1035,1117012568181407864),(1037,15369773189),(1040,1148557008704159797),(1043,633901773896676297839133237289),(1045,1116972980930379896),(1048,9335034403677772824780),(1063,9445881510652762488994),(1070,8389492795),(1076,8389599285),(1094,463924093772251215),(1095,69827377741886),(1096,51682885672982),(1098,68726255427661),(1099,69825297276990),(1101,8523595798),(1103,57181517570055),(1104,4161183766),(1106,1153060607929049303),(1107,463926292660953093),(1108,17114521810),(1111,8389484597),(1116,1153061706232332450),(1118,16846086342),(1120,1139544861513105604),(1121,15503909074),(1122,968383332164452484),(1128,8523825246),(1129,3154452512),(1130,4464566955791106752548),(1131,3173137230899041058820),(1132,4665518774183152036644019984539784),(1133,17181712604),(1134,3557064724),(1136,4685968444013792444464),(1137,17114521798),(1138,1098999269652971668),(1140,262470492037476332793191841836),(1141,15503843494),(1144,2576175536713622981926657091674158),(1145,463922444504784918),(1148,91817744515134),(1149,963872030854643752),(1150,9999908916),(1151,123709890871443),(1152,13758939272),(1153,1212551),(1154,1153060607593390268),(1155,140754468577468),(1156,135254360342663),(1157,1842030525804879918),(1158,1148544913673683120),(1161,125909182636167),(1162,15101255878),(1163,69825498669118),(1171,563003285440143392),(1172,4026966036),(1173,14295867540),(1174,1212561),(1175,1121512867863625780),(1177,8523235366),(1178,8523849822),(1179,16980386012),(1180,981902929958592674),(1181,16980287698),(1182,572024227046481959),(1183,13758922888),(1184,14295867528),(1186,12818202662),(1188,274854729019115366590001463342),(1191,9445881522749001547998),(1193,562979093835259945),(1194,544992182982221832),(1195,9002970490152766119957),(1196,114360954527880),(1197,4026966052),(1202,16980336855),(1203,55529364168745),(1204,495453140528119846),(1205,4161183782),(1208,563007134804648013),(1210,3837377660034230853670),(1211,69827377856604),(1212,8523259942),(1216,9445804942310728138925),(1219,1148555905367113890),(1223,69827377725493),(1230,68726725247027),(1234,68725651431484),(1235,563000536661000252),(1241,69825297104947),(1242,69825297104934),(1243,15503482966),(1246,1148553160883396798),(1248,2072801),(1252,3557081110),(1259,563000534983155732),(1264,68726255165481),(1265,136905708183736),(1266,1144030859222229030),(1267,69827377766487),(1268,16980304085),(1270,139104933036276),(1273,563017030140862524),(1275,17114800343),(1279,114905475432480),(1281,1071986467646333095),(1287,314470321470415540720478142508),(1288,15369609380),(1290,118780872928278789386240038),(1292,17181712591),(1293,140752589553869),(1294,9076870067985174544455),(1297,16711950520),(1298,454910295165779973),(1300,120958897053844),(1301,1153060609606852796),(1304,17114800357),(1311,140202833797318),(1312,127008962699430),(1313,1026917481862799460),(1317,15101116552),(1318,9335174021313602404500),(1319,134155788370125),(1320,8389042212),(1322,69827377872958),(1323,8523595835),(1324,77380661402821425928437922),(1328,9445881522747390746814),(1329,495453140528414761),(1331,60480052568105),(1336,5838979091),(1338,53332421550148),(1340,140204712845502),(1341,1130538761300140230),(1343,68723637919792),(1345,122058542555271),(1347,468430992672604201),(1348,56631627399209),(1351,1117015317564457080),(1352,8523227183),(1355,572025878663045173),(1356,8523287566048020906046),(1357,77078097870495646521802942),(1362,8389361723),(1363,9408965508355497582782),(1364,139103590686896),(1369,2535563671855448907461402672087084),(1370,2150175606465360032561456914800686),(1371,32947139744644019507281964),(1373,127008492937429),(1378,1148557008100319422),(1379,572014334193483817),(1381,29140078370836),(1383,68725651152941),(1384,468430992672219143),(1385,21103746035596512793178755023663218732),(1388,3837386691975785865248),(1389,1135029716073300092),(1397,279256165802909733),(1399,140203236540631),(1401,69827377455136),(1403,468396903785209861),(1404,1026940575633997924),(1406,544994935452770340),(1407,15503909077),(1409,135255434215631),(1410,1148556458747240655),(1413,468400752277233669),(1414,7932671966029300613161),(1415,572024229395554366),(1422,139103590695076),(1423,1026937276561793160),(1424,269902968788186869195566759980),(1426,140203236565158),(1427,1819512527466668073),(1431,981902380337037398),(1432,47830500802579),(1434,140203236507863),(1435,9445872513900546457788),(1436,8389091360),(1438,140202162667718),(1439,140202162692231),(1444,1117010918779699320),(1447,56631627472937),(1450,127008023117960),(1451,136354073288824),(1453,1035953266741813289),(1455,77380661402830224773333190),(1457,122408425186410819356295234),(1459,1004420928631717972),(1462,563003286044188704),(1471,1026937276561686660),(1475,468430989316923428),(1478,69827377872990),(1480,990904630581035153),(1482,114360954527884),(1484,17114800372),(1488,1507349),(1489,234199826416320516),(1494,6912622639),(1497,140202431144134),(1498,1148553160413692102),(1499,55528894308372),(1511,17114800312),(1514,14429511775),(1516,936845491127328904),(1517,15053115172981817532478),(1523,12349218949),(1527,17181712606),(1529,302090316577803481804960055340),(1530,981901280825409620),(1531,1121517267790217349),(1534,454892702778163205),(1538,12684009508),(1540,16980287621),(1543,1148555359436914878),(1546,140203236540623),(1548,57181517258799),(1549,1153061709118496990),(1550,2150190453584290749503065928286212),(1551,17114521813),(1552,133),(1553,67076786634805),(1554,4094124070),(1557,140203236565190),(1559,16980582569),(1567,1153061708313141438),(1568,140754602811582),(1569,1139548160517644476),(1571,15101296855),(1576,8523317296),(1579,112711754195080),(1581,8523317280),(1582,1098995421161300116),(1589,140754200477925),(1590,8523825262),(1593,16980582615),(1597,8523259926),(1602,572013784035156009),(1609,1212425),(1611,32040223973969267557703684),(1614,68726725247029),(1615,5838782483),(1616,15503909011),(1620,563017029335531597),(1622,140204712845487),(1623,10000244789),(1625,15033892960),(1628,140203236311206),(1632,563003285440069692),(1634,1252047979570151442),(1636,170161456337575601869779096912309474443270),(1637,12349243537),(1638,34088887427113),(1640,1157562007659970644),(1642,563000534983090213),(1643,563000534513369133),(1644,47834259144711),(1645,46732801286149),(1650,14315123789751604518916),(1651,1745041),(1654,572025879535558743),(1659,140203236565207),(1660,8523413693780387496070),(1661,139104932864184),(1668,3210030734989714432004),(1669,13289160849),(1670,140752589668557),(1671,68727664771117),(1678,136349442162808),(1683,1639378441399214124),(1690,1008926177124515936),(1691,140754468847821),(1695,454892702778335252),(1698,2028404386586195586886435954900998),(1707,110621361538171436483854377),(1708,56629010014249),(1710,1108020213407473862),(1720,3173137246292539392004),(1722,122058542735495),(1726,1144036364498878599),(1728,69827377856572),(1730,136903493566660),(1731,4161232934),(1732,572024229798355023),(1734,1002768005627685544232784904196),(1738,468429889603969032),(1739,3837377684775725506565),(1740,4464575992130506661895),(1741,563017030879060045),(1745,262474118076930293647676858374),(1748,982955826473932651420346269719),(1749,563017029469773901),(1753,9933299847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751177 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7c30383c10d4d 0x2a5c3f889650676 0x1f943d281f503be 0x80604287e1006a) (w 0xb1464e87671981 0x118c38d423588e2 0xa1e1f58581120e 0x18ec02f845b0676)) (q (w 0x7d411a87f10d22 0x1e9410087f30c2e 0x6c3f380850fc2 0x3720fac0350fca) (w 0xd43f281f518e6 0x74e2bc81d2806b 0xef20fac7210eda 0x1c6c3224201858a))) (q (q (w 0xa6630b8cad095a 0x543508b0503a1 0x74425b84e68563 0x7461f9837b08fe) (w 0x6c04282b10675 0x6c1f981d11436 0x1fbc3508015079e 0x1f8c04287e1001e)) (q (w 0x128c02841d1806a 0x2c31b8d091122 0x2fc20d82350632 0x1f9406e84710fde) (w 0xf3c00583fb03a2 0x1f9c3ee80350fc6 0x6e04287e10036 0xe0201ac48d1209)))) (q (q (q (w 0x368a028c817002a 0xb8c21e408582d2 0x2c408d88a10df2 0x109206ec2510012) (w 0x185c256411b8e26 0xbac49e896a83a3 0x164c25583be8563 0x1b5c39242db8766)) (q (w 0xbf61628aa513ae 0xb8218cc2e508a5 0xbf2170c2eb055e 0x94466b896b05c6) (w 0x211401f885485fb 0x1e4401f87928677 0xd465278b2e807f 0xd421a9c61b0019))) (q (q (w 0x1e342f6863d071a 0xd4634f86030922 0x24da1abc69f1431 0x6a089c3570226) (w 0x5ac00d41c98392 0x36412e820282d7 0xd5e4db85988407 0x72a1acc5390015)) (q (w 0xd7e4ac85b717b2 0x1ddc1b3c5530001 0x4fc41b437b8ee2 0x1b6036801a86ff) (w 0xd5a0e2c1c50035 0x2bba1abc4311942 0x6444b5438d864a 0xc9e26783268323))))) (q (q (q (q (w 0xe6e1e483e90cd1 0x31b41d9c3bb039d 0xf062e889b3077f 0x5a41cac02f0729) (w 0x3c3c843c39142 0x6d21e3c7930f3a 0x19ca08ec573023a 0x223c2ca859311e2)) (q (w 0x48a1e4c62d0cee 0x2d21e6c10d01b2 0x1a7c01a40b587e6 0xf3e31d85f0806b) (w 0x2cda1e8c0810b31 0x256c22388bd0576 0x33e41c0850d0ae2 0xc3c3e6877d0626))) (q (q (w 0xde41c1837d0622 0xf5e00d877102ae 0xc221f4c30f1229 0x1a7405d8385022a) (w 0x365c5338a87169e 0x1ddc1f4878102a6 0xc0c3ad83d707aa 0x6c2a881890862)) (q (w 0x20ac1868d0b004a 0xe043b884f518e6 0xdf4189830f19f2 0x1e0205dc3790706) (w 0x1a4434f877b022a 0x342c012801b0176 0x230205dc30f061a 0x27a43bc430d8c06)))) (q (q (q (w 0x6244bc877a870b 0x30bc00d86590c1e 0x1df402d881700a2 0xde41c1837d070a) (w 0x19ac1a28779003a 0x2ea028c01d0622 0xe0c028883107a2 0xc3400e837d06f2)) (q (w 0x146189866b0ef2 0x50a02dc00b0241 0x152c31340bb897a 0x50e25f83268243) (w 0x4d2119c5670465 0x2db400541358fa2 0xc9e6d5800a861b 0x290a1c2c561156d))) (q (q (w 0x16543aa436186c2 0x2fe05f800a87a3 0x2c821eac5631291 0x8404b43d78ac2) (w 0x25e31682e68043 0xb6a00bc0170a31 0x55400242db866e 0xb9e00388d6800b)) (q (w 0x6a14ec29d0035 0x59400d4247848e 0x92e125801a82cb 0x6a121c2430035) (w 0x20400d407b80f6 0x1de03b801a8103 0x6a0c9c1930035 0x65c00d4195832a)))))) (q (q (q (q (q (w 0x6ee0dd801a832f 0x6a0d9c1b30035 0x70400d4297852e 0x71e0e3801a8383) (w 0x66a00dc1c30035 0x67c0bc419b833e 0x5de0cf817682f3 0x11320cfc19f053d)) (q (w 0x95c02741c38ac2 0x1504112819a809f 0xc4c112c6190a8e 0x7cc1c2429f861e) (w 0x11c44f982170ca2 0x2e34447838f14ae 0x85e316849d0286 0x14d219bc93500a1))) (q (q (w 0xf5c28b8ca90bb6 0x128432881f30ae2 0x13ec23889f31b12 0x62410b83370c5a) (w 0x13ec02883130606 0x1c4469a829f0efe 0xdf41c1866b061e 0x7ce09f877706f2)) (q (w 0xc3c0f98b3d0ef5 0x5ac28e41f38622 0x19ac2a482178536 0xf2a14fc0510626) (w 0xcac28e8571029e 0xe0c14f87770c12 0x19ac10b805106fa 0x24543c043038626)))) (q (q (q (w 0x7ce18781f30606 0x165c14f813f0eed 0x1544112877e853f 0xc3c18981f3053e) (w 0x31ac2dd835c83e7 0x7cc41586ad0c26 0x7ce187866b0626 0x1ab428e81ff02ed)) (q (w 0x2041b141ff8bfa 0xa7e187866b044b 0x1df2181c6151769 0xc3c1888001167a) (w 0x154410b87708657 0x1dfc335832b0a9a 0x85e189830f0606 0x1442a685490ee1))) (q (q (w 0xc4c18783030efe 0x15bc3b8432b842e 0x43be81f3053e 0x1dfc3ad82170656) (w 0x85e189830f0606 0xd14112854d0da1 0x85c3bb813f0ee2 0xc4c33583030efe)) (q (w 0x85e187831100a2 0x9ba05bc0b70cc5 0xa7a195c72512ae 0x4fc3b8429f803a) (w 0x16e402843378aa6 0x32744ab839e86bb 0xcac0a7851f0ae2 0xc441ae87710c12))))) (q (q (q (q (w 0xc4c335801d058a 0xcae14f833700a2 0x10aa19bc2210335 0xa04077801d0622) (w 0xfa2195c66b0656 0x13ec1bd877d003a 0xd8e14f832b06bb 0x1dec68581150049)) (q (w 0x19ac1b18781042e 0x9614f801d061e 0x15c461589770ef5 0x11c42a885170efe) (w 0x121c3be87810002 0x943b8829b03e6 0xde41c1837d053e 0x19ac028801d061e))) (q (q (w 0x9619587770626 0xcac3bb854900a1 0x7ca10bc771004a 0x1e04007877d003a) (w 0xcac3bb8771042e 0x85e195835d03e7 0x7cc10b82350f01 0x94195877700a2)) (q (w 0xa745114025853e 0xb144b3877083e7 0x19ac02881f703fe 0xa7c012882b0626) (w 0x1a544c7877a83ff 0xc446c2877708e2 0x1a843c0801d0cd6 0x9441581ff0c52)))) (q (q (q (w 0x5d43be405180a2 0x1dec3bb80510c16 0x1a8434a87811b0a 0xc4433581ff0c52) (w 0x96012882b003a 0xa4c12b82130781 0xdcc2934051851e 0x18720ffc4e30762)) (q (w 0x1420ecc1d912ee 0x18b41728c6d0f86 0x85e04081c680a3 0x2d5214fc0810035) (w 0xa0410e430f87e6 0x91c12181e28623 0x1bb400181608627 0xb0c35986af01ee))) (q (q (w 0x9ac1368759057a 0xa34104828f031e 0x11c464e416184a2 0x9b60408364831f) (w 0x5ec5d984830421 0x29469a417b8ab6 0x1b42052c0e31256 0x186c30342118aa6)) (q (w 0x308420780248657 0x2a9a1aec8a90892 0x2a1c2c885d5128a 0x15121b1c18906e2) (w 0x5da1a5c34b032e 0xc8449f43718b42 0x40c036818a86f3 0x6740e2418b81fe))))))) (q (q (q (q (q (q (w 0x26c012419d8392 0x4cc09b810d021e 0x20414e81028137 0x6244bc81f6826f) (w 0x5442c81371966 0x7145188862838b 0x21840148b9886f7 0x218c1bd885713c2)) (q (w 0x10c465981f7038a 0xf22014c1370c36 0xb941bf8857023a 0x4316885b102a) (w 0x217c218856910c2 0xa5c07d411d8052 0xdd40af80b9038b 0x205405f832705b6))) (q (q (w 0x2042a6862d10b6 0x10c42b488610aa2 0x47403a813f106e 0x1d6291802910be) (w 0xba41608a711991 0x2e6128862d14ae 0x15a443088150631 0x1d4014885f0862)) (q (w 0x57e1728536823b 0x78c15d84671451 0x70c10380970ca2 0x93c12b8709075e) (w 0x38425482a506ea 0x205417288d103d6 0x13e427d885b0f7a 0x18b4193807510b2)))) (q (q (q (w 0x21841bf83fb0abe 0x10c4014885f0ad2 0x308c05c87488387 0x70c15782b10142) (w 0x13ec1bf83fb0abe 0x1d4316885b102a 0x217c218856910c2 0x15cc1ea40b98052)) (q (w 0x18b463681cd10ba 0x31b404b81ce8387 0x25e172862d03d6 0x12ac31681eb039d) (w 0x9404e8d34839b 0x43c0f1808b011e 0xf3409481230222 0x35f42a2408b8f7a))) (q (q (w 0x43409580251aea 0xea40ea408f8566 0x23c099811f05e2 0x1ad409d80270146) (w 0x25dc2b983750dd6 0x3d4159808b08ce 0x81c548805105fe 0x25c15d80e1039a)) (q (w 0x12a425585910386 0x23446368a71093a 0x2e442b811d05ca 0x19c4316807510b2) (w 0x15a4430885b102a 0x1d6014885f0862 0xa6c41b836710ad 0xa34127821d0622))))) (q (q (q (q (w 0x217c11d82970302 0x235442b408b8052 0x5940b882310302 0xb8c04581cb029e) (w 0x81c03a88630f7a 0x38418f802910be 0x60a045c2070f7a 0xbec5388bad0322)) (q (w 0xb8c1288ccd02d2 0x30544de8d34811f 0x216427c859d1422 0x154c2a8814f10ae) (w 0xdfa04bc1ad034e 0xb14047409d8002 0x218442d88150116 0xa442f84310ad2))) (q (q (w 0xcc01888dc8117 0x23e16082528067 0x2e621d83b50871 0xa5c528814f053d) (w 0x217c218856910c2 0x3ea08ec2170052 0x21840e4814f14a2 0xa442f84310ad2)) (q (w 0x15f469a40fb8102 0x15643a2851b075a 0x4ec1ca80a30c1a 0x79409284670dc6) (w 0x351417e86a90636 0xbc16e80f510ae 0x25ac4e4827d018e 0xb141288a510c42)))) (q (q (q (w 0x327c07d82970366 0x216c40a811d02fe 0x15a4430807510c6 0x28e218802910be) (w 0x218c0e58ba10c41 0x217c2b4886100ea 0x1ef412184310052 0x61207dc0a3048e)) (q (w 0x100c1b982ad0172 0x218403a88150d12 0x10c4014885f0ad2 0x47642d86e90e9e) (w 0x33c35883fb0141 0x1ba414586c9023a 0x216c40a815d04fa 0x2184528802f058a))) (q (q (w 0xa442f84310ad2 0x284428181328143 0x215c087824d0376 0x94413582fb0142) (w 0x15a4430822f058a 0xa5c014885f0862 0x91c3de831301f6 0x28603a88630146)) (q (w 0x217c2b4821110c1 0x28e41b84310052 0x28c07dc13f10ad 0x2fca051c8370142) (w 0x192c528815104ca 0xf2c42e8004821f 0x10644d38475021e 0x3242a9855110ae)))))) (q (q (q (q (q (w 0xb14051800107f6 0x2184050808b10b6 0xa442f84310ad2 0x34d411089bc800b) (w 0x174527819b1606 0x18542ce8b2509f2 0x154442b88590536 0x28403a88630aa6)) (q (w 0x1b1a051c02910be 0x272009c0d10026 0x14014885f0146 0x327c57b87ae813b) (w 0x36640c48a67169e 0x2840458075102a 0x14051802910be 0x1ba2087c09d10ae))) (q (q (w 0x3d402482931b2a 0x34436186c90d4a 0xc9450e4049993e 0x29c424e843b05ba) (w 0x4c344840301e6 0x1854024817f030e 0x143c27985428027 0x56457b803102fe)) (q (w 0x216430a859d0026 0x404e8857021e 0x216c40a80050146 0x217c050807510c6) (w 0xc541a240058052 0xb7c2df81590a1e 0x100c148828f0f86 0x175c2e783f90ba6)))) (q (q (q (w 0x15a4430885b102a 0x217c00088370862 0x17b418140138052 0x32e2024c07510c6) (w 0x303c16e829302fe 0x10e419a849d0092 0x1d443180130876 0x292009c0a30142)) (q (w 0x1e52024c83711d6 0x5fc46a823d125a 0x6b2024c1590092 0x1e5411e809d9926) (w 0x1ba46c340a5925a 0x16fa068c237164e 0xa2c15a82bf058e 0x12435286e1014a))) (q (q (w 0x216400980f301ea 0x1d4431885b102a 0x10c42b488610142 0x217c051800101c2) (w 0x62405240138052 0x28c07080a10026 0x62459288588027 0x4c07d404982fe)) (q (w 0x217c0518001106e 0xe5c1c240138052 0xe7c4eb808f02ae 0x4c162826f1596) (w 0x218404580a1000a 0x10c4014885f0ad2 0x10041ce8462800b 0x18ec2c083cf0cca))))) (q (q (q (q (w 0x1ef419c401384fe 0x2162014c8610ad2 0x298460d82dd1ab2 0x22e31d8569098e) (w 0x1f1c15d896710ad 0xa40458d35120e 0x21842b4805f0c76 0x25941438d348053)) (q (w 0x185c02f863b0f7a 0xd2a045c8610ad2 0x5940e4408f8b3a 0x1560c9805503c6) (w 0x25a2050c13f0cc1 0x8c01240a38312 0x11f400cc019003e 0x244c012401f891a))) (q (q (w 0x176c12440239036 0x24340fc802c814b 0x252079c59d005b 0x2562c58173065e) (w 0x6202ac0550381 0x9207ac2b70986 0x43e03680fb80ee 0x82208ec005108d)) (q (w 0x11c40b6413b85ba 0x5942fd4159846a 0x5b662b801882cb 0x5c648382d903a1) (w 0xb742428c410031 0x1a4442481610e16 0x3ec0e44173909a 0x17ec166824300aa)))) (q (q (q (w 0xa5c14d820301c2 0x1a44045405582d6 0x3634107408b90c2 0x60e04c801881f7) (w 0x59614b81650395 0x181c22d86a71271 0x7430d844911c6 0x61e25e86f2830b)) (q (w 0x1c37480fb0125 0x24e10482df0192 0x1a4442487c702e5 0x24c1c886bb0c76) (w 0x9444948159175a 0x3ee000884d0c3e 0x242c393877503a5 0x13d411f8ad90eb2))) (q (q (w 0xfd412588d882b3 0x21240ac8139007e 0xe4434883a1120e 0x20407d82bb058a) (w 0x211c426884b0ce2 0x11c40ff403f8002 0x24a07dc00b061a 0x24a44ad81e7109a)) (q (w 0x187c003830101f6 0x22341c98c968127 0x2fc1ac818f115e 0x5ca05fc00b07f6) (w 0x92c62b8391175a 0x21243c9854904a2 0x187c0498139017e 0xe441d088488127)))))))) (q (q (q (q (q (q (q (w 0x2fe15d82c50016 0x153405f80810125 0x8d42a488648127 0x474049812110ee) (w 0x9b201fc185007e 0x1a641f9808100a6 0xddc00c403f807e 0xfd403f40938ab2)) (q (w 0x28ac08481390f22 0x20400e88390d22 0x119203fc8430c76 0xf0c32686630466) (w 0x3ee494895b005e 0xc6c59882050215 0x1b741288bfd0d62 0x1a3c6938afc8213))) (q (q (w 0x1c0c3b5810904ce 0x3ec15e87591216 0x13d427d880d107a 0x94435d889f175a) (w 0x1fe41b883b00fe 0x3ee09284d919ad 0x98423985731939 0x81405c80fb11d2)) (q (w 0xe5405b864d05be 0x2eb444f802f0786 0x1fc1288a510c42 0x20d441d880d107a) (w 0x141c01f8837030a 0x7405e83a080ff 0x98407d82aa816f 0x1884528802f04a2)))) (q (q (q (w 0x20dc05b8843017b 0x141c41c8835107a 0xfc41d807f0a9a 0x2040e2403f830a) (w 0xce4054403f807e 0x3ee1fa835e80ff 0x42623889a50f55 0x72202ac01d00a9)) (q (w 0x131c00c410b8486 0x89419483568243 0x29040cb83470102 0x5661a38a3e824b) (w 0x6409980950cb9 0x2b6c6078559130e 0x256338896b05ba 0x5241ab8bb30279))) (q (q (w 0x1674150808f0102 0xfc57785f3068e 0xd0c2658018811f 0x1a444a78d371042) (w 0xfc2ce86150722 0xb141de811c827b 0x1a12047c08f027a 0xfcc07981f9049a)) (q (w 0x23c34c859d0c2a 0x62047c01d007e 0x17c34880130d06 0x4f630a8b5e81e7) (w 0x5941218195038d 0x740b2c2970102 0x1b0a047c08f007e 0xbc06783c30662))))) (q (q (q (q (w 0x2f40ae80dd019f 0x91c0bf8240817b 0x93426984cb12d6 0x1a44323894f05ba) (w 0x188206ec59d0c2a 0x210c05eca51017a 0xfc291801d01ba 0x61441a8837107a)) (q (w 0xc4c4c0408f811e 0x1314321884f027a 0x1a6401c859d0c2a 0x59400e803f011e) (w 0x1a1a047c01d007e 0x1bdc16e833514f6 0xd8a06ec6171ab2 0x111422185ef066a))) (q (q (w 0x324033413d8c2e 0x56e0ad87f680cf 0x576160863113e5 0x78c0d4814f0599) (w 0x1eaa0b2c17f0442 0x357410e41739746 0xa6c0978408830b 0x9641ff85d8825f)) (q (w 0x132c088803c8323 0x6561458da88327 0xc720cbca830049 0x95420f8d3f08de) (w 0xc06483ff00ce 0x39e07383908007 0x154c5ad864710d9 0x33dc42b41a7811e)))) (q (q (q (w 0x6ce2a8855310b2 0x63a0ddc2390455 0x21620e0ccd70432 0x293c00c41c3966a) (w 0xb9c38a8002838b 0x14440d481510662 0x25543d98189008e 0x29e443b400399b6)) (q (w 0x2542be8a02838f 0x2c9400c85dd0472 0xc94144852d00ba 0x2b6c43689bd181e) (w 0xc0e3859d0c8e 0xb74047801d0ce2 0x21fa04ac6170862 0x3242df41c994f2))) (q (q (w 0x1c5db89750d76 0x254064c25119b6 0xb740e482df011e 0x69c67b81c6812b) (w 0x4820d3c08f0aa2 0x1a44562805f0026 0x25405480138c2e 0x25616e801d034e)) (q (w 0x33044a983930709 0xb141288235031e 0x63e1988ce48243 0xac0c782c719a9) (w 0x69e4aa81890352 0x72623884791981 0x249c26f806b09c5 0x1c243b281c905ea)))))) (q (q (q (q (q (w 0xb8c16f80070662 0x1ae32484710dde 0x1e642db8c570125 0x6bc030870d039b) (w 0x120432b862b03e2 0x69c03582c71a1e 0x11c437782dd003a 0xb8c04a81210c92)) (q (w 0xc22030c08f05be 0x13d43d181531b2e 0x69e0c48a67169e 0x3340d7800900c9) (w 0x330432b8b0b0a12 0x1ae4238814b0602 0x64406640098d86 0x18bc22a84ff03ae))) (q (q (w 0xec447481d914ea 0x2417a84df09c6 0xb8c16f83310d86 0x1c32484710dde) (w 0x1842ba800992e2 0x25409084710862 0x18604782df05c6 0xa82032c0830f31)) (q (w 0xa440bf80650b3a 0x1c7436580cd0162 0x17440188393063a 0x12040848cc10cae) (w 0x154c03582c71a1e 0x11c409080610aa2 0xb7c047801d012a 0x1544001406185c6)))) (q (q (q (w 0x1bfc36c818e8007 0x2122041c2e305be 0xc04181530b36 0x25540c481a90056) (w 0x39c1c8884d0aa2 0x23c16e86710016 0x24035400380c2 0x416f82e30242)) (q (w 0x72c0bf822c8013 0x1e4c0f885b70352 0x79416384810cae 0xb7400e80010012) (w 0xc090847100c2 0x2604782df05c6 0x5fc4258b251091 0x33405882910172))) (q (q (w 0x325c18e871d0d96 0x17442e780310726 0x42466087050cae 0x154c03582c71a1e) (w 0x48437780090aa2 0x184001864908e2 0xe04782df05c6 0x260eb8b0b0845)) (q (w 0x18608480311981 0x303c2c88a6310b1 0x1ae31585cd0d1a 0x195432984750709) (w 0x6a4015818e8107 0x215c2bb8049012e 0xcc43b2808f05ba 0x16741c6409590b6))))) (q (q (q (q (w 0x2545a7809790b2 0x22c30b84d100d6 0x52e047800305ba 0x23a41fe80b308b1) (w 0x19c40a584b11566 0x1b7417182df000e 0x25c442d86e90e9e 0x185c268806b012a)) (q (w 0xb74001808b108e 0x23c42381b3011e 0x25600180050006 0x215c0f880490351) (w 0x134403587c30ca6 0x23c00088470c2e 0x472024c08b058e 0x2164045c85719ee))) (q (q (w 0x2ce04785510aa6 0xc05980490129 0x343400c400385ba 0x185c25e86870c82) (w 0x1352024c4050d32 0xfcc34c859d005a 0x63c3108390805b 0x21240158c1d06a2)) (q (w 0x299c0d4804b0baa 0x25540c486f70a66 0x30fc2c8859d0a62 0xb74024884d098a) (w 0x3c04780070d32 0x19040e240498006 0x1a1c5ad85dd0bda 0x23c30b84bd02b2)))) (q (q (q (w 0x14c2025c4050d32 0x742a8804b005a 0x12f452c402d811e 0x72a025c6990c2e) (w 0x14c40c481a902a2 0x12c26286bd109e 0x1a64016804903ca 0x23c00e82dd0006)) (q (w 0x82469f87408007 0x4054825112d6 0x35640e34049811e 0x7402486470026) (w 0x5ca009c08f0006 0x25540c480470a6a 0x92025c4710012 0x73427e807300d2))) (q (q (w 0x5f40258b350f32 0x78423886ef0012 0xb143248617003a 0xc04782fb0026) (w 0x164419a8a9a8027 0x25c30b80a30d16 0x1344001808f0026 0x57403385be8027)) (q (w 0x11c4377800712d6 0xe7413b40958c92 0x19204bc49b0256 0xc8c60d85910146) (w 0x1a4431d808f003a 0x52e04781e109a2 0x4a408f8193012d 0x1e64126808701c2))))))) (q (q (q (q (q (q (w 0x17419b4087803a 0x2cd40434097964a 0xb140f086170096 0xbec15d814b0092) (w 0x5f42688003011e 0x12423886ef0012 0xc04780130296 0xa434888608013)) (q (w 0x93c0a781848027 0x1a2c14681a9066a 0xb140e180e10312 0x185c17d82bb0026) (w 0x1344004808f0006 0xa615e80c88013 0x15542e188b90031 0xe8448388490052))) (q (q (w 0xaec426801d0d22 0x4001808f05f6 0x224138872a8053 0xbbc31c404998ae) (w 0x64c024849b0126 0xe4416285b701c2 0x78415d87930052 0x74004884705f6)) (q (w 0x260008003011e 0xa4348801d03a1 0xbec16382c30152 0x2600481e50006) (w 0x22014c25112a5 0x28c2984049830e 0x12e04785910b3a 0x93c0a780e10439)))) (q (q (q (w 0x21e0c4828d0352 0x306c24385ed1605 0x21c29886150072 0x29fc34c8d0d014a) (w 0xbec15d81130722 0x23c024804b0002 0x2426280030012 0x2fc03e80fa8013)) (q (w 0x154400e80650f32 0x2372024c08f0aa6 0x2fc0d184310412 0xc17d855312d6) (w 0x24b2025c08f0012 0x33dc2a9879701c2 0x32a41c24093811e 0x17442eb80a5933a))) (q (q (w 0x5fc0cd828d040e 0xd8205fcb2500ba 0x154c00e87970b6e 0xb1c05f40c9811e) (w 0x5fc1c88c2508e2 0x24c0648b250742 0x78415d80490096 0x2cc2a9800305f6)) (q (w 0x14c2001c08f0012 0x23c34c85510cbe 0x2122024c0030012 0x1240ac804b812e) (w 0x154c001800f005a 0x1c2a001c08f0012 0xf72004cac5029a 0x1d940e482f9124e))))) (q (q (q (q (w 0x2a9438386af0e72 0x434012402d88e2 0x56c0998be7008a 0x243818adb0f3e) (w 0xb7c17b82f30a22 0x19c46ac818905ba 0x8dc118823d000e 0x23c0cf8cdb0006)) (q (w 0x180c14c40098c36 0x7400488770d22 0x3cc2d284008013 0x2a4022c6170742) (w 0x372004c01d0012 0x4ec5db404989a2 0x40248865038e 0x6844384049811e))) (q (q (w 0x24e2b0856310ce 0x1a4443b856f10d9 0x23c00180930092 0x2600e800900fe) (w 0x67c49480c71995 0xe842cd82bb0c36 0xc047823d0f26 0x1a7450a40498002)) (q (w 0x13d42bc8d970eda 0x1244248b4f14ce 0x212c42683910312 0x8c411b80130012) (w 0x23c00380030ce2 0x82c09040098002 0x2b3c66d815d012a 0x194425404988e2)))) (q (q (q (w 0x8c40168895034e 0x1bbc000801d047a 0xc2388acf0c92 0x292032c671011e) (w 0x1fe2e885d704ae 0xbcc04184d100d5 0x8dc30b82dd05be 0x95c559807e80d7)) (q (w 0x28c345828d076e 0x62442d800700d6 0x69a035c2371832 0x211c60c806b112a) (w 0x24032885b10b2 0x23c00186710002 0xe8460280448013 0x19600588771096))) (q (q (w 0x2b3c11e82310059 0x21c4032802d88e2 0x154c0d28b5b0166 0x23c00e80090aa2) (w 0x17740dd40098006 0x2b6c4de8c0f0032 0x13e404b852d0c8e 0xc117808f0ce2)) (q (w 0x196004859d0c2a 0x33342c082f90771 0x1a0c16e849d0032 0x17c32380f30646) (w 0x167430a822f0d22 0x2edc179820880d7 0x21b4054807f92ce 0xc00e806500d6)))))) (q (q (q (q (q (w 0x19604780010012 0x25c1d3807f082d 0x7403280e70722 0x400485230006) (w 0x4e0478013011e 0x18406680b102f9 0xf7417b82f90212 0x1c1c44a86c50e72)) (q (w 0x8c40168aa50e06 0x2b3c32486ef047a 0x23c024c04908e2 0x7b2009c0130006) (w 0x8f43ca806187ea 0x2400088470006 0x21b2009c013011e 0x19600e8cf700d6))) (q (q (w 0x194291804b01cd 0x4c2a980090016 0xb2025c08f0006 0x12c32484710dde) (w 0x23c00180130aa6 0x2400985530116 0x4e0c38009811e 0x2fbc03e85650175)) (q (w 0x1a64007822f11b6 0x8f430d83c707ee 0x240098003011e 0x2624087908007) (w 0x19c45b3813d011d 0x4e001883b0006 0x23c2b780b71071 0x62016c003107a)))) (q (q (q (w 0x96c15c83cf0232 0x14ec200824d1172 0x1af4016855504fe 0x20ec00e863b0d22) (w 0x33c310404b8006 0x2552032ca510052 0x65c3c8823d00c6 0x9e0138133021a)) (q (w 0x2f62031c0d10a79 0x1e44117807d07ea 0xb7412681e105fe 0x10dc03186b1004e) (w 0x327c406883d003a 0xc047889f0312 0x5c039816c804f 0x4ac03480a6802f))) (q (q (w 0x5c0cb8025049a 0x84070803d0326 0x9c09c87910b6e 0x74025884300ca) (w 0x20ec0c48c9f107a 0x4c41a808f106e 0x91400440278006 0xf3c2e582bb059e)) (q (w 0x1a442c0802d04fe 0xc41b808f003a 0x6fc396400987d6 0x137c270806308d6) (w 0xd7a016c189086e 0xb409c879100fa 0xfac004884300ca 0x132c26980190712))))) (q (q (q (q (w 0x62464f8027093a 0x7441d8013106a 0x20dc047880d107a 0x19c45b340098006) (w 0x2d9c4a740138006 0x167430a86710d22 0x1d943158576804f 0x2bac16e8331181e)) (q (w 0x2944162802902ae 0x20f401388430026 0x4e04780090006 0x132c269858d0031) (w 0x191c4a782cb05da 0x167430a801d0d22 0x142c2de8b24804f 0xa40ab81551072))) (q (q (w 0x9c4218a51058a 0xc41e8013106a 0x20d2009c08f0012 0x2d9c0018009166a) (w 0x9e0018671106a 0x81439684a30b4d 0xb8c3748703032a 0x12040f083db057e)) (q (w 0x92014c437047a 0x16dc01080171b66 0x5e070801d0326 0x47a010c1390051) (w 0x2ac18f8589025a 0xfc40448b9506aa 0x5c26584d30032 0x210c01087910b6e)))) (q (q (q (w 0x740098027082e 0x20dc047880d107a 0x2628380090006 0x26f400c83eb0455) (w 0x185404b819b0436 0xd0c02e8b250b3a 0x20ec2a988391856 0xc04780090aa2)) (q (w 0x2604681768007 0x3172009cc1f0005 0x5e140840701de 0x1dea013c0811281) (w 0x2b2014c0d301be 0x62016cc570306 0x315c016803d87ce 0x434087404b8496))) (q (q (w 0xbac151867a80bb 0x17602e813280c7 0x1b3421180330d51 0x1c0b48cc50412) (w 0x19ea019c06704a2 0x2eb2032c2e5094e 0x2594025406784a2 0x12e09c879d00f6)) (q (w 0x2d52032ca0f00c9 0x2d8c032887513fe 0x20a443d875911d2 0x1102032c2c30102) (w 0xec206812708c2 0x8945bf8b1f16ae 0x18641a3812516aa 0x19c43a403b8102))))))))) (q (q (q (q (q (q (q (q (w 0xaec15e803b00ca 0x31cc20a804b18b6 0xee233846908de 0x17c4b28171102d) (w 0x31cc01d88890d22 0x8340e7403b803a 0xda42dd839a8097 0xd9415d8b5707c2)) (q (w 0x31c03888c51252 0x743db8c0907c6 0xec42086d308ce 0xec36989ec80bf) (w 0x205a01dc05f0c26 0x19bc0bd80c11256 0x17e00e8407167e 0x2104032c0e30c0d))) (q (q (w 0xee01d888708e2 0x184c06d89090049 0x101c27b8bf7080e 0xee09b803a80cf) (w 0x2bfc444873b10e9 0x2202fc84100be 0x308446240098756 0x21145b388e3044e)) (q (w 0x17c03382630e76 0x7401d846708e2 0xc840048a1080bf 0x240c61080248013) (w 0x1a6063860680cf 0x16040048bb710d5 0x25940ef8b570032 0x221c01d846700d2)))) (q (q (q (w 0x31cc43b400980be 0x1a6004801500be 0x222a035c73b1115 0x1a4639873b13ee) (w 0x2601d805f0012 0x149201dc28310b1 0xfbc50d405f8d42 0xf64350805f0032)) (q (w 0x25e41ae886280bf 0x1a600a88590312 0x24034829d0315 0x1a4233805e80d3) (w 0x24623885e80bf 0xe8a004c05f08ce 0x17e20687c50bca 0x1a624a84830031))) (q (q (w 0x78a038c0370031 0x7418f4073803a 0x1fe00e840080f7 0x72a041c01d06f9) (w 0x7436f4089803a 0x23600e871e8117 0x932047c01d11c9 0x741394093803a)) (q (w 0x25e00e8244812b 0x2312051c01d0d4d 0x741af40a5803a 0x26e00e809a814f) (w 0x112055c01d02c9 0xe8c00c401d803a 0x2b606b810e808b 0xde4508807906e1))))) (q (q (q (q (w 0x2d5c04a8b548163 0x328430c80371186 0x17cc5ab8148806f 0x2561818cb91766) (w 0x34c05289011691 0x9b2059c6071842 0x2ca05bc3e10682 0x1cec44440b38102)) (q (w 0x181a059c8750166 0xdc05984491a3a 0x2561a38094806f 0x21da041c34f0105) (w 0x1ac43b40b388ae 0x2c436d886e80d7 0x115c0ef863f0032 0x31cc00a806b058a))) (q (q (w 0x2401b89f7026e 0xde2ee842e8013 0xb144d382350381 0x1ae23885050196) (w 0x2104058c2010015 0x2ee004885100ca 0x181a02ec05d01f9 0x14c34f8887195e)) (q (w 0x217c04083f304da 0x2b408140538176 0x115c02940ad81fe 0x217c4e088871112) (w 0x2ec42f85070176 0x2ee09f886c80a7 0x2fe0a380f517dd 0x215a060c13f10dd)))) (q (q (q (w 0x14a064c13f01da 0x23443b40cb826e 0x302046c053002a 0x32c004800d190a) (w 0x19642f28826819b 0x17fc046869b019a 0x1e7a066c0cb00a6 0x2ec0de823d19ce)) (q (w 0x236065808d019a 0x14c00a80b310f1 0x1cec4b380c08167 0x23432482c50166) (w 0x14c2ff8b990196 0x20ec0c489e4811b 0xe42059c053002a 0x28c432d883913c2))) (q (q (w 0x14c065808d0166 0x1a8405f408d8012 0x24046811d00a6 0x115c28388448167) (w 0x20ec0f9868109de 0x54046811d0166 0x3200ac00900a6 0x1400a80090162)) (q (w 0x62004c009001a 0x236c0f4848f1432 0x2400ac6a107e6 0x152c43b400980a6) (w 0x21e4009884a80a7 0x222c0098852811b 0x211c00988628163 0x2ee17282088167)))))) (q (q (q (q (q (w 0x2be16180af18a1 0x256c0b480bb0729 0xb141728c7b0c42 0xee01d88768177) (w 0x216172808512f1 0xd6c0bf849d1531 0xdaa05fc2e512f2 0x2132060cc150b52)) (q (w 0xc19d405b80b6 0x19ec2e680f88197 0xb940088c6d020a 0x33e0018844819b) (w 0x12bc01b81b70089 0x2fa022c48b042a 0x2bc06640bf868e 0x41fd816281a3))) (q (q (w 0x44c42940d78016 0x1c18c40db823a 0x37e09a862281bb 0x39e1a183df06c9) (w 0xc01c80270031 0x204073831910aa 0x36c42580070012 0x2041874039823a)) (q (w 0x1a4c15d814481cf 0x39c01c4035806a 0x23405d803a81cf 0x2ca01dc0e70012) (w 0xec0048859017e 0x1b0400c40398072 0xfcc52580270686 0x9e01c80050102)))) (q (q (q (w 0xe4201dc32b0011 0xc42280dd03fa 0x14004800f004e 0x14a013c0390862) (w 0x9c218800910d2 0x23605e80278072 0x2f6134839504d5 0x196004861b00c9)) (q (w 0x9ac134802f0555 0x1ac422402f84a2 0x1ae00482510006 0x238205fc0070632) (w 0x6c042822f0426 0x824019814f0452 0x15740bf88350552 0xcec17280af1266))) (q (q (w 0x20405f839100b6 0x1940018523004e 0xcaa00dc00904a2 0xd1c0928081163e) (w 0x6e00480650036 0x232013c1df00e1 0x16e00d887710e2 0x11da038c0e30089)) (q (w 0x15841cb84ab0952 0x1c6c0867f111e 0x41a046c2e5058a 0x36242c281410dba) (w 0x1a240178a5705c2 0x33b4003805b055e 0xbe252862d0cf2 0x11ec005806b0239))))) (q (q (q (q (w 0x6c032803f108a 0x35c017405b8012 0x1294457838f01ba 0x16c31686490012) (w 0x474007808c805f 0xbe004805b005e 0x26d433d889706d9 0x15a2035c2e5094a)) (q (w 0x14c004806b1382 0x2400d802f0722 0xa9a017c05b00ca 0x1c32a847508da) (w 0xb941628a970c5a 0x6c01f8855109a 0xbc03288350012 0x2d8c5ed867c80b7))) (q (q (w 0xa54237890b141e 0x58401989290452 0x20d400389170412 0x9440c680af109a) (w 0x215417281691096 0x6c032803f005e 0xbc02d80db0012 0x16c2a6816080b7)) (q (w 0x212c4268835031a 0xbc42a82e504a2 0x2400d8065007e 0x3441148ad2805f) (w 0x21dc1048033031a 0x94421880071086 0xbc1728917015e 0xe24507403f8036)))) (q (q (q (w 0x259415e81df17ea 0x24a202dc007017a 0x16c1048033156a 0x1c0c680d10b26) (w 0x2bc21882510022 0xb9448b816918f6 0x2f540314033805e 0x181c1c080850146)) (q (w 0x8240ef89650452 0x2bc01f80331076 0x44032861b05ca 0x2401784310036) (w 0x34c05289008067 0xa41a48900807f 0x77c4b286070032 0x10c430d80330162))) (q (q (w 0x2401780810026 0x2ec1de88448053 0x4c2188029058a 0xa60048065005e) (w 0x308413680d30149 0x2430d83f30c0e 0x6d2019c861005e 0x23a418b8421072e)) (q (w 0x1ac41ff81910c66 0x8a40b08759144a 0x14ac01985ad1252 0x181c06680c70b26) (w 0x4403280070c36 0x9441d28979015e 0xa417281690072 0xce01784310012))))))) (q (q (q (q (q (q (w 0x2cc01cc491188d 0xa400480330162 0x2ea019c02f0862 0xcc02dc02f0862) (w 0x12fc16e805c80c7 0x2cc31080c70412 0xa40198063108a 0xbc009843100ca)) (q (w 0x24ec05040298012 0xbc00d8009080e 0x77c1bc8bf48067 0x176421883912ca) (w 0x1740c6801102c1 0x242a680810066 0xbc21882e504a2 0x181c01f83808067))) (q (q (w 0x259404081df1842 0x6c30d803310ee 0x16c0148009005e 0x11142f280de8067) (w 0x244c1f984b504da 0x2594058403f8046 0x2401784310a92 0x16c01f80b280b7)) (q (w 0xde405b8019081a 0x66409f8081108a 0x10c400d80290066 0x4e004802f0026) (w 0x2430d819f0205 0x34c01d40098026 0x2403c806f004a 0x13a41f780188013)))) (q (q (q (w 0x6e25c84868027 0x310a014c49d0085 0xc42017c00905a6 0x3bc16984bb0bee) (w 0xdc01740338012 0xbe00480ef092e 0xde00482cf0fa5 0x24d201dc0090509)) (q (w 0x18b41688af3077e 0x13f40418068807f 0x10e004840705ae 0x67202dc009052d) (w 0x15202ec02500ee 0xa444740638012 0x354013402985ca 0x196004829b0c32))) (q (q (w 0x2c32034c551170d 0x19a035c2e50aa2 0x19e00480e109fa 0xcf407b86d50e51) (w 0x164c294825915a2 0x6c456389330526 0x256203bc2e50312 0x3840458b91007a)) (q (w 0x3fa01ec00905a6 0x20e004807981c2 0x1a8c238805714a9 0x15e00484d70152) (w 0x14c24e88f911d5 0x8bc0a780690356 0x1cc0168099059a 0xfb40b78369165e))))) (q (q (q (q (w 0xc42a829b01c2 0x1fc2bd8649027e 0x2403e83f512b2 0x1e4c17283f500ae) (w 0x18c0018855022a 0x19c428813f106a 0x1b4085807e80a7 0x1ec458e805d0966)) (q (w 0x240b5829b0406 0x1762ae84ec80af 0x172034c2e501d6 0xe4417280690aa2) (w 0x17609f843113ce 0x148405c836f0dd1 0x34241e982c719b2 0xc43288657133a))) (q (q (w 0x21e431a86370ae2 0x420d8551062a 0x220c3c780a907f6 0x18c02e80cb108a) (w 0xc21880070536 0xc60048053027e 0x241e285f5025d 0xc94302809a80bb)) (q (w 0x1e72036c0090126 0x15f42e280970a7e 0x1274265839916ae 0x2240ed85a500da) (w 0x2c23880e100ba 0x2224004813f1082 0x14c09f884102ea 0x2405340318062)))) (q (q (q (w 0x24668860080a7 0x1e60fb807880db 0x1e4018407f8012 0x2c1a940318012) (w 0x3ac014883480f3 0x170402a80a90aa2 0x20dc004813f019e 0x288a02ac13f0062)) (q (w 0x216004813f125e 0x35427484af0035 0x20dc14d82c907e6 0xc441d8009027e) (w 0x13942e4401b827e 0x66c111821b0186 0xf943ef834311d6 0x11fc00c80898b3e))) (q (q (w 0xc441b801b091e 0x154031813f1076 0x4fc41b80851082 0xa5c02b401b8062) (w 0x2413840558012 0x21600480ee80af 0x392046c00901b1 0x2413a40938012)) (q (w 0x26e004825c8133 0x9fa050c00904f1 0x2414040a38012 0x2be004829a814f) (w 0x23f2058c00905a5 0x2447d40b98012 0x2f6004892e8177 0x13f203dc00900f5)))))) (q (q (q (q (q (w 0x242ab40bf8012 0x31e00480f08187 0x16c2065c0090b45 0x242da40cd8012) (w 0x34e00485de81a3 0x178a06bc0091745 0x2416a40d98012 0x2a600480a881bb)) (q (w 0x3a206fc0090c21 0x2419640e38012 0x39e00481ee81cb 0x382074c00903ed) (w 0x2416640e18012 0x3be004860a81db 0xc42078c0090d2d 0x2400e40f38012))) (q (q (w 0x21e0048086803b 0x5a055c0090155 0x15405440098012 0x156035885e802f) (w 0x26c04680dd00e5 0x8c01b80dd843e 0x3d634f8aa9016a 0x2c06d8c7300aa)) (q (w 0x5c05480310036 0x2d406e8022802f 0x36c00e88631552 0xc40ee80370016) (w 0x5e00b801b0152 0x3bc42f80550165 0x18c018811d000a 0x7605f8022800b)))) (q (q (q (w 0x164c49981eb009d 0x18b417281b10b2a 0xc288800f08f6 0x27c03d40238312) (w 0xc1400c80570262 0x3142f98a4f0122 0x9404d8117021a 0x38402e8903125a)) (q (w 0xde40d8015015e 0x1400e813f0046 0x1600d801700c6 0xc442c80650239) (w 0x3d40544017800a 0xc6054800b06a2 0x295415f82c70765 0x5a02ac537111e))) (q (q (w 0x434066401d803a 0x1f7c01280df0bd2 0x7a422f84e880af 0x6447f80730822) (w 0x192402b8b0304be 0x2bc06a80e509f2 0x206c012809b07e6 0x7442580310fbe)) (q (w 0x1400b801b001e 0x1401b8016800b 0x5e0678840800b 0x6e428800310a9) (w 0x32a00ec0d10085 0x21400480270bd6 0xc2a013c005014e 0x154c03b883b00c2))))) (q (q (q (q (w 0x104a018c0051072 0x2040808b1f0692 0x74018800500b6 0xcd42a7868a803b) (w 0x16c55d844310ea 0xb940048027151e 0x1400e884110d6 0xc608a86aa803b)) (q (w 0xc405640378176 0x7600e8835006e 0xcd42a98ac710b1 0x50c221805b1576) (w 0x1442b8009004e 0x7441b885f108e 0x7602d80828013 0xa4c0d6804701ad))) (q (q (w 0x2c3c13d81811616 0x343c328804900aa 0xb94008862d08e2 0x29458f402780ee) (w 0x204080808d0126 0x4444184031800a 0x119c47581231722 0x365c06b884b083a)) (q (w 0x1734026817f0312 0x19e444b889b136a 0x1e4c424855305ca 0x211c20a801d022a) (w 0x19c07088510012 0xf201bc0050162 0x1b9418388310932 0x12642428830807b)))) (q (q (q (w 0x2564055808b11d6 0x212c05183f502de 0x21244288553010e 0x10e00280b10146) (w 0x256401684850115 0xf2016c22f07ea 0x38403e802d0086 0xb940548037093a)) (q (w 0x105400e81150f26 0xb60338009108e 0x740168553004d 0x214400488491022) (w 0x260028067108e 0x184c050862501d2 0x2430d800d0012 0x9e02d80ac8013))) (q (q (w 0xbc019858302f1 0x7405480051812 0xe9c2a98068805b 0x210400e84310722) (w 0x14004800b005a 0xb44f38008805b 0x3a406c89e2805b 0x7ec0638178805f)) (q (w 0x278c069802f0bd2 0xbe002808501d2 0x1b2019c02d003a 0xcc4f3843100f2) (w 0x21b2016c009005a 0xce002886b067e 0x2601680750011 0x229405b803515f1)))))))) (q (q (q (q (q (w 0x1ac00280090d3e 0x21aa016c0051092 0x24424802d01e2 0xe1c278402d800a) (w 0x1a7c2d788a5003e 0x240168865000a 0x1443680051092 0x19a404c8a4c803f)) (q (w 0x122406485e50bd2 0x10c401983a719f6 0x21b4051869f003e 0x7e002800909ae) (w 0xa402d86670061 0x2124078886b003e 0x219200fc0050012 0x2124004801f087e))) (q (q (w 0x1544075401f800a 0x23c0448af88053 0x39c04280a701c6 0x9c0148865000a) (w 0x7c004800f1072 0x54004401f800a 0x7e002801f10d6 0x6241e8804f1265)) (q (w 0x223c52a83bb0ac6 0x18b42a987c305ca 0x93c079402d803e 0x6a4499814f010a) (w 0x15417c82bb0302 0x1f0c016803f0a6e 0x9c2a98a550ac6 0xb9438980a90c5a)))) (q (q (q (w 0x9e00f80070012 0x22016c0350031 0x135c06d80a90072 0x11c6b840318012) (w 0x6b40d489330056 0xfc02882f90302 0xb94011815f00aa 0x18b43e180070012)) (q (w 0x742a980110062 0x9c0338835003e 0x1640b380128023 0x3c402f8a8910ea) (w 0x2448a8335097e 0x44006801d003e 0x462b98d9a801b 0x1a7c50c85f90059))) (q (q (w 0x22009c0090152 0x2e404e402380e2 0x12ac15f804b0302 0x24d40af8c6d00aa) (w 0x24007802905ca 0x342a9862d0f86 0x1c011883d003e 0x740098009001e)) (q (w 0x46c004400f801a 0x2a9450740138862 0x21d431680110f86 0x13a423381670112) (w 0x19e4636849d0952 0x2a43168829003e 0x8c42082e50026 0x3c1f9800d003a))))) (q (q (q (q (w 0x2600480150012 0x19c00d400d83ea 0x2b6437f800c801f 0x3627a8aa5047e) (w 0x119c32787bb0185 0x4e2c785c68023 0x124a00ac4a311e5 0x44006401b8012)) (q (w 0x84240813910aa 0x6240a985531106 0x1400e800910de 0x25c0b78012801b) (w 0x164400687a100fa 0x21bc444834d14ce 0x740048005005e 0x21e419987be801b))) (q (q (w 0xe2c00c83e1001a 0x2a4351834d01da 0x1f04053802f0036 0x1c43188450082) (w 0x1e00e8009000a 0x2400b80bd179d 0x1bc01d8024801b 0x460428c2101fa)) (q (w 0x1e0038013801a 0x2400387c10089 0x3442240078026 0x72003c009000e) (w 0x4007400d91a6 0x1c444886f0aa6 0x1400e80090022 0x21d4268813c8003)))) (q (q (q (w 0x740008003012a 0x400188510022 0x25443a400f8022 0x21ac428800f0a9e) (w 0x4400e80010006 0x546ab400f800a 0xc6a004c009003a 0x1c0c3ba8009114e)) (q (w 0x10dc0068b390b66 0x7400581390902 0xfd40294009800e 0xc34003400d80fa) (w 0x3040dc80188027 0x185416e86e9137a 0x4c24f84a305fe 0x10dc00488750b3a))) (q (q (w 0x343ce823d0272 0x2c414886b10f6 0x44003801d0006 0xc42f800f000a) (w 0x428380110002 0xfe 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  intro h14 h27 h28 h32 h44 h58 h59 h64 h75 h76 h78 h79 h100 h108 h116 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4043,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1110 85),(R u57 Z2076 57),(R u121 Z2976 121)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4159,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1339,Z2361,Z3247⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2548,Z3519⟩,⟨(R u27 Z941 27),(R u101 Z1896 101),(R u120 Z2793 120),Z3871⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1166 85),(R (R Z2142 u58 58) u170 170),(R Z3100 u116 116)⟩,⟨(R Z349 u69 69),Z1447,Z2385,(R u120 Z3307 120)⟩,⟨(R (R u78 Z719 78) u80 80),(R u100 Z1750 100),(R Z2593 u116 116),Z3644⟩,⟨Z990,(R u101 Z1936 101),(R u120 Z2839 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4121,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1214,(R Z2217 u108 108),(R u121 Z3143 121)⟩,⟨(R u65 Z449 65),Z1507,Z2416,Z3385⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1796 100),(R Z2641 u116 116),Z3742⟩,⟨(R Z1037 u116 116),(R Z1983 u167 167),(R u120 (R Z2906 u116 116) 120),Z4002⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,(R Z1282 u91 91),(R u101 Z2317 101),Z3202⟩,⟨(R u78 (R u76 Z497 76) 78),(R u32 Z1557 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3469⟩,⟨Z906,(R (R u100 Z1867 100) u116 116),(R u37 (R u21 Z2710 21) 37),Z3794⟩,⟨(R u85 Z1073 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2933 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4048,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),(R u121 Z2096 121),(R u121 Z2980 121)⟩,⟨⟨(R u78 Z288 78),Z4166,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u27 Z1355 27),Z2367,Z3261⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 (R u1 Z1677 1) 37),Z2560,Z3525⟩,⟨(R u27 Z945 27),Z1905,Z2797,Z3900⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4097,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1170 85),(R Z2166 u108 108),(R (R Z3104 u108 108) u116 116)⟩,⟨(R Z401 u80 80),(R u21 Z1461 21),Z2394,Z3319⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1754 100),Z2606,Z3651⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1940 101),Z2849,Z3984⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4125,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u120 Z1224 120),(R (R Z2221 u75 75) u108 108),Z3158⟩,⟨Z469,Z1518,(R u79 Z2421 79),Z3418⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1800 100),(R Z2645 u116 116),Z3752⟩,⟨(R Z1041 u116 116),(R u101 Z1995 101),(R u120 (R Z2910 u116 116) 120),Z4006⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4143,(R u76 Z172 76),(R u76 Z172 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3207⟩,⟨(R u76 Z501 76),(R u27 Z1566 27),(R (R Z2483 u80 80) u108 108),Z3473⟩,⟨Z923,(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101),Z3816⟩,⟨(R u21 Z1078 21),(R u100 Z2048 100),(R u121 Z2937 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4083,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1141 21),(R u121 Z2109 121),(R u121 Z3027 121)⟩,⟨(R Z296 u69 69),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u78 Z2371 78),(R u120 Z3292 120)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2566 u58 58) u178 178),Z3603⟩,⟨Z959,(R u37 Z1910 37),Z2806,Z3907⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4101,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1187 32),Z2170,(R u57 Z3112 57)⟩,⟨(R u1 Z408 1),(R u85 Z1481 85),(R Z2407 u15 15),Z3325⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1758,(R (R Z2615 u59 59) u179 179),Z3666⟩,⟨Z1016,(R u37 Z1960 37),(R u120 Z2887 120),Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 (R u27 Z1239 27) 57),(R u37 Z2281 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z483 u12 12),(R u78 Z1536 78),(R u79 Z2427 79),Z3427⟩,⟨Z894,Z1811,Z2656,Z3756⟩,⟨(R u85 Z1060 85),(R u101 Z1999 101),(R u57 Z2925 57),Z4012⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4148,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1319,Z2341,Z3211⟩,⟨Z505,(R (R Z1601 u91 91) u96 96),(R (R Z2487 u80 80) u108 108),Z3491⟩,⟨Z927,(R u37 Z1880 37),Z2753,Z3823⟩,⟨(R u21 Z1083 21),(R u120 Z2053 120),(R u121 Z2941 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1154 u151 151),Z2135,(R u121 Z3039 121)⟩,⟨(R u79 Z335 79),Z1435,(R u78 Z2375 78),(R u120 Z3298 120)⟩,⟨(R u79 Z660 79),Z1732,(R Z2589 u116 116),Z3637⟩,⟨Z981,(R u37 Z1914 37),(R Z2829 u56 56),Z3911⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1194,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3129⟩,⟨(R u1 Z417 1),Z1496,(R u79 Z2412 79),Z3351⟩,⟨(R u32 Z797 32),Z1784,(R (R Z2620 u59 59) u179 179),Z3694⟩,⟨Z1023,(R u37 Z1971 37),(R u120 Z2895 120),Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2299 u173 173),Z3192⟩,⟨(R u78 Z491 78),(R u78 Z1546 78),Z2439,Z3443⟩,⟨Z899,(R u100 Z1851 100),(R (R Z2670 u36 36) u56 56),Z3769⟩,⟨(R u85 Z1065 85),Z2020,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4016⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4153,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1335,(R Z2353 u14 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z605 76),(R u32 Z1620 32),(R u121 Z2516 121),Z3500⟩,⟨Z932,(R u101 Z1890 101),(R Z2777 u56 56),Z3866⟩,⟨(R u85 Z1106 85),Z2064,(R u121 Z2945 121),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4044,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),(R u57 Z2080 57),(R u121 Z2977 121)⟩,⟨⟨(R u78 Z284 78),Z4160,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1340,(R u78 Z2362 78),Z3258⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),Z1659,Z2551,Z3521⟩,⟨Z942,(R u101 Z1898 101),(R u120 Z2794 120),Z3872⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1167 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3101 u108 108)⟩,⟨Z353,(R u21 Z1449 21),Z2387,(R Z3313 u96 96)⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1751 100),Z2594,Z3645⟩,⟨Z993,(R u101 Z1937 101),(R u120 Z2840 120),Z3981⟩⟩,⟨⟨⟨Z87,Z4122,Z87,Z87⟩,(R u120 Z1215 120),(R (R Z2218 u75 75) u108 108),(R u121 Z3144 121)⟩,⟨(R u65 Z450 65),(R u32 Z1511 32),(R u79 Z2417 79),Z3412⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1797 100),(R Z2642 u116 116),Z3745⟩,⟨(R Z1038 u116 116),(R u101 Z1985 101),(R u120 (R Z2907 u116 116) 120),Z4003⟩⟩,⟨⟨⟨Z153,Z4140,Z153,Z153⟩,Z1288,(R u101 Z2320 101),Z3204⟩,⟨(R u78 (R u76 Z498 76) 78),(R u32 (R u27 Z1558 27) 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3470⟩,⟨Z908,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u37 (R u21 Z2716 21) 37),Z3800⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2044 100),(R u121 Z2934 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4049,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1131 21),(R u121 Z2100 121),(R u121 Z2981 121)⟩,⟨⟨(R u78 Z290 78),Z4167,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u27 Z1358 27),(R u78 Z2368 78),Z3262⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3545⟩,⟨Z946,(R u37 Z1906 37),Z2798,Z3901⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4098,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1171 85),(R Z2167 u108 108),Z3105⟩,⟨(R Z403 u80 80),(R u21 Z1462 21),Z2399,Z3321⟩,⟨(R u79 Z764 79),Z1755,Z2607,Z3661⟩,⟨(R (R Z1013 u28 28) u148 148),Z1957,Z2850,Z3989⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4126,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1227 120),(R Z2222 u75 75),Z3166⟩,⟨Z479,(R Z1525 u14 14),(R u79 Z2424 79),Z3420⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1801 100),Z2646,Z3753⟩,⟨(R u21 Z1049 21),(R u101 Z1996 101),(R u120 (R Z2911 u116 116) 120),Z4007⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4145,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3208⟩,⟨(R u78 Z502 78),(R u27 Z1571 27),(R (R Z2484 u80 80) u108 108),Z3475⟩,⟨Z924,(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101),Z3817⟩,⟨(R u21 Z1080 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z2938 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4084,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1142 21),Z2112,(R u121 Z3028 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2372,Z3293⟩,⟨(R u78 Z651 78),(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u58 58) u178 178),Z3613⟩,⟨Z968,(R u37 Z1911 37),Z2823,Z3908⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1188,Z2183,(R u57 Z3117 57)⟩,⟨(R u1 Z411 1),(R u85 Z1487 85),(R Z2408 u15 15),Z3326⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1763,(R (R Z2616 u59 59) u179 179),Z3668⟩,⟨Z1017,(R u37 Z1961 37),(R u120 Z2888 120),Z3995⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4131,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1242 57),(R u37 Z2284 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 (R u76 Z486 76) 78),(R u78 Z1543 78),(R u79 Z2428 79),Z3428⟩,⟨Z896,Z1817,Z2662,Z3757⟩,⟨(R u85 Z1061 85),(R u101 Z2000 101),(R u57 Z2926 57),Z4013⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4149,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1325,Z2343,Z3227⟩,⟨(R u27 Z528 27),(R u32 Z1608 32),Z2488,Z3493⟩,⟨Z928,(R u37 Z1885 37),Z2770,Z3824⟩,⟨(R u21 Z1085 21),(R u120 (R u100 Z2054 100) 120),(R u121 Z2942 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3052⟩,⟨(R u79 Z343 79),(R u76 Z1436 76),Z2376,(R u120 Z3301 120)⟩,⟨(R u78 Z702 78),(R Z1734 u36 36),(R Z2590 u116 116),Z3639⟩,⟨(R Z983 u91 91),(R u101 Z1932 101),(R Z2830 u56 56),Z3913⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1196 32),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R u1 Z420 1),Z1500,Z2413,Z3352⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1785,Z2632,Z3696⟩,⟨Z1026,(R u37 Z1972 37),(R u120 Z2899 120),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1268 121),(R u101 Z2304 101),Z3196⟩,⟨(R u78 Z492 78),(R Z1548 u96 96),Z2444,Z3445⟩,⟨Z900,(R u100 Z1857 100),(R (R Z2672 u36 36) u56 56),Z3773⟩,⟨(R u85 Z1066 85),Z2026,(R u121 Z2930 121),Z4017⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4156,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1336,Z2356,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2541,Z3501⟩,⟨Z933,(R u101 Z1891 101),(R u120 Z2790 120),Z3867⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),(R u121 Z2973 121),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4045,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1112 85),Z2086,(R u121 Z2978 121)⟩,⟨⟨Z286,Z4161,Z286,Z286⟩,(R u27 Z1352 27),(R u78 Z2365 78),Z3259⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R u37 (R u1 Z1666 1) 37),Z2553,Z3522⟩,⟨Z943,(R u101 Z1901 101),(R u120 Z2795 120),Z3898⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4093,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1168 85),(R Z2164 u108 108),(R (R Z3102 u108 108) u116 116)⟩,⟨(R Z376 u136 136),(R u21 Z1452 21),Z2388,Z3317⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1752 100),Z2600,Z3647⟩,⟨Z1002,(R u101 Z1938 101),(R u120 Z2841 120),Z3982⟩⟩,⟨⟨⟨Z88,Z4123,Z88,Z88⟩,(R u120 Z1218 120),(R (R Z2219 u75 75) u108 108),(R u121 Z3150 121)⟩,⟨(R Z455 u75 75),(R u32 Z1513 32),(R u79 Z2418 79),Z3415⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1798 100),(R Z2643 u116 116),Z3746⟩,⟨(R Z1039 u116 116),(R u101 Z1986 101),(R u120 (R Z2908 u116 116) 120),Z4004⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4141,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1296,Z2325,Z3205⟩,⟨(R u76 Z499 76),(R u32 (R u27 Z1560 27) 32),Z2464,Z3471⟩,⟨Z920,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u37 (R u21 Z2719 21) 37),Z3810⟩,⟨Z1076,(R u120 Z2045 120),(R u121 Z2935 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4081,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R u121 Z2982 121)⟩,⟨(R u78 Z291 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2369,Z3263⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),Z3546⟩,⟨(R u27 Z954 27),(R u37 Z1907 37),Z2799,Z3904⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4099,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,Z2168,(R u57 Z3106 57)⟩,⟨(R Z404 u80 80),(R Z1470 u157 157),(R Z2404 u15 15),Z3322⟩,⟨(R u79 Z765 79),Z1756,Z2610,Z3663⟩,⟨(R (R Z1014 u28 28) u148 148),Z1958,Z2852,Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1229 u96 96),Z2276,Z3168⟩,⟨(R (R Z480 u12 12) u14 14),(R u78 Z1532 78),Z2425,Z3424⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,Z2649,Z3754⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),(R u57 Z2923 57),Z4008⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4146,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3209⟩,⟨(R u78 Z503 78),(R u79 Z1595 79),(R Z2485 u80 80),Z3488⟩,⟨Z925,(R u37 Z1878 37),(R u101 (R u85 Z2745 85) 101),Z3820⟩,⟨(R u21 Z1081 21),(R u100 Z2050 100),(R u121 Z2939 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4085,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1143 21),Z2117,(R u121 Z3036 121)⟩,⟨(R u79 Z331 79),(R (R (R u27 Z1367 27) u59 59) u155 155),(R u78 Z2373 78),(R u120 Z3295 120)⟩,⟨(R u78 Z654 78),Z1712,Z2577,Z3632⟩,⟨Z969,(R u37 Z1912 37),Z2824,Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1190 32),Z2188,(R u57 Z3118 57)⟩,⟨(R u1 Z414 1),(R u85 Z1490 85),Z2409,Z3327⟩,⟨(R (R u79 Z774 79) u80 80),Z1765,(R (R Z2618 u59 59) u179 179),Z3670⟩,⟨Z1020,(R u37 Z1969 37),(R u120 Z2893 120),Z3996⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z488 76),Z1544,Z2429,Z3430⟩,⟨Z897,(R u100 Z1845 100),(R (R Z2668 u36 36) u56 56),Z3765⟩,⟨(R u85 Z1062 85),Z2009,(R u57 Z2927 57),Z4014⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4151,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1326,Z2346,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z532 27),(R u32 Z1609 32),(R u57 Z2490 57),Z3495⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),Z2771,Z3825⟩,⟨(R u85 Z1103 85),(R u120 (R u100 Z2056 100) 120),(R u121 Z2943 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3091⟩,⟨(R u79 Z344 79),(R u76 Z1440 76),Z2382,Z3302⟩,⟨(R u78 Z704 78),(R Z1735 u36 36),(R Z2591 u116 116),Z3641⟩,⟨(R Z988 u91 91),(R u101 Z1933 101),(R u120 Z2837 120),Z3915⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1199 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R Z429 u137 137),(R u32 Z1501 32),Z2414,Z3353⟩,⟨Z830,(R Z1787 u36 36),Z2636,Z3697⟩,⟨Z1027,(R u37 Z1973 37),(R u120 Z2900 120),Z4000⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3197⟩,⟨Z495,Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3447⟩,⟨Z901,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z2673 u36 36) u56 56),Z3774⟩,⟨(R u85 Z1068 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2931 121),Z4020⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4157,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1337,Z2358,(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2545,Z3505⟩,⟨Z934,(R u101 Z1894 101),(R u120 Z2791 120),Z3868⟩,⟨(R u85 Z1108 85),(R u57 Z2070 57),(R u121 Z2974 121),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4047,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1129,(R u121 Z2093 121),(R u121 Z2979 121)⟩,⟨⟨(R u78 Z287 78),Z4165,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u27 Z1353 27),Z2366,Z3260⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 (R u1 Z1672 1) 37),Z2557,Z3524⟩,⟨(R u27 Z944 27),(R u101 (R Z1904 u69 69) 101),Z2796,Z3899⟩⟩,⟨⟨⟨Z35,Z4094,Z35,Z35⟩,(R u85 Z1169 85),(R Z2165 u108 108),(R (R Z3103 u108 108) u116 116)⟩,⟨(R Z400 u80 80),(R u21 Z1456 21),Z2390,Z3318⟩,⟨(R u78 Z722 78),(R u100 Z1753 100),Z2604,Z3649⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1939 101),(R u120 Z2842 120),Z3983⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4124,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1221 120),(R (R Z2220 u75 75) u108 108),Z3155⟩,⟨Z459,(R u32 Z1515 32),Z2420,Z3417⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1799 100),(R Z2644 u116 116),Z3749⟩,⟨(R Z1040 u116 116),(R u101 Z1987 101),(R u120 Z2909 120),Z4005⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4142,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1305,Z2329,Z3206⟩,⟨(R u76 Z500 76),(R u32 Z1562 32),(R Z2482 u108 108),Z3472⟩,⟨Z922,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u37 (R u21 Z2720 21) 37),Z3813⟩,⟨(R u21 Z1077 21),(R u120 Z2047 120),(R u121 Z2936 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4082,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R u121 Z3026 121)⟩,⟨(R u78 Z293 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u78 Z2370 78),Z3291⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),Z3602⟩,⟨(R u27 Z956 27),(R u37 Z1908 37),Z2804,Z3905⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4100,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,(R Z2169 u108 108),(R u57 Z3111 57)⟩,⟨(R Z405 u80 80),(R u85 Z1475 85),(R Z2406 u15 15),Z3323⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1757,Z2613,Z3665⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1959 37),Z2858,Z3991⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,(R u37 Z2278 37),Z3178⟩,⟨(R (R Z481 u12 12) u14 14),Z1533,(R u79 Z2426 79),Z3425⟩,⟨Z883,Z1809,Z2651,Z3755⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R u57 Z2924 57),Z4011⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4147,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,Z3210⟩,⟨(R u78 Z504 78),(R u79 Z1599 79),(R (R Z2486 u80 80) u108 108),Z3489⟩,⟨Z926,(R u37 Z1879 37),(R u101 (R u85 Z2746 85) 101),Z3821⟩,⟨(R u21 Z1082 21),(R u120 Z2051 120),(R u121 Z2940 121),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4086,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1144 21),Z2124,(R u121 Z3037 121)⟩,⟨(R u79 Z334 79),(R u76 Z1434 76),(R u78 Z2374 78),Z3296⟩,⟨(R u79 Z657 79),Z1729,(R Z2588 u116 116),Z3635⟩,⟨Z972,(R u37 Z1913 37),(R Z2827 u56 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1193 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R u1 Z415 1),(R u85 Z1493 85),Z2411,Z3328⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1782,(R (R Z2619 u59 59) u179 179),Z3689⟩,⟨Z1021,(R u37 Z1970 37),(R u120 Z2894 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4133,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2290 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z489 76),(R u78 Z1545 78),Z2435,Z3441⟩,⟨Z898,(R u100 Z1848 100),(R Z2669 u56 56),Z3767⟩,⟨(R u85 Z1064 85),Z2011,(R u57 Z2928 57),Z4015⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4152,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1331,(R Z2351 u14 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1614 32),Z2511,Z3496⟩,⟨Z930,(R u101 Z1889 101),(R Z2776 u56 56),Z3854⟩,⟨(R u85 Z1104 85),(R u120 Z2057 120),(R u121 Z2944 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1159 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3099 u108 108) u116 116)⟩,⟨(R u79 Z346 79),(R (R Z1442 u91 91) u96 96),Z2383,(R u120 Z3304 120)⟩,⟨(R (R u78 Z718 78) u80 80),(R u100 Z1749 100),Z2592,Z3642⟩,⟨Z989,(R u101 Z1934 101),(R u120 Z2838 120),Z3916⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1205 u56 56),Z2207,(R u121 Z3138 121)⟩,⟨(R u65 Z437 65),(R u32 Z1504 32),(R u79 Z2415 79),Z3359⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1788 u36 36),Z2639,Z3703⟩,⟨Z1029,(R u37 Z1974 37),(R u120 Z2905 120),Z4001⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4138,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u121 Z1280 121),(R u101 Z2316 101),Z3198⟩,⟨(R u78 (R u76 Z496 76) 78),(R u32 (R u27 Z1554 27) 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3449⟩,⟨Z903,(R (R u100 Z1866 100) u108 108),Z2700,Z3793⟩,⟨(R u85 Z1069 85),(R u100 Z2042 100),(R u121 Z2932 121),Z4021⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4158,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1338,(R u78 Z2359 78),Z3240⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2547,Z3517⟩,⟨Z936,(R u101 Z1895 101),(R u120 Z2792 120),Z3870⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),(R u121 Z2975 121),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
