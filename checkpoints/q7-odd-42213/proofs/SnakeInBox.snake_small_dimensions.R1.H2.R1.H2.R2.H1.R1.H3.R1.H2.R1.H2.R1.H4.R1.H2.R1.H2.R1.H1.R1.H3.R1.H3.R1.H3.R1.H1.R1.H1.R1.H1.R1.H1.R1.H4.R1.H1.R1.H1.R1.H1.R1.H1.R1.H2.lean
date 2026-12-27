import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565330604086) (lf 57349) (lf 57349)) (lf 6715398561535624495238) (lf 16174948559) (lf 141304224653501)) (node (node (lf 10268778629) (lf 138554572243056) (lf 10268778629) (lf 10268778629)) (lf 106114751766697) (lf 123709890928845) (lf 3391773)) (node (lf 117108257235091) (lf 1135012671898730676) (lf 61029808136231) (lf 3408225)) (node (lf 14966595735) (lf 13893165191) (lf 132507192107217) (lf 10201423896))) (node (node (node (lf 1409359877) (lf 131954281152576) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 5704933395) (lf 17249050873)) (node (lf 11745239183) (lf 12550840499) (lf 123710025162959) (lf 3391797)) (node (lf 47832447000599) (lf 12819325111) (lf 1958123) (lf 3285391)) (node (lf 35736342700049) (lf 647245) (lf 811091) (lf 876572))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 121510330671253) (lf 141303956250849)) (node (lf 7674638256168252850316) (lf 1098977826827436180) (lf 193520556818464) (lf 3522881)) (node (lf 118209782145171) (lf 1153027620231151792) (lf 139104396091565) (lf 3416479)) (node (lf 1351843) (lf 7315496973) (lf 16712114405) (lf 2031651))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 122060220809366) (lf 3547567)) (node (lf 46730922074131) (lf 8254873627) (lf 59930162520133) (lf 3375445)) (node (lf 84122707067016) (lf 11953940561512599404548) (lf 16040911055) (lf 16644177936)) (node (lf 125906229436549) (lf 14027448519) (lf 2056315) (lf 2031784)))) (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 15101206733) (lf 9445872513899808129212)) (node (lf 11342585993) (lf 132504104607917) (lf 1008927827197329612) (lf 3178789)) (node (lf 117110136316053) (lf 1564735) (lf 13208364209916567142438) (lf 3514795)) (node (lf 999887088542466190) (lf 127008023109831) (lf 141303419347153) (lf 138548666662936))) (node (node (node (lf 4630618117) (lf 14228676692) (lf 4630618117) (lf 4630618117)) (lf 3288702989) (lf 14698586323) (lf 17249018097)) (node (lf 927837190414786694) (lf 12550824083) (lf 15101321423) (lf 3359031)) (node (lf 10256777027746147745798) (lf 1564847) (lf 68727060930661) (lf 3457393)) (node (lf 10805780625) (lf 1679555) (lf 2056437) (lf 16912449564))) (node (node (node (lf 2617319431) (lf 15772319828) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 1098995421161226388) (lf 3162371)) (node (lf 10134659219) (lf 1396149973036711974) (lf 141302345474257) (lf 3342661)) (node (lf 118209782145159) (lf 1153027620096835744) (lf 8855504637150434525356) (lf 3539325)) (node (lf 1351717) (lf 14832738501) (lf 16980549845) (lf 12080971828))) (node (node (node (lf 13745036271623) (lf 126459138850916) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 1794139) (lf 3293453)) (node (lf 15944596496389) (lf 12819325083) (lf 13134568226422340206660) (lf 3490133)) (node (lf 1270064576834265106) (lf 15369674949) (lf 62129856946257) (lf 10939990040)) (node (lf 56628540203047) (lf 16040714439) (lf 2072827) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (lf 96768366002312) (lf 132505178579089) (lf 17248936159)) (node (lf 15944059559941) (lf 8855301943827497320592) (lf 1826911) (lf 3195179)) (node (lf 954862087250813074) (lf 106115691405495) (lf 130857387704486) (lf 3424613)) (node (lf 999903581216882830) (lf 14027382981) (lf 1153054011731837104) (lf 12214255644))) (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 7315234829) (lf 14698569875) (lf 17248952513)) (node (lf 44532435656713) (lf 169328347856916) (lf 1827035) (lf 3522871)) (node (lf 10268893319) (lf 175926223028272) (lf 68727060930605) (lf 3424627)) (node (lf 15100813457) (lf 1925327) (lf 2056419) (lf 12886237248))) (node (node (node (lf 4765048839) (lf 123159664394326) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 52232641372183) (lf 3252619)) (node (lf 10403111059) (lf 100617327796375) (lf 1153045214564941984) (lf 3162443)) (node (lf 1261021641035644936) (lf 1614019) (lf 62129856897103) (lf 10939924496)) (node (lf 10773348923200854310916) (lf 15906480269) (lf 16443416757) (lf 1597608))) (node (node (node (lf 9731907719) (lf 16644882534) (lf 9731907719) (lf 9731907719)) (lf 62126769446957) (lf 14967087323) (lf 3277079)) (node (lf 46730922074117) (lf 106115557187765) (lf 1099008066820260036) (lf 3424599)) (node (lf 10477894764999764770828) (lf 125908377182341) (lf 62129722695729) (lf 105563317338136)) (node (lf 100617059377319) (lf 1712209) (lf 2056379) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (lf 1417379) (lf 8855446076609906966672) (lf 140754267521214)) (node (lf 95117487743109) (lf 3557187603) (lf 1576312102422495310) (lf 3326251)) (node (lf 30238247673875) (lf 12953575607) (lf 893035) (lf 3408231)) (node (lf 53328528777241) (lf 114362498449544) (lf 1153054011597390000) (lf 14362001436))) (node (node (node (lf 11074117765) (lf 2031811) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 186922681647124) (lf 141304224751809)) (node (lf 114910844690577) (lf 103915996881045) (lf 1827023) (lf 3375425)) (node (lf 118207768879239) (lf 175926222913568) (lf 139104396091621) (lf 3219847)) (node (lf 123708011454609) (lf 5436448837) (lf 1859763) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 131955757547606) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 1540282755446259734) (lf 3350935)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 6913040483) (lf 3293515)) (node (lf 88520954912905) (lf 1613893) (lf 132507192058031) (lf 105562780467216)) (node (lf 99517145063557) (lf 6375989319) (lf 17181909236) (lf 15302197348))) (node (node (node (lf 84122371432581) (lf 2031851) (lf 84122371432581) (lf 84122371432581)) (lf 97318524493969) (lf 9224371956933029675162) (lf 3490073)) (node (lf 46732801187861) (lf 139101174472885) (lf 9003074083391570215076) (lf 3211615)) (node (lf 1279039888305586188) (lf 56630687883271) (lf 13577312605488510795824) (lf 117657945423896)) (node (lf 127005875314855) (lf 53331750395921) (lf 208915598884972) (lf 15772057652))))) (node (node (node (node (node (lf 155653) (lf 116560447045686) (lf 155653) (lf 155653)) (lf 8486322024707295297670) (lf 14027448465) (lf 9445872513900345131228)) (node (node (lf 11342520453) (lf 16913465468) (lf 11342520453) (lf 11342520453)) (lf 97318390276241) (lf 139103322218709) (lf 3440925)) (node (lf 117110136283283) (lf 1135012671898730668) (lf 13208364209916567371846) (lf 3440993)) (node (lf 10403111055) (lf 15503909063) (lf 141303419363537) (lf 15771828248))) (node (node (node (lf 2483101701) (lf 16644571200) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 6107619411) (lf 17249050865)) (node (lf 13892722831) (lf 12148170899) (lf 15101321431) (lf 3424565)) (node (lf 47832446984211) (lf 1564859) (lf 1925347) (lf 3342703)) (node (lf 53328528744465) (lf 745549) (lf 811059) (lf 1925148))) (node (node (node (lf 7231862348606289805445) (lf 125358553464916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 1098999269653364932) (lf 141303956119745)) (node (lf 7674638256168252850312) (lf 9002857884217955877012) (lf 1585320401457250336) (lf 3547567)) (node (lf 12282159239) (lf 1153027620231151776) (lf 132507057627309) (lf 3441021)) (node (lf 1368227) (lf 14027432133) (lf 16712114389) (lf 2031779))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 118211594469526) (lf 3383707)) (node (lf 29139004465171) (lf 12819341499) (lf 55531981545509) (lf 3391829)) (node (lf 87971199107208) (lf 14295867589) (lf 16040911023) (lf 138548129792016)) (node (lf 6641602578041397330052) (lf 14966989007) (lf 8389615707) (lf 16912810108)))) (node (node (node (node (lf 1204357) (lf 12214689846) (lf 1204357) (lf 1204357)) (lf 96768366002340) (lf 16174948557) (lf 9335178535360133824700)) (node (lf 11342651529) (lf 106114751733905) (lf 1135030266232520916) (lf 3227941)) (node (lf 117110136283269) (lf 35738356244535) (lf 127008828350631) (lf 3539297)) (node (lf 999903581619568790) (lf 118211393151111) (lf 141303419347121) (lf 286748))) (node (node (node (lf 2483200005) (lf 14362001475) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 14295916691) (lf 17249018081)) (node (lf 1187857) (lf 1482805) (lf 1843423) (lf 3408183)) (node (lf 10268893331) (lf 1581121) (lf 62129722662989) (lf 3482023)) (node (lf 12953329817) (lf 1794253) (lf 2007267) (lf 1376419))) (node (node (node (lf 4764803079) (lf 131955623329876) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 9003002017000365523092) (lf 3187075)) (node (lf 10403094675) (lf 1396149973036711958) (lf 141302345474209) (lf 3227975)) (node (lf 1253401) (lf 565315) (lf 9298240007368015970476) (lf 3383707)) (node (lf 55528894341157) (lf 15906480325) (lf 16980549813) (lf 12215189558))) (node (node (node (lf 1188959098322862084) (lf 16644866148) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 35737416622097) (lf 6376087635) (lf 3326221)) (node (lf 29139004497941) (lf 16845889723) (lf 13134568226422340206628) (lf 3539285)) (node (lf 14698111123) (lf 14295801989) (lf 62129856946225) (lf 11275534360)) (node (lf 56628540137479) (lf 13893165199) (lf 16980599003) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (lf 96768365985928) (lf 16175079633) (lf 17248936127)) (node (lf 24740957921293) (lf 1466419) (lf 53332690034775) (lf 3244331)) (node (lf 954862087049461892) (lf 12953575611) (lf 127008761233574) (lf 3457381)) (node (lf 1318945) (lf 14027382921) (lf 1085498367919390896) (lf 12885426204))) (node (node (node (lf 11074084997) (lf 16107044931) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 1744981) (lf 17248821441)) (node (lf 44533509398537) (lf 1387137825643986964) (lf 14967038159) (lf 3277119)) (node (lf 12282175639) (lf 175926223028256) (lf 68726792429645) (lf 3252619)) (node (lf 15101075617) (lf 1794243) (lf 2056403) (lf 1597603))) (node (node (node (lf 9597689991) (lf 125358687682646) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 1540282755446358086) (lf 3260675)) (node (lf 12013723795) (lf 105015642742935) (lf 1153045214564843680) (lf 3195211)) (node (lf 1261025489527685128) (lf 1630403) (lf 62129856897071) (lf 11275468816)) (node (lf 99517413531813) (lf 1695823) (lf 9298276040562678857908) (lf 14228455508))) (node (node (node (lf 92919001325703) (lf 138553901154406) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446929) (lf 16846135515) (lf 3375385)) (node (lf 46732801155093) (lf 139101174472891) (lf 1099008066820260004) (lf 3473751)) (node (lf 1279039888305635348) (lf 8412670172895966150788) (lf 62129722499121) (lf 10201096216)) (node (lf 96218610196615) (lf 62128917192783) (lf 16846119099) (lf 125356405981236)))) (node (node (node (node (lf 873787397950718084) (lf 125357211287616) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 1728595) (lf 140754267390142)) (node (lf 112709673787525) (lf 3959873587) (lf 123710025195735) (lf 3178801)) (node (lf 47830433718291) (lf 12953575599) (lf 909419) (lf 3457383)) (node (lf 35736342732817) (lf 13289160840) (lf 1007715) (lf 15033171996))) (node (node (node (lf 13221601413) (lf 16912449603) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 1531270608053633044) (lf 141304224686305)) (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 1843297) (lf 3408193)) (node (lf 118209782161559) (lf 141300197728433) (lf 132507057823949) (lf 3309947)) (node (lf 303139) (lf 7315529805) (lf 1728691) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 16644751446) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 12617996332616565440534) (lf 3416479)) (node (lf 1220629) (lf 104465886920854) (lf 15504023779) (lf 3342667)) (node (lf 720660063086346376) (lf 55531042086981) (lf 16175194319) (lf 13087408144)) (node (lf 125906229469349) (lf 7449731143) (lf 2040052) (lf 15436415078))) (node (node (node (lf 92918464454789) (lf 16912449643) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849705) (lf 123709890978005) (lf 3522841)) (node (lf 46732801122309) (lf 139101174472877) (lf 1099008066820014244) (lf 3293535)) (node (lf 10805797015) (lf 12027736546106338197510) (lf 13577312605488242360368) (lf 123155503644696)) (node (lf 127004935774343) (lf 62128917192721) (lf 25502392442) (lf 131953475846196))))) (node (node (node (node (node (lf 155655) (lf 117659958689846) (lf 155655) (lf 155655)) (lf 92919941079177) (lf 132506252353743) (lf 9445872513900345131196)) (node (lf 92919001391241) (lf 132503030833321) (lf 139103322218701) (lf 3490077)) (node (lf 99516071190661) (lf 1135011022429913260) (lf 13208364209916567371814) (lf 3473761)) (node (lf 12819030159) (lf 14430036103) (lf 141303419363505) (lf 131951596797976))) (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 5839151123) (lf 17249050849)) (node (lf 11745222791) (lf 12550856883) (lf 15101321431) (lf 3506485)) (node (lf 47832446984199) (lf 12819292335) (lf 2056427) (lf 3375473)) (node (lf 53330676293657) (lf 12175328519692063703106) (lf 679987) (lf 16107044892))) (node (node (node (lf 1105927) (lf 126458065109076) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 990909030104334484) (lf 141303419248833)) (node (lf 7674638256168252833928) (lf 1098981675319459988) (lf 1585320401457250336) (lf 3178821)) (node (lf 14429642887) (lf 9445602264933595480224) (lf 139104127590605) (lf 3473789)) (node (lf 1466531) (lf 14832771277) (lf 16712114357) (lf 16912449571))) (node (node (node (lf 7305658333200028598407) (lf 16644833376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 122060220711062) (lf 3178761)) (node (lf 46731190509587) (lf 12685107355) (lf 57731139018789) (lf 3424597)) (node (lf 87971199090824) (lf 15369609413) (lf 8855513644349823500462) (lf 10200776728)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 8389615675) (lf 100067638165556)))) (node (node (node (node (lf 1335429) (lf 131953610063926) (lf 1335429) (lf 1335429)) (lf 792726454291169416) (lf 14027432081) (lf 9445872510601273245884)) (node (lf 6198790635083801870468) (lf 132504104607913) (lf 1135030266232520908) (lf 3309863)) (node (lf 810731505810817156) (lf 35738356211759) (lf 131407143297191) (lf 3375461)) (node (lf 999903581619568782) (lf 127008023044231) (lf 132507057660081) (lf 1376284))) (node (node (node (lf 4630683653) (lf 15301640259) (lf 4630683653) (lf 4630683653)) (lf 3020201997) (lf 14698602707) (lf 17249018049)) (node (lf 26939175837705) (lf 1387137825643986964) (lf 14967070935) (lf 3424567)) (node (lf 100615582834835) (lf 35738356162593) (lf 62129722662957) (lf 3539313)) (node (lf 15100813465) (lf 1695939) (lf 2007251) (lf 12080021539))) (node (node (node (lf 2617434119) (lf 16644735060) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 1098999269653250196) (lf 3195139)) (node (lf 12013707411) (lf 1396146124410372118) (lf 1153045214564942032) (lf 3293511)) (node (lf 10330320810210796666888) (lf 581699) (lf 9298226494919463764140) (lf 83572547584016)) (node (lf 55528894275589) (lf 15906611405) (lf 16443547861) (lf 12886278208))) (node (node (node (lf 1188963496369373188) (lf 138553766936676) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 62126769446959) (lf 6376087579) (lf 3522833)) (node (lf 46731190542357) (lf 16845856923) (lf 13134550210374361710628) (lf 3359063)) (node (lf 14698373275) (lf 15369543813) (lf 62129856716849) (lf 98966247473176)) (node (lf 10846928735012479320070) (lf 16040845519) (lf 16980598971) (lf 116560312827956)))) (node (node (node (node (lf 1597575) (lf 116561118134336) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 15101206673) (lf 17248805055)) (node (lf 42333143965709) (lf 3691421747) (lf 53332690001999) (lf 3260715)) (node (lf 954862087250813060) (lf 106115691372719) (lf 130857387475110) (lf 3539301)) (node (lf 18143888220177) (lf 13960265924) (lf 9445818464107209818288) (lf 548892))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 46734814781461) (lf 141304224751857)) (node (lf 82209907429036952849072136) (lf 1387137825643986964) (lf 14967038159) (lf 3326271)) (node (lf 14429659287) (lf 1441187619047604256) (lf 68726792429613) (lf 3449251)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 2056371) (lf 14227767331))) (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 1540282755446358038) (lf 3293443)) (node (lf 14161207443) (lf 104465887019174) (lf 1153045214430625952) (lf 3244363)) (node (lf 1261025489527668744) (lf 1728707) (lf 13503516619794991923246) (lf 98965710602256)) (node (lf 95119098552453) (lf 5436465223) (lf 17181909236) (lf 14362673238))) (node (node (node (lf 10268778631) (lf 16108052592) (lf 10268778631) (lf 10268778631)) (lf 11216124826914795126800) (lf 14832853147) (lf 3408153)) (node (lf 29139004465157) (lf 139100906021045) (lf 1062975421309026468) (lf 3490135)) (node (lf 1279039888305635340) (lf 1630279) (lf 62129454063665) (lf 13087473688)) (node (lf 127005338443943) (lf 53331750412305) (lf 2072701) (lf 126455917625396)))) (node (node (node (node (lf 1089541) (lf 126456722931776) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 5839167571) (lf 140753462083774)) (node (lf 112161729912964) (lf 3691405331) (lf 15101321435) (lf 3211569)) (node (lf 30238247673863) (lf 1581247) (lf 1007723) (lf 3539303)) (node (lf 53328528777233) (lf 13960265864) (lf 1007699) (lf 15301640220))) (node (node (node (lf 11074183301) (lf 16913031292) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 1531270608053633044) (lf 141304224686273)) (node (lf 7674566190327676371080) (lf 1098981675319574692) (lf 193520556818512) (lf 3440961)) (node (lf 12282159251) (lf 141300197728417) (lf 132507057823917) (lf 3375485)) (node (lf 319523) (lf 5436448781) (lf 1126034062429536434) (lf 1925283))) (node (node (node (lf 13355835527) (lf 138552827412566) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 122609976533143) (lf 3449251)) (node (lf 15944596496403) (lf 855784546461073558) (lf 8634112179769926238370) (lf 3178833)) (node (lf 720660063086346376) (lf 55531042021381) (lf 16175194287) (lf 116557896908816)) (node (lf 125905424130181) (lf 5302181903) (lf 2097401) (lf 1376363))) (node (node (node (lf 9731907717) (lf 16913358972) (lf 9731907717) (lf 9731907717)) (lf 106114751783057) (lf 139103322218715) (lf 3277083)) (node (lf 83417800140907063963435012) (lf 139100905971885) (lf 1892455) (lf 3318163)) (node (lf 10805764239) (lf 14430101703) (lf 13577312604388730732592) (lf 125354526933016)) (node (lf 127005875364007) (lf 12396716465226540220432) (lf 25502392428) (lf 16644472884))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157516910646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121808009) (lf 132505178595473) (lf 9445872513900345000124)) (node (lf 10268844169) (lf 106114751766673) (lf 139103053717709) (lf 3522845)) (node (lf 117108257235077) (lf 1135012671898681516) (lf 13208337187768711561254) (lf 3490145)) (node (lf 855771900466610318) (lf 15503777927) (lf 132507191877809) (lf 16644243480))) (node (node (node (lf 2483134469) (lf 14227767363) (lf 2483134469) (lf 2483134469)) (lf 3288703013) (lf 14430150867) (lf 17249050817)) (node (lf 13892706439) (lf 12282388627) (lf 15101321423) (lf 3522869)) (node (lf 10256632912558071889926) (lf 1564855) (lf 1941613) (lf 3408241)) (node (lf 53330676293649) (lf 1695949) (lf 1666398938913718322) (lf 2031644))) (node (node (node (lf 1543577607) (lf 14227955796) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 1098999269653364884) (lf 9482761497348356702400)) (node (lf 1812127763) (lf 1499191) (lf 193520556703776) (lf 3227973)) (node (lf 14429905047) (lf 1153027620231053472) (lf 139104127590573) (lf 3506557)) (node (lf 1859747) (lf 15906513101) (lf 16980549861) (lf 16912769148))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 999917328870719638) (lf 3211529)) (node (lf 46732801122323) (lf 16845873339) (lf 59930162274341) (lf 3473749)) (node (lf 1269787) (lf 13758931077) (lf 1974385) (lf 10200834072)) (node (lf 1368103) (lf 14966972615) (lf 13946297033705294348346) (lf 105565196386356)))) (node (node (node (node (lf 1597573) (lf 16644489270) (lf 1597573) (lf 1597573)) (lf 92919873962120) (lf 132506252353741) (lf 17249034431)) (node (lf 1155085) (lf 132503030800529) (lf 1135030266232471756) (lf 3162411)) (node (lf 954846693886673028) (lf 1432179320012849198) (lf 130857387704518) (lf 3391845)) (node (lf 999903581619536014) (lf 8486466157489704943750) (lf 1153054011731837136) (lf 12080021532))) (node (node (node (lf 9463472261) (lf 15435874371) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 14430134419) (lf 17248952545)) (node (lf 44531361882121) (lf 169328347856932) (lf 14967070935) (lf 3506487)) (node (lf 118207768879251) (lf 1441187619047604256) (lf 68727060930637) (lf 3359091)) (node (lf 12953329809) (lf 1794255) (lf 2007219) (lf 12080930868))) (node (node (node (lf 4764917767) (lf 138552693194836) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 1761367) (lf 3227907)) (node (lf 14161191059) (lf 1396149973036613654) (lf 1013431976714698912) (lf 3342663)) (node (lf 1261025489527685140) (lf 680003) (lf 1957999) (lf 9663905808)) (node (lf 10773132750418740527108) (lf 14832738445) (lf 16443547829) (lf 1376323))) (node (node (node (lf 84122371432583) (lf 131956831289446) (lf 84122371432583) (lf 84122371432583)) (lf 35737416605713) (lf 8255135771) (lf 3178773)) (node (lf 29138736029701) (lf 9224227824150620029082) (lf 13134568224772871192612) (lf 3408215)) (node (lf 119859250946194) (lf 125908377247941) (lf 62129722695761) (lf 100065759117336)) (node (lf 10847144907794593103878) (lf 16040714383) (lf 2056411) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 16174948497) (lf 140754267521246)) (node (lf 9887797121270329483268) (lf 3959857203) (lf 1576312652513886286) (lf 3309867)) (node (lf 1237015) (lf 12953575607) (lf 62129454243941) (lf 3359079)) (node (lf 35736342732825) (lf 114362498449544) (lf 1153054011731607728) (lf 14227767324))) (node (node (node (lf 10000375941) (lf 2031683) (lf 10000375941) (lf 10000375941)) (lf 11879686285) (lf 186922681647172) (lf 141304224751841)) (node (lf 97317584773257) (lf 169328347742228) (lf 1827031) (lf 3350935)) (node (lf 100615582834823) (lf 1441187619047604256) (lf 110016382146554406048989228) (lf 3187075)) (node (lf 123708011454617) (lf 1679437) (lf 1859795) (lf 14228414548))) (node (node (node (lf 11208302727) (lf 14362173526) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 1540278906820018198) (lf 3326211)) (node (lf 14161240211) (lf 104465887019158) (lf 1859683) (lf 3260747)) (node (lf 84122774184073) (lf 1859779) (lf 16175194343) (lf 100065222246416)) (node (lf 125905692598437) (lf 6376005711) (lf 17181909236) (lf 15033761888))) (node (node (node (lf 11342520455) (lf 2031723) (lf 11342520455) (lf 11342520455)) (lf 106114751783081) (lf 14698569883) (lf 3424537)) (node (lf 46731190509573) (lf 106115557138605) (lf 1099004218327990436) (lf 3539287)) (node (lf 1279038238836817932) (lf 56630687948871) (lf 13577312605488510992464) (lf 116558433779736)) (node (lf 100616656707719) (lf 62128917192781) (lf 208915598884972) (lf 12080472116)))) (node (node (node (node (lf 872488965) (lf 12885778496) (lf 872488965) (lf 872488965)) (lf 1433763) (lf 6107603027) (lf 137454927200446)) (node (lf 9731956871) (lf 12282405043) (lf 15101321435) (lf 3375413)) (node (lf 47830433718279) (lf 12819325111) (lf 1941739) (lf 3309933)) (node (lf 53330676293661) (lf 13960249480) (lf 1007667) (lf 15435874332))) (node (node (node (lf 13221666949) (lf 117661971955796) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 186922681532436) (lf 141304224555201)) (node (lf 7674638247921714299016) (lf 1098981675319574676) (lf 1585320401457250336) (lf 3506497)) (node (lf 14429642899) (lf 869299194305052832) (lf 139104396091597) (lf 3391869)) (node (lf 417827) (lf 5167947789) (lf 16980582645) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 125359358771296) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 122060220809414) (lf 3514795)) (node (lf 29138736029715) (lf 4228341787) (lf 1876069) (lf 3342673)) (node (lf 87971199107220) (lf 11953868503918561476612) (lf 132507191861423) (lf 117657408552976)) (node (lf 125906229502117) (lf 7449862223) (lf 17181909236) (lf 16107503728))) (node (node (node (lf 92919001325701) (lf 16644964464) (lf 92919001325701) (lf 92919001325701)) (lf 132504104607919) (lf 139103053766869) (lf 3293467)) (node (lf 99516071190675) (lf 864795044787683500) (lf 56631493189671) (lf 3375457)) (node (lf 12819112087) (lf 15503843527) (lf 141303419363565) (lf 126454038577176)) (node (lf 127005875298439) (lf 15101206735) (lf 141304224768221) (lf 138550545711156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x114a2f3c51d0bcd 0x1a442c377092a 0x1c0a443c123024a 0x1304444c6770e6a) (w 0xaec2d782c49117 0xb1614f82d68577 0x10da446c41d08a9 0x88a447c5f70b3a)) (q (w 0x1c3a189c3130636 0x16a430448918e82 0x3cc15846098c1a 0x12cc22f460d852a) (w 0x22563a586ec9127 0x19cc44bc74b0d51 0x226e3a0873e9133 0x227e2fb889d8e02))) (q (q (w 0x16ac27d48a18982 0x1a240e844f589ea 0x13ee00386490c96 0x53a344c5b90a21) (w 0x16cc30b48a38242 0x229e44a8672914b 0x1112454c5a508a9 0x111a222c44d0b5a)) (q (w 0x11362e486030b66 0x1724455c5e90c05 0x22be20e8438915b 0x1192458c13508c1) (w 0x1122459c4a106fa 0x22de08588b586d6 0x1c9a45cc5b30b52 0x22ee2bb85f71136)))) (q (q (q (w 0x22aa45ec0eb0561 0x220a455c5bf0c42 0x58a45fc5c50b96 0x6ac0b148c1835a) (w 0x231626c85029187 0x1c04340c7410d01 0x17a43138606918f 0x18dc2df85de9193)) (q (w 0x1bb43a586e08bbf 0x21940d988229197 0x1a8c39a8682919b 0xab615688cf82f2) (w 0x1cbe331872f0b4d 0x2092468c7410d75 0x1b4a469c62d0c42 0x17a430348d58e72))) (q (q (w 0xbe42e588c891af 0x236e3a586fe91b3 0x177246ec5c30ba9 0xca411148df8c42) (w 0x238e39a86a291c3 0x1312472c6410bb9 0x239e35f865f0e0e 0x189c41148e9865e)) (q (w 0x1bca475c8d31106 0x1b5a476c71b0e56 0x23be1d2867d0e42 0xb5a478c32705b5) (w 0x1d0437148f3864e 0x1bb247bc70111eb 0x1c0426348db91b6 0x114a47cc6e30cb6))))) (q (q (q (q (w 0x7e428948fb91b6 0x144a47fc38311fb 0x1c2438349018706 0x1a82482c6bf1207) (w 0xb840b4490791a2 0x23cc3b7446f88de 0x242e47988009213 0x17ea486c38308c5)) (q (w 0x1cd4372490f8e8e 0x5e421e86831223 0x245625284609227 0x84a48bc3630885) (w 0xcda48cc28103a6 0x181248dc65f0d7e 0xa7c479491d8bd2 0x131c48d8706923f))) (q (q (w 0x239e47383389237 0x12dc490c38508c9 0x249625189209247 0x1cf2493c8c30f25) (w 0x225c35c49298e96 0x24b647182b69257 0x1112497c2810445 0x104c26a493186c6)) (q (w 0x24d614b830e9267 0x24de3e981090f91 0x24e62e285bf0ffd 0x424426493b8bb6) (w 0x197c342493d8ffa 0x16fc2e4884c8d0b 0x1a5c37e86d8927f 0x88a4a0c215074a)))) (q (q (q (w 0x1ff24a1c5210aba 0xafa4a2c5cb0b7e 0xd024a3c1030546 0xe1400d4949851a) (w 0x253631c85dc9297 0x1a0e0b8892d0d05 0x24b62e582f90c0d 0x253e0d5831d068d)) (q (w 0x1a6610a86590d31 0xc5c4a8c1f705b5 0x255618e818e92a7 0xbe40e983130681) (w 0x256615382d692af 0xafa458c4b71161 0xf0c1ce495b853e 0x8cc111495d8736))) (q (q (w 0x25863a086a092bf 0x20e63e188390035 0x1ba44b1c7090d49 0x1c4c39586e692cb) (w 0x25a60f882da92cf 0xce24b5c3210445 0x23e421f496d920e 0x25c638486e892df)) (q (w 0x252a4b9c31705ad 0xa34109494b86a6 0x7040e1820e92eb 0x25e624d892092ef) (w 0x1c5a4bdc4a508c9 0x16ec16c497d8e96 0x26062f5847892ff 0x8524c1c4850999)))))) (q (q (q (q (q (w 0x12ac26946978d2e 0x7ec1084985835a 0x11c41e483b4930f 0x262626984d507ce) (w 0x262e2a082850b31 0x25560d984ab12a9 0xcca4c6c28d0421 0x238c3a1492b9256)) (q (w 0x3ac2fd82b111c7 0x264639a8742931f 0x16f2471c8e30bf5 0x170c2ed499388e6) (w 0x265e48382b0932b 0x21624ccc08702b9 0x266e2fe85290c52 0x1e124cec19d0985))) (q (q (w 0x18b440a499f8c52 0x2346468873e9343 0x7e43e949a38666 0x269e1b484f6934b) (w 0xaba4d4c5f30b79 0x169415849ab91c6 0x1bc639a86f0935b 0x1ab24d7c5e90c2d)) (q (w 0x1ccc32746ad8e6a 0x26ce00386931363 0x13c427b823f0a95 0x8e411f8212936b) (w 0xbf411149b78a96 0x26c436a49b985ea 0x26ee1d280071363 0x187a44fc89f0979)))) (q (q (q (w 0x242419389bd8b6a 0x1dcc3b388870ede 0x1cfc2fd4767822e 0x22742fd48878cb6) (w 0x17e24dfc4c71213 0xaba4e0c6630e7a 0x1ccc36a49c3852a 0x1d9c4d883a4938b)) (q (w 0x1e0422984570926 0xa7c16047678ee6 0x17f4294899e8ee7 0x1ee03d8212933f) (w 0x195a4d8c2950591 0x17bc2de46578cb2 0x10dc2d084e88cb3 0x1c3e32d86e30e1e))) (q (q (w 0xafc18f823b0445 0xc7e14f82c50582 0xd7422984950ecd 0x1bb4372843706b6) (w 0x1cf43a186630cba 0x1e242e0877d133e 0x1bd23b3c41d0b7e 0x176a4cfc6af0e12)) (q (w 0xe0c3bc850d0ece 0x1d9e1ba89950eee 0x1d924e3c2a50445 0x198c37f84c1033e) (w 0x1d9c24884530dda 0x1de43168771083a 0xdd44ca87770706 0x272607c84388ecf))))) (q (q (q (q (w 0x131a4e5c5c50bad 0x12dc30b49cd913a 0x1de42eb89cf8b52 0x1d9c2eb49d1883a) (w 0x197c35789b093a7 0x275618484530dea 0x1dbc4ea89cf0ef1 0x27440f3837503f2)) (q (w 0x17143b689950eee 0x16a430b86190922 0x1d9e286876713a6 0x273e26089050665) (w 0x13023b3c7670ed5 0x23dc26048fb91f6 0x274e20e845293a3 0xcca4d1c9a30bf5))) (q (q (w 0x27561588907920e 0x16441f085430769 0x22ba4ebc3530b2e 0x242426049d981e6) (w 0x165c11c858e9213 0x277646d84c093b7 0x15324d2c9a51005 0x88a2a6c58f13b6)) (q (w 0x23442fc49df8be2 0xb324f1c33913c3 0x198433d499f933e 0x2796076878e8cf7) (w 0x1d0a4f3c5c10bad 0x167421c49e99222 0x1d0c37489eb8bf6 0x1a8c352865d0cbe)))) (q (q (q (w 0x26b64d6843893db 0x193e328864f000d 0x169432e86e50871 0x27b42fd82b10e86) (w 0x19762e084f08ca3 0xaf24f7c0f30ca1 0x198435849f1853e 0x27ce0fa82228d63)) (q (w 0x852330c6610d4d 0x27b415846a79366 0x3cc4fac59f1367 0x27de3e489ef93de) (w 0x10e2349c6930429 0x27e62fb89e993d2 0x1cf421c859d0bed 0x166c27449fb8dc2))) (q (q (w 0x1b5636a83a493fb 0x17f24ffc2f10445 0x16742fd48d191a2 0x196c371873f086e) (w 0x1ca639587289403 0x131c2be8a038e0a 0x281e248861e940b 0x19d2504c62110d9)) (q (w 0xafa505c6a10e82 0x3cc1594a0d8476 0x279607989e4941f 0x1e4a508c54709e5) (w 0x19d2509c1a50332 0x19240034a1591ea 0x7e43f146498c96 0x285e0cc87a88c97))))))) (q (q (q (q (q (q (w 0x285c0a780ed0f51 0x115c37686630ce6 0x10741ba88110242 0xe0c42e87670c96) (w 0x228c45384568c97 0x66426048a78242 0x267e4cf8456942f 0x186250cc121052a)) (q (w 0x17144fb4a1b8632 0x19845074a1d83f2 0x17144f787ee943f 0x14a431487fa9443) (w 0x1abc166859f0bee 0x1bd4331865f0e7a 0x1fcc09084570dda 0x288420e89ef0fca))) (q (q (w 0xdd42e285c1143a 0x124447d46f583ce 0x14944ef4a1d8c3e 0x13042f08a068a4b) (w 0x197c39f87070bf6 0xce435d86bf0cb6 0x281e20e88fa93bf 0x288621c8a15029d)) (q (w 0x187a511ca150871 0x176a512c5ef0962 0xe0c32585dd0dea 0xd6421b464b8ece) (w 0x149c2ce865d0deb 0x266c2fe85fb10a6 0x19da4cdc73f0dc6 0x289e35e86778e6a)))) (q (q (q (w 0x10745104a29829e 0x28b6310864a9457 0x175a517c5e90c31 0x192e32585bf145a) (w 0xe7a516c383107d 0x1a841584a3187e2 0x17142ed4a338cb6 0x28de2d282cc946b)) (q (w 0xdc427b4a3988ae 0x28f62d284569477 0x28e635486ed1471 0x28fe19c8a2702a5) (w 0x13ca32fc65f0e8d 0x14a40e488430b82 0x212c2fc82af0a4e 0x198c314869f0e7a))) (q (q (w 0x2864090859d1472 0x10c432c4663852a 0x2866193861e8cb3 0x552520c5af05ad) (w 0x198c4d24a4381de 0x1d9c28581e706ea 0x213c2ee8a350fda 0x26c2331c8df0c96)) (q (w 0x198c51647679256 0x167c2fd464b8c96 0x1a8439f86638562 0x1cfe380865b8cb6) (w 0x258e33c89630561 0x236c2624a2d829e 0xa9c2de4a4588b2 0xc8c30f4a478856))))) (q (q (q (q (w 0x1d1c35286629493 0x192e4ca864a9497 0x7e42ed85bf0fc5 0x107447c89c8949b) (w 0x1b844e487a891f3 0x274c3768a4f8e96 0x1aa2376c41d06ea 0x79c18482c9149e)) (q (w 0x1bb2527c811052a 0x1074527861f0922 0x170c427838310ba 0x29342ed85a90b7e) (w 0x26ca376c50d1276 0x32c0c449b381f2 0x293e06d8438949b 0x17da483c907055d))) (q (q (w 0x109c2304a518a52 0x17f42b9833894a7 0xe9446a86f894ab 0x10dc20f88d58932) (w 0xe7c39a83590dca 0x1d7c52a80870e86 0xfc41eb83f707f6 0x215c41584c1098e)) (q (w 0x1b940cf87988dcb 0x266c3a086bb0e02 0x2922372c859102e 0x22c0b2475f8be2) (w 0x69c0cf874e9057 0x1ba43848a4a90af 0x21c0b280db0872 0x215c4cdc6ed0c96)))) (q (q (q (w 0x18a431686e5083a 0x64c376850b0c96 0x6a420e899a90af 0x18b4372899b8c96) (w 0x1bb4285864b0c52 0x295613983349493 0x1c1c38486bf0671 0x27243d24a57898e)) (q (w 0x1c043a086e314b3 0x26c440646e3883a 0x178430f8309064e 0x296e35787470bf6) (w 0x296c38486e914b1 0x79c37184c10922 0xfec3a746e3883a 0x1ba438389c9098e))) (q (q (w 0x9cc3ab4707883a 0xc2419383351362 0x178447d84910c3e 0x1afc35787470bf6) (w 0x292437187070e12 0x14341ba81e710ae 0x18a431686e5083a 0x1b8e285864b0dda)) (q (w 0x1d62383c8f90f25 0x208438383fb1336 0x1d640ce87928e0f 0x1bb437287071336) (w 0x18b4371850b0c96 0x265440a450b8c52 0x187a371c50b0c5a 0x58c2ed81850b52)))))) (q (q (q (q (q (w 0xfac05481a9010e 0x17f20c2c06304be 0x1aa43a5825f8e7a 0x210c18485290592) (w 0x1b962d485c10c3e 0x6a43ae827313bd 0x212c37285da8e0f 0x143414a81e7132a)) (q (w 0x1b96376850b0c52 0x142c37289951349 0x1d5e4ca883e8dcb 0x45c0b181930e0d) (w 0x28e42ce89c08e0f 0x200c14a8707133e 0x79c3e981f90116 0x210c294850d06ea))) (q (q (w 0x176c41f884b0b82 0x1b8c3728615132a 0x18a4376864b0a16 0x7d43e4450b8706) (w 0x67c3c746e38a16 0x176c2d48a1c8dcb 0x26543f6841d06ea 0x1d1c52846ed8fde)) (q (w 0x1bb637286ec8e0f 0x1e3e13983fb1235 0x214109823d0175 0x1e3c3aa81a90506) (w 0xc9c1118201030a 0x1244376875f0612 0x1fec37186e5140e 0x18c1ba81c30c52)))) (q (q (q (w 0x26543f687f90a1a 0x142c1c187ef0c96 0x61431687e6830b 0xbdc4ff41858a16) (w 0x61651a81848a17 0xc06180821b060d 0x133a0c2c1850bb9 0x1d0c2fe4307894a)) (q (w 0xce2325c6a30e6a 0x65c19c46a39452 0x36c32582b08dc7 0x1aa4166811702c2) (w 0x79c045825f0e96 0x1f5c0fc8807052a 0x218c2e0885f0a52 0x176c2e287f10c52))) (q (q (w 0x1774310862b10ce 0x12dc42846a9830a 0xb3418481210c3e 0x1a843a086ab1362) (w 0xa54354877b0c1a 0x170c2e288410fe2 0x7e440385db0b52 0x79c2ee862b0fae)) (q (w 0x1642286c1850a1a 0x140a350c597078e 0x142a354c4570b42 0x1b961a3834304fa) (w 0xc4a376c0ed115d 0xa1e1a18349050e 0x175a3a0c0a10185 0xb543f246418c82))))) (q (q (q (q (w 0x1c423a5c5af0b8a 0x126c22f48579322 0x232c21c491b885a 0x12ac30d48cb911a) (w 0x266e511814c9323 0x14142fc89290e2d 0x17ea38bc4d90a52 0x45c485492993d2)) (q (w 0x18403182d89217 0x32401e8838934b 0x270614f82bf13e2 0x14424efc5a10a0d) (w 0x9fc1a349e989b6 0x281e20484d493ff 0x1cd43884a1d890a 0x259e4b384e88e23))) (q (q (w 0xd0c1a482890625 0x1c6e395871a9447 0x1c4a514c4a509a5 0xc40af47138e56) (w 0x17042ed472b82c6 0xc4c12a83469473 0x99a524c2f70a16 0x2924189827d0142)) (q (w 0x99e14382f70a16 0xe5a13ec9df08ad 0xc6416a49df86b2 0x296629c86049493) (w 0x144a4afc25712bd 0x4242244a5b80b2 0xcee19d874094bb 0xaf23a0c5b10c31)))) (q (q (q (w 0x13cc52fc5ab0b72 0x16ac2dc82c094c3 0x2996209859694c7 0x286a32bc657000d) (w 0xe40624a1b8b52 0x25ae192896a94cf 0xb02534c4130b31 0xb52535c5cf03c2)) (q (w 0x97416c4a6d84c2 0x1412537c29f058a 0x28341604a7189b2 0x1b0636186c0941b) (w 0xc7a539c96b0589 0xc64162431f94de 0x29d6209839c94df 0x29de0d98313068d))) (q (q (w 0x29e60088009021d 0x111a53dc05f05a9 0xd942784a7d8906 0x96c2924a7f8a76) (w 0xbec17982229503 0x85c11083049507 0x232e20e88ca950b 0x17f2543c31705b5)) (q (w 0x149232fc6e90cbe 0x1ba630e861b0aba 0xd841d289c50d8d 0x23ca363c5290a5e) (w 0x2a2614f89c58266 0x155c3af88e10dd1 0xbdc144834891c3 0x88c191861a9517)))))))) (q (q (q (q (q (q (q (w 0xd4c1c74a8d8a4a 0x15962908564871f 0xdca26ec35709b9 0x70c100437386a2) (w 0x80e0e182028403 0x152a2a4c51f0a91 0x7040f1454b8a3e 0x7960e081e483c7)) (q (w 0x257a3b9c5c50ee5 0x146429b495f8382 0x7b60de81ec8a6f 0xd820dec1bd03dd) (w 0xd341bd41ef8696 0x73e0dd81ce86c3 0x15521afc34b06bd 0x6ec0e8437b8a36))) (q (q (w 0x15560a1895283a3 0x261a491c1451245 0x17344d3495380ee 0x269e2e38a10930f) (w 0x2972508c5cd1475 0xd444c44a3b8ba2 0x87610e89d69313 0x242a28fc51f136d)) (q (w 0x6bc143490b8242 0x1b1e28c86c6936f 0x255a133c1af04cd 0x145c38b49578382) (w 0x24d614a89348e2f 0x1a0ddc1bb09f5 0x193400344fb8caa 0x1e32980068c9b)))) (q (q (q (w 0x852329c68f0429 0x1a5410a46558d22 0x1a3e36883a4842b 0xe92348c6d30749) (w 0x1b641d246958dae 0xe9636d83a48da3 0x179a2d3c7310b4d 0x1cd42d345e78e76)) (q (w 0x19e638486788b4f 0x19b2343c6c30d0d 0x1cdc329466d8d86 0x1a3e39b868e8ca7) (w 0x1952326c7390c99 0x1ce434846558e72 0x1a2e399868a8d23 0x1a361c7330d95))) (q (q (w 0x1c8410a40078e42 0x1a563908694842b 0x19fa334c6fd0cd1 0x1bf4366467f8dfa) (w 0x1b3637e86fa8d97 0x1b4227dc6fd09f5 0x1adc35a46d18dfa 0x19ae35b866a8d6b)) (q (w 0x6a1d6c3ad0035 0xd4400d435586aa 0xd4e1a9801a86a3 0x6a1abc3570035) (w 0xecc00d43a98752 0x1ade3e8801a8767 0x6a369c8290035 0x20f400d46d79026))))) (q (q (q (q (w 0x1b6e41a801a8db3 0x6a37dc8310035 0x1fac00d46fd8eea 0x6e3ad801a8e13) (w 0xed200cc0190769 0x3c1da47218f66 0x5600a83b4801f 0x13721dac7bd0e41)) (q (w 0x71c1ab44dd838e 0x1ade3d586b686af 0x1b5a369c7b70da5 0x1f1c36c46d78f62) (w 0x1b6e3df86da8db3 0x1bf237dc7bb0df5 0x1ebc38446fd8ed2 0x6e3a8801a8e13))) (q (q (w 0x1a9a363c34b0d8d 0xe7a14cc299052e 0x1cc6209872186d2 0x3c00a80191071) (w 0x196c35d473390f2 0xc0a39ac0f90672 0xb0427982a10a7a 0x76c2e78a630576)) (q (w 0x14ec207858e8e6f 0x152412086068e73 0x11141e585b30e77 0x120c22685c9088e) (w 0x83c11981e4889b 0x1d6e0fd89530ea3 0x17c45068303057d 0xa8c16047758b6a)))) (q (q (q (w 0x25ac16b47b383b6 0x40408386b68f6f 0x1ef60ec82c08f77 0x180a3bac5a90ee9) (w 0x110c1e5873b8e76 0x120c2e488ad0bd2 0xd7404889128f8f 0xb54190895e8123)) (q (w 0x155c3448211041e 0x4b435b432183f2 0x7e4288412d826e 0x8d454047d18aae) (w 0xd0c30d87eb8c3a 0x204e25b831d068e 0xd1a414c96d055d 0xf415e4831862a))) (q (q (w 0x20f6362835e906b 0x226c275859b0bed 0x107c4dd49539122 0x285421f44218842) (w 0xaec0e484ec92bf 0x10fc21b80db0b42 0x19424b6c8f51122 0x17a430d465193ea)) (q (w 0x275e08c864e9377 0x27d61f983f70749 0x1a9a52ec52b0aed 0xa7416546a78536) (w 0x12b43994a818232 0x2a462a7857a951f 0x12dc549c31d1375 0x12dc22f4a958c4e)))))) (q (q (q (q (q (w 0x2a661c08396952f 0x224a54dc3cd0c0d 0x11fc3994a9d86fa 0x17a448e8607079a) (w 0x245e2438916953f 0x117c065810b1295 0x11fc2568479088e 0x172c54e89170e66)) (q (w 0x2a862f484270f86 0x1184547c4b5151d 0x2a8e2138917028e 0x312552c0dd09f5) (w 0x189c4dd4aa780fa 0x2aae1fb84c69553 0x2a4a4ebc11d13ad 0x5144904aad8c4e))) (q (q (w 0x14742fc887a955f 0x14a44a94ab18a32 0x2ace28e85f692a7 0x11922b9c573098d) (w 0x17942fd4ab5896a 0x22de2e888b6956f 0x2ae609f81451071 0xd2e1a7834b086d)) (q (w 0x1b7255dc6271239 0x117a36ec3fd0d1e 0x188c4d74abd8706 0x2b0619389ba957f) (w 0x70c29082611371 0x2ace28c8ab28a43 0x1c3e299835b0e1d 0x29c2561c04f0a0d)))) (q (q (q (w 0x1082124c24d0492 0xd2c21c843f06b6 0x2b0e0268ac2849b 0x13a2562c5570b2d) (w 0xbe44f84ac789b2 0x109c2234ac98b96 0x2b361c1850e9597 0x27f42fc4acf8aae)) (q (w 0x2b4e020835095a3 0x191a115c22b0bf9 0x2b5630d861f0aae 0x1b7a569c1c115a5) (w 0xef404b83fd0cd6 0x11241e4848c95af 0x2b6e2ad89ae95b3 0x172c17e85411239))) (q (q (w 0x172c31188d695bb 0x2b7e00c835291af 0x14de368871f0a6d 0x144238fc5570a21) (w 0x2b72570c55903fa 0x1acc1874ae38c46 0x2b9e2d8861e95cb 0x2ba61c2814908c5)) (q (w 0x1ccc2058363072d 0x117c23184ad00aa 0x2bae1c28427153a 0xcca576c41f086d) (w 0x552577c6770d7a 0x17ac3994a27944e 0x215e42b84e895e3 0x2fa55ec4271579))))) (q (q (q (q (w 0xe720bec0c502fa 0x102c3994af38706 0xebc2464af58802 0x2be61eb84c095ef) (w 0x26ec4d782631519 0x16c42884afb95ba 0x2bfe358871c95fb 0xcca580c3290dd1)) (q (w 0x241426049e193c2 0x2c0e0a388f2920b 0x142a582c5290af9 0x26dc13386e504c6) (w 0xfe42634267835e 0xa2413f8222936f 0x7140e082bc960f 0x2b7656e83129613))) (q (q (w 0x2c2e0aa88890989 0x2c3623385b70a25 0x2b7e1be838515bd 0x21d400c80150db5) (w 0x1ae444b82ca961f 0x2c4e08183529623 0xe7a58ac427116d 0x2c662068b1786ce)) (q (w 0xce258dc5e30bed 0xe6a58ec53111a2 0x131a58fc95d06e6 0x9841004b218e16) (w 0x2c62100c5130a1e 0x105c1ce4b1980fa 0x148c26e4b2380e2 0xe7401a839489bb)))) (q (q (q (w 0x2c961b983948a47 0x10e2593c1030891 0xafa594c4c111ee 0x98c2b24835906a) (w 0x2cb64dd89af1657 0x29c2597c055072d 0x5242324b318a9e 0x10bc1aa4b33870a)) (q (w 0x2c0e14f8b02966b 0x22b22a6c55b0a99 0x186259bc53f090e 0x175259cc55d0652) (w 0x73c2764b3b8c52 0x9261248336839f 0x1d7c142827b0445 0x223a59ec5570b26))) (q (q (w 0x226c47a853306b6 0x2be657c84c6911f 0x2cfe18681e90591 0x275c5a0c1eb0599) (w 0x275e34b869309f6 0x3025a1c2690421 0xce25a2c0c3005e 0x7c416a4b4784de)) (q (w 0x2d2e256845e9693 0x10fa5a6c1d90425 0x14125a7c35d01e2 0x17842cd861f0a9e) (w 0x14342884b518bf6 0xeac2454b538a1e 0xbc04e448b891e 0x1302017c0c10186))))))) (q (q (q (q (q (q (w 0xffc269448f833e 0x18625abc4a916ab 0x18ac2ec4b598aca 0xdc1e7809c96b7) (w 0xde05e80c3046e 0x11221e7c3e7071d 0x4140b24b5d8b86 0x18ec3014b5f8102)) (q (w 0x2d8e241844496c3 0x5ba5b2c5390c05 0x15c52d4b6785ca 0x2da631685d894b7) (w 0x2dae37f889508a9 0x215e29488570bf9 0x24225b5cb6b0981 0x23d44e48b6d8b3a))) (q (q (w 0x28ba5b7c4c10e02 0x1e40b24b718c4e 0x18e631c85d896e7 0x4b25bac8951119) (w 0x18d42ec407980f2 0x19ac4fa412d8b7e 0x2de631485dc96ef 0x25a5bdc3fb0af9)) (q (w 0x1d41aa466b8cd6 0x9cc1fd8a0496fb 0x2e06098816296ff 0xd0a037c06f0352) (w 0x2daa5c1ca8b0626 0x253a5c2c9090b3a 0x298c27b4b878c62 0x2e2e1f883989713)))) (q (q (q (w 0x7be32486c503dd 0xfec362c9cd0bf9 0x2e3647a89c8939b 0x2e3e29e81df09e5) (w 0x14425c8c19f11f1 0x13ca5c9c50f030a 0x136c32e4b9589b6 0x29b61318a6c972f)) (q (w 0x1ada5ccc42708c5 0xb125cdc10b0206 0x159253dc29f14f6 0x23b42834b9d87da) (w 0x2e7e1d3848891db 0x110a5d0c3830729 0x18b430d4ba3884e 0x2e9e1b48442974b))) (q (q (w 0x1aa644a897d0d51 0x18225bacb750ce5 0x145c2754ba98906 0x108c5b54bab89b2) (w 0x22742fe4bad8926 0x8ae1158338913b 0xb2c54081e90d4d 0x104c26946a7859e)) (q (w 0x11ae2358438975f 0x16f25d8c12108ad 0xa541584bb389b6 0x110c01f8446976b) (w 0x53a5dcc5c3176f 0x664263495f92be 0x2ef6075814e9777 0x10fa5dfc1a5029d))))) (q (q (q (q (w 0x157430e4bc181da 0x1874132818e9787 0x2f1e20984cc978b 0x143a5e4c415099d) (w 0xaea5e5c56106fe 0x155c30b4bcd83b6 0x2f4621388b0979f 0x2f4e2ad84a70c39)) (q (w 0x11224c2c62f1309 0x3e41584bd586d2 0x1ece2e787b297af 0x20ba5ecc23f03c5) (w 0x12ac30e482f8a06 0x2f761c1839a97b7 0x2f7e2ad84b90c39 0x1812592c5231649))) (q (q (w 0x151c2e385e905f6 0x2f8e34581d097c3 0x13d25f2c4db130d 0x172453e4be786d2) (w 0x2fa6330871494fb 0x118a5f5c1ab0685 0x26621f3c46107ce 0x2140ad4bed8352)) (q (w 0xf242244bef8352 0x2b642234bf1888e 0x2c46588833295b3 0x2cea5f9c38312b9) (w 0x153c2814bf58b82 0xbb4174861a97ef 0x190e32185dc85db 0x134a5fcc4810889)))) (q (q (q (w 0x1842304bfb8362 0xe2c2324bfd88be 0x2ffe2138bfc8717 0x11941f1842d0029) (w 0x17c1ce895d08c6 0x5142334c0180ae 0x301629c84f29807 0x197a231c05f08c5)) (q (w 0x209c416834b0a52 0x12a4266434b8b82 0x185c595861a904f 0x2cae06d82b0905b) (w 0x245a5eac5cd17a9 0x301e21389178b92 0x111a604c313067d 0x2d92605c47708ea))) (q (q (w 0x65c1994b658b8e 0x2abe2528aae981b 0xe5a607c13102b5 0x1112608c40906ca) (w 0x25e400a4c1386d2 0x128c26649799166 0x305e12b8594982b 0x25e21c5c1390715)) (q (w 0x1d409c83851822 0x90e121854a92f3 0x13da608c42b17a9 0x126c4c04c1989b6) (w 0x29662e38a589303 0x306e1f183e50c39 0x145260ec5b30c05 0x12ac5fd4c1f8706)))))) (q (q (q (q (q (w 0x26541a585da97f7 0xd2c46f883a8697 0x20ee217890c8697 0xe0c1008c010a25) (w 0xd2c5bc88329803 0x308620085968697 0x20da57dc62315f5 0xdfc1ce434b8696)) (q (w 0x30960cf83329847 0x83a613c3e3072d 0xda45d14c2983f6 0x10b425784609747) (w 0x30b621684609857 0x13c2617c5b709e1 0x16b42db84f717b2 0x30ce209839e9863))) (q (q (w 0x304261ac1f9041d 0x1d40b14c378202 0x30ee2d785da9873 0x4cc61ec08b1181) (w 0x104c045839e987f 0x310e2dd82d69883 0x311624185c90885 0x582623c1f905b1)) (q (w 0xac2624c035007e 0x173c1604c4b8526 0x3fc1604c4d853e 0x58a627c5cf03b6) (w 0x129c56d4c518116 0x314e11e81e295b7 0xdca62ac1db1899 0x315e1ca85230796)))) (q (q (q (w 0x153262cc0f31145 0x153631783a7080a 0x5400780190da5 0xe3459a4c5b9092) (w 0xaf259ac46508c2 0x24ba62ec1db0542 0x1641c7492f84ee 0x317e1ca839f07d2)) (q (w 0x318631981b31025 0x318e07380fb0cad 0x3c00a80190df9 0x32452647838f06) (w 0x11f42168980949b 0xba6174816e9303 0x31962d986251321 0x319e1ff84090029))) (q (q (w 0x225c09088a90595 0xb8c11148a9912a 0x31a630386030482 0x21d643a800f161d) (w 0x822587c13305b5 0xac2635c03d0062 0x17345d142998532 0x31b62168b4a9747)) (q (w 0x1a4a174c2e90311 0x8bc2fe4c6f97c6 0x9941f78564845f 0x258411782ae84cb) (w 0xf541b0422f9136 0x31c60fc82d487df 0x2d22577caef029d 0x178c3974b49862a))))) (q (q (q (q (w 0x174408587bc98e7 0x7dc09b82d88f7b 0x31de045821298eb 0x31e60ec8031041d) (w 0x27a263dca350f81 0x136c56749e983fa 0x31fe2dd82c098fb 0x28ba640c42717a9)) (q (w 0x76c5304c838aae 0x321631689ca94c3 0x6b409a872b1669 0x13dc1e5851e990f) (w 0x6ac6044c8989e6 0x173c1788c5c9813 0x32360ca81549917 0x2a2c285831313fd))) (q (q (w 0xda422549ff9706 0x16ac2884b838b9a 0x30862ad8c20991f 0x84a5b4c5c316d1) (w 0xf1c1cf4c9183aa 0x1ed44ca87c09927 0x32562ab8b528f6b 0x1eb43da89b30f15)) (q (w 0x56a0dfc1bf18f6 0x237c3e0478b8116 0x23720dfc1bf0f8a 0x17242ed47ad8c6e) (w 0x1f061f184d48f6b 0x2d4a3e2c31916e1 0x18a42ab85d70b56 0x325e1ac8b9698f7)))) (q (q (q (w 0x20ea64cc9650871 0x103c2cc483b825e 0xf441214c9b8a7e 0x2b2e2e18aca8487) (w 0x320a5f0c62717c1 0x17345d34c838c46 0x31762e78c5c974f 0x15323bac5e90ee9)) (q (w 0x173c53043b18762 0x255e31389568a9b 0x1d6a530c5c91545 0x18943e3475b8012) (w 0x2a7e2e48a9e8f8f 0x27fa4d1c19f1345 0x18c456e49ff8c62 0x24607b80909547))) (q (q (w 0x2c7256ec3a715ed 0x2c08a4af784e2 0xa8c627400b8222 0x45603b875a8223) (w 0x1d6e1cd803f163d 0x2c763f080890ec1 0x313e3f080771071 0x2a92564c1d31591)) (q (w 0xaca552c1bf01d2 0x6fc0f74c9d839a 0x327e31289ae83df 0x2fa61598be909d9) (w 0x53a650c3270c35 0x16944944b7596ea 0x46c22a49298b3e 0x1a4437c84969947))))))))) (q (q (q (q (q (q (q (q (w 0x1a460858b12892f 0x5bc0c846f9888e 0x7be0f784369627 0x3296091829d0599) (w 0x3f2128c25106f5 0x3f60df86490cde 0x57a337c10516e5 0x187a5b9c12f01fe)) (q (w 0x7cc1044ca78ac6 0x32ae2d78c469953 0x22323e0c7c109a1 0x3f246dc4bd11b6) (w 0x32b60908123024a 0x29224c8c31d1321 0x6845a34caf83f2 0xb240268128968f))) (q (q (w 0x18c23241298596 0x1642324cb180be 0xe0c48d4cb380aa 0x32d636783609237) (w 0x112a65bc6251581 0x192265cc5ab0b6e 0x6fc0034649837e 0x19360df864c800f)) (q (w 0x195a210c1bf0841 0x6fc3274657837e 0x13ee0df84fa8c9f 0x1a6234bc1bf0d2d) (w 0x6fc3494699837e 0x194e0df86528d27 0x85232ac1bf0ca9 0x6fc1264215837e)))) (q (q (q (w 0x25060df8940849b 0x1a9a4ebc1bf13ad 0x6fc14c46a7837e 0x318e0df8c628533) (w 0x8420dfc1bf18dd 0x6f2637c07303ee 0x176a65dc4fb0d1a 0x8cc2c94cab9956)) (q (w 0x19243324cbd847e 0x124c5944cbf80d6 0x14fc205858e9983 0x331632b83a49987) (w 0x331e217814108c1 0x332610880330415 0x5ba4f9c1c313e5 0x6ea06bc0d708ee))) (q (q (w 0x6ee15782b10056 0xe360fd838d0a25 0x11de24a84930da9 0xb6c3db81f1138d) (w 0x258407c8662938f 0x41453546639136 0x33364b5861e9997 0x333e1b581070889)) (q (w 0x334614a81210595 0xd823d1c0f90f45 0x592361c6d50d86 0x2502669c1630192) (w 0x195c65a4cd58a62 0xb342d28bb0996b 0x3366091845499af 0xd4a595c5a51655))))) (q (q (q (q (w 0x2eda66dc03f0196 0x337624185c9084e 0xb7266fc5af05a9 0x9f2670c309022e) (w 0xcda13ec379024a 0x18c2314ce3834a 0x33962a9894088c7 0x3342673c4770979)) (q (w 0x1e8c328492b9256 0x21243fc88df10fa 0x11823d1ca35132a 0x16b42d782d70c2a) (w 0x212648283388ff3 0xd1a43ec0df13ad 0x47c32b4905862e 0x17942fc4ce98236))) (q (q (w 0x33b60d2833299d7 0x335a677c08f0189 0x335e090804b0092 0x33c64fa852f0aed) (w 0x33ce165824f0599 0x193a67ac59b0a09 0x7ac13e4cf7824a 0x93c129850484fb)) (q (w 0x1416083816084a7 0x4a609480070ce1 0x27225c5c3591715 0x198447a8bd70b4a) (w 0x33ee07d864e99f3 0x21e267ec1ab0f15 0x12ac65b47a38f46 0x32de092865690f3)))) (q (q (q (w 0x115a67fc6251375 0x3406674865706f2 0x1e32681c3ef08a5 0x72c15b4d0581da) (w 0x34260ff85129a0f 0xc4418a81c30445 0x342e3d182d705b2 0xf561ea83db0aed)) (q (w 0x25aa1edc09f00c9 0x34363d183190f62 0x15da687c53909e9 0xe462945018a02) (w 0x2aa618c8aa88073 0x115a629c3190c35 0xe9433883d9024e 0xd2c20e8c63000e))) (q (q (w 0x13c2003c0e701f6 0x1e8c189412789b6 0x88e3d182228627 0x255a338c7a31311) (w 0x1e8c18f49578f46 0x26263d189b4863f 0x288a285c7a30a15 0x1e8c47049b58f46)) (q (w 0x25ae3d1896a91c3 0x2a0a511c7a314ed 0x1e8c4dc4a778f46 0x2a0e3d18a8c9373) (w 0x1b92539c7a314e5 0x1e8c3db46e58f46 0xc863d183208f6f 0xa1a007c7a3001d)))))) (q (q (q (q (q (w 0x1e8c00a42878f46 0x663d18018802b 0x2cf2546c7a315f5 0x1e8c1334afb8f46) (w 0x2c1e3d18b0684cf 0x2a8a4ffc7a313fd 0x1e8c56f4aa38f46 0x25e63d1897895bf)) (q (w 0x300259ec7a318d1 0x1e8c4974c018f46 0x319e3d18c66925f 0x3332604c7a31811) (w 0x1e8c4f94c698f46 0x1e8e3d189c693e7 0x131a4e3c29b0e5d 0x195c0cf83a50772))) (q (q (w 0x3f6016834b01fa 0x1dea4e3c5e5138d 0x1c22666c1ab0366 0x50c16d4d11801e) (w 0x34561ec84969a27 0x17f268bc30d0d2d 0x346e44d8d198a52 0xb5268ec55d0a15)) (q (w 0xbc44974d1f864e 0xc7431983470686 0x348e07c87649a43 0xd02692c0f90f25) (w 0xbdc1894d1d9a3a 0x76c2e78b889a4f 0x34a62ae8a649713 0x142a695c0671335)))) (q (q (q (w 0x348c3b64d2d83e2 0x546884d2393ca 0xa041894d118032 0x34c61a18d2f8692) (w 0x1e8a699c22f0375 0x34d609987a3864e 0xc9c47985b50c35 0x34343744d378266)) (q (w 0x255c150892e9a1b 0xbe458482bb057e 0x2a8c4a449578b96 0x3c00c86b69293) (w 0xc4c49783469547 0x34ee17d82f31a73 0x252269ec6271a62 0x172c17c8b090c4e))) (q (q (w 0x252448c85489293 0x2aec69883cd02b2 0xbe446c89571612 0xd020acc6270b96) (w 0x2c245f0892f0626 0x172c17c81591916 0xc4449741598c4e 0x20c21a4c3490686)) (q (w 0xd241798a77125e 0x20c659c8a8285e7 0x26e446cc3291785 0x255e19482229293) (w 0x4c405382e9031d 0xa844a1861e85d3 0x167c15749438b6a 0x6ec11383309577))))) (q (q (q (q (w 0x22c1cd41bb855e 0x2aee55d85fa8663 0xb0259cc08b14e9 0x13b25f0c1c50382) (w 0xca44dd4d3f89b2 0x172c5f08bcd1372 0x35060f9820e979b 0x10e25e2c3291789)) (q (w 0xca46534d439a46 0x187c3af8956994f 0x2f165e28a829a8b 0x1a3a7c1a90e9d) (w 0x9a4548400786f2 0xe64664851507e2 0x252446b4a9183f2 0x45c47949498c46))) (q (q (w 0x345668a84569a8f 0x2542034c06902a5 0xa141114951826e 0xebc5894d4984f6) (w 0x27c2589c2650aca 0x342a6a5c5cf03b6 0xcba6a6c2bb03a6 0xfec3ac432f84d2)) (q (w 0x23162a788c49a9f 0x18142cc825b1371 0x172c29f840b1986 0x35242ae85949aa3) (w 0x18141e282f51372 0x172c2f4853f0c06 0x354e0e989f08b2b 0x1960f980a500c9)))) (q (q (q (w 0x16d40fc84b916b1 0xc9c47988f11a6e 0x147c1e3839896b3 0x35560e582ae9a6f) (w 0x18cc18c8281068d 0x94418689b09aaf 0xa142c8425186f6 0x9ac05a437b8aae)) (q (w 0x2a8e00a8aa29ab3 0x6f2188c3110445 0x7c411141bd849e 0x344e0fb8d129ab7) (w 0xaec0e981331a15 0x24bc1094d0b853e 0x303a6aec1db1916 0x34bc5f54c0f80e6))) (q (q (w 0xc4618a831097d7 0xc5607080f10cad 0x1bf41ba80831521 0x2a4608b813d08ae) (w 0x1f0a697c3d51969 0x357e0e087af0ee6 0x35860a1813d1071 0x358e3d380ed0f0d)) (q (w 0x10a6b2c62b0bb9 0x7746b3c4f50486 0x8d44b54d6986da 0x358a6b5c2d50412) (w 0x3541aa4d6d9512 0xb540fc84dd0b7a 0x1dd4539896b14f6 0x17143b98a0d03b2))))))) (q (q (q (q (q (q (w 0x36c14f8c551ada 0x16bc4e24d6d8656 0x1ff46918d6f8bb6 0x35b606d8d5f1ada) (w 0x358c5878d2d1a15 0x342e06d8823062e 0x4f416a8d2d0dad 0xc7c14f814312d6)) (q (w 0x1dcc15f8a0d03b2 0xa7c06d8d0b0b8a 0x25ca3b9c0db1abe 0x348c09985db0b5e) (w 0x1dce3b987fd0fce 0x1dca4b9cb490a15 0x2cc430f47739ada 0x232c370849112fa))) (q (q (w 0xb540f38a0d8872 0x21ac14f841d064e 0x2cc6438811718aa 0x25ac0e98d2b1ad5) (w 0x45c59881f905aa 0x23cc3e1829f083a 0x31c45984b49853e 0xaec0e98a7312d6)) (q (w 0xcac14f87751692 0x29ce3d381970f86 0x12444be874716a1 0x10e446586e112e2) (w 0x1f0c20e89b91106 0x21ac2d48a0c9663 0x21c45988d4b106a 0xb540f381f103f2)))) (q (q (q (w 0x45c064810f064e 0x20d614f841d0866 0x2a243c38a7311e6 0x283651a829f0ee6) (w 0x3240048137021d 0x29ce14f8d4c826f 0x1f0c4b9c29f12e5 0xbbc0688a729663)) (q (w 0x7c40fb82231072 0x74c0ec831105aa 0x2cc44ad82bb0b52 0x20d2177c7c3053e) (w 0x32409b8839020a 0x29bc41182ef0866 0x1dcc5068a351046 0xbbe5bc87fa826f))) (q (q (w 0x25c43a385fd0a52 0x170449c87f30872 0x1ff241ac7fd083a 0x4dc41a89398bb6) (w 0x32416d41378ee6 0x82c1078257189e 0x7c40ed8c5518f2 0x220c4358d4b1372)) (q (w 0x75c4d347738f86 0x4ac0988838906b 0x29ce2ac8510941b 0x7d4653856315f9) (w 0x285650a88a295fb 0x2832598c8ed1761 0x2d263c381ad16be 0x3b45a8c1971441))))) (q (q (q (q (w 0x31e620e81171692 0x285621c81971429 0x1e9c20e8d630f0e 0x342c63c8c3c9a17) (w 0x23346904c798f4e 0x203c25d8c791046 0x277a63cc1370f86 0x244422b843706ea)) (q (w 0x1cf43a183f1112a 0x67c20e85fd0d8a 0x2442cd81ce93bf 0x1c4c3a386dd0bf6) (w 0x1c043738971098e 0x73e0cf8a01086e 0x2504186826b0669 0x1c2c37f86c1138e))) (q (q (w 0xfc420b84c70ec2 0x141c0f4894084d7 0x1bcc44d871b156e 0x21c41ba84570dde) (w 0x13841358afb0732 0x11dc34581cf06b2 0x14a429a853310fe 0x124424a89df0a4e)) (q (w 0x1f0c20e8b6b175a 0x31e4432808b033e 0x203c685834b0f4e 0xd740e741e9826e) (w 0x14cc23b868b0c9e 0x1254249841d0a6a 0x10e407e8436839f 0x1d0c3a389111206)))) (q (q (q (w 0x124c24a81cf0bfa 0x1b46ac40fd883a 0x9ac333869707ba 0x193427d876107e2) (w 0xd745f785350732 0x280452785fd06b2 0x19b447a889b0e1e 0x166c2f185e506ea)) (q (w 0x242447d870b0e02 0x10742b380fd0982 0x2194045814b033e 0x342c1a587a718f2) (w 0x7a40928123022e 0x2fb207ec137101e 0xfec4888761149e 0x14a42fe86c50e86))) (q (q (w 0x7a408b80fd10fe 0x31e4432819f083a 0x4dc4078d0b0f4e 0x10345a6809c81fb) (w 0xbdc05080bb0186 0x2c74145833f0a16 0x1f0c0c9819d0ec2 0x18720e7c31d0f4e)) (q (w 0x7a6318828d1a3a 0xcfc06180a10a15 0xfc41fd87610516 0x22c362826b8f86) (w 0xdd45c544e18356 0x1c0422b84e9098e 0x166c44a80670e26 0x27ec4cd86e711ea)))))) (q (q (q (q (q (w 0x358c3c3843913f2 0x7a443f852909c2 0x10740e78b6b0922 0x7a618e88650f86) (w 0x1c0413581cf098d 0x293c41c88f500e6 0x1e2c43f80ff020a 0x4843c381ab13fe)) (q (w 0x107418e81e9022e 0x3f441188650f86 0x3f609b880f18f2 0x1cca0e7cb491879) (w 0x76450641e98952 0x19365f784e18576 0x21940e7c14b039d 0xae465488388ccf))) (q (q (w 0x1c3e0ad80ff020a 0x1e1c3d38d6316a1 0x27e63c3812113bf 0x199e407841d0cce) (w 0x2dac24887c31519 0xc2c19a4afb883a 0x14b429586c11282 0x9cc2638a050e16)) (q (w 0x2d345064a0587f6 0x1d840508279031e 0x26e41238329140a 0x2d26045887f0f86) (w 0xfc411182830185 0x63c26383290646 0x283447a809f0e02 0x3fc08284391072)))) (q (q (q (w 0x2dfc3b0864d01b6 0x1f0c5a4860b0a4e 0x193643f808b0bd2 0x182c4dc82471409) (w 0x6a43b08b7f0a4e 0x21fc2f487c30c9a 0x6a450287608c9b 0x1f0c4dc8b49048e)) (q (w 0x13843c54a0590fe 0x1d8404f803689c3 0x1c0426383f107f6 0x41421c883911ea) (w 0x107427080db01fe 0xaec0e98d449693 0x10e42bd80db0a9e 0x1c0438288f50e52))) (q (q (w 0x1d841fd8273098e 0x19345028b490352 0x17a457d887f0116 0x2dac2488493092a) (w 0x1e9c0cf87c3083a 0x41403988388af7 0x28163c5870f01fe 0x308457dc4b10e65)) (q (w 0x9ec31189490b2a 0x18725a6c7c31372 0xca42ae84890962 0x1f0c2ca89b9169a) (w 0x2d3621984bb0c46 0x235c24484b11061 0x188c5718595169a 0x10cc25d85e90f86))))) (q (q (q (q (w 0x61c258816e91af 0x1c3c07f8259031e 0x23a20c3c3290f16 0x193c34b84770616) (w 0x244296852b09f6 0x1d841fd827316fe 0xbd412381870352 0x67c04587c31372)) (q (w 0x19320c3c41d0f4e 0x1c042608491092a 0x36c21c8cc111ea 0x21fc04584e11692) (w 0x91e20e87a7033e 0x88c41c837500c9 0x76415082a311f6 0xaec15f847703a6))) (q (q (w 0x10e41ae80db0c9e 0x14ac38088f512da 0x1d841fd8b7f098e 0x22c0c382470352) (w 0x48c09288d710fe 0x1e9c0cf857b022e 0x277a0c3c7c3083a 0x61c4fc4247883a)) (q (w 0x203c1a5841d0cce 0x232a0c3c883117e 0x23ac54942599ac6 0x208c0ac82590922) (w 0x6ac69e44e19106 0x208c27081210f0e 0x203c07e8883030e 0x82207ec1370f86)))) (q (q (q (w 0x187c03f826104b6 0x61e60783291072 0xa84181824109e5 0x76c2e782c114c6) (w 0x1fc41c452d8bea 0xaea0adcc0f02b6 0xcba296c1db0a5a 0x8c44a08213061a)) (q (w 0x5e455b85fd0782 0x1cc36086870e8e 0x293c41c86eb12e2 0x125429680db020a) (w 0x1e9c0cf8bad16d6 0x107419581db0222 0xd64500432f9a16 0x131c27c87010a5b))) (q (q (w 0x1d8418183fb0482 0x298c5f7887f0542 0x173c39b82bb0582 0x23ba2bdc5f503b6) (w 0x17f41e0846f092a 0x5e40b9848f0bf6 0x25c434387010e8e 0x293c66086eb11ea)) (q (w 0x1e9c0cf857b01b6 0x45c09081230f0e 0x10741958667065e 0x21ac09b880f0696) (w 0x9ac46d432f81fa 0x21fc506849100fe 0x6ac4ff878b030e 0x16d418d88650f86)))))))) (q (q (q (q (q (q (q (w 0x2814506810514d6 0x6ac18e833f0a16 0x24bc0ed8111039e 0x35720c3c7c31916) (w 0x64c135c99b00ce 0x1f0c20e8d631a42 0x9aa1e0c78710d6 0x21943d38d630332)) (q (w 0x10740c387870782 0x208c07e886b0f86 0x1cc6ae4187865e 0x4440ad81051072) (w 0x45c09087870356 0x203c1978823030e 0x3f443581370f86 0x31ac12e822282b7))) (q (q (w 0xa8c302810f0a8e 0xaec15e83410b6a 0xbe4645863f125e 0x10cc0e782471046) (w 0x21ac0ed85cf0f86 0x1804279410f9106 0x173c15d8a63179a 0x151c111418783b6)) (q (w 0x1944dc854d18ba 0x1cc44a845706ea 0x10e441c8a0d0dc2 0x1f0c20e80db020a) (w 0x12440c340658222 0x564411819f16d6 0x19620e87a700ca 0x208c12c84911559)))) (q (q (q (w 0x43c4328065048e 0x1bd2032c88310d6 0x149c38084f911ea 0x21fc1fd8b7f098e) (w 0x298c5f78c050ec2 0x76c3d3819f0b9e 0x5664d38222821f 0x141c4dc84d718ba)) (q (w 0x114410781e703e6 0x1c0461484c110e2 0x1b8447a807312fa 0x36c08284391072) (w 0x1f0c20e819f021e 0x45c61e88650222 0x3022087c1db0f4e 0x322c4978a5f134e))) (q (q (w 0x1e1c087882305f2 0x56c44180650242 0x203c07e886b03b6 0x116a032c1370f86) (w 0xe1c3ad40fd912a 0x317452f8158821f 0x83c10982551372 0x5660ed808b0223)) (q (w 0xd441118c4f1a81 0x13dc4d382a3007e 0x317415d8a5f057a 0x23020adc1db0f86) (w 0x29420c3c0730262 0x9f432b424793fa 0x11da12cc885074a 0xdcc1cf425d8c9e))))) (q (q (q (q (w 0x9ae58f83a707c2 0x1cb2032ca3500c9 0x25dc088432f8d82 0x14465a411183b6) (w 0x116e0f5864e8783 0xaec15081d30445 0x25f412c42a1857e 0x335c0a942bf912a)) (q (w 0x19ec44a831508df 0x1d2439e89f50d62 0x6945d685fd0d8a 0x7ac47643158242) (w 0x29122a6cd0106f2 0x12541f9857b86ee 0x18160cb879a8c03 0x10da326c52f19a9))) (q (q (w 0x1d44108466792ce 0xf841c7800900c6 0x199c1ac839f0736 0x107422787f509b2) (w 0x166c38346f58fe6 0x14a421b866712e2 0x1c9c0e489528e0f 0xfc42868577041e)) (q (w 0x1c1c1ac839f0736 0x14a437a8b930a9e 0x18a43fd841d0fe6 0x16ac2e087fd0bba) (w 0x22c6b287f10bb6 0x1bd603287ff0ffa 0x1ff2387ca390fe5 0x1d4603287379aca)))) (q (q (q (w 0x8ac13e83090d4d 0x1d1c3fa85a90c36 0x1b04358889512fa 0x25c463d8b3b0c52) (w 0x10dc3fd86eb0dc2 0x12443fe834b0e0e 0x69451080f116d6 0x1ffc09b87e50242)) (q (w 0x1db420e87510fe2 0x1532353c0650dea 0x1bbc237454d89b2 0x1fec68d86ab0cea) (w 0x193c2a687f518f6 0x1a9c1ad8477074a 0x288424a80e101e2 0x10740d28bad16d6))) (q (q (w 0x1d443f887fd0696 0x1f9437a876d0242 0x153603287ff026e 0x1a9e248831d1749) (w 0x350c3708895111a 0x107431685d70b52 0x335c12c86c291af 0x1c040a98bb11556)) (q (w 0x1ac433d889512fa 0x107437586e111ea 0x1b1c18a48e98242 0x2fd43fd88e9086e) (w 0x1fcc07080f1092a 0x15345108bad16d6 0x1fc446b87e7034a 0x1bd43b681210ea2)))))) (q (q (q (q (q (w 0x1ff41a5841d0ffe 0x4de09b80650fca 0x4dc18ac8df0ff9 0x1d1c2fb406580ca) (w 0x10dc33389710b36 0x1cea09bc53306b6 0x2c04541454d8812 0x14ec1b284f48ccf)) (q (w 0x7a624e81e88deb 0x35223a8c4b915f5 0x65451048d78646 0x197e32f89c891d3) (w 0x14a4032841d0f4e 0x3ec69748ed90fe 0x115c26c805101ce 0x1cbc39482cd0562))) (q (q (w 0x1d143588661112a 0x107452887490e7a 0x125a477c2950a52 0xf5622b888d07aa) (w 0x125e477859b10ad 0x1d1444a872907a9 0xd6c2fe841d0e7a 0x14a447785e3092e)) (q (w 0x21ac31788ec87ab 0x36c32844979106 0xe7c1f0838e91db 0x23d421c48ef8736) (w 0x125e315849692cf 0x13d24b6c0610db1 0x7741b682130b16 0x9944de499b8106)))) (q (q (q (w 0x2c3c0c782d703f2 0xc9c2558133035a 0x99430f49a78c5e 0xdb427a49bd831e) (w 0x27bc3c349f983ba 0x19444189a713fb 0x27fe4b08d32934f 0xabc55b830d037d)) (q (w 0x198444d822f0596 0xa5437b86ef0d62 0x1b0433081ba940b 0x1bbc3308d328377) (w 0x16dc4c44a6b8dee 0x2a4e4d987a69313 0x269c57dc80f052a 0x125a4d3c0651106))) (q (q (w 0x1e9a24bc9a71472 0x139c2fe49a781f2 0x226c50082af1603 0x972587c29512c2) (w 0xb3422b888d00a2 0x3ec58786ab0dde 0x203c14a865101ce 0x20dc20e81170266)) (q (w 0x2bd25a4c9ef0f0e 0x184c2de8cbd0862 0x20e415382d70c1e 0x31bc10984dd03aa) (w 0x1e8c142808b0642 0x69c1fe460f8f86 0x318c26084bd0dbe 0x96413e88850926))))) (q (q (q (q (w 0x9f607d80e7083a 0x223416683d90781 0x12f21e0c41d08ae 0x1b3c23b89d307de) (w 0xf040928c630c9e 0x1c6407380fb04fa 0x194435586ef0e02 0x183c4078295161e)) (q (w 0x174c43581371692 0x20dc155841d0866 0x1e1c19586470ace 0x2194032888313de) (w 0x266c506427d892e 0x31da1f7c9ef0f0e 0x1f0c3d1828503ae 0x9f41f78afb07fb))) (q (q (w 0x220c32389ef0f0e 0x9f624b832b00ca 0x201c42f83d510c5 0xa544d987a487ab) (w 0xf021f7c065101a 0xde43c8860f852a 0x10e423b80e70c9e 0x22544888457111a)) (q (w 0x1d2439e87430d62 0x1c1c32f85fd06ba 0xd2c09b83ef0a52 0x1e721f7c41d00ca) (w 0xfbc40482951366 0x4cc1ea8065022e 0x9f424b81170c52 0x5821eac34b00ca)))) (q (q (q (w 0xf54032808b11da 0xb6c309868887ab 0x23ca1f7c1f9188e 0x69c5bf46df9876) (w 0x125c4f7877a9337 0x1dfa5a6c3d500ca 0x10e45488493000e 0x24443948457111a)) (q (w 0x1cf43a18745112a 0x14a438385fd06b2 0x45c31481430f0a 0x107409b806513de) (w 0x7245d54007858e 0xa0c1f782130efe 0x1d0c3a687110112 0x1e1429485fd1336))) (q (q (w 0x1da400386290f46 0x339a003c06513de 0x494631864f13ea 0x1cbc2f182590c1e) (w 0x1cf433082af09c6 0x14a438385fd0e92 0x39c07d86290f0a 0x1aac37787010e32)) (q (w 0x1dbc14a8b0f0ca2 0x1944f7834b000e 0x27bc3be841d026e 0x9f403283d5169a) (w 0xf84624839e800f 0x1d6c4d2838f04d6 0x22c2ed81610b5e 0x113c219813307de))))))) (q (q (q (q (q (q (w 0x25945eb425984fa 0x259614a83d59392 0x107412c88110f52 0x288212cc00700ca) (w 0x19420e80f3022e 0x219c12c8789034a 0x141a4d2c497000e 0x23c426081e708a2)) (q (w 0x1b8447a897d0e02 0x21cc26c8a210872 0x21b420e89a507de 0x1e240d2806501e6) (w 0x125c003886704b2 0x20440908a2087df 0x19420e80f307de 0x219c12c8789034a))) (q (q (w 0x9f451c8497000e 0x96612a8202800f 0x140213ec213041e 0x27d41d282cd0a5e) (w 0x27fc63186ab0e4e 0x194073829506f2 0x280436385fc87df 0x39c30786ab1136)) (q (w 0x124c24a865101f6 0x124c1f74501911a 0x10745028457111a 0xfbe032865101f6) (w 0x27d44b885e3121d 0xfbc0928c6303de 0x39c20e83f707e6 0x7be032865101f6)))) (q (q (q (w 0xfbe46d849507dd 0x15f43a4832d0375 0x12f423b852f0bfa 0x193c3808727098e) (w 0xa541f7812513fe 0x19432880fb01ce 0x136c64441bb83de 0x2194316881883df)) (q (w 0x21aa1f7c007092e 0x17f4293852913f2 0x10e44b88d610e8e 0x1074099878701e6) (w 0x22ea24bc87f1106 0xe6428783f10a9e 0x135c26c837510e2 0x1cf444a872f08ae))) (q (q (w 0xf0226bc52914a2 0x1d2439e86b1112a 0x14a42fe80e7052a 0xf0415f825e8783) (w 0x107409b852901ce 0x72c679894084bf 0x125444b871309d6 0x10e446589fb0dce)) (q (w 0x166c2f185e504be 0x1c1c09b835909ae 0xa5441b841d0a52 0x324c28f425f80ca) (w 0x97c43589f906da 0x21fc08b8883003a 0x203c3c38a0d0116 0x1c4118631092e))))) (q (q (q (q (w 0x220c4f7806507de 0xd7412f42bf80ca 0x1e2a12fc41d0e0e 0x1e1c41181ab11da) (w 0x1c03282bf1106 0xf064f78882857f 0x9f215fc065057e 0x7be2e081dd03de)) (q (w 0xe6c40d83590e0d 0x225422b837503de 0x1fc69284390dc2 0x4cc098812b0dae) (w 0x2084412841d022e 0x353c47c41ef8ee2 0x58c49381930352 0x1943b881ef0116))) (q (q (w 0xafc314882107de 0xdb469b41ef800e 0x20c68c881b13f2 0x20840a1813d0dae) (w 0x25c43a382bf0c52 0x107400388250872 0x125e306880087df 0x45c22b837507de)) (q (w 0x1b8444a86eb0cc2 0x19420e80f30872 0xafa1f7c00703de 0x198424b83ef0dbe) (w 0x7bc07984390dd6 0x1e0038065083a 0x68c0f7c3fb098d 0x27240cc89d08347)))) (q (q (q (w 0xafc316800687df 0x2bec61f8864800f 0xafe3c380651106 0x104c59c86711881) (w 0x135e2028732892f 0x15f63d1821716b1 0x19420e81371691 0x1244470827c8c1f)) (q (w 0x27e40ee888d0a7a 0x1f0c307886b140a 0x283400e81310116 0x19408b8133101e) (w 0x35a412f886a8c1f 0x194406d860f10fe 0x45c0998a0d101e 0x22c4418065000e))) (q (q (w 0xa9c32c8af48c1f 0x75411f88390b32 0x174c26e821318de 0x1e8c1fe8321050a) (w 0xc8604587c30866 0x203c1fec9650f4d 0xaac20e83210ba7 0xc863078065000e)) (q (w 0xabc4fa84e318e5 0x1cf423b8661097a 0x17f4631864f0e92 0x14a43838701024a) (w 0x1074587825f026e 0x3ec0738295106e 0x140209bc0650ca2 0x97e32880fb140a)))))) (q (q (q (q (q (w 0x33c2271cd030979 0x1254249847704a2 0x1c9c367872309c6 0x318c32786ab0e02) (w 0x97c0928a6b13fe 0x39c07d81370376 0x15f440782950ca2 0x22c307832110fe)) (q (w 0x1c20e8787057e 0x220c41187c3106e 0x4de03283c100ca 0x2bec3c381ab1209) (w 0x129c2b241bb851a 0xa946298619195e 0xc646ab83050a4a 0x1f0c1558349150a))) (q (q (w 0x12ac1408a8284a3 0x6dc6988a85129e 0x1e1c3e182ab10ca 0xfec0ce88f884bf) (w 0x253c14587610f4e 0x1e1c0dd887f04be 0x4dc441800700ca 0x97e20784d48377)) (q (w 0xafe482860d101d 0x25c44e44321851a 0x6cc19087a70d4a 0x314c4074349883a) (w 0x124468643c18922 0x2bc10984bf0476 0x102c2cc40af80ce 0x644120875109c7)))) (q (q (q (w 0x2bc0a681170f46 0x59c1a08a850152 0x203c0bc81730aaa 0x6bc62c87a70ec2) (w 0xaac18e83210326 0x198433d832b0f86 0x1c0461086eb0d0e 0x1074079843911ea)) (q (w 0x1c146834910ca 0x2a603281bb026e 0x306c39985ef1321 0x6cc26884d3078a) (w 0x203a057c31d0956 0x1bac330860d04a2 0x10740d987a71392 0x6ec09b800700ca))) (q (q (w 0x1274399414d8152 0xa2c0d782be84a3 0x198438081a30ec2 0x219421c86eb11ea) (w 0x3cc054887f029a 0x19420e81370376 0x1c2ee40a9800e 0x7c45ce40078152)) (q (w 0x16a45248c531436 0x70c10540a98b5e 0x32bc05441378382 0x232a054c5d90b5e) (w 0xddc662414d8242 0x2e343d341bb86f2 0x174a15fc88d0dde 0xc8620e80650266))))) (q (q (q (q (w 0x1b440b982e10bcd 0xfdc1f986870e5e 0x67c66086eb0dc2 0x1e9c07c89c91722) (w 0x7e4149887109b2 0x20dc20e88f111e6 0x188c43f832100ca 0x17d4475862510ca)) (q (w 0x69c52a42e1800e 0x107417085d28693 0x16e447942e180ca 0x1e8c2a381d709e6) (w 0x21ac2e985c70f86 0x194003832105c2 0x88a0ebc787083a 0xff213cc28304f2))) (q (q (w 0x17d447542e1883a 0x1c31288648643 0x10740a589de8a03 0x1c0eb83210a8f) (w 0x3274555825c8ba7 0x1bac47a86610e02 0x8c50f86ea8bcf 0x2aac23b864f0872)) (q (w 0x259c33a870102aa 0x183e03280f3083a 0x203c307829311e5 0x45c090811b023e) (w 0x694311887f0ba6 0x20dc00383210a02 0x6945ba45d383ae 0x14041f787a68c1f)))) (q (q (q (w 0x19420e81d70ba6 0x14064d3806483af 0xa543d38c9917ad 0x121439945d3901e) (w 0x11f4399465988fa 0x6b450e84d116ae 0x7ac1bc899e8d8f 0x2b04170880e8d9f)) (q (w 0x19424881d7000e 0x1c1e50e88648dbf 0x2192391cb5704a1 0x1e2e003872f90f2) (w 0x1404032841d0ba6 0x174e1398b7a8a03 0x1b7c032841d057d 0x155c6618750857f))) (q (q (w 0x345a36fc5e9179e 0x2e443d348018616 0x15f44c583f11037 0x1c032880f0f46) (w 0x10741fe81d70f86 0x2faa2bec11700ca 0x208c3d1c1ab1a76 0x1c28082bf0afa)) (q (w 0xafe3c381d70f86 0x15f643286c70f0d 0x6b42be87070e45 0x88a2bec8650f0e) (w 0xb742dc82a514e6 0x12441f746c792d6 0x1c20e87a71582 0x203c3c5806503ae)))))))))) (q (q (q (q (w 0x259c35d43ef857e 0x124456047238672 0x2f5c5058c588f17 0x22ee3d38295032e) (w 0xfba46dc1a51441 0xfbe03282bf1176 0x10e437586610c19 0xe3a306c0f3083a)) (q (w 0x29dc62b855f0ab2 0x16641a085970a72 0xfc41fd887f051a 0x272447a8701097e) (w 0xc5c0d787610f4e 0x107422784330aaa 0x1e2c3e182f30326 0x1e9c0cc8a20897f))) (q (q (w 0x140425f880f0242 0xafc07983ef1046 0x1c032841d03ae 0x1e00388df03af) (w 0x131215fc0890425 0x236a280c5771406 0x4842aac0f3083a 0x157e09286ce8ab3)) (q (w 0x17a430c83ed1375 0x98613082da8d9f 0x1f82470cc97086d 0x237c3e187870f46) (w 0x24623d1c5f511d6 0x78427b48ed8116 0x171c602490586da 0x24662b18b70921f)))) (q (q (w 0x1442493c08b12ed 0x249c3b449678ac6 0xdb40ee8c188ed3 0x25de12d8564924f) (w 0x203c25f88cd05e5 0x1e8c46f87c30c1a 0x269646f87e1097f 0x13824ddc37f0a29)) (q (w 0x1e8c2fa84e18242 0xc4416a49d191be 0x277e14f81f91592 0x1f0c4ef89d1101d) (w 0x26943fe87e111be 0x4d2c8df10e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,761166618121920597),(5,116560313385109),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(23,62871669684270893737582734),(27,66800826099900788803485832),(28,98967322140813),(50,6235476935654773530676),(52,10330320810210796642311),(55,10268844167),(60,6752265019837868286089),(61,792726454156796037),(72,30528513261074680861827077),(84,9445854494000854524073),(87,140754133196993),(107,14161494171),(126,15237433991083321770006),(135,8523422699327086198919),(136,1139536611954204808),(138,1040456870329131143),(147,1099008066954502340),(148,51509329287318229683920247373133037572),(150,16980582641),(155,11812544675),(166,3468379745757912309780),(172,9335083925128846000281),(173,76473708774690071015497897),(190,7674638251220450508936),(194,1121523314164293729),(195,123706400776327),(209,1585329197751148561),(221,2150190460839210870385628521054212),(222,1324114369768120326),(223,32040223829836485148057604),(231,1117016414794096793),(232,1315106069726666756),(235,9150346227178059522133),(241,810742502202318980),(242,1026919682631049348),(244,136354543165644),(246,1324087980348203014),(247,1585329197751205905),(256,8523413684433464918150),(257,1035927981531652230),(266,1806001728584532012),(270,77380144857956366622785709),(273,102266259734690),(277,14020966716623856967712),(279,1878069767647412269),(289,138554573168781),(291,940942028867029695485772079172),(292,7261894951168312449307894763348000),(294,841831266974903526344485814276),(296,1117016417612972236),(297,13208337187768711503919),(300,1035927981732978822),(302,2150175607069896720337864199553028),(303,9445818456959310471328),(304,1076464776828543126),(306,131957436235919),(307,1153027619626958993),(309,1026937277165666436),(316,837766848812695697),(318,8486322021958314688646),(323,9445602263832338890897),(332,6247244621162274576897000062631940),(336,73751411787511295856885908),(342,16020111946448388237721612),(349,103366241058964),(351,96768365985937),(354,104465887043734),(368,1116940542048395317),(372,67103426701361150625464455),(374,140752388055195),(375,136901278171188),(377,77380587377132908953485472),(384,138551351550132),(387,1013430876867526816),(392,869299743725289634),(393,106115691282594),(394,16980017204),(399,9002835366218745168020),(400,17249050688),(407,3023169),(408,108864805871769),(413,636364051456599911014700556424),(420,11806425167262682431505),(421,67),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1459212463857246212),(432,1468229558850871302),(441,1026937276964839556),(445,9445818463007362359465),(453,999917328669024391),(454,1040455773166313607),(455,1035945575865442438),(466,15053020595190753755202),(468,923326993851793540),(470,932334193106534532),(472,1135039612551176399),(473,986377388634980484),(474,119860593524899),(480,9445859001998527684662),(487,1035950524204638342),(490,382851051860410397),(493,7305658333200229924999),(499,118211594543254),(503,74959636293042663605313601),(510,1116939442335440949),(528,262468981064678267941168398340),(546,120960574849172),(550,77380587588826834210037908),(557,119989687923298944350830596),(561,118211594215559),(565,1531276106215890964),(567,6937351691901245574968838457573383),(571,119687567288493311217205314),(581,138553499295956),(583,1585320401457127453),(587,9445818456955887550617),(607,633901771793409694667024891957),(619,9150670551779823460556),(622,15436906723),(624,5030485767081526635906695522869273),(625,1153054011597365424),(634,129757741613220),(637,1823994134176776196),(640,279807698323500492044639010848),(642,959350843336884357),(645,869298644079460514),(646,136904701436071),(655,9298240007366002417800),(656,1139542110049312935),(657,13960265861),(658,138000387637410),(662,229261395861589),(667,2271899778577775274351287710793772),(675,9149976920461125296150),(676,1080994217999302828),(677,1135039063399170220),(678,5192923331761572848961158962184401),(682,29319661241965288959975446),(684,29319661241965289094422553),(687,3800421137435417001991),(690,1080995317645164718),(697,12987016794579310878752),(701,255044968012293734397450125334),(702,1153060609471545368),(714,77380587593317786500538530),(723,1896082519909613618),(745,111225344855152483302383633),(751,16980582625),(755,255176816902267637514053134704332550417174685452222470),(768,34155954870289456265691158),(770,1008859097451470873),(772,1153060608667254972),(774,391859900516835353),(775,240188780588241027645629972500),(796,139104933019841),(800,136905574195425),(801,16711950529),(804,1751936540138848260),(805,20737663084),(806,2535581007852476998544656895000622),(807,1787965337157812228),(808,68725181423636),(809,1751958533056086060),(810,1769972931565568044),(811,1842008532686258180),(812,1139547060267884750),(813,229256563433492),(814,1121526064957112516),(815,4612172453921891459101),(816,3547445),(817,1878069769794920477),(819,1153054010657570978),(820,3318029),(821,15089778950056423038980),(822,3547409),(823,815239503753126021),(824,9445746390018014355616),(827,3449113),(828,3514649),(829,3547417),(831,3318043),(832,3416349),(833,16019595419598276392026124),(834,3514653),(835,3547421),(836,130857387319462),(837,3252517),(839,14352044320389790793794),(840,7859209291242790887558),(841,1783483730447679532),(842,14794766178158820032578),(843,1819512527466643500),(844,1842030525603495980),(848,1153054011731583152),(849,2398292919958219440148),(851,137455665160287),(852,124825649627337670324174870),(854,3449143),(856,3547447),(858,3350847),(859,92368775725188),(864,3547457),(865,262474119257666047147430658054),(866,563009333559427104),(867,72846303851796762539081878),(869,3318087),(870,3318111),(871,140754468593854),(872,14942340130748496445506),(873,954843394345042004),(874,14610298737421724516418),(875,864771401797632064),(876,1134987379439861884),(877,1080944183911415920),(878,277330608654923736974124138512),(879,1153060609472733415),(881,1441187618107924505),(882,77378373754332164943773841),(884,9445818455308029493410),(886,1531271707766267929),(888,3449175),(890,132506520756388),(892,604181237950603219490953248902),(893,1035908187637710950),(894,684627416702812184),(899,9445872512798215635040),(900,810728206269186100),(903,136901278072884),(904,3449189),(905,3481957),(907,37783433377478384785596454),(909,3481959),(911,132506655146150),(912,125908377272456),(913,3136315823437417545748),(916,3481969),(917,87971199107205),(919,139104865411168),(920,1085493419378909320),(921,136354073264332),(922,37782068102212808392048669),(923,15100969012),(924,9445818464106740195533),(925,633901773896676373164203933900),(927,194072191344660),(928,140753462124734),(933,9187582035080807628852),(935,88520953921552),(936,16644825292),(939,136903559659604),(941,1026937276561793160),(943,15973728443),(947,2398355982999265525792),(948,11342733336),(953,9150409318808891129956),(954,138001595670676),(961,981897982155882520),(965,140754468397151),(967,4169401045560502517777),(977,139101173448728),(982,139104932864213),(985,1031423831812767891),(986,16980582613),(987,824256599887724694),(989,959359089875525766),(990,959366238378991749),(992,1153045214430617760),(994,139104194404535),(995,9335133490567028842706),(1000,1085494518957400233),(1013,77380513720764852942020770),(1020,1157559808838525078),(1024,14905446628856175190060),(1033,1153039715060170912),(1037,74956979876317210679451701),(1043,1153045214430625999),(1044,2398315447853504561184),(1045,92919471218836),(1046,9445858997602965242062),(1047,108207346853236357722587203),(1048,9445858998152183775394),(1050,1139536614974136489),(1052,136349240836228),(1053,127008022667411),(1054,1747442840008957956),(1060,436900845263912992),(1067,4612194982366664212548),(1082,1080983771162443888),(1084,16980385975),(1086,28317776302989068642130713966038496449290116964356),(1090,12618036870511105556559),(1091,27985420410),(1092,2892057),(1093,154487894032416),(1094,1540282755446382614),(1095,1878069770868924493),(1096,3416421),(1097,118211594543302),(1098,3383639),(1099,3383607),(1100,2547993),(1101,3416445),(1102,23690453100),(1103,4612235516962065334352),(1104,4612235516962065334304),(1105,10330568524683647590420),(1106,140753462083795),(1107,26297162157928485549711380),(1108,15237433991081979469849),(1109,139104932954332),(1110,1153060608667254997),(1111,186922815889428),(1112,14430126233),(1113,123709488226454),(1114,1098995421160833157),(1115,117112082702469),(1116,138003004956805),(1117,74956610932417540439580697),(1118,1387137825643929625),(1119,16443154556),(1120,123705327009928),(1121,106113140965512),(1122,13208945174268498190406),(1123,2892061),(1124,1139544860908855484),(1125,423386199433068564),(1126,136350247157824),(1127,1391629878989848588),(1128,21542969452),(1129,141303955292224),(1130,32040039506532928642973762),(1131,1085472525436395682),(1132,140753663410351),(1133,29319587441478193360584724),(1134,17181909205),(1135,2072825),(1136,102767882208768708227801170),(1137,20737663098),(1138,16712081633),(1139,3579091732649453420576),(1140,25692699063457092894621713),(1141,17247993920),(1142,869294245496037529),(1143,1035945575193837702),(1144,12282282134),(1145,12282380438),(1146,3416405),(1147,2892117),(1148,29319661241973535297241117),(1149,3579091736498885148704),(1150,1040455772025577641),(1151,1040455773166428329),(1152,127008761372838),(1153,3514721),(1154,1099004218327867525),(1155,2398355981899552555040),(1156,563017030140936224),(1157,7084351412871190749207),(1158,127008023134358),(1159,1139543212245663908),(1160,3449173),(1161,25692699239101327122530316),(1162,123709488251030),(1163,139102516822221),(1164,1139537712271311023),(1165,127008694296791),(1166,1153060609204256956),(1167,12282405014),(1168,122060220317831),(1169,1761415),(1170,123709487759495),(1171,1099005318040723589),(1172,68725181407252),(1173,26296534932601183815335961),(1174,9445872513898734166197),(1175,869296994543542434),(1176,120960574922900),(1177,1153054010859290784),(1178,1432179319677280302),(1179,756688860037677108),(1180,16376037428),(1181,16711122996),(1182,1116976830227316788),(1183,16980549716),(1184,262470492037476332793191841836),(1185,72845971841933581833568418),(1186,16980549684),(1187,1098995419684708499),(1188,9335137990867785523362),(1189,968383332164452484),(1190,16980582593),(1191,140750441808025),(1192,855784545856987271),(1193,15385147569556574478372),(1194,123708011364494),(1195,105015844110498),(1196,104465886789779),(1197,1098981675453816980),(1198,13758939272),(1199,3136252754899148914708),(1200,3416373),(1201,154484940881940),(1202,382851051994652701),(1203,127008761045158),(1204,855784546259771542),(1205,105015642783906),(1206,9298055312498387615868),(1207,3579051200253008281620),(1208,3514709),(1209,7121294493398921978018),(1210,1085473624411111560),(1211,1080995317645164721),(1212,1031448024155627655),(1213,123709488152726),(1214,3383655),(1215,116010759012502),(1216,1139534415481462938),(1217,9445872500154973159629),(1218,132506252345497),(1219,125909249728676),(1220,76171329727819427079618756),(1221,9445872508950126370985),(1222,1085473624411127944),(1223,4612235486722340921369),(1224,140754267414721),(1225,9003029042996780351666),(1226,2040021),(1227,176475173437460),(1228,720660063086346385),(1229,4169450606599229415441),(1230,12986944728737794727953),(1231,26297162157928486757777430),(1232,1157562007659642944),(1233,4612235510912603635741),(1234,77380587377088373229002816),(1235,136345146531861),(1236,9003029041896664555698),(1237,563017027187785764),(1238,1531393203801333780),(1239,140754468847838),(1240,1396149973036736550),(1241,562996686222671901),(1242,9445818439364976591008),(1243,1585320400316006417),(1244,1139514621721690274),(1245,130857387548838),(1246,75566719199019676841803926),(1247,563017030140821536),(1248,74962403673992326500507782),(1249,169328482099236),(1250,12282380441),(1251,15237573608719084118071),(1252,1531270608053510173),(1253,17181909173),(1254,4612194984565418491921),(1255,436900845264027680),(1257,1540282755446382662),(1258,2398355981899552522260),(1259,3456759802610970293228846808983953707041439748),(1260,1531271707766464537),(1261,1153054011731607725),(1262,188572754493472),(1264,4612235516959917588512),(1265,4612235516959917473824),(1266,98961750958101),(1267,17181909221),(1268,1071983720276615343),(1269,1711554783766814740),(1270,169882935795732),(1271,68725181423641),(1272,1098981675453816996),(1273,1040433780048076967),(1274,123314603042287727034376258),(1275,810740300292726809),(1278,1116976278860898357),(1280,229256563695684),(1283,1153045214430601376),(1284,1157562008733712484),(1285,2531609),(1286,136349710737540),(1287,11363577184513824161817),(1288,1031448573777313925),(1289,105559626096665),(1290,215427259534881771005071794196),(1291,1585320401456832537),(1292,137454927200439),(1293,1153056210754740407),(1294,1153060607928934560),(1296,3136315805293932101652),(1297,9445746381770133438626),(1298,15973703870),(1299,1445673074249859080),(1300,1153045214095081632),(1301,3210116292387652419604),(1302,1955580069388444942356),(1303,140754468847806),(1304,13154451537),(1305,229251731570708),(1306,2039989),(1307,1396161517908705302),(1308,2040037),(1309,959382182505652377),(1310,1540278906014556182),(1311,2398292919958219440136),(1312,134702926586006),(1313,10330415389651463372805),(1314,29319919505397767626555414),(1315,9224471039422963835027),(1316,106115154460838),(1317,235303877386260),(1318,999887088206897294),(1319,186926976639058),(1320,1711436586065731685),(1321,122060220833942),(1323,436893148682518560),(1324,9445872513900143747260),(1325,127008760733831),(1326,111225344864159682825683021),(1327,124807187701924),(1328,1139547059596730551),(1329,124806717800596),(1330,1153054011731746992),(1331,62870636617056572025143429),(1332,1153054011597529264),(1334,131403921899695),(1335,106115154485398),(1336,13208364209916567396390),(1337,1085494518957334694),(1338,132506252263560),(1339,1139516821281816738),(1340,116558434312327),(1341,104465887043719),(1342,1139534415078768788),(1343,1099010815599329485),(1344,1396149973036507155),(1345,1153043562075881634),(1346,138551150149807),(1347,106115154362518),(1348,12282405017),(1349,9445818439364506919072),(1350,1139543211775533218),(1351,136354408882380),(1353,1116961432769306674),(1354,16980304065),(1355,14430126278),(1356,936862535100989575),(1357,77380587633871627382005948),(1358,14430126287),(1359,9445872512798752882876),(1360,1139547059596730549),(1361,119860593524904),(1362,14942159953224739758086),(1363,7674638256168252833925),(1364,139103120662711),(1365,1585329197751574560),(1366,16980361409),(1367,15101255815),(1368,25503432811),(1369,25502392427),(1370,118211393142934),(1371,25502392379),(1372,136353871487108),(1373,1711537191580508196),(1374,127008492937429),(1375,139104396099806),(1376,140754468716727),(1377,13208337187768711176199),(1378,1153054011261845680),(1379,13134568226422474448964),(1380,9334921796642577686697),(1381,1121517267924459668),(1382,130857387704535),(1383,132506655146199),(1384,114861087508179586827198532),(1385,108312969494662),(1386,623997346814183088106639982782),(1387,33852911673054519103692804),(1388,76171329655755785862004884),(1389,1153060609002840271),(1390,138553499295951),(1391,8043748802220791185540),(1392,1085494518957400239),(1393,139104395632813),(1394,1801474489457229870),(1395,130857119236286),(1396,118211594346631),(1397,1117025213169180807),(1398,186923084324932),(1399,2398355970353002627092),(1400,1139548711078707404),(1401,127008023117960),(1402,136355616866513),(1403,563012080190726176),(1404,193520556695584),(1406,127008492609705),(1407,2941239),(1408,1711436584656085029),(1409,14429905077),(1410,111225787599528250737033264),(1411,1085473625552068770),(1412,134153036538019),(1413,29319919473846178935898120),(1414,8523395679381877997718),(1416,2398355982999064150038),(1417,4868370109736605151514842136494226),(1418,118211795656837),(1419,114362967720069),(1420,13758505093),(1421,208915598770267),(1422,16644120592),(1423,1026937276561686660),(1424,237501021814816),(1425,132504439890055),(1426,1026937277233332422),(1427,9002970490152766840979),(1428,3579091735399373209620),(1429,169334790578229),(1430,9445872508401847353550),(1431,936857587298787463),(1432,2109625644049759195788039638269977),(1433,122060220588167),(1434,8523395679379461947524),(1435,1153060609002741965),(1437,16712106225),(1438,633901773896676362166604251298),(1439,11437445232199360462895),(1440,11437445226701466550279),(1441,92919873732657),(1442,7674638256168252850309),(1443,1441187617906565137),(1445,120410953367750),(1447,1531279404347629573),(1449,136905171460322),(1450,1153045214564835488),(1451,140752589545632),(1453,16712106209),(1454,1121513419298078868),(1455,99516540985477),(1456,76473782561672966145056988),(1457,1139534415078654100),(1458,9445872513900143747292),(1459,119859452272786),(1460,16711852225),(1461,3579091736498884837398),(1462,563003286044172320),(1463,37782510954692559136620573),(1465,968373436425642131),(1466,28412966877236173258014740),(1467,81304430810679363213336642),(1468,2040049),(1469,111225344855152483302244369),(1470,7785255666367503343748),(1472,87971198992519),(1473,1031445275242807444),(1474,4612122919274128080918),(1475,132504104599705),(1476,1031432078955454612),(1479,9003096601389706944685),(1481,1121527164602957921),(1482,1099008066954502308),(1483,1121526065091354820),(1484,118211795796118),(1485,959366237707739270),(1487,1008927827197329615),(1488,127008023118020),(1489,125908847091925),(1491,125908847075538),(1492,9445872506202488479932),(1493,13134590746619634556964),(1494,436899197472735254),(1495,1153054010859307168),(1496,12617964804669589348377),(1497,9224471042172816867506),(1498,169328482099220),(1499,1098999269653364869),(1500,1121517267790217349),(1501,1585320400517308441),(1502,10330415389651731947542),(1503,10330613566177009647636),(1504,1531270607113789465),(1505,1153054010657718447),(1506,9445732859425439613078),(1507,1153054010859307228),(1508,1013431976714305681),(1509,15503999183),(1511,1153058959735447774),(1512,14430150809),(1513,1153054010859184318),(1514,125908377288852),(1515,1387155418031472669),(1516,1067452079008948356),(1517,140753462108350),(1518,127008023019656),(1519,140753663287486),(1520,134152566628500),(1521,1787984030600568836),(1522,127008962683044),(1523,129757741752484),(1524,257522057164172478927826354196),(1526,84122707067025),(1527,761192459732680849),(1528,1098995421161300116),(1529,127008023093384),(1530,16712081637),(1531,13208945174268498165830),(1532,1013427027905642644),(1533,140752589553809),(1534,122060220809351),(1535,122060220833927),(1536,1040455773166420136),(1537,999917328870719623),(1539,139102651064525),(1540,7121289985950399873177),(1541,1098998719897100436),(1542,1441187619047448601),(1543,761196308224704647),(1544,125908376780947),(1545,125908847075476),(1546,1153045214430683344),(1547,77380144857966262831538351),(1548,1099005318040944804),(1550,9445872510601273245907),(1551,130857387614374),(1552,140753663287472),(1553,127007553347720),(1554,1441205211435089949),(1555,1004416529646256264),(1557,14698602646),(1558,122060489285782),(1559,1099008066820137156),(1560,8449559153044570308740),(1561,132506252247176),(1562,1040432130579267720),(1563,125908376821907),(1564,87971199107207),(1569,116011228913814),(1570,1139534415078768836),(1572,108312164221061),(1573,169336803598356),(1574,1031424932129833108),(1575,136349240860804),(1576,92919471218838),(1577,1153058958460068023),(1578,1031424932129874068),(1581,981901280825409620),(1583,1076486769141743812),(1584,123709488111778),(1586,139103322136766),(1587,123709689569415),(1588,9224444015624163000482),(1590,14698602694),(1592,1040435979809603753),(1594,824256599686324359),(1597,16712081639),(1598,132506655170775),(1599,1098994319703179412),(1600,125908511531156),(1601,139104396042430),(1602,16711688373),(1603,8523409194030191624345),(1606,10330307299411780313096),(1607,134706148204710),(1608,792728653515522181),(1610,136905372786914),(1613,9445872508951267483824),(1614,11363649242107861958661),(1615,139104194666718),(1616,140754267390135),(1617,12617996332616565071891),(1618,1396163716931960851),(1619,137454457438383),(1621,1121523313090568342),(1622,215421516141055859897210675204),(1624,122060220457095),(1625,122060220211335),(1626,30830486412040401280090116),(1627,123615875086332472095555588),(1628,1022438075987951764),(1629,30830043577577798159613956),(1630,1085498366040055973),(1631,2435051291319650533380),(1632,29319808824936074953621524),(1634,262470492037476332790507159556),(1635,122060220588179),(1636,96768366002309),(1637,1031423832416788613),(1638,106113677393944),(1639,120960574496901),(1640,11437373172956055117849),(1641,87971199082632),(1643,103374594950219900188172295),(1644,12617996332616565317651),(1645,7342691439533838475398),(1646,1139534415213011077),(1647,134702926586022),(1648,824256599484260375),(1649,11806353092076257017881),(1650,18777597050402363529304283675741339692),(1652,15089828501747556081668),(1653,208915598770235),(1654,1441205211435089945),(1655,7674638256168252801037),(1658,13208422760010325221414),(1659,119989097627488584571437060),(1660,1950287892530503709),(1661,119989023840511190087385094),(1662,869287647083937940),(1663,139103322226878),(1664,8296352310013454361379438493581316),(1666,92364681191445),(1667,1387164214124453908),(1668,1040455772025577607),(1671,1139543212245418148),(1672,981897982156111924),(1673,104465886945415),(1674,56826646992936343495517341979530248214),(1677,229256563925093),(1679,12282380454),(1683,869299744128016546),(1684,1153054010858930351),(1690,824253301151514777),(1692,77378373736312819101745312),(1695,13134550211474074664996),(1699,12282380311),(1700,1085469776657326242),(1701,1031427681043259561),(1704,77380587633869975966884002),(1705,9002857885317668905129),(1706,1387164214124494893),(1709,6863013048721104756898),(1710,8449478080004202184840),(1712,136351724003460),(1713,136349643087893),(1714,2040033),(1715,623994323798500117755466940549),(1719,16711606425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29dc17d83131231 0x269631389a49233 0xc424e8c0f30299 0x138440749df9592) (w 0x21fc146834113be 0x1ff40ad886b0a2e 0x1e8c2fa84bf128a 0x21dc3f081d70f86)) (q (w 0x56e4d2832111be 0x25a40c9811716e9 0x1f0c4e8880f05e6 0xbcc30683c085e7) (w 0x29dc17d85e90626 0x1ff43d189e50f86 0x56c3f088df05f2 0x4da0adc32111be))) (q (q (w 0x15041bd42f3851a 0x88c4f9896685f7 0x43e03b810e8643 0x56e46f815b1045) (w 0x2b8430485410445 0xdee30385b10bda 0x2b021e0c3230445 0xc8c4ab44bf8ea2)) (q (w 0x13862b28a2e8647 0x58a2a0c3ff104d 0x107439145ed8266 0x1c8e2588aa28c13) (w 0x13823d1c3c70e75 0x1e8c30144e18d9e 0x209e14a8bd68f47 0x203a4abc55119c9)))) (q (q (q (w 0x56c2be88791176 0x134243cc8650c4a 0x69c473425184a2 0x239e46f87e09177) (w 0x332a3dec29f0f79 0x189456d4967853e 0x2646319899092d3 0x2f224d2c63b1935)) (q (w 0x173c48241b5836a 0x10861a78420920b 0x32d24e8c4b71519 0x188c2ca49df869a) (w 0x2a631680a88b2b 0xc7a150cb090541 0x174437c431f97c2 0x27962528c868df3))) (q (q (w 0xba2361c34d0d85 0x146432642e98022 0x6ee1a681ba8c9b 0x255a057c633015d) (w 0x108c660451b8a36 0x7160e2894292af 0x175a174c3af05d1 0x6b45ab46378c6e)) (q (w 0x27ce47287d69287 0x180a4fcc06f0831 0x102c29f8c5f0792 0x1b7c19384bf145e) (w 0x203c22785e90c46 0x1b7e46f815b0ab2 0x22bc16c82930bcd 0x288408b811b023e))))) (q (q (q (q (w 0x206a2f3c1a5083a 0x1b7c43f86090aea 0x56c43b81a507de 0x351c307460991be) (w 0x156440786230f16 0x237c30485af02b6 0x45c2f38b748c1f 0x145c43881f905b2)) (q (w 0xfbc41b860f10fe 0x21dc2ac880f034a 0x171c43585af02b6 0x1e1c43288df0c12) (w 0x12ec43c45c791be 0x237c3fe88e70b8e 0x179e2da82dc8b8f 0x145c109828510fd))) (q (q (w 0x21c40e4886b00fe 0x7e415a88351072 0x254414985b9054e 0x34d447988f10cc2) (w 0x1e9c4e486eb064e 0xfbc3fe87c3083a 0x239c46f887702b6 0x18722e3c5c70266)) (q (w 0xff43fe460991ae 0x107446f85c7101e 0x171e0cb87a687fb 0xffc007460f8f0e) (w 0x2bfc28346df8812 0x20d6090857c9037 0x188c2f487511061 0x1f0c3f0859515c6)))) (q (q (q (w 0x237c1fe887f0b2b 0x21e654d891c9063 0x20d643286251069 0x354a46bc197029d) (w 0xb54192896b1372 0x1dcc28b887103f2 0x172c3e185f5053e 0x7ec1c383da8ee7)) (q (w 0x4141fd88390ec2 0x26e415084c701fe 0x124447a8afd0e02 0x67c4388b290872) (w 0x56443587a70a2e 0x48441a87870116 0x172c3e1841d022e 0x56c1f78773101e))) (q (q (w 0xf6e46f83fd10ee 0x1dce41888e71196 0x20d620e88db0f0d 0x2aac41c80450d85) (w 0x1c0407f810508ae 0x23d44dc82a1112a 0x21c421c8ca70dc2 0x21ac3d38517033e)) (q (w 0x1f0c20e883502b2 0x21dc1f785e90b96 0x20c447383db07fa 0x124c24a849102b6) (w 0x15f2022c8df0ee6 0x239c1ed815b0a8e 0x11443286251062 0x1f04128404591be)))))) (q (q (q (q (q (w 0x5645ab865882b3 0x94643286250e0e 0xf6e0cf81a50ec9 0x48459885a3133d) (w 0xff6682876a87df 0x18722a3c1a70f1d 0x1644244825708e2 0x15745b285391aa2)) (q (w 0x188c2f48a591372 0x225433b846e8913 0x1ae435e857d912e 0xdb403b83508b23) (w 0x168e5c487b30222 0x237c02289a70ff9 0x1c1c46f85948e0f 0x9c413686988b2b))) (q (q (w 0x9cc03680b48ee7 0x1d8433283f307ba 0x2fbc32489df0cda 0x23ec08b804f0e16) (w 0x1b641b8b6b0982 0x124465389b90541 0x3940cf85e900da 0x1e9c6b180ed01ee)) (q (w 0x168c435851710e2 0x1c1c2e5859510fe 0x1f0c02280db083a 0x21dc47381d702b6) (w 0x239c0e788df10ca 0x237c38380451ac6 0x26e42ae858e808b 0x188c2448a590826)))) (q (q (q (w 0x1342036c5390bd2 0xb5a05ac47d093e 0xb940c640f78b72 0x320c17d896a82b7) (w 0x87419041cf8c46 0x5b423c41d79a92 0x73c0e387d0843b 0x70c0e3871e839f)) (q (w 0x6400783568543 0x15341cf42e5802a 0x16e4152832085f7 0xc860fc896b05aa) (w 0x11449f85d50fc1 0x122638584c087bb 0x341c15b81cd0531 0xf7431087e08a9b))) (q (q (w 0x16562f5873a87bb 0x53a2d1c3190d9d 0x19a434b45d59112 0x1c1e48c88c88cdb) (w 0xdc4508803d0889 0x233450e81588f1f 0x120c41188650c7e 0x158430f415990ca)) (q (w 0x1f06051818e8f67 0x1f4623e848518b5 0x2132418c04b13bd 0x1eca41ac04511be) (w 0x312c16e47b3864e 0x22260fc8117064e 0x9b4464c21515c9 0x1a8c5778297044e))))) (q (q (q (q (w 0x69443b82b1056e 0x208c44481cf10fe 0x73e1ee8835132a 0x222623f84870e65) (w 0x130212bc2570445 0x1e2c2ec8823034a 0x1eca2ecc045127e 0x17fc44484c10922)) (q (w 0x8fc11c820c8bff 0x8ec106478b83f2 0x88c3c5860b046a 0x17a416c8ca7054a) (w 0x45c2ff84890922 0x6940aa814f00ce 0x17644ca87c31046 0x1a9433086791206))) (q (q (w 0x7e4022893f039e 0x21920e7c3dd106a 0x24e441a81cf132a 0x200a0e7c045127e) (w 0x203c022820d932a 0x245c39941cf839e 0xbfa11dc5b30bd6 0x9044b582dd054a)) (q (w 0x150411d86070c06 0x120c31b87c303f2 0x26942028af085ff 0x904142898b0c06) (w 0x1f0c0fc837b0d8e 0x6045e3437b8c6e 0x2134241837b1266 0xdee022893f0c6e)))) (q (q (q (w 0xdac493808305f5 0xbfc2a08d610476 0x21341bd84830c6e 0x1894022893f0c6e) (w 0x203c3d688028477 0xf7402281cf0476 0xa944978cc8839f 0xc5c54382d51ac2)) (q (w 0x24fc31c87c303f2 0x18e4407423b808a 0x11449f81cf0476 0x338419941cf87ba) (w 0x8ee625819711ae 0x23f217dc4830f2d 0x13b217fc35706a6 0x16cc5b0437b804a))) (q (q (w 0x1e1a1eec53f122e 0x1140e78777132a 0x122620a839e839f 0x1e6a276c31d0d9d) (w 0x17660908bbf11ae 0x17fe15b82270671 0x133c1cf836303d1 0xbec4268761082a)) (q (w 0x235c02285d90bbe 0x6840c9815100ce 0x258c0e78121029e 0x175a17dc1cf052a) (w 0x17d417d882311d6 0x1e9a17dc045127e 0x226466845d98332 0x1b3c0cc8309029e))))))) (q (q (q (q (q (q (w 0x1e9c241888910ca 0x1f0c42688eb0e0e 0x17d417d832b0c72 0x73c022893f0242) (w 0x28743c141cf862a 0x177e0e7878685f7 0x177c02287b50eed 0x304c22641cf839e)) (q (w 0x3ac3d3444d8906 0xd420e7c1cf0bbf 0xdbc1da80150032 0xd3c229437186e2) (w 0x73c3fe434f869a 0x125441841cf91be 0x2862305c45508ae 0xd405e46378a9e))) (q (q (w 0x108c22a46398076 0x1b3e2128cd88d8f 0x1ddc3da81cf0f0d 0x1d4a383c1cf008a) (w 0xf9400a478384e6 0x30bc5ea478b8786 0x1eb62e4853906d2 0x110a3d9c0f51939)) (q (w 0x1ed62e4847f0852 0x2ed2418c02703a1 0x22660a788359416 0x26323b4c7690f55) (w 0x3ac51648db8116 0xa5409088e78332 0x245e0e982bc91fb 0x541aa810d0895)))) (q (q (q (w 0xdc41da8019001e 0x2cf2225c5c90a8a 0x2efa2a2c5e90652 0x246614a80eb12c6) (w 0x267c16685a11035 0x110a1f7c3ef0b4a 0x12745e7481b8b66 0x249e25c88d8923b)) (q (w 0x2262497c31d17bd 0x120c2a049398242 0xfbe09083ee8a83 0x2ea24a8c0c90219) (w 0x16d417c89170a92 0x15262e484830e76 0xdc42258c1d1889 0xd5248bc4830b92))) (q (q (w 0x6dc24b4963876a 0x2f7c49383c0892f 0x1c8e25c87228783 0xda017c0a3005d) (w 0x67c3c649278146 0x3060d780c09317 0xe7a4cfc1991145 0x206c30349a5810e)) (q (w 0x2c243d746078b92 0xccc13888009037 0x1b3c65b49a78672 0x109422b434f869e) (w 0x1b0a367cce90cae 0x13e2298455009e 0xafa27cc5b709f1 0x1b444d342bf8516))))) (q (q (q (q (w 0x27fe0918cf693f7 0x27ea201c4031845 0x4845de4a039556 0x1b2e365868c940b) (w 0xdea50fc3690731 0x8ea1bdca43039a 0x71c4c3423b81d6 0x17241ee4a2f8382)) (q (w 0x151463243dd8906 0x1641ca45458c4a 0x6cc4994a55873e 0xbe41b1860694b3) (w 0x152631f84830a92 0x1a4c27d89ff1681 0x3a535c30b1002 0x1162543c4010816))) (q (q (w 0x328a546c11f06f2 0x2a944d34a91884a 0x1aa254dc19711ae 0xde43544ac98376) (w 0x11bc54d46a9823e 0x18d431e88229537 0x9d4329869a8c7b 0x1a6e1f485648ca7)) (q (w 0x141256dc4a308bd 0x18b42ee45058102 0x2b96213845e95c3 0xd42578c5ad08bd) (w 0x26544234afb8a46 0x2bfe079814e95fb 0x2c1a584c8df109d 0x2a2c4da8a2305e2)))) (q (q (q (w 0x288e3128b2c936b 0x17ac2098ba70f45 0x5ec6164a8b88fa 0x260623e84d11302) (w 0x213449f84291515 0x1144c0885a9517 0x260623e84cd1516 0x1e8a197c32f0af1)) (q (w 0x11f42df841313ce 0x11f426689810bd6 0x19b633680969303 0x2a2e42d8045127d) (w 0x117a583c49d18a5 0x43453e4b0f86fa 0x2c3a53ec42719ba 0x12845aa4b0f8942))) (q (q (w 0x2ce650e8aa31663 0x2ce45a4c49b1301 0x2b7c19881b70c7e 0x5400c83b506a2) (w 0x2cc45a48a1d001e 0x10fa50ec63f036e 0x19ec0788155004a 0x2ce638088f50e16)) (q (w 0xe262b083890a1d 0x860a98021029d 0x7ae0f5837907dd 0x19dc54080210cad) (w 0xfbe35c86bd112e 0x54c4db80491989 0x2a0416784950042 0x225c45486771206)))))) (q (q (q (q (q (w 0xccc35c86bd0d7e 0x33fa167c121175a 0x11c12648a98946 0x9365a7814f02aa) (w 0x2a062d785bb17e1 0x10e402380250841 0x10860a78155087e 0x2d361a9835508bd)) (q (w 0x147a52ec3f714b9 0x71c2894035806a 0x71e3dc83830386 0x1ee625984ad1a21) (w 0x20ec1ca846315f5 0x2f6432e4afb8706 0x327a32ec5c109ee 0x3ec0944b518946))) (q (q (w 0x33ea094c29501ce 0x12045034b5581ce 0xbe42e5881a940f 0x5c41c45cb8f5e) (w 0xa4240dc013001a 0x4de10781370112 0x4da2e5c5cb0f61 0x87c0e181c10432)) (q (w 0x5c35b85670656 0x1ec209bc013001a 0x4de40d813715c2 0x134210cc1b31451) (w 0x68419c421f88f6 0x11ec1da47b184e6 0x105418343b58902 0xd541a98a96860f)))) (q (q (q (w 0x3c427d481b826e 0xd441cd40e181c2 0x174422140f186a6 0x2a5e2ce8a509453) (w 0x20e25abc11b197d 0x22420c4b598b86 0x4325b0c3950736 0xd4c1a884490662)) (q (w 0x2d6435b82ab06aa 0x6845134331826e 0x6c36b80f30f62 0x22c04486430dfa) (w 0x1ccc1cd8b6100ce 0x159c35b83310da6 0xeb41d9835306a2 0x1c2200dc1370752))) (q (q (w 0x6e41c801b146a 0xba2198c5af18e9 0x2ff2174c4a9035a 0x126c5fe46d78942) (w 0x17c40eb850e944f 0x2f3c2ab85b10bde 0x167422b41d78c5e 0x85c18d830296b3)) (q (w 0x18944c0430385c6 0x2d96206839896c3 0x29225b8c1070891 0x2dd614f8a6f00be) (w 0x92626c82530491 0x94e43a800f0035 0x21d62048c670032 0xad64f689290569))))) (q (q (q (q (w 0x27b64b0889b1575 0x54a55dc3691861 0x282e09089c31416 0x200255dcabb17a9) (w 0x167c5284b7f84de 0x1c4c3308745055e 0x1c562948bab0e2a 0x2d72528c42716b9)) (q (w 0x2d762138041007a 0x11925c4cc2708c9 0x2c9a5c5c3e907da 0x120412f4b278ba2) (w 0x2e3607582b684bf 0x17f2593c42b164d 0x1a413a45318a62 0x195427d869d023e))) (q (q (w 0xce4199824b0d2e 0x9d60cd833880d3 0x306232ac49b1859 0x118c13e469d8b82) (w 0xdac5b84463841e 0x10ac081844696e3 0x33e43804b918ba2 0x3341a94b9d8e16)) (q (w 0x18bc5624ba5807a 0x138e2a184e2958b 0x10625d4c0890ea9 0xdf400743e387c6) (w 0x2ea41cf4adf95be 0xdbe1b78bf89753 0x1f225d5c59f1621 0x98c1114b439686)))) (q (q (q (w 0x2e2c0bf84d2977b 0xc5618a87fe9717 0x2cd40a2813f1699 0x2d36004810c966b) (w 0x16a41be83831059 0x18ac2518b5b15e2 0x165c1208bbc9793 0x1ea5dec2e30b32)) (q (w 0xf2c01a407b8516 0xd60ee84f309ee 0x14a4563c517158d 0x2f6620e8b28979b) (w 0x25de30c89770681 0x23523a0c7411725 0x2b843fe4be187e6 0x2fbe2d585da97d7))) (q (q (w 0x14ec0934bf99726 0x14ee2ea84c6824f 0x30b22eac631179d 0x22944494c05826a) (w 0x1cde39b87f09127 0x224e1f283e11125 0xc82167c1a5059d 0x7e461a82110466)) (q (w 0x265424543218f5e 0xc5439b84bb0bea 0x30143b647378ffa 0x2d0c19b48a5834a) (w 0x79c2a7861f0612 0x267219bc5070a06 0x2b0c5a0499d87f6 0x2d0609f87089587)))))))) (q (q (q (q (q (q (q (w 0x119a5a1c1351185 0x1192168c5bb05a2 0x1d41cb4c1395be 0x2fee20a8bfa9833) (w 0x2df2511c4a31445 0x12cc55f40818102 0x3241a94abf8ab6 0x2df65728bff14a6)) (q (w 0x97a5a0c1451681 0x445a64c1b8c8a 0x110c66d8478969b 0x308e2d48478983b) (w 0x2cda416c5ef1059 0x98c4d74b378c46 0x26be2f4861b167a 0x109c5dc8b7d1595))) (q (q (w 0x172431189ae967b 0x23164be88c4984f 0x2b46448889b15a1 0x95a304c6090b2d) (w 0x1c7a12bc2e3046a 0x67c484471f8b56 0x30be1c38d089853 0x26a24c9c4311325)) (q (w 0x98c16e44318862 0x256a131c1fd13d2 0x35416242dd85c6 0x33e2e780cf05ba) (w 0xbac4ad80c90589 0x136c06785bd05ce 0x27c2067c5cf053e 0x88c0ef84f30482)))) (q (q (q (w 0x5c2e784db03fa 0x32416c40d5819e 0xb0a06ac0d5053e 0x173c0ef84f30482) (w 0x88c09e826283bf 0x5c06780d503be 0x30ba067c29f09b6 0x24141a940d589b6)) (q (w 0x144428781c303fe 0x1ada0efc0cf09b6 0x241406780d505fe 0x272c3e140cf89b6) (w 0x4dc3df84f30afe 0x136c0ef80cf0382 0x173c5c740cf8b9e 0x13dc508835081ab))) (q (q (w 0x6e00d86da83bf 0x77e2e781df03c2 0x23220fec1370f7d 0x24a20ffc26d04e2) (w 0x13c2120c9b301f2 0x10741ea426386e2 0xb7642587a510b2 0x21343fe8a931105)) (q (w 0x98e2e6826285c7 0x216a173c3870035 0x1122175c84d008a 0xe7a17fc429169a) (w 0x25021b8c3630816 0xccc2fe824b0776 0xf561158ab70672 0x6f61b086cb0379))))) (q (q (q (q (w 0x1efa1b0c0eb1919 0x2eca09bc1370542 0x2fdc30f42a18b9a 0x1cca2bfc5e10b36) (w 0x2a2a365c47b0902 0x189c2d146db8b7e 0x1efe318892e8b47 0x7f23e8c4830fa1)) (q (w 0x17444a342f385e6 0x251e24e8b60925f 0x30124adc1c11749 0x6ac60749a9895e) (w 0x125e322849693d3 0x289a508c5ef160d 0x6c41834a27885a 0x224e2598892860f))) (q (q (w 0x2ef22a2c5ad0a89 0x1440de4a8b84ae 0x2a4e0fe8bc4837b 0x2bea4dac6451369) (w 0x3b45154afb8386 0x4a61a581289457 0xf52501c19f1405 0x9043c643d59566)) (q (w 0x1e2407987fe960f 0x2d8658387c88fff 0x2472093c365024d 0x1ba248ec62f0bde) (w 0x9542884b8f92d6 0x17ea5d2c5b10a4a 0x2bc44d74bb38bc6 0x273a5dec4a30c4a)))) (q (q (q (w 0x13ec14a822f1002 0x23d421b802d195a 0x2dac38081250246 0x273e20e84c11652) (w 0x86c110856518d1 0x8861b684f68437 0x6f25e2c4db1201 0x4845d88455092a)) (q (w 0x1d243308bd6837b 0x87e24f821e88ab 0x2c9224fc26b071d 0x30ca5fbc3950792) (w 0x18ac5fd46718ce2 0x10a423d8ba697f7 0x303e0418c90980b 0x29aa617cd651105))) (q (q (w 0xd945b24a6b967e 0x18a42ab874086cb 0x17bc258861a8e83 0x219c47c87a896cb) (w 0xfc4b64c35985e 0x6a44158c5119a6 0x1d8c042839d073e 0x219c61a83f107f6)) (q (w 0x25b63f18789185e 0x220461acb791105 0x1ec3b1496d92da 0x67c0ce803d104a) (w 0x20ac66987a90226 0x1e244b681930116 0x30bc43387e30556 0x219c2aa807b8866)))))) (q (q (q (q (q (w 0xd436c4113985e 0x45c16b80f7054e 0x20441938d130226 0x170443388250ab2) (w 0x1ec3f1888310da 0x234c4f34035985e 0x21b444180350656 0x5343538882806b)) (q (w 0x2a42eb88110b52 0x1f8c441832b11d6 0x31c2054c07b01e6 0x13945078293064e) (w 0x19d44b088f50876 0x21cc655811715fe 0x6942ac85171022 0xd40548825000e))) (q (q (w 0x219c20e887b1102 0x3cc3f18883185e 0x220a003cc3500f6 0x1302003c0071276) (w 0x2b3201ac64f08ee 0x16b463f407b8b0e 0x3de09c8c388153 0x44e097842f1229)) (q (w 0x131a0a6c5e11941 0xa4e260849313ea 0x2f1a21dc4131309 0x9cc13a45558c5e) (w 0x161e347883c8ab3 0x3442347c1a5098d 0x1ba45b2828509c6 0x1a9e3d7862917be)))) (q (q (q (w 0x1ac433d889508dd 0x384149870b0dfe 0x1fec57b88010d32 0xc24185830d0d4e) (w 0x124420e8a210f92 0x4840d28a2b139e 0x1f945f587e7062a 0x2c42237c7e90fee)) (q (w 0xfbc149429b8536 0xfbe09086bf1206 0x1a9e5f58ced0fcd 0x1ae435e857d07dd) (w 0x1fa43fb81a50d4e 0x1f940908beb0fce 0x15f6090859087df 0x225c44a8a3d0595))) (q (q (w 0x176c0fc8c8e8b23 0x1d8e1f88ba88d4f 0x2d0440d842f08c1 0x20f60418b169037) (w 0x206e1c284b71035 0x2d0440d84b708c9 0x27ea41ec83d1037 0x25f458d85030aa2)) (q (w 0x1c9c39286c11136 0x136428b8b7b0e5a 0x2fcc1cd87f506ea 0x69c139881b0106) (w 0x20f420683c30eaa 0x1fc43f487f7076e 0x14a45f587e71aca 0x69e18a8a390fe6))))) (q (q (q (q (w 0x254c35d8719066d 0x136421684630392 0xc543fa85ef0a2e 0x1fc45f587e7114a) (w 0xe0c56f87b91aca 0x1fcc16387af06ea 0xcde04181a71472 0x117a1e1c4fd04f9)) (q (w 0x3a231c5b70f72 0x118c5c9856118da 0xe6c02083c30fea 0x1fc40048083066e) (w 0x206c0d382c71aca 0x1ee457841a785de 0x356a19bc08312ba 0x86c13c8211181e))) (q (q (w 0x266c3aa8b190f72 0x2de43fd85290a2e 0x23fc3fa833706fa 0x20c2ed85a90b56) (w 0x2fac3f383150f5e 0x28e43f98d650fe2 0x290210dc1a70fca 0x1c240a08cc70c2a)) (q (w 0x176c2ee85ad15d2 0x1f2410d81a70fca 0x30c40198986834f 0x1cdc22240338b6e) (w 0x2fac3f38bbf01b6 0x1fbc0908d650fe2 0x9c419c421b834e 0x68c3b142798d32)))) (q (q (q (w 0xd645f587e70d1e 0xcde6b287f10f92 0xd243f2830912b1 0x1c243aa81170242) (w 0x1dc044808302a6 0x2fac3f381a500ce 0x23ba1a4cd650fe2 0x1f9419383211a26)) (q (w 0xd641cd83751762 0x26543f6841d0f92 0xd2444a81a70fde 0x1c2c37f86c10cf6) (w 0x1f240d387ef066e 0x184c3a542ef85de 0x182a190c6a703f2 0x1ab43788cbb146e))) (q (q (w 0x10940de8ca4866f 0x1fcc2948ac7066e 0x1fb466b821b06d2 0x11bc18681530042) (w 0x1fa43f283ef0242 0x2fac3f381a5062a 0x69c3f78d650fe2 0x19dc37887fb05de)) (q (w 0x17720dec7110d5a 0x86e16385db0642 0x86c3f98bcd0fe9 0xc5438881bd1472) (w 0x6f63e487fb05de 0x1c344be824904f1 0x1f9c3fb8517158e 0xc8618a852917d6))))))) (q (q (q (q (q (q (w 0x1f941f7830d04f1 0x33ac19087f50436 0x1af43e482ef0a52 0x1fec38182930e86) (w 0x1fdc3f481a5062a 0x1f9c0d387ef037a 0x1c3c6b287f117d6 0xf40f241bd96f2)) (q (w 0x614108820f0466 0xfec3aa41858eb6 0x20ac0c981a90d8a 0x14a428b87f5030a) (w 0xc5426f8b790ff6 0x6f43b68d650fe2 0x1fb40d387ef00ca 0x295a0d3c70f0fee))) (q (q (w 0x22c0d3421b833e 0x1db42ed85c30f92 0x150c2c941a7837a 0x9e63228a58837b) (w 0x187a0d3c1a70ff9 0x18cc50842ef8bce 0xc8625b8a52862b 0xf542634337828e)) (q (w 0x153c0f382ee8693 0xd22177c5030a0e 0x15c10143c3833e 0xebe1d7882c87df) (w 0x69a19dc33b0a15 0xf6428144638a16 0xbe617c81a687b3 0x11562fe84550f31)))) (q (q (q (w 0x21744ca883f052a 0x216c51a81a711be 0x216c46f885d0a52 0x289c36b801488df) (w 0xb601685868a07 0x260a06ac4db01a9 0x9b429b450b8c76 0x1dd40d345439282)) (q (w 0x27242ce89be8aa3 0x161e263870111ea 0x6a2f3c0751701 0x179e2f3860b8256) (w 0x185642e8007109d 0xeba353ca35034d 0x265442546ad895a 0x1bc62d58c008daf))) (q (q (w 0x6a381c31d0681 0x4c44614709955e 0x1204498470d80ea 0x2dcc07b801a8e1f) (w 0x4fc45940f796be 0xe061c083948e4f 0x76467e89e90c15 0x2d7c2f3472d8576)) (q (w 0x93657c824c8e6f 0xe7a3a5c08b1ab9 0x50400d47558062 0x2b8443f41418292) (w 0x104c32282188293 0xa2614484e28ec7 0x1db602b805505b5 0x69a3bac3510729))))) (q (q (q (q (w 0xc41d647af8482 0x9fe13f83408f73 0x62197c32f0671 0x35bc3bb44318862) (w 0x22044f7884a8f93 0x167c51947e58f0a 0x17e23f3c9e30d76 0x359443347e98b3e)) (q (w 0x1fbe02288508fdb 0x337c28886130bb9 0x184e0fc85db0b56 0x2bc222cc9dd08b1) (w 0x176c2ee8bf90c22 0x184c40387f18706 0x64c0f7874e8fe7 0x240c0c281651392))) (q (q (w 0x1d0c3a3808b1222 0x69c4f785fd0ede 0x14a421985db0b8a 0x201420e8a391012) (w 0x201c40688110fe6 0xcba0f7c8df0c26 0x7bc10647f384e6 0x22820f7cd650c26)) (q (w 0x176a106c5e30926 0x7bc3e546138de2 0x57c03c81648de3 0x1fa63f482b080f3) (w 0x26543c682410fa5 0xa4a3faca35034e 0xfc45d047f78cae 0x1ff64ca87d28ff7)))) (q (q (q (w 0x1f4c4f78d6f0ed5 0x7bc46f87e3132a 0x17b20f7c6a70de2 0x19c2043c0870352) (w 0x272c0d345ed8826 0x17144f781a68ce3 0x2de40f746f18bb6 0x1144f7800683df)) (q (w 0xd265d983489013 0x250240dc6791495 0x124c363482d85be 0x224444d82468d8f) (w 0x284c51542478a52 0x206c502483d8f26 0x69c3c98a1301d6 0x7bc46f8a35104a))) (q (q (w 0x1a641498068904b 0xabc5588339044e 0x226c33c89030d72 0x1aac357889712c2) (w 0x1a607780df034a 0x226c44a8b590bf5 0x1440a986750ce6 0x1a41668cbb0092)) (q (w 0xd2c495830d0616 0x37c14a81a50242 0x7bc41287a901de 0xaac0e780eb09fa) (w 0x20d45df40518296 0x20940f7812100a2 0x226c35f822a80a3 0xa6a034c6750cf2)))))) (q (q (q (q (q (w 0x182c0af422b8616 0x69c14a82dc8527 0x18a421981ef146a 0x1b5a14dc44f0bba) (w 0x22ea14dc29b18f6 0x14bc2a1460b84e6 0x9c42fe8ab70a52 0x14543c5839c8a87)) (q (w 0x26543bb46af8736 0x209625b8b348f17 0x2004092802b09f5 0x329415782b11aaa) (w 0x1ac433089b1059a 0x1d7241ac2950696 0x20ac0c981a9139a 0x2104155808b030a))) (q (q (w 0x210c29485dd0c56 0x1b5c3c589951472 0x2c220c2c6a718f6 0x20520c2c185132a) (w 0x25940f746d795c2 0x1e2e47288588ebb 0x69c3ae88e50f49 0x1e2c0c2841d146a)) (q (w 0x1d7463d88628ebb 0x69c32f879a8ebb 0x61420e8529146a 0x197c51c885e8cbf) (w 0x197e6b2875d10a2 0x197e32f88df0fd9 0x214c63d846f10b1 0x1d3a237c1ef1472)))) (q (q (q (w 0x14a44158193139a 0x26cc32880db0f3a 0x28e40f7829b052a 0x16fc30a8a35034e) (w 0x61423784330bb6 0x2d5423b429b8cbe 0x136026812888df 0x244415784e5086d)) (q (w 0x17f43a487430cc2 0x259435341298a52 0xa6c3bc841d0eca 0x2f2214dc18503de) (w 0xb2232fc29b18f6 0x1ac414a82cb009a 0x69c3288749009b 0x61414d844f146a))) (q (q (w 0x31ec3c242c983de 0xd645cb877d0a52 0x167402686eb086e 0xb242fe85fb0a4e) (w 0x113c51a81a70ca2 0x1360f781850536 0x14a42ce88e10ef9 0x1d242fe85fb0a4e)) (q (w 0x17045ca42c98dd6 0xb2e29385290efa 0x1df409487fb0aed 0x153c21b83590d3a) (w 0x12dc2f0859d0c3e 0x1d1439487431222 0xabc0e482cb0bfa 0x1e1414a82c90cc2))))) (q (q (q (q (w 0xa6c02683090e82 0x197c3bd81ef030a 0x2092094ca35034e 0x174c5ee874d00fa) (w 0x1da414d835909ca 0xcb41ef8578886f 0x27d444f84c70932 0x1a64366843715da)) (q (w 0x1e041a58d551002 0x1d0c488830b061a 0x1d1c48187450e52 0xabc0e482cb0bfa) (w 0x1e1414a82c90cc2 0x113c02683090e82 0x1dec0f781850536 0x4a451a81a70cbe))) (q (q (w 0x152c11281be8253 0x136c34e84f30796 0x724094877d0b82 0x1e141648661055e) (w 0xc24186830b0e82 0x3ec32f877b009a 0x61414a85f50ca2 0x1e040f78a35034e)) (q (w 0x13446f8788809b 0x5940c98828809b 0x83c13481c9007a 0x4bc00d807f1992) (w 0x184422f84610a1a 0x7bc14a8c9516a6 0x16ac1c685dd0b5a 0x28d40d3804d0bb6)))) (q (q (q (w 0x1fc43bd404d8536 0xa6c02687710c86 0x6163f8829a8253 0x1343b489e51031) (w 0x18b414d8129030a 0x1fbc420404d8bba 0x61609a8ab48253 0x6fe1438d270dc9)) (q (w 0x14a45688b0112a5 0x19bc14942259136 0x1fd2037c1a900de 0x1343f14287809a) (w 0x18844d7404d850e 0xa4e0cf896e850f 0x632026c8df0099 0x148a14dc0a10652))) (q (q (w 0x296c1cd42af8dbe 0x3c4b142c9870e 0x15402f86ae8597 0x2f411b809c80bf) (w 0x54129409d8186 0x5416540c38032 0xd2c50187de846f 0x19e435f87dd0f9a)) (q (w 0x932129c67b0e16 0x121c061424d8332 0xaa421842cb88fe 0x210440488508553) (w 0xe364f7883e865b 0x1a9c026861500a2 0x1a9c026832d11be 0x143c2c18b2480a3))))))))) (q (q (q (q (q (q (q (q (w 0x241b982c8865b 0x177419684188593 0x143c59283e50112 0x176c2e182c90402) (w 0x8060f782c71472 0x2c7c0078b4b00a1 0x2c941f28ae10402 0x176c2e185ad0a1e)) (q (w 0xcac02842019472 0xe0c30686d70593 0xe340f7804d0d4e 0x170c10083830c2a) (w 0x237c02686a70bb6 0x265430a404d97de 0x20c09f83a88403 0x24044868bf30386))) (q (q (w 0x4542d585ad00a2 0x1a9c15585db132a 0x136570804d1472 0xb1c4ca86130591) (w 0x2b843e6804d03de 0x2e2a026cd65009a 0x128c5118b511126 0x23040d6873680a3)) (q (w 0xf413e4115834e 0x314409981870bce 0x239404581ad1056 0x145c42b4187809a) (w 0x4fc23041c389b2 0x22c5a141ef885e 0xb261ac8ac684fb 0x11fc2e48c1d088d)))) (q (q (q (w 0x12bc10e432d8bd6 0x27440d3421d885a 0x107407688e8871b 0x10b61d5859487bf) (w 0x1f62218cc8516c1 0x2da43e944379472 0x7345f444318862 0x11fc216449986ba)) (q (w 0x10c44a687e2885b 0xf141c28c188863 0x109c56c84430f76 0x267c3b544e586c6) (w 0x12f2286c0db126e 0x2b62291c3f3092a 0x1f822bbc5b30bde 0x12e43e045798862))) (q (q (w 0x6161be81848b2b 0x108209fc13f08c9 0x2ecc1ea45e781e6 0x15a435487da87ab) (w 0x1f842fb804d0ade 0x19cc44d889516b2 0x91c3ec45f78cea 0x1f4c016871917aa)) (q (w 0x106c2d0841d0a0e 0x1f744fa83f71a02 0xc3a016c0db0f9e 0x15b42b48ce319d6) (w 0x226c38d85090aa6 0x1bdc37786f30d82 0x7ac01689f50d6a 0x17dc0a78049000a))))) (q (q (q (q (w 0x1f744fa8ce90096 0x1f82016c1a50f9e 0xb4024c7db009a 0x226c5ac85f8805b) (w 0xce435c86bb112a 0x15bc2ba81a5023e 0x54a025c04b0fbe 0xde45d685f7005a)) (q (w 0x47c00083f3034a 0xde402440018092 0x402581530bee 0x60d28567023e) (w 0x142a016c62b1395 0x305c30c4049881e 0x22c43b5404b8aba 0x2cec2d685c513ee))) (q (q (w 0xc3e25b8666848f 0x18a446e82470fa5 0x10c44c587cc848f 0x91e12387e2881f) (w 0x1f8c3e98a3513ed 0x11c00f8cbe8a0f 0x5cc0a78155018e 0x31e33d868702f2)) (q (w 0x1eba235c46b11a9 0x2040b0878d020a 0x4d449187ab0d6e 0x1f8c3e988b1085e) (w 0x1392283c5070ed6 0x141c2e183ab0976 0x178c49a898e8757 0x9b410a89410d66)))) (q (q (q (w 0x2bdc676833905be 0x124426183f3034a 0x19a404b801d16fa 0xce416f826d0d2e) (w 0x196c35d8ced0f62 0x1a14481817902e6 0x1f3c5258af70f1a 0x36c1db87ab0fba)) (q (w 0x6942e1842717e2 0x2df210ac4310f9a 0x8540d3810b096e 0x109c5f883ab0ed6) (w 0x91c3ef85070b86 0x247a10ac7e30f56 0x53c123c7cb022e 0x1f5435e8677133e))) (q (q (w 0x1c2c24a8a168757 0x2eb433d80691282 0x1f2c090830b0a1a 0xce4184824b14f6) (w 0x1e341ed83ab0666 0x36c49b8b9b0ed6 0x10c43e687dd0f9e 0x1a60d384330faa)) (q (w 0x45c090831f0f95 0x11dc00f864e863f 0x285c0bc811f0236 0x1c04342814f02aa) (w 0x3ac32d8a4b0cea 0x1f3c0d2878d09cb 0x10c43e683b70fba 0x1254114882c8a0f)))))) (q (q (q (q (q (w 0x5e40b9824b0926 0x1a141998339091e 0x196c52586bb0e02 0x1f2c14a855e8a13) (w 0x23ec23b864f138a 0x1343ed87dd0f9e 0x178c2498c288a17 0x38c07a850b0376)) (q (w 0x1f3402687db0fba 0x2fc420d878d0862 0x170c1db80db1502 0x1e32283c5070ed6) (w 0x1f743e785070a12 0x1f541db84310f9a 0x1f343f186a71316 0x11ba10ac2150862))) (q (q (w 0x2c1c353446f8abe 0x85610a87d30fc6 0x27dc0a788a3048d 0x22bc375867b034a) (w 0x91e3ea84310f9a 0x22143c6819f0691 0x1b0444a87010e8e 0x1bac37088f512e2)) (q (w 0x1f8c3e7841d115e 0x10c43e6804d0fb6 0xef40bc434981b6 0x292c3808685098e) (w 0x1e340cf85090cb6 0x1f743e78349126e 0x36c21887cd0fc6 0xf9c2578aa28693)))) (q (q (q (w 0x109c3dd8bfd0272 0x61455143e78fa6 0x12cc1c544af9352 0x1adc09c8c2b1546) (w 0x19440d3810501fe 0x1f8c1a487d507ce 0x304a1a4c0db042a 0x1eac6158aa30966)) (q (w 0x13041eb846a8717 0x19ec1dc88f50e16 0x257c0a7853b0cea 0x1f743e7838b022e) (w 0x113c21887cd034a 0x1dac06d82150717 0x14321f3c7fd0692 0x2d943e5862904a6))) (q (q (w 0xe841998309058a 0x6940d380690756 0x11a421887d50f9a 0x36c12387d30f1a) (w 0x26dc063874888d7 0x31e35d87010786 0x11ac272865b0742 0x1f743e784690f1a)) (q (w 0x36c3ea87cd034a 0xe8c063446b8862 0x31e0d284e50cb6 0x36c3ee87cf0f1a) (w 0x18a4176450787a6 0x1f2c0b7850d04a6 0xccc18482c50322 0xe8c3c680a70756))))) (q (q (q (q (w 0x69c0348b9b0206 0x2a8c1e984b90a0e 0x1f543e681a508d6 0x10c406d82470fa6) (w 0x131c1de8068814f 0x1f743e780c702f2 0x1f4c3ea87cd034a 0x1a0421880db048e)) (q (w 0x1e3433d870b0cea 0x1f4c40d80690742 0x29a034c0db048e 0x36c034814f022e) (w 0xf9c21887cd034a 0x8543f183490ed6 0xfdc29786c480d3 0x1dac1fe838a814f))) (q (q (w 0x91e10a87d3095e 0x94e23884b51545 0x1adc56f80d31325 0x1eac5298bff15ca) (w 0xdac26e82530b86 0x91c5288acb1902 0x34e0348215009a 0x23ea123c2a3034d)) (q (w 0x178c484425396da 0x85610a87228547 0xb1629983f90d89 0x10da176cb790fbd) (w 0xd2644d85fd0a52 0x1f341a48701091d 0x1f8c3c6843105da 0x3d4071845a8693)))) (q (q (q (w 0x2ed408b82cd0d26 0x1f2c4de82950616 0x12ec2e180790aee 0x1f6c3c68af70ace) (w 0x92c18486ab009a 0x150c3a486610666 0x1f741a484950926 0x1e0c3ea81a90f9e)) (q (w 0x103c17686bb0672 0x1f8c03480d3042a 0x31a03cc4310f9a 0x1a2c23b40c781d6) (w 0x3d4294852f03a2 0x226c32d89ed0bfa 0x1f4c063876b00f2 0x2bdc1a484950482))) (q (q (w 0x1f543e687dd0f9e 0x103c21882ed0f1a 0x86a03cc7e301a6 0x1bc3a9878307f6) (w 0x69c2b384310f9a 0x1c2c2b985fc80df 0x53c33a867b1136 0x401a40c78d46)) (q (w 0x1f743e784c71556 0x2b22000c0dd01d2 0x17f429785710ad6 0x1bfc360889b0672) (w 0x374000870b0e02 0xc7c5d680c701d2 0x69c2e2806f0ed6 0x103c3c682ed00f2))))))) (q (q (q (q (q (q (w 0x1f7403480d30faa 0x1f3402687db0fc6 0x167c4ea40018862 0x1f42034c9a3033e) (w 0x7c27d406f9286 0x5540bc811d0232 0x19ec34389a7029e 0x27aa03cc1970d82)) (q (w 0x2322063c6eb0e92 0x1b8c199826d05be 0x5cc3608af700f2 0x5e203cc1970d0e) (w 0x69a069c0c70d0e 0xaf40d341d383a6 0x86e16081a6842b 0x69a15ec2f1034d))) (q (q (w 0x4240d342c185ee 0xb0e16181a68213 0x43215dc2bb034d 0x3fc0d3410d8556) (w 0x40e08181a681ff 0x69a082c105034d 0x17440d3410b8216 0xbb62e781a6859b)) (q (w 0x69a0ecc1d9034d 0xaac182429f853e 0xbd617a81a685e3 0x69a0edc1db034d) (w 0x22e40d341e183c2 0x78e15581e285ef 0xc020f2c2ab03c9 0xae40d343018556)))) (q (q (q (w 0xbf617e81a68573 0x69a182c8bf034d 0x29bc0d3431f93e2 0xe2e54481a68693) (w 0x69a1d0ca3b034d 0x27040d343a39372 0xf9e52f81a68757 0x2a121fcca63034d)) (q (w 0x2a840d343fd8556 0x10de57181a6881f 0x69a22dc8b7034d 0x99c0d3446b8a42) (w 0x12be5af81a684cf 0x69a25acb03034d 0x2c540d34507925a 0x142e62a81a68a13))) (q (q (w 0x69a286cc4d034d 0x2dcc0d345218df2 0x154e34881a68a87 0x2a2b6cc85034d) (w 0x1ef40d3400b8556 0x15d64b381a68ae7 0x69a0e2c1c5034d 0x25cc0d345779292)) (q (w 0x17166ae81a68b43 0x69a2e7cd4b034d 0x24140d341118222 0x73e15581ce8ba3) (w 0x112a036c06d034d 0xaac48b444b8556 0x15262a481a68bef 0x1972308c9b5034d))))) (q (q (q (q (w 0xaac38346138556 0x18b615589508c53 0x69a32ec2ab14f9 0x28a40d3465f9722) (w 0x19a659381a68ccf 0xe2337c92f034d 0x2dd40d340398556 0xb8e15582e28d23)) (q (w 0x69a34ec2ab0ffd 0xaac17f41df83be 0x1abe1558b4c85ff 0xca067c0cf034d) (w 0x2a40d340338556 0x1ace39681a68153 0x69a07bc0f7034d 0xaac55d433b8676))) (q (q (w 0x1ad647681a68557 0x69a35bc74b034d 0x6fc0d340d581aa 0xb601681a6837f) (w 0x2112062c4110189 0x15e20d3c84d009a 0x136c1104411892e 0x1b3608c84fa892f)) (q (w 0x111a201c0890805 0x10ac23d816b1846 0x1b7e6b2878682d7 0x15841c186591779) (w 0x1894028465996a2 0x196402846e59152 0x18940fe82eb1152 0x35944418625089a)))) (q (q (q (w 0x11364c48bd480a3 0x1442fa83690b9a 0x18e41cf46598e1e 0xb241cb4639813a) (w 0x18e420183eb10e2 0x1d82164c86b10fe 0x1c443f082c90ab2 0x17f43a487430d82)) (q (w 0x14a438784cf0d96 0x208c3d3887f10d6 0x89435d85588593 0x1cca112c8230f4e) (w 0xdfc1c380f102d6 0xe7c1ce887106d6 0x7a43b082250a2e 0x7f416481b10e1e))) (q (q (w 0x21ac38781e910fe 0x2c720b5c0510cb2 0x23442ac40ab8156 0x14a405587610593) (w 0x2ae41187a710d6 0x21c4287854f065d 0xe4422385170b56 0x11142148273044a)) (q (w 0x105436587330ec2 0x2ac0b583f107fe 0x1c3c36f87a7032e 0x21fc32c886b0a52) (w 0x146057882300a2 0x142055c6bb04e9 0xffc43a40519aca 0x15645fd875282d7)))))) (q (q (q (q (q (w 0x1592112c7490d82 0x1f9c3d8427594da 0xeba0d0c1a104e6 0x134c5d7816b1236) (w 0x90c27c43918946 0x42c02184490487 0x10e334883903c2 0x2f2a0f0c3f909ed)) (q (w 0xffe1c1845f0b6e 0x216a201c1cb0e29 0xf1439944f9896e 0x22744ce45ab88e2) (w 0x103443f87610a52 0x12446158a8f15ea 0x126c619816a881b 0x18e420688648c73))) (q (q (w 0x21ac49f88830f4e 0x11742d58ba30886 0xe6c1be84270866 0x16ae2138a9c881b) (w 0x1fa231cc59d1851 0x190232cc9611136 0x2cbc5cc45c38b86 0x1da41a94641870a)) (q (w 0x1b7e0a58ccf0202 0x333c08087690751 0x1d5431646f38296 0x1bcc33384a514a6) (w 0x10241b184270c82 0x308c00746418e1e 0x294c316817b176e 0x5ee3208427161e)))) (q (q (q (w 0x684057c0af1045 0x1e1c43f87610a52 0x1bce209886b1106 0x1bde00d85c31071) (w 0x32445986550031 0x142437b46f98c82 0x1bcc26746f7955e 0x43432e817b1772)) (q (w 0x1be418384a50dee 0x5ee06d8ba3084e 0xd445cc81570735 0x190421385030dbe) (w 0x52c3b48101199e 0x2b2c41c415782f6 0x55c281844506d6 0x11e20bdc641084e))) (q (q (w 0x6424d8c2d01a2 0x111c2d48b0f02f6 0x346213864102ae 0x120423d87270031) (w 0x32cc3dc415781a2 0x20820bdc441072e 0xdac38441498292 0x1284578817b0892)) (q (w 0x7f4061816b15be 0x344240847b084e 0x22d41d6430782ae 0xdf4578842702f6) (w 0x55c0688aaf0f86 0x128418385c30826 0x3c1a9877482f7 0x104c0bd8015076a))))) (q (q (q (q (w 0x11ec2408157060e 0x121456f40d181a2 0x12b430b415788fa 0x114003417b8bde) (w 0x258447a89ac800f 0xed614a8b10860f 0x9fa220c1db09e9 0x2a1c1cf427f8c62)) (q (w 0x216c0c387d48893 0x11e6353885a830f 0x115223ec75710b5 0x28e442944558a52) (w 0x11f423c829508aa 0x2de442c445590b6 0x115642d845508f3 0x216a23ec8df10b5))) (q (q (w 0x11f442e44858bb6 0x237c42e445588aa 0xd640e1847888fb 0x1b6c198885d11de) (w 0x28e42ed808b10a6 0x1154402804d10aa 0x1c4c69f433190b6 0xcc619887d488ab)) (q (w 0x1c8223cc1b30c21 0x126e61b8a2f0102 0x8da250c3c50919 0x13c41cd83c707c2) (w 0x10a42db83690b9a 0x126c61b8a2f0102 0x319c54c80c28937 0x2e9c1b48c050902)))) (q (q (q (w 0x2dc461b801b00ea 0x27e2252c5cd0936 0x30dc00d84a507c2 0x2e9c1e285cd16e2) (w 0x6c03a839b0936 0x126c2e68b71186e 0x6c03a839f06d2 0x17345b88369186e)) (q (w 0x1d41a943e18936 0x184a278c39f072a 0x20e41ab839b0116 0xe8461b8a2f06a6) (w 0x173424d8b7106d2 0x18462e685da8a07 0x208c03483090321 0x1e9c44187e111b6))) (q (q (w 0x18c02e861110ca 0x11c423a847f00c2 0x140c03a80150736 0xf145ea80db0742) (w 0x13c42008413174e 0x30dc2e6849b16e2 0x1d61f08a2f06d2 0x1234172853904c5)) (q (w 0x16042c4861684c7 0x203c0cc8a0a85cb 0x28e416c87870f4e 0xb945f381c9040a) (w 0x1212102c06700ea 0x176c43242e58b9a 0x104c2e682e5040a 0x23431680cd08ca)))))))) (q (q (q (q (q (q (q (w 0x11cc5ea8031021a 0x1004131842908e2 0xe541e28413082e 0x33603a83690736) (w 0x165a102c4cb0311 0x2f5205bc4d3016e 0xda404180310066 0xb9610381e28067)) (q (w 0x13d42c0858902f5 0xc401e8449073e 0x11821d0cc8106d2 0x320403a83a10c5a) (w 0xe3a1d0c4b7084e 0x17f21d3c3a7024e 0x19842c987490a4e 0x32f40f18b8d040e))) (q (q (w 0xe3c1c9803307d2 0xe84066836911de 0x7243d380750f0e 0x256c15041e39106) (w 0x98c214847317aa 0xe9c0f1837f0d96 0x78e1d085cd019a 0x23bc65e82e50b25)) (q (w 0x73c57a803d07d2 0x1ed43d685391112 0x1e1c066836903c6 0xf61d0885b00ea) (w 0x2dc046858b0c11 0x18b406582050b2e 0x2b741f48bd506a6 0x16dc1c9803307d6)))) (q (q (q (w 0x13d447783cf071e 0xf45f28d0f130e 0x33403a8369145e 0x18d42c740338742) (w 0xfa42e18add0a72 0x134477838f0726 0xda406683a10066 0x29fc398848c8067)) (q (w 0x1eb415585b700ee 0x2435782ff17aa 0x1d41b485cd0066 0x10ac3c7810c8067) (w 0xcc22184450b6e 0xce03a83690b9a 0xf600a84010701 0xe54333841304c5))) (q (q (w 0xd4c1d483ad06aa 0xda40198669145e 0xf42058a54811b 0x17442db845a807b) (w 0xda401e808c816f 0x84201ec033016e 0x18c3f084410b1a 0xecc52a85db00b2)) (q (w 0xf43348a2f016e 0x1662e683690066 0x1f5a046c1930311 0x2340aa867b1642) (w 0x15402983f10ed6 0x1641cd806700ee 0x2f5406d8c0500ea 0x10a4333847508e2))))) (q (q (q (q (w 0x2dc01e83b314aa 0xda40198669145e 0x10ac21482368067 0x14e25c8ae6807b) (w 0x1f8402cc0770b89 0x15cc0818838811b 0x171c41140b78a16 0x20e2065c0750f0e)) (q (w 0x1d4517810d011a 0x11142db842b0f1e 0x32c1b485cd0886 0x2f5401c8242811b) (w 0x10c01b80bd0516 0x1734004807d168a 0xcac0ac819306d2 0xcc602816b0196))) (q (q (w 0x219404686cb0146 0x1e1c3d381950ec2 0x2934608403780ea 0xdc04e80710036) (w 0x120436581e90146 0x1e9c0ca8761011a 0xcc4328c0502d6 0x17640c980750f0e)) (q (w 0x2c7201bc0750f0e 0x21fc03a87870346 0x55433d870b0066 0x1e9c0758067006e) (w 0x28fa01cc0750f0e 0x2dc139880f0242 0x21fc3f08b1d00ee 0xdc03a87870066)))) (q (q (q (w 0x10e01c882300ce 0x76c41c810303c1 0x10c2bc80590106 0xda42e68a2f0072) (w 0x109c27c84608073 0xc462780c910b6 0xe601c885b1902 0x1132018c031189d)) (q (w 0x1734018836f16c6 0xe4432803306d2 0x292c33c83608063 0x1d43c3806701d6) (w 0x1e9c2158c451106 0x21941b480310cd2 0x203a018cb1d0072 0x36c20d897f114e))) (q (q (w 0x280a01cc4450886 0xe2021c6bf0e16 0xda42e6806100c6 0x1e1c5d1885b006e) (w 0x77a01cc37500ea 0x154c2908cb90856 0xcc1b48a2f0072 0x4441e3851e8073)) (q (w 0x1f8401983690882 0xe401883690732 0x4441e6851e8073 0xda401c87e10882) (w 0xe7a01cc0310066 0xda44328c0502d6 0x128202cc0310066 0xafa030c39718da)))))) (q (q (q (q (q (w 0xebc316864703ba 0xf142508a530832 0x32041c1839f081a 0xc4019807506d2) (w 0x16425d8add0072 0x1f605384e480e3 0x1f442d807100c1 0xcc43f83690fc2)) (q (w 0x21dc03a8787106e 0x12ec01c8031006e 0x1863d3888300b2 0x1c61f483e5143d) (w 0x1e9a046c37d0735 0x21dc3c3883700fa 0xcc01b888310fe 0x1845d1885b0072))) (q (q (w 0x1fda030c07500b2 0x1f633c89030042 0x27602c80371115 0x8c00f88cf056d) (w 0x1e9c077809d02aa 0x1d401b80390f0e 0x28e4638172813b 0x19ec02140b78982)) (q (w 0xada021c99f0cf2 0x1a044b08171004e 0x8c00f8682817b 0x59c05e867502aa) (w 0x286419382650322 0x208c021880f1ac2 0x3bc00e8877106e 0xdc0198aad10fe)))) (q (q (q (w 0x1d43c38039039e 0x17a424984950922 0x1e9c0308059013a 0xdf43168b888087) (w 0x216c6408ba31112 0x1d41b4801d0086 0x10e03080390062 0xda45d1808d1111)) (q (w 0x182046c0610062 0x2f8c15b409d955a 0x17fc05ecaab0daa 0x20dc26f809d1046) (w 0x21fc300804310ee 0x19d44b088710066 0x19ec38586790d7e 0x53c33988950d8e))) (q (q (w 0x73c08b8059006e 0x1d43c380610072 0xe42ef808d10b6 0x2d5a064c0750f0e) (w 0x53c0aa87b1023e 0x20dc41187a701d6 0x1e1c0218039006e 0x21fc046885b00ea)) (q (w 0x32e33986b90066 0xdc5028aa9101d 0x1d43c380610072 0x32c339808d10b6) (w 0x23f440740cb8f4e 0x258438580bc819b 0x1a8c33a867b04e2 0x2f63d380eb11ae))))) (q (q (q (q (w 0x180406588950d8e 0x208c03081cf10e2 0x10c046885b013a 0x21dc01b803900b2) (w 0x21fc41b80750f0e 0x2aaa04ec4df0066 0x1ac58540a38146 0x28c23b80b680d7)) (q (w 0x21dc41b80db0f4e 0x310c5c140a382ce 0x1c444440b7864e 0x9940c880a3016e) (w 0x21fc2f48a19064e 0x16401880370066 0x3240308039039e 0x46c090880f0c9e))) (q (q (w 0x27408f88370086 0x1d43c3808d10b6 0x2dc595888480e3 0x1d441db8487074a) (w 0x198408b8121101e 0x195c4fa84c50e16 0x21c454680431522 0x20dc0308039039e)) (q (w 0x216c03a878710ee 0xdc019887f011a 0x276038849100b2 0x137c04e86010179) (w 0xcc43f803710ee 0x73c43888370086 0x164046885b00c2 0x1d43c380391046)))) (q (q (q (w 0x1ae305806a813b 0x36c03583f1143d 0x203c3a88487016e 0x114c08b812106ea) (w 0x208c04e84230d8e 0xcc43f8031006e 0x10c54886490cca 0x21c444a8a8d106e)) (q (w 0x12440308039039e 0x164046885b00e2 0x22b2018c0750f0e 0x168c25882cb0896) (w 0x19ec502880f0c4e 0xc43d384c10e16 0xe40198059006e 0x216c03a878700c2))) (q (q (w 0xc60388491011a 0x124401886ff0981 0xc601b805900e2 0xde3eb80010fc1) (w 0x1f8201cc62f17a5 0x5ac2664043932a 0x1ae51c87e080b3 0x31a038c63b178d)) (q (w 0xee4210407580f2 0xf5c1ea4079887e 0x280427389ec811b 0x204ec89b0bfa) (w 0x2cc19c40a3825a 0x3b450a40b18162 0x359401b40b3883a 0x10c3e980450fc2))))))) (q (q (q (q (q (w 0x14a411285fc806f 0x1ac3ec86e50fc6 0x13401b87d50f1a 0x1ae3ef84310f9a) (w 0x16fc5968b9f050d 0x12dc02686210d5a 0x401b87d50f56 0x603587d70086)) (q (w 0x16942ce88e317ad 0xde5258971087a 0x600080a313e5 0x128c312894700b1) (w 0x1660b582188087 0x162000c0010fc1 0x16631f8b490ec6 0x5aa022c045030d))) (q (q (w 0x18fc49984d5016a 0x11431f806f036e 0x1143218786808b 0x2d2459882fa808b) (w 0x12ec0228a1d199a 0x190c17540458c7e 0xfb400a405980b2 0xa341a88bc714ca)) (q (w 0xda400085cb0a92 0x181c2f582f706c6 0xcac17c865f0a0e 0x1ae02c84830c7e) (w 0x1be31f854100b1 0x1352051cc050bed 0x18fc216816b0366 0x28c13c85c90906)))) (q (q (q (w 0x1140a5863f00de 0x11603580590906 0x1b9a02cc2770001 0x4e4490406b88aa) (w 0x28e2e7800080df 0x205ac1f90001 0xb8a05bc4a303ae 0x67426340bd852a)) (q (w 0xe0c56d40c987f6 0x21604280008197 0xda086c0f31459 0x6a43e0403781f2) (w 0x5660ec80008223 0x20b8c2130001 0x1cc000418783a6 0x6260fd800080e7))) (q (q (w 0x86a0c9c1db0001 0x3c20cac0ff048e 0x9f400040f1838e 0x20e20e7c331038f) (w 0x20e20ebc12f0272 0x824000409f813e 0x76e0fa800083b3 0x74c359828d1811)) (q (w 0x70600082bb0382 0x34e20e9c82b0001 0xaf4160800105e6 0x21aa0efc1ab0382) (w 0xcf40e941e18062 0x1920e0c1c103be 0x1684000406590ee 0x25d415c8c0883a7))))) (q (q (w 0xcac0a486b5051a 0x1da4000808b0382 0x15b403241df8296 0x15b44354065839e) (w 0x435b80650a2e 0x1960ef814b0ed2 0x704032856d1279 0x42435b810e80cb)) (w 0x3fc08288390f86 0x403288710382 0x21f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,168),(3,8322211925),(5,116558434312245),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,131951194325124),(16,1261025489527685125),(22,16711950388),(23,62871780490838325389951121),(24,16644874453),(25,16175112405),(26,58488181990140950046975194948603789316),(27,562996687229329437),(28,132506252337342),(30,117112150016204),(33,1139542662221365463),(34,16980385985),(36,1139543211977195725),(37,9445858998153123594415),(38,2040039),(39,6936846558568276579038940627583052),(40,1080987619922477204),(41,130857119113406),(44,12953460911),(47,1040451373978804359),(48,138555109974229),(50,106113140580404),(52,37782510824075525559132180),(53,12581147889262788116516),(54,9335137994715539193908),(55,122060220342407),(56,1139543211977195740),(57,10268778631),(58,2535581006945007762489048847032340),(60,6896712543703238288210665618481172),(61,8892371099301170520241),(62,583943319131946469891125712304227435560966),(64,950348592085876873),(66,10268844169),(67,12282175633),(70,940931148534572084183949647904),(72,30528513261074680861827077),(78,1878069770868924469),(79,1116972981668667524),(81,125906699345972),(83,563012082338471968),(84,116009483796532),(85,1873533182335492113),(87,16644841536),(88,1441196415341699081),(89,3210116310531607601177),(90,15503646887),(91,1085494518890553506),(94,1135043459766738997),(96,7674714826158011170956),(97,131956026753228),(98,72845344589573133771571336),(99,237502900903956),(100,1585329197751181329),(101,127008694264018),(102,74960115867846835276324889),(103,127008962437172),(104,15101255893),(105,4612068841989846761484),(106,1085494519158644788),(107,14161494171),(112,14942245541958624911366),(120,8523053362375193296982),(123,1080982118807576628),(126,15237433991083321770006),(127,84122639949876),(129,117107988783156),(130,84122639835188),(132,117108257234996),(133,117107988668468),(134,3136185210800812793878),(135,136352395108404),(136,8191286718313780134033),(137,123709487784083),(138,1080987615895814196),(147,1099010815733571789),(148,1139533865390080096),(150,16980582641),(155,1892515),(159,122060220711059),(160,1080982120351064196),(164,16107044928),(166,140752388022395),(171,9335065932723656384674),(172,11074052148),(173,8191210156572640805006),(181,131956496613585),(184,11812503688),(189,140753462059223),(190,7674638251220450508936),(194,14430101657),(195,11611185204),(196,15503515783),(201,15369281588),(202,1098968479300739124),(208,309519165960538665034744758289),(209,1585329197751148561),(211,14227914836),(218,1013431976714248337),(221,262474421489161483201370275844),(222,8892402614602286104749),(223,9445602249538553389108),(224,106113140949044),(225,563012082741321796),(226,8892330547110898663476),(227,14429986969),(232,1315106069726666756),(233,869298644213579828),(235,1117010915356762244),(236,96768164659336),(237,15503581351),(240,16644743268),(242,1026915284114505781),(244,136354543165644),(245,3837386685925652897799),(246,1324087980348203014),(247,14899929235),(254,1966243),(255,34156065406625514898505777),(256,138555176960124),(257,1035927981531652230),(262,4612172460519565484064),(266,1098981675118133300),(269,1098976176620339252),(270,1126020867820282043),(271,1153045214363558048),(272,1099004218327728261),(273,102266259734690),(277,292766415063351318),(279,1878069767647412269),(285,6491133728864293958900754025783321),(288,68725181423645),(291,12013690932),(292,886461786031288140784654999584),(294,58492928527080002236423593118786592788),(296,139104865222752),(297,4612122919274128392224),(299,105016045478050),(300,1035927981732978822),(302,2150175607069896720337864199553028),(303,9445818456958840709280),(304,1076464776828543126),(306,131957436235919),(307,1153027618351751220),(309,1026937277165666436),(314,8855513642149189443762),(319,1085473625820594351),(324,1153054009516892333),(329,29319587432472646057697300),(332,6247244621162274576897000062631940),(333,999895335282360465),(335,12282388532),(337,563003286044237856),(340,9003029034749436321939),(342,16020111946448388237721612),(343,123709689479301),(346,562996686222557204),(349,103365100077108),(353,9002857882567748780084),(354,4612140935321233915921),(356,4612194984563270983697),(358,16443416628),(359,2150175604651270268315717607825425),(360,8191322751510859112615),(366,8855401042256591233074),(368,1116940542048395317),(369,1135043459766722610),(371,1080990917517787268),(372,123708950913159),(373,139104865665236),(374,16443547700),(375,7261652340915469336238160289218630),(376,1135011022429847605),(378,139100906020916),(380,139101174472756),(382,139100905906228),(384,138551351550005),(385,138551284441263),(386,16442687540),(387,229253879078932),(391,1153054010187808930),(392,869299743725289634),(393,106115691282594),(394,123709756547255),(399,1098981675453677620),(400,14430150806),(401,12819202210),(406,626464763342024317485643481222),(407,34156213174242234870399008),(408,14362550358),(411,14430150839),(413,5213094309532466412485631802409012),(420,106115154231348),(421,67),(423,123625283051928447866822660),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1459212463857246212),(434,1031437027898433672),(440,132505447014536),(441,1026937276964839556),(445,7221231096757792477544315527307269),(452,127008761372879),(453,12282175540),(454,1139543211305615412),(455,1035945575865442438),(456,140752589611168),(465,1139514621251829812),(466,15053020595190753755202),(469,74962403673992324487102516),(472,1135039612551176399),(474,2398355982999265476630),(480,1153054009650938018),(481,63145470000283397004500115044417675293),(492,108202919607636519910367311),(493,83569393803297),(494,1139543211977121997),(495,3210116290738384977937),(497,8855446084306689687696),(499,124807187562548),(503,1035927981531652233),(508,124805576818740),(510,138551150108725),(511,127008492937423),(513,4612194981816908029997),(519,1139547059596730420),(520,132506252222617),(539,139104395567156),(541,16175079577),(556,3579091736498079531030),(557,117112082309172),(561,869298643609600052),(565,1139542110049198132),(567,9683596967740300872745380916173842785266185945109),(571,119687567288493311217205314),(572,1085491218207752244),(574,136903559970902),(580,123708212650120),(581,138553499295956),(583,1585320401457127453),(587,1099005318040682629),(588,257522057164249040121491521541),(591,569521334739154296395780898948),(592,1135030266232520913),(594,1080989819751538841),(599,87971198967860),(602,14429904948),(607,1153060609472430263),(619,9150670551779823460556),(622,15436906723),(624,9445872508401847091374),(625,1153054009516753069),(630,140754468593857),(634,129757741613220),(637,1823994134176776196),(640,279807698323500492044639010848),(642,117108257243269),(644,118211795263540),(646,1031424930988851252),(653,279808000370424893023302664236),(657,1585329197751656527),(658,138000387637410),(662,229261395861589),(664,208915598811181),(667,2271899778577775274351287710793772),(669,3579028655863706599444),(673,968361891083739188),(674,1139534415548539042),(675,508960088569397265),(677,1135039063399170220),(678,762603104460553606615871422470),(680,138001595400244),(682,132506252460252),(684,1441214007527841809),(687,3800421137435417001991),(690,1080995317645164718),(698,1031424930250530868),(699,9335137990867785367604),(701,255044968012293734397450125334),(702,11843201538727830822919),(703,108207052065629594322788422),(707,37782510914157413711216669),(712,15237402456538739040278),(714,932349587208978577),(721,139102114029751),(723,1896082519909613618),(725,14430150863),(744,125909249073204),(745,111225344855152483302383633),(746,1126032413497737409),(751,136342998818837),(755,6896712543703238274698768634085401),(758,9445818456957900816520),(767,96725429056282854917668884),(768,34155954870289456265691158),(770,1008859097451470873),(774,391859900516835353),(775,136349642924065),(778,138552828133500),(788,1139537709519003701),(795,137453853139055),(796,4612122919273859915805),(798,141304224686144),(805,20737663084),(806,309519165997544756919495245870),(807,1787965337157812228),(808,68725181423636),(809,33853833920188962826453008),(810,123709756727446),(812,1878069771338424340),(813,229256563433492),(816,3547445),(817,1878069769794920477),(821,15089778950056423038980),(822,262466260059102798556430442500),(823,117110606028852),(824,17181909044),(827,3449113),(828,3514649),(829,3547417),(831,3318043),(834,3514653),(835,3547421),(836,130857387319462),(837,3252517),(839,1585320400517603353),(840,106115154108468),(841,1783483730447679532),(842,14794766178158820032578),(843,1819512527466643500),(844,1842030525603495980),(845,1080995317645107374),(846,9297843628468399939605),(848,1153054011731583152),(849,2398292919958219440148),(851,2039860),(852,124825649627337670323806215),(856,3547447),(864,3547457),(865,32040297760945562395926534),(866,563009333559427104),(869,1117016417478811854),(870,122406174453910658544091140),(871,1012738318503066872746860396548),(872,14942340130748496445506),(873,954843394345042004),(874,14610298737421724516418),(875,136903425425472),(876,1134987379439861884),(878,277330608654923736974124138512),(881,1441187618107924505),(882,1139542662556950743),(884,9445818455308029493410),(886,1531271707766267929),(888,136897586962457),(890,132506520756388),(893,1035908187637710950),(894,684627416702812184),(897,140750441906352),(902,12953264263),(904,3449189),(906,4612194981816908029988),(907,37783433377478384785596454),(911,134706349531302),(916,3481969),(917,87971199107205),(919,139104865411168),(921,136354073264332),(922,37782068102212808392048669),(924,9445818464106740195533),(925,633901773896676373164203933900),(927,194072191344660),(936,16644825292),(939,136903559659604),(941,1026937276561793160),(943,15973728443),(947,2398355982999265525792),(948,1335320),(950,104465886683271),(953,15089945617330784911409),(977,633901773896676373164203933905),(985,11363649242107862032389),(987,824256599887724694),(991,16174932161),(994,139104194404535),(995,9335133490567028842706),(996,1121512867729408024),(1010,9298239993618616942645),(1013,77380513720764852942020770),(1014,138555176222816),(1017,34156213174242234870267921),(1020,1157559808838525078),(1024,14905446628856175190060),(1028,47834460495897),(1033,1153039715060170912),(1043,1387155418165714973),(1044,2398315447853504561184),(1047,108207346853236357722587203),(1048,1315106069726666765),(1050,1072088114281993257530501275686),(1052,136349240836228),(1053,127008022667411),(1054,58032018401712401159495702),(1060,436900845263912992),(1084,9445872513900344877244),(1086,28317776302989068642130713966038496449290116964356),(1090,12618036870511105556559),(1091,27985420410),(1092,1139547059999383758),(1094,1540282755446382614),(1095,1878069770868924493),(1096,3416421),(1098,3383639),(1099,3383607),(1100,2029380556482165260308),(1101,3416445),(1108,139103322169534),(1109,139104932954332),(1110,1153060608667254997),(1111,186922815889428),(1112,14430126233),(1113,123709488226454),(1118,1387137825643929625),(1121,106113140965512),(1122,15238087022376548868166),(1123,2892061),(1124,3910993502292410744876),(1125,423386199433068564),(1126,136350247157824),(1128,21542969452),(1129,141303955292224),(1131,10330469431197724491796),(1132,140753663410351),(1134,17181909205),(1135,2072825),(1137,20737663098),(1138,16712081633),(1139,3578907068569640706070),(1141,17247993920),(1143,1035945575193837702),(1144,12282282134),(1145,12282380438),(1146,3416405),(1147,2892117),(1148,29319661241973535297241117),(1149,3579091736498885148704),(1150,3579060193707361017881),(1153,3514721),(1155,2398355981899552555040),(1157,7084351412871190749207),(1159,1139543212245663908),(1160,3449173),(1161,25692699239101327122530316),(1162,123709488251030),(1164,29318849450111458238210070),(1165,127008694296791),(1166,132506655138011),(1169,1761415),(1170,123709487759495),(1171,66800826311576018872311944),(1172,68725181407252),(1180,3209981195944173182996),(1182,1116976830227316788),(1183,16980549716),(1184,262470492037476332793191841836),(1186,16980549684),(1189,968383332164452484),(1191,140750441808025),(1194,123708011364494),(1195,3579078225700204052500),(1198,13758939272),(1200,3416373),(1202,382851051994652701),(1204,139104395993295),(1205,105015642783906),(1208,3514709),(1211,633900866833313711629301956796),(1212,1031448024155627655),(1213,123709488152726),(1214,3383655),(1216,1153060607929073883),(1218,132506252345497),(1222,1085473624411127944),(1224,16779059393),(1225,9003029042996780089491),(1226,2040021),(1227,176475173437460),(1228,720660063086346385),(1232,1157562007659642944),(1233,4612235510912603635741),(1234,114362363879569),(1235,122113314206249757130022944),(1237,563017027187785764),(1245,130857387548838),(1249,169328482099236),(1251,15237573608719084118071),(1257,1540282755446382662),(1258,2398355981899552522260),(1259,3456759802610970293228846808983953707041439748),(1260,1531271707766464537),(1261,1153054011731607725),(1263,3763487110841554223108),(1264,4612235516959917588512),(1269,1711554783766814740),(1271,68725181423641),(1274,123314603042287727034376258),(1277,53171412006152339592386521244270780448),(1278,1116976278860898357),(1279,14647106643980540108804),(1283,1153045213960839328),(1284,1157562008733712484),(1286,136349710737540),(1292,137454927200439),(1293,1153056210754740407),(1298,15973703870),(1302,1955580069388444942356),(1304,13154451537),(1308,2040037),(1313,10330415389651463372805),(1314,29319919505397767626555414),(1315,9224471039422963835027),(1316,106115154460838),(1317,235303877386260),(1319,186926976639058),(1320,1121514519011033236),(1321,122060220833942),(1326,111225344864159682825822285),(1328,1139547059596730551),(1331,62870636617056572025143429),(1332,1153054011597529264),(1333,3456759802611396243640586916833859183545827332),(1336,13208364209916567396390),(1337,1085494518957334694),(1338,132506252263560),(1339,1139516821281816738),(1340,116558434312327),(1345,1153043562075881634),(1347,132505782591621),(1349,9445818447611515347106),(1351,136354408882380),(1352,1540282755445891091),(1353,9445813951707194065046),(1354,16980304065),(1355,1711436585461653587),(1357,255944016192933683448195731963161951190512649285869590),(1359,9445872512798752882876),(1362,14942159953224739758086),(1363,7674638256168252833925),(1364,139103120662711),(1365,1585329197751574560),(1369,25502392427),(1371,25502392379),(1372,136353871487108),(1374,127008492937429),(1375,139104395911375),(1376,140754468716727),(1377,886458763716739102561779728391),(1378,1085494518890496176),(1383,132506655146199),(1385,108312969494662),(1386,623997346814183088106639982782),(1387,33852911673054519103692804),(1388,76171329655755785862004884),(1391,981902929958592674),(1392,2040001),(1394,122060220833990),(1395,130857119236286),(1397,1117025213169180807),(1399,2398355970353002627092),(1401,127008023117960),(1402,136355616866513),(1403,563012080190726176),(1405,8523364151436378431641),(1406,16710983764),(1407,10330559516384881221654),(1410,111225787599528250737033264),(1414,8523395679381877997718),(1416,2398355982999064150038),(1417,4868370109736605151514842136494226),(1419,114362967720069),(1422,16644120592),(1423,1026937276561686660),(1425,132504439890055),(1428,3579091735399373209620),(1433,122060220588167),(1435,139104395894989),(1436,1589817399853654021),(1438,9187478468785342161058),(1439,11437445232199360462895),(1442,7674638256168252850309),(1443,1441187617906565137),(1447,1531279404347629573),(1450,14647097636781151133702),(1453,16712106209),(1454,1121514519010779269),(1458,17181663422),(1459,119859452272786),(1461,3579091736498884837398),(1463,37782510954692559136620573),(1464,1098995421160874117),(1467,81304430810679363213336642),(1468,2040049),(1470,8191322759755786788996),(1471,122105418783589787157012497),(1474,4612122919274128080918),(1475,132504104599705),(1479,9445818455307559731362),(1486,194069506990109),(1489,125908847091925),(1490,9261337508718981775522),(1493,4538191810196880490518),(1494,436899197472735254),(1495,1153054010859307168),(1497,25502392411),(1498,169328482099220),(1501,1585320400517308441),(1503,10330613566177009647636),(1504,1531270607113789465),(1505,1153054010657718447),(1506,127008962699430),(1508,136905305628887),(1509,15503999183),(1511,1153058959735447774),(1512,14430150809),(1516,3579091736499086163988),(1517,140753462108350),(1520,2292174757820923670924331210866754),(1521,1787984030600568836),(1526,84122707067025),(1530,16712081637),(1531,1026942225304125638),(1537,999917328870719623),(1539,139102651064525),(1541,1098998719897100436),(1542,1441187619047448601),(1546,1153045214430683344),(1549,8892344070555909496992),(1551,130857387614374),(1552,140753663287472),(1554,1441205211435089949),(1555,9335137990867785785506),(1557,14698602646),(1561,132506252247176),(1572,108312164221061),(1577,1153058958460068023),(1584,123709488111778),(1588,9224444015624163000482),(1590,14698602694),(1598,132506655170775),(1600,125908511531156),(1624,122060220457095),(1631,2435051291319650533380),(1635,122060220588179),(1639,120960574496901),(1652,15089828501747556081668),(1654,1441205211435089945),(1655,7674638256168252801037),(1658,13208422760010325221414),(1674,56826646992936343495517341979530248214),(1677,229256563925093),(1679,12282380454),(1684,1153054010858930351),(1706,1387164214124494893),(1712,136351724003460),(1713,136349643087893),(1714,2040033),(1715,623994323798500117755466940549),(1719,16711606425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41407f870d0df5 0x1940e0810f009a 0x43e46985dc80cb 0x20e0c20f0001) (w 0x20ec07841cf931a 0x16c42ea40f1889e 0x2b7a0efc4b30712 0xe142138c07065a)) (q (w 0x7d61c583da83c7 0x7d43bd802d0f0d 0xb43d341f58716 0x7d40d281970f36) (w 0xf6c302877a805b 0x7d60fb8000832f 0x30a0fbc5e910f1 0x30520fcc4ad0966))) (q (q (w 0x27bc33841fb8c5e 0xd443b488ab0db2 0x18d437886d8840b 0x1b4c1a88769040a) (w 0xdcc1e583c90036 0xd443e189951072 0x1f0c5fa801a840b 0x20e2102c20506a2)) (q (w 0x81e36c801b025a 0x1b6400d812d0f85 0x5ae209816a825b 0x872096c0170259) (w 0x12cc1ff42098be6 0x84e18d827e841f 0x2b52036c03300d9 0x146429b4219809a)))) (q (q (q (w 0x89607d8498843b 0xcea11bca4f1279 0xa040004243867a 0x9de141800084c7) (w 0x213cc2850001 0xa2c00041d583aa 0x9fe146800084fb 0x2140c28f0001)) (q (w 0x224000427b84f6 0x22e04580008113 0x203fc07f0001 0x7c4000407780ee) (w 0x7ce0f9800083e3 0x20eec1dd0001 0x82c00040838106 0x610880008417))) (q (q (w 0x13da108c0ed0499 0x144a126c2ed0326 0x22c1cd4283816a 0xa1e4ca8838850b) (w 0x1da410283530509 0xd4c28742058296 0xd5c00d8557026e 0x81e4f78206826f)) (q (w 0x1b4a145c27f068d 0x81437e8287040e 0xaca103c8390d4e 0x3be07781510046) (w 0x70416a81d50621 0x26413b8aa682a3 0xa1e0fa820684ef 0x2262062c2810189))))) (q (q (q (q (w 0x1e1c3d3860f01d6 0x1e9c6b18074851b 0x244a147c78710ee 0x9400f82ad0b4a) (w 0x4d423240258046 0x134570881c8543 0x9e413d82228557 0x576045815c855b)) (q (w 0x359a159c997134d 0xe7215bc1dd06da 0x2d452442b98116 0xa3e41b828e857b) (w 0xafe0fa8d6105b5 0x762160c073040d 0x62428a42cb83aa 0x4ac06c42e5870e))) (q (q (w 0x2b645b88c0b026e 0x1c7c28886890b6e 0x54206cc55705ca 0x1640f28223054a) (w 0x2d400081c104c6 0x79c0e481d880b3 0x7920a8c2690257 0x18c0ec80bf047a)) (q (w 0x105c591828100ba 0x9640e0405d8012 0x7c411140bf82e2 0x1edc4b582a505b6) (w 0x96613c8170847b 0x23cc47882a7050d 0x10409980be850f 0x113c00488ef1892)))) (q (q (q (w 0x2c7a020c08b009a 0x28e40fa8995093e 0x2c7a179c08b009a 0x18c51c808b132a) (w 0x1340e082f3017e 0x79435342f38116 0xe3c03180010466 0x22c0268b1f04d6)) (q (w 0x10451c899505e6 0x64c2864041889e 0x106020886483cb 0x4a2119c26902e1) (w 0x82a094c44f132a 0xa62135c2d504ae 0xd02002c00501be 0x12a06fc31904fe))) (q (q (w 0x7dc30183a3078a 0x12e4a285e90a7e 0x4b600680130259 0x5c20fbc55705c9) (w 0x7cc02b8223030e 0x7ce0ed8a7280af 0x25ea179c2170ac9 0x4b4021815702fe)) (q (w 0x10e1c888a90bea 0x4b629e82790b31 0x2e920abc19309e9 0xbde2ab8ac513b6) (w 0x17c42b182630445 0xbee30d861d068a 0x82a0dcc1b9037d 0x3c103405780ae)))))) (q (q (q (q (q (w 0x12a4007c019002a 0x11ec0b54015843e 0x3a00cc4d309a2 0x281c00c84a7093a) (w 0x306c00a84d28033 0x8e411f8170802b 0x106020885082d7 0xb0a0dfc7730749)) (q (w 0x12400742398b76 0x8fe317830e8093 0x5c0068013040d 0x3a009cc61001b) (w 0x5e0c281351856 0x962021c6250085 0x20c15b4185830e 0x1b5429785fc856f))) (q (q (w 0x4b411f42c39766 0x27aa11fc62f001a 0x119a17fc8f51136 0xe140a28a790472) (w 0xb4c12b81d8828b 0x70403180be8473 0x9f4044817080c7 0xc460cc8aaa85a7)) (q (w 0x1a8418dc4b1001d 0x118c181855d1786 0xc0e17c86311842 0x3c2020c0410ef5) (w 0xe0c045828506da 0x125a142cbc50312 0x2574061432d83ba 0xe0c0458c6d041e)))) (q (q (q (w 0x10bc02f83548187 0xe0c065897b055e 0x31b4543405f9236 0x7dc0458afb01e2) (w 0x16dc1c18557183e 0xc8c30c40cb959e 0x155c20982f713b6 0x16e414140f18c5e)) (q (w 0x77c007420f857a 0x77e2ab863102f6 0x188c025817b001d 0x20c09b404b957e) (w 0x76c000417b80ee 0x2d468f428384f6 0x88c1548136855f 0x49c24b81f31796))) (q (q (w 0x136c06a819305da 0xa7c15e40d583ee 0x155c35081de826f 0xbea0efc27f0c62) (w 0xc744c8894f0fd6 0x31a20fbc6330956 0x98610b832504c2 0xb5c30f869b05a1)) (q (w 0x9862da826105b6 0x300a154cb550531 0x2a4a168c01b1296 0x1b3a17dc5950636) (w 0xfcc1fb89f50d86 0xc9619388108637 0x18bc4b489810091 0x17bc00740498946))))) (q (q (q (q (w 0x128c31780390c36 0x38408c8bbe8073 0x3a070c34b09f6 0x155c317891d0e72) (w 0x7e40f1845e8677 0x78e0fe8427180e 0x309c0fec47f001d 0xb5a19ecb37157e)) (q (w 0x51c130c00d04c2 0x2b9c0f98524828f 0x7ce00685570432 0x81205bc00d016d) (w 0x22c1b84205820e 0xd1e0f88a76868b 0x51a1a8c1dd09e9 0xc964088325096e))) (q (q (w 0x198407085ff1001 0x17fa1a9c6c10cf6 0x164a1abc6c10cc2 0x198411d43618a72) (w 0x78211dc6c10cf6 0x51a1b1c8710a2e 0x21f20a3c04d064e 0x2ed418582710056)) (q (w 0x33b419c8b3f1386 0xa5436086b10cc2 0x1174041895c8057 0x176c2ee87f90282) (w 0x1b34159414183f2 0x7e60798295021a 0x7e2192c04d0649 0x43614a810d023a)))) (q (q (q (w 0x7762e081dd0441 0x7ea0fcc36d06a1 0x2e8c43541fb8826 0x21343a485fd0a52) (w 0x3ac5da89ef0cc2 0x203c19b884c8443 0x2dda110c87f0442 0x9c0b9809708da)) (q (w 0x1a1c1fb83fb045a 0x161c0698b6f056a 0x2a544418221018e 0x66443f883710ee) (w 0x1e1c3d380eb10ca 0x2ed419b880e812f 0x14a42fe87490cc2 0x886075803110d6))) (q (q (w 0x1d242fe852903c1 0x7860758bb50cc2 0x122c110c2211105 0x1e1c3d38097152a) (w 0x138c399409790fe 0xc743df830f16ca 0xcde006827f0c62 0x3416d83470681)) (q (w 0x25e19b809685b7 0xb2a19bc8e31769 0x9452142cb8106 0x3ac183810d0cea) (w 0x7840f18882821b 0x20dc43b810d109a 0x43643f8787034a 0x1c2c59c811d06a5))))))) (q (q (q (q (q (q (w 0x151c1fd81a30a76 0x1e9a1a3c0f3034a 0x219404b8823021a 0x1e1c5308220821b) (w 0x198414c422190fe 0x9b402380250dd6 0x235c0aa85e704e2 0x1aec33a83f30672)) (q (w 0x2e741838aab098e 0x21dc0758221109a 0x21fc3c381a5106e 0x131c20f8be08443) (w 0x1c2c21c8aab0982 0x9c633a867b11ea 0x43440782210f4d 0x43643280971046))) (q (q (w 0x220c26084910679 0x19d433d865b0e16 0x2342634221801a 0x226c35f870b0982) (w 0x23633a86790cf6 0x19c5298371151d 0x88446b8155022e 0x8860758823034a)) (q (w 0x9433083570531 0x554375824b008e 0x1e4612833915fe 0x131c35d867507ae) (w 0x21345ce83070982 0x69441b88770442 0x4343d380eb1046 0x9604b88650f0e)))) (q (q (q (w 0x34442682410f4d 0x9441180451106 0x22cc32a800e808f 0x25e006831280f3) (w 0x1492086c00d0445 0x344b54221801a 0xa660068a768447 0x2a0a183c00d0745)) (q (w 0x343744313801a 0xd460068812867b 0xe321a9c00d06a9 0x342bb4355801a) (w 0x1b6006806c86af 0x2a2a1b7c00d0a89 0x345be4371801a 0xc8e006832286e7))) (q (q (w 0x309a040c00d0101 0x3412b437f801a 0xe060068b8e84af 0x2e921c4c00d1679) (w 0x34121438d801a 0xc3e006830e8487 0x11e2133c00d04cd 0x344a5438f801a)) (q (w 0xe4e00683c08723 0x8e2181c00d0605 0x3402c4239801a 0xab600682ac80b3) (w 0xbda02bc00d00ad 0x340dc42f7801a 0x74e00681d28373 0x8f2135c00d04d5))))) (q (q (q (q (w 0x3402f423d801a 0x12e006804a80bf 0x7da06ac00d01a9 0x3407841f7801a) (w 0x3600682d081e3 0x20c0b88ad31865 0x10c01242d1840e 0x19b2024c0250092)) (q (w 0x5e416f8029077e 0x1aec342833302e6 0x198c525827304da 0x21fc57b8735006e) (w 0x8fa014c88310ee 0x183c02480290826 0x34442680f30f4e 0x8fe0238787004a))) (q (q (w 0xc4c0f7827905a1 0xe1431784a311b2 0x104c11f81fb17ee 0x1e9c30780490052) (w 0x1e1c068884d01e6 0x70a012c025008e 0x71c411404786b2 0x2f440124049804a)) (q (w 0x9940b38190838f 0x4d425b861f02e6 0x1a942f483090d0a 0x3e4413802913aa) (w 0x9414a81c7109a 0xc9c13041c7833e 0x71c407813b096e 0x943d388650092)))) (q (q (q (w 0x257454782a08093 0x1241c180250116 0xa5402182e28093 0xe7a021c04901a2) (w 0xd9c20489150102 0x1e44928113040e 0x10c40780250276 0x2c5c41c40438092)) (q (w 0x248c00b81ef0816 0x94021808b096e 0x10041be82b8804b 0x1260d783508087) (w 0x17ec57283750afd 0x19841848749096e 0x196c5da89d50e32 0x20614a804d0efe))) (q (q (w 0x3a089c9ef1081 0x224244413b8902 0x8fe32588bc838f 0x1dc2130c9950049) (w 0x98436b810f13de 0x152a087c02515c2 0xc241e3861f05e6 0xed427a839f0b62)) (q (w 0x45c5ae808303ba 0x13425b8a5306e6 0x237c2d583691902 0x231451241dd834a) (w 0xe7c184869f0942 0x20c1b583b50562 0x2b9400d811706ea 0x248c0f78a530712)))))) (q (q (q (q (q (w 0x21cc14a8bc9096e 0x145c075804d11be 0x1344398a090f52 0x21a2130c8df11ba) (w 0x19342b584c307b2 0x17f42b889f50a52 0xc343a483390d32 0x14742cd85e30bca)) (q (w 0x198435d87010e32 0x2ed432d833713aa 0x69457b834b052a 0x1e74023879e84db) (w 0x9b406d80eb14a2 0x1340d281dd04c2 0xce42b885fc83bb 0x196c33086bb0e92))) (q (q (w 0x1df2040c081176a 0x36c6408a51008e 0xf6c3bf87890102 0x11e46f804d03ba) (w 0x3ac44c81170641 0x11c3cd81970ef6 0x7465f40479792 0x55400d811d0232)) (q (w 0x9c449181ef15fe 0x213c34e8347096e 0x6941a5844f10f6 0x14a40fc88428103) (w 0x7bc2fe801b0a4e 0xac25b87491246 0x2044f78845108e 0xd2c46f804d034a)))) (q (q (q (w 0x44c433402b808e 0x11c46f8bc90056 0x10d44e386928057 0x2b0c3308bb50552) (w 0x1c643a4873d167e 0x346c11285fd0d56 0x136429481c30806 0x1ddc51c877d0a2e)) (q (w 0xac3c0877f0f12 0xd2c14a88df009a 0xae012810f008e 0x51a023c8df0649) (w 0x27bc4ca88030282 0x26544204047808e 0x2c140e482328103 0x1c4439483f109d6))) (q (q (w 0xd643a18745073e 0x14a40e180830bfa 0x1df400d851709b2 0x50451c8b33198e) (w 0x11c3bf87890ede 0x9401588df009a 0x6c4ca87e48037 0xd4a00dc02511be)) (q (w 0x16b4458402b885e 0x6e012801b0bb6 0x11e10583ef02e1 0x6e00d8b790049) (w 0x25540c6813d02dd 0x17c418a84bb119a 0x208c31983190c36 0x14a411f87a6804b))))) (q (q (q (q (w 0x1834426806110d6 0x203c14a888310fe 0x18a43c3801b10b6 0x43e00d885b10e2) (w 0x6bc13e808919dd 0xfec343876102f2 0x17f4362874907e2 0x162044c0eb0332)) (q (w 0x16615e82a702f6 0x21c4314882300c2 0x18600d885b021e 0x2c15382b705cd) (w 0x18415e820f00b2 0x216c4388629021e 0x2192005c8230036 0x220c02287a711ce))) (q (q (w 0x216c09082951046 0x7843d340598036 0x1663c3887f00b2 0x1e1c02c860d1099) (w 0x1d8202cc01b10b6 0x66428083fb0182 0x99412d852707a2 0x1e9c43284910a9e)) (q (w 0xc41b1873b0f46 0x2aa43e284e1115a 0xbac49f85e9008a 0x216c441800711d6) (w 0x186411831910fe 0x220c03085a31111 0x2243d340619046 0x203c03085291046)))) (q (q (q (w 0x21ac00584fd00b2 0x21fc00d87870062 0x2260d9801880c3 0x208c03088650c66) (w 0x9c2948be280c3 0x17f429882b50586 0x1a1c003819902f2 0x10e44b887470dd6)) (q (w 0x22143d3841d01e6 0x2c43f8877106e 0x3cc21c86e1112a 0x184426841d0f0e) (w 0x92030c01b10b6 0xc642558bdb04ca 0x219427e88230c66 0x2c02c880f00c2))) (q (q (w 0x203c090828d0017 0x9600d885b0f0e 0x17f43a4823b0f4d 0xc44358529016a) (w 0x18a444189ef109a 0x6c42d887f10e2 0x16601287870016 0x1aa435f82490a99)) (q (w 0x19cc33c896112fa 0x20dc2ef814f0cea 0xd8c00d885b10ee 0xc443584fd10fe) (w 0x17a42488a190a9e 0x3ba030c1a51106 0x1c2c0dd867b0cc2 0x13042d28423084a)))))))) (q (q (q (q (q (q (q (w 0x3060d2845916d6 0x8454885d3197d 0x19ec44a872902a6 0x1c2c37f870506f2) (w 0x14ac1fb84c1148a 0x21dc41b80610182 0xd8c00d885b034a 0xc443584fd10fe)) (q (w 0xdec52e825c80c3 0x25f433d88910e4a 0xbbc2a7871d0e32 0x136424884511432) (w 0xc9c08d811f022e 0x7b42b58a708183 0x1a341af884909d2 0xdec67484fb0d92))) (q (q (w 0x19ec448897d0492 0x1c2c38086ff0d82 0x10cc0d288370982 0x136427e887f06c6) (w 0x46c08f803110d6 0x1402077c01b10b6 0x14ac1fb87510c6e 0x18406080ef076e)) (q (w 0x21dc41b88830bd2 0xb1c0d2801b10b6 0xc4435887f06c6 0x1403e406189fa) (w 0x1d1c12786610d52 0x1c5c4f087490e7a 0x18742f0854f0bf2 0x20dc24883270c36)))) (q (q (q (w 0x6c42d81a510ee 0x1c540e684030a52 0x69400d885b170a 0x33a44fa86c4800b) (w 0x191c10681cd000a 0x1842fa85290e2a 0x20dc1b1803110d6 0x12ec195887f10ee)) (q (w 0x13f40d2801b10b6 0x14404884c800b 0x6c42d802500b2 0x1cbc002c00b0f0e) (w 0xa5c0ff4025804a 0x1665168aef0d46 0x6c426789270d95 0x1d8458e841500c3))) (q (q (w 0x21ac06d85290342 0x1e1c255803100a2 0x14432800b10fe 0x182002c0251106) (w 0x27f4003400b8956 0x6c42d8005109a 0x9fc31e82da800b 0x6c066885a804b)) (q (w 0x52030c7870f4e 0x213200ac6450826 0x216c002801505c2 0x2194466880f0036) (w 0x73a00ac82300c2 0xa646b081f10106 0x964118317004a 0xa2411e81810625))))) (q (q (q (q (w 0xff43df8b650e66 0xc5c1458341004a 0x14318882304fe 0x12fa00ac0151046) (w 0x552012c623166e 0x1860d280eb011a 0x1c6175848300e1 0x2b0440781211231)) (q (w 0x216c038862310ca 0x5400287870036 0x1b7203ec7a70922 0x5e45dd80b1077a) (w 0x196c34289030d76 0x124c24a80611496 0xec4365408d81d6 0x1bb442680330aaa))) (q (q (w 0x216c0aa867511ea 0x1e1c07580050036 0x9e40b58a688163 0x2c4033862f0702) (w 0x6c42d8939101e 0x19e002878701d6 0x1f4441808d10ca 0x21dc41b87a70c1e)) (q (w 0x142b3801b10b6 0x1f62488787002a 0x203c002802505d5 0x6c42d87a711fa) (w 0x1cfc24740258f0e 0x5403e80251106 0x963c387a701d6 0xbac03883dd03d1)))) (q (q (q (w 0x9443280050036 0x1e9c2558066800b 0x9443280150c1e 0x41c5064005800a) (w 0x560d588c302ca 0xbac00288230116 0xbc2012c01b1106 0xd0c132826302b6)) (q (w 0xc740d5861d129e 0x5600a800480cf 0x72406482d30ec1 0x3e417f82b50e02) (w 0x140458015109a 0x208c012887f0f4e 0x5413f8b86802b 0x27a00ac823000a))) (q (q (w 0x2fb40c78101020e 0x1c60808204804b 0x25841da8d551001 0x11dc36886bb13fe) (w 0x124c14a819f13f6 0x26c062407d892a 0x91429386c4811b 0x9dc04c81d507e2)) (q (w 0x2840b6810c8133 0x4440c7818b0e66 0x101c017409b8352 0x131c4638174805f) (w 0x2d1405d83f1011e 0x762047c1670306 0xcf430f858314ce 0x864047829b0406)))))) (q (q (q (q (q (w 0x26c01787330bde 0x2404680990646 0x220c04281a90976 0x964589402f8502) (w 0xa942da823d1432 0x2d419382d7054e 0x21609988f103e2 0x2360cf863911f5)) (q (w 0x23e1998b7f0671 0x7344818aab00f9 0xa5419c88290d7e 0x1b4407a82b28133) (w 0x1254249829500fa 0x20d409589c280fb 0x1f4555870b0cc2 0x21dc41b809904d2))) (q (q (w 0x22c407801b10b6 0x270a03ec015000a 0x198441a833902a2 0x216c43b870b0d82) (w 0x54002808b0036 0x21ac407807d0982 0x1f63d3887f0062 0x156c20089db0725)) (q (w 0x266311837f1112 0x250440085e51345 0x27fc1da409b8da2 0x258411787b31002) (w 0x11dc368808f0d76 0x12542498295058a 0x2834038815e811f 0x1d8401781a900ba)))) (q (q (q (w 0xcac43b8837011e 0x21ac00d880f10b6 0x220c04580150062 0x141a287510132) (w 0x38c0b4402f80fa 0x198434382b102ea 0x25433f85fd0e92 0xa5404d88010a66)) (q (w 0x9bc055405d861a 0xa5402e808f845e 0x269401d8a0c80bb 0xa0420b802502fa) (w 0x21c2012c7610352 0x225c06c8697167e 0x73406d85e509f6 0x49435c81e70396))) (q (q (w 0x241c03489a30246 0x20dc1da8c250ece 0x6c42d84bb10ee 0xc4435880f052a) (w 0x26444180150f4e 0x1f400283450ea2 0xdd44ff80fc8077 0x17ec15c81cd0e7a)) (q (w 0x178c2118af51356 0x6c42d883708d2 0x21ac002880f052a 0x38c53540958062) (w 0x198432d88710f66 0x1c2c38082190d62 0xfd439984c30bde 0x1a4c04a805d07a6))))) (q (q (q (q (w 0xcac25d8877106e 0x21ac14a801b10b6 0x1403e83450062 0xc2c18683091106) (w 0xa540478015101e 0x944418015101e 0xc04017803b0612 0x22c1a287510132)) (q (w 0x1f400280150656 0xdac1cf40258f4e 0x940cf87a6805f 0x178c2d34025802a) (w 0x20d44ef89f509fe 0x1d243a18125069e 0x22344e98523097a 0x14a437787010bfa))) (q (q (w 0x39c20e8295013a 0xee003865101f6 0x203c01282eb0179 0x141414340258036) (w 0x17601280050266 0x21203ec19f16dd 0x1f415a84910392 0x2134003802501f2)) (q (w 0x5400d885b00ba 0x563d380050116 0x6dc0fb84ab00cd 0x208c02280050c66) (w 0x14208801510ca 0x96411801510ca 0x156406d86590d75 0x6d4506876102ba)))) (q (q (q (w 0x21ac29481ad199e 0x1400a8865094a 0xbc506404590fe 0x1324174807102ba) (w 0x12ac00c80450d96 0x6b412888830116 0x5443280250f4e 0x71c3b04019800a)) (q (w 0xdc01483590336 0x220c00c884d01f2 0x143d381ad04a2 0x66012801510ca) (w 0x135a012c5611375 0x18bc4c2825f043e 0x544328019035a 0xdc3d34029800a))) (q (q (w 0x18ec4418029109a 0xd6415c81ad0bda 0x640458413073e 0x1600a8865000a) (w 0xcc43bc89ef0ead 0x1400d88df10ba 0x66570881e802b 0x1400d88df0401)) (q (w 0x47c08d80348053 0x26543e4402f9556 0x1dc40438758806f 0x9c116866a808b) (w 0xad41fd83f713ea 0x3e447c895701a6 0x1764ca86d6804f 0x140a48019004e))))))) (q (q (q (q (q (q (w 0x7c01740678696 0x202c406805902f2 0x23f403087010d0a 0xd2c075865b1496) (w 0x724031839a805f 0x210c0e1871506b2 0x21143bb8a390116 0x166002804d132a)) (q (w 0x107401389651015 0xb7202cc34b00b2 0x1644068295132a 0x19c01780050036) (w 0x5a2017c0150052 0x1a540bb80030cfa 0x14a4297883103a2 0x17f42988ab70d16))) (q (q (w 0x1d1c44282c31766 0xad434389710dde 0x3e406388af05fe 0xaac00c805d083a) (w 0xbc0cf8149000a 0xe01480150696 0x286c62983ed04e9 0x26842eb85a90b5e)) (q (w 0x20ba00cc04d102a 0x166c2b78569069a 0x2acc2fd85fd004e 0xbfc4b887190e8e) (w 0xbe07589d911f2 0x52401789950031 0x2bf44644019809a 0x5cc125822905be)))) (q (q (q (w 0x1aec34286e302f2 0x27bc32d8a4b00d2 0x6616380eb0032 0x9c4b887471565) (w 0xd2c01b80f9115e 0x9c6b78784804f 0xa400a80050032 0x2b8402240158006)) (q (w 0x540cc819f033a 0x1e5a001c0050006 0x660038015932a 0x5600c89ef0029) (w 0x194401d835b08dd 0x1e743cb81c3083a 0x1e843ca8a39132a 0x1e7c5708793052a))) (q (q (w 0x6c3cc8029009a 0x35bc3c84019800a 0x1400a87650032 0xc3d2801b0f32) (w 0x214409487ec8007 0x20200ac0050036 0xc3cd80150482 0xcc43bc4003800a)) (q (w 0xc6b28004802b 0x20c03b82068007 0xa1c09e82068033 0x81a00dc2870286) (w 0x124c151401d803a 0x145bc8002804f 0x3c10482ac8007 0xa624381fc800b))))) (q (q (q (q (w 0xbe5e5856100a5 0x15541d8847b0275 0xbdc5e740338066 0x18bc19d8405094e) (w 0x694090853a806f 0x1161f384f28077 0x6e2029c003071d 0x1db202cc0030c66)) (q (w 0x7d410581c104ae 0xc64ca803080bb 0x1ddc3b283f10525 0x81c23580ff06c2) (w 0xfc13d80570416 0xd6418382f501b6 0x243c0ab83e707f2 0xc0c980310a72))) (q (q (w 0x1bd4002817080af 0xc0c980430116 0x81c03f80be800b 0xc424580048087) (w 0x5402b87870976 0x257405c83e2800b 0x7040318cb1073a 0x22c07b804302e2)) (q (w 0x64c1768195050a 0x5400284bb0006 0x49c00b40058f0e 0x208a00bc00305da) (w 0x1402bc78700ca 0x5b45b340058006 0x16c0e28191042a 0x1d440988323055a)))) (q (q (q (w 0x10c0c281710382 0x65406a808b0dea 0x1e1c001819305da 0x1863a383c280b7) (w 0xbb41968189040d 0x5ac02240678006 0x64c0b882ed046a 0xd9417d40458006)) (q (w 0x11419182910352 0x19c02180630262 0x22c0b881c104aa 0xc0c982ed032a) (w 0xc422782eb0c8e 0x1e1c02d84bb0656 0x160018057000a 0x8a408c801f13ad))) (q (q (w 0x554438830d0616 0x31f461286e3029e 0x216c35d86ab0cea 0x2cc17f80d31252) (w 0xc4426806d1106 0x21fc001819910ee 0x11c1818212808b 0xc0c980d504fe)) (q (w 0x52c6b180451046 0xd2c002880f0f4e 0x116018884d10fe 0x149c17c85fd1105) (w 0xd6412684f507ce 0x1c0447a889b1782 0x1e9c16987610346 0xc0c98031109a)))))) (q (q (q (q (q (w 0x16e2dd846080af 0xbb42e8802b0b79 0x16dc230402b8006 0x220c2f4805b0056) (w 0x2134003885b096e 0xdb451840678062 0x45c55c853b0106 0xc8c052819080d3)) (q (w 0xbf418382f501ae 0x440048145001a 0x216c25b806900ce 0x64c17680071106) (w 0xc4426814b1ac6 0x1e9c6b180750006 0xd2c02b8823034a 0xc442680050296))) (q (q (w 0x28e4022856710ee 0x2600186a6800b 0x86a006c00708f9 0xc15d40118006) (w 0x15e00180fe808b 0x412033c0030205 0xc08540698006 0x1c6001824680db)) (q (w 0xbb203ac0030599 0xc14f407d8006 0x20600182f880ff 0x24f2042c0030609) (w 0xc18f40878006 0x2560018670811f 0xe2a04cc0030691 0xc183409d8006)))) (q (q (q (w 0x2860018236813f 0xfe2052c0030755 0xc2a840ab8006 0x2d6001840e8163) (w 0xd5205cc003086d 0xc25740bb8006 0x30600184b4817b 0x116a062c0030a11)) (q (w 0xc2a140cd8006 0x35e001857481ab 0x174206cc00306ad 0xc33740e38006) (w 0x3ae001869081cf 0x2a2067c003019d 0xc12140a98006 0x3ce001826681df))) (q (q (w 0x64a07ac0030211 0xc03240f78006 0x3e6001815880cb 0x61a016c0030059) (w 0xc0ca40fb8006 0x28e00180a281fb 0xc0a07fc00303c9 0xc0c241018006)) (q (w 0x41600181148207 0x74a083c00302ad 0xc09b41098006 0xe001804a8217) (w 0x1f407e89790085 0x28e4432404b81ee 0x1cc0318a75021f 0x1403e80fd0086))))) (q (q (q (q (w 0x1e1a031c0f709fa 0x14031877b11ca 0x18c004887e80c7 0x218c00b804080c7) (w 0x18c00288610ef6 0x18c01b8870802f 0x21fa00bc01711ca 0x18c00b886f009a)) (q (w 0xde002810e802f 0x2ebc03c817f0071 0xdc251862f0dea 0x34a4086403981ee) (w 0x104c317812d055a 0x13605987a68083 0xc4472884d10b6 0x5e01b80170072))) (q (q (w 0x5c02988e51045 0x28e443f4017806e 0x23944074017802e 0x1400b8807101a) (w 0xde3f68882802f 0x213201cc08b0209 0x1e1a029c0311472 0x3417540398072)) (q (w 0xf7c3b0400d8c2a 0x18e07b82d30f4e 0x543c3805f0095 0xaa00ac00510ca) (w 0x245402d85b30b6e 0x221a015c4a3124a 0x2c4435d804b8b3e 0x153c3f9405b981a)))) (q (q (q (w 0x2b9c3b083f10a4e 0x38c0e3839f09ea 0x7bc55c801906da 0x1e9c307805b0612) (w 0x1b9401b84a301ee 0x140a580170ace 0x2bc015811700be 0x216c00a800510ca)) (q (w 0x18c0268822802b 0x5443280390242 0x213400b8567000a 0x4c41140058062) (w 0x1651c80048027 0x160028a39101d 0x220c04f81f104d5 0x1405180f700fe))) (q (q (w 0x3f410340159472 0x1407b807d01ae 0x3dc3c3805d002f 0x1e1200cc0050146) (w 0x6402e801717ea 0x6600280a301ee 0x41a015c0c10009 0x6c2fe803f0a4e)) (q (w 0x216c45789710e8e 0xc600280ff01b6 0xc201bc2310439 0x14c015801517ea) (w 0x34c1dd80368063 0x1a3c3a387a50bfa 0x2f643808971092a 0x216417f88af004e))))))))) (q (q (q (q (q (q (q (w 0x137c01888631066 0x1401680ff01b6 0xac00a80530032 0x7a42f8861a8033) (w 0x104c37a804106e2 0x18bc00280a301ee 0x645ad801910fe 0x424411401980fa)) (q (w 0x64018c0050146 0x5342fd40199472 0x2f644b884910e8e 0x191c42d8865115e) (w 0xcac2b380ff01b6 0x17d40158005005a 0xde02980150032 0x7d415f825703b1))) (q (q (w 0x3dc06b801700e6 0x232a01fc0050146 0x107406d81171a2a 0xcd42b88cf48083) (w 0xb5c16c830903ce 0x14c4297851b0082 0x2ecc55b85fb0bfa 0x1aec37787190e8e)) (q (w 0x1e9c37682ff12e2 0x216c43b803f0f0e 0xdc25d883710e2 0x3fc06d80cf00fe) (w 0x640158005005a 0x5651c8053002a 0x20f440c40198062 0x5c3b8890b0c56)))) (q (q (q (w 0x254084805d102e 0x5401580530032 0x1403f80f70146 0x19c0368206800b) (w 0x1b407c8010802b 0xe443ad401180ea 0x22c0b0805700d2 0x1ec5794017800a)) (q (w 0x3e402181710156 0x4e409781d700d2 0x84200bc08b002e 0x1afc47a86771206) (w 0x81a00cc6bb0d7a 0x3e4022402b80d2 0xb6073820700da 0x21aa018c09301a5))) (q (q (w 0x1943c34037800a 0x58c39582c0807f 0x6b409a80d50083 0x1160eb81608087) (w 0x75a01fc03f1045 0x10606a8041017a 0x332029c6c30b21 0x58450680f90152)) (q (w 0x1e1c21980870116 0x5840f7802a80af 0x12dc09a806f0116 0x15c4268787001a) (w 0x3c25880d88057 0x188c05c83930052 0x2d44414029966e 0x8c035405b90b6))))) (q (q (q (q (w 0x474070835d169e 0x269c13888d702aa 0x21dc1a587a701da 0x6944268517101e) (w 0x21fc27e86e510ca 0xdc015805b0176 0x1e9a011c85b1106 0x1b9443280230032)) (q (w 0xac01b84fd0176 0x213442d888310ee 0xa4175402380b6 0xfdc01d405b889e) (w 0x6944d389fb154a 0x2aac06e80348077 0x19dc48188d70042 0x2eb401d86bd0d7e))) (q (q (w 0x69430081eb0f4e 0x145c09088770696 0x203c441805b10fe 0x8601b80230056) (w 0x2194241836f0f8d 0x113c175805b0042 0x8600288830046 0x8e07a80c50089)) (q (w 0x1ca42e981a90ec1 0x8429485fd0e8a 0x5c43f8517006e 0xdc04580410046) (w 0x219200bc85b0f0e 0x1e1c42d80170086 0x2b640388992802f 0x1d400a8207088e)))) (q (q (q (w 0x34406284271246 0x2b5a011c85b0bea 0x8a4056801f07ae 0x1b8c0aa8bbb0982) (w 0x6414786750e02 0x183c43b82ff01a6 0x21343d3814b1ac6 0x9e410182ca803f)) (q (w 0x7bc18788d90722 0x104c0fd8bf7070a 0xae00284a30c5e 0x2194015828f10fd) (w 0x1374011884d003e 0x52c01b802109fa 0x5e002885b002e 0x4c450680f9017d))) (q (q (w 0x1c0403040238f0e 0xbfc4b886c1092a 0x36c05080c71652 0xae0cf8027083a) (w 0xd624a83770119 0x39458880311001 0x12c3774031853a 0x6ec32784570abe)) (q (w 0x1b4436a89ff0062 0x9c20e8091058a 0xc4a013c035033e 0x8c4cc403184ee) (w 0xac01387610352 0x841a588650f4e 0x203c43b84fd006e 0x15c42687870116)))))) (q (q (q (q (q (w 0x10ec01c4023802e 0xb22011c7870046 0x105400540278a52 0x5403b80270ec2) (w 0x12ac019887f00a2 0x12541fa857a8017 0x14d44688b46804f 0xc3401382c51282)) (q (w 0x9e0d28121059e 0x1b12015cbab1345 0xce04d86dd0a6a 0xce427782270ca5) (w 0x1d243a186c10e22 0x14cc36285fd0772 0x2bdc04d40338066 0xac1868033014e))) (q (q (w 0xd45d6822b004e 0x2192013c12109b2 0x1e9c30780270016 0x842fa80370696) (w 0x203c011814b10ee 0x134426400b802e 0x5c40780230016 0x81c0588a468017)) (q (w 0x23a00bc075002a 0x15411180fb0472 0x5c0fa82d905aa 0x4603f80750022) (w 0x5e00580c110b5 0x86005809d0f0d 0x5c200dc01b0015 0x21fc50c861b0b0a)))) (q (q (q (w 0x17f42fd85290bc2 0x1244002832710d6 0x20c47981171196 0x1c0a58d6300fe) (w 0x1e9c37689710e8e 0x44426801b01f2 0xcac27e84dd0016 0x1e0028021002e)) (q (w 0x216c00380cb10e1 0x30c438400b8f0e 0x2c3c3885b000e 0x31b400a8ad88017) (w 0x155c001838315d6 0x216c05b842700ea 0x220c00f800710e2 0x2dc2ab88650006))) (q (q (w 0x216c003887110d6 0x1c02001c0050016 0x2192008caab111e 0x62400e401780be) (w 0x45c08e8b0d01c2 0x9c425b813f11ae 0x21946b18019134e 0xe0c0f1805f034e)) (q (w 0x203c43588770696 0x21fc42d800710e2 0x52c30787a70006 0xe44180050016) (w 0x21ac25b8abd003d 0x2c0018017000a 0xe003887110b6 0xdd4380852d0731))))) (q (q (q (q (w 0x124457a82530982 0x1e9c10c8a25033e 0xa0c08182210646 0xbac3c3832b0116) (w 0x69c25d844f001a 0x21c42ab800300ae 0xe3430c400b800e 0x158c0ed83290002)) (q (w 0xc45064001842e 0x2840d489990922 0x22544888761009e 0x1d0c1f883f307f6) (w 0x8342fe86c50e7a 0x43d3819f0022 0x2c43f86470a52 0x34175841d0116))) (q (q (w 0xcac3c38057034e 0x1c438886b10ee 0x1400184bb089e 0x3c15681bc8003) (w 0xbc3af81f315ea 0x2e141848491144a 0x12ec19587a70056 0xa444181a50242)) (q (w 0x21c400180010aae 0x2a6a005c80f000e 0x1b04358867b112a 0x36090870b0dfe) (w 0x131a007c1a50982 0x14a008c1a5001a 0xfdc4fd86b90afa 0x6940908bad0022)))) (q (q (q (w 0xc6a008c00f092a 0x15f4351889501d2 0x131c4fd81bf0d72 0x44185800d0622) (w 0x1e9c5d6800f092a 0x694090800710ee 0xc000800b10fe 0x69a005c34b101e)) (q (w 0xc000800b009a 0x21c2000c007101e 0x4432800701e2 0x9cc294832e8017) (w 0x10543e387611106 0xe742a7803d07e2 0x1dc172802512ba 0x183c00a8189070e))) (q (q (w 0x1c438886b00a2 0x15c0a5800110ca 0x36002800b10fe 0x2c000803910c9) (w 0x340d3880f009a 0x21c2000c003000e 0x1c000807f055e 0x40438140018012)) (q (w 0x25a001c27f0c62 0xb41a080770206 0x208c318827f0202 0x1e42680010292) (w 0x220c04084ed153d 0x2e000882311d6 0xc74006c0ef067d 0x2c7413e81af01e6))))))) (q (q (q (q (w 0x2eec06483f10ec2 0x3e000803f1046 0x1e9c0078d1b0e01 0x2134003886b0016) (w 0x2244264007800a 0x208c00388650c66 0x2a5444140078002 0x25a005c0011046)) (q (w 0x84c1a0804701f6 0x9fc31881df0202 0x10e2008c0011046 0x5647a889b152e) (w 0xc7402481af0019 0xfc43b08b1d04fa 0x543808bbb0192 0x4443f8d630f4e))) (q (q (w 0x208c0a5886b0016 0x1c000803f10ca 0xc411400b800a 0x23dc00740038002) (w 0x21fc6b187a7115e 0x2194005885b0006 0x1c000803f0296 0x2e00080130007)) (q (w 0x2c42d812107bd 0xfc02c8761101e 0x1c00188230f4e 0x18c406f40038002) (w 0x54380800e8017 0x21ac4328d630f4e 0x294042803f0296 0x2c43f809901d6)))) (q (w 0x441180030212 0x186a002c005000e 0x143198977094e 0x42405285a90016) (w 0x26407583190216 0x2400088230006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h30 h44 h46 h58 h59 h64 h78 h79 h92 h100 h108 h116 h123 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4050,(R u1 Z3 1),(R u1 Z3 1)⟩,Z983,(R u100 Z2043 100),Z3199⟩,⟨⟨(R u100 Z182 100),Z4163,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1219,Z2366,Z3452⟩,⟨Z489,(R Z1549 u78 78),Z2613,Z3759⟩,⟨(R u79 Z757 79),(R u100 Z1798 100),Z2888,Z3934⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4075,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u57 Z2074 57),(R u127 Z3291 127)⟩,⟨(R u79 Z334 79),(R u121 Z1268 121),Z2413,Z3564⟩,⟨Z522,(R u127 Z1592 127),(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨Z794,(R u37 Z1873 37),(R u57 Z2926 57),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),Z2161,Z3307⟩,⟨Z403,(R Z1338 u92 92),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3619⟩,⟨Z554,(R Z1654 u92 92),Z2794,Z3875⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1915 37),(R u121 Z2974 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R (R Z2219 u108 108) u123 123),Z3339⟩,⟨Z463,(R u21 Z1467 21),Z2547,Z3707⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1735 u36 36),(R u127 Z2849 127),(R Z3915 u60 60)⟩,⟨Z929,(R u101 Z1985 101),Z3105,(R (R Z4031 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u92 92),(R u100 Z2048 100),Z3208⟩,⟨(R u100 Z186 100),Z1223,(R Z2377 u78 78),Z3488⟩,⟨Z501,Z1553,(R Z2619 u59 59),Z3763⟩,⟨(R u79 Z772 79),Z1808,Z2899,Z3938⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4082,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1079 21),(R u121 Z2096 121),(R u127 Z3295 127)⟩,⟨(R Z349 u69 69),(R u121 Z1280 121),(R u79 Z2417 79),Z3572⟩,⟨(R Z534 u15 15),(R u127 (R u79 Z1599 79) 127),Z2764,Z3829⟩,⟨(R u79 Z808 79),(R u101 Z1890 101),(R u121 Z2931 121),(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4119,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),(R Z2167 u108 108),Z3317⟩,⟨(R u65 Z434 65),(R (R Z1363 u28 28) u59 59),Z2475,Z3641⟩,⟨Z558,(R Z1658 u92 92),Z2802,Z3879⟩,⟨Z883,(R u101 Z1936 101),(R u121 Z2978 121),(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z146,Z4141,Z146,Z146⟩,Z1182,Z2276,Z3378⟩,⟨Z470,(R u85 Z1487 85),(R Z2562 u58 58),Z3713⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z1752 100),Z2862,Z3921⟩,⟨Z954,(R u101 Z1996 101),(R u127 (R u121 Z3132 121) 127),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1040 u92 92) u116 116),Z2053,(R u127 Z3245 127)⟩,⟨Z258,Z1232,Z2382,Z3519⟩,⟨(R Z508 u78 78),Z1580,(R (R Z2642 u116 116) u123 123),Z3778⟩,⟨(R u79 Z776 79),(R u100 Z1845 100),(R Z2907 u116 116),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1086 21),(R u121 Z2109 121),(R u127 Z3299 127)⟩,⟨Z371,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u127 (R u79 Z2424 79) 127),Z3579⟩,⟨(R u79 Z543 79),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2768,Z3837⟩,⟨(R u79 Z812 79),(R u101 Z1896 101),(R u121 Z2939 121),Z3988⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),Z2188,Z3322⟩,⟨(R u65 Z443 65),Z1381,(R Z2484 u108 108),Z3661⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2812,Z3899⟩,⟨(R Z906 u20 20),(R u101 Z1941 101),(R u121 Z2982 121),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4151 u60 60),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1197,(R u101 Z2304 101),Z3427⟩,⟨Z474,Z1527,(R Z2588 u116 116),Z3719⟩,⟨(R Z692 u30 30),Z1758,Z2872,Z3925⟩,⟨Z967,Z2011,(R u127 (R u121 Z3144 121) 127),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4070,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1061 85),Z2061,(R u127 (R Z3259 u123 123) 127)⟩,⟨Z285,(R u57 Z1245 57),(R (R Z2408 u15 15) u63 63),Z3525⟩,⟨Z515,(R u127 Z1586 127),(R u37 (R u21 Z2710 21) 37),Z3786⟩,⟨Z790,(R (R u100 Z1867 100) u116 116),(R Z2911 u116 116),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4098 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3303⟩,⟨Z399,Z1331,(R u127 (R u79 Z2428 79) 127),Z3614⟩,⟨Z547,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2790,Z3868⟩,⟨Z823,(R u37 Z1906 37),(R u121 Z2943 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),(R (R Z2195 u44 44) u59 59),Z3328⟩,⟨Z455,(R (R Z1391 u92 92) u123 123),(R u57 Z2490 57),Z3668⟩,⟨Z602,Z1712,Z2839,Z3903⟩,⟨Z923,(R u37 Z1969 37),(R (R (R Z3101 u92 92) u108 108) u123 123),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z178,(R Z4157 u60 60),Z178,Z178⟩,Z1214,Z2325,Z3437⟩,⟨Z478,Z1539,Z2592,Z3752⟩,⟨(R (R Z697 u30 30) u46 46),Z1785,(R Z2883 u64 64),Z3930⟩,⟨Z971,Z2026,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4054,(R u1 Z5 1),(R u1 Z5 1)⟩,Z988,(R u100 Z2044 100),Z3205⟩,⟨⟨(R u100 Z183 100),(R Z4165 u60 60),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1220,Z2367,Z3454⟩,⟨Z495,(R Z1550 u78 78),(R Z2615 u59 59),Z3760⟩,⟨(R u79 Z761 79),(R u100 Z1799 100),Z2893,Z3935⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4076 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),(R u127 Z3292 127)⟩,⟨(R u79 Z335 79),(R u121 Z1271 121),(R u127 Z2414 127),Z3566⟩,⟨Z528,(R u127 (R u79 Z1595 79) 127),(R u101 (R u85 Z2745 85) 101),Z3825⟩,⟨Z795,(R u37 Z1875 37),(R u57 Z2927 57),(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z87,Z4116,Z87,Z87⟩,(R u85 Z1112 85),(R Z2164 u108 108),Z3309⟩,⟨Z404,Z1339,(R (R Z2459 u46 46) u64 64),Z3620⟩,⟨(R u79 Z555 79),(R Z1655 u92 92),Z2795,Z3876⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),(R u121 Z2975 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R (R Z2220 u108 108) u123 123),Z3341⟩,⟨Z465,(R u85 Z1475 85),Z2551,Z3708⟩,⟨(R (R Z616 u92 92) u108 108),(R u100 Z1749 100),(R u127 Z2850 127),Z3916⟩,⟨Z930,(R u101 Z1986 101),(R u57 Z3111 57),(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4059,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1037 u92 92) u116 116),(R u100 Z2049 100),Z3209⟩,⟨(R u100 Z187 100),Z1225,(R Z2378 u78 78),Z3491⟩,⟨Z505,Z1554,Z2636,Z3764⟩,⟨(R u79 Z773 79),Z1809,Z2900,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4083,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),(R u121 Z2100 121),(R u127 Z3296 127)⟩,⟨Z353,Z1288,(R u127 (R u79 Z2418 79) 127),Z3574⟩,⟨(R u79 Z539 79),Z1606,Z2765,Z3830⟩,⟨(R u79 Z809 79),(R u101 Z1891 101),(R u121 Z2932 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4120,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),Z2168,Z3318⟩,⟨(R u65 Z437 65),(R (R Z1364 u28 28) u59 59),Z2477,Z3645⟩,⟨Z565,(R u37 (R u1 Z1666 1) 37),Z2803,Z3881⟩,⟨Z901,(R u101 Z1937 101),(R u121 Z2979 121),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4145 u60 60),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1190,(R u37 Z2287 37),Z3380⟩,⟨Z471,(R u85 Z1488 85),(R Z2563 u58 58),Z3715⟩,⟨(R u79 Z657 79),(R u100 Z1753 100),Z2863,(R Z3922 u20 20)⟩,⟨Z956,(R u101 Z1997 101),(R u121 Z3137 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4066,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1041 u92 92) u116 116),(R u100 Z2054 100),(R u127 Z3246 127)⟩,⟨Z261,Z1235,Z2383,Z3521⟩,⟨(R Z510 u78 78),(R u127 Z1583 127),(R (R Z2644 u116 116) u123 123),Z3780⟩,⟨Z777,(R u100 Z1851 100),(R Z2908 u116 116),(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4095,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),Z2117,(R u127 Z3300 127)⟩,⟨Z372,(R (R Z1312 u28 28) u58 58),(R u127 Z2425 127),Z3610⟩,⟨(R u79 Z544 79),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2770,Z3854⟩,⟨(R u79 Z813 79),(R u101 Z1898 101),(R u121 Z2940 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4125,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),Z3323⟩,⟨(R u65 Z446 65),Z1384,(R Z2486 u108 108),Z3663⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2813,(R Z3900 u20 20)⟩,⟨Z920,Z1958,Z2998,(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z175,Z4152,Z175,Z175⟩,Z1202,(R u101 Z2310 101),Z3432⟩,⟨Z475,Z1530,(R Z2589 u116 116),Z3721⟩,⟨(R (R Z694 u30 30) u46 46),Z1763,Z2875,Z3926⟩,⟨Z968,Z2019,(R u121 Z3150 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4071,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),Z2064,(R u127 (R Z3260 u123 123) 127)⟩,⟨Z286,(R u57 Z1248 57),Z2409,Z3545⟩,⟨Z516,(R u127 Z1588 127),(R u37 (R u21 Z2716 21) 37),Z3789⟩,⟨Z791,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z2923 57),(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4099,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),Z3304⟩,⟨Z400,(R Z1335 u92 92),Z2435,Z3615⟩,⟨Z548,Z1647,Z2791,Z3871⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),(R u121 Z2944 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4130 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R Z2196 u59 59),Z3331⟩,⟨Z459,(R (R Z1392 u92 92) u123 123),(R u121 Z2516 121),Z3670⟩,⟨(R Z612 u92 92),Z1729,(R u127 Z2840 127),Z3905⟩,⟨Z924,(R u37 Z1970 37),(R (R (R (R Z3102 u92 92) u108 108) u116 116) u123 123),(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z179,Z4158,Z179,Z179⟩,Z1215,Z2356,Z3439⟩,⟨Z479,Z1541,(R Z2593 u116 116),Z3755⟩,⟨(R u79 Z751 79),(R Z1788 u36 36),(R Z2884 u64 64),Z3931⟩,⟨Z972,Z2031,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4055,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1018,Z2045,Z3206⟩,⟨Z184,Z1221,Z2369,Z3456⟩,⟨Z499,(R Z1551 u78 78),(R Z2616 u59 59),Z3761⟩,⟨(R u79 Z767 79),(R u100 Z1800 100),Z2894,Z3936⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4077,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u57 Z2080 57),(R u127 Z3293 127)⟩,⟨(R u79 Z343 79),(R u121 Z1274 121),(R u79 Z2415 79),Z3569⟩,⟨Z532,(R u127 Z1597 127),(R u101 (R u85 Z2746 85) 101),Z3826⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z88,Z4117,Z88,Z88⟩,Z1128,(R Z2165 u108 108),Z3310⟩,⟨Z405,(R Z1340 u92 92),(R (R Z2460 u44 44) u64 64),Z3632⟩,⟨(R u79 Z556 79),Z1656,Z2796,Z3877⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1933 101),(R u121 Z2976 121),Z4013⟩⟩,⟨⟨⟨Z139,(R Z4138 u60 60),Z139,Z139⟩,(R u85 Z1171 85),(R (R Z2221 u108 108) u123 123),Z3351⟩,⟨Z466,(R u85 Z1481 85),Z2557,Z3710⟩,⟨(R (R Z617 u92 92) u108 108),(R u100 Z1750 100),Z2855,(R Z3918 u78 78)⟩,⟨Z934,(R u101 Z1987 101),(R u57 Z3112 57),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4061,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1038 u116 116),(R u100 Z2050 100),Z3210⟩,⟨Z188,Z1226,(R Z2379 u78 78),Z3505⟩,⟨(R Z506 u78 78),Z1558,Z2639,Z3775⟩,⟨(R u79 Z774 79),Z1811,Z2901,(R (R Z3943 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4087,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1082 21),(R u121 Z2102 121),(R u127 Z3297 127)⟩,⟨Z365,(R (R Z1309 u28 28) u30 30),(R u127 Z2420 127),Z3575⟩,⟨Z541,Z1614,Z2766,Z3832⟩,⟨(R u79 Z810 79),(R u101 Z1894 101),(R u121 Z2933 121),Z3983⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4121 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),(R Z2169 u108 108),Z3319⟩,⟨(R u65 Z440 65),(R (R Z1365 u28 28) u59 59),(R Z2482 u108 108),Z3649⟩,⟨(R Z587 u44 44),(R u37 (R u1 Z1672 1) 37),Z2804,Z3895⟩,⟨Z903,(R u101 Z1939 101),(R u121 Z2980 121),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4146,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1191,(R u37 Z2291 37),Z3399⟩,⟨Z472,(R u85 Z1493 85),(R Z2565 u58 58),Z3716⟩,⟨(R u79 Z660 79),(R u100 Z1754 100),Z2869,Z3923⟩,⟨(R Z957 u20 20),(R u101 Z1998 101),(R u121 Z3138 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4068,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z2055 100),(R u127 Z3247 127)⟩,⟨Z262,(R u57 Z1239 57),Z2387,Z3522⟩,⟨(R Z511 u78 78),Z1584,(R (R Z2645 u116 116) u123 123),Z3783⟩,⟨Z788,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2909,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4096,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),Z2126,Z3301⟩,⟨Z378,(R (R Z1313 u30 30) u58 58),(R u79 Z2426 79),Z3612⟩,⟨(R u79 Z545 79),(R (R Z1630 u30 30) u64 64),Z2771,Z3861⟩,⟨Z821,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z3995⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4126,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),Z3325⟩,⟨(R u65 Z447 65),(R (R Z1389 u92 92) u123 123),(R Z2487 u108 108),Z3665⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),(R Z2832 u63 63),Z3901⟩,⟨Z921,(R u37 Z1959 37),(R (R (R Z3099 u108 108) u116 116) u123 123),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4155,(R u100 Z176 100),(R u100 Z176 100)⟩,(R Z1205 u20 20),(R u101 Z2311 101),Z3433⟩,⟨Z476,Z1533,(R Z2590 u116 116),Z3722⟩,⟨(R (R Z695 u30 30) u46 46),Z1765,Z2878,Z3927⟩,⟨Z969,Z2020,Z3158,Z4043⟩⟩⟩,⟨⟨⟨⟨Z35,Z4072,Z35,Z35⟩,(R u85 Z1064 85),(R u57 Z2067 57),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R (R Z298 u69 69) u78 78),(R u57 Z1251 57),(R u127 Z2411 127),Z3546⟩,⟨Z520,(R u127 (R u79 Z1589 79) 127),(R u37 (R u21 Z2720 21) 37),Z3792⟩,⟨Z792,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z2924 57),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R (R Z2142 u46 46) u58 58),Z3305⟩,⟨Z401,(R Z1336 u92 92),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3616⟩,⟨(R u79 Z550 79),Z1648,Z2792,Z3873⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1909 37),(R (R u121 Z2945 121) u123 123),Z4008⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),Z2214,Z3333⟩,⟨Z460,(R Z1393 u123 123),Z2537,Z3689⟩,⟨(R Z613 u108 108),Z1732,(R u127 Z2841 127),Z3907⟩,⟨Z925,(R u37 Z1971 37),(R (R (R (R Z3103 u92 92) u108 108) u116 116) u123 123),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4159,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1216,Z2358,Z3446⟩,⟨Z480,Z1544,Z2594,Z3756⟩,⟨(R u79 Z755 79),(R u100 Z1796 100),(R Z2885 u64 64),Z3932⟩,⟨Z980,(R Z2034 u36 36),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R Z4047 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4056,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1027,Z2047,Z3207⟩,⟨(R u100 Z185 100),Z1222,Z2372,Z3458⟩,⟨Z500,(R Z1552 u78 78),(R Z2618 u59 59),Z3762⟩,⟨(R u79 Z771 79),(R u100 Z1801 100),Z2895,(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4081,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1077 21),(R u121 Z2093 121),(R u127 Z3294 127)⟩,⟨(R u79 Z344 79),(R u121 Z1277 121),(R u127 Z2416 127),Z3570⟩,⟨(R Z533 u15 15),(R u127 (R u79 Z1598 79) 127),Z2753,Z3827⟩,⟨Z797,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3958 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4118,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R Z2166 u108 108),Z3316⟩,⟨(R u1 Z417 1),Z1341,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3635⟩,⟨(R u79 Z557 79),(R Z1657 u92 92),Z2797,Z3878⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),(R u121 Z2977 121),Z4014⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,Z1180,(R Z2222 u123 123),Z3352⟩,⟨Z469,(R u85 Z1482 85),Z2560,Z3712⟩,⟨Z618,(R u100 Z1751 100),Z2859,Z3920⟩,⟨Z936,(R u101 Z1995 101),(R Z3129 u63 63),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4062 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1039 u92 92) u116 116),Z2051,(R u127 Z3241 127)⟩,⟨Z247,Z1227,(R Z2381 u78 78),Z3517⟩,⟨(R Z507 u78 78),(R (R Z1579 u15 15) u63 63),(R (R Z2641 u116 116) u123 123),Z3776⟩,⟨(R u79 Z775 79),Z1817,(R Z2906 u116 116),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4089,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),(R u121 Z2106 121),(R u127 Z3298 127)⟩,⟨Z366,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u79 Z2421 79),Z3578⟩,⟨Z542,(R (R Z1627 u28 28) u30 30),Z2767,Z3833⟩,⟨(R u79 Z811 79),(R u101 Z1895 101),(R u121 Z2934 121),Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),Z2170,Z3321⟩,⟨(R u65 Z441 65),(R (R Z1366 u28 28) u59 59),(R Z2483 u108 108),Z3651⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2806,(R Z3896 u78 78)⟩,⟨(R Z904 u20 20),(R u101 Z1940 101),(R u121 Z2981 121),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z172,Z4150,Z172,Z172⟩,Z1196,(R u37 Z2296 37),Z3412⟩,⟨Z473,Z1496,(R Z2566 u58 58),Z3718⟩,⟨(R (R Z669 u69 69) u78 78),Z1755,Z2871,Z3924⟩,⟨(R Z959 u20 20),(R u101 Z2000 101),(R u127 (R u121 Z3143 121) 127),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4069,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1060 85),(R u100 Z2056 100),(R u127 (R Z3258 u123 123) 127)⟩,⟨(R Z270 u5 5),(R u57 Z1242 57),(R (R Z2406 u15 15) u63 63),Z3524⟩,⟨Z512,(R u79 Z1585 79),Z2648,Z3784⟩,⟨Z789,(R (R u100 Z1866 100) u108 108),(R Z2910 u116 116),(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4097 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1105 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3302⟩,⟨Z396,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u127 (R u79 Z2427 79) 127),Z3613⟩,⟨Z546,(R (R Z1631 u28 28) u64 64),Z2776,Z3866⟩,⟨Z822,Z1905,(R u121 Z2942 121),Z3996⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4127,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R (R Z2194 u44 44) u59 59),Z3327⟩,⟨(R u65 Z450 65),(R (R Z1390 u92 92) u123 123),Z2488,Z3666⟩,⟨Z593,(R u101 (R u65 Z1704 65) 101),(R u127 Z2837 127),Z3902⟩,⟨Z922,(R u37 Z1960 37),(R (R (R Z3100 u92 92) u116 116) u123 123),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4156 u60 60),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1213,(R u101 Z2320 101),Z3434⟩,⟨Z477,Z1537,(R Z2591 u116 116),Z3724⟩,⟨(R (R Z696 u30 30) u46 46),Z1782,(R Z2880 u64 64),Z3929⟩,⟨Z970,Z2025,(R (R (R Z3179 u46 46) u58 58) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4073,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1065 85),(R u57 Z2070 57),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u79 Z331 79),(R u121 Z1265 121),(R u79 Z2412 79),Z3563⟩,⟨Z521,(R u79 Z1591 79),(R u101 (R u85 Z2736 85) 101),Z3816⟩,⟨Z793,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u57 Z2925 57),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3306⟩,⟨Z402,(R Z1337 u92 92),(R (R Z2457 u44 44) u46 46),Z3618⟩,⟨(R u79 Z551 79),(R Z1653 u92 92),Z2793,Z3874⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1912 37),(R u121 Z2973 121),Z4010⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R (R Z2217 u108 108) u123 123),Z3337⟩,⟨Z462,(R u21 Z1461 21),Z2541,Z3696⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1734 u36 36),Z2842,Z3908⟩,⟨Z927,(R u37 Z1972 37),(R (R (R Z3104 u92 92) u108 108) u116 116),(R Z4030 u20 20)⟩⟩,⟨⟨⟨Z181,(R Z4162 u60 60),Z181,Z181⟩,Z1217,Z2361,Z3447⟩,⟨Z488,(R Z1547 u78 78),Z2610,Z3758⟩,⟨(R u79 Z756 79),(R u100 Z1797 100),Z2887,Z3933⟩,⟨Z982,(R u100 Z2042 100),Z3187,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
