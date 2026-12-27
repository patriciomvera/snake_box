import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2695618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 57349) (lf 57349)) (lf 319523) (lf 55531042021381) (lf 61029808365607)) (node (node (lf 6198790635083801870468) (lf 131951596797976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 14832738445) (lf 13577312604388730732592)) (node (node (lf 117108525703317) (lf 12080144436) (lf 117108525703317) (lf 117108525703317)) (lf 12282405043) (lf 1531274456545656852) (lf 141303956119745)) (node (node (lf 981886983818403986) (lf 15772336214) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094074909) (lf 6510338135) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (lf 99517145063557) (lf 12027664488512300269574) (lf 1925227)) (node (node (lf 113261375774854) (lf 15771861020) (lf 113261375774854) (lf 113261375774854)) (lf 8707709976289488437388) (lf 16040714439) (lf 679987)) (node (node (lf 3691192343) (lf 123157516910646) (lf 3691192343) (lf 3691192343)) (lf 846776247694688404) (lf 135804653068487) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 131956831289446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362592311) (lf 53332690051153) (lf 3244363))) (node (node (node (lf 1105927) (lf 10939924496) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 114362498449544) (lf 110016382146554406048989228)) (node (node (lf 14161191059) (lf 14228414548) (lf 14161191059) (lf 14161191059)) (lf 16040452239) (lf 123709085573265) (lf 16712114389)) (node (node (lf 118209782161559) (lf 131954281152576) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579116744491030) (lf 16846151899) (lf 3440927)) (node (lf 6509830173) (lf 1581121) (lf 1013431976714698912) (lf 3473751))) (node (node (node (lf 1188959098322862084) (lf 85772107743256) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 92919873962120) (lf 1679437) (lf 132507192058063)) (node (node (lf 46730922074117) (lf 12080971828) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833321) (lf 6107619411) (lf 17181909236)) (node (node (lf 720660063086346376) (lf 16107044931) (lf 720660063086346376) (lf 720660063086346376)) (lf 16845889723) (lf 6241820749) (lf 3227955)) (node (lf 53330676293649) (lf 869299194305052832) (lf 59930162274341) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 15369609413) (lf 13208364209916567371814)) (node (node (lf 42333143965709) (lf 11275567132) (lf 42333143965709) (lf 42333143965709)) (lf 4094009381) (lf 5436465223) (lf 132507191877809)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 990909030104334484) (lf 141303889002688)) (node (node (lf 33537319477269) (lf 126458870415456) (lf 33537319477269) (lf 33537319477269)) (lf 106115557187741) (lf 6376087639) (lf 3506497))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 13893165191) (lf 1941739)) (node (node (lf 6493974569610265067656) (lf 1376419) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449485359) (lf 1712209) (lf 2007267)) (node (node (lf 47832447000599) (lf 15772074038) (lf 47832447000599) (lf 47832447000599)) (lf 9002857884217955877012) (lf 1108007568553951382) (lf 3227913)) (node (node (lf 4228128791) (lf 2031723) (lf 4228128791) (lf 4228128791)) (lf 532543) (lf 12986944728738600452128) (lf 3178833))) (node (node (node (lf 4764917767) (lf 105562780467216) (lf 4764917767) (lf 4764917767)) (lf 127005338427527) (lf 647245) (lf 130307497500845)) (node (node (lf 14161240211) (lf 15033720928) (lf 14161240211) (lf 14161240211)) (lf 62125695688721) (lf 132506252353741) (lf 16443416757)) (node (node (lf 963853893275631750) (lf 14362001475) (lf 963853893275631750) (lf 963853893275631750)) (lf 1107989974220161174) (lf 9224371956933029675162) (lf 3211559)) (node (lf 4362346513) (lf 1441187619047702560) (lf 1859683) (lf 3178845))) (node (node (node (lf 10268778631) (lf 98966247473176) (lf 10268778631) (lf 10268778631)) (lf 483375) (lf 5436448781) (lf 1080995317913600174)) (node (node (lf 46732801122309) (lf 1597608) (lf 46732801122309) (lf 46732801122309)) (lf 106114751733905) (lf 14698586323) (lf 25502253148)) (node (node (lf 87971199107208) (lf 117661971955796) (lf 87971199107208) (lf 87971199107208)) (lf 35738222026805) (lf 123709890978005) (lf 3424565)) (node (lf 106113677893777) (lf 1153027620096835744) (lf 13134568224772871192612) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 15369543813) (lf 131407143297191)) (node (node (lf 95118293049477) (lf 10469531676) (lf 95118293049477) (lf 95118293049477)) (lf 12685025453) (lf 6375989319) (lf 141303419117745)) (node (node (lf 6641530511650192507012) (lf 15772057652) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661834773) (lf 1098999269653250196) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 16644833376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115557073053) (lf 6376054863) (lf 3227973))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 127008023109831) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 12215148598) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468943) (lf 53331750395921) (lf 2023651)) (node (node (lf 3691175943) (lf 13087801408) (lf 3691175943) (lf 3691175943)) (lf 34638307680279) (lf 1794139) (lf 3408153)) (node (lf 6375858199) (lf 516151) (lf 1585320401323032608) (lf 3391829))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (lf 8486322024707295297670) (lf 1794253) (lf 7584211047)) (node (node (lf 29138736029715) (lf 15436374118) (lf 29138736029715) (lf 29138736029715)) (lf 11215908654132681342992) (lf 15101206673) (lf 16577781975)) (node (node (lf 10330320810210796666888) (lf 15301640259) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4228358203) (lf 53332555816989) (lf 3195179)) (node (lf 35736342732825) (lf 106115691421857) (lf 8634112179769926238370) (lf 3408225))) (node (node (node (lf 9731907717) (lf 13087473688) (lf 9731907717) (lf 9731907717)) (lf 1532077) (lf 7315628109) (lf 62129856946225)) (node (node (lf 86321931657363) (lf 15302197348) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320592) (lf 14698569875) (lf 208914457788476)) (node (node (lf 6107144219) (lf 14227955796) (lf 6107144219) (lf 6107144219)) (lf 4094124061) (lf 123709890928797) (lf 3359031)) (node (lf 123705863905425) (lf 680003) (lf 1099004218327990436) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 10773348923200854310916) (lf 8412670172895966150788) (lf 1108012517094375590)) (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611185293) (lf 14027448519) (lf 1153054011731607728)) (node (node (lf 1677910035) (lf 12214362166) (lf 1677910035) (lf 1677910035)) (lf 1387137825643986964) (lf 1540282755446358038) (lf 3260675)) (node (node (lf 121508719730843) (lf 131956697071716) (lf 121508719730843) (lf 121508719730843)) (lf 1564735) (lf 123710025162959) (lf 3293511))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (lf 10847144907794593103878) (lf 13356277897) (lf 7584194637)) (node (node (lf 1812127763) (lf 1597475) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 15101206735) (lf 1859763)) (node (node (lf 100615582834835) (lf 125357211287616) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036711974) (lf 12765570287955625000986) (lf 3277083)) (node (lf 1318945) (lf 105565935583414) (lf 141302345474257) (lf 3539285))) (node (node (node (lf 13356032135) (lf 9664552976) (lf 13356032135) (lf 13356032135)) (lf 97318121808009) (lf 1925327) (lf 7584210991)) (node (node (lf 15944596496389) (lf 16107044899) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849705) (lf 1728595) (lf 140754200477940)) (node (node (lf 1261025489527685128) (lf 876611) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12819341499) (lf 6510321749) (lf 3326251)) (node (lf 53330676293661) (lf 106115557105825) (lf 59930162520133) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 125354526933016) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 14832738501) (lf 13577312605488510992464)) (node (node (lf 117108525670547) (lf 16107503728) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 1531274456545771588) (lf 210014103650366)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 35738221912093) (lf 1826911) (lf 3506487)) (node (lf 1008911880453062800) (lf 1728707) (lf 57731273482279) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (lf 417827) (lf 11953868503918561476612) (lf 56631493189671)) (node (node (lf 1155085) (lf 16644243480) (lf 1155085) (lf 1155085)) (lf 3288703013) (lf 15906480269) (lf 141303419363565)) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 121510330785989) (lf 141303419248833)) (node (node (lf 119859250946194) (lf 131955757547606) (lf 119859250946194) (lf 119859250946194)) (lf 4094009373) (lf 6510338135) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 125906229469349) (lf 12027736546106338197510) (lf 893035)) (node (node (lf 44533509398543) (lf 131951865233436) (lf 44533509398543) (lf 44533509398543)) (lf 1433647) (lf 13893165199) (lf 203416228479026)) (node (node (lf 5838675991) (lf 125356540198966) (lf 5838675991) (lf 5838675991)) (lf 1098981675319574692) (lf 135804653068439) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 16644882534) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362592311) (lf 53332689952801) (lf 3260747))) (node (node (node (lf 2617319431) (lf 11275468816) (lf 2617319431) (lf 2617319431)) (lf 127005875314855) (lf 13289160840) (lf 132507057823949)) (node (node (lf 10403111059) (lf 14362001443) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 15101206733) (lf 16712114357)) (node (node (lf 118209782145171) (lf 16644571200) (lf 118209782145171) (lf 118209782145171)) (lf 105015642841255) (lf 14967070875) (lf 3490079)) (node (lf 2214797329) (lf 35738356260913) (lf 1153045214564941984) (lf 3490135))) (node (node (node (lf 92918464454791) (lf 10200834072) (lf 92918464454791) (lf 92918464454791)) (lf 96768366002312) (lf 5436448837) (lf 132507192058031)) (node (node (lf 46732801155093) (lf 12215189558) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 5839151123) (lf 16846119099)) (node (node (lf 720660063086346376) (lf 16107724912) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824091) (lf 6241820701) (lf 3309875)) (node (lf 88521223381137) (lf 1153027620231151792) (lf 13134568226422340206660) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 1466531) (lf 13758931077) (lf 13208337187768711561254)) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 6376005711) (lf 141303419347153)) (node (node (lf 117108525670533) (lf 125356405981236) (lf 117108525670533) (lf 117108525670533)) (lf 12550824083) (lf 1098999269653364884) (lf 141303352131776)) (node (node (lf 51129505521685) (lf 15033262176) (lf 51129505521685) (lf 51129505521685)) (lf 103916399665309) (lf 6376087639) (lf 3522881))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (lf 6641602578041397330052) (lf 15503909063) (lf 1958123)) (node (node (lf 7674566190327676371080) (lf 12080021539) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228243495) (lf 62128917192783) (lf 2007251)) (node (node (lf 3691175955) (lf 131953610063926) (lf 3691175955) (lf 3691175955)) (lf 1098981675319459988) (lf 1108003719927611542) (lf 3178773)) (node (node (lf 6375858209) (lf 2031851) (lf 6375858209) (lf 6375858209)) (lf 4228341815) (lf 1585320401457348640) (lf 3211601))) (node (node (node (lf 4765048839) (lf 9664225296) (lf 4765048839) (lf 4765048839)) (lf 127005875298439) (lf 12175328519692063703106) (lf 1080994218401956012)) (node (node (lf 7748434236364146507923) (lf 15301640227) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605713) (lf 123709085556881) (lf 16712130791)) (node (node (lf 963870385950048390) (lf 14362894422) (lf 963870385950048390) (lf 963870385950048390)) (lf 1107986125593821334) (lf 1810525) (lf 3227943)) (node (lf 6509830161) (lf 11806208975238779502624) (lf 6913040483) (lf 3342685))) (node (node (node (lf 11342520455) (lf 100065759117336) (lf 11342520455) (lf 11342520455)) (lf 10994736881380318609442) (lf 6241755205) (lf 1076488969238724782)) (node (node (lf 83417800140907063963435012) (lf 14228455508) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607913) (lf 14295916691) (lf 25502253116)) (node (node (lf 87971199090824) (lf 123159530176596) (lf 87971199090824) (lf 87971199090824)) (lf 35738222026781) (lf 123709890977949) (lf 3473717)) (node (lf 123705863938193) (lf 1597507) (lf 1099008066820260036) (lf 3506533)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 125908377247941) (lf 1108016365720846534)) (node (node (lf 112710479093893) (lf 13087506460) (lf 112710479093893) (lf 112710479093893)) (lf 11879686285) (lf 7449731143) (lf 1153054011731837136)) (node (node (lf 7822122132367603810436) (lf 131953475846196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 29140480991253) (lf 1761367) (lf 3195139)) (node (node (lf 85837127663781805736230924) (lf 126459138850916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103915996946589) (lf 778327) (lf 3293509))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 118211393151111) (lf 7584194661)) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 62128917192721) (lf 2023635)) (node (node (lf 5838659591) (lf 116561118134336) (lf 5838659591) (lf 5838659591)) (lf 30239992635415) (lf 6376104027) (lf 3424537)) (node (lf 10551960982613844508694) (lf 516143) (lf 141302345490653) (lf 3424597))) (node (node (node (lf 10134610055) (lf 123154966773776) (lf 10134610055) (lf 10134610055)) (lf 97318121824421) (lf 1925325) (lf 62129856897103)) (node (node (lf 46730922074131) (lf 1925155) (lf 46730922074131) (lf 46730922074131)) (lf 11216124826914795126800) (lf 16174948497) (lf 16577781943)) (node (node (lf 10330320810210796666888) (lf 15302418532) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4094124083) (lf 6241869909) (lf 3244331)) (node (lf 53328528777241) (lf 141300197744829) (lf 1876069) (lf 3440993))) (node (node (node (lf 92919001325701) (lf 116558433779736) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 14027432133) (lf 62129856913489)) (node (node (lf 99516071190675) (lf 15436415078) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 1744981) (lf 25636487262)) (node (node (lf 10404369013426366930962) (lf 15772319828) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738221977645) (lf 123709890863261) (lf 3408183)) (node (lf 123708011454617) (lf 811075) (lf 9003074083391570215076) (lf 3457383)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413531813) (lf 1630279) (lf 1108016365720617126)) (node (node (lf 1171471) (lf 125354795368476) (lf 1171471) (lf 1171471)) (lf 15906218149) (lf 14966989007) (lf 1153054011597390000)) (node (node (lf 30238247673875) (lf 13087719478) (lf 30238247673875) (lf 30238247673875)) (lf 11363464594523139899412) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 121508719763613) (lf 16644866148) (lf 121508719763613) (lf 121508719763613)) (lf 35738356244535) (lf 123160269373646) (lf 3342663))) (node (node (node (lf 13221666949) (lf 83572547584016) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 14027382921) (lf 7584194605)) (node (node (lf 10134659219) (lf 1335363) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 16174948559) (lf 1728691)) (node (node (lf 118207768879251) (lf 126456722931776) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036711958) (lf 14967087323) (lf 3293467)) (node (lf 2214830105) (lf 105565935583406) (lf 141302345474209) (lf 3359063))) (node (node (node (lf 1122313) (lf 15771762704) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 1794243) (lf 7449927759)) (node (node (lf 29139004497941) (lf 16107462768) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 5839167571) (lf 140754200477940)) (node (node (lf 1261025489527668744) (lf 1925187) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12685107355) (lf 53332555767837) (lf 3178801)) (node (lf 35736342700049) (lf 141300197728433) (lf 59930162520101) (lf 3539297))) (node (node (node (lf 10268844169) (lf 126454038577176) (lf 10268844169) (lf 10268844169)) (lf 1532067) (lf 15906480325) (lf 13577312605488510992432)) (node (node (lf 117110136283283) (lf 2031784) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 1531274456545771540) (lf 210014103650366)) (node (node (lf 102265051635858) (lf 125358687682646) (lf 102265051635858) (lf 102265051635858)) (lf 4362575917) (lf 53332690034775) (lf 3522871)) (node (lf 1008911880453030032) (lf 1859779) (lf 61029942616135) (lf 3285391))))) (node (node (node (node (node (lf 548871) (lf 3457393) (lf 548871) (lf 548871)) (lf 811043) (lf 11953940561512599404548) (lf 61029808136231)) (node (node (lf 15944059559941) (lf 10469269532) (lf 15944059559941) (lf 15944059559941)) (lf 4094042157) (lf 8707854109071898083468) (lf 141303419363537)) (node (node (lf 117108257235077) (lf 116560312827956) (lf 117108257235077) (lf 117108257235077)) (lf 12148170899) (lf 121510330671253) (lf 141303889133792)) (node (node (lf 1286173) (lf 16644751446) (lf 1286173) (lf 1286173)) (lf 95507501207548606221221916) (lf 6510338127) (lf 3408193))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 14430101703) (lf 909419)) (node (node (lf 44533509398537) (lf 16644276252) (lf 44533509398537) (lf 44533509398537)) (lf 3288719399) (lf 16040845519) (lf 2023669)) (node (node (lf 30238247673863) (lf 126456051843126) (lf 30238247673863) (lf 30238247673863)) (lf 1098981675319574676) (lf 1108007568553951430) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 16107044971) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362592303) (lf 53332555735073) (lf 3293515))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (lf 127004935774343) (lf 13960265864) (lf 132507057823917)) (node (node (lf 12013723795) (lf 14362632278) (lf 12013723795) (lf 12013723795)) (lf 35737416622097) (lf 16174948557) (lf 16443547861)) (node (node (lf 118209782145159) (lf 14227767363) (lf 118209782145159) (lf 118209782145159)) (lf 855784546461073558) (lf 14698569883) (lf 3522847)) (node (lf 4362346521) (lf 35738356260897) (lf 1153045214564843680) (lf 3539287))) (node (node (node (lf 9731907719) (lf 10939990040) (lf 9731907719) (lf 9731907719)) (lf 96768365985928) (lf 6241787981) (lf 132507191861423)) (node (node (lf 46731190509573) (lf 12886278208) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607917) (lf 102157552558725185994768402) (lf 138004414546106)) (node (node (lf 87971199107220) (lf 2031683) (lf 87971199107220) (lf 87971199107220)) (lf 9224227824150620029082) (lf 6241755165) (lf 3375413)) (node (lf 106113677893785) (lf 1153027620231151776) (lf 13134568226422340206628) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 1859747) (lf 15369674949) (lf 13208364209916567142438)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 7449747535) (lf 141303419347121)) (node (node (lf 117110136348821) (lf 126455917625396) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 1098995421161226388) (lf 1157561459784024256)) (node (node (lf 51131384602653) (lf 15772418144) (lf 51131384602653) (lf 51131384602653)) (lf 106115557138605) (lf 778331) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 8412490009117514285188) (lf 14430036103) (lf 1925347)) (node (node (lf 7674638247921714299016) (lf 12080930868) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449468967) (lf 53331750412305) (lf 2007219)) (node (node (lf 5838659603) (lf 16644489270) (lf 5838659603) (lf 5838659603)) (lf 1499191) (lf 1108007568553853078) (lf 3277077)) (node (node (lf 4228079639) (lf 16644964464) (lf 4228079639) (lf 4228079639)) (lf 516155) (lf 12986944728738600452128) (lf 3277139))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (lf 6715398561535624495238) (lf 1695949) (lf 1067481769849749676)) (node (node (lf 1220629) (lf 15302156388) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 132505178579089) (lf 16712130775)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 1107989974220062870) (lf 53332555817045) (lf 3309863)) (node (lf 6510092321) (lf 1441187619047604256) (lf 106993846205060452603936802) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 105563317338136) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 7315497029) (lf 1974385)) (node (node (lf 83418980732527781374738436) (lf 14362673238) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030800529) (lf 14698602707) (lf 25502122044)) (node (node (lf 1269787) (lf 125358553464916) (lf 1269787) (lf 1269787)) (lf 4362575931) (lf 121510733455517) (lf 3506485)) (node (lf 123708011454621) (lf 565315) (lf 1099008066820260004) (lf 3359079)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (lf 55528894275589) (lf 117111747289221) (lf 1108016365720846502)) (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 5302181903) (lf 1153054011731837104)) (node (node (lf 7822230220957683957892) (lf 16644472884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136125476) (lf 52232641470535) (lf 3227907)) (node (node (lf 121506840682651) (lf 15301697636) (lf 121506840682651) (lf 121506840682651)) (lf 864795044787617948) (lf 778319) (lf 3162439))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (lf 56628540137479) (lf 127008023044231) (lf 62129722662989)) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 12396644407632502292496) (lf 2023603)) (node (node (lf 5838921751) (lf 117660629778496) (lf 5838921751) (lf 5838921751)) (lf 34638307581975) (lf 6241869907) (lf 3490073)) (node (lf 10551960982613844508686) (lf 106115691405495) (lf 141302345490641) (lf 3473749))) (node (node (node (lf 11208417415) (lf 125353990062096) (lf 11208417415) (lf 11208417415)) (lf 92919941079177) (lf 1695939) (lf 62129856897071)) (node (node (lf 29139004465171) (lf 1335403) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 132506252353681) (lf 16577650871)) (node (node (lf 1261025489527685140) (lf 15435874371) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4228341811) (lf 51133398294557) (lf 3260715)) (node (lf 35736342732817) (lf 141300197744817) (lf 59930430972003) (lf 3473761))) (node (node (node (lf 10268778629) (lf 117657945423896) (lf 10268778629) (lf 10268778629)) (lf 1433763) (lf 14832771277) (lf 62129856913457)) (node (node (lf 117108257235091) (lf 1376363) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 51132995625029) (lf 25636487230)) (node (node (lf 102814874558611) (lf 131955623329876) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977629) (lf 121510330736797) (lf 3424567)) (node (lf 123708011454609) (lf 1614019) (lf 1099008066820014244) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 56630687948871) (lf 9076870067985174806694)) (node (node (lf 3154255887) (lf 126454307012636) (lf 3154255887) (lf 3154255887)) (lf 15906349229) (lf 16040730831) (lf 811091)) (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136010772) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 15435915366) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592315) (lf 122610177982670) (lf 3162443))) (node (node (node (lf 13221798021) (lf 85771570872336) (lf 13221798021) (lf 13221798021)) (lf 96218610196615) (lf 13960265924) (lf 7315693645)) (node (node (lf 10403094675) (lf 1597603) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 14027448465) (lf 9224480056518695862450)) (node (node (lf 100615582834823) (lf 12885778496) (lf 100615582834823) (lf 100615582834823)) (lf 1396146124410372118) (lf 16846135515) (lf 3440925)) (node (lf 2214830097) (lf 105565935550638) (lf 141302345375905) (lf 3408215))) (node (node (node (lf 13745036271623) (lf 131951059927056) (lf 13745036271623) (lf 13745036271623)) (lf 96768366002340) (lf 1925339) (lf 7449927727)) (node (node (lf 46731190542357) (lf 2031651) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 6107603027) (lf 16712122612)) (node (node (lf 88520954929301) (lf 1597547) (lf 88520954929301) (lf 88520954929301)) (lf 16845873339) (lf 6510321741) (lf 3211569)) (node (lf 53328528744465) (lf 141300197728417) (lf 55531981545509) (lf 3228003))) (node (node (node (lf 11342585993) (lf 10201423896) (lf 11342585993) (lf 11342585993)) (lf 1925307) (lf 13758931085) (lf 13577312605488510795824)) (node (node (lf 86321931657349) (lf 100067638165556) (lf 86321931657349) (lf 86321931657349)) (lf 3691405331) (lf 1531270608053633044) (lf 141303956250849)) (node (node (lf 119857237680274) (lf 126458199326806) (lf 119857237680274) (lf 119857237680274)) (lf 4362575901) (lf 6510338139) (lf 3359035)) (node (lf 1335331) (lf 1613893) (lf 57731273252903) (lf 3342703))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 14295867589) (lf 13208364209916567371846)) (node (node (lf 24740957921293) (lf 10940022812) (lf 24740957921293) (lf 24740957921293)) (lf 7315267629) (lf 1695823) (lf 141303419363505)) (node (node (lf 117110136316053) (lf 117659824472116) (lf 117110136316053) (lf 117110136316053)) (lf 12550856883) (lf 1098999269653364932) (lf 141303889133760)) (node (node (lf 51131384569883) (lf 125359358771296) (lf 51131384569883) (lf 51131384569883)) (lf 106115557187765) (lf 794719) (lf 3440961))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 15503843527) (lf 876643)) (node (node (lf 114910844690577) (lf 1376291) (lf 114910844690577) (lf 114910844690577)) (lf 4228259887) (lf 16040714383) (lf 2056437)) (node (node (lf 47830433718279) (lf 12214689846) (lf 47830433718279) (lf 47830433718279)) (lf 1098977826827436180) (lf 999917328870719638) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 16108052592) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362592303) (lf 1585320401457348688) (lf 3342667))) (node (node (node (lf 2617434119) (lf 100065222246416) (lf 2617434119) (lf 2617434119)) (lf 127005875364007) (lf 13960249480) (lf 132507057627309)) (node (node (lf 14161207443) (lf 15033172003) (lf 14161207443) (lf 14161207443)) (lf 62126769446959) (lf 14027432081) (lf 16443547829)) (node (node (lf 819738705199775878) (lf 14228676692) (lf 819738705199775878) (lf 819738705199775878)) (lf 1107989974220161190) (lf 16846119067) (lf 3178789)) (node (lf 6509830169) (lf 1441187619047702576) (lf 1153045214430625952) (lf 3391835))) (node (node (node (lf 92919001325703) (lf 11275534360) (lf 92919001325703) (lf 92919001325703)) (lf 385069) (lf 7315529805) (lf 1080995317913796814)) (node (node (lf 46732801187861) (lf 1376323) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833297) (lf 14430150867) (lf 7315628093)) (node (node (lf 84122707067016) (lf 2031811) (lf 84122707067016) (lf 84122707067016)) (lf 1548349) (lf 105180088500219139439820828) (lf 3391797)) (node (lf 123705863938201) (lf 1153027620231053472) (lf 13134550210374361710628) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 14295801989) (lf 13208364209366475784230)) (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 5436465167) (lf 132507057660081)) (node (node (lf 117110136283269) (lf 12080472116) (lf 117110136283269) (lf 117110136283269)) (lf 33538661834789) (lf 9003002017000365523092) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 131956428636256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557138589) (lf 6376054863) (lf 3178821))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 8412526040113556504708) (lf 15503777927) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 12214255651) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 62128917192781) (lf 2056439)) (node (node (lf 47832446984211) (lf 12885450816) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680295) (lf 9076798001593970114710) (lf 3375385)) (node (lf 6375858203) (lf 4228309039) (lf 1585320401457250336) (lf 3375445))) (node (node (node (lf 11208302727) (lf 116557896908816) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 1679555) (lf 1957999)) (node (node (lf 15944596496403) (lf 15435874339) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446929) (lf 16175079633) (lf 16712130743)) (node (node (lf 18143619768341) (lf 15033983072) (lf 18143619768341) (lf 18143619768341)) (lf 1531963) (lf 6510321755) (lf 3162411)) (node (lf 18143888220177) (lf 1441187618913386528) (lf 15504023779) (lf 3375457))) (node (node (node (lf 92918464454789) (lf 10201096216) (lf 92918464454789) (lf 92918464454789)) (lf 1417379) (lf 5167947789) (lf 62129856946257)) (node (node (lf 83418980840616371454885892) (lf 15033761888) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607889) (lf 14430134419) (lf 208914457788476)) (node (node (lf 3959660571) (lf 126458065109076) (lf 3959660571) (lf 3959660571)) (lf 4094124085) (lf 123709890928845) (lf 3522869)) (node (lf 106113677861009) (lf 581699) (lf 1062975421309026468) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 10773132750418740527108) (lf 125908377182341) (lf 1071983720075411622)) (node (node (lf 918828891648401540) (lf 117658213859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 7449862223) (lf 1085498367919390896)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 1387141674136125460) (lf 1540282755446358086) (lf 3252619)) (node (node (lf 121506572230805) (lf 15772450916) (lf 121506572230805) (lf 121506572230805)) (lf 851282596235411612) (lf 123710025195735) (lf 3227975))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (lf 10846928735012479320070) (lf 8486466157489704943750) (lf 62129722662957)) (node (node (lf 5570207763) (lf 548899) (lf 5570207763) (lf 5570207763)) (lf 16040468655) (lf 12396716465226540220432) (lf 1859795)) (node (node (lf 47832446984199) (lf 123158187999296) (lf 47832446984199) (lf 47832446984199)) (lf 11437260579116744491030) (lf 6376087635) (lf 3522841)) (node (lf 10551960982613844475918) (lf 106115691372719) (lf 141302345490593) (lf 3490133))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 97318121824393) (lf 1794255) (lf 7584211023)) (node (node (lf 46732801122323) (lf 1925283) (lf 46732801122323) (lf 46732801122323)) (lf 97318524493969) (lf 8855446076609906966672) (lf 140754200477940)) (node (node (lf 1261021641035644936) (lf 15436636262) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11584834534455804051482) (lf 6241869853) (lf 3309867)) (node (lf 53328528777233) (lf 141300197744801) (lf 57731139264549) (lf 3490145))) (node (node (node (lf 11342520453) (lf 123155503644696) (lf 11342520453) (lf 11342520453)) (lf 1532079) (lf 15906513101) (lf 62129722499121)) (node (node (lf 99516339626131) (lf 1925288) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 46734814781461) (lf 25636356158)) (node (node (lf 120407060603027) (lf 16644735060) (lf 120407060603027) (lf 120407060603027)) (lf 4362575925) (lf 1008927827197264028) (lf 3473719)) (node (lf 864779649611399312) (lf 1630403) (lf 1892455) (lf 3309933)))) (node (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (lf 125905692598437) (lf 56630687883271) (lf 62129454243941)) (node (node (lf 5301739535) (lf 10469859356) (lf 5301739535) (lf 5301739535)) (lf 15906218125) (lf 14966972615) (lf 811059)) (node (node (lf 1677910023) (lf 117659958689846) (lf 1677910023) (lf 1677910023)) (lf 103915996995733) (lf 12617996332616565440534) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 15772467302) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356211759) (lf 1843297) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 9663963152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 114362498449544) (lf 7315693613)) (node (node (lf 12013707411) (lf 14227767331) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 132506252353743) (lf 16712114405)) (node (node (lf 118207768879239) (lf 15772155968) (lf 118207768879239) (lf 118207768879239)) (lf 1396149973036613654) (lf 14832853147) (lf 3522845)) (node (lf 4362346525) (lf 105015844192430) (lf 1153045214564942032) (lf 3424599))) (node (node (node (lf 13745036271621) (lf 16644177936) (lf 13745036271621) (lf 13745036271621)) (lf 792726454291169416) (lf 1053962173398220994) (lf 110620845065368920025317422)) (node (node (lf 29138736029701) (lf 2031779) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766697) (lf 5704933395) (lf 17181909238)) (node (node (lf 84122774184073) (lf 1925315) (lf 84122774184073) (lf 84122774184073)) (lf 12819325083) (lf 6510321693) (lf 3326257)) (node (lf 53330676293657) (lf 141300197630113) (lf 59930430971973) (lf 3309923))) (node (node (node (lf 11342651529) (lf 15771828248) (lf 11342651529) (lf 11342651529)) (lf 1053944579064430754) (lf 15906611405) (lf 13577312605488242360368)) (node (node (lf 99516339658901) (lf 105565196386356) (lf 99516339658901) (lf 99516339658901)) (lf 92484965266054652776169490) (lf 12544200348022960848916) (lf 141303956250817)) (node (node (lf 119859250954395) (lf 14362173526) (lf 119859250954395) (lf 119859250954395)) (lf 4094074925) (lf 53332690001999) (lf 3178813)) (node (lf 303139) (lf 55531042086981) (lf 61029808365639) (lf 3375473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26be0df83a10791 0x26c620e857f0a2d 0xd161a286b50699 0xd3639988190fa5) (w 0xc8619086ad0655 0xc82195c3010691 0x26ce08487d38442 0x14624dac3b10ded)) (q (w 0xa640ce49b789b6 0x1d400d49b9852e 0x208c3f249bb80d2 0x14724dec8010fcb) (w 0x26fe39787270f76 0x270e2c189c182b2 0xc5a4e2c5830a39 0x272617a89c781c6))) (q (q (w 0x1eea4e5c38f0649 0x20bc3b849cd905e 0xcec4e8c72f139f 0x274e07182f502aa) (w 0x20824eac5871369 0x27663e889d79046 0x15744edc5ab0dd2 0x11e40d249dd8c7a)) (q (w 0x1aa42fa49df88fa 0x1d1c10c45ef8bde 0x866003870f0e22 0x17d635a86b90c29) (w 0x1bd24f0c12902a9 0xd6c0c149e38ca2 0x1cba0cfc19f034e 0x279e28c89e5939a)))) (q (q (q (w 0x27a639188330ded 0x1a8428c49eb8f7e 0x1444355850893db 0x144617a833a8a13) (w 0x136c27d49ef826a 0x27ce417882c93e3 0x1bb437b89f5903e 0x146a4fcc59313ef)) (q (w 0x27f626d89fb826a 0x4d42c989eb0a31 0x1acc29649ff89b6 0x166421285278a4e) (w 0x280635283248a5b 0x43c501c40f0a19 0x281e4eb8800940b 0xc5a504c6790dd2))) (q (q (w 0x1a841ba8a0b81b6 0x271609189c4941b 0x142a507c5cb0c0d 0x20bc3d74a11820e) (w 0x206439e4a138f76 0x20343514a158ed2 0x208c3c2480d8e4e 0x1b8435286de942f)) (q (w 0x1b8640e879e8dbf 0x1f3a50cc4cf0b7d 0x28764168a1b905e 0x1b0436b4a1f8b5e) (w 0x288e40c87689443 0x1f02512c7d10b59 0x1d923e0c7f3100e 0x1b7c4964a27939e))))) (q (q (q (q (w 0x28ae41187b09453 0x286c3dd4a2d8fa2 0x1862517c5171437 0x28c621586d10486) (w 0x219a519c42b0c31 0x21ac43d88751462 0x1f5e3ec87d69463 0x14aa51aca170ecd)) (q (w 0x20a43764a378856 0x28ee40c87b29473 0x284251ec4070a0d 0x265c13f4a118d92) (w 0x28fe103821b0446 0x1bda520c42d0a4d 0x20bc3c14a438746 0x291e3c183cc948b))) (q (q (w 0x1bd4524c82d0e4e 0x2936417881e9497 0xce4527c9cf0f05 0x41c44a4a51879a) (w 0xb7c13f4a539116 0x295e203850894ab 0xc6252cc2eb07d1 0x41c4704a5b85ea)) (q (w 0x20bc3ff4a5d91d6 0x2472530c7ed14bf 0x1b72531c8fd020e 0x41c4bb4a658d9e) (w 0x293c1e64a67922a 0x29ae083816694d3 0x1e92536c8231001 0x9ac22587570f9a)))) (q (q (q (w 0x29c636686da94df 0x1b6a539c2410695 0x1b0c4704a758d9e 0x29e6182832494ef) (w 0xbac1f14a7b81f6 0x29fe216801a94fb 0x1d66135871f0eb1 0x225449981e502d1)) (q (w 0x2a0e09a888c9503 0x1b74542c6ab0a55 0x142a543c6cd085a 0xc241a44a8989ce) (w 0x16b450e89b49517 0x3fc0808904951b 0x194437c4a5394a6 0x2a461808324951f))) (q (q (w 0x2a4e22184730889 0x1d9a54ac28f04fd 0x259c00d4a979046 0x1f643b6496791be) (w 0x1ed254dc7b71533 0x13f43dac7e9100e 0x3e42844a9d8bce 0x6a54fc4070aea)) (q (w 0x8ec1a24aa18612 0x2916522882c9547 0x2822552ca490df1 0x2a9e31986510c3e) (w 0x2aa618d86a109fd 0x23fa3dbc7d90f6d 0x29fa555c90903e6 0x7cc4994a7f87ee)))))) (q (q (q (q (q (w 0x7cc49a4aad92d6 0xbac1324aaf92f2 0x79c0f289369563 0x81c10482609567) (w 0x29062cb8a40956b 0x1fb255bc1e702c5 0x1aec1a54ab9905e 0x1a8427e4abb8d66)) (q (w 0x1d5e3ab826a957b 0x1bd452fca5f1059 0x2b061228262957f 0x1a62561c4a10cd5) (w 0x2a841a54ac58e06 0x2a8612186d3085e 0x127c29d847908bd 0x1522563c5c50b8e))) (q (q (w 0x992564c4f102ee 0x278a565c2df0436 0xb541314acd9492 0xc0c0a5827f00aa) (w 0x3165658ab5018a 0x2b2e0f280ff02d5 0xd2a567c55f0325 0x82410588b10daa)) (q (w 0x2b4e175826295a3 0x209256aca4f0791 0x1bb418b8a239446 0x36c2af838115af) (w 0x2b6e40c882495b3 0x1bb256eca230dd9 0x15d452b4adf8abe 0x2b8e03d816295c3)))) (q (q (q (w 0x2b9616181b9079d 0x5a2573c1d70b59 0x27d43754ae980f6 0x26bc527833695d7) (w 0x273c40f43378742 0xe8c376833915db 0x2bc61d1833895df 0x6a579c7830791)) (q (w 0x59457ac0fd01e2 0xe8c56a833895ef 0x285e50b882095f3 0x3f40b54afb8792) (w 0x2bfe12188ea95fb 0x17c2580c47b0c95 0x1b8c35e4b03881a 0x2c16392882a8dc7))) (q (q (w 0xe042af8add0629 0x2c2636086dc960f 0x1b04585c6cb0db9 0x112c37087f8961b) (w 0x27a43ba46e18cbe 0x16044f4c3390ff3 0x20643df4b0f8746 0x145c589c8331623)) (q (w 0x2c3c3508a43162b 0x2c143754b0f8b02 0x20643ba4b058ef6 0x205c38a47759066) (w 0x2c660038753162f 0x17ac2f8829b0c95 0xa5414d82649637 0x2c5c3d04b1d8c96))))) (q (q (q (q (w 0x1baa58bc44b000e 0x20843764b1f8c62 0x27643764b218e42 0xc52592c5b11647) (w 0x205c3d04b2785ea 0x2cae18083269653 0xf32596c5810a2d 0xbd419c4b2f8746)) (q (w 0x2cc650e86f68673 0x32a38ec71f0e39 0x1a34580471f860a 0x17b413285f1052a) (w 0x1f5c2d34b018446 0x207a59ac8371667 0x1bca59bc6e9139a 0x20cc2d386e90cde))) (q (q (w 0x1c9c39187cf103e 0x2ce628b87bb0f7e 0x2cee26d85810ab2 0x1de459ec7d90f85) (w 0x220420d8b3a967f 0x2c34439842b10ea 0x29e607b8a789677 0x16ac37683c50ded)) (q (w 0x1c8c3e7881f1066 0x145c3dd87bf0e4e 0x21b42c08559078b 0x21d426d8b3b0dfe) (w 0x2c34439841b0856 0x156426d83c49677 0x2d061d18338878b 0x2d0e2ad80e709f5)))) (q (q (q (w 0x1b625a2c6cb0dad 0xec44f44b478d86 0x27642d84b498b0e 0x2d361da83e49697) (w 0x1b7a5a7c81f0dd9 0x28bc2d54b3b9676 0x2d4635f86d6945f 0x2d4e49186331255)) (q (w 0x1bb25aac4db0a2d 0x28d41e44afb95f6 0xce25acc31716af 0x2d6e40f87270ee2) (w 0x16aa5aec0e313e1 0xa543494b239646 0x286c2d54b5f8d32 0x2bfe57f891c96c3))) (q (q (w 0x2d7e3498b5f0c99 0xcf250bca170dd5 0xbd428e8b63967e 0x1baa5b2c5810252) (w 0x48c4e14b678c76 0x2da633886ea9387 0x2d2239bc7250e6d 0x12cc2d74b6b85ea)) (q (w 0x2dbe215891e96db 0x222a5b8c4fb09b6 0x28ec4124b7381ba 0xff4374850116eb) (w 0x2dde2f685f10c62 0x1d4c135842b12fd 0x49400387150e2e 0x2dc45ad833d075e))))))) (q (q (q (q (q (q (w 0xdfc1b781ff0052 0x136c26f83170632 0x140427d83ed0d42 0x1c8c3b887690f66) (w 0x38c40f88250e4e 0x1c5c38a80068ee3 0x1c5e1188b6a8e2b 0x1a8439187b309f5)) (q (w 0x2b743768317104a 0x1ece35f85ea8e47 0x136c27d8a131659 0xae415983e296b7) (w 0x1a6423b864c96d7 0x13b43714b718d2a 0x2de61bb87228dc7 0x1d643fe4b7b81c6))) (q (q (w 0x2dfe318869696fb 0x1b725c0c46d0dd1 0x1afc36e4b838d86 0x2e1e0668500970b) (w 0x1dea5c4c3010645 0x1b2c5c1477b8e4a 0x18cc37f89129717 0x23925c6c90b11fe)) (q (w 0x23c431988f90dfe 0x2e461cc86f4971f 0x1dba52dc0e314b5 0x1dc437447258e4a) (w 0x2c6413547718c66 0x2e4e31886e89633 0x13ea3a9c75304d5 0x2e5e3748b9596ea)))) (q (q (q (w 0x9fa3d0c7a10895 0xe2c13f4b99870e 0x201c40243938726 0x16c434087d5100b) (w 0x1d9c41187308fab 0x2e6e01c83248ecf 0xc625cec2970649 0xec44e94b9f81c6)) (q (w 0x38c5b949d38242 0x1c9c4168a4296e7 0x2e8e0e389d29743 0x1c8639087b10a01) (w 0x223a3d8c121067d 0x5625d2c1df03a6 0x28ac39849d193a2 0x1c443878006974f))) (q (q (w 0x1c461d887b08e1f 0x146a5d4c9cd0ec9 0x278609489e113ca 0x74c2d549e589b6) (w 0x2d8e5b1851a9757 0x2eb62ac80e316b5 0x29da1e2c5810789 0x23b4121841b175a)) (q (w 0x1dc44c14a778486 0x25ec5bd89350dfe 0x1b0c2ac8231120e 0x2e323b8ca770d7e) (w 0x1c9c40f86e9161e 0x23f4094851b0f76 0x29dc3b884db175a 0x8c420d86c30d7e))))) (q (q (q (q (w 0x2e9c0aa47718ab2 0x13ea587c4fb14ef 0x80c5cf4ba7974e 0x1dc45854bad83fe) (w 0x1dc659d842b0dbe 0x1ecc5d7c3fd09f1 0x1c9c3dd851a9763 0x270e0e389c28e4f)) (q (w 0x1e1c399c8190e65 0xcfa5dac1551767 0x16045174bb78742 0x2eee094892a9773) (w 0x2df25dec4db1659 0x1bdc157865f073a 0x16c0ac4bbf8de6 0x3342a5850a9783))) (q (q (w 0x2f1620b85f09787 0x5625e3c6a10a35 0x2bea5e4c3cf1766 0x1afc2f64bcb8746) (w 0x2f3e3568348979b 0x2bfa5e8c0df02b5 0x2cec118841b16ca 0x2bfe3b88b8b120a)) (q (w 0x25a259dcad50671 0x2c343b88aff0856 0x2bfe1bb8b3a8ee3 0x55439a8a99062d) (w 0x147450d85ae9533 0x2d9656c88889677 0x6a5e9c4170a11 0xc2435e4bd58056)))) (q (q (q (w 0xec44ff4bd789d6 0x1f643e189fc93ff 0xe040738ad693fb 0xddc0e68b2295af) (w 0x1ef45de8b6e97b3 0x2d4c37488211046 0x161c5ec89170dfe 0x1c5c48e85590836)) (q (w 0xc5238bc6c10d7e 0x2b7418d4b5796ae 0x32c5ea81a496df 0x7941dd835f06b2) (w 0x225457a816502ce 0x2f562a585590abe 0x2f6e1c081c11645 0x24cc44a83d715ed))) (q (q (w 0xd7c06589ba95ef 0x5940b381e50776 0x2d6c44b49bb95ea 0xf5c0b2842b019a) (w 0x2f6c57b89bb111e 0x1b2c5e78bd517b2 0x1ab435583f70836 0x2cda4ddc5870d82)) (q (w 0xf1428e8559171e 0x45c0a088ed11d6 0x1afc20d85871376 0x18cc37449bb8d82) (w 0x90c12389ba95eb 0x1dc402c82090e2e 0x197c1028b7c8e2f 0xc4424682af0d46)))))) (q (q (q (q (q (w 0x188c146866f06de 0x1bb42d386f30dee 0x1f3c41988130dd2 0x20bc40c87d9103e) (w 0x2d6c3dd87bf0f86 0x1dc62ac84db177a 0x1dc23ddc4e70a51 0xdfc37547718b02)) (q (w 0x1c5c58547bf8c76 0x2a615d80a88e2f 0x5aa15dc07b02d5 0x2cfc28d47c380fe) (w 0x1b2c58489329377 0x2cde0e685aa95ef 0x2c24482841b0789 0x1c5c21589070d96))) (q (q (w 0x244c2c08b38967f 0x136c59f88ff0dfe 0x106c48389050ab2 0x1b2c584842b0e2e) (w 0x2ce61c68b988e2f 0x1c5a59fc2970729 0x2f6a38bc6cb1706 0x1c5c36f4b5b8abe)) (q (w 0x1bcc52f867a8e2f 0x1dc41e288fe96fb 0x2e665138316971f 0x2ef62f8847b0bd9) (w 0x13e25eac3fd0a11 0xddc1e74bd996ea 0x2ed65da83ce97b7 0x2f761be81d1079d)))) (q (q (q (w 0x1f8a56bc56315ad 0x2b6c3784bdf905e 0xea437b47698ed2 0x1a7c2f24be18b26) (w 0x20643b787e70632 0x1dbe41588250f1a 0x2f8e4f88b750dd9 0x19ea3d8c9d10f61)) (q (w 0x1a7430349d1957e 0x3744464abf8a36 0x3742b189f097cb 0x2fa632886f297cf) (w 0x29ba5f5c56309f5 0x20b20b7c16f02e2 0x297c33f482d97be 0x20644194bdf8de6))) (q (q (w 0x2fbe3808a2097db 0x1b2c5f8c6fd0db1 0x9b413883ba97e7 0x1b2c2e7861897eb) (w 0x2c004814897ef 0x1b0c1a588fc97f3 0x1c045384bfb8d5a 0x1f9a5ffc6c317fb)) (q (w 0x30063758adb95b6 0x2e22601c5990a49 0x14925cdc3011736 0x14aa602c4ed0b2e) (w 0x1b540a18c0789de 0x302e0a189669813 0x30364db8a1309f5 0xe261c4839104fd))))) (q (q (q (q (w 0x1fb21c8cba702a5 0x182437587ed949a 0x1bb2526c5cb0c66 0x2e9e2b18b95972a) (w 0x7b41f44c0f81ba 0x15c02c834a9823 0x305625086689827 0x305e32d865d14dd)) (q (w 0x200a60cc69d0c15 0x200e3f8867b1032 0x182260dc2b9049d 0x13c0b448039006) (w 0xd246098c1a983b 0x306e0a0852b0696 0x200a60fc6511499 0x30862e586510c66))) (q (q (w 0x40c0b5802f064d 0x30962c989b49847 0x2aa2613c9bd0cf5 0x2aa607383810ac6) (w 0xf9c1f483b70711 0x9fc1c48b4c9853 0x2d3661482e505ba 0x13fc615cb750ddd)) (q (w 0x30be1ff863d185b 0x178a3f3c8190fcd 0x2fb43f84c318f6a 0x1fce40387f297db) (w 0x2b420d7c1af031d 0x170a568cc1b0282 0x2bf260dc5970ad6 0x2740b74c3380ea)))) (q (q (q (w 0x30de31986ea986b 0x1fa261cca9b09fd 0xb40b247e9900e 0x1b2c5c2480782d2) (w 0x30f637e86de9877 0xc9c1928359167d 0x30fe15983e6967f 0xed41db82e504fd)) (q (w 0xd1a620c3e507d2 0x306428d4c43848e 0x31161da827e9833 0xc82623c3fd087d) (w 0x25ba624c02d005e 0x25f2625c9750ca2 0x2a52626c96f09b6 0x14430c4a95856a))) (q (q (w 0x3146083850c989f 0x314e35486b90645 0x1ae41934c558bda 0x139c6284c578d52) (w 0x133c34c4c598d92 0x3176241809898b7 0x5ba38ec71d000d 0x6f40c78193010e)) (q (w 0x31862cb852698bf 0x2740b7838318bd 0x1d040db81b3013e 0xf9204ec1bd0e7a) (w 0x2ce239ec3670732 0x92c1a5474185ba 0xf9c1db8b3898c7 0x4d44954c6587d2)))))))) (q (q (q (q (q (q (q (w 0x31a61ac83ba98cf 0x1bb2635c3a913f1 0x9dc1ca4c6d8ac6 0x1b1c114832698df) (w 0x31ce15e834698e3 0xc0419582b90695 0xf2c52286f898eb 0x172c3044c778ca2)) (q (w 0x310e3698c4298f3 0x31a263dc6d30655 0x1112634c32b18ea 0x2e741934c7d885e) (w 0x2c004814a973b 0x20dc59e851e98ff 0x164c1d48c769903 0x32161cc83449907))) (q (q (w 0x20864108a6d0cf5 0x29b61be856318d5 0xf2c3c5c78d0f15 0xea41e54c879072) (w 0x322e1cc83469913 0x164c5f08b130a31 0xc046348324991b 0x323e3808a7498d3)) (q (w 0x133c2224c918d86 0x325626d8c0e9927 0x1be264bc055068d 0x20643f84c9997da) (w 0x326e2bc85c28fe3 0xe5a64ec0e717d5 0x184a1cbc26d04ee 0x136c6064c9f8b9e)))) (q (q (q (w 0x3286018850c981b 0x321e1d48c8717c1 0x1bda3a2c78d0e89 0xdf44464aeb95d6) (w 0x32961be889c9947 0x10142258b290f21 0x2f841d48a488f23 0x31943a08c409493)) (q (w 0x2ca609a89248e83 0x310618083050295 0x8b2632c5930ded 0x329e10380350532) (w 0x19aa372c62f0dc9 0x18ac333466b8c56 0x10de1fb84368ccf 0x10622e8c3fb0ba1))) (q (q (w 0x824126441987ea 0x9461048250849b 0x19a2127c209049d 0x18a432546698c56) (w 0x1936314864c8c97 0x8aa116c2070459 0x81c117422b840e 0x2b0e3158ac2845f)) (q (w 0xcaa654c6c31711 0x1b345104cab8d9e 0x2cae3618b2a995b 0x2c22657c6cf168d) (w 0x81c54a4cb18d9a 0x30563158c14952b 0x1902659c0ff1395 0x1ad450046418c46))))) (q (q (q (q (w 0x8de10082369403 0xbfa11cc2010471 0xfc427242ff8406 0x10161f6840489cb) (w 0x108a210c3ef0841 0x7fc10b442387de 0x100e1f68402842f 0x173232fc6250cbd)) (q (w 0x1ac56045cd8c4e 0x2c0e3628b029583 0x2f3a5e2c6c51789 0x1b246284bcf8d9e) (w 0x32d609a8bb698a3 0x2b1a5fdc6a517f5 0x18a458e4ac787ea 0x308630f8c20963b))) (q (q (w 0x30ba60fc61f183d 0xfdc5504c2f8ac2 0x305e3128c169543 0x2932580c6c31601) (w 0xcb45684a4d8c3e 0x8660ff821895a3 0x1a38dc71b000d 0x1c6400347138e26)) (q (w 0x1c663a7826a800f 0x9aa3a7c75104d5 0x1d8417f426b8eaa 0xbfe3b182fe8ea3) (w 0x112a1abc77d06ad 0x1e7c22547558f3a 0x1d8e3d1844a8ec3 0x112a3bec7a50895)))) (q (q (q (w 0x1eb4272444b8f4e 0x14e63e3853889cb 0x17323cec7dd0b99 0x1f7c2e6479f8fc2) (w 0x1e8e40786a28b9b 0x1a8a3d2c8110d45 0x204c35147a7902a 0xd5e41783568d47)) (q (w 0x1e8a29cc8230a71 0x20643d247a39046 0x1cd63ec87348f4b 0x1cfa3a1c7d90e85) (w 0x206c3ca473f8f1a 0x1c6640d87188f1b 0x1c4a3aac81b0ea9 0x20743a74713903a))) (q (q (w 0x1d8640e87608e9f 0x1d2a394c8170e51 0x205c3cb474b902e 0x1d4640b87508f2b) (w 0x1a3cbc8170f39 0x1fec13540078ff6 0x1d8e3fd876284d7 0x1e4a39dc7cd0e75)) (q (w 0x1f343cc47938f9a 0x1c6e3e6871a8f33 0x1d7a3bec7cd0ef9 0x257c00d475f8f02) (w 0x115622a801a8f03 0x6a1fcc3f90035 0x22e400d43f587ea 0x1eb64ae801a8f3b)))))) (q (q (q (q (q (w 0x6a1f5c3eb0035 0xfec00d43f787ee 0x113e227801a87f7 0x6a22dc45b0035) (w 0x254c00d47c791d2 0x1f664a3801a8f9b 0x6a3eec9310035 0x252c00d47df92c6)) (q (w 0x1fee48d801a8fc3 0x6a407c9570035 0x253c00d481190e2 0x2056481801a9027) (w 0x6a40bc84d0035 0x6422f401b9126 0x206645e845e8033 0x117a007c00f08bd))) (q (q (w 0x235c40c4015802a 0x1e0646b878088bf 0x1e722e8c20d0ba1 0x23543d6479d83fa) (w 0xfae45d83ea8f5b 0x2e6a1fdc20d07f5 0x8143cf48198d86 0x173610285cc8f3f)) (q (w 0x1f1a3cbc2050f2d 0x23343e647c79152 0x1f6646087d88f9b 0x1f7a3eec8b50fb9) (w 0x23143f047df91b6 0x1fee45887fa8fc3 0x2042407c8d1101d 0x2324409481190ca)))) (q (q (q (w 0x205645688149027 0x6a40bc841102d 0x1b54568401b910e 0x31618080c49037) (w 0x207609e81390fb9 0x208e17c82f71631 0x133c417c40d088d 0x2e74017822c9083)) (q (w 0x644b3484d864e 0x21c64d5800f002a 0x221e2678411088d 0x224e09e813907e9) (w 0x22e609e813912cd 0x22f61d081350675 0x235e12186d30c31 0x20e4474c77b0675))) (q (q (w 0xbd41d88c251207 0x61c374491b826a 0x1d144eb81b3186e 0xec461288391062) (w 0x8ba0c3c6330b26 0x9145608261051e 0x251e18283269263 0x252e48986511219)) (q (w 0x24ac4a7c2f51179 0x224c1fb844292a7 0xc9a449c139027a 0x257618089578442) (w 0x257e1bb837d1115 0x6da4b1c4eb07e9 0x6dc04f81b3186a 0xbd45cc89ee9583))))) (q (q (q (q (w 0x27ac4db4ad18742 0x4f409c88149737 0x32de1ba89ae986b 0x311265cc2430c29) (w 0xfa41f282db05c6 0x32ee32786f4988b 0x100a65ec0390645 0x329c0d34cbf8f1e)) (q (w 0x137458b4cc18642 0x83c2f344df89be 0x13e4066869d0642 0x330e51587e50a02) (w 0x2a5c5158abd062d 0x331e08d8714998b 0x1bda664c39907c1 0x12bc2254ccb8afa))) (q (q (w 0x3dc3ec4ccd8956 0x334631a8678999f 0x202a669c03b0225 0x28742d5480b8e6e) (w 0x332e2a6857d1996 0x46c17ec2fd0675 0x33562be85aa8237 0x27cc37b454d8a9a)) (q (w 0x336659885aa99af 0x273c27d86a10675 0x554398872f1456 0x1c3964cdb8242) (w 0x33562a88cd4800f 0x26266ec28f0459 0x43c1f542e385c6 0x10a421f4cdf81f6)))) (q (q (q (w 0x338e086850a99c3 0x181a067c0cf0e35 0x1f72672c5cb0ca2 0x339e00780150032) (w 0x2c2674c08b0161 0x1bda038c08b00e2 0x13d43d14ceb875a 0x8142f288ca99db)) (q (w 0x4946634cef83fe 0x331e090833a824b 0x20e4678c7450365 0x254431985e299e7) (w 0x16c267ac3ed07e6 0x188c3754cf78ab2 0x33ee61b896c99f3 0x13ea1c2c77f0709))) (q (q (w 0x1b24502477f829e 0x302e0a28c0a940b 0x33f615382a90de9 0x33fe1f883ed09f1) (w 0x12de25b87550f51 0x3406368842b0a49 0x1d4a681c6270bc9 0x112a1aac3550ea2)) (q (w 0xa9419f47518ebe 0xdb43764d05854e 0x1e00380ee9a0f 0x31e2684c0490c15) (w 0x137a685c2a9054a 0x33fc27d850107fe 0x34260238d089a1b 0x178a201c4630805))))))) (q (q (q (q (q (q (w 0x18943794d0f8b96 0x344e21586129a23 0x110268ac4e70a1d 0xd9c1e44d1789a6) (w 0x16bc24686f29a33 0x188c6814d1b8b0a 0x1b242738ce29a07 0x347e2ed880c9a3b)) (q (w 0x28da690c03d07e9 0x1b541954d2389ce 0x139c086850e9a4b 0x34861038d209a4f) (w 0xf32673c93f19cd 0x11e42bb4d29874a 0x193c5c84d2b8a1a 0x34be00c83f69a5b))) (q (q (w 0x19063be87f70c81 0x2c6232fc7fd0cbd 0xd340ac47f786f6 0x3c00a87e08ffb) (w 0xf8a58cc9810032 0xd9c3764d31876e 0x1b5460585289a67 0x10b40a2852a9a6b)) (q (w 0x1e1c1e44d378daa 0x2ecc0ad4d398e66 0xe3c0868a909767 0x2b6c2f14d3b8d92) (w 0x18f423186e91a7b 0x35062738d009a7f 0x21c26a1c42b0889 0x27526a2c4bb098a)))) (q (q (q (w 0x177c3744d478eea 0x161c5914d4989f2 0x35363bd87f49a97 0x157c6a7c37d15f5) (w 0x285e50b83c89aa3 0x1e826a9c7750235 0x33626aac5850afa 0x1ccc0a84d578ab6)) (q (w 0x356e2ac85aa9ab3 0x16aa6aec55919b1 0x81c1914d5f8abe 0x7a41f44d618416) (w 0x330c1b38b209ac7 0x434087801a9987 0x359e1c783209acb 0x34be212842d1a5d))) (q (q (w 0x269c00c80150fbd 0x1e0c4e7833a9ad3 0x35b607d83f69ad7 0x111a6b7c4e71409) (w 0x10642214d718816 0x1f6c2d84d739526 0x359607d8d649aeb 0x186430982bd0499)) (q (w 0x1942698444849b 0x111454984d680cb 0x174631685d09aef 0x35e622280310879) (w 0x1f526bdc4190879 0x2e8452347d58ab2 0x14326bec3a3148f 0x28b427d4d7f81f6))))) (q (q (q (q (w 0x32f41924d818b56 0x360e4f986f4997b 0x1b926c2c04d087d 0x514293453d8a7a) (w 0x13bc1fc4d87885a 0x362e1b38b229b13 0x28762d58a1d0de5 0x363608683930649)) (q (w 0x2c2408686b30a15 0x364624e86689b1f 0xf32694c2c51a51 0x1d2c11c4d939a16) (w 0xe8419d4d958ea6 0x10826ccc1211b2f 0x8d419e4d9b8096 0x1d4c38d81251b3b))) (q (q (w 0x122430341258eae 0xb0c1314d9f891a 0xb2e16583ce9b43 0x1bc26d1c23b068d) (w 0x4845db4da58c62 0x10040708500976f 0x36a61bb86ea9b4f 0x15a405d800f07ed)) (q (w 0x15c283850d0ade 0x74c2af89da9b57 0x36be37f86de9b5b 0x17126d8c0ff0649) (w 0x19445044db38972 0x36de3d188309b6b 0x30da5bec65116f9 0x36ee4188db993ae)))) (q (q (q (w 0xee61dc82770779 0x10da0c3c135030d 0x1b0428643bd893e 0x274631989d09b7b) (w 0x36fe03a810302d5 0x30b2631c6d318c5 0x13c6274c2d8d3a 0x1f3c4e68518989f)) (q (w 0x370e4ec85ac9b83 0xddc3198d3d0de1 0x37066e085aa9a7b 0x2d6a6e2c1410a51) (w 0x2c844184dc78b0e 0x27de1c089f69b93 0x11bc0c94dcb8abe 0x37361c08b2288df))) (q (q (w 0x1b40b54dcf8ab2 0x374e4e689b69ba3 0x37560a08abb0a55 0xfe26ebc0510f8d) (w 0x160c6e04dd980d2 0x377609f81689bb7 0x36d26d2c3671b49 0x2b6c3784db58966)) (q (w 0x594026816a9bbf 0x378e62b85f09bc3 0x1016387878f0809 0x8b23c7cb4b0de1) (w 0x37961938b4b973a 0x17b26f3c6c90649 0x210a6f4c645044e 0x3f43e34deb8396)))))) (q (q (q (q (q (w 0x1c5c30a4ded81e2 0x173c2f64def8c26 0x31ce15f8c729be3 0x32aa6f9c4e70a55) (w 0x325e18086cf192e 0x37ba6fac055049d 0x13ea6fbc6cb0b9e 0x1f043034df981c6)) (q (w 0x1f043054dfb8a3a 0x37f6215843c8f83 0x2fa452fca5f0cf1 0x139c2834dff8ca2) (w 0x380e20685069c03 0x2afa6c1cd83103d 0x1cba55fc9cd1572 0x133c34d4dd39ba6))) (q (q (w 0x27de2b189f69c0b 0x13f2703cbed0de9 0x4246384c319862 0x382e0a28df29c13) (w 0x38362e5861f0bc9 0x15ec707c4e11b81 0x133c2e24e118a9e 0x14cc29b84fa9c27)) (q (w 0x385e094851a9c2b 0xfa41f2835f1529 0x386e17a83169c33 0x142a70ec7010b85) (w 0x1b0470fc5070076 0x30c0a681469c43 0x151436685430a52 0x353e1d08d4e9c47)))) (q (q (q (w 0x353a712c1f31c39 0x30ca6a7c563037e 0x24bc6a7889103ce 0x38844a285431c4a) (w 0x6ca713c5450a7e 0x161c41c87450762 0x1cc57e4e2993aa 0x7040a388911c57)) (q (w 0x38a406181b907d6 0x15140b68529022e 0x246447386cd0a86 0x388c713886e9c5b) (w 0x253429480c307d6 0x150c2a289191c5a 0x1cdc0aa4e238d9a 0x38b62ac8cfe9c4f))) (q (q (w 0x3482717c7bd1456 0x38c61908325060a 0x552719c0db02a9 0xe8c4974e3583be) (w 0x76c4254e379c3a 0x170470e84d1125e 0x1c9c3c14e398372 0x258442582cf079a)) (q (w 0x387437e84d1125e 0xfbc71b85c30b82 0x14fc71c812907e2 0x27ac28f47278a86) (w 0xfc41f783a10b26 0x3744f24e3b8252 0x7b45108891128a 0x1c9c71d892f0e02))))) (q (q (q (q (w 0x14fc2a183ef1c72 0x3742ad85008e4f 0x38e605e83ea93cb 0x15143608e210a16) (w 0xe8c4f545458a7e 0x38b44a24e3b8b02 0x385c3de8a2b0a8a 0xfc41f78727129a)) (q (w 0x27344fd47279292 0xfc41f78e2d0f5e 0xf1c5b486f49c7b 0x1e14418881f16d3) (w 0xbd41bb87a3101a 0x38fe1d183f307e2 0x79c720ca6d1121 0x258471f89011b7e))) (q (q (w 0x390e71286fd125e 0x1b6c7218e3d1299 0x25144a4853f0a86 0x388c393886f0a8a) (w 0x193c6fb4e459232 0x251471e89489c8f 0x38f648c8e230a8a 0x39141f58ac91c81)) (q (w 0x15144a289490a8e 0x38f44a68e25125e 0x2464711872710de 0x2b42720c5430a7e) (w 0x151c564889101ce 0x22422a3c53f0a86 0x24bc2a289451a9e 0x2b262a1853f1c4a)))) (q (q (q (w 0x2b240f38e430b85 0x24041bb854707d6 0x38944978e410d86 0x15144a28e3d129a) (w 0x150c48c872710de 0x151e71189490a7e 0x4d45f085931901 0x1bb2393c3f107de)) (q (w 0x2b262b1837d17b2 0x32061f883ef1c2d 0xfb41f880dd09f9 0x240408489ca9c7b) (w 0x5dc1f583b113de 0x1dec5158e3d1122 0x24bc64087c50f7a 0x33fe2b18cfe9397))) (q (q (w 0x38944a68e2f1659 0x15144a289cb10de 0x1a9435a8727125e 0xfbc71189490a8e) (w 0x14fc2a1891907e2 0x151e54d83168a8b 0x2db24e5c1051c71 0x7046e04a9b8396)) (q (w 0x38f609a85831c47 0x3906085840f0a11 0x27ee1f883ef13f5 0x6e41d1880d15e5) (w 0xbd41f983f10b82 0x158c57d4af386ee 0x79c4488e4386fa 0x15144b24e458372))))))))) (q (q (q (q (q (q (q (q (w 0x392621386128a8b 0xc9418183050301 0x392e11183208303 0x4d4678ccf10f89) (w 0x2d3a4fdc9fb0b06 0xfc417a8377101a 0x79c0cf4b4f87e6 0xde1f5817d006e)) (q (w 0x344a049c093033d 0x33c428f419f8da2 0x239a678c3f107de 0x3c1f54e4d80e6) (w 0x394625f8e4f8032 0xc5a729c1bf15f5 0x8844734c399872 0x395e206850c9cab))) (q (q (w 0x5aa72cc0e7062d 0x7940be4e5b9c9a 0x396e1f58e5b1cbb 0x8aa72fc6d10a55) (w 0x1fc0b34e618536 0x28de3688a369cc7 0xc82728c4c91ca1 0x19241504e199c32)) (q (w 0x35e46bd4095812a 0x2f408583ea8c93 0x39960f480ae9af7 0x399e36284e71cad) (w 0x2c0a474c8e90f89 0x10342f74e698b9e 0x6e41d089fa9cd7 0xac0b149fb82d6)))) (q (q (q (w 0x14aa015c0fd034e 0x5920d3c529093e 0x1b342944e6d83e6 0x77c1d08cd89cdf) (w 0xc5c50a818e9ce3 0x20343b28316831f 0x331e17a8cc6942b 0xfb41f880e71871)) (q (w 0x39ce66287bc9873 0xbd41c080db031d 0x139c6958a88831f 0x34ac2854e758d82) (w 0x103c72a803e9a57 0x22ec69580c907f2 0x1cdc0ac805b0d82 0x1cfc0c880830252))) (q (q (w 0xfbc1f88e170f8a 0x240466f8e751292 0x74c2af816d031e 0x60272ac891129a) (w 0x240466f8e5506ce 0x157c360816d031e 0x606448894d03a6 0x272c69580c902f9)) (q (w 0x606360818110de 0x35ec0b68e4d13f5 0x2464273894907d6 0x27ee6bd8e5a831f) (w 0x24ba66fc03102d5 0x63e2a289fb031e 0x142c286819519bd 0x35ec4b286c1031e))))) (q (q (q (q (w 0xb0c12f418f87d6 0x1ef212fc231041e 0x240470b82f50f46 0x139c0cc8949197a) (w 0xfbc28685090d76 0x103c36083f307e2 0x63c43783eb1af6 0x24642a289650302)) (q (w 0x71c714418f929a 0x59443741998242 0x654061816d0332 0x35ec0c780c90a16) (w 0x151448c86c10302 0x38e20c0c94d12ca 0xd9c3618325197a 0xbcc17a86ed1202))) (q (q (w 0x1ebc3db880d1052 0x15641f983f11c5a 0x6044a2894d1232 0x35ac1e4418192ca) (w 0x16aa0ccc377031f 0x1b0c19249fb838e 0x35ee4ad8e5099bf 0x59271cc1e702c9)) (q (w 0xaa726c0bd0186 0x13e419d854b022e 0x20343d187af0ee6 0xd6c66f890105ea) (w 0xfac0c180fd06c6 0xfcc1f683f11c9a 0xda015c1e70762 0x15c428585090192)))) (q (q (q (w 0xac4a286c11396 0x20343c189ae8057 0x240449782f50702 0x2f40618cdf1cda) (w 0x5fc0be836306b6 0xfcc1f8802b1122 0x152c6bd8af28057 0xde71f8b4f12c2)) (q (w 0x290a064c7010dbd 0xfc42bc89cb9b6e 0x181a579c2f507e6 0xfbc32889e317da) (w 0x30ec67a4b4f87e6 0x30da6bdcb4f12aa 0x25444808e4d86ee 0x39463658c3b1706))) (q (q (w 0x246272ac39907cd 0x6044b285450056 0x396e36686dc8057 0x33c61d8859319e1) (w 0x1b743668c811291 0x20cc3618b111ceb 0x24bc5798a431202 0x39de2bc86df0e02)) (q (w 0x1dec73cc3b1198d 0xfcc1f882f50f4e 0xfc417a86a29cf7 0xe8c4f14e7d87e6) (w 0x1b2c497896112aa 0x1b7c36e87010dfa 0x39f448086c3106e 0x15bc2844e7f967a)))))) (q (q (q (q (q (w 0x39fc3618e749d03 0x25940c0802b10de 0x3244974e759232 0x39dc73a8901006e) (w 0x6044b285451232 0x2522015c02b10de 0x15c294403794e2 0x10cc29341818a4a)) (q (w 0x1b3427381808867 0x39d63db8e7c8a8b 0xfb41f880e309fa 0x60435586dc9cff) (w 0x1d0c3bc4e838d9a 0x3a1e5c189009d0b 0x3a2674186cd15e6 0x5a435580510a55))) (q (q (w 0x4409f8e5d0dba 0x39fc4804e5d8d9a 0x1b7465886c3128a 0x24bc72e886f0d9a) (w 0x246474185431d12 0x12943344e5d8056 0x92630c86130492 0x149c24d84ed0029)) (q (w 0x1b342228a930a56 0x2fc273fc04f00aa 0x1aac1248bf18d9a 0x186402a852b0a4e) (w 0x14aa124c6cd086a 0x26f433c4e8380aa 0x38bc5aa45e38bc6 0x26f61f786c1128a)))) (q (q (q (w 0x3a1a5aac5811616 0x1c044b0892f1c7e 0x2d544a68e2f8dfa 0x27f473e4b558d96) (w 0x1b0c3608901128a 0x24641f78b550dae 0x27f63658e5d1292 0x16725aac5790b7d)) (q (w 0x170c2e385430936 0x150c0dc8cf08a87 0x252409a894d02da 0x39f466f89008a87) (w 0x17142bc851f167a 0x15cc0ca80150972 0x5f41b1835b032e 0xfbc2a1853f0306))) (q (q (w 0x253400883f112b6 0x24ba0bec949026a 0x25240be87010e4e 0x246472e802b129a) (w 0x5f620685ea8057 0x24bc0cbc5811485 0xfbc5968b130dfe 0x16045f4436387e2)) (q (w 0x25845968b130a87 0xd8e1f883ef06c6 0x20cc58881350a3d 0x16041f883ef0a86) (w 0xac1b186de9627 0x39744a489fd12aa 0x19c131402b9232 0x27f63628e5686c7))))) (q (q (q (q (w 0x111a596c1dd16d9 0x395e20c8cf18976 0x39762a581b90b55 0xcea73ec4a90b4d) (w 0x1e8a0d9c1b31d0a 0x7441e44e8585ea 0x3a2626185c09d0f 0x3a2e2618409087d)) (q (w 0xf22015c02b12c9 0x3a3e1d08e8d838a 0x32a748c40d0a11 0x4ec079830509de) (w 0x14b452080149d27 0x3a56275850a9483 0x393e4ad80151c9d 0x221a219c13f0865))) (q (q (w 0x3a2c5204e9780ea 0x2906034813f085a 0x27f2745c29f0c95 0xd9c0d04e9989d6) (w 0x3a760f8816a9d37 0x3a7e2cb85991c9d 0x224461cc3811871 0x1112750c54b0ae6)) (q (w 0xec419d4ea380fe 0x1b44215861a9d4b 0x24042038c589d4f 0x391471f8949128a) (w 0x24bc4b083a10e4e 0x16fc2e08e250dfa 0x1b3403484368e4f 0x2c2c5c18447087a)))) (q (q (q (w 0xbd47504e258d86 0x11e44a28e251202 0x1c9e22687270ade 0x33fa61cc2f51871) (w 0x29c44a485171426 0x224461c89010d86 0x15bc2b985b3128a 0x15e41f883ef0a96)) (q (w 0x29c42ce4a138e4e 0x30e63618451089a 0x187c4a884091c49 0x275c6bd8e5112aa) (w 0x113452188310fca 0xe8c37e89610af2 0x1c9c61c8701125e 0x258471f892e9873))) (q (q (w 0x24ba6bdc6fd0e02 0x35ec2e381f315e6 0x1c9c5098c391202 0x21bc73d89188e4f) (w 0x284e48c89650e4e 0x2bce3938e7710dd 0x15cc0f5808f0345 0xdf416788911096)) (q (w 0xac74783cd06ce 0x24641d186fd12c2 0x2594380892f038a 0x256445b8d948057) (w 0xdec5b34005800a 0xbec15680051097 0x36645db89e30dea 0x1e144e789f313ae))))))) (q (q (q (q (q (q (w 0x1bf44b0802b0f06 0x2594380892f0746 0x2594393886f1232 0x320401b40059232) (w 0x37427f87af139a 0x15bc2b989451122 0x2bcc00285bf0a96 0x21bc50989010d86)) (q (w 0x24641f683f10e4e 0xbd46cb400592ca 0x259201bc1290057 0xa7432547278dbe) (w 0x1ad42f68323116f 0x254411186dd0d62 0x25845a7861f11ce 0x2c2c4aa49598d86))) (q (q (w 0x24041d186c312b2 0x1bf43808d7b125e 0x259448c80050e4e 0x284e07a83ea800b) (w 0x1c9a579c5b50dbd 0x2d3e4b289191c5e 0x35ec71b89591201 0x1c9c37e85b90b7a)) (q (w 0x1b2c4aa80051232 0x25945798965169e 0x1600284c3000a 0x1b743658b1312a9) (w 0x144a68581137a 0xddc18a47279232 0x38b473a890092b3 0x32c436e89450d86)))) (q (q (q (w 0x1b34002894d1232 0x1c9e3938949137b 0x1862579c4ef146d 0x10ac366824d1cfe) (w 0x284e0828a129627 0x2e0a5a7c5cf1625 0x16044e54b678d9a 0x144a683f307e2)) (q (w 0x26f44a4891905ea 0x213603f884c9397 0x59c35986b513fa 0x21bc08b8b83020e) (w 0x20cc5888c810a3e 0x16041e28a43128a 0xfbc4e589010d86 0x2524002894d07e2))) (q (q (w 0x24ba002c919137a 0x1c9c4b080051b5e 0x1b040808a88800b 0x23e04780b08e4f) (w 0xbd450544cd899a 0x26f6118825c9233 0x17ba4e5c40d0879 0x109c2224c39841e)) (q (w 0x35ee2c185aa9903 0x6860f280ff0341 0x2a22002c00512c9 0x10347004d95820e) (w 0x389603f881a9b33 0x14a2717c141146e 0x393c74f8e3789da 0x17c473085ea9c8b))))) (q (q (q (q (w 0x111a727c6ab0d6e 0xddc1e44e75899e 0x39ee07a8e989cef 0x4f473fc06902d1) (w 0x3a863678b849d3f 0x24ba754c00512ca 0x1ed47164eab878a 0x31cc60a47b599ea)) (q (w 0x1aa43568def11ae 0x187c36e895511ce 0x1b3c33689510f6a 0x1b3c5844ead800a) (w 0x3ab44a280051d5f 0x3aaa758c9651d52 0x2c244a286df0dfe 0x3aae00286cf07de))) (q (q (w 0x1b7c5c186ff171d 0x1b3c584894507de 0x3aac4b24b8f800a 0x3892758ceb112c2) (w 0x284c28681670d5a 0x140a08d37146e 0x284e758894909ce 0xd24712c6ad0db9)) (q (w 0x3ad60a086d51d67 0x1b5436e4eb7800a 0x3ac44a48965000a 0x1f4473e84469d73) (w 0x15641278a2b00fe 0x15e460987171c5a 0x1b5435585290a56 0xae400283430282)))) (q (q (q (w 0x3ac44a489651d6e 0xd2a1a1c9451d72 0x50436a83431c4a 0x3ac44a48965000a) (w 0x38bc0b443439426 0x1aac29486df0b6e 0x1b3c3568343129a 0x1b3c36e80050282)) (q (w 0x27cc5f04a13800a 0x38b653280049c4b 0x38be0b281e71121 0x39f661b8e25103d) (w 0x24bc4b08eb186ee 0x240436f80c90dfa 0x284c4a48e2d0d86 0xd0c4a68ea912a2))) (q (q (w 0x133c03f84468687 0xd0e1a189649427 0xc9a716c2430695 0x28da754c1070d92) (w 0xec0b34eb78d56 0x1446ea4eb98062 0x391275dc6d5009e 0x166a722c0050daa)) (q (w 0x2e14658841908a2 0x13bc6048529084a 0x3af60a08eb90d9e 0x3afe46b86b90695) (w 0x3b060028eaf12c9 0xfaa761c6d50f75 0x50475c8ebd150e 0x38ba1f5c343000a)))))) (q (q (q (q (q (w 0x1edc27e8cff019a 0x39142048cf50fd6 0xfac61e852d12c2 0x141f683f10282) (w 0xd0e76089450686 0x33d43f18ab919c9 0x25845c283ef12a2 0x1fae00286cf187a)) (q (w 0x25143da8eab12c1 0x25341a189491d82 0x1bf44a647b58fd6 0xd0c4a487eb971e) (w 0x1475087b50dbe 0x209c728892e8687 0x33d44a687e90192 0x25541a189611d5a))) (q (q (w 0x3b044a28ea10f6a 0xad460a4343800a 0x98c46b8615068e 0x19b4473807f0486) (w 0x1b3c36e86ad0d52 0x1fac4b047b5800a 0x1ed64aa86df0f6a 0x25243f5c141146d)) (q (w 0x1b7435589550f6a 0x25223dac0050d9e 0x1bf44a683eb1d56 0x25443da861f12c2) (w 0x1436786df170a 0x1b1c19343438686 0xd0c4b243eb8602 0x1ed603f81688687)))) (q (q (q (w 0x32a426c84d02cd 0xfaa0bbc4f102ee 0x5d41b243eb8446 0x25464f6833c89e3) (w 0x149c29484351b11 0x3f43ec4b8f8da2 0xadc3344cf581e2 0x88c181832299ff)) (q (w 0x295616a8a549b13 0x10da717c6d3068d 0x10f422384a100a2 0xec28284189c8b) (w 0x11c4299844a9ca3 0x348e3688d229d57 0x3ab61d583af14dd 0x287275ec55913b5))) (q (q (w 0x1b0c5384ec18ab2 0x35c074871c94e3 0x3b1e2ac8b209d8b 0x3c00a80191021) (w 0x3ec38f4ec990fe 0x130c00a471f89d6 0x27b419d4ecb8972 0x3b364e689cf0252)) (q (w 0x35a64d3800f1ad1 0x3aaa719c1bb1c65 0xc5c37580250e3a 0xc5a767c3150dda) (w 0x1b146cc48239046 0x2b7e1c08ade9b33 0x28f2768c37f0dd9 0xa2c3784a3d8ade))))) (q (q (q (q (w 0x275c54b837f062a 0x7fc10189589da7 0x1de459e89b69dab 0x229a76bc9ef026a) (w 0x3b5c45783b514aa 0xfa446981fd0b06 0x7f61b383e50732 0x504469cb49115d)) (q (w 0x229a76bc2030402 0x4e476cc79d00e6 0x8045a48edb915e 0x5940b5804d0406) (w 0xf746114edd83ca 0x4e454883010f3a 0x8045a488af027a 0x3b744428b071156))) (q (q (w 0x234a76fc1ff0406 0x3b7c0b283d71956 0x221458388ab0d86 0x80438088c71dba) (w 0x229a469c1ff0406 0x32ae167883f00f2 0x3340b3807f114d 0x273c3c183c69dbb)) (q (w 0x80c1008af10746 0x1dec41c89e29dbf 0x22bc57883a31dc3 0x80461d88cf1d42) (w 0x2e0c4554ee38406 0x233c3658edf06ee 0x1bf446c82011842 0x724036883e9dbf)))) (q (q (q (w 0x4e4461879d1492 0x232c76f88af0282 0x13437e88d91dc6 0x32d41d08a689dbf) (w 0x73402682011db6 0x230c09d8ed894d3 0x13476f88c714d2 0x230c0a088ae94d3)) (q (w 0xddc59588aa996b 0x1e2c3ce83c9005e 0x2f8445788390272 0x8040e683a91692) (w 0x3b5c461804d0406 0x32ac46c86fd118e 0x29a646988b314d2 0xcfc3b98a971da9))) (q (q (w 0x1d92655c2010742 0x5044618ed51c4a 0x22cc08b8cab115e 0x1f4c4534cab91a6) (w 0x273c3c183c906ce 0x22bc3ce83a1067e 0x8040a0813f0276 0x22ac08b88d31166)) (q (w 0x346466f479d9956 0x22bc41c83010f16 0x230c1d48b4917c2 0x22cc10182010f3a) (w 0x6e465588ab11a6 0xcdc5248cb48f3b 0x221441f837d059e 0x1bf40f381f111b2)))))))) (q (q (q (q (q (q (q (w 0x8040dc879d118e 0x45c46988b30406 0x136c2ac8dc0866f 0x5aa3cec583039a) (w 0x33476e8a69066e 0x157c1be8b22866f 0x20fe20d851c8fa7 0x552469c10318e1)) (q (w 0x1b3c5c14a699a72 0x32ae1db8da29693 0x18cc6778adb0dd1 0x5042954cb59196) (w 0x1b24087895699df 0x34660a28a7292af 0x2a8a69cc07f04c9 0x2d2446e4da3876e))) (q (q (w 0x389409a88ae9c4b 0x3b661118b029daf 0x315276dc1290679 0x173c6894c558446) (w 0x3b763b184e49a27 0x3b6645f8ed91195 0x1bd264ccc990c11 0x3b8e1d18edf8eea)) (q (w 0x2fa25bbc0cd16ed 0x3b5c1a04ee58af2 0x22bc10182010746 0x22cc5b388c31c4a) (w 0x2c2c4674ed78192 0x1b7c37e88d90ca2 0x1dec41c83a30dea 0x22bc06488b31dae)))) (q (q (q (w 0x1e8a76bc6c31c4a 0x3b9e102820309b6 0x3ba63658543119d 0x1f8c775c9f30dba) (w 0x8140ff86330bca 0x231c5b388c30d86 0xff46f14eed9dae 0x378e27d84f9019a)) (q (w 0x3b6e10182011db5 0x136c6f18eeb0f5d 0x2d9c46186c30ab2 0x232c1118ed7118e) (w 0x1ad47544de39dda 0x391c4674eeb9612 0x22fa777c6f317d2 0x2c0a778cde31612))) (q (q (w 0x378c45f8ef10d62 0x378e77688cb0446 0x229a776c5810de5 0x3b644534de39bc6) (w 0x233c418861f1dce 0x2e0c35886cb1dd2 0x3b5c4638b671186 0x45c5354de39bc6)) (q (w 0x229c1a088bf00fe 0x20e4418877b1dce 0x8042c083a31486 0x230c71288af0406) (w 0x29ae76b88c716ce 0x3b6c3bd8839032d 0x38944578a6b10c6 0x3b5c4638b671186))))) (q (q (q (q (w 0x38966d788b294d7 0x29ae6f188d914d6 0x1f0a6f1c55913e1 0x4d419e4ed7820e) (w 0x1b1c1c38d889db3 0x3b6e0e7815a9b13 0x2212535ca6b11b9 0x334080831b0702)) (q (w 0x29ac45581ff0406 0x7943e188a69de3 0xddc1c088b3110a 0x2a5c7788a6b1156) (w 0xc544554ef1917e 0x80c54b81ff14d6 0x3b544554ef19de2 0x3abc46e4ef394d6))) (q (q (w 0x3ba446c4ef5917e 0x15c4774c6ff118e 0x1b042858b090dbe 0x1dec442883911ba) (w 0xc6419e80cd01b6 0x22cc77a88af0252 0x136477888631de6 0x7fc10182010f46)) (q (w 0x22fc53588ab040a 0x71c6bd4ef1952e 0x3bd676a88b29af7 0x17aa77bc21d04c9) (w 0x71c2d74ef988ee 0x22cc0648ee89df7 0x1b7c36788af1682 0x1dcc41888dd1612)))) (q (q (q (w 0x22ac10088bf1de2 0x19cc65a4ee994d6 0x16047768eef0b4e 0x3ba42ac88310fa2) (w 0x3b62777c0c9118e 0x231a100c2030402 0x221406481e503fa 0x3b5407383371166)) (q (w 0x7fc1018319062a 0x2a5c7748a6b1156 0x7f646e82010ee6 0x22ac0ff820316dd) (w 0x36bc46e420194d6 0x23647738eee866f 0xcde46e8ee9066e 0x30da442c6df11b9))) (q (q (w 0x1bf446c880d103e 0x376a5b7c2050406 0x1fc0dc8167022e 0x80406688a70f86) (w 0x136c5b788c70ab2 0x22cc53588ab06ee 0x221477488dd066e 0x80475088ca8403)) (q (w 0x7f646e81fd115e 0x29ac45587651759 0x136c1028203101a 0x7f677481fd10c6) (w 0x1c045b783771165 0x80636f8a6b1156 0x171a0b1c07f02c5 0x3bca101ce0515ca)))))) (q (q (q (q (q (w 0x1564376882b0e4a 0x1b7c37e88c7066f 0x22ac36088bf06ee 0xddc19b488594d6) (w 0x2fc44638a6b1156 0xcde44281fd1186 0x230c19b8cb1117d 0x110a19bce2503fa)) (q (w 0x32c446148858836 0x396c46148af83fa 0x8044634ae583fa 0x1bc42f4855909ea) (w 0x1afc465863306ee 0x236410281ff15ca 0x22ac45788bf066e 0x20ac3b587e914d6))) (q (q (w 0x2e1446542018e4a 0x231c2ac86e90c66 0x230c36686df0e02 0x22fc19b88d903fa) (w 0x22cc392882b115e 0x2eb445542018402 0x80445788bf14d6 0x10ac1fe84428ed7)) (q (w 0x229c46785e900fe 0x32d4412861f0fce 0x156446586330dd2 0x32436e88c70d7e) (w 0x8140ff876b10c6 0x23640fe88c30d9a 0x3bd445788bf066e 0x7f653588ab0402)))) (q (q (q (w 0x23720ffc07302d5 0x4ec57941fd83fa 0x8165f68be88403 0x173219bc34310dd) (w 0xfcc3cb434387e6 0xfce1f9879e8b9b 0x39423b5c4831d15 0x1b04544479788f2)) (q (w 0x218e2738e6e8f3f 0x349a437c6c91b29 0x1b2c6f748a78d92 0x22be3628e029157) (w 0x3462459c6d51c15 0xe3c0d048bf8daa 0x230e3118eaa8343 0x3752463c61f19c9))) (q (q (w 0x72469448cb8daa 0x23663638c54919f 0x354246ec0091261 0x119469f493183b2) (w 0x2a263648d8c94d7 0x186a572c1d31aad 0x237230bc6170d62 0xec6b9461b80d6)) (q (w 0x1f442f48dd8886 0x1ac4b34af391f6 0x2ec6034b6f91f6 0x11e423e81a2975b) (w 0x7f406c80ce8347 0x36610a8318819f 0x3032202c1fd0809 0x27344a84c078252))))) (q (q (q (q (w 0x374c0aa4c55939e 0x1bb45ba8bea996b 0xadc6c84ce58d42 0x349e08e85189a33) (w 0x133c2b881ed0b8d 0x2408a4d298e06 0x107458b4d3f8022 0x7f44db8517023a)) (q (w 0x35460878d6c962f 0x1014225855309f1 0x13e26abc1fd0e3a 0x275c51585611702) (w 0x1bb401387f69adb 0x275c51584fb09f2 0x1cac07547f783fa 0x3742075c1fd0e1e))) (q (q (w 0x3cc0b24d8d8206 0x2d2c7544d918276 0x5aa5a5c1070d92 0x1aec5024d9583e6) (w 0x15dc2874dd192ae 0x374e227845b07ea 0x96a6eac55f1149 0x1ad436e4ddb847a)) (q (w 0x377e6ef8e0c9bdf 0xf661ec825902d5 0xf64701c07f04c5 0x10dc6bb43d9820e) (w 0x29546ed827e9c17 0x34ac6e9845d00ce 0xe3c10586bb060a 0xc84193838d070e)))) (q (q (q (w 0x376e6e881070d92 0x382a6e9c3f91ba5 0x9fc15e823f16e2 0x4ec695845d08ae) (w 0xe1c1ee8dd309d6 0x88c1038dd10d92 0x7bc56582530436 0x9540b3805502d6)) (q (w 0x31025b8c1071bb6 0x2dc41928e3118b2 0x1b2412a816700aa 0x3125b8cddb020e) (w 0x37840f28d2b08ba 0xfd40338167027e 0xc9418286bb0a1a 0x41c6ed82071ba2))) (q (q (w 0x376c5b883d90d92 0x7040e5883c818b 0x1ab43528e2c87b3 0x3c00c881696e3) (w 0x26da6e9c85b002a 0x286e2ac85a71436 0xb2a50fca1f17d1 0x35ac1e342cb83b6)) (q (w 0x149a6b5c3a305ea 0x149a6edc05500b2 0x29ba705c04d00a2 0x179c2f2846d0c6e) (w 0x10ac602446d83fa 0x16243794e258da2 0x48c2c585189ca3 0x1e6e3cd84229cdf))))))) (q (q (q (q (q (q (w 0x7f42c4858f14dd 0x20ac3c583c69d17 0x271e17b89c69d57 0x3b5635486b70a1d) (w 0x3b662d784650b55 0x5ba5dfc1fd177d 0x7f404e416f83fa 0x317e0fe8c5e813b)) (q (w 0x1c3a60bc1fd182d 0x7f4389470f83fa 0x137e0fe84de8e27 0x1c5238ec1fd0e39) (w 0x7f438d471583fa 0x1d5e0fe87568e37 0x1d62560c1fd1581 0x7f43a9475983fa))) (q (q (w 0x1c660fe87188ea7 0x9aa3a7c1fd0e9d 0x7f4686426b83fa 0x29be0fe8a6e9a1b) (w 0x1a1aac1fd06a9 0x7f4092400783fa 0x3ab60fe8eac824b 0x3b3a411c1fd1045)) (q (w 0x7f47624ecf83fa 0x3a361d48e8c83fb 0x1b74762c6cb1249 0x196c4d04ee794ca) (w 0x3f44b34ee98cae 0x1d3411c4eef81e2 0x14ec2cd4ef18e36 0xea42c386f69de7)))) (q (q (q (w 0x3bf638d87569deb 0x5045b8cb7114c9 0x3c0633586969dff 0x3c0e41c878b0791) (w 0x73477ac3a91dea 0xa6c14786969e0b 0x194430f8c989e0f 0x1d2c11b4c998b96)) (q (w 0x163c37c4f098ea6 0x3c362c08cd89e17 0x6400780151025 0xc440754f0f931a) (w 0x176405a80490f46 0x145c4db80270312 0x13ec27c86ed0dd2 0x20cc51589d71622))) (q (q (w 0xcdc7608eed1062 0x112a188c58109b6 0x12424485d98e3a 0x169c01383ff016a) (w 0x13ec27c8517136e 0x20dc5158b110fae 0x160426d88311066 0x357e0ec8d5e9e23)) (q (w 0x1822608c3891821 0x1dec55c833d0d3e 0xebc76f83389e27 0x14a278ac2330cba) (w 0x3c5e27786d50286 0x3c66131802f04b9 0x159a761c1411d85 0x8623e4c7550f92))))) (q (q (q (q (w 0x86618a8317004a 0x1b4412284350c31 0x3ae05a80ea9e37 0x26ba78ec9d718d9) (w 0xdd472c4a4f949e 0x38b63698e2c9cb3 0x142278fc559166d 0x10fa790c40f020a)) (q (w 0x3c8e2078509005a 0x3c9617a81290675 0x3c9e2c981230a31 0x5f2794c0570f01) (w 0x5f631686290d8a 0x314265cc6d31971 0x37841928e310d76 0x21fa795c6c9020e))) (q (q (w 0x1e542114f2d81fe 0x2ec0b544238f42 0x1b7c4d54f2f82d2 0x3cce32889d09e63) (w 0x1bd437b858d182d 0x3cde3668b849e6b 0x59279cc63b14dd 0x106c4634f3b8276)) (q (w 0xd1c6fa83489e7b 0x3cfe61089a69beb 0x3652502ca051695 0x5aa5a5c075020a) (w 0x161c5ef4f41820a 0x374c3808f0f0966 0x1944229845d08b2 0x35da7a1c9ab134e)))) (q (q (q (w 0xec79781691e52 0x1ecc380807f0f86 0x3d0c30f89971356 0x18b431484590586) (w 0x23dc17589a705d2 0x28726bbcf3107be 0x3c3c2ac858103ba 0x3cdc38089731302)) (q (w 0x187c4cb89ab02fa 0x194422e845908a6 0x16c42ac89729e53 0x202458c87d71962) (w 0x7745ef867f0b02 0x114c3808f0f0966 0x3ca4328845d08b2 0x3ca6014831c9013))) (q (q (w 0x3b244d388091355 0xbac6e98f311aee 0x114c16188f705d2 0x2632229c45d08b2) (w 0x18b431588ab0192 0x3152229c453133e 0x4a428e48098252 0x1e6e38e879a9aef)) (q (w 0x374e19e86a11c2d 0x1e8a229c4531355 0x4bc28c4f4389c6 0x307602a8c1c9e8b) (w 0x3d1e09d80f502cd 0xce41bb8db90ee5 0x265c36189a71222 0xec05e83f69e93)))))) (q (q (q (q (q (w 0x16040ef8d7c9e97 0x160471d851c9e9b 0x265c51f85ec9e9f 0x18b4314827d04f2) (w 0x18b43158cb8947f 0x3cb679688a09973 0x18ac4c688ab1355 0x3d2436e4f518c5a)) (q (w 0x18541188c3d1876 0x18ac1d189ab0d96 0x3d44229893f0c5a 0xea40e283cc9e93) (w 0x3d2465c89289ea3 0x15c21b4f4991ee 0x265c3638a3e9ea7 0x3d561578a6e947f))) (q (q (w 0x299435683bb068d 0x3d5e13e82790d9e 0x272451aca35078d 0xb0c361891106ee) (w 0x3a2a7acc453127e 0x212c28c836d0466 0x275c58883c7067e 0x20cc6b6878b0ef6)) (q (w 0x269c4f188391062 0x3d34094898d0dfa 0x1b74366898109b6 0xb0c4ad86210dbe) (w 0x114c49f8f49133e 0x187c7994f599eb2 0x35aa7adc9a71e67 0xb0c48883770242)))) (q (q (q (w 0x3d76229893f1252 0x26347adc6fd1eb5 0x1b7c65889811e9a 0x3d644b98f5d147e) (w 0xb0c7ab89290746 0x26ac7a4899f127e 0x66c1ca4f5988a6 0x284412c816b064a)) (q (w 0x9f41398eeb020e 0x1ad435986c108a6 0x163c7674eeb9612 0xbd44ad86211486) (w 0x4dc4f98a9713ae 0x35ac3c18785025e 0x3bac4888377078e 0x29944c089290746))) (q (q (w 0x24fc16186c11962 0x7f44614eeb88a6 0x1bb411a865b1ebf 0x1bd452183170dd6) (w 0x27cc54b89d70672 0xf1c3c18785139e 0x24441bb83a305ea 0x24fc161895b0d86)) (q (w 0x3d867a4899f08a6 0xc8c19380ff0729 0x26027b1c27d04e6 0x3d8436e86cd13fe) (w 0x3bac4b98f571252 0x26ac2298f5910fe 0x3d5e35683469dd7 0xe8c49486cf14ca))))) (q (q (q (q (w 0x1ec2224f598732 0x3d962ac8b7a9ec3 0x306620f81371831 0x2282775ceeb11ed) (w 0x7647964f6781fe 0x3da62a986e89e5b 0x1ad419144038806 0x5041284f6b8d4a)) (q (w 0x93a7b6c169183a 0x3a0a12bc04f04ae 0x94c2f64e8380b2 0x3dbe775862d0c52) (w 0x29ba7b8ca3f11ed 0x4241ca4f738caa 0x2cac35e80c10f02 0x94436783011952))) (q (q (w 0x9f413c862f04e6 0x94c7a484530c5a 0x9ce77589ab0d86 0x3d8c43f81211769) (w 0x94c229893f0586 0x90449489ab0d86 0xd9c0668eeb04e6 0x77c796431f863e)) (q (w 0x114c49f831f072b 0xe8c7ad8f30863f 0x26ac229893f0586 0x9cc1208929147e) (w 0x18be7a4899f1dd6 0x24a411882c314a1 0x24fc1ca82730482 0x1b0c19182f308a6)))) (q (q (q (w 0x94c317898d063e 0x24fc1d089ab1dd6 0x9cc120892908a6 0x37bc19342739dd6) (w 0x26ac3618273063f 0x2f6a129ceeb04a6 0x9ce229893f0586 0x8c43c189cf1681)) (q (w 0x24fc12989111dd6 0x6e460e439588a6 0xcb4128839504e6 0x24447758f4904f2) (w 0x23740b5427384a6 0x95c22c84371d42 0x2c2412082791e92 0x3bac13989290d9e))) (q (q (w 0x6e47b681b91356 0x3bac13c8f4904ae 0x29941dd8bce84af 0x9e4229827d0282) (w 0x9ce4d582731252 0x24fc1618377190d 0x95c129891108a6 0x3cfa12bc2731302)) (q (w 0x1afc7b742738dfa 0x29947ae42799356 0x95c43f82531356 0x3d94139898c84fb) (w 0x265c13e86c112e6 0x95c43f8f3104f2 0x24fc16182531222 0x8c47a4899f08a6)))))))))) (q (q (q (q (q (w 0x94e47b89ab1dd6 0x95e31686291799 0x29ba139cad51e49 0x24a213cc9e30556) (w 0x32cc695427d8d9e 0x2c2408386b30d6a 0x265c5158bb0872b 0x136c77683111062)) (q (w 0x22ac4cf86510c52 0x1bfc4d3862d0c56 0x1b7c380898d0ab2 0x4043e188f688a7) (w 0x244456f88a103ca 0x20c44b989d7072a 0x396c4c08eed08a6 0x22ac4cf865108ba))) (q (q (w 0x18b43158701131a 0x21fc36f86ff134e 0x2ae479e8f60872b 0x12a4259881f10b6) (w 0x187c2ac8a090dd2 0x1b044cb89730c66 0x194443f83950d7e 0x1c044c688ab133e)) (q (w 0x1bfc4d3862d0c56 0x18cc70643958dbe 0x5f412e8997041e 0x27b419e823111ee) (w 0x2c220bec2530252 0x20e43bd817d04fa 0x20cc58888310fca 0xe542c086511dda)))) (q (q (q (w 0x18b431588ab133e 0x1c044c686ff134e 0x1dfc4db417d8dbe 0x25cc2ac84db1d82) (w 0x20cc5158b1102fa 0x19442c08eed1062 0x1c044c688ab133e 0x1bfc4d3862d0c56)) (q (w 0x18220bec3950dbe 0xdfc1b784dd04f2 0x1c8c5cb8ab913e6 0x38c40f84af0956) (w 0x172c48886e91412 0x265c36186330c3e 0x25cc2ac8f370dba 0x5f44c086cd1962))) (q (q (w 0x19444ad8621072a 0x1c044c688ab133e 0x1bfc4d3862d0c56 0x240c37c417d8dbe) (w 0x4a41d18e3b13da 0xb3453742798b02 0x20dc2a58b32872b 0x24a43598a430a16)) (q (w 0x24fc7578b09020e 0x167c38586970952 0x18ac129817d0dbe 0x396c4c085810c52) (w 0x290c13e44538d86 0x169c3e789f30dba 0x24fc22989730ab2 0x167c38586970952))))) (q (q (q (w 0x18ac129817d0dbe 0x396c4c085810c52 0x83c12e427d8d86 0x11661bb8f0488a7) (w 0x9f4488817d127e 0xcec05a821884fb 0x30dc11a82f5062e 0x1dec1bb8b411096)) (q (w 0x20c44eb88390e4a 0x3dc222ec3a313c6 0x3d9c66f4621986e 0x244435a836706fa) (w 0x267c367892908ba 0x263437e89a70d96 0x1b7c0be893f04fa 0x1174488862112b6))) (q (q (w 0xe8c4f1883113ae 0x1b2c367899f1252 0x269c0be893f12b6 0x1b7c13e898d0dfa) (w 0x24a41188b408c43 0x18b43158cb90c2a 0x278c1188f588c53 0x1dec314899f183e)) (q (w 0x30dc40f89f31056 0x18845c1891106ee 0x1bf44d3817d127e 0x23dc36f827d131a) (w 0x4fb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,207993875794555023565875363844),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,1396151622304178198),(27,11437373174605322559513),(50,132504439890055),(56,7674638256169058181253),(71,62871706577752443885592712),(73,544759511306622050728527675525),(74,69218567184781239748165789),(78,571691990604895075436296667885347641917457),(84,53199193175658590463164552),(98,8265100717857529208985),(100,16711950529),(103,14942159953224739758086),(108,11363649242107861958661),(117,163423802254450953630540414980),(141,1396149973036507155),(146,3456759802610970293228846808983953707041439748),(177,761196308224721044),(183,262466865186185465618499870747),(187,8080475631340185878675),(190,16712032449),(192,1108007568553951367),(195,4169419072053170143261),(199,19647332235249081641074710),(203,1720428389808480311),(204,19647332212729983992594454),(207,130857387704535),(208,8117436686676624883865),(209,7564052382712339865754),(211,1108003719927685270),(215,703178657696796512912180224020),(217,28412044404934395033763862),(254,15089819494550180372486),(255,761196308224704645),(256,127008022667411),(257,6491004971315137158778943844130876),(258,197369921331294),(267,1315079681447600132),(268,6247229765882061438279230744051718),(277,810742502202318980),(278,1026915284316102788),(279,1026919682631049348),(283,1324087980348203014),(284,1324114368627269638),(292,9187519004481194483847),(294,74357461319984127709347974),(295,1035923583082487942),(296,1035927981531652230),(297,1925297),(299,136904970117284),(303,761183107104956453),(309,1806001728584532012),(313,215421214167891416914290016281),(316,4058720593213074628633),(318,136904969494629),(349,87971199090833),(357,11806208974138261053457),(369,61662338040781445480423556),(382,1396149973036482579),(383,14905230450026009223186),(392,33249186718604938862829592),(399,1121530459781890196),(400,103366241058964),(405,1107989974220185750),(411,548888),(412,1396149973036736550),(417,222108194734179),(418,104465886920854),(422,2892057),(426,262462330902642123870004674578),(427,15237289861050295271450),(433,792726454291079303),(450,117268165960611931365933084),(452,8633945525139679756445),(456,227806659927586938473215590408),(457,8633927506343123763357),(458,18777495598732707710884520403124232238),(459,103915929854108),(476,12886466742),(478,1035950524204638342),(482,436896998315573313),(492,85771571437601),(501,1031424932129874068),(505,224307217989731),(506,887298196832829572),(507,896305396087570564),(508,950348591616016516),(509,124804368744580),(513,114859906839988328357994500),(514,30225949706249592599789572),(524,1026937276964839556),(528,1468220762757849094),(529,262474119257666047147430658054),(537,999917328669024391),(539,1035945575865442438),(549,15053020595190753755202),(551,923326993851793540),(553,96768366002213),(554,932334193106534532),(556,6510092341),(557,986377388634980484),(558,4169428067708224069685),(559,119860593524899),(566,3969686470582679748221268326546125840978395172),(567,703177750449056501326776868884),(603,277330608654923736974124138512),(614,72845344589573134576918664),(623,262468981064678267941168398340),(626,14757800630218742456338),(632,75564874335441879278264467),(644,120960574849172),(648,1396149973036736534),(659,122060220711062),(662,123709488226454),(668,15385007946422381330458),(670,16846135482),(673,1720437186975506519),(674,1121518367436087431),(675,1535760461839351828),(678,1585320401255964704),(742,218259904036963),(744,15436906723),(748,262470492037476332790507159556),(753,279807698323500494243930701892),(759,129757741613220),(762,130857387319462),(779,130857387475110),(781,1040456870329131143),(784,136905775472793),(788,93700827876690943506128949),(800,2271899778577775274351287710793772),(804,1026937277233332422),(805,131957301805228),(806,130307430383788),(815,15053047628335000698926),(819,131957436235982),(820,131957436039342),(821,131407076245678),(849,235302065684530),(879,2097401),(880,2271904730338006202848682145497134),(881,74357940935341591244529842),(882,16846110906),(903,1751936540138848260),(904,170427993604121),(905,1769950938648330244),(906,1787965337157812228),(907,1121523314164293729),(908,1751958533056086060),(909,1823994134176776196),(910,1842008532686258180),(911,959366236768223379),(912,1878051627853185044),(913,414377898989232148),(914,3547445),(915,9187469458837173674137),(916,3252489),(921,3449113),(922,3514649),(923,3547417),(925,3318043),(926,1153027618216861757),(927,3547421),(928,633898146528692003997742284960),(929,3514655),(930,3547423),(933,3252519),(935,1769972931565568044),(936,11252991316006586122306),(937,1783483730447679532),(938,14352044320389790793794),(939,1819512527466643500),(940,1842030525603495980),(943,3350833),(944,14499618272979467206722),(945,14794766178158820032578),(947,2531609),(948,169881795002428),(949,16108069005),(951,115154169283443240294711316),(952,3763572688035064102965),(954,3137847),(957,3547447),(958,14942340130748496445506),(965,3547457),(966,3187015),(967,3984933619668022165536),(968,262473514794756239832709087236),(969,3318085),(970,3252551),(971,125359158239381),(972,3318087),(973,30830486412040401280090116),(974,436896998315532310),(975,1121517267924459668),(976,14610298737421724516418),(977,229254751731762),(978,231453774987314),(979,237501088940082),(982,80273342496875),(984,18740379517029239962648584),(985,1121526064957112516),(986,92919471218838),(987,3514709),(989,1108007568553975958),(991,208914793013293),(992,12654934865557425012774),(993,92919471218836),(995,92368775725188),(996,2150173130585465956269840052797468),(998,1026900988382969956),(1001,436900845263781917),(1002,279807093712985200344974098464),(1003,3514721),(1004,954843394345042004),(1006,864771401797632064),(1007,1080944183911415920),(1008,963850593599782998),(1010,3416421),(1011,3449189),(1012,3481957),(1013,1040449725516931225),(1014,3121511),(1016,3449191),(1017,3481959),(1019,567608602161261665320271579373110506438662),(1020,20871626814),(1021,819735405523927094),(1022,1589788262325731336),(1025,279807698323500495343442067494),(1026,3481969),(1027,87971199107205),(1028,15237433991081509568537),(1029,3023129),(1030,227055728476210),(1031,1035908187637710950),(1032,684627416702812184),(1033,1008886589873487968),(1034,810728206269186100),(1035,657604719426961424),(1036,1121499673590669445),(1037,69521167673649411661299865),(1038,7084373967159050666048),(1040,14056927951404959334448),(1041,51177427936563469212387987540404125700),(1046,3137893),(1047,125908377272456),(1055,1540340480276619286),(1056,1085493419378909320),(1061,208914793111597),(1062,73752887527039390570430612),(1073,1121518367436087446),(1079,990910129817165977),(1080,136354073264332),(1090,13154451527),(1091,1085493419378278533),(1097,6752237998240103989380),(1107,8117535783463230546077),(1109,1121527164602957921),(1111,125908847075538),(1113,968391031162069127),(1115,131957301805245),(1116,1116993323170717828),(1118,1396163717603188786),(1119,968374537145360519),(1121,15053034108739421585474),(1123,1612350795918647366),(1125,968382783818088601),(1127,175926222905361),(1129,1031423832416788613),(1131,1040455772025577641),(1132,1062975418758766761),(1134,1026937276561793160),(1140,1544768760739938326),(1153,1724912745834758166),(1164,11363464595622852796441),(1165,5838921781),(1176,53330676531229),(1187,1098977825887781011),(1189,1080990366486618164),(1191,1396163717603188789),(1192,103374594981762691779313686),(1193,93700606277005852296093749),(1195,959366238378991749),(1196,1387144422915194916),(1198,9002835366219214913669),(1199,98966516015165),(1201,7859263343234412232836),(1203,136349240836228),(1239,1441187618913443869),(1240,12618036870511105556559),(1241,846776247090651269),(1242,25636356151),(1243,1540282755446382614),(1244,6383316631413488566420),(1245,1400667318371532822),(1246,96768365985831),(1247,1265563178176659478),(1248,28412966809682178847457288),(1249,436896997308571656),(1250,1540284404713701401),(1251,11363577188362718978073),(1252,11363577188362450542617),(1253,125908377272518),(1254,3383639),(1255,3383607),(1256,4169459613798752567344),(1257,382836208453287961),(1258,25636380727),(1259,3416445),(1260,3121505),(1261,486442092378947616),(1262,454916894987231264),(1263,7564052382712138514580),(1264,26297162157928485549711380),(1265,210014305050686),(1266,12544222866020157857817),(1267,1265563178176757782),(1268,423372453524684838),(1269,23019110462),(1270,1540282755446104086),(1271,1396163717401862197),(1272,1531274456680013844),(1273,3383679),(1274,3137917),(1275,423385098378190877),(1276,50583373856828),(1277,1585320401457348633),(1278,125908377288852),(1279,5839167543),(1280,135802303979668),(1281,1098995421160833157),(1282,68916630976864702724112537),(1283,3121521),(1284,4169459615997977395280),(1285,11363464594523139842073),(1286,11363568183911840456729),(1287,13208364209916567396422),(1288,990909030104211609),(1289,1085491218409136281),(1290,3615931166605422510100),(1291,486424498045157408),(1292,1153054010859307228),(1293,3579091736499086557206),(1294,495449291633688608),(1295,4169428084752600662048),(1296,140754200477909),(1297,3121461),(1298,15348127970173423058976),(1299,2548021),(1300,17181360182),(1301,3416405),(1302,2892117),(1303,29319919527919614859722784),(1304,8338612924540942467096),(1305,1108012517094514854),(1306,1391648023146627120),(1307,127008023134358),(1308,28723347516),(1309,3449173),(1310,1099002018432434381),(1312,8634107674520225783943),(1313,210013029670967),(1314,3137857),(1315,3468280653921726627872),(1316,47833118277664),(1317,495431697299800096),(1318,4169459613248996737062),(1319,1400655222267109405),(1321,689132662241525788),(1322,8633945523490613698722),(1323,120960574922900),(1324,9445818439364976648352),(1325,11363577185613537116185),(1326,756688860037677108),(1327,14130714927699797540944),(1328,3023207),(1329,6715303975492518330420),(1330,16712106167),(1331,1116976830227316788),(1332,19647332235236435579551764),(1333,468429893161066573),(1334,47834460594205),(1335,262470492037476332793191841836),(1336,140754200223925),(1337,9076622340864785694855),(1338,140754200461495),(1339,1535745066797285396),(1340,1098981675319402643),(1341,1098995419684708499),(1342,9445818439365111021737),(1343,968383332164452484),(1344,64078713818876617916153884),(1345,819740899927097367),(1346,1108020212937572502),(1347,136903627292807),(1348,70730019575680607756501149),(1349,1107989974219931795),(1350,3579091739247529877536),(1351,1720437186975481918),(1352,1098981675453816980),(1353,13758939272),(1354,1053947328648847525),(1355,3416373),(1356,18135842874288826065534996),(1357,1585329197751713809),(1358,257522057164249056065618214932),(1359,117111746961555),(1360,69822808711137822655037572),(1361,855784546259771542),(1362,4058707070319363227680),(1363,508963389520445520),(1364,102770058244436240212721693),(1365,6641553030194527731764),(1366,7822144650911939199040),(1367,7895931627206777421888),(1368,1085473624411111560),(1369,725165861937872960),(1370,11342733448),(1371,8301741982433502462088),(1372,3383655),(1373,116010759012502),(1374,1531270607113969684),(1375,124825649627337670324174870),(1376,389300641935232441916208542080816939974673),(1377,131407076188334),(1378,8892402623948336406704),(1379,77379886544987041975279776),(1380,382851052867166237),(1381,869294244422164616),(1382,4169428067158266871840),(1383,85837312131222542831747084),(1384,3210026235790281318420),(1385,1085473624411127944),(1387,46732801359901),(1388,436878304268754969),(1389,3121509),(1390,20737392700),(1391,208913719271453),(1392,117111746961556),(1393,720660063086346385),(1394,3579091735398031007769),(1395,106389051217826614903808017),(1396,87971199107217),(1397,59379936641084),(1398,3121463),(1399,3394493676527376810022),(1400,1396151622304153638),(1401,16644120592),(1402,208914793406556),(1403,1121523313693851712),(1404,2398346975799809458208),(1405,414366904007229472),(1406,720662262310830213),(1407,2398355982999265525792),(1408,636376444459064147031975338120),(1409,125909249728676),(1410,20871741500),(1411,436878304268812317),(1412,16712122581),(1413,16712106215),(1414,16711999701),(1415,27808430166941764950343700),(1416,3449175),(1417,75264266387692935362035880),(1418,1724930340168548422),(1419,31240779577655527425639675988981227375052806209540),(1420,981902380337037398),(1421,73753330487615982296203460),(1422,1080994216388403336),(1423,25503309884),(1424,27985150012),(1425,436900847075950624),(1426,436899746759016480),(1427,1387141674270367780),(1428,1035927976699158551),(1429,1121496924677243028),(1430,12987016787982039588881),(1431,1441187618577842208),(1432,23690199102),(1434,1724931989905834064),(1435,1585320401457348673),(1436,8633945525140149616802),(1437,29319919505397767626555414),(1438,3514711),(1439,73751559406503730701631636),(1440,1396151622304178214),(1441,12544222866021097578525),(1442,140754200461543),(1443,140754200477877),(1444,16711606453),(1445,1013427027099984005),(1446,633898146528692003996467200157),(1447,75264266387694584629477544),(1448,140754200477925),(1449,1080989267109191734),(1450,1153045214430625887),(1451,19647332235247982129479712),(1452,19647332235247982129446932),(1453,53332622614557),(1454,12544200349122673680409),(1455,77380144857965164662227148),(1456,1544788004811014176),(1457,26297162157928486757777430),(1458,6198808623638150266905),(1459,16711868597),(1460,115466436739907112971780156),(1461,1153027620096827559),(1462,12987016787982039646225),(1463,136349240860804),(1464,1121523313090568342),(1465,810733700538114069),(1466,3121493),(1467,73752924623181824370901077),(1468,414377899324776468),(1469,414377899324776473),(1470,4169450606599632306224),(1471,1085498366040080493),(1472,208913383923781),(1473,16712122549),(1474,16712122597),(1475,1531305793096949828),(1476,1098981675453816996),(1477,16711999669),(1478,77682671415708310233940020),(1479,8523395679379461947524),(1480,25637150830),(1481,25503309916),(1482,414377900465684500),(1483,486439342995816468),(1484,1400652473018236948),(1485,423386199433396246),(1486,1098977826827509908),(1487,11363577184513824161817),(1488,227055459901495),(1489,436895896790540313),(1490,864776896871931929),(1491,382851052330000404),(1492,2810165),(1493,12986944728738600034329),(1494,1108003719121903763),(1495,1531332181376016466),(1497,1445673074249859080),(1498,19647258394216945212899348),(1499,1396151622304055321),(1500,3579082729299630407712),(1501,8855256872091256037399),(1502,1099004218328064164),(1503,945820043848148902110520942636),(1504,1261083214357930006),(1505,1098995421160382485),(1506,1031448573777313925),(1507,1540278906014556182),(1508,19647258394216945212899336),(1509,414366903872970784),(1511,1121531010141839510),(1512,10330415389651463372805),(1513,1031445275242299525),(1514,120960574455877),(1515,75566940623001156706558099),(1516,1715922041267961924),(1518,1441187618107924505),(1519,4169459613798282952752),(1520,25636298817),(1521,414379000178638868),(1522,6715317451105014849557),(1523,1531271707766267929),(1524,210014305050718),(1525,1531270608053313556),(1526,3137895),(1527,1121531562246709441),(1528,1121530463808921815),(1529,1121530463808970977),(1530,12886466733),(1531,1121523316177813670),(1532,117657945956485),(1533,9187582021885594353716),(1534,1121530462735098049),(1535,1121520016703365301),(1536,23958749244),(1537,9076811512392852299974),(1538,1108009218089869510),(1539,28413151353713248679698452),(1540,118210789040275),(1541,1117010917370028164),(1542,3468402264857574031380),(1543,382851052330000409),(1544,633896030576466281221154160797),(1545,1107994922022486151),(1546,131957435981998),(1547,33551491928950896100589612),(1548,886468435123296013547863326727),(1549,9445746396066401747101),(1550,91819959591047),(1551,508963389520183334),(1552,508963389520085030),(1553,9002826357370088792197),(1554,25636298807),(1555,13171484235866900856880),(1556,633896029395829624506663829661),(1557,187473981046844),(1558,32644649999299481734447124),(1559,3726625153942800531476),(1560,267426484283635822124312592404),(1561,87971467567237),(1562,6752319063033396625460),(1563,208914793406524),(1564,129757741613093),(1565,16711999717),(1566,16712081633),(1567,9445602264932722991264),(1568,963869838073323654),(1569,1040435979809603759),(1570,633896029395852146353091379345),(1571,114362497957957),(1572,103366240837765),(1573,1080990368634101844),(1574,1035945576267300947),(1575,1108012517093875847),(1576,959382182505652377),(1577,124807187701924),(1578,15237433991081509568534),(1579,124806717800596),(1580,968391031027835033),(1581,1153054011731746992),(1582,1067447680156934276),(1583,386578382959305069783817540949021120692241),(1584,1013430327111630998),(1585,1040432131183132807),(1586,25636298814),(1587,1080963973643952151),(1588,74357940782199410422628500),(1589,50583373881404),(1590,208912914022429),(1591,864795044049420444),(1592,1031423832416747653),(1593,1108016912255041711),(1594,1107986125795221654),(1595,279805582186631672750512930848),(1596,13208364209916567396390),(1597,1040435979809628310),(1598,127007552766087),(1599,117659959222405),(1600,127007553347720),(1601,34155954825241364089143328),(1602,100616455241791),(1603,391848905736060960),(1604,1441187618913386528),(1605,1107986125593821247),(1606,47834259267606),(1607,1121530462734917815),(1608,1121520015226888373),(1609,132506252263560),(1610,391859900852183065),(1611,1121500773102297223),(1612,4169428086951623770150),(1613,1153045214430232671),(1614,1531270608053510173),(1615,1108016365720871110),(1616,9002970490149545255045),(1617,819740898450972726),(1618,1035913683047817277),(1619,125355601207437),(1620,1121499673590669476),(1621,9076667379610442653865),(1622,140754200223957),(1623,140754199961781),(1624,16711868629),(1625,9002880402216092672153),(1626,28412966877236173258014740),(1627,1441187618577883165),(1629,25637543998),(1630,1098981675319574661),(1631,1747442840008957956),(1632,564567155771003225575670390932),(1633,126037194884609667079249988),(1634,15384967400829514850324),(1635,1396149973036736537),(1636,869298093987987519),(1637,436899197338763296),(1638,123314603042287727034376258),(1639,64079746868077093224218708),(1640,111225344864159682825683021),(1641,7822306782151550607506),(1642,1585320401255530525),(1643,27716730942),(1644,436900847075967008),(1645,27808430076882417256439828),(1646,1026918033095172228),(1647,1121499673456427156),(1648,936862535100989575),(1649,9003002017000365400221),(1650,3394583748519655612436),(1651,981897982156210240),(1652,62870636594536924620849285),(1653,25636356155),(1654,15385025961370243866674),(1655,9076766473646994022553),(1656,132505044287624),(1657,14130629332913497522198),(1658,7822126636516986896468),(1659,1585320400853270560),(1660,25502244924),(1661,14020552433290116235324),(1662,25635987503),(1663,131957436039345),(1664,127008492937426),(1665,1603340298196131876),(1666,1396146124343336982),(1667,208913383825467),(1668,13208337187768711176199),(1669,13208337187768912715823),(1670,6896281739058667973788143892611076),(1671,13134568226422474448964),(1672,25636462686),(1673,1108016365720871127),(1674,9003002018100078477460),(1675,1085476375001964680),(1676,131957436063921),(1677,1720568578212225056),(1678,990910129817165981),(1679,15237501552774313558053),(1680,108312969494662),(1681,127008023158934),(1682,968378385771700374),(1683,12617996332616565071891),(1684,1085491219550183581),(1686,25637544127),(1687,70730204196258027511496836),(1688,9445602263833748308143),(1689,25502916700),(1690,9150584977888808198276),(1691,118211594346631),(1692,96768365985945),(1693,959372835784401053),(1694,279805884676489628720654983221),(1695,954862087519248519),(1696,127008492937429),(1697,127008023117960),(1698,136355616866513),(1699,20871651383),(1700,114860497122293386478002258),(1701,53332488454176),(1702,2941239),(1703,46733606707229),(1704,7859209291242790887558),(1705,1724912745834553363),(1706,14610298741271156064322),(1707,462801633311871895403208335077465005277188),(1708,15532302638996890222600),(1709,1585320401457291296),(1710,436900846606204960),(1711,1585320401457127453),(1712,134153036538019),(1713,9445602263833278390417),(1714,959366236432547868),(1715,869294244891959444),(1716,1080983771162443888),(1717,2398346975800010866710),(1718,229253879316557),(1719,118211795656837),(1720,114362967720069),(1721,1026937276561686660),(1722,1945608371512672288),(1723,12617996332615760011289),(1724,13960265861),(1725,1585320401323089945),(1726,423374102792110112),(1727,9002970490152766840979),(1728,29319919527918515347783700),(1729,25569378366),(1730,936857587298787463),(1731,122060220588167),(1732,1031430430090764457),(1733,851233662195957792),(1734,815239503753126021),(1735,9187577547977009832093),(1736,968373436425642131),(1737,7261894951168312449307894763348000),(1738,1013416029299310728),(1739,1396151622304153622),(1740,125908847091925),(1741,1468220762757849127),(1742,11437445226701466550279),(1743,13208337187768711651407),(1744,92919873732657),(1745,869295345141883030),(1746,208923115626588),(1747,12544240884268098854917),(1748,208914457567285),(1749,40546200512424589341321283599322071191),(1750,486442092378431513),(1751,16712081601),(1752,9002857884217955819673),(1753,1153045214564835488),(1754,34156139369264188054274065),(1755,210563054059570),(1756,229255758520380),(1757,210564060848188),(1758,1121513419298078868),(1759,99516540985477),(1760,29319919527919614859411478),(1761,14056855885013754445856),(1762,9076798001593969991833),(1763,6509994013),(1764,25703448636),(1765,436900845062627357),(1766,3579091739245717749789),(1767,3579091735397427052573),(1768,117110136447109),(1769,846844681832268992830538719254),(1770,136349911621725),(1771,896308694622478468),(1772,7785255666367503343748),(1773,122060220457095),(1774,968361891083649159),(1775,34156139364759488579469348),(1776,87971199090823),(1777,1531277205459083284),(1778,73752887527039391577047172),(1779,959370086871089300),(1780,9003096601389706944685),(1781,92368641204257),(1782,756691059329900678),(1784,1099008066954502308),(1785,1108003720128938134),(1786,74357424264358147099312296),(1787,1121527164602982497),(1788,12544200348022960726041),(1789,272378244514564324466885181462),(1790,127008023118020),(1791,4169450606599632306256),(1792,1098999269787607236),(1793,96768366002329),(1794,1153054011597529264),(1795,24092983358),(1796,1031423832416821381),(1797,122060220211335),(1798,13134590746619634556964),(1799,29319919527921814218211350),(1800,436899197472735254),(1801,1153054010859307168),(1802,1531276106215890964),(1803,12617964804669589348377),(1804,633896029395852145253445492884),(1805,1387141674270367764),(1806,9187491980684071280800),(1807,1098999269653364869),(1808,1121517267790217349),(1809,29319919527919614859386902),(1810,127008694296791),(1811,1950076232515371028),(1812,436879402572398614),(1813,761196308493181061),(1814,1040432131183288470),(1815,1040435979809603750),(1816,9002898420463094104198),(1817,1261037034668236822),(1818,10330613566177009647636),(1819,1108007568822427798),(1820,1013396238090027156),(1821,1544788004341030967),(1822,3579082729299630284829),(1823,508943595894923317),(1824,120960574529669),(1825,382841706615406621),(1826,1076486769141743812),(1827,1121523316177100897),(1828,1108016365720846543),(1829,1031427680908943508),(1830,1711429987586285621),(1831,8449559153044570308740),(1832,210014103625815),(1833,414366904007229469),(1834,1153027619291398207),(1835,72846193301955953478926468),(1836,11363577191111095369757),(1837,16712106199),(1838,1585388575674605662),(1839,1040449725517054102),(1840,1067452079008948356),(1841,92919001432212),(1842,62871263855893024783581320),(1843,125908511531156),(1844,127008962683044),(1845,129757741752484),(1846,1013416029299327124),(1847,1540281106178916377),(1848,3579091739246523244569),(1849,12654849277920501211156),(1850,132506252247176),(1851,1441187619047645216),(1852,170427993727001),(1853,125908376821907),(1854,508962289069072444),(1855,87971199107207),(1856,1013427027905642644),(1857,1108003719927357575),(1858,1878054926186635317),(1859,11806208975238779346969),(1860,1013431976714674336),(1861,262472003526792244406432153644),(1862,175926223011865),(1863,1441187618913443865),(1864,125908847075476),(1865,968373436022988947),(1866,1098999269652856979),(1867,1085493419378417797),(1868,125908376780947),(1869,8117288054694580748349),(1870,1013394038731186312),(1871,100616052613255),(1872,16711983287),(1873,114362498228377),(1874,170427993702422),(1875,130857387614374),(1876,959366238378950809),(1877,1715907196317302832),(1878,262470492037476332793527459884),(1879,16711852215),(1880,508962289069072437),(1881,1121531559897653398),(1882,1121514517467422873),(1883,134705678311574),(1884,108312164221061),(1885,968374535467376775),(1886,486442092378890272),(1887,74357461193875090933334166),(1888,495449291633631264),(1889,999917329071923353),(1890,1121532109115932726),(1891,229254684647484),(1892,981897982155882520),(1893,1053966022494265479),(1894,15237433991081979469849),(1895,517280375147834833896466210006864568139782),(1896,208913383727149),(1897,1878051625705553965),(1898,1022438075987951764),(1899,959366237774938265),(1900,1585320401457225760),(1901,10330307299411780313096),(1902,2150158273189152981948456065581074),(1903,20871757886),(1904,170981642264638),(1905,170981440626743),(1906,210021687107687),(1907,136905573056566),(1908,131956831281231),(1910,210014103674967),(1911,1116979029519540358),(1912,30830043577577798159613956),(1913,123160269398222),(1914,53330676514848),(1915,792728653515522181),(1916,9003042556543770403012),(1917,1585320401457250329),(1918,262463237744553761983627837444),(1919,9187518998431061581977),(1920,72846488530926476014780590),(1921,1724914395572043808),(1922,6510092348),(1923,1085498366040055973),(1924,32038674285319895036256262),(1925,1720435536634175550),(1926,436899747228794912),(1927,1008926177124515936),(1928,7768425352015874300990411751727170),(1929,1072180899670766655730818007062),(1930,56628540252207),(1931,122060220588179),(1932,96768366002309),(1933,1040455773166313607),(1934,229253879136285),(1935,1585320401457291329),(1936,120960574496901),(1937,990909029970133125),(1938,11437373172956055117849),(1939,188022327492633),(1940,11363505130768278126597),(1941,959370086870941849),(1943,87971199082632),(1945,508963389520199728),(1946,115456216144786130077171756),(1947,16711983319),(1948,2292182188181057955849465059819566),(1949,968361891083747475),(1950,1612398075589746789),(1952,959354691828908165),(1953,1878054926522138643),(1954,12617996332616565317651),(1955,968391028141875336),(1957,7342691439533838475398),(1958,3579060199205053530137),(1959,3579060201954503745558),(1960,175926222913561),(1961,1035945575865442455),(1962,2251609936497372893390938420232236),(1963,1108020211259728038),(1967,2211017883516157902312198535028742),(1970,436895897461628953),(1972,208914457780309),(1973,135802303979684),(1977,18777597050402363529304283675741339692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695618,get4 s2695618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188413e8b85132d 0x27b430289e884fb 0x9e42c08e3b1e9e 0x1792310c1290746) (w 0x18cc30f88f708a6 0x20c43f282530b96 0x88c12b445393c6 0x11744cb891111ee)) (q (w 0x1dec19f823108a6 0x1bf44d389e31072 0xe8c0948621131a 0x1b344cf89291302) (w 0x256c36e86cb0d9e 0x21fc0be893f0dbe 0x26f460f425784fa 0x18a418e899f041e))) (q (q (w 0x23dc415877b0e4a 0x1bf44d386330dd6 0xddc7b280e3131a 0x1b04488899712e6) (w 0x95c35286c30d7e 0x5f449f86df04a6 0x278a0bec27d10fe 0x71c50f42538732)) (q (w 0x36ec37a42578b0e 0x16042d3427d8ca2 0x19ec1e189e288a7 0x275c3ff8835186e) (w 0x18cc3f78ab90fe6 0x4040b243c38ca2 0x18dc31a8a6e8c53 0x18b64f689028c57)))) (q (q (q (w 0xe8c0948a4313d6 0x18d658a8be88c5f 0x30da3bfc3c3118d 0x29141e347819d56) (w 0x16046bb485b93c6 0x161432d86f290ff 0x23de2c7844a9143 0x3332488c4d10b81)) (q (w 0x24a62d585af0a9e 0x24fe08e81270e39 0xf1a4adc36f0dd5 0x1d4a4b9c37b059a) (w 0x39da4c0c0610e52 0x38c603498d83be 0x157c5d549978ab2 0x1140218dd2933f))) (q (q (w 0x1d3c3a449a78252 0xe743ab4a3f8472 0x136c6b64a51874e 0x2c561cc8c6495ab) (w 0x3a92599c10b17a5 0x1ec0574bab822e 0x4d44f688bc9763 0x306245ec9cd0b06)) (q (w 0xabc3044bcd846a 0x4140b34bd38556 0x18a60f2862897b7 0x26aa603c1e50f69) (w 0xdf4636417d82fa 0x1c7420f851a9357 0x124c3794c19927e 0x1baa65cc58f0a2e))))) (q (q (q (q (w 0xe8c37a4d2b8c7e 0x124401187909aef 0x26dc70a851b02ae 0x136c27d84fd08d6) (w 0x37be20e8a6e9ba7 0x112a17fc71b05fd 0x38562c4858f15aa 0x3a961b982130639)) (q (w 0x10f2755c37b1a55 0xe3c6604eeb899e 0xdb43754cc181fe 0x33060f28cc09e5b) (w 0x9fa798c24b0c31 0xd2c1da83b70412 0x203279fc17d0692 0x124c33c4f498c4e))) (q (q (w 0x154c3d04f4f8912 0x8241a34f598ac2 0x4bc17e4f5b8416 0x9fe0be827e85fb) (w 0x2c02563c17d158d 0x5f41c94b0182fa 0x2c6e0be8b1a8727 0xe2259cc17d1671)) (q (w 0x5f45af438982fa 0x30a60be8c2896bf 0x2a523a0c17d0e81 0x5f40074a9582fa) (w 0x31160be8c44801f 0x6200ac17d0029 0x5f4544401982fa 0x36ae0be8daa9513)))) (q (q (q (w 0x34ba5a6c17d1699 0x5f45204d2f82fa 0x38660be8e189483 0x2952589c17d1625) (w 0x5f45a74a5582fa 0x3b2e0be8eca969f 0x20320bec17d1821 0x2ce41904c11865e)) (q (w 0x7940f988989ebb 0x1d0638187409ec3 0x32ca7b1c00f1029 0x4cc0754cb38d8e) (w 0xe7c3ab40eb866e 0xe1638c83849ecf 0x3db600780190ff5 0x3c00c8015101d))) (q (q (w 0x1d3413482369edf 0x182420f871b05fe 0x2ae440685cb141e 0x8c463c42ff8b96) (w 0x3dc611d8b388e9b 0x3d8e00c80151ec5 0x17ba7bac1e50f85 0x7cc3e146458c8a)) (q (w 0x3c00c87c69eef 0xf941da8a549ef3 0x38c4354f7b87d2 0xddc3784f7d91fa) (w 0x86414183c69eff 0xdf44444219862a 0x3e0e03f84429f03 0x24227c2c1e70f85)))))) (q (q (q (q (q (w 0x324a7c3c87701c6 0x76c41e4f8980fe 0x3e3617987a29f17 0x3e3e1058207064d) (w 0x244a7c8c5cb0bcd 0x21a27c9c88101c6 0x2dce5b9886101ce 0x3e5648580e310f1)) (q (w 0x3e127cbc07902d5 0x1740ac4f9981fe 0x100402280609f37 0x374c28d81570386) (w 0x3d64394812302aa 0x204a030c4db09fa 0x9fa394c0f101fa 0x38ca7cec2d905c2))) (q (q (w 0x79c4474e338246 0x45c3da4f9f83e6 0x3e8e48888429f43 0x3e9636382231711) (w 0xc84500821b1e7d 0x3ea60918c0c9f4f 0x3c00c80150035 0x2db60f08b6c9f57)) (q (w 0x11025f2cbe510d5 0x84c18a4fad88ee 0x547bc4faf86e6 0x3db600a8f6c9ef3) (w 0x38b21dac3b504fd 0x1ae446b4fb18602 0x12242254fb39c5a 0x16bc2a68ed9127e)))) (q (q (q (w 0xfbc2c0814f01c2 0x3ed61218e2e8a9b 0x2c7e2f68367163d 0x39161758e4518b5) (w 0x88c6c48a5504c9 0xed61db83b49b13 0x1b1c1908c57163d 0x3ede32c86f4963f)) (q (w 0x2d327dcc28b0629 0x33f41e34b4d8e06 0x3ef632c867a9f77 0x3efe78c822f04b9) (w 0x3dec61482d50711 0x30aa7e1c1e51f83 0x30ae64e85630702 0x81c4568b2b11bd))) (q (q (w 0x252c1e18c789f8b 0x305430a4fc79226 0x229406e88829f93 0x3f3660986189f97) (w 0x268a01fc76b007d 0x100401287e51f22 0x48c07588311f62 0x136c6468be1022e)) (q (w 0x3340c283eb1336 0x2d41b687f681d7 0x3704591865d0fa2 0x156426d8ec11ab6) (w 0x32323b5c3c5083e 0x136c7318f91822e 0x3ae06680eb1f96 0x45c7d8c4db1919))))) (q (q (q (q (w 0x1b3c3618c691f9f 0x3ae07580cd0782 0x32647e8cc3d1225 0x242c118890d0732) (w 0x1afc5fd8e2d0692 0x1b74367832d0d5a 0x245436785931f9e 0x1f0c4344fd381d6)) (q (w 0x24343b581b903be 0x3afa3b5c901019a 0x106c7c8876b0486 0x1dae36784db078a) (w 0xd1475fc2bf1829 0x90c7d98e2d0bea 0x26dc2a685169fab 0x153626d8b3d0fae))) (q (q (w 0x164c7e9876b1211 0x222a075c0eb122a 0x102c21f476b94da 0x7346e04fd38986) (w 0x9fc27881489faf 0xe641a3823b0482 0x26dc59e88370dee 0x86c79f81171172)) (q (w 0xc8450089b30d4e 0xc04289838f1522 0x388e08b8e2289e3 0x3cfc63a821b1eb9) (w 0x362c5004c758602 0x388c0b28c750372 0x3f2c2b18f771322 0x136c4a184f1114a)))) (q (q (q (w 0x27aa63ac593019a 0x45c1a389b70732 0xe3c1c98c690476 0x31a26c5c301064a) (w 0x3d761808b9d1e7e 0xe644478f71068d 0xc0437686f70ac6 0x2cf44eb883706ce)) (q (w 0x3d7408b89b70f7a 0x1b3c36183251b16 0x3f14180859318ea 0x1c047e04c75819a) (w 0xa341c24d8b83da 0x1ba41a882af1ee3 0x156437b86f30dda 0x153441488371eef))) (q (q (w 0x3dd44348d8b1212 0x23fc06681850b26 0x7cc0ff8c349fb3 0x1f5c66a4e6d9cda) (w 0x1bdc41b8f110382 0x1afc1a4890b0732 0x156c36789010d5a 0x24242ad8e230dba)) (q (w 0x222c5b985931cda 0x245447f86cf1fb2 0x3347e284db18ea 0x33566558b3898eb) (w 0x3c32075c0eb18e9 0x5942ac81b90752 0x136c7c88f851322 0x388e0918c8c98eb))))))) (q (q (q (q (q (q (w 0x136c63a8e6d9106 0x3c4626d8e2298eb 0x31d663a80ff1106 0x2e9a7ecca6d1149) (w 0x31d47ec4fdb86fa 0x77c2ac8f0c98eb 0x31d65a48c749e1b 0x44a5fcc10317f1)) (q (w 0x44e05d8009027a 0x13c646f859309e1 0xc043528b15068d 0x38bc5f489a2962b) (w 0x2c54191821b076a 0x2cf441b8ad3135a 0x9040268593136e 0x45c27880f712ce))) (q (q (w 0xe3c4d988df0602 0x2c561808fa689e3 0xd147b5821b0769 0x3dc4b382410696) (w 0xe3c4d984f1162a 0x13c618088df1286 0x13c27d3c5931735 0x2c52278cc751692)) (q (w 0x9fc4b383650186 0xed41a3823b0482 0x2804353821b0442 0x20a46998a910642) (w 0xc042b18beb0f6e 0x2fe44b34b1591be 0x144c27980bb0226 0x136c4a188a5162a)))) (q (q (q (w 0x2ce41da8aa297f3 0x27cc6324fdd871a 0xcac5f583990f5e 0x259a7efc4db0d4a) (w 0x9fc1208365017a 0xed43578aa3068a 0x32f45c4821b1e7e 0x2c545fc8fdd1fbe)) (q (w 0x136c46f8943114a 0x335205ecb490602 0x13c405e4aa38602 0x303205ec0eb18ea) (w 0x2c562c084f18ab2 0xcb45fd86dd1229 0x3f3c05e89150d9e 0x2fee7e3890c97f3))) (q (q (w 0x357443481b90f69 0x30f448485811e1a 0xd24485839917f6 0x245436786ad0d7e) (w 0x2f4532891497f7 0x90c1188fcf17f6 0x35ea5fcc0bd17f2 0x2fee27d8a2b0fa2)) (q (w 0x136c7ed4c758ab2 0x27cc4148f7699ab 0x156427d87af0f6e 0x362c2c989091e1b) (w 0x23fc45684db030a 0xf8c69686949f8f 0x1bb4489836705d6 0x20a43188b8d0c66))))) (q (q (q (q (w 0x1ebc3db8b9713e6 0x1afc485856317d6 0x245426d8a6511fe 0x24545fc8fc71116) (w 0x243205ec0eb017a 0x3ae5f486f31c8e 0x3dda34aca07186d 0x20dc3768a430312)) (q (w 0x37043de8b3d13ae 0x16042ac8c0d136e 0x198c30a418989b6 0x2e362b58870940f) (w 0x2f45fcc9ff1259 0x1f063e08e169a5b 0x4d4723c5831fad 0x74453b8bea9eef))) (q (q (w 0x160471d89b694ef 0x3f1e0ee885e97d7 0x374a7ebc1c71b81 0x1de45158735167a) (w 0x4d43ce4fdd8ee6 0x17cc1828cd28f3b 0xd9c1908c530646 0x13cc5cb86ed0c62)) (q (w 0xbcc19145f38d8e 0x1676228859c99a7 0x23727efc41b0a3d 0x6e46e04fe1885e) (w 0x7a41f04fe3822e 0x3f9e08b8e469fcb 0x207c7f4c9f313c5 0x3fc1c983209fd7)))) (q (q (q (w 0x3fbe20c84469fdb 0x16421b844d1cad 0x88416c8d7304c6 0x36c4193870b0726) (w 0x2ad47cc80ff1596 0x1641284db180fe 0x98419382b311ba 0x1b2c35a807f1a72)) (q (w 0x3fba72bc6c30dba 0x3fbe6b9844d0932 0x172c7f8c9ff1249 0x16f422383fd153a) (w 0x2ee27f9c6cb09b6 0x2a742e589890ab2 0x1c2c348844707fa 0xf7c36584db1fe6))) (q (q (w 0x3f6c49c4ff38372 0xf7c26d8ff31136 0x98c4268169019a 0x3fbc21b805900ae) (w 0x83c1108d730836 0x1b7c5808db11cae 0x1fc35886b50d96 0x2f428984f30dba)) (q (w 0x38f2426cd2d0d86 0x1dfc4954db18ab6 0x320a3bfc925122e 0x27fc4914e3d859e) (w 0x16c11882609caf 0xe8c0948157067e 0x1cdc3bd89411102 0x3fd609481889fe7)))))) (q (q (q (q (q (w 0x1bd27fbccfd1f79 0x27cc4068609065e 0x194470687e31572 0x1dcc19d4ff98b96) (w 0x3ff6141867a9ff7 0x26f27ffc05b02ad 0x18244dec2c3041e 0xf0c1d189d11ff2)) (q (w 0x21b432885cb0c66 0x21ac43c887b1102 0x83c3f18e0c93a3 0x34c070832705fe) (w 0x1fea17fc4db019a 0x1c5403580770166 0x3d641fe84010886 0x107417f8b971862))) (q (q (w 0x172c328841b083e 0x248c4958b530efe 0x21344e88ff1000a 0x1ad436f870109b6) (w 0x1b0c5858c3d0dba 0x1bd217fc0bd1a5a 0x274617d877f9b6e 0x330a17fc9ff05fd)) (q (w 0x124c418879b0802 0x16042ac83c51486 0x203419886f68f37 0x220457a881f13e6) (w 0x17243cd886d0dfe 0x136c43d8b451156 0x4dc09785810d86 0xcc62ac83110c9e)))) (q (q (q (w 0x20c44eb8d070fed 0x36bc436479b9486 0x197432888810f36 0xc4409781370662) (w 0x1426d81890b02 0x21e405e886b1a5a 0xbfc42688770ab2 0x2e5c2a688288313)) (q (w 0x136c4958b5315ea 0xcc62c085591246 0x27cc3fb83a70ded 0x1f3c093811d06da) (w 0x356c6e08b230fa2 0x16042ac84db03be 0x2f941c78a008f37 0xd5440647f7819a))) (q (q (w 0x47431f8ec1055e 0x2e5c0e98ae50f5e 0x1fdc78684fb181a 0x2d1c5a289250b96) (w 0xcc43cd89170dfe 0x248c49085590b02 0xcc6361800509b6 0xc84181821b04fd)) (q (w 0xcc23fbc393064a 0x34b442680bd13fe 0x5620c4c18905fe 0x1ef460c42ff934e) (w 0x12ac20e8b3a8663 0x161c7eb4ae58afe 0x2f960948bea968b 0x2fae2f68409116d))))) (q (q (q (q (w 0x30f43588f6b0be2 0x330e11186c30dba 0x275c27d80cd163d 0x160437b88311456) (w 0x2c7e2ac84db0746 0x195632a82330c11 0x21da6dbc6391e71 0x330c111886b163e)) (q (w 0x88c361831e963f 0xcf41c98cd2863f 0x1ac1308231047a 0x226407b81091026) (w 0x23240948fdd14ee 0x33400284db1242 0x29dc002879a94ef 0x174c1118cc3063e))) (q (q (w 0x17ca3cdcb1f0d86 0x1edc408882901ee 0x362427d806b00ee 0x219443b886d0ab2) (w 0xc7c0668cc30446 0x158c0e783908be7 0x204c42980f71132 0x16c035807700fa)) (q (w 0x232449b81291b12 0x29de06684db1242 0x16043e881dd1ab5 0x13ec03e8a2b108e) (w 0x136c45889171b12 0xc7c53b8559019a 0x17cc53b8ff51986 0x136c661831f0f36)))) (q (q (q (w 0x624696884d017a 0x15ac2b980188313 0x2f44ff88fc863f 0x3cbc40a40bd8312) (w 0x1bd20c4c1e71866 0x269c0ab45f3855a 0x2cf441b86fa8f37 0x10742c7865b0a2e)) (q (w 0x269e0f68fc0909b 0x3e240f984cf158d 0x15cc5c64a779426 0x190c20485ee963f) (w 0x334e2b18898971b 0x179a696c0cd1819 0x1f943d184fd0626 0x306446143139456))) (q (q (w 0x347c4db82f90b1e 0x30c43de87af042a 0x136c18984fd153a 0x36a254ec0e30b96) (w 0x1c944eb831d0bc2 0x30c61bb87c50f7a 0x2f8268fc8f7162d 0x2f426d83131062)) (q (w 0x154c68f43138b96 0x2dec093893f1862 0xffc509888301c6 0x3ec418983fd0802) (w 0xc4e4b280bd09b6 0x146c2c780450845 0x1cc43de8157136e 0x79c7ec4d1f89b6)))))))) (q (q (q (q (q (q (q (w 0x3e7478c4f0d8f6a 0x3ecc7168aa1060e 0x220c094892d0486 0x268c7d881171e1a) (w 0xc4e4cd88df0626 0x208c550c3a71f75 0x1c9418e8ea5042a 0x33143c288310f72)) (q (w 0x2b444964e2d89fa 0x5a40b588b9019a 0x3ce603f81e71c56 0x220c071806116f5) (w 0x201428d8f4f1e72 0x229439b89cd1476 0x20ac40f8825104e 0x18cc26d8c371856))) (q (q (w 0x18605e896506ee 0x158c3db88291efd 0xddc79c4fb3993a 0x3ce409188829e73) (w 0x136c7d988a500c2 0xc4c4d68633017a 0x3e4471c40619336 0x136c06680e71146)) (q (w 0x79c7d08c8c8627 0xc4c7ed88a31e73 0x3ac405e431389b6 0x3e861638fbc9d63) (w 0xc4e05e8eb10625 0x30bc6628a9d1a3d 0x3ffa54ec55309b6 0x106c3b684430e6a)))) (q (q (q (w 0x30c42f0851b063a 0x2dec26d8a9d07fa 0x230c58b4a9d86ee 0x26841cc8c19109a) (w 0x1b3c36e8fd5179e 0x2eec37e896109b6 0x49c71684011862 0x30bc54e8117023a)) (q (w 0x25845bd855309b6 0x213637e80bd06ee 0x347c4db8c1911ed 0x197478548f789b6) (w 0x208c22589a10732 0x49c49f8fd50692 0xbe436788f7022e 0x3fcc18b892b05e6))) (q (q (w 0x84c39289cd13e6 0x207c4eb820f042a 0x2134375876f1056 0x22045bd8c2f0aa6) (w 0xc3426d8f9312c2 0x2f41bb86fd0782 0xc4e37e83131d62 0xe8c4e48a271e49)) (q (w 0x10da3b7c8811256 0x213622184470932 0x185a030c31300c1 0x10746fd43138c9e) (w 0x4e43e648f78b1e 0x79c7158e391bc2 0x3340738f951136 0x3ce444d4a9d861a))))) (q (q (q (q (w 0x21e258bc4db1fb6 0x136c54e8b171c46 0x19c46d44a9d817a 0x2a7654e8e56962f) (w 0x2eee0948fdd1e49 0x22e2030c0611539 0x1c1c7368f0d1d2e 0x2a7603083c109b6)) (q (w 0x30be11284110bdd 0xc5a618c4c310e1 0x1c9410c4d1f93da 0x2f340fe42198f16) (w 0x2cf43be83170686 0x38543d18ad50fe6 0x1de42c78589152e 0xcec5cd87730eee))) (q (q (w 0xbd41bb84db0746 0x104401f8c2e8687 0x45c1a1403f844a 0x2f449689650ba6) (w 0x2b423bbc061153a 0x79c0b18b9b819a 0xbd456b88a506ee 0x1cd43db8dd2979b)) (q (w 0x374e3b2876d139a 0x2f3444180e31392 0x1ddc09a837712ca 0x174c05e8a9d125a) (w 0x3f6c446477780c2 0x13f45ba8da8953b 0x17c42f683fd0c62 0x3314398815689fb)))) (q (q (q (w 0x39ca5bac0290042 0x112c5ba8c190f22 0x173c492865111ee 0x1a7c17c820f09fa) (w 0x15842a98317063a 0x21ac7be8b7b1ba6 0x33422e8a9c89fb 0x398c6338b2903ce)) (q (w 0x136c61d8fb10f6a 0x13f247bc005017a 0x174c18684db0686 0x1e9a1a1c00506ee) (w 0x4dc10c81fd07e6 0x3df417a83a308ba 0xddc18684db01ae 0x1e145b441fd800a))) (q (q (w 0x86454b882b1072 0xe8c09b812f062e 0x21aa097c37705ea 0xd0c0fe812f1c46) (w 0x174c26d88f70ede 0x1405e83770d7e 0x1bf40308fcf1d42 0x1ac42f840618eee)) (q (w 0x894208812f8d4a 0x1841e0870883fb 0x1ab453987288433 0x226403f86dd02ce) (w 0xddc63586cf0ac6 0xd0e05e8459017a 0x1e8c18a85db0dd5 0x380a1f9ca9713ae)))))) (q (q (q (q (q (w 0xf1c57882c30462 0xe8c1f987850ee6 0x136c490898705ea 0x33439143f386ee) (w 0x2f41bb807f02ce 0x2f41a183f30ab2 0xd0e7e7821900c2 0x31e21f9c583166d)) (q (w 0x3c4443b44fd9c0e 0x38321a1c34300c2 0x116405e45db841e 0xfda1a1c3430edf) (w 0x389c3fa47779826 0x86475083428feb 0xd0e4ff89208433 0x942030c21900c2))) (q (q (w 0x99413082198566 0x1863b780608567 0x28ac64e8e2b1149 0x22e42c989b70f7a) (w 0x7cc3da84db022e 0x1dbe05e89911286 0x32747cf8e2b111d 0x164c4db87bd1456)) (q (w 0x45c26d8701103a 0x90c2fa8e2e91ef 0x1bcc4c483990c9e 0x2cf441b8be918ca) (w 0x1bfc4c78593136e 0x17d608b88f7126e 0x1fc75088dd1cc5 0x23de2c986350836)))) (q (q (q (w 0x1bf44a08b711276 0x29ce26d84f30e02 0x2dc44c788f71311 0x17d453989370dfe) (w 0x2f426d84f30ede 0x245a3b7cbf90beb 0xd0c38088f793fe 0xd0e030876f0bea)) (q (w 0x33ac1d9865714dd 0x20dc3df8c650de6 0x2cf42b0855313ae 0x164c4db8c0d0f7a) (w 0x154c53745f581c6 0x48c2fa476f8ac2 0x220c38189ad14e7 0x2a7605e89651286))) (q (q (w 0x2504436892f14e5 0x2f454e87010dfa 0x29cc4c74a9d80c2 0x253449b88770dfe) (w 0x2f41a18a9d1322 0xd9c664434380c2 0x20dc539c6ed0dee 0x6e43de8b3d13ae)) (q (w 0x1c146e089b705d6 0x250c2cf84db0b02 0xd0c03081170ab2 0x27cc4148a72953b) (w 0x33427d87af0f6e 0x2292539c4db02ca 0x29cc0dc81e51b9e 0x167c382858105d6))))) (q (q (q (q (w 0xd0c05e88830ab2 0x29ce54e80611286 0x156426d80e317f5 0x2f41a18a73153b) (w 0x3340dc87c294e7 0x156426d8c0d1b82 0x6a44fc4af18b02 0x3a8449c4b379a96)) (q (w 0x16aa5b4c5590622 0x27cc3e886f70352 0x3a427d87af1456 0x2da432e87570e36) (w 0x4cc59b836f06fe 0x136c5b8893b025a 0x16042ac892f017a 0x21b457888f7022e))) (q (q (w 0x4b40718fa8825b 0x156453980bd0b02 0x2bc2030c34300c2 0xba4674412d822e) (w 0x12a403988a310ba 0x1f7c07381b90396 0x4e46068dc11436 0x156426d8117027a)) (q (w 0x371c60388a28267 0x2f444085810266 0x19bc37441338dfe 0x2cf44eb88371dda) (w 0x161c4db8a1b0f7a 0x21ea50dc559022e 0x20dc0b18b7117d2 0x37040668b3d0372)))) (q (q (q (w 0x136c2c18c0d136e 0xf5c7594af18ab2 0x2cde06687c30d9e 0x136c776866f172d) (w 0x12a47514b698ab2 0x1f4428b85a70836 0x13ec3d78a2b139a 0x29cc03084db166e)) (q (w 0x355a59bc3430ab2 0x2b5427d80d701d2 0xc4441880491456 0x19445f48635083a) (w 0x160c59b8b7110f6 0x136c0998a1b15e2 0xcdc5398061017a 0x24aa099c3430ab2))) (q (q (w 0x27fc435431193fe 0xd0c099812d1437 0x3340dc8162825b 0x156426d8c0d1b82) (w 0x1f445b485a682c7 0x13ec3d78a2b13e6 0x2a0a578c55909b6 0x33407387c303ca)) (q (w 0x2f42c1816315e2 0x4b450d834300c2 0x18437f81330622 0xf5c5e7406194e6) (w 0x4ce2c08af0825b 0x58e0ee84b30b61 0x182188c4db18e9 0x1861a180bd153a))))))) (q (q (q (q (q (q (w 0x264426d8f911e19 0x284a1a1c9431106 0x284e2678f89158e 0x286e37689f5032d) (w 0x160c78f8ec70fa1 0x11641a14a7386ee 0x250c78880bd1286 0x371c7e188a48687)) (q (w 0x2a0e5fc888311be 0x22941b380e7174d 0x2fe446f89a71ef6 0x220c26d899103e6) (w 0xd0c03080bd1506 0x20dc72a86fa9507 0x48c2c989b7167a 0x136c61588a503da))) (q (q (w 0x3814327863105d6 0x1a6a54ec2eb18b6 0x31d44c84ac7898a 0xd0c03084db153a) (w 0xd0e05e8a8301c6 0x26b409189650be9 0xd0e1a180bd1506 0x2c3a2fac37715a1)) (q (w 0x4f43e64a838252 0x1b7a54ec1691e5e 0x24da030c34300c2 0x45c4db43118622) (w 0x81c104825c8687 0x265e2c1899695e3 0x176620f841d0bb1 0xf32189c41b0625)))) (q (q (q (w 0x26da587c1e1059e 0xb1455248e991d2 0x2da61cd8f66966f 0x31da5bac3a9151d) (w 0x1f41324ba7859e 0xe9c1668f08979b 0x72c2d44bfb873a 0x2d0e3db8b428b53)) (q (w 0x184c118841b16c5 0x2ec1a54c078c2a 0x164c0dd8cb49833 0xec44744c658246) (w 0x198430b48e98b26 0xbd409a88e898eb 0x31de0eb8d8091d3 0x259a65ac8e91259))) (q (q (w 0x8a42f84cc980d2 0x15430c4ce98822 0x2ad452a826280ab 0x2ad603f8ab494ab) (w 0x1f442d3486590ca 0x2ad655a88a89b9f 0x374e0c9808918bd 0x31d26fdcfc90c31)) (q (w 0x1ac7f04c75884e 0x332603a8cc89c07 0x1bda703c6611c91 0x38b61e48e15948a) (w 0x74444c4e498746 0xc4e11883129cab 0x1bdc379839d182d 0x39b653a892a9caf))))) (q (q (q (q (w 0x2492613cc271c19 0x37de32786511bee 0xc5a739c6531ee5 0x28d617a83a3146a) (w 0x255a67ac10119e9 0x1b4468949578602 0x234e18088d29a27 0x33a2709c6fd1c25)) (q (w 0xfc426f4ce98d8e 0x137e2708e6e87e3 0xf0a202c3ed0809 0x7b45a643c38c3e) (w 0x1fde7c787f6969b 0x2a6a01fc077007d 0x158c6724a9b8b0e 0x1e461f6879099cb))) (q (q (w 0x36da211c3ef0845 0x188c3154db78c46 0xfbe1f785d88c57 0x27422ecc6251ce5) (w 0x187c61349d18756 0x2efe6888bbe984f 0x11b2560c1bd1581 0xfc46ab446d9a06)) (q (w 0x340e1c08f1c87e3 0x2d12632c0dd18c9 0x15e47094b458246 0x6e464d4d578372) (w 0x13062608f789937 0x2f2737c61f00c1 0x164c5ba4e738c3e 0x245a4f7c9ef0eea)))) (q (q (q (w 0xe8c4f74e978192 0x3ac60e2888293df 0x3ace26184b9001d 0x552305cd4d0c15) (w 0x77c4304d4d83a2 0x1a7c5b14f0b83b2 0x22723e0c1290f82 0x5aa786c90d01ce)) (q (w 0x1ccc17f4f1d8b7a 0x1e0c3c389cf139a 0x1894313877e85ff 0xb3416387588eff) (w 0x1604688854c9e3f 0x17ee2fd85169e73 0xaa442c3fd1109 0x1fc4404f67822e))) (q (q (w 0x4744f381549ee7 0x26fc0aa411d89c6 0x16bc1a68154937f 0xd360e385830246) (w 0x2f144f3c0390a11 0x1c746664f79882e 0x82c104834a9ef7 0x3d562498f549efb)) (q (w 0x38b215ac2b504fd 0xfdc46b4f898752 0xde43ab4f8f87f6 0x8c2f3436b86d6) (w 0xde617b83168047 0xe6430e86b91c5d 0x1bcc37b841b0c9e 0x1b4c4e689f30a3a)))))) (q (q (q (q (q (w 0x187626884468bcf 0x1bca7c8c4e31de1 0xc4e43f8c550626 0x3e427cac0f912cd) (w 0x3b3462a8519075e 0x4a41968005139a 0xc7414183ce9f23 0x27cc189437386e6)) (q (w 0xc4e2c08129139a 0x3ea61d081c504e5 0x16727d9c04b0a39 0x3ecc7c8459d889a) (w 0x3e464e6812918aa 0x16041d187f90055 0x3eee27085189f67 0x1cac0764fbd8b12))) (q (q (w 0x3d12076c3370e1e 0x4d47d9470f89c6 0x3d1616788428e57 0x3ece07a81051025) (w 0x281232fc7590cbd 0x1f7a502c6b30d6a 0x1d9c70d4fc181ea 0x21944544fc382aa)) (q (w 0x3f5603f8ad29f93 0x1cbc54b89cd1a3d 0x3daa68fc1550e62 0x273c45e4fd7841e) (w 0x9b413883be917b 0x245c1ba888c877f 0x3b163678ec49fbb 0x2d8c19e869d0c15)))) (q (q (q (w 0x3f0a305c7c10d42 0x48c68f47c18252 0x182e094860a9f87 0x3c927f0c0bb0221) (w 0x117c1fc4b999732 0x176e3f285da9fe3 0x18b64f5862d0ded 0xfca7f9c3b1026a)) (q (w 0x22221f9c8bd0f9e 0x35844564ff58382 0xf241668b689ac3 0x10745074b69879e) (w 0x27cc68d46538ca6 0x146402484229a37 0x8247ea4ff98a2e 0x40063288e509fff))) (q (q (w 0x3f02801c3b30df1 0xdac5b44fc1820a 0x12f625e8c8086d7 0x38325b4c40d0881) (w 0x14543034c81861e 0x85401150058d3a 0x31449d402397a2 0x3c1fc4bd190f6)) (q (w 0x111c028843ca00f 0x3fce2c98ff2a013 0x3a08ec0d10239 0x1472805c4bb098a) (w 0x349a806c127083e 0x33c1b544e389c6 0x2442067c1d11a9a 0x107c55f436b83d6))))) (q (q (q (q (w 0xcd43064d27824e 0x204a19acab9157e 0x1c643ad460d80ce 0xe647174abf85a6) (w 0x3c161ba8f049a9b 0xc52807c3ab0ded 0x1d2410a874f06d2 0x4dc7d782391de2)) (q (w 0x1c9419c82fd0676 0x96a09bc2f50ef6 0x8847f682d70152 0x1e40f1800d0116) (w 0x1b545428a648117 0xb5e2ac898a8153 0x2f6a3a4cda91279 0x43c6384a8580ea))) (q (q (w 0x31c6273852497b7 0x1eb23a4c749121d 0x201c0b480f11d76 0xe0444f8f9f02ca) (w 0xb5c0a086231b52 0x269216bcc3715ea 0x36a449e82d70dfe 0x32c44ca890f12e2)) (q (w 0x20c44eb8ea11706 0x1b5431286230df2 0x299216bceb50732 0xb5c2bc85290d56) (w 0x26a436f81410daa 0x35e43d642d7924e 0x3ad66c384251e2e 0x3ad2330c661193d)))) (q (q (q (w 0x1e2c7464c9f8972 0x3ebe1bb8eb59056 0x1aac29250119b52 0x1b6e36d84992027) (w 0x327e4938c9f12fd 0x15146d5840f0f59 0x139c36087bb18e2 0x30f44d24dab91aa)) (q (w 0x106c215899d118e 0x1ba480ac81f1572 0x7b470e50178c46 0x20641bb890e9c3b) (w 0x405467c501986ce 0x227c70e893d2032 0x387680b854b0ac6 0x40641d48d8319f1))) (q (q (w 0x323c49e4d838c4a 0x14943558d839b06 0x1eb270ec6d51c3a 0x3c5c70e90159b0e) (w 0x360c78b90149c3b 0x25c470e89950d7e 0x26a436a8f171b56 0x6ac0d881549b07)) (q (w 0x249c6c1897e8357 0x1b0453a41b1993e 0x23d46c5889e94eb 0x243c68888311a06) (w 0x404449e88d51922 0x29d44b88caf121e 0x22fc3d64c918c46 0x227c18086c314f2))))))))) (q (q (q (q (q (q (q (q (w 0xd9c1be9019121e 0x1e2c4eb8e8d1b52 0x1be441c883111ea 0x188c380893d0752) (w 0x26a443e8c910c4a 0x25fc16b81b10af2 0x161c68841b1924e 0x2d244d44c9197da)) (q (w 0x231c6d789a4993f 0x32c44b84c919922 0x2654648893d1eca 0x10ac4ce841b1e6e) (w 0x25c42bc8ebc932b 0x188c35586c10a4a 0x26a40e3899514ca 0x6c44c58c9f121e))) (q (q (w 0x25fc36a82d710fa 0x18cc75e41b1924e 0x26562af8dcc85af 0x36bc4994c9183a6) (w 0x3d642ab80ec993f 0x360e19b87150f42 0x27cc4158b170de9 0xc5c51a87650e4a)) (q (w 0x2b7c4b54a3585ea 0xf2c1678975187a 0xdd40ea8783103e 0x2f844fa8cfa962f) (w 0xebc11984fc9b17 0x158c3b4831689fb 0x32726d5c38101ce 0x30fa2a3c0e70a8e)))) (q (q (q (w 0x1ac458d4c3f8572 0x9ec0bd4dcd8d4a 0x1a947ab417b802e 0x1664212852484f7) (w 0x3c5c6bc83f89c3b 0x12e42128e1d1b0e 0x36ca7abc5990daa 0x34bc7754db38b32)) (q (w 0x640078d6907ea 0x1b546775015802a 0x405e35b852499df 0x28da809c6a52025) (w 0x240a35019828e 0x5140a183f4a037 0x24661c08918a03b 0x407e0ac801f02a9))) (q (q (w 0x182e11a841f0c15 0x40861bd836d1d15 0x1ccc08d901f0e39 0x1cce3c18787139e) (w 0x2c23c3cd070ea5 0x2112173c4d305ce 0x315c5e24d0780f6 0x50c0654bc58452)) (q (w 0x1492811c4ef0612 0x1492812c6b50d76 0x1e02813c3f707f2 0x229c00d47818746) (w 0x152c2ac855f0fb2 0x33462578cd0914f 0x23aa814c6fd195d 0x22ac6398c1511ae))))) (q (q (q (q (w 0x1b3c53286a90d5a 0x3bfc4b4502b8cda 0x24cc1bb8d8b11d6 0x40ac4b580c91876) (w 0x24ca77fcb49120a 0x2d244828daf08b2 0x25d4815cc3d12d6 0x38ac4754eff9dfe)) (q (w 0x2d2422c8904a05b 0x2b7c4fa8be8a05f 0x40bc54090318b0e 0x3bfc4b78b49120a) (w 0x40be03f902b12ea 0xea437a89f3162d 0x3bfc5a489051896 0x7c444a884f2056))) (q (q (w 0x40bc4b58aad03ce 0x2ab6475807f02d2 0x40b258bc0c91265 0x275c56f889503ca) (w 0x25ac6258eed1062 0x2d244828933162e 0x5044b4902b1dfe 0x2ab409c813d0fb2)) (q (w 0xddc5c28d8a962f 0x2ab40a08969162e 0x2d24482902b12ea 0xe241f24aad8d9e) (w 0x2ec0a44b1783da 0x362e1968ee68293 0x3c0277fc6332021 0x2e62239c44d08e6)))) (q (q (q (w 0x1cc3064b9985ea 0x82410686188c1b 0x3c0646286d10856 0x1afc2f88e610f65) (w 0x40ae2b5845e9cc3 0x1f1a816c7950ea5 0x40be009800d002e 0x1bb2815c5732055)) (q (w 0x82c754503392be 0x81c581420b840e 0x82c4565035841a 0x3a262b98e888417) (w 0x2b7a81bc49114dd 0xec44f150399446 0xd9c1bb8d60a077 0x8341038bbc9ac3))) (q (q (w 0x81c13785ed0c96 0x1d7c168426f841a 0x1d7e1d586f485a3 0x14ba137c6bf04dd) (w 0x366c303452f828e 0x153c3744bbd8c12 0x3400b89669b37 0xe3c66f503d8026)) (q (w 0x9bc31987cca07f 0x4c00680170cda 0x2c2c4685041a07a 0x1f6416186c116fa) (w 0x3400b806115e2 0x160481e88d50026 0x7743ea88c091ab 0x1f8440b8cb10966)))))) (q (q (q (q (q (w 0x2bc446a807d0586 0x5c820902f04c2 0x8241038013001a 0x18623eacfc9207a) (w 0x234436588ab182a 0x1f5413787cd0c3e 0x3400b866d207a 0x9d410682090026)) (q (w 0x23065d48e168fab 0x1f563ea80c91191 0x37ea46ac5710a11 0x9d410682090cda) (w 0x1a5433d420d8d96 0x9d6319861f0ca2 0x9d4161825d1151 0x82410386c31ac2))) (q (q (w 0x83440787d50fba 0x1a56009800d002e 0x1b3c7ad89f31721 0x117461b87fb103e) (w 0x83440788bb0ca2 0x5c3ea87dd06ee 0x1a5440a8013001a 0x836009800d002e)) (q (w 0x19b4106826f1199 0xb3c0ed83ce841b 0x1a563688a3284df 0x117a3eac5711a39) (w 0x22ba45dc56f0ad2 0x8344b348cd8ad2 0x8360098017001a 0x259c578c6cd0a49)))) (q (q (q (w 0x2e4610683f907ee 0x1f1a5d4c6cd12cd 0x205407f816b00f2 0x290c41c877b0056) (w 0x14ac08b81410ff6 0x3b247d588171752 0x15e40e281bf0392 0x11541fb845b1722)) (q (w 0x6e410683f9089e 0x358603e84429723 0x259a0ccc2f50331 0x40be2838f5b8d82) (w 0x205281ec59b204d 0x1afc36187cd1c9a 0x2dd441889d70dba 0x15e43e38f8f101e))) (q (q (w 0x8341fc83f715e2 0x2e843c14e4d8d9a 0xfdc2bc852ea083 0x1b340a6820d07f2) (w 0x358440b452f9c9a 0x1f1c2978d7d059e 0xfdc1fa8e4d0ff6 0x14be4b38b91041a)) (q (w 0xdf440a80ff1f55 0x1e40f8816b06ee 0xf3416788170f8e 0x116c5d087830792) (w 0x1fec106844f08aa 0xfdc29581410b36 0x14bc7648b9107f2 0x83422d8455089e))))) (q (q (q (q (w 0x21c2297cba90af2 0x113c29790270d9a 0xea4106845b08aa 0x34c070871a8a5f) (w 0x184c15e866881c3 0x161c3794b918c32 0x1e545de4ba98ca2 0x115422d903c9ac3)) (q (w 0x35f62cf86cd041a 0x339c6be80c91e1d 0x113c22d84550a5e 0x2a541f44d7d841a) (w 0x1b242834e4d87ca 0x35f66be89669d93 0x141a787c6bf1635 0x40ba7d5c6c10ae2))) (q (q (w 0x40be10683f907ea 0x10f4221807d09ad 0xfdc1fa866d207b 0x1f1c106844f08aa) (w 0x15c47c18110a087 0xfdc1fa850d2086 0x40bc3e3830d07f2 0x2eca7adc20d1eb6)) (q (w 0x38c1bb826f03b6 0x32440888170fba 0x40f402d807f00fa 0x3d6c3ec88710886) (w 0xfdc1fa866d0f8e 0x834227845508b6 0x1f3473787d89767 0x16e44078cc31d92)))) (q (q (q (w 0x1b7c585843d207a 0xfdc1fa87ad0cda 0x116c6be8b1907f2 0x1b0c106844f08aa) (w 0x1f1c4b38bb3102a 0x9dc1b08df48f5b 0x1f362cc818084ef 0x29220c0c5970301)) (q (w 0x3be458d4b198392 0x14326bec43d1767 0x40c3f04df5820a 0x41c6f34e6f81e6) (w 0x19c03987e09bcf 0xbf479280069df3 0x364a7adc32d000a 0x1eb26c9c5cb17a6))) (q (q (w 0x646b4cd69001e 0x27227c1c4c31d96 0x3f0a460c4db1182 0x109c3244fc381c6) (w 0xc6c3508b94a05f 0xe042a34b9595ba 0x1594537454789b6 0x40f61b883830aae)) (q (w 0x1982821c55d0b61 0xf44f346618862 0x279e2068e4e807b 0x4a4593876702b1) (w 0xb6e16d83888ecf 0x2d5a4f3c9e713f9 0x1c2c36f4b5786ee 0x30da823c3c1208b))))))) (q (q (q (q (q (q (w 0x18cc70687e9104e 0x41262738dbc8fd3 0x412e79f830704fd 0x1b4430984a50a49) (w 0x15602a824c894b 0x41362ba856d001d 0x300e36884311805 0x25626bfc6c91afd)) (q (w 0x30c0ce49598e4a 0xe0418e504f8176 0x14fc0c1505181b6 0x35fe2758d7e8307) (w 0xb4a829c4910845 0x1c6c3ae81271f36 0xf2415387570e9e 0x15c47484127879e))) (q (q (w 0x1d7601c81fe8e9f 0xf3a7bac1011ee9 0x38da0eac37d03aa 0x10ac7754f9b8b2e) (w 0x98474182b29dd7 0x37d62078df49d07 0x142a82ac56d0a15 0x40446a50578202)) (q (w 0x41662b885c091ab 0x30bc22384c31639 0x3ec2854c2f8822 0xc7282dc6c909d6) (w 0x2d6282ec2850506 0x417e17a81d101b6 0x360c52184970de9 0x9406a804713e6)))) (q (q (q (w 0x2d640c785650f06 0x2be45e583c916ae 0xdf41d1905f05ea 0x142c018896281ab) (w 0x15c446a8de102d6 0x16ec36f403183ce 0x191e3238ac691ab 0x258e22684570aed)) (q (w 0x135a6c1c5811645 0x109400750618936 0x12748174d2f9a5e 0x418e3098b91089a) (w 0x14ec24d84751ec5 0x419661d890c8937 0x152c2af8a530a15 0x2fbc47f506789e6))) (q (q (w 0x3a062098e8097df 0x3cca834c3a310b5 0x1baa39ec2750e7a 0xf9c1b383991fd6) (w 0x18cc39e82c307d2 0x28f42068f0e8e7b 0x3fae35986b10d7e 0x241c48780bd120a)) (q (w 0x1bf447086dd0d9a 0x147a835c6bf0dbe 0x17e43d183330b26 0x278c4198b111062) (w 0x244c38088ff0746 0xa8c6db43338dfa 0x5e410f867d04fe 0x15242f68115059e))))) (q (q (q (q (w 0x1f0c79788450a62 0x12e42688f63163a 0x12a42da85bd0b72 0x106c20e84451526) (w 0xd0434f82fb0c1e 0x20143288901115a 0x238403f8135106a 0x20e43bd88330fe2)) (q (w 0x5e648983a313c6 0x136c0bc85fd0665 0x41ac0fe8feb120a 0x1ac435986cd120e) (w 0x1afc47086dd0d5e 0x1b7c38088ff0dfa 0x5e453288fc82f3 0x15cc04941798d7e))) (q (q (w 0x5e4832409388a2 0x6fc715888a82f3 0x23f41d083cb0372 0xcce5f089070282) (w 0x99442280391d39 0xf2e03982c3059e 0x207c3c589f30665 0xf2c31986eb1056)) (q (w 0x257c0f38e2a8667 0x5e448588e10666 0xcce7e880c911fe 0x241c33ec2cf190d) (w 0x79c294884512be 0x201c0dc85b703e2 0x1b2c06488ff0dbe 0x244c1998b0b0d56)))) (q (q (q (w 0xb040504333987a 0x9841078c268143 0x8c447080730796 0x18cc30f83c318f2) (w 0x1b7c37e89131296 0x32447f81791216 0x2bea160c333121a 0x27d457a43338752)) (q (w 0x278a34fc9b50797 0xdf4199482d905a 0x394a74ec56315f7 0x32447f83a912be) (w 0x15e434f4e539116 0x5e44858c3d1226 0x3aec4f88906a0cb 0x3340788a53102a))) (q (q (w 0x23f461a8e3902d2 0x2bd44128a3b20ca 0x6140f38c3d1226 0x5e448582c11ca6) (w 0x205403388e093e3 0x79c71c816901e2 0x394e16088fd186a 0x3074642cc850ded)) (q (w 0x3d440f881513e6 0x16dc4af8165186e 0x158c4828a2117de 0x1b3c61a8e531116) (w 0x27c42bc82c111fa 0x36ea729c1791216 0x2432832ca4312be 0x2fbc380873d0d96)))))) (q (q (q (q (q (w 0x241483288ff1556 0x242c2cf888b0ac6 0x394c4f8857902f2 0xc608080308e7b) (w 0x2aae39e88ad0d82 0x23a5f7c6570edd 0xb3c25488451a0e 0x195c33d86790586)) (q (w 0x212c7d0836d0ede 0x20d44eb8805186e 0x165c7b189b51062 0x240405e89070b32) (w 0x79c3198579121e 0x1fc30d8188811f 0x23fc047861f121a 0x2aac48288e10192))) (q (q (w 0x5e44858e530e7a 0x2052047cfd113e2 0x231a0c4c13f0276 0x106c486873d8786) (w 0x22b40c48527171e 0x21144af8e3c93e3 0x5a40dc81f103ce 0x38f603f88e09557)) (q (w 0xe8c7998da111c1 0x38f45558c3511fa 0x187c1e18c790462 0x27c4483890d1296) (w 0x1bf4489870111fe 0x5e448582c1011e 0x136c7ef4aab8dbe 0x12e435489051722)))) (q (q (q (w 0x17043658b0b161a 0x1a7c58881e70a96 0x30942c9883320ca 0x241c08b8c3511fa) (w 0x244c38088ff13e2 0xb0404786df0dfa 0x30d655581791216 0x1dac6d0c0f11c71)) (q (w 0x2414831842f102a 0x30d45858b0d0d52 0x1c0447f89f1120e 0x23c36f86fd1226) (w 0x1b2c0bc890b0582 0x4046b9408f9556 0xb062c3869e82f3 0x1f0c42281ef0e15))) (q (q (w 0x37fc47084b30dbe 0x23c48486330b02 0x243430f866d120e 0xe8c64c476b961a) (w 0x27c679b890a902b 0x2aae3ca8d5517d1 0x44261acd610ea5 0x38747b14d558012)) (q (w 0x1b3436084e7147a 0x1eb41b3904e9ac3 0x1ac3c18e8d08fa 0x2e84832843d1af2) (w 0x15e42da85b71526 0x28dc29288fd1ec6 0x1adc36b8d8b1c3a 0x19b42e990630d52))))) (q (q (q (q (w 0x17dc366808f10d2 0x23fc7128d610856 0x2e4223ec9f10192 0x1b345a785cf1eae) (w 0x1aa458546d78856 0x11f436b906313e3 0x22b4712842b1ac2 0x2b3223ec6cd0cda)) (q (w 0x3ac48546d78752 0x1f3c4eb89f315ea 0x10d445940eb8fa2 0x2b3675b8e5a9167) (w 0x152c2ac8f211209 0x50447e85870d3e 0x36d442241898312 0x1ed448281ef0ab2))) (q (q (w 0x2434470861f1612 0x242c3198189159a 0x36bc4898f370d9a 0x12cc07585ac8313) (w 0x7bc44588450abe 0x31da5a7c1b903ca 0x2414445855909b6 0x3343d680f501e2)) (q (w 0x201c0b28d0700d2 0x12cc2d44c7782d2 0x362e0e08a529ac3 0xb8a6dac5811819) (w 0x10fc05780ab080e 0x1eb4254805700a6 0x362c08081050b5a 0x5ac0668db5120a)))) (q (q (q (w 0x35844228d071e5e 0x2d3c63b811701d6 0x244c0c489070b02 0x1dac48540eb9b5e) (w 0x157c4828a531d22 0x624075854b0ab2 0x343a075cdaf1226 0xb8e31981898c3e)) (q (w 0x1dae2ac84db1b01 0x106c21588c71219 0x136c2ac8b44969f 0x20ac789881e968b) (w 0x341e57a83f098ef 0x22ac6b0c6a90db9 0x17f44a84d8b8d96 0x4a43bd8b1110fe))) (q (q (w 0x3bb443488391066 0x23f448380eb0b02 0x2994486894b0d9a 0x245435f8c3b0dba) (w 0x9b47df49518cda 0x109c60a8cff1c7b 0x362c35490630e2e 0x24343658b0b161a)) (q (w 0x24544a8890b0c3e 0x418a4a8c66d11c2 0x241c40f8ab9169e 0x24142ac80bd15ea) (w 0x1b2c58586a90d82 0x394e485866d121e 0x27cc555caab1779 0x12bc2558eb79572)))))))) (q (q (q (q (q (q (q (w 0x2f457a8a09103e 0x18cc48789010ab2 0x1f44424f138b96 0x2c444228d0f10fe) (w 0x20cc25988690fca 0x3bb46ff80eb1062 0x299448388fd0b02 0x241436086331962)) (q (w 0x2434336894b1e26 0x23844a8890b1ca6 0x11fc28340eb922a 0x241420685eb1b9a) (w 0x1acc3668907017a 0x3ac35f86dd0d62 0x2454487866d12a2 0x36bc48940eb91c2))) (q (q (w 0x360a075c91501d6 0x4a4316488586ce 0x324484462d8b02 0x3112075c91501d6) (w 0x32a16dcc2905b6 0x150435e40cb8616 0xc2e05d80bf0a52 0x2822a0c6d10cc1)) (q (w 0x1b546e240a1894e 0x198625c8f62894f 0x30ca4a8c5871519 0x11d43304a8d8372) (w 0x257c5b98be28cc3 0x19842b4856b120a 0x3ac47f808f0a96 0x389c4154661922a)))) (q (q (q (w 0x2dcc08b81d10dda 0x38dc482888b12be 0x21a42a585690ad6 0x3d8a5b9c6cd011e) (w 0x241c3668b730db6 0x245423a849b0cc2 0x24242dc80eb11fe 0xea459885ac8937)) (q (w 0x1b3463845b98b0e 0x1b3c0cb88fc8cc3 0x1b6e4d88a6e832f 0x3c3a4d8c4db1eed) (w 0x2dce4fe840d0d6e 0xcec60b86a11ad9 0x23fa5f1c3a31aee 0x126c0e680eb0b72))) (q (q (w 0x12a42a580eb11fe 0x2b9e2598ae68937 0x3bea622cd091b39 0x106c3034c718b0e) (w 0x1a7626c869d0a4a 0x10ac2e782bd0c31 0x199e33386690da2 0x23f2684c04b1e11)) (q (w 0x1d46ec4d0f8742 0xd5e17d835680eb 0x1a7a529ca530f85 0x2dc76e4d9d8b26) (w 0x10d472f40b78a6e 0xc240a1834a8a6f 0x10a45b44dc58daa 0x3e42874dd980d6))))) (q (q (q (q (w 0x143e362840d09d6 0x4122650c1051941 0x298433c4e27881e 0x2ade0808ab694c3) (w 0x283a729ccb11229 0xfda72fc3c30c3e 0x19842a288630176 0x218e2c389fa8a8b)) (q (w 0x15224fdc0111aa9 0x3d8a6aac5071e96 0xf8276ec5970b32 0x105c68a4efb8712) (w 0x1b042834d158d8a 0x38842a2879e9e1f 0xd7c15a4f1389ce 0xafe15f866886bf))) (q (q (w 0x79c00580fd0125 0x2dd45f688c68127 0x10843c687a896eb 0x12c24482cf096a) (w 0x182472f8dff16fa 0x172c328861f0786 0x11c43be478d8c66 0x1bac376858f14a2)) (q (w 0x20ac72886f30dea 0x1ea63b2872513e6 0xad61ac82910569 0x225a5f6c4ef028d) (w 0x29ba728c87501b6 0x7643e94e5f86e2 0xafe15f86148fa7 0x31ea7a5c3591521)))) (q (q (q (w 0x1b1c0608f4b018e 0x2a4405d8c7a818f 0x31c35e835d06c2 0x1b1c18085cf0da6) (w 0x17b414e8b88818f 0x173c123827f044e 0x91e06380170d8e 0x1b4c12383011831)) (q (w 0x17b414e832886bb 0x9fa113c6c7044e 0x18541ae822718e6 0x1b4c00b80c7048e) (w 0xfda063c3010b9e 0x184c104824b19d2 0x31c2e786d30c2a 0x1b4c1258fcc8413))) (q (q (w 0x1f1a113c3010b9e 0x33a406382271f1e 0x32bc46f40c78b9e 0x83446d85ed0d06) (w 0x173c10480c7040e 0x1b1c6f440c78d8e 0x89e3d687de8413 0x91e36984351e61)) (q (w 0x2a92106c20d11b5 0x514631435d8b26 0x3dc084822686c3 0x1a0e0e48852886b) (w 0x1af656b80e719c9 0x1434283856d13f5 0x154c29c47df89d2 0xc1c54a48db89ba)))))) (q (q (q (q (q (w 0xfdc1fa8442954b 0x318e26284469833 0xd447b84c7b880e 0x37a606d8eda99cb) (w 0x8a419283050f59 0x1baa76dc3210d8e 0xa1e1bd83c7050e 0x3cc62b4856f10e1)) (q (w 0x136c09489bb067d 0x3d2e7ff820c9377 0x29da53dc6c914f5 0x43c5e24a778e06) (w 0x2a60a080a8978b 0x602309c6cb0c25 0x38fc22e418189da 0x129621884a488bb))) (q (q (w 0x1af213bc30704ed 0x188c67246bd8702 0x197e312865e99cb 0x11ca71fc45f2029) (w 0x1134817447388f6 0x30be03b8c2e9ee3 0x418a6e9c1bd1ba5 0x7342dc4f8f8d96)) (q (w 0x3e861da8fb48b73 0x5da3a4c6230e91 0x17ec37941778612 0xb2e1bd82ca8bf7) (w 0x38fa7dfc55f13f1 0x3bac2a08e250812 0x9b46374fcd8cda 0xfe467787fa98df)))) (q (q (q (w 0x1bfc5a34cef87ee 0x14ce29986ec968f 0x2f847efca451d19 0x53c58885189fff) (w 0x19445f48a1d1066 0x275477350158b02 0x3dd444e502f8d82 0x24ec5e8890d15be)) (q (w 0x24325e8c87b0b3e 0x1f0c08b81070056 0x372481750498f6a 0x379c50883670a96) (w 0x1b0436e86b50d66 0x24341bb8e489b93 0x299449285811b92 0x1b0436e86cd12fa))) (q (q (w 0x26840c389929b93 0x79c61e88af113a 0x6e46e489890b76 0x25f43598a65124a) (w 0x372636086dd0d9a 0x22744868783196d 0x41240808107139e 0x29944928dc90f86)) (q (w 0x27d45e84cb78d82 0x24ec0648989205e 0x2f4643d86df196e 0x204a505c3811415) (w 0xcea65bc13b027e 0x28ca1a9c35306a2 0xc82519c6d10b9e 0x32ec34b4dc98206))))) (q (q (q (q (w 0x285c3c1863113e6 0x3c0c6bb4cbb8792 0x3a52724c1d10746 0x414c28c4e9581f2) (w 0x248a817c1291c2e 0x17c2824c9170e7a 0x1b1411284171daa 0x2f361748bcc882f)) (q (w 0xafa1aec3a906b9 0x1b7c1218fb50dfa 0x3b567f78436857f 0x413e3f988351aed) (w 0x83c829c2c304b9 0x11b6315846d0cf6 0x2cba315c1f11f2d 0x14da831c1db059e))) (q (q (w 0x3902124c2490d6e 0x3a2469750658ae2 0x233627488cc9d13 0x3bda835c6050de5) (w 0x1f6c68d4ef780ee 0x99268dc72f0e6e 0xe5c5b5506d844a 0x10247d685ea872f)) (q (w 0x1a26344819e96d7 0x377a73fc13f1cfd 0xc941938367041e 0x33348214ddf8c66) (w 0x24a42bf857b0896 0x3eb6080816a9253 0x120e14f84830c99 0x2ba20eac2cf03a9)))) (q (q (q (w 0x1d5465f504383de 0x32fe0ef8cf68eab 0x30cc7978057044d 0x1e4c2014cf782d2) (w 0x100e231875714de 0x118e3198d9b1999 0x1e4e2ac8e531209 0x63a729c5810c5d)) (q (w 0xbfa837c36d05f6 0x26ec07742ff8252 0x5640aa8043008a 0x600080030252) (w 0xcfc19d804b178d 0x439789cf139a 0xb1c1be826b0e5a 0xbfc4b983cd0792))) (q (q (w 0x8e2000c12920de 0xb1c3a9874b13c6 0x1e2419f8973079a 0x1cbc39a89cf13e6) (w 0x3ac47f906f121e 0xb3c16389808007 0x2b547ac8d06808b 0xbf47ad84910e2a)) (q (w 0x273c7668a2b13ae 0x1141e687830f0a 0x5540ac906f1202 0x243c0008003203e) (w 0xdec1be88fd0252 0xcea077c0eb11fe 0x8e64e789cd178e 0x8e43c180450799))))))) (q (q (q (q (q (w 0x407c0ac906f01de 0x4a448780010006 0x3ac47f837b11fa 0x1244299844a8007) (w 0x3b3411c89d70c72 0x1e0c3c28733142e 0x243c00080030792 0x4a407588ff1202)) (q (w 0x3ac47f81c511fa 0xe20a85088003 0x1163608a650001 0x235c30a84a1057d) (w 0x90c53286a90d5a 0x2e1448540ef8d9e 0x2f4077890d0c3e 0x114367890511c2))) (q (q (w 0x23c434890f0002 0x1165328d0e8003 0xafe35f80eb11fe 0x2f448286c10089) (w 0x243415f890b0c3e 0x407588ff121e 0x23fc0778d0e808b 0x2384022800101d6)) (q (w 0x12845af40019fa2 0x3be35f8bf0808b 0x2f2a070c0e10ead 0x11843c642bf8ac6) (w 0x30145788f630af2 0x1aac485873d0836 0x22b47ab8a65170a 0x1b342cf80eb11fe)))) (q (q (q (w 0x30f4489847d121a 0x170217fc001120e 0x3a3c4af81eb063e 0x1044204852f1dba) (w 0x2d3c21684251216 0x134403e8445088e 0x1e2c3f89063108a 0x23f46bb88391066)) (q (w 0x11f44a588e105fe 0x44838c3d1226 0x3ac47f808f10d2 0x23e03b84468003) (w 0x2f8a17fc0771ae1 0x8cc307441593e6 0x14be2c38cd888fb 0x1e4c4844533839a))) (q (q (w 0xea4299472d8002 0x23fc00089090a67 0x3562396c72d01d6 0xbc581473380b6) (w 0x23f23c9c6b71c9e 0x1b0453288459ca6 0x4484872d120e 0x3af2480c0eb11fe)) (q (w 0x3a8448585df0b02 0x242407588ff03be 0x240448280bd0002 0x243c470872d120e) (w 0x242c1f988fc9217 0x23fc48089050ab2 0x241c000890901d6 0x211447f43f38e5a))))) (q (q (q (w 0x241c000890901d6 0x28b46ad48458e5a 0x156426d858109f2 0x211453286c1120a) (w 0x242407588ff03be 0xfcc39689070002 0x3ac29988fe87e7 0x448489050ab2)) (q (w 0x1f0c7f18166908b 0xa3c01c822e91fb 0x237438b826304c2 0x12847ce8b7e851f) (w 0x11147b183650dd2 0x15b40cd819513ae 0x142c41883b90936 0x1ad40cb8a5320ce))) (q (q (w 0x411475786af0d66 0x13cc360810115c2 0x238403f88451612 0x23fc0008909115a) (w 0x21a4396890701d6 0x357a0cac88b07e6 0x65c41b87d70b02 0x448480eb11fe)) (w 0x60ca872d120e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136905775022132),(1,990909029768396933),(2,1491011),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,7221231096757792477544315527307269),(21,1396151622304178198),(24,9003024534995280830617),(27,11437373174605322559513),(30,120960574595205),(31,1080989815992909957),(34,77380144812914873328042183),(42,74357461319984127709347991),(48,761166618121920597),(50,132504439890055),(56,7674638256169058181253),(58,950348592085876873),(69,6678482549341814923397),(71,114362364010629),(73,1013422626637553797),(74,69218567184781239748165789),(78,571691990604895075436296667885347641917457),(80,16040190086),(84,1121514518004293785),(91,2150170652589545835751205056823317),(94,6235476935654773530676),(98,8265100717857529208985),(99,127008962437301),(100,16711950529),(101,7748474768760792842387),(103,3568500366793346693032449944603238202729480198),(106,3911002507842330820637),(108,11363649242107861958661),(112,2150145887743171632728846970822662),(118,25388475337673277540712452),(119,1121528813736173783),(137,7822243731756700311687),(141,1396149973036507155),(142,3468379728164182761491),(146,3456759802610970293228846808983953707041439748),(147,239478005787934450217542915456459301486157282133819396),(150,77682671492276655691669654),(151,135805055565988),(153,508960090045980692),(155,589386673847065438610858665177499052711982),(164,963853893275656326),(177,12987016787981905371153),(183,262466865186185465618499870747),(187,8080498149338322731155),(188,68916077335836316077719684),(189,10940022939),(190,77379554359460933263442077),(192,1108009218089869447),(193,121508518387858),(195,4169419072053170143261),(196,13134590746619634556996),(199,19647332235249081641074710),(204,2398355982999265476630),(207,130857387704535),(208,8117436686676624883865),(209,7564052382712339865754),(211,1108003719927685270),(213,1261060126694121492),(215,703178657696796512912180224020),(216,7181353014),(217,28412044404934395033763862),(234,1441214007527841809),(254,135805055344773),(255,761196308224704645),(256,127008022667411),(257,6491004971315137158778943844130876),(258,197369921331294),(260,1085493419445756077),(261,117108928356404),(262,1966243),(267,1315079681447600132),(268,1035927981732978822),(275,131951194325124),(277,810742502202318980),(278,1026915284316102788),(279,1026919682631049348),(283,1324087980348203014),(284,15237402456538739040278),(291,1040455773166428295),(292,9187519003930767048839),(294,74357461319984127709347974),(295,1035923583082487942),(296,1035927981531652230),(297,210019539624039),(299,508963389251911705),(303,761183107104956453),(309,1806001728584532012),(311,11806425149670160539665),(313,215421214167891416914290016281),(314,508963389520183344),(315,9261373536966916104360),(316,4058720593213074628633),(317,134702926586022),(318,508963389520199740),(319,102266259734690),(323,1711543784623816749),(327,5050891988524009729511836433317985),(345,8486322021958314688646),(346,105016045478050),(349,87971199090833),(351,3136239259495442939933),(352,508962289740382263),(357,1441187617906565137),(360,15089724909611687182352),(363,4169419077553345962016),(365,77378373722796522057474193),(369,1603343596663906372),(371,8892109854234201129096),(382,1396163717401862163),(383,114362967990405),(389,609140252142318315476731732115),(392,67706929840003439371952148),(393,15238050989730165088281),(399,1013431426018943123),(400,103366241058964),(405,1107989974220185750),(408,8438495061204280295303905735229444),(409,50581897445408),(410,1022571721747150195295640870967),(411,548888),(412,1396149973036736550),(417,1540314091997552725),(418,104465886920854),(422,436896997979660308),(425,1396149423549374486),(426,262462330902642123870004674578),(427,15237289861050295312410),(430,495443792129032224),(431,860284847150874779),(432,1040449723704950919),(433,792726454291079303),(437,1013431976714281105),(441,96725429056282854917668884),(444,1387141674538803220),(450,262462633392378466706752110620),(452,869298643609600157),(456,227806659927586938473215590408),(457,851279847053607069),(458,18777495598732707710884520403124232238),(459,9445602259435164852380),(474,869299743725289634),(478,1035950524204638342),(479,12819284141),(481,1616854395546017857),(482,436896998315573313),(485,210564060848220),(492,85771571437601),(501,1031424932129874068),(503,262474421489161483201370275844),(504,56494340003890612084253989675800248324),(506,887298196832829572),(507,896305396087570564),(508,950348591616016516),(509,124804368744580),(513,517247144447905548678654331671448916426756),(514,3689691126247949647876),(522,4650267571873462463061404132073094754601369622),(523,8449599694786327117957),(524,1026937276964839556),(528,1468220762757849094),(529,32040297760945562395926534),(537,999917328669024391),(538,1080963426908545158),(539,1035945575865442438),(549,15053020595190753755202),(551,923326993851793540),(553,1585320401323090000),(554,932334193106534532),(556,6510092341),(557,986377388634980484),(558,508963387104223285),(559,119860593524899),(561,1010273924179175291839989817410),(566,275402812795408952371245435068502546291281560563302446),(567,703177750449056501326776868884),(569,8892366584155462828206),(574,108202919603130169624551471),(577,15906668685),(594,1040455773166649551),(595,999917328870596761),(603,277330608654923736974124138512),(606,127007485730952),(608,8302016732800721682577),(614,72845344589573134576918664),(623,188022595969049),(625,1540282755445891091),(626,14757800630218742456338),(632,3579091736499086082068),(638,4058752127208975163439),(644,120960574849172),(647,1031445275242373267),(648,1396149973036736534),(659,122060220711062),(662,123709488226454),(663,53332488470560),(665,6510313537),(667,1040449725516660871),(668,15385007946422381330458),(670,16846135482),(672,1085494519158989007),(673,1720437186975506519),(674,75263823593770421912248452),(675,391859900382593053),(678,1062184593820167800035664404501),(718,14967029965),(724,12986944728738600452113),(732,53332488618049),(742,218259904036963),(744,15436906723),(748,279808000370424893023302664236),(749,15385327713541937750117),(753,279807698323500494243930701892),(755,124830114095222513684111382),(759,129757741613220),(761,210010882039847),(762,391848905400557588),(765,115465033819078095549423698),(773,3837386685925652897799),(774,8264902537481343279200),(777,1121527164602958022),(779,130857387475110),(781,1040456870329131143),(782,123708212650120),(784,3800466176181140906009),(788,959372834039341206),(789,1013402835159777425),(790,436896996771946521),(791,423386198091161625),(794,4169428083102863474758),(800,2271899778577775274351287710793772),(802,1085493417432424612),(803,1153054009516753069),(804,1026937277233332422),(805,131957301805228),(806,130307430383788),(809,108203030288100962368938063),(810,108203030288100962167349295),(815,33854018585804027250196524),(816,1121518367436087494),(819,1080995317578129614),(820,131957436039342),(821,131407076245678),(830,4169356009564094595089),(833,1008885487811174433),(836,8892371099301170520241),(842,127008761372838),(846,886439425257561279649062641747),(847,508962289539055671),(849,235302065684530),(862,5704687645),(875,508963387104165920),(877,3813571725788089097428966604677465285943738412),(879,2097401),(880,2271904730338006202848682145497134),(881,74357940935341591244529842),(882,16846110906),(903,1540282755446136851),(904,170427993604121),(905,1769950938648330244),(906,1787965337157812228),(907,1121523314164293729),(908,1751958533056086060),(909,1823994134176776196),(910,1842008532686258180),(911,959366236768223379),(912,1878051627853185044),(913,414377898989232148),(914,3547445),(915,9187469458837173674137),(916,8264848494286016135264),(917,436896996973273141),(921,15532775520806256164884),(922,3514649),(923,3547417),(925,3318043),(926,508963389520265281),(927,3547421),(928,72846082535909922618753184),(929,3514655),(930,3547423),(932,208920095653995),(933,3252519),(934,13208620918393929523301),(935,1031448024021442708),(936,11252991316006586122306),(937,1783483730447679532),(938,262470492258846274375257702404),(939,1819512527466643500),(940,1842030525603495980),(942,761199057473577093),(943,210014103363639),(944,14499618272979467206722),(945,14794766178158820032578),(947,215419702752330945951726510088),(948,169881795002428),(949,3579091736499086163988),(951,262471398990104467996261335084),(952,3763572688035064102965),(954,3137847),(955,74356280534697629862477956),(957,3547447),(958,14942340130748496445506),(959,58829375520818),(960,4169419059958877970480),(963,119697676144776449953742892),(965,3547457),(966,279805582445025718964826243137),(967,3984933619668022165536),(968,32040223973969267557703684),(969,69218862436280206116585609),(970,3252551),(971,125359158239381),(972,3318087),(973,6937351691901245574964989965533191),(974,436896998315532343),(975,1121517267924459668),(976,14610298737421724516418),(977,229254751731762),(978,231453774987314),(979,237501088940082),(980,765080193649506005272215650348),(982,80273342496881),(984,18740379517029239962648584),(985,1121526064957112516),(986,92919471218838),(987,3514709),(989,1108007568553975958),(991,208914793013293),(992,26296350433634148407255060),(993,92919471218836),(995,92368775725188),(996,2150173130585465956269840052797468),(998,9076811512392852299911),(1001,53332622712861),(1002,1013428127954018461),(1003,3514721),(1004,954843394345042004),(1006,864771401797632064),(1007,73752555629771149290963079),(1008,963850593599782998),(1010,3416421),(1011,3449189),(1012,508963389520183332),(1013,1040449725516931225),(1014,3121511),(1016,3449191),(1017,3481959),(1018,1616809860089954324),(1019,9002826355171669549204),(1020,20871626814),(1021,819735405523927094),(1022,1589788262325731336),(1025,279807698323500495343442067494),(1026,3481969),(1027,87971199107205),(1028,15237433991081509568537),(1029,3023129),(1030,227055728476210),(1031,1035908187637710950),(1032,684627416702812184),(1033,1008886589873487968),(1034,34155954888307702126534694),(1035,657604719426961424),(1036,1121499673590669445),(1037,69521167673649411661299865),(1038,7084373967159050666048),(1040,14056927951404959334448),(1041,51177427936563469212387987540404125700),(1046,196270409703486),(1047,125908377272456),(1055,1540340480276619286),(1056,1085493419378909320),(1058,136903426211892),(1061,208914793111597),(1062,1035945575193837702),(1069,4169428067158266970160),(1073,193520556802073),(1074,11342733336),(1079,990910129817165977),(1080,136354073264332),(1087,12618009843414642122777),(1090,851233662061699104),(1091,1085493419378278533),(1097,6752237998240103989380),(1104,210013633912911),(1107,532373460936253588940776022109),(1109,1121527164602957921),(1111,125908847075538),(1113,1040449725718257799),(1115,131957301805245),(1116,1116993323170717828),(1117,1013431426489106595),(1118,1860039978256965687),(1119,968374537145360519),(1120,26297272838395678129823769),(1121,15053034108739421585474),(1123,1612350795918647366),(1125,968382783818088601),(1126,125909182669013),(1127,175926222905361),(1129,1031424932129742981),(1130,136904298963105),(1131,1040455772025577641),(1132,1062975418758766761),(1133,1878052727767605274),(1134,1026937276561793160),(1140,47834460512309),(1147,864791189852430400),(1150,3428106077404426905041380137689170),(1153,1724912745834758166),(1160,1013431976714305681),(1164,1387138925356883993),(1165,5838921781),(1172,1010265461698437987236072407072),(1176,53330676531229),(1183,15089828501747556081668),(1187,1098977825887781011),(1191,1396163717603188789),(1192,436899746758975520),(1193,93700606277005852296093749),(1195,959367338091946117),(1196,1950094376336506916),(1197,208914457518133),(1198,9002835366219214913669),(1199,98966516015165),(1201,123160135065756),(1203,136349240836228),(1216,262460819450183652363227676676),(1222,11806353092076257058841),(1226,436900844458475549),(1227,3579060210200169848857),(1231,1585320401456832537),(1235,77379554359464781218594973),(1237,208912914063389),(1239,1441187618913443869),(1240,3579082729299831693367),(1241,846776247090651269),(1242,25636356151),(1243,1540282755446382614),(1244,6383316631413488566420),(1246,92912021200933),(1247,28412966809682178847457300),(1248,28412966809682178847457288),(1249,436896997308571656),(1250,1540284404713701401),(1251,11363577188362718978073),(1252,11363577188362450542617),(1253,125908377272518),(1254,3383639),(1255,3383607),(1256,495449840583925815),(1257,382836208453287961),(1258,25636380727),(1259,3416445),(1260,3121505),(1261,486442092378947616),(1262,454916894987231264),(1263,7564052382712138514580),(1264,26297162157928485549711380),(1265,210014305050686),(1266,12544222866020157857817),(1267,8449568151446926557316),(1268,423372453524684838),(1269,23019110462),(1270,1540282755446104086),(1271,4169428079253096161333),(1272,16711999715),(1273,3383679),(1274,3137917),(1275,423385098378190877),(1276,50583373856828),(1277,810733705035423879),(1278,125908377288852),(1279,5839167543),(1280,135802303979668),(1281,1098995421160833157),(1282,9113718510237695410329),(1283,9076883578784056729766),(1284,4169459615997977395280),(1285,1387137825643929625),(1286,11363568183911840456729),(1287,13208364209916567396422),(1288,990909030104211609),(1289,9445818456955887550617),(1290,3615931166605422510100),(1291,486424498045157408),(1292,1153054010859307228),(1293,3579082729298489475127),(1294,495449291633688608),(1295,4169428084752600662048),(1296,140754200477909),(1297,3121461),(1298,15348127970173423058976),(1299,2548021),(1300,17181360182),(1301,3416405),(1303,29319919527919614859722784),(1304,8338612924540942467096),(1305,127008962699430),(1306,34154552760099022364385300),(1307,127008023134358),(1308,28723347516),(1309,3449173),(1310,1099002018432434381),(1311,32040297616812779986280454),(1312,1031448024155627655),(1313,210013029670967),(1314,3137857),(1315,3468280653921726627872),(1316,47833118277664),(1317,495431697299800096),(1318,4169459613248996737062),(1319,1400655222267109405),(1320,1819512527936544812),(1322,869296994006646920),(1323,120960574922900),(1324,9445818439364976648352),(1325,11363577185613537116185),(1326,756688860037677108),(1327,14130714927699797540944),(1328,13245271212161739063376),(1329,6715303975492518330420),(1330,16712106167),(1331,1116976830227316788),(1332,19647332235236435579551764),(1333,468429893161066573),(1334,47834460594205),(1335,262470492037476332793191841836),(1336,140754200223925),(1337,436896998315532341),(1338,140754200207543),(1339,1085491218207809689),(1340,1098981675319402643),(1341,117110606307475),(1342,9445818439365111021737),(1343,968383332164452484),(1344,64078713818876617916153884),(1345,227807264501402406704774324244),(1346,117108257243269),(1347,136903627292807),(1348,7859128224801036189853),(1349,1107989974219931795),(1350,86321931526177),(1351,1720437186975481918),(1352,1098981675453816980),(1353,13758939272),(1354,105015844151461),(1355,3416373),(1356,18135842874288826065534996),(1357,193521630584849),(1358,68915523947024902800834660),(1359,117111746961555),(1360,1720550983878541359),(1361,74356059200793093166407842),(1362,860288146155643045),(1363,508963389520445520),(1364,102770058244436240212721693),(1365,34897343578491753037054479002074088904417111277634),(1366,1121512867729973332),(1367,7895931627206777421888),(1368,1085473624411111560),(1369,725165861937872960),(1370,1335449),(1371,8301994186211859808392),(1372,3383655),(1373,116010759012502),(1374,1531270607113969684),(1375,33853833920188962826453008),(1376,47522051017484428944849675546773340177),(1377,131407076188334),(1378,8892402623948336406704),(1379,1153054011597365424),(1380,382851052867166237),(1381,869294244422164616),(1382,136904701567126),(1383,85837312131222542831747084),(1384,3210026235790281318420),(1385,1085473624411127944),(1386,229254013558861),(1387,46732801359901),(1388,436878304268754969),(1389,3121509),(1390,20737392700),(1391,208913719271453),(1392,117111746961556),(1393,720660063086346385),(1394,34155954870289456265691158),(1395,106389641527148872808505361),(1396,87971199107217),(1397,59379936641084),(1398,3121463),(1399,3394493676527376810022),(1401,16644120592),(1402,208914793406556),(1403,1121523313693851712),(1404,2398346975799809458208),(1405,50581897216029),(1406,720662262310830213),(1407,2398355982999265525792),(1408,77682671420237203461447816),(1409,125909249728676),(1410,20871741500),(1411,436878304268812317),(1412,16712122581),(1413,16712106215),(1414,16711999701),(1415,11806425167262682431505),(1416,3449175),(1417,9187519004480523124904),(1418,436896998315180052),(1419,77379554359468629844836509),(1420,47833118277649),(1421,9003092097790079762628),(1422,1080994216388403336),(1423,1117016417478754461),(1424,27985150012),(1425,436900847075950624),(1426,436899746759016480),(1427,1387141674270367780),(1428,1035927976699158551),(1429,1121496924677243028),(1430,12987016787982039588881),(1431,1441187618577842208),(1432,23690199102),(1433,1031445275242373253),(1434,1724931989905834064),(1435,33248928320056223494045713),(1436,869298644079460514),(1437,29319919505397767626555414),(1438,3514711),(1439,73751559406503730701631636),(1440,1396151622304178214),(1441,15827743311141397766173),(1442,53332153114649),(1443,1121531563320287413),(1444,16711606453),(1445,1013427027099984005),(1446,8892344059559316570269),(1448,140754200477925),(1449,1080989267109191734),(1450,1153045214430625887),(1451,2398355981899552555040),(1452,19647332235247982129446932),(1453,53332622614557),(1454,12544200349122673680409),(1455,9445818464106672947404),(1456,1544788004811014176),(1457,26297162157928486757777430),(1458,6198808623638150266905),(1459,16711868597),(1460,1031441426616467592),(1461,9003042556543501910152),(1462,12987016787982039916561),(1463,136349240860804),(1464,1121523313090568342),(1465,9187559538526302863508),(1466,4169428086951623835713),(1467,73752924623181824370901077),(1468,414377899324776468),(1469,414377899324776473),(1470,4169450606599632306224),(1471,1085498366040080493),(1472,208913383923781),(1473,16712122549),(1474,16712122597),(1475,1531305793096949828),(1476,1098981675453816996),(1477,16711999669),(1478,132506520756388),(1479,8523395679379461947524),(1480,9076879075184429613254),(1481,25503309916),(1482,3394583748519789887508),(1483,486439342995816468),(1484,26296424243129542303227924),(1485,5497521582871182499893),(1486,1098977826827509908),(1487,11363577184513824161817),(1488,227055459901495),(1489,436895896790540313),(1490,864776896871931929),(1491,279805582186631672750512799761),(1492,210014305050721),(1493,170434436194354),(1494,1108003719121903763),(1495,1531332181376016466),(1496,7674638256168789745806),(1497,9003092097790079803588),(1498,19647258394216945212899348),(1499,1396151622304055321),(1500,3579082729299630407712),(1501,17614299400537759427590288122937810964),(1502,886463599641382996314285588558),(1503,115456548303288441397321772),(1504,1261083214357930006),(1505,1098995421160382485),(1506,125908377051269),(1508,19647258394216945212899336),(1509,414366903872970784),(1510,106114214822033),(1511,1121531010141839510),(1512,9187514493730982510616),(1513,13208337187768711503919),(1514,120960574455877),(1515,75566940623001156706558099),(1516,1715922041267961924),(1517,1031441424804364421),(1518,1441187618107924505),(1519,4169459613798282952752),(1520,25636298817),(1522,3579060210200840953881),(1523,1531271707766267929),(1524,210014305050718),(1525,73753330465096332945629348),(1526,7933050311282242281606),(1527,2292187139941325809354706210111532),(1528,1121530463808921815),(1529,1121530463808970977),(1530,12886466733),(1531,1121523316177813670),(1532,136351656370261),(1533,279806487811076215849200443398),(1534,1121530462735098049),(1535,1121520016703365301),(1536,23958749244),(1537,1040455223410835663),(1538,1108009218089869510),(1539,4990062091780815168226278605471766),(1540,118210789040275),(1541,1117010917370028164),(1542,3468402264857574031380),(1543,382851052330000409),(1544,15237452002731776991271),(1545,1107994922022486151),(1546,131957435981998),(1547,33551491928950896100589612),(1548,729663413110751364),(1549,9445746396066401747101),(1550,91819959591047),(1551,508963389520183334),(1552,508963389520085030),(1553,9002826357370088792197),(1554,25636298807),(1555,34156213174254881670037540),(1556,77378373722804218773110941),(1557,486435494503555101),(1558,32644649999299481734447124),(1559,1080989819751178373),(1560,1117016417277452494),(1561,87971467567237),(1562,487302628465918862921509093492559708536876),(1563,208914793406524),(1564,129757741613093),(1565,16711999717),(1566,16712081633),(1567,1153027619224346784),(1568,963869838073323654),(1569,1040435979809603759),(1570,886458763716739102561779728391),(1571,114362497957957),(1572,103366240837765),(1573,1080990368634101844),(1574,1035945576267300947),(1575,1108012517093875847),(1576,959382182505652377),(1577,124807187701924),(1578,15237433991081509568534),(1579,124806717800596),(1580,968391031027835033),(1581,1153054011731746992),(1582,1067447680156934276),(1583,386578382959305069783817540949021120692241),(1584,1013430327111630998),(1585,132504910069896),(1586,47834460299289),(1587,1080963973643952151),(1588,74357940782199410422628500),(1589,50583373881404),(1590,208912914022429),(1591,105565801275548),(1592,193520556703769),(1593,1108016912255041711),(1594,132506654990502),(1595,115154243070420634778779670),(1596,13208364209916567396390),(1597,132505447014536),(1598,127007552766087),(1599,117659959222405),(1600,881447464110555515214675484723),(1601,34155954825241364089143328),(1602,1720475674110771294),(1603,391848905736060960),(1604,1441187618913386528),(1605,1107986125593821247),(1606,47834259267606),(1607,1121530462734917815),(1608,436900844458450969),(1609,132506252263560),(1610,391859900852183065),(1611,1121500773102297223),(1612,4169428086951623770150),(1613,1153045214429700129),(1614,1531270608053510173),(1615,1121528812594167872),(1616,9002970490149880799365),(1617,819740898450972726),(1618,1035913683047817277),(1619,125355601207437),(1620,1121499673590669476),(1621,9076667379610442653865),(1622,140754200223957),(1623,140754199961781),(1624,16711868629),(1625,8449478080004806123673),(1626,1116992768985178165),(1627,8265109703064537825376),(1628,1720563079983022159),(1629,72845455269985343655870496),(1630,1098981675319574661),(1631,12986944723789992697881),(1632,68916889154720540321357977),(1633,1121522216397611177),(1634,15384967400829514850324),(1635,1396149973036736537),(1636,136349710696585),(1637,436899197338763296),(1638,123314603042287727034376258),(1639,64079746868077093224218708),(1640,111225344864159682825822285),(1641,1008892084881170517),(1642,391859901187727380),(1643,27716730942),(1644,436900847075967008),(1645,27808430076882417256439828),(1646,1026918033095172228),(1647,1121499673456427156),(1648,936862535100989575),(1649,9003002017000365400221),(1650,32945590051500394952376348),(1651,981897982156210240),(1652,125909249466501),(1653,25636356155),(1654,15385025961370243866674),(1655,64985740238497216365363254),(1656,132505044287624),(1657,14130629332913497522198),(1658,707149264137011284),(1659,8855333459677899071624),(1660,25502244924),(1661,14020552433290116235324),(1662,25635987503),(1663,131957436039345),(1664,127008492937426),(1665,229253879078941),(1666,1396146124343336982),(1667,4237604390517326476888680223311675832863342596),(1668,32039153918684608174850087),(1669,13208337187768912715823),(1670,6896281739058667973788143892611076),(1672,25636462686),(1673,130857387729111),(1674,8449599695888791535749),(1675,1085476375001964680),(1676,131957436063921),(1677,154487893909536),(1678,990910129817165981),(1679,232759023736076107084845989908),(1680,108312969494662),(1681,127008023158934),(1682,968378385771700374),(1683,124825649627337670323806215),(1684,1085491219550183581),(1685,208913987764269),(1686,5497553122913793253398),(1687,981902929958592674),(1688,9445602263833748308143),(1689,25502916700),(1690,9150584977888808198276),(1691,118211594346631),(1692,96768365985945),(1693,959372835784401053),(1694,279805884676489628720654983221),(1695,954862087519248519),(1696,127008492937429),(1697,127008023117960),(1698,136355616866513),(1699,20871651383),(1700,114860497122293386478002258),(1701,53332488454176),(1702,1040432131183263807),(1703,46733606707229),(1704,7859209291242790887558),(1705,1724912745834553363),(1706,340322912878049595222002457726033773895814),(1707,1121528813466673185),(1709,1585320401457291296),(1710,436900846606204960),(1712,16712122595),(1713,9445602263833278390417),(1714,959366236432547868),(1715,869294244891959444),(1716,8855419053362740609158),(1717,2398346975800010866710),(1718,229253879316557),(1719,118211795656837),(1721,1026937276561686660),(1722,1945608371512672288),(1723,210014103412791),(1724,13960265861),(1725,1585320401323089945),(1726,9003092097790079713476),(1727,117111143178387),(1728,29319919527918515347783700),(1729,436899747228778528),(1730,936857587298787463),(1731,122060220588167),(1732,8449478080004202184840),(1733,136905171460193),(1734,815239503753126021),(1735,9187577547977009832093),(1736,968373436425642131),(1737,886461786031288140784654999584),(1738,1013416029299310728),(1739,1396151622304153622),(1740,125908847091925),(1741,208914457829467),(1742,508962289404796983),(1743,13208337187768711651407),(1744,1013396238090027155),(1745,869295345141883030),(1746,208923115626588),(1747,12544240884268098854917),(1748,208914457567285),(1749,486435492557373469),(1750,486442092378431513),(1751,16712081601),(1752,3579060210201981804573),(1753,1153045214095073440),(1754,3579082729299831341076),(1755,34156176199688194714189870),(1756,229255758520380),(1757,210564060848188),(1758,1121513419298078868),(1759,99516540985477),(1760,29319919527919614859411478),(1761,14056855885013754445856),(1762,118209782268051),(1763,6509994013),(1764,846776246755074181),(1765,436900845062627357),(1766,1112521064725446852),(1767,1873550777609060432),(1768,117110136447109),(1769,47189744013587044282383003896950980625),(1770,136349911621725),(1771,896308694622478468),(1772,8449568166842706763911),(1773,122060220457095),(1774,968361891083649159),(1775,604169449632310621235699294300),(1776,87971199090823),(1777,1531277205459083284),(1778,73752887527039391577047172),(1779,959370086871089305),(1780,10330415388002196004872),(1781,92368641204257),(1782,756691059329900678),(1783,17614360255194815450199068847160803372),(1784,1099008066954502308),(1785,1108003720128938134),(1786,1098995421160874117),(1787,75264081699513687138377782),(1788,12544200348022960726041),(1789,9076879075184429351078),(1790,127008023118020),(1791,4169450606599632306256),(1792,1098999269787607236),(1793,8523422699328428482695),(1794,1153054011597529264),(1795,1108018014988288207),(1796,1031423832416821381),(1797,122060220211335),(1798,13134590746619634556964),(1799,29319919527921814218211350),(1800,436899197472735254),(1801,1121528813467713696),(1802,21542715454),(1803,12617964804669589348377),(1804,77378373745324965554774164),(1805,1387141674270367764),(1806,1108009217821393103),(1807,1098999269653364869),(1808,1121517267790217349),(1809,47834259267609),(1810,127008694296791),(1811,1121514519010640005),(1812,436879402572398614),(1813,761196308493181061),(1814,423374103261970464),(1815,1040435979809603750),(1816,9002898420463094104198),(1817,1261055727976554521),(1818,10330613566177009647636),(1819,1108007568822427798),(1820,1013396238090027156),(1821,1544788004341030967),(1822,8412526042313250906278),(1823,8302016736099391078512),(1824,120960574529669),(1825,382841706615406621),(1826,5192893615155299808382027172421801),(1827,3579082729299630366742),(1828,4058576463180920496153),(1829,1031427680908943508),(1830,9445602263833949544608),(1831,8449559153044570308740),(1832,7895909108658213396501),(1833,436896996973273113),(1834,8264843959344669401113),(1835,945817323322278858333910212652),(1836,11363577191111095369757),(1837,16712106199),(1838,1585388575674605662),(1839,2150158270771006118243476835762205),(1840,75264081897717705106325636),(1841,92919001432212),(1842,62871263855893024783581320),(1843,125908511531156),(1844,127008962683044),(1845,129757741752484),(1846,9445854496203031314486),(1847,7896021699202881994838),(1848,3579091739246523244569),(1849,418457889344036316109309911092),(1850,132506252247176),(1851,1441187619047645216),(1852,170427993727001),(1853,125908376821907),(1854,508962289069072444),(1855,118208238657671),(1856,1031448024021835924),(1857,609136020496080744111670591624),(1858,1878054926186635317),(1859,11806208975238779346969),(1860,557140121105158535093331165341),(1861,262472003526792244406432153644),(1862,175926223011865),(1863,1441187618913443865),(1864,125908847075476),(1865,968373436022988947),(1866,1098999269652930707),(1867,1121520014487715894),(1868,125908376780947),(1869,8117288054694580748349),(1870,46733606518813),(1871,100616052613255),(1872,16711983287),(1873,114362498228377),(1874,11363649248705133256724),(1875,130857387614374),(1876,959366238378950809),(1877,208913987805229),(1878,262470492037476332793527459884),(1879,16711852215),(1880,136349642924065),(1881,123709689569413),(1882,209461327659033),(1883,4605257709405457077895853225329640073136275522),(1884,108312164221061),(1885,968374535467376775),(1886,486442092378890272),(1887,131957435982015),(1888,495449291633631264),(1889,999917329071923353),(1890,136905774383158),(1891,229254684647484),(1892,990909030104334517),(1893,123709689569415),(1895,517280375147834833896466210006864568139782),(1896,208913383727149),(1897,1878051625705553965),(1898,569521334739154296395780898948),(1899,959366237774938265),(1900,1585320401457225760),(1901,8449455562004655816817),(1903,20871757886),(1904,170981642264638),(1905,170981440626743),(1906,210021687107687),(1907,136905573056566),(1908,131956831281231),(1909,1085494518890553540),(1910,210014103674967),(1911,1116979029519540358),(1912,30830043577577798159613956),(1913,123160269398222),(1914,53330676514848),(1915,96768634462341),(1916,7895967656007152246870),(1917,58337681351883070110957725),(1918,262463237744553761983627837444),(1919,508962287592579097),(1920,15503482966),(1921,1724914395572043808),(1922,53330676457501),(1923,1085498366040055973),(1924,32038674285319895036256262),(1925,702645111263600673),(1926,8486313007608073199637),(1927,1121517267790217412),(1928,47834460594201),(1929,9187478468785342161058),(1930,56628540252207),(1931,122060220588179),(1932,96768366002309),(1933,1040455773166313607),(1934,9482639878712101863560),(1935,15089945617330784911409),(1936,120960574496901),(1937,990909029970133125),(1938,11437373172956055117849),(1939,188022327492633),(1940,11363505130768278126597),(1941,959370086870941849),(1942,208914457567291),(1943,87971199082632),(1944,1117016417478811854),(1945,508963389520199728),(1946,115456216144786130077171756),(1947,16711983319),(1948,129671387903038291399876629),(1949,968361891083747475),(1950,1612398075589746789),(1951,9076667379610442629270),(1952,959354691828908165),(1953,1878054926522138643),(1954,756683909819277361),(1955,968391028141875336),(1956,227056332455986),(1957,106114214813849),(1958,3579060199205053530137),(1959,13577312604388730724423),(1960,175926222913561),(1961,1035945575865442455),(1962,2251609936497299083896645445173292),(1963,1013428127551381666),(1964,14610298739071461736514),(1966,9076897063191639670932),(1967,2211017883516157902312198535028742),(1968,869283249036984348),(1970,436895897461628953),(1971,1396198901975277621),(1972,208914457780309),(1973,135802303979684),(1974,981897982156128310),(1975,1035947774888738918),(1976,1040456872476934351),(1977,1080956828496298008),(1978,959372834844680345),(1979,3579082729299630366775),(1980,1031448574247477381),(1981,2292174757820739162940198124306436),(1982,135252212474006),(1983,1711427238203236405),(1984,92369446248509),(1985,1080987620258488526),(1986,1013402835428253844),(1987,8264952076524132671509),(1988,51681409073184),(1989,5756032705080064180249),(1990,229260187680850),(1991,75264487748622920126726342),(1992,124825354434387696456769540),(1993,8855247886883912065045),(1994,9150544413602230616196),(1995,761196308224704657),(1996,1013409433303359641),(1997,1108009218089869462),(1999,1013398437112578076),(2000,69822587350213886613987490),(2001,8302034753244129132560),(2002,1031427681043259561),(2003,47834460569622),(2004,3210026235790281318425),(2005,9187491975735597891741),(2006,959354692097482888),(2007,209461327601689),(2008,47834460594198),(2009,8265100695865148883040),(2010,1040435979809603753),(2011,210014304714799),(2012,11363685274753373192237),(2013,1540282755714834454),(2014,188022595969046),(2015,436896996771987485),(2016,8855396506223854534768),(2017,28412966877251568299933721),(2018,100616253898804),(2019,1116971878934913049),(2020,1335320),(2021,1116978479696093205),(2022,1085494519159070935),(2023,83018967064641),(2025,1013422629388877957),(2026,1085473624411127961),(2027,135802303979557),(2028,1116978475334017089),(2029,382851052665544724),(2030,7084369465202650300469),(2031,210560839286809),(2032,6641530511650326749316),(2034,7121298999746992775313),(2035,5571353610007513546817),(2036,227056735281214),(2037,9187591069772082323669),(2038,6678505071188846551193),(2039,1026937277165666436),(2040,65894242622850078675615876),(2041,712759),(2042,92369446510625),(2043,14094969859106625355823),(2044,6936846558568276579038940627583052),(2045,1873531533537984534),(2046,111225344864161882049978405),(2047,47833118375961),(2048,1720437186975457367),(2049,210014103650351),(2050,108202919607636519708975187),(2051,65894242622850079749456006),(2052,13960249479),(2053,132505782591621),(2054,12618036868861837647879),(2055,210013029621815),(2056,59377990410265),(2057,134705074331846),(2058,279805582297433748128080797717),(2059,1108010317802823878),(2060,69823399128552517454151814),(2061,819738705199775877),(2062,7932987261437885997188),(2063,1261025489527685125),(2064,262472003526792244406902038574),(2065,968374535534575763),(2066,122060220711091),(2067,74357129229031411410845828),(2068,1121528813467394229),(2069,1013431426018992285),(2070,1472735356159115308),(2071,56826647007790112698964401251512688646),(2072,508963389251690525),(2073,1711466824917024833),(2074,15369674915),(2075,2150170653798176453410861072367660),(2076,169881056485405),(2077,210014305050679),(2078,32039965665502442018947101),(2079,9187347842953188188308),(2080,176477925023799),(2081,106113140965521),(2082,136905305620672),(2083,136905305620545),(2084,68915856087475428927258678),(2085,74356059173766546995822742),(2086,995412629462950021),(2087,197369719693367),(2088,1387137824704405529),(2089,92919873962033),(2090,9002997513400737833108),(2091,9003002017000365203609),(2092,8302034749398522790045),(2093,120960574726291),(2094,1387137825576951828),(2095,19647332235249081842376729),(2096,8855446084306689687696),(2097,11806425149669824995345),(2098,123709353599109),(2099,73752334255307820823715892),(2100,4169428067158132711472),(2101,1720431688813174823),(2102,1031421083033600133),(2103,2398355985198422949910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x436e86c11089 0x3ae7558bbe8003 0x6562f5847f1635 0x41642e0854b2065) (w 0x66e80f83ee832f 0x15742d384670dd1 0x48c271819a8773 0x66e2c181c7138a)) (q (w 0xd021f9c07720d9 0x20cc3bd8b1113da 0x9c20244679072 0xa7e14f8c5c804f) (w 0x942202d017033d 0x10ac751449b809e 0x600089148b4f 0x337a396c45f1a5d))) (q (q (w 0x14ba422c30501e6 0x2abc2af81b90732 0x29640f288970782 0x157c6a5452f94fa) (w 0xf040dc8aaf10d3 0x14bc1c7889706ce 0x222c61f8fd49117 0x14be462852f1672)) (q (w 0x14be29786ff1309 0x3912445cb390001 0x11ac5c048ad899e 0x6043e68014918b) (w 0x8262e782088303 0x1f362af85591129 0x1016368842b0809 0x94095813101d9)))) (q (q (q (w 0xbd45ab8b59031e 0x1b0428540ed8742 0x16044f6818e91c3 0x29ba47fc1df1c76) (w 0x3edc3204901918a 0x1bdc37a849714de 0x125c3388640920b 0x1bdc37a83c71b52)) (q (w 0x1c944f987851056 0x373a320c765152e 0x13ec5cb8a2b0cde 0x14dc113466f8ab2) (w 0x241e1808ea88a6f 0x98a484ccb91ff1 0x5ac7c783df0e2e 0x2c34585828f0d52))) (q (q (w 0xec46e5428f9b5e 0x228c485c5870e2f 0x1b7c380898f03ca 0x242c495490d9b5e) (w 0x30cc67b8178921f 0x3dcc3e1890f1146 0x263c0a685d311f2 0x24ac48686df0e02)) (q (w 0x2c544ba41799b5e 0x1ed40668101022e 0x228a487c8f90f86 0x260c2c0890f0e2e) (w 0x24340bc89991e6e 0x24ac36f8701131e 0x1c044c741799b5e 0x260c7df890d8dbe))))) (q (q (q (q (w 0x244e6d7813b121f 0x244c1138e7f121d 0xec40008dbf1b5e 0x3346da890c9227) (w 0x158c73f8de11306 0x3cac4228975044e 0x228a48acdbf1b5e 0x36bc1b3838f1226)) (q (w 0x3fc6f049138002 0x211448a82271146 0x36fc6d7892b1226 0x5a4489c1170002) (w 0x59248ac17900d2 0x245411380f31226 0x36bc0bc80011b7e 0x2b041c186ec9227))) (q (q (w 0x12c41d88587066e 0x20e43a2855f12a2 0x24564ea883113ae 0x319c4a5cb671305) (w 0x263c42e88a3122a 0x6e40f981ef03ca 0x24ac0bc80011226 0x5e66d789a5029a)) (q (w 0xf7466f815d0655 0x1b3c657830107ae 0x228c6e3898e82bb 0x7cc0f2815d0002) (w 0x243a195cdaf02f2 0xedc1c0824f159a 0xd241a588a30732 0x201c113830901e2)))) (q (q (q (w 0x36bc36781650f6a 0x93e0bc832b1d3e 0x30cc4518dc71219 0x36bc1278139044e) (w 0x93e0bc832b1d3e 0x93c195cb490001 0x2d144a5417982f2 0x93e4408001121a)) (q (w 0x2662487c60510fd 0x18c453788d913ba 0x2c8c4ed83670706 0x28741d783ab0cb6) (w 0x74c2af8e1119b2 0x23662c08129134a 0x2364451810d207d 0x260c47c8b090d6a))) (q (q (w 0x236658689a116ce 0x24ac1278975121a 0x2d240028daf1102 0x3432127c1790002) (w 0x89a489c5591b4e 0x116a48ac10b01f2 0x14f43728e411d2a 0x42c713427784ee)) (q (w 0x34dc13b8bd7044e 0x1744360820d09ce 0x9de58686cf170a 0x2f3442e81dd13a5) (w 0x32c44ba8a5b041e 0x14f64958ff31306 0x23147d08c171341 0x3b0428082df0d5a)))))) (q (q (q (q (q (w 0x28ac4eb83e114ca 0xd9c1b7839909ba 0x33646c0828d0fa2 0x83475e8d5b1646) (w 0x25d42ac80e312c2 0x161c0e386cf1612 0x1ba42ef8c448dcb 0x156428085cb1226)) (q (w 0x25d44d08ee901c6 0x3cdc6588d8b1332 0x217632782f5134a 0x202443f86051341) (w 0x1bcc42e89830626 0x27cc55c89cd139e 0xebc76889008627 0x1d7c07185590a02))) (q (q (w 0x32c442e89750dea 0x16042be85851306 0x27cc3db882b0626 0x1db439289cf1572) (w 0x1b94495853d0eca 0x263c47c8961134a 0x93c0bc88810192 0x30f4477424f9b5e)) (q (w 0xae615c82508627 0x23aa29ecd471cf1 0x23bc47688e3132e 0x21763548b128dcb) (w 0x1daa32fcc170cbd 0x12477e49018b02 0x33641bf836f055e 0x3b046e080d701d2)))) (q (q (q (w 0x16044808bb91b06 0x25d2489c55909b6 0x3244c788d9168a 0x5e46d7888112c2) (w 0x24aa46ccdaf1296 0x23666d788d91692 0x252e0dc80e31201 0x252c4b9cb0912e9)) (q (w 0x5e46d78881049e 0x243436788d90002 0x40e4828490d9b5e 0x360426e8c169297) (w 0xdfc1b78a1d13ba 0x15644d08d4b0b0e 0x1ab44ba8fb501c6 0x2994584898f07ae))) (q (q (w 0x266447c80c90dbe 0x1b3c48689831e6e 0x22044b0824f0372 0x236400081791b5e) (w 0x32c44e9897487af 0x3fcc4c1490d8372 0x41eb892b121a 0x93c6d7888111b2)) (q (w 0x1dd44da424f82f2 0x158c56e43d79cf2 0x15bc52b48d98702 0x364473f8226921b) (w 0x378411349bb9b7e 0x294e214843c945b 0x295e079813b1cc5 0x206a53ec07f1b11))))) (q (q (q (q (w 0x89c184820109de 0x50473f87b5100e 0x2abe17c8f429037 0x2b060a28143044d) (w 0x1932566c24f1359 0x38141f982ff1dee 0xbfe267870305d6 0x34941a283972095)) (q (w 0x19321cbc3b50daa 0xb9432343f388fe 0x191e624800085cb 0x2bc62e2853b0b8d) (w 0xfd4589c3f70879 0x13c0268344962b 0x50c80e8b129673 0xfd421e4b13828a))) (q (q (w 0x3e6c69780150032 0x2d2636a8f571626 0x50c6048f9b1a5d 0x2c4c1cb4b4f8daa) (w 0x133c38189a705ca 0x2e064ad8a6e934f 0x218a5dfcd3b0001 0xa2c18e4bc78fae)) (q (w 0x2f8e79c8de297af 0x142c82d803d07f1 0xb422a403d8d92 0x3116071896e987f) (w 0x271a334c6ff0cd1 0x2ab443949c786d2 0x22047b2897498bb 0x32be0718de298cf)))) (q (q (q (w 0x36a2686c9f31dd9 0x3afc30a4d0f9446 0x1b2c354827b11ae 0x147246bca650486) (w 0x10ac5c8451d96c2 0x27cc776891f094a 0x15643278af5103e 0x1b0449088ab123a)) (q (w 0x3b9c38086a90d56 0x248c36585f70dbe 0x2d8646b892b1876 0x10ac1bb8e7d123d) (w 0x2e0c3548f8f0002 0x248c3658b0b1612 0x2d8448b892b1876 0x3a543d648d791ae))) (q (q (w 0x217472d4b619c82 0x34ee52f8eec90bb 0x22226a3c8d711c5 0xe646d08a17037e) (w 0x924403834919de 0x235c10686cb0282 0x23b2124c6ad1a8e 0x235c0f882491cfa)) (q (w 0x16dc36f4d598c66 0x2c6447684a70492 0x1aac6ac88431e8a 0xddc31988d71616) (w 0x92646b88671a8e 0x258cc37b0eb1 0x9261248d599716 0x235c6afc0c911c9))))))) (q (q (q (q (q (q (w 0x235c61d88f10492 0x357c77f88f08493 0x35641248c3b11ae 0x323e3608c8e8493) (w 0x92646b824911f1 0x5544db87d3000d 0x138c3ed8737203e 0x77c2d587cf139a)) (q (w 0x357e1db8c42800f 0x24a229bcac10a6d 0x10ac7c74d718e3a 0x369e72d86a91b43) (w 0x14dc3d6824b1575 0x14de5868da68497 0x34324cac1d71329 0x32bc07187af0cde))) (q (q (w 0x3e3a337c58109b6 0x1aa43568c73182a 0x1b2c5868b0b1b16 0x9244778d471876) (w 0x1e14746424991ae 0x396c354869491af 0x3ec45564caf8486 0x21da6a3c1171612)) (q (w 0x2dc44bc8d471ffe 0x23bc3658377195e 0x36bc49b4b719242 0x2dc66ac824916e2) (w 0x3a657cb210f79 0x29a26a3c5730ad6 0x30f41244dcf838a 0xddc7ff4b7196e2)))) (q (q (q (w 0x152c31882029c4f 0x1e1441586ed1b52 0xddc2678a970e4a 0x38ee0e28f888407) (w 0x3e4722c7d31119 0x12ec2628f6c9cb7 0x192425485b89d53 0x24742ac842b08a2)) (q (w 0x3aa47b8859a8b73 0x2dc42cf8c3b0b72 0x247c336824f122e 0x1b722dccb0d0492) (w 0x10ac2dc8ebfa026 0x24722dcc6cb123e 0x109c1e28f6d080e 0x3b3622384450836))) (q (q (w 0x27cc4148cb901d5 0x13e43d787b7139a 0x3ae2c0855909b6 0xff40758b091239) (w 0x248c36585f7087a 0x245c2dc8ea91876 0x9245b8866d049e 0x152c7858a2e9dbb)) (q (w 0x2b8426c84eb00ea 0x1604458850d0a12 0xb472d83f69def 0x3db448e86c11dee) (w 0x1442138439078a 0x22c47668edd0836 0x1604336824f122e 0x9247548b710b72))))) (q (q (q (q (w 0x27344f989089163 0x192425484530f9e 0xf14075841b07fe 0x249c48e855909b6) (w 0x114458685811246 0x30ec2fb88b10a62 0x924336824f122e 0x37f2075c5b916e2)) (q (w 0x339c34287dd0816 0x13b445582471c0e 0x1bfc5b886cb0d6e 0x10ac60482490dbe) (w 0x1a146c5440b81d6 0x102c69b87dd1af2 0x3ac5b8842b1812 0x102e12486df0dfe))) (q (q (w 0x2dc42dccb451265 0x1b7c37f840b126a 0x22c60758eaf0492 0x106c5158baf0879) (w 0x136c77687711062 0x24d432786850002 0x17dc2058d8b1706 0x2c3455685590d96)) (q (w 0x2dc407588b110da 0x116412486df0dfe 0x2e0c00040eb96e2 0x3ae36580eb0493) (w 0x102e44a8109199d 0x40ba458cb13146d 0x273c4e687350f36 0x1d943b685610aa6)))) (q (q (q (w 0x4a407189c916f6 0x23723b6c37709b6 0x1fc3e18c3b19ee 0x2a5c3c28e8e8f37) (w 0xa7432649099392 0xc1407d8328853b 0x2c4e2bd8fba946f 0x359a5b8c6c11c01)) (q (w 0x2bda5d7c001021a 0x3ac5c58001132e 0x3c826800295ef 0x1d6449481268007) (w 0xc5467c83cf0506 0x275c39a87d70f06 0x1dcc3bc89cf152e 0xddc06f80d103be))) (q (q (w 0x36a446186ec824f 0x15fc4eb8cf90eb2 0x2f244e087310506 0x10c02581590ece) (w 0xe6c093833d1de2 0x141bb8273073e 0xbd40ef8129065a 0x3ac57b80df01a2)) (q (w 0x22f439741278bee 0x49c07581291c6a 0xe6c837412795ee 0xc56586887284e7) (w 0x3b61bb81cd01d9 0x27cc30a864f1aed 0x1bb4577881f0462 0xb3c315884e8737)))))) (q (q (q (q (q (w 0x1c2c51a8781019a 0x3ac1d183c112e6 0xc545848c3b12da 0x25aa18ac6cb06ee) (w 0x2c2418a86fd08b2 0x63a18ac6df0d96 0x15fe0dc839f8742 0x2e0218ac3151ab1)) (q (w 0x1fc14748bd8f7e 0x25ac2e986df051f 0x2fda4b9c9330192 0x25cc4b6483f907e) (w 0x2c441a08231107e 0xec441c88330ef6 0x25a42c089b5026a 0xc5449980c912d6))) (q (q (w 0x3ac00082f510e6 0x1f6467a8f3a907f 0x2c2c71586a91e36 0xb541b187d892e7) (w 0x1fdc53c89b3047e 0x20fc36180ff071e 0x24cc43981e512e6 0x193c6c547f7862a)) (q (w 0x2b7c40f89f31dda 0x22544b48b8b0002 0x24cc064896b0fee 0x36bc29b47f7862a) (w 0xc5449987f71876 0x21d218ac6cb1612 0x14de18a80eb13fe 0x2e2c36f8c3b051d)))) (q (q (q (w 0x3244bc428f8a6e 0x3ac4ff83148a6f 0xc6c2ee8c2c8fef 0x20ac40f8725101a) (w 0x158c07383810dda 0xa3c3fb85368bbb 0x14de61e8982851f 0x1e144188aa1026d)) (q (w 0xcb40028e850f4e 0xe8c1bb84db05ea 0x17546878b26826f 0x4de1bb81370bae) (w 0x25e229bc7f70a6d 0x3ac29b85d593fe 0x4d42bf4537862a 0x30ac44c87290f86))) (q (q (w 0x430d82f506ee 0x21dc2e986331716 0x15fe18a84db01d6 0x24dc2bf8c3b130d) (w 0x15fe29b828f12f2 0x1b2c58586a90735 0x175e1bb80eb05ea 0xe8c3bf813700c1)) (q (w 0xbd418a85f709b6 0x214209bc00101d6 0x28d416780cd0c56 0x3ac43a83a30f02) (w 0x14dc2bf813706ee 0x23a407541378002 0x25ea30dc3150002 0xe8c51a462b9876))))) (q (q (q (q (w 0x4dc30d862a8eff 0x3e7c3cd41379716 0xbd431985dd111e 0x2e0c61d80011272) (w 0x4dc49a886d09b6 0x1b2c29b866d0afe 0xa3c18a84f301d6 0x24d41bb839a826f)) (q (w 0x417a86a90d96 0x2c2c2ac80eb1716 0x1b7c2cf870a8a6f 0x3ac4ff85368aff) (w 0x4de09b828f062a 0x1dd4015428f96ce 0x14ac2bc81170df2 0xc52292c3a30a4a))) (q (q (w 0x1bf444045378ab2 0x15e44eb85c3186e 0x2be44f487730372 0x21e434a82311682) (w 0xe8c58586a90d7e 0x21dc09b83770a96 0xa3c00082f50a6e 0x19d469e453781d6)) (q (w 0x220427b83c71aee 0x1e9443c878b13e6 0x20ac40f882517e6 0x1bb435485c90b9e) (w 0xbd436583a30736 0x41bb83150e46 0xe6e29b80eb051e 0x41cd845910ed)))) (q (q (q (w 0x2c80d439b851e 0x33fc3088e3c89ef 0x125c3704537982a 0xf1c5508d770ce2) (w 0x1e0c41c8cf91b52 0x1dcc4e7877b13ae 0x18541188b4113d2 0x175c2b085530a6e)) (q (w 0x1b2c2fb8b9106ee 0x417a832d000a 0x3ac1d186a91876 0x38ac65b8528878f) (w 0x27a444c81b90af2 0x8c41bb8ad715f2 0xbd436588ab0c2a 0xe8c58586ab0d52))) (q (q (w 0x256441c449781d6 0x4ec5c785790df2 0x97478c820f07ee 0x193c34385250c22) (w 0xe8c1e386fd092e 0x1aa43558f1b094a 0xbd41cd8b0b0dbe 0x3ac365828f0002)) (q (w 0xa3e7e48137062a 0x13cc6d78c3b1b4d 0x4dc147886d062a 0x1b7c34285a68737) (w 0xe6e09b839b1b16 0x369a1e3c5371721 0x30ec18a84f30736 0x30f46d0439b826e)))))))) (q (q (q (q (q (q (q (w 0x30ec18a84f3126e 0x2c2c1cd86a9051e 0x36bc6d0428f826e 0x2c2c61d86a9051e) (w 0x4de18a84f3026e 0x89a147cadb15e9 0x4dc4774315827e 0x219a24bc0c90737)) (q (w 0xe8447245a7826e 0x172624b813701d6 0x4dc1cd8c3d11f1 0xc5618a8b8e8737) (w 0x6e43bd8f6702c9 0x18cc61b8a171056 0x23c41bb8a35019a 0xe6c61d8b8b0002))) (q (q (w 0x4dc2d385c901d6 0xe6e09b849711ca 0xc5618a813b171d 0x28b224bc13711c9) (w 0x3fc1c78d911892 0x33622d3c1e51596 0x17262c383b10382 0x3ac2ebc32d10b9)) (q (w 0x4dc47645dd826e 0x23ac3b888ec8c23 0x1aa40008f8f0836 0x17dc5848b0b1706) (w 0x17741cd81370d96 0x125e24b8c3b1b5e 0x31f22eec4e920a9 0x337c000461b989e)))) (q (q (q (w 0x19d608088888c57 0x125c308872b1ab1 0x175a1cdc0eb0736 0x4de075839b026e) (w 0xfda1cdc4c7088d 0x35e218fcd47063e 0x3745cb44979d66 0xdf464a44c78ac6)) (q (w 0x18461be8e488baf 0x130c25c8ecb200d 0x10bc62784428d0f 0x1b860078ff08d2b) (w 0x184644b86111269 0x225a37ccf8111c9 0x2623b8c93506fa 0x26605780ab0526))) (q (q (w 0x2be00c80151ad1 0x15680b80550a4d 0xe8c3508ee30675 0xffc5ec8af48527) (w 0x1594745479b8ac2 0x30dc81e8af48f4f 0x1b8600a86e08fef 0x15462bd85511c1d)) (q (w 0x2ba2bdce5312d1 0x273c73c483f8a76 0xda45ac49598eca 0x18cc3b48a0a86d3) (w 0x24d44bd889712be 0x24da3b4c30d1306 0x25ac4bc898b0eda 0x27067b2896892e7))))) (q (q (q (q (w 0x356409b8127126a 0x4dc07585f712e6 0x1a1432441279ab2 0x19a436f46858c26) (w 0x184c3658619057a 0x2420c86948cd3 0x1b7c34284d69543 0x184c324849d00fa)) (q (w 0x2c2c3608aa1049a 0x1b2c075832d1876 0x2c80c8126849b 0x1274334824d1ae6) (w 0x3ac19686130c92 0x2a843558137029a 0x1b2c61d8b0b0d82 0x4a426d8c06849b))) (q (q (w 0x1b2c455897912d6 0x4dc0758d5905ea 0xaac0218a3e8c27 0x1dec39b851102ae) (w 0x2d8c1bf836f0f8a 0x38c26d88c10a36 0x25e44c5896b0252 0xf04093404385ea)) (q (w 0x19b429b86e48a37 0x265c28d8933049e 0x184c213830d065a 0x30ec20d842b0086) (w 0x17dc07581371ab2 0x356418685368d0b 0x24d4127866d0dca 0x10c34289691eca)))) (q (q (q (w 0x106c213842b0c26 0x17dc58586c1049a 0x4dc0758d59065a 0xbd45b240439876) (w 0x93609b80eb1ab2 0x10e3658d610085 0x19b435483c71b15 0xc34365824f1616)) (q (w 0x10c2268c3b1ab2 0x10ac2cd9012878f 0x1b2c5858b09024e 0xf1c0218451089a) (w 0xf1e771802a824f 0xe7a1cdc07d0735 0xddc1cd885303b6 0x17dc4b98937080e))) (q (q (w 0x4a40218d5905ea 0x3ac09b812712f2 0x19a436086848737 0x11344bc839b1616) (w 0x14921cdc1270086 0x2c2c32789370d56 0xe6c215819f0cd2 0x11346ac80eb0d96)) (q (w 0x49e4f881270086 0x11344f886850cd1 0x1adc34a419f8086 0x101c2ba850716c2) (w 0xe7e09388ee8737 0x67e093819f11d9 0x67c360839b0499 0x93c09380430d96)))))) (q (q (q (q (q (w 0x166c02a419f873e 0xcb4365819f0856 0x10c228844d01d6 0x217428d4043824e) (w 0x49c075832d1612 0x49c02188e50d96 0x3ac4ff89328087 0x49e61e894080ab)) (q (w 0x80a02ac0551269 0x189c50a419f8dfa 0xbd4071876d09b6 0x4dc7d480ea8407) (w 0x25a2126cd5906ee 0x1541bb824d1212 0x2c3409b80eb1ab2 0x129461e8b9080ab))) (q (q (w 0x10ac58586a90d56 0x32402186cb00aa 0xba46b140438086 0x3ae1bb877e80ab) (w 0x19043c2882b050d 0x15842a98a970e4a 0xddc19680051392 0xe840cc41378746)) (q (w 0xa1e0ef8121049b 0xe6e3758a231c35 0xdc1e386711609 0xe7e09483771ad6) (w 0x23ba228c3771f51 0xe041cd44a5838e 0x3ee4375451b81b6 0x17f4030452586fe)))) (q (q (q (w 0x273c7a48203067a 0xddc4e488c10eca 0x80e26d812905ea 0x1fda29bc0290ea9) (w 0x194430f865309fa 0x22bc35b85ea8b37 0x152c2b1891d081a 0x275c6d486ed0c62)) (q (w 0x3f7448b8be91062 0x4492892b111a 0x10c35f8cc31d42 0xdf461b46138192) (w 0x33ea313c9171246 0x2c24000838118da 0x189e31386cf1706 0x1f443d826f10ad))) (q (q (w 0x206c518464180fe 0x13fc21b84db141a 0x11141fe8c13093e 0x158c0738641088e) (w 0x16dc356800112de 0x29945c18b090b6a 0x24946528ec50dbe 0x27cc51d8be91276)) (q (w 0x207c412878b0e4a 0x174406486271056 0x127e02185790c26 0x44ba83a913ed) (w 0x25043678b831612 0x3242bc849f1256 0x189e6dd8be8893f 0x226c3678b8312be))))) (q (q (q (q (w 0x2234451888f113a 0x15e40218613093e 0x2f444b7449f8192 0x257c44e89f720be) (w 0x4021845d0746 0x19a67f58b088c83 0x1bb449c85631266 0xe0441889d7186e)) (q (w 0x190449d888f17d2 0x190606480430002 0x275c3f88d9f0fed 0x20c441984fd1bfe) (w 0x2fa430f85cb0c66 0x24f444789390ca2 0x19c619680051276 0x3a8c3da8fef1ea5))) (q (q (w 0x10c03f8dbf1422 0x1b743598b671986 0x166c43a46858d86 0x1443e887910c2) (w 0x416c40b459b865a 0x35e403e806b109e 0x26dc28f841b088a 0x418c30881290526)) (q (w 0x20e43c586510b36 0x1fc4588883113ae 0x264a149ca431066 0xa4c652859b986e) (w 0x290c41889d70d0a 0x16d42d985b70ce2 0x190436f8cc316ce 0x127c06485790086)))) (q (q (q (w 0x340c3c289ae8527 0x1bb40c583168c23 0x62e1be82f501aa 0x3a1c2da86851101) (w 0x436f85b30b6e 0x1e2c39289d70316 0x290c1be88391062 0x26944a088a30746)) (q (w 0x15e4064849f0526 0x33dc2da8ea28317 0x22047b986df03ce 0x4344db89748527) (w 0x1b744c18a010252 0xddc00086c316ce 0x1e2c5888e8f06ce 0x15e452188391066))) (q (q (w 0x41bb8e3a893f 0x127c49586cf1706 0x15e412789410526 0x3bfc4c942938316) (w 0x3f7c5f489251d42 0x127e14985790086 0x299477386271245 0x127c00086c31986)) (q (w 0x3c2224fc2930af2 0x3a8a025c04b054a 0x21e2342c07f19ee 0x21ac43d8ea10c4e) (w 0x1b7c2da85b70d0a 0x62c2bc8043093e 0x2994435449f8526 0x1b2e7cc80008d2b))))))) (q (q (q (q (q (q (w 0x16d4222841b2091 0x330c0358a651dce 0x1eb41e086c30dbe 0xd9c4d986c314f2) (w 0x127c1bb80010316 0x12c5be449f8526 0x256c4638c790dcb 0x18cc30f87bf0edb)) (q (w 0x24e44eb87f10002 0x3a8441888331706 0x245c3288be90d9e 0x127c064893b127a) (w 0x127e14985790086 0x256c7a782150805 0x383427e8dff0312 0xcb40028633118e))) (q (q (w 0x20cc3f887e50ca2 0x275c3df8835100a 0x111240bcbe91062 0x1fc5598cf70b6a) (w 0x3242cf886d0dbe 0x1dec24f818b1cf2 0x10c49d8be91072 0x217614985790192)) (q (w 0x3f5a455c61f102d 0x18cc3138e0d06ce 0x1b0c66186dd1272 0x20c43f2885d0002) (w 0x15e4021893b17d2 0x3cca42ec0c90526 0x18cc40a8e0d137a 0x2fa441887e50746)))) (q (q (q (w 0x21e4317897a902b 0x24262bc88149183 0x242443d862f12f9 0x1b2c6618b671182) (w 0x23062bc80430002 0x1762484cdbb1485 0x176633d868108ca 0x1a12340c3771211)) (q (w 0x242636f81e70b6a 0x334071874f12dd 0xe8c51a899310f6 0xddc340890908ba) (w 0x15e4021885d1182 0x62e24f82930316 0xadc136864d1c09 0x133c3248b5f1586))) (q (q (w 0x62e61e818a84db 0x19ec3cc828314a1 0x20145de89e31c1a 0x209c6cf89f30fce) (w 0x2bd4504881f104a 0x18cc32883c30b96 0x1e547ac42938c3e 0x178a15bc491177a)) (q (w 0x3a8c22184a907fa 0x2744236449180fe 0x172c40a90050b12 0x194c27e8c790462) (w 0x20c43f283c30c3e 0x19446bb8835100a 0x21ac340c875093f 0x1cf420d86610922))))) (q (q (q (q (w 0xcdc2e586330c3e 0x1d3e32886c114ca 0x16ee50885bb1dad 0x117436e80010d66) (w 0x299449188790dbe 0x10c5e8874f0d82 0x19a633686690316 0x330c5b3868110f1)) (q (w 0x21ec19b845d0002 0x27cc12946818086 0x30dc118881f04f6 0x443c8377183e) (w 0x1a5443586c30d7e 0x94e021887b0d02 0x187c39e841b0921 0x1a0632885cb0c66))) (q (q (w 0x226c0f38c331539 0x1aac253897b14da 0x1fc491896d14ca 0x211c0e48ba68d2b) (w 0x1a1426883a90b26 0x19b43e18f2f022a 0x164c309474f80fe 0x3cdc48f874f03ce)) (q (w 0x1a0434a8ea1185e 0x184e336830d06ee 0x466186810d29 0x26ac44d46138c26) (w 0x330c4eb868112da 0x35dc00086cb1062 0x62c328861308ba 0x2274536897c8c27)))) (q (q (q (w 0x10c00086cb16ce 0x3347c28f0c8d03 0x2494568897c8d2b 0x1ed446e88931e6e) (w 0x79c67b87c31866 0x25bc186869500fe 0x206c42646958086 0x454015803b124a)) (q (w 0x1ed47978d3f022e 0xc3403f80430f86 0xee1678c888057 0xac0dc81f110ae) (w 0x1bb4415878b0ef6 0xddc34a889d0ac6 0x94c309896f0d02 0x19b443280430cd2))) (q (q (w 0x6be0dc81ae8057 0x30bc49c8f3d11b9 0x6bc3e18f2f022a 0x2ae44f98be913c6) (w 0x1bb4415881f0e7e 0x223c2b180e70702 0x1fc021893b0cda 0x6be18680c91266)) (q (w 0x201433f85f90681 0x20d416187a30ef6 0x98c26d88391062 0x24d417a8c250762) (w 0x45c79b8917183a 0x2374254881d044e 0x1f0c61987b51e5e 0x6bc0f38cf70d0a)))))) (q (q (q (q (q (w 0x10c49d86510cda 0x6be064893300fe 0x2d9c49c8e731269 0x24cc0d780011986) (w 0x32449e80431276 0x23141418e8a835f 0x383433d8be90ebe 0x275c3ff88350312)) (q (w 0x1fbc55c87f30fca 0x13f4248841b118e 0x24e42e586330c3e 0x32c448b8feb126a) (w 0x19440d78eaf1612 0xac49d893d10da 0xcdc06480430cda 0x253c2dd80008057))) (q (q (w 0x260c61288390ef6 0x2c24658892b0d66 0x6be36f8c3d1d5e 0x1aac10784a71d05) (w 0x28ec36e80011552 0x20943668b670e4a 0xff437689831056 0x111c1be856314da)) (q (w 0x10c0f385bd1146 0x6bc4ba86df00fe 0xe48134253987a 0x1b3440d8e7f0566) (w 0x1fc79787c30086 0x1dec44989528507 0x228c41c86cb1866 0x25d403f8a6d17c2)))) (q (q (q (w 0xa0c4c187b5035e 0x6be61e818b04a6 0x49c0d78c3d1101 0xae43280c90056) (w 0x49e78985691a5d 0x6be36080fb128d 0x414a129c5711d29 0xa0e60f82750462)) (q (w 0x2af2159c37711ad 0xc7418b86eb0bc2 0xacc54b8a2b13ae 0x278a159c37701c6) (w 0x12461d48e8d148a 0x30f415989931332 0xace1bb80430d7e 0x26642ddc45d1245))) (q (q (w 0xddc24845bd9326 0x17843bf89248bc3 0x17e61bb80e30086 0x24ac70d813715b9) (w 0xddc07185f9134a 0x273c7b38528826f 0x260c3b284d90d9a 0xbd41018e1b142a)) (q (w 0x10c4d0892b0b96 0xac09b837701c6 0x3ebc61b42038316 0xddc01581370406) (w 0xac1598a65187a 0x146c3198938826f 0x39e41d88ee08407 0x250453289170567))))) (q (q (q (q (w 0x17e606480431276 0x62457a830f19d9 0x1f944eb8db91c1a 0x404c20d8a0f0fde) (w 0x18cc30f8061126a 0x17e435f89390b96 0x24ec49e89410ca2 0x4dc61e80c90086)) (q (w 0x250209bc02b0316 0x24f449c89351ce6 0xf0c15b430f9276 0xa4c328873d0c3e) (w 0x25f44c188150b96 0x3c4448f897b12fe 0x299461e8005061e 0x43618cc316ce))) (q (q (w 0xac0648043026e 0x247424f8974826f 0x330c5328c3d12da 0x32449989450d86) (w 0xa0a15bc04312de 0xa0e1bb87e9041e 0x25ba187c9ef1239 0xadc00080430506)) (q (w 0xc3a2fcc0c91266 0x25d42fc896d1d42 0x10c4b780c91266 0xade61e82b70002) (w 0x2474750828312d9 0x1b7c37e897508ba 0xadc4b48b670002 0x10c09b893312de)))) (q (q (q (w 0x83409341378192 0x139c3308bf1147a 0x3ad40cb41278d82 0x15a405784b906ee) (w 0x3ab20cbc0010ade 0x16245cc863b0c72 0x19041c080db0a36 0x24d448b8941111e)) (q (w 0xac0008197127a 0x49c3608a65000a 0x121c2b880c90316 0x4dc2b78569015e) (w 0x9441788262832f 0x10e463782970132 0x11546de8e31035e 0x10c0cb8dd11aa2))) (q (q (w 0x8343608a650192 0x128c21484b90ae2 0x4dc2b78569015e 0x2504101888e8133) (w 0x235404c4197922e 0x24ac13788468133 0xbd401b8768835f 0x20ac3c5877b035e)) (q (w 0x80e0cb83770dda 0x248a128c1d11f15 0xa0e49589251bbe 0x24e214bc2511795) (w 0xa5c49d89411bbe 0xc1453d83670506 0x1e5c22a82030002 0x272c6bc807d00d6))))))))) (q (q (q (q (q (q (q (q (w 0x29940218445087a 0x80e2a5820d0d82 0x13ac281808f044d 0x12e410184290132) (w 0x15c42b78569015e 0x4dc093802b0192 0xe8c5ac408f8316 0xb3c13a409985ea)) (q (w 0x2644958925108e 0x3341bb85bd04a2 0x428588af032e 0x1ac113905b09d6) (w 0x2fea0cbc07700fa 0x9d450b8203883e 0x248c5a99049183e 0x1a1a141c9271256))) (q (q (w 0x2334457844709d6 0x7441414297881a 0x249448f888d1946 0x41bc3d38bca8507) (w 0x228c4cc81291d56 0x275c4f1865d1306 0x35dc31286f70f0a 0xe8c1e4878313e6)) (q (w 0xadc2cd89a0856f 0xe8c1e4878513ae 0x6e44888250856f 0x228c24f889a84a3) (w 0xadc652837d0ee2 0x14021828304a2 0x1d7c23642518192 0x27cc3f388050462)))) (q (q (q (w 0x207c412882718ee 0x163c2c484fd0fee 0x4a432885cb0c3e 0x250444789390ce2) (w 0x24ec49e8935122e 0x10c0cb829704a2 0x49c3608a65000a 0x363a0cbc0c9041a)) (q (w 0xacc4a042518d82 0xa0e021893b122e 0x2a5c4eb8ecf0c5d 0xf1c3b980d11dd2) (w 0x260c09480371732 0xbd41d18377134a 0x11741cf897c806f 0x97c3f44037806e))) (q (q (w 0x24ac4928c1f04ea 0xa0c1bb85bd006e 0x1ac14b82510002 0x419474a82270082) (w 0x10c106808f032e 0x2994002802b0192 0x62c09b81270d82 0x1fc4364037987a)) (q (w 0x102445b8b011b5e 0x88c09785ed1ed6 0x2e1435886df0d7e 0x12a42d48850811f) (w 0xd8c22287d705d2 0x275460e8057106e 0x1ed479782270b0e 0x49e03f86df0dfe))))) (q (q (q (q (w 0x4de03f8bab1501 0xee458983ab1bdd 0x21cc0948f2510fe 0x1f5c56f87bf026e) (w 0x20dc3bd89d71622 0x160441c88311066 0x25ac77682f51e2a 0x25c4625891d12d2)) (q (w 0x225a09bc00512de 0x62e43a812703ca 0xf7c583820f1a71 0x27fc43a81270316) (w 0x1b7c79b82f50a7a 0x49e2ac8b8503fa 0x35c5158ad507e1 0x20c420f841d01d2))) (q (q (w 0x136c77686350266 0x249c48f8df70b06 0x1afc2e981271dce 0x3cdc1278ea1000a) (w 0x49c2ea8920824f 0x93c6d78f37026e 0x475080370086 0x27fc79b8934824f)) (q (w 0x49c75089171266 0x15640948db4824f 0x24dc4998917126a 0xc9c45b80cd1b5e) (w 0x1ac435a84090bda 0x23c5c2812f1ed6 0x3a840938b670446 0x17ea047c0370d7e)))) (q (q (q (w 0x24d2093c9cd13e6 0x1b0c5b38a6511ee 0x207c3d78d48826f 0x160403084db024e) (w 0x24f4021893b126a 0x137453741278ab2 0x197431f836f0317 0x27745918d810cb6)) (q (w 0x38c0e38ec113b6 0x156449d892f127a 0x6e466c41979266 0x5041a487b50732) (w 0x137474241fd8d9a 0x18fc3e883ab14de 0x33644ee865b0cba 0x172c76089db0b56))) (q (q (w 0xe43ee42518ab2 0x6e473f87c31e5e 0x7f448b8e8304a2 0x1ab40cb886d00fe) (w 0x24bc49e86dd0d56 0x42ac80431276 0x24cc09386cd026e 0xdc0478939126e)) (q (w 0x207c2578eb6824f 0x18cc30f8af51412 0x49a09bc5cb0ca2 0x49e01b89370b0e) (w 0x25e42bc86cd1d7d 0x2e8c4c58061102e 0x187c01b88c70836 0x6220cbc127049e)))))) (q (q (q (q (q (w 0x18cc57a8e8509ea 0x1fbc4eb87e50b96 0x65e093824f032e 0x58c1078bcd10ad) (w 0x20a439287d70632 0x26242ac8af51056 0xdc02182f5032e 0x65e0718127049e)) (q (w 0x20a2128c8a1026d 0x156412fcaf5178e 0x1dbc57a4283849e 0x1fbc14282b793ae) (w 0x8c44638c21183e 0xeb4809827b0836 0x15e42ca83990766 0x100a13dcbe913c6))) (q (q (w 0x19e40148f4f1a16 0x1efc4ad88c70cf6 0x1fc440281891c1a 0x20cc41a87e513ae) (w 0x1844bc827b1062 0x2994328861f0c66 0x24844c4894d1316 0xdc02181970506)) (q (w 0x25e20cbc127049e 0x9ee4c4898b1ce6 0x2f8c4bf825112f9 0x209441489f31476) (w 0x9ec2ac8af5103e 0x1b0c5b38a65000a 0xdc02181970002 0x2aaa0cbc127049e)))) (q (q (q (w 0x4dc2ae85a114c2 0x187c2e58be91142 0x342c45e41378c66 0x231c668867b1e9e) (w 0x275c3f888051b36 0x4dc4188833106a 0x25144b48b670002 0x187c01b896b12e2)) (q (w 0x946319804312de 0x6247068d9b0a6d 0x12bc25587e513ae 0x9447768d3b1062) (w 0x312c4b5861f0c66 0x65c4a2896f12e2 0x36bc12780370086 0x40540994197824e))) (q (q (w 0x264a13dc55909b6 0xdc4c380431752 0x2f1c41b4283849e 0x261c4b685590506) (w 0x49c0478037032e 0x1d7467b8d72832f 0x3b0444d8e830372 0x1ab42c38dc703fa)) (q (w 0x2d9c36e80010d56 0x156403f8daf0d9a 0x33447e41fd8086 0x25ec26d85810266) (w 0x19442ac807f03fa 0x7f643c80431326 0x4b640d81410259 0x83c70682c11249))))) (q (q (q (q (w 0x10c03f812d1d06 0x1ba441287e71b5e 0x1b7435586df0c66 0x194409b412d8d9a) (w 0xcdc43d887d026f 0x25fc09b897c8507 0xcdc0218283025a 0x18cc374881f13e6)) (q (w 0x19cc030412d849e 0x160477684531a22 0x20a44f987d7025a 0x18cc2ac86e9103e) (w 0x93c04781fd049e 0x622030c197024e 0x12a43f2844707fa 0x187c5f48dff1062))) (q (q (w 0x8c4610412d8c66 0x1fc69c82610586 0x2ae43a682628313 0x383461387e30586) (w 0x18cc03f8189041e 0x261c43b86510c3e 0x4b20c4c0431312 0x21cc03f82510b02)) (q (w 0x1844b78c4b12da 0x93c6d781970312 0xdc021808f024e 0x18dc1098c2680c3) (w 0x156427c408f859a 0x244f3412789b6 0x1acc03a8b83109a 0x39ec20680431b7a)))) (q (q (q (w 0x3342fa8a5c8313 0x22a475088e30312 0x21320c4c51311d6 0x106c6234197881e) (w 0x9461c7800083fb 0xa0e36684e71c39 0x1292178cb3517d1 0x37843e3430f8192)) (q (w 0x3fd456580ff1892 0x6e406488ef108a 0xd8c1c78ff486c7 0x37aa1b1c0c911de) (w 0x23bc07e816b00da 0x23b21c7c1b90192 0x1eb40668e7f181a 0x410c797816b022e))) (q (q (w 0x36bc47c85a300f6 0xe7e0dc80c911de 0x210c1cf858705e1 0x1af4444838f0396) (w 0xc3c43383630002 0x36bc47c804311e6 0xc3e06488ef0ab2 0x19441b1c5871439)) (q (w 0x23e402188f3071f 0x32447785591b5e 0x40415d430f861e 0x72c43388891086) (w 0x32447781c70382 0xe7e0dc830f11d6 0x2dcc3f282e311e1 0xff4776883115c2))))))) (q (q (q (q (q (q (w 0x19443cf850911da 0xf1e47c804311e6 0x23bc444855f06c5 0xf7e02188f30ca2) (w 0x1944477854b06c5 0x3241cf804311e6 0x23b21b1cdaf11f2 0x1cdc58882770336)) (q (w 0x12bc2a788391066 0x95c50e8be911c6 0x219c00085870a7a 0xd8c1e38101021a) (w 0x23ac328839f07be 0x10c47988f5061e 0x36bc47c80c911de 0x4de1e5813684af))) (q (q (w 0x9de2c081d31439 0x2187c9bb0001 0x8d40704363997a 0x95c47d40e18466) (w 0xe7e46d8a6e846b 0xf1e6638a271231 0x17921e5ce25092d 0x23ea1efc6371ffa)) (q (w 0x375a1f8c8f30086 0x1adc21e84471ef2 0x1b14206850709d6 0x114e2ee84c08807) (w 0x239444486f9057d 0x125e0df80d488db 0xc5c47c819f11dd 0x23941bb845d08b2)))) (q (q (q (w 0x23ec021825711e6 0x373a0cfc2f5019a 0x6fc236449f8242 0x1052236c8e51112) (w 0x1cc43978553139e 0x41bc0aa8cdb06f6 0x29a220ac1c5093e 0x934000810d0df2)) (q (w 0xf041d880cd0242 0x29741bb8098893f 0x23ac066849f10ce 0x6fc33a8866893f) (w 0x127e475849f038a 0x2392251c7d50001 0x105224fc49f046a 0x10c47981210762))) (q (q (w 0x127c06688e711f6 0x220ac23511ca 0x105443380ff033e 0x67e24f823508da) (w 0xddc086c10d0001 0x23ca20ac8e50df2 0x23e438386510086 0x95c22c88e488db)) (q (w 0x12965b38000893f 0x14cc472449f893e 0x31a2260c55904ae 0x4a427cc8e30d9e) (w 0x1b6a281c257022e 0xf3c35082f7054e 0xc5c1b9854f131a 0x2a5c59089cd0f12))))) (q (q (q (q (w 0xddc398872f0e6a 0x45c27c42a783be 0x95c4728e471eee 0x156426d80010d86) (w 0x13e607f800086e7 0x352a29bc45914b9 0x239444481d90ab2 0x407f86f904ae)) (q (w 0x239429b855916f2 0x385207fc0cd04ae 0x239474683a90b0e 0x13044758257082a) (w 0x2c8207fc0ff10ce 0x76639882a70aba 0xa9e25786390f1d 0x1b72182c3050001))) (q (q (w 0x1b0450884c18d66 0x130428545378002 0x2814584459b8d82 0x412b88e50312) (w 0x1a0c4c37311d6 0x160c0e6851d083e 0x1c2a5859a800f 0x23ac0c488670a06)) (q (w 0x239c00086c306e6 0x95c472804311e6 0x23b412b88e508b2 0x1b5a003c0ff093e) (w 0x206400040ff8392 0x3fe07f88f28313 0x64a1b9c82b0dd9 0x64e2b183730e7e)))) (q (q (q (w 0x210dc21b0001 0xc9c00043238646 0xc961928000864f 0x21c3c3870001) (w 0x41c000438d871a 0xca61948000820f 0x442190c3210001 0x4240004111861a)) (q (w 0x45618681148213 0x207bc0f70001 0x3ec00040f381e6 0x40e081800081f7) (w 0x2087c10f0001 0x1b2400045038d86 0x168e36380008b37 0x2110c2210001))) (q (q (w 0xc0c00043018602 0xe2e1c580008607 0x2111c2230001 0xc3411542298452) (w 0x8be186822e8457 0x22d4cb890001 0xe4c00045bd9952 0x175659580008727)) (q (w 0x22facc510001 0x2e7400045f998b2 0x184e59f80008bf7 0x2312cc230001) (w 0x315c000463798a6 0x198662080008c83 0x2334cd250001 0x2a2400046719522)))))) (q (q (q (q (q (w 0x19d66b280008ce7 0x233dcc970001 0x3474000467f9b7e 0x1a1672580008d03) (w 0x234ace310001 0x3a4c00046ad9c32 0x1b0e70480008d7f 0x2363ca710001)) (q (w 0x1c7c00041a18342 0x1b2e1868e4e8d93 0x236bcd6f0001 0x21bc00043eb87d6) (w 0x1c7e50080008db7 0x2062c0c50001 0x3634000474d9b22 0x1d766a880008e9f))) (q (q (w 0x23b4c9570001 0x234c000477f9ed6 0x1e5e66080008f1f 0x3e1a3cccf5d0001) (w 0x2a8c00047a7861a 0x1f5665980008f6b 0x3e4a3fbcd890001 0x3e940004815861a)) (q (w 0x1d063a08000902f 0x240ccfed0001 0x33a4000481d94f2 0x21966f3800090bb) (w 0x2045c08b0001 0x229c000486f978a 0x22a61868e60914f 0x3f82460d0290001)))) (q (q (q (w 0x416c00048c5861a 0x2356764800091a7 0x246bcbff0001 0x35fc00048db9bca) (w 0x23f653d800091ef 0x23a4c30d0e91 0xc343ef490998d2 0x10d621a80008fbf)) (q (w 0x2488c30d13f5 0x2f6c00049199db6 0x31e0638000928f 0x23c9c30d0f25) (w 0x257400049539b92 0x241e483800092af 0x20aec15d0001 0x39bc000495d968e))) (q (q (w 0x14be297800092bf 0x24b9ca370001 0xf4000440b8816 0x21164228000807b) (w 0x2186c30d13cd 0x29f4000498d94ae 0x8261048000932f 0x22d3c5a70001)) (q (w 0x16dc294400199c6 0x25ba4d2c6ab0d4a 0x26124d7c9770086 0x29dc11a49b397f2) (w 0x172c3288bbc9377 0x15b42ba80ae937b 0x27f435b8b1a9397 0x27be25c8f8293cf))))) (q (q (q (q (w 0x1bbc10783670651 0xc0c1c583288ddf 0x27ee0f688a493e3 0x171a29fc53f02fd) (w 0x36cc58f8c1b1862 0x158c6cc89769403 0x30dc376899b0a96 0x283632085f0940b)) (q (w 0x1fa2508c36d1631 0xa9a513c37f0426 0xbd456c42a78aba 0x157c6e18ade9463) (w 0x28fe7208f94946f 0x36a233fc1f30cfd 0xb41fb4a4593ae 0x13ac343843d1222))) (q (q (w 0x22bc20682971d22 0x3c3c4a14297919a 0x23ea343c4e7080e 0x268c3138acd134e) (w 0x3c3c6cc83811336 0x2c273840711aa 0x10ac78b8579002e 0x229448686d5175a)) (q (w 0x139c2038f0f153e 0x259c83288a4934f 0x295e64784e71a6e 0x29767918c0513dd) (w 0x106c50287ed118d 0x23ea3f6c42b1346 0x266c3f68acd05fe 0x295c36b83811b32)))) (q (q (q (w 0x323c2738d3712ce 0x3c8c2678a5c85ff 0x34dc36a896705fe 0x2d3a17fcc8f09ce) (w 0xbfe17f8017134e 0xddc3f6ce3b1105 0x24343438f0f01ea 0x3c5c5a78579080e)) (q (w 0xbfc273801711a6 0x12143189010934f 0x259c79080331106 0x24343438f0f11aa) (w 0x139c69b84c3080e 0x170a242c9a705fe 0x133c26881f70e0e 0x14242cb802d088e))) (q (q (w 0x4194790840f001e 0x139c36a8e1d1c42 0x2fc217fc48505fe 0x89c4b384858d82) (w 0x269c2738d3705fe 0x38fc33680ae85ff 0x234478989a28d0f 0x1112468ce250b2e)) (q (w 0x142c05d880f1c16 0x38742128f230d4a 0x14b425c85991806 0x234434344b989ce) (w 0x3c3c4d144b98972 0x1a1e27384b9080e 0x2ec21f804d044d 0x3bac691842b14ba)))))))) (q (q (q (q (q (q (w 0x243451e86a50d0e 0x139c25c84c3080e 0x10b46c28df28973 0x3d47e483f68d0f) (w 0x113a468c14d1e42 0x53479080f51f92 0xbd44ac8a0a934f 0x24b451f8959914a)) (q (w 0x235478782ff1106 0x28f43528687134e 0x2434261840709ce 0x1eec05d81468987) (w 0x5c6aa80188d0f 0x2314088852d0a4e 0x139c35286af1c3e 0x10b4032490d8986))) (q (q (w 0x1c0c0fb8967134f 0x133c2428a190b82 0x121646986d70af2 0x26b41d8882d05c5) (w 0x834789899b125a 0x139c46a83fd090a 0x15e425c82ff1b32 0x24444868686890b)) (q (w 0x121617f8579090a 0x51c7cd872d0a55 0x1522343ce1d0302 0x14b40bd845f0b2e) (w 0x1a1c357814707ea 0x14b4630801482f7 0x269c0fb445f885a 0x133c50c85c10e06)))) (q (q (q (w 0x170c26881f68daf 0x266a0fbc7070b7e 0x1b5c0fb8acd025a 0x5ec22f8523009a) (w 0x1a943668e1f0a0e 0xbfc6cc84e70d0e 0x5ee24284c30972 0x642cb890d1c6d)) (q (w 0x4446980bb0a5a 0x110a0bdc17b0986 0x23441fa8df302be 0x3c8426184e70302) (w 0x57e0a68fc901ea 0x141c1fa813f08bd 0x3d47e4815f0d4a 0x130c273814d1e42))) (q (q (w 0x24b415989ac82bf 0x5ec25186cd1106 0x324c17f84b902be 0x130c216845f009a) (w 0x3e472086cd12ce 0x3e4343815f02f6 0xbfc273815f02f6 0x1e7c4b3415f8986)) (q (w 0x1a940c08509081e 0x130c273815f0a16 0x38dc061854882f7 0x38740bd80190b2e) (w 0x57c28586a50d4e 0x24b20afc4e70986 0x324a0bdc88312b2 0x1de439a815100b6))))) (q (q (q (q (w 0x1bec158816e8303 0x18f405b81b3036e 0x17a205bc3b10c7e 0x6ce4eb87e50dde) (w 0x3cd205bc0b70f45 0x20e40c080b705f6 0x144c3bc877b0e86 0x26a42968117090e)) (q (w 0x18fc1d881bb0b96 0x163429c40b78c7a 0xbec119816f14de 0x2dc19d87110d42) (w 0x13cc0d9863f0c7a 0x5ec8128487000a 0x45c809850d07fa 0x152c697859909ce))) (q (q (w 0x229409d88831352 0x399c4cd85cb0ae2 0x24b429683b10176 0x2d3c2b480190506) (w 0x2de00b815f0ade 0x2dc3988bc11925 0x22940dd81171a5e 0x14b409d88830ae2)) (q (w 0x15bc2b480190506 0x381205bc01702be 0x24ec46d870305d6 0x1a541b3829d1796) (w 0x21ec0dd83b1078e 0x152c05b889d124a 0x2d3c008800b0ae2 0x399c09d90251806)))) (q (q (q (w 0x34bc2cc90130a1a 0x6429680bb002e 0x139c0af856f0ad2 0x26b414782e28023) (w 0xff400889a31336 0x2ec8098e670a1a 0xa0c29685991806 0x139c00b80191a5e)) (q (w 0x57c2b785690a96 0x1d7c1ef902c8023 0x27cc3f38805137a 0x207c41288271572) (w 0x172c30f8af509fa 0x10346be40b78ca2 0x24b44d680b71336 0x404c24385131352))) (q (q (w 0x10fc7058c3e816f 0x2b344a0416f8a0a 0x1b5405b89a282f7 0x16646018e1d0d62) (w 0x8340578d2f0506 0x15bc2b4854b09ce 0x13422240b782be 0x2dc2678011028e)) (q (w 0x387436a84250a5a 0x280c22a404d89ce 0x109480984e702de 0x1340a684331f92) (w 0x133c008815f0b32 0x3c58a404d816e 0x133c02680151176 0x15a42b78011016e)))))) (q (q (q (w 0x3fcc4b4401182be 0xb8c03f81fc809b 0x2ae43f388eb141e 0x282440f88250952) (w 0x187c2fb8c4b15ea 0x2fc205bc9750c66 0xc1434341478a06 0x277a0afc6b50d76)) (q (w 0x199c689416f8186 0x1a9435a83268303 0x7de1c08c6c8367 0x17aa0feceef02c1) (w 0x63a141c4090c86 0x8aa0c7c2f506ea 0x1ecc6de80390536 0xa3e35886b3025e))) (q (q (w 0x111a14ec2230bdd 0x31fc40342b1a016 0x23b40a6802a85ff 0x1564299433b930a) (w 0x2c24219c969078f 0x117e4c2833b12f2 0xcec4bc85331269 0x419c2ac8968890b)) (q (w 0x1acc3528979090a 0x116449a833b08be 0x117e49a833b12f2 0x28da239c4730831) (w 0x2c244c244858382 0x90f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9003002017000365203508),(1,8043739796118229385349),(2,1491011),(3,16711483489),(7,119860593524869),(8,15101255893),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,7221231096757792477544315527307269),(19,3689691126248151072774),(21,136904298536984),(24,9003024534995280830617),(27,16711950505),(29,11806425149670160597009),(30,66498779134963013769019444),(31,1080989815992909957),(33,2040039),(34,77380144812914873328042183),(37,32039153918684608376176679),(38,117661971939383),(42,9445602263832808628369),(48,136903426121792),(50,132504439890055),(56,7674638256169058181253),(58,950348592085876873),(69,6235706646177697013812),(71,34156213151735781605679149),(73,1013422626637553797),(74,69218567184781239748165789),(76,2398346975800010735636),(78,571691990604895075436296667885347641917457),(80,16040190086),(84,1121514518004293785),(87,131956026753228),(91,72543371285472377947521108),(94,6235476935654773530676),(98,8265100717856723771444),(99,127008962437172),(100,16711950529),(101,7748474768760792842387),(103,3568500366793346693032449944603238202729480198),(106,3911002507842330820637),(108,11363649242107861958661),(112,17614360242809067532637432951517421589),(117,508942495712190484),(118,29319550471423356597141528),(119,1121528813736173783),(121,84122639949876),(123,86321663205428),(125,117107988783156),(127,8486258940770561425425),(129,84122639835188),(131,117108257234996),(132,86321663090740),(134,117108525670452),(135,117107988668468),(136,5756068780064155664437),(137,7822243731756700311687),(138,7822122130718134927413),(141,1396149973036507155),(142,3468379728164182761491),(146,3456759802610970293228846808983953707041439748),(147,1531277205459083332),(150,612551678642397278),(151,135805055565988),(153,508960090045980692),(155,279806489213199925879352508482),(163,1121528813467656244),(164,963853893275656326),(174,9187347844051558932532),(175,68010010372108977739857972),(177,12987016787981905371153),(183,61964717119177838510112915),(187,8080498149338322731155),(188,136902150922352),(189,16107044928),(190,77379554359460933263442077),(192,1080990919531618510),(193,121508518387858),(195,4169419072053170143261),(196,1121499673590276148),(197,2150145892881844370974055009206316),(199,19647332212729982784610326),(201,3136216726102398369804),(202,9003092097790079901892),(203,8486466161333767291013),(204,2398355982999265476630),(205,6937277362911205783909408464011289),(207,11275509815),(208,8117436673482284015668),(209,7564052382712339865754),(211,1108003719927685270),(213,1261060126694121492),(215,792354167407083650600694890521),(216,7181353014),(217,135800693096500),(234,1441214007527841809),(236,382494994779407358908464291239632392364052),(251,208912913965085),(254,74959304481359860092436614),(255,761196308224704645),(256,127008022667411),(257,18777495630921868630926595029641601063),(258,197369921331294),(260,1085494519158644788),(261,117108928356404),(262,1966243),(267,1315079681447600132),(268,1035927981732978822),(269,95119098552372),(272,92919806599220),(273,125905424130100),(275,131951194325124),(276,125905155432500),(277,774711505958502453),(278,1026915284316102788),(279,1026915284114505781),(282,1581224),(283,1324087980348203014),(284,15237402456538739040278),(291,1040455773166428295),(292,16712122420),(293,594281042255989469686505963633),(294,292764215905878038),(295,16711688304),(296,106115556941876),(297,1099002018432000147),(299,16711688360),(303,508962289740382233),(309,1806001728584532012),(310,77380144821933068907086028),(311,11806425149670160539665),(313,292766415063351318),(314,508963389520183344),(315,4058720595963329880089),(316,4058720593213074628633),(317,4169428084752130940953),(318,508963389520199740),(319,102266259734690),(321,1099010815599329485),(323,436884901674262553),(327,75264745994024504454873141),(329,34156065577783193741475905),(331,567044548187584237018620821557),(334,1062975419295539252),(335,130302598029444),(339,508960089374687264),(344,1085487370118168709),(345,508963386433118233),(346,105016045478050),(347,69288301455047769355612546311119028268),(348,1035932929870848134),(349,87971199090833),(351,3136239259495442939933),(352,508962289740382263),(357,1441187617906565137),(360,15089724909611687182352),(363,4169419077553345962016),(365,77378373722796522057474193),(369,1603343596663906372),(370,1153054009516892333),(371,8892109854234201129096),(376,4169428084752600760400),(382,1396163717401862163),(383,963870386554085509),(384,12282388532),(385,12550823988),(386,12013690932),(389,609140252142318315476731732115),(390,8449568144848514482229),(391,1080982118807576628),(392,67706929840003439371952148),(393,136905372270688),(394,72544072572557129944342660),(399,68010231742054406217244806),(400,103365100077108),(401,1098981675118133300),(402,1098981675118002228),(403,1098976176620339252),(404,9002857882567748780084),(405,16711606324),(408,8438495061204280295303905735229444),(409,50581897445408),(410,1022571721747150195295640870967),(411,548888),(412,1396149973036736550),(413,123709420675158),(417,1540314091997552725),(418,104465886920854),(422,436896997979660308),(425,1396149423549374486),(426,262462330902642123870004674578),(427,15237289861050295312410),(430,495443792129032224),(431,860284847150874779),(432,1040449723704950919),(433,1098981675117879348),(436,19647332230744382502076436),(437,1013431976714281105),(441,28991782972),(444,1387141674538803220),(450,262462633392378466706752110620),(451,106115557187636),(452,869298643609600157),(453,103916399468596),(454,106115557072948),(455,508963389252010016),(456,227806659927586938473215590408),(457,851275997957562420),(458,18777495598732707710884520403124232238),(459,633890286998186452819060686998),(461,486421748796268564),(463,567608602201826483319018039991449652920346),(474,869299743725289634),(476,1711561378957606989),(478,1035950524204638342),(479,12819284141),(481,1616854395546017857),(482,436896998315573313),(483,6510256193),(485,1040455223410737285),(491,51680737927193),(492,85771571437601),(495,911231467481445198121057140781),(501,1031424931324395572),(503,262474421489161483201370275844),(504,1376358),(505,130307430523052),(506,887298196832829572),(507,896305396087570564),(508,950348591616016516),(509,124804368744580),(513,1031445275242791080),(514,130857387671767),(517,7822090597270244720668),(522,959372285021691965),(523,8449599694786327117957),(524,1026937276964839556),(528,1468220762757849094),(529,32040297760945562395926534),(537,963886875000094785),(538,1080950232232017972),(539,1035945575865442438),(549,15053020595190753755202),(551,923326993851793540),(552,391848905400557593),(553,4949465080691697556895341562986641),(554,932334193106534532),(556,6510092341),(557,986377388634980484),(558,508963387104223285),(559,117660630327382),(561,1010273924179175291839989817410),(563,115758115607833857006813206),(566,1157557058515828847),(567,703177750449056501326776868884),(569,596756620582851302725189484676),(574,108202919603130169624551471),(577,15906668685),(578,436900846270586909),(579,135254293258326),(584,508963387104264217),(587,477417298320597021),(589,1035927981531652233),(591,136903627440225),(593,1013428127953821748),(594,16711868468),(595,999917328870596761),(603,277330608654923736974124138512),(606,127007485730952),(608,16712106195),(611,486435494503358489),(614,72845344589573134576918664),(623,188022595969049),(625,1540282755445891091),(626,14757800630218742456338),(632,3579091736499086082068),(635,100065759912069),(636,86321931657268),(638,4058752127208975163439),(641,16712114228),(644,120960574849172),(647,1031445275242373267),(648,1396149973036736534),(653,486418999882784793),(654,29319919527919614054105110),(658,1711537186748645421),(659,122060220711062),(662,123709488226454),(663,72845676707532602547552308),(665,6510313537),(667,1121517267789750324),(668,15385007946422381330458),(670,53330005368857),(671,121508518396059),(672,1085494519158989007),(673,1720437186975506519),(674,75263823593770421912248452),(675,391859900382593053),(678,1062184593820167800035664404501),(680,3579078225696647258134),(701,64685353205765261402497049),(703,136905305358433),(717,16443416628),(718,14967029965),(721,16443547700),(723,8855405535413878857780),(724,1098981675453677620),(732,7822284231713457963033),(733,68915486841840082688155701),(734,1121499673590530100),(740,53332488413213),(742,218259904036963),(744,15436906723),(746,1121496923536261172),(747,391859901187727385),(748,500914421643819640010615308132436888911916),(749,15385327713541937750117),(750,1098998719897116820),(752,508963387104206873),(753,279807698323500494243930701892),(755,124830114095222513684111382),(759,129757741613220),(761,210010882039847),(762,959382182505422900),(764,968391031027605556),(765,1098976177224319028),(773,3837386685925652897799),(774,8264902537481343279200),(776,3136239259495443111965),(777,73751559406502079957729332),(779,130857387475110),(781,1108012517094457479),(782,123708212650120),(784,3800466176181140906009),(786,9002812836675132104756),(787,508963389520461884),(788,959372834039341206),(789,1121499673254854708),(790,436896996771946521),(791,423386198091161625),(794,4169428083102863474758),(795,124807187562548),(800,124805576818740),(802,1085493417432424612),(803,103363288014900),(804,1026937277233332422),(805,131957301805228),(806,130307430383788),(809,108203030288100962368938063),(810,108203030288100962167349295),(815,2271904725501417417617634327117868),(816,963868736682508340),(819,1080995317578129614),(820,968378385771446324),(821,131407076245678),(823,4169401057656674099225),(824,1098981675453546548),(825,7859114711802325475380),(826,959348643239198748),(829,1121500773101920308),(830,4169356009564094595089),(831,1013416029299187764),(832,990910129816969268),(833,1008885487811174433),(834,1031427680103465012),(836,8892371099301170520241),(842,9002898420460879396916),(846,886439425257561279649062641747),(847,508962289539055671),(849,235302065684530),(854,77378373745313420347080756),(862,5704687645),(863,968358592548855860),(865,1031422181739896884),(867,140754200223796),(868,959351393092788276),(869,8449559153043764707381),(877,990910129816936500),(879,2097401),(880,981900731069595794),(881,74357940935341591244529842),(882,153825576576400222498286110740082319523879),(892,105564391833661),(903,1540282755446136851),(904,170427993604121),(905,1769950938648330244),(906,1787965337157812228),(907,436900844592865309),(908,1751958533056086060),(909,1823994134176776196),(910,1842008532686258180),(911,135802303709236),(912,1878051627853185044),(913,414377898989232148),(914,3547445),(915,9187469458837173674137),(916,8264848494286016135264),(917,436896996973273141),(921,15532775520806256164884),(922,3514649),(923,3547417),(925,3318043),(926,508963389520265281),(927,3547421),(928,72846082535909921343668276),(930,3547423),(932,208920095055925),(933,3252519),(934,968361891083739188),(935,720660062750679092),(936,11252991316006586122306),(937,1783483730447679532),(938,262470492258846274375257702404),(939,1819512527466643500),(940,1842030525603495980),(942,7859209280796557885492),(943,210014103363639),(944,14499618272979467206722),(945,14794766178158820032578),(947,215419702752330945951726510088),(948,959367337286344756),(949,3579091736499086163988),(950,34714655873825390212848789667860976259143553163308),(951,262471398990104467996261335084),(952,963875883843239997),(954,3137847),(955,74356280534697629862477956),(957,3547447),(958,14942340130748496445506),(959,135802303840308),(960,4169419059958877970480),(963,119697676144776449953742892),(965,3547457),(966,279805582445025718964826243137),(967,1031424930250530868),(968,32040223973969267557703684),(969,69218862436280205311025205),(970,3252551),(971,68916889154713392757547060),(972,9076897063189559279668),(973,508962288934993997),(974,436896998315532343),(975,1121517267924459668),(976,14610298737421724516418),(977,229254751731762),(978,231453774987314),(979,8264825944947502260245),(980,765080193649506005272215650348),(982,80273342496881),(984,18740379517029239962648584),(986,74356059200793092361044020),(987,3514709),(989,1108007568553975958),(991,208914793013293),(992,26296350433634148407255060),(993,92919471218836),(995,92368775725188),(996,2150173130585465956269840052797468),(998,116558702321757),(1001,53332622712861),(1002,8449478078354129362996),(1003,3514721),(1004,954843394345042004),(1006,864771401797632064),(1007,73752555629771147411775541),(1008,963850593599782998),(1010,3416421),(1011,3449189),(1012,508963389520183332),(1013,1040449725516931225),(1014,1116976276780359740),(1016,3449191),(1017,3481959),(1018,1616809860089954324),(1019,8449478073406662443060),(1020,20871626814),(1021,819735405523927094),(1022,1589788262325731336),(1025,279807698323500495343442067494),(1026,3481969),(1027,87971199107205),(1028,15237433991081509568537),(1029,3023129),(1030,227055728476210),(1031,1035908187637710950),(1032,684627416702812184),(1033,1008886589873487968),(1034,8855121764102300934165),(1035,1031427681043161140),(1036,6420205617060791918644),(1037,1080982120351137945),(1038,1098981673708707892),(1040,14056927951404959334448),(1041,51177427936563469212387987540404125700),(1047,125908377272456),(1055,1080986520948162764),(1056,1085493419378909320),(1058,1121499671577124916),(1061,208914793111597),(1062,1035945575193837702),(1069,4169428067158266970160),(1070,125909249073204),(1073,193520556802073),(1074,959370086669557812),(1076,53330340741149),(1079,125908376657972),(1080,136354073264332),(1087,12618009843414642122777),(1090,851233662061699104),(1091,1085493419378278533),(1093,869298643609600052),(1097,6752237998240103989380),(1104,210013633912911),(1107,532373459644927459483718492212),(1108,75264081897717704300724277),(1109,34156065577783193875439669),(1110,633898146381262183639578845353),(1111,125908847075538),(1112,69823399128566813185818756),(1113,1040449725718257799),(1115,131957301805245),(1116,1116993323170717828),(1118,63140621979495804942315924278577897518),(1119,968374537145360519),(1120,1121528813467394100),(1121,15053034108739421585474),(1122,5756068781163868618805),(1123,1612350795918647366),(1125,968382783818088601),(1126,125909182669013),(1127,175926222905361),(1130,990909030104334388),(1131,1121520016703365172),(1132,169880251179037),(1134,1026937276561793160),(1136,1121517267790217364),(1140,47834460512309),(1147,117111142899764),(1150,117110606028852),(1151,240186664156296377263158665238),(1152,436896998315261972),(1153,1724912745834758166),(1154,63472847843850045757980224514203009068),(1155,959367336950964276),(1156,74357940782199408342237236),(1157,53330005368861),(1159,846784538363160590171068751897),(1160,702645114753835061),(1161,32040113279997874037760032),(1162,1080981019094589574),(1164,8449455543861774262324),(1165,5838921781),(1172,1010265461698437987236072407072),(1176,53330676531229),(1183,15089828501747556081668),(1187,1031441424602669108),(1189,436878303329230873),(1191,1396163717603188789),(1192,436899746758975520),(1193,846766900167876660),(1195,9002835359620735737908),(1197,208914457518133),(1198,1121531563320287284),(1199,7895895596213285339188),(1201,123160135065756),(1203,136349240836228),(1209,9002970478055991173172),(1216,262460819450183652363227676676),(1222,968366838886064180),(1226,436900844458450961),(1227,8449478073406662582324),(1231,1585320401456832537),(1234,9482729959504903151766),(1237,208912914063389),(1239,14227914836),(1240,3579082729299831693367),(1241,136353804632149),(1242,25636356151),(1243,1540282755446382614),(1244,6383316631413488566420),(1245,132506252222617),(1247,28412966809682178847457300),(1248,64685353205766360914108441),(1249,436896997308571656),(1250,1540284404713701401),(1251,11363577191111498047513),(1252,11363577188362450542617),(1253,1080985420899664029),(1254,3383639),(1255,3383607),(1256,495449840583925815),(1257,382836208453287961),(1258,25636380727),(1259,3416445),(1260,3121505),(1261,486442092378947616),(1262,454916894987231264),(1264,26297162157928485549711380),(1265,210014305050686),(1266,12544222866020157857817),(1267,73753330465089186589868180),(1268,423372453524684838),(1269,23019110462),(1270,1540282755446104086),(1271,131956496613585),(1272,9002853371271070253108),(1273,3383679),(1274,3137917),(1275,423385098378190877),(1276,50583373856828),(1277,1117016415599337500),(1278,125908377288852),(1279,5839167543),(1280,9445849982156366151837),(1283,9076883578784056729766),(1285,1387137825643929625),(1286,9003042540048075620404),(1287,13208364209916567396422),(1288,1842030526073380910),(1289,9445818456955887550617),(1290,3615931166605422510100),(1291,486424498045157408),(1292,1153054010859307228),(1293,3579082729298489475127),(1294,495449291633688608),(1295,4169428084752600662048),(1296,140754200477909),(1297,3121461),(1298,15348127970173423058976),(1299,508963389520125997),(1300,17181360182),(1301,3416405),(1302,8855157815443536887940),(1303,29319919527919614859722784),(1304,436879403981709337),(1305,127008962699430),(1306,34154552760099022364385300),(1307,3579091732648647983133),(1308,28723347516),(1309,3449173),(1310,1099002018432434381),(1311,9150575969586484781190),(1312,1031448024155627655),(1313,210013029670967),(1314,229255422681141),(1315,3468280653921726627872),(1316,47833118277664),(1317,495431697299800096),(1318,4169459613248996737062),(1319,1400655222267109405),(1320,1819512527936544812),(1321,114363102429319),(1322,869296994006646920),(1324,9445818439364976648352),(1325,11363577185613537116185),(1327,14130714927699797540944),(1329,6715303975492518330420),(1330,16712106167),(1331,1116976830227316788),(1332,19647332235236435579551764),(1333,468429893161066573),(1334,47834460594205),(1335,262470492037476332793191841836),(1337,436896998315532341),(1338,140754200207543),(1343,968383332164452484),(1345,227807264501402406704774324244),(1346,117108257243269),(1347,136903627292807),(1349,1107989974219931795),(1350,86321931526177),(1351,1720437186975481918),(1353,13758939272),(1354,105015844151461),(1355,3416373),(1356,18135842874288826065534996),(1357,193521630584849),(1359,117111746961555),(1362,860288146155643045),(1363,508963389520445520),(1366,1121512867729973332),(1367,1878054926522163219),(1368,1085473624411111560),(1369,725165861937872960),(1370,1335449),(1371,8301994186211859808392),(1372,3383655),(1373,116010759012502),(1375,33853833920188962826453008),(1376,1080982120351064196),(1378,8892402623948336406704),(1379,1153054011597365424),(1380,382851052867166237),(1382,16107708528),(1383,85837312131222542831747084),(1385,1085473624411127944),(1388,436878304268754969),(1390,20737392700),(1391,208913719271453),(1392,117111746961556),(1393,720660063086346385),(1394,34155954870289456265691158),(1395,106389641527148872808505361),(1396,87971199107217),(1397,59379936641084),(1398,3121463),(1400,1153045214363517088),(1401,16644120592),(1402,208914793406556),(1404,2398346975799809458208),(1405,50581897216029),(1406,720662262310830213),(1407,2398355982999265525792),(1409,125909249728676),(1412,16712122581),(1415,11806425167262682431505),(1416,3449175),(1417,1540284404982276118),(1419,77379554359468629844836509),(1421,9003092097790079762628),(1422,1080994216388403336),(1423,1117016417478754461),(1424,27985150012),(1425,436900847075950624),(1426,436899746759016480),(1427,1387141674270367780),(1428,1035927976699158551),(1430,12987016787982039588881),(1431,1441187618577842208),(1432,23690199102),(1433,1031445275242373253),(1435,33248928320056223494045713),(1436,104465886683271),(1437,29319919505397767626555414),(1438,3514711),(1441,15827743311141397766173),(1442,53332153114649),(1444,68010010390135471145762948),(1445,1013427027099984005),(1446,8892344059559316570269),(1447,8302003219251651166355),(1448,140754200477925),(1450,1153045214430625887),(1451,2398355981899552555040),(1452,19647332235247982129446932),(1453,53332622614557),(1454,12544200349122673680409),(1455,9445818464106672947404),(1456,9003002016996808245361),(1460,1031441426616467592),(1461,9003042556543501910152),(1462,12987016787982039916561),(1463,136349240860804),(1464,1121517267924459716),(1466,4169428086951623835713),(1467,73752924623181824370901077),(1468,414377899324776468),(1469,414377899324776473),(1470,4169450606599632306224),(1471,1085498366040080493),(1474,16712122597),(1475,1531305793096949828),(1478,132506520756388),(1479,8523395679379461947524),(1480,9076879075184429613254),(1481,25503309916),(1482,3394583748519789887508),(1483,486439342995816468),(1485,5497521582871182499893),(1487,11363577184513824161817),(1488,227055459901495),(1490,864776896871931929),(1492,210014305050721),(1494,1108003719121903763),(1495,959372834509135924),(1496,7674638256168789745806),(1497,9003092097790079803588),(1498,19647258394216945212899348),(1499,1396151622304055321),(1500,3579082729299630407712),(1501,17614299400537759427590288122937810964),(1503,959372835784204340),(1505,1098995421160382485),(1508,19647258394216945212899336),(1509,414366903872970784),(1511,1121531010141839510),(1513,13208337187768711503919),(1514,120960574455877),(1515,11363685274753373151252),(1518,1441187618107924505),(1519,4169459613798282952752),(1520,25636298817),(1522,3579060210200840953881),(1523,1531271707766267929),(1524,210014305050718),(1525,73753330465096332945629348),(1526,7933050311282242281606),(1527,2292187139941325809354706210111532),(1528,1121530463808921815),(1530,12886466733),(1532,136351656370261),(1534,1121530462735098049),(1536,23958749244),(1540,118210789040275),(1541,1117010917370028164),(1542,3468402264857574031380),(1543,382851052330000409),(1544,15237452002731776991271),(1547,33551491928950896100589612),(1548,729663413110751364),(1550,91819959591047),(1551,508963389520183334),(1554,25636298807),(1555,34156213174254881670037540),(1556,77378373722804218773110941),(1561,87971467567237),(1562,487302628465918862921509093492559708536876),(1563,208914793406524),(1564,129757741613093),(1566,16712081633),(1569,1040435979809603759),(1570,8486457093106046279701),(1573,1080990368634101844),(1574,1035945576267300947),(1578,15237433991081509568534),(1581,1153054011731746992),(1582,1121512867729408024),(1583,386578382959305069783817540949021120692241),(1585,132504910069896),(1586,47834460299289),(1587,72543371280973725853818933),(1589,50583373881404),(1591,105565801275548),(1592,193520556703769),(1593,1108016912255041711),(1594,132506654990502),(1596,13208364209916567396390),(1597,132505447014536),(1600,881447464110555515214675484723),(1601,34155954825241364089143328),(1602,1720475674110771294),(1603,391848905736060960),(1605,1107986125593821247),(1606,47834259267606),(1608,436900844458450969),(1609,132506252263560),(1610,391859900852183065),(1612,4169428086951623770150),(1613,1153045214429700129),(1614,1531270608053510173),(1615,1121528812594167872),(1616,9002970490149880799365),(1617,819740898450972726),(1618,1035913683047817277),(1619,125355601207437),(1621,9076667379610442653865),(1622,140754200223957),(1623,23019094076),(1624,16711868629),(1626,1116992768985178165),(1627,8265109703064537825376),(1628,1720563079983022159),(1629,72845455269985343655870496),(1631,12986944723789992697881),(1634,15384967400829514850324),(1636,136349710696585),(1637,436899197338763296),(1638,123314603042287727034376258),(1641,1008892084881170517),(1642,391859901187727380),(1643,27716730942),(1644,436900847075967008),(1646,1026918033095172228),(1648,936862535100989575),(1650,32945590051500394952376348),(1653,25636356155),(1655,64985740238497216365363254),(1656,132505044287624),(1657,14130629332913497522198),(1659,8855333459677899071624),(1660,25502244924),(1661,14020552433290116235324),(1662,25635987503),(1663,131957436039345),(1664,127008492937426),(1666,1396146124343336982),(1667,4237604390517326476888680223311675832863342596),(1668,32039153918684608174850087),(1669,13208337187768912715823),(1670,227056533905495),(1673,130857387729111),(1674,8449599695888791535749),(1675,1085476375001964680),(1676,131957436063921),(1677,154487893909536),(1679,232759023736076107084845989908),(1680,108312969494662),(1683,124825649627337670323806215),(1684,1085491219550183581),(1685,208913987764269),(1686,5497553122913793253398),(1687,981902929958592674),(1688,9445602263833748308143),(1689,25502916700),(1690,9150584977888808198276),(1691,118211594346631),(1696,127008492937429),(1697,127008023117960),(1698,136355616866513),(1701,53332488454176),(1702,1040432131183263807),(1703,46733606707229),(1705,1724912745834553363),(1707,1121528813466673185),(1709,1585320401457291296),(1710,436900846606204960),(1711,1040437629077045423),(1718,229253879316557),(1720,58488323989294119036182413722093928452),(1721,1026937276561686660),(1722,1945608371512672288),(1723,210014103412791),(1724,13960265861),(1725,1585320401323089945),(1728,29319919527918515347783700),(1729,436899747228778528),(1731,122060220588167),(1737,886461786031288140784654999584),(1738,1013416029299310728),(1739,1396151622304153622),(1740,125908847091925),(1742,508962289404796983),(1743,13208337187768711651407),(1745,869295345141883030),(1746,208923115626588),(1749,486435492557373469),(1750,486442092378431513),(1751,16712081601),(1752,3579060210201981804573),(1753,1153045214095073440),(1754,3579082729299831341076),(1755,34156176199688194714189870),(1757,210564060848188),(1758,1121513419298078868),(1760,29319919527919614859411478),(1761,14056855885013754445856),(1762,118209782268051),(1763,6509994013),(1765,436900845062627357),(1766,1112521064725446852),(1769,47189744013587044282383003896950980625),(1770,136349911621725),(1772,8449568166842706763911),(1773,122060220457095),(1774,968361891083649159),(1776,87971199090823),(1777,1531277205459083284),(1780,10330415388002196004872),(1782,756691059329900678),(1784,1099008066954502308),(1785,1108003720128938134),(1786,1098995421160874117),(1788,12544200348022960726041),(1789,9076879075184429351078),(1791,4169450606599632306256),(1793,8523422699328428482695),(1794,1153054011597529264),(1797,122060220211335),(1798,13134590746619634556964),(1800,436899197472735254),(1801,1121528813467713696),(1803,12617964804669589348377),(1805,1387141674270367764),(1806,1108009217821393103),(1807,1098999269653364869),(1808,1121517267790217349),(1809,47834259267609),(1810,127008694296791),(1811,47833118318617),(1812,436879402572398614),(1814,423374103261970464),(1815,1040435979809603750),(1817,1261055727976554521),(1820,1013396238090027156),(1821,51681409073177),(1824,120960574529669),(1825,382841706615406621),(1826,6715317457704769298486),(1828,4058576463180920496153),(1830,9445602263833949544608),(1832,7895909108658213396501),(1833,436896996973273113),(1834,8264843959344669401113),(1835,945817323322278858333910212652),(1836,11363577191111095369757),(1838,1585388575674605662),(1839,2150158270771006118243476835762205),(1841,92919001432212),(1842,62871263855893024783581320),(1843,125908511531156),(1844,127008962683044),(1845,129757741752484),(1846,9445854496203031314486),(1848,3579091739246523244569),(1850,132506252247176),(1851,1441187619047645216),(1852,170427993727001),(1853,125908376821907),(1854,508962289069072444),(1855,118208238657671),(1856,1031448024021835924),(1858,1878054926186635317),(1860,557140121105158535093331165341),(1861,262472003526792244406432153644),(1862,175926223011865),(1863,1441187618913443865),(1866,1098999269652930707),(1867,1121520014487715894),(1868,125908376780947),(1869,8117288054694580748349),(1870,46733606518813),(1871,100616052613255),(1872,16711983287),(1874,11363649248705133256724),(1875,130857387614374),(1877,208913987805229),(1878,262470492037476332793527459884),(1879,16711852215),(1880,136349642924065),(1882,209461327659033),(1884,108312164221061),(1885,968374535467376775),(1886,486442092378890272),(1888,495449291633631264),(1889,999917329071923353),(1890,136905774383158),(1891,229254684647484),(1893,123709689569415),(1896,208913383727149),(1897,1878051625705553965),(1898,569521334739154296395780898948),(1900,1585320401457225760),(1903,20871757886),(1906,210021687107687),(1909,1085494518890553540),(1910,210014103674967),(1911,1116979029519540358),(1913,123160269398222),(1914,53330676514848),(1916,7895967656007152246870),(1917,58337681351883070110957725),(1920,15503482966),(1921,1724914395572043808),(1922,53330676457501),(1923,1085498366040055973),(1925,702645111263600673),(1927,1121517267790217412),(1928,47834460594201),(1929,9187478468785342161058),(1930,56628540252207),(1931,122060220588179),(1934,9482639878712101863560),(1935,15089945617330784911409),(1938,11437373172956055117849),(1939,188022327492633),(1940,11363505130768278126597),(1942,208914457567291),(1943,87971199082632),(1944,1117016417478811854),(1945,508963389520199728),(1946,115456216144786130077171756),(1947,16711983319),(1951,9076667379610442629270),(1952,959354691828908165),(1954,756683909819277361),(1955,968391028141875336),(1957,106114214813849),(1958,3579060199205053530137),(1960,175926222913561),(1962,2251609936497299083896645445173292),(1963,1013428127551381666),(1967,2211017883516157902312198535028742),(1968,869283249036984348),(1970,436895897461628953),(1972,208914457780309),(1975,1035947774888738918),(1978,959372834844680345),(1980,1031448574247477381),(1981,2292174757820739162940198124306436),(1982,135252212474006),(1983,1711427238203236405),(1990,229260187680850),(1992,124825354434387696456769540),(1995,761196308224704657),(1997,1108009218089869462),(1999,1013398437112578076),(2001,8302034753244129132560),(2003,47834460569622),(2005,9187491975735597891741),(2006,959354692097482888),(2009,8265100695865148883040),(2011,210014304714799),(2014,188022595969046),(2016,8855396506223854534768),(2017,28412966877251568299933721),(2018,100616253898804),(2019,1116971878934913049),(2020,1335320),(2021,1116978479696093205),(2022,1085494519159070935),(2023,83018967064641),(2025,1013422629388877957),(2026,1085473624411127961),(2028,1116978475334017089),(2029,382851052665544724),(2034,7121298999746992775313),(2035,5571353610007513546817),(2036,227056735281214),(2041,712759),(2043,14094969859106625355823),(2044,6936846558568276579038940627583052),(2045,1873531533537984534),(2047,47833118375961),(2048,1720437186975457367),(2049,210014103650351),(2050,108202919607636519708975187),(2052,13960249479),(2053,132505782591621),(2054,12618036868861837647879),(2055,210013029621815),(2056,59377990410265),(2057,134705074331846),(2063,1261025489527685125),(2064,262472003526792244406902038574),(2065,968374535534575763),(2069,1013431426018992285),(2072,508963389251690525),(2074,15369674915),(2075,2150170653798176453410861072367660),(2077,210014305050679),(2080,176477925023799),(2081,106113140965521),(2082,136905305620672),(2083,136905305620545),(2084,68915856087475428927258678),(2085,74356059173766546995822742),(2086,995412629462950021),(2087,197369719693367),(2088,1387137824704405529),(2091,9003002017000365203609),(2094,1387137825576951828),(2096,8855446084306689687696),(2097,11806425149669824995345),(2098,123709353599109),(2100,4169428067158132711472),(2101,1720431688813174823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a425cc559026d 0x25f44a4897f090e 0x260c19d89790086 0x1b7c4c2845f0dfe) (w 0x121e4c28b8512f6 0x225a261c6df1309 0x3be44af80f11b96 0x14160b4816500ce)) (q (w 0x21440b681cb1c51 0xf541ed82e906ca 0x1f8460e826314aa 0x141408b807f1e5e) (w 0x130c2c383b105fe 0x1abc22f833b12f2 0x121c367891f0d6a 0x12cc4c14365930a))) (q (q (w 0x157c6e589510a5e 0x225c42885870762 0xd940dc81e503de 0x117c24386cf123e) (w 0x23b419d8979130a 0xd9618283248677 0x27f222fc4f902d5 0x1d441744878202)) (q (w 0x192a261ce7b206a 0x157c590450588ee 0x1264370450d8702 0x1b142f5844308ee) (w 0x1d427486b7081a 0x1d62618e7b206a 0x15bc7658ce1015d 0x1a4457840d119a)))) (q (q (q (w 0x1d46fa8e7b044e 0x161c24244c38d8a 0x2d444c888a5090b 0x7042c18a248a47) (w 0x14364c888a50a1a 0x2e14821870d0a45 0x126402b84d71b9a 0x39ec11384c30bea)) (q (w 0x103424386c51bea 0x1d445784750952 0x39ec11380690886 0x103403a86c51bea) (w 0x39ec1138069088e 0x1d43628df5081a 0x10f403483f68933 0x1fc45444d7888e))) (q (q (w 0xfdc4b383fb0886 0x10342fa8e7b206a 0x148e36280751bea 0x14be36f869104c5) (w 0x17d4297828f0db9 0x39ec3628df509ae 0x110c02c8075206a 0x1434206849900d2)) (q (w 0x1a4221842d0676 0x152c24385f50a46 0x135c26788af0952 0x39ec36280751bea) (w 0x1d624c9035081a 0x74c243c3811b05 0x220c4c888a5130a 0x1b142f5868b0dbe))))) (q (q (q (q (w 0x126620684cf00ea 0x229442f85811329 0x135e269868b1442 0x24b40e983810ecd) (w 0x2e141a58883114a 0x135c735820f04aa 0x261226bc05b00ea 0x2482286c6c50dba)) (q (w 0xe040e789371796 0x214c43b8daf14ca 0x143426b89911132 0x134c26780750d8a) (w 0x2fc29384990d62 0xb40888081118a 0x15dc274853b13fa 0x10f423a84cf09a6))) (q (q (w 0x152c03a840d0886 0x11d638188ac817f 0x7d44fe802d0101 0xef423a85c50f26) (w 0x21042678075081a 0x1e4c4fe40818e06 0x7d62068077005a 0x22940e98587146d)) (q (w 0x1a2c65688831322 0xe422385ef0952 0x399c03a840d005a 0x28c449643bd8022) (w 0x3c5c4418991114a 0x40d41de83f70a8a 0xef60088e6700ea 0x15dc5c6820f1295)))) (q (q (q (w 0x22944c880110a76 0xef429086dd1106 0x2fc03a86c50022 0x20ac3188f7e877b) (w 0x414412c87250d2e 0x20478389430456 0x10ec0fa89630942 0x152c206884d086e)) (q (w 0x1d444183bd017e 0x360a115c20f114a 0x109c798899103a6 0x2fc2a583810456) (w 0x261445280751106 0x152c635422b877a 0x258c04089430702 0x26141158e69086e))) (q (q (w 0x2061de80bf114a 0xdc37e828f1441 0x10c21b8963081a 0x20605f83bd0102) (w 0x1ac14188410aed 0x1f7c4fe830d0d6e 0x1b1404080091222 0x442040c075081a)) (q (w 0x142435b84eb1ef2 0x103436280810a0e 0x33c400a408180ea 0x1b2c1fc828300d6) (w 0x2ccc74a86b709d2 0x103436290350a0e 0x12ec6ec40bf8102 0x13ac37086cb07f2)))))) (q (q (q (q (q (w 0x294a115c40d206a 0x259a12cc0150976 0x17ac34582838dbe 0x3e41fb83fb087a) (w 0x1b1481a822b13fa 0x2fc2ba856d04b2 0xac2115c40d0102 0x2fc2b6822b03ea)) (q (w 0x1152040c40d0102 0x1adc370825910ba 0x43457089fd0bba 0x20447b86c5206a) (w 0x133c2bb40bf881a 0x113c1fc843d11aa 0x20447b903507ee 0x40220fac0bf081a))) (q (q (w 0x10340fa8259098a 0x98a0fac08110de 0x16447d829d0d1e 0x402435886dd00a2) (w 0x23dc81a886f08b6 0x1b14206808103ea 0x70c1ec885280a3 0x1cdc6ba88ee8457)) (q (w 0x12a4433822b02b6 0x144221805b00d6 0x33446680bf00ea 0x13a446a854b13fa) (w 0x7d422d900909a6 0x20447b903510de 0x1b7c47d4051881a 0x17ac111868b017f)))) (q (q (q (w 0x116c80480511606 0x20447b886f03ea 0x14620686c5206a 0x202443f906b1f21) (w 0x2064f989cd0b02 0x259a0adc06b0fed 0x7d61f5876901f6 0x2b2115c0fb064d)) (q (w 0x199434b40ad853e 0x94c804896684b3 0x27bc20686c520ca 0x94e0288991119a) (w 0x220c12981bb1149 0x3e474c425380ea 0xa7e4f986f2851f 0x1d444181c704a5))) (q (q (w 0x48c3fe8d7a84a7 0x1d44418e67130a 0x15c44c8854b04a6 0xc360858b6e8563) (w 0xac602d828f0562 0xc321dec4b30699 0xac428482b10a1e 0xef457942b1881a)) (q (w 0x26b415888a501b6 0xc3603a888300a2 0x24b41b381291791 0x7d41678b6f12e6) (w 0x2bcc03580770446 0x1444d686c511f6 0x16c12980751106 0x28320fac30d1286))))) (q (q (q (q (w 0x1dc111896701f6 0xc340fa823502b6 0x56e20686c5206a 0x11fc3dd81a7107d) (w 0x1442068e6b025e 0x24b20fac4e71b32 0x7d412a8a311b8a 0x23ec5b788f70176)) (q (w 0x229403a8883081a 0x2614733802d0562 0xb45b740bb82b6 0xb474089e6805b) (w 0x2644028840d0d8a 0x1cd46f4402d8176 0x220c02d83811472 0x1b14283854b00ea))) (q (q (w 0x23dc15888a509d6 0xb6579840d005a 0x2ee4d185cf0329 0x136455d89e11259) (w 0x1642848507019a 0x94c20686c500ae 0x1d44418d99130a 0x1d7428440578836)) (q (w 0x15e206903500ae 0x103414e84771639 0x103422088fb00a2 0x2c7202bc057005a) (w 0x15c47d829d08fe 0x15e0168051081a 0x56e2c086511439 0x264446689ef088d)))) (q (q (q (w 0x6560168051081a 0x1ba20cdc4df0335 0x109422141f58c72 0x173c4d1815b130a) (w 0x26b420686c51636 0x152c0ca802d04a6 0x56e2ba80511396 0x207c4f98ba90175)) (q (w 0x1b140ad88a515be 0x15c02889ad081a 0x160c4ed40bb832a 0x42c20b88fa82b7) (w 0x157c452850f044e 0x2dac318842f02b6 0x1b142e78b1b0bd6 0x1440168253081a))) (q (q (w 0x65405d8d99130a 0x1f5c80f8d7082b7 0xfc47d429d8e6a 0x14402089670216) (w 0x3dea01fc0bb0a1e 0x270c4df8b3b003e 0x7d200fc5830246 0x403414e41f58aba)) (q (w 0x375428e429d967a 0x268c129841f007e 0x1d4441812302b6 0x36644c281950b06) (w 0x12a45b4403f8176 0x1c5420d80df069a 0x7d43d0803f003e 0x26a44b2829d1052))))))) (q (q (q (q (q (q (w 0x38442c18057005a 0x26b4129812315ca 0x2ec6cc898500a2 0x268c03a8883032a) (w 0x15c129811d02b6 0x6542c180751106 0x7e05d8d99130a 0xb62c08651053d)) (q (w 0x23bc01fc00711f5 0x2ee2c38cea80af 0x23ec24f801111dd 0x1ea441587be823b) (w 0x1be4248415b8e4a 0x239402188f306d6 0x3d14524419584ae 0x95c47288f9032a))) (q (q (w 0x6e447d811d11da 0x65437e8a18832b 0x4d40c7419591f6 0x19f447c418f8742) (w 0x63c4718a750dfa 0x79c421888906ea 0x65443381f10a6e 0x23b412b88e50372)) (q (w 0x114a0cac8fb023a 0x3d1420a86f90996 0xea4360835d0792 0x23b45f088390f16) (w 0x23ec12b88e5023a 0x7d40e48fa283eb 0x170c37e846d11f2 0x95c47281950b82)))) (q (q (q (w 0xea4781419591f6 0x23b437c81f597c2 0x15c444481bf023a 0x65447d825711ca) (w 0x47400388ee823b 0x16d4201411d91f6 0x1c47780bf0b66 0x2f520cac11d11f6)) (q (w 0x16cc31382e3082a 0x1bcc41887e511f2 0x2fc37e825708da 0x4742bc800711de) (w 0x2fe47d804311e6 0x2fe05f819511e1 0x41a427c82bb1e89 0x3a840f388e308ba))) (q (q (w 0x1564477849110ce 0x275c37685631112 0x2fc4758be91062 0xddc38f8b84823b) (w 0x239447d811d06ce 0x67c19588e2832b 0x23ec08e8377032a 0x3d147a8411d91ca)) (q (w 0x8d408e419583d6 0x1e0038312823b 0xfc447d811d11f2 0xea47f487fe823b) (w 0x112a0cfc25711ca 0x23ea129c58d0b2a 0xb3c07f42b19e6e 0x384c1b588f91086))))) (q (q (q (q (w 0x3fe12b88e50086 0x474158859311d9 0xac65c38328823b 0xaee3288ee50d39) (w 0x79c09d8c330f8d 0x39fc0f38ded02ca 0x2d52186c05703ce 0xddc1368e3b0ae6)) (q (w 0x23ec02181470dfa 0xc3443380bf023a 0x23bc267823511ca 0x1e341f84313807e) (w 0x144c08e88f10af2 0x187c1f8434d91f2 0xd7647c811d11e2 0x10c479819f0bb1))) (q (q (w 0xdac7a288fb11ce 0x3da47968561069a 0x2fc4758af51096 0x8d4472803f11de) (w 0x474478863306ba 0x3fa0cfc31311f2 0x10c4798be90af2 0x1e2c4f9819511f6)) (q (w 0x219c0cf882b103e 0x23bc18988f9061a 0xfe11a88e5007e 0xfc2a5829307e1) (w 0x144c08e88f111ea 0x8d4472831311f2 0x3fe1288320807f 0xada0cacc3d11f5)))) (q (q (q (w 0x20c416382cd06da 0x2df43138653033f 0x18cc1e186510de6 0x65447c835d0b26) (w 0x10c12b88f311ca 0x23c447388f511f6 0x23ac01f88ed023a 0x2a0a01fc057017e)) (q (w 0x158c26d80dd03a2 0x6560ca805681bb 0x134421f841b0e79 0x210c43383fd00f6) (w 0x1f9c0ea8be705c6 0x20ac412878b1476 0x239402b86f90de2 0x23ec021825711e6))) (q (q (w 0x158c0ca88f90c66 0x2fc475811d11e2 0xa4a02bc03f1112 0x23cc08e88f111ea) (w 0x15c12b88e50086 0x222405f88eb0ac6 0x396201fc8f9007e 0x1edc27f86a111b2)) (q (w 0x1c01f40579472 0xefc1f1400791f6 0x2fe16a8006807f 0x47643880431edd) (w 0xc820cac59710e1 0x6fc0c741d58442 0x81610288c6831f 0x273c4f985f30671)))))) (q (q (q (q (q (w 0xfac0034235875e 0x87e10f800684af 0x159a15bc2311931 0x1bb216ac7590f96) (w 0xb1c684430d9786 0x1a189c6090c0e 0x90c0034339902e 0xd362ac891c8487)) (q (w 0x75e25981d70b61 0x1a0ffc1f303fd 0x297c37a407980f2 0xef60718a9886bb) (w 0x6d202bc0e700ad 0x20e21f1c595013e 0x33cc37b43eb8e8a 0xfe6062800687e3))) (q (q (w 0x9441c3853f0d7d 0x166c105869507ea 0x82e08385f90db6 0x7cc705853b0aed) (w 0x4fc6f081670c52 0x1b6c2fc8479020e 0x32846ca83f887f7 0x41c27383fb0416)) (q (w 0x2642105c33b0b36 0x5ac19083dd0d8e 0x88400343dd8206 0x10fa1eec3dd07f7) (w 0x9940034403a016 0xf74306800684cb 0x1a1eec33b0016 0x7fe08183dd03fe)))) (q (q (q (w 0x89c3818a13000d 0x204a1eec1f30e9a 0xcec0ff83dd0e9a 0x21c1ab8a6e882b) (w 0x1cfc1f181910112 0x1bb4415881f0e8a 0x19a429889210762 0x222c1e8817f0546)) (q (w 0x262c4648367070e 0x8b2044c1b902da 0x5fe1908cb71cc6 0x5fc0c8c21b000d) (w 0x22419083250b46 0x7bc7b088530ac6 0x53419b84151566 0x1afc4b58cb70782))) (q (q (w 0xf7440980f3060a 0x2260ff833b0416 0x1a033c067000d 0x1fdc6b9417f848a) (w 0x240098069000e 0x82c19d8089085a 0x226111800680d3 0x7fe35486b90649)) (q (w 0x82e38182dd07d1 0xc9a07fc4f901fd 0x306210dc0f3060a 0x8a44a942239e02) (w 0x88453f8d728453 0x1fc7a58ab10fee 0x1ab40d04245931a 0x1f3427c825103ca))))) (q (q (q (q (w 0xb762a5859f0e0a 0x161c57a89d915cd 0x266c16e88a510be 0x1fdc0bd85a703de) (w 0xf04252830f00fe 0x1a4106859f018a 0x31419d82450676 0x2a52034c0690b3e)) (q (w 0x1f541f483e50606 0xd9207fc1e501fe 0x1d3c42f424581e6 0x4ec09f896685bb) (w 0x1a6034800686af 0x1a12dc25b000d 0xabc1cf423f847e 0xa341d681ad0926))) (q (q (w 0x28bc6c189dd0fa2 0x3af466c8a1d1b82 0x25944d481b91ab6 0x6b62c084db0ab2) (w 0x22921b2c3f912ed 0x136c4c8892d1b62 0x6740c18796873f 0xf462c1896a8307)) (q (w 0xd921eec71f0491 0xd9603483dd073e 0x266c2c081c105ad 0x26444d688a512ee) (w 0x19c431588650b46 0xb5e03483650602 0x329c2408055012d 0x9c40d0819d006a)))) (q (q (q (w 0xc8407f8e4d0d5a 0x754516403583ca 0x60a02ac84503ca 0x25e0f28321194e) (w 0x15404b82291459 0x1c1431588450606 0xd616b803503ca 0xf8202ac9b312ed)) (q (w 0x168c66e822d077e 0x198411383250272 0x37840b58165005e 0x7cc19080690a26) (w 0xd40f987c3006a 0x22942af85c8806b 0x6b44cd4097925a 0x25aa07fc99112ee))) (q (q (w 0x24844ff8007018a 0x4d4233418380d2 0x67648e89d50762 0x6e4588834302c9) (w 0x156437b8cd91066 0xe6407f83e08343 0x314118819d0342 0x161c3428fd505d6)) (q (w 0xd46d7818300d2 0x1d4c0728714818b 0xabc1a88ce50092 0x370405a8623051a) (w 0x3af47608d831772 0x156426d8cd91202 0x31606280068093 0x59426980711171)))))))) (q (q (q (q (q (q (q (w 0x72c452885f05de 0x25dc2c380490382 0x21942d1899101fe 0xf0406283010ce2) (w 0x36bc034814d066e 0x19fc66e4049806a 0x296418183250b46 0x7cc3818e4d07d2)) (q (w 0xd619080350092 0x1260f987c3000d 0xf6444c81bd10a5 0x1c0f78f9680e3) (w 0x360c1fc87cc818b 0x60c034825106ce 0x94402480c500e2 0x7c4cd4071806a))) (q (q (w 0x3962c88518818b 0x1a05ec9a90179 0x31744bb40ff8f6a 0x1b3c4ab88b88307) (w 0x1c6558da30d4a 0xc0401a8fc51116 0x1d045fc403580e2 0x1a40648a67135a)) (q (w 0x7cc0a68fc9006a 0x299c5fc806880e3 0x1eb40f98e9f006a 0xd408180f300e2) (w 0x6764ff896c80e3 0x3a7a038c0c900e1 0x704480415d82ba 0x1a44c888a514ce)))) (q (q (q (w 0x5e401a84f9019a 0x18405e41a180e2 0xd408380690782 0x187c030899a817b) (w 0xd408383c1017a 0x5347e48007132e 0x19b405b40bd8342 0x1c44b587cd0342)) (q (w 0x3f244cb896d09f2 0xd408380bd029a 0x265c7014071800e 0x40c4b388df020e) (w 0x1c44d1803501e6 0x3244c440b7800e 0x3340ae8b291b6a 0x158c08180f3101e))) (q (q (w 0x25bc27c889d00d2 0xd408380b70086 0xbd42a3403580e2 0xf04030800680d3) (w 0xde01b800680c3 0x4b2015c02b000d 0x1fc658833b0b26 0x152c82b407180c2)) (q (w 0x275c56f86e91136 0x1c44c38eed1062 0x1d432886c1006a 0xcec58486b30192) (w 0x226a038c0611962 0x20c44eb8adf1eea 0x1c431989871dda 0x1d40648cb10676))))) (q (q (q (q (w 0x1c63288061006a 0x2a5c4eb830d1c35 0x1c6038800680eb 0xd205bceaf00c1) (w 0x10c05b89251216 0x240c4ea40bd80e2 0x227431481170762 0xd417a8061017a)) (q (w 0x1c402180b7124a 0x2ff448d833a817b 0x2dc49280bd1312 0x1b04021803500e2) (w 0x1bc2030c17900c2 0x37ca038c3810abe 0x3f24677813f14fe 0x24b205bcf47029a))) (q (q (w 0x2de03080b70daa 0x1a05ec261000d 0x1c5c4c8412d95a6 0x18a4452816903e6) (w 0x29fc2938579006a 0x18409f80131e8e 0x80411140b7816e 0x198c753415d8a26)) (q (w 0x378c73f898482f3 0x229451581e51dde 0xec44ea8dcb1062 0xd4066858700c2) (w 0x6a466b87ae8343 0x161c3b58de31b6a 0x39fc77741a98ab2 0x6f603081e5035b)))) (q (q (q (w 0x27cc62f83b30ded 0x207c25884ad0e7e 0x2b7c1c08a371056 0x217c0e581bd114a) (w 0x6a44c281412086 0xcdc2ac81a1125a 0x161c03089a9029a 0x2c920d0c035019a)) (q (w 0x14420d4c55f03a6 0x10c4be41bd8ff2 0x8842ea88a483ab 0xb744b3408b8116) (w 0x7340e288768403 0x3c2c72a88768443 0x3cc0df801a8447 0x6fc45242298206))) (q (q (w 0x6c036883c845b 0x5ac09c81bf0392 0x6e0dc81651bc2 0x30741a586cf0459) (w 0x6c08382290226 0x59200dc1b90602 0x6e0dc801b09f2 0x1b60dc81c90401)) (q (w 0x140c4608625044d 0x4f409c806d0602 0x204a00dc1b90036 0x734341406d839a) (w 0x73404588ee8227 0x1b40898103037e 0x1b600d813d0272 0x2b8a045c8bf000d)))))) (q (q (q (q (q (w 0x734089889909f2 0x6e400d806d037e 0x1b6180808a8037 0x22e41d81df10a5) (w 0x44e0ed81e110ed 0x3ac20f0c01b0441 0x6e0f0801b006e 0x220a0f0c241000d)) (q (w 0x1f22100c8a503a2 0xdc46f422988ca 0xf1c45a403787ea 0x204c1fa87ad049e) (w 0x8b64b387d9006e 0xfd43f088df1962 0x9867e483f48483 0x93c3fd86211169))) (q (q (w 0xdc40987ad14ca 0x8b436082610482 0xfd446f8043101e 0x8b631087fa806f) (w 0x102a120c4cf13dd 0x44c04542618cea 0xe08580028117 0x2085c017169d)) (q (w 0x40ac18f40018b36 0x9c60f482da8227 0x412a01ec2070079 0x83418a42079efa) (w 0xa3601b88a6841b 0xc2a157c65d09f9 0xfb43aa40c18182 0xb6e1d188fe85af)))) (q (q (q (w 0x153201dc1c90075 0xddc51a42dd8b02 0x92e560824a8617 0x15a186c0e31775) (w 0x136c5a140578702 0x1a18ac1f71052 0xb8400342df85be 0x87610e800685c3)) (q (w 0x1a174c2e9000d 0xbb400342eb85d6 0xb6616c800685db 0x1a03ec07d000d) (w 0x1cc003407f80fe 0x1be037800680e7 0x1a031c063000d 0x8ec003406b80d6))) (q (q (w 0x8f611e80068477 0x1a112c225000d 0x954003407780ee 0x97612e800684ab) (w 0x762003c263000d 0x188c48241d986ee 0x168c04485f084c7 0xd0e10f8644863f)) (q (w 0x110a1b2c2430c31 0x1f468b439f80fe 0xf661da8efa877f 0x1f747298eaf0ff5) (w 0xa0c37e86ff1026 0x89c4b38cb10fc2 0x2ad41fb839e8507 0xc0443243dd806e))))) (q (q (q (q (w 0xd96369836487d3 0x1f721f6c37d1435 0x20443d68f65049e 0x30f440943f587ba) (w 0x259c11383f507ef 0xfe61bb8bca87eb 0xfd61fa8cb10fb1 0x259a205c23b0711)) (q (w 0x1acc36c43f587ea 0x1b046de86fd082b 0xdc113811112ce 0x10547d5441787ba) (w 0x105c11386c10dfa 0x259a01bc967006e 0x10563d687dd049e 0x204458486cf0459))) (q (q (w 0x1054021880f07ba 0xfd43f080371026 0x1eb4127403792ce 0x1f747b283f687eb) (w 0xdc3ec822707ea 0xde4b383dd1022 0xc921facc3d044d 0x24046c180cd06ce)) (q (w 0x156401b85030602 0x1eb412787dd03be 0xf7440883f51026 0x204c12787dd045a) (w 0xf7440887ad07ea 0x1f62116c043101e 0xf74408822d0506 0xa34299422d92ce)))) (q (q (q (w 0x2fc44ae88130fba 0x1b3401b8503044e 0x89e4b3822d0fc2 0xc62116ccfd157d) (w 0x8606f81570042 0xbe0178dc5044d 0x2f2141c07f000d 0x133c6a1428d80fe)) (q (w 0x38bc10e83b48633 0x1a3c28243f5817a 0x10560f0822687ef 0x105e4d480431339) (w 0x109e4d4824f1279 0x24ea21bc5871ce1 0x10ee021887b00c2 0xb8617082d904fd))) (q (q (w 0x3bbc21681e11195 0x10f603f814102ce 0x65a21fc243000d 0x1fc22241978012) (w 0x6562cc8194889f 0x207c229c9cd09bd 0x96c1618c8288ab 0x59222dc1e11672)) (q (w 0x4f4113446781ea 0x119a236cf2f02d2 0x19c11344678272 0x11d62338b4b08da) (w 0x2c411d808d07b1 0x32121ecc2e904b6 0x27cc12185e7022e 0x11e6112825c88ef))))))) (q (q (q (q (q (q (w 0x2da240c0f1044d 0x5141a240b780ce 0x3aec240414583c2 0x12060a0816902ca) (w 0x89a24cc0f5044d 0x199c24e861b1af2 0x10ac3688d130b9e 0x127e8268e40893b)) (q (w 0x4e609e8139044d 0x1ca2065c1750195 0x261a09ec167150e 0x1ac11341759e6e) (w 0x2a4c27784a180ee 0x5fc30b44c58a56 0xfec48344cb885e 0x1366176826489af))) (q (q (w 0x278c7fb83ad1a11 0x200441886070c12 0x2032274c6510fde 0xaee55c89f30576) (w 0xfd205bc009016d 0x2fc117827f060e 0x90c00380bd05be 0x1fac1218aba860f)) (q (w 0x102463143f58282 0xafe1be82be89d7 0x17b227ecf4108d9 0x1332282c2650d1a) (w 0x166c3cc44cd85da 0x99410c80bc8a1b 0xd2c55280068433 0x3f3c75c450f868a)))) (q (q (q (w 0x240cb884d12d6 0x10c03089370a26 0x3b546b9419780fe 0x10c75081e11d5e) (w 0x1a44385451980fe 0x146410c8059088a 0x18402180bd04ca 0x2482290c6df00fe)) (q (w 0x146428745239fe6 0x148429186cf1126 0x144c464807f032e 0x143e328815a832f) (w 0xde228cc1971321 0x335444c437986de 0xd1c15a825c8a43 0x15841d283948a47))) (q (q (w 0x162c17b8a69176a 0xef40718b790b22 0xe561bb81231f86 0x3eca037c06f09b1) (w 0x32dc3cf852b085a 0x65c4bc86cd09ce 0x1bcc5e99036832f 0x172c60b86f5141e)) (q (w 0x18fc10985e4874b 0xef61bf863f1802 0x136603581e10259 0x13c13f819104c9) (w 0x8fc503404f847a 0x1a4c16c866a8a4f 0x13c12e452f958e 0x5400782268a6f))))) (q (q (q (q (w 0x7cc23a400f8032 0x171c23f800e802b 0xda00ccdb315e2 0x99223ac06700e6) (w 0x25e214ac2950536 0x3c7c225429b8a32 0x994039822688ff 0x20644f882d90a6e)) (q (w 0x2242d1821b09f2 0x3400982268a77 0x79457e400d802e 0x1fc619846c8027) (w 0x3a22236c1e7002f 0xdac0f584450ad6 0x14fe00684d100fa 0x15162a986e70bb1))) (q (q (w 0x17b41fe86b90561 0x117a158c5a30bde 0x58c42b445f83ce 0x152603f845e8a8f) (w 0x16605e80590431 0x3f922a6c2e904b5 0x102c003456785d2 0x102e174807d0ace)) (q (w 0x15a6174807d04c9 0x7b41f380bf162d 0x99424d825c87cf 0xa6e14d88768937) (w 0x1fc1cf841102b9 0x576519817f0856 0xf821cfc3670acd 0xc0c191456b83ca)))) (q (q (q (w 0x5ac17f81148adf 0x10d448c41159e5e 0x15de18186e285ff 0x21aa17fc25105fd) (w 0x21e22c5c917006a 0xdbc3764591806a 0x16462c889388b4f 0x2a142958f4714fd)) (q (w 0x16c6273814100fe 0x16d603b822504c9 0xda082c10507b9 0x31ea01bcac11516) (w 0x70444743dd80fe 0xa641da45c5839a 0xf661ec85670162 0x99205cc0b902e5))) (q (q (w 0x400c537421f843e 0xbdc1b445d5982e 0x2e605c81b686d3 0x1c522f3c0290f21) (w 0x3a942f3412b8256 0x179e54b8cc5063a 0x3164d1861f0189 0x30600785d10181)) (q (w 0x1746366870b1441 0x32c42f4cc3d12d5 0x441e085d08bd7 0x25d42f088728ba3) (w 0x17462f585d1135e 0x25d42f8c45d1239 0x17443938aad135e 0x174622c854b0bd6)))))) (q (q (q (q (q (w 0x2a5c6628f290e39 0x1e1408f81191186 0x38ec7468a690b2a 0xddc11090110752) (w 0x174443b87a7129a 0x1fc09e411988b2 0x2a3412642218282 0x1fc09e8117196e)) (q (w 0x46409ec2211242 0x27cc131411988b2 0x3cd2110c7830c76 0x1e144f98a9717ae) (w 0x404474683690f06 0x205444081c50752 0x9f2131c37712c2 0x178443c85eb8752))) (q (q (w 0x98e1bb8263170a 0x3a341b486330441 0x38c0e283a92022 0x98c4aa887b1342) (w 0x30f41bb86cd0086 0x39fc79782268443 0x79c2f0c07f1866 0x158408c82210be7)) (q (w 0x30208cc5d10aa6 0x4440d38d99080e 0x1e7c71086c1118a 0x1b3402184e716e2) (w 0x30f424889748183 0xddc4d7896b10e6 0x30f413141118182 0x334c2b18561113a)))) (q (q (q (w 0x10c22c854b0222 0x65a088c1190d9a 0x65e4b584e71c42 0x69e2db84751bb9) (w 0x1e7c51080f51f82 0x30f436689751e26 0x69c1134221801a 0x1e7c7108a2101ea)) (q (w 0x3436684e71e26 0x26bc55685f0834f 0x65e0cb8221034e 0x227445185eb1135) (w 0x30f479b83770ac6 0x464088819719a6 0x44622c854b0086 0x264408cc01112ed))) (q (q (w 0x268a0cbc11108b2 0x193c1458c17080a 0x27cc54b86f5063a 0xda42bc87830f0a) (w 0x1fb41d490111d1a 0x220c07189651d62 0x65c2b0855306ee 0x72471641978222)) (q (w 0x2adc03c822190be 0x16642cb800306ae 0x932001c3a90af2 0x24b408b885f0392) (w 0x170476187bb09aa 0x142c1bb86a50006 0xe0f384e70202 0xea411080790999))))) (q (q (q (q (w 0xddc0f38579032a 0x11c2ca8f5e80f3 0x2be41268a171c5a 0x129c49682f50132) (w 0x217c1d484ed0392 0x12fc26484d510e2 0x25dc1bb80790b82 0x65c0f389650006)) (q (w 0x4442a584591322 0xd5c0f38ae88007 0x11644c881950126 0x24b2023c111032e) (w 0x7241678481148e 0x24c1d4804710be 0x65c0f38579032a 0xc4d684591322))) (q (q (w 0xf0438340478222 0x152c02385c30006 0x65c22c899103ce 0x158c08c40038222) (w 0x26440018047914a 0x327a001c11108b2 0x24da03cc0031962 0x1e46d780938ab2)) (q (w 0x24c49940798006 0x266328835c8127 0x25ba088c55912e9 0x156443941198ab2) (w 0x1c1cc82b6832f 0x3403e82e90816 0x31e41b786e48443 0x33ec30f8633040a)))) (q (q (q (w 0x1fc43df8b8512da 0x2fa4418883313ae 0x46432886cd0ab2 0xcb40d881110086) (w 0xae2126c5870a26 0x159c12e826500c6 0x272452d8367041e 0x22ac4b6406385d2)) (q (w 0x4442ac8971170a 0x98e1a680430232 0x386c1bc837f14dd 0x18cc75680988517) (w 0x3cdc4b6861f144e 0x16142ac855d12e2 0xd34131857d0b42 0x44408c824d000a))) (q (q (w 0x342208cc6cd0086 0x31e41b785451a16 0x261c313861f040a 0x1fc440287bf1e6e) (w 0x20c4419883513ae 0x19444a6898b17d2 0xcb44c780431312 0x1efc82e8820849b)) (q (w 0x33f42ec42638c76 0x1ffc41a88bd12b6 0x13a455c87f313ae 0x404c20d88c70b2a) (w 0x187c31983bd0dba 0x15e479b89870b96 0x262c366832d049a 0x154c0218989129a))))))))) (q (q (q (q (q (q (q (q (w 0x2622126c98f0ac2 0x93449080430566 0x46443b896b131e 0x34c203cc0791962) (w 0x34541134119817e 0x1dc5b7424d922a 0x3412183071b8a 0x173c123824c856f)) (q (w 0x268c1218dc5056e 0x217c0e384b3143e 0x161c29e892d04e2 0x25dc00189430a96) (w 0x26b42af88a50ab2 0x26444418705001a 0xdfc756424d80f2 0x390426c82268573))) (q (q (w 0xd764c8853d125a 0xbdc2108c170c1d 0x1e8427287950f46 0x6d4638848f0ec6) (w 0x47c3a287f10fae 0x20e44188833106e 0x268c2e586f707e2 0x90c0b682810732)) (q (w 0x408c79f83490462 0x3e40a183091b8a 0x7c4cd835d0166 0x14f449686d5038e) (w 0x25dc4b289a90a26 0x250c2a585871322 0x22942a7855d0006 0x2ce4c885590abe)))) (q (q (q (w 0x93208fc1771a5d 0x1e603c88830166 0x3edc1454047808e 0x1dcc3bd8a971072) (w 0xf5c73c83b10b2a 0x19e440581aa8167 0xfda0bbc6510132 0x10442da85ef05be)) (q (w 0x170478b8227044a 0x152c059892d1b0e 0x7b44d689651352 0x25dc2b0855301c6) (w 0x6ae00189430022 0x10c41138cff08f1 0xd941238dc50c2a 0x6d636a85cf0486))) (q (q (w 0x1e444181ab008d 0x187c0bb8dfe8357 0xadc2e089a30952 0x266c31980b3125a) (w 0x25944d4854b0356 0x154c07181ed135a 0x11c00889770ac2 0x1e400189431106)) (q (w 0xf5412a809482ef 0xdc6e283b507a6 0x4024223807716de 0x7b450082410812) (w 0x24b436a81950b2e 0x38c2a985610166 0x25944d6801112ee 0x3400189431352))))) (q (q (q (q (w 0x1fc4685876e806f 0x2df4419836f0912 0x2fa431382051bfe 0xadc4d1861f144e) (w 0x24b401b899b0c66 0x15840bb85790166 0x444bb80e30aa6 0x220c4b289a9008e)) (q (w 0x1e40018943135a 0x11e2ca8a6e806f 0x2d3204ac65917dd 0x70c4e940b3801a) (w 0x6561eb892c82ef 0x25dc2e3856313f5 0x1c0c2a58011099e 0x1e40018943006e))) (q (q (w 0x30a416f83b4806f 0x32401b41ab801a 0x158c499422580f2 0x3062a580c1111e) (w 0x45c46381c30fe9 0x1aac80985290836 0x212479b89390dba 0x3c4c49980e306d6)) (q (w 0x2504021893b0d9a 0x1db2126c00d0a96 0x2e1449c861f0c66 0xacc4eb87f10f7e) (w 0x15e45f488311066 0x250432880c1049a 0x89449e886d1276 0xdc36680430006)))) (q (q (q (w 0xacc48e40c180f2 0x302112c9af12ea 0xde03c8037187a 0x11d203cc07306ad) (w 0xdc0b581650276 0x229408081e50183 0x26442ac855f12ee 0x9360018943006e)) (q (w 0x2de05b8b4b0931 0x25dc2b181ad1149 0x9340f980c1016e 0x2de0018943006e) (w 0x2dc030855f126d 0x24a060c003006e 0x152c060888f0e4e 0xdc05b80610006))) (q (q (w 0x223c7cf85e08127 0x152c0d389330ac6 0xdc05b809300c2 0x6d415b40038006) (w 0x24e32a8c34806f 0x2de441853d1321 0x71c4d68003071d 0x18cc4ed40c19346)) (q (w 0x26b40da85871336 0x24b406081c70006 0x3064c88883016e 0x69e4528dc71321) (w 0x3a0d6cadd1c35 0xa820dac5750ada 0x81c1138091043a 0xd141a4823b0612)))))) (q (q (q (q (q (w 0x1a5a048c6d5028a 0x175432785311a8a 0x27744d188a1143a 0x25944d4899b056e) (w 0x352c1bf836f05d6 0x161c00189db0c62 0x33641cc8090828b 0xbac0a285b51816)) (q (w 0x18c443187cf13e6 0x352c1b3858713b6 0x100a048c003038e 0x1dc2078457084a) (w 0x2444964145893e 0x220c06081a7016e 0x3d944bb40919322 0x69e0018436816f))) (q (q (w 0x250a103cf051285 0x2a7c08f41a7834e 0x302c113852b01f2 0x69c49686d51a6e) (w 0x81c45284e7028a 0x3044a180b7001a 0x24604889911106 0x5dc2bc853f10bd)) (q (w 0x1af4452888307ae 0x2de048801112ee 0x266c3188c39173d 0x2bd437486a107fa) (w 0x28ac4eb84fb0a02 0xf62060c0e3152e 0x70c42f82e909a2 0x7b40ab815500b6)))) (q (q (q (w 0xdc4d1411f801a 0x9042e0857917d2 0x45c2968f9b163e 0x3043988831023e) (w 0x7b405b892d0daa 0x1af439188a506ce 0x25dc07189ad0006 0x2444a188830022)) (q (w 0x2de006827e806f 0x222a060c00d0725 0x341c4411f801a 0x5de0068672828b) (w 0x5f20d3c00d171d 0x341da417d801a 0x81e0068f568387 0xad210ec00d04e1))) (q (q (w 0x341af424d801a 0x9c6006877684ab 0x2d2213fc00d1161 0x341cb4281801a) (w 0xa5e00682968517 0x29fa018c00d0061 0x3429d42a1801a 0xade00683e6856b)) (q (w 0xc1a16fc00d0815 0x3417042f7801a 0xc1e006853685c3 0x148a07fc00d01fd) (w 0x34027435d801a 0x3600685b0809f 0x25dc49682f51b55 0x7b445286310022))))) (q (q (q (q (w 0x1c0c1758e050032 0x2444a18037099e 0x9946908e7486bf 0xa2a1b4c22700ee) (w 0xda4085814305ca 0x640f6835f09b2 0x1c0c17584cf1c0a 0x660488943006e)) (q (w 0xf2a01bceb50dd9 0xddc01b40918856 0x220c00c8003006f 0x5ac01983568033) (w 0x7bc17490430162 0x1fc25484b310be 0x26b400c8943090a 0x26447828991114a))) (q (q (w 0x153442f4033914a 0xe41a08dd30462 0x25dc0b5811701ce 0x8345a58073100e) (w 0x26d47db85790b2a 0x25944d482f50762 0x20ac39f877b03e6 0x26b4376881f13e6)) (q (w 0xe600c83810006 0x40ea085c61112ed 0x24b40fb881f13e6 0x83401c89a2841b) (w 0x250c0f9881b125a 0x444bb8019135a 0xdd4008810a8073 0x42e45280330072)))) (q (q (q (w 0x207c4f983a913c5 0x268c4d681f7041b 0xfd401c801112ee 0x64019810b125a) (w 0x1c5c4964033914a 0x25da01cc587114a 0x1b5400681670342 0x6403f80390282)) (q (w 0x2292006c9911286 0x364c8800d1e0a 0x3400c89bb0065 0x39d41fe80568073) (w 0x64019800300fe 0x340088977114a 0x11d2006c0391286 0xce0b4816501e2))) (q (q (w 0x4ec1ab84750025 0x6400681e50066 0x109422740139286 0x4c409540398976) (w 0x275c769878680af 0x94119878500ae 0x2bfc0cc8e7716b2 0x7341d0837716ae)) (q (w 0xc21e892d05ea 0x3400c89a912ca 0x17cc4d180131322 0x902006c019001a) (w 0x111422c89911c4a 0x10ac00c807f0026 0x71c1c7400d801a 0x21e44c989990027))))))) (q (q (q (q (q (q (w 0x161c0e38a1c8033 0x15e143892a804b 0x6b403a814f1ff5 0xddc17a83f90746) (w 0x4ae10686ec8217 0x4c60f681ab056d 0x151a0a7caad1239 0x20a439287d700c6)) (q (w 0x264c4b78af51056 0x2b6444e8f371612 0x1b34021843b1276 0x207a031c2f5065a) (w 0x187c2e58af50576 0x66429e88788333 0x18c3668f3705ea 0x26240cc817480c7))) (q (q (w 0x1b3402182f500c6 0x10ec12f899280c7 0x275c27441758086 0x172c57a8633077a) (w 0x10c00c81998c3e 0x3cdc0ba85130362 0x6644c3401980c6 0x6c400c8f371312)) (q (w 0x66021851300c6 0x10c031c2b31275 0x66449c41758192 0x24ec49e8175170a) (w 0x10c00c80c910da 0x3482380198d9a 0x311443d41758006 0x6661d1845d0616)))) (q (q (q (w 0x25b20d0c07d0c39 0x10c4b78293170a 0x2e1442a41ad8362 0xff40d088570526) (w 0x38c18b86a109fe 0x1e2c0d8804304de 0x209451d882b0e4a 0xac0d683770dda)) (q (w 0x640ba80110332 0x1b3402180030a26 0xdc0bd4019801a 0x6600180191102) (w 0x1c2a01bccb10019 0x1b7c030814d0056 0x25ba00cc00d0032 0x2dec2f441759eca))) (q (q (w 0x3cdc00641999962 0x18fc1d6818a835b 0x33646c0865b0cba 0x71c0128ebd13ba) (w 0xdc49980e30b0e 0x109c00181ad1272 0x93c021893b125e 0x9600680190cda)) (q (w 0x9401bcc3d126d 0x3400c866d049e 0x9422c8198804b 0x9600680190006) (w 0x19b4127845910d9 0xccc6ab86f68317 0x27cc0c588770752 0x21b41bb86ed103e))))) (q (q (q (q (w 0x19b41278003004a 0x223a012c00d0032 0x305c23e418b9216 0x169c76884dd14de) (w 0x275c74287f10836 0x12c44188833089e 0x275442484a9095a 0x17840dc81e312a2)) (q (w 0x24f40a683370316 0x3f4150418b9276 0x15e44fb888f01e2 0x2f3c25381670732) (w 0x62c48b81410152 0x24ec49989390b96 0x3cdc03f80610086 0x1b3436e86ab1612))) (q (q (w 0x18401b40a988b2 0x84c2bc8e56806f 0x2e5426e83ff094e 0x39c64e85011242) (w 0x22644f98a3b092e 0x1bb409e881f104a 0x262c4c3896b0d56 0x30f458486dd1312)) (q (w 0xcdc36680431e6e 0x2a401b8377029a 0xc0068019004a 0x282c5118c368007) (w 0x73c0a9400d8702 0x2abc011871c8033 0x169466687370fca 0x37fc41c8831083e)))) (q (q (q (w 0x3145f482050b96 0x16044d489651346 0x261433789770a9e 0x2bca011c6330006) (w 0x11dc17b87cf165a 0x19bc4bb801f0b02 0x24b2012c003130a 0x8c01280378a7a)) (q (w 0x19bc4bb801f1336 0x8e4d68003130a 0x2ae469382370c11 0x1e843a588bd103e) (w 0x1ffc1558fe88153 0x99c16485d91006 0x158432880a904d2 0x98c53740f18aa6))) (q (q (w 0x22f4415872506f2 0x20cc5888f2681fb 0x4f626d859317d2 0x7c4bb8003130a) (w 0x10742c786348317 0x307c15282748333 0x1f2406d838101fa 0x6b630f86330ca2)) (q (w 0x73623584650bc5 0x12d42b383990131 0xabc0a280f110be 0x158c07e88a50546) (w 0x1d840d687ab01c6 0xc4c289a912ca 0x18cc30f85cb039a 0x163c10240f18ca2)))))) (q (q (q (q (q (w 0x32043d140fd883a 0x400431388310fca 0x3f407885890a6a 0x62c4cd86330b96) (w 0x3c64a18003130a 0xbd418682b91429 0x1ef20c5c4db01c6 0x3fe41db8c431f1a)) (q (w 0x90c36985931bf6 0x1e842e6818b125a 0x173c2e989a912ca 0x7c4bb84db1346) (w 0x24b20c5c003130a 0x145c094841b06ca 0x1bcc4198b1101ca 0x15840c586570b1e))) (q (q (w 0x7c2e7897709b6 0x268c4d68003130a 0x2bcc08b801881cb 0x1cdc17b834b00b6) (w 0x24b441582430da6 0x3428d8c3705e6 0x266c31980db0702 0x1aa421c8364801b)) (q (w 0x1ac51f8b610a12 0x164c1eb892d05ee 0x152c001898512ee 0x3c9200cc8a5135a) (w 0xdfc04a8ead1dbe 0x1584071839b06de 0x30c4dc825c8317 0xd2c0e183d50292)))) (q (q (q (w 0x2dbc184806b1c5e 0x4c436982f700ee 0x5260f680030486 0x26a44b2818b0031) (w 0x266c3198003130a 0x26dc16a4019935a 0xeac4eb8b110f7e 0x6f44188833075e)) (q (w 0x112432b858f0de6 0x52449681290032 0x26a4072800d114a 0x268c4c88003130a) (w 0x26b44a1802301e2 0x5240ca40199106 0x154c4528977003e 0x268c00c85570b12))) (q (q (w 0x2614011899101e2 0x26b44a188830006 0x20cc3f88d0a8033 0x160477680a916fa) (w 0x172c30f86330ca2 0x11c40e6402381fa 0x179c10883308153 0x11fc17c885b14a2)) (q (w 0x143c4e38317063a 0x1df426d80e306ee 0x389c4c240e58896 0x6600c88830006) (w 0xf5a078cb5d12ed 0x2c9c1d582131d16 0x26a44b282351e4a 0x7c4cd8003130a))))) (q (q (q (q (w 0x52401289908317 0x22940c5892d004b 0x1dec40f8883001a 0x266c57a882b0e4a) (w 0x944414149803e 0x229473c892d004b 0x20ac3bd81490702 0x220c00f899b15ea)) (q (w 0x1b4c1218dfa8293 0x29bc73c82a3125a 0x20a42e78cb90b4e 0x266c3bd89cd13e6) (w 0x18ec3dc87af0f6e 0x136c5cb84fb0c66 0x25940a4897701c6 0xc4c288831352))) (q (q (w 0x5264d189ad0032 0x94496859307ad 0xc4c2800d114a 0x268c00f89ad1106) (w 0x136c5cb400d9286 0x18e4006897701c6 0x220c00189850292 0x364a189ad0032)) (q (w 0x2bd400184551309 0x1eba012c01f1336 0x25dc07184fb08a6 0x220c00684e1004a) (w 0x26b400c8003130a 0x29ac01482d6801b 0x172c55382e31c1a 0x7c062899b0c66)))) (q (q (q (w 0x3c42fb89a909e6 0x28ec3f38be90b1e 0x261440f882513e6 0x4f44bb40258006) (w 0x9457a899b003e 0x261400c800d1106 0x25da012c9ad0006 0x2bd44cd801f1bf2)) (q (w 0x40044188a2b13ae 0x220c006802509c2 0x26b400c8003130a 0x341bb8c6a801b) (w 0x3600189850032 0x90c57982e9000d 0xe0468f401990be 0x3c60ec8154804b))) (q (q (w 0x843008aaf0249 0xbd419e900f0a4a 0x29ba0a4c6f313ae 0x38444ee837f1a36) (w 0x160409487c102aa 0x62e31683ab075e 0x1c6c3bc8b3d2019 0x1d942928757024a)) (q (w 0x37c0688081103e 0xeac1d7858105ea 0xdfc2ea40818c5a 0x10744b2831b0176) (w 0x160c76c83ef042a 0x37c00189851352 0x137c2718ed907de 0x27cc3ed89c513da)))))))) (q (q (q (q (q (q (w 0x1cbc39b8a97139a 0x71c09189a90e62 0x26144d185831106 0x2292092c99b0006) (w 0x26142c188831922 0xa6417341958006 0x99442f822f03d2 0x37c0a9805b00be)) (q (w 0x6544ee83ef003a 0x26a44e284df09c6 0x160c44181c70246 0x250c4c289a305d6) (w 0x144092899b0006 0xdfc695401d801a 0x3b6477680bb182e 0x275c3e788371c22))) (q (q (w 0x743de89cd167a 0x48c4b280511336 0x268c2c18883038e 0x76001800d130a) (w 0x744bb80e309e1 0x26142c188830246 0xdc441401d8006 0x30c14c81a4806f)) (q (w 0x3e40da81450386 0x22946af8e2f0696 0x244c6e3830912ee 0x31d412e807716de) (w 0xdc3698243087e 0x26a44b282eb003a 0xc4c28943001a 0x9200ec883038e)))) (q (q (q (w 0x220c09180db0376 0x9600189850b26 0x34a40598cb512ed 0xc4c28025114a) (w 0x744c8800d1286 0x760ef80f0801b 0x1d4c528865d166d 0x17402f87150e36)) (q (w 0x2614713800c804b 0x370a006c8830006 0x217c2af80710966 0x6e40f281ef114a) (w 0x2ac42f4037801a 0x16b457380830952 0x20a439f87d7159e 0x157c0e080711056))) (q (q (w 0x4040a588a500a6 0x13f40b48f2f019a 0x18cc2c1803702d6 0x2614006801f1336) (w 0x15a442f40378006 0x2e543e8820f03ae 0x25dc2ac80e71d8e 0x14e006807f006e)) (q (w 0x1762ac8caf136d 0x25da02fcdc71149 0x17c0f28fad00ba 0x2614006807f0b06) (w 0x4ca02ec9430006 0x22940f28161019a 0x261401b805312ee 0x3403f81170006))))) (q (q (q (q (w 0x17c0f281fc806f 0x26b409a892d09b2 0xc4c2807f006e 0x17408b8943001a) (w 0x2340e183e0806f 0x6ac02a405385de 0x79403f83e51f5a 0xd9c2cf87051286)) (q (w 0xdc1c088a50006 0x8c44f4405d801a 0x1fc2b580070732 0x229402e836705d6) (w 0x344a180370702 0xbd400189850b02 0x119c66484fc80bf 0xbbc02980b080e3))) (q (q (w 0x72c42f807b09a6 0x24b403889771226 0x26144d4896500be 0x79402e83670006) (w 0x250c01b8381114a 0x3d40824037801a 0xde22c803680a7 0x130c4cd8dbb1849)) (q (w 0x344968003130a 0xdc4c88381135a 0x17403f811480bb 0x340f98003114a) (w 0x17601b89911286 0x26444a181010091 0x111468c80068093 0x180c4d1861700bf)))) (q (q (q (w 0x3a1458883410a3e 0x20e441888330ef6 0xbd461283b10b26 0x33dc496813509b6) (w 0x1fc0b58eef183a 0x174024898512ee 0x26444a181f30006 0x344dd800d006e)) (q (w 0x1264a180371322 0x17661b8aed1b2d 0x253c3bd883917c1 0x24b40248003130a) (w 0x250c1ba8e7c8093 0x261426180151336 0x11b445289ad0006 0x3402480371322))) (q (q (w 0x268c6e98018802b 0x147c5f486f30926 0xecc39f89cd13e6 0x164c4fc882b103e) (w 0x26b44d4896503ee 0xe042b180e709b6 0xc4c2801512ee 0x5a408b846d114a)) (q (w 0x1fc01b899103e6 0x3f6200cc00d0092 0x12401b899108da 0x250c0018985001a) (w 0x5600a89770032 0xa341a28bf5045d 0x25dc028805303c2 0x2294001898514da)))))) (q (q (q (w 0x59c4dd894308da 0x1fc73a80491d72 0x5401b8991001a 0x103c53689768033) (w 0x26ec4a180191172 0x1fc2368e75114a 0xc4c28049002a 0x3601b8991001a)) (q (w 0x260a00ac1bf03e9 0xc021897d2062 0xb43974019801a 0x18449e403782aa) (w 0x18449c404990fa 0x184435405390f2 0x1ee2af848680e3 0x20e43980611265))) (q (w 0x660e0807b0031 0x22740948081006d 0x1ee44f88910086 0x22347578b451129) (w 0x3dc8a300f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990909030104014900),(1,1761333),(2,1491011),(3,11812520072),(6,2031669),(7,14631420108),(8,15101255893),(9,508963389252010009),(10,47833118375965),(11,100616052646041),(12,131947905327133),(13,100609676443681),(14,17614360272525975631232482474752917524),(15,16644874453),(16,93097618525725993520513029),(17,1260136400556413894693608897968399239810031641),(18,1182079707477062203604678650597793804738240521),(19,3689691126248151072774),(21,16711950360),(22,1860048775423991895),(23,7932924201697455186054),(24,1099002018432000153),(25,720662262310944821),(26,12953264180),(27,279805582297411199889548951572),(28,132505581248665),(29,1441214007528095761),(30,8117526749872475127860),(31,9445602263833681199277),(33,2040039),(34,77380144812914873328042183),(35,262472003637472708848689463340),(36,136896378830872),(37,32039153918684608376176679),(38,117661971939383),(39,837766298922442804),(40,16175112405),(41,1121521658252230680),(42,136353804878006),(43,72542264296177069701111833),(44,1035937327917334664),(46,34155880939183128334188566),(47,1080995315497353352),(48,16711688345),(49,69520318686507427969802265),(50,132504439890055),(51,10268778631),(52,391859900516835357),(53,1122439),(54,118209782014004),(55,132502158188677),(56,1121502422301589528),(57,10268778629),(58,126039519665315235102122037),(59,1122437),(60,1117010915356762249),(61,5050914249679808943257961403482137),(62,1187977),(63,1253513),(64,2150190462954831009666436337704981),(65,1121512861085466648),(68,15369281588),(69,1008889889078911009),(71,34156213151735781605679149),(72,127008694263941),(73,3991987216445864941503620972782266136431878188),(74,279808000481118873212244410412),(75,136351656935521),(76,4169450606599632191550),(78,571691990604895075436296667885347641917457),(80,16040190086),(84,34156213156239383447969869),(86,586846449257846766231025156228),(87,131956026753228),(91,12483674284),(92,47525620721578902731620967879788421134),(94,11141415048),(95,12953460911),(96,103915527053364),(98,1117019165720191081),(99,127008962437172),(100,16711950529),(101,7748474770410060284051),(103,3568500366793346693032449944603238202729480198),(106,3911002507842330820637),(108,11363649242107861958661),(110,3210116310531607601177),(112,17614360242809067532637432951517421589),(114,1260136400556190763427656454570218709561286681),(117,508942495712190484),(118,29319550471423356597141528),(119,1121528813736173783),(121,84122639949876),(123,86321663205428),(125,117107988783156),(126,508963389520404559),(127,1107991623890296884),(129,84122639835188),(131,117108257234996),(132,86321663090740),(133,604179122219206931015874813977),(134,117108525670452),(135,117107988668468),(136,1080980466318450781),(137,8302030241950000717958),(140,1153027620096893103),(141,1396149973036507155),(142,119860593524838),(143,106115557081140),(147,1531277205459083332),(149,508963388916244540),(150,132504104517768),(151,135805055565988),(152,1153045212618481821),(153,508960090045980692),(155,279806489213199925879352508482),(156,100615582834820),(158,508963388580864025),(163,1121528813467656244),(164,2556488436820567262238759858657405248641180083629238460438),(167,1121512865716142134),(173,6267544375226615797937212406333493),(174,127008962699417),(175,68010010372108977739857972),(177,12987016787981905371153),(183,61964717119177838510112915),(186,69521056506748923063738393),(187,959364588843016244),(188,1085494518219137190),(189,16107044928),(190,9445746381770133455005),(191,15503515783),(192,1080990919531618510),(193,116560514154520),(195,4169419072053170143261),(196,1121499673590276148),(197,17614319707706768327846598584446427156),(199,391848905400557597),(200,11611185204),(201,3136216726102398369804),(203,954846690396577816),(204,508963388580839503),(205,846835615589746799793427546137),(206,1026937269984616503),(207,63639082472961876895771366305397448753),(208,15101100177),(209,7564052382712339865754),(211,1040453574142902404),(212,436893148346818585),(215,792354167407083650600694890521),(216,7181353014),(217,135800693096500),(218,121510330744989),(225,106115691372716),(234,136903559790678),(240,12282290311),(250,47833118375968),(255,124807187431476),(256,1116978479695929377),(257,18777495630921868630926595029641601063),(258,508963389520461894),(259,123709488226487),(260,1085494519158644788),(261,8892344059559652221088),(267,1315079681447600132),(268,1035927980860309638),(269,1098968479300739124),(270,1153027619761135761),(271,125905893957768),(272,477900169313334878615892697182),(273,1008892088639037473),(274,8855392018562783027225),(275,9798992004),(276,2150173130585465956271489454456860),(277,9002970472558433034292),(278,115456548321283046751174672),(284,15237402456538739040278),(285,12282355879),(286,11745419399),(287,15503581351),(288,15101280465),(289,15503646887),(290,1098981673440272436),(291,1040455773166428295),(292,16712122420),(293,72544072541014339292790897),(294,12819341489),(295,16711688304),(296,106115556941876),(297,1837526928459399234),(298,105015240130715),(299,125906363514932),(300,8892393607403165581487),(301,96768164659336),(302,11812520100),(304,671110017394835484),(306,11812503688),(309,1806001728584532012),(310,77380144821933068907086028),(312,9076694401208206639236),(313,292766415063351318),(314,508963389520183344),(315,4058720595963329880089),(316,4058720593213074628633),(317,4169428084752130940953),(318,508963389520199740),(319,8523364151436378562692),(320,8302003221452083880068),(321,11812520089),(326,11141415065),(327,125908376854675),(329,34156065577783193741475905),(330,15906218120),(331,69219305198679716030251061),(333,123159664394264),(334,4783663670329027200572989040990183928629477394),(335,27716862046),(336,118210855846020),(339,508960089374687264),(343,468430992873807919),(344,841870561786871402707760619572),(345,508963386433118233),(346,1085493414815014964),(351,382841706145644573),(352,508962289740382263),(357,1441187617906565137),(360,15089724909611687182352),(364,16174686383),(365,29319661151890547767713814),(366,129661205300309603727384597),(367,869299193969352849),(368,16174760113),(369,1603343596663906372),(372,12953460881),(373,16174817457),(374,16174686353),(376,4169428084752600760400),(382,1396163717401862163),(383,72543998654944558195810356),(384,12282388532),(385,12550823988),(386,12013690932),(387,837766298721116212),(391,1080982118807576628),(392,67706929840003439371952148),(393,3991987216445864941503620972687679548872335404),(394,436896998315434013),(396,1085494518890553480),(399,125909249589300),(400,103365100077108),(401,1098981675118133300),(402,1098981675118002228),(403,1098976176620339252),(404,9002857882567748780084),(405,16711606324),(410,1022571721747150195295640870967),(411,548888),(412,125906699345972),(413,14362550358),(417,132506520682669),(418,104465886920854),(422,954863183070994486),(425,1396149423549374486),(426,262462330902642123870004674578),(427,1117010915356762244),(430,9076649365211933098148),(432,1040449723704950919),(433,1098981675117879348),(434,127008761233591),(436,1085491217066770566),(441,28991782972),(444,169328750534676),(450,262462633392378466706752110620),(451,106115557187636),(453,103916399468596),(454,106115557072948),(456,227806659927586938473215590408),(458,2292174754798240078908346274676761),(463,869299192224423997),(466,520010941758198287806163772302619939651628),(476,1711561378957606989),(479,132504440307857),(481,1616854395546017857),(482,436896998315573313),(483,6510256193),(488,1008922871139590228),(494,132505447014553),(495,911231467481445198121057140781),(497,10551893428619433951249),(500,959370087005102132),(501,3137823),(502,3579082729298489434141),(503,262474421489161483201370275844),(504,423372451980984342),(505,130307430523052),(509,11074052148),(522,100616522317956),(523,876646),(524,1026937276964839556),(529,32040297760945562395926534),(537,963886875000094785),(538,1080950232232017972),(539,436899745752342553),(541,136896043286552),(551,13960265881),(552,391848905400557593),(556,6510092341),(557,31572876986934358538597803183298805792),(558,508963387104223285),(559,1013396238089912372),(561,1010273924179175291839989817410),(566,123707340333209),(567,703177750449056501326776868884),(569,596756620582851302725189484676),(571,1860113651978715223),(575,2292174755704676234238833057022001),(577,15906668685),(584,508963387104264217),(589,1035927981665927332),(590,1080990919531618450),(592,1196169),(593,1013428127953821748),(594,16711868468),(603,277330608654923736974124138512),(604,279806489213199925878949847106),(606,127007485730952),(608,16712106195),(610,1108003719592067222),(611,486435494503358489),(613,15973802119),(619,959367336212602932),(620,132504104657031),(625,1540282755445891091),(629,132506520756360),(635,100065759912069),(636,86321931657268),(641,16712114228),(642,77682487006841314181677192),(646,9076757451601110794292),(647,6267544374017579297858140974317621),(648,1396149973036736534),(652,123155570753623),(654,29319919527919614054105110),(656,67705601714963629851811860),(658,1711537186748645421),(659,1108018014988288175),(663,77380144848955765042036941),(665,6510313537),(668,15385007946422381330458),(670,53330005368857),(671,1013431976378736785),(672,1085494519158989007),(673,1720437186975506519),(676,123705595469876),(680,3579078225696647258134),(691,869299194304897169),(692,12953354385),(695,1098981675722113076),(699,74357940935341591244529716),(701,64685353205765261402497049),(703,136905305358433),(709,819690320177823768),(712,1026875694917255192),(717,16443416628),(718,14967029965),(721,16443547700),(724,1098981675453677620),(732,7822284231713457963033),(733,68915486841840082688155701),(734,1121499673590530100),(738,105563586043937),(740,53332488413213),(747,391859901187727385),(749,15385327713541937750117),(750,1098998719897116820),(753,279807698323500494243930701892),(759,129757741613220),(765,1098976177224319028),(773,3837386685925652897799),(777,73751559406502079957729332),(787,508963389520461884),(790,436896996771946521),(791,423386198091161625),(794,4169428083102863474758),(795,124807187562548),(800,124805576818740),(803,103363288014900),(804,1026937277233332422),(806,130307430383788),(815,2271904725501417417617634327117868),(821,131407076245678),(823,4169401057656674099225),(824,1098981675453546548),(829,1121500773101920308),(832,990910129816969268),(836,8892371099301170520241),(847,508962289539055671),(849,235302065684530),(865,1031422181739896884),(868,959351393092788276),(877,990910129816936500),(879,2097401),(903,1540282755446136851),(904,170427993604121),(905,1769950938648330244),(908,1751958533056086060),(911,135802303709236),(912,1878051627853185044),(914,3547445),(917,436896996973273141),(921,15532775520806256164884),(922,3514649),(923,3547417),(925,3318043),(926,508963389520265281),(927,3547421),(930,3547423),(932,208920095055925),(936,11252991316006586122306),(939,1819512527466643500),(943,210014103363639),(951,262471398990104467996261335084),(952,963875883843239997),(954,3137847),(957,3547447),(959,135802303840308),(960,4169419059958877970480),(965,3547457),(967,1031424930250530868),(968,32040223973969267557703684),(972,9076897063189559279668),(973,508962288934993997),(974,436896998315532343),(977,229254751731762),(978,231453774987314),(984,18740379517029239962648584),(998,116558702321757),(1001,53332622712861),(1003,3514721),(1010,3416421),(1011,3449189),(1012,508963389520183332),(1026,3481969),(1038,1098981673708707892),(1041,51177427936563469212387987540404125700),(1061,208914793111597),(1062,1035945575193837702),(1073,193520556802073),(1076,53330340741149),(1079,125908376657972),(1087,12618009843414642122777),(1090,851233662061699104),(1091,1085493419378278533),(1109,34156065577783193875439669),(1113,1040449725718257799),(1115,131957301805245),(1116,1116993323170717828),(1118,63140621979495804942315924278577897518),(1126,125909182669013),(1127,175926222905361),(1131,1121520016703365172),(1134,1026937276561793160),(1136,1121517267790217364),(1140,47834460512309),(1150,117110606028852),(1152,436896998315261972),(1156,74357940782199408342237236),(1159,846784538363160590171068751897),(1161,32040113279997874037760032),(1172,1010265461698437987236072407072),(1176,53330676531229),(1183,15089828501747556081668),(1187,1031441424602669108),(1192,436899746758975520),(1216,262460819450183652363227676676),(1231,1585320401456832537),(1234,9482729959504903151766),(1237,208912914063389),(1239,14227914836),(1240,3579082729299831693367),(1248,64685353205766360914108441),(1253,1080985420899664029),(1254,3383639),(1255,3383607),(1256,495449840583925815),(1258,25636380727),(1259,3416445),(1261,486442092378947616),(1262,454916894987231264),(1265,210014305050686),(1266,12544222866020157857817),(1269,23019110462),(1272,9002853371271070253108),(1273,3383679),(1274,3137917),(1279,5839167543),(1280,9445849982156366151837),(1285,1387137825643929625),(1288,1842030526073380910),(1291,486424498045157408),(1292,1153054010859307228),(1294,495449291633688608),(1296,140754200477909),(1299,508963389520125997),(1300,17181360182),(1301,3416405),(1308,28723347516),(1309,3449173),(1310,1099002018432434381),(1312,1031448024155627655),(1313,210013029670967),(1314,229255422681141),(1317,495431697299800096),(1318,4169459613248996737062),(1319,1400655222267109405),(1329,6715303975492518330420),(1330,16712106167),(1333,468429893161066573),(1334,47834460594205),(1335,262470492037476332793191841836),(1337,436896998315532341),(1351,1720437186975481918),(1353,13758939272),(1355,3416373),(1357,193521630584849),(1363,508963389520445520),(1372,3383655),(1378,8892402623948336406704),(1380,382851052867166237),(1382,16107708528),(1397,59379936641084),(1401,16644120592),(1402,208914793406556),(1405,50581897216029),(1412,16712122581),(1415,11806425167262682431505),(1416,3449175),(1417,1540284404982276118),(1424,27985150012),(1425,436900847075950624),(1426,436899746759016480),(1430,12987016787982039588881),(1431,1441187618577842208),(1432,23690199102),(1436,104465886683271),(1438,3514711),(1442,53332153114649),(1453,53332622614557),(1455,9445818464106672947404),(1462,12987016787982039916561),(1463,136349240860804),(1466,4169428086951623835713),(1467,73752924623181824370901077),(1468,414377899324776468),(1469,414377899324776473),(1470,4169450606599632306224),(1471,1085498366040080493),(1474,16712122597),(1478,132506520756388),(1480,9076879075184429613254),(1481,25503309916),(1485,5497521582871182499893),(1488,227055459901495),(1490,864776896871931929),(1494,1108003719121903763),(1495,959372834509135924),(1496,7674638256168789745806),(1497,9003092097790079803588),(1499,1396151622304055321),(1503,959372835784204340),(1509,414366903872970784),(1513,13208337187768711503919),(1518,1441187618107924505),(1519,4169459613798282952752),(1522,3579060210200840953881),(1524,210014305050718),(1525,73753330465096332945629348),(1526,7933050311282242281606),(1532,136351656370261),(1540,118210789040275),(1541,1117010917370028164),(1542,3468402264857574031380),(1543,382851052330000409),(1544,15237452002731776991271),(1547,33551491928950896100589612),(1550,91819959591047),(1551,508963389520183334),(1554,25636298807),(1555,34156213174254881670037540),(1561,87971467567237),(1563,208914793406524),(1566,16712081633),(1573,1080990368634101844),(1574,1035945576267300947),(1578,15237433991081509568534),(1581,1153054011731746992),(1582,1121512867729408024),(1586,47834460299289),(1587,72543371280973725853818933),(1591,105565801275548),(1592,193520556703769),(1593,1108016912255041711),(1596,13208364209916567396390),(1603,391848905736060960),(1605,1107986125593821247),(1606,47834259267606),(1609,132506252263560),(1610,391859900852183065),(1613,1153045214429700129),(1617,819740898450972726),(1618,1035913683047817277),(1629,72845455269985343655870496),(1631,12986944723789992697881),(1637,436899197338763296),(1644,436900847075967008),(1659,8855333459677899071624),(1660,25502244924),(1662,25635987503),(1664,127008492937426),(1666,1396146124343336982),(1667,4237604390517326476888680223311675832863342596),(1668,32039153918684608174850087),(1670,227056533905495),(1686,5497553122913793253398),(1689,25502916700),(1690,9150584977888808198276),(1696,127008492937429),(1697,127008023117960),(1698,136355616866513),(1701,53332488454176),(1702,1040432131183263807),(1703,46733606707229),(1705,1724912745834553363),(1709,1585320401457291296),(1710,436900846606204960),(1718,229253879316557),(1723,210014103412791),(1729,436899747228778528),(1737,886461786031288140784654999584),(1742,508962289404796983),(1743,13208337187768711651407),(1746,208923115626588),(1750,486442092378431513),(1751,16712081601),(1755,34156176199688194714189870),(1760,29319919527919614859411478),(1762,118209782268051),(1766,1112521064725446852),(1773,122060220457095),(1776,87971199090823),(1784,1099008066954502308),(1791,4169450606599632306256),(1794,1153054011597529264),(1797,122060220211335),(1798,13134590746619634556964),(1803,12617964804669589348377),(1806,1108009217821393103),(1807,1098999269653364869),(1809,47834259267609),(1810,127008694296791),(1811,47833118318617),(1812,436879402572398614),(1814,423374103261970464),(1817,1261055727976554521),(1820,1013396238090027156),(1825,382841706615406621),(1826,6715317457704769298486),(1828,4058576463180920496153),(1832,7895909108658213396501),(1833,436896996973273113),(1835,945817323322278858333910212652),(1838,1585388575674605662),(1839,2150158270771006118243476835762205),(1842,62871263855893024783581320),(1846,9445854496203031314486),(1850,132506252247176),(1852,170427993727001),(1854,508962289069072444),(1863,1441187618913443865),(1867,1121520014487715894),(1869,8117288054694580748349),(1870,46733606518813),(1872,16711983287),(1877,208913987805229),(1879,16711852215),(1880,136349642924065),(1886,486442092378890272),(1888,495449291633631264),(1890,136905774383158),(1900,1585320401457225760),(1909,1085494518890553540),(1910,210014103674967),(1913,123160269398222),(1914,53330676514848),(1925,702645111263600673),(1927,1121517267790217412),(1928,47834460594201),(1930,56628540252207),(1934,9482639878712101863560),(1942,208914457567291),(1943,87971199082632),(1945,508963389520199728),(1946,115456216144786130077171756),(1947,16711983319),(1951,9076667379610442629270),(1958,3579060199205053530137),(1962,2251609936497299083896645445173292),(1970,436895897461628953),(1999,1013398437112578076),(2003,47834460569622),(2006,959354692097482888),(2011,210014304714799),(2014,188022595969046),(2019,1116971878934913049),(2021,1116978479696093205),(2022,1085494519159070935),(2025,1013422629388877957),(2029,382851052665544724),(2035,5571353610007513546817),(2041,712759),(2047,47833118375961),(2048,1720437186975457367),(2050,108202919607636519708975187),(2064,262472003526792244406902038574),(2077,210014305050679),(2080,176477925023799),(2082,136905305620672),(2083,136905305620545),(2084,68915856087475428927258678),(2087,197369719693367),(2096,8855446084306689687696),(2097,11806425149669824995345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695618 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2274030845d111d 0x23600688610086 0x22347578a7318b9 0x2184030888f011a) (w 0xc44b800d00f6 0x218203dc0191146 0x1ec2e28061038e 0x282a00cc00d0032)) (q (w 0x38cc17a8731152e 0x3abc64a896a80f7 0x226403d89210702 0xc00c829b12f2) (w 0xcec43a4019801a 0x27cc19a89e280f7 0x163c6db408d8ca2 0x2fa4800875f0dd6))) (q (q (w 0x1d9439289f31056 0x194417a8f15062e 0x250403088808157 0x2c60c7892a80c3) (w 0x141c080db0155 0x245c021893b0056 0x3400180c9126a 0x1a44b740b382f6)) (q (w 0x32540154069924a 0x3abc06489351266 0x2cc1c0800d0006 0x3ac48f40b38032) (w 0x2ee001833b1ca2 0x30e4ce80d51249 0x1e140a88129035d 0x28e4590805b0e6a)))) (q (q (q (w 0x9042a581a1088e 0x5344668297081a 0x143c20f882281ab 0x364c22e89272092) (w 0x291410a87850fde 0x187c31987e9144e 0x74406180d50b76 0x141e0838101b6)) (q (w 0x6402180bb0056 0x2ca061c0b3001a 0x325448e40bb8176 0x10c034838108ba) (w 0x3406180bb0056 0x260a034c0b30032 0x2cc00180690162 0x25ec2b1829280d3))) (q (q (w 0x2c64bf897d12d2 0x12a05dc5d712dd 0x293439e827506f2 0x25144b6808f02b6) (w 0xe0464a8c4b12e2 0x2c401580bb01b6 0x3abc19680430006 0x25d2025c00d1d42)) (q (w 0x3abc025898314da 0x64006800300d2 0x324006404b8166 0x3abc22e888c80d3) (w 0x223c0068043113a 0x1174451408f80d2 0x2c64478043113a 0x3f42b0855301c9))))) (q (q (q (q (w 0x2e1444d802b16f6 0x2254058888d0d9e 0x22740018897011e 0x227c448800d0086) (w 0x228c00c8069111e 0x1adc5d940198096 0x1b0420684471e1e 0x18cc2d085e28097)) (q (w 0x10344bd81370b96 0x19444bf894907fa 0x4dc6e6897a80d3 0x2524283854b0aea) (w 0x22aa047c6b312fe 0x10344bd861f00d2 0x3abc584891f011e 0xc4bc897f12fa))) (q (q (w 0x3436080190086 0x8458983ee80d3 0x138c17a812910fe 0x14f449240218b02) (w 0x23e75780431312 0x1d2442c839f19f1 0x4a428880210732 0x12c01189228043)) (q (w 0xee4002854b0a9e 0x1f4493883113ae 0x1f5c5968eaf108e 0x16043288eed106e) (w 0xee4596802110c6 0x1c944eb8b110fae 0x20cc41b877b0e6e 0x160477688391062)))) (q (q (q (w 0xacc49040218ca2 0x6404780211d5e 0x272a010c069001a 0x12c221884d0852) (w 0x10c206828f0942 0x1cdc4e6819a8047 0x77c15387db0f9e 0x15c0bd404b86ee)) (q (w 0x34010898f1d5e 0x1ec2c1829a8043 0x1c202bc0210006 0x14c36f870b1156) (w 0x3abc01080490876 0xc00680190046 0x1cac492405380ae 0x3b449140698086))) (q (q (w 0x1a431384f3030a 0x8c02b805306ee 0x1ec00c800d1d5e 0x14e00180210536) (w 0x84029904700c1 0x11744be4021801a 0x114400680430006 0xe9c1ce8d0880a7)) (q (w 0x1a6360803080af 0x18e0218063122d 0x8475780c900a6 0x289c02b4053801a) (w 0x248c824827d183e 0xddc0298925124e 0x3abc01180c900c6 0x8400c80430006)))))) (q (q (q (q (q (w 0xac0104023801a 0x2202011c00d0046 0x260c0bd80691c4e 0x3400180210046) (w 0x27044bc40218032 0x14e0ba89888047 0x15e4358ea110f1 0x10c4be85590025)) (q (w 0x34001802112d2 0x25ba009c00312f2 0x213a031c0430cde 0xd9c1cc81dd0ace) (w 0x2514055862d006e 0x20449980630252 0xde4a2897100c6 0x8840e1821f12d9))) (q (q (w 0x213c174807d05be 0x2fa441b87d7165a 0xdc48e80718b02 0x345a280631266) (w 0xde00980210032 0x18e021813d1311 0x34009803712d6 0x275c68340138042)) (q (w 0x20c4257841f1456 0x35c07482f10c6a 0x4cc2c081991dda 0x10ec2ac84db0ca2) (w 0x1ec01080830092 0xa6c00683370006 0x72009c0030026 0x3d944a289710246)))) (q (q (q (w 0xf44011401d8042 0x4c7b280210006 0xb1c33b88bc806f 0xa743c48829079e) (w 0x24a42d7893f0956 0xa9c2a780370096 0x34406f837703be 0x14c4b88945003a)) (q (w 0x8400180230086 0x7600680131eca 0x7401b804b0b55 0x77c006804300a6) (w 0x3d944b880030046 0xe5200ec0210026 0x25344c5896b038a 0x840018023003a))) (q (q (w 0x3b448e401d8026 0x640c2800d18ba 0xa6c03d8a730042 0x4e009801d0006) (w 0x3f9c0b3401d82f6 0x44403f8b79019a 0xc4c1897509b6 0x844c7801d18ce)) (q (w 0x4c411240138026 0x3438080210032 0x3404189330026 0x1c04098401d8042) (w 0x24ec09e801c806f 0x32400189350086 0x2f7a025c013001a 0xb0c1a0851f0bfa))))) (q (q (q (q (w 0x20cc003877b1622 0xec42548c1d1072 0x89c3288593184a 0x33dc79782f5088a) (w 0x30cc03f8917022e 0x21b47cf846d0066 0x24d449d84db0096 0x3402180030192)) (q (w 0x740098019030a 0x25f42488874803b 0x3402180030676 0xaa025c01d06ee) (w 0x4c006804b1c4e 0x53c439401d803a 0xdc474892a8057 0x844ba8e271282))) (q (q (w 0x7400680031306 0x5aa010c0130032 0x5c03f892b1736 0x22040f3888100c2) (w 0x260c010806106ee 0xc00c8013003a 0x36bc49a4013801a 0x5e00680130006)) (q (w 0x326c521401988b2 0x152c3c288310792 0x247c1d1810b00ea 0x1bf451086b30d9e) (w 0x4c360801912f2 0x25a400b800d06ee 0x30f401140198006 0xc0068013002e)))) (q (q (q (w 0x315200bc01909e6 0x16044e68d0d121e 0x1dec41b81488033 0x1ef459e872f0eca) (w 0x4a443f80190f8a 0x1b7c006401d9e2a 0x762c0801c8043 0x14940ab80d91301)) (q (w 0x207c397876503ba 0x641d5818b083e 0x18b4040801d1e2a 0x24e448b82f50252) (w 0x24ec49e80511d5e 0x1bfc49b892f1266 0x4c00680430042 0x36bc0094019802e))) (q (q (w 0x1dd437d401d801a 0x193c2c983b11cf2 0x133c0288a3d16be 0x288435986cf122e) (w 0x1bf400e89330d82 0x3400980170032 0x5c07183108033 0x3461e8019003a)) (q (w 0x5e00b8e270026 0x4047d68e5d11c1 0x2d6c41b888f0fae 0x160448b86b313aa) (w 0x21b403f8eaf1612 0x93c001801700f6 0x116400680130cda 0x24cc395802a8033))))))) (q (q (q (q (q (q (w 0x4c336824f0032 0xc00b807b001a 0x5c61e829a8033 0x64001800d0026) (w 0x28ec1fe81268033 0x106c0458825077e 0x15641e289130dda 0xddc43e83370536)) (q (w 0x4c336824f10da 0x5c03d8019001a 0x340098c3d0006 0x5ac08b8d2c803b) (w 0x244c44781b90066 0xcdc03f8581062a 0x1564009866d049e 0x12400c800300f6))) (q (q (w 0x146400e800d002e 0x74001801700f6 0x7453985188043 0xc00b807b0032) (w 0x4c0068c3d0042 0x91c35c83608007 0xbac096825d005e 0x165c007400d8486)) (q (w 0x50c1848f3e8027 0x9046a140178daa 0x1adc13f40199c4a 0xbac562401d86ca) (w 0x13ac2cc80128043 0x11ba009c07d0a7e 0x13bc70e40238aca 0xbe3688181093a)))) (q (q (q (w 0xeea019c6051aed 0x371406583490476 0xde36a830909de 0x15da024c1410a19) (w 0x2fc05b404b8006 0x1034097835c80a3 0xc19c83010112 0x18631b85ec80a7)) (q (w 0x2eba03ac3050455 0x293c5db40818006 0x1d60018074811f 0x122029c1e100a5) (w 0x12600186d5020e 0x97405e824d1671 0x14c11340ab83c2 0xc044a385a300ea))) (q (q (w 0x126a029c0030112 0x104c63788b70d1a 0x6cc09785ed021a 0x2e143bf86df0d62) (w 0x7c02185a30112 0xe1c18340b18006 0x1b7436f877f07b6 0x15c400040b38006)) (q (w 0x2cc05840bb8006 0x168c0448075044e 0x7e001801f10de 0x7a03ac2311915) (w 0x7e460e401f80a6 0x16405e821900ca 0xad4044815d00fe 0x1cc10c40538006))))) (q (q (q (q (w 0xf040294065844e 0x14e03d88830b3e 0x111454980a720c1 0x99405e80591bb6) (w 0x57403f830f00ca 0xc04485a30436 0x220c03d80530b3e 0x29e150844480a7)) (q (w 0xc43a80351269 0x220c01a89428163 0x14e00180530167 0x7c4bb879d1259) (w 0xa54030405380a6 0x22413285a30522 0x14c05940618006 0x191c11340538006))) (q (q (w 0x2ce0018251103a 0xc0c132806100a1 0x94417f832300d6 0x14600180890b46) (w 0x18600f855912ed 0x28ac4eb8b930561 0x12c432f40bd8006 0x32fc6bb8cfd045a)) (q (w 0x1e143e88831165e 0x33646658585017a 0xe8c1b3836d06f6 0xc04481df1796) (w 0xc8431b8b76817f 0x2fc4a182510187 0x26a400f89770b46 0x32e00180610112)))) (q (q (q (w 0xbac132806b0165 0x2ce00180890b46 0x30e00185a30185 0x24b402980050195) (w 0x18421b40cb812e 0x369431b40619286 0x27941fe831f0bde 0x58c3e88a2b13ae)) (q (w 0x22942b4855b10be 0x19b400f897700a2 0x32c03080030112 0x1412029c053125a) (w 0xc2d1808900fe 0x18636f8b850d62 0x32e00f887312ea 0x184436879d10d5))) (q (q (w 0x93c0298f3700f6 0x93c82280530196 0x1ea030c0530b3e 0x15ba065cf371362) (w 0x15ea068c0030716 0x7c499801f1e6e 0x2f944bf80be81ab 0x93c06a8f370ab2)) (q (w 0xd9c16e8a38817f 0x160409480c3181a 0x15640448f37126a 0x35405f8003127a) (w 0xd9c06140bf849e 0x22479b891f1b06 0x7c48e834d00a6 0xd5435140d58006)))))) (q (q (q (q (q (w 0xb741bd85ff074e 0xf1466c8ec101a6 0x77c2c089011b06 0x352069c00309b6) (w 0x93c05f891703be 0x1860298061000a 0x2fe00180890185 0xf04061c66d0afd)) (q (w 0x14c030801f0106 0x20c2ac80ca8107 0x1c3c01340cb80a6 0x35b4588841f024e) (w 0x20c441986351456 0x136c2a185810266 0x10ec2e98f3700f6 0x18402980830196))) (q (q (w 0x14c0618060804f 0x9c2c580838782 0x1f3413b40278006 0x3cdc0288969112a) (w 0x10c336801f1896 0x6a2061c01f1266 0xd9c44b88510966 0x24d405f80510ad2)) (q (w 0x1564044866d04f6 0x2272065c0031e6e 0x31341b38251181e 0x156406580bf1276) (w 0x30c021801f1e6e 0x14c01380610106 0x30f44bb40278006 0x9c00f897512d6)))) (q (q (q (w 0x186001832680a7 0xe32041c0030649 0xc19440c38006 0x35600183208197) (w 0x3ca06bc0030219 0xc07d40d98006 0x37e001810281b7 0x85a071c003021d)) (q (w 0xc28140e58006 0x3a6001859a81cf 0xc02075c0030b45 0xc18140ed8006) (w 0x3ce001838a81e3 0x16a207ac00314c5 0xc2de40f98006 0x30600180c081f7))) (q (q (w 0x622080c0030491 0xc08f41038006 0x42e0018646820b 0x184a086c0030bf5) (w 0xc31b410f8006 0x45600186408223 0xd5208fc0030ce1 0xc0bb41238006)) (q (w 0x49e001867a824b 0x1a02098c00306c5 0xc36141458006 0x52e00186c88293) (w 0x1c7a0a7c0030db5 0xc3bf41538006 0x56e001878e82af 0xe120aec0030f31))))) (q (q (q (q (w 0xc40e41618006 0x5a600184a282c7 0x235a0b5c0030949 0xc47e41758006) (w 0x606001890882ef 0xcaa063c003018d 0xc18741898006 0x63e00182608317)) (q (w 0x82201ec0030079 0xc5df41958006 0x600180008333 0x13e207bc00301ed) (w 0xc083419b8006 0x6860018250820f 0x4220d4c0030869 0xc0af41098006))) (q (q (w 0x6ae00189f082bf 0x2220a3c003028d 0xc01a40898006 0x6b60018244806b) (w 0xfea0d7c00303fd 0xc00d41b38006 0x64600181908037 0xad20dcc0030435)) (q (w 0xc19c41bd8006 0x70e00182568383 0x15220e2c00307d1 0xc22f41cb8006) (w 0x73e001831e839b 0x3fa036c00300d9 0xc26b40ff8006 0x13e001804e83af)))) (q (q (q (w 0x162a0ecc0030b21 0x290403240038006 0x77604480eb0372 0xa6c0f2cf371321) (w 0x19403380591926 0x17dc01380eb0372 0x2e41f140598112 0x1dbc129873b013e)) (q (w 0x233c0e48a110eae 0x154c2b0837b06da 0x2e60358444813f 0x97424d82bd18b5) (w 0x220a0e4c70305d6 0x16443b81e9987a 0x2fac0974059804e 0x3ac08086b102ae))) (q (q (w 0x1644d681018112 0x2624021899080b3 0x268a097c059004e 0x2b220abc0ef1f9a) (w 0x6f40e788a507fa 0x1ec61e85cf09b6 0x1644d1805302ae 0x30f44a1812f187a)) (q (w 0x220a029c12f006a 0x164029887b0086 0x268402189ac80a7 0x792029c05900a6) (w 0x1f40454059804e 0x97402d82310f62 0x34417083a304ca 0x4a40a680eb0112)))))))) (q (q (q (q (q (q (q (w 0x9c4b580dd1132 0x93c49b408b803e 0x264402c89790116 0x22e0298027131e) (w 0xf2479a83eb013d 0x27e2b081db0596 0x42407b8b6f014d 0xb841b38cba814f)) (q (w 0x76c05381ab0196 0x2e34009815f10be 0x2240a680eb099e 0x22c02983a301de) (w 0x275c69980bc8027 0x229410082be817b 0x7c4bb801301a3 0x22c0778053029a))) (q (q (w 0x190c025811c8027 0x1b442938df1016e 0x268c2e781950a82 0x89a025c08901d6) (w 0x30f402a40dd8212 0x4e0458013003e 0x250c02585f70391 0x22c07780130112)) (q (w 0x3be61e89428097 0x16c2b181bb0721 0x9944528fcb09b6 0x2cc4c28977026a) (w 0x5340448c3d05d6 0x4c02580ef003e 0x250a009c0530116 0x26b2025c93b0086)))) (q (q (q (w 0x3232045c0131e6e 0x7c4ba84db0252 0x4c045898302f6 0x684041401380a6) (w 0x24ac61e892c80a7 0x4e01380131242 0x22e009866d2089 0x158c64a8367017d)) (q (w 0x264404580511132 0x19b414d897912d6 0x7c02c80270026 0xd9c08885ec804f) (w 0x16637486ed0c62 0x9c0ee8f371105 0x9c009866d005e 0x7ac831885e8117))) (q (q (w 0x34441c8a010f16 0xf041d189e30e0e 0x268a059c14d0cda 0x2fe79b80132076) (w 0x2fc41889d700b1 0x250c02888a50ac6 0x3ac4bb89a30166 0x224009866d003e)) (q (w 0xbc04580271e6e 0x9e01380130cda 0x155426e81710a71 0x5d44bb402f8b1a) (w 0x5d443640519266 0x5d44d140599106 0x9c02a408b9276 0x4c3368101003e))))) (q (q (q (q (w 0x1560ea8984804f 0x79c0e6807902c9 0x19b408040798336 0x4e013892d0026) (w 0x3ac0ad81b9044d 0x2ac013c0130112 0x4c0e080891106 0x2ac01380568167)) (q (w 0x22419685d30166 0x221a02bc0130382 0x1de5c6828100ee 0x2ce00f8f3712ed) (w 0x30f44b585810fa5 0x63c059896912ee 0x22400f89750156 0x2fe00981c10386))) (q (q (w 0xea479a808710bd 0xd641a48c0b00de 0x8c1a180b7069e 0x1cfc51d850107fa) (w 0x64c1b988251062 0x3341b386ed017a 0x268c4b2801b0386 0x3044528563018e)) (q (w 0x3b4044835d0476 0x26b400981c10daa 0x2642011c0bf1e6e 0x1e42037c985168a) (w 0x28ec25b89e5010a 0x15f40c9882508d2 0x252444b86ed0916 0x15645928b230362)))) (q (q (q (w 0xd9c19685d31202 0x6c0e180cd0382 0x8c05f80570026 0x2142908978810b) (w 0x8ec06081c3019a 0x8c03786cf06ba 0x3b40448057017e 0x89a02bc0130382)) (q (w 0x70c076814901ee 0x3f6c452406f8026 0x261426d80ab00de 0x70c06681c10112) (w 0x21605f80230026 0x6a426d8fdb1145 0x21461e80ab1306 0x22405f802300ae))) (q (q (w 0x4c0e180cd0382 0x41411d825c8047 0x25d4499805785d6 0x4c0e08089003e) (w 0x2e946a540858046 0x9c4368367126e 0x1b4037888f0ac6 0x4c0e086d501fe)) (q (w 0x1da043c0850046 0x3fc4a08087099e 0x4c0e080890daa 0x15c4a140778046) (w 0x21b45d28900810f 0x1bc02b8935126e 0x70404480ab004e 0x8c00981c3019a)))))) (q (q (q (q (q (w 0x8c0bd8077010a 0x22461e808680af 0x15c01180130382 0x3fc36789ac80af) (w 0x70401180571282 0x3a844bb40238026 0x4aa00fc013003e 0x2cc4d188a50ac6)) (q (w 0x31c036806f1e6e 0x4c01181c106ce 0x116c126825a80af 0x224013806703c2) (w 0x6c01181c106ce 0x261400980c71346 0x4f4011407780ae 0x4c06389a3003e))) (q (q (w 0x1dc4418057130a 0x250a011c0131d42 0x70436a80ff1e6e 0x229202bc0230026) (w 0x6844c28883192a 0x7041b38943006a 0x7c02b80230026 0x21b464a888e80ef)) (q (w 0x2ac49a802700de 0x7c03b86cf01fe 0x7041b3802300ae 0x20a009c0130112) (w 0x3ea00fc3670336 0x21ca011c367041e 0x6d2013c933006a 0x14ca01cc14f0072)))) (q (q (q (w 0x223a02bc14f0a96 0xe402b80030b92 0x26b4441814f0a96 0xe64bb899100f6) (w 0x5cc051854f12a1 0x9ac3ad873905a6 0x46c68281b70e32 0x1e0c3bd8745165e)) (q (w 0x9cc5d0883906f6 0x275477a89311c52 0x26a41d181210b0e 0xe44a181df125a) (w 0x4c411340399322 0x89a02bc0e902ee 0x182037c0db01c6 0x1de07480e30366))) (q (q (w 0x302c11380db0301 0x25dc074806d00ee 0x261401c80ed0daa 0x36c0a181808073) (w 0x3b40368077044e 0x24b203bc6d501d2 0x53c2a5899b0582 0x24a042c0131106)) (q (w 0x1d141a981b7092a 0x2dd482788390ef6 0x31432885cb151e 0xe8c4cd89a91346) (w 0x24c445240878026 0x350425e8ef3028a 0x217c1d18af3010e 0x77c59782cd20c6))))) (q (q (q (q (w 0x161c5d087831d1e 0xe4042892d0242 0x250c4c8898512ee 0xe64c2897700ee) (w 0x36406f82a111b9 0x216009807f02ce 0x99408a86891a85 0xd5c06f81b300ca)) (q (w 0x1fc042813f0276 0x2c3a032c88309e6 0xe8c0f1885f2082 0x2146a788a4810b) (w 0x264444185870316 0xe44968065135a 0xf34052815880cb 0x2cc43c1872f0b5e))) (q (q (w 0x2160ef83a31742 0x21e53782c51495 0x24b44c88559086d 0x1964a1803900ca) (w 0x6c1d485871ab9 0xe403289431322 0x6cc06a4039930a 0x4b2044c22700cb)) (q (w 0x15a051c06b047a 0x3b436a806d01fe 0x89c071806480af 0x2960d4808880cb) (w 0x89a044c1770111 0x1b40c881b3002e 0x3a406b8052802f 0x1960bb806480a7)))) (q (q (q (w 0x2ae066811702b9 0x2ce035817f0259 0x1c8205ec23f02f1 0x16ac4ed87d10bbe) (w 0x31607b80dc817f 0x64407880a3016d 0x2040d080530112 0x5144bb408981ae)) (q (w 0xec466c854b0ab2 0xd444181c70b0e 0x11cc22040c79322 0x1ac21680b30146) (w 0x2600982eb0012 0xcb44c880c7012d 0xe9400689a2812f 0x2ae44f98371135a))) (q (q (w 0x18cc05f88a5005e 0x1f443e78d4b0c7e 0x156475e80cd018a 0x25dc06a89dd1ab6) (w 0x5c0e3858701fe 0x24b436a806d00ae 0x220c4d48965012e 0x4c4c8899b006a)) (q (w 0x3992006c039130a 0x26c254885f05d2 0x1f5c0db8c711536 0x1bdc41c88370e8a) (w 0xd444181210762 0x6cc05080ac805f 0x15a434c80090d36 0x26175807d09a6))))))) (q (q (q (q (q (q (w 0x2c2201cc16b0019 0x38b41b3809782a6 0xcec43a83a303be 0x3421980d70b0e) (w 0x2840c4891e8143 0x2860068039126a 0x225c785877110d1 0x28401c89350676)) (q (w 0x340b589788143 0x286006824f0142 0x157c3598001112d 0x25a409b8b090a96) (w 0x25ec02a89490972 0x25e4050801312fe 0x266a006c00d0072 0x11400740398026))) (q (q (w 0x1fc1ee8d45088a 0x41c07485dd0026 0x22942af83ec801f 0x220c4bb800d001e) (w 0x3438489430f3a 0x12343a8400f935a 0x16bc1698ed91f7a 0xa141548b3113d6)) (q (w 0xe8c0ef82db010a 0x26a44a18f4d04f2 0x4a419680050b02 0xa0a007c00d001e) (w 0xa32022c23b05b2 0x52c20a40858366 0x494087835b068a 0x43409c8045016e)))) (q (q (q (w 0x3a408381d7038a 0x48c3d1404581da 0x2d43e8865d0c7e 0x3b0475e8cd91b82) (w 0x136c2ac89011ab6 0x16042e5804512ee 0x6c4cd88831352 0x1160098943125a)) (q (w 0x1b4c1a580851171 0x3b402289a30486 0x344d68883125a 0x1ac01e4045801e) (w 0x3b40748061000e 0x360c2a582d90476 0x35c092808306ce 0xf6076800d01d2))) (q (q (w 0x34c3e784771345 0xf44bb85591ab6 0x24b40ef87d3114a 0x1144d489ad1286) (w 0x3e0068581001e 0x6d41f984bb04b1 0x494000810d05b2 0x1acc35a801301ae)) (q (w 0x32000c0e71612 0x4722403d9fe6 0x160475789171d5e 0x3abc4954045801a) (w 0xf4007804500c3 0xae1e3802a808b 0x39c0158a65122d 0x24941a680d28057))))) (q (q (q (q (w 0x2dfa042c927123a 0x30457582e118e6 0x286076836701e6 0xbb412a81fb0345) (w 0x78422080070832 0x63c2508271024e 0x3e404181630322 0x16bc25480a10206)) (q (w 0x160437b88370fae 0x1b3c07680e7001a 0x20a050c013112a 0xd1c062823b0182) (w 0x22540508399024e 0x28636780ed01ce 0x156448080ab1b81 0x1b3c050858109b6))) (q (q (w 0x16043e981df010a 0xac0a680e70086 0x3401585b9001a 0xac3858e6c8057) (w 0x3c073803d008a 0xae01a8882801f 0x14741a883831ea9 0x2c8c4ee8cd9143a)) (q (w 0x16040e9855f0aa2 0x26b404488a4807b 0x4a44d4899b007a 0x3419680050056) (w 0x192022c013001e 0x13640e9855f110a 0x2b34044892d114a 0x3400780450056)))) (q (q (q (w 0xac5a28976808b 0x93c007800d008a 0x78c7d6400f801e 0x2db4032885f00ce) (w 0x2bac45287d706ce 0x290c1d187d3106e 0x220c01c86331286 0x394c4a140458b02)) (q (w 0x116007800d008a 0x189c5758d4d1345 0x35c11d808306ce 0x1f4c07688a5024a) (w 0xe43198943125a 0x3c0068581008a 0x27fc4bb404581d2 0x24b400d8ebc80cf))) (q (q (w 0xe4319894312ee 0x3402280670b02 0x3abc4914045801e 0x1b7c02240678026) (w 0x116007866d0e16 0x58c25081c7005d 0x266c01e88a50342 0x4a407485811352)) (q (w 0x14006800f0056 0xbe0098045065a 0x24b40cc8dad1149 0xac01780390c66) (w 0x114007800d0b02 0x12a405c8064805f 0x8146ff83670836 0x10ec31986270c3e)))))) (q (q (q (q (q (w 0xf6009858103b2 0x267c35a80531135 0x264c01687cf1612 0xf0401e80430b02) (w 0xa1416840538026 0x2df440f84b308c6 0x187c157802d1bfe 0x227c44e802d8c4e)) (q (w 0x18cc19680050b02 0x68406b8096810b 0x18cc6d680850113 0xf4021858100a6) (w 0x3abc44640538782 0x19c3198dad0112 0x14c1e0803d0b02 0x114007800d005e))) (q (q (w 0x220c2a1843a805f 0x65c57a881f13e6 0x4c01a83c103b2 0x144c4ff804c807b) (w 0x3af410e8fc6809b 0x36b44bb892d114a 0x1c1402680390c66 0xbc01e866d0b02)) (q (w 0xe6006800f008a 0x4c4b6827b1325 0x25c4016896e809b 0x1604196800513fe) (w 0x2252016c04d0c66 0x36b413d891d00e2 0xb42c0804d0c66 0xbc01e80390086)))) (q (q (q (w 0x3400780450782 0x3fc066811e809b 0x26bc76289250266 0x10c01680e7009a) (w 0xf04017803d0072 0x3e006800f008a 0x27cc11c8033067d 0x3c14d8129139e)) (q (w 0xb61d1800d0a26 0x20c00380f1009d 0xd9c066805b00ca 0xf240aa81590586) (w 0xa6c09480e9165e 0x24dc1d1800d0a26 0x4111402f801e 0x1e0c0068519005e))) (q (q (w 0x10c4c4802d0e5e 0x2482000c00f126e 0x263c4c880011d5e 0x3c4c84001801e) (w 0x2bd2000c001049e 0x162404c80cf0452 0x182c3c1881f0e5e 0x2534016862f0746)) (q (w 0x3f431984f31316 0x34289829b0252 0x26244c3861f055e 0x400789910086) (w 0x1454608402d8026 0x23414f8c7913c6 0x19442e58ab913e6 0x264402189890c3e))))) (q (q (q (q (w 0x340078001130e 0x155c72f402f8026 0x2a410780811132 0x2bd461b8e0d07be) (w 0xbc40f87e30ffe 0x2534157802d126e 0x3407e86331316 0x262430f86510b96)) (q (w 0x3c4c389910086 0x278a016c0130002 0x2ae44f98c7900ea 0x10c4c4861f0ca2) (w 0x1b3c0768001130e 0x3c4c8802d1242 0x8c706402f8026 0xbc40f87e3186e))) (q (q (w 0x10c4c4802d1242 0x261c00086331322 0x24da000c013001e 0x136c289829b1c46) (w 0x3c006800112d6 0x8e0078991049e 0x25ac01180631321 0x144c007829b0002)) (q (w 0x30f44cd4001801a 0x3600989990002 0x53a007c37d0029 0x6fc4bb8bcb0a96) (w 0x1e44528d4f06fa 0x8e0b580158002 0x1dc00d8e9d0305 0xf0403c892d114a)))) (q (q (q (w 0x8e011816b0002 0x2292016c19b1c71 0xea44bb802d1c86 0x24b400d80490282) (w 0x7a4440402d8002 0x8e000807b0046 0xfa010c4cf0041 0x51c4a1402f8186)) (q (w 0x2c402c80351282 0x352011c0010046 0x89c17081b301e6 0xda019c0c506d2) (w 0xce06280330286 0x133c048842b0039 0x40368032803b 0x684105817c8067))) (q (q (w 0xe6175870303da 0xfc41b3816d0349 0x18c42418579142e 0x11342b9852f1432) (w 0x4267801104da 0x3040b7403d8026 0x2f45b78649098a 0x24421583191dd6)) (q (w 0x133c05380110da2 0x18f479a403f8026 0x275c4f980458dd2 0x3a6a024c7310e5e) (w 0x16dc71683f102da 0x13600085790b66 0x1164eb88390089 0x34040d38e0b17d9))))))))) (q (q (q (q (q (q (q (w 0x18fc1568046809f 0x392471685650aae 0x89a023ca17011e 0x1b40628c0b006e) (w 0x401c8032806f 0x8408c866a8067 0x7436a820701fe 0x764a180010e06)) (q (w 0x22cc2bc8e571345 0x142c70f806f1a6a 0x25dc4f980e909ce 0x155c2b1863f0f06) (w 0x285c1e4854b0aca 0x25941d4837d15f6 0x275c7558f348043 0x27c3c1878513e6))) (q (q (w 0xf4026853f10be 0x133c01f80a71346 0xec40c289651352 0x1584496812104e6) (w 0x34000816912ee 0x14e011814d1d62 0x965218d530049 0x13dc0d989a50195)) (q (w 0x166009815f0832 0x1642308c17010d 0x170401285950b1a 0x111421684250226) (w 0x5a40a6805b088e 0x484026800104e6 0x1dec02240258762 0x54407087110ee6)))) (q (q (q (w 0x13429f885f004a 0x29c4d1803d0092 0x25944d484cf007e 0xec4000816912ee) (w 0xdec1b3812104e6 0x24b40a68eb11796 0xcc0118053001a 0x9600080391286)) (q (w 0xdf457d8273008d 0xce1d881210376 0x15e473a87330139 0x217c2df846108f6) (w 0xfcc3268fcb0ac6 0x133c70289770012 0x25944d4814d0022 0x438188a50376))) (q (q (w 0xbac017801305d6 0x250c38183b10242 0x2594452892d0066 0x72004c0011352) (w 0x22940dd80090042 0x30f40068023004a 0x30f44c240098002 0x260a004c0010012)) (q (w 0x2600489ad02d6 0x2292006c0e90061 0x250c000800d001e 0x2292006c883006a) (w 0x250c0008a6d0396 0x25dc0048883006a 0x22006c009001a 0x35c452401d9fe6))))) (q (q (q (q (w 0x3a41b3837d0106 0x24b40768fff0043 0x8e004800d003a 0x340118f1112ed) (w 0x167450c40238012 0x133c34d83f30c9a 0xbc012c0130002 0xbac3818513065a)) (q (w 0x30c032402f8002 0x438184d9004a 0x25dc017892d05d6 0x250c01c88a518ca) (w 0x144c000800d0046 0xd4447400d8012 0x30f4006402390c2 0xac4a1400d8002))) (q (q (w 0xae00689ac804b 0xac006801d00c1 0x7d400f88a2805f 0x3b400480e7001e) (w 0x3400e892b0036 0x3c444ba400f8056 0x3c4408009005e 0x26006817b001a)) (q (w 0x24b4441801500f5 0x220c196802c801b 0x1ea006c00d00f6 0x26aa006c00d02d6) (w 0x25b41d189e313ea 0x24491889b1326 0x7ac500400f8026 0x4008897701a2)))) (q (q (q (w 0xf04004866d0e0e 0x3401988a4802b 0x266c49689a9000a 0x5442f401d8026) (w 0x56004814d20c6 0x212c57a8f2d0129 0x1e144f989d70dea 0x5400486330f06)) (q (w 0xe8c00e816912ee 0x144cd89a9125a 0x36009800d0002 0x229401b800b0149) (w 0xea450b836706fa 0x6c1e0866d00da 0x4c004899b0c66 0x1224049400b801a))) (q (q (w 0x2e0b5800a801b 0xdb40064015930a 0x3ccc13e8099059a 0x187c2e5873d0786) (w 0x54021897d0ca2 0x25fc4bd80090c66 0x247c00983a30016 0xdec189400d8016)) (q (w 0xe6450b8f3306da 0xf0c63c8231068e 0x1b3c328861f0b96 0x24319898500aa) (w 0xcb4005897f12f6 0x4c006801b01da 0x1c643a380e48017 0x3f4c70e80ae801b)))))) (q (q (q (q (q (w 0x92c098810b0d56 0x4712842b1812 0x1b5407680090cda 0x16640d78b90802b) (w 0x244250804f175a 0x19b4368842b0032 0x9200dc0010012 0x24e200ec00b02d6)) (q (w 0x7e009899b02ea 0x2c015c16b1285 0xbe0088000805b 0xce1ef875f0125) (w 0x58201ad03b0011 0xf7c61b84f513a2 0x1f944eb880505c6 0x158c01a8831106a))) (q (q (w 0xabc2e586511352 0x144004801f0c3e 0xbe0008175005e 0x1f9c4028d9f0065) (w 0x20944138ab913e6 0xbc57a8aa7103e 0x172c32881751352 0x4005801f0c3e)) (q (w 0x158c34f402f8012 0x68402788a50af2 0x6400d80510122 0x24b400f80090022) (w 0xbc045800102ea 0x5340168175125a 0x46000800b003a 0x2f4c20083df0019)))) (q (q (q (w 0x19442e5861f075a 0x268c4f182e31c1a 0x2ae44f987e7100a 0x207c4128827002a) (w 0x314452856315ea 0x5c07f805101aa 0x1b4015817500ae 0x18cc19681b10daa)) (q (w 0x24000800b003e 0x3244c2400d8022 0x2c000800d126a 0x361b38e7c8017) (w 0x240c3818d1b39 0x13445d840118016 0xb0c42a809b03e2 0x4d4643803b036e))) (q (q (w 0x226c1be8593037e 0x1d143c5800b00d2 0x264c00089e31072 0x241d1899b0086) (w 0x2f7444d40158026 0x1acc00380bb0586 0x21541188b0900fa 0x21e40949063067e)) (q (w 0x20e43c5877b002a 0x10c1d1899313c6 0x24000899b1246 0x132a003c0130016) (w 0x19b40bf842f00be 0x1c4a00ac06b0012 0xb8c2f287ab0052 0x1dec3f284b505fa))))) (q (q (q (q (w 0x20e441882cf14d6 0xe8c6bb8f330132 0x3f431980010b3e 0x1cf420f85cb0ca2) (w 0x113a00bc00b0012 0x28a407a807f1e3a 0x1cf420d801710d6 0x1c27980050012)) (q (w 0x329473e40198002 0x24021887b00d2 0x24b200dc0010016 0xc445281bf030e) (w 0x3a400580091106 0x6200ec001000e 0x2400e801b0c3e 0x3fcc0054019800e))) (q (q (w 0x130405d401b925a 0x285a00ec00101d2 0x7e44e8ca503a2 0x7c00bc61f002d) (w 0x7e00486330746 0x9d439e820304f9 0x328c4938925183e 0x6c021801d003e)) (q (w 0x1400580090032 0x2fe40054007800e 0x2a00cc00712ee 0x6b2014c013033a) (w 0x37840398227001a 0x40cd81e7039a 0x36073800b0012 0xa4006801710f5)))) (q (q (q (w 0x21aa014c0430012 0x140148923001a 0x360098019000e 0x227200bc0170011) (w 0x2c00b896f14da 0xb3468440298086 0x9d460f83a7073a 0x2494651873d04fa)) (q (w 0x340078029124e 0x1400480190086 0x4f44c9400d800e 0x2c021800912da) (w 0x108c70b40298026 0x3edc02088331622 0xd9c8108163014a 0x105c1d180090cda))) (q (q (w 0x18bc2c4858f002e 0xbec23f402b8016 0x1624015878100ba 0x3134317879b0b1e) (w 0xa400b841712de 0x2400585130252 0x249200bc0e70086 0x5c48e8029827a)) (q (w 0x34002800b0012 0x5e00380190086 0x7c48e85d71119 0x640218017001e) (w 0x1c002800b001a 0x2ae480287a4800b 0x307c40f8825065e 0x1e61b827d0c4e))))))) (q (q (q (q (w 0x242c980110c4d 0x74011800d8016 0x3e00981d90876 0x187c32880070015) (w 0x223a003c5cb0012 0x6c49c801d001a 0x40648013000a 0x6ec0c3400d8036)) (q (w 0x7444e800b0012 0x14007800d1326 0x3a5c009801b0086 0x3600d80050002) (w 0x3e00589ff004d 0x5841428289184d 0x194415789d1098e 0x187c2e5800709b6))) (q (q (w 0x24f4499804b0c66 0x4c004800b1272 0x6000800f0192 0x448e80290005) (w 0x2400d8043001a 0x39f2000c0050016 0x266c00580090042 0xe009800101da)) (q (w 0xd9c41885db01f1 0x18cc000862717d2 0x16009899b0012 0x1b4c00a80ff00c9) (w 0x164c00240078002 0xc4a180071346 0x92001c0e90016 0x189c5f48b7d033e)))) (q (q (w 0x25944d48593027a 0x187c00580fd0c66 0x25dc00980091336 0x3e9c00540058006) (w 0xd2c08b800312ee 0x3b412183470732 0x400289a30da6 0x10312)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h60 h62 h63 h64 h79 h92 h100 h108 h116 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z842 1) 21),Z1732,Z2607⟩,⟨⟨Z188,Z3936,Z188,Z188⟩,Z1076,(R u101 Z1940 101),(R Z2885 u64 64)⟩,⟨⟨Z498,Z4036,Z498,Z498⟩,(R u121 Z1265 121),(R (R Z2143 u44 44) u58 58),Z3309⟩,⟨⟨(R Z669 u69 69),Z4128,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u62 Z1519 62),(R u63 Z2388 63),Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,Z923,(R Z1787 u36 36),Z2700⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3956,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1128,(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨(R u15 Z518 15),Z4056,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1335 u92 92),Z2213,Z3331⟩,⟨⟨Z720,Z4150,Z720,Z720⟩,(R u15 Z1559 15),Z2437,Z3665⟩⟩,⟨⟨⟨Z88,Z3899,Z88,Z88⟩,Z970,(R (R u100 Z1867 100) u116 116),Z2776⟩,⟨⟨(R u65 Z441 65),Z3996,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1171 85),Z2046,(R u121 Z2975 121)⟩,⟨⟨Z548,Z4075,Z548,Z548⟩,(R Z1367 u59 59),(R u101 Z2316 101),Z3463⟩,⟨(R u15 Z781 15),Z1606,(R Z2483 u108 108),Z3721⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3918,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R Z1039 u92 92) u116 116),Z1905,Z2838⟩,⟨⟨Z474,(R Z4017 u20 20),Z474,Z474⟩,Z1221,(R u57 Z2076 57),(R (R (R Z3104 u92 92) u108 108) u116 116)⟩,⟨⟨(R Z612 u92 92),Z4095,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u85 Z1488 85),(R u62 Z2346 62),Z3557⟩,⟨Z797,(R Z1653 u92 92),Z2560,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),(R u100 Z1750 100),(R Z2616 u59 59)⟩,⟨⟨Z262,(R Z3943 u20 20),Z262,Z262⟩,(R u21 Z1081 21),(R u37 Z1959 37),Z2895⟩,⟨⟨Z502,Z4041,Z502,Z502⟩,(R u121 Z1277 121),(R Z2165 u108 108),(R (R Z3313 u126 126) u127 127)⟩,⟨⟨Z683,Z4134,Z683,Z683⟩,Z1529,(R u63 Z2394 63),Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,Z929,(R u100 Z1798 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z400,(R Z3982 u20 20),Z400,Z400⟩,(R u21 Z1133 21),Z2011,(R u121 Z2932 121)⟩,⟨⟨Z522,Z4060,Z522,Z522⟩,Z1339,(R Z2219 u108 108),Z3353⟩,⟨⟨(R u15 Z730 15),(R Z4156 u60 60),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u63 (R u15 Z1563 15) 63),(R Z2457 u44 44),Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3903,(R u1 Z103 1),(R u1 Z103 1)⟩,Z981,(R u37 Z1873 37),Z2798⟩,⟨⟨(R u65 Z450 65),Z4000,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1192,Z2051,(R u121 Z2982 121)⟩,⟨⟨(R Z560 u79 79),Z4083,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1390 u92 92),Z2325,Z3500⟩,⟨(R u15 Z785 15),(R (R Z1629 u28 28) u64 64),Z2488,Z3742⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3923,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1050 21),(R u37 Z1909 37),(R Z2856 u127 127)⟩,⟨⟨Z479,(R Z4021 u20 20),Z479,Z479⟩,Z1225,(R u121 Z2096 121),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4114,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1501,Z2356,Z3566⟩,⟨Z817,(R Z1658 u92 92),(R Z2566 u58 58),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,Z900,(R u100 Z1754 100),Z2639⟩,⟨⟨Z290,Z3947,Z290,Z290⟩,(R u85 Z1104 85),(R u37 Z1969 37),Z2905⟩,⟨⟨Z506,Z4045,Z506,Z506⟩,Z1294,(R Z2169 u108 108),Z3318⟩,⟨⟨Z695,(R Z4138 u60 60),Z695,Z695⟩,Z1540,(R u15 Z2400 15),Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,Z936,Z1808,Z2753⟩,⟨⟨Z405,Z3986,Z405,Z405⟩,(R u21 Z1145 21),Z2026,(R u121 Z2936 121)⟩,⟨⟨(R u15 Z529 15),Z4066,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1353,Z2276,Z3433⟩,⟨(R u15 Z743 15),(R u63 (R u15 Z1572 15) 63),(R (R Z2461 u44 44) u64 64),Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3908,(R u65 Z118 65),(R u65 Z118 65)⟩,Z988,(R u101 Z1891 101),(R u63 Z2811 63)⟩,⟨⟨Z462,Z4004,Z462,Z462⟩,(R Z1203 u20 20),(R u100 Z2055 100),(R u121 Z3039 121)⟩,⟨⟨(R Z586 u28 28),Z4087,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u21 Z1449 21),Z2333,Z3519⟩,⟨Z789,Z1635,Z2537,Z3759⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3927,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1062 85),(R u37 Z1913 37),Z2863⟩,⟨⟨Z486,(R Z4026 u20 20),Z486,Z486⟩,Z1232,(R u121 Z2109 121),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R u15 Z622 15),Z4118,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u62 Z1510 62),Z2368,Z3572⟩,⟨Z821,(R u37 (R u1 Z1677 1) 37),(R Z2591 u116 116),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z906 u20 20),Z1763,(R Z2644 u116 116)⟩,⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R Z2910 u116 116)⟩,⟨⟨(R u15 Z513 15),Z4051,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨⟨Z707,Z4144,Z707,Z707⟩,Z1553,Z2413,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z959 u20 20),(R u100 Z1848 100),(R u62 Z2767 62)⟩,⟨⟨(R u1 Z417 1),Z3990,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1166 85),(R u100 Z2042 100),(R u121 Z2943 121)⟩,⟨⟨Z541,Z4071,Z541,Z541⟩,(R (R Z1363 u28 28) u59 59),(R Z2299 u61 61),Z3446⟩,⟨Z777,(R (R Z1602 u79 79) u127 127),Z2475,Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3912,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,(R u101 Z1896 101),(R u63 Z2815 63)⟩,⟨⟨Z470,Z4009,Z470,Z470⟩,Z1215,Z2064,(R (R Z3100 u92 92) u116 116)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4091,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u85 Z1475 85),(R u62 Z2341 62),Z3525⟩,⟨Z793,Z1646,Z2547,Z3763⟩⟩,⟨⟨⟨Z184,Z3932,Z184,Z184⟩,(R u85 Z1068 85),(R u101 Z1936 101),(R Z2880 u64 64)⟩,⟨⟨Z492,(R Z4030 u20 20),Z492,Z492⟩,(R u57 Z1245 57),(R (R Z2138 u44 44) u58 58),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z654,Z4124,Z654,Z654⟩,Z1514,Z2382,Z3578⟩,⟨(R Z827 u79 79),(R u101 (R u65 Z1703 65) 101),Z2598,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z847 1) 21),(R Z1734 u36 36),Z2610⟩,⟨⟨Z247,(R Z3937 u60 60),Z247,Z247⟩,(R u21 Z1077 21),(R u101 Z1941 101),Z2887⟩,⟨⟨Z499,Z4037,Z499,Z499⟩,(R u121 Z1268 121),Z2148,Z3310⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4129,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u62 Z1520 62),(R u15 Z2389 15),Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,(R Z1788 u36 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z363,Z3957,Z363,Z363⟩,Z1129,(R u101 Z1997 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u15 Z519 15),Z4057,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1336 u92 92),Z2215,Z3333⟩,⟨⟨Z721,(R Z4151 u60 60),Z721,Z721⟩,(R u63 Z1560 63),Z2444,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3900 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z971,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2791⟩,⟨⟨(R u65 Z443 65),Z3997,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u100 Z2048 100),(R u121 Z2976 121)⟩,⟨⟨Z554,(R Z4076 u60 60),Z554,Z554⟩,Z1378,(R u101 Z2317 101),Z3465⟩,⟨(R u15 Z782 15),Z1608,(R Z2484 u108 108),Z3722⟩⟩,⟨⟨⟨Z173,Z3920,Z173,Z173⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1906 37),Z2839⟩,⟨⟨Z475,(R Z4018 u20 20),Z475,Z475⟩,Z1222,(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨⟨(R Z613 u108 108),Z4096,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u85 Z1490 85),(R u62 Z2348 62),Z3560⟩,⟨Z814,(R Z1654 u92 92),(R Z2562 u58 58),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z873 65) 85),(R u100 Z1751 100),(R Z2618 u59 59)⟩,⟨⟨Z284,Z3944,Z284,Z284⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z2899⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,(R u121 Z1280 121),(R Z2166 u108 108),(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z684,Z4135,Z684,Z684⟩,Z1532,(R u15 Z2395 15),Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,Z930,(R u100 Z1799 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z401,Z3983,Z401,Z401⟩,(R u21 Z1140 21),Z2019,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z524 15),Z4061,(R u15 Z524 15),(R u15 Z524 15)⟩,(R Z1340 u92 92),(R Z2220 u108 108),Z3412⟩,⟨⟨(R u15 Z734 15),(R Z4157 u60 60),(R u15 Z734 15),(R u15 Z734 15)⟩,(R u63 Z1566 63),(R (R Z2458 u44 44) u64 64),Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3904,(R u1 Z104 1),(R u1 Z104 1)⟩,Z982,(R u37 (R Z1888 u5 5) 37),(R Z2803 u126 126)⟩,⟨⟨Z455,Z4001,Z455,Z455⟩,Z1196,Z2052,(R u121 Z3027 121)⟩,⟨⟨(R Z564 u79 79),Z4084,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1391 u92 92),Z2329,Z3501⟩,⟨(R u15 Z786 15),(R Z1630 u64 64),(R u57 Z2490 57),Z3749⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3924,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),(R Z2858 u127 127)⟩,⟨⟨Z480,(R Z4023 u20 20),Z480,Z480⟩,Z1226,(R u121 Z2100 121),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4115,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1503,Z2359,Z3568⟩,⟨Z818,Z1659,(R Z2588 u116 116),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,Z1755,(R Z2641 u116 116)⟩,⟨⟨Z291,Z3948,Z291,Z291⟩,(R u85 Z1105 85),(R u37 Z1970 37),(R Z2906 u116 116)⟩,⟨⟨Z507,Z4046,Z507,Z507⟩,Z1296,Z2170,Z3319⟩,⟨⟨Z697,Z4141,Z697,Z697⟩,Z1543,(R u63 (R u15 Z2401 15) 63),Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,Z1809,(R u62 Z2764 62)⟩,⟨⟨Z406,Z3987,Z406,Z406⟩,(R u85 Z1156 85),Z2031,(R u121 Z2937 121)⟩,⟨⟨(R u15 Z530 15),Z4068,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1355,(R u37 Z2278 37),Z3434⟩,⟨(R u15 Z747 15),(R u63 (R u15 Z1573 15) 63),Z2464,Z3710⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3909,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1016,(R u101 Z1892 101),Z2812⟩,⟨⟨Z463,Z4006,Z463,Z463⟩,(R Z1205 u20 20),(R u100 Z2056 100),(R u121 Z3040 121)⟩,⟨⟨(R Z587 u44 44),Z4088,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u21 Z1452 21),(R u62 Z2335 62),Z3521⟩,⟨Z790,Z1636,Z2541,Z3760⟩⟩,⟨⟨⟨Z181,Z3929,Z181,Z181⟩,(R u85 Z1064 85),(R u101 Z1932 101),Z2865⟩,⟨⟨Z488,(R Z4027 u20 20),Z488,Z488⟩,Z1235,Z2117,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4119,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1511,Z2370,Z3574⟩,⟨Z822,(R u37 (R u1 Z1678 1) 37),Z2592,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z920,Z1765,(R Z2645 u116 116)⟩,⟨⟨Z300,Z3953,Z300,Z300⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R Z2911 u116 116)⟩,⟨⟨Z515,Z4052,Z515,Z515⟩,(R Z1313 u58 58),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨⟨Z713,(R Z4145 u60 60),Z713,Z713⟩,Z1554,(R (R Z2432 u79 79) u127 127),Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3895,(R u65 Z70 65),(R u65 Z70 65)⟩,Z967,(R u100 Z1851 100),(R u62 Z2768 62)⟩,⟨⟨(R u65 Z434 65),Z3991,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),(R u100 Z2043 100),(R u121 Z2944 121)⟩,⟨⟨Z542,Z4072,Z542,Z542⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2304 101),Z3447⟩,⟨(R u15 Z778 15),(R (R Z1603 u79 79) u127 127),Z2477,Z3716⟩⟩,⟨⟨⟨Z141,Z3913,Z141,Z141⟩,(R Z1036 u92 92),(R u101 Z1898 101),(R u63 Z2823 63)⟩,⟨⟨Z471,Z4010,Z471,Z471⟩,Z1216,(R u57 Z2067 57),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4092,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u85 Z1481 85),Z2342,Z3545⟩,⟨Z794,Z1647,Z2548,Z3764⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3933,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1069 85),(R u101 Z1937 101),(R Z2881 u64 64)⟩,⟨⟨Z495,(R (R Z4031 u20 20) u60 60),Z495,Z495⟩,(R u57 Z1248 57),(R (R Z2140 u44 44) u58 58),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4125,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u62 Z1515 62),Z2383,Z3579⟩,⟨(R Z828 u79 79),(R u101 (R u65 Z1704 65) 101),Z2600,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3829,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 (R u1 Z849 1) 21),(R Z1735 u36 36),Z2613⟩,⟨⟨Z258,Z3941,Z258,Z258⟩,(R u21 Z1078 21),Z1957,Z2893⟩,⟨⟨Z500,Z4039,Z500,Z500⟩,(R u121 Z1271 121),Z2161,(R (R Z3311 u126 126) u127 127)⟩,⟨⟨Z671,(R Z4130 u60 60),Z671,Z671⟩,Z1521,(R u63 Z2390 63),Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,Z925,(R u100 Z1796 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z372,(R Z3958 u60 60),Z372,Z372⟩,(R u21 Z1130 21),(R u101 Z1998 101),(R u121 Z2930 121)⟩,⟨⟨Z520,Z4058,Z520,Z520⟩,(R Z1337 u92 92),(R Z2217 u108 108),Z3339⟩,⟨⟨Z722,Z4154,Z722,Z722⟩,(R u15 Z1561 15),Z2450,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3901,(R u1 Z92 1),(R u1 Z92 1)⟩,Z972,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2792⟩,⟨⟨(R u65 Z446 65),Z3998,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1190,(R u100 Z2049 100),(R u121 Z2980 121)⟩,⟨⟨Z558,Z4081,Z558,Z558⟩,(R Z1388 u92 92),(R u101 Z2320 101),Z3467⟩,⟨(R u15 Z783 15),Z1609,(R Z2486 u108 108),Z3724⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3921,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1907 37),Z2842⟩,⟨⟨Z477,(R Z4019 u20 20),Z477,Z477⟩,Z1223,Z2086,(R (R Z3155 u126 126) u127 127)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4097 u60 60),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1496,(R u62 Z2349 62),Z3563⟩,⟨Z815,(R Z1655 u92 92),(R Z2563 u58 58),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z875 65) 85),(R u100 Z1752 100),(R Z2619 u59 59)⟩,⟨⟨Z287,Z3945,Z287,Z287⟩,(R u21 Z1085 21),(R u37 Z1961 37),Z2900⟩,⟨⟨Z504,Z4043,Z504,Z504⟩,Z1288,(R Z2167 u108 108),(R Z3316 u126 126)⟩,⟨⟨Z687,Z4136,Z687,Z687⟩,Z1537,(R u63 (R u15 Z2398 15) 63),Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,(R u100 Z1800 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z402,Z3984,Z402,Z402⟩,(R u21 Z1142 21),Z2020,(R u121 Z2934 121)⟩,⟨⟨(R u15 Z525 15),(R Z4062 u60 60),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1341,(R Z2221 u108 108),Z3417⟩,⟨⟨(R u15 Z736 15),(R Z4162 u60 60),(R u15 Z736 15),(R u15 Z736 15)⟩,(R u63 (R u15 Z1569 15) 63),(R Z2459 u64 64),Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3905,(R u65 Z116 65),(R u65 Z116 65)⟩,Z983,(R u101 Z1889 101),(R Z2804 u126 126)⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,Z1197,Z2053,(R u121 Z3028 121)⟩,⟨⟨Z565,Z4085,Z565,Z565⟩,(R Z1392 u92 92),Z2330,Z3505⟩,⟨(R u15 Z787 15),(R (R Z1631 u28 28) u64 64),Z2511,Z3756⟩⟩,⟨⟨⟨Z178,Z3925,Z178,Z178⟩,(R u85 Z1060 85),(R u37 Z1911 37),Z2859⟩,⟨⟨Z481,(R Z4024 u20 20),Z481,Z481⟩,Z1227,(R u121 Z2102 121),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,(R u62 Z1504 62),Z2362,Z3569⟩,⟨Z819,(R u37 (R u1 Z1666 1) 37),(R Z2589 u116 116),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,Z903,Z1756,(R Z2642 u116 116)⟩,⟨⟨Z293,Z3950,Z293,Z293⟩,(R u85 Z1106 85),(R u37 Z1971 37),(R Z2907 u116 116)⟩,⟨⟨Z510,(R Z4047 u60 60),Z510,Z510⟩,(R (R Z1310 u28 28) u58 58),Z2181,Z3321⟩,⟨⟨Z701,Z4142,Z701,Z701⟩,(R Z1550 u126 126),(R u63 (R u15 Z2402 15) 63),Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,Z1811,Z2765⟩,⟨⟨(R u1 Z408 1),Z3988,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1157 85),(R Z2033 u36 36),(R u121 Z2938 121)⟩,⟨⟨(R u15 Z531 15),Z4069,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1358,(R u37 Z2281 37),Z3437⟩,⟨(R u15 Z748 15),Z1580,Z2469,Z3712⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1018,(R u101 Z1894 101),Z2813⟩,⟨⟨Z465,Z4007,Z465,Z465⟩,Z1213,Z2057,(R u121 Z3041 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4089,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u21 Z1458 21),Z2336,Z3522⟩,⟨Z791,Z1641,Z2542,Z3761⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3930,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1065 85),(R u101 Z1933 101),Z2866⟩,⟨⟨Z489,(R Z4028 u20 20),Z489,Z489⟩,(R u57 Z1239 57),Z2122,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z650,Z4120,Z650,Z650⟩,Z1512,Z2373,Z3575⟩,⟨Z823,(R u101 (R u65 Z1692 65) 101),(R Z2593 u116 116),Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z921,Z1782,Z2646⟩,⟨⟨(R u15 Z308 15),Z3954,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨Z516,Z4054,Z516,Z516⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨⟨Z718,Z4148,Z718,Z718⟩,(R u63 Z1557 63),(R (R Z2434 u79 79) u127 127),Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3896,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u62 Z2770 62)⟩,⟨⟨(R u65 Z437 65),Z3992,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1168 85),(R u100 Z2044 100),(R u121 Z2945 121)⟩,⟨⟨Z546,Z4073,Z546,Z546⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2310 101),Z3454⟩,⟨(R u15 Z779 15),(R (R Z1604 u79 79) u127 127),Z2481,Z3718⟩⟩,⟨⟨⟨Z146,Z3914,Z146,Z146⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1901 101),(R u63 Z2824 63)⟩,⟨⟨Z472,(R Z4011 u60 60),Z472,Z472⟩,Z1217,(R u57 Z2070 57),(R (R (R Z3102 u92 92) u108 108) u116 116)⟩,⟨⟨Z592,Z4093,Z592,Z592⟩,(R u85 Z1482 85),(R u62 Z2343 62),Z3546⟩,⟨Z795,Z1648,Z2551,Z3769⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3934,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1073 85),(R u101 Z1938 101),(R Z2883 u64 64)⟩,⟨⟨Z496,Z4034,Z496,Z496⟩,(R u57 Z1251 57),(R (R Z2141 u44 44) u58 58),Z3307⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4126,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u62 Z1516 62),(R u63 Z2385 63),Z3589⟩,⟨Z830,Z1712,Z2604,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),(R u100 Z1749 100),(R Z2615 u59 59)⟩,⟨⟨Z261,Z3942,Z261,Z261⟩,(R u21 Z1080 21),Z1958,Z2894⟩,⟨⟨Z501,Z4040,Z501,Z501⟩,(R u121 Z1274 121),(R Z2164 u108 108),(R (R Z3312 u126 126) u127 127)⟩,⟨⟨Z681,Z4133,Z681,Z681⟩,Z1527,(R u63 (R u15 Z2392 15) 63),Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,Z927,(R u100 Z1797 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z399,(R Z3981 u20 20),Z399,Z399⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u121 Z2931 121)⟩,⟨⟨Z521,Z4059,Z521,Z521⟩,(R Z1338 u92 92),(R Z2218 u108 108),Z3341⟩,⟨⟨Z723,Z4155,Z723,Z723⟩,(R u63 Z1562 63),(R (R Z2456 u44 44) u64 64),Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3902,(R u1 Z102 1),(R u1 Z102 1)⟩,Z980,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2795⟩,⟨⟨(R u65 Z447 65),Z3999,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1191,(R u100 Z2050 100),(R u121 Z2981 121)⟩,⟨⟨(R Z559 u79 79),Z4082,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1389 u92 92),(R u101 Z2322 101),Z3488⟩,⟨(R u15 Z784 15),(R (R Z1628 u28 28) u64 64),(R Z2487 u108 108),Z3735⟩⟩,⟨⟨⟨Z175,(R Z3922 u20 20),Z175,Z175⟩,(R u21 Z1044 21),(R u37 Z1908 37),(R Z2853 u127 127)⟩,⟨⟨Z478,(R Z4020 u20 20),Z478,Z478⟩,Z1224,(R u121 Z2093 121),(R u62 Z3178 62)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4098 u60 60),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1500,Z2351,Z3564⟩,⟨Z816,(R Z1657 u92 92),(R Z2565 u58 58),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R u100 Z1753 100),(R Z2620 u59 59)⟩,⟨⟨Z288,Z3946,Z288,Z288⟩,(R u85 Z1103 85),(R u37 Z1962 37),Z2901⟩,⟨⟨Z505,Z4044,Z505,Z505⟩,Z1293,Z2168,Z3317⟩,⟨⟨Z694,Z4137,Z694,Z694⟩,Z1538,(R u63 Z2399 63),Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,Z934,(R u100 Z1801 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z404,Z3985,Z404,Z404⟩,(R u21 Z1144 21),Z2025,(R u121 Z2935 121)⟩,⟨⟨Z528,Z4065,Z528,Z528⟩,Z1352,Z2222,Z3432⟩,⟨(R u15 Z740 15),(R u63 Z1571 63),(R (R Z2460 u44 44) u64 64),Z3707⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3907,(R u65 Z117 65),(R u65 Z117 65)⟩,Z985,(R u101 Z1890 101),Z2806⟩,⟨⟨Z460,Z4003,Z460,Z460⟩,Z1202,(R u100 Z2054 100),(R u121 Z3029 121)⟩,⟨⟨Z566,Z4086,Z566,Z566⟩,Z1447,(R u62 Z2332 62),Z3517⟩,⟨Z788,(R (R Z1632 u28 28) u64 64),(R u121 Z2516 121),Z3758⟩⟩,⟨⟨⟨Z179,Z3926,Z179,Z179⟩,(R u85 Z1061 85),(R u37 Z1912 37),Z2862⟩,⟨⟨Z484,(R Z4025 u20 20),Z484,Z484⟩,Z1228,(R u121 Z2106 121),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R u15 Z621 15),Z4117,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u62 Z1507 62),Z2366,Z3570⟩,⟨Z820,(R u37 (R u1 Z1672 1) 37),(R Z2590 u116 116),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z904 u20 20),Z1758,(R Z2643 u116 116)⟩,⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R Z2908 u116 116)⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨⟨Z704,Z4143,Z704,Z704⟩,(R Z1551 u126 126),Z2409,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z957 u20 20),Z1817,Z2766⟩,⟨⟨(R u1 Z415 1),Z3989,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1159 85),(R Z2034 u36 36),(R u121 Z2942 121)⟩,⟨⟨Z532,Z4070,Z532,Z532⟩,(R Z1362 u28 28),(R u37 Z2287 37),Z3439⟩,⟨(R u15 Z749 15),Z1584,Z2471,Z3713⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1021,(R u101 Z1895 101),(R u63 Z2814 63)⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,Z1214,Z2061,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4090,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1470 u61 61),(R u62 Z2339 62),Z3524⟩,⟨Z792,Z1642,Z2545,Z3762⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3931,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1066 85),(R u101 Z1934 101),Z2875⟩,⟨⟨Z491,(R Z4029 u20 20),Z491,Z491⟩,(R u57 Z1242 57),Z2126,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z651,(R Z4121 u60 60),Z651,Z651⟩,(R u62 Z1513 62),(R Z2379 u126 126),Z3577⟩,⟨(R Z824 u79 79),(R u101 (R u65 Z1698 65) 101),Z2594,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,Z1785,Z2648⟩,⟨⟨(R u15 Z309 15),Z3955,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R u15 Z517 15),Z4055,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1320,(R Z2196 u59 59),Z3328⟩,⟨⟨Z719,Z4149,Z719,Z719⟩,Z1558,Z2435,Z3663⟩⟩,⟨⟨⟨Z87,Z3898,Z87,Z87⟩,Z969,(R (R u100 Z1866 100) u108 108),(R u62 Z2771 62)⟩,⟨⟨(R u65 Z440 65),Z3995,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1170 85),Z2045,(R u121 Z2974 121)⟩,⟨⟨Z547,Z4074,Z547,Z547⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2311 101),Z3458⟩,⟨(R u15 Z780 15),(R (R Z1605 u79 79) u127 127),(R Z2482 u108 108),Z3719⟩⟩,⟨⟨⟨Z152,(R Z3915 u60 60),Z152,Z152⟩,(R Z1038 u116 116),(R u101 (R Z1904 u69 69) 101),Z2829⟩,⟨⟨Z473,(R Z4012 u60 60),Z473,Z473⟩,Z1219,(R u57 Z2074 57),(R (R (R Z3103 u92 92) u108 108) u116 116)⟩,⟨⟨Z593,Z4094,Z593,Z593⟩,(R u85 Z1487 85),(R u62 Z2345 62),Z3551⟩,⟨Z796,Z1652,Z2553,Z3773⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3935,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R Z2884 u64 64)⟩,⟨⟨Z497,Z4035,Z497,Z497⟩,Z1256,(R Z2142 u58 58),Z3308⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4127,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u62 Z1518 62),Z2387,Z3598⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,Z2606,Z3826⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
