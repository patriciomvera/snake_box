import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (lf 155653) (lf 30239925518358) (lf 15504023779) (lf 1597603)) (node (lf 10403111059) (lf 1630403) (lf 62129856897103) (lf 15436611686)) (node (lf 1368227) (lf 15906480325) (lf 1040507) (lf 1368227)) (node (lf 12684992677) (lf 1098995421161226388) (lf 3342661) (lf 12684992677))) (node (node (lf 4630585349) (lf 12819325083) (lf 9003074083391570215076) (lf 16107462768)) (node (lf 117108525670533) (lf 117111747289221) (lf 9372026984762365821102) (lf 1597547)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 2089087) (lf 8412490009117514285188)) (node (lf 16040452263) (lf 6376104027) (lf 3211631) (lf 16040452263))) (node (node (lf 2617434119) (lf 4228341815) (lf 1108016365720617126) (lf 17047027838)) (node (lf 47832446984211) (lf 127008023044231) (lf 1007699) (lf 126458199326806)) (node (lf 8486322024707295297670) (lf 14027432081) (lf 141304291786976) (lf 8486322024707295297670)) (node (lf 1466419) (lf 123709890977949) (lf 15436218470) (lf 1466419))) (node (node (lf 86321394720901) (lf 1144019321196298414) (lf 1941613) (lf 13087719478)) (node (lf 990878240020267148) (lf 1695939) (lf 2056403) (lf 15772467302)) (node (lf 1433763) (lf 14698602707) (lf 3309861) (lf 1433763)) (node (lf 32988906012708) (lf 123710025195735) (lf 15436316774) (lf 32988906012708)))) (node (node (node (lf 1106053) (lf 135801968320663) (lf 55531981545509) (lf 14362632278)) (node (lf 14161240211) (lf 55531042086981) (lf 69826438291535) (lf 17047224446)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 8523833403) (lf 55528894341157)) (node (lf 15906218125) (lf 51682885648454) (lf 3293511) (lf 15906218125))) (node (node (lf 10000343173) (lf 4094124085) (lf 57731273252903) (lf 12215189558)) (node (lf 954848892909928580) (lf 1630279) (lf 508967238281003056) (lf 17046683715)) (node (lf 56628540137479) (lf 16040714439) (lf 69827176415294) (lf 56628540137479)) (node (lf 132503030849705) (lf 14967087323) (lf 3187075) (lf 132503030849705))) (node (node (lf 11208302727) (lf 69823216672815) (lf 7584161895) (lf 13087703092)) (node (lf 100065692762246) (lf 114362498449544) (lf 679987) (lf 139652339056726)) (node (lf 792726454291169416) (lf 15101206673) (lf 3195139) (lf 792726454291169416)) (node (lf 3959873587) (lf 123709890863261) (lf 1277987) (lf 3959873587))) (node (node (lf 918828891648401540) (lf 106115624304816) (lf 7584194637) (lf 125356540198966)) (node (lf 990895282651824268) (lf 1925339) (lf 1728691) (lf 16108052592)) (node (lf 1925307) (lf 51132995625029) (lf 3162411) (lf 1925307)) (node (lf 103915996881045) (lf 140202833862863) (lf 17046929534) (lf 103915996881045)))) (node (node (node (lf 1204359) (lf 1107986125593821334) (lf 486445941139456036) (lf 15302156388)) (node (lf 5704425491) (lf 11953940561512599404548) (lf 132507192058063) (lf 14362894422)) (node (lf 95119098552453) (lf 7449747535) (lf 8255283293) (lf 95119098552453)) (node (lf 7449485359) (lf 135804653068439) (lf 3244363) (lf 7449485359))) (node (node (lf 13221601413) (lf 106115557187741) (lf 495453140528414790) (lf 14228455508)) (node (lf 1237015) (lf 12027736546106338197510) (lf 141303419347121) (lf 125358553464916)) (node (lf 127005338443943) (lf 1712209) (lf 9445881521099733975230) (lf 127005338443943)) (node (lf 132503030833321) (lf 14967070875) (lf 1335440) (lf 132503030833321))) (node (node (lf 13355901063) (lf 140200686117051) (lf 893035) (lf 125356405981236)) (node (lf 1476558856) (lf 13960249480) (lf 2007267) (lf 1925344)) (node (lf 96768366002312) (lf 5839167571) (lf 3293443) (lf 96768366002312)) (node (lf 12550840499) (lf 1826911) (lf 12215091254) (lf 12550840499))) (node (node (lf 936845489248256140) (lf 140750441922736) (lf 110016382146554406048989228) (lf 131953610063926)) (node (lf 778263) (lf 6241787981) (lf 16443416757) (lf 778263)) (node (lf 4094042157) (lf 46734747664404) (lf 3326251) (lf 4094042157)) (node (lf 1098981675319574676) (lf 1153045214564942032) (lf 12080930868) (lf 1098981675319574676)))) (node (node (node (lf 1597587) (lf 4094124083) (lf 1099008066820260036) (lf 1925155)) (node (lf 99516339626131) (lf 15369674949) (lf 140203773452495) (lf 15302418532)) (node (lf 125905424130181) (lf 7449862223) (lf 8188166236) (lf 125905424130181)) (node (lf 11879702695) (lf 1108003719927611542) (lf 3318163) (lf 11879702695))) (node (node (lf 7231862348606289805445) (lf 106115557073053) (lf 1108016365720846534) (lf 15436415078)) (node (lf 712727) (lf 15503909063) (lf 9445818464107209818288) (lf 131955623329876)) (node (lf 127005875364007) (lf 132506252353743) (lf 141304358904033) (lf 127005875364007)) (node (lf 132504104607913) (lf 6241869909) (lf 1573008) (lf 132504104607913))) (node (node (lf 11342520455) (lf 140200551866551) (lf 1941739) (lf 131953475846196)) (node (lf 119859250954395) (lf 1695949) (lf 2023651) (lf 15772450916)) (node (lf 1433773) (lf 5839151123) (lf 3227913) (lf 1433773)) (node (lf 12550824083) (lf 69825364418639) (lf 14228357204) (lf 12550824083))) (node (node (lf 10134659219) (lf 581699) (lf 1080994218401956012) (lf 14228652116)) (node (lf 319523) (lf 7315628109) (lf 16577781975) (lf 319523)) (node (lf 7315365933) (lf 134704470204565) (lf 3178821) (lf 7315365933)) (node (lf 1499191) (lf 140752589668560) (lf 1573027) (lf 1499191))))) (node (node (node (node (lf 286725) (lf 34088551759894) (lf 8634112179769926238370) (lf 14227767331)) (node (lf 12013723795) (lf 1728707) (lf 62129856897071) (lf 1572971)) (node (lf 1466531) (lf 13758931085) (lf 1007707) (lf 1466531)) (node (lf 11611185293) (lf 9003002017000365523092) (lf 3162439) (lf 11611185293))) (node (node (lf 2483200005) (lf 16845889723) (lf 1099008066820014244) (lf 17046683683)) (node (lf 117110136348821) (lf 125907840311429) (lf 9372022478413690945710) (lf 1925315)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 69826438225983) (lf 8412526040113556504708)) (node (lf 16040583343) (lf 6241869907) (lf 3285391) (lf 16040583343))) (node (node (lf 4764917767) (lf 69823216705591) (lf 9076870067985174806694) (lf 100067638165556)) (node (lf 5838921751) (lf 8486466157489704943750) (lf 1007667) (lf 14362173526)) (node (lf 97318121824421) (lf 132506252353741) (lf 141304291786944) (lf 97318121824421)) (node (lf 3691421747) (lf 121510733455517) (lf 1925264) (lf 3691421747))) (node (node (lf 95118293082253) (lf 106115691421873) (lf 7584194661) (lf 116560447045686)) (node (lf 990895282651873428) (lf 1794255) (lf 2056371) (lf 131956831289446)) (node (lf 1532079) (lf 14430134419) (lf 3211559) (lf 1532079)) (node (lf 32988906012692) (lf 140202833862875) (lf 1278059) (lf 32988906012692)))) (node (node (node (lf 1204357) (lf 855784546461073558) (lf 59930430971973) (lf 1835043)) (node (lf 7748434236364146507923) (lf 46734412128261) (lf 69826438291503) (lf 14227767363)) (node (lf 10773132750418740527108) (lf 1695823) (lf 17114816731) (lf 10773132750418740527108)) (node (lf 1433647) (lf 51682885648406) (lf 3342663) (lf 1433647))) (node (node (lf 11074084997) (lf 4094074925) (lf 61029808365639) (lf 1573032)) (node (lf 954862087519248530) (lf 56630687948871) (lf 508967238012370992) (lf 17047249022)) (node (lf 10846928735012479320070) (lf 13893165199) (lf 69826371108926) (lf 10846928735012479320070)) (node (lf 106114751783057) (lf 16846135515) (lf 3219847) (lf 106114751783057))) (node (node (lf 13355786375) (lf 8523341879) (lf 7584161893) (lf 116560312827956)) (node (lf 117657878806662) (lf 114362498449544) (lf 67076786634802) (lf 15302656100)) (node (lf 96768366002340) (lf 16174948497) (lf 3227907) (lf 96768366002340)) (node (lf 3691405331) (lf 121510330736797) (lf 1335452) (lf 3691405331))) (node (node (lf 918828892453707908) (lf 1153027620231151792) (lf 7584194605) (lf 126456051843126)) (node (lf 221207) (lf 1053962173398220994) (lf 9224480056518695862450) (lf 17046683755)) (node (lf 1053944579064430754) (lf 51132995510293) (lf 3195179) (lf 1053944579064430754)) (node (lf 134702322458773) (lf 140202699612375) (lf 1376291) (lf 134702322458773)))) (node (node (node (lf 1335431) (lf 1107989974220062870) (lf 468429893160960036) (lf 15435874339)) (node (lf 3556941829) (lf 14295867589) (lf 132507192058031) (lf 1835075)) (node (lf 125905692598437) (lf 6375989319) (lf 8255283261) (lf 125905692598437)) (node (lf 4228243495) (lf 1108007568553951430) (lf 3293515) (lf 4228243495))) (node (node (lf 11074183301) (lf 103916399665309) (lf 495453140528414758) (lf 14362673238)) (node (lf 3691175955) (lf 14430101703) (lf 1153054011731837136) (lf 126458065109076)) (node (lf 100616656707719) (lf 15101206735) (lf 9445881521099197104318) (lf 100616656707719)) (node (lf 106114751766673) (lf 14698569883) (lf 1376400) (lf 106114751766673))) (node (node (lf 13356032135) (lf 106115691372719) (lf 909419) (lf 126455917625396)) (node (lf 102814874558611) (lf 745549) (lf 2007251) (lf 16107962480)) (node (lf 96768365985928) (lf 6107603027) (lf 3326211) (lf 96768365985928)) (node (lf 12148170899) (lf 69825364451415) (lf 1573020) (lf 12148170899))) (node (node (lf 936845489248239752) (lf 140750441906352) (lf 132507057823949) (lf 139650191573046)) (node (lf 778303) (lf 7315529805) (lf 17114783975) (lf 778303)) (node (lf 7315267629) (lf 50583239688212) (lf 3277107) (lf 7315267629)) (node (lf 1098977826827436180) (lf 123709958095056) (lf 12214255651) (lf 1098977826827436180)))) (node (node (node (lf 873787397950718084) (lf 12819341499) (lf 1099008066820260004) (lf 1335403)) (node (lf 117108525670547) (lf 14295801989) (lf 140203773452463) (lf 15435874371)) (node (lf 125906229502117) (lf 7449731087) (lf 8188166204) (lf 125906229502117)) (node (lf 12819243183) (lf 1108007568553853078) (lf 3211625) (lf 12819243183))) (node (node (lf 1105927) (lf 103915996946589) (lf 1108016365720846502) (lf 1376363)) (node (lf 3691175943) (lf 14430036103) (lf 1153054011731607728) (lf 139652204838996)) (node (lf 127005875298439) (lf 123709085573265) (lf 141304358904001) (lf 127005875298439)) (node (lf 132503030800529) (lf 6241820749) (lf 1597584) (lf 132503030800529))) (node (node (lf 11342520453) (lf 140200551833775) (lf 1958123) (lf 139650057355316)) (node (lf 981886983818403986) (lf 1679555) (lf 2023635) (lf 131956697071716)) (node (lf 1417379) (lf 14430150867) (lf 3326217) (lf 1417379)) (node (lf 1482805) (lf 6376054863) (lf 14362574934) (lf 1482805))) (node (node (lf 10403094675) (lf 680003) (lf 1067481769849749676) (lf 14362869846)) (node (lf 417827) (lf 14027432133) (lf 16577781943) (lf 417827)) (node (lf 11879686309) (lf 1098999269653364932) (lf 3195205) (lf 11879686309)) (node (lf 34638307680295) (lf 140752589652176) (lf 548899) (lf 34638307680295))))) (node (node (node (node (lf 286727) (lf 105015642841239) (lf 1876069) (lf 14228414548)) (node (lf 14161207443) (lf 1859779) (lf 69826572574799) (lf 1925312)) (node (lf 1859747) (lf 15906611405) (lf 1007675) (lf 1859747)) (node (lf 15906218149) (lf 1098999269653250196) (lf 3211591) (lf 15906218149))) (node (node (lf 4630683653) (lf 9224227824150620029082) (lf 1892455) (lf 17046986878)) (node (lf 117110136283269) (lf 125908377182341) (lf 1974385) (lf 16107044931)) (node (lf 1368103) (lf 14027448463) (lf 69827176546398) (lf 1368103)) (node (lf 1450033) (lf 8255152219) (lf 3342703) (lf 1450033))) (node (node (lf 4765048839) (lf 8523341883) (lf 62129454243941) (lf 12886376500)) (node (lf 118209782145171) (lf 13356277897) (lf 811091) (lf 15772336214)) (node (lf 92919941079177) (lf 132505178579089) (lf 3162371) (lf 92919941079177)) (node (lf 3959857203) (lf 123709890928845) (lf 16107307120) (lf 3959857203))) (node (node (lf 112710479126669) (lf 141300197744829) (lf 62129722662989) (lf 117659958689846)) (node (lf 990895282651873420) (lf 1925327) (lf 1859795) (lf 139653412798566)) (node (lf 1925295) (lf 14698569875) (lf 3227943) (lf 1925295)) (node (lf 29140413874196) (lf 123710025162959) (lf 1925276) (lf 29140413874196)))) (node (node (node (lf 1335429) (lf 1107989974220161190) (lf 59930162274341) (lf 1835171)) (node (lf 1220629) (lf 55531042021381) (lf 110620845065368920025317422) (lf 14228676692)) (node (lf 10773348923200854310916) (lf 5436465223) (lf 17114816699) (lf 10773348923200854310916)) (node (lf 3288719399) (lf 47834259308566) (lf 3162443) (lf 3288719399))) (node (node (lf 13221568645) (lf 1423171021246464044) (lf 56631493189671) (lf 1376323)) (node (lf 954862087049461892) (lf 56630687883271) (lf 508966138500743216) (lf 117661971955796)) (node (lf 10847144907794593103878) (lf 16040845519) (lf 9445881521099734106334) (lf 10847144907794593103878)) (node (lf 132504104607919) (lf 14832853147) (lf 1278096) (lf 132504104607919))) (node (node (lf 10134610055) (lf 8523341871) (lf 1621357445551800420) (lf 117659824472116)) (node (lf 117659959222418) (lf 13289160840) (lf 2023669) (lf 15436873830)) (node (lf 792726454291169416) (lf 132506252353681) (lf 3252619) (lf 792726454291169416)) (node (lf 92484965266054652776169490) (lf 1008927827197264028) (lf 1376412) (lf 92484965266054652776169490))) (node (node (lf 113261375774854) (lf 140750441922748) (lf 7315693645) (lf 12214689846)) (node (lf 516123) (lf 1679437) (lf 16443547861) (lf 17047576702)) (node (lf 1417261) (lf 50583239802948) (lf 3244331) (lf 1417261)) (node (lf 846776247694688404) (lf 140202699579599) (lf 1376419) (lf 846776247694688404)))) (node (node (node (lf 1597575) (lf 9076653868811560468630) (lf 486444291670442020) (lf 15436374118)) (node (lf 5704425477) (lf 15369609413) (lf 140203907735759) (lf 1835203)) (node (lf 99517145063557) (lf 7449731143) (lf 8255152189) (lf 99517145063557)) (node (lf 7449468967) (lf 999917328870719638) (lf 3342667) (lf 7449468967))) (node (node (lf 13221666949) (lf 106115557138605) (lf 468430992672604198) (lf 1835176)) (node (lf 5838659603) (lf 15503843527) (lf 1153054011731837104) (lf 14227955796)) (node (lf 127005875314855) (lf 16174948559) (lf 9445881518900173848766) (lf 127005875314855)) (node (lf 132504104607917) (lf 9224371956933029675162) (lf 12080775220) (lf 132504104607917))) (node (node (lf 1122313) (lf 140200686117047) (lf 876643) (lf 12080472116)) (node (lf 120407060603027) (lf 876635) (lf 2007219) (lf 17047486590)) (node (lf 876603) (lf 5704933395) (lf 3350935) (lf 876603)) (node (lf 12550856883) (lf 6376087639) (lf 1278019) (lf 12550856883))) (node (node (lf 1204243) (lf 1597507) (lf 132507057823917) (lf 1572931)) (node (lf 1335331) (lf 6241755205) (lf 17114783959) (lf 1335331)) (node (lf 4094009381) (lf 134705007206597) (lf 3178813) (lf 4094009381)) (node (lf 9002857884217955877012) (lf 140752589668572) (lf 12215148598) (lf 9002857884217955877012)))) (node (node (node (lf 1089541) (lf 12685107355) (lf 1062975421309026468) (lf 1925283)) (node (lf 117110136283283) (lf 15369543813) (lf 9372026984762366017742) (lf 15436636262)) (node (lf 125906229436549) (lf 4058707078566841466894) (lf 8188035132) (lf 125906229436549)) (node (lf 16040468655) (lf 9076798001593970114710) (lf 3228009) (lf 16040468655))) (node (node (lf 2617319431) (lf 851282596235411612) (lf 1071983720075411622) (lf 1925288)) (node (lf 5838659591) (lf 15503777927) (lf 1153054011597390000) (lf 15034138710)) (node (lf 6715398561535624495238) (lf 15101206733) (lf 141304358772929) (lf 6715398561535624495238)) (node (lf 132504104607889) (lf 1567303803656110156) (lf 14362476630) (lf 132504104607889))) (node (node (lf 11342585993) (lf 864796144299327662) (lf 1925347) (lf 12886392886)) (node (lf 119859250946194) (lf 1794253) (lf 2023603) (lf 139653278580836)) (node (lf 1532077) (lf 14698586323) (lf 3178789) (lf 1532077)) (node (lf 33538661834789) (lf 8523604055) (lf 1835164) (lf 33538661834789))) (node (node (lf 12013707411) (lf 811075) (lf 1957999) (lf 1835200)) (node (lf 811043) (lf 15906513101) (lf 16577650871) (lf 811043)) (node (lf 12685025453) (lf 990909030104334484) (lf 3227973) (lf 12685025453)) (node (lf 34088551858214) (lf 1859683) (lf 1597475) (lf 34088551858214))))) (node (node (node (node (lf 9518817198302440767492) (lf 105015642742935) (lf 59930162520133) (lf 14362001443)) (node (lf 12013756563) (lf 1613893) (lf 69826572574767) (lf 16107700336)) (node (lf 1351717) (lf 15906480269) (lf 8523833435) (lf 1351717)) (node (lf 15906349229) (lf 1761367) (lf 3227975) (lf 15906349229))) (node (node (lf 4630814725) (lf 1548349) (lf 61029942616135) (lf 12080971828)) (node (lf 810733704834072708) (lf 8412670172895966150788) (lf 508967238281003088) (lf 16107724912)) (node (lf 56628540203047) (lf 14966972615) (lf 69827176546366) (lf 56628540203047)) (node (lf 106114751783081) (lf 6376087635) (lf 3252619) (lf 106114751783081))) (node (node (lf 10134560903) (lf 4228309039) (lf 7047274597) (lf 12080144436)) (node (lf 118209782145159) (lf 13960265924) (lf 811059) (lf 131955757547606)) (node (lf 97318121808009) (lf 16175079633) (lf 3187075) (lf 97318121808009)) (node (lf 3557187603) (lf 123709890928797) (lf 17046831230) (lf 3557187603))) (node (node (lf 95118293049477) (lf 141300197744817) (lf 62129722662957) (lf 15033876534)) (node (lf 8117414155484147122316) (lf 1794243) (lf 1859763) (lf 16107044971)) (node (lf 1532067) (lf 1744981) (lf 3309863) (lf 1532067)) (node (lf 32988905898004) (lf 140202833862871) (lf 16107405424) (lf 32988905898004)))) (node (node (node (lf 1597573) (lf 1107989974220161174) (lf 486445941139456068) (lf 15301640227)) (node (lf 3556941843) (lf 11953868503918561476612) (lf 140203907735783) (lf 14362001475)) (node (lf 99517413531813) (lf 6376005711) (lf 16846119099) (lf 99517413531813)) (node (lf 4228259887) (lf 51682885550102) (lf 3195211) (lf 4228259887))) (node (node (lf 11074117765) (lf 106115557187765) (lf 61029808136231) (lf 1597608)) (node (lf 954862087519248516) (lf 12027664488512300269574) (lf 132507192107217) (lf 15034122324)) (node (lf 100617059377319) (lf 8781650092566125265038) (lf 9445881521099734106302) (lf 100617059377319)) (node (lf 106114751766697) (lf 16846151899) (lf 1179683) (lf 106114751766697))) (node (node (lf 11208417415) (lf 106115691405495) (lf 1925227) (lf 15033860148)) (node (lf 117659959222406) (lf 13960265864) (lf 2056437) (lf 1835115)) (node (lf 92919873962120) (lf 1728595) (lf 3260675) (lf 92919873962120)) (node (lf 12282405043) (lf 995415378645057692) (lf 12080873524) (lf 12282405043))) (node (node (lf 792713258540826760) (lf 1153027620231151792) (lf 7315693613) (lf 15772074038)) (node (lf 516119) (lf 5436448837) (lf 16443547829) (lf 139654083887216)) (node (lf 3288703013) (lf 50583239802900) (lf 3309867) (lf 3288703013)) (node (lf 1098981675319574692) (lf 1144036915530088654) (lf 12080021539) (lf 1098981675319574692)))) (node (node (node (lf 1335443) (lf 4228358203) (lf 486445941139210276) (lf 876579)) (node (lf 5704687637) (lf 13758931077) (lf 140203907735727) (lf 15301640259)) (node (lf 125906229469349) (lf 5302181903) (lf 7315628093) (lf 125906229469349)) (node (lf 7449600047) (lf 1108007568553951382) (lf 3178845) (lf 7449600047))) (node (node (lf 13221798021) (lf 106115557138589) (lf 495452590436827174) (lf 15302197348)) (node (lf 450583) (lf 13893165191) (lf 1085498367919390896) (lf 15772319828)) (node (lf 127004935774343) (lf 14027448465) (lf 9408965512754617893054) (lf 127004935774343)) (node (lf 106114751733905) (lf 1810525) (lf 12214992950) (lf 106114751733905))) (node (node (lf 145136138895364) (lf 140200686117039) (lf 1007723) (lf 15772057652)) (node (lf 102265051635858) (lf 12175328519692063703106) (lf 2056439) (lf 126459138850916)) (node (lf 10994736881380318609442) (lf 6107619411) (lf 3178761) (lf 10994736881380318609442)) (node (lf 12282388627) (lf 8523604059) (lf 1597596) (lf 12282388627))) (node (node (lf 3025491222364862709779) (lf 565315) (lf 132507057627309) (lf 1597632)) (node (lf 303139) (lf 7315497029) (lf 17114783927) (lf 303139)) (node (lf 7315234853) (lf 121510330671253) (lf 3350935) (lf 7315234853)) (node (lf 1098981675319459988) (lf 1153045214564942032) (lf 1572899) (lf 1098981675319459988)))) (node (node (node (lf 2483101701) (lf 16845873339) (lf 1099004218327990436) (lf 16107044899)) (node (lf 99516339626117) (lf 125908377247941) (lf 8855513644349823500462) (lf 1925187)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 7248511036) (lf 6641602578041397330052)) (node (lf 12819226791) (lf 1794139) (lf 3309933) (lf 12819226791))) (node (node (lf 4764803079) (lf 1564735) (lf 1108012517094375590) (lf 16107503728)) (node (lf 5838921751) (lf 127008023109831) (lf 1007715) (lf 125358687682646)) (node (lf 8486285992611741450374) (lf 16174948557) (lf 141303419248833) (lf 8486285992611741450374)) (node (lf 8855234388183685070992) (lf 123709890978005) (lf 1835152) (lf 8855234388183685070992))) (node (node (lf 756683911430455428) (lf 1144019871287689390) (lf 2056427) (lf 12214362166)) (node (lf 846763051944411276) (lf 1925325) (lf 2056419) (lf 15435915366)) (node (lf 1925293) (lf 14295916691) (lf 3227941) (lf 1925293)) (node (lf 33538661720085) (lf 8523604047) (lf 15302099044) (lf 33538661720085))) (node (node (lf 14161191059) (lf 1614019) (lf 69826572574823) (lf 15302393956)) (node (lf 1351843) (lf 14832738501) (lf 2056315) (lf 1351843)) (node (lf 15906250925) (lf 1098999269653364884) (lf 3293509) (lf 15906250925)) (node (lf 34088551858198) (lf 6913040483) (lf 1335363) (lf 34088551858198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bc633584490ce1 0x82e10584dd0425 0x7b60f684d503ed 0x7b20fbc1cf041d) (w 0x14a2109c09f022a 0x1bd612586f38a02 0x37a37bc3510715 0xdb237cc1810306)) (q (w 0x5aa37dc5190982 0x14a2128c25104ae 0x14f41fd46fd8982 0x1a618180688dff) (w 0xc0e0e1809703c5 0xe4a380c23703e1 0x108a381c4f507da 0x43220ec41d09a2))) (q (q (w 0x1c2a285470aba 0x1374273843a8847 0x136c270852c8e0b 0x1c2626181fe8e0f) (w 0xdf2385c4c90715 0x7fa1bec38509a6 0x1c3606183858386 0xe5a387c35106dd)) (q (w 0x140428e471189ea 0x1c56061838c8e27 0xd4406183dd0715 0xe5426d839a8e2f) (w 0xe6e1f282b3072b 0xe0238cc4cd03e1 0x10c238dc0a50536 0x16ac2c7471d87fe)))) (q (q (q (w 0x1c861a383f08e3f 0x10fa255c4490955 0x197415c84f9026a 0x1c8e33d862b0d02) (w 0xe62392c2b9087d 0x140429247278572 0x1cae26085248e53 0xa4c1bd472d8712)) (q (w 0x1cc61a883708e5f 0x5aa399c5010a4d 0x3fc08781170db2 0xf9c15d83948e6b) (w 0x1ce622386ca8e6f 0x79239dc1af02d5 0xa4c1be473d8386 0x1d060dc82728e7f))) (q (q (w 0x164a3a1c34707f5 0x55c16b856f0b32 0x1d1e09982108e8b 0x2743a4c1d303e1) (w 0xc5c18d872c8e97 0xc6e0dc826a862f 0x15c2396c2bb0035 0x83a2b8c1570aaa)) (q (w 0x11fc295474d89ee 0x1d460e781f08e9f 0x1d4e16682fb059d 0xdf23aac17b02d5) (w 0x1d5e14983cb0136 0x11023acc1d70035 0x82a3adc13509f6 0x9640b5475d825e))))) (q (q (q (q (w 0x1cb6140872c84b3 0x1d7e07f8101029d 0x1d8626d84e90421 0x55a3b1c4c906e1) (w 0x4dc0a8456f8ade 0x1d9e19484a28ecb 0x12ca3b4c53f0975 0x1d64108476b8602)) (q (w 0x1d6609a84fb057a 0x1db61b280d50769 0x1dbe0d7810f02a5 0x40c2fa84fd0421) (w 0x6e40a847718202 0xeae1d584ea8ee7 0x107a3bac3cb0e7d 0x143c27547778532))) (q (q (w 0xb5c38f85a08a1f 0x169c2a545a1891a 0x107c0c284788e3f 0x6140a947798832) (w 0xe0a3bdc47902fe 0x1c7c2c8477d876e 0x78238fc2d7000e 0x169c2c8477f8386)) (q (w 0x1e0e25f84108f03 0x154a3c2c1c303f9 0x131420745538aaa 0xa1c20c455586da) (w 0x1d2604c87488f0f 0x14623c4c1d502d5 0x93c136478b8a02 0x1e3e113826e8f1b)))) (q (q (q (w 0x1e4633484630ce1 0x12d418f847705d5 0x12ca3c9c2810976 0x11ec3cac4bb02fe) (w 0x14340b547978966 0x1e6e05f838e8f33 0x152e2a6854b000d 0x15360cf819904d5)) (q (w 0x1e760f284c906dd 0x12d425d82fd08f5 0x143e1b0850e8f3f 0x7ba3d0c2f70a31) (w 0x4c40b547a3839e 0x1e9e231863e8f4b 0x9a23d4c0970e79 0x46c3d147ab836e))) (q (q (w 0x15b62b681568f5b 0x1ebe1b784c10a31 0xb5a3d8c4bf081d 0x8bc0b545918b22) (w 0x8ec119816a8f67 0x7923dac6850ba6 0x6040f847b78ec6 0x1eee04b81e48f73)) (q (w 0x80a3dec0970b9d 0x130c29447bf816e 0x151c2a280068f83 0x151e12587be8a8b) (w 0x14ba3dfc22704d1 0x117c3cc47c384aa 0x3dc07d87ba8f33 0x1f1e05b82008f8b)))))) (q (q (q (q (q (w 0x8023e4c1c30401 0x107a3e5c38d0992 0x118c28c47cd854a 0x1f46152837c8f9f) (w 0x146a3e9c35b072d 0x1eca3eac46b0456 0xc0420d47b3846a 0xa1c1be47d7883e)) (q (w 0x12ec17e84b48fb3 0x5c00980ca8fb7 0xe3426284308fbb 0x9b40d587b28fbf) (w 0x6cc12847e184e2 0x10823f1c26d04e6 0x11fc29247e589ce 0x2c00480ca8fcf))) (q (q (w 0x1fae24d816a8fd3 0x9b40ce817d037d 0xf941c947ed84e2 0xd841f083928fdf) (w 0x1fce1b183988fe3 0x14c23fac4fd018a 0x13f412a87f787ce 0x8c411c816a8ff3)) (q (w 0x1ff61ff84328ff7 0x8422bdc5ab0af5 0x7b23ffc05100a6 0xf3c1f84801820e) (w 0x201619484a09007 0x201e244848b0e89 0x1ff2404c4010875 0xf7437a480b88fe)))) (q (q (q (w 0x203e0d68270901b 0x9c413982530ff5 0x5ac3fd878c9023 0x1e3640881b5035a) (w 0xfea409c4bf0861 0xf041fa4815867a 0x118c28d481787c2 0x206e15484429033)) (q (w 0xdf240ec23f0de5 0x664138481f876e 0x94c0da816a9043 0x208e1368273049e) (w 0x5aa412c1390419 0xa1c1644827849e 0x13dc12a820c9053 0xa401581ec9057))) (q (q (w 0x1fe629e87f8905b 0x1d52417c3dd0de5 0x12c21f419b8336 0x20c613082688eab) (w 0x7ba419c3dd0ded 0x7ca41ac4d109ce 0x110a41bc4d109ce 0xd1c25d483989f2)) (q (w 0x1ae183806a9077 0x10ea2a9c553000d 0xf841ca483d89e6 0x21061f38394907f) (w 0x832421c1ad0f65 0x1f0a410c2531042 0x1eca422c4cf099a 0x211e139827104a6))))) (q (q (q (q (w 0x962424c21b04bd 0x4740f9425984b6 0x684106425b89de 0x7dc0cf82109097) (w 0x13ec412484d839e 0x213e27d81f6904b 0x21260fb884d1091 0x7ca426c2bd059d)) (q (w 0xf9c38847b98f72 0x49411f820a8e23 0x214e23f84a890a3 0x7da400c2271001) (w 0xffc21a485584b2 0x73c42481f090af 0x215627b88549093 0x216612a84f703ed))) (q (q (w 0xb3a42dc7990a5d 0x44066485d868e 0x58c11e40cd819e 0x100421c40cf82b2) (w 0x217e15e885c847b 0x1e62430c2a90591 0x218e29a8531092e 0x13fc0ff823f0a61)) (q (w 0x1e042be48658986 0x11a42bec29105ae 0x210c411478188c6 0x6d41394823908e) (w 0x135c29a4843846a 0x60c09045338a66 0xc40344121805e 0x48607f812080d3)))) (q (q (q (w 0x1272251c45b0945 0xa04161449d88b6 0x127e22d849e8587 0xa9a201c2850805) (w 0x40409e42a784fe 0x5060808140827b 0x128209fc101027d 0x116423c44a188b6)) (q (w 0x11ee22c847a88f3 0x48a08fc0ff023d 0x116c3b3412381fe 0x66e07f819a8a6b) (w 0x11c23b3c45b1009 0x137438c447188a2 0x4ae07c812a8e33 0x732096c0f90259))) (q (q (w 0x9dc14841cd81f6 0xabe13c82ae8523 0x42a158c2790561 0x9dc147410b81ee) (w 0x1236229848c851f 0x1d92086c0f70219 0x17e43da476580b2 0x1dde27687768f6b)) (q (w 0x1e4a3e6c4ed0f99 0x11643bd479382be 0x2016222880a8ef7 0xc5a3acc2810eb1) (w 0x11443c0431787b2 0x201e22988068f03 0x1a211c0f70845 0x152400345518aa2))))))) (q (q (q (q (q (q (w 0x1e2a780068a93 0x55a2a7c56902ad 0x15cc0e641578ad6 0x15a62c682d6839b) (w 0xb5a2b5c58f05ad 0x165416b45738b26 0x160e2d4858285af 0x15a22a7c5a90a9d)) (q (w 0x16ac2a445698b52 0x55e2d581568a93 0x15622b5c5ab0ad5 0x169c2af45598b4e) (w 0x15962d385648abf 0x16722c3c5a70b0d 0x168c003458d8b4e 0x15fe2cc857e800f))) (q (q (w 0x15422c4c5990b11 0x16642b945518b32 0x156e2bb855a8ae7 0x6a2bbc6a30035) (w 0xa0c00d42e185c2 0x9fe13f801a8507 0x6a2c7c5fd0035 0x9d400d45938d42)) (q (w 0xa06140801a84eb 0x6a142c2850035 0xb9c00d42db85b6 0x1656317801a85cf) (w 0x6a2ccc6990035 0x19dc00d459d8d1a 0x169e355801a8b47 0x6a2d4c6a70035)))) (q (q (q (w 0x198400d45ab8d22 0x18be34e801a8bfb 0x6a330c6950035 0x16ec00d46498c92) (w 0x6e2eb801a8b77 0xbaa00cc01905d5 0x3c17545d78c02 0x5600a82ea801f)) (q (w 0x15da175c61d0bad 0x41420145778c3a 0x163e07a858e8807 0x9d22c9c61b0b25) (w 0x41414242758bfe 0x16562f68594850b 0x16722ccc6110b31 0x17e42d1459d8c0a))) (q (q (w 0x169e31285a68b47 0x16aa2d4c6210b51 0x17d42fe45ab8c12 0x17f630a862e8baf) (w 0x1922300c60d0cc1 0x16c42dd462f8be2 0x6e2e5801a8b63 0x10822ddc2770f01)) (q (w 0xb42210c51f08c2 0xb42324c3470532 0x10fa33bc347053a 0x1a4609a868d89f6) (w 0x1a561f183e90029 0x1d940a7817b0245 0x70c0f14699826e 0x45c0e981f28d3b))))) (q (q (q (q (w 0x1a8e12c874c8d43 0x15ca353c48f0969 0x194a2b9c3db07aa 0x1942355c65908fe) (w 0x1bba3a6c6590896 0x19c23c0c6dd0896 0x1b8a405c6690896 0xa0a423c4470896)) (q (w 0xfc2433c7610266 0x10ea434c3e90672 0x1004247886b826a 0x6cc413486d89ee) (w 0x6ce139826d0356 0xa3a413c03303dd 0x484074486f8af2 0x12fc28c487183da))) (q (q (w 0x1d8c0f148738822 0x21d6059854a8ec7 0x21de22884530951 0x2cc43cc1cb03fd) (w 0x21ee01383728167 0x132a43ec4c903fd 0x29413a4407880e 0x28c1bf487f813a)) (q (w 0x220e15987029103 0xffc442c47f0861 0x5400c85a2910f 0x542d34889801e) (w 0x14a2445c6ed001e 0xda4265488d848a 0x3f4208860e911f 0x2ec43a489181ee)))) (q (q (q (w 0x21d605b81fe8177 0x1a5c449c463081d 0x146a44ac27704fa 0x206244bc45108ae) (w 0x15d411648998a02 0x147244ec5691137 0x13c438d489f8a0a 0x63c0c885268e37)) (q (w 0x9ec13b836c831f 0x13e415c83929143 0x9ac11a88629147 0x147a452c53b04aa) (w 0xa242aa48a782e2 0x10c21a455588da 0x6440c687fc9153 0x22ae1ff8410831b))) (q (q (w 0x22a2456c3190861 0xbbc14748a98082 0x22c624784ba915f 0x1492459c3ff081d) (w 0x103a45ac45708a6 0xae421c48b785f2 0x22ee1ff88a89173 0x220245ec34b0595)) (q (w 0x146a440c4f106b6 0xdc13f47b18f62 0x5ce0b988a6917f 0x7da453c35b0e4d) (w 0xf4437948c189fa 0x22fe07f88be9187 0xf32444c6851111 0xa02462c38105fe)))))) (q (q (q (q (q (w 0xbcc37d48c78032 0x169424642f385de 0x232e247843a9193 0x233624981390875) (w 0x95445281b510c5 0xe62452c53b09ee 0x233e27e82bb018e 0xdb2468c2930591)) (q (w 0x944431435386a6 0x94442d48d38a76 0x216e29d81b5035a 0x13c411b80a30ea1) (w 0x216c24787da91ab 0x228a46bc53b091e 0xae416748d986b6 0x237600a88be91b7))) (q (q (w 0x222e37680191115 0x237e0da81ad02d5 0x238608180ff03dd 0x238e05180a50035) (w 0x9ca472c23703d9 0x8dc47041bd837a 0xaec46348e78b96 0x542d448c78566)) (q (w 0xa02474c6e90032 0xd6c38d48eb813a 0x23be14b82d091db 0x238a478c337059d) (w 0x68409e48e3813a 0x100a479c43f0872 0xb4163440388ba 0xa9c163402d859e)))) (q (q (q (w 0x23de04e838091eb 0x127a413c82703e1 0x11c16448f98346 0xaec063839491f7) (w 0x23fe1b1828291fb 0x1e5a480c2a70591 0xaa41674903892a 0x241e19184a0920b)) (q (w 0xaba484c8a10d15 0x15fc2cf490b808a 0x5e401284710522 0xa2437d447186de) (w 0x4a4100459f88da 0x15b42a880bb0df7 0x4bc10640bb8ade 0x243e1f58392921b))) (q (q (w 0xdca488c11502a5 0x372489c28d012a 0xccc1fc49158102 0x246623f8728922f) (w 0xb0a036c04d00d9 0x123c42d491b864e 0x1243aa491d89e6 0x247e23984bc8eab)) (q (w 0x248600c800f0b29 0x248e31b844b0c7d 0x2496421825104d9 0x107a493c0c30ded) (w 0x15e41484929906e 0x112431f492b8a8a 0x106a497c639125b 0x212a498c4750236))))) (q (q (q (q (w 0xd6c1cc484b8346 0x24d604c85949267 0x4fa49bc32d093d 0xc5c18e4939809e) (w 0xc761ad837a862f 0x14cc298884b0f31 0x41c439493b84b2 0x24fe14c837a927b)) (q (w 0x20ca4a0c24f0335 0x66409f48338172 0x25064a087a29287 0x1eb24a2c3470979) (w 0x27c12d49478476 0xffc222841084b7 0x24d604f89349293 0x5419988fb0735))) (q (q (w 0xaec1df8377078a 0x25361a383f89297 0xe9e1d083a706dd 0x7f607c80fb03f9) (w 0x253e13d82790e29 0x254634b844b1129 0x9dc13d809706e1 0x9b4110819a92a7)) (q (w 0x1d04316419b84e6 0x175411b86930a7e 0x25564a986470d4a 0xfd429e85010d51) (w 0xdec01a837e92af 0x256e04080c892b3 0x132a4aec3710d15 0x255e13e827b12ae)))) (q (q (q (w 0x257e1d683b107e9 0x13bc23c87e503e9 0x2544033802f0062 0x35411b827501d2) (w 0x12941b8808d0baa 0xb7413b827b12aa 0x253c3474031875a 0x21fc278837e80cf)) (q (w 0xeb41d980310d16 0x3560e189568063 0x1f96050829b06f9 0xec401880d50c8d) (w 0x2192018c65f075a 0x140435484f5016e 0xc6018869281ab 0x9f413b844b081d))) (q (q (w 0xd361a683f690cb 0x132a4b0c46310c9 0xc433a49638a02 0x259615a84388063) (w 0x7b24b3c4f30932 0x123c2964969822e 0xf9c354496b89e6 0xccc1f9496d8a02)) (q (w 0x13e445c496f87ca 0x9ec13c838c92e3 0x25d61f4853292e7 0x1a824bbc2990701) (w 0x8dc06d46a189de 0x13e41cc40db843a 0x25ee0c2811e92f3 0x7b2393c4f90e4d)))))))) (q (q (q (q (q (q (q (w 0x8dc06c419b8336 0x36634f819b043a 0x18b210ec9690c59 0x2584352497d822e) (w 0x1a4c06c853f12c3 0x366018897d0d2e 0x52a4bec0db03d9 0x18b4092897f8372)) (q (w 0x111c44a88570d4a 0x1a6a4c0c69704f2 0x20403389810e4e 0x872033c97d0112) (w 0xc406c806701b6 0x21c0f940898cbe 0x36403384ef0112 0x2572018c65f0062))) (q (q (w 0x9ec018808d10fe 0x256c393403184ee 0x19e1ad84470d36 0x14ec06a83e70d25) (w 0x225428086a50d52 0x9f4265894f0d1e 0x1a3c345806704f6 0x197c0e1894f12a6)) (q (w 0x19e34b80310c8e 0x7fa043c02d11e9 0x432044c0b7047e 0x28413a40d58abe) (w 0xd6c4bb40d980f6 0x1a3c06c80db89da 0x254c34585d5129e 0x197c018864700ce)))) (q (q (q (w 0x10043bb40318cea 0x36614c841c80cf 0x21d210ec33b07f1 0xbfc1c042758386) (w 0x23141bf433b86fe 0x9d61258274912b 0x23161c98051072d 0x23d629688f90a61)) (q (w 0x25da47cc2990831 0x70c265495b89da 0x25de13e827b12bb 0x23124bec33505a1) (w 0x1a524c0c4d709c2 0x14f437f83f5067a 0x26161e886f49307 0xaec39b83950d52))) (q (q (w 0xfca39bc94f0d1e 0x9d43544987867a 0xf1c44089830c8e 0xa5416449898d3e) (w 0xedc4b78015067a 0x1a7c4aa895106da 0x25324a8c27704f6 0x2544345495587ce)) (q (w 0x11fc39949519312 0x1a6c4c5c24b1313 0x14fc27c86a90d4a 0xeb44af88c51306) (w 0x3344a883b30762 0x1cdc02380510d3e 0x197c34986750baa 0x8dc4b440318062))))) (q (q (q (q (w 0xece11b80e2819b 0xedc04686470baa 0x9ec484837112a6 0x1cc239bc68b04ee) (w 0xa641be4909811a 0x257e1af837e92a3 0x6a40a5819f04e1 0x18b408b87410f66)) (q (w 0x19d434f85ff0a7e 0x1ecc0d1879e9307 0x6e43a0884304e2 0x14fc316869f0bfe) (w 0x11e24c1c9830cea 0xd7c4ad498d8312 0xc439b8674931f 0x100420f403186ce))) (q (q (w 0xd6c4a5837a8e6f 0x252c38a868e9297 0x9ec34f827910fe 0xf14272877890ff) (w 0xa6443f837d12b6 0x1a7c27780310d16 0x1a5a018c9830cbe 0xc64c1803112c2)) (q (w 0xc434589530c8d 0xe244b6868e8d2f 0x9e44ab83d112ee 0x19d41e381c304f6) (w 0xc4323865f0d2e 0xc8419185328063 0xc601885d48cbf 0x1a5e27c82b90881)))) (q (q (q (w 0xd14032c06500e5 0xc60188692868b 0xc7243fc3350975 0xd841cb431d8532) (w 0x107c4bd84189297 0xb424abc4d309ca 0x4d40a74961868e 0x25de09a821092db)) (q (w 0x25ee0e784ef03e5 0x22124c1c3e70a59 0x47a13ec27d04f2 0x45c4bd48858306) (w 0x264602d814e92f7 0xb1c0168301054d 0xb6419c89029327 0x1c2c10043398a72))) (q (q (w 0xe5c16088fe9207 0x7ba47fc4f9072a 0x1cea4cac11703a2 0x13ec106473b834e) (w 0x26661a8838c932f 0xb44194804b0585 0x13cc21c499b858e 0xbe41d082d6933b)) (q (w 0x229e27c88a6933f 0x90e12182490e89 0x10c421a81950255 0x268e20086909343) (w 0x2696199833d0029 0x269e05f870b03fd 0x23a6374800f11d1 0x243a18ec4ed0639)))))) (q (q (q (q (q (w 0xe2a487c4f506c2 0x26ae1a889a98172 0x15b2397c3c50e5d 0x5dc28f40d581aa) (w 0x20824d6c22b03c2 0x268c2f5482189c6 0x26c6129890c935f 0x1d1a4d9c47f0865)) (q (w 0x118c4484747818e 0x26de099858e936b 0x17224dcc23f105d 0x27c2e449bb8132) (w 0x4cc4dd89bd8b1e 0x53a4ddc1cf0422 0x17da4dfc1150052 0x5440f581e91282))) (q (q (w 0x26fc2c78047029e 0x7a603c8619040e 0x26f20f5c46310e5 0x1e40f4820d009e) (w 0x187a0f4c1cf1376 0x17dc22381b91366 0x53c0a881170c1e 0x8244df858f008e)) (q (w 0x188c07e80f900f2 0x7a427d861309ee 0x12dc1a585ae840f 0x11f423f861f0372) (w 0x3e4448843308c2 0x16be307844701fa 0x184c27b8623022e 0x1d724a0c1e909f6)))) (q (q (q (w 0x7bc3d989bb84a6 0x73c30c80f51282 0x17dc10381e9099a 0x83404089b683d3) (w 0x5ac127822503ee 0x13342678115021e 0x3d43d981f103da 0x17dc0f481cf0c32)) (q (w 0x184c2d78622840f 0x94c09789971056 0x7a44bd85f7040e 0xf441c541e9839e) (w 0x4e440442078a6e 0x7a60f485ea844b 0x163a2d7c72b0715 0x3e41004809801e))) (q (q (w 0x642c7494181f6 0x25024dbc00f002a 0x2fc4a049bd816e 0x22e620088b89283) (w 0x52a0fec24b03f9 0x67438249bf821e 0x202600a88089383 0x26ca4e1c3d10fcd)) (q (w 0x26d24d9c0fd01f2 0x183a4e2c60f0896 0x8bc4ca49b5936a 0x26f42f9499589de) (w 0x94440741e983d2 0x203e49288430f66 0x104c208846d051d 0xe07e80f70006))))) (q (q (q (q (w 0x163a147c34f12b5 0xf0c4db4843802a 0xdf4492c6190796 0xa1c2bc85690616) (w 0x2244209846d0006 0x185c2fd828f0c1e 0x23407e84cb06ae 0x3dc07d81e50b92)) (q (w 0xa3e30181e90bde 0xb1434884d106fd 0x184c2f581350ee6 0xdf414c860f088e) (w 0x17ee1e3860a8617 0x132c1a7828f0616 0x172404685f701fa 0x17bc07b80fb03ca))) (q (q (w 0xe0a147c60303d2 0x2714185c4ed0532 0xd3c147861f0bf6 0x172404680fd0996) (w 0x3dc07d860303ca 0x802147c1e90bde 0x3e414785f3017e 0x24943ec428f81f6)) (q (w 0x12ec2308335082a 0x111c309848f0d4e 0x3f407b895b0c1e 0x140431181b90a76) (w 0x10041e587788bf7 0x183c27682990616 0x187c224844b0c26 0x17242fd86178c32)))) (q (q (q (w 0x125443f45fb8bee 0x11cc08c88428ef3 0x184c223860f0eee 0x186425d84bd091e) (w 0x1de41af835d09ca 0x1f6419f88088fb3 0x18640dc853b0ef2 0x10fa3ecc35f06ba)) (q (w 0x4642c78137057a 0x112c309860f0eee 0xd7c3ec861f0892 0x7923ecc4db09ca) (w 0x17dc3ec85fb011a 0x7a42f780f701f6 0x17ee2f585010c46 0x11f421989af0c25))) (q (q (w 0x3e41c682070552 0x2e412a84f701fa 0x144c44889410be6 0x17bc07b80fb03c2) (w 0x188c26084ff03d2 0xa3c2fb85fb0a02 0x4440a942078c06 0x144e0ea820c851f)) (q (w 0x81a2fdc50d0e75 0x81e0f485ef0f8a 0x7923ecc5850561 0x7a42f780f701f6) (w 0x89627d82249013 0x26ca421c3e707e9 0x13fc298487f8892 0x22461e3874289ff))))))) (q (q (q (q (q (q (w 0x17bc2e487c50c06 0x17ca305c60b03d2 0x118425949258f8e 0x7a43e285ee9283) (w 0x26be15c89a28f8b 0x14ba4d9c2070c0e 0x188c12a826b0bf6 0x1124219887f08fa)) (q (w 0x3e427e89b30c26 0x181c07e861901ea 0x17dc4e285eb040e 0x182c30f81e1044e) (w 0x3ec0f485ef01ee 0x3d607d80f9124a 0xc5415785830af1 0x111c3fe88570006))) (q (q (w 0xe103800501f2 0x3143b9805b0b1d 0xc30988a7026a 0xd6c4ad88cf0c1e) (w 0x25c10386070c06 0x7a42f78809011a 0x27141e3830a8007 0x1484001861f0a82)) (q (w 0x181c3e2860306b6 0x202404685c9040e 0x7f42f9400381ea 0x26d2001c5f70006) (w 0x180c1ad895b0c2e 0x23410386070f8a 0x3ec07b85c903ca 0x14ec30f81e90bde)))) (q (q (q (w 0xc31180f50bee 0xc1c4c640038bd6 0x3d629c8868800b 0x251a07bc44710ad) (w 0x13b449f40f989de 0x3f627e874681f7 0x221a0f4c451133d 0x111c45541fd888a)) (q (w 0xc2e1dd859e840f 0x1a6219cc2e50671 0x13cc46b45798012 0x163e29d880e8b07) (w 0x24ea2cfc44b1125 0x2c05745c989ee 0x1364220400b8156 0x1642bc40ab887a))) (q (q (w 0x10f616f8582815f 0xbca220c3bb0aa9 0x1e43f942f38776 0xe643b888668aab) (w 0x23722bcc7f509fa 0xc49545838032 0xd3629c834c8bd7 0x7fc09382170175)) (q (w 0x3422f7c0030402 0xf409545f3817e 0x17ee05a838a8bef 0x1c7a301c53f1121) (w 0x1bdc1c480b50556 0x29447546078006 0xe72307c37f0c17 0xdb2309c4f506c2))))) (q (q (q (q (w 0x252230bc3bb0f42 0x1e0c40c461988c6 0x116c3f5461f88c6 0x16c2311c4f30886) (w 0x170c00a800f0032 0xd0c1e483f68d33 0xccc1f483f68687 0x1d1e09a882a8e3f)) (q (w 0x1dc6023804b0729 0x1e0e27c82b90fe1 0x141e28383d30a49 0x1f1605c83dd0b5d) (w 0x1fae05c83d50715 0xac2384c7090a4d 0xa2c1b8458b8b16 0x16142b58549012a))) (q (q (w 0x80c05980450562 0x1bdc1ea871501e6 0xa2e00180b906a2 0xc1e983d90e89) (w 0x134427283828a93 0x201e00188068fe7 0x1a2a2c0030a89 0xc2a940078006)) (q (w 0x152e001854a8aa7 0x15ba2a8c0030aa1 0xc2b8456f8006 0x15b6001856c8ae3) (w 0x55a2a7c0030a9d 0xc3a241578006 0x2ee00180ba8e8b 0x352121c0030485)))) (q (q (q (w 0x159c09640038006 0x111c33540d58aa2 0x15442b745678cd2 0x203e200886a9013) (w 0x215e0c2817b096d 0x151602b85450aad 0x4ae2b685650255 0x6400780150c01)) (q (w 0x154c16b45578da2 0x21a63fd827290cf 0xd8c27e80c5072d 0x544015814a90ff) (w 0x1e9608087a4910f 0x22462b485970779 0x7840f180230845 0x61c0bf826e8047))) (q (q (w 0x149418784a68847 0x77c20b4893890a 0x1a8c097878883bf 0x96429b47898416) (w 0x235e27d89769157 0xa6c1be80290591 0x23ae1ee89a891bb 0x23e2492c4fb101d)) (q (w 0x23e622e845909da 0xe5a495c82f0dd9 0x13ec43548c39186 0x13ac03f857690d7) (w 0x117422f882703e2 0x24fe1a887149277 0x251e2c885870561 0x25de26684dd104d)))))) (q (q (q (q (q (w 0x1d124c6c09701a1 0x24e4107499f88d6 0x23e435b4939841a 0x6dc34c49a98dee) (w 0xba417282df0c7a 0xb962a9858a85bf 0xaa433780bf0f95 0x10ec21c8125026a)) (q (w 0x116c22e89710d8a 0x1a66060838a8b17 0x26ce01a807b0501 0x59436c87350835) (w 0x1cd622e845902d2 0x21ae22e845b10d5 0x21f605f887d0e29 0x116c22f83e70a6d))) (q (q (w 0x26d60e7820c8a6f 0x1cd636c84ef0e69 0x26de0ba81790821 0x116c22f84f51305) (w 0x26f626a820c9307 0x8524e2c4ed0835 0x12ca4e3c23f0162 0xee428c49c98a72)) (q (w 0x22be45789cb8a06 0x273626684dd03dd 0x1d124e7c5710b49 0xb7c34249d18906) (w 0x274e280851a85bf 0x1d124eac1070c31 0x12d2233c46708ca 0x12d616f845908b6)))) (q (q (q (w 0x116c22f84f70f85 0x24c04780ba8f87 0x12d625a86e893af 0x1ba4342853f0da1) (w 0x158408544b5896a 0x2d404880d08dd3 0x1d8e04b876293b3 0xe9c2ba80970459)) (q (w 0x1a7c22787450a9e 0x15d61a483f2845b 0x146229bc4f50a6d 0x154a4edc5030742) (w 0x13aa4eec0b5017a 0x146a4efc65709e2 0x1d124f0c5050452 0x14f43e149e382e2))) (q (q (w 0x1b8448c86ed0f87 0x12d4368863d10d6 0x2ac370486b8d0a 0x49425a845b0fce) (w 0x9c2f749e58982 0x167c20884a902e2 0x10bc36c84631032 0x188c37084491352)) (q (w 0x13141ac89e50dda 0x1c2c09282a90982 0x2fc481838f0716 0x18740af886b0cde) (w 0x1a7c22e844f02d2 0x11ac121415f896a 0x1c4c28d83bb0772 0x1efc280869f089e))))) (q (q (q (q (w 0x17be25a823f05be 0x1bb443586f50cdd 0x1b14368823f0a6e 0x70c4ef461d82be) (w 0x1f4c05881ff0382 0x117e22e845f06b6 0x260c29b853d04b9 0x5a40b286f30dda)) (q (w 0x21ac0af86c50da2 0x25c4370415f8c3a 0x97622e845b0892 0x14de17882f9094d) (w 0x15da30ec3dd0dd9 0x15de27e887f118a 0x2fc01f803d0f95 0x14f411f892a8c47))) (q (q (w 0x179411b827304d2 0x1efe36282df0d0a 0x156e16b855b00ad 0x1efe32b87bf0da1) (w 0x17923e5c1570ac5 0x1f0c30e486b846e 0x1a1436286d102be 0x146417884a68c3b)) (q (w 0x1f5412147c388d2 0xf641e985230f86 0x57c34f844f0a02 0x14ca121c70d096a) (w 0x8fc12186ed0a7a 0x1a1430e866f0e1a 0x1b440af83d108b6 0x15da121c7bf0d8a)))) (q (q (q (w 0x8dc49d821309a6 0x73c27e80fd0bca 0x187631e815f07a2 0x5a40b2886b1061) (w 0x57a0b2c52105be 0x13e437042df81e6 0x1adc16f898908be 0x1a1430e816488bf)) (q (w 0x14f44c141658486 0x1b4434281650dda 0x14f434241658486 0x8a4116461d9306) (w 0x1b6422088190456 0x121c24286e1101e 0x116c16f85271312 0x59432b815f0c7a))) (q (q (w 0x90c27e84b50a02 0x18405080e0845b 0x24542e185e5078e 0x1adc1ad87d30aee) (w 0xba40b484fd045a 0x90c368815f07a2 0x145c43d810c80c3 0x153c449855d08c6)) (q (w 0x12d422782490bde 0x1f2c09640e18a02 0x26240ff8041090e 0x8a407087850a4e) (w 0xc0c3d480970456 0x70c25a8501089e 0x1a14030866f08be 0x195c121815f07a2))))))))) (q (q (q (q (q (q (q (q (w 0x1bb2020c4b502ca 0x1b4412180410c3a 0x1cc426687868083 0x1b1435b80970b16) (w 0x1cd432b825d11f2 0x112422586e10db2 0x18f422e84590082 0xd4430b4041896a)) (q (w 0x386237874480c3 0x10720afc0a10fa1 0x12fc2194165858a 0x16620b4c47f0fce) (w 0xe32116c09f0132 0x90e4ee8553055a 0x97617984690959 0xb1614488b706d9))) (q (q (w 0x115c0aa81cd0995 0x7361d284ca82ab 0xb7e30382ab1159 0xe24174c3150e51) (w 0xb7c2c842f387b2 0xd44003854b02aa 0xee4281851c800f 0xb7e3f582d682ab)) (q (w 0x17a42e888590ba5 0x113e11f8732874b 0x17a43ee853d0b91 0x8dc11a85dd074a) (w 0x116602081cf03da 0x27641c683130ab5 0x24d401d8007016a 0x10140ed823710e2)))) (q (q (q (w 0xbd41db83a70c56 0xd441b8828d06de 0xffc31689ab0c76 0xec3ec838c800f) (w 0xf6c49a80b90ad6 0x173411b800710e2 0xdc41d383b705ea 0x18b4202835106de)) (q (w 0x1e4d5862b0c76 0x66c29f87a710e5 0x41c43880df076e 0x101411b81ed0242) (w 0x2342e686350082 0x156a003c62b000e 0xe9c17a828d0c46 0xc4c1b783710be6))) (q (q (w 0x2fc37b83510e2a 0x90c16282de8243 0xc4c31d862d07fe 0x2fc37b83510e2a) (w 0x1c54189828a8337 0x254048819b06a2 0x1bdc316863b0242 0x2292003c007017e)) (q (w 0xe942f485e70fba 0x842f5419b8ba2 0xc4c010857c858b 0x1bdc1d3838d01a2) (w 0xd441b7837105ea 0x18b41d2c0b905bf 0x23ca22dc0070c76 0x18e4320840109e6))))) (q (q (q (q (w 0x15f401d82ad07a6 0x18dc31d862d0bd6 0x24404a83130552 0x2e437b8351071a) (w 0x13bc04682370ea2 0x173431580070c6e 0x4742ca445d88b6 0xb5c121828a88bf)) (q (w 0x18b422e836d0742 0xc4c04880950c76 0x2e437b8351071a 0x173411b87510c52) (w 0x18dc277845b011a 0x185a22ec62b000e 0x3cc0ff84b58986 0x18a405c86f706a2))) (q (q (w 0x13bc04682370ea2 0x173431580070c6e 0x79a003c45d08b6 0x13dc372445b8a2e) (w 0x258a22ec21109f6 0x154c15881c707fe 0x161c1c680d1007e 0xf6416b859113ba)) (q (w 0xa341d3836f05ea 0xac61a8809706e2 0xfdc19e89a51241 0x954298850b0e3e) (w 0xac4320853d09ee 0x18ec31681210c52 0x189c04b836f076e 0xf4431a800706a2)))) (q (q (q (w 0xe94020862b1356 0x189c04b863b0c5a 0x14e41fa4007800e 0xe961a382c68563) (w 0x1d3a281c33d11d1 0x10fa0b4c16910a2 0x4040b5455b8276 0x83c108824f04a6)) (q (w 0x1154265455d8082 0xc54253457788ae 0x1424446430d861a 0x142410b85288b17) (w 0x123c200899c8a13 0x85627b82148b87 0x10412a85f904b1 0xeec1dc85908bcb))) (q (q (w 0x17be01788848bd7 0x181e08181010419 0x187627984011195 0x18f627b82550a61) (w 0x1062060c0c110f1 0x10412846578802 0x5ae020816a84a3 0x1eca337c0410f3d)) (q (w 0x1043fd46858082 0x1ade02087968d3f 0x208a362c0411021 0x10412c46d18082) (w 0x1b66020885484b3 0x1a8a370c0410fc1 0x10400746a38082 0x6ce02081b2801f)))))) (q (q (q (q (q (w 0x52376c0410fc5 0x10400c40158082 0x1a5602086948033 0x234a38fc04110b5) (w 0x10446f47358082 0x163e020858e8e9f 0x1e323c2c0411239 0x10446347878082)) (q (w 0x172602085c88f1b 0x269239dc0410e75 0x1042c147978082 0x1e7e02088688b07) (w 0x1e923d3c0411155 0x1043c447a58082 0x188430e86148083 0x1e2608086110c4a))) (q (q (w 0x1ece33388a50da5 0x17a43dfc2370ea1 0x1efc2ee47cb8ce6 0x14fc36847bf8cce) (w 0x1f460d282688da3 0x175a3ecc00f0c5d 0x200428f47e19056 0x1ecc36a47e390e6)) (q (w 0x1ece306864f0cfa 0x226a203c511080d 0x642eb45118a9e 0xccc445454f801e) (w 0x542fe47fb867a 0xb5a400c00f0032 0x228404882890486 0xd44489836f06da)))) (q (q (q (w 0x20460e787468513 0x1a12411c05d0591 0x41c4724831892e 0x14f429d86d290a3) (w 0x8d426787a290ab 0x73c2e4863d021e 0x21a623e84ba90b7 0x21ae338862110b5)) (q (w 0x66c3a0c2370e81 0xe1c42a886b0337 0x204414486cc90d7 0x1f7442d48798cce) (w 0x21442e8485b90b2 0x1e44387808d10e6 0x129443c853d10b6 0x1c202838710d6))) (q (q (w 0x253c144828a90a3 0x2343da81ec8513 0x17240ac810f06de 0x17e41a886870a72) (w 0x1ba2145c65d039e 0x21cc28f857302ea 0x118c38780950882 0x214433a867d0516)) (q (w 0x76c00383d10512 0x66a145c3d507b6 0x66e1c386ef0a7e 0x234439810708b1) (w 0x19cc0cd84630e1e 0xa2c36a86890512 0xf441c383db07aa 0x404415419b800e))))) (q (q (q (q (w 0x110604b836e8517 0x110432d45c98c8a 0x138c145869e8883 0x9c41368531034e) (w 0x193c27b82550a7a 0xa2e04b87bd0c86 0xf6c1ea82890e1e 0x1c0cd85c90882)) (q (w 0x1f8a0cdc3d106a2 0x20c4135428988c6 0x1f8e11a82508dd3 0x9b2418c27104e6) (w 0x69c0d7868504a2 0x8dc2f348319062 0x214604686db12d2 0x33636580cd0bb9))) (q (q (w 0x1414288486b811a 0x147c25381730322 0x16ec177825d00c2 0xdb445080250afa) (w 0x1cd20b9c1db06a2 0x7cc473823509ba 0x177c08b84ef12d2 0x14f40b988510e82)) (q (w 0x2341e883db07aa 0x17a20b9c00710d6 0x1b744b48191846e 0x66c0b9825d811a) (w 0x4bc3424173800e 0x5ce0b9870e87ab 0x62c28282f7133d 0x89c34f851d0a3e)))) (q (q (q (w 0x6400a87d885ef 0xd0c1e087790a0b 0x14f41e881b907ea 0x89c0aa82f68687) (w 0x9cc0d7825085ef 0x196417b85bb84da 0xdb438a83130686 0x191c32785f10a7a)) (q (w 0xf443de828b012e 0xd440b98441000e 0x89c21041738e1e 0x4043f0428b906e) (w 0x5c081800d0026 0xa1c14581ec85ef 0x18ac08b808d06da 0x19fc1a885c909de))) (q (q (w 0x5ce387819b02e6 0x66e27b85e510c5 0xa2e00780190b29 0xd0e128873b04e1) (w 0x9cc136824f0e75 0x108604b864286db 0x193a220c4c303c1 0x110428e45c9812e)) (q (w 0x40c07f81f28883 0x104e1ff84128e1f 0x19423f0c0970cb1 0x11f42994851812e) (w 0x21ae29e883090c7 0x1c33385f50cba 0x25409082de8beb 0x30410180450a96))))))) (q (q (q (q (q (q (w 0x306061893f01e6 0xc41ed85910bea 0x152e0b983a10776 0x41c2c8c463082d) (w 0x13bc08b87368beb 0x11644ea80cc90e7 0x1b3409980cb00f2 0x1ecc42c88111056)) (q (w 0xe1c0e781f90cfa 0x33631a854b07a2 0x8ec3da82591219 0x11662fc84f7039e) (w 0x1ece08087dd0421 0x168a3dac53d10b5 0x964040820d0266 0x38c0f681830db2))) (q (q (w 0x84c27b81cf01d2 0x251c21584108db3 0x118c14684a90216 0x3e40a4867f034a) (w 0x11c2f2816d021e 0xec0998211041a 0x23404c83710b46 0x84c2b0838d0db2)) (q (w 0x2e422c86870ae6 0x13dc3d983510cea 0x1ed42e982b1039e 0xeec2a583db000e) (w 0x5cc1db80cd0742 0x17aa003c38707a2 0x24fc18981730182 0x8c411c83428183)))) (q (q (q (w 0x1914066c53d0b76 0x173c32785f10c4e 0xfc02b4007800e 0xb7c1c680d1051a) (w 0xdc42f585590172 0x3e61ed805786a2 0x6960d481b102d5 0x48609080bf05bd)) (q (w 0x95427b86070199 0x2e44b980568463 0xf6c0038173012e 0x15e4d18680800f) (w 0xdac12e85f503d9 0x9762f48237011a 0x11c10682670291 0x5b42d3855d0266))) (q (q (w 0x41c0858075139a 0x101c14689490486 0x84c0e786a906a2 0x1bbc320823706da) (w 0x1b5432d85e90da2 0x45c3d1416d8c4a 0x5d428d42df89de 0x25240b6810b0986)) (q (w 0x1b5436886ef08c6 0xb7c36e828d0c4a 0x190432d85e9046e 0x1e426887ca8217) (w 0x235c01d80cb0d22 0xdc408586e5128e 0x2e41c682a904ba 0x1bbc0e78351070e))))) (q (q (q (q (w 0x15cc2b083db05ae 0xe8436a86250da2 0x196c0b986a90776 0x1a2400386410ce6) (w 0x25c07c410b800e 0x1c08586a902e6 0x1e00386a90182 0x26aa020c2590081)) (q (w 0x45c4944007800e 0x3e600a828a8183 0x5aa085c0150a9d 0x139c348416d849e) (w 0x1a12ec8d702e7 0x4d44cb400787ba 0x1e00389aa8517 0x54a1a1c53f0e81))) (q (q (w 0xf6e08b89950e76 0x5b2203c1330ee5 0x2542a9416d84a6 0x121c293442b8122) (w 0x268c3b3880e88b3 0x5dc0f0454b89f6 0x156629f87868a9f 0x9722b0c4870951)) (q (w 0x1f4443b45738eb2 0x115c1ee85248b77 0x17d600385e588a6 0x49409a84330dbd) (w 0x1b3a303c45508a6 0x18ec341861b10d6 0x1c2fa86eb0caa 0x1b9c11f85ba8beb)))) (q (q (q (w 0x20ac37585590a4e 0x178c11386830d9e 0x115c30d84510a36 0x19b431d860708a6) (w 0x115c26581c10386 0x1c1a885f508aa 0x1b140d3869e800f 0x1d9c21d436d86da)) (q (w 0x17d63ff843e8b77 0x1d9a002c0050071 0x235c382820b0346 0xb2201cc13504ba) (w 0x1442303c33d052e 0x26c434246d182f2 0x1d064dc820c8db3 0x1b623acc16d0eb9))) (q (q (w 0xb0c16546d9839e 0x6e437485328ecf 0x11fc40946e98a76 0x15860c785608f0f) (w 0x5aa3d9c04505c9 0x7c40f681d1021e 0x120c09384328f6b 0x120e234899e824f)) (q (w 0x1c3c06086a104fd 0xf041e480188183 0x34401083708f97 0x125c0d4883a8fa3) (w 0x11cc14a841c8fbb 0x8e424b866e8fff 0x11f4055480f8d3e 0x46414e841c9023)))))) (q (q (q (q (q (w 0x46414e80051027 0x133426c841e800b 0x80418987b290b7 0x1ece1a8838d0dee) (w 0x144a204c40906e1 0x12f2133c73b04ce 0x264c4a24877867e 0x2114097893690f3)) (q (w 0x1354267882b0c7a 0x3fc080814a90f7 0xab41558866910b 0x2026094880890cf) (w 0x82a408c2a91021 0x4d4492854b0346 0x1e3e11f878e911b 0x5a61c580b102d1))) (q (q (w 0x24e244dc0790421 0x2aa450c20d0a9a 0x47420f48ab8922 0x13c21f48ad853a) (w 0x231e0ea8996916f 0x1d7e3af873b02a1 0x1cf2469c49b0875 0x16ec21f48d7820e)) (q (w 0x22160dc888491bf 0x1952473c4470c71 0x112436b48f992ba 0xad4455490d8db6) (w 0x5ac3d288d29157 0x12444b248d389e6 0x89624d82249227 0x184a24dc48113a1)))) (q (q (q (w 0x13e445c461387d6 0x22b627788ac9173 0x1faa466c4fb1199 0x112442947eb86ae) (w 0x1e9e27b87a690a7 0xb12172c27905c9 0x16c00242c584f2 0x1f7629c87dc800b)) (q (w 0x183a3dac8e10f69 0x7e42bc460f89e2 0x15f613b857c8af3 0x30248ec279128d) (w 0x114424140c189de 0x119e22884668907 0x126a433c27910cd 0x14ec407449b88a6))) (q (q (w 0x1ece4a787b2901f 0xa22162c03f0589 0x15448242898896 0xcf4199800e920b) (w 0x1a5400c87d89243 0x1a4074469587c6 0x1f66473863680d3 0x6960d2879311a5)) (q (w 0x1b923c9c2a91331 0x194a473c6dd088e 0x1b32494c651088e 0x109c1c447398e72) (w 0x18442238614884f 0x1894247883c9257 0x243241ec101020a 0x112c2f34847908e))))) (q (q (q (q (w 0x754469490d8bbe 0x4d412c899709ce 0x1884225861091a7 0x68e0d1854a926b) (w 0x24de32c84490ca5 0x12ea49dc3e311d1 0xcc1be493f8926 0x258e15287cd128f)) (q (w 0x1a4614282810d21 0x78a0d1c1a31249 0x139c4cb4965838a 0xaa423e823f0886) (w 0xe2c1c785af0dfa 0x206c1c445af89f6 0x1bf629586fd08fa 0x55a40dc35901a9))) (q (q (w 0x3542b183590aee 0x188c0ba8217025a 0x17cc34e8193003e 0x70c39e870d0402) (w 0x188e05f81f90062 0x206a4b4c09b0c5d 0x269c481838b0492 0x206e05f81f90062)) (q (w 0x9fa4b8c045071d 0xa7c17580150032 0x25c440d429f854a 0x62152c0bf1206) (w 0xd5c1c5481b8eda 0xd6434c435787a6 0xbec19180148d33 0x23262b888c885f7)))) (q (q (q (w 0x240e26d84e90419 0x9824b8c10f03dd 0x25aa4c1c15902ba 0x8fc431499387c6) (w 0x1f7e05f887d0fbe 0x14ca431c33307e1 0x1e4053499f893e 0x269e19e83f0934b)) (q (w 0xe3a4d4c2eb0505 0x1f7e05f87df07a2 0x5a63f384c102d1 0x1c72470c8e10be1) (w 0x1baa240c4810556 0x65c24649d1916a 0x10c48e448d8a4a 0x522292c3890716))) (q (q (w 0x934295491d836e 0x15e02b865c8a57 0x16a24eac2990595 0x19fa4ecc05900b6) (w 0x1a024efc681088e 0x231a4f2c6870892 0x19fa463c75f049e 0xb1a4f3c6870896)) (q (w 0x3a4f4c2d10096 0xe3a4f5c335067e 0x17ea05ec0bd055a 0x9f435245fb86b2) (w 0x27b61ee816884fb 0x26d249dc3e91275 0x5324dac13509f6 0x5ac3aa8705033a)))))))) (q (q (q (q (q (q (q (w 0x74c0e8827f0f4a 0xca424f414d89ba 0x1e961f38392833b 0x1e920b9c1730e8d) (w 0x27be27e87f909c2 0x1bac15c81730c75 0x1a0c36f866d0d86 0x1b9c0d8825882e7)) (q (w 0x1124106863b110e 0x186c21b8431024a 0x81421bc45508a6 0x10c2102c5390a62) (w 0x114c10286e70892 0x164c1c982a908aa 0xf9c43f84fd118a 0x138c21b42058e22))) (q (q (w 0x164c1c982a9040a 0xf9c43f84fd118a 0x13843fc8682840b 0x1b0c367866d040a) (w 0x164a0b9c1730dd6 0x81600a800f0032 0x8f221bc35b0725 0x14fc1fb423d8922)) (q (w 0x164e269839287ef 0x115c39480f30a4d 0x5ce0b989f188a6 0x10ec21c80530279) (w 0x5c0b380d680a7 0x59e26689bc827b 0xe4a31ec3e30c79 0xf9443149bd8566)))) (q (q (q (w 0x26f61f289bc90c7 0x23f443f802d0505 0x13f419982b3137a 0xf9448b48fd87ca) (w 0x9fc3c683a493e7 0x5400c800f11d2 0xe4c272844293eb 0x13941c9444389f2)) (q (w 0x27e6125820293ef 0x164a10ec3e50439 0x92c1c24593899a 0x27f627a87a493f7) (w 0x27fe24c82bf1339 0x280606380c504fd 0xe2639488110711 0xcee26a84e90675))) (q (q (w 0x135608e88370f99 0xd8c0eb80c50115 0x13742748392906f 0x280e003867a89bb) (w 0x9c4502c1d50e9d 0x4440a44a079272 0x282e34f826c9413 0x10fa506c6850f69)) (q (w 0xae4507c101020a 0x284e30484f91423 0x28561f683eb0a09 0x15b250bc3c105d5) (w 0xc340b782af0b0e 0x20e20b7c94910a6 0x285a41cc1050202 0xae441c48538792))))) (q (q (q (q (w 0xdf41db851e9073 0x28660038604942f 0x285e143840d142d 0x286e08280ff0eed) (w 0xbaa4c3c3c9130d 0xfe41df83c50666 0xf1440a4a1d87ea 0xfa41f182eb102b)) (q (w 0x238250ec53d143a 0xf9c1fc4a1f89de 0x41407f87d69443 0x7ca3ebc41b08f2) (w 0x3fc009810311c6 0x3fc0ad87d691c7 0x242c21847d7820a 0x2864509490b8866))) (q (q (w 0x78a50cc0ff00ce 0x1f4a511c4c30a2a 0x1f5c49a4a2587ce 0xae43d284a08faf) (w 0x13344de81611072 0x3400d47a589a6 0x1f5a513c013002e 0x184249ac93509de)) (q (w 0x14f44214a29943e 0x147c28083b70c4a 0x28a430684631032 0x289c0ed85f9046e) (w 0x89c0ed8a1e8a3f 0x342d148438a3e 0x185250fc013002e 0x8fc293847f0f4a)))) (q (q (q (w 0x129441581670c4a 0x1e9630681010206 0x165408080ff1239 0x2dc06880550b62) (w 0x5c009800d0bae 0x2343d785150f4a 0x76c07f88e103da 0x342cc8463044e)) (q (w 0x145650f8013002e 0x92c312853d0fed 0x14523d2c875047e 0x1456302851f1086) (w 0x185428fc4f90e49 0x1fde08281010892 0x1454421c3c71101 0x238a28aca270c1a))) (q (q (w 0x24d4003859d09e2 0x5c28a8609094a 0x283a28ac013001a 0x1f5c30a84cd0b76) (w 0x41408084a50892 0x11844e245bb82c2 0x3fc40c851b0c22 0x16743128501020a)) (q (w 0x5c00685bb000e 0x26e44cb41058026 0x184631281010206 0xa942a485230f85) (w 0x1c3431182490126 0x186c2ff86110bae 0x8a411586250a02 0x145431785bb020a)))))) (q (q (q (q (q (w 0x185400680170026 0x12ac19883f2854b 0x1f0c1e88549031e 0xf1c152847f1232) (w 0x41411582290b96 0x14042dd80070b3a 0x183430d85ff0c4a 0x5c00685150c5e)) (q (w 0x287c50e81058026 0xefc17542a58c1a 0x25c3114331878a 0x1c22482f70957) (w 0x287c08282a50c0a 0x3400985150c5e 0x13d45084105802e 0x5c00681050b56))) (q (q (w 0x6741ce42a58026 0x1e9411f84e10a66 0x13d40b080c910ea 0x4c00b853d07ce) (w 0x183425281c303f2 0x4142d585150c5e 0xbdc0098017001a 0x5c00685a3054a)) (q (w 0xf1c2ba419d8026 0x148e1df80fa854b 0x15264c480f31231 0x6743128a190bfa) (w 0x4c08285ab0fee 0x5ba2ddc00d002e 0x7f43fe824d008a 0x20e42fe847f1312)))) (q (q (q (w 0x186c0b0896f0942 0x1f3c1db846313c2 0x16ac3fb85bb0b32 0x6743128501020a) (w 0x3428a862f094a 0x41630680170026 0x12820b7c3491045 0x67621f84390342)) (q (w 0xb7a0fec4f106f5 0x23440f45158db2 0x17fe08286608b77 0x9fc140816f0b61) (w 0x5be2ca85ff020a 0x23122ffc53d10f5 0xf84462461187ca 0x14340d2899c8c37))) (q (q (w 0x25ac24784df0a16 0x13041c641a58a72 0x2164027882a8a1b 0x3c0b74661839e) (w 0x1e5c00c87a591d2 0x27043da47d7867a 0xafc11e47f783e2 0x1ff601b8946847b)) (q (w 0x1ba40cc29912ad 0x1a7a192c073064a 0x20644ad41ab8356 0x207e04780d49033) (w 0x208e2ae81d502d5 0x1e427e80470191 0x1fec1cd89bd0592 0x1cbc1df878d1116))))) (q (q (q (q (w 0x13b436a835b0c4a 0x36c019831d0532 0x22dc47947fb8d76 0xf2c1e1800e9073) (w 0x13e415f87ee90f7 0xf141df800e857f 0x239c20947ef8ffa 0x41c39384138dca)) (q (w 0x220614386dd06b6 0x2454073c0e70bd1 0xec446285a6916f 0x60c45b80e70102) (w 0xdd4091815d0302 0xd6c01b84cd09e2 0xea446c841281cf 0x41c20943758dba))) (q (q (w 0x51405544138dba 0x2364190832d059e 0xdd43c685830826 0x220414980e706fe) (w 0xa1c1ad81070c4a 0x1fec44040e7806e 0x28c2f443758d76 0x19cc46b865b0827)) (q (w 0x39c04683751402 0x1fec35d8625006e 0x1e43f940e78c82 0x222c2d387250752) (w 0xcfc0158047028a 0x236416382cd066a 0x239c27c88a70572 0x13c447b43758f02)))) (q (q (q (w 0x220602e85c68b07 0x160c091817b02a1 0x17a245bc1250b4e 0x10d445b87fd0786) (w 0xcfc372888b07fe 0xaa415982b90576 0xd6c44082cd05a2 0x190407383750dba)) (q (w 0x7aa21ac6bb0ff6 0x1bbc08387fd076e 0x13442aa838083d7 0xc8402c819d0b4e) (w 0xae446c82c7059a 0x1bba190c35b09f2 0xc8437287fd8c32 0x1b74083843503d6))) (q (q (w 0x1fec32080e706ea 0x4cc2d340e78d76 0x23542f441eb8e96 0x100434643218d76) (w 0x1d7c0ea828a86eb 0x20c2d34435826a 0x268c0b680510516 0x37a346c6250226)) (q (w 0x1b206fc0790102 0x5ec0c1806f064a 0x1eac08f406d82b2 0x1fa42e3806d02da) (w 0x2c431280d100aa 0xf1c034838280db 0x6e4133854109b6 0xdb413481b70286))))))) (q (q (q (q (q (q (w 0x47c034c4ed02da 0x1be2f486250246 0x37c07483ad01b9 0x1bc0ae81830df2) (w 0x1fa4036808d0bd2 0x11040f4851a80db 0x71c12186e480df 0x62c24186ef119a)) (q (w 0xe34189806f0742 0x1c2c3f9869f0a36 0x17a426184c9038a 0xcc22081e1076e) (w 0x1aa4312801d006e 0x196c05886c9020e 0x39c190806d044e 0xc4c03740378d76))) (q (q (w 0x1c2c049838d0486 0x79c26184c9038e 0x47c34686e503c2 0x89c0c080370246) (w 0x2c4190865b00da 0x39c36481070d52 0x156436a40378d76 0x1a4091406d8c4a)) (q (w 0xbe074802f0306 0x5b408987fd0db9 0x704099820b08ba 0xcc04d81e50b4e) (w 0x1b541e3802f011a 0x196c2f4862500da 0x1d6434f402f820e 0x17a4312802f0302)))) (q (q (q (w 0x1a140f5402f8c82 0x4540b6875d0416 0xbc2788641021e 0xbe35d8625006e) (w 0x9a405181a70f69 0xce35d84f10bd2 0x7fc0e0841303e1 0xcc11f84f1017e)) (q (w 0xbc33980e70d92 0x160a019c1910d76 0x3cc1c7403786be 0x1b606a8069808a) (w 0x24c11582290176 0x1cf43bf8193011e 0x196c0e1870d0402 0x41c35486eb0066))) (q (q (w 0x19cc07386c9017e 0xbe3448641005e 0xe92019c3e11295 0xf0c1bf406f8572) (w 0xb4419e877a81ab 0xdfa06ec29d1026 0x276278835f013a 0x21da06fc5391161)) (q (w 0xacc00740e788ee 0x1fb429740e98f1a 0x60e00480a68303 0x190a0c8c2a90e39) (w 0x196449b880d02d2 0x1ca20b4c3dd0ca6 0x78641d81c588fa 0x189c1ee81690372))))) (q (q (q (q (w 0x7ae0d7812283d3 0x5a60f4853f02d1 0x7a625981ad0945 0x118c121c4451165) (w 0xc8634f826e853b 0x12f2192ca0504d5 0x124c33741e983d2 0x6ca11cc69f0472)) (q (w 0x247a0d5c6c50356 0x76404541b3867e 0xe36149850483b3 0x195a11ec4f90479) (w 0xd1c49b43a188e6 0x104e29d896a875b 0x1aac220c24b0e65 0x193c1a485b4888b))) (q (q (w 0x1506383870288bb 0x1bea18fc323063e 0xaa421845839152 0x16d61a784c50726) (w 0xae420081a1087d 0x127624e84a109f2 0x14a2095c0450255 0x7ac0a7448d891a)) (q (w 0x11741fc41eb82a2 0x195e27a87348943 0x842346c2c112f1 0x1b1627e81d7018a) (w 0x1be602c82b713a9 0xa641af809b0705 0x1bd432d438389da 0xe641ca84f507a2)))) (q (q (q (w 0xd6c46786430576 0x193c42e86aa8df7 0x13e432d824b0e66 0x233c32182bb09ea) (w 0x1c0e37d804706b6 0x233c383c6f50c85 0xd6c38188c507a2 0x196c3a98a148e3b)) (q (w 0x11c38188c50e3a 0x1bee1ad82bb0df6 0x1c0e1f3853d0941 0x141238ec0a112d1) (w 0x193c1f28753878a 0xf941c647598752 0xe363ac837d07c2 0x193a20bc175082d))) (q (q (w 0xf1c2e7438d871a 0xb9a3aec64f0eb3 0x3a414d83b50102 0x164c1cb88c506b6) (w 0xdfc1be84cd099e 0xe341ad85f10eba 0x193a3aec73f071b 0xe361c6875d078a)) (q (w 0x1bee2e786fb0e39 0xed20c1c0110305 0xe3238ec37b1366 0x1a7c134438d8df6) (w 0x1d7628588f48df7 0x229a3a9c3bf0ea5 0x16723bfc29b1402 0x1e3603c8029008e)))))) (q (q (q (q (q (w 0x232a3d5c3630191 0x273a3dac4d1099a 0x1bcc2468509032e 0x142628083d30a0e) (w 0x1fa627d82bd0ab5 0x1d421b2c3650755 0x214427421b8436 0x216277807f0436)) (q (w 0x88c3a88079109d 0x13ec04284eb043e 0x21627781cf0802 0x46c20d81870f45) (w 0x13bc200813902d6 0x226a10dc085002e 0x87e27d821b039e 0x46c20d818703e9))) (q (q (w 0x212c0b5422389de 0x86c21d821f0446 0x100427d8017010a 0x22b41404085839e) (w 0x10ec21c81010276 0x86e042840109f6 0x107c01a87e904fd 0x73c200811b0446)) (q (w 0x17d210fc08509de 0x73c20084fb0276 0x17d634885948757 0x100445680850756) (w 0x1ccc4e389988757 0x18243028a0f0552 0xeac08081050f12 0x1094202821b08fa)))) (q (q (q (w 0x24c210dc1cf09f6 0x1f3413f43ab89de 0x5bc2d44691883e 0x13bc348811d0b53) (w 0x1fa445685f48d23 0x214200821b1436 0x13ec160855a8437 0x3c24884788ab7)) (q (w 0x9fc45f82a30836 0x107a151c4ef0802 0x5ac28782a308be 0x10e45078139043e) (w 0x73c27d843f1346 0x86c2ad808509de 0x21610d82b90802 0x1eb209cc1050c41))) (q (q (w 0x86e277816d0d0a 0x73c3dc86a31091 0x26404f85a8843f 0x117e12c85128547) (w 0x124632580070c99 0x60a184c5ef0611 0xd741c0837b0786 0xefc1e280f88a1f)) (q (w 0x17be19f82d08a27 0x19622fac2170da1 0x5ba351c6510b3e 0x13bc08e81f103a6) (w 0x25fc2f6411d83da 0x1884368c10101fe 0x20f43104751820a 0x1d441284789820a))))) (q (q (q (q (w 0x125415985408ea3 0xd1c1f383f110a6 0x41608286210a72 0x2fc43e84290405) (w 0x188627a8a248a83 0x1d1c29e83e7133d 0x1d1e27e89b104aa 0x65e37981970e51)) (q (w 0x1d2a3d1c8850271 0x8d44b8474b89e2 0x1ee61e289a68f5b 0x18f226ac0a509a9) (w 0xd8430d463d8a16 0xc7e1f6831e86c3 0x17d210dc2530435 0x114c46445f588a2))) (q (q (w 0x1fb617589f48c37 0x53210fc70f043d 0x16c06e41038206 0x5b439d89be81bb) (w 0x1e8c09a89b5049e 0x1de448f8504829b 0x14f449b83ad0372 0x241c4148730875b)) (q (w 0xd9c04680a9019a 0x2a62d480590272 0x1fdc38c84d1087d 0x2ac0d3822f0152) (w 0xaf409b87650ebe 0x16a402c83db108e 0x9a2054c139000e 0x50c05f8203047e)))) (q (q (q (w 0x494098868503da 0x211c0a6880b0272 0x4e4435422f800e 0x1c3c38b87808e1f) (w 0x304423814d1016 0x3060548011000e 0x1bc2387c90d000d 0x52c4dd81310be6)) (q (w 0x1eb439d816b00aa 0x13bc08b899507b6 0x23403c80990e1e 0x1c05481d30182) (w 0xa8c11740a98272 0x16c0a783db0e1e 0x4e40548009022a 0x99c44385a88153))) (q (q (w 0x13ec01c836d00f2 0x2bc311880b026a 0x234423874d084a 0xb2a01cc139019a) (w 0x160419e89dd0f26 0x16c40982910ef6 0x101413b8287003a 0x3441628998803b)) (q (w 0x1cc41a8836f05ea 0x1d4117c0b90183 0xdbc17a801d015a 0x1014046873106a2) (w 0x2a41b3800b0072 0x23e4336400b800e 0x15f200ec45708aa 0x30437b80010626)))))))))) (q (q (q (q (w 0x101401cc0b91332 0xc400381211016 0x741dc837105ea 0x761a8836f0152) (w 0xb9402280f30405 0x249c38a8313008b 0xd4404a8091017e 0x108400387e10892)) (q (w 0x265a00ec0a9003a 0x68c3f482810106 0x10044d1888d026a 0x25c49b40ad8272) (w 0x112c4288005015a 0x68e3de87e10462 0xc4c1d385770af9 0x30437b8001038e))) (q (q (w 0xdbc17a80b91332 0x24dc202835106e2 0x20c4154001800e 0x4d405687e90502) (w 0x4e420089a30ae6 0x2c00e81a30002 0x38a000c0070152 0x20c4cb836d04ca)) (q (w 0x4d448685a90102 0x442380af0ae6 0x68c1b783b70272 0x1c054800b003a) (w 0x4440b6400186a2 0x14423896d086a 0x1c00e800100b6 0x112000c00b0272)))) (q (q (q (w 0x48418980950122 0x18a405f8999124e 0x1c31d892d0062 0xee401c40058002) (w 0x25c398836f05ea 0x101400280850c4e 0x4491863b125e 0x18ac000c00706a2)) (q (w 0x88c0e087b2800b 0xee434180388017 0xd44398836f05ea 0x279c0008097080a) (w 0x1a00ec001000e 0x11e201cc00113ce 0x23404a80910016 0x21cc090841b052a))) (q (q (w 0x191402b84ef022e 0x7400284250802 0x266415482790072 0x400389e50002) (w 0xa1c48440018172 0x70436f873703ea 0x11242778117044e 0x1b9c32a88970aee)) (w 0x1400e80390002 0xc351000e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,131956495540309),(1,32040223829836485148057604),(3,6980034645),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(17,247607957346947703477347958790),(22,13960265861),(23,139649050722388),(24,1491011),(25,1108009218089869462),(27,117111143178387),(32,9408663730893022838934),(41,74357719596934550942761128),(48,67076048461901),(50,7674768869354344947848),(51,127008962683044),(52,391847804814934023),(53,1067447680156934276),(54,2069021201088906559992145677271044),(55,1085494518890553540),(66,127008962437301),(67,1026937277233332422),(68,12818243634),(78,120960574726291),(85,130857387475110),(87,1040456870329131143),(89,4161200147),(93,17614360195764928077450771906454241284),(94,56631157776391),(102,9408852893622244491421),(103,103915929854108),(106,9002997513400737833108),(108,129757741752484),(109,125908511531156),(110,1080989819751178373),(111,9408924972110761820336),(112,2211045120615058287353740191547438),(115,1153054009516753069),(116,981902929958592674),(122,1148550411231920335),(123,56631627399206),(124,119860593524904),(125,125908847075538),(126,968374537145360519),(129,4685796226887568003430141805232260),(130,1148541614467342493),(133,981897982156128310),(134,1315106069726666756),(142,8449455562004655816817),(143,810742502202318980),(144,3911101603527679991828),(145,1026919682631049348),(147,4169432591651031146543),(149,32039153918684608174850087),(150,1324114368627269638),(156,1966243),(158,10940022939),(159,1035923583082487942),(160,1035927981531652230),(166,1040437629077069993),(170,6107603004),(171,1769972931565568044),(175,1031445275242373253),(178,1062975419496824969),(179,134702926586022),(180,69521536531968039496376372),(181,102266259734690),(182,869299743725289634),(183,80273342496881),(185,7181353014),(192,5192928283521803777439309594165392),(193,98966516703367),(198,468430992873758767),(199,69827176046639),(200,896276805966422117),(203,8523595823),(205,77380661380303427321823394),(206,76775866424604137023455430),(210,77077913371531361771659426),(213,9445602261083559796881),(217,1153054011127603376),(222,1153054008711544977),(226,16040058974),(230,441403896880578610),(236,7748474768760792842387),(239,32644834507263269157642261),(240,9445818456956357042270),(244,633902075796053849198806286529),(245,68915892971987167645597828),(246,103366241058964),(251,1107989974220185750),(254,990909030104334517),(258,119860593524843),(259,59380540940324),(261,104465886920854),(265,846776247090651269),(266,9408695262138332397718),(269,8449478085502700003490),(270,1153045214095073425),(271,74357940782199410422628500),(274,1148544913941913775),(278,8412530535465772695652),(279,450407797197275154),(280,9408852893623184072861),(284,5192893615457641849164087845732509),(286,1085494519158989007),(289,508966138433806404),(296,1148524020670759074),(300,1148522920622260386),(301,1031423832416821381),(302,1040440377856041110),(314,8523276341),(318,1080933736537448515),(319,887298196832829572),(320,896305396087570564),(321,950348591616016516),(322,124804368744580),(324,815232903998644316),(325,1040435979809603753),(327,792728653515522181),(328,1459221259950268420),(334,62129320009796),(335,1031444175731146949),(337,1080963426908545158),(338,1013431976244519057),(339,1026937276964839556),(343,1468220762757849094),(344,1148550411231936732),(351,1040455223410835663),(353,1035945575865442438),(363,15053020595190753755202),(365,923326993851793540),(367,1031427681043259561),(368,932334193106534532),(371,986377388634980484),(372,69825297244231),(373,119860593524899),(377,69824827506767),(379,140200685887542),(381,1076480171736342663),(385,46733271162933),(388,584374197137547174708000391333),(389,6778691661),(390,508966138500735047),(395,38387453479846891496267846),(397,9445818439365111021737),(398,125908847091925),(399,1153061706769506511),(400,77378373754329416970027165),(402,633898145016045481903590367394),(408,1013431426489106595),(412,1148550411433287887),(413,117111747141780),(417,8892344059559182409885),(418,8892253978219175354504),(422,9408924968812025708689),(425,50583642480708),(427,69825095983126),(432,1108009218089869447),(434,74357940935342691024519315),(438,9445602261084029599901),(442,1040457421293019302),(446,120960574849172),(449,1031445275242373267),(450,34088551882774),(452,8523143429417253658706),(454,118211795648564),(458,122060220711062),(461,123709488226454),(464,9003096602489420095684),(466,132506252263620),(469,1085493419445756077),(470,42373807886897581446713556541943652404),(473,8117436686676624883860),(490,58337644489923968843964578),(507,8892344075504718577857),(513,15436906723),(515,8892199938872742838407),(516,3726688205987186515988),(521,9408965510005369061569),(523,3984965149812410785837),(526,129757741613220),(529,1153051809688305837),(531,4095650118955552137298),(533,1842018981268070406),(539,1108007568553976006),(542,9408924972109419520162),(544,8523726903),(545,8781690632659889864870),(546,8855473082259449765940),(551,12818833518),(556,572024230469156911),(557,490943490231140372),(558,14027227188),(559,77078097640790622163222690),(563,279807395833728110513388732462),(568,2271899776764091374508365482336317),(572,131957301805228),(573,130307430383788),(576,4169432591651232735311),(577,34156176199688194714189870),(582,110621398517234025747955790),(584,963886880570277940),(589,279808000370424893023302664236),(590,9372026984762030350542),(591,1080995317645164718),(592,1153045214564614196),(593,1144045712428351662),(597,459414996452302901),(602,46734747738163),(618,125908377051269),(622,122060220711091),(639,9445881518899099844731),(641,8855450585157538005104),(642,981897982156111924),(643,69826371084375),(644,2576143350272859834476988276908076),(646,67625804152854),(647,9002997513399798497415),(648,3910984495093021786156),(649,1013431426489106600),(650,74357387384380798763606178),(655,127008761372838),(657,1031448024424554706),(658,262474119405294048980687765580),(661,69826371108911),(665,1153061708313116862),(666,1144045712428294318),(667,508967238012477517),(672,472934591561711671),(674,297247471615131652),(675,8523276326),(676,8523751527),(677,76775645023141753464930473),(678,1153027620096827559),(679,490925348289396781),(680,1823994134176776196),(681,1842008532686258180),(682,1108003719121903763),(683,123159933731020),(684,8892344059559316570269),(685,1040455773166428295),(686,9076667379610442629270),(687,3252517),(688,4686022496006420889647),(690,3252519),(691,1035953270835454006),(692,14352044320389790793794),(693,14499618272979467206722),(694,1783483730447679532),(695,1819512527466643500),(696,1842030525603495980),(697,8523220013705227059332),(698,123709958094993),(700,7932991765037983121540),(701,3219781),(703,3318085),(705,3837386691972967055367),(707,3252551),(708,3318087),(709,8523595835),(710,3252585),(711,1148550409084117154),(712,508963939276062756),(713,134705074331846),(714,92368775725188),(716,1026900988382969956),(718,954843394345042004),(719,62129185767492),(720,2271904730338006202848682145497134),(721,105562915258500),(723,1143994578694602878),(724,131951194325124),(725,963850593599782998),(727,69822218338743175975985174),(728,80274013601924),(730,74357129229002821289697363),(733,117111142457365),(737,1148550411634647238),(740,123157382602773),(747,819735405523927094),(754,8523702359),(757,14610298739071461736514),(759,132504910069896),(761,47832446959624),(762,490926998093725742),(763,1324087980348203017),(765,6308945939),(766,1035908187637710950),(767,631423475597468443238395732137),(768,123155101302916),(769,1085491219550183581),(771,1013422629388877957),(773,7859209291242790887558),(775,66498779337645340180627590),(776,9076811512392852299911),(777,1148538315932745878),(779,67075914219597),(780,62129320009764),(781,33854018585804027250196524),(782,1148550411634647206),(783,508963939275997220),(784,1148541614467752086),(785,459414994439020564),(791,810728206269186100),(798,9445881507354026451127),(804,1085493419378909320),(811,77077913330993465621053602),(815,1153061706366836926),(816,1148524020133961863),(823,9445818464106672685228),(827,1085493419378278533),(834,869298644079460514),(838,1040449725516660871),(840,594280438199043157025853948038),(842,77077323039681759478710324),(843,130857387614374),(844,51682885427219),(846,32989040254996),(847,869298643609600157),(848,1031423831812767891),(849,8855464075058248974388),(851,9445881516151260635312),(853,8855473082259450224692),(859,9445818464106672947404),(866,118209782268051),(872,16174817443),(876,74356059200793093166407842),(880,9445602264933125603473),(884,631422266007399389527205552290),(886,9445881489759759777937),(889,8523595838),(890,8523595831),(891,51682885672982),(892,8449568166842706763911),(893,7121298993149788831901),(894,609136323133165828765366542398),(895,1148541614803255489),(896,9002880402216092672148),(897,9408852905718483157044),(898,130857387319462),(899,819754096751525940),(900,572017629976780822),(901,51682885394454),(902,47832917008437),(904,1148541614467727510),(905,8523579452),(906,47834259308599),(909,117112082702469),(910,340322912878049595222002457726033773895814),(911,77078097884015240020369570),(912,1153054010859307228),(913,1017919075747807286),(914,1108012517094514854),(915,127008023134358),(916,8523726942),(917,69826371108947),(918,968383332164452484),(919,1099002018432434381),(920,47834460618772),(921,8523726910),(922,77078097884006443927306402),(924,126459139850345),(925,869296994543542434),(926,30240126828564),(927,120960574922900),(928,9076622340864584179799),(929,140753663434972),(930,262470492037476332793191841836),(931,5172608728160043321760725234761897),(932,1098981675319402643),(933,117110606307475),(934,1080989266974941236),(935,1085473625552068770),(936,140200686117036),(937,8302030245798761365556),(938,1108012517093875847),(939,117111746961555),(940,1013431426488893492),(941,1071983718196240553),(942,633902378211994207992644591822),(944,116010759012502),(945,46733808074805),(947,69521130771166710578872454),(948,8892402623948336406704),(949,9445818464105330745541),(950,9224371956933029240979),(951,869294245496037512),(952,122060220211335),(953,1085473624411127944),(954,117111746961556),(955,125909249728676),(956,1153061708514320560),(958,9002970490152766570589),(959,8523364153084907806882),(961,127008694296791),(962,9408924972108614082722),(963,4686026999605779816518),(964,15503483006),(965,8523710556),(966,954846144130785364),(967,1153027619290603581),(968,1080989267109191734),(969,109407246131222),(970,1153054011731607725),(971,123709689569415),(972,1148555905367113890),(973,51682885550135),(974,414377898519330836),(975,9445602257236074447005),(976,67076383940677),(977,12953395363),(978,8855419053362740609158),(979,77078245444448234050519202),(980,46732935602212),(981,968389930576437382),(982,9002880402216092803241),(983,59379802611732),(984,486445941139210300),(986,1148552611329007782),(987,382843355278901268),(988,1153045214564884685),(989,46732801359908),(990,98966516178965),(991,9003020020401812176950),(992,69825297104947),(993,549501284328996941),(994,8523726935),(995,3691397158),(996,30240126844950),(997,1013431426018943123),(998,1031448573777313925),(999,67077793423452),(1000,382851049779789829),(1001,1108007568553975958),(1002,67077793030189),(1003,1080987620258488526),(1004,126459139391593),(1005,1153054011731583152),(1006,1148550411231551657),(1007,77380660763244850986926135),(1008,1080962874132307989),(1009,9408708777335999340706),(1010,120960574529669),(1011,572024230469492830),(1012,127008761110663),(1013,745559),(1014,8302016736099391078512),(1015,1013427027972497541),(1016,1108009218089869510),(1017,1022438075987951764),(1018,118210789040275),(1020,9408965501208202059959),(1023,132506520756388),(1024,1035947774888738918),(1025,633893310382804293647429370012),(1026,572019281996062758),(1027,314470321470415540720478142508),(1028,17614360195764928077432756408097587204),(1030,8523538487),(1031,631422266228760317861628756125),(1032,127004733988935),(1034,140752589594829),(1035,1153045214363574429),(1036,8449568151446926557316),(1037,75566055071188231870718099),(1038,12818833502),(1039,252559717245803276298761584644),(1040,9445863504498644148399),(1041,74356059173766546995822742),(1042,1040435979809603759),(1043,1098981675319574661),(1045,1148524020133937318),(1046,103366240837765),(1047,8523538494),(1048,9445881489759290073250),(1049,8523538517),(1050,124807187701924),(1051,968374535534575763),(1052,74357461319984127709347991),(1053,1153054011731746992),(1055,1013430327111630998),(1056,1148541614467629206),(1057,1013428127954018461),(1058,9445881518350417797303),(1059,131956832239721),(1061,1108016912255041711),(1062,127007552766087),(1066,141304358510704),(1067,1085498366040055973),(1068,1148524020133961878),(1069,135805055565988),(1070,132506252263560),(1071,1085494518889906311),(1072,114362363740231),(1073,1153045214430683343),(1074,62129655554115),(1075,262474421489161483201370275844),(1076,1153054009718079599),(1077,9408852893623049855138),(1078,9408924972111030050985),(1079,1747442840008957956),(1080,68916889132202542184505492),(1081,1040457421158785193),(1082,4161200178),(1084,633898146307475206246034358448),(1085,995412629462950021),(1087,122060220588179),(1089,140202162667727),(1091,96768366002309),(1092,119860593524928),(1093,1144034165945630846),(1095,4501446957881608413234),(1096,32039965719555534293139522),(1097,4686022496006420889679),(1098,73752740119739232385466516),(1100,69826572492860),(1102,2150158270771006118243477641134124),(1103,6174507067),(1104,5192905994554511962466671706652840),(1105,127008492937426),(1106,77077913330981370322133154),(1107,127008023158934),(1109,132506654990502),(1110,125909249466501),(1111,11953976598556760907780),(1112,9445881516150924902576),(1113,486445941273698372),(1114,8523702366),(1116,130857387729111),(1117,468430992873545735),(1118,1085476375001964680),(1119,108312969494662),(1120,968378385771700374),(1121,9076766473643772338238),(1122,1108007568553951367),(1123,8523265057398552051848),(1126,1085494518957400239),(1127,118211594346631),(1128,959381083598143624),(1129,9408879909722651959458),(1130,959372835784401053),(1132,127008492937429),(1133,127008023117960),(1134,990909029970133125),(1135,76775866424604137023193254),(1138,869294244891959444),(1140,1080983771162443888),(1141,8523538514),(1142,118211795656837),(1143,114362967720069),(1144,113812742217864),(1145,74357461319984127709347974),(1146,633902378359595187678180262094),(1149,936857587298787463),(1150,1013428127551381666),(1151,8523395679379461947524),(1152,68916594074382001775902852),(1153,116011228913830),(1154,13959225353),(1157,98531513050719486512644174),(1158,131956697432169),(1159,140202431144134),(1160,815248300919816325),(1161,1108018014988288207),(1163,140752589668559),(1164,69826572509278),(1165,1035950524204638342),(1167,9445818459157528420528),(1168,123709689569413),(1169,131956697530473),(1170,1071983720276615337),(1171,51682885673015),(1172,1035953270701236276),(1173,126459139350633),(1175,131956831748201),(1177,1108003720128938134),(1179,1080990366486569012),(1180,74357424264358147099312296),(1181,9408920465212465315952),(1182,743153319124181084),(1183,9445818460257039810735),(1184,1153054011731607661),(1185,1035925232349929606),(1186,1153054011597529264),(1188,508966138433806372),(1189,1108007568822427798),(1190,140753663434974),(1191,5839020087),(1192,125908847075476),(1193,5704802357),(1194,1153061708514468055),(1195,8449559153044570308740),(1196,1098999269653364869),(1197,125908377288852),(1198,549493036112338997),(1199,1098999269652856979),(1200,132506252247176),(1201,1031448574247477381),(1202,32989308690452),(1203,140203236540623),(1205,9445881521099398504670),(1206,1040432130579267720),(1207,123709823836367),(1209,5839020054),(1210,9445881514501254799550),(1211,135802303979653),(1213,1031424932129874068),(1214,132505044287624),(1215,1085473624411127972),(1216,138003609215111),(1217,139650796011693),(1218,14966317111),(1219,123709957972125),(1220,69826572509246),(1221,69826572509239),(1222,46732801130504),(1223,125908376780947),(1224,92919873962117),(1225,77380661420846272550281435),(1226,1031430430090764457),(1227,1040435979809603750),(1228,47834460635158),(1229,1076486769141743812),(1232,88859885128367218314625030),(1233,1040457421293019305),(1234,810733704968315012),(1236,65894242622850078675615876),(1237,6308946005),(1238,50581092057133),(1239,1040457422433869993),(1240,9076667379610442653865),(1242,1040435979809628329),(1243,468429893160902701),(1245,869295345141883030),(1246,1108009217821393103),(1249,1004372544080191591),(1252,9408924975959790854352),(1253,7248502869),(1254,135802303979684),(1256,17046528094),(1257,8523710524),(1259,17614360195764928077464284904494039061),(1260,1080956829100482672),(1261,7248535643),(1263,126459139588201),(1264,7248240693),(1265,2150158270771006118243477641109550),(1266,131956831944809),(1267,131956697727081),(1268,13960249479),(1269,132505782591621),(1270,6752080350259759079511),(1271,9408852905718818807991),(1272,1040491),(1273,140752589611215),(1275,1108010317802823878),(1276,69822679662614),(1277,69822679785494),(1278,1148541614467727558),(1279,1148544913740849359),(1280,7932987261437885997188),(1281,117660629925973),(1283,42540285934636425535326247629790445730),(1284,6494033129601170997381),(1285,9445602264932655841437),(1286,73751596254952032952402068),(1289,15503482966),(1291,7858979563675088027685),(1293,15369674915),(1296,1153061707440644304),(1297,67626206666772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac081808d03e5 0x21cc20088ad0002 0xa1c39884ef022e 0xf642b5400590e6) (w 0x761f181a48017 0xe606f81430c39 0x11632d84ab0ce5 0x15e04b8405045d)) (q (w 0x249c03083d30015 0xc432a86430a02 0x71c10085d68017 0x2c02b8075016a) (w 0x49409b8135008a 0x1014252844d0b36 0xe408c8005084a 0x15e0038001068e))) (q (q (w 0x1e742f583d90711 0x2c04b87a90cda 0xa2a03ac3510062 0x2e44cc408382da) (w 0x1d4054c9a30552 0x1294226858d0b36 0x2b62128007080a 0x1a240b581d50105)) (q (w 0x15c0568045119a 0x3fc08381130072 0x10042128001068e 0x25fc3444039800a) (w 0x42a02bc86d026a 0x7415483d10f36 0x1142e181a512ce 0x1004212878900ae)))) (q (q (q (w 0x401c87ff000a 0x14fc0dc879e803b 0x4c4080865d0ba2 0x2c04b86230002) (w 0x11342cd8005003a 0x1c2028001094a 0x9c1484039884a 0x1d4280873100c2)) (q (w 0x163400580970072 0x1294226859b0af6 0x109400384050002 0x16054801d000a) (w 0x2e23983090ffd 0x149200ec2950741 0x1161ee803993a2 0x14040308521084a))) (q (q (w 0x142202bc35105e6 0xb540aa89cb02f2 0x12941a882f300ae 0xd4a02bc4250002) (w 0xee40aa89cb08e2 0x170a03ac35105a6 0x6400a800f0502 0x259c32040a99116)) (q (w 0x1420080010152 0x14a056c0570f12 0x14e25b843b0332 0xf24029848f0bd1) (w 0x7426684ef0016 0xd1c056829508e6 0x15c00284010002 0x17a424789c8803b))))) (q (q (q (q (w 0xa54239800b0792 0x21427d89130152 0x10040008347003a 0x2e02b8789000a) (w 0x7629c850b1325 0x4029c53f0d11 0x2c00e86408153 0x16000800500ae)) (q (w 0xf041fb83d1124d 0x1a242f48001068e 0x10aa005c8330ce6 0x1a0416b8121055a) (w 0x12d4100401d8d06 0x1c3408429003a 0x2fc4cc831306a2 0xf041fb401d924e))) (q (q (w 0x8fc37487bc80af 0x172c2a081210b9a 0x7402b85e30bc2 0x140008347000e) (w 0x2c1f18031073e 0xf041a685b6815b 0x2c1f180010ba2 0x6c4315400b815a)) (q (w 0x2b612c8475128a 0x140403082f30089 0x141a886e5008b 0x109c39440b5873e) (w 0xd4400383dd0183 0xfdc34440b5816a 0xf0405c86f707a2 0x2d400083470bd2)))) (q (q (q (w 0x14c42fc80ac816b 0x13dc31e850b07c6 0x400580b50a72 0x429c80a88017) (w 0x1a241a1865a815b 0x1bac2f48121012e 0x2d600080310ce6 0x168c4ca80970759)) (q (w 0x3c00a816b0242 0xbac0858019040a 0x1405a87dd0ef2 0x11d40d980310016) (w 0x41a38007097a 0x7432e40ad815a 0x1d4002801d8062 0x6e400084a5080a))) (q (q (w 0x219a056c001015a 0x2540488201096a 0x1d44cc81210852 0x18ec05f8351000e) (w 0x2b4048c6290c72 0x142028001094a 0xc404840ad8062 0x6e41ee81e08123)) (q (w 0x14048801d0a7e 0x4252840500ea 0xf444d54005815a 0x5ec3ff80f8803b) (w 0x1e544a284950362 0x17e2048c34708ea 0x7e4048819b05ee 0x1a241b685e88123)))))) (q (q (q (q (q (w 0x6c44a240ad8c4a 0x2b432040b588ea 0x7404840ad800a 0x140058001015a) (w 0x1429c8052800b 0x30401c40058002 0x1d403082f307ba 0x1c00285210a02)) (q (w 0x101400084a506a2 0xce43e286e4800b 0x1f640dc883b08fa 0x429f8005000e) (w 0xf4449385668017 0xd1c2f083f706da 0x1f64000853f1256 0x12f41828005000e))) (q (q (w 0x14fc00287d90372 0xe60008347000e 0x128c1f180570bc1 0xe4400847b02b2) (w 0x20ec1a384bd0016 0x1400387d90372 0x7fa005c0010a7e 0x2fc0e183030f1e)) (q (w 0xdb41a185670ca2 0x6e400584470bbe 0x1f6449580010a7e 0x144ef8005000e) (w 0x102c1a9400b800e 0x1c1dc89cb00ea 0x42528351008a 0xe6290800b084a)))) (q (q (q (w 0x37a022c76b0d6d 0x98421140538f0a 0x11ec2f4815d06da 0x124c0dc84bd01be) (w 0x394110826e80af 0xc140b585e90472 0x124c02b8477060e 0x6e406f84bd1076)) (q (w 0x1e240028001068e 0x11f43e240058016 0x1e640cc843a80af 0x25aa030c4f309be) (w 0x14e406f8061003a 0x1e240008347091e 0x1a2200ec00b0072 0x2a401c8641000a))) (q (q (w 0x7601c801d00c3 0x1e5201cc03900c1 0x7401c848f0a72 0x600083470016) (w 0x1e2a005c17113a5 0x15a42cb8483077a 0x1e0c14a87ec803b 0xe6252806f047a)) (q (w 0x1e9a030c4630829 0x1d60ae8163093e 0x19ea048c16d0419 0x1f3a054c6790002) (w 0x85c0ff40ad8a02 0x100439240c18432 0xf9c46240df89f2 0x26c4af40e589ea))))) (q (q (q (q (w 0x40e18982e88203 0x42e188830f0e51 0x3040bc84691139 0x21a090c51d0a32) (w 0x1f92098c2c705fe 0x261c0744143878e 0x5761ae852282ab 0x45c4ca873b0295)) (q (w 0x5c602d828e82c7 0x15320bdc11902a5 0x20840df4199819e 0x9c4136817d0302) (w 0x14ec458418184aa 0x6ce15b82ce8347 0x21d20dfc4471165 0x4d446341c78496))) (q (q (w 0x5b439d8a0883c3 0x26dc4e94205849e 0x15a4437421988de 0x1d142bf88ae8443) (w 0x1412111c2ef0ade 0xf9c1f484910e5e 0x2114297853309c2 0x95427b853d0c7a)) (q (w 0x8e6150837c845f 0x23ba11ec84b1271 0xac3bb425980b6 0x2642130c4e512ae) (w 0x17d428e42658222 0x1c12133c5010f16 0x4d43a0813500ae 0x15e32d862709f6)))) (q (q (q (w 0x129c12682450445 0x224c14682190a4e 0x140423e84630d46 0x1d6c328874d07fa) (w 0x195415c89af0a3e 0x19341c6864b0c8e 0x196c02b8659026a 0x31c160825c8447)) (q (w 0x6e436288870c5e 0x19341118645026a 0x59202bc62700ae 0x44c0a5896d02fe) (w 0x59609a89a311a6 0x18bc0eb882b0c89 0x59405788d304ca 0x189c09a80570be2))) (q (q (w 0x2be05c838e80af 0x196a0b2c05b02f5 0xdb42e7416982d2 0x193c29f85f10c4e) (w 0x6ac0c0417b8c8a 0x1bfa066c53d019a 0xfa42828753067a 0x12a20c0c53d0942)) (q (w 0x93424187450016 0x1f0c1eb83df048a 0x195428086ab1312 0x24dc32c86530c8e) (w 0x196a005c05702f6 0x124400581ab8e06 0x15c0bd893706ce 0x6aa005c6450c9e))))))) (q (q (q (q (q (q (w 0x1914329800b1232 0x24dc1b384910cb2 0x2e327805702f6 0x27bc27182b30e8d) (w 0xe3432541ab8ff2 0x1f0c11042238016 0x196c28086ab0a0e 0x252424085ff004e)) (q (w 0x19542cf828706f6 0x88c32689370c8e 0x118c02b865307fe 0x3ec32886270c8a) (w 0x1964327800b0c96 0x27b432d422182f6 0x194c4d8849f045e 0x5ec49b86590c8a))) (q (q (w 0x13a4111864d00ae 0x192c32787530442 0x88431384db0016 0x2c325864f0ea6) (w 0x193c0c0816882f7 0x2c32580570c8a 0x5ec17182230c9a 0x15e0c4806a8017)) (q (w 0x502035c1b90345 0x1c7c25d40498092 0x17c422e8753092a 0x5a632786450a7e) (w 0x1d0a0bdc53f0e41 0x19140b4864f0a7e 0x3d434a41698cb6 0x3d632782b10e5e)))) (q (q (q (w 0x14cc12881b51075 0x3d43a9849507d2 0x17c40b484cd09b6 0x196c32786450a7e) (w 0x19440c8813081eb 0x14fc41d80b508fa 0x117432281b90c9e 0x17c432b81a50ca6)) (q (w 0x196c000864d07ce 0x193c322864b0c4e 0x2d4494413181ea 0x69432286570a7e) (w 0x192c000864d07ce 0x1c820b4c64f0be2 0x189c1f381690262 0x3d432580010c9a))) (q (q (w 0x193c322853f0cb6 0x3d4005870681eb 0x191429f872107a2 0x25043c541318c9e) (w 0x14fc125873308fa 0x2c321864f0c8a 0x4c422e83b701ea 0x4c623e844e81eb)) (q (w 0x193c322845d0dfd 0x1934000864b0eb2 0x1d720b4c65b0c9e 0x28840b4418185c6) (w 0x5a622e864f0cb6 0x196c0b4853d0c89 0x2c44fc41698c9e 0x190c2218395024a))))) (q (q (q (q (w 0x261423e81690016 0x6260b4800b0c86 0x5a4005880d0c85 0x5a20c4c1890c9a) (w 0x2c32181890882 0x3d40058643088a 0x20bc326418982d2 0x92c0c482b902d2)) (q (w 0x6460b4800b0c86 0x10c425f824b0a4d 0x624154800b0c86 0x24dc0b486ab0ca6) (w 0x3a2005c0f50322 0x163c00540f585d6 0x626342800a82d3 0x1e82029c34700a5))) (q (q (w 0x1a7c2ed419185ea 0x184400a41a58c12 0x142c298422186c2 0x1dfc166422389e6) (w 0x1a342d4422f8572 0x9763c387e684a3 0x23a211cc3c50471 0xf04132c93b122e)) (q (w 0xf8428142778792 0x9e64f983f507f6 0x1bba145c3eb0301 0x11f4337428f901a) (w 0xb0613a86ee8543 0x142c1f5876d0e59 0x179c13b8278858b 0x24ea13bc6d310aa)))) (q (q (q (w 0xf1c1fd83f5067a 0x215400286b90bce 0x9dc36385210da6 0xfd2002c63f0582) (w 0x9e62f38277878e 0x24ec19e83c50dfd 0x64c404427984f2 0xb060e183850402)) (q (w 0x1b4c42a881504c9 0xb2e1e2873e84cb 0x7d438a802b10c1 0x1bbc280851d044e) (w 0x23a413283b70666 0x13a41a7835d06fa 0x29438d829b0472 0x8e600086b909e2))) (q (q (w 0x140428e82270e95 0xedc1df82650dde 0x1ae411c85a9013a 0x8e6002800b0002) (w 0x179a132c8430bcd 0x1c041e742d38782 0xb4c47489bd099a 0x996132836303a6)) (q (w 0xf841f983490b89 0x996132896f11d2 0x14a41e889870bcd 0x14f4377824b0a02) (w 0xfec1e485e685a7 0x179a169c33d05a6 0x99616982650546 0xb5640b89f311d1)))))) (q (q (q (q (q (w 0xcc2f3823712ed 0x324169839b001e 0x8e436382650b52 0x8e6002800b03f2) (w 0xb5c21587d10aa5 0x13241ef83d70c2e 0x140405981ff0dea 0xb5429e86ef0496)) (q (w 0x1b9c42186b905a6 0x2c2f380b70d4a 0x215413c42658076 0x1b1c00086b9051e) (w 0x16002823904ca 0x1b4a11cc2b7058d 0xf540b14005800a 0x75c2d4426585be))) (q (q (w 0x31c06285a884f3 0x83c1e8881c851f 0xaec2d481d710fe 0x13f414786ef0af2) (w 0x20bc37741ab8356 0x179a15bc23f04aa 0x22e1af808b0136 0x1ec1bf83c70bcd)) (q (w 0xd7c10784cd0116 0x82c09985a903ae 0x1b1c15b80010d72 0x4bc0b3408b8356) (w 0xf1c07181010d3e 0x4e403c80810bce 0x1b1c15b80010d72 0x22e31f808b0356)))) (q (q (q (w 0x23541e380fb03d5 0x4cc48180010d72 0x179c0d586c7056e 0x18fc04585a913b2) (w 0x1fbc3dd86b88117 0x2c39d8149020e 0x8340e081cf03aa 0xacc07b8125040a)) (q (w 0x13f402d81390552 0x28343f0837081c7 0xa1c01a89b10d72 0x137421b8593069e) (w 0xccc1f289bd0592 0x4e43f8860711d2 0x1b8c07184fd00b6 0x179a01ac0dd0db6))) (q (q (w 0x1b1c00086b90286 0x22c02d81e1006a 0x1436986710c7e 0x9640b8847a800b) (w 0x14fc0dc894502ca 0xf9c0cd4035868e 0x82c0cc88228117 0x3760b684fd1182)) (q (w 0xb2071c3251141 0x128c25d41998572 0xf3a0cdc34711fa 0x6ae1f28863086e) (w 0x128c29a82d905c6 0xacc1f2832e83d7 0x61c0f584b8840b 0x14fc0b6825304c6))))) (q (q (q (q (w 0x281a0c3c4fd068e 0x14fc13841eb835a 0x13f429f818703d6 0x138c11e41878ab2) (w 0x9541f387f90a66 0x61c07141eb89fa 0x6640f5800d09fa 0x38e29f8035068e)) (q (w 0x93c129874f0335 0x3429f81eb01c6 0xd61a38199006a 0xb6417182b30355) (w 0x61e0da80e681c7 0x18cc0ccc0010c61 0x16c0f087668337 0x66c14b82d90012))) (q (q (w 0xb0a0d5c035068e 0xf1446e83ef087a 0xb6416e81ab0f72 0x2400683470a7e) (w 0xa44b041ab806a 0xa6c00783bf06fa 0x8f615a83a483d7 0xd1c29f891b07f1)) (q (w 0x7ac11e8009049f 0x20b400541eb8536 0xd1c0f5802c847b 0xfe41d483fa83d7) (w 0x98e04b879c84b3 0xa5e36480010d75 0x25140b8816508f5 0x7ac0cd853f0372)))) (q (q (q (w 0xd600280350356 0x59630280010c11 0x6ae2ed80010bb1 0x14fc0d5836d0c65) (w 0x6ac1b6819902ca 0xad60b281eb8a7e 0x9fc15bc281058d 0xbac00a801905a7)) (q (w 0xa6402242d5868e 0xfe41968327074a 0xad416a83470a7e 0x128c09a897e808b) (w 0x251423d8159030a 0x56629f81b91076 0x11429f834704b1 0x128a022c035000a))) (q (q (w 0x5b4045826b019e 0x22e28a89af016a 0x21c0ac863d01d1 0x1e8c47e83470a7e) (w 0xdb441d88fd0116 0x13f429f81b90f46 0x31450082b6810f 0x9fc163408b818e)) (q (w 0xcc07480150032 0x22e27e88fd0116 0x21e1a380870bda 0x3143fa803301d1) (w 0xe6c00a40b589fa 0x33e27e80c706c2 0x1c820acc3470115 0x26f4175833107c2)))))))) (q (q (q (q (q (q (q (w 0x13f40ac808706b6 0xd4002853f008a 0x15640c380dc808b 0xb6a043c6d10a7e) (w 0x1b4404380c7018a 0x1b0400086b2810f 0x61c041819a818f 0x75c03c82cb018e)) (q (w 0x234406340838a7e 0xb6c028804710be 0x32a028c3470106 0x1e44d283ef0cc2) (w 0x14fc30187b90596 0x2a041c2dd05b2 0x1dcc0cd40dd914a 0x21e20acc04f008e))) (q (q (w 0xb0c0cd81b9123e 0x14fc028842502b2 0x59404182d9068e 0x10425140518106) (w 0x15cc4dd883b030e 0x10616c853f0372 0x20e02881650336 0x1cbc09f81a11089)) (q (w 0xd7c020843d042a 0x29c0c1801703ae 0xb2c1f7825510b2 0x14404186030f72) (w 0x11416c82dd010e 0xd6002853f006a 0x2a020c9e10e89 0x5dc0f3404591aa)))) (q (q (q (w 0x914126874480a3 0x21e02c84068107 0x183409fc6d90c69 0x18d40a6873882b3) (w 0x13bc27886af000e 0x73c0ac882682cb 0x1e43df417782ca 0x5940fc81770c02)) (q (w 0x73c3068091009e 0x18d40dc891082ef 0x3143008159105a 0x24402781770d7a) (w 0x1802048c60d039e 0x5c402c81ed00f2 0x8d40da876f021e 0x1af40b281f082b3))) (q (q (w 0x5c60e780c500f2 0x24604881590c69 0x180402387730c69 0x566104897702e2) (w 0x2440ac82370bb9 0x26ec31a40918016 0x18d20acc60d0d0a 0x21e3a58601010e)) (q (w 0x1c31a82650e71 0x13ec35e80870d5e 0x1af2043c60d09fa 0x1eb426981651186) (w 0x7dc11f81cf0aba 0x56404381658c6a 0x21c4bb8164810f 0xd4002809102b2))))) (q (q (q (q (w 0x1e144a140878016 0x20ac09f826b0636 0x13dc12a88550cc2 0xd40e7860d0daa) (w 0x21e0058087000a 0xb82048c0e90739 0x1cac1b7413f8052 0x78c047802282b3)) (q (w 0x5961f182228047 0x5c63f2810102dd 0x9420bbc2870ef9 0x4ec3b041b5851e) (w 0x186a09dc1b502de 0x28c47241b5862a 0xbec16741e78016 0x1020fbc2cd0156))) (q (q (w 0x12644ba40418faa 0x1bb43f186e08413 0x3561ae80d4842b 0x118c3d88a170c3d) (w 0x9463aa884c8447 0x26a2132c9210059 0x13c0fb42b5801e 0x543d2404f808e)) (q (w 0xf243e583c103ef 0x7de00c81f6856f 0xb364fb88390729 0x7da15ac0150569) (w 0x18436342d5921e 0x1ec13f40618d7e 0x1ee1bd8959076a 0x146a16bc0b701a1)))) (q (q (q (w 0x200a16ec22b0a9e 0x23d429682d90646 0xbc424d42e58302 0x402174c4a9095a) (w 0x77444742ef878e 0x7dc3cb81b283bb 0x19a43c882428367 0x602121c6710cd6)) (q (w 0x8dc005418189ea 0x85610a800a85e3 0xa7e289829f06f5 0x2a179c31f056d) (w 0x8de11382370606 0x33217ac8270015 0x14f41fc42f789ee 0x1bfa17dc6350c82))) (q (q (w 0x190417d83e9056e 0x3e215bc635094a 0x19041f183e9067a 0x14f413b42fb8c6a) (w 0xadc17d86350c82 0x18cc17983f484ef 0xbec13b86310002 0x1294320853d056e)) (q (w 0xfa428942778c6a 0x173215bc3f907f6 0x2554319427784ee 0xd1c15b86310002) (w 0x18d429e82770c7e 0x203431942778c82 0x129401a862904ee 0xbfc03781e8856f)))))) (q (q (q (q (q (w 0x9641fd80f9060a 0xadc29f83470a42 0x1dc402f41e984ee 0xf94159802d059e) (w 0xd1c15b81e9043a 0x18da0f4c6350a7e 0x6441db859f01f6 0x741a784c50f16)) (q (w 0x12142c5838b0906 0xf7405c87eb090e 0x18fc31d862d0f8a 0x9dc280836703d2) (w 0x16543ab80b481f7 0xd6c46785cd0286 0x18d42f680fb0c66 0x27413a800a843b))) (q (q (w 0x18dc231878b076e 0xe6a15bc2770c7e 0xa7c1778037134a 0x574276829901b6) (w 0x18d40f48595056e 0x36e1ad821d0c52 0x18d406d81430b99 0x9dc4c4863881b7)) (q (w 0x11c468429f8c7e 0xafc453879701f2 0xaec125829f0f06 0x18a431a81e904ee) (w 0x36e06d835b043a 0x36e06d80fb0c65 0xcb427c82b90599 0x248c49788b9093a)))) (q (q (q (w 0x3e613b852103d2 0xa3c04883630b29 0x3e42ad802d0bda 0xcb419182d905c6) (w 0x13e445c8401093a 0x1484491892f0572 0x992048c27703d2 0x10243dd40f98f06)) (q (w 0x3ee04b84c7098a 0x2a10ec8430015 0x74c00540a38146 0xade13b862a83a7) (w 0x1e438842cd8a42 0x8ec005407f80fe 0x43e087800a8477 0x2a0f7c1ef0015))) (q (q (w 0x7c400541f383e6 0x8d611a800a83e3 0x2a0fac1f50015 0x84c00541ed83da) (w 0x29e0ed80a68427 0x2a04fc09f0015 0x29400540998132 0xb66278800a814b)) (q (w 0x2a171c4ef0015 0x73c0054115822a 0x7460e8800a839f 0x2a119c2330015) (w 0x46c0054117822e 0x47e0ed811e8237 0x2a091c1db0245 0x1a8400542f3906a))))) (q (q (q (q (w 0xbfe460800a85f7 0x2a183c8710015 0x96c00543098766 0xc3e0ed895684b7) (w 0x2a188c8ed0015 0x183c005431392f6 0xc6e305800a862b 0x2a18fc9cd0015)) (q (w 0xa24005422d845a 0xc960ed85c88513 0x2a193c6d90015 0x21ac00542df85be) (w 0xcbe418800a865b 0x2a1a1c3430015 0x1d24005434d8f7e 0xd4e456800a86a3))) (q (q (w 0x2a1b6c9b50015 0x76c4d2436f89aa 0x27604e800a86e3 0x2a0fec1fd0015) (w 0x1d2c0054037806e 0x86e10d800a8713 0x2a10fc21f0015 0x534005438b8d22)) (q (w 0xe360ed850e829b 0x60a151c2a30015 0x474005418383b6 0x216042800a823b) (w 0x982005c1630015 0x76c40c416383b6 0x8400f87b683b7 0xffc23f890a8043)))) (q (q (q (w 0x272c2b0804084c3 0x10628084631126 0x1040f5c1eb0d8d 0x1a3c30486c30616) (w 0xd21d0c2970d5a 0x20a1d0c3a10896 0x102041c3df07ae 0x19921d2c44b0616)) (q (w 0x6dc2de43a784ea 0xa5c29e808904de 0x70c1818227074e 0x182044c6ad0cca) (w 0xa8c06882fb06d6 0x4b401d803d0b56 0x1d142b1851b02ea 0xf5c2b584830242))) (q (q (w 0xd0c10986c71312 0x72430b81ab046e 0x65418c84c70992 0x149c37981ff0406) (w 0x1ab4332868f0d86 0x22419682970a02 0xa5c332824b0c12 0x2dc3048089065a)) (q (w 0x1bca030c6330cca 0x2632044c0ef01e2 0x4bc058815100aa 0x1ab403081a71376) (w 0x152c2a486c081df 0x3bc14b83a10d7e 0x129403086330462 0xb7c31940ef8356))))))) (q (q (q (q (q (q (w 0x1b040a6819a81e3 0x224c2f5858704c2 0x1a3c3618501015a 0x18407784630896) (w 0xbdc14b41218d5a 0x129430481ab0242 0xbc4078412180c2 0x3bc09086bf0356)) (q (w 0x182403081eb00c2 0xbe407086be80c3 0x2c1ef83d70392 0x274c37a88750a3a) (w 0x67c364850104ea 0x89c0d2818b04ae 0x1b0c1388273047e 0x199429f868f0c12))) (q (q (w 0x18cc36381b9006a 0xf0c1e581f68017 0x85c0c789e281c3 0x274c44984a913b6) (w 0x14043e187290e66 0x3c619987d681df 0xc1c0f683b71279 0x4b6425849e8243)) (q (w 0x253407887830301 0x256a0a6c3e707f2 0x12c18d838b09ca 0x12e01b82c705a2) (w 0x220a0bac1090c31 0xf9c158418b86b6 0x1f9404d82da831f 0x233c2fc85d30337)))) (q (q (q (w 0x3ba0cfc35b0596 0xd4223847f08c6 0x17542ef85e10bd2 0xc743ab85550572) (w 0xe1c0fc817309fa 0x1cbc26787f90596 0x11fc2f041a586b6 0xa42e680ef03c2)) (q (w 0x177c486837d08c6 0x5bc0a1829b0baa 0x17a20f0c035094a 0x256426781e10ff2) (w 0xc7401a816f0286 0x7e40b9835b119e 0x1fc4078416f870e 0x69405a41e191ba))) (q (q (w 0x2d20b7c16f002e 0x6960b78017033e 0xfd20cfc16f033d 0xd1c03a81eb8a86) (w 0xed401480d705a2 0x3c267837d07c2 0x340a189590536 0x5bc1ad84fd137a)) (q (w 0x233c2d1819f034a 0x1d60d2816f06b6 0x35e3f684a503ed 0x26f40cf80750f06) (w 0xfca03ac35b09fa 0x5be1f08143868e 0x92c372853d0301 0x2c40b783850d02))))) (q (q (q (q (w 0x8843f8894b062a 0x19ac1f0861506b6 0x119a0b7c0750f06 0x1f0422c840f07be) (w 0x7fc26184c70392 0x92c36b88470dc6 0xaec1ca80b110ba 0x1b94143807b0ee2)) (q (w 0x135c27a837b06fe 0x19ac30a816f099a 0xd6c1cf878307c2 0x1ee03a8031063a) (w 0x1e42fe8771059d 0xacc46e84cd06fe 0xccc1f282bf137a 0x1f4a0b7c35b0736))) (q (q (w 0x19ac4fd80b1130a 0x133414981fd00ea 0x17820c0c35b0e5e 0x60437280e50336) (w 0x60630a835b0596 0x1ee0b7807b01ad 0x11c2d440d78302 0xae40f080790592)) (q (w 0x133406b806f114e 0xcf414982cb0e5e 0x24ca037c35b00f6 0x32203dc2bb11f6) (w 0xb2c03a80d780f2 0xd6c39784cd00f6 0x17a20b7c33d0526 0x606212884704ba)))) (q (q (q (w 0x60437786f50ce1 0x1f4c1cc83d10552 0x4e40cd816f0c42 0xb2c0378075063a) (w 0xd6c39784cd00f6 0x17a20b7c33d0526 0x169a0c0c5d10dea 0x1f9404d85d7130a)) (q (w 0x133403d82cb00ea 0xcf4149835b0e5e 0x6020cdc16f031e 0x5be0b7818f00ea) (w 0x26c0cd80c90fa5 0x133403d807502de 0xcf4149835b0e5e 0x35c3e9416f8596))) (q (q (w 0x1ec0b783d101af 0xa4c165872f099a 0x1ee03a835b067a 0xe5400b871d0031) (w 0x25641b880a70736 0x1ec1ad84cd09ae 0x6061e8814282df 0x11942b5858504c1)) (q (w 0xf5c0c7c1bf08a2 0x262c36e419b87be 0x1a1a0cfc005053a 0x63e1ef83d7031e) (w 0x63c0d2c29d0ddd 0xc41c3819f0cfe 0x19c20c7c425108e 0x63c33986690336)))))) (q (q (q (q (q (w 0x6042d480e5108e 0xc440fe809d050e 0xc418e835b070e 0x396037842500ea) (w 0x3940c1816f01ad 0xe6206bc07507a2 0x884064803301ea 0xf841da4033937a)) (q (w 0x9fc1cd813d05d6 0x39601984d70192 0xaec1cd883f0029 0xa7437a86dc81eb) (w 0xa1c00284250486 0x3d41c8814303d6 0x13d44ac837b01ca 0xc741ad8033099a))) (q (q (w 0x35c03d806f00ea 0xf840b7894a81af 0x27403c839b0032 0x27606b807b0022) (w 0x35e334829d0ce1 0x9d4072c1a50db9 0x13341bd828701ae 0x27410e84f506b6)) (q (w 0x217418e807500de 0x1ec15d80f5008e 0x16a430185a280df 0x27404d87e500de) (w 0xd6c04e809b0066 0x62037c07b00ea 0xca04ec81b07c2 0x133c4de809d00ea)))) (q (q (q (w 0x1ec1ad837f099a 0xa6c00d403380de 0xdfc266822106fa 0xcc03d835b00de) (w 0x252c04083b48067 0x26f4019801907c2 0x1bc1bf84cd099e 0x17a2019c35b00f6)) (q (w 0x2512037c5d104ea 0x17a203ac53f0372 0x13740f882270e26 0x62c1f2859300de) (w 0x1e41db83c701d2 0x2d41df80190736 0x1be01983c5002e 0x1b9436b80ad0dc5))) (q (q (w 0xb243b8813e80f7 0xd6c14c895b013b 0x2761bb809c81eb 0x39209ec0050d0d) (w 0x3d40c580d70882 0x164c1c082870272 0x81423e807b06b6 0xe0414d85a9009a)) (q (w 0x164c27e80f5013a 0xe6c1f282bf137a 0x7dc07880e90316 0xefc1db835b0272) (w 0x1360378033078a 0x1bc0648047059d 0xacc1cd804d068e 0x1ee1ad89bd09fa))))) (q (q (q (q (w 0x54198800f05a5 0x1bc026834700f6 0xce01983bf078a 0x14b2026c80d0d59) (w 0x1be27a850b07d6 0x6ec2e9805d0689 0x145c1b9407b8b72 0xf8403d8888813b)) (q (w 0xdb432e407b87ca 0x22e206bc23f0496 0x3d64f380e5893a 0x197402089250cfd) (w 0x1bcc23e824b01ae 0x3d434186750e52 0x2224176807b0d0e 0xf9c34483e507c2))) (q (q (w 0x18ac019867907a2 0xe4c272872280f7 0x13e421283870572 0x3b40ff40d780f6) (w 0x11cc20c40eb81d6 0x27ac16840f5852a 0x19ec00586bc827f 0x78c261851a8017)) (q (w 0xb1c1a385dc8287 0x14fc2dc416f8532 0x1740a383290976 0x614053811f0032) (w 0x216c20c895b0056 0xa6427684d909b6 0x19241e2815d068e 0xac00c8280828f)))) (q (q (q (w 0x286c20080671226 0x84439e85d08057 0x41c42b811f028a 0x51602e85b8823f) (w 0x17c1fc84b100e1 0x47c20e8057028a 0x263c03c807d011a 0x266c48d8a1b0502)) (q (w 0xcac1278299068e 0xf140a3802b0586 0x5bc2ee864902ba 0xa40b1895a8057) (w 0xac014c29900b6 0x1772015c5dd0c92 0xae01580578066 0x16407a86490799))) (q (q (w 0xe344ad81db09ca 0x13b401580090306 0x258c053402b8532 0xdec1be84e506be) (w 0xae14c84ed0056 0x3d402c897d0029 0x13941ae830f0506 0x286c1bd815f0202)) (q (w 0x17e015829909da 0xc3c14183350df1 0xa6450d835f056a 0x5419a823880e3) (w 0x256c04d860080f3 0xf0c03c83c700e2 0xa64015805f0796 0x1c4014813e80e3))))))))) (q (q (q (q (q (q (q (q (w 0xa64015805f0786 0x1e41a982e08053 0x256c06a84e5056a 0x13b450d80a30eea) (w 0xae14c8029006e 0xb1c0fe83470799 0x286c14082db0506 0xac14c8029006e)) (q (w 0x1e419f89e88057 0xa41b782990056 0xd2c0ae85be8057 0xdbc01582e713d2) (w 0xa6401480371436 0xae10d820a8053 0x18aa01bc28f05fd 0x46c0fa405f81b6))) (q (q (w 0x24640f4863e80e3 0x18ca03cc2b70c56 0x71445c407d8002 0x431a40a784ee) (w 0x17c31880a70c66 0x23cc14a80b4814f 0x99412882c70b2a 0x17b43c1803901e2)) (q (w 0x36e15c84f90802 0x1e431c80a70c55 0x25c22d826280f3 0xf442ba85b2814f) (w 0x18aa03cc0790c6a 0x270c2da40f583d2 0x662080c47f0982 0x165208dc63500be)))) (q (q (q (w 0xf2412d80cf016a 0x18cc31a80790bda 0x2d62e681cf0236 0x9dc14f824904cd) (w 0x2d4314862b03d2 0x18cc06d8079076e 0x56205ac6350236 0xa7c31f847f01e6)) (q (w 0x18e41db81e904ee 0x18c405a809701b6 0x18cc31a807900be 0x2b203cc62b0236) (w 0x2b603c8637076e 0x8fc01b809f0241 0xf4437a86f30c52 0x18e43c180f107e6))) (q (q (w 0x104077822708fe 0x2b4231830b1132 0x18c4316863b0122 0x18fc03c863700be) (w 0x18d4166864101ea 0x5e420b40418c56 0x18c4020807c80f3 0x1062e6863500be)) (q (w 0x10202fc98304d5 0x904386407d834e 0x2b618980408123 0x42c24483d9062d) (w 0x33e0898040816b 0x10206dc2df0081 0x4943e340f5826a 0x198c00086648217))))) (q (q (q (q (w 0xae44fe41138cce 0x47e49280408237 0x10208ac1150081 0x43c020412182a6) (w 0x4d609b8040821f 0x7c208bc1170081 0x9ca09bc4d109ce 0x10209fc53f035a)) (q (w 0x138c0f841458292 0xc9c0204147899e 0x54e22480068293 0x104a0a7c14f0081) (w 0x155c1f689ff09be 0x1e14353806b05fa 0x123c29d806f0c1a 0x1834197406b8082))) (q (q (w 0x30c11f8041070a 0x1ac12a86670d7a 0x197c2ab406b8a76 0x18343c287db0346) (w 0x13cc035852f0a16 0x102035c53b091e 0x102037c1cf01fa 0x6440df40c38266)) (q (w 0xa7437240fd88da 0xbaa099c6ef0dba 0x17e20acc3e107ca 0xcc153830100ea) (w 0x57e020827f0b52 0x164a0b1c5390299 0x118420d84b30a6a 0x5be1f883b70f16)))) (q (q (q (w 0x169c0b7853f0bf1 0x57c14a815902c6 0xa142d48a13068e 0xe1c13f8161117e) (w 0xa423d807482bf 0x9fc0ad85a90082 0x1d613f85f90526 0x16ac03a80010b39)) (q (w 0x284c495407582be 0x1d603a860082b7 0xa2a078c34701e1 0x114c2d0415f89ea) (w 0x4ee147813a82c3 0x8205ac2ab0169 0x6bc0204021812a 0x5be0d88040812b))) (q (q (w 0x102088c1110081 0x6e40204179836e 0x63e0d480408303 0x10202ec05d0081) (w 0x4bc020405980b2 0x46608c8040825f 0x10202dc05b0081 0x544020414b8296)) (q (w 0x54607882c68083 0x6661718117083d 0xa0403a81510aad 0x54617082e705b6) (w 0x22f20cdc0f5087d 0x5b437d419f80ba 0x66e27d819a8347 0x5641db817b0b45)))))) (q (q (q (q (q (w 0x25c23087af0c02 0x54407f841d08e6 0x54203ac5a900ea 0x10e207fc38702b6) (w 0x16a424787890502 0x1d8a0acc5a7050a 0x25c053840d013a 0x1e2c0ee89d2813b)) (q (w 0x54408285a70a02 0x1044207801b0c02 0x166407f80fb013a 0x4bc34f407580ea) (w 0x16740198600813b 0x180c2d4407580ea 0x3fe30085a30036 0x1802082c4f302b1))) (q (q (w 0x167403a85ab0002 0xbc40de407581fe 0x1d42d4801b0b62 0x6e2d185a90a7e) (w 0x4142d340ff8c02 0x34400f81e4820b 0x4440b6401f8126 0x5aa088c14f132e)) (q (w 0x20aa0a8c16f031e 0x10b43e4415981ea 0x56e26280bf0e2a 0x68a0b7c0010099) (w 0x514039812f00c6 0x139c37e406382f2 0x2c41058211047e 0x1ce27d80f50b5e)))) (q (q (q (w 0x26e050809b01fd 0xc8c128802d01fd 0x13e445c8401093a 0x10c068402d8572) (w 0xde441b403f807e 0x3a41d783b109d6 0x1804499840303ae 0xa4c500877f072e)) (q (w 0x233c27e860d0536 0x21ec3f2404386b6 0x243c1e182c48143 0x7620bdc18b0142) (w 0x4d405540d381a6 0x4643e640ab857a 0x95401b41358802 0x40608084ca806f))) (q (q (w 0x48c0b581d50221 0x1040a7809500fa 0xa542f7411181ea 0x53e1ee80728247) (w 0x9601380250e79 0x117a013c22912c9 0x3d41ba418f89ee 0x11bc08484108347)) (q (w 0x69601486d28213 0x69e36687390892 0x195c02384751201 0x1cb400a83eb0c26) (w 0x2625780110012 0x7da008c48f0155 0xcea023c20902ca 0x75c3fc80cb0306))))) (q (q (q (q (w 0x564066820b09c6 0x11c279813901ea 0x3c07f404784aa 0x1d2007c019002a) (w 0x5600b800d0026 0xfe41fa83bf01e1 0xfa41f1800e8033 0x3a00cc8150032)) (q (w 0x27cc12c83fb060a 0xae4271812c8197 0x9544f787f90a66 0x52a096c4f507ce) (w 0x61c0c280090282 0x5402983e70cae 0x12ec24b8779128a 0x482004c3470302))) (q (q (w 0x7ca029c17f030a 0x280c33c4141822a 0x198c003866482cb 0x60e1d181cc82ff) (w 0x6a0c2c4bf0b05 0x6e00b800d0026 0x9cc04a875104d9 0x13fa0c3c53d05e2)) (q (w 0x89c11a851d0ea2 0x6b61aa80768353 0x5520d7c0a90cf9 0x1742ba82cf0782) (w 0x16e400dc01b0692 0x59433e83e70ba6 0x3400980fe82ab 0x58c4f2400d802e)))) (q (q (q (w 0x4e0d781550cfa 0x4942df81790289 0x41c00981c30f8e 0x5e33383250e7a) (w 0x199c00b805505ad 0x54c35e4017864a 0x53403041258d9a 0x4c00b853d0002)) (q (w 0x58e0bc826882ab 0x1740b1809d0081 0x4e42df804182f2 0x4c0aa85dd04aa) (w 0x27bc159812c813b 0x554009809d0a7a 0x596000806082ab 0x2760098155013a))) (q (q (w 0xa54396888305a9 0x7bc0cc835309d2 0x4e417882f306a2 0x4820aac2e3022e) (w 0x17720ccc17900ba 0x556009809d02aa 0x58e087875102c5 0x15140e580eb00ed)) (q (w 0x3443d7803b06d2 0x7b405b808d0546 0x104408385dd05e2 0xffc2cf8463051a) (w 0x55436686670d96 0xc4009809d000a 0xec22486cc8077 0x177201dc013000a))))))) (q (q (q (q (q (q (w 0xdc08a81ed013e 0x27409c803b0292 0x51a01bc4f50026 0xedc064807f0352) (w 0x260409683f10e22 0xb9407180f109c2 0x14f40c383e702be 0x4c04e84f5006e)) (q (w 0xdc0b28124806f 0x8a01bc013000a 0x70c4d6851d030a 0xee01b86ae8047) (w 0x1de138807d1415 0x1cf4013822b0005 0x14dc44840038d3a 0x8a405d407f8306))) (q (q (w 0x23c03f8023135a 0x64c155842f0006 0x1f7c0ad8201003e 0x53435680bf0e1a) (w 0x112434586b50386 0x14f420280050d66 0xe01b80130076 0x198c27b80cd0bb1)) (q (w 0x4e401d80030047 0x1a62001c013006e 0x2cc0a686ad01e6 0x944f081270176) (w 0x1ad40e18175037e 0x1acc1ff84490d16 0x1ac401d84630a7a 0x4c00280370006)))) (q (q (q (w 0xdc09c803b0046 0x61c2ec40038026 0x4c001803b0047 0x1240a54003806e) (w 0x95413840258242 0xc29d8181002e 0xd400440178026 0x14ec252801702ca)) (q (w 0x1abc00bc0130006 0x8fc19085d8806f 0x12ec35684970e1a 0x198c01b83470012) (w 0x4c001853b0302 0x1aba004c017002a 0x129400b8009006a 0xc0b480130006))) (q (q (w 0xa0a001c00d0026 0x21041328363009e 0x263c182b90236 0xc006867d0152) (w 0x564273819a8027 0x70c08580de802b 0x5e15c80150cce 0x167c511836912b9)) (q (w 0x1b2c23180fb0f5e 0x543338325002e 0x4c00182b9000a 0x2c43c9819a800b) (w 0x3d40ac820b09ce 0xc33386bd04aa 0x1af200ac0050026 0x1400a83250c46))))) (q (q (q (q (w 0xc0358003084a 0x3400440058026 0x4c0028165002b 0x16c08240058006) (w 0x58c0cc401380b2 0x19f42ee85bf05e2 0x540014005800a 0x5e00280a9000a)) (q (w 0x1400b800902c9 0x1abc002c003001a 0x5e07a86968013 0x5600180150011) (w 0x14f412a80770355 0x1400680150cf2 0x64c03640378012 0x2fc049808f0f92))) (q (q (w 0x54356870d0c46 0xc21280370cc6 0x19e2001c0050d16 0xc00280090046) (w 0x161dc82e88007 0x26171823b00e1 0x5617882a30239 0x1fa011c229113d)) (q (w 0x1d5c0fb4037885e 0xc0c5817b0192 0x23143e985dd001a 0xc019835b09ea) (w 0xa3c05080568077 0x62c27a87d30076 0x464090403b8006 0x1d5c074404980b6)))) (q (q (q (w 0x62c050817b0e5a 0xe14333404f801a 0x3a42858531047e 0x1f4c07383930162) (w 0x19f40c0853b0e6a 0xc01d835b09ea 0xd9444a4057801a 0xc6c027831503a6)) (q (w 0x23141c984030e5a 0xd6c27a80290622 0x15c01d800d05b2 0x15e00188d90006) (w 0x16c168834b0b7d 0x231443f80750536 0xc01d835b09ea 0xc6c1ce406b80ae))) (q (q (w 0x3416c835b043e 0x3fc052814080db 0x73c037806d018a 0x15c03580dd05b2) (w 0x3401d84f50006 0xb2201dc0030066 0x16fc02e8341009e 0x3c00182930bba)) (q (w 0xec1f383ed07d6 0x13e06781208077 0x15e403852b0e89 0x3407488f103ed) (w 0x1b6149800e80d7 0x59a038c00d0199 0x1d600680f502da 0x1fe1e583c3001d)))))) (q (q (q (q (q (w 0x622049c00d02d5 0x34074409d801a 0x2ce00688fe8143 0x5b205dc00d0f3d) (w 0x3440740c9801a 0x22e006808a819b 0xaa025c00d0095 0x3403b402b801a)) (q (w 0x106006804080ef 0x5a2031c00d00c5 0x3419040dd801a 0x38e006822e81bf) (w 0x542073c00d0221 0x3410a40e9801a 0x3ee006814881d7 0x2582006c00d031d))) (q (q (w 0x3fc02d8121117e 0x3e615c80f8820b 0x1f4412804904f1 0x10043f488df04a6) (w 0x11a024c4fb01ea 0x4c07340478a7a 0x14840ac81d70027 0xe3c48280d08217)) (q (w 0x14fc49f80de8223 0x4661e382b081bf 0x1ed421d84e506fd 0x46e27b848f01ea) (w 0x1d4208ec53d0031 0xcdc0074127812a 0x16c02c80fe825b 0x19cc02085c68273)))) (q (q (q (w 0xb1c4f482c28283 0x9c2dd8022828f 0x35e06b86808047 0x4ae218812b0865) (w 0x19ca038c4f700e1 0x1b020a4c6650076 0x3a0a6c6e50076 0x4c406f400f87c2)) (q (w 0x19ea06fc53f0976 0x1b52098c6890076 0x275a0a8c6bd0076 0x93439941558386) (w 0xec37541598916 0xec354415f8d86 0x1440a141638d1e 0x75c2ae40518456))) (q (q (w 0x4220a1c4fd018a 0xd8c09c416787fe 0x3c403d8393059e 0x1ee15c84f90f06) (w 0x5a63c180f111b5 0x5ae36e803b0d7d 0x4d609a838301fd 0x254c09c80e30d15)) (q (w 0x1a6c34782b90fea 0x68c33140e38062 0x39c362813882db 0x5b60b686b081cf) (w 0x4d20bac0490d7d 0x38209ac4010fd2 0xa4200813512ce 0x1fc04d811a81c3))))) (q (q (q (q (w 0x4607a88ab0022 0x24a03fc0c90419 0x3d4085800d044a 0x26e1a0812c801b) (w 0x4ac4d08489055d 0x55c2b1856f0b12 0x34401e80f68237 0x69c357403d807e)) (q (w 0x1b5401986ba825b 0xec2ed41358076 0x33c033403b8bd2 0x192006c00d0216) (w 0x1960bc805d0136 0x7a033c0030d75 0x5d4332409b8e16 0x199c0068002819f))) (q (q (w 0x36366867d0daa 0x42e33c80350225 0xae407a837501cd 0x1b3433e86bd0cce) (w 0x33e06786c081cf 0xcc35982b902d9 0x55c067867a82af 0x10ec268817082af)) (q (w 0x199405580f509f6 0x5b601986c10bb6 0x1acc35680170cc5 0x1e2c23e83b702da) (w 0x55c231844b01de 0x1aa00bc4a50a42 0x16dc3c1805d00ca 0x322032c66b0ba2)))) (q (q (q (w 0x174020804f809e 0x178436b85c102f2 0x9943fa813a80d7 0x19403587830572) (w 0x19ea032c4a5019e 0x5c1d2806501ae 0x38c290827501ce 0x1960c08768802f)) (q (w 0x1ee340807b0cf5 0x32633280330cc5 0x60433580df0ba1 0x39c1a3807b006a) (w 0x5e00b813d04ea 0x1f5413e80830fcd 0x11fc22489890f86 0x282041c501094a))) (q (q (w 0x1dd41be819f0786 0xf42ee808d0b7e 0xffc0b3811b1176 0xa402186cb0046) (w 0x1af421286af025a 0x8e13a866702b2 0x1edc10383bb0521 0x48408380a704c6)) (q (w 0xf604b80550042 0xf4021c08901a1 0x14401385710b02 0x5640c08023012e) (w 0x8e041813d0cfa 0xd433d80330cf1 0x32c25e403d8192 0x2261a381810a7e)))))))) (q (q (q (q (q (q (q (w 0xaa43db80f70219 0x17dc4b082cf050e 0x25c1a380550042 0x15b42af85650086) (w 0x25c0288159004e 0x4f40118275007a 0x1b2200bc0170106 0x54409a8067023a)) (q (w 0x171c02e88da8043 0xc0b2878301e2 0x4c40a8802106ce 0x7c0d685448047) (w 0x25c4c6812901da 0x2dc01087c710ea 0x176a010c1630386 0x54409a86c900e2))) (q (q (w 0x634095403d894a 0x1ebc4e580050936 0x11241ff84630616 0x5e402e804e800b) (w 0x140b585c70282 0xc02880270076 0x52401e8367012e 0x2a002c1630042)) (q (w 0x534002813d0112 0x5c09881510046 0x5cc220815e800b 0x19a2002c00508a6) (w 0x1aa00bc11312b6 0x47c33f402180e6 0x167c00b80210d02 0xfc0c8848d011a)))) (q (q (q (w 0x16942a88745055a 0xb742b8856f0206 0x22d4057809b08fa 0x13141ac8245049a) (w 0x1f14264834f04f6 0x23ac41783dd101a 0x1fac05c83870a02 0x8608e8672802f)) (q (w 0x52c177809500e9 0x1242f4802f0026 0x4e03380f5008e 0x4c37280710bc1) (w 0x77a009c0670042 0x2341be8223050e 0xf44088402388c6 0x8c2dc8349054a))) (q (q (w 0x3841e389e70cfe 0x1a04344865d0ba6 0x3400080670026 0x8c36e4013894a) (w 0x2342f483c712a2 0x18a01ec11d004f 0x171c2f4802f0692 0x19c0688055023a)) (q (w 0xf60338021007a 0x23401189510cfd 0x26c05e85448047 0x16e415283d10bf6) (w 0x174c1e3802301a2 0x2e42248973007a 0x16fa01ec15300ce 0x177433382550082))))) (q (q (q (q (w 0x4c01e867d0daa 0x1a2009c0170172 0x207c311403d8172 0xf1c011403f929e) (w 0x1124013811d0ba6 0x1512011c15300ce 0x9e2f980f30bf6 0x26b4286830d006d)) (q (w 0x1b3c16087d508d6 0x54c013808f0046 0xf401f844902b6 0x2443e3801f048e) (w 0x4c0e1894f0e1a 0x82009c0170172 0x442e94021806a 0x8434086890cba))) (q (q (w 0xe1c00680010216 0xf8c036400d827a 0x174c19c8119028e 0xd1c01480210d12) (w 0x4f41c380010216 0x9ac01480cc8023 0x604001825510aa 0x19f436a85dd0cce)) (q (w 0x4f400684250022 0x5542238108801b 0x552008c5e30bbe 0x1a0c33f89df0212) (w 0x109401480110c06 0x25c033815b129e 0xa408486ca8023 0x44367812d02aa)))) (q (q (q (w 0x10940ad809700ce 0x91c01e803f004e 0x1c3404887c7003e 0x4f400681c3129e) (w 0x1405c80170026 0x36030867a800b 0x6c09183e5001d 0xd8c4de400f80ba)) (q (w 0x4627c80e5005a 0x97a009c19502c1 0x1b14069820f025e 0x5e27e81d706c6) (w 0x106a00dc07d0125 0x3c4025401f85e6 0x86002829902ba 0x11e2011c00503cd))) (q (q (w 0x28c00487f30796 0x1ddc2ee800509ce 0x129408b829901b2 0x82004c1a5000a) (w 0x3aa004c0090052 0x7a010c0050a7a 0x484171817d00a6 0x3fa00fc005022e)) (q (w 0x141788351047a 0x48400f801a804f 0x540f7805903a2 0x1408b82e305e2) (w 0x48402c8026802b 0x1408b82e30302 0x7e00281ee8037 0x8d2013c00503e1)))))) (q (q (q (q (q (w 0x140f64029800a 0xde00280a2805b 0xb6201ec0050149 0x140e7403f800a) (w 0x10e00282328083 0x8f2023c0050139 0x1417a4049800a 0x13e00283088097)) (q (w 0xc7a028c00504b5 0x141164053800a 0x166002828880ab 0x144202ec0050699) (w 0x141c44061800a 0x1a6002808480c7 0x112035c005010d 0x1404c4045800a))) (q (q (w 0x1c600282f080db 0x27a03ac0050545 0x140154083800a 0x21600281168057) (w 0x452043c005026d 0x14087408d800a 0x24600280da811f 0x372049c0050159)) (q (w 0x140374095800a 0x1600280fa80df 0x1b4c33e801b0bb9 0x20e04180fe812f) (w 0x19401281a10295 0x3c2dc40258302 0xe41a380250ba6 0x4c2a3400f810a)))) (q (q (q (w 0x140429487330632 0x3e00780968027 0xc14b816f0019 0x4f404b800f0012) (w 0x9600086c6801f 0x19c432e801b0ba1 0x1c4013400f801e 0x19f400a85dc8037)) (q (w 0x3a01cc00f094a 0x542f040999316 0x3c25280990d02 0x148400784a50022) (w 0x2402640118072 0x266000800c809b 0x4401c8009009a 0x1a2400a803a8023))) (q (q (w 0x3c25280090006 0x436a40398022 0x4403380390006 0x49c13940118012) (w 0xe629e807100ee 0x174201dc003052d 0x4400784a5002a 0x19da007c0110cba)) (q (w 0x463ff808b00b6 0x104028806d01fd 0x52a00ac00f0126 0x1360c08047025e) (w 0x21400486b90cf2 0x19f2028c00f0122 0x3c04884fd000a 0x16c1a3801080b7))))) (q (q (q (q (w 0x21427e80050d0e 0x2a2008c00f0122 0x2440428009009a 0x9404b8011001e) (w 0x460288011012e 0x1bc00280150ba5 0x56007809109fa 0x4bc0a2878d0055)) (q (w 0x2433c804700fa 0x3c0498091010a 0x3c0348124804b 0x26401280150022) (w 0x2601280150012 0xfc031804b01fd 0x46046802c801f 0x14007401581fe))) (q (q (w 0x9602084fd00de 0x4607f803d0021 0x3fa00ac0750029 0x1bc047808d0286) (w 0xfc01b801a8057 0x71c0e085dd0037 0x460318010807b 0x1abc012803d0ccd)) (q (w 0x1b404140258cfa 0x112c2238012807b 0x131c18587450432 0xf5c1ef88750392) (w 0x2dc38481950dea 0x1b2c009c5470496 0x9400486cf0d26 0xb401e85dc804b)))) (q (q (q (w 0x13f403780050056 0x1af433e80250cce 0x199a023c80d004b 0x13633e804700d6) (w 0x740c8807900c1 0x2fc1ab80c1003b 0x224c367869306ce 0x9423185611132)) (q (w 0x1404365804d0896 0x17433e404d8012 0xfc2ee8037009a 0x26644088732809b) (w 0x265c108823f0162 0x1c39c80f509f6 0x104012804d0d5e 0x1e00480470cce))) (q (q (w 0x92c0c088690e11 0xd1c33f853f016e 0x9600480070db6 0x19fc01280350cd1) (w 0x1d12012c009000e 0xd1c032404781fa 0xa6014805e809b 0x92c399847d0099)) (q (w 0x234021802c809b 0xf408280ff01d2 0x10c06280168087 0x114c0094017807a) (w 0x4e0fc80310882 0x72410c80470c35 0xf7c1eb8195098e 0x1bd42a381c708a6))))))) (w 0x940fc80310882 0x438a02 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15100207189),(1,2089172),(2,135252883775671),(3,1835135),(4,229),(5,14362214486),(6,123709421158486),(7,117110606282886),(8,14295728262),(9,69825767055415),(10,1080967275199217798),(11,628946386039608173711112511622),(12,140754602959061),(13,117110941827229),(14,11602029745596396510082407530901142577921080639534),(15,134153036513444),(16,140202833617041),(17,117110941712541),(18,8523743332),(19,134153036513428),(20,9445876986159729868973),(21,118210453495973),(22,12617810068),(23,139649050722388),(24,1491011),(25,15101255893),(26,123708011634800),(27,14295474325),(28,140202833617053),(29,123709421158526),(30,10537312390),(31,2007253),(32,1499315),(33,69826505408567),(34,117110941868189),(36,12617588869),(37,134153036513413),(38,1085491218207465527),(39,990898031430942868),(41,16577429668),(42,1026907036703572068),(43,21103644623547587729727411729937678380),(44,81371444584540),(51,14228111444),(54,10537312403),(55,14429905031),(56,12953559197),(57,1040432127760121943),(61,123707943862358),(63,9076667379610442629286),(67,15235252372),(68,132506252402881),(71,1417381),(74,17114734785),(85,15973802119),(87,6308945990),(89,1040453574142902404),(90,69825901289551),(93,1153027619291512989),(96,33539064520726),(97,12282290311),(99,1035951623716372582),(106,1098998719897116820),(107,1013428126544085046),(119,38387564232380474408632386),(120,15101280465),(124,127008694263941),(126,67077122334797),(128,4990005115103099925091631277817906),(153,9372026979814160187460),(156,1196169),(157,72544072541014339292790897),(158,1966192),(159,1085491218207965359),(166,126452293746774),(167,127005874970711),(180,127008694263944),(184,9003002016996808245361),(185,7181353014),(187,9002970490149544894533),(191,963886880704495670),(192,16174817457),(203,8523595823),(206,76775866424604137023455430),(217,8855450585157201887367),(218,33854018585800178959499308),(251,131956026753228),(259,59380540940324),(268,572014334059495469),(336,9445818458605624852591),(357,123709353992340),(375,1099002018432000147),(427,69825095983126),(432,1108009218089869447),(544,8523726903),(682,1108003719121903763),(688,4686022496006420889647),(709,8523595835),(712,508963939276062756),(754,8523702359),(771,1013422629388877957),(915,127008023134358),(952,122060220211335),(961,127008694296791),(981,968389930576437382),(994,8523726935),(1013,745559),(1018,118210789040275),(1026,572019281996062758),(1030,8523538487),(1074,62129655554115),(1097,4686022496006420889679),(1100,69826572492860),(1105,127008492937426),(1141,8523538514),(1188,508966138433806372),(1218,14966317111),(1220,69826572509246),(1246,1108009217821393103),(1257,8523710524),(1272,1040491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x111c003804d00f5 0x5a021c0250086 0x174c003806f0a42 0x1a00bc0430cba) (w 0x2ea00bc0170112 0x60429f8071027e 0x4f400b800a8087 0x2cc3b887aa8017)) (q (w 0x203432e40179146 0xa843e240478016 0x1c29f80290016 0x2429080470302) (w 0x1fac2c580568053 0x23aa023c00b07ba 0x864023404d84f6 0x14041ff80fd016a))) (q (q (w 0x2c01285e5009a 0x162c0cb81b4808f 0x2c1ee87c5015e 0x1342628218809b) (w 0x94005804711d6 0xf740398680808f 0xa40238447006a 0x4f4012800b000e)) (q (w 0x7da012c8050017 0x1242698607137a 0xae43fa813b0096 0x2c25280070f06) (w 0x19a2014c4fd0082 0x24005847f0882 0x14c0fd8100806b 0x3bc11381070cda)))) (q (q (q (w 0xffc44c80251292 0x2624224803508c6 0xc4005850108fe 0x3e44c28016804b) (w 0x24334800702d2 0xd600480250dae 0x1c01980130d65 0xf94043819c8027)) (q (w 0x3e409c80170aaa 0x148427c82b902d2 0x5e003800b094a 0x89c00b80130cd5) (w 0x9401a846313a6 0x1542ef40138016 0x1bc002802b005a 0x4c33f800909fa))) (q (q (w 0x35c00340058012 0xf401485e0802f 0x1bc00b802b005a 0x118c4e9822703f2) (w 0x2194077847f0016 0x2c00284630896 0x1600981f902e6 0x1b04008c0ab0021)) (q (w 0x3bc113847d08fe 0x1c006844b13a6 0x1afc23186c30d1e 0x16004800b000a) (w 0x24002880d0cd1 0x1c000801c801b 0x118c28085611126 0x304005844b000a))))) (q (q (q (q (w 0x118c4e980bf06ae 0x19aa009c0050016 0x11fc009817f0022 0x89c4f880ef08fa) (w 0x34231844b13a6 0xc400283870016 0x1ac402285de801b 0x1400380010cfe)) (q (w 0x1fa008c009001a 0xdc2e985e109f6 0x7c01380c3011e 0x3e020803f001e) (w 0x11fc007814f018d 0x274c11389f101de 0x44231844b10ca 0x1400383870016))) (q (q (w 0x6cc0b84005801a 0xf1c06a82cb0272 0x1e01f803705de 0x1a2401780230bd1) (w 0x2e0028067000a 0x1434480430bd1 0x14c1b080f0801b 0x252414381070592)) (q (w 0x5a415d814d0266 0x1bbc2318139002a 0x2434480710dba 0x1c9c372400f800a) (w 0x41c02782070102 0x1b402c802d076e 0x118c038800f06c6 0x1434486dd0dde)))) (q (q (q (w 0x142f4400f8012 0x401d800d001e 0x1436a800b06ce 0x1640bb85908003) (w 0x8c01b84e9020e 0x2e225803f0036 0x25433e85390031 0x140338001027a)) (q (w 0x174c2528006801b 0x1400680670cfa 0xe400586ca800f 0x1774004c0090002) (w 0x14033800d000e 0x2c01085ac8017 0x3403380070012 0xa002c0050002))) (w 0x800506ce 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h20 h28 h36 h44 h58 h59 h60 h62 h64 h76 h79 h92 h100 h108 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u14 := (R u16 (R u15 (R u12 Z778 12) 15) 16)
  have u8 := (R u16 (R u15 (R u12 Z782 12) 15) 16)
  have u32 := (R u16 (R u15 (R u12 Z783 12) 15) 16)
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3992⟩,⟨(R u65 Z443 65),(R u101 (R u65 Z1698 65) 101),Z2812,(R Z4072 u32 32)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R u62 (R u57 Z3106 57) 62),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1107 85),(R Z2167 u108 108),Z3641,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1487 85),Z2592,Z4010⟩,⟨Z503,Z1756,Z2856,Z4093⟩,⟨Z932,(R u101 Z1986 101),Z3211,Z932⟩,⟨(R u85 Z1168 85),(R u37 Z2278 37),Z3820,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u15 Z1565 15),(R Z2645 u116 116),(R Z4033 u20 20)⟩,⟨Z528,Z1811,(R u57 Z2924 57),Z4126⟩,⟨Z988,(R u100 Z2050 100),(R (R Z3311 u124 124) u126 126),Z988⟩,⟨Z1235,Z2359,(R Z3911 u8 8),Z1235⟩⟩,⟨⟨Z284,(R Z1605 u79 79),Z2753,Z4052⟩,⟨(R Z719 u80 80),(R u101 Z1894 101),(R u121 Z2940 121),Z4149⟩,⟨(R u85 Z1065 85),(R u121 Z2102 121),Z3495,(R u85 Z1065 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2409,(R Z3954 u14 14),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1387,Z2551,Z3998⟩,⟨(R u65 Z450 65),Z1729,Z2823,(R Z4078 u32 32)⟩,⟨Z901,Z1957,(R u57 Z3118 57),Z901⟩,⟨(R u85 Z1112 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3649,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u62 Z1507 62),Z2604,(R Z4018 u20 20)⟩,⟨(R Z507 u76 76),Z1765,(R (R Z2881 u64 64) u184 184),Z4101⟩,⟨Z956,(R u101 Z1996 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z956⟩,⟨Z1215,(R u101 Z2304 101),Z3866,Z1215⟩⟩,⟨⟨(R u65 Z117 65),Z1571,(R u60 Z2652 60),Z4037⟩,⟨(R (R Z559 u76 76) u79 79),(R (R u100 Z1866 100) u108 108),(R u57 Z2928 57),Z4132⟩,⟨(R Z1036 u92 92),(R u100 Z2055 100),Z3319,(R Z1036 u92 92)⟩,⟨(R u57 Z1248 57),Z2370,(R Z3941 u14 14),(R u57 Z1248 57)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1653 u80 80) u92 92),(R u62 Z2767 62),Z4057⟩,⟨(R Z723 u80 80),(R u101 Z1901 101),(R u121 Z2944 121),Z4155⟩,⟨(R u85 Z1073 85),Z2122,Z3517,(R u85 Z1073 85)⟩,⟨Z1331,Z2416,(R Z3960 u14 14),Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1391 u92 92),(R (R Z2563 u58 58) u178 178),Z4002⟩,⟨(R u12 Z463 12),(R Z1735 u36 36),Z2838,Z4084⟩,⟨Z921,(R u37 Z1961 37),(R u62 Z3166 62),Z921⟩,⟨(R u21 Z1133 21),Z2215,Z3665,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1529,(R (R Z2615 u59 59) u179 179),(R Z4023 u20 20)⟩,⟨Z512,(R Z1788 u36 36),Z2900,Z4116⟩,⟨Z969,Z2011,Z3260,Z969⟩,⟨Z1221,(R u101 Z2317 101),(R Z3899 u8 8),Z1221⟩⟩,⟨⟨(R u65 Z129 65),Z1583,(R u37 (R u21 Z2710 21) 37),Z4042⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2932 121),(R Z4136 u48 48)⟩,⟨(R (R Z1040 u92 92) u116 116),(R u57 Z2067 57),Z3325,(R (R Z1040 u92 92) u116 116)⟩,⟨(R u121 Z1268 121),Z2382,(R Z3945 u14 14),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z1657 u80 80) u92 92),Z2776,Z4061⟩,⟨(R u16 (R u15 Z731 15) 16),(R u37 Z1907 37),(R u121 Z2982 121),(R u16 (R u15 Z731 15) 16)⟩,⟨(R u21 Z1078 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3525,(R u21 Z1078 21)⟩,⟨(R Z1337 u92 92),(R Z2482 u108 108),Z3984,(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1452 21),(R Z2588 u116 116),Z4006⟩,⟨Z491,(R u100 Z1752 100),Z2849,Z4088⟩,⟨Z925,(R u37 Z1972 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z925⟩,⟨(R u85 Z1156 85),(R Z2220 u108 108),Z3756,(R u85 Z1156 85)⟩⟩,⟨⟨Z87,Z1540,(R Z2641 u116 116),(R Z4027 u20 20)⟩,⟨(R u15 (R u12 Z519 12) 15),(R u100 Z1799 100),Z2909,Z4120⟩,⟨Z980,Z2045,Z3298,Z980⟩,⟨Z1226,(R u62 Z2335 62),(R (R Z3903 u8 8) u32 32),Z1226⟩⟩,⟨⟨(R u100 Z177 100),Z1592,(R u101 (R u85 Z2736 85) 101),Z4046⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1889 101),(R u121 Z2936 121),Z4143⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),Z3353,(R u85 Z1060 85)⟩,⟨(R u121 Z1280 121),Z2399,(R Z3950 u14 14),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z434 65),(R u37 (R u1 Z1672 1) 37),(R Z2803 u126 126),(R Z4068 u32 32)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R u121 Z3039 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1085 21),Z2163,Z3632,(R u21 Z1085 21)⟩,⟨Z1341,(R (R Z2486 u80 80) u108 108),(R Z3988 u32 32),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2537,Z3995⟩,⟨(R u65 Z446 65),(R u101 (R u65 Z1703 65) 101),Z2813,(R Z4073 u32 32)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),(R u62 (R u57 Z3111 57) 62),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1108 85),Z2168,Z3642,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1488 85),(R Z2593 u116 116),Z4015⟩,⟨Z504,Z1757,Z2858,Z4094⟩,⟨Z934,(R u101 Z1987 101),Z3231,Z934⟩,⟨(R u85 Z1170 85),(R u37 Z2281 37),Z3823,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1566,Z2646,Z4034⟩,⟨(R u15 Z531 15),Z1817,(R u57 Z2925 57),Z4127⟩,⟨Z1016,Z2051,(R (R Z3312 u124 124) u126 126),Z1016⟩,⟨(R u57 Z1239 57),Z2362,(R Z3913 u8 8),(R u57 Z1239 57)⟩⟩,⟨⟨Z287,Z1634,(R u62 Z2764 62),Z4054⟩,⟨(R Z720 u80 80),(R u101 Z1895 101),(R u121 Z2941 121),Z4150⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),Z3500,(R u85 Z1066 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2411,(R Z3955 u14 14),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1388 u92 92),Z2553,(R Z3999 u48 48)⟩,⟨Z455,Z1730,Z2824,Z4081⟩,⟨(R Z904 u20 20),Z1958,(R u121 Z3143 121),(R Z904 u20 20)⟩,⟨Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3651,Z1129⟩⟩,⟨⟨(R u65 Z64 65),(R u62 Z1518 62),Z2606,(R (R Z4019 u20 20) u32 32)⟩,⟨(R Z508 u76 76),Z1782,(R (R Z2884 u64 64) u184 184),Z4102⟩,⟨(R Z957 u20 20),(R u101 Z1997 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z957 u20 20)⟩,⟨Z1216,(R u101 Z2310 101),Z3868,Z1216⟩⟩,⟨⟨(R u65 Z118 65),(R u15 Z1572 15),(R u60 Z2658 60),Z4039⟩,⟨(R (R Z560 u76 76) u79 79),(R (R u100 Z1867 100) u116 116),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4133 u48 48)⟩,⟨(R (R Z1037 u92 92) u116 116),(R u100 Z2056 100),Z3321,(R (R Z1037 u92 92) u116 116)⟩,⟨(R u57 Z1251 57),Z2373,(R Z3942 u14 14),(R u57 Z1251 57)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1654 u92 92),(R u62 Z2768 62),Z4058⟩,⟨(R u16 (R u15 Z725 15) 16),(R u101 (R Z1904 u69 69) 101),(R u121 Z2945 121),Z4160⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2135,Z3519,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1334,Z2420,(R Z3981 u20 20),Z1334⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1392 u92 92),(R (R Z2565 u58 58) u178 178),Z4003⟩,⟨(R u12 Z473 12),(R u100 Z1749 100),Z2839,(R Z4085 u48 48)⟩,⟨Z922,(R u37 Z1969 37),(R u62 Z3167 62),Z922⟩,⟨(R u21 Z1140 21),(R Z2217 u108 108),Z3668,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1532,(R (R Z2616 u59 59) u179 179),(R Z4024 u20 20)⟩,⟨(R u12 Z515 12),(R u100 Z1796 100),(R Z2906 u116 116),Z4117⟩,⟨Z970,(R u100 Z2042 100),Z3261,Z970⟩,⟨Z1222,(R u101 Z2320 101),(R (R Z3900 u8 8) u20 20),Z1222⟩⟩,⟨⟨(R u65 Z130 65),Z1584,(R u37 (R u21 Z2716 21) 37),Z4043⟩,⟨Z650,(R u37 Z1875 37),(R u121 Z2933 121),(R Z4137 u48 48)⟩,⟨(R (R Z1041 u92 92) u116 116),(R u57 Z2070 57),Z3327,(R (R Z1041 u92 92) u116 116)⟩,⟨(R u121 Z1271 121),Z2394,(R (R Z3946 u14 14) u32 32),(R u121 Z1271 121)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1658 u80 80) u92 92),Z2791,Z4064⟩,⟨(R u16 (R u15 Z734 15) 16),(R u37 Z1908 37),(R u121 Z3036 121),(R u16 (R u15 Z734 15) 16)⟩,⟨(R u21 Z1080 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3559,(R u21 Z1080 21)⟩,⟨(R Z1338 u92 92),(R (R Z2483 u80 80) u108 108),Z3985,(R Z1338 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1475 85),(R Z2589 u116 116),Z4007⟩,⟨Z492,(R u100 Z1753 100),Z2850,Z4089⟩,⟨Z927,(R u37 Z1974 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z927⟩,⟨(R u85 Z1157 85),(R Z2221 u108 108),Z3794,(R u85 Z1157 85)⟩⟩,⟨⟨Z88,Z1543,(R Z2642 u116 116),(R Z4028 u20 20)⟩,⟨(R u12 Z520 12),(R u100 Z1800 100),(R Z2910 u116 116),Z4123⟩,⟨Z982,Z2046,Z3299,Z982⟩,⟨Z1227,(R u62 Z2346 62),(R Z3905 u8 8),Z1227⟩⟩,⟨⟨(R u100 Z183 100),Z1597,(R u101 (R u85 Z2742 85) 101),Z4049⟩,⟨(R Z669 u69 69),(R u101 Z1890 101),(R u121 Z2937 121),Z4144⟩,⟨(R u85 Z1061 85),(R u121 Z2093 121),Z3359,(R u85 Z1061 85)⟩,⟨Z1288,(R u15 Z2400 15),(R Z3951 u14 14),Z1288⟩⟩,⟨⟨(R u65 Z437 65),(R u37 (R u1 Z1677 1) 37),(R Z2804 u126 126),(R Z4069 u32 32)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),(R u121 Z3040 121),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1103 85),(R Z2164 u108 108),Z3633,(R u85 Z1103 85)⟩,⟨Z1352,(R (R Z2487 u80 80) u108 108),Z3989,Z1352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1379,Z2541,Z3996⟩,⟨(R u65 Z447 65),(R u101 (R u65 Z1704 65) 101),Z2814,(R Z4074 u32 32)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),(R u62 (R u57 Z3112 57) 62),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1109 85),(R Z2169 u108 108),Z3644,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z44 1),Z1496,Z2594,Z4016⟩,⟨Z505,Z1758,Z2859,Z4095⟩,⟨Z936,(R u101 Z1988 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z936⟩,⟨Z1182,(R u37 Z2284 37),Z3825,Z1182⟩⟩,⟨⟨(R u1 Z104 1),(R u15 Z1569 15),Z2648,(R Z4035 u32 32)⟩,⟨Z554,(R u100 Z1848 100),(R u57 Z2926 57),Z4128⟩,⟨Z1018,Z2053,Z3317,Z1018⟩,⟨(R u57 Z1242 57),Z2366,(R Z3914 u8 8),(R u57 Z1242 57)⟩⟩,⟨⟨Z288,Z1636,Z2765,Z4055⟩,⟨(R Z721 u80 80),(R u101 Z1896 101),(R u121 Z2942 121),Z4153⟩,⟨(R u85 Z1068 85),(R u121 Z2109 121),Z3501,(R u85 Z1068 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2413,(R Z3956 u14 14),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1389 u92 92),Z2560,(R Z4000 u48 48)⟩,⟨Z459,Z1732,Z2829,Z4082⟩,⟨(R Z906 u20 20),(R u37 Z1959 37),(R u121 Z3144 121),(R Z906 u20 20)⟩,⟨(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3661,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1521 u14 14) u32 32),Z2610,(R Z4020 u20 20)⟩,⟨(R Z509 u76 76),Z1785,(R (R Z2885 u64 64) u184 184),Z4114⟩,⟨(R Z959 u20 20),(R u101 Z1998 101),Z3258,(R Z959 u20 20)⟩,⟨Z1217,(R u101 Z2311 101),(R (R Z3896 u8 8) u14 14),Z1217⟩⟩,⟨⟨(R u65 Z125 65),(R u15 Z1573 15),(R (R Z2670 u20 20) u36 36),Z4040⟩,⟨(R (R Z561 u76 76) u79 79),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2930 121),(R Z4134 u48 48)⟩,⟨(R Z1038 u116 116),Z2057,Z3322,(R Z1038 u116 116)⟩,⟨Z1256,(R Z2379 u126 126),(R (R Z3943 u14 14) u20 20),Z1256⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z1655 u80 80) u92 92),(R u62 Z2770 62),Z4059⟩,⟨(R u16 (R u15 Z727 15) 16),Z1905,(R u121 Z2980 121),Z4161⟩,⟨Z1076,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3521,Z1076⟩,⟨(R Z1335 u92 92),Z2425,(R Z3982 u20 20),(R Z1335 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1393,(R (R Z2566 u58 58) u178 178),Z4004⟩,⟨(R u12 Z474 12),(R u100 Z1750 100),Z2840,(R Z4086 u48 48)⟩,⟨Z923,(R u37 Z1970 37),(R u62 Z3168 62),Z923⟩,⟨(R u21 Z1142 21),(R Z2218 u108 108),Z3670,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1537,(R (R Z2618 u59 59) u179 179),(R (R Z4025 u20 20) u48 48)⟩,⟨(R u12 Z516 12),(R u100 Z1797 100),(R Z2907 u116 116),Z4118⟩,⟨Z971,(R u100 Z2043 100),Z3262,Z971⟩,⟨Z1223,Z2325,(R Z3901 u8 8),Z1223⟩⟩,⟨⟨Z141,Z1586,(R u37 (R u21 Z2719 21) 37),Z4044⟩,⟨Z651,(R u37 Z1885 37),(R u121 Z2934 121),(R Z4140 u48 48)⟩,⟨(R u21 Z1057 21),(R u57 Z2074 57),Z3328,(R u21 Z1057 21)⟩,⟨(R u121 Z1274 121),(R u15 Z2395 15),(R Z3947 u14 14),(R u121 Z1274 121)⟩⟩,⟨⟨Z406,Z1659,Z2792,(R Z4065 u32 32)⟩,⟨Z830,(R u37 Z1910 37),(R u121 Z3037 121),Z830⟩,⟨(R u21 Z1081 21),Z2160,Z3598,(R u21 Z1081 21)⟩,⟨Z1339,(R (R Z2484 u80 80) u108 108),Z3986,Z1339⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1481 85),(R Z2590 u116 116),Z4008⟩,⟨Z495,(R u100 Z1754 100),Z2853,Z4090⟩,⟨Z929,(R Z1983 u167 167),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z929⟩,⟨(R u85 Z1159 85),Z2222,Z3795,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1551 u126 126),(R Z2643 u116 116),(R Z4029 u20 20)⟩,⟨(R u12 Z521 12),(R u100 Z1801 100),(R Z2911 u116 116),(R Z4124 u48 48)⟩,⟨Z983,(R u100 Z2048 100),Z3300,Z983⟩,⟨Z1228,(R (R Z2351 u14 14) u48 48),(R Z3908 u8 8),Z1228⟩⟩,⟨⟨(R u100 Z186 100),(R Z1600 u79 79),(R u101 (R u85 Z2745 85) 101),(R Z4050 u32 32)⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1891 101),(R u121 Z2938 121),Z4147⟩,⟨(R u85 Z1062 85),(R u121 Z2096 121),Z3488,(R u85 Z1062 85)⟩,⟨Z1293,(R u15 Z2401 15),(R (R Z3952 u14 14) u48 48),Z1293⟩⟩,⟨⟨(R u65 Z440 65),(R u37 (R u1 Z1678 1) 37),Z2806,(R (R Z4070 u32 32) u48 48)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),(R u121 Z3041 121),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1104 85),(R Z2165 u108 108),Z3635,(R u85 Z1104 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2488,Z3990,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1384,Z2547,Z3997⟩,⟨(R u65 Z449 65),Z1712,Z2815,(R Z4075 u32 32)⟩,⟨Z883,(R u101 Z1941 101),(R u57 Z3117 57),Z883⟩,⟨(R u85 Z1111 85),Z2170,Z3645,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z45 1),Z1500,Z2600,(R Z4017 u20 20)⟩,⟨(R Z506 u76 76),Z1763,(R (R Z2880 u64 64) u184 184),Z4096⟩,⟨Z954,(R u101 Z1995 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z954⟩,⟨Z1213,(R u37 Z2287 37),Z3854,Z1213⟩⟩,⟨⟨(R u65 Z116 65),(R u15 Z1570 15),(R u60 Z2649 60),Z4036⟩,⟨Z558,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z2927 57),Z4129⟩,⟨Z1027,(R u100 Z2054 100),Z3318,Z1027⟩,⟨(R u57 Z1245 57),Z2368,(R Z3917 u8 8),(R u57 Z1245 57)⟩⟩,⟨⟨Z290,Z1641,Z2766,(R Z4056 u48 48)⟩,⟨Z722,(R u101 Z1898 101),(R u121 Z2943 121),Z4154⟩,⟨(R u85 Z1069 85),Z2117,Z3505,(R u85 Z1069 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2414,(R Z3957 u14 14),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1390 u92 92),(R (R Z2562 u58 58) u178 178),Z4001⟩,⟨(R u12 Z462 12),(R Z1734 u36 36),Z2837,Z4083⟩,⟨Z920,(R u37 Z1960 37),(R u121 Z3150 121),Z920⟩,⟨(R u21 Z1131 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3663,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1527,Z2613,(R Z4021 u20 20)⟩,⟨(R Z511 u76 76),(R Z1787 u36 36),Z2888,(R Z4115 u48 48)⟩,⟨Z967,Z2009,Z3259,Z967⟩,⟨Z1219,(R u101 Z2316 101),(R Z3898 u8 8),Z1219⟩⟩,⟨⟨(R u65 Z128 65),Z1580,Z2700,(R Z4041 u48 48)⟩,⟨(R (R Z563 u76 76) u79 79),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2931 121),(R Z4135 u48 48)⟩,⟨(R (R Z1039 u92 92) u116 116),Z2064,Z3323,(R (R Z1039 u92 92) u116 116)⟩,⟨(R u121 Z1265 121),(R Z2380 u126 126),(R Z3944 u14 14),(R u121 Z1265 121)⟩⟩,⟨⟨(R Z400 u80 80),(R Z1656 u80 80),(R u62 Z2771 62),Z4060⟩,⟨(R u16 (R u15 Z730 15) 16),(R u37 Z1906 37),(R u121 Z2981 121),Z4164⟩,⟨(R u21 Z1077 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3524,(R u21 Z1077 21)⟩,⟨(R Z1336 u92 92),(R Z2434 u79 79),Z3983,(R Z1336 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1449 21),(R (R Z2567 u58 58) u178 178),Z4005⟩,⟨(R u12 Z475 12),(R u100 Z1751 100),Z2841,Z4087⟩,⟨Z924,(R u37 Z1971 37),(R u62 Z3178 62),Z924⟩,⟨(R u21 Z1144 21),(R Z2219 u108 108),Z3742,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1538,(R (R Z2620 u59 59) u179 179),(R Z4026 u20 20)⟩,⟨(R u15 (R u12 Z518 12) 15),(R u100 Z1798 100),(R Z2908 u116 116),Z4119⟩,⟨Z972,(R u100 Z2044 100),Z3263,Z972⟩,⟨Z1225,Z2329,(R Z3902 u8 8),Z1225⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z1588,(R u37 (R u21 Z2720 21) 37),Z4045⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z4141⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3351,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u121 Z1277 121),(R u15 Z2398 15),(R Z3948 u14 14),(R u121 Z1277 121)⟩⟩,⟨⟨(R Z429 u137 137),(R u37 (R u1 Z1666 1) 37),Z2795,(R Z4066 u32 32)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),(R u121 Z3038 121),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1083 21),Z2161,Z3613,(R u21 Z1083 21)⟩,⟨(R Z1340 u92 92),(R Z2485 u80 80),(R Z3987 u32 32),(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1482 85),(R Z2591 u116 116),Z4009⟩,⟨Z502,Z1755,Z2855,Z4092⟩,⟨Z930,(R u101 Z1985 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z930⟩,⟨(R u85 Z1166 85),Z2276,Z3816,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1553,(R Z2644 u116 116),(R Z4030 u20 20)⟩,⟨(R u12 Z522 12),Z1808,(R u57 Z2923 57),Z4125⟩,⟨Z985,(R u100 Z2049 100),Z3310,Z985⟩,⟨Z1231,Z2356,(R (R Z3909 u8 8) u48 48),Z1231⟩⟩,⟨⟨(R Z188 u76 76),(R Z1603 u79 79),(R u101 (R u85 Z2746 85) 101),Z4051⟩,⟨(R Z718 u80 80),(R u101 Z1892 101),(R u121 Z2939 121),Z4148⟩,⟨(R u85 Z1064 85),(R u121 Z2100 121),Z3491,(R u85 Z1064 85)⟩,⟨Z1305,(R u15 Z2402 15),(R Z3953 u14 14),Z1305⟩⟩,⟨⟨(R u65 Z441 65),(R u101 (R u65 Z1692 65) 101),Z2811,(R Z4071 u32 32)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),Z3105,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1106 85),(R Z2166 u108 108),Z3639,(R u85 Z1106 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3991,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
